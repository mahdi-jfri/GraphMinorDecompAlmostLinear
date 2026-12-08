module

public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Torso.Torso
import MinorDecomp.Wram.FastArithHook

/-!
# Contracts for the graph decomposition driver

The split routine returns the centre and a description of its completed torso.
The width test returns bounded bags or reports that the target width is too small.
The small-input routine produces a full answer using polynomial space.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep
open scoped BigOperators

/-- The output of Lemma 5.1 (Balanced split, Section 5). The centre leaves
components with at most `R` neighbours and at most half the input weight.
The completed torso is bounded or has a supplied almost embedding. -/
def SplitResult (H J : Graph) (X weights : List ℕ) (R β : ℕ)
    (K : List ℕ) (edges : List (ℕ × ℕ)) (E : Option AlmostEmbedding) : Prop :=
  K.Nodup ∧ K.toFinset ⊆ Finset.range J.n ∧
  (∀ v (hv : v < J.n ∧ v ∉ K.toFinset),
    let C := J.compOff K.toFinset v hv
    (J.openNbr C).card ≤ R ∧
      2 * (∑ u ∈ C, weights.getD u 0) ≤ weights.sum) ∧
  (edges.map fun e => s(e.1, e.2)).Nodup ∧
  (∀ e ∈ edges, e.1 ≠ e.2) ∧
  (∀ u v, (addClique (J.torso (K.toFinset ∪ X.toFinset)) X.toFinset).Adj u v ↔
    ∃ e ∈ edges, Joins e u v) ∧
  match E with
  | none => (K.toFinset ∪ X.toFinset).card ≤ β
  | some A =>
      A.IsAlmostEmbedding (addClique (J.torso (K.toFinset ∪ X.toFinset)) X.toFinset) (K.toFinset ∪ X.toFinset) ∧
      A.BoundedBy β ∧ ¬ H.EmbedsIn A.map.eulerChar A.map.IsOrientable

/-- Encode the centre and the edge list of the completed torso and the optional
drawing of Lemma 5.1. -/
def splitWords (K : List ℕ) (edges : List (ℕ × ℕ)) (E : Option AlmostEmbedding) : List ℕ :=
  encList K ++ encPairs edges ++ match E with
  | none => [0]
  | some A => 1 :: A.encode

/-- Word-RAM specification for Lemma 5.1. One word per vertex gives its
weight. The sum fits in a word, which allows the routine to use word sums.
The bound on the local call uses the local represented graph size.
Each returned drawing has encoded size linear in its torso's vertices and
edges (proof of Theorem 2.1), with computable factor `L`. -/
def splitSpec (w : ℕ) (R β L : List ℕ → ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × List ℕ × List ℕ × ℕ) where
  pre := fun (H, J, X, weights, r) args =>
    ⨆ (a : ℕ) (j : ℕ) (x : ℕ) (wt : ℕ) (h : ℕ),
      ⌜args = [a, H.encode.length, j, J.encode.length, x, X.length, wt, h] ∧
        H.IsSimple ∧ ¬ H.EmbedsIn 2 True ∧ J.IsSimple ∧ ¬ H.HasMinor J ∧
        X.Nodup ∧ X.toFinset ⊆ Finset.range J.n ∧ X.length ≤ 6 * R H.encode ∧
        weights.length = J.n ∧ weights.sum < 2 ^ w ∧
        a + H.encode.length < 2 ^ w ∧ j + J.encode.length < 2 ^ w ∧
        x + X.length < 2 ^ w ∧ wt + weights.length < 2 ^ w ∧
        h + T H.encode J.size + r < 2 ^ w⌝ *
      Assn.list a H.encode * Assn.list j J.encode * Assn.list x X * Assn.list wt weights *
      Assn.free h (T H.encode J.size + r) * $ (T H.encode J.size : ℤ)
  post := fun (H, J, X, weights, r) args v =>
    ⨆ (a : ℕ) (j : ℕ) (x : ℕ) (wt : ℕ) (h : ℕ) (p : ℕ)
        (K : List ℕ) (edges : List (ℕ × ℕ)) (E : Option AlmostEmbedding),
      let out := splitWords K edges E
      ⌜args = [a, H.encode.length, j, J.encode.length, x, X.length, wt, h] ∧
        h + 2 ≤ p ∧ p + out.length ≤ v ∧ v ≤ h + T H.encode J.size ∧
        SplitResult H J X weights (R H.encode) (β H.encode) K edges E ∧
        (∀ A ∈ E, A.encode.length ≤
          L H.encode * ((K.toFinset ∪ X.toFinset).card + edges.length + 1))⌝ *
      Assn.list a H.encode * Assn.list j J.encode * Assn.list x X * Assn.list wt weights *
      (h ↦ p) * (h + 1 ↦ out.length) * Assn.block (h + 2) (p - (h + 2)) *
      Assn.list p out * Assn.block (p + out.length) (v - (p + out.length)) * Assn.free v r

/-- Capped threshold tester in the form of Section 2's module contracts.
The parameter is the encoded target, so the space depends on its length. -/
def splitFitsSpec (w : ℕ) (θ : List ℕ → ℕ) (d : ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × ℕ × ℕ) where
  pre := fun (H, N, r) args => ⨆ (a : ℕ) (h : ℕ),
    let budget := fitsSpace d H.encode.length N
    ⌜args = [a, H.encode.length, N, h] ∧ H.IsSimple ∧ a + H.encode.length < 2 ^ w ∧
      h + budget + r < 2 ^ w⌝ *
    Assn.list a H.encode * Assn.free h (budget + r) * $ (T H.encode N : ℤ)
  post := fun (H, N, r) args v => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, H.encode.length, N, h] ∧ h + 1 ≤ v ∧
      v ≤ h + fitsSpace d H.encode.length N⌝ *
    Assn.list a H.encode * (h ↦ (if θ H.encode ≤ N then 1 else 0)) *
    Assn.block (h + 1) (v - (h + 1)) * Assn.free v r

/-- The runtime evaluator of the bounds of Lemma 5.1. -/
def splitBoundSpec (w : ℕ) (R β : List ℕ → ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × ℕ × ℕ) where
  pre := fun (H, N, r) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, H.encode.length, N, h] ∧ H.IsSimple ∧ a + H.encode.length < 2 ^ w ∧
      R H.encode < 2 ^ w ∧ β H.encode < 2 ^ w ∧ h + T H.encode N + r < 2 ^ w⌝ *
    Assn.list a H.encode * Assn.free h (T H.encode N + r) * $ (T H.encode N : ℤ)
  post := fun (H, N, r) args v => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, H.encode.length, N, h] ∧ h + 2 ≤ v ∧ v ≤ h + T H.encode N⌝ *
    Assn.list a H.encode * (h ↦ R H.encode) * (h + 1 ↦ β H.encode) *
    Assn.block (h + 2) (v - (h + 2)) * Assn.free v r

/-- Section 2, module table for `Split`. At the outer threshold the target's
bounds (`R`, `β`, `L`), the split budget, and the bound-evaluator budget fit under a fixed
polynomial. The threshold tester time is bounded by `fitsSpace dT target.length N` for all
targets and sizes. The local split procedure takes a capacity precondition and works even on
small subproblems. -/
def SplitContract : Prop :=
  ∃ (R β L θ : List ℕ → ℕ) (d dFits dT : ℕ) (T T_f T_b : List ℕ → ℕ → ℕ),
    Computable R ∧ Computable β ∧ Computable L ∧ Computable θ ∧
    AlmostLinear T ∧ AlmostLinear T_f ∧ AlmostLinear T_b ∧
    (∀ target N, T_f target N ≤ fitsSpace dT target.length N) ∧
    (∀ target, 0 < R target) ∧
    (∀ target N, θ target ≤ N →
      R target ≤ (N + 2) ^ d ∧ β target ≤ (N + 2) ^ d ∧
      (∀ n ≤ N, T target n ≤ (N + 2) ^ d) ∧ T_b target N ≤ (N + 2) ^ d ∧
      L target ≤ (N + 2) ^ d) ∧
    ∃ (m : Module String) (entry fitsEntry boundEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ fitsEntry ∈ m.names ∧
      boundEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (splitSpec w R β L T) ∧
        Meets w p (idx fitsEntry) (splitFitsSpec w θ dFits T_f) ∧
        Meets w p (idx boundEntry) (splitBoundSpec w R β T_b)

/-- Output of the width test in Lemma 5.3 (Section 5). A hit supplies a tree
decomposition with bounded bag order. A miss certifies that the treewidth exceeds
the input width. -/
def WidthTestResult (G : Graph) (k : ℕ) : Option TreeDecomp → Prop
  | some D => D.IsTreeDecomposition G ∧ ∀ t : Fin D.k, (D.bag t).card ≤ widthTestBound k
  | none => G.TreewidthGt k

/-- The width test returns an encoded decomposition on success and an empty
list on a certified large-treewidth result (Lemma 5.3). -/
def widthTestWords : Option TreeDecomp → List ℕ
  | some D => D.encode
  | none => []

/-- Word-RAM specification of Lemma 5.3 with a linear budget in represented
size and a computable coefficient depending on the tested width. -/
def widthTestSpec (w : ℕ) (C : ℕ → ℕ) : Spec (ℕ × Graph × ℕ) where
  pre := fun (k, G, r) args => ⨆ (a : ℕ) (h : ℕ),
    let budget := C k * (G.size + 1)
    ⌜args = [k, a, G.encode.length, h] ∧ G.IsSimple ∧ k < 2 ^ w ∧
      a + G.encode.length < 2 ^ w ∧ h + budget + r < 2 ^ w⌝ *
    Assn.list a G.encode * Assn.free h (budget + r) * $ (budget : ℤ)
  post := fun (k, G, r) args v =>
    ⨆ (a : ℕ) (h : ℕ) (p : ℕ) (res : Option TreeDecomp),
    let out := widthTestWords res
    ⌜args = [k, a, G.encode.length, h] ∧ h + 2 ≤ p ∧ p + out.length ≤ v ∧
      v ≤ h + C k * (G.size + 1) ∧ WidthTestResult G k res⌝ *
    Assn.list a G.encode *
    (h ↦ p) * (h + 1 ↦ out.length) * Assn.block (h + 2) (p - (h + 2)) *
    Assn.list p out * Assn.block (p + out.length) (v - (p + out.length)) * Assn.free v r

/-- Module contract of `WidthTest` (Section 2, module table and Lemma 5.3).
One module handles all widths, and its threshold tester verifies the polynomial
capacity bound before the top-level driver calls it, running in time at most
`fitsSpace dT k N` for all `k` and `N`. -/
def WidthTestContract : Prop :=
  ∃ (C θ : ℕ → ℕ) (d dFits dT : ℕ) (T_f : ℕ → ℕ → ℕ),
    Computable C ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ k N, T_f k N ≤ fitsSpace dT k N) ∧
    (∀ k N, θ k ≤ N → C k * (N + 1) ≤ (N + 2) ^ d) ∧
    ∃ (m : Module String) (entry fitsEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ fitsEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (widthTestSpec w C) ∧
        Meets w p (idx fitsEntry) (thresholdFitsSpec w θ dFits T_f)

/-- Polynomial space for the exhaustive-search branch of the driver on small inputs. It includes
the represented orders of both graphs, so the exponent is independent of the target. -/
def smallDecompositionSpace (d : ℕ) (H G : Graph) : ℕ :=
  (H.size + G.size + 2) ^ (d + 1)

/-- Exhaustive search produces a tagged answer of Theorem 2.1, with the
structural bound supplied by its module. The driver calls it below its
outer threshold. -/
def smallDecompositionSpec (w d : ℕ) (β : List ℕ → ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × ℕ) where
  pre := fun (H, G, r) args => ⨆ (a : ℕ) (h : ℕ),
    let input := H.encode ++ G.encode
    let budget := smallDecompositionSpace d H G
    ⌜args = [a, input.length, h] ∧ H.IsSimple ∧ G.IsSimple ∧
      a + input.length < 2 ^ w ∧ h + budget + r < 2 ^ w⌝ *
    Assn.list a input * Assn.free h (budget + r) * $ (T H.encode G.size : ℤ)
  post := fun (H, G, r) args v =>
    ⨆ (a : ℕ) (h : ℕ) (p : ℕ) (out : List ℕ),
    let input := H.encode ++ G.encode
    ⌜args = [a, input.length, h] ∧ h + 2 ≤ p ∧ p + out.length ≤ v ∧
      v ≤ h + smallDecompositionSpace d H G ∧ IsDecompositionAnswer H G (β H.encode) out⌝ *
    Assn.list a input *
    (h ↦ p) * (h + 1 ↦ out.length) * Assn.block (h + 2) (p - (h + 2)) *
    Assn.list p out * Assn.block (p + out.length) (v - (p + out.length)) * Assn.free v r

/-- Module contract of the small-input branch of Theorem 2.1. One deterministic module handles every
target and graph in polynomial space with its own computable structural bound.
The outer threshold only decides when the driver calls this module. -/
def SmallDecompositionContract : Prop :=
  ∃ (β : List ℕ → ℕ) (d : ℕ) (T : List ℕ → ℕ → ℕ), Computable β ∧ Computable₂ T ∧
    ∃ (m : Module String) (entry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (smallDecompositionSpec w d β T)

end MinorDecomp
