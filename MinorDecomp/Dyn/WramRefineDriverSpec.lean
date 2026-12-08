module

public import MinorDecomp.Dyn.WramDynLayout
public import MinorDecomp.Dyn.WramZetaEval0
public import MinorDecomp.Dyn.WramClosureDP
public import MinorDecomp.Dyn.WramZetaTrace
public import MinorDecomp.Dyn.WramRefineDFS3

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# The specification of the refinement driver (`refRefineSpec`)

The refinement driver `refRefine` takes the active tree
decomposition `D` of the dynamic structure (`DynHdr`) and a prefix `W` of it. It replaces `W`
by a refined part, as in Lemma 5.1 of [Dyn2023] at width `leanDynWidth k`.
This file gives its specification `refRefineSpec` and the facts it uses.

* `RefDynValid`: the input `D` is valid as in `DynTDCoreValid`, except that the bags of `W` may
  have one more vertex. So `dynStrengthen` may call `refRefine` right after it adds a vertex to
  the bags of `W`. A valid `D` in the sense of `DynTDCoreValid` is valid here for every `W`
  (`RefDynValid.of_core`).
* `RefPrefixOk`: `W` is a nonempty prefix without repeats, listed bottom-up (each node before its
  parent). The closure stage needs this order (format note (c) of the plan).
* `RefPotentialDrop`: the potential inequality of Lemma 5.1 between `D` and the output.
* `refRefineWork`: the part of the cost of `refRefine` that the drop of the potential does not
  pay for.
* `refRefineScrWords` and `refRefineWordBound`: the scratch that `refRefine` uses after the zero
  prefix of `dynScrZeroWords`, and the bound on the word size that it needs. Both are linear in
  `n + 1`.
* `refRefineUnit M k Q`: the work of `refRefine` for each node of `W` or of the explored part, as
  a closed form in `M`, `k` and the number `Q` of states of the witness automaton.
* `refRefineSpec ws C C' K`: the specification. `C` and `C'` are the coefficients of the lean
  algorithm (`leanShallowMod`), and `K` is the constant of the cost.

The cost of `refRefine` is `O(u * (|W| + |F| + 1))`, where `u = refRefineUnit M k Q`, `F` is the
explored part, and `F` depends on the closure that the program finds. A cost in a specification
depends only on the input. So the driver takes `K * u * (Φ(D) + refRefineWork)` credits and gives
back `K * u * Φ(D')` credits, where `Φ` is the potential `tdPotential (leanDynWidth k)`. This works
by `RefPotentialDrop`, which bounds `|F|` by `Φ(D) - Φ(D')` plus the work. So a caller holds
`K * u` credits for each unit of potential. A caller can raise `K`: the extra credits
`(K' - K) * u * (Φ(D) + refRefineWork)` cover `(K' - K) * u * Φ(D')`, since
`Φ(D') ≤ Φ(D) + refRefineWork` by `RefPotentialDrop`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

section RefRefineFacts

/-- The input of `refRefine`: as `DynTDCoreValid`, except that the width is at most
`dynEllAut k = leanDynWidth k + 1`, and at most `leanDynWidth k` outside the prefix `W`. -/
structure RefDynValid {numColors m : ℕ} (M k : ℕ) (φ : MSO2Formula numColors)
    (h : DynHdr) (a : DynTDArrays) (s : ColoredGraph numColors)
    (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ) (W : Finset (Fin m)) : Prop where
  one_le_M : 1 ≤ M
  params : h.ParamsMatch M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates s.n
  mLive_eq : h.mLive = m
  free_sum : h.mLive + h.nFree = h.cap
  isAnn : D.IsAnnotatedTD s.adj (Finset.range s.n)
  isBin : D.tree.IsBinary
  width_all : D.toRootedTD.WidthAtMost (dynEllAut k)
  width_out : ∀ t : Fin m, t ∉ W → (D.bag t).card ≤ leanDynWidth k + 1
  clRep :
    (a.toClFlatTD k s.n h).Represents s.adj D isAnn isBin width_all
      (closureAutomaton (leanSmallClosureC k) (dynEllAut k))
      (closureAutomaton_isSymmetric _ _)
      (clStateRowRep (leanSmallClosureC k) (dynEllAut k))
      nid
  witRep :
    (a.toWitFlatTD k (witnessDTA (dynEllAut k) numColors φ).numStates s.n h).Represents
      s.adj D isAnn isBin width_all
      (hornerWitnessAutomaton (dynEllAut k) numColors s.colorMask φ)
      (hornerWitnessAutomaton_isSymmetric _ _ _ _)
      (witStateRep (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates)
      nid
  dep_len : a.dep.length = h.cap
  free_len : a.freeStack.length = h.cap
  free_nodup : (a.freeStack.take h.nFree).Nodup
  free_lt : ∀ x ∈ a.freeStack.take h.nFree, x < h.cap
  free_partition : ∀ x < h.cap, (∃ v : Fin m, nid v = x) ↔ x ∉ a.freeStack.take h.nFree
  retired_zero : ∀ x < h.cap, (∀ v : Fin m, nid v ≠ x) →
    a.bagLen.getD x 0 = 0 ∧ a.par.getD x h.cap = h.cap

/-- A valid decomposition in the sense of `DynTDCoreValid` is a valid input of `refRefine` for
every prefix `W`, since its width is at most `leanDynWidth k < dynEllAut k`. -/
lemma RefDynValid.of_core {numColors m : ℕ} {M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ} (hv : DynTDCoreValid M k φ h a s D nid)
    (W : Finset (Fin m)) : RefDynValid M k φ h a s D nid W where
  one_le_M := hv.one_le_M
  params := hv.params
  mLive_eq := hv.mLive_eq
  free_sum := hv.free_sum
  isAnn := hv.isAnn
  isBin := hv.isBin
  width_all := fun t => by
    have := hv.width_le t
    unfold dynEllAut
    wr_omega
  width_out := fun t _ => hv.width_le t
  clRep := hv.clRep
  witRep := hv.witRep
  dep_len := hv.dep_len
  free_len := hv.free_len
  free_nodup := hv.free_nodup
  free_lt := hv.free_lt
  free_partition := hv.free_partition
  retired_zero := hv.retired_zero

/-- The prefix `W` of `refRefine`: nonempty, without repeats, closed under parents, and listed
bottom-up, so that each node comes before its parent. -/
structure RefPrefixOk {m : ℕ} (D : AnnotatedTD (Fin m)) (W : List (Fin m)) : Prop where
  ne : W ≠ []
  nodup : W.Nodup
  isPrefix : D.tree.IsPrefix W.toFinset
  bottomUp : ∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length),
    D.tree.parent W[i] = some W[j] → i < j

/-- The term of Lemma 5.1 that the drop of the potential does not pay for, at width
`leanDynWidth k` and with the closure constant `leanSmallClosureC k`. -/
noncomputable def refPotSlack {m : ℕ} (M k : ℕ) (D : RootedTD (Fin m)) (W : Finset (Fin m)) :
    ℕ :=
  leanRefinePotConst M k (leanSmallClosureC k) *
    (W.card + ∑ a ∈ D.tree.appendices W, D.tree.height a) * (Nat.log 2 m + 1)

/-- The potential inequality of Lemma 5.1 between the input `D` with prefix `W` and the
output `D'`: for some weight-minimal small closure `X` of `W`, with explored part
`F' = exploration X \ W`, the potential drops by at least `|F'| + ∑_{t ∈ W} height(t)` minus the
slack `refPotSlack`. -/
def RefPotentialDrop {m m' : ℕ} (M k : ℕ) {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (D : RootedTD (Fin m)) (hD : D.IsRootedTD G VG) (W : Finset (Fin m))
    (D' : RootedTD (Fin m')) : Prop :=
  ∃ X : Finset ℕ,
    IsWeightMinimal G VG D W k (leanSmallClosureC k) (fun v => (D.depthFun hD v : ℤ)) X ∧
    ((exploration G VG D W X \ W).card : ℤ) + (∑ t ∈ W, D.tree.height t : ℤ) -
        (refPotSlack M k D W : ℤ) ≤
      (tdPotential (leanDynWidth k) D : ℤ) - (tdPotential (leanDynWidth k) D' : ℤ)

/-- The drop of the potential bounds the explored part: `|F'| ≤ Φ(D) - Φ(D') + slack`. -/
lemma RefPotentialDrop.explored_le {m m' : ℕ} {M k : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD (Fin m)} {hD : D.IsRootedTD G VG} {W : Finset (Fin m)}
    {D' : RootedTD (Fin m')} (h : RefPotentialDrop M k D hD W D') :
    ∃ X : Finset ℕ,
      IsWeightMinimal G VG D W k (leanSmallClosureC k) (fun v => (D.depthFun hD v : ℤ)) X ∧
      (exploration G VG D W X \ W).card + tdPotential (leanDynWidth k) D' ≤
        tdPotential (leanDynWidth k) D + refPotSlack M k D W := by
  obtain ⟨X, hX, hineq⟩ := h
  refine ⟨X, hX, ?_⟩
  have hH : (0 : ℤ) ≤ (∑ t ∈ W, D.tree.height t : ℤ) := by positivity
  wr_omega

/-- The part of the cost of `refRefine` that the drop of the potential does not pay for: the
slack of Lemma 5.1, the size of `W`, and a constant. -/
noncomputable def refRefineWork {m : ℕ} (M k : ℕ) (D : RootedTD (Fin m)) (W : Finset (Fin m)) :
    ℕ :=
  refPotSlack M k D W + W.card + 1

end RefRefineFacts

/-! ## The sizes -/

section RefRefineSizes

/-- Words of scratch per node slot or vertex that `refRefine` may use. It is a closed form in `M`
and `k` that bounds the needs of all its stages: the tables of the closure DP and its scratch, the
torso, the shallow and the expanded decompositions (with their `2 ^ B` subset nodes), the lookup
decomposition of the torso, the profiles and the stacks of the DFS, the graft, and the two
rebuilds. -/
def refRefineScrFactor (M k : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let tw := 2 * k + 1
  let W := leanSmallClosureC k + ell
  (M + 1) * 2 ^ (B + 4) *
    (zetaMaxEntries tw W ell * zetaEntryWords tw W ell + bkMaxStates tw W * bkStateWords tw W +
      zetaEvalScrWords tw W + zetaInsScrWords tw W + clAutWrapScrWords (leanSmallClosureC k) ell +
      witEvalScrWords ell + (W + B + 8) ^ 6)

/-- The scratch of `refRefine` after the zero prefix: `refRefineScrFactor M k` words for each of
the `cap + n + 1` node slots and vertices, so `O_{M, k}(n + 1)`. -/
def refRefineScrWords (M k n : ℕ) : ℕ :=
  refRefineScrFactor M k * (dynCap M k n + n + 1)

/-- The bound on the word size that `refRefine` needs: twice the end of its scratch, so that
each address in the scratch and each number that a stage stores fits in a word. The closure DP
keeps its sums of depths in two digits of base `cap + 1` (`zetaDigits_lt_iff`), so no stored
number is more than linear in `n`. -/
def refRefineWordBound (M k n : ℕ) : ℕ :=
  2 * (refRefineScrWords M k n + n + dynCap M k n + 1)

/-- The work of the stages of `refRefine` on one node: a step of the closure DP and of its
traceback, the tables of the DP, a step of the search for blockages, and an evaluation of the
closure automaton and of the witness automaton with `Q` states. -/
def refRefineNodeWork (k Q : ℕ) : ℕ :=
  let c := leanSmallClosureC k
  let ell := dynEllAut k
  let tw := 2 * k + 1
  let W := c + ell
  let tab := zetaMaxEntries tw W ell
  zetaNodeStepCost tw W c ell tab + zetaTraceStepCost tw W c ell tab + bkMaxNodes W + tab +
    refComputeProfCost c ell + clEvalCost c ell + witEvalCost ell Q + 1

/-- A bound on the number of nodes and entries that the stages of `refRefine` touch for each node
of `W` or of the explored part: the closure `X` has at most `clMaxVerts c ℓ` vertices for each
node of `W`, the lean decomposition of the torso has at most `M` nodes for each vertex of `X`,
the expanded decomposition has `2 ^ B` nodes for each of these, and the bags and the rows of the
edges have at most `B + 1` and `9 (2k + 1) + 9` entries. -/
def refRefineSizeFactor (M k : ℕ) : ℕ :=
  (M + 1) * (clMaxVerts (leanSmallClosureC k) (dynEllAut k) + 1) ^ 2 * 2 ^ (dynBagCap k + 2) *
    (dynBagCap k + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2

/-- The work of `refRefine` for each node of `W` or of the explored part, up to a constant. -/
def refRefineUnit (M k Q : ℕ) : ℕ :=
  refRefineSizeFactor M k * refRefineNodeWork k Q

end RefRefineSizes

/-! ## The specification -/

section RefRefineSpecSec

/-- The input of `refRefine`. The graph `s` with its colors, the formula `φ` of the witness
automaton, the parameters `M` and `k`, the active decomposition `D` on `m` nodes, the prefix `W`
(bottom-up), and the header `hdr` of the dynamic structure on entry. -/
structure RefRefineIn where
  numColors : ℕ
  φ : MSO2Formula numColors
  s : ColoredGraph numColors
  M : ℕ
  k : ℕ
  m : ℕ
  D : AnnotatedTD (Fin m)
  W : List (Fin m)
  hdr : DynHdr

/-- The work of `refRefine` on `d` for each node (`refRefineUnit`), with the number of states of
the witness automaton of `d`. It is irreducible, so that comparisons of credits do not unfold the
automaton. -/
@[irreducible] def RefRefineIn.unit (d : RefRefineIn) : ℕ :=
  refRefineUnit d.M d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates

/-- The credits of `refRefine`, before the constant `K`: the work for each node times the
potential of the input and the work that the drop of the potential does not pay for. -/
noncomputable def RefRefineIn.credits (d : RefRefineIn) : ℕ :=
  d.unit * (tdPotential (leanDynWidth d.k) d.D.toRootedTD +
    refRefineWork d.M d.k d.D.toRootedTD d.W.toFinset)

/-- **Specification of `refRefine`** (`args = [b, pW, |W|, pScr]`), with the constant `K` of its
cost.

* Pre, pure part: the decomposition `D` with the arrays `a`, the node names `nid` and the header
  `d.hdr` is a valid input (`RefDynValid`, so its width may be `leanDynWidth k + 1` on `W`). The
  list `W` is a bottom-up prefix (`RefPrefixOk`). There are fewer than `shrinkT` nodes, so the
  node slots have room for the new nodes. The graph has treewidth at most `k`. The bound `M`
  covers the linear bound `C (2k + 3) + C' * (2k + 2)` of the lean algorithm at width `2k + 1`
  (`leanBudget_linear_of_simple_tw`), so the lean decomposition of the torso of `X` has at most
  `M (|X| + 1)` nodes. The word size is large enough (`refRefineWordBound`).
* Pre, memory: the header and the active arrays (`DynTDCoreHeap`), the names of the nodes of `W`
  at `pW`, the zero prefix of the scratch (`dynScrZeroWords`), and `refRefineScrWords M k n` more
  words of scratch.
* Post: the return value is `0`. For a new header `h'` with the same fixed fields
  (`DynHdr.FixedEq`) and new arrays, the arrays hold a valid decomposition `D'` in the steady
  sense (`DynTDCoreValid`, width at most `leanDynWidth k`, all states exact), and `D'` obeys the
  potential inequality of Lemma 5.1 (`RefPotentialDrop`). The list at `pW` and the scratch
  are as on entry, so the zero prefix is zero again.
* Credits: the pre gets `K * d.credits` credits through `withCost`, and the post gives back
  `K * (d.unit * Φ(D'))` credits. -/
noncomputable def refRefineSpec (ws : ℕ) (C : ℕ → ℕ) (C' K : ℕ) : Spec RefRefineIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pW : ℕ) (pScr : ℕ) (a : DynTDArrays) (nid : Fin d.m → ℕ),
      ⌜args = [b, pW, d.W.length, pScr] ∧
        RefDynValid d.M d.k d.φ d.hdr a d.s d.D nid d.W.toFinset ∧
        RefPrefixOk d.D d.W ∧
        d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        TreewidthAtMost d.s.adj (Finset.range d.s.n) d.k ∧
        C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
        pScr + dynScrZeroWords d.hdr + refRefineWordBound d.M d.k d.s.n < 2 ^ ws⌝ *
      DynTDCoreHeap b d.hdr a d.s d.φ *
      Assn.list pW (d.W.map nid) *
      Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr) (refRefineScrWords d.M d.k d.s.n)
  post := fun d args r =>
    ⨆ (b : ℕ) (pW : ℕ) (pScr : ℕ) (nid : Fin d.m → ℕ) (h' : DynHdr) (a' : DynTDArrays)
      (m' : ℕ) (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ),
      ⌜args = [b, pW, d.W.length, pScr] ∧ r = 0 ∧
        h'.FixedEq d.hdr ∧
        DynTDCoreValid d.M d.k d.φ h' a' d.s D' nid' ∧
        ∃ hD : d.D.toRootedTD.IsRootedTD d.s.adj (Finset.range d.s.n),
          RefPotentialDrop d.M d.k d.D.toRootedTD hD d.W.toFinset D'.toRootedTD⌝ *
      DynTDCoreHeap b h' a' d.s d.φ *
      Assn.list pW (d.W.map nid) *
      Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr) (refRefineScrWords d.M d.k d.s.n) *
      $ ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ)

/-- The potential of the output, times the work for each node, is at most the credits of the
input, by the inequality of Lemma 5.1. -/
lemma RefPotentialDrop.potential_le_credits {d : RefRefineIn} {m' : ℕ} {D' : RootedTD (Fin m')}
    {hD : d.D.toRootedTD.IsRootedTD d.s.adj (Finset.range d.s.n)}
    (h : RefPotentialDrop d.M d.k d.D.toRootedTD hD d.W.toFinset D') :
    d.unit * tdPotential (leanDynWidth d.k) D' ≤ d.credits := by
  obtain ⟨X, -, hle⟩ := h.explored_le
  unfold RefRefineIn.credits refRefineWork
  exact Nat.mul_le_mul_left _ (by wr_omega)

/-- Credits move along a pure fact: if the fact gives `b ≤ a + c`, then `a + c` credits next to it
pay for `b` credits. The four parts `H₁, …, H₄` are the memory of the post of `refRefineSpec`. -/
lemma refCredits_shift {P : Prop} {H₁ H₂ H₃ H₄ : Assn} {a b c : ℤ} (h : P → b ≤ a + c) :
    ⌜P⌝ * H₁ * H₂ * H₃ * H₄ * $ a * $ c ≤ ⌜P⌝ * H₁ * H₂ * H₃ * H₄ * $ b * Assn.gc := by
  rw [show ⌜P⌝ * H₁ * H₂ * H₃ * H₄ * $ a * $ c = ⌜P⌝ * (H₁ * H₂ * H₃ * H₄ * ($ a * $ c)) by
      simp only [mul_assoc],
    show ⌜P⌝ * H₁ * H₂ * H₃ * H₄ * $ b * Assn.gc = ⌜P⌝ * (H₁ * H₂ * H₃ * H₄ * $ b * Assn.gc) by
      simp only [mul_assoc], Assn.pure_mul_le]
  intro hP
  rw [show (⌜P⌝ : Assn) = 1 by simp [hP], one_mul, Assn.credits_mul_credits,
    Assn.credits_sub (a + c) b, ← mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by have := h hP; wr_omega))

/-- **A caller may raise the constant `K`** of `refRefineSpec`: the extra credits
`(K' - K) * d.credits` in the pre cover the extra credits `(K' - K) * (d.unit * Φ(D'))` of the
post, since `d.unit * Φ(D') ≤ d.credits` (`RefPotentialDrop.potential_le_credits`). -/
theorem refRefineSpec_mono {ws : ℕ} {prog : Program} {f : ℕ} {C : ℕ → ℕ} {C' K K' : ℕ}
    (h : Meets ws prog f ((refRefineSpec ws C C' K).withCost fun d _ => K * d.credits))
    (hK : K ≤ K') :
    Meets ws prog f ((refRefineSpec ws C C' K').withCost fun d _ => K' * d.credits) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun d args => ?_⟩
  have hsplit : ((K' * d.credits : ℕ) : ℤ) =
      ((K * d.credits : ℕ) : ℤ) + (((K' - K) * d.credits : ℕ) : ℤ) := by
    have : K' * d.credits = K * d.credits + (K' - K) * d.credits := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hK]
    rw [this]
    push_cast
    ring
  refine ((ht d args).frame ($ (((K' - K) * d.credits : ℕ) : ℤ))).conseq (fun ρ => ?_)
    (fun o ρ => ?_)
  · simp only [Spec.withCost, refRefineSpec]
    rw [hsplit, Assn.credits_add]
    refine le_trans (le_of_eq ?_) (Assn.le_mul_gc _)
    ac_rfl
  · simp only [Spec.withCost, refRefineSpec, Assn.iSup_mul]
    refine iSup_mono fun b => iSup_mono fun pW => iSup_mono fun pScr => iSup_mono fun nid =>
      iSup_mono fun h' => iSup_mono fun a' => iSup_mono fun m' => iSup_mono fun D' =>
      iSup_mono fun nid' => ?_
    refine refCredits_shift ?_
    rintro ⟨-, -, -, -, hD, hdrop⟩
    have hle := hdrop.potential_le_credits
    have := Nat.mul_le_mul_left (K' - K) hle
    have hK' : K' * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) =
        K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) +
          (K' - K) * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hK]
    have hN : K' * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) ≤
        K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) + (K' - K) * d.credits := by
      wr_omega
    exact_mod_cast hN

end RefRefineSpecSec

end MinorDecomp.Dyn
