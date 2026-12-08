module

public import MinorDecomp.Drivers.AlmostLinear
public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Folio.Basic
public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.ApexGridDefs
public import MinorDecomp.Folio.AlmostEmbedExcl
public import MinorDecomp.Bridge.GM16Explicit
public import MinorDecomp.Lean.Contract
public import WordRAM.Module
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
import Mathlib.Computability.Primrec.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# The rows-or-clique step of Lemma 14.1: parameters, `[KPS, Lemma 6.13]`, statement, and contract

This file defines the computable parameter tower, external bounded-replacement hypothesis
`[KPS, Lemma 6.13]`, pure mathematical statements (both model mode and value mode), and Word-RAM
module contract for the rows-or-clique step used in our formalization of **Lemma 14.1** (Section
14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version
of November 27, 2026).

## Main definitions
* **Explicit computable parameter tower**:
  `rowsOrCliqueR`, `rowsOrCliqueA`, `rowsOrCliqueG`, `rowsOrCliqueV`, `rowsOrCliqueW`,
  `rowsOrCliqueB`, `rowsOrCliqueM`, `rowsOrCliqueT`, `rowsOrCliqueD'`, together with the
  structural inequalities (`rowsOrCliqueR_add_half_lt_M`, `rowsOrCliqueA_lt_T`,
  `rowsOrCliqueB_le_T`, `rowsOrCliqueR_lt_T`) and computability proofs.
* **Bounded-order folio-preserving replacement (`KPSLemma613Statement`):**
  The statement of `[KPS, Lemma 6.13]` (cited at):
  for any valid graph `G`, nodup named list `X`, and detail `d`, there is a valid graph `H` of
  order at most `f (|X|, d)` (with `f` computable) having the same detail-`d` folio on `X`
  (and hence the same terminal partitions, `terminalFolioVia_eq_of_folioVia_eq`).
* **Value-mode rows (`IsFolioRows`):** complete, deduplicated list of positive detail-`d` concrete
  rows on `(G, X)`, without witnesses.
* **Word-RAM module contract (`RowsOrCliqueContract`):**
  One deterministic `Module String` serving all `(h ≥ 2, |X|, d)` at run time, with:
  1. `modelEntry` meeting `rowsOrCliqueSpec` (`0 :: encodeFolioTable entries` or `1 :: M.encode`),
  2. `valEntry` meeting `rowsOrCliqueValSpec` (`0 :: encodeConcreteRows rows` or `[1]`),
  3. `fitsEntry` meeting `thresholdFitsSpec3` for the 3-parameter threshold `θ (h, |X|, d)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Explicit computable parameter tower for the rows-or-clique step of Lemma 14.1 -/

/-- Adhesion bound `r(h)` from `[KTW, Theorem 16.3]` (the rows-or-clique step of Lemma 14.1). -/
def rowsOrCliqueR (h : ℕ) : ℕ := gm16Adh h

/-- Apex bound `a(h)` from `[KTW, Theorem 16.3]` (the rows-or-clique step of Lemma 14.1). -/
def rowsOrCliqueA (h : ℕ) : ℕ := gm16Apex h

/-- Euler genus bound `g(h)` from `[KTW, Theorem 16.3]` (the rows-or-clique step of Lemma 14.1). -/
def rowsOrCliqueG (h : ℕ) : ℕ := gm16Genus h

/-- Vortex count bound `v(h)` from `[KTW, Theorem 16.3]` (the rows-or-clique step of Lemma 14.1). -/
def rowsOrCliqueV (h : ℕ) : ℕ := gm16Vortices h

/-- Vortex path-bag order bound `w(h) ≥ 1` from `[KTW, Theorem 16.3]` (the rows-or-clique step of
Lemma 14.1). -/
def rowsOrCliqueW (h : ℕ) : ℕ := gm16BagOrder h

/-- Excluded apex-grid side `b(h) = apexGridExclSide (g h) (v h) (w h)` from the apex-grid exclusion
step of Lemma 14.1 (the rows-or-clique step of Lemma 14.1). -/
def rowsOrCliqueB (h : ℕ) : ℕ :=
  apexGridExclSide (rowsOrCliqueG h) (rowsOrCliqueV h) (rowsOrCliqueW h)

/-- Leanness / adhesion threshold `m(h, |X|) = max (2 * r(h) + 2) (|X| + 1)` (the rows-or-clique
step of Lemma 14.1: `m > |X|` and `r + ⌊(m - 1) / 2⌋ < m`). -/
def rowsOrCliqueM (h a : ℕ) : ℕ :=
  max (2 * rowsOrCliqueR h + 2) (a + 1)

/-- Peeling / grid count threshold `t(h) = max 2 (max (r(h) + 1) (max (a(h) + 1) (b(h))))`
(the rows-or-clique step of Lemma 14.1: `t > a`, `t > r`, `t ≥ b`, `t ≥ 2`). -/
def rowsOrCliqueT (h : ℕ) : ℕ :=
  max 2 (max (rowsOrCliqueR h + 1) (max (rowsOrCliqueA h + 1) (rowsOrCliqueB h)))

/-- Raised detail `d' = max d h` used during the postorder pass so that `K_h`-minors appear as
unrooted rows of detail `h ≤ d'` (the rows-or-clique step of Lemma 14.1). -/
def rowsOrCliqueD' (d h : ℕ) : ℕ := max d h

theorem one_le_rowsOrCliqueW (h : ℕ) : 1 ≤ rowsOrCliqueW h :=
  one_le_gm16BagOrder h

theorem rowsOrCliqueR_add_half_lt_M (h a : ℕ) :
    rowsOrCliqueR h + (rowsOrCliqueM h a - 1) / 2 < rowsOrCliqueM h a := by
  unfold rowsOrCliqueM
  wr_omega

theorem lt_rowsOrCliqueM (h a : ℕ) : a < rowsOrCliqueM h a := by
  unfold rowsOrCliqueM
  wr_omega

theorem one_le_rowsOrCliqueM (h a : ℕ) : 1 ≤ rowsOrCliqueM h a := by
  unfold rowsOrCliqueM
  wr_omega

theorem two_le_rowsOrCliqueT (h : ℕ) : 2 ≤ rowsOrCliqueT h :=
  le_max_left _ _

theorem rowsOrCliqueR_lt_T (h : ℕ) : rowsOrCliqueR h < rowsOrCliqueT h := by
  unfold rowsOrCliqueT
  wr_omega

theorem rowsOrCliqueA_lt_T (h : ℕ) : rowsOrCliqueA h < rowsOrCliqueT h := by
  unfold rowsOrCliqueT
  wr_omega

theorem rowsOrCliqueB_le_T (h : ℕ) : rowsOrCliqueB h ≤ rowsOrCliqueT h := by
  unfold rowsOrCliqueT
  wr_omega

theorem computable_rowsOrCliqueB : Computable rowsOrCliqueB := by
  unfold rowsOrCliqueB rowsOrCliqueG rowsOrCliqueV rowsOrCliqueW
  exact computable_apexGridExclSide.comp
    (Computable.pair computable_gm16Genus
      (Computable.pair computable_gm16Vortices computable_gm16BagOrder))

theorem computable_rowsOrCliqueM :
    Computable (fun x : ℕ × ℕ => rowsOrCliqueM x.1 x.2) := by
  unfold rowsOrCliqueM rowsOrCliqueR
  have h1 : Computable (fun x : ℕ × ℕ => 2 * gm16Adh x.1 + 2) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (computable_gm16Adh.comp Computable.fst))
      (Computable.const 2)
  have h2 : Computable (fun x : ℕ × ℕ => x.2 + 1) :=
    Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)
  have heq : (fun x : ℕ × ℕ => max (2 * gm16Adh x.1 + 2) (x.2 + 1)) =
      fun x => (2 * gm16Adh x.1 + 2) + ((x.2 + 1) - (2 * gm16Adh x.1 + 2)) := by
    funext x; wr_omega
  rw [heq]
  exact Primrec.nat_add.to_comp.comp h1 (Primrec.nat_sub.to_comp.comp h2 h1)

theorem computable_rowsOrCliqueT : Computable rowsOrCliqueT := by
  have hmax {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun n => max (f n) (g n)) := by
    have heq : (fun n => max (f n) (g n)) = fun n => f n + (g n - f n) := by
      funext n; wr_omega
    rw [heq]
    exact Primrec.nat_add.to_comp.comp hf (Primrec.nat_sub.to_comp.comp hg hf)
  unfold rowsOrCliqueT rowsOrCliqueR rowsOrCliqueA
  exact hmax (Computable.const 2)
    (hmax (Primrec.nat_add.to_comp.comp computable_gm16Adh (Computable.const 1))
      (hmax (Primrec.nat_add.to_comp.comp computable_gm16Apex (Computable.const 1))
        computable_rowsOrCliqueB))

theorem computable_rowsOrCliqueD' :
    Computable (fun x : ℕ × ℕ => rowsOrCliqueD' x.1 x.2) := by
  have heq : (fun x : ℕ × ℕ => rowsOrCliqueD' x.1 x.2) = fun x => x.1 + (x.2 - x.1) := by
    funext x; unfold rowsOrCliqueD'; wr_omega
  rw [heq]
  exact Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst)

/-! ## External hypothesis: `[KPS, Lemma 6.13]` (bounded folio-preserving replacement) -/

/-- **`[KPS, Lemma 6.13]` (Bounded-order folio-preserving replacement)** (Section 14):
Given a valid graph `G`, a nodup list `X` of named vertices in `G`, and detail `d`, there is a
valid graph `H` of order at most `f (X.length, d)` (with `f` computable) whose vertices
`0, …, X.length - 1` represent `X[0], …, X[X.length - 1]` with the exact same detail-`d` folio
as `(G, X)`.

The rows-or-clique step's postorder tree pass takes this statement as a hypothesis, and
`kpsLemma613Statement` proves it. -/
def KPSLemma613Statement : Prop :=
  ∃ f : ℕ × ℕ → ℕ, Computable f ∧
    ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d =
          folio G X.toFinset d

/-- Equality of detail-`d` folios along an injective map implies equality of realized terminal
partitions (since every terminal partition has detail `0 ≤ d`; the rows-or-clique step of Lemma
14.1). -/
theorem terminalFolioVia_eq_of_folioVia_eq {G H : Graph} {X : Finset ℕ}
    {φ : ℕ → ℕ} {hinj : Set.InjOn φ X} {d : ℕ}
    (hfol : folioVia H X φ hinj d = folio G X d) :
    terminalFolioVia H X φ hinj = terminalFolio G X := by
  rw [← folioVia_id G X d, folioVia_eq_iff] at hfol
  rw [← terminalFolioVia_id G X, terminalFolioVia_eq_iff]
  intro R hR
  exact hfol R (by rw [hR.2]; exact Nat.zero_le d)

/-! ## Pure mathematical statements of the rows-or-clique step of Lemma 14.1 (model mode and value
mode) -/

/-- `rows` is a complete, deduplicated list of all positive detail-`d` concrete rows on `(G, X)`
without model witnesses (value mode of the rows-or-clique step of Lemma 14.1). -/
def IsFolioRows (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ)
    (rows : List ConcreteRow) : Prop :=
  (∀ R ∈ rows, ∃ hR : R.IsValid X.length, R.detail ≤ d ∧ (R.toRow X hnd hR).HasModel G) ∧
  (∀ i (hi : i < rows.length) j (hj : j < rows.length), i ≠ j →
    ∀ (hRi : (rows[i]'hi).IsValid X.length) (hRj : (rows[j]'hj).IsValid X.length),
      (⟦(rows[i]'hi).toRow X hnd hRi⟧ : RowClass X.toFinset) ≠
        ⟦(rows[j]'hj).toRow X hnd hRj⟧) ∧
  (∀ c ∈ folio G X.toFinset d,
    ∃ R ∈ rows, ∃ hR : R.IsValid X.length, ⟦R.toRow X hnd hR⟧ = c)

/-- Stripping witnesses from a complete folio table yields a valid value-mode row list. -/
theorem IsFolioTable.toIsFolioRows {G : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {entries : List (ConcreteRow × RowWitness)} (h : IsFolioTable G X hnd d entries) :
    IsFolioRows G X hnd d (entries.map Prod.fst) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hR
    obtain ⟨hv, hdet, hw⟩ := h.1 e he
    exact ⟨hv, hdet, ⟨RowWitness.toRowModel hnd hv hw⟩⟩
  · intro i hi j hj hij hRi hRj
    have hi' : i < entries.length := by simpa using hi
    have hj' : j < entries.length := by simpa using hj
    simpa [List.getElem_map] using h.2.1 i hi' j hj' hij (by simpa using hRi) (by simpa using hRj)
  · intro c hc
    obtain ⟨e, he, hR, hEq⟩ := h.2.2 c hc
    exact ⟨e.1, List.mem_map_of_mem he, hR, hEq⟩

/-! ## Word-RAM module contract for the rows-or-clique step of Lemma 14.1 (`RowsOrCliqueContract`)
-/

/-- Valid encoded output of the rows-or-clique step of Lemma 14.1 in **model mode**:
* `0 :: encodeFolioTable entries`: every positive detail-`d` row on `(G, X)` with an original
  branch-tree and joining-edge witness;
* `1 :: M.encode`: a `K_h`-minor model `M` in `G`. -/
def IsRowsOrCliqueAnswer (G : Graph) (X : List ℕ) (d h : ℕ) (out : List ℕ) : Prop :=
  (∃ (entries : List (ConcreteRow × RowWitness)) (hnd : X.Nodup),
    out = 0 :: encodeFolioTable entries ∧ IsFolioTable G X hnd d entries) ∨
  (∃ M : MinorModel,
    out = 1 :: M.encode ∧ M.IsModel (completeGraph h) G)

/-- Valid encoded output of the rows-or-clique step of Lemma 14.1 in **value mode** ("In value mode,
the rows have no models and the clique branch returns only a yes-flag"):
* `0 :: encodeConcreteRows rows`: every positive detail-`d` row on `(G, X)` without models;
* `[1]`: yes-flag certifying `(completeGraph h).HasMinor G`. -/
def IsRowsOrCliqueValAnswer (G : Graph) (X : List ℕ) (d h : ℕ) (out : List ℕ) : Prop :=
  (∃ (rows : List ConcreteRow) (hnd : X.Nodup),
    out = 0 :: encodeConcreteRows rows ∧ IsFolioRows G X hnd d rows) ∨
  (out = [1] ∧ (completeGraph h).HasMinor G)

/-- Word-RAM specification of the rows-or-clique step of Lemma 14.1 in **model mode**
(`rowsOrCliqueSpec`). Arguments: `[h, d, g, xPtr, X.length, hp]`, budget
`T (h, X.length, d) G.size`. -/
def rowsOrCliqueSpec (w : ℕ) (T : ℕ × ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, X, d, h, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ),
    ⌜args = [h, d, g, xPtr, X.length, hp] ∧
      2 ≤ h ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      hp + T (h, X.length, d) G.size + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.free hp (T (h, X.length, d) G.size + r) * $ (T (h, X.length, d) G.size : ℤ)
  post := fun (G, X, d, h, r) args v => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [h, d, g, xPtr, X.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ hp + T (h, X.length, d) G.size ∧
      IsRowsOrCliqueAnswer G X d h out⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v r

/-- Word-RAM specification of the rows-or-clique step of Lemma 14.1 in **value mode**
(`rowsOrCliqueValSpec`). Arguments: `[h, d, g, xPtr, X.length, hp]`, budget
`T (h, X.length, d) G.size`. -/
def rowsOrCliqueValSpec (w : ℕ) (T : ℕ × ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, X, d, h, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ),
    ⌜args = [h, d, g, xPtr, X.length, hp] ∧
      2 ≤ h ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      hp + T (h, X.length, d) G.size + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.free hp (T (h, X.length, d) G.size + r) * $ (T (h, X.length, d) G.size : ℤ)
  post := fun (G, X, d, h, r) args v => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [h, d, g, xPtr, X.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ hp + T (h, X.length, d) G.size ∧
      IsRowsOrCliqueValAnswer G X d h out⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v r

/-- **Word-RAM module contract for the rows-or-clique step of Lemma 14.1 (`RowsOrCliqueContract`):**
one deterministic `Module String` `mod` for all `(h ≥ 2, |X|, d)` with `AlmostLinear` time bound
`T`, model-mode entry `modelEntry`, value-mode entry `valEntry`, and 3-parameter threshold tester
`fitsEntry`. -/
def RowsOrCliqueContract : Prop :=
  ∃ (T : ℕ × ℕ × ℕ → ℕ → ℕ) (θ : ℕ × ℕ × ℕ → ℕ) (dSpace dFits : ℕ)
    (T_f : ℕ × ℕ × ℕ → ℕ → ℕ),
    AlmostLinear T ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ h a d N, θ (h, a, d) ≤ N → T (h, a, d) N ≤ (N + 2) ^ dSpace) ∧
    ∃ (mod : Module String) (modelEntry valEntry fitsEntry : String),
      mod.NoRand ∧ mod.names.Nodup ∧
      modelEntry ∈ mod.names ∧ valEntry ∈ mod.names ∧ fitsEntry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx modelEntry) (rowsOrCliqueSpec w T) ∧
        Meets w prog (idx valEntry) (rowsOrCliqueValSpec w T) ∧
        Meets w prog (idx fitsEntry) (thresholdFitsSpec3 w θ dFits T_f)

end MinorDecomp
