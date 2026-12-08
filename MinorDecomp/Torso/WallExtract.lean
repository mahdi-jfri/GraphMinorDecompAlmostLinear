module

public import MinorDecomp.Drivers.SurfaceContract
public import MinorDecomp.Folio.Contract
public import MinorDecomp.Planar.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Top-row rooted grid rows and wall-subdivision extraction (`WallExtract`)

This file formalizes two self-contained pieces used in the proof and Word-RAM algorithm of
**Lemma 5.1** (Section 5) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **Allowed rows for `RootedMinor` (`topRowGridAllowed g a`):** all valid `ConcreteRow`s on
   `grid g g` with `a` names in which every top-row vertex `0, …, g - 1` carries at least one name
   (so `detail ≤ g * g - g`). Any `MinorModel` of `grid g g` in `J` whose top row meets `Z` yields
   a `RowModel` for some `R ∈ topRowGridAllowed g Z.length` (`exists_topRowGridAllowed_of_minorModel`).
2. **Wall-subdivision extraction from branch arms (`wallOfBranchArms`, `wall_of_branch_arms`):**
   Given a `RowWitness` of a row `R` with `R.graph = grid (2 * Q) (2 * Q)` (`Q ≥ 2`) whose top row
   is named from `Z`, keep the elementary wall edges in the top `Q` rows, joined through branch
   medians by internally disjoint branch arms to the joining-edge contacts. This
   produces a `LabelledWall` `W` (`W.IsWall J Q`) whose `Q` full rows are pairwise disjoint and
   connected in `J`, together with `2 * Q - 2` pairwise disjoint connected columns `Col j` each
   containing a vertex of `Z` and meeting every full row `W.rowVerts i`.
-/

namespace MinorDecomp

open SimpleGraph

/-! ## Section 1: Allowed rows `topRowGridAllowed` -/

@[expose] public section

/-- Build the `ConcreteRow` on `grid g g` with `a` name positions encoded by base-`(g * g + 1)`
digit string `code`: name `i < a` is placed at vertex `(code / (g * g + 1) ^ i) % (g * g + 1)` if
that digit is `< g * g`, and left unused if it equals `g * g`. -/
def gridRowOfCode (g a code : ℕ) : ConcreteRow where
  graph := grid g g
  labels :=
    (List.range (g * g)).map fun u =>
      (List.range a).filter fun i => (code / (g * g + 1) ^ i) % (g * g + 1) == u

/-- Whether every top-row vertex `0, …, g - 1` of `R` carries at least one name. -/
def topRowNamed (g : ℕ) (R : ConcreteRow) : Bool :=
  (List.range g).all fun c => !(R.labels.getD c []).isEmpty

/-- All valid `ConcreteRow`s on `grid g g` with `a` names where every top-row vertex receives at
least one name ("Ask `RootedMinor` for a `g`-square grid with a name in every
top-row branch. Allow all assignments of the other names, including no assignment."). -/
def topRowGridAllowed (g a : ℕ) : List ConcreteRow :=
  ((List.range ((g * g + 1) ^ a)).map (gridRowOfCode g a)).filter (topRowNamed g)

end

private lemma gridRowOfCode_isValid (g a code : ℕ) :
    (gridRowOfCode g a code).IsValid a := by
  refine ⟨grid_isSimple g g, by simp [gridRowOfCode, grid], ?_, ?_⟩
  · intro u hu
    have hu' : u < g * g := hu
    have hget : (gridRowOfCode g a code).labels.getD u [] =
        (List.range a).filter fun i => (code / (g * g + 1) ^ i) % (g * g + 1) == u := by
      simp [gridRowOfCode, hu']
    rw [hget]
    exact ⟨List.nodup_range.filter _, fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1⟩
  · intro u hu v hv hne
    have hgu : (gridRowOfCode g a code).labels.getD u [] =
        (List.range a).filter fun i => (code / (g * g + 1) ^ i) % (g * g + 1) == u := by
      simp [gridRowOfCode, show u < g * g from hu]
    have hgv : (gridRowOfCode g a code).labels.getD v [] =
        (List.range a).filter fun i => (code / (g * g + 1) ^ i) % (g * g + 1) == v := by
      simp [gridRowOfCode, show v < g * g from hv]
    rw [hgu, hgv]
    refine Finset.disjoint_left.mpr fun i hiu hiv => ?_
    have h1 := beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hiu)).2
    have h2 := beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hiv)).2
    exact hne (h1.symm.trans h2)

/-- Base-`B` encoding of a digit function `f : Fin a → ℕ` (`∀ i, f i < B`). -/
private def encodeDigits (B : ℕ) : ∀ (a : ℕ), (Fin a → ℕ) → ℕ
  | 0, _ => 0
  | a + 1, f => f ⟨0, by wr_omega⟩ + B * encodeDigits B a (fun i => f i.succ)

private lemma encodeDigits_lt {B : ℕ} (hB : 0 < B) :
    ∀ (a : ℕ) (f : Fin a → ℕ), (∀ i, f i < B) → encodeDigits B a f < B ^ a
  | 0, _, _ => by simp [encodeDigits]
  | a + 1, f, hf => by
    have ih := encodeDigits_lt hB a (fun i => f i.succ) (fun i => hf i.succ)
    have h0 := hf ⟨0, by wr_omega⟩
    dsimp only [encodeDigits]
    rw [pow_succ']
    have h1 : B * encodeDigits B a (fun i => f i.succ) + B ≤ B * B ^ a := by
      have : encodeDigits B a (fun i => f i.succ) + 1 ≤ B ^ a := ih
      calc B * encodeDigits B a (fun i => f i.succ) + B
          = B * (encodeDigits B a (fun i => f i.succ) + 1) := by ring
        _ ≤ B * B ^ a := Nat.mul_le_mul_left B this
    wr_omega

private lemma encodeDigits_digit {B : ℕ} (hB : 0 < B) :
    ∀ (a : ℕ) (f : Fin a → ℕ), (∀ i, f i < B) →
      ∀ (i : Fin a), (encodeDigits B a f / B ^ i.1) % B = f i
  | 0, _, _, i => Fin.elim0 i
  | a + 1, f, hf, i => by
    cases i using Fin.cases with
    | zero =>
      simp only [encodeDigits, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hf ⟨0, by wr_omega⟩)
    | succ j =>
      have h0 := hf ⟨0, by wr_omega⟩
      simp only [encodeDigits, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, Nat.zero_add]
      exact encodeDigits_digit hB a (fun k => f k.succ) (fun k => hf k.succ) j

public section

/-- Every row in `topRowGridAllowed g a` is valid on `a` names, has underlying graph `grid g g`,
has detail at most `g * g - g`, and assigns at least one name to every top-row vertex `c < g`. -/
theorem topRowGridAllowed_valid {g a : ℕ} (_hg : 1 ≤ g) {R : ConcreteRow}
    (hR : R ∈ topRowGridAllowed g a) :
    R.IsValid a ∧ R.detail ≤ g * g - g ∧ R.graph = grid g g ∧
      ∀ c < g, R.labels.getD c [] ≠ [] := by
  rcases List.mem_filter.mp hR with ⟨hmap, htop⟩
  rcases List.mem_map.mp hmap with ⟨code, _, rfl⟩
  have hval := gridRowOfCode_isValid g a code
  have hnamed : ∀ c < g, (gridRowOfCode g a code).labels.getD c [] ≠ [] := by
    intro c hc
    have h1 := List.all_eq_true.mp htop c (List.mem_range.mpr hc)
    simpa [List.isEmpty_iff] using h1
  refine ⟨hval, ?_, rfl, hnamed⟩
  -- `detail` counts vertices in `0 .. g*g - 1` with empty labels; every `c < g` is nonempty.
  unfold ConcreteRow.detail
  change ((List.range (g * g)).filter fun u => ((gridRowOfCode g a code).labels.getD u []).isEmpty).length ≤ g * g - g
  have hsub : ((List.range (g * g)).filter fun u => ((gridRowOfCode g a code).labels.getD u []).isEmpty).toFinset ⊆
      Finset.range (g * g) \ Finset.range g := by
    intro u hu
    rcases List.mem_filter.mp (List.mem_toFinset.mp hu) with ⟨hur, hemp⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (List.mem_range.mp hur), fun hlt => ?_⟩
    exact hnamed u (Finset.mem_range.mp hlt) (List.isEmpty_iff.mp hemp)
  have hnd : ((List.range (g * g)).filter fun u =>
      ((gridRowOfCode g a code).labels.getD u []).isEmpty).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc _ ≤ (Finset.range (g * g) \ Finset.range g).card := Finset.card_le_card hsub
    _ = g * g - g := by
      have hgle : g ≤ g * g := Nat.le_mul_self g
      rw [Finset.card_sdiff_of_subset (Finset.range_mono hgle), Finset.card_range, Finset.card_range]

/-- Any `MinorModel` of `grid g g` in `J` (`1 ≤ g`) whose top row meets `Z.toFinset` yields a
`RowModel` for some `R ∈ topRowGridAllowed g Z.length`. -/
theorem exists_topRowGridAllowed_of_minorModel {J : Graph} {Z : List ℕ} (hnd : Z.Nodup)
    {g : ℕ} (_hg : 1 ≤ g) {M : MinorModel} (hM : MinorModel.IsModel (grid g g) J M)
    (htop : ∀ c < g, ∃ z ∈ Z.toFinset, z ∈ M.branchSet (gridVertex g 0 c)) :
    ∃ (R : ConcreteRow) (_ : R ∈ topRowGridAllowed g Z.length) (hR : R.IsValid Z.length),
      Nonempty (RowModel J (R.toRow Z hnd hR)) := by
  classical
  let B := g * g + 1
  have hB : 0 < B := by dsimp [B]; wr_omega
  let assign : Fin Z.length → ℕ := fun i =>
    if h : ∃ u < g * g, Z.getD i.1 0 ∈ M.branchSet u then h.choose else g * g
  have hassign_lt : ∀ i, assign i < B := fun i => by
    dsimp [assign, B]; split_ifs with h
    · have := h.choose_spec.1; wr_omega
    · wr_omega
  have hassign_iff : ∀ (i : Fin Z.length) (u : ℕ), u < g * g →
      (assign i = u ↔ Z.getD i.1 0 ∈ M.branchSet u) := by
    intro i u hu
    dsimp [assign]
    split_ifs with h
    · constructor
      · intro heq; rw [← heq]; exact h.choose_spec.2
      · intro hmem
        by_contra hne
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ h.choose_spec.1 _ hu hne)
          h.choose_spec.2 hmem
    · constructor
      · intro heq; wr_omega
      · intro hmem; exact absurd ⟨u, hu, hmem⟩ h
  let code := encodeDigits B Z.length assign
  have hcode_lt : code < B ^ Z.length := encodeDigits_lt hB Z.length assign hassign_lt
  let R := gridRowOfCode g Z.length code
  have hR_val : R.IsValid Z.length := gridRowOfCode_isValid g Z.length code
  have hlabel_iff : ∀ (u : ℕ) (hu : u < g * g) (i : ℕ),
      i ∈ R.labels.getD u [] ↔ ∃ hi : i < Z.length, Z.getD i 0 ∈ M.branchSet u := by
    intro u hu i
    have hget : R.labels.getD u [] =
        (List.range Z.length).filter fun j => (code / B ^ j) % B == u := by
      simp [R, gridRowOfCode, B, hu]
    rw [hget, List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hi, hdig⟩
      refine ⟨hi, (hassign_iff ⟨i, hi⟩ u hu).mp ?_⟩
      simpa [code] using (encodeDigits_digit hB Z.length assign hassign_lt ⟨i, hi⟩).symm.trans hdig
    · rintro ⟨hi, hmem⟩
      refine ⟨hi, ?_⟩
      have h1 := encodeDigits_digit hB Z.length assign hassign_lt ⟨i, hi⟩
      exact h1.trans ((hassign_iff ⟨i, hi⟩ u hu).mpr hmem)
  have hR_mem : R ∈ topRowGridAllowed g Z.length := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨code, List.mem_range.mpr hcode_lt, rfl⟩, ?_⟩
    refine List.all_eq_true.mpr fun c hc => ?_
    have hc' : c < g := List.mem_range.mp hc
    have hcg : c < g * g := lt_of_lt_of_le hc' (Nat.le_mul_self g)
    obtain ⟨z, hzZ, hzB⟩ := htop c hc'
    have hz_mem : z ∈ Z := List.mem_toFinset.mp hzZ
    let idx := Z.idxOf z
    have hidx_lt : idx < Z.length := List.idxOf_lt_length_of_mem hz_mem
    have hget_z : Z.getD idx 0 = z := getD_idxOf_of_mem hz_mem
    have hgv : gridVertex g 0 c = c := by simp [gridVertex]
    have hidx_in : idx ∈ R.labels.getD c [] :=
      (hlabel_iff c hcg idx).mpr ⟨hidx_lt, by rw [hget_z, ← hgv]; exact hzB⟩
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem hidx_in
  refine ⟨R, hR_mem, hR_val, ⟨?_⟩⟩
  refine {
    branch := fun u => (M.branch.getD u.1 []).toFinset
    branch_subset := fun u v hv => hM.2.2.1 u.1 u.2 v (List.mem_toFinset.mp hv)
    branch_connected := fun u => by
      have hcoe : (((M.branch.getD u.1 []).toFinset : Finset ℕ) : Set ℕ) = M.branchSet u.1 := by
        ext v; simp [MinorModel.branchSet]
      rw [hcoe]; exact hM.2.2.2.1 u.1 u.2
    branch_disjoint := fun u v huv => Finset.disjoint_left.mpr fun w hwu hwv =>
      Set.disjoint_left.mp (hM.2.2.2.2.1 u.1 u.2 v.1 v.2 (Fin.val_ne_of_ne huv))
        (List.mem_toFinset.mp hwu) (List.mem_toFinset.mp hwv)
    branch_inter_names := fun u => by
      ext v
      simp only [Finset.mem_inter, List.mem_toFinset, ConcreteRow.toRow, List.mem_map]
      constructor
      · rintro ⟨hvB, hvZ⟩
        refine ⟨Z.idxOf v, ?_, getD_idxOf_of_mem hvZ⟩
        exact (hlabel_iff u.1 u.2 (Z.idxOf v)).mpr
          ⟨List.idxOf_lt_length_of_mem hvZ, by rw [getD_idxOf_of_mem hvZ]; exact hvB⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨hilt, hmem⟩ := (hlabel_iff u.1 u.2 i).mp hi
        exact ⟨hmem, by rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem hilt⟩
    has_join := fun u v huv => by
      rcases huv with ⟨hne, e, he, hdir⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      rcases hM.2.2.2.2.2 ⟨j, hj⟩ with ⟨hk, a, ha, b, hb, hjoins⟩
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨M.edge.getD j 0, hk⟩, a, List.mem_toFinset.mpr (h1 ▸ ha),
          b, List.mem_toFinset.mpr (h2 ▸ hb), hjoins⟩
      · exact ⟨⟨M.edge.getD j 0, hk⟩, b, List.mem_toFinset.mpr (h2 ▸ hb),
          a, List.mem_toFinset.mpr (h1 ▸ ha), Or.symm hjoins⟩
  }

end

/-! ## Section 2: Tree paths and medians in a branch spanning tree -/

private lemma headD_eq_head' {α : Type*} (l : List α) (d : α) (hl : l ≠ []) :
    l.headD d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

private lemma getLastD_eq_getLast' {α : Type*} (l : List α) (d : α) (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a xs =>
    induction xs generalizing a with
    | nil => rfl
    | cons b ys ih => exact ih b (by simp)

/-- Reverse a valid `Path` in `J`. -/
@[expose] public def reversePath (P : Path) : Path :=
  ⟨P.verts.reverse, P.edges.reverse⟩

private lemma reversePath_isPathIn {J : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn J V E) :
    (reversePath P).IsPathIn J V E ∧
    (reversePath P).first = P.last ∧
    (reversePath P).last = P.first ∧
    (∀ v, v ∈ (reversePath P).verts ↔ v ∈ P.verts) := by
  have hlen : P.edges.length + 1 = P.verts.length := hP.2.2.1
  refine ⟨⟨by simp [reversePath, hP.1], List.nodup_reverse.mpr hP.2.1,
      by simp [reversePath, hlen], fun v hv => hP.2.2.2.1 v (List.mem_reverse.mp hv), ?_⟩,
    ?_, ?_, fun v => List.mem_reverse⟩
  · intro i
    have hi : i.1 < P.edges.length := by simpa [reversePath] using i.2
    let k : ℕ := P.edges.length - 1 - i.1
    have hk : k < P.edges.length := by wr_omega
    obtain ⟨hlt, heE, hj⟩ := hP.2.2.2.2 ⟨k, hk⟩
    have hedge_eq : (reversePath P).edges[i] = P.edges[k]'hk := by
      change (reversePath P).edges[i.1]'i.2 = P.edges[k]'hk
      simp only [reversePath, List.getElem_reverse]; congr 1
    refine ⟨hedge_eq.symm ▸ hlt, hedge_eq.symm ▸ heE, ?_⟩
    have h1 : (reversePath P).verts.getD i.1 0 = P.verts.getD (k + 1) 0 := by
      have hi1 : i.1 < (reversePath P).verts.length := by simp [reversePath]; wr_omega
      have hk1 : k + 1 < P.verts.length := by wr_omega
      rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hk1]
      simp only [reversePath, List.getElem_reverse]; congr 1; wr_omega
    have h2 : (reversePath P).verts.getD (i.1 + 1) 0 = P.verts.getD k 0 := by
      have hi2 : i.1 + 1 < (reversePath P).verts.length := by simp [reversePath]; wr_omega
      have hk0 : k < P.verts.length := by wr_omega
      rw [List.getD_eq_getElem _ _ hi2, List.getD_eq_getElem _ _ hk0]
      simp only [reversePath, List.getElem_reverse]; congr 1; wr_omega
    rw [h1, h2]
    have hjeq : J.edge ⟨(reversePath P).edges[i], hedge_eq.symm ▸ hlt⟩ = J.edge ⟨P.edges[k]'hk, hlt⟩ := by
      congr 1; exact Fin.ext hedge_eq
    rw [hjeq]; exact Or.symm hj
  · simp only [Path.first, Path.last, reversePath]
    have hneR : P.verts.reverse ≠ [] := by simp [hP.1]
    rw [headD_eq_head' _ 0 hneR, List.head_reverse, getLastD_eq_getLast' _ 0 hP.1]
  · simp only [Path.first, Path.last, reversePath]
    have hneR : P.verts.reverse ≠ [] := by simp [hP.1]
    rw [getLastD_eq_getLast' _ 0 hneR, List.getLast_reverse, headD_eq_head' _ 0 hP.1]

/-- Concatenate two disjoint valid `Path`s `P₁` and `P₂` via a joining edge `eid` between
`P₁.last` and `P₂.first`. -/
@[expose] public def joinPaths (P₁ : Path) (eid : ℕ) (P₂ : Path) : Path :=
  ⟨P₁.verts ++ P₂.verts, P₁.edges ++ eid :: P₂.edges⟩

private lemma joinPaths_isPathIn {J : Graph} {V E : Set ℕ} {P₁ P₂ : Path} {eid : ℕ}
    (hP₁ : P₁.IsPathIn J V E) (hP₂ : P₂.IsPathIn J V E)
    (hdisj : ∀ v ∈ P₁.verts, v ∉ P₂.verts)
    (heid : eid < J.m) (heidE : eid ∈ E)
    (hjoin : Joins (J.edge ⟨eid, heid⟩) P₁.last P₂.first) :
    (joinPaths P₁ eid P₂).IsPathIn J V E ∧
    (joinPaths P₁ eid P₂).first = P₁.first ∧
    (joinPaths P₁ eid P₂).last = P₂.last ∧
    (∀ v, v ∈ (joinPaths P₁ eid P₂).verts ↔ v ∈ P₁.verts ∨ v ∈ P₂.verts) ∧
    (∀ v ∈ (joinPaths P₁ eid P₂).inner,
      (v ∈ P₁.verts ∧ v ≠ P₁.first) ∨ (v ∈ P₂.verts ∧ v ≠ P₂.last)) := by
  have hlen1 := hP₁.2.2.1
  have hlen2 := hP₂.2.2.1
  have hnd : (P₁.verts ++ P₂.verts).Nodup :=
    List.nodup_append.mpr ⟨hP₁.2.1, hP₂.2.1, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hfirst : (joinPaths P₁ eid P₂).first = P₁.first := by
    simp only [Path.first, joinPaths]
    cases hp1 : P₁.verts with
    | nil => exact absurd hp1 hP₁.1
    | cons x xs => simp
  have hlast : (joinPaths P₁ eid P₂).last = P₂.last := by
    simp only [Path.last, joinPaths]
    have hneA : P₁.verts ++ P₂.verts ≠ [] := by simp [hP₂.1]
    rw [getLastD_eq_getLast' _ 0 hneA, List.getLast_append_of_ne_nil _ hP₂.1,
      getLastD_eq_getLast' _ 0 hP₂.1]
  have hP2_zero : P₂.verts[0]'(by wr_omega) = P₂.first := by
    rw [Path.first, headD_eq_head' _ 0 hP₂.1, List.head_eq_getElem_zero]
  refine ⟨⟨by simp [joinPaths, hP₁.1], hnd, by simp [joinPaths]; wr_omega,
      fun v hv => by
        rcases List.mem_append.mp hv with h | h
        · exact hP₁.2.2.2.1 v h
        · exact hP₂.2.2.2.1 v h,
      fun i => by
        by_cases hlt1 : i.1 < P₁.edges.length
        · obtain ⟨h1, h2, h3⟩ := hP₁.2.2.2.2 ⟨i.1, hlt1⟩
          have heq : (joinPaths P₁ eid P₂).edges[i] = P₁.edges[i.1]'hlt1 := by
            change (joinPaths P₁ eid P₂).edges[i.1]'i.2 = P₁.edges[i.1]'hlt1
            simp [joinPaths, List.getElem_append_left hlt1]
          have hv1 : (joinPaths P₁ eid P₂).verts.getD i.1 0 = P₁.verts.getD i.1 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [joinPaths]; wr_omega),
              List.getD_eq_getElem _ _ (by wr_omega)]
            simp [joinPaths, List.getElem_append_left (by wr_omega : i.1 < P₁.verts.length)]
          have hv2 : (joinPaths P₁ eid P₂).verts.getD (i.1 + 1) 0 = P₁.verts.getD (i.1 + 1) 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [joinPaths]; wr_omega),
              List.getD_eq_getElem _ _ (by wr_omega)]
            simp [joinPaths, List.getElem_append_left (by wr_omega : i.1 + 1 < P₁.verts.length)]
          refine ⟨heq.symm ▸ h1, heq.symm ▸ h2, ?_⟩
          rw [hv1, hv2]
          have : J.edge ⟨(joinPaths P₁ eid P₂).edges[i], heq.symm ▸ h1⟩ = J.edge ⟨P₁.edges[i.1]'hlt1, h1⟩ := by
            congr 1; exact Fin.ext heq
          rw [this]; exact h3
        · by_cases heq1 : i.1 = P₁.edges.length
          · have heq : (joinPaths P₁ eid P₂).edges[i] = eid := by
              change (joinPaths P₁ eid P₂).edges[i.1]'i.2 = eid
              simp only [joinPaths, List.getElem_append_right (by wr_omega : P₁.edges.length ≤ i.1)]
              have h0 : i.1 - P₁.edges.length = 0 := by wr_omega
              simp [h0]
            have hv1 : (joinPaths P₁ eid P₂).verts.getD i.1 0 = P₁.last := by
              rw [List.getD_eq_getElem _ _ (by simp [joinPaths]; wr_omega)]
              simp only [joinPaths, List.getElem_append_left (by wr_omega : i.1 < P₁.verts.length)]
              rw [Path.last, getLastD_eq_getLast' _ 0 hP₁.1, List.getLast_eq_getElem]
              congr 1; wr_omega
            have hv2 : (joinPaths P₁ eid P₂).verts.getD (i.1 + 1) 0 = P₂.first := by
              rw [List.getD_eq_getElem _ _ (by simp [joinPaths]; wr_omega)]
              simp only [joinPaths, List.getElem_append_right (by wr_omega : P₁.verts.length ≤ i.1 + 1)]
              have h0 : i.1 + 1 - P₁.verts.length = 0 := by wr_omega
              simpa [h0] using hP2_zero
            refine ⟨heq.symm ▸ heid, heq.symm ▸ heidE, ?_⟩
            rw [hv1, hv2]
            have : J.edge ⟨(joinPaths P₁ eid P₂).edges[i], heq.symm ▸ heid⟩ = J.edge ⟨eid, heid⟩ := by
              congr 1; exact Fin.ext heq
            rw [this]; exact hjoin
          · let j := i.1 - (P₁.edges.length + 1)
            have hj : j < P₂.edges.length := by have := i.2; simp [joinPaths] at this; wr_omega
            obtain ⟨h1, h2, h3⟩ := hP₂.2.2.2.2 ⟨j, hj⟩
            have heq : (joinPaths P₁ eid P₂).edges[i] = P₂.edges[j]'hj := by
              change (joinPaths P₁ eid P₂).edges[i.1]'i.2 = P₂.edges[j]'hj
              simp only [joinPaths, List.getElem_append_right (by wr_omega : P₁.edges.length ≤ i.1)]
              have hsub : i.1 - P₁.edges.length = j + 1 := by wr_omega
              simp [hsub]
            have hv1 : (joinPaths P₁ eid P₂).verts.getD i.1 0 = P₂.verts.getD j 0 := by
              rw [List.getD_eq_getElem _ _ (by simp [joinPaths]; wr_omega),
                List.getD_eq_getElem _ _ (by wr_omega)]
              simp only [joinPaths, List.getElem_append_right (by wr_omega : P₁.verts.length ≤ i.1)]
              congr 1; wr_omega
            have hv2 : (joinPaths P₁ eid P₂).verts.getD (i.1 + 1) 0 = P₂.verts.getD (j + 1) 0 := by
              rw [List.getD_eq_getElem _ _ (by simp [joinPaths]; wr_omega),
                List.getD_eq_getElem _ _ (by wr_omega)]
              simp only [joinPaths, List.getElem_append_right (by wr_omega : P₁.verts.length ≤ i.1 + 1)]
              congr 1; wr_omega
            refine ⟨heq.symm ▸ h1, heq.symm ▸ h2, ?_⟩
            rw [hv1, hv2]
            have : J.edge ⟨(joinPaths P₁ eid P₂).edges[i], heq.symm ▸ h1⟩ = J.edge ⟨P₂.edges[j]'hj, h1⟩ := by
              congr 1; exact Fin.ext heq
            rw [this]; exact h3⟩,
    hfirst, hlast, fun v => List.mem_append, ?_⟩
  intro v hv
  have hv_mem : v ∈ (joinPaths P₁ eid P₂).verts :=
    List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
  have hnd' : (joinPaths P₁ eid P₂).verts.Nodup := hnd
  have hne_first : v ≠ P₁.first := by
    intro heq
    cases hp : (joinPaths P₁ eid P₂).verts with
    | nil => simp [Path.inner, hp] at hv
    | cons x xs =>
      have hx : x = P₁.first := by rw [← hfirst, Path.first, hp]; rfl
      rw [hp, List.nodup_cons] at hnd'
      have hv_xs : v ∈ xs := List.mem_of_mem_dropLast (by simpa [Path.inner, hp] using hv)
      exact hnd'.1 (by rw [hx, ← heq]; exact hv_xs)
  have hne_last : v ≠ P₂.last := by
    intro heq
    have hneA : (joinPaths P₁ eid P₂).verts ≠ [] := by simp [joinPaths, hP₁.1]
    have hsplit : (joinPaths P₁ eid P₂).verts =
        (joinPaths P₁ eid P₂).verts.dropLast ++ [P₂.last] := by
      have hgl : (joinPaths P₁ eid P₂).verts.getLast hneA = P₂.last := by
        rw [← hlast, Path.last, getLastD_eq_getLast' _ 0 hneA]
      conv_lhs => rw [← List.dropLast_append_getLast hneA, hgl]
    rw [hsplit, List.nodup_append] at hnd'
    have hv_dl : v ∈ (joinPaths P₁ eid P₂).verts.dropLast := by
      cases hp : (joinPaths P₁ eid P₂).verts with
      | nil => exact absurd hp hneA
      | cons x xs =>
        cases hxs : xs with
        | nil => simp [Path.inner, hp, hxs] at hv
        | cons y ys =>
          have hdl : (x :: y :: ys).dropLast = x :: (y :: ys).dropLast := by simp
          rw [hdl]; exact List.mem_cons_of_mem x (by simpa [Path.inner, hp, hxs] using hv)
    exact hnd'.2.2 v hv_dl P₂.last (List.mem_singleton.mpr rfl) heq
  rcases List.mem_append.mp hv_mem with h1 | h2
  · exact Or.inl ⟨h1, hne_first⟩
  · exact Or.inr ⟨h2, hne_last⟩

/-! ## Section 3: Wall-subdivision extraction from `RowWitness` (`wall_of_branch_arms`) -/

/-- Every vertex `u` in `elemWallVerts Q Q` has at most 3 incident edge indices in
`elemWallEdgePairs Q`. -/
private lemma incident_elemWallEdgePairs_length_le_three {Q : ℕ} (hQ : 2 ≤ Q) (u : ℕ) :
    ((List.finRange (elemWallEdgePairs Q).length).filter fun k =>
      (elemWallEdgePairs Q)[k].1 == u || (elemWallEdgePairs Q)[k].2 == u).length ≤ 3 := by
  classical
  let L := (List.finRange (elemWallEdgePairs Q).length).filter fun k =>
    (elemWallEdgePairs Q)[k].1 == u || (elemWallEdgePairs Q)[k].2 == u
  have hnd_pairs : (elemWallEdgePairs Q).Nodup := by
    unfold elemWallEdgePairs
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · refine List.Nodup.filterMap (fun j₁ j₂ p h1 h2 => ?_) List.nodup_range
        split_ifs at h1 <;> simp at h1; subst h1
        split_ifs at h2 <;> simp at h2
        have := h2.1; dsimp [gridVertex] at this; wr_omega
      · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ => ?_) List.nodup_range
        rcases List.mem_filterMap.mp he₁ with ⟨j₁, hj₁, h1⟩
        rcases List.mem_filterMap.mp he₂ with ⟨j₂, hj₂, h2⟩
        split_ifs at h1; simp at h1; subst h1
        split_ifs at h2; simp at h2
        exact hne (gridVertex_inj (by have := List.mem_range.mp hj₁; wr_omega)
          (by have := List.mem_range.mp hj₂; wr_omega) h2.1.symm).1
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · refine List.Nodup.filterMap (fun j₁ j₂ p h1 h2 => ?_) List.nodup_range
        split_ifs at h1 <;> simp at h1; subst h1
        split_ifs at h2 <;> simp at h2
        have := h2.1; dsimp [gridVertex] at this; wr_omega
      · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ => ?_) List.nodup_range
        rcases List.mem_filterMap.mp he₁ with ⟨j₁, hj₁, h1⟩
        rcases List.mem_filterMap.mp he₂ with ⟨j₂, hj₂, h2⟩
        split_ifs at h1; simp at h1; subst h1
        split_ifs at h2; simp at h2
        exact hne (gridVertex_inj (List.mem_range.mp hj₁) (List.mem_range.mp hj₂) h2.1.symm).1
    · intro e₁ he₁ e₂ he₂ heq; subst heq
      rcases List.mem_flatMap.mp he₁ with ⟨i₁, _, hj₁⟩
      rcases List.mem_filterMap.mp hj₁ with ⟨j₁, _, h1⟩
      rcases List.mem_flatMap.mp he₂ with ⟨i₂, _, hj₂⟩
      rcases List.mem_filterMap.mp hj₂ with ⟨j₂, _, h2⟩
      split_ifs at h1; simp at h1; subst h1
      split_ifs at h2; simp at h2
      have hfst := h2.1
      have hsnd := h2.2
      dsimp [gridVertex] at hfst hsnd
      rw [Nat.add_mul, one_mul] at hsnd; wr_omega
  -- Map each incident edge `k ∈ L` injectively to its OTHER endpoint `other k`.
  let other : Fin (elemWallEdgePairs Q).length → ℕ := fun k =>
    if (elemWallEdgePairs Q)[k].1 = u then (elemWallEdgePairs Q)[k].2 else (elemWallEdgePairs Q)[k].1
  have hother_inj : Set.InjOn other (L.toFinset : Set (Fin (elemWallEdgePairs Q).length)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hf1 := (List.mem_filter.mp (List.mem_toFinset.mp hk₁)).2
    have hf2 := (List.mem_filter.mp (List.mem_toFinset.mp hk₂)).2
    simp only [Bool.or_eq_true, beq_iff_eq] at hf1 hf2
    have hlt1 : (elemWallEdgePairs Q)[k₁].1 < (elemWallEdgePairs Q)[k₁].2 :=
      elemWallEdgePairs_lt (List.getElem_mem k₁.2)
    have hlt2 : (elemWallEdgePairs Q)[k₂].1 < (elemWallEdgePairs Q)[k₂].2 :=
      elemWallEdgePairs_lt (List.getElem_mem k₂.2)
    have hpair_eq : (elemWallEdgePairs Q)[k₁] = (elemWallEdgePairs Q)[k₂] := by
      dsimp only [other] at heq
      rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq; exact Prod.ext (h1.trans h2.symm) heq
      · simp only [h1, show ¬ (elemWallEdgePairs Q)[k₂].1 = u by wr_omega, ↓reduceIte] at heq; wr_omega
      · simp only [show ¬ (elemWallEdgePairs Q)[k₁].1 = u by wr_omega, h2, ↓reduceIte] at heq; wr_omega
      · simp only [show ¬ (elemWallEdgePairs Q)[k₁].1 = u by wr_omega,
          show ¬ (elemWallEdgePairs Q)[k₂].1 = u by wr_omega, ↓reduceIte] at heq
        exact Prod.ext heq (h1.trans h2.symm)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_pairs).mp hpair_eq)
  -- Every `other k` for `k ∈ L` lies in `{u - 1, u + 1, if (u / (2*Q)) % 2 = (u % (2*Q)) % 2 then u + 2*Q else u - 2*Q}`!
  let i0 := u / (2 * Q)
  let j0 := u % (2 * Q)
  let vnbr := if i0 % 2 = j0 % 2 then u + 2 * Q else u - 2 * Q
  let target : Finset ℕ := {u - 1, u + 1, vnbr}
  have hother_mem : ∀ k ∈ L.toFinset, other k ∈ target := by
    intro k hk
    have hf := (List.mem_filter.mp (List.mem_toFinset.mp hk)).2
    simp only [Bool.or_eq_true, beq_iff_eq] at hf
    have hmem := mem_elemWallEdgePairs_iff.mp (List.getElem_mem k.2)
    rcases hmem with ⟨i, hi, j, hj, _, _, heq⟩ | ⟨i, hi, j, hj, hpar, _, _, heq⟩
    · have h1 : (elemWallEdgePairs Q)[k].1 = gridVertex (2 * Q) i j := congrArg Prod.fst heq
      have h2 : (elemWallEdgePairs Q)[k].2 = gridVertex (2 * Q) i (j + 1) := congrArg Prod.snd heq
      dsimp only [other]; rw [h1, h2]
      rcases hf with hf1 | hf2
      · rw [h1] at hf1
        simp only [hf1, ↓reduceIte, target, Finset.mem_insert, Finset.mem_singleton]
        right; left; rw [← hf1]; dsimp [gridVertex]; wr_omega
      · rw [h2] at hf2
        have hne : gridVertex (2 * Q) i j ≠ u := by rw [← hf2]; dsimp [gridVertex]; wr_omega
        simp only [hne, ↓reduceIte, target, Finset.mem_insert, Finset.mem_singleton]
        left; rw [← hf2]; rfl
    · have h1 : (elemWallEdgePairs Q)[k].1 = gridVertex (2 * Q) i j := congrArg Prod.fst heq
      have h2 : (elemWallEdgePairs Q)[k].2 = gridVertex (2 * Q) (i + 1) j := congrArg Prod.snd heq
      dsimp only [other]; rw [h1, h2]
      rcases hf with hf1 | hf2
      · rw [h1] at hf1
        have hi0 : i0 = i := by
          dsimp [i0]; rw [← hf1, gridVertex, Nat.mul_comm, Nat.mul_add_div (by wr_omega),
            Nat.div_eq_of_lt hj]; wr_omega
        have hj0 : j0 = j := by
          dsimp [j0]; rw [← hf1, gridVertex, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        simp only [hf1, ↓reduceIte, target, Finset.mem_insert, Finset.mem_singleton]
        right; right; simp only [vnbr, hi0, hj0, hpar, ↓reduceIte]
        rw [← hf1]; dsimp [gridVertex]; rw [Nat.add_mul, one_mul]; wr_omega
      · rw [h2] at hf2
        have hne : gridVertex (2 * Q) i j ≠ u := by
          rw [← hf2]; dsimp [gridVertex]; rw [Nat.add_mul, one_mul]; wr_omega
        have hi0 : i0 = i + 1 := by
          dsimp [i0]; rw [← hf2, gridVertex, Nat.mul_comm, Nat.mul_add_div (by wr_omega),
            Nat.div_eq_of_lt hj, Nat.add_zero]
        have hj0 : j0 = j := by
          dsimp [j0]; rw [← hf2, gridVertex, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hpar_ne : i0 % 2 ≠ j0 % 2 := by rw [hi0, hj0]; wr_omega
        simp only [hne, ↓reduceIte, target, Finset.mem_insert, Finset.mem_singleton]
        right; right; simp only [vnbr, hpar_ne, ↓reduceIte]
        rw [← hf2]; dsimp [gridVertex]; rw [Nat.add_mul, one_mul]; wr_omega
  have hnd_L : L.Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd_L, ← Finset.card_image_of_injOn hother_inj]
  calc (L.toFinset.image other).card ≤ target.card :=
        Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩; exact hother_mem k hk
    _ ≤ 3 := by
      dsimp [target]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)

public section

/-- Both endpoints of every edge in `elemWallEdgePairs Q` lie below `2 * Q * Q`. -/
theorem elemWallEdgePairs_lt_2QQ {Q : ℕ} (k : Fin (elemWallEdgePairs Q).length) :
    (elemWallEdgePairs Q)[k].1 < 2 * Q * Q ∧ (elemWallEdgePairs Q)[k].2 < 2 * Q * Q := by
  rcases mem_elemWallEdgePairs_iff.mp (List.getElem_mem k.2) with
    ⟨i, hi, j, hj, _, _, heq⟩ | ⟨i, hi, j, hj, _, _, _, heq⟩
  · have h1 : (elemWallEdgePairs Q)[k].1 = gridVertex (2 * Q) i j := congrArg Prod.fst heq
    have h2 : (elemWallEdgePairs Q)[k].2 = gridVertex (2 * Q) i (j + 1) := congrArg Prod.snd heq
    rw [h1, h2]; exact ⟨by dsimp [gridVertex]; wr_nlinarith, by dsimp [gridVertex]; wr_nlinarith⟩
  · have h1 : (elemWallEdgePairs Q)[k].1 = gridVertex (2 * Q) i j := congrArg Prod.fst heq
    have h2 : (elemWallEdgePairs Q)[k].2 = gridVertex (2 * Q) (i + 1) j := congrArg Prod.snd heq
    rw [h1, h2]; exact ⟨by dsimp [gridVertex]; wr_nlinarith, by dsimp [gridVertex]; wr_nlinarith⟩

/-- Construct a `LabelledWall` of order `Q` directly from branch medians `medOf`, joining edges
`joinId`, and per-wall-edge branch arms `arm1, arm2`. -/
@[expose] def wallOfBranchArms (Q : ℕ) (medOf : Fin (2 * Q * Q) → ℕ)
    (joinId : Fin (elemWallEdgePairs Q).length → ℕ)
    (arm1 arm2 : Fin (elemWallEdgePairs Q).length → Path) : LabelledWall where
  Q := Q
  vertMap := (List.finRange (2 * Q * Q)).map medOf
  edgePaths := (List.finRange (elemWallEdgePairs Q).length).map fun k =>
    joinPaths (arm1 k) (joinId k) (reversePath (arm2 k))

/-- **Algorithmic wall verification**: given any choice of branch medians `medOf`, joining edges
`joinId`, contacts `c1Of, c2Of`, and internally disjoint branch arms `arm1, arm2` inside a valid
`RowWitness` for a top-row-labelled `(2Q) × (2Q)` grid (`Q ≥ 2`), `wallOfBranchArms` produces a
valid `LabelledWall` of order `Q` with disjoint connected rows and `2Q - 2` pairwise disjoint
connected columns hitting `Z` and every row. -/
theorem wall_of_branch_arms
    {J : Graph} {Z : List ℕ} {Q : ℕ} (hQ : 2 ≤ Q)
    {R : ConcreteRow} (hRg : R.graph = grid (2 * Q) (2 * Q))
    (hRtop : ∀ c < 2 * Q, R.labels.getD c [] ≠ [])
    {W_row : RowWitness} (hW : W_row.IsValid J Z R)
    (medOf : Fin (2 * Q * Q) → ℕ)
    (joinId c1Of c2Of : Fin (elemWallEdgePairs Q).length → ℕ)
    (arm1 arm2 : Fin (elemWallEdgePairs Q).length → Path)
    (hjoin_lt : ∀ k, joinId k < J.m)
    (hjoin_joins : ∀ k, Joins (J.edge ⟨joinId k, hjoin_lt k⟩) (c1Of k) (c2Of k))
    (hmed_B : ∀ u : Fin (2 * Q * Q), medOf u ∈ (W_row.branches.getD u.1 []).toFinset)
    (harm1_ok : ∀ k : Fin (elemWallEdgePairs Q).length,
      (arm1 k).IsPathIn J {x | x < J.n} {e | e < J.m} ∧
      (arm1 k).first = medOf ⟨(elemWallEdgePairs Q)[k].1, (elemWallEdgePairs_lt_2QQ k).1⟩ ∧
      (arm1 k).last = c1Of k ∧
      ∀ v ∈ (arm1 k).verts, v ∈ (W_row.branches.getD (elemWallEdgePairs Q)[k].1 []).toFinset)
    (harm2_ok : ∀ k : Fin (elemWallEdgePairs Q).length,
      (arm2 k).IsPathIn J {x | x < J.n} {e | e < J.m} ∧
      (arm2 k).first = medOf ⟨(elemWallEdgePairs Q)[k].2, (elemWallEdgePairs_lt_2QQ k).2⟩ ∧
      (arm2 k).last = c2Of k ∧
      ∀ v ∈ (arm2 k).verts, v ∈ (W_row.branches.getD (elemWallEdgePairs Q)[k].2 []).toFinset)
    (harms_disj : ∀ (k₁ k₂ : Fin (elemWallEdgePairs Q).length) (b₁ b₂ : Bool),
      k₁ ≠ k₂ →
      (if b₁ then (elemWallEdgePairs Q)[k₁].2 else (elemWallEdgePairs Q)[k₁].1) =
        (if b₂ then (elemWallEdgePairs Q)[k₂].2 else (elemWallEdgePairs Q)[k₂].1) →
      ∀ v ∈ (if b₁ then arm2 k₁ else arm1 k₁).verts,
      v ∈ (if b₂ then arm2 k₂ else arm1 k₂).verts →
      v = medOf ⟨if b₁ then (elemWallEdgePairs Q)[k₁].2 else (elemWallEdgePairs Q)[k₁].1,
        by cases b₁; exact (elemWallEdgePairs_lt_2QQ k₁).1; exact (elemWallEdgePairs_lt_2QQ k₁).2⟩) :
    let W := wallOfBranchArms Q medOf joinId arm1 arm2
    ∃ (Col : Fin (2 * Q - 2) → Finset ℕ),
      W.IsWall J Q ∧
      (∀ i₁ < Q, ∀ i₂ < Q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂) ∧
      (∀ i < Q, J.IsConnectedSet (W.rowVerts i)) ∧
      (∀ j : Fin (2 * Q - 2), Col j ⊆ Finset.range J.n ∧ J.IsConnectedSet (Col j : Set ℕ)) ∧
      (∀ j₁ j₂ : Fin (2 * Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
      (∀ j : Fin (2 * Q - 2), ∃ z ∈ Z.toFinset, z ∈ Col j) ∧
      (∀ j : Fin (2 * Q - 2), ∀ i < Q, ∃ v ∈ Col j, v ∈ W.rowVerts i) := by
  classical
  let g := 2 * Q
  have hRn : R.graph.n = g * g := by rw [hRg]; rfl
  let W := wallOfBranchArms Q medOf joinId arm1 arm2
  have hu_lt_2QQ := @elemWallEdgePairs_lt_2QQ Q
  let buildEdgePath (k : Fin (elemWallEdgePairs Q).length) : Path :=
    joinPaths (arm1 k) (joinId k) (reversePath (arm2 k))
  have hW_vmap : ∀ u (hu : u < 2 * Q * Q), W.vertMap.getD u 0 = medOf ⟨u, hu⟩ := fun u hu => by
    simp [W, wallOfBranchArms, hu]
  have hW_epath : ∀ k : Fin (elemWallEdgePairs Q).length,
      W.edgePaths.getD k.1 ⟨[], []⟩ = buildEdgePath k := fun k => by
    simp [W, wallOfBranchArms, buildEdgePath, k.2]
  have hbuild_spec : ∀ k : Fin (elemWallEdgePairs Q).length,
      let u : Fin (2 * Q * Q) := ⟨(elemWallEdgePairs Q)[k].1, (hu_lt_2QQ k).1⟩
      let v : Fin (2 * Q * Q) := ⟨(elemWallEdgePairs Q)[k].2, (hu_lt_2QQ k).2⟩
      (buildEdgePath k).IsPathIn J {x | x < J.n} {e | e < J.m} ∧
      (buildEdgePath k).first = medOf u ∧
      (buildEdgePath k).last = medOf v ∧
      (∀ x, x ∈ (buildEdgePath k).verts ↔ x ∈ (arm1 k).verts ∨ x ∈ (arm2 k).verts) ∧
      (∀ x ∈ (buildEdgePath k).inner,
        (x ∈ (arm1 k).verts ∧ x ≠ medOf u) ∨ (x ∈ (arm2 k).verts ∧ x ≠ medOf v)) := by
    intro k
    let u : Fin (2 * Q * Q) := ⟨(elemWallEdgePairs Q)[k].1, (hu_lt_2QQ k).1⟩
    let v : Fin (2 * Q * Q) := ⟨(elemWallEdgePairs Q)[k].2, (hu_lt_2QQ k).2⟩
    have huv_ne : u.1 ≠ v.1 := ne_of_lt (elemWallEdgePairs_lt (List.getElem_mem k.2))
    have hu_R : u.1 < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith [u.2]
    have hv_R : v.1 < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith [v.2]
    have hA := harm1_ok k
    have hB := harm2_ok k
    obtain ⟨hBrev_in, hBrev_f, hBrev_l, hBrev_v⟩ := reversePath_isPathIn hB.1
    have hdisj_AB : ∀ x ∈ (arm1 k).verts, x ∉ (reversePath (arm2 k)).verts := fun x hx1 hx2 =>
      Finset.disjoint_left.mp (hW.2.2.2.2.1 u.1 hu_R v.1 hv_R huv_ne)
        (hA.2.2.2 x hx1) (hB.2.2.2 x ((hBrev_v x).mp hx2))
    obtain ⟨hJ_in, hJ_f, hJ_l, hJ_v, hJ_inn⟩ :=
      joinPaths_isPathIn hA.1 hBrev_in hdisj_AB (hjoin_lt k) (hjoin_lt k)
        (by rw [hA.2.2.1, hBrev_f, hB.2.2.1]; exact hjoin_joins k)
    refine ⟨hJ_in, hJ_f.trans hA.2.1, hJ_l.trans (hBrev_l.trans hB.2.1),
      fun x => (hJ_v x).trans (or_congr Iff.rfl (hBrev_v x)), fun x hx => ?_⟩
    rcases hJ_inn x hx with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
    · exact Or.inl ⟨h1, hA.2.1 ▸ hne1⟩
    · exact Or.inr ⟨(hBrev_v x).mp h2, (hBrev_l.trans hB.2.1) ▸ hne2⟩
  have helemVert_lt : ∀ w ∈ elemWallVerts Q Q, w < 2 * Q * Q := fun w hw => by
    obtain ⟨i, j, rfl, hi, hj, _⟩ := mem_elemWallVerts_iff.mp hw
    dsimp [gridVertex]; wr_nlinarith
  have hW_isWall : W.IsWall J Q := by
    refine ⟨rfl, hQ, by simp [W, wallOfBranchArms], by simp [W, wallOfBranchArms], ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have hu2 := helemVert_lt u hu
      have huR : u < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith
      rw [hW_vmap u hu2]
      exact (hW.2.2.2.1 u huR).2.1 _ (hmed_B ⟨u, hu2⟩)
    · intro u hu v hv heq
      have hu2 := helemVert_lt u hu; have hv2 := helemVert_lt v hv
      have huR : u < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith
      have hvR : v < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith
      rw [hW_vmap u hu2, hW_vmap v hv2] at heq
      by_contra hne
      exact Finset.disjoint_left.mp (hW.2.2.2.2.1 u huR v hvR hne)
        (hmed_B ⟨u, hu2⟩) (heq ▸ hmed_B ⟨v, hv2⟩)
    · intro k
      dsimp only
      rw [hW_epath k, hW_vmap _ (hu_lt_2QQ k).1, hW_vmap _ (hu_lt_2QQ k).2]
      have hs := hbuild_spec k
      exact ⟨hs.1, Or.inl ⟨hs.2.1, hs.2.2.1⟩⟩
    · intro k₁ k₂ hne x hx1 hx2
      rw [hW_epath k₁] at hx1; rw [hW_epath k₂] at hx2
      have hdisj_arm : ∀ (b₁ b₂ : Bool),
          let ep1 := if b₁ then (elemWallEdgePairs Q)[k₁].2 else (elemWallEdgePairs Q)[k₁].1
          let ep2 := if b₂ then (elemWallEdgePairs Q)[k₂].2 else (elemWallEdgePairs Q)[k₂].1
          let a1 := if b₁ then arm2 k₁ else arm1 k₁
          let a2 := if b₂ then arm2 k₂ else arm1 k₂
          x ∈ a1.verts →
          x ≠ medOf ⟨ep1, by cases b₁; exact (hu_lt_2QQ k₁).1; exact (hu_lt_2QQ k₁).2⟩ →
          x ∉ a2.verts := by
        intro b₁ b₂ ep1 ep2 a1 a2 hxa hne_m hxb
        by_cases hep : ep1 = ep2
        · exact hne_m (harms_disj k₁ k₂ b₁ b₂ hne hep x hxa hxb)
        · have ha_lt : ep1 < 2 * Q * Q := by
            cases b₁; exact (hu_lt_2QQ k₁).1; exact (hu_lt_2QQ k₁).2
          have hb_lt : ep2 < 2 * Q * Q := by
            cases b₂; exact (hu_lt_2QQ k₂).1; exact (hu_lt_2QQ k₂).2
          have haR : ep1 < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith
          have hbR : ep2 < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith
          have hxB1 : x ∈ (W_row.branches.getD ep1 []).toFinset := by
            cases b₁ <;> simp only [ep1, a1, Bool.false_eq_true, ↓reduceIte] at hxa ⊢
            · exact (harm1_ok k₁).2.2.2 x hxa
            · exact (harm2_ok k₁).2.2.2 x hxa
          have hxB2 : x ∈ (W_row.branches.getD ep2 []).toFinset := by
            cases b₂ <;> simp only [ep2, a2, Bool.false_eq_true, ↓reduceIte] at hxb ⊢
            · exact (harm1_ok k₂).2.2.2 x hxb
            · exact (harm2_ok k₂).2.2.2 x hxb
          exact Finset.disjoint_left.mp (hW.2.2.2.2.1 ep1 haR ep2 hbR hep) hxB1 hxB2
      rcases (hbuild_spec k₁).2.2.2.2 x hx1 with ⟨hx, hne_m⟩ | ⟨hx, hne_m⟩ <;>
        rcases ((hbuild_spec k₂).2.2.2.1 x).mp hx2 with hx' | hx'
      · exact hdisj_arm false false hx hne_m hx'
      · exact hdisj_arm false true hx hne_m hx'
      · exact hdisj_arm true false hx hne_m hx'
      · exact hdisj_arm true true hx hne_m hx'
    · intro k w hw hmem
      rw [hW_epath k, hW_vmap w (helemVert_lt w hw)] at hmem
      let wf : Fin (2 * Q * Q) := ⟨w, helemVert_lt w hw⟩
      let u : Fin (2 * Q * Q) := ⟨(elemWallEdgePairs Q)[k].1, (hu_lt_2QQ k).1⟩
      let v : Fin (2 * Q * Q) := ⟨(elemWallEdgePairs Q)[k].2, (hu_lt_2QQ k).2⟩
      have hwR : wf.1 < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith [wf.2]
      rcases (hbuild_spec k).2.2.2.2 (medOf wf) hmem with ⟨hx, hne_m⟩ | ⟨hx, hne_m⟩
      · by_cases hwu : wf = u
        · rw [hwu] at hne_m; exact hne_m rfl
        · have huR : u.1 < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith [u.2]
          exact Finset.disjoint_left.mp (hW.2.2.2.2.1 wf.1 hwR u.1 huR (Fin.val_ne_of_ne hwu))
            (hmed_B wf) ((harm1_ok k).2.2.2 _ hx)
      · by_cases hwv : wf = v
        · rw [hwv] at hne_m; exact hne_m rfl
        · have hvR : v.1 < R.graph.n := by rw [hRn]; dsimp [g]; wr_nlinarith [v.2]
          exact Finset.disjoint_left.mp (hW.2.2.2.2.1 wf.1 hwR v.1 hvR (Fin.val_ne_of_ne hwv))
            (hmed_B wf) ((harm2_ok k).2.2.2 _ hx)
  have hrow_in_rowB : ∀ i < Q, ∀ x ∈ W.rowVerts i,
      ∃ j < g, x ∈ (W_row.branches.getD (gridVertex g i j) []).toFinset := by
    intro i hi x hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨k, hk1, hk2, hxk⟩
    · simp only [W, wallOfBranchArms, elemWallRow, List.mem_map, List.mem_filter, List.mem_range] at hu
      rcases hu with ⟨j, ⟨hj, _⟩, rfl⟩
      have hlt : gridVertex g i j < 2 * Q * Q := by dsimp [g, gridVertex]; wr_nlinarith
      rw [hW_vmap _ hlt]; exact ⟨j, hj, hmed_B ⟨_, hlt⟩⟩
    · rw [hW_epath k] at hxk
      rcases ((hbuild_spec k).2.2.2.1 x).mp hxk with h1 | h2
      · simp only [W, wallOfBranchArms, elemWallRow, List.mem_map, List.mem_filter, List.mem_range] at hk1
        rcases hk1 with ⟨j, ⟨hj, _⟩, heq⟩
        have hmem := (harm1_ok k).2.2.2 x h1
        exact ⟨j, hj, by rwa [← heq] at hmem⟩
      · simp only [W, wallOfBranchArms, elemWallRow, List.mem_map, List.mem_filter, List.mem_range] at hk2
        rcases hk2 with ⟨j, ⟨hj, _⟩, heq⟩
        have hmem := (harm2_ok k).2.2.2 x h2
        exact ⟨j, hj, by rwa [← heq] at hmem⟩
  have hrows_disj : ∀ i₁ < Q, ∀ i₂ < Q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂ := by
    intro i₁ hi₁ i₂ hi₂ hne v hv1 hv2
    obtain ⟨j₁, hj₁, hb1⟩ := hrow_in_rowB i₁ hi₁ v hv1
    obtain ⟨j₂, hj₂, hb2⟩ := hrow_in_rowB i₂ hi₂ v hv2
    have hne_gv : gridVertex g i₁ j₁ ≠ gridVertex g i₂ j₂ := fun h =>
      hne (gridVertex_inj hj₁ hj₂ h).1
    exact Finset.disjoint_left.mp
      (hW.2.2.2.2.1 _ (by rw [hRn]; exact gridVertex_lt (by wr_omega) hj₁)
        _ (by rw [hRn]; exact gridVertex_lt (by wr_omega) hj₂) hne_gv) hb1 hb2
  have hfirst_mem_verts : ∀ {P : Path}, P.verts ≠ [] → P.first ∈ P.verts := fun {P} hne => by
    rw [Path.first, headD_eq_head' _ 0 hne]; exact List.head_mem hne
  have hpath_reach : ∀ {U : Set ℕ} {P : Path} (hPin : P.IsPathIn J {x | x < J.n} {e | e < J.m})
      (hPU : ∀ x ∈ P.verts, x ∈ U) (x : ℕ) (hx : x ∈ P.verts),
      (J.adj.induce U).Reachable ⟨P.first, hPU P.first (hfirst_mem_verts hPin.1)⟩ ⟨x, hPU x hx⟩ := by
    intro U P hPin hPU x hx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    have hto : ∀ m (hm : m < P.verts.length),
        (J.adj.induce U).Reachable
          ⟨P.first, hPU P.first (hfirst_mem_verts hPin.1)⟩
          ⟨P.verts[m]'hm, hPU _ (List.getElem_mem hm)⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 : P.verts[0]'hm = P.first := by
          rw [Path.first, headD_eq_head' _ 0 hPin.1, List.head_eq_getElem_zero]
        have hsub : (⟨P.verts[0]'hm, hPU _ (List.getElem_mem hm)⟩ : {z // z ∈ U}) =
            ⟨P.first, hPU P.first (hfirst_mem_verts hPin.1)⟩ := Subtype.ext h0
        rw [hsub]
      | succ m ih =>
        intro hm
        have hm_e : m < P.edges.length := by have := hPin.2.2.1; wr_omega
        obtain ⟨hlt, _, hj⟩ := hPin.2.2.2.2 ⟨m, hm_e⟩
        have hv1 : P.verts.getD m 0 = P.verts[m]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
        have hv2 : P.verts.getD (m + 1) 0 = P.verts[m + 1]'hm := List.getD_eq_getElem _ _ hm
        rw [hv1, hv2] at hj
        have hne : P.verts[m]'(by wr_omega) ≠ P.verts[m + 1]'hm := fun heq => by
          have := (List.Nodup.getElem_inj_iff hPin.2.1).mp heq; wr_omega
        have hadj : (J.adj.induce U).Adj
            ⟨P.verts[m]'(by wr_omega), hPU _ (List.getElem_mem (by wr_omega))⟩
            ⟨P.verts[m + 1]'hm, hPU _ (List.getElem_mem hm)⟩ :=
          ⟨hne, J.edge ⟨P.edges[m]'hm_e, hlt⟩, List.getElem_mem hlt, hj⟩
        exact (ih (by wr_omega)).trans hadj.reachable
    exact hto idx hidx
  have hrow_conn : ∀ i < Q, J.IsConnectedSet (W.rowVerts i) := by
    intro i hi
    have hnc1 : isElemWallCorner Q Q i 1 = false := by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
    have hrow_mem_j : ∀ j < g, isElemWallCorner Q Q i j = false →
        gridVertex g i j ∈ elemWallRow Q Q i := fun j hj hnc => by
      simp only [elemWallRow, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
      exact ⟨j, ⟨hj, hnc⟩, rfl⟩
    let anchor : ℕ := W.vertMap.getD (gridVertex g i 1) 0
    have hanchor_mem : anchor ∈ W.rowVerts i :=
      Or.inl ⟨gridVertex g i 1, hrow_mem_j 1 (by wr_omega) hnc1, rfl⟩
    have hstep_adj : ∀ j (hj : j + 1 < g) (hncA : isElemWallCorner Q Q i j = false)
        (hncB : isElemWallCorner Q Q i (j + 1) = false),
        (J.adj.induce (W.rowVerts i)).Reachable
          ⟨W.vertMap.getD (gridVertex g i j) 0, Or.inl ⟨_, hrow_mem_j j (by wr_omega) hncA, rfl⟩⟩
          ⟨W.vertMap.getD (gridVertex g i (j + 1)) 0, Or.inl ⟨_, hrow_mem_j (j + 1) hj hncB, rfl⟩⟩ := by
      intro j hj hncA hncB
      have hp_mem : (gridVertex g i j, gridVertex g i (j + 1)) ∈ elemWallEdgePairs Q :=
        mem_elemWallEdgePairs_iff.mpr (Or.inl ⟨i, hi, j, hj, hncA, hncB, rfl⟩)
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hp_mem
      have hk1 : (elemWallEdgePairs Q)[k].1 ∈ elemWallRow Q Q i := by
        have := congrArg Prod.fst heq; rw [this]; exact hrow_mem_j j (by wr_omega) hncA
      have hk2 : (elemWallEdgePairs Q)[k].2 ∈ elemWallRow Q Q i := by
        have := congrArg Prod.snd heq; rw [this]; exact hrow_mem_j (j + 1) hj hncB
      have hPin := (hW_isWall.2.2.2.2.2.2.1 ⟨k, hk⟩).1
      have hfl := (hW_isWall.2.2.2.2.2.2.1 ⟨k, hk⟩).2
      have hPU : ∀ x ∈ (W.edgePaths.getD k ⟨[], []⟩).verts, x ∈ W.rowVerts i := fun x hx =>
        Or.inr ⟨⟨k, hk⟩, hk1, hk2, hx⟩
      have hlast_mem : (W.edgePaths.getD k ⟨[], []⟩).last ∈ (W.edgePaths.getD k ⟨[], []⟩).verts := by
        rw [Path.last, getLastD_eq_getLast' _ 0 hPin.1]
        exact List.getLast_mem hPin.1
      have hr := hpath_reach hPin hPU _ hlast_mem
      have h1 : (elemWallEdgePairs Q)[(⟨k, hk⟩ : Fin (elemWallEdgePairs Q).length)].1 = gridVertex g i j :=
        congrArg Prod.fst heq
      have h2 : (elemWallEdgePairs Q)[(⟨k, hk⟩ : Fin (elemWallEdgePairs Q).length)].2 = gridVertex g i (j + 1) :=
        congrArg Prod.snd heq
      rcases hfl with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · dsimp only at hf hl; rw [h1] at hf; rw [h2] at hl
        convert hr using 1
        · exact Subtype.ext hf.symm
        · exact Subtype.ext hl.symm
      · dsimp only at hf hl; rw [h1] at hl; rw [h2] at hf
        convert hr.symm using 1
        · exact Subtype.ext hl.symm
        · exact Subtype.ext hf.symm
    have hv_to_anchor : ∀ j (hj : j < g) (hnc : isElemWallCorner Q Q i j = false),
        (J.adj.induce (W.rowVerts i)).Reachable
          ⟨W.vertMap.getD (gridVertex g i j) 0, Or.inl ⟨_, hrow_mem_j j hj hnc, rfl⟩⟩
          ⟨anchor, hanchor_mem⟩ := by
      intro j
      induction j with
      | zero =>
        intro hj hnc
        exact hstep_adj 0 (by wr_omega) hnc hnc1
      | succ j ih =>
        intro hj hnc
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
        · exact SimpleGraph.Reachable.refl _
        · have hnc_prev : isElemWallCorner Q Q i j = false := by
            rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
          exact (hstep_adj j hj hnc_prev hnc).symm.trans (ih (by wr_omega) hnc_prev)
    refine {
      nonempty := ⟨⟨anchor, hanchor_mem⟩⟩
      preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
    have hto_anc : ∀ z (hz : z ∈ W.rowVerts i),
        (J.adj.induce (W.rowVerts i)).Reachable ⟨z, hz⟩ ⟨anchor, hanchor_mem⟩ := by
      intro z hz
      rcases hz with ⟨u, hu, rfl⟩ | ⟨k, hk1, hk2, hzk⟩
      · simp only [elemWallRow, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hu
        rcases hu with ⟨j, ⟨hj, hnc⟩, rfl⟩
        exact hv_to_anchor j hj hnc
      · have hPin := (hW_isWall.2.2.2.2.2.2.1 k).1
        have hfl := (hW_isWall.2.2.2.2.2.2.1 k).2
        have hPU : ∀ w ∈ (W.edgePaths.getD k.1 ⟨[], []⟩).verts, w ∈ W.rowVerts i := fun w hw =>
          Or.inr ⟨k, hk1, hk2, hw⟩
        have hr1 := (hpath_reach hPin hPU z hzk).symm
        rcases hfl with ⟨hf, _⟩ | ⟨hf, _⟩
        · simp only [elemWallRow, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hk1
          rcases hk1 with ⟨j, ⟨hj, hnc⟩, heq⟩
          have hsub : (⟨(W.edgePaths.getD k.1 ⟨[], []⟩).first, hPU _ (hfirst_mem_verts hPin.1)⟩ : {w // w ∈ W.rowVerts i}) =
              ⟨W.vertMap.getD (gridVertex g i j) 0, Or.inl ⟨_, hrow_mem_j j hj hnc, rfl⟩⟩ :=
            Subtype.ext (hf.trans (congrArg (fun u => W.vertMap.getD u 0) heq.symm))
          exact hr1.trans (hsub ▸ hv_to_anchor j hj hnc)
        · simp only [elemWallRow, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hk2
          rcases hk2 with ⟨j, ⟨hj, hnc⟩, heq⟩
          have hsub : (⟨(W.edgePaths.getD k.1 ⟨[], []⟩).first, hPU _ (hfirst_mem_verts hPin.1)⟩ : {w // w ∈ W.rowVerts i}) =
              ⟨W.vertMap.getD (gridVertex g i j) 0, Or.inl ⟨_, hrow_mem_j j hj hnc, rfl⟩⟩ :=
            Subtype.ext (hf.trans (congrArg (fun u => W.vertMap.getD u 0) heq.symm))
          exact hr1.trans (hsub ▸ hv_to_anchor j hj hnc)
    exact (hto_anc x hx).trans (hto_anc y hy).symm
  let Col : Fin (2 * Q - 2) → Finset ℕ := fun j =>
    (Finset.range Q).biUnion fun i => (W_row.branches.getD (gridVertex g i (j.1 + 1)) []).toFinset
  have hB_conn : ∀ u < R.graph.n, J.IsConnectedSet ((W_row.branches.getD u []).toFinset : Set ℕ) := fun u hu => by
    have htree := (hW.2.2.2.1 u hu).2.2.2.2.2
    exact htree.1.mono fun _ _ h => branchTreeGraph_le_adj J _ h
  have hCol_ok : ∀ j : Fin (2 * Q - 2), Col j ⊆ Finset.range J.n ∧ J.IsConnectedSet (Col j : Set ℕ) := by
    intro j
    refine ⟨fun v hv => ?_, ?_⟩
    · rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvB⟩
      have hi' : i < Q := Finset.mem_range.mp hi
      have huR : gridVertex g i (j.1 + 1) < R.graph.n := by rw [hRn]; exact gridVertex_lt (by wr_omega) (by wr_omega)
      exact Finset.mem_range.mpr ((hW.2.2.2.1 _ huR).2.1 v hvB)
    · have hchain : ∀ m (hm : m < Q),
          J.IsConnectedSet (((Finset.range (m + 1)).biUnion fun i =>
            (W_row.branches.getD (gridVertex g i (j.1 + 1)) []).toFinset : Finset ℕ) : Set ℕ) := by
        intro m
        induction m with
        | zero =>
          intro hm
          have heq : (Finset.range 1).biUnion (fun i => (W_row.branches.getD (gridVertex g i (j.1 + 1)) []).toFinset) =
              (W_row.branches.getD (gridVertex g 0 (j.1 + 1)) []).toFinset := by simp
          rw [heq]; exact hB_conn _ (by rw [hRn]; exact gridVertex_lt (by wr_omega) (by wr_omega))
        | succ m ih =>
          intro hm
          have hsplit : (Finset.range (m + 2)).biUnion (fun i => (W_row.branches.getD (gridVertex g i (j.1 + 1)) []).toFinset) =
              ((Finset.range (m + 1)).biUnion fun i => (W_row.branches.getD (gridVertex g i (j.1 + 1)) []).toFinset) ∪
              (W_row.branches.getD (gridVertex g (m + 1) (j.1 + 1)) []).toFinset := by
            rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
          rw [hsplit]
          have he_mem : (gridVertex g m (j.1 + 1), gridVertex g (m + 1) (j.1 + 1)) ∈ R.graph.edges := by
            rw [hRg, mem_grid_edges_iff]; exact Or.inr ⟨m, by wr_omega, j.1 + 1, by wr_omega, rfl⟩
          obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp he_mem
          obtain ⟨hjm, a, ha, b, hb, hjoins⟩ := hW.2.2.2.2.2 ⟨idx, hidx⟩
          have h1 : (R.graph.edge ⟨idx, hidx⟩).1 = gridVertex g m (j.1 + 1) := congrArg Prod.fst heq
          have h2 : (R.graph.edge ⟨idx, hidx⟩).2 = gridVertex g (m + 1) (j.1 + 1) := congrArg Prod.snd heq
          rw [h1] at ha; rw [h2] at hb
          have hne_ab : a ≠ b := fun h => by
            have hgv_ne : gridVertex g m (j.1 + 1) ≠ gridVertex g (m + 1) (j.1 + 1) := fun he => by
              have := (gridVertex_inj (by wr_omega) (by wr_omega) he).1; wr_omega
            exact Finset.disjoint_left.mp
              (hW.2.2.2.2.1 _ (by rw [hRn]; exact gridVertex_lt (by wr_omega) (by wr_omega))
                _ (by rw [hRn]; exact gridVertex_lt (by wr_omega) (by wr_omega)) hgv_ne) ha (h ▸ hb)
          have hadj : J.adj.Adj a b := ⟨hne_ab, J.edge ⟨W_row.joinEdges.getD idx 0, hjm⟩, List.getElem_mem hjm, hjoins⟩
          let U := (Finset.range (m + 1)).biUnion fun i => (W_row.branches.getD (gridVertex g i (j.1 + 1)) []).toFinset
          let V := (W_row.branches.getD (gridVertex g (m + 1) (j.1 + 1)) []).toFinset
          have haU : a ∈ U := Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), ha⟩
          have hU := ih (by wr_omega)
          have hj_lt := j.2
          have hV := hB_conn (gridVertex g (m + 1) (j.1 + 1))
            (by rw [hRn]; exact gridVertex_lt (by dsimp [g]; wr_omega) (by dsimp [g]; wr_omega))
          have hto_a : ∀ z : {x // x ∈ ((U ∪ V : Finset ℕ) : Set ℕ)},
              (J.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)).Reachable z
                ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left V haU)⟩ := by
            rintro ⟨x, hx⟩
            rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxU | hxV
            · obtain ⟨p⟩ := hU.preconnected ⟨x, Finset.mem_coe.mpr hxU⟩ ⟨a, Finset.mem_coe.mpr haU⟩
              let emb : (J.adj.induce (U : Set ℕ)) →g (J.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)) :=
                ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_left V (Finset.mem_coe.mp z.2))⟩, fun h => h⟩
              exact ⟨p.map emb⟩
            · obtain ⟨p⟩ := hV.preconnected ⟨x, Finset.mem_coe.mpr hxV⟩ ⟨b, Finset.mem_coe.mpr hb⟩
              let emb : (J.adj.induce (V : Set ℕ)) →g (J.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)) :=
                ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_right U (Finset.mem_coe.mp z.2))⟩, fun h => h⟩
              have hreach : (J.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)).Reachable
                  ⟨x, Finset.mem_coe.mpr (Finset.mem_union_right U hxV)⟩
                  ⟨b, Finset.mem_coe.mpr (Finset.mem_union_right U hb)⟩ := ⟨p.map emb⟩
              have hstep : (J.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)).Adj
                  ⟨b, Finset.mem_coe.mpr (Finset.mem_union_right U hb)⟩
                  ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left V haU)⟩ := hadj.symm
              exact hreach.trans hstep.reachable
          let _ : Nonempty {x // x ∈ ((U ∪ V : Finset ℕ) : Set ℕ)} :=
            ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_union_left V haU)⟩⟩
          exact SimpleGraph.Connected.mk fun x y => (hto_a x).trans (hto_a y).symm
      have hQeq : (Q - 1) + 1 = Q := by wr_omega
      have hres := hchain (Q - 1) (by wr_omega)
      rw [hQeq] at hres
      exact hres
  have hCol_disj : ∀ j₁ j₂ : Fin (2 * Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂) := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    rcases Finset.mem_biUnion.mp hv1 with ⟨i₁, hi₁, hb1⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨i₂, hi₂, hb2⟩
    have hgv_ne : gridVertex g i₁ (j₁.1 + 1) ≠ gridVertex g i₂ (j₂.1 + 1) := fun he => by
      have := (gridVertex_inj (by wr_omega) (by wr_omega) he).2; exact hne (Fin.ext (by wr_omega))
    exact Finset.disjoint_left.mp
      (hW.2.2.2.2.1 _ (by rw [hRn]; exact gridVertex_lt (by have := Finset.mem_range.mp hi₁; wr_omega) (by wr_omega))
        _ (by rw [hRn]; exact gridVertex_lt (by have := Finset.mem_range.mp hi₂; wr_omega) (by wr_omega)) hgv_ne)
      hb1 hb2
  have hCol_Z : ∀ j : Fin (2 * Q - 2), ∃ z ∈ Z.toFinset, z ∈ Col j := by
    intro j
    have hc_lt : j.1 + 1 < g := by dsimp [g]; wr_omega
    have hne := hRtop (j.1 + 1) hc_lt
    obtain ⟨idx, hidx⟩ := List.exists_mem_of_ne_nil _ hne
    have hgv : gridVertex g 0 (j.1 + 1) = j.1 + 1 := by simp [gridVertex]
    have huR : j.1 + 1 < R.graph.n := by rw [hRn]; exact lt_of_lt_of_le hc_lt (Nat.le_mul_self g)
    have hinter := (hW.2.2.2.1 (j.1 + 1) huR).2.2.1
    have hmem : Z.getD idx 0 ∈ (W_row.branches.getD (j.1 + 1) []).toFinset ∩ Z.toFinset := by
      rw [hinter]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨idx, hidx, rfl⟩)
    exact ⟨Z.getD idx 0, (Finset.mem_inter.mp hmem).2,
      Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by wr_omega), by rw [hgv]; exact (Finset.mem_inter.mp hmem).1⟩⟩
  have hCol_row : ∀ j : Fin (2 * Q - 2), ∀ i < Q, ∃ v ∈ Col j, v ∈ W.rowVerts i := by
    intro j i hi
    have hj_lt := j.2
    have hj2 : j.1 + 1 < 2 * Q := by wr_omega
    have hnc : isElemWallCorner Q Q i (j.1 + 1) = false := by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
    have hlt : gridVertex g i (j.1 + 1) < 2 * Q * Q := by
      have hi1 : i + 1 ≤ Q := hi; dsimp [g, gridVertex]; wr_nlinarith
    refine ⟨medOf ⟨gridVertex g i (j.1 + 1), hlt⟩,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hmed_B ⟨gridVertex g i (j.1 + 1), hlt⟩⟩,
      Or.inl ⟨gridVertex g i (j.1 + 1), ?_, (hW_vmap _ hlt).symm⟩⟩
    simp only [elemWallRow, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
    exact ⟨j.1 + 1, ⟨hj2, hnc⟩, rfl⟩
  exact ⟨Col, hW_isWall, hrows_disj, hrow_conn, hCol_ok, hCol_disj, hCol_Z, hCol_row⟩

end

end MinorDecomp
