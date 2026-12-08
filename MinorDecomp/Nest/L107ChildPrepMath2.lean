module

public import MinorDecomp.Nest.L107ChildPrepMath
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Surviving-Cell, Boundary-Index, and Inner-Mask Prefixes (`L107ChildPrepMath2`)

Continuation of `L107ChildPrepMath.lean`:
1. Prefix lemmas for scanning `B.cells` and `B.refs` to build `B.l107PeelSurvKs m`,
   `B.l107PeelIsInt m hm`, boundary cell indices `(l107ChildBdryKs ...).idxOf`, and
   `outCellV`/`outCellE` masks.
2. Prefix lemmas for `l107ChildInnerMask` from `IsFaceSideArray` and `eCtrMask`.
-/

namespace MinorDecomp

open scoped Classical

/-! ## 1. Surviving cells, `isInt`, `bdryIdx`, and `outCellV`/`outCellE` prefixes -/

@[expose] public section

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- Prefix of `B.l107PeelSurvKs m` over cells `0 .. k - 1`. -/
noncomputable def l107SurvKsPref (m k : ℕ) : List (Fin B.cells.length) :=
  ((List.finRange B.cells.length).take k).filter fun c =>
    decide (B.outM m (B.refs c).faceA ∧ B.inTop (B.refs c).faceA)

/-- Prefix of the `0/1` `isInt` array for surviving cells in `0 .. k - 1`. -/
noncomputable def l107IsIntPref (m k : ℕ) : List ℕ :=
  (B.l107SurvKsPref m k).map fun c =>
    if B.outM m (B.refs c).faceB ∧ B.inTop (B.refs c).faceB then 1 else 0

/-- Number of boundary surviving cells among cells `0 .. k - 1`. -/
noncomputable def l107BdryCountPref (m k : ℕ) : ℕ :=
  ((B.l107SurvKsPref m k).filter fun c =>
    !decide (B.outM m (B.refs c).faceB ∧ B.inTop (B.refs c).faceB)).length

/-- Prefix of `bdryIdx` over surviving cells in `0 .. k - 1`: entry `j` is the count of prior
boundary surviving cells if surviving cell `j` is a boundary cell, and `0` if interior. -/
noncomputable def l107BdryIdxPref (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    if hk : k < B.cells.length then
      let c : Fin B.cells.length := ⟨k, hk⟩
      if B.outM m (B.refs c).faceA ∧ B.inTop (B.refs c).faceA then
        if B.outM m (B.refs c).faceB ∧ B.inTop (B.refs c).faceB then
          l107BdryIdxPref m k ++ [0]
        else
          l107BdryIdxPref m k ++ [B.l107BdryCountPref m k]
      else l107BdryIdxPref m k
    else l107BdryIdxPref m k

/-- `0/1` vertex mask marking all vertices of cells `c < k` with `B.outM m (B.refs c).faceA`. -/
noncomputable def l107OutCellVPref (m k : ℕ) : List ℕ :=
  List.ofFn fun v : Fin G.n =>
    if ∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ v.1 ∈ B.cells[c].verts
    then 1 else 0

/-- `0/1` edge mask marking all edges of cells `c < k` with `B.outM m (B.refs c).faceA`. -/
noncomputable def l107OutCellEPref (m k : ℕ) : List ℕ :=
  List.ofFn fun e : Fin G.m =>
    if ∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ e.1 ∈ B.cells[c].edges
    then 1 else 0

end BandSphere

end

public section

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

lemma l107SurvKsPref_full (m : ℕ) : B.l107SurvKsPref m B.cells.length = B.l107PeelSurvKs m := by
  unfold l107SurvKsPref l107PeelSurvKs
  rw [List.take_of_length_le (by simp)]

lemma l107SurvKsPref_length_le (m k : ℕ) : (B.l107SurvKsPref m k).length ≤ k := by
  calc (B.l107SurvKsPref m k).length
      ≤ ((List.finRange B.cells.length).take k).length := List.length_filter_le _ _
    _ ≤ k := List.length_take_le _ _

lemma l107SurvKsPref_succ (m : ℕ) {k : ℕ} (hk : k < B.cells.length) :
    B.l107SurvKsPref m (k + 1) =
      if B.outM m (B.refs ⟨k, hk⟩).faceA ∧ B.inTop (B.refs ⟨k, hk⟩).faceA then
        B.l107SurvKsPref m k ++ [⟨k, hk⟩]
      else B.l107SurvKsPref m k := by
  unfold l107SurvKsPref
  rw [List.take_succ_eq_append_getElem (by simp [hk]), List.filter_append]
  have hget : (List.finRange B.cells.length)[k]'(by simp [hk]) = ⟨k, hk⟩ := by simp
  rw [hget]
  by_cases h : B.outM m (B.refs ⟨k, hk⟩).faceA ∧ B.inTop (B.refs ⟨k, hk⟩).faceA
  · simp [h]
  · simp [h]

lemma l107IsIntPref_full (m : ℕ) (hm : m ≤ 3 * n) :
    B.l107IsIntPref m B.cells.length =
      List.ofFn fun j : Fin (B.l107PeelOrdCells m hm).length => (B.l107PeelIsInt m hm j).toNat := by
  apply List.ext_getElem
  · simp [l107IsIntPref, l107SurvKsPref_full, l107PeelOrdCells_length]
  · intro j h1 _
    have hj : j < (B.l107PeelSurvKs m).length := by
      simpa [l107IsIntPref, l107SurvKsPref_full] using h1
    simp only [l107IsIntPref, l107SurvKsPref_full, List.getElem_map, List.getElem_ofFn, l107PeelIsInt]
    split_ifs with h <;> simp [h]

lemma l107BdryIdxPref_length (m k : ℕ) :
    (B.l107BdryIdxPref m k).length = (B.l107SurvKsPref m k).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [l107BdryIdxPref]
    by_cases hk : k < B.cells.length
    · rw [dite_eq_left hk, B.l107SurvKsPref_succ m hk]
      dsimp only
      split_ifs <;> simp [ih]
    · rw [dite_eq_right hk]
      have htk : (List.finRange B.cells.length).take (k + 1) =
          (List.finRange B.cells.length).take k := by
        rw [List.take_of_length_le (by simp; wr_omega), List.take_of_length_le (by simp; wr_omega)]
      simp [l107SurvKsPref, htk, ih]

lemma l107BdryCountPref_succ (m : ℕ) {k : ℕ} (hk : k < B.cells.length) :
    B.l107BdryCountPref m (k + 1) =
      if B.outM m (B.refs ⟨k, hk⟩).faceA ∧ B.inTop (B.refs ⟨k, hk⟩).faceA then
        if B.outM m (B.refs ⟨k, hk⟩).faceB ∧ B.inTop (B.refs ⟨k, hk⟩).faceB then
          B.l107BdryCountPref m k
        else B.l107BdryCountPref m k + 1
      else B.l107BdryCountPref m k := by
  unfold l107BdryCountPref
  rw [B.l107SurvKsPref_succ m hk]
  split_ifs with hA hB
  · have hf : (!decide (B.outM m (B.refs ⟨k, hk⟩).faceB ∧ B.inTop (B.refs ⟨k, hk⟩).faceB)) = false := by
      simp [hB]
    rw [List.filter_append, List.filter_cons, List.filter_nil, hf]; simp
  · have ht : (!decide (B.outM m (B.refs ⟨k, hk⟩).faceB ∧ B.inTop (B.refs ⟨k, hk⟩).faceB)) = true := by
      simp [hB]
    rw [List.filter_append, List.filter_cons, List.filter_nil, ht]; simp
  · rfl

lemma l107BdryCountPref_full (m : ℕ) (hm : m ≤ 3 * n) :
    B.l107BdryCountPref m B.cells.length =
      (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length := by
  unfold l107BdryCountPref l107ChildBdryKs
  rw [l107SurvKsPref_full]
  have hmap : (List.finRange (B.l107PeelOrdCells m hm).length).map (fun x =>
      (B.l107PeelSurvKs m)[x.1]'(B.l107PeelOrdCells_length m hm ▸ x.2)) =
      B.l107PeelSurvKs m := by
    apply List.ext_getElem (by simp [l107PeelOrdCells_length])
    intro t h1 h2
    simp
  rw [← hmap, List.filter_map, List.length_map]
  rfl

lemma l107OutCellVPref_zero (m : ℕ) : B.l107OutCellVPref m 0 = List.replicate G.n 0 := by
  apply List.ext_getElem (by simp [l107OutCellVPref])
  intro i h1 _; simp [l107OutCellVPref]

lemma l107OutCellEPref_zero (m : ℕ) : B.l107OutCellEPref m 0 = List.replicate G.m 0 := by
  apply List.ext_getElem (by simp [l107OutCellEPref])
  intro i h1 _; simp [l107OutCellEPref]

lemma l107OutCellVPref_getD_full (m : ℕ) {v : ℕ} (hv : v < G.n) :
    (B.l107OutCellVPref m B.cells.length).getD v 0 ≠ 0 ↔
      ∃ c : Fin B.cells.length, B.outM m (B.refs c).faceA ∧ v ∈ B.cells[c].verts := by
  rw [l107OutCellVPref, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn]
  split_ifs with h
  · exact ⟨fun _ => let ⟨c, _, h2, h3⟩ := h; ⟨c, h2, h3⟩, fun _ => by decide⟩
  · exact ⟨fun h0 => absurd rfl h0, fun ⟨c, h2, h3⟩ => absurd ⟨c, c.2, h2, h3⟩ h⟩

lemma l107OutCellEPref_getD_full (m : ℕ) {e : ℕ} (he : e < G.m) :
    (B.l107OutCellEPref m B.cells.length).getD e 0 ≠ 0 ↔
      ∃ c : Fin B.cells.length, B.outM m (B.refs c).faceA ∧ e ∈ B.cells[c].edges := by
  rw [l107OutCellEPref, List.getD_eq_getElem _ _ (by simp [he]), List.getElem_ofFn]
  split_ifs with h
  · exact ⟨fun _ => let ⟨c, _, h2, h3⟩ := h; ⟨c, h2, h3⟩, fun _ => by decide⟩
  · exact ⟨fun h0 => absurd rfl h0, fun ⟨c, h2, h3⟩ => absurd ⟨c, c.2, h2, h3⟩ h⟩

lemma l107OutCellVPref_succ_pos {m k : ℕ} (hk : k < B.cells.length)
    (hA : B.outM m (B.refs ⟨k, hk⟩).faceA) :
    l107MarkListMask (B.l107OutCellVPref m k) B.cells[k].verts = B.l107OutCellVPref m (k + 1) := by
  apply List.ext_getElem (by rw [l107MarkListMask_length]; simp [l107OutCellVPref])
  intro v h1 _
  have hv : v < G.n := by rw [l107MarkListMask_length] at h1; simpa [l107OutCellVPref] using h1
  rw [← List.getD_eq_getElem _ _ h1, l107MarkListMask_getD _ _ (by simp [l107OutCellVPref, hv])]
  simp only [l107OutCellVPref]
  rw [List.getD_eq_getElem _ _ (by simp [hv])]
  simp only [List.getElem_ofFn]
  by_cases hmem : v ∈ B.cells[k].verts
  · rw [ite_eq_left hmem, ite_eq_left (⟨⟨k, hk⟩, Nat.lt_succ_self k, hA, hmem⟩)]
  · rw [ite_eq_right hmem]
    have hiff : (∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ v ∈ B.cells[c].verts) ↔
        (∃ c : Fin B.cells.length, c.1 < k + 1 ∧ B.outM m (B.refs c).faceA ∧ v ∈ B.cells[c].verts) := by
      constructor
      · rintro ⟨c, hc1, hc2, hc3⟩; exact ⟨c, by wr_omega, hc2, hc3⟩
      · rintro ⟨c, hc1, hc2, hc3⟩
        by_cases hck : c.1 = k
        · have heq : c = ⟨k, hk⟩ := Fin.ext hck
          rw [heq] at hc3; exact absurd hc3 hmem
        · exact ⟨c, by wr_omega, hc2, hc3⟩
    by_cases h : ∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ v ∈ B.cells[c].verts
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

lemma l107OutCellVPref_succ_neg {m k : ℕ} (hk : k < B.cells.length)
    (hA : ¬ B.outM m (B.refs ⟨k, hk⟩).faceA) :
    B.l107OutCellVPref m k = B.l107OutCellVPref m (k + 1) := by
  apply List.ext_getElem (by simp [l107OutCellVPref])
  intro v h1 _
  have hv : v < G.n := by simpa [l107OutCellVPref] using h1
  simp only [l107OutCellVPref, List.getElem_ofFn]
  have hiff : (∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ v ∈ B.cells[c].verts) ↔
      (∃ c : Fin B.cells.length, c.1 < k + 1 ∧ B.outM m (B.refs c).faceA ∧ v ∈ B.cells[c].verts) := by
    constructor
    · rintro ⟨c, hc1, hc2, hc3⟩; exact ⟨c, by wr_omega, hc2, hc3⟩
    · rintro ⟨c, hc1, hc2, hc3⟩
      by_cases hck : c.1 = k
      · have heq : c = ⟨k, hk⟩ := Fin.ext hck; exact absurd (heq ▸ hc2) hA
      · exact ⟨c, by wr_omega, hc2, hc3⟩
  by_cases h : ∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ v ∈ B.cells[c].verts
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

lemma l107OutCellEPref_succ_pos {m k : ℕ} (hk : k < B.cells.length)
    (hA : B.outM m (B.refs ⟨k, hk⟩).faceA) :
    l107MarkListMask (B.l107OutCellEPref m k) B.cells[k].edges = B.l107OutCellEPref m (k + 1) := by
  apply List.ext_getElem (by rw [l107MarkListMask_length]; simp [l107OutCellEPref])
  intro e h1 _
  have he : e < G.m := by rw [l107MarkListMask_length] at h1; simpa [l107OutCellEPref] using h1
  rw [← List.getD_eq_getElem _ _ h1, l107MarkListMask_getD _ _ (by simp [l107OutCellEPref, he])]
  simp only [l107OutCellEPref]
  rw [List.getD_eq_getElem _ _ (by simp [he])]
  simp only [List.getElem_ofFn]
  by_cases hmem : e ∈ B.cells[k].edges
  · rw [ite_eq_left hmem, ite_eq_left (⟨⟨k, hk⟩, Nat.lt_succ_self k, hA, hmem⟩)]
  · rw [ite_eq_right hmem]
    have hiff : (∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ e ∈ B.cells[c].edges) ↔
        (∃ c : Fin B.cells.length, c.1 < k + 1 ∧ B.outM m (B.refs c).faceA ∧ e ∈ B.cells[c].edges) := by
      constructor
      · rintro ⟨c, hc1, hc2, hc3⟩; exact ⟨c, by wr_omega, hc2, hc3⟩
      · rintro ⟨c, hc1, hc2, hc3⟩
        by_cases hck : c.1 = k
        · have heq : c = ⟨k, hk⟩ := Fin.ext hck
          rw [heq] at hc3; exact absurd hc3 hmem
        · exact ⟨c, by wr_omega, hc2, hc3⟩
    by_cases h : ∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ e ∈ B.cells[c].edges
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

lemma l107OutCellEPref_succ_neg {m k : ℕ} (hk : k < B.cells.length)
    (hA : ¬ B.outM m (B.refs ⟨k, hk⟩).faceA) :
    B.l107OutCellEPref m k = B.l107OutCellEPref m (k + 1) := by
  apply List.ext_getElem (by simp [l107OutCellEPref])
  intro e h1 _
  have he : e < G.m := by simpa [l107OutCellEPref] using h1
  simp only [l107OutCellEPref, List.getElem_ofFn]
  have hiff : (∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ e ∈ B.cells[c].edges) ↔
      (∃ c : Fin B.cells.length, c.1 < k + 1 ∧ B.outM m (B.refs c).faceA ∧ e ∈ B.cells[c].edges) := by
    constructor
    · rintro ⟨c, hc1, hc2, hc3⟩; exact ⟨c, by wr_omega, hc2, hc3⟩
    · rintro ⟨c, hc1, hc2, hc3⟩
      by_cases hck : c.1 = k
      · have heq : c = ⟨k, hk⟩ := Fin.ext hck; exact absurd (heq ▸ hc2) hA
      · exact ⟨c, by wr_omega, hc2, hc3⟩
  by_cases h : ∃ c : Fin B.cells.length, c.1 < k ∧ B.outM m (B.refs c).faceA ∧ e ∈ B.cells[c].edges
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

end BandSphere

/-! ## 2. Inner-mask prefix and surviving-cell edge membership -/

lemma l107p_survCell_edge_mem_holeE {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
    {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
    {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
    {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
    (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    (hA : d.IsAssign m Z₂ side) (o : Fin κ.openings)
    {k : Fin (d.sph o).cells.length} (hk : k ∈ (d.sph o).l107PeelSurvKs m)
    {e : ℕ} (he : e ∈ (d.sph o).cells[k].edges) :
    e ∈ l107ChildSetList S.graph.m (d.holeE m Z₂ side o) := by
  obtain ⟨hout, htop⟩ := ((d.sph o).l107PeelSurvKs_mem m k).mp hk
  have hholeE_lt : ∀ e' ∈ d.holeE m Z₂ side o, e' < S.graph.m := fun e' he' => by
    rcases he' with ⟨hcore, _⟩ | ⟨hreg, _⟩
    · exact ((d.sph o).insideE_ends ((d.sph o).coreE_sub_insideE hcore)).1
    · exact (d.regE_ends hreg).1
  rw [mem_l107ChildSetList hholeE_lt, ← d.child_holeE hm hA o e]
  exact Or.inr ⟨k, hout, htop, he⟩

/-- Prefix of `l107ChildInnerMask` after processing the first `j` surviving cells. -/
@[expose] noncomputable def l107InnerMaskPref {G : Graph} {n : ℕ} (B : BandSphere G n)
    (m q : ℕ) (hmq : m + q ≤ 3 * n) (E_ctr eList : List ℕ) (i : Fin q) (j : ℕ) : List ℕ :=
  eList.map fun e =>
    if e ∈ E_ctr ∨
        ∃ k ∈ (B.l107PeelSurvKs m).take j,
          B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs k).faceA B.fOpen ∧
            e ∈ B.cells[k].edges
    then 1 else 0

lemma l107InnerMaskPref_length {G : Graph} {n : ℕ} (B : BandSphere G n)
    (m q : ℕ) (hmq : m + q ≤ 3 * n) (E_ctr eList : List ℕ) (i : Fin q) (j : ℕ) :
    (l107InnerMaskPref B m q hmq E_ctr eList i j).length = eList.length := by
  simp [l107InnerMaskPref]

lemma l107InnerMaskPref_zero {G : Graph} {n : ℕ} (B : BandSphere G n)
    (m q : ℕ) (hmq : m + q ≤ 3 * n) (E_ctr eList : List ℕ) (i : Fin q) :
    l107InnerMaskPref B m q hmq E_ctr eList i 0 =
      eList.map fun e => if e ∈ E_ctr then 1 else 0 := by
  simp [l107InnerMaskPref]

lemma l107InnerMaskPref_full {G : Graph} {n : ℕ} (B : BandSphere G n)
    (m q : ℕ) (hmq : m + q ≤ 3 * n) (E_ctr eList : List ℕ) (i : Fin q) :
    l107InnerMaskPref B m q hmq E_ctr eList i (B.l107PeelSurvKs m).length =
      l107ChildInnerMask B m q hmq E_ctr eList i := by
  simp [l107InnerMaskPref, l107ChildInnerMask]

lemma l107InnerMaskPref_succ_pos {G : Graph} {n : ℕ} (B : BandSphere G n)
    (m q : ℕ) (hmq : m + q ≤ 3 * n) (E_ctr eList : List ℕ) (hnd : eList.Nodup)
    (i : Fin q) {j : ℕ} (hj : j < (B.l107PeelSurvKs m).length)
    (hsub : ∀ e ∈ B.cells[(B.l107PeelSurvKs m)[j]'hj].edges, e ∈ eList)
    (hsfs : B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩)
      (B.refs ((B.l107PeelSurvKs m)[j]'hj)).faceA B.fOpen) :
    l107MarkListMask (l107InnerMaskPref B m q hmq E_ctr eList i j)
      (B.cells[(B.l107PeelSurvKs m)[j]'hj].edges.map (l107ChildEInv eList)) =
      l107InnerMaskPref B m q hmq E_ctr eList i (j + 1) := by
  let k := (B.l107PeelSurvKs m)[j]'hj
  apply List.ext_getElem (by rw [l107MarkListMask_length, l107InnerMaskPref_length, l107InnerMaskPref_length])
  intro idx h1 h2
  have hidx : idx < eList.length := by
    rw [l107InnerMaskPref_length] at h2; exact h2
  rw [← List.getD_eq_getElem _ _ h1,
    l107MarkListMask_getD _ _ (by rw [l107InnerMaskPref_length]; exact hidx)]
  simp only [l107InnerMaskPref]
  rw [List.getD_eq_getElem _ _ (by simp [hidx])]
  simp only [List.getElem_map]
  have hmem_iff : idx ∈ B.cells[k].edges.map (l107ChildEInv eList) ↔ eList[idx]'hidx ∈ B.cells[k].edges := by
    constructor
    · intro hm
      obtain ⟨e, he, hinv⟩ := List.mem_map.mp hm
      have hget := (l107ChildGetD_eInv (hsub e he)).1
      rw [hinv, List.getD_eq_getElem _ _ hidx] at hget
      rwa [hget]
    · intro hm
      refine List.mem_map.mpr ⟨eList[idx]'hidx, hm, ?_⟩
      have := l107ChildEInv_getD hnd hidx
      rwa [List.getD_eq_getElem _ _ hidx] at this
  have htake : (B.l107PeelSurvKs m).take (j + 1) = (B.l107PeelSurvKs m).take j ++ [k] :=
    List.take_succ_eq_append_getElem hj
  by_cases hm : eList[idx]'hidx ∈ B.cells[k].edges
  · rw [ite_eq_left (hmem_iff.mpr hm)]
    have hex : ∃ c ∈ (B.l107PeelSurvKs m).take (j + 1),
        B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs c).faceA B.fOpen ∧
          eList[idx]'hidx ∈ B.cells[c].edges :=
      ⟨k, by rw [htake]; simp, hsfs, hm⟩
    rw [ite_eq_left (Or.inr hex)]
  · rw [ite_eq_right (fun h => hm (hmem_iff.mp h))]
    have hiff : (eList[idx]'hidx ∈ E_ctr ∨
        ∃ c ∈ (B.l107PeelSurvKs m).take j,
          B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs c).faceA B.fOpen ∧
            eList[idx]'hidx ∈ B.cells[c].edges) ↔
      (eList[idx]'hidx ∈ E_ctr ∨
        ∃ c ∈ (B.l107PeelSurvKs m).take (j + 1),
          B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs c).faceA B.fOpen ∧
            eList[idx]'hidx ∈ B.cells[c].edges) := by
      rw [htake]
      constructor
      · rintro (h | ⟨c, hc, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨c, List.mem_append_left _ hc, h1, h2⟩
      · rintro (h | ⟨c, hc, h1, h2⟩)
        · exact Or.inl h
        · rcases List.mem_append.mp hc with hc' | hc'
          · exact Or.inr ⟨c, hc', h1, h2⟩
          · simp only [List.mem_singleton] at hc'; subst hc'; exact absurd h2 hm
    by_cases h : eList[idx]'hidx ∈ E_ctr ∨
        ∃ c ∈ (B.l107PeelSurvKs m).take j,
          B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs c).faceA B.fOpen ∧
            eList[idx]'hidx ∈ B.cells[c].edges
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

lemma l107InnerMaskPref_succ_neg {G : Graph} {n : ℕ} (B : BandSphere G n)
    (m q : ℕ) (hmq : m + q ≤ 3 * n) (E_ctr eList : List ℕ)
    (i : Fin q) {j : ℕ} (hj : j < (B.l107PeelSurvKs m).length)
    (hnsfs : ¬ B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩)
      (B.refs ((B.l107PeelSurvKs m)[j]'hj)).faceA B.fOpen) :
    l107InnerMaskPref B m q hmq E_ctr eList i j =
      l107InnerMaskPref B m q hmq E_ctr eList i (j + 1) := by
  let k := (B.l107PeelSurvKs m)[j]'hj
  have htake : (B.l107PeelSurvKs m).take (j + 1) = (B.l107PeelSurvKs m).take j ++ [k] :=
    List.take_succ_eq_append_getElem hj
  unfold l107InnerMaskPref
  apply List.map_congr_left
  intro e _
  have hiff : (e ∈ E_ctr ∨
      ∃ c ∈ (B.l107PeelSurvKs m).take j,
        B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs c).faceA B.fOpen ∧
          e ∈ B.cells[c].edges) ↔
    (e ∈ E_ctr ∨
      ∃ c ∈ (B.l107PeelSurvKs m).take (j + 1),
        B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs c).faceA B.fOpen ∧
          e ∈ B.cells[c].edges) := by
    rw [htake]
    constructor
    · rintro (h | ⟨c, hc, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, List.mem_append_left _ hc, h1, h2⟩
    · rintro (h | ⟨c, hc, h1, h2⟩)
      · exact Or.inl h
      · rcases List.mem_append.mp hc with hc' | hc'
        · exact Or.inr ⟨c, hc', h1, h2⟩
        · simp only [List.mem_singleton] at hc'; subst hc'; exact absurd h1 hnsfs
  by_cases h : e ∈ E_ctr ∨
      ∃ c ∈ (B.l107PeelSurvKs m).take j,
        B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs c).faceA B.fOpen ∧
          e ∈ B.cells[c].edges
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

end

end MinorDecomp
