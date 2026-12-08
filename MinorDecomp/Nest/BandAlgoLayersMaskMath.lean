/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107BandData
public import MinorDecomp.Surface.PasteWords
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Side Masks & Band Outputs (Lemma 10.7)

Pure mathematical definitions and correctness theorems for the side-mask and band-output half of
the band-layers step of **Lemma 10.7** (`lem:band-step` of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)):

1. **Deterministic side masks (`bandInsideVertMaskDet`, `bandInsideEdgeMaskDet`,
   `bandCoreVertMaskDet`, `bandCoreEdgeMaskDet`)** with exact `↔` theorems matching
   `BandSphere.insideV`, `BandSphere.insideE`, `BandSphere.coreV`, `BandSphere.coreE`
   (`Nest/Lemma107BandData.lean`).
2. **Deterministic band outputs (`bandVoutMaskDet`, `bandEoutMaskDet`, `bandOpeningDet`,
   `bandCutDet`, `bandJoinDet`, `bandSelDet`)** with exact `=` / `↔` theorems matching
   `PlanarBandSphereBundle.hVout_def/hEout_def/hports0_eq/hports1_eq`
   (`Nest/Lemma107PlanarSphere.lean`) and `cut`/`join`/`sel`
   (`Nest/Lemma107PlanarData.lean`).
-/

namespace MinorDecomp

/-! ## 1. Deterministic Side Masks (`insideV`, `insideE`, `coreV`, `coreE`) -/

@[expose] public section

/-- Deterministic 0/1 mask of length `G.n` for `BandSphere.insideV i`. -/
def bandInsideVertMaskDet (n : ℕ) (M : NodeMap) (sideMask : List ℕ)
    (cells : List Cell) (faceAs : List ℕ) (D : Cycle) : List ℕ :=
  let m0 := List.replicate n 0
  let m1 := (List.range M.F).foldl (fun acc z =>
    if sideMask.getD z 0 = 1 then
      let c := M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc
    else acc) m0
  let m2 := (List.range cells.length).foldl (fun acc k =>
    if sideMask.getD (faceAs.getD k 0) 0 = 1 then
      (cells.getD k ⟨[], [], [], 0⟩).verts.foldl
        (fun a v => if v < a.length then a.set v 1 else a) acc
    else acc) m1
  D.verts.foldl (fun a v => if v < a.length then a.set v 1 else a) m2

/-- Deterministic 0/1 mask of length `G.m` for `BandSphere.insideE i`. -/
def bandInsideEdgeMaskDet (m : ℕ) (sideMask : List ℕ)
    (cells : List Cell) (faceAs : List ℕ) (D : Cycle) : List ℕ :=
  let m0 := List.replicate m 0
  let m1 := (List.range cells.length).foldl (fun acc k =>
    if sideMask.getD (faceAs.getD k 0) 0 = 1 then
      (cells.getD k ⟨[], [], [], 0⟩).edges.foldl
        (fun a e => if e < a.length then a.set e 1 else a) acc
    else acc) m0
  D.edges.foldl (fun a e => if e < a.length then a.set e 1 else a) m1

/-- Deterministic 0/1 mask of length `G.n` for `BandSphere.coreV`. -/
def bandCoreVertMaskDet (n : ℕ) (M : NodeMap) (sideMask onC : List ℕ)
    (cells : List Cell) (faceAs : List ℕ) : List ℕ :=
  let m0 := List.replicate n 0
  let m1 := (List.range M.F).foldl (fun acc z =>
    if sideMask.getD z 0 = 1 ∨ onC.getD z 0 = 1 then
      let c := M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc
    else acc) m0
  (List.range cells.length).foldl (fun acc k =>
    if sideMask.getD (faceAs.getD k 0) 0 = 1 then
      (cells.getD k ⟨[], [], [], 0⟩).verts.foldl
        (fun a v => if v < a.length then a.set v 1 else a) acc
    else acc) m1

/-- Deterministic 0/1 mask of length `G.m` for `BandSphere.coreE`. -/
def bandCoreEdgeMaskDet (m : ℕ) (sideMask : List ℕ)
    (cells : List Cell) (faceAs : List ℕ) : List ℕ :=
  let m0 := List.replicate m 0
  (List.range cells.length).foldl (fun acc k =>
    if sideMask.getD (faceAs.getD k 0) 0 = 1 then
      (cells.getD k ⟨[], [], [], 0⟩).edges.foldl
        (fun a e => if e < a.length then a.set e 1 else a) acc
    else acc) m0

end

private lemma foldl_mark_len (xs : List ℕ) (acc : List ℕ) :
    (xs.foldl (fun a v => if v < a.length then a.set v 1 else a) acc).length = acc.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, ih]
    split_ifs <;> simp

private lemma foldl_mark_getD (xs : List ℕ) (acc : List ℕ) {v : ℕ} (hv : v < acc.length) :
    (xs.foldl (fun a u => if u < a.length then a.set u 1 else a) acc).getD v 0 = 1 ↔
      acc.getD v 0 = 1 ∨ v ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hlen' : (if x < acc.length then acc.set x 1 else acc).length = acc.length := by
      split_ifs <;> simp
    rw [ih _ (by rw [hlen']; exact hv)]
    have hstep : (if x < acc.length then acc.set x 1 else acc).getD v 0 = 1 ↔
        acc.getD v 0 = 1 ∨ v = x := by
      by_cases hx : x < acc.length
      · rw [ite_eq_left hx, List.getD_eq_getElem _ _ (by simp; exact hv),
          List.getElem_set, List.getD_eq_getElem _ _ hv]
        by_cases hxv : x = v
        · subst hxv; simp
        · simp [hxv, Ne.symm hxv]
      · rw [ite_eq_right hx]
        have hne : v ≠ x := by wr_omega
        simp [hne]
    rw [hstep]; tauto

private lemma foldl_cells_len (ks : List ℕ) (sideMask faceAs : List ℕ) (cells : List Cell)
    (getL : Cell → List ℕ) (acc : List ℕ) :
    (ks.foldl (fun a k => if sideMask.getD (faceAs.getD k 0) 0 = 1 then
        (getL (cells.getD k ⟨[], [], [], 0⟩)).foldl
          (fun b u => if u < b.length then b.set u 1 else b) a else a) acc).length = acc.length := by
  induction ks generalizing acc with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.foldl_cons, ih]
    split_ifs
    · exact foldl_mark_len _ _
    · rfl

private lemma foldl_cells_getD (ks : List ℕ) (sideMask faceAs : List ℕ) (cells : List Cell)
    (getL : Cell → List ℕ) (acc : List ℕ) {v : ℕ} (hv : v < acc.length) :
    (ks.foldl (fun a k => if sideMask.getD (faceAs.getD k 0) 0 = 1 then
        (getL (cells.getD k ⟨[], [], [], 0⟩)).foldl
          (fun b u => if u < b.length then b.set u 1 else b) a else a) acc).getD v 0 = 1 ↔
      acc.getD v 0 = 1 ∨ ∃ k ∈ ks, sideMask.getD (faceAs.getD k 0) 0 = 1 ∧
        v ∈ getL (cells.getD k ⟨[], [], [], 0⟩) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hlen' : (if sideMask.getD (faceAs.getD k 0) 0 = 1 then
        (getL (cells.getD k ⟨[], [], [], 0⟩)).foldl
          (fun b u => if u < b.length then b.set u 1 else b) acc else acc).length = acc.length := by
      split_ifs
      · exact foldl_mark_len _ _
      · rfl
    rw [ih _ (by rw [hlen']; exact hv)]
    by_cases hs : sideMask.getD (faceAs.getD k 0) 0 = 1
    · rw [ite_eq_left hs, foldl_mark_getD _ _ hv]
      constructor
      · rintro ((hacc | hvmem) | ⟨k', hk', hsk', hvk'⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨k, Or.inl rfl, hs, hvmem⟩
        · exact Or.inr ⟨k', Or.inr hk', hsk', hvk'⟩
      · rintro (hacc | ⟨k', rfl | hk', hsk', hvk'⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr hvk')
        · exact Or.inr ⟨k', hk', hsk', hvk'⟩
    · rw [ite_eq_right hs]
      constructor
      · rintro (hacc | ⟨k', hk', hsk', hvk'⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨k', Or.inr hk', hsk', hvk'⟩
      · rintro (hacc | ⟨k', rfl | hk', hsk', hvk'⟩)
        · exact Or.inl hacc
        · exact absurd hsk' hs
        · exact Or.inr ⟨k', hk', hsk', hvk'⟩

private lemma foldl_flags_len (zs : List ℕ) (M : NodeMap) (pred : ℕ → Prop) [DecidablePred pred]
    (acc : List ℕ) :
    (zs.foldl (fun a z => if pred z then
        let c := M.labN z
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a
      else a) acc).length = acc.length := by
  induction zs generalizing acc with
  | nil => rfl
  | cons z rest ih =>
    simp only [List.foldl_cons, ih]
    split_ifs <;> simp

private lemma foldl_flags_getD (zs : List ℕ) (M : NodeMap) (pred : ℕ → Prop) [DecidablePred pred]
    (acc : List ℕ) {v : ℕ} (hv : v < acc.length) :
    (zs.foldl (fun a z => if pred z then
        let c := M.labN z
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a
      else a) acc).getD v 0 = 1 ↔
      acc.getD v 0 = 1 ∨ ∃ z ∈ zs, pred z ∧ M.labN z = v + 1 := by
  induction zs generalizing acc with
  | nil => simp
  | cons z rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hlen' : (if pred z then
        let c := M.labN z
        if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc
      else acc).length = acc.length := by dsimp only; split_ifs <;> simp
    rw [ih _ (by rw [hlen']; exact hv)]
    have hstep : (if pred z then
        let c := M.labN z
        if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc
      else acc).getD v 0 = 1 ↔ acc.getD v 0 = 1 ∨ (pred z ∧ M.labN z = v + 1) := by
      by_cases hp : pred z
      · rw [ite_eq_left hp]
        dsimp only
        by_cases h0 : M.labN z = 0
        · rw [ite_eq_left h0]; simp [h0]
        · rw [ite_eq_right h0]
          by_cases hlt : M.labN z - 1 < acc.length
          · rw [ite_eq_left hlt, List.getD_eq_getElem _ _ (by simp; exact hv),
              List.getElem_set, List.getD_eq_getElem _ _ hv]
            by_cases heq : M.labN z - 1 = v
            · have hl : M.labN z = v + 1 := by wr_omega
              simp [hp, hl]
            · have hl : M.labN z ≠ v + 1 := by wr_omega
              simp [heq, hp, hl]
          · rw [ite_eq_right hlt]
            have hl : M.labN z ≠ v + 1 := by wr_omega
            simp [hl]
      · rw [ite_eq_right hp]; simp [hp]
    rw [hstep]
    constructor
    · rintro ((hacc | ⟨hp, hl⟩) | ⟨z', hz', hp', hl'⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨z, Or.inl rfl, hp, hl⟩
      · exact Or.inr ⟨z', Or.inr hz', hp', hl'⟩
    · rintro (hacc | ⟨z', rfl | hz', hp', hl'⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr ⟨hp', hl'⟩)
      · exact Or.inr ⟨z', hz', hp', hl'⟩

public section

theorem bandInsideVertMaskDet_spec {G : Graph} {n : ℕ} (B : BandSphere G n)
    (i : Fin (3 * n + 2)) (sideMask faceAs : List ℕ)
    (hside : ∀ z : Fin B.M.F, sideMask.getD z.1 0 = 1 ↔ onChosenSide B.M.toMap (B.Γ i) B.fOpen z)
    (hfaceAs : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    let mask := bandInsideVertMaskDet G.n B.M sideMask B.cells faceAs (B.D i)
    mask.length = G.n ∧ ∀ v < G.n, (mask.getD v 0 = 1 ↔ v ∈ B.insideV i) := by
  intro mask
  have hm0 : (List.replicate G.n 0).length = G.n := List.length_replicate
  have hm1_len : (List.foldl (fun acc z => if sideMask.getD z 0 = 1 then
      let c := B.M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc else acc)
      (List.replicate G.n 0) (List.range B.M.F)).length = G.n := by
    rw [foldl_flags_len, hm0]
  have hm2_len : (List.foldl (fun (acc : List ℕ) k => if sideMask.getD (faceAs.getD k 0) 0 = 1 then
      (B.cells.getD k ⟨[], [], [], 0⟩).verts.foldl
        (fun (a : List ℕ) v => if v < a.length then a.set v 1 else a) acc else acc)
      (List.foldl (fun acc z => if sideMask.getD z 0 = 1 then
        let c := B.M.labN z
        if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc else acc)
        (List.replicate G.n 0) (List.range B.M.F))
      (List.range B.cells.length)).length = G.n := by
    rw [foldl_cells_len, hm1_len]
  refine ⟨by unfold mask bandInsideVertMaskDet; rw [foldl_mark_len]; exact hm2_len, fun v hv => ?_⟩
  unfold mask bandInsideVertMaskDet
  rw [foldl_mark_getD _ _ (by rw [hm2_len]; exact hv),
    foldl_cells_getD _ _ _ _ _ _ (by rw [hm1_len]; exact hv),
    foldl_flags_getD _ _ _ _ (by rw [hm0]; exact hv)]
  have hrep : (List.replicate G.n 0).getD v 0 ≠ 1 := by
    rw [List.getD_eq_getElem _ _ (by simp; exact hv)]; simp
  simp only [hrep, false_or, List.mem_range, BandSphere.insideV, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨z, hz, hs, hl⟩ | ⟨k, hk, hs, hvk⟩) | hvD)
    · left
      refine ⟨⟨z, hz⟩, (hside ⟨z, hz⟩).mp hs, ?_⟩
      simp only [NodeMap.labN, hz, dite_true] at hl
      cases hlb : B.M.lab ⟨z, hz⟩ with
      | none => simp [hlb, labCode] at hl
      | some u => simp [hlb, labCode] at hl; rw [hl]
    · right; left
      refine ⟨⟨k, hk⟩, (hside (B.refs ⟨k, hk⟩).faceA).mp (hfaceAs ⟨k, hk⟩ ▸ hs), ?_⟩
      rwa [List.getD_eq_getElem _ _ hk] at hvk
    · right; right; exact hvD
  · rintro (⟨z, hs, hl⟩ | ⟨k, hs, hvk⟩ | hvD)
    · left; left
      refine ⟨z.1, z.2, (hside z).mpr hs, ?_⟩
      simp [NodeMap.labN, z.2, hl, labCode]
    · left; right
      refine ⟨k.1, k.2, hfaceAs k ▸ (hside (B.refs k).faceA).mpr hs, ?_⟩
      rwa [List.getD_eq_getElem _ _ k.2]
    · right; exact hvD

theorem bandInsideEdgeMaskDet_spec {G : Graph} {n : ℕ} (B : BandSphere G n)
    (i : Fin (3 * n + 2)) (sideMask faceAs : List ℕ)
    (hside : ∀ z : Fin B.M.F, sideMask.getD z.1 0 = 1 ↔ onChosenSide B.M.toMap (B.Γ i) B.fOpen z)
    (hfaceAs : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    let mask := bandInsideEdgeMaskDet G.m sideMask B.cells faceAs (B.D i)
    mask.length = G.m ∧ ∀ e < G.m, (mask.getD e 0 = 1 ↔ e ∈ B.insideE i) := by
  intro mask
  have hm0 : (List.replicate G.m 0).length = G.m := List.length_replicate
  have hm1_len : (List.foldl (fun acc k => if sideMask.getD (faceAs.getD k 0) 0 = 1 then
      (B.cells.getD k ⟨[], [], [], 0⟩).edges.foldl
        (fun a e => if e < a.length then a.set e 1 else a) acc else acc)
      (List.replicate G.m 0) (List.range B.cells.length)).length = G.m := by
    rw [foldl_cells_len, hm0]
  refine ⟨by unfold mask bandInsideEdgeMaskDet; rw [foldl_mark_len]; exact hm1_len, fun e he => ?_⟩
  unfold mask bandInsideEdgeMaskDet
  rw [foldl_mark_getD _ _ (by rw [hm1_len]; exact he),
    foldl_cells_getD _ _ _ _ _ _ (by rw [hm0]; exact he)]
  have hrep : (List.replicate G.m 0).getD e 0 ≠ 1 := by
    rw [List.getD_eq_getElem _ _ (by simp; exact he)]; simp
  simp only [hrep, false_or, List.mem_range, BandSphere.insideE, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨k, hk, hs, hek⟩ | heD)
    · left
      refine ⟨⟨k, hk⟩, (hside (B.refs ⟨k, hk⟩).faceA).mp (hfaceAs ⟨k, hk⟩ ▸ hs), ?_⟩
      rwa [List.getD_eq_getElem _ _ hk] at hek
    · right; exact heD
  · rintro (⟨k, hs, hek⟩ | heD)
    · left
      refine ⟨k.1, k.2, hfaceAs k ▸ (hside (B.refs k).faceA).mpr hs, ?_⟩
      rwa [List.getD_eq_getElem _ _ k.2]
    · right; exact heD

theorem bandCoreVertMaskDet_spec {G : Graph} {n : ℕ} (B : BandSphere G n)
    (sideMask onC faceAs : List ℕ)
    (hside : ∀ z : Fin B.M.F, sideMask.getD z.1 0 = 1 ↔
      onChosenSide B.M.toMap (B.Γ (BandSphere.top n)) B.fOpen z)
    (honC : ∀ z : Fin B.M.F, onC.getD z.1 0 = 1 ↔
      B.M.OnCycle (B.Γ (BandSphere.top n)) z)
    (hfaceAs : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    let mask := bandCoreVertMaskDet G.n B.M sideMask onC B.cells faceAs
    mask.length = G.n ∧ ∀ v < G.n, (mask.getD v 0 = 1 ↔ v ∈ B.coreV) := by
  intro mask
  have hm0 : (List.replicate G.n 0).length = G.n := List.length_replicate
  have hm1_len : (List.foldl (fun acc z => if sideMask.getD z 0 = 1 ∨ onC.getD z 0 = 1 then
      let c := B.M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc else acc)
      (List.replicate G.n 0) (List.range B.M.F)).length = G.n := by
    rw [foldl_flags_len, hm0]
  refine ⟨by unfold mask bandCoreVertMaskDet; rw [foldl_cells_len]; exact hm1_len, fun v hv => ?_⟩
  unfold mask bandCoreVertMaskDet
  rw [foldl_cells_getD _ _ _ _ _ _ (by rw [hm1_len]; exact hv),
    foldl_flags_getD _ _ _ _ (by rw [hm0]; exact hv)]
  have hrep : (List.replicate G.n 0).getD v 0 ≠ 1 := by
    rw [List.getD_eq_getElem _ _ (by simp; exact hv)]; simp
  simp only [hrep, false_or, List.mem_range, BandSphere.coreV, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨z, hz, hs, hl⟩ | ⟨k, hk, hs, hvk⟩)
    · left
      refine ⟨⟨z, hz⟩, hs.elim (fun h => Or.inl ((hside ⟨z, hz⟩).mp h))
        (fun h => Or.inr ((honC ⟨z, hz⟩).mp h)), ?_⟩
      simp only [NodeMap.labN, hz, dite_true] at hl
      cases hlb : B.M.lab ⟨z, hz⟩ with
      | none => simp [hlb, labCode] at hl
      | some u => simp [hlb, labCode] at hl; rw [hl]
    · right
      refine ⟨⟨k, hk⟩, (hside (B.refs ⟨k, hk⟩).faceA).mp (hfaceAs ⟨k, hk⟩ ▸ hs), ?_⟩
      rwa [List.getD_eq_getElem _ _ hk] at hvk
  · rintro (⟨z, hs, hl⟩ | ⟨k, hs, hvk⟩)
    · left
      refine ⟨z.1, z.2, hs.elim (fun h => Or.inl ((hside z).mpr h))
        (fun h => Or.inr ((honC z).mpr h)), ?_⟩
      simp [NodeMap.labN, z.2, hl, labCode]
    · right
      refine ⟨k.1, k.2, hfaceAs k ▸ (hside (B.refs k).faceA).mpr hs, ?_⟩
      rwa [List.getD_eq_getElem _ _ k.2]

theorem bandCoreEdgeMaskDet_spec {G : Graph} {n : ℕ} (B : BandSphere G n)
    (sideMask faceAs : List ℕ)
    (hside : ∀ z : Fin B.M.F, sideMask.getD z.1 0 = 1 ↔
      onChosenSide B.M.toMap (B.Γ (BandSphere.top n)) B.fOpen z)
    (hfaceAs : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    let mask := bandCoreEdgeMaskDet G.m sideMask B.cells faceAs
    mask.length = G.m ∧ ∀ e < G.m, (mask.getD e 0 = 1 ↔ e ∈ B.coreE) := by
  intro mask
  have hm0 : (List.replicate G.m 0).length = G.m := List.length_replicate
  refine ⟨by unfold mask bandCoreEdgeMaskDet; rw [foldl_cells_len]; exact hm0, fun e he => ?_⟩
  unfold mask bandCoreEdgeMaskDet
  rw [foldl_cells_getD _ _ _ _ _ _ (by rw [hm0]; exact he)]
  have hrep : (List.replicate G.m 0).getD e 0 ≠ 1 := by
    rw [List.getD_eq_getElem _ _ (by simp; exact he)]; simp
  simp only [hrep, false_or, List.mem_range, BandSphere.coreE, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, hs, hek⟩
    refine ⟨⟨k, hk⟩, (hside (B.refs ⟨k, hk⟩).faceA).mp (hfaceAs ⟨k, hk⟩ ▸ hs), ?_⟩
    rwa [List.getD_eq_getElem _ _ hk] at hek
  · rintro ⟨k, hs, hek⟩
    refine ⟨k.1, k.2, hfaceAs k ▸ (hside (B.refs k).faceA).mpr hs, ?_⟩
    rwa [List.getD_eq_getElem _ _ k.2]

end

/-! ## 2. Deterministic Band Outputs (`Vout`, `Eout`, `opening`, `cut`, `join`, `sel`) -/

@[expose] public section

/-- Deterministic 0/1 mask of length `n` for `Vout` (`PlanarBandSphereBundle.hVout_def`):
`v ∈ Vout ↔ (v ∈ innerV ∧ v ∉ Z1 ∧ v ∉ rectV) ∨ v ∈ portsAll`. -/
def bandVoutMaskDet (n : ℕ) (innerVMask z1Mask rectVMask portsMask : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin n =>
    if (innerVMask.getD v.1 0 = 1 ∧ z1Mask.getD v.1 0 = 0 ∧ rectVMask.getD v.1 0 = 0) ∨
        portsMask.getD v.1 0 = 1 then 1 else 0

/-- Deterministic 0/1 mask of length `m` for `Eout` (`PlanarBandSphereBundle.hEout_def`):
`e ∈ Eout ↔ e ∈ innerE ∧ u ∉ Z1 ∧ w ∉ Z1 ∧ e ∉ rectE` where `(u, w) = G.edge e`. -/
def bandEoutMaskDet (G : Graph) (innerEMask z1Mask rectEMask : List ℕ) : List ℕ :=
  List.ofFn fun e : Fin G.m =>
    let ep := G.edge e
    if innerEMask.getD e.1 0 = 1 ∧ z1Mask.getD ep.1 0 = 0 ∧
        z1Mask.getD ep.2 0 = 0 ∧ rectEMask.getD e.1 0 = 0 then 1 else 0

/-- Deterministic opening terminal list (`hports0_eq`, `hports1_eq`, `Lemma107PlanarSphere.lean`):
`[cStart] ++ inSide ++ [cEnd] ++ inGap.reverse`. -/
def bandOpeningDet (cStart cEnd : ℕ) (inSide inGap : List ℕ) : List ℕ :=
  [cStart] ++ inSide ++ [cEnd] ++ inGap.reverse

/-- Deterministic first-hit index `cut` (`Lemma107PlanarData.lean`): first index
`j < P.verts.length` where `mask.getD P.verts[j] 0 = 1` (returns `P.verts.length` if none). -/
def bandCutDet (P : Path) (mask : List ℕ) : ℕ :=
  ((List.range P.verts.length).find? fun j => mask.getD (P.verts.getD j 0) 0 == 1).getD P.verts.length

/-- Deterministic last-hit index `join` (`Lemma107PlanarData.lean`): last index `j < cutLim`
where `maskA.getD P.verts[j] 0 = 1 ∧ maskB.getD P.verts[j] 0 = 1` (returns `0` if none). -/
def bandJoinDet (P : Path) (cutLim : ℕ) (maskA maskB : List ℕ) : ℕ :=
  (List.range cutLim).foldl (fun best j =>
    let v := P.verts.getD j 0
    if maskA.getD v 0 = 1 ∧ maskB.getD v 0 = 1 then j else best) 0

/-- Deterministic middle-path selection `sel` (`Lemma107PlanarData.lean`):
`t ↦ selAll[3 * n + 4 + t]` for `t < n`. -/
def bandSelDet (selAll : List ℕ) (n : ℕ) : List ℕ :=
  (selAll.drop (3 * n + 4)).take n

end

public section

theorem bandVoutMaskDet_spec {n : ℕ} (innerV Z1 rectV portsAll : Set ℕ)
    (innerVMask z1Mask rectVMask portsMask : List ℕ)
    (hI : ∀ v < n, innerVMask.getD v 0 = 1 ↔ v ∈ innerV)
    (hZ : ∀ v < n, z1Mask.getD v 0 = 0 ↔ v ∉ Z1)
    (hR : ∀ v < n, rectVMask.getD v 0 = 0 ↔ v ∉ rectV)
    (hP : ∀ v < n, portsMask.getD v 0 = 1 ↔ v ∈ portsAll) :
    let mask := bandVoutMaskDet n innerVMask z1Mask rectVMask portsMask
    mask.length = n ∧ ∀ v < n,
      (mask.getD v 0 = 1 ↔ (v ∈ innerV ∧ v ∉ Z1 ∧ v ∉ rectV) ∨ v ∈ portsAll) := by
  refine ⟨by simp only [bandVoutMaskDet, List.length_ofFn], fun v hv => ?_⟩
  rw [List.getD_eq_getElem (bandVoutMaskDet n innerVMask z1Mask rectVMask portsMask) 0
    (by simp only [bandVoutMaskDet, List.length_ofFn]; exact hv)]
  simp only [bandVoutMaskDet, List.getElem_ofFn]
  by_cases h : (innerVMask.getD v 0 = 1 ∧ z1Mask.getD v 0 = 0 ∧ rectVMask.getD v 0 = 0) ∨
      portsMask.getD v 0 = 1
  · rw [ite_eq_left h]
    simp only [hI v hv, hZ v hv, hR v hv, hP v hv] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    simp only [hI v hv, hZ v hv, hR v hv, hP v hv] at h
    exact ⟨fun h0 => by wr_omega, fun hh => absurd hh h⟩

theorem bandEoutMaskDet_spec {G : Graph}
    (hG : ∀ e : Fin G.m, (G.edge e).1 < G.n ∧ (G.edge e).2 < G.n)
    (innerE Z1 rectE : Set ℕ)
    (innerEMask z1Mask rectEMask : List ℕ)
    (hI : ∀ e < G.m, innerEMask.getD e 0 = 1 ↔ e ∈ innerE)
    (hZ : ∀ v < G.n, z1Mask.getD v 0 = 0 ↔ v ∉ Z1)
    (hR : ∀ e < G.m, rectEMask.getD e 0 = 0 ↔ e ∉ rectE) :
    let mask := bandEoutMaskDet G innerEMask z1Mask rectEMask
    mask.length = G.m ∧ ∀ (e : ℕ) (he : e < G.m),
      (mask.getD e 0 = 1 ↔ e ∈ innerE ∧ (G.edge ⟨e, he⟩).1 ∉ Z1 ∧
        (G.edge ⟨e, he⟩).2 ∉ Z1 ∧ e ∉ rectE) := by
  refine ⟨by simp only [bandEoutMaskDet, List.length_ofFn], fun e he => ?_⟩
  obtain ⟨h1lt, h2lt⟩ := hG ⟨e, he⟩
  rw [List.getD_eq_getElem (bandEoutMaskDet G innerEMask z1Mask rectEMask) 0
    (by simp only [bandEoutMaskDet, List.length_ofFn]; exact he)]
  simp only [bandEoutMaskDet, List.getElem_ofFn]
  by_cases h : innerEMask.getD e 0 = 1 ∧ z1Mask.getD (G.edge ⟨e, he⟩).1 0 = 0 ∧
      z1Mask.getD (G.edge ⟨e, he⟩).2 0 = 0 ∧ rectEMask.getD e 0 = 0
  · rw [ite_eq_left h]
    simp only [hI e he, hZ _ h1lt, hZ _ h2lt, hR e he] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    simp only [hI e he, hZ _ h1lt, hZ _ h2lt, hR e he] at h
    exact ⟨fun h0 => by wr_omega, fun hh => absurd hh h⟩

theorem bandCutDet_spec {P : Path} {S : Set ℕ} {mask : List ℕ}
    (hmask : ∀ j < P.verts.length, mask.getD (P.verts.getD j 0) 0 = 1 ↔ P.verts.getD j 0 ∈ S)
    {k : ℕ} (hk : k < P.verts.length)
    (hmem : P.verts[k]'hk ∈ S)
    (hfirst : ∀ t (ht : t < k), P.verts[t]'(Nat.lt_trans ht hk) ∉ S) :
    bandCutDet P mask = k := by
  unfold bandCutDet
  have hfind : (List.range P.verts.length).find? (fun j => mask.getD (P.verts.getD j 0) 0 == 1) =
      some k := by
    rw [List.find?_eq_some_iff_getElem]
    have hpk : (mask.getD (P.verts.getD k 0) 0 == 1) = true := by
      rw [beq_iff_eq, hmask k hk, List.getD_eq_getElem _ _ hk]; exact hmem
    refine ⟨hpk, k, by simp [hk], by simp, fun j hj => ?_⟩
    rw [List.getElem_range]
    by_cases heq : mask.getD (P.verts.getD j 0) 0 = 1
    · have hlt : j < P.verts.length := Nat.lt_trans hj hk
      have hS := (hmask j hlt).mp heq
      rw [List.getD_eq_getElem _ _ hlt] at hS
      exact absurd hS (hfirst j hj)
    · rw [beq_false_of_ne heq]; rfl
  rw [hfind]; rfl

theorem bandJoinDet_spec {P : Path} {cutLim : ℕ} (hcut : cutLim ≤ P.verts.length)
    {A B : Set ℕ} {maskA maskB : List ℕ}
    (hA : ∀ j < cutLim, maskA.getD (P.verts.getD j 0) 0 = 1 ↔ P.verts.getD j 0 ∈ A)
    (hB : ∀ j < cutLim, maskB.getD (P.verts.getD j 0) 0 = 1 ↔ P.verts.getD j 0 ∈ B)
    (S : Finset (Fin cutLim))
    (hS : ∀ j : Fin cutLim, j ∈ S ↔ P.verts[j.1]'(Nat.lt_of_lt_of_le j.2 hcut) ∈ A ∧
      P.verts[j.1]'(Nat.lt_of_lt_of_le j.2 hcut) ∈ B)
    (hne : S.Nonempty) :
    bandJoinDet P cutLim maskA maskB = (S.max' hne).1 := by
  let m := (S.max' hne).1
  have hm_lt : m < cutLim := (S.max' hne).2
  have hm_in : P.verts[m]'(Nat.lt_of_lt_of_le hm_lt hcut) ∈ A ∧
      P.verts[m]'(Nat.lt_of_lt_of_le hm_lt hcut) ∈ B := (hS (S.max' hne)).mp (Finset.max'_mem S hne)
  have hmax : ∀ j (hj : j < cutLim),
      P.verts[j]'(Nat.lt_of_lt_of_le hj hcut) ∈ A ∧
      P.verts[j]'(Nat.lt_of_lt_of_le hj hcut) ∈ B → j ≤ m := fun j hj hab =>
    Finset.le_max' S ⟨j, hj⟩ ((hS ⟨j, hj⟩).mpr hab)
  suffices ∀ r ≤ cutLim, m < r →
      (List.range r).foldl (fun best j =>
        let v := P.verts.getD j 0
        if maskA.getD v 0 = 1 ∧ maskB.getD v 0 = 1 then j else best) 0 = m from
    this cutLim le_rfl hm_lt
  intro r hr hmr
  induction r with
  | zero => wr_omega
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    by_cases hrm : r = m
    · subst hrm
      have h1 : maskA.getD (P.verts.getD m 0) 0 = 1 :=
        (hA m hm_lt).mpr (by rw [List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hm_lt hcut)]; exact hm_in.1)
      have h2 : maskB.getD (P.verts.getD m 0) 0 = 1 :=
        (hB m hm_lt).mpr (by rw [List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hm_lt hcut)]; exact hm_in.2)
      rw [ite_eq_left ⟨h1, h2⟩]
    · have hnot : ¬ (maskA.getD (P.verts.getD r 0) 0 = 1 ∧ maskB.getD (P.verts.getD r 0) 0 = 1) := by
        rintro ⟨h1, h2⟩
        have ha := (hA r (by wr_omega)).mp h1
        have hb := (hB r (by wr_omega)).mp h2
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at ha hb
        have := hmax r (by wr_omega) ⟨ha, hb⟩
        wr_omega
      rw [ite_eq_right hnot]
      exact ih (by wr_omega) (by wr_omega)

theorem bandSelDet_getElem {selAll : List ℕ} {n : ℕ} (hlen : 4 * n + 4 ≤ selAll.length)
    (t : Fin n) :
    (bandSelDet selAll n)[t.1]'(by simp [bandSelDet]; wr_omega) =
      selAll[3 * n + 4 + t.1]'(by wr_omega) := by
  simp [bandSelDet]

end

end MinorDecomp
