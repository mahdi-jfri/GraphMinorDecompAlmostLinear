module

public import MinorDecomp.Wall.L131CylSpec
public import MinorDecomp.Wall.L131CylEmitMath
public import MinorDecomp.Wall.L131CylMasksMath
public import MinorDecomp.Nest.ScanAlgo
import MinorDecomp.Nest.BandAlgoRectRefineMath
import MinorDecomp.Nest.BandAlgoCropMath
import MinorDecomp.Wall.L131CylTablesMath
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# The Fixed Traced Map of Lemma 13.1 (`L131Pinned`)

Constructs a concrete `TracedMap` satisfying `L131Pinned` for any cylindrical rendition `R` of `S`
and bridges it to the closed-form cylinder parts (`l131CylPartsForm`) and inner-edge mask rows
(`l131MaskRow`) used by the Word-RAM program of Lemma 13.1 (`lem:wall-state`, Section 13) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026).

* `CellRefinement.withChord`: replaces the chord function of a `CellRefinement` by any function
  that agrees on distinct terminals.
* `l131Pinned_exists`: existence of `T : TracedMap S R` satisfying `L131Pinned T`.
* `l131Pinned_cylParts`: `cylParts T hR (fun _ => false) hN P = l131CylPartsForm …`.
* `l131Pinned_innerMask` and `l131Pinned_innerMask_of_scan`: `l131MaskRow R S.graph.m side =
  T.innerMask (fun _ => false) Γ`.
-/

namespace MinorDecomp

/-! ## 1. Replacing the Chord Table of a `CellRefinement` -/

@[expose] public section

/-- Replace the chord function of `cr : CellRefinement M c` by any `ch : ℕ → ℕ → Fin M.F` that
agrees with `cr.chord` on every ordered pair of distinct terminals of `c`. -/
def CellRefinement.withChord {M : NodeMap} {c : Cell} (cr : CellRefinement M c)
    (ch : ℕ → ℕ → Fin M.F)
    (h : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → ch a b = cr.chord a b) :
    CellRefinement M c where
  faceA := cr.faceA
  faceB := cr.faceB
  chord := ch
  faceB_eq_of_ne_two := cr.faceB_eq_of_ne_two
  faceA_ne_faceB_of_two := cr.faceA_ne_faceB_of_two
  port_in_faceA := cr.port_in_faceA
  port_in_faceB := cr.port_in_faceB
  chord_lab := fun a ha b hb hab => by
    rw [h a ha b hb hab]
    exact cr.chord_lab a ha b hb hab
  chord_t0 := fun a ha b hb hab => by
    rw [h a ha b hb hab, h b hb a ha (Ne.symm hab)]
    exact cr.chord_t0 a ha b hb hab
  chord_sameFace_faceA := fun a ha b hb hab => by
    rw [h a ha b hb hab]
    exact cr.chord_sameFace_faceA a ha b hb hab
  chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
    rw [h a ha b hb hab]
    exact cr.chord_t2_faceB_of_two h2 a ha b hb hab
  chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
    rw [h a ha b hb hab, h a' ha' b' hb' hab']
    exact cr.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab'
  tri_boundary := fun h3 z hz => by
    obtain ⟨a, ha, b, hb, hab, hse⟩ := cr.tri_boundary h3 z hz
    exact ⟨a, ha, b, hb, hab, (h a ha b hb hab).symm ▸ hse⟩
  tri_t2_ne := fun h3 a ha b hb hab => by
    rw [h a ha b hb hab]
    exact cr.tri_t2_ne h3 a ha b hb hab

end

end MinorDecomp

namespace MinorDecomp.Wall

/-! ## 2. Existence of a Pinned Traced Map (`l131Pinned_exists`) -/

private lemma filter_take_idxOf {α : Type*} [BEq α] [LawfulBEq α]
    (xs : List α) (hnd : xs.Nodup) (p : α → Bool) {k : ℕ} (hk : k < xs.length)
    (hp : p (xs[k]'hk) = true) :
    (xs.filter p).take ((xs.filter p).idxOf (xs[k]'hk)) = (xs.take k).filter p := by
  have hsplit : xs = xs.take k ++ (xs[k]'hk) :: xs.drop (k + 1) :=
    (List.take_append_drop k xs).symm.trans (congrArg (xs.take k ++ ·) (List.drop_eq_getElem_cons hk))
  have hnd_split : (xs.take k ++ (xs[k]'hk) :: xs.drop (k + 1)).Nodup := hsplit ▸ hnd
  have hnotmem : xs[k]'hk ∉ xs.take k := by
    intro hmem
    exact (List.nodup_append.mp hnd_split).2.2 (xs[k]'hk) hmem (xs[k]'hk) (List.mem_cons_self ..) rfl
  have hnotmem_f : xs[k]'hk ∉ (xs.take k).filter p := fun h => hnotmem (List.mem_filter.mp h).1
  have hf : xs.filter p = (xs.take k).filter p ++ (xs[k]'hk) :: (xs.drop (k + 1)).filter p := by
    have h := congrArg (List.filter p) hsplit
    simpa only [List.filter_append, List.filter_cons, hp, ↓reduceIte] using h
  have hidx : (xs.filter p).idxOf (xs[k]'hk) = ((xs.take k).filter p).length := by
    rw [hf, List.idxOf_append_of_notMem hnotmem_f, List.idxOf_cons_self, Nat.add_zero]
  rw [hidx, hf, List.take_left]

private lemma diskRefineChord_singleton_eq (M : NodeMap) (cells : List Cell) (base : ℕ → ℕ)
    {i : ℕ} (hi : i < cells.length) (a b : ℕ) :
    diskRefineChord M [cells[i]'hi] (fun _ => base i) 0 a b =
      diskRefineChord M cells base i a b := by
  unfold diskRefineChord
  simp only [List.length_singleton, Nat.zero_lt_one, ↓reduceDIte, List.getElem_cons_zero, hi]

private lemma l131PinChord_lt_F {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ) :
    l131PinChord R i.1 a b < (l131PinMap R).F := by
  have hbase := l131PinBase_add_le_l131PinMap_F hR hCyl i hi
  unfold l131PinChord diskRefineChord
  rw [dite_eq_left i.2]
  by_cases h2 : R.cells[i].ports.length = 2
  · have h4 := hbase.1 h2
    simp only [Fin.getElem_fin] at h2
    rw [ite_eq_left h2]
    split_ifs <;> wr_omega
  · have h2' : ¬ (R.cells[i.1]'i.2).ports.length = 2 := by simpa [Fin.getElem_fin] using h2
    rw [ite_eq_right h2']
    by_cases h3 : R.cells[i].ports.length = 3
    · have h12 := hbase.2 h3
      simp only [Fin.getElem_fin] at h3
      rw [ite_eq_left h3]
      dsimp only
      split_ifs <;> wr_omega
    · have h3' : ¬ (R.cells[i.1]'i.2).ports.length = 3 := by simpa [Fin.getElem_fin] using h3
      rw [ite_eq_right h3']
      obtain ⟨_, _, _, hf, _⟩ := hR.cell_props (List.getElem_mem i.2)
      exact Nat.lt_of_lt_of_le hf (l131PinMap_F_ge R)

public section

/-- For every cylindrical rendition `R` of `S`, there exists a traced map `T : TracedMap S R`
matching all closed forms of `L131Pinned`. -/
theorem l131Pinned_exists {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) :
    ∃ T : TracedMap S R, L131Pinned T := by
  let ordIdxs : List (Fin R.cells.length) :=
    (List.finRange R.cells.length).filter (fun i => decide (i.1 ≠ R.center))
  have hordIdxs_nd : ordIdxs.Nodup := (List.nodup_finRange _).filter _
  let cs : List Cell := ordIdxs.map (fun i => R.cells[i])
  have hcs_len : cs.length = ordIdxs.length := List.length_map _
  have hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    simp only [ordIdxs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    obtain ⟨hnd, _, _, hf, happ⟩ := hR.cell_props (List.getElem_mem i.2)
    exact ⟨hnd, hCyl.2 i hi, hf, happ⟩
  have hdist : ∀ a b : Fin cs.length, a ≠ b →
      ∀ (ha : cs[a].face < R.map.F) (hb : cs[b].face < R.map.F),
        ¬ R.map.SameFace ⟨cs[a].face, ha⟩ ⟨cs[b].face, hb⟩ := by
    intro a b hab ha hb
    have ha' : a.1 < ordIdxs.length := hcs_len ▸ a.2
    have hb' : b.1 < ordIdxs.length := hcs_len ▸ b.2
    have hi_ne : ordIdxs[a.1]'ha' ≠ ordIdxs[b.1]'hb' := fun h =>
      hab (Fin.ext ((List.Nodup.getElem_inj_iff hordIdxs_nd).mp h))
    have hca : cs[a] = R.cells[ordIdxs[a.1]'ha'] := by simp [cs]
    have hcb : cs[b] = R.cells[ordIdxs[b.1]'hb'] := by simp [cs]
    have hfa : (⟨cs[a].face, ha⟩ : Fin R.map.F) = ⟨R.cells[ordIdxs[a.1]'ha'].face, hca ▸ ha⟩ := by
      congr 1; exact congrArg Cell.face hca
    have hfb : (⟨cs[b].face, hb⟩ : Fin R.map.F) = ⟨R.cells[ordIdxs[b.1]'hb'].face, hcb ▸ hb⟩ := by
      congr 1; exact congrArg Cell.face hcb
    rw [hfa, hfb]
    exact hR.cells_face_disjoint hi_ne (hca ▸ ha) (hcb ▸ hb)
  obtain ⟨ms, hms_eq, hms_closed⟩ := refineCellsListDet_closed hR.map_valid cs hcs hdist
  have hmap_eq : ms.M'.toNodeMap = l131PinMap R := hms_eq
  have hF_eq : ms.M'.F = (l131PinMap R).F := congrArg (fun M : NodeMap => M.F) hmap_eq
  obtain ⟨ho_lt, ho_app⟩ := hR.outer_appears
  have hcenter : R.center < R.cells.length := hCyl.1
  obtain ⟨_, _, _, hc_lt, hc_app⟩ := hR.cell_props (List.getElem_mem hcenter)
  have ho_unt : ∀ c ∈ cs, ∀ hcf : c.face < R.map.F,
      ¬ R.map.SameFace ⟨c.face, hcf⟩ ⟨R.outer, ho_lt⟩ := by
    intro c hc hcf; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact hR.cell_ne_outer (List.getElem_mem i.2) hcf ho_lt
  have hc_unt : ∀ c ∈ cs, ∀ hcf : c.face < R.map.F,
      ¬ R.map.SameFace ⟨c.face, hcf⟩ ⟨R.cells[R.center].face, hc_lt⟩ := by
    intro c hc hcf; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    simp only [ordIdxs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    exact hR.cells_face_disjoint (show i ≠ ⟨R.center, hcenter⟩ from fun h => hi (congrArg Fin.val h)) hcf hc_lt
  let posOf (i : Fin R.cells.length) (hi : i.1 ≠ R.center) : Fin cs.length :=
    ⟨ordIdxs.idxOf i, by
      rw [hcs_len]; exact List.idxOf_lt_length_iff.mpr (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩)⟩
  have hcs_posOf : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center), cs[posOf i hi] = R.cells[i] := by
    intro i hi; simp only [cs, posOf, Fin.getElem_fin, List.getElem_map, List.getElem_idxOf]
  have hposOf_inj : ∀ (i j : Fin R.cells.length) (hi : i.1 ≠ R.center) (hj : j.1 ≠ R.center),
      posOf i hi = posOf j hj → i = j := by
    intro i j hi hj h
    have hi_m : i ∈ ordIdxs := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
    have hj_m : j ∈ ordIdxs := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩
    have hidx : ordIdxs.idxOf i = ordIdxs.idxOf j := congrArg Fin.val h
    have heq : ordIdxs[ordIdxs.idxOf i]'(List.idxOf_lt_length_iff.mpr hi_m) =
        ordIdxs[ordIdxs.idxOf j]'(List.idxOf_lt_length_iff.mpr hj_m) := by simp [hidx]
    simpa [List.getElem_idxOf] using heq
  have htake_posOf : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
      (refineCellsListDet R.map (cs.take (posOf i hi).1)).F = l131PinBase R i.1 := by
    intro i hi
    have hfilt := filter_take_idxOf (List.finRange R.cells.length) (List.nodup_finRange _)
      (fun j => decide (j.1 ≠ R.center)) (by simp [i.2] : i.1 < (List.finRange R.cells.length).length)
      (by simp [hi])
    have hget_i : (List.finRange R.cells.length)[i.1]'(by simp [i.2]) = i := by
      apply Fin.ext; simp
    rw [hget_i] at hfilt
    have hcs_take : cs.take (posOf i hi).1 =
        (((List.finRange R.cells.length).take i.1).filter (fun j => decide (j.1 ≠ R.center))).map
          (fun j => R.cells[j]) := by
      change (ordIdxs.map fun j => R.cells[j]).take (ordIdxs.idxOf i) = _
      rw [← List.map_take, hfilt]
    rw [hcs_take]
    rfl
  have hcast_faceA : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement ms.M'.toNodeMap c₁),
      (h ▸ cr).faceA = cr.faceA := fun h _ => by cases h; rfl
  have hcast_faceB : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement ms.M'.toNodeMap c₁),
      (h ▸ cr).faceB = cr.faceB := fun h _ => by cases h; rfl
  have hcast_chord : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement ms.M'.toNodeMap c₁) (a b : ℕ),
      (h ▸ cr).chord a b = cr.chord a b := fun h _ _ _ => by cases h; rfl
  have hch_agree : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
      a ∈ R.cells[i].ports → b ∈ R.cells[i].ports → a ≠ b →
      (⟨l131PinChord R i.1 a b, hF_eq.symm ▸ l131PinChord_lt_F hR hCyl i hi a b⟩ : Fin ms.M'.toNodeMap.F) =
        (hcs_posOf i hi ▸ ms.refs (posOf i hi)).chord a b := by
    intro i hi a b ha hb hab
    apply Fin.ext
    dsimp only
    rw [hcast_chord]
    have hcl := (hms_closed (posOf i hi)).2.2.2 a (hcs_posOf i hi ▸ ha) b (hcs_posOf i hi ▸ hb) hab
    rw [hcl]
    have hmk := htake_posOf i hi
    have hcs_eq : cs[posOf i hi] = R.cells[i.1]'i.2 := hcs_posOf i hi
    have harg : (fun _ : ℕ => (refineCellsListDet R.map (cs.take (posOf i hi).1)).F) =
        (fun _ : ℕ => l131PinBase R i.1) := funext fun _ => hmk
    rw [hcs_eq, harg, diskRefineChord_singleton_eq _ R.cells (l131PinBase R) i.2 a b]
    rfl
  let cData (i : Fin R.cells.length) (hi : i.1 ≠ R.center) :
      CellRefinement ms.M'.toNodeMap R.cells[i] :=
    (hcs_posOf i hi ▸ ms.refs (posOf i hi)).withChord
      (fun a b => ⟨l131PinChord R i.1 a b, hF_eq.symm ▸ l131PinChord_lt_F hR hCyl i hi a b⟩)
      (fun a ha b hb hab => hch_agree i hi a b ha hb hab)
  let T : TracedMap S R := {
    map := ms.M'.toNodeMap
    valid := ms.valid.1
    sphere := ms.euler.trans hR.map_sphere
    hF := ms.hF
    lab_old := ms.lab_old
    isNode_iff := ms.isNode_iff
    outerFlag := ⟨R.outer, Nat.lt_of_lt_of_le ho_lt ms.hF⟩
    outer_appears := ms.untouched_appears ⟨R.outer, ho_lt⟩ ho_unt S.sites ho_app
    centerFlag := ⟨R.cells[R.center].face, Nat.lt_of_lt_of_le hc_lt ms.hF⟩
    center_appears := fun _ => ms.untouched_appears ⟨R.cells[R.center].face, hc_lt⟩ hc_unt _ hc_app
    outer_ne_center := (ms.untouched_sameFace ⟨R.outer, ho_lt⟩ ho_unt ⟨R.cells[R.center].face, hc_lt⟩).not.mpr
      (fun h => hR.cell_ne_outer (List.getElem_mem hcenter) hc_lt ho_lt h.symm)
    cellData := cData
    cell_ne_outer := fun i hi => by
      dsimp only [cData, CellRefinement.withChord]
      rw [hcast_faceA, hcast_faceB]
      exact ms.refs_ne_untouched (posOf i hi) ⟨R.outer, ho_lt⟩ ho_unt
    cell_ne_center := fun i hi => by
      dsimp only [cData, CellRefinement.withChord]
      rw [hcast_faceA, hcast_faceB]
      exact ms.refs_ne_untouched (posOf i hi) ⟨R.cells[R.center].face, hc_lt⟩ hc_unt
    cells_face_disjoint := fun i j hi hj hij => by
      dsimp only [cData, CellRefinement.withChord]
      rw [hcast_faceA, hcast_faceB, hcast_faceA, hcast_faceB]
      exact ms.faces_disjoint (posOf i hi) (posOf j hj) (fun hp => hij (hposOf_inj i j hi hj hp))
    chords_disjoint_cells := fun i j hi hj hij a ha b hb hab a' ha' b' hb' hab' => by
      dsimp only [cData, CellRefinement.withChord]
      rw [hch_agree i hi a b ha hb hab, hch_agree j hj a' b' ha' hb' hab', hcast_chord, hcast_chord]
      exact ms.chords_disjoint (posOf i hi) (posOf j hj) (fun hp => hij (hposOf_inj i j hi hj hp))
        a (hcs_posOf i hi ▸ ha) b (hcs_posOf i hi ▸ hb) hab
        a' (hcs_posOf j hj ▸ ha') b' (hcs_posOf j hj ▸ hb') hab' }
  refine ⟨T, hmap_eq, rfl, fun _ => rfl, ?_, fun i hi a b _ _ => rfl⟩
  intro b i
  unfold TracedMap.shrunkFace l131PinShrunk
  rw [dite_eq_left i.2]
  by_cases hic : i.1 = R.center
  · rw [dite_eq_left hic, ite_eq_left hic]
    dsimp only [T]
    congr 2; exact hic.symm
  · rw [dite_eq_right hic, ite_eq_right hic]
    have hcl := hms_closed (posOf i hic)
    have hmk := htake_posOf i hic
    have hcs_eq := hcs_posOf i hic
    have hfaceA : (T.cellData i hic).faceA.1 = (ms.refs (posOf i hic)).faceA.1 := by
      dsimp only [T, cData, CellRefinement.withChord]; rw [hcast_faceA]
    have hfaceB : (T.cellData i hic).faceB.1 = (ms.refs (posOf i hic)).faceB.1 := by
      dsimp only [T, cData, CellRefinement.withChord]; rw [hcast_faceB]
    by_cases h2 : (R.cells[i.1]'i.2).ports.length = 2
    · rw [ite_eq_left h2]
      have hAB := hcl.1 (by simpa [hcs_eq] using h2)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [hfaceA, hAB.1, hmk]
      · simp only [↓reduceIte]
        rw [hfaceB, hAB.2, hmk]
    · rw [ite_eq_right h2]
      have hBA : (T.cellData i hic).faceB = (T.cellData i hic).faceA :=
        (T.cellData i hic).faceB_eq_of_ne_two (by simpa [Fin.getElem_fin] using h2)
      have hside : (if b = true then (T.cellData i hic).faceB else (T.cellData i hic).faceA).1 =
          (T.cellData i hic).faceA.1 := by cases b <;> simp [hBA]
      rw [hside, hfaceA]
      by_cases h3 : (R.cells[i.1]'i.2).ports.length = 3
      · rw [ite_eq_left h3]
        rw [hcl.2.1 (by simpa [hcs_eq] using h3), hmk]
      · rw [ite_eq_right h3]
        have h01 := hcl.2.2.1 (by simpa [hcs_eq] using h2) (by simpa [hcs_eq] using h3)
        rw [h01, hcs_eq]; rfl

/-! ## 3. Closed-Form Cylinder Parts (`l131Pinned_cylParts`) -/

/-- For any pinned traced map `T` (`L131Pinned T`) and nest `hN`, `cylParts` equals the
closed-form `l131CylPartsForm`. -/
theorem l131Pinned_cylParts {S : Society} {R : Rendition} {T : TracedMap S R}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (hPin : L131Pinned T)
    {σ : ℕ} {C : Fin σ → Cycle} (hN : T.IsNest hR C) (P : Fin σ → Path) :
    cylParts T hR (fun _ => false) hN P =
      l131CylPartsForm S R σ C P (fun i => T.innerMask (fun _ => false)
        (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))) := by
  unfold cylParts l131CylPartsForm
  have hmap : T.map.encode = (l131PinMap R).encode := congrArg NodeMap.encode hPin.1
  have hout : T.outerFlag.1 = R.outer := hPin.2.1
  have hctr : T.centerFlag.1 = (R.cells.getD R.center emptyCell).face := by
    rw [hPin.2.2.1 hCyl.1, List.getD_eq_getElem _ _ hCyl.1]
  have hshF : List.ofFn (fun i : Fin R.cells.length => (T.shrunkFace (fun _ => false) i).1) =
      List.ofFn (fun i : Fin R.cells.length => l131PinShrunk R false i.1) := by
    congr 1; funext i; exact hPin.2.2.2.1 false i
  have hshT : List.ofFn (fun i : Fin R.cells.length => (T.shrunkFace (fun _ => true) i).1) =
      List.ofFn (fun i : Fin R.cells.length => l131PinShrunk R true i.1) := by
    congr 1; funext i; exact hPin.2.2.2.1 true i
  have harc : List.ofFn (fun _ : Fin R.cells.length => (false).toNat) =
      List.replicate R.cells.length 0 := List.ofFn_const R.cells.length 0
  have hch : List.ofFn T.chordWords =
      List.ofFn (fun i : Fin R.cells.length => l131PinChordWords R i) := by
    congr 1; funext i
    unfold TracedMap.chordWords l131PinChordWords
    by_cases hic : i.1 = R.center
    · rw [dite_eq_left hic, ite_eq_left hic]
    · rw [dite_eq_right hic, ite_eq_right hic]
      refine List.flatMap_congr fun a ha => List.map_congr_left fun b hb => ?_
      exact hPin.2.2.2.2 i hic a b ha hb
  rw [hmap, hout, hctr, hshF, hshT, harc, hch]

/-! ## 4. Closed-Form Inner-Edge Mask (`l131Pinned_innerMask`) -/

/-- For any pinned traced map `T` (`L131Pinned T`), curve `Γ`, and disk-side indicator array `side`,
`l131MaskRow R S.graph.m side` equals `T.innerMask (fun _ => false) Γ`. -/
theorem l131Pinned_innerMask {S : Society} {R : Rendition} {T : TracedMap S R}
    (hR : R.IsRendition S) (hPin : L131Pinned T)
    (Γ : List (Fin T.map.F)) (side : List ℕ)
    (hside : ∀ z : Fin T.map.F, side.getD z.1 0 = 1 ↔ T.onDiskSide Γ z) :
    l131MaskRow R S.graph.m side = T.innerMask (fun _ => false) Γ := by
  have hmask := innerSideEdgeMask_iff T (fun _ => false) hside
  have he2c := rendition_edgeToCell_spec hR
  refine List.ext_getElem (by rw [l131MaskRow_length]; simp [TracedMap.innerMask]) ?_
  intro e he1 he2
  have he : e < S.graph.m := by rwa [l131MaskRow_length] at he1
  simp only [l131MaskRow, TracedMap.innerMask, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hiff :
      side.getD (l131PinShrunk R false ((edgeToCellPrefix R.cells S.graph.m R.cells.length).getD e 0)) 0 = 1 ↔
        e ∈ (T.innerSubgraph (fun _ => false) Γ).edges := by
    rw [← hmask.2 e he]
    dsimp only [innerSideEdgeMask]
    rw [markListMask_getD_ne_zero _ _ he]
    simp only [List.mem_flatMap, List.mem_range, beq_iff_eq]
    obtain ⟨hidx, he_in⟩ := he2c.2.2 e he
    wr_set idx := (edgeToCellPrefix R.cells S.graph.m R.cells.length).getD e 0
    have hsh : ∀ j : Fin R.cells.length,
        (List.ofFn fun i : Fin R.cells.length => (T.shrunkFace (fun _ => false) i).1).getD j.1 0 =
          l131PinShrunk R false j.1 := by
      intro j
      rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_ofFn]
      exact hPin.2.2.2.1 false j
    constructor
    · intro hs
      refine ⟨idx, hidx, ?_⟩
      rw [hsh ⟨idx, hidx⟩, ite_eq_left hs, List.getD_eq_getElem _ _ hidx]
      exact he_in
    · rintro ⟨j, hj, hmem⟩
      by_cases hs : side.getD
          ((List.ofFn fun i : Fin R.cells.length => (T.shrunkFace (fun _ => false) i).1).getD j 0) 0 = 1
      · rw [ite_eq_left hs, List.getD_eq_getElem _ _ hj] at hmem
        have hj_eq : idx = j := he2c.2.1 ⟨j, hj⟩ e hmem
        rw [hsh ⟨j, hj⟩] at hs
        rwa [hj_eq]
      · rw [ite_eq_right hs] at hmem
        simp at hmem
  by_cases h : e ∈ (T.innerSubgraph (fun _ => false) Γ).edges
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hs => h (hiff.mp hs)), ite_eq_right h]

/-- `l131Pinned_innerMask` directly from `IsFaceSideArray` on the tables of `l131PinMap R` starting
from the centre cell's face (the postcondition form of the cycle-mask BFS). -/
theorem l131Pinned_innerMask_of_scan {S : Society} {R : Rendition} {T : TracedMap S R}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (hPin : L131Pinned T)
    (Γ : List (Fin T.map.F)) (onC side : List ℕ)
    (honC : ∀ z : Fin T.map.F, onC.getD z.1 0 ≠ 0 ↔ T.map.OnCycle Γ z)
    (hscan : IsFaceSideArray (l131PinMap R).F
      (mapT0Table (l131PinMap R).toMap) (mapT1Table (l131PinMap R).toMap)
      (mapT2Table (l131PinMap R).toMap) onC (R.cells[R.center]'hCyl.1).face side) :
    l131MaskRow R S.graph.m side = T.innerMask (fun _ => false) Γ := by
  have hscan' : IsFaceSideArray T.map.F
      (mapT0Table T.map.toMap) (mapT1Table T.map.toMap)
      (mapT2Table T.map.toMap) onC T.centerFlag.1 side := by
    rw [hPin.2.2.1 hCyl.1, hPin.1]
    exact hscan
  have hiff := isFaceSideArray_iff_sameFaceSide T.valid.1 Γ T.centerFlag
    (mapT0Table_getD T.map.toMap) (mapT1Table_getD T.map.toMap) (mapT2Table_getD T.map.toMap)
    honC hscan'
  refine l131Pinned_innerMask hR hPin Γ side fun z => ?_
  rw [hiff z]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end

end MinorDecomp.Wall
