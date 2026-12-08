/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertRect
public import MinorDecomp.Nest.Lemma107PlanarGivenOfChoices
public import MinorDecomp.Nest.BandAlgoLetterHandleSides
public import MinorDecomp.Nest.BandAlgoLetterBuildMath
import all MinorDecomp.Nest.BandAlgoRectRefineMath
import all MinorDecomp.Nest.PlanarBandMixed
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 3 Certification for Planar Lemma 10.7 (`BandAlgoPlanarCertBand`)

1. Refinement metadata lemmas (`lcRefineCellBase_self_eq`, `lcRefineMeta_of_closed`): prove that
   `lcRefineFaceAs`, `lcRefineFaceBs`, and `lcRefineChordFn` match the `faceA`, `faceB`, and
   `chord` flags produced by `letterRefineAnnulus_det` and `letterRefineRect_det`.
2. Rotation/gap uniqueness (`rotate_nodup_split`) and `lcPasteNDet_eq`.
3. `planarRefBandDet_cert`: invokes `planarRectDet_cert` and `PlanarGiven.ofChoices_detSkel` with
   the deterministic annulus/rectangle refinements and builds the double-paste isomorphism
   `φ_ref : NodeMapIso rb.M_ref rb_det.M_ref`, proving exact alignment of `outer_ref`, `f_open1`,
   `f_open2`, `surfCells`, `surfFaceAs`, `surfFaceBs`, and `surfChord`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

/-! ## 1. Refinement Metadata Alignment (`lcRefineFaceAs/Bs/ChordFn`) -/

public section

private lemma ofEq_e_val {M₁ M₂ : NodeMap} (h : M₁ = M₂) (z : Fin M₁.F) :
    ((NodeMapIso.ofEq h).e z).1 = z.1 := by
  cases h; rfl

private lemma trans_e {M₁ M₂ M₃ : NodeMap} (a : NodeMapIso M₁ M₂) (b : NodeMapIso M₂ M₃)
    (z : Fin M₁.F) : (a.trans b).e z = b.e (a.e z) := rfl

private lemma getElem_eq_append_left {α : Type*} {l a b : List α} (h : l = a ++ b)
    {i : ℕ} (hi : i < a.length) (hl : i < l.length) : l[i]'hl = a[i]'hi := by
  subst h; exact List.getElem_append_left hi

private lemma getElem_eq_append_right {α : Type*} {l a b : List α} (h : l = a ++ b)
    {i : ℕ} (hge : a.length ≤ i) (hi : i - a.length < b.length) (hl : i < l.length) :
    l[i]'hl = b[i - a.length]'hi := by
  subst h; exact List.getElem_append_right hge

private theorem refineCellDet_F {M : NodeMap} (hM : M.IsValid) {c : Cell}
    (hnd : c.ports.Nodup) (_hle : c.ports.length ≤ 3)
    (hf : c.face < M.F) (happ : M.AppearsAround ⟨c.face, hf⟩ c.ports) :
    (refineCellDet M c).F =
      if c.ports.length = 2 then M.F + 4
      else if c.ports.length = 3 then M.F + 12
      else M.F := by
  by_cases h2 : c.ports.length = 2
  · have hscan := scanFaceCornersDet_spec hM hnd happ
    have hlen : ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1).length = 2 := by
      simp [hscan.1, h2]
    rcases hcs : ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1) with
      _ | ⟨x₀, _ | ⟨x₁, _ | _⟩⟩ <;> simp [hcs] at hlen
    unfold refineCellDet
    rw [dite_eq_left ⟨hf, Or.inl h2⟩, hcs]
    simp [h2, refineCellAtCorners, NodeMap.addEdge, Map.addEdge]
  · by_cases h3 : c.ports.length = 3
    · have hscan := scanFaceCornersDet_spec hM hnd happ
      have hlen : ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1).length = 3 := by
        simp [hscan.1, h3]
      rcases hcs : ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1) with
        _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;> simp [hcs] at hlen
      unfold refineCellDet
      rw [dite_eq_left ⟨hf, Or.inr h3⟩, hcs]
      simp [h3, refineCellAtCorners, NodeMap.addEdge, Map.addEdge]
    · unfold refineCellDet
      rw [dite_eq_right (by intro h; rcases h.2 with h' | h' <;> exact absurd h' (by assumption))]
      simp [h2, h3]

private theorem refineCellsListDet_append (M : NodeMap) (l₁ l₂ : List Cell) :
    refineCellsListDet M (l₁ ++ l₂) = refineCellsListDet (refineCellsListDet M l₁) l₂ := by
  induction l₁ generalizing M with
  | nil => rfl
  | cons c rest ih => simp [refineCellsListDet, ih]

theorem lcRefineCellBase_self_eq {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    ∀ k ≤ cs.length,
      lcRefineCellBase M.F cs cs.length k = (refineCellsListDet M (cs.take k)).F := by
  intro k
  induction k with
  | zero => intro _; simp [lcRefineCellBase, refineCellsListDet]
  | succ k ih =>
    intro hk
    have hklt : k < cs.length := by wr_omega
    have hfilt : ((List.range (k + 1)).filter fun i => decide (i ≠ cs.length)) =
        ((List.range k).filter fun i => decide (i ≠ cs.length)) ++ [k] := by
      rw [List.range_succ, List.filter_append]
      simp [show k ≠ cs.length by wr_omega]
    unfold lcRefineCellBase
    rw [hfilt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hih := ih (by wr_omega)
    unfold lcRefineCellBase at hih
    rw [hih, List.getD_eq_getElem _ _ hklt, List.take_succ_eq_append_getElem hklt,
      refineCellsListDet_append, refineCellsListDet, refineCellsListDet]
    -- Apply `refineCellsListDet_closed` to `cs.take k` so `cs[k]` is untouched and valid in `M_k`.
    have hcs_tk : ∀ c ∈ cs.take k, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
        ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports :=
      fun c hc => hcs c (List.mem_of_mem_take hc)
    have hdist_tk : ∀ i j : Fin (cs.take k).length, i ≠ j →
        ∀ (hi : (cs.take k)[i].face < M.F) (hj : (cs.take k)[j].face < M.F),
          ¬ M.SameFace ⟨(cs.take k)[i].face, hi⟩ ⟨(cs.take k)[j].face, hj⟩ := by
      intro i j hij hi hj
      have hi' : i.1 < cs.length := Nat.lt_of_lt_of_le i.2 (by rw [List.length_take]; exact Nat.min_le_right k cs.length)
      have hj' : j.1 < cs.length := Nat.lt_of_lt_of_le j.2 (by rw [List.length_take]; exact Nat.min_le_right k cs.length)
      have hgi : (cs.take k)[i] = cs[i.1]'hi' := List.getElem_take
      have hgj : (cs.take k)[j] = cs[j.1]'hj' := List.getElem_take
      have hne : (⟨i.1, hi'⟩ : Fin cs.length) ≠ ⟨j.1, hj'⟩ := fun h => by
        have hv : i.1 = j.1 := Fin.mk.inj h; exact hij (Fin.ext hv)
      have h := hdist ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne (hgi ▸ hi) (hgj ▸ hj)
      simpa [hgi, hgj] using h
    obtain ⟨ms_k, hms_k, _⟩ := refineCellsListDet_closed hM (cs.take k) hcs_tk hdist_tk
    obtain ⟨hnd_k, hle_k, hf_k, happ_k⟩ := hcs cs[k] (List.getElem_mem hklt)
    have hunt : ∀ c ∈ cs.take k, ∀ (hc : c.face < M.F),
          ¬ M.SameFace ⟨c.face, hc⟩ ⟨cs[k].face, hf_k⟩ := by
      intro c hc hcF
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hc
      have hj' : j < cs.length := by rw [List.length_take] at hj_lt; wr_omega
      have hj_lt_k : j < k := by rw [List.length_take] at hj_lt; wr_omega
      have hgj : (cs.take k)[j]'hj_lt = cs[j]'hj' := List.getElem_take
      have hne : (⟨j, hj'⟩ : Fin cs.length) ≠ ⟨k, hklt⟩ :=
        fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega
      have h := hdist ⟨j, hj'⟩ ⟨k, hklt⟩ hne (hgj ▸ hcF) hf_k
      simpa [hgj] using h
    have hM_k_val : (refineCellsListDet M (cs.take k)).IsValid := hms_k ▸ ms_k.valid.1
    have hf_mk : cs[k].face < (refineCellsListDet M (cs.take k)).F :=
      hms_k ▸ Nat.lt_of_lt_of_le hf_k ms_k.hF
    have happ_mk : (refineCellsListDet M (cs.take k)).AppearsAround ⟨cs[k].face, hf_mk⟩ cs[k].ports := by
      have h := ms_k.untouched_appears ⟨cs[k].face, hf_k⟩ hunt cs[k].ports happ_k
      have hf_eq : (NodeMapIso.ofEq hms_k).e ⟨cs[k].face, Nat.lt_of_lt_of_le hf_k ms_k.hF⟩ = ⟨cs[k].face, hf_mk⟩ :=
        Fin.ext (ofEq_e_val hms_k _)
      rw [← hf_eq]
      exact ((NodeMapIso.ofEq hms_k).appearsAround_iff _ _).mpr h
    exact (refineCellDet_F hM_k_val hnd_k hle_k hf_mk happ_mk).symm

theorem lcRefineMeta_of_closed {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩)
    (ms : MultiCellStep (letterBM M) cs)
    (hms : ms.M'.toNodeMap = refineCellsListDet M cs)
    (hcl : ∀ k : Fin cs.length,
      let M_k := refineCellsListDet M (cs.take k.1)
      (cs[k].ports.length = 2 → (ms.refs k).faceA.1 = M_k.F ∧ (ms.refs k).faceB.1 = M_k.F + 2) ∧
      (cs[k].ports.length = 3 → (ms.refs k).faceA.1 = M_k.F + 2) ∧
      (cs[k].ports.length ≠ 2 → cs[k].ports.length ≠ 3 → (ms.refs k).faceA.1 = cs[k].face) ∧
      (∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
        ((ms.refs k).chord a b).1 =
          diskRefineChord (refineCellsListDet M cs) [cs[k]] (fun _ => M_k.F) 0 a b)) :
    ∀ k : Fin cs.length,
      (lcRefineFaceAs M.F ms.M'.toNodeMap cs cs.length).getD k.1 0 = (ms.refs k).faceA.1 ∧
      (lcRefineFaceBs M.F ms.M'.toNodeMap cs cs.length).getD k.1 0 = (ms.refs k).faceB.1 ∧
      (∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
        lcRefineChordFn M.F ms.M'.toNodeMap cs cs.length k.1 a b = ((ms.refs k).chord a b).1) := by
  intro k
  have hbase : lcRefineCellBase M.F cs cs.length k.1 = (refineCellsListDet M (cs.take k.1)).F :=
    lcRefineCellBase_self_eq hM cs hcs hdist k.1 (le_of_lt k.2)
  obtain ⟨h2, h3, h0, hch⟩ := hcl k
  have hne : k.1 ≠ cs.length := ne_of_lt k.2
  have hget : cs.getD k.1 emptyCell = cs[k] := List.getD_eq_getElem cs emptyCell k.2
  refine ⟨?_, ?_, ?_⟩
  · have hlt : k.1 < (lcRefineFaceAs M.F ms.M'.toNodeMap cs cs.length).length := by
      simp [lcRefineFaceAs, k.2]
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [lcRefineFaceAs, List.getElem_map, List.getElem_range, hne, ↓reduceIte, hget, hbase]
    unfold lcCellRefMeta
    by_cases hp2 : cs[k].ports.length = 2
    · simp only [hp2, ↓reduceIte]; exact (h2 hp2).1.symm
    · by_cases hp3 : cs[k].ports.length = 3
      · simp only [hp3, ↓reduceIte]; exact (h3 hp3).symm
      · simp only [hp2, hp3, ↓reduceIte]; exact (h0 hp2 hp3).symm
  · have hlt : k.1 < (lcRefineFaceBs M.F ms.M'.toNodeMap cs cs.length).length := by
      simp [lcRefineFaceBs, k.2]
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [lcRefineFaceBs, List.getElem_map, List.getElem_range, hne, ↓reduceIte, hget, hbase]
    unfold lcCellRefMeta
    by_cases hp2 : cs[k].ports.length = 2
    · simp only [hp2, ↓reduceIte]; exact (h2 hp2).2.symm
    · have hfb := (ms.refs k).faceB_eq_of_ne_two hp2
      rw [hfb]
      by_cases hp3 : cs[k].ports.length = 3
      · simp only [hp3, ↓reduceIte]; exact (h3 hp3).symm
      · simp only [hp2, hp3, ↓reduceIte]; exact (h0 hp2 hp3).symm
  · intro a ha b hb hab
    rw [hch a ha b hb hab, ← hms]
    unfold lcRefineChordFn lcCellRefMeta diskRefineChord
    rw [hget, hbase]
    simp only [List.length_singleton, Nat.zero_lt_one, ↓reduceDIte, List.getElem_cons_zero,
      labN_sub_one_eq_labTable, Fin.getElem_fin]
    by_cases hp2 : cs[k.1].ports.length = 2
    · simp only [hp2, ↓reduceIte, eq_comm]
    · by_cases hp3 : cs[k.1].ports.length = 3
      · rw [ite_eq_right hp2, ite_eq_left hp3, ite_eq_right hp2, ite_eq_left hp3]
      · rw [ite_eq_right hp2, ite_eq_right hp3, ite_eq_right hp2, ite_eq_right hp3]

/-! ## 3. Rotation/Gap Uniqueness and `lcPasteNDet_eq` -/

theorem rotate_nodup_split {Ω : List ℕ} (hnd : Ω.Nodup) {shift x1 xR yR y1 : ℕ}
    {inX inG1 inY inG2 : List ℕ}
    (hrot : Ω.rotate shift =
      [x1] ++ inX ++ [xR] ++ inG1 ++ [yR] ++ inY ++ [y1] ++ inG2) :
    shift % Ω.length = Ω.idxOf x1 ∧
    let L := Ω.rotate (Ω.idxOf x1)
    let iYR := L.idxOf yR
    lcSlice L (inX.length + 2) iYR = inG1 ∧
    L.drop (iYR + inY.length + 2) = inG2 := by
  have hpos : 0 < Ω.length := by
    have := congrArg List.length hrot; simp at this; wr_omega
  have hget0 : (Ω.rotate shift)[0]'(by rw [List.length_rotate]; exact hpos) = x1 := by
    simp [hrot]
  rw [List.getElem_rotate, Nat.zero_add] at hget0
  have hx1_mem : x1 ∈ Ω := hget0 ▸ List.getElem_mem (Nat.mod_lt shift hpos)
  have hix_lt : Ω.idxOf x1 < Ω.length := List.idxOf_lt_length_iff.mpr hx1_mem
  have hmod : shift % Ω.length = Ω.idxOf x1 :=
    hnd.getElem_inj_iff.mp (hget0.trans (List.getElem_idxOf hix_lt).symm)
  have hL_eq : Ω.rotate (Ω.idxOf x1) =
      [x1] ++ inX ++ [xR] ++ inG1 ++ [yR] ++ inY ++ [y1] ++ inG2 := by
    rw [← hmod, List.rotate_mod, hrot]
  have hL_nd : (Ω.rotate (Ω.idxOf x1)).Nodup := List.nodup_rotate.mpr hnd
  have hpre : [x1] ++ inX ++ [xR] ++ inG1 ++ [yR] ++ inY ++ [y1] ++ inG2 =
      (([x1] ++ inX ++ [xR]) ++ inG1) ++ (yR :: (inY ++ [y1] ++ inG2)) := by
    simp [List.append_assoc]
  have hL_eq2 : Ω.rotate (Ω.idxOf x1) =
      (([x1] ++ inX ++ [xR]) ++ inG1) ++ (yR :: (inY ++ [y1] ++ inG2)) :=
    hL_eq.trans hpre
  have hidx_yR : (Ω.rotate (Ω.idxOf x1)).idxOf yR = (inX.length + 2) + inG1.length := by
    have hlt_yR : (inX.length + 2) + inG1.length < (Ω.rotate (Ω.idxOf x1)).length := by
      rw [hL_eq2]; simp; wr_omega
    have hget_yR : (Ω.rotate (Ω.idxOf x1))[(inX.length + 2) + inG1.length]'hlt_yR = yR := by
      have h1 : (([x1] ++ inX ++ [xR]) ++ inG1).length = (inX.length + 2) + inG1.length := by
        simp; wr_omega
      have h2 := List.getElem_append_right (as := ([x1] ++ inX ++ [xR]) ++ inG1)
        (bs := yR :: (inY ++ [y1] ++ inG2)) (i := (inX.length + 2) + inG1.length)
        (h₁ := by wr_omega) (h₂ := by rw [hL_eq2] at hlt_yR; exact hlt_yR)
      simp only [h1, Nat.sub_self, List.getElem_cons_zero] at h2
      simpa [hL_eq2] using h2
    exact (List.Nodup.idxOf_getElem hL_nd (i := (inX.length + 2) + inG1.length) hlt_yR).symm ▸
      congrArg (List.idxOf · (Ω.rotate (Ω.idxOf x1))) hget_yR.symm
  refine ⟨hmod, ?_, ?_⟩
  · dsimp only [lcSlice]
    rw [hidx_yR, hL_eq2]
    have h1 : ([x1] ++ inX ++ [xR]).length = inX.length + 2 := by simp
    rw [List.append_assoc, List.drop_append_of_le_length (by wr_omega),
      List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
      Nat.add_sub_cancel_left, List.take_left]
  · rw [hidx_yR, hL_eq2]
    have h2 : ((([x1] ++ inX ++ [xR]) ++ inG1) ++ (yR :: (inY ++ [y1] ++ inG2))) =
        (([x1] ++ inX ++ [xR]) ++ inG1 ++ [yR] ++ inY ++ [y1]) ++ inG2 := by
      simp [List.append_assoc]
    rw [h2]
    have hlen : (([x1] ++ inX ++ [xR]) ++ inG1 ++ [yR] ++ inY ++ [y1]).length =
        (inX.length + 2) + inG1.length + inY.length + 2 := by simp; wr_omega
    rw [show (inX.length + 2) + inG1.length + inY.length + 2 =
        (([x1] ++ inX ++ [xR]) ++ inG1 ++ [yR] ++ inY ++ [y1]).length from hlen.symm,
      List.drop_left]

theorem lcPasteNDet_eq {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) :
    lcPasteNDet M₁ M₂ x₁.1 x₂.1 =
      (NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂,
        NodeMap.pasteInLN M₁ x₁, NodeMap.pasteInRN M₁ M₂ x₁ x₂) := by
  have hex : ∃ (hx1 : x₁.1 < M₁.F) (hx2 : x₂.1 < M₂.F), M₁.IsClosed ∧ M₂.IsClosed ∧
      M₁.faceLength ⟨x₁.1, hx1⟩ = M₂.faceLength ⟨x₂.1, hx2⟩ ∧ M₂.IsSimpleFace ⟨x₂.1, hx2⟩ :=
    ⟨x₁.2, x₂.2, h1, h2, hL, hS₂⟩
  unfold lcPasteNDet
  rw [dite_eq_left hex]

/-! ## 4. Stage 3 Certificate (`PlanarBandCert`, `planarRefBandDet_cert`) -/

set_option genInjectivity false in
/-- Complete Stage 1–3 certification bundle parameterized on opaque `rc2` and `rb_det` so downstream
proofs never unfold `planarCropDet`, `planarRectDet`, or `planarRefBandDet`. -/
structure PlanarBandCertAt (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (cc : PlanarCropCert I) (rc2 : PlanarRectDet) (rb_det : PlanarRefBandDet) where
  sel : Fin (8 * I.n) → Fin I.r
  st_drawn : DrawnIsolatedStrip cc.rc.S_g (stripZ cc.rc.S_g st.M_Z) (8 * I.n) (bandStep_8n_ge2 cc.hn)
  rcert : PlanarRectCert cc (stripZ cc.rc.S_g st.M_Z) st_drawn rc2
  G : PlanarGiven (p := I.p) (n := I.n) I.T I.hR I.arcChoice I.hN I.P I.c I.r I.blk I.L I.Gd
    I.gpairs I.nG I.gap
  inG1 : List ℕ
  inG2 : List ℕ
  shift : ℕ
  rb : RefinedPlanarBand I.T I.hR I.arcChoice I.hN
    ⟨I.c + Wall.lemma106L I.p + 1, bandStep_g_lt cc.hn cc.hc_room⟩
    cc.rc (bandStep_8n_ge4 cc.hn) rcert.rect inG1 inG2
  Γ1 : Fin (3 * I.n + 2) → List (Fin rb.M_ref.F)
  Γ2 : Fin (3 * I.n + 2) → List (Fin rb.M_ref.F)
  φ_ref : NodeMapIso rb.M_ref rb_det.M_ref
  hG_Z : G.Z = (stripZ cc.rc.S_g st.M_Z).image cc.rc.emb.vEmb
  hG_g : G.g = I.c + Wall.lemma106L I.p + 1
  hG_Vout : G.Vout =
    {v | v ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts ∧
      v ∉ (stripZ cc.rc.S_g st.M_Z).image cc.rc.emb.vEmb ∧
      v ∉ cc.rc.emb.vEmb '' rcert.rect.V_rect} ∪
    {v | v ∈ (G.sph ⟨0, by decide⟩).ports} ∪ {v | v ∈ (G.sph ⟨1, by decide⟩).ports}
  hG_Eout : G.Eout =
    {e | ∃ h : e < I.S.graph.m, e ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).edges ∧
      (I.S.graph.edge ⟨e, h⟩).1 ∉ (stripZ cc.rc.S_g st.M_Z).image cc.rc.emb.vEmb ∧
      (I.S.graph.edge ⟨e, h⟩).2 ∉ (stripZ cc.rc.S_g st.M_Z).image cc.rc.emb.vEmb ∧
      e ∉ cc.rc.emb.eEmb '' rcert.rect.E_rect}
  hG_sel : ∀ t : Fin I.n, G.sel ⟨0, by decide⟩ t = sel ⟨3 * I.n + 4 + t.1, by have := t.2; wr_omega⟩
  hG_enter : ∀ o k, G.rays.enter o k = 0
  hG_rev : ∀ o, G.H.rev o = (o.1 != 0)
  hports0 : (G.sph ⟨0, by decide⟩).ports =
    [cc.rc.emb.vEmb rcert.rect.xR] ++ rcert.rect.inR.map cc.rc.emb.vEmb ++
      [cc.rc.emb.vEmb rcert.rect.yR] ++ inG1.reverse
  hports1 : (G.sph ⟨1, by decide⟩).ports =
    [cc.rc.emb.vEmb rcert.rect.y1] ++ rcert.rect.inL.map cc.rc.emb.vEmb ++
      [cc.rc.emb.vEmb rcert.rect.x1] ++ inG2.reverse
  hrails1 : ∀ i : Fin (3 * I.n + 2),
    ∀ v ∈ (cc.rc.emb.pushPath (st_drawn.rails ⟨8 * I.n - 3 - i.1, by have := cc.hn; have := i.2; wr_omega⟩)).verts,
      v ∈ ((G.sph ⟨0, by decide⟩).D i).verts
  hrails2 : ∀ i : Fin (3 * I.n + 2),
    ∀ v ∈ (cc.rc.emb.pushPath (st_drawn.rails ⟨2 + i.1, by have := cc.hn; have := i.2; wr_omega⟩)).verts,
      v ∈ ((G.sph ⟨1, by decide⟩).D i).verts
  hD1_parts : ∀ i : Fin (3 * I.n + 2),
    ∀ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts,
      v ∈ (I.C ⟨(I.c + Wall.lemma106L I.p + 1) + 1 + i.1,
        planarMergeRingLt i.2 (bandStep_g_room cc.hn cc.hc_room)⟩).verts ∨
      v ∈ (letterPath I.L I.r 0 (sel ⟨8 * I.n - 3 - i.1, by have := cc.hn; have := i.2; wr_omega⟩).1).verts
  hD2_parts : ∀ i : Fin (3 * I.n + 2),
    ∀ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts,
      v ∈ (I.C ⟨(I.c + Wall.lemma106L I.p + 1) + 1 + i.1,
        planarMergeRingLt i.2 (bandStep_g_room cc.hn cc.hc_room)⟩).verts ∨
      v ∈ (letterPath I.L I.r 0 (sel ⟨2 + i.1, by have := cc.hn; have := i.2; wr_omega⟩).1).verts
  hD_det : ∀ i : Fin (3 * I.n + 2),
    let kR : Fin (8 * I.n) := ⟨8 * I.n - 3 - i.1, by have := cc.hn; have := i.2; wr_omega⟩
    let kL : Fin (8 * I.n) := ⟨2 + i.1, by have := cc.hn; have := i.2; wr_omega⟩
    let radX (k : Fin (8 * I.n)) : Path :=
      I.P (I.blk ⟨(sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
    let radY (k : Fin (8 * I.n)) : Path :=
      I.P (I.blk ⟨2 * I.r - 1 - (sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
    let bx (k : Fin (8 * I.n)) : ℕ :=
      cc.bRay (I.blk ⟨(sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
    let by_ (k : Fin (8 * I.n)) : ℕ :=
      cc.bRay (I.blk ⟨2 * I.r - 1 - (sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
    let Ci := I.C ⟨(I.c + Wall.lemma106L I.p + 1) + 1 + i.1,
      planarMergeRingLt i.2 (bandStep_g_room cc.hn cc.hc_room)⟩
    let ciMask := markListMask I.S.graph.n Ci.verts
    let axR := lastIdxInMask ciMask (radX kR).verts
    let ayR := lastIdxInMask ciMask (radY kR).verts
    let axL := lastIdxInMask ciMask (radX kL).verts
    let ayL := lastIdxInMask ciMask (radY kL).verts
    let uXR := (radX kR).verts.getD axR 0; let uYR := (radY kR).verts.getD ayR 0
    let uXL := (radX kL).verts.getD axL 0; let uYL := (radY kL).verts.getD ayL 0
    (G.sph ⟨0, by decide⟩).D i = spliceCycleDet
      [lcCycleArcAvoiding Ci uXR uYR [uXL, uYL],
        (lcMidPath (radX kR) axR (bx kR) (cc.rc.emb.pushPath (st_drawn.rails kR)) (radY kR) ayR (by_ kR)).reverse] ∧
    (G.sph ⟨1, by decide⟩).D i = spliceCycleDet
      [lcCycleArcAvoiding Ci uYL uXL [uXR, uYR],
        lcMidPath (radX kL) axL (bx kL) (cc.rc.emb.pushPath (st_drawn.rails kL)) (radY kL) ayL (by_ kL)]
  hgap_sub : ∀ o (w : Fin (I.nG o) → ℕ),
    (∀ k, w k ∈ ((I.P (I.gap o k)).subpath 0 (G.rays.cut o k)).verts ∧
      w k ∈ ((G.sph o).D (BandSphere.top I.n)).verts) →
    (List.ofFn w).Sublist ((G.sph o).D (BandSphere.top I.n)).verts
  hΓ_all : ∀ i : Fin (3 * I.n + 2),
    PieceChordMatch I.S.graph rb.M_ref rb.surfCells rb.surfRefs ((G.sph ⟨0, by decide⟩).D i) (Γ1 i) ∧
    PieceChordMatch I.S.graph rb.M_ref rb.surfCells rb.surfRefs ((G.sph ⟨1, by decide⟩).D i) (Γ2 i) ∧
    rb.M_ref.IsCycle (Γ1 i) ∧ rb.M_ref.IsCycle (Γ2 i) ∧
    (∀ v, (∃ f ∈ Γ1 i, rb.M_ref.lab f = some v) ↔ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts ∧ rb.M_ref.IsNode v) ∧
    (∀ v, (∃ f ∈ Γ2 i, rb.M_ref.lab f = some v) ↔ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts ∧ rb.M_ref.IsNode v) ∧
    (∀ f ∈ Γ1 i, (∃ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts, rb.M_ref.lab f = some v) ∧
      ∃ v ∈ ((G.sph ⟨0, by decide⟩).D i).verts, rb.M_ref.lab (rb.M_ref.t0 f) = some v) ∧
    (∀ f ∈ Γ2 i, (∃ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts, rb.M_ref.lab f = some v) ∧
      ∃ v ∈ ((G.sph ⟨1, by decide⟩).D i).verts, rb.M_ref.lab (rb.M_ref.t0 f) = some v)
  peel0 : PlanarSpherePeelExplicit I.S.graph I.n rb.M_ref rb.f_open₁ rb.outer_ref
    rb.surfCells rb.surfRefs Γ1 (Γ2 (BandSphere.top I.n)) (G.sph ⟨0, by decide⟩)
  peel1 : PlanarSpherePeelExplicit I.S.graph I.n rb.M_ref rb.f_open₂ rb.outer_ref
    rb.surfCells rb.surfRefs Γ2 (Γ1 (BandSphere.top I.n)) (G.sph ⟨1, by decide⟩)
  peelHost : PlanarHostPeelExplicit rb.M_ref rb.outer_ref rb.surfCells rb.surfRefs
    (Γ1 (BandSphere.top I.n)) (Γ2 (BandSphere.top I.n))
    (G.sph ⟨0, by decide⟩).topList (G.sph ⟨1, by decide⟩).topList
    G.H.host (G.H.hole ⟨0, by decide⟩).1 (G.H.hole ⟨1, by decide⟩).1
  hrails_S : ∀ k : Fin (8 * I.n),
    cc.rc.emb.pushPath (st_drawn.rails k) = rc2.rails_S.getD k.1 ⟨[], []⟩
  hselAll : ∀ k : Fin (8 * I.n), rc2.selAll.getD k.1 0 = (sel k).1
  hzMask_len : rc2.zMask.length = I.S.graph.n
  hzMask_iff : ∀ v < I.S.graph.n,
    rc2.zMask.getD v 0 ≠ 0 ↔ v ∈ (stripZ cc.rc.S_g st.M_Z).image cc.rc.emb.vEmb
  hinG1_eq : rb_det.inG1 = inG1
  hinG2_eq : rb_det.inG2 = inG2
  houter_ref : (φ_ref.e rb.outer_ref).1 = rb_det.outer_ref
  hfopen1 : (φ_ref.e rb.f_open₁).1 = rb_det.f_open1
  hfopen2 : (φ_ref.e rb.f_open₂).1 = rb_det.f_open2
  hsurfCells_len : rb_det.surfCells.length = rb.surfCells.length
  hsurfCells_get : ∀ k : Fin rb.surfCells.length,
    rb_det.surfCells[k.1]'(hsurfCells_len.symm ▸ k.2) =
      { rb.surfCells[k] with face := (φ_ref.e (rb.surfRefs k).faceA).1 }
  hsurfFaceAs : ∀ k : Fin rb.surfCells.length,
    rb_det.surfFaceAs.getD k.1 0 = (φ_ref.e (rb.surfRefs k).faceA).1
  hsurfFaceBs : ∀ k : Fin rb.surfCells.length,
    rb_det.surfFaceBs.getD k.1 0 = (φ_ref.e (rb.surfRefs k).faceB).1
  hsurfChord : ∀ k : Fin rb.surfCells.length, ∀ a ∈ rb.surfCells[k].ports, ∀ b ∈ rb.surfCells[k].ports,
    a ≠ b → rb_det.surfChord k.1 a b = (φ_ref.e ((rb.surfRefs k).chord a b)).1

/-- Complete Stage 1–3 certification bundle specialized to `planarCropDet`, `planarRectDet`,
and `planarRefBandDet`. -/
abbrev PlanarBandCert (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (cc : PlanarCropCert I) :=
  PlanarBandCertAt I st cc (planarRectDet I (planarCropDet I) st)
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))

/-- Extract every field of `planarRefBandDet cr rc2` for opaque `cr, rc2` without triggering `whnf`
on `planarCropDet` or `planarRectDet`. -/
private lemma planarRefBandDet_fields (cr : PlanarCropDet) (rc2 : PlanarRectDet) :
    let rb := planarRefBandDet cr rc2
    let x1_face := if h : cr.hole_out < rb.M_A.F then (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, h⟩).1 else 0
    let p1 := lcPasteNDet rb.M_A rb.B x1_face 0
    let p2 := lcPasteNDet p1.1 rb.M_R (p1.2.2 2) rc2.f_rect
    rb.M_A = refineOrdCellsDet cr.M_out cr.outerCells cr.outerCells.length ∧
    rb.faceAs_A = lcRefineFaceAs cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length ∧
    rb.faceBs_A = lcRefineFaceBs cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length ∧
    rb.chordA = lcRefineChordFn cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length ∧
    rb.M_R = refineOrdCellsDet rc2.M_rect rc2.rectCells rc2.rectCells.length ∧
    rb.faceAs_R = lcRefineFaceAs rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length ∧
    rb.faceBs_R = lcRefineFaceBs rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length ∧
    rb.chordR = lcRefineChordFn rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length ∧
    rb.shift = cr.Ω_g.idxOf rc2.x1 ∧
    rb.inG1 = lcSlice (cr.Ω_g.rotate rb.shift) (rc2.inX.length + 2) ((cr.Ω_g.rotate rb.shift).idxOf rc2.yR) ∧
    rb.inG2 = (cr.Ω_g.rotate rb.shift).drop (((cr.Ω_g.rotate rb.shift).idxOf rc2.yR) + rc2.inY.length + 2) ∧
    rb.B = planarBandSkelDet rc2.x1 rc2.xR rc2.yR rc2.y1 rc2.inX rb.inG1 rc2.inY rb.inG2 rc2.inR rc2.inL ∧
    rb.M_ref = p2.1 ∧
    rb.outer_ref = p2.2.1 (p1.2.1 cr.outer_out) ∧
    rb.f_open1 = p2.2.1 (p1.2.2 16) ∧
    rb.f_open2 = p2.2.1 (p1.2.2 20) ∧
    rb.surfCells =
      ((List.range cr.outerCells.length).map fun k =>
        let c := cr.outerCells.getD k emptyCell
        { c with face := p2.2.1 (p1.2.1 (rb.faceAs_A.getD k 0)) }) ++
      ((List.range rc2.rectCells.length).map fun k =>
        let c := rc2.rectCells.getD k emptyCell
        { c with face := p2.2.2 (rb.faceAs_R.getD k 0) }) ∧
    rb.surfFaceAs = rb.faceAs_A.map (fun z => p2.2.1 (p1.2.1 z)) ++ rb.faceAs_R.map p2.2.2 ∧
    rb.surfFaceBs = rb.faceBs_A.map (fun z => p2.2.1 (p1.2.1 z)) ++ rb.faceBs_R.map p2.2.2 ∧
    rb.surfChord = (fun k a b =>
      if k < cr.outerCells.length then p2.2.1 (p1.2.1 (rb.chordA k a b))
      else p2.2.2 (rb.chordR (k - cr.outerCells.length) a b)) := by
  dsimp only
  have hMA : (planarRefBandDet cr rc2).M_A = refineOrdCellsDet cr.M_out cr.outerCells cr.outerCells.length := rfl
  have hFA : (planarRefBandDet cr rc2).faceAs_A = lcRefineFaceAs cr.M_out.F (planarRefBandDet cr rc2).M_A cr.outerCells cr.outerCells.length := by rw [hMA]; rfl
  have hFB : (planarRefBandDet cr rc2).faceBs_A = lcRefineFaceBs cr.M_out.F (planarRefBandDet cr rc2).M_A cr.outerCells cr.outerCells.length := by rw [hMA]; rfl
  have hCA : (planarRefBandDet cr rc2).chordA = lcRefineChordFn cr.M_out.F (planarRefBandDet cr rc2).M_A cr.outerCells cr.outerCells.length := by rw [hMA]; rfl
  have hMR : (planarRefBandDet cr rc2).M_R = refineOrdCellsDet rc2.M_rect rc2.rectCells rc2.rectCells.length := rfl
  have hFR : (planarRefBandDet cr rc2).faceAs_R = lcRefineFaceAs rc2.M_rect.F (planarRefBandDet cr rc2).M_R rc2.rectCells rc2.rectCells.length := by rw [hMR]; rfl
  have hFBR : (planarRefBandDet cr rc2).faceBs_R = lcRefineFaceBs rc2.M_rect.F (planarRefBandDet cr rc2).M_R rc2.rectCells rc2.rectCells.length := by rw [hMR]; rfl
  have hCR : (planarRefBandDet cr rc2).chordR = lcRefineChordFn rc2.M_rect.F (planarRefBandDet cr rc2).M_R rc2.rectCells rc2.rectCells.length := by rw [hMR]; rfl
  have hsh : (planarRefBandDet cr rc2).shift = cr.Ω_g.idxOf rc2.x1 := rfl
  have hG1 : (planarRefBandDet cr rc2).inG1 = lcSlice (cr.Ω_g.rotate (planarRefBandDet cr rc2).shift) (rc2.inX.length + 2) ((cr.Ω_g.rotate (planarRefBandDet cr rc2).shift).idxOf rc2.yR) := by rw [hsh]; rfl
  have hG2 : (planarRefBandDet cr rc2).inG2 = (cr.Ω_g.rotate (planarRefBandDet cr rc2).shift).drop (((cr.Ω_g.rotate (planarRefBandDet cr rc2).shift).idxOf rc2.yR) + rc2.inY.length + 2) := by rw [hsh]; rfl
  have hB : (planarRefBandDet cr rc2).B = planarBandSkelDet rc2.x1 rc2.xR rc2.yR rc2.y1 rc2.inX (planarRefBandDet cr rc2).inG1 rc2.inY (planarRefBandDet cr rc2).inG2 rc2.inR rc2.inL := by rw [hG1, hG2, hsh]; rfl
  refine ⟨hMA, hFA, hFB, hCA, hMR, hFR, hFBR, hCR, hsh, hG1, hG2, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hFA, hFR, hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hFA, hFR, hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hFB, hFBR, hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hCA, hCR, hMA, hB, hMR, hG1, hG2, hsh]; rfl

/-- Factor the double-paste isomorphism over plain map variables so `planarRefBandDet_cert_aux`
never carries nested `let`-bindings for `P1_math`, `P1_det`, `e1`, `e2`, `e3`. -/
private lemma doublePasteDetIso
    {M_A B M_R M_ref rb_M_ref : NodeMap}
    {x1_math : Fin M_A.F} {b1 b2 : Fin B.F} {fR : Fin M_R.F}
    (h1 : M_A.IsClosed) (hB : B.IsClosed)
    (hL1 : M_A.faceLength x1_math = B.faceLength b1) (hSb1 : B.IsSimpleFace b1)
    (hb12 : ¬ B.SameFace b1 b2)
    (hP1 : (M_A.pasteSimpleFace B x1_math b1 h1 hB hL1 hSb1).toMap.IsClosed)
    (h2 : M_R.IsClosed)
    (hL2 : (M_A.pasteSimpleFace B x1_math b1 h1 hB hL1 hSb1).faceLength
      (Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b2 hb12) = M_R.faceLength fR)
    (hS2 : M_R.IsSimpleFace fR)
    (hMref : M_ref = (M_A.pasteSimpleFace B x1_math b1 h1 hB hL1 hSb1).pasteSimpleFace M_R
      (Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b2 hb12) fR hP1 h2 hL2 hS2)
    {b2_n fR_n : ℕ} (hb2_n : b2.1 = b2_n) (hfR_n : fR.1 = fR_n)
    (hMref_det : rb_M_ref =
      (lcPasteNDet (NodeMap.pasteN M_A B x1_math b1 h1 hB hL1 hSb1) M_R
        (NodeMap.pasteInRN M_A B x1_math b1 b2_n) fR_n).1) :
    let P1_det := NodeMap.pasteN M_A B x1_math b1 h1 hB hL1 hSb1
    let p2 := lcPasteNDet P1_det M_R (NodeMap.pasteInRN M_A B x1_math b1 b2_n) fR_n
    let mapA_fn (z : ℕ) : ℕ := p2.2.1 (NodeMap.pasteInLN M_A x1_math z)
    let mapB_fn (z : ℕ) : ℕ := p2.2.1 (NodeMap.pasteInRN M_A B x1_math b1 z)
    let mapR_fn (z : ℕ) : ℕ := p2.2.2 z
    ∃ φ : NodeMapIso M_ref rb_M_ref,
      (∀ (z : Fin M_ref.F) (a : Fin M_A.F) (ha1 : ¬ M_A.SameFace x1_math a)
        (ha2 : ¬ (M_A.pasteSimpleFace B x1_math b1 h1 hB hL1 hSb1).SameFace
          (Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b2 hb12)
          (Map.pasteInL M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 a ha1)),
        z.1 = (Map.pasteInL (M_A.pasteSimpleFace B x1_math b1 h1 hB hL1 hSb1).toMap M_R.toMap
          (Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b2 hb12) fR hP1 h2 hL2 hS2
          (Map.pasteInL M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 a ha1) ha2).1 →
        (φ.e z).1 = mapA_fn a.1) ∧
      (∀ (z : Fin M_ref.F) (b : Fin B.F) (hb1 : ¬ B.SameFace b1 b)
        (hb2 : ¬ (M_A.pasteSimpleFace B x1_math b1 h1 hB hL1 hSb1).SameFace
          (Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b2 hb12)
          (Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b hb1)),
        z.1 = (Map.pasteInL (M_A.pasteSimpleFace B x1_math b1 h1 hB hL1 hSb1).toMap M_R.toMap
          (Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b2 hb12) fR hP1 h2 hL2 hS2
          (Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b hb1) hb2).1 →
        (φ.e z).1 = mapB_fn b.1) ∧
      (∀ (z : Fin M_ref.F) (c : Fin M_R.F) (hc : ¬ M_R.SameFace fR c),
        z.1 = (Map.pasteInR (M_A.pasteSimpleFace B x1_math b1 h1 hB hL1 hSb1).toMap M_R.toMap
          (Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b2 hb12) fR hP1 h2 hL2 hS2
          c hc).1 →
        (φ.e z).1 = mapR_fn c.1) := by
  let P1_math := M_A.pasteSimpleFace B x1_math b1 h1 hB hL1 hSb1
  let b2_math : Fin P1_math.F := Map.pasteInR M_A.toMap B.toMap x1_math b1 h1 hB hL1 hSb1 b2 hb12
  let P1_det := NodeMap.pasteN M_A B x1_math b1 h1 hB hL1 hSb1
  let e1 : NodeMapIso P1_math P1_det := pasteN_iso M_A B x1_math b1 h1 hB hL1 hSb1
  let b2_det : Fin P1_det.F := e1.e b2_math
  have hb2_det_val : b2_det.1 = NodeMap.pasteInRN M_A B x1_math b1 b2_n := by
    have h := pasteN_iso_inR M_A B x1_math b1 h1 hB hL1 hSb1 b2 hb12
    rw [hb2_n] at h; exact h
  have hP1_det_cl : P1_det.toMap.IsClosed := e1.toMapIso.isClosed_iff.mp hP1
  have hL2_det : P1_det.faceLength b2_det = M_R.faceLength fR :=
    (e1.toMapIso.faceLength_eq b2_math).symm.trans hL2
  let M_ref_mid := P1_det.pasteSimpleFace M_R b2_det fR hP1_det_cl h2 hL2_det hS2
  let M_ref_det := NodeMap.pasteN P1_det M_R b2_det fR hP1_det_cl h2 hL2_det hS2
  let e2 : NodeMapIso (P1_math.pasteSimpleFace M_R b2_math fR hP1 h2 hL2 hS2) M_ref_mid :=
    pasteSimpleFace_iso_congr e1 (NodeMapIso.ofEq rfl) rfl rfl
      hP1 h2 hP1_det_cl h2 hL2 hL2_det hS2 hS2
  let e3 : NodeMapIso M_ref_mid M_ref_det := pasteN_iso P1_det M_R b2_det fR hP1_det_cl h2 hL2_det hS2
  have hp2_eq : lcPasteNDet P1_det M_R (NodeMap.pasteInRN M_A B x1_math b1 b2_n) fR_n =
      (M_ref_det, NodeMap.pasteInLN P1_det b2_det, NodeMap.pasteInRN P1_det M_R b2_det fR) := by
    rw [← hb2_det_val, ← hfR_n]
    exact lcPasteNDet_eq hP1_det_cl h2 hL2_det hS2
  have hMref_eq : rb_M_ref = M_ref_det := by rw [hMref_det, hp2_eq]
  let φ : NodeMapIso M_ref rb_M_ref :=
    (NodeMapIso.ofEq hMref).trans (e2.trans (e3.trans (NodeMapIso.ofEq hMref_eq.symm)))
  have hφ_val : ∀ (z : Fin M_ref.F) (z' : Fin (P1_math.pasteSimpleFace M_R b2_math fR hP1 h2 hL2 hS2).F),
      z.1 = z'.1 → (φ.e z).1 = (e3.e (e2.e z')).1 := by
    intro z z' hzz'
    have h1' : (NodeMapIso.ofEq hMref).e z = z' := Fin.ext ((ofEq_e_val hMref z).trans hzz')
    dsimp only [φ]
    rw [trans_e, trans_e, trans_e, ofEq_e_val, h1']
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro z a ha1 ha2 hz
    dsimp only; rw [hp2_eq]; dsimp only
    rw [hφ_val z _ hz]
    have hs1 := pasteSimpleFace_iso_congr_inL e1 (NodeMapIso.ofEq rfl) rfl rfl
      hP1 h2 hP1_det_cl h2 hL2 hL2_det hS2 hS2 _ ha2
    have hs2 := pasteN_iso_inL P1_det M_R b2_det fR hP1_det_cl h2 hL2_det hS2
      (e1.e _) (fun hsf => ha2 ((e1.sameFace_iff b2_math _).mp hsf))
    have hs3 := pasteN_iso_inL M_A B x1_math b1 h1 hB hL1 hSb1 a ha1
    exact ((congrArg (fun x => (e3.e x).1) hs1).trans hs2).trans
      (congrArg (NodeMap.pasteInLN P1_det b2_det) hs3)
  · intro z b hb1 hb2 hz
    dsimp only; rw [hp2_eq]; dsimp only
    rw [hφ_val z _ hz]
    have hs1 := pasteSimpleFace_iso_congr_inL e1 (NodeMapIso.ofEq rfl) rfl rfl
      hP1 h2 hP1_det_cl h2 hL2 hL2_det hS2 hS2 _ hb2
    have hs2 := pasteN_iso_inL P1_det M_R b2_det fR hP1_det_cl h2 hL2_det hS2
      (e1.e _) (fun hsf => hb2 ((e1.sameFace_iff b2_math _).mp hsf))
    have hs3 := pasteN_iso_inR M_A B x1_math b1 h1 hB hL1 hSb1 b hb1
    exact ((congrArg (fun x => (e3.e x).1) hs1).trans hs2).trans
      (congrArg (NodeMap.pasteInLN P1_det b2_det) hs3)
  · intro z c hc hz
    dsimp only; rw [hp2_eq]; dsimp only
    rw [hφ_val z _ hz]
    have hs1 := pasteSimpleFace_iso_congr_inR e1 (NodeMapIso.ofEq rfl) rfl rfl
      hP1 h2 hP1_det_cl h2 hL2 hL2_det hS2 hS2 c hc
    have hs2 := pasteN_iso_inR P1_det M_R b2_det fR hP1_det_cl h2 hL2_det hS2 c hc
    exact (congrArg (fun x => (e3.e x).1) hs1).trans hs2

/-- Generic alignment for a concatenated mapped face-flag list (`surfFaceAs` and `surfFaceBs`). -/
private lemma surfFaceList_eq {nA nR nS : ℕ} (hS : nS = nA + nR)
    {listA listR surfList : List ℕ} {mapA mapR : ℕ → ℕ} {target : Fin nS → ℕ}
    (hdet : surfList = listA.map mapA ++ listR.map mapR)
    (hlenA : listA.length = nA) (hlenR : listR.length = nR)
    (hL : ∀ k : Fin nS, k.1 < nA → mapA (listA.getD k.1 0) = target k)
    (hR : ∀ k : Fin nS, nA ≤ k.1 → mapR (listR.getD (k.1 - nA) 0) = target k) :
    ∀ k : Fin nS, surfList.getD k.1 0 = target k := by
  intro k
  have hlt : k.1 < surfList.length := by
    rw [hdet, List.length_append, List.length_map, List.length_map, hlenA, hlenR, ← hS]; exact k.2
  rw [List.getD_eq_getElem surfList 0 hlt]
  by_cases hk : k.1 < nA
  · have hkA : k.1 < listA.length := hlenA.symm ▸ hk
    rw [getElem_eq_append_left hdet (by rw [List.length_map]; exact hkA) hlt, List.getElem_map,
      ← List.getD_eq_getElem listA 0 hkA]
    exact hL k hk
  · have hkge : nA ≤ k.1 := not_lt.mp hk
    have hkR : k.1 - nA < listR.length := by have := k.2; wr_omega
    have hlenM : (listA.map mapA).length = nA := by rw [List.length_map, hlenA]
    rw [getElem_eq_append_right hdet (by wr_omega) (by rw [hlenM, List.length_map]; exact hkR) hlt,
      List.getElem_map]
    simp only [hlenM]
    rw [← List.getD_eq_getElem listR 0 hkR]
    exact hR k hkge

/-- Generic alignment for `surfCells[k]`. -/
private lemma surfCells_get_eq {csA csR surfCells detCells : List Cell}
    {faceAsA faceAsR : List ℕ} {mapA mapR : ℕ → ℕ} {target : Fin surfCells.length → ℕ}
    (hsurf : surfCells = csA ++ csR)
    (hdet : detCells =
      ((List.range csA.length).map fun j =>
        let c := csA.getD j emptyCell; { c with face := mapA (faceAsA.getD j 0) }) ++
      ((List.range csR.length).map fun j =>
        let c := csR.getD j emptyCell; { c with face := mapR (faceAsR.getD j 0) }))
    (hlen : detCells.length = surfCells.length)
    (hL : ∀ k : Fin surfCells.length, k.1 < csA.length → mapA (faceAsA.getD k.1 0) = target k)
    (hR : ∀ k : Fin surfCells.length, csA.length ≤ k.1 →
      mapR (faceAsR.getD (k.1 - csA.length) 0) = target k) :
    ∀ k : Fin surfCells.length,
      detCells[k.1]'(hlen.symm ▸ k.2) = { surfCells[k] with face := target k } := by
  intro k
  by_cases hk : k.1 < csA.length
  · have hcell : surfCells[k] = csA[k.1]'hk := getElem_eq_append_left hsurf hk k.2
    rw [getElem_eq_append_left hdet (by simp [hk]) (hlen.symm ▸ k.2)]
    simp only [List.getElem_map, List.getElem_range]
    rw [hL k hk, List.getD_eq_getElem csA emptyCell hk, hcell]
  · have hkge : csA.length ≤ k.1 := not_lt.mp hk
    have hk' : k.1 - csA.length < csR.length := by
      have hl := congrArg List.length hsurf; rw [List.length_append] at hl; have := k.2; wr_omega
    have hcell : surfCells[k] = csR[k.1 - csA.length]'hk' := getElem_eq_append_right hsurf hkge hk' k.2
    rw [getElem_eq_append_right hdet (by simp [hkge]) (by simp [hk']) (hlen.symm ▸ k.2)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [hR k hkge, List.getD_eq_getElem csR emptyCell hk', hcell]

private lemma abstract_goal {P : Prop} (h : ∀ G : Prop, G = P → G) : P := h P rfl

set_option maxHeartbeats 800000 in
/-- Core Stage 3 proof on opaque `cr`, `rc2`, and `rb_det = planarRefBandDet cr rc2`. -/
private theorem planarRefBandDet_cert_aux (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I) {st : PlanarStripOut}
    (cr : PlanarCropDet) (rc2 : PlanarRectDet)
    (hM_out_eq : cr.M_out = cc.rc.M_out)
    (houter_out_eq : cr.outer_out = cc.rc.outer_out.1)
    (hhole_out_eq : cr.hole_out = cc.rc.hole_out.1)
    (houterCells_eq : cr.outerCells = cc.rc.outerCells)
    (hΩ_eq : cr.Ω_g = cc.rc.Ω_g)
    (sel : Fin (8 * I.n) → Fin I.r)
    (st_drawn : DrawnIsolatedStrip cc.rc.S_g (stripZ cc.rc.S_g st.M_Z) (8 * I.n) (bandStep_8n_ge2 cc.hn))
    (hZg_card : (stripZ cc.rc.S_g st.M_Z).card ≤ Wall.lemma106A I.p)
    (hZg_props : ∀ z ∈ stripZ cc.rc.S_g st.M_Z, z < cc.rc.S_g.graph.n ∧ z ∉ cc.rc.S_g.sites ∧
      z ∉ (cc.rc.C_sub ⟨I.c + 1 + (I.p + 17), by simp [Wall.lemma106L]; wr_omega⟩).verts ∧
      z ∉ (cc.rc.T_g.outerSubgraph cc.rc.arcChoice_g (cc.rc.T_g.fullTrace cc.rc.hR_g (cc.rc.hN_g.grounded ⟨I.c + 1 + (I.p + 17), by simp [Wall.lemma106L]; wr_omega⟩) (cc.rc.hN_g.avoids_center ⟨I.c + 1 + (I.p + 17), by simp [Wall.lemma106L]; wr_omega⟩))).verts)
    (hsel_mono : StrictMono sel)
    (hst_paths : ∀ k : Fin (8 * I.n), (st_drawn.rails k).IsPathIn cc.rc.S_g.graph {v | v < cc.rc.S_g.graph.n} {e | e < cc.rc.S_g.graph.m})
    (hst_orig : ∀ k : Fin (8 * I.n),
      let q := letterPath I.L I.r 0 (sel k).1
      let bX := cc.bRay (I.blk ⟨(sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
      let bY := cc.bRay (I.blk ⟨2 * I.r - 1 - (sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
      let P_sub_k := pullPath cc.rc.vInv cc.rc.eInv (q.subpath bX (q.verts.length - 1 - bY))
      (st_drawn.rails k).verts = P_sub_k.verts ∧ (st_drawn.rails k).first = P_sub_k.first ∧ (st_drawn.rails k).last = P_sub_k.last)
    (hX'_sub : st_drawn.X'.Sublist ((planarCropBankX (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay).map cc.rc.vInv))
    (hY'_sub : st_drawn.Y'.Sublist ((planarCropBankY (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay).map cc.rc.vInv))
    (hgd_miss : ∀ (j : Fin I.Gd.length) (a b : Fin I.K),
      (I.Gd[j]).first = (I.P a).first → (I.Gd[j]).last = (I.P b).first →
      ∀ u ∈ (pullPath cc.rc.vInv cc.rc.eInv ((I.Gd[j]).subpath (cc.bRay a) ((I.Gd[j]).verts.length - 1 - cc.bRay b))).verts,
        u ∉ st_drawn.V_st)
    (hrails_S : ∀ k : Fin (8 * I.n), cc.rc.emb.pushPath (st_drawn.rails k) = rc2.rails_S.getD k.1 ⟨[], []⟩)
    (hselAll : ∀ k : Fin (8 * I.n), rc2.selAll.getD k.1 0 = (sel k).1)
    (hzMask_len : rc2.zMask.length = I.S.graph.n)
    (hzMask_iff : ∀ v < I.S.graph.n, rc2.zMask.getD v 0 ≠ 0 ↔ v ∈ (stripZ cc.rc.S_g st.M_Z).image cc.rc.emb.vEmb)
    (rcert : PlanarRectCert cc (stripZ cc.rc.S_g st.M_Z) st_drawn rc2) :
    Nonempty (PlanarBandCertAt I st cc rc2 (planarRefBandDet cr rc2)) := by
  classical
  refine abstract_goal fun Goal hGoal => ?_
  have hp4 := hpre.2.2.2.2
  have hp8 := hp4.2.2.2.2
  have hp12 := hp8.2.2.2.2
  have hS := hpre.2.2.1; have hCyl := hp4.1; have hc := hp4.2.2.1; have hP := hp4.2.2.2.1
  have hblk := hp8.2.2.1; have hL := hp8.2.2.2.1
  have hlink := hp12.1; have hout := hp12.2.1; have hgap := hp12.2.2.1; have hin := hp12.2.2.2
  let rb_det := planarRefBandDet cr rc2
  let Z_g := stripZ cc.rc.S_g st.M_Z
  -- Deterministic refinements of annulus and rectangle.
  obtain ⟨ms_out, hms_out⟩ := letterRefineAnnulus_det cc.rc
  have hms_out_eq := hms_out.1; have hkeep_out := hms_out.2.1; have hcl_out := hms_out.2.2
  clear hms_out
  let ms_out_sfs : MultiCellStepSfs { toNodeMap := cc.rc.M_out, real := fun _ => false } cc.rc.outerCells :=
    ⟨ms_out, hkeep_out.1, hkeep_out.2.1, hkeep_out.2.2⟩
  obtain ⟨ms_r, hms_r⟩ := letterRefineRect_det cc.rc rcert.rect
  have hms_r_eq := hms_r.1; have hcl_r := hms_r.2
  clear hms_r
  -- Invoke `PlanarGiven.ofChoices_detSkel` without 26-deep `And.rec` motives.
  obtain ⟨G, inG1, inG2, shift, skel, rb, Γ1, Γ2, hOG⟩ :=
    PlanarGiven.ofChoices_detSkel cc.hn hS I.T I.hR hCyl I.arcChoice cc.hs I.hN I.P hP
      ⟨I.c, hc⟩ cc.hc_room I.r cc.hr I.blk hblk I.L I.Gd I.gpairs hL hlink hout I.nG I.gap hgap hin
      cc.rc cc.hM_out_node cc.hrings cc.bRay cc.hbRay Z_g sel st_drawn
      hZg_card hZg_props hsel_mono hst_paths hst_orig hX'_sub hY'_sub hgd_miss
      rcert.rect ms_out_sfs ms_r
  have hOG4 := hOG.2.2.2.2
  have hOG8 := hOG4.2.2.2.2
  have hOG12 := hOG8.2.2.2.2
  have hOG16 := hOG12.2.2.2.2
  have hOG20 := hOG16.2.2.2.2
  have hrot := hOG4.2.2.2.1
  have hskel_B := hOG16.2.1; have hskel_0 := hOG16.2.2.1; have hskel_2 := hOG16.2.2.2.1
  have hskel_16 := hOG20.1; have hskel_20 := hOG20.2.1
  obtain ⟨refExp⟩ := hOG20.2.2.1
  -- Exact alignment of `M_A`, `M_R`, `faceAs/Bs`, `chordA/R` via `planarRefBandDet_fields`.
  have hF := planarRefBandDet_fields cr rc2
  have hMA_f := hF.1; have hFA_f := hF.2.1; have hFB_f := hF.2.2.1; have hCA_f := hF.2.2.2.1
  have hF4 := hF.2.2.2.2
  have hMR_f := hF4.1; have hFR_f := hF4.2.1; have hFBR_f := hF4.2.2.1; have hCR_f := hF4.2.2.2.1
  have hF8 := hF4.2.2.2.2
  have hsh_f := hF8.1; have hG1_f := hF8.2.1; have hG2_f := hF8.2.2.1; have hB_f := hF8.2.2.2.1
  have hF12 := hF8.2.2.2.2
  have hMref_f := hF12.1; have hout_f := hF12.2.1; have hop1_f := hF12.2.2.1; have hop2_f := hF12.2.2.2.1
  have hF16 := hF12.2.2.2.2
  have hsc_f := hF16.1; have hsfa_f := hF16.2.1; have hsfb_f := hF16.2.2.1; have hsch_f := hF16.2.2.2
  clear hF16 hF12 hF8 hF4 hF
  have hM_A_eq : rb_det.M_A = ms_out.M'.toNodeMap := by
    rw [hMA_f, refineOrdCellsDet_self, hM_out_eq, houterCells_eq, hms_out_eq]
  have hM_R_eq : rb_det.M_R = ms_r.M'.toNodeMap := by
    rw [hMR_f, refineOrdCellsDet_self, rcert.hM_rect, rcert.hrectCells, hms_r_eq]
  have hmeta_A := lcRefineMeta_of_closed cc.rc.hM_out_valid cc.rc.outerCells
    (fun c hc' => let ⟨hnd, _, _, hf, happ, _, _⟩ := cc.rc.houterCells_props c hc'
      ⟨hnd, cc.rc.houterCells_ord c hc', hf, happ⟩)
    cc.rc.houterCells_disj ms_out hms_out_eq hcl_out
  have hRML := rectMapLift_props cc.rc rcert.rect
  have hMr_val := hRML.1
  have hRML9 := hRML.2.2.2.2.2.2.2.2.2
  have hcsr_props := hRML9.1; have hcsr_disj := hRML9.2.1
  clear hRML9 hRML
  have hmeta_R := lcRefineMeta_of_closed hMr_val (liftRectCells cc.rc rcert.rect)
    (fun c hc' => let ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc'; ⟨hnd, hle, hf, happ⟩)
    hcsr_disj ms_r hms_r_eq hcl_r
  have hfaceAs_A : ∀ k : Fin cc.rc.outerCells.length, rb_det.faceAs_A.getD k.1 0 = (ms_out.refs k).faceA.1 := fun k => by
    rw [hFA_f, hM_out_eq, houterCells_eq, hM_A_eq]; exact (hmeta_A k).1
  have hfaceBs_A : ∀ k : Fin cc.rc.outerCells.length, rb_det.faceBs_A.getD k.1 0 = (ms_out.refs k).faceB.1 := fun k => by
    rw [hFB_f, hM_out_eq, houterCells_eq, hM_A_eq]; exact (hmeta_A k).2.1
  have hchord_A : ∀ k : Fin cc.rc.outerCells.length, ∀ a ∈ cc.rc.outerCells[k].ports,
      ∀ b ∈ cc.rc.outerCells[k].ports, a ≠ b → rb_det.chordA k.1 a b = ((ms_out.refs k).chord a b).1 := by
    intro k a ha b hb hab
    rw [hCA_f, hM_out_eq, houterCells_eq, hM_A_eq]; exact (hmeta_A k).2.2 a ha b hb hab
  have hfaceAs_R : ∀ k : Fin (liftRectCells cc.rc rcert.rect).length,
      rb_det.faceAs_R.getD k.1 0 = (ms_r.refs k).faceA.1 := fun k => by
    rw [hFR_f, rcert.hM_rect, rcert.hrectCells, hM_R_eq]; exact (hmeta_R k).1
  have hfaceBs_R : ∀ k : Fin (liftRectCells cc.rc rcert.rect).length,
      rb_det.faceBs_R.getD k.1 0 = (ms_r.refs k).faceB.1 := fun k => by
    rw [hFBR_f, rcert.hM_rect, rcert.hrectCells, hM_R_eq]; exact (hmeta_R k).2.1
  have hchord_R : ∀ k : Fin (liftRectCells cc.rc rcert.rect).length,
      ∀ a ∈ (liftRectCells cc.rc rcert.rect)[k].ports,
      ∀ b ∈ (liftRectCells cc.rc rcert.rect)[k].ports, a ≠ b →
        rb_det.chordR k.1 a b = ((ms_r.refs k).chord a b).1 := by
    intro k a ha b hb hab
    rw [hCR_f, rcert.hM_rect, rcert.hrectCells, hM_R_eq]; exact (hmeta_R k).2.2 a ha b hb hab
  -- Alignment of `shift`, `inG1`, `inG2`, `B`, `x1_face`.
  obtain ⟨hshift_mod, hinG1_sp, hinG2_sp⟩ := rotate_nodup_split cc.rc.hΩ_nd hrot
  have hshift_det : rb_det.shift = cc.rc.Ω_g.idxOf (cc.rc.emb.vEmb rcert.rect.x1) := by
    rw [hsh_f, hΩ_eq, rcert.hx1]
  have hinG1_eq : rb_det.inG1 = inG1 := by
    rw [hG1_f, hshift_det, hΩ_eq, rcert.hyR, rcert.hinX]
    exact hinG1_sp
  have hinG2_eq : rb_det.inG2 = inG2 := by
    rw [hG2_f, hshift_det, hΩ_eq, rcert.hyR, rcert.hinY]
    exact hinG2_sp
  have hB_eq : rb_det.B = skel.B := by
    rw [hB_f, rcert.hx1, rcert.hxR, rcert.hyR, rcert.hy1, rcert.hinX, hinG1_eq, rcert.hinY, hinG2_eq,
      rcert.hinR, rcert.hinL, hskel_B]
  -- Double paste isomorphism `φ_ref : NodeMapIso rb.M_ref rb_det.M_ref` via `doublePasteDetIso`.
  let M_A := ms_out.M'.toNodeMap
  let holeA : Fin M_A.F := ⟨cc.rc.hole_out.1, Nat.lt_of_lt_of_le cc.rc.hole_out.2 ms_out.hF⟩
  let x1_math : Fin M_A.F := M_A.faceStep^[shift] holeA
  have hfl_holeA : M_A.faceLength holeA = cc.rc.Ω_g.length := by
    have hfl_eq : M_A.faceLength x1_math = skel.B.faceLength skel.b₁ := refExp.hL1
    have hfl_x1 : M_A.faceLength x1_math = M_A.faceLength holeA :=
      refExp.h1.faceLength_eq_of_sameFace (M_A.toMap.sameFace_faceStep_iterate holeA shift)
    have hfl_b1 : skel.B.faceLength skel.b₁ = cc.rc.Ω_g.length := by
      have hbl := congrArg List.length skel.hlb1
      have hrl := congrArg List.length hrot
      simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn,
        List.length_rotate, List.length_append, List.length_singleton] at hbl hrl
      wr_omega
    exact hfl_x1.symm.trans (hfl_eq.trans hfl_b1)
  have hx1_iter : M_A.faceStep^[rb_det.shift] holeA = x1_math := by
    dsimp only [x1_math]
    rw [hshift_det, ← hshift_mod, ← hfl_holeA, M_A.toMap.faceStep_iterate_mod_faceLength]
  let P1_det := NodeMap.pasteN M_A skel.B x1_math skel.b₁ refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
  let M_R := ms_r.M'.toNodeMap
  let fR : Fin M_R.F := ⟨rcert.rect.f_rect.1, Nat.lt_of_lt_of_le rcert.rect.f_rect.2 ms_r.hF⟩
  have hpaste1 : lcPasteNDet rb_det.M_A rb_det.B
      (if h : cr.hole_out < rb_det.M_A.F then (rb_det.M_A.faceStep^[rb_det.shift] ⟨cr.hole_out, h⟩).1 else 0) 0 =
      (P1_det, NodeMap.pasteInLN M_A x1_math, NodeMap.pasteInRN M_A skel.B x1_math skel.b₁) := by
    have hhole_lt : cr.hole_out < M_A.F := hhole_out_eq ▸ holeA.2
    have hx1_val : (if h : cr.hole_out < rb_det.M_A.F then
        (rb_det.M_A.faceStep^[rb_det.shift] ⟨cr.hole_out, h⟩).1 else 0) = x1_math.1 := by
      rw [hM_A_eq, dite_eq_left hhole_lt]
      have hfin : (⟨cr.hole_out, hhole_lt⟩ : Fin M_A.F) = holeA := Fin.ext hhole_out_eq
      rw [hfin, hx1_iter]
    rw [hx1_val, hM_A_eq, hB_eq, ← hskel_0]
    exact lcPasteNDet_eq refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
  have hMref_p2 : rb_det.M_ref =
      (lcPasteNDet P1_det M_R (NodeMap.pasteInRN M_A skel.B x1_math skel.b₁ 2) rc2.f_rect).1 := by
    rw [hMref_f, hpaste1, hM_R_eq]
  obtain ⟨φ_ref, hφ_inLL, hφ_inLR, hφ_inR⟩ :=
    doublePasteDetIso refExp.h1 refExp.hB refExp.hL1 refExp.hSb1 skel.hb12 refExp.hP1 refExp.h2
      refExp.hL2 refExp.hS2 refExp.hMref hskel_2 rcert.hf_rect.symm hMref_p2
  -- Align `rb_det` outputs with `mapA_fn`, `mapB_fn`, `mapR_fn`.
  let p2 := lcPasteNDet P1_det M_R (NodeMap.pasteInRN M_A skel.B x1_math skel.b₁ 2) rc2.f_rect
  let mapA_fn (z : ℕ) : ℕ := p2.2.1 (NodeMap.pasteInLN M_A x1_math z)
  let mapB_fn (z : ℕ) : ℕ := p2.2.1 (NodeMap.pasteInRN M_A skel.B x1_math skel.b₁ z)
  let mapR_fn (z : ℕ) : ℕ := p2.2.2 z
  have houter_det : rb_det.outer_ref = mapA_fn cc.rc.outer_out.1 := by
    rw [hout_f, hpaste1, hM_R_eq, houter_out_eq]
  have hfopen1_det : rb_det.f_open1 = mapB_fn 16 := by
    rw [hop1_f, hpaste1, hM_R_eq]
  have hfopen2_det : rb_det.f_open2 = mapB_fn 20 := by
    rw [hop2_f, hpaste1, hM_R_eq]
  have hsurfCells_det : rb_det.surfCells =
      ((List.range cc.rc.outerCells.length).map fun k =>
        let c := cc.rc.outerCells.getD k emptyCell
        { c with face := mapA_fn (rb_det.faceAs_A.getD k 0) }) ++
      ((List.range (liftRectCells cc.rc rcert.rect).length).map fun k =>
        let c := (liftRectCells cc.rc rcert.rect).getD k emptyCell
        { c with face := mapR_fn (rb_det.faceAs_R.getD k 0) }) := by
    rw [hsc_f, hpaste1, hM_R_eq, houterCells_eq, rcert.hrectCells]
  have hsurfFaceAs_det : rb_det.surfFaceAs =
      rb_det.faceAs_A.map mapA_fn ++ rb_det.faceAs_R.map mapR_fn := by
    rw [hsfa_f, hpaste1, hM_R_eq]
  have hsurfFaceBs_det : rb_det.surfFaceBs =
      rb_det.faceBs_A.map mapA_fn ++ rb_det.faceBs_R.map mapR_fn := by
    rw [hsfb_f, hpaste1, hM_R_eq]
  have hsurfChord_det : ∀ k a b, rb_det.surfChord k a b =
      if k < cr.outerCells.length then mapA_fn (rb_det.chordA k a b)
      else mapR_fn (rb_det.chordR (k - cr.outerCells.length) a b) := fun k a b => by
    rw [hsch_f, hpaste1, hM_R_eq]
  have hsurf_len : rb.surfCells.length =
      cc.rc.outerCells.length + (liftRectCells cc.rc rcert.rect).length := by
    rw [refExp.hsurfCells, List.length_append]
  have hsurfCells_len : rb_det.surfCells.length = rb.surfCells.length := by
    rw [hsurfCells_det, refExp.hsurfCells]; simp
  have hfaceAs_A_len : rb_det.faceAs_A.length = cc.rc.outerCells.length := by
    rw [hFA_f]; simp only [lcRefineFaceAs, List.length_map, List.length_range]
    exact congrArg List.length houterCells_eq
  have hfaceBs_A_len : rb_det.faceBs_A.length = cc.rc.outerCells.length := by
    rw [hFB_f]; simp only [lcRefineFaceBs, List.length_map, List.length_range]
    exact congrArg List.length houterCells_eq
  have hfaceAs_R_len : rb_det.faceAs_R.length = (liftRectCells cc.rc rcert.rect).length := by
    rw [hFR_f]; simp only [lcRefineFaceAs, List.length_map, List.length_range]
    exact congrArg List.length rcert.hrectCells
  have hfaceBs_R_len : rb_det.faceBs_R.length = (liftRectCells cc.rc rcert.rect).length := by
    rw [hFBR_f]; simp only [lcRefineFaceBs, List.length_map, List.length_range]
    exact congrArg List.length rcert.hrectCells
  -- Prove per-cell `faceA`, `faceB`, `chord`, and `surfCells` equalities via factored helpers.
  have hfaceA_L : ∀ k : Fin rb.surfCells.length, k.1 < cc.rc.outerCells.length →
      mapA_fn (rb_det.faceAs_A.getD k.1 0) = (φ_ref.e (rb.surfRefs k).faceA).1 := fun k hk => by
    obtain ⟨⟨hA1, hA2, hAeq⟩, -, -⟩ := refExp.hrefsL k hk
    rw [hφ_inLL _ _ hA1 hA2 hAeq, hfaceAs_A ⟨k.1, hk⟩]
  have hfaceA_R : ∀ k : Fin rb.surfCells.length, cc.rc.outerCells.length ≤ k.1 →
      mapR_fn (rb_det.faceAs_R.getD (k.1 - cc.rc.outerCells.length) 0) =
        (φ_ref.e (rb.surfRefs k).faceA).1 := fun k hkge => by
    obtain ⟨⟨hA, hAeq⟩, -, -⟩ := refExp.hrefsR k hkge
    have hk' := Nat.sub_lt_left_of_lt_add hkge (Nat.lt_of_lt_of_eq k.2 hsurf_len)
    rw [hφ_inR _ _ hA hAeq, hfaceAs_R ⟨k.1 - cc.rc.outerCells.length, hk'⟩]
  have hsurfFaceAs_eq : ∀ k : Fin rb.surfCells.length,
      rb_det.surfFaceAs.getD k.1 0 = (φ_ref.e (rb.surfRefs k).faceA).1 :=
    surfFaceList_eq hsurf_len hsurfFaceAs_det hfaceAs_A_len hfaceAs_R_len hfaceA_L hfaceA_R
  have hsurfFaceBs_eq : ∀ k : Fin rb.surfCells.length,
      rb_det.surfFaceBs.getD k.1 0 = (φ_ref.e (rb.surfRefs k).faceB).1 :=
    surfFaceList_eq hsurf_len hsurfFaceBs_det hfaceBs_A_len hfaceBs_R_len
      (fun k hk => by
        obtain ⟨-, ⟨hB1, hB2, hBeq⟩, -⟩ := refExp.hrefsL k hk
        rw [hφ_inLL _ _ hB1 hB2 hBeq, hfaceBs_A ⟨k.1, hk⟩])
      (fun k hkge => by
        obtain ⟨-, ⟨hB, hBeq⟩, -⟩ := refExp.hrefsR k hkge
        have hk' := Nat.sub_lt_left_of_lt_add hkge (Nat.lt_of_lt_of_eq k.2 hsurf_len)
        rw [hφ_inR _ _ hB hBeq, hfaceBs_R ⟨k.1 - cc.rc.outerCells.length, hk'⟩])
  have hsurfChord_eq : ∀ k : Fin rb.surfCells.length, ∀ a ∈ rb.surfCells[k].ports,
      ∀ b ∈ rb.surfCells[k].ports, a ≠ b →
        rb_det.surfChord k.1 a b = (φ_ref.e ((rb.surfRefs k).chord a b)).1 := by
    intro k a ha b hb hab
    rw [hsurfChord_det, houterCells_eq]
    by_cases hk : k.1 < cc.rc.outerCells.length
    · rw [ite_eq_left hk]
      have hcell_eq : rb.surfCells[k] = cc.rc.outerCells[k.1]'hk :=
        getElem_eq_append_left refExp.hsurfCells hk k.2
      rw [hcell_eq] at ha hb
      obtain ⟨-, -, hC⟩ := refExp.hrefsL k hk
      obtain ⟨hC1, hC2, hCeq⟩ := hC a ha b hb hab
      rw [hφ_inLL _ _ hC1 hC2 hCeq, hchord_A ⟨k.1, hk⟩ a ha b hb hab]
    · rw [ite_eq_right hk]
      have hkge : cc.rc.outerCells.length ≤ k.1 := not_lt.mp hk
      have hk' := Nat.sub_lt_left_of_lt_add hkge (Nat.lt_of_lt_of_eq k.2 hsurf_len)
      have hcell_eq : rb.surfCells[k] = (liftRectCells cc.rc rcert.rect)[k.1 - cc.rc.outerCells.length]'hk' :=
        getElem_eq_append_right refExp.hsurfCells hkge hk' k.2
      rw [hcell_eq] at ha hb
      obtain ⟨-, -, hC⟩ := refExp.hrefsR k hkge
      obtain ⟨hC1, hCeq⟩ := hC a ha b hb hab
      rw [hφ_inR _ _ hC1 hCeq, hchord_R ⟨k.1 - cc.rc.outerCells.length, hk'⟩ a ha b hb hab]
  have hsurfCells_get : ∀ k : Fin rb.surfCells.length,
      rb_det.surfCells[k.1]'(hsurfCells_len.symm ▸ k.2) =
        { rb.surfCells[k] with face := (φ_ref.e (rb.surfRefs k).faceA).1 } :=
    surfCells_get_eq refExp.hsurfCells hsurfCells_det hsurfCells_len hfaceA_L hfaceA_R
  obtain ⟨peel0⟩ := hOG20.2.2.2.1
  obtain ⟨peel1⟩ := hOG20.2.2.2.2.1
  obtain ⟨peelHost⟩ := hOG20.2.2.2.2.2
  rw [hGoal]
  exact ⟨{
    sel := sel, st_drawn := st_drawn, rcert := rcert, G := G, inG1 := inG1, inG2 := inG2
    shift := shift, rb := rb, Γ1 := Γ1, Γ2 := Γ2, φ_ref := φ_ref
    hG_Z := hOG.1, hG_g := hOG.2.1, hG_Vout := hOG.2.2.1, hG_Eout := hOG.2.2.2.1
    hG_sel := hOG4.1, hG_enter := hOG4.2.1, hG_rev := hOG4.2.2.1
    hports0 := hOG8.1, hports1 := hOG8.2.1, hrails1 := hOG8.2.2.1, hrails2 := hOG8.2.2.2.1
    hD1_parts := hOG12.1, hD2_parts := hOG12.2.1, hD_det := hOG12.2.2.1, hgap_sub := hOG12.2.2.2.1
    hΓ_all := hOG16.1, peel0 := peel0, peel1 := peel1, peelHost := peelHost
    hrails_S := hrails_S, hselAll := hselAll, hzMask_len := hzMask_len, hzMask_iff := hzMask_iff
    hinG1_eq := hinG1_eq, hinG2_eq := hinG2_eq
    houter_ref := by rw [hφ_inLL _ _ _ _ refExp.houter, houter_det]
    hfopen1 := by rw [hφ_inLR _ _ _ _ refExp.hfopen1, hskel_16, hfopen1_det]
    hfopen2 := by rw [hφ_inLR _ _ _ _ refExp.hfopen2, hskel_20, hfopen2_det]
    hsurfCells_len := hsurfCells_len
    hsurfCells_get := hsurfCells_get
    hsurfFaceAs := hsurfFaceAs_eq
    hsurfFaceBs := hsurfFaceBs_eq
    hsurfChord := hsurfChord_eq }⟩

/-- **Stage 3 certification theorem:** given `I.Pre lemma107PlanarD`, a Stage 1 certificate `cc`,
and a strip output `st` meeting `PlanarStripPost`, builds a complete `PlanarBandCert` matching
`planarRefBandDet` with no extra hypotheses. -/
theorem planarRefBandDet_cert (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I) {rem : ℕ} {st : PlanarStripOut}
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st) :
    Nonempty (PlanarBandCert I st cc) := by
  obtain ⟨sel, st_drawn, hZg_card, hZg_props, hsel_mono, hst_paths, hst_orig, hX'_sub, hY'_sub,
    hgd_miss, hrails_g, hrails_S, hselAll, hzMask_len, hzMask_iff, hXeq, hYeq, hVeq, hEeq, _,
    hproper, hdisj⟩ :=
    planarStrip_of_post cc hst
  obtain ⟨rcert⟩ := planarRectDet_cert cc hst st_drawn hst_paths hproper hdisj
    hXeq hYeq hVeq hEeq hrails_g hrails_S
  exact planarRefBandDet_cert_aux I hpre cc (planarCropDet I) (planarRectDet I (planarCropDet I) st)
    cc.hM_out_eq cc.houter_out_eq cc.hhole_out_eq cc.houterCells_eq cc.hΩ_eq
    sel st_drawn hZg_card hZg_props hsel_mono hst_paths hst_orig hX'_sub hY'_sub hgd_miss
    hrails_S hselAll hzMask_len hzMask_iff rcert

end

end MinorDecomp
