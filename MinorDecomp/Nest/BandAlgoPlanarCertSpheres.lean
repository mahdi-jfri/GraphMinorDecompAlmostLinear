/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertSpheresHelpers
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 5 Single-Opening Sphere Certification (`BandAlgoPlanarCertSpheres`)

Certifies `lpPeelSphereDet` (generic for both openings `o = 0, 1`): produces a `BandSphere`
matching its map, faces, terminals, cells, refinements (including diagonal chords), level cycles,
traced cycles, closed-inside masks, vortex masks, and `topList`, while preserving every
invariant required by `PlanarGiven.replaceSphHost`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.LetterHostCert

set_option maxHeartbeats 400000 in
/-- Generic Stage 5 certificate for one opening sphere `lpPeelSphereDet`. -/
public theorem lpPeelSphereDet_cert {G : Graph} {n : ℕ}
    {M_math : NodeMap} (rb_det : PlanarRefBandDet)
    (φ : NodeMapIso M_math rb_det.M_ref)
    {fOpenRef fOutRef : Fin M_math.F} {surfCells : List Cell}
    {surfRefs : ∀ k : Fin surfCells.length, CellRefinement M_math surfCells[k]}
    {Γ_math : Fin (3 * n + 2) → List (Fin M_math.F)} {Γ_other_math : List (Fin M_math.F)}
    (B : BandSphere G n)
    (peel : PlanarSpherePeelExplicit G n M_math fOpenRef fOutRef surfCells surfRefs Γ_math Γ_other_math B)
    (fOpenArg : ℕ) (portsArg : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ)) (Γ_other : List ℕ)
    (houter : (φ.e fOutRef).1 = rb_det.outer_ref)
    (hfopen_arg : (φ.e fOpenRef).1 = fOpenArg)
    (hports_arg : portsArg = B.ports)
    (hsurfCells_len : rb_det.surfCells.length = surfCells.length)
    (hsurfCells_get : ∀ k : Fin surfCells.length,
      rb_det.surfCells[k.1]'(hsurfCells_len.symm ▸ k.2) =
        { surfCells[k] with face := (φ.e (surfRefs k).faceA).1 })
    (hsurfFaceAs : ∀ k : Fin surfCells.length,
      rb_det.surfFaceAs.getD k.1 0 = (φ.e (surfRefs k).faceA).1)
    (hsurfFaceBs : ∀ k : Fin surfCells.length,
      rb_det.surfFaceBs.getD k.1 0 = (φ.e (surfRefs k).faceB).1)
    (hsurfChord : ∀ k : Fin surfCells.length, ∀ a ∈ surfCells[k].ports, ∀ b ∈ surfCells[k].ports,
      a ≠ b → rb_det.surfChord k.1 a b = (φ.e ((surfRefs k).chord a b)).1)
    (hDs_get : ∀ i : Fin (3 * n + 2), Ds.getD i.1 ⟨[], []⟩ = B.D i)
    (hΓs_len : Γs.length = 3 * n + 2)
    (hΓs_spec : ∀ i : Fin (3 * n + 2),
      let Γ := lcFlagsFin rb_det.M_ref (Γs.getD i.1 [])
      Γ.map Fin.val = Γs.getD i.1 [] ∧
      rb_det.M_ref.IsCycle Γ ∧
      4 ≤ Γ.length ∧
      (∀ z : Fin M_math.F, rb_det.M_ref.OnCycle Γ (φ.e z) ↔ M_math.OnCycle (Γ_math i) z) ∧
      (∀ a b : Fin M_math.F,
        rb_det.M_ref.SameFaceSide Γ (φ.e a) (φ.e b) ↔ M_math.SameFaceSide (Γ_math i) a b) ∧
      (∀ p : ℕ → Bool, (∀ v ∈ (B.D i).verts, p v = true ↔ rb_det.M_ref.IsNode v) →
        (Γ.map fun z => rb_det.M_ref.labN z.1 - 1) = (B.D i).verts.filter p))
    (hΓother_spec :
      let Γo := lcFlagsFin rb_det.M_ref Γ_other
      Γo.map Fin.val = Γ_other ∧
      rb_det.M_ref.IsCycle Γo ∧
      (∀ z : Fin M_math.F, rb_det.M_ref.OnCycle Γo (φ.e z) ↔ M_math.OnCycle Γ_other_math z) ∧
      (∀ a b : Fin M_math.F,
        rb_det.M_ref.SameFaceSide Γo (φ.e a) (φ.e b) ↔ M_math.SameFaceSide Γ_other_math a b)) :
    let sp := lpPeelSphereDet G n rb_det fOpenArg portsArg Ds Γs Γ_other
    ∃ B' : BandSphere G n,
      B'.M = sp.M ∧
      B'.fOpen.1 = sp.fOpen ∧
      B'.fOut.1 = sp.fOut ∧
      B'.ports = sp.ports ∧
      B'.cells = sp.cells ∧
      (∀ k : Fin B'.cells.length,
        (B'.refs k).faceA.1 = sp.faceAs.getD k.1 0 ∧
        (B'.refs k).faceB.1 = sp.faceBs.getD k.1 0 ∧
        ∀ a ∈ B'.cells[k].ports, ∀ b ∈ B'.cells[k].ports,
          ((B'.refs k).chord a b).1 = sp.chord k.1 a b) ∧
      (∀ i : Fin (3 * n + 2), B'.D i = sp.D.getD i.1 ⟨[], []⟩ ∧ (B'.Γ i).map Fin.val = sp.Γ.getD i.1 []) ∧
      sp.insideV = (List.ofFn fun i : Fin (3 * n + 2) => setMask G.n (B'.insideV i)) ∧
      sp.insideE = (List.ofFn fun i : Fin (3 * n + 2) => setMask G.m (B'.insideE i)) ∧
      sp.coreV = setMask G.n B'.coreV ∧
      sp.coreE = setMask G.m B'.coreE ∧
      B'.topList = sp.topList ∧
      (∀ p : ℕ → Bool, (∀ v ∈ (B.D (BandSphere.top n)).verts, p v = true ↔ B'.M.IsNode v) →
        B'.topList = (B.D (BandSphere.top n)).verts.filter p) ∧
      B'.ports = B.ports ∧
      B'.D = B.D ∧
      (∀ v, B'.M.IsNode v ↔ B.M.IsNode v) ∧
      (∀ v, (∃ c ∈ B'.cells, v ∈ c.verts) ↔ ∃ c ∈ B.cells, v ∈ c.verts) ∧
      (∀ e, (∃ c ∈ B'.cells, e ∈ c.edges) ↔ ∃ c ∈ B.cells, e ∈ c.edges) ∧
      (∀ i, B'.insideV i = B.insideV i) ∧
      (∀ i, B'.insideE i = B.insideE i) ∧
      B'.coreV = B.coreV ∧
      B'.coreE = B.coreE ∧
      (∀ v, v ∈ B'.topList ↔ v ∈ B.topList) ∧
      (∀ v,
        (∃ z, B.M.lab z = some v ∧ B.M.SameFaceSide (B.Γ (BandSphere.top n)) z B.fOut) →
        ∃ z, B'.M.lab z = some v ∧ B'.M.SameFaceSide (B'.Γ (BandSphere.top n)) z B'.fOut) := by
  classical
  intro sp
  have hout : rb_det.outer_ref < rb_det.M_ref.F := houter ▸ (φ.e fOutRef).2
  have hM_det : rb_det.M_ref.IsValid := φ.isValid_of peel.hM
  have hχ_det : rb_det.M_ref.eulerChar = 2 := φ.eulerChar_eq.trans peel.hχ
  let Γo := lcFlagsFin rb_det.M_ref Γ_other
  obtain ⟨_, hΓo_cyc, hΓo_onC, hΓo_sfs⟩ := hΓother_spec
  let fOutDet : Fin rb_det.M_ref.F := ⟨rb_det.outer_ref, hout⟩
  have hfOut_eq : φ.e fOutRef = fOutDet := Fin.ext houter
  -- 1. Build `ψ : NodeMapIso B.M sp.M` via `splitSide_iso_of_onCycle` + `lcPeelDet_spec`.
  obtain ⟨ψ₁, hψ₁_in, _⟩ :=
    splitSide_iso_of_onCycle φ peel.hM peel.hχ peel.hΓother hΓo_cyc hΓo_onC fOutRef
  obtain ⟨hside_det, ψ₂, hψ₂_in, _⟩ := lcPeelDet_spec hM_det hχ_det hΓo_cyc fOutDet
  let pl := lcPeelDet rb_det.M_ref Γo fOutDet
  have hsplit_eq : rb_det.M_ref.splitSide hM_det hχ_det Γo hΓo_cyc (φ.e fOutRef) =
      rb_det.M_ref.splitSide hM_det hχ_det Γo hΓo_cyc fOutDet :=
    splitSide_eq_of_side_val hM_det hχ_det hΓo_cyc houter
  let ψ : NodeMapIso B.M pl.1 :=
    (NodeMapIso.ofEq peel.hM_eq).trans (ψ₁.trans ((NodeMapIso.ofEq hsplit_eq).trans ψ₂))
  have hside_iff : ∀ z : Fin M_math.F,
      pl.2.1.getD (φ.e z).1 0 = 1 ↔ onChosenSide M_math.toMap Γ_other_math fOutRef z := fun z => by
    rw [hside_det (φ.e z), ← hfOut_eq, hΓo_sfs fOutRef z]
    exact ⟨Relation.EqvGen.symm _ _, Relation.EqvGen.symm _ _⟩
  have hψ_splitIn : ∀ (x : Fin B.M.F) (z : Fin M_math.F)
      (hz : onChosenSide M_math.toMap Γ_other_math fOutRef z),
      x.1 = (M_math.toMap.splitIn peel.hM.1 peel.hχ Γ_other_math peel.hΓother fOutRef z (Or.inl hz)).1 →
      (ψ.e x).1 = pl.2.2.1.getD (φ.e z).1 0 := by
    intro x z hz hx
    obtain ⟨hz', h1⟩ := hψ₁_in z (Or.inl hz)
    have hxeq : (NodeMapIso.ofEq peel.hM_eq).e x =
        M_math.toMap.splitIn peel.hM.1 peel.hχ Γ_other_math peel.hΓother fOutRef z (Or.inl hz) :=
      Fin.ext ((ofEq_e_val' peel.hM_eq x).trans hx)
    have hstep1 : ψ₁.e ((NodeMapIso.ofEq peel.hM_eq).e x) =
        rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc (φ.e fOutRef) (φ.e z) hz' := by
      rw [hxeq]; exact h1
    have hstep2 : (NodeMapIso.ofEq hsplit_eq).e
        (rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc (φ.e fOutRef) (φ.e z) hz') =
        rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc fOutDet (φ.e z) (hfOut_eq ▸ hz') := by
      have hgen : ∀ {f₁ f₂ : Fin rb_det.M_ref.F} (hf : f₁ = f₂)
          (hz1 : onChosenSide rb_det.M_ref.toMap Γo f₁ (φ.e z) ∨ rb_det.M_ref.toMap.OnCycle Γo (φ.e z)),
          (NodeMapIso.ofEq (splitSide_eq_of_side_val hM_det hχ_det hΓo_cyc (congrArg Fin.val hf))).e
            (rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc f₁ (φ.e z) hz1) =
          rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc f₂ (φ.e z) (hf ▸ hz1) := by
        rintro f _ rfl _; rfl
      exact hgen hfOut_eq hz'
    change (ψ₂.e ((NodeMapIso.ofEq hsplit_eq).e (ψ₁.e ((NodeMapIso.ofEq peel.hM_eq).e x)))).1 = _
    rw [hstep1, hstep2]
    exact hψ₂_in (φ.e z) (hfOut_eq ▸ hz')
  -- 2. Unfold `sp` on `hout` and check `fOpen < pl.1.F`.
  have hfOpen_val : (ψ.e B.fOpen).1 = pl.2.2.1.getD fOpenArg 0 := by
    rw [← hfopen_arg]
    exact hψ_splitIn B.fOpen fOpenRef peel.hfOpen_on peel.hfOpen_eq
  have hfOut_val : (ψ.e B.fOut).1 = pl.2.2.1.getD rb_det.outer_ref 0 := by
    rw [← houter]
    exact hψ_splitIn B.fOut fOutRef (Relation.EqvGen.refl _) peel.hfOut_eq
  have hfo : pl.2.2.1.getD fOpenArg 0 < pl.1.F := hfOpen_val ▸ (ψ.e B.fOpen).2
  have hsp_eq : sp =
      let M_sp := pl.1; let side := pl.2.1; let otn := pl.2.2.1
      let fOpen := otn.getD fOpenArg 0
      let fOut := otn.getD rb_det.outer_ref 0
      let keptRecs :=
        ((List.range rb_det.surfCells.length).filter fun k =>
          decide (side.getD (rb_det.surfFaceAs.getD k 0) 0 = 1 ∧
                  side.getD (rb_det.surfFaceBs.getD k 0) 0 = 1)).map fun k =>
          let c := rb_det.surfCells.getD k emptyCell
          let fA' := otn.getD (rb_det.surfFaceAs.getD k 0) 0
          let fB' := otn.getD (rb_det.surfFaceBs.getD k 0) 0
          (Cell.mk c.ports c.verts c.edges fA', fA', fB',
            fun a b => otn.getD (rb_det.surfChord k a b) 0)
      let cells := keptRecs.map fun r => r.1
      let faceAs := keptRecs.map fun r => r.2.1
      let faceBs := keptRecs.map fun r => r.2.2.1
      let chord (k a b : ℕ) : ℕ :=
        (keptRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b
      let Γ_sp := Γs.map fun γ => γ.map fun z => otn.getD z 0
      let topIdx := 3 * n + 1
      let topList := (Γ_sp.getD topIdx []).map fun z => M_sp.labN z - 1
      let fOpenFin : Fin M_sp.F := ⟨fOpen, hfo⟩
      let insideV := (List.range (3 * n + 2)).map fun i =>
        let γ := lcFlagsFin M_sp (Γ_sp.getD i [])
        let sMask := lcSideMaskDet M_sp.toMap γ fOpenFin
        bandInsideVertMaskDet G.n M_sp sMask cells faceAs (Ds.getD i ⟨[], []⟩)
      let insideE := (List.range (3 * n + 2)).map fun i =>
        let γ := lcFlagsFin M_sp (Γ_sp.getD i [])
        let sMask := lcSideMaskDet M_sp.toMap γ fOpenFin
        bandInsideEdgeMaskDet G.m sMask cells faceAs (Ds.getD i ⟨[], []⟩)
      let γTop := lcFlagsFin M_sp (Γ_sp.getD topIdx [])
      let sTop := lcSideMaskDet M_sp.toMap γTop fOpenFin
      let onCTop := lcOnCycleMaskDet M_sp.toMap γTop
      let coreV := bandCoreVertMaskDet G.n M_sp sTop onCTop cells faceAs
      let coreE := bandCoreEdgeMaskDet G.m sTop cells faceAs
      { M := M_sp, fOpen := fOpen, fOut := fOut, ports := portsArg, cells := cells
        faceAs := faceAs, faceBs := faceBs, chord := chord, D := Ds, Γ := Γ_sp
        insideV := insideV, insideE := insideE, coreV := coreV, coreE := coreE
        topList := topList } := by
    dsimp only [sp, lpPeelSphereDet]
    rw [dite_eq_left hout, dite_eq_left hfo]
  -- 3. Transport `B` via `ψ` -> `B₁`, adjust cell faces -> `B₂`, replace traces -> `B₃`, adjust diag chords -> `B'`.
  let B₁ := B.transportIso ψ
  have hkeepK_eq :
      ((List.finRange surfCells.length).filter fun k =>
        decide (onChosenSide M_math.toMap Γ_other_math fOutRef (surfRefs k).faceA ∧
                onChosenSide M_math.toMap Γ_other_math fOutRef (surfRefs k).faceB)).map Fin.val =
      (List.range rb_det.surfCells.length).filter fun k =>
        decide (pl.2.1.getD (rb_det.surfFaceAs.getD k 0) 0 = 1 ∧
                pl.2.1.getD (rb_det.surfFaceBs.getD k 0) 0 = 1) := by
    rw [hsurfCells_len]
    simpa only [List.map_id] using
      (finRange_filter_map
        (fun k : Fin surfCells.length =>
          decide (onChosenSide M_math.toMap Γ_other_math fOutRef (surfRefs k).faceA ∧
                  onChosenSide M_math.toMap Γ_other_math fOutRef (surfRefs k).faceB))
        (fun k => decide (pl.2.1.getD (rb_det.surfFaceAs.getD k 0) 0 = 1 ∧
                  pl.2.1.getD (rb_det.surfFaceBs.getD k 0) 0 = 1))
        Fin.val id
        (fun k => by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
            hsurfFaceAs k, hsurfFaceBs k, hside_iff, hside_iff])
        (fun _ _ => rfl))
  have hcells_len : sp.cells.length = B₁.cells.length := by
    rw [hsp_eq]; dsimp only
    rw [List.length_map, List.length_map, ← hkeepK_eq, List.length_map]
    exact peel.hcells_len.symm
  have hcell_align : ∀ j : Fin B₁.cells.length,
      sp.cells[j.1]'(hcells_len.symm ▸ j.2) = { B₁.cells[j] with face := (B₁.refs j).faceA.1 } ∧
      sp.faceAs.getD j.1 0 = (B₁.refs j).faceA.1 ∧
      sp.faceBs.getD j.1 0 = (B₁.refs j).faceB.1 ∧
      ∀ a ∈ B₁.cells[j].ports, ∀ b ∈ B₁.cells[j].ports, a ≠ b →
        sp.chord j.1 a b = ((B₁.refs j).chord a b).1 := by
    intro j
    have hj_sp : j.1 < sp.cells.length := hcells_len.symm ▸ j.2
    let keepK := (List.finRange surfCells.length).filter fun k =>
      decide (onChosenSide M_math.toMap Γ_other_math fOutRef (surfRefs k).faceA ∧
              onChosenSide M_math.toMap Γ_other_math fOutRef (surfRefs k).faceB)
    have hjk : j.1 < keepK.length := peel.hcells_len ▸ j.2
    let k := keepK[j.1]'hjk
    obtain ⟨hA, hB, hc_eq, hfA_eq, hfB_eq, hch_eq⟩ := peel.hcells_get j
    have hsp_rec_len : j.1 < ((List.range rb_det.surfCells.length).filter fun idx =>
        decide (pl.2.1.getD (rb_det.surfFaceAs.getD idx 0) 0 = 1 ∧
                pl.2.1.getD (rb_det.surfFaceBs.getD idx 0) 0 = 1)).length := by
      rw [← hkeepK_eq, List.length_map]; exact hjk
    have hfilt_get : ((List.range rb_det.surfCells.length).filter fun idx =>
        decide (pl.2.1.getD (rb_det.surfFaceAs.getD idx 0) 0 = 1 ∧
                pl.2.1.getD (rb_det.surfFaceBs.getD idx 0) 0 = 1))[j.1]'hsp_rec_len = k.1 := by
      have h1 := congrArg (fun l : List ℕ => l.getD j.1 0) hkeepK_eq
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjk), List.getElem_map,
        List.getD_eq_getElem _ _ hsp_rec_len] at h1
      exact h1.symm
    have hcell_k : rb_det.surfCells.getD k.1 emptyCell =
        { surfCells[k] with face := (φ.e (surfRefs k).faceA).1 } := by
      rw [List.getD_eq_getElem _ _ (hsurfCells_len.symm ▸ k.2), hsurfCells_get k]
    have hfaceA_j : (B₁.refs j).faceA.1 = pl.2.2.1.getD (rb_det.surfFaceAs.getD k.1 0) 0 := by
      rw [hsurfFaceAs k]
      exact hψ_splitIn (B.refs j).faceA (surfRefs k).faceA hA hfA_eq
    have hfaceB_j : (B₁.refs j).faceB.1 = pl.2.2.1.getD (rb_det.surfFaceBs.getD k.1 0) 0 := by
      rw [hsurfFaceBs k]
      exact hψ_splitIn (B.refs j).faceB (surfRefs k).faceB hB hfB_eq
    have hsp_c : sp.cells[j.1]'hj_sp =
        Cell.mk (surfCells[k]).ports (surfCells[k]).verts (surfCells[k]).edges (B₁.refs j).faceA.1 := by
      rw [← List.getD_eq_getElem sp.cells emptyCell hj_sp, hsp_eq]; dsimp only
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_map]; exact hsp_rec_len),
        List.getElem_map, List.getElem_map, hfilt_get, hcell_k, ← hfaceA_j]
    have hp_c : B₁.cells[j].ports = (surfCells[k]).ports := by have h := congrArg Cell.ports hc_eq; exact h
    have hv_c : B₁.cells[j].verts = (surfCells[k]).verts := by have h := congrArg Cell.verts hc_eq; exact h
    have he_c : B₁.cells[j].edges = (surfCells[k]).edges := by have h := congrArg Cell.edges hc_eq; exact h
    refine ⟨?_, ?_, ?_, fun a ha b hb hab => ?_⟩
    · rw [hsp_c]; dsimp only; rw [hp_c, hv_c, he_c]
    · rw [hsp_eq]; dsimp only
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_map]; exact hsp_rec_len),
        List.getElem_map, List.getElem_map, hfilt_get, ← hfaceA_j]
    · rw [hsp_eq]; dsimp only
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_map]; exact hsp_rec_len),
        List.getElem_map, List.getElem_map, hfilt_get, ← hfaceB_j]
    · rw [hp_c] at ha hb
      obtain ⟨hc_on, hch_j⟩ := hch_eq a ha b hb hab
      rw [hsp_eq]; dsimp only
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hsp_rec_len),
        List.getElem_map, hfilt_get]
      dsimp only
      rw [hsurfChord k a ha b hb hab]
      exact (hψ_splitIn ((B.refs j).chord a b) ((surfRefs k).chord a b) hc_on hch_j).symm
  -- Adjust `B₁` cell faces to `sp.cells` via `withCellFaces`.
  let B₂ := B₁.withCellFaces (fun j => (B₁.refs j).faceA.1)
  have hB2_cells : B₂.cells = sp.cells := by
    apply List.ext_getElem (by simp [B₂, BandSphere.withCellFaces, hcells_len])
    intro j h1 h2
    have hj : j < B₁.cells.length := by simpa [B₂, BandSphere.withCellFaces] using h1
    simpa [B₂, BandSphere.withCellFaces] using (hcell_align ⟨j, hj⟩).1.symm
  -- Build the lifted deterministic traces `Γ_sp_fin` on `pl.1` and prove `OnCycle`-equivalence to `B₂.Γ`.
  have hΓ_sp_info : ∀ i : Fin (3 * n + 2),
      let Γ_det_ref := lcFlagsFin rb_det.M_ref (Γs.getD i.1 [])
      let Γ_sp_i := lcFlagsFin pl.1 (sp.Γ.getD i.1 [])
      Γ_sp_i.map Fin.val = sp.Γ.getD i.1 [] ∧
      pl.1.IsCycle Γ_sp_i ∧
      4 ≤ Γ_sp_i.length ∧
      (∀ w : Fin pl.1.F, pl.1.OnCycle Γ_sp_i w ↔ pl.1.OnCycle (B₂.Γ i) w) ∧
      (Γ_sp_i.map fun w => pl.1.labN w.1 - 1) =
        (B.D i).verts.filter (fun v => decide (pl.1.IsNode v)) := by
    intro i
    let Γ_det_ref := lcFlagsFin rb_det.M_ref (Γs.getD i.1 [])
    obtain ⟨hΓ_map, hΓ_cyc, hΓ_len4, hΓ_onC, _, hΓ_labs⟩ := hΓs_spec i
    let Γ_math_det := (Γ_math i).map φ.e
    have hΓm_in : ∀ c ∈ Γ_math_det,
        onChosenSide rb_det.M_ref.toMap Γo fOutDet c ∧
        onChosenSide rb_det.M_ref.toMap Γo fOutDet (rb_det.M_ref.t2 c) := by
      intro c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨h1, h2⟩ := peel.hΓ_on i c0 hc0
      rw [← hfOut_eq, φ.map_t2]
      exact ⟨(hΓo_sfs c0 fOutRef).mpr h1, (hΓo_sfs (M_math.t2 c0) fOutRef).mpr h2⟩
    have honC_det : ∀ z : Fin rb_det.M_ref.F,
        rb_det.M_ref.OnCycle Γ_det_ref z ↔ rb_det.M_ref.OnCycle Γ_math_det z := by
      intro z
      obtain ⟨z0, rfl⟩ := φ.e.surjective z
      rw [hΓ_onC z0]
      constructor
      · rintro ⟨c, hc, hse⟩
        exact ⟨φ.e c, List.mem_map_of_mem hc, (φ.sameEdge_iff c z0).mpr hse⟩
      · rintro ⟨w, hw, hse⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
        exact ⟨c, hc, (φ.sameEdge_iff c z0).mp hse⟩
    obtain ⟨hcyc_s, honC_s, hlab_s⟩ :=
      splitSide_lift_cycle hM_det hχ_det hΓo_cyc fOutDet hΓm_in hΓ_cyc honC_det
    have hΓd_in : ∀ c ∈ Γ_det_ref,
        onChosenSide rb_det.M_ref.toMap Γo fOutDet c ∧
        onChosenSide rb_det.M_ref.toMap Γo fOutDet (rb_det.M_ref.t2 c) :=
      fun c hc => onChosenSide_of_onCycle hM_det.1 hΓm_in
        ((honC_det c).mp ⟨c, hc, rb_det.M_ref.toMap.sameEdge_refl c⟩)
    let S_det := rb_det.M_ref.splitSide hM_det hχ_det Γo hΓo_cyc fOutDet
    let Γ_s_in : List (Fin S_det.F) := Γ_det_ref.pmap
      (fun c hc => rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc fOutDet c (Or.inl (hΓd_in c hc).1))
      (fun _ h => h)
    let Γ_sp_cand : List (Fin pl.1.F) := Γ_s_in.map ψ₂.e
    have hlen_s : Γ_s_in.length = Γ_det_ref.length := List.length_pmap
    have hlen_cand : Γ_sp_cand.length = Γ_det_ref.length := by rw [List.length_map, hlen_s]
    have hsp_Γ_get : sp.Γ.getD i.1 [] = (Γs.getD i.1 []).map fun z => pl.2.2.1.getD z 0 := by
      rw [hsp_eq]; dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [hΓs_len, i.2]), List.getElem_map,
        List.getD_eq_getElem _ _ (hΓs_len.symm ▸ i.2)]
    have hcand_val : Γ_sp_cand.map Fin.val = sp.Γ.getD i.1 [] := by
      rw [hsp_Γ_get, ← hΓ_map]
      apply List.ext_getElem (by rw [List.length_map, hlen_cand, List.length_map, List.length_map])
      intro j h1 h2
      have hj : j < Γ_det_ref.length := by rw [List.length_map, hlen_cand] at h1; exact h1
      conv_lhs => rw [List.getElem_map]; dsimp only [Γ_sp_cand]; rw [List.getElem_map]
      conv_rhs => rw [List.getElem_map, List.getElem_map]
      have hget_s : Γ_s_in[j]'(hlen_s.symm ▸ hj) =
          rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc fOutDet (Γ_det_ref[j]'hj)
            (Or.inl (hΓd_in _ (List.getElem_mem hj)).1) := List.getElem_pmap _ _ (hlen_s.symm ▸ hj)
      rw [hget_s]
      exact hψ₂_in (Γ_det_ref[j]'hj) (Or.inl (hΓd_in _ (List.getElem_mem hj)).1)
    have hlc_cand : lcFlagsFin pl.1 (sp.Γ.getD i.1 []) = Γ_sp_cand := by
      rw [← hcand_val, lcFlagsFin_map_val]
    -- Also show `B₂.Γ i` equals `(Γ_math_det.pmap splitIn).map ψ₂.e`!
    let Γ_m_in : List (Fin S_det.F) := Γ_math_det.pmap
      (fun c hc => rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc fOutDet c (Or.inl (hΓm_in c hc).1))
      (fun _ h => h)
    have hlen_m : Γ_m_in.length = (Γ_math i).length :=
      List.length_pmap.trans (List.length_map (f := φ.e))
    have hB2_Γ_eq : B₂.Γ i = Γ_m_in.map ψ₂.e := by
      have hlen := congrArg List.length (peel.hΓ_eq i)
      simp only [List.length_map, List.length_pmap] at hlen
      apply List.ext_getElem
      · exact (List.length_map (f := ψ.e)).trans (hlen.trans (hlen_m.symm.trans (List.length_map (f := ψ₂.e)).symm))
      · intro j h1 h2
        apply Fin.ext
        have hjB : j < (B.Γ i).length := by
          simpa [B₂, BandSphere.withCellFaces, B₁, BandSphere.transportIso] using h1
        have hjM : j < (Γ_math i).length := hlen ▸ hjB
        have hBΓj : ((B.Γ i)[j]'hjB).1 =
            (M_math.toMap.splitIn peel.hM.1 peel.hχ Γ_other_math peel.hΓother fOutRef
              ((Γ_math i)[j]'hjM) (Or.inl (peel.hΓ_on i _ (List.getElem_mem hjM)).1)).1 := by
          have h := congrArg (fun l : List ℕ => l.getD j 0) (peel.hΓ_eq i)
          rw [List.getD_eq_getElem _ _ (by simp [hjB]), List.getElem_map,
            List.getD_eq_getElem _ _ (by simp [hjM]), List.getElem_map, List.getElem_pmap] at h
          exact h
        have hLHS : (B₂.Γ i)[j]'h1 = ψ.e ((B.Γ i)[j]'hjB) := by
          simp [B₂, BandSphere.withCellFaces, B₁, BandSphere.transportIso]
        rw [hLHS, hψ_splitIn _ _ (peel.hΓ_on i _ (List.getElem_mem hjM)).1 hBΓj]
        have hRHS : ((Γ_m_in.map ψ₂.e)[j]'h2).1 = (ψ₂.e (Γ_m_in[j]'(hlen_m.symm ▸ hjM))).1 :=
          congrArg Fin.val (List.getElem_map (f := ψ₂.e))
        refine Eq.trans ?_ hRHS.symm
        have hget_m : Γ_m_in[j]'(hlen_m.symm ▸ hjM) =
            rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc fOutDet (φ.e ((Γ_math i)[j]'hjM))
              (Or.inl (hΓm_in _ (List.mem_map_of_mem (List.getElem_mem hjM))).1) := by
          refine (List.getElem_pmap _ _ (hlen_m.symm ▸ hjM)).trans ?_
          have hgm : Γ_math_det[j]'(by rw [List.length_map]; exact hjM) = φ.e ((Γ_math i)[j]'hjM) :=
            List.getElem_map (f := φ.e)
          exact splitIn_congr hgm _ _
        rw [hget_m]
        exact (hψ₂_in (φ.e ((Γ_math i)[j]'hjM)) (Or.inl (hΓm_in _ (List.mem_map_of_mem (List.getElem_mem hjM))).1)).symm
    dsimp only
    rw [hlc_cand]
    refine ⟨hcand_val, (ψ₂.isCycle_iff Γ_s_in).mp hcyc_s, by rw [hlen_cand]; exact hΓ_len4,
      fun w => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := ψ₂.e.surjective w
      rw [hB2_Γ_eq]
      dsimp only [Γ_sp_cand]
      rw [ψ₂.onCycle_iff, ψ₂.onCycle_iff]
      exact honC_s u
    · -- Node-label equality on `B.D i`: `pl.1.IsNode v ↔ rb_det.M_ref.IsNode v` for `v ∈ (B.D i).verts`.
      have hlab_get : ∀ (j : ℕ) (hj : j < Γ_det_ref.length),
          pl.1.lab (Γ_sp_cand[j]'(hlen_cand.symm ▸ hj)) = rb_det.M_ref.lab (Γ_det_ref[j]'hj) := by
        intro j hj
        have hg : Γ_sp_cand[j]'(hlen_cand.symm ▸ hj) = ψ₂.e (Γ_s_in[j]'(hlen_s.symm ▸ hj)) :=
          List.getElem_map (f := ψ₂.e)
        rw [hg, ψ₂.map_lab]
        have hgs : Γ_s_in[j]'(hlen_s.symm ▸ hj) =
            rb_det.M_ref.toMap.splitIn hM_det.1 hχ_det Γo hΓo_cyc fOutDet (Γ_det_ref[j]'hj)
              (Or.inl (hΓd_in _ (List.getElem_mem hj)).1) := List.getElem_pmap _ _ (hlen_s.symm ▸ hj)
        exact congrArg rb_det.M_ref.lab
          ((congrArg (rb_det.M_ref.toMap.splitOut hM_det.1 hχ_det Γo hΓo_cyc fOutDet) hgs).trans
            (Map.splitOut_splitIn hM_det.1 hχ_det hΓo_cyc (Γ_det_ref[j]'hj) _))
      have hlab_cand : (Γ_sp_cand.map fun w => pl.1.labN w.1 - 1) =
          (Γ_det_ref.map fun z => rb_det.M_ref.labN z.1 - 1) := by
        apply List.ext_getElem (by rw [List.length_map, hlen_cand, List.length_map])
        intro j h1 h2
        have hj : j < Γ_det_ref.length := by rwa [List.length_map, hlen_cand] at h1
        conv_lhs => rw [List.getElem_map]
        conv_rhs => rw [List.getElem_map]
        have hN : pl.1.labN (Γ_sp_cand[j]'(hlen_cand.symm ▸ hj)).1 =
            rb_det.M_ref.labN (Γ_det_ref[j]'hj).1 := by
          rw [NodeMap.labN_val, NodeMap.labN_val, hlab_get j hj]
        rw [hN]
      rw [hlab_cand, hΓ_labs (fun v => decide (rb_det.M_ref.IsNode v)) (fun _ _ => decide_eq_true_iff)]
      apply List.filter_congr
      intro v hv
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · intro hnd
        have hmem : v ∈ Γ_det_ref.map (fun z => rb_det.M_ref.labN z.1 - 1) := by
          rw [hΓ_labs (fun v => decide (rb_det.M_ref.IsNode v)) (fun _ _ => decide_eq_true_iff)]
          exact List.mem_filter.mpr ⟨hv, decide_eq_true hnd⟩
        rw [← hlab_cand, List.mem_map] at hmem
        obtain ⟨w, hw, hwv⟩ := hmem
        have hne0 : pl.1.labN w.1 ≠ 0 := by
          have ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hw
          have hj' : j < Γ_det_ref.length := hlen_cand ▸ hj
          have hlb_eq : pl.1.lab w = rb_det.M_ref.lab (Γ_det_ref[j]'hj') := by
            rw [← hju]; exact hlab_get j hj'
          rw [NodeMap.labN_val, hlb_eq]
          cases hl : rb_det.M_ref.lab (Γ_det_ref[j]'hj') with
          | none =>
            exfalso
            have hon1 : M_math.OnCycle (Γ_math i) (φ.e.symm (Γ_det_ref[j]'hj')) :=
              (hΓ_onC _).mp (by
                rw [Equiv.apply_symm_apply]
                exact ⟨Γ_det_ref[j]'hj', List.getElem_mem hj', rb_det.M_ref.toMap.sameEdge_refl _⟩)
            -- Any flag on `Γ_math i` has a label since `Γ_math i` pushes to `B.Γ i`.
            obtain ⟨c0, hc0, hse0⟩ := hon1
            have hlab_c0 : M_math.lab c0 ≠ none ∧ M_math.lab (M_math.t0 c0) ≠ none := by
              obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc0
              have hmB : m < (B.Γ i).length := by
                have := congrArg List.length (peel.hΓ_eq i); simp at this; wr_omega
              obtain ⟨⟨v1, _, hl1⟩, ⟨v2, _, hl2⟩⟩ := B.Γ_lab i ((B.Γ i)[m]'hmB) (List.getElem_mem hmB)
              have hBm : ((B.Γ i)[m]'hmB).1 = (M_math.toMap.splitIn peel.hM.1 peel.hχ Γ_other_math peel.hΓother fOutRef ((Γ_math i)[m]'hm) (Or.inl (peel.hΓ_on i _ (List.getElem_mem hm)).1)).1 := by
                have h := congrArg (fun l : List ℕ => l.getD m 0) (peel.hΓ_eq i)
                rw [List.getD_eq_getElem _ _ (by simp [hmB]), List.getElem_map,
                  List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_map, List.getElem_pmap] at h
                exact h
              have hlB : B.M.lab ((B.Γ i)[m]'hmB) = M_math.lab ((Γ_math i)[m]'hm) := by
                have h1' : ((NodeMapIso.ofEq peel.hM_eq).e ((B.Γ i)[m]'hmB)) =
                    M_math.toMap.splitIn peel.hM.1 peel.hχ Γ_other_math peel.hΓother fOutRef ((Γ_math i)[m]'hm) (Or.inl (peel.hΓ_on i _ (List.getElem_mem hm)).1) :=
                  Fin.ext ((ofEq_e_val' peel.hM_eq _).trans hBm)
                rw [← (NodeMapIso.ofEq peel.hM_eq).map_lab, h1']
                change M_math.lab (M_math.toMap.splitOut _ _ _ _ _ _) = _
                rw [Map.splitOut_splitIn]
              have hlBt0 : B.M.lab (B.M.t0 ((B.Γ i)[m]'hmB)) = M_math.lab (M_math.t0 ((Γ_math i)[m]'hm)) := by
                have h1' : ((NodeMapIso.ofEq peel.hM_eq).e ((B.Γ i)[m]'hmB)) =
                    M_math.toMap.splitIn peel.hM.1 peel.hχ Γ_other_math peel.hΓother fOutRef ((Γ_math i)[m]'hm) (Or.inl (peel.hΓ_on i _ (List.getElem_mem hm)).1) :=
                  Fin.ext ((ofEq_e_val' peel.hM_eq _).trans hBm)
                rw [← (NodeMapIso.ofEq peel.hM_eq).map_lab]
                change (M_math.splitSide _ _ _ _ _).lab ((NodeMapIso.ofEq peel.hM_eq).e (B.M.t0 ((B.Γ i)[m]'hmB))) = _
                rw [← (NodeMapIso.ofEq peel.hM_eq).map_t0, h1']
                change M_math.lab (M_math.toMap.splitOut _ _ _ _ _ ((M_math.toMap.splitSide _ _ _ _ _).t0 _)) = _
                rw [Map.splitSide_t0_out, Map.splitOut_splitIn]
              rw [hlB] at hl1; rw [hlBt0] at hl2
              exact ⟨by rw [hl1]; simp, by rw [hl2]; simp⟩
            have hse_lab : M_math.lab (φ.e.symm (Γ_det_ref[j]'hj')) = M_math.lab c0 ∨
                M_math.lab (φ.e.symm (Γ_det_ref[j]'hj')) = M_math.lab (M_math.t0 c0) := by
              have hgen := Map.sameEdge_iff_eqvGen.mp hse0.symm
              suffices ∀ a b : Fin M_math.F, Relation.EqvGen M_math.eStep a b →
                  (M_math.lab a = M_math.lab b ∧ M_math.lab (M_math.t0 a) = M_math.lab (M_math.t0 b)) ∨
                  (M_math.lab a = M_math.lab (M_math.t0 b) ∧ M_math.lab (M_math.t0 a) = M_math.lab b) by
                rcases this _ _ hgen with ⟨ha, _⟩ | ⟨ha, _⟩
                · exact Or.inl ha
                · exact Or.inr ha
              intro a b hab
              induction hab with
              | rel u' v' h' =>
                rcases h' with rfl | rfl
                · exact Or.inr ⟨by rw [peel.hM.1.t0_t0], rfl⟩
                · exact Or.inl ⟨(peel.hM.2.1 u').2.symm, by rw [peel.hM.1.t0_t2, (peel.hM.2.1 (M_math.t0 u')).2]⟩
              | refl _ => exact Or.inl ⟨rfl, rfl⟩
              | symm _ _ _ ih => rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1.symm, h2.symm⟩; exact Or.inr ⟨h2.symm, h1.symm⟩
              | trans _ _ _ _ _ i1 i2 =>
                rcases i1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases i2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
                · exact Or.inl ⟨a1.trans b1, a2.trans b2⟩
                · exact Or.inr ⟨a1.trans b1, a2.trans b2⟩
                · exact Or.inr ⟨a1.trans b2, a2.trans b1⟩
                · exact Or.inl ⟨a1.trans b2, a2.trans b1⟩
            have hnone : M_math.lab (φ.e.symm (Γ_det_ref[j]'hj')) = none := by
              rw [← φ.map_lab, Equiv.apply_symm_apply]; exact hl
            rw [hnone] at hse_lab
            rcases hse_lab with h | h
            · exact hlab_c0.1 h.symm
            · exact hlab_c0.2 h.symm
          | some _ => simp [labCode]
        exact ⟨w, (labN_eq_succ_iff pl.1 (z := w)).mp (by wr_omega)⟩
      · rintro ⟨w, hw⟩
        obtain ⟨u, rfl⟩ := ψ₂.e.surjective w
        rw [ψ₂.map_lab] at hw
        exact ⟨rb_det.M_ref.toMap.splitOut hM_det.1 hχ_det Γo hΓo_cyc fOutDet u, hw⟩
  -- Build `B₃` (replacing traces) and `B'` (adjusting diagonal chords).
  let Γ_sp_fn : Fin (3 * n + 2) → List (Fin pl.1.F) := fun i => lcFlagsFin pl.1 (sp.Γ.getD i.1 [])
  let B₃ := B₂.withTracesOfOnCycle Γ_sp_fn
    (fun i => (hΓ_sp_info i).2.1) (fun i => (hΓ_sp_info i).2.2.1) (fun i => (hΓ_sp_info i).2.2.2.1)
  have hpl_pos : 0 < pl.1.F := (ψ.isValid_of B.valid).1.1
  have hdiag_lt : ∀ (k : Fin B₃.cells.length) (a : ℕ), sp.chord k.1 a a < pl.1.F := by
    intro k a
    rw [hsp_eq]; dsimp only
    by_cases hk : k.1 < ((List.range rb_det.surfCells.length).filter fun idx =>
        decide (pl.2.1.getD (rb_det.surfFaceAs.getD idx 0) 0 = 1 ∧
                pl.2.1.getD (rb_det.surfFaceBs.getD idx 0) 0 = 1)).length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map]
      exact lcPeelDet_otn_lt hpl_pos _
    · rw [List.getD_eq_default _ _ (by rw [List.length_map]; wr_omega)]
      exact hpl_pos
  let B' := B₃.withDiagChords (fun k a => ⟨sp.chord k.1 a a, hdiag_lt k a⟩)
  -- Verify `B'.topList = sp.topList` and all masks.
  have hB'_topList : B'.topList = sp.topList := by
    change (Γ_sp_fn (BandSphere.top n)).map (fun c => (pl.1.lab c).getD 0) = sp.topList
    have hsp_top : sp.topList = (sp.Γ.getD (3 * n + 1) []).map (fun z => pl.1.labN z - 1) := by
      rw [hsp_eq]
    have htop1 := (hΓ_sp_info (BandSphere.top n)).1
    dsimp only [BandSphere.top] at htop1
    rw [hsp_top, ← htop1, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, NodeMap.labN_val]
    cases pl.1.lab c with
    | none => rfl
    | some v => simp [labCode]
  have hB'_topList_filt : ∀ p : ℕ → Bool,
      (∀ v ∈ (B.D (BandSphere.top n)).verts, p v = true ↔ B'.M.IsNode v) →
      B'.topList = (B.D (BandSphere.top n)).verts.filter p := by
    intro p hp
    rw [hB'_topList]
    have hsp_top : sp.topList = (sp.Γ.getD (3 * n + 1) []).map (fun z => pl.1.labN z - 1) := by
      rw [hsp_eq]
    have htop1 := (hΓ_sp_info (BandSphere.top n)).1
    have htop5 := (hΓ_sp_info (BandSphere.top n)).2.2.2.2
    dsimp only [BandSphere.top] at htop1 htop5
    rw [hsp_top, ← htop1, List.map_map]
    change (lcFlagsFin pl.1 (sp.Γ.getD (3 * n + 1) [])).map (fun w => pl.1.labN w.1 - 1) = _
    rw [htop5]
    apply List.filter_congr
    intro v hv
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (hp v hv).symm
  have hfOpenFin_eq : (⟨pl.2.2.1.getD fOpenArg 0, hfo⟩ : Fin pl.1.F) = B'.fOpen :=
    Fin.ext hfOpen_val.symm
  have hfaceAs_B' : ∀ k : Fin B'.cells.length, sp.faceAs.getD k.1 0 = (B'.refs k).faceA.1 := fun k => by
    have hk : k.1 < B₁.cells.length := by simpa [B', BandSphere.withDiagChords, B₃, BandSphere.withTracesOfOnCycle, B₂, BandSphere.withCellFaces] using k.2
    have h1 := (hcell_align ⟨k.1, hk⟩).2.1
    simpa [B', BandSphere.withDiagChords, CellRefinement.withDiag, B₃, BandSphere.withTracesOfOnCycle,
      B₂, BandSphere.withCellFaces, CellRefinement.cast_faceA] using h1
  have hinsideV_eq : sp.insideV = List.ofFn fun i : Fin (3 * n + 2) => setMask G.n (B'.insideV i) := by
    apply List.ext_getElem
    · rw [hsp_eq]; simp
    · intro i h1 h2
      have hi : i < 3 * n + 2 := by rw [List.length_ofFn] at h2; exact h2
      have hsp_i : sp.insideV[i]'h1 = bandInsideVertMaskDet G.n pl.1
          (lcSideMaskDet pl.1.toMap (Γ_sp_fn ⟨i, hi⟩) B'.fOpen) B'.cells sp.faceAs (B'.D ⟨i, hi⟩) := by
        change sp.insideV[i]'h1 = bandInsideVertMaskDet G.n pl.1
          (lcSideMaskDet pl.1.toMap (Γ_sp_fn ⟨i, hi⟩) B'.fOpen) B₂.cells sp.faceAs (B.D ⟨i, hi⟩)
        dsimp only [Γ_sp_fn]
        rw [← List.getD_eq_getElem sp.insideV [] h1, hB2_cells, hsp_eq]; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
          hfOpenFin_eq, hDs_get ⟨i, hi⟩]
      rw [hsp_i, List.getElem_ofFn]
      exact bandInsideVertMaskDet_eq_setMask B' ⟨i, hi⟩ _ _
        (fun z => (lcSideMaskDet_getD_eq_one pl.1.toMap _ B'.fOpen z).trans ⟨Relation.EqvGen.symm _ _, Relation.EqvGen.symm _ _⟩)
        hfaceAs_B'
  have hinsideE_eq : sp.insideE = List.ofFn fun i : Fin (3 * n + 2) => setMask G.m (B'.insideE i) := by
    apply List.ext_getElem
    · rw [hsp_eq]; simp
    · intro i h1 h2
      have hi : i < 3 * n + 2 := by rw [List.length_ofFn] at h2; exact h2
      have hsp_i : sp.insideE[i]'h1 = bandInsideEdgeMaskDet G.m
          (lcSideMaskDet pl.1.toMap (Γ_sp_fn ⟨i, hi⟩) B'.fOpen) B'.cells sp.faceAs (B'.D ⟨i, hi⟩) := by
        change sp.insideE[i]'h1 = bandInsideEdgeMaskDet G.m
          (lcSideMaskDet pl.1.toMap (Γ_sp_fn ⟨i, hi⟩) B'.fOpen) B₂.cells sp.faceAs (B.D ⟨i, hi⟩)
        dsimp only [Γ_sp_fn]
        rw [← List.getD_eq_getElem sp.insideE [] h1, hB2_cells, hsp_eq]; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
          hfOpenFin_eq, hDs_get ⟨i, hi⟩]
      rw [hsp_i, List.getElem_ofFn]
      exact bandInsideEdgeMaskDet_eq_setMask B' ⟨i, hi⟩ _ _
        (fun z => (lcSideMaskDet_getD_eq_one pl.1.toMap _ B'.fOpen z).trans ⟨Relation.EqvGen.symm _ _, Relation.EqvGen.symm _ _⟩)
        hfaceAs_B'
  have hcoreV_eq : sp.coreV = setMask G.n B'.coreV := by
    have hsp_cv : sp.coreV = bandCoreVertMaskDet G.n pl.1
        (lcSideMaskDet pl.1.toMap (Γ_sp_fn (BandSphere.top n)) B'.fOpen)
        (lcOnCycleMaskDet pl.1.toMap (Γ_sp_fn (BandSphere.top n))) B'.cells sp.faceAs := by
      change sp.coreV = bandCoreVertMaskDet G.n pl.1
        (lcSideMaskDet pl.1.toMap (Γ_sp_fn (BandSphere.top n)) B'.fOpen)
        (lcOnCycleMaskDet pl.1.toMap (Γ_sp_fn (BandSphere.top n))) B₂.cells sp.faceAs
      dsimp only [Γ_sp_fn, BandSphere.top]
      rw [hB2_cells, hsp_eq]; dsimp only
      rw [hfOpenFin_eq]
    rw [hsp_cv]
    exact bandCoreVertMaskDet_eq_setMask B' _ _ _
      (fun z => (lcSideMaskDet_getD_eq_one pl.1.toMap _ B'.fOpen z).trans ⟨Relation.EqvGen.symm _ _, Relation.EqvGen.symm _ _⟩)
      (fun z => lcOnCycleMaskDet_getD_eq_one pl.1.toMap _ z)
      hfaceAs_B'
  have hcoreE_eq : sp.coreE = setMask G.m B'.coreE := by
    have hsp_ce : sp.coreE = bandCoreEdgeMaskDet G.m
        (lcSideMaskDet pl.1.toMap (Γ_sp_fn (BandSphere.top n)) B'.fOpen) B'.cells sp.faceAs := by
      change sp.coreE = bandCoreEdgeMaskDet G.m
        (lcSideMaskDet pl.1.toMap (Γ_sp_fn (BandSphere.top n)) B'.fOpen) B₂.cells sp.faceAs
      dsimp only [Γ_sp_fn, BandSphere.top]
      rw [hB2_cells, hsp_eq]; dsimp only
      rw [hfOpenFin_eq]
    rw [hsp_ce]
    exact bandCoreEdgeMaskDet_eq_setMask B' _ _
      (fun z => (lcSideMaskDet_getD_eq_one pl.1.toMap _ B'.fOpen z).trans ⟨Relation.EqvGen.symm _ _, Relation.EqvGen.symm _ _⟩)
      hfaceAs_B'
  -- Preservation facts relative to `B`.
  have hB'_insideV : ∀ i, B'.insideV i = B.insideV i := fun i =>
    (B₃.withDiagChords_insideV _ i).trans
      ((B₂.withTracesOfOnCycle_insideV _ _ _ i).trans
        ((B₁.withCellFaces_insideV _ i).trans (B.transportIso_insideV ψ i)))
  have hB'_insideE : ∀ i, B'.insideE i = B.insideE i := fun i =>
    (B₃.withDiagChords_insideE _ i).trans
      ((B₂.withTracesOfOnCycle_insideE _ _ _ i).trans
        ((B₁.withCellFaces_insideE _ i).trans (B.transportIso_insideE ψ i)))
  have hB'_coreV : B'.coreV = B.coreV :=
    (B₃.withDiagChords_coreV _).trans
      ((B₂.withTracesOfOnCycle_coreV _ _ _).trans
        ((B₁.withCellFaces_coreV _).trans (B.transportIso_coreV ψ)))
  have hB'_coreE : B'.coreE = B.coreE :=
    (B₃.withDiagChords_coreE _).trans
      ((B₂.withTracesOfOnCycle_coreE _ _ _).trans
        ((B₁.withCellFaces_coreE _).trans (B.transportIso_coreE ψ)))
  refine ⟨B', by rw [hsp_eq]; rfl, by rw [hsp_eq]; exact hfOpen_val, by rw [hsp_eq]; exact hfOut_val,
    by rw [hsp_eq]; exact hports_arg.symm, hB2_cells, fun k => ?_, fun i => ?_,
    hinsideV_eq, hinsideE_eq, hcoreV_eq, hcoreE_eq, hB'_topList, hB'_topList_filt,
    rfl, rfl, fun v => ψ.isNode_iff v, fun v => ?_, fun e => ?_,
    hB'_insideV, hB'_insideE, hB'_coreV, hB'_coreE, fun v => ?_, fun v hv => ?_⟩
  · have hk : k.1 < B₁.cells.length := by
      simpa [B', BandSphere.withDiagChords, B₃, BandSphere.withTracesOfOnCycle, B₂, BandSphere.withCellFaces] using k.2
    obtain ⟨_, hfA, hfB, hch⟩ := hcell_align ⟨k.1, hk⟩
    refine ⟨(hfaceAs_B' k).symm, ?_, fun a ha b hb => ?_⟩
    · simpa [B', BandSphere.withDiagChords, CellRefinement.withDiag, B₃, BandSphere.withTracesOfOnCycle,
        B₂, BandSphere.withCellFaces, CellRefinement.cast_faceB] using hfB.symm
    · by_cases hab : a = b
      · subst hab
        simp [B', BandSphere.withDiagChords, CellRefinement.withDiag]
      · have ha1 : a ∈ (B₁.cells[k.1]'hk).ports := by
          have ha' : a ∈ (B₂.cells[k.1]'k.2).ports := ha
          simpa [B₂, BandSphere.withCellFaces, List.getElem_ofFn] using ha'
        have hb1 : b ∈ (B₁.cells[k.1]'hk).ports := by
          have hb' : b ∈ (B₂.cells[k.1]'k.2).ports := hb
          simpa [B₂, BandSphere.withCellFaces, List.getElem_ofFn] using hb'
        have hch' := hch a ha1 b hb1 hab
        simpa [B', BandSphere.withDiagChords, CellRefinement.withDiag, hab, B₃, BandSphere.withTracesOfOnCycle,
          B₂, BandSphere.withCellFaces, CellRefinement.cast_chord] using hch'.symm
  · refine ⟨by rw [hsp_eq]; exact (hDs_get i).symm, (hΓ_sp_info i).1⟩
  · simp only [B', BandSphere.withDiagChords, B₃, BandSphere.withTracesOfOnCycle, B₂, BandSphere.withCellFaces,
      List.mem_ofFn, exists_exists_eq_and]
    constructor
    · rintro ⟨k, hvk⟩; exact ⟨B.cells[k], List.getElem_mem k.2, hvk⟩
    · rintro ⟨c, hc, hvc⟩; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc; exact ⟨⟨k, hk⟩, hvc⟩
  · simp only [B', BandSphere.withDiagChords, B₃, BandSphere.withTracesOfOnCycle, B₂, BandSphere.withCellFaces,
      List.mem_ofFn, exists_exists_eq_and]
    constructor
    · rintro ⟨k, hek⟩; exact ⟨B.cells[k], List.getElem_mem k.2, hek⟩
    · rintro ⟨c, hc, hec⟩; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc; exact ⟨⟨k, hk⟩, hec⟩
  · rw [hB'_topList_filt (fun v => decide (B'.M.IsNode v)) (fun _ _ => decide_eq_true_iff),
      List.mem_filter, decide_eq_true_eq]
    change v ∈ (B.D (BandSphere.top n)).verts ∧ pl.1.IsNode v ↔ v ∈ B.topList
    rw [ψ.isNode_iff v, ← B.Γ_nodes (BandSphere.top n) v]
    unfold BandSphere.topList
    rw [List.mem_map]
    constructor
    · rintro ⟨c, hc, hlc⟩; exact ⟨c, hc, by simp [hlc]⟩
    · rintro ⟨c, hc, hget⟩
      obtain ⟨⟨u, _, hlu⟩, _⟩ := B.Γ_lab (BandSphere.top n) c hc
      rw [hlu] at hget; dsimp at hget; subst hget; exact ⟨c, hc, hlu⟩
  · obtain ⟨z, hz_lab, hz_sfs⟩ := hv
    refine ⟨ψ.e z, (ψ.map_lab z).trans hz_lab, ?_⟩
    have hsfs1 : B₂.M.SameFaceSide (B₂.Γ (BandSphere.top n)) (ψ.e z) B₂.fOut :=
      (ψ.sameFaceSide_iff (B.Γ (BandSphere.top n)) z B.fOut).mpr hz_sfs
    exact (Map.sameFaceSide_iff_of_onCycle_iff (hΓ_sp_info (BandSphere.top n)).2.2.2.1 _ _).mpr hsfs1


end MinorDecomp
