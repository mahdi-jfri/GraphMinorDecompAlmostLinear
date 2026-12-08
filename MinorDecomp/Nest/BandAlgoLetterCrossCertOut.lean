/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertSphere
public import MinorDecomp.Nest.BandAlgoLetterHandleCertDiag
public import MinorDecomp.Nest.BandAlgoLetterChildRays
public import MinorDecomp.Nest.Lemma107LetterGivenCross
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import MinorDecomp.Nest.BandAlgoPlanarCertSpheresHelpers
import MinorDecomp.Nest.BandAlgoLayersMaskMath
import MinorDecomp.Nest.Lemma107LetterCrossEnc
import MinorDecomp.Nest.Lemma107LetterCrossRail
import MinorDecomp.Nest.Lemma107LetterCrossNodup
import MinorDecomp.Nest.LetterCrossInputGraph
import MinorDecomp.Nest.PlanarSplitHelpers
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import all MinorDecomp.Nest.BandAlgoLetterHandleDet
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 6 and Child-Sphere Word Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertOut`)

Certifies `letterCrossOutDet` (Stage 6) and constructs the diagonal-chord-adjusted traced sphere
and `BandSphereData` drawing `d` for the crosscap pipeline:

1. **Diagonal-chord transport (`LetterCrossRaysData.withDiagChords`,
   `LetterCrossGiven.withDiagChords`, `lcSph_sphChord_diag`):** adjusts the free diagonal chords
   of `shd.sph` to match `sp.sphChord k a a` using `lcRefineChordFn_diag` on the four pasted
   sources of `LetterCrossPasteSpec`, proving `sphW.words = lpSphereWords (lcSphRec n sp opening)`.
2. **Outstanding and vortex masks (`lcVoutMask_eq`, `lcEoutMask_eq`, `lcCoreV_eq`, `lcCoreE_eq`,
   `lcHoleVMask_eq`, `lcHoleEMask_eq`):** matches `out.voutMask`, `out.eoutMask`, `sp.coreVTop`,
   `sp.coreETop`, `out.holeVMask`, and `out.holeEMask` to `setMask` of `d.Vout`, `d.Eout`,
   `(d.sph 0).coreV`, `(d.sph 0).coreE`, `d.holeV`, and `d.holeE`.
3. **Cuts, joins, and child cylinder words (`letterCrossOut_cert`):** constructs
   `G : LetterCrossGiven ...` with `d := letterCrossData_of_given ... su G`, proves
   `out.cut = List.ofFn (d.cut 0)`, `out.join = List.ofFn (d.join 0)`, and proves
   `out.cyl' = encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c (d.childRay ... ch)`
   for `ch := (d.l107ChildOf hmq hA 0).some.ch` via `BandSphereData.letterChildCylDet_tab_eq`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.CrossInput

public section

/-! ## 1. Changing Diagonal Chords Preserves Crosscap Radial Paths and Given Data -/

/-- The gap radial paths of a crosscap band carry over to `sph.withDiagChords diag` because no field
reads a cell chord. -/
@[expose] def LetterCrossRaysData.withDiagChords {S : Society} {R : Rendition}
    {T : TracedMap S R} {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {hc_room : c + wallBandStepD p * n < s} {K : ℕ} {P : Fin K → Path}
    {nG : Fin (BandKind.letter .crosscap).openings → ℕ}
    {gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K}
    {Z : Finset ℕ} {sph : BandSphere S.graph n}
    (rays : LetterCrossRaysData T hR arcChoice hn hs hN hc_room P nG gap Z sph)
    (diag : Fin sph.cells.length → ℕ → Fin sph.M.F) :
    LetterCrossRaysData T hR arcChoice hn hs hN hc_room P nG gap Z
      (sph.withDiagChords diag) where
  cut := rays.cut
  join := rays.join
  enter := rays.enter
  enter_le := rays.enter_le
  join_lt_cut := rays.join_lt_cut
  cut_opening := rays.cut_opening
  contacts := rays.contacts
  ray_off := rays.ray_off
  enter_out := rays.enter_out
  ray_cells := rays.ray_cells
  ray_orth := rays.ray_orth
  join_last := rays.join_last
  gap_order := rays.gap_order
  leg_outside := rays.leg_outside

/-- The given data of a crosscap band carry over to `G.sph.withDiagChords diag`. -/
@[expose] def LetterCrossGiven.withDiagChords {p n : ℕ} {hn : 10 ≤ n} {S : Society}
    {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : Fin s}
    {hc : c.1 + wallBandStepD p * n < s} {r : ℕ}
    {blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K} {L : List Path}
    {nG : Fin (BandKind.letter .crosscap).openings → ℕ}
    {gap : (o : Fin (BandKind.letter .crosscap).openings) → Fin (nG o) → Fin K}
    {su : LetterCrossSetup T hR arcChoice hn hs hN hc (fun j : Fin r => L.getD j.1 ⟨[], []⟩)
      (fun j => P (letterBlkX blk j)) (fun j => P (letterBlkY blk j)) Fin.elim0
      (fun k => P (gap ⟨0, by decide⟩ k))}
    (G : LetterCrossGiven hn T hR arcChoice hs hN P c hc blk L nG gap su)
    (diag : Fin G.sph.cells.length → ℕ → Fin G.sph.M.F) :
    LetterCrossGiven hn T hR arcChoice hs hN P c hc blk L nG gap su where
  sph := G.sph.withDiagChords diag
  rays := G.rays.withDiagChords diag
  H := G.H.withDiagChords diag
  hD := G.hD
  hports := G.hports
  contact := G.contact
  sph_Z := G.sph_Z
  cells_Eout := G.cells_Eout
  Vout_meet := G.Vout_meet
  sites_out := G.sites_out
  enclose := G.enclose
  enclose_out := G.enclose_out
  mid_Vout := G.mid_Vout
  mid_inside := G.mid_inside
  top_order := G.top_order

/-- `PlanarSphereDet` record assembled from the Stage 4 sphere `sp` and opening list `opening`. -/
@[expose] noncomputable def lcSphRec (n : ℕ) (sp : LetterCrossSphereDet) (opening : List ℕ) :
    PlanarSphereDet :=
  ⟨sp.A_sph, sp.fOpen, sp.fOut, opening, sp.sphCells, sp.sphFaceAs, sp.sphFaceBs, sp.sphChord,
    sp.D, sp.Γ, sp.insideV, sp.insideE, sp.coreVTop, sp.coreETop,
    (lcFlagsFin sp.A_sph (sp.Γ.getD (3 * n + 1) [])).map fun z => sp.A_sph.labN z.1 - 1⟩

end

/-! ## 2. Private Helpers: Diagonal Chords and Mask Equalities -/

private theorem chord_ne_facts {M : NodeMap} {c : Cell} (r : CellRefinement M c) :
    (∀ p ∈ c.ports, ∀ q ∈ c.ports, p ≠ q → r.chord p q ≠ r.chord q p) ∧
    ∀ a ∈ c.ports, ∀ p ∈ c.ports, ∀ q ∈ c.ports, a ≠ p → a ≠ q → p ≠ q →
      r.chord a p ≠ r.chord a q := by
  refine ⟨fun p hp q hq hpq h => hpq ?_, fun a ha p hp q hq hap haq hpq h => ?_⟩
  · have h1 := (r.chord_lab p hp q hq hpq).1
    rw [h, (r.chord_lab q hq p hp (Ne.symm hpq)).1] at h1
    exact (Option.some.inj h1).symm
  · have hse : M.SameEdge (r.chord a p) (r.chord a q) := by unfold Map.SameEdge; rw [h]
    rcases (r.chord_sameEdge_iff a ha p hp hap a ha q hq haq).mp hse with h' | h'
    · exact hpq h'.2
    · exact haq h'.1

private theorem mem_keepFrom_rec (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ)
    (ch : ℕ → ℕ → ℕ → ℕ) {r : Cell × ℕ × ℕ × (ℕ → ℕ → ℕ)}
    (hr : r ∈ (((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
        let c := cs.getD k emptyCell
        (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (ch k a b)))) :
    ∃ t < cs.length, r = (cs.getD t emptyCell, mp (fAs.getD t 0), mp (fBs.getD t 0),
      fun a b => mp (ch t a b)) := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact ⟨t, List.mem_range.mp (List.mem_filter.mp ht).1, rfl⟩

/-- Diagonal chord characterization for `sp.sphChord` from `LetterCrossPasteSpec` and
`lcRefineChordFn_diag`. -/
private theorem lcSph_sphChord_diag_lt {G : Graph} {n : ℕ}
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (sp : LetterCrossSphereDet)
    (sph : BandSphere G n) (hpaste : LetterCrossPasteSpec cr rc2 (letterCrossRefineDet cr rc2) sp)
    (hsphCells : sp.sphCells = sph.cells)
    (hfaceAs : ∀ t : Fin sph.cells.length, sp.sphFaceAs.getD t.1 0 = (sph.refs t).faceA.1)
    (hchord : ∀ (t : Fin sph.cells.length) (a b : ℕ),
      a ∈ (sph.cells[t.1]'t.2).ports → b ∈ (sph.cells[t.1]'t.2).ports → a ≠ b →
      sp.sphChord t.1 a b = ((sph.refs t).chord a b).1)
    (k : Fin sph.cells.length) {a : ℕ} (ha : a ∈ sph.cells[k].ports) :
    sp.sphChord k.1 a a < sph.M.F := by
  obtain ⟨P1, l1, r1, P2, l2, r2, P3, l3, r3, A_sph, l4, r4,
    -, -, -, -, -, -, -, hcells_p, hfaceAs_p, -, hchord_p⟩ := hpaste
  let rf := letterCrossRefineDet cr rc2
  let map0 (z : ℕ) : ℕ := l4 (l3 (l2 (r1 (sp.W1.otn.getD z 0))))
  let map1 (z : ℕ) : ℕ := l4 (l3 (r2 (sp.S1.otn.getD z 0)))
  let map2 (z : ℕ) : ℕ := l4 (r3 (sp.W2.otn.getD z 0))
  let map3 (z : ℕ) : ℕ := r4 (sp.S2.otn.getD z 0)
  let keepFrom (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) :=
    ((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
      let c := cs.getD k emptyCell
      (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (ch k a b))
  let pieceRecs :=
    keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side map0 rf.chordA ++
    keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side map1 rf.chordR ++
    keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side map2 rf.chordA ++
    keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side map3 rf.chordR
  have hk_len : k.1 < pieceRecs.length := by
    have h := congrArg List.length (hsphCells.symm.trans hcells_p)
    rw [List.length_map] at h; rw [← h]; exact k.2
  have hmem : pieceRecs[k.1]'hk_len ∈ pieceRecs := List.getElem_mem hk_len
  have hrec_get : pieceRecs.getD k.1 (emptyCell, 0, 0, fun _ _ => 0) = pieceRecs[k.1]'hk_len :=
    List.getD_eq_getElem _ _ hk_len
  have hcell_rec : sph.cells[k] = (pieceRecs[k.1]'hk_len).1 := by
    have h := congrArg (fun l : List Cell => l.getD k.1 emptyCell) (hsphCells.symm.trans hcells_p)
    rw [List.getD_eq_getElem _ _ k.2, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk_len),
      List.getElem_map] at h
    exact h
  have hfa_rec : sp.sphFaceAs.getD k.1 0 = (pieceRecs[k.1]'hk_len).2.1 := by
    rw [hfaceAs_p, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk_len), List.getElem_map]
  have hch_rec : ∀ x y, sp.sphChord k.1 x y = (pieceRecs[k.1]'hk_len).2.2.2 x y := fun x y => by
    rw [hchord_p]; exact congrFun (congrFun (congrArg (fun q => q.2.2.2) hrec_get) x) y
  have hdiag_of : ∀ (F0 : ℕ) (M' : NodeMap) (cs : List Cell) (mp : ℕ → ℕ) (t : ℕ),
      (pieceRecs[k.1]'hk_len) = (cs.getD t emptyCell,
        mp ((lcRefineFaceAs F0 M' cs cs.length).getD t 0),
        (pieceRecs[k.1]'hk_len).2.2.1,
        fun x y => mp (lcRefineChordFn F0 M' cs cs.length t x y)) →
      sp.sphChord k.1 a a < sph.M.F := by
    intro F0 M' cs mp t hrt
    have hcell_t : sph.cells[k] = cs.getD t emptyCell := hcell_rec.trans (congrArg Prod.fst hrt)
    have hfa_t : sp.sphFaceAs.getD k.1 0 = mp ((lcRefineFaceAs F0 M' cs cs.length).getD t 0) :=
      hfa_rec.trans (congrArg (fun q => q.2.1) hrt)
    have hch_t : ∀ x y, sp.sphChord k.1 x y = mp (lcRefineChordFn F0 M' cs cs.length t x y) :=
      fun x y => (hch_rec x y).trans (congrFun (congrFun (congrArg (fun q => q.2.2.2) hrt) x) y)
    have hnd : (cs.getD t emptyCell).ports.Nodup := by
      rw [← hcell_t]; exact (sph.cell_nd _ (List.getElem_mem k.2)).1
    obtain ⟨hrev0, hinj0⟩ := chord_ne_facts (sph.refs k)
    have hrev : ∀ p ∈ (cs.getD t emptyCell).ports, ∀ q ∈ (cs.getD t emptyCell).ports, p ≠ q →
        mp (lcRefineChordFn F0 M' cs cs.length t p q) ≠
        mp (lcRefineChordFn F0 M' cs cs.length t q p) := by
      intro p hp q hq hpq h
      rw [← hcell_t] at hp hq
      rw [← hch_t, ← hch_t, hchord k p q hp hq hpq, hchord k q p hq hp (Ne.symm hpq)] at h
      exact hrev0 p hp q hq hpq (Fin.ext h)
    have hinj : ∀ u ∈ (cs.getD t emptyCell).ports, ∀ p ∈ (cs.getD t emptyCell).ports,
        ∀ q ∈ (cs.getD t emptyCell).ports, u ≠ p → u ≠ q → p ≠ q →
        mp (lcRefineChordFn F0 M' cs cs.length t u p) ≠
        mp (lcRefineChordFn F0 M' cs cs.length t u q) := by
      intro u hu p hp q hq hup huq hpq h
      rw [← hcell_t] at hu hp hq
      rw [← hch_t, ← hch_t, hchord k u p hu hp hup, hchord k u q hu hq huq] at h
      exact hinj0 u hu p hp q hq hup huq hpq (Fin.ext h)
    have ha_t : a ∈ (cs.getD t emptyCell).ports := hcell_t ▸ ha
    rcases lcRefineChordFn_diag F0 M' cs cs.length t mp hnd hrev hinj ha_t with
      ⟨b, hb, hba, hab⟩ | hdiag_fa
    · rw [← hcell_t] at hb
      rw [hch_t a a, hab, ← hch_t a b, hchord k a b ha hb (Ne.symm hba)]
      exact Fin.isLt _
    · rw [hch_t a a, hdiag_fa, ← hfa_t, hfaceAs k]
      exact Fin.isLt _
  simp only [pieceRecs, List.mem_append] at hmem
  rcases hmem with ((h0 | h1) | h2) | h3
  · obtain ⟨t, -, hrt⟩ := mem_keepFrom_rec _ _ _ _ _ _ h0
    exact hdiag_of cr.M_out.F rf.M_A cr.outerCells map0 t (by rw [hrt]; rfl)
  · obtain ⟨t, -, hrt⟩ := mem_keepFrom_rec _ _ _ _ _ _ h1
    exact hdiag_of rc2.M_rect.F rf.M_R rc2.rectCells map1 t (by rw [hrt]; rfl)
  · obtain ⟨t, -, hrt⟩ := mem_keepFrom_rec _ _ _ _ _ _ h2
    exact hdiag_of cr.M_out.F rf.M_A cr.outerCells map2 t (by rw [hrt]; rfl)
  · obtain ⟨t, -, hrt⟩ := mem_keepFrom_rec _ _ _ _ _ _ h3
    exact hdiag_of rc2.M_rect.F rf.M_R rc2.rectCells map3 t (by rw [hrt]; rfl)

private theorem sideMask_of_eq {M₁ M₂ : NodeMap} (hM : M₁ = M₂)
    (Γ : List (Fin M₂.F)) (fOpen : ℕ) (hf : fOpen < M₁.F) (fO : Fin M₂.F) (hfO : fOpen = fO.1)
    (z : Fin M₂.F) :
    (lcSideMaskDet M₁.toMap (lcFlagsFin M₁ (Γ.map Fin.val)) ⟨fOpen, hf⟩).getD z.1 0 = 1 ↔
      onChosenSide M₂.toMap Γ fO z := by
  subst hM
  rw [lcFlagsFin_map_val M₁ Γ, lcSideMaskDet_getD_eq_one,
    show (⟨fOpen, hf⟩ : Fin M₁.F) = fO from Fin.ext hfO]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

private theorem onCycleMask_of_eq {M₁ M₂ : NodeMap} (hM : M₁ = M₂)
    (Γ : List (Fin M₂.F)) (z : Fin M₂.F) :
    (lcOnCycleMaskDet M₁.toMap (lcFlagsFin M₁ (Γ.map Fin.val))).getD z.1 0 = 1 ↔
      M₂.OnCycle Γ z := by
  subst hM
  rw [lcFlagsFin_map_val M₁ Γ, lcOnCycleMaskDet_getD_eq_one]

private theorem coreV_setMask_of_eq {G : Graph} {n : ℕ} (sph : BandSphere G n)
    {M : NodeMap} (hM : M = sph.M) (side onC : List ℕ) {cs : List Cell} (hcs : cs = sph.cells)
    (faceAs : List ℕ)
    (hside : ∀ z : Fin sph.M.F,
      side.getD z.1 0 = 1 ↔ onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOpen z)
    (honC : ∀ z : Fin sph.M.F, onC.getD z.1 0 = 1 ↔ sph.M.OnCycle (sph.Γ (BandSphere.top n)) z)
    (hfaceAs : ∀ t : Fin sph.cells.length, faceAs.getD t.1 0 = (sph.refs t).faceA.1) :
    bandCoreVertMaskDet G.n M side onC cs faceAs = setMask G.n sph.coreV := by
  subst hM hcs
  exact bandCoreVertMaskDet_eq_setMask sph side onC faceAs hside honC hfaceAs

private theorem topList_labN_of_eq {G : Graph} {n : ℕ} (sph : BandSphere G n)
    {M : NodeMap} (hM : M = sph.M) :
    (lcFlagsFin M ((sph.Γ (BandSphere.top n)).map Fin.val)).map (fun z => M.labN z.1 - 1) =
      sph.topList := by
  subst hM
  rw [lcFlagsFin_map_val sph.M (sph.Γ (BandSphere.top n)), sph.topList_eq_labN]

private theorem setMask_getD_ne_zero {N : ℕ} (X : Set ℕ) {i : ℕ} (hi : i < N) :
    (setMask N X).getD i 0 ≠ 0 ↔ i ∈ X := by
  classical
  rw [List.getD_eq_getElem _ _ (by simp [setMask, hi])]
  simp [setMask]

section OutMasks

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

private theorem lc_InR_of_Λ {v : ℕ} (hv : v ∈ su.Λ) : su.InR v := by
  have hfl : some v ∈ su.msR.M'.toNodeMap.faceLabs (letterCap su.ext.rc su.prep.rect su.msR) := by
    rw [su.cap_labs]; exact List.mem_map_of_mem hv
  obtain ⟨z, -, hz⟩ := flag_of_faceLabs hfl
  exact Or.inl ⟨z, hz⟩

private theorem lcVoutMask_of (vMask_g rectVMask Zl opening : List ℕ)
    (hvMask_bit : ∀ v < S.graph.n, vMask_g.getD v 0 = 0 ∨ vMask_g.getD v 0 = 1)
    (hvMask_iff : ∀ v < S.graph.n, vMask_g.getD v 0 ≠ 0 ↔
      v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts)
    (hZl_set : Zl.toFinset = su.Zs)
    (hrectV : ∀ v < S.graph.n, rectVMask.getD v 0 ≠ 0 ↔
      v ∈ su.ext.rc.emb.vEmb '' su.prep.rect.V_rect)
    (hopen : opening = su.openPorts)
    (hZp : ∀ v ∈ su.openPorts, v ∉ su.Zs) :
    bandVoutMaskDet S.graph.n vMask_g (markListMask S.graph.n Zl) rectVMask
      (markListMask S.graph.n opening) = setMask S.graph.n su.Vout := by
  have hI : ∀ v < S.graph.n, vMask_g.getD v 0 = 1 ↔
      v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := fun v hv => by
    rw [← hvMask_iff v hv]; have := hvMask_bit v hv; wr_omega
  have hZ : ∀ v < S.graph.n, (markListMask S.graph.n Zl).getD v 0 = 0 ↔
      v ∉ (su.Zs : Set ℕ) := fun v hv => by
    rw [← not_iff_not, not_not, ← ne_eq, markListMask_getD_ne_zero _ _ hv, Finset.mem_coe,
      ← hZl_set, List.mem_toFinset]
  have hR' : ∀ v < S.graph.n, rectVMask.getD v 0 = 0 ↔ v ∉ {v | su.InR v} := fun v hv => by
    rw [← not_iff_not, not_not, ← ne_eq, hrectV v hv]
    exact (Mr_hasVert_iff su v).symm
  have hP' : ∀ v < S.graph.n, (markListMask S.graph.n opening).getD v 0 = 1 ↔
      v ∈ {v | v ∈ su.openPorts} := fun v hv => by
    rw [markListMask_getD_eq_one_iff_lt, hopen]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  obtain ⟨hlen, hiff⟩ := bandVoutMaskDet_spec _ _ _ _ _ _ _ _ hI hZ hR' hP'
  refine list_eq_setMask_of_bits _ _ _ hlen (fun v hv => lcVoutMaskDet_bit _ _ _ _ _ hv)
    (fun v hv => (hiff v hv).trans ?_)
  have hIO : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts ∪
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
    rw [(part_g su).2.2.2.1]; exact hv
  constructor
  · rintro (⟨hIn, hZv, hRv⟩ | hp)
    · refine ⟨hv, hZv, ?_⟩
      by_cases hA : su.InA v
      · have hO := (Ma_hasVert_iff su v).mp hA
        have hΩ : v ∈ su.Ωc := su.mem_Ωc.mpr (su.inOut hIn hO)
        rw [su.Ωc_eq] at hΩ
        simp only [List.mem_append] at hΩ
        right
        rcases hΩ with ((hXb | hG1) | hYb) | hG2
        · exact absurd (lc_InR_of_Λ su (by simp [LetterCrossSetup.Λ, hXb])) hRv
        · simp [LetterCrossSetup.openPorts, hG1]
        · exact absurd (lc_InR_of_Λ su (by simp [LetterCrossSetup.Λ, hYb])) hRv
        · simp [LetterCrossSetup.openPorts, hG2]
      · exact Or.inl ⟨hA, hRv⟩
    · exact ⟨hv, hZp v hp, Or.inr hp⟩
  · rintro ⟨-, hZv, ⟨hA, hRv⟩ | hp⟩
    · exact Or.inl ⟨hIO.resolve_right fun hO => hA ((Ma_hasVert_iff su v).mpr hO), hZv, hRv⟩
    · exact Or.inr hp

private theorem lcEoutMask_of (eMask_g rectEMask Zl : List ℕ)
    (heMask_bit : ∀ e < S.graph.m, eMask_g.getD e 0 = 0 ∨ eMask_g.getD e 0 = 1)
    (heMask_iff : ∀ e < S.graph.m, eMask_g.getD e 0 ≠ 0 ↔
      e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges)
    (hZl_set : Zl.toFinset = su.Zs)
    (hrectE : ∀ e < S.graph.m, rectEMask.getD e 0 ≠ 0 ↔
      e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect) :
    bandEoutMaskDet S.graph eMask_g (markListMask S.graph.n Zl) rectEMask =
      setMask S.graph.m su.Eout := by
  have hG : ∀ e : Fin S.graph.m,
      (S.graph.edge e).1 < S.graph.n ∧ (S.graph.edge e).2 < S.graph.n :=
    fun e => su.hS.1 _ (List.getElem_mem e.2)
  have hI : ∀ e < S.graph.m, eMask_g.getD e 0 = 1 ↔
      e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges := fun e he => by
    rw [← heMask_iff e he]; have := heMask_bit e he; wr_omega
  have hZ : ∀ v < S.graph.n, (markListMask S.graph.n Zl).getD v 0 = 0 ↔
      v ∉ (su.Zs : Set ℕ) := fun v hv => by
    rw [← not_iff_not, not_not, ← ne_eq, markListMask_getD_ne_zero _ _ hv, Finset.mem_coe,
      ← hZl_set, List.mem_toFinset]
  have hR' : ∀ e < S.graph.m, rectEMask.getD e 0 = 0 ↔
      e ∉ {e | ∃ c ∈ liftRectCells su.ext.rc su.prep.rect, e ∈ c.edges} := fun e he => by
    rw [← not_iff_not, not_not, ← ne_eq, hrectE e he]
    exact ⟨fun h => (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.2.2 e h,
      fun ⟨c, hc, hec⟩ => ((rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.2.2.2.2.1 c hc e hec).2.1⟩
  obtain ⟨hlen, hiff⟩ := bandEoutMaskDet_spec hG _ _ _ _ _ _ hI hZ hR'
  refine list_eq_setMask_of_bits _ _ _ hlen (fun e he => lcEoutMaskDet_bit _ _ _ _ he)
    (fun e he => (hiff e he).trans ?_)
  have hdisj := (part_g su).2.2.2.2.1
  constructor
  · rintro ⟨hIn, h1, h2, hRe⟩
    by_contra hE
    rcases cover_E su e he h1 h2 hE with ⟨c, hc, hec⟩ | ⟨c, hc, hec⟩
    · obtain ⟨-, hO, -⟩ := su.ext.rc.houterCells_edges c hc e hec
      exact Set.disjoint_left.mp hdisj hIn hO
    · exact hRe ⟨c, hc, hec⟩
  · rintro ⟨h, h1, h2, hO, hRc⟩
    have hIO : e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges ∪
        (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
      rw [(part_g su).2.2.2.2.2.1]; exact he
    refine ⟨hIO.resolve_right fun heO => ?_, h1.2.1, h2.2.1, fun ⟨c, hc, hec⟩ => hRc c hc hec⟩
    obtain ⟨i, hi, -⟩ := su.ext.rc.houterCells_cov e heO
    exact hO _ (List.getElem_mem i.2) hi

end OutMasks

private theorem orMasks_eq_setMask {N : ℕ} (A B : Set ℕ) (m1 m2 : List ℕ)
    (h1 : m1 = setMask N A) (h2 : m2 = setMask N B) :
    orMasks N m1 m2 = setMask N (A ∪ B) := by
  classical
  subst h1 h2
  apply List.ext_getElem (by simp [orMasks, setMask])
  intro i hi1 hi2
  have hi : i < N := by simpa [orMasks] using hi1
  simp only [orMasks, List.getElem_map, List.getElem_range, Bool.or_eq_true, bne_iff_ne]
  simp only [setMask_getD_ne_zero A hi, setMask_getD_ne_zero B hi]
  simp [setMask]

/-! ## 3. Stage 6 Certificate Structure and FVar-Parameterized Proof -/

public section

/-- Stage 6 deterministic output of the crosscap pipeline. -/
noncomputable abbrev letterCrossStage6 (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    LetterCrossOutDet :=
  letterCrossOutDet idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossStage4 idx st)

/-- Complete Stage 6 certificate bundle tying `letterCrossDet idx st` and the pipeline's tables
to a concrete `LetterCrossGiven` witness `G` and its `BandSphereData` drawing `d` with child
`ch := (d.l107ChildOf hmq hA 0).some.ch`. -/
structure LetterCrossOutCert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (hlink : IsRayLinkage idx.S idx.P
      (bandRayPairs (.letter .crosscap) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩))
      idx.L (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, by wr_omega⟩))
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc) where
  G : LetterCrossGiven hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc_room
    (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L (fun _ => idx.n) (fun _ => idx.gap) rfc.toSetup
  hHost : (letterCrossStage5 idx st).H = G.H.host
  hHole : (letterCrossStage5 idx st).holeIdx.1 = G.H.hole.1
  hA : (letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩
    hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap)
    rfc.toSetup G).IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)
  hWords : G.sph.words =
    lpSphereWords (lcSphRec idx.n (letterCrossStage4 idx st) (letterCrossStage6 idx st).opening)
  hVoutMask : setMask idx.S.graph.n rfc.toSetup.Vout = (letterCrossStage6 idx st).voutMask
  hEoutMask : setMask idx.S.graph.m rfc.toSetup.Eout = (letterCrossStage6 idx st).eoutMask
  hCoreVMask : setMask idx.S.graph.n G.sph.coreV = (letterCrossStage4 idx st).coreVTop
  hCoreEMask : setMask idx.S.graph.m G.sph.coreE = (letterCrossStage4 idx st).coreETop
  hHoleVMask : (letterCrossStage6 idx st).holeVMask =
    setMask idx.S.graph.n ((letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P
      ⟨idx.c, by wr_omega⟩ hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n)
      (fun _ => idx.gap) rfc.toSetup G).holeV 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
  hHoleEMask : (letterCrossStage6 idx st).holeEMask =
    setMask idx.S.graph.m ((letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P
      ⟨idx.c, by wr_omega⟩ hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n)
      (fun _ => idx.gap) rfc.toSetup G).holeE 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
  hCut : List.ofFn ((letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P
    ⟨idx.c, by wr_omega⟩ hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n)
    (fun _ => idx.gap) rfc.toSetup G).cut ⟨0, Nat.one_pos⟩) = (letterCrossStage6 idx st).cut
  hJoin : List.ofFn ((letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P
    ⟨idx.c, by wr_omega⟩ hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n)
    (fun _ => idx.gap) rfc.toSetup G).join ⟨0, Nat.one_pos⟩) = (letterCrossStage6 idx st).join
  hcyl :
    let d := letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P
      ⟨idx.c, by wr_omega⟩ hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n)
      (fun _ => idx.gap) rfc.toSetup G
    let ch := (d.l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA ⟨0, Nat.one_pos⟩).some.ch
    (letterCrossStage6 idx st).cyl' = encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c
      (d.childRay (hP := hP) (hmq := (by wr_omega : 0 + 3 * idx.n = 3 * idx.n)) ch)

end

private theorem letterCrossOut_of (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (hlink : IsRayLinkage idx.S idx.P
      (bandRayPairs (.letter .crosscap) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩))
      idx.L (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, by wr_omega⟩))
    (hgap : StrictMono idx.gap)
    (su : LetterCrossSetup idx.T idx.hR idx.arcChoice hn hs idx.hN hc_room
      (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩)
      (fun j => idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
      (fun j => idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
      Fin.elim0 (fun k => idx.P (idx.gap k)))
    (ch : su.Chords) (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (sp : LetterCrossSphereDet) (hst : LetterCrossHostDet) (hhst_hole : hst.holeIdx.1 = 0)
    (shd : LetterCrossSphereHostData su ch sp hst)
    (hpaste : LetterCrossPasteSpec cr rc2 (letterCrossRefineDet cr rc2) sp)
    (hlayers : LetterCrossLayersSpec idx.S.graph idx.n sp)
    (hvMask_bit : ∀ v < idx.S.graph.n, cr.vMask_g.getD v 0 = 0 ∨ cr.vMask_g.getD v 0 = 1)
    (hvMask_iff : ∀ v < idx.S.graph.n, cr.vMask_g.getD v 0 ≠ 0 ↔
      v ∈ (idx.T.innerSubgraph idx.arcChoice su.ext.rc.Γ_g).verts)
    (heMask_bit : ∀ e < idx.S.graph.m, cr.eMask_g.getD e 0 = 0 ∨ cr.eMask_g.getD e 0 = 1)
    (heMask_iff : ∀ e < idx.S.graph.m, cr.eMask_g.getD e 0 ≠ 0 ↔
      e ∈ (idx.T.innerSubgraph idx.arcChoice su.ext.rc.Γ_g).edges)
    (hZl_set : rc2.Zl.toFinset = su.Zs)
    (hrectV : ∀ v < idx.S.graph.n, rc2.rectVMask.getD v 0 ≠ 0 ↔
      v ∈ su.ext.rc.emb.vEmb '' su.prep.rect.V_rect)
    (hrectE : ∀ e < idx.S.graph.m, rc2.rectEMask.getD e 0 ≠ 0 ↔
      e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect)
    (hx1 : rc2.x1 = su.x1') (hxR : rc2.xR = su.xR')
    (hyR : rc2.yR = su.yR') (hy1 : rc2.y1 = su.y1')
    (hinL : rc2.inL = su.Ls) (hinR : rc2.inR = su.Rs)
    (hinG1 : sp.inG1 = su.prep.inG1) (hinG2 : sp.inG2 = su.prep.inG2) :
    let out := letterCrossOutDet idx cr rc2 sp
    ∃ (G : LetterCrossGiven hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩
        hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L (fun _ => idx.n) (fun _ => idx.gap) su)
      (hA : (letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P
        ⟨idx.c, by wr_omega⟩ hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n)
        (fun _ => idx.gap) su G).IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)),
      let d := letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P
        ⟨idx.c, by wr_omega⟩ hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n)
        (fun _ => idx.gap) su G
      let chC := (d.l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA ⟨0, Nat.one_pos⟩).some.ch
      hst.H = G.H.host ∧ hst.holeIdx.1 = G.H.hole.1 ∧
      G.sph.words = lpSphereWords (lcSphRec idx.n sp out.opening) ∧
      setMask idx.S.graph.n su.Vout = out.voutMask ∧
      setMask idx.S.graph.m su.Eout = out.eoutMask ∧
      setMask idx.S.graph.n G.sph.coreV = sp.coreVTop ∧
      setMask idx.S.graph.m G.sph.coreE = sp.coreETop ∧
      out.holeVMask = setMask idx.S.graph.n (d.holeV 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩) ∧
      out.holeEMask = setMask idx.S.graph.m (d.holeE 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩) ∧
      List.ofFn (d.cut ⟨0, Nat.one_pos⟩) = out.cut ∧
      List.ofFn (d.join ⟨0, Nat.one_pos⟩) = out.join ∧
      out.cyl' = encodeCylinder chC.T_c chC.hR_c chC.arcChoice_c chC.hN_c
        (d.childRay (hP := hP) (hmq := (by wr_omega : 0 + 3 * idx.n = 3 * idx.n)) chC) := by
  intro out
  rcases shd with ⟨X, sph, e, hM, hfOpen, hfOut, hfo, hft, hcells, hsphCells, hrefs,
    hfaceAs_len, hfaceAs, hfaceBs_len, hfaceBs, hchord, hD, hD_len, hD_det, hports, hΓ_len,
    hΓ, htop, -, -, -, -, -, -, H, hH_eq, hH_hole⟩
  -- 1. Build radial paths and `G0 : LetterCrossGiven`, then adjust diagonal chords to match
  -- `sp.sphChord`.
  obtain ⟨rays⟩ := letterCrossRaysData_of_ringIso hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P hP
    ⟨idx.c, by wr_omega⟩ hc_room (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩)
    (fun j => idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
    (fun j => idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
    (fun _ => idx.n) (fun _ => idx.gap) (fun _ => hgap)
    su ch X sph e hfo hft hcells hrefs hD hports
  let G0 : LetterCrossGiven hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc_room
      (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L (fun _ => idx.n) (fun _ => idx.gap) su :=
    LetterCrossGiven.ofRingIso (letterCrossEnclose_of_rail letterCrossRail) hn idx.T idx.hR
      idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩ hc_room
      (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L (fun _ => idx.n) (fun _ => idx.gap)
      su ch X sph e hfo hft hcells hrefs hD hports htop rays H
  let diag : Fin sph.cells.length → ℕ → Fin sph.M.F := fun k a =>
    if h : sp.sphChord k.1 a a < sph.M.F then ⟨sp.sphChord k.1 a a, h⟩ else (sph.refs k).chord a a
  let G := G0.withDiagChords diag
  let o₀ : Fin (BandKind.letter .crosscap).openings := ⟨0, Nat.one_pos⟩
  let d := letterCrossData_of_given hn idx.T idx.hR idx.arcChoice hs idx.hN idx.P ⟨idx.c, by wr_omega⟩
    hc_room (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) hlink (fun _ => idx.n) (fun _ => idx.gap) su G
  have hA : d.IsAssign 0 ∅ (fun _ => some o₀) :=
    ⟨by simp, fun o _ _ => by rw [show o = o₀ from Fin.ext (Nat.lt_one_iff.mp o.2)],
      fun _ _ _ _ _ => rfl⟩
  have hopening : out.opening = su.openPorts := by
    show bandOpeningDet rc2.xR rc2.y1 sp.inG1 rc2.inL.reverse ++
      bandOpeningDet rc2.x1 rc2.yR sp.inG2.reverse rc2.inR = su.openPorts
    rw [hxR, hy1, hinG1, hinL, hx1, hyR, hinG2, hinR]
    simp [bandOpeningDet, LetterCrossSetup.openPorts, List.append_assoc]
  -- 2. Sphere words with diagonal chords.
  have hWords : G.sph.words = lpSphereWords (lcSphRec idx.n sp out.opening) := by
    refine sph.withDiagChords_words_eq diag (lcSphRec idx.n sp out.opening) hM.symm hfOpen.symm
      hfOut.symm (hports.trans hopening.symm) hsphCells.symm
      (fun k => (hfaceAs k).symm) (fun k => (hfaceBs k).symm)
      (fun k a ha b hb hab => (hchord k a b ha hb hab).symm)
      (fun k a ha => by
        have hlt := lcSph_sphChord_diag_lt cr rc2 sp sph hpaste hsphCells hfaceAs hchord k ha
        simp only [diag, dite_eq_left hlt]; rfl)
      (fun i => (hD_det i).symm) (fun i => (hΓ i).symm) hD_len hΓ_len
  -- 3. `Vout`, `Eout`, `coreV`, `coreE`, `holeV`, `holeE` masks.
  have hZp : ∀ v ∈ su.openPorts, v ∉ su.Zs := fun v hv => by
    obtain ⟨_, _, _, _, _, hlab⟩ := sph.ports_app
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hports ▸ hv)
    exact G0.sph_Z.1 _ ⟨_, hlab ⟨i, hi⟩⟩
  have hVout : out.voutMask = setMask idx.S.graph.n su.Vout :=
    lcVoutMask_of su cr.vMask_g rc2.rectVMask rc2.Zl out.opening hvMask_bit hvMask_iff
      hZl_set hrectV hopening hZp
  have hEout : out.eoutMask = setMask idx.S.graph.m su.Eout :=
    lcEoutMask_of su cr.eMask_g rc2.rectEMask rc2.Zl heMask_bit heMask_iff hZl_set hrectE
  let mkSide (Γ_raw : List ℕ) : List ℕ :=
    if h : sp.fOpen < sp.A_sph.F then
      lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩ else []
  have hfOpen_lt : sp.fOpen < sp.A_sph.F := by rw [hM, hfOpen]; exact sph.fOpen.2
  have hmkSide : ∀ (i : Fin (3 * idx.n + 2)) (z : Fin sph.M.F),
      ((sp.Γ.map mkSide).getD i.1 []).getD z.1 0 = 1 ↔
        onChosenSide sph.M.toMap (sph.Γ i) sph.fOpen z := fun i z => by
    rw [List.getD_eq_getElem (sp.Γ.map mkSide) [] (by rw [List.length_map, hΓ_len]; exact i.2),
      List.getElem_map]
    have hΓi : sp.Γ[i.1]'(hΓ_len.symm ▸ i.2) = (sph.Γ i).map Fin.val := by
      rw [← List.getD_eq_getElem _ [] (hΓ_len.symm ▸ i.2)]; exact hΓ i
    simp only [mkSide, dite_eq_left hfOpen_lt, hΓi]
    exact sideMask_of_eq hM (sph.Γ i) sp.fOpen hfOpen_lt sph.fOpen hfOpen z
  have honCTop : ∀ z : Fin sph.M.F,
      sp.onCTop.getD z.1 0 = 1 ↔ sph.M.OnCycle (sph.Γ (BandSphere.top idx.n)) z := fun z => by
    rw [hlayers.2.2.1, show 3 * idx.n + 1 = (BandSphere.top idx.n).1 from rfl, hΓ (BandSphere.top idx.n)]
    exact onCycleMask_of_eq hM (sph.Γ (BandSphere.top idx.n)) z
  have hCoreV : sp.coreVTop = setMask idx.S.graph.n G.sph.coreV := by
    rw [hlayers.2.2.2.2.2.2.1]
    exact coreV_setMask_of_eq sph hM sp.sideTop sp.onCTop hsphCells sp.sphFaceAs
      (fun z => hlayers.2.1 ▸ hmkSide (BandSphere.top idx.n) z) honCTop hfaceAs
  have hCoreE : sp.coreETop = setMask idx.S.graph.m G.sph.coreE := by
    rw [hlayers.2.2.2.2.2.2.2, hlayers.2.2.2.2.2.1,
      List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, hsphCells]
    exact bandCoreEdgeMaskDet_eq_setMask sph ((sp.Γ.map mkSide).getD (3 * idx.n + 1) []) sp.sphFaceAs
      (hmkSide (BandSphere.top idx.n)) hfaceAs
  have hregV0 : ∀ v, v ∈ d.regV 0 ↔ v ∈ su.Vout := fun v => by
    constructor
    · rintro (hv | ⟨_, _, h0, _⟩)
      · exact hv
      · exact absurd h0 (Nat.not_lt_zero _)
    · exact Or.inl
  have hregE0 : ∀ e, e ∈ d.regE 0 ↔ e ∈ su.Eout := fun e => by
    constructor
    · rintro (he | ⟨_, _, h0, _⟩)
      · exact he
      · exact absurd h0 (Nat.not_lt_zero _)
    · exact Or.inl
  have hholeV_set : d.holeV 0 ∅ (fun _ => some o₀) o₀ = G.sph.coreV ∪ su.Vout := by
    ext v; unfold BandSphereData.holeV; simp only [Set.mem_ofPred_eq, Set.mem_union, hregV0,
      Finset.notMem_empty, not_false_eq_true, true_and]
    by_cases hv : v ∈ su.Vout
    · simp [hv]
    · simp [hv]; exact Iff.rfl
  have hholeE_set : d.holeE 0 ∅ (fun _ => some o₀) o₀ = G.sph.coreE ∪ su.Eout := by
    ext e; unfold BandSphereData.holeE; simp only [Set.mem_ofPred_eq, Set.mem_union, hregE0,
      Finset.notMem_empty, not_false_eq_true, true_and]
    by_cases he : e ∈ su.Eout
    · simp [he, he.1]
    · simp [he]; exact Iff.rfl
  have hHoleVMask : out.holeVMask = setMask idx.S.graph.n (d.holeV 0 ∅ (fun _ => some o₀) o₀) := by
    rw [hholeV_set]; exact orMasks_eq_setMask _ _ _ _ hCoreV hVout
  have hHoleEMask : out.holeEMask = setMask idx.S.graph.m (d.holeE 0 ∅ (fun _ => some o₀) o₀) := by
    rw [hholeE_set]; exact orMasks_eq_setMask _ _ _ _ hCoreE hEout
  -- 4. Cuts and joins.
  have hCut : List.ofFn (d.cut o₀) = out.cut := by
    apply List.ext_getElem (by simp [out, letterCrossOutDet])
    intro k h1 h2
    have hk : k < idx.n := by simpa using h1
    rw [List.getElem_ofFn, lcOutDet_cut_getElem idx cr rc2 sp hk h2, hopening, ← hports]
    exact (d.bandCutDet_eq o₀ ⟨k, hk⟩).symm
  have hJoin : List.ofFn (d.join o₀) = out.join := by
    apply List.ext_getElem (by simp [out, letterCrossOutDet])
    intro k h1 h2
    have hk : k < idx.n := by simpa using h1
    have hck : out.cut.getD k 0 = d.cut o₀ ⟨k, hk⟩ := by
      rw [← hCut, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
    have hDtop : sp.D.getD (3 * idx.n + 1) ⟨[], []⟩ = (d.sph o₀).D (BandSphere.top idx.n) :=
      hD_det (BandSphere.top idx.n)
    have htopLab : (lcFlagsFin sp.A_sph (sp.Γ.getD (3 * idx.n + 1) [])).map
        (fun z => sp.A_sph.labN z.1 - 1) = (d.sph o₀).topList := by
      rw [show 3 * idx.n + 1 = (BandSphere.top idx.n).1 from rfl, hΓ (BandSphere.top idx.n)]
      exact topList_labN_of_eq sph hM
    rw [List.getElem_ofFn, lcOutDet_join_getElem idx cr rc2 sp hk h2, hck, hDtop, htopLab]
    exact (d.bandJoinDet_eq o₀ ⟨k, hk⟩).symm
  -- 5. Child cylinder words via `BandSphereData.letterChildCylDet_tab_eq`.
  have hctrV_set : d.ctrV 0 ∅ (fun _ => some o₀) o₀ = su.Vout := by
    ext v; unfold BandSphereData.ctrV
    simp only [Set.mem_ofPred_eq, hregV0, Finset.notMem_empty, not_false_eq_true, true_and]
    refine ⟨fun h => h.1, fun hv => ⟨hv, fun k _ hvk => ?_⟩⟩
    exact d.Vout_meet o₀ v hv (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
  have hctrE_set : d.ctrE 0 ∅ (fun _ => some o₀) o₀ = su.Eout := by
    ext e; unfold BandSphereData.ctrE
    simp only [Set.mem_ofPred_eq, hregE0, Finset.notMem_empty, not_false_eq_true, true_and]
    refine ⟨fun h => h.1, fun he => ⟨he, ⟨he.1, trivial⟩, fun k _ hek =>
      d.cells_Eout o₀ _ (List.getElem_mem k.2) e hek he⟩⟩
  have hctrV_eq : ascCompactList idx.S.graph.n out.voutMask =
      setList idx.S.graph.n (d.ctrV 0 ∅ (fun _ => some o₀) o₀) := by
    rw [hctrV_set, hVout]
    exact ascCompactList_eq_setList fun v hv => setMask_getD_ne_zero _ hv
  have hctrE_eq : ascCompactList idx.S.graph.m out.eoutMask =
      setList idx.S.graph.m (d.ctrE 0 ∅ (fun _ => some o₀) o₀) := by
    rw [hctrE_set, hEout]
    exact ascCompactList_eq_setList fun e he => setMask_getD_ne_zero _ he
  have hhV : ∀ v < idx.S.graph.n,
      out.holeVMask.getD v 0 ≠ 0 ↔ v ∈ d.holeV 0 ∅ (fun _ => some o₀) o₀ := fun v hv => by
    rw [hHoleVMask]; exact setMask_getD_ne_zero _ hv
  have hhE : ∀ e < idx.S.graph.m,
      out.holeEMask.getD e 0 ≠ 0 ↔ e ∈ d.holeE 0 ∅ (fun _ => some o₀) o₀ := fun e he => by
    rw [hHoleEMask]; exact setMask_getD_ne_zero _ he
  have hcoreE_lvl : ∀ i : Fin (3 * idx.n), ∀ e < idx.S.graph.m,
      (sp.coreE.getD i.1 []).getD e 0 = 1 ↔
        ∃ k : Fin (d.sph o₀).cells.length, onChosenSide (d.sph o₀).M.toMap
          ((d.sph o₀).Γ ⟨i.1, by wr_omega⟩) (d.sph o₀).fOpen ((d.sph o₀).refs k).faceA ∧
          e ∈ (d.sph o₀).cells[k].edges := fun i e he => by
    rw [hlayers.2.2.2.2.2.1,
      List.getD_eq_getElem (List.map _ (List.range (3 * idx.n + 2))) [] (by simp; wr_omega),
      List.getElem_map, List.getElem_range, hsphCells]
    exact bandCoreEdgeMaskDet_level sph ⟨i.1, by wr_omega⟩
      ((sp.Γ.map mkSide).getD i.1 []) sp.sphFaceAs (hmkSide ⟨i.1, by wr_omega⟩) hfaceAs e he
  have hΓ_top_map : (lcFlagsFin sp.A_sph (sp.Γ.getD (3 * idx.n + 1) [])).map Fin.val =
      ((d.sph o₀).Γ (BandSphere.top idx.n)).map Fin.val := by
    have hΓt : sp.Γ.getD (3 * idx.n + 1) [] = (sph.Γ (BandSphere.top idx.n)).map Fin.val :=
      hΓ (BandSphere.top idx.n)
    rw [hΓt]
    have h : ∀ {M₁ M₂ : NodeMap} (hM' : M₁ = M₂) (γ : List (Fin M₂.F)),
        (lcFlagsFin M₁ (γ.map Fin.val)).map Fin.val = γ.map Fin.val := fun hM' γ => by
      subst hM'; rw [lcFlagsFin_map_val]
    exact h hM _
  have hP_c : (List.range idx.n).map (fun k =>
        if h : k < idx.n then
          pullPath (l107ChildVInv (ascCompactList idx.S.graph.n out.holeVMask))
            (l107ChildEInv (ascCompactList idx.S.graph.m out.holeEMask))
            ((idx.P (idx.gap ⟨k, h⟩)).subpath (out.join.getD k 0) (out.cut.getD k 0))
        else ⟨[], []⟩) =
      List.ofFn fun k : Fin idx.n =>
        pullPath (l107ChildVInv (ascCompactList idx.S.graph.n out.holeVMask))
          (l107ChildEInv (ascCompactList idx.S.graph.m out.holeEMask))
          ((idx.P (idx.gap k)).subpath (d.join o₀ k) (d.cut o₀ k)) := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    have hk : k < idx.n := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, dite_eq_left hk]
    have hck : out.cut.getD k 0 = d.cut o₀ ⟨k, hk⟩ := by
      rw [← hCut, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
    have hjk : out.join.getD k 0 = d.join o₀ ⟨k, hk⟩ := by
      rw [← hJoin, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
    rw [hck, hjk]
  have hcyl : out.cyl' =
      encodeCylinder (d.l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA o₀).some.ch.T_c
        (d.l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA o₀).some.ch.hR_c
        (d.l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA o₀).some.ch.arcChoice_c
        (d.l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA o₀).some.ch.hN_c
        (d.childRay (hP := hP) (hmq := (by wr_omega : 0 + 3 * idx.n = 3 * idx.n))
          (d.l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA o₀).some.ch) := by
    exact d.letterChildCylDet_tab_eq hP (by wr_omega) hA o₀ rfl hM.symm hΓ_top_map hfOpen
      hsphCells hfaceAs hfaceBs
      (fun k a ha b hb hab => by
        change sp.sphChord k.1 a b = (((sph.refs k).withDiag (diag k)).chord a b).1
        simp only [CellRefinement.withDiag, ite_eq_right hab]
        exact hchord k a b ha hb hab)
      (fun i => hD_det ⟨i.1, by wr_omega⟩) hcoreE_lvl hhV hhE (hopening.trans hports.symm)
      hctrV_eq hctrE_eq hP_c rfl rfl rfl (fun _ => rfl) _
  exact ⟨G, hA, hH_eq.symm, hhst_hole.trans hH_hole.symm, hWords, hVout.symm, hEout.symm,
    hCoreV.symm, hCoreE.symm, hHoleVMask, hHoleEMask, hCut, hJoin, hcyl⟩

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet

public section

/-- **Stage 6 certification (`letterCrossOut_cert`):** builds `G : LetterCrossGiven ...` on the
diagonal-chord-adjusted sphere and certifies `voutMask`, `eoutMask`, `coreVTop`, `coreETop`,
`holeVMask`, `holeEMask`, `cut`, `join`, `sph.words`, and `cyl'` for
`ch := (d.l107ChildOf hmq hA 0).some.ch`. -/
theorem letterCrossOut_cert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (hlink : IsRayLinkage idx.S idx.P
      (bandRayPairs (.letter .crosscap) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩))
      idx.L (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, by wr_omega⟩))
    (hgap : StrictMono idx.gap)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc)
    (cycC : LetterCrossCyclesCert idx hn hs hc_room hK cc st sc rc rfc)
    (chc : LetterCrossChordsCert idx hn hs hc_room hK cc st sc rc rfc)
    (shd : LetterCrossSphereHostData rfc.toSetup chc.ch (letterCrossStage4 idx st)
      (letterCrossStage5 idx st)) :
    Nonempty (LetterCrossOutCert idx hn hs hc_room hP hK hlink cc st sc rc rfc) := by
  obtain ⟨G, hA, hHost, hHole, hWords, hVout, hEout, hCoreV, hCoreE, hHoleV, hHoleE, hCut, hJoin,
    hcyl⟩ :=
    letterCrossOut_of idx hn hs hc_room hP hK hlink hgap rfc.toSetup chc.ch
      (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossStage4 idx st) (letterCrossStage5 idx st)
      (lcHostDet_holeIdx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))
        (letterCrossStage4 idx st)) shd
      (letterCrossSphereDet_paste_unpack idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)))
      (letterCrossSphereDet_layers_unpack idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)))
      (fun v hv => lcCropDet_vMask_bit idx hv)
      (fun v hv => by
        change (letterCrossCropDet idx).vMask_g.getD v 0 ≠ 0 ↔
          v ∈ (idx.T.innerSubgraph idx.arcChoice sc.ext.rc.Γ_g).verts
        rw [sc.hrc]; exact cc.hvMask_iff v hv)
      (fun e he => lcCropDet_eMask_bit idx he)
      (fun e he => by
        change (letterCrossCropDet idx).eMask_g.getD e 0 ≠ 0 ↔
          e ∈ (idx.T.innerSubgraph idx.arcChoice sc.ext.rc.Γ_g).edges
        rw [sc.hrc]; exact cc.heMask_iff e he)
      (by
        change (letterCrossRectDet idx (letterCrossCropDet idx) st).Zl.toFinset =
          sc.ext.Z_g.image sc.ext.rc.emb.vEmb
        rw [sc.hZl_set, sc.hrc])
      rc.hrectVMask_iff rc.hrectEMask_iff
      rc.hx1 rc.hxR rc.hyR rc.hy1 rc.hinL rc.hinR cycC.hinG1 cycC.hinG2
  exact ⟨⟨G, hHost, hHole, hA, hWords, hVout, hEout, hCoreV, hCoreE, hHoleV, hHoleE, hCut, hJoin,
    hcyl⟩⟩

end

end MinorDecomp
