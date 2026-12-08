/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertSetup
public import MinorDecomp.Nest.BandAlgoLetterCrossCertRectPre
public import MinorDecomp.Nest.BandAlgoStripRectCert
import MinorDecomp.Wram.FastArithHook

/-!
# The rectangle of each strip of a handle band, from the program

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* cuts each strip to a rectangle. The program computes the
rectangle of a strip with `letterStripRectDet`. It runs the steps of the kind-free `stripRectDet` in
the strip society, and then moves the result to `G` by the tables `keptV`, `keptE` of the restricted
graph. `stripRectDet_cert` says that `stripRectDet` is a rectangle of the strip. So the program's
rectangle is the lift of a rectangle of the strip of the run.

* `letterStripRectDet_eq_lift` (any kind): the rectangle of `letterStripRectDet` is that of
  `stripRectDet`, moved by `keptV` and `keptE`.
* `letterHandleRect_of_hit` (handle): for each family there is a rectangle `rect` of the strip of
  the run whose lift (`rectMapLift`, `liftRectCells`) is the rectangle of the program. The tables
  `keptV`, `keptE` agree with the embedding of the run on the vertices and edges of `S_g`
  (`LetterHandleRunHit.hkeptV`, `hkeptE`), and every label, cell and side of `rect` lies in the
  strip, so in `S_g`.
* `lhRectOfHit` names these rectangles.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-! ## 1. The program's rectangle is the moved rectangle of `stripRectDet` -/

attribute [local irreducible] NodeMap.rimFold stripTracedMapDet findRimCornersDet
  stripRenumberedSociety in
/-- **The program's rectangle of a strip is the rectangle of `stripRectDet`, moved to `G`.** The
program runs the steps of `stripRectDet` on the strip society with the paths `1` and `8n - 2`,
and moves the labels, cells and sides by the tables `keptV`, `keptE` of the restricted graph. When a
step of `stripRectDet` fails, both return the drawing of the strip, and the program moves its labels
in the same way. -/
theorem letterStripRectDet_eq_lift (n : ℕ) (G : Graph) (Sg : Society) (keptV keptE : List ℕ)
    (P_crop : Transaction) (M_Z : List ℕ) (sp : LetterStripPart) (YQd : List ℕ) :
    let D := letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd
    let out := stripRectDet Sg.graph sp.M_V sp.M_E sp.XQ YQd sp.R_st
      (D.rails_g.getD 1 ⟨[], []⟩) (D.rails_g.getD (8 * n - 2) ⟨[], []⟩)
    D.M_rect = relabelNodeMap out.M_rect (fun u => keptV.getD u 0) ∧ D.f_rect = out.f_rect ∧
      D.rectCells = out.rectCells.map
        (liftCell (fun u => keptV.getD u 0) (fun i => keptE.getD i 0)) ∧
      D.inX = out.inX.map (fun u => keptV.getD u 0) ∧
      D.inY = out.inY.map (fun u => keptV.getD u 0) ∧
      D.inR = out.inR.map (fun u => keptV.getD u 0) ∧
      D.inL = out.inL.map (fun u => keptV.getD u 0) := by
  intro D out
  have hrg : D.rails_g = _ :=
    letterStripRectDet_rails_g_raw n G Sg keptV keptE P_crop M_Z sp YQd
  simp only [out, hrg]
  simp only [D, letterStripRectDet, stripRectDet]
  split_ifs
  -- The first two cases are the main case, with either value of the dummy face.
  · dsimp only
    exact ⟨(lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).1,
      (lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).2.1,
      (lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).2.2.1, rfl, rfl,
      (lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).2.2.2.2.2.1,
      (lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).2.2.2.2.2.2⟩
  · dsimp only
    exact ⟨(lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).1,
      (lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).2.1,
      (lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).2.2.1, rfl, rfl,
      (lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).2.2.2.2.2.1,
      (lcRectPeelStage_eq_lift (liftV := fun u => keptV.getD u 0)
        (liftE := fun i => keptE.getD i 0)
        (embV := fun u => (subOrigV Sg.graph.n (markPred sp.M_V)).getD u 0)
        (embE := fun i => (maskOrigE Sg.graph sp.M_E).getD i 0) ..).2.2.2.2.2.2⟩
  all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> rfl)

/-- The corners of the program's rectangle are the ends of the moved paths `1` and `8n - 2`. -/
theorem letterStripRectDet_corners (n : ℕ) (G : Graph) (Sg : Society) (keptV keptE : List ℕ)
    (P_crop : Transaction) (M_Z : List ℕ) (sp : LetterStripPart) (YQd : List ℕ) :
    let D := letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd
    D.x1 = (D.rails_S.getD 1 ⟨[], []⟩).first ∧
      D.xR = (D.rails_S.getD (8 * n - 2) ⟨[], []⟩).first ∧
      D.yR = (D.rails_S.getD (8 * n - 2) ⟨[], []⟩).last ∧ D.y1 = (D.rails_S.getD 1 ⟨[], []⟩).last := by
  intro D
  simp only [D, letterStripRectDet]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The first entry of a list moved by `f`. -/
private theorem headD_map_of_ne_nil {l : List ℕ} (h : l ≠ []) (f : ℕ → ℕ) :
    (l.map f).headD 0 = f (l.headD 0) := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a l => rfl

/-- The last entry of a list moved by `f`. -/
private theorem getLastD_map_of_ne_nil {l : List ℕ} (h : l ≠ []) (f : ℕ → ℕ) :
    (l.map f).getLastD 0 = f (l.getLastD 0) := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map,
    List.getLast?_eq_some_getLast h]
  rfl

private theorem headD_mem_of_ne_nil {l : List ℕ} (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a l => exact List.mem_cons_self ..

private theorem getLastD_mem_of_ne_nil {l : List ℕ} (h : l ≠ []) : l.getLastD 0 ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some]
  exact List.getLast_mem h

end

/-! ## 2. The rectangles of a handle band -/

public section

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}

/-- Path `k` of family `φ` of the program, in `S_g`, is path `k` of the strip of the run. -/
theorem lhRailG_eq (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) (k : Fin (8 * idx.n)) :
    (letterHandleRectDet idx (letterHandleCropDet idx) st φ).rails_g.getD k.1 ⟨[], []⟩ =
      (run.st φ).rails k := by
  unfold letterHandleRectDet
  rw [letterStripRectDet_rails_g, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range, hrun.hS_g, hrun.hrails φ k]

/-- Path `k` of family `φ` of the program, in `G`, is path `k` of the strip of the run with its
vertices moved by `keptV` and its edges by `keptE`. -/
theorem lhRailS_eq (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) (k : Fin (8 * idx.n)) :
    (letterHandleRectDet idx (letterHandleCropDet idx) st φ).rails_S.getD k.1 ⟨[], []⟩ =
      ⟨((run.st φ).rails k).verts.map fun u => (letterHandleCropDet idx).ring.keptV.getD u 0,
        ((run.st φ).rails k).edges.map fun e => (letterHandleCropDet idx).ring.keptE.getD e 0⟩ := by
  rw [← lhRailG_eq hrun φ k]
  unfold letterHandleRectDet
  rw [letterStripRectDet_rails_S, letterStripRectDet_rails_g, List.map_map,
    List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_map]
  rfl

/-- A vertex of the strip of the run is a vertex of `S_g`, where `keptV` is the embedding of the
run. -/
private theorem lh_keptV_of_V (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) {v : ℕ}
    (hv : v ∈ (run.st φ).V_st) :
    (letterHandleCropDet idx).ring.keptV.getD v 0 = run.rc.emb.vEmb v :=
  hrun.hkeptV v ((run.st φ).hV_sub hv).1

/-- **The rectangle of family `φ` of the program is the lift of a rectangle of the strip of the
run.** `stripRectDet_cert` gives a rectangle `rect` of the strip whose map, outer face,
cells, corners and sides are those of `stripRectDet` (`letterStripRectDet_eq_lift`). The labels
and the cell vertices of `rect` are vertices of the strip, its cell edges are edges of `S_g`, and
its corners and sides lie on the paths and boundaries of the strip. There the tables `keptV`,
`keptE` are the embedding of the run. -/
theorem letterHandleRect_of_hit (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) :
    ∃ rect : RetainedRectData run.rc.S_g run.Z_g (8 * idx.n) (bandStep_8n_ge4 H.hn) (run.st φ),
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).M_rect = rectMapLift run.rc rect ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).f_rect = rect.f_rect.1 ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).rectCells =
        liftRectCells run.rc rect ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).inX =
        rect.inX.map run.rc.emb.vEmb ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).inY =
        rect.inY.map run.rc.emb.vEmb ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).inR =
        rect.inR.map run.rc.emb.vEmb ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).inL =
        rect.inL.map run.rc.emb.vEmb ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).x1 = run.rc.emb.vEmb rect.x1 ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).xR = run.rc.emb.vEmb rect.xR ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).yR = run.rc.emb.vEmb rect.yR ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).y1 = run.rc.emb.vEmb rect.y1 := by
  have h4 := bandStep_8n_ge4 H.hn
  wr_set stφ := run.st φ with hstφ
  wr_set LS := letterHandleRectDet idx (letterHandleCropDet idx) st φ with hLS
  have hX := hrun.hX' φ
  have hY := hrun.hY' φ
  have hE' : ∀ e, e ∈ stφ.E_st ↔
      e < run.rc.S_g.graph.m ∧ (st.part φ).M_E.getD e 0 ≠ 0 := by
    intro e
    rw [hstφ, hrun.hE φ]
    rfl
  have hRs : (st.part φ).R_st.IsRendition (stripRenumberedSociety run.rc.S_g.graph
      (st.part φ).M_V (st.part φ).M_E stφ.X' stφ.Y') := by
    rw [hX, hY]
    exact hrun.hsub φ
  obtain ⟨rect, hM, hf, hcells, -, -, -, -, hinX, hinY, hinR, hinL, -, -⟩ :=
    stripRectDet_cert run.rc.hS_g h4 stφ (run.hst_paths φ) (run.hst_proper φ)
      (run.hst_disj φ) (hrun.hV φ) hE' hRs (hrun.hsub_ord φ)
  refine ⟨rect, ?_⟩
  wr_set vE : ℕ → ℕ := fun u => (letterHandleCropDet idx).ring.keptV.getD u 0 with hvE
  wr_set eE : ℕ → ℕ := fun i => (letterHandleCropDet idx).ring.keptE.getD i 0 with heE
  wr_set out' := stripRectDet (letterHandleCropDet idx).ring.S_g.graph (st.part φ).M_V
    (st.part φ).M_E (st.part φ).XQ (st.part φ).YQ (st.part φ).R_st
    (LS.rails_g.getD 1 ⟨[], []⟩) (LS.rails_g.getD (8 * idx.n - 2) ⟨[], []⟩) with hout'
  obtain ⟨eM, ef, ecells, eX, eY, eR, eL⟩ : LS.M_rect = relabelNodeMap out'.M_rect vE ∧
      LS.f_rect = out'.f_rect ∧ LS.rectCells = out'.rectCells.map (liftCell vE eE) ∧
      LS.inX = out'.inX.map vE ∧ LS.inY = out'.inY.map vE ∧ LS.inR = out'.inR.map vE ∧
      LS.inL = out'.inL.map vE :=
    letterStripRectDet_eq_lift idx.n idx.S.graph (letterHandleCropDet idx).ring.S_g
      (letterHandleCropDet idx).ring.keptV (letterHandleCropDet idx).ring.keptE
      ((letterHandleCropDet idx).P_crop φ) st.M_Z (st.part φ) (st.part φ).YQ
  obtain ⟨c1, c2, c3, c4⟩ : LS.x1 = (LS.rails_S.getD 1 ⟨[], []⟩).first ∧
      LS.xR = (LS.rails_S.getD (8 * idx.n - 2) ⟨[], []⟩).first ∧
      LS.yR = (LS.rails_S.getD (8 * idx.n - 2) ⟨[], []⟩).last ∧
      LS.y1 = (LS.rails_S.getD 1 ⟨[], []⟩).last :=
    letterStripRectDet_corners idx.n idx.S.graph (letterHandleCropDet idx).ring.S_g
      (letterHandleCropDet idx).ring.keptV (letterHandleCropDet idx).ring.keptE
      ((letterHandleCropDet idx).P_crop φ) st.M_Z (st.part φ) (st.part φ).YQ
  have e1 : LS.rails_g.getD 1 ⟨[], []⟩ = stφ.rails ⟨1, by wr_omega⟩ :=
    lhRailG_eq hrun φ ⟨1, by wr_omega⟩
  have e2 : LS.rails_g.getD (8 * idx.n - 2) ⟨[], []⟩ = stφ.rails ⟨8 * idx.n - 2, by wr_omega⟩ :=
    lhRailG_eq hrun φ ⟨8 * idx.n - 2, by wr_omega⟩
  have hout : out' = stripRectDet run.rc.S_g.graph (st.part φ).M_V (st.part φ).M_E stφ.X'
      stφ.Y' (st.part φ).R_st (stφ.rails ⟨1, by wr_omega⟩) (stφ.rails ⟨8 * idx.n - 2, by wr_omega⟩) := by
    rw [hout', e1, e2, hrun.hS_g, hX, hY]
  rw [hout] at eM ef ecells eX eY eR eL
  rw [← hM] at eM
  rw [← hf] at ef
  rw [← hcells] at ecells
  rw [← hinX] at eX
  rw [← hinY] at eY
  rw [← hinR] at eR
  rw [← hinL] at eL
  -- Every vertex below is a vertex of the strip, where `keptV` is the embedding of the run.
  have hV : ∀ {v : ℕ}, v ∈ stφ.V_st → vE v = run.rc.emb.vEmb v :=
    fun hv => lh_keptV_of_V hrun φ hv
  have hrV : ∀ (k : Fin (8 * idx.n)), ∀ v ∈ (stφ.rails k).verts, vE v = run.rc.emb.vEmb v :=
    fun k v hv => hV (stφ.hrails_V k v hv)
  have hinner : ∀ (k : Fin (8 * idx.n)), ∀ v ∈ (stφ.rails k).inner, v ∈ (stφ.rails k).verts :=
    fun k v hv => List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
  have hcorner : ∀ k : Fin (8 * idx.n),
      (LS.rails_S.getD k.1 ⟨[], []⟩).first = run.rc.emb.vEmb (stφ.rails k).first ∧
      (LS.rails_S.getD k.1 ⟨[], []⟩).last = run.rc.emb.vEmb (stφ.rails k).last := by
    intro k
    have hne := (run.hst_paths φ k).1
    have hS : LS.rails_S.getD k.1 ⟨[], []⟩ =
        ⟨(stφ.rails k).verts.map vE, (stφ.rails k).edges.map eE⟩ := lhRailS_eq hrun φ k
    rw [hS]
    refine ⟨?_, ?_⟩
    · simp only [Path.first]
      rw [headD_map_of_ne_nil hne]
      exact hrV k _ (headD_mem_of_ne_nil hne)
    · simp only [Path.last]
      rw [getLastD_map_of_ne_nil hne]
      exact hrV k _ (getLastD_mem_of_ne_nil hne)
  refine ⟨?_, ef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eM]
    simp only [relabelNodeMap, rectMapLift]
    congr 1
    funext z
    cases hz : rect.M_rect.lab z with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      exact congrArg some (hV (rect.hV_sub_st (rect.hnodes_sub v ⟨z, hz⟩)))
  · rw [ecells]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨-, hpv, hvV, -⟩ := rect.hcells_props c hc
    simp only [liftCell]
    congr 1
    · exact List.map_congr_left fun v hv => hV (rect.hV_sub_st (hvV v (hpv v hv)))
    · exact List.map_congr_left fun v hv => hV (rect.hV_sub_st (hvV v hv))
    · refine List.map_congr_left fun e he => ?_
      obtain ⟨hlt, -⟩ := rect.hcells_edges c hc e he
      exact hrun.hkeptE e hlt
  · rw [eX]
    exact List.map_congr_left fun v hv => hV (stφ.hsites_in v (Or.inl (rect.hX_sub v hv)))
  · rw [eY]
    exact List.map_congr_left fun v hv => hV (stφ.hsites_in v (Or.inr (rect.hY_sub v hv)))
  · rw [eR]
    exact List.map_congr_left fun v hv => hrV _ v (hinner _ v (rect.hR_sub v hv))
  · rw [eL]
    exact List.map_congr_left fun v hv => hrV _ v (hinner _ v (rect.hL_sub v hv))
  · rw [c1, rect.hx1]; exact (hcorner ⟨1, by wr_omega⟩).1
  · rw [c2, rect.hxR]; exact (hcorner ⟨8 * idx.n - 2, by wr_omega⟩).1
  · rw [c3, rect.hyR]; exact (hcorner ⟨8 * idx.n - 2, by wr_omega⟩).2
  · rw [c4, rect.hy1]; exact (hcorner ⟨1, by wr_omega⟩).2

/-- The rectangles of the strips of the run that the program computes
(`letterHandleRect_of_hit`). -/
noncomputable def lhRectOfHit (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) :
    RetainedRectData run.rc.S_g run.Z_g (8 * idx.n) (bandStep_8n_ge4 H.hn) (run.st φ) :=
  (letterHandleRect_of_hit hrun φ).choose

/-- The facts of `letterHandleRect_of_hit` for the rectangles `lhRectOfHit`. -/
theorem lhRectOfHit_spec (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) :
    (letterHandleRectDet idx (letterHandleCropDet idx) st φ).M_rect =
        rectMapLift run.rc (lhRectOfHit hrun φ) ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).f_rect =
        (lhRectOfHit hrun φ).f_rect.1 ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).rectCells =
        liftRectCells run.rc (lhRectOfHit hrun φ) ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).inX =
        (lhRectOfHit hrun φ).inX.map run.rc.emb.vEmb ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).inY =
        (lhRectOfHit hrun φ).inY.map run.rc.emb.vEmb ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).inR =
        (lhRectOfHit hrun φ).inR.map run.rc.emb.vEmb ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).inL =
        (lhRectOfHit hrun φ).inL.map run.rc.emb.vEmb ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).x1 =
        run.rc.emb.vEmb (lhRectOfHit hrun φ).x1 ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).xR =
        run.rc.emb.vEmb (lhRectOfHit hrun φ).xR ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).yR =
        run.rc.emb.vEmb (lhRectOfHit hrun φ).yR ∧
      (letterHandleRectDet idx (letterHandleCropDet idx) st φ).y1 =
        run.rc.emb.vEmb (lhRectOfHit hrun φ).y1 :=
  (letterHandleRect_of_hit hrun φ).choose_spec

end

end MinorDecomp
