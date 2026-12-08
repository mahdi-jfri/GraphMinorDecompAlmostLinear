/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertCycles
public import MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The level cycles of the handle program are those of the mathematics

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* draws the level cycles of a handle from the middles of four
paths and four arcs of a cycle (`LetterHandleCycles`). The letter program computes them in
`letterHandleSphereDet`, level by level (`lhLevelCycleDet`), from its own radial paths, restriction
indices and paths. Here we show that the program computes the level cycles of the mathematics.

1. *Any level cycles* (`LetterHandleCycles.levelArcsDet_eq`, `LetterHandleCycles.levelCycleDet_eq`).
   If the radial paths, the restriction indices and the paths given to the program agree with those
   of the level cycles `cyc` at every path, the program computes the arcs and the cycles of `cyc`.
   This follows from the file `BandAlgoLetterHandleCertCycles`.
2. *The paths of the rectangle program* (`letterStripRectDet_rails_g`, `letterStripRectDet_selAll`,
   `letterStripRectDet_rails_S`). The program reads path `k` of a strip as path `k` of the strip
   program turned to start on the boundary `XQ` (`stripRail`). It selects the cut path whose start
   is the start of the path, and it moves the path to `G` by the tables of the restricted graph.
3. *The handle* (`letterHandleSphereDet_D`). For the run read from the programs
   (`LetterHandleRunHit`), the radial paths, restriction indices and paths of the program are those
   of the run, so the program computes the level cycles of any `cyc` built on the run.
-/

namespace MinorDecomp

open MinorDecomp.Wall MinorDecomp.Wram

public section

/-! ## 1. Any level cycles -/

namespace LetterHandleCycles

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s n : ℕ} {hn : 10 ≤ n} {C : Fin s → Cycle}
  {hN : T.IsNest hR C} {g : Fin s} {hg_room : g.1 + 3 * n + 3 < s}
  {rc : RingCropData T hR arcChoice hN g} {radX radY : Fin 2 → Fin (8 * n) → Path}
  {bx by_ : Fin 2 → Fin (8 * n) → ℕ} {hbx : ∀ φ k, bx φ k + 1 < (radX φ k).verts.length}
  {hby : ∀ φ k, by_ φ k + 1 < (radY φ k).verts.length} {rail : Fin 2 → Fin (8 * n) → Path}
  {E_rect : Fin 2 → Set ℕ} {gG : ℕ} {radG : Fin gG → Path}
  (cyc : LetterHandleCycles T hR arcChoice hn hN hg_room rc radX radY bx by_ hbx hby
    rail E_rect radG)
  {radXP radYP : Fin 2 → ℕ → Path} {bxP byP : Fin 2 → ℕ → ℕ} {railP : Fin 2 → ℕ → Path}

/-- **The program finds the four arcs of `cyc`** at level `i`, when its radial paths `radXP`,
`radYP` are those of `cyc` at every path. The contacts are those of `cyc` (`ax_eq`, `ay_eq`), and
then the arcs are (`arc1_eq`, …, `arc4_eq`). -/
theorem levelArcsDet_eq (hXorth : ∀ φ k (r : Fin s), IsOrthogonalToCycle (radX φ k) (C r))
    (hXlen : ∀ φ k, (radX φ k).edges.length + 1 = (radX φ k).verts.length)
    (hYorth : ∀ φ k (r : Fin s), IsOrthogonalToCycle (radY φ k) (C r))
    (hYlen : ∀ φ k, (radY φ k).edges.length + 1 = (radY φ k).verts.length)
    (hX : ∀ φ (k : Fin (8 * n)), radXP φ k.1 = radX φ k)
    (hY : ∀ φ (k : Fin (8 * n)), radYP φ k.1 = radY φ k) (i : Fin (3 * n + 3)) :
    lhLevelArcsDet S.graph.n n radXP radYP (C (letterLevelRing hg_room i)) i.1 =
      (cyc.arc1 i, cyc.arc2 i, cyc.arc3 i, cyc.arc4 i) := by
  have hcX : ∀ φ (k : Fin (8 * n)),
      lhContactDet S.graph.n (C (letterLevelRing hg_room i)) (radXP φ k.1) = cyc.cX i φ k := by
    intro φ k
    rw [lhContactDet, hX, ax_eq cyc hXorth hXlen]
  have hcY : ∀ φ (k : Fin (8 * n)),
      lhContactDet S.graph.n (C (letterLevelRing hg_room i)) (radYP φ k.1) = cyc.cY i φ k := by
    intro φ k
    rw [lhContactDet, hY, ay_eq cyc hYorth hYlen]
  have hXa : ∀ φ, lhContactDet S.graph.n (C (letterLevelRing hg_room i)) (radXP φ (2 + i.1)) =
      cyc.cX i φ (letterRailA hn i) := fun φ => hcX φ (letterRailA hn i)
  have hXb : ∀ φ, lhContactDet S.graph.n (C (letterLevelRing hg_room i))
      (radXP φ (8 * n - 3 - i.1)) = cyc.cX i φ (letterRailB hn i) :=
    fun φ => hcX φ (letterRailB hn i)
  have hYa : ∀ φ, lhContactDet S.graph.n (C (letterLevelRing hg_room i)) (radYP φ (2 + i.1)) =
      cyc.cY i φ (letterRailA hn i) := fun φ => hcY φ (letterRailA hn i)
  have hYb : ∀ φ, lhContactDet S.graph.n (C (letterLevelRing hg_room i))
      (radYP φ (8 * n - 3 - i.1)) = cyc.cY i φ (letterRailB hn i) :=
    fun φ => hcY φ (letterRailB hn i)
  simp only [lhLevelArcsDet, hXa, hXb, hYa, hYb, Prod.mk.injEq]
  exact ⟨arc1_eq cyc i, arc2_eq cyc i, arc3_eq cyc i, arc4_eq cyc i⟩

/-- **The program glues the level cycle of `cyc`** at level `i`, when its radial paths, restriction
indices and paths are those of `cyc` at every path. The middles are those of `cyc`, since the
contacts are (`ax_eq`, `ay_eq`). The arcs are those of `cyc` (`levelArcsDet_eq`), and the program
glues the same eight parts (`D_eq`). -/
theorem levelCycleDet_eq (hXorth : ∀ φ k (r : Fin s), IsOrthogonalToCycle (radX φ k) (C r))
    (hXlen : ∀ φ k, (radX φ k).edges.length + 1 = (radX φ k).verts.length)
    (hYorth : ∀ φ k (r : Fin s), IsOrthogonalToCycle (radY φ k) (C r))
    (hYlen : ∀ φ k, (radY φ k).edges.length + 1 = (radY φ k).verts.length)
    (hX : ∀ φ (k : Fin (8 * n)), radXP φ k.1 = radX φ k)
    (hY : ∀ φ (k : Fin (8 * n)), radYP φ k.1 = radY φ k)
    (hbxP : ∀ φ (k : Fin (8 * n)), bxP φ k.1 = bx φ k)
    (hbyP : ∀ φ (k : Fin (8 * n)), byP φ k.1 = by_ φ k)
    (hrailP : ∀ φ (k : Fin (8 * n)), railP φ k.1 = rail φ k) (i : Fin (3 * n + 3)) :
    lhLevelCycleDet S.graph.n n radXP radYP bxP byP railP (C (letterLevelRing hg_room i)) i.1 =
      cyc.D i := by
  have hmid : ∀ φ (k : Fin (8 * n)),
      lhLevelMidDet S.graph.n (C (letterLevelRing hg_room i)) radXP radYP bxP byP railP φ k.1 =
        lcMidPath (radX φ k) (cyc.ax i φ k) (bx φ k) (rail φ k) (radY φ k) (cyc.ay i φ k)
          (by_ φ k) := by
    intro φ k
    rw [lhLevelMidDet, hX, hY, hbxP, hbyP, hrailP, ax_eq cyc hXorth hXlen, ay_eq cyc hYorth hYlen]
  have hma : ∀ φ,
      lhLevelMidDet S.graph.n (C (letterLevelRing hg_room i)) radXP radYP bxP byP railP φ
        (2 + i.1) =
      lcMidPath (radX φ (letterRailA hn i)) (cyc.ax i φ (letterRailA hn i))
        (bx φ (letterRailA hn i)) (rail φ (letterRailA hn i)) (radY φ (letterRailA hn i))
        (cyc.ay i φ (letterRailA hn i)) (by_ φ (letterRailA hn i)) :=
    fun φ => hmid φ (letterRailA hn i)
  have hmb : ∀ φ,
      lhLevelMidDet S.graph.n (C (letterLevelRing hg_room i)) radXP radYP bxP byP railP φ
        (8 * n - 3 - i.1) =
      lcMidPath (radX φ (letterRailB hn i)) (cyc.ax i φ (letterRailB hn i))
        (bx φ (letterRailB hn i)) (rail φ (letterRailB hn i)) (radY φ (letterRailB hn i))
        (cyc.ay i φ (letterRailB hn i)) (by_ φ (letterRailB hn i)) :=
    fun φ => hmid φ (letterRailB hn i)
  refine Eq.trans ?_ (D_eq cyc i)
  simp only [lhLevelCycleDet, levelArcsDet_eq cyc hXorth hXlen hYorth hYlen hX hY i, hma, hmb]

end LetterHandleCycles

/-! ## 2. The paths of the rectangle program -/

section Rect

variable (n : ℕ) (G : Graph) (Sg : Society) (keptV keptE : List ℕ) (P_crop : Transaction)
  (M_Z : List ℕ) (sp : LetterStripPart) (YQd : List ℕ)

/-- The paths of the rectangle program, as it writes them. -/
theorem letterStripRectDet_rails_g_raw :
    let Z := (Finset.range Sg.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let orientRail (P : Path) : Path :=
      let P_fix : Path :=
        ⟨P.verts, P.edges.map fun e => (delEdgeOrig Sg.graph Z).getD (delEdgeNewId Sg.graph Z e) 0⟩
      if P_fix.first ∈ sp.XQ then P_fix else P_fix.reverse
    (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).rails_g =
      (List.range (8 * n)).map fun k => orientRail (sp.Q_orig.paths.getD k ⟨[], []⟩) := by
  intro Z orientRail
  simp only [letterStripRectDet]
  split_ifs <;> rfl

/-- **The paths of the rectangle program**: path `k` is path `k` of the strip program, turned to
start on the boundary `XQ` (`stripRail`). The program fixes the edges of the path by `delEdgeOrig`
before it turns the path, and `stripRail` does so after, which gives the same path. -/
theorem letterStripRectDet_rails_g :
    (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).rails_g =
      (List.range (8 * n)).map fun k => stripRail Sg.graph (stripZ Sg M_Z)
        (canonicalLiftTx Sg.graph (stripZ Sg M_Z) sp.Q_orig) sp.XQ k := by
  rw [letterStripRectDet_rails_g_raw]
  refine List.map_congr_left fun k _ => ?_
  have hget : ((sp.Q_orig.paths.map (canonicalLiftPath Sg.graph (stripZ Sg M_Z))).getD k
      ⟨[], []⟩) = canonicalLiftPath Sg.graph (stripZ Sg M_Z) (sp.Q_orig.paths.getD k ⟨[], []⟩) :=
    List.getD_map sp.Q_orig.paths ⟨[], []⟩ (canonicalLiftPath Sg.graph (stripZ Sg M_Z))
  simp only [stripRail, canonicalLiftTx, hget]
  generalize sp.Q_orig.paths.getD k ⟨[], []⟩ = P
  split_ifs with h1 h2 h2
  · simp only [canonicalLiftPath, List.map_map, Function.comp_def]
  · exact (h2 h1).elim
  · exact (h1 h2).elim
  · simp only [canonicalLiftPath, Path.reverse, List.map_reverse, List.map_map, Function.comp_def]

/-- The program selects, for path `k`, the cut path whose start is the start of the path. -/
theorem letterStripRectDet_selAll :
    (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).selAll =
      (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).rails_g.map
        fun P => (P_crop.paths.map Path.first).idxOf P.first := by
  simp only [letterStripRectDet]
  split_ifs <;> rfl

/-- The program moves the paths to `G` by the tables `keptV`, `keptE` of the restricted graph. -/
theorem letterStripRectDet_rails_S :
    (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).rails_S =
      (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).rails_g.map
        fun P => ⟨P.verts.map fun u => keptV.getD u 0, P.edges.map fun e => keptE.getD e 0⟩ := by
  simp only [letterStripRectDet]
  split_ifs <;> rfl

end Rect

/-! ## 3. The handle -/

section Handle

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}

/-- Path `k` of family `φ` of the program, read in `S_g`, is path `k` of the strip of the run. -/
private theorem lh_rails_g_get (hrun : LetterHandleRunHit cc st run) (φ : Fin 2)
    (k : Fin (8 * idx.n)) :
    stripRail (letterHandleCropDet idx).ring.S_g.graph
      (stripZ (letterHandleCropDet idx).ring.S_g st.M_Z)
      (canonicalLiftTx (letterHandleCropDet idx).ring.S_g.graph
        (stripZ (letterHandleCropDet idx).ring.S_g st.M_Z) (st.part φ).Q_orig)
      (st.part φ).XQ k.1 = (run.st φ).rails k := by
  rw [hrun.hS_g, hrun.hrails φ k]

/-- **The program selects the cut paths of the run**: the start of path `k` is the start of the
cut path `run.sel φ k` (`LetterHandleRunHit.hsel`). -/
theorem lhSelDet_eq (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) (k : Fin (8 * idx.n)) :
    lhSelDet (letterHandleRectDet idx (letterHandleCropDet idx) st) φ k.1 = (run.sel φ k).1 := by
  unfold lhSelDet letterHandleRectDet
  rw [letterStripRectDet_selAll, letterStripRectDet_rails_g, List.map_map,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    Function.comp_apply, lh_rails_g_get hrun, hrun.hP_crop]
  exact hrun.hsel φ k

/-- The `X` radial path of path `k` of the program is the `X` radial path of the cut path
`run.sel φ k`. -/
theorem lhRadXDet_eq (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) (k : Fin (8 * idx.n)) :
    lhRadXDet idx (letterHandleRectDet idx (letterHandleCropDet idx) st) φ k.1 =
      lhRadX idx H.hK φ (run.sel φ k) := by
  rw [lhRadXDet, lhSelDet_eq hrun]
  exact (lhRadX_eq idx H.hK φ (run.sel φ k)).symm

/-- The `Y` radial path of path `k` of the program is the `Y` radial path of the cut path
`run.sel φ k`. -/
theorem lhRadYDet_eq (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) (k : Fin (8 * idx.n)) :
    lhRadYDet idx (letterHandleRectDet idx (letterHandleCropDet idx) st) φ k.1 =
      lhRadY idx H.hK φ (run.sel φ k) := by
  rw [lhRadYDet, lhSelDet_eq hrun]
  exact (lhRadY_eq idx H.hK φ (run.sel φ k)).symm

/-- The restriction index of the `X` radial path of path `k` of the program is that of the run. -/
theorem lhBxDet_eq (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) (k : Fin (8 * idx.n)) :
    lhBxDet (letterHandleCropDet idx) (letterHandleRectDet idx (letterHandleCropDet idx) st) φ
      k.1 = run.bX0 φ (run.sel φ k) := by
  rw [lhBxDet, lhSelDet_eq hrun]
  exact hrun.hbX0 φ (run.sel φ k)

/-- The restriction index of the `Y` radial path of path `k` of the program is that of the run. -/
theorem lhByDet_eq (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) (k : Fin (8 * idx.n)) :
    lhByDet (letterHandleCropDet idx) (letterHandleRectDet idx (letterHandleCropDet idx) st) φ
      k.1 = run.bY0 φ (run.sel φ k) := by
  rw [lhByDet, lhSelDet_eq hrun]
  exact hrun.hbY0 φ (run.sel φ k)

/-- **Path `k` of the program in `G`** is path `k` of the strip of the run, pushed to `G`. The
tables of the computed restriction are the embedding of the run on the vertices and edges of `S_g`
(`LetterHandleRunHit.hkeptV`, `hkeptE`), and the path is a path of `S_g`
(`LetterHandleExtract.hst_paths`). -/
theorem lhRailDet_eq (hrun : LetterHandleRunHit cc st run) (φ : Fin 2) (k : Fin (8 * idx.n)) :
    lhRailDet (letterHandleRectDet idx (letterHandleCropDet idx) st) φ k.1 =
      run.rc.emb.pushPath ((run.st φ).rails k) := by
  unfold lhRailDet letterHandleRectDet
  rw [letterStripRectDet_rails_S, letterStripRectDet_rails_g, List.map_map,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    Function.comp_apply, lh_rails_g_get hrun]
  have hp := run.hst_paths φ k
  simp only [SocietyEmbed.pushPath]
  congr 1
  · exact List.map_congr_left fun u hu => hrun.hkeptV u (hp.2.2.2.1 u hu)
  · refine List.map_congr_left fun e he => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact hrun.hkeptE _ (hp.2.2.2.2 ⟨j, hj⟩).1

/-- The cycle of level `i` of the program is cycle `g + 1 + i` of the nest. -/
theorem lhRingAtDet_eq (hrun : LetterHandleRunHit cc st run) (i : Fin (3 * idx.n + 3)) :
    lhRingAtDet idx (letterHandleCropDet idx) i.1 =
      idx.C (letterLevelRing (g := ⟨_, bandStep_g_lt H.hn H.hc_room⟩)
        (bandStep_g_room H.hn H.hc_room) i) := by
  have h : idx.c + Wall.lemma106L idx.p + 1 + 1 + i.1 < idx.s :=
    (letterLevelRing (g := ⟨_, bandStep_g_lt H.hn H.hc_room⟩) (bandStep_g_room H.hn H.hc_room) i).2
  simp only [lhRingAtDet, lhRing, hrun.hg, h, ↓reduceDIte]

/-- Level cycles built on the run: those of a `LetterHandleSetup` made from the run, for some
edges `E_rect` of the two rectangles. -/
abbrev LetterHandleRunCycles (H : LetterHandlePre idx)
    (run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
      (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)) (E_rect : Fin 2 → Set ℕ) : Type :=
  LetterHandleCycles idx.T idx.hR idx.arcChoice H.hn idx.hN (bandStep_g_room H.hn H.hc_room)
    run.rc (fun φ k => lhRadX idx H.hK φ (run.sel φ k)) (fun φ k => lhRadY idx H.hK φ (run.sel φ k))
    (fun φ k => run.bX0 φ (run.sel φ k)) (fun φ k => run.bY0 φ (run.sel φ k))
    (fun φ k => run.hbX0 φ (run.sel φ k)) (fun φ k => run.hbY0 φ (run.sel φ k))
    (fun φ k => run.rc.emb.pushPath ((run.st φ).rails k)) E_rect (lhRadG idx)

/-- **The program finds the contacts of the `X` radial paths** of any level cycles on the run, at
every level, including the extra level of the chords. -/
theorem letterHandle_contactX (hrun : LetterHandleRunHit cc st run) {E_rect : Fin 2 → Set ℕ}
    (cyc : LetterHandleRunCycles H run E_rect) (i : Fin (3 * idx.n + 3)) (φ : Fin 2)
    (k : Fin (8 * idx.n)) :
    lastIdxInMask (markListMask idx.S.graph.n (lhRingAtDet idx (letterHandleCropDet idx) i.1).verts)
      (lhRadXDet idx (letterHandleRectDet idx (letterHandleCropDet idx) st) φ k.1).verts =
      cyc.ax i φ k := by
  rw [lhRingAtDet_eq hrun, lhRadXDet_eq hrun]
  exact cyc.ax_eq (fun _ _ r => (H.hP.1 _).2 r) (fun _ _ => (H.hP.1 _).1.1.2.2.1) i φ k

/-- **The program finds the contacts of the `Y` radial paths** of any level cycles on the run. -/
theorem letterHandle_contactY (hrun : LetterHandleRunHit cc st run) {E_rect : Fin 2 → Set ℕ}
    (cyc : LetterHandleRunCycles H run E_rect) (i : Fin (3 * idx.n + 3)) (φ : Fin 2)
    (k : Fin (8 * idx.n)) :
    lastIdxInMask (markListMask idx.S.graph.n (lhRingAtDet idx (letterHandleCropDet idx) i.1).verts)
      (lhRadYDet idx (letterHandleRectDet idx (letterHandleCropDet idx) st) φ k.1).verts =
      cyc.ay i φ k := by
  rw [lhRingAtDet_eq hrun, lhRadYDet_eq hrun]
  exact cyc.ay_eq (fun _ _ r => (H.hP.1 _).2 r) (fun _ _ => (H.hP.1 _).1.1.2.2.1) i φ k

/-- **The program finds the arcs** of any level cycles on the run, at every level, including the
extra level of the chords. -/
theorem letterHandle_levelArcs (hrun : LetterHandleRunHit cc st run) {E_rect : Fin 2 → Set ℕ}
    (cyc : LetterHandleRunCycles H run E_rect) (i : Fin (3 * idx.n + 3)) :
    lhLevelArcsDet idx.S.graph.n idx.n
      (lhRadXDet idx (letterHandleRectDet idx (letterHandleCropDet idx) st))
      (lhRadYDet idx (letterHandleRectDet idx (letterHandleCropDet idx) st))
      (lhRingAtDet idx (letterHandleCropDet idx) i.1) i.1 =
      (cyc.arc1 i, cyc.arc2 i, cyc.arc3 i, cyc.arc4 i) := by
  rw [lhRingAtDet_eq hrun]
  exact cyc.levelArcsDet_eq (fun _ _ r => (H.hP.1 _).2 r) (fun _ _ => (H.hP.1 _).1.1.2.2.1)
    (fun _ _ r => (H.hP.1 _).2 r) (fun _ _ => (H.hP.1 _).1.1.2.2.1) (lhRadXDet_eq hrun)
    (lhRadYDet_eq hrun) i

/-- The level cycles of the program, as `letterHandleSphereDet` computes them. -/
private theorem letterHandleSphereDet_D_def (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet) :
    (letterHandleSphereDet idx cr rc rfA rfR).D = (List.range (3 * idx.n + 2)).map fun i =>
      lhLevelCycleDet idx.S.graph.n idx.n (lhRadXDet idx rc) (lhRadYDet idx rc) (lhBxDet cr rc)
        (lhByDet cr rc) (lhRailDet rc) (lhRingAtDet idx cr i) i :=
  rfl

/-- **The program computes the level cycles of the mathematics**. Take the run
read from the programs (`LetterHandleRunHit`) and any level cycles `cyc` built on it. For every
level `i < 3n + 2`, cycle `i` of `letterHandleSphereDet` is cycle `i` of `cyc`: the radial paths,
the restriction indices and the paths of the program are those of the run (`lhRadXDet_eq`,
`lhBxDet_eq`, `lhRailDet_eq`), and the cycle of level `i` is that of the nest (`lhRingAtDet_eq`). -/
theorem letterHandleSphereDet_D (hrun : LetterHandleRunHit cc st run) {E_rect : Fin 2 → Set ℕ}
    (cyc : LetterHandleRunCycles H run E_rect) (rfA : LetterRefinedDet)
    (rfR : Fin 2 → LetterRefinedDet) (i : Fin (3 * idx.n + 2)) :
    (letterHandleSphereDet idx (letterHandleCropDet idx)
      (letterHandleRectDet idx (letterHandleCropDet idx) st) rfA rfR).D.getD i.1 ⟨[], []⟩ =
      cyc.D ⟨i.1, by wr_omega⟩ := by
  rw [letterHandleSphereDet_D_def, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range, lhRingAtDet_eq hrun ⟨i.1, by wr_omega⟩]
  exact cyc.levelCycleDet_eq (fun _ _ r => (H.hP.1 _).2 r) (fun _ _ => (H.hP.1 _).1.1.2.2.1)
    (fun _ _ r => (H.hP.1 _).2 r) (fun _ _ => (H.hP.1 _).1.1.2.2.1) (lhRadXDet_eq hrun)
    (lhRadYDet_eq hrun) (lhBxDet_eq hrun) (lhByDet_eq hrun) (lhRailDet_eq hrun) ⟨i.1, by wr_omega⟩

end Handle

end

end MinorDecomp
