module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertFront
public import MinorDecomp.Nest.BandAlgoLetterChildRays
public import MinorDecomp.Nest.LetterHandleInputSrc
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The masks of the rectangles of a handle band, from the program (Lemma 10.7)

The program marks the vertices and edges of each rectangle in a mask (`rectVMask`,
`rectEMask` of `letterStripRectDet`), and the deleted vertices in the list `Zl`. The outstanding
masks of the band are read from these. Here we show that they mark what they should:

* `letterStripRectDet_masks` (any kind): when the steps of the rectangle cut succeed, the masks
  mark the nodes and cell vertices, and the cell edges, of the rectangle of the program;
* `stripRectDet_rim_conds` (any kind): the steps succeed for a drawn strip, by
  `stripTracedRimDet_closed`;
* `lhRcD_rectV_iff`, `lhRcD_rectE_iff` (handle): so the masks mark the vertices and the cell
  edges of the refined rectangle of the pieces;
* `lhRcD_Zl` (handle): `Zl` lists the deletions `Zs` once each;
* `lhPortsFull_eq` (handle): the opening nodes of the program are those of the pieces.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-! ## 1. The masks of the rectangle of one strip -/

/-- **The masks of the rectangle of a strip.** When the three steps of the rectangle cut succeed
(the outer face, the traced map and the boundary cycle map have the flags they need), the vertex
mask of `letterStripRectDet` marks the nodes of its map and the vertices of its cells, and its edge
mask marks the edges of its cells. -/
theorem letterStripRectDet_masks (n : ℕ) (G : Graph) (Sg : Society) (keptV keptE : List ℕ)
    (P_crop : Transaction) (M_Z : List ℕ) (sp : LetterStripPart) (YQd : List ℕ)
    (S_st : Society) (hS : stripRenumberedSociety Sg.graph sp.M_V sp.M_E sp.XQ YQd = S_st)
    (hOut : sp.R_st.outer < sp.R_st.map.F)
    (hftr : sp.R_st.map.F + 2 < (stripTracedMapDet sp.R_st
      (findRimCornersDet sp.R_st.map ⟨sp.R_st.outer, hOut⟩ S_st.sites)).F)
    (hrim : (stripTracedMapDet sp.R_st
      (findRimCornersDet sp.R_st.map ⟨sp.R_st.outer, hOut⟩ S_st.sites)).F + 2 <
      ((stripTracedMapDet sp.R_st
        (findRimCornersDet sp.R_st.map ⟨sp.R_st.outer, hOut⟩ S_st.sites)).rimFold
        (findRimCornersDet (stripTracedMapDet sp.R_st
          (findRimCornersDet sp.R_st.map ⟨sp.R_st.outer, hOut⟩ S_st.sites))
          ⟨sp.R_st.map.F + 2, hftr⟩ S_st.sites)).F) :
    (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).rectVMask =
        markListMask G.n (lcNodeList (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).M_rect ++
          (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).rectCells.flatMap Cell.verts) ∧
      (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).rectEMask =
        markListMask G.m
          ((letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).rectCells.flatMap Cell.edges) := by
  subst hS
  simp only [letterStripRectDet]
  split_ifs
  all_goals exact ⟨rfl, rfl⟩

/-- **The steps of the rectangle cut succeed on a drawn strip.** The strip society is valid and has
at least four society vertices, so `stripTracedRimDet_closed` gives the traced map and the boundary
cycle map with the flags that the cut needs. -/
theorem stripRectDet_rim_conds {S : Society} {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by wr_omega))
    {M_V M_E : List ℕ}
    (hV : ∀ v, v ∈ st.V_st ↔ v < S.graph.n ∧ M_V.getD v 0 ≠ 0)
    (hE : ∀ e, e ∈ st.E_st ↔ e < S.graph.m ∧ M_E.getD e 0 ≠ 0)
    {R_sub : Rendition}
    (hR_sub : R_sub.IsRendition (stripRenumberedSociety S.graph M_V M_E st.X' st.Y'))
    (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3) :
    ∃ (hOut : R_sub.outer < R_sub.map.F)
      (hftr : R_sub.map.F + 2 < (stripTracedMapDet R_sub (findRimCornersDet R_sub.map
        ⟨R_sub.outer, hOut⟩ (stripRenumberedSociety S.graph M_V M_E st.X' st.Y').sites)).F),
      (stripTracedMapDet R_sub (findRimCornersDet R_sub.map ⟨R_sub.outer, hOut⟩
        (stripRenumberedSociety S.graph M_V M_E st.X' st.Y').sites)).F + 2 <
      ((stripTracedMapDet R_sub (findRimCornersDet R_sub.map ⟨R_sub.outer, hOut⟩
        (stripRenumberedSociety S.graph M_V M_E st.X' st.Y').sites)).rimFold
        (findRimCornersDet (stripTracedMapDet R_sub (findRimCornersDet R_sub.map
          ⟨R_sub.outer, hOut⟩ (stripRenumberedSociety S.graph M_V M_E st.X' st.Y').sites))
          ⟨R_sub.map.F + 2, hftr⟩
          (stripRenumberedSociety S.graph M_V M_E st.X' st.Y').sites)).F := by
  let S_sub := stripRenumberedSociety S.graph M_V M_E st.X' st.Y'
  let origE := maskOrigE S.graph M_E
  let embS : SocietyEmbed S_sub S.graph st.V_st st.E_st (st.X' ++ st.Y') :=
    stripRenumberedEmbed hV hE st.hE_ends (fun v hv => st.hsites_in v (List.mem_append.mp hv))
  have hXY_nd : (st.X' ++ st.Y').Nodup :=
    List.nodup_append.mpr ⟨st.hX'_nd, st.hY'_nd, fun a ha b hb hab =>
      Set.disjoint_left.mp st.hXY'_disj ha (hab ▸ hb)⟩
  have hS_sub : S_sub.IsValid := by
    refine ⟨?_, List.Nodup.of_map embS.vEmb (by rw [embS.hsites]; exact hXY_nd), fun u hu => ?_⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi' : i < origE.length := by rw [← maskSubGraph_m S.graph M_V M_E]; exact hi
      obtain ⟨hlt, hMe⟩ := maskOrigE_getD_lt_and_pred hi'
      obtain ⟨_, h1, h2⟩ := st.hE_ends _ ((hE _).mpr ⟨hlt, hMe⟩)
      have hsub : S_sub.graph.edges[i]'hi =
          (subNewId (markPred M_V) (S.graph.edges.getD (origE.getD i 0) (0, 0)).1,
           subNewId (markPred M_V) (S.graph.edges.getD (origE.getD i 0) (0, 0)).2) := by
        change (maskSubGraph S.graph M_V M_E).edges[i]'hi = _
        simp only [maskSubGraph, List.getElem_map, List.getD_eq_getElem _ _ hi']; rfl
      rw [hsub, List.getD_eq_getElem _ _ hlt]
      exact ⟨subNewId_lt ((hV _).mp h1).1 (decide_eq_true ((hV _).mp h1).2),
             subNewId_lt ((hV _).mp h2).1 (decide_eq_true ((hV _).mp h2).2)⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvv := (hV v).mp (st.hsites_in v (List.mem_append.mp hv))
      exact subNewId_lt hvv.1 (decide_eq_true hvv.2)
  have hΩ_len4 : 4 ≤ S_sub.sites.length := by
    have hXlen : m ≤ st.X'.length := by have := st.hX'_sub.length_le; simpa using this
    have hYlen : m ≤ st.Y'.length := by have := st.hY'_sub.length_le; simpa using this
    have hlen : S_sub.sites.length = (st.X' ++ st.Y').length := by
      have := congrArg List.length embS.hsites; simpa using this
    simp only [List.length_append] at hlen; wr_omega
  obtain ⟨_, hftr, rim, _, _, _, hMrim_eq, hr_rim_val, _, _⟩ :=
    stripTracedRimDet_closed hS_sub hR_sub hR_sub_ord hΩ_len4
  exact ⟨hR_sub.outer_appears.1, hftr, by rw [← hMrim_eq, ← hr_rim_val]; exact rim.r_rim.2⟩

/-- **The deleted vertices of a strip**, as the rectangle program lists them: the marked vertices
of the restricted graph, in increasing order, sent to `G`. All branches of the program keep this
list. -/
theorem letterStripRectDet_Zl (n : ℕ) (G : Graph) (Sg : Society) (keptV keptE : List ℕ)
    (P_crop : Transaction) (M_Z : List ℕ) (sp : LetterStripPart) (YQd : List ℕ) :
    (letterStripRectDet n G Sg keptV keptE P_crop M_Z sp YQd).Zl =
      (ascCompactList Sg.graph.n M_Z).map fun u => keptV.getD u 0 := by
  simp only [letterStripRectDet]
  split_ifs <;> rfl

end

/-! ## 2. The rectangles of a handle band -/

public section

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
  (hrun : LetterHandleRunHit cc st run)

include hrun in
/-- **The masks of the rectangle of family `φ` of the handle program** mark the nodes and cell
vertices, and the cell edges, of its rectangle: the steps of the cut succeed on the strip of the
run (`stripRectDet_rim_conds`), whose society is the strip society of the program. -/
theorem lhRcD_masks (φ : Fin 2) :
    (lhRcD idx st φ).rectVMask = markListMask idx.S.graph.n
        (lcNodeList (lhRcD idx st φ).M_rect ++ (lhRcD idx st φ).rectCells.flatMap Cell.verts) ∧
      (lhRcD idx st φ).rectEMask =
        markListMask idx.S.graph.m ((lhRcD idx st φ).rectCells.flatMap Cell.edges) := by
  have hE' : ∀ e, e ∈ (run.st φ).E_st ↔
      e < run.rc.S_g.graph.m ∧ (st.part φ).M_E.getD e 0 ≠ 0 := by
    intro e
    rw [hrun.hE φ]
    rfl
  have hRs : (st.part φ).R_st.IsRendition (stripRenumberedSociety run.rc.S_g.graph
      (st.part φ).M_V (st.part φ).M_E (run.st φ).X' (run.st φ).Y') := by
    rw [hrun.hX' φ, hrun.hY' φ]
    exact hrun.hsub φ
  obtain ⟨hOut, hftr, hrim⟩ := stripRectDet_rim_conds (bandStep_8n_ge4 H.hn) (run.st φ)
    (hrun.hV φ) hE' hRs (hrun.hsub_ord φ)
  exact letterStripRectDet_masks idx.n idx.S.graph (letterHandleCropDet idx).ring.S_g
    (letterHandleCropDet idx).ring.keptV (letterHandleCropDet idx).ring.keptE
    ((letterHandleCropDet idx).P_crop φ) st.M_Z (st.part φ) (st.part φ).YQ _
    (by rw [hrun.hS_g, hrun.hX' φ, hrun.hY' φ]) hOut hftr hrim

/-- **The vertex mask of rectangle `φ` marks the vertices of the refined rectangle of the
pieces**: its nodes (a refinement keeps the nodes) and the vertices of its cells. -/
theorem lhRcD_rectV_iff (φ : Fin 2) {v : ℕ} (hv : v < idx.S.graph.n) :
    (lhRcD idx st φ).rectVMask.getD v 0 ≠ 0 ↔ (lhSetup hrun).InR φ v := by
  obtain ⟨hM, -, hcells, -⟩ := lhRcD_spec hrun φ
  rw [(lhRcD_masks hrun φ).1, markListMask_getD_ne_zero _ _ hv, List.mem_append,
    mem_lcNodeList_iff, hM, hcells, List.mem_flatMap]
  unfold LetterHandleSetup.InR
  rw [(lhSetup hrun).msR φ |>.isNode_iff v]
  rfl

/-- **The edge mask of rectangle `φ` marks the edges of the cells of the refined rectangle of
the pieces.** -/
theorem lhRcD_rectE_iff (φ : Fin 2) {e : ℕ} (he : e < idx.S.graph.m) :
    (lhRcD idx st φ).rectEMask.getD e 0 ≠ 0 ↔
      ∃ c ∈ liftRectCells (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ), e ∈ c.edges := by
  obtain ⟨-, -, hcells, -⟩ := lhRcD_spec hrun φ
  rw [(lhRcD_masks hrun φ).2, markListMask_getD_ne_zero _ _ he, hcells, List.mem_flatMap]

/-- **The deleted vertices of the handle program** are the deletions `Zs` of the pieces, pushed to
`S`, listed once each. The program lists the marked vertices of the restricted graph in increasing
order and sends each by `keptV`, which is the embedding of the restricted graph (`hrun.hkeptV`). The
embedding is injective on the vertices of the restricted graph, so no vertex is listed twice. -/
theorem lhRcD_Zl :
    (lhRcD idx st 0).Zl.Nodup ∧ (lhRcD idx st 0).Zl.toFinset = (lhSetup hrun).Zs := by
  have hZl : (lhRcD idx st 0).Zl =
      (ascCompactList run.rc.S_g.graph.n st.M_Z).map run.rc.emb.vEmb := by
    change (letterStripRectDet _ _ _ _ _ _ _ _ _).Zl = _
    rw [letterStripRectDet_Zl, hrun.hS_g]
    refine List.map_congr_left fun u hu => ?_
    exact hrun.hkeptV u ((mem_ascCompactList _ _ u).mp hu).1
  rw [hZl]
  refine ⟨(ascCompactList_nodup _ _).map_on fun a ha b hb h =>
    run.rc.emb.hv_inj ((mem_ascCompactList _ _ a).mp ha).1
      ((mem_ascCompactList _ _ b).mp hb).1 h, ?_⟩
  ext v
  change _ ↔ v ∈ run.Z_g.image run.rc.emb.vEmb
  rw [hrun.hZ]
  simp only [List.mem_toFinset, List.mem_map, mem_ascCompactList, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]

/-- **The opening nodes of the handle program** are the opening nodes `openPorts` of the pieces:
the corners and the sides `L`, `R` of the rectangles are those of the pieces (`lhRcD_spec`), and
so are the four gaps (`lhSpD_inG1` to `lhSpD_inG4`). -/
theorem lhPortsFull_eq :
    [(lhRcD idx st 0).xR] ++ (lhSpD idx st).inG1 ++ [(lhRcD idx st 1).x1] ++
        (lhRcD idx st 1).inL.reverse ++ [(lhRcD idx st 1).y1] ++ (lhSpD idx st).inG4 ++
        [(lhRcD idx st 0).x1] ++ (lhRcD idx st 0).inL.reverse ++ [(lhRcD idx st 0).y1] ++
        (lhSpD idx st).inG3 ++ [(lhRcD idx st 1).yR] ++ (lhRcD idx st 1).inR.reverse ++
        [(lhRcD idx st 1).xR] ++ (lhSpD idx st).inG2 ++ [(lhRcD idx st 0).yR] ++
        (lhRcD idx st 0).inR.reverse = (lhSetup hrun).openPorts := by
  obtain ⟨-, -, -, -, -, hR0, hL0, hx10, hxR0, hyR0, hy10⟩ := lhRcD_spec hrun 0
  obtain ⟨-, -, -, -, -, hR1, hL1, hx11, hxR1, hyR1, hy11⟩ := lhRcD_spec hrun 1
  rw [hR0, hL0, hx10, hxR0, hyR0, hy10, hR1, hL1, hx11, hxR1, hyR1, hy11, lhSpD_inG1 hrun,
    lhSpD_inG2 hrun, lhSpD_inG3 hrun, lhSpD_inG4 hrun]
  rfl

end

end MinorDecomp
