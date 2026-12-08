/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop1B
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 1B: Cycle Traces and Combined Restriction Setup (`BandAlgoPlanarRunCrop1`)

Implements `lpCropSetupC` (tracing cycles `g = c + p + 20` and `r0 = c + 1` via `layerTraceCycle`)
and the combined Stage (a) setup procedure `lpCropSetup`, which wires `lpCropSetupA`,
`lpCropSetupB`, and `lpCropSetupC`, assembles `lpCropSetupDesc` at `hp`, and collapses all
intermediate scratch into `lpCropSetupTabs * Q ≤ Assn.block hp (newHp - hp)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Sub-Procedure C: Tracing Cycles `g` and `r0` (`lpCropSetupC`) -/

@[expose] public section

/-- Index for `lpCropSetupCSpec`: the input, the two cycle-index bounds, and the fixed table
pointers. -/
structure LpCropSetupCInput where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  pNode : ℕ
  pEdge : ℕ
  pChord : ℕ

/-- Trace cycles `g = c + p + 20` and `r0 = c + 1` via `layerTraceCycle`.
Writes descriptor slices `hp+12..13` and `hp+22..23`. -/
wram_def lpCropSetupC (traceCycP : ℕ) (p, c, pCyl, hp, cur) {
  s := mem[hp + 14]
  pNode := mem[hp + 24]
  pEdge := mem[hp + 25]
  pChord := mem[hp + 26]
  g := c + p + 20
  a := mem[pCyl + 10 + g]
  b := mem[pCyl + 11 + g]
  len := b - a
  e := mem[pCyl + 10 + s + g]
  pTmp := cur; cur := cur + len
  pRaw := cur; cur := cur + len
  mem[hp + 12] := pRaw
  t := traceCycP(pCyl + a, pCyl + e, len, pNode, pEdge, pChord, pTmp, pRaw)
  mem[hp + 22] := t
  r0 := c + 1
  a := mem[pCyl + 10 + r0]
  b := mem[pCyl + 11 + r0]
  len := b - a
  e := mem[pCyl + 10 + s + r0]
  pTmp := cur; cur := cur + len
  pRaw := cur; cur := cur + len
  mem[hp + 13] := pRaw
  t := traceCycP(pCyl + a, pCyl + e, len, pNode, pEdge, pChord, pTmp, pRaw)
  mem[hp + 23] := t
  return cur
}

def lpCropSetupCCost (E : ℕ) : ℕ := 900 * E + 400

def lpCropSetupCSpace (x : LpCropSetupCInput) : ℕ :=
  2 * (x.I.C ⟨x.I.c + Wall.lemma106L x.I.p + 1, x.hg⟩).verts.length +
  2 * (x.I.C ⟨x.I.c + 1, x.hr0⟩).verts.length

/-- Spec of `lpCropSetupC`. -/
def lpCropSetupCSpec (w : ℕ) : Spec LpCropSetupCInput where
  pre := fun x args =>
    let I := x.I
    let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
    ⨆ (pCyl : ℕ) (hp : ℕ) (cur : ℕ),
      ⌜args = [I.p, I.c, pCyl, hp, cur] ∧ I.Pre lemma107PlanarD ∧
        pCyl + (encParts cylPs).length < 2 ^ w ∧
        hp + 27 < 2 ^ w ∧ cur + lpCropSetupCSpace x < 2 ^ w ∧
        x.pNode + I.S.graph.n < 2 ^ w ∧ x.pEdge + I.S.graph.m < 2 ^ w ∧
        x.pChord + 10 * I.R.cells.length < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (hp + 14) [I.s, I.K, I.R.cells.length, I.S.graph.n, I.S.graph.m, I.T.map.F,
        I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.list (hp + 24) [x.pNode, x.pEdge, x.pChord] *
      Assn.list x.pNode (lcNodeMaskDet I.T.map I.S.graph.n) *
      Assn.list x.pEdge (lcEdgeCellTabDet I.R.cells I.S.graph.m) *
      Assn.list x.pChord (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * I.s + 2 * I.K + k) []) *
      Assn.free (hp + 12) 2 * Assn.free (hp + 22) 2 *
      Assn.free cur (lpCropSetupCSpace x)
  post := fun x args ret =>
    ⨆ (pCyl : ℕ) (hp : ℕ) (cur : ℕ) (QC : Assn),
      let I := x.I
      let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
      let lenG := (I.C ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩).verts.length
      let lenR0 := (I.C ⟨I.c + 1, x.hr0⟩).verts.length
      let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
        (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, x.hr0⟩)
        (I.hN.avoids_center ⟨I.c + 1, x.hr0⟩)
      let pRawG := cur + lenG
      let pRawR0 := cur + 2 * lenG + lenR0
      ⌜args = [I.p, I.c, pCyl, hp, cur] ∧ ret = cur + lpCropSetupCSpace x ∧
        (Assn.list pRawG (Fg.map Fin.val) * Assn.list pRawR0 (Fr0.map Fin.val) * QC ≤
          Assn.block cur (lpCropSetupCSpace x))⌝ *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (hp + 14) [I.s, I.K, I.R.cells.length, I.S.graph.n, I.S.graph.m, I.T.map.F,
        I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.list (hp + 24) [x.pNode, x.pEdge, x.pChord] *
      Assn.list x.pNode (lcNodeMaskDet I.T.map I.S.graph.n) *
      Assn.list x.pEdge (lcEdgeCellTabDet I.R.cells I.S.graph.m) *
      Assn.list x.pChord (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * I.s + 2 * I.K + k) []) *
      Assn.list (hp + 12) [pRawG, pRawR0] * Assn.list (hp + 22) [Fg.length, Fr0.length] *
      Assn.list pRawG (Fg.map Fin.val) * Assn.list pRawR0 (Fr0.map Fin.val) * QC

end

private lemma lpCS_rearrC (a0 a1 a2 a3 a4 a5 : Assn) :
    a1 * a4 * (a0 * a2 * a3 * a5) = a0 * (a1 * a2) * a3 * (a4 * a5) := by ac_rfl

private lemma lpCS_ps_get_eq (ps : List (List ℕ)) {i k : ℕ} (hi : i ≤ ps.length)
    (hk : k = i + 1) (h : k < (encParts ps).length) :
    (encParts ps)[k]'h = partStart ps i := by
  subst hk; exact lpCS_ps_get ps hi h

private lemma lpCS_fullTrace_len_le (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (k : Fin I.s) :
    (I.T.fullTrace I.hR (I.hN.grounded k) (I.hN.avoids_center k)).length ≤
      (I.C k).verts.length := by
  have htr := lpCropTrace_ring_eq I hpre k
  have h1 := congrArg List.length (htr.2.2.2.1.trans htr.2.2.2.2)
  simp only [traceCycleDet, List.length_map, List.length_range] at h1
  have h3 : (traceCycleNodeIdxs (I.C k)
      (fun v => decide ((lcNodeMaskDet I.T.map I.S.graph.n).getD v 0 ≠ 0))).length ≤
      (I.C k).verts.length := by
    simpa [traceCycleNodeIdxs] using
      (List.length_filter_le (fun i => decide ((lcNodeMaskDet I.T.map I.S.graph.n).getD ((I.C k).verts.getD i 0) 0 ≠ 0))
        (List.range (I.C k).verts.length)).trans_eq List.length_range
  wr_omega

private lemma lpCS_nodeMask_len (M : NodeMap) (n : ℕ) : (lcNodeMaskDet M n).length = n := by
  have hfold : ∀ (ls : List ℕ) (acc : List ℕ),
      (ls.foldl (fun a z => let c := M.labN z;
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a) acc).length = acc.length := by
    intro ls; induction ls with
    | nil => intro a; rfl
    | cons z zs ih =>
      intro a; simp only [List.foldl_cons]; rw [ih]
      split_ifs <;> simp
  simp only [lcNodeMaskDet]; rw [hfold, List.length_replicate]

private lemma lpCS_edgeCell_len (cells : List Cell) (m : ℕ) : (lcEdgeCellTabDet cells m).length = m := by
  have hinner : ∀ (es : List ℕ) (k : ℕ) (a : List ℕ),
      (es.foldl (fun a e => if e < a.length then a.set e k else a) a).length = a.length := by
    intro es k; induction es with
    | nil => intro a; rfl
    | cons e es ih => intro a; simp only [List.foldl_cons]; rw [ih]; split_ifs <;> simp
  have houter : ∀ (ks : List ℕ) (a : List ℕ),
      (ks.foldl (fun a k => (cells.getD k emptyCell).edges.foldl
        (fun a e => if e < a.length then a.set e k else a) a) a).length = a.length := by
    intro ks; induction ks with
    | nil => intro a; rfl
    | cons k ks ih => intro a; simp only [List.foldl_cons]; rw [ih, hinner]
  simp only [lcEdgeCellTabDet]; rw [houter, List.length_replicate]

set_option maxHeartbeats 1000000 in
public theorem lpCropSetupC_meets {w : ℕ} {prog : Program} {fn traceCycP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropSetupC traceCycP))
    (hTrace : Meets w prog traceCycP ((layerTraceCycleSpec w).withCost fun x _ =>
      320 * x.D.verts.length + 80)) :
    Meets w prog fn ((lpCropSetupCSpec w).withCost fun x _ => lpCropSetupCCost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, pNode0, pEdge0, pChord0⟩ with hpre hpCylFit hhpFit hcurFit hpNFit hpEFit hpCFit hw10
  dsimp only [lpCropSetupCCost]
  have hb : PlanarInputBounds I := planarInputBounds I
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P with hcyl_def
  wr_set s := I.s; wr_set K := I.K; wr_set nc := I.R.cells.length
  wr_set nG := I.S.graph.n; wr_set mG := I.S.graph.m
  wr_set g := I.c + Wall.lemma106L I.p + 1 with hg_def
  wr_set r0 := I.c + 1 with hr0_def
  wr_set lenG := (I.C ⟨g, hg⟩).verts.length
  wr_set lenR0 := (I.C ⟨r0, hr0⟩).verts.length
  have hg_val : I.c + I.p + 20 = g := by simp [hg_def, Wall.lemma106L]; wr_omega
  have hCpL : cylPs.length = 9 + 3 * s + 2 * K + nc := lpCS_cyl_len I
  have hCpEncL := encParts_length cylPs
  have htrG := lpCropTrace_ring_eq I hpre ⟨g, hg⟩
  have htrR0 := lpCropTrace_ring_eq I hpre ⟨r0, hr0⟩
  have hCG_v : cylPs.getD (9 + g) [] = (I.C ⟨g, hg⟩).verts := by
    simpa [cylPs] using cylParts_getD_ringVerts I.T I.hR I.arcChoice I.hN I.P ⟨g, hg⟩
  have hCG_e : cylPs.getD (9 + s + g) [] = (I.C ⟨g, hg⟩).edges := by
    simpa [cylPs] using cylParts_getD_ringEdges I.T I.hR I.arcChoice I.hN I.P ⟨g, hg⟩
  have hCR0_v : cylPs.getD (9 + r0) [] = (I.C ⟨r0, hr0⟩).verts := by
    simpa [cylPs] using cylParts_getD_ringVerts I.T I.hR I.arcChoice I.hN I.P ⟨r0, hr0⟩
  have hCR0_e : cylPs.getD (9 + s + r0) [] = (I.C ⟨r0, hr0⟩).edges := by
    simpa [cylPs] using cylParts_getD_ringEdges I.T I.hR I.arcChoice I.hN I.P ⟨r0, hr0⟩
  have hlenG_le : lenG ≤ I.enc.length := hb.hring_v ⟨g, hg⟩
  have hlenR0_le : lenR0 ≤ I.enc.length := hb.hring_v ⟨r0, hr0⟩
  have hsp_eq : lpCropSetupCSpace ⟨I, hg, hr0, pNode0, pEdge0, pChord0⟩ = 2 * lenG + 2 * lenR0 := by
    dsimp [lpCropSetupCSpace, lenG, lenR0, g, r0]
  have hnmL : (lcNodeMaskDet I.T.map nG).length = nG := lpCS_nodeMask_len I.T.map nG
  have hecL : (lcEdgeCellTabDet I.R.cells mG).length = mG := lpCS_edgeCell_len I.R.cells mG
  have hchL : (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * s + 2 * K + k) []).length = 10 * nc := by
    simp [lcChordTabDet, nc]
  have htrG_1 := htrG.1; have htrG_2 := htrG.2.1; have htrG_3 := htrG.2.2.1
  have htrR0_1 := htrR0.1; have htrR0_2 := htrR0.2.1; have htrR0_3 := htrR0.2.2.1
  have hleGV : partStart cylPs (9 + g) + lenG ≤ (encParts cylPs).length := by
    have := partStart_add_le cylPs (i := 9 + g) (by wr_omega); rwa [hCG_v] at this
  have hleGE : partStart cylPs (9 + s + g) + (I.C ⟨g, hg⟩).edges.length ≤ (encParts cylPs).length := by
    have := partStart_add_le cylPs (i := 9 + s + g) (by wr_omega); rwa [hCG_e] at this
  have hleR0V : partStart cylPs (9 + r0) + lenR0 ≤ (encParts cylPs).length := by
    have := partStart_add_le cylPs (i := 9 + r0) (by wr_omega); rwa [hCR0_v] at this
  have hleR0E : partStart cylPs (9 + s + r0) + (I.C ⟨r0, hr0⟩).edges.length ≤ (encParts cylPs).length := by
    have := partStart_add_le cylPs (i := 9 + s + r0) (by wr_omega); rwa [hCR0_e] at this
  rw [← hcyl_def] at htrG htrR0 htrG_3 htrR0_3
  clear_value cylPs
  sep_apply (show Assn.free (hp_1 + 12) 2 = Assn.list (hp_1 + 12) [0, 0] from rfl)
  sep_apply (show Assn.free (hp_1 + 22) 2 = Assn.list (hp_1 + 22) [0, 0] from rfl)
  sep_apply (show Assn.free cur (lpCropSetupCSpace ⟨I, hg, hr0, pNode0, pEdge0, pChord0⟩) =
      Assn.free cur lenG * Assn.free (cur + lenG) lenG *
      Assn.free (cur + 2 * lenG) lenR0 * Assn.free (cur + 2 * lenG + lenR0) lenR0 by
    symm; repeat rw [lpCS_fstep (by wr_omega)]
    congr 1; wr_omega)
  -- Read scalars and pointers
  sep_step; simp only [List.getElem_cons_zero] at hs_1; subst hs_1
  sep_step
  have hpN_eq : pNode0 = pNode := by simp only [List.getElem_cons_zero] at hpNode; exact hpNode.symm
  subst hpN_eq; clear hpNode
  sep_step
  have hpE_eq : pEdge0 = pEdge := by simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpEdge; exact hpEdge.symm
  subst hpE_eq; clear hpEdge
  sep_step
  have hpC_eq : pChord0 = pChord := by simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpChord; exact hpChord.symm
  subst hpC_eq; clear hpChord
  -- Call 1: trace cycle `g`
  sep_step; have hg' : g_1 = g := hg_1.trans hg_val; subst hg'; clear hg_1
  sep_step; have ha' : a = partStart cylPs (9 + g) :=
    ha.trans (lpCS_ps_get_eq cylPs (i := 9 + g) (by wr_omega) (by wr_omega) _); subst ha'; clear ha
  sep_step; have hb' : b = partStart cylPs (9 + g + 1) :=
    hb_1.trans (lpCS_ps_get_eq cylPs (i := 9 + g + 1) (by wr_omega) (by wr_omega) _); subst hb'; clear hb_1
  sep_step
  have hlen' : len = lenG := by
    rw [hlen, partStart_succ cylPs (i := 9 + g) (by wr_omega), hCG_v]; wr_omega
  subst hlen'; clear hlen
  sep_step; have he' : e = partStart cylPs (9 + s + g) :=
    he.trans (lpCS_ps_get_eq cylPs (i := 9 + s + g) (by wr_omega) (by wr_omega) _); subst he'; clear he
  sep_step; sep_step; sep_step; sep_step; sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_apply (lp_encParts_focus2 pCyl cylPs (i := 9 + g) (j := 9 + s + g) (by wr_omega) (by wr_omega))
  rw [hCG_v, hCG_e]
  sep_step from ⟨I.C ⟨g, hg⟩, lcNodeMaskDet I.T.map nG, lcEdgeCellTabDet I.R.cells mG,
    lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * s + 2 * K + k) []⟩
  rw [← hCG_v, ← hCG_e]
  sep_apply (lp_encParts_focus2 pCyl cylPs (i := 9 + g) (j := 9 + s + g) (by wr_omega) (by wr_omega)).symm
  have hgamG : traceCycleDet (I.C ⟨g, hg⟩) (fun v => decide ((lcNodeMaskDet I.T.map nG).getD v 0 ≠ 0))
      (fun e => (lcEdgeCellTabDet I.R.cells mG).getD e 0)
      (chordLookup10 (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * s + 2 * K + k) [])) =
      (I.T.fullTrace I.hR (I.hN.grounded ⟨g, hg⟩) (I.hN.avoids_center ⟨g, hg⟩)).map Fin.val :=
    htrG.2.2.2.1.trans htrG.2.2.2.2
  have htG : t = (I.T.fullTrace I.hR (I.hN.grounded ⟨g, hg⟩) (I.hN.avoids_center ⟨g, hg⟩)).length := by
    have h1 := congrArg List.length hgamG
    simp only [traceCycleDet, List.length_map, List.length_range] at h1
    wr_omega
  subst htG
  sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  -- Call 2: trace cycle `r0`
  have hcur1_eq : cur_1 = cur + 2 * lenG := by wr_omega
  subst hcur1_eq
  sep_step
  sep_step; have ha' : a = partStart cylPs (9 + r0) :=
    ha.trans (lpCS_ps_get_eq cylPs (i := 9 + r0) (by wr_omega) (by wr_omega) _); subst ha'; clear ha
  sep_step; have hb' : b = partStart cylPs (9 + r0 + 1) :=
    hb_1.trans (lpCS_ps_get_eq cylPs (i := 9 + r0 + 1) (by wr_omega) (by wr_omega) _); subst hb'; clear hb_1
  sep_step
  have hlen2' : len = lenR0 := by
    rw [hlen, partStart_succ cylPs (i := 9 + r0) (by wr_omega), hCR0_v]; wr_omega
  subst hlen2'; clear hlen
  sep_step; have he' : e = partStart cylPs (9 + s + r0) :=
    he.trans (lpCS_ps_get_eq cylPs (i := 9 + s + r0) (by wr_omega) (by wr_omega) _); subst he'; clear he
  sep_step; sep_step; sep_step; sep_step; sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_apply (lp_encParts_focus2 pCyl cylPs (i := 9 + r0) (j := 9 + s + r0) (by wr_omega) (by wr_omega))
  rw [hCR0_v, hCR0_e]
  sep_step from ⟨I.C ⟨r0, hr0⟩, lcNodeMaskDet I.T.map nG, lcEdgeCellTabDet I.R.cells mG,
    lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * s + 2 * K + k) []⟩
  rw [← hCR0_v, ← hCR0_e]
  sep_apply (lp_encParts_focus2 pCyl cylPs (i := 9 + r0) (j := 9 + s + r0) (by wr_omega) (by wr_omega)).symm
  have hgamR0 : traceCycleDet (I.C ⟨r0, hr0⟩) (fun v => decide ((lcNodeMaskDet I.T.map nG).getD v 0 ≠ 0))
      (fun e => (lcEdgeCellTabDet I.R.cells mG).getD e 0)
      (chordLookup10 (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * s + 2 * K + k) [])) =
      (I.T.fullTrace I.hR (I.hN.grounded ⟨r0, hr0⟩) (I.hN.avoids_center ⟨r0, hr0⟩)).map Fin.val :=
    htrR0.2.2.2.1.trans htrR0.2.2.2.2
  have htR0 : t = (I.T.fullTrace I.hR (I.hN.grounded ⟨r0, hr0⟩) (I.hN.avoids_center ⟨r0, hr0⟩)).length := by
    have h1 := congrArg List.length hgamR0
    simp only [traceCycleDet, List.length_map, List.length_range] at h1
    wr_omega
  subst htR0
  sep_step
  dsimp only [List.set_cons_succ, List.set_cons_zero]
  rw [hgamG, hgamR0]
  sep_apply (Assn.list_append (cur + lenG) _ _)
  sep_apply (Assn.list_append (cur + 2 * lenG + lenR0) _ _)
  have hpTmp_eq : pTmp = cur + 2 * lenG := by wr_omega
  subst hpTmp_eq
  have hcur1_eq : cur_1 = cur + 2 * lenG + lenR0 := by wr_omega
  subst hcur1_eq
  rw [hCG_v, hCR0_v]
  refine SE.ret (v := cur + 2 * lenG + lenR0 + lenR0) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropSetupCSpec]
  wr_set Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨g, hg⟩) (I.hN.avoids_center ⟨g, hg⟩)
  wr_set Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨r0, hr0⟩) (I.hN.avoids_center ⟨r0, hr0⟩)
  have hFg_le : Fg.length ≤ lenG := lpCS_fullTrace_len_le I hpre ⟨g, hg⟩
  have hFr0_le : Fr0.length ≤ lenR0 := lpCS_fullTrace_len_le I hpre ⟨r0, hr0⟩
  have hidxG_le : (traceCycleNodeIdxs (I.C ⟨g, hg⟩)
      (fun v => decide ((lcNodeMaskDet I.T.map nG).getD v 0 ≠ 0))).length ≤ lenG := by
    simpa [traceCycleNodeIdxs] using
      (List.length_filter_le (fun i => decide ((lcNodeMaskDet I.T.map nG).getD ((I.C ⟨g, hg⟩).verts.getD i 0) 0 ≠ 0))
        (List.range lenG)).trans_eq List.length_range
  have hidxR0_le : (traceCycleNodeIdxs (I.C ⟨r0, hr0⟩)
      (fun v => decide ((lcNodeMaskDet I.T.map nG).getD v 0 ≠ 0))).length ≤ lenR0 := by
    simpa [traceCycleNodeIdxs] using
      (List.length_filter_le (fun i => decide ((lcNodeMaskDet I.T.map nG).getD ((I.C ⟨r0, hr0⟩).verts.getD i 0) 0 ≠ 0))
        (List.range lenR0)).trans_eq List.length_range
  let idxG := traceCycleNodeIdxs (I.C ⟨g, hg⟩) (fun v => decide ((lcNodeMaskDet I.T.map nG).getD v 0 ≠ 0))
  let idxR0 := traceCycleNodeIdxs (I.C ⟨r0, hr0⟩) (fun v => decide ((lcNodeMaskDet I.T.map nG).getD v 0 ≠ 0))
  let QC : Assn :=
    Assn.list cur (idxG ++ List.replicate (lenG - idxG.length) 0) *
    Assn.list (cur + lenG + (Fg.map Fin.val).length) (List.replicate (lenG - (Fg.map Fin.val).length) 0) *
    Assn.list (cur + 2 * lenG) (idxR0 ++ List.replicate (lenR0 - idxR0.length) 0) *
    Assn.list (cur + 2 * lenG + lenR0 + (Fr0.map Fin.val).length) (List.replicate (lenR0 - (Fr0.map Fin.val).length) 0)
  have hQC_blk : Assn.list (cur + lenG) (Fg.map Fin.val) *
      Assn.list (cur + 2 * lenG + lenR0) (Fr0.map Fin.val) * QC ≤
        Assn.block cur (lpCropSetupCSpace ⟨I, hg, hr0, pNode0, pEdge0, pChord0⟩) := by
    have h0 : Assn.list cur (idxG ++ List.replicate (lenG - idxG.length) 0) ≤ Assn.block cur lenG :=
      Assn.list_le_block (by rw [List.length_append, List.length_replicate]; exact Nat.add_sub_of_le hidxG_le)
    have h1 : Assn.list (cur + lenG) (Fg.map Fin.val) *
        Assn.list (cur + lenG + (Fg.map Fin.val).length) (List.replicate (lenG - (Fg.map Fin.val).length) 0) ≤
        Assn.block (cur + lenG) lenG := by
      rw [← Assn.list_append]
      exact Assn.list_le_block (by rw [List.length_append, List.length_replicate, List.length_map]; exact Nat.add_sub_of_le hFg_le)
    have h2 : Assn.list (cur + 2 * lenG) (idxR0 ++ List.replicate (lenR0 - idxR0.length) 0) ≤
        Assn.block (cur + 2 * lenG) lenR0 :=
      Assn.list_le_block (by rw [List.length_append, List.length_replicate]; exact Nat.add_sub_of_le hidxR0_le)
    have h3 : Assn.list (cur + 2 * lenG + lenR0) (Fr0.map Fin.val) *
        Assn.list (cur + 2 * lenG + lenR0 + (Fr0.map Fin.val).length) (List.replicate (lenR0 - (Fr0.map Fin.val).length) 0) ≤
        Assn.block (cur + 2 * lenG + lenR0) lenR0 := by
      rw [← Assn.list_append]
      exact Assn.list_le_block (by rw [List.length_append, List.length_replicate, List.length_map]; exact Nat.add_sub_of_le hFr0_le)
    rw [lpCS_rearrC, show lpCropSetupCSpace ⟨I, hg, hr0, pNode0, pEdge0, pChord0⟩ = lenG + lenG + lenR0 + lenR0 by wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' h0 h1 (by wr_omega)) h2 (by wr_omega)) h3 (by wr_omega)
  rw [hcyl_def]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of pCyl (Assn.le_iSup_of hp_1 (Assn.le_iSup_of cur (Assn.le_iSup_of QC le_rfl)))) le_rfl)
  dsimp only [QC, idxG, idxR0] at hQC_blk ⊢
  sep_entail

/-! ## 2. Combined Setup Procedure (`lpCropSetup`) -/

@[expose] public section

/-- Combined Stage (a) setup: calls `lpCropSetupA`, `lpCropSetupB`, `lpCropSetupC`,
writes `lpCropSetupDesc` at `hp`, and returns the next free heap pointer. -/
wram_def lpCropSetup (setupAP setupBP setupCP : ℕ) (p, c, inPtr, inLen, hp) {
  a := mem[inPtr + 1]
  pCyl := inPtr + a
  cur := setupAP(pCyl, hp)
  cur := setupBP(pCyl, hp, cur, inLen)
  cur := setupCP(p, c, pCyl, hp, cur)
  return cur
}

/-- Specification of `lpCropSetup`. -/
def lpCropSetupSpec (w : ℕ) : Spec (Lemma107PlanarInput × ℕ) where
  pre := fun ⟨I, rem⟩ args =>
    let E := I.enc.length
    ⨆ (inPtr : ℕ) (hp : ℕ),
      ⌜args = [I.p, I.c, inPtr, E, hp] ∧ I.Pre lemma107PlanarD ∧
        inPtr + E < 2 ^ w ∧ hp + lpCropSetupSpace E + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc * Assn.free hp (lpCropSetupSpace E + rem)
  post := fun ⟨I, rem⟩ args ret =>
    ⨆ (inPtr : ℕ) (hp : ℕ)
      (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s)
      (pt : LpCropSetupPtrs) (Q : Assn),
      let E := I.enc.length
      ⌜args = [I.p, I.c, inPtr, E, hp] ∧ pt.pSD = hp ∧
        hp ≤ ret ∧ ret ≤ hp + lpCropSetupSpace E ∧ pt.Fits I hg hr0 w ∧
        lpCropSetupTabs I pt hg hr0 * Q ≤ Assn.block hp (ret - hp)⌝ *
      Assn.list inPtr I.enc * lpCropSetupTabs I pt hg hr0 * Q *
      Assn.free ret (hp + lpCropSetupSpace E - ret + rem)

end

private lemma lpCS_rearrAll (d0 t0 t1 t2 tl tln pf po vf vo ef eo sh rg rr d3 nd qa ed ch qb qc : Assn) :
    (d0 * t0 * t1 * t2 * tl * tln * pf * po * vf * vo * ef * eo * sh * rg * rr) *
      (d3 * nd * qa * ed * ch * qb * qc) =
    (d0 * d3) * (tln * t0 * t1 * t2 * tl * nd * qa) *
      (pf * po * vf * vo * ef * eo * ed * ch * sh * qb) * (rg * rr * qc) := by ac_rfl

private lemma lpCS_fits_helper {hp E F nG mG nc lenG lenR0 fgL fr0L W : ℕ}
    (hW : hp + (36 * E + 40) < W)
    (hF : F ≤ E) (hn : nG ≤ E) (hm : mG ≤ E) (hnc : nc ≤ E)
    (hg : lenG ≤ E) (hr0 : lenR0 ≤ E) (hfg : fgL ≤ lenG) (hfr0 : fr0L ≤ lenR0) :
    let curA := hp + 27 + (8 * F + nG)
    let curB := curA + (3 * E + 19 * nc + 3 + mG)
    let pEdgeB := curA + 2 * nc + E + nc + 1 + E + nc + 1 + E + 4 * nc + 1
    hp + 24 < W ∧
    hp + 27 + 4 * F + F < W ∧ hp + 27 + 5 * F + F < W ∧
    hp + 27 + 6 * F + F < W ∧ hp + 27 + 7 * F + F < W ∧
    hp + 27 + 3 * F + F < W ∧
    curA + 2 * nc + E < W ∧ curA + 2 * nc + E + nc + 1 < W ∧
    curA + 2 * nc + E + nc + 1 + E < W ∧ curA + 2 * nc + E + nc + 1 + E + nc + 1 < W ∧
    curA + 2 * nc + E + nc + 1 + E + nc + 1 + E < W ∧
    curA + 2 * nc + E + nc + 1 + E + nc + 1 + E + nc + 1 < W ∧
    pEdgeB + mG + 10 * nc + nc < W ∧
    curB + lenG + fgL < W ∧ curB + 2 * lenG + lenR0 + fr0L < W := by
  dsimp only
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

set_option maxHeartbeats 1600000 in
public theorem lpCropSetup_meets {w : ℕ} {prog : Program}
    {fn setupAP setupBP setupCP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropSetup setupAP setupBP setupCP))
    (hA : Meets w prog setupAP ((lpCropSetupASpec w).withCost fun I _ =>
      lpCropSetupACost I.T.map.F I.S.graph.n))
    (hB : Meets w prog setupBP ((lpCropSetupBSpec w).withCost fun I _ =>
      lpCropSetupBCost I.enc.length))
    (hC : Meets w prog setupCP ((lpCropSetupCSpec w).withCost fun x _ =>
      lpCropSetupCCost x.I.enc.length)) :
    Meets w prog fn ((lpCropSetupSpec w).withCost fun x _ => lpCropSetupCost x.1.enc.length) := by
  sep_enter ⟨I, rem⟩ with hpre hinFit hhpFit
  dsimp only [lpCropSetupCost, lpCropSetupACost, lpCropSetupBCost, lpCropSetupCCost]
  have hb : PlanarInputBounds I := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set E := I.enc.length with hE_def
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P with hcyl_def
  wr_set F := I.T.map.F; wr_set nG := I.S.graph.n; wr_set mG := I.S.graph.m; wr_set nc := I.R.cells.length
  wr_set lenG := (I.C ⟨I.c + Wall.lemma106L I.p + 1, rf.hg_lt⟩).verts.length
  wr_set lenR0 := (I.C ⟨I.c + 1, rf.hr0_lt⟩).verts.length
  have hE10 : 10 ≤ E := hb.hE_pos
  have hF_le : F ≤ E := hb.hF; have hn_le : nG ≤ E := hb.hn
  have hm_le : mG ≤ E := hb.hm; have hnc_le : nc ≤ E := hb.hnc
  have hlenG_le : lenG ≤ E := hb.hring_v ⟨I.c + Wall.lemma106L I.p + 1, rf.hg_lt⟩
  have hlenR0_le : lenR0 ≤ E := hb.hring_v ⟨I.c + 1, rf.hr0_lt⟩
  have h10w : 10 < 2 ^ w := by dsimp [lpCropSetupSpace] at hhpFit; wr_omega
  have hIpL : I.parts.length = 7 := lpCS_I_parts_len I
  have hE_enc : I.enc = encParts I.parts := rfl
  have hP0_eq : I.parts.getD 0 [] = encParts cylPs := lpCS_cyl_part_eq I
  have hP0_eq' : I.parts[0]?.getD [] = encParts cylPs := by
    rw [← List.getD_eq_getElem?_getD]; exact hP0_eq
  have hstCyl : ∀ h : 1 < I.enc.length, I.enc[1]'h = partStart I.parts 0 := fun h => by
    rw [← List.getD_eq_getElem _ 0 h]; exact encParts_getD_start I.parts (i := 0) (by wr_omega)
  wr_set szA := 8 * F + nG
  wr_set szB := lpCropSetupBSpace E nc mG
  wr_set curA := hp_1 + 27 + szA
  wr_set curB := curA + szB
  wr_set pEdgeB := curA + 2 * nc + E + nc + 1 + E + nc + 1 + E + 4 * nc + 1
  let cIn : LpCropSetupCInput := ⟨I, rf.hg_lt, rf.hr0_lt, hp_1 + 27 + 8 * F, pEdgeB, pEdgeB + mG⟩
  wr_set szC := lpCropSetupCSpace cIn
  wr_set curC := curB + szC
  have hsz_tot : 27 + szA + szB + szC ≤ lpCropSetupSpace E := by
    dsimp [szA, szB, szC, cIn, lpCropSetupBSpace, lpCropSetupCSpace, lpCropSetupSpace]; wr_omega
  have hcurA_fit : hp_1 + 27 + szA < 2 ^ w := by wr_omega
  have hcurB_fit : curA + lpCropSetupBSpace I.enc.length I.R.cells.length I.S.graph.m < 2 ^ w := by
    change curA + szB < 2 ^ w; dsimp [curA]; wr_omega
  have hcurC_fit : curB + szC < 2 ^ w := by dsimp [curB, curA]; wr_omega
  have hps0_le : partStart I.parts 0 + (encParts cylPs).length ≤ E := by
    have := partStart_add_le I.parts (i := 0) (by wr_omega)
    have hL := encParts_length I.parts
    rw [hP0_eq] at this; rw [hE_def, hE_enc, hL]; wr_omega
  -- Split `Assn.free hp_1` into the 7 descriptor slices + A/B/C arenas + trailing free
  sep_apply (show Assn.free hp_1 (lpCropSetupSpace E + rem) =
      Assn.free hp_1 5 * Assn.free (hp_1 + 5) 7 * Assn.free (hp_1 + 12) 2 *
      Assn.free (hp_1 + 14) 8 * Assn.free (hp_1 + 22) 2 *
      Assn.free (hp_1 + 24) 1 * Assn.free (hp_1 + 25) 2 *
      Assn.free (hp_1 + 27) szA * Assn.free curA szB * Assn.free curB szC *
      Assn.free curC (hp_1 + lpCropSetupSpace E - curC + rem) by
    symm; repeat rw [lpCS_fstep (by wr_omega)]
    congr 1; wr_omega)
  -- Focus `encParts cylPs`
  sep_step; have ha' : a = partStart I.parts 0 := ha.trans (hstCyl _); subst ha'; clear ha
  sep_step
  have hpCylFit : pCyl + (encParts cylPs).length < 2 ^ w := by
    have := partStart_add_le I.parts (i := 0) (by wr_omega)
    have hL := encParts_length I.parts
    rw [hP0_eq] at this; rw [hE_def, hE_enc, hL] at hinFit; wr_omega
  sep_apply (show Assn.list inPtr I.enc =
      Assn.list inPtr (I.enc.take (partStart I.parts 0)) *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (pCyl + (encParts cylPs).length)
        (I.enc.drop (partStart I.parts 0 + (encParts cylPs).length)) by
    simpa [hE_enc, hP0_eq', hpCyl] using lp_encParts_focus inPtr I.parts (i := 0) (by wr_omega))
  -- Call A
  sep_step from I
  have hcurA : cur = curA := by dsimp [curA, szA]; wr_omega
  subst hcurA
  -- Call B
  sep_step from I
  have hcurB : cur = curB := by dsimp [curB, szB]; wr_omega
  subst hcurB
  -- Join `[pNode]` and `[pEdge, pChord]` for Call C
  have hpEdge_fit : pEdgeB + mG + 10 * nc < 2 ^ w := by
    dsimp [pEdgeB, curA, szA]; dsimp [lpCropSetupSpace] at hhpFit; wr_omega
  have hpEdge_fit1 : pEdgeB + I.S.graph.m < 2 ^ w := by dsimp [mG] at hpEdge_fit; wr_omega
  have hcIn_n : cIn.pNode + cIn.I.S.graph.n < 2 ^ w := by dsimp [cIn]; wr_omega
  have hcIn_e : cIn.pEdge + cIn.I.S.graph.m < 2 ^ w := hpEdge_fit1
  have hcIn_c : cIn.pChord + 10 * cIn.I.R.cells.length < 2 ^ w := by
    dsimp [cIn, mG, nc] at hpEdge_fit ⊢; wr_omega
  have hcurC_le : curC ≤ hp_1 + lpCropSetupSpace E := by
    dsimp [curC, curB, curA]; wr_omega
  sep_apply (show Assn.list (hp_1 + 24) [hp_1 + 27 + 8 * F] *
      Assn.list (hp_1 + 25) [pEdgeB, pEdgeB + mG] =
      Assn.list (hp_1 + 24) [hp_1 + 27 + 8 * F, pEdgeB, pEdgeB + mG] by
    rw [show hp_1 + 25 = (hp_1 + 24) + [hp_1 + 27 + 8 * F].length by simp, ← Assn.list_append]; rfl)
  -- Call C
  sep_step from cIn
  have hcurC : cur = curC := by dsimp [curC, szC]; wr_omega
  subst hcurC
  -- Unfocus `I.enc`
  sep_apply (show Assn.list inPtr (I.enc.take (partStart I.parts 0)) *
      Assn.list pCyl (encParts cylPs) *
      Assn.list (pCyl + (encParts cylPs).length)
        (I.enc.drop (partStart I.parts 0 + (encParts cylPs).length)) =
      Assn.list inPtr I.enc by
    simpa [hE_enc, hP0_eq', hpCyl] using (lp_encParts_focus inPtr I.parts (i := 0) (by wr_omega)).symm)
  -- Reassemble the 24-word descriptor `lpCropSetupDesc` from its 5 contiguous slices
  let pt : LpCropSetupPtrs :=
    { pSD := hp_1
      pT0 := hp_1 + 27 + 4 * F, pT1 := hp_1 + 27 + 5 * F
      pT2 := hp_1 + 27 + 6 * F, pLab := hp_1 + 27 + 7 * F, pLbN := hp_1 + 27 + 3 * F
      pPF := curA + 2 * nc, pPO := curA + 2 * nc + E
      pVF := curA + 2 * nc + E + nc + 1, pVO := curA + 2 * nc + E + nc + 1 + E
      pEF := curA + 2 * nc + E + nc + 1 + E + nc + 1
      pEO := curA + 2 * nc + E + nc + 1 + E + nc + 1 + E
      pShrunk := pEdgeB + mG + 10 * nc
      pRawG := curB + lenG, pRawR0 := curB + 2 * lenG + lenR0 }
  sep_apply (show Assn.list hp_1 [pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLbN] *
      Assn.list (hp_1 + 5) [pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO, pt.pShrunk] *
      Assn.list (hp_1 + 12) [pt.pRawG, pt.pRawR0] *
      Assn.list (hp_1 + 14) [I.s, I.K, nc, nG, mG, F, I.T.outerFlag.1, I.T.centerFlag.1] *
      Assn.list (hp_1 + 22) [_, _] =
      Assn.list hp_1 (lpCropSetupDesc I pt rf.hg_lt rf.hr0_lt) by
    rw [show hp_1 + 5 = hp_1 + [pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLbN].length by simp, ← Assn.list_append]
    rw [show hp_1 + 12 = hp_1 + ([pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLbN] ++
      [pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO, pt.pShrunk]).length by simp, ← Assn.list_append]
    rw [show hp_1 + 14 = hp_1 + (([pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLbN] ++
      [pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO, pt.pShrunk]) ++ [pt.pRawG, pt.pRawR0]).length by simp,
      ← Assn.list_append]
    rw [show hp_1 + 22 = hp_1 + ((([pt.pT0, pt.pT1, pt.pT2, pt.pLab, pt.pLbN] ++
      [pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO, pt.pShrunk]) ++ [pt.pRawG, pt.pRawR0]) ++
      [I.s, I.K, nc, nG, mG, F, I.T.outerFlag.1, I.T.centerFlag.1]).length by simp, ← Assn.list_append]
    rfl)
  refine SE.ret (v := curC) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropSetupSpec]
  -- Build combined `Q` and prove `lpCropSetupTabs * Q ≤ Assn.block hp_1 (curC - hp_1)`
  let Q : Assn :=
    Assn.list (hp_1 + 24) [hp_1 + 27 + 8 * F, pEdgeB, pEdgeB + mG] *
    Assn.list (hp_1 + 27 + 8 * F) (lcNodeMaskDet I.T.map nG) * QA *
    Assn.list pEdgeB (lcEdgeCellTabDet I.R.cells mG) *
    Assn.list (pEdgeB + mG)
      (lcChordTabDet I.R.cells fun k => cylPs.getD (9 + 3 * I.s + 2 * I.K + k) []) * QB * QC
  have hQ_blk : lpCropSetupTabs I pt rf.hg_lt rf.hr0_lt * Q ≤ Assn.block hp_1 (curC - hp_1) := by
    have hD24 : Assn.list hp_1 (lpCropSetupDesc I pt rf.hg_lt rf.hr0_lt) ≤ Assn.block hp_1 24 :=
      Assn.list_le_block rfl
    have hD3 : Assn.list (hp_1 + 24) [hp_1 + 27 + 8 * F, pEdgeB, pEdgeB + mG] ≤ Assn.block (hp_1 + 24) 3 :=
      Assn.list_le_block rfl
    have hD27 : Assn.list hp_1 (lpCropSetupDesc I pt rf.hg_lt rf.hr0_lt) *
        Assn.list (hp_1 + 24) [hp_1 + 27 + 8 * F, pEdgeB, pEdgeB + mG] ≤ Assn.block hp_1 27 :=
      lpCS_bstep hD24 hD3
    dsimp only [lpCropSetupTabs, pt, Q]
    rw [lpCS_rearrAll, show curC - hp_1 = 27 + szA + szB + szC by wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' hD27 (by assumption) (by wr_omega))
      (by assumption) (by wr_omega)) (by assumption) (by wr_omega)
  have hFg_le : (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, rf.hg_lt⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, rf.hg_lt⟩)).length ≤ lenG :=
    lpCS_fullTrace_len_le I hpre ⟨I.c + Wall.lemma106L I.p + 1, rf.hg_lt⟩
  have hFr0_le : (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, rf.hr0_lt⟩)
      (I.hN.avoids_center ⟨I.c + 1, rf.hr0_lt⟩)).length ≤ lenR0 :=
    lpCS_fullTrace_len_le I hpre ⟨I.c + 1, rf.hr0_lt⟩
  have hfits : pt.Fits I rf.hg_lt rf.hr0_lt w := by
    have hW : hp_1 + (36 * E + 40) < 2 ^ w := by dsimp [lpCropSetupSpace] at hhpFit; wr_omega
    simpa only [LpCropSetupPtrs.Fits, pt, pEdgeB, curB, curA, szA, szB, lpCropSetupBSpace,
      E, F, nG, mG, nc, lenG, lenR0] using
      lpCS_fits_helper hW hF_le hn_le hm_le hnc_le hlenG_le hlenR0_le hFg_le hFr0_le
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of inPtr (Assn.le_iSup_of hp_1 (Assn.le_iSup_of rf.hg_lt
      (Assn.le_iSup_of rf.hr0_lt (Assn.le_iSup_of pt (Assn.le_iSup_of Q le_rfl)))))) le_rfl)
  dsimp only [lpCropSetupTabs, pt, Q] at hQ_blk ⊢
  sep_entail
  unfold lpCropSetupACost lpCropSetupBCost lpCropSetupCCost
  dsimp only [cIn]
  wr_omega

end MinorDecomp
