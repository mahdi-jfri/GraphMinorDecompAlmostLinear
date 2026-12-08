/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertStrip
public import MinorDecomp.Nest.BandAlgoStripRectCert
public import MinorDecomp.Nest.Lemma107LetterCrossPrep
import all MinorDecomp.Nest.BandAlgoRectCutMath
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import all MinorDecomp.Nest.BandAlgoStripRectCert
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2b Rectangle Lift Lemmas (`BandAlgoLetterCrossCertRectPre`)

Provides the Stage 2b certificate structure `LetterCrossRectCert`, cell lifting `liftCell`,
node-relabeling helpers (`mem_lcNodeList_iff`, `relabelNodeMap_congr`, `relabelNodeMap_isNode_iff`),
and the deterministic lift identity `letterCrossRectDet_eq_lift` relating `letterCrossRectDet` on
`S.graph` to the kind-independent `stripRectDet` on `cr.S_g.graph`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-- Lift a `Cell` along vertex/edge maps `(liftV, liftE)` keeping its face flag unchanged. -/
@[expose] def liftCell (liftV liftE : ℕ → ℕ) (c : Cell) : Cell :=
  { ports := c.ports.map liftV
    verts := c.verts.map liftV
    edges := c.edges.map liftE
    face := c.face }

/-- Certified Stage 2b bundle tying `letterCrossRectDet` to `LetterCrossPrep`. -/
structure LetterCrossRectCert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st) where
  prep : LetterCrossPrep idx.T idx.hR idx.arcChoice hn hs idx.hN hc_room
    (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩)
    (fun j => idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
    (fun j => idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
    Fin.elim0 (fun k => idx.P (idx.gap k)) sc.ext
  hM_rect : (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect =
    relabelNodeMap prep.rect.M_rect sc.ext.rc.emb.vEmb
  hf_rect : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect = prep.rect.f_rect.1
  hrectCells : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells =
    prep.rect.rectCells.map (liftCell sc.ext.rc.emb.vEmb sc.ext.rc.emb.eEmb)
  hrectVMask_len : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectVMask.length =
    idx.S.graph.n
  hrectVMask_iff : ∀ v < idx.S.graph.n,
    (letterCrossRectDet idx (letterCrossCropDet idx) st).rectVMask.getD v 0 ≠ 0 ↔
      v ∈ sc.ext.rc.emb.vEmb '' prep.rect.V_rect
  hrectEMask_len : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectEMask.length =
    idx.S.graph.m
  hrectEMask_iff : ∀ e < idx.S.graph.m,
    (letterCrossRectDet idx (letterCrossCropDet idx) st).rectEMask.getD e 0 ≠ 0 ↔
      e ∈ sc.ext.rc.emb.eEmb '' prep.rect.E_rect
  hx1 : (letterCrossRectDet idx (letterCrossCropDet idx) st).x1 = sc.ext.rc.emb.vEmb prep.rect.x1
  hxR : (letterCrossRectDet idx (letterCrossCropDet idx) st).xR = sc.ext.rc.emb.vEmb prep.rect.xR
  hyR : (letterCrossRectDet idx (letterCrossCropDet idx) st).yR = sc.ext.rc.emb.vEmb prep.rect.yR
  hy1 : (letterCrossRectDet idx (letterCrossCropDet idx) st).y1 = sc.ext.rc.emb.vEmb prep.rect.y1
  hinX : (letterCrossRectDet idx (letterCrossCropDet idx) st).inX =
    prep.rect.inX.map sc.ext.rc.emb.vEmb
  hinY : (letterCrossRectDet idx (letterCrossCropDet idx) st).inY =
    prep.rect.inY.map sc.ext.rc.emb.vEmb
  hinR : (letterCrossRectDet idx (letterCrossCropDet idx) st).inR =
    prep.rect.inR.map sc.ext.rc.emb.vEmb
  hinL : (letterCrossRectDet idx (letterCrossCropDet idx) st).inL =
    prep.rect.inL.map sc.ext.rc.emb.vEmb
  hrails_S_len : (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S.length = 8 * idx.n
  hrails_S : ∀ k : Fin (8 * idx.n),
    (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S.getD k.1 ⟨[], []⟩ =
      sc.ext.rc.emb.pushPath (sc.ext.st.rails k)

/-- Membership in `lcNodeList M` is equivalent to `M.IsNode`. -/
lemma mem_lcNodeList_iff (M : NodeMap) (v : ℕ) :
    v ∈ lcNodeList M ↔ M.IsNode v := by
  unfold lcNodeList
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, hsome⟩
    unfold NodeMap.labN at hsome
    rw [dite_eq_left hz] at hsome
    cases hlab : M.lab ⟨z, hz⟩ with
    | none => simp [hlab, labCode] at hsome
    | some u =>
      simp only [hlab, labCode, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Option.some.injEq] at hsome
      exact ⟨⟨z, hz⟩, hsome ▸ hlab⟩
  · rintro ⟨⟨z, hz⟩, hlab⟩
    refine ⟨z, hz, ?_⟩
    unfold NodeMap.labN
    rw [dite_eq_left hz, hlab]
    simp [labCode]

/-- Relabeling a node map depends only on values at its nodes. -/
lemma relabelNodeMap_congr (M : NodeMap) {f g : ℕ → ℕ}
    (hfg : ∀ v, M.IsNode v → f v = g v) :
    relabelNodeMap M f = relabelNodeMap M g := by
  cases M with | mk toMap lab =>
  simp only [relabelNodeMap, NodeMap.mk.injEq, true_and]
  apply heq_of_eq
  funext z
  cases h : lab z with
  | none => rfl
  | some v => simp only [Option.map_some, hfg v ⟨z, h⟩]

/-- Nodes of `relabelNodeMap M f` are the `f`-images of nodes of `M`. -/
lemma relabelNodeMap_isNode_iff (M : NodeMap) (f : ℕ → ℕ) (v : ℕ) :
    (relabelNodeMap M f).IsNode v ↔ ∃ u, M.IsNode u ∧ f u = v := by
  constructor
  · rintro ⟨z, hz⟩
    simp only [relabelNodeMap, Option.map_eq_some_iff] at hz
    obtain ⟨u, hu, rfl⟩ := hz; exact ⟨u, ⟨z, hu⟩, rfl⟩
  · rintro ⟨u, ⟨z, hz⟩, rfl⟩
    exact ⟨z, by simp [relabelNodeMap, hz]⟩

/-- Composing `embV`/`embE` with `(liftV, liftE)` lifts `stripRectPeelDet` into `lcRectPeelStage`. -/
lemma lcRectPeelStage_eq_lift (G : Graph) (cells_st : List Cell) (faceAs_st : List ℕ)
    (M_rim : NodeMap) (r_rim : Fin M_rim.F) (lenX i1 iR jR j1 : ℕ)
    (trR trL : List ℕ × List ℕ) (embV embE liftV liftE : ℕ → ℕ) :
    let res1 := stripRectPeelDet cells_st faceAs_st M_rim r_rim lenX i1 iR jR j1 trR trL embV embE
    let res2 := lcRectPeelStage G cells_st faceAs_st M_rim r_rim lenX i1 iR jR j1 trR trL
      (fun u => liftV (embV u)) (fun i => liftE (embE i))
    res2.1 = relabelNodeMap res1.1 liftV ∧
    res2.2.1 = res1.2.1 ∧
    res2.2.2.1 = res1.2.2.1.map (liftCell liftV liftE) ∧
    res2.2.2.2.1 = markListMask G.n (lcNodeList res2.1 ++ res2.2.2.1.flatMap Cell.verts) ∧
    res2.2.2.2.2.1 = markListMask G.m (res2.2.2.1.flatMap Cell.edges) ∧
    res2.2.2.2.2.2.1 = res1.2.2.2.1.map liftV ∧
    res2.2.2.2.2.2.2 = res1.2.2.2.2.map liftV := by
  unfold stripRectPeelDet lcRectPeelStage
  dsimp only
  refine ⟨?_, rfl, ?_, rfl, rfl, (List.map_map).symm, (List.map_map).symm⟩
  · unfold rectPeelMapDet relabelNodeMap
    dsimp only
    congr 1; funext z
    cases (concretePeelMap M_rim _ _).lab z <;> rfl
  · unfold rectKeptCellsDet liftCell
    rw [List.map_map]
    apply List.map_congr_left; intro k _
    simp only [Function.comp_apply, List.map_map]; rfl

private lemma stripRectDet_eq_of (G : Graph) (M_V M_E X' Y' : List ℕ) (R_sub : Rendition)
    (railL railR : Path) (hOut : R_sub.outer < R_sub.map.F)
    (S_sub : Society) (hS : S_sub = stripRenumberedSociety G M_V M_E X' Y')
    (cs₁ : List ℕ) (hcs : cs₁ = findRimCornersDet R_sub.map ⟨R_sub.outer, hOut⟩ S_sub.sites)
    (M₁ : NodeMap) (hM1 : M₁ = R_sub.map.rimFold cs₁)
    (M_tr : NodeMap) (hMtr : M_tr = stripTracedMapDet R_sub cs₁)
    (hftr : R_sub.map.F + 2 < M_tr.F)
    (M_rim : NodeMap)
    (hMrim : M_rim = M_tr.rimFold (findRimCornersDet M_tr ⟨R_sub.map.F + 2, hftr⟩ S_sub.sites))
    (hrim : M_tr.F + 2 < M_rim.F)
    (origV origE : List ℕ) (hoV : origV = subOrigV G.n (markPred M_V))
    (hoE : origE = maskOrigE G M_E)
    (vInv eInv : ℕ → ℕ)
    (hvI : vInv = fun v => (ascInvTable G.n origV).getD v 0)
    (heI : eInv = fun e => (ascInvTable G.m origE).getD e 0)
    (embV embE : ℕ → ℕ)
    (heV : embV = fun u => origV.getD u 0)
    (heE : embE = fun i => origE.getD i 0)
    (i1 iR jR j1 : ℕ)
    (hi1 : i1 = X'.idxOf railL.first) (hiR : iR = X'.idxOf railR.first)
    (hjR : jR = Y'.idxOf railR.last) (hj1 : j1 = Y'.idxOf railL.last)
    (cells_tr : List Cell)
    (hctr : cells_tr = Cell.mk [] [] []
      (if hd : R_sub.map.F + 2 < M₁.F then (M₁.t2 ⟨R_sub.map.F + 2, hd⟩).1 else 0) :: R_sub.cells)
    (faceAs_st : List ℕ) (hfa : faceAs_st = lcRefineFaceAs M₁.F M_tr cells_tr 0)
    (trR trL : List ℕ × List ℕ)
    (htrR : trR = tracePathDet (pullPath vInv eInv railR) (lcIsNodeFn M_tr S_sub.graph.n)
      (lcEdgeCellFn R_sub.cells S_sub.graph.m)
      (fun k a b => lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b))
    (htrL : trL = tracePathDet (pullPath vInv eInv railL).reverse (lcIsNodeFn M_tr S_sub.graph.n)
      (lcEdgeCellFn R_sub.cells S_sub.graph.m)
      (fun k a b => lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b)) :
    let res := stripRectPeelDet R_sub.cells faceAs_st M_rim ⟨M_tr.F + 2, hrim⟩ X'.length
      i1 iR jR j1 trR trL embV embE
    stripRectDet G M_V M_E X' Y' R_sub railL railR =
      { M_rect := res.1, f_rect := res.2.1, rectCells := res.2.2.1
        x1 := railL.first, xR := railR.first, yR := railR.last, y1 := railL.last
        inX := (X'.drop (i1 + 1)).take (iR - i1 - 1)
        inY := (Y'.drop (jR + 1)).take (j1 - jR - 1)
        inR := res.2.2.2.1, inL := res.2.2.2.2 } := by
  subst hS hcs hM1 hMtr hMrim hoV hoE hvI heI heV heE hi1 hiR hjR hj1 hctr hfa htrR htrL
  unfold stripRectDet
  rw [dite_eq_left hOut, dite_eq_left hftr, dite_eq_left hrim]

private lemma letterCrossRectDet_eq_of (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut) (hOut : st.R_st.outer < st.R_st.map.F)
    (liftV liftE : ℕ → ℕ) (hlV : liftV = fun v => cr.keptV.getD v 0)
    (hlE : liftE = fun e => cr.keptE.getD e 0)
    (rails_g : List Path)
    (hrg : rails_g = (List.range (8 * idx.n)).map fun k =>
      let Z_g : Finset ℕ := (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
      let dOrig := delEdgeOrig cr.S_g.graph Z_g
      let P := st.Q_orig.paths.getD k (Path.mk [] [])
      let P_fix : Path := ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId cr.S_g.graph Z_g e) 0⟩
      if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse)
    (S_sub : Society)
    (hS : S_sub = stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse)
    (cs₁ : List ℕ) (hcs : cs₁ = findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩ S_sub.sites)
    (M₁ : NodeMap) (hM1 : M₁ = st.R_st.map.rimFold cs₁)
    (M_tr : NodeMap) (hMtr : M_tr = stripTracedMapDet st.R_st cs₁)
    (hftr : st.R_st.map.F + 2 < M_tr.F)
    (M_rim : NodeMap)
    (hMrim : M_rim = M_tr.rimFold (findRimCornersDet M_tr ⟨st.R_st.map.F + 2, hftr⟩ S_sub.sites))
    (hrim : M_tr.F + 2 < M_rim.F)
    (origV origE : List ℕ) (hoV : origV = subOrigV cr.S_g.graph.n (markPred st.M_V))
    (hoE : origE = maskOrigE cr.S_g.graph st.M_E)
    (vInv eInv : ℕ → ℕ)
    (hvI : vInv = fun v => (ascInvTable cr.S_g.graph.n origV).getD v 0)
    (heI : eInv = fun e => (ascInvTable cr.S_g.graph.m origE).getD e 0)
    (embV embE : ℕ → ℕ)
    (heV : embV = fun u => origV.getD u 0)
    (heE : embE = fun i => origE.getD i 0)
    (i1 iR jR j1 : ℕ)
    (hi1 : i1 = st.XQ.idxOf (rails_g.getD 1 (Path.mk [] [])).first)
    (hiR : iR = st.XQ.idxOf (rails_g.getD (8 * idx.n - 2) (Path.mk [] [])).first)
    (hjR : jR = st.YQ.reverse.idxOf (rails_g.getD (8 * idx.n - 2) (Path.mk [] [])).last)
    (hj1 : j1 = st.YQ.reverse.idxOf (rails_g.getD 1 (Path.mk [] [])).last)
    (cells_tr : List Cell)
    (hctr : cells_tr = Cell.mk [] [] []
      (if hd : st.R_st.map.F + 2 < M₁.F then (M₁.t2 ⟨st.R_st.map.F + 2, hd⟩).1 else 0) :: st.R_st.cells)
    (faceAs_st : List ℕ) (hfa : faceAs_st = lcRefineFaceAs M₁.F M_tr cells_tr 0)
    (trR trL : List ℕ × List ℕ)
    (htrR : trR = tracePathDet (pullPath vInv eInv (rails_g.getD (8 * idx.n - 2) (Path.mk [] [])))
      (lcIsNodeFn M_tr S_sub.graph.n) (lcEdgeCellFn st.R_st.cells S_sub.graph.m)
      (fun k a b => lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b))
    (htrL : trL = tracePathDet (pullPath vInv eInv (rails_g.getD 1 (Path.mk [] []))).reverse
      (lcIsNodeFn M_tr S_sub.graph.n) (lcEdgeCellFn st.R_st.cells S_sub.graph.m)
      (fun k a b => lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b)) :
    let res := lcRectPeelStage idx.S.graph st.R_st.cells faceAs_st M_rim ⟨M_tr.F + 2, hrim⟩
      st.XQ.length i1 iR jR j1 trR trL (fun u => liftV (embV u)) (fun i => liftE (embE i))
    let rails_S : List Path := rails_g.map fun P => ⟨P.verts.map liftV, P.edges.map liftE⟩
    letterCrossRectDet idx cr st =
      { Zl := (ascCompactList cr.S_g.graph.n st.M_Z).map liftV
        selAll := rails_g.map fun P => (cr.P_crop.paths.map Path.first).idxOf P.first
        rails_g := rails_g, rails_S := rails_S
        M_rect := res.1, f_rect := res.2.1, rectCells := res.2.2.1
        rectVMask := res.2.2.2.1, rectEMask := res.2.2.2.2.1
        x1 := (rails_S.getD 1 (Path.mk [] [])).first
        xR := (rails_S.getD (8 * idx.n - 2) (Path.mk [] [])).first
        yR := (rails_S.getD (8 * idx.n - 2) (Path.mk [] [])).last
        y1 := (rails_S.getD 1 (Path.mk [] [])).last
        inX := ((st.XQ.drop (i1 + 1)).take (iR - i1 - 1)).map liftV
        inR := res.2.2.2.2.2.1
        inY := ((st.YQ.reverse.drop (jR + 1)).take (j1 - jR - 1)).map liftV
        inL := res.2.2.2.2.2.2 } := by
  subst hlV hlE hrg hS hcs hM1 hMtr hMrim hoV hoE hvI heI heV heE hi1 hiR hjR hj1 hctr hfa htrR htrL
  unfold letterCrossRectDet
  rw [dite_eq_left hOut, dite_eq_left hftr, dite_eq_left hrim]

/-- Relates every peeled field of `letterCrossRectDet` to `stripRectDet` lifted along
`(cr.keptV, cr.keptE)`. -/
lemma letterCrossRectDet_eq_lift (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut) (hOut : st.R_st.outer < st.R_st.map.F)
    (M_tr M_rim : NodeMap)
    (hMtr : M_tr = stripTracedMapDet st.R_st
      (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
        (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites))
    (hftr : st.R_st.map.F + 2 < M_tr.F)
    (hMrim : M_rim = M_tr.rimFold (findRimCornersDet M_tr ⟨st.R_st.map.F + 2, hftr⟩
      (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites))
    (hrim : M_tr.F + 2 < M_rim.F) :
    let liftV (v : ℕ) : ℕ := cr.keptV.getD v 0
    let liftE (e : ℕ) : ℕ := cr.keptE.getD e 0
    let rc2 := letterCrossRectDet idx cr st
    let out := stripRectDet cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse st.R_st
      (rc2.rails_g.getD 1 (Path.mk [] [])) (rc2.rails_g.getD (8 * idx.n - 2) (Path.mk [] []))
    rc2.M_rect = relabelNodeMap out.M_rect liftV ∧
    rc2.f_rect = out.f_rect ∧
    rc2.rectCells = out.rectCells.map (liftCell liftV liftE) ∧
    rc2.rectVMask = markListMask idx.S.graph.n (lcNodeList rc2.M_rect ++ rc2.rectCells.flatMap Cell.verts) ∧
    rc2.rectEMask = markListMask idx.S.graph.m (rc2.rectCells.flatMap Cell.edges) ∧
    rc2.inR = out.inR.map liftV ∧
    rc2.inL = out.inL.map liftV ∧
    rc2.inX = out.inX.map liftV ∧
    rc2.inY = out.inY.map liftV ∧
    rc2.rails_S = rc2.rails_g.map (fun P => ⟨P.verts.map liftV, P.edges.map liftE⟩) := by
  intro liftV liftE rc2 out
  let rails_g : List Path := (List.range (8 * idx.n)).map fun k =>
    let Z_g : Finset ℕ := (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    let dOrig := delEdgeOrig cr.S_g.graph Z_g
    let P := st.Q_orig.paths.getD k (Path.mk [] [])
    let P_fix : Path := ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId cr.S_g.graph Z_g e) 0⟩
    if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse
  let S_sub := stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse
  let cs₁ := findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩ S_sub.sites
  let M₁ := st.R_st.map.rimFold cs₁
  let origV := subOrigV cr.S_g.graph.n (markPred st.M_V)
  let origE := maskOrigE cr.S_g.graph st.M_E
  let vInv := fun v => (ascInvTable cr.S_g.graph.n origV).getD v 0
  let eInv := fun e => (ascInvTable cr.S_g.graph.m origE).getD e 0
  let embV := fun u => origV.getD u 0
  let embE := fun i => origE.getD i 0
  let i1 := st.XQ.idxOf (rails_g.getD 1 (Path.mk [] [])).first
  let iR := st.XQ.idxOf (rails_g.getD (8 * idx.n - 2) (Path.mk [] [])).first
  let jR := st.YQ.reverse.idxOf (rails_g.getD (8 * idx.n - 2) (Path.mk [] [])).last
  let j1 := st.YQ.reverse.idxOf (rails_g.getD 1 (Path.mk [] [])).last
  let cells_tr : List Cell := Cell.mk [] [] []
    (if hd : st.R_st.map.F + 2 < M₁.F then (M₁.t2 ⟨st.R_st.map.F + 2, hd⟩).1 else 0) :: st.R_st.cells
  let faceAs_st := lcRefineFaceAs M₁.F M_tr cells_tr 0
  let trR := tracePathDet (pullPath vInv eInv (rails_g.getD (8 * idx.n - 2) (Path.mk [] [])))
    (lcIsNodeFn M_tr S_sub.graph.n) (lcEdgeCellFn st.R_st.cells S_sub.graph.m)
    (fun k a b => lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b)
  let trL := tracePathDet (pullPath vInv eInv (rails_g.getD 1 (Path.mk [] []))).reverse
    (lcIsNodeFn M_tr S_sub.graph.n) (lcEdgeCellFn st.R_st.cells S_sub.graph.m)
    (fun k a b => lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b)
  have h1 := letterCrossRectDet_eq_of idx cr st hOut liftV liftE rfl rfl rails_g rfl S_sub rfl
    cs₁ rfl M₁ rfl M_tr hMtr hftr M_rim hMrim hrim origV origE rfl rfl vInv eInv rfl rfl
    embV embE rfl rfl i1 iR jR j1 rfl rfl rfl rfl cells_tr rfl faceAs_st rfl trR trL rfl rfl
  have hrg : rc2.rails_g = rails_g := congrArg LetterCrossRectDet.rails_g h1
  have h2 := stripRectDet_eq_of cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse st.R_st
    (rc2.rails_g.getD 1 (Path.mk [] [])) (rc2.rails_g.getD (8 * idx.n - 2) (Path.mk [] []))
    hOut S_sub rfl cs₁ rfl M₁ rfl M_tr hMtr hftr M_rim hMrim hrim origV origE rfl rfl vInv eInv
    rfl rfl embV embE rfl rfl i1 iR jR j1 (by rw [hrg]) (by rw [hrg]) (by rw [hrg]) (by rw [hrg])
    cells_tr rfl faceAs_st rfl trR trL (by rw [hrg]) (by rw [hrg])
  change rc2 = _ at h1
  change out = _ at h2
  clear_value rc2 out
  rw [h1, h2]
  dsimp only
  have hp := lcRectPeelStage_eq_lift idx.S.graph st.R_st.cells faceAs_st M_rim ⟨M_tr.F + 2, hrim⟩
    st.XQ.length i1 iR jR j1 trR trL embV embE liftV liftE
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2,
    rfl, rfl, rfl⟩

end

end MinorDecomp
