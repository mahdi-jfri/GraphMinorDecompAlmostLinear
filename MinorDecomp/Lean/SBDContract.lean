module

public import MinorDecomp.Lean.SBDContractValid
import MinorDecomp.Wram.FastArithHook

/-!
# Contracting a tree edge: the move loop (Korhonen, Lemma 8.1)

Part of the program of Korhonen, Lemma 8.1 (`lem:superbdcontractalgo`), which contracts a tree
edge `ab` of a stored superbranch decomposition by moving the torso of the smaller node into the
larger one. This file proves `sbdContractFinalize_meets` and `sbdContractMoveLoop_meets`, the loop
that moves every half-edge of `u` onto `v`, with its cost. The step `sbdContractInto` is proved in
`SBDContractInto.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Move loop of Lemma 8.1: moves every remaining half-edge `h` of `u` onto `v`, copying its arena
hyperedge into `torso(v)` via `gMark` and deleting the old hyperedge, writing `[vNext', tLen']` to
`out2P` in time `O(remWork S uSl0 + 1)`. -/
wram_def sbdContractMoveLoop (copyGlobP unlinkHalfP linkHalfP addEdgeP delEdgeP : ℕ)
    (sbdDescP, u, v, vNext, tLen, touchedP, out2P) {
  hgDescP := mem[sbdDescP + 1]
  nEdgeHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hPrevP := mem[sbdDescP + 15]
  hNextP := mem[sbdDescP + 16]
  hTorsoEP := mem[sbdDescP + 17]
  vGlobP := mem[sbdDescP + 20]
  eToHP := mem[sbdDescP + 21]
  gMarkP := mem[sbdDescP + 22]
  h := mem[nEdgeHeadP + u]
  while 0 < h {
    heSrc := mem[hTorsoEP + h]
    z := unlinkHalfP(nEdgeHeadP, hNodeP, hPrevP, hNextP, h)
    z := linkHalfP(nEdgeHeadP, hNodeP, hPrevP, hNextP, v, h)
    heDst := addEdgeP(hgDescP)
    z := copyGlobP(hgDescP, vGlobP, gMarkP, touchedP, heSrc, heDst, vNext, tLen, out2P)
    vNext := mem[out2P]
    tLen := mem[out2P + 1]
    z := delEdgeP(hgDescP, heSrc)
    mem[hTorsoEP + h] := heDst
    mem[eToHP + heDst] := h
    h := mem[nEdgeHeadP + u]
  }
  mem[out2P] := vNext
  mem[out2P + 1] := tLen
  return 0
}

/-- O(1) metadata & root/parent finalization for directed contraction of `te = (u, v)`. -/
wram_def sbdContractFinalize
    (hdrP, nActiveP, nDegP, nSizeP, nParEdgeP, teActiveP, teAdhLenP, te, u, v, vNext) {
  root := mem[hdrP + 4]
  mem[hdrP + 3] := vNext
  mem[nActiveP + u] := 0
  mem[teActiveP + te] := 0
  du := mem[nDegP + u]
  dv := mem[nDegP + v]
  mem[nDegP + v] := dv + du - 2
  su := mem[nSizeP + u]
  sv := mem[nSizeP + v]
  al := mem[teAdhLenP + te]
  al2 := 2 * (1 + al)
  mem[nSizeP + v] := sv + su - al2
  if root == u {
    mem[hdrP + 4] := v
    mem[nParEdgeP + v] := 0
  } else {
    pv := mem[nParEdgeP + v]
    if pv == te {
      pu := mem[nParEdgeP + u]
      mem[nParEdgeP + v] := pu
    }
  }
  return v
}

/-- Input bundle for `sbdContractFinalize` (avoids nested 15-tuple `Prod` in `sep_step from`). -/
structure SBDContractFinIn where
  nn : ℕ
  tn : ℕ
  an : ℕ
  vn : ℕ
  root : ℕ
  nAct : List ℕ
  nDeg : List ℕ
  nSize : List ℕ
  nPar : List ℕ
  teAct : List ℕ
  teAdhL : List ℕ
  te : ℕ
  u : ℕ
  v : ℕ
  vNext : ℕ

def sbdContractFinalizeSpec (w : ℕ) : Spec SBDContractFinIn where
  pre := fun x args =>
    ⨆ (hdrP : ℕ) (nActP : ℕ) (nDegP : ℕ) (nSizeP : ℕ) (nParP : ℕ) (teActP : ℕ) (teAdhLP : ℕ),
      ⌜args = [hdrP, nActP, nDegP, nSizeP, nParP, teActP, teAdhLP, x.te, x.u, x.v, x.vNext] ∧
        x.u < x.nAct.length ∧ x.u < x.nDeg.length ∧ x.v < x.nDeg.length ∧
        x.u < x.nSize.length ∧ x.v < x.nSize.length ∧
        x.u < x.nPar.length ∧ x.v < x.nPar.length ∧
        x.te < x.teAct.length ∧ x.te < x.teAdhL.length ∧
        2 ≤ x.nDeg.getD x.v 0 + x.nDeg.getD x.u 0 ∧
        x.nDeg.getD x.v 0 + x.nDeg.getD x.u 0 < 2 ^ w ∧
        2 * (1 + x.teAdhL.getD x.te 0) ≤ x.nSize.getD x.v 0 + x.nSize.getD x.u 0 ∧
        x.nSize.getD x.v 0 + x.nSize.getD x.u 0 < 2 ^ w ∧
        hdrP + 5 < 2 ^ w ∧ nActP + x.nAct.length < 2 ^ w ∧ nDegP + x.nDeg.length < 2 ^ w ∧
        nSizeP + x.nSize.length < 2 ^ w ∧ nParP + x.nPar.length < 2 ^ w ∧
        teActP + x.teAct.length < 2 ^ w ∧ teAdhLP + x.teAdhL.length < 2 ^ w⌝ *
      Assn.list hdrP [x.nn, x.tn, x.an, x.vn, x.root] *
      Assn.list nActP x.nAct * Assn.list nDegP x.nDeg * Assn.list nSizeP x.nSize *
      Assn.list nParP x.nPar * Assn.list teActP x.teAct * Assn.list teAdhLP x.teAdhL
  post := fun x args r =>
    ⨆ (hdrP : ℕ) (nActP : ℕ) (nDegP : ℕ) (nSizeP : ℕ) (nParP : ℕ) (teActP : ℕ) (teAdhLP : ℕ),
      let root' := if x.root = x.u then x.v else x.root
      let nPar' := if x.root = x.u then x.nPar.set x.v 0
                   else if x.nPar.getD x.v 0 = x.te then x.nPar.set x.v (x.nPar.getD x.u 0) else x.nPar
      ⌜args = [hdrP, nActP, nDegP, nSizeP, nParP, teActP, teAdhLP, x.te, x.u, x.v, x.vNext] ∧ r = x.v⌝ *
      Assn.list hdrP [x.nn, x.tn, x.an, x.vNext, root'] *
      Assn.list nActP (x.nAct.set x.u 0) *
      Assn.list nDegP (x.nDeg.set x.v (x.nDeg.getD x.v 0 + x.nDeg.getD x.u 0 - 2)) *
      Assn.list nSizeP (x.nSize.set x.v (x.nSize.getD x.v 0 + x.nSize.getD x.u 0 - 2 * (1 + x.teAdhL.getD x.te 0))) *
      Assn.list nParP nPar' * Assn.list teActP (x.teAct.set x.te 0) * Assn.list teAdhLP x.teAdhL

theorem sbdContractFinalize_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdContractFinalize) :
    Meets w p f ((sbdContractFinalizeSpec w).withCost fun _ _ => 120) := by
  sep_enter x
    with huA huD hvD huS hvS huP hvP hteA hteL hdg2 hdgW hsz2 hszW hH hA hD hS hP hTA hTL
  rcases x with ⟨nn, tn, an, vn, root, nAct, nDeg, nSize, nPar, teAct, teAdhL, te, u, v, vNext⟩
  dsimp only at *
  have hdu_g : nDeg[u]'huD = nDeg.getD u 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huD]; rfl
  have hdv_g : nDeg[v]'hvD = nDeg.getD v 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvD]; rfl
  have hsu_g : nSize[u]'huS = nSize.getD u 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huS]; rfl
  have hsv_g : nSize[v]'hvS = nSize.getD v 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvS]; rfl
  have hal_g : teAdhL[te]'hteL = teAdhL.getD te 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hteL]; rfl
  sep_apply (sbd_list_five_eq hdrP nn tn an vn root)
  sep_step; sep_step; sep_step; sep_step
  sep_step; rw [hdu_g]; sep_step; rw [hdv_g]; sep_step
  sep_step; rw [hsu_g]; sep_step; rw [hsv_g]; sep_step; rw [hal_g]; sep_step; subst al2; sep_step
  sep_step
  · sep_step; sep_step
    sep_apply (sbd_list_five_eq hdrP nn tn an vNext v).symm
    sep_run
  · have hpv_g : nPar[v]'hvP = nPar.getD v 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvP]; rfl
    sep_step; sep_step; rw [hpv_g]; sep_step
    · have hpu_g : nPar[u]'huP = nPar.getD u 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huP]; rfl
      sep_step; sep_step; rw [hpu_g]; sep_step
      sep_apply (sbd_list_five_eq hdrP nn tn an vNext root).symm
      sep_run; simp only [hcond, hcond_1, ↓reduceIte]
    · sep_apply (sbd_list_five_eq hdrP nn tn an vNext root).symm
      sep_run; simp only [hcond, hcond_1, ↓reduceIte]

/-- Directed contraction of internal edge `te` absorbing node `u` (half-edge `hu`) into node `v`
(half-edge `hv`), in time `O(‖torso(u)‖ + 1)`. Returns `v`. -/
wram_def sbdContractInto
    (markGlobP clearGlobP moveLoopP unlinkHalfP delEdgeP finalizeP : ℕ)
    (sbdDescP, te, u, v, hu, hv, touchedP, out2P) {
  hdrP := mem[sbdDescP]
  hgDescP := mem[sbdDescP + 1]
  nActiveP := mem[sbdDescP + 2]
  nDegP := mem[sbdDescP + 5]
  nSizeP := mem[sbdDescP + 6]
  nParEdgeP := mem[sbdDescP + 7]
  nEdgeHeadP := mem[sbdDescP + 8]
  teActiveP := mem[sbdDescP + 9]
  teAdhLenP := mem[sbdDescP + 11]
  hNodeP := mem[sbdDescP + 12]
  hPrevP := mem[sbdDescP + 15]
  hNextP := mem[sbdDescP + 16]
  hTorsoEP := mem[sbdDescP + 17]
  vGlobP := mem[sbdDescP + 20]
  gMarkP := mem[sbdDescP + 22]
  vNext := mem[hdrP + 3]
  heU := mem[hTorsoEP + hu]
  heV := mem[hTorsoEP + hv]
  tLen := markGlobP(hgDescP, vGlobP, gMarkP, touchedP, heV, 0)
  z := unlinkHalfP(nEdgeHeadP, hNodeP, hPrevP, hNextP, hu)
  z := unlinkHalfP(nEdgeHeadP, hNodeP, hPrevP, hNextP, hv)
  z := delEdgeP(hgDescP, heU)
  z := delEdgeP(hgDescP, heV)
  z := moveLoopP(sbdDescP, u, v, vNext, tLen, touchedP, out2P)
  vNext := mem[out2P]
  tLen := mem[out2P + 1]
  z := clearGlobP(gMarkP, touchedP, tLen)
  r := finalizeP(hdrP, nActiveP, nDegP, nSizeP, nParEdgeP, teActiveP, teAdhLenP, te, u, v, vNext)
  return r
}

def sbdContractIntoSpec (w : ℕ) :
    Spec (HGraph ℕ ℕ × SBDLayout × SBDState × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (G, L, S, te, u, v, hu, hv, touched) args =>
    ⨆ (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
      ⌜args = [L.descP, te, u, v, hu, hv, tcP, o2P] ∧
        S.ValidAdh G ∧ S.isActiveTE te ∧
        ((hu = 2 * te ∧ hv = 2 * te + 1) ∨ (hu = 2 * te + 1 ∧ hv = 2 * te)) ∧
        S.hNode.getD hu 0 = u ∧ S.hNode.getD hv 0 = v ∧
        S.nIsLeaf.getD u 0 = 0 ∧ S.nIsLeaf.getD v 0 = 0 ∧
        S.vNext + S.nSize.getD u 0 ≤ S.hg.capV ∧
        S.hg.edgeNext + S.nDeg.getD u 0 ≤ S.hg.capE ∧
        S.hg.incNext + S.nSize.getD u 0 ≤ S.hg.capI ∧
        S.nSize.getD u 0 ≤ touched.length ∧
        S.vNext + S.nSize.getD u 0 + 1 < 2 ^ w ∧
        S.hg.numEdges + 2 < 2 ^ w ∧
        S.hg.totalInc + S.nSize.getD u 0 < 2 ^ w ∧
        (∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + S.nDeg.getD u 0 < 2 ^ w) ∧
        S.nSize.getD u 0 + S.nSize.getD v 0 < 2 ^ w ∧
        S.nSize.getD u 0 + 1 < 2 ^ w ∧
        L.AddrsOk S w ∧ tcP + touched.length < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
      sbdAssn L S * Assn.list tcP touched * (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun (G, L, S, te, u, v, hu, hv, touched) args r =>
    ⨆ (tcP : ℕ) (o2P : ℕ) (S' : SBDState) (touched' : List ℕ) (b0 : ℕ) (b1 : ℕ),
      ⌜args = [L.descP, te, u, v, hu, hv, tcP, o2P] ∧ r = v ∧
        touched'.length = touched.length ∧
        IsContractedState S S' te u v ∧ S'.ValidAdh G ∧
        S'.hg.capV = S.hg.capV ∧ S'.hg.capE = S.hg.capE ∧ S'.hg.capI = S.hg.capI ∧
        S'.vNext ≤ S.vNext + S.nSize.getD u 0 ∧
        S'.hg.edgeNext ≤ S.hg.edgeNext + S.nDeg.getD u 0 ∧
        S'.hg.incNext ≤ S.hg.incNext + S.nSize.getD u 0 ∧
        S'.hg.numEdges ≤ S.hg.numEdges ∧
        S'.hg.totalInc ≤ S.hg.totalInc ∧
        L.AddrsOk S' w⌝ *
      sbdAssn L S' * Assn.list tcP touched' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

def remWork (S : SBDState) (hs : List ℕ) : ℕ :=
  (hs.map fun h => 1 + (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).card).sum

lemma remWork_cons (S : SBDState) (h : ℕ) (rest : List ℕ) :
    remWork S (h :: rest) = 1 + (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).card + remWork S rest := by
  simp [remWork]

structure ContractLoopInv (G : HGraph ℕ ℕ) (S : SBDState)
    (te u v hu hv : ℕ) (touched : List ℕ)
    (nEH hN hP hX hTE vG eH gM tc : List ℕ) (hg1 : HGState)
    (uSlots vSlots moved : List ℕ) (vN tL : ℕ) : Prop where
  len_nEH : nEH.length = S.capN
  len_hN : hN.length = 2 * S.capTE
  len_hP : hP.length = 2 * S.capTE
  len_hX : hX.length = 2 * S.capTE
  len_hTE : hTE.length = 2 * S.capTE
  len_vG : vG.length = S.hg.capV
  len_eH : eH.length = S.hg.capE
  len_gM : gM.length = S.capVG
  len_tc : tc.length = touched.length
  hg_valid : hg1.Valid
  hg_capV : hg1.capV = S.hg.capV
  hg_capE : hg1.capE = S.hg.capE
  hg_capI : hg1.capI = S.hg.capI
  hg_edgeNext : hg1.edgeNext = S.hg.edgeNext + moved.length
  hg_incNext : hg1.incNext + remWork S uSlots ≤ S.hg.incNext + S.nSize.getD u 0
  hg_numEdges : hg1.numEdges + 2 = S.hg.numEdges
  hg_totalInc : hg1.totalInc ≤ S.hg.totalInc
  hg_vDeg : ∀ lv < S.hg.capV, hg1.vDeg.getD lv 0 ≤ S.hg.vDeg.getD lv 0 + moved.length
  vN_lo : S.vNext ≤ vN
  vN_hi : vN + remWork S uSlots ≤ S.vNext + S.nSize.getD u 0
  tL_hi : tL + remWork S uSlots ≤ S.nSize.getD u 0
  -- DLL invariants
  u_dll : ValidDLL (nEH.getD u 0) hP hX (2 * S.teNext) uSlots
  v_dll : ValidDLL (nEH.getD v 0) hP hX (2 * S.teNext) vSlots
  other_nEH : ∀ t, t ≠ u → t ≠ v → nEH.getD t 0 = S.nEdgeHead.getD t 0
  other_dll_ptr : ∀ x, x ∉ S.nodeHalfEdges u → x ∉ S.nodeHalfEdges v →
    hP.getD x 0 = S.hPrev.getD x 0 ∧ hX.getD x 0 = S.hNext.getD x 0
  uSlots_sub : ∀ h, h ∈ uSlots ↔ h ∈ (S.nodeHalfEdges u).erase hu ∧ h ∉ moved
  moved_sub : ∀ h, h ∈ moved → h ∈ (S.nodeHalfEdges u).erase hu
  moved_nodup : moved.Nodup
  uSlots_len : uSlots.length + moved.length + 1 = S.nDeg.getD u 0
  vSlots_mem : ∀ h, h ∈ vSlots ↔ h ∈ moved ∨ h ∈ (S.nodeHalfEdges v).erase hv
  hN_moved : ∀ h ∈ moved, hN.getD h 0 = v
  hN_other : ∀ h, h ∉ moved → hN.getD h 0 = S.hNode.getD h 0
  -- Arena invariants
  hTE_other : ∀ h, h ∉ moved → hTE.getD h 0 = S.hTorsoE.getD h 0
  arena_u_rem : ∀ h ∈ uSlots,
    S.hTorsoE.getD h 0 ∈ hg1.toHGraph.edges ∧
    eH.getD (S.hTorsoE.getD h 0) 0 = h ∧
    hg1.toHGraph.inc (S.hTorsoE.getD h 0) = S.hg.toHGraph.inc (S.hTorsoE.getD h 0)
  arena_other_edges : ∀ t < S.capN, S.nActive.getD t 0 = 1 → S.nIsLeaf.getD t 0 = 0 →
    t ≠ u → t ≠ v → ∀ h ∈ S.nodeHalfEdges t,
      S.hTorsoE.getD h 0 ∈ hg1.toHGraph.edges ∧
      eH.getD (S.hTorsoE.getD h 0) 0 = h ∧
      hg1.toHGraph.inc (S.hTorsoE.getD h 0) = S.hg.toHGraph.inc (S.hTorsoE.getD h 0)
  arena_v_edges : ∀ h ∈ vSlots,
    let he := hTE.getD h 0
    he ∈ hg1.toHGraph.edges ∧ eH.getD he 0 = h ∧
    (hg1.toHGraph.inc he).image (fun lv => vG.getD lv 0) =
      ((S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S.aVert.getD a 0)).toFinset
  arena_cover : ∀ he ∈ hg1.toHGraph.edges,
    (eH.getD he 0 ∈ vSlots ∧ hTE.getD (eH.getD he 0) 0 = he) ∨
    (eH.getD he 0 ∈ uSlots ∧ S.hTorsoE.getD (eH.getD he 0) 0 = he) ∨
    (∃ t < S.capN, S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 ∧ t ≠ u ∧ t ≠ v ∧
      eH.getD he 0 ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD (eH.getD he 0) 0 = he)
  vG_old : ∀ lv < S.vNext, vG.getD lv 0 = S.vGlob.getD lv 0
  arena_verts_lt : ∀ he ∈ hg1.toHGraph.edges, ∀ lv ∈ hg1.toHGraph.inc he,
    lv < vN ∧ vG.getD lv 0 < S.capVG
  arena_v_verts : ∀ h ∈ vSlots, ∀ lv ∈ hg1.toHGraph.inc (hTE.getD h 0),
    lv ∈ S.torsoVertSet v ∨ (S.vNext ≤ lv ∧ lv < vN ∧ gM.getD (vG.getD lv 0) 0 = lv + 1)
  -- gMark & touched invariants
  gM_adh : ∀ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0),
    gM.getD (S.vGlob.getD lv 0) 0 = lv + 1
  gM_inv : ∀ gx < S.capVG, 0 < gM.getD gx 0 →
    let lv := gM.getD gx 0 - 1
    lv < vN ∧ vG.getD lv 0 = gx ∧
    (lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0) ∨
      (S.vNext ≤ lv ∧ ∀ lv' ∈ S.torsoVertSet v, S.vGlob.getD lv' 0 ≠ gx))
  tc_b : ∀ i < tL, tc.getD i 0 < S.capVG
  tc_nz : ∀ gx < S.capVG, gM.getD gx 0 ≠ 0 → ∃ i < tL, tc.getD i 0 = gx

private structure CLQ where
  nEH : List ℕ
  hN : List ℕ
  hP : List ℕ
  hX : List ℕ
  hTE : List ℕ
  vG : List ℕ
  eH : List ℕ
  gM : List ℕ
  tc : List ℕ
  hg1 : HGState
  uSl : List ℕ
  vSl : List ℕ
  mvd : List ℕ
  vN : ℕ
  tL : ℕ
  o0 : ℕ
  o1 : ℕ
  zr : ℕ
  hs : ℕ
  hd : ℕ

/-- Key Korhonen Lemma 8.1 intersection property: global vertices shared by `torso(u)` and `torso(v)`
for adjacent internal nodes `u ~ v` lie in `adh(u, v) = V(heV)`. -/
private lemma sbd_torso_inter_adh {G : HGraph ℕ ℕ} {S : SBDState} {te u v hu hv : ℕ}
    (hVA : S.ValidAdh G) (hte : S.isActiveTE te)
    (huv_h : (hu = 2 * te ∧ hv = 2 * te + 1) ∨ (hu = 2 * te + 1 ∧ hv = 2 * te))
    (hhu_n : S.hNode.getD hu 0 = u) (hhv_n : S.hNode.getD hv 0 = v)
    (hu_int : S.nIsLeaf.getD u 0 = 0) (hv_int : S.nIsLeaf.getD v 0 = 0) :
    ∀ lv₁ ∈ S.torsoVertSet u, ∀ lv₂ ∈ S.torsoVertSet v,
      S.vGlob.getD lv₁ 0 = S.vGlob.getD lv₂ 0 →
      ∃ lv ∈ S.hg.toHGraph.inc (S.hTorsoE.getD hv 0), S.vGlob.getD lv 0 = S.vGlob.getD lv₂ 0 := by
  obtain ⟨hV, hadh⟩ := hVA
  have hteV := hV.te_valid te hte
  have hu_lt : u < S.nodeNext := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [← hhu_n]; rw [← hhu_n]] <;> [exact hteV.1; exact hteV.2.2.1]
  have hu_act : S.nActive.getD u 0 = 1 := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [← hhu_n]; rw [← hhu_n]] <;> [exact hteV.2.1; exact hteV.2.2.2.1]
  have hv_lt : v < S.nodeNext := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [rw [← hhv_n]; rw [← hhv_n]] <;> [exact hteV.2.2.1; exact hteV.1]
  have hv_act : S.nActive.getD v 0 = 1 := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [rw [← hhv_n]; rw [← hhv_n]] <;> [exact hteV.2.2.2.1; exact hteV.2.1]
  have huv_ne : u ≠ v := by rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← hhu_n, ← hhv_n] <;> [exact hteV.2.2.2.2.1; exact hteV.2.2.2.2.1.symm]
  let uN : S.ActiveNode := ⟨u, lt_of_lt_of_le hu_lt hV.nodeNext_le, hu_act⟩
  let vN : S.ActiveNode := ⟨v, lt_of_lt_of_le hv_lt hV.nodeNext_le, hv_act⟩
  have hu_deg2 : 2 ≤ S.activeTree.degree uN := by
    by_contra h; have := (hV.leaf_flag uN).1.mpr (by wr_omega); dsimp only [uN] at this; wr_omega
  have hv_deg2 : 2 ≤ S.activeTree.degree vN := by
    by_contra h; have := (hV.leaf_flag vN).1.mpr (by wr_omega); dsimp only [vN] at this; wr_omega
  have huv_adj : S.activeTree.Adj uN vN := ⟨fun h => huv_ne (congrArg Subtype.val h), te, hte,
    by rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hhu_n, hhv_n⟩; exact Or.inr ⟨hhv_n, hhu_n⟩⟩
  have hhv_e : S.hEdge.getD hv 0 = te := by
    rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hteV.2.2.2.2.2.2.2.2; exact hteV.2.2.2.2.2.2.2.1
  have hhv_in : hv ∈ S.nodeHalfEdges v := ((hV.node_dll v vN.2.1 vN.2.2).2.2.1 hv).mpr
    ⟨⟨by rw [hhv_e]; exact hte, by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr (by rw [hhv_e]); exact Or.inl (by rw [hhv_e])]⟩, hhv_n⟩
  have hheV := hV.arena_edge_of_half vN hv_deg2 hv hhv_in
  intro lv₁ h1 lv₂ h2 heq
  have hgx_in_torso : ∀ (zN : S.ActiveNode), 2 ≤ S.activeTree.degree zN →
      ∀ lv ∈ S.torsoVertSet zN.1, S.vGlob.getD lv 0 ∈ (hV.toSBD.torso zN).verts := by
    intro zN hzdeg lv hlv
    obtain ⟨he, hhe, hlv'⟩ := HGraph.mem_edgeVerts.mp hlv
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
    obtain ⟨h, hh, rfl⟩ := hhe
    have hha := ((hV.node_dll zN.1 zN.2.1 zN.2.2).2.2.1 h).mp hh
    have hte_h := hha.1.1; have hv_h := hV.te_valid _ hte_h
    have himg := (hV.arena_edge_of_half zN hzdeg h hh).2.2
    have hmem_adh : S.vGlob.getD lv 0 ∈ ((S.teAdhSlots (S.hEdge.getD h 0)).map (fun a => S.aVert.getD a 0)).toFinset := by
      rw [← himg]; exact Finset.mem_image_of_mem _ hlv'
    have hadh_h := hadh (S.hEdge.getD h 0) hte_h
    let aN : S.ActiveNode := ⟨S.hNode.getD (2 * S.hEdge.getD h 0) 0, lt_of_lt_of_le hv_h.1 hV.nodeNext_le, hv_h.2.1⟩
    let bN : S.ActiveNode := ⟨S.hNode.getD (2 * S.hEdge.getD h 0 + 1) 0, lt_of_lt_of_le hv_h.2.2.1 hV.nodeNext_le, hv_h.2.2.2.1⟩
    have hmem_ab : S.vGlob.getD lv 0 ∈ hV.toSBD.adh aN bN := hadh_h ▸ hmem_adh
    have hab : hV.toSBD.tree.Adj aN bN := ⟨fun h' => hv_h.2.2.2.2.1 (congrArg Subtype.val h'), _, hte_h, Or.inl ⟨rfl, rfl⟩⟩
    rcases hha.1.2 with h0 | h0
    · have hza : aN = zN := Subtype.ext (by dsimp only [aN]; rw [← h0]; exact hha.2)
      subst hza
      have hedge : bN ∈ (hV.toSBD.torso aN).edges := by
        change bN ∈ S.activeTree.neighborFinset aN
        exact (SimpleGraph.mem_neighborFinset ..).mpr hab
      exact (hV.toSBD.torso aN).inc_subset_verts hedge
        (by simp only [SuperbranchDecomp.torso]; rw [SuperbranchDecomp.adh_symm hV.toSBD hab]; exact hmem_ab)
    · have hzb : bN = zN := Subtype.ext (by dsimp only [bN]; rw [← h0]; exact hha.2)
      subst hzb
      have hedge : aN ∈ (hV.toSBD.torso bN).edges := by
        change aN ∈ S.activeTree.neighborFinset bN
        exact (SimpleGraph.mem_neighborFinset ..).mpr hab.symm
      exact (hV.toSBD.torso bN).inc_subset_verts hedge hmem_ab
  have hmem_inter : S.vGlob.getD lv₂ 0 ∈ (hV.toSBD.torso uN).verts ∩ (hV.toSBD.torso vN).verts :=
    Finset.mem_inter.mpr ⟨heq ▸ hgx_in_torso uN hu_deg2 lv₁ h1, hgx_in_torso vN hv_deg2 lv₂ h2⟩
  rw [SuperbranchDecomp.torso_verts_inter_eq_adh hV.toSBD huv_adj hu_deg2 hv_deg2] at hmem_inter
  have hadh_te : ((S.teAdhSlots te).map (fun a => S.aVert.getD a 0)).toFinset = hV.toSBD.adh uN vN := by
    have h0 := hadh te hte
    rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ha : (⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hteV.1 hV.nodeNext_le, hteV.2.1⟩ : S.ActiveNode) = uN := Subtype.ext hhu_n
      have hb : (⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hteV.2.2.1 hV.nodeNext_le, hteV.2.2.2.1⟩ : S.ActiveNode) = vN := Subtype.ext hhv_n
      simpa only [ha, hb] using h0
    · have ha : (⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hteV.1 hV.nodeNext_le, hteV.2.1⟩ : S.ActiveNode) = vN := Subtype.ext hhv_n
      have hb : (⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hteV.2.2.1 hV.nodeNext_le, hteV.2.2.2.1⟩ : S.ActiveNode) = uN := Subtype.ext hhu_n
      rw [SuperbranchDecomp.adh_symm hV.toSBD huv_adj.symm]; simpa only [ha, hb] using h0
  rw [← hadh_te, ← hhv_e, ← hheV.2.2] at hmem_inter
  exact Finset.mem_image.mp hmem_inter

/-- Input bundle for `sbdContractMoveLoopSpec`. -/
structure CMLIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  te : ℕ
  u : ℕ
  v : ℕ
  hu : ℕ
  hv : ℕ
  touched : List ℕ
  nEH0 : List ℕ
  hN0 : List ℕ
  hP0 : List ℕ
  hX0 : List ℕ
  hTE0 : List ℕ
  vG0 : List ℕ
  eH0 : List ℕ
  gM0 : List ℕ
  tc0 : List ℕ
  hg0 : HGState
  uSl0 : List ℕ
  vSl0 : List ℕ
  mvd0 : List ℕ
  vN0 : ℕ
  tL0 : ℕ

def sbdContractMoveLoopSpec (w : ℕ) : Spec CMLIn where
  pre := fun I args =>
    ⨆ (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
      ⌜args = [I.L.descP, I.u, I.v, I.vN0, I.tL0, tcP, o2P] ∧
        I.S.ValidAdh I.G ∧ I.S.isActiveTE I.te ∧
        ((I.hu = 2 * I.te ∧ I.hv = 2 * I.te + 1) ∨ (I.hu = 2 * I.te + 1 ∧ I.hv = 2 * I.te)) ∧
        I.S.hNode.getD I.hu 0 = I.u ∧ I.S.hNode.getD I.hv 0 = I.v ∧
        I.S.nIsLeaf.getD I.u 0 = 0 ∧ I.S.nIsLeaf.getD I.v 0 = 0 ∧
        I.S.vNext + I.S.nSize.getD I.u 0 ≤ I.S.hg.capV ∧
        I.S.hg.edgeNext + I.S.nDeg.getD I.u 0 ≤ I.S.hg.capE ∧
        I.S.hg.incNext + I.S.nSize.getD I.u 0 ≤ I.S.hg.capI ∧
        I.S.nSize.getD I.u 0 ≤ I.touched.length ∧
        I.S.vNext + I.S.nSize.getD I.u 0 + 1 < 2 ^ w ∧
        I.S.hg.numEdges + 2 < 2 ^ w ∧
        I.S.hg.totalInc + I.S.nSize.getD I.u 0 < 2 ^ w ∧
        (∀ lv < I.S.hg.capV, I.S.hg.vDeg.getD lv 0 + I.S.nDeg.getD I.u 0 < 2 ^ w) ∧
        I.S.nSize.getD I.u 0 + 1 < 2 ^ w ∧
        I.L.AddrsOk I.S w ∧ tcP + I.touched.length < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧
        ContractLoopInv I.G I.S I.te I.u I.v I.hu I.hv I.touched
          I.nEH0 I.hN0 I.hP0 I.hX0 I.hTE0 I.vG0 I.eH0 I.gM0 I.tc0 I.hg0 I.uSl0 I.vSl0 I.mvd0 I.vN0 I.tL0⌝ *
      Assn.list I.L.descP I.L.descList *
      Assn.list I.L.nEdgeHeadP I.nEH0 * Assn.list I.L.hNodeP I.hN0 *
      Assn.list I.L.hPrevP I.hP0 * Assn.list I.L.hNextP I.hX0 *
      Assn.list I.L.hTorsoEP I.hTE0 * hgAssn I.L.hgL I.hg0 *
      Assn.list I.L.vGlobP I.vG0 * Assn.list I.L.eToHP I.eH0 *
      Assn.list I.L.gMarkP I.gM0 * Assn.list tcP I.tc0 *
      (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun I args r =>
    ⨆ (tcP : ℕ) (o2P : ℕ)
      (nEH' : List ℕ) (hN' : List ℕ) (hP' : List ℕ) (hX' : List ℕ)
      (hTE' : List ℕ) (vG' : List ℕ) (eH' : List ℕ) (gM' : List ℕ) (tc' : List ℕ)
      (hg' : HGState) (vSl' : List ℕ) (mvd' : List ℕ) (vN' : ℕ) (tL' : ℕ),
      ⌜args = [I.L.descP, I.u, I.v, I.vN0, I.tL0, tcP, o2P] ∧ r = 0 ∧
        ContractLoopInv I.G I.S I.te I.u I.v I.hu I.hv I.touched
          nEH' hN' hP' hX' hTE' vG' eH' gM' tc' hg' [] vSl' mvd' vN' tL'⌝ *
      Assn.list I.L.descP I.L.descList *
      Assn.list I.L.nEdgeHeadP nEH' * Assn.list I.L.hNodeP hN' *
      Assn.list I.L.hPrevP hP' * Assn.list I.L.hNextP hX' *
      Assn.list I.L.hTorsoEP hTE' * hgAssn I.L.hgL hg' *
      Assn.list I.L.vGlobP vG' * Assn.list I.L.eToHP eH' *
      Assn.list I.L.gMarkP gM' * Assn.list tcP tc' *
      (o2P ↦ vN') * (o2P + 1 ↦ tL')

/-- Pure single-step invariant preservation lemma for `sbdContractMoveLoop`, factored out of the
`sep_while` tactic state so Lean elaborates and kernel-checks it without any `SE` overhead. -/
private lemma contractLoop_step {G : HGraph ℕ ℕ} {S : SBDState} {te u v hu hv : ℕ}
    {touched nEH hN hP hX hTE vG eH gM tc : List ℕ} {hg1 : HGState}
    {h : ℕ} {rest vSl mvd : List ℕ} {vN tL : ℕ}
    {nEH2 hP2 hX2 nEH3 hN3 hP3 hX3 vG' gM' tc' : List ℕ} {hg2 hg2' hg3 : HGState} {vN' tL' : ℕ}
    (hVA : S.ValidAdh G) (hte : S.isActiveTE te)
    (huv_h : (hu = 2 * te ∧ hv = 2 * te + 1) ∨ (hu = 2 * te + 1 ∧ hv = 2 * te))
    (hhu_n : S.hNode.getD hu 0 = u) (hhv_n : S.hNode.getD hv 0 = v)
    (hu_int : S.nIsLeaf.getD u 0 = 0) (hv_int : S.nIsLeaf.getD v 0 = 0)
    (hinv : ContractLoopInv G S te u v hu hv touched nEH hN hP hX hTE vG eH gM tc hg1 (h :: rest) vSl mvd vN tL)
    (heSrc : ℕ) (hheSrc_def : heSrc = S.hTorsoE.getD h 0)
    (heDst : ℕ) (hheDst_def : heDst = hg1.edgeNext)
    -- Unlink / Link postconditions
    (hne3_len : nEH3.length = S.capN)
    (hlen_hN3 : hN3.length = 2 * S.capTE)
    (hlen_hP3 : hP3.length = 2 * S.capTE)
    (hlen_hX3 : hX3.length = 2 * S.capTE)
    (hu_dll_next : ValidDLL (nEH3.getD u 0) hP3 hX3 (2 * S.teNext) rest)
    (hv_dll3 : ValidDLL (nEH3.getD v 0) hP3 hX3 (2 * S.teNext) (h :: vSl))
    (hnEH2_o : ∀ t' ≠ u, nEH2.getD t' 0 = nEH.getD t' 0)
    (hnEH3_o : ∀ t' ≠ v, nEH3.getD t' 0 = nEH2.getD t' 0)
    (hhN3_eq : hN3 = hN.set h v)
    (hpx2_o : ∀ x ∉ h :: rest, hP2.getD x 0 = hP.getD x 0 ∧ hX2.getD x 0 = hX.getD x 0)
    (hpx3_o : ∀ x, x ≠ h → x ∉ vSl → hP3.getD x 0 = hP2.getD x 0 ∧ hX3.getD x 0 = hX2.getD x 0)
    -- `addEdge` postconditions (`hg2` vs `hg1`)
    (hhg2_V : hg2.Valid)
    (hhg2_capV : hg2.capV = S.hg.capV) (hhg2_capE : hg2.capE = S.hg.capE) (_hhg2_capI : hg2.capI = S.hg.capI)
    (hhg2_eN : hg2.edgeNext = hg1.edgeNext + 1) (hhg2_iN : hg2.incNext = hg1.incNext)
    (hhg2_num : hg2.numEdges = hg1.numEdges + 1) (hhg2_tot : hg2.totalInc = hg1.totalInc)
    (hhg2_vDeg : hg2.vDeg = hg1.vDeg)
    (hhg2_edges : hg2.toHGraph.edges = insert heDst hg1.toHGraph.edges)
    (hhg2_inc : ∀ e ≠ heDst, hg2.toHGraph.inc e = hg1.toHGraph.inc e)
    -- `copyGlob` postconditions (`hg2'` vs `hg2`)
    (hhg2'_V : hg2'.Valid)
    (hhg2'_capV : hg2'.capV = S.hg.capV) (hhg2'_capE : hg2'.capE = S.hg.capE) (hhg2'_capI : hg2'.capI = S.hg.capI)
    (hhg2'_eN : hg2'.edgeNext = hg2.edgeNext)
    (hhg2'_iN : hg2'.incNext = hg2.incNext + (hg2.toHGraph.inc heSrc).card)
    (hhg2'_tot : hg2'.totalInc = hg2.totalInc + (hg2.toHGraph.inc heSrc).card)
    (hhg2'_edges : hg2'.toHGraph.edges = hg2.toHGraph.edges)
    (hhg2'_inc : ∀ e' ≠ heDst, hg2'.toHGraph.inc e' = hg2.toHGraph.inc e')
    (hhg2'_vDeg : ∀ lv < hg2.capV, hg2'.vDeg.getD lv 0 ≤ hg2.vDeg.getD lv 0 + 1)
    (hlen_vG3 : vG'.length = S.hg.capV) (hlen_gM3 : gM'.length = S.capVG) (hlen_tc3 : tc'.length = touched.length)
    (hvN_lo' : vN ≤ vN') (hvN_hi' : vN' ≤ vN + (hg2.toHGraph.inc heSrc).card)
    (htL_hi' : tL' ≤ tL + (hg2.toHGraph.inc heSrc).card)
    (hvG_old' : ∀ lv < vN, vG'.getD lv 0 = vG.getD lv 0)
    (hdst_p' : ∀ lv ∈ hg2'.toHGraph.inc heDst, lv < vN' ∧ vG'.getD lv 0 < gM.length ∧
      gM'.getD (vG'.getD lv 0) 0 = lv + 1)
    (hdst_img' : (hg2'.toHGraph.inc heDst).image (fun lv => vG'.getD lv 0) =
      (hg2.toHGraph.inc heSrc).image (fun lu => vG.getD lu 0))
    (hgM_mono' : ∀ gx < gM.length, 0 < gM.getD gx 0 → gM'.getD gx 0 = gM.getD gx 0)
    (hgM_inv' : ∀ gx < gM.length, 0 < gM'.getD gx 0 →
      gM'.getD gx 0 - 1 < vN' ∧ vG'.getD (gM'.getD gx 0 - 1) 0 = gx)
    (hgM_new' : ∀ gx < gM.length, gM.getD gx 0 = 0 → 0 < gM'.getD gx 0 →
      vN ≤ gM'.getD gx 0 - 1 ∧ ∃ lu ∈ hg2.toHGraph.inc heSrc, vG.getD lu 0 = gx)
    (htc_b' : ∀ i < tL', tc'.getD i 0 < gM.length)
    (htc_nz' : ∀ gx < gM.length, gM'.getD gx 0 ≠ 0 → ∃ i < tL', tc'.getD i 0 = gx)
    -- `delEdge` postconditions (`hg3` vs `hg2'`)
    (hhg3_V : hg3.Valid)
    (hhg3_capV : hg3.capV = hg2'.capV) (hhg3_capE : hg3.capE = hg2'.capE) (hhg3_capI : hg3.capI = hg2'.capI)
    (hhg3_eN : hg3.edgeNext = hg2'.edgeNext) (hhg3_iN : hg3.incNext = hg2'.incNext)
    (hhg3_num : hg3.numEdges = hg2'.numEdges - 1)
    (hhg3_tot : hg3.totalInc = hg2'.totalInc - (hg2'.toHGraph.inc heSrc).card)
    (hhg3_vDeg : ∀ lv < hg2'.capV, hg3.vDeg.getD lv 0 ≤ hg2'.vDeg.getD lv 0)
    (hhg3_edges : hg3.toHGraph.edges = hg2'.toHGraph.edges.erase heSrc)
    (hhg3_inc : ∀ e' ≠ heSrc, hg3.toHGraph.inc e' = hg2'.toHGraph.inc e') :
    ContractLoopInv G S te u v hu hv touched
      nEH3 hN3 hP3 hX3 (hTE.set h heDst) vG' (eH.set heDst h) gM' tc' hg3 rest (h :: vSl) (h :: mvd) vN' tL' := by
  subst heSrc heDst
  have hV := hVA.1; have hteV := hV.te_valid te hte
  have hu_lt : u < S.nodeNext := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [← hhu_n]; rw [← hhu_n]] <;> [exact hteV.1; exact hteV.2.2.1]
  have hu_act : S.nActive.getD u 0 = 1 := by rcases huv_h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [← hhu_n]; rw [← hhu_n]] <;> [exact hteV.2.1; exact hteV.2.2.2.1]
  have hv_lt : v < S.nodeNext := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [rw [← hhv_n]; rw [← hhv_n]] <;> [exact hteV.2.2.1; exact hteV.1]
  have hv_act : S.nActive.getD v 0 = 1 := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [rw [← hhv_n]; rw [← hhv_n]] <;> [exact hteV.2.2.2.1; exact hteV.2.1]
  have huv_ne : u ≠ v := by rcases huv_h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← hhu_n, ← hhv_n] <;> [exact hteV.2.2.2.2.1; exact hteV.2.2.2.2.1.symm]
  have hu_cap : u < S.capN := lt_of_lt_of_le hu_lt hV.nodeNext_le
  have hv_cap : v < S.capN := lt_of_lt_of_le hv_lt hV.nodeNext_le
  let uN : S.ActiveNode := ⟨u, hu_cap, hu_act⟩
  let vN_node : S.ActiveNode := ⟨v, hv_cap, hv_act⟩
  have hu_deg2 : 2 ≤ S.activeTree.degree uN := by by_contra hc; have := (hV.leaf_flag uN).1.mpr (by wr_omega); dsimp only [uN] at this; wr_omega
  have hv_deg2 : 2 ≤ S.activeTree.degree vN_node := by by_contra hc; have := (hV.leaf_flag vN_node).1.mpr (by wr_omega); dsimp only [vN_node] at this; wr_omega
  have hdll_u := hV.node_dll u hu_cap hu_act
  have hdll_v := hV.node_dll v hv_cap hv_act
  have hhv_e : S.hEdge.getD hv 0 = te := by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hteV.2.2.2.2.2.2.2.2; exact hteV.2.2.2.2.2.2.2.1
  have hhv_in : hv ∈ S.nodeHalfEdges v := (hdll_v.2.2.1 hv).mpr
    ⟨⟨by rw [hhv_e]; exact hte, by rcases huv_h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr (by rw [hhv_e]); exact Or.inl (by rw [hhv_e])]⟩, hhv_n⟩
  have hheV := hV.arena_edge_of_half vN_node hv_deg2 hv hhv_in
  have hinter_adh := sbd_torso_inter_adh hVA hte huv_h hhu_n hhv_n hu_int hv_int
  have hh_mem_uSl : h ∈ h :: rest := List.mem_cons_self
  have ⟨hh_in_er, hh_not_mvd⟩ := (hinv.uSlots_sub h).mp hh_mem_uSl
  have hh_in_u : h ∈ S.nodeHalfEdges u := List.mem_of_mem_erase hh_in_er
  have hh_b := hinv.u_dll.bounds h hh_mem_uSl
  have hh_ltH : h < 2 * S.capTE := by have := hV.teNext_le; wr_omega
  have hlen_hN1 := hinv.len_hN; have hlen_hTE1 := hinv.len_hTE
  have hlen_eH1 := hinv.len_eH; have hlen_gM1 := hinv.len_gM
  have hh_lt_hN : h < hN.length := hlen_hN1.symm ▸ hh_ltH
  have hh_lt_hTE : h < hTE.length := hlen_hTE1.symm ▸ hh_ltH
  have hhgV1 := hinv.hg_valid
  have hsrc1 := hinv.arena_u_rem h hh_mem_uSl
  have hne_SD : S.hTorsoE.getD h 0 ≠ hg1.edgeNext := ne_of_lt (hhgV1.mem_edges_iff.mp hsrc1.1).1
  have hdst_in2 : hg1.edgeNext ∈ hg2.toHGraph.edges := by rw [hhg2_edges]; exact Finset.mem_insert_self _ _
  have hsrc_inc2 : hg2.toHGraph.inc (S.hTorsoE.getD h 0) = S.hg.toHGraph.inc (S.hTorsoE.getD h 0) := by
    rw [hhg2_inc _ hne_SD, hsrc1.2.2]
  have hcard_inc2 : (hg2.toHGraph.inc (S.hTorsoE.getD h 0)).card = (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).card :=
    congrArg Finset.card hsrc_inc2
  have hsrc_inc3 : hg2'.toHGraph.inc (S.hTorsoE.getD h 0) = S.hg.toHGraph.inc (S.hTorsoE.getD h 0) := by
    rw [hhg2'_inc _ hne_SD, hsrc_inc2]
  have hdst_ltE : hg1.edgeNext < eH.length := by
    rw [hlen_eH1, ← hhg2_capE]; have := hhg2_V.edgeNext_le; wr_omega
  have hh_not_vSl : h ∉ vSl := fun hm => by
    rcases (hinv.vSlots_mem h).mp hm with hm' | hm'
    · exact hh_not_mvd hm'
    · exact huv_ne (((hdll_u.2.2.1 h).mp hh_in_u).2.symm.trans ((hdll_v.2.2.1 h).mp (List.mem_of_mem_erase hm')).2)
  have hcapV3 : hg3.capV = S.hg.capV := hhg3_capV.trans hhg2'_capV
  have hcapE3 : hg3.capE = S.hg.capE := hhg3_capE.trans hhg2'_capE
  have hcapI3 : hg3.capI = S.hg.capI := hhg3_capI.trans hhg2'_capI
  have hd_h_le : 1 + (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)).card + remWork S rest = remWork S (h :: rest) :=
    (remWork_cons S h rest).symm
  have hhg2'_num : hg2'.numEdges = hg2.numEdges := by
    rw [hhg2'_V.numEdges_eq, hhg2'_edges, ← hhg2_V.numEdges_eq]
  have htot3 : hg3.totalInc ≤ S.hg.totalInc := by
    rw [hhg3_tot, hhg2'_tot, hsrc_inc3, hsrc_inc2, hhg2_tot]; have := hinv.hg_totalInc; wr_omega
  refine ⟨hne3_len, hlen_hN3, hlen_hP3, hlen_hX3, by rw [List.length_set, hlen_hTE1],
    hlen_vG3, by rw [List.length_set, hlen_eH1], hlen_gM3, hlen_tc3,
    hhg3_V, hcapV3, hcapE3, hcapI3,
    by rw [hhg3_eN, hhg2'_eN, hhg2_eN, List.length_cons]; have := hinv.hg_edgeNext; wr_omega,
    by rw [hhg3_iN, hhg2'_iN, hcard_inc2, hhg2_iN]; have := hinv.hg_incNext; wr_omega,
    by rw [hhg3_num, hhg2'_num, hhg2_num]; have := hinv.hg_numEdges; wr_omega,
    htot3,
    fun lv hlv => by
      have h1 := hhg3_vDeg lv (hhg2'_capV.symm ▸ hlv)
      have h2 := hhg2'_vDeg lv (hhg2_capV.symm ▸ hlv)
      rw [hhg2_vDeg] at h2
      have h3 := hinv.hg_vDeg lv hlv
      rw [List.length_cons]; wr_omega,
    le_trans hinv.vN_lo hvN_lo',
    by have := hinv.vN_hi; rw [hcard_inc2] at hvN_hi'; wr_omega,
    by have := hinv.tL_hi; rw [hcard_inc2] at htL_hi'; wr_omega,
    hu_dll_next, hv_dll3,
    fun t htu htv => by rw [hnEH3_o t htv, hnEH2_o t htu, hinv.other_nEH t htu htv],
    fun x hxu hxv => by
      have hx_not_uSl : x ∉ h :: rest := fun hm => hxu (List.mem_of_mem_erase ((hinv.uSlots_sub x).mp hm).1)
      have hx_ne_h : x ≠ h := fun heq => hx_not_uSl (heq ▸ List.mem_cons_self)
      have hx_not_vSl : x ∉ vSl := fun hm => by
        rcases (hinv.vSlots_mem x).mp hm with hm' | hm'
        · exact hxu (List.mem_of_mem_erase (hinv.moved_sub x hm'))
        · exact hxv (List.mem_of_mem_erase hm')
      have h1 := hpx3_o x hx_ne_h hx_not_vSl; have h2 := hpx2_o x hx_not_uSl; have h3 := hinv.other_dll_ptr x hxu hxv
      exact ⟨h1.1.trans (h2.1.trans h3.1), h1.2.trans (h2.2.trans h3.2)⟩,
    fun x => ⟨fun hx => ⟨((hinv.uSlots_sub x).mp (List.mem_cons_of_mem h hx)).1, fun hm => by
        have hne : x ≠ h := fun heq => by subst heq; exact (List.nodup_cons.mp hinv.u_dll.nodup).1 hx
        have h2 := ((hinv.uSlots_sub x).mp (List.mem_cons_of_mem h hx)).2; simp [hne, h2] at hm⟩,
      fun ⟨h1, h2⟩ => by simp only [List.mem_cons, not_or] at h2; exact (List.mem_cons.mp ((hinv.uSlots_sub x).mpr ⟨h1, h2.2⟩)).resolve_left h2.1⟩,
    fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hh_in_er; exact hinv.moved_sub x hx',
    List.nodup_cons.mpr ⟨hh_not_mvd, hinv.moved_nodup⟩,
    by have := hinv.uSlots_len; simp only [List.length_cons] at *; wr_omega,
    fun x => by simp only [List.mem_cons, hinv.vSlots_mem x]; tauto,
    fun x hx => by
      rw [hhN3_eq]; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hg_getD_set_self hh_lt_hN
      · rw [hg_getD_set_ne (by rintro rfl; exact hh_not_mvd hx')]; exact hinv.hN_moved x hx',
    fun x hx => by simp only [List.mem_cons, not_or] at hx; rw [hhN3_eq, hg_getD_set_ne (Ne.symm hx.1)]; exact hinv.hN_other x hx.2,
    fun x hx => by simp only [List.mem_cons, not_or] at hx; rw [hg_getD_set_ne (Ne.symm hx.1)]; exact hinv.hTE_other x hx.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx_ne : x ≠ h := fun heq => by subst heq; exact (List.nodup_cons.mp hinv.u_dll.nodup).1 hx
    have hxr := hinv.arena_u_rem x (List.mem_cons_of_mem h hx)
    have hne_heS : S.hTorsoE.getD x 0 ≠ S.hTorsoE.getD h 0 := fun heq => hx_ne (by have h1 := hxr.2.1; rw [heq, hsrc1.2.1] at h1; exact h1.symm)
    have hne_heD : S.hTorsoE.getD x 0 ≠ hg1.edgeNext := ne_of_lt (hhgV1.mem_edges_iff.mp hxr.1).1
    exact ⟨by rw [hhg3_edges, Finset.mem_erase, hhg2'_edges, hhg2_edges, Finset.mem_insert]; exact ⟨hne_heS, Or.inr hxr.1⟩,
      by rw [hg_getD_set_ne hne_heD.symm]; exact hxr.2.1,
      by rw [hhg3_inc _ hne_heS, hhg2'_inc _ hne_heD, hhg2_inc _ hne_heD, hxr.2.2]⟩
  · intro t ht ha hl htu htv x hx
    have hxr := hinv.arena_other_edges t ht ha hl htu htv x hx
    have hne_heS : S.hTorsoE.getD x 0 ≠ S.hTorsoE.getD h 0 := fun heq => by
      have h1 := hxr.2.1; rw [heq, hsrc1.2.1] at h1
      exact htu ((((hV.node_dll t ht ha).2.2.1 x).mp hx).2.symm.trans (h1 ▸ ((hdll_u.2.2.1 h).mp hh_in_u).2))
    have hne_heD : S.hTorsoE.getD x 0 ≠ hg1.edgeNext := ne_of_lt (hhgV1.mem_edges_iff.mp hxr.1).1
    exact ⟨by rw [hhg3_edges, Finset.mem_erase, hhg2'_edges, hhg2_edges, Finset.mem_insert]; exact ⟨hne_heS, Or.inr hxr.1⟩,
      by rw [hg_getD_set_ne hne_heD.symm]; exact hxr.2.1,
      by rw [hhg3_inc _ hne_heS, hhg2'_inc _ hne_heD, hhg2_inc _ hne_heD, hxr.2.2]⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hg_getD_set_self hh_lt_hTE]
      refine ⟨by rw [hhg3_edges, Finset.mem_erase, hhg2'_edges]; exact ⟨hne_SD.symm, hdst_in2⟩,
        hg_getD_set_self hdst_ltE, ?_⟩
      rw [hhg3_inc _ hne_SD.symm, hdst_img', hsrc_inc2]
      have himg_old : (S.hg.toHGraph.inc (S.hTorsoE.getD x 0)).image (fun lu => vG.getD lu 0) =
          (S.hg.toHGraph.inc (S.hTorsoE.getD x 0)).image (fun lu => S.vGlob.getD lu 0) :=
        Finset.image_congr fun lu hlu => hinv.vG_old lu (hV.arena_verts_lt _ (hV.arena_edge_of_half uN hu_deg2 x hh_in_u).1 lu hlu).1
      rw [himg_old]; exact (hV.arena_edge_of_half uN hu_deg2 x hh_in_u).2.2
    · have hne_xh : x ≠ h := fun heq => hh_not_vSl (heq ▸ hx')
      rw [hg_getD_set_ne hne_xh.symm]
      have hxr := hinv.arena_v_edges x hx'
      have hne_heS : hTE.getD x 0 ≠ S.hTorsoE.getD h 0 := fun heq => hne_xh (by have h1 := hxr.2.1; rw [heq, hsrc1.2.1] at h1; exact h1.symm)
      have hne_heD : hTE.getD x 0 ≠ hg1.edgeNext := ne_of_lt (hhgV1.mem_edges_iff.mp hxr.1).1
      refine ⟨by rw [hhg3_edges, Finset.mem_erase, hhg2'_edges, hhg2_edges, Finset.mem_insert]; exact ⟨hne_heS, Or.inr hxr.1⟩,
        by rw [hg_getD_set_ne hne_heD.symm]; exact hxr.2.1, ?_⟩
      rw [hhg3_inc _ hne_heS, hhg2'_inc _ hne_heD, hhg2_inc _ hne_heD]
      have hvG_eq : (hg1.toHGraph.inc (hTE.getD x 0)).image (fun lv => vG'.getD lv 0) =
          (hg1.toHGraph.inc (hTE.getD x 0)).image (fun lv => vG.getD lv 0) :=
        Finset.image_congr fun lv hlv => hvG_old' lv (hinv.arena_verts_lt _ hxr.1 lv hlv).1
      rw [hvG_eq]; exact hxr.2.2
  · intro he hhe
    rw [hhg3_edges, Finset.mem_erase, hhg2'_edges, hhg2_edges, Finset.mem_insert] at hhe
    obtain ⟨hne_src, rfl | hhe1⟩ := hhe
    · left; rw [hg_getD_set_self hdst_ltE]; exact ⟨List.mem_cons_self, hg_getD_set_self hh_lt_hTE⟩
    · have hne_dst : he ≠ hg1.edgeNext := ne_of_lt (hhgV1.mem_edges_iff.mp hhe1).1
      rw [hg_getD_set_ne hne_dst.symm]
      rcases hinv.arena_cover he hhe1 with ⟨hv1, hv2⟩ | ⟨hu1, hu2⟩ | ⟨t, ht, ha, hl, htu, htv, hx1, hx2⟩
      · left; exact ⟨List.mem_cons_of_mem h hv1, by rw [hg_getD_set_ne (by rintro rfl; exact hh_not_vSl hv1)]; exact hv2⟩
      · right; left; exact ⟨(List.mem_cons.mp hu1).resolve_left (fun heq => hne_src (by rw [← hu2, heq])), hu2⟩
      · right; right; exact ⟨t, ht, ha, hl, htu, htv, hx1, hx2⟩
  · intro lv hlv; rw [hvG_old' lv (lt_of_lt_of_le hlv hinv.vN_lo), hinv.vG_old lv hlv]
  · intro he hhe lv hlv
    rw [hhg3_edges, Finset.mem_erase, hhg2'_edges, hhg2_edges, Finset.mem_insert] at hhe
    obtain ⟨hne_src, rfl | hhe1⟩ := hhe
    · rw [hhg3_inc _ hne_src] at hlv; have hp := hdst_p' lv hlv; exact ⟨hp.1, hlen_gM1 ▸ hp.2.1⟩
    · have hne_dst : he ≠ hg1.edgeNext := ne_of_lt (hhgV1.mem_edges_iff.mp hhe1).1
      rw [hhg3_inc _ hne_src, hhg2'_inc _ hne_dst, hhg2_inc _ hne_dst] at hlv
      have ⟨hlt1, hlt2⟩ := hinv.arena_verts_lt he hhe1 lv hlv
      rw [hvG_old' lv hlt1]; exact ⟨lt_of_lt_of_le hlt1 hvN_lo', hlt2⟩
  · intro x hx lv hlv
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hg_getD_set_self hh_lt_hTE, hhg3_inc _ hne_SD.symm] at hlv
      have hp := hdst_p' lv hlv
      by_cases hlt : lv < S.vNext
      · have hgx_lt : vG'.getD lv 0 < S.capVG := hlen_gM1 ▸ hp.2.1
        have hgm_pos : 0 < gM'.getD (vG'.getD lv 0) 0 := hp.2.2.symm ▸ Nat.succ_pos lv
        by_cases hgm0 : 0 < gM.getD (vG'.getD lv 0) 0
        · have hmono := hgM_mono' _ hp.2.1 hgm0
          have hlv_eq : gM.getD (vG'.getD lv 0) 0 - 1 = lv := by rw [← hmono, hp.2.2, Nat.add_sub_cancel]
          have hinvG := hinv.gM_inv _ hgx_lt hgm0
          rw [hlv_eq] at hinvG
          rcases hinvG.2.2 with hv_mem | ⟨hge, _⟩
          · left; exact HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨hv, hhv_in, rfl⟩), hv_mem⟩
          · exact (Nat.not_lt_of_ge hge hlt).elim
        · have h0 : gM.getD (vG'.getD lv 0) 0 = 0 := Nat.eq_zero_of_not_pos hgm0
          have hnew := hgM_new' (vG'.getD lv 0) hp.2.1 h0 hgm_pos
          have hlv_ge : vN ≤ lv := by have := hnew.1; rw [hp.2.2, Nat.add_sub_cancel] at this; exact this
          exact (Nat.not_lt_of_ge (le_trans hinv.vN_lo hlv_ge) hlt).elim
      · right; exact ⟨Nat.le_of_not_lt hlt, hp.1, hp.2.2⟩
    · have hne_xh : x ≠ h := fun heq => hh_not_vSl (heq ▸ hx')
      rw [hg_getD_set_ne hne_xh.symm] at hlv
      have hxr := hinv.arena_v_edges x hx'
      have hne_heS : hTE.getD x 0 ≠ S.hTorsoE.getD h 0 := fun heq => hne_xh (by have h1 := hxr.2.1; rw [heq, hsrc1.2.1] at h1; exact h1.symm)
      have hne_heD : hTE.getD x 0 ≠ hg1.edgeNext := ne_of_lt (hhgV1.mem_edges_iff.mp hxr.1).1
      rw [hhg3_inc _ hne_heS, hhg2'_inc _ hne_heD, hhg2_inc _ hne_heD] at hlv
      rcases hinv.arena_v_verts x hx' lv hlv with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · right
        have hlt1 := (hinv.arena_verts_lt _ hxr.1 lv hlv).1
        have hlt2 := (hinv.arena_verts_lt _ hxr.1 lv hlv).2
        rw [hvG_old' lv hlt1]
        exact ⟨h1, lt_of_lt_of_le h2 hvN_lo', by rw [hgM_mono' _ (hlen_gM1.symm ▸ hlt2) (h3.symm ▸ Nat.succ_pos lv)]; exact h3⟩
  · intro lv hlv
    have hgx_lt : S.vGlob.getD lv 0 < gM.length := hlen_gM1.symm ▸ (hV.arena_verts_lt _ hheV.1 lv hlv).2
    have h0 := hinv.gM_adh lv hlv
    rw [hgM_mono' _ hgx_lt (h0.symm ▸ Nat.succ_pos lv), h0]
  · intro gx hgx hpos
    have hgx_m : gx < gM.length := hlen_gM1.symm ▸ hgx
    have hinv' := hgM_inv' gx hgx_m hpos
    refine ⟨hinv'.1, hinv'.2, ?_⟩
    by_cases hgm0 : 0 < gM.getD gx 0
    · rw [hgM_mono' gx hgx_m hgm0]; exact (hinv.gM_inv gx hgx hgm0).2.2
    · right
      have h0 : gM.getD gx 0 = 0 := Nat.eq_zero_of_not_pos hgm0
      have ⟨hge_vN, lu, hlu_in2, hlu_gx⟩ := hgM_new' gx hgx_m h0 hpos
      rw [hsrc_inc2] at hlu_in2
      have hlu_lt : lu < S.vNext := (hV.arena_verts_lt _ (hV.arena_edge_of_half uN hu_deg2 h hh_in_u).1 lu hlu_in2).1
      rw [hinv.vG_old lu hlu_lt] at hlu_gx
      have hlu_tU : lu ∈ S.torsoVertSet u :=
        HGraph.mem_edgeVerts.mpr ⟨S.hTorsoE.getD h 0, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh_in_u, rfl⟩), hlu_in2⟩
      refine ⟨le_trans hinv.vN_lo hge_vN, fun lv' hlv' heq => ?_⟩
      obtain ⟨lv0, hlv0_in, hlv0_gx⟩ := hinter_adh lu hlu_tU lv' hlv' (hlu_gx.trans heq.symm)
      have h1 := hinv.gM_adh lv0 hlv0_in; rw [hlv0_gx, heq, h0] at h1; exact Nat.succ_ne_zero lv0 h1.symm
  · intro i hi; rw [← hlen_gM1]; exact htc_b' i hi
  · intro gx hgx hne; exact htc_nz' gx (hlen_gM1.symm ▸ hgx) hne

set_option maxHeartbeats 800000 in
theorem sbdContractMoveLoop_meets {w : ℕ} {p : Program}
    {f copyGlobP unlinkHalfP linkHalfP addEdgeP delEdgeP : ℕ}
    (hp : p.procs[f]? = some (sbdContractMoveLoop copyGlobP unlinkHalfP linkHalfP addEdgeP delEdgeP))
    (hcp : Meets w p copyGlobP ((sbdCopyEdgeGlobSpec w).withCost fun x _ =>
      320 * (x.2.1.toHGraph.inc x.2.2.2.2.2.1).card + 120))
    (hunl : Meets w p unlinkHalfP ((sbdUnlinkHalfSpec w).withCost fun _ _ => 120))
    (hlnk : Meets w p linkHalfP ((sbdLinkHalfSpec w).withCost fun _ _ => 100))
    (haddE : Meets w p addEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (hdelE : Meets w p delEdgeP ((hgDelEdgeSpec w).withCost fun x _ =>
      180 * (x.2.1.toHGraph.inc x.2.2).card + 100)) :
    Meets w p f ((sbdContractMoveLoopSpec w).withCost fun I _ => 650 * remWork I.S I.uSl0 + 150) := by
  sep_enter I with hVA hte huv_h hhu_n hhv_n hu_int hv_int hvNcap heNcap hiNcap htcCap hvNW hnumW htotW hdegW hsuW hAddrs htcP ho2P hInv0
  have hV := hVA.1
  have hteV := hV.te_valid I.te hte
  have hu_lt : I.u < I.S.nodeNext := by rcases huv_h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [← hhu_n, h1] <;> [exact hteV.1; exact hteV.2.2.1]
  have hu_act : I.S.nActive.getD I.u 0 = 1 := by rcases huv_h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [← hhu_n, h1] <;> [exact hteV.2.1; exact hteV.2.2.2.1]
  have hv_lt : I.v < I.S.nodeNext := by rcases huv_h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [← hhv_n, h2] <;> [exact hteV.2.2.1; exact hteV.1]
  have hv_act : I.S.nActive.getD I.v 0 = 1 := by rcases huv_h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [← hhv_n, h2] <;> [exact hteV.2.2.2.1; exact hteV.2.1]
  have huv_ne : I.u ≠ I.v := by rcases huv_h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← hhu_n, ← hhv_n, h1, h2] <;> [exact hteV.2.2.2.2.1; exact hteV.2.2.2.2.1.symm]
  have hu_cap : I.u < I.S.capN := lt_of_lt_of_le hu_lt hV.nodeNext_le
  have hv_cap : I.v < I.S.capN := lt_of_lt_of_le hv_lt hV.nodeNext_le
  let uN : I.S.ActiveNode := ⟨I.u, hu_cap, hu_act⟩
  let vN_node : I.S.ActiveNode := ⟨I.v, hv_cap, hv_act⟩
  have hu_deg2 : 2 ≤ I.S.activeTree.degree uN := by
    by_contra h; have := (hV.leaf_flag uN).1.mpr (by wr_omega); dsimp only [uN] at this; wr_omega
  have hv_deg2 : 2 ≤ I.S.activeTree.degree vN_node := by
    by_contra h; have := (hV.leaf_flag vN_node).1.mpr (by wr_omega); dsimp only [vN_node] at this; wr_omega
  have hdll_u := hV.node_dll I.u hu_cap hu_act
  have hdll_v := hV.node_dll I.v hv_cap hv_act
  have hhv_e : I.S.hEdge.getD I.hv 0 = I.te := by
    rcases huv_h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hteV.2.2.2.2.2.2.2.2; exact hteV.2.2.2.2.2.2.2.1
  have hhv_in : I.hv ∈ I.S.nodeHalfEdges I.v := (hdll_v.2.2.1 I.hv).mpr
    ⟨⟨by rw [hhv_e]; exact hte, by rcases huv_h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (by rw [hhv_e]; exact h2); exact Or.inl (by rw [hhv_e]; exact h2)]⟩, hhv_n⟩
  have hheV := hV.arena_edge_of_half vN_node hv_deg2 I.hv hhv_in
  have hinter_adh := sbd_torso_inter_adh hVA hte huv_h hhu_n hhv_n hu_int hv_int
  have hcapH_le : 2 * I.S.teNext ≤ 2 * I.S.capTE := by have := hV.teNext_le; wr_omega
  -- Read 9 descriptor pointers and repack descriptor immediately.
  have hD23 := hAddrs.descP
  sep_apply (sbd_list_23_eq I.L)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq I.L).symm
  clear hD23
  -- Read initial `h := mem[nEdgeHeadP + u]`
  have hlen_nEH0 := hInv0.len_nEH
  have hh0_eq : I.nEH0[I.u]'(by wr_omega) = I.uSl0.headD 0 := by
    have h1 : I.nEH0[I.u]'(by wr_omega) = I.nEH0.getD I.u 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
    rw [h1, hInv0.u_dll.head_eq]
  have hNEH_a := hAddrs.nEdgeHeadP
  sep_step
  have hh_init : h = I.uSl0.headD 0 := by rw [hh, ← hh0_eq]; congr 1; wr_omega
  clear hNEH_a
  -- Registers: [sbdDescP, u, v, vNext, tLen, touchedP, out2P,
  --   hgDescP, nEdgeHeadP, hNodeP, hPrevP, hNextP, hTorsoEP, vGlobP, eToHP, gMarkP,
  --   h, heSrc, z, heDst]
  sep_while (fun (q : CLQ) =>
    (⟨[I.L.descP, I.u, I.v, q.vN, q.tL, tcP, o2P,
       I.L.hgL.descP, I.L.nEdgeHeadP, I.L.hNodeP, I.L.hPrevP, I.L.hNextP, I.L.hTorsoEP,
       I.L.vGlobP, I.L.eToHP, I.L.gMarkP, q.uSl.headD 0, q.hs, q.zr, q.hd],
      ContractLoopInv I.G I.S I.te I.u I.v I.hu I.hv I.touched
        q.nEH q.hN q.hP q.hX q.hTE q.vG q.eH q.gM q.tc q.hg1 q.uSl q.vSl q.mvd q.vN q.tL,
      650 * remWork I.S q.uSl + 60,
      [Assn.list I.L.descP I.L.descList,
       Assn.list I.L.nEdgeHeadP q.nEH, Assn.list I.L.hNodeP q.hN, Assn.list I.L.hPrevP q.hP,
       Assn.list I.L.hNextP q.hX, Assn.list I.L.hTorsoEP q.hTE, hgAssn I.L.hgL q.hg1,
       Assn.list I.L.vGlobP q.vG, Assn.list I.L.eToHP q.eH, Assn.list I.L.gMarkP q.gM,
       Assn.list tcP q.tc, (o2P ↦ q.o0), (o2P + 1 ↦ q.o1)]⟩ : SInv))
    (fun q => q.uSl.length)
    from (⟨I.nEH0, I.hN0, I.hP0, I.hX0, I.hTE0, I.vG0, I.eH0, I.gM0, I.tc0,
           I.hg0, I.uSl0, I.vSl0, I.mvd0, I.vN0, I.tL0, a0, a1, 0, 0, 0⟩ : CLQ)
    with ⟨nEH, hN, hP, hX, hTE, vG, eH, gM, tc, hg1, uSl, vSl, mvd, vN, tL, o0, o1, zr, hs_r, hd_r⟩
  · -- Loop body: `uSl = h :: rest`
    cases uSl with
    | nil => simp [List.headD] at hcond
    | cons h rest =>
      dsimp only [List.headD] at hcond ⊢
      have hh_mem_uSl : h ∈ h :: rest := List.mem_cons_self
      have ⟨hh_in_er, hh_not_mvd⟩ := (hinv.uSlots_sub h).mp hh_mem_uSl
      have hh_in_u : h ∈ I.S.nodeHalfEdges I.u := List.mem_of_mem_erase hh_in_er
      have hh_b := hinv.u_dll.bounds h hh_mem_uSl
      have hh_ltH : h < 2 * I.S.capTE := by have := hV.teNext_le; wr_omega
      have hlen_nEH1 := hinv.len_nEH; have hlen_hN1 := hinv.len_hN
      have hlen_hP1 := hinv.len_hP; have hlen_hX1 := hinv.len_hX
      have hlen_hTE1 := hinv.len_hTE; have hlen_vG1 := hinv.len_vG
      have hlen_eH1 := hinv.len_eH; have hlen_gM1 := hinv.len_gM; have hlen_tc1 := hinv.len_tc
      have hh_lt_hN : h < hN.length := hlen_hN1.symm ▸ hh_ltH
      have hh_lt_hTE : h < hTE.length := hlen_hTE1.symm ▸ hh_ltH
      have hheSrc_eq : hTE.getD h 0 = I.S.hTorsoE.getD h 0 := hinv.hTE_other h hh_not_mvd
      have hheSrc_g : hTE[h]'hh_lt_hTE = hTE.getD h 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh_lt_hTE]; rfl
      have hbt1 := hAddrs.hTorsoEP
      sep_step; rw [hheSrc_g, hheSrc_eq]
      clear hbt1 hheSrc_g
      wr_set heSrc := I.S.hTorsoE.getD h 0
      have hhN_h : hN.getD h 0 = I.u := by rw [hinv.hN_other h hh_not_mvd]; exact ((hdll_u.2.2.1 h).mp hh_in_u).2
      have hlA1 := hAddrs.nEdgeHeadP; have hlA2 := hAddrs.hNodeP; have hlA3 := hAddrs.hPrevP; have hlA4 := hAddrs.hNextP
      have hu_dll_hN : ValidDLL (nEH.getD (hN.getD h 0) 0) hP hX (2 * I.S.teNext) (h :: rest) := by
        rw [hhN_h]; exact hinv.u_dll
      sep_step from (nEH, hN, hP, hX, 2 * I.S.teNext, h, h :: rest)
      have hh_not_vSl : h ∉ vSl := fun hm => by
        rcases (hinv.vSlots_mem h).mp hm with hm' | hm'
        · exact hh_not_mvd hm'
        · exact huv_ne (((hdll_u.2.2.1 h).mp hh_in_u).2.symm.trans ((hdll_v.2.2.1 h).mp (List.mem_of_mem_erase hm')).2)
      have hdisj_uSl_vSl : ∀ x ∈ vSl, x ∉ h :: rest := fun x hx hxu => by
        have ⟨hx_er, hx_nm⟩ := (hinv.uSlots_sub x).mp hxu
        rcases (hinv.vSlots_mem x).mp hx with hxm | hxv
        · exact hx_nm hxm
        · exact huv_ne (((hdll_u.2.2.1 x).mp (List.mem_of_mem_erase hx_er)).2.symm.trans ((hdll_v.2.2.1 x).mp (List.mem_of_mem_erase hxv)).2)
      have hnEH2_o : ∀ t' ≠ hN.getD h 0, nEdgeHead'.getD t' 0 = nEH.getD t' 0 := by assumption
      have hpx2_o : ∀ x ∉ h :: rest, hPrev'.getD x 0 = hP.getD x 0 ∧ hNext'.getD x 0 = hX.getD x 0 := by assumption
      have hu_dll2_raw : ValidDLL (nEdgeHead'.getD (hN.getD h 0) 0) hPrev' hNext' (2 * I.S.teNext) ((h :: rest).erase h) := by assumption
      have hv_dll1 : ValidDLL (nEdgeHead'.getD I.v 0) hPrev' hNext' (2 * I.S.teNext) vSl := by
        rw [hnEH2_o I.v (by rw [hhN_h]; exact huv_ne.symm)]
        exact validDLL_congr hinv.v_dll (fun x hx => (hpx2_o x (hdisj_uSl_vSl x hx)).1) (fun x hx => (hpx2_o x (hdisj_uSl_vSl x hx)).2)
      sep_step from (nEdgeHead', hN, hPrev', hNext', 2 * I.S.teNext, I.v, h, vSl)
      clear hlA1 hlA2 hlA3 hlA4
      have hnEH3_o : ∀ t' ≠ I.v, nEdgeHead'_1.getD t' 0 = nEdgeHead'.getD t' 0 := by assumption
      have hhN3_eq : hNode' = hN.set h I.v := by assumption
      have hv_dll3 : ValidDLL (nEdgeHead'_1.getD I.v 0) hPrev'_1 hNext'_1 (2 * I.S.teNext) (h :: vSl) := by assumption
      have hpx3_o : ∀ x, x ≠ h → x ∉ vSl → hPrev'_1.getD x 0 = hPrev'.getD x 0 ∧ hNext'_1.getD x 0 = hNext'.getD x 0 := by assumption
      -- Add fresh hyperedge `heDst := hg1.edgeNext`
      have hhgV1 := hinv.hg_valid
      have hhgCapV1 := hinv.hg_capV; have hhgCapE1 := hinv.hg_capE; have hhgCapI1 := hinv.hg_capI
      have hhgEN1 := hinv.hg_edgeNext; have hhgIN1 := hinv.hg_incNext
      have hhgNE1 := hinv.hg_numEdges; have hhgTI1 := hinv.hg_totalInc
      have huLen1 : rest.length + 1 + mvd.length + 1 = I.S.nDeg.getD I.u 0 := hinv.uSlots_len
      have hmvd_lt : mvd.length < I.S.nDeg.getD I.u 0 := by wr_omega
      have hd_h_le : 1 + (I.S.hg.toHGraph.inc heSrc).card + remWork I.S rest = remWork I.S (h :: rest) := (remWork_cons I.S h rest).symm
      have hsrc1 := hinv.arena_u_rem h hh_mem_uSl
      have hae1 := hAddrs.hgDescP; have hae2 := hAddrs.hgHdrP
      have hae3 : I.L.hgL.eActiveP + hg1.capE < 2 ^ w := hhgCapE1 ▸ hAddrs.hgEActiveP
      have hae4 : I.L.hgL.eSizeP + hg1.capE < 2 ^ w := hhgCapE1 ▸ hAddrs.hgESizeP
      have hae5 : I.L.hgL.eIncHeadP + hg1.capE < 2 ^ w := hhgCapE1 ▸ hAddrs.hgEIncHeadP
      sep_step from (I.L.hgL, hg1)
      clear hae1 hae2 hae3 hae4 hae5
      wr_set hg2 := hg1.addEdge
      wr_set heDst := hg1.edgeNext
      have haddF := hg_addEdge_fields hg1
      have hhg2_V : hg2.Valid := by assumption
      have hhg2_edges : hg2.toHGraph.edges = insert heDst hg1.toHGraph.edges := by assumption
      have hhg2_inc : ∀ e ≠ heDst, hg2.toHGraph.inc e = hg1.toHGraph.inc e := by assumption
      have hhg2_capV : hg2.capV = I.S.hg.capV := haddF.1.trans hhgCapV1
      have hhg2_capE : hg2.capE = I.S.hg.capE := haddF.2.1.trans hhgCapE1
      have hhg2_capI : hg2.capI = I.S.hg.capI := haddF.2.2.1.trans hhgCapI1
      have hsrc_in2 : heSrc ∈ hg2.toHGraph.edges := by rw [hhg2_edges]; exact Finset.mem_insert_of_mem hsrc1.1
      have hdst_in2 : heDst ∈ hg2.toHGraph.edges := by rw [hhg2_edges]; exact Finset.mem_insert_self _ _
      have hne_SD : heSrc ≠ heDst := ne_of_lt (hhgV1.mem_edges_iff.mp hsrc1.1).1
      have hsrc_inc2 : hg2.toHGraph.inc heSrc = I.S.hg.toHGraph.inc heSrc := by rw [hhg2_inc heSrc hne_SD, hsrc1.2.2]
      have hcard_inc2 : (hg2.toHGraph.inc heSrc).card = (I.S.hg.toHGraph.inc heSrc).card := congrArg Finset.card hsrc_inc2
      -- Copy `heSrc` into `heDst` via `copyGlobP`
      have hcp_vgLen : vG.length = hg2.capV := hlen_vG1.trans hhg2_capV.symm
      have hcp_srcB : ∀ lu ∈ hg2.toHGraph.inc heSrc, lu < vN ∧ vG.getD lu 0 < gM.length := fun lu hlu => by
        rw [hsrc_inc2] at hlu
        have ⟨hlt1, hlt2⟩ := hV.arena_verts_lt heSrc (hV.arena_edge_of_half uN hu_deg2 h hh_in_u).1 lu hlu
        rw [hlen_gM1, hinv.vG_old lu hlt1]; exact ⟨lt_of_lt_of_le hlt1 hinv.vN_lo, hlt2⟩
      have hcp_srcInj : ∀ lu₁ ∈ hg2.toHGraph.inc heSrc, ∀ lu₂ ∈ hg2.toHGraph.inc heSrc,
          vG.getD lu₁ 0 = vG.getD lu₂ 0 → lu₁ = lu₂ := fun lu₁ h1 lu₂ h2 heq => by
        rw [hsrc_inc2] at h1 h2
        have hlt1 := (hV.arena_verts_lt heSrc (hV.arena_edge_of_half uN hu_deg2 h hh_in_u).1 lu₁ h1).1
        have hlt2 := (hV.arena_verts_lt heSrc (hV.arena_edge_of_half uN hu_deg2 h hh_in_u).1 lu₂ h2).1
        rw [hinv.vG_old lu₁ hlt1, hinv.vG_old lu₂ hlt2] at heq
        exact hV.arena_vGlob_inj uN hu_deg2 lu₁ (HGraph.mem_edgeVerts.mpr ⟨heSrc, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh_in_u, rfl⟩), h1⟩)
          lu₂ (HGraph.mem_edgeVerts.mpr ⟨heSrc, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh_in_u, rfl⟩), h2⟩) heq
      have hcp_degW : ∀ lv < hg2.capV, hg2.vDeg.getD lv 0 + 1 < 2 ^ w := fun lv hlv => by
        rw [hhg2_capV] at hlv; rw [haddF.2.2.2.2.2.2.2]; have := hinv.hg_vDeg lv hlv; have := hdegW lv hlv; wr_omega
      have hcp_gMInv : ∀ gx < gM.length, 0 < gM.getD gx 0 →
          gM.getD gx 0 - 1 < vN ∧ vG.getD (gM.getD gx 0 - 1) 0 = gx := fun gx hgx hpos =>
        let h1 := hinv.gM_inv gx (hlen_gM1 ▸ hgx) hpos; ⟨h1.1, h1.2.1⟩
      have hcp_tcB : ∀ i < tL, tc.getD i 0 < gM.length := fun i hi => hlen_gM1.symm ▸ hinv.tc_b i hi
      have hcp_tcNz : ∀ gx < gM.length, gM.getD gx 0 ≠ 0 → ∃ i < tL, tc.getD i 0 = gx := fun gx hgx => hinv.tc_nz gx (hlen_gM1 ▸ hgx)
      have hcp_vN : vN + (hg2.toHGraph.inc heSrc).card ≤ hg2.capV := by rw [hsrc_inc2, hhg2_capV]; have := hinv.vN_hi; wr_omega
      have hcp_tL : tL + (hg2.toHGraph.inc heSrc).card ≤ tc.length := by rw [hsrc_inc2, hlen_tc1]; have := hinv.tL_hi; wr_omega
      have hcp_inc : hg2.incNext + (hg2.toHGraph.inc heSrc).card ≤ hg2.capI := by rw [hsrc_inc2, haddF.2.2.2.2.1, hhg2_capI]; have := hinv.hg_incNext; wr_omega
      have hcp_tot : hg2.totalInc + (hg2.toHGraph.inc heSrc).card < 2 ^ w := by rw [hsrc_inc2, haddF.2.2.2.2.2.2.1]; have := hinv.vN_hi; have := hinv.vN_lo; wr_omega
      have hcp_vNW : vN + (hg2.toHGraph.inc heSrc).card + 1 < 2 ^ w := by rw [hsrc_inc2]; have := hinv.vN_hi; wr_omega
      have hcp_tLW : tL + (hg2.toHGraph.inc heSrc).card < 2 ^ w := by rw [hsrc_inc2]; have := hinv.tL_hi; wr_omega
      have hcp_LgD := hAddrs.hgDescP; have hcp_LgH := hAddrs.hgHdrP
      have hcp_LgVD : I.L.hgL.vDegP + hg2.capV < 2 ^ w := hhg2_capV ▸ hAddrs.hgVDegP
      have hcp_LgVH : I.L.hgL.vIncHeadP + hg2.capV < 2 ^ w := hhg2_capV ▸ hAddrs.hgVIncHeadP
      have hcp_LgES : I.L.hgL.eSizeP + hg2.capE < 2 ^ w := hhg2_capE ▸ hAddrs.hgESizeP
      have hcp_LgEH : I.L.hgL.eIncHeadP + hg2.capE < 2 ^ w := hhg2_capE ▸ hAddrs.hgEIncHeadP
      have hcp_LgIV : I.L.hgL.incVP + hg2.capI < 2 ^ w := hhg2_capI ▸ hAddrs.hgIncVP
      have hcp_LgIE : I.L.hgL.incEP + hg2.capI < 2 ^ w := hhg2_capI ▸ hAddrs.hgIncEP
      have hcp_LgVP : I.L.hgL.viPrevP + hg2.capI < 2 ^ w := hhg2_capI ▸ hAddrs.hgViPrevP
      have hcp_LgVN : I.L.hgL.viNextP + hg2.capI < 2 ^ w := hhg2_capI ▸ hAddrs.hgViNextP
      have hcp_LgEN : I.L.hgL.eiNextP + hg2.capI < 2 ^ w := hhg2_capI ▸ hAddrs.hgEiNextP
      have hcp_vGP : I.L.vGlobP + vG.length < 2 ^ w := hlen_vG1 ▸ hAddrs.vGlobP
      have hcp_gMP : I.L.gMarkP + gM.length < 2 ^ w := hlen_gM1 ▸ hAddrs.gMarkP
      have hcp_tcP : tcP + tc.length < 2 ^ w := hlen_tc1 ▸ htcP
      sep_step from (I.L.hgL, hg2, vG, gM, tc, heSrc, heDst, vN, tL)
      clear hcp_vgLen hcp_srcB hcp_srcInj hcp_degW hcp_gMInv hcp_tcB hcp_tcNz hcp_vN hcp_tL
        hcp_inc hcp_tot hcp_vNW hcp_tLW hcp_LgD hcp_LgH hcp_LgVD hcp_LgVH hcp_LgES hcp_LgEH
        hcp_LgIV hcp_LgIE hcp_LgVP hcp_LgVN hcp_LgEN hcp_vGP hcp_gMP hcp_tcP
      sep_step; sep_step
      -- Delete `heSrc` from `S'`
      have hS'_V : S'.Valid := by assumption
      have hS'_capV : S'.capV = I.S.hg.capV := ‹S'.capV = hg2.capV›.trans hhg2_capV
      have hS'_capE : S'.capE = I.S.hg.capE := ‹S'.capE = hg2.capE›.trans hhg2_capE
      have hS'_capI : S'.capI = I.S.hg.capI := ‹S'.capI = hg2.capI›.trans hhg2_capI
      have hS'_edges : S'.toHGraph.edges = hg2.toHGraph.edges := by assumption
      have hS'_inc : ∀ e' ≠ heDst, S'.toHGraph.inc e' = hg2.toHGraph.inc e' := by assumption
      have hS'_vDeg : ∀ lv < hg2.capV, S'.vDeg.getD lv 0 ≤ hg2.vDeg.getD lv 0 + 1 := by assumption
      have hS'_vN_lo : vN ≤ vNext' := by assumption
      have hS'_vN_hi : vNext' ≤ vN + (hg2.toHGraph.inc heSrc).card := by assumption
      have hS'_tL_hi : tLen' ≤ tL + (hg2.toHGraph.inc heSrc).card := by assumption
      have hS'_vG_old : ∀ lv < vN, vGlob'.getD lv 0 = vG.getD lv 0 := by assumption
      have hS'_dst_p : ∀ lv ∈ S'.toHGraph.inc heDst, lv < vNext' ∧ vGlob'.getD lv 0 < gM.length ∧
          gMark'.getD (vGlob'.getD lv 0) 0 = lv + 1 := by assumption
      have hS'_dst_img : (S'.toHGraph.inc heDst).image (fun lv => vGlob'.getD lv 0) =
          (hg2.toHGraph.inc heSrc).image (fun lu => vG.getD lu 0) := by assumption
      have hS'_gM_mono : ∀ gx < gM.length, 0 < gM.getD gx 0 → gMark'.getD gx 0 = gM.getD gx 0 := by assumption
      have hS'_gM_inv : ∀ gx < gM.length, 0 < gMark'.getD gx 0 →
          gMark'.getD gx 0 - 1 < vNext' ∧ vGlob'.getD (gMark'.getD gx 0 - 1) 0 = gx := by assumption
      have hS'_gM_new : ∀ gx < gM.length, gM.getD gx 0 = 0 → 0 < gMark'.getD gx 0 →
          vN ≤ gMark'.getD gx 0 - 1 ∧ ∃ lu ∈ hg2.toHGraph.inc heSrc, vG.getD lu 0 = gx := by assumption
      have hS'_tc_b : ∀ i < tLen', touched'.getD i 0 < gM.length := by assumption
      have hS'_tc_nz : ∀ gx < gM.length, gMark'.getD gx 0 ≠ 0 → ∃ i < tLen', touched'.getD i 0 = gx := by assumption
      have hsrc_in3 : heSrc ∈ S'.toHGraph.edges := hS'_edges.symm ▸ hsrc_in2
      have hsrc_inc3 : S'.toHGraph.inc heSrc = I.S.hg.toHGraph.inc heSrc := by rw [hS'_inc heSrc hne_SD, hsrc_inc2]
      have hcard_inc3 : (S'.toHGraph.inc heSrc).card = (I.S.hg.toHGraph.inc heSrc).card := congrArg Finset.card hsrc_inc3
      have hS'_LgD := hAddrs.hgDescP; have hS'_LgH := hAddrs.hgHdrP
      have hS'_LgVD : I.L.hgL.vDegP + S'.capV < 2 ^ w := hS'_capV ▸ hAddrs.hgVDegP
      have hS'_LgVH : I.L.hgL.vIncHeadP + S'.capV < 2 ^ w := hS'_capV ▸ hAddrs.hgVIncHeadP
      have hS'_LgEA : I.L.hgL.eActiveP + S'.capE < 2 ^ w := hS'_capE ▸ hAddrs.hgEActiveP
      have hS'_LgES : I.L.hgL.eSizeP + S'.capE < 2 ^ w := hS'_capE ▸ hAddrs.hgESizeP
      have hS'_LgEH : I.L.hgL.eIncHeadP + S'.capE < 2 ^ w := hS'_capE ▸ hAddrs.hgEIncHeadP
      have hS'_LgIV : I.L.hgL.incVP + S'.capI < 2 ^ w := hS'_capI ▸ hAddrs.hgIncVP
      have hS'_LgVP : I.L.hgL.viPrevP + S'.capI < 2 ^ w := hS'_capI ▸ hAddrs.hgViPrevP
      have hS'_LgVN : I.L.hgL.viNextP + S'.capI < 2 ^ w := hS'_capI ▸ hAddrs.hgViNextP
      have hS'_LgEN : I.L.hgL.eiNextP + S'.capI < 2 ^ w := hS'_capI ▸ hAddrs.hgEiNextP
      sep_step from (I.L.hgL, S', heSrc)
      clear hS'_LgD hS'_LgH hS'_LgVD hS'_LgVH hS'_LgEA hS'_LgES hS'_LgEH hS'_LgIV hS'_LgVP hS'_LgVN hS'_LgEN
      have hhg3_valid : (S'.delEdge heSrc).Valid := by assumption
      have hhg3_edges : (S'.delEdge heSrc).toHGraph.edges = S'.toHGraph.edges.erase heSrc := by assumption
      have hhg3_inc : ∀ e' ≠ heSrc, (S'.delEdge heSrc).toHGraph.inc e' = S'.toHGraph.inc e' := by assumption
      have hfDelSrc := hg_delEdge_fields hS'_V hsrc_in3
      generalize S'.delEdge heSrc = hg3 at *
      have hdst_ltE : heDst < eH.length := by rw [hlen_eH1, ← hhgCapE1]; wr_omega
      have hst1 := hAddrs.hTorsoEP; have hst2 := hAddrs.eToHP; have hst3 := hAddrs.nEdgeHeadP
      sep_step; sep_step
      have hu_dll_next : ValidDLL (nEdgeHead'_1.getD I.u 0) hPrev'_1 hNext'_1 (2 * I.S.teNext) rest := by
        rw [hnEH3_o I.u huv_ne]
        rw [hhN_h, List.erase_cons_head] at hu_dll2_raw
        have hdisj_r : ∀ x ∈ rest, x ≠ h ∧ x ∉ vSl := fun x hx =>
          ⟨fun heq => by subst heq; exact (List.nodup_cons.mp hinv.u_dll.nodup).1 hx,
           fun hxv => hdisj_uSl_vSl x hxv (List.mem_cons_of_mem h hx)⟩
        exact validDLL_congr hu_dll2_raw (fun x hx => (hpx3_o x (hdisj_r x hx).1 (hdisj_r x hx).2).1)
          (fun x hx => (hpx3_o x (hdisj_r x hx).1 (hdisj_r x hx).2).2)
      have hne3_len : nEdgeHead'_1.length = I.S.capN := by wr_omega
      have hh_nxt_g : nEdgeHead'_1[I.u]'(by wr_omega) = nEdgeHead'_1.getD I.u 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
      have hcur_eq : nEdgeHead'_1[I.u]'(by wr_omega) = rest.headD 0 := hh_nxt_g.trans hu_dll_next.head_eq
      have hlen_hN3 : hNode'.length = 2 * I.S.capTE := by wr_omega
      have hlen_hP3 : hPrev'_1.length = 2 * I.S.capTE := by wr_omega
      have hlen_hX3 : hNext'_1.length = 2 * I.S.capTE := by wr_omega
      have hlen_vG3 : vGlob'.length = I.S.hg.capV := by wr_omega
      have hlen_gM3 : gMark'.length = I.S.capVG := by wr_omega
      have hlen_tc3 : touched'.length = I.touched.length := by wr_omega
      have hS'_eN : S'.edgeNext = hg2.edgeNext := by assumption
      have hS'_iN : S'.incNext = hg2.incNext + (hg2.toHGraph.inc heSrc).card := by assumption
      have hS'_tot : S'.totalInc = hg2.totalInc + (hg2.toHGraph.inc heSrc).card := by assumption
      have hinv_next := contractLoop_step hVA hte huv_h hhu_n hhv_n hu_int hv_int hinv
        heSrc rfl heDst rfl hne3_len hlen_hN3 hlen_hP3 hlen_hX3 hu_dll_next hv_dll3
        (by rwa [hhN_h] at hnEH2_o) hnEH3_o hhN3_eq hpx2_o hpx3_o
        hhg2_V hhg2_capV hhg2_capE hhg2_capI haddF.2.2.2.1 haddF.2.2.2.2.1 haddF.2.2.2.2.2.1
        haddF.2.2.2.2.2.2.1 haddF.2.2.2.2.2.2.2 hhg2_edges hhg2_inc
        hS'_V hS'_capV hS'_capE hS'_capI hS'_eN hS'_iN hS'_tot hS'_edges hS'_inc hS'_vDeg
        hlen_vG3 hlen_gM3 hlen_tc3 hS'_vN_lo hS'_vN_hi hS'_tL_hi hS'_vG_old hS'_dst_p hS'_dst_img
        hS'_gM_mono hS'_gM_inv hS'_gM_new hS'_tc_b hS'_tc_nz
        hhg3_valid hfDelSrc.1 hfDelSrc.2.1 hfDelSrc.2.2.1 hfDelSrc.2.2.2.1 hfDelSrc.2.2.2.2.1
        hfDelSrc.2.2.2.2.2.1 hfDelSrc.2.2.2.2.2.2.1 hfDelSrc.2.2.2.2.2.2.2.2 hhg3_edges hhg3_inc
      refine se_loopPost_at (⟨nEdgeHead'_1, hNode', hPrev'_1, hNext'_1, hTE.set h heDst, vGlob', eH.set heDst h,
        gMark', touched', hg3, rest, h :: vSl, h :: mvd, vNext', tLen', vNext', tLen', 0, heSrc, heDst⟩ : CLQ) ?_
      sep_step
  · -- Loop exit: `uSl = []`
    have hnil : uSl = [] := by
      cases uSl with
      | nil => rfl
      | cons h _ => have := (hinv.u_dll.bounds h List.mem_cons_self).1; simp [List.headD] at hcond; wr_omega
    subst hnil
    simp only [remWork, List.map_nil, List.sum_nil]
    sep_step; sep_step; sep_step
    sep_exists tcP, o2P, nEH, hN, hP, hX, hTE, vG, eH, gM, tc, hg1, vSl, mvd, vN, tL

end MinorDecomp
