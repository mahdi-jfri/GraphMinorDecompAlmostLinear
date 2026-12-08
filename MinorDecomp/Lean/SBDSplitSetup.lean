module

public import MinorDecomp.Lean.SBDSplitSetupArena
import MinorDecomp.Wram.FastArithHook

/-!
# Setup and finish phases of a single split (Korhonen, Lemma 8.2)

Part of the program `sbdSplit` of Korhonen, Lemma 8.2 (`lem:sbdchippingalgo`), which splits an
internal node `t` of a stored superbranch decomposition by a set `C ⊆ E(torso(t))` with
`|C| ≥ 2` and `|C̄| ≥ 2`. This file proves the finishing step `sbdSplitFinalize` and the setup
step `sbdSplitSetup` (new node `t_C`, new tree edge with adhesion `bd(C)`, new torso hyperedges),
each with its cost.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Top-level Lemma 8.2 (`lem:sbdchippingalgo`): `sbdSplitFinalize` and `sbdSplit` -/

/-- Finalize degree/size/header/parent-edge updates after `sbdSplitMoveLoop` + `sbdClearGlobMarks`. -/
wram_def sbdSplitFinalize
    (hdrP, nDegP, nSizeP, nParEdgeP, t, tC, teNew, parT, cLen, bdLen, adhNext, vNext, movedSum, parMoved) {
  dt := mem[nDegP + t]
  st := mem[nSizeP + t]
  mem[nDegP + t] := dt - cLen + 1
  mem[nDegP + tC] := cLen + 1
  mem[nSizeP + t] := st - cLen - movedSum + 1 + bdLen
  mem[nSizeP + tC] := cLen + movedSum + 1 + bdLen
  mem[hdrP] := tC + 1
  mem[hdrP + 1] := teNew + 1
  mem[hdrP + 2] := adhNext
  mem[hdrP + 3] := vNext
  if parMoved == 1 {
    mem[nParEdgeP + tC] := parT
    mem[nParEdgeP + t] := teNew
  } else {
    mem[nParEdgeP + tC] := teNew
  }
  return tC
}

/-- Input bundle for `sbdSplitFinalizeSpec`. -/
structure SBDSplitFinIn where
  nodeNext : ℕ
  teNext : ℕ
  adhNext : ℕ
  vNext0 : ℕ
  root : ℕ
  nDeg : List ℕ
  nSize : List ℕ
  nParEdge : List ℕ
  t : ℕ
  parT : ℕ
  cLen : ℕ
  bdLen : ℕ
  adhNext' : ℕ
  vNext' : ℕ
  movedSum : ℕ
  parMoved : ℕ

def sbdSplitFinalizeSpec (w : ℕ) : Spec SBDSplitFinIn where
  pre := fun I args =>
    ⨆ (hdrP : ℕ) (nDegP : ℕ) (nSizeP : ℕ) (nParEdgeP : ℕ),
      ⌜args = [hdrP, nDegP, nSizeP, nParEdgeP, I.t, I.nodeNext, I.teNext, I.parT,
          I.cLen, I.bdLen, I.adhNext', I.vNext', I.movedSum, I.parMoved] ∧
        I.t < I.nDeg.length ∧ I.nodeNext < I.nDeg.length ∧
        I.nSize.length = I.nDeg.length ∧ I.nParEdge.length = I.nDeg.length ∧
        I.cLen ≤ I.nDeg.getD I.t 0 ∧ I.cLen + I.movedSum ≤ I.nSize.getD I.t 0 ∧
        I.nDeg.getD I.t 0 + 2 < 2 ^ w ∧ I.cLen + 2 < 2 ^ w ∧
        I.nSize.getD I.t 0 + I.bdLen + 2 < 2 ^ w ∧
        I.cLen + I.movedSum + I.bdLen + 2 < 2 ^ w ∧
        I.nodeNext + 1 < 2 ^ w ∧ I.teNext + 1 < 2 ^ w ∧
        I.adhNext' < 2 ^ w ∧ I.vNext' < 2 ^ w ∧
        I.parT < 2 ^ w ∧ I.parMoved < 2 ^ w ∧
        hdrP + 5 < 2 ^ w ∧ nDegP + I.nDeg.length < 2 ^ w ∧
        nSizeP + I.nSize.length < 2 ^ w ∧ nParEdgeP + I.nParEdge.length < 2 ^ w⌝ *
      Assn.list hdrP [I.nodeNext, I.teNext, I.adhNext, I.vNext0, I.root] *
      Assn.list nDegP I.nDeg * Assn.list nSizeP I.nSize * Assn.list nParEdgeP I.nParEdge
  post := fun I args r =>
    ⨆ (hdrP : ℕ) (nDegP : ℕ) (nSizeP : ℕ) (nParEdgeP : ℕ),
      let nPar' := if I.parMoved = 1 then (I.nParEdge.set I.nodeNext I.parT).set I.t I.teNext
        else I.nParEdge.set I.nodeNext I.teNext
      ⌜args = [hdrP, nDegP, nSizeP, nParEdgeP, I.t, I.nodeNext, I.teNext, I.parT,
          I.cLen, I.bdLen, I.adhNext', I.vNext', I.movedSum, I.parMoved] ∧
        r = I.nodeNext⌝ *
      Assn.list hdrP [I.nodeNext + 1, I.teNext + 1, I.adhNext', I.vNext', I.root] *
      Assn.list nDegP ((I.nDeg.set I.t (I.nDeg.getD I.t 0 - I.cLen + 1)).set I.nodeNext (I.cLen + 1)) *
      Assn.list nSizeP ((I.nSize.set I.t (I.nSize.getD I.t 0 - I.cLen - I.movedSum + 1 + I.bdLen)).set I.nodeNext (I.cLen + I.movedSum + 1 + I.bdLen)) *
      Assn.list nParEdgeP nPar'

theorem sbdSplitFinalize_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdSplitFinalize) :
    Meets w p f ((sbdSplitFinalizeSpec w).withCost fun _ _ => 250) := by
  sep_enter I with ht hn hsL hpL hdt hst hdW hcW hsW hscW hnW hteW haW hvW hparW hpmW hhdr hnD hnS hnP
  have hdt_g : I.nDeg[I.t]'ht = I.nDeg.getD I.t 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
  have hst_g : I.nSize[I.t]'(hsL.symm ▸ ht) = I.nSize.getD I.t 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hsL.symm ▸ ht)]; rfl
  sep_step; rw [hdt_g] at hdt_1; subst hdt_1
  sep_step; rw [hst_g] at hst_1; subst hst_1
  sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_five_eq hdrP I.nodeNext I.teNext I.adhNext I.vNext0 I.root)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_five_eq hdrP (I.nodeNext + 1) (I.teNext + 1) I.adhNext' I.vNext' I.root).symm
  sep_step
  · sep_step; sep_step; sep_step; simp only [hcond]; sep_run
  · sep_step; sep_step

/-- Setup phase of `sbdSplit` (Steps 1–7): computes `bd(C)`, maps it to global vertices,
initializes node `tC` and tree edge `teNew`, records `adh(t, tC)`, links half-edges `h1, h2`,
adds the two new arena edges `heT` and `heTC` (by `sbdSplitSetupArena`), stores `adhNext` at
`outHdrP + 1`, and returns `bdLen`. -/
wram_def sbdSplitSetup
    (computeBdP mapGlobP addAdhP linkHalfP arenaP : ℕ)
    (sbdDescP, t, cPtr, cLen, vOutP, bdOutP, gBdOutP, touchedP, outHdrP, out2P) {
  hdrP := mem[sbdDescP]
  hgDescP := mem[sbdDescP + 1]
  nActiveP := mem[sbdDescP + 2]
  nIsLeafP := mem[sbdDescP + 3]
  nLeafEdgeP := mem[sbdDescP + 4]
  nEdgeHeadP := mem[sbdDescP + 8]
  teActiveP := mem[sbdDescP + 9]
  teAdhHeadP := mem[sbdDescP + 10]
  teAdhLenP := mem[sbdDescP + 11]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hPrevP := mem[sbdDescP + 15]
  hNextP := mem[sbdDescP + 16]
  hTorsoEP := mem[sbdDescP + 17]
  aVertP := mem[sbdDescP + 18]
  aNextP := mem[sbdDescP + 19]
  vGlobP := mem[sbdDescP + 20]
  eToHP := mem[sbdDescP + 21]
  gMarkP := mem[sbdDescP + 22]
  bdLen := computeBdP(hgDescP, cPtr, cLen, vOutP, bdOutP, outHdrP)
  x := mapGlobP(vGlobP, bdOutP, gBdOutP, bdLen)
  tC := mem[hdrP]
  teNew := mem[hdrP + 1]
  adhNext := mem[hdrP + 2]
  vNext := mem[hdrP + 3]
  mem[nActiveP + tC] := 1
  mem[nIsLeafP + tC] := 0
  mem[nLeafEdgeP + tC] := 0
  mem[nEdgeHeadP + tC] := 0
  mem[teActiveP + teNew] := 1
  adhNext := addAdhP(teAdhHeadP, teAdhLenP, aVertP, aNextP, adhNext, teNew, gBdOutP, bdLen)
  h1 := teNew + teNew
  h2 := h1 + 1
  mem[hOppP + h1] := h2
  mem[hOppP + h2] := h1
  mem[hEdgeP + h1] := teNew
  mem[hEdgeP + h2] := teNew
  x := linkHalfP(nEdgeHeadP, hNodeP, hPrevP, hNextP, t, h1)
  x := linkHalfP(nEdgeHeadP, hNodeP, hPrevP, hNextP, tC, h2)
  x := arenaP(hgDescP, bdOutP, bdLen, hTorsoEP, eToHP, h1, vGlobP, gMarkP, touchedP, vNext, out2P)
  mem[outHdrP + 1] := adhNext
  return bdLen
}

/-- Input bundle for `sbdSplitSetupSpec`. -/
structure SplitSetupIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  t : ℕ
  C : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ

/-- Output bundle for `sbdSplitSetupSpec`. -/
structure SplitSetupOut where
  vOut' : List ℕ
  bdOut' : List ℕ
  gBdOut' : List ℕ
  aVert' : List ℕ
  aNext' : List ℕ
  slots : List ℕ
  nEdgeHead' : List ℕ
  hNode' : List ℕ
  hPrev' : List ℕ
  hNext' : List ℕ
  nEdgeHead'_1 : List ℕ
  hNode'_1 : List ℕ
  hPrev'_1 : List ℕ
  hNext'_1 : List ℕ
  hg_d : HGState
  vGlob' : List ℕ
  gMark' : List ℕ
  touched' : List ℕ
  vNext' : ℕ
  tLen' : ℕ
  oh0' : ℕ

/-- Pure post-state properties produced by `sbdSplitSetup`. -/
structure SplitSetupPost (I : SplitSetupIn) (U : SplitSetupOut) : Prop where
  vOut_len : U.vOut'.length = I.vOut.length
  bd_len : U.bdOut'.length = I.bdOut.length
  gbd_len : U.gBdOut'.length = I.gBdOut.length
  bd_nd : (U.bdOut'.take (I.S.hg.toHGraph.lam I.C.toFinset)).Nodup
  bd_fin : (U.bdOut'.take (I.S.hg.toHGraph.lam I.C.toFinset)).toFinset = I.S.hg.toHGraph.bd I.C.toFinset
  gbd_pref : U.gBdOut'.take (I.S.hg.toHGraph.lam I.C.toFinset) =
    (U.bdOut'.take (I.S.hg.toHGraph.lam I.C.toFinset)).map (fun lv => I.S.vGlob.getD lv 0)
  aV_len : U.aVert'.length = I.S.aVert.length
  aN_len : U.aNext'.length = I.S.aNext.length
  sl_sll : ValidSLL (U.slots.headD 0) U.aNext' (I.S.adhNext + I.S.hg.toHGraph.lam I.C.toFinset) U.slots
  sl_len : U.slots.length = I.S.hg.toHGraph.lam I.C.toFinset
  sl_map : U.slots.map (fun s => U.aVert'.getD s 0) =
    (U.gBdOut'.take (I.S.hg.toHGraph.lam I.C.toFinset)).reverse
  a_old : ∀ s < I.S.adhNext, U.aVert'.getD s 0 = I.S.aVert.getD s 0 ∧ U.aNext'.getD s 0 = I.S.aNext.getD s 0
  nEH'_len : U.nEdgeHead'.length = (I.S.nEdgeHead.set I.S.nodeNext 0).length
  nEH'1_len : U.nEdgeHead'_1.length = U.nEdgeHead'.length
  nEH'_o : ∀ t' ≠ I.t, U.nEdgeHead'.getD t' 0 = (I.S.nEdgeHead.set I.S.nodeNext 0).getD t' 0
  nEH'1_o : ∀ t' ≠ I.S.nodeNext, U.nEdgeHead'_1.getD t' 0 = U.nEdgeHead'.getD t' 0
  hN'_eq : U.hNode' = I.S.hNode.set (2 * I.S.teNext) I.t
  hN'1_eq : U.hNode'_1 = U.hNode'.set (2 * I.S.teNext + 1) I.S.nodeNext
  hN'_len : U.hNode'.length = I.S.hNode.length
  hN'1_len : U.hNode'_1.length = U.hNode'.length
  hP'_len : U.hPrev'.length = I.S.hPrev.length
  hP'1_len : U.hPrev'_1.length = U.hPrev'.length
  hX'_len : U.hNext'.length = I.S.hNext.length
  hX'1_len : U.hNext'_1.length = U.hNext'.length
  dll_t_a : ValidDLL (U.nEdgeHead'.getD I.t 0) U.hPrev' U.hNext' (2 * (I.S.teNext + 1))
    (2 * I.S.teNext :: I.S.nodeHalfEdges I.t)
  dll_tC_b : ValidDLL (U.nEdgeHead'_1.getD I.S.nodeNext 0) U.hPrev'_1 U.hNext'_1
    (2 * (I.S.teNext + 1)) [2 * I.S.teNext + 1]
  px'_o : ∀ x, x ≠ 2 * I.S.teNext → x ∉ I.S.nodeHalfEdges I.t →
    U.hPrev'.getD x 0 = I.S.hPrev.getD x 0 ∧ U.hNext'.getD x 0 = I.S.hNext.getD x 0
  px'1_o : ∀ x, x ≠ 2 * I.S.teNext + 1 → x ∉ ([] : List ℕ) →
    U.hPrev'_1.getD x 0 = U.hPrev'.getD x 0 ∧ U.hNext'_1.getD x 0 = U.hNext'.getD x 0
  hg_dV : U.hg_d.Valid
  hg_d_capV : U.hg_d.capV = I.S.hg.capV
  hg_d_capE : U.hg_d.capE = I.S.hg.capE
  hg_d_capI : U.hg_d.capI = I.S.hg.capI
  hg_d_eN : U.hg_d.edgeNext = I.S.hg.edgeNext + 2
  hg_d_iN : U.hg_d.incNext = I.S.hg.incNext + 2 * I.S.hg.toHGraph.lam I.C.toFinset
  hg_d_num : U.hg_d.numEdges = I.S.hg.numEdges + 2
  hg_d_tot : U.hg_d.totalInc = I.S.hg.totalInc + 2 * I.S.hg.toHGraph.lam I.C.toFinset
  hg_d_edges : U.hg_d.toHGraph.edges =
    insert (I.S.hg.edgeNext + 1) (insert I.S.hg.edgeNext I.S.hg.toHGraph.edges)
  hg_d_inc_heT : U.hg_d.toHGraph.inc I.S.hg.edgeNext = I.S.hg.toHGraph.bd I.C.toFinset
  hg_d_inc_old : ∀ e ∈ I.S.hg.toHGraph.edges, U.hg_d.toHGraph.inc e = I.S.hg.toHGraph.inc e
  hg_d_vDeg : ∀ v < I.S.hg.capV, U.hg_d.vDeg.getD v 0 ≤ I.S.hg.vDeg.getD v 0 + 2
  vGd_len : U.vGlob'.length = I.S.vGlob.length
  gMd_len : U.gMark'.length = I.S.gMark.length
  tcd_len : U.touched'.length = I.touched.length
  vNd_lo : I.S.vNext ≤ U.vNext'
  vNd_hi : U.vNext' ≤ I.S.vNext + I.S.hg.toHGraph.lam I.C.toFinset
  tLd_hi : U.tLen' ≤ I.S.hg.toHGraph.lam I.C.toFinset
  vGd_old : ∀ lv < I.S.vNext, U.vGlob'.getD lv 0 = I.S.vGlob.getD lv 0
  dst_d_p : ∀ lv ∈ U.hg_d.toHGraph.inc (I.S.hg.edgeNext + 1),
    lv < U.vNext' ∧ U.vGlob'.getD lv 0 < I.S.gMark.length ∧ U.gMark'.getD (U.vGlob'.getD lv 0) 0 = lv + 1
  dst_d_img : (U.hg_d.toHGraph.inc (I.S.hg.edgeNext + 1)).image (fun lv => U.vGlob'.getD lv 0) =
    (I.S.hg.toHGraph.bd I.C.toFinset).image (fun lu => I.S.vGlob.getD lu 0)
  gMd_inv : ∀ gx < I.S.gMark.length, 0 < U.gMark'.getD gx 0 →
    U.gMark'.getD gx 0 - 1 < U.vNext' ∧ U.vGlob'.getD (U.gMark'.getD gx 0 - 1) 0 = gx
  gMd_new : ∀ gx < I.S.gMark.length, I.S.gMark.getD gx 0 = 0 → 0 < U.gMark'.getD gx 0 →
    I.S.vNext ≤ U.gMark'.getD gx 0 - 1
  tcd_b : ∀ j < U.tLen', U.touched'.getD j 0 < I.S.gMark.length
  tcd_nz : ∀ gx < I.S.gMark.length, U.gMark'.getD gx 0 ≠ 0 → ∃ j < U.tLen', U.touched'.getD j 0 = gx

/-- Packed node/tree-edge spatial post-state for `sbdSplitSetup`. -/
def sbdSetupNodeAssn (I : SplitSetupIn) (U : SplitSetupOut) : Assn :=
  let bdLen := I.S.hg.toHGraph.lam I.C.toFinset
  Assn.list I.L.descP I.L.descList *
  Assn.list I.L.hdrP [I.S.nodeNext, I.S.teNext, I.S.adhNext, I.S.vNext, I.S.root] *
  Assn.list I.L.nActiveP (I.S.nActive.set I.S.nodeNext 1) *
  Assn.list I.L.nIsLeafP (I.S.nIsLeaf.set I.S.nodeNext 0) *
  Assn.list I.L.nLeafEdgeP (I.S.nLeafEdge.set I.S.nodeNext 0) *
  Assn.list I.L.nEdgeHeadP U.nEdgeHead'_1 *
  Assn.list I.L.teActiveP (I.S.teActive.set I.S.teNext 1) *
  Assn.list I.L.teAdhHeadP (I.S.teAdhHead.set I.S.teNext (U.slots.headD 0)) *
  Assn.list I.L.teAdhLenP (I.S.teAdhLen.set I.S.teNext bdLen) *
  Assn.list I.L.hNodeP U.hNode'_1

/-- Packed half-edge/adhesion/arena spatial post-state for `sbdSplitSetup`. -/
def sbdSetupEdgeAssn (I : SplitSetupIn) (U : SplitSetupOut) : Assn :=
  Assn.list I.L.hOppP ((I.S.hOpp.set (2 * I.S.teNext) (2 * I.S.teNext + 1)).set (2 * I.S.teNext + 1) (2 * I.S.teNext)) *
  Assn.list I.L.hEdgeP ((I.S.hEdge.set (2 * I.S.teNext) I.S.teNext).set (2 * I.S.teNext + 1) I.S.teNext) *
  Assn.list I.L.hPrevP U.hPrev'_1 *
  Assn.list I.L.hNextP U.hNext'_1 *
  Assn.list I.L.hTorsoEP ((I.S.hTorsoE.set (2 * I.S.teNext) I.S.hg.edgeNext).set (2 * I.S.teNext + 1) (I.S.hg.edgeNext + 1)) *
  Assn.list I.L.aVertP U.aVert' * Assn.list I.L.aNextP U.aNext' *
  hgAssn I.L.hgL U.hg_d * Assn.list I.L.vGlobP U.vGlob' *
  Assn.list I.L.eToHP ((I.S.eToH.set I.S.hg.edgeNext (2 * I.S.teNext)).set (I.S.hg.edgeNext + 1) (2 * I.S.teNext + 1)) *
  Assn.list I.L.gMarkP U.gMark'

/-- Packed scratch-buffer spatial post-state for `sbdSplitSetup`. -/
def sbdSetupBufAssn (I : SplitSetupIn) (cP vOutP bdOutP gBdOutP tcP ohP o2P : ℕ)
    (U : SplitSetupOut) : Assn :=
  let bdLen := I.S.hg.toHGraph.lam I.C.toFinset
  Assn.list cP I.C * Assn.list vOutP U.vOut' * Assn.list bdOutP U.bdOut' *
  Assn.list gBdOutP U.gBdOut' * Assn.list tcP U.touched' *
  (ohP ↦ U.oh0') * (ohP + 1 ↦ I.S.adhNext + bdLen) * (o2P ↦ U.vNext') * (o2P + 1 ↦ U.tLen')

lemma sbdSetupNodeAssn_unfold (I : SplitSetupIn) (U : SplitSetupOut) :
    sbdSetupNodeAssn I U =
      Assn.list I.L.descP I.L.descList *
      Assn.list I.L.hdrP [I.S.nodeNext, I.S.teNext, I.S.adhNext, I.S.vNext, I.S.root] *
      Assn.list I.L.nActiveP (I.S.nActive.set I.S.nodeNext 1) *
      Assn.list I.L.nIsLeafP (I.S.nIsLeaf.set I.S.nodeNext 0) *
      Assn.list I.L.nLeafEdgeP (I.S.nLeafEdge.set I.S.nodeNext 0) *
      Assn.list I.L.nEdgeHeadP U.nEdgeHead'_1 *
      Assn.list I.L.teActiveP (I.S.teActive.set I.S.teNext 1) *
      Assn.list I.L.teAdhHeadP (I.S.teAdhHead.set I.S.teNext (U.slots.headD 0)) *
      Assn.list I.L.teAdhLenP (I.S.teAdhLen.set I.S.teNext (I.S.hg.toHGraph.lam I.C.toFinset)) *
      Assn.list I.L.hNodeP U.hNode'_1 := rfl

lemma sbdSetupEdgeAssn_unfold (I : SplitSetupIn) (U : SplitSetupOut) :
    sbdSetupEdgeAssn I U =
      Assn.list I.L.hOppP ((I.S.hOpp.set (2 * I.S.teNext) (2 * I.S.teNext + 1)).set (2 * I.S.teNext + 1) (2 * I.S.teNext)) *
      Assn.list I.L.hEdgeP ((I.S.hEdge.set (2 * I.S.teNext) I.S.teNext).set (2 * I.S.teNext + 1) I.S.teNext) *
      Assn.list I.L.hPrevP U.hPrev'_1 *
      Assn.list I.L.hNextP U.hNext'_1 *
      Assn.list I.L.hTorsoEP ((I.S.hTorsoE.set (2 * I.S.teNext) I.S.hg.edgeNext).set (2 * I.S.teNext + 1) (I.S.hg.edgeNext + 1)) *
      Assn.list I.L.aVertP U.aVert' * Assn.list I.L.aNextP U.aNext' *
      hgAssn I.L.hgL U.hg_d * Assn.list I.L.vGlobP U.vGlob' *
      Assn.list I.L.eToHP ((I.S.eToH.set I.S.hg.edgeNext (2 * I.S.teNext)).set (I.S.hg.edgeNext + 1) (2 * I.S.teNext + 1)) *
      Assn.list I.L.gMarkP U.gMark' := rfl

lemma sbdSetupBufAssn_unfold (I : SplitSetupIn) (cP vOutP bdOutP gBdOutP tcP ohP o2P : ℕ)
    (U : SplitSetupOut) :
    sbdSetupBufAssn I cP vOutP bdOutP gBdOutP tcP ohP o2P U =
      Assn.list cP I.C * Assn.list vOutP U.vOut' * Assn.list bdOutP U.bdOut' *
      Assn.list gBdOutP U.gBdOut' * Assn.list tcP U.touched' *
      (ohP ↦ U.oh0') * (ohP + 1 ↦ I.S.adhNext + I.S.hg.toHGraph.lam I.C.toFinset) *
      (o2P ↦ U.vNext') * (o2P + 1 ↦ U.tLen') := rfl

def sbdSplitSetupSpec (w : ℕ) : Spec SplitSetupIn where
  pre := fun I args =>
    ⨆ (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (ohP : ℕ) (o2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ),
      let sumC := (I.C.map fun e => (I.S.hg.toHGraph.inc e).card).sum
      ⌜args = [I.L.descP, I.t, cP, I.C.length, vOutP, bdOutP, gBdOutP, tcP, ohP, o2P] ∧
        I.S.ValidAdh I.G ∧
        I.t < I.S.capN ∧ I.S.nActive.getD I.t 0 = 1 ∧ I.S.nIsLeaf.getD I.t 0 = 0 ∧
        I.C.Nodup ∧ (∀ e ∈ I.C, e ∈ I.S.torsoEdgeSet I.t) ∧
        2 ≤ I.C.length ∧ I.C.length + 2 ≤ I.S.nDeg.getD I.t 0 ∧
        I.S.nodeNext + 1 ≤ I.S.capN ∧ I.S.teNext + 1 ≤ I.S.capTE ∧
        I.S.adhNext + sumC ≤ I.S.capA ∧ I.S.vNext + 2 * sumC ≤ I.S.hg.capV ∧
        I.S.hg.edgeNext + I.C.length + 2 ≤ I.S.hg.capE ∧
        I.S.hg.incNext + 3 * sumC ≤ I.S.hg.capI ∧
        sumC ≤ I.vOut.length ∧ sumC ≤ I.bdOut.length ∧ sumC ≤ I.gBdOut.length ∧
        2 * sumC ≤ I.touched.length ∧
        I.S.nodeNext + 1 < 2 ^ w ∧ 2 * (I.S.teNext + 1) < 2 ^ w ∧
        I.S.adhNext + sumC < 2 ^ w ∧ I.S.vNext + 2 * sumC + 1 < 2 ^ w ∧
        2 * sumC + 1 < 2 ^ w ∧ I.S.hg.numEdges + 4 < 2 ^ w ∧
        I.S.hg.totalInc + 3 * sumC < 2 ^ w ∧
        (∀ lv < I.S.hg.capV, I.S.hg.vDeg.getD lv 0 + I.C.length + 3 < 2 ^ w) ∧
        I.C.length + 2 * sumC + 2 < 2 ^ w ∧
        I.L.AddrsOk I.S w ∧
        cP + I.C.length < 2 ^ w ∧ vOutP + I.vOut.length < 2 ^ w ∧
        bdOutP + I.bdOut.length < 2 ^ w ∧ gBdOutP + I.gBdOut.length < 2 ^ w ∧
        tcP + I.touched.length < 2 ^ w ∧ ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
      Assn.list I.L.descP I.L.descList *
      Assn.list I.L.hdrP [I.S.nodeNext, I.S.teNext, I.S.adhNext, I.S.vNext, I.S.root] *
      Assn.list I.L.nActiveP I.S.nActive * Assn.list I.L.nIsLeafP I.S.nIsLeaf *
      Assn.list I.L.nLeafEdgeP I.S.nLeafEdge * Assn.list I.L.nEdgeHeadP I.S.nEdgeHead *
      sbdEdgeAssn I.L I.S * sbdAdhAssn I.L I.S * sbdArenaAssn I.L I.S *
      Assn.list cP I.C * Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut *
      Assn.list gBdOutP I.gBdOut * Assn.list tcP I.touched *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1)
  post := fun I args r =>
    ⨆ (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (ohP : ℕ) (o2P : ℕ)
      (U : SplitSetupOut),
      ⌜args = [I.L.descP, I.t, cP, I.C.length, vOutP, bdOutP, gBdOutP, tcP, ohP, o2P] ∧
        r = I.S.hg.toHGraph.lam I.C.toFinset ∧
        SplitSetupPost I U⌝ *
      sbdSetupNodeAssn I U * sbdSetupEdgeAssn I U *
      sbdSetupBufAssn I cP vOutP bdOutP gBdOutP tcP ohP o2P U

/-- **Korhonen, Lemma 8.2 (`lem:sbdchippingalgo`)**:
Split internal node `t` of a dynamic superbranch decomposition `S` along a duplicate-free list
`C ⊆ E(torso(t))` (`|C| ≥ 2`, `|C̄| ≥ 2`) into adjacent internal nodes `t` (carrying `C̄`) and
`tC = S.nodeNext` (carrying `C`, returned) with new tree edge `teNew = S.teNext` of adhesion
`bd_{torso(t)}(C)`, recording the translated arena edge IDs in `mapOut[0..|C|-1]`, in deterministic
time `O(∑_{e ∈ C} (|V(e)| + 1) + 1) ≤ O(|C| · (adhsize(𝒯) + 1) + 1)`. -/

lemma lam_le_sumC (H : HGraph ℕ ℕ) {C : List ℕ} (hC : ∀ e ∈ C, e ∈ H.edges) :
    H.lam C.toFinset ≤ (C.map fun e => (H.inc e).card).sum := by
  have h3 : (H.edgeVerts C.toFinset).card ≤ (C.map fun e => (H.inc e).card).sum := by
    clear hC
    induction C with
    | nil => simp
    | cons e rest ih =>
      simp only [List.toFinset_cons, HGraph.edgeVerts, Finset.biUnion_insert, List.map_cons, List.sum_cons]
      have hle := Finset.card_union_le (H.inc e) (rest.toFinset.biUnion H.inc)
      exact le_trans hle (Nat.add_le_add_left ih _)
  have h1 : C.toFinset ⊆ H.edges := fun e he => hC e (List.mem_toFinset.mp he)
  exact le_trans (Finset.card_le_card (H.bd_subset_edgeVerts h1)) h3

set_option maxHeartbeats 800000 in
/-- Verification of `sbdSplitSetup` (Steps 1–7 of Korhonen, Lemma 8.2). -/
theorem sbdSplitSetup_meets {w : ℕ} {p : Program}
    {f computeBdP mapGlobP addAdhP linkHalfP arenaP : ℕ}
    (hp : p.procs[f]? = some (sbdSplitSetup computeBdP mapGlobP addAdhP linkHalfP arenaP))
    (hbd : Meets w p computeBdP ((hgComputeBdSpec w).withCost fun x _ => 220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hmap : Meets w p mapGlobP ((sbdMapGlobListSpec w).withCost fun x _ => 45 * x.2.2.2 + 30))
    (hadh : Meets w p addAdhP ((sbdAddAdhListSpec w).withCost fun x _ => 50 * x.2.2.2.2.2.2.2 + 50))
    (hlnk : Meets w p linkHalfP ((sbdLinkHalfSpec w).withCost fun _ _ => 100))
    (harena : Meets w p arenaP ((sbdSplitSetupArenaSpec w).withCost fun I _ =>
      560 * I.bdLen + 390)) :
    Meets w p f ((sbdSplitSetupSpec w).withCost fun I _ =>
      900 * edgeSetWork I.S.hg.toHGraph I.C + 1100) := by
  sep_enter ⟨G, L, S, t, C, vOut, bdOut, gBdOut, touched⟩
    with hVA ht_lt ht_act ht_int hCnd hCsub hCge2 hCcompl
      hnCap hteCap haCap hvCap heCap hiCap hvOcap hbdOcap hgbdOcap htcCap
      hnW hteW haW hvW h2sumW hnumW htotW hdegW hCsumW
      hAddrs hcP hvOP hbdOP hgbdOP htcP hohP ho2P
  have hV := hVA.1
  let tN : S.ActiveNode := ⟨t, ht_lt, ht_act⟩
  have ht_lt_next : t < S.nodeNext := hV.active_lt t ht_lt ht_act
  have ht_ne_tC : t ≠ S.nodeNext := by wr_omega
  have ht_deg : 2 ≤ S.activeTree.degree tN := by
    by_contra hlt; have := (hV.leaf_flag tN).1.mpr (by wr_omega); dsimp only [tN] at this; wr_omega
  have hC_in_hg : ∀ e ∈ C, e ∈ S.hg.toHGraph.edges := fun e he => by
    have heT := hCsub e he
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h, hh, rfl⟩ := heT
    exact (hV.arena_edge_of_half tN ht_deg h hh).1
  wr_set sumC := (C.map fun e => (S.hg.toHGraph.inc e).card).sum
  have hlam_le : S.hg.toHGraph.lam C.toFinset ≤ sumC := lam_le_sumC S.hg.toHGraph hC_in_hg
  have hsum_le_W : sumC ≤ edgeSetWork S.hg.toHGraph C := by
    unfold edgeSetWork; dsimp only [sumC]
    have : (C.map fun e => (S.hg.toHGraph.inc e).card).sum ≤ (C.map fun e => (S.hg.toHGraph.inc e).card + 1).sum := by
      induction C with | nil => simp | cons _ _ ih => simp [List.map_cons, List.sum_cons]; wr_omega
    wr_omega
  -- Read the 20 descriptor words BEFORE unpacking `sbdEdgeAssn`/`sbdAdhAssn`/`sbdArenaAssn`!
  sep_apply (sbd_list_23_eq L)
  have hD23 := hAddrs.descP
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  clear hD23
  -- Unpack `sbdArenaAssn` only for Steps 1–2 (`computeBdP`, `mapGlobP`)!
  sep_apply (sbdArenaAssn_unfold L S)
  -- Step 1: `bdLen := computeBdP(hgDescP, cPtr, cLen, vOutP, bdOutP, outHdrP)`
  have hhgV := hV.hg_valid
  have hA_d := hAddrs.hgDescP; have hA_vD := hAddrs.hgVDegP; have hA_vM := hAddrs.hgVMarkP
  have hA_eH := hAddrs.hgEIncHeadP; have hA_iV := hAddrs.hgIncVP; have hA_eiN := hAddrs.hgEiNextP
  sep_step from (L.hgL, S.hg, C, vOut, bdOut)
  clear hA_vM
  wr_set bdLen := S.hg.toHGraph.lam C.toFinset
  have hbd_nd : (bdOut'.take bdLen).Nodup := by assumption
  have hbd_fin : (bdOut'.take bdLen).toFinset = S.hg.toHGraph.bd C.toFinset := by assumption
  have hbd_len : bdOut'.length = bdOut.length := by assumption
  have hvOut_len : vOut'.length = vOut.length := by assumption
  have hbd_bridge := arena_bd_image_eq_torso_bd hVA ht_deg (fun e he => hCsub e (List.mem_toFinset.mp he))
  have hbd_in_b : ∀ i < bdLen, bdOut'.getD i 0 ∈ S.hg.toHGraph.bd C.toFinset := fun i hi => by
    rw [← hbd_fin, List.mem_toFinset]
    have h1 : i < (bdOut'.take bdLen).length := by rw [List.length_take]; wr_omega
    have h2 : (bdOut'.take bdLen)[i]'h1 = bdOut'.getD i 0 := by
      rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
    rw [← h2]; exact List.getElem_mem h1
  have hbd_lt_vGlob : ∀ i < bdLen, bdOut'.getD i 0 < S.vGlob.length := fun i hi => by
    rw [hV.len_vGlob]
    exact lt_of_lt_of_le (hbd_bridge.2.2.2.2 _ (hbd_in_b i hi)).2.1 hV.vNext_le
  -- Step 2: `mapGlobP(vGlobP, bdOutP, gBdOutP, bdLen)`
  have hA_vg : L.vGlobP + S.vGlob.length < 2 ^ w := by rw [hV.len_vGlob]; exact hAddrs.vGlobP
  have hA_bdO : bdOutP + bdOut'.length < 2 ^ w := by rw [hbd_len]; exact hbdOP
  sep_step from (S.vGlob, bdOut', gBdOut, bdLen)
  clear hA_vg hA_bdO
  have hgbd_len : outBuf'.length = gBdOut.length := by assumption
  have hgbd_pref : outBuf'.take bdLen = (bdOut'.take bdLen).map (fun lv => S.vGlob.getD lv 0) := by assumption
  -- Step 3: read header `[tC, teNew, adhNext, vNext]` (repack immediately!), init node `tC` & edge `teNew`.
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (sbdAdhAssn_unfold L S)
  have hA_hdr := hAddrs.hdrP
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
  have hlen_nA := hV.len_nActive; have hlen_nIL := hV.len_nIsLeaf
  have hlen_nLE := hV.len_nLeafEdge; have hlen_nEH := hV.len_nEdgeHead
  have hlen_teA := hV.len_teActive
  have hA_nA := hAddrs.nActiveP; have hA_nIL := hAddrs.nIsLeafP
  have hA_nLE := hAddrs.nLeafEdgeP; have hA_nEH := hAddrs.nEdgeHeadP; have hA_teA := hAddrs.teActiveP
  sep_step; sep_step; sep_step; sep_step; sep_step
  clear hA_nA hA_nIL hA_nLE hA_teA
  -- Step 4: `adhNext := addAdhP(...)`
  have hlen_teAH := hV.len_teAdhHead; have hlen_teAL := hV.len_teAdhLen
  have hlen_aV := hV.len_aVert; have hlen_aN := hV.len_aNext
  have hA_teAH : L.teAdhHeadP + S.teAdhHead.length < 2 ^ w := by rw [hlen_teAH]; exact hAddrs.teAdhHeadP
  have hA_teAL : L.teAdhLenP + S.teAdhLen.length < 2 ^ w := by rw [hlen_teAL]; exact hAddrs.teAdhLenP
  have hA_aV : L.aVertP + S.aVert.length < 2 ^ w := by rw [hlen_aV]; exact hAddrs.aVertP
  have hA_aN : L.aNextP + S.aNext.length < 2 ^ w := by rw [hlen_aN]; exact hAddrs.aNextP
  have hA_gbd' : gBdOutP + outBuf'.length < 2 ^ w := by rw [hgbd_len]; exact hgbdOP
  have hadh_pos := hV.adhNext_pos
  sep_step from (S.teAdhHead, S.teAdhLen, S.aVert, S.aNext, S.adhNext, S.teNext, outBuf', bdLen)
  clear hA_teAH hA_teAL hA_aV hA_aN hA_gbd'
  have haV_len : aVert'.length = S.aVert.length := by assumption
  have haN_len : aNext'.length = S.aNext.length := by assumption
  have hsl_sll : ValidSLL (slots.headD 0) aNext' (S.adhNext + bdLen) slots := by assumption
  have hsl_len : slots.length = bdLen := by assumption
  have hsl_map : slots.map (fun s => aVert'.getD s 0) = (outBuf'.take bdLen).reverse := by assumption
  have ha_old : ∀ s < S.adhNext, aVert'.getD s 0 = S.aVert.getD s 0 ∧ aNext'.getD s 0 = S.aNext.getD s 0 := by assumption
  -- Step 5: `h1 := teNew + teNew`, `h2 := h1 + 1`, set `hOpp`, `hEdge`, link `h1` to `t`, link `h2` to `tC`.
  have hlen_hO := hV.len_hOpp; have hlen_hE := hV.len_hEdge
  have hA_hO := hAddrs.hOppP; have hA_hE := hAddrs.hEdgeP
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  clear hA_hO hA_hE
  have hh1_2 : S.teNext + S.teNext = 2 * S.teNext := by wr_omega
  rw [hh1, hh1_2]
  -- Link `h1` to `t`
  have hdll_t_0 : ValidDLL ((S.nEdgeHead.set S.nodeNext 0).getD t 0) S.hPrev S.hNext (2 * (S.teNext + 1)) (S.nodeHalfEdges t) := by
    rw [hg_getD_set_ne ht_ne_tC.symm]
    exact validDLL_mono_cap (hV.node_dll t ht_lt ht_act).1 (by wr_omega)
  have hh1_not_t : 2 * S.teNext ∉ S.nodeHalfEdges t := fun hm => by
    have := ((hV.node_dll t ht_lt ht_act).1.bounds (2 * S.teNext) hm).2; wr_omega
  have hlen_hN := hV.len_hNode; have hlen_hP := hV.len_hPrev; have hlen_hX := hV.len_hNext
  have hA_nEH' : L.nEdgeHeadP + (S.nEdgeHead.set S.nodeNext 0).length < 2 ^ w := by simp [hlen_nEH]; exact hA_nEH
  have hA_hN : L.hNodeP + S.hNode.length < 2 ^ w := by rw [hlen_hN]; exact hAddrs.hNodeP
  have hA_hP : L.hPrevP + S.hPrev.length < 2 ^ w := by rw [hlen_hP]; exact hAddrs.hPrevP
  have hA_hX : L.hNextP + S.hNext.length < 2 ^ w := by rw [hlen_hX]; exact hAddrs.hNextP
  have hte_pos := hV.teNext_pos
  sep_step from (S.nEdgeHead.set S.nodeNext 0, S.hNode, S.hPrev, S.hNext, 2 * (S.teNext + 1), t, 2 * S.teNext, S.nodeHalfEdges t)
  have hnEH'_len : nEdgeHead'.length = (S.nEdgeHead.set S.nodeNext 0).length := by assumption
  have hnEH'_o : ∀ t' ≠ t, nEdgeHead'.getD t' 0 = (S.nEdgeHead.set S.nodeNext 0).getD t' 0 := by assumption
  have hhN'_eq : hNode' = S.hNode.set (2 * S.teNext) t := by assumption
  have hhN'_len : hNode'.length = S.hNode.length := by assumption
  have hhP'_len : hPrev'.length = S.hPrev.length := by assumption
  have hhX'_len : hNext'.length = S.hNext.length := by assumption
  have hdll_t_a : ValidDLL (nEdgeHead'.getD t 0) hPrev' hNext' (2 * (S.teNext + 1)) (2 * S.teNext :: S.nodeHalfEdges t) := by assumption
  have hpx'_o : ∀ x, x ≠ 2 * S.teNext → x ∉ S.nodeHalfEdges t →
      hPrev'.getD x 0 = S.hPrev.getD x 0 ∧ hNext'.getD x 0 = S.hNext.getD x 0 := by assumption
  -- Link `h2` to `tC`
  have hneh_a_tC : nEdgeHead'.getD S.nodeNext 0 = 0 := by
    rw [hnEH'_o S.nodeNext ht_ne_tC.symm, hg_getD_set_self (by wr_omega)]
  have hdll_tC_empty : ValidDLL (nEdgeHead'.getD S.nodeNext 0) hPrev' hNext' (2 * (S.teNext + 1)) ([] : List ℕ) := by
    rw [hneh_a_tC]; exact ValidDLL.nil _ _ _
  have hA_nEHa : L.nEdgeHeadP + nEdgeHead'.length < 2 ^ w := by rw [hnEH'_len]; exact hA_nEH'
  have hA_hNa : L.hNodeP + hNode'.length < 2 ^ w := by rw [hhN'_len]; exact hA_hN
  have hA_hPa : L.hPrevP + hPrev'.length < 2 ^ w := by rw [hhP'_len]; exact hA_hP
  have hA_hXa : L.hNextP + hNext'.length < 2 ^ w := by rw [hhX'_len]; exact hA_hX
  have hh2_pos : 0 < 2 * S.teNext + 1 := Nat.succ_pos _
  have hh2_lt : 2 * S.teNext + 1 < 2 * (S.teNext + 1) := by wr_omega
  have hh2_not_nil : 2 * S.teNext + 1 ∉ ([] : List ℕ) := List.not_mem_nil
  have htC_lt_neh : S.nodeNext < nEdgeHead'.length := by rw [hnEH'_len, List.length_set, hlen_nEH]; exact Nat.lt_of_succ_le hnCap
  have h2te_le_hN : 2 * (S.teNext + 1) ≤ hNode'.length := by rw [hhN'_len, hlen_hN]; exact Nat.mul_le_mul_left 2 hteCap
  have h2te_le_hP : 2 * (S.teNext + 1) ≤ hPrev'.length := by rw [hhP'_len, hlen_hP]; exact Nat.mul_le_mul_left 2 hteCap
  have h2te_le_hX : 2 * (S.teNext + 1) ≤ hNext'.length := by rw [hhX'_len, hlen_hX]; exact Nat.mul_le_mul_left 2 hteCap
  sep_step from (nEdgeHead', hNode', hPrev', hNext', 2 * (S.teNext + 1), S.nodeNext, 2 * S.teNext + 1, ([] : List ℕ))
  clear hA_nEH' hA_hN hA_hP hA_hX hA_nEHa hA_hNa hA_hPa hA_hXa hdll_t_0 hdll_tC_empty hneh_a_tC
    hh2_pos hh2_lt hh2_not_nil htC_lt_neh h2te_le_hN h2te_le_hP h2te_le_hX
  have hnEH'1_len : nEdgeHead'_1.length = nEdgeHead'.length := by assumption
  have hnEH'1_o : ∀ t' ≠ S.nodeNext, nEdgeHead'_1.getD t' 0 = nEdgeHead'.getD t' 0 := by assumption
  have hhN'1_eq : hNode'_1 = hNode'.set (2 * S.teNext + 1) S.nodeNext := by assumption
  have hhN'1_len : hNode'_1.length = hNode'.length := by assumption
  have hhP'1_len : hPrev'_1.length = hPrev'.length := by assumption
  have hhX'1_len : hNext'_1.length = hNext'.length := by assumption
  have hdll_tC_b : ValidDLL (nEdgeHead'_1.getD S.nodeNext 0) hPrev'_1 hNext'_1 (2 * (S.teNext + 1)) [2 * S.teNext + 1] := by assumption
  have hpx'1_o : ∀ x, x ≠ 2 * S.teNext + 1 → x ∉ ([] : List ℕ) →
      hPrev'_1.getD x 0 = hPrev'.getD x 0 ∧ hNext'_1.getD x 0 = hNext'.getD x 0 := by assumption
  -- Step 6: `x := arenaP(...)` adds the arena hyperedges `heT` (vertices `bd(C)`) and `heTC`.
  have hgM0_zero : ∀ gx < S.gMark.length, S.gMark.getD gx 0 = 0 := fun gx hgx => by
    rw [hV.gMark_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hV.gMark_zero] at hgx; exact hgx), List.getElem_replicate]; rfl
  have hbdLen_le_bdo : bdLen ≤ bdOut'.length := le_trans hlam_le (by rw [hbd_len]; exact hbdOcap)
  have hbd_p : ∀ v ∈ bdOut'.take bdLen, v < S.vNext ∧ S.vGlob.getD v 0 < S.gMark.length :=
    fun v hv => by
      have hv' : v ∈ S.hg.toHGraph.bd C.toFinset := hbd_fin ▸ List.mem_toFinset.mpr hv
      rw [hV.len_gMark]; exact (hbd_bridge.2.2.2.2 v hv').2
  have hbd_inj : ∀ v₁ ∈ bdOut'.take bdLen, ∀ v₂ ∈ bdOut'.take bdLen,
      S.vGlob.getD v₁ 0 = S.vGlob.getD v₂ 0 → v₁ = v₂ := fun v₁ h1' v₂ h2' heq => by
    have h1'' : v₁ ∈ S.hg.toHGraph.bd C.toFinset := hbd_fin ▸ List.mem_toFinset.mpr h1'
    have h2'' : v₂ ∈ S.hg.toHGraph.bd C.toFinset := hbd_fin ▸ List.mem_toFinset.mpr h2'
    exact hV.arena_vGlob_inj tN ht_deg v₁ (hbd_bridge.2.2.2.2 v₁ h1'').1 v₂
      (hbd_bridge.2.2.2.2 v₂ h2'').1 heq
  have hlenVG := hV.len_vGlob
  have hvN_cap : S.vNext + bdLen ≤ S.hg.capV := by wr_omega
  have htc_cap : bdLen ≤ touched.length := by wr_omega
  have heN_cap : S.hg.edgeNext + 2 ≤ S.hg.capE := by wr_omega
  have hiN_cap : S.hg.incNext + 2 * bdLen ≤ S.hg.capI := by wr_omega
  have htot2 : S.hg.totalInc + 2 * bdLen < 2 ^ w := by wr_omega
  have hdeg2 : ∀ v < S.hg.capV, S.hg.vDeg.getD v 0 + 2 < 2 ^ w := fun v hv => by
    have := hdegW v hv; wr_omega
  have hnum2 : S.hg.numEdges + 2 < 2 ^ w := by wr_omega
  have hvNW2 : S.vNext + bdLen + 1 < 2 ^ w := by wr_omega
  have hlen_hTE := hV.len_hTorsoE; have hlen_eT := hV.len_eToH
  have hh1_lt : 2 * S.teNext + 1 < S.hTorsoE.length := by rw [hlen_hTE]; wr_omega
  have heN_lt : S.hg.edgeNext + 1 < S.eToH.length := by rw [hlen_eT]; wr_omega
  have hA_h := hAddrs.hgHdrP; have hA_eA := hAddrs.hgEActiveP; have hA_eS := hAddrs.hgESizeP
  have hA_vH := hAddrs.hgVIncHeadP; have hA_iE := hAddrs.hgIncEP
  have hA_viP := hAddrs.hgViPrevP; have hA_viN := hAddrs.hgViNextP
  have hA_bdO2 : bdOutP + bdOut'.length < 2 ^ w := by rw [hbd_len]; exact hbdOP
  have hA_hTE : L.hTorsoEP + S.hTorsoE.length < 2 ^ w := by rw [hlen_hTE]; exact hAddrs.hTorsoEP
  have hA_eT : L.eToHP + S.eToH.length < 2 ^ w := by rw [hlen_eT]; exact hAddrs.eToHP
  have hA_vg0 : L.vGlobP + S.vGlob.length < 2 ^ w := by rw [hV.len_vGlob]; exact hAddrs.vGlobP
  have hA_gm0 : L.gMarkP + S.gMark.length < 2 ^ w := by rw [hV.len_gMark]; exact hAddrs.gMarkP
  sep_step from (SplitArenaIn.mk L.hgL S.hg bdOut' bdLen S.hTorsoE S.eToH (2 * S.teNext) S.vGlob
    S.gMark touched S.vNext)
  clear hgM0_zero hbd_p hbd_inj hlenVG hvN_cap htc_cap heN_cap hiN_cap htot2 hdeg2 hnum2 hvNW2
    hh1_lt heN_lt hA_d hA_h hA_eA hA_eS hA_vD hA_vH hA_eH hA_iV hA_iE hA_viP hA_viN hA_eiN
    hA_bdO2 hA_hTE hA_eT hA_vg0 hA_gm0
  have hAr : SplitArenaPost (SplitArenaIn.mk L.hgL S.hg bdOut' bdLen S.hTorsoE S.eToH (2 * S.teNext)
      S.vGlob S.gMark touched S.vNext) hg' vGlob' gMark' touched' vNext' tLen' := by assumption
  have hvLen_eq : vLen = (S.hg.toHGraph.edgeVerts C.toFinset).card := by assumption
  rw [hvLen_eq]
  -- `mem[outHdrP + 1] := adhNext`, then `return bdLen`.
  have hohP_1 : ohP + 1 < 2 ^ w := lt_trans (Nat.add_lt_add_left (by decide : 1 < 2) _) hohP
  have hadhN_W : adhNext < 2 ^ w := by
    rw [hadhNext]; exact lt_of_le_of_lt (Nat.add_le_add_left hlam_le _) haW
  sep_step
  rw [hadhNext]
  clear hohP_1 hadhN_W
  have hdst_d_img : (hg'.toHGraph.inc (S.hg.edgeNext + 1)).image (fun lv => vGlob'.getD lv 0) =
      (S.hg.toHGraph.bd C.toFinset).image (fun lu => S.vGlob.getD lu 0) := by
    rw [hAr.dst_img]; dsimp only; rw [hbd_fin]
  have hinc_heT : hg'.toHGraph.inc S.hg.edgeNext = S.hg.toHGraph.bd C.toFinset := by
    rw [hAr.inc_heT]; exact hbd_fin
  wr_set I0 : SplitSetupIn := ⟨G, L, S, t, C, vOut, bdOut, gBdOut, touched⟩
  wr_set U : SplitSetupOut :=
    ⟨vOut', bdOut', outBuf', aVert', aNext', slots, nEdgeHead', hNode', hPrev', hNext',
      nEdgeHead'_1, hNode'_1, hPrev'_1, hNext'_1, hg', vGlob', gMark', touched', vNext', tLen',
      (S.hg.toHGraph.edgeVerts C.toFinset).card⟩
  have hPost : SplitSetupPost I0 U :=
    ⟨hvOut_len, hbd_len, hgbd_len, hbd_nd, hbd_fin, hgbd_pref, haV_len, haN_len,
     hsl_sll, hsl_len, hsl_map, ha_old, hnEH'_len, hnEH'1_len, hnEH'_o, hnEH'1_o,
     hhN'_eq, hhN'1_eq, hhN'_len, hhN'1_len, hhP'_len, hhP'1_len, hhX'_len, hhX'1_len,
     hdll_t_a, hdll_tC_b, hpx'_o, hpx'1_o,
     hAr.valid, hAr.capV, hAr.capE, hAr.capI, hAr.eN, hAr.iN, hAr.num, hAr.tot,
     hAr.edges, hinc_heT, hAr.inc_old, hAr.vDeg,
     hAr.vG_len, hAr.gM_len, hAr.tc_len, hAr.vN_lo, hAr.vN_hi, hAr.tL_hi, hAr.vG_old,
     hAr.dst_p, hdst_d_img, hAr.gM_inv, hAr.gM_new, hAr.tc_b, hAr.tc_nz⟩
  rw [hbdLen]
  sep_apply (sbdSetupNodeAssn_unfold I0 U).symm
  sep_apply (sbdSetupEdgeAssn_unfold I0 U).symm
  sep_apply (sbdSetupBufAssn_unfold I0 cP vOutP bdOutP gBdOutP tcP ohP o2P U).symm
  clear_value U
  clear hVA hV hhgV hbd_nd hbd_fin hbd_bridge hbd_in_b hbd_lt_vGlob hgbd_pref
    haV_len haN_len hsl_sll hsl_len hsl_map ha_old hnEH'_o hnEH'1_o hhN'_eq hhN'1_eq hpx'_o hpx'1_o
    hAr hinc_heT hdst_d_img hC_in_hg hdll_t_a hdll_tC_b
  sep_step -- return bdLen

end MinorDecomp
