/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunPackSpec
public import MinorDecomp.Nest.BandAlgoPlanarRunPackSphPrep
public import MinorDecomp.Nest.BandAlgoPlanarRunPackBandPrep
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Plain-Variable Core Proof of Stage (f) (`lpRunPack_core_meets`)

Proves that `lpRunPack prepSP packSP prepBP packBP` meets the plain-variable core specification
`lpRunPackCoreSpec w` with cost `lpRunPackCoreCost`, given its four callees (`lpRunPackSphPrep`,
`lpPackSphereWords`, `lpRunPackBandPrep`, `lpPackBandWords`) by their specifications.

Keeping the table bundles (`lpPackSphAtoms`, `lpPackBandAtoms`, and the untouched rest `R`) opaque
except during the single call that reads them keeps the six-call symbolic execution proof fast.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The 18 table atoms read by `lpPackSphereWords` for one opening sphere. -/
def lpPackSphAtoms (x : PackSphereWordsInput) : Assn :=
  let sp := x.sp
  let pL := sp.cells.map Cell.ports
  let vL := sp.cells.map Cell.verts
  let eL := sp.cells.map Cell.edges
  let dvL := sp.D.map Cycle.verts
  let deL := sp.D.map Cycle.edges
  Assn.list x.pMEnc sp.M.encode * Assn.list x.pPorts sp.ports *
  Assn.list x.pFace (sp.cells.map Cell.face) *
  Assn.list x.pPF pL.flatten * Assn.list x.pPO (csrListOffs pL) *
  Assn.list x.pVF vL.flatten * Assn.list x.pVO (csrListOffs vL) *
  Assn.list x.pEF eL.flatten * Assn.list x.pEO (csrListOffs eL) *
  Assn.list x.pFA sp.faceAs * Assn.list x.pFB sp.faceBs * Assn.list x.pChTab x.chTab *
  Assn.list x.pDvF dvL.flatten * Assn.list x.pDvO (csrListOffs dvL) *
  Assn.list x.pDeF deL.flatten * Assn.list x.pDeO (csrListOffs deL) *
  Assn.list x.pGfF sp.Γ.flatten * Assn.list x.pGfO (csrListOffs sp.Γ)

/-- The 19 table atoms from stages (b) and (e) read by `lpPackBandWords`. -/
def lpPackBandAtoms (b : PlanarBandPackInput) : Assn :=
  Assn.list b.pZ b.zMask * Assn.list b.pVout b.voutMask * Assn.list b.pEout b.eoutMask *
  Assn.list b.pCut0 b.cut0 * Assn.list b.pCut1 b.cut1 *
  Assn.list b.pJoin0 b.join0 * Assn.list b.pJoin1 b.join1 *
  Assn.list b.pEnt0 b.enter0 * Assn.list b.pEnt1 b.enter1 *
  Assn.list b.pSel b.sel *
  Assn.list b.pInV0 b.inV0.flatten * Assn.list b.pInV1 b.inV1.flatten *
  Assn.list b.pInE0 b.inE0.flatten * Assn.list b.pInE1 b.inE1.flatten *
  Assn.list b.pCV0 b.coreV0 * Assn.list b.pCV1 b.coreV1 *
  Assn.list b.pCE0 b.coreE0 * Assn.list b.pCE1 b.coreE1 *
  Assn.list b.pHost b.hostEnc

/-- Pure preconditions of `lpPackSphereWordsSpec` for one sphere (independent of `pSPtrs`,
`pSMeta`, `pOut`). -/
def LpPackSphBounds (w : ℕ) (x : PackSphereWordsInput) : Prop :=
  let sp := x.sp
  let pL := sp.cells.map Cell.ports
  let vL := sp.cells.map Cell.verts
  let eL := sp.cells.map Cell.edges
  let dvL := sp.D.map Cycle.verts
  let deL := sp.D.map Cycle.edges
  sp.faceAs.length = sp.cells.length ∧
  sp.faceBs.length = sp.cells.length ∧
  10 * sp.cells.length ≤ x.chTab.length ∧
  (∀ k < sp.cells.length, ∀ a ∈ (sp.cells.getD k emptyCell).ports,
    ∀ b ∈ (sp.cells.getD k emptyCell).ports,
      lpChordLookup10 x.chTab k a b = sp.chord k a b) ∧
  x.pMEnc + sp.M.encode.length < 2 ^ w ∧ x.pPorts + sp.ports.length < 2 ^ w ∧
  x.pFace + sp.cells.length < 2 ^ w ∧
  x.pPF + pL.flatten.length < 2 ^ w ∧ x.pPO + sp.cells.length + 1 < 2 ^ w ∧
  x.pVF + vL.flatten.length < 2 ^ w ∧ x.pVO + sp.cells.length + 1 < 2 ^ w ∧
  x.pEF + eL.flatten.length < 2 ^ w ∧ x.pEO + sp.cells.length + 1 < 2 ^ w ∧
  x.pFA + sp.faceAs.length < 2 ^ w ∧ x.pFB + sp.faceBs.length < 2 ^ w ∧
  x.pChTab + x.chTab.length < 2 ^ w ∧
  x.pDvF + dvL.flatten.length < 2 ^ w ∧ x.pDvO + (csrListOffs dvL).length < 2 ^ w ∧
  x.pDeF + deL.flatten.length < 2 ^ w ∧ x.pDeO + (csrListOffs deL).length < 2 ^ w ∧
  x.pGfF + sp.Γ.flatten.length < 2 ^ w ∧ x.pGfO + (csrListOffs sp.Γ).length < 2 ^ w ∧
  sp.fOpen < 2 ^ w ∧ sp.fOut < 2 ^ w ∧ 18 < 2 ^ w

/-- Pure preconditions of `lpPackBandWordsSpec` (independent of `pPtrsA`, `pPtrsB`, `pLens`,
`pOut`, `hp`, `pSph0`, `pSph1`). -/
def LpPackBandBounds (w : ℕ) (b : PlanarBandPackInput) : Prop :=
  b.ValidLens ∧
  b.pZ + b.zMask.length < 2 ^ w ∧ b.pVout + b.voutMask.length < 2 ^ w ∧
  b.pEout + b.eoutMask.length < 2 ^ w ∧ b.pCut0 + b.cut0.length < 2 ^ w ∧
  b.pCut1 + b.cut1.length < 2 ^ w ∧ b.pJoin0 + b.join0.length < 2 ^ w ∧
  b.pJoin1 + b.join1.length < 2 ^ w ∧ b.pEnt0 + b.enter0.length < 2 ^ w ∧
  b.pEnt1 + b.enter1.length < 2 ^ w ∧ b.pSel + b.sel.length < 2 ^ w ∧
  b.pInV0 + b.inV0.flatten.length < 2 ^ w ∧ b.pInV1 + b.inV1.flatten.length < 2 ^ w ∧
  b.pInE0 + b.inE0.flatten.length < 2 ^ w ∧ b.pInE1 + b.inE1.flatten.length < 2 ^ w ∧
  b.pCV0 + b.coreV0.length < 2 ^ w ∧ b.pCV1 + b.coreV1.length < 2 ^ w ∧
  b.pCE0 + b.coreE0.length < 2 ^ w ∧ b.pCE1 + b.coreE1.length < 2 ^ w ∧
  b.pHost + b.hostEnc.length < 2 ^ w ∧
  b.g < 2 ^ w ∧ b.hole0 < 2 ^ w ∧ b.hole1 < 2 ^ w ∧ b.rev0 < 2 ^ w ∧ b.rev1 < 2 ^ w ∧
  20 < 2 ^ w

/-- Plain-variable input bundle for `lpRunPackCoreSpec`. -/
structure LpRunPackCoreIn where
  nI : ℕ
  gn : ℕ
  gm : ℕ
  cd : List ℕ
  rd : List ℕ
  yd : List ℕ
  sd : List ℕ
  s0 : PackSphereWordsInput
  s1 : PackSphereWordsInput
  b : PlanarBandPackInput
  R : Assn

/-- Pure precondition of `lpRunPackCoreSpec`. -/
def LpRunPackCorePre (w : ℕ) (x : LpRunPackCoreIn) (pCD pRD pYD pSD hp q : ℕ) : Prop :=
  29 ≤ x.cd.length ∧ 2 ≤ x.rd.length ∧ 8 ≤ x.yd.length ∧ 67 ≤ x.sd.length ∧
  pCD + x.cd.length < 2 ^ w ∧ pRD + x.rd.length < 2 ^ w ∧
  pYD + x.yd.length < 2 ^ w ∧ pSD + x.sd.length < 2 ^ w ∧
  hp + 2 < 2 ^ w ∧
  q + (86 + (lpSphereWords x.s0.sp).length + (lpSphereWords x.s1.sp).length +
    (encParts (lpBandParts x.b)).length) < 2 ^ w ∧
  x.gn < 2 ^ w ∧ x.gm < 2 ^ w ∧ 3 * x.nI + 2 < 2 ^ w ∧
  x.b.pSph0 = q + 86 ∧
  x.b.pSph1 = q + 86 + (lpSphereWords x.s0.sp).length ∧
  x.b.sph0Words = lpSphereWords x.s0.sp ∧
  x.b.sph1Words = lpSphereWords x.s1.sp ∧
  lpRunPackSphPtrsList x.yd x.sd 0 =
    [x.s0.pMEnc, x.s0.pPorts, x.s0.pFace, x.s0.pPF, x.s0.pPO, x.s0.pVF, x.s0.pVO,
     x.s0.pEF, x.s0.pEO, x.s0.pFA, x.s0.pFB, x.s0.pChTab, x.s0.pDvF, x.s0.pDvO,
     x.s0.pDeF, x.s0.pDeO, x.s0.pGfF, x.s0.pGfO] ∧
  lpRunPackSphMetaList x.sd 0 x.nI =
    [x.s0.sp.M.encode.length, x.s0.sp.fOpen, x.s0.sp.fOut, x.s0.sp.ports.length,
     x.s0.sp.cells.length, x.s0.sp.D.length, x.s0.sp.Γ.length] ∧
  lpRunPackSphPtrsList x.yd x.sd 1 =
    [x.s1.pMEnc, x.s1.pPorts, x.s1.pFace, x.s1.pPF, x.s1.pPO, x.s1.pVF, x.s1.pVO,
     x.s1.pEF, x.s1.pEO, x.s1.pFA, x.s1.pFB, x.s1.pChTab, x.s1.pDvF, x.s1.pDvO,
     x.s1.pDeF, x.s1.pDeO, x.s1.pGfF, x.s1.pGfO] ∧
  lpRunPackSphMetaList x.sd 1 x.nI =
    [x.s1.sp.M.encode.length, x.s1.sp.fOpen, x.s1.sp.fOut, x.s1.sp.ports.length,
     x.s1.sp.cells.length, x.s1.sp.D.length, x.s1.sp.Γ.length] ∧
  lpRunPackBandPtrsAList x.rd x.sd (q + 86) (lpSphereWords x.s0.sp).length =
    [x.b.pZ, x.b.pVout, x.b.pEout, x.b.pCut0, x.b.pCut1, x.b.pJoin0, x.b.pJoin1,
     x.b.pEnt0, x.b.pEnt1, x.b.pSel, x.b.pSph0, x.b.pSph1] ∧
  lpRunPackBandPtrsBList x.sd =
    [x.b.pInV0, x.b.pInV1, x.b.pInE0, x.b.pInE1, x.b.pCV0, x.b.pCV1, x.b.pCE0, x.b.pCE1,
     x.b.pHost] ∧
  lpRunPackBandLensList x.cd x.sd x.nI x.gn x.gm (lpSphereWords x.s0.sp).length
      (lpSphereWords x.s1.sp).length = lpBandLens x.b ∧
  LpPackSphBounds w x.s0 ∧ LpPackSphBounds w x.s1 ∧ LpPackBandBounds w x.b

/-- Plain-variable core specification of `lpRunPack`. -/
def lpRunPackCoreSpec (w : ℕ) : Spec LpRunPackCoreIn where
  pre := fun x args =>
    ⨆ (pCD : ℕ) (pRD : ℕ) (pYD : ℕ) (pSD : ℕ) (hp : ℕ) (q : ℕ),
      ⌜args = [x.nI, x.gn, x.gm, pCD, pRD, pYD, pSD, hp, q] ∧
        LpRunPackCorePre w x pCD pRD pYD pSD hp q⌝ *
      Assn.list pCD x.cd * Assn.list pRD x.rd * Assn.list pYD x.yd * Assn.list pSD x.sd *
      lpPackSphAtoms x.s0 * lpPackSphAtoms x.s1 * lpPackBandAtoms x.b * x.R *
      Assn.free hp 2 *
      Assn.free q (86 + (lpSphereWords x.s0.sp).length + (lpSphereWords x.s1.sp).length +
        (encParts (lpBandParts x.b)).length)
  post := fun x args ret =>
    ⨆ (pCD : ℕ) (pRD : ℕ) (pYD : ℕ) (pSD : ℕ) (hp : ℕ) (q : ℕ),
      let outPtr := q + 86 + (lpSphereWords x.s0.sp).length + (lpSphereWords x.s1.sp).length
      ⌜args = [x.nI, x.gn, x.gm, pCD, pRD, pYD, pSD, hp, q] ∧
        ret = (encParts (lpBandParts x.b)).length⌝ *
      Assn.list pCD x.cd * Assn.list pRD x.rd * Assn.list pYD x.yd * Assn.list pSD x.sd *
      lpPackSphAtoms x.s0 * lpPackSphAtoms x.s1 * lpPackBandAtoms x.b * x.R *
      Assn.block q (86 + (lpSphereWords x.s0.sp).length + (lpSphereWords x.s1.sp).length) *
      Assn.list hp [outPtr, (encParts (lpBandParts x.b)).length] *
      Assn.list outPtr (encParts (lpBandParts x.b))

/-- Time bound of `lpRunPackCoreSpec`. -/
def lpRunPackCoreCost (x : LpRunPackCoreIn) : ℕ :=
  lpPackSphereWordsCost x.s0.sp + lpPackSphereWordsCost x.s1.sp +
    lpPackBandWordsCost x.b + 1000

end

private theorem pack_free_split (q l0 l1 l2 : ℕ) :
    Assn.free q (86 + l0 + l1 + l2) =
      Assn.free q 25 * Assn.free (q + 25) 25 * Assn.free (q + 50) 36 *
      Assn.free (q + 86) l0 * Assn.free (q + 86 + l0) l1 * Assn.free (q + 86 + l0 + l1) l2 := by
  rw [show 86 + l0 + l1 + l2 = 25 + (25 + (36 + (l0 + (l1 + l2)))) by wr_omega]
  repeat rw [Assn.free_add']
  simp only [show q + 25 + 25 = q + 50 by wr_omega, show q + 50 + 36 = q + 86 by wr_omega, mul_assoc]

private theorem pack_scratch_le_block (q : ℕ)
    (l1 l2 l3 l4 l5 l6 l7 l8 l9 : List ℕ)
    (h1 : l1.length = 18) (h2 : l2.length = 7)
    (h3 : l3.length = 18) (h4 : l4.length = 7)
    (h5 : l5.length = 12) (h6 : l6.length = 9) (h7 : l7.length = 15) :
    Assn.list q l1 * Assn.list (q + 18) l2 *
      Assn.list (q + 25) l3 * Assn.list (q + 43) l4 *
      Assn.list (q + 50) l5 * Assn.list (q + 62) l6 * Assn.list (q + 71) l7 *
      Assn.list (q + 86) l8 * Assn.list (q + 86 + l8.length) l9 ≤
      Assn.block q (86 + l8.length + l9.length) := by
  have h1' : Assn.list q l1 ≤ Assn.block q 18 := Assn.list_le_block h1
  have h2' : Assn.list (q + 18) l2 ≤ Assn.block (q + 18) 7 := Assn.list_le_block h2
  have h3' : Assn.list (q + 25) l3 ≤ Assn.block (q + 25) 18 := Assn.list_le_block h3
  have h4' : Assn.list (q + 43) l4 ≤ Assn.block (q + 43) 7 := Assn.list_le_block h4
  have h5' : Assn.list (q + 50) l5 ≤ Assn.block (q + 50) 12 := Assn.list_le_block h5
  have h6' : Assn.list (q + 62) l6 ≤ Assn.block (q + 62) 9 := Assn.list_le_block h6
  have h7' : Assn.list (q + 71) l7 ≤ Assn.block (q + 71) 15 := Assn.list_le_block h7
  have h8' : Assn.list (q + 86) l8 ≤ Assn.block (q + 86) l8.length := Assn.list_le_block rfl
  have h9' : Assn.list (q + 86 + l8.length) l9 ≤ Assn.block (q + 86 + l8.length) l9.length :=
    Assn.list_le_block rfl
  have hblk : Assn.block q (86 + l8.length + l9.length) =
      Assn.block q 18 * Assn.block (q + 18) 7 *
      Assn.block (q + 25) 18 * Assn.block (q + 43) 7 *
      Assn.block (q + 50) 12 * Assn.block (q + 62) 9 * Assn.block (q + 71) 15 *
      Assn.block (q + 86) l8.length * Assn.block (q + 86 + l8.length) l9.length := by
    rw [Assn.block_add q (86 + l8.length) l9.length,
      show q + (86 + l8.length) = q + 86 + l8.length by wr_omega,
      Assn.block_add q 86 l8.length,
      show (86 : ℕ) = 71 + 15 by wr_omega, Assn.block_add q 71 15,
      show (71 : ℕ) = 62 + 9 by wr_omega, Assn.block_add q 62 9,
      show (62 : ℕ) = 50 + 12 by wr_omega, Assn.block_add q 50 12,
      show (50 : ℕ) = 43 + 7 by wr_omega, Assn.block_add q 43 7,
      show (43 : ℕ) = 25 + 18 by wr_omega, Assn.block_add q 25 18,
      show (25 : ℕ) = 18 + 7 by wr_omega, Assn.block_add q 18 7]
  rw [hblk]
  gcongr

set_option maxHeartbeats 4000000 in
/-- `lpRunPack` meets `lpRunPackCoreSpec w` with cost `lpRunPackCoreCost`. -/
public theorem lpRunPack_core_meets {w : ℕ} {p : Program} {fn prepSP packSP prepBP packBP : ℕ}
    (hp : p.procs[fn]? = some (lpRunPack prepSP packSP prepBP packBP))
    (hprepS : Meets w p prepSP ((lpRunPackSphPrepSpec w).withCost fun _ _ => lpRunPackSphPrepCost))
    (hpackS : Meets w p packSP ((lpPackSphereWordsSpec w).withCost fun x _ =>
      lpPackSphereWordsCost x.sp))
    (hprepB : Meets w p prepBP ((lpRunPackBandPrepSpec w).withCost fun _ _ => lpRunPackBandPrepCost))
    (hpackB : Meets w p packBP ((lpPackBandWordsSpec w).withCost fun b _ =>
      lpPackBandWordsCost b)) :
    Meets w p fn ((lpRunPackCoreSpec w).withCost fun x _ => lpRunPackCoreCost x) := by
  sep_enter x with hpre
  rcases x with ⟨nI, gn, gm, cd, rd, yd, sd, s0, s1, b, R⟩
  dsimp only [LpRunPackCorePre, lpRunPackCoreCost] at hpre ⊢
  obtain ⟨hcd, hrd, hyd, hsd, hpCD, hpRD, hpYD, hpSD, hhp, hq, hgn, hgm, hnLev,
    hpS0, hpS1, hs0W, hs1W, hspP0, hspM0, hspP1, hspM1, hbPA, hbPB, hbL,
    hS0, hS1, hB⟩ := hpre
  sep_apply (pack_free_split q (lpSphereWords s0.sp).length (lpSphereWords s1.sp).length
    (encParts (lpBandParts b)).length)
  -- Call 1: prepSP for sphere 0
  have h0_yd : 4 * 0 + 4 ≤ yd.length := by wr_omega
  have h0_sd : 25 * 0 + 25 ≤ sd.length := by wr_omega
  have h0_q : q + 25 < 2 ^ w := by wr_omega
  have h25w : 25 < 2 ^ w := by wr_omega
  sep_step from (nI, 0, yd, sd)
  -- Call 2: packSP for sphere 0
  rw [hspP0, hspM0]
  have hq18 : q + 18 < 2 ^ w := by wr_omega
  have hq86 : q + 86 < 2 ^ w := by wr_omega
  have hq18_7 : q + 18 + 7 < 2 ^ w := by wr_omega
  have hq86_0 : q + 86 + (lpSphereWords s0.sp).length < 2 ^ w := by wr_omega
  obtain ⟨h0_fa, h0_fb, h0_chL, h0_ch, h0_me, h0_po, h0_fc, h0_pf, h0_pO, h0_vf, h0_vO,
    h0_ef, h0_eO, h0_fA, h0_fB, h0_cT, h0_dvf, h0_dvo, h0_def, h0_deo, h0_gff, h0_gfo,
    h0_fo, h0_fu, h0_18⟩ := hS0
  sep_apply (show lpPackSphAtoms s0 =
    Assn.list s0.pMEnc s0.sp.M.encode * Assn.list s0.pPorts s0.sp.ports *
    Assn.list s0.pFace (s0.sp.cells.map Cell.face) *
    Assn.list s0.pPF (s0.sp.cells.map Cell.ports).flatten *
    Assn.list s0.pPO (csrListOffs (s0.sp.cells.map Cell.ports)) *
    Assn.list s0.pVF (s0.sp.cells.map Cell.verts).flatten *
    Assn.list s0.pVO (csrListOffs (s0.sp.cells.map Cell.verts)) *
    Assn.list s0.pEF (s0.sp.cells.map Cell.edges).flatten *
    Assn.list s0.pEO (csrListOffs (s0.sp.cells.map Cell.edges)) *
    Assn.list s0.pFA s0.sp.faceAs * Assn.list s0.pFB s0.sp.faceBs * Assn.list s0.pChTab s0.chTab *
    Assn.list s0.pDvF (s0.sp.D.map Cycle.verts).flatten *
    Assn.list s0.pDvO (csrListOffs (s0.sp.D.map Cycle.verts)) *
    Assn.list s0.pDeF (s0.sp.D.map Cycle.edges).flatten *
    Assn.list s0.pDeO (csrListOffs (s0.sp.D.map Cycle.edges)) *
    Assn.list s0.pGfF s0.sp.Γ.flatten * Assn.list s0.pGfO (csrListOffs s0.sp.Γ) from rfl)
  sep_step from s0
  subst len0
  sep_apply (show
    Assn.list s0.pMEnc s0.sp.M.encode * Assn.list s0.pPorts s0.sp.ports *
    Assn.list s0.pFace (s0.sp.cells.map Cell.face) *
    Assn.list s0.pPF (s0.sp.cells.map Cell.ports).flatten *
    Assn.list s0.pPO (csrListOffs (s0.sp.cells.map Cell.ports)) *
    Assn.list s0.pVF (s0.sp.cells.map Cell.verts).flatten *
    Assn.list s0.pVO (csrListOffs (s0.sp.cells.map Cell.verts)) *
    Assn.list s0.pEF (s0.sp.cells.map Cell.edges).flatten *
    Assn.list s0.pEO (csrListOffs (s0.sp.cells.map Cell.edges)) *
    Assn.list s0.pFA s0.sp.faceAs * Assn.list s0.pFB s0.sp.faceBs * Assn.list s0.pChTab s0.chTab *
    Assn.list s0.pDvF (s0.sp.D.map Cycle.verts).flatten *
    Assn.list s0.pDvO (csrListOffs (s0.sp.D.map Cycle.verts)) *
    Assn.list s0.pDeF (s0.sp.D.map Cycle.edges).flatten *
    Assn.list s0.pDeO (csrListOffs (s0.sp.D.map Cycle.edges)) *
    Assn.list s0.pGfF s0.sp.Γ.flatten * Assn.list s0.pGfO (csrListOffs s0.sp.Γ) =
    lpPackSphAtoms s0 from rfl)
  clear h0_fa h0_fb h0_chL h0_ch h0_me h0_po h0_fc h0_pf h0_pO h0_vf h0_vO
    h0_ef h0_eO h0_fA h0_fB h0_cT h0_dvf h0_dvo h0_def h0_deo h0_gff h0_gfo h0_fo h0_fu h0_18
  -- Call 3: prepSP for sphere 1
  have h1_yd : 4 * 1 + 4 ≤ yd.length := by wr_omega
  have h1_sd : 25 * 1 + 25 ≤ sd.length := by wr_omega
  have h1_q : q + 25 + 25 < 2 ^ w := by wr_omega
  sep_step from (nI, 1, yd, sd)
  -- Call 4: packSP for sphere 1
  rw [hspP1, hspM1]
  have hq43 : q + 43 < 2 ^ w := by wr_omega
  have hq43_eq : q + 25 + 18 = q + 43 := by wr_omega
  rw [hq43_eq]
  have hq43_7 : q + 43 + 7 < 2 ^ w := by wr_omega
  have hq86_01 : q + 86 + (lpSphereWords s0.sp).length + (lpSphereWords s1.sp).length < 2 ^ w := by
    wr_omega
  obtain ⟨h1_fa, h1_fb, h1_chL, h1_ch, h1_me, h1_po, h1_fc, h1_pf, h1_pO, h1_vf, h1_vO,
    h1_ef, h1_eO, h1_fA, h1_fB, h1_cT, h1_dvf, h1_dvo, h1_def, h1_deo, h1_gff, h1_gfo,
    h1_fo, h1_fu, h1_18⟩ := hS1
  sep_apply (show lpPackSphAtoms s1 =
    Assn.list s1.pMEnc s1.sp.M.encode * Assn.list s1.pPorts s1.sp.ports *
    Assn.list s1.pFace (s1.sp.cells.map Cell.face) *
    Assn.list s1.pPF (s1.sp.cells.map Cell.ports).flatten *
    Assn.list s1.pPO (csrListOffs (s1.sp.cells.map Cell.ports)) *
    Assn.list s1.pVF (s1.sp.cells.map Cell.verts).flatten *
    Assn.list s1.pVO (csrListOffs (s1.sp.cells.map Cell.verts)) *
    Assn.list s1.pEF (s1.sp.cells.map Cell.edges).flatten *
    Assn.list s1.pEO (csrListOffs (s1.sp.cells.map Cell.edges)) *
    Assn.list s1.pFA s1.sp.faceAs * Assn.list s1.pFB s1.sp.faceBs * Assn.list s1.pChTab s1.chTab *
    Assn.list s1.pDvF (s1.sp.D.map Cycle.verts).flatten *
    Assn.list s1.pDvO (csrListOffs (s1.sp.D.map Cycle.verts)) *
    Assn.list s1.pDeF (s1.sp.D.map Cycle.edges).flatten *
    Assn.list s1.pDeO (csrListOffs (s1.sp.D.map Cycle.edges)) *
    Assn.list s1.pGfF s1.sp.Γ.flatten * Assn.list s1.pGfO (csrListOffs s1.sp.Γ) from rfl)
  sep_step from s1
  subst len1
  sep_apply (show
    Assn.list s1.pMEnc s1.sp.M.encode * Assn.list s1.pPorts s1.sp.ports *
    Assn.list s1.pFace (s1.sp.cells.map Cell.face) *
    Assn.list s1.pPF (s1.sp.cells.map Cell.ports).flatten *
    Assn.list s1.pPO (csrListOffs (s1.sp.cells.map Cell.ports)) *
    Assn.list s1.pVF (s1.sp.cells.map Cell.verts).flatten *
    Assn.list s1.pVO (csrListOffs (s1.sp.cells.map Cell.verts)) *
    Assn.list s1.pEF (s1.sp.cells.map Cell.edges).flatten *
    Assn.list s1.pEO (csrListOffs (s1.sp.cells.map Cell.edges)) *
    Assn.list s1.pFA s1.sp.faceAs * Assn.list s1.pFB s1.sp.faceBs * Assn.list s1.pChTab s1.chTab *
    Assn.list s1.pDvF (s1.sp.D.map Cycle.verts).flatten *
    Assn.list s1.pDvO (csrListOffs (s1.sp.D.map Cycle.verts)) *
    Assn.list s1.pDeF (s1.sp.D.map Cycle.edges).flatten *
    Assn.list s1.pDeO (csrListOffs (s1.sp.D.map Cycle.edges)) *
    Assn.list s1.pGfF s1.sp.Γ.flatten * Assn.list s1.pGfO (csrListOffs s1.sp.Γ) =
    lpPackSphAtoms s1 from rfl)
  clear h1_fa h1_fb h1_chL h1_ch h1_me h1_po h1_fc h1_pf h1_pO h1_vf h1_vO
    h1_ef h1_eO h1_fA h1_fB h1_cT h1_dvf h1_dvo h1_def h1_deo h1_gff h1_gfo h1_fo h1_fu h1_18
  -- Call 5: prepBP for band
  have hq50_36 : q + 50 + 36 < 2 ^ w := by wr_omega
  have hlen1_lt : (lpSphereWords s1.sp).length < 2 ^ w := by wr_omega
  sep_step from (nI, gn, gm, q + 86, (lpSphereWords s0.sp).length, (lpSphereWords s1.sp).length,
    cd, rd, sd)
  -- Call 6: packBP for band
  rw [hbPA, hbPB, hbL, show q + 50 + 12 = q + 62 by wr_omega, show q + 50 + 21 = q + 71 by wr_omega]
  have hq62 : q + 62 < 2 ^ w := by wr_omega
  have hq71 : q + 71 < 2 ^ w := by wr_omega
  have hq62_9 : q + 62 + 9 < 2 ^ w := by wr_omega
  have hq71_15 : q + 71 + 15 < 2 ^ w := by wr_omega
  have hqOut : q + 86 + (lpSphereWords s0.sp).length + (lpSphereWords s1.sp).length +
      (encParts (lpBandParts b)).length < 2 ^ w := by wr_omega
  have hpS0_lt : b.pSph0 + b.sph0Words.length < 2 ^ w := by rw [hpS0, hs0W]; wr_omega
  have hpS1_lt : b.pSph1 + b.sph1Words.length < 2 ^ w := by rw [hpS1, hs1W]; wr_omega
  obtain ⟨hb_vl, hb_z, hb_vo, hb_eo, hb_c0, hb_c1, hb_j0, hb_j1, hb_e0, hb_e1, hb_sel,
    hb_iv0, hb_iv1, hb_ie0, hb_ie1, hb_cv0, hb_cv1, hb_ce0, hb_ce1, hb_h,
    hb_g, hb_h0, hb_h1, hb_r0, hb_r1, hb_20⟩ := hB
  sep_apply (show Assn.list (q + 86) (lpSphereWords s0.sp) = Assn.list b.pSph0 b.sph0Words by
    rw [hpS0, hs0W])
  sep_apply (show Assn.list (q + 86 + (lpSphereWords s0.sp).length) (lpSphereWords s1.sp) =
    Assn.list b.pSph1 b.sph1Words by rw [hpS1, hs1W])
  sep_apply (show lpPackBandAtoms b =
    Assn.list b.pZ b.zMask * Assn.list b.pVout b.voutMask * Assn.list b.pEout b.eoutMask *
    Assn.list b.pCut0 b.cut0 * Assn.list b.pCut1 b.cut1 *
    Assn.list b.pJoin0 b.join0 * Assn.list b.pJoin1 b.join1 *
    Assn.list b.pEnt0 b.enter0 * Assn.list b.pEnt1 b.enter1 *
    Assn.list b.pSel b.sel *
    Assn.list b.pInV0 b.inV0.flatten * Assn.list b.pInV1 b.inV1.flatten *
    Assn.list b.pInE0 b.inE0.flatten * Assn.list b.pInE1 b.inE1.flatten *
    Assn.list b.pCV0 b.coreV0 * Assn.list b.pCV1 b.coreV1 *
    Assn.list b.pCE0 b.coreE0 * Assn.list b.pCE1 b.coreE1 *
    Assn.list b.pHost b.hostEnc from rfl)
  sep_step from b
  sep_apply (show
    Assn.list b.pZ b.zMask * Assn.list b.pVout b.voutMask * Assn.list b.pEout b.eoutMask *
    Assn.list b.pCut0 b.cut0 * Assn.list b.pCut1 b.cut1 *
    Assn.list b.pJoin0 b.join0 * Assn.list b.pJoin1 b.join1 *
    Assn.list b.pEnt0 b.enter0 * Assn.list b.pEnt1 b.enter1 *
    Assn.list b.pSel b.sel *
    Assn.list b.pInV0 b.inV0.flatten * Assn.list b.pInV1 b.inV1.flatten *
    Assn.list b.pInE0 b.inE0.flatten * Assn.list b.pInE1 b.inE1.flatten *
    Assn.list b.pCV0 b.coreV0 * Assn.list b.pCV1 b.coreV1 *
    Assn.list b.pCE0 b.coreE0 * Assn.list b.pCE1 b.coreE1 *
    Assn.list b.pHost b.hostEnc = lpPackBandAtoms b from rfl)
  sep_apply (show Assn.list b.pSph0 b.sph0Words = Assn.list (q + 86) (lpSphereWords s0.sp) by
    rw [hpS0, hs0W])
  sep_apply (show Assn.list b.pSph1 b.sph1Words =
    Assn.list (q + 86 + (lpSphereWords s0.sp).length) (lpSphereWords s1.sp) by rw [hpS1, hs1W])
  sep_apply (pack_scratch_le_block q
    [s0.pMEnc, s0.pPorts, s0.pFace, s0.pPF, s0.pPO, s0.pVF, s0.pVO, s0.pEF, s0.pEO,
     s0.pFA, s0.pFB, s0.pChTab, s0.pDvF, s0.pDvO, s0.pDeF, s0.pDeO, s0.pGfF, s0.pGfO]
    [s0.sp.M.encode.length, s0.sp.fOpen, s0.sp.fOut, s0.sp.ports.length,
     s0.sp.cells.length, s0.sp.D.length, s0.sp.Γ.length]
    [s1.pMEnc, s1.pPorts, s1.pFace, s1.pPF, s1.pPO, s1.pVF, s1.pVO, s1.pEF, s1.pEO,
     s1.pFA, s1.pFB, s1.pChTab, s1.pDvF, s1.pDvO, s1.pDeF, s1.pDeO, s1.pGfF, s1.pGfO]
    [s1.sp.M.encode.length, s1.sp.fOpen, s1.sp.fOut, s1.sp.ports.length,
     s1.sp.cells.length, s1.sp.D.length, s1.sp.Γ.length]
    [b.pZ, b.pVout, b.pEout, b.pCut0, b.pCut1, b.pJoin0, b.pJoin1, b.pEnt0, b.pEnt1,
     b.pSel, b.pSph0, b.pSph1]
    [b.pInV0, b.pInV1, b.pInE0, b.pInE1, b.pCV0, b.pCV1, b.pCE0, b.pCE1, b.pHost]
    (lpBandLens b)
    (lpSphereWords s0.sp) (lpSphereWords s1.sp)
    rfl rfl rfl rfl rfl rfl rfl)
  dsimp only [lpRunPackSphPrepCost, lpRunPackBandPrepCost]
  sep_run

end MinorDecomp
