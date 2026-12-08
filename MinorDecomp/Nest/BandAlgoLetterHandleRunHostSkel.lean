/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSkelLists
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSkelEdges
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Handle Host Skeleton Driver (`BandAlgoLetterHandleRunHostSkel`)

Three-call procedure `lhRunHostSkel` composing `lhRunHostSkelLists`, `lhRunHostSkelEdges`, and
`lhRunHostSkelMap` to build the encoded handle host skeleton `B_host.encode` at `pBOut` using
scratch memory `pScr`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-- Input record for `lhRunHostSkel`. -/
structure LhRunHostSkelIn where
  rcAD : List ℕ
  rcBD : List ℕ
  spD : List ℕ
  chD : List ℕ
  inXA : List ℕ
  inXB : List ℕ
  inYA : List ℕ
  inYB : List ℕ
  XbA : List ℕ
  XbB : List ℕ
  YbA : List ℕ
  YbB : List ℕ
  w1Nds : List ℕ
  w2Nds : List ℕ
  w3Nds : List ℕ
  w4Nds : List ℕ
  sa1Nds : List ℕ
  sa2Nds : List ℕ
  sb1Nds : List ℕ
  sb2Nds : List ℕ
  capFlat : ℕ
  capF : ℕ
  pRcAD : ℕ
  pRcBD : ℕ
  pSpD : ℕ
  pChD : ℕ
  pInXA : ℕ
  pInXB : ℕ
  pInYA : ℕ
  pInYB : ℕ
  pXbA : ℕ
  pXbB : ℕ
  pYbA : ℕ
  pYbB : ℕ
  pW1N : ℕ
  pW2N : ℕ
  pW3N : ℕ
  pW4N : ℕ
  pSA1N : ℕ
  pSA2N : ℕ
  pSB1N : ℕ
  pSB2N : ℕ
  pBOut : ℕ
  pScr : ℕ

/-- Associated `LhRunHostSkelListsIn` using scratch offsets inside `x.pScr`. -/
def LhRunHostSkelIn.toSkelListsIn (x : LhRunHostSkelIn) : LhRunHostSkelListsIn where
  rcAD := x.rcAD; rcBD := x.rcBD; spD := x.spD; chD := x.chD
  inXA := x.inXA; inXB := x.inXB; inYA := x.inYA; inYB := x.inYB
  w1Nds := x.w1Nds; w2Nds := x.w2Nds; w3Nds := x.w3Nds; w4Nds := x.w4Nds
  sa1Nds := x.sa1Nds; sa2Nds := x.sa2Nds; sb1Nds := x.sb1Nds; sb2Nds := x.sb2Nds
  pRcAD := x.pRcAD; pRcBD := x.pRcBD; pSpD := x.pSpD; pChD := x.pChD
  pInXA := x.pInXA; pInXB := x.pInXB; pInYA := x.pInYA; pInYB := x.pInYB
  pW1N := x.pW1N; pW2N := x.pW2N; pW3N := x.pW3N; pW4N := x.pW4N
  pSA1N := x.pSA1N; pSA2N := x.pSA2N; pSB1N := x.pSB1N; pSB2N := x.pSB2N
  pScr := x.pScr; pIdxs := x.pScr + 18; pCorners := x.pScr + 26

/-- Associated `LhRunHostSkelEdgesIn` using scratch offsets inside `x.pScr`. -/
def LhRunHostSkelIn.toEdgesIn (x : LhRunHostSkelIn) : LhRunHostSkelEdgesIn where
  rcAD := x.rcAD; rcBD := x.rcBD; spD := x.spD; chD := x.chD
  inXA := x.inXA; inXB := x.inXB; inYA := x.inYA; inYB := x.inYB
  XbA := x.XbA; XbB := x.XbB; YbA := x.YbA; YbB := x.YbB
  w1Nds := x.w1Nds; w2Nds := x.w2Nds; w3Nds := x.w3Nds; w4Nds := x.w4Nds
  sa1Nds := x.sa1Nds; sa2Nds := x.sa2Nds; sb1Nds := x.sb1Nds; sb2Nds := x.sb2Nds
  idxs := lhHostIdxs x.toSkelListsIn.toListsIn
  corners := lhHostCorners x.toSkelListsIn.toListsIn
  capFlat := x.capFlat
  pRcAD := x.pRcAD; pRcBD := x.pRcBD; pSpD := x.pSpD; pChD := x.pChD
  pInXA := x.pInXA; pInXB := x.pInXB; pInYA := x.pInYA; pInYB := x.pInYB
  pXbA := x.pXbA; pXbB := x.pXbB; pYbA := x.pYbA; pYbB := x.pYbB
  pW1N := x.pW1N; pW2N := x.pW2N; pW3N := x.pW3N; pW4N := x.pW4N
  pSA1N := x.pSA1N; pSA2N := x.pSA2N; pSB1N := x.pSB1N; pSB2N := x.pSB2N
  pIdxs := x.pScr + 18; pCorners := x.pScr + 26
  pFlat := x.pScr + 47; pOffs := x.pScr + 34

/-- The handle host skeleton `NodeMap` built by `lhRunHostSkel`. -/
def LhRunHostSkelIn.B (x : LhRunHostSkelIn) : NodeMap :=
  mkBandSkelDet handleBaseMap handleBaseVCls (lhHostCorners x.toSkelListsIn.toListsIn)
    x.toEdgesIn.edges (by simp [lhRunHostSkelEdges_length])

/-- Scratch size required by `lhRunHostSkel`. -/
def lhRunHostSkelScrSize (capFlat capF : ℕ) : ℕ :=
  143 + capFlat + 4 * capF

/-- Build the encoded handle host skeleton `B_host.encode` at `pBOut` (3 calls). Returns
`B_host.encode.length`. -/
wram_def lhRunHostSkel (skelLists skelEdges skelMap : ℕ)
    (pRcAD, pRcBD, pSpD, pBOut, pScr, capFlat, capF) {
  pIdxs := pScr + 18
  pCorners := pScr + 26
  pOffs := pScr + 34
  pFlat := pScr + 47
  pMapScr := pFlat + capFlat
  d := skelLists(pRcAD, pRcBD, pSpD, pScr, pIdxs, pCorners)
  flatLen := skelEdges(pRcAD, pRcBD, pSpD, pIdxs, pCorners, pFlat, pOffs)
  bLen := skelMap(pCorners, pOffs, pFlat, pBOut, pMapScr, capF)
  return bLen
}

/-- Linear cost of `lhRunHostSkel`. -/
def lhRunHostSkelCost (x : LhRunHostSkelIn) : ℕ :=
  lhRunHostSkelListsCost x.toSkelListsIn + lhRunHostSkelEdgesCost x.toEdgesIn +
  lhRunHostSkelMapCost x.toEdgesIn.edges.flatten.length + 200

/-- Preconditions for `lhRunHostSkel`. -/
def LhRunHostSkelIn.Ok (x : LhRunHostSkelIn) (w : ℕ) : Prop :=
  x.toSkelListsIn.Ok w ∧
  x.toEdgesIn.DescOk ∧
  x.toEdgesIn.Ok ∧
  x.toEdgesIn.Fits w ∧
  48 + 4 * x.toEdgesIn.edges.flatten.length ≤ x.capF ∧
  x.capF + 4 < 2 ^ w ∧
  (∀ c ∈ lhHostCorners x.toSkelListsIn.toListsIn, c + 1 < 2 ^ w) ∧
  (∀ u ∈ x.toEdgesIn.edges.flatten, u + 1 < 2 ^ w) ∧
  x.pBOut + (1 + 4 * x.capF) < 2 ^ w ∧
  x.pScr + lhRunHostSkelScrSize x.capFlat x.capF < 2 ^ w ∧
  66 < 2 ^ w

/-- Specification of `lhRunHostSkel`: writes `B_host.encode` at `pBOut` and keeps `corners` at
`pScr + 26`, `csrListOffs edges` at `pScr + 34`, and `edges.flatten` at `pScr + 47` for
`lhHostFlags`. -/
def lhRunHostSkelSpec (w : ℕ) : Spec LhRunHostSkelIn where
  pre := fun x args =>
    ⌜args = [x.pRcAD, x.pRcBD, x.pSpD, x.pBOut, x.pScr, x.capFlat, x.capF] ∧ x.Ok w⌝ *
    x.toEdgesIn.roTabs *
    Assn.free x.pBOut (1 + 4 * x.capF) *
    Assn.free x.pScr (lhRunHostSkelScrSize x.capFlat x.capF)
  post := fun x args ret =>
    let fl := x.toEdgesIn.edges.flatten
    ⌜args = [x.pRcAD, x.pRcBD, x.pSpD, x.pBOut, x.pScr, x.capFlat, x.capF] ∧
      ret = x.B.encode.length ∧ fl.length ≤ x.capFlat⌝ *
    x.toEdgesIn.roTabs *
    Assn.list x.pBOut x.B.encode *
    Assn.free (x.pBOut + x.B.encode.length) (1 + 4 * x.capF - x.B.encode.length) *
    Assn.block x.pScr 26 *
    Assn.list (x.pScr + 26) (lhHostCorners x.toSkelListsIn.toListsIn) *
    Assn.list (x.pScr + 34) (csrListOffs x.toEdgesIn.edges) *
    Assn.list (x.pScr + 47) fl *
    Assn.block (x.pScr + 47 + fl.length) (x.capFlat - fl.length) *
    Assn.block (x.pScr + 47 + x.capFlat) (96 + 4 * x.capF)

end

private def roBanks (x : LhRunHostSkelIn) : Assn :=
  Assn.list x.pXbA x.XbA * Assn.list x.pXbB x.XbB *
  Assn.list x.pYbA x.YbA * Assn.list x.pYbB x.YbB

private lemma roTabs_split (x : LhRunHostSkelIn) :
    x.toEdgesIn.roTabs = x.toSkelListsIn.roTabs * roBanks x := by
  unfold LhRunHostSkelEdgesIn.roTabs LhRunHostSkelListsIn.roTabs roBanks
    LhRunHostSkelIn.toEdgesIn LhRunHostSkelIn.toSkelListsIn
  dsimp only
  ac_rfl

private lemma skel_scr_split (p capFlat capF : ℕ) :
    Assn.free p (lhRunHostSkelScrSize capFlat capF) =
    Assn.free p 18 * Assn.free (p + 18) 8 * Assn.free (p + 26) 8 *
    Assn.free (p + 34) 13 * Assn.free (p + 47) capFlat *
    Assn.free (p + 47 + capFlat) (96 + 4 * capF) := by
  have h1 : lhRunHostSkelScrSize capFlat capF =
      18 + (8 + (8 + (13 + (capFlat + (96 + 4 * capF))))) := by
    unfold lhRunHostSkelScrSize; wr_omega
  rw [h1, lhRunSph_free_peel p 18,
    lhRunSph_free_peel (p + 18) 8, show p + 18 + 8 = p + 26 by wr_omega,
    lhRunSph_free_peel (p + 26) 8, show p + 26 + 8 = p + 34 by wr_omega,
    lhRunSph_free_peel (p + 34) 13, show p + 34 + 13 = p + 47 by wr_omega,
    lhRunSph_free_peel (p + 47) capFlat]
  ac_rfl

private lemma skel_ptr_bounds {pScr capFlat capF flLen w : ℕ}
    (hFl : flLen ≤ capFlat)
    (hpScr : pScr + lhRunHostSkelScrSize capFlat capF < 2 ^ w)
    (hw66 : 66 < 2 ^ w) :
    48 < 2 ^ w ∧
    pScr + 18 < 2 ^ w ∧ pScr + 26 < 2 ^ w ∧ pScr + 34 < 2 ^ w ∧ pScr + 47 < 2 ^ w ∧
    pScr + 26 + 8 < 2 ^ w ∧ pScr + 34 + 13 < 2 ^ w ∧
    pScr + 47 + capFlat < 2 ^ w ∧ pScr + 47 + flLen < 2 ^ w ∧
    pScr + 47 + capFlat + (96 + 4 * capF) < 2 ^ w := by
  unfold lhRunHostSkelScrSize at hpScr; wr_omega

private lemma skel_inMp_B_eq (x : LhRunHostSkelIn) (hE : x.toEdgesIn.edges.length = 12) :
    ({ corners := lhHostCorners x.toSkelListsIn.toListsIn, edges := x.toEdgesIn.edges,
       capF := x.capF, pCorners := x.pScr + 26, pOffs := x.pScr + 34, pFlat := x.pScr + 47,
       pBOut := x.pBOut, pScr := x.pScr + 47 + x.capFlat } : LhRunHostSkelMapIn).B hE = x.B := rfl

private lemma lhHostIdxs_length (x : LhHostListsInput) : (lhHostIdxs x).length = 8 := rfl
private lemma lhHostCorners_length (x : LhHostListsInput) : (lhHostCorners x).length = 8 := rfl

attribute [local irreducible] LhRunHostSkelEdgesIn.roTabs LhRunHostSkelListsIn.roTabs roBanks
  LhRunHostSkelListsIn.Ok LhRunHostSkelEdgesIn.DescOk LhRunHostSkelEdgesIn.Ok
  LhRunHostSkelEdgesIn.Fits LhRunHostSkelEdgesIn.edges LhRunHostSkelIn.B LhRunHostSkelMapIn.B
  lhHostIdxs lhHostCorners

public section

/-- Verification of `lhRunHostSkel`. -/
theorem lhRunHostSkel_meets {w : ℕ} {p : Program} {fn skelLists skelEdges skelMap : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostSkel skelLists skelEdges skelMap))
    (hSL : Meets w p skelLists ((lhRunHostSkelListsSpec w).withCost fun x _ => lhRunHostSkelListsCost x))
    (hSE : Meets w p skelEdges ((lhRunHostSkelEdgesSpec w).withCost fun x _ => lhRunHostSkelEdgesCost x))
    (hSM : Meets w p skelMap ((lhRunHostSkelMapSpec w).withCost fun x _ =>
      lhRunHostSkelMapCost x.edges.flatten.length)) :
    Meets w p fn ((lhRunHostSkelSpec w).withCost fun x _ => lhRunHostSkelCost x) := by
  sep_enter x with hOk
  rcases hOk with ⟨hSLOk, hDesc, hEdOk, hEdFits, hCapF, hCapFW, hCoW, hFlW, hpBO, hpScr, hw66⟩
  have hFlatLe : x.toEdgesIn.edges.flatten.length ≤ x.capFlat :=
    lhRunHostSkelEdges_flatten_le_cap x.toEdgesIn hEdOk
  obtain ⟨hw48, hpS18, hpS26, hpS34, hpS47, hpS268, hpS3413, hpS47Cap, hpS47Fl, hpSMap⟩ :=
    skel_ptr_bounds hFlatLe hpScr hw66
  have hEdgesLen : x.toEdgesIn.edges.length = 12 := lhRunHostSkelEdges_length _
  have hIdL : (lhHostIdxs x.toSkelListsIn.toListsIn).length = 8 := lhHostIdxs_length _
  have hCoL : (lhHostCorners x.toSkelListsIn.toListsIn).length = 8 := lhHostCorners_length _
  have hOfL : (csrListOffs x.toEdgesIn.edges).length = 13 := by simp [csrListOffs, hEdgesLen]
  let inMp : LhRunHostSkelMapIn :=
    { corners := lhHostCorners x.toSkelListsIn.toListsIn, edges := x.toEdgesIn.edges,
      capF := x.capF, pCorners := x.pScr + 26, pOffs := x.pScr + 34, pFlat := x.pScr + 47,
      pBOut := x.pBOut, pScr := x.pScr + 47 + x.capFlat }
  dsimp only [lhRunHostSkelCost]
  sep_apply roTabs_split x
  sep_apply skel_scr_split x.pScr x.capFlat x.capF
  sep_step; sep_step; sep_step; sep_step
  subst pIdxs pCorners pOffs pFlat
  sep_step
  subst pMapScr
  sep_apply (show Assn.free x.pScr 18 * Assn.free (x.pScr + 18) 8 * Assn.free (x.pScr + 26) 8 =
      Assn.free x.toSkelListsIn.pScr 18 * Assn.free x.toSkelListsIn.pIdxs 8 *
      Assn.free x.toSkelListsIn.pCorners 8 from rfl)
  sep_step from x.toSkelListsIn
  sep_apply (roTabs_split x).symm
  sep_apply (show Assn.list x.toSkelListsIn.pIdxs (lhHostIdxs x.toSkelListsIn.toListsIn) *
      Assn.list x.toSkelListsIn.pCorners (lhHostCorners x.toSkelListsIn.toListsIn) *
      Assn.free (x.pScr + 47) x.capFlat * Assn.free (x.pScr + 34) 13 =
      Assn.list x.toEdgesIn.pIdxs x.toEdgesIn.idxs *
      Assn.list x.toEdgesIn.pCorners x.toEdgesIn.corners *
      Assn.free x.toEdgesIn.pFlat x.toEdgesIn.capFlat * Assn.free x.toEdgesIn.pOffs 13 from rfl)
  sep_step from x.toEdgesIn
  sep_apply (show Assn.block x.toSkelListsIn.pScr 18 *
      Assn.list x.toEdgesIn.pIdxs x.toEdgesIn.idxs *
      Assn.list x.toEdgesIn.pCorners x.toEdgesIn.corners *
      Assn.list x.toEdgesIn.pOffs (csrListOffs x.toEdgesIn.edges) *
      Assn.list x.toEdgesIn.pFlat
        (x.toEdgesIn.edges.flatten ++ List.replicate (x.toEdgesIn.capFlat - x.toEdgesIn.edges.flatten.length) 0) =
      Assn.block x.pScr 18 *
      Assn.list (x.pScr + 18) (lhHostIdxs x.toSkelListsIn.toListsIn) *
      Assn.list (x.pScr + 26) (lhHostCorners x.toSkelListsIn.toListsIn) *
      Assn.list (x.pScr + 34) (csrListOffs x.toEdgesIn.edges) *
      Assn.list (x.pScr + 47)
        (x.toEdgesIn.edges.flatten ++ List.replicate (x.capFlat - x.toEdgesIn.edges.flatten.length) 0) from rfl)
  sep_apply Assn.list_append (a := x.pScr + 47) (l₁ := x.toEdgesIn.edges.flatten)
    (l₂ := List.replicate (x.capFlat - x.toEdgesIn.edges.flatten.length) 0)
  sep_step from inMp
  obtain ⟨hE', hbLen⟩ : ∃ hE : inMp.edges.length = 12, bLen = (inMp.B hE).encode.length := by
    assumption
  have hMpB' : inMp.B hE' = x.B := skel_inMp_B_eq x hE'
  rw [hMpB'] at hbLen
  sep_apply (show
      (if hE : inMp.edges.length = 12 then
        Assn.list x.pBOut (inMp.B hE).encode *
        Assn.free (x.pBOut + (inMp.B hE).encode.length) (1 + 4 * x.capF - (inMp.B hE).encode.length)
      else Assn.emp) =
      Assn.list x.pBOut x.B.encode *
      Assn.free (x.pBOut + x.B.encode.length) (1 + 4 * x.capF - x.B.encode.length) by
    rw [dite_eq_left hE', hMpB'])
  sep_apply (Assn.list_le_block (a := x.pScr + 18) (l := lhHostIdxs x.toSkelListsIn.toListsIn) (n := 8) hIdL)
  sep_apply lhRunSph_block_add_eq (p := x.pScr) (a := 18) (b := 8) (q := x.pScr + 18) rfl
  sep_apply (Assn.list_le_block (a := x.pScr + 47 + x.toEdgesIn.edges.flatten.length)
    (l := List.replicate (x.capFlat - x.toEdgesIn.edges.flatten.length) 0)
    (n := x.capFlat - x.toEdgesIn.edges.flatten.length) (by simp))
  dsimp only [inMp]
  sep_run

end

end MinorDecomp
