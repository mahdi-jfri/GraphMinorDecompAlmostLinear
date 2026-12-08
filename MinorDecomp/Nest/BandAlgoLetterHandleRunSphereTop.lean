/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopBack
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): `lhRunSphere` Meets Its Spec

The entry `lhRunSphere` of stage (d) builds the chords, pastes the sphere, unpacks the map of
the sphere, packs the source cell descriptors, and calls `lhRunSphereBack` for the rest. Theorem
`lhRunSphere_meets` proves that it meets `lhRunSphereSpec` with the cost `lhRunSphereCost`,
given every call by its published spec.

The proof runs the body. The free words at `hp` are split into the 199 words of fixed buffers
and the rest (Lemma `lhRunSphTop_free_split`). The junk that the chords and the skeleton leave
in their blocks goes to `Assn.gc` (Lemmas `lhRunSphTop_drop_junk` and
`lhRunSphTop_drop_pasteJunk`). The second half is Theorem `lhRunSphereBack_meets`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterPasteRingDet letterRing8SkelDet lhRunSphPieceRecs lhRunSphChordTab

/-- A name for the junk that a call leaves, so that the tactics can find it among the atoms
(they match atoms by the name at their head). -/
def lhRunSphJunk (J : Assn) : Assn := J

/-- Lemma `lhRunSphTop_drop_junk` for a named junk. -/
theorem lhRunSphTop_drop_junk' {X J : Assn} {p n : ℕ} (hX : LhRunSphZero X)
    (hle : X * J ≤ Assn.block p n) : X * lhRunSphJunk J ≤ X * Assn.gc :=
  lhRunSphTop_drop_junk hX hle

/-- Lemma `lhRunSphTop_drop_pasteJunk` for a named junk. -/
theorem lhRunSphTop_drop_pasteJunk' {A B C D E F J : Assn} {p n : ℕ}
    (hA : LhRunSphZero A) (hB : LhRunSphZero B) (hC : LhRunSphZero C) (hD : LhRunSphZero D)
    (hE : LhRunSphZero E) (hF : LhRunSphZero F)
    (hle : A * B * C * (D * E * F * J) ≤ Assn.block p n) :
    A * B * C * D * E * F * lhRunSphJunk J ≤ A * B * C * D * E * F * Assn.gc :=
  lhRunSphTop_drop_pasteJunk hA hB hC hD hE hF hle

/-- The tables of the skeleton that the chords leave, written as the skeleton reads them. -/
theorem lhRunSphTop_skelTabs_view (rc : Fin 2 → LetterCrossRectDet) (sp : LetterHandleSphereDet)
    (po : LhRunChordBuildPtrs) :
    lhRunChordSkelTabs rc sp po =
      Assn.list po.pXs
        ((letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2).map fun pc => pc.2.2) *
      Assn.list po.pCorners (lhRunSphSkelCorners rc sp) *
      Assn.list po.pOffs (csrListOffs (lhRunSphSkelEdges rc sp)) *
      Assn.list po.pFlat (lhRunSphSkelEdges rc sp).flatten *
      Assn.list po.pPieces po.piecePtrs *
      lhRunPieceMapsAssn po.piecePtrs
        (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2) *
      Assn.list po.pSides po.sidePtrs *
      lhRunListArrAssn po.sidePtrs
        ((letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2).map fun pc => pc.side) *
      Assn.list po.pOtns po.otnPtrs *
      lhRunListArrAssn po.otnPtrs (lhRunSphPasteSlots sp) := rfl

/-- The free words after the chords, written with the space of the skeleton call. -/
theorem lhRunSphTop_skelFree (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (po : LhRunChordBuildPtrs) (hp2 a remS : ℕ) (h : a = lhRunSphTopSkelSpace idx st + remS) :
    Assn.free hp2 a = Assn.free hp2 (lhRunSphSkelSpace
      ⟨lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st),
        lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st),
        letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
          (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2,
        lhRunSphPasteSlots (lhSpD idx st), (lhRfA idx).M.F, (lhRfR idx st 0).M.F,
        (lhRfR idx st 1).M.F, po.piecePtrs, po.otnPtrs, remS⟩ + remS) := by
  rw [h]; rfl

/-- The input of the skeleton call, written out, is `lhRunSphMain_skelIn`, the input that the
facts of stage (d) name. -/
theorem lhRunSphTop_skelIn_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (po : LhRunChordBuildPtrs) (remS : ℕ) :
    (⟨lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st),
        lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st),
        letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
          (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2,
        lhRunSphPasteSlots (lhSpD idx st), (lhRfA idx).M.F, (lhRfR idx st 0).M.F,
        (lhRfR idx st 1).M.F, po.piecePtrs, po.otnPtrs, remS⟩ : LhRunSphSkelInput) =
      lhRunSphMain_skelIn idx st po remS := rfl

/-- The lifted flag tables that the skeleton call writes, in the names of the facts. -/
theorem lhRunSphTop_lifted_view (idx : Lemma107Idx) (st : LetterHandleStripOut) (hp2 : ℕ) :
    Assn.list (hp2 + 1 + lhRunSphSkelASpace
        (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length + 8)
      ((List.range 8).map fun j => hp2 + 1 + lhRunSphSkelASpace
        (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length + 26 +
          ((lhRunSphPasteSlots (lhSpD idx st)).take j).flatten.length) *
    lhRunListArrAssn
      ((List.range 8).map fun j => hp2 + 1 + lhRunSphSkelASpace
        (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length + 26 +
          ((lhRunSphPasteSlots (lhSpD idx st)).take j).flatten.length)
      ((List.range 8).map fun j => ((lhRunSphPasteSlots (lhSpD idx st)).getD j []).map
        ((letterPasteRingDet (lhRunSphSkelMap (lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st))
            (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)))
          (letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
            (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2)).2.2.getD
          j id)) =
    Assn.list (lhRunSphTopPLift idx st hp2) (lhRunSphMain_liftedPtrs idx st hp2) *
    lhRunListArrAssn (lhRunSphMain_liftedPtrs idx st hp2) (lhRunSphMain_liftedMps idx st) := by
  rw [lhRunSphMain_skelMap_eq]; rfl

/-- Take the first `m` of `n` free words. -/
theorem lhRunSphTop_free_take (a n m : ℕ) (h : m ≤ n) :
    Assn.free a n = Assn.free a m * Assn.free (a + m) (n - m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by wr_omega⟩
  rw [Nat.add_sub_cancel_left]
  exact Assn.free_add' a m k

/-- The four counts that `lhRunSphPackSrcs` writes, in the names of the facts. -/
theorem lhRunSphTop_caps_eq (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    lhRunSphMain_capN idx st = 4 * (letterHandleCropDet idx).ring.outerCells.length +
      2 * (lhRcD idx st 0).rectCells.length + 2 * (lhRcD idx st 1).rectCells.length ∧
    lhRunSphMain_capP idx st =
      4 * ((letterHandleCropDet idx).ring.outerCells.map Cell.ports).flatten.length +
      2 * ((lhRcD idx st 0).rectCells.map Cell.ports).flatten.length +
      2 * ((lhRcD idx st 1).rectCells.map Cell.ports).flatten.length ∧
    lhRunSphMain_capV idx st =
      4 * ((letterHandleCropDet idx).ring.outerCells.map Cell.verts).flatten.length +
      2 * ((lhRcD idx st 0).rectCells.map Cell.verts).flatten.length +
      2 * ((lhRcD idx st 1).rectCells.map Cell.verts).flatten.length ∧
    lhRunSphMain_capE idx st =
      4 * ((letterHandleCropDet idx).ring.outerCells.map Cell.edges).flatten.length +
      2 * ((lhRcD idx st 0).rectCells.map Cell.edges).flatten.length +
      2 * ((lhRcD idx st 1).rectCells.map Cell.edges).flatten.length :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The list of the four counts, in the names of the facts. -/
theorem lhRunSphTop_caps_view (idx : Lemma107Idx) (st : LetterHandleStripOut) (p : ℕ) :
    Assn.list p [4 * (letterHandleCropDet idx).ring.outerCells.length +
      2 * (lhRcD idx st 0).rectCells.length + 2 * (lhRcD idx st 1).rectCells.length,
      4 * ((letterHandleCropDet idx).ring.outerCells.map Cell.ports).flatten.length +
      2 * ((lhRcD idx st 0).rectCells.map Cell.ports).flatten.length +
      2 * ((lhRcD idx st 1).rectCells.map Cell.ports).flatten.length,
      4 * ((letterHandleCropDet idx).ring.outerCells.map Cell.verts).flatten.length +
      2 * ((lhRcD idx st 0).rectCells.map Cell.verts).flatten.length +
      2 * ((lhRcD idx st 1).rectCells.map Cell.verts).flatten.length,
      4 * ((letterHandleCropDet idx).ring.outerCells.map Cell.edges).flatten.length +
      2 * ((lhRcD idx st 0).rectCells.map Cell.edges).flatten.length +
      2 * ((lhRcD idx st 1).rectCells.map Cell.edges).flatten.length] =
    Assn.list p [lhRunSphMain_capN idx st, lhRunSphMain_capP idx st, lhRunSphMain_capV idx st,
      lhRunSphMain_capE idx st] := rfl

set_option maxHeartbeats 2000000 in
/-- `lhRunSphere` meets its spec when its calls meet their specs. The second half is given by
the spec of `lhRunSphereBack`. -/
theorem lhRunSphere_meets_of {w : ℕ} {p : Program}
    {fn chordP skelP unpackP packSrcsP backP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphere chordP skelP unpackP packSrcsP backP))
    (hChord : Meets w p chordP ((lhRunBuildChordPiecesSpec w).withCost
      fun x _ => lhRunBuildChordPiecesCost x.idx x.st))
    (hSkel : Meets w p skelP ((lhRunSphereSkelPasteSpec w).withCost
      fun x _ => lhRunSphSkelCost x))
    (hUnpack : Meets w p unpackP ((lhRunSphereUnpackSpec w).withCost
      fun x _ => lhRunSphUnpackCost x.M.F))
    (hPackSrcs : Meets w p packSrcsP ((lhRunSphPackSrcsSpec w).withCost
      fun _ _ => lhRunSphPackSrcsCost))
    (hBack : Meets w p backP ((lhRunSphereBackSpec w).withCost fun y _ => lhRunSphBackCost y)) :
    Meets w p fn ((lhRunSphereSpec w).withCost fun x _ => lhRunSphereCost x.1 x.2.1) := by
  sep_enter ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef, rem⟩ with hpre hℓ hst hIn hCr hR0 hR1 hRf
    hfit hneeds
  have hsp := hneeds.space_le
  simp only [lhRunSphTopSpace] at hsp
  have h199 : 199 + (lhRunSphereSpace idx st + rem - 199) = lhRunSphereSpace idx st + rem := by
    wr_omega
  sep_apply (show Assn.free hp (lhRunSphereSpace idx st + rem) =
      Assn.free hp (199 + (lhRunSphereSpace idx st + rem - 199)) by rw [h199])
  sep_apply (lhRunSphTop_free_split hp (lhRunSphereSpace idx st + rem - 199))
  -- the chords; their junk goes to `Assn.gc`
  sep_step; sep_step; sep_step
  sep_step from ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef,
    lhRunSphereSpace idx st + rem - 199 - lhRunBuildChordPiecesSpace idx st⟩
    with hc1 hc2 hpo hjunk
  rw [show junk = lhRunSphJunk junk from rfl]
  sep_apply (lhRunSphTop_drop_junk'
    (lhRunSphZero_mul (lhRunSphZero_keep _ po) (lhRunSphZero_skel _ _ po)) hjunk)
  -- the ten loads that give the arguments of the skeleton call
  sep_apply (lhRunSphTop_refine_split idx (letterHandleCropDet idx) (lhRcD idx st) ptRef)
  sep_apply (lhRunSphTop_skelTabs_view (lhRcD idx st) (lhSpD idx st) po)
  have hmwl : (po.metaWords (lhRcD idx st) (lhSpD idx st)).length = 32 := rfl
  have hdA : (ptRef.ann.desc (letterHandleCropDet idx).ring.M_out
    (letterHandleCropDet idx).ring.outerCells).length = 11 := rfl
  have hd0 : (ptRef.recA.desc (lhRcD idx st 0).M_rect (lhRcD idx st 0).rectCells).length = 11 :=
    rfl
  have hd1 : (ptRef.recB.desc (lhRcD idx st 1).M_rect (lhRcD idx st 1).rectCells).length = 11 :=
    rfl
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  have hw : 128 < 2 ^ w := by wr_omega
  obtain rfl : flatLen = (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length :=
    hflatLen
  obtain rfl : pXs = po.pXs := hpXs
  obtain rfl : pCorners = po.pCorners := hpCorners
  obtain rfl : pOffs = po.pOffs := hpOffs
  obtain rfl : pFlat = po.pFlat := hpFlat
  obtain rfl : pPieces = po.pPieces := hpPieces
  obtain rfl : pOtns = po.pOtns := hpOtns
  obtain rfl : srcFA = (lhRfA idx).M.F := hsrcFA
  obtain rfl : srcFR0 = (lhRfR idx st 0).M.F := hsrcFR0
  obtain rfl : srcFR1 = (lhRfR idx st 1).M.F := hsrcFR1
  -- the skeleton and the pasted sphere; the junk of the paste goes to `Assn.gc`
  obtain ⟨remS, hremS⟩ : ∃ r, r = hp + lhRunSphereSpace idx st + rem - hp2 -
      lhRunSphTopSkelSpace idx st := ⟨_, rfl⟩
  have hVS := hneeds.skel po hp2 (hp + 98) remS hpo hw (by wr_omega) (by wr_omega)
  sep_apply (lhRunSphTop_skelFree idx st po hp2 (hp + 199 + lhRunBuildChordPiecesSpace idx st +
    (lhRunSphereSpace idx st + rem - 199 - lhRunBuildChordPiecesSpace idx st) - hp2) remS
    (by wr_omega))
  sep_step from (⟨lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st),
      lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st),
      letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
        (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2,
      lhRunSphPasteSlots (lhSpD idx st), (lhRfA idx).M.F, (lhRfR idx st 0).M.F,
      (lhRfR idx st 1).M.F, po.piecePtrs, po.otnPtrs, remS⟩ : LhRunSphSkelInput)
    with hk1 hk2 hk3 hk4 hk5 hk6
  rw [show pasteJunk = lhRunSphJunk pasteJunk from rfl]
  sep_apply (lhRunSphTop_drop_pasteJunk' (lhRunSphZero_list _ _) (lhRunSphZero_list _ _)
    (lhRunSphZero_listArr _ _) (lhRunSphZero_block _ _) (lhRunSphZero_block _ _)
    (lhRunSphZero_block _ _) hk6)
  sep_apply (lhRunSphTop_lifted_view idx st hp2)
  rw [show hp2 + 1 + lhRunSphSkelASpace
      (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length + 8 =
      lhRunSphTopPLift idx st hp2 from rfl]
  rw [lhRunSphTop_skelIn_eq idx st po remS] at hk2 ⊢
  rw [lhRunSphTopSkelSpace_eq] at hk2 ⊢
  obtain ⟨e1, e2, e3⟩ := lhRunSphMain_pasteRing_eq idx st
  rw [lhRunSphMain_skelMap_eq idx st] at hk3 ⊢
  rw [e1] at hk3 ⊢
  rw [e2, e3]
  -- the three loads that give the arguments of the unpacking
  sep_apply (lhRunSphTop_crop_split idx ptCrop)
  have hcdl : (ptCrop.desc idx).length = 52 := rfl
  have hel : 0 < (lhSpD idx st).A_sph.encode.length := by
    simp [NodeMap.encode, Map.encode]
  sep_step
  have ePE : pSphEnc_1 = pSphEnc := hpSphEnc_1
  clear hpSphEnc_1
  subst pSphEnc_1
  sep_step
  have eF : F = (lhSpD idx st).A_sph.F := hF
  clear hF
  subst F
  sep_step
  have eN : nV = idx.S.graph.n := hnV
  clear hnV
  subst nV
  -- the unpacking of the sphere
  obtain ⟨remU, hremU⟩ : ∃ r, r = hp + lhRunSphereSpace idx st + rem - hp3 -
      lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n := ⟨_, rfl⟩
  have hus : lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n =
      5 * (lhSpD idx st).A_sph.F + idx.S.graph.n := rfl
  have hVU : LhRunSphUnpackValid w ⟨(lhSpD idx st).A_sph, idx.S.graph.n, remU⟩ pSphEnc hp3
      (hp + 102) :=
    ⟨by (try dsimp only); wr_omega, by (try dsimp only); wr_omega, by wr_omega, by wr_omega⟩
  have hfu : hp2 + lhRunSphTopSkelSpace idx st + remS - hp3 =
      lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n + remU := by wr_omega
  sep_apply (show Assn.free hp3 (hp2 + lhRunSphTopSkelSpace idx st + remS - hp3) =
    Assn.free hp3 (lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n + remU) by rw [hfu])
  sep_step from (⟨(lhSpD idx st).A_sph, idx.S.graph.n, remU⟩ : LhRunSphUnpackInput)
  -- the packing of the source records
  sep_apply (lhRunSphTop_rect_view idx.S.graph (lhRcD idx st 0) pr0)
  sep_apply (lhRunSphTop_rect_view idx.S.graph (lhRcD idx st 1) pr1)
  have hcd : ptCrop.pDesc + 52 < 2 ^ w := hCr.1
  have hr0d : pr0.pDesc + 38 < 2 ^ w := hR0.1
  have hr1d : pr1.pDesc + 38 < 2 ^ w := hR1.1
  have hfAd : ptRef.ann.pDesc + 11 < 2 ^ w := hRf.1.1
  have hf0d : ptRef.recA.pDesc + 11 < 2 ^ w := hRf.2.1.1
  have hf1d : ptRef.recB.pDesc + 11 < 2 ^ w := hRf.2.2.1
  obtain ⟨hcN, hcP, hcV, hcE⟩ := lhRunSphTop_caps_eq idx st
  have hcs : lhRunSphTopCellsSpace idx st = 26 + 17 * lhRunSphMain_capN idx st +
      lhRunSphMain_capP idx st + lhRunSphMain_capV idx st + lhRunSphMain_capE idx st +
      idx.S.graph.m := rfl
  sep_step from (⟨idx, st, ptCrop, pr0, pr1, ptRef⟩ : LhRunSphPackSrcsInput)
  sep_apply (lhRunSphTop_caps_view idx st (hp + 108 + 33))
  sep_apply (lhRunSphTop_rect_view idx.S.graph (lhRcD idx st 0) pr0).symm
  sep_apply (lhRunSphTop_rect_view idx.S.graph (lhRcD idx st 1) pr1).symm
  sep_apply (lhRunSphTop_crop_split idx ptCrop).symm
  sep_apply (lhRunSphTop_refine_split idx (letterHandleCropDet idx) (lhRcD idx st) ptRef).symm
  -- the second half
  have hfo := (lhRunSphereFacts_of idx hℓ hpre hst).hfOpen_lt
  sep_apply (lhRunSphTop_free_take
    (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) remU
    (lhRunSphTopCellsSpace idx st + lhRunSphTopLvlSpace idx st + rem) (by wr_omega))
  have hok : LhRunSphBackOk w
      ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef, po, pSphEnc, hp, hp2, hp3, rem, hfo⟩ :=
    { hℓ := hℓ, hpre := hpre, hst := hst, hIn := hIn, hCr := hCr, hRc0 := hR0, hRc1 := hR1,
      hRf := hRf, needs := hneeds, hpo := hpo
      hLift := by (try dsimp only); wr_omega
      hLifted := fun j hj => lt_of_le_of_lt (hk5 j hj) (by wr_omega)
      hEnc := by (try dsimp only); wr_omega
      hhp := by (try dsimp only); wr_omega
      hfit := by (try dsimp only); wr_omega
      hw := hw }
  sep_step from (⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef, po, pSphEnc, hp, hp2, hp3, rem, hfo⟩ :
    LhRunSphBackIn)
  -- the end: the cost and the post
  have hcost := hneeds.cost_le po hfo hp2 hp3 remS (lhRunSphTopLvlSpace idx st + rem) rem
  unfold lhRunSphTopCost at hcost
  have hbc : lhRunSphBackCost
      ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef, po, pSphEnc, hp, hp2, hp3, rem, hfo⟩ =
      lhRunSphCellsCost (lhRunSphMain_cellsIn idx st ptCrop pr0 pr1 ptRef po hp2
        (lhRunSphTopLvlSpace idx st + rem)) + lhRunSphPackLvlInCost +
      lhRunSphLevelsCost (lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ ptIn ptCrop pr0 pr1 hp3
        (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) rem) +
      lhRunSphWriteDescCost + 1000 := rfl
  have hchord := lhRunSphMain_chordOk_of idx hℓ hpre hst
  sep_step

/-- **`lhRunSphere` meets its spec.** The entry of stage (d) meets `lhRunSphereSpec` with the
cost `lhRunSphereCost` when its two procedures are in the program and the eight calls meet their
published specs. -/
public theorem lhRunSphere_meets {w : ℕ} {p : Program}
    {fn chordP skelP unpackP packSrcsP backP cellsP packLvlP levelsP descP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphere chordP skelP unpackP packSrcsP backP))
    (hback : p.procs[backP]? = some (lhRunSphereBack cellsP packLvlP levelsP descP))
    (hChord : Meets w p chordP ((lhRunBuildChordPiecesSpec w).withCost
      fun x _ => lhRunBuildChordPiecesCost x.idx x.st))
    (hSkel : Meets w p skelP ((lhRunSphereSkelPasteSpec w).withCost
      fun x _ => lhRunSphSkelCost x))
    (hUnpack : Meets w p unpackP ((lhRunSphereUnpackSpec w).withCost
      fun x _ => lhRunSphUnpackCost x.M.F))
    (hPackSrcs : Meets w p packSrcsP ((lhRunSphPackSrcsSpec w).withCost
      fun _ _ => lhRunSphPackSrcsCost))
    (hCells : Meets w p cellsP ((lhRunSphereCellsSpec w).withCost
      fun x _ => lhRunSphCellsCost x))
    (hPackLvl : Meets w p packLvlP ((lhRunSphPackLvlInSpec w).withCost
      fun _ _ => lhRunSphPackLvlInCost))
    (hLevels : Meets w p levelsP ((lhRunSphereLevelsSpec w).withCost
      fun x _ => lhRunSphLevelsCost x))
    (hDesc : Meets w p descP ((lhRunSphereWriteDescSpec w).withCost
      fun _ _ => lhRunSphWriteDescCost)) :
    Meets w p fn ((lhRunSphereSpec w).withCost fun x _ => lhRunSphereCost x.1 x.2.1) :=
  lhRunSphere_meets_of hfn hChord hSkel hUnpack hPackSrcs
    (lhRunSphereBack_meets hback hCells hPackLvl hLevels hDesc)

end MinorDecomp
