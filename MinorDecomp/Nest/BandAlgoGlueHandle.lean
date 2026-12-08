/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHostLists
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: handle host skeleton lists and paste flags

`letterHandleHostDet`:

1. `lhHostCornerPair`: computes `[i0, i1]` and `[inB[i0], inB[i1]]` for one inner boundary `inB` and
   appends them to the index and corner buffers (`O(|inB| + 1)`).
2. `lhHostAppendInner`: appends one inner-boundary edge `(inB.drop (i0 + 1)).take (i1 - i0 - 1)` to
   the CSR `(pOffs, pFlat)` buffers of `handleBandSkelDet` (`O(|inB| + 1)`).
3. `lhHostAppendSide`: appends one chord-side edge `lcHostSide b1 u nds b2 v` (matching `side` of
   `letterHandleHostDet`, since `lcBankSeg = letterSeg`) to the CSR `(pOffs, pFlat)` buffers
   (`O(|b1| + |nds| + |b2| + 1)`).
4. `lhHostLists`: writes the eight corners `[c0, …, c7]` and eight boundary indices
   `[iXA0, …, iYB1]` of `handleBandSkelDet` in `letterHandleHostDet`
   (`O(|inXA| + |inXB| + |inYA| + |inYB| + 1)`). Twelve calls to `lhHostAppendInner` /
   `lhHostAppendSide` and storing the final total at `pOffs + 12` then yield the complete CSR edge
   list via `csrListOffs_eq_lcOffsPref`.
5. `lhHostFlags`: writes the four paste flags `[xA, xRA, xRB, xN]` of `letterHandleHostDet`
   (`O(|XbA| + |XbB| + nearM.F + 1)`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. `lhHostCornerPair`: one boundary's index and corner pair -/

@[expose] public section

/-- Compute `[i0, i1]` on `inB` via `cornerIdxP` and write `[i0, i1]` at `pIdxs + off` and
`[inB[i0], inB[i1]]` at `pCorners + off`. -/
wram_def lhHostCornerPair (cornerIdxP : ℕ)
    (pIn, lenIn, a1, a2, b1, b2, pPair, pIdxs, pCorners, off) {
  r := cornerIdxP(pIn, lenIn, a1, a2, b1, b2, pPair)
  i0 := mem[pPair + 0]
  i1 := mem[pPair + 1]
  mem[pIdxs + off] := i0
  mem[pIdxs + off + 1] := i1
  c0 := mem[pIn + i0]
  c1 := mem[pIn + i1]
  mem[pCorners + off] := c0
  mem[pCorners + off + 1] := c1
  return 0
}

/-- Input of `lhHostCornerPair`. -/
structure LhHostCornerPairInput where
  bank : List ℕ
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
  pairOld : List ℕ
  idxsPref : List ℕ
  mIdx : ℕ
  cornsPref : List ℕ
  mCorn : ℕ

/-- Specification of `lhHostCornerPair`. -/
def lhHostCornerPairSpec (w : ℕ) : Spec LhHostCornerPairInput where
  pre := fun x args =>
    let i0 := max (x.bank.idxOf x.a1) (x.bank.idxOf x.a2)
    let i1 := min (x.bank.idxOf x.b1) (x.bank.idxOf x.b2)
    ⨆ (pIn : ℕ) (pPair : ℕ) (pIdxs : ℕ) (pCorners : ℕ),
      ⌜args = [pIn, x.bank.length, x.a1, x.a2, x.b1, x.b2, pPair, pIdxs, pCorners,
          x.idxsPref.length] ∧
        x.cornsPref.length = x.idxsPref.length ∧
        x.pairOld.length = 2 ∧ 2 ≤ x.mIdx ∧ 2 ≤ x.mCorn ∧
        i0 < x.bank.length ∧ i1 < x.bank.length ∧
        pIn + x.bank.length < 2 ^ w ∧ pPair + 2 < 2 ^ w ∧
        pIdxs + x.idxsPref.length + x.mIdx < 2 ^ w ∧
        pCorners + x.cornsPref.length + x.mCorn < 2 ^ w ∧
        x.a1 < 2 ^ w ∧ x.a2 < 2 ^ w ∧ x.b1 < 2 ^ w ∧ x.b2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn x.bank * Assn.list pPair x.pairOld *
      Assn.list pIdxs (x.idxsPref ++ List.replicate x.mIdx 0) *
      Assn.list pCorners (x.cornsPref ++ List.replicate x.mCorn 0)
  post := fun x args ret =>
    let i0 := max (x.bank.idxOf x.a1) (x.bank.idxOf x.a2)
    let i1 := min (x.bank.idxOf x.b1) (x.bank.idxOf x.b2)
    let c0 := x.bank.getD i0 0
    let c1 := x.bank.getD i1 0
    ⨆ (pIn : ℕ) (pPair : ℕ) (pIdxs : ℕ) (pCorners : ℕ),
      ⌜args = [pIn, x.bank.length, x.a1, x.a2, x.b1, x.b2, pPair, pIdxs, pCorners,
          x.idxsPref.length] ∧ ret = 0⌝ *
      Assn.list pIn x.bank * Assn.list pPair [i0, i1] *
      Assn.list pIdxs ((x.idxsPref ++ [i0, i1]) ++ List.replicate (x.mIdx - 2) 0) *
      Assn.list pCorners ((x.cornsPref ++ [c0, c1]) ++ List.replicate (x.mCorn - 2) 0)

/-- Cost of `lhHostCornerPair`: `O(|bank| + 1)`. -/
def lhHostCornerPairCost (lenB : ℕ) : ℕ := 520 * lenB + 360

end

set_option maxHeartbeats 600000 in
public theorem lhHostCornerPair_meets {w : ℕ} {p : Program} {fn cornerIdxP : ℕ}
    (hp : p.procs[fn]? = some (lhHostCornerPair cornerIdxP))
    (hci : Meets w p cornerIdxP ((lcBankCornerIdxSpec w).withCost fun x _ =>
      lcBankCornerIdxCost x.bank.length)) :
    Meets w p fn ((lhHostCornerPairSpec w).withCost fun x _ =>
      lhHostCornerPairCost x.bank.length) := by
  sep_enter x with hcLen hpOld hmI hmC hi0 hi1 hpIn hpP hpI hpC ha1 ha2 hb1 hb2 hw1
  rcases x with ⟨bank, a1, a2, b1, b2, pairOld, idxsPref, mIdx, cornsPref, mCorn⟩
  dsimp only [lhHostCornerPairCost] at *
  wr_set i0 := max (bank.idxOf a1) (bank.idxOf a2) with hi0_def
  wr_set i1 := min (bank.idxOf b1) (bank.idxOf b2) with hi1_def
  have hc0g : bank[i0]'hi0 = bank.getD i0 0 := (List.getD_eq_getElem bank 0 hi0).symm
  have hc1g : bank[i1]'hi1 = bank.getD i1 0 := (List.getD_eq_getElem bank 0 hi1).symm
  clear_value i0 i1
  sep_step from ⟨bank, a1, a2, b1, b2, pairOld⟩
  rw [← hi0_def, ← hi1_def]
  sep_step; dsimp only [List.getElem_cons_zero] at hi0_1; subst i0_1
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hi1_1; subst i1_1
  sep_step
  rw [glue_set_after idxsPref i0 (by wr_omega) rfl]
  sep_step
  rw [glue_set_after (idxsPref ++ [i0]) i1 (by wr_omega) (by simp), Nat.sub_sub, List.append_assoc]
  sep_step; rw [hc0g]
  sep_step; rw [hc1g]
  sep_step
  rw [glue_set_after cornsPref (bank.getD i0 0) (by wr_omega) hcLen.symm]
  sep_step
  rw [glue_set_after (cornsPref ++ [bank.getD i0 0]) (bank.getD i1 0) (by wr_omega)
    (by simp; wr_omega), Nat.sub_sub, List.append_assoc]
  dsimp only [lcBankCornerIdxCost]
  sep_run

/-! ## 2. `lhHostAppendInner` and `lhHostAppendSide`: CSR edge builders -/

@[expose] public section

/-- Append `(inB.drop (i0 + 1)).take (i1 - i0 - 1)` to the CSR `(pOffs, pFlat)` buffers at edge
index `eIdx` and flat position `pos`, returning the new flat position. -/
wram_def lhHostAppendInner (copyOffP : ℕ) (pIn, i0, i1, pFlat, pOffs, eIdx, pos) {
  mem[pOffs + eIdx] := pos
  len := i1 - i0 - 1
  r := copyOffP(pIn, i0 + 1, pFlat, pos, len)
  return pos + len
}

/-- Input of `lhHostAppendInner`. -/
structure LhHostAppendInnerInput where
  bank : List ℕ
  i0 : ℕ
  i1 : ℕ
  edges : List (List ℕ)
  mF : ℕ
  mO : ℕ

/-- Specification of `lhHostAppendInner`. -/
def lhHostAppendInnerSpec (w : ℕ) : Spec LhHostAppendInnerInput where
  pre := fun x args =>
    let edge := (x.bank.drop (x.i0 + 1)).take (x.i1 - x.i0 - 1)
    ⨆ (pIn : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pIn, x.i0, x.i1, pFlat, pOffs, x.edges.length, x.edges.flatten.length] ∧
        x.i0 < x.bank.length ∧ x.i1 < x.bank.length ∧
        edge.length ≤ x.mF ∧ 0 < x.mO ∧
        pIn + x.bank.length < 2 ^ w ∧
        pFlat + x.edges.flatten.length + x.mF < 2 ^ w ∧
        pOffs + x.edges.length + x.mO < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn x.bank *
      Assn.list pFlat (x.edges.flatten ++ List.replicate x.mF 0) *
      Assn.list pOffs (lcOffsPref x.edges ++ List.replicate x.mO 0)
  post := fun x args ret =>
    let edge := (x.bank.drop (x.i0 + 1)).take (x.i1 - x.i0 - 1)
    ⨆ (pIn : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pIn, x.i0, x.i1, pFlat, pOffs, x.edges.length, x.edges.flatten.length] ∧
        ret = (x.edges ++ [edge]).flatten.length⌝ *
      Assn.list pIn x.bank *
      Assn.list pFlat ((x.edges ++ [edge]).flatten ++ List.replicate (x.mF - edge.length) 0) *
      Assn.list pOffs (lcOffsPref (x.edges ++ [edge]) ++ List.replicate (x.mO - 1) 0)

/-- Cost of `lhHostAppendInner`: `O(|bank| + 1)`. -/
def lhHostAppendInnerCost (lenB : ℕ) : ℕ := 50 * lenB + 65

end

public theorem lhHostAppendInner_meets {w : ℕ} {p : Program} {fn copyOffP : ℕ}
    (hp : p.procs[fn]? = some (lhHostAppendInner copyOffP))
    (hcp : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lhHostAppendInnerSpec w).withCost fun x _ =>
      lhHostAppendInnerCost x.bank.length) := by
  sep_enter x with hi0 hi1 hmF hmO hpIn hpF hpO hw1
  rcases x with ⟨bank, i0, i1, edges, mF, mO⟩
  dsimp only [lhHostAppendInnerCost] at *
  wr_set edge := (bank.drop (i0 + 1)).take (i1 - i0 - 1) with hedge
  have hedgeL : edge.length = i1 - i0 - 1 := by simp [edge]; wr_omega
  have hOPL := lcOffsPref_length edges
  sep_step
  rw [glue_set_after (lcOffsPref edges) edges.flatten.length hmO hOPL.symm,
    ← lcOffsPref_append edges edge]
  sep_step; subst hlen
  sep_step from (bank, i0 + 1, i1 - i0 - 1, edges.flatten ++ List.replicate mF 0,
    edges.flatten.length)
  rw [← hedge, glue_copy_after_of edges.flatten edge rfl hedgeL.symm,
    show edges.flatten ++ edge = (edges ++ [edge]).flatten by simp]
  sep_run
  simp; wr_omega

@[expose] public section

/-- Append `lcHostSide b1 u nds b2 v` to the CSR `(pOffs, pFlat)` buffers at edge index `eIdx`
and flat position `pos`, returning the new flat position. -/
wram_def lhHostAppendSide (hostSideP : ℕ)
    (pB1, len1, u, pNds, lenNds, pB2, len2, v, pFlat, pOffs, eIdx, pos) {
  mem[pOffs + eIdx] := pos
  len := hostSideP(pB1, len1, u, pNds, lenNds, pB2, len2, v, pFlat, pos)
  return pos + len
}

/-- Input of `lhHostAppendSide`. -/
structure LhHostAppendSideInput where
  bank1 : List ℕ
  u : ℕ
  nds : List ℕ
  bank2 : List ℕ
  v : ℕ
  edges : List (List ℕ)
  mF : ℕ
  mO : ℕ

/-- Specification of `lhHostAppendSide`. -/
def lhHostAppendSideSpec (w : ℕ) : Spec LhHostAppendSideInput where
  pre := fun x args =>
    let rawLen := (lcBankSeg x.bank1 x.u (x.nds.getLastD 0)).length + (x.nds.length - 1) +
      (lcBankSeg x.bank2 (x.nds.getD 0 0) x.v).length
    ⨆ (pB1 : ℕ) (pNds : ℕ) (pB2 : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pB1, x.bank1.length, x.u, pNds, x.nds.length, pB2, x.bank2.length, x.v,
          pFlat, pOffs, x.edges.length, x.edges.flatten.length] ∧
        0 < x.nds.length ∧
        x.bank1.idxOf x.u < x.bank1.length ∧
        x.bank1.idxOf (x.nds.getLastD 0) < x.bank1.length ∧
        x.bank2.idxOf (x.nds.getD 0 0) < x.bank2.length ∧
        x.bank2.idxOf x.v < x.bank2.length ∧
        rawLen ≤ x.mF ∧ 0 < x.mO ∧
        pB1 + x.bank1.length < 2 ^ w ∧ pNds + x.nds.length < 2 ^ w ∧
        pB2 + x.bank2.length < 2 ^ w ∧
        pFlat + x.edges.flatten.length + x.mF < 2 ^ w ∧
        pOffs + x.edges.length + x.mO < 2 ^ w ∧
        x.u < 2 ^ w ∧ x.v < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pB1 x.bank1 * Assn.list pNds x.nds * Assn.list pB2 x.bank2 *
      Assn.list pFlat (x.edges.flatten ++ List.replicate x.mF 0) *
      Assn.list pOffs (lcOffsPref x.edges ++ List.replicate x.mO 0)
  post := fun x args ret =>
    let side := lcHostSide x.bank1 x.u x.nds x.bank2 x.v
    ⨆ (pB1 : ℕ) (pNds : ℕ) (pB2 : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      ⌜args = [pB1, x.bank1.length, x.u, pNds, x.nds.length, pB2, x.bank2.length, x.v,
          pFlat, pOffs, x.edges.length, x.edges.flatten.length] ∧
        ret = (x.edges ++ [side]).flatten.length⌝ *
      Assn.list pB1 x.bank1 * Assn.list pNds x.nds * Assn.list pB2 x.bank2 *
      Assn.list pFlat ((x.edges ++ [side]).flatten ++ List.replicate (x.mF - side.length) 0) *
      Assn.list pOffs (lcOffsPref (x.edges ++ [side]) ++ List.replicate (x.mO - 1) 0)

/-- Cost of `lhHostAppendSide`: `O(|bank1| + |nds| + |bank2| + 1)`. -/
def lhHostAppendSideCost (len1 lenNds len2 : ℕ) : ℕ :=
  lcWriteHostSideCost len1 lenNds len2 + 40

end

public theorem lhHostAppendSide_meets {w : ℕ} {p : Program} {fn hostSideP : ℕ}
    (hp : p.procs[fn]? = some (lhHostAppendSide hostSideP))
    (hhs : Meets w p hostSideP ((lcWriteHostSideSpec w).withCost fun x _ =>
      lcWriteHostSideCost x.bank1.length x.nds.length x.bank2.length)) :
    Meets w p fn ((lhHostAppendSideSpec w).withCost fun x _ =>
      lhHostAppendSideCost x.bank1.length x.nds.length x.bank2.length) := by
  sep_enter x with hnds hu1 he1 hs2 hv2 hroom hmO hpB1 hpN hpB2 hpF hpO huW hvW hw1
  rcases x with ⟨b1, u, nds, b2, v, edges, mF, mO⟩
  dsimp only [lhHostAppendSideCost] at *
  wr_set side := lcHostSide b1 u nds b2 v with hside
  have hsideLe : side.length ≤ (lcBankSeg b1 u (nds.getLastD 0)).length + (nds.length - 1) +
      (lcBankSeg b2 (nds.getD 0 0) v).length := lcHostSide_length_le b1 u nds b2 v
  have hOPL := lcOffsPref_length edges
  sep_step
  rw [glue_set_after (lcOffsPref edges) edges.flatten.length hmO hOPL.symm,
    ← lcOffsPref_append edges side]
  sep_step from ⟨b1, u, nds, b2, v, edges.flatten, mF⟩
  rw [← hside] at hlen ⊢; subst hlen
  rw [show edges.flatten ++ side = (edges ++ [side]).flatten by simp]
  sep_run

/-! ## 3. `lhHostLists`: all eight corners and indices of `handleBandSkelDet` -/

@[expose] public section

/-- Input of `lhHostLists`: the four inner boundaries and the sixteen chord endpoints in the order
`[w1S, w1E, w2S, w2E, w3S, w3E, w4S, w4E, sa1S, sa1E, sa2S, sa2E, sb1S, sb1E, sb2S, sb2E]`. -/
structure LhHostListsInput where
  inXA : List ℕ
  inXB : List ℕ
  inYA : List ℕ
  inYB : List ℕ
  ends : List ℕ

/-- The eight boundary indices `[iXA0, iXA1, iXB0, iXB1, iYA0, iYA1, iYB0, iYB1]` of
`letterHandleHostDet`. -/
def lhHostIdxs (x : LhHostListsInput) : List ℕ :=
  let w1S := x.ends.getD 0 0; let w1E := x.ends.getD 1 0
  let w2S := x.ends.getD 2 0; let w2E := x.ends.getD 3 0
  let w3S := x.ends.getD 4 0; let w3E := x.ends.getD 5 0
  let w4S := x.ends.getD 6 0; let w4E := x.ends.getD 7 0
  let sa1S := x.ends.getD 8 0; let sa1E := x.ends.getD 9 0
  let sa2S := x.ends.getD 10 0; let sa2E := x.ends.getD 11 0
  let sb1S := x.ends.getD 12 0; let sb1E := x.ends.getD 13 0
  let sb2S := x.ends.getD 14 0; let sb2E := x.ends.getD 15 0
  [max (x.inXA.idxOf w4S) (x.inXA.idxOf sa1S), min (x.inXA.idxOf w1E) (x.inXA.idxOf sa2E),
   max (x.inXB.idxOf w1S) (x.inXB.idxOf sb1S), min (x.inXB.idxOf w2E) (x.inXB.idxOf sb2E),
   max (x.inYA.idxOf w2S) (x.inYA.idxOf sa2S), min (x.inYA.idxOf w3E) (x.inYA.idxOf sa1E),
   max (x.inYB.idxOf w3S) (x.inYB.idxOf sb2S), min (x.inYB.idxOf w4E) (x.inYB.idxOf sb1E)]

/-- The eight corners `[c0, c1, c2, c3, c4, c5, c6, c7]` of `handleBandSkelDet` in
`letterHandleHostDet`. -/
def lhHostCorners (x : LhHostListsInput) : List ℕ :=
  let idxs := lhHostIdxs x
  [x.inXA.getD (idxs.getD 0 0) 0, x.inXA.getD (idxs.getD 1 0) 0,
   x.inXB.getD (idxs.getD 2 0) 0, x.inXB.getD (idxs.getD 3 0) 0,
   x.inYA.getD (idxs.getD 4 0) 0, x.inYA.getD (idxs.getD 5 0) 0,
   x.inYB.getD (idxs.getD 6 0) 0, x.inYB.getD (idxs.getD 7 0) 0]

/-- Write `[iXA0, …, iYB1]` to `pIdxs` and `[c0, …, c7]` to `pCorners` using `cornerPairP`. -/
wram_def lhHostLists (cornerPairP : ℕ)
    (pInXA, lenXA, pInXB, lenXB, pInYA, lenYA, pInYB, lenYB, pEnds, pPair, pIdxs, pCorners) {
  a := mem[pEnds + 6]; b := mem[pEnds + 8]; c := mem[pEnds + 1]; d := mem[pEnds + 11]
  r := cornerPairP(pInXA, lenXA, a, b, c, d, pPair, pIdxs, pCorners, 0)
  a := mem[pEnds + 0]; b := mem[pEnds + 12]; c := mem[pEnds + 3]; d := mem[pEnds + 15]
  r := cornerPairP(pInXB, lenXB, a, b, c, d, pPair, pIdxs, pCorners, 2)
  a := mem[pEnds + 2]; b := mem[pEnds + 10]; c := mem[pEnds + 5]; d := mem[pEnds + 9]
  r := cornerPairP(pInYA, lenYA, a, b, c, d, pPair, pIdxs, pCorners, 4)
  a := mem[pEnds + 4]; b := mem[pEnds + 14]; c := mem[pEnds + 7]; d := mem[pEnds + 13]
  r := cornerPairP(pInYB, lenYB, a, b, c, d, pPair, pIdxs, pCorners, 6)
  return 0
}

/-- Specification of `lhHostLists`: writes `lhHostIdxs x` to `pIdxs` and `lhHostCorners x` to
`pCorners`. -/
def lhHostListsSpec (w : ℕ) : Spec LhHostListsInput where
  pre := fun x args =>
    let idxs := lhHostIdxs x
    ⨆ (pInXA : ℕ) (pInXB : ℕ) (pInYA : ℕ) (pInYB : ℕ) (pEnds : ℕ)
      (pPair : ℕ) (pIdxs : ℕ) (pCorners : ℕ),
      ⌜args = [pInXA, x.inXA.length, pInXB, x.inXB.length, pInYA, x.inYA.length,
          pInYB, x.inYB.length, pEnds, pPair, pIdxs, pCorners] ∧
        x.ends.length = 16 ∧
        idxs.getD 0 0 < x.inXA.length ∧ idxs.getD 1 0 < x.inXA.length ∧
        idxs.getD 2 0 < x.inXB.length ∧ idxs.getD 3 0 < x.inXB.length ∧
        idxs.getD 4 0 < x.inYA.length ∧ idxs.getD 5 0 < x.inYA.length ∧
        idxs.getD 6 0 < x.inYB.length ∧ idxs.getD 7 0 < x.inYB.length ∧
        pInXA + x.inXA.length < 2 ^ w ∧ pInXB + x.inXB.length < 2 ^ w ∧
        pInYA + x.inYA.length < 2 ^ w ∧ pInYB + x.inYB.length < 2 ^ w ∧
        pEnds + 16 < 2 ^ w ∧ pPair + 2 < 2 ^ w ∧ pIdxs + 8 < 2 ^ w ∧ pCorners + 8 < 2 ^ w ∧
        15 < 2 ^ w⌝ *
      Assn.list pInXA x.inXA * Assn.list pInXB x.inXB *
      Assn.list pInYA x.inYA * Assn.list pInYB x.inYB *
      Assn.list pEnds x.ends *
      Assn.free pPair 2 * Assn.free pIdxs 8 * Assn.free pCorners 8
  post := fun x args ret =>
    ⨆ (pInXA : ℕ) (pInXB : ℕ) (pInYA : ℕ) (pInYB : ℕ) (pEnds : ℕ)
      (pPair : ℕ) (pIdxs : ℕ) (pCorners : ℕ) (pairEnd : List ℕ),
      ⌜args = [pInXA, x.inXA.length, pInXB, x.inXB.length, pInYA, x.inYA.length,
          pInYB, x.inYB.length, pEnds, pPair, pIdxs, pCorners] ∧
        ret = 0 ∧ pairEnd.length = 2⌝ *
      Assn.list pInXA x.inXA * Assn.list pInXB x.inXB *
      Assn.list pInYA x.inYA * Assn.list pInYB x.inYB *
      Assn.list pEnds x.ends * Assn.list pPair pairEnd *
      Assn.list pIdxs (lhHostIdxs x) * Assn.list pCorners (lhHostCorners x)

/-- Cost of `lhHostLists`: `O(|inXA| + |inXB| + |inYA| + |inYB| + 1)`. -/
def lhHostListsCost (x : LhHostListsInput) : ℕ :=
  540 * (x.inXA.length + x.inXB.length + x.inYA.length + x.inYB.length) + 1800

end

set_option maxHeartbeats 1000000 in
public theorem lhHostLists_meets {w : ℕ} {p : Program} {fn cornerPairP : ℕ}
    (hp : p.procs[fn]? = some (lhHostLists cornerPairP))
    (hcp : Meets w p cornerPairP ((lhHostCornerPairSpec w).withCost fun x _ =>
      lhHostCornerPairCost x.bank.length)) :
    Meets w p fn ((lhHostListsSpec w).withCost fun x _ => lhHostListsCost x) := by
  sep_enter x with heL h0 h1 h2 h3 h4 h5 h6 h7 hpXA hpXB hpYA hpYB hpE hpP hpI hpC hw15
  rcases x with ⟨inXA, inXB, inYA, inYB, ends⟩
  dsimp only [lhHostListsCost] at *
  have heGet : ∀ j (hj : j < 16), ends[j]'(by wr_omega) = ends.getD j 0 := fun j hj =>
    (List.getD_eq_getElem ends 0 (by wr_omega)).symm
  dsimp only [lhHostIdxs] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at h0 h1 h2 h3 h4 h5 h6 h7
  wr_set i0 := max (inXA.idxOf (ends.getD 6 0)) (inXA.idxOf (ends.getD 8 0)) with hi0_def
  wr_set i1 := min (inXA.idxOf (ends.getD 1 0)) (inXA.idxOf (ends.getD 11 0)) with hi1_def
  wr_set i2 := max (inXB.idxOf (ends.getD 0 0)) (inXB.idxOf (ends.getD 12 0)) with hi2_def
  wr_set i3 := min (inXB.idxOf (ends.getD 3 0)) (inXB.idxOf (ends.getD 15 0)) with hi3_def
  wr_set i4 := max (inYA.idxOf (ends.getD 2 0)) (inYA.idxOf (ends.getD 10 0)) with hi4_def
  wr_set i5 := min (inYA.idxOf (ends.getD 5 0)) (inYA.idxOf (ends.getD 9 0)) with hi5_def
  wr_set i6 := max (inYB.idxOf (ends.getD 4 0)) (inYB.idxOf (ends.getD 14 0)) with hi6_def
  wr_set i7 := min (inYB.idxOf (ends.getD 7 0)) (inYB.idxOf (ends.getD 13 0)) with hi7_def
  have hIdxsEq : lhHostIdxs ⟨inXA, inXB, inYA, inYB, ends⟩ = [i0, i1, i2, i3, i4, i5, i6, i7] := rfl
  have hCornsEq : lhHostCorners ⟨inXA, inXB, inYA, inYB, ends⟩ =
      [inXA.getD i0 0, inXA.getD i1 0, inXB.getD i2 0, inXB.getD i3 0,
       inYA.getD i4 0, inYA.getD i5 0, inYB.getD i6 0, inYB.getD i7 0] := rfl
  clear_value i0 i1 i2 i3 i4 i5 i6 i7
  have h0' : max (inXA.idxOf (ends.getD 6 0)) (inXA.idxOf (ends.getD 8 0)) < inXA.length := hi0_def ▸ h0
  have h1' : min (inXA.idxOf (ends.getD 1 0)) (inXA.idxOf (ends.getD 11 0)) < inXA.length := hi1_def ▸ h1
  have h2' : max (inXB.idxOf (ends.getD 0 0)) (inXB.idxOf (ends.getD 12 0)) < inXB.length := hi2_def ▸ h2
  have h3' : min (inXB.idxOf (ends.getD 3 0)) (inXB.idxOf (ends.getD 15 0)) < inXB.length := hi3_def ▸ h3
  have h4' : max (inYA.idxOf (ends.getD 2 0)) (inYA.idxOf (ends.getD 10 0)) < inYA.length := hi4_def ▸ h4
  have h5' : min (inYA.idxOf (ends.getD 5 0)) (inYA.idxOf (ends.getD 9 0)) < inYA.length := hi5_def ▸ h5
  have h6' : max (inYB.idxOf (ends.getD 4 0)) (inYB.idxOf (ends.getD 14 0)) < inYB.length := hi6_def ▸ h6
  have h7' : min (inYB.idxOf (ends.getD 7 0)) (inYB.idxOf (ends.getD 13 0)) < inYB.length := hi7_def ▸ h7
  sep_apply (show Assn.free pPair 2 = Assn.list pPair [0, 0] from rfl)
  sep_apply (show Assn.free pIdxs 8 = Assn.list pIdxs ([] ++ List.replicate 8 0) from rfl)
  sep_apply (show Assn.free pCorners 8 = Assn.list pCorners ([] ++ List.replicate 8 0) from rfl)
  sep_step; rw [heGet 6 (by wr_omega)]
  sep_step; rw [heGet 8 (by wr_omega)]
  sep_step; rw [heGet 1 (by wr_omega)]
  sep_step; rw [heGet 11 (by wr_omega)]
  sep_step from ⟨inXA, ends.getD 6 0, ends.getD 8 0, ends.getD 1 0, ends.getD 11 0,
    [0, 0], [], 8, [], 8⟩
  rw [← hi0_def, ← hi1_def]
  sep_step; rw [heGet 0 (by wr_omega)]
  sep_step; rw [heGet 12 (by wr_omega)]
  sep_step; rw [heGet 3 (by wr_omega)]
  sep_step; rw [heGet 15 (by wr_omega)]
  sep_step from ⟨inXB, ends.getD 0 0, ends.getD 12 0, ends.getD 3 0, ends.getD 15 0,
    [i0, i1], [i0, i1], 6, [inXA.getD i0 0, inXA.getD i1 0], 6⟩
  rw [← hi2_def, ← hi3_def]
  sep_step; rw [heGet 2 (by wr_omega)]
  sep_step; rw [heGet 10 (by wr_omega)]
  sep_step; rw [heGet 5 (by wr_omega)]
  sep_step; rw [heGet 9 (by wr_omega)]
  sep_step from ⟨inYA, ends.getD 2 0, ends.getD 10 0, ends.getD 5 0, ends.getD 9 0,
    [i2, i3], [i0, i1] ++ [i2, i3], 4,
    [inXA.getD i0 0, inXA.getD i1 0] ++ [inXB.getD i2 0, inXB.getD i3 0], 4⟩
  rw [← hi4_def, ← hi5_def]
  sep_step; rw [heGet 4 (by wr_omega)]
  sep_step; rw [heGet 14 (by wr_omega)]
  sep_step; rw [heGet 7 (by wr_omega)]
  sep_step; rw [heGet 13 (by wr_omega)]
  sep_step from ⟨inYB, ends.getD 4 0, ends.getD 14 0, ends.getD 7 0, ends.getD 13 0,
    [i4, i5], ([i0, i1] ++ [i2, i3]) ++ [i4, i5], 2,
    ([inXA.getD i0 0, inXA.getD i1 0] ++ [inXB.getD i2 0, inXB.getD i3 0]) ++
      [inYA.getD i4 0, inYA.getD i5 0], 2⟩
  rw [← hi6_def, ← hi7_def]
  simp only [Nat.sub_self, List.replicate_zero, List.append_nil, List.cons_append, List.nil_append]
  rw [← hIdxsEq, ← hCornsEq]
  dsimp only [lhHostCornerPairCost]
  sep_run

/-! ## 4. `lhHostFlags`: paste flags `[xA, xRA, xRB, xN]` of `letterHandleHostDet` -/

@[expose] public section

/-- Input of `lhHostFlags`: the two X boundaries, chord starts `w4Start, sa1Start, sb1Start`,
corners `c0, c1, c2, c4`, the CSR edge lists (for edge 8 = `side XbA c1 SA2 YbA c4`), and the four
peeled maps with their boundary flags. -/
structure LhHostFlagsInput where
  XbA : List ℕ
  XbB : List ℕ
  w4Start : ℕ
  sa1Start : ℕ
  sb1Start : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c4 : ℕ
  sR1 : List ℕ
  edgesFlat : List ℕ
  edgesOffs : List ℕ
  farA : NodeMap
  capA : ℕ
  farA_bdry : Fin farA.F
  farRA : NodeMap
  capRA : ℕ
  farRA_bdry : Fin farRA.F
  farRB : NodeMap
  capRB : ℕ
  farRB_bdry : Fin farRB.F
  nearM : NodeMap
  capN : ℕ
  fOut_near : Fin nearM.F

/-- Write `[xA, xRA, xRB, xN]` of `letterHandleHostDet` to `pFlags[0..3]` and return `0`. -/
wram_def lhHostFlags (segLenP facePowP alignFlagP : ℕ)
    (pXbA, lenXbA, pXbB, lenXbB, w4S, sa1S, sb1S, c0, c1, c2, c4, pFlat, pOffs,
     pAT0, pAT1, bdryA, pRAT0, pRAT1, bdryRA, pRBT0, pRBT1, bdryRB,
     pNT0, pNT1, pNLb, nearF, fOutNear, pFlags) {
  rA := segLenP(pXbA, lenXbA, w4S, c0)
  xA := facePowP(pAT0, pAT1, bdryA, rA)
  rRA := segLenP(pXbA, lenXbA, sa1S, c0)
  xRA := facePowP(pRAT0, pRAT1, bdryRA, rRA)
  rRB := segLenP(pXbB, lenXbB, sb1S, c2)
  xRB := facePowP(pRBT0, pRBT1, bdryRB, rRB)
  o8 := mem[pOffs + 8]
  o9 := mem[pOffs + 9]
  if o8 == o9 {
    nextN := c4
  } else {
    nextN := mem[pFlat + o8]
  }
  xN := alignFlagP(pNT0, pNT1, pNLb, nearF, fOutNear, c1, nextN)
  mem[pFlags + 0] := xA
  mem[pFlags + 1] := xRA
  mem[pFlags + 2] := xRB
  mem[pFlags + 3] := xN
  return 0
}

/-- Specification of `lhHostFlags`: writes `[xA, xRA, xRB, xN]` to `pFlags`. -/
def lhHostFlagsSpec (w : ℕ) : Spec LhHostFlagsInput where
  pre := fun x args =>
    ⨆ (pXbA : ℕ) (pXbB : ℕ) (pFlat : ℕ) (pOffs : ℕ)
      (pAT0 : ℕ) (pAT1 : ℕ) (pRAT0 : ℕ) (pRAT1 : ℕ) (pRBT0 : ℕ) (pRBT1 : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNLb : ℕ) (pFlags : ℕ),
      ⌜args = [pXbA, x.XbA.length, pXbB, x.XbB.length, x.w4Start, x.sa1Start, x.sb1Start,
          x.c0, x.c1, x.c2, x.c4, pFlat, pOffs,
          pAT0, pAT1, x.farA_bdry.1, pRAT0, pRAT1, x.farRA_bdry.1,
          pRBT0, pRBT1, x.farRB_bdry.1, pNT0, pNT1, pNLb, x.nearM.F, x.fOut_near.1, pFlags] ∧
        x.XbA.idxOf x.w4Start < x.XbA.length ∧ x.XbA.idxOf x.sa1Start < x.XbA.length ∧
        x.XbA.idxOf x.c0 < x.XbA.length ∧
        x.XbB.idxOf x.sb1Start < x.XbB.length ∧ x.XbB.idxOf x.c2 < x.XbB.length ∧
        x.edgesOffs.length = 13 ∧
        (x.edgesFlat.drop (x.edgesOffs.getD 8 0)).take
          (x.edgesOffs.getD 9 0 - x.edgesOffs.getD 8 0) = x.sR1 ∧
        x.edgesOffs.getD 8 0 ≤ x.edgesOffs.getD 9 0 ∧
        x.edgesOffs.getD 9 0 ≤ x.edgesFlat.length ∧
        x.farA.F ≤ x.capA ∧ x.farRA.F ≤ x.capRA ∧ x.farRB.F ≤ x.capRB ∧ x.nearM.F ≤ x.capN ∧
        pXbA + x.XbA.length < 2 ^ w ∧ pXbB + x.XbB.length < 2 ^ w ∧
        pFlat + x.edgesFlat.length < 2 ^ w ∧ pOffs + 13 < 2 ^ w ∧
        pAT0 + x.capA < 2 ^ w ∧ pAT1 + x.capA < 2 ^ w ∧
        pRAT0 + x.capRA < 2 ^ w ∧ pRAT1 + x.capRA < 2 ^ w ∧
        pRBT0 + x.capRB < 2 ^ w ∧ pRBT1 + x.capRB < 2 ^ w ∧
        pNT0 + x.capN < 2 ^ w ∧ pNT1 + x.capN < 2 ^ w ∧ pNLb + x.capN < 2 ^ w ∧
        pFlags + 4 < 2 ^ w ∧
        x.w4Start < 2 ^ w ∧ x.sa1Start < 2 ^ w ∧ x.sb1Start < 2 ^ w ∧
        x.c0 < 2 ^ w ∧ x.c1 + 1 < 2 ^ w ∧ x.c2 < 2 ^ w ∧ x.c4 + 1 < 2 ^ w ∧
        ((x.sR1 ++ [x.c4]).headD 0) + 1 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
      Assn.list pXbA x.XbA * Assn.list pXbB x.XbB *
      Assn.list pFlat x.edgesFlat * Assn.list pOffs x.edgesOffs *
      Assn.list pAT0 (tab x.capA x.farA.t0N) * Assn.list pAT1 (tab x.capA x.farA.t1N) *
      Assn.list pRAT0 (tab x.capRA x.farRA.t0N) * Assn.list pRAT1 (tab x.capRA x.farRA.t1N) *
      Assn.list pRBT0 (tab x.capRB x.farRB.t0N) * Assn.list pRBT1 (tab x.capRB x.farRB.t1N) *
      Assn.list pNT0 (tab x.capN x.nearM.t0N) * Assn.list pNT1 (tab x.capN x.nearM.t1N) *
      Assn.list pNLb (tab x.capN x.nearM.labN) * Assn.free pFlags 4
  post := fun x args ret =>
    let rA := (letterSeg x.XbA x.w4Start x.c0).length
    let rRA := (letterSeg x.XbA x.sa1Start x.c0).length
    let rRB := (letterSeg x.XbB x.sb1Start x.c2).length
    let xA := (x.farA.faceStep^[rA] x.farA_bdry).1
    let xRA := (x.farRA.faceStep^[rRA] x.farRA_bdry).1
    let xRB := (x.farRB.faceStep^[rRB] x.farRB_bdry).1
    let xN := lcAlignFlag x.nearM x.fOut_near x.c1 ((x.sR1 ++ [x.c4]).headD 0)
    ⨆ (pXbA : ℕ) (pXbB : ℕ) (pFlat : ℕ) (pOffs : ℕ)
      (pAT0 : ℕ) (pAT1 : ℕ) (pRAT0 : ℕ) (pRAT1 : ℕ) (pRBT0 : ℕ) (pRBT1 : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNLb : ℕ) (pFlags : ℕ),
      ⌜args = [pXbA, x.XbA.length, pXbB, x.XbB.length, x.w4Start, x.sa1Start, x.sb1Start,
          x.c0, x.c1, x.c2, x.c4, pFlat, pOffs,
          pAT0, pAT1, x.farA_bdry.1, pRAT0, pRAT1, x.farRA_bdry.1,
          pRBT0, pRBT1, x.farRB_bdry.1, pNT0, pNT1, pNLb, x.nearM.F, x.fOut_near.1, pFlags] ∧
        ret = 0⌝ *
      Assn.list pXbA x.XbA * Assn.list pXbB x.XbB *
      Assn.list pFlat x.edgesFlat * Assn.list pOffs x.edgesOffs *
      Assn.list pAT0 (tab x.capA x.farA.t0N) * Assn.list pAT1 (tab x.capA x.farA.t1N) *
      Assn.list pRAT0 (tab x.capRA x.farRA.t0N) * Assn.list pRAT1 (tab x.capRA x.farRA.t1N) *
      Assn.list pRBT0 (tab x.capRB x.farRB.t0N) * Assn.list pRBT1 (tab x.capRB x.farRB.t1N) *
      Assn.list pNT0 (tab x.capN x.nearM.t0N) * Assn.list pNT1 (tab x.capN x.nearM.t1N) *
      Assn.list pNLb (tab x.capN x.nearM.labN) * Assn.list pFlags [xA, xRA, xRB, xN]

/-- Cost of `lhHostFlags`: `O(|XbA| + |XbB| + nearM.F + 1)`. -/
def lhHostFlagsCost (lenXbA lenXbB nearF : ℕ) : ℕ :=
  650 * lenXbA + 350 * lenXbB + 170 * nearF + 640

end

set_option maxHeartbeats 1200000 in
public theorem lhHostFlags_meets {w : ℕ} {p : Program} {fn segLenP facePowP alignFlagP : ℕ}
    (hp : p.procs[fn]? = some (lhHostFlags segLenP facePowP alignFlagP))
    (hsl : Meets w p segLenP ((lcBankSegLenSpec w).withCost fun x _ => lcBankSegLenCost x.1.length))
    (hfp : Meets w p facePowP ((lcFaceStepPowSpec w).withCost fun x _ => lcFaceStepPowCost x.2.2.2))
    (haf : Meets w p alignFlagP ((lcAlignFlagProcSpec w).withCost fun x _ =>
      lcAlignFlagProcCost x.1.F)) :
    Meets w p fn ((lhHostFlagsSpec w).withCost fun x _ =>
      lhHostFlagsCost x.XbA.length x.XbB.length x.nearM.F) := by
  sep_enter x with hw4 hsa1 hc0 hsb1 hc2 hoL hsR1 ho89 ho9F hcA hcRA hcRB hcN hpXbA hpXbB hpFl
    hpOf hpA0 hpA1 hpRA0 hpRA1 hpRB0 hpRB1 hpN0 hpN1 hpNL hpF hw4W hsa1W hsb1W hc0W hc1W hc2W
    hc4W hnxW hw9
  rcases x with ⟨XbA, XbB, w4S, sa1S, sb1S, c0, c1, c2, c4, sR1, edgesFlat, edgesOffs,
    farA, capA, farA_bdry, farRA, capRA, farRA_bdry, farRB, capRB, farRB_bdry,
    nearM, capN, fOut_near⟩
  dsimp only [lhHostFlagsCost] at *
  have hrAL : (lcBankSeg XbA w4S c0).length ≤ XbA.length := lcBankSeg_length_le _ _ _
  have hrRAL : (lcBankSeg XbA sa1S c0).length ≤ XbA.length := lcBankSeg_length_le _ _ _
  have hrRBL : (lcBankSeg XbB sb1S c2).length ≤ XbB.length := lcBankSeg_length_le _ _ _
  sep_apply (show Assn.free pFlags 4 = Assn.list pFlags [0, 0, 0, 0] from rfl)
  sep_step from (XbA, w4S, c0)
  sep_step from ⟨farA, capA, farA_bdry, (lcBankSeg XbA w4S c0).length⟩
  subst hxA
  sep_step from (XbA, sa1S, c0)
  sep_step from ⟨farRA, capRA, farRA_bdry, (lcBankSeg XbA sa1S c0).length⟩
  subst hxRA
  sep_step from (XbB, sb1S, c2)
  sep_step from ⟨farRB, capRB, farRB_bdry, (lcBankSeg XbB sb1S c2).length⟩
  subst hxRB
  have ho8g : edgesOffs[8]'(by wr_omega) = edgesOffs.getD 8 0 :=
    (List.getD_eq_getElem edgesOffs 0 (by wr_omega)).symm
  have ho9g : edgesOffs[9]'(by wr_omega) = edgesOffs.getD 9 0 :=
    (List.getD_eq_getElem edgesOffs 0 (by wr_omega)).symm
  sep_step
  sep_step
  sep_step
  · have hdiff0 : edgesOffs.getD 9 0 - edgesOffs.getD 8 0 = 0 := by rw [← ho8g, ← ho9g]; wr_omega
    have hsRnil : sR1 = [] := by rw [← hsR1, hdiff0]; rfl
    have hhd : c4 = (sR1 ++ [c4]).headD 0 := by rw [hsRnil]; rfl
    sep_step
    sep_step from ⟨nearM, capN, fOut_near, c1, (sR1 ++ [c4]).headD 0⟩
    subst hxN
    sep_step; sep_step; sep_step; sep_step
    dsimp only [List.set, lcBankSegLenCost, lcFaceStepPowCost, lcAlignFlagProcCost]
    sep_run
  · have hlt : edgesOffs.getD 8 0 < edgesOffs.getD 9 0 := by rw [← ho8g, ← ho9g]; wr_omega
    have hhd : edgesFlat[edgesOffs.getD 8 0]'(by wr_omega) = (sR1 ++ [c4]).headD 0 := by
      have hsRpos : 0 < sR1.length := by rw [← hsR1, List.length_take, List.length_drop]; wr_omega
      have h0 : sR1[0]'hsRpos = edgesFlat[edgesOffs.getD 8 0]'(by wr_omega) := by
        have := congrArg (fun l => l.getD 0 0) hsR1
        have htkpos : 0 < ((edgesFlat.drop (edgesOffs.getD 8 0)).take
            (edgesOffs.getD 9 0 - edgesOffs.getD 8 0)).length := by
          rw [List.length_take, List.length_drop]; wr_omega
        rw [List.getD_eq_getElem sR1 0 hsRpos, List.getD_eq_getElem _ 0 htkpos,
          List.getElem_take, List.getElem_drop] at this
        simp only [Nat.add_zero] at this
        exact this.symm
      rw [← h0]
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hsRpos) with ⟨a, as, hs⟩
      simp [hs]
    sep_step
    have hnx : nextN = (sR1 ++ [c4]).headD 0 := by
      rw [hnextN]; convert hhd using 2
    sep_step from ⟨nearM, capN, fOut_near, c1, (sR1 ++ [c4]).headD 0⟩
    subst hxN
    sep_step; sep_step; sep_step; sep_step
    dsimp only [List.set, lcBankSegLenCost, lcFaceStepPowCost, lcAlignFlagProcCost]
    sep_run

end MinorDecomp
