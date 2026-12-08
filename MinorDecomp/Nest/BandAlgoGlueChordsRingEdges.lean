/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsRing
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces: Cycle-4 CSR Edge Lists

Second half of `lcCrossRing4Lists` (`letterCrossSphereDet`):

1. `lcCopy4SimpleEdges` / `lcCopy4SimpleEdges_meets`: writes the first 4 edge interiors
   `[inG1, inL, inG2.reverse, inR.reverse]` into `pFlat` and offsets `0..4` into `pOffs5`
   using 4 `lcCopyRevSlice` calls.
2. `lcCopy4Spokes` / `lcCopy4Spokes_meets`: writes the last 4 spoke interiors (edges 8–11)
   into `pFlat` starting at `pos` and offsets `9..12` into `pOffs4` using 4 `lcCopySlice` calls.
3. `lcRing4Edges` / `lcRing4Edges_meets`: composes `lcCopy4SimpleEdges`, 4 calls to
   `lcCopySlice3` (for edges 4–7), and `lcCopy4Spokes` (6 calls total) to write
   `csrListOffs (lcCrossRing4Edges x)` and `(lcCrossRing4Edges x).flatten`.
4. `lcCrossRing4Lists` / `lcCrossRing4Lists_meets`: composes `lcRing4FindIdx`,
   `lcRing4MinMaxCorners`, and `lcRing4Edges` (3 calls total).
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

/-! ## 1. `lcCopy4SimpleEdges` -/

@[expose] public section

/-- Input of `lcCopy4SimpleEdges`. -/
structure Copy4SimpleInput where
  inG1 : List ℕ
  inL : List ℕ
  inG2 : List ℕ
  inR : List ℕ
  cap : ℕ

/-- Write `[inG1, inL, inG2.reverse, inR.reverse]` into `pFlat` and their 5 cumulative offsets
into `pOffs5`, returning the total length copied. -/
wram_def lcCopy4SimpleEdges (copyRev : ℕ)
    (pG1, lenG1, pL, lenL, pG2, lenG2, pR, lenR, pOffs5, pFlat) {
  mem[pOffs5 + 0] := 0
  r0 := copyRev(pG1, 0, lenG1, pFlat, 0, 0)
  p1 := lenG1
  mem[pOffs5 + 1] := p1
  r1 := copyRev(pL, 0, lenL, pFlat, p1, 0)
  p2 := p1 + lenL
  mem[pOffs5 + 2] := p2
  r2 := copyRev(pG2, 0, lenG2, pFlat, p2, 1)
  p3 := p2 + lenG2
  mem[pOffs5 + 3] := p3
  r3 := copyRev(pR, 0, lenR, pFlat, p3, 1)
  p4 := p3 + lenR
  mem[pOffs5 + 4] := p4
  return p4
}

/-- Specification of `lcCopy4SimpleEdges`. -/
def lcCopy4SimpleEdgesSpec (w : ℕ) : Spec Copy4SimpleInput where
  pre := fun x args =>
    ⨆ (pG1 : ℕ) (pL : ℕ) (pG2 : ℕ) (pR : ℕ) (pOffs5 : ℕ) (pFlat : ℕ),
      ⌜args = [pG1, x.inG1.length, pL, x.inL.length, pG2, x.inG2.length, pR, x.inR.length,
          pOffs5, pFlat] ∧
        x.inG1.length + x.inL.length + x.inG2.length + x.inR.length ≤ x.cap ∧
        pG1 + x.inG1.length < 2 ^ w ∧ pL + x.inL.length < 2 ^ w ∧
        pG2 + x.inG2.length < 2 ^ w ∧ pR + x.inR.length < 2 ^ w ∧
        pOffs5 + 5 < 2 ^ w ∧ pFlat + x.cap < 2 ^ w ∧ 5 < 2 ^ w⌝ *
      Assn.list pG1 x.inG1 * Assn.list pL x.inL * Assn.list pG2 x.inG2 * Assn.list pR x.inR *
      Assn.free pOffs5 5 * Assn.free pFlat x.cap
  post := fun x args ret =>
    ⨆ (pG1 : ℕ) (pL : ℕ) (pG2 : ℕ) (pR : ℕ) (pOffs5 : ℕ) (pFlat : ℕ),
      let out := x.inG1 ++ x.inL ++ x.inG2.reverse ++ x.inR.reverse
      ⌜args = [pG1, x.inG1.length, pL, x.inL.length, pG2, x.inG2.length, pR, x.inR.length,
          pOffs5, pFlat] ∧ ret = out.length⌝ *
      Assn.list pG1 x.inG1 * Assn.list pL x.inL * Assn.list pG2 x.inG2 * Assn.list pR x.inR *
      Assn.list pOffs5 [0, x.inG1.length, x.inG1.length + x.inL.length,
        x.inG1.length + x.inL.length + x.inG2.length,
        x.inG1.length + x.inL.length + x.inG2.length + x.inR.length] *
      Assn.list pFlat (out ++ List.replicate (x.cap - out.length) 0)

/-- Cost of `lcCopy4SimpleEdges`: `O(|inG1| + |inL| + |inG2| + |inR| + 1)`. -/
def lcCopy4SimpleEdgesCost (x : Copy4SimpleInput) : ℕ :=
  60 * (x.inG1.length + x.inL.length + x.inG2.length + x.inR.length) + 280

end

private lemma list_set5_eq (a b c d e : ℕ) :
    (((((List.replicate 5 0).set 0 a).set 1 b).set 2 c).set 3 d).set 4 e = [a, b, c, d, e] := rfl

private lemma list_set4_eq' (a b c d : ℕ) :
    ((((List.replicate 4 0).set 0 a).set 1 b).set 2 c).set 3 d = [a, b, c, d] := rfl

set_option maxHeartbeats 1500000 in
public theorem lcCopy4SimpleEdges_meets {w : ℕ} {p : Program} {fn copyRev : ℕ}
    (hp : p.procs[fn]? = some (lcCopy4SimpleEdges copyRev))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lcCopy4SimpleEdgesSpec w).withCost fun x _ => lcCopy4SimpleEdgesCost x) := by
  sep_enter x with hcap hpG1 hpL hpG2 hpR hpO5 hpFl hw5
  rcases x with ⟨inG1, inL, inG2, inR, cap⟩
  dsimp only [lcCopy4SimpleEdgesCost] at *
  have hrep : (List.replicate cap 0).length = cap := List.length_replicate
  sep_apply (show Assn.free pOffs5 5 = Assn.list pOffs5 (List.replicate 5 0) by simp [Assn.free])
  sep_apply (show Assn.free pFlat cap = Assn.list pFlat (List.replicate cap 0) by simp [Assn.free])
  sep_step
  sep_step from (⟨inG1, 0, inG1.length, List.replicate cap 0, 0, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, List.drop_zero, List.take_length]
  rw [glue_list_patch_zero inG1 inG1.length cap rfl]
  sep_step; sep_step
  have hd1 : (inG1 ++ List.replicate (cap - inG1.length) 0).length = cap := by simp; wr_omega
  sep_step from (⟨inL, 0, inL.length, inG1 ++ List.replicate (cap - inG1.length) 0,
    inG1.length, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, List.drop_zero, List.take_length]
  rw [glue_list_patch_prefix inG1 inL inG1.length inL.length _ rfl rfl]
  sep_step; subst hp2; sep_step
  have hl2 : (inG1 ++ inL).length = inG1.length + inL.length := List.length_append
  have hd2 : ((inG1 ++ inL) ++ List.replicate (cap - inG1.length - inL.length) 0).length = cap := by
    simp; wr_omega
  sep_step from (⟨inG2, 0, inG2.length,
    (inG1 ++ inL) ++ List.replicate (cap - inG1.length - inL.length) 0,
    inG1.length + inL.length, 1⟩ : CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, List.drop_zero, List.take_length]
  rw [glue_list_patch_prefix (inG1 ++ inL) inG2.reverse (inG1.length + inL.length) inG2.length _
    hl2 (by simp)]
  sep_step; subst hp3; sep_step
  have hl3 : (inG1 ++ inL ++ inG2.reverse).length = inG1.length + inL.length + inG2.length := by
    simp; wr_omega
  have hd3 : ((inG1 ++ inL ++ inG2.reverse) ++
      List.replicate (cap - inG1.length - inL.length - inG2.length) 0).length = cap := by
    simp; wr_omega
  sep_step from (⟨inR, 0, inR.length,
    (inG1 ++ inL ++ inG2.reverse) ++ List.replicate (cap - inG1.length - inL.length - inG2.length) 0,
    inG1.length + inL.length + inG2.length, 1⟩ : CopyRevSliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, List.drop_zero, List.take_length]
  rw [glue_list_patch_prefix (inG1 ++ inL ++ inG2.reverse) inR.reverse
    (inG1.length + inL.length + inG2.length) inR.length _ hl3 (by simp)]
  sep_step; subst hp4; sep_step
  rw [list_set5_eq, show cap - inG1.length - inL.length - inG2.length - inR.length =
    cap - (inG1 ++ inL ++ inG2.reverse ++ inR.reverse).length by simp; wr_omega]
  dsimp only [lcCopyRevSliceCost]
  sep_run

/-! ## 2. `lcCopy4Spokes` -/

@[expose] public section

/-- Input of `lcCopy4Spokes`: the 4 spoke edge interiors (edges 8–11 of `lcCrossRing4Edges`). -/
structure Copy4SpokesInput where
  Xb : List ℕ
  Yb : List ℕ
  b0p : ℕ
  b1p : ℕ
  b2p : ℕ
  b3p : ℕ
  pref : List ℕ
  cap : ℕ

/-- Write edges 8–11 into `pFlat` starting at `pos` and their 4 end offsets into `pOffs4`,
returning the final offset. -/
wram_def lcCopy4Spokes (copySlice : ℕ)
    (pXb, lenXb, pYb, lenYb, b0p, b1p, b2p, b3p, pOffs4, pFlat, pos) {
  d8 := copySlice(pXb, b0p + 1, lenXb - 1, pFlat, pos, 1)
  p9 := pos + d8
  mem[pOffs4 + 0] := p9
  d9 := copySlice(pYb, 1, b1p, pFlat, p9, 0)
  p10 := p9 + d9
  mem[pOffs4 + 1] := p10
  d10 := copySlice(pXb, 1, b2p, pFlat, p10, 0)
  p11 := p10 + d10
  mem[pOffs4 + 2] := p11
  d11 := copySlice(pYb, b3p + 1, lenYb - 1, pFlat, p11, 1)
  p12 := p11 + d11
  mem[pOffs4 + 3] := p12
  return p12
}

/-- Specification of `lcCopy4Spokes`. -/
def lcCopy4SpokesSpec (w : ℕ) : Spec Copy4SpokesInput where
  pre := fun x args =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pOffs4 : ℕ) (pFlat : ℕ),
      let e8 := (lcSlice x.Xb (x.b0p + 1) (x.Xb.length - 1)).reverse
      let e9 := lcSlice x.Yb 1 x.b1p
      let e10 := lcSlice x.Xb 1 x.b2p
      let e11 := (lcSlice x.Yb (x.b3p + 1) (x.Yb.length - 1)).reverse
      ⌜args = [pXb, x.Xb.length, pYb, x.Yb.length, x.b0p, x.b1p, x.b2p, x.b3p,
          pOffs4, pFlat, x.pref.length] ∧
        2 ≤ x.Xb.length ∧ 2 ≤ x.Yb.length ∧
        x.b0p < x.Xb.length ∧ x.b1p < x.Yb.length ∧ x.b2p < x.Xb.length ∧ x.b3p < x.Yb.length ∧
        x.pref.length + e8.length + e9.length + e10.length + e11.length ≤ x.cap ∧
        pXb + x.Xb.length < 2 ^ w ∧ pYb + x.Yb.length < 2 ^ w ∧
        pOffs4 + 4 < 2 ^ w ∧ pFlat + x.cap < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.free pOffs4 4 * Assn.list pFlat (x.pref ++ List.replicate (x.cap - x.pref.length) 0)
  post := fun x args ret =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pOffs4 : ℕ) (pFlat : ℕ),
      let e8 := (lcSlice x.Xb (x.b0p + 1) (x.Xb.length - 1)).reverse
      let e9 := lcSlice x.Yb 1 x.b1p
      let e10 := lcSlice x.Xb 1 x.b2p
      let e11 := (lcSlice x.Yb (x.b3p + 1) (x.Yb.length - 1)).reverse
      let out := x.pref ++ e8 ++ e9 ++ e10 ++ e11
      ⌜args = [pXb, x.Xb.length, pYb, x.Yb.length, x.b0p, x.b1p, x.b2p, x.b3p,
          pOffs4, pFlat, x.pref.length] ∧ ret = out.length⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.list pOffs4 [x.pref.length + e8.length,
        x.pref.length + e8.length + e9.length,
        x.pref.length + e8.length + e9.length + e10.length,
        x.pref.length + e8.length + e9.length + e10.length + e11.length] *
      Assn.list pFlat (out ++ List.replicate (x.cap - out.length) 0)

/-- Cost of `lcCopy4Spokes`: `O(|Xb| + |Yb| + 1)`. -/
def lcCopy4SpokesCost (x : Copy4SpokesInput) : ℕ :=
  120 * (x.Xb.length + x.Yb.length) + 400

end

set_option maxHeartbeats 1500000 in
public theorem lcCopy4Spokes_meets {w : ℕ} {p : Program} {fn copySlice : ℕ}
    (hp : p.procs[fn]? = some (lcCopy4Spokes copySlice))
    (hcs : Meets w p copySlice ((lcCopySliceSpec w).withCost fun x _ => lcCopySliceCost x.lo x.hi)) :
    Meets w p fn ((lcCopy4SpokesSpec w).withCost fun x _ => lcCopy4SpokesCost x) := by
  sep_enter x with hXb2 hYb2 hb0 hb1 hb2 hb3 hcap hpXb hpYb hpO4 hpFl hw4
  rcases x with ⟨Xb, Yb, b0p, b1p, b2p, b3p, pref, cap⟩
  dsimp only [lcCopy4SpokesCost] at *
  wr_set e8 := (lcSlice Xb (b0p + 1) (Xb.length - 1)).reverse with he8
  wr_set e9 := lcSlice Yb 1 b1p with he9
  wr_set e10 := lcSlice Xb 1 b2p with he10
  wr_set e11 := (lcSlice Yb (b3p + 1) (Yb.length - 1)).reverse with he11
  have he8L : e8.length = (Xb.length - 1) - (b0p + 1) := by
    simp only [e8, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have he9L : e9.length = b1p - 1 := lcSlice_length (by wr_omega) (by wr_omega)
  have he10L : e10.length = b2p - 1 := lcSlice_length (by wr_omega) (by wr_omega)
  have he11L : e11.length = (Yb.length - 1) - (b3p + 1) := by
    simp only [e11, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  sep_apply (show Assn.free pOffs4 4 = Assn.list pOffs4 (List.replicate 4 0) by simp [Assn.free])
  have hd0 : (pref ++ List.replicate (cap - pref.length) 0).length = cap := by simp; wr_omega
  -- Edge 8
  sep_step from (⟨Xb, b0p + 1, Xb.length - 1, pref ++ List.replicate (cap - pref.length) 0,
    pref.length, 1⟩ : LcCopySliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, ← he8]
  rw [glue_list_patch_prefix pref e8 pref.length _ _ rfl he8L]
  sep_step
  have hp9' : p9 = pref.length + e8.length := by rw [hp9, hd8, he8L]
  subst hp9'; sep_step
  have hl1 : (pref ++ e8).length = pref.length + e8.length := List.length_append
  have hd1 : ((pref ++ e8) ++ List.replicate (cap - pref.length - (Xb.length - 1 - (b0p + 1))) 0).length = cap := by
    simp [he8L]; wr_omega
  -- Edge 9
  sep_step from (⟨Yb, 1, b1p,
    (pref ++ e8) ++ List.replicate (cap - pref.length - (Xb.length - 1 - (b0p + 1))) 0,
    pref.length + e8.length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte, ← he9]
  rw [glue_list_patch_prefix (pref ++ e8) e9 (pref.length + e8.length) (b1p - 1) _ hl1 he9L]
  sep_step
  have hp10' : p10 = pref.length + e8.length + e9.length := by rw [hp10, he9L]
  subst hp10'; sep_step
  have hl2 : (pref ++ e8 ++ e9).length = pref.length + e8.length + e9.length := by simp; wr_omega
  have hd2 : ((pref ++ e8 ++ e9) ++
      List.replicate (cap - pref.length - (Xb.length - 1 - (b0p + 1)) - (b1p - 1)) 0).length = cap := by
    simp [he8L, he9L]; wr_omega
  -- Edge 10
  sep_step from (⟨Xb, 1, b2p,
    (pref ++ e8 ++ e9) ++ List.replicate (cap - pref.length - (Xb.length - 1 - (b0p + 1)) - (b1p - 1)) 0,
    pref.length + e8.length + e9.length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte, ← he10]
  rw [glue_list_patch_prefix (pref ++ e8 ++ e9) e10 (pref.length + e8.length + e9.length)
    (b2p - 1) _ hl2 he10L]
  sep_step
  have hp11' : p11 = pref.length + e8.length + e9.length + e10.length := by rw [hp11, he10L]
  subst hp11'; sep_step
  have hl3 : (pref ++ e8 ++ e9 ++ e10).length = pref.length + e8.length + e9.length + e10.length := by
    simp; wr_omega
  have hd3 : ((pref ++ e8 ++ e9 ++ e10) ++
      List.replicate (cap - pref.length - (Xb.length - 1 - (b0p + 1)) - (b1p - 1) - (b2p - 1)) 0).length = cap := by
    simp [he8L, he9L, he10L]; wr_omega
  -- Edge 11
  sep_step from (⟨Yb, b3p + 1, Yb.length - 1,
    (pref ++ e8 ++ e9 ++ e10) ++
      List.replicate (cap - pref.length - (Xb.length - 1 - (b0p + 1)) - (b1p - 1) - (b2p - 1)) 0,
    pref.length + e8.length + e9.length + e10.length, 1⟩ : LcCopySliceInput)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, ← he11]
  rw [glue_list_patch_prefix (pref ++ e8 ++ e9 ++ e10) e11
    (pref.length + e8.length + e9.length + e10.length) _ _ hl3 he11L]
  sep_step
  have hp12' : p12 = pref.length + e8.length + e9.length + e10.length + e11.length := by
    rw [hp12, hd11, he11L]
  subst hp12'; sep_step
  rw [list_set4_eq',
    show cap - pref.length - (Xb.length - 1 - (b0p + 1)) - (b1p - 1) - (b2p - 1) -
        (Yb.length - 1 - (b3p + 1)) =
      cap - (pref ++ e8 ++ e9 ++ e10 ++ e11).length by simp [he8L, he9L, he10L, he11L]; wr_omega]
  dsimp only [lcCopySliceCost]
  sep_run
  · simp only [← he8, ← he9, ← he10, ← he11, List.length_append]

/-! ## 3. `lcRing4Edges` and `lcCrossRing4Lists` -/

@[expose] public section

/-- Build `csrListOffs (lcCrossRing4Edges x)` in `pOffs` (13 words) and
`(lcCrossRing4Edges x).flatten` in `pFlat` from the precomputed index arrays `pIdx8` and `pB4`
(6 sub-calls total). Returns `(lcCrossRing4Edges x).flatten.length`. -/
wram_def lcRing4Edges (copy4Simple copySlice3 copy4Spokes : ℕ)
    (pXb, lenXb, pYb, lenYb, pInG1, lenG1, pInG2, lenG2, pInR, lenR, pInL, lenL,
     pW1, lenW1, pS1, lenS1, pW2, lenW2, pS2, lenS2, pIdx8, pB4, pOffs, pFlat) {
  pwA := mem[pIdx8 + 0]
  pcA := mem[pIdx8 + 1]
  pwB := mem[pIdx8 + 2]
  pcB := mem[pIdx8 + 3]
  qwA := mem[pIdx8 + 4]
  qcA := mem[pIdx8 + 5]
  qwB := mem[pIdx8 + 6]
  qcB := mem[pIdx8 + 7]
  b0p := mem[pB4 + 0]
  b1p := mem[pB4 + 1]
  b2p := mem[pB4 + 2]
  b3p := mem[pB4 + 3]
  p4 := copy4Simple(pInG1, lenG1, pInL, lenL, pInG2, lenG2, pInR, lenR, pOffs, pFlat)
  p5 := copySlice3(pXb, pwB, b0p, 1, pW1, 1, lenW1 - 1, 1, pYb, b1p + 1, qwA + 1, 1, pFlat, p4)
  mem[pOffs + 5] := p5
  p6 := copySlice3(pYb, b1p + 1, qcA + 1, 0, pS1, 1, lenS1 - 1, 1, pXb, b2p + 1, pcA + 1, 1, pFlat, p5)
  mem[pOffs + 6] := p6
  p7 := copySlice3(pXb, b2p + 1, pwA + 1, 0, pW2, 1, lenW2 - 1, 0, pYb, qwB, b3p, 0, pFlat, p6)
  mem[pOffs + 7] := p7
  p8 := copySlice3(pYb, qcB, b3p, 1, pS2, 1, lenS2 - 1, 0, pXb, pcB, b0p, 0, pFlat, p7)
  mem[pOffs + 8] := p8
  p12 := copy4Spokes(pXb, lenXb, pYb, lenYb, b0p, b1p, b2p, b3p, pOffs + 9, pFlat, p8)
  return p12
}

/-- Specification of `lcRing4Edges`. -/
def lcRing4EdgesSpec (w : ℕ) : Spec CrossRing4ListsInput where
  pre := fun x args =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pInG1 : ℕ) (pInG2 : ℕ) (pInR : ℕ) (pInL : ℕ)
      (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ) (pIdx8 : ℕ) (pB4 : ℕ) (pOffs : ℕ) (pFlat : ℕ),
      let edges := lcCrossRing4Edges x
      ⌜args = [pXb, x.Xb.length, pYb, x.Yb.length,
          pInG1, x.inG1.length, pInG2, x.inG2.length, pInR, x.inR.length, pInL, x.inL.length,
          pW1, x.ndsW1.length, pS1, x.ndsS1.length, pW2, x.ndsW2.length, pS2, x.ndsS2.length,
          pIdx8, pB4, pOffs, pFlat] ∧
        2 ≤ x.Xb.length ∧ 2 ≤ x.Yb.length ∧
        2 ≤ x.ndsW1.length ∧ 2 ≤ x.ndsS1.length ∧ 2 ≤ x.ndsW2.length ∧ 2 ≤ x.ndsS2.length ∧
        x.ndsW2.getD 0 0 ∈ x.Xb ∧ x.ndsS1.getD 0 0 ∈ x.Xb ∧
        x.ndsW1.getLastD 0 ∈ x.Xb ∧ x.ndsS2.getLastD 0 ∈ x.Xb ∧
        x.ndsW1.getD 0 0 ∈ x.Yb ∧ x.ndsS1.getLastD 0 ∈ x.Yb ∧
        x.ndsW2.getLastD 0 ∈ x.Yb ∧ x.ndsS2.getD 0 0 ∈ x.Yb ∧
        edges.flatten.length ≤ x.capFlat ∧
        pXb + x.Xb.length < 2 ^ w ∧ pYb + x.Yb.length < 2 ^ w ∧
        pInG1 + x.inG1.length < 2 ^ w ∧ pInG2 + x.inG2.length < 2 ^ w ∧
        pInR + x.inR.length < 2 ^ w ∧ pInL + x.inL.length < 2 ^ w ∧
        pW1 + x.ndsW1.length < 2 ^ w ∧ pS1 + x.ndsS1.length < 2 ^ w ∧
        pW2 + x.ndsW2.length < 2 ^ w ∧ pS2 + x.ndsS2.length < 2 ^ w ∧
        pIdx8 + 8 < 2 ^ w ∧ pB4 + 4 < 2 ^ w ∧ pOffs + 13 < 2 ^ w ∧ pFlat + x.capFlat < 2 ^ w ∧
        13 < 2 ^ w⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.list pInG1 x.inG1 * Assn.list pInG2 x.inG2 * Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.list pW1 x.ndsW1 * Assn.list pS1 x.ndsS1 * Assn.list pW2 x.ndsW2 * Assn.list pS2 x.ndsS2 *
      Assn.list pIdx8 (lcRing4Idx8 x) * Assn.list pB4 (lcRing4B4 x) *
      Assn.free pOffs 13 * Assn.free pFlat x.capFlat
  post := fun x args ret =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pInG1 : ℕ) (pInG2 : ℕ) (pInR : ℕ) (pInL : ℕ)
      (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ) (pIdx8 : ℕ) (pB4 : ℕ) (pOffs : ℕ) (pFlat : ℕ),
      let edges := lcCrossRing4Edges x
      ⌜args = [pXb, x.Xb.length, pYb, x.Yb.length,
          pInG1, x.inG1.length, pInG2, x.inG2.length, pInR, x.inR.length, pInL, x.inL.length,
          pW1, x.ndsW1.length, pS1, x.ndsS1.length, pW2, x.ndsW2.length, pS2, x.ndsS2.length,
          pIdx8, pB4, pOffs, pFlat] ∧ ret = edges.flatten.length⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.list pInG1 x.inG1 * Assn.list pInG2 x.inG2 * Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.list pW1 x.ndsW1 * Assn.list pS1 x.ndsS1 * Assn.list pW2 x.ndsW2 * Assn.list pS2 x.ndsS2 *
      Assn.list pIdx8 (lcRing4Idx8 x) * Assn.list pB4 (lcRing4B4 x) *
      Assn.list pOffs (csrListOffs edges) *
      Assn.list pFlat edges.flatten *
      Assn.free (pFlat + edges.flatten.length) (x.capFlat - edges.flatten.length)

/-- Cost of `lcRing4Edges`: linear in the boundary, gap, and traced chord lengths. -/
def lcRing4EdgesCost (x : CrossRing4ListsInput) : ℕ :=
  600 * (x.Xb.length + x.Yb.length) +
    120 * (x.inG1.length + x.inG2.length + x.inR.length + x.inL.length +
      x.ndsW1.length + x.ndsS1.length + x.ndsW2.length + x.ndsS2.length) + 2600

/-- Build the 8 corner vertices and 12 CSR edge interior lists of `letterRing4SkelDet`
(`letterCrossSphereDet`), using 12 words of scratch at `pIdx12`. -/
wram_def lcCrossRing4Lists (ringFindIdx ringCorners ringEdges : ℕ)
    (xR, y1, x1, yR, pXb, lenXb, pYb, lenYb,
     pInG1, lenG1, pInG2, lenG2, pInR, lenR, pInL, lenL,
     pW1, lenW1, pS1, lenS1, pW2, lenW2, pS2, lenS2,
     pIdx12, pCorners, pOffs, pFlat) {
  r0 := ringFindIdx(pXb, lenXb, pYb, lenYb, pW1, lenW1, pS1, lenS1, pW2, lenW2, pS2, lenS2, pIdx12)
  r1 := ringCorners(xR, y1, x1, yR, pXb, pYb, pIdx12, pIdx12 + 8, pCorners)
  tot := ringEdges(pXb, lenXb, pYb, lenYb, pInG1, lenG1, pInG2, lenG2, pInR, lenR, pInL, lenL,
    pW1, lenW1, pS1, lenS1, pW2, lenW2, pS2, lenS2, pIdx12, pIdx12 + 8, pOffs, pFlat)
  return tot
}

/-- Specification of `lcCrossRing4Lists`: writes `lcCrossRing4Corners x`,
`csrListOffs (lcCrossRing4Edges x)`, and `(lcCrossRing4Edges x).flatten`. -/
def lcCrossRing4ListsSpec (w : ℕ) : Spec CrossRing4ListsInput where
  pre := fun x args =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pInG1 : ℕ) (pInG2 : ℕ) (pInR : ℕ) (pInL : ℕ)
      (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ)
      (pIdx12 : ℕ) (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ),
      let edges := lcCrossRing4Edges x
      ⌜args = [x.xR, x.y1, x.x1, x.yR, pXb, x.Xb.length, pYb, x.Yb.length,
          pInG1, x.inG1.length, pInG2, x.inG2.length, pInR, x.inR.length, pInL, x.inL.length,
          pW1, x.ndsW1.length, pS1, x.ndsS1.length, pW2, x.ndsW2.length, pS2, x.ndsS2.length,
          pIdx12, pCorners, pOffs, pFlat] ∧
        2 ≤ x.Xb.length ∧ 2 ≤ x.Yb.length ∧
        2 ≤ x.ndsW1.length ∧ 2 ≤ x.ndsS1.length ∧ 2 ≤ x.ndsW2.length ∧ 2 ≤ x.ndsS2.length ∧
        x.ndsW2.getD 0 0 ∈ x.Xb ∧ x.ndsS1.getD 0 0 ∈ x.Xb ∧
        x.ndsW1.getLastD 0 ∈ x.Xb ∧ x.ndsS2.getLastD 0 ∈ x.Xb ∧
        x.ndsW1.getD 0 0 ∈ x.Yb ∧ x.ndsS1.getLastD 0 ∈ x.Yb ∧
        x.ndsW2.getLastD 0 ∈ x.Yb ∧ x.ndsS2.getD 0 0 ∈ x.Yb ∧
        edges.flatten.length ≤ x.capFlat ∧
        pXb + x.Xb.length < 2 ^ w ∧ pYb + x.Yb.length < 2 ^ w ∧
        pInG1 + x.inG1.length < 2 ^ w ∧ pInG2 + x.inG2.length < 2 ^ w ∧
        pInR + x.inR.length < 2 ^ w ∧ pInL + x.inL.length < 2 ^ w ∧
        pW1 + x.ndsW1.length < 2 ^ w ∧ pS1 + x.ndsS1.length < 2 ^ w ∧
        pW2 + x.ndsW2.length < 2 ^ w ∧ pS2 + x.ndsS2.length < 2 ^ w ∧
        pIdx12 + 12 < 2 ^ w ∧ pCorners + 8 < 2 ^ w ∧ pOffs + 13 < 2 ^ w ∧ pFlat + x.capFlat < 2 ^ w ∧
        x.xR < 2 ^ w ∧ x.y1 < 2 ^ w ∧ x.x1 < 2 ^ w ∧ x.yR < 2 ^ w ∧ 13 < 2 ^ w⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.list pInG1 x.inG1 * Assn.list pInG2 x.inG2 * Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.list pW1 x.ndsW1 * Assn.list pS1 x.ndsS1 * Assn.list pW2 x.ndsW2 * Assn.list pS2 x.ndsS2 *
      Assn.free pIdx12 12 * Assn.free pCorners 8 * Assn.free pOffs 13 * Assn.free pFlat x.capFlat
  post := fun x args ret =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pInG1 : ℕ) (pInG2 : ℕ) (pInR : ℕ) (pInL : ℕ)
      (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ)
      (pIdx12 : ℕ) (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ),
      let edges := lcCrossRing4Edges x
      ⌜args = [x.xR, x.y1, x.x1, x.yR, pXb, x.Xb.length, pYb, x.Yb.length,
          pInG1, x.inG1.length, pInG2, x.inG2.length, pInR, x.inR.length, pInL, x.inL.length,
          pW1, x.ndsW1.length, pS1, x.ndsS1.length, pW2, x.ndsW2.length, pS2, x.ndsS2.length,
          pIdx12, pCorners, pOffs, pFlat] ∧ ret = edges.flatten.length⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.list pInG1 x.inG1 * Assn.list pInG2 x.inG2 * Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.list pW1 x.ndsW1 * Assn.list pS1 x.ndsS1 * Assn.list pW2 x.ndsW2 * Assn.list pS2 x.ndsS2 *
      Assn.list pIdx12 (lcRing4Idx8 x ++ lcRing4B4 x) *
      Assn.list pCorners (lcCrossRing4Corners x) *
      Assn.list pOffs (csrListOffs edges) *
      Assn.list pFlat edges.flatten *
      Assn.free (pFlat + edges.flatten.length) (x.capFlat - edges.flatten.length)

/-- Cost of `lcCrossRing4Lists`: linear in the boundary, gap, and traced chord lengths. -/
def lcCrossRing4ListsCost (x : CrossRing4ListsInput) : ℕ :=
  1100 * (x.Xb.length + x.Yb.length) +
    120 * (x.inG1.length + x.inG2.length + x.inR.length + x.inL.length +
      x.ndsW1.length + x.ndsS1.length + x.ndsW2.length + x.ndsS2.length) + 3600

end

private lemma lcRing4Edges_credit (nXb nYb nG1 nG2 nR nL nW1 nS1 nW2 nS2
    pwA pcA pwB pcB qwA qcA qwB qcB b0p b1p b2p b3p : ℕ) (k0 k1 k2 k3 k4 k5 k6 : ℤ)
    (hpwA : pwA < nXb) (hpcA : pcA < nXb)
    (hqwA : qwA < nYb) (hqcA : qcA < nYb)
    (hb0 : b0p < nXb) (hb3 : b3p < nYb)
    (hk : k0 + k1 + k2 + k3 + k4 + k5 + k6 ≤ 400) :
    (0 : ℤ) ≤
      ↑(600 * (nXb + nYb) + 120 * (nG1 + nG2 + nR + nL + nW1 + nS1 + nW2 + nS2) + 2600) - k0 -
        ↑(60 * (nG1 + nL + nG2 + nR) + 280) - k1 -
        ↑(60 * (b0p - pwB) + 60 + (60 * (nW1 - 1 - 1) + 60) + (60 * (qwA + 1 - (b1p + 1)) + 60) + 100) - k2 -
        ↑(60 * (qcA + 1 - (b1p + 1)) + 60 + (60 * (nS1 - 1 - 1) + 60) + (60 * (pcA + 1 - (b2p + 1)) + 60) + 100) - k3 -
        ↑(60 * (pwA + 1 - (b2p + 1)) + 60 + (60 * (nW2 - 1 - 1) + 60) + (60 * (b3p - qwB) + 60) + 100) - k4 -
        ↑(60 * (b3p - qcB) + 60 + (60 * (nS2 - 1 - 1) + 60) + (60 * (b0p - pcB) + 60) + 100) - k5 -
        ↑(120 * (nXb + nYb) + 400) - k6 := by
  have h1 : (↑(b0p - pwB) : ℤ) ≤ nXb := by wr_omega
  have h2 : (↑(nW1 - 1 - 1) : ℤ) ≤ nW1 := by wr_omega
  have h3 : (↑(qwA - b1p) : ℤ) ≤ nYb := by wr_omega
  have h4 : (↑(qcA - b1p) : ℤ) ≤ nYb := by wr_omega
  have h5 : (↑(nS1 - 1 - 1) : ℤ) ≤ nS1 := by wr_omega
  have h6 : (↑(pcA - b2p) : ℤ) ≤ nXb := by wr_omega
  have h7 : (↑(pwA - b2p) : ℤ) ≤ nXb := by wr_omega
  have h8 : (↑(nW2 - 1 - 1) : ℤ) ≤ nW2 := by wr_omega
  have h9 : (↑(b3p - qwB) : ℤ) ≤ nYb := by wr_omega
  have h10 : (↑(b3p - qcB) : ℤ) ≤ nYb := by wr_omega
  have h11 : (↑(nS2 - 1 - 1) : ℤ) ≤ nS2 := by wr_omega
  have h12 : (↑(b0p - pcB) : ℤ) ≤ nXb := by wr_omega
  push_cast
  wr_linarith

set_option maxHeartbeats 2500000 in
public theorem lcRing4Edges_meets {w : ℕ} {p : Program}
    {fn copy4Simple copySlice3 copy4Spokes : ℕ}
    (hp : p.procs[fn]? = some (lcRing4Edges copy4Simple copySlice3 copy4Spokes))
    (hs4 : Meets w p copy4Simple ((lcCopy4SimpleEdgesSpec w).withCost fun x _ => lcCopy4SimpleEdgesCost x))
    (hs3 : Meets w p copySlice3 ((lcCopySlice3Spec w).withCost fun x _ => lcCopySlice3Cost x))
    (hsp : Meets w p copy4Spokes ((lcCopy4SpokesSpec w).withCost fun x _ => lcCopy4SpokesCost x)) :
    Meets w p fn ((lcRing4EdgesSpec w).withCost fun x _ => lcRing4EdgesCost x) := by
  sep_enter x with hXb2 hYb2 hW1_2 hS1_2 hW2_2 hS2_2 hW20 hS10 hW1L hS2L hW10 hS1L hW2L hS20
    hcapF hpXb hpYb hpG1 hpG2 hpR hpL hpW1 hpS1 hpW2 hpS2 hpI8 hpB4 hpOf hpFl hw13
  rcases x with ⟨xR, y1, x1, yR, Xb, Yb, inG1, inG2, inR, inL, ndsW1, ndsS1, ndsW2, ndsS2, capFlat⟩
  dsimp only [lcRing4EdgesCost, lcRing4Idx8, lcRing4B4] at *
  wr_set pwA := Xb.idxOf (ndsW2.getD 0 0)
  wr_set pcA := Xb.idxOf (ndsS1.getD 0 0)
  wr_set pwB := Xb.idxOf (ndsW1.getLastD 0)
  wr_set pcB := Xb.idxOf (ndsS2.getLastD 0)
  wr_set qwA := Yb.idxOf (ndsW1.getD 0 0)
  wr_set qcA := Yb.idxOf (ndsS1.getLastD 0)
  wr_set qwB := Yb.idxOf (ndsW2.getLastD 0)
  wr_set qcB := Yb.idxOf (ndsS2.getD 0 0)
  have hpwA : pwA < Xb.length := List.idxOf_lt_length_of_mem hW20
  have hpcA : pcA < Xb.length := List.idxOf_lt_length_of_mem hS10
  have hpwB : pwB < Xb.length := List.idxOf_lt_length_of_mem hW1L
  have hpcB : pcB < Xb.length := List.idxOf_lt_length_of_mem hS2L
  have hqwA : qwA < Yb.length := List.idxOf_lt_length_of_mem hW10
  have hqcA : qcA < Yb.length := List.idxOf_lt_length_of_mem hS1L
  have hqwB : qwB < Yb.length := List.idxOf_lt_length_of_mem hW2L
  have hqcB : qcB < Yb.length := List.idxOf_lt_length_of_mem hS20
  wr_set b0p := max pwB pcB
  wr_set b1p := min qwA qcA
  wr_set b2p := min pwA pcA
  wr_set b3p := max qwB qcB
  have hb0p : b0p < Xb.length := by wr_omega
  have hb1p : b1p < Yb.length := by wr_omega
  have hb2p : b2p < Xb.length := by wr_omega
  have hb3p : b3p < Yb.length := by wr_omega
  -- Name the 12 edge interior lists
  wr_set e0 := inG1
  wr_set e1 := inL
  wr_set e2 := inG2.reverse
  wr_set e3 := inR.reverse
  wr_set e4 := (lcSlice Yb (b1p + 1) (qwA + 1) ++ ndsW1.tail.dropLast ++ lcSlice Xb pwB b0p).reverse
  wr_set e5 := (lcSlice Xb (b2p + 1) (pcA + 1) ++ ndsS1.tail.dropLast ++
    (lcSlice Yb (b1p + 1) (qcA + 1)).reverse).reverse
  wr_set e6 := lcSlice Xb (b2p + 1) (pwA + 1) ++ ndsW2.tail.dropLast ++ lcSlice Yb qwB b3p
  wr_set e7 := ((lcSlice Xb pcB b0p).reverse ++ ndsS2.tail.dropLast.reverse ++
    lcSlice Yb qcB b3p).reverse
  wr_set e8 := (lcSlice Xb (b0p + 1) (Xb.length - 1)).reverse
  wr_set e9 := lcSlice Yb 1 b1p
  wr_set e10 := lcSlice Xb 1 b2p
  wr_set e11 := (lcSlice Yb (b3p + 1) (Yb.length - 1)).reverse
  have he4Eq : lcOptRevSlice Xb pwB b0p 1 ++ lcOptRevSlice ndsW1 1 (ndsW1.length - 1) 1 ++
      lcOptRevSlice Yb (b1p + 1) (qwA + 1) 1 = e4 := by
    simp [lcOptRevSlice, e4, glue_lcSlice_tail_dropLast ndsW1 hW1_2, List.append_assoc]
  have he5Eq : lcOptRevSlice Yb (b1p + 1) (qcA + 1) 0 ++ lcOptRevSlice ndsS1 1 (ndsS1.length - 1) 1 ++
      lcOptRevSlice Xb (b2p + 1) (pcA + 1) 1 = e5 := by
    simp [lcOptRevSlice, e5, glue_lcSlice_tail_dropLast ndsS1 hS1_2, List.append_assoc]
  have he6Eq : lcOptRevSlice Xb (b2p + 1) (pwA + 1) 0 ++ lcOptRevSlice ndsW2 1 (ndsW2.length - 1) 0 ++
      lcOptRevSlice Yb qwB b3p 0 = e6 := by
    simp [lcOptRevSlice, e6, glue_lcSlice_tail_dropLast ndsW2 hW2_2]
  have he7Eq : lcOptRevSlice Yb qcB b3p 1 ++ lcOptRevSlice ndsS2 1 (ndsS2.length - 1) 0 ++
      lcOptRevSlice Xb pcB b0p 0 = e7 := by
    simp [lcOptRevSlice, e7, glue_lcSlice_tail_dropLast ndsS2 hS2_2, List.append_assoc]
  have he4L : e4.length = (b0p - pwB) + (ndsW1.length - 1 - 1) + (qwA + 1 - (b1p + 1)) := by
    rw [← he4Eq]; simp [lcOptRevSlice, lcSlice]; wr_omega
  have he5L : e5.length = (qcA + 1 - (b1p + 1)) + (ndsS1.length - 1 - 1) + (pcA + 1 - (b2p + 1)) := by
    rw [← he5Eq]; simp [lcOptRevSlice, lcSlice]; wr_omega
  have he6L : e6.length = (pwA + 1 - (b2p + 1)) + (ndsW2.length - 1 - 1) + (b3p - qwB) := by
    rw [← he6Eq]; simp [lcOptRevSlice, lcSlice]; wr_omega
  have he7L : e7.length = (b3p - qcB) + (ndsS2.length - 1 - 1) + (b0p - pcB) := by
    rw [← he7Eq]; simp [lcOptRevSlice, lcSlice]; wr_omega
  let xIn : CrossRing4ListsInput :=
    ⟨xR, y1, x1, yR, Xb, Yb, inG1, inG2, inR, inL, ndsW1, ndsS1, ndsW2, ndsS2, capFlat⟩
  have hEdgesEq : lcCrossRing4Edges xIn = [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] := rfl
  have hFlatEq : (lcCrossRing4Edges xIn).flatten =
      e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10 ++ e11 := by
    rw [hEdgesEq]; simp [List.append_assoc]
  have hCapAll : e0.length + e1.length + e2.length + e3.length + e4.length + e5.length +
      e6.length + e7.length + e8.length + e9.length + e10.length + e11.length ≤ capFlat := by
    rw [show lcCrossRing4Edges ⟨xR, y1, x1, yR, Xb, Yb, inG1, inG2, inR, inL,
      ndsW1, ndsS1, ndsW2, ndsS2, capFlat⟩ = lcCrossRing4Edges xIn from rfl, hFlatEq] at hcapF
    simp only [List.length_append] at hcapF; wr_omega
  have he0L : e0.length = inG1.length := rfl
  have he1L : e1.length = inL.length := rfl
  have he2L : e2.length = inG2.length := List.length_reverse
  have he3L : e3.length = inR.length := List.length_reverse
  have hcap4 : inG1.length + inL.length + inG2.length + inR.length ≤ capFlat := by wr_omega
  -- Split pOffs (13) = 5 + 4 + 4
  sep_apply (show Assn.free pOffs 13 =
    Assn.free pOffs 5 * Assn.list (pOffs + 5) (List.replicate 4 0) * Assn.free (pOffs + 9) 4 by
    rw [show (13 : ℕ) = 5 + (4 + 4) by rfl, Assn.free_add', Assn.free_add',
      show pOffs + 5 + 4 = pOffs + 9 by wr_omega, mul_assoc]; rfl)
  -- 12 loads from pIdx8 and pB4
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hl_pwA : pwA_1 = pwA := hpwA_1; subst hl_pwA
  have hl_pcA : pcA_1 = pcA := hpcA_1; subst hl_pcA
  have hl_pwB : pwB_1 = pwB := hpwB_1; subst hl_pwB
  have hl_pcB : pcB_1 = pcB := hpcB_1; subst hl_pcB
  have hl_qwA : qwA_1 = qwA := hqwA_1; subst hl_qwA
  have hl_qcA : qcA_1 = qcA := hqcA_1; subst hl_qcA
  have hl_qwB : qwB_1 = qwB := hqwB_1; subst hl_qwB
  have hl_qcB : qcB_1 = qcB := hqcB_1; subst hl_qcB
  have hl_b0p : b0p_1 = b0p := hb0p_1; subst hl_b0p
  have hl_b1p : b1p_1 = b1p := hb1p_1; subst hl_b1p
  have hl_b2p : b2p_1 = b2p := hb2p_1; subst hl_b2p
  have hl_b3p : b3p_1 = b3p := hb3p_1; subst hl_b3p
  -- Step 1: copy4Simple (edges 0..3)
  sep_step from (⟨inG1, inL, inG2, inR, capFlat⟩ : Copy4SimpleInput)
  wr_set P4 := e0 ++ e1 ++ e2 ++ e3 with hP4
  have hP4L : P4.length = e0.length + e1.length + e2.length + e3.length := by simp [P4]; wr_omega
  have hp4' : p4 = P4.length := by assumption
  subst hp4'
  have hcap5 : P4.length + (b0p - pwB) + (ndsW1.length - 1 - 1) + (qwA + 1 - (b1p + 1)) ≤ capFlat := by wr_omega
  -- Step 2: 4 × copySlice3 (edges 4..7)
  sep_step from (⟨Xb, pwB, b0p, 1, ndsW1, 1, ndsW1.length - 1, 1,
    Yb, b1p + 1, qwA + 1, 1, P4, capFlat⟩ : CopySlice3Input)
  rw [he4Eq]
  wr_set P5 := P4 ++ e4 with hP5
  have hP5L : P5.length = P4.length + e4.length := List.length_append
  have hp5' : p5 = P5.length := by rw [hp5, he4Eq]
  subst hp5'; sep_step
  have hcap6 : P5.length + (qcA + 1 - (b1p + 1)) + (ndsS1.length - 1 - 1) + (pcA + 1 - (b2p + 1)) ≤ capFlat := by wr_omega
  sep_step from (⟨Yb, b1p + 1, qcA + 1, 0, ndsS1, 1, ndsS1.length - 1, 1,
    Xb, b2p + 1, pcA + 1, 1, P5, capFlat⟩ : CopySlice3Input)
  rw [he5Eq]
  wr_set P6 := P5 ++ e5 with hP6
  have hP6L : P6.length = P5.length + e5.length := List.length_append
  have hp6' : p6 = P6.length := by rw [hp6, he5Eq]
  subst hp6'; sep_step
  have hcap7 : P6.length + (pwA + 1 - (b2p + 1)) + (ndsW2.length - 1 - 1) + (b3p - qwB) ≤ capFlat := by wr_omega
  sep_step from (⟨Xb, b2p + 1, pwA + 1, 0, ndsW2, 1, ndsW2.length - 1, 0,
    Yb, qwB, b3p, 0, P6, capFlat⟩ : CopySlice3Input)
  rw [he6Eq]
  wr_set P7 := P6 ++ e6 with hP7
  have hP7L : P7.length = P6.length + e6.length := List.length_append
  have hp7' : p7 = P7.length := by rw [hp7, he6Eq]
  subst hp7'; sep_step
  have hcap8 : P7.length + (b3p - qcB) + (ndsS2.length - 1 - 1) + (b0p - pcB) ≤ capFlat := by wr_omega
  sep_step from (⟨Yb, qcB, b3p, 1, ndsS2, 1, ndsS2.length - 1, 0,
    Xb, pcB, b0p, 0, P7, capFlat⟩ : CopySlice3Input)
  rw [he7Eq]
  wr_set P8 := P7 ++ e7 with hP8
  have hP8L : P8.length = P7.length + e7.length := List.length_append
  have hp8' : p8 = P8.length := by rw [hp8, he7Eq]
  subst hp8'; sep_step
  rw [list_set4_eq']
  have hcap12 : P8.length + e8.length + e9.length + e10.length + e11.length ≤ capFlat := by wr_omega
  -- Step 3: copy4Spokes (edges 8..11)
  sep_step from (⟨Xb, Yb, b0p, b1p, b2p, b3p, P8, capFlat⟩ : Copy4SpokesInput)
  -- Recombine pOffs (5 + 4 + 4 = 13) and split pFlat tail into Assn.free
  have hOffsEq :
      ([0, inG1.length, inG1.length + inL.length,
          inG1.length + inL.length + inG2.length,
          inG1.length + inL.length + inG2.length + inR.length] ++
        [P5.length, P6.length, P7.length, P8.length]) ++
      [P8.length + e8.length, P8.length + e8.length + e9.length,
        P8.length + e8.length + e9.length + e10.length,
        P8.length + e8.length + e9.length + e10.length + e11.length] =
      csrListOffs (lcCrossRing4Edges xIn) := by
    rw [hEdgesEq, glue_csrListOffs_12]
    simp only [hP5L, hP6L, hP7L, hP8L, hP4L, e0, e1, e2, e3, List.cons_append, List.nil_append,
      List.length_reverse, Nat.add_assoc]
  sep_apply (show Assn.list pOffs [0, inG1.length, inG1.length + inL.length,
        inG1.length + inL.length + inG2.length,
        inG1.length + inL.length + inG2.length + inR.length] *
      Assn.list (pOffs + 5) [P5.length, P6.length, P7.length, P8.length] *
      Assn.list (pOffs + 9) [P8.length + e8.length, P8.length + e8.length + e9.length,
        P8.length + e8.length + e9.length + e10.length,
        P8.length + e8.length + e9.length + e10.length + e11.length] =
      Assn.list pOffs (csrListOffs (lcCrossRing4Edges xIn)) by
    rw [← hOffsEq, Assn.list_append, Assn.list_append]
    simp [Nat.add_assoc])
  sep_apply (show Assn.list pFlat ((P8 ++ e8 ++ e9 ++ e10 ++ e11) ++
        List.replicate (capFlat - (P8 ++ e8 ++ e9 ++ e10 ++ e11).length) 0) =
      Assn.list pFlat (lcCrossRing4Edges xIn).flatten *
      Assn.free (pFlat + (lcCrossRing4Edges xIn).flatten.length)
        (capFlat - (lcCrossRing4Edges xIn).flatten.length) by
    rw [hFlatEq, Assn.list_append]; rfl)
  have hp12' : p12 = (lcCrossRing4Edges xIn).flatten.length := by
    rw [hp12, hFlatEq]
  subst hp12'
  dsimp only [lcCopy4SimpleEdgesCost, lcCopySlice3Cost, lcCopySliceCost, lcCopy4SpokesCost]
  sep_run
  exact lcRing4Edges_credit Xb.length Yb.length inG1.length inG2.length inR.length inL.length
    ndsW1.length ndsS1.length ndsW2.length ndsS2.length
    pwA pcA pwB pcB qwA qcA qwB qcB b0p b1p b2p b3p _ _ _ _ _ _ _
    hpwA hpcA hqwA hqcA hb0p hb3p (by decide)

set_option maxHeartbeats 1500000 in
public theorem lcCrossRing4Lists_meets {w : ℕ} {p : Program}
    {fn ringFindIdx ringCorners ringEdges : ℕ}
    (hp : p.procs[fn]? = some (lcCrossRing4Lists ringFindIdx ringCorners ringEdges))
    (hfi : Meets w p ringFindIdx ((lcRing4FindIdxSpec w).withCost fun x _ => lcRing4FindIdxCost x))
    (hco : Meets w p ringCorners ((lcRing4MinMaxCornersSpec w).withCost fun _ _ =>
      lcRing4MinMaxCornersCost))
    (hed : Meets w p ringEdges ((lcRing4EdgesSpec w).withCost fun x _ => lcRing4EdgesCost x)) :
    Meets w p fn ((lcCrossRing4ListsSpec w).withCost fun x _ => lcCrossRing4ListsCost x) := by
  sep_enter x with hXb2 hYb2 hW1_2 hS1_2 hW2_2 hS2_2 hW20 hS10 hW1L hS2L hW10 hS1L hW2L hS20
    hcapF hpXb hpYb hpG1 hpG2 hpR hpL hpW1 hpS1 hpW2 hpS2 hpI12 hpCo hpOf hpFl hxR hy1 hx1 hyR hw13
  dsimp only [lcCrossRing4ListsCost] at *
  sep_apply (show Assn.free pIdx12 12 = Assn.free pIdx12 8 * Assn.free (pIdx12 + 8) 4 by
    exact Assn.free_add' pIdx12 8 4)
  sep_step from x
  sep_step from x
  sep_step from x
  sep_apply (show Assn.list pIdx12 (lcRing4Idx8 x) * Assn.list (pIdx12 + 8) (lcRing4B4 x) =
    Assn.list pIdx12 (lcRing4Idx8 x ++ lcRing4B4 x) by
    rw [Assn.list_append]; rfl)
  dsimp only [lcRing4FindIdxCost, lcRing4MinMaxCornersCost, lcRing4EdgesCost]
  sep_run

end MinorDecomp
