/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Stage (f) Helper 1: Opening and Terminals Mask (`BandAlgoLetterCrossRunOutOpen`)

Writes the crosscap child opening
`out.opening = [xR] ++ inG1 ++ [y1] ++ inL ++ [x1] ++ inG2.reverse ++ [yR] ++ inR.reverse`
and its vertex indicator mask `markListMask nVerts out.opening` from the Stage (b) rectangle
descriptor and Stage (d) sphere descriptor, in `O(nVerts + |opening|)` time with zero callees.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Pure input bundle for `lcRunOutOpening`. -/
structure LcRunOutOpenIn where
  nVerts : ℕ
  x1 : ℕ
  xR : ℕ
  yR : ℕ
  y1 : ℕ
  inG1 : List ℕ
  inL : List ℕ
  inG2 : List ℕ
  inR : List ℕ
  rectDesc : List ℕ
  spDesc : List ℕ

/-- The 8-part crosscap opening list written by `lcRunOutOpening`. -/
def lcRunOutOpeningList (x : LcRunOutOpenIn) : List ℕ :=
  [x.xR] ++ x.inG1 ++ [x.y1] ++ x.inL ++ [x.x1] ++ x.inG2.reverse ++ [x.yR] ++ x.inR.reverse

/-- Time cost of `lcRunOutOpening`. -/
def lcRunOutOpeningCost (nVerts opLen : ℕ) : ℕ :=
  60 * nVerts + 80 * opLen + 250

/-- Write `lcRunOutOpeningList` to `pOpening` and `markListMask nVerts opening` to `pPorts`,
returning `opening.length`. -/
wram_def lcRunOutOpening (pRectDesc, pSpDesc, nVerts, pOpening, pPorts) {
  x1 := mem[pRectDesc + 30]
  xR := mem[pRectDesc + 31]
  yR := mem[pRectDesc + 32]
  y1 := mem[pRectDesc + 33]
  pInR := mem[pRectDesc + 19]
  pInL := mem[pRectDesc + 21]
  lenR := mem[pRectDesc + 35]
  lenL := mem[pRectDesc + 37]
  pInG1 := mem[pSpDesc + 2]
  pInG2 := mem[pSpDesc + 3]
  lenG1 := mem[pSpDesc + 47]
  lenG2 := mem[pSpDesc + 48]
  mem[pOpening] := xR
  o1 := pOpening + 1
  for i in 0 .. lenG1 {
    v := mem[pInG1 + i]
    mem[o1 + i] := v
  }
  o2 := o1 + lenG1
  mem[o2] := y1
  o3 := o2 + 1
  for i in 0 .. lenL {
    v := mem[pInL + i]
    mem[o3 + i] := v
  }
  o4 := o3 + lenL
  mem[o4] := x1
  o5 := o4 + 1
  for i in 0 .. lenG2 {
    v := mem[pInG2 + lenG2 - 1 - i]
    mem[o5 + i] := v
  }
  o6 := o5 + lenG2
  mem[o6] := yR
  o7 := o6 + 1
  for i in 0 .. lenR {
    v := mem[pInR + lenR - 1 - i]
    mem[o7 + i] := v
  }
  opLen := 4 + lenG1 + lenL + lenG2 + lenR
  for i in 0 .. nVerts {
    mem[pPorts + i] := 0
  }
  for i in 0 .. opLen {
    v := mem[pOpening + i]
    mem[pPorts + v] := 1
  }
  return opLen
}

/-- Specification of `lcRunOutOpening`. -/
def lcRunOutOpeningSpec (w : ℕ) : Spec LcRunOutOpenIn where
  pre := fun x args =>
    let op := lcRunOutOpeningList x
    ⨆ (pRectDesc : ℕ) (pSpDesc : ℕ) (pOpening : ℕ) (pPorts : ℕ)
      (pG1 : ℕ) (pL : ℕ) (pG2 : ℕ) (pR : ℕ),
      ⌜args = [pRectDesc, pSpDesc, x.nVerts, pOpening, pPorts] ∧
        x.rectDesc.length = 38 ∧ x.spDesc.length = 75 ∧
        x.rectDesc.getD 30 0 = x.x1 ∧ x.rectDesc.getD 31 0 = x.xR ∧
        x.rectDesc.getD 32 0 = x.yR ∧ x.rectDesc.getD 33 0 = x.y1 ∧
        x.rectDesc.getD 19 0 = pR ∧ x.rectDesc.getD 21 0 = pL ∧
        x.rectDesc.getD 35 0 = x.inR.length ∧ x.rectDesc.getD 37 0 = x.inL.length ∧
        x.spDesc.getD 2 0 = pG1 ∧ x.spDesc.getD 3 0 = pG2 ∧
        x.spDesc.getD 47 0 = x.inG1.length ∧ x.spDesc.getD 48 0 = x.inG2.length ∧
        (∀ v ∈ op, v < x.nVerts) ∧
        pRectDesc + 38 < 2 ^ w ∧ pSpDesc + 75 < 2 ^ w ∧
        pG1 + x.inG1.length < 2 ^ w ∧ pL + x.inL.length < 2 ^ w ∧
        pG2 + x.inG2.length < 2 ^ w ∧ pR + x.inR.length < 2 ^ w ∧
        pOpening + op.length < 2 ^ w ∧ pPorts + x.nVerts < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pRectDesc x.rectDesc * Assn.list pSpDesc x.spDesc *
      Assn.list pG1 x.inG1 * Assn.list pL x.inL *
      Assn.list pG2 x.inG2 * Assn.list pR x.inR *
      Assn.free pOpening op.length * Assn.free pPorts x.nVerts
  post := fun x args ret =>
    let op := lcRunOutOpeningList x
    ⨆ (pRectDesc : ℕ) (pSpDesc : ℕ) (pOpening : ℕ) (pPorts : ℕ)
      (pG1 : ℕ) (pL : ℕ) (pG2 : ℕ) (pR : ℕ),
      ⌜args = [pRectDesc, pSpDesc, x.nVerts, pOpening, pPorts] ∧ ret = op.length ∧
        x.rectDesc.getD 19 0 = pR ∧ x.rectDesc.getD 21 0 = pL ∧
        x.spDesc.getD 2 0 = pG1 ∧ x.spDesc.getD 3 0 = pG2⌝ *
      Assn.list pRectDesc x.rectDesc * Assn.list pSpDesc x.spDesc *
      Assn.list pG1 x.inG1 * Assn.list pL x.inL *
      Assn.list pG2 x.inG2 * Assn.list pR x.inR *
      Assn.list pOpening op * Assn.list pPorts (markListMask x.nVerts op)

end

private lemma list_take_rep_set_fwd (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (xs.take i ++ List.replicate (xs.length - i) 0).set i (xs[i]'hi) =
      xs.take (i + 1) ++ List.replicate (xs.length - (i + 1)) 0 := by
  have h := surf_set_acc (xs.take i) (show 0 < xs.length - i by wr_omega) (xs[i]'hi)
  rw [List.length_take_of_le (le_of_lt hi)] at h
  rw [h, List.take_succ_eq_append_getElem hi, show xs.length - i - 1 = xs.length - (i + 1) by wr_omega]

private lemma list_take_rep_set_rev (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (xs.reverse.take i ++ List.replicate (xs.length - i) 0).set i (xs[xs.length - 1 - i]'(by wr_omega)) =
      xs.reverse.take (i + 1) ++ List.replicate (xs.length - (i + 1)) 0 := by
  have hrev : xs.reverse.length = xs.length := List.length_reverse
  have hget : xs.reverse[i]'(by wr_omega) = xs[xs.length - 1 - i]'(by wr_omega) :=
    List.getElem_reverse (by wr_omega)
  rw [← hget]
  have h := list_take_rep_set_fwd xs.reverse (i := i) (by wr_omega)
  simpa only [hrev] using h

private lemma list_take_rep_done (xs : List ℕ) :
    xs.take xs.length ++ List.replicate (xs.length - xs.length) 0 = xs := by
  simp

set_option maxHeartbeats 1200000 in
public theorem lcRunOutOpening_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunOutOpening) :
    Meets w p fn ((lcRunOutOpeningSpec w).withCost fun x _ =>
      lcRunOutOpeningCost x.nVerts (lcRunOutOpeningList x).length) := by
  sep_enter x with hRL hSL hr30 hr31 hr32 hr33 hr19 hr21 hr35 hr37 hs2 hs3 hs47 hs48
    hopLt hpR hpS hpG1 hpL hpG2 hpIR hpOp hpPo hw4
  dsimp only [lcRunOutOpeningCost]
  wr_set op := lcRunOutOpeningList x
  have hopLen : op.length = 4 + x.inG1.length + x.inL.length + x.inG2.length + x.inR.length := by
    simp only [op, lcRunOutOpeningList, List.length_append, List.length_cons, List.length_nil,
      List.length_reverse]
    wr_omega
  have hx1Lt : x.x1 < 2 ^ w := by
    have := hopLt x.x1 (by simp [op, lcRunOutOpeningList]); wr_omega
  have hxRLt : x.xR < 2 ^ w := by
    have := hopLt x.xR (by simp [op, lcRunOutOpeningList]); wr_omega
  have hyRLt : x.yR < 2 ^ w := by
    have := hopLt x.yR (by simp [op, lcRunOutOpeningList]); wr_omega
  have hy1Lt : x.y1 < 2 ^ w := by
    have := hopLt x.y1 (by simp [op, lcRunOutOpeningList]); wr_omega
  have hgetR : ∀ k (hk : k < 38), x.rectDesc[k]'(by wr_omega) = x.rectDesc.getD k 0 := fun k hk =>
    (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hgetS : ∀ k (hk : k < 75), x.spDesc[k]'(by wr_omega) = x.spDesc.getD k 0 := fun k hk =>
    (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  -- Load 12 fields from rectDesc and spDesc
  sep_step; obtain rfl : x1 = x.x1 := by rw [hx1, hgetR 30 (by wr_omega), hr30]
  sep_step; obtain rfl : xR = x.xR := by rw [hxR, hgetR 31 (by wr_omega), hr31]
  sep_step; obtain rfl : yR = x.yR := by rw [hyR, hgetR 32 (by wr_omega), hr32]
  sep_step; obtain rfl : y1 = x.y1 := by rw [hy1, hgetR 33 (by wr_omega), hr33]
  sep_step; obtain rfl : pR = pInR := Eq.symm (by rw [hpInR, hgetR 19 (by wr_omega), hr19])
  sep_step; obtain rfl : pL = pInL := Eq.symm (by rw [hpInL, hgetR 21 (by wr_omega), hr21])
  sep_step; obtain rfl : lenR = x.inR.length := by rw [hlenR, hgetR 35 (by wr_omega), hr35]
  sep_step; obtain rfl : lenL = x.inL.length := by rw [hlenL, hgetR 37 (by wr_omega), hr37]
  sep_step; obtain rfl : pG1 = pInG1 := Eq.symm (by rw [hpInG1, hgetS 2 (by wr_omega), hs2])
  sep_step; obtain rfl : pG2 = pInG2 := Eq.symm (by rw [hpInG2, hgetS 3 (by wr_omega), hs3])
  sep_step; obtain rfl : lenG1 = x.inG1.length := by rw [hlenG1, hgetS 47 (by wr_omega), hs47]
  sep_step; obtain rfl : lenG2 = x.inG2.length := by rw [hlenG2, hgetS 48 (by wr_omega), hs48]
  wr_set a1 := pOpening + 1
  wr_set a2 := a1 + x.inG1.length
  wr_set a3 := a2 + 1
  wr_set a4 := a3 + x.inL.length
  wr_set a5 := a4 + 1
  wr_set a6 := a5 + x.inG2.length
  wr_set a7 := a6 + 1
  have hrep1 : ∀ a v, Assn.list a ((List.replicate 1 0).set 0 v) = Assn.list a [v] := fun _ _ => rfl
  sep_apply (show Assn.free pOpening op.length =
      Assn.free pOpening 1 * Assn.free a1 x.inG1.length *
      Assn.free a2 1 * Assn.free a3 x.inL.length *
      Assn.free a4 1 * Assn.free a5 x.inG2.length *
      Assn.free a6 1 * Assn.free a7 x.inR.length by
    rw [hopLen]
    rw [show 4 + x.inG1.length + x.inL.length + x.inG2.length + x.inR.length =
        ((((((1 + x.inG1.length) + 1) + x.inL.length) + 1) + x.inG2.length) + 1) + x.inR.length by wr_omega]
    simp only [assn_free_split]
    have h1 : pOpening + 1 = a1 := by wr_omega
    have h2 : pOpening + (1 + x.inG1.length) = a2 := by wr_omega
    have h3 : pOpening + (1 + x.inG1.length + 1) = a3 := by wr_omega
    have h4 : pOpening + (1 + x.inG1.length + 1 + x.inL.length) = a4 := by wr_omega
    have h5 : pOpening + (1 + x.inG1.length + 1 + x.inL.length + 1) = a5 := by wr_omega
    have h6 : pOpening + (1 + x.inG1.length + 1 + x.inL.length + 1 + x.inG2.length) = a6 := by wr_omega
    have h7 : pOpening + (1 + x.inG1.length + 1 + x.inL.length + 1 + x.inG2.length + 1) = a7 := by
      wr_omega
    rw [h1, h2, h3, h4, h5, h6, h7])
  -- Write xR and copy inG1
  sep_step
  sep_apply (hrep1 pOpening x.xR)
  sep_step
  sep_apply (show Assn.free a1 x.inG1.length =
      Assn.list a1 (x.inG1.take 0 ++ List.replicate (x.inG1.length - 0) 0) by simp [Assn.free])
  sep_for (fun i (v0 : ℕ) =>
    ⟨[pRectDesc, pSpDesc, x.nVerts, pOpening, pPorts,
      x.x1, x.xR, x.yR, x.y1, pR, pL, x.inR.length, x.inL.length,
      pG1, pG2, x.inG1.length, x.inG2.length,
      a1, i, v0, 0, 0, 0, 0, 0, 0, 0],
     i ≤ x.inG1.length,
     20 * (x.inG1.length - i) + 35 * x.inL.length + 40 * x.inG2.length + 40 * x.inR.length +
       35 * x.nVerts + 35 * op.length + 160,
     [Assn.list pRectDesc x.rectDesc, Assn.list pSpDesc x.spDesc,
      Assn.list pG1 x.inG1, Assn.list pL x.inL,
      Assn.list pG2 x.inG2, Assn.list pR x.inR,
      Assn.list pOpening [x.xR],
      Assn.list a1 (x.inG1.take i ++ List.replicate (x.inG1.length - i) 0),
      Assn.free a2 1, Assn.free a3 x.inL.length,
      Assn.free a4 1, Assn.free a5 x.inG2.length,
      Assn.free a6 1, Assn.free a7 x.inR.length,
      Assn.free pPorts x.nVerts]⟩) with v0
  · sep_step
    sep_step
    rw [hv, list_take_rep_set_fwd x.inG1 (by wr_omega)]
  · rw [list_take_rep_done]
    -- Write y1 and copy inL
    sep_step; obtain rfl : o2 = a2 := ho2
    sep_step; sep_apply (hrep1 a2 x.y1); sep_step
    sep_apply (show Assn.free a3 x.inL.length =
        Assn.list a3 (x.inL.take 0 ++ List.replicate (x.inL.length - 0) 0) by simp [Assn.free])
    sep_for (fun i (v0 : ℕ) =>
      ⟨[pRectDesc, pSpDesc, x.nVerts, pOpening, pPorts,
        x.x1, x.xR, x.yR, x.y1, pR, pL, x.inR.length, x.inL.length,
        pG1, pG2, x.inG1.length, x.inG2.length,
        a1, i, v0, a2, a3, 0, 0, 0, 0, 0],
       i ≤ x.inL.length,
       20 * (x.inL.length - i) + 40 * x.inG2.length + 40 * x.inR.length +
         35 * x.nVerts + 35 * op.length + 130,
       [Assn.list pRectDesc x.rectDesc, Assn.list pSpDesc x.spDesc,
        Assn.list pG1 x.inG1, Assn.list pL x.inL,
        Assn.list pG2 x.inG2, Assn.list pR x.inR,
        Assn.list pOpening [x.xR], Assn.list a1 x.inG1,
        Assn.list a2 [x.y1],
        Assn.list a3 (x.inL.take i ++ List.replicate (x.inL.length - i) 0),
        Assn.free a4 1, Assn.free a5 x.inG2.length,
        Assn.free a6 1, Assn.free a7 x.inR.length,
        Assn.free pPorts x.nVerts]⟩) with v0
    · sep_step
      sep_step
      rw [hv, list_take_rep_set_fwd x.inL (by wr_omega)]
    · rw [list_take_rep_done]
      -- Write x1 and copy inG2.reverse
      sep_step; obtain rfl : o4 = a4 := ho4
      sep_step; sep_apply (hrep1 a4 x.x1); sep_step
      sep_apply (show Assn.free a5 x.inG2.length =
          Assn.list a5 (x.inG2.reverse.take 0 ++ List.replicate (x.inG2.length - 0) 0) by
        simp [Assn.free])
      sep_for (fun i (v0 : ℕ) =>
        ⟨[pRectDesc, pSpDesc, x.nVerts, pOpening, pPorts,
          x.x1, x.xR, x.yR, x.y1, pR, pL, x.inR.length, x.inL.length,
          pG1, pG2, x.inG1.length, x.inG2.length,
          a1, i, v0, a2, a3, a4, a5, 0, 0, 0],
         i ≤ x.inG2.length,
         25 * (x.inG2.length - i) + 40 * x.inR.length + 35 * x.nVerts + 35 * op.length + 100,
         [Assn.list pRectDesc x.rectDesc, Assn.list pSpDesc x.spDesc,
          Assn.list pG1 x.inG1, Assn.list pL x.inL,
          Assn.list pG2 x.inG2, Assn.list pR x.inR,
          Assn.list pOpening [x.xR], Assn.list a1 x.inG1,
          Assn.list a2 [x.y1], Assn.list a3 x.inL,
          Assn.list a4 [x.x1],
          Assn.list a5 (x.inG2.reverse.take i ++ List.replicate (x.inG2.length - i) 0),
          Assn.free a6 1, Assn.free a7 x.inR.length,
          Assn.free pPorts x.nVerts]⟩) with v0
      · sep_step
        sep_step
        rw [hv, list_take_rep_set_rev x.inG2 (by wr_omega)]
      · rw [show x.inG2.reverse.take x.inG2.length ++ List.replicate (x.inG2.length - x.inG2.length) 0 =
            x.inG2.reverse by simp]
        -- Write yR and copy inR.reverse
        sep_step; obtain rfl : o6 = a6 := ho6
        sep_step; sep_apply (hrep1 a6 x.yR); sep_step
        sep_apply (show Assn.free a7 x.inR.length =
            Assn.list a7 (x.inR.reverse.take 0 ++ List.replicate (x.inR.length - 0) 0) by
          simp [Assn.free])
        sep_for (fun i (v0 : ℕ) =>
          ⟨[pRectDesc, pSpDesc, x.nVerts, pOpening, pPorts,
            x.x1, x.xR, x.yR, x.y1, pR, pL, x.inR.length, x.inL.length,
            pG1, pG2, x.inG1.length, x.inG2.length,
            a1, i, v0, a2, a3, a4, a5, a6, a7, 0],
           i ≤ x.inR.length,
           25 * (x.inR.length - i) + 35 * x.nVerts + 35 * op.length + 70,
           [Assn.list pRectDesc x.rectDesc, Assn.list pSpDesc x.spDesc,
            Assn.list pG1 x.inG1, Assn.list pL x.inL,
            Assn.list pG2 x.inG2, Assn.list pR x.inR,
            Assn.list pOpening [x.xR], Assn.list a1 x.inG1,
            Assn.list a2 [x.y1], Assn.list a3 x.inL,
            Assn.list a4 [x.x1], Assn.list a5 x.inG2.reverse,
            Assn.list a6 [x.yR],
            Assn.list a7 (x.inR.reverse.take i ++ List.replicate (x.inR.length - i) 0),
            Assn.free pPorts x.nVerts]⟩) with v0
        · sep_step
          sep_step
          rw [hv, list_take_rep_set_rev x.inR (by wr_omega)]
        · rw [show x.inR.reverse.take x.inR.length ++ List.replicate (x.inR.length - x.inR.length) 0 =
              x.inR.reverse by simp]
          -- Recombine opening into single Assn.list pOpening op
          sep_apply (show Assn.list pOpening [x.xR] * Assn.list a1 x.inG1 *
              Assn.list a2 [x.y1] * Assn.list a3 x.inL * Assn.list a4 [x.x1] *
              Assn.list a5 x.inG2.reverse * Assn.list a6 [x.yR] * Assn.list a7 x.inR.reverse =
              Assn.list pOpening op by
            simp only [op, lcRunOutOpeningList, Assn.list_append, List.length_append,
              List.length_cons, List.length_nil, List.length_reverse]
            have h1 : a1 = pOpening + (0 + 1) := by wr_omega
            have h2 : a2 = pOpening + (0 + 1 + x.inG1.length) := by wr_omega
            have h3 : a3 = pOpening + (0 + 1 + x.inG1.length + (0 + 1)) := by wr_omega
            have h4 : a4 = pOpening + (0 + 1 + x.inG1.length + (0 + 1) + x.inL.length) := by wr_omega
            have h5 : a5 = pOpening + (0 + 1 + x.inG1.length + (0 + 1) + x.inL.length + (0 + 1)) := by
              wr_omega
            have h6 : a6 = pOpening + (0 + 1 + x.inG1.length + (0 + 1) + x.inL.length + (0 + 1) +
                x.inG2.length) := by wr_omega
            have h7 : a7 = pOpening + (0 + 1 + x.inG1.length + (0 + 1) + x.inL.length + (0 + 1) +
                x.inG2.length + (0 + 1)) := by wr_omega
            rw [h1, h2, h3, h4, h5, h6, h7])
          sep_step
          -- Zero pPorts
          sep_apply (show Assn.free pPorts x.nVerts = Assn.list pPorts (List.replicate x.nVerts 0) by
            rfl)
          sep_for (fun i (v0 : ℕ) =>
            ⟨[pRectDesc, pSpDesc, x.nVerts, pOpening, pPorts,
              x.x1, x.xR, x.yR, x.y1, pR, pL, x.inR.length, x.inL.length,
              pG1, pG2, x.inG1.length, x.inG2.length,
              a1, i, v0, a2, a3, a4, a5, a6, a7, op.length],
             i ≤ x.nVerts,
             20 * (x.nVerts - i) + 35 * op.length + 40,
             [Assn.list pRectDesc x.rectDesc, Assn.list pSpDesc x.spDesc,
              Assn.list pG1 x.inG1, Assn.list pL x.inL,
              Assn.list pG2 x.inG2, Assn.list pR x.inR,
              Assn.list pOpening op, Assn.list pPorts (List.replicate x.nVerts 0)]⟩) with v0
          · sep_step
          · sep_apply (show Assn.list pPorts (List.replicate x.nVerts 0) =
                Assn.list pPorts (markListMask x.nVerts (op.take 0)) by
              simp [lcRunOut_markListMask_zero])
            sep_for (fun i (v0 : ℕ) =>
              ⟨[pRectDesc, pSpDesc, x.nVerts, pOpening, pPorts,
                x.x1, x.xR, x.yR, x.y1, pR, pL, x.inR.length, x.inL.length,
                pG1, pG2, x.inG1.length, x.inG2.length,
                a1, i, v0, a2, a3, a4, a5, a6, a7, op.length],
               i ≤ op.length,
               20 * (op.length - i) + 10,
               [Assn.list pRectDesc x.rectDesc, Assn.list pSpDesc x.spDesc,
                Assn.list pG1 x.inG1, Assn.list pL x.inL,
                Assn.list pG2 x.inG2, Assn.list pR x.inR,
                Assn.list pOpening op, Assn.list pPorts (markListMask x.nVerts (op.take i))]⟩) with v0
            · have hi : i < op.length := by wr_omega
              have hvi : op[i]'hi < x.nVerts := hopLt _ (List.getElem_mem hi)
              have hML : (markListMask x.nVerts (op.take i)).length = x.nVerts := by
                simp [markListMask]
              sep_step
              sep_step
              rw [lcRunOut_markListMask_append_singleton x.nVerts (op.take i) hvi,
                ← List.take_succ_eq_append_getElem hi]
            · rw [List.take_length]
              sep_run

end MinorDecomp
