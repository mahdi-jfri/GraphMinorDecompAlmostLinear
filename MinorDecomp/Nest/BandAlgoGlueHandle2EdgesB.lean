/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle2EdgesA
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Glue procedures of the band programs: handle cycle-8 outer edges

Builds the 8 outer edge lists `lhRing8Outer03List` (`inO0..inO3`) and `lhRing8Outer47List`
(`inO4..inO7`) of `letterHandleSkelDet` into the shared flat buffer `(pFlat, pOff)` in linear time
via `lcCopySlice3`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

/-! ## 1. `lhRing8Outer03`: outer edges 0..3 + 4 offsets -/

@[expose] public section

/-- Append `lhRing8Outer03List x` (`inO0..inO3`) at `(pFlat, pos)` via 4 calls to `lcCopySlice3`
and write the 4 cumulative offsets at `pOff4`. Returns the updated cursor. -/
wram_def lhRing8Outer03 (copy3 : ℕ)
    (pXb0, pXb1, pYb0, pYb1, pIdx24,
     pW1, phiW1, pS11, phiS11, pW4, phiW4, pS10, phiS10,
     pFlat, pos, pOff4) {
  pwB0 := mem[pIdx24 + 0]; b0p := mem[pIdx24 + 2]
  pwA1 := mem[pIdx24 + 3]; pcA1 := mem[pIdx24 + 4]; b1p := mem[pIdx24 + 5]
  qwA1 := mem[pIdx24 + 6]; qcA1 := mem[pIdx24 + 7]; b2p := mem[pIdx24 + 8]
  pwA0 := mem[pIdx24 + 9]; pcA0 := mem[pIdx24 + 10]; b3p := mem[pIdx24 + 11]
  qcA0 := mem[pIdx24 + 13]; b4p := mem[pIdx24 + 14]
  pos := copy3(pXb0, pwB0, b0p, 1, pW1, 1, phiW1, 1, pXb1, b1p + 1, pwA1 + 1, 1, pFlat, pos)
  mem[pOff4 + 0] := pos
  pos := copy3(pXb1, b1p + 1, pcA1 + 1, 0, pS11, 1, phiS11, 0, pYb1, qcA1, b2p, 0, pFlat, pos)
  mem[pOff4 + 1] := pos
  pos := copy3(pYb1, qwA1, b2p, 1, pW4, 1, phiW4, 1, pXb0, b3p + 1, pwA0 + 1, 1, pFlat, pos)
  mem[pOff4 + 2] := pos
  pos := copy3(pXb0, b3p + 1, pcA0 + 1, 0, pS10, 1, phiS10, 0, pYb0, qcA0, b4p, 0, pFlat, pos)
  mem[pOff4 + 3] := pos
  return pos
}

/-- Input of `lhRing8Outer03` and `lhRing8Outer47`. -/
structure Ring8OuterInput where
  x : HandleRing8Input
  pref : List ℕ

/-- Specification of `lhRing8Outer03`. -/
def lhRing8Outer03Spec (w : ℕ) : Spec Ring8OuterInput where
  pre := fun inp args =>
    let x := inp.x
    let O := lhRing8Outer03List x
    ⨆ (pXb0 : ℕ) (pXb1 : ℕ) (pYb0 : ℕ) (pYb1 : ℕ) (pIdx24 : ℕ)
      (pW1 : ℕ) (pS11 : ℕ) (pW4 : ℕ) (pS10 : ℕ) (pFlat : ℕ) (pOff4 : ℕ),
      ⌜args = [pXb0, pXb1, pYb0, pYb1, pIdx24,
          pW1, x.W1.Φ.length, pS11, (x.S1 1).Φ.length, pW4, x.W4.Φ.length, pS10, (x.S1 0).Φ.length,
          pFlat, inp.pref.length, pOff4] ∧
        x.EndsInBanks ∧
        1 ≤ x.W1.nds.length ∧ x.W1.Φ.length ≤ x.W1.nds.length ∧
        1 ≤ (x.S1 1).nds.length ∧ (x.S1 1).Φ.length ≤ (x.S1 1).nds.length ∧
        1 ≤ x.W4.nds.length ∧ x.W4.Φ.length ≤ x.W4.nds.length ∧
        1 ≤ (x.S1 0).nds.length ∧ (x.S1 0).Φ.length ≤ (x.S1 0).nds.length ∧
        inp.pref.length + O.flatten.length ≤ x.capFlat ∧
        pXb0 + (x.Xb 0).length < 2 ^ w ∧ pXb1 + (x.Xb 1).length < 2 ^ w ∧
        pYb0 + (x.Yb 0).length < 2 ^ w ∧ pYb1 + (x.Yb 1).length < 2 ^ w ∧
        pIdx24 + 24 < 2 ^ w ∧
        pW1 + x.W1.nds.length < 2 ^ w ∧ pS11 + (x.S1 1).nds.length < 2 ^ w ∧
        pW4 + x.W4.nds.length < 2 ^ w ∧ pS10 + (x.S1 0).nds.length < 2 ^ w ∧
        pFlat + x.capFlat < 2 ^ w ∧ pOff4 + 4 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pXb0 (x.Xb 0) * Assn.list pXb1 (x.Xb 1) *
      Assn.list pYb0 (x.Yb 0) * Assn.list pYb1 (x.Yb 1) *
      Assn.list pIdx24 (lhRing8Idx24 x) *
      Assn.list pW1 x.W1.nds * Assn.list pS11 (x.S1 1).nds *
      Assn.list pW4 x.W4.nds * Assn.list pS10 (x.S1 0).nds *
      Assn.list pFlat (inp.pref ++ List.replicate (x.capFlat - inp.pref.length) 0) *
      Assn.free pOff4 4
  post := fun inp args ret =>
    let x := inp.x
    let O := lhRing8Outer03List x
    ⨆ (pXb0 : ℕ) (pXb1 : ℕ) (pYb0 : ℕ) (pYb1 : ℕ) (pIdx24 : ℕ)
      (pW1 : ℕ) (pS11 : ℕ) (pW4 : ℕ) (pS10 : ℕ) (pFlat : ℕ) (pOff4 : ℕ),
      ⌜args = [pXb0, pXb1, pYb0, pYb1, pIdx24,
          pW1, x.W1.Φ.length, pS11, (x.S1 1).Φ.length, pW4, x.W4.Φ.length, pS10, (x.S1 0).Φ.length,
          pFlat, inp.pref.length, pOff4] ∧
        ret = inp.pref.length + O.flatten.length⌝ *
      Assn.list pXb0 (x.Xb 0) * Assn.list pXb1 (x.Xb 1) *
      Assn.list pYb0 (x.Yb 0) * Assn.list pYb1 (x.Yb 1) *
      Assn.list pIdx24 (lhRing8Idx24 x) *
      Assn.list pW1 x.W1.nds * Assn.list pS11 (x.S1 1).nds *
      Assn.list pW4 x.W4.nds * Assn.list pS10 (x.S1 0).nds *
      Assn.list pFlat ((inp.pref ++ O.flatten) ++
        List.replicate (x.capFlat - (inp.pref.length + O.flatten.length)) 0) *
      Assn.list pOff4 (lhEdgeOffsAfter inp.pref.length O)

/-- Cost of `lhRing8Outer03`: linear in `(lhRing8Outer03List x).flatten.length`. -/
def lhRing8Outer03Cost (x : HandleRing8Input) : ℕ :=
  60 * (lhRing8Outer03List x).flatten.length + 1500

end

private lemma list_set4_eq'' (a0 a1 a2 a3 : ℕ) :
    ((((List.replicate 4 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3 = [a0, a1, a2, a3] := rfl

private lemma outerF_len {P Q nds : List ℕ} {phiLen t bp e bq : ℕ}
    (hp1 : bp + 1 ≤ P.length) (hp2 : t + 1 ≤ P.length)
    (hn1 : 1 ≤ nds.length) (hn2 : phiLen ≤ nds.length)
    (hq1 : e ≤ Q.length) (hq2 : bq ≤ Q.length) :
    (lcSlice P (bp + 1) (t + 1) ++ (nds.drop 1).take (phiLen - 1) ++ lcSlice Q e bq).reverse.length =
      (bq - e) + (phiLen - 1) + ((t + 1) - (bp + 1)) := by
  have h1 := lcSlice_length hp1 hp2
  have h2 : ((nds.drop 1).take (phiLen - 1)).length = phiLen - 1 := by simp; wr_omega
  have h3 := lcSlice_length hq1 hq2
  simp only [List.length_reverse, List.length_append, h1, h2, h3]; wr_omega

private lemma outerB_len {P Q nds : List ℕ} {phiLen t bp e bq : ℕ}
    (hp1 : bp + 1 ≤ P.length) (hp2 : t + 1 ≤ P.length)
    (hn1 : 1 ≤ nds.length) (hn2 : phiLen ≤ nds.length)
    (hq1 : e ≤ Q.length) (hq2 : bq ≤ Q.length) :
    (lcSlice P (bp + 1) (t + 1) ++ (nds.drop 1).take (phiLen - 1) ++ lcSlice Q e bq).length =
      ((t + 1) - (bp + 1)) + (phiLen - 1) + (bq - e) := by
  have h1 := lcSlice_length hp1 hp2
  have h2 : ((nds.drop 1).take (phiLen - 1)).length = phiLen - 1 := by simp; wr_omega
  have h3 := lcSlice_length hq1 hq2
  simp only [List.length_append, h1, h2, h3]

set_option maxHeartbeats 8000000 in
public theorem lhRing8Outer03_meets {w : ℕ} {p : Program} {fn copy3 : ℕ}
    (hp : p.procs[fn]? = some (lhRing8Outer03 copy3))
    (hc3 : Meets w p copy3 ((lcCopySlice3Spec w).withCost fun x _ => lcCopySlice3Cost x)) :
    Meets w p fn ((lhRing8Outer03Spec w).withCost fun inp _ => lhRing8Outer03Cost inp.x) := by
  sep_enter inp with hends hW1a hW1b hS11a hS11b hW4a hW4b hS10a hS10b hcap
    hpXb0 hpXb1 hpYb0 hpYb1 hpI24 hpW1 hpS11 hpW4 hpS10 hpF hpO hw
  rcases inp with ⟨x, pref⟩
  rcases x with ⟨rc, Xb, Yb, inG1, inG2, inG3, inG4, W1, W2, W3, W4, S1, S2, capFlat⟩
  dsimp only [lhRing8Outer03Cost, lhRing8Outer03List, lhRing8Idx24,
    HandleRing8Input.EndsInBanks] at *
  rcases hends with ⟨heW1, heS20, hsW1, hsS11, heW4, heS11, hsW4, hsS10,
    heW3, heS10, hsW3, hsS21, heW2, heS21, hsW2, hsS20⟩
  have hpwB0 := List.idxOf_lt_length_of_mem heW1
  have hpcB0 := List.idxOf_lt_length_of_mem heS20
  have hpwA1 := List.idxOf_lt_length_of_mem hsW1
  have hpcA1 := List.idxOf_lt_length_of_mem hsS11
  have hqwA1 := List.idxOf_lt_length_of_mem heW4
  have hqcA1 := List.idxOf_lt_length_of_mem heS11
  have hpwA0 := List.idxOf_lt_length_of_mem hsW4
  have hpcA0 := List.idxOf_lt_length_of_mem hsS10
  have hqwA0 := List.idxOf_lt_length_of_mem heW3
  have hqcA0 := List.idxOf_lt_length_of_mem heS10
  wr_set vpwB0 := (Xb 0).idxOf (lhEnd W1); wr_set vb0 := max vpwB0 ((Xb 0).idxOf (lhEnd (S2 0)))
  wr_set vpwA1 := (Xb 1).idxOf (lhStart W1); wr_set vpcA1 := (Xb 1).idxOf (lhStart (S1 1))
  wr_set vb1 := min vpwA1 vpcA1
  wr_set vqwA1 := (Yb 1).idxOf (lhEnd W4); wr_set vqcA1 := (Yb 1).idxOf (lhEnd (S1 1))
  wr_set vb2 := max vqwA1 vqcA1
  wr_set vpwA0 := (Xb 0).idxOf (lhStart W4); wr_set vpcA0 := (Xb 0).idxOf (lhStart (S1 0))
  wr_set vb3 := min vpwA0 vpcA0
  wr_set vqcA0 := (Yb 0).idxOf (lhEnd (S1 0)); wr_set vb4 := max ((Yb 0).idxOf (lhEnd W3)) vqcA0
  have hb0 : vb0 < (Xb 0).length := max_lt hpwB0 hpcB0
  have hb1 : vb1 < (Xb 1).length := lt_of_le_of_lt (Nat.min_le_left _ _) hpwA1
  have hb2 : vb2 < (Yb 1).length := max_lt hqwA1 hqcA1
  have hb3 : vb3 < (Xb 0).length := lt_of_le_of_lt (Nat.min_le_left _ _) hpwA0
  have hb4 : vb4 < (Yb 0).length := max_lt hqwA0 hqcA0
  wr_set o0 := (lcSlice (Xb 1) (vb1 + 1) (vpwA1 + 1) ++ lhMid W1 ++ lcSlice (Xb 0) vpwB0 vb0).reverse
  wr_set o1 := lcSlice (Xb 1) (vb1 + 1) (vpcA1 + 1) ++ lhMid (S1 1) ++ lcSlice (Yb 1) vqcA1 vb2
  wr_set o2 := (lcSlice (Xb 0) (vb3 + 1) (vpwA0 + 1) ++ lhMid W4 ++ lcSlice (Yb 1) vqwA1 vb2).reverse
  wr_set o3 := lcSlice (Xb 0) (vb3 + 1) (vpcA0 + 1) ++ lhMid (S1 0) ++ lcSlice (Yb 0) vqcA0 vb4
  have ho0Eq : lcOptRevSlice (Xb 0) vpwB0 vb0 1 ++ lcOptRevSlice W1.nds 1 W1.Φ.length 1 ++
      lcOptRevSlice (Xb 1) (vb1 + 1) (vpwA1 + 1) 1 = o0 :=
    (lhOuterF_eq_optRev (Xb 1) (Xb 0) W1.nds W1.Φ.length vpwA1 vb1 vpwB0 vb0).symm
  have ho1Eq : lcOptRevSlice (Xb 1) (vb1 + 1) (vpcA1 + 1) 0 ++
      lcOptRevSlice (S1 1).nds 1 (S1 1).Φ.length 0 ++ lcOptRevSlice (Yb 1) vqcA1 vb2 0 = o1 :=
    (lhOuterB_eq_optRev (Xb 1) (Yb 1) (S1 1).nds (S1 1).Φ.length vpcA1 vb1 vqcA1 vb2).symm
  have ho2Eq : lcOptRevSlice (Yb 1) vqwA1 vb2 1 ++ lcOptRevSlice W4.nds 1 W4.Φ.length 1 ++
      lcOptRevSlice (Xb 0) (vb3 + 1) (vpwA0 + 1) 1 = o2 :=
    (lhOuterF_eq_optRev (Xb 0) (Yb 1) W4.nds W4.Φ.length vpwA0 vb3 vqwA1 vb2).symm
  have ho3Eq : lcOptRevSlice (Xb 0) (vb3 + 1) (vpcA0 + 1) 0 ++
      lcOptRevSlice (S1 0).nds 1 (S1 0).Φ.length 0 ++ lcOptRevSlice (Yb 0) vqcA0 vb4 0 = o3 :=
    (lhOuterB_eq_optRev (Xb 0) (Yb 0) (S1 0).nds (S1 0).Φ.length vpcA0 vb3 vqcA0 vb4).symm
  have ho0L : o0.length = (vb0 - vpwB0) + (W1.Φ.length - 1) + ((vpwA1 + 1) - (vb1 + 1)) :=
    outerF_len (by wr_omega) (by wr_omega) hW1a hW1b (by wr_omega) (by wr_omega)
  have ho1L : o1.length = ((vpcA1 + 1) - (vb1 + 1)) + ((S1 1).Φ.length - 1) + (vb2 - vqcA1) :=
    outerB_len (by wr_omega) (by wr_omega) hS11a hS11b (by wr_omega) (by wr_omega)
  have ho2L : o2.length = (vb2 - vqwA1) + (W4.Φ.length - 1) + ((vpwA0 + 1) - (vb3 + 1)) :=
    outerF_len (by wr_omega) (by wr_omega) hW4a hW4b (by wr_omega) (by wr_omega)
  have ho3L : o3.length = ((vpcA0 + 1) - (vb3 + 1)) + ((S1 0).Φ.length - 1) + (vb4 - vqcA0) :=
    outerB_len (by wr_omega) (by wr_omega) hS10a hS10b (by wr_omega) (by wr_omega)
  have hOL : [o0, o1, o2, o3].flatten.length = o0.length + o1.length + o2.length + o3.length := by
    simp; wr_omega
  sep_step; subst pwB0; sep_step; subst b0p
  sep_step; subst pwA1; sep_step; subst pcA1; sep_step; subst b1p
  sep_step; subst qwA1; sep_step; subst qcA1; sep_step; subst b2p
  sep_step; subst pwA0; sep_step; subst pcA0; sep_step; subst b3p
  sep_step; subst qcA0; sep_step; subst b4p
  sep_apply (show Assn.free pOff4 4 = Assn.list pOff4 (List.replicate 4 0) from rfl)
  -- o0
  sep_step from (⟨Xb 0, vpwB0, vb0, 1, W1.nds, 1, W1.Φ.length, 1,
    Xb 1, vb1 + 1, vpwA1 + 1, 1, pref, capFlat⟩ : CopySlice3Input)
  rw [ho0Eq] at *
  have hp0 : pos = (pref ++ o0).length := by assumption
  subst hp0; sep_step
  -- o1
  sep_step from (⟨Xb 1, vb1 + 1, vpcA1 + 1, 0, (S1 1).nds, 1, (S1 1).Φ.length, 0,
    Yb 1, vqcA1, vb2, 0, pref ++ o0, capFlat⟩ : CopySlice3Input)
  rw [ho1Eq] at *
  have hp1 : pos = (pref ++ o0 ++ o1).length := by assumption
  subst hp1; sep_step
  -- o2
  sep_step from (⟨Yb 1, vqwA1, vb2, 1, W4.nds, 1, W4.Φ.length, 1,
    Xb 0, vb3 + 1, vpwA0 + 1, 1, pref ++ o0 ++ o1, capFlat⟩ : CopySlice3Input)
  rw [ho2Eq] at *
  have hp2 : pos = (pref ++ o0 ++ o1 ++ o2).length := by assumption
  subst hp2; sep_step
  -- o3
  sep_step from (⟨Xb 0, vb3 + 1, vpcA0 + 1, 0, (S1 0).nds, 1, (S1 0).Φ.length, 0,
    Yb 0, vqcA0, vb4, 0, pref ++ o0 ++ o1 ++ o2, capFlat⟩ : CopySlice3Input)
  rw [ho3Eq] at *
  have hp3 : pos = (pref ++ o0 ++ o1 ++ o2 ++ o3).length := by assumption
  subst hp3; sep_step
  rw [list_set4_eq'']
  have hflatEq : pref ++ o0 ++ o1 ++ o2 ++ o3 = pref ++ [o0, o1, o2, o3].flatten := by
    simp [List.append_assoc]
  have hlenEq : (pref ++ [o0, o1, o2, o3].flatten).length =
      pref.length + [o0, o1, o2, o3].flatten.length := List.length_append
  have hoffsEq : [(pref ++ o0).length, (pref ++ o0 ++ o1).length, (pref ++ o0 ++ o1 ++ o2).length,
      (pref ++ o0 ++ o1 ++ o2 ++ o3).length] =
      lhEdgeOffsAfter pref.length [o0, o1, o2, o3] := by
    simp [lhEdgeOffsAfter, Nat.add_assoc]
  rw [hoffsEq, hflatEq, hlenEq]
  dsimp only [lcCopySlice3Cost, lcCopySliceCost]
  sep_run

/-! ## 2. `lhRing8Outer47`: outer edges 4..7 + 4 offsets -/

@[expose] public section

/-- Append `lhRing8Outer47List x` (`inO4..inO7`) at `(pFlat, pos)` via 4 calls to `lcCopySlice3`
and write the 4 cumulative offsets at `pOff4`. Returns the updated cursor. -/
wram_def lhRing8Outer47 (copy3 : ℕ)
    (pXb0, pXb1, pYb0, pYb1, pIdx24,
     pW3, phiW3, pS21, phiS21, pW2, phiW2, pS20, phiS20,
     pFlat, pos, pOff4) {
  pcB0 := mem[pIdx24 + 1]; b0p := mem[pIdx24 + 2]
  qwA0 := mem[pIdx24 + 12]; b4p := mem[pIdx24 + 14]
  qwB1 := mem[pIdx24 + 15]; qcB1 := mem[pIdx24 + 16]; b5p := mem[pIdx24 + 17]
  pwB1 := mem[pIdx24 + 18]; pcB1 := mem[pIdx24 + 19]; b6p := mem[pIdx24 + 20]
  qwB0 := mem[pIdx24 + 21]; qcB0 := mem[pIdx24 + 22]; b7p := mem[pIdx24 + 23]
  pos := copy3(pYb0, qwA0, b4p, 1, pW3, 1, phiW3, 1, pYb1, b5p + 1, qwB1 + 1, 1, pFlat, pos)
  mem[pOff4 + 0] := pos
  pos := copy3(pYb1, b5p + 1, qcB1 + 1, 0, pS21, 1, phiS21, 0, pXb1, pcB1, b6p, 0, pFlat, pos)
  mem[pOff4 + 1] := pos
  pos := copy3(pXb1, pwB1, b6p, 1, pW2, 1, phiW2, 1, pYb0, b7p + 1, qwB0 + 1, 1, pFlat, pos)
  mem[pOff4 + 2] := pos
  pos := copy3(pYb0, b7p + 1, qcB0 + 1, 0, pS20, 1, phiS20, 0, pXb0, pcB0, b0p, 0, pFlat, pos)
  mem[pOff4 + 3] := pos
  return pos
}

/-- Specification of `lhRing8Outer47`. -/
def lhRing8Outer47Spec (w : ℕ) : Spec Ring8OuterInput where
  pre := fun inp args =>
    let x := inp.x
    let O := lhRing8Outer47List x
    ⨆ (pXb0 : ℕ) (pXb1 : ℕ) (pYb0 : ℕ) (pYb1 : ℕ) (pIdx24 : ℕ)
      (pW3 : ℕ) (pS21 : ℕ) (pW2 : ℕ) (pS20 : ℕ) (pFlat : ℕ) (pOff4 : ℕ),
      ⌜args = [pXb0, pXb1, pYb0, pYb1, pIdx24,
          pW3, x.W3.Φ.length, pS21, (x.S2 1).Φ.length, pW2, x.W2.Φ.length, pS20, (x.S2 0).Φ.length,
          pFlat, inp.pref.length, pOff4] ∧
        x.EndsInBanks ∧
        1 ≤ x.W3.nds.length ∧ x.W3.Φ.length ≤ x.W3.nds.length ∧
        1 ≤ (x.S2 1).nds.length ∧ (x.S2 1).Φ.length ≤ (x.S2 1).nds.length ∧
        1 ≤ x.W2.nds.length ∧ x.W2.Φ.length ≤ x.W2.nds.length ∧
        1 ≤ (x.S2 0).nds.length ∧ (x.S2 0).Φ.length ≤ (x.S2 0).nds.length ∧
        inp.pref.length + O.flatten.length ≤ x.capFlat ∧
        pXb0 + (x.Xb 0).length < 2 ^ w ∧ pXb1 + (x.Xb 1).length < 2 ^ w ∧
        pYb0 + (x.Yb 0).length < 2 ^ w ∧ pYb1 + (x.Yb 1).length < 2 ^ w ∧
        pIdx24 + 24 < 2 ^ w ∧
        pW3 + x.W3.nds.length < 2 ^ w ∧ pS21 + (x.S2 1).nds.length < 2 ^ w ∧
        pW2 + x.W2.nds.length < 2 ^ w ∧ pS20 + (x.S2 0).nds.length < 2 ^ w ∧
        pFlat + x.capFlat < 2 ^ w ∧ pOff4 + 4 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pXb0 (x.Xb 0) * Assn.list pXb1 (x.Xb 1) *
      Assn.list pYb0 (x.Yb 0) * Assn.list pYb1 (x.Yb 1) *
      Assn.list pIdx24 (lhRing8Idx24 x) *
      Assn.list pW3 x.W3.nds * Assn.list pS21 (x.S2 1).nds *
      Assn.list pW2 x.W2.nds * Assn.list pS20 (x.S2 0).nds *
      Assn.list pFlat (inp.pref ++ List.replicate (x.capFlat - inp.pref.length) 0) *
      Assn.free pOff4 4
  post := fun inp args ret =>
    let x := inp.x
    let O := lhRing8Outer47List x
    ⨆ (pXb0 : ℕ) (pXb1 : ℕ) (pYb0 : ℕ) (pYb1 : ℕ) (pIdx24 : ℕ)
      (pW3 : ℕ) (pS21 : ℕ) (pW2 : ℕ) (pS20 : ℕ) (pFlat : ℕ) (pOff4 : ℕ),
      ⌜args = [pXb0, pXb1, pYb0, pYb1, pIdx24,
          pW3, x.W3.Φ.length, pS21, (x.S2 1).Φ.length, pW2, x.W2.Φ.length, pS20, (x.S2 0).Φ.length,
          pFlat, inp.pref.length, pOff4] ∧
        ret = inp.pref.length + O.flatten.length⌝ *
      Assn.list pXb0 (x.Xb 0) * Assn.list pXb1 (x.Xb 1) *
      Assn.list pYb0 (x.Yb 0) * Assn.list pYb1 (x.Yb 1) *
      Assn.list pIdx24 (lhRing8Idx24 x) *
      Assn.list pW3 x.W3.nds * Assn.list pS21 (x.S2 1).nds *
      Assn.list pW2 x.W2.nds * Assn.list pS20 (x.S2 0).nds *
      Assn.list pFlat ((inp.pref ++ O.flatten) ++
        List.replicate (x.capFlat - (inp.pref.length + O.flatten.length)) 0) *
      Assn.list pOff4 (lhEdgeOffsAfter inp.pref.length O)

/-- Cost of `lhRing8Outer47`: linear in `(lhRing8Outer47List x).flatten.length`. -/
def lhRing8Outer47Cost (x : HandleRing8Input) : ℕ :=
  60 * (lhRing8Outer47List x).flatten.length + 1500

end

set_option maxHeartbeats 8000000 in
public theorem lhRing8Outer47_meets {w : ℕ} {p : Program} {fn copy3 : ℕ}
    (hp : p.procs[fn]? = some (lhRing8Outer47 copy3))
    (hc3 : Meets w p copy3 ((lcCopySlice3Spec w).withCost fun x _ => lcCopySlice3Cost x)) :
    Meets w p fn ((lhRing8Outer47Spec w).withCost fun inp _ => lhRing8Outer47Cost inp.x) := by
  sep_enter inp with hends hW3a hW3b hS21a hS21b hW2a hW2b hS20a hS20b hcap
    hpXb0 hpXb1 hpYb0 hpYb1 hpI24 hpW3 hpS21 hpW2 hpS20 hpF hpO hw
  rcases inp with ⟨x, pref⟩
  rcases x with ⟨rc, Xb, Yb, inG1, inG2, inG3, inG4, W1, W2, W3, W4, S1, S2, capFlat⟩
  dsimp only [lhRing8Outer47Cost, lhRing8Outer47List, lhRing8Idx24,
    HandleRing8Input.EndsInBanks] at *
  rcases hends with ⟨heW1, heS20, hsW1, hsS11, heW4, heS11, hsW4, hsS10,
    heW3, heS10, hsW3, hsS21, heW2, heS21, hsW2, hsS20⟩
  have hpwB0 := List.idxOf_lt_length_of_mem heW1
  have hpcB0 := List.idxOf_lt_length_of_mem heS20
  have hqwA0 := List.idxOf_lt_length_of_mem heW3
  have hqcA0 := List.idxOf_lt_length_of_mem heS10
  have hqwB1 := List.idxOf_lt_length_of_mem hsW3
  have hqcB1 := List.idxOf_lt_length_of_mem hsS21
  have hpwB1 := List.idxOf_lt_length_of_mem heW2
  have hpcB1 := List.idxOf_lt_length_of_mem heS21
  have hqwB0 := List.idxOf_lt_length_of_mem hsW2
  have hqcB0 := List.idxOf_lt_length_of_mem hsS20
  wr_set vpcB0 := (Xb 0).idxOf (lhEnd (S2 0)); wr_set vb0 := max ((Xb 0).idxOf (lhEnd W1)) vpcB0
  wr_set vqwA0 := (Yb 0).idxOf (lhEnd W3); wr_set vb4 := max vqwA0 ((Yb 0).idxOf (lhEnd (S1 0)))
  wr_set vqwB1 := (Yb 1).idxOf (lhStart W3); wr_set vqcB1 := (Yb 1).idxOf (lhStart (S2 1))
  wr_set vb5 := min vqwB1 vqcB1
  wr_set vpwB1 := (Xb 1).idxOf (lhEnd W2); wr_set vpcB1 := (Xb 1).idxOf (lhEnd (S2 1))
  wr_set vb6 := max vpwB1 vpcB1
  wr_set vqwB0 := (Yb 0).idxOf (lhStart W2); wr_set vqcB0 := (Yb 0).idxOf (lhStart (S2 0))
  wr_set vb7 := min vqwB0 vqcB0
  have hb0 : vb0 < (Xb 0).length := max_lt hpwB0 hpcB0
  have hb4 : vb4 < (Yb 0).length := max_lt hqwA0 hqcA0
  have hb5 : vb5 < (Yb 1).length := lt_of_le_of_lt (Nat.min_le_left _ _) hqwB1
  have hb6 : vb6 < (Xb 1).length := max_lt hpwB1 hpcB1
  have hb7 : vb7 < (Yb 0).length := lt_of_le_of_lt (Nat.min_le_left _ _) hqwB0
  wr_set o4 := (lcSlice (Yb 1) (vb5 + 1) (vqwB1 + 1) ++ lhMid W3 ++ lcSlice (Yb 0) vqwA0 vb4).reverse
  wr_set o5 := lcSlice (Yb 1) (vb5 + 1) (vqcB1 + 1) ++ lhMid (S2 1) ++ lcSlice (Xb 1) vpcB1 vb6
  wr_set o6 := (lcSlice (Yb 0) (vb7 + 1) (vqwB0 + 1) ++ lhMid W2 ++ lcSlice (Xb 1) vpwB1 vb6).reverse
  wr_set o7 := lcSlice (Yb 0) (vb7 + 1) (vqcB0 + 1) ++ lhMid (S2 0) ++ lcSlice (Xb 0) vpcB0 vb0
  have ho4Eq : lcOptRevSlice (Yb 0) vqwA0 vb4 1 ++ lcOptRevSlice W3.nds 1 W3.Φ.length 1 ++
      lcOptRevSlice (Yb 1) (vb5 + 1) (vqwB1 + 1) 1 = o4 :=
    (lhOuterF_eq_optRev (Yb 1) (Yb 0) W3.nds W3.Φ.length vqwB1 vb5 vqwA0 vb4).symm
  have ho5Eq : lcOptRevSlice (Yb 1) (vb5 + 1) (vqcB1 + 1) 0 ++
      lcOptRevSlice (S2 1).nds 1 (S2 1).Φ.length 0 ++ lcOptRevSlice (Xb 1) vpcB1 vb6 0 = o5 :=
    (lhOuterB_eq_optRev (Yb 1) (Xb 1) (S2 1).nds (S2 1).Φ.length vqcB1 vb5 vpcB1 vb6).symm
  have ho6Eq : lcOptRevSlice (Xb 1) vpwB1 vb6 1 ++ lcOptRevSlice W2.nds 1 W2.Φ.length 1 ++
      lcOptRevSlice (Yb 0) (vb7 + 1) (vqwB0 + 1) 1 = o6 :=
    (lhOuterF_eq_optRev (Yb 0) (Xb 1) W2.nds W2.Φ.length vqwB0 vb7 vpwB1 vb6).symm
  have ho7Eq : lcOptRevSlice (Yb 0) (vb7 + 1) (vqcB0 + 1) 0 ++
      lcOptRevSlice (S2 0).nds 1 (S2 0).Φ.length 0 ++ lcOptRevSlice (Xb 0) vpcB0 vb0 0 = o7 :=
    (lhOuterB_eq_optRev (Yb 0) (Xb 0) (S2 0).nds (S2 0).Φ.length vqcB0 vb7 vpcB0 vb0).symm
  have ho4L : o4.length = (vb4 - vqwA0) + (W3.Φ.length - 1) + ((vqwB1 + 1) - (vb5 + 1)) :=
    outerF_len (by wr_omega) (by wr_omega) hW3a hW3b (by wr_omega) (by wr_omega)
  have ho5L : o5.length = ((vqcB1 + 1) - (vb5 + 1)) + ((S2 1).Φ.length - 1) + (vb6 - vpcB1) :=
    outerB_len (by wr_omega) (by wr_omega) hS21a hS21b (by wr_omega) (by wr_omega)
  have ho6L : o6.length = (vb6 - vpwB1) + (W2.Φ.length - 1) + ((vqwB0 + 1) - (vb7 + 1)) :=
    outerF_len (by wr_omega) (by wr_omega) hW2a hW2b (by wr_omega) (by wr_omega)
  have ho7L : o7.length = ((vqcB0 + 1) - (vb7 + 1)) + ((S2 0).Φ.length - 1) + (vb0 - vpcB0) :=
    outerB_len (by wr_omega) (by wr_omega) hS20a hS20b (by wr_omega) (by wr_omega)
  have hOL : [o4, o5, o6, o7].flatten.length = o4.length + o5.length + o6.length + o7.length := by
    simp; wr_omega
  sep_step; subst pcB0; sep_step; subst b0p
  sep_step; subst qwA0; sep_step; subst b4p
  sep_step; subst qwB1; sep_step; subst qcB1; sep_step; subst b5p
  sep_step; subst pwB1; sep_step; subst pcB1; sep_step; subst b6p
  sep_step; subst qwB0; sep_step; subst qcB0; sep_step; subst b7p
  sep_apply (show Assn.free pOff4 4 = Assn.list pOff4 (List.replicate 4 0) from rfl)
  -- o4
  sep_step from (⟨Yb 0, vqwA0, vb4, 1, W3.nds, 1, W3.Φ.length, 1,
    Yb 1, vb5 + 1, vqwB1 + 1, 1, pref, capFlat⟩ : CopySlice3Input)
  rw [ho4Eq] at *
  have hp4 : pos = (pref ++ o4).length := by assumption
  subst hp4; sep_step
  -- o5
  sep_step from (⟨Yb 1, vb5 + 1, vqcB1 + 1, 0, (S2 1).nds, 1, (S2 1).Φ.length, 0,
    Xb 1, vpcB1, vb6, 0, pref ++ o4, capFlat⟩ : CopySlice3Input)
  rw [ho5Eq] at *
  have hp5 : pos = (pref ++ o4 ++ o5).length := by assumption
  subst hp5; sep_step
  -- o6
  sep_step from (⟨Xb 1, vpwB1, vb6, 1, W2.nds, 1, W2.Φ.length, 1,
    Yb 0, vb7 + 1, vqwB0 + 1, 1, pref ++ o4 ++ o5, capFlat⟩ : CopySlice3Input)
  rw [ho6Eq] at *
  have hp6 : pos = (pref ++ o4 ++ o5 ++ o6).length := by assumption
  subst hp6; sep_step
  -- o7
  sep_step from (⟨Yb 0, vb7 + 1, vqcB0 + 1, 0, (S2 0).nds, 1, (S2 0).Φ.length, 0,
    Xb 0, vpcB0, vb0, 0, pref ++ o4 ++ o5 ++ o6, capFlat⟩ : CopySlice3Input)
  rw [ho7Eq] at *
  have hp7 : pos = (pref ++ o4 ++ o5 ++ o6 ++ o7).length := by assumption
  subst hp7; sep_step
  rw [list_set4_eq'']
  have hflatEq : pref ++ o4 ++ o5 ++ o6 ++ o7 = pref ++ [o4, o5, o6, o7].flatten := by
    simp [List.append_assoc]
  have hlenEq : (pref ++ [o4, o5, o6, o7].flatten).length =
      pref.length + [o4, o5, o6, o7].flatten.length := List.length_append
  have hoffsEq : [(pref ++ o4).length, (pref ++ o4 ++ o5).length, (pref ++ o4 ++ o5 ++ o6).length,
      (pref ++ o4 ++ o5 ++ o6 ++ o7).length] =
      lhEdgeOffsAfter pref.length [o4, o5, o6, o7] := by
    simp [lhEdgeOffsAfter, Nat.add_assoc]
  rw [hoffsEq, hflatEq, hlenEq]
  dsimp only [lcCopySlice3Cost, lcCopySliceCost]
  sep_run

end MinorDecomp
