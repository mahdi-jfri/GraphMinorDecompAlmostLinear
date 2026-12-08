/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle2EdgesA
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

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

set_option maxHeartbeats 1500000 in
public theorem lhRing8Outer03_meets {w : ℕ} {p : Program} {fn copy3 : ℕ}
    (hp : p.procs[fn]? = some (lhRing8Outer03 copy3))
    (hc3 : Meets w p copy3 ((lcCopySlice3Spec w).withCost fun x _ => lcCopySlice3Cost x)) :
    Meets w p fn ((lhRing8Outer03Spec w).withCost fun inp _ => lhRing8Outer03Cost inp.x) := by
  sep_enter inp with hends hW1a hW1b hS11a hS11b hW4a hW4b hS10a hS10b hcap
    hpXb0 hpXb1 hpYb0 hpYb1 hpI24 hpW1 hpS11 hpW4 hpS10 hpF hpO hw
  rcases inp with ⟨x, pref⟩
  dsimp only [lhRing8Outer03Cost] at *
  have heW1 := hends.1; have heS20 := hends.2.1; have hsW1 := hends.2.2.1
  have hsS11 := hends.2.2.2.1; have h4 := hends.2.2.2.2
  have heW4 := h4.1; have heS11 := h4.2.1; have hsW4 := h4.2.2.1; have hsS10 := h4.2.2.2.1
  have h8 := h4.2.2.2.2; have heW3 := h8.1; have heS10 := h8.2.1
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
  clear heW1 heS20 hsW1 hsS11 h4 heW4 heS11 hsW4 hsS10 h8 heW3 heS10 hends
  wr_set vpwB0 := (x.Xb 0).idxOf (lhEnd x.W1) with hvpwB0
  wr_set vb0 := max vpwB0 ((x.Xb 0).idxOf (lhEnd (x.S2 0))) with hvb0
  wr_set vpwA1 := (x.Xb 1).idxOf (lhStart x.W1) with hvpwA1
  wr_set vpcA1 := (x.Xb 1).idxOf (lhStart (x.S1 1)) with hvpcA1
  wr_set vb1 := min vpwA1 vpcA1 with hvb1
  wr_set vqwA1 := (x.Yb 1).idxOf (lhEnd x.W4) with hvqwA1
  wr_set vqcA1 := (x.Yb 1).idxOf (lhEnd (x.S1 1)) with hvqcA1
  wr_set vb2 := max vqwA1 vqcA1 with hvb2
  wr_set vpwA0 := (x.Xb 0).idxOf (lhStart x.W4) with hvpwA0
  wr_set vpcA0 := (x.Xb 0).idxOf (lhStart (x.S1 0)) with hvpcA0
  wr_set vb3 := min vpwA0 vpcA0 with hvb3
  wr_set vqcA0 := (x.Yb 0).idxOf (lhEnd (x.S1 0)) with hvqcA0
  wr_set vb4 := max ((x.Yb 0).idxOf (lhEnd x.W3)) vqcA0 with hvb4
  have hb0 : vb0 < (x.Xb 0).length := max_lt hpwB0 hpcB0
  have hb1 : vb1 < (x.Xb 1).length := lt_of_le_of_lt (Nat.min_le_left _ _) hpwA1
  have hb2 : vb2 < (x.Yb 1).length := max_lt hqwA1 hqcA1
  have hb3 : vb3 < (x.Xb 0).length := lt_of_le_of_lt (Nat.min_le_left _ _) hpwA0
  have hb4 : vb4 < (x.Yb 0).length := max_lt hqwA0 hqcA0
  have hle_b0 : vpwB0 ≤ vb0 := le_max_left _ _
  have hle_b1w : vb1 ≤ vpwA1 := Nat.min_le_left _ _
  have hle_b1c : vb1 ≤ vpcA1 := Nat.min_le_right _ _
  have hle_b2w : vqwA1 ≤ vb2 := le_max_left _ _
  have hle_b2c : vqcA1 ≤ vb2 := le_max_right _ _
  have hle_b3w : vb3 ≤ vpwA0 := Nat.min_le_left _ _
  have hle_b3c : vb3 ≤ vpcA0 := Nat.min_le_right _ _
  have hle_b4 : vqcA0 ≤ vb4 := le_max_right _ _
  wr_set o0 := (lcSlice (x.Xb 1) (vb1 + 1) (vpwA1 + 1) ++ lhMid x.W1 ++ lcSlice (x.Xb 0) vpwB0 vb0).reverse
  wr_set o1 := lcSlice (x.Xb 1) (vb1 + 1) (vpcA1 + 1) ++ lhMid (x.S1 1) ++ lcSlice (x.Yb 1) vqcA1 vb2
  wr_set o2 := (lcSlice (x.Xb 0) (vb3 + 1) (vpwA0 + 1) ++ lhMid x.W4 ++ lcSlice (x.Yb 1) vqwA1 vb2).reverse
  wr_set o3 := lcSlice (x.Xb 0) (vb3 + 1) (vpcA0 + 1) ++ lhMid (x.S1 0) ++ lcSlice (x.Yb 0) vqcA0 vb4
  have hOeq : lhRing8Outer03List x = [o0, o1, o2, o3] := rfl
  have ho0Eq : lcOptRevSlice (x.Xb 0) vpwB0 vb0 1 ++ lcOptRevSlice x.W1.nds 1 x.W1.Φ.length 1 ++
      lcOptRevSlice (x.Xb 1) (vb1 + 1) (vpwA1 + 1) 1 = o0 :=
    (lhOuterF_eq_optRev (x.Xb 1) (x.Xb 0) x.W1.nds x.W1.Φ.length vpwA1 vb1 vpwB0 vb0).symm
  have ho1Eq : lcOptRevSlice (x.Xb 1) (vb1 + 1) (vpcA1 + 1) 0 ++
      lcOptRevSlice (x.S1 1).nds 1 (x.S1 1).Φ.length 0 ++ lcOptRevSlice (x.Yb 1) vqcA1 vb2 0 = o1 :=
    (lhOuterB_eq_optRev (x.Xb 1) (x.Yb 1) (x.S1 1).nds (x.S1 1).Φ.length vpcA1 vb1 vqcA1 vb2).symm
  have ho2Eq : lcOptRevSlice (x.Yb 1) vqwA1 vb2 1 ++ lcOptRevSlice x.W4.nds 1 x.W4.Φ.length 1 ++
      lcOptRevSlice (x.Xb 0) (vb3 + 1) (vpwA0 + 1) 1 = o2 :=
    (lhOuterF_eq_optRev (x.Xb 0) (x.Yb 1) x.W4.nds x.W4.Φ.length vpwA0 vb3 vqwA1 vb2).symm
  have ho3Eq : lcOptRevSlice (x.Xb 0) (vb3 + 1) (vpcA0 + 1) 0 ++
      lcOptRevSlice (x.S1 0).nds 1 (x.S1 0).Φ.length 0 ++ lcOptRevSlice (x.Yb 0) vqcA0 vb4 0 = o3 :=
    (lhOuterB_eq_optRev (x.Xb 0) (x.Yb 0) (x.S1 0).nds (x.S1 0).Φ.length vpcA0 vb3 vqcA0 vb4).symm
  have ho0L : o0.length = (vb0 - vpwB0) + (x.W1.Φ.length - 1) + ((vpwA1 + 1) - (vb1 + 1)) :=
    outerF_len (by wr_omega) (by wr_omega) hW1a hW1b (by wr_omega) (by wr_omega)
  have ho1L : o1.length = ((vpcA1 + 1) - (vb1 + 1)) + ((x.S1 1).Φ.length - 1) + (vb2 - vqcA1) :=
    outerB_len (by wr_omega) (by wr_omega) hS11a hS11b (by wr_omega) (by wr_omega)
  have ho2L : o2.length = (vb2 - vqwA1) + (x.W4.Φ.length - 1) + ((vpwA0 + 1) - (vb3 + 1)) :=
    outerF_len (by wr_omega) (by wr_omega) hW4a hW4b (by wr_omega) (by wr_omega)
  have ho3L : o3.length = ((vpcA0 + 1) - (vb3 + 1)) + ((x.S1 0).Φ.length - 1) + (vb4 - vqcA0) :=
    outerB_len (by wr_omega) (by wr_omega) hS10a hS10b (by wr_omega) (by wr_omega)
  have hOL : [o0, o1, o2, o3].flatten.length = o0.length + o1.length + o2.length + o3.length := by
    simp; wr_omega
  have hflatEq : pref ++ o0 ++ o1 ++ o2 ++ o3 = pref ++ [o0, o1, o2, o3].flatten := by
    simp [List.append_assoc]
  have hlenEq : (pref ++ [o0, o1, o2, o3].flatten).length =
      pref.length + [o0, o1, o2, o3].flatten.length := List.length_append
  have hoffsEq : [(pref ++ o0).length, (pref ++ o0 ++ o1).length, (pref ++ o0 ++ o1 ++ o2).length,
      (pref ++ o0 ++ o1 ++ o2 ++ o3).length] =
      lhEdgeOffsAfter pref.length [o0, o1, o2, o3] := by
    simp [lhEdgeOffsAfter, Nat.add_assoc]
  have hidxLen : (lhRing8Idx24 x).length = 24 := rfl
  have hidx24 : ∀ i, i < 24 → i < (lhRing8Idx24 x).length := fun _ hi => hidxLen.symm ▸ hi
  have hg0 : (lhRing8Idx24 x)[0]'(hidx24 0 (by decide)) = vpwB0 := rfl
  have hg2 : (lhRing8Idx24 x)[2]'(hidx24 2 (by decide)) = vb0 := rfl
  have hg3 : (lhRing8Idx24 x)[3]'(hidx24 3 (by decide)) = vpwA1 := rfl
  have hg4 : (lhRing8Idx24 x)[4]'(hidx24 4 (by decide)) = vpcA1 := rfl
  have hg5 : (lhRing8Idx24 x)[5]'(hidx24 5 (by decide)) = vb1 := rfl
  have hg6 : (lhRing8Idx24 x)[6]'(hidx24 6 (by decide)) = vqwA1 := rfl
  have hg7 : (lhRing8Idx24 x)[7]'(hidx24 7 (by decide)) = vqcA1 := rfl
  have hg8 : (lhRing8Idx24 x)[8]'(hidx24 8 (by decide)) = vb2 := rfl
  have hg9 : (lhRing8Idx24 x)[9]'(hidx24 9 (by decide)) = vpwA0 := rfl
  have hg10 : (lhRing8Idx24 x)[10]'(hidx24 10 (by decide)) = vpcA0 := rfl
  have hg11 : (lhRing8Idx24 x)[11]'(hidx24 11 (by decide)) = vb3 := rfl
  have hg13 : (lhRing8Idx24 x)[13]'(hidx24 13 (by decide)) = vqcA0 := rfl
  have hg14 : (lhRing8Idx24 x)[14]'(hidx24 14 (by decide)) = vb4 := rfl
  rw [hOeq] at hcap ⊢
  clear hvpwB0 hvb0 hvpwA1 hvpcA1 hvb1 hvqwA1 hvqcA1 hvb2 hvpwA0 hvpcA0 hvb3 hvqcA0 hvb4
  clear_value vpwB0 vb0 vpwA1 vpcA1 vb1 vqwA1 vqcA1 vb2 vpwA0 vpcA0 vb3 vqcA0 vb4 o0 o1 o2 o3
  -- Phase 1: 13 loads from `pIdx24` (index 4) over 2 atoms, keeping `lhRing8Idx24 x` folded.
  refine se_hide_mask [false, false, false, false, true] fun H0 hH0 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH0 ⊢
  iterate 13 sep_step
  rw [hg0] at hpwB0_1; rw [hg2] at hb0p; rw [hg3] at hpwA1_1; rw [hg4] at hpcA1_1; rw [hg5] at hb1p
  rw [hg6] at hqwA1_1; rw [hg7] at hqcA1_1; rw [hg8] at hb2p; rw [hg9] at hpwA0_1; rw [hg10] at hpcA0_1
  rw [hg11] at hb3p; rw [hg13] at hqcA0_1; rw [hg14] at hb4p
  subst pwB0 b0p pwA1 pcA1 b1p qwA1 qcA1 b2p pwA0 pcA0 b3p qcA0 b4p
  clear hg0 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg13 hg14 hidx24 hidxLen hpcB0 hqwA0
  refine se_unpack_idx 1 rfl hH0 ?_; clear hH0
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_apply (show Assn.free pOff4 4 = Assn.list pOff4 (List.replicate 4 0) from rfl)
  -- o0
  sep_step from (⟨x.Xb 0, vpwB0, vb0, 1, x.W1.nds, 1, x.W1.Φ.length, 1,
    x.Xb 1, vb1 + 1, vpwA1 + 1, 1, pref, x.capFlat⟩ : CopySlice3Input)
  rw [ho0Eq] at hpos ⊢
  subst pos; sep_step
  -- o1
  sep_step from (⟨x.Xb 1, vb1 + 1, vpcA1 + 1, 0, (x.S1 1).nds, 1, (x.S1 1).Φ.length, 0,
    x.Yb 1, vqcA1, vb2, 0, pref ++ o0, x.capFlat⟩ : CopySlice3Input)
  rw [ho1Eq] at hpos ⊢
  subst pos; sep_step
  -- o2
  sep_step from (⟨x.Yb 1, vqwA1, vb2, 1, x.W4.nds, 1, x.W4.Φ.length, 1,
    x.Xb 0, vb3 + 1, vpwA0 + 1, 1, pref ++ o0 ++ o1, x.capFlat⟩ : CopySlice3Input)
  rw [ho2Eq] at hpos ⊢
  subst pos; sep_step
  -- o3
  sep_step from (⟨x.Xb 0, vb3 + 1, vpcA0 + 1, 0, (x.S1 0).nds, 1, (x.S1 0).Φ.length, 0,
    x.Yb 0, vqcA0, vb4, 0, pref ++ o0 ++ o1 ++ o2, x.capFlat⟩ : CopySlice3Input)
  rw [ho3Eq] at hpos ⊢
  subst pos; sep_step
  rw [list_set4_eq'', hoffsEq, hflatEq, hlenEq]
  rw [← hOeq] at hOL ⊢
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

set_option maxHeartbeats 1500000 in
public theorem lhRing8Outer47_meets {w : ℕ} {p : Program} {fn copy3 : ℕ}
    (hp : p.procs[fn]? = some (lhRing8Outer47 copy3))
    (hc3 : Meets w p copy3 ((lcCopySlice3Spec w).withCost fun x _ => lcCopySlice3Cost x)) :
    Meets w p fn ((lhRing8Outer47Spec w).withCost fun inp _ => lhRing8Outer47Cost inp.x) := by
  sep_enter inp with hends hW3a hW3b hS21a hS21b hW2a hW2b hS20a hS20b hcap
    hpXb0 hpXb1 hpYb0 hpYb1 hpI24 hpW3 hpS21 hpW2 hpS20 hpF hpO hw
  rcases inp with ⟨x, pref⟩
  dsimp only [lhRing8Outer47Cost] at *
  have heW1 := hends.1; have heS20 := hends.2.1
  have h8 := hends.2.2.2.2.2.2.2.2
  have heW3 := h8.1; have heS10 := h8.2.1; have hsW3 := h8.2.2.1; have hsS21 := h8.2.2.2.1
  have h12 := h8.2.2.2.2
  have heW2 := h12.1; have heS21 := h12.2.1; have hsW2 := h12.2.2.1; have hsS20 := h12.2.2.2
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
  clear heW1 heS20 h8 heW3 heS10 hsW3 hsS21 h12 heW2 heS21 hsW2 hsS20 hends
  wr_set vpcB0 := (x.Xb 0).idxOf (lhEnd (x.S2 0)) with hvpcB0
  wr_set vb0 := max ((x.Xb 0).idxOf (lhEnd x.W1)) vpcB0 with hvb0
  wr_set vqwA0 := (x.Yb 0).idxOf (lhEnd x.W3) with hvqwA0
  wr_set vb4 := max vqwA0 ((x.Yb 0).idxOf (lhEnd (x.S1 0))) with hvb4
  wr_set vqwB1 := (x.Yb 1).idxOf (lhStart x.W3) with hvqwB1
  wr_set vqcB1 := (x.Yb 1).idxOf (lhStart (x.S2 1)) with hvqcB1
  wr_set vb5 := min vqwB1 vqcB1 with hvb5
  wr_set vpwB1 := (x.Xb 1).idxOf (lhEnd x.W2) with hvpwB1
  wr_set vpcB1 := (x.Xb 1).idxOf (lhEnd (x.S2 1)) with hvpcB1
  wr_set vb6 := max vpwB1 vpcB1 with hvb6
  wr_set vqwB0 := (x.Yb 0).idxOf (lhStart x.W2) with hvqwB0
  wr_set vqcB0 := (x.Yb 0).idxOf (lhStart (x.S2 0)) with hvqcB0
  wr_set vb7 := min vqwB0 vqcB0 with hvb7
  have hb0 : vb0 < (x.Xb 0).length := max_lt hpwB0 hpcB0
  have hb4 : vb4 < (x.Yb 0).length := max_lt hqwA0 hqcA0
  have hb5 : vb5 < (x.Yb 1).length := lt_of_le_of_lt (Nat.min_le_left _ _) hqwB1
  have hb6 : vb6 < (x.Xb 1).length := max_lt hpwB1 hpcB1
  have hb7 : vb7 < (x.Yb 0).length := lt_of_le_of_lt (Nat.min_le_left _ _) hqwB0
  have hle_b0 : vpcB0 ≤ vb0 := le_max_right _ _
  have hle_b4 : vqwA0 ≤ vb4 := le_max_left _ _
  have hle_b5w : vb5 ≤ vqwB1 := Nat.min_le_left _ _
  have hle_b5c : vb5 ≤ vqcB1 := Nat.min_le_right _ _
  have hle_b6w : vpwB1 ≤ vb6 := le_max_left _ _
  have hle_b6c : vpcB1 ≤ vb6 := le_max_right _ _
  have hle_b7w : vb7 ≤ vqwB0 := Nat.min_le_left _ _
  have hle_b7c : vb7 ≤ vqcB0 := Nat.min_le_right _ _
  wr_set o4 := (lcSlice (x.Yb 1) (vb5 + 1) (vqwB1 + 1) ++ lhMid x.W3 ++ lcSlice (x.Yb 0) vqwA0 vb4).reverse
  wr_set o5 := lcSlice (x.Yb 1) (vb5 + 1) (vqcB1 + 1) ++ lhMid (x.S2 1) ++ lcSlice (x.Xb 1) vpcB1 vb6
  wr_set o6 := (lcSlice (x.Yb 0) (vb7 + 1) (vqwB0 + 1) ++ lhMid x.W2 ++ lcSlice (x.Xb 1) vpwB1 vb6).reverse
  wr_set o7 := lcSlice (x.Yb 0) (vb7 + 1) (vqcB0 + 1) ++ lhMid (x.S2 0) ++ lcSlice (x.Xb 0) vpcB0 vb0
  have hOeq : lhRing8Outer47List x = [o4, o5, o6, o7] := rfl
  have ho4Eq : lcOptRevSlice (x.Yb 0) vqwA0 vb4 1 ++ lcOptRevSlice x.W3.nds 1 x.W3.Φ.length 1 ++
      lcOptRevSlice (x.Yb 1) (vb5 + 1) (vqwB1 + 1) 1 = o4 :=
    (lhOuterF_eq_optRev (x.Yb 1) (x.Yb 0) x.W3.nds x.W3.Φ.length vqwB1 vb5 vqwA0 vb4).symm
  have ho5Eq : lcOptRevSlice (x.Yb 1) (vb5 + 1) (vqcB1 + 1) 0 ++
      lcOptRevSlice (x.S2 1).nds 1 (x.S2 1).Φ.length 0 ++ lcOptRevSlice (x.Xb 1) vpcB1 vb6 0 = o5 :=
    (lhOuterB_eq_optRev (x.Yb 1) (x.Xb 1) (x.S2 1).nds (x.S2 1).Φ.length vqcB1 vb5 vpcB1 vb6).symm
  have ho6Eq : lcOptRevSlice (x.Xb 1) vpwB1 vb6 1 ++ lcOptRevSlice x.W2.nds 1 x.W2.Φ.length 1 ++
      lcOptRevSlice (x.Yb 0) (vb7 + 1) (vqwB0 + 1) 1 = o6 :=
    (lhOuterF_eq_optRev (x.Yb 0) (x.Xb 1) x.W2.nds x.W2.Φ.length vqwB0 vb7 vpwB1 vb6).symm
  have ho7Eq : lcOptRevSlice (x.Yb 0) (vb7 + 1) (vqcB0 + 1) 0 ++
      lcOptRevSlice (x.S2 0).nds 1 (x.S2 0).Φ.length 0 ++ lcOptRevSlice (x.Xb 0) vpcB0 vb0 0 = o7 :=
    (lhOuterB_eq_optRev (x.Yb 0) (x.Xb 0) (x.S2 0).nds (x.S2 0).Φ.length vqcB0 vb7 vpcB0 vb0).symm
  have ho4L : o4.length = (vb4 - vqwA0) + (x.W3.Φ.length - 1) + ((vqwB1 + 1) - (vb5 + 1)) :=
    outerF_len (by wr_omega) (by wr_omega) hW3a hW3b (by wr_omega) (by wr_omega)
  have ho5L : o5.length = ((vqcB1 + 1) - (vb5 + 1)) + ((x.S2 1).Φ.length - 1) + (vb6 - vpcB1) :=
    outerB_len (by wr_omega) (by wr_omega) hS21a hS21b (by wr_omega) (by wr_omega)
  have ho6L : o6.length = (vb6 - vpwB1) + (x.W2.Φ.length - 1) + ((vqwB0 + 1) - (vb7 + 1)) :=
    outerF_len (by wr_omega) (by wr_omega) hW2a hW2b (by wr_omega) (by wr_omega)
  have ho7L : o7.length = ((vqcB0 + 1) - (vb7 + 1)) + ((x.S2 0).Φ.length - 1) + (vb0 - vpcB0) :=
    outerB_len (by wr_omega) (by wr_omega) hS20a hS20b (by wr_omega) (by wr_omega)
  have hOL : [o4, o5, o6, o7].flatten.length = o4.length + o5.length + o6.length + o7.length := by
    simp; wr_omega
  have hflatEq : pref ++ o4 ++ o5 ++ o6 ++ o7 = pref ++ [o4, o5, o6, o7].flatten := by
    simp [List.append_assoc]
  have hlenEq : (pref ++ [o4, o5, o6, o7].flatten).length =
      pref.length + [o4, o5, o6, o7].flatten.length := List.length_append
  have hoffsEq : [(pref ++ o4).length, (pref ++ o4 ++ o5).length, (pref ++ o4 ++ o5 ++ o6).length,
      (pref ++ o4 ++ o5 ++ o6 ++ o7).length] =
      lhEdgeOffsAfter pref.length [o4, o5, o6, o7] := by
    simp [lhEdgeOffsAfter, Nat.add_assoc]
  have hidxLen : (lhRing8Idx24 x).length = 24 := rfl
  have hidx24 : ∀ i, i < 24 → i < (lhRing8Idx24 x).length := fun _ hi => hidxLen.symm ▸ hi
  have hg1 : (lhRing8Idx24 x)[1]'(hidx24 1 (by decide)) = vpcB0 := rfl
  have hg2 : (lhRing8Idx24 x)[2]'(hidx24 2 (by decide)) = vb0 := rfl
  have hg12 : (lhRing8Idx24 x)[12]'(hidx24 12 (by decide)) = vqwA0 := rfl
  have hg14 : (lhRing8Idx24 x)[14]'(hidx24 14 (by decide)) = vb4 := rfl
  have hg15 : (lhRing8Idx24 x)[15]'(hidx24 15 (by decide)) = vqwB1 := rfl
  have hg16 : (lhRing8Idx24 x)[16]'(hidx24 16 (by decide)) = vqcB1 := rfl
  have hg17 : (lhRing8Idx24 x)[17]'(hidx24 17 (by decide)) = vb5 := rfl
  have hg18 : (lhRing8Idx24 x)[18]'(hidx24 18 (by decide)) = vpwB1 := rfl
  have hg19 : (lhRing8Idx24 x)[19]'(hidx24 19 (by decide)) = vpcB1 := rfl
  have hg20 : (lhRing8Idx24 x)[20]'(hidx24 20 (by decide)) = vb6 := rfl
  have hg21 : (lhRing8Idx24 x)[21]'(hidx24 21 (by decide)) = vqwB0 := rfl
  have hg22 : (lhRing8Idx24 x)[22]'(hidx24 22 (by decide)) = vqcB0 := rfl
  have hg23 : (lhRing8Idx24 x)[23]'(hidx24 23 (by decide)) = vb7 := rfl
  rw [hOeq] at hcap ⊢
  clear hvpcB0 hvb0 hvqwA0 hvb4 hvqwB1 hvqcB1 hvb5 hvpwB1 hvpcB1 hvb6 hvqwB0 hvqcB0 hvb7
  clear_value vpcB0 vb0 vqwA0 vb4 vqwB1 vqcB1 vb5 vpwB1 vpcB1 vb6 vqwB0 vqcB0 vb7 o4 o5 o6 o7
  -- Phase 1: 13 loads from `pIdx24` (index 4) over 2 atoms, keeping `lhRing8Idx24 x` folded.
  refine se_hide_mask [false, false, false, false, true] fun H0 hH0 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH0 ⊢
  iterate 13 sep_step
  rw [hg1] at hpcB0_1; rw [hg2] at hb0p; rw [hg12] at hqwA0_1; rw [hg14] at hb4p; rw [hg15] at hqwB1_1
  rw [hg16] at hqcB1_1; rw [hg17] at hb5p; rw [hg18] at hpwB1_1; rw [hg19] at hpcB1_1; rw [hg20] at hb6p
  rw [hg21] at hqwB0_1; rw [hg22] at hqcB0_1; rw [hg23] at hb7p
  subst pcB0 b0p qwA0 b4p qwB1 qcB1 b5p pwB1 pcB1 b6p qwB0 qcB0 b7p
  clear hg1 hg2 hg12 hg14 hg15 hg16 hg17 hg18 hg19 hg20 hg21 hg22 hg23 hidx24 hidxLen hpwB0 hqcA0
  refine se_unpack_idx 1 rfl hH0 ?_; clear hH0
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_apply (show Assn.free pOff4 4 = Assn.list pOff4 (List.replicate 4 0) from rfl)
  -- o4
  sep_step from (⟨x.Yb 0, vqwA0, vb4, 1, x.W3.nds, 1, x.W3.Φ.length, 1,
    x.Yb 1, vb5 + 1, vqwB1 + 1, 1, pref, x.capFlat⟩ : CopySlice3Input)
  rw [ho4Eq] at hpos ⊢
  subst pos; sep_step
  -- o5
  sep_step from (⟨x.Yb 1, vb5 + 1, vqcB1 + 1, 0, (x.S2 1).nds, 1, (x.S2 1).Φ.length, 0,
    x.Xb 1, vpcB1, vb6, 0, pref ++ o4, x.capFlat⟩ : CopySlice3Input)
  rw [ho5Eq] at hpos ⊢
  subst pos; sep_step
  -- o6
  sep_step from (⟨x.Xb 1, vpwB1, vb6, 1, x.W2.nds, 1, x.W2.Φ.length, 1,
    x.Yb 0, vb7 + 1, vqwB0 + 1, 1, pref ++ o4 ++ o5, x.capFlat⟩ : CopySlice3Input)
  rw [ho6Eq] at hpos ⊢
  subst pos; sep_step
  -- o7
  sep_step from (⟨x.Yb 0, vb7 + 1, vqcB0 + 1, 0, (x.S2 0).nds, 1, (x.S2 0).Φ.length, 0,
    x.Xb 0, vpcB0, vb0, 0, pref ++ o4 ++ o5 ++ o6, x.capFlat⟩ : CopySlice3Input)
  rw [ho7Eq] at hpos ⊢
  subst pos; sep_step
  rw [list_set4_eq'', hoffsEq, hflatEq, hlenEq]
  rw [← hOeq] at hOL ⊢
  dsimp only [lcCopySlice3Cost, lcCopySliceCost]
  sep_run

end MinorDecomp
