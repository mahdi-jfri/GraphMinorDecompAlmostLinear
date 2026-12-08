/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostPeelFar
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Step 2: Annulus Far-Side Peel Wrapper (`lcRunHostDoPeelA`)

Compact descriptor-reading wrapper around `lcRunHostPeelFar` on `rf.M_A` (1 callee call). Reads the
Stage (c) and Stage (d) descriptor slots, runs `lcRunHostPeelFar` into the fixed `50 * S` slice at
`hp + 38 + 1577 * S`, stores `farA.2.2.2` at `hp + 24`, and bundles all remaining scratch into an
existential `junkA` bounded by `Assn.block (hp + 38 + 1577 * S) (50 * S)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Linear cost of `lcRunHostDoPeelA`. -/
noncomputable def lcRunHostDoPeelACost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  5000 * lcRunHostSize idx st

/-- Descriptor-reading wrapper around `lcRunHostPeelFar` on `rf.M_A` (1 callee call). -/
wram_def lcRunHostDoPeelA (peelFarP : ℕ) (pRfDesc, pSpDesc, S, hp) {
  pBuf := hp + 38
  a0 := mem[pRfDesc + 0]
  a1 := mem[pRfDesc + 1]
  a2 := mem[pRfDesc + 2]
  a3 := mem[pRfDesc + 3]
  a4 := mem[pRfDesc + 14]
  a5 := mem[pSpDesc + 42]
  a6 := mem[pSpDesc + 49]
  a7 := mem[pSpDesc + 51]
  a8 := mem[pSpDesc + 52]
  a9 := mem[pSpDesc + 59]
  b0 := mem[pSpDesc + 60]
  b1 := mem[pSpDesc + 6]
  b2 := mem[pSpDesc + 53]
  b3 := mem[pSpDesc + 10]
  b4 := mem[pSpDesc + 61]
  fAF := peelFarP(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, b0, b1, b2, b3, b4,
    pBuf + 1577 * S, pBuf + 1579 * S, pBuf + 1580 * S, pBuf + 1581 * S,
    hp + 24, pBuf + 1582 * S, pBuf + 1587 * S)
  return fAF
}

/-- Specification of `lcRunHostDoPeelA`. -/
noncomputable def lcRunHostDoPeelASpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunRefinePtrs × LcRunSpherePtrs) where
  pre := fun (idx, st, ptRf, ptSp) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    ⨆ (hp : ℕ),
      ⌜args = [ptRf.pDesc, ptSp.pDesc, S, hp] ∧
        LcRunHostFacts idx st ∧
        ptRf.Fits idx st w ∧ ptSp.Fits idx st w ∧
        hp + 38 + 1627 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
      Assn.list ptRf.pAT0 (mapT0Table rf.M_A.toMap) *
      Assn.list ptRf.pAT1 (mapT1Table rf.M_A.toMap) *
      Assn.list ptRf.pAT2 (mapT2Table rf.M_A.toMap) *
      Assn.list ptRf.pALb (nodeMapLabEnc rf.M_A) *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pW1Phi sp.W1.Φ * Assn.list ptSp.pW2Phi sp.W2.Φ *
      Assn.free (hp + 24) 1 *
      Assn.free (hp + 38 + 1577 * S) (50 * S)
  post := fun (idx, st, ptRf, ptSp) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    ⨆ (hp : ℕ) (junkA : Assn),
      ⌜args = [ptRf.pDesc, ptSp.pDesc, S, hp] ∧
        ret = farA.1.F ∧
        Assn.list (hp + 38 + 1577 * S) farA.2.1 *
        Assn.list (hp + 38 + 1579 * S) farA.2.2.1 *
        Assn.list (hp + 38 + 1580 * S) (tab farA.1.F farA.1.t0N) *
        Assn.list (hp + 38 + 1581 * S) (tab farA.1.F farA.1.t1N) *
        Assn.list (hp + 38 + 1582 * S) farA.1.encode * junkA ≤
          Assn.block (hp + 38 + 1577 * S) (50 * S)⌝ *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
      Assn.list ptRf.pAT0 (mapT0Table rf.M_A.toMap) *
      Assn.list ptRf.pAT1 (mapT1Table rf.M_A.toMap) *
      Assn.list ptRf.pAT2 (mapT2Table rf.M_A.toMap) *
      Assn.list ptRf.pALb (nodeMapLabEnc rf.M_A) *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pW1Phi sp.W1.Φ * Assn.list ptSp.pW2Phi sp.W2.Φ *
      Assn.list (hp + 24) [farA.2.2.2] *
      Assn.list (hp + 38 + 1577 * S) farA.2.1 *
      Assn.list (hp + 38 + 1579 * S) farA.2.2.1 *
      Assn.list (hp + 38 + 1580 * S) (tab farA.1.F farA.1.t0N) *
      Assn.list (hp + 38 + 1581 * S) (tab farA.1.F farA.1.t1N) *
      Assn.list (hp + 38 + 1582 * S) farA.1.encode *
      junkA

end

/-! ## Private Helpers & Proof -/

private theorem free_split_le_pa (p a b : ℕ) (h : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega]
  exact Assn.free_add p a (b - a)

private theorem free_le_block_pa (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (a := p) (l := List.replicate n 0) List.length_replicate

private theorem block_merge_pa (p a b : ℕ) {q : ℕ} (hq : q = p + a) :
    Assn.block p a * Assn.block q b = Assn.block p (a + b) := by
  subst hq; exact (Assn.block_add p a b).symm

private theorem interleave5_1_pa (a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 f : Assn) :
    a1 * b1 * c1 * d1 * e1 * (a2 * b2 * c2 * d2 * e2 * f) =
    (a1 * a2) * (b1 * b2) * (c1 * c2) * (d1 * d2) * (e1 * e2) * f := by
  ac_rfl

private theorem mul_le_mul5_pa {a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 f : Assn}
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) (he : e1 ≤ e2) :
    a1 * b1 * c1 * d1 * e1 * f ≤ a2 * b2 * c2 * d2 * e2 * f := by
  gcongr

private theorem peelA_pack_block (p S F fF encL : ℕ) (l1 l2 l3 l4 l5 : List ℕ)
    (h1 : l1.length = F) (h2 : l2.length = F) (h3 : l3.length = fF) (h4 : l4.length = fF)
    (h5 : l5.length = encL) (hFS : F ≤ S) (hfF : fF ≤ F) (hEnc : encL ≤ 5 * S) :
    Assn.list p l1 * Assn.list (p + 2 * S) l2 * Assn.list (p + 3 * S) l3 *
    Assn.list (p + 4 * S) l4 * Assn.list (p + 5 * S) l5 *
    (Assn.block (p + F) (2 * S - F) * Assn.block (p + 2 * S + F) (S - F) *
     Assn.block (p + 3 * S + fF) (S - fF) * Assn.block (p + 4 * S + fF) (S - fF) *
     Assn.block (p + 5 * S + encL) (5 * S - encL) * Assn.block (p + 10 * S) (40 * S)) ≤
    Assn.block p (50 * S) := by
  calc _ ≤ Assn.block p F * Assn.block (p + 2 * S) F * Assn.block (p + 3 * S) fF *
        Assn.block (p + 4 * S) fF * Assn.block (p + 5 * S) encL * _ :=
        mul_le_mul5_pa (Assn.list_le_block h1) (Assn.list_le_block h2) (Assn.list_le_block h3)
          (Assn.list_le_block h4) (Assn.list_le_block h5)
    _ = (Assn.block p F * Assn.block (p + F) (2 * S - F)) *
        (Assn.block (p + 2 * S) F * Assn.block (p + 2 * S + F) (S - F)) *
        (Assn.block (p + 3 * S) fF * Assn.block (p + 3 * S + fF) (S - fF)) *
        (Assn.block (p + 4 * S) fF * Assn.block (p + 4 * S + fF) (S - fF)) *
        (Assn.block (p + 5 * S) encL * Assn.block (p + 5 * S + encL) (5 * S - encL)) *
        Assn.block (p + 10 * S) (40 * S) := interleave5_1_pa ..
    _ = Assn.block p (50 * S) := by
        rw [block_merge_pa p F (2 * S - F) rfl, show F + (2 * S - F) = 2 * S by wr_omega,
          block_merge_pa (p + 2 * S) F (S - F) rfl, show F + (S - F) = S by wr_omega,
          block_merge_pa (p + 3 * S) fF (S - fF) rfl, show fF + (S - fF) = S by wr_omega,
          block_merge_pa (p + 4 * S) fF (S - fF) rfl, show fF + (S - fF) = S by wr_omega,
          block_merge_pa (p + 5 * S) encL (5 * S - encL) rfl, show encL + (5 * S - encL) = 5 * S by wr_omega,
          block_merge_pa p (2 * S) S rfl,
          block_merge_pa p (2 * S + S) S (by wr_omega),
          block_merge_pa p (2 * S + S + S) S (by wr_omega),
          block_merge_pa p (2 * S + S + S + S) (5 * S) (by wr_omega),
          block_merge_pa p (2 * S + S + S + S + 5 * S) (40 * S) (by wr_omega)]
        congr 1; wr_omega

private theorem list16_pa_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
    ∃ (_ : L.length = 16),
      L[0]'(by wr_omega) = a0 ∧ L[1]'(by wr_omega) = a1 ∧ L[2]'(by wr_omega) = a2 ∧
      L[3]'(by wr_omega) = a3 ∧ L[14]'(by wr_omega) = a14 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunRefineDesc_pa_slots (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) :
    let rf := letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
    ∃ (D : List ℕ) (_ : D.length = 16),
      D = lcRunRefineDesc idx st pt ∧
      D[0]'(by wr_omega) = pt.pAT0 ∧ D[1]'(by wr_omega) = pt.pAT1 ∧
      D[2]'(by wr_omega) = pt.pAT2 ∧ D[3]'(by wr_omega) = pt.pALb ∧
      D[14]'(by wr_omega) = rf.M_A.F := by
  dsimp only [lcRunRefineDesc]
  obtain ⟨hL, h0, h1, h2, h3, h14⟩ := list16_pa_slots ..
  exact ⟨_, hL, rfl, h0, h1, h2, h3, h14⟩

private theorem list75_pa_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47
     a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a70
     a71 a72 a73 a74 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37,
      a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56,
      a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74]
    ∃ (_ : L.length = 75),
      L[6]'(by wr_omega) = a6 ∧ L[10]'(by wr_omega) = a10 ∧ L[42]'(by wr_omega) = a42 ∧
      L[49]'(by wr_omega) = a49 ∧ L[51]'(by wr_omega) = a51 ∧ L[52]'(by wr_omega) = a52 ∧
      L[53]'(by wr_omega) = a53 ∧ L[59]'(by wr_omega) = a59 ∧ L[60]'(by wr_omega) = a60 ∧
      L[61]'(by wr_omega) = a61 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunSphereDesc_pa_slots (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    let sp := letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))
    ∃ (D : List ℕ) (_ : D.length = 75),
      D = lcRunSphereDesc idx st pt ∧
      D[6]'(by wr_omega) = pt.pW1Phi ∧ D[10]'(by wr_omega) = pt.pW2Phi ∧
      D[42]'(by wr_omega) = sp.fa ∧ D[49]'(by wr_omega) = sp.Ωc.length ∧
      D[51]'(by wr_omega) = sp.W1.i1 ∧ D[52]'(by wr_omega) = sp.W1.i2 ∧
      D[53]'(by wr_omega) = sp.W1.Φ.length ∧ D[59]'(by wr_omega) = sp.W2.i1 ∧
      D[60]'(by wr_omega) = sp.W2.i2 ∧ D[61]'(by wr_omega) = sp.W2.Φ.length := by
  dsimp only [lcRunSphereDesc]
  obtain ⟨hL, h6, h10, h42, h49, h51, h52, h53, h59, h60, h61⟩ := list75_pa_slots ..
  exact ⟨_, hL, rfl, h6, h10, h42, h49, h51, h52, h53, h59, h60, h61⟩

private theorem free_split_peelA_pa (p S : ℕ) :
    Assn.free p (50 * S) =
      Assn.free p (2 * S) * Assn.free (p + 2 * S) S *
      Assn.free (p + 3 * S) S * Assn.free (p + 4 * S) S *
      Assn.free (p + 5 * S) (5 * S) * Assn.free (p + 10 * S) (40 * S) := by
  have h1 : 50 * S = 2 * S + (S + (S + (S + (5 * S + 40 * S)))) := by wr_omega
  conv_lhs => rw [h1]
  repeat rw [Assn.free_add]
  have e1 : p + 2 * S + S = p + 3 * S := by wr_omega
  have e2 : p + 3 * S + S = p + 4 * S := by wr_omega
  have e3 : p + 4 * S + S = p + 5 * S := by wr_omega
  have e4 : p + 5 * S + 5 * S = p + 10 * S := by wr_omega
  rw [e1, e2, e3, e4]; simp only [Assn.free]; ac_rfl

private theorem lcFlagsFin_len_pa (M : NodeMap) (Φ : List ℕ) (hΦ : ∀ z ∈ Φ, z < M.F) :
    (lcFlagsFin M Φ).length = Φ.length := by
  induction Φ with
  | nil => simp [lcFlagsFin]
  | cons a tl _ =>
    have ha : a < M.F := hΦ a (by simp)
    simp [lcFlagsFin, ha]
    exact fun z hz => hΦ z (by simp [hz])

private theorem lcRunHostSize_pos_pa (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    1 ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostSize_MA_le_pa (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem pfA_peel_eq_pa (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hfa : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).fa <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    ({ M := rf.M_A, f := sp.fa, hf := hfa, len := sp.Ωc.length,
       s1 := sp.W1.i1, e1 := sp.W1.i2, s2 := sp.W2.i1, e2 := sp.W2.i2,
       Φ1 := sp.W1.Φ, Φ2 := sp.W2.Φ } : LcRunHostTwoChordIn).peel = lcRunHostFarA idx st := by
  unfold LcRunHostTwoChordIn.peel lcRunHostFarA
  simp only [hfa, ↓reduceDIte]

private theorem pfA_cycLen_eq_pa (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hfa : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).fa <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hW1 : ∀ z ∈ (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).W1.Φ,
      z < (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hW2 : ∀ z ∈ (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).W2.Φ,
      z < (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    ({ M := rf.M_A, f := sp.fa, hf := hfa, len := sp.Ωc.length,
       s1 := sp.W1.i1, e1 := sp.W1.i2, s2 := sp.W2.i1, e2 := sp.W2.i2,
       Φ1 := sp.W1.Φ, Φ2 := sp.W2.Φ } : LcRunHostTwoChordIn).cycLen =
      (lcRunHostTcA idx st hfa).1.length := by
  dsimp only [lcRunHostTcA, lcTwoChordCycleDet, LcRunHostTwoChordIn.cycLen]
  simp only [List.length_append, List.length_map, List.length_range, List.length_reverse,
    lcFlagsFin_len_pa _ _ hW1, lcFlagsFin_len_pa _ _ hW2]

private theorem pfA_scr_le_pa (x : LcRunHostTwoChordIn) (S : ℕ)
    (hF : x.M.F ≤ S) (hL : x.len ≤ S) (hC : x.cycLen ≤ 4 * S) :
    lcRunHostPeelFarScrSize x ≤ 40 * S := by
  dsimp only [lcRunHostPeelFarScrSize]; wr_omega

private theorem pfA_cost_le_pa (x : LcRunHostTwoChordIn) (S : ℕ)
    (hS : 1 ≤ S) (hF : x.M.F ≤ S) (hL : x.len ≤ S)
    (h1 : x.Φ1.length ≤ S) (h2 : x.Φ2.length ≤ S) (hC : x.cycLen ≤ 4 * S) :
    lcRunHostPeelFarCost x + 300 ≤ 5000 * S := by
  dsimp only [lcRunHostPeelFarCost, lcRunHostTwoChordCycleCost, lcPeelCycleCost,
    peelMapSideCost, peelMapScanCost, peelMapBuildCost, markCycleFlagsCost,
    traceSideScanCost, alignCycleBySideCost, collectKeptFlagsCost,
    copyPeeledTablesCost, rewirePeelT1Cost]; wr_omega

private theorem pfA_tc_eq_pa (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hfa : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).fa <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    lcTwoChordCycleDet rf.M_A ⟨sp.fa, hfa⟩ sp.Ωc.length
      sp.W1.i1 sp.W1.i2 sp.W2.i1 sp.W2.i2 sp.W1.Φ sp.W2.Φ = lcRunHostTcA idx st hfa := rfl

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunRefineDesc lcRunSphereDesc lcRunHostSize
  lcRunHostFarA lcRunHostTcA lcTwoChordCycleDet lcPeelDet LcRunHostTwoChordIn.peel
  LcRunHostTwoChordIn.cycLen lcRunHostPeelFarScrSize lcRunHostPeelFarCost

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lcRunHostDoPeelA`. -/
public theorem lcRunHostDoPeelA_meets {w : ℕ} {p : Program} {fn peelFarP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoPeelA peelFarP))
    (hPF : Meets w p peelFarP ((lcRunHostPeelFarSpec w).withCost fun x _ =>
      lcRunHostPeelFarCost x)) :
    Meets w p fn ((lcRunHostDoPeelASpec w).withCost fun x _ => lcRunHostDoPeelACost x.1 x.2.1) := by
  sep_enter ⟨idx, st, ptRf, ptSp⟩ with hFacts hRfF hSpF hhpW hw4
  dsimp only [lcRunHostDoPeelACost] at *
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set S := lcRunHostSize idx st
  have hS_pos : 1 ≤ S := lcRunHostSize_pos_pa idx st
  obtain ⟨DRf, hDRfL, hDRfEq, hRf0, hRf1, hRf2, hRf3, hRf14⟩ :=
    lcRunRefineDesc_pa_slots idx st ptRf
  obtain ⟨DSp, hDSpL, hDSpEq, hSp6, hSp10, hSp42, hSp49, hSp51, hSp52, hSp53, hSp59, hSp60,
    hSp61⟩ := lcRunSphereDesc_pa_slots idx st ptSp
  have hRfD : ptRf.pDesc + 16 < 2 ^ w := hRfF.1
  have hSpD : ptSp.pDesc + 75 < 2 ^ w := hSpF.1
  have hAT0W : ptRf.pAT0 + rf.M_A.F < 2 ^ w := hRfF.2.1
  have hAT1W : ptRf.pAT1 + rf.M_A.F < 2 ^ w := hRfF.2.2.1
  have hAT2W : ptRf.pAT2 + rf.M_A.F < 2 ^ w := hRfF.2.2.2.1
  have hALbW : ptRf.pALb + rf.M_A.F < 2 ^ w := hRfF.2.2.2.2.1
  have hW1PW : ptSp.pW1Phi + sp.W1.Φ.length < 2 ^ w := hSpF.2.2.2.2.2.2.2.1
  have hW2PW : ptSp.pW2Phi + sp.W2.Φ.length < 2 ^ w := hSpF.2.2.2.2.2.2.2.2.2.2.2.1
  have hMA_le : rf.M_A.F ≤ S := lcRunHostSize_MA_le_pa idx st
  have hOmC_le : sp.Ωc.length ≤ S := hFacts.hSizes.2.2.1
  have hW1Φ_le : sp.W1.Φ.length ≤ S := hFacts.hSizes.2.2.2.2.1
  have hW2Φ_le : sp.W2.Φ.length ≤ S := hFacts.hSizes.2.2.2.2.2.1
  obtain ⟨hfa, hFA⟩ := hFacts.hFarA
  have hMAv : rf.M_A.IsValid := hFA.1
  have hMAchi : rf.M_A.eulerChar = 2 := hFA.2.1
  have hOmPos : 0 < sp.Ωc.length := hFA.2.2.1
  have hW1i1 : sp.W1.i1 < sp.Ωc.length := hFA.2.2.2.1
  have hW1i2 : sp.W1.i2 < sp.Ωc.length := hFA.2.2.2.2.1
  have hW2i1 : sp.W2.i1 < sp.Ωc.length := hFA.2.2.2.2.2.1
  have hW2i2 : sp.W2.i2 < sp.Ωc.length := hFA.2.2.2.2.2.2.1
  have hW1Φ : ∀ z ∈ sp.W1.Φ, z < rf.M_A.F := hFA.2.2.2.2.2.2.2.1
  have hW2Φ : ∀ z ∈ sp.W2.Φ, z < rf.M_A.F := hFA.2.2.2.2.2.2.2.2.1
  have hTcACyc : rf.M_A.toMap.IsCycle (lcRunHostTcA idx st hfa).1 := hFA.2.2.2.2.2.2.2.2.2.1
  have hTcAL : (lcRunHostTcA idx st hfa).1.length ≤ 4 * S := hFA.2.2.2.2.2.2.2.2.2.2.1
  have hFarAFle : (lcRunHostFarA idx st).1.F ≤ rf.M_A.F := hFA.2.2.2.2.2.2.2.2.2.2.2.1
  have hFarASideL : (lcRunHostFarA idx st).2.1.length = rf.M_A.F :=
    hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFarAOtnL : (lcRunHostFarA idx st).2.2.1.length = rf.M_A.F :=
    hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hFA hFacts hRfF hSpF
  sep_apply (show Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) = Assn.list ptRf.pDesc DRf by
    rw [hDRfEq])
  sep_apply (show Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) = Assn.list ptSp.pDesc DSp by
    rw [hDSpEq])
  sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [hRf0, hRf1, hRf2, hRf3, hRf14, hSp42, hSp49, hSp51, hSp52, hSp59, hSp60,
    hSp6, hSp53, hSp10, hSp61]
  clear hRfD hSpD hRf0 hRf1 hRf2 hRf3 hRf14 hSp42 hSp49 hSp51 hSp52 hSp59 hSp60 hSp6 hSp53 hSp10 hSp61
  let pfA : LcRunHostTwoChordIn :=
    { M := rf.M_A, f := sp.fa, hf := hfa, len := sp.Ωc.length,
      s1 := sp.W1.i1, e1 := sp.W1.i2, s2 := sp.W2.i1, e2 := sp.W2.i2,
      Φ1 := sp.W1.Φ, Φ2 := sp.W2.Φ }
  have hpfA_peel : pfA.peel = lcRunHostFarA idx st := pfA_peel_eq_pa idx st hfa
  have hpfA_cycL : pfA.cycLen ≤ 4 * S := by
    rw [pfA_cycLen_eq_pa idx st hfa hW1Φ hW2Φ]; exact hTcAL
  have hpfA_scrLe : lcRunHostPeelFarScrSize pfA ≤ 40 * S :=
    pfA_scr_le_pa pfA S hMA_le hOmC_le hpfA_cycL
  sep_apply (free_split_peelA_pa (hp + 38 + 1577 * S) S)
  have eA1 : hp + 38 + 1577 * S + 2 * S = hp + 38 + 1579 * S := by wr_omega
  have eA2 : hp + 38 + 1577 * S + 3 * S = hp + 38 + 1580 * S := by wr_omega
  have eA3 : hp + 38 + 1577 * S + 4 * S = hp + 38 + 1581 * S := by wr_omega
  have eA4 : hp + 38 + 1577 * S + 5 * S = hp + 38 + 1582 * S := by wr_omega
  have eA5 : hp + 38 + 1577 * S + 10 * S = hp + 38 + 1587 * S := by wr_omega
  rw [eA1, eA2, eA3, eA4, eA5]
  sep_apply (free_split_le_pa (hp + 38 + 1577 * S) (rf.M_A.F + rf.M_A.F) (2 * S) (by wr_omega))
  sep_apply (free_split_le_pa (hp + 38 + 1579 * S) rf.M_A.F S hMA_le)
  sep_apply (free_split_le_pa (hp + 38 + 1580 * S) rf.M_A.F S hMA_le)
  sep_apply (free_split_le_pa (hp + 38 + 1581 * S) rf.M_A.F S hMA_le)
  sep_apply (free_split_le_pa (hp + 38 + 1582 * S) (1 + 4 * rf.M_A.F) (5 * S) (by wr_omega))
  sep_apply (free_split_le_pa (hp + 38 + 1587 * S) (lcRunHostPeelFarScrSize pfA) (40 * S) hpfA_scrLe)
  have hpe1 : pfA.e1 + pfA.len < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hpe2 : pfA.e2 + pfA.len < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hps1 : pfA.s1 + pfA.len < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hps2 : pfA.s2 + pfA.len < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hpF4 : pfA.M.F + 4 < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hpSideW : hp + 38 + 1577 * S + pfA.M.F + pfA.M.F < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hpOtnW : hp + 38 + 1579 * S + pfA.M.F < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hpNT0W : hp + 38 + 1580 * S + pfA.M.F < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hpNT1W : hp + 38 + 1581 * S + pfA.M.F < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hpBdryW : hp + 24 + 1 < 2 ^ w := by wr_omega
  have hpEncW : hp + 38 + 1582 * S + (1 + 4 * pfA.M.F) < 2 ^ w := by dsimp only [pfA]; wr_omega
  have hpScrAW : hp + 38 + 1587 * S + lcRunHostPeelFarScrSize pfA < 2 ^ w := by wr_omega
  have hpfA_cyc : pfA.M.toMap.IsCycle
      (lcTwoChordCycleDet pfA.M ⟨pfA.f, pfA.hf⟩ pfA.len pfA.s1 pfA.e1 pfA.s2 pfA.e2 pfA.Φ1 pfA.Φ2).1 := by
    change rf.M_A.toMap.IsCycle
      (lcTwoChordCycleDet rf.M_A ⟨sp.fa, hfa⟩ sp.Ωc.length sp.W1.i1 sp.W1.i2 sp.W2.i1 sp.W2.i2 sp.W1.Φ sp.W2.Φ).1
    rw [pfA_tc_eq_pa idx st hfa]; exact hTcACyc
  clear hTcACyc
  sep_step from pfA
  clear hAT0W hAT1W hAT2W hALbW hW1PW hW2PW hOmPos hW1i1 hW1i2 hW2i1 hW2i2 hW1Φ hW2Φ
    hMAv hMAchi hpfA_cyc hpe1 hpe2 hps1 hps2 hpF4 hpSideW hpOtnW hpNT0W hpNT1W hpBdryW
    hpEncW hpScrAW hhpW hw4
  subst fAF
  sep_apply (show Assn.list ptRf.pDesc DRf = Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) by
    rw [hDRfEq])
  sep_apply (show Assn.list ptSp.pDesc DSp = Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) by
    rw [hDSpEq])
  rw [hpfA_peel]
  wr_set farA := lcRunHostFarA idx st
  sep_apply (free_le_block_pa (hp + 38 + 1577 * S + (rf.M_A.F + rf.M_A.F)) (2 * S - (rf.M_A.F + rf.M_A.F)))
  sep_apply (free_le_block_pa (hp + 38 + 1579 * S + rf.M_A.F) (S - rf.M_A.F))
  sep_apply (free_le_block_pa (hp + 38 + 1580 * S + rf.M_A.F) (S - rf.M_A.F))
  sep_apply (free_le_block_pa (hp + 38 + 1581 * S + rf.M_A.F) (S - rf.M_A.F))
  sep_apply (free_le_block_pa (hp + 38 + 1582 * S + (1 + 4 * rf.M_A.F)) (5 * S - (1 + 4 * rf.M_A.F)))
  sep_apply (free_le_block_pa (hp + 38 + 1587 * S + lcRunHostPeelFarScrSize pfA)
    (40 * S - lcRunHostPeelFarScrSize pfA))
  have hEL : farA.1.encode.length ≤ 1 + 4 * rf.M_A.F := by
    rw [glueNodeMap_encode_length]; wr_omega
  sep_apply (show Assn.block (hp + 38 + 1577 * S + rf.M_A.F) rf.M_A.F *
      Assn.block (hp + 38 + 1577 * S + (rf.M_A.F + rf.M_A.F)) (2 * S - (rf.M_A.F + rf.M_A.F)) =
      Assn.block (hp + 38 + 1577 * S + rf.M_A.F) (2 * S - rf.M_A.F) by
    rw [block_merge_pa _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (hp + 38 + 1580 * S + farA.1.F) (rf.M_A.F - farA.1.F) *
      Assn.block (hp + 38 + 1580 * S + rf.M_A.F) (S - rf.M_A.F) =
      Assn.block (hp + 38 + 1580 * S + farA.1.F) (S - farA.1.F) by
    rw [block_merge_pa _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (hp + 38 + 1581 * S + farA.1.F) (rf.M_A.F - farA.1.F) *
      Assn.block (hp + 38 + 1581 * S + rf.M_A.F) (S - rf.M_A.F) =
      Assn.block (hp + 38 + 1581 * S + farA.1.F) (S - farA.1.F) by
    rw [block_merge_pa _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (hp + 38 + 1582 * S + farA.1.encode.length)
        (1 + 4 * rf.M_A.F - farA.1.encode.length) *
      Assn.block (hp + 38 + 1582 * S + (1 + 4 * rf.M_A.F)) (5 * S - (1 + 4 * rf.M_A.F)) =
      Assn.block (hp + 38 + 1582 * S + farA.1.encode.length) (5 * S - farA.1.encode.length) by
    rw [block_merge_pa _ _ _ (by wr_omega)]; congr 1; wr_omega)
  sep_apply (show Assn.block (hp + 38 + 1587 * S) (lcRunHostPeelFarScrSize pfA) *
      Assn.block (hp + 38 + 1587 * S + lcRunHostPeelFarScrSize pfA)
        (40 * S - lcRunHostPeelFarScrSize pfA) =
      Assn.block (hp + 38 + 1587 * S) (40 * S) by
    rw [block_merge_pa _ _ _ rfl]; congr 1; wr_omega)
  obtain ⟨junkA, hjEq, hjLe⟩ : ∃ J : Assn,
      (Assn.block (hp + 38 + 1577 * S + rf.M_A.F) (2 * S - rf.M_A.F) *
       Assn.block (hp + 38 + 1579 * S + rf.M_A.F) (S - rf.M_A.F) *
       Assn.block (hp + 38 + 1580 * S + farA.1.F) (S - farA.1.F) *
       Assn.block (hp + 38 + 1581 * S + farA.1.F) (S - farA.1.F) *
       Assn.block (hp + 38 + 1582 * S + farA.1.encode.length) (5 * S - farA.1.encode.length) *
       Assn.block (hp + 38 + 1587 * S) (40 * S)) = J ∧
      Assn.list (hp + 38 + 1577 * S) farA.2.1 *
      Assn.list (hp + 38 + 1579 * S) farA.2.2.1 *
      Assn.list (hp + 38 + 1580 * S) (tab farA.1.F farA.1.t0N) *
      Assn.list (hp + 38 + 1581 * S) (tab farA.1.F farA.1.t1N) *
      Assn.list (hp + 38 + 1582 * S) farA.1.encode * J ≤
        Assn.block (hp + 38 + 1577 * S) (50 * S) := by
    refine ⟨_, rfl, ?_⟩
    have hPack := peelA_pack_block (hp + 38 + 1577 * S) S rf.M_A.F farA.1.F farA.1.encode.length
      farA.2.1 farA.2.2.1 (tab farA.1.F farA.1.t0N) (tab farA.1.F farA.1.t1N) farA.1.encode
      hFarASideL hFarAOtnL (by simp) (by simp) rfl hMA_le hFarAFle (by wr_omega)
    rw [eA1, eA2, eA3, eA4, eA5] at hPack
    exact hPack
  sep_apply hjEq
  have hCost : lcRunHostPeelFarCost pfA + 300 ≤ 5000 * S :=
    pfA_cost_le_pa pfA S hS_pos hMA_le hOmC_le hW1Φ_le hW2Φ_le hpfA_cycL
  dsimp only [lcRunHostDoPeelASpec, lcRunHostDoPeelACost]
  sep_run
