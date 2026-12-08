module

public import MinorDecomp.Dyn.WramZetaTrace0

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# 1-Child Traceback Matcher (`WramZetaTrace0b`)

Implements and verifies the 1-child candidate check and table scan (`zetaTraceOneCheck`,
`zetaTraceOne`) for top-down `zetaDP` traceback (`[Dyn2023, Lemma 4.23, App. A.3]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section ZetaTraceOneMatcher

private lemma repack_pQOut_tr {tw W : ℕ} (pQOut capOut : ℕ) {qsOut : List (BKState tw W)}
    (hle : qsOut.length ≤ capOut) :
    Assn.list pQOut (encodeBKStateList tw W qsOut) *
      Assn.block (pQOut + qsOut.length * bkStateWords tw W)
        ((capOut - qsOut.length) * bkStateWords tw W) ≤
    Assn.block pQOut (capOut * bkStateWords tw W) := by
  have h1 := Assn.list_le_block (a := pQOut) (encodeBKStateList_length tw W qsOut)
  have h2 := Assn.mul_le_mul_of_le h1 (le_refl (Assn.block (pQOut + qsOut.length * bkStateWords tw W)
    ((capOut - qsOut.length) * bkStateWords tw W)))
  rw [← Assn.block_add, ← Nat.add_mul, Nat.add_sub_of_le hle] at h2
  exact h2

/-! ### `zetaTraceOneCheck` & `zetaTraceOne` -/

/-- Evaluates one 1-child DP entry `pEy` and checks whether it produces `pTarget`. -/
wram_def zetaTraceOneCheck (evalOneP checkWQP : ℕ)
    (tw, W, ell, qW, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY,
     pEy, pTarget, pWOut, pQOut, pEvalScr, pInsScr) {
  sT := mem[pTarget]
  hT := mem[pTarget + 1]
  lT := mem[pTarget + 2]
  sy := mem[pEy]
  hy := mem[pEy + 1]
  ly := mem[pEy + 2]
  ok := 0
  if sy == sT {
    if hy == hT {
      if ly == lT {
        wW := (ell + 1) * (ell + 1)
        lenQ := evalOneP(tw, W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY,
          pEy + 3, pEy + 3 + wW, pWOut, pQOut, pEvalScr)
        ok := checkWQP(tw, W, ell, qW, pWOut, pQOut, lenQ, pTarget, pInsScr)
      }
    }
  }
  return ok
}

structure ZetaTraceOneCheckIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  ey : ZetaEntry tw W
  target : ZetaEntry tw W
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaTraceOneCheckSpec (ws : ℕ) : Spec ZetaTraceOneCheckIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pEy : ℕ) (pTarget : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qW, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pEy, pTarget, pWOut, pQOut, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧
        d.ey.2.2.1 ⊆ pairFinset d.Y ∧ d.target.2.2.1 ⊆ pairFinset d.X ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        pInsScr + zetaInsScrWords d.tw d.W < 2 ^ ws ∧
        d.capOut * qW + zetaEvalScrWords d.tw d.W + zetaInsScrWords d.tw d.W +
          zetaEntryWords d.tw d.W d.ell + B * B + 256 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pEy (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args ok =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pEy : ℕ) (pTarget : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qW, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pEy, pTarget, pWOut, pQOut, pEvalScr, pInsScr] ∧
        ok = if ZetaOneMatch d.tw d.W d.HB d.X d.Y d.ey d.target then 1 else 0⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pEy (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

theorem zetaTraceOneCheck_meets {ws : ℕ} {prog : Program} {f evalOneP checkWQP : ℕ}
    {Teval Tchk : ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceOneCheck evalOneP checkWQP))
    (heval : Meets ws prog evalOneP ((zetaEvalOneCandSpec ws).withCost fun d _ => Teval d.tw d.W d.ell))
    (hchk : Meets ws prog checkWQP ((zetaCheckWQSpec ws).withCost fun d _ =>
      if d.qsOut.length ≤ bkMaxStates d.tw d.W then Tchk d.tw d.W d.ell
      else Tchk d.tw d.W d.ell + d.qsOut.length * Tchk d.tw d.W d.ell)) :
    Meets ws prog f ((zetaTraceOneCheckSpec ws).withCost fun d _ =>
      Teval d.tw d.W d.ell + Tchk d.tw d.W d.ell + 120) := by
  sep_enter d with hcan hXB hYB heyW htW hBB hBW hcapOut hpIns_ws hws
  have hXleB : d.X.card ≤ d.ell + 1 := le_trans (Finset.card_le_card hXB) hBB
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hZ_def : zetaEntryWords d.tw d.W d.ell =
      3 + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W := rfl
  have hpT_end : pTarget + zetaEntryWords d.tw d.W d.ell ≤ 2 ^ ws := by
    have hlen : (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target).length =
        zetaEntryWords d.tw d.W d.ell :=
      encodeZetaEntry_length
    have := ‹encodeZetaEntry d.L d.tw d.W d.ell d.X d.target ≠ [] →
        pTarget + (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen, hZ_def]; wr_omega))
    rwa [hlen] at this
  have hpEy_end : pEy + zetaEntryWords d.tw d.W d.ell ≤ 2 ^ ws := by
    have hlen : (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey).length =
        zetaEntryWords d.tw d.W d.ell :=
      encodeZetaEntry_length
    have := ‹encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey ≠ [] →
        pEy + (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen, hZ_def]; wr_omega))
    rwa [hlen] at this
  have hB_ws : d.ell + 1 < 2 ^ ws := by have := Nat.le_mul_self (d.ell + 1); wr_omega
  have hqW_pos : 1 ≤ bkStateWords d.tw d.W := by unfold bkStateWords; wr_omega
  sep_apply (Assn.mul_le_mul_of_le
    (le_of_eq
        (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell) (adh := d.Y)
            (e := d.ey) pEy))
    (le_of_eq
        (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell) (adh := d.X)
            (e := d.target) pTarget)))
  sep_step -- sT := mem[pTarget]
  sep_step -- hT := mem[pTarget + 1]
  sep_step -- lT := mem[pTarget + 2]
  sep_step -- sy := mem[pEy]
  sep_step -- hy := mem[pEy + 1]
  sep_step -- ly := mem[pEy + 2]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsT hhT hlT hsy hhy hly
  subst sT; subst hT; subst lT; subst sy; subst hy; subst ly
  sep_step -- ok := 0
  sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
    (adh := d.X) (e := d.target) pTarget).symm
  sep_step -- if sy == sT
  · sep_step -- if hy == hT
    · sep_step -- if ly == lT
      · have hd_eq := (zetaDigits_eq_iff d.L _ _).mp ⟨hcond_1, hcond_2⟩
        sep_step -- seq
        sep_step -- wW := (ell + 1) * (ell + 1)
        subst wW
        sep_step -- seq
        sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, d.ey.2.2.1, d.ey.2.2.2, d.capOut⟩ :
          ZetaEvalOneCandIn)
        have hqs_max : qsOut.length ≤ bkMaxStates d.tw d.W :=
          bkStateSetRep_length_le ‹BKStateSetRep qsOut _›
        have hqs_cap : qsOut.length ≤ d.capOut := le_trans hqs_max hcapOut
        have hqs_ws : qsOut.length * bkStateWords d.tw d.W + zetaEntryWords d.tw d.W d.ell +
            zetaInsScrWords d.tw d.W + (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by
          have := Nat.mul_le_mul_right (bkStateWords d.tw d.W) hqs_cap; wr_omega
        have hW_sub : d.ey.2.2.1 ∩ pairFinset d.X ⊆ pairFinset d.X := Finset.inter_subset_right
        sep_step from (⟨d.tw, d.W, d.ell, d.X, d.ey.2.2.1 ∩ pairFinset d.X, qsOut, d.target,
          d.L⟩ : ZetaCheckWQIn)
        sep_apply (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le
            (le_of_eq (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W)
              (ell := d.ell) (adh := d.Y) (e := d.ey) pEy).symm)
            (Assn.list_le_block (a := pWOut) (encodeClAdj_length (d.ell + 1) _)))
          (repack_pQOut_tr pQOut d.capOut hqs_cap))
        have hiff : (d.ey.2.2.1 ∩ pairFinset d.X = d.target.2.2.1 ∧
            ∃ q ∈ qsOut, BKCharIso q d.target.2.2.2) ↔
            ZetaOneMatch d.tw d.W d.HB d.X d.Y d.ey d.target := by
          constructor
          · rintro ⟨hWe, q, hq, hi⟩
            obtain ⟨q', hq', hi'⟩ := (‹BKStateSetRep qsOut _›).1 q hq
            exact ⟨hcond, hd_eq, hWe, q', hq', bkCharIso_trans (bkCharIso_symm hi') hi⟩
          · rintro ⟨_, _, hWe, q', hq', hi⟩
            obtain ⟨q, hq, hi'⟩ := (‹BKStateSetRep qsOut _›).2.1 q' hq'
            exact ⟨hWe, q, hq, bkCharIso_trans hi' hi⟩
        have hok_eq : ok = if ZetaOneMatch d.tw d.W d.HB d.X d.Y d.ey d.target then 1 else 0 := by
          rw [hok]; simp only [hiff]
        simp only [hqs_max, ↓reduceIte]
        sep_step -- return ok
      · sep_step -- skip
        sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
          (adh := d.Y) (e := d.ey) pEy).symm
        have hnot : ¬ ZetaOneMatch d.tw d.W d.HB d.X d.Y d.ey d.target := by
          rintro ⟨_, hd, _, _⟩; exact hcond_2 (by rw [hd])
        have hok_eq : (0 : ℕ) =
            if ZetaOneMatch d.tw d.W d.HB d.X d.Y d.ey d.target then 1 else 0 := by
          simp [hnot]
        sep_step -- return ok
    · sep_step -- skip
      sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
        (adh := d.Y) (e := d.ey) pEy).symm
      have hnot : ¬ ZetaOneMatch d.tw d.W d.HB d.X d.Y d.ey d.target := by
        rintro ⟨_, hd, _, _⟩; exact hcond_1 (by rw [hd])
      have hok_eq : (0 : ℕ) = if ZetaOneMatch d.tw d.W d.HB d.X d.Y d.ey d.target then 1 else 0 := by
        simp [hnot]
      sep_step -- return ok
  · sep_step -- skip
    sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
      (adh := d.Y) (e := d.ey) pEy).symm
    have hnot : ¬ ZetaOneMatch d.tw d.W d.HB d.X d.Y d.ey d.target := by
      rintro ⟨hs, _, _, _⟩; exact hcond hs
    have hok_eq : (0 : ℕ) = if ZetaOneMatch d.tw d.W d.HB d.X d.Y d.ey d.target then 1 else 0 := by
      simp [hnot]
    sep_step -- return ok

/-- Scans 1-child table `pTabY[0..lenY)` for an entry matching `pTarget`, returning `best < lenY`. -/
wram_def zetaTraceOne (checkOneP : ℕ)
    (tw, W, ell, Z, qW, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY,
     pTabY, lenY, pTarget, pWOut, pQOut, pEvalScr, pInsScr) {
  best := lenY
  i := 0
  while i < lenY {
    if best == lenY {
      pEy := pTabY + i * Z
      ok := checkOneP(tw, W, ell, qW, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY,
        pEy, pTarget, pWOut, pQOut, pEvalScr, pInsScr)
      if ok == 1 {
        best := i
      }
    }
    i := i + 1
  }
  return best
}

structure ZetaTraceOneIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  esY : List (ZetaEntry tw W)
  target : ZetaEntry tw W
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaTraceOneSpec (ws : ℕ) : Spec ZetaTraceOneIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pTabY : ℕ) (pTarget : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let Z := zetaEntryWords d.tw d.W d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qW, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pTabY, d.esY.length, pTarget,
          pWOut, pQOut, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        d.esY.length ≤ d.capTab ∧
        (∀ ey ∈ d.esY, ey.2.2.1 ⊆ pairFinset d.Y) ∧
        d.target.2.2.1 ⊆ pairFinset d.X ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        pInsScr + zetaInsScrWords d.tw d.W < 2 ^ ws ∧
        d.capTab * Z + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + Z + B * B + 256 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args best =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pTabY : ℕ) (pTarget : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let Z := zetaEntryWords d.tw d.W d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qW, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pTabY, d.esY.length, pTarget,
          pWOut, pQOut, pEvalScr, pInsScr] ∧
        best ≤ d.esY.length ∧
        ((∃ ey ∈ d.esY, ZetaOneMatch d.tw d.W d.HB d.X d.Y ey d.target) →
          ∃ hlt : best < d.esY.length, ZetaOneMatch d.tw d.W d.HB d.X d.Y (d.esY[best]'hlt) d.target)⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

private irreducible_def TraceOneLoopInv (d : ZetaTraceOneIn) (i best : ℕ) : Prop :=
  i ≤ d.esY.length ∧ best ≤ d.esY.length ∧
  (best < d.esY.length → ∃ hlt : best < d.esY.length,
    ZetaOneMatch d.tw d.W d.HB d.X d.Y (d.esY[best]'hlt) d.target) ∧
  (best = d.esY.length → ∀ j (hj : j < d.esY.length), j < i →
    ¬ ZetaOneMatch d.tw d.W d.HB d.X d.Y (d.esY[j]'hj) d.target)

theorem zetaTraceOne_meets {ws : ℕ} {prog : Program} {f checkOneP : ℕ}
    {TchkOne : ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceOne checkOneP))
    (hchk : Meets ws prog checkOneP ((zetaTraceOneCheckSpec ws).withCost fun d _ =>
      TchkOne d.tw d.W d.ell)) :
    Meets ws prog f ((zetaTraceOneSpec ws).withCost fun d _ =>
      d.capTab * (TchkOne d.tw d.W d.ell + 80) + 100) := by
  sep_enter d with hcan hXB hYB hBB hBW hesY_cap hesY_W htW hcapOut hpIns_ws hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hZ_pos : 0 < zetaEntryWords d.tw d.W d.ell := by unfold zetaEntryWords; wr_omega
  have hpTabY_end : 0 < d.esY.length → pTabY + d.esY.length * zetaEntryWords d.tw d.W d.ell ≤ 2 ^ ws := fun h => by
    have hlen : (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY).length =
        d.esY.length * zetaEntryWords d.tw d.W d.ell :=
      encodeZetaTable_length
    have := ‹encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY ≠ [] →
        pTabY + (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos h hZ_pos))
    rwa [hlen] at this
  sep_step -- best := lenY
  sep_step -- i := 0
  wr_set stepC := TchkOne d.tw d.W d.ell + 80
  have hcr_init : (d.esY.length : ℤ) * (stepC : ℤ) ≤ (d.capTab : ℤ) * (stepC : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right stepC hesY_cap
  have hinv0 : TraceOneLoopInv d 0 d.esY.length := by
    rw [TraceOneLoopInv_def]; exact ⟨Nat.zero_le _, le_rfl, fun h => by wr_omega, fun _ _ _ hj => by wr_omega⟩
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.tw, d.W, d.ell, zetaEntryWords d.tw d.W d.ell, bkStateWords d.tw d.W,
        pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pAdhY, d.Y.card,
        pTabY, d.esY.length, pTarget, pWOut, pQOut, pEvalScr, pInsScr,
        st.2.1, st.1, st.2.2.1, st.2.2.2],
      TraceOneLoopInv d st.1 st.2.1,
      (d.esY.length - st.1) * stepC + 16,
      [Assn.list pBag (d.HB.verts.sort (· ≤ ·)),
       Assn.list pEdges (encodeClAdj (d.ell + 1) d.HB),
       Assn.list pAdhX (d.X.sort (· ≤ ·)),
       Assn.list pAdhY (d.Y.sort (· ≤ ·)),
       Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY),
       Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target),
       Assn.block pWOut ((d.ell + 1) * (d.ell + 1)),
       Assn.block pQOut (d.capOut * bkStateWords d.tw d.W),
       Assn.block pEvalScr (zetaEvalScrWords d.tw d.W),
       Assn.block pInsScr (zetaInsScrWords d.tw d.W)]⟩ : SInv))
    (fun st => d.esY.length - st.1)
    from (0, d.esY.length, 0, 0)
    with ⟨i, best, pEy0, ok0⟩
  · rw [TraceOneLoopInv_def] at hinv; rcases hinv with ⟨hi_le, hb_le, hb_yes, hb_no⟩
    have hi_lt : i < d.esY.length := by wr_omega
    have hstep_split : ((d.esY.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.esY.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- seq
    sep_step -- if best == lenY
    · have hpEy_ws : pTabY + i * zetaEntryWords d.tw d.W d.ell < 2 ^ ws := by
        have hmul : (i + 1) * zetaEntryWords d.tw d.W d.ell ≤ d.esY.length * zetaEntryWords d.tw d.W d.ell :=
          Nat.mul_le_mul_right _ hi_lt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have := hpTabY_end (by wr_omega); wr_omega
      sep_step -- seq
      sep_step -- pEy := pTabY + i * Z
      subst pEy
      sep_apply (assn_encodeZetaTable_split_at pTabY hi_lt)
      have hey_W : (d.esY[i]'hi_lt).2.2.1 ⊆ pairFinset d.Y := hesY_W _ (List.getElem_mem hi_lt)
      sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, d.esY[i]'hi_lt, d.target, d.capOut,
        d.L⟩ : ZetaTraceOneCheckIn)
      sep_apply (assn_encodeZetaTable_split_at pTabY hi_lt).symm
      sep_step -- if ok == 1
      · have hm_i : ZetaOneMatch d.tw d.W d.HB d.X d.Y (d.esY[i]'hi_lt) d.target := by
          by_contra hnot; simp [hnot] at hok; wr_omega
        have hinv' : TraceOneLoopInv d (i + 1) i := by
          rw [TraceOneLoopInv_def]
          exact ⟨by wr_omega, by wr_omega, fun _ => ⟨hi_lt, hm_i⟩, fun h => by wr_omega⟩
        sep_step -- best := i
        sep_step -- i := i + 1
      · have hnm_i : ¬ ZetaOneMatch d.tw d.W d.HB d.X d.Y (d.esY[i]'hi_lt) d.target := by
          intro hm; simp [hm] at hok; wr_omega
        have hinv' : TraceOneLoopInv d (i + 1) best := by
          rw [TraceOneLoopInv_def]
          refine ⟨by wr_omega, hb_le, hb_yes, fun heq j hj hjlt => ?_⟩
          by_cases hji : j < i
          · exact hb_no heq j hj hji
          · have hjeq : j = i := by wr_omega
            subst hjeq; exact hnm_i
        sep_step -- skip
        sep_step -- i := i + 1
    · have hinv' : TraceOneLoopInv d (i + 1) best := by
        rw [TraceOneLoopInv_def]
        exact ⟨by wr_omega, hb_le, hb_yes, fun heq => absurd heq hcond_1⟩
      sep_step -- skip
      sep_step -- i := i + 1
  · rw [TraceOneLoopInv_def] at hinv; rcases hinv with ⟨hi_le, hb_le, hb_yes, hb_no⟩
    have hi_eq : i = d.esY.length := by wr_omega
    subst hi_eq
    have hpost_ex : (∃ ey ∈ d.esY, ZetaOneMatch d.tw d.W d.HB d.X d.Y ey d.target) →
        ∃ hlt : best < d.esY.length, ZetaOneMatch d.tw d.W d.HB d.X d.Y (d.esY[best]'hlt) d.target := by
      rintro ⟨ey, hey, hm⟩
      by_cases hlt : best < d.esY.length
      · exact hb_yes hlt
      · have heq : best = d.esY.length := by wr_omega
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hey
        exact absurd hm (hb_no heq j hj hj)
    sep_step -- return best
  · simp only [Nat.cast_zero, sub_zero]; push_cast; wr_linarith

end ZetaTraceOneMatcher

end MinorDecomp.Dyn
