module

public import MinorDecomp.Dyn.WramZetaTrace0b

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Binary-Node Traceback Matcher (`zetaTraceTwoCheck`, `zetaTraceTwoInner`, `zetaTraceTwo`)

Implements and verifies the 2-child zero-backpointer matcher for top-down `zetaDP` traceback
(`WramZetaTrace1`, `[Dyn2023, Lemma 4.23, App. A.3]`):

* `zetaTraceTwoCheck`: evaluates one `(ey, ez)` pair via `zetaEvalTwoCand` + `zetaCheckWQ`.
* `zetaTraceTwoInner`: scans `pTabZ[0..lenZ)` for fixed `ey`, returning matching `iz < lenZ`
  (or `lenZ` if none).
* `zetaTraceTwo`: scans `pTabY[0..lenY) × pTabZ[0..lenZ)` and writes `(bestIy, bestIz)` to
  `pOut2[0..2)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section ZetaTraceTwo

private lemma repack_pQOut_tr2 {tw W : ℕ} (pQOut capOut : ℕ) {qsOut : List (BKState tw W)}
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

/-! ### 1. `zetaTraceTwoCheck` -/

/-- Evaluates one `(ey, ez)` pair (with `ez` at `pEz`) and tests whether it matches `pTarget`. -/
wram_def zetaTraceTwoCheck (evalTwoP checkWQP : ℕ)
    (tw, W, ell, qOff, qW, L, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
     sy, hy, ly, pWy, pQy, pEz, pTarget, pWOut, pQOut, pEvalScr, pInsScr) {
  sT := mem[pTarget]
  hT := mem[pTarget + 1]
  lT := mem[pTarget + 2]
  sz := mem[pEz]
  hz := mem[pEz + 1]
  lz := mem[pEz + 2]
  lSum := ly + lz
  hTot := hy + hz + lSum / L
  lTot := lSum % L
  ok := 0
  if sy + sz == sT {
    if hTot == hT {
      if lTot == lT {
        lenQ := evalTwoP(tw, W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
          pWy, pQy, pEz + 3, pEz + qOff, pWOut, pQOut, pEvalScr)
        ok := checkWQP(tw, W, ell, qW, pWOut, pQOut, lenQ, pTarget, pInsScr)
      }
    }
  }
  return ok
}

structure ZetaTraceTwoCheckIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ
  ey : ZetaEntry tw W
  ez : ZetaEntry tw W
  target : ZetaEntry tw W
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaTraceTwoCheckSpec (ws : ℕ) : Spec ZetaTraceTwoCheckIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWy : ℕ) (pQy : ℕ) (pEz : ℕ) (pTarget : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qOff, qW, d.L, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          d.ey.1, d.ey.2.1 / d.L, d.ey.2.1 % d.L, pWy, pQy, pEz, pTarget,
          pWOut, pQOut, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧ d.Z ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        d.ey.2.2.1 ⊆ pairFinset d.Y ∧ d.ez.2.2.1 ⊆ pairFinset d.Z ∧
        d.target.2.2.1 ⊆ pairFinset d.X ∧
        d.ey.1 + d.ez.1 < 2 ^ ws ∧ (d.ey.2.1 + d.ez.2.1) / d.L < 2 ^ ws ∧
        d.ey.2.1 % d.L + d.ez.2.1 % d.L < 2 ^ ws ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        pInsScr + zetaInsScrWords d.tw d.W < 2 ^ ws ∧
        d.capOut * qW + zetaEvalScrWords d.tw d.W + zetaInsScrWords d.tw d.W +
          zetaEntryWords d.tw d.W d.ell + B * B + 256 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.ey.2.2.1⟩) *
      Assn.list pQy (encodeBKState d.tw d.W d.ey.2.2.2) *
      Assn.list pEz (encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args ok =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWy : ℕ) (pQy : ℕ) (pEz : ℕ) (pTarget : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qOff, qW, d.L, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          d.ey.1, d.ey.2.1 / d.L, d.ey.2.1 % d.L, pWy, pQy, pEz, pTarget,
          pWOut, pQOut, pEvalScr, pInsScr] ∧
        ok = if ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey d.ez d.target then 1 else 0⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.ey.2.2.1⟩) *
      Assn.list pQy (encodeBKState d.tw d.W d.ey.2.2.2) *
      Assn.list pEz (encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

theorem zetaTraceTwoCheck_meets {ws : ℕ} {prog : Program} {f evalTwoP checkWQP : ℕ}
    {Teval Tchk : ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceTwoCheck evalTwoP checkWQP))
    (heval : Meets ws prog evalTwoP ((zetaEvalTwoCandSpec ws).withCost fun d _ => Teval d.tw d.W d.ell))
    (hchk : Meets ws prog checkWQP ((zetaCheckWQSpec ws).withCost fun d _ =>
      if d.qsOut.length ≤ bkMaxStates d.tw d.W then Tchk d.tw d.W d.ell
      else Tchk d.tw d.W d.ell + d.qsOut.length * Tchk d.tw d.W d.ell)) :
    Meets ws prog f ((zetaTraceTwoCheckSpec ws).withCost fun d _ =>
      Teval d.tw d.W d.ell + Tchk d.tw d.W d.ell + 120) := by
  sep_enter d with hcan hXB hYB hZB hBB hBW heyW hezW htW hsumS hsumD hsumL hcapOut hpIns_ws hws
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
  have hpEz_end : pEz + zetaEntryWords d.tw d.W d.ell ≤ 2 ^ ws := by
    have hlen : (encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez).length =
        zetaEntryWords d.tw d.W d.ell :=
      encodeZetaEntry_length
    have := ‹encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez ≠ [] →
        pEz + (encodeZetaEntry d.L d.tw d.W d.ell d.Z d.ez).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen, hZ_def]; wr_omega))
    rwa [hlen] at this
  have hqW_pos : 1 ≤ bkStateWords d.tw d.W := by unfold bkStateWords; wr_omega
  sep_apply (Assn.mul_le_mul_of_le
    (le_of_eq
        (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell) (adh := d.Z)
            (e := d.ez) pEz))
    (le_of_eq
        (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell) (adh := d.X)
            (e := d.target) pTarget)))
  sep_step -- sT := mem[pTarget]
  sep_step -- hT := mem[pTarget + 1]
  sep_step -- lT := mem[pTarget + 2]
  sep_step -- sz := mem[pEz]
  sep_step -- hz := mem[pEz + 1]
  sep_step -- lz := mem[pEz + 2]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsT hhT hlT hsz hhz hlz
  subst sT; subst hT; subst lT; subst sz; subst hz; subst lz
  -- The digits of `d.ey.2.1 + d.ez.2.1` (`zetaDigits_add`): every partial sum fits in a word.
  obtain ⟨hdig_hi, hdig_lo⟩ := zetaDigits_add d.L d.ey.2.1 d.ez.2.1
  have hhq_ws : d.ey.2.1 / d.L + d.ez.2.1 / d.L + (d.ey.2.1 % d.L + d.ez.2.1 % d.L) / d.L <
      2 ^ ws := hdig_hi ▸ hsumD
  have hhi_ws : d.ey.2.1 / d.L + d.ez.2.1 / d.L < 2 ^ ws :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hhq_ws
  have hlq_le : (d.ey.2.1 % d.L + d.ez.2.1 % d.L) / d.L ≤ d.ey.2.1 % d.L + d.ez.2.1 % d.L :=
    Nat.div_le_self _ _
  have hlm_le : (d.ey.2.1 % d.L + d.ez.2.1 % d.L) % d.L ≤ d.ey.2.1 % d.L + d.ez.2.1 % d.L :=
    Nat.mod_le _ _
  sep_step -- lSum := ly + lz
  subst lSum
  sep_step -- hTot := hy + hz + lSum / L
  subst hTot
  sep_step -- lTot := lSum % L
  subst lTot
  sep_step -- ok := 0
  sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
    (adh := d.X) (e := d.target) pTarget).symm
  sep_step -- if sy + sz == sT
  · sep_step -- if hTot == hT
    · sep_step -- if lTot == lT
      · have hd_eq : d.ey.2.1 + d.ez.2.1 = d.target.2.1 :=
          (zetaDigits_eq_iff d.L _ _).mp ⟨hdig_hi.trans hcond_1, hdig_lo.trans hcond_2⟩
        sep_step -- seq
        sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, d.Z,
          d.ey.2.2.1, d.ey.2.2.2, d.ez.2.2.1, d.ez.2.2.2, d.capOut⟩ : ZetaEvalTwoCandIn)
        have hqs_max : qsOut.length ≤ bkMaxStates d.tw d.W :=
          bkStateSetRep_length_le ‹BKStateSetRep qsOut _›
        have hqs_cap : qsOut.length ≤ d.capOut := le_trans hqs_max hcapOut
        have hqs_ws : qsOut.length * bkStateWords d.tw d.W + zetaEntryWords d.tw d.W d.ell +
            zetaInsScrWords d.tw d.W + (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by
          have := Nat.mul_le_mul_right (bkStateWords d.tw d.W) hqs_cap; wr_omega
        have hW_sub : (d.ey.2.2.1 ∪ d.ez.2.2.1) ∩ pairFinset d.X ⊆ pairFinset d.X :=
          Finset.inter_subset_right
        sep_step from (⟨d.tw, d.W, d.ell, d.X, (d.ey.2.2.1 ∪ d.ez.2.2.1) ∩ pairFinset d.X, qsOut,
          d.target, d.L⟩ : ZetaCheckWQIn)
        sep_apply (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le
            (le_of_eq (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W)
              (ell := d.ell) (adh := d.Z) (e := d.ez) pEz).symm)
            (Assn.list_le_block (a := pWOut) (encodeClAdj_length (d.ell + 1) _)))
          (repack_pQOut_tr2 pQOut d.capOut hqs_cap))
        have hiff : ((d.ey.2.2.1 ∪ d.ez.2.2.1) ∩ pairFinset d.X = d.target.2.2.1 ∧
            ∃ q ∈ qsOut, BKCharIso q d.target.2.2.2) ↔
            ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey d.ez d.target := by
          constructor
          · rintro ⟨hWe, q, hq, hi⟩
            obtain ⟨q', hq', hi'⟩ := (‹BKStateSetRep qsOut _›).1 q hq
            exact ⟨hcond, hd_eq, hWe, q', hq', bkCharIso_trans (bkCharIso_symm hi') hi⟩
          · rintro ⟨_, _, hWe, q', hq', hi⟩
            obtain ⟨q, hq, hi'⟩ := (‹BKStateSetRep qsOut _›).2.1 q' hq'
            exact ⟨hWe, q, hq, bkCharIso_trans hi' hi⟩
        have hok_eq : ok =
            if ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey d.ez d.target then 1 else 0 := by
          rw [hok]; simp only [hiff]
        simp only [hqs_max, ↓reduceIte]
        sep_step -- return ok
      · sep_step -- skip
        sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
          (adh := d.Z) (e := d.ez) pEz).symm
        have hnot : ¬ ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey d.ez d.target := by
          rintro ⟨_, hd, _, _⟩; exact hcond_2 (by rw [← hdig_lo, hd])
        have hok_eq : (0 : ℕ) =
            if ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey d.ez d.target then 1 else 0 := by
          simp [hnot]
        sep_step -- return ok
    · sep_step -- skip
      sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
        (adh := d.Z) (e := d.ez) pEz).symm
      have hnot : ¬ ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey d.ez d.target := by
        rintro ⟨_, hd, _, _⟩; exact hcond_1 (by rw [← hdig_hi, hd])
      have hok_eq : (0 : ℕ) =
          if ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey d.ez d.target then 1 else 0 := by
        simp [hnot]
      sep_step -- return ok
  · sep_step -- skip
    sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
      (adh := d.Z) (e := d.ez) pEz).symm
    have hnot : ¬ ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey d.ez d.target := by
      rintro ⟨hs, _, _, _⟩; exact hcond hs
    have hok_eq : (0 : ℕ) =
        if ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey d.ez d.target then 1 else 0 := by
      simp [hnot]
    sep_step -- return ok

/-! ### 2. `zetaTraceTwoInner` -/

/-- Scans `pTabZ[0..lenZ)` for fixed `ey` at `pEy`, returning first `bestIz < lenZ` matching
`pTarget` (or `lenZ` if none). -/
wram_def zetaTraceTwoInner (checkTwoP : ℕ)
    (tw, W, ell, Z, qOff, qW, L, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
     pEy, pTabZ, lenZ, pTarget, pWOut, pQOut, pEvalScr, pInsScr) {
  sy := mem[pEy]
  hy := mem[pEy + 1]
  ly := mem[pEy + 2]
  pWy := pEy + 3
  pQy := pEy + qOff
  best := lenZ
  j := 0
  while j < lenZ {
    if best == lenZ {
      pEz := pTabZ + j * Z
      ok := checkTwoP(tw, W, ell, qOff, qW, L, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
        sy, hy, ly, pWy, pQy, pEz, pTarget, pWOut, pQOut, pEvalScr, pInsScr)
      if ok == 1 {
        best := j
      }
    }
    j := j + 1
  }
  return best
}

structure ZetaTraceTwoInnerIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ
  ey : ZetaEntry tw W
  esZ : List (ZetaEntry tw W)
  target : ZetaEntry tw W
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaTraceTwoInnerSpec (ws : ℕ) : Spec ZetaTraceTwoInnerIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pEy : ℕ) (pTabZ : ℕ) (pTarget : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let Z := zetaEntryWords d.tw d.W d.ell
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, d.L, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pEy, pTabZ, d.esZ.length, pTarget, pWOut, pQOut, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧ d.Z ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        d.esZ.length ≤ d.capTab ∧
        d.ey.2.2.1 ⊆ pairFinset d.Y ∧ (∀ ez ∈ d.esZ, ez.2.2.1 ⊆ pairFinset d.Z) ∧
        d.target.2.2.1 ⊆ pairFinset d.X ∧
        (∀ ez ∈ d.esZ, d.ey.1 + ez.1 < 2 ^ ws ∧ (d.ey.2.1 + ez.2.1) / d.L < 2 ^ ws ∧
          d.ey.2.1 % d.L + ez.2.1 % d.L < 2 ^ ws) ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        pInsScr + zetaInsScrWords d.tw d.W < 2 ^ ws ∧
        d.capTab * Z + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + Z + B * B + 256 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pEy (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey) *
      Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args best =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pEy : ℕ) (pTabZ : ℕ) (pTarget : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let Z := zetaEntryWords d.tw d.W d.ell
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, d.L, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pEy, pTabZ, d.esZ.length, pTarget, pWOut, pQOut, pEvalScr, pInsScr] ∧
        best ≤ d.esZ.length ∧
        (best < d.esZ.length → ∃ hlt : best < d.esZ.length,
          ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey (d.esZ[best]'hlt) d.target) ∧
        (best = d.esZ.length → ∀ ez ∈ d.esZ,
          ¬ ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey ez d.target)⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pEy (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey) *
      Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

private irreducible_def TraceTwoInnerInv (d : ZetaTraceTwoInnerIn) (j best : ℕ) : Prop :=
  j ≤ d.esZ.length ∧ best ≤ d.esZ.length ∧
  (best < d.esZ.length → ∃ hlt : best < d.esZ.length,
    ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey (d.esZ[best]'hlt) d.target) ∧
  (best = d.esZ.length → ∀ r (hr : r < d.esZ.length), r < j →
    ¬ ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey (d.esZ[r]'hr) d.target)

set_option maxHeartbeats 600000 in
theorem zetaTraceTwoInner_meets {ws : ℕ} {prog : Program} {f checkTwoP : ℕ}
    {TchkTwo : ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceTwoInner checkTwoP))
    (hchk : Meets ws prog checkTwoP ((zetaTraceTwoCheckSpec ws).withCost fun d _ =>
      TchkTwo d.tw d.W d.ell)) :
    Meets ws prog f ((zetaTraceTwoInnerSpec ws).withCost fun d _ =>
      d.capTab * (TchkTwo d.tw d.W d.ell + 80) + 120) := by
  sep_enter d with hcan hXB hYB hZB hBB hBW hesZ_cap heyW hesZ_W htW hsum_ws hcapOut hpIns_ws hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hZ_def : zetaEntryWords d.tw d.W d.ell =
      3 + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W := rfl
  have hqW_pos : 1 ≤ bkStateWords d.tw d.W := by unfold bkStateWords; wr_omega
  have hZ_pos : 0 < zetaEntryWords d.tw d.W d.ell := by wr_omega
  have hpEy_end : pEy + zetaEntryWords d.tw d.W d.ell ≤ 2 ^ ws := by
    have hlen : (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey).length =
        zetaEntryWords d.tw d.W d.ell :=
      encodeZetaEntry_length
    have := ‹encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey ≠ [] →
        pEy + (encodeZetaEntry d.L d.tw d.W d.ell d.Y d.ey).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; exact hZ_pos))
    rwa [hlen] at this
  have hpTabZ_end : 0 < d.esZ.length → pTabZ + d.esZ.length * zetaEntryWords d.tw d.W d.ell ≤ 2 ^ ws := fun h => by
    have hlen : (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ).length =
        d.esZ.length * zetaEntryWords d.tw d.W d.ell :=
      encodeZetaTable_length
    have := ‹encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ ≠ [] →
        pTabZ + (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos h hZ_pos))
    rwa [hlen] at this
  sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
      (adh := d.Y) (e := d.ey) pEy)
  sep_step -- sy := mem[pEy]
  sep_step -- hy := mem[pEy + 1]
  sep_step -- ly := mem[pEy + 2]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsy hhy hly
  subst sy; subst hy; subst ly
  sep_step -- pWy := pEy + 3
  sep_step -- pQy := pEy + qOff
  sep_apply (show Assn.list (pEy + 3 + (d.ell + 1) * (d.ell + 1))
      (encodeBKState d.tw d.W d.ey.2.2.2) =
      Assn.list (pEy + (3 + (d.ell + 1) * (d.ell + 1))) (encodeBKState d.tw d.W d.ey.2.2.2) from
    congrArg (fun a => Assn.list a (encodeBKState d.tw d.W d.ey.2.2.2)) (Nat.add_assoc pEy 3 _))
  sep_step -- best := lenZ
  sep_step -- j := 0
  wr_set stepC := TchkTwo d.tw d.W d.ell + 80
  have hcr_init : (d.esZ.length : ℤ) * (stepC : ℤ) ≤ (d.capTab : ℤ) * (stepC : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right stepC hesZ_cap
  have hinv0 : TraceTwoInnerInv d 0 d.esZ.length := by
    rw [TraceTwoInnerInv_def]; exact ⟨Nat.zero_le _, le_rfl, fun h => by wr_omega, fun _ _ _ hr => by wr_omega⟩
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.tw, d.W, d.ell, zetaEntryWords d.tw d.W d.ell, 3 + (d.ell + 1) * (d.ell + 1),
        bkStateWords d.tw d.W, d.L,
        pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
        pEy, pTabZ, d.esZ.length, pTarget, pWOut, pQOut, pEvalScr, pInsScr,
        d.ey.1, d.ey.2.1 / d.L, d.ey.2.1 % d.L, pEy + 3, pEy + (3 + (d.ell + 1) * (d.ell + 1)),
        st.2.1, st.1, st.2.2.1, st.2.2.2],
      TraceTwoInnerInv d st.1 st.2.1,
      (d.esZ.length - st.1) * stepC + 16,
      [Assn.list pBag (d.HB.verts.sort (· ≤ ·)),
       Assn.list pEdges (encodeClAdj (d.ell + 1) d.HB),
       Assn.list pAdhX (d.X.sort (· ≤ ·)),
       Assn.list pAdhY (d.Y.sort (· ≤ ·)),
       Assn.list pAdhZ (d.Z.sort (· ≤ ·)),
       Assn.list pEy [d.ey.1, d.ey.2.1 / d.L, d.ey.2.1 % d.L],
       Assn.list (pEy + 3) (encodeClAdj (d.ell + 1) ⟨d.Y, d.ey.2.2.1⟩),
       Assn.list (pEy + (3 + (d.ell + 1) * (d.ell + 1))) (encodeBKState d.tw d.W d.ey.2.2.2),
       Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ),
       Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target),
       Assn.block pWOut ((d.ell + 1) * (d.ell + 1)),
       Assn.block pQOut (d.capOut * bkStateWords d.tw d.W),
       Assn.block pEvalScr (zetaEvalScrWords d.tw d.W),
       Assn.block pInsScr (zetaInsScrWords d.tw d.W)]⟩ : SInv))
    (fun st => d.esZ.length - st.1)
    from (0, d.esZ.length, 0, 0)
    with ⟨j, best, pEz0, ok0⟩
  · rw [TraceTwoInnerInv_def] at hinv; rcases hinv with ⟨hj_le, hb_le, hb_yes, hb_no⟩
    have hj_lt : j < d.esZ.length := by wr_omega
    have hstep_split : ((d.esZ.length : ℤ) - (j : ℤ)) * (stepC : ℤ) =
        ((d.esZ.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- seq
    sep_step -- if best == lenZ
    · have hpEz_ws : pTabZ + j * zetaEntryWords d.tw d.W d.ell < 2 ^ ws := by
        have hmul : (j + 1) * zetaEntryWords d.tw d.W d.ell ≤ d.esZ.length * zetaEntryWords d.tw d.W d.ell :=
          Nat.mul_le_mul_right _ hj_lt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have := hpTabZ_end (by wr_omega); wr_omega
      sep_step -- seq
      sep_step -- pEz := pTabZ + j * Z
      subst pEz
      sep_apply (assn_encodeZetaTable_split_at pTabZ hj_lt)
      have hez_mem : d.esZ[j]'hj_lt ∈ d.esZ := List.getElem_mem hj_lt
      have hez_W : (d.esZ[j]'hj_lt).2.2.1 ⊆ pairFinset d.Z := hesZ_W _ hez_mem
      obtain ⟨hsum_j1, hsum_j2, hsum_j3⟩ := hsum_ws _ hez_mem
      sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, d.Z, d.ey, d.esZ[j]'hj_lt, d.target,
        d.capOut, d.L⟩ : ZetaTraceTwoCheckIn)
      sep_apply (assn_encodeZetaTable_split_at pTabZ hj_lt).symm
      sep_step -- if ok == 1
      · have hm_j : ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey (d.esZ[j]'hj_lt) d.target := by
          by_contra hnot; simp [hnot] at hok; wr_omega
        have hinv' : TraceTwoInnerInv d (j + 1) j := by
          rw [TraceTwoInnerInv_def]
          exact ⟨by wr_omega, by wr_omega, fun _ => ⟨hj_lt, hm_j⟩, fun h => by wr_omega⟩
        sep_step -- best := j
        sep_step -- j := j + 1
      · have hnm_j : ¬ ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey (d.esZ[j]'hj_lt) d.target := by
          intro hm; simp [hm] at hok; wr_omega
        have hinv' : TraceTwoInnerInv d (j + 1) best := by
          rw [TraceTwoInnerInv_def]
          refine ⟨by wr_omega, hb_le, hb_yes, fun heq r hr hrlt => ?_⟩
          by_cases hrj : r < j
          · exact hb_no heq r hr hrj
          · have hreq : r = j := by wr_omega
            subst hreq; exact hnm_j
        sep_step -- skip
        sep_step -- j := j + 1
    · have hinv' : TraceTwoInnerInv d (j + 1) best := by
        rw [TraceTwoInnerInv_def]
        exact ⟨by wr_omega, hb_le, hb_yes, fun heq => absurd heq hcond_1⟩
      sep_step -- skip
      sep_step -- j := j + 1
  · rw [TraceTwoInnerInv_def] at hinv; rcases hinv with ⟨hj_le, hb_le, hb_yes, hb_no⟩
    have hj_eq : j = d.esZ.length := by wr_omega
    subst hj_eq
    have hnone : best = d.esZ.length → ∀ ez ∈ d.esZ,
        ¬ ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z d.ey ez d.target := by
      intro heq ez hez
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hez
      exact hb_no heq r hr hr
    sep_apply (show Assn.list (pEy + (3 + (d.ell + 1) * (d.ell + 1)))
        (encodeBKState d.tw d.W d.ey.2.2.2) =
        Assn.list (pEy + 3 + (d.ell + 1) * (d.ell + 1)) (encodeBKState d.tw d.W d.ey.2.2.2) from
      congrArg (fun a => Assn.list a (encodeBKState d.tw d.W d.ey.2.2.2))
        (Nat.add_assoc pEy 3 _).symm)
    sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
        (adh := d.Y) (e := d.ey) pEy).symm
    sep_step -- return best
  · rw [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul]; wr_omega

/-! ### 3. `zetaTraceTwo` -/

/-- Scans `pTabY[0..lenY) × pTabZ[0..lenZ)` for a matching pair `(ey, ez)` and writes
`(bestIy, bestIz)` to `pOut2[0..2)`. -/
wram_def zetaTraceTwo (innerP : ℕ)
    (tw, W, ell, Z, qOff, qW, L, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
     pTabY, lenY, pTabZ, lenZ, pTarget, pOut2, pWOut, pQOut, pEvalScr, pInsScr) {
  bestIy := lenY
  bestIz := lenZ
  i := 0
  while i < lenY {
    if bestIy == lenY {
      pEy := pTabY + i * Z
      iz := innerP(tw, W, ell, Z, qOff, qW, L, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
        pEy, pTabZ, lenZ, pTarget, pWOut, pQOut, pEvalScr, pInsScr)
      if iz < lenZ {
        bestIy := i
        bestIz := iz
      }
    }
    i := i + 1
  }
  mem[pOut2] := bestIy
  mem[pOut2 + 1] := bestIz
  return 0
}

structure ZetaTraceTwoIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ
  esY : List (ZetaEntry tw W)
  esZ : List (ZetaEntry tw W)
  target : ZetaEntry tw W
  capTab : ℕ
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaTraceTwoSpec (ws : ℕ) : Spec ZetaTraceTwoIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pTabY : ℕ) (pTabZ : ℕ) (pTarget : ℕ) (pOut2 : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let Z := zetaEntryWords d.tw d.W d.ell
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, d.L, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pTabY, d.esY.length, pTabZ, d.esZ.length, pTarget, pOut2, pWOut, pQOut, pEvalScr, pInsScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧ d.Z ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        d.esY.length ≤ d.capTab ∧ d.esZ.length ≤ d.capTab ∧
        (∀ ey ∈ d.esY, ey.2.2.1 ⊆ pairFinset d.Y) ∧
        (∀ ez ∈ d.esZ, ez.2.2.1 ⊆ pairFinset d.Z) ∧
        d.target.2.2.1 ⊆ pairFinset d.X ∧
        (∀ ey ∈ d.esY, ∀ ez ∈ d.esZ, ey.1 + ez.1 < 2 ^ ws ∧ (ey.2.1 + ez.2.1) / d.L < 2 ^ ws ∧
          ey.2.1 % d.L + ez.2.1 % d.L < 2 ^ ws) ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        pInsScr + zetaInsScrWords d.tw d.W < 2 ^ ws ∧
        d.capTab * Z + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + Z + B * B + 256 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY) *
      Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pOut2 2 *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args _ =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pTabY : ℕ) (pTabZ : ℕ) (pTarget : ℕ) (pOut2 : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (iy : ℕ) (iz : ℕ),
      let B := d.ell + 1
      let Z := zetaEntryWords d.tw d.W d.ell
      let qOff := 3 + B * B
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, Z, qOff, qW, d.L, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pTabY, d.esY.length, pTabZ, d.esZ.length, pTarget, pOut2, pWOut, pQOut, pEvalScr, pInsScr] ∧
        iy ≤ d.esY.length ∧ iz ≤ d.esZ.length ∧
        ((∃ ey ∈ d.esY, ∃ ez ∈ d.esZ, ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z ey ez d.target) →
          ∃ (hy : iy < d.esY.length) (hz : iz < d.esZ.length),
            ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z (d.esY[iy]'hy) (d.esZ[iz]'hz) d.target)⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY) *
      Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.list pOut2 [iy, iz] *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

private lemma block_two_split_tr2 (p : ℕ) :
    Assn.block p 2 = ⨆ a : ℕ, ⨆ b : ℕ, Assn.list p [a, b] := by
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 2
    · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hl
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Assn.pure_true, one_mul]
      exact le_trans (le_iSup (fun b' => Assn.list p [a, b']) b)
        (le_iSup (fun a' => ⨆ b', Assn.list p [a', b']) a)
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a; rw [iSup_le_iff]; intro b
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 2⌝ * Assn.list p l) [a, b])

private irreducible_def TraceTwoLoopInv (d : ZetaTraceTwoIn) (i bestIy bestIz : ℕ) : Prop :=
  i ≤ d.esY.length ∧ bestIy ≤ d.esY.length ∧ bestIz ≤ d.esZ.length ∧
  (bestIy < d.esY.length → ∃ (hy : bestIy < d.esY.length) (hz : bestIz < d.esZ.length),
    ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z (d.esY[bestIy]'hy) (d.esZ[bestIz]'hz) d.target) ∧
  (bestIy = d.esY.length → ∀ r (hr : r < d.esY.length), r < i → ∀ ez ∈ d.esZ,
    ¬ ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z (d.esY[r]'hr) ez d.target)

theorem zetaTraceTwo_meets {ws : ℕ} {prog : Program} {f innerP : ℕ}
    {Tinner : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceTwo innerP))
    (hinner : Meets ws prog innerP ((zetaTraceTwoInnerSpec ws).withCost fun d _ =>
      Tinner d.tw d.W d.ell d.capTab)) :
    Meets ws prog f ((zetaTraceTwoSpec ws).withCost fun d _ =>
      d.capTab * (Tinner d.tw d.W d.ell d.capTab + 100) + 120) := by
  sep_enter d with hcan hXB hYB hZB hBB hBW hesY_cap hesZ_cap hesY_W hesZ_W htW hsum_ws hcapOut hpIns_ws hws
  sep_apply (block_two_split_tr2 pOut2)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hZ_def : zetaEntryWords d.tw d.W d.ell =
      3 + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W := rfl
  have hZ_pos : 0 < zetaEntryWords d.tw d.W d.ell := by wr_omega
  have hpOut2_1 : pOut2 + 1 < 2 ^ ws := by
    have := ‹([a, b] : List ℕ) ≠ [] → pOut2 + ([a, b] : List ℕ).length ≤ 2 ^ ws› (by simp)
    simp at this; wr_omega
  have hpTabY_end : 0 < d.esY.length → pTabY + d.esY.length * zetaEntryWords d.tw d.W d.ell ≤ 2 ^ ws := fun h => by
    have hlen : (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY).length =
        d.esY.length * zetaEntryWords d.tw d.W d.ell :=
      encodeZetaTable_length
    have := ‹encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY ≠ [] →
        pTabY + (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos h hZ_pos))
    rwa [hlen] at this
  sep_step -- bestIy := lenY
  sep_step -- bestIz := lenZ
  sep_step -- i := 0
  wr_set stepC := Tinner d.tw d.W d.ell d.capTab + 100
  have hcr_init : (d.esY.length : ℤ) * (stepC : ℤ) ≤ (d.capTab : ℤ) * (stepC : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right stepC hesY_cap
  have hinv0 : TraceTwoLoopInv d 0 d.esY.length d.esZ.length := by
    rw [TraceTwoLoopInv_def]
    exact ⟨Nat.zero_le _, le_rfl, le_rfl, fun h => by wr_omega, fun _ _ _ hr => by wr_omega⟩
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.tw, d.W, d.ell, zetaEntryWords d.tw d.W d.ell, 3 + (d.ell + 1) * (d.ell + 1),
        bkStateWords d.tw d.W, d.L,
        pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
        pTabY, d.esY.length, pTabZ, d.esZ.length, pTarget, pOut2, pWOut, pQOut, pEvalScr, pInsScr,
        st.2.1, st.2.2.1, st.1, st.2.2.2.1, st.2.2.2.2],
      TraceTwoLoopInv d st.1 st.2.1 st.2.2.1,
      (d.esY.length - st.1) * stepC + 40,
      [Assn.list pBag (d.HB.verts.sort (· ≤ ·)),
       Assn.list pEdges (encodeClAdj (d.ell + 1) d.HB),
       Assn.list pAdhX (d.X.sort (· ≤ ·)),
       Assn.list pAdhY (d.Y.sort (· ≤ ·)),
       Assn.list pAdhZ (d.Z.sort (· ≤ ·)),
       Assn.list pTabY (encodeZetaTable d.L d.tw d.W d.ell d.Y d.esY),
       Assn.list pTabZ (encodeZetaTable d.L d.tw d.W d.ell d.Z d.esZ),
       Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target),
       Assn.list pOut2 [a, b],
       Assn.block pWOut ((d.ell + 1) * (d.ell + 1)),
       Assn.block pQOut (d.capOut * bkStateWords d.tw d.W),
       Assn.block pEvalScr (zetaEvalScrWords d.tw d.W),
       Assn.block pInsScr (zetaInsScrWords d.tw d.W)]⟩ : SInv))
    (fun st => d.esY.length - st.1)
    from (0, d.esY.length, d.esZ.length, 0, 0)
    with ⟨i, bestIy, bestIz, pEy0, iz0⟩
  · rw [TraceTwoLoopInv_def] at hinv; rcases hinv with ⟨hi_le, hby_le, hbz_le, hb_yes, hb_no⟩
    have hi_lt : i < d.esY.length := by wr_omega
    have hstep_split : ((d.esY.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.esY.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- seq
    sep_step -- if bestIy == lenY
    · have hpEy_ws : pTabY + i * zetaEntryWords d.tw d.W d.ell < 2 ^ ws := by
        have hmul : (i + 1) * zetaEntryWords d.tw d.W d.ell ≤ d.esY.length * zetaEntryWords d.tw d.W d.ell :=
          Nat.mul_le_mul_right _ hi_lt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have := hpTabY_end (by wr_omega); wr_omega
      sep_step -- seq
      sep_step -- pEy := pTabY + i * Z
      subst pEy
      sep_apply (assn_encodeZetaTable_split_at pTabY hi_lt)
      have hey_mem : d.esY[i]'hi_lt ∈ d.esY := List.getElem_mem hi_lt
      have hey_W : (d.esY[i]'hi_lt).2.2.1 ⊆ pairFinset d.Y := hesY_W _ hey_mem
      have hsum_i := hsum_ws _ hey_mem
      sep_step from (⟨d.tw, d.W, d.ell, d.HB, d.X, d.Y, d.Z, d.esY[i]'hi_lt, d.esZ, d.target,
        d.capTab, d.capOut, d.L⟩ : ZetaTraceTwoInnerIn)
      sep_apply (assn_encodeZetaTable_split_at pTabY hi_lt).symm
      sep_step -- if iz < lenZ
      · obtain ⟨hz_lt, hm_i⟩ := (‹iz < d.esZ.length → _›) hcond_2
        have hinv' : TraceTwoLoopInv d (i + 1) i iz := by
          rw [TraceTwoLoopInv_def]
          exact ⟨by wr_omega, by wr_omega, by wr_omega, fun _ => ⟨hi_lt, hz_lt, hm_i⟩, fun h => by wr_omega⟩
        sep_step -- seq
        sep_step -- bestIy := i
        sep_step -- bestIz := iz
        sep_step -- i := i + 1
      · have hiz_eq : iz = d.esZ.length := by wr_omega
        have hnm_i := (‹iz = d.esZ.length → _›) hiz_eq
        have hinv' : TraceTwoLoopInv d (i + 1) bestIy bestIz := by
          rw [TraceTwoLoopInv_def]
          refine ⟨by wr_omega, hby_le, hbz_le, hb_yes, fun heq r hr hrlt => ?_⟩
          by_cases hri : r < i
          · exact hb_no heq r hr hri
          · have hreq : r = i := by wr_omega
            subst hreq; exact hnm_i
        sep_step -- skip
        sep_step -- i := i + 1
    · have hinv' : TraceTwoLoopInv d (i + 1) bestIy bestIz := by
        rw [TraceTwoLoopInv_def]
        exact ⟨by wr_omega, hby_le, hbz_le, hb_yes, fun heq => absurd heq hcond_1⟩
      sep_step -- skip
      sep_step -- i := i + 1
  · rw [TraceTwoLoopInv_def] at hinv; rcases hinv with ⟨hi_le, hby_le, hbz_le, hb_yes, hb_no⟩
    have hi_eq : i = d.esY.length := by wr_omega
    subst hi_eq
    have hpost_ex : (∃ ey ∈ d.esY, ∃ ez ∈ d.esZ, ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z ey ez d.target) →
        ∃ (hy : bestIy < d.esY.length) (hz : bestIz < d.esZ.length),
          ZetaTwoMatch d.tw d.W d.HB d.X d.Y d.Z (d.esY[bestIy]'hy) (d.esZ[bestIz]'hz) d.target := by
      rintro ⟨ey, hey, ez, hez, hm⟩
      by_cases hlt : bestIy < d.esY.length
      · exact hb_yes hlt
      · have heq : bestIy = d.esY.length := by wr_omega
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hey
        exact absurd hm (hb_no heq r hr hr ez hez)
    sep_apply (show Assn.list pOut2 [a, b] = (pOut2 ↦ a) * (pOut2 + 1 ↦ b) from by simp [Assn.list])
    sep_step -- mem[pOut2] := bestIy
    sep_step -- mem[pOut2 + 1] := bestIz
    sep_apply (show (pOut2 ↦ bestIy) * (pOut2 + 1 ↦ bestIz) = Assn.list pOut2 [bestIy, bestIz] from by simp [Assn.list])
    sep_step -- return 0
  · rw [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul]; wr_omega

end ZetaTraceTwo

end MinorDecomp.Dyn
