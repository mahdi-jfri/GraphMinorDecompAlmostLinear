module

public import MinorDecomp.Dyn.WramDynInitPre

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Verification of `dynInit` (`dynInit_meets`)

Proves `dynInit_meets`, linking `evalMP`, `compileWitnessDTA`, `dynInitWriteHdr`, and
`dynInitFinalize` to meet `dynInitOpsSpec` in `dynInitCost` steps.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section DynInitTop

private def initRestFree {numColors : ℕ} (M k n S r hp : ℕ) (φ : MSO2Formula numColors) : Assn :=
  let b := hp + 1
  Assn.free (b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ)
    (dynInitArraysWords M k numColors φ n) *
  Assn.free (b + dynInitSpace M k numColors φ n) r *
  Assn.free (b + dynInitSpace M k numColors φ n + r) (S - dynInitSpace M k numColors φ n)

private theorem reassoc_free_split (a1 a2 a3 a4 a5 a6 a7 a8 a9 : Assn) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 =
    a1 * a2 * a3 * a4 * a5 * a6 * (a7 * a8 * a9) := by ac_rfl

private theorem dynInit_free_split_bundled {M k numColors n S r hp : ℕ}
    (φ : MSO2Formula numColors) (hS : dynInitSpace M k numColors φ n ≤ S) :
    let b := hp + 1
    let wComp := compileWitHeapNeed (dynEllAut k) numColors φ
    Assn.free hp (1 + S + r) ≤
      (hp ↦ 0) *
      Assn.block b 15 * Assn.block (b + 15) 11 * Assn.block (b + 26) 10 *
      Assn.block (b + 36) 4 *
      Assn.free (b + 40) (wComp + 0) *
      initRestFree M k n S r hp φ := by
  refine le_trans (dynInit_free_split φ hS) (le_of_eq ?_)
  dsimp only [initRestFree]
  exact reassoc_free_split _ _ _ _ _ _ _ _ _

private def compTables {numColors : ℕ} (k hp pAccOut hpComp1 : ℕ) (φ : MSO2Formula numColors) : Assn :=
  let A := witnessDTA (dynEllAut k) numColors φ
  Assn.list pAccOut (acceptTableList A) *
  Assn.list (pAccOut + A.numStates) (encodeWitDelta A) *
  Assn.free hpComp1 ((hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) + 0)

private theorem compTables_eq {numColors : ℕ} (k hp pAccOut hpComp1 : ℕ) (φ : MSO2Formula numColors) :
    let A := witnessDTA (dynEllAut k) numColors φ
    Assn.list pAccOut (acceptTableList A) *
    Assn.list (pAccOut + A.numStates) (encodeWitDelta A) *
    Assn.free hpComp1 ((hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) + 0) =
      compTables k hp pAccOut hpComp1 φ := rfl

private def initFinFrame {numColors : ℕ} (M k n S r phiAddr hp pAccOut hpComp1 : ℕ)
    (φ : MSO2Formula numColors) (h : DynHdr) : Assn :=
  let b := hp + 1
  Assn.list phiAddr φ.encode * (hp ↦ b) *
    Assn.list pAccOut (acceptTableList (witnessDTA (dynEllAut k) numColors φ)) *
    Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
    Assn.block (b + 36) (pAccOut - (b + 36)) *
    Assn.free (h.pScr + h.scrSize + r) (b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) *
    Assn.free (h.pScr + h.scrSize) r *
    Assn.free (b + dynInitSpace M k numColors φ n + r) (S - dynInitSpace M k numColors φ n)

private def initFinInBundle (d : DynInitRebuildsIn) : Assn :=
  let ell := dynEllAut d.k
  let A := witnessDTA ell d.numColors d.φ
  let σ := treeAlphabetSize ell (2 ^ d.numColors) 1
  let Q := A.numStates
  initArrZeroBundle d.h d.n *
  initEdgStZeroBundle d.h d.k *
  Assn.list d.h.pClCtx (List.replicate 2 0) *
  Assn.list d.h.pWitCtx (List.replicate (8 + d.n + σ * 2 * Q * Q) 0) *
  Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h)

private theorem reassoc_fin_split (a b c d e f : Assn) :
    a * b * c * d * e * f = (a * b * c * d * f) * e := by ac_rfl

private theorem reassoc_call_pre (c1 c2 hdr a1 a2 a3 a4 scr fr del : Assn) :
    (c1 * c2) * (hdr * ((a1 * a2 * a3 * a4 * scr) * (fr * (del * 1)))) =
    ((hdr * a1 * a2 * a3 * a4 * del * scr) * c1) * (c2 * (fr * 1)) := by ac_rfl

private theorem reassoc_post_join (c fPhi fHp fAcc fZero fGap1 fComp0 fFreeR fFreeRem
    pHdr pFin pDel pScr : Assn) :
    c * (fPhi * fHp * fAcc * fZero * fGap1 * fComp0 * fFreeR * fFreeRem) *
      (pHdr * (pFin * (pDel * pScr))) =
    fPhi * fHp * fFreeR *
      (pHdr * pFin * fAcc * fZero * pScr * fGap1 * pDel) * (fComp0 * fFreeRem * c) := by ac_rfl

private theorem reassoc_final_out (fPhi fHp fFreeR core fZero pScr gaps gc : Assn) :
    fPhi * fHp * fFreeR * (core * fZero * pScr * gaps) * gc =
    (fPhi * fHp * core * fZero * pScr * gaps * fFreeR) * gc := by ac_rfl

private theorem pure_left7 {P : Prop} (hP : P) (a1 a2 a3 a4 a5 a6 a7 : Assn) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 ≤ ⌜P⌝ * a1 * a2 * a3 * a4 * a5 * a6 * a7 := by
  simp only [mul_assoc]
  exact Assn.le_pure_mul hP le_rfl

private theorem pure_left7_call {P : Prop} (hP : P) (a1 a2 a3 a4 a5 a6 a7 : Assn) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 ≤ ⌜P⌝ * a1 * a2 * a3 * a4 * a5 * a6 * a7 :=
  pure_left7 hP a1 a2 a3 a4 a5 a6 a7

private theorem mul_iSup_right_le {ι : Sort*} {X : Assn} {f : ι → Assn} {R : Assn}
    (h : ∀ i, X * f i ≤ R) : X * (⨆ i, f i) ≤ R := by
  rw [Assn.mul_iSup]
  exact iSup_le h

private theorem mul_mul_pure_le {P : Prop} {A B Y R : Assn}
    (h : P → A * B * Y ≤ R) : A * (B * (⌜P⌝ * Y)) ≤ R := by
  rw [← mul_assoc A B, ← mul_assoc (A * B) ⌜P⌝, mul_comm (A * B) ⌜P⌝, mul_assoc, Assn.pure_mul_le]
  exact h

private theorem initFinInBundle_of_split {M k numColors n pWitAcc hpComp1 : ℕ}
    (φ : MSO2Formula numColors) (hM : 1 ≤ M) (h : DynHdr)
    (hh_eq : h = mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pWitAcc hpComp1) :
    let dFin : DynInitRebuildsIn := ⟨numColors, M, k, n, φ, h⟩
    Assn.free hpComp1 (dynInitArraysWords M k numColors φ n) ≤
      initFinInBundle dFin * Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) := by
  intro dFin
  refine le_trans (dynInit_arrays_split φ hM h hh_eq) (le_of_eq ?_)
  dsimp only [initFinInBundle, dFin]
  exact reassoc_fin_split _ _ _ _ _ _

private lemma free_merge_gap {hpComp1 gap wArr r : ℕ} :
    Assn.free hpComp1 (gap + 0) *
      (Assn.free (hpComp1 + gap) wArr * Assn.free (hpComp1 + gap + wArr) r) =
    Assn.free hpComp1 wArr * Assn.free (hpComp1 + wArr) r *
      Assn.free (hpComp1 + wArr + r) gap := by
  rw [Nat.add_zero, ← mul_assoc, ← Assn.free_add', Nat.add_assoc hpComp1 gap wArr,
    ← Assn.free_add', show gap + wArr + r = wArr + (r + gap) by omega,
    Assn.free_add', Assn.free_add', ← mul_assoc, Nat.add_assoc]

private theorem initRestFree_to_finBundle {M k numColors n S r hp pWitAcc hpComp1 : ℕ}
    (φ : MSO2Formula numColors) (hM : 1 ≤ M) (h : DynHdr)
    (hh_eq : h = mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pWitAcc hpComp1)
    (hhpComp_len : hpComp1 ≤ hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ) :
    let b := hp + 1
    let dFin : DynInitRebuildsIn := ⟨numColors, M, k, n, φ, h⟩
    Assn.free hpComp1 ((b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) + 0) *
      initRestFree M k n S r hp φ ≤
      initFinInBundle dFin *
      Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
      Assn.free (h.pScr + h.scrSize) r *
      Assn.free (h.pScr + h.scrSize + r) (b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) *
      Assn.free (b + dynInitSpace M k numColors φ n + r) (S - dynInitSpace M k numColors φ n) := by
  intro b dFin
  dsimp only [initRestFree, b]
  have hend : h.pScr + h.scrSize = hpComp1 + dynInitArraysWords M k numColors φ n := by
    rw [hh_eq]; exact mkInitDynHdr_end (M := M) (k := k) (numColors := numColors) (φ := φ)
      (n := n) (pWitAcc := pWitAcc) (hpComp1 := hpComp1)
  have hsp : hp + 1 + dynInitSpace M k numColors φ n =
      hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ + dynInitArraysWords M k numColors φ n := by
    unfold dynInitSpace; dsimp only; rw [← Nat.add_assoc, ← Nat.add_assoc]
  have hg1 : hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ =
      hpComp1 + (hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) :=
    (Nat.add_sub_of_le hhpComp_len).symm
  have hmerge : Assn.free hpComp1 ((hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) + 0) *
      (Assn.free (hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ) (dynInitArraysWords M k numColors φ n) *
        Assn.free (hp + 1 + dynInitSpace M k numColors φ n) r) =
      Assn.free hpComp1 (dynInitArraysWords M k numColors φ n) * Assn.free (h.pScr + h.scrSize) r *
      Assn.free (h.pScr + h.scrSize + r) (hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) := by
    rw [hsp, hend]
    conv_lhs =>
      arg 2; arg 1; arg 1; rw [hg1]
    conv_lhs =>
      arg 2; arg 2; arg 1; arg 1; rw [hg1]
    exact free_merge_gap
  have hmul :
      Assn.free hpComp1 ((hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) + 0) *
        (Assn.free (hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ) (dynInitArraysWords M k numColors φ n) *
          Assn.free (hp + 1 + dynInitSpace M k numColors φ n) r *
          Assn.free (hp + 1 + dynInitSpace M k numColors φ n + r) (S - dynInitSpace M k numColors φ n)) =
      (Assn.free hpComp1 ((hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) + 0) *
        (Assn.free (hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ) (dynInitArraysWords M k numColors φ n) *
          Assn.free (hp + 1 + dynInitSpace M k numColors φ n) r)) *
        Assn.free (hp + 1 + dynInitSpace M k numColors φ n + r) (S - dynInitSpace M k numColors φ n) :=
    (mul_assoc _ _ _).symm
  rw [hmul, hmerge]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (initFinInBundle_of_split φ hM h hh_eq) le_rfl) le_rfl) le_rfl

private lemma mk_hwhdrPre {ws M k numColors n b pAccOut hpComp1 : ℕ}
    (φ : MSO2Formula numColors)
    (hM : 1 ≤ M) (hb40 : b + 40 < 2 ^ ws)
    (hhdr_sc : dynInitScrSize M k n + dynCap M k n + dynScl k +
      dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
      leanHeightLimitLin M k n + leanHeightStepCLin M k n +
      leanRefinePotConst M k (leanSmallClosureC k) * 20 + dynBagCap k * dynBagCap k + 256 < 2 ^ ws)
    (hhpComp_tab : hpComp1 = pAccOut + dtaTableWords (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) 1
      (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hhpComp_eq : hpComp1 ≤ b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ)
    (hv_ops : b + dynInitSpace M k numColors φ n + dynOpsWsBound M k numColors φ n < 2 ^ ws) :
    let dHdr : DynHdrPtrsIn := ⟨M, k, numColors, (witnessDTA (dynEllAut k) numColors φ).numStates,
      n, pAccOut, hpComp1⟩
    DynInitWriteHdrPre ws b dHdr := by
  dsimp only
  refine ⟨hM, (witnessDTA (dynEllAut k) numColors φ).init.pos, by wr_omega, ?_, hhdr_sc,
    dynInit_hdrPtrs1_ws (M := M) (k := k) (φ := φ) rfl hhpComp_eq hv_ops,
    dynInit_hdrPtrs2_ws (M := M) (k := k) (φ := φ) rfl hhpComp_eq hv_ops⟩
  dsimp only
  have h1 : pAccOut ≤ hpComp1 := by rw [hhpComp_tab]; wr_omega
  have h2 : hpComp1 ≤ b + dynInitSpace M k numColors φ n := by
    unfold dynInitSpace; dsimp only; wr_omega
  wr_omega

private def dynInitFinCost (Kpow Ktree Kstats Kcl Kwit : ℕ) (d : DynInitRebuildsIn) : ℕ :=
  let ell := dynEllAut d.k
  let B := dynBagCap d.k
  let cCl := leanSmallClosureC d.k
  let Q := (witnessDTA ell d.numColors d.φ).numStates
  let σ := treeAlphabetSize ell (2 ^ d.numColors) 1
  let m := max d.n 1
  (Kpow * (2 * B + d.numColors + 3) + 17 * (σ * 2 * Q * Q) + 250) +
  (Ktree * (d.h.cap * d.h.B + d.n + 1) + Kstats * (d.h.cap + 1) + 54 * d.h.cap + 250) +
  (45 * m + Kcl * (m * (clEvalCost cCl ell + ell + 2) + 1) +
    Kwit * (m * (witEvalCost ell Q + ell + 2) + 1) + 250) + 60

private theorem se_of_le {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs₁ Hs₂ : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hle : Hs₁.prod ≤ Hs₂.prod) (h : SE w p names l c Hs₂ s Q) : SE w p names l c Hs₁ s Q :=
  h.tri.mono_pre fun _ => Assn.mul_le_mul_of_le le_rfl hle

private theorem se_split_init {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A F B1 B2 B3 B4 B5 B6 B7 : Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hle : F ≤ B1 * B2 * B3 * B4 * B5 * B6 * B7)
    (h : SE w p names l c [A, B1, B2, B3, B4, B5, B6, B7] s Q) :
    SE w p names l c [A, F] s Q :=
  se_of_le (by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    refine le_trans (Assn.mul_le_mul_of_le le_rfl hle) (le_of_eq (by ac_rfl))) h

private theorem se_bundle_comp {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 B : Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (heq : b1 * b2 * b3 = B)
    (h : SE w p names l c [a7, a1, a2, a3, a4, a5, a6, a8, B] s Q) :
    SE w p names l c [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3] s Q :=
  se_of_le (by
    simp only [List.prod_cons, List.prod_nil, mul_one, ← heq]
    exact le_of_eq (by ac_rfl)) h

private theorem se_gap1 {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a7 a1 a2 a3 a4 a5 a6 a8 B G : Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hle : a7 * a8 ≤ G)
    (h : SE w p names l c [a1, a2, a3, a4, a5, a6, G, B] s Q) :
    SE w p names l c [a7, a1, a2, a3, a4, a5, a6, a8, B] s Q :=
  se_of_le (by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have h1 : a7 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a8 * B))))))) =
        (a7 * a8) * (a1 * a2 * a3 * a4 * a5 * a6 * B) := by ac_rfl
    have h2 : G * (a1 * a2 * a3 * a4 * a5 * a6 * B) =
        a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (G * B)))))) := by ac_rfl
    rw [h1, ← h2]
    exact Assn.mul_le_mul_of_le hle le_rfl) h

private theorem reassoc_pre_tail (fHp fRest fPhi fGap1 fAcc fDel fComp0 fHdr : Assn) :
    fHp * (fRest * (fPhi * (fGap1 * ((fAcc * fDel * fComp0) * fHdr)))) =
    fHp * ((fComp0 * fRest) * (fPhi * (fGap1 * ((fAcc * fDel) * fHdr)))) := by
  ac_rfl

private theorem reassoc_to_tail (fHp fIn fZero fFreeR fFreeGap fFreeRem fPhi fGap1 fAcc fDel fHdr : Assn) :
    fHp * ((fIn * fZero * fFreeR * fFreeGap * fFreeRem) * (fPhi * (fGap1 * ((fAcc * fDel) * fHdr)))) =
    fHdr * (fIn * ((fPhi * fHp * fAcc * fZero * fGap1 * fFreeGap * fFreeR * fFreeRem) * fDel)) := by
  ac_rfl

private theorem dynInit_tail_se {ws : ℕ} {prog : Program} {finalizeP : ℕ}
    {Mfun B_M : ℕ → ℕ} {Kpow Ktree Kstats Kcl Kwit : ℕ}
    {numColors k n maxOps S r phiAddr hp pAccOut hpComp1 vEnd ell : ℕ}
    {φ : MSO2Formula numColors} {h : DynHdr} {names : List String}
    (hM : 1 ≤ Mfun k)
    (hfinC : Meets ws prog finalizeP
      ((dynInitFinalizeSpec ws).withCost fun d _ => dynInitFinCost Kpow Ktree Kstats Kcl Kwit d))
    (hfinPre : DynInitFinPre ws ⟨numColors, Mfun k, k, n, φ, h⟩)
    (hK : DynInitPhaseKeep ws (Mfun k) k n hp S r pAccOut hpComp1 vEnd φ h) :
    let M := Mfun k
    let b := hp + 1
    let dFin : DynInitRebuildsIn := ⟨numColors, M, k, n, φ, h⟩
    let A := witnessDTA (dynEllAut k) numColors φ
    SE ws prog names
      [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp, b, M, ell, hpComp1,
        A.numStates, A.init.1, pAccOut, pAccOut + A.numStates, vEnd, 0]
      ((dynInitFinCost Kpow Ktree Kstats Kcl Kwit dFin : ℤ) + 10)
      [Assn.list b h.toList, initFinInBundle dFin,
        initFinFrame M k n S r phiAddr hp pAccOut hpComp1 φ h,
        Assn.list (pAccOut + A.numStates) (encodeWitDelta A)]
      (Stmt.seq (Stmt.call 16 finalizeP [Expr.reg 7, Expr.reg 12, Expr.reg 14])
        (Stmt.ret (Expr.reg 15)))
      (fun o _ => (dynInitOpsSpec ws Mfun B_M).post ⟨numColors, k, φ, n, maxOps, S, r⟩
        [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] o.value) := by
  intro M b dFin A
  have hargs : EvalsArgs ws (argRegs [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp,
        b, M, ell, hpComp1, A.numStates, A.init.1, pAccOut, pAccOut + A.numStates, vEnd, 0])
      ([Assn.list b h.toList, initFinInBundle dFin,
        initFinFrame M k n S r phiAddr hp pAccOut hpComp1 φ h,
        Assn.list (pAccOut + A.numStates) (encodeWitDelta A)] : List Assn).prod
      [Expr.reg 7, Expr.reg 12, Expr.reg 14]
      [b, A.init.1, pAccOut + A.numStates] :=
    EvalsArgs.cons (EvalsTo.reg 7) (EvalsArgs.cons (EvalsTo.reg 12)
      (EvalsArgs.cons (EvalsTo.reg 14) EvalsArgs.nil))
  refine SE.call_seq hfinC dFin (c₁ := 10)
    (Hs₁ := [initFinFrame M k n S r phiAddr hp pAccOut hpComp1 φ h])
    (n := 5) hargs ?_ (by simp) rfl (fun v => ?_)
  · simp only [Spec.withCost, dynInitFinalizeSpec, List.prod_cons, List.prod_nil, Assn.credits_add]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (le_iSup _ b) le_rfl) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (le_iSup _ (pAccOut + A.numStates)) le_rfl) le_rfl)
    refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (pure_left7_call ⟨rfl, hfinPre⟩ _ _ _ _ _ _ _) le_rfl) le_rfl)
    dsimp only [initFinInBundle, dFin, A]
    exact reassoc_call_pre _ _ _ _ _ _ _ _ _ _
  · refine SE.ret (v := vEnd) (EvalsTo.reg 15) rfl rfl ?_
    simp only [Spec.withCost, dynInitFinalizeSpec, List.cons_append, List.nil_append,
      List.prod_cons, List.prod_nil, mul_one, Outcome.value, Expr.size]
    rw [← mul_assoc]
    refine mul_iSup_right_le fun b' => mul_iSup_right_le fun pD' =>
      mul_iSup_right_le fun hL => mul_iSup_right_le fun sL =>
      mul_iSup_right_le fun cL => mul_iSup_right_le fun clSt =>
      mul_iSup_right_le fun witSt => ?_
    simp only [mul_assoc]
    refine mul_mul_pure_le ?_
    rintro ⟨hargs_eq, -, hout⟩
    have hb_eq : b = b' := (List.cons.inj hargs_eq).1
    have hpD_eq : pAccOut + A.numStates = pD' :=
      (List.cons.inj (List.cons.inj (List.cons.inj hargs_eq).2).2).1
    subst hb_eq hpD_eq
    have hcore : DynTDCoreValid M k φ h
        { par := initParListFull h.cap n, left := initLeftList h.cap n, right := initRightList h.cap n,
          bagLen := initBLList h.cap n, bag := initBagFlat h.cap (dynBagCap k) n,
          edges := List.replicate (h.cap * (dynBagCap k * dynBagCap k)) 0,
          dep := initDepList h.cap n, height := hL, size := sL, cmp := cL,
          top := List.range n, clState := clSt, witState := witSt, freeStack := initFreeList h.cap n }
        (ColoredGraph.empty numColors n) (emptyHeapAT n) Fin.val :=
      dynInit_coreValid_of_out hM h hK.hh_def hout
    have hm_lt : max n 1 < leanShrinkThreshLin M k n := emptyHeapAT_m_lt_shrinkT hM k n
    have hht_lt : (emptyHeapAT n).tree.height (emptyHeapAT n).tree.root < leanHeightLimitLin M k n :=
      emptyHeapAT_height_lt_limit hM k n
    have hge_b : b ≤ h.pScr + h.scrSize := hK.hh_ge
    have hv_le_sp : vEnd ≤ b + dynInitSpace M k numColors φ n := by rw [hK.hvEnd]; exact hK.hh_end
    have hv_le : vEnd ≤ b + S := by
      have hsp : dynInitSpace M k numColors φ n ≤ S := hK.hsp_le_S
      wr_omega
    have hb_le_v : b ≤ vEnd := by rw [hK.hvEnd]; exact hK.hh_ge
    let aOut : DynTDArrays :=
      { par := initParListFull h.cap n, left := initLeftList h.cap n, right := initRightList h.cap n,
        bagLen := initBLList h.cap n, bag := initBagFlat h.cap (dynBagCap k) n,
        edges := List.replicate (h.cap * (dynBagCap k * dynBagCap k)) 0,
        dep := initDepList h.cap n, height := hL, size := sL, cmp := cL,
        top := List.range n, clState := clSt, witState := witSt, freeStack := initFreeList h.cap n }
    have hpost_all :
        [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] =
          [n, maxOps, k, numColors, phiAddr, φ.encode.length, hp] ∧
        vEnd ≤ b + dynInitSpace M k numColors φ n ∧
        b ≤ vEnd ∧ vEnd ≤ b + S ∧
        b + dynWsNeed M k numColors φ n < 2 ^ ws ∧
        h.PackedAt b (vEnd - b) ∧
        DynTDCoreValid M k φ h aOut (ColoredGraph.empty numColors n) (emptyHeapAT n) Fin.val ∧
        max n 1 < leanShrinkThreshLin M k n ∧
        (emptyHeapAT n).tree.height (emptyHeapAT n).tree.root < leanHeightLimitLin M k n ∧
        h.scrSize = dynInitScrSize M k n ∧
        h.pScr + h.scrSize = vEnd :=
      ⟨rfl, hv_le_sp, hb_le_v, hv_le, hK.hb_wsNeed, hK.hpk, hcore, hm_lt, hht_lt, hK.hscr_eq, hK.hvEnd.symm⟩
    have hmid : Assn.list b h.toList * initFinalizedBundle h k n φ hL sL cL clSt witSt *
        Assn.list pAccOut (acceptTableList A) *
        Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
        Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
        Assn.block (b + 36) (pAccOut - (b + 36)) *
        Assn.list (pAccOut + A.numStates) (encodeWitDelta A) ≤
        DynTDCoreHeap b h aOut (ColoredGraph.empty numColors n) φ *
        Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
        Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
        dynRepGaps b (vEnd - b) h := by
      refine le_trans (Assn.mul_le_mul_of_le le_rfl hK.hgap2) ?_
      rw [← hK.hh_pWitAcc, hK.hvEnd]
      exact le_of_eq (dynInit_final_join h hK.hh_def hge_b)
    have hgc_tail : Assn.free (h.pScr + h.scrSize + r)
          (b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) *
        Assn.free (b + dynInitSpace M k numColors φ n + r) (S - dynInitSpace M k numColors φ n) *
        $ ((10 : ℤ) - 5 - ↑(1 + 1)) ≤ Assn.gc := by
      have h1 : Assn.free (h.pScr + h.scrSize + r)
          (b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) ≤ Assn.gc := Assn.noDebt_list _ _
      have h2 : Assn.free (b + dynInitSpace M k numColors φ n + r)
          (S - dynInitSpace M k numColors φ n) ≤ Assn.gc := Assn.noDebt_list _ _
      have h3 : $ ((10 : ℤ) - 5 - ↑(1 + 1)) ≤ Assn.gc := Assn.credits_le_gc (by norm_num)
      calc _ ≤ Assn.gc * Assn.gc * Assn.gc :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3
        _ ≤ Assn.gc * Assn.gc := Assn.mul_le_mul_of_le Assn.gc_mul_gc_le le_rfl
        _ ≤ Assn.gc := Assn.gc_mul_gc_le
    dsimp only [dynInitOpsSpec]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ phiAddr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ h) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ aOut) le_rfl)
    have hre : $ ((10 : ℤ) - 5 - ↑(1 + 1)) * initFinFrame M k n S r phiAddr hp pAccOut hpComp1 φ h *
        (Assn.list b h.toList * (initFinalizedBundle h k n φ hL sL cL clSt witSt *
          (Assn.list (pAccOut + A.numStates) (encodeWitDelta A) *
            Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h)))) =
        Assn.list phiAddr φ.encode * (hp ↦ b) *
          Assn.free (h.pScr + h.scrSize) r *
          (Assn.list b h.toList * initFinalizedBundle h k n φ hL sL cL clSt witSt *
            Assn.list pAccOut (acceptTableList A) *
            Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
            Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
            Assn.block (b + 36) (pAccOut - (b + 36)) *
            Assn.list (pAccOut + A.numStates) (encodeWitDelta A)) *
          (Assn.free (h.pScr + h.scrSize + r)
              (b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) *
            Assn.free (b + dynInitSpace M k numColors φ n + r) (S - dynInitSpace M k numColors φ n) *
            $ ((10 : ℤ) - 5 - ↑(1 + 1))) := by
      dsimp only [initFinFrame]
      exact reassoc_post_join _ _ _ _ _ _ _ _ _ _ _ _ _
    have hfree_eq : Assn.free (h.pScr + h.scrSize) r = Assn.free vEnd r := by
      rw [hK.hvEnd]
    have hstep1 :
        $ ((10 : ℤ) - 5 - ↑(1 + 1)) * initFinFrame M k n S r phiAddr hp pAccOut hpComp1 φ h *
          (Assn.list b h.toList * (initFinalizedBundle h k n φ hL sL cL clSt witSt *
            (Assn.list (pAccOut + A.numStates) (encodeWitDelta A) *
              Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h)))) ≤
        (Assn.list phiAddr φ.encode * (hp ↦ b) *
          DynTDCoreHeap b h aOut (ColoredGraph.empty numColors n) φ *
          Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
          Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
          dynRepGaps b (vEnd - b) h * Assn.free vEnd r) * Assn.gc := by
      rw [hre]
      refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hmid) hgc_tail) ?_
      rw [hfree_eq]
      exact le_of_eq (reassoc_final_out _ _ _ _ _ _ _ _)
    refine le_trans hstep1 (Assn.mul_le_mul_of_le (pure_left7 hpost_all _ _ _ _ _ _ _) le_rfl)

set_option maxHeartbeats 400000 in
theorem dynInit_meets {ws : ℕ} {prog : Program}
    {f evalMP compileP writeHdrP finalizeP : ℕ}
    {Mfun B_M T_M Tfill Tcopy : ℕ → ℕ}
    {Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit : ℕ} {Kref : ℕ → ℕ}
    (hp_proc : prog.procs[f]? = some (dynInit evalMP compileP writeHdrP finalizeP))
    (hevalM : Meets ws prog evalMP
      (({ pre := fun k args => ⌜args = [k] ∧ B_M k < 2 ^ ws⌝,
          post := fun k args r => ⌜args = [k] ∧ r = Mfun k⌝ } : Spec ℕ).withCost fun k _ => T_M k))
    (hcomp : Meets ws prog compileP
      ((compileWitnessDTASpec ws).withCost fun ⟨numColors, ℓ, φ, _⟩ _ =>
        compileWitTimeNeed Tfill Tcopy ℓ numColors φ))
    (hwhdr : Meets ws prog writeHdrP ((dynInitWriteHdrSpec ws).withCost fun d _ =>
      dynWriteHdrScalarsCost Kpow Klog Kseq Kpot Ksh Kref ⟨d.M, d.k, d.numColors, d.Q, d.n⟩ +
        140 + (Kpow * (d.numColors + dynBagCap d.k + 2) + 220) + 60))
    (hfin : Meets ws prog finalizeP ((dynInitFinalizeSpec ws).withCost fun d _ =>
      let ell := dynEllAut d.k
      let B := dynBagCap d.k
      let cCl := leanSmallClosureC d.k
      let Q := (witnessDTA ell d.numColors d.φ).numStates
      let σ := treeAlphabetSize ell (2 ^ d.numColors) 1
      let m := max d.n 1
      (Kpow * (2 * B + d.numColors + 3) + 17 * (σ * 2 * Q * Q) + 250) +
      (Ktree * (d.h.cap * d.h.B + d.n + 1) + Kstats * (d.h.cap + 1) + 54 * d.h.cap + 250) +
      (45 * m + Kcl * (m * (clEvalCost cCl ell + ell + 2) + 1) +
        Kwit * (m * (witEvalCost ell Q + ell + 2) + 1) + 250) + 60)) :
    Meets ws prog f ((dynInitOpsSpec ws Mfun B_M).withCost fun d _ =>
      dynInitCost T_M Tfill Tcopy Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit Kref
        (Mfun d.k) d.k d.numColors d.φ d.n) := by
  have hcomp' := wrap_compWit hcomp
  have hfinC : Meets ws prog finalizeP
      ((dynInitFinalizeSpec ws).withCost fun d _ => dynInitFinCost Kpow Ktree Kstats Kcl Kwit d) := hfin
  clear hcomp hfin
  sep_enter d with hM hS hphi_ws hws
  sep_words
  rcases d with ⟨numColors, k, φ, n, maxOps, S, r⟩
  dsimp only at hM hS hphi_ws hws hwords hwords_1 hwords_2 hwords_3 ⊢
  wr_set M := Mfun k
  wr_set b := hp + 1
  have hW := dynInitWsFacts_of_pre (ws := ws) (M := M) (B_Mk := B_M k) (k := k)
    (numColors := numColors) (n := n) (hp := hp) (S := S) (r := r) (φ := φ) hS hws
  clear hS hphi_ws hws hwords hwords_1 hwords_2 hwords_3
  refine se_split_init (dynInit_free_split_bundled (M := M) (k := k) (n := n) (S := S) (r := r) (hp := hp) φ hW.hsp_le_S) ?_
  -- Phase 1: b := hp + 1; mem[hp] := b; mFac := evalMP(k); ell := 18 * k + 18
  have hb_lt := hW.hb_lt
  have hBM_lt := hW.hBM
  have hk18_lt := hW.hk_18
  have hb40_lt := hW.hb40
  sep_step -- b
  sep_step -- mem[hp] := b
  sep_step from k -- mFac
  clear hevalM hBM_lt
  sep_step -- ell
  have hell_eq : 18 * k + 18 = dynEllAut k := rfl
  clear hb_lt hk18_lt
  -- Phase 2: compileWitnessDTA
  have hcompPre : CompWitPre ws phiAddr (b + 36) (b + 40) ⟨numColors, dynEllAut k, φ, 0⟩ :=
    ⟨hW.hcomp_ws, by wr_omega, hW.hphi_len⟩
  sep_step from (⟨numColors, dynEllAut k, φ, 0⟩ : Σ nc : ℕ, ℕ × MSO2Formula nc × ℕ)
    with _ hpAcc_lo hhpComp_len
  clear hcomp' hcompPre hell_eq
  have hhpComp_eq : hpComp1 = pAccOut + dtaTableWords (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) 1
    (witnessDTA (dynEllAut k) numColors φ).numStates := hhpComp1
  rw [← hhpComp_eq] at hhpComp_len ⊢
  refine se_bundle_comp (compTables_eq k hp pAccOut hpComp1 φ) ?_
  -- Read 4-word compiler output header
  have hb36_ws : b + 36 + 4 ≤ 2 ^ ws := by wr_omega
  sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hvQ hvQInit hvPAcc hvPDelta
  subst vQ vQInit vPAcc vPDelta
  refine se_gap1 (dynInit_gap1_join hpAcc_lo) ?_
  clear hb36_ws hb40_lt
  -- Phase 3: write 36-word DynHdr via dynInitWriteHdr
  wr_set dHdr : DynHdrPtrsIn := ⟨M, k, numColors, (witnessDTA (dynEllAut k) numColors φ).numStates,
    n, pAccOut, hpComp1⟩
  have hQ_dHdr : (witnessDTA (dynEllAut k) numColors φ).numStates = dHdr.Q :=
    dHdr_Q_eq M k n pAccOut hpComp1 φ
  have hwhdrPre : DynInitWriteHdrPre ws b dHdr :=
    mk_hwhdrPre φ hM hW.hb40 hW.hhdr_sc hhpComp_eq hhpComp_len hW.hv_ops
  sep_step from dHdr -- writeHdrP
  clear hwhdr hwhdrPre hQ_dHdr
  -- Keep h abstract from here on so sep_step never unfolds mkInitDynHdr
  wr_set h := mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates
    n pAccOut hpComp1 with hh_def
  obtain ⟨hh_cap, hh_B, hmLive, hh_pWitAcc, hscr_eq⟩ :=
    mkInitDynHdr_fields M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates
      n pAccOut hpComp1
  rw [← hh_def] at hh_cap hh_B hmLive hh_pWitAcc hscr_eq
  have hpm : h.ParamsMatch M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n :=
    mkInitDynHdr_paramsMatch _ _ _ _ _ _ _
  have hctx_ws : h.pWitCtx + (8 + n + treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
      (witnessDTA (dynEllAut k) numColors φ).numStates *
      (witnessDTA (dynEllAut k) numColors φ).numStates) +
      h.Swit + 2 ^ numColors + 3 ^ h.B +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
      (witnessDTA (dynEllAut k) numColors φ).numStates *
      (witnessDTA (dynEllAut k) numColors φ).numStates + 64 < 2 ^ ws :=
    dynInit_ctxs_ws (M := M) (k := k) (φ := φ) rfl hhpComp_len hW.hv_ops
  have harr_ws : 2 * h.cap + h.cap * h.B + h.pFree + h.cap + 64 < 2 ^ ws :=
    dynInit_emptyArr_ws (M := M) (k := k) (φ := φ) rfl hhpComp_len hW.hv_ops
  have hreb_scr : dynShrinkScrWords M k n ≤ h.scrSize - dynScrZeroWords h :=
    dynInit_reb_scr
  have hh_end_eq : h.pScr + h.scrSize = hpComp1 + dynInitArraysWords M k numColors φ n := by
    rw [hh_def]; exact mkInitDynHdr_end (M := M) (k := k) (numColors := numColors) (φ := φ)
      (n := n) (pWitAcc := pAccOut) (hpComp1 := hpComp1)
  have hh_ge : b ≤ h.pScr + h.scrSize := by
    rw [hh_end_eq, hhpComp_eq]
    exact le_trans (Nat.le_add_right b 40) (le_trans hpAcc_lo
      (le_trans (Nat.le_add_right pAccOut _) (Nat.le_add_right _ _)))
  have hh_end : h.pScr + h.scrSize ≤ b + dynInitSpace M k numColors φ n := by
    rw [hh_end_eq]
    exact le_trans (Nat.add_le_add_right hhpComp_len _) (le_of_eq (by
      unfold dynInitSpace; dsimp only [b]; rw [show 36 + 4 = 40 from rfl]; simp only [Nat.add_assoc]))
  have hhi_acc : pAccOut + (witnessDTA (dynEllAut k) numColors φ).numStates ≤ hpComp1 := by
    rw [hhpComp_eq]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have hpk : h.PackedAt b (vEnd - b) := by
    rw [hvEnd]; exact mkInitDynHdr_packedAt hM hpAcc_lo hhi_acc
  have hh_def' : h = mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates
      n pAccOut hpComp1 := hh_def
  clear_value h
  have hgap2 := dynInit_gap2_le (M := M) (k := k) (n := n) (pAccOut := pAccOut)
    (hpComp1 := hpComp1) h hh_def' hhpComp_eq
  have hreb_ws : h.pScr + h.scrSize + dynOpsWsBound M k numColors φ n < 2 ^ ws :=
    lt_of_le_of_lt (Nat.add_le_add_right hh_end _) hW.hv_ops
  wr_set dFin : DynInitRebuildsIn := ⟨numColors, M, k, n, φ, h⟩
  have hfinPre : DynInitFinPre ws dFin :=
    ⟨hM, hpm, hmLive, hreb_scr, hctx_ws, harr_ws, hreb_ws⟩
  have hK : DynInitPhaseKeep ws M k n hp S r pAccOut hpComp1 vEnd φ h :=
    ⟨hh_def', hh_cap, hh_B, hh_pWitAcc, hscr_eq, hh_ge, hh_end, hpk, hgap2, hW.hb_wsNeed, hW.hsp_le_S, hvEnd⟩
  -- Phase 4: dynInitFinalize (contexts + empty arrays + both rebuilds)
  refine se_of_le ?_ (SE.credits_le (dynInit_tail_se (B_M := B_M) hM hfinC hfinPre hK) ?_)
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    have hsp := initRestFree_to_finBundle (M := M) (k := k) (n := n) (S := S) (r := r) (hp := hp)
      (pWitAcc := pAccOut) (hpComp1 := hpComp1) φ hM h hh_def' hhpComp_len
    dsimp only [compTables, initFinFrame]
    have hpre :
        (hp ↦ hp + 1) * (initRestFree M k n S r hp φ *
          (Assn.list phiAddr φ.encode * (Assn.block (hp + 1 + 36) (pAccOut - (hp + 1 + 36)) *
            ((Assn.list pAccOut (acceptTableList (witnessDTA (dynEllAut k) numColors φ)) *
              Assn.list (pAccOut + (witnessDTA (dynEllAut k) numColors φ).numStates)
                (encodeWitDelta (witnessDTA (dynEllAut k) numColors φ)) *
              Assn.free hpComp1 ((hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) + 0)) *
              Assn.list (hp + 1) h.toList)))) =
        (hp ↦ hp + 1) *
          ((Assn.free hpComp1 ((hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ - hpComp1) + 0) *
            initRestFree M k n S r hp φ) *
          (Assn.list phiAddr φ.encode * (Assn.block (hp + 1 + 36) (pAccOut - (hp + 1 + 36)) *
            ((Assn.list pAccOut (acceptTableList (witnessDTA (dynEllAut k) numColors φ)) *
              Assn.list (pAccOut + (witnessDTA (dynEllAut k) numColors φ).numStates)
                (encodeWitDelta (witnessDTA (dynEllAut k) numColors φ))) *
              Assn.list (hp + 1) h.toList)))) := reassoc_pre_tail _ _ _ _ _ _ _ _
    refine le_trans (le_of_eq hpre) ?_
    refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hsp le_rfl)) (le_of_eq ?_)
    exact reassoc_to_tail _ _ _ _ _ _ _ _ _ _ _
  · unfold dynInitCost dynInitFinCost
    dsimp only [dHdr, dFin]
    rw [hh_cap, hh_B]
    push_cast
    wr_linarith only []

end DynInitTop

end MinorDecomp.Dyn
