module

public import MinorDecomp.Dyn.WramImproveHeightMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Overflow-Safe Sequence Fill, In-Place Reversal, and Live-Node `hiLongestPath` (`[Dyn2023, §6]`)

Provides three verified Word-RAM building blocks for the unbalanced-prefix stage of
`dynImproveHeight`:

* `dynImproveFillSeqs` (`70 * a + 40`): fills `pH[2..a]` and `pN[2..a]` with `seqH c a i` and
  `seqN c a i` without ever computing `seqN c a 1`, so only the linear bound
  `seqN c a 2 + seqH c a 2 + a + 32 < 2 ^ ws` is required.
* `dynImproveReverse` (`60 * l.length + 40`): reverses `pW[0..len)` in place so the top-down
  prefix produced by `hiGetUnbalLoop` becomes bottom-up (`RefPrefixOk`) for `refRefine`.
* `dynImproveLongestPath_meets` (`100 * height[r] + 50`): live-node-only specification for
  `hiLongestPath` (`WramHeightImprove.lean`) requiring `DynImproveLive` instead of invariants
  on retired slots.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

private lemma block_pop_one_imp (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [a])

/-! ## Section 1: Overflow-Safe `dynImproveFillSeqs` (`pH[2..a]`, `pN[2..a]`) -/

section DynImproveFillSeqs

/-- Overflow-safe fill of `pH[2..a]` with `seqH c a i` and `pN[2..a]` with `seqN c a i`
(`O(a + 1)`): stops at `i = 2` so `seqN c a 1` (which can exceed `N`) is never computed. -/
wram_def dynImproveFillSeqs (c, a, pH, pN) {
  hCur := c * c
  nCur := c
  i := a
  while 1 < i {
    mem[pH + i] := hCur
    mem[pN + i] := nCur
    if 2 < i {
      nCur := nCur * hCur
      hCur := hCur * c
    }
    i := i - 1
  }
  return 0
}

def dynImproveFillSeqsSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (c, a) args =>
    ⨆ (pH : ℕ) (pN : ℕ),
      ⌜args = [c, a, pH, pN] ∧ 2 ≤ c ∧ 2 ≤ a ∧
        seqN c a 2 + seqH c a 2 + a + 32 < 2 ^ ws⌝ *
      Assn.block pH (a + 1) * Assn.block pN (a + 1)
  post := fun (c, a) args r =>
    ⨆ (pH : ℕ) (pN : ℕ) (hs : List ℕ) (ns : List ℕ),
      ⌜args = [c, a, pH, pN] ∧ r = 0 ∧
        hs.length = a + 1 ∧ ns.length = a + 1 ∧
        (∀ i, 2 ≤ i → i ≤ a → hs.getD i 0 = seqH c a i ∧ ns.getD i 0 = seqN c a i)⌝ *
      Assn.list pH hs * Assn.list pN ns

private irreducible_def DynImpFillInv (c a i : ℕ) (hs ns : List ℕ) : Prop :=
  1 ≤ i ∧ i ≤ a ∧ hs.length = a + 1 ∧ ns.length = a + 1 ∧
  ∀ j, i < j → j ≤ a → hs.getD j 0 = seqH c a j ∧ ns.getD j 0 = seqN c a j

theorem dynImproveFillSeqs_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dynImproveFillSeqs) :
    Meets ws prog f ((dynImproveFillSeqsSpec ws).withCost fun (_, a) _ => 70 * a + 40) := by
  sep_enter ⟨c, a⟩ with hc ha2 hws
  sep_apply (show Assn.block pH (a + 1) = ⨆ initH : List ℕ, ⌜initH.length = a + 1⌝ * Assn.list pH initH from rfl)
  sep_apply (show Assn.block pN (a + 1) = ⨆ initN : List ℕ, ⌜initN.length = a + 1⌝ * Assn.list pN initN from rfl)
  sep_words
  have hcc_le : c * c ≤ seqH c a 2 := by
    unfold seqH
    rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hcc_ws : c * c < 2 ^ ws := by wr_omega
  have hmonoH : ∀ j, 2 ≤ j → j ≤ a → seqH c a j ≤ seqH c a 2 := fun j hj2 hja => by
    unfold seqH; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hmonoN : ∀ j, 2 ≤ j → j ≤ a → seqN c a j ≤ seqN c a 2 := fun j hj2 hja => by
    unfold seqN; apply Nat.pow_le_pow_right (by wr_omega)
    have h1 := two_mul_triNum (a - j + 1)
    have h2 := two_mul_triNum (a - 2 + 1)
    have h3 : (a - j + 1) * (a - j + 1 + 1) ≤ (a - 2 + 1) * (a - 2 + 1 + 1) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  sep_step -- hCur := c * c
  sep_step -- nCur := c
  sep_step -- i := a
  sep_while (fun st : ℕ × List ℕ × List ℕ =>
    (⟨[c, a, pH, pN, if st.1 ≤ 1 then seqH c a 2 else seqH c a st.1,
        if st.1 ≤ 1 then seqN c a 2 else seqN c a st.1, st.1],
      DynImpFillInv c a st.1 st.2.1 st.2.2,
      70 * (st.1 - 1) + 12,
      [Assn.list pH st.2.1, Assn.list pN st.2.2]⟩ : SInv))
    (fun st => st.1 - 1)
    from (a, initH, initN)
    with ⟨i, hs, ns⟩
  · rw [DynImpFillInv_def] at hinv
    rcases hinv with ⟨hi1, hi_le, hhl, hnl, hdone⟩
    have hi_gt1 : 1 < i := hcond
    have hi_nle1 : ¬ i ≤ 1 := by wr_omega
    have hpH_i : pH + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpN_i : pN + i < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hHi_val : (if i ≤ 1 then seqH c a 2 else seqH c a i) = seqH c a i := by simp [hi_nle1]
    have hNi_val : (if i ≤ 1 then seqN c a 2 else seqN c a i) = seqN c a i := by simp [hi_nle1]
    sep_step -- mem[pH + i] := hCur
    sep_step -- mem[pN + i] := nCur
    have hinv_next : DynImpFillInv c a (i - 1) (hs.set i (if i ≤ 1 then seqH c a 2 else seqH c a i))
        (ns.set i (if i ≤ 1 then seqN c a 2 else seqN c a i)) := by
      rw [DynImpFillInv_def]
      refine ⟨by wr_omega, by wr_omega, by simp [hhl], by simp [hnl], fun j hj1 hja => ?_⟩
      by_cases hji : j = i
      · subst hji
        have h1 : (hs.set j (if j ≤ 1 then seqH c a 2 else seqH c a j)).getD j 0 = seqH c a j := by
          rw [List.getD_eq_getElem _ _ (by simp [hhl]; wr_omega), List.getElem_set_self, hHi_val]
        have h2 : (ns.set j (if j ≤ 1 then seqN c a 2 else seqN c a j)).getD j 0 = seqN c a j := by
          rw [List.getD_eq_getElem _ _ (by simp [hnl]; wr_omega), List.getElem_set_self, hNi_val]
        exact ⟨h1, h2⟩
      · have h1 : (hs.set i (if i ≤ 1 then seqH c a 2 else seqH c a i)).getD j 0 = hs.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [hhl]; wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
            List.getElem_set]
          simp only [show i ≠ j from Ne.symm hji, ↓reduceIte]
        have h2 : (ns.set i (if i ≤ 1 then seqN c a 2 else seqN c a i)).getD j 0 = ns.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [hnl]; wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
            List.getElem_set]
          simp only [show i ≠ j from Ne.symm hji, ↓reduceIte]
        rw [h1, h2]; exact hdone j (by wr_omega) hja
    sep_step -- if 2 < i
    · have hi1_nle : ¬ i - 1 ≤ 1 := by wr_omega
      have hN_prev : seqN c a (i - 1) = seqN c a i * seqH c a i := by
        have := seqN_step c a (i - 1) (by wr_omega)
        rwa [show i - 1 + 1 = i by wr_omega] at this
      have hH_prev : seqH c a (i - 1) = seqH c a i * c := by
        have := seqH_step c a (i - 1) (by wr_omega)
        rw [show i - 1 + 1 = i by wr_omega, Nat.mul_comm] at this; exact this
      have hN_ws : (if i ≤ 1 then seqN c a 2 else seqN c a i) *
          (if i ≤ 1 then seqH c a 2 else seqH c a i) < 2 ^ ws := by
        rw [hNi_val, hHi_val, ← hN_prev]; have := hmonoN (i - 1) (by wr_omega) (by wr_omega); wr_omega
      have hH_ws : (if i ≤ 1 then seqH c a 2 else seqH c a i) * c < 2 ^ ws := by
        rw [hHi_val, ← hH_prev]; have := hmonoH (i - 1) (by wr_omega) (by wr_omega); wr_omega
      sep_step -- seq_assoc
      sep_step -- nCur := nCur * hCur
      sep_step -- hCur := hCur * c
      sep_step -- i := i - 1
    · have hi_eq2 : i = 2 := by wr_omega
      sep_step -- skip
      sep_step -- i := i - 1
  · rw [DynImpFillInv_def] at hinv
    rcases hinv with ⟨hi1, hi_le, hhl, hnl, hdone⟩
    have hi_eq1 : i = 1 := by wr_omega
    subst hi_eq1
    sep_step -- return 0
  · simp [show ¬ a ≤ 1 by wr_omega, seqH_at_a]
  · simp [show ¬ a ≤ 1 by wr_omega, seqN_at_a]
  · rw [DynImpFillInv_def]; exact ⟨by wr_omega, le_rfl, h, h_1, fun j hj1 hja => by wr_omega⟩

end DynImproveFillSeqs

/-! ## Section 2: In-Place Array Reversal (`dynImproveReverse`) -/

section DynImproveReverse

/-- Reverses `pW[0..len)` in place in `O(len + 1)` time. -/
wram_def dynImproveReverse (pW, len) {
  lo := 0
  hi := len
  while lo + 1 < hi {
    hi := hi - 1
    va := mem[pW + lo]
    vb := mem[pW + hi]
    mem[pW + lo] := vb
    mem[pW + hi] := va
    lo := lo + 1
  }
  return 0
}

def dynImproveReverseSpec (ws : ℕ) : Spec (List ℕ) where
  pre := fun l args =>
    ⨆ (pW : ℕ),
      ⌜args = [pW, l.length] ∧ l.length + 4 < 2 ^ ws⌝ *
      Assn.list pW l
  post := fun l args r =>
    ⨆ (pW : ℕ),
      ⌜args = [pW, l.length] ∧ r = 0⌝ *
      Assn.list pW l.reverse

private irreducible_def DynImpRevInv (l0 cur : List ℕ) (lo hi : ℕ) : Prop :=
  cur.length = l0.length ∧ lo ≤ hi ∧ lo + hi = l0.length ∧
  ∀ idx (hidx : idx < l0.length),
    cur.getD idx 0 =
      if lo ≤ idx ∧ idx < hi then l0[idx]'hidx else l0[l0.length - 1 - idx]'(by wr_omega)

theorem dynImproveReverse_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dynImproveReverse) :
    Meets ws prog f ((dynImproveReverseSpec ws).withCost fun l _ => 60 * l.length + 40) := by
  sep_enter l0 with hlen_ws
  sep_words
  have hpW_end : 0 < l0.length → pW + l0.length ≤ 2 ^ ws := fun hpos =>
    hwords (List.ne_nil_of_length_pos hpos)
  sep_step -- lo := 0
  sep_step -- hi := len
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pW, l0.length, st.1, st.2.1, st.2.2.2.1, st.2.2.2.2],
      DynImpRevInv l0 st.2.2.1 st.1 st.2.1,
      60 * (st.2.1 - st.1) + 12,
      [Assn.list pW st.2.2.1]⟩ : SInv))
    (fun st => st.2.1 - st.1)
    from (0, l0.length, l0, 0, 0)
    with ⟨lo, hi, cur, va0, vb0⟩
  · rw [DynImpRevInv_def] at hinv
    rcases hinv with ⟨hcur_len, hlo_hi, hsum, hget⟩
    have hlo1_lt : lo + 1 < hi := hcond
    have hlo_lt : lo < l0.length := by wr_omega
    have hhi1_lt : hi - 1 < l0.length := by wr_omega
    have hpW_lo : pW + lo < 2 ^ ws := by have := hpW_end (by wr_omega); wr_omega
    have hpW_hi1 : pW + (hi - 1) < 2 ^ ws := by have := hpW_end (by wr_omega); wr_omega
    have hlo1_ws : lo + 1 < 2 ^ ws := by wr_omega
    sep_step -- hi := hi - 1
    sep_step -- va := mem[pW + lo]
    sep_step -- vb := mem[pW + hi]
    sep_step -- mem[pW + lo] := vb
    sep_step -- mem[pW + hi] := va
    have hinv' : DynImpRevInv l0
        ((cur.set lo (cur[hi - 1]'(by wr_omega))).set (hi - 1) (cur[lo]'(by wr_omega)))
        (lo + 1) (hi - 1) := by
      rw [DynImpRevInv_def]
      refine ⟨by simp [hcur_len], by wr_omega, by wr_omega, fun idx hidx => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hcur_len]; wr_omega)]
      by_cases h1 : idx = hi - 1
      · simp only [h1, List.getElem_set_self]
        have hcondF : ¬ (lo + 1 ≤ hi - 1 ∧ hi - 1 < hi - 1) := by wr_omega
        simp only [hcondF, ↓reduceIte]
        have hva' : cur[lo]'(by wr_omega) = cur.getD lo 0 :=
          (List.getD_eq_getElem _ _ (by wr_omega)).symm
        rw [hva', hget lo hlo_lt]
        have hcondT : lo ≤ lo ∧ lo < hi := ⟨le_rfl, by wr_omega⟩
        simp only [hcondT.1, hcondT.2, and_self, ↓reduceIte]
        congr 1; wr_omega
      · rw [List.getElem_set_ne (Ne.symm h1)]
        by_cases h2 : idx = lo
        · simp only [h2, List.getElem_set_self]
          have hcondF : ¬ (lo + 1 ≤ lo ∧ lo < hi - 1) := by wr_omega
          simp only [hcondF, ↓reduceIte]
          have hvb' : cur[hi - 1]'(by wr_omega) = cur.getD (hi - 1) 0 :=
            (List.getD_eq_getElem _ _ (by wr_omega)).symm
          rw [hvb', hget (hi - 1) (by wr_omega)]
          have hcondT : lo ≤ hi - 1 ∧ hi - 1 < hi := by wr_omega
          simp only [hcondT.1, hcondT.2, and_self, ↓reduceIte]
          congr 1; wr_omega
        · rw [List.getElem_set_ne (Ne.symm h2)]
          have hcur_get : cur[idx]'(by wr_omega) = cur.getD idx 0 :=
            (List.getD_eq_getElem _ _ (by wr_omega)).symm
          rw [hcur_get, hget idx hidx]
          have hiff : (lo ≤ idx ∧ idx < hi) ↔ (lo + 1 ≤ idx ∧ idx < hi - 1) := by wr_omega
          simp only [hiff]
    sep_step -- lo := lo + 1
  · rw [DynImpRevInv_def] at hinv
    rcases hinv with ⟨hcur_len, hlo_hi, hsum, hget⟩
    have hcur_eq : cur = l0.reverse := by
      apply List.ext_getElem (by simp [hcur_len])
      intro idx hi1 hi2
      have hcur_get : cur[idx]'hi1 = cur.getD idx 0 := (List.getD_eq_getElem _ _ hi1).symm
      rw [hcur_get, hget idx (by wr_omega), List.getElem_reverse hi2]
      by_cases hmid : lo ≤ idx ∧ idx < hi
      · simp only [hmid.1, hmid.2, and_self, ↓reduceIte]
        congr 1; wr_omega
      · simp only [hmid, ↓reduceIte]
    subst hcur_eq
    sep_step -- return 0
  · rw [DynImpRevInv_def]
    refine ⟨rfl, Nat.zero_le _, by wr_omega, fun idx hidx => ?_⟩
    rw [List.getD_eq_getElem _ _ hidx]; simp [hidx]
  · rw [DynImpRevInv_def] at hinv; wr_omega

end DynImproveReverse

/-! ## Section 3: Live-Node Specification for `hiLongestPath` -/

section LiveLongestPath

/-- Live-node specification for `hiLongestPath` (`WramHeightImprove.lean`), requiring
`DynImproveLive` instead of invariants on retired slots. -/
def dynImproveLongestPathSpec (ws : ℕ) (Live : ℕ → Prop) : Spec HiLongestPathIn where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ) (pPath : ℕ) (pSide : ℕ) (pOutSLen : ℕ) (oldSLen : ℕ),
      let H := d.heightList.getD d.r 0
      ⌜args = [pLeft, pRight, pHeight, d.cap, d.r, pPath, pSide, pOutSLen] ∧
        d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧ d.heightList.length = d.cap ∧
        Live d.r ∧
        DynImproveLive d.cap d.leftList d.rightList d.heightList Live ∧
        H ≤ d.capPath ∧ H ≤ d.capSide ∧
        d.cap + d.capPath + d.capSide + 32 < 2 ^ ws⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList * Assn.list pHeight d.heightList *
      Assn.block pPath d.capPath * Assn.block pSide d.capSide * (pOutSLen ↦ oldSLen)
  post := fun d args pLen =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ) (pPath : ℕ) (pSide : ℕ) (pOutSLen : ℕ),
      let H := d.heightList.getD d.r 0
      let res := hiLongestPathModel d.cap d.leftList d.rightList d.heightList H d.r
      ⌜args = [pLeft, pRight, pHeight, d.cap, d.r, pPath, pSide, pOutSLen] ∧ pLen = res.1.length⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList * Assn.list pHeight d.heightList *
      Assn.list pPath res.1 * Assn.block (pPath + res.1.length) (d.capPath - res.1.length) *
      Assn.list pSide res.2 * Assn.block (pSide + res.2.length) (d.capSide - res.2.length) *
      (pOutSLen ↦ res.2.length)

private lemma hiPath_live_measure_eq (d : HiLongestPathIn) {Live : ℕ → Prop}
    (hlive : DynImproveLive d.cap d.leftList d.rightList d.heightList Live) :
    ∀ {fuel1 fuel2 cur : ℕ},
      (cur < d.cap → Live cur) →
      (cur < d.cap → d.heightList.getD cur 0 ≤ fuel1) →
      (cur < d.cap → d.heightList.getD cur 0 ≤ fuel2) →
      hiLongestPathModel d.cap d.leftList d.rightList d.heightList fuel1 cur =
        hiLongestPathModel d.cap d.leftList d.rightList d.heightList fuel2 cur := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 cur hcl h1 h2
    by_cases hc : cur < d.cap
    · have := (hlive cur (hcl hc)).2.2.2.2.2; have := h1 hc; wr_omega
    · cases fuel2 <;> simp [hiLongestPathModel, hc]
  | succ f1 ih =>
    intro fuel2 cur hcl h1 h2
    by_cases hc : cur < d.cap
    · have hlive_cur := hcl hc
      obtain ⟨-, -, -, hL, hR, hHpos⟩ := hlive cur hlive_cur
      have hf2 : 1 ≤ fuel2 := le_trans hHpos (h2 hc)
      rcases fuel2 with _ | f2
      · wr_omega
      · dsimp only [hiLongestPathModel]
        simp only [hc, ↓reduceIte]
        have hstep : (hiPathStep d.cap d.leftList d.rightList d.heightList cur).1 < d.cap →
            Live (hiPathStep d.cap d.leftList d.rightList d.heightList cur).1 ∧
            d.heightList.getD (hiPathStep d.cap d.leftList d.rightList d.heightList cur).1 0 <
              d.heightList.getD cur 0 := by
          unfold hiPathStep; dsimp only; split_ifs with h1' h2' h3' h4'
          · intro _; exact hL h1'
          · intro _; exact hR h2'
          · intro _; exact hL h1'
          · intro _; exact hR h4'
          · intro h; wr_omega
        have hrec := ih (fuel2 := f2) (cur := (hiPathStep d.cap d.leftList d.rightList d.heightList cur).1)
          (fun hlt => (hstep hlt).1)
          (fun hlt => by have := (hstep hlt).2; have := h1 hc; wr_omega)
          (fun hlt => by have := (hstep hlt).2; have := h2 hc; wr_omega)
        rw [hrec]
    · cases fuel2 <;> simp [hiLongestPathModel, hc]

private irreducible_def DynImpPathInv (d : HiLongestPathIn) (Live : ℕ → Prop)
    (cur : ℕ) (pAcc sAcc : List ℕ) : Prop :=
  let H := d.heightList.getD d.r 0
  let rem := if cur < d.cap then d.heightList.getD cur 0 else 0
  cur ≤ d.cap ∧
  (cur < d.cap → Live cur) ∧
  pAcc.length + rem ≤ H ∧
  sAcc.length ≤ pAcc.length ∧
  pAcc ++ (hiLongestPathModel d.cap d.leftList d.rightList d.heightList rem cur).1 =
    (hiLongestPathModel d.cap d.leftList d.rightList d.heightList H d.r).1 ∧
  sAcc ++ (hiLongestPathModel d.cap d.leftList d.rightList d.heightList rem cur).2 =
    (hiLongestPathModel d.cap d.leftList d.rightList d.heightList H d.r).2

set_option maxHeartbeats 600000 in
theorem dynImproveLongestPath_meets {ws : ℕ} {prog : Program} {f : ℕ} {Live : ℕ → Prop}
    (hp : prog.procs[f]? = some hiLongestPath) :
    Meets ws prog f ((dynImproveLongestPathSpec ws Live).withCost fun d _ =>
      100 * d.heightList.getD d.r 0 + 50) := by
  sep_enter d with hllen hrlen hhlen hr_live hlive hcapP hcapS hws
  sep_apply (show Assn.block pPath d.capPath =
    ⨆ initP : List ℕ, ⌜initP.length = d.capPath⌝ * Assn.list pPath initP from rfl)
  sep_apply (show Assn.block pSide d.capSide =
    ⨆ initS : List ℕ, ⌜initS.length = d.capSide⌝ * Assn.list pSide initS from rfl)
  sep_words
  have hr_cap : d.r < d.cap := (hlive d.r hr_live).1
  have hpP_end : 0 < d.capPath → pPath + d.capPath ≤ 2 ^ ws := fun hpos => by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpS_end : 0 < d.capSide → pSide + d.capSide ≤ 2 ^ ws := fun hpos => by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pPath) h)
  sep_apply (Assn.list_le_block (a := pSide) h_1)
  sep_apply (show Assn.block pPath d.capPath =
    Assn.list pPath ([] : List ℕ) * Assn.block (pPath + ([] : List ℕ).length) (d.capPath - ([] : List ℕ).length) from by simp)
  sep_apply (show Assn.block pSide d.capSide =
    Assn.list pSide ([] : List ℕ) * Assn.block (pSide + ([] : List ℕ).length) (d.capSide - ([] : List ℕ).length) from by simp)
  wr_set H := d.heightList.getD d.r 0
  sep_step -- pLen := 0
  sep_step -- sLen := 0
  sep_step -- cur := r
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pLeft, pRight, pHeight, d.cap, d.r, pPath, pSide, pOutSLen,
        st.2.1.length, st.2.2.1.length, st.1,
        st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      DynImpPathInv d Live st.1 st.2.1 st.2.2.1,
      100 * (if st.1 < d.cap then d.heightList.getD st.1 0 else 0) + 16,
      [Assn.list pLeft d.leftList, Assn.list pRight d.rightList, Assn.list pHeight d.heightList,
       Assn.list pPath st.2.1, Assn.block (pPath + st.2.1.length) (d.capPath - st.2.1.length),
       Assn.list pSide st.2.2.1, Assn.block (pSide + st.2.2.1.length) (d.capSide - st.2.2.1.length),
       (pOutSLen ↦ oldSLen)]⟩ : SInv))
    (fun st => if st.1 < d.cap then d.heightList.getD st.1 0 else 0)
    from (d.r, [], [], 0, 0, 0, 0)
    with ⟨cur, pAcc, sAcc, l0, rC0, hl0, hr0⟩
  · rw [DynImpPathInv_def] at hinv
    rcases hinv with ⟨hcur_le, hcur_live_fn, hpLen_le, hsLen_le, hp_eq, hs_eq⟩
    have hcur_lt : cur < d.cap := hcond
    have hcur_live : Live cur := hcur_live_fn hcur_lt
    obtain ⟨-, hl_le, hr_le, hL_fn, hR_fn, hcur_H_pos⟩ := hlive cur hcur_live
    simp only [hcur_lt, ↓reduceIte] at hpLen_le hp_eq hs_eq
    wr_set rem := d.heightList.getD cur 0
    have hrem_pos : 1 ≤ rem := hcur_H_pos
    have hpAcc_lt : pAcc.length < d.capPath := by wr_omega
    have hsAcc_lt : sAcc.length < d.capSide := by wr_omega
    have hpP_o : pPath + pAcc.length < 2 ^ ws := by have := hpP_end (by wr_omega); wr_omega
    have hpS_o : pSide + sAcc.length < 2 ^ ws := by have := hpS_end (by wr_omega); wr_omega
    have hpL_c : pLeft + cur < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpR_c : pRight + cur < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hp1_ws : pAcc.length + 1 < 2 ^ ws := by wr_omega
    have hs1_ws : sAcc.length + 1 < 2 ^ ws := by wr_omega
    wr_set l := d.leftList.getD cur d.cap
    wr_set rC := d.rightList.getD cur d.cap
    have hl_get : d.leftList[cur]'(by wr_omega) = l := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hr_get : d.rightList[cur]'(by wr_omega) = rC := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hstep_unfold : hiLongestPathModel d.cap d.leftList d.rightList d.heightList rem cur =
        let (nxt, mbSide) := hiPathStep d.cap d.leftList d.rightList d.heightList cur
        let (pRest, sRest) := hiLongestPathModel d.cap d.leftList d.rightList d.heightList (rem - 1) nxt
        (cur :: pRest, match mbSide with | none => sRest | some s => s :: sRest) := by
      have hr1 : rem = (rem - 1) + 1 := by wr_omega
      conv_lhs => rw [hr1]
      dsimp only [hiLongestPathModel]
      simp only [hcur_lt, ↓reduceIte]; rfl
    sep_apply (block_pop_one_imp (pPath + pAcc.length) (d.capPath - pAcc.length) (by wr_omega))
    sep_step -- mem[pPath + pLen] := cur
    sep_apply (show Assn.list pPath pAcc * Assn.list (pPath + pAcc.length) [cur] =
      Assn.list pPath (pAcc ++ [cur]) from (Assn.list_append _ _ _).symm)
    sep_apply (show Assn.block (pPath + pAcc.length + 1) (d.capPath - pAcc.length - 1) =
      Assn.block (pPath + (pAcc ++ [cur]).length) (d.capPath - (pAcc ++ [cur]).length) from by
      simp [Nat.add_assoc, Nat.sub_sub])
    sep_step -- pLen := pLen + 1
    sep_step -- l := mem[pLeft + cur]
    have hl1 : l_1 = l := by rw [hl_1, hl_get]
    subst hl1
    sep_step -- rC := mem[pRight + cur]
    have hrC1 : rC_1 = rC := by rw [hrC_1, hr_get]
    subst hrC1
    sep_step -- if l < cap
    · have hl_lt : l < d.cap := hcond_1
      obtain ⟨hl_live, hhl_lt⟩ := hL_fn hl_lt
      sep_step -- if rC < cap
      · have hrC_lt : rC < d.cap := hcond_2
        obtain ⟨hrC_live, hhr_lt⟩ := hR_fn hrC_lt
        have hpH_l : pHeight + l < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
        have hpH_r : pHeight + rC < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
        have hhl_get : d.heightList[l]'(by wr_omega) = d.heightList.getD l 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
        have hhr_get : d.heightList[rC]'(by wr_omega) = d.heightList.getD rC 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
        sep_step -- hl := mem[pHeight + l]
        have hhl' : hl = d.heightList.getD l 0 := by rw [hhl, hhl_get]
        subst hhl'
        sep_step -- hr := mem[pHeight + rC]
        have hhr' : hr = d.heightList.getD rC 0 := by rw [hhr, hhr_get]
        subst hhr'
        sep_step -- if hl < hr
        · sep_apply (block_pop_one_imp (pSide + sAcc.length) (d.capSide - sAcc.length) (by wr_omega))
          sep_step -- mem[pSide + sLen] := l
          sep_apply (show Assn.list pSide sAcc * Assn.list (pSide + sAcc.length) [l] =
            Assn.list pSide (sAcc ++ [l]) from (Assn.list_append _ _ _).symm)
          sep_apply (show Assn.block (pSide + sAcc.length + 1) (d.capSide - sAcc.length - 1) =
            Assn.block (pSide + (sAcc ++ [l]).length) (d.capSide - (sAcc ++ [l]).length) from by
            simp [Nat.add_assoc, Nat.sub_sub])
          sep_step -- sLen := sLen + 1
          have hps : hiPathStep d.cap d.leftList d.rightList d.heightList cur = (rC, some l) := by
            unfold hiPathStep; simp only [l, rC, hl_lt, hrC_lt, show ¬ d.heightList.getD rC 0 ≤ d.heightList.getD l 0 by wr_omega, ↓reduceIte]
          have hmod_eq := hiPath_live_measure_eq d hlive (cur := rC)
            (fuel1 := d.heightList.getD rC 0) (fuel2 := rem - 1) (fun _ => hrC_live) (fun _ => le_rfl) (fun _ => by wr_omega)
          have hinv' : DynImpPathInv d Live rC (pAcc ++ [cur]) (sAcc ++ [l]) := by
            rw [DynImpPathInv_def]; simp only [hrC_lt, ↓reduceIte, List.length_append, List.length_singleton]
            refine ⟨hr_le, fun _ => hrC_live, by wr_omega, by wr_omega, ?_, ?_⟩
            · rw [hstep_unfold, hps] at hp_eq; dsimp only at hp_eq
              rw [hmod_eq, List.append_assoc, List.singleton_append]; exact hp_eq
            · rw [hstep_unfold, hps] at hs_eq; dsimp only at hs_eq
              rw [hmod_eq, List.append_assoc, List.singleton_append]; exact hs_eq
          sep_step -- cur := rC
          simp only [hcur_lt, hrC_lt, ↓reduceIte]; exact hhr_lt
        · sep_apply (block_pop_one_imp (pSide + sAcc.length) (d.capSide - sAcc.length) (by wr_omega))
          sep_step -- mem[pSide + sLen] := rC
          sep_apply (show Assn.list pSide sAcc * Assn.list (pSide + sAcc.length) [rC] =
            Assn.list pSide (sAcc ++ [rC]) from (Assn.list_append _ _ _).symm)
          sep_apply (show Assn.block (pSide + sAcc.length + 1) (d.capSide - sAcc.length - 1) =
            Assn.block (pSide + (sAcc ++ [rC]).length) (d.capSide - (sAcc ++ [rC]).length) from by
            simp [Nat.add_assoc, Nat.sub_sub])
          sep_step -- sLen := sLen + 1
          have hps : hiPathStep d.cap d.leftList d.rightList d.heightList cur = (l, some rC) := by
            unfold hiPathStep; simp only [l, rC, hl_lt, hrC_lt, show d.heightList.getD rC 0 ≤ d.heightList.getD l 0 by wr_omega, ↓reduceIte]
          have hmod_eq := hiPath_live_measure_eq d hlive (cur := l)
            (fuel1 := d.heightList.getD l 0) (fuel2 := rem - 1) (fun _ => hl_live) (fun _ => le_rfl) (fun _ => by wr_omega)
          have hinv' : DynImpPathInv d Live l (pAcc ++ [cur]) (sAcc ++ [rC]) := by
            rw [DynImpPathInv_def]; simp only [hl_lt, ↓reduceIte, List.length_append, List.length_singleton]
            refine ⟨hl_le, fun _ => hl_live, by wr_omega, by wr_omega, ?_, ?_⟩
            · rw [hstep_unfold, hps] at hp_eq; dsimp only at hp_eq
              rw [hmod_eq, List.append_assoc, List.singleton_append]; exact hp_eq
            · rw [hstep_unfold, hps] at hs_eq; dsimp only at hs_eq
              rw [hmod_eq, List.append_assoc, List.singleton_append]; exact hs_eq
          sep_step -- cur := l
          simp only [hcur_lt, hl_lt, ↓reduceIte]; exact hhl_lt
      · have hps : hiPathStep d.cap d.leftList d.rightList d.heightList cur = (l, none) := by
          unfold hiPathStep; simp only [l, rC, hl_lt, show ¬ rC < d.cap by wr_omega, ↓reduceIte]
        have hmod_eq := hiPath_live_measure_eq d hlive (cur := l)
          (fuel1 := d.heightList.getD l 0) (fuel2 := rem - 1) (fun _ => hl_live) (fun _ => le_rfl) (fun _ => by wr_omega)
        have hinv' : DynImpPathInv d Live l (pAcc ++ [cur]) sAcc := by
          rw [DynImpPathInv_def]; simp only [hl_lt, ↓reduceIte, List.length_append, List.length_singleton]
          refine ⟨hl_le, fun _ => hl_live, by wr_omega, by wr_omega, ?_, ?_⟩
          · rw [hstep_unfold, hps] at hp_eq; dsimp only at hp_eq
            rw [hmod_eq, List.append_assoc, List.singleton_append]; exact hp_eq
          · rw [hstep_unfold, hps] at hs_eq; dsimp only at hs_eq
            rw [hmod_eq]; exact hs_eq
        sep_step -- cur := l
        simp only [hcur_lt, hl_lt, ↓reduceIte]; wr_omega
    · by_cases hrC_lt : rC < d.cap
      · obtain ⟨hrC_live, hhr_lt⟩ := hR_fn hrC_lt
        have hps : hiPathStep d.cap d.leftList d.rightList d.heightList cur = (rC, none) := by
          unfold hiPathStep; simp only [l, rC, show ¬ l < d.cap by wr_omega, hrC_lt, ↓reduceIte]
        have hmod_eq := hiPath_live_measure_eq d hlive (cur := rC)
          (fuel1 := d.heightList.getD rC 0) (fuel2 := rem - 1) (fun _ => hrC_live) (fun _ => le_rfl) (fun _ => by wr_omega)
        have hinv' : DynImpPathInv d Live rC (pAcc ++ [cur]) sAcc := by
          rw [DynImpPathInv_def]; simp only [hrC_lt, ↓reduceIte, List.length_append, List.length_singleton]
          refine ⟨hr_le, fun _ => hrC_live, by wr_omega, by wr_omega, ?_, ?_⟩
          · rw [hstep_unfold, hps] at hp_eq; dsimp only at hp_eq
            rw [hmod_eq, List.append_assoc, List.singleton_append]; exact hp_eq
          · rw [hstep_unfold, hps] at hs_eq; dsimp only at hs_eq
            rw [hmod_eq]; exact hs_eq
        sep_step -- cur := rC
        simp only [hcur_lt, hrC_lt, ↓reduceIte]; wr_omega
      · have hrC_eq : rC = d.cap := by wr_omega
        have hps : hiPathStep d.cap d.leftList d.rightList d.heightList cur = (d.cap, none) := by
          unfold hiPathStep; simp only [l, rC, show ¬ l < d.cap by wr_omega, hrC_lt, ↓reduceIte]
        have hmod_eq : hiLongestPathModel d.cap d.leftList d.rightList d.heightList (rem - 1) d.cap = ([], []) := by
          cases rem - 1 <;> simp [hiLongestPathModel]
        have hinv' : DynImpPathInv d Live rC (pAcc ++ [cur]) sAcc := by
          rw [DynImpPathInv_def]; simp only [hrC_lt, ↓reduceIte, List.length_append, List.length_singleton,
            hiLongestPathModel]
          refine ⟨hr_le, False.elim, by wr_omega, by wr_omega, ?_, ?_⟩
          · rw [hstep_unfold, hps] at hp_eq; dsimp only at hp_eq; rw [hmod_eq] at hp_eq; simpa using hp_eq
          · rw [hstep_unfold, hps] at hs_eq; dsimp only at hs_eq; rw [hmod_eq] at hs_eq; simpa using hs_eq
        sep_step -- cur := rC
        simp only [hcur_lt, hrC_lt, ↓reduceIte]; wr_omega
  · rw [DynImpPathInv_def] at hinv
    rcases hinv with ⟨hcur_le, -, hpLen_le, hsLen_le, hp_eq, hs_eq⟩
    have hcur_nlt : ¬ cur < d.cap := by wr_omega
    simp only [hcur_nlt, ↓reduceIte, hiLongestPathModel, List.append_nil] at hp_eq hs_eq
    subst hp_eq; subst hs_eq
    sep_step -- mem[pOutSLen] := sLen
    sep_step -- return pLen
  · rw [DynImpPathInv_def]; simp only [hr_cap, ↓reduceIte, List.length_nil, List.nil_append, zero_add,
      le_rfl, and_true]; exact ⟨by wr_omega, fun _ => hr_live⟩

end LiveLongestPath

end MinorDecomp.Dyn
