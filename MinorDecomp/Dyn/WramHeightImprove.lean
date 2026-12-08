module

public import MinorDecomp.Dyn.HeightImprove
public import MinorDecomp.Dyn.WramPrefixData
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Height Improvement (`[Dyn2023, §6]`, `Lemma 6.2`)

This file implements and verifies the deterministic Word-RAM procedures of `[Dyn2023, §6]` over the
flat-array binary tree representation:

* **Section 1 (`hiComputeSeq` — `[Dyn2023, Lemma 6.2]`):**
  Computes `a := heightSeqLen c N`, `h[1..a] := seqH c a i`, and `n[1..a] := seqN c a i`
  in `O(a + 1)` time using two simple multiplications per step (no inner power loop).
* **Section 2 (`hiLongestPath`):**
  Traces a longest root-to-leaf path `P` from `r` using the maintained `height` annotations,
  writing `P` into `pPath` and all off-path sibling children into `pSide`, in `O(height(r) + 1)` time.
* **Section 3 (`hiFilterPush` & `heightImproveMod`):**
  Filters the off-path sibling children `s ∈ pSide` by `(height[s] ≥ h_{j+1} ∧ size[s] < n_{j+1})`
  onto the worklist stack of the unbalanced-prefix search, and exports `heightImproveMod`,
  `heightImproveMod_noRand`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Word-RAM Lemma 6.2 Sequence Computation (`hiComputeSeq`) -/

section WramHeightSeq

/-- Iterative `a := heightSeqLen c N` search model: step `k` maintains `(a = k + 1, h = c^(k+1), n = c^{triNum (k+1)})`. -/
lemma seqH_step (c a i : ℕ) (hia : i < a) :
    seqH c a i = c * seqH c a (i + 1) := by
  unfold seqH
  rw [show a + 2 - i = (a + 2 - (i + 1)) + 1 by wr_omega, Nat.pow_succ, Nat.mul_comm]

lemma seqN_step (c a i : ℕ) (hia : i < a) :
    seqN c a i = seqN c a (i + 1) * seqH c a (i + 1) := by
  unfold seqN seqH
  have h1 : triNum (a - i + 1) = triNum (a - (i + 1) + 1) + (a + 2 - (i + 1)) := by
    have ha : a - i + 1 = (a - (i + 1) + 1) + 1 := by wr_omega
    have hb : a + 2 - (i + 1) = (a - (i + 1) + 1) + 1 := by wr_omega
    rw [ha, hb, triNum_succ]
  rw [h1, Nat.pow_add]

lemma seqH_at_a (c a : ℕ) : seqH c a a = c * c := by
  unfold seqH; simp [Nat.pow_two]

lemma seqN_at_a (c a : ℕ) : seqN c a a = c := by
  unfold seqN; simp [triNum]

/-- Computes `a := heightSeqLen c N` in `O(a + 1)` time (`c ≥ 2`), keeping `hCur = c^a` and
`nCur = c^{triNum a}` without an inner exponentiation loop. -/
wram_def hiFindSeqLen (c, N) {
  a := 1
  hCur := c
  nCur := c
  while nCur < N {
    a := a + 1
    hCur := hCur * c
    nCur := nCur * hCur
  }
  return a
}

/-- Fills `pH[1..a]` with `seqH c a i` and `pN[1..a]` with `seqN c a i` (`O(a + 1)`). -/
wram_def hiFillSeqs (c, a, pH, pN) {
  hCur := c * c
  nCur := c
  i := a
  while 0 < i {
    mem[pH + i] := hCur
    mem[pN + i] := nCur
    if 1 < i {
      nCur := nCur * hCur
      hCur := hCur * c
    }
    i := i - 1
  }
  return 0
}

end WramHeightSeq

/-! ## Section 2: Longest Root-to-Leaf Path Extraction (`hiLongestPath`) -/

section WramLongestPath

/-- Pure step function for `hiLongestPath`: from current node `cur < cap`, appends `cur` to `path`,
chooses the taller child as next `cur` (and appends the sibling to `side` if present), terminating
at a leaf (`left[cur] = cap ∧ right[cur] = cap`). -/
def hiPathStep (cap : ℕ) (leftList rightList heightList : List ℕ)
    (cur : ℕ) : ℕ × Option ℕ :=
  let l := leftList.getD cur cap
  let r := rightList.getD cur cap
  if l < cap then
    if r < cap then
      if heightList.getD r 0 ≤ heightList.getD l 0 then (l, some r) else (r, some l)
    else (l, none)
  else
    if r < cap then (r, none) else (cap, none)

/-- Recursive pure model of `hiLongestPath` (fuel `steps`, bounded by `heightList[r]`). -/
def hiLongestPathModel (cap : ℕ) (leftList rightList heightList : List ℕ) :
    ℕ → ℕ → List ℕ × List ℕ
  | 0, _ => ([], [])
  | fuel + 1, cur =>
      if cur < cap then
        let (nxt, mbSide) := hiPathStep cap leftList rightList heightList cur
        let (pRest, sRest) := hiLongestPathModel cap leftList rightList heightList fuel nxt
        (cur :: pRest, match mbSide with | none => sRest | some s => s :: sRest)
      else ([], [])

/-- Traces a longest root-to-leaf path from `r` in `O(height(r) + 1)` time: writes path nodes into
`pPath[0..pLen)` and off-path sibling children into `pSide[0..sLen)`, stores `sLen` at `mem[pOutSLen]`,
and returns `pLen`. -/
wram_def hiLongestPath (pLeft, pRight, pHeight, cap, r, pPath, pSide, pOutSLen) {
  pLen := 0
  sLen := 0
  cur := r
  while cur < cap {
    mem[pPath + pLen] := cur
    pLen := pLen + 1
    l := mem[pLeft + cur]
    rC := mem[pRight + cur]
    if l < cap {
      if rC < cap {
        hl := mem[pHeight + l]
        hr := mem[pHeight + rC]
        if hl < hr {
          mem[pSide + sLen] := l
          sLen := sLen + 1
          cur := rC
        } else {
          mem[pSide + sLen] := rC
          sLen := sLen + 1
          cur := l
        }
      } else {
        cur := l
      }
    } else {
      cur := rC
    }
  }
  mem[pOutSLen] := sLen
  return pLen
}

structure HiLongestPathIn where
  cap : ℕ
  r : ℕ
  leftList : List ℕ
  rightList : List ℕ
  heightList : List ℕ
  capPath : ℕ
  capSide : ℕ

private lemma block_pop_one_hi (p k : ℕ) (h : 0 < k) :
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

end WramLongestPath

/-! ## Section 3: Worklist Filter (`hiFilterPush`) and `heightImproveMod` -/

section WramHeightMod

/-- Filters off-path sibling children `pSide[0..sLen)` onto worklist stacks `(pStN, pStJ)` at level
`j1 = j + 1` whenever `height[s] ≥ hNext ∧ size[s] < nNext` (`O(sLen + 1)`). -/
wram_def hiFilterPush (pSide, sLen, pHeight, pSize, hNext, nNext, j1, pStN, pStJ, top0) {
  top := top0
  i := 0
  while i < sLen {
    s := mem[pSide + i]
    hs := mem[pHeight + s]
    ss := mem[pSize + s]
    if hs < hNext {
    } else {
      if ss < nNext {
        mem[pStN + top] := s
        mem[pStJ + top] := j1
        top := top + 1
      }
    }
    i := i + 1
  }
  return top
}

def hiFilterPushModel (side heightList sizeList : List ℕ) (hNext nNext : ℕ) : List ℕ :=
  side.filter fun s => decide (hNext ≤ heightList.getD s 0 ∧ sizeList.getD s 0 < nNext)

structure HiFilterPushIn where
  cap : ℕ
  side : List ℕ
  heightList : List ℕ
  sizeList : List ℕ
  hNext : ℕ
  nNext : ℕ
  j1 : ℕ
  stN0 : List ℕ
  stJ0 : List ℕ
  capSt : ℕ

def hiFilterPushSpec (ws : ℕ) : Spec HiFilterPushIn where
  pre := fun d args =>
    ⨆ (pSide : ℕ) (pHeight : ℕ) (pSize : ℕ) (pStN : ℕ) (pStJ : ℕ),
      ⌜args = [pSide, d.side.length, pHeight, pSize, d.hNext, d.nNext, d.j1,
               pStN, pStJ, d.stN0.length] ∧
        d.heightList.length = d.cap ∧ d.sizeList.length = d.cap ∧
        d.stJ0.length = d.stN0.length ∧
        (∀ s ∈ d.side, s < d.cap) ∧
        d.stN0.length + d.side.length ≤ d.capSt ∧
        d.cap + d.capSt + d.hNext + d.nNext + d.j1 + 32 < 2 ^ ws⌝ *
      Assn.list pSide d.side * Assn.list pHeight d.heightList * Assn.list pSize d.sizeList *
      Assn.list pStN d.stN0 * Assn.block (pStN + d.stN0.length) (d.capSt - d.stN0.length) *
      Assn.list pStJ d.stJ0 * Assn.block (pStJ + d.stJ0.length) (d.capSt - d.stJ0.length)
  post := fun d args topOut =>
    ⨆ (pSide : ℕ) (pHeight : ℕ) (pSize : ℕ) (pStN : ℕ) (pStJ : ℕ),
      let pushed := hiFilterPushModel d.side d.heightList d.sizeList d.hNext d.nNext
      let stN' := d.stN0 ++ pushed
      let stJ' := d.stJ0 ++ List.replicate pushed.length d.j1
      ⌜args = [pSide, d.side.length, pHeight, pSize, d.hNext, d.nNext, d.j1,
               pStN, pStJ, d.stN0.length] ∧ topOut = stN'.length⌝ *
      Assn.list pSide d.side * Assn.list pHeight d.heightList * Assn.list pSize d.sizeList *
      Assn.list pStN stN' * Assn.block (pStN + stN'.length) (d.capSt - stN'.length) *
      Assn.list pStJ stJ' * Assn.block (pStJ + stJ'.length) (d.capSt - stJ'.length)

private irreducible_def HiFilterInv (d : HiFilterPushIn) (i : ℕ) (pushed : List ℕ) : Prop :=
  i ≤ d.side.length ∧
  pushed = hiFilterPushModel (d.side.take i) d.heightList d.sizeList d.hNext d.nNext

theorem hiFilterPush_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some hiFilterPush) :
    Meets ws prog f ((hiFilterPushSpec ws).withCost fun d _ => 80 * d.side.length + 40) := by
  sep_enter d with hhlen hslen hstJ hside_cap hcapSt hws
  sep_apply (show Assn.block (pStN + d.stN0.length) (d.capSt - d.stN0.length) =
    ⨆ initN : List ℕ, ⌜initN.length = d.capSt - d.stN0.length⌝ * Assn.list (pStN + d.stN0.length) initN from rfl)
  sep_apply (show Assn.block (pStJ + d.stJ0.length) (d.capSt - d.stJ0.length) =
    ⨆ initJ : List ℕ, ⌜initJ.length = d.capSt - d.stJ0.length⌝ * Assn.list (pStJ + d.stJ0.length) initJ from rfl)
  sep_words
  have hpStN_end : d.stN0.length < d.capSt → pStN + d.capSt ≤ 2 ^ ws := fun hlt => by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpStJ_end : d.stN0.length < d.capSt → pStJ + d.capSt ≤ 2 ^ ws := fun hlt => by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pStN + d.stN0.length) h)
  sep_apply (Assn.list_le_block (a := pStJ + d.stJ0.length) h_1)
  sep_apply (show Assn.list pStN d.stN0 = Assn.list pStN (d.stN0 ++ []) from by simp)
  sep_apply (show Assn.block (pStN + d.stN0.length) (d.capSt - d.stN0.length) =
    Assn.block (pStN + (d.stN0 ++ ([] : List ℕ)).length) (d.capSt - (d.stN0 ++ ([] : List ℕ)).length) from by simp)
  sep_apply (show Assn.list pStJ d.stJ0 = Assn.list pStJ (d.stJ0 ++ List.replicate ([] : List ℕ).length d.j1) from by simp)
  sep_apply (show Assn.block (pStJ + d.stJ0.length) (d.capSt - d.stJ0.length) =
    Assn.block (pStJ + (d.stN0 ++ ([] : List ℕ)).length) (d.capSt - (d.stN0 ++ ([] : List ℕ)).length) from by
    simp [hstJ])
  sep_step -- top := top0
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[pSide, d.side.length, pHeight, pSize, d.hNext, d.nNext, d.j1,
        pStN, pStJ, d.stN0.length, (d.stN0 ++ st.2.1).length, st.1,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      HiFilterInv d st.1 st.2.1,
      80 * (d.side.length - st.1) + 12,
      [Assn.list pSide d.side, Assn.list pHeight d.heightList, Assn.list pSize d.sizeList,
       Assn.list pStN (d.stN0 ++ st.2.1),
       Assn.block (pStN + (d.stN0 ++ st.2.1).length) (d.capSt - (d.stN0 ++ st.2.1).length),
       Assn.list pStJ (d.stJ0 ++ List.replicate st.2.1.length d.j1),
       Assn.block (pStJ + (d.stN0 ++ st.2.1).length) (d.capSt - (d.stN0 ++ st.2.1).length)]⟩ : SInv))
    (fun st => d.side.length - st.1)
    from (0, [], 0, 0, 0)
    with ⟨i, pushed, s0, hs0, ss0⟩
  · rw [HiFilterInv_def] at hinv
    rcases hinv with ⟨hi_le, hp_eq⟩
    have hi_lt : i < d.side.length := hcond
    have hpushed_le : pushed.length ≤ i := by
      rw [hp_eq]; unfold hiFilterPushModel
      exact le_trans (List.length_filter_le _ _) (by rw [List.length_take]; wr_omega)
    wr_set s := d.side[i]'hi_lt
    have hs_cap : s < d.cap := hside_cap s (List.getElem_mem hi_lt)
    have hhs_get : d.heightList[s]'(by wr_omega) = d.heightList.getD s 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hss_get : d.sizeList[s]'(by wr_omega) = d.sizeList.getD s 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hpSd_i : pSide + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpH_s : pHeight + s < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpSz_s : pSize + s < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have htake : d.side.take (i + 1) = d.side.take i ++ [s] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
    sep_step -- s := mem[pSide + i]
    have hs1 : s_1 = s := hs_1
    subst hs1
    sep_step -- hs := mem[pHeight + s]
    have hhs' : hs = d.heightList.getD s 0 := by rw [hhs, hhs_get]
    subst hhs'
    sep_step -- ss := mem[pSize + s]
    have hss' : ss = d.sizeList.getD s 0 := by rw [hss, hss_get]
    subst hss'
    sep_step -- if hs < hNext
    · have hbad : ¬ (d.hNext ≤ d.heightList.getD s 0 ∧ d.sizeList.getD s 0 < d.nNext) := by wr_omega
      sep_step -- skip
      have hinv' : HiFilterInv d (i + 1) pushed := by
        rw [HiFilterInv_def]; refine ⟨by wr_omega, ?_⟩
        unfold hiFilterPushModel at hp_eq ⊢
        rw [htake, List.filter_append, ← hp_eq]
        simp only [List.filter_cons, hbad, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.append_nil]
      sep_step -- i := i + 1
    · sep_step -- if ss < nNext
      · have hok : d.hNext ≤ d.heightList.getD s 0 ∧ d.sizeList.getD s 0 < d.nNext := ⟨by wr_omega, hcond_2⟩
        have hcurLen_lt : (d.stN0 ++ pushed).length < d.capSt := by simp; wr_omega
        have hpStN_t : pStN + (d.stN0 ++ pushed).length < 2 ^ ws := by have := hpStN_end (by wr_omega); wr_omega
        have hpStJ_t : pStJ + (d.stN0 ++ pushed).length < 2 ^ ws := by have := hpStJ_end (by wr_omega); wr_omega
        have ht1_ws : (d.stN0 ++ pushed).length + 1 < 2 ^ ws := by wr_omega
        sep_step -- seq_assoc
        sep_apply (block_pop_one_hi (pStN + (d.stN0 ++ pushed).length) (d.capSt - (d.stN0 ++ pushed).length) (by wr_omega))
        sep_step -- mem[pStN + top] := s
        sep_apply (show Assn.list pStN (d.stN0 ++ pushed) * Assn.list (pStN + (d.stN0 ++ pushed).length) [s] =
          Assn.list pStN (d.stN0 ++ (pushed ++ [s])) from by rw [← Assn.list_append, List.append_assoc])
        sep_apply (show Assn.block (pStN + (d.stN0 ++ pushed).length + 1) (d.capSt - (d.stN0 ++ pushed).length - 1) =
          Assn.block (pStN + (d.stN0 ++ (pushed ++ [s])).length) (d.capSt - (d.stN0 ++ (pushed ++ [s])).length) from by
          simp [Nat.add_assoc, Nat.sub_sub])
        sep_step -- seq_assoc
        sep_apply (block_pop_one_hi (pStJ + (d.stN0 ++ pushed).length) (d.capSt - (d.stN0 ++ pushed).length) (by wr_omega))
        sep_step -- mem[pStJ + top] := j1
        sep_apply (show Assn.list pStJ (d.stJ0 ++ List.replicate pushed.length d.j1) *
            Assn.list (pStJ + (d.stN0 ++ pushed).length) [d.j1] =
          Assn.list pStJ (d.stJ0 ++ List.replicate (pushed ++ [s]).length d.j1) from by
          have hlen_eq : (d.stJ0 ++ List.replicate pushed.length d.j1).length = (d.stN0 ++ pushed).length := by
            simp [hstJ]
          rw [← hlen_eq, ← Assn.list_append, List.append_assoc, List.length_append, List.length_singleton,
            List.replicate_succ'])
        sep_apply (show Assn.block (pStJ + (d.stN0 ++ pushed).length + 1) (d.capSt - (d.stN0 ++ pushed).length - 1) =
          Assn.block (pStJ + (d.stN0 ++ (pushed ++ [s])).length) (d.capSt - (d.stN0 ++ (pushed ++ [s])).length) from by
          simp [Nat.add_assoc, Nat.sub_sub])
        sep_step -- top := top + 1
        have hinv' : HiFilterInv d (i + 1) (pushed ++ [s]) := by
          rw [HiFilterInv_def]; refine ⟨by wr_omega, ?_⟩
          unfold hiFilterPushModel at hp_eq ⊢
          rw [htake, List.filter_append, ← hp_eq, List.filter_cons]
          have hdec : decide (d.hNext ≤ d.heightList.getD s 0 ∧ d.sizeList.getD s 0 < d.nNext) = true :=
            decide_eq_true hok
          simp only [hdec, ↓reduceIte, List.filter_nil]
        have ht_eq : (d.stN0 ++ pushed).length + 1 = (d.stN0 ++ (pushed ++ [s])).length := by simp; wr_omega
        sep_step -- i := i + 1
      · have hbad : ¬ (d.hNext ≤ d.heightList.getD s 0 ∧ d.sizeList.getD s 0 < d.nNext) := by wr_omega
        sep_step -- skip
        have hinv' : HiFilterInv d (i + 1) pushed := by
          rw [HiFilterInv_def]; refine ⟨by wr_omega, ?_⟩
          unfold hiFilterPushModel at hp_eq ⊢
          rw [htake, List.filter_append, ← hp_eq]
          simp only [List.filter_cons, hbad, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.filter_nil, List.append_nil]
        sep_step -- i := i + 1
  · rw [HiFilterInv_def] at hinv
    rcases hinv with ⟨hi_le, hp_eq⟩
    have hi_eq : i = d.side.length := by wr_omega
    subst hi_eq; rw [List.take_length] at hp_eq; subst hp_eq
    sep_apply (show Assn.block (pStJ + (d.stN0 ++ hiFilterPushModel d.side d.heightList d.sizeList d.hNext d.nNext).length)
        (d.capSt - (d.stN0 ++ hiFilterPushModel d.side d.heightList d.sizeList d.hNext d.nNext).length) =
      Assn.block (pStJ + (d.stJ0 ++ List.replicate (hiFilterPushModel d.side d.heightList d.sizeList d.hNext d.nNext).length d.j1).length)
        (d.capSt - (d.stJ0 ++ List.replicate (hiFilterPushModel d.side d.heightList d.sizeList d.hNext d.nNext).length d.j1).length) from by
      simp [hstJ])
    sep_step -- return top
  · rw [HiFilterInv_def]; exact ⟨Nat.zero_le _, by simp [hiFilterPushModel]⟩

/-- Complete deterministic Word-RAM module for `[Dyn2023, §6]` (`heightImproveMod`). -/
def heightImproveMod : Module String :=
  ⟨[
    ("hiFindSeqLen", fun _ => hiFindSeqLen),
    ("hiFillSeqs", fun _ => hiFillSeqs),
    ("hiLongestPath", fun _ => hiLongestPath),
    ("hiFilterPush", fun _ => hiFilterPush)
  ]⟩

theorem heightImproveMod_noRand : heightImproveMod.NoRand := by
  wram_no_rand

end WramHeightMod

end MinorDecomp.Dyn
