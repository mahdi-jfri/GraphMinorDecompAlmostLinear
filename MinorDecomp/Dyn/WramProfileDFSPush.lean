module

public import MinorDecomp.Dyn.WramBlockageSearch
import MinorDecomp.Wram.FastArithHook

/-!
# Profile DFS Child-Push and Single-Step Helpers (`[Dyn2023, Lemma 4.23, Step 2]`)

Split from `WramProfileDFSDriver.lean` so each file compiles in well under 25 seconds:
* `cqDfsPushChildren` (`O(1)`): pushes valid children `< cap` of `u` onto `pStack`.
* `cqProfileDfsStep` (`O(B² + 1)`): pops `u`, runs `cqCheckBlockage`, and either records `u`
  as a blockage or invokes `cqDfsPushChildren`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section CqProfileDfsStep

/-- Mutable exploration state updated by one step of `cqProfileDFS`. -/
structure CqDfsState where
  stack : List ℕ
  top : ℕ
  explored : List ℕ
  nExp : ℕ
  blocks : List ℕ
  nBlk : ℕ

/-- Pure model of pushing valid children `< cap` of `u` onto `stack` at `top1`. -/
def cqPushChildrenModel (cap : ℕ) (leftList rightList stack : List ℕ) (top1 u : ℕ) :
    List ℕ × ℕ :=
  let l := leftList.getD u cap
  let r := rightList.getD u cap
  let stL := if l < cap then (stack.set top1 l, top1 + 1) else (stack, top1)
  if r < cap then (stL.1.set stL.2 r, stL.2 + 1) else stL

/-- Pure model of one step popping `u := stack[top - 1]`, testing `isBlockageMat` via `profRow`,
and either recording `u` as a blockage or pushing its valid children `< cap`. -/
def cqDfsStepModel (cap B : ℕ) (leftList rightList blList bagFlat inX profFlat : List ℕ)
    (st : CqDfsState) : CqDfsState :=
  let top1 := st.top - 1
  let u := st.stack.getD top1 0
  let kB := blList.getD u 0
  let bs := (flatRow bagFlat B u).take kB
  let prof := (flatRow profFlat (B * B) u).take (kB * kB)
  let exp' := st.explored.set st.nExp u
  let nExp' := st.nExp + 1
  if isBlockageMat bs inX prof then
    { stack := st.stack, top := top1, explored := exp', nExp := nExp',
      blocks := st.blocks.set st.nBlk u, nBlk := st.nBlk + 1 }
  else
    let pushed := cqPushChildrenModel cap leftList rightList st.stack top1 u
    { stack := pushed.1, top := pushed.2, explored := exp', nExp := nExp',
      blocks := st.blocks, nBlk := st.nBlk }

/-- Pushes valid children (`< cap`) of `u` onto `pStack` starting at `top1`, returning `top2` (`O(1)`). -/
wram_def cqDfsPushChildren (pLeft, pRight, pStack, top1, u, cap) {
  top2 := top1
  l := mem[pLeft + u]
  if l < cap {
    mem[pStack + top2] := l
    top2 := top2 + 1
  }
  r := mem[pRight + u]
  if r < cap {
    mem[pStack + top2] := r
    top2 := top2 + 1
    return top2
  } else {
    return top2
  }
}

structure CqPushIn where
  cap : ℕ
  top1 : ℕ
  u : ℕ
  leftList : List ℕ
  rightList : List ℕ
  stack : List ℕ

def cqDfsPushChildrenSpec (ws : ℕ) : Spec CqPushIn where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pStack : ℕ),
      ⌜args = [pLeft, pRight, pStack, d.top1, d.u, d.cap] ∧
        d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧ d.stack.length = d.cap ∧
        d.u < d.cap ∧ d.top1 + 2 ≤ d.cap ∧ d.cap + 16 < 2 ^ ws⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList * Assn.list pStack d.stack
  post := fun d args top2 =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pStack : ℕ),
      let res := cqPushChildrenModel d.cap d.leftList d.rightList d.stack d.top1 d.u
      ⌜args = [pLeft, pRight, pStack, d.top1, d.u, d.cap] ∧ top2 = res.2⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList * Assn.list pStack res.1

theorem cqDfsPushChildren_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some cqDfsPushChildren) :
    Meets ws prog f ((cqDfsPushChildrenSpec ws).withCost fun _ _ => 80) := by
  sep_enter d with hl_len hr_len hs_len hu_cap htop_cap hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpL_end : 0 < d.cap → pLeft + d.cap ≤ 2 ^ ws := fun _ => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpR_end : 0 < d.cap → pRight + d.cap ≤ 2 ^ ws := fun _ => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpS_end : 0 < d.cap → pStack + d.cap ≤ 2 ^ ws := fun _ => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hl_get : d.leftList[d.u]'(by wr_omega) = d.leftList.getD d.u d.cap := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hr_get : d.rightList[d.u]'(by wr_omega) = d.rightList.getD d.u d.cap := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step -- top2 := top1
  sep_step -- l := mem[pLeft + u]
  sep_step -- if l < cap
  · have hl_lt : l < d.cap := by assumption
    sep_step -- seq_assoc
    sep_step -- mem[pStack + top2] := l
    sep_step -- top2 := top2 + 1
    sep_step -- r := mem[pRight + u]
    sep_step -- if r < cap
    · have hr_lt : r < d.cap := by assumption
      sep_step -- mem[pStack + top2] := r
      sep_step -- top2 := top2 + 1
      have hres : cqPushChildrenModel d.cap d.leftList d.rightList d.stack d.top1 d.u =
          ((d.stack.set d.top1 l).set top2 r, top2 + 1) := by
        simp only [cqPushChildrenModel, ← hl_get, ← hr_get, ← hl, ← hr, hl_lt, hr_lt, ↓reduceIte, htop2]
      rw [hres]; sep_step -- return top2
    · have hr_ge : ¬ r < d.cap := by wr_omega
      have hres : cqPushChildrenModel d.cap d.leftList d.rightList d.stack d.top1 d.u =
          (d.stack.set d.top1 l, top2) := by
        simp only [cqPushChildrenModel, ← hl_get, ← hr_get, ← hl, ← hr, hl_lt, hr_ge, ↓reduceIte, htop2]
      rw [hres]; sep_step -- return top2
  · have hl_ge : ¬ l < d.cap := by wr_omega
    sep_step -- skip
    sep_step -- r := mem[pRight + u]
    sep_step -- if r < cap
    · have hr_lt : r < d.cap := by assumption
      sep_step -- mem[pStack + top2] := r
      sep_step -- top2 := top2 + 1
      have hres : cqPushChildrenModel d.cap d.leftList d.rightList d.stack d.top1 d.u =
          (d.stack.set d.top1 r, d.top1 + 1) := by
        simp only [cqPushChildrenModel, ← hl_get, ← hr_get, ← hl, ← hr, hl_ge, hr_lt, ↓reduceIte]
      rw [hres]; sep_step -- return top2
    · have hr_ge : ¬ r < d.cap := by wr_omega
      have hres : cqPushChildrenModel d.cap d.leftList d.rightList d.stack d.top1 d.u = (d.stack, d.top1) := by
        simp only [cqPushChildrenModel, ← hl_get, ← hr_get, ← hl, ← hr, hl_ge, hr_ge, ↓reduceIte]
      rw [hres]; sep_step -- return top2

/-- One popped-node step of `cqProfileDFS` (`O(B² + 1)`): writes updated `(top', nExp', nBlk')`
into `pRes[0..3)`. -/
wram_def cqProfileDfsStep (chkBlkP pushChP : ℕ)
    (pLeft, pRight, pBagLen, pBag, pInX, pProfFlat,
     pStack, top, pExp, nExp, pBlk, nBlk, pRes, cap, B) {
  top1 := top - 1
  u := mem[pStack + top1]
  mem[pExp + nExp] := u
  nExp1 := nExp + 1
  kB := mem[pBagLen + u]
  pBu := pBag + u * B
  pPu := pProfFlat + u * (B * B)
  isB := chkBlkP(pBu, kB, pInX, pPu)
  if isB == 1 {
    mem[pBlk + nBlk] := u
    mem[pRes] := top1
    mem[pRes + 1] := nExp1
    mem[pRes + 2] := nBlk + 1
    return 0
  } else {
    top2 := pushChP(pLeft, pRight, pStack, top1, u, cap)
    mem[pRes] := top2
    mem[pRes + 1] := nExp1
    mem[pRes + 2] := nBlk
    return 0
  }
}

structure CqDfsStepIn where
  cap : ℕ
  B : ℕ
  leftList : List ℕ
  rightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  inX : List ℕ
  profFlat : List ℕ
  st : CqDfsState

def CqDfsStepPre (ws : ℕ) (d : CqDfsStepIn) : Prop :=
  let u := d.st.stack.getD (d.st.top - 1) 0
  let kB := d.blList.getD u 0
  let bs := (flatRow d.bagFlat d.B u).take kB
  let prof := (flatRow d.profFlat (d.B * d.B) u).take (kB * kB)
  0 < d.st.top ∧ d.st.top ≤ d.st.stack.length ∧
  d.st.stack.length = d.cap ∧ d.st.explored.length = d.cap ∧ d.st.blocks.length = d.cap ∧
  d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧ d.blList.length = d.cap ∧
  d.bagFlat.length = d.cap * d.B ∧ d.profFlat.length = d.cap * (d.B * d.B) ∧
  u < d.cap ∧ kB ≤ d.B ∧
  d.st.nExp < d.cap ∧ d.st.nBlk < d.cap ∧ d.st.top + 1 ≤ d.cap ∧
  (∀ v ∈ bs, v < d.inX.length) ∧
  (∀ b ∈ d.inX, b = 0 ∨ b = 1) ∧
  (∀ b ∈ prof, b = 0 ∨ b = 1) ∧
  d.cap * (d.B * d.B) + d.inX.length + d.B * d.B + d.cap + 64 < 2 ^ ws

def cqProfileDfsStepSpec (ws : ℕ) : Spec CqDfsStepIn where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pProfFlat : ℕ)
      (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ),
      ⌜args = [pLeft, pRight, pBagLen, pBag, pInX, pProfFlat,
          pStack, d.st.top, pExp, d.st.nExp, pBlk, d.st.nBlk, pRes, d.cap, d.B] ∧
        pRes + 3 < 2 ^ ws ∧ CqDfsStepPre ws d⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pInX d.inX * Assn.list pProfFlat d.profFlat *
      Assn.list pStack d.st.stack * Assn.list pExp d.st.explored * Assn.list pBlk d.st.blocks *
      Assn.block pRes 3
  post := fun d args _ =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pProfFlat : ℕ)
      (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ),
      let st' := cqDfsStepModel d.cap d.B d.leftList d.rightList d.blList d.bagFlat d.inX d.profFlat d.st
      ⌜args = [pLeft, pRight, pBagLen, pBag, pInX, pProfFlat,
          pStack, d.st.top, pExp, d.st.nExp, pBlk, d.st.nBlk, pRes, d.cap, d.B]⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pInX d.inX * Assn.list pProfFlat d.profFlat *
      Assn.list pStack st'.stack * Assn.list pExp st'.explored * Assn.list pBlk st'.blocks *
      Assn.list pRes [st'.top, st'.nExp, st'.nBlk]

lemma block_three_split_dfs (p : ℕ) :
    Assn.block p 3 = (⨆ a : ℕ, ⨆ b : ℕ, ⨆ c : ℕ, Assn.list p [a, b, c]) := by
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 3
    · cases l with
      | nil => simp at hl
      | cons a l1 =>
        cases l1 with
        | nil => simp at hl
        | cons b l2 =>
          cases l2 with
          | nil => simp at hl
          | cons c l3 =>
            cases l3 with
            | nil =>
              simp only [hl, Assn.pure_true, one_mul]
              exact le_trans (le_iSup (fun c' => Assn.list p [a, b, c']) c)
                (le_trans (le_iSup (fun b' => ⨆ c', Assn.list p [a, b', c']) b)
                  (le_iSup (fun a' => ⨆ b', ⨆ c', Assn.list p [a', b', c']) a))
            | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a; rw [iSup_le_iff]; intro b; rw [iSup_le_iff]; intro c
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 3⌝ * Assn.list p l) [a, b, c])

private lemma list_split_flatRow_dfs (p u stride k : ℕ) (xs : List ℕ)
    (hfit : u * stride + stride ≤ xs.length) (hk : k ≤ stride) :
    Assn.list p xs =
      Assn.list p (xs.take (u * stride)) *
      Assn.list (p + u * stride) ((flatRow xs stride u).take k) *
      Assn.list (p + u * stride + k) ((flatRow xs stride u).drop k) *
      Assn.list (p + u * stride + stride) (xs.drop (u * stride + stride)) := by
  have hrow_len : (flatRow xs stride u).length = stride := by
    unfold flatRow; rw [List.length_take, List.length_drop]; wr_omega
  have h1 : xs = xs.take (u * stride) ++ flatRow xs stride u ++ xs.drop (u * stride + stride) := by
    unfold flatRow
    have : xs.drop (u * stride) = (xs.drop (u * stride)).take stride ++ xs.drop (u * stride + stride) := by
      conv_lhs => rw [← List.take_append_drop stride (xs.drop (u * stride))]
      rw [List.drop_drop]
    rw [List.append_assoc, ← this, List.take_append_drop]
  conv_lhs => rw [h1, Assn.list_append, Assn.list_append]
  rw [List.length_append, List.length_take, Nat.min_eq_left (by wr_omega), hrow_len]
  conv_lhs =>
    arg 1; arg 2
    rw [← List.take_append_drop k (flatRow xs stride u), Assn.list_append, List.length_take,
      Nat.min_eq_left (by wr_omega)]
  ac_rfl

set_option maxHeartbeats 500000 in
theorem cqProfileDfsStep_meets {ws : ℕ} {prog : Program} {f chkBlkP pushChP : ℕ} {Tchk : ℕ → ℕ}
    (hp : prog.procs[f]? = some (cqProfileDfsStep chkBlkP pushChP))
    (hchk : Meets ws prog chkBlkP ((cqCheckBlockageSpec ws).withCost fun (bs, _, _) _ => Tchk bs.length))
    (hchk_mono : ∀ a b, a ≤ b → Tchk a ≤ Tchk b)
    (hpush : Meets ws prog pushChP ((cqDfsPushChildrenSpec ws).withCost fun _ _ => 80)) :
    Meets ws prog f ((cqProfileDfsStepSpec ws).withCost fun d _ => Tchk d.B + 220) := by
  sep_enter d with hpRes_ws hpre
  rcases hpre with ⟨htop_pos, htop_le, hst_len, hexp_len, hblk_len, hl_len, hr_len, hbl_len,
    hbag_len, hprof_len, hu_cap, hkB_le, hnExp_lt, hnBlk_lt, htop1_lt, hbs_n, hinX01, hprof01, hws⟩
  sep_apply (block_three_split_dfs pRes)
  sep_words
  wr_set top1 := d.st.top - 1
  wr_set u := d.st.stack.getD top1 0
  wr_set kB := d.blList.getD u 0
  wr_set bs := (flatRow d.bagFlat d.B u).take kB
  wr_set prof := (flatRow d.profFlat (d.B * d.B) u).take (kB * kB)
  have hu_get : d.st.stack[top1]'(by wr_omega) = u := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hkB_get : d.blList[u]'(by wr_omega) = kB := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpRes_1 : pRes + 1 < 2 ^ ws := by wr_omega
  have hpRes_2 : pRes + 2 < 2 ^ ws := by wr_omega
  have hpS_end : 0 < d.cap → pStack + d.cap ≤ 2 ^ ws := fun _ => by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpE_end : 0 < d.cap → pExp + d.cap ≤ 2 ^ ws := fun _ => by
    have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpB_end : 0 < d.cap → pBlk + d.cap ≤ 2 ^ ws := fun _ => by
    have := hwords_9 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_end : 0 < d.cap → pBagLen + d.cap ≤ 2 ^ ws := fun _ => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have huB_fit : u * d.B + d.B ≤ d.bagFlat.length := by
    rw [hbag_len]; have := Nat.mul_le_mul_right d.B (show u + 1 ≤ d.cap by wr_omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have huBB_fit : u * (d.B * d.B) + d.B * d.B ≤ d.profFlat.length := by
    rw [hprof_len]; have := Nat.mul_le_mul_right (d.B * d.B) (show u + 1 ≤ d.cap by wr_omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hB_le_BB : d.B ≤ d.B * d.B := by
    cases h : d.B with | zero => simp | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have huB_ws : u * d.B < 2 ^ ws := by
    have : u * d.B ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul (by wr_omega) hB_le_BB; wr_omega
  have huBB_ws : u * (d.B * d.B) < 2 ^ ws := by
    have : u * (d.B * d.B) ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega
  have hpBag_u : pBag + u * d.B < 2 ^ ws := by
    by_cases hB0 : d.B = 0
    · simp [hB0]; assumption
    · have hpos : 0 < d.bagFlat.length := by rw [hbag_len]; exact Nat.mul_pos (by wr_omega) (by wr_omega)
      have := hwords_4 (List.ne_nil_of_length_pos hpos); wr_omega
  have hpProf_u : pProfFlat + u * (d.B * d.B) < 2 ^ ws := by
    by_cases hB0 : d.B = 0
    · simp [hB0]; assumption
    · have hpos : 0 < d.profFlat.length := by rw [hprof_len]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos (by wr_omega) (by wr_omega))
      have := hwords_6 (List.ne_nil_of_length_pos hpos); wr_omega
  sep_step -- top1 := top - 1
  have htop1_eq : top1_1 = top1 := htop1_1
  subst htop1_eq
  sep_step -- u := mem[pStack + top1]
  have hu_eq : u_1 = u := by rw [hu_1, hu_get]
  subst hu_eq
  sep_step -- mem[pExp + nExp] := u
  sep_step -- nExp1 := nExp + 1
  sep_step -- kB := mem[pBagLen + u]
  have hkB_eq : kB_1 = kB := by rw [hkB_1, hkB_get]
  subst hkB_eq
  sep_step -- pBu := pBag + u * B
  sep_step -- pPu := pProfFlat + u * (B * B)
  have hbs_len : bs.length = kB := by
    dsimp only [bs, flatRow]; rw [List.length_take, List.length_take, List.length_drop]; wr_omega
  have hprof_len' : prof.length = bs.length * bs.length := by
    rw [hbs_len]; dsimp only [prof, flatRow]
    have hk2 : kB * kB ≤ d.B * d.B := Nat.mul_le_mul hkB_le hkB_le
    rw [List.length_take, List.length_take, List.length_drop]; wr_omega
  have hbs_ws : bs.length * bs.length + d.inX.length + 32 < 2 ^ ws := by
    rw [hbs_len]; have := Nat.mul_le_mul hkB_le hkB_le; wr_omega
  have hTchk_le : (Tchk bs.length : ℤ) ≤ Tchk d.B := Nat.cast_le.mpr (hchk_mono _ _ (by rw [hbs_len]; exact hkB_le))
  have hbag_split := list_split_flatRow_dfs pBag u d.B kB d.bagFlat huB_fit hkB_le
  have hprof_split := list_split_flatRow_dfs pProfFlat u (d.B * d.B) (kB * kB) d.profFlat huBB_fit (Nat.mul_le_mul hkB_le hkB_le)
  have hbag_unsplit := hbag_split.symm
  have hprof_unsplit := hprof_split.symm
  sep_apply hbag_split
  sep_apply hprof_split
  sep_step from (bs, d.inX, prof)
  sep_apply hbag_unsplit
  sep_apply hprof_unsplit
  sep_step -- if isB == 1
  · have hblk_true : isBlockageMat bs d.inX prof = true := by
      cases h : isBlockageMat bs d.inX prof <;> simp [h] at hisB hcond ⊢; wr_omega
    sep_step -- mem[pBlk + nBlk] := u
    sep_step -- mem[pRes] := top1
    sep_step -- mem[pRes + 1] := nExp1
    sep_step -- mem[pRes + 2] := nBlk + 1
    have hst_eq : cqDfsStepModel d.cap d.B d.leftList d.rightList d.blList d.bagFlat d.inX d.profFlat d.st =
        ⟨d.st.stack, top1, d.st.explored.set d.st.nExp u, d.st.nExp + 1, d.st.blocks.set d.st.nBlk u, d.st.nBlk + 1⟩ := by
      simp only [cqDfsStepModel, top1, u, kB, bs, prof, hblk_true, ↓reduceIte]
    have hres_eq : (([a, b, c].set 0 top1).set 1 nExp1).set 2 (d.st.nBlk + 1) =
        [top1, d.st.nExp + 1, d.st.nBlk + 1] := by
      simp only [hnExp1]; rfl
    sep_apply (show Assn.list pRes ((([a, b, c].set 0 top1).set 1 nExp1).set 2 (d.st.nBlk + 1)) =
      Assn.list pRes [top1, d.st.nExp + 1, d.st.nBlk + 1] from congrArg _ hres_eq)
    rw [hst_eq]; sep_step -- return 0
  · have hblk_false : isBlockageMat bs d.inX prof = false := by
      cases h : isBlockageMat bs d.inX prof <;> simp [h] at hisB hcond ⊢; exact hcond hisB
    have htop1_cap : top1 + 2 ≤ d.cap := by wr_omega
    sep_step from (CqPushIn.mk d.cap top1 u d.leftList d.rightList d.st.stack)
    sep_step -- mem[pRes] := top2
    sep_step -- mem[pRes + 1] := nExp1
    sep_step -- mem[pRes + 2] := nBlk
    wr_set pushed := cqPushChildrenModel d.cap d.leftList d.rightList d.st.stack top1 u
    have hst_eq : cqDfsStepModel d.cap d.B d.leftList d.rightList d.blList d.bagFlat d.inX d.profFlat d.st =
        ⟨pushed.1, pushed.2, d.st.explored.set d.st.nExp u, d.st.nExp + 1, d.st.blocks, d.st.nBlk⟩ := by
      simp only [cqDfsStepModel, top1, u, kB, bs, prof, hblk_false, Bool.false_eq_true, ↓reduceIte, pushed]
    have hres_eq : (([a, b, c].set 0 top2).set 1 nExp1).set 2 d.st.nBlk =
        [pushed.2, d.st.nExp + 1, d.st.nBlk] := by
      simp only [htop2, hnExp1]; rfl
    sep_apply (show Assn.list pRes ((([a, b, c].set 0 top2).set 1 nExp1).set 2 d.st.nBlk) =
      Assn.list pRes [pushed.2, d.st.nExp + 1, d.st.nBlk] from congrArg _ hres_eq)
    rw [hst_eq]; sep_step -- return 0

end CqProfileDfsStep

end MinorDecomp.Dyn
