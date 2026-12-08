module

public import MinorDecomp.Dyn.WramStrengthenMath
public import MinorDecomp.Dyn.WramRefineDriverSpec

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Bottom-Up Path-Prefix Builder and Strengthening Potential Bound (`WramStrengthenBU`)

Implements and verifies the bottom-up path-prefix builder `stBuildPathPrefixBU` required by
`refRefineSpec` (`WramRefineDriverSpec.lean`, `RefPrefixOk.bottomUp`), together with the
strengthening potential bound for `dynStrengthenSpec`:

* **Section 1 (Bottom-up path-prefix procedures):**
  - `stMarkList` (`O(len + 1)`): sets `pMark[x] := 1` for every `x` in a list.
  - `stCollectUntilMark` (`O(dep[start] + 1)`): walks upward along `pPar` from `start` until
    hitting a marked node (or `cap`), emitting the unmarked prefix of `pathToRoot start` into `pW`.
  - `stAppendAndClear` (`O(len + 1)`): appends `pSrc[0..len)` to `pW[k0..)` while clearing
    `pMark[x] := 0`, restoring the zero mark slice in `O(len + 1)` time.
  - `stBuildPathPrefixBU` (`O(dep[top u] + dep[top v] + 1)`): outputs
    `W = (pv.takeWhile (· ∉ pu)) ++ pu`, which is nonempty, duplicate-free, closed under parents,
    and strictly bottom-up (`RefPrefixOk`), while restoring `pMark` to all zeros.
* **Section 2 (Lift to `RefPrefixOk` and the work bound `dynStrengthenWork`):**
  - Defines the same prefix on the tree, `treePathPrefixBU`, proves that it is `RefPrefixOk`
    (`treePathPrefixBU_refPrefixOk`) with node set `pathToRoot (top u) ∪ pathToRoot (top v)`
    (`treePathPrefixBU_toFinset`), and relates it to the node ids (`treePathPrefixBU_map_nid`).
  - Defines `dynStrengthenWork M k Q n`, a closed-form bound on the work of `dynStrengthen`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Bottom-Up Path-Prefix Procedures (`stBuildPathPrefixBU`) -/

section StrengthenPathBU

private lemma block_pop_one_bu (p k : ℕ) (h : 0 < k) :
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
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

/-- Pure model of `stMarkList`: sets `marks[x] := 1` for every `x ∈ src`. -/
def markListModel (src marks : List ℕ) : List ℕ :=
  src.foldl (fun m x => m.set x 1) marks

lemma markListModel_length (src marks : List ℕ) :
    (markListModel src marks).length = marks.length := by
  unfold markListModel
  induction src generalizing marks with
  | nil => rfl
  | cons a xs ih => simp only [List.foldl_cons]; rw [ih]; simp

lemma markListModel_getD (src marks : List ℕ) (x : ℕ) (hx : x < marks.length) :
    (markListModel src marks).getD x 0 = if x ∈ src then 1 else marks.getD x 0 := by
  unfold markListModel
  induction src generalizing marks with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rw [ih (marks.set a 1) (by simpa using hx)]
    by_cases hxs : x ∈ xs
    · simp [hxs]
    · by_cases hxa : x = a
      · subst hxa
        simp only [List.mem_cons, true_or, ↓reduceIte, hxs]
        rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_set_self]
      · simp only [List.mem_cons, hxa, hxs, or_self, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_set_ne (Ne.symm hxa),
          ← List.getD_eq_getElem _ _ hx]

lemma clearMarksModel_markListModel_eq_zero (src : List ℕ) (cap : ℕ) :
    clearMarksModel src (markListModel src (List.replicate cap 0)) = List.replicate cap 0 := by
  have hlen : (markListModel src (List.replicate cap 0)).length = cap := by
    rw [markListModel_length, List.length_replicate]
  have h := clearMarksModel_eq_replicate_zero (xs := src)
    (marks := markListModel src (List.replicate cap 0)) (fun i hi hne => by
      rw [markListModel_getD src (List.replicate cap 0) i (by rw [List.length_replicate]; wr_omega)] at hne
      split_ifs at hne with hm
      · exact hm
      · exfalso; simp [show i < cap by wr_omega] at hne)
  simpa [hlen] using h

/-- Sets `mem[pMark + mem[pSrc + i]] := 1` for every `i < len` (`O(len + 1)`). -/
wram_def stMarkList (pSrc, len, pMark) {
  i := 0
  while i < len {
    x := mem[pSrc + i]
    mem[pMark + x] := 1
    i := i + 1
  }
  return 0
}

def stMarkListSpec (ws : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (src, marks) args =>
    ⨆ (pSrc : ℕ) (pMark : ℕ),
      ⌜args = [pSrc, src.length, pMark] ∧
        (∀ x ∈ src, x < marks.length) ∧
        marks.length + src.length + 32 < 2 ^ ws⌝ *
      Assn.list pSrc src * Assn.list pMark marks
  post := fun (src, marks) args r =>
    ⨆ (pSrc : ℕ) (pMark : ℕ),
      ⌜args = [pSrc, src.length, pMark] ∧ r = 0⌝ *
      Assn.list pSrc src * Assn.list pMark (markListModel src marks)

theorem stMarkList_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some stMarkList) :
    Meets ws prog f ((stMarkListSpec ws).withCost fun (src, _) _ => 45 * src.length + 25) := by
  sep_enter ⟨src, marks⟩ with hsrc_lt hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpS_end : 0 < src.length → pSrc + src.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpM_end : 0 < marks.length → pMark + marks.length ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos h); wr_omega
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    (⟨[pSrc, src.length, pMark, k, st.2],
      k ≤ src.length,
      45 * (src.length - k) + 12,
      [Assn.list pSrc src, Assn.list pMark (markListModel (src.take k) marks)]⟩ : SInv))
    (fun st => src.length - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < src.length := by wr_omega
    have hmlen : (markListModel (src.take k) marks).length = marks.length := markListModel_length _ _
    have hx_lt : src[k]'hk_lt < marks.length := hsrc_lt _ (List.getElem_mem hk_lt)
    have hpS_k : pSrc + k < 2 ^ ws := by have := hpS_end (by wr_omega); wr_omega
    have hpM_x : pMark + src[k]'hk_lt < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
    have htake_nxt : src.take (k + 1) = src.take k ++ [src[k]'hk_lt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
    have hnxt : markListModel (src.take (k + 1)) marks =
        (markListModel (src.take k) marks).set (src[k]'hk_lt) 1 := by
      unfold markListModel; rw [htake_nxt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    sep_step -- x := mem[pSrc + i]
    sep_step -- mem[pMark + x] := 1
    rw [← hnxt]
    sep_step -- i := i + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = src.length := by wr_omega
    subst k
    sep_apply (show Assn.list pMark (markListModel (src.take src.length) marks) =
      Assn.list pMark (markListModel src marks) from by simp)
    sep_step -- return 0

/-- Pure recursive model of `stCollectUntilMark`: walks `cur` up `parList` while `cur < cap` and
`marks[cur] == 0`. -/
def collectUntilMarkModel (cap : ℕ) (parList marks : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    if cur < cap then
      if marks.getD cur 0 == 0 then
        cur :: collectUntilMarkModel cap parList marks fuel (parList.getD cur cap)
      else []
    else []

lemma collectUntilMarkModel_length_le (cap : ℕ) (parList marks : List ℕ) :
    ∀ fuel cur, (collectUntilMarkModel cap parList marks fuel cur).length ≤ fuel
  | 0, _ => by simp [collectUntilMarkModel]
  | fuel + 1, cur => by
    unfold collectUntilMarkModel
    split_ifs
    · simp only [List.length_cons]
      have := collectUntilMarkModel_length_le cap parList marks fuel (parList.getD cur cap); wr_omega
    · simp
    · simp

lemma collectUntilMarkModel_eq_takeWhile (cap : ℕ) (parList marks : List ℕ) :
    ∀ fuel cur,
      collectUntilMarkModel cap parList marks fuel cur =
        (tdPathModel cap parList fuel cur).takeWhile (fun x => marks.getD x 0 == 0)
  | 0, _ => by simp [collectUntilMarkModel, tdPathModel]
  | fuel + 1, cur => by
    unfold collectUntilMarkModel tdPathModel
    split_ifs with hlt hm
    · rw [List.takeWhile_cons]; simp only [hm, ↓reduceIte, collectUntilMarkModel_eq_takeWhile cap parList marks fuel]
    · have hmf : (marks.getD cur 0 == 0) = false := Bool.eq_false_iff.mpr hm
      rw [List.takeWhile_cons, hmf]; rfl
    · simp

/-- Walks `cur := start` up `pPar` while `cur < cap` and `mem[pMark + cur] == 0`, appending each
visited node to `pW[0..k)` and returning `k` (`O(dep[start] + 1)`). -/
wram_def stCollectUntilMark (pPar, pMark, cap, start, pW) {
  cur := start
  k := 0
  while cur < cap {
    m := mem[pMark + cur]
    if m == 0 {
      mem[pW + k] := cur
      cur := mem[pPar + cur]
      k := k + 1
    } else {
      cur := cap
    }
  }
  return k
}

structure StCollectIn where
  cap : ℕ
  capW : ℕ
  start : ℕ
  parList : List ℕ
  depList : List ℕ
  marks : List ℕ

def stCollectUntilMarkSpec (ws : ℕ) : Spec StCollectIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pMark : ℕ) (pW : ℕ),
      let fuel := if d.start < d.cap then d.depList.getD d.start 0 + 1 else 0
      ⌜args = [pPar, pMark, d.cap, d.start, pW] ∧
        d.parList.length = d.cap ∧ d.depList.length = d.cap ∧ d.marks.length = d.cap ∧
        d.start ≤ d.cap ∧ fuel ≤ d.capW ∧
        (∀ x < d.cap, d.parList.getD x d.cap ≤ d.cap) ∧
        (∀ x < d.cap, d.parList.getD x d.cap < d.cap →
          d.depList.getD (d.parList.getD x d.cap) 0 < d.depList.getD x 0) ∧
        d.cap + d.capW + 32 < 2 ^ ws⌝ *
      Assn.list pPar d.parList * Assn.list pMark d.marks * Assn.block pW d.capW
  post := fun d args k =>
    ⨆ (pPar : ℕ) (pMark : ℕ) (pW : ℕ),
      let fuel := if d.start < d.cap then d.depList.getD d.start 0 + 1 else 0
      let out := collectUntilMarkModel d.cap d.parList d.marks fuel d.start
      ⌜args = [pPar, pMark, d.cap, d.start, pW] ∧ k = out.length ∧ out.length ≤ fuel⌝ *
      Assn.list pPar d.parList * Assn.list pMark d.marks *
      Assn.list pW out * Assn.block (pW + out.length) (d.capW - out.length)

private irreducible_def StCollectInv (d : StCollectIn) (fuel : ℕ)
    (cur : ℕ) (acc : List ℕ) (rem : ℕ) : Prop :=
  cur ≤ d.cap ∧
  (cur < d.cap → d.depList.getD cur 0 + 1 ≤ rem) ∧
  acc.length + rem ≤ fuel ∧
  acc ++ collectUntilMarkModel d.cap d.parList d.marks rem cur =
    collectUntilMarkModel d.cap d.parList d.marks fuel d.start

theorem stCollectUntilMark_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some stCollectUntilMark) :
    Meets ws prog f ((stCollectUntilMarkSpec ws).withCost fun d _ =>
      let fuel := if d.start < d.cap then d.depList.getD d.start 0 + 1 else 0
      65 * fuel + 35) := by
  sep_enter d with hpar_l hdep_l hmk_l hst_le hfuel_le hple hdec hws
  sep_apply (show Assn.block pW d.capW =
    ⨆ w0 : List ℕ, ⌜w0.length = d.capW⌝ * Assn.list pW w0 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpP_end : 0 < d.cap → pPar + d.cap ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpM_end : 0 < d.cap → pMark + d.cap ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpW_end : 0 < d.capW → pW + d.capW ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pW) ‹w0.length = d.capW›)
  wr_set fuel := if d.start < d.cap then d.depList.getD d.start 0 + 1 else 0
  sep_apply (show Assn.block pW d.capW =
    Assn.list pW ([] : List ℕ) * Assn.block (pW + ([] : List ℕ).length) (d.capW - ([] : List ℕ).length) from by simp)
  sep_step -- cur := start
  sep_step -- k := 0
  have hinv0 : StCollectInv d fuel d.start [] fuel := by
    rw [StCollectInv_def]
    refine ⟨hst_le, fun h => by simp [fuel, h], by simp, by simp⟩
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pPar, pMark, d.cap, d.start, pW, st.1, st.2.1.length, st.2.2.2],
      StCollectInv d fuel st.1 st.2.1 st.2.2.1,
      65 * st.2.2.1 + 14,
      [Assn.list pPar d.parList, Assn.list pMark d.marks,
       Assn.list pW st.2.1, Assn.block (pW + st.2.1.length) (d.capW - st.2.1.length)]⟩ : SInv))
    (fun st => st.2.2.1)
    from (d.start, [], fuel, 0) with st
  · rcases st with ⟨cur, acc, rem, _⟩
    dsimp only at hinv hcond ⊢
    rw [StCollectInv_def] at hinv
    rcases hinv with ⟨hcur_le, hdep_rem, hacc_rem, heq⟩
    have hrem_pos : 1 ≤ rem := by have := hdep_rem hcond; wr_omega
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : rem ≠ 0)
    have hpM_c : pMark + cur < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
    have hget_m : d.marks[cur]'(by wr_omega) = d.marks.getD cur 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step; subst m -- m := mem[pMark + cur]
    sep_step -- if m == 0
    · have hm0 : (d.marks.getD cur 0 == 0) = true := by rw [← hget_m]; simp [hcond_1]
      have hpW_k : pW + acc.length < 2 ^ ws := by have := hpW_end (by wr_omega); wr_omega
      have hpP_c : pPar + cur < 2 ^ ws := by have := hpP_end (by wr_omega); wr_omega
      have hget_p : d.parList[cur]'(by wr_omega) = d.parList.getD cur d.cap := (List.getD_eq_getElem _ d.cap (by wr_omega)).symm
      sep_apply (block_pop_one_bu (pW + acc.length) (d.capW - acc.length) (by wr_omega))
      sep_step -- mem[pW + k] := cur
      sep_step; rw [hget_p] at hcur_1; subst cur_1 -- cur := mem[pPar + cur]
      sep_apply (show Assn.list pW acc * Assn.list (pW + acc.length) ([v].set 0 cur) =
        Assn.list pW (acc ++ [cur]) from by rw [List.set_cons_zero, Assn.list_append])
      sep_apply (show Assn.block (pW + acc.length + 1) (d.capW - acc.length - 1) =
        Assn.block (pW + (acc ++ [cur]).length) (d.capW - (acc ++ [cur]).length) from by
        simp [Nat.add_assoc, Nat.sub_sub])
      have hinv' : StCollectInv d fuel (d.parList.getD cur d.cap) (acc ++ [cur]) rem' := by
        rw [StCollectInv_def]
        refine ⟨hple cur hcond, fun hp => ?_, by simp; wr_omega, ?_⟩
        · have := hdec cur hcond hp; have := hdep_rem hcond; wr_omega
        · rw [← heq]; simp only [collectUntilMarkModel, hcond, hm0, ↓reduceIte,
            List.append_assoc, List.singleton_append]
      sep_step -- k := k + 1
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (le_iSup _ (d.parList.getD cur d.cap, acc ++ [cur], rem', d.marks[cur]'(by wr_omega))) le_rfl)
      have hlen_app : (acc ++ [cur]).length = acc.length + 1 := by simp
      sep_entail
    · have hmne : (d.marks.getD cur 0 == 0) = false := by rw [← hget_m]; simp [hcond_1]
      have hinv' : StCollectInv d fuel d.cap acc rem' := by
        rw [StCollectInv_def]
        refine ⟨le_rfl, fun h => by wr_omega, by wr_omega, ?_⟩
        have hnil : collectUntilMarkModel d.cap d.parList d.marks rem' d.cap = [] := by
          cases rem' <;> simp [collectUntilMarkModel]
        rw [hnil, List.append_nil, ← heq]
        simp only [collectUntilMarkModel, hcond, hmne, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      sep_step -- cur := cap
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (le_iSup _ (d.cap, acc, rem', d.marks[cur]'(by wr_omega))) le_rfl)
      sep_entail
  · rcases st with ⟨cur, acc, rem, _⟩
    dsimp only at hinv hcond ⊢
    rw [StCollectInv_def] at hinv
    rcases hinv with ⟨hcur_le, _, _, heq⟩
    have hnil : collectUntilMarkModel d.cap d.parList d.marks rem cur = [] := by
      cases rem <;> simp [collectUntilMarkModel, show ¬ cur < d.cap by wr_omega]
    rw [hnil, List.append_nil] at heq
    subst heq
    have hlen_le : (collectUntilMarkModel d.cap d.parList d.marks fuel d.start).length ≤ fuel :=
      collectUntilMarkModel_length_le d.cap d.parList d.marks fuel d.start
    sep_step -- return k

/-- Copies `pSrc[0..len)` into `pW[k0 .. k0 + len)` while clearing `mem[pMark + x] := 0`,
returning `k0 + len` (`O(len + 1)`). -/
wram_def stAppendAndClear (pSrc, len, pMark, pW, k0) {
  i := 0
  while i < len {
    x := mem[pSrc + i]
    mem[pMark + x] := 0
    mem[pW + (k0 + i)] := x
    i := i + 1
  }
  return k0 + len
}

structure StAppClrIn where
  capW : ℕ
  src : List ℕ
  marks : List ℕ
  pref : List ℕ

def stAppendAndClearSpec (ws : ℕ) : Spec StAppClrIn where
  pre := fun d args =>
    ⨆ (pSrc : ℕ) (pMark : ℕ) (pW : ℕ),
      ⌜args = [pSrc, d.src.length, pMark, pW, d.pref.length] ∧
        d.pref.length + d.src.length ≤ d.capW ∧
        (∀ x ∈ d.src, x < d.marks.length) ∧
        d.marks.length + d.capW + d.src.length + 32 < 2 ^ ws⌝ *
      Assn.list pSrc d.src * Assn.list pMark d.marks *
      Assn.list pW d.pref * Assn.block (pW + d.pref.length) (d.capW - d.pref.length)
  post := fun d args kW =>
    ⨆ (pSrc : ℕ) (pMark : ℕ) (pW : ℕ),
      ⌜args = [pSrc, d.src.length, pMark, pW, d.pref.length] ∧
        kW = d.pref.length + d.src.length⌝ *
      Assn.list pSrc d.src * Assn.list pMark (clearMarksModel d.src d.marks) *
      Assn.list pW (d.pref ++ d.src) *
      Assn.block (pW + (d.pref ++ d.src).length) (d.capW - (d.pref ++ d.src).length)

theorem stAppendAndClear_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some stAppendAndClear) :
    Meets ws prog f ((stAppendAndClearSpec ws).withCost fun d _ => 60 * d.src.length + 30) := by
  sep_enter d with hcap_ok hsrc_lt hws
  sep_apply (show Assn.block (pW + d.pref.length) (d.capW - d.pref.length) =
    ⨆ w0 : List ℕ, ⌜w0.length = d.capW - d.pref.length⌝ * Assn.list (pW + d.pref.length) w0 from rfl)
  sep_words
  have hpS_end : 0 < d.src.length → pSrc + d.src.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpM_end : 0 < d.marks.length → pMark + d.marks.length ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos h); wr_omega
  have hpW_end : 0 < d.capW - d.pref.length → pW + d.pref.length + (d.capW - d.pref.length) ≤ 2 ^ ws := fun h => by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pW + d.pref.length) ‹w0.length = d.capW - d.pref.length›)
  sep_apply (show Assn.list pW d.pref * Assn.block (pW + d.pref.length) (d.capW - d.pref.length) =
    Assn.list pW (d.pref ++ d.src.take 0) *
    Assn.block (pW + (d.pref.length + 0)) (d.capW - (d.pref.length + 0)) from by simp)
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    (⟨[pSrc, d.src.length, pMark, pW, d.pref.length, k, st.2],
      k ≤ d.src.length,
      60 * (d.src.length - k) + 14,
      [Assn.list pSrc d.src, Assn.list pMark (clearMarksModel (d.src.take k) d.marks),
       Assn.list pW (d.pref ++ d.src.take k),
       Assn.block (pW + (d.pref.length + k)) (d.capW - (d.pref.length + k))]⟩ : SInv))
    (fun st => d.src.length - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < d.src.length := by wr_omega
    have hmlen : (clearMarksModel (d.src.take k) d.marks).length = d.marks.length := clearMarksModel_len _ _
    have hx_lt : d.src[k]'hk_lt < d.marks.length := hsrc_lt _ (List.getElem_mem hk_lt)
    have hpS_k : pSrc + k < 2 ^ ws := by have := hpS_end (by wr_omega); wr_omega
    have hpM_x : pMark + d.src[k]'hk_lt < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
    have hpW_k : pW + (d.pref.length + k) < 2 ^ ws := by have := hpW_end (by wr_omega); wr_omega
    have htake_nxt : d.src.take (k + 1) = d.src.take k ++ [d.src[k]'hk_lt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
    have hclr_nxt : clearMarksModel (d.src.take (k + 1)) d.marks =
        (clearMarksModel (d.src.take k) d.marks).set (d.src[k]'hk_lt) 0 := by
      unfold clearMarksModel; rw [htake_nxt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have htk_len : (d.pref ++ d.src.take k).length = d.pref.length + k := by
      rw [List.length_append, List.length_take, Nat.min_eq_left (by wr_omega)]
    sep_step; subst x -- x := mem[pSrc + i]
    sep_step -- mem[pMark + x] := 0
    rw [← hclr_nxt]
    sep_apply (block_pop_one_bu (pW + (d.pref.length + k)) (d.capW - (d.pref.length + k)) (by wr_omega))
    sep_step -- mem[pW + (k0 + i)] := x
    sep_apply (show Assn.list pW (d.pref ++ d.src.take k) *
        Assn.list (pW + (d.pref.length + k)) ([v].set 0 (d.src[k]'hk_lt)) =
      Assn.list pW (d.pref ++ d.src.take (k + 1)) from by
      rw [List.set_cons_zero, htake_nxt, ← List.append_assoc]
      conv_rhs => rw [Assn.list_append, htk_len])
    sep_apply (show Assn.block (pW + (d.pref.length + k) + 1) (d.capW - (d.pref.length + k) - 1) =
      Assn.block (pW + (d.pref.length + (k + 1))) (d.capW - (d.pref.length + (k + 1))) from by
      simp [Nat.add_assoc, Nat.sub_sub])
    sep_step -- i := i + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = d.src.length := by wr_omega
    subst k
    sep_apply (show Assn.list pMark (clearMarksModel (d.src.take d.src.length) d.marks) =
      Assn.list pMark (clearMarksModel d.src d.marks) from by simp)
    sep_apply (show Assn.list pW (d.pref ++ d.src.take d.src.length) *
        Assn.block (pW + (d.pref.length + d.src.length)) (d.capW - (d.pref.length + d.src.length)) =
      Assn.list pW (d.pref ++ d.src) *
        Assn.block (pW + (d.pref ++ d.src).length) (d.capW - (d.pref ++ d.src).length) from by
      simp [List.length_append])
    sep_step -- return k0 + len

/-- Bottom-up path-prefix builder (`O(dep[top u] + dep[top v] + 1)`):
writes `W = (pv.takeWhile (· ∉ pu)) ++ pu` into `pW[0..kW)` in strictly bottom-up order,
returning `kW` and restoring `pMark[0..cap)` to all zeros! -/
wram_def stBuildPathPrefixBU (pathP markP collP appClrP : ℕ)
    (pPar, pTop, cap, u, v, pW, pTmp, pMark) {
  tu := mem[pTop + u]
  tv := mem[pTop + v]
  lu := pathP(pPar, pTmp, cap, tu)
  _r := markP(pTmp, lu, pMark)
  k1 := collP(pPar, pMark, cap, tv, pW)
  kW := appClrP(pTmp, lu, pMark, pW, k1)
  return kW
}

/-- Pure model of `stBuildPathPrefixBU`: `(pv.takeWhile (· ∉ pu)) ++ pu`. -/
def buildPathPrefixBUModel (d : StBuildPrefIn) : List ℕ :=
  let tu := d.topList.getD d.u 0
  let tv := d.topList.getD d.v 0
  let pu := tdPathModel d.cap d.parList (d.depList.getD tu 0 + 1) tu
  let marks := markListModel pu (List.replicate d.cap 0)
  let pv_diff := collectUntilMarkModel d.cap d.parList marks (d.depList.getD tv 0 + 1) tv
  pv_diff ++ pu

lemma buildPathPrefixBUModel_eq_takeWhile (d : StBuildPrefIn)
    (hpv_lt : ∀ x ∈ tdPathModel d.cap d.parList (d.depList.getD (d.topList.getD d.v 0) 0 + 1)
      (d.topList.getD d.v 0), x < d.cap) :
    let tu := d.topList.getD d.u 0
    let tv := d.topList.getD d.v 0
    let pu := tdPathModel d.cap d.parList (d.depList.getD tu 0 + 1) tu
    let pv := tdPathModel d.cap d.parList (d.depList.getD tv 0 + 1) tv
    buildPathPrefixBUModel d = pv.takeWhile (fun x => decide (x ∉ pu)) ++ pu := by
  dsimp only [buildPathPrefixBUModel]
  wr_set tu := d.topList.getD d.u 0
  wr_set tv := d.topList.getD d.v 0
  wr_set pu := tdPathModel d.cap d.parList (d.depList.getD tu 0 + 1) tu
  wr_set pv := tdPathModel d.cap d.parList (d.depList.getD tv 0 + 1) tv
  rw [collectUntilMarkModel_eq_takeWhile]
  congr 1
  have heq : ∀ l : List ℕ, (∀ x ∈ l, x < d.cap) →
      l.takeWhile (fun x => (markListModel pu (List.replicate d.cap 0)).getD x 0 == 0) =
      l.takeWhile (fun x => decide (x ∉ pu)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : a < d.cap := hl a (List.mem_cons_self ..)
      have hma : (markListModel pu (List.replicate d.cap 0)).getD a 0 = if a ∈ pu then 1 else 0 := by
        rw [markListModel_getD pu (List.replicate d.cap 0) a (by simpa using ha)]
        simp [ha]
      have hb : ((markListModel pu (List.replicate d.cap 0)).getD a 0 == 0) = decide (a ∉ pu) := by
        rw [hma]; by_cases hm : a ∈ pu <;> simp [hm]
      simp only [List.takeWhile_cons, hb]
      split_ifs
      · congr 1; exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      · rfl
  exact heq pv hpv_lt

def stBuildPathPrefixBUSpec (ws : ℕ) : Spec StBuildPrefIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pTop : ℕ) (pW : ℕ) (pTmp : ℕ) (pMark : ℕ),
      let tu := d.topList.getD d.u 0
      let tv := d.topList.getD d.v 0
      let fu := d.depList.getD tu 0 + 1
      let fv := d.depList.getD tv 0 + 1
      ⌜args = [pPar, pTop, d.cap, d.u, d.v, pW, pTmp, pMark] ∧
        d.u < d.n ∧ d.v < d.n ∧
        d.topList.length = d.n ∧ d.parList.length = d.cap ∧ d.depList.length = d.cap ∧
        tu < d.cap ∧ tv < d.cap ∧
        fu ≤ d.capTmp ∧ fu + fv ≤ d.capW ∧
        (∀ x < d.cap, d.parList.getD x d.cap ≤ d.cap) ∧
        (∀ x < d.cap, d.parList.getD x d.cap < d.cap →
          d.depList.getD (d.parList.getD x d.cap) 0 < d.depList.getD x 0) ∧
        d.cap + d.capTmp + d.capW + d.n + 64 < 2 ^ ws⌝ *
      Assn.list pPar d.parList * Assn.list pTop d.topList *
      Assn.block pW d.capW * Assn.block pTmp d.capTmp *
      Assn.list pMark (List.replicate d.cap 0)
  post := fun d args kW =>
    ⨆ (pPar : ℕ) (pTop : ℕ) (pW : ℕ) (pTmp : ℕ) (pMark : ℕ),
      let W := buildPathPrefixBUModel d
      ⌜args = [pPar, pTop, d.cap, d.u, d.v, pW, pTmp, pMark] ∧
        kW = W.length ∧ W.length ≤ d.capW ∧
        (∀ x ∈ W, x < d.cap)⌝ *
      Assn.list pPar d.parList * Assn.list pTop d.topList *
      Assn.list pW W * Assn.block (pW + W.length) (d.capW - W.length) *
      Assn.block pTmp d.capTmp * Assn.list pMark (List.replicate d.cap 0)

theorem stBuildPathPrefixBU_meets {ws : ℕ} {prog : Program}
    {f pathP markP collP appClrP : ℕ}
    (hf : prog.procs[f]? = some (stBuildPathPrefixBU pathP markP collP appClrP))
    (hpath : Meets ws prog pathP ((tdPathToRootSpec ws).withCost fun d _ =>
      50 * (d.depList.getD d.u 0 + 1) + 20))
    (hmark : Meets ws prog markP ((stMarkListSpec ws).withCost fun (src, _) _ => 45 * src.length + 25))
    (hcoll : Meets ws prog collP ((stCollectUntilMarkSpec ws).withCost fun d _ =>
      let fuel := if d.start < d.cap then d.depList.getD d.start 0 + 1 else 0
      65 * fuel + 35))
    (happ : Meets ws prog appClrP ((stAppendAndClearSpec ws).withCost fun d _ => 60 * d.src.length + 30)) :
    Meets ws prog f ((stBuildPathPrefixBUSpec ws).withCost fun d _ =>
      let fu := d.depList.getD (d.topList.getD d.u 0) 0 + 1
      let fv := d.depList.getD (d.topList.getD d.v 0) 0 + 1
      170 * (fu + fv) + 180) := by
  sep_enter d with hu hv htop_l hpar_l hdep_l htu htv hfu_tmp hfuv_W hple hdec hws
  sep_words
  wr_set tu := d.topList.getD d.u 0
  wr_set tv := d.topList.getD d.v 0
  wr_set fu := d.depList.getD tu 0 + 1
  wr_set fv := d.depList.getD tv 0 + 1
  have hpTop_end : pTop + d.n ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hget_tu : d.topList[d.u]'(by wr_omega) = tu := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hget_tv : d.topList[d.v]'(by wr_omega) = tv := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step; rw [hget_tu] at htu_1; subst tu_1
  sep_step; rw [hget_tv] at htv_1; subst tv_1
  sep_step from (⟨d.cap, d.capTmp, tu, d.parList, d.depList⟩ : TDPathIn) -- pathP
  wr_set pu := tdPathModel d.cap d.parList fu tu
  have hpu_len : pu.length ≤ fu := tdPathModel_length_le d.cap d.parList fu tu
  have hpu_lt : ∀ x ∈ pu, x < d.cap := tdPathModel_mem_lt d.cap d.parList hple fu tu htu
  sep_step from (pu, List.replicate d.cap 0) -- markP
  wr_set marks1 := markListModel pu (List.replicate d.cap 0)
  have hm1_len : marks1.length = d.cap := by rw [markListModel_length, List.length_replicate]
  have hfv_W : (if tv < d.cap then d.depList.getD tv 0 + 1 else 0) ≤ d.capW := by
    simp only [htv, ↓reduceIte]; wr_omega
  sep_step from (⟨d.cap, d.capW, tv, d.parList, d.depList, marks1⟩ : StCollectIn) -- collP
  wr_set pv_diff := collectUntilMarkModel d.cap d.parList marks1 fv tv
  have hpvd_eq_if : collectUntilMarkModel d.cap d.parList marks1 (if tv < d.cap then d.depList.getD tv 0 + 1 else 0) tv = pv_diff := by
    simp [pv_diff, fv, htv]
  rw [hpvd_eq_if] at hk1 ⊢
  have hpvd_len : pv_diff.length ≤ fv := collectUntilMarkModel_length_le d.cap d.parList marks1 fv tv
  have hpvd_lt : ∀ x ∈ pv_diff, x < d.cap := fun x hx => by
    dsimp only [pv_diff] at hx
    rw [collectUntilMarkModel_eq_takeWhile] at hx
    exact tdPathModel_mem_lt d.cap d.parList hple fv tv htv x ((List.takeWhile_prefix _).subset hx)
  sep_step from (⟨d.capW, pu, marks1, pv_diff⟩ : StAppClrIn) -- appClrP
  have hclr : clearMarksModel pu marks1 = List.replicate d.cap 0 :=
    clearMarksModel_markListModel_eq_zero pu d.cap
  rw [hclr]
  sep_apply (show Assn.list pTmp pu * Assn.block (pTmp + pu.length) (d.capTmp - pu.length) ≤
      Assn.block pTmp d.capTmp from by
    calc _ ≤ Assn.block pTmp pu.length * Assn.block (pTmp + pu.length) (d.capTmp - pu.length) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block pTmp d.capTmp := by rw [← Assn.block_add, Nat.add_sub_of_le (by wr_omega)])
  have hW_eq : pv_diff ++ pu = buildPathPrefixBUModel d := rfl
  have hW_len_eq : (buildPathPrefixBUModel d).length = pv_diff.length + pu.length := by
    rw [← hW_eq, List.length_append]
  have hW_lt : ∀ x ∈ pv_diff ++ pu, x < d.cap := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hpvd_lt x h1
    · exact hpu_lt x h2
  rw [hW_eq]
  sep_step -- return kW

end StrengthenPathBU

/-! ## Section 2: `RefPrefixOk` Lift and `dynStrengthenWork` Potential Bound -/

section StrengthenBUMath

private lemma mem_pathToRoot_bu {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {t v : V} : v ∈ pathToRoot T t ↔ T.Ancestor v t := by
  unfold pathToRoot; simp

/-- Exact bottom-up root-to-node path in a `RootedTree V` with fuel `fuel`. -/
def treePathToRootList {V : Type*} (T : RootedTree V) : ℕ → V → List V
  | 0, _ => []
  | fuel + 1, x =>
    x :: match T.parent x with
      | none => []
      | some p => treePathToRootList T fuel p

lemma treePathToRootList_head {V : Type*} (T : RootedTree V) (fuel : ℕ) (x : V) :
    x ∈ treePathToRootList T (fuel + 1) x := by
  simp [treePathToRootList]

lemma treePathToRootList_mem_iff_ancestor {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) :
    ∀ fuel x, T.depth x + 1 ≤ fuel → ∀ y, y ∈ treePathToRootList T fuel x ↔ T.Ancestor y x := by
  intro fuel
  induction fuel with
  | zero => intro x h; wr_omega
  | succ f ih =>
    intro x h y
    unfold treePathToRootList
    cases hp : T.parent x with
    | none =>
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact T.ancestor_refl y
      · intro hanc
        rcases hanc with ⟨k, hk⟩
        cases k with
        | zero => simpa using hk.symm
        | succ k' =>
          have hstep : T.step (some x) = none := by simp [RootedTree.step, parentStep, hp]
          rw [Function.iterate_succ_apply, hstep] at hk
          have hnone : ∀ n, T.step^[n] none = none := by
            intro n; induction n with
            | zero => rfl
            | succ n' ihn => rw [Function.iterate_succ_apply, show T.step none = none from rfl, ihn]
          rw [hnone] at hk; cases hk
    | some p =>
      have hdp : T.depth p + 1 = T.depth x := (T.depth_eq_succ_of_parent hp).symm
      rw [List.mem_cons, ih p (by wr_omega)]
      constructor
      · rintro (rfl | hanc)
        · exact T.ancestor_refl y
        · exact T.ancestor_trans hanc (T.ancestor_of_parent hp)
      · intro hanc
        by_cases hyx : y = x
        · exact Or.inl hyx
        · right
          rcases hanc with ⟨k, hk⟩
          cases k with
          | zero => exact absurd (Option.some.inj hk).symm hyx
          | succ k' =>
            have hstep : T.step (some x) = some p := by simp [RootedTree.step, parentStep, hp]
            rw [Function.iterate_succ_apply, hstep] at hk
            exact ⟨k', hk⟩

lemma treePathToRootList_depth_strict {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) :
    ∀ fuel x, T.depth x + 1 ≤ fuel →
      ∀ (i j : ℕ) (hi : i < (treePathToRootList T fuel x).length)
        (hj : j < (treePathToRootList T fuel x).length),
        i < j → T.depth ((treePathToRootList T fuel x)[j]'hj) < T.depth ((treePathToRootList T fuel x)[i]'hi) := by
  intro fuel
  induction fuel with
  | zero => intro x h; wr_omega
  | succ f ih =>
    intro x h i j hi hj hij
    cases hp : T.parent x with
    | none =>
      have hlen : (treePathToRootList T (f + 1) x).length = 1 := by simp [treePathToRootList, hp]
      wr_omega
    | some p =>
      have hdp : T.depth p + 1 = T.depth x := (T.depth_eq_succ_of_parent hp).symm
      have heq_list : treePathToRootList T (f + 1) x = x :: treePathToRootList T f p := by
        simp [treePathToRootList, hp]
      have hlen : (treePathToRootList T (f + 1) x).length = (treePathToRootList T f p).length + 1 := by
        rw [heq_list, List.length_cons]
      cases i with
      | zero =>
        cases j with
        | zero => wr_omega
        | succ j' =>
          have hgi : (treePathToRootList T (f + 1) x)[0]'hi = x := by simp [heq_list]
          have hgj : (treePathToRootList T (f + 1) x)[j' + 1]'hj = (treePathToRootList T f p)[j']'(by wr_omega) := by
            simp [heq_list]
          rw [hgi, hgj]
          have hmem : (treePathToRootList T f p)[j']'(by wr_omega) ∈ treePathToRootList T f p :=
            List.getElem_mem _
          have hanc := (treePathToRootList_mem_iff_ancestor T f p (by wr_omega) _).mp hmem
          have hle := T.depth_le_of_ancestor hanc
          wr_omega
      | succ i' =>
        cases j with
        | zero => wr_omega
        | succ j' =>
          have hgi : (treePathToRootList T (f + 1) x)[i' + 1]'hi = (treePathToRootList T f p)[i']'(by wr_omega) := by
            simp [heq_list]
          have hgj : (treePathToRootList T (f + 1) x)[j' + 1]'hj = (treePathToRootList T f p)[j']'(by wr_omega) := by
            simp [heq_list]
          rw [hgi, hgj]
          exact ih p (by wr_omega) i' j' (by wr_omega) (by wr_omega) (by wr_omega)

lemma treePathToRootList_nodup {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (fuel : ℕ) (x : V) (h : T.depth x + 1 ≤ fuel) :
    (treePathToRootList T fuel x).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  by_contra hne
  have hneq : i ≠ j := fun h' => hne (Fin.ext h')
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have := treePathToRootList_depth_strict T fuel x h i j hi hj hlt
    rw [show (treePathToRootList T fuel x)[i]'hi = (treePathToRootList T fuel x)[j]'hj from heq] at this
    exact lt_irrefl _ this
  · have := treePathToRootList_depth_strict T fuel x h j i hj hi hgt
    rw [show (treePathToRootList T fuel x)[i]'hi = (treePathToRootList T fuel x)[j]'hj from heq] at this
    exact lt_irrefl _ this

lemma treePathToRootList_map_nid {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (cap : ℕ) (parList : List ℕ) (nid : V → ℕ)
    (hnid_lt : ∀ v, nid v < cap)
    (hpar_none : ∀ v, T.parent v = none → parList.getD (nid v) cap = cap)
    (hpar_some : ∀ v p, T.parent v = some p → parList.getD (nid v) cap = nid p) :
    ∀ fuel x, (treePathToRootList T fuel x).map nid = tdPathModel cap parList fuel (nid x) := by
  intro fuel
  induction fuel with
  | zero => intro x; simp [treePathToRootList, tdPathModel]
  | succ f ih =>
    intro x
    unfold treePathToRootList tdPathModel
    simp only [hnid_lt x, ↓reduceIte, List.map_cons]
    congr 1
    cases hp : T.parent x with
    | none =>
      rw [hpar_none x hp]
      cases f <;> simp [tdPathModel]
    | some p =>
      rw [hpar_some x p hp]
      exact ih p

/-- Bottom-up prefix list in `Fin m`: `(pv_fin.takeWhile (· ∉ pu_fin)) ++ pu_fin`. -/
noncomputable def treePathPrefixBU {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (tu tv : V) : List V :=
  let pu := treePathToRootList T (T.depth tu + 1) tu
  let pv := treePathToRootList T (T.depth tv + 1) tv
  pv.takeWhile (fun x => decide (x ∉ pu)) ++ pu

private lemma treePathToRootList_all_mem_of_upward {V : Type*} (T : RootedTree V)
    (P : V → Prop) (hup : ∀ a p, T.parent a = some p → P a → P p) :
    ∀ fuel x, P x → ∀ y ∈ treePathToRootList T fuel x, P y := by
  intro fuel
  induction fuel with
  | zero => intro x _ y hy; cases hy
  | succ f ih =>
    intro x hx y hy
    unfold treePathToRootList at hy
    cases hp : T.parent x with
    | none => simp [hp] at hy; exact hy ▸ hx
    | some p =>
      simp only [hp, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hx
      · exact ih p (hup x p hp hx) y hy'

lemma treePathToRootList_takeWhile_eq_filter {V : Type*} [DecidableEq V] (T : RootedTree V)
    (S : List V) (hup : ∀ a p, T.parent a = some p → a ∈ S → p ∈ S) :
    ∀ fuel x,
      (treePathToRootList T fuel x).takeWhile (fun z => decide (z ∉ S)) =
      (treePathToRootList T fuel x).filter (fun z => decide (z ∉ S)) := by
  intro fuel
  induction fuel with
  | zero => intro x; rfl
  | succ f ih =>
    intro x
    unfold treePathToRootList
    by_cases hx : x ∈ S
    · have hbx : decide (x ∉ S) = false := by simp [hx]
      rw [List.takeWhile_cons, List.filter_cons, hbx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hp : T.parent x with
      | none => rfl
      | some p =>
        symm; rw [List.filter_eq_nil_iff]
        intro y hy
        have hyS : y ∈ S := treePathToRootList_all_mem_of_upward T (· ∈ S) hup f p (hup x p hp hx) y hy
        simp [hyS]
    · have hbx : decide (x ∉ S) = true := by simp [hx]
      rw [List.takeWhile_cons, List.filter_cons, hbx]
      simp only [↓reduceIte]
      cases hp : T.parent x with
      | none => rfl
      | some p => congr 1; exact ih p

lemma treePathPrefixBU_toFinset {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (tu tv : V) :
    (treePathPrefixBU T tu tv).toFinset = pathToRoot T tu ∪ pathToRoot T tv := by
  unfold treePathPrefixBU
  wr_set pu := treePathToRootList T (T.depth tu + 1) tu
  wr_set pv := treePathToRootList T (T.depth tv + 1) tv
  have hpu : ∀ z, z ∈ pu ↔ T.Ancestor z tu := treePathToRootList_mem_iff_ancestor T _ tu le_rfl
  have hpv : ∀ z, z ∈ pv ↔ T.Ancestor z tv := treePathToRootList_mem_iff_ancestor T _ tv le_rfl
  have hup : ∀ a p, T.parent a = some p → a ∈ pu → p ∈ pu := fun a p hp ha =>
    (hpu p).mpr (T.ancestor_trans (T.ancestor_of_parent hp) ((hpu a).mp ha))
  change (pv.takeWhile (fun x => decide (x ∉ pu)) ++ pu).toFinset = _
  rw [treePathToRootList_takeWhile_eq_filter T pu hup]
  ext x
  simp only [List.mem_toFinset, List.mem_append, List.mem_filter, decide_eq_true_eq,
    Finset.mem_union, mem_pathToRoot_bu]
  constructor
  · rintro (⟨h1, _⟩ | h2)
    · exact Or.inr ((hpv x).mp h1)
    · exact Or.inl ((hpu x).mp h2)
  · rintro (hu | hv)
    · exact Or.inr ((hpu x).mpr hu)
    · by_cases hxu : x ∈ pu
      · exact Or.inr hxu
      · exact Or.inl ⟨(hpv x).mpr hv, hxu⟩

lemma treePathPrefixBU_refPrefixOk {m : ℕ} (D : AnnotatedTD (Fin m)) (tu tv : Fin m) :
    RefPrefixOk D (treePathPrefixBU D.tree tu tv) := by
  wr_set T := D.tree
  wr_set pu := treePathToRootList T (T.depth tu + 1) tu
  wr_set pv := treePathToRootList T (T.depth tv + 1) tv
  wr_set pvd := pv.takeWhile (fun x => decide (x ∉ pu))
  have hpu : ∀ z, z ∈ pu ↔ T.Ancestor z tu := treePathToRootList_mem_iff_ancestor T _ tu le_rfl
  have hup : ∀ a p, T.parent a = some p → a ∈ pu → p ∈ pu := fun a p hp ha =>
    (hpu p).mpr (T.ancestor_trans (T.ancestor_of_parent hp) ((hpu a).mp ha))
  have hpvd_eq : pvd = pv.filter (fun x => decide (x ∉ pu)) :=
    treePathToRootList_takeWhile_eq_filter T pu hup _ tv
  have hW_def : treePathPrefixBU T tu tv = pvd ++ pu := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnil
    have hmem : tu ∈ treePathPrefixBU T tu tv := by
      rw [hW_def]; exact List.mem_append_right _ (treePathToRootList_head T _ tu)
    rw [hnil] at hmem; cases hmem
  · rw [hW_def, List.nodup_append]
    refine ⟨?_, treePathToRootList_nodup T _ tu le_rfl, ?_⟩
    · rw [hpvd_eq]; exact (treePathToRootList_nodup T _ tv le_rfl).filter _
    · intro x hx y hy hxy
      subst hxy
      rw [hpvd_eq, List.mem_filter] at hx
      simp [hy] at hx
  · rw [treePathPrefixBU_toFinset]
    intro x hx p hp
    simp only [Finset.mem_union, mem_pathToRoot_bu] at hx ⊢
    rcases hx with hu | hv
    · exact Or.inl (T.ancestor_trans (T.ancestor_of_parent hp) hu)
    · exact Or.inr (T.ancestor_trans (T.ancestor_of_parent hp) hv)
  · intro i j hi hj hpar
    have hlen : (treePathPrefixBU T tu tv).length = pvd.length + pu.length := by
      rw [hW_def, List.length_append]
    have hdp : T.depth ((treePathPrefixBU T tu tv)[j]'hj) <
        T.depth ((treePathPrefixBU T tu tv)[i]'hi) := by
      have := T.depth_eq_succ_of_parent hpar; wr_omega
    by_cases hi1 : i < pvd.length
    · by_cases hj1 : j < pvd.length
      · have hgi : (treePathPrefixBU T tu tv)[i]'hi = pvd[i]'hi1 := by
          simp only [hW_def]; exact List.getElem_append_left hi1
        have hgj : (treePathPrefixBU T tu tv)[j]'hj = pvd[j]'hj1 := by
          simp only [hW_def]; exact List.getElem_append_left hj1
        have hpvd_pref : pvd <+: pv := List.takeWhile_prefix _
        have hpi : pvd[i]'hi1 = pv[i]'(lt_of_lt_of_le hi1 hpvd_pref.length_le) :=
          hpvd_pref.getElem hi1
        have hpj : pvd[j]'hj1 = pv[j]'(lt_of_lt_of_le hj1 hpvd_pref.length_le) :=
          hpvd_pref.getElem hj1
        by_contra hge
        have hle : j ≤ i := by wr_omega
        rcases eq_or_lt_of_le hle with rfl | hji
        · exact lt_irrefl _ hdp
        · have hlt := treePathToRootList_depth_strict T _ tv le_rfl j i
            (lt_of_lt_of_le hj1 hpvd_pref.length_le) (lt_of_lt_of_le hi1 hpvd_pref.length_le) hji
          rw [← hpi, ← hpj, ← hgi, ← hgj] at hlt; wr_omega
      · wr_omega
    · have hgi : (treePathPrefixBU T tu tv)[i]'hi = pu[i - pvd.length]'(by wr_omega) := by
        simp only [hW_def]; exact List.getElem_append_right (by wr_omega)
      have hi_pu : (treePathPrefixBU T tu tv)[i]'hi ∈ pu := by
        rw [hgi]; exact List.getElem_mem _
      have hj_pu : (treePathPrefixBU T tu tv)[j]'hj ∈ pu := hup _ _ hpar hi_pu
      have hj_ge : pvd.length ≤ j := by
        by_contra hj_lt
        have hgj : (treePathPrefixBU T tu tv)[j]'hj = pvd[j]'(by wr_omega) := by
          simp only [hW_def]; exact List.getElem_append_left (by wr_omega)
        have hmem_pvd : (treePathPrefixBU T tu tv)[j]'hj ∈ pvd := by
          rw [hgj]; exact List.getElem_mem _
        rw [hpvd_eq, List.mem_filter] at hmem_pvd
        simp [hj_pu] at hmem_pvd
      have hgj : (treePathPrefixBU T tu tv)[j]'hj = pu[j - pvd.length]'(by wr_omega) := by
        simp only [hW_def]; exact List.getElem_append_right hj_ge
      by_contra hge
      have hle : j - pvd.length ≤ i - pvd.length := by wr_omega
      rcases eq_or_lt_of_le hle with heq | hji
      · have hij : i = j := by wr_omega
        subst hij; exact lt_irrefl _ hdp
      · have hi_pu_lt : i - pvd.length < pu.length := by wr_omega
        have hj_pu_lt : j - pvd.length < pu.length := by wr_omega
        have hlt := treePathToRootList_depth_strict T _ tu le_rfl (j - pvd.length) (i - pvd.length)
          hj_pu_lt hi_pu_lt hji
        rw [← hgi, ← hgj] at hlt; wr_omega

lemma treePathPrefixBU_map_nid {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (d : StBuildPrefIn) (nid : V → ℕ) (tu tv : V)
    (hnid_inj : Function.Injective nid)
    (hnid_lt : ∀ v, nid v < d.cap)
    (hpar_none : ∀ v, T.parent v = none → d.parList.getD (nid v) d.cap = d.cap)
    (hpar_some : ∀ v p, T.parent v = some p → d.parList.getD (nid v) d.cap = nid p)
    (hdep_eq : ∀ v, d.depList.getD (nid v) 0 = T.depth v)
    (htu_eq : d.topList.getD d.u 0 = nid tu)
    (htv_eq : d.topList.getD d.v 0 = nid tv) :
    (treePathPrefixBU T tu tv).map nid = buildPathPrefixBUModel d := by
  unfold treePathPrefixBU
  wr_set puF := treePathToRootList T (T.depth tu + 1) tu
  wr_set pvF := treePathToRootList T (T.depth tv + 1) tv
  have hpu_map : puF.map nid =
      tdPathModel d.cap d.parList (d.depList.getD (d.topList.getD d.u 0) 0 + 1) (d.topList.getD d.u 0) := by
    rw [htu_eq, hdep_eq tu]
    exact treePathToRootList_map_nid T d.cap d.parList nid hnid_lt hpar_none hpar_some _ tu
  have hpv_map : pvF.map nid =
      tdPathModel d.cap d.parList (d.depList.getD (d.topList.getD d.v 0) 0 + 1) (d.topList.getD d.v 0) := by
    rw [htv_eq, hdep_eq tv]
    exact treePathToRootList_map_nid T d.cap d.parList nid hnid_lt hpar_none hpar_some _ tv
  have hpv_lt : ∀ x ∈ tdPathModel d.cap d.parList (d.depList.getD (d.topList.getD d.v 0) 0 + 1)
      (d.topList.getD d.v 0), x < d.cap := by
    intro x hx; rw [← hpv_map, List.mem_map] at hx
    rcases hx with ⟨v, _, rfl⟩; exact hnid_lt v
  rw [buildPathPrefixBUModel_eq_takeWhile d hpv_lt, List.map_append, hpu_map, ← hpv_map]
  congr 1
  have hpred : ∀ z : V, decide (nid z ∉ puF.map nid) = decide (z ∉ puF) := fun z => by
    by_cases hz : z ∈ puF
    · simp only [hz, not_true_eq_false, decide_false]
      have hmem : nid z ∈ puF.map nid := List.mem_map_of_mem hz
      simp [hmem]
    · simp only [hz, not_false_eq_true, decide_true]
      have hnot : nid z ∉ puF.map nid := by
        rw [List.mem_map]; rintro ⟨y, hy, heq⟩; exact hz (hnid_inj heq ▸ hy)
      simp [hnot]
  have htw : ∀ l : List V, (l.takeWhile (fun z => decide (z ∉ puF))).map nid =
      (l.map nid).takeWhile (fun x => decide (x ∉ puF.map nid)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.takeWhile_cons, hpred a]
      split_ifs
      · simp only [List.map_cons]; congr 1
      · rfl
  rw [← hpu_map]; exact htw pvF

/-- Closed-form input-only work bound for `dynStrengthenSpec` (`O_{M, k, numColors, Q}(H² log n)`),
covering both the `addVertexOnPrefix` potential jump, `refRefineWork`, and the bottom-up
closure/witness rebuild on `W`. -/
def dynStrengthenWork (M k Q n : ℕ) : ℕ :=
  let ℓ := leanDynWidth k
  let H := leanHeightLimitLin M k n
  let Lg := Nat.log 2 (leanShrinkThreshLin M k n) + 1
  let C_pot := leanRefinePotConst M k (leanSmallClosureC k)
  2 * gFun ℓ (ℓ + 2) * H ^ 2 +
  5 * C_pot * H ^ 2 * Lg +
  (2 * H + 1) * (clEvalCost (leanSmallClosureC k) (dynEllAut k) +
    witEvalCost (dynEllAut k) Q + (dynBagCap k) ^ 2 + dynEllAut k + 4) + 1

end StrengthenBUMath

end MinorDecomp.Dyn
