module

public import MinorDecomp.Dyn.WramRefineGraftComp2a
public import MinorDecomp.Dyn.WramRefine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Phase 2b-2 of Refinement Grafting: Bottom-Up Component Tree Construction (`WramRefineGraftComp2b`)

Builds the local binary component trees `D_C` (for unblocked components `C`) and sentinel entries
`S_base + blkOfCid[cid]` (for isolated blockages `b`) in `locPar, locLeft, locRight, locBL, locBag`,
recording `unitRoot[cid]` and `unitWt[cid]`:

* `refGraftMarkCompNodes` (Pass A): marks `pInF[cnNode[e]] := mX + e + 2` along `compHead[cid]` (`O(cnt + 1)`).
* `refGraftUnmarkCompNodes` (Pass C): restores `pInF[cnNode[e]] := 1` along `compHead[cid]` (`O(cnt + 1)`).
* `refGraftProcessChild`: handles one tree child `ch` of `t` (attaching local copy + merging `xBag`,
  or attaching associated blockage sentinel `S_base + bIdx`) (`O(B² + 1)`).
* `refGraftBuildOneCompNode`: builds one bottom-up node `u = mX + e` of `D_C` (`O(B² + 1)`).
* `refGraftBuildOneCompTree` (Pass B): walks `compHead[cid]` bottom-up, returning `lastE` (`O(cnt · (B² + 1) + 1)`).
* `refGraftBuildCompTreesPass`: iterates `cid = 0 .. numComps - 1` (`O(nCompNodes · (B² + 1) + numComps + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Two-Row Flat Array Split with Set + Read-Only Context Layout -/

section Comp2bHelpers

/-- Split a flat 2D array around two distinct rows `x ≠ y`, supporting both reading `y` and
updating row `x`. -/
lemma refGraft_exists_frame_flat_two_set (p : ℕ) {xs : List ℕ} {cap stride x y : ℕ}
    (hlen : xs.length = cap * stride) (hx : x < cap) (hy : y < cap) (hne : x ≠ y) :
    ∃ F : Assn,
      (Assn.list p xs =
        flatFrameAtom F * Assn.list (p + x * stride) (flatRow xs stride x) *
          Assn.list (p + y * stride) (flatRow xs stride y)) ∧
      (∀ row : List ℕ, row.length = stride →
        Assn.list p (flatSetRow xs stride x row) =
          flatFrameAtom F * Assn.list (p + x * stride) row *
            Assn.list (p + y * stride) (flatRow xs stride y)) := by
  have hrow_eq_set : ∀ (row : List ℕ), row.length = stride →
      flatRow (flatSetRow xs stride x row) stride x = row :=
    fun row hrow => flatRow_flatSetRow_self hlen hrow hx
  have hrow_ne_set : ∀ (row : List ℕ), row.length = stride →
      flatRow (flatSetRow xs stride x row) stride y = flatRow xs stride y :=
    fun row hrow => flatRow_flatSetRow_ne hlen hrow hx hy hne.symm
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨Assn.list p (xs.take (x * stride)) *
      Assn.list (p + (x + 1) * stride) ((xs.drop ((x + 1) * stride)).take ((y - (x + 1)) * stride)) *
      Assn.list (p + (y + 1) * stride) (xs.drop ((y + 1) * stride)), ?_, ?_⟩
    · rw [flatFrameAtom_def, assn_flat_split_two_lt p hlen hlt hy]; ac_rfl
    · intro row hrow
      have hlen' : (flatSetRow xs stride x row).length = cap * stride := flatSetRow_length hlen hrow hx
      rw [assn_flat_split_two_lt p hlen' hlt hy, hrow_eq_set row hrow, hrow_ne_set row hrow, flatFrameAtom_def]
      have htake_eq : (flatSetRow xs stride x row).take (x * stride) = xs.take (x * stride) := by
        unfold flatSetRow
        have ht1 : (xs.take (x * stride)).length = x * stride := by
          rw [List.length_take, hlen]; have := Nat.mul_le_mul_right stride (le_of_lt hx); wr_omega
        rw [List.append_assoc, List.take_append_of_le_length (by wr_omega), List.take_take, Nat.min_self]
      have hdrop_eq : (flatSetRow xs stride x row).drop ((x + 1) * stride) = xs.drop ((x + 1) * stride) := by
        unfold flatSetRow
        have ht1 : (xs.take (x * stride)).length = x * stride := by
          rw [List.length_take, hlen]; have := Nat.mul_le_mul_right stride (le_of_lt hx); wr_omega
        have ht2 : (xs.take (x * stride) ++ row).length = (x + 1) * stride := by
          rw [List.length_append, ht1, hrow]; ring
        rw [List.drop_append_of_le_length (by wr_omega), List.drop_eq_nil_of_le (by wr_omega), List.nil_append]
      have hdrop_y : (flatSetRow xs stride x row).drop ((y + 1) * stride) = xs.drop ((y + 1) * stride) := by
        have h1 : (y + 1) * stride = (x + 1) * stride + (y - x) * stride := by
          rw [← Nat.add_mul]; congr 1; wr_omega
        rw [h1, ← List.drop_drop, hdrop_eq, List.drop_drop]
      rw [htake_eq, hdrop_eq, hdrop_y]; ac_rfl
  · refine ⟨Assn.list p (xs.take (y * stride)) *
      Assn.list (p + (y + 1) * stride) ((xs.drop ((y + 1) * stride)).take ((x - (y + 1)) * stride)) *
      Assn.list (p + (x + 1) * stride) (xs.drop ((x + 1) * stride)), ?_, ?_⟩
    · rw [flatFrameAtom_def, assn_flat_split_two_lt p hlen hgt hx]; ac_rfl
    · intro row hrow
      have hlen' : (flatSetRow xs stride x row).length = cap * stride := flatSetRow_length hlen hrow hx
      rw [assn_flat_split_two_lt p hlen' hgt hx, hrow_eq_set row hrow, hrow_ne_set row hrow, flatFrameAtom_def]
      have htake_x : (flatSetRow xs stride x row).take (x * stride) = xs.take (x * stride) := by
        unfold flatSetRow
        have ht1 : (xs.take (x * stride)).length = x * stride := by
          rw [List.length_take, hlen]; have := Nat.mul_le_mul_right stride (le_of_lt hx); wr_omega
        rw [List.append_assoc, List.take_append_of_le_length (by wr_omega), List.take_take, Nat.min_self]
      have htake_y : (flatSetRow xs stride x row).take (y * stride) = xs.take (y * stride) := by
        have hle : y * stride ≤ x * stride := Nat.mul_le_mul_right stride (le_of_lt hgt)
        have h1 := congrArg (List.take (y * stride)) htake_x
        rwa [List.take_take, List.take_take, Nat.min_eq_left hle] at h1
      have hmid : ((flatSetRow xs stride x row).drop ((y + 1) * stride)).take ((x - (y + 1)) * stride) =
          (xs.drop ((y + 1) * stride)).take ((x - (y + 1)) * stride) := by
        rw [Nat.sub_mul, ← List.drop_take, ← List.drop_take, htake_x]
      have hdrop_x : (flatSetRow xs stride x row).drop ((x + 1) * stride) = xs.drop ((x + 1) * stride) := by
        unfold flatSetRow
        have ht1 : (xs.take (x * stride)).length = x * stride := by
          rw [List.length_take, hlen]; have := Nat.mul_le_mul_right stride (le_of_lt hx); wr_omega
        have ht2 : (xs.take (x * stride) ++ row).length = (x + 1) * stride := by
          rw [List.length_append, ht1, hrow]; ring
        rw [List.drop_append_of_le_length (by wr_omega), List.drop_eq_nil_of_le (by wr_omega), List.nil_append]
      rw [htake_y, hmid, hdrop_x]; ac_rfl

/-- 24-word read-only context block for Phase 2b-2 component-tree construction. -/
structure RefGraftCompCtx where
  cap : ℕ
  mX : ℕ
  S_base : ℕ
  localCap : ℕ
  B : ℕ
  numV : ℕ
  pLeft : ℕ
  pRight : ℕ
  pBagLen : ℕ
  pBag : ℕ
  pHeight : ℕ
  pInX : ℕ
  pInBlk : ℕ
  pMapV : ℕ
  pCompId : ℕ
  pCnNode : ℕ
  pCnNext : ℕ
  pIsUnb : ℕ
  pBlkOfCid : ℕ
  pBlk : ℕ
  pCompHead : ℕ
  pCompCount : ℕ
  pIfaceLen : ℕ
  pIface : ℕ

def RefGraftCompCtx.toList (c : RefGraftCompCtx) : List ℕ :=
  [c.cap, c.mX, c.S_base, c.localCap, c.B, c.numV,
   c.pLeft, c.pRight, c.pBagLen, c.pBag, c.pHeight, c.pInX,
   c.pInBlk, c.pMapV, c.pCompId, c.pCnNode, c.pCnNext, c.pIsUnb,
   c.pBlkOfCid, c.pBlk, c.pCompHead, c.pCompCount, c.pIfaceLen, c.pIface]

lemma RefGraftCompCtx.toList_length (c : RefGraftCompCtx) : c.toList.length = 24 := rfl

/-- Mutable local tree & xBag state updated during Phase 2b-2. -/
abbrev RefGraftLocState :=
  List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
  -- (locPar, locLeft, locRight, locBL, locBag, xBagLen, xBag)

/-- Walk `step` links along `cnNext` starting from `head`. -/
def refGraftChainAt (cnNext : List ℕ) (head : ℕ) : ℕ → ℕ
  | 0 => head
  | k + 1 => cnNext.getD (refGraftChainAt cnNext head k) 0

end Comp2bHelpers

/-! ## Section 2: Pass A (`refGraftMarkCompNodes`) & Pass C (`refGraftUnmarkCompNodes`) -/

section RefGraftMarkUnmark

/-- Pure Pass A model: sets `inF[cnNode[e_k]] := mX + e_k + 2` for `k = 0 .. steps - 1`. -/
def refGraftMarkCNModel (cnNode cnNext : List ℕ) (mX head : ℕ) : ℕ → List ℕ → List ℕ
  | 0, inF => inF
  | k + 1, inF =>
    let e := refGraftChainAt cnNext head k
    let t := cnNode.getD e 0
    (refGraftMarkCNModel cnNode cnNext mX head k inF).set t (mX + e + 2)

/-- Pure Pass C model: sets `inF[cnNode[e_k]] := 1` for `k = 0 .. steps - 1`. -/
def refGraftUnmarkCNModel (cnNode cnNext : List ℕ) (head : ℕ) : ℕ → List ℕ → List ℕ
  | 0, inF => inF
  | k + 1, inF =>
    let e := refGraftChainAt cnNext head k
    let t := cnNode.getD e 0
    (refGraftUnmarkCNModel cnNode cnNext head k inF).set t 1

lemma refGraftMarkCNModel_length (cnNode cnNext : List ℕ) (mX head k : ℕ) (inF : List ℕ) :
    (refGraftMarkCNModel cnNode cnNext mX head k inF).length = inF.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [refGraftMarkCNModel, ih]

lemma refGraftUnmarkCNModel_length (cnNode cnNext : List ℕ) (head k : ℕ) (inF : List ℕ) :
    (refGraftUnmarkCNModel cnNode cnNext head k inF).length = inF.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [refGraftUnmarkCNModel, ih]

lemma refGraftUnmarkCNModel_after_mark (cnNode cnNext : List ℕ) (mX head cnt : ℕ) (inF : List ℕ)
    (_hnode : ∀ k < cnt, cnNode.getD (refGraftChainAt cnNext head k) 0 < inF.length)
    (hinF1 : ∀ k < cnt, inF.getD (cnNode.getD (refGraftChainAt cnNext head k) 0) 0 = 1) :
    refGraftUnmarkCNModel cnNode cnNext head cnt (refGraftMarkCNModel cnNode cnNext mX head cnt inF) = inF := by
  have hget_mark : ∀ j ≤ cnt, ∀ x < inF.length,
      (refGraftMarkCNModel cnNode cnNext mX head j inF).getD x 0 =
        if ∃ k < j, cnNode.getD (refGraftChainAt cnNext head k) 0 = x then
          (refGraftMarkCNModel cnNode cnNext mX head j inF).getD x 0
        else inF.getD x 0 := by
    intro j hj
    induction j with
    | zero => intro x _; simp [refGraftMarkCNModel]
    | succ j ih =>
      intro x hx
      by_cases hex : ∃ k < j + 1, cnNode.getD (refGraftChainAt cnNext head k) 0 = x
      · rw [ite_eq_left_iff.mpr fun h => absurd hex h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hex]
        simp only [refGraftMarkCNModel]
        have hlen := refGraftMarkCNModel_length cnNode cnNext mX head j inF
        have hne : cnNode.getD (refGraftChainAt cnNext head j) 0 ≠ x :=
          fun heq => hex ⟨j, by wr_omega, heq⟩
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hx),
          List.getElem_set_ne hne, ← List.getD_eq_getElem _ _ (by wr_omega)]
        have ih' := ih (by wr_omega) x hx
        have hnot : ¬ ∃ k < j, cnNode.getD (refGraftChainAt cnNext head k) 0 = x :=
          fun ⟨k, hk, hkx⟩ => hex ⟨k, by wr_omega, hkx⟩
        rwa [ite_eq_right_iff.mpr fun h => absurd h hnot] at ih'
  have hget_unmark : ∀ j ≤ cnt, ∀ x < inF.length,
      (refGraftUnmarkCNModel cnNode cnNext head j (refGraftMarkCNModel cnNode cnNext mX head cnt inF)).getD x 0 =
        if ∃ k < j, cnNode.getD (refGraftChainAt cnNext head k) 0 = x then 1
        else (refGraftMarkCNModel cnNode cnNext mX head cnt inF).getD x 0 := by
    intro j hj
    induction j with
    | zero => intro x _; simp [refGraftUnmarkCNModel]
    | succ j ih =>
      intro x hx
      simp only [refGraftUnmarkCNModel]
      have hlen : (refGraftUnmarkCNModel cnNode cnNext head j (refGraftMarkCNModel cnNode cnNext mX head cnt inF)).length =
          inF.length := by rw [refGraftUnmarkCNModel_length, refGraftMarkCNModel_length]
      by_cases heq : cnNode.getD (refGraftChainAt cnNext head j) 0 = x
      · rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hx), List.getElem_set_self]
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨j, by wr_omega, heq⟩ h]
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hx),
          List.getElem_set_ne heq, ← List.getD_eq_getElem _ _ (by wr_omega), ih (by wr_omega) x hx]
        by_cases hex : ∃ k < j, cnNode.getD (refGraftChainAt cnNext head k) 0 = x
        · obtain ⟨k, hk, hkx⟩ := hex
          rw [ite_eq_left_iff.mpr fun h => absurd ⟨k, hk, hkx⟩ h,
            ite_eq_left_iff.mpr fun h => absurd ⟨k, by wr_omega, hkx⟩ h]
        · have hex' : ¬ ∃ k < j + 1, cnNode.getD (refGraftChainAt cnNext head k) 0 = x := by
            rintro ⟨k, hk, hkx⟩; by_cases hkj : k = j
            · subst hkj; exact heq hkx
            · exact hex ⟨k, by wr_omega, hkx⟩
          rw [ite_eq_right_iff.mpr fun h => absurd h hex,
            ite_eq_right_iff.mpr fun h => absurd h hex']
  apply List.ext_getElem
  · rw [refGraftUnmarkCNModel_length, refGraftMarkCNModel_length]
  · intro x hx1 hx2
    rw [← List.getD_eq_getElem _ 0 hx1, ← List.getD_eq_getElem _ 0 hx2, hget_unmark cnt le_rfl x hx2]
    by_cases hex : ∃ k < cnt, cnNode.getD (refGraftChainAt cnNext head k) 0 = x
    · rw [ite_eq_left_iff.mpr fun h => absurd hex h]
      obtain ⟨k, hk, hkx⟩ := hex; rw [← hkx, hinF1 k hk]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hex]
      have hm := hget_mark cnt le_rfl x hx2
      rwa [ite_eq_right_iff.mpr fun h => absurd h hex] at hm

wram_def refGraftMarkCompNodes (head, cnt, mX, pCnNode, pCnNext, pInF) {
  e := head
  step := 0
  while step < cnt {
    t := mem[pCnNode + e]
    mem[pInF + t] := mX + e + 2
    e := mem[pCnNext + e]
    step := step + 1
  }
  return 0
}

wram_def refGraftUnmarkCompNodes (head, cnt, pCnNode, pCnNext, pInF) {
  e := head
  step := 0
  while step < cnt {
    t := mem[pCnNode + e]
    mem[pInF + t] := 1
    e := mem[pCnNext + e]
    step := step + 1
  }
  return 0
}

structure RefGraftMarkCNIn where
  head : ℕ
  cnt : ℕ
  mX : ℕ
  cnNode : List ℕ
  cnNext : List ℕ
  inF0 : List ℕ

def refGraftMarkCNSpec (ws : ℕ) : Spec RefGraftMarkCNIn where
  pre := fun d args =>
    ⨆ (pCnNode : ℕ) (pCnNext : ℕ) (pInF : ℕ),
      ⌜args = [d.head, d.cnt, d.mX, pCnNode, pCnNext, pInF] ∧
        d.cnNext.length = d.cnNode.length ∧
        (∀ k < d.cnt, refGraftChainAt d.cnNext d.head k < d.cnNode.length ∧
          d.cnNode.getD (refGraftChainAt d.cnNext d.head k) 0 < d.inF0.length) ∧
        d.mX + d.cnNode.length + d.inF0.length + d.cnt + 64 < 2 ^ ws⌝ *
      Assn.list pCnNode d.cnNode * Assn.list pCnNext d.cnNext * Assn.list pInF d.inF0
  post := fun d args o =>
    ⨆ (pCnNode : ℕ) (pCnNext : ℕ) (pInF : ℕ),
      ⌜args = [d.head, d.cnt, d.mX, pCnNode, pCnNext, pInF] ∧ o = 0⌝ *
      Assn.list pCnNode d.cnNode * Assn.list pCnNext d.cnNext *
      Assn.list pInF (refGraftMarkCNModel d.cnNode d.cnNext d.mX d.head d.cnt d.inF0)

private irreducible_def RefGraftMarkCNInv (d : RefGraftMarkCNIn)
    (step e : ℕ) (inFCur : List ℕ) : Prop :=
  step ≤ d.cnt ∧ e = refGraftChainAt d.cnNext d.head step ∧
  inFCur = refGraftMarkCNModel d.cnNode d.cnNext d.mX d.head step d.inF0

set_option maxHeartbeats 500000 in
theorem refGraftMarkCompNodes_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftMarkCompNodes) :
    Meets ws prog f ((refGraftMarkCNSpec ws).withCost fun d _ => 55 * d.cnt + 30) := by
  sep_enter d with hnxL hchain hws
  sep_words
  have hpNode_end : 0 < d.cnNode.length → pCnNode + d.cnNode.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  have hpNext_end : 0 < d.cnNext.length → pCnNext + d.cnNext.length ≤ 2 ^ ws := fun h =>
    hwords_2 (List.ne_nil_of_length_pos h)
  have hpF_end : 0 < d.inF0.length → pInF + d.inF0.length ≤ 2 ^ ws := fun h =>
    hwords_3 (List.ne_nil_of_length_pos h)
  sep_step -- e := head
  sep_step -- step := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ =>
    (⟨[d.head, d.cnt, d.mX, pCnNode, pCnNext, pInF, st.2.1, st.1, st.2.2.2],
      RefGraftMarkCNInv d st.1 st.2.1 st.2.2.1,
      55 * (d.cnt - st.1) + 12,
      [Assn.list pCnNode d.cnNode, Assn.list pCnNext d.cnNext, Assn.list pInF st.2.2.1]⟩ : SInv))
    (fun st => d.cnt - st.1)
    from (0, d.head, d.inF0, 0)
    with ⟨step, e, inFCur, t0⟩
  · rw [RefGraftMarkCNInv_def] at hinv
    rcases hinv with ⟨hs_le, he_eq, hinF_eq⟩
    have hs_lt : step < d.cnt := by wr_omega
    obtain ⟨he_lt, ht_lt⟩ := hchain step hs_lt
    rw [← he_eq] at he_lt ht_lt
    have hinF_len : inFCur.length = d.inF0.length := by rw [hinF_eq, refGraftMarkCNModel_length]
    wr_set tVal := d.cnNode[e]'he_lt
    have ht_get : d.cnNode.getD e 0 = tVal := List.getD_eq_getElem _ _ he_lt
    rw [ht_get] at ht_lt
    wr_set eNxt := d.cnNext[e]'(by wr_omega)
    have heNxt_get : d.cnNext.getD e 0 = eNxt := List.getD_eq_getElem _ _ (by wr_omega)
    have hpNode_e : pCnNode + e < 2 ^ ws := by have := hpNode_end (by wr_omega); wr_omega
    have hpNext_e : pCnNext + e < 2 ^ ws := by have := hpNext_end (by wr_omega); wr_omega
    have hpF_t : pInF + tVal < 2 ^ ws := by have := hpF_end (by wr_omega); wr_omega
    sep_step -- t := mem[pCnNode + e]
    have ht1 : t = tVal := ht; subst ht1
    sep_step -- mem[pInF + t] := mX + e + 2
    sep_step -- e := mem[pCnNext + e]
    have hinv' : RefGraftMarkCNInv d (step + 1) eNxt (inFCur.set tVal (d.mX + e + 2)) := by
      rw [RefGraftMarkCNInv_def]; dsimp only [refGraftChainAt, refGraftMarkCNModel]
      rw [← he_eq, heNxt_get, ht_get, ← hinF_eq]
      exact ⟨by wr_omega, rfl, rfl⟩
    sep_step -- step := step + 1
  · rw [RefGraftMarkCNInv_def] at hinv
    rcases hinv with ⟨hs_le, _, hinF_eq⟩
    have hs_eq : step = d.cnt := by wr_omega
    subst hs_eq; subst hinF_eq
    sep_step -- return 0
  · rw [RefGraftMarkCNInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

structure RefGraftUnmarkCNIn where
  head : ℕ
  cnt : ℕ
  cnNode : List ℕ
  cnNext : List ℕ
  inF0 : List ℕ

def refGraftUnmarkCNSpec (ws : ℕ) : Spec RefGraftUnmarkCNIn where
  pre := fun d args =>
    ⨆ (pCnNode : ℕ) (pCnNext : ℕ) (pInF : ℕ),
      ⌜args = [d.head, d.cnt, pCnNode, pCnNext, pInF] ∧
        d.cnNext.length = d.cnNode.length ∧
        (∀ k < d.cnt, refGraftChainAt d.cnNext d.head k < d.cnNode.length ∧
          d.cnNode.getD (refGraftChainAt d.cnNext d.head k) 0 < d.inF0.length) ∧
        d.cnNode.length + d.inF0.length + d.cnt + 64 < 2 ^ ws⌝ *
      Assn.list pCnNode d.cnNode * Assn.list pCnNext d.cnNext * Assn.list pInF d.inF0
  post := fun d args o =>
    ⨆ (pCnNode : ℕ) (pCnNext : ℕ) (pInF : ℕ),
      ⌜args = [d.head, d.cnt, pCnNode, pCnNext, pInF] ∧ o = 0⌝ *
      Assn.list pCnNode d.cnNode * Assn.list pCnNext d.cnNext *
      Assn.list pInF (refGraftUnmarkCNModel d.cnNode d.cnNext d.head d.cnt d.inF0)

private irreducible_def RefGraftUnmarkCNInv (d : RefGraftUnmarkCNIn)
    (step e : ℕ) (inFCur : List ℕ) : Prop :=
  step ≤ d.cnt ∧ e = refGraftChainAt d.cnNext d.head step ∧
  inFCur = refGraftUnmarkCNModel d.cnNode d.cnNext d.head step d.inF0

set_option maxHeartbeats 500000 in
theorem refGraftUnmarkCompNodes_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftUnmarkCompNodes) :
    Meets ws prog f ((refGraftUnmarkCNSpec ws).withCost fun d _ => 50 * d.cnt + 30) := by
  sep_enter d with hnxL hchain hws
  sep_words
  have hpNode_end : 0 < d.cnNode.length → pCnNode + d.cnNode.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  have hpNext_end : 0 < d.cnNext.length → pCnNext + d.cnNext.length ≤ 2 ^ ws := fun h =>
    hwords_2 (List.ne_nil_of_length_pos h)
  have hpF_end : 0 < d.inF0.length → pInF + d.inF0.length ≤ 2 ^ ws := fun h =>
    hwords_3 (List.ne_nil_of_length_pos h)
  sep_step -- e := head
  sep_step -- step := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ =>
    (⟨[d.head, d.cnt, pCnNode, pCnNext, pInF, st.2.1, st.1, st.2.2.2],
      RefGraftUnmarkCNInv d st.1 st.2.1 st.2.2.1,
      50 * (d.cnt - st.1) + 12,
      [Assn.list pCnNode d.cnNode, Assn.list pCnNext d.cnNext, Assn.list pInF st.2.2.1]⟩ : SInv))
    (fun st => d.cnt - st.1)
    from (0, d.head, d.inF0, 0)
    with ⟨step, e, inFCur, t0⟩
  · rw [RefGraftUnmarkCNInv_def] at hinv
    rcases hinv with ⟨hs_le, he_eq, hinF_eq⟩
    have hs_lt : step < d.cnt := by wr_omega
    obtain ⟨he_lt, ht_lt⟩ := hchain step hs_lt
    rw [← he_eq] at he_lt ht_lt
    have hinF_len : inFCur.length = d.inF0.length := by rw [hinF_eq, refGraftUnmarkCNModel_length]
    wr_set tVal := d.cnNode[e]'he_lt
    have ht_get : d.cnNode.getD e 0 = tVal := List.getD_eq_getElem _ _ he_lt
    rw [ht_get] at ht_lt
    wr_set eNxt := d.cnNext[e]'(by wr_omega)
    have heNxt_get : d.cnNext.getD e 0 = eNxt := List.getD_eq_getElem _ _ (by wr_omega)
    have hpNode_e : pCnNode + e < 2 ^ ws := by have := hpNode_end (by wr_omega); wr_omega
    have hpNext_e : pCnNext + e < 2 ^ ws := by have := hpNext_end (by wr_omega); wr_omega
    have hpF_t : pInF + tVal < 2 ^ ws := by have := hpF_end (by wr_omega); wr_omega
    sep_step -- t := mem[pCnNode + e]
    have ht1 : t = tVal := ht; subst ht1
    sep_step -- mem[pInF + t] := 1
    sep_step -- e := mem[pCnNext + e]
    have hinv' : RefGraftUnmarkCNInv d (step + 1) eNxt (inFCur.set tVal 1) := by
      rw [RefGraftUnmarkCNInv_def]; dsimp only [refGraftChainAt, refGraftUnmarkCNModel]
      rw [← he_eq, heNxt_get, ht_get, ← hinF_eq]
      exact ⟨by wr_omega, rfl, rfl⟩
    sep_step -- step := step + 1
  · rw [RefGraftUnmarkCNInv_def] at hinv
    rcases hinv with ⟨hs_le, _, hinF_eq⟩
    have hs_eq : step = d.cnt := by wr_omega
    subst hs_eq; subst hinF_eq
    sep_step -- return 0
  · rw [RefGraftUnmarkCNInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

end RefGraftMarkUnmark

/-! ## Section 3: Processing One Child (`refGraftProcessChild`) -/

section RefGraftProcessChild

/-- Pure helper: attaches `child` to `par` in `(parL, leftL, rightL)`. -/
def refGraftAttachModel (cap par child : ℕ) (parL leftL rightL : List ℕ) :
    List ℕ × List ℕ × List ℕ :=
  let leftL' := if leftL.getD par cap = cap then leftL.set par child else leftL
  let rightL' := if leftL.getD par cap = cap then rightL else rightL.set par child
  (parL.set child par, leftL', rightL')

/-- Pure model of `refGraftProcessChild`: handles one tree child `ch` of `t`, returning
`(xLen', locPar', locLeft', locRight', xBag')`. -/
def refGraftProcessChildModel (cap mX S_base localCap B numV ch cid u e xLen : ℕ)
    (inF inBlk compId locPar locLeft locRight xBagLen xBag : List ℕ) :
    ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  if ch < cap then
    let fVal := inF.getD ch 0
    if 1 < fVal then
      let chU := fVal - 2
      let chE := chU - mX
      let att := refGraftAttachModel localCap u chU locPar locLeft locRight
      let chXLen := xBagLen.getD chE 0
      let mg := refGraftMergeRowModel (flatRow xBag B chE) chXLen xLen (flatRow xBag B e)
      (mg.1, att.1, att.2.1, att.2.2, flatSetRow xBag B e mg.2)
    else
      let bVal := inBlk.getD ch 0
      if 0 < bVal then
        if compId.getD (numV + (bVal - 1)) 0 = cid then
          let att := refGraftAttachModel localCap u (S_base + (bVal - 1)) locPar locLeft locRight
          (xLen, att.1, att.2.1, att.2.2, xBag)
        else (xLen, locPar, locLeft, locRight, xBag)
      else (xLen, locPar, locLeft, locRight, xBag)
  else (xLen, locPar, locLeft, locRight, xBag)

wram_def refGraftProcessChild (attachP mergeP : ℕ)
    (ch, cid, u, e, xLen, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pXBagLen, pXBag) {
  cap := mem[pCtx + 0]
  resLen := xLen
  if ch < cap {
    fVal := mem[pInF + ch]
    if 1 < fVal {
      mX := mem[pCtx + 1]
      localCap := mem[pCtx + 3]
      B := mem[pCtx + 4]
      chU := fVal - 2
      chE := chU - mX
      _r := attachP(pLocPar, pLocLeft, pLocRight, localCap, u, chU)
      chXLen := mem[pXBagLen + chE]
      chOff := chE * B
      eOff := e * B
      resLen := mergeP(pXBag + chOff, chXLen, pXBag + eOff, xLen)
    } else {
      pInBlk := mem[pCtx + 12]
      bVal := mem[pInBlk + ch]
      if 0 < bVal {
        numV := mem[pCtx + 5]
        pCompId := mem[pCtx + 14]
        cVal := mem[pCompId + (numV + (bVal - 1))]
        if cVal == cid {
          S_base := mem[pCtx + 2]
          localCap := mem[pCtx + 3]
          _r := attachP(pLocPar, pLocLeft, pLocRight, localCap, u, S_base + (bVal - 1))
        }
      }
    }
  }
  return resLen
}

structure RefGraftProcessChildIn where
  ctx : RefGraftCompCtx
  maxNodes : ℕ
  ch : ℕ
  cid : ℕ
  u : ℕ
  e : ℕ
  xLen : ℕ
  inF : List ℕ
  inBlk : List ℕ
  compId : List ℕ
  locPar : List ℕ
  locLeft : List ℕ
  locRight : List ℕ
  xBagLen : List ℕ
  xBag : List ℕ

def refGraftProcessChildSpec (ws : ℕ) : Spec RefGraftProcessChildIn where
  pre := fun d args =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pXBagLen : ℕ) (pXBag : ℕ),
      ⌜args = [d.ch, d.cid, d.u, d.e, d.xLen, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pXBagLen, pXBag] ∧
        d.inF.length = d.ctx.cap ∧ d.inBlk.length = d.ctx.cap ∧
        d.locPar.length = d.ctx.localCap ∧ d.locLeft.length = d.ctx.localCap ∧ d.locRight.length = d.ctx.localCap ∧
        d.xBagLen.length = d.maxNodes ∧ d.xBag.length = d.maxNodes * d.ctx.B ∧
        d.u < d.ctx.localCap ∧ d.e < d.maxNodes ∧ d.xLen ≤ d.ctx.B ∧
        ((flatRow d.xBag d.ctx.B d.e).take d.xLen).Pairwise (· < ·) ∧
        (flatRow d.xBag d.ctx.B d.e).drop d.xLen = List.replicate (d.ctx.B - d.xLen) 0 ∧
        (d.ch < d.ctx.cap → 1 < d.inF.getD d.ch 0 →
          let chU := d.inF.getD d.ch 0 - 2
          let chE := chU - d.ctx.mX
          d.ctx.mX ≤ chU ∧ chU < d.ctx.localCap ∧ chE < d.maxNodes ∧ chE ≠ d.e ∧
          d.xBagLen.getD chE 0 ≤ d.ctx.B ∧
          (((flatRow d.xBag d.ctx.B d.e).take d.xLen).toFinset ∪
            ((flatRow d.xBag d.ctx.B chE).take (d.xBagLen.getD chE 0)).toFinset).card ≤ d.ctx.B) ∧
        (d.ch < d.ctx.cap → ¬ (1 < d.inF.getD d.ch 0) → 0 < d.inBlk.getD d.ch 0 →
          d.ctx.numV + (d.inBlk.getD d.ch 0 - 1) < d.compId.length ∧
          d.ctx.S_base + (d.inBlk.getD d.ch 0 - 1) < d.ctx.localCap) ∧
        d.ctx.localCap + d.maxNodes * d.ctx.B + d.ctx.B + 64 < 2 ^ ws⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list pInF d.inF *
      Assn.list d.ctx.pInBlk d.inBlk * Assn.list d.ctx.pCompId d.compId *
      Assn.list pLocPar d.locPar * Assn.list pLocLeft d.locLeft * Assn.list pLocRight d.locRight *
      Assn.list pXBagLen d.xBagLen * Assn.list pXBag d.xBag
  post := fun d args outLen =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pXBagLen : ℕ) (pXBag : ℕ),
      let r := refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.ch d.cid d.u d.e d.xLen d.inF d.inBlk d.compId d.locPar d.locLeft d.locRight d.xBagLen d.xBag
      ⌜args = [d.ch, d.cid, d.u, d.e, d.xLen, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pXBagLen, pXBag] ∧
        outLen = r.1⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list pInF d.inF *
      Assn.list d.ctx.pInBlk d.inBlk * Assn.list d.ctx.pCompId d.compId *
      Assn.list pLocPar r.2.1 * Assn.list pLocLeft r.2.2.1 * Assn.list pLocRight r.2.2.2.1 *
      Assn.list pXBagLen d.xBagLen * Assn.list pXBag r.2.2.2.2

set_option maxHeartbeats 1200000 in
theorem refGraftProcessChild_meets {ws : ℕ} {prog : Program} {f attachP mergeP : ℕ}
    (hp : prog.procs[f]? = some (refGraftProcessChild attachP mergeP))
    (hatt : Meets ws prog attachP ((refAttachChildSpec ws).withCost fun _ _ => 40))
    (hmg : Meets ws prog mergeP ((refGraftMergeRowSpec ws).withCost fun d _ =>
      d.srcLen * (110 * d.dstRow0.length + 190) + 30)) :
    Meets ws prog f ((refGraftProcessChildSpec ws).withCost fun d _ =>
      110 * (d.ctx.B * d.ctx.B) + 190 * d.ctx.B + 180) := by
  sep_enter d with hFL hBL hPL hLL hRL hXL hXF hu_lt he_lt hxLen_le hsort hpad hbranchF hbranchB hws
  sep_words
  have hctxL : d.ctx.toList.length = 24 := RefGraftCompCtx.toList_length d.ctx
  have hpCtx_end : pCtx + 24 ≤ 2 ^ ws := hwords (by simp [RefGraftCompCtx.toList])
  have hpF_end : 0 < d.ctx.cap → pInF + d.ctx.cap ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBlk_end : 0 < d.ctx.cap → d.ctx.pInBlk + d.ctx.cap ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpC_end : 0 < d.compId.length → d.ctx.pCompId + d.compId.length ≤ 2 ^ ws := fun h =>
    hwords_4 (List.ne_nil_of_length_pos h)
  have hpXL_end : 0 < d.maxNodes → pXBagLen + d.maxNodes ≤ 2 ^ ws := fun h => by
    have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpXF_end : 0 < d.maxNodes * d.ctx.B → pXBag + d.maxNodes * d.ctx.B ≤ 2 ^ ws := fun h => by
    have := hwords_9 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- cap := mem[pCtx + 0]
  have hcap1 : cap = d.ctx.cap := hcap; subst hcap1
  sep_step -- resLen := xLen
  sep_step -- if ch < cap
  · have hch_lt : d.ch < d.ctx.cap := hcond
    have hpF_ch : pInF + d.ch < 2 ^ ws := by have := hpF_end (by wr_omega); wr_omega
    wr_set fVal := d.inF[d.ch]'(by wr_omega)
    have hf_get : d.inF.getD d.ch 0 = fVal := List.getD_eq_getElem _ _ (by wr_omega)
    sep_step -- seq_assoc
    sep_step -- fVal := mem[pInF + ch]
    have hf1 : fVal_1 = fVal := hfVal_1; subst hf1
    sep_step -- if 1 < fVal
    · have hf_gt : 1 < d.inF.getD d.ch 0 := by rw [hf_get]; exact hcond_1
      obtain ⟨hmX_le, hchU_lt, hchE_lt, hchE_ne, hchXL_le, hcard_mg⟩ := hbranchF hch_lt hf_gt
      rw [hf_get] at hmX_le hchU_lt hchE_lt hchE_ne hchXL_le hcard_mg
      wr_set chUVal := fVal - 2
      wr_set chEVal := chUVal - d.ctx.mX
      wr_set chXLVal := d.xBagLen[chEVal]'(by wr_omega)
      have hchXL_get : d.xBagLen.getD chEVal 0 = chXLVal := List.getD_eq_getElem _ _ (by wr_omega)
      rw [hchXL_get] at hchXL_le hcard_mg
      have hpXL_c : pXBagLen + chEVal < 2 ^ ws := by have := hpXL_end (by wr_omega); wr_omega
      have hchOff_le : chEVal * d.ctx.B ≤ d.maxNodes * d.ctx.B := Nat.mul_le_mul_right d.ctx.B (le_of_lt hchE_lt)
      have heOff_le : d.e * d.ctx.B ≤ d.maxNodes * d.ctx.B := Nat.mul_le_mul_right d.ctx.B (le_of_lt he_lt)
      have hpX_ch : pXBag + chEVal * d.ctx.B < 2 ^ ws := by
        by_cases hB0 : d.ctx.B = 0
        · rw [hB0]; simp; assumption
        · have := hpXF_end (Nat.mul_pos (by wr_omega) (by wr_omega))
          have h1 : (chEVal + 1) * d.ctx.B ≤ d.maxNodes * d.ctx.B := Nat.mul_le_mul_right d.ctx.B hchE_lt
          have h2 : chEVal * d.ctx.B + d.ctx.B = (chEVal + 1) * d.ctx.B := by ring
          wr_omega
      have hpX_e : pXBag + d.e * d.ctx.B < 2 ^ ws := by
        by_cases hB0 : d.ctx.B = 0
        · rw [hB0]; simp; assumption
        · have := hpXF_end (Nat.mul_pos (by wr_omega) (by wr_omega))
          have h1 : (d.e + 1) * d.ctx.B ≤ d.maxNodes * d.ctx.B := Nat.mul_le_mul_right d.ctx.B he_lt
          have h2 : d.e * d.ctx.B + d.ctx.B = (d.e + 1) * d.ctx.B := by ring
          wr_omega
      have hrowE_len : (flatRow d.xBag d.ctx.B d.e).length = d.ctx.B := flatRow_length hXF he_lt
      have hrowC_len : (flatRow d.xBag d.ctx.B chEVal).length = d.ctx.B := flatRow_length hXF hchE_lt
      obtain ⟨F, hsplit, hset⟩ := refGraft_exists_frame_flat_two_set pXBag hXF he_lt hchE_lt hchE_ne.symm
      have hmg_props := refGraftMergeRowModel_props (flatRow d.xBag d.ctx.B chEVal) chXLVal d.xLen d.ctx.B
        (flatRow d.xBag d.ctx.B d.e) (by wr_omega) hrowE_len hxLen_le hsort hpad hcard_mg chXLVal le_rfl
      have hws_mg : (flatRow d.xBag d.ctx.B chEVal).length + (flatRow d.xBag d.ctx.B d.e).length + 64 < 2 ^ ws := by
        rw [hrowC_len, hrowE_len]
        have : d.ctx.B ≤ d.maxNodes * d.ctx.B := Nat.le_mul_of_pos_left _ (by wr_omega)
        wr_omega
      have hpad_mg : (flatRow d.xBag d.ctx.B d.e).drop d.xLen =
          List.replicate ((flatRow d.xBag d.ctx.B d.e).length - d.xLen) 0 := by
        rw [hrowE_len]; exact hpad
      sep_step -- seq_assoc
      sep_step -- mX := mem[pCtx + 1]
      have hmX1 : mX = d.ctx.mX := hmX; subst hmX1
      sep_step -- seq_assoc
      sep_step -- localCap := mem[pCtx + 3]
      have hlc1 : localCap = d.ctx.localCap := hlocalCap; subst hlc1
      sep_step -- seq_assoc
      sep_step -- B := mem[pCtx + 4]
      have hB1 : B = d.ctx.B := hB; subst hB1
      sep_step -- seq_assoc
      sep_step -- chU := fVal - 2
      sep_step -- seq_assoc
      sep_step -- chE := chU - mX
      have hchE1 : chE = chEVal := hchE; subst hchE1
      sep_step -- seq_assoc
      sep_step from ((d.ctx.localCap, d.u, chUVal, d.locPar, d.locLeft, d.locRight))
      sep_step -- seq_assoc
      sep_step -- chXLen := mem[pXBagLen + chE]
      have hchXL1 : chXLen = chXLVal := hchXLen; subst hchXL1
      sep_step -- seq_assoc
      sep_step -- chOff := chE * B
      have hchOff1 : chOff = chEVal * d.ctx.B := hchOff; subst hchOff1
      sep_step -- seq_assoc
      sep_step -- eOff := e * B
      have heOff1 : eOff = d.e * d.ctx.B := heOff; subst heOff1
      sep_apply hsplit
      sep_step from (RefGraftMergeRowIn.mk chXLVal d.xLen (flatRow d.xBag d.ctx.B chEVal) (flatRow d.xBag d.ctx.B d.e))
      sep_apply (hset _ hmg_props.1).symm
      have hmod : refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
          d.ch d.cid d.u d.e d.xLen d.inF d.inBlk d.compId d.locPar d.locLeft d.locRight d.xBagLen d.xBag =
          let att := refGraftAttachModel d.ctx.localCap d.u chUVal d.locPar d.locLeft d.locRight
          let mg := refGraftMergeRowModel (flatRow d.xBag d.ctx.B chEVal) chXLVal d.xLen (flatRow d.xBag d.ctx.B d.e)
          (mg.1, att.1, att.2.1, att.2.2, flatSetRow d.xBag d.ctx.B d.e mg.2) := by
        unfold refGraftProcessChildModel
        rw [ite_eq_left_iff.mpr fun h => absurd hch_lt h, hf_get,
          ite_eq_left_iff.mpr fun h => absurd hcond_1 h]
        dsimp only; rw [hchXL_get]
      rw [hmod]
      sep_step -- return resLen
      · rw [hrowE_len]
        have h1 : chXLVal * (110 * d.ctx.B + 190) ≤ d.ctx.B * (110 * d.ctx.B + 190) := Nat.mul_le_mul_right _ hchXL_le
        have h2 : d.ctx.B * (110 * d.ctx.B + 190) = 110 * (d.ctx.B * d.ctx.B) + 190 * d.ctx.B := by ring
        wr_omega
    · have hf_le : ¬ (1 < d.inF.getD d.ch 0) := by rw [hf_get]; wr_omega
      have hpBlk_ch : d.ctx.pInBlk + d.ch < 2 ^ ws := by have := hpBlk_end (by wr_omega); wr_omega
      wr_set bVal := d.inBlk[d.ch]'(by wr_omega)
      have hb_get : d.inBlk.getD d.ch 0 = bVal := List.getD_eq_getElem _ _ (by wr_omega)
      sep_step -- seq_assoc
      sep_step -- pInBlk := mem[pCtx + 12]
      have hpB1 : pInBlk = d.ctx.pInBlk := hpInBlk; subst hpB1
      sep_step -- seq_assoc
      sep_step -- bVal := mem[pInBlk + ch]
      have hb1 : bVal_1 = bVal := hbVal_1; subst hb1
      sep_step -- if 0 < bVal
      · have hb_pos : 0 < d.inBlk.getD d.ch 0 := by rw [hb_get]; exact hcond_2
        obtain ⟨hidx_lt, hsent_lt⟩ := hbranchB hch_lt hf_le hb_pos
        rw [hb_get] at hidx_lt hsent_lt
        have hpC_idx : d.ctx.pCompId + (d.ctx.numV + (bVal - 1)) < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
        wr_set cVal := d.compId[d.ctx.numV + (bVal - 1)]'hidx_lt
        have hc_get : d.compId.getD (d.ctx.numV + (bVal - 1)) 0 = cVal := List.getD_eq_getElem _ _ hidx_lt
        sep_step -- seq_assoc
        sep_step -- numV := mem[pCtx + 5]
        have hnv1 : numV = d.ctx.numV := hnumV; subst hnv1
        sep_step -- seq_assoc
        sep_step -- pCompId := mem[pCtx + 14]
        have hpC1 : pCompId = d.ctx.pCompId := hpCompId; subst hpC1
        sep_step -- seq_assoc
        sep_step -- cVal := mem[pCompId + (numV + (bVal - 1))]
        have hc1 : cVal_1 = cVal := hcVal_1; subst hc1
        sep_step -- if cVal == cid
        · sep_step -- seq_assoc
          sep_step -- S_base := mem[pCtx + 2]
          have hsb1 : S_base = d.ctx.S_base := hS_base; subst hsb1
          sep_step -- seq_assoc
          sep_step -- localCap := mem[pCtx + 3]
          have hlc1 : localCap = d.ctx.localCap := hlocalCap; subst hlc1
          sep_step from ((d.ctx.localCap, d.u, d.ctx.S_base + (bVal - 1), d.locPar, d.locLeft, d.locRight))
          have hmod : refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
              d.ch d.cid d.u d.e d.xLen d.inF d.inBlk d.compId d.locPar d.locLeft d.locRight d.xBagLen d.xBag =
              let att := refGraftAttachModel d.ctx.localCap d.u (d.ctx.S_base + (bVal - 1)) d.locPar d.locLeft d.locRight
              (d.xLen, att.1, att.2.1, att.2.2, d.xBag) := by
            unfold refGraftProcessChildModel
            rw [ite_eq_left_iff.mpr fun h => absurd hch_lt h, hf_get,
              ite_eq_right_iff.mpr fun h => by wr_omega, hb_get,
              ite_eq_left_iff.mpr fun h => absurd hcond_2 h, hc_get,
              ite_eq_left_iff.mpr fun h => absurd hcond_3 h]
          rw [hmod]
          sep_step -- return resLen
        · sep_step -- skip
          have hmod : refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
              d.ch d.cid d.u d.e d.xLen d.inF d.inBlk d.compId d.locPar d.locLeft d.locRight d.xBagLen d.xBag =
              (d.xLen, d.locPar, d.locLeft, d.locRight, d.xBag) := by
            unfold refGraftProcessChildModel
            rw [ite_eq_left_iff.mpr fun h => absurd hch_lt h, hf_get,
              ite_eq_right_iff.mpr fun h => by wr_omega, hb_get,
              ite_eq_left_iff.mpr fun h => absurd hcond_2 h, hc_get,
              ite_eq_right_iff.mpr fun h => absurd h hcond_3]
          rw [hmod]
          sep_step -- return resLen
      · sep_step -- skip
        have hmod : refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
            d.ch d.cid d.u d.e d.xLen d.inF d.inBlk d.compId d.locPar d.locLeft d.locRight d.xBagLen d.xBag =
            (d.xLen, d.locPar, d.locLeft, d.locRight, d.xBag) := by
          unfold refGraftProcessChildModel
          rw [ite_eq_left_iff.mpr fun h => absurd hch_lt h, hf_get,
            ite_eq_right_iff.mpr fun h => by wr_omega, hb_get,
            ite_eq_right_iff.mpr fun h => by wr_omega]
        rw [hmod]
        sep_step -- return resLen
  · sep_step -- skip
    have hmod : refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.ch d.cid d.u d.e d.xLen d.inF d.inBlk d.compId d.locPar d.locLeft d.locRight d.xBagLen d.xBag =
        (d.xLen, d.locPar, d.locLeft, d.locRight, d.xBag) := by
      unfold refGraftProcessChildModel
      rw [ite_eq_right_iff.mpr fun h => by wr_omega]
    rw [hmod]
    sep_step -- return resLen

end RefGraftProcessChild

/-! ## Section 4: Building One Node (`refGraftBuildOneCompNode`) & One Tree (`refGraftBuildOneCompTree`) -/

section RefGraftBuildCompNode

/-- Pure model for building one component-tree node `u = mX + e` corresponding to `t = cnNode[e]`. -/
def refGraftBuildOneNodeModel (cap mX S_base localCap B numV e cid : ℕ)
    (cnNode leftL rightL bagLen bagFlat inX inF inBlk mapV compId ifaceLen ifaceFlat : List ℕ)
    (st : RefGraftLocState) : RefGraftLocState :=
  let t := cnNode.getD e 0
  let u := mX + e
  let bLen := bagLen.getD t 0
  let iLen := ifaceLen.getD cid 0
  let bagRow := flatRow bagFlat B t
  let ifaceRow := flatRow ifaceFlat B cid
  let r0 := refGraftInterRowModel bagRow ifaceRow iLen bLen 0 (flatRow st.2.2.2.2.2.2 B e)
  let xBag0 := flatSetRow st.2.2.2.2.2.2 B e r0.2
  let r1 := refGraftProcessChildModel cap mX S_base localCap B numV (leftL.getD t cap) cid u e r0.1
    inF inBlk compId st.1 st.2.1 st.2.2.1 st.2.2.2.2.2.1 xBag0
  let r2 := refGraftProcessChildModel cap mX S_base localCap B numV (rightL.getD t cap) cid u e r1.1
    inF inBlk compId r1.2.1 r1.2.2.1 r1.2.2.2.1 st.2.2.2.2.2.1 r1.2.2.2.2
  let xBagLen' := st.2.2.2.2.2.1.set e r2.1
  let xBag' := r2.2.2.2.2
  let m1 := refGraftMergeRowModel (flatRow xBag' B e) r2.1 0 (flatRow st.2.2.2.2.1 B u)
  let m2 := refGraftFilterCompRowModel bagRow inX mapV compId cid bLen m1.1 m1.2
  let locBL' := st.2.2.2.1.set u m2.1
  let locBag' := flatSetRow st.2.2.2.2.1 B u m2.2
  (r2.2.1, r2.2.2.1, r2.2.2.2.1, locBL', locBag', xBagLen', xBag')

/-- Structural preconditions for `refGraftBuildOneCompNode` at entry `e`, component `cid`. -/
def RefGraftOneNodeValid (cap mX S_base localCap B numV maxNodes numComps e cid : ℕ)
    (cnNode leftL rightL bagLen bagFlat inX inF inBlk mapV compId ifaceLen ifaceFlat : List ℕ)
    (st : RefGraftLocState) : Prop :=
  let t := cnNode.getD e 0
  let u := mX + e
  let bLen := bagLen.getD t 0
  let iLen := ifaceLen.getD cid 0
  let bagRow := flatRow bagFlat B t
  let ifaceRow := flatRow ifaceFlat B cid
  e < maxNodes ∧ u < localCap ∧ t < cap ∧ cid < numComps ∧
  bLen ≤ B ∧ iLen ≤ B ∧
  st.1.length = localCap ∧ st.2.1.length = localCap ∧ st.2.2.1.length = localCap ∧
  st.2.2.2.1.length = localCap ∧ st.2.2.2.2.1.length = localCap * B ∧
  st.2.2.2.2.2.1.length = maxNodes ∧ st.2.2.2.2.2.2.length = maxNodes * B ∧
  flatRow st.2.2.2.2.2.2 B e = List.replicate B 0 ∧
  flatRow st.2.2.2.2.1 B u = List.replicate B 0 ∧
  (∀ j < bLen,
    let v := bagRow.getD j 0
    v < inX.length ∧ (inX.getD v 0 = 0 → 1 ≤ mapV.getD v 0 ∧ mapV.getD v 0 - 1 < compId.length)) ∧
  (refGraftInterSet bagRow ifaceRow bLen iLen).card ≤ B ∧
  (∀ ch ∈ [leftL.getD t cap, rightL.getD t cap],
    (ch < cap → 1 < inF.getD ch 0 →
      let chU := inF.getD ch 0 - 2
      let chE := chU - mX
      mX ≤ chU ∧ chU < localCap ∧ chE < maxNodes ∧ chE ≠ e ∧
      st.2.2.2.2.2.1.getD chE 0 ≤ B) ∧
    (ch < cap → ¬ (1 < inF.getD ch 0) → 0 < inBlk.getD ch 0 →
      numV + (inBlk.getD ch 0 - 1) < compId.length ∧ S_base + (inBlk.getD ch 0 - 1) < localCap)) ∧
  -- Union of XBag(e) and `(bag t ∩ C)` fits in `B`:
  let S_X :=
    refGraftInterSet bagRow ifaceRow bLen iLen ∪
    (if leftL.getD t cap < cap ∧ 1 < inF.getD (leftL.getD t cap) 0 then
       let chE := (inF.getD (leftL.getD t cap) 0 - 2) - mX
       ((flatRow st.2.2.2.2.2.2 B chE).take (st.2.2.2.2.2.1.getD chE 0)).toFinset
     else ∅) ∪
    (if rightL.getD t cap < cap ∧ 1 < inF.getD (rightL.getD t cap) 0 then
       let chE := (inF.getD (rightL.getD t cap) 0 - 2) - mX
       ((flatRow st.2.2.2.2.2.2 B chE).take (st.2.2.2.2.2.1.getD chE 0)).toFinset
     else ∅)
  (S_X ∪ refGraftFilterCompSet bagRow inX mapV compId bLen cid).card ≤ B

/-- First half of one-node build: computes `xBag[e]` (intersection with interface + child `xBag`s),
links child pointers into `locPar/locLeft/locRight`, stores `xBagLen[e]`, and returns `xLen`. -/
wram_def refGraftBuildNodeXBag (interP procChildP : ℕ)
    (e, cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pXBagLen, pXBag) {
  mX := mem[pCtx + 1]
  B := mem[pCtx + 4]
  pCnNode := mem[pCtx + 15]
  t := mem[pCnNode + e]
  u := mX + e
  pBagLen := mem[pCtx + 8]
  bLen := mem[pBagLen + t]
  pBag := mem[pCtx + 9]
  pIfaceLen := mem[pCtx + 22]
  iLen := mem[pIfaceLen + cid]
  pIface := mem[pCtx + 23]
  tOff := t * B
  cOff := cid * B
  eOff := e * B
  xLen := interP(pBag + tOff, bLen, pIface + cOff, iLen, pXBag + eOff, 0)
  pLeft := mem[pCtx + 6]
  chL := mem[pLeft + t]
  xLen := procChildP(chL, cid, u, e, xLen, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pXBagLen, pXBag)
  pRight := mem[pCtx + 7]
  chR := mem[pRight + t]
  xLen := procChildP(chR, cid, u, e, xLen, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pXBagLen, pXBag)
  mem[pXBagLen + e] := xLen
  return xLen
}

/-- Second half of one-node build: merges `xBag[e]` and `bag[t] ∩ C_cid` into `locBag[u]` and stores `locBL[u]`. -/
wram_def refGraftBuildNodeBag (mergeP filterP : ℕ)
    (e, cid, xLen, pCtx, pLocBL, pLocBag, pXBag) {
  mX := mem[pCtx + 1]
  B := mem[pCtx + 4]
  pCnNode := mem[pCtx + 15]
  t := mem[pCnNode + e]
  u := mX + e
  pBagLen := mem[pCtx + 8]
  bLen := mem[pBagLen + t]
  pBag := mem[pCtx + 9]
  tOff := t * B
  eOff := e * B
  uOff := u * B
  uLen := mergeP(pXBag + eOff, xLen, pLocBag + uOff, 0)
  pInX := mem[pCtx + 11]
  pMapV := mem[pCtx + 13]
  pCompId := mem[pCtx + 14]
  uLen := filterP(pBag + tOff, bLen, pInX, pMapV, pCompId, cid, pLocBag + uOff, uLen)
  mem[pLocBL + u] := uLen
  return 0
}

wram_def refGraftBuildOneCompNode (xBagP bagP : ℕ)
    (e, cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag) {
  xLen := xBagP(e, cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pXBagLen, pXBag)
  _r := bagP(e, cid, xLen, pCtx, pLocBL, pLocBag, pXBag)
  return 0
}

structure RefGraftBuildOneNodeIn where
  ctx : RefGraftCompCtx
  maxNodes : ℕ
  numComps : ℕ
  e : ℕ
  cid : ℕ
  cnNode : List ℕ
  leftL : List ℕ
  rightL : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  inX : List ℕ
  inF : List ℕ
  inBlk : List ℕ
  mapV : List ℕ
  compId : List ℕ
  ifaceLen : List ℕ
  ifaceFlat : List ℕ
  st : RefGraftLocState

/-- Bundled read-only assertion for the 10 read-only arrays passed to `refGraftBuildOneCompNode`. -/
irreducible_def RefGraftNodeROAssn (ctx : RefGraftCompCtx)
    (leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat : List ℕ) : Assn :=
  Assn.list ctx.pLeft leftL * Assn.list ctx.pRight rightL *
  Assn.list ctx.pBagLen bagLen * Assn.list ctx.pBag bagFlat *
  Assn.list ctx.pInX inX * Assn.list ctx.pInBlk inBlk *
  Assn.list ctx.pMapV mapV * Assn.list ctx.pCompId compId *
  Assn.list ctx.pIfaceLen ifaceLen * Assn.list ctx.pIface ifaceFlat

/-- Bundled mutable assertion for the 7 local-tree + `xBag` arrays (`RefGraftLocState`). -/
irreducible_def RefGraftLocAssn (pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag : ℕ)
    (st : RefGraftLocState) : Assn :=
  Assn.list pLocPar st.1 * Assn.list pLocLeft st.2.1 * Assn.list pLocRight st.2.2.1 *
  Assn.list pLocBL st.2.2.2.1 * Assn.list pLocBag st.2.2.2.2.1 *
  Assn.list pXBagLen st.2.2.2.2.2.1 * Assn.list pXBag st.2.2.2.2.2.2

def refGraftBuildOneNodeSpec (ws : ℕ) : Spec RefGraftBuildOneNodeIn where
  pre := fun d args =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ),
      ⌜args = [d.e, d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag] ∧
        d.cnNode.length = d.maxNodes ∧ d.leftL.length = d.ctx.cap ∧ d.rightL.length = d.ctx.cap ∧
        d.bagLen.length = d.ctx.cap ∧ d.bagFlat.length = d.ctx.cap * d.ctx.B ∧
        d.inF.length = d.ctx.cap ∧ d.inBlk.length = d.ctx.cap ∧
        d.mapV.length = d.inX.length ∧
        d.ifaceLen.length = d.numComps ∧ d.ifaceFlat.length = d.numComps * d.ctx.B ∧
        RefGraftOneNodeValid d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
          d.maxNodes d.numComps d.e d.cid
          d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF d.inBlk d.mapV d.compId
          d.ifaceLen d.ifaceFlat d.st ∧
        d.ctx.cap * d.ctx.B + d.ctx.localCap * d.ctx.B + d.maxNodes * d.ctx.B +
          d.numComps * d.ctx.B + d.ctx.localCap + d.maxNodes + d.ctx.B + 64 < 2 ^ ws⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pCnNode d.cnNode * Assn.list pInF d.inF *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag d.st
  post := fun d args o =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ),
      let r := refGraftBuildOneNodeModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.st
      ⌜args = [d.e, d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag] ∧ o = 0⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pCnNode d.cnNode * Assn.list pInF d.inF *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag r

/-- Pure helper lemma proving all intermediate invariants for `refGraftBuildOneNodeModel`,
parameterized over opaque intermediate values to avoid `whnf` unfolding in the caller. -/
lemma refGraftBuildOneNodeModel_step_props (d : RefGraftBuildOneNodeIn)
    (hvalid : RefGraftOneNodeValid d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.maxNodes d.numComps d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF
      d.inBlk d.mapV d.compId d.ifaceLen d.ifaceFlat d.st)
    (hbfL : d.bagFlat.length = d.ctx.cap * d.ctx.B)
    (r0 : ℕ × List ℕ)
    (hr0_def : r0 = refGraftInterRowModel (flatRow d.bagFlat d.ctx.B (d.cnNode.getD d.e 0))
      (flatRow d.ifaceFlat d.ctx.B d.cid) (d.ifaceLen.getD d.cid 0)
      (d.bagLen.getD (d.cnNode.getD d.e 0) 0) 0 (flatRow d.st.2.2.2.2.2.2 d.ctx.B d.e))
    (xBag0 : List ℕ)
    (hxBag0_def : xBag0 = flatSetRow d.st.2.2.2.2.2.2 d.ctx.B d.e r0.2)
    (r1 : ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
    (hr1_def : r1 = refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      (d.leftL.getD (d.cnNode.getD d.e 0) d.ctx.cap) d.cid (d.ctx.mX + d.e) d.e r0.1 d.inF d.inBlk d.compId
      d.st.1 d.st.2.1 d.st.2.2.1 d.st.2.2.2.2.2.1 xBag0)
    (r2 : ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
    (hr2_def : r2 = refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      (d.rightL.getD (d.cnNode.getD d.e 0) d.ctx.cap) d.cid (d.ctx.mX + d.e) d.e r1.1 d.inF d.inBlk d.compId
      r1.2.1 r1.2.2.1 r1.2.2.2.1 d.st.2.2.2.2.2.1 r1.2.2.2.2)
    (m1 : ℕ × List ℕ)
    (hm1_def : m1 = refGraftMergeRowModel (flatRow r2.2.2.2.2 d.ctx.B d.e) r2.1 0
      (flatRow d.st.2.2.2.2.1 d.ctx.B (d.ctx.mX + d.e)))
    (m2 : ℕ × List ℕ)
    (hm2_def : m2 = refGraftFilterCompRowModel (flatRow d.bagFlat d.ctx.B (d.cnNode.getD d.e 0))
      d.inX d.mapV d.compId d.cid (d.bagLen.getD (d.cnNode.getD d.e 0) 0) m1.1 m1.2) :
    let t := d.cnNode.getD d.e 0
    let bLen := d.bagLen.getD t 0
    let bagRow := flatRow d.bagFlat d.ctx.B t
    r0.2.length = d.ctx.B ∧ r0.1 ≤ d.ctx.B ∧
    (r0.2.take r0.1).Pairwise (· < ·) ∧ r0.2.drop r0.1 = List.replicate (d.ctx.B - r0.1) 0 ∧
    (d.leftL.getD t d.ctx.cap < d.ctx.cap → 1 < d.inF.getD (d.leftL.getD t d.ctx.cap) 0 →
      let chE := (d.inF.getD (d.leftL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
      (((flatRow xBag0 d.ctx.B d.e).take r0.1).toFinset ∪
        ((flatRow xBag0 d.ctx.B chE).take (d.st.2.2.2.2.2.1.getD chE 0)).toFinset).card ≤ d.ctx.B) ∧
    r1.2.1.length = d.ctx.localCap ∧ r1.2.2.1.length = d.ctx.localCap ∧
    r1.2.2.2.1.length = d.ctx.localCap ∧ r1.2.2.2.2.length = d.maxNodes * d.ctx.B ∧
    r1.1 ≤ d.ctx.B ∧ ((flatRow r1.2.2.2.2 d.ctx.B d.e).take r1.1).Pairwise (· < ·) ∧
    (flatRow r1.2.2.2.2 d.ctx.B d.e).drop r1.1 = List.replicate (d.ctx.B - r1.1) 0 ∧
    (d.rightL.getD t d.ctx.cap < d.ctx.cap → 1 < d.inF.getD (d.rightL.getD t d.ctx.cap) 0 →
      let chE := (d.inF.getD (d.rightL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
      (((flatRow r1.2.2.2.2 d.ctx.B d.e).take r1.1).toFinset ∪
        ((flatRow r1.2.2.2.2 d.ctx.B chE).take (d.st.2.2.2.2.2.1.getD chE 0)).toFinset).card ≤ d.ctx.B) ∧
    r2.2.1.length = d.ctx.localCap ∧ r2.2.2.1.length = d.ctx.localCap ∧
    r2.2.2.2.1.length = d.ctx.localCap ∧ r2.2.2.2.2.length = d.maxNodes * d.ctx.B ∧
    r2.1 ≤ d.ctx.B ∧ m1.2.length = d.ctx.B ∧ m1.1 ≤ d.ctx.B ∧
    (m1.2.take m1.1).Pairwise (· < ·) ∧ m1.2.drop m1.1 = List.replicate (d.ctx.B - m1.1) 0 ∧
    ((m1.2.take m1.1).toFinset ∪ refGraftFilterCompSet bagRow d.inX d.mapV d.compId bLen d.cid).card ≤ d.ctx.B ∧
    m2.2.length = d.ctx.B := by
  subst hm2_def; subst hm1_def; subst hr2_def; subst hr1_def; subst hxBag0_def; subst hr0_def
  unfold RefGraftOneNodeValid at hvalid
  rcases hvalid with ⟨he_lt, hu_lt, ht_lt, hcid_lt, hbLen_le, hiLen_le,
    hPL, hLL, hRL, hBL, hBF, hXL, hXF, hxZero, huZero, hvOk, hinter_le, hchs, hcard_all⟩
  wr_set t := d.cnNode.getD d.e 0
  wr_set u := d.ctx.mX + d.e
  wr_set bLen := d.bagLen.getD t 0
  wr_set iLen := d.ifaceLen.getD d.cid 0
  wr_set bagRow := flatRow d.bagFlat d.ctx.B t
  wr_set ifaceRow := flatRow d.ifaceFlat d.ctx.B d.cid
  wr_set S_L := if d.leftL.getD t d.ctx.cap < d.ctx.cap ∧ 1 < d.inF.getD (d.leftL.getD t d.ctx.cap) 0 then
    let chE := (d.inF.getD (d.leftL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
    ((flatRow d.st.2.2.2.2.2.2 d.ctx.B chE).take (d.st.2.2.2.2.2.1.getD chE 0)).toFinset else ∅
  wr_set S_R := if d.rightL.getD t d.ctx.cap < d.ctx.cap ∧ 1 < d.inF.getD (d.rightL.getD t d.ctx.cap) 0 then
    let chE := (d.inF.getD (d.rightL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
    ((flatRow d.st.2.2.2.2.2.2 d.ctx.B chE).take (d.st.2.2.2.2.2.1.getD chE 0)).toFinset else ∅
  wr_set S_0 := refGraftInterSet bagRow ifaceRow bLen iLen
  have hbagRow_len : bagRow.length = d.ctx.B := flatRow_length hbfL ht_lt
  have hr0_p := refGraftInterRowModel_props bagRow ifaceRow bLen iLen 0 d.ctx.B (flatRow d.st.2.2.2.2.2.2 d.ctx.B d.e)
    (by wr_omega) (by rw [hxZero, List.length_replicate]) (Nat.zero_le _) List.Pairwise.nil
    (by rw [List.drop_zero, Nat.sub_zero]; exact hxZero) (by simpa using hinter_le) bLen le_rfl
  wr_set r0 := refGraftInterRowModel bagRow ifaceRow iLen bLen 0 (flatRow d.st.2.2.2.2.2.2 d.ctx.B d.e)
  rcases hr0_p with ⟨hr0_rlen, hr0_len, hr0_sort, hr0_pad, hr0_mem, _⟩
  wr_set xBag0 := flatSetRow d.st.2.2.2.2.2.2 d.ctx.B d.e r0.2
  have hxBag0_len : xBag0.length = d.maxNodes * d.ctx.B := flatSetRow_length hXF hr0_rlen he_lt
  have hxBag0_e : flatRow xBag0 d.ctx.B d.e = r0.2 := flatRow_flatSetRow_self hXF hr0_rlen he_lt
  have hr0_fin : (r0.2.take r0.1).toFinset = S_0 := by
    ext x; rw [List.mem_toFinset, hr0_mem x]; simp [S_0]
  -- Left child
  have hL_ch := hchs (d.leftL.getD t d.ctx.cap) (by simp)
  have hR_ch := hchs (d.rightL.getD t d.ctx.cap) (by simp)
  have hcard_L : d.leftL.getD t d.ctx.cap < d.ctx.cap → 1 < d.inF.getD (d.leftL.getD t d.ctx.cap) 0 →
      let chE := (d.inF.getD (d.leftL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
      (((flatRow xBag0 d.ctx.B d.e).take r0.1).toFinset ∪
        ((flatRow xBag0 d.ctx.B chE).take (d.st.2.2.2.2.2.1.getD chE 0)).toFinset).card ≤ d.ctx.B := by
    intro h1 h2
    obtain ⟨_, _, hchE_lt, hchE_ne, _⟩ := hL_ch.1 h1 h2
    dsimp only
    rw [hxBag0_e, hr0_fin, flatRow_flatSetRow_ne hXF hr0_rlen he_lt hchE_lt hchE_ne]
    have hSL : S_L = ((flatRow d.st.2.2.2.2.2.2 d.ctx.B ((d.inF.getD (d.leftL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX)).take
        (d.st.2.2.2.2.2.1.getD ((d.inF.getD (d.leftL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX) 0)).toFinset := by
      dsimp only [S_L]; rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2⟩ h]
    rw [← hSL]
    exact le_trans (Finset.card_le_card (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)) hcard_all
  -- Properties of `r1`
  wr_set r1 := refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
    (d.leftL.getD t d.ctx.cap) d.cid u d.e r0.1 d.inF d.inBlk d.compId
    d.st.1 d.st.2.1 d.st.2.2.1 d.st.2.2.2.2.2.1 xBag0
  have hr1_all : r1.2.1.length = d.ctx.localCap ∧ r1.2.2.1.length = d.ctx.localCap ∧
      r1.2.2.2.1.length = d.ctx.localCap ∧ r1.2.2.2.2.length = d.maxNodes * d.ctx.B ∧
      r1.1 ≤ d.ctx.B ∧ ((flatRow r1.2.2.2.2 d.ctx.B d.e).take r1.1).Pairwise (· < ·) ∧
      (flatRow r1.2.2.2.2 d.ctx.B d.e).drop r1.1 = List.replicate (d.ctx.B - r1.1) 0 ∧
      ((flatRow r1.2.2.2.2 d.ctx.B d.e).take r1.1).toFinset = S_0 ∪ S_L ∧
      (∀ k < d.maxNodes, k ≠ d.e → flatRow r1.2.2.2.2 d.ctx.B k = flatRow d.st.2.2.2.2.2.2 d.ctx.B k) := by
    dsimp only [r1]; unfold refGraftProcessChildModel
    by_cases h1 : d.leftL.getD t d.ctx.cap < d.ctx.cap
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
      by_cases h2 : 1 < d.inF.getD (d.leftL.getD t d.ctx.cap) 0
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
        obtain ⟨_, _, hchE_lt, hchE_ne, hchXL_le⟩ := hL_ch.1 h1 h2
        wr_set chE := (d.inF.getD (d.leftL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
        have hchRow_len : (flatRow xBag0 d.ctx.B chE).length = d.ctx.B := flatRow_length hxBag0_len hchE_lt
        have hmg := refGraftMergeRowModel_props (flatRow xBag0 d.ctx.B chE) (d.st.2.2.2.2.2.1.getD chE 0)
          r0.1 d.ctx.B (flatRow xBag0 d.ctx.B d.e) (by wr_omega) (by rw [hxBag0_e]; exact hr0_rlen) hr0_len
          (by rw [hxBag0_e]; exact hr0_sort) (by rw [hxBag0_e]; exact hr0_pad) (hcard_L h1 h2) _ le_rfl
        wr_set mg := refGraftMergeRowModel (flatRow xBag0 d.ctx.B chE) (d.st.2.2.2.2.2.1.getD chE 0) r0.1 (flatRow xBag0 d.ctx.B d.e)
        rcases hmg with ⟨hmg_rlen, hmg_len, hmg_sort, hmg_pad, hmg_mem, _⟩
        dsimp only [refGraftAttachModel]
        have hatt_l : (if d.st.2.1.getD u d.ctx.localCap = d.ctx.localCap then
            d.st.2.1.set u (d.inF.getD (d.leftL.getD t d.ctx.cap) 0 - 2) else d.st.2.1).length = d.ctx.localCap := by
          split_ifs <;> simp [hLL]
        have hatt_r : (if d.st.2.1.getD u d.ctx.localCap = d.ctx.localCap then
            d.st.2.2.1 else d.st.2.2.1.set u (d.inF.getD (d.leftL.getD t d.ctx.cap) 0 - 2)).length = d.ctx.localCap := by
          split_ifs <;> simp [hRL]
        refine ⟨by rw [List.length_set, hPL], hatt_l, hatt_r, flatSetRow_length hxBag0_len hmg_rlen he_lt,
          hmg_len, ?_, ?_, ?_, ?_⟩
        · rw [flatRow_flatSetRow_self hxBag0_len hmg_rlen he_lt]; exact hmg_sort
        · rw [flatRow_flatSetRow_self hxBag0_len hmg_rlen he_lt]; exact hmg_pad
        · rw [flatRow_flatSetRow_self hxBag0_len hmg_rlen he_lt]
          have hSL : S_L = ((flatRow d.st.2.2.2.2.2.2 d.ctx.B chE).take (d.st.2.2.2.2.2.1.getD chE 0)).toFinset := by
            dsimp only [S_L]; rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2⟩ h]
          rw [hSL]
          ext x; rw [List.mem_toFinset, hmg_mem x, hxBag0_e, Finset.mem_union, ← List.mem_toFinset, hr0_fin,
            flatRow_flatSetRow_ne hXF hr0_rlen he_lt hchE_lt hchE_ne, List.mem_toFinset]
        · intro k hk hne
          rw [flatRow_flatSetRow_ne hxBag0_len hmg_rlen he_lt hk hne,
            flatRow_flatSetRow_ne hXF hr0_rlen he_lt hk hne]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h2]
        have hSL : S_L = ∅ := by dsimp only [S_L]; rw [ite_eq_right_iff.mpr fun h => absurd h.2 h2]
        have hfin_e : ((flatRow xBag0 d.ctx.B d.e).take r0.1).toFinset = S_0 ∪ S_L := by
          rw [hxBag0_e, hr0_fin, hSL, Finset.union_empty]
        have hother : ∀ k < d.maxNodes, k ≠ d.e → flatRow xBag0 d.ctx.B k = flatRow d.st.2.2.2.2.2.2 d.ctx.B k :=
          fun k hk hne => flatRow_flatSetRow_ne hXF hr0_rlen he_lt hk hne
        by_cases hb : 0 < d.inBlk.getD (d.leftL.getD t d.ctx.cap) 0
        · rw [ite_eq_left_iff.mpr fun h => absurd hb h]
          by_cases hc : d.compId.getD (d.ctx.numV + (d.inBlk.getD (d.leftL.getD t d.ctx.cap) 0 - 1)) 0 = d.cid
          · rw [ite_eq_left_iff.mpr fun h => absurd hc h]; dsimp only [refGraftAttachModel]
            exact ⟨by rw [List.length_set, hPL], by split_ifs <;> simp [hLL], by split_ifs <;> simp [hRL],
              hxBag0_len, hr0_len, by rw [hxBag0_e]; exact hr0_sort, by rw [hxBag0_e]; exact hr0_pad, hfin_e, hother⟩
          · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
            exact ⟨hPL, hLL, hRL, hxBag0_len, hr0_len, by rw [hxBag0_e]; exact hr0_sort, by rw [hxBag0_e]; exact hr0_pad, hfin_e, hother⟩
        · rw [ite_eq_right_iff.mpr fun h => absurd h hb]
          exact ⟨hPL, hLL, hRL, hxBag0_len, hr0_len, by rw [hxBag0_e]; exact hr0_sort, by rw [hxBag0_e]; exact hr0_pad, hfin_e, hother⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      have hSL : S_L = ∅ := by dsimp only [S_L]; rw [ite_eq_right_iff.mpr fun h => absurd h.1 h1]
      exact ⟨hPL, hLL, hRL, hxBag0_len, hr0_len, by rw [hxBag0_e]; exact hr0_sort, by rw [hxBag0_e]; exact hr0_pad,
        by rw [hxBag0_e, hr0_fin, hSL, Finset.union_empty],
        fun k hk hne => flatRow_flatSetRow_ne hXF hr0_rlen he_lt hk hne⟩
  rcases hr1_all with ⟨hr1_P, hr1_L, hr1_R, hr1_XF, hr1_len, hr1_sort, hr1_pad, hr1_fin, hr1_other⟩
  -- Right child
  have hcard_R : d.rightL.getD t d.ctx.cap < d.ctx.cap → 1 < d.inF.getD (d.rightL.getD t d.ctx.cap) 0 →
      let chE := (d.inF.getD (d.rightL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
      (((flatRow r1.2.2.2.2 d.ctx.B d.e).take r1.1).toFinset ∪
        ((flatRow r1.2.2.2.2 d.ctx.B chE).take (d.st.2.2.2.2.2.1.getD chE 0)).toFinset).card ≤ d.ctx.B := by
    intro h1 h2
    obtain ⟨_, _, hchE_lt, hchE_ne, _⟩ := hR_ch.1 h1 h2
    dsimp only
    rw [hr1_fin, hr1_other _ hchE_lt hchE_ne]
    have hSR : S_R = ((flatRow d.st.2.2.2.2.2.2 d.ctx.B ((d.inF.getD (d.rightL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX)).take
        (d.st.2.2.2.2.2.1.getD ((d.inF.getD (d.rightL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX) 0)).toFinset := by
      dsimp only [S_R]; rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2⟩ h]
    rw [← hSR]
    exact le_trans (Finset.card_le_card Finset.subset_union_left) hcard_all
  wr_set r2 := refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
    (d.rightL.getD t d.ctx.cap) d.cid u d.e r1.1 d.inF d.inBlk d.compId
    r1.2.1 r1.2.2.1 r1.2.2.2.1 d.st.2.2.2.2.2.1 r1.2.2.2.2
  have hr2_all : r2.2.1.length = d.ctx.localCap ∧ r2.2.2.1.length = d.ctx.localCap ∧
      r2.2.2.2.1.length = d.ctx.localCap ∧ r2.2.2.2.2.length = d.maxNodes * d.ctx.B ∧
      r2.1 ≤ d.ctx.B ∧ ((flatRow r2.2.2.2.2 d.ctx.B d.e).take r2.1).toFinset = S_0 ∪ S_L ∪ S_R := by
    dsimp only [r2]; unfold refGraftProcessChildModel
    by_cases h1 : d.rightL.getD t d.ctx.cap < d.ctx.cap
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
      by_cases h2 : 1 < d.inF.getD (d.rightL.getD t d.ctx.cap) 0
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
        obtain ⟨_, _, hchE_lt, hchE_ne, hchXL_le⟩ := hR_ch.1 h1 h2
        wr_set chE := (d.inF.getD (d.rightL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
        have hchRow_len : (flatRow r1.2.2.2.2 d.ctx.B chE).length = d.ctx.B := flatRow_length hr1_XF hchE_lt
        have heRow_len : (flatRow r1.2.2.2.2 d.ctx.B d.e).length = d.ctx.B := flatRow_length hr1_XF he_lt
        have hmg := refGraftMergeRowModel_props (flatRow r1.2.2.2.2 d.ctx.B chE) (d.st.2.2.2.2.2.1.getD chE 0)
          r1.1 d.ctx.B (flatRow r1.2.2.2.2 d.ctx.B d.e) (by wr_omega) heRow_len hr1_len
          hr1_sort hr1_pad (hcard_R h1 h2) _ le_rfl
        wr_set mg := refGraftMergeRowModel (flatRow r1.2.2.2.2 d.ctx.B chE) (d.st.2.2.2.2.2.1.getD chE 0) r1.1 (flatRow r1.2.2.2.2 d.ctx.B d.e)
        rcases hmg with ⟨hmg_rlen, hmg_len, _, _, hmg_mem, _⟩
        dsimp only [refGraftAttachModel]
        refine ⟨by rw [List.length_set, hr1_P], by split_ifs <;> simp [hr1_L], by split_ifs <;> simp [hr1_R],
          flatSetRow_length hr1_XF hmg_rlen he_lt, hmg_len, ?_⟩
        rw [flatRow_flatSetRow_self hr1_XF hmg_rlen he_lt]
        have hSR : S_R = ((flatRow d.st.2.2.2.2.2.2 d.ctx.B chE).take (d.st.2.2.2.2.2.1.getD chE 0)).toFinset := by
          dsimp only [S_R]; rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2⟩ h]
        rw [hSR]
        ext x; rw [List.mem_toFinset, hmg_mem x, Finset.mem_union, ← List.mem_toFinset, hr1_fin,
          hr1_other _ hchE_lt hchE_ne, List.mem_toFinset]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h2]
        have hSR : S_R = ∅ := by dsimp only [S_R]; rw [ite_eq_right_iff.mpr fun h => absurd h.2 h2]
        have hfin : ((flatRow r1.2.2.2.2 d.ctx.B d.e).take r1.1).toFinset = S_0 ∪ S_L ∪ S_R := by
          rw [hr1_fin, hSR, Finset.union_empty]
        by_cases hb : 0 < d.inBlk.getD (d.rightL.getD t d.ctx.cap) 0
        · rw [ite_eq_left_iff.mpr fun h => absurd hb h]
          by_cases hc : d.compId.getD (d.ctx.numV + (d.inBlk.getD (d.rightL.getD t d.ctx.cap) 0 - 1)) 0 = d.cid
          · rw [ite_eq_left_iff.mpr fun h => absurd hc h]; dsimp only [refGraftAttachModel]
            exact ⟨by rw [List.length_set, hr1_P], by split_ifs <;> simp [hr1_L], by split_ifs <;> simp [hr1_R],
              hr1_XF, hr1_len, hfin⟩
          · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
            exact ⟨hr1_P, hr1_L, hr1_R, hr1_XF, hr1_len, hfin⟩
        · rw [ite_eq_right_iff.mpr fun h => absurd h hb]
          exact ⟨hr1_P, hr1_L, hr1_R, hr1_XF, hr1_len, hfin⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      have hSR : S_R = ∅ := by dsimp only [S_R]; rw [ite_eq_right_iff.mpr fun h => absurd h.1 h1]
      exact ⟨hr1_P, hr1_L, hr1_R, hr1_XF, hr1_len, by rw [hr1_fin, hSR, Finset.union_empty]⟩
  rcases hr2_all with ⟨hr2_P, hr2_L, hr2_R, hr2_XF, hr2_len, hr2_fin⟩
  have hcard_m1 : ((flatRow r2.2.2.2.2 d.ctx.B d.e).take r2.1).toFinset.card ≤ d.ctx.B := by
    rw [hr2_fin]; exact le_trans (Finset.card_le_card Finset.subset_union_left) hcard_all
  have hm1 := refGraftMergeRowModel_props (flatRow r2.2.2.2.2 d.ctx.B d.e) r2.1 0 d.ctx.B
    (flatRow d.st.2.2.2.2.1 d.ctx.B u) (by rw [flatRow_length hr2_XF he_lt]; exact hr2_len)
    (by rw [huZero, List.length_replicate]) (Nat.zero_le _) List.Pairwise.nil
    (by rw [List.drop_zero, Nat.sub_zero]; exact huZero) (by simpa using hcard_m1) r2.1 le_rfl
  wr_set m1 := refGraftMergeRowModel (flatRow r2.2.2.2.2 d.ctx.B d.e) r2.1 0 (flatRow d.st.2.2.2.2.1 d.ctx.B u)
  rcases hm1 with ⟨hm1_rlen, hm1_len, hm1_sort, hm1_pad, hm1_mem, _⟩
  have hm1_fin : (m1.2.take m1.1).toFinset = S_0 ∪ S_L ∪ S_R := by
    rw [← hr2_fin]; ext x; rw [List.mem_toFinset, hm1_mem x, List.mem_toFinset]; simp
  have hcard_m2 : ((m1.2.take m1.1).toFinset ∪ refGraftFilterCompSet bagRow d.inX d.mapV d.compId bLen d.cid).card ≤ d.ctx.B := by
    rw [hm1_fin]; exact hcard_all
  have hm2 := refGraftFilterCompRowModel_props bagRow d.inX d.mapV d.compId bLen d.cid m1.1 d.ctx.B m1.2
    hm1_rlen hm1_len hm1_sort hm1_pad hcard_m2 bLen le_rfl
  exact ⟨hr0_rlen, hr0_len, hr0_sort, hr0_pad, hcard_L,
    hr1_P, hr1_L, hr1_R, hr1_XF, hr1_len, hr1_sort, hr1_pad, hcard_R,
    hr2_P, hr2_L, hr2_R, hr2_XF, hr2_len, hm1_rlen, hm1_len, hm1_sort, hm1_pad, hcard_m2, hm2.1⟩

/-- Pure model for the first half (`refGraftBuildNodeXBag`): returns `(xLen, locPar', locLeft', locRight', xBagLen', xBag')`. -/
def refGraftBuildNodeXBagModel (cap mX S_base localCap B numV e cid : ℕ)
    (cnNode leftL rightL bagLen bagFlat inF inBlk compId ifaceLen ifaceFlat
     locPar locLeft locRight xBagLen xBag : List ℕ) :
    ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  let t := cnNode.getD e 0
  let u := mX + e
  let bLen := bagLen.getD t 0
  let iLen := ifaceLen.getD cid 0
  let bagRow := flatRow bagFlat B t
  let ifaceRow := flatRow ifaceFlat B cid
  let r0 := refGraftInterRowModel bagRow ifaceRow iLen bLen 0 (flatRow xBag B e)
  let xBag0 := flatSetRow xBag B e r0.2
  let r1 := refGraftProcessChildModel cap mX S_base localCap B numV
    (leftL.getD t cap) cid u e r0.1 inF inBlk compId locPar locLeft locRight xBagLen xBag0
  let r2 := refGraftProcessChildModel cap mX S_base localCap B numV
    (rightL.getD t cap) cid u e r1.1 inF inBlk compId r1.2.1 r1.2.2.1 r1.2.2.2.1 xBagLen r1.2.2.2.2
  (r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, xBagLen.set e r2.1, r2.2.2.2.2)

/-- Pure model for the second half (`refGraftBuildNodeBag`): returns `(locBL', locBag')`. -/
def refGraftBuildNodeBagModel (mX B e cid xLen : ℕ)
    (cnNode bagLen bagFlat inX mapV compId locBL locBag xBag : List ℕ) :
    List ℕ × List ℕ :=
  let t := cnNode.getD e 0
  let u := mX + e
  let bLen := bagLen.getD t 0
  let bagRow := flatRow bagFlat B t
  let m1 := refGraftMergeRowModel (flatRow xBag B e) xLen 0 (flatRow locBag B u)
  let m2 := refGraftFilterCompRowModel bagRow inX mapV compId cid bLen m1.1 m1.2
  (locBL.set u m2.1, flatSetRow locBag B u m2.2)

structure RefGraftBuildNodeXBagIn where
  ctx : RefGraftCompCtx
  maxNodes : ℕ
  numComps : ℕ
  e : ℕ
  cid : ℕ
  cnNode : List ℕ
  leftL : List ℕ
  rightL : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  inF : List ℕ
  inBlk : List ℕ
  compId : List ℕ
  ifaceLen : List ℕ
  ifaceFlat : List ℕ
  locPar : List ℕ
  locLeft : List ℕ
  locRight : List ℕ
  xBagLen : List ℕ
  xBag : List ℕ

irreducible_def RefGraftXBagIdleA (ctx : RefGraftCompCtx)
    (pInF pLocPar pLocLeft pLocRight pXBagLen : ℕ)
    (leftL rightL inBlk compId inF locPar locLeft locRight xBagLen : List ℕ) : Assn :=
  Assn.list ctx.pLeft leftL * Assn.list ctx.pRight rightL * Assn.list ctx.pInBlk inBlk *
  Assn.list ctx.pCompId compId * Assn.list pInF inF * Assn.list pLocPar locPar *
  Assn.list pLocLeft locLeft * Assn.list pLocRight locRight * Assn.list pXBagLen xBagLen

irreducible_def RefGraftXBagIdleB (ctx : RefGraftCompCtx)
    (cnNode bagLen bagFlat ifaceLen ifaceFlat : List ℕ) : Assn :=
  Assn.list ctx.pCnNode cnNode * Assn.list ctx.pBagLen bagLen * Assn.list ctx.pBag bagFlat *
  Assn.list ctx.pIfaceLen ifaceLen * Assn.list ctx.pIface ifaceFlat

private lemma refGraft_xbag_AB (ctx : RefGraftCompCtx)
    (pInF pLocPar pLocLeft pLocRight pXBagLen : ℕ)
    (cnNode leftL rightL bagLen bagFlat inBlk compId ifaceLen ifaceFlat
     inF locPar locLeft locRight xBagLen : List ℕ) :
    Assn.list ctx.pCnNode cnNode * Assn.list ctx.pBagLen bagLen * Assn.list ctx.pBag bagFlat *
    Assn.list ctx.pIfaceLen ifaceLen * Assn.list ctx.pIface ifaceFlat *
    RefGraftXBagIdleA ctx pInF pLocPar pLocLeft pLocRight pXBagLen
      leftL rightL inBlk compId inF locPar locLeft locRight xBagLen =
    Assn.list ctx.pLeft leftL * Assn.list ctx.pRight rightL * Assn.list pInF inF *
    Assn.list ctx.pInBlk inBlk * Assn.list ctx.pCompId compId *
    Assn.list pLocPar locPar * Assn.list pLocLeft locLeft * Assn.list pLocRight locRight *
    Assn.list pXBagLen xBagLen *
    RefGraftXBagIdleB ctx cnNode bagLen bagFlat ifaceLen ifaceFlat := by
  rw [RefGraftXBagIdleA_def, RefGraftXBagIdleB_def]; ac_rfl

/-- Validity predicate for `refGraftBuildNodeXBag`. -/
def RefGraftBuildNodeXBagValid (d : RefGraftBuildNodeXBagIn) : Prop :=
  let t := d.cnNode.getD d.e 0
  let u := d.ctx.mX + d.e
  let bLen := d.bagLen.getD t 0
  let iLen := d.ifaceLen.getD d.cid 0
  let bagRow := flatRow d.bagFlat d.ctx.B t
  let ifaceRow := flatRow d.ifaceFlat d.ctx.B d.cid
  let r0 := refGraftInterRowModel bagRow ifaceRow iLen bLen 0 (flatRow d.xBag d.ctx.B d.e)
  let xBag0 := flatSetRow d.xBag d.ctx.B d.e r0.2
  let r1 := refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
    (d.leftL.getD t d.ctx.cap) d.cid u d.e r0.1 d.inF d.inBlk d.compId
    d.locPar d.locLeft d.locRight d.xBagLen xBag0
  d.e < d.maxNodes ∧ u < d.ctx.localCap ∧ t < d.ctx.cap ∧ d.cid < d.numComps ∧
  bLen ≤ d.ctx.B ∧ iLen ≤ d.ctx.B ∧
  d.locPar.length = d.ctx.localCap ∧ d.locLeft.length = d.ctx.localCap ∧
  d.locRight.length = d.ctx.localCap ∧
  d.xBagLen.length = d.maxNodes ∧ d.xBag.length = d.maxNodes * d.ctx.B ∧
  flatRow d.xBag d.ctx.B d.e = List.replicate d.ctx.B 0 ∧
  (refGraftInterSet bagRow ifaceRow bLen iLen).card ≤ d.ctx.B ∧
  (∀ ch ∈ [d.leftL.getD t d.ctx.cap, d.rightL.getD t d.ctx.cap],
    (ch < d.ctx.cap → 1 < d.inF.getD ch 0 →
      let chU := d.inF.getD ch 0 - 2
      let chE := chU - d.ctx.mX
      d.ctx.mX ≤ chU ∧ chU < d.ctx.localCap ∧ chE < d.maxNodes ∧ chE ≠ d.e ∧
      d.xBagLen.getD chE 0 ≤ d.ctx.B) ∧
    (ch < d.ctx.cap → ¬ (1 < d.inF.getD ch 0) → 0 < d.inBlk.getD ch 0 →
      d.ctx.numV + (d.inBlk.getD ch 0 - 1) < d.compId.length ∧
      d.ctx.S_base + (d.inBlk.getD ch 0 - 1) < d.ctx.localCap)) ∧
  (d.leftL.getD t d.ctx.cap < d.ctx.cap → 1 < d.inF.getD (d.leftL.getD t d.ctx.cap) 0 →
    let chE := (d.inF.getD (d.leftL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
    (((flatRow xBag0 d.ctx.B d.e).take r0.1).toFinset ∪
      ((flatRow xBag0 d.ctx.B chE).take (d.xBagLen.getD chE 0)).toFinset).card ≤ d.ctx.B) ∧
  (d.rightL.getD t d.ctx.cap < d.ctx.cap → 1 < d.inF.getD (d.rightL.getD t d.ctx.cap) 0 →
    let chE := (d.inF.getD (d.rightL.getD t d.ctx.cap) 0 - 2) - d.ctx.mX
    (((flatRow r1.2.2.2.2 d.ctx.B d.e).take r1.1).toFinset ∪
      ((flatRow r1.2.2.2.2 d.ctx.B chE).take (d.xBagLen.getD chE 0)).toFinset).card ≤ d.ctx.B)

def refGraftBuildNodeXBagSpec (ws : ℕ) : Spec RefGraftBuildNodeXBagIn where
  pre := fun d args =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pXBagLen : ℕ) (pXBag : ℕ),
      ⌜args = [d.e, d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pXBagLen, pXBag] ∧
        d.cnNode.length = d.maxNodes ∧ d.leftL.length = d.ctx.cap ∧ d.rightL.length = d.ctx.cap ∧
        d.bagLen.length = d.ctx.cap ∧ d.bagFlat.length = d.ctx.cap * d.ctx.B ∧
        d.inF.length = d.ctx.cap ∧ d.inBlk.length = d.ctx.cap ∧
        d.ifaceLen.length = d.numComps ∧ d.ifaceFlat.length = d.numComps * d.ctx.B ∧
        RefGraftBuildNodeXBagValid d ∧
        d.ctx.cap * d.ctx.B + d.ctx.localCap * d.ctx.B + d.maxNodes * d.ctx.B +
          d.numComps * d.ctx.B + d.ctx.localCap + d.maxNodes + d.ctx.B + 64 < 2 ^ ws⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pCnNode d.cnNode *
      Assn.list d.ctx.pBagLen d.bagLen * Assn.list d.ctx.pBag d.bagFlat *
      Assn.list d.ctx.pIfaceLen d.ifaceLen * Assn.list d.ctx.pIface d.ifaceFlat *
      Assn.list pXBag d.xBag *
      RefGraftXBagIdleA d.ctx pInF pLocPar pLocLeft pLocRight pXBagLen
        d.leftL d.rightL d.inBlk d.compId d.inF d.locPar d.locLeft d.locRight d.xBagLen
  post := fun d args o =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pXBagLen : ℕ) (pXBag : ℕ),
      let r := refGraftBuildNodeXBagModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId
        d.ifaceLen d.ifaceFlat d.locPar d.locLeft d.locRight d.xBagLen d.xBag
      ⌜args = [d.e, d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pXBagLen, pXBag] ∧ o = r.1⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pLeft d.leftL * Assn.list d.ctx.pRight d.rightL *
      Assn.list pInF d.inF * Assn.list d.ctx.pInBlk d.inBlk * Assn.list d.ctx.pCompId d.compId *
      Assn.list pLocPar r.2.1 * Assn.list pLocLeft r.2.2.1 * Assn.list pLocRight r.2.2.2.1 *
      Assn.list pXBagLen r.2.2.2.2.1 * Assn.list pXBag r.2.2.2.2.2 *
      RefGraftXBagIdleB d.ctx d.cnNode d.bagLen d.bagFlat d.ifaceLen d.ifaceFlat

set_option maxHeartbeats 800000 in
theorem refGraftBuildNodeXBag_meets {ws : ℕ} {prog : Program} {f interP procChildP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildNodeXBag interP procChildP))
    (hinter : Meets ws prog interP ((refGraftInterRowSpec ws).withCost fun d _ =>
      d.bLen * (45 * d.iLen + 110 * d.dstRow0.length + 230) + 30))
    (hproc : Meets ws prog procChildP ((refGraftProcessChildSpec ws).withCost fun d _ =>
      110 * (d.ctx.B * d.ctx.B) + 190 * d.ctx.B + 180)) :
    Meets ws prog f ((refGraftBuildNodeXBagSpec ws).withCost fun d _ =>
      375 * (d.ctx.B * d.ctx.B) + 610 * d.ctx.B + 560) := by
  sep_enter d with hcnL hLL_d hRL_d hblL hbfL hFL hBL_d hIL hIFL hvalid hws
  sep_words
  wr_set tVal := d.cnNode.getD d.e 0
  wr_set uVal := d.ctx.mX + d.e
  wr_set bLenVal := d.bagLen.getD tVal 0
  wr_set iLenVal := d.ifaceLen.getD d.cid 0
  wr_set chLVal := d.leftL.getD tVal d.ctx.cap
  wr_set chRVal := d.rightL.getD tVal d.ctx.cap
  unfold RefGraftBuildNodeXBagValid at hvalid
  rcases hvalid with ⟨he_lt, hu_lt, ht_lt, hcid_lt, hbLen_le, hiLen_le,
    hPL, hLL, hRL, hXL, hXF, hxZero, hinter_le, hchs, hcard_L, hcard_R⟩
  have hbagRow_len : (flatRow d.bagFlat d.ctx.B tVal).length = d.ctx.B := flatRow_length hbfL ht_lt
  have hifaceRow_len : (flatRow d.ifaceFlat d.ctx.B d.cid).length = d.ctx.B := flatRow_length hIFL hcid_lt
  have hxRow_len : (flatRow d.xBag d.ctx.B d.e).length = d.ctx.B := flatRow_length hXF he_lt
  obtain ⟨r0, hr0_def⟩ : ∃ v, v = refGraftInterRowModel (flatRow d.bagFlat d.ctx.B tVal)
      (flatRow d.ifaceFlat d.ctx.B d.cid) iLenVal bLenVal 0 (flatRow d.xBag d.ctx.B d.e) := ⟨_, rfl⟩
  obtain ⟨xBag0, hxBag0_def⟩ : ∃ v, v = flatSetRow d.xBag d.ctx.B d.e r0.2 := ⟨_, rfl⟩
  obtain ⟨r1, hr1_def⟩ : ∃ v, v = refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      chLVal d.cid uVal d.e r0.1 d.inF d.inBlk d.compId d.locPar d.locLeft d.locRight d.xBagLen xBag0 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_def⟩ : ∃ v, v = refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      chRVal d.cid uVal d.e r1.1 d.inF d.inBlk d.compId r1.2.1 r1.2.2.1 r1.2.2.2.1 d.xBagLen r1.2.2.2.2 := ⟨_, rfl⟩
  have hr0_p : r0.2.length = d.ctx.B ∧ r0.1 ≤ d.ctx.B ∧
      (r0.2.take r0.1).Pairwise (· < ·) ∧ r0.2.drop r0.1 = List.replicate (d.ctx.B - r0.1) 0 := by
    rw [hr0_def]
    have h := refGraftInterRowModel_props (flatRow d.bagFlat d.ctx.B tVal)
      (flatRow d.ifaceFlat d.ctx.B d.cid) bLenVal iLenVal 0 d.ctx.B (flatRow d.xBag d.ctx.B d.e)
      (by rw [hbagRow_len]; exact hbLen_le) hxRow_len (Nat.zero_le _) List.Pairwise.nil
      (by rw [List.drop_zero, Nat.sub_zero]; exact hxZero)
      (by simp only [List.take_zero, List.toFinset_nil, Finset.empty_union]; exact hinter_le)
      bLenVal le_rfl
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  rcases hr0_p with ⟨hr0_rlen, hr0_len, hr0_sort, hr0_pad⟩
  have hxBag0_len : xBag0.length = d.maxNodes * d.ctx.B := by
    rw [hxBag0_def]; exact flatSetRow_length hXF hr0_rlen he_lt
  have hxBag0_e : flatRow xBag0 d.ctx.B d.e = r0.2 := by
    rw [hxBag0_def]; exact flatRow_flatSetRow_self hXF hr0_rlen he_lt
  have hcard_L_box : True → (chLVal < d.ctx.cap → 1 < d.inF.getD chLVal 0 →
      let chE := (d.inF.getD chLVal 0 - 2) - d.ctx.mX
      (((flatRow xBag0 d.ctx.B d.e).take r0.1).toFinset ∪
        ((flatRow xBag0 d.ctx.B chE).take (d.xBagLen.getD chE 0)).toFinset).card ≤ d.ctx.B) := fun _ => by
    rw [hxBag0_def, hr0_def]; exact hcard_L
  have hcard_R_box : True → (chRVal < d.ctx.cap → 1 < d.inF.getD chRVal 0 →
      let chE := (d.inF.getD chRVal 0 - 2) - d.ctx.mX
      (((flatRow r1.2.2.2.2 d.ctx.B d.e).take r1.1).toFinset ∪
        ((flatRow r1.2.2.2.2 d.ctx.B chE).take (d.xBagLen.getD chE 0)).toFinset).card ≤ d.ctx.B) := fun _ => by
    rw [hr1_def, hxBag0_def, hr0_def]; exact hcard_R
  have hinter_box : True → (refGraftInterSet (flatRow d.bagFlat d.ctx.B tVal)
      (flatRow d.ifaceFlat d.ctx.B d.cid) bLenVal iLenVal).card ≤ d.ctx.B := fun _ => hinter_le
  clear hinter_le hcard_L hcard_R
  have hr1_p : r1.2.1.length = d.ctx.localCap ∧ r1.2.2.1.length = d.ctx.localCap ∧
      r1.2.2.2.1.length = d.ctx.localCap ∧ r1.2.2.2.2.length = d.maxNodes * d.ctx.B ∧
      r1.1 ≤ d.ctx.B ∧ ((flatRow r1.2.2.2.2 d.ctx.B d.e).take r1.1).Pairwise (· < ·) ∧
      (flatRow r1.2.2.2.2 d.ctx.B d.e).drop r1.1 = List.replicate (d.ctx.B - r1.1) 0 := by
    have hL_ch := hchs chLVal (List.mem_cons_self ..)
    have hcl := hcard_L_box trivial
    rw [hr1_def]
    unfold refGraftProcessChildModel; dsimp only
    by_cases h1 : chLVal < d.ctx.cap
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
      by_cases h2 : 1 < d.inF.getD chLVal 0
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
        obtain ⟨_, hchU_lt, hchE_lt, _, hchLen_le⟩ := hL_ch.1 h1 h2
        have hchRow_len : (flatRow xBag0 d.ctx.B ((d.inF.getD chLVal 0 - 2) - d.ctx.mX)).length = d.ctx.B :=
          flatRow_length hxBag0_len hchE_lt
        have hmg := refGraftMergeRowModel_props (flatRow xBag0 d.ctx.B ((d.inF.getD chLVal 0 - 2) - d.ctx.mX))
          (d.xBagLen.getD ((d.inF.getD chLVal 0 - 2) - d.ctx.mX) 0) r0.1 d.ctx.B (flatRow xBag0 d.ctx.B d.e)
          (by wr_omega) (flatRow_length hxBag0_len he_lt) hr0_len (by rw [hxBag0_e]; exact hr0_sort)
          (by rw [hxBag0_e]; exact hr0_pad) (hcl h1 h2) _ le_rfl
        have hfl := flatSetRow_length hxBag0_len hmg.1 he_lt
        have hfe := flatRow_flatSetRow_self hxBag0_len hmg.1 he_lt
        dsimp only [refGraftAttachModel]
        refine ⟨by rw [List.length_set]; exact hPL, by split_ifs <;> simp [hLL],
          by split_ifs <;> simp [hRL], hfl, hmg.2.1, by rw [hfe]; exact hmg.2.2.1,
          by rw [hfe]; exact hmg.2.2.2.1⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h h2]
        dsimp only [refGraftAttachModel]
        split_ifs <;> exact ⟨by simp [hPL], by simp [hLL], by simp [hRL], hxBag0_len, hr0_len,
          by rw [hxBag0_e]; exact hr0_sort, by rw [hxBag0_e]; exact hr0_pad⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      exact ⟨hPL, hLL, hRL, hxBag0_len, hr0_len,
        by rw [hxBag0_e]; exact hr0_sort, by rw [hxBag0_e]; exact hr0_pad⟩
  rcases hr1_p with ⟨hr1_P, hr1_L, hr1_R, hr1_XF, hr1_len, hr1_sort, hr1_pad⟩
  have ht_get : d.cnNode[d.e]'(by wr_omega) = tVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hbLen_get : d.bagLen[tVal]'(by wr_omega) = bLenVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hiLen_get : d.ifaceLen[d.cid]'(by wr_omega) = iLenVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hchL_get : d.leftL[tVal]'(by wr_omega) = chLVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hchR_get : d.rightL[tVal]'(by wr_omega) = chRVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hctxL : d.ctx.toList.length = 24 := RefGraftCompCtx.toList_length d.ctx
  have hpCtx_end : pCtx + 24 ≤ 2 ^ ws := by
    have hw : d.ctx.toList ≠ [] → pCtx + d.ctx.toList.length ≤ 2 ^ ws := by assumption
    have := hw (by simp [RefGraftCompCtx.toList]); wr_omega
  have hpCn_e : d.ctx.pCnNode + d.e < 2 ^ ws := by
    have hw : d.cnNode ≠ [] → d.ctx.pCnNode + d.cnNode.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_t : d.ctx.pBagLen + tVal < 2 ^ ws := by
    have hw : d.bagLen ≠ [] → d.ctx.pBagLen + d.bagLen.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpIL_c : d.ctx.pIfaceLen + d.cid < 2 ^ ws := by
    have hw : d.ifaceLen ≠ [] → d.ctx.pIfaceLen + d.ifaceLen.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hflat_off_lt : ∀ (p idx cap : ℕ) (xs : List ℕ),
      (xs ≠ [] → p + xs.length ≤ 2 ^ ws) → p < 2 ^ ws →
      xs.length = cap * d.ctx.B → idx < cap → p + idx * d.ctx.B < 2 ^ ws := fun p idx cap xs hw hp hlen hidx => by
    by_cases hB0 : d.ctx.B = 0
    · rw [hB0]; simp; exact hp
    · have := hw (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have h1 : (idx + 1) * d.ctx.B ≤ cap * d.ctx.B := Nat.mul_le_mul_right d.ctx.B hidx
      have h2 : idx * d.ctx.B + d.ctx.B = (idx + 1) * d.ctx.B := by ring
      wr_omega
  have hctx_w : ∀ x ∈ d.ctx.toList, x < 2 ^ ws := by assumption
  have hpBag_ws : d.ctx.pBag < 2 ^ ws := hctx_w _ (by simp [RefGraftCompCtx.toList])
  have hpIface_ws : d.ctx.pIface < 2 ^ ws := hctx_w _ (by simp [RefGraftCompCtx.toList])
  have htOff_lt : d.ctx.pBag + tVal * d.ctx.B < 2 ^ ws := hflat_off_lt _ tVal d.ctx.cap d.bagFlat (by assumption) hpBag_ws hbfL ht_lt
  have hcOff_lt : d.ctx.pIface + d.cid * d.ctx.B < 2 ^ ws := hflat_off_lt _ d.cid d.numComps d.ifaceFlat (by assumption) hpIface_ws hIFL hcid_lt
  have heOff_lt : pXBag + d.e * d.ctx.B < 2 ^ ws := hflat_off_lt _ d.e d.maxNodes d.xBag (by assumption) (by assumption) hXF he_lt
  have htOff_ws : tVal * d.ctx.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.ctx.B (le_of_lt ht_lt); wr_omega
  have hcOff_ws : d.cid * d.ctx.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.ctx.B (le_of_lt hcid_lt); wr_omega
  have heOff_ws : d.e * d.ctx.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.ctx.B (le_of_lt he_lt); wr_omega
  have hB_le_ws : 3 * d.ctx.B + 64 < 2 ^ ws := by
    have h1 : d.ctx.B ≤ d.ctx.cap * d.ctx.B := Nat.le_mul_of_pos_left _ (by wr_omega)
    have h2 : d.ctx.B ≤ d.ctx.localCap * d.ctx.B := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  sep_step -- mX := mem[pCtx + 1]
  have hmX1 : mX = d.ctx.mX := hmX; subst hmX1
  sep_step -- B := mem[pCtx + 4]
  have hB1 : B = d.ctx.B := hB; subst hB1
  sep_step -- pCnNode := mem[pCtx + 15]
  have hpCn1 : pCnNode = d.ctx.pCnNode := hpCnNode; subst hpCn1
  sep_step -- t := mem[pCnNode + e]
  have ht1 : t = tVal := ht.trans ht_get; subst ht1
  sep_step -- u := mX + e
  have hu1 : u = uVal := hu; subst hu1
  sep_step -- pBagLen := mem[pCtx + 8]
  have hpBL1 : pBagLen = d.ctx.pBagLen := hpBagLen; subst hpBL1
  sep_step -- bLen := mem[pBagLen + t]
  have hbl1 : bLen = bLenVal := hbLen.trans hbLen_get; subst hbl1
  sep_step -- pBag := mem[pCtx + 9]
  have hpBg1 : pBag = d.ctx.pBag := hpBag; subst hpBg1
  sep_step -- pIfaceLen := mem[pCtx + 22]
  have hpIL1 : pIfaceLen = d.ctx.pIfaceLen := hpIfaceLen; subst hpIL1
  sep_step -- iLen := mem[pIfaceLen + cid]
  have hil1 : iLen = iLenVal := hiLen.trans hiLen_get; subst hil1
  sep_step -- pIface := mem[pCtx + 23]
  have hpIf1 : pIface = d.ctx.pIface := hpIface; subst hpIf1
  sep_step -- tOff := t * B
  have hto1 : tOff = tVal * d.ctx.B := htOff; subst hto1
  sep_step -- cOff := cid * B
  have hco1 : cOff = d.cid * d.ctx.B := hcOff; subst hco1
  sep_step -- eOff := e * B
  have heo1 : eOff = d.e * d.ctx.B := heOff; subst heo1
  -- Call 1: interP
  sep_apply (assn_flat_split_row d.ctx.pBag hbfL ht_lt)
  sep_apply (assn_flat_split_row d.ctx.pIface hIFL hcid_lt)
  sep_apply (assn_flat_split_row pXBag hXF he_lt)
  have hcard_inter : ((List.take 0 (flatRow d.xBag d.ctx.B d.e)).toFinset ∪
      refGraftInterSet (flatRow d.bagFlat d.ctx.B tVal) (flatRow d.ifaceFlat d.ctx.B d.cid) bLenVal iLenVal).card ≤
      (flatRow d.xBag d.ctx.B d.e).length := by
    rw [hxRow_len]; simp only [List.take_zero, List.toFinset_nil, Finset.empty_union]; exact hinter_box trivial
  have hpad_x0 : (flatRow d.xBag d.ctx.B d.e).drop 0 =
      List.replicate ((flatRow d.xBag d.ctx.B d.e).length - 0) 0 := by
    rw [List.drop_zero, hxRow_len, Nat.sub_zero]; exact hxZero
  sep_step from (RefGraftInterRowIn.mk bLenVal iLenVal 0 (flatRow d.bagFlat d.ctx.B tVal)
    (flatRow d.ifaceFlat d.ctx.B d.cid) (flatRow d.xBag d.ctx.B d.e))
  clear hcard_inter hpad_x0
  rw [← hr0_def]
  sep_apply (assn_flat_split_row d.ctx.pBag hbfL ht_lt).symm
  sep_apply (assn_flat_split_row d.ctx.pIface hIFL hcid_lt).symm
  sep_apply (assn_flat_set_row pXBag hXF hr0_rlen he_lt).symm
  rw [← hxBag0_def]
  -- Transition A -> B
  sep_apply (refGraft_xbag_AB d.ctx pInF pLocPar pLocLeft pLocRight pXBagLen
    d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inBlk d.compId d.ifaceLen d.ifaceFlat
    d.inF d.locPar d.locLeft d.locRight d.xBagLen)
  sep_words
  have hpL_t : d.ctx.pLeft + tVal < 2 ^ ws := by
    have hw : d.leftL ≠ [] → d.ctx.pLeft + d.leftL.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpR_t : d.ctx.pRight + tVal < 2 ^ ws := by
    have hw : d.rightL ≠ [] → d.ctx.pRight + d.rightL.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpXL_e : pXBagLen + d.e < 2 ^ ws := by
    have hw : d.xBagLen ≠ [] → pXBagLen + d.xBagLen.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  -- Call 2: procChildP on chL
  sep_step -- pLeft := mem[pCtx + 6]
  have hpL1 : pLeft = d.ctx.pLeft := hpLeft; subst hpL1
  sep_step -- chL := mem[pLeft + t]
  have hchL1 : chL = chLVal := hchL.trans hchL_get; subst hchL1
  have hL_ok := hchs chLVal (List.mem_cons_self ..)
  have hcard_L := hcard_L_box trivial
  sep_step from (RefGraftProcessChildIn.mk d.ctx d.maxNodes chLVal d.cid uVal d.e r0.1
    d.inF d.inBlk d.compId d.locPar d.locLeft d.locRight d.xBagLen xBag0)
  clear hcard_L hL_ok
  rw [← hr1_def]
  -- Call 3: procChildP on chR
  sep_step -- pRight := mem[pCtx + 7]
  have hpR1 : pRight = d.ctx.pRight := hpRight; subst hpR1
  sep_step -- chR := mem[pRight + t]
  have hchR1 : chR = chRVal := hchR.trans hchR_get; subst hchR1
  have hR_ok := hchs chRVal (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcard_R := hcard_R_box trivial
  sep_step from (RefGraftProcessChildIn.mk d.ctx d.maxNodes chRVal d.cid uVal d.e r1.1
    d.inF d.inBlk d.compId r1.2.1 r1.2.2.1 r1.2.2.2.1 d.xBagLen r1.2.2.2.2)
  clear hcard_R hR_ok
  rw [← hr2_def] at hxLen_2 ⊢
  subst hxLen_2
  sep_step -- mem[pXBagLen + e] := xLen
  have hmod : refGraftBuildNodeXBagModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId
      d.ifaceLen d.ifaceFlat d.locPar d.locLeft d.locRight d.xBagLen d.xBag =
      (r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, d.xBagLen.set d.e r2.1, r2.2.2.2.2) := by
    unfold refGraftBuildNodeXBagModel; dsimp only; rw [← hr0_def, ← hxBag0_def, ← hr1_def, ← hr2_def]
  have hm_1 : r2.1 = (refGraftBuildNodeXBagModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId
      d.ifaceLen d.ifaceFlat d.locPar d.locLeft d.locRight d.xBagLen d.xBag).1 := by rw [hmod]
  have hm_2 : r2.2.1 = (refGraftBuildNodeXBagModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId
      d.ifaceLen d.ifaceFlat d.locPar d.locLeft d.locRight d.xBagLen d.xBag).2.1 := by rw [hmod]
  have hm_3 : r2.2.2.1 = (refGraftBuildNodeXBagModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId
      d.ifaceLen d.ifaceFlat d.locPar d.locLeft d.locRight d.xBagLen d.xBag).2.2.1 := by rw [hmod]
  have hm_4 : r2.2.2.2.1 = (refGraftBuildNodeXBagModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId
      d.ifaceLen d.ifaceFlat d.locPar d.locLeft d.locRight d.xBagLen d.xBag).2.2.2.1 := by rw [hmod]
  have hm_5 : d.xBagLen.set d.e r2.1 = (refGraftBuildNodeXBagModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId
      d.ifaceLen d.ifaceFlat d.locPar d.locLeft d.locRight d.xBagLen d.xBag).2.2.2.2.1 := by rw [hmod]
  have hm_6 : r2.2.2.2.2 = (refGraftBuildNodeXBagModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId
      d.ifaceLen d.ifaceFlat d.locPar d.locLeft d.locRight d.xBagLen d.xBag).2.2.2.2.2 := by rw [hmod]
  rw [hm_5, hm_2, hm_3, hm_4, hm_6, hm_1]
  sep_step -- return xLen
  · rw [hxRow_len]
    have h1 : bLenVal * (45 * iLenVal + 110 * d.ctx.B + 230) ≤ d.ctx.B * (45 * d.ctx.B + 110 * d.ctx.B + 230) :=
      Nat.mul_le_mul hbLen_le (by wr_omega)
    have h4 : d.ctx.B * (45 * d.ctx.B + 110 * d.ctx.B + 230) = 155 * (d.ctx.B * d.ctx.B) + 230 * d.ctx.B := by ring
    wr_omega
  · rw [hxBag0_e]; exact hr0_sort
  · rw [hxBag0_e]; exact hr0_pad
  · rw [hbagRow_len]; exact hbLen_le
  · exact List.Pairwise.nil

structure RefGraftBuildNodeBagIn where
  ctx : RefGraftCompCtx
  maxNodes : ℕ
  e : ℕ
  cid : ℕ
  xLen : ℕ
  cnNode : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  inX : List ℕ
  mapV : List ℕ
  compId : List ℕ
  locBL : List ℕ
  locBag : List ℕ
  xBag : List ℕ

def RefGraftBuildNodeBagValid (d : RefGraftBuildNodeBagIn) : Prop :=
  let t := d.cnNode.getD d.e 0
  let u := d.ctx.mX + d.e
  let bLen := d.bagLen.getD t 0
  let bagRow := flatRow d.bagFlat d.ctx.B t
  let m1 := refGraftMergeRowModel (flatRow d.xBag d.ctx.B d.e) d.xLen 0 (flatRow d.locBag d.ctx.B u)
  d.e < d.maxNodes ∧ u < d.ctx.localCap ∧ t < d.ctx.cap ∧
  bLen ≤ d.ctx.B ∧ d.xLen ≤ d.ctx.B ∧
  d.locBL.length = d.ctx.localCap ∧ d.locBag.length = d.ctx.localCap * d.ctx.B ∧
  d.xBag.length = d.maxNodes * d.ctx.B ∧
  flatRow d.locBag d.ctx.B u = List.replicate d.ctx.B 0 ∧
  (∀ j < bLen,
    let v := bagRow.getD j 0
    v < d.inX.length ∧ (d.inX.getD v 0 = 0 → 1 ≤ d.mapV.getD v 0 ∧ d.mapV.getD v 0 - 1 < d.compId.length)) ∧
  ((m1.2.take m1.1).toFinset ∪ refGraftFilterCompSet bagRow d.inX d.mapV d.compId bLen d.cid).card ≤ d.ctx.B

def refGraftBuildNodeBagSpec (ws : ℕ) : Spec RefGraftBuildNodeBagIn where
  pre := fun d args =>
    ⨆ (pCtx : ℕ) (pLocBL : ℕ) (pLocBag : ℕ) (pXBag : ℕ),
      ⌜args = [d.e, d.cid, d.xLen, pCtx, pLocBL, pLocBag, pXBag] ∧
        d.cnNode.length = d.maxNodes ∧ d.bagLen.length = d.ctx.cap ∧
        d.bagFlat.length = d.ctx.cap * d.ctx.B ∧ d.mapV.length = d.inX.length ∧
        RefGraftBuildNodeBagValid d ∧
        d.ctx.cap * d.ctx.B + d.ctx.localCap * d.ctx.B + d.maxNodes * d.ctx.B +
          d.ctx.localCap + d.maxNodes + d.ctx.B + 64 < 2 ^ ws⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pCnNode d.cnNode *
      Assn.list d.ctx.pBagLen d.bagLen * Assn.list d.ctx.pBag d.bagFlat *
      Assn.list d.ctx.pInX d.inX * Assn.list d.ctx.pMapV d.mapV *
      Assn.list d.ctx.pCompId d.compId *
      Assn.list pLocBL d.locBL * Assn.list pLocBag d.locBag * Assn.list pXBag d.xBag
  post := fun d args o =>
    ⨆ (pCtx : ℕ) (pLocBL : ℕ) (pLocBag : ℕ) (pXBag : ℕ),
      let r := refGraftBuildNodeBagModel d.ctx.mX d.ctx.B d.e d.cid d.xLen
        d.cnNode d.bagLen d.bagFlat d.inX d.mapV d.compId d.locBL d.locBag d.xBag
      ⌜args = [d.e, d.cid, d.xLen, pCtx, pLocBL, pLocBag, pXBag] ∧ o = 0⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pCnNode d.cnNode *
      Assn.list d.ctx.pBagLen d.bagLen * Assn.list d.ctx.pBag d.bagFlat *
      Assn.list d.ctx.pInX d.inX * Assn.list d.ctx.pMapV d.mapV *
      Assn.list d.ctx.pCompId d.compId *
      Assn.list pLocBL r.1 * Assn.list pLocBag r.2 * Assn.list pXBag d.xBag

set_option maxHeartbeats 600000 in
theorem refGraftBuildNodeBag_meets {ws : ℕ} {prog : Program} {f mergeP filterP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildNodeBag mergeP filterP))
    (hmg : Meets ws prog mergeP ((refGraftMergeRowSpec ws).withCost fun d _ =>
      d.srcLen * (110 * d.dstRow0.length + 190) + 30))
    (hflt : Meets ws prog filterP ((refGraftFilterCompRowSpec ws).withCost fun d _ =>
      d.bLen * (110 * d.dstRow0.length + 230) + 30)) :
    Meets ws prog f ((refGraftBuildNodeBagSpec ws).withCost fun d _ =>
      220 * (d.ctx.B * d.ctx.B) + 420 * d.ctx.B + 180) := by
  sep_enter d with hcnL hblL hbfL hML hvalid hws
  sep_words
  wr_set tVal := d.cnNode.getD d.e 0
  wr_set uVal := d.ctx.mX + d.e
  wr_set bLenVal := d.bagLen.getD tVal 0
  unfold RefGraftBuildNodeBagValid at hvalid
  rcases hvalid with ⟨he_lt, hu_lt, ht_lt, hbLen_le, hxLen_le, hBL, hBF, hXF, huZero, hvOk, hcard_m2⟩
  have hbagRow_len : (flatRow d.bagFlat d.ctx.B tVal).length = d.ctx.B := flatRow_length hbfL ht_lt
  have hxRow_len : (flatRow d.xBag d.ctx.B d.e).length = d.ctx.B := flatRow_length hXF he_lt
  have huRow_len : (flatRow d.locBag d.ctx.B uVal).length = d.ctx.B := flatRow_length hBF hu_lt
  obtain ⟨m1, hm1_def⟩ : ∃ v, v = refGraftMergeRowModel (flatRow d.xBag d.ctx.B d.e) d.xLen 0
      (flatRow d.locBag d.ctx.B uVal) := ⟨_, rfl⟩
  obtain ⟨m2, hm2_def⟩ : ∃ v, v = refGraftFilterCompRowModel (flatRow d.bagFlat d.ctx.B tVal)
      d.inX d.mapV d.compId d.cid bLenVal m1.1 m1.2 := ⟨_, rfl⟩
  have hcard_m1_aux : ((List.take 0 (flatRow d.locBag d.ctx.B uVal)).toFinset ∪
      ((flatRow d.xBag d.ctx.B d.e).take d.xLen).toFinset).card ≤ d.ctx.B := by
    simp only [List.take_zero, List.toFinset_nil, Finset.empty_union]
    have hle1 : ((flatRow d.xBag d.ctx.B d.e).take d.xLen).toFinset.card ≤
        ((flatRow d.xBag d.ctx.B d.e).take d.xLen).length := List.toFinset_card_le _
    rw [List.length_take, hxRow_len] at hle1; wr_omega
  have hm1_p : m1.2.length = d.ctx.B ∧ m1.1 ≤ d.ctx.B ∧
      (m1.2.take m1.1).Pairwise (· < ·) ∧ m1.2.drop m1.1 = List.replicate (d.ctx.B - m1.1) 0 := by
    rw [hm1_def]
    have h := refGraftMergeRowModel_props (flatRow d.xBag d.ctx.B d.e) d.xLen 0 d.ctx.B
      (flatRow d.locBag d.ctx.B uVal) (by wr_omega) huRow_len (Nat.zero_le _) List.Pairwise.nil
      (by rw [List.drop_zero, Nat.sub_zero]; exact huZero) hcard_m1_aux d.xLen le_rfl
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  rcases hm1_p with ⟨hm1_rlen, hm1_len, hm1_sort, hm1_pad⟩
  have hcard_m2_box : True → ((m1.2.take m1.1).toFinset ∪
      refGraftFilterCompSet (flatRow d.bagFlat d.ctx.B tVal) d.inX d.mapV d.compId bLenVal d.cid).card ≤ d.ctx.B :=
    fun _ => by rw [hm1_def]; exact hcard_m2
  have hm2_rlen : m2.2.length = d.ctx.B := by
    rw [hm2_def]
    exact (refGraftFilterCompRowModel_props (flatRow d.bagFlat d.ctx.B tVal) d.inX d.mapV d.compId
      bLenVal d.cid m1.1 d.ctx.B m1.2 hm1_rlen hm1_len hm1_sort hm1_pad (hcard_m2_box trivial) bLenVal le_rfl).1
  clear hcard_m2 hcard_m1_aux
  have ht_get : d.cnNode[d.e]'(by wr_omega) = tVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hbLen_get : d.bagLen[tVal]'(by wr_omega) = bLenVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hctxL : d.ctx.toList.length = 24 := RefGraftCompCtx.toList_length d.ctx
  have hpCtx_end : pCtx + 24 ≤ 2 ^ ws := by
    have hw : d.ctx.toList ≠ [] → pCtx + d.ctx.toList.length ≤ 2 ^ ws := by assumption
    have := hw (by simp [RefGraftCompCtx.toList]); wr_omega
  have hpCn_e : d.ctx.pCnNode + d.e < 2 ^ ws := by
    have hw : d.cnNode ≠ [] → d.ctx.pCnNode + d.cnNode.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_t : d.ctx.pBagLen + tVal < 2 ^ ws := by
    have hw : d.bagLen ≠ [] → d.ctx.pBagLen + d.bagLen.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLocBL_u : pLocBL + uVal < 2 ^ ws := by
    have hw : d.locBL ≠ [] → pLocBL + d.locBL.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hflat_off_lt : ∀ (p idx cap : ℕ) (xs : List ℕ),
      (xs ≠ [] → p + xs.length ≤ 2 ^ ws) → p < 2 ^ ws →
      xs.length = cap * d.ctx.B → idx < cap → p + idx * d.ctx.B < 2 ^ ws := fun p idx cap xs hw hp hlen hidx => by
    by_cases hB0 : d.ctx.B = 0
    · rw [hB0]; simp; exact hp
    · have := hw (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have h1 : (idx + 1) * d.ctx.B ≤ cap * d.ctx.B := Nat.mul_le_mul_right d.ctx.B hidx
      have h2 : idx * d.ctx.B + d.ctx.B = (idx + 1) * d.ctx.B := by ring
      wr_omega
  have hctx_w : ∀ x ∈ d.ctx.toList, x < 2 ^ ws := by assumption
  have hpBag_ws : d.ctx.pBag < 2 ^ ws := hctx_w _ (by simp [RefGraftCompCtx.toList])
  have htOff_lt : d.ctx.pBag + tVal * d.ctx.B < 2 ^ ws := hflat_off_lt _ tVal d.ctx.cap d.bagFlat (by assumption) hpBag_ws hbfL ht_lt
  have heOff_lt : pXBag + d.e * d.ctx.B < 2 ^ ws := hflat_off_lt _ d.e d.maxNodes d.xBag (by assumption) (by assumption) hXF he_lt
  have huOff_lt : pLocBag + uVal * d.ctx.B < 2 ^ ws := hflat_off_lt _ uVal d.ctx.localCap d.locBag (by assumption) (by assumption) hBF hu_lt
  have htOff_ws : tVal * d.ctx.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.ctx.B (le_of_lt ht_lt); wr_omega
  have heOff_ws : d.e * d.ctx.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.ctx.B (le_of_lt he_lt); wr_omega
  have huOff_ws : uVal * d.ctx.B < 2 ^ ws := by
    have := Nat.mul_le_mul_right d.ctx.B (show uVal ≤ d.ctx.localCap from le_of_lt hu_lt); wr_omega
  have hB_le_ws : 3 * d.ctx.B + 64 < 2 ^ ws := by
    have h1 : d.ctx.B ≤ d.ctx.cap * d.ctx.B := Nat.le_mul_of_pos_left _ (by wr_omega)
    have h2 : d.ctx.B ≤ d.ctx.localCap * d.ctx.B := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  sep_step -- mX := mem[pCtx + 1]
  have hmX1 : mX = d.ctx.mX := hmX; subst hmX1
  sep_step -- B := mem[pCtx + 4]
  have hB1 : B = d.ctx.B := hB; subst hB1
  sep_step -- pCnNode := mem[pCtx + 15]
  have hpCn1 : pCnNode = d.ctx.pCnNode := hpCnNode; subst hpCn1
  sep_step -- t := mem[pCnNode + e]
  have ht1 : t = tVal := ht.trans ht_get; subst ht1
  sep_step -- u := mX + e
  have hu1 : u = uVal := hu; subst hu1
  sep_step -- pBagLen := mem[pCtx + 8]
  have hpBL1 : pBagLen = d.ctx.pBagLen := hpBagLen; subst hpBL1
  sep_step -- bLen := mem[pBagLen + t]
  have hbl1 : bLen = bLenVal := hbLen.trans hbLen_get; subst hbl1
  sep_step -- pBag := mem[pCtx + 9]
  have hpBg1 : pBag = d.ctx.pBag := hpBag; subst hpBg1
  sep_step -- tOff := t * B
  have hto1 : tOff = tVal * d.ctx.B := htOff; subst hto1
  sep_step -- eOff := e * B
  have heo1 : eOff = d.e * d.ctx.B := heOff; subst heo1
  sep_step -- uOff := u * B
  have huo1 : uOff = uVal * d.ctx.B := huOff; subst huo1
  -- Call 1: mergeP
  have hpad_u0 : (flatRow d.locBag d.ctx.B uVal).drop 0 =
      List.replicate ((flatRow d.locBag d.ctx.B uVal).length - 0) 0 := by
    rw [List.drop_zero, huRow_len, Nat.sub_zero]; exact huZero
  have hcard_m1 : ((List.take 0 (flatRow d.locBag d.ctx.B uVal)).toFinset ∪
      ((flatRow d.xBag d.ctx.B d.e).take d.xLen).toFinset).card ≤ (flatRow d.locBag d.ctx.B uVal).length := by
    rw [huRow_len]; simp only [List.take_zero, List.toFinset_nil, Finset.empty_union]
    have hle1 : ((flatRow d.xBag d.ctx.B d.e).take d.xLen).toFinset.card ≤
        ((flatRow d.xBag d.ctx.B d.e).take d.xLen).length := List.toFinset_card_le _
    rw [List.length_take, hxRow_len] at hle1; wr_omega
  sep_apply (assn_flat_split_row pXBag hXF he_lt)
  sep_apply (assn_flat_split_row pLocBag hBF hu_lt)
  sep_step from (RefGraftMergeRowIn.mk d.xLen 0 (flatRow d.xBag d.ctx.B d.e) (flatRow d.locBag d.ctx.B uVal))
  clear hcard_m1 hpad_u0
  rw [← hm1_def]
  sep_apply (assn_flat_split_row pXBag hXF he_lt).symm
  -- Call 2: filterP
  sep_step -- pInX := mem[pCtx + 11]
  have hpX1 : pInX = d.ctx.pInX := hpInX; subst hpX1
  sep_step -- pMapV := mem[pCtx + 13]
  have hpM1 : pMapV = d.ctx.pMapV := hpMapV; subst hpM1
  sep_step -- pCompId := mem[pCtx + 14]
  have hpC1 : pCompId = d.ctx.pCompId := hpCompId; subst hpC1
  sep_apply (assn_flat_split_row d.ctx.pBag hbfL ht_lt)
  have hcard_m2 := hcard_m2_box trivial
  sep_step from (RefGraftFilterCompRowIn.mk bLenVal d.cid m1.1 (flatRow d.bagFlat d.ctx.B tVal)
    d.inX d.mapV d.compId m1.2)
  clear hcard_m2
  rw [← hm2_def] at huLen_1 ⊢
  subst huLen_1
  sep_apply (assn_flat_split_row d.ctx.pBag hbfL ht_lt).symm
  sep_apply (assn_flat_set_row pLocBag hBF hm2_rlen hu_lt).symm
  sep_step -- mem[pLocBL + u] := uLen
  have hmod : refGraftBuildNodeBagModel d.ctx.mX d.ctx.B d.e d.cid d.xLen
      d.cnNode d.bagLen d.bagFlat d.inX d.mapV d.compId d.locBL d.locBag d.xBag =
      (d.locBL.set uVal m2.1, flatSetRow d.locBag d.ctx.B uVal m2.2) := by
    unfold refGraftBuildNodeBagModel; dsimp only; rw [← hm1_def, ← hm2_def]
  have hm_1 : d.locBL.set uVal m2.1 = (refGraftBuildNodeBagModel d.ctx.mX d.ctx.B d.e d.cid d.xLen
      d.cnNode d.bagLen d.bagFlat d.inX d.mapV d.compId d.locBL d.locBag d.xBag).1 := by rw [hmod]
  have hm_2 : flatSetRow d.locBag d.ctx.B (d.ctx.mX + d.e) m2.2 = (refGraftBuildNodeBagModel d.ctx.mX d.ctx.B d.e d.cid d.xLen
      d.cnNode d.bagLen d.bagFlat d.inX d.mapV d.compId d.locBL d.locBag d.xBag).2 := by rw [hmod]
  rw [hm_1, hm_2]
  sep_step -- return 0
  · rw [huRow_len, hm1_rlen]
    have h2 : d.xLen * (110 * d.ctx.B + 190) ≤ d.ctx.B * (110 * d.ctx.B + 190) :=
      Nat.mul_le_mul_right _ hxLen_le
    have h3 : bLenVal * (110 * d.ctx.B + 230) ≤ d.ctx.B * (110 * d.ctx.B + 230) :=
      Nat.mul_le_mul_right _ hbLen_le
    have h5 : d.ctx.B * (110 * d.ctx.B + 190) = 110 * (d.ctx.B * d.ctx.B) + 190 * d.ctx.B := by ring
    have h6 : d.ctx.B * (110 * d.ctx.B + 230) = 110 * (d.ctx.B * d.ctx.B) + 230 * d.ctx.B := by ring
    wr_omega
  · rw [hbagRow_len]; exact hbLen_le
  · rw [hm1_rlen]; exact hm1_pad
  · exact List.Pairwise.nil

private irreducible_def RefGraftOneNodeFrame1 (ctx : RefGraftCompCtx) (pLocBL pLocBag : ℕ)
    (inX mapV locBL locBag : List ℕ) : Assn :=
  Assn.list ctx.pInX inX * Assn.list ctx.pMapV mapV * Assn.list pLocBL locBL * Assn.list pLocBag locBag

private irreducible_def RefGraftOneNodeFrame2 (ctx : RefGraftCompCtx)
    (pInF pLocPar pLocLeft pLocRight pXBagLen : ℕ)
    (leftL rightL inBlk ifaceLen ifaceFlat inF locPar locLeft locRight xBagLen : List ℕ) : Assn :=
  Assn.list ctx.pLeft leftL * Assn.list ctx.pRight rightL * Assn.list ctx.pInBlk inBlk *
  Assn.list ctx.pIfaceLen ifaceLen * Assn.list ctx.pIface ifaceFlat * Assn.list pInF inF *
  Assn.list pLocPar locPar * Assn.list pLocLeft locLeft * Assn.list pLocRight locRight *
  Assn.list pXBagLen xBagLen

private lemma refGraft_oneNode_to_xbag (ctx : RefGraftCompCtx)
    (pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag : ℕ)
    (cnNode leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat inF : List ℕ)
    (st : RefGraftLocState) :
    Assn.list ctx.pCnNode cnNode * Assn.list pInF inF *
    RefGraftNodeROAssn ctx leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat *
    RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag st =
    Assn.list ctx.pCnNode cnNode * Assn.list ctx.pBagLen bagLen * Assn.list ctx.pBag bagFlat *
    Assn.list ctx.pIfaceLen ifaceLen * Assn.list ctx.pIface ifaceFlat * Assn.list pXBag st.2.2.2.2.2.2 *
    RefGraftXBagIdleA ctx pInF pLocPar pLocLeft pLocRight pXBagLen
      leftL rightL inBlk compId inF st.1 st.2.1 st.2.2.1 st.2.2.2.2.2.1 *
    RefGraftOneNodeFrame1 ctx pLocBL pLocBag inX mapV st.2.2.2.1 st.2.2.2.2.1 := by
  rw [RefGraftNodeROAssn_def, RefGraftLocAssn_def, RefGraftXBagIdleA_def, RefGraftOneNodeFrame1_def]; ac_rfl

private lemma refGraft_oneNode_xbag_to_bag (ctx : RefGraftCompCtx)
    (pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen : ℕ)
    (cnNode leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat
     inF locPar locLeft locRight locBL locBag xBagLen : List ℕ) :
    Assn.list ctx.pLeft leftL * Assn.list ctx.pRight rightL * Assn.list pInF inF *
    Assn.list ctx.pInBlk inBlk * Assn.list ctx.pCompId compId *
    Assn.list pLocPar locPar * Assn.list pLocLeft locLeft * Assn.list pLocRight locRight *
    Assn.list pXBagLen xBagLen *
    RefGraftXBagIdleB ctx cnNode bagLen bagFlat ifaceLen ifaceFlat *
    RefGraftOneNodeFrame1 ctx pLocBL pLocBag inX mapV locBL locBag =
    Assn.list ctx.pCnNode cnNode * Assn.list ctx.pBagLen bagLen * Assn.list ctx.pBag bagFlat *
    Assn.list ctx.pInX inX * Assn.list ctx.pMapV mapV * Assn.list ctx.pCompId compId *
    Assn.list pLocBL locBL * Assn.list pLocBag locBag *
    RefGraftOneNodeFrame2 ctx pInF pLocPar pLocLeft pLocRight pXBagLen
      leftL rightL inBlk ifaceLen ifaceFlat inF locPar locLeft locRight xBagLen := by
  rw [RefGraftXBagIdleB_def, RefGraftOneNodeFrame1_def, RefGraftOneNodeFrame2_def]; ac_rfl

private lemma refGraft_oneNode_bag_to_end (ctx : RefGraftCompCtx)
    (pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag : ℕ)
    (cnNode leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat
     inF locPar locLeft locRight locBL locBag xBagLen xBag : List ℕ) :
    Assn.list ctx.pCnNode cnNode * Assn.list ctx.pBagLen bagLen * Assn.list ctx.pBag bagFlat *
    Assn.list ctx.pInX inX * Assn.list ctx.pMapV mapV * Assn.list ctx.pCompId compId *
    Assn.list pLocBL locBL * Assn.list pLocBag locBag * Assn.list pXBag xBag *
    RefGraftOneNodeFrame2 ctx pInF pLocPar pLocLeft pLocRight pXBagLen
      leftL rightL inBlk ifaceLen ifaceFlat inF locPar locLeft locRight xBagLen =
    Assn.list ctx.pCnNode cnNode * Assn.list pInF inF *
    RefGraftNodeROAssn ctx leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat *
    RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag
      (locPar, locLeft, locRight, locBL, locBag, xBagLen, xBag) := by
  rw [RefGraftOneNodeFrame2_def, RefGraftNodeROAssn_def, RefGraftLocAssn_def]; ac_rfl

set_option maxHeartbeats 600000 in
theorem refGraftBuildOneCompNode_meets {ws : ℕ} {prog : Program} {f xBagP bagP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildOneCompNode xBagP bagP))
    (hxbag : Meets ws prog xBagP ((refGraftBuildNodeXBagSpec ws).withCost fun d _ =>
      375 * (d.ctx.B * d.ctx.B) + 610 * d.ctx.B + 560))
    (hbag : Meets ws prog bagP ((refGraftBuildNodeBagSpec ws).withCost fun d _ =>
      220 * (d.ctx.B * d.ctx.B) + 420 * d.ctx.B + 180)) :
    Meets ws prog f ((refGraftBuildOneNodeSpec ws).withCost fun d _ =>
      595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 800) := by
  sep_enter d with hcnL hLL_d hRL_d hblL hbfL hFL hBL_d hML hIL hIFL hvalid hws
  wr_set tVal := d.cnNode.getD d.e 0
  wr_set uVal := d.ctx.mX + d.e
  wr_set bLenVal := d.bagLen.getD tVal 0
  wr_set iLenVal := d.ifaceLen.getD d.cid 0
  wr_set chLVal := d.leftL.getD tVal d.ctx.cap
  wr_set chRVal := d.rightL.getD tVal d.ctx.cap
  obtain ⟨r0, hr0_def⟩ : ∃ v, v = refGraftInterRowModel (flatRow d.bagFlat d.ctx.B tVal)
      (flatRow d.ifaceFlat d.ctx.B d.cid) iLenVal bLenVal 0 (flatRow d.st.2.2.2.2.2.2 d.ctx.B d.e) := ⟨_, rfl⟩
  obtain ⟨xBag0, hxBag0_def⟩ : ∃ v, v = flatSetRow d.st.2.2.2.2.2.2 d.ctx.B d.e r0.2 := ⟨_, rfl⟩
  obtain ⟨r1, hr1_def⟩ : ∃ v, v = refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      chLVal d.cid uVal d.e r0.1 d.inF d.inBlk d.compId d.st.1 d.st.2.1 d.st.2.2.1 d.st.2.2.2.2.2.1 xBag0 := ⟨_, rfl⟩
  obtain ⟨r2, hr2_def⟩ : ∃ v, v = refGraftProcessChildModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      chRVal d.cid uVal d.e r1.1 d.inF d.inBlk d.compId r1.2.1 r1.2.2.1 r1.2.2.2.1 d.st.2.2.2.2.2.1 r1.2.2.2.2 := ⟨_, rfl⟩
  obtain ⟨m1, hm1_def⟩ : ∃ v, v = refGraftMergeRowModel (flatRow r2.2.2.2.2 d.ctx.B d.e) r2.1 0
      (flatRow d.st.2.2.2.2.1 d.ctx.B uVal) := ⟨_, rfl⟩
  obtain ⟨m2, hm2_def⟩ : ∃ v, v = refGraftFilterCompRowModel (flatRow d.bagFlat d.ctx.B tVal)
      d.inX d.mapV d.compId d.cid bLenVal m1.1 m1.2 := ⟨_, rfl⟩
  have hsteps := refGraftBuildOneNodeModel_step_props d hvalid hbfL
    r0 hr0_def xBag0 hxBag0_def r1 hr1_def r2 hr2_def m1 hm1_def m2 hm2_def
  unfold RefGraftOneNodeValid at hvalid
  rcases hvalid with ⟨he_lt, hu_lt, ht_lt, hcid_lt, hbLen_le, hiLen_le,
    hPL, hLL, hRL, hBL, hBF, hXL, hXF, hxZero, huZero, hvOk, hinter_le, hchs, hcard_all⟩
  clear hcard_all
  rcases hsteps with ⟨_, _, _, _, hcard_L, _, _, _, _, _, _, _, hcard_R,
    _, _, _, hr2_XF, hr2_len, _, _, _, _, hcard_m2, _⟩
  have hxbag_valid : RefGraftBuildNodeXBagValid (RefGraftBuildNodeXBagIn.mk d.ctx d.maxNodes d.numComps
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId d.ifaceLen d.ifaceFlat
      d.st.1 d.st.2.1 d.st.2.2.1 d.st.2.2.2.2.2.1 d.st.2.2.2.2.2.2) := by
    unfold RefGraftBuildNodeXBagValid; dsimp only
    exact ⟨he_lt, hu_lt, ht_lt, hcid_lt, hbLen_le, hiLen_le, hPL, hLL, hRL, hXL, hXF, hxZero,
      hinter_le, hchs, by rw [← hr0_def, ← hxBag0_def]; exact hcard_L,
      by rw [← hr0_def, ← hxBag0_def, ← hr1_def]; exact hcard_R⟩
  have hbag_valid : RefGraftBuildNodeBagValid (RefGraftBuildNodeBagIn.mk d.ctx d.maxNodes
      d.e d.cid r2.1 d.cnNode d.bagLen d.bagFlat d.inX d.mapV d.compId
      d.st.2.2.2.1 d.st.2.2.2.2.1 r2.2.2.2.2) := by
    unfold RefGraftBuildNodeBagValid; dsimp only
    exact ⟨he_lt, hu_lt, ht_lt, hbLen_le, hr2_len, hBL, hBF, hr2_XF, huZero, hvOk,
      by rw [← hm1_def]; exact hcard_m2⟩
  clear hinter_le hcard_L hcard_R hcard_m2
  have hxbag_eq : refGraftBuildNodeXBagModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId
      d.ifaceLen d.ifaceFlat d.st.1 d.st.2.1 d.st.2.2.1 d.st.2.2.2.2.2.1 d.st.2.2.2.2.2.2 =
      (r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, d.st.2.2.2.2.2.1.set d.e r2.1, r2.2.2.2.2) := by
    unfold refGraftBuildNodeXBagModel; dsimp only; rw [← hr0_def, ← hxBag0_def, ← hr1_def, ← hr2_def]
  have hbag_eq : refGraftBuildNodeBagModel d.ctx.mX d.ctx.B d.e d.cid r2.1
      d.cnNode d.bagLen d.bagFlat d.inX d.mapV d.compId d.st.2.2.2.1 d.st.2.2.2.2.1 r2.2.2.2.2 =
      (d.st.2.2.2.1.set uVal m2.1, flatSetRow d.st.2.2.2.2.1 d.ctx.B uVal m2.2) := by
    unfold refGraftBuildNodeBagModel; dsimp only; rw [← hm1_def, ← hm2_def]
  have hmod : refGraftBuildOneNodeModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.st =
      (r2.2.1, r2.2.2.1, r2.2.2.2.1,
       d.st.2.2.2.1.set uVal m2.1,
       flatSetRow d.st.2.2.2.2.1 d.ctx.B uVal m2.2,
       d.st.2.2.2.2.2.1.set d.e r2.1, r2.2.2.2.2) := by
    unfold refGraftBuildOneNodeModel; dsimp only
    rw [← hr0_def, ← hxBag0_def, ← hr1_def, ← hr2_def, ← hm1_def, ← hm2_def]
  sep_apply (refGraft_oneNode_to_xbag d.ctx pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag
    d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId d.ifaceLen d.ifaceFlat
    d.inF d.st)
  sep_step from (RefGraftBuildNodeXBagIn.mk d.ctx d.maxNodes d.numComps
    d.e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inF d.inBlk d.compId d.ifaceLen d.ifaceFlat
    d.st.1 d.st.2.1 d.st.2.2.1 d.st.2.2.2.2.2.1 d.st.2.2.2.2.2.2)
  rw [hxbag_eq]
  sep_apply (refGraft_oneNode_xbag_to_bag d.ctx pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen
    d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId d.ifaceLen d.ifaceFlat
    d.inF r2.2.1 r2.2.2.1 r2.2.2.2.1 d.st.2.2.2.1 d.st.2.2.2.2.1 (d.st.2.2.2.2.2.1.set d.e r2.1))
  sep_step from (RefGraftBuildNodeBagIn.mk d.ctx d.maxNodes
    d.e d.cid r2.1 d.cnNode d.bagLen d.bagFlat d.inX d.mapV d.compId
    d.st.2.2.2.1 d.st.2.2.2.2.1 r2.2.2.2.2)
  rw [hbag_eq]
  sep_apply (refGraft_oneNode_bag_to_end d.ctx pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag
    d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId d.ifaceLen d.ifaceFlat
    d.inF r2.2.1 r2.2.2.1 r2.2.2.2.1 (d.st.2.2.2.1.set uVal m2.1)
    (flatSetRow d.st.2.2.2.2.1 d.ctx.B uVal m2.2) (d.st.2.2.2.2.2.1.set d.e r2.1) r2.2.2.2.2)
  rw [← hmod]
  sep_step -- return 0

/-- Pure Pass B model: builds all `steps` nodes along `compHead[cid]`, returning `(lastE, st')`. -/
def refGraftBuildOneTreeModel (cap mX S_base localCap B numV head cid : ℕ)
    (cnNode cnNext leftL rightL bagLen bagFlat inX inF inBlk mapV compId ifaceLen ifaceFlat : List ℕ) :
    ℕ → ℕ → RefGraftLocState → ℕ × RefGraftLocState
  | 0, lastE, st => (lastE, st)
  | k + 1, lastE, st =>
    let r := refGraftBuildOneTreeModel cap mX S_base localCap B numV head cid
      cnNode cnNext leftL rightL bagLen bagFlat inX inF inBlk mapV compId ifaceLen ifaceFlat k lastE st
    let e := refGraftChainAt cnNext head k
    (e, refGraftBuildOneNodeModel cap mX S_base localCap B numV e cid
      cnNode leftL rightL bagLen bagFlat inX inF inBlk mapV compId ifaceLen ifaceFlat r.2)

wram_def refGraftBuildOneCompTree (oneNodeP : ℕ)
    (head, cnt, cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag) {
  pCnNext := mem[pCtx + 16]
  e := head
  step := 0
  lastE := 0
  while step < cnt {
    lastE := e
    _r := oneNodeP(e, cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag)
    e := mem[pCnNext + e]
    step := step + 1
  }
  return lastE
}

structure RefGraftBuildOneTreeIn where
  ctx : RefGraftCompCtx
  maxNodes : ℕ
  numComps : ℕ
  head : ℕ
  cnt : ℕ
  cid : ℕ
  cnNode : List ℕ
  cnNext : List ℕ
  leftL : List ℕ
  rightL : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  inX : List ℕ
  inF : List ℕ
  inBlk : List ℕ
  mapV : List ℕ
  compId : List ℕ
  ifaceLen : List ℕ
  ifaceFlat : List ℕ
  st : RefGraftLocState

def refGraftBuildOneTreeSpec (ws : ℕ) : Spec RefGraftBuildOneTreeIn where
  pre := fun d args =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ),
      ⌜args = [d.head, d.cnt, d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag] ∧
        d.cnNode.length = d.maxNodes ∧ d.cnNext.length = d.maxNodes ∧
        d.leftL.length = d.ctx.cap ∧ d.rightL.length = d.ctx.cap ∧
        d.bagLen.length = d.ctx.cap ∧ d.bagFlat.length = d.ctx.cap * d.ctx.B ∧
        d.inF.length = d.ctx.cap ∧ d.inBlk.length = d.ctx.cap ∧
        d.mapV.length = d.inX.length ∧
        d.ifaceLen.length = d.numComps ∧ d.ifaceFlat.length = d.numComps * d.ctx.B ∧
        (∀ k < d.cnt,
          let stK := (refGraftBuildOneTreeModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
            d.head d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF d.inBlk d.mapV d.compId
            d.ifaceLen d.ifaceFlat k 0 d.st).2
          RefGraftOneNodeValid d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
            d.maxNodes d.numComps (refGraftChainAt d.cnNext d.head k) d.cid
            d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF d.inBlk d.mapV d.compId
            d.ifaceLen d.ifaceFlat stK) ∧
        d.ctx.cap * d.ctx.B + d.ctx.localCap * d.ctx.B + d.maxNodes * d.ctx.B +
          d.numComps * d.ctx.B + d.ctx.localCap + d.maxNodes + d.cnt + d.ctx.B + 64 < 2 ^ ws⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pCnNode d.cnNode * Assn.list d.ctx.pCnNext d.cnNext *
      Assn.list pInF d.inF *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag d.st
  post := fun d args outLastE =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ),
      let r := refGraftBuildOneTreeModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.head d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.cnt 0 d.st
      ⌜args = [d.head, d.cnt, d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag] ∧
        outLastE = r.1⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pCnNode d.cnNode * Assn.list d.ctx.pCnNext d.cnNext *
      Assn.list pInF d.inF *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag r.2

private irreducible_def RefGraftBuildOneTreeInv (d : RefGraftBuildOneTreeIn)
    (step e lastE : ℕ) (stCur : RefGraftLocState) : Prop :=
  let r := refGraftBuildOneTreeModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
    d.head d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF d.inBlk d.mapV d.compId
    d.ifaceLen d.ifaceFlat step 0 d.st
  step ≤ d.cnt ∧ e = refGraftChainAt d.cnNext d.head step ∧ lastE = r.1 ∧ stCur = r.2

set_option maxHeartbeats 800000 in
theorem refGraftBuildOneCompTree_meets {ws : ℕ} {prog : Program} {f oneNodeP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildOneCompTree oneNodeP))
    (hnode : Meets ws prog oneNodeP ((refGraftBuildOneNodeSpec ws).withCost fun d _ =>
      595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 800)) :
    Meets ws prog f ((refGraftBuildOneTreeSpec ws).withCost fun d _ =>
      d.cnt * (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 860) + 35) := by
  sep_enter d with hcnL hnxL hLL hRL hblL hbfL hFL hBL hML hIL hIFL hvalAll hws
  sep_words
  have hctxL : d.ctx.toList.length = 24 := RefGraftCompCtx.toList_length d.ctx
  have hpCtx_end : pCtx + 24 ≤ 2 ^ ws := hwords (by simp [RefGraftCompCtx.toList])
  have hpNext_end : 0 < d.maxNodes → d.ctx.pCnNext + d.maxNodes ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- pCnNext := mem[pCtx + 16]
  have hpNx1 : pCnNext = d.ctx.pCnNext := hpCnNext; subst hpNx1
  sep_step -- e := head
  sep_step -- step := 0
  sep_step -- lastE := 0
  sep_while (fun st : ℕ × ℕ × ℕ × RefGraftLocState × ℕ =>
    (⟨[d.head, d.cnt, d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
       d.ctx.pCnNext, st.2.1, st.1, st.2.2.1, st.2.2.2.2],
      RefGraftBuildOneTreeInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      (d.cnt - st.1) * (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 860) + 14,
      [Assn.list pCtx d.ctx.toList, Assn.list d.ctx.pCnNode d.cnNode, Assn.list d.ctx.pCnNext d.cnNext,
       Assn.list pInF d.inF,
       RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
         d.ifaceLen d.ifaceFlat,
       RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag st.2.2.2.1]⟩ : SInv))
    (fun st => d.cnt - st.1)
    from (0, d.head, 0, d.st, 0)
    with ⟨step, e, lastE, stCur, r0⟩
  · rw [RefGraftBuildOneTreeInv_def] at hinv
    rcases hinv with ⟨hs_le, he_eq, hlast_eq, hst_eq⟩
    have hs_lt : step < d.cnt := by wr_omega
    have hval_k := hvalAll step hs_lt
    rw [← he_eq, ← hst_eq] at hval_k
    have he_lt : e < d.maxNodes := hval_k.1
    wr_set eNxt := d.cnNext[e]'(by wr_omega)
    have heNxt_get : d.cnNext.getD e 0 = eNxt := List.getD_eq_getElem _ _ (by wr_omega)
    have hpNext_e : d.ctx.pCnNext + e < 2 ^ ws := by have := hpNext_end (by wr_omega); wr_omega
    sep_step -- lastE := e
    sep_step from (RefGraftBuildOneNodeIn.mk d.ctx d.maxNodes d.numComps e d.cid
      d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat stCur)
    sep_step -- e := mem[pCnNext + e]
    have hinv' : RefGraftBuildOneTreeInv d (step + 1) eNxt e
        (refGraftBuildOneNodeModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
          e d.cid d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inF d.inBlk d.mapV d.compId
          d.ifaceLen d.ifaceFlat stCur) := by
      rw [RefGraftBuildOneTreeInv_def]; dsimp only [refGraftChainAt, refGraftBuildOneTreeModel]
      rw [← he_eq, heNxt_get, ← hst_eq]
      exact ⟨by wr_omega, rfl, rfl, rfl⟩
    sep_step -- step := step + 1
  · rw [RefGraftBuildOneTreeInv_def] at hinv
    rcases hinv with ⟨hs_le, _, hlast_eq, hst_eq⟩
    have hs_eq : step = d.cnt := by wr_omega
    subst hs_eq; subst hlast_eq; subst hst_eq
    sep_step -- return lastE
  · rw [RefGraftBuildOneTreeInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩

end RefGraftBuildCompNode

end MinorDecomp.Dyn
