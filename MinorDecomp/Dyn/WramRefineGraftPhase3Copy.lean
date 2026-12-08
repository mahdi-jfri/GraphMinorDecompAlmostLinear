module

public import MinorDecomp.Dyn.WramRefineGraftBridge3a

import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The rest of the copy of `D_X` (`refGraftDedupRight`, `refGraftCopyDXBags`)

Phase 3 copies `D_X` into the local arrays of the graft before it hangs the trees of the units
below the leaves. `refGraftCopyDXMeta` (`WramRefineGraftTree1.lean`) copies the links and the
bag sizes. The two procedures here do the rest, and they compute the models
`refGraftDedupRightModel` and `refGraftCopyDXBagsModel` that `refGraft_dx_copy_spec` reads.

1. `refGraftDedupRight` clears the right child of each node of `D_X` whose right child equals its
   left child. A node of the expansion may carry its only child in both links.
2. `refGraftCopyDXBags` copies the bag of each node of `D_X` from its row of stride `BX` into the
   row of stride `B` of the local bags. It copies only the first `xBL[u]` words, so the rest of the
   row keeps its zeros.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

section RefGraftDedupRight

/-- Clears `locRight[u]` to `localCap` when it equals `locLeft[u]`, for `u < mX`. -/
wram_def refGraftDedupRight (mX, localCap, pLocLeft, pLocRight) {
  u := 0
  while u < mX {
    l := mem[pLocLeft + u]
    r := mem[pLocRight + u]
    if r == l {
      mem[pLocRight + u] := localCap
    } else {
      r := r
    }
    u := u + 1
  }
  return 0
}

/-- The input of `refGraftDedupRight`: the number of nodes, the sentinel and the two arrays of
children. -/
structure RefGraftDedupRightIn where
  mX : ℕ
  localCap : ℕ
  locLeft : List ℕ
  locRight0 : List ℕ

/-- **Specification of `refGraftDedupRight`.** The right children become
`refGraftDedupRightModel`. -/
def refGraftDedupRightSpec (ws : ℕ) : Spec RefGraftDedupRightIn where
  pre := fun d args =>
    ⨆ (pLocLeft : ℕ) (pLocRight : ℕ),
      ⌜args = [d.mX, d.localCap, pLocLeft, pLocRight] ∧
        d.mX ≤ d.locLeft.length ∧ d.mX ≤ d.locRight0.length ∧ d.mX + d.localCap + 32 < 2 ^ ws⌝ *
      Assn.list pLocLeft d.locLeft * Assn.list pLocRight d.locRight0
  post := fun d args o =>
    ⨆ (pLocLeft : ℕ) (pLocRight : ℕ),
      ⌜args = [d.mX, d.localCap, pLocLeft, pLocRight] ∧ o = 0⌝ *
      Assn.list pLocLeft d.locLeft *
      Assn.list pLocRight (refGraftDedupRightModel d.localCap d.locLeft d.mX d.locRight0)

/-- The length of the right children does not change. -/
lemma refGraftDedupRightModel_length (localCap : ℕ) (locLeft : List ℕ) (k : ℕ)
    (locRight : List ℕ) :
    (refGraftDedupRightModel localCap locLeft k locRight).length = locRight.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [refGraftDedupRightModel]
    split_ifs <;> simp [ih]

private irreducible_def RefGraftDedupRightInv (d : RefGraftDedupRightIn) (u : ℕ)
    (lr : List ℕ) : Prop :=
  u ≤ d.mX ∧ lr = refGraftDedupRightModel d.localCap d.locLeft u d.locRight0

set_option maxHeartbeats 400000 in
/-- **`refGraftDedupRight` meets its spec** in `O(mX + 1)` steps. -/
theorem refGraftDedupRight_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftDedupRight) :
    Meets ws prog f ((refGraftDedupRightSpec ws).withCost fun d _ => 40 * d.mX + 20) := by
  sep_enter d with hlL hrL hws
  sep_words
  have hpL : 0 < d.locLeft.length → pLocLeft + d.locLeft.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpR : 0 < d.locRight0.length → pLocRight + d.locRight0.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  sep_step -- u := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[d.mX, d.localCap, pLocLeft, pLocRight, st.1, st.2.2.1, st.2.2.2],
      RefGraftDedupRightInv d st.1 st.2.1,
      40 * (d.mX - st.1) + 12,
      [Assn.list pLocLeft d.locLeft, Assn.list pLocRight st.2.1]⟩ : SInv))
    (fun st => d.mX - st.1)
    from (0, d.locRight0, 0, 0)
    with ⟨u, lr, l0, r0⟩
  · rw [RefGraftDedupRightInv_def] at hinv
    rcases hinv with ⟨hu_le, hlr⟩
    have hu_lt : u < d.mX := by wr_omega
    have hlrL : lr.length = d.locRight0.length := by
      rw [hlr, refGraftDedupRightModel_length]
    have hpL_u : pLocLeft + u < 2 ^ ws := by have := hpL (by wr_omega); wr_omega
    have hpR_u : pLocRight + u < 2 ^ ws := by have := hpR (by wr_omega); wr_omega
    have hl_get : d.locLeft.getD u d.localCap = d.locLeft[u]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    have hr_get : lr.getD u d.localCap = lr[u]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    sep_step -- l := mem[pLocLeft + u]
    sep_step -- r := mem[pLocRight + u]
    sep_step -- if r == l
    · sep_step -- mem[pLocRight + u] := localCap
      have hinv' : RefGraftDedupRightInv d (u + 1) (lr.set u d.localCap) := by
        rw [RefGraftDedupRightInv_def]; dsimp only [refGraftDedupRightModel]
        rw [← hlr, hl_get, hr_get]
        have h1 : (lr[u]'(by wr_omega) == d.locLeft[u]'(by wr_omega)) = true :=
          beq_iff_eq.mpr (by rw [← hl]; exact hcond_1)
        rw [h1]; exact ⟨by wr_omega, rfl⟩
      sep_step -- u := u + 1
    · sep_step -- r := r
      have hinv' : RefGraftDedupRightInv d (u + 1) lr := by
        rw [RefGraftDedupRightInv_def]; dsimp only [refGraftDedupRightModel]
        rw [← hlr, hl_get, hr_get]
        have h1 : (lr[u]'(by wr_omega) == d.locLeft[u]'(by wr_omega)) = false :=
          beq_false_of_ne (by rw [← hl]; exact hcond_1)
        rw [h1]; exact ⟨by wr_omega, rfl⟩
      sep_step -- u := u + 1
  · rw [RefGraftDedupRightInv_def] at hinv
    rcases hinv with ⟨hu_le, hlr⟩
    have hu_eq : u = d.mX := by wr_omega
    subst hu_eq; subst hlr
    sep_step -- return 0
  · rw [RefGraftDedupRightInv_def]; exact ⟨Nat.zero_le _, rfl⟩

end RefGraftDedupRight

section RefGraftCopyDXBags

/-- Copies the first `xBL[u]` words of the bag row `u` of `D_X` (stride `BX`) into the row `u` of
the local bags (stride `B`), for `u < mX`. -/
wram_def refGraftCopyDXBags (copyRowP : ℕ) (mX, BX, B, pXBL, pXBag, pLocBag) {
  u := 0
  while u < mX {
    bl := mem[pXBL + u]
    sOff := u * BX
    dOff := u * B
    _c := copyRowP(pXBag + sOff, pLocBag + dOff, bl)
    u := u + 1
  }
  return 0
}

/-- The input of `refGraftCopyDXBags`: the number of nodes, the two strides, the numbers of slots
of `D_X` and of the local arrays, the bag sizes and bags of `D_X`, and the local bags. -/
structure RefGraftCopyDXBagsIn where
  mX : ℕ
  BX : ℕ
  B : ℕ
  capX : ℕ
  localCap : ℕ
  xBL : List ℕ
  xBag : List ℕ
  locBag0 : List ℕ

/-- **Specification of `refGraftCopyDXBags`.** The local bags become
`refGraftCopyDXBagsModel`. -/
def refGraftCopyDXBagsSpec (ws : ℕ) : Spec RefGraftCopyDXBagsIn where
  pre := fun d args =>
    ⨆ (pXBL : ℕ) (pXBag : ℕ) (pLocBag : ℕ),
      ⌜args = [d.mX, d.BX, d.B, pXBL, pXBag, pLocBag] ∧
        d.mX ≤ d.capX ∧ d.mX ≤ d.localCap ∧ d.BX ≤ d.B ∧ d.mX ≤ d.xBL.length ∧
        d.xBag.length = d.capX * d.BX ∧ d.locBag0.length = d.localCap * d.B ∧
        (∀ u < d.mX, d.xBL.getD u 0 ≤ d.BX) ∧
        d.capX * d.BX + d.localCap * d.B + d.mX + d.B + 32 < 2 ^ ws⌝ *
      Assn.list pXBL d.xBL * Assn.list pXBag d.xBag * Assn.list pLocBag d.locBag0
  post := fun d args o =>
    ⨆ (pXBL : ℕ) (pXBag : ℕ) (pLocBag : ℕ),
      ⌜args = [d.mX, d.BX, d.B, pXBL, pXBag, pLocBag] ∧ o = 0⌝ *
      Assn.list pXBL d.xBL * Assn.list pXBag d.xBag *
      Assn.list pLocBag (refGraftCopyDXBagsModel d.BX d.B d.xBL d.xBag d.mX d.locBag0)

private irreducible_def RefGraftCopyDXBagsInv (d : RefGraftCopyDXBagsIn) (u : ℕ)
    (lb : List ℕ) : Prop :=
  u ≤ d.mX ∧ lb = refGraftCopyDXBagsModel d.BX d.B d.xBL d.xBag u d.locBag0

set_option maxHeartbeats 800000 in
/-- **`refGraftCopyDXBags` meets its spec** in `O(mX (B + 1) + 1)` steps, for a copy of rows
with the cost of `refGraftCopyRow_meets`. -/
theorem refGraftCopyDXBags_meets {ws : ℕ} {prog : Program} {f copyRowP : ℕ}
    (hp : prog.procs[f]? = some (refGraftCopyDXBags copyRowP))
    (hcopy : Meets ws prog copyRowP
      ((refGraftCopyRowSpec ws).withCost fun (len, _, _) _ => 35 * len + 25)) :
    Meets ws prog f ((refGraftCopyDXBagsSpec ws).withCost fun d _ =>
      d.mX * (35 * d.B + 60) + 20) := by
  sep_enter d with hmc hml hBX hblL hxbL hlbL hblOk hws
  sep_words
  have hpBL : 0 < d.xBL.length → pXBL + d.xBL.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpXB : 0 < d.xBag.length → pXBag + d.xBag.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpLB : 0 < d.locBag0.length → pLocBag + d.locBag0.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  sep_step -- u := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.mX, d.BX, d.B, pXBL, pXBag, pLocBag, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
        st.2.2.2.2.2],
      RefGraftCopyDXBagsInv d st.1 st.2.1,
      (d.mX - st.1) * (35 * d.B + 60) + 12,
      [Assn.list pXBL d.xBL, Assn.list pXBag d.xBag, Assn.list pLocBag st.2.1]⟩ : SInv))
    (fun st => d.mX - st.1)
    from (0, d.locBag0, 0, 0, 0, 0)
    with ⟨u, lb, bl0, s0, t0, c0⟩
  · rw [RefGraftCopyDXBagsInv_def] at hinv
    rcases hinv with ⟨hu_le, hlb⟩
    have hu_lt : u < d.mX := by wr_omega
    have hlbL' : lb.length = d.localCap * d.B := by
      rw [hlb]
      exact (refGraftCopyDXBagsModel_spec hxbL hlbL hBX u (by wr_omega) (by wr_omega)
        (fun v hv => hblOk v (by wr_omega))).1
    have hbl_le : d.xBL.getD u 0 ≤ d.BX := hblOk u hu_lt
    have hbl_get : d.xBL.getD u 0 = d.xBL[u]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hpBL_u : pXBL + u < 2 ^ ws := by have := hpBL (by wr_omega); wr_omega
    have hsLe : u * d.BX ≤ d.capX * d.BX := Nat.mul_le_mul_right _ (by wr_omega)
    have hdLe : u * d.B ≤ d.localCap * d.B := Nat.mul_le_mul_right _ (by wr_omega)
    have hsOff_ws : u * d.BX < 2 ^ ws := by wr_omega
    have hdOff_ws : u * d.B < 2 ^ ws := by wr_omega
    have hsRow : (flatRow d.xBag d.BX u).length = d.BX := flatRow_length hxbL (by wr_omega)
    have hdRow : (flatRow lb d.B u).length = d.B := flatRow_length hlbL' (by wr_omega)
    have hpXB_u : pXBag + u * d.BX < 2 ^ ws := by
      by_cases hB0 : d.BX = 0
      · rwa [hB0, Nat.mul_zero, Nat.add_zero]
      · have := hpXB (by rw [hxbL]; exact Nat.mul_pos (by wr_omega) (by wr_omega))
        have h1 : (u + 1) * d.BX ≤ d.capX * d.BX := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : u * d.BX + d.BX = (u + 1) * d.BX := by ring
        wr_omega
    have hpLB_u : pLocBag + u * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · rwa [hB0, Nat.mul_zero, Nat.add_zero]
      · have := hpLB (by rw [hlbL]; exact Nat.mul_pos (by wr_omega) (by wr_omega))
        have h1 : (u + 1) * d.B ≤ d.localCap * d.B := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : u * d.B + d.B = (u + 1) * d.B := by ring
        wr_omega
    sep_step -- bl := mem[pXBL + u]
    sep_step -- sOff := u * BX
    sep_step -- dOff := u * B
    subst hsOff hdOff
    sep_apply (assn_flat_split_row pXBag hxbL (show u < d.capX by wr_omega))
    sep_apply (assn_flat_split_row pLocBag hlbL' (show u < d.localCap by wr_omega))
    rw [← hbl_get] at hbl; subst hbl
    sep_step from ((d.xBL.getD u 0, flatRow d.xBag d.BX u, flatRow lb d.B u))
    have hrowL : ((flatRow d.xBag d.BX u).take (d.xBL.getD u 0) ++
        (flatRow lb d.B u).drop (d.xBL.getD u 0)).length = d.B := by
      simp only [List.length_append, List.length_take, List.length_drop, hsRow, hdRow]; wr_omega
    sep_apply (assn_flat_set_row pLocBag hlbL' hrowL (show u < d.localCap by wr_omega)).symm
    sep_apply (assn_flat_split_row pXBag hxbL (show u < d.capX by wr_omega)).symm
    have hinv' : RefGraftCopyDXBagsInv d (u + 1) (flatSetRow lb d.B u
        ((flatRow d.xBag d.BX u).take (d.xBL.getD u 0) ++
          (flatRow lb d.B u).drop (d.xBL.getD u 0))) := by
      rw [RefGraftCopyDXBagsInv_def]; dsimp only [refGraftCopyDXBagsModel]
      rw [← hlb]; exact ⟨by wr_omega, rfl⟩
    sep_step -- u := u + 1
  · rw [RefGraftCopyDXBagsInv_def] at hinv
    rcases hinv with ⟨hu_le, hlb⟩
    have hu_eq : u = d.mX := by wr_omega
    subst hu_eq; subst hlb
    sep_step -- return 0
  · rw [RefGraftCopyDXBagsInv_def]; exact ⟨Nat.zero_le _, rfl⟩

end RefGraftCopyDXBags

end MinorDecomp.Dyn
