module

public import MinorDecomp.Dyn.WramDynInitMath
import MinorDecomp.Wram.FastArithHook

/-!
# Array Initialization Helpers for `dynInit`

Provides two deterministic, parameter-free Word-RAM procedures used during empty-TD
initialization:
* `dynInitFreeStack`: fills `pFree[0..cap - m0)` with `m0, m0 + 1, ..., cap - 1` in `O(cap + 1)`
  time, leaving the tail zeroed.
* `dynInitRevOrder`: fills `pOrder[0..m0)` with `m0 - 1, m0 - 2, ..., 0` in `O(m0 + 1)` time.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section ArrayInitHelpers

/-- Writes `pFree[i] := m0 + i` for `0 ≤ i < cap - m0`, leaving `pFree[cap - m0 .. cap)` unchanged
(already zero), producing `initFreeList cap n` when `m0 = max n 1`. -/
wram_def dynInitFreeStack (pFree, m0, cap) {
  nFree := cap - m0
  i := 0
  while i < nFree {
    mem[pFree + i] := m0 + i
    i := i + 1
  }
  return nFree
}

def dynInitFreeStackSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (cap, n) args =>
    ⨆ pFree : ℕ,
      ⌜args = [pFree, max n 1, cap] ∧ max n 1 ≤ cap ∧ pFree + cap + 16 < 2 ^ ws⌝ *
      Assn.list pFree (List.replicate cap 0)
  post := fun (cap, n) args o =>
    ⨆ pFree : ℕ,
      ⌜args = [pFree, max n 1, cap] ∧ o = cap - max n 1⌝ *
      Assn.list pFree (initFreeList cap n)

private def initFreeStepList (cap m0 k : ℕ) : List ℕ :=
  (List.range cap).map fun j => if j < k then m0 + j else 0

private lemma initFreeStepList_len (cap m0 k : ℕ) : (initFreeStepList cap m0 k).length = cap := by
  simp [initFreeStepList]

private lemma initFreeStepList_zero (cap m0 : ℕ) :
    initFreeStepList cap m0 0 = List.replicate cap 0 := by
  apply List.ext_getElem <;> simp [initFreeStepList]

private lemma initFreeStepList_set {cap m0 k : ℕ} (hk : k < cap) :
    (initFreeStepList cap m0 k).set k (m0 + k) = initFreeStepList cap m0 (k + 1) := by
  apply List.ext_getElem
  · simp [initFreeStepList]
  · intro j h1 h2
    have hj : j < cap := by simpa [initFreeStepList] using h2
    by_cases hjk : j = k
    · subst hjk; simp [initFreeStepList]
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      simp only [initFreeStepList, List.getElem_map, List.getElem_range]
      have : (j < k) ↔ (j < k + 1) := by wr_omega
      simp [this]

private lemma initFreeStepList_full (cap n : ℕ) :
    initFreeStepList cap (max n 1) (cap - max n 1) = initFreeList cap n := rfl

theorem dynInitFreeStack_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dynInitFreeStack) :
    Meets ws prog f ((dynInitFreeStackSpec ws).withCost fun (cap, _) _ => 40 * cap + 30) := by
  sep_enter ⟨cap, n⟩ with hm_cap hws
  sep_words
  wr_set m0 := max n 1
  sep_step -- nFree := cap - m0
  sep_step -- i := 0
  sep_apply (show Assn.list pFree (List.replicate cap 0) =
    Assn.list pFree (initFreeStepList cap m0 0) by rw [initFreeStepList_zero])
  sep_while (fun k : ℕ =>
    (⟨[pFree, m0, cap, cap - m0, k],
      k ≤ cap - m0,
      40 * (cap - m0 - k) + 12,
      [Assn.list pFree (initFreeStepList cap m0 k)]⟩ : SInv))
    (fun k => cap - m0 - k)
    from 0 with k
  · have hk_cap : k < cap := by wr_omega
    have hlen : (initFreeStepList cap m0 k).length = cap := initFreeStepList_len cap m0 k
    sep_step -- mem[pFree + i] := m0 + i
    sep_apply (show Assn.list pFree ((initFreeStepList cap m0 k).set k (m0 + k)) =
      Assn.list pFree (initFreeStepList cap m0 (k + 1)) by rw [initFreeStepList_set hk_cap])
    sep_step -- i := i + 1
  · have hk_eq : k = cap - m0 := by wr_omega
    subst hk_eq
    sep_apply (show Assn.list pFree (initFreeStepList cap m0 (cap - m0)) =
      Assn.list pFree (initFreeList cap n) by rw [initFreeStepList_full])
    sep_step -- return nFree

/-- Writes `pOrder[i] := m0 - 1 - i` for `0 ≤ i < m0`, producing `initRevOrder m0`. -/
wram_def dynInitRevOrder (pOrder, m0) {
  i := 0
  while i < m0 {
    mem[pOrder + i] := m0 - 1 - i
    i := i + 1
  }
  return m0
}

def dynInitRevOrderSpec (ws : ℕ) : Spec ℕ where
  pre := fun m0 args =>
    ⨆ pOrder : ℕ,
      ⌜args = [pOrder, m0] ∧ pOrder + m0 + 16 < 2 ^ ws⌝ *
      Assn.block pOrder m0
  post := fun m0 args o =>
    ⨆ pOrder : ℕ,
      ⌜args = [pOrder, m0] ∧ o = m0⌝ *
      Assn.list pOrder (initRevOrder m0)

theorem dynInitRevOrder_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dynInitRevOrder) :
    Meets ws prog f ((dynInitRevOrderSpec ws).withCost fun m0 _ => 45 * m0 + 30) := by
  sep_enter m0 with hws
  sep_words
  sep_step -- i := 0
  sep_apply (show Assn.block pOrder m0 =
    Assn.list pOrder ((initRevOrder m0).take 0) * Assn.block (pOrder + 0) (m0 - 0) by simp)
  sep_while (fun k : ℕ =>
    (⟨[pOrder, m0, k],
      k ≤ m0,
      45 * (m0 - k) + 12,
      [Assn.list pOrder ((initRevOrder m0).take k), Assn.block (pOrder + k) (m0 - k)]⟩ : SInv))
    (fun k => m0 - k)
    from 0 with k
  · have hsplit : Assn.block (pOrder + k) (m0 - k) =
        (⨆ v : ℕ, pOrder + k ↦ v) * Assn.block (pOrder + (k + 1)) (m0 - (k + 1)) := by
      have h1 : m0 - k = 1 + (m0 - (k + 1)) := by wr_omega
      rw [h1, Assn.block_add, block_one_lb, show pOrder + k + 1 = pOrder + (k + 1) by wr_omega]
    sep_apply hsplit
    sep_step -- mem[pOrder + i] := m0 - 1 - i
    have htake : (initRevOrder m0).take (k + 1) = (initRevOrder m0).take k ++ [m0 - 1 - k] := by
      rw [List.take_succ_eq_append_getElem (by rw [initRevOrder_len]; exact hcond)]
      simp [initRevOrder]
    have hlen_tk : ((initRevOrder m0).take k).length = k := by
      rw [List.length_take, initRevOrder_len, Nat.min_eq_left (by wr_omega)]
    sep_apply (show Assn.list pOrder ((initRevOrder m0).take k) * (pOrder + k ↦ m0 - 1 - k) =
      Assn.list pOrder ((initRevOrder m0).take (k + 1)) by
      rw [htake, Assn.list_append, hlen_tk]; simp [Assn.list])
    sep_step -- i := i + 1
  · have hk_eq : k = m0 := by wr_omega
    subst k
    sep_apply (show Assn.list pOrder ((initRevOrder m0).take m0) * Assn.block (pOrder + m0) (m0 - m0) =
      Assn.list pOrder (initRevOrder m0) by
      rw [Nat.sub_self, Assn.block_zero, mul_one, List.take_of_length_le (by rw [initRevOrder_len])])
    sep_step -- return m0

end ArrayInitHelpers

end MinorDecomp.Dyn
