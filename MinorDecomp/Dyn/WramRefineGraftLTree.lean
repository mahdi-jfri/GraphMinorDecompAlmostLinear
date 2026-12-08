module

public import MinorDecomp.Dyn.WramRefineGraftMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Complete Binary Heap `LTree` & Capped-Bucket Weighted `LTree` (`WramRefineGraftLTree`)

Pure weighted-tree theory for the graft (`refGraftComponents`,
`[Dyn2023, Lemma 5.13 & Lemma 5.16]`):
* `refGraftHeapLTree`: exact complete-binary-heap `LTree` topology built by `ltBuildBalanced`,
  with closed-form `depthHeight` and linear bound `sumDHM1 ≤ 2 * xs.length - 1`.
* `LTree.attachDirect` & `LTree.intSumLHeight`: leaf-direct grafting (`xs.length - 1` internal
  nodes, no unary leaf wrappers).
* `refGraftWeightedLTree`: `O(|xs|)` capped-bucket (`C_k = ceilLog2 |xs|`) weighted binary tree
  achieving `depthHeight ≤ 2 * Nat.log 2 Q + 5` and `intSumLHeight w ≤ 26 * Q`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

section RefGraftWeightedLTree

/-- Exact complete-binary-heap `LTree` topology matching `ltBuildBalanced` (`ltBalStep`):
internal nodes `0 .. len - 2` and leaves `len - 1 .. 2 * len - 2` carrying `xs[0 .. len - 1]`. -/
def refGraftHeapLTreeGo {α : Type*} (xs : List α) (i : ℕ) (hi : i < 2 * xs.length - 1) : LTree α :=
  let nInt := xs.length - 1
  if h : i < nInt then
    LTree.binary
      (refGraftHeapLTreeGo xs (2 * i + 1) (by wr_omega))
      (refGraftHeapLTreeGo xs (2 * i + 2) (by wr_omega))
  else
    LTree.leaf (xs[i - nInt]'(by wr_omega))
termination_by 2 * xs.length - 1 - i

def refGraftHeapLTree {α : Type*} (xs : List α) (hne : xs ≠ []) : LTree α :=
  refGraftHeapLTreeGo xs 0 (by cases xs with | nil => exact absurd rfl hne | cons _ _ => simp; wr_omega)

/-- Closed-form depthHeight of subtree rooted at heap index `i`:
`Nat.log 2 ((2 * len - 1) / (i + 1)) + 1`. -/
lemma refGraftHeapLTreeGo_depthHeight {α : Type*} (xs : List α) :
    ∀ (i : ℕ) (hi : i < 2 * xs.length - 1),
      (refGraftHeapLTreeGo xs i hi).depthHeight = Nat.log 2 ((2 * xs.length - 1) / (i + 1)) + 1 := by
  intro i
  induction d : 2 * xs.length - 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro hi
    rw [refGraftHeapLTreeGo]
    by_cases h : i < xs.length - 1
    · simp only [h, ↓reduceDIte, LTree.depthHeight]
      have hl := ih (2 * xs.length - 1 - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl (by wr_omega)
      have hr := ih (2 * xs.length - 1 - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl (by wr_omega)
      rw [hl, hr]
      wr_set M := 2 * xs.length - 1
      have hdiv_ge2 : 2 ≤ M / (i + 1) := by
        rw [Nat.le_div_iff_mul_le (by wr_omega)]; wr_omega
      have hdiv_l : M / (2 * i + 1 + 1) = (M / (i + 1)) / 2 := by
        rw [show 2 * i + 1 + 1 = (i + 1) * 2 by wr_omega, Nat.div_div_eq_div_mul]
      have hdiv_r_le : M / (2 * i + 2 + 1) ≤ M / (2 * i + 1 + 1) :=
        Nat.div_le_div_left (by wr_omega) (by wr_omega)
      have hlog_le : Nat.log 2 (M / (2 * i + 2 + 1)) ≤ Nat.log 2 (M / (2 * i + 1 + 1)) :=
        Nat.log_mono_right hdiv_r_le
      have hmax : max (Nat.log 2 (M / (2 * i + 1 + 1)) + 1) (Nat.log 2 (M / (2 * i + 2 + 1)) + 1) =
          Nat.log 2 (M / (2 * i + 1 + 1)) + 1 := by wr_omega
      rw [hmax, hdiv_l]
      have hlog_step : Nat.log 2 (M / (i + 1)) = Nat.log 2 ((M / (i + 1)) / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) hdiv_ge2
      wr_omega
    · simp only [h, ↓reduceDIte, LTree.depthHeight]
      have hdiv1 : (2 * xs.length - 1) / (i + 1) = 1 := by
        have h1 : i + 1 ≤ 2 * xs.length - 1 := by wr_omega
        have h2 : 2 * xs.length - 1 < 2 * (i + 1) := by wr_omega
        exact Nat.le_antisymm (Nat.div_lt_of_lt_mul (by wr_omega) |> Nat.lt_succ_iff.mp)
          (Nat.div_pos h1 (by wr_omega))
      rw [hdiv1]; simp

lemma refGraftHeapLTree_depthHeight_le {α : Type*} (xs : List α) (hne : xs ≠ [])
    {d : ℕ} (hlen : xs.length ≤ 2 ^ d) :
    (refGraftHeapLTree xs hne).depthHeight ≤ d + 1 := by
  unfold refGraftHeapLTree
  rw [refGraftHeapLTreeGo_depthHeight]
  simp only [Nat.zero_add, Nat.div_one]
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hlt : 2 * xs.length - 1 < 2 ^ (d + 1) := by rw [Nat.pow_succ]; wr_omega
  have := Nat.log_lt_of_lt_pow (by wr_omega : 2 * xs.length - 1 ≠ 0) hlt
  wr_omega

private def heapSubIndices (M i : ℕ) (_hi : i < M) : List ℕ :=
  if h : 2 * i + 2 < M then
    i :: (heapSubIndices M (2 * i + 1) (by wr_omega) ++ heapSubIndices M (2 * i + 2) (by wr_omega))
  else [i]
termination_by M - i

private lemma heapSubIndices_mem_iff {M : ℕ} (hM_odd : M % 2 = 1) :
    ∀ (i : ℕ) (hi : i < M),
      (∀ j ∈ heapSubIndices M i hi, j < M) ∧
      (heapSubIndices M i hi).Nodup ∧
      (∀ j ∈ heapSubIndices M i hi, i ≤ j) := by
  intro i
  induction d : M - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro hi
    rw [heapSubIndices]
    by_cases h : 2 * i + 2 < M
    · simp only [h, ↓reduceDIte]
      have ihl := ih (M - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl (by wr_omega)
      have ihr := ih (M - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl (by wr_omega)
      have hdisj : ∀ j, j ∈ heapSubIndices M (2 * i + 1) (by wr_omega) →
          j ∈ heapSubIndices M (2 * i + 2) (by wr_omega) → False := by
        have hanc : ∀ (k : ℕ) (hk : k < M) (j : ℕ), j ∈ heapSubIndices M k hk →
            ∃ s : ℕ, (j + 1) / 2 ^ s = k + 1 := by
          intro k
          induction d2 : M - k using Nat.strongRecOn generalizing k with
          | ind d2 ih2 =>
            intro hk j hj
            rw [heapSubIndices] at hj
            by_cases hk2 : 2 * k + 2 < M
            · simp only [hk2, ↓reduceDIte, List.mem_cons, List.mem_append] at hj
              rcases hj with rfl | hjL | hjR
              · exact ⟨0, by simp⟩
              · obtain ⟨s, hs⟩ := ih2 (M - (2 * k + 1)) (by wr_omega) (2 * k + 1) rfl (by wr_omega) j hjL
                refine ⟨s + 1, ?_⟩
                rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hs]; wr_omega
              · obtain ⟨s, hs⟩ := ih2 (M - (2 * k + 2)) (by wr_omega) (2 * k + 2) rfl (by wr_omega) j hjR
                refine ⟨s + 1, ?_⟩
                rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hs]; wr_omega
            · simp only [hk2, ↓reduceDIte, List.mem_singleton] at hj
              exact ⟨0, by simp [hj]⟩
        intro j hjl hjr
        obtain ⟨s1, hs1⟩ := hanc (2 * i + 1) (by wr_omega) j hjl
        obtain ⟨s2, hs2⟩ := hanc (2 * i + 2) (by wr_omega) j hjr
        rcases lt_trichotomy s1 s2 with hlt | rfl | hgt
        · have heq : 2 * i + 2 + 1 = (2 * i + 1 + 1) / 2 ^ (s2 - s1) := by
            calc 2 * i + 2 + 1 = (j + 1) / 2 ^ s2 := hs2.symm
              _ = (j + 1) / (2 ^ s1 * 2 ^ (s2 - s1)) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
              _ = ((j + 1) / 2 ^ s1) / 2 ^ (s2 - s1) := (Nat.div_div_eq_div_mul ..).symm
              _ = (2 * i + 1 + 1) / 2 ^ (s2 - s1) := by rw [hs1]
          have hpow : 2 ≤ 2 ^ (s2 - s1) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ s2 - s1 by wr_omega); simpa using this
          have hle : (2 * i + 1 + 1) / 2 ^ (s2 - s1) ≤ (2 * i + 1 + 1) / 2 :=
            Nat.div_le_div_left hpow (by decide)
          wr_omega
        · wr_omega
        · have heq : 2 * i + 1 + 1 = (2 * i + 2 + 1) / 2 ^ (s1 - s2) := by
            calc 2 * i + 1 + 1 = (j + 1) / 2 ^ s1 := hs1.symm
              _ = (j + 1) / (2 ^ s2 * 2 ^ (s1 - s2)) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
              _ = ((j + 1) / 2 ^ s2) / 2 ^ (s1 - s2) := (Nat.div_div_eq_div_mul ..).symm
              _ = (2 * i + 2 + 1) / 2 ^ (s1 - s2) := by rw [hs2]
          have hpow : 2 ≤ 2 ^ (s1 - s2) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ s1 - s2 by wr_omega); simpa using this
          have hle : (2 * i + 2 + 1) / 2 ^ (s1 - s2) ≤ (2 * i + 2 + 1) / 2 :=
            Nat.div_le_div_left hpow (by decide)
          wr_omega
      refine ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.mp hj with rfl | hj'
        · exact hi
        · rcases List.mem_append.mp hj' with hl | hr
          · exact ihl.1 j hl
          · exact ihr.1 j hr
      · rw [List.nodup_cons]
        refine ⟨fun hm => ?_, List.nodup_append.mpr ⟨ihl.2.1, ihr.2.1, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩⟩
        rcases List.mem_append.mp hm with hl | hr
        · have := ihl.2.2 i hl; wr_omega
        · have := ihr.2.2 i hr; wr_omega
      · rcases List.mem_cons.mp hj with rfl | hj'
        · exact le_rfl
        · rcases List.mem_append.mp hj' with hl | hr
          · have := ihl.2.2 j hl; wr_omega
          · have := ihr.2.2 j hr; wr_omega
    · simp only [h, ↓reduceDIte]
      exact ⟨fun j hj => by rw [List.mem_singleton.mp hj]; exact hi, List.nodup_singleton i,
        fun j hj => by rw [List.mem_singleton.mp hj]⟩

private lemma mem_heapSubIndices_zero {M : ℕ} (hM_odd : M % 2 = 1) :
    ∀ j < M, j ∈ heapSubIndices M 0 (by wr_omega) := by
  have hstep : ∀ (i : ℕ) (hi : i < M) (j : ℕ), j < M →
      (∃ s, (j + 1) / 2 ^ s = i + 1) → j ∈ heapSubIndices M i hi := by
    intro i
    induction d : M - i using Nat.strongRecOn generalizing i with
    | ind d ih =>
      intro hi j hj ⟨s, hs⟩
      rw [heapSubIndices]
      cases s with
      | zero =>
        simp only [Nat.pow_zero, Nat.div_one] at hs
        have hji : j = i := by wr_omega
        subst hji
        split_ifs <;> simp
      | succ s' =>
        have hj_ge : 2 * i + 1 ≤ j := by
          have hpow : 2 ≤ 2 ^ (s' + 1) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ s' + 1 by wr_omega); simpa using this
          have h1 : (i + 1) * 2 ^ (s' + 1) ≤ j + 1 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (le_of_eq hs.symm)
          have h2 : (i + 1) * 2 ≤ (i + 1) * 2 ^ (s' + 1) := Nat.mul_le_mul_left _ hpow
          wr_omega
        have h2i2 : 2 * i + 2 < M := by wr_omega
        simp only [h2i2, ↓reduceDIte, List.mem_cons, List.mem_append]
        right
        wr_set q := (j + 1) / 2 ^ s'
        have hq_div : q / 2 = i + 1 := by
          dsimp only [q]; rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact hs
        by_cases hq_even : q % 2 = 0
        · left
          have hq_eq : q = 2 * i + 1 + 1 := by wr_omega
          exact ih (M - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl (by wr_omega) j hj ⟨s', hq_eq⟩
        · right
          have hq_eq : q = 2 * i + 2 + 1 := by wr_omega
          exact ih (M - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl (by wr_omega) j hj ⟨s', hq_eq⟩
  intro j hj
  refine hstep 0 (by wr_omega) j hj ⟨Nat.log 2 (j + 1), ?_⟩
  have h1 : 2 ^ Nat.log 2 (j + 1) ≤ j + 1 := Nat.pow_log_le_self 2 (by wr_omega)
  have h2 : j + 1 < 2 ^ (Nat.log 2 (j + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (j + 1)
  rw [Nat.pow_succ] at h2
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by wr_omega)))
    (Nat.div_pos h1 (Nat.two_pow_pos _))

private lemma heapSubIndices_zero_perm {M : ℕ} (hM_odd : M % 2 = 1) :
    (heapSubIndices M 0 (by wr_omega)).Perm (List.range M) := by
  have hprops := heapSubIndices_mem_iff hM_odd 0 (by wr_omega)
  refine (List.perm_ext_iff_of_nodup hprops.2.1 List.nodup_range).mpr fun j => ?_
  rw [List.mem_range]
  exact ⟨hprops.1 j, mem_heapSubIndices_zero hM_odd j⟩

private lemma refGraftHeapLTreeGo_leaves_eq {α : Type*} (xs : List α) (hne : xs ≠ []) :
    ∀ (i : ℕ) (hi : i < 2 * xs.length - 1),
      (refGraftHeapLTreeGo xs i hi).leaves =
        ((heapSubIndices (2 * xs.length - 1) i hi).filter (fun j => decide (xs.length - 1 ≤ j))).map
          (fun j => xs.getD (j - (xs.length - 1)) (xs.head hne)) := by
  intro i
  induction d : 2 * xs.length - 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro hi
    rw [refGraftHeapLTreeGo, heapSubIndices]
    by_cases h : i < xs.length - 1
    · have h2 : 2 * i + 2 < 2 * xs.length - 1 := by wr_omega
      simp only [h, h2, ↓reduceDIte, LTree.leaves, List.filter_cons,
        show ¬ (xs.length - 1 ≤ i) by wr_omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.filter_append, List.map_append]
      rw [ih (2 * xs.length - 1 - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl (by wr_omega),
          ih (2 * xs.length - 1 - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl (by wr_omega)]
    · have h2 : ¬ (2 * i + 2 < 2 * xs.length - 1) := by wr_omega
      simp only [h, h2, ↓reduceDIte, LTree.leaves, List.filter_cons,
        show xs.length - 1 ≤ i by wr_omega, decide_true, ↓reduceIte, List.filter_nil,
        List.map_cons, List.map_nil]
      congr 1
      rw [List.getD_eq_getElem _ _ (by wr_omega)]

lemma refGraftHeapLTree_leaves_perm {α : Type*} (xs : List α) (hne : xs ≠ []) :
    (refGraftHeapLTree xs hne).leaves.Perm xs := by
  unfold refGraftHeapLTree
  rw [refGraftHeapLTreeGo_leaves_eq xs hne 0 _]
  have hodd : (2 * xs.length - 1) % 2 = 1 := by
    have := List.length_pos_of_ne_nil hne; wr_omega
  have hperm := ((heapSubIndices_zero_perm hodd).filter (fun j => decide (xs.length - 1 ≤ j))).map
    (fun j => xs.getD (j - (xs.length - 1)) (xs.head hne))
  refine hperm.trans ?_
  have hfilt : (List.range (2 * xs.length - 1)).filter (fun j => decide (xs.length - 1 ≤ j)) =
      (List.range xs.length).map (· + (xs.length - 1)) := by
    have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
    have hsplit : 2 * xs.length - 1 = (xs.length - 1) + xs.length := by wr_omega
    rw [hsplit, List.range_add, List.filter_append]
    have h1 : (List.range (xs.length - 1)).filter (fun j => decide (xs.length - 1 ≤ j)) = [] := by
      rw [List.filter_eq_nil_iff]; intro j hj; rw [List.mem_range] at hj; simp; wr_omega
    have h2 : ((List.range xs.length).map ((xs.length - 1) + ·)).filter (fun j => decide (xs.length - 1 ≤ j)) =
        (List.range xs.length).map ((xs.length - 1) + ·) := by
      rw [List.filter_eq_self]; intro j hj; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj; simp
    rw [h1, h2, List.nil_append]
    exact List.map_congr_left fun k _ => Nat.add_comm _ _
  rw [hfilt, List.map_map]
  have heq : ((List.range xs.length).map ((fun j => xs.getD (j - (xs.length - 1)) (xs.head hne)) ∘
      (· + (xs.length - 1)))) = xs := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Nat.add_sub_cancel]
    exact List.getD_eq_getElem _ _ h2
  rw [heq]

private lemma refGraftHeapLTreeGo_size_eq {α : Type*} (xs : List α) :
    ∀ (i : ℕ) (hi : i < 2 * xs.length - 1),
      (refGraftHeapLTreeGo xs i hi).size = (heapSubIndices (2 * xs.length - 1) i hi).length := by
  intro i
  induction d : 2 * xs.length - 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro hi
    rw [refGraftHeapLTreeGo, heapSubIndices]
    by_cases h : i < xs.length - 1
    · have h2 : 2 * i + 2 < 2 * xs.length - 1 := by wr_omega
      simp only [h, h2, ↓reduceDIte, LTree.size, List.length_cons, List.length_append]
      rw [ih (2 * xs.length - 1 - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl (by wr_omega),
          ih (2 * xs.length - 1 - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl (by wr_omega)]
    · have h2 : ¬ (2 * i + 2 < 2 * xs.length - 1) := by wr_omega
      simp [h, h2, LTree.size]

lemma refGraftHeapLTree_size {α : Type*} (xs : List α) (hne : xs ≠ []) :
    (refGraftHeapLTree xs hne).size = 2 * xs.length - 1 := by
  unfold refGraftHeapLTree
  rw [refGraftHeapLTreeGo_size_eq]
  have hodd : (2 * xs.length - 1) % 2 = 1 := by have := List.length_pos_of_ne_nil hne; wr_omega
  rw [(heapSubIndices_zero_perm hodd).length_eq, List.length_range]

private lemma refGraftHeapLTreeGo_sumDHM1_eq {α : Type*} (xs : List α) :
    ∀ (i : ℕ) (hi : i < 2 * xs.length - 1),
      (refGraftHeapLTreeGo xs i hi).sumDHM1 =
        ((heapSubIndices (2 * xs.length - 1) i hi).map
          (fun j => Nat.log 2 ((2 * xs.length - 1) / (j + 1)))).sum := by
  intro i
  induction d : 2 * xs.length - 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro hi
    have hdh := refGraftHeapLTreeGo_depthHeight xs i hi
    rw [refGraftHeapLTreeGo] at hdh ⊢
    rw [heapSubIndices]
    by_cases h : i < xs.length - 1
    · have h2 : 2 * i + 2 < 2 * xs.length - 1 := by wr_omega
      simp only [h, h2, ↓reduceDIte] at hdh ⊢
      simp only [LTree.sumDHM1, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
      rw [ih (2 * xs.length - 1 - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl (by wr_omega),
          ih (2 * xs.length - 1 - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl (by wr_omega)]
      simp only [LTree.depthHeight] at hdh
      wr_omega
    · have h2 : ¬ (2 * i + 2 < 2 * xs.length - 1) := by wr_omega
      simp only [h, h2, ↓reduceDIte] at hdh ⊢
      simp only [LTree.sumDHM1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      simp only [LTree.depthHeight] at hdh
      wr_omega

private lemma list_range_map_sum_eq_finset (f : ℕ → ℕ) :
    ∀ m : ℕ, ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j
  | 0 => rfl
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        Finset.sum_range_succ, list_range_map_sum_eq_finset f m]

/-- Exact linear bound `sumDHM1 ≤ 2 * xs.length - 1` for the complete binary heap `refGraftHeapLTree`. -/
lemma refGraftHeapLTree_sumDHM1_le {α : Type*} (xs : List α) (hne : xs ≠ []) :
    (refGraftHeapLTree xs hne).sumDHM1 ≤ 2 * xs.length - 1 := by
  unfold refGraftHeapLTree
  rw [refGraftHeapLTreeGo_sumDHM1_eq]
  wr_set M := 2 * xs.length - 1
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hodd : M % 2 = 1 := by wr_omega
  rw [((heapSubIndices_zero_perm hodd).map _).sum_eq, list_range_map_sum_eq_finset]
  wr_set L := Nat.log 2 M
  have hterm : ∀ j ∈ Finset.range M,
      Nat.log 2 (M / (j + 1)) = ∑ k ∈ Finset.range L, if 2 ^ (k + 1) ≤ M / (j + 1) then 1 else 0 := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hdiv_pos : 0 < M / (j + 1) := Nat.div_pos (by wr_omega) (by wr_omega)
    have hlog_le : Nat.log 2 (M / (j + 1)) ≤ L := Nat.log_mono_right (Nat.div_le_self M _)
    have hfilt : (∑ k ∈ Finset.range L, if 2 ^ (k + 1) ≤ M / (j + 1) then 1 else 0) =
        ((Finset.range L).filter (fun k => 2 ^ (k + 1) ≤ M / (j + 1))).card := by simp
    rw [hfilt]
    have heq : (Finset.range L).filter (fun k => 2 ^ (k + 1) ≤ M / (j + 1)) =
        Finset.range (Nat.log 2 (M / (j + 1))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hpow⟩
        have := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
        wr_omega
      · intro hk
        refine ⟨by wr_omega, ?_⟩
        exact Nat.pow_le_of_le_log (by wr_omega) (by wr_omega)
    rw [heq, Finset.card_range]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range L,
      (∑ j ∈ Finset.range M, if 2 ^ (k + 1) ≤ M / (j + 1) then 1 else 0) ≤ M / 2 ^ (k + 1) := by
    intro k _
    rw [show (∑ j ∈ Finset.range M, if 2 ^ (k + 1) ≤ M / (j + 1) then 1 else 0) =
        ((Finset.range M).filter (fun j => 2 ^ (k + 1) ≤ M / (j + 1))).card by simp]
    have hsub : (Finset.range M).filter (fun j => 2 ^ (k + 1) ≤ M / (j + 1)) ⊆
        Finset.range (M / 2 ^ (k + 1)) := by
      intro j hj
      obtain ⟨_, hpow⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range]
      have hmul : 2 ^ (k + 1) * (j + 1) ≤ M := (Nat.le_div_iff_mul_le (by wr_omega)).mp hpow
      have hle : j + 1 ≤ M / 2 ^ (k + 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rwa [Nat.mul_comm])
      wr_omega
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hsum_le : ∑ k ∈ Finset.range L, (∑ j ∈ Finset.range M, if 2 ^ (k + 1) ≤ M / (j + 1) then 1 else 0) ≤
      ∑ k ∈ Finset.range L, M / 2 ^ (k + 1) := Finset.sum_le_sum hinner
  have hgeo := LTree.sum_div_two_pow_le M L
  rw [Finset.sum_range_succ'] at hgeo
  simp only [Nat.pow_zero, Nat.div_one] at hgeo
  have hle_M : ∑ k ∈ Finset.range L, M / 2 ^ (k + 1) ≤ M := by
    have h1 : (∑ k ∈ Finset.range L, M / 2 ^ (k + 1)) + M ≤ M + M :=
      le_trans (Nat.le_add_right _ _) (by rwa [Nat.two_mul] at hgeo)
    exact Nat.le_of_add_le_add_right h1
  exact le_trans hsum_le hle_M

/-- Direct leaf attachment: attaches `f a` directly at `LTree.leaf a` (no extra `unary B` wrapper),
and creates a `BTree.binary B` node at each internal binary node (`xs.length - 1` new nodes). -/
def LTree.attachDirect {α : Type*} (B : Finset ℕ) (f : α → BTree) : LTree α → BTree
  | LTree.leaf a => f a
  | LTree.unary c => BTree.unary B (c.attachDirect B f)
  | LTree.binary l r => BTree.binary B (l.attachDirect B f) (r.attachDirect B f)

/-- Sum of `lheight w` over INTERNAL nodes only (matching `LTree.attachDirect`). -/
def LTree.intSumLHeight {α : Type*} (w : α → ℕ) : LTree α → ℕ
  | LTree.leaf _ => 0
  | LTree.unary c => (c.lheight w + 1) + c.intSumLHeight w
  | LTree.binary l r => (max (l.lheight w) (r.lheight w) + 1) + l.intSumLHeight w + r.intSumLHeight w

lemma LTree.intSumLHeight_le_sumLHeight {α : Type*} (w : α → ℕ) :
    ∀ T : LTree α, T.intSumLHeight w + (T.leaves.map w).sum = T.sumLHeight w
  | LTree.leaf a => by simp [intSumLHeight, sumLHeight, leaves]
  | LTree.unary c => by
      have ih := intSumLHeight_le_sumLHeight w c
      simp only [intSumLHeight, sumLHeight, leaves]; wr_omega
  | LTree.binary l r => by
      have ihl := intSumLHeight_le_sumLHeight w l
      have ihr := intSumLHeight_le_sumLHeight w r
      simp only [intSumLHeight, sumLHeight, leaves, List.map_append, List.sum_append]; wr_omega

lemma LTree.attachDirect_height {α : Type*} (B : Finset ℕ) (f : α → BTree) :
    ∀ T : LTree α, (T.attachDirect B f).height = T.lheight (fun a => (f a).height)
  | LTree.leaf a => rfl
  | LTree.unary c => by
      simp [attachDirect, BTree.height, lheight, attachDirect_height B f c]; wr_omega
  | LTree.binary l r => by
      simp [attachDirect, BTree.height, lheight, attachDirect_height B f l, attachDirect_height B f r]; wr_omega

lemma LTree.attachDirect_potential {α : Type*} (ℓ : ℕ) (B : Finset ℕ) (f : α → BTree) :
    ∀ T : LTree α, (T.attachDirect B f).potential ℓ =
      gFun ℓ B.card * T.intSumLHeight (fun a => (f a).height) +
      (T.leaves.map (fun a => (f a).potential ℓ)).sum
  | LTree.leaf a => by simp [attachDirect, intSumLHeight, leaves]
  | LTree.unary c => by
      simp only [attachDirect, BTree.potential, intSumLHeight, leaves,
        attachDirect_potential ℓ B f c, attachDirect_height B f c]
      ring
  | LTree.binary l r => by
      simp only [attachDirect, BTree.potential, intSumLHeight, leaves, List.map_append, List.sum_append,
        attachDirect_potential ℓ B f l, attachDirect_potential ℓ B f r,
        attachDirect_height B f l, attachDirect_height B f r]
      ring

lemma LTree.attachDirect_rootBag_superset {α : Type*} (B : Finset ℕ) (f : α → BTree)
    (T : LTree α) (hroot : ∀ a ∈ T.leaves, B ⊆ (f a).rootBag) :
    B ⊆ (T.attachDirect B f).rootBag := by
  cases T with
  | leaf a => exact hroot a (by simp [leaves])
  | unary _ => exact Finset.Subset.refl B
  | binary _ _ => exact Finset.Subset.refl B

lemma LTree.attachDirect_allVerts {α : Type*} (B : Finset ℕ) (f : α → BTree)
    (T : LTree α) (hroot : ∀ a ∈ T.leaves, B ⊆ (f a).rootBag) (v : ℕ) :
    v ∈ (T.attachDirect B f).allVerts ↔ v ∈ B ∨ ∃ a ∈ T.leaves, v ∈ (f a).allVerts := by
  induction T with
  | leaf a =>
    simp only [attachDirect, leaves, List.mem_singleton, exists_eq_left]
    constructor
    · intro hv; exact Or.inr hv
    · rintro (hvB | hva)
      · exact BTree.rootBag_subset_allVerts (f a) (hroot a (by simp [leaves]) hvB)
      · exact hva
  | unary c ih =>
    simp only [attachDirect, BTree.allVerts, leaves, Finset.mem_union]
    rw [ih hroot]; tauto
  | binary l r ihl ihr =>
    simp only [attachDirect, BTree.allVerts, leaves, Finset.mem_union, List.mem_append]
    rw [ihl (fun a ha => hroot a (by simp [leaves, ha])),
        ihr (fun a ha => hroot a (by simp [leaves, ha]))]
    constructor
    · rintro ((hvB | hvB | ⟨a, ha, hva⟩) | (hvB | ⟨a, ha, hva⟩))
      · exact Or.inl hvB
      · exact Or.inl hvB
      · exact Or.inr ⟨a, Or.inl ha, hva⟩
      · exact Or.inl hvB
      · exact Or.inr ⟨a, Or.inr ha, hva⟩
    · rintro (hvB | ⟨a, ha | ha, hva⟩)
      · exact Or.inl (Or.inl hvB)
      · exact Or.inl (Or.inr (Or.inr ⟨a, ha, hva⟩))
      · exact Or.inr (Or.inr ⟨a, ha, hva⟩)

lemma LTree.attachDirect_allBags {α : Type*} {P : Finset ℕ → Prop} (B : Finset ℕ) (f : α → BTree)
    (T : LTree α) (hB : P B) (hf : ∀ a ∈ T.leaves, (f a).AllBags P) :
    (T.attachDirect B f).AllBags P := by
  induction T with
  | leaf a => exact hf a (by simp [leaves])
  | unary c ih => exact ⟨hB, ih hf⟩
  | binary l r ihl ihr =>
    exact ⟨hB, ihl (fun a ha => hf a (by simp [leaves, ha])),
      ihr (fun a ha => hf a (by simp [leaves, ha]))⟩

lemma LTree.attachDirect_existsBag {α : Type*} {P : Finset ℕ → Prop} (B : Finset ℕ) (f : α → BTree)
    (T : LTree α) {a : α} (ha : a ∈ T.leaves) (hP : (f a).ExistsBag P) :
    (T.attachDirect B f).ExistsBag P := by
  induction T with
  | leaf x =>
    have hax : a = x := List.mem_singleton.mp ha
    exact hax ▸ hP
  | unary c ih => exact Or.inr (ih ha)
  | binary l r ihl ihr =>
    rcases List.mem_append.mp ha with hl | hr
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

lemma LTree.attachDirect_connectedBags {α : Type*} (B : Finset ℕ) (f : α → BTree) (T : LTree α)
    (hnd : T.leaves.Nodup)
    (hconn : ∀ a ∈ T.leaves, (f a).ConnectedBags)
    (hroot : ∀ a ∈ T.leaves, B ⊆ (f a).rootBag)
    (hdisj : ∀ a ∈ T.leaves, ∀ b ∈ T.leaves, a ≠ b → ∀ v, v ∈ (f a).allVerts → v ∈ (f b).allVerts → v ∈ B) :
    (T.attachDirect B f).ConnectedBags := by
  induction T with
  | leaf a => exact hconn a (by simp [leaves])
  | unary c ih =>
    exact ⟨ih hnd hconn hroot hdisj, fun v hvB _ => attachDirect_rootBag_superset B f c hroot hvB⟩
  | binary l r ihl ihr =>
    have hndL : l.leaves.Nodup := (List.nodup_append.mp hnd).1
    have hndR : r.leaves.Nodup := (List.nodup_append.mp hnd).2.1
    have hdisjLR := (List.nodup_append.mp hnd).2.2
    have hrL : ∀ a ∈ l.leaves, B ⊆ (f a).rootBag := fun a ha => hroot a (by simp [leaves, ha])
    have hrR : ∀ a ∈ r.leaves, B ⊆ (f a).rootBag := fun a ha => hroot a (by simp [leaves, ha])
    refine ⟨ihl hndL (fun a ha => hconn a (by simp [leaves, ha])) hrL
              (fun a ha b hb => hdisj a (by simp [leaves, ha]) b (by simp [leaves, hb])),
            ihr hndR (fun a ha => hconn a (by simp [leaves, ha])) hrR
              (fun a ha b hb => hdisj a (by simp [leaves, ha]) b (by simp [leaves, hb])),
            fun v hvB _ => attachDirect_rootBag_superset B f l hrL hvB,
            fun v hvB _ => attachDirect_rootBag_superset B f r hrR hvB,
            fun v hvl hvr => ?_⟩
    rcases (attachDirect_allVerts B f l hrL v).mp hvl with hvB | ⟨a, ha, hva⟩
    · exact hvB
    · rcases (attachDirect_allVerts B f r hrR v).mp hvr with hvB | ⟨b, hb, hvb⟩
      · exact hvB
      · exact hdisj a (by simp [leaves, ha]) b (by simp [leaves, hb]) (hdisjLR a ha b hb) v hva hvb

/-- Predicate asserting an `LTree α` has no unary nodes (hence it has one more leaf than internal
nodes). -/
def LTree.NoUnary {α : Type*} : LTree α → Prop
  | LTree.leaf _ => True
  | LTree.unary _ => False
  | LTree.binary l r => l.NoUnary ∧ r.NoUnary

/-- Capped bucket index computed in `O(1)` using `logTbl` of size `2 ^ C_k < 2 * k`:
`if Q / w < 2 ^ C_k then Nat.log 2 (Q / w) else C_k`. -/
def refGraftCappedBucket (k Q w : ℕ) : ℕ :=
  let Ck := LTree.ceilLog2 k
  let q := Q / w
  if q < 2 ^ Ck then Nat.log 2 q else Ck

lemma refGraftCappedBucket_le (k Q w : ℕ) : refGraftCappedBucket k Q w ≤ LTree.ceilLog2 k := by
  unfold refGraftCappedBucket
  dsimp only
  split_ifs with h
  · by_cases hq : Q / w = 0
    · simp [hq]
    · have := Nat.log_lt_of_lt_pow hq h; wr_omega
  · exact le_rfl

lemma refGraftCappedBucket_lt_iff {k Q w : ℕ} (hw : 1 ≤ w) (hwQ : w ≤ Q) :
    let Ck := LTree.ceilLog2 k
    let b := refGraftCappedBucket k Q w
    (b < Ck → Q / 2 ^ (b + 1) < w ∧ w ≤ Q / 2 ^ b) ∧
    (b = Ck → w ≤ Q / 2 ^ Ck) := by
  intro Ck b
  have hq_pos : 1 ≤ Q / w := Nat.div_pos hwQ hw
  unfold b refGraftCappedBucket
  dsimp only
  split_ifs with hlt
  · have hb_lt : Nat.log 2 (Q / w) < Ck := Nat.log_lt_of_lt_pow (by wr_omega) hlt
    refine ⟨fun _ => ?_, fun h => absurd h (ne_of_lt hb_lt)⟩
    have h1 : 2 ^ Nat.log 2 (Q / w) ≤ Q / w := Nat.pow_log_le_self 2 (by wr_omega)
    have h2 : Q / w < 2 ^ (Nat.log 2 (Q / w) + 1) := Nat.lt_pow_succ_log_self (by decide) (Q / w)
    constructor
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      exact (Nat.mul_comm ..) ▸ (Nat.div_lt_iff_lt_mul hw).mp h2
    · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
      have hmul := (Nat.le_div_iff_mul_le hw).mp h1
      exact (Nat.mul_comm ..) ▸ hmul
  · refine ⟨fun h => absurd h (lt_irrefl _), fun _ => ?_⟩
    have hge : 2 ^ Ck ≤ Q / w := Nat.le_of_not_lt hlt
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    have hmul := (Nat.le_div_iff_mul_le hw).mp hge
    exact (Nat.mul_comm ..) ▸ hmul

/-- Right-leaning binary spine joining a nonempty list of `LTree α`s without any unary nodes. -/
def refGraftJoinSpine {α : Type*} : (ts : List (LTree α)) → ts ≠ [] → LTree α
  | [t], _ => t
  | t :: t2 :: rest, _ => LTree.binary t (refGraftJoinSpine (t2 :: rest) (List.cons_ne_nil t2 rest))

private lemma refGraftJoinSpine_congr {α : Type*} {l1 l2 : List (LTree α)}
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) (heq : l1 = l2) :
    refGraftJoinSpine l1 h1 = refGraftJoinSpine l2 h2 := by
  subst heq; rfl

private lemma refGraftJoinSpine_cons {α : Type*} (t : LTree α) (ts : List (LTree α)) (h : ts ≠ []) :
    refGraftJoinSpine (t :: ts) (List.cons_ne_nil t ts) = LTree.binary t (refGraftJoinSpine ts h) := by
  cases ts with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- Capped-bucket weighted binary `LTree` that Phase 3b of `refGraftComponents` builds
(`O(|xs|)` time, strictly binary with `xs.length - 1` internal nodes). -/
def refGraftWeightedLTree {α : Type*} (w : α → ℕ) (xs : List α) (hne : xs ≠ []) : LTree α :=
  let Q := (xs.map w).sum
  let Ck := LTree.ceilLog2 xs.length
  let G : ℕ → List α := fun i => xs.filter fun a => decide (refGraftCappedBucket xs.length Q (w a) = i)
  let nonEmptyTrees : List (LTree α) :=
    (List.range (Ck + 1)).filterMap fun i =>
      if h : G i = [] then none else some (refGraftHeapLTree (G i) h)
  if hneT : nonEmptyTrees = [] then
    LTree.leaf (xs.head hne)
  else
    refGraftJoinSpine nonEmptyTrees hneT

private lemma refGraftHeapLTreeGo_noUnary {α : Type*} (xs : List α) :
    ∀ (i : ℕ) (hi : i < 2 * xs.length - 1), (refGraftHeapLTreeGo xs i hi).NoUnary := by
  intro i
  induction d : 2 * xs.length - 1 - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro hi
    rw [refGraftHeapLTreeGo]
    split_ifs with h
    · exact ⟨ih _ (by wr_omega) _ rfl _, ih _ (by wr_omega) _ rfl _⟩
    · trivial

private lemma refGraftJoinSpine_noUnary {α : Type*} :
    ∀ (ts : List (LTree α)) (h : ts ≠ []), (∀ t ∈ ts, t.NoUnary) → (refGraftJoinSpine ts h).NoUnary
  | [t], _, hall => hall t (List.mem_cons_self ..)
  | t :: t2 :: rest, _, hall =>
      ⟨hall t (List.mem_cons_self ..),
       refGraftJoinSpine_noUnary (t2 :: rest) (List.cons_ne_nil t2 rest)
         (fun u hu => hall u (List.mem_cons_of_mem _ hu))⟩

private lemma refGraftJoinSpine_leaves {α : Type*} :
    ∀ (ts : List (LTree α)) (h : ts ≠ []),
      (refGraftJoinSpine ts h).leaves = ts.flatMap LTree.leaves
  | [t], _ => by simp [refGraftJoinSpine]
  | t :: t2 :: rest, _ => by
      simp [refGraftJoinSpine, LTree.leaves, refGraftJoinSpine_leaves (t2 :: rest)]

private lemma spine_ck_bound (k : ℕ) (hk : 1 ≤ k) :
    let Ck := LTree.ceilLog2 k
    Ck * (2 * Ck + 2) ≤ 14 * k := by
  intro Ck
  have haux : ∀ C : ℕ, C * (2 * C + 2) ≤ 14 * (if C = 0 then 1 else 2 ^ (C - 1) + 1) := by
    intro C
    match C with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | C' + 5 =>
      suffices hind : ∀ m : ℕ, (m + 5) * (2 * m + 12) ≤ 14 * 2 ^ (m + 4) by
        have h1 := hind C'
        have h2 : (C' + 5) * (2 * (C' + 5) + 2) = (C' + 5) * (2 * C' + 12) := by ring
        have h3 : (if C' + 5 = 0 then 1 else 2 ^ (C' + 5 - 1) + 1) = 2 ^ (C' + 4) + 1 := by simp
        rw [h2, h3]; wr_omega
      intro m
      induction m with
      | zero => decide
      | succ m ihm =>
        have hpow : 14 * 2 ^ (m + 1 + 4) = 2 * (14 * 2 ^ (m + 4)) := by
          rw [show m + 1 + 4 = (m + 4) + 1 by wr_omega, Nat.pow_succ]; wr_omega
        have hlin : (m + 1 + 5) * (2 * (m + 1) + 12) ≤ 2 * ((m + 5) * (2 * m + 12)) := by
          have h1 : (m + 1 + 5) * (2 * (m + 1) + 12) = 2 * (m * m) + 26 * m + 84 := by ring
          have h2 : 2 * ((m + 5) * (2 * m + 12)) = 4 * (m * m) + 44 * m + 120 := by ring
          have hsq : 2 * (m * m) ≤ 4 * (m * m) := Nat.mul_le_mul_right _ (by decide)
          wr_omega
        wr_omega
  have hC := haux Ck
  have hk_ge : (if Ck = 0 then 1 else 2 ^ (Ck - 1) + 1) ≤ k := by
    split_ifs with h0
    · exact hk
    · have hk2 : 2 ≤ k := by
        by_contra hlt; have : k = 1 := by wr_omega
        subst this; simp [Ck, LTree.ceilLog2] at h0
      have hlt := LTree.two_pow_ceilLog2_pred_lt k hk2
      dsimp only [Ck]; wr_omega
  exact le_trans hC (Nat.mul_le_mul_left 14 hk_ge)

/-- **Main Capped-Bucket Weighted Tree Theorem (linear-time Lemma 5.13 for `refGraftComponents`):**
`refGraftWeightedLTree w xs hne` has:
1. `T.leaves.Perm xs`,
2. `T.NoUnary` (so `T` has `xs.length - 1` internal nodes),
3. `T.depthHeight ≤ 2 * Nat.log 2 Q + 5`,
4. `T.intSumLHeight w ≤ 26 * Q` (in fact `≤ 25 * Q`). -/
theorem refGraftWeightedLTree_spec {α : Type*} (w : α → ℕ) (xs : List α) (hne : xs ≠ [])
    (hpos : ∀ a ∈ xs, 1 ≤ w a) :
    let Q := (xs.map w).sum
    let T := refGraftWeightedLTree w xs hne
    T.leaves.Perm xs ∧
    T.NoUnary ∧
    T.depthHeight ≤ 2 * Nat.log 2 Q + 5 ∧
    T.intSumLHeight w ≤ 26 * Q := by
  intro Q T
  have hlen_pos : 1 ≤ xs.length := List.length_pos_of_ne_nil hne
  have hlen_le_Q : xs.length ≤ Q := by
    have : ∀ l : List α, (∀ a ∈ l, 1 ≤ w a) → l.length ≤ (l.map w).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons x rest ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := hl x (by simp)
        have := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)); wr_omega
    exact this xs hpos
  have hQ_pos : 1 ≤ Q := le_trans hlen_pos hlen_le_Q
  wr_set Ck := LTree.ceilLog2 xs.length
  let G : ℕ → List α := fun i => xs.filter fun a => decide (refGraftCappedBucket xs.length Q (w a) = i)
  have hG_mem : ∀ i a, a ∈ G i ↔ a ∈ xs ∧ refGraftCappedBucket xs.length Q (w a) = i := fun i a => by
    simp [G]
  have hperm_concat : ((List.range (Ck + 1)).flatMap G).Perm xs := by
    rw [List.perm_iff_count]
    intro a
    by_cases ha : a ∈ xs
    · wr_set i0 := refGraftCappedBucket xs.length Q (w a)
      have hi0 : i0 ≤ Ck := refGraftCappedBucket_le xs.length Q (w a)
      have hflat : List.count a ((List.range (Ck + 1)).flatMap G) =
          ((List.range (Ck + 1)).map (fun i => List.count a (G i))).sum := by
        induction (List.range (Ck + 1)) with
        | nil => simp
        | cons x rest ih => simp [List.flatMap_cons, List.count_append, ih]
      rw [hflat]
      have hcount_i : ∀ i ∈ List.range (Ck + 1),
          List.count a (G i) = if i = i0 then List.count a xs else 0 := by
        intro i _
        by_cases hieq : i = i0
        · subst hieq; simp [G, i0, List.count_filter]
        · simp only [hieq, ↓reduceIte]
          exact List.count_eq_zero_of_not_mem (fun hm => hieq ((hG_mem i a).mp hm).2.symm)
      rw [List.map_congr_left hcount_i]
      have hmem_r : i0 ∈ List.range (Ck + 1) := List.mem_range.mpr (by wr_omega)
      have hnd_r : (List.range (Ck + 1)).Nodup := List.nodup_range
      generalize List.range (Ck + 1) = L at hmem_r hnd_r
      induction L with
      | nil => cases hmem_r
      | cons x rest ih =>
        obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd_r
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem_r with rfl | hrest
        · have hz : (rest.map (fun i => if i = i0 then List.count a xs else 0)).sum = 0 := by
            rw [List.sum_eq_zero_iff]; intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
            have : z ≠ i0 := fun h => hx_not (h ▸ hz); simp [this]
          simp [hz]
        · have hxi : x ≠ i0 := fun h => hx_not (h ▸ hrest)
          simp [hxi, ih hrest hrest_nd]
    · have hnot : a ∉ (List.range (Ck + 1)).flatMap G := by
        intro hm; rw [List.mem_flatMap] at hm; obtain ⟨i, _, hai⟩ := hm; exact ha ((hG_mem i a).mp hai).1
      rw [List.count_eq_zero_of_not_mem hnot, List.count_eq_zero_of_not_mem ha]
  have hG_sum_le : ∀ i, ((G i).map w).sum ≤ Q := fun i =>
    List.Sublist.sum_le_sum (List.filter_sublist.map w) (fun _ _ => Nat.zero_le _)
  have hG_len_le : ∀ i ≤ Ck, (G i).length ≤ 2 ^ (i + 1) := by
    intro i hiCk
    by_cases hi_lt : i < Ck
    · have hlow : ∀ a ∈ G i, Q / 2 ^ (i + 1) + 1 ≤ w a := fun a ha => by
        obtain ⟨haxs, hb⟩ := (hG_mem i a).mp ha
        have hwa_le : w a ≤ Q := List.le_sum_of_mem (List.mem_map_of_mem haxs)
        have hspec := (refGraftCappedBucket_lt_iff (k := xs.length) (hpos a haxs) hwa_le).1 (by wr_omega)
        rw [hb] at hspec; wr_omega
      have hmul : (G i).length * (Q / 2 ^ (i + 1) + 1) ≤ ((G i).map w).sum := by
        have : ∀ l : List α, (∀ a ∈ l, Q / 2 ^ (i + 1) + 1 ≤ w a) →
            l.length * (Q / 2 ^ (i + 1) + 1) ≤ (l.map w).sum := by
          intro l hl; induction l with
          | nil => simp
          | cons x rest ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul]
            have := hl x (by simp); have := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)); wr_omega
        exact this (G i) hlow
      have hdiv_gt : Q < 2 ^ (i + 1) * (Q / 2 ^ (i + 1) + 1) := by
        have hmod := Nat.div_add_mod Q (2 ^ (i + 1))
        have hlt := Nat.mod_lt Q (Nat.two_pow_pos (i + 1))
        rw [Nat.mul_add, Nat.mul_one]; wr_omega
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans hmul (hG_sum_le i)) hdiv_gt))
    · have hieq : i = Ck := by wr_omega
      subst hieq
      calc (G Ck).length ≤ xs.length := List.length_filter_le ..
        _ ≤ 2 ^ Ck := LTree.le_two_pow_ceilLog2 xs.length hlen_pos
        _ ≤ 2 ^ (Ck + 1) := Nat.pow_le_pow_right (by decide) (by wr_omega)
  have hG_max_w : ∀ i ≤ Ck, ∀ a ∈ G i, w a ≤ Q / 2 ^ i := fun i hiCk a ha => by
    obtain ⟨haxs, hb⟩ := (hG_mem i a).mp ha
    have hwa_le : w a ≤ Q := List.le_sum_of_mem (List.mem_map_of_mem haxs)
    have hspec := refGraftCappedBucket_lt_iff (k := xs.length) (hpos a haxs) hwa_le
    by_cases hlt : i < Ck
    · have h1 := hspec.1 (by wr_omega); rw [hb] at h1; exact h1.2
    · have heq : i = Ck := by wr_omega
      subst heq; exact hspec.2 hb
  have hG_tree_bounds : ∀ (i : ℕ) (hiCk : i ≤ Ck) (hne_i : G i ≠ []),
      let ti := refGraftHeapLTree (G i) hne_i
      ti.depthHeight ≤ i + 2 ∧
      ti.lheight w ≤ Q / 2 ^ i + i + 1 ∧
      ti.intSumLHeight w ≤ 7 * ((G i).map w).sum + (if i = Ck then 2 * Q else 0) := by
    intro i hiCk hne_i ti
    have hdh : ti.depthHeight ≤ i + 2 :=
      refGraftHeapLTree_depthHeight_le (G i) hne_i (hG_len_le i hiCk)
    have hmax_w : ∀ a ∈ ti.leaves, w a ≤ Q / 2 ^ i := fun a ha =>
      hG_max_w i hiCk a ((refGraftHeapLTree_leaves_perm (G i) hne_i).mem_iff.mp ha)
    have hlh : ti.lheight w ≤ Q / 2 ^ i + i + 1 := by
      have := LTree.lheight_le_max_add_depthHeight w ti hmax_w; wr_omega
    have hsum1 := LTree.sumLHeight_le_size_mul_add_sumDHM1 w ti hmax_w
    have hsz : ti.size = 2 * (G i).length - 1 := refGraftHeapLTree_size (G i) hne_i
    have hdhm : ti.sumDHM1 ≤ 2 * (G i).length - 1 := refGraftHeapLTree_sumDHM1_le (G i) hne_i
    have hint_eq : ti.intSumLHeight w + ((G i).map w).sum = ti.sumLHeight w := by
      have h1 := LTree.intSumLHeight_le_sumLHeight w ti
      rwa [((refGraftHeapLTree_leaves_perm (G i) hne_i).map w).sum_eq] at h1
    have hlen_sum : (G i).length ≤ ((G i).map w).sum := by
      have : ∀ l : List α, (∀ a ∈ l, 1 ≤ w a) → l.length ≤ (l.map w).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons x rest ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := hl x (by simp); have := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)); wr_omega
      exact this (G i) (fun a ha => hpos a ((hG_mem i a).mp ha).1)
    refine ⟨hdh, hlh, ?_⟩
    by_cases hi_eq : i = Ck
    · subst hi_eq
      simp only [↓reduceIte]
      have hlen_Ck : (G Ck).length ≤ 2 ^ Ck :=
        le_trans (List.length_filter_le ..) (LTree.le_two_pow_ceilLog2 xs.length hlen_pos)
      have hsz_le : ti.size ≤ 2 * 2 ^ Ck := by wr_omega
      have hsz_mul : ti.size * (Q / 2 ^ Ck) ≤ 2 * Q := by
        calc ti.size * (Q / 2 ^ Ck) ≤ (2 * 2 ^ Ck) * (Q / 2 ^ Ck) := Nat.mul_le_mul_right _ hsz_le
          _ = 2 * (2 ^ Ck * (Q / 2 ^ Ck)) := Nat.mul_assoc ..
          _ ≤ 2 * Q := Nat.mul_le_mul_left 2 (Nat.mul_div_le Q _)
      wr_omega
    · simp only [hi_eq, ↓reduceIte, Nat.add_zero]
      have hM_le_2w : ∀ a ∈ G i, Q / 2 ^ i ≤ 2 * w a := fun a ha => by
        obtain ⟨haxs, hb⟩ := (hG_mem i a).mp ha
        have hwa_le : w a ≤ Q := List.le_sum_of_mem (List.mem_map_of_mem haxs)
        have h1 := ((refGraftCappedBucket_lt_iff (k := xs.length) (hpos a haxs) hwa_le).1 (by wr_omega)).1
        rw [hb] at h1
        have hdiv : Q / 2 ^ i ≤ 2 * (Q / 2 ^ (i + 1)) + 1 := by
          have : Q / 2 ^ (i + 1) = (Q / 2 ^ i) / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
          wr_omega
        wr_omega
      have hM_mul : (G i).length * (Q / 2 ^ i) ≤ 2 * ((G i).map w).sum := by
        have : ∀ l : List α, (∀ a ∈ l, Q / 2 ^ i ≤ 2 * w a) → l.length * (Q / 2 ^ i) ≤ 2 * (l.map w).sum := by
          intro l hl; induction l with
          | nil => simp
          | cons x rest ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul, Nat.mul_add]
            have := hl x (by simp); have := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)); wr_omega
        exact this (G i) hM_le_2w
      have hsz_mul : ti.size * (Q / 2 ^ i) ≤ 4 * ((G i).map w).sum := by
        calc ti.size * (Q / 2 ^ i) ≤ (2 * (G i).length) * (Q / 2 ^ i) := Nat.mul_le_mul_right _ (by wr_omega)
          _ = 2 * ((G i).length * (Q / 2 ^ i)) := Nat.mul_assoc ..
          _ ≤ 2 * (2 * ((G i).map w).sum) := Nat.mul_le_mul_left 2 hM_mul
          _ = 4 * ((G i).map w).sum := by ring
      wr_omega
  let bucketTreeOpt : ℕ → Option (LTree α) := fun i =>
    if h : G i = [] then none else some (refGraftHeapLTree (G i) h)
  have hspine : ∀ d : ℕ, ∀ i : ℕ, i + d = Ck →
      let ts := ((List.range (d + 1)).map (· + i)).filterMap bucketTreeOpt
      ∀ hne_ts : ts ≠ [],
        let Tr := refGraftJoinSpine ts hne_ts
        Tr.depthHeight ≤ Ck + d + 2 ∧
        Tr.lheight w ≤ Q / 2 ^ i + Ck + d + 1 ∧
        Tr.intSumLHeight w ≤
          7 * ((((List.range (d + 1)).map (· + i)).flatMap G).map w).sum +
          2 * Q +
          ∑ j ∈ Finset.range d, (Q / 2 ^ (i + j) + (Ck + (d - j) + 1)) := by
    intro d
    induction d with
    | zero =>
      intro i hi ts hne_ts Tr
      have hiCk : i = Ck := by wr_omega
      have hts_eq : ts = (match bucketTreeOpt i with | none => [] | some t => [t]) := by
        dsimp only [ts]
        rw [List.range_one, List.map_singleton, Nat.zero_add, List.filterMap_cons, List.filterMap_nil]
        cases bucketTreeOpt i <;> rfl
      by_cases hne_i : G i = []
      · exfalso; apply hne_ts; rw [hts_eq]; simp [bucketTreeOpt, hne_i]
      · have hts_s : ts = [refGraftHeapLTree (G i) hne_i] := by
          rw [hts_eq]; simp [bucketTreeOpt, hne_i]
        have hTr_eq : Tr = refGraftHeapLTree (G i) hne_i :=
          (refGraftJoinSpine_congr hne_ts (List.cons_ne_nil _ _) hts_s).trans rfl
        have htb := hG_tree_bounds i (by wr_omega) hne_i
        have htb3 : (refGraftHeapLTree (G i) hne_i).intSumLHeight w ≤ 7 * ((G i).map w).sum + 2 * Q := by
          have hite : (if i = Ck then 2 * Q else 0) = 2 * Q := by split_ifs; rfl
          have := htb.2.2; rwa [hite] at this
        rw [hTr_eq]
        simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, List.range_one,
          List.map_singleton, Nat.zero_add, List.flatMap_singleton]
        exact ⟨by have := htb.1; wr_omega, by have := htb.2.1; wr_omega, htb3⟩
    | succ d ih =>
      intro i hi ts hne_ts Tr
      have hiCk : i ≤ Ck := by wr_omega
      wr_set tsR := ((List.range (d + 1)).map (· + (i + 1))).filterMap bucketTreeOpt
      have hts_split : ts = (match bucketTreeOpt i with | none => [] | some t => [t]) ++ tsR := by
        dsimp only [ts, tsR]
        rw [List.range_succ_eq_map, List.map_cons, Nat.zero_add, List.filterMap_cons]
        have hmap : ((List.range (d + 1)).map Nat.succ).map (· + i) =
            (List.range (d + 1)).map (· + (i + 1)) := by
          rw [List.map_map]; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; wr_omega
        rw [hmap]
        cases bucketTreeOpt i <;> simp
      have hflat_split : ((List.range (d + 2)).map (· + i)).flatMap G =
          G i ++ ((List.range (d + 1)).map (· + (i + 1))).flatMap G := by
        rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, Nat.zero_add]
        congr 1
        rw [List.map_map]; congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; wr_omega
      have hsum_split : ∑ j ∈ Finset.range (d + 1), (Q / 2 ^ (i + j) + (Ck + (d + 1 - j) + 1)) =
          (Q / 2 ^ i + (Ck + (d + 1) + 1)) +
          ∑ j ∈ Finset.range d, (Q / 2 ^ ((i + 1) + j) + (Ck + (d - j) + 1)) := by
        rw [Finset.sum_range_succ']
        have hcong : ∑ j ∈ Finset.range d, (Q / 2 ^ (i + (j + 1)) + (Ck + (d + 1 - (j + 1)) + 1)) =
            ∑ j ∈ Finset.range d, (Q / 2 ^ ((i + 1) + j) + (Ck + (d - j) + 1)) :=
          Finset.sum_congr rfl fun j _ => by
            rw [show i + (j + 1) = (i + 1) + j by wr_omega, show d + 1 - (j + 1) = d - j by wr_omega]
        rw [hcong]; simp only [Nat.add_zero, Nat.sub_zero]; exact Nat.add_comm _ _
      have hdiv_le : Q / 2 ^ (i + 1) ≤ Q / 2 ^ i :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by wr_omega)) (Nat.two_pow_pos _)
      by_cases hne_i : G i = []
      · have hts_eq : ts = tsR := by rw [hts_split]; simp [bucketTreeOpt, hne_i]
        have hne_R : tsR ≠ [] := hts_eq ▸ hne_ts
        have hTr_eq : Tr = refGraftJoinSpine tsR hne_R := refGraftJoinSpine_congr hne_ts hne_R hts_eq
        have hR := ih (i + 1) (by wr_omega) hne_R
        have hR1 : (refGraftJoinSpine tsR hne_R).depthHeight ≤ Ck + d + 2 := hR.1
        have hR2 : (refGraftJoinSpine tsR hne_R).lheight w ≤ Q / 2 ^ (i + 1) + Ck + d + 1 := hR.2.1
        have hR3 : (refGraftJoinSpine tsR hne_R).intSumLHeight w ≤
            7 * ((((List.range (d + 1)).map (· + (i + 1))).flatMap G).map w).sum +
            2 * Q +
            ∑ j ∈ Finset.range d, (Q / 2 ^ ((i + 1) + j) + (Ck + (d - j) + 1)) := hR.2.2
        rw [hTr_eq, hflat_split, hne_i, List.nil_append, hsum_split]
        exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · wr_set ti := refGraftHeapLTree (G i) hne_i
        have htb := hG_tree_bounds i hiCk hne_i
        have htb1 : ti.depthHeight ≤ i + 2 := htb.1
        have htb2 : ti.lheight w ≤ Q / 2 ^ i + i + 1 := htb.2.1
        have htb3 : ti.intSumLHeight w ≤ 7 * ((G i).map w).sum := by
          have := htb.2.2; simp only [show i ≠ Ck by wr_omega, ↓reduceIte, Nat.add_zero] at this; exact this
        by_cases hne_R : tsR = []
        · have hts_eq : ts = [ti] := by rw [hts_split, hne_R]; simp [bucketTreeOpt, hne_i, ti]
          have hTr_eq : Tr = ti :=
            (refGraftJoinSpine_congr hne_ts (List.cons_ne_nil _ _) hts_eq).trans rfl
          rw [hTr_eq, hflat_split, List.map_append, List.sum_append]
          exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
        · have hts_eq : ts = ti :: tsR := by rw [hts_split]; simp [bucketTreeOpt, hne_i, ti]
          have hTr_eq : Tr = LTree.binary ti (refGraftJoinSpine tsR hne_R) :=
            (refGraftJoinSpine_congr hne_ts (List.cons_ne_nil ti tsR) hts_eq).trans
              (refGraftJoinSpine_cons ti tsR hne_R)
          have hR := ih (i + 1) (by wr_omega) hne_R
          have hR1 : (refGraftJoinSpine tsR hne_R).depthHeight ≤ Ck + d + 2 := hR.1
          have hR2 : (refGraftJoinSpine tsR hne_R).lheight w ≤ Q / 2 ^ (i + 1) + Ck + d + 1 := hR.2.1
          have hR3 : (refGraftJoinSpine tsR hne_R).intSumLHeight w ≤
              7 * ((((List.range (d + 1)).map (· + (i + 1))).flatMap G).map w).sum +
              2 * Q +
              ∑ j ∈ Finset.range d, (Q / 2 ^ ((i + 1) + j) + (Ck + (d - j) + 1)) := hR.2.2
          rw [hTr_eq, hflat_split, List.map_append, List.sum_append, hsum_split]
          simp only [LTree.depthHeight, LTree.lheight, LTree.intSumLHeight]
          have hmax_lh : max (ti.lheight w) ((refGraftJoinSpine tsR hne_R).lheight w) + 1 ≤
              Q / 2 ^ i + (Ck + (d + 1) + 1) := by wr_omega
          refine ⟨by wr_omega, by wr_omega, by wr_omega⟩
  wr_set tsAll := (List.range (Ck + 1)).filterMap bucketTreeOpt
  have htsAll_eq : ((List.range (Ck + 1)).map (· + 0)).filterMap bucketTreeOpt = tsAll := by
    congr 1; simp
  have htsAll_ne : tsAll ≠ [] := by
    intro hemp
    have h0 := hperm_concat.length_eq
    have hflat_nil : (List.range (Ck + 1)).flatMap G = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro i hi
      by_contra hne_i
      have : refGraftHeapLTree (G i) hne_i ∈ tsAll :=
        List.mem_filterMap.mpr ⟨i, hi, by simp [bucketTreeOpt, hne_i]⟩
      rw [hemp] at this; cases this
    rw [hflat_nil] at h0; simp at h0; exact hne (List.eq_nil_of_length_eq_zero h0.symm)
  have hT_eq : T = refGraftJoinSpine tsAll htsAll_ne := by
    dsimp only [T, refGraftWeightedLTree]
    split_ifs with h
    · exact absurd h htsAll_ne
    · rfl
  rw [hT_eq]
  have hsp := hspine Ck 0 (Nat.zero_add Ck) (htsAll_eq.symm ▸ htsAll_ne)
  rw [refGraftJoinSpine_congr (htsAll_eq.symm ▸ htsAll_ne) htsAll_ne htsAll_eq] at hsp
  have hflat0 : ((List.range (Ck + 1)).map (· + 0)).flatMap G = (List.range (Ck + 1)).flatMap G := by
    congr 1; simp
  rw [hflat0, (hperm_concat.map w).sum_eq] at hsp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [refGraftJoinSpine_leaves]
    have hperm_step : ∀ L : List ℕ,
        ((L.filterMap bucketTreeOpt).flatMap LTree.leaves).Perm (L.flatMap G) := by
      intro L; induction L with
      | nil => simp
      | cons i rest ih =>
        simp only [List.filterMap_cons, List.flatMap_cons]
        by_cases hne_i : G i = []
        · simp only [bucketTreeOpt, hne_i, ↓reduceDIte, List.nil_append]; exact ih
        · simp only [bucketTreeOpt, hne_i, ↓reduceDIte, List.flatMap_cons]
          exact (refGraftHeapLTree_leaves_perm (G i) hne_i).append ih
    exact (hperm_step (List.range (Ck + 1))).trans hperm_concat
  · refine refGraftJoinSpine_noUnary tsAll htsAll_ne fun t ht => ?_
    obtain ⟨i, _, hopt⟩ := List.mem_filterMap.mp ht
    dsimp only [bucketTreeOpt] at hopt
    split_ifs at hopt with hne_i
    injection hopt with ht_eq
    rw [← ht_eq]; exact refGraftHeapLTreeGo_noUnary (G i) 0 _
  · have h1 : Ck ≤ Nat.log 2 xs.length + 1 := LTree.ceilLog2_le_log_add_one xs.length
    have h2 : Nat.log 2 xs.length ≤ Nat.log 2 Q := Nat.log_mono_right hlen_le_Q
    have hsp1 := hsp.1; wr_omega
  · have hsum_split : ∑ j ∈ Finset.range Ck, (Q / 2 ^ (0 + j) + (Ck + (Ck - j) + 1)) ≤
        2 * Q + Ck * (2 * Ck + 2) := by
      rw [Finset.sum_add_distrib]
      apply Nat.add_le_add
      · have hgeo := LTree.sum_div_two_pow_le Q Ck
        have hcong : ∑ j ∈ Finset.range Ck, Q / 2 ^ (0 + j) = ∑ j ∈ Finset.range Ck, Q / 2 ^ j :=
          Finset.sum_congr rfl fun j _ => by simp
        rw [hcong]
        rw [Finset.sum_range_succ] at hgeo
        exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hgeo)
      · calc ∑ j ∈ Finset.range Ck, (Ck + (Ck - j) + 1)
            ≤ ∑ _j ∈ Finset.range Ck, (2 * Ck + 2) := Finset.sum_le_sum fun j _ => by wr_omega
          _ = Ck * (2 * Ck + 2) := by simp
    have hck_b : Ck * (2 * Ck + 2) ≤ 14 * Q :=
      le_trans (spine_ck_bound xs.length hlen_pos) (Nat.mul_le_mul_left 14 hlen_le_Q)
    have hsp3 := hsp.2.2; wr_omega

end RefGraftWeightedLTree

end MinorDecomp.Dyn
