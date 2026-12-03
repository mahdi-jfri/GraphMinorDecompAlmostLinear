module

public import MinorDecomp.Society.DiskSmallMath
public import MinorDecomp.Society.DiskTestMath
public import MinorDecomp.Society.CompactAlgoParts
public import MinorDecomp.Wram.Module
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith

/-!
# Word-RAM helper procedures for `Disk` (Lemma 8.3), Part 1

This file implements and verifies the first stage of the linear-time Word-RAM algorithm for
**Lemma 8.3 (`Disk`)** (Section 8):

1. **Affine-to-block recovery (`tri_recover_block`, `meets_recover_block`):** recovers
   `Assn.block a n` from a precondition `P * Assn.free a n` whenever the postcondition owns no
   cells in `[a, a + n)`. This lets callers of `Planarity.planaritySpec` (whose postcondition
   drops unused scratch memory) return contiguous `Assn.block` regions for `diskSpec` and
   `diskSuppliedSpec` without modifying `MinorDecomp/Planarity/`.
2. **Small-boundary `Disk` emitter (`emitRange`, `markSitesList`, `emitSmallMapLe2`,
   `emitSmallMapEq3`, `emitSmallDisk`):** for `|Ω| ≤ 3`, emits the mark array `M_B` of `Ω` and
   `(smallDiskRendition S).encode` in `O(S.size + 1)` time and space.
3. **Auxiliary test-graph emitter (`emitCompPortPairs`, `emitRimAndSpokes`, `emitDiskTestRaw`):**
   for `4 ≤ |Ω|` and a 4-linked bag `B`, emits the raw multigraph `H_raw.encode` (`C_B` + omitted
   component terminal cliques + boundary cycle + outer hub wheel) whose simple shadow `H_test`
   satisfies `IsDiskTestGraph S B nB vOld vNew H_test` (`diskTestRaw_shadow_isDiskTestGraph`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Section 1: Recovering `Assn.block` from dropped `Assn.free` buffers -/

/-- If a triple starts with `P * Assn.free a n` and ends with `Q` whose owned heap is disjoint
from `Set.Ico a (a + n)`, then the same statement also ends with `Q * Assn.block a n`. -/
theorem tri_recover_block {w : ℕ} {p : Program} {P : Regs → Assn} {a n : ℕ}
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (ht : Tri w p (fun ρ => P ρ * Assn.free a n) s Q)
    (hdisj : ∀ o ρ h c, Q o ρ h c → ∀ x ∈ Set.Ico a (a + n), h x = none) :
    Tri w p (fun ρ => P ρ * Assn.free a n) s (fun o ρ => Q o ρ * Assn.block a n) := by
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, hP, hfree⟩ := hpre
  rw [Assn.free_eq_cells, Assn.cells_apply] at hfree
  obtain ⟨rfl, rfl⟩ := hfree
  have hok_Ico : ∀ x ∈ Set.Ico a (a + n), x < 2 ^ w :=
    Heap.addrOk_restrict.mp (Heap.addrOk_union.mp hok).2
  have hdf_Ico : ∀ x ∈ Set.Ico a (a + n), hf x = none :=
    Heap.disjoint_restrict_left.mp (Heap.disjoint_union_left.mp hd).2
  obtain ⟨o, st', k, h', c', hrun, hqgc, hd', hin', hok', hk⟩ :=
    ht st ω (h₁.union (Heap.restrict (Set.Ico a (a + n)) fun _ => 0)) hf (c₁ + 0)
      ⟨h₁, Heap.restrict (Set.Ico a (a + n)) (fun _ => 0), c₁, 0, hd12, rfl, rfl, hP,
        by rw [Assn.free_eq_cells]; exact ⟨rfl, rfl⟩⟩
      hd hin hok hw
  obtain ⟨hq, hgc, cq, cgc, hdqg, rfl, rfl, hQ, hGC⟩ := hqgc
  let hblk : Heap := Heap.restrict (Set.Ico a (a + n)) st'.mem
  have hd_qb : hq.Disjoint hblk :=
    (Heap.disjoint_restrict_left.mpr (hdisj o st'.regs hq cq hQ)).symm
  have hd_bf : hblk.Disjoint hf := Heap.disjoint_restrict_left.mpr hdf_Ico
  have hd_qf : hq.Disjoint hf := (Heap.disjoint_union_left.mp hd').1
  have hd_qbf : (hq.union hblk).Disjoint hf := Heap.disjoint_union_left.mpr ⟨hd_qf, hd_bf⟩
  have hblk_ok : Assn.block a n hblk 0 := by
    refine Assn.list_le_block (a := a) (n := n) (l := (List.range n).map fun i => st'.mem (a + i))
      (by simp) hblk 0 ?_
    rw [← Assn.cells_Ico_eq_list]; exact ⟨rfl, rfl⟩
  have hin_q : hq.In st'.mem := ((Heap.in_union hd').mp hin').1.of_union_left
  have hin_f : hf.In st'.mem := ((Heap.in_union hd').mp hin').2
  have hin_blk : hblk.In st'.mem := Heap.in_restrict.mpr fun _ _ => rfl
  refine ⟨o, st', k, hq.union hblk, cq + cgc, hrun, ?_,
    hd_qbf,
    (Heap.in_union hd_qbf).mpr ⟨(Heap.in_union hd_qb).mpr ⟨hin_q, hin_blk⟩, hin_f⟩,
    Heap.addrOk_union.mpr ⟨(Heap.addrOk_union.mp hok').1, Heap.addrOk_restrict.mpr hok_Ico⟩, hk⟩
  refine ⟨hq.union hblk, Heap.empty, cq + 0, cgc, Heap.disjoint_empty_right _,
    (Heap.union_empty _).symm, by wr_omega,
    ⟨hq, hblk, cq, 0, hd_qb, rfl, by wr_omega, hQ, hblk_ok⟩, hGC⟩

/-- Helper to check heap disjointness from `Set.Ico a (a + n)` on standard assertions. -/
theorem heap_disj_ico_list {b a n : ℕ} {xs : List ℕ} {h : Heap} {c : ℤ}
    (hh : Assn.list b xs h c) (hdisj : b + xs.length ≤ a ∨ a + n ≤ b) :
    ∀ x ∈ Set.Ico a (a + n), h x = none := by
  rw [Assn.list_eq_cells, Assn.cells_apply] at hh
  obtain ⟨rfl, _⟩ := hh
  intro x hx
  rw [Heap.restrict_eq_none]
  simp only [Set.mem_Ico] at hx ⊢
  wr_omega

theorem heap_disj_ico_block {b k a n : ℕ} {h : Heap} {c : ℤ}
    (hh : Assn.block b k h c) (hdisj : b + k ≤ a ∨ a + n ≤ b) :
    ∀ x ∈ Set.Ico a (a + n), h x = none := by
  rw [Assn.block, Assn.iSup_apply] at hh
  obtain ⟨xs, hxs⟩ := hh
  obtain ⟨h1, h2, _, _, _, rfl, _, ⟨hlen, rfl, _⟩, hlist⟩ := hxs
  rw [Heap.empty_union]
  exact heap_disj_ico_list hlist (by wr_omega)

theorem heap_disj_ico_star {P Q : Assn} {a n : ℕ} {h : Heap} {c : ℤ}
    (hh : (P * Q) h c)
    (hP : ∀ h1 c1, P h1 c1 → ∀ x ∈ Set.Ico a (a + n), h1 x = none)
    (hQ : ∀ h2 c2, Q h2 c2 → ∀ x ∈ Set.Ico a (a + n), h2 x = none) :
    ∀ x ∈ Set.Ico a (a + n), h x = none := by
  obtain ⟨h1, h2, c1, c2, _, rfl, _, hp1, hq2⟩ := hh
  intro x hx
  rw [Heap.union_apply_of_none (hP h1 c1 hp1 x hx)]
  exact hQ h2 c2 hq2 x hx

theorem heap_disj_ico_pure {φ : Prop} {a n : ℕ} {h : Heap} {c : ℤ}
    (hh : ⌜φ⌝ h c) : ∀ x ∈ Set.Ico a (a + n), h x = none := by
  obtain ⟨_, rfl, _⟩ := hh; intro _ _; rfl

/-! ## Section 2: Small-boundary `Disk` emitter (`|Ω| ≤ 3`) -/

/-- Pure helper for writing `0, 1, …, t - 1` into a `k`-word zero buffer. -/
private def rangePrefix (k t : ℕ) : List ℕ :=
  List.range t ++ List.replicate (k - t) 0

private lemma rangePrefix_zero (k : ℕ) : rangePrefix k 0 = List.replicate k 0 := by
  simp [rangePrefix]

private lemma rangePrefix_full (k : ℕ) : rangePrefix k k = List.range k := by
  simp [rangePrefix]

private lemma rangePrefix_length {k t : ℕ} (ht : t ≤ k) : (rangePrefix k t).length = k := by
  simp [rangePrefix]; wr_omega

private lemma rangePrefix_set {k t : ℕ} (ht : t < k) :
    (rangePrefix k t).set t t = rangePrefix k (t + 1) := by
  refine List.ext_getElem (by simp [rangePrefix_length (by wr_omega : t ≤ k),
    rangePrefix_length (by wr_omega : t + 1 ≤ k)]) fun i hi _ => ?_
  rw [List.length_set, rangePrefix_length (by wr_omega : t ≤ k)] at hi
  by_cases hit : i = t
  · subst hit
    rw [List.getElem_set_self]
    simp only [rangePrefix]
    rw [List.getElem_append_left (by simp)]
    simp
  · rw [List.getElem_set_ne (Ne.symm hit)]
    by_cases hlt : i < t
    · simp only [rangePrefix]
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      simp
    · simp only [rangePrefix]
      rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp

/-- Write `encList (List.range k) = [k, 0, 1, …, k - 1]` at `dst .. dst + k` and return `dst + k + 1`. -/
wram_def emitRange (dst, k) {
  mem[dst] := k
  for i in 0 .. k {
    mem[dst + 1 + i] := i
  }
  return dst + 1 + k
}

def emitRangeSpec (w : ℕ) : Spec ℕ where
  pre := fun k args => ⨆ dst : ℕ,
    ⌜args = [dst, k] ∧ dst + 1 + k < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.free dst (k + 1)
  post := fun k args v => ⨆ dst : ℕ,
    ⌜args = [dst, k] ∧ v = dst + 1 + k⌝ *
    Assn.list dst (encList (List.range k))

theorem emitRange_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitRange) :
    Meets w p f ((emitRangeSpec w).withCost fun k _ => 30 * k + 35) := by
  sep_enter k with hdst hw1
  have hsplit : Assn.free dst (k + 1) = (dst ↦ 0) * Assn.list (dst + 1) (rangePrefix k 0) := by
    rw [rangePrefix_zero, show k + 1 = 1 + k by wr_omega]
    change Assn.list dst (List.replicate (1 + k) 0) = _
    rw [List.replicate_add, Assn.list_append, List.length_replicate]
    simp [Assn.list]
  sep_apply hsplit
  sep_step -- mem[dst] := k
  sep_for fun i =>
    ⟨[dst, k, i], i ≤ k, 20 * (k - i) + 15,
      [dst ↦ k, Assn.list (dst + 1) (rangePrefix k i)]⟩
  · have hlen := rangePrefix_length (show i ≤ k by wr_omega)
    sep_run
    exact rangePrefix_set hhi
  · sep_apply (show (dst ↦ k) * Assn.list (dst + 1) (rangePrefix k k) =
        Assn.list dst (encList (List.range k)) by
      rw [rangePrefix_full, show encList (List.range k) = k :: List.range k by simp [encList],
        Assn.list_cons])
    sep_step -- return dst + 1 + k

/-- Pure stepwise model of marking `Ω` in an `n`-word mark array. -/
def markSitesStep (Ω : List ℕ) (n : ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | r + 1 => (markSitesStep Ω n r).set (Ω.getD r 0) 1

theorem length_markSitesStep (Ω : List ℕ) (n r : ℕ) :
    (markSitesStep Ω n r).length = n := by
  induction r with
  | zero => simp [markSitesStep]
  | succ k ih => simp [markSitesStep, ih]

theorem markSitesStep_set_eq {Ω : List ℕ} {n : ℕ}
    (hΩ : ∀ v ∈ Ω, v < n) :
    Wram.markSet (markSitesStep Ω n Ω.length) = (Ω.toFinset : Set ℕ) := by
  have hget : ∀ r ≤ Ω.length, ∀ v < n,
      (markSitesStep Ω n r).getD v 0 ≠ 0 ↔ ∃ i < r, Ω.getD i 0 = v := by
    intro r hr
    induction r with
    | zero =>
      intro v hv
      simp only [markSitesStep, Nat.not_lt_zero, false_and, exists_false, iff_false, not_not]
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
    | succ k ih =>
      intro v hv
      have hk : k < Ω.length := by wr_omega
      have hvk : Ω.getD k 0 < n := by
        rw [List.getD_eq_getElem _ _ hk]; exact hΩ _ (List.getElem_mem hk)
      have hlen := length_markSitesStep Ω n k
      simp only [markSitesStep]
      rw [List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set]
      split_ifs with hEq
      · constructor
        · intro _; exact ⟨k, Nat.lt_succ_self k, hEq⟩
        · intro _; wr_omega
      · rw [← List.getD_eq_getElem _ _ (by rw [hlen]; exact hv), ih (by wr_omega) v hv]
        constructor
        · rintro ⟨i, hi, hiv⟩; exact ⟨i, by wr_omega, hiv⟩
        · rintro ⟨i, hi, hiv⟩
          have hne : i ≠ k := fun h => hEq (h ▸ hiv)
          exact ⟨i, by wr_omega, hiv⟩
  ext v
  simp only [Wram.markSet, length_markSitesStep, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨hv, hne⟩
    obtain ⟨i, hi, rfl⟩ := (hget Ω.length le_rfl v hv).mp hne
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  · intro hv
    refine ⟨hΩ v hv, (hget Ω.length le_rfl v (hΩ v hv)).mpr ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

/-- Mark `mem[mb + mem[src + i]] := 1` for `i = 0 .. k - 1`. -/
wram_def markSitesList (src, k, mb) {
  for i in 0 .. k {
    mem[mb + mem[src + i]] := 1
  }
  return 0
}

def markSitesListSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (Ω, n) args => ⨆ (src : ℕ) (mb : ℕ),
    ⌜args = [src, Ω.length, mb] ∧ (∀ v ∈ Ω, v < n) ∧ 1 < 2 ^ w⌝ *
    Assn.list src Ω * Assn.free mb n
  post := fun (Ω, n) args v => ⨆ (src : ℕ) (mb : ℕ),
    ⌜args = [src, Ω.length, mb] ∧ v = 0⌝ *
    Assn.list src Ω * Assn.list mb (markSitesStep Ω n Ω.length)

theorem markSitesList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some markSitesList) :
    Meets w p f ((markSitesListSpec w).withCost fun x _ => 35 * x.1.length + 20) := by
  sep_enter ⟨Ω, n⟩ with hΩ hw1
  have h0 : Assn.free mb n = Assn.list mb (markSitesStep Ω n 0) := rfl
  sep_apply h0
  sep_for fun i =>
    ⟨[src, Ω.length, mb, i], i ≤ Ω.length, 25 * (Ω.length - i) + 5,
      [Assn.list src Ω, Assn.list mb (markSitesStep Ω n i)]⟩
  · have hlen := length_markSitesStep Ω n i
    have hvi : Ω[i]'hhi < n := hΩ _ (List.getElem_mem hhi)
    sep_run
    rw [← List.getD_eq_getElem _ 0 hhi]; rfl
  · sep_run

/-- Fixed 35-word prefix of `(smallDiskRendition S).encode` when `|Ω| ≤ 2`. -/
def smallMapPrefixLe2 (l0 l1 : ℕ) : List ℕ :=
  [8,
   3, 2, 1, 0, 7, 6, 5, 4,
   5, 4, 7, 6, 1, 0, 3, 2,
   1, 0, 3, 2, 5, 4, 7, 6,
   l0, l0, l1, l1, l0, l0, l1, l1,
   0, 1]

/-- Fixed 51-word prefix of `(smallDiskRendition S).encode` when `|Ω| = 3`. -/
def smallMapPrefixEq3 (l0 l1 l2 : ℕ) : List ℕ :=
  [12,
   3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8,
   11, 10, 5, 4, 3, 2, 9, 8, 7, 6, 1, 0,
   1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10,
   l0, l0, l1, l1, l1, l1, l2, l2, l2, l2, l0, l0,
   0, 1]

/-- Write 4 words `[a, b, c, d]` at `dst .. dst + 3` and return `dst + 4`. -/
wram_def write4 (dst, a, b, c, d) {
  mem[dst] := a; mem[dst + 1] := b; mem[dst + 2] := c; mem[dst + 3] := d
  return dst + 4
}

def write4Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, b, c, d) args => ⨆ dst : ℕ,
    ⌜args = [dst, a, b, c, d] ∧ dst + 4 < 2 ^ w⌝ * Assn.free dst 4
  post := fun (a, b, c, d) args v => ⨆ dst : ℕ,
    ⌜args = [dst, a, b, c, d] ∧ v = dst + 4⌝ * Assn.list dst [a, b, c, d]

theorem write4_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some write4) :
    Meets w p f ((write4Spec w).withCost fun _ _ => 30) := by
  sep_enter ⟨a, b, c, d⟩ with hdst
  sep_run

/-- Write 3 words `[a, b, c]` at `dst .. dst + 2` and return `dst + 3`. -/
wram_def write3 (dst, a, b, c) {
  mem[dst] := a; mem[dst + 1] := b; mem[dst + 2] := c
  return dst + 3
}

def write3Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, c) args => ⨆ dst : ℕ,
    ⌜args = [dst, a, b, c] ∧ dst + 3 < 2 ^ w⌝ * Assn.free dst 3
  post := fun (a, b, c) args v => ⨆ dst : ℕ,
    ⌜args = [dst, a, b, c] ∧ v = dst + 3⌝ * Assn.list dst [a, b, c]

theorem write3_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some write3) :
    Meets w p f ((write3Spec w).withCost fun _ _ => 25) := by
  sep_enter ⟨a, b, c⟩ with hdst
  sep_run

private lemma free_split_add (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  change Assn.list p (List.replicate (a + b) 0) =
    Assn.list p (List.replicate a 0) * Assn.list (p + a) (List.replicate b 0)
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

/-- Write the 35-word fixed prefix `smallMapPrefixLe2 l0 l1` at `dst`, returning `dst + 35`. -/
wram_def emitSmallMapLe2 (w4P w3P : ℕ) (dst, l0, l1) {
  p := w4P(dst, 8, 3, 2, 1)
  p := w4P(p, 0, 7, 6, 5)
  p := w4P(p, 4, 5, 4, 7)
  p := w4P(p, 6, 1, 0, 3)
  p := w4P(p, 2, 1, 0, 3)
  p := w4P(p, 2, 5, 4, 7)
  p := w4P(p, 6, l0, l0, l1)
  p := w4P(p, l1, l0, l0, l1)
  p := w3P(p, l1, 0, 1)
  return p
}

def emitSmallMapLe2Spec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (l0, l1) args => ⨆ dst : ℕ,
    ⌜args = [dst, l0, l1] ∧ dst + 35 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.free dst 35
  post := fun (l0, l1) args v => ⨆ dst : ℕ,
    ⌜args = [dst, l0, l1] ∧ v = dst + 35⌝ *
    Assn.list dst (smallMapPrefixLe2 l0 l1)

theorem emitSmallMapLe2_meets {w : ℕ} {p : Program} {f w4P w3P : ℕ}
    (hproc : p.procs[f]? = some (emitSmallMapLe2 w4P w3P))
    (hw4 : Meets w p w4P ((write4Spec w).withCost fun _ _ => 30))
    (hw3 : Meets w p w3P ((write3Spec w).withCost fun _ _ => 25)) :
    Meets w p f ((emitSmallMapLe2Spec w).withCost fun _ _ => 400) := by
  sep_enter ⟨l0, l1⟩ with hdst hw8
  have hcarve : Assn.free dst 35 =
      Assn.free dst 4 * Assn.free (dst + 4) 4 * Assn.free (dst + 8) 4 *
      Assn.free (dst + 12) 4 * Assn.free (dst + 16) 4 * Assn.free (dst + 20) 4 *
      Assn.free (dst + 24) 4 * Assn.free (dst + 28) 4 * Assn.free (dst + 32) 3 := by
    rw [show (35 : ℕ) = 4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + 3))))))) by decide]
    repeat rw [free_split_add]
    simp only [Nat.add_assoc]; ac_rfl
  sep_apply hcarve
  sep_step from (8, 3, 2, 1)
  sep_step from (0, 7, 6, 5)
  sep_step from (4, 5, 4, 7)
  sep_step from (6, 1, 0, 3)
  sep_step from (2, 1, 0, 3)
  sep_step from (2, 5, 4, 7)
  sep_step from (6, l0, l0, l1)
  sep_step from (l1, l0, l0, l1)
  sep_step from (l1, 0, 1)
  have hmerge :
      Assn.list dst [8, 3, 2, 1] * Assn.list (dst + 4) [0, 7, 6, 5] *
      Assn.list (dst + 8) [4, 5, 4, 7] * Assn.list (dst + 12) [6, 1, 0, 3] *
      Assn.list (dst + 16) [2, 1, 0, 3] * Assn.list (dst + 20) [2, 5, 4, 7] *
      Assn.list (dst + 24) [6, l0, l0, l1] * Assn.list (dst + 28) [l1, l0, l0, l1] *
      Assn.list (dst + 32) [l1, 0, 1] = Assn.list dst (smallMapPrefixLe2 l0 l1) := by
    have hcat : ∀ (a k : ℕ) (xs ys : List ℕ), xs.length = k →
        Assn.list a xs * Assn.list (a + k) ys = Assn.list a (xs ++ ys) := fun a k xs ys hx => by
      rw [Assn.list_append, hx]
    rw [hcat dst 4 _ _ rfl, hcat dst 8 _ _ rfl, hcat dst 12 _ _ rfl, hcat dst 16 _ _ rfl,
      hcat dst 20 _ _ rfl, hcat dst 24 _ _ rfl, hcat dst 28 _ _ rfl, hcat dst 32 _ _ rfl]
    rfl
  sep_apply hmerge
  sep_run

/-- Write the 51-word fixed prefix `smallMapPrefixEq3 l0 l1 l2` at `dst`, returning `dst + 51`. -/
wram_def emitSmallMapEq3 (w4P w3P : ℕ) (dst, l0, l1, l2) {
  p := w4P(dst, 12, 3, 2, 1)
  p := w4P(p, 0, 7, 6, 5)
  p := w4P(p, 4, 11, 10, 9)
  p := w4P(p, 8, 11, 10, 5)
  p := w4P(p, 4, 3, 2, 9)
  p := w4P(p, 8, 7, 6, 1)
  p := w4P(p, 0, 1, 0, 3)
  p := w4P(p, 2, 5, 4, 7)
  p := w4P(p, 6, 9, 8, 11)
  p := w4P(p, 10, l0, l0, l1)
  p := w4P(p, l1, l1, l1, l2)
  p := w4P(p, l2, l2, l2, l0)
  p := w3P(p, l0, 0, 1)
  return p
}

def emitSmallMapEq3Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (l0, l1, l2) args => ⨆ dst : ℕ,
    ⌜args = [dst, l0, l1, l2] ∧ dst + 51 < 2 ^ w ∧ 12 < 2 ^ w⌝ *
    Assn.free dst 51
  post := fun (l0, l1, l2) args v => ⨆ dst : ℕ,
    ⌜args = [dst, l0, l1, l2] ∧ v = dst + 51⌝ *
    Assn.list dst (smallMapPrefixEq3 l0 l1 l2)

theorem emitSmallMapEq3_meets {w : ℕ} {p : Program} {f w4P w3P : ℕ}
    (hproc : p.procs[f]? = some (emitSmallMapEq3 w4P w3P))
    (hw4 : Meets w p w4P ((write4Spec w).withCost fun _ _ => 30))
    (hw3 : Meets w p w3P ((write3Spec w).withCost fun _ _ => 25)) :
    Meets w p f ((emitSmallMapEq3Spec w).withCost fun _ _ => 600) := by
  sep_enter ⟨l0, l1, l2⟩ with hdst hw12
  have hcarve : Assn.free dst 51 =
      Assn.free dst 4 * Assn.free (dst + 4) 4 * Assn.free (dst + 8) 4 *
      Assn.free (dst + 12) 4 * Assn.free (dst + 16) 4 * Assn.free (dst + 20) 4 *
      Assn.free (dst + 24) 4 * Assn.free (dst + 28) 4 * Assn.free (dst + 32) 4 *
      Assn.free (dst + 36) 4 * Assn.free (dst + 40) 4 * Assn.free (dst + 44) 4 *
      Assn.free (dst + 48) 3 := by
    rw [show (51 : ℕ) = 4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + 3))))))))))) by decide]
    repeat rw [free_split_add]
    simp only [Nat.add_assoc]; ac_rfl
  sep_apply hcarve
  sep_step from (12, 3, 2, 1)
  sep_step from (0, 7, 6, 5)
  sep_step from (4, 11, 10, 9)
  sep_step from (8, 11, 10, 5)
  sep_step from (4, 3, 2, 9)
  sep_step from (8, 7, 6, 1)
  sep_step from (0, 1, 0, 3)
  sep_step from (2, 5, 4, 7)
  sep_step from (6, 9, 8, 11)
  sep_step from (10, l0, l0, l1)
  sep_step from (l1, l1, l1, l2)
  sep_step from (l2, l2, l2, l0)
  sep_step from (l0, 0, 1)
  have hmerge :
      Assn.list dst [12, 3, 2, 1] * Assn.list (dst + 4) [0, 7, 6, 5] *
      Assn.list (dst + 8) [4, 11, 10, 9] * Assn.list (dst + 12) [8, 11, 10, 5] *
      Assn.list (dst + 16) [4, 3, 2, 9] * Assn.list (dst + 20) [8, 7, 6, 1] *
      Assn.list (dst + 24) [0, 1, 0, 3] * Assn.list (dst + 28) [2, 5, 4, 7] *
      Assn.list (dst + 32) [6, 9, 8, 11] * Assn.list (dst + 36) [10, l0, l0, l1] *
      Assn.list (dst + 40) [l1, l1, l1, l2] * Assn.list (dst + 44) [l2, l2, l2, l0] *
      Assn.list (dst + 48) [l0, 0, 1] = Assn.list dst (smallMapPrefixEq3 l0 l1 l2) := by
    have hcat : ∀ (a k : ℕ) (xs ys : List ℕ), xs.length = k →
        Assn.list a xs * Assn.list (a + k) ys = Assn.list a (xs ++ ys) := fun a k xs ys hx => by
      rw [Assn.list_append, hx]
    rw [hcat dst 4 _ _ rfl, hcat dst 8 _ _ rfl, hcat dst 12 _ _ rfl, hcat dst 16 _ _ rfl,
      hcat dst 20 _ _ rfl, hcat dst 24 _ _ rfl, hcat dst 28 _ _ rfl, hcat dst 32 _ _ rfl,
      hcat dst 36 _ _ rfl, hcat dst 40 _ _ rfl, hcat dst 44 _ _ rfl, hcat dst 48 _ _ rfl]
    rfl
  sep_apply hmerge
  sep_run

/-- Shared tail of `emitSmallDisk`: writes `encList Ω ++ encList (List.range n) ++ encList (List.range m) ++ [faceId, 0]`
at `cur` and the 4-word output header `[1, bPtr, outPtr, hpEnd - outPtr]` at `hp`, returning `hpEnd`. -/
wram_def emitSmallDiskTail (copyP rangeP : ℕ) (omHdr, omLen, n, m, cur, faceId, hp, bPtr, outPtr) {
  x := copyP(omHdr, cur, omLen + 1)
  cur := cur + omLen + 1
  cur := rangeP(cur, n)
  cur := rangeP(cur, m)
  mem[cur] := faceId
  mem[cur + 1] := 0
  hpEnd := cur + 2
  mem[hp] := 1
  mem[hp + 1] := bPtr
  mem[hp + 2] := outPtr
  mem[hp + 3] := hpEnd - outPtr
  return hpEnd
}

def emitSmallDiskTailSpec (w : ℕ) : Spec (Society × ℕ × ℕ × ℕ) where
  pre := fun (S, faceId, bPtr, outPtr) args => ⨆ (omHdr : ℕ) (cur : ℕ) (hp : ℕ),
    ⌜args = [omHdr, S.sites.length, S.graph.n, S.graph.m, cur, faceId, hp, bPtr, outPtr] ∧
      outPtr ≤ cur ∧
      cur + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 2 < 2 ^ w ∧
      hp + 4 < 2 ^ w ∧ faceId < 2 ^ w ∧ bPtr < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list omHdr (encList S.sites) *
    Assn.free cur ((S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 2) *
    Assn.free hp 4
  post := fun (S, faceId, bPtr, outPtr) args v => ⨆ (omHdr : ℕ) (cur : ℕ) (hp : ℕ),
    ⌜args = [omHdr, S.sites.length, S.graph.n, S.graph.m, cur, faceId, hp, bPtr, outPtr] ∧
      v = cur + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 2⌝ *
    Assn.list omHdr (encList S.sites) *
    Assn.list cur (encList S.sites ++ encList (List.range S.graph.n) ++
      encList (List.range S.graph.m) ++ [faceId, 0]) *
    (hp ↦ 1) * (hp + 1 ↦ bPtr) * (hp + 2 ↦ outPtr) * (hp + 3 ↦ v - outPtr)

theorem emitSmallDiskTail_meets {w : ℕ} {p : Program} {f copyP rangeP : ℕ}
    (hproc : p.procs[f]? = some (emitSmallDiskTail copyP rangeP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hrange : Meets w p rangeP ((emitRangeSpec w).withCost fun k _ => 30 * k + 35)) :
    Meets w p f ((emitSmallDiskTailSpec w).withCost fun x _ =>
      20 * x.1.sites.length + 35 * x.1.graph.n + 35 * x.1.graph.m + 180) := by
  sep_enter ⟨S, faceId, bPtr, outPtr⟩ with hout hcur hhp hfid hbPtr hw1
  have hcarve :
      Assn.free cur ((S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 2) =
      Assn.list cur (List.replicate (S.sites.length + 1) 0) *
      Assn.free (cur + (S.sites.length + 1)) (S.graph.n + 1) *
      Assn.free (cur + (S.sites.length + 1) + (S.graph.n + 1)) (S.graph.m + 1) *
      (cur + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) ↦ 0) *
      (cur + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 1 ↦ 0) := by
    rw [free_split_add, free_split_add, free_split_add]
    have h2 : Assn.free (cur + (S.sites.length + 1 + (S.graph.n + 1) + (S.graph.m + 1))) 2 =
        (cur + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) ↦ 0) *
        (cur + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 1 ↦ 0) := by
      change Assn.list _ [0, 0] = _
      simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
    rw [h2]; simp only [Nat.add_assoc, mul_assoc]; rfl
  sep_apply hcarve
  have hhp4_split : Assn.free hp 4 =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) := by
    change Assn.list hp [0, 0, 0, 0] = _
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl
  sep_apply hhp4_split
  have hlen_om : (encList S.sites).length = S.sites.length + 1 := by simp [encList]
  sep_step from (encList S.sites, List.replicate (S.sites.length + 1) 0) -- copyP
  sep_step -- cur
  subst hcur_1
  sep_step from S.graph.n -- rangeP n
  subst hcur_1
  sep_step from S.graph.m -- rangeP m
  subst hcur_1
  sep_step -- mem[cur] := faceId
  sep_step -- mem[cur + 1] := 0
  sep_step -- hpEnd
  sep_step; sep_step; sep_step; sep_step -- header
  have hmerge :
      Assn.list cur (encList S.sites) *
      Assn.list (cur + (S.sites.length + 1)) (encList (List.range S.graph.n)) *
      Assn.list (cur + (S.sites.length + 1) + (S.graph.n + 1)) (encList (List.range S.graph.m)) *
      (cur + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) ↦ faceId) *
      (cur + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 1 ↦ 0) =
      Assn.list cur (encList S.sites ++ encList (List.range S.graph.n) ++
        encList (List.range S.graph.m) ++ [faceId, 0]) := by
    simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
      List.length_append, List.length_cons, encList, List.length_range]
    have ha2 : cur + (S.sites.length + 1 + (S.graph.n + 1)) = cur + (S.sites.length + 1) + (S.graph.n + 1) := by wr_omega
    have ha3 : cur + (S.sites.length + 1 + (S.graph.n + 1) + (S.graph.m + 1)) =
        cur + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) := by wr_omega
    rw [ha2, ha3]; ac_rfl
  sep_apply hmerge
  sep_run

/-- Emit `M_B` (marking `Ω`) and `(smallDiskRendition S).encode` for a valid society with `|Ω| ≤ 3`.
Writes header `[1, bPtr, outPtr, outLen]` at `hp..hp+3` and returns `outPtr + outLen`. -/
wram_def emitSmallDisk (markP map2P map3P tailP : ℕ) (a, hp) {
  n := mem[a]
  m := mem[a + 1]
  omHdr := a + 2 + m + m
  omLen := mem[omHdr]
  omPtr := omHdr + 1
  bPtr := hp + 4
  x := markP(omPtr, omLen, bPtr)
  outPtr := bPtr + n
  l0 := 0
  if 0 < omLen { l0 := mem[omPtr] + 1 } else { skip }
  l1 := 0
  if 1 < omLen { l1 := mem[omPtr + 1] + 1 } else { skip }
  cur := outPtr
  faceId := 4
  if omLen < 3 {
    cur := map2P(outPtr, l0, l1)
  } else {
    l2 := mem[omPtr + 2] + 1
    cur := map3P(outPtr, l0, l1, l2)
    faceId := 1
  }
  hpEnd := tailP(omHdr, omLen, n, m, cur, faceId, hp, bPtr, outPtr)
  return hpEnd
}

/-- Space and time budget constant for `emitSmallDisk`. -/
def smallDiskBudget : ℕ := 1200

/-- Specification of `emitSmallDisk` for societies with `|Ω| ≤ 3`. -/
def emitSmallDiskSpec (w : ℕ) : Spec (Society × ℕ) where
  pre := fun (S, r) args => ⨆ (a : ℕ) (hp : ℕ),
    ⌜args = [a, hp] ∧ S.IsValid ∧ S.sites.length ≤ 3 ∧
      a + S.encode.length < 2 ^ w ∧
      hp + smallDiskBudget * (S.size + 1) + r < 2 ^ w⌝ *
    Assn.list a S.encode * Assn.free hp (smallDiskBudget * (S.size + 1) + r)
  post := fun (S, r) args v =>
    ⨆ (a : ℕ) (hp : ℕ) (bPtr : ℕ) (outPtr : ℕ) (M_B : List ℕ),
    ⌜args = [a, hp] ∧
      hp + 4 ≤ bPtr ∧ bPtr + M_B.length ≤ outPtr ∧
      outPtr + (smallDiskRendition S).encode.length ≤ v ∧
      v ≤ hp + smallDiskBudget * (S.size + 1) ∧
      M_B.length = S.graph.n ∧ Wram.markSet M_B = (S.sites.toFinset : Set ℕ)⌝ *
    Assn.list a S.encode *
    (hp ↦ 1) * (hp + 1 ↦ bPtr) * (hp + 2 ↦ outPtr) *
    (hp + 3 ↦ (smallDiskRendition S).encode.length) *
    Assn.block (hp + 4) (bPtr - (hp + 4)) *
    Assn.list bPtr M_B *
    Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) *
    Assn.list outPtr (smallDiskRendition S).encode *
    Assn.block (outPtr + (smallDiskRendition S).encode.length)
      (v - (outPtr + (smallDiskRendition S).encode.length)) *
    Assn.free v r

private lemma society_encode_split (a : ℕ) (S : Society) :
    Assn.list a S.encode =
      (a ↦ S.graph.n) * (a + 1 ↦ S.graph.m) *
      Assn.list (a + 2) (edgeCells S.graph.edges) *
      Assn.list (a + 2 + S.graph.m + S.graph.m) (encList S.sites) := by
  have h1 : S.encode = S.graph.encode ++ encList S.sites := rfl
  rw [h1, Assn.list_append, Wram.list_encode_eq a S.graph, graph_encode_length]
  have haddr : a + (2 + 2 * S.graph.m) = a + 2 + S.graph.m + S.graph.m := by wr_omega
  rw [haddr, show a + 1 + 1 = a + 2 by wr_omega]

set_option maxHeartbeats 400000 in
theorem emitSmallDisk_meets {w : ℕ} {p : Program} {f markP map2P map3P tailP : ℕ}
    (hproc : p.procs[f]? = some (emitSmallDisk markP map2P map3P tailP))
    (hmark : Meets w p markP ((markSitesListSpec w).withCost fun x _ => 35 * x.1.length + 20))
    (hmap2 : Meets w p map2P ((emitSmallMapLe2Spec w).withCost fun _ _ => 400))
    (hmap3 : Meets w p map3P ((emitSmallMapEq3Spec w).withCost fun _ _ => 600))
    (htail : Meets w p tailP ((emitSmallDiskTailSpec w).withCost fun x _ =>
      20 * x.1.sites.length + 35 * x.1.graph.n + 35 * x.1.graph.m + 180)) :
    Meets w p f ((emitSmallDiskSpec w).withCost fun x _ => smallDiskBudget * (x.1.size + 1)) := by
  sep_enter ⟨S, r⟩ with hS hΩ3 ha hhp
  have hsz : S.size = S.graph.n + S.graph.m := rfl
  have hbud : smallDiskBudget = 1200 := rfl
  have hw12 : 12 < 2 ^ w := by rw [hbud] at hhp; wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have ha_len := society_encode_length S
  have hsplit_s := society_encode_split a S
  sep_apply hsplit_s
  have henc_sites : encList S.sites = S.sites.length :: S.sites := rfl
  have hhp4 : hp + 4 < 2 ^ w := by rw [hbud] at hhp; wr_omega
  sep_step -- n
  subst hn
  sep_step -- m
  subst hm
  sep_step -- omHdr
  subst homHdr
  sep_apply (show Assn.list (a + 2 + S.graph.m + S.graph.m) (encList S.sites) =
      (a + 2 + S.graph.m + S.graph.m ↦ S.sites.length) *
      Assn.list (a + 2 + S.graph.m + S.graph.m + 1) S.sites by rw [henc_sites, Assn.list_cons])
  sep_step -- omLen
  subst homLen
  sep_step -- omPtr
  sep_step -- bPtr
  let hdrLen := if S.sites.length < 3 then 35 else 51
  let tailLen := (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 2
  let outLen := hdrLen + tailLen
  have hout_le : 4 + S.graph.n + outLen ≤ smallDiskBudget * (S.size + 1) := by
    dsimp only [outLen, hdrLen, tailLen]; rw [hbud, hsz]; split_ifs <;> wr_omega
  have hcarve : Assn.free hp (smallDiskBudget * (S.size + 1) + r) =
      Assn.free hp 4 * Assn.free (hp + 4) S.graph.n *
      Assn.free (hp + 4 + S.graph.n) hdrLen *
      Assn.free (hp + 4 + S.graph.n + hdrLen) tailLen *
      Assn.free (hp + 4 + S.graph.n + outLen) r *
      Assn.free (hp + 4 + S.graph.n + outLen + r) (smallDiskBudget * (S.size + 1) - (4 + S.graph.n + outLen)) := by
    have hsum : smallDiskBudget * (S.size + 1) + r =
        4 + (S.graph.n + (hdrLen + (tailLen + (r + (smallDiskBudget * (S.size + 1) - (4 + S.graph.n + outLen)))))) := by
      dsimp only [outLen]; wr_omega
    rw [hsum]; repeat rw [free_split_add]
    have h1 : hp + 4 + S.graph.n + hdrLen + tailLen = hp + 4 + S.graph.n + outLen := by dsimp only [outLen]; wr_omega
    rw [h1]; ac_rfl
  sep_apply hcarve
  have hSv : ∀ v ∈ S.sites, v < S.graph.n := hS.2.2
  have hlt_n : ∀ i (hi : i < S.sites.length), S.sites[i]'hi < S.graph.n := fun i hi =>
    hS.2.2 _ (List.getElem_mem hi)
  have hml : (markSitesStep S.sites S.graph.n S.sites.length).length = S.graph.n :=
    length_markSitesStep _ _ _
  have hmset : Wram.markSet (markSitesStep S.sites S.graph.n S.sites.length) = (S.sites.toFinset : Set ℕ) :=
    markSitesStep_set_eq hS.2.2
  sep_step from (S.sites, S.graph.n) -- markP
  sep_step -- outPtr
  sep_step -- l0 := 0
  sep_step -- if 0 < omLen
  · have h0v := hlt_n 0 hcond
    sep_step; sep_step -- l1 := 0
    sep_step -- if 1 < omLen
    · have h1v := hlt_n 1 hcond_1
      sep_step; sep_step; sep_step -- cur := outPtr, faceId := 4
      sep_step -- if omLen < 3
      · -- `omLen = 2`
        have hlt2 : S.sites.length ≤ 2 := by wr_omega
        have hhdr : hdrLen = 35 := by dsimp only [hdrLen]; rw [ite_eq_left_iff]; wr_omega
        rw [hhdr]
        sep_step from (S.sites[0] + 1, S.sites[1] + 1) -- map2P
        sep_apply (show (a + 2 + S.graph.m + S.graph.m ↦ S.sites.length) *
            Assn.list (a + 2 + S.graph.m + S.graph.m + 1) S.sites =
            Assn.list (a + 2 + S.graph.m + S.graph.m) (encList S.sites) by rw [henc_sites, Assn.list_cons])
        sep_step from (S, 4, hp + 4, outPtr) -- tailP
        have hRenc : (smallDiskRendition S).encode =
            smallMapPrefixLe2 (S.sites[0] + 1) (S.sites[1] + 1) ++
            (encList S.sites ++ encList (List.range S.graph.n) ++
              encList (List.range S.graph.m) ++ [4, 0]) := by
          rw [smallDiskRendition_encode_le2 hlt2]
          have h0' : labCode S.sites[0]? = S.sites[0] + 1 := by rw [List.getElem?_eq_getElem hcond]; rfl
          have h1' : labCode S.sites[1]? = S.sites[1] + 1 := by rw [List.getElem?_eq_getElem hcond_1]; rfl
          rw [h0', h1']; simp [smallMapPrefixLe2, List.append_assoc]
        have hRlen : (smallDiskRendition S).encode.length = outLen := by
          rw [hRenc]; simp [smallMapPrefixLe2, encList, outLen, tailLen, hhdr]; wr_omega
        have hdiff : outPtr + 35 + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 2 - outPtr =
            (smallDiskRendition S).encode.length := by
          dsimp only [outLen, tailLen] at hRlen; wr_omega
        sep_apply hsplit_s.symm
        sep_apply (show Assn.list outPtr (smallMapPrefixLe2 (S.sites[0] + 1) (S.sites[1] + 1)) *
            Assn.list (outPtr + 35) (encList S.sites ++ encList (List.range S.graph.n) ++
              encList (List.range S.graph.m) ++ [4, 0]) =
            Assn.list outPtr (smallDiskRendition S).encode by
          rw [hRenc, show outPtr + 35 = outPtr + (smallMapPrefixLe2 (S.sites[0] + 1) (S.sites[1] + 1)).length from rfl,
            ← Assn.list_append])
        rw [hdiff]
        sep_run
        simp only [Nat.sub_self, Assn.block_zero, hml, one_mul]
        have h1 : outPtr - (hp + 4 + S.graph.n) = 0 := by wr_omega
        have h2 : hpEnd - (outPtr + (smallDiskRendition S).encode.length) = 0 := by wr_omega
        rw [h1, h2]; simp only [Assn.block_zero, mul_one]
        sep_entail
        simp only [smallDiskBudget, Society.size, Graph.size] at *; push_cast; wr_omega
      · -- `omLen = 3`
        have h3 : S.sites.length = 3 := by wr_omega
        have h2lt : 2 < S.sites.length := by wr_omega
        have h2v : S.sites[2]'h2lt < S.graph.n := hlt_n 2 h2lt
        have hhdr : hdrLen = 51 := by dsimp only [hdrLen]; rw [ite_eq_right_iff]; wr_omega
        rw [hhdr]
        sep_step; sep_step; sep_step -- re-assoc + l2 + re-assoc
        sep_step from (S.sites[0] + 1, S.sites[1] + 1, S.sites[2] + 1) -- map3P
        sep_step -- faceId := 1
        sep_apply (show (a + 2 + S.graph.m + S.graph.m ↦ S.sites.length) *
            Assn.list (a + 2 + S.graph.m + S.graph.m + 1) S.sites =
            Assn.list (a + 2 + S.graph.m + S.graph.m) (encList S.sites) by rw [henc_sites, Assn.list_cons])
        sep_step from (S, 1, hp + 4, outPtr) -- tailP
        have hRenc : (smallDiskRendition S).encode =
            smallMapPrefixEq3 (S.sites[0] + 1) (S.sites[1] + 1) (S.sites[2] + 1) ++
            (encList S.sites ++ encList (List.range S.graph.n) ++
              encList (List.range S.graph.m) ++ [1, 0]) := by
          rw [smallDiskRendition_encode_eq3 h3]
          have h0' : labCode S.sites[0]? = S.sites[0] + 1 := by rw [List.getElem?_eq_getElem hcond]; rfl
          have h1' : labCode S.sites[1]? = S.sites[1] + 1 := by rw [List.getElem?_eq_getElem hcond_1]; rfl
          have h2' : labCode S.sites[2]? = S.sites[2] + 1 := by rw [List.getElem?_eq_getElem h2lt]; rfl
          rw [h0', h1', h2']; simp [smallMapPrefixEq3, List.append_assoc]
        have hRlen : (smallDiskRendition S).encode.length = outLen := by
          rw [hRenc]; simp [smallMapPrefixEq3, encList, outLen, tailLen, hhdr]; wr_omega
        have hdiff : outPtr + 51 + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 2 - outPtr =
            (smallDiskRendition S).encode.length := by
          dsimp only [outLen, tailLen] at hRlen; wr_omega
        sep_apply hsplit_s.symm
        sep_apply (show Assn.list outPtr (smallMapPrefixEq3 (S.sites[0] + 1) (S.sites[1] + 1) (S.sites[2] + 1)) *
            Assn.list (outPtr + 51) (encList S.sites ++ encList (List.range S.graph.n) ++
              encList (List.range S.graph.m) ++ [1, 0]) =
            Assn.list outPtr (smallDiskRendition S).encode by
          rw [hRenc, show outPtr + 51 = outPtr + (smallMapPrefixEq3 (S.sites[0] + 1) (S.sites[1] + 1) (S.sites[2] + 1)).length from rfl,
            ← Assn.list_append])
        rw [hdiff]
        sep_run
        simp only [Nat.sub_self, Assn.block_zero, hml, one_mul]
        have h1 : outPtr - (hp + 4 + S.graph.n) = 0 := by wr_omega
        have h2 : hpEnd - (outPtr + (smallDiskRendition S).encode.length) = 0 := by wr_omega
        rw [h1, h2]; simp only [Assn.block_zero, mul_one]
        sep_entail
        simp only [smallDiskBudget, Society.size, Graph.size] at *; push_cast; wr_omega
    · -- `omLen = 1`
      have hlt2 : S.sites.length ≤ 2 := by wr_omega
      have hhdr : hdrLen = 35 := by dsimp only [hdrLen]; rw [ite_eq_left_iff]; wr_omega
      rw [hhdr]
      sep_step; sep_step; sep_step -- skip, cur := outPtr, faceId := 4
      sep_step -- if omLen < 3 (prunes else)
      sep_step from (S.sites[0] + 1, 0) -- map2P
      sep_apply (show (a + 2 + S.graph.m + S.graph.m ↦ S.sites.length) *
          Assn.list (a + 2 + S.graph.m + S.graph.m + 1) S.sites =
          Assn.list (a + 2 + S.graph.m + S.graph.m) (encList S.sites) by rw [henc_sites, Assn.list_cons])
      sep_step from (S, 4, hp + 4, outPtr) -- tailP
      have hRenc : (smallDiskRendition S).encode =
          smallMapPrefixLe2 (S.sites[0] + 1) 0 ++
          (encList S.sites ++ encList (List.range S.graph.n) ++
            encList (List.range S.graph.m) ++ [4, 0]) := by
        rw [smallDiskRendition_encode_le2 hlt2]
        have h0' : labCode S.sites[0]? = S.sites[0] + 1 := by rw [List.getElem?_eq_getElem hcond]; rfl
        have h1' : labCode S.sites[1]? = 0 := by rw [List.getElem?_eq_none (by wr_omega)]; rfl
        rw [h0', h1']; simp [smallMapPrefixLe2, List.append_assoc]
      have hRlen : (smallDiskRendition S).encode.length = outLen := by
        rw [hRenc]; simp [smallMapPrefixLe2, encList, outLen, tailLen, hhdr]; wr_omega
      have hdiff : outPtr + 35 + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 2 - outPtr =
          (smallDiskRendition S).encode.length := by
        dsimp only [outLen, tailLen] at hRlen; wr_omega
      sep_apply hsplit_s.symm
      sep_apply (show Assn.list outPtr (smallMapPrefixLe2 (S.sites[0] + 1) 0) *
          Assn.list (outPtr + 35) (encList S.sites ++ encList (List.range S.graph.n) ++
            encList (List.range S.graph.m) ++ [4, 0]) =
          Assn.list outPtr (smallDiskRendition S).encode by
        rw [hRenc, show outPtr + 35 = outPtr + (smallMapPrefixLe2 (S.sites[0] + 1) 0).length from rfl,
          ← Assn.list_append])
      rw [hdiff]
      sep_run
      simp only [Nat.sub_self, Assn.block_zero, hml, one_mul]
      have h1 : outPtr - (hp + 4 + S.graph.n) = 0 := by wr_omega
      have h2 : hpEnd - (outPtr + (smallDiskRendition S).encode.length) = 0 := by wr_omega
      rw [h1, h2]; simp only [Assn.block_zero, mul_one]
      sep_entail
      simp only [smallDiskBudget, Society.size, Graph.size] at *; push_cast; wr_omega
  · -- `omLen = 0`
    have hlt2 : S.sites.length ≤ 2 := by wr_omega
    have hhdr : hdrLen = 35 := by dsimp only [hdrLen]; rw [ite_eq_left_iff]; wr_omega
    rw [hhdr]
    sep_step; sep_step -- skip, l1 := 0
    sep_step -- if 1 < omLen (prunes then)
    sep_step; sep_step; sep_step -- skip, cur := outPtr, faceId := 4
    sep_step -- if omLen < 3 (prunes else)
    sep_step from (0, 0) -- map2P
    sep_apply (show (a + 2 + S.graph.m + S.graph.m ↦ S.sites.length) *
        Assn.list (a + 2 + S.graph.m + S.graph.m + 1) S.sites =
        Assn.list (a + 2 + S.graph.m + S.graph.m) (encList S.sites) by rw [henc_sites, Assn.list_cons])
    sep_step from (S, 4, hp + 4, outPtr) -- tailP
    have hRenc : (smallDiskRendition S).encode =
        smallMapPrefixLe2 0 0 ++
        (encList S.sites ++ encList (List.range S.graph.n) ++
          encList (List.range S.graph.m) ++ [4, 0]) := by
      rw [smallDiskRendition_encode_le2 hlt2]
      have h0' : labCode S.sites[0]? = 0 := by rw [List.getElem?_eq_none (by wr_omega)]; rfl
      have h1' : labCode S.sites[1]? = 0 := by rw [List.getElem?_eq_none (by wr_omega)]; rfl
      rw [h0', h1']; simp [smallMapPrefixLe2, List.append_assoc]
    have hRlen : (smallDiskRendition S).encode.length = outLen := by
      rw [hRenc]; simp [smallMapPrefixLe2, encList, outLen, tailLen, hhdr]; wr_omega
    have hdiff : outPtr + 35 + (S.sites.length + 1) + (S.graph.n + 1) + (S.graph.m + 1) + 2 - outPtr =
        (smallDiskRendition S).encode.length := by
      dsimp only [outLen, tailLen] at hRlen; wr_omega
    sep_apply hsplit_s.symm
    sep_apply (show Assn.list outPtr (smallMapPrefixLe2 0 0) *
        Assn.list (outPtr + 35) (encList S.sites ++ encList (List.range S.graph.n) ++
          encList (List.range S.graph.m) ++ [4, 0]) =
        Assn.list outPtr (smallDiskRendition S).encode by
      rw [hRenc, show outPtr + 35 = outPtr + (smallMapPrefixLe2 0 0).length from rfl,
        ← Assn.list_append])
    rw [hdiff]
    sep_run
    simp only [Nat.sub_self, Assn.block_zero, hml, one_mul]
    have h1 : outPtr - (hp + 4 + S.graph.n) = 0 := by wr_omega
    have h2 : hpEnd - (outPtr + (smallDiskRendition S).encode.length) = 0 := by wr_omega
    rw [h1, h2]; simp only [Assn.block_zero, mul_one]
    sep_entail
    simp only [smallDiskBudget, Society.size, Graph.size] at *; push_cast; wr_omega

/-! ## Section 3: Auxiliary raw test-graph emitter (`H_raw` → `simpleShadow` → `H_test`) -/

/-- Terminal-clique edges for one component `c` whose terminal list `N c` has length `≤ 3`, mapped
via `embR`. -/
def compPortEdgesOne (N : ℕ → List ℕ) (embR : List ℕ) (c : ℕ) : List (ℕ × ℕ) :=
  let ps := N c
  if ps.length = 2 then
    [(embR.getD (ps.getD 0 0) 0, embR.getD (ps.getD 1 0) 0)]
  else if ps.length = 3 then
    [(embR.getD (ps.getD 0 0) 0, embR.getD (ps.getD 1 0) 0),
     (embR.getD (ps.getD 0 0) 0, embR.getD (ps.getD 2 0) 0),
     (embR.getD (ps.getD 1 0) 0, embR.getD (ps.getD 2 0) 0)]
  else []

/-- Prefix of component terminal-clique edges for `c = 0, …, r - 1`. -/
def compPortEdgesPrefix (N : ℕ → List ℕ) (embR : List ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap (compPortEdgesOne N embR)

theorem compPortEdgesOne_length_le (N : ℕ → List ℕ) (embR : List ℕ) (c : ℕ) :
    (compPortEdgesOne N embR c).length ≤ 3 := by
  unfold compPortEdgesOne; dsimp only; split_ifs <;> simp

theorem compPortEdgesPrefix_length_le (N : ℕ → List ℕ) (embR : List ℕ) (r : ℕ) :
    (compPortEdgesPrefix N embR r).length ≤ 3 * r := by
  induction r with
  | zero => simp [compPortEdgesPrefix]
  | succ k ih =>
    simp only [compPortEdgesPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append] at ih ⊢
    have := compPortEdgesOne_length_le N embR k
    wr_omega

/-- Boundary cycle edges `(embR[Ω[i]], embR[Ω[(i + 1) % |Ω|]])` and hub spokes `(nB, embR[Ω[i]])`.
-/
def rimAndSpokeEdgesPrefix (Ω : List ℕ) (embR : List ℕ) (nB r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun i =>
    let u := embR.getD (Ω.getD i 0) 0
    let v := embR.getD (Ω.getD ((i + 1) % Ω.length) 0) 0
    [(u, v), (nB, u)]

theorem length_rimAndSpokeEdgesPrefix (Ω : List ℕ) (embR : List ℕ) (nB r : ℕ) :
    (rimAndSpokeEdgesPrefix Ω embR nB r).length = 2 * r := by
  induction r with
  | zero => simp [rimAndSpokeEdgesPrefix]
  | succ k ih =>
    simp only [rimAndSpokeEdgesPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, List.length_cons, List.length_nil] at ih ⊢
    wr_omega

/-- Full raw multigraph `H_raw` on `nB + 1` vertices (`0..nB-1` for `B`, `nB` for the outer hub). -/
def diskTestRawGraph (C_B : Graph) (numC : ℕ) (N : ℕ → List ℕ) (embR : List ℕ)
    (Ω : List ℕ) : Graph where
  n := C_B.n + 1
  edges := C_B.edges ++ compPortEdgesPrefix N embR numC ++
    rimAndSpokeEdgesPrefix Ω embR C_B.n Ω.length

/-- Mathematical soundness: any simple shadow `H_test` of `diskTestRawGraph` satisfies
`IsDiskTestGraph S B nB vOld vNew H_test`. -/
theorem diskTestRaw_shadow_isDiskTestGraph {S : Society} (hS : S.IsValid)
    (hΩ4 : 4 ≤ S.sites.length) {B : Finset ℕ} (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    {M_B : List ℕ} (hM_len : M_B.length = S.graph.n) (hM_set : Wram.markSet M_B = (B : Set ℕ))
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff S.graph (B : Set ℕ) numC L N)
    {H_test : Graph} {origE : List ℕ}
    (hSh : Wram.IsSimpleShadow
      (diskTestRawGraph (Wram.inducedGraph S.graph M_B) numC N
        (embRListStep (Wram.inducedOrigV S.graph M_B) S.graph.n (Wram.inducedGraph S.graph M_B).n)
        S.sites)
      H_test origE) :
    let C_B := Wram.inducedGraph S.graph M_B
    let vOld := fun i => (Wram.inducedOrigV S.graph M_B).getD i 0
    let vNew := fun v =>
      (embRListStep (Wram.inducedOrigV S.graph M_B) S.graph.n C_B.n).getD v 0
    IsDiskTestGraph S B C_B.n vOld vNew H_test := by
  intro C_B vOld vNew
  have hCBn : C_B.n = (Wram.inducedGraph S.graph M_B).n := rfl
  let embR := embRListStep (Wram.inducedOrigV S.graph M_B) S.graph.n C_B.n
  let H_raw := diskTestRawGraph C_B numC N embR S.sites
  have hvOld_mem : ∀ i < C_B.n, vOld i ∈ B := by
    intro i hi
    obtain ⟨hlt, hP⟩ := Wram.subOrigV_getD_lt_and_pred hi
    have hne : M_B.getD (vOld i) 0 ≠ 0 := of_decide_eq_true hP
    have hmem : vOld i ∈ Wram.markSet M_B := ⟨by rw [hM_len]; exact hlt, hne⟩
    rw [hM_set] at hmem; exact hmem
  have hvNew_eq : ∀ v ∈ B, vNew v = Wram.subNewId (Wram.markPred M_B) v := by
    intro v hv
    have hv_mem : v < S.graph.n ∧ M_B.getD v 0 ≠ 0 := by
      have h := Set.ext_iff.mp hM_set v
      simpa [Wram.markSet, hM_len] using h.mpr hv
    have hP : Wram.markPred M_B v = true := decide_eq_true hv_mem.2
    have hidx_lt : Wram.subNewId (Wram.markPred M_B) v < C_B.n := Wram.subNewId_lt hv_mem.1 hP
    have horig_eq : (Wram.inducedOrigV S.graph M_B).getD (Wram.subNewId (Wram.markPred M_B) v) 0 = v :=
      Wram.subOrigV_getD_subNewId hv_mem.1 hP
    have hnd : (Wram.inducedOrigV S.graph M_B).Nodup := Wram.subOrigV_nodup S.graph.n (Wram.markPred M_B)
    have hlt : ∀ i < (Wram.inducedOrigV S.graph M_B).length, (Wram.inducedOrigV S.graph M_B).getD i 0 < S.graph.n := by
      intro i hi
      rw [List.getD_eq_getElem _ _ hi]
      exact (Wram.mem_subOrigV_iff.mp (List.getElem_mem hi)).1
    have hget := embRListStep_getD_of_nodup hnd hlt (r := C_B.n) le_rfl hidx_lt
    rwa [horig_eq] at hget
  have hvNew_vOld : ∀ i < C_B.n, vNew (vOld i) = i := fun i hi => by
    rw [hvNew_eq _ (hvOld_mem i hi)]
    exact Wram.subNewId_subOrigV_getD hi
  have hvOld_vNew : ∀ v ∈ B, vNew v < C_B.n ∧ vOld (vNew v) = v := fun v hv => by
    have hv_mem : v < S.graph.n ∧ M_B.getD v 0 ≠ 0 := by
      have h := Set.ext_iff.mp hM_set v
      simpa [Wram.markSet, hM_len] using h.mpr hv
    have hP : Wram.markPred M_B v = true := decide_eq_true hv_mem.2
    rw [hvNew_eq v hv]
    exact ⟨Wram.subNewId_lt hv_mem.1 hP, Wram.subOrigV_getD_subNewId hv_mem.1 hP⟩
  have hcomp_len : ∀ c < numC, (N c).length ≤ 3 := by
    intro c hc
    obtain ⟨w, hw_lt, hwB, hLw⟩ := hComp.2.2.2.2.2.1 c hc
    have hsub : (N c).toFinset ⊆ omittedCompNbrs S.graph B w := by
      intro p hp
      obtain ⟨_, hpB, u, hu_lt, huB, hLu, hadj⟩ :=
        ((hComp.2.2.2.2.2.2.2 c hc).2 p).mp (List.mem_toFinset.mp hp)
      rw [mem_omittedCompNbrs_iff ⟨hw_lt, hwB⟩]
      exact ⟨hpB, u, ⟨hu_lt, huB⟩,
        (hComp.2.2.2.2.1 w hw_lt hwB u hu_lt huB).mp (hLw.trans hLu.symm), hadj⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1] at hcard
    have := hB.2.2.1 w hw_lt hwB; wr_omega
  have hcomp_in_B : ∀ c < numC, ∀ p ∈ N c, p ∈ B := fun c hc p hp =>
    (((hComp.2.2.2.2.2.2.2 c hc).2 p).mp hp).2.1
  have hH_raw_valid : H_raw.IsValid := by
    intro e he
    simp only [H_raw, diskTestRawGraph, List.mem_append] at he
    rcases he with (he | he) | he
    · have hCBv := Wram.inducedGraph_isValid hS.1 M_B
      have hev := hCBv e he
      exact ⟨Nat.lt_succ_of_lt hev.1, Nat.lt_succ_of_lt hev.2⟩
    · simp only [compPortEdgesPrefix, List.mem_flatMap, List.mem_range] at he
      obtain ⟨c, hc, hce⟩ := he
      have hgetB : ∀ k < (N c).length, embR.getD ((N c).getD k 0) 0 < C_B.n := fun k hk => by
        have hm : (N c).getD k 0 ∈ N c := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        exact (hvOld_vNew _ (hcomp_in_B c hc _ hm)).1
      unfold compPortEdgesOne at hce; dsimp only at hce
      split_ifs at hce with h2 h3
      · simp only [List.mem_singleton] at hce; subst hce
        exact ⟨Nat.lt_succ_of_lt (hgetB 0 (by wr_omega)), Nat.lt_succ_of_lt (hgetB 1 (by wr_omega))⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
        rcases hce with rfl | rfl | rfl
        · exact ⟨Nat.lt_succ_of_lt (hgetB 0 (by wr_omega)), Nat.lt_succ_of_lt (hgetB 1 (by wr_omega))⟩
        · exact ⟨Nat.lt_succ_of_lt (hgetB 0 (by wr_omega)), Nat.lt_succ_of_lt (hgetB 2 (by wr_omega))⟩
        · exact ⟨Nat.lt_succ_of_lt (hgetB 1 (by wr_omega)), Nat.lt_succ_of_lt (hgetB 2 (by wr_omega))⟩
      · simp at hce
    · simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at he
      obtain ⟨i, hi, rfl | rfl⟩ := he
      · have hu : S.sites.getD i 0 ∈ B :=
          hB.1 (List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))
        have hv : S.sites.getD ((i + 1) % S.sites.length) 0 ∈ B :=
          hB.1 (List.mem_toFinset.mpr (by
            rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]; exact List.getElem_mem _))
        exact ⟨Nat.lt_succ_of_lt (hvOld_vNew _ hu).1, Nat.lt_succ_of_lt (hvOld_vNew _ hv).1⟩
      · have hu : S.sites.getD i 0 ∈ B :=
          hB.1 (List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))
        exact ⟨Nat.lt_succ_self C_B.n, Nat.lt_succ_of_lt (hvOld_vNew _ hu).1⟩
  have hadj_in : ∀ u < C_B.n, ∀ v < C_B.n, H_test.adj.Adj u v ↔
      (S.graph.torso B).Adj (vOld u) (vOld v) ∨ ConsecutiveOnSites S.sites (vOld u) (vOld v) := by
    intro u hu v hv
    rw [hSh.2.2.1]
    constructor
    · rintro ⟨huv, e, hmem, hjoins⟩
      simp only [diskTestRawGraph, List.mem_append] at hmem
      rcases hmem with (hmem | hmem) | hmem
      · -- True edge of `C_B`
        left
        have hCB_adj : C_B.adj.Adj u v := ⟨huv, e, hmem, hjoins⟩
        have hS_adj : S.graph.adj.Adj (vOld u) (vOld v) :=
          (Wram.inducedGraph_adj_iff (hG := hS.1) (MU := M_B) (i := u) (j := v) hu hv).mp hCB_adj
        exact ⟨by intro hEq; exact huv (by rw [← hvNew_vOld u hu, ← hvNew_vOld v hv, hEq]),
          hvOld_mem u hu, hvOld_mem v hv, Or.inl hS_adj⟩
      · -- Component terminal-clique edge
        left
        simp only [compPortEdgesPrefix, List.mem_flatMap, List.mem_range] at hmem
        obtain ⟨c, hc, hce⟩ := hmem
        have hboth : vOld u ∈ N c ∧ vOld v ∈ N c := by
          have hmemN : ∀ k < (N c).length, vOld (embR.getD ((N c).getD k 0) 0) ∈ N c := fun k hk => by
            have hm : (N c).getD k 0 ∈ N c := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
            rw [(hvOld_vNew _ (hcomp_in_B c hc _ hm)).2]; exact hm
          unfold compPortEdgesOne at hce; dsimp only at hce
          split_ifs at hce with h2 h3
          · simp only [List.mem_singleton] at hce
            rw [hce] at hjoins
            rcases hjoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hmemN 0 (by wr_omega), hmemN 1 (by wr_omega)⟩
            · exact ⟨hmemN 1 (by wr_omega), hmemN 0 (by wr_omega)⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
            rcases hce with hce | hce | hce <;> rw [hce] at hjoins <;>
              (rcases hjoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hmemN 0 (by wr_omega), hmemN 1 (by wr_omega)⟩
            · exact ⟨hmemN 1 (by wr_omega), hmemN 0 (by wr_omega)⟩
            · exact ⟨hmemN 0 (by wr_omega), hmemN 2 (by wr_omega)⟩
            · exact ⟨hmemN 2 (by wr_omega), hmemN 0 (by wr_omega)⟩
            · exact ⟨hmemN 1 (by wr_omega), hmemN 2 (by wr_omega)⟩
            · exact ⟨hmemN 2 (by wr_omega), hmemN 1 (by wr_omega)⟩
          · simp at hce
        obtain ⟨_, _, x, hx_lt, hxB, hLx, hadj_x⟩ := ((hComp.2.2.2.2.2.2.2 c hc).2 (vOld u)).mp hboth.1
        obtain ⟨_, _, y, hy_lt, hyB, hLy, hadj_y⟩ := ((hComp.2.2.2.2.2.2.2 c hc).2 (vOld v)).mp hboth.2
        have hreach := (hComp.2.2.2.2.1 x hx_lt hxB y hy_lt hyB).mp (hLx.trans hLy.symm)
        exact ⟨by intro hEq; exact huv (by rw [← hvNew_vOld u hu, ← hvNew_vOld v hv, hEq]),
          hvOld_mem u hu, hvOld_mem v hv,
          Or.inr ⟨x, ⟨hx_lt, hxB⟩, y, ⟨hy_lt, hyB⟩, hreach, hadj_x, hadj_y⟩⟩
      · -- Boundary cycle edge (cannot be a hub spoke since `u, v < C_B.n`)
        right
        simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        obtain ⟨i, hi, hEq | hEq⟩ := hmem
        · rw [hEq] at hjoins
          have hsi : S.sites.getD i 0 = S.sites[i]'hi := List.getD_eq_getElem _ _ hi
          have hsn : S.sites.getD ((i + 1) % S.sites.length) 0 =
              S.sites[(i + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega)) :=
            List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))
          have hbi : S.sites[i]'hi ∈ B := hB.1 (List.mem_toFinset.mpr (List.getElem_mem hi))
          have hbn : S.sites[(i + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega)) ∈ B :=
            hB.1 (List.mem_toFinset.mpr (List.getElem_mem _))
          refine ⟨⟨i, hi⟩, ?_⟩
          rcases hjoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨by rw [hsi]; exact (hvOld_vNew _ hbi).2, by rw [hsn]; exact (hvOld_vNew _ hbn).2⟩
          · right; exact ⟨by rw [hsn]; exact (hvOld_vNew _ hbn).2, by rw [hsi]; exact (hvOld_vNew _ hbi).2⟩
        · rw [hEq] at hjoins
          rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
    · rintro (htor | hcon)
      · have hne : u ≠ v := fun hEq => htor.1 (congrArg vOld hEq)
        rcases htor.2.2.2 with hadj | ⟨x, ⟨hx_lt, hxB⟩, y, ⟨hy_lt, hyB⟩, hreach, hadj_x, hadj_y⟩
        · have hCB := (Wram.inducedGraph_adj_iff (hG := hS.1) (MU := M_B) (i := u) (j := v) hu hv).mpr hadj
          obtain ⟨_, e, he_mem, hjoins⟩ := hCB
          exact ⟨hne, e, by simp only [diskTestRawGraph, List.mem_append]; left; left; exact he_mem, hjoins⟩
        · wr_set c := L.getD x 0
          have hc : c < numC := hComp.2.2.2.1 x hx_lt hxB
          have hLy : L.getD y 0 = c := ((hComp.2.2.2.2.1 x hx_lt hxB y hy_lt hyB).mpr hreach).symm
          have huN : vOld u ∈ N c := ((hComp.2.2.2.2.2.2.2 c hc).2 (vOld u)).mpr
            ⟨Finset.mem_range.mp (hB.2.1 (hvOld_mem u hu)), hvOld_mem u hu, x, hx_lt, hxB, rfl, hadj_x⟩
          have hvN : vOld v ∈ N c := ((hComp.2.2.2.2.2.2.2 c hc).2 (vOld v)).mpr
            ⟨Finset.mem_range.mp (hB.2.1 (hvOld_mem v hv)), hvOld_mem v hv, y, hy_lt, hyB, hLy, hadj_y⟩
          obtain ⟨iu, hiu, hgu⟩ := List.mem_iff_getElem.mp huN
          obtain ⟨iv, hiv, hgv⟩ := List.mem_iff_getElem.mp hvN
          have hiuv : iu ≠ iv := fun hEq => by subst hEq; exact htor.1 (hgu.symm.trans hgv)
          have hlen3 := hcomp_len c hc
          have hmem_e : (u, v) ∈ compPortEdgesOne N embR c ∨ (v, u) ∈ compPortEdgesOne N embR c := by
            have hconv : ∀ k (hk : k < (N c).length),
                (N c).getD k 0 = vOld u → embR.getD ((N c).getD k 0) 0 = u := fun k _ h => by
              rw [h]; exact hvNew_vOld u hu
            have hconv' : ∀ k (hk : k < (N c).length),
                (N c).getD k 0 = vOld v → embR.getD ((N c).getD k 0) 0 = v := fun k _ h => by
              rw [h]; exact hvNew_vOld v hv
            have hgu' : (N c).getD iu 0 = vOld u := by rw [List.getD_eq_getElem _ _ hiu]; exact hgu
            have hgv' : (N c).getD iv 0 = vOld v := by rw [List.getD_eq_getElem _ _ hiv]; exact hgv
            unfold compPortEdgesOne
            have hlen_ge : 2 ≤ (N c).length := by wr_omega
            have hcase : (N c).length = 2 ∨ (N c).length = 3 := by wr_omega
            rcases hcase with h2 | h3
            · simp only [h2, ↓reduceIte, List.mem_singleton]
              have h01 : (iu = 0 ∧ iv = 1) ∨ (iu = 1 ∧ iv = 0) := by wr_omega
              rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · left; rw [hconv 0 hiu hgu', hconv' 1 hiv hgv']
              · right; rw [hconv' 0 hiv hgv', hconv 1 hiu hgu']
            · simp only [h3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
              have hiu3 : iu < 3 := by wr_omega
              have hiv3 : iv < 3 := by wr_omega
              interval_cases iu <;> interval_cases iv
              · exact absurd rfl hiuv
              · left; left; rw [hconv 0 hiu hgu', hconv' 1 hiv hgv']
              · left; right; left; rw [hconv 0 hiu hgu', hconv' 2 hiv hgv']
              · right; left; rw [hconv' 0 hiv hgv', hconv 1 hiu hgu']
              · exact absurd rfl hiuv
              · left; right; right; rw [hconv 1 hiu hgu', hconv' 2 hiv hgv']
              · right; right; left; rw [hconv' 0 hiv hgv', hconv 2 hiu hgu']
              · right; right; right; rw [hconv' 1 hiv hgv', hconv 2 hiu hgu']
              · exact absurd rfl hiuv
          rcases hmem_e with h1 | h1
          · exact ⟨hne, (u, v), (by simp only [diskTestRawGraph, List.mem_append]; left; right; exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, h1⟩), Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hne, (v, u), (by simp only [diskTestRawGraph, List.mem_append]; left; right; exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, h1⟩), Or.inr ⟨rfl, rfl⟩⟩
      · obtain ⟨i, h1 | h2⟩ := hcon
        · have hne : u ≠ v := fun hEq => by
            have hsite_eq : S.sites[i] = S.sites[(i.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega)) := by
              rw [← h1.1, ← h1.2, hEq]
            have hidx := (List.Nodup.getElem_inj_iff hS.2.1).mp hsite_eq
            by_cases hlt : i.1 + 1 < S.sites.length
            · rw [Nat.mod_eq_of_lt hlt] at hidx; wr_omega
            · rw [show i.1 + 1 = S.sites.length by wr_omega, Nat.mod_self] at hidx; wr_omega
          have he_mem : (u, v) ∈ H_raw.edges := by
            simp only [H_raw, diskTestRawGraph, List.mem_append]; right
            refine List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2, ?_⟩
            rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]
            have h1a : S.sites[i.1]'i.2 = vOld u := h1.1.symm
            have h1b : S.sites[(i.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega)) = vOld v := h1.2.symm
            rw [h1a, h1b]
            change (u, v) ∈ [(vNew (vOld u), vNew (vOld v)), (C_B.n, vNew (vOld u))]
            rw [hvNew_vOld u hu, hvNew_vOld v hv]; simp
          exact ⟨hne, (u, v), he_mem, Or.inl ⟨rfl, rfl⟩⟩
        · have hne : u ≠ v := fun hEq => by
            have hsite_eq : S.sites[(i.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega)) = S.sites[i] := by
              rw [← h2.1, ← h2.2, hEq]
            have hidx := (List.Nodup.getElem_inj_iff hS.2.1).mp hsite_eq
            by_cases hlt : i.1 + 1 < S.sites.length
            · rw [Nat.mod_eq_of_lt hlt] at hidx; wr_omega
            · rw [show i.1 + 1 = S.sites.length by wr_omega, Nat.mod_self] at hidx; wr_omega
          have he_mem : (v, u) ∈ H_raw.edges := by
            simp only [H_raw, diskTestRawGraph, List.mem_append]; right
            refine List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2, ?_⟩
            rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]
            have h2a : S.sites[(i.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega)) = vOld u := h2.1.symm
            have h2b : S.sites[i.1]'i.2 = vOld v := h2.2.symm
            rw [h2a, h2b]
            change (v, u) ∈ [(vNew (vOld v), vNew (vOld u)), (C_B.n, vNew (vOld v))]
            rw [hvNew_vOld u hu, hvNew_vOld v hv]; simp
          exact ⟨hne, (v, u), he_mem, Or.inr ⟨rfl, rfl⟩⟩
  have hadj_hub : ∀ u < C_B.n, H_test.adj.Adj C_B.n u ↔ vOld u ∈ S.sites := by
    intro u hu
    rw [hSh.2.2.1]
    constructor
    · rintro ⟨_, e, hmem, hjoins⟩
      simp only [diskTestRawGraph, List.mem_append] at hmem
      rcases hmem with (hmem | hmem) | hmem
      · have hlt := Wram.inducedGraph_isValid hS.1 M_B _ hmem
        rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
      · simp only [compPortEdgesPrefix, List.mem_flatMap, List.mem_range] at hmem
        obtain ⟨c, hc, hce⟩ := hmem
        have hgetB : ∀ k < (N c).length, embR.getD ((N c).getD k 0) 0 < C_B.n := fun k hk => by
          have hm : (N c).getD k 0 ∈ N c := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
          exact (hvOld_vNew _ (hcomp_in_B c hc _ hm)).1
        unfold compPortEdgesOne at hce; dsimp only at hce
        split_ifs at hce with h2 h3
        · simp only [List.mem_singleton] at hce; rw [hce] at hjoins
          have h0 : embR.getD ((N c).getD 0 0) 0 < C_B.n := hgetB 0 (by wr_omega)
          have h1 : embR.getD ((N c).getD 1 0) 0 < C_B.n := hgetB 1 (by wr_omega)
          dsimp only [embR, C_B] at h0 h1 hjoins
          rcases hjoins with ⟨ha, _⟩ | ⟨_, hb⟩ <;> wr_omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
          have h0 : embR.getD ((N c).getD 0 0) 0 < C_B.n := hgetB 0 (by wr_omega)
          have h1 : embR.getD ((N c).getD 1 0) 0 < C_B.n := hgetB 1 (by wr_omega)
          have h2' : embR.getD ((N c).getD 2 0) 0 < C_B.n := hgetB 2 (by wr_omega)
          dsimp only [embR, C_B] at h0 h1 h2' hce hjoins
          rcases hce with hce | hce | hce <;> rw [hce] at hjoins <;>
            (rcases hjoins with ⟨ha, _⟩ | ⟨_, hb⟩ <;> wr_omega)
        · simp at hce
      · simp only [rimAndSpokeEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        obtain ⟨i, hi, hEq | hEq⟩ := hmem
        · rw [hEq] at hjoins
          have hbi : S.sites.getD i 0 ∈ B :=
            hB.1 (List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))
          have hbn : S.sites.getD ((i + 1) % S.sites.length) 0 ∈ B :=
            hB.1 (List.mem_toFinset.mpr (by
              rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]; exact List.getElem_mem _))
          have h0 : embR.getD (S.sites.getD i 0) 0 < C_B.n := (hvOld_vNew _ hbi).1
          have h1 : embR.getD (S.sites.getD ((i + 1) % S.sites.length) 0) 0 < C_B.n := (hvOld_vNew _ hbn).1
          dsimp only [embR, C_B] at h0 h1 hjoins
          rcases hjoins with ⟨ha, _⟩ | ⟨_, hb⟩ <;> wr_omega
        · rw [hEq] at hjoins
          have hsi : S.sites.getD i 0 ∈ S.sites := by
            rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
          have hbi : S.sites.getD i 0 ∈ B := hB.1 (List.mem_toFinset.mpr hsi)
          rcases hjoins with ⟨_, rfl⟩ | ⟨h1, _⟩
          · rw [(hvOld_vNew _ hbi).2]; exact hsi
          · wr_omega
    · intro hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have he_mem : (C_B.n, u) ∈ H_raw.edges := by
        simp only [H_raw, diskTestRawGraph, List.mem_append]; right
        refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
        rw [List.getD_eq_getElem _ _ hi, hget]
        change (C_B.n, u) ∈ [_, (C_B.n, vNew (vOld u))]
        rw [hvNew_vOld u hu]; simp
      exact ⟨by wr_omega, (C_B.n, u), he_mem, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨hSh.2.1, hSh.1, hvOld_mem, hvNew_vOld, hvOld_vNew, fun i j => ?_⟩
  have hlt_of_adj : ∀ a b, H_test.adj.Adj a b → a < C_B.n + 1 ∧ b < C_B.n + 1 := by
    intro a b hab
    rw [hSh.2.2.1] at hab
    obtain ⟨_, e, he_mem, hjoins⟩ := hab
    have hkv := hH_raw_valid e he_mem
    rcases hjoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hkv
    · exact ⟨hkv.2, hkv.1⟩
  constructor
  · intro hij
    have ⟨hi, hj⟩ := hlt_of_adj i j hij
    by_cases hi' : i < C_B.n
    · by_cases hj' : j < C_B.n
      · exact Or.inl ⟨hi', hj', (hadj_in i hi' j hj').mp hij⟩
      · have hjEq : j = C_B.n := by wr_omega
        subst hjEq
        exact Or.inr (Or.inr ⟨rfl, hi', (hadj_hub i hi').mp hij.symm⟩)
    · have hiEq : i = C_B.n := by wr_omega
      subst hiEq
      have hj' : j < C_B.n := by
        have hne := hij.ne; wr_omega
      exact Or.inr (Or.inl ⟨rfl, hj', (hadj_hub j hj').mp hij⟩)
  · rintro (⟨hi, hj, h⟩ | ⟨rfl, hj, h⟩ | ⟨rfl, hi, h⟩)
    · exact (hadj_in i hi j hj).mpr h
    · exact (hadj_hub j hj).mpr h
    · exact ((hadj_hub i hi).mpr h).symm

/-- Emit component terminal-clique edges `compPortEdgesPrefix N embR numC` into a padded buffer
`dst`, returning `(compPortEdgesPrefix N embR numC).length`. -/
wram_def emitCompPortPairs (no, nl, numC, embR, dst) {
  cnt := 0
  for c in 0 .. numC {
    s0 := mem[no + c]
    s1 := mem[no + c + 1]
    deg := s1 - s0
    if deg == 2 {
      u0 := mem[embR + mem[nl + s0]]
      u1 := mem[embR + mem[nl + s0 + 1]]
      mem[dst + cnt + cnt] := u0
      mem[dst + cnt + cnt + 1] := u1
      cnt := cnt + 1
      u0 := 0; u1 := 0
    } else {
      if deg == 3 {
        u0 := mem[embR + mem[nl + s0]]
        u1 := mem[embR + mem[nl + s0 + 1]]
        u2 := mem[embR + mem[nl + s0 + 2]]
        mem[dst + cnt + cnt] := u0
        mem[dst + cnt + cnt + 1] := u1
        mem[dst + cnt + cnt + 2] := u0
        mem[dst + cnt + cnt + 3] := u2
        mem[dst + cnt + cnt + 4] := u1
        mem[dst + cnt + cnt + 5] := u2
        cnt := cnt + 3
        u0 := 0; u1 := 0; u2 := 0
      } else { skip }
    }
    s0 := 0; s1 := 0; deg := 0
  }
  return cnt
}

def emitCompPortPairsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × List ℕ × ℕ) where
  pre := fun (numC, N, embR, cap) args => ⨆ (no : ℕ) (nl : ℕ) (er : ℕ) (dst : ℕ),
    ⌜args = [no, nl, numC, er, dst] ∧ 3 * numC ≤ cap ∧
      (∀ c < numC, (N c).length ≤ 3 ∧ ∀ x ∈ N c, x < embR.length) ∧
      dst + cap + cap < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.adj no nl numC N * Assn.list er embR * Assn.free dst (cap + cap)
  post := fun (numC, N, embR, cap) args v => ⨆ (no : ℕ) (nl : ℕ) (er : ℕ) (dst : ℕ),
    ⌜args = [no, nl, numC, er, dst] ∧ v = (compPortEdgesPrefix N embR numC).length⌝ *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.list dst (Wram.padList (cap + cap) (edgeCells (compPortEdgesPrefix N embR numC)))

private lemma padList_set_two'' {cap : ℕ} {es : List (ℕ × ℕ)} (h : es.length < cap) (u v : ℕ) :
    ((Wram.padList (cap + cap) (edgeCells es)).set (es.length + es.length) u).set
      (es.length + es.length + 1) v =
    Wram.padList (cap + cap) (edgeCells (es ++ [(u, v)])) := by
  have h1 := Wram.padList_set_two h u v
  simpa [edgeCells, List.flatMap_append] using h1

private lemma padList_set_six {cap : ℕ} {es : List (ℕ × ℕ)} (h : es.length + 3 ≤ cap)
    (a b c : ℕ) :
    ((((((Wram.padList (cap + cap) (edgeCells es)).set (es.length + es.length) a).set
      (es.length + es.length + 1) b).set (es.length + es.length + 2) a).set
      (es.length + es.length + 3) c).set (es.length + es.length + 4) b).set
      (es.length + es.length + 5) c =
    Wram.padList (cap + cap) (edgeCells (es ++ [(a, b), (a, c), (b, c)])) := by
  have h1 := padList_set_two'' (cap := cap) (es := es) (by wr_omega) a b
  have h2 := padList_set_two'' (cap := cap) (es := es ++ [(a, b)]) (by simp; wr_omega) a c
  have h3 := padList_set_two'' (cap := cap) (es := es ++ [(a, b), (a, c)]) (by simp; wr_omega) b c
  simp only [List.length_append, List.length_cons, List.length_nil] at h2 h3
  rw [h1,
    show es.length + es.length + 2 = (es.length + 1) + (es.length + 1) by wr_omega,
    show es.length + es.length + 3 = (es.length + 1) + (es.length + 1) + 1 by wr_omega, h2]
  have hcat : es ++ [(a, b)] ++ [(a, c)] = es ++ [(a, b), (a, c)] := by simp
  rw [hcat,
    show es.length + es.length + 4 = (es.length + 2) + (es.length + 2) by wr_omega,
    show es.length + es.length + 5 = (es.length + 2) + (es.length + 2) + 1 by wr_omega, h3]
  simp [List.append_assoc]

theorem emitCompPortPairs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitCompPortPairs) :
    Meets w p f ((emitCompPortPairsSpec w).withCost fun x _ => 180 * x.1 + 30) := by
  sep_enter ⟨numC, N, embR, cap⟩ with hcap hN hdst hw3
  sep_apply (adj_eq no nl numC N).symm
  sep_apply (show Assn.free dst (cap + cap) =
      Assn.list dst (Wram.padList (cap + cap) (edgeCells (compPortEdgesPrefix N embR 0))) by
    simp [Assn.free, Wram.padList, edgeCells, compPortEdgesPrefix])
  have hlo := length_offsets numC N
  have hlt := length_targets numC N
  sep_step -- cnt := 0
  sep_for fun c =>
    ⟨[no, nl, numC, er, dst, (compPortEdgesPrefix N embR c).length, c, 0, 0, 0, 0, 0, 0],
      c ≤ numC, 160 * (numC - c) + 15,
      [Assn.list no (offsets numC N), Assn.list nl (targets numC N), Assn.list er embR,
       Assn.list dst (Wram.padList (cap + cap) (edgeCells (compPortEdgesPrefix N embR c)))]⟩
  · have hle_c := compPortEdgesPrefix_length_le N embR c
    have hpad_len : (Wram.padList (cap + cap) (edgeCells (compPortEdgesPrefix N embR c))).length = cap + cap :=
      Wram.length_padList (by rw [length_edgeCells]; wr_omega)
    have hO0 : (offsets numC N)[c]'(by wr_omega) = start N c := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets numC N)[c + 1]'(by wr_omega) = start N c + (N c).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    have hmono := start_mono N (show c + 1 ≤ numC by wr_omega)
    have hsucc := start_succ N c
    have hstep_eq : compPortEdgesPrefix N embR (c + 1) =
        compPortEdgesPrefix N embR c ++ compPortEdgesOne N embR c := by
      simp [compPortEdgesPrefix, List.range_succ]
    have hN_c := hN c hhi
    sep_step; rw [hO0] at hs0; subst hs0
    sep_step; rw [hO1] at hs1; subst hs1
    sep_step -- deg
    have hdeg_eq : start N c + (N c).length - start N c = (N c).length := Nat.add_sub_cancel_left _ _
    rw [hdeg_eq] at hdeg; subst hdeg
    sep_step -- if deg == 2
    · have hget0 : (targets numC N)[start N c]'(by wr_omega) = (N c).getD 0 0 := by
        rw [← List.getD_eq_getElem _ 0, show start N c = start N c + 0 by wr_omega,
          targets_getD hhi (by wr_omega)]
      have hget1 : (targets numC N)[start N c + 1]'(by wr_omega) = (N c).getD 1 0 := by
        rw [← List.getD_eq_getElem _ 0, targets_getD hhi (by wr_omega)]
      have hm0 : (N c).getD 0 0 < embR.length :=
        hN_c.2 _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      have hm1 : (N c).getD 1 0 < embR.length :=
        hN_c.2 _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      sep_step; sep_step -- u0, u1
      sep_run
      · rw [hu0, hu1, ← List.getD_eq_getElem embR 0, ← List.getD_eq_getElem embR 0,
          hget0, hget1, padList_set_two'' (by wr_omega), hstep_eq]; simp [compPortEdgesOne, hcond]
      · rw [hcnt, hstep_eq, List.length_append]; simp [compPortEdgesOne, hcond]
    · sep_step -- if deg == 3
      · have hget0 : (targets numC N)[start N c]'(by wr_omega) = (N c).getD 0 0 := by
          rw [← List.getD_eq_getElem _ 0, show start N c = start N c + 0 by wr_omega,
            targets_getD hhi (by wr_omega)]
        have hget1 : (targets numC N)[start N c + 1]'(by wr_omega) = (N c).getD 1 0 := by
          rw [← List.getD_eq_getElem _ 0, targets_getD hhi (by wr_omega)]
        have hget2 : (targets numC N)[start N c + 2]'(by wr_omega) = (N c).getD 2 0 := by
          rw [← List.getD_eq_getElem _ 0, targets_getD hhi (by wr_omega)]
        have hm0 : (N c).getD 0 0 < embR.length :=
          hN_c.2 _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
        have hm1 : (N c).getD 1 0 < embR.length :=
          hN_c.2 _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
        have hm2 : (N c).getD 2 0 < embR.length :=
          hN_c.2 _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
        sep_step; sep_step; sep_step -- u0, u1, u2
        sep_run
        · rw [hu0, hu1, hu2, ← List.getD_eq_getElem embR 0, ← List.getD_eq_getElem embR 0,
            ← List.getD_eq_getElem embR 0, hget0, hget1, hget2,
            padList_set_six (by wr_omega), hstep_eq]
          simp [compPortEdgesOne, hcond_1]
        · rw [hcnt, hstep_eq, List.length_append]; simp [compPortEdgesOne, hcond_1]
      · sep_run
        · rw [hstep_eq]; simp [compPortEdgesOne, hcond, hcond_1]
        · rw [hstep_eq, List.length_append]; simp [compPortEdgesOne, hcond, hcond_1]
  · sep_apply adj_eq no nl numC N
    sep_step -- return cnt

/-- Emit `rimAndSpokeEdgesPrefix Ω embR nB Ω.length` (`2 * Ω.length` edges) at `dst`,
returning `dst + 4 * Ω.length`. -/
wram_def emitRimAndSpokes (omPtr, omLen, embR, nB, dst) {
  for i in 0 .. omLen {
    u := mem[embR + mem[omPtr + i]]
    nxt := i + 1
    if nxt == omLen { nxt := 0 } else { skip }
    v := mem[embR + mem[omPtr + nxt]]
    p := dst + i + i + i + i
    mem[p] := u
    mem[p + 1] := v
    mem[p + 2] := nB
    mem[p + 3] := u
    u := 0; nxt := 0; v := 0; p := 0
  }
  return dst + omLen + omLen + omLen + omLen
}

def emitRimAndSpokesSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (Ω, embR, nB) args => ⨆ (omPtr : ℕ) (er : ℕ) (dst : ℕ),
    ⌜args = [omPtr, Ω.length, er, nB, dst] ∧
      (∀ v ∈ Ω, v < embR.length) ∧
      dst + 4 * Ω.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list omPtr Ω * Assn.list er embR * Assn.free dst (4 * Ω.length)
  post := fun (Ω, embR, nB) args v => ⨆ (omPtr : ℕ) (er : ℕ) (dst : ℕ),
    ⌜args = [omPtr, Ω.length, er, nB, dst] ∧ v = dst + 4 * Ω.length⌝ *
    Assn.list omPtr Ω * Assn.list er embR *
    Assn.list dst (edgeCells (rimAndSpokeEdgesPrefix Ω embR nB Ω.length))

private lemma padList_set_four {cap : ℕ} {es : List (ℕ × ℕ)} (h : es.length + 2 ≤ cap)
    (a b c d : ℕ) :
    ((((Wram.padList (cap + cap) (edgeCells es)).set (es.length + es.length) a).set
      (es.length + es.length + 1) b).set (es.length + es.length + 2) c).set
      (es.length + es.length + 3) d =
    Wram.padList (cap + cap) (edgeCells (es ++ [(a, b), (c, d)])) := by
  have h1 := padList_set_two'' (cap := cap) (es := es) (by wr_omega) a b
  have h2 := padList_set_two'' (cap := cap) (es := es ++ [(a, b)]) (by simp; wr_omega) c d
  simp only [List.length_append, List.length_cons, List.length_nil] at h2
  rw [h1,
    show es.length + es.length + 2 = (es.length + 1) + (es.length + 1) by wr_omega,
    show es.length + es.length + 3 = (es.length + 1) + (es.length + 1) + 1 by wr_omega, h2]
  simp [List.append_assoc]

theorem emitRimAndSpokes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitRimAndSpokes) :
    Meets w p f ((emitRimAndSpokesSpec w).withCost fun x _ => 90 * x.1.length + 35) := by
  sep_enter ⟨Ω, embR, nB⟩ with hΩ hdst hw1
  sep_apply (show Assn.free dst (4 * Ω.length) =
      Assn.list dst (Wram.padList (2 * Ω.length + 2 * Ω.length)
        (edgeCells (rimAndSpokeEdgesPrefix Ω embR nB 0))) by
    rw [show 4 * Ω.length = 2 * Ω.length + 2 * Ω.length by wr_omega]
    simp [Assn.free, Wram.padList, edgeCells, rimAndSpokeEdgesPrefix])
  sep_for fun i =>
    ⟨[omPtr, Ω.length, er, nB, dst, i, 0, 0, 0, 0], i ≤ Ω.length, 75 * (Ω.length - i) + 15,
      [Assn.list omPtr Ω, Assn.list er embR,
       Assn.list dst (Wram.padList (2 * Ω.length + 2 * Ω.length)
         (edgeCells (rimAndSpokeEdgesPrefix Ω embR nB i)))]⟩
  · have hlen := length_rimAndSpokeEdgesPrefix Ω embR nB i
    have hpad : (Wram.padList (2 * Ω.length + 2 * Ω.length)
        (edgeCells (rimAndSpokeEdgesPrefix Ω embR nB i))).length = 2 * Ω.length + 2 * Ω.length :=
      Wram.length_padList (by rw [length_edgeCells, hlen]; wr_omega)
    have hstep : rimAndSpokeEdgesPrefix Ω embR nB (i + 1) =
        rimAndSpokeEdgesPrefix Ω embR nB i ++
          [(embR.getD (Ω.getD i 0) 0, embR.getD (Ω.getD ((i + 1) % Ω.length) 0) 0),
           (nB, embR.getD (Ω.getD i 0) 0)] := by
      simp [rimAndSpokeEdgesPrefix, List.range_succ]
    have hiu : Ω[i]'hhi < embR.length := hΩ _ (List.getElem_mem hhi)
    sep_step -- u
    rw [← List.getD_eq_getElem _ 0 hiu, ← List.getD_eq_getElem _ 0 hhi] at hu; subst hu
    sep_step -- nxt
    sep_step -- if nxt == omLen
    · have hmod : (i + 1) % Ω.length = 0 := by rw [hcond, Nat.mod_self]
      have h0lt : 0 < Ω.length := by wr_omega
      have hv0 : Ω[0]'h0lt < embR.length := hΩ _ (List.getElem_mem h0lt)
      have hget0 : Ω.getD 0 0 = Ω.getD ((i + 1) % Ω.length) 0 := by rw [hmod]
      sep_step; sep_step -- nxt := 0; v
      rw [← List.getD_eq_getElem _ 0 hv0, ← List.getD_eq_getElem _ 0 h0lt, hget0] at hv; subst hv
      sep_step -- p
      sep_run
      have hset := padList_set_four (cap := 2 * Ω.length) (es := rimAndSpokeEdgesPrefix Ω embR nB i)
        (by rw [hlen]; wr_omega) (embR.getD (Ω.getD i 0) 0)
        (embR.getD (Ω.getD ((i + 1) % Ω.length) 0) 0) nB (embR.getD (Ω.getD i 0) 0)
      rw [hlen] at hset
      rw [show p_1 - dst = 2 * i + 2 * i by wr_omega,
        show p_1 + 1 - dst = 2 * i + 2 * i + 1 by wr_omega,
        show p_1 + 2 - dst = 2 * i + 2 * i + 2 by wr_omega,
        show p_1 + 3 - dst = 2 * i + 2 * i + 3 by wr_omega]
      rw [← hstep] at hset; exact hset
    · have hlt : i + 1 < Ω.length := by wr_omega
      have hmod : (i + 1) % Ω.length = i + 1 := Nat.mod_eq_of_lt hlt
      have hv1 : Ω[i + 1]'hlt < embR.length := hΩ _ (List.getElem_mem hlt)
      have hget1 : Ω.getD (i + 1) 0 = Ω.getD ((i + 1) % Ω.length) 0 := by rw [hmod]
      sep_step; sep_step -- skip; v
      rw [← List.getD_eq_getElem _ 0 hv1, ← List.getD_eq_getElem _ 0 hlt, hget1] at hv; subst hv
      sep_step -- p
      sep_run
      have hset := padList_set_four (cap := 2 * Ω.length) (es := rimAndSpokeEdgesPrefix Ω embR nB i)
        (by rw [hlen]; wr_omega) (embR.getD (Ω.getD i 0) 0)
        (embR.getD (Ω.getD ((i + 1) % Ω.length) 0) 0) nB (embR.getD (Ω.getD i 0) 0)
      rw [hlen] at hset
      rw [show p_1 - dst = 2 * i + 2 * i by wr_omega,
        show p_1 + 1 - dst = 2 * i + 2 * i + 1 by wr_omega,
        show p_1 + 2 - dst = 2 * i + 2 * i + 2 by wr_omega,
        show p_1 + 3 - dst = 2 * i + 2 * i + 3 by wr_omega]
      rw [← hstep] at hset; exact hset
  · have hfull : Wram.padList (2 * Ω.length + 2 * Ω.length)
        (edgeCells (rimAndSpokeEdgesPrefix Ω embR nB Ω.length)) =
        edgeCells (rimAndSpokeEdgesPrefix Ω embR nB Ω.length) := by
      rw [Wram.padList]
      have hlen_full : (edgeCells (rimAndSpokeEdgesPrefix Ω embR nB Ω.length)).length =
          2 * Ω.length + 2 * Ω.length := by
        rw [length_edgeCells, length_rimAndSpokeEdgesPrefix]
      simp [hlen_full]
    sep_apply (congrArg (Assn.list dst) hfull)
    sep_step -- return

end MinorDecomp
