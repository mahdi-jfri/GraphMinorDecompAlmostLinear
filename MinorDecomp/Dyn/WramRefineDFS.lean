module

public import MinorDecomp.Dyn.WramProfileDFSDriver
public import MinorDecomp.Dyn.WramClosureTorso

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Lazy Top-Down Profile Computation and Blockage DFS (`WramRefineDFS`, `[Dyn2023, Lemma 4.23]`)

Implements and verifies the lazy Step 2 profile-computation and blockage-DFS helpers that run in
`O(|F'| · (clMaxStates c ℓ · M · B + B³) + 1)` time without initializing `pProfFlat` on nodes
outside `T_pref ∪ F'`:
* `refCopyStrideMat` (`O(kB² + 1)`): copies the `kB × kB` prefix of a `B`-strided adjacency matrix
  into a dense `kB × kB` boolean matrix `pDst`.
* `refOrSubAdjRow` & `refOrSubAdj` (`O(kSub² · (kSrc + kDst + 1) + 1)`): for every pair `(u, v)`
  in a sorted subset `pSub[0..kSub)`, if `u, v` are adjacent in `(pSrcV, kSrc, pSrcAdj, strideSrc)`,
  sets `pDst[idx(u) * kDst + idx(v)] := 1`. Handles both parent-profile restriction
  `profile(parent y) ∩ pairFinset (adh y)` and child-torso restriction
  `H_z.edges ∩ pairFinset (adh z)` of Claim A.10 (`localProfileEdges`).
* `refLazyDfsMod`: composed deterministic module.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Dense Prefix Matrix Copy (`refCopyStrideMat`) -/

section RefCopyStrideMat

/-- Copies the `k × k` upper-left submatrix of `pSrc` (stride `B`) into dense `k × k` matrix `pDst`. -/
wram_def refCopyStrideRow (pSrc, B, pDst, k, i) {
  j := 0
  while j < k {
    v := mem[pSrc + i * B + j]
    mem[pDst + i * k + j] := v
    j := j + 1
  }
  return 0
}

wram_def refCopyStrideMat (copyRowP : ℕ) (pSrc, B, pDst, k) {
  i := 0
  while i < k {
    _r := copyRowP(pSrc, B, pDst, k, i)
    i := i + 1
  }
  return 0
}

/-- Pure dense `k × k` submatrix extracted from a `B`-strided matrix `src`. -/
def densePrefixMat (src : List ℕ) (B k : ℕ) : List ℕ :=
  (List.range (k * k)).map fun idx => src.getD ((idx / k) * B + (idx % k)) 0

lemma densePrefixMat_length (src : List ℕ) (B k : ℕ) :
    (densePrefixMat src B k).length = k * k := by
  simp [densePrefixMat]

/-- Pure relation after copying row `i` up to column `j`. -/
def copyStrideRowList (src dst : List ℕ) (B k i j : ℕ) : List ℕ :=
  (List.range (k * k)).map fun idx =>
    if idx / k = i ∧ idx % k < j then src.getD (i * B + idx % k) 0 else dst.getD idx 0

lemma copyStrideRowList_length (src dst : List ℕ) (B k i j : ℕ) :
    (copyStrideRowList src dst B k i j).length = k * k := by
  simp [copyStrideRowList]

lemma copyStrideRowList_zero (src dst : List ℕ) (B k i : ℕ) (hdst : dst.length = k * k) :
    copyStrideRowList src dst B k i 0 = dst := by
  apply List.ext_getElem (by rw [copyStrideRowList_length, hdst])
  intro idx h1 h2
  simp only [copyStrideRowList, List.getElem_map, List.getElem_range, Nat.not_lt_zero, and_false, ↓reduceIte]
  exact List.getD_eq_getElem _ 0 h2

lemma copyStrideRowList_succ {src dst : List ℕ} {B k i j : ℕ}
    (hi : i < k) (hj : j < k) :
    (copyStrideRowList src dst B k i j).set (i * k + j) (src.getD (i * B + j) 0) =
      copyStrideRowList src dst B k i (j + 1) := by
  apply List.ext_getElem (by simp [copyStrideRowList_length])
  intro idx h1 h2
  have hidx : idx < k * k := by simpa [copyStrideRowList_length] using h2
  have hk : 0 < k := by wr_omega
  have hq : idx / k < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
  have hr : idx % k < k := Nat.mod_lt _ hk
  by_cases heq : idx = i * k + j
  · subst heq
    rw [List.getElem_set_self h1]
    simp only [copyStrideRowList, List.getElem_map, List.getElem_range]
    have hdiv : (i * k + j) / k = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (i * k + j) % k = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp [hdiv, hmod]
  · rw [List.getElem_set_ne (Ne.symm heq) h1]
    simp only [copyStrideRowList, List.getElem_map, List.getElem_range]
    have hne : ¬ (idx / k = i ∧ idx % k = j) := by
      rintro ⟨h1', h2'⟩
      have hdm := Nat.div_add_mod idx k
      rw [h1', h2', Nat.mul_comm] at hdm; exact heq hdm.symm
    have hiff : (idx / k = i ∧ idx % k < j) ↔ (idx / k = i ∧ idx % k < j + 1) := by
      constructor <;> rintro ⟨a, b⟩
      · exact ⟨a, by wr_omega⟩
      · exact ⟨a, by have : idx % k ≠ j := fun h => hne ⟨a, h⟩; wr_omega⟩
    simp only [hiff]

structure CopyStrideRowIn where
  B : ℕ
  k : ℕ
  i : ℕ
  src : List ℕ
  dst : List ℕ

def refCopyStrideRowSpec (ws : ℕ) : Spec CopyStrideRowIn where
  pre := fun d args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, d.B, pDst, d.k, d.i] ∧
        d.k ≤ d.B ∧ d.i < d.k ∧ d.src.length = d.B * d.B ∧ d.dst.length = d.k * d.k ∧
        d.B * d.B + d.k * d.k + 32 < 2 ^ ws⌝ *
      Assn.list pSrc d.src * Assn.list pDst d.dst
  post := fun d args r =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, d.B, pDst, d.k, d.i] ∧ r = 0⌝ *
      Assn.list pSrc d.src * Assn.list pDst (copyStrideRowList d.src d.dst d.B d.k d.i d.k)

theorem refCopyStrideRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refCopyStrideRow) :
    Meets ws prog f ((refCopyStrideRowSpec ws).withCost fun d _ => 45 * d.k + 30) := by
  sep_enter d with hkB hik hsrc hdst hws
  sep_words
  have hk_pos : 0 < d.k := by wr_omega
  have hB_pos : 0 < d.B := by wr_omega
  have hpSrc_end : pSrc + d.B * d.B ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [hsrc]; exact Nat.mul_pos hB_pos hB_pos)); wr_omega
  have hpDst_end : pDst + d.k * d.k ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hdst]; exact Nat.mul_pos hk_pos hk_pos)); wr_omega
  sep_step -- j := 0
  sep_apply (show Assn.list pDst d.dst = Assn.list pDst (copyStrideRowList d.src d.dst d.B d.k d.i 0) from
    by rw [copyStrideRowList_zero d.src d.dst d.B d.k d.i hdst])
  sep_while (fun st : ℕ × ℕ =>
    let j := st.1
    (⟨[pSrc, d.B, pDst, d.k, d.i, j, st.2],
      j ≤ d.k,
      45 * (d.k - j) + 12,
      [Assn.list pSrc d.src, Assn.list pDst (copyStrideRowList d.src d.dst d.B d.k d.i j)]⟩ : SInv))
    (fun st => d.k - st.1)
    from (0, 0) with ⟨j, v0⟩
  · have hj_lt : j < d.k := by wr_omega
    have hiB_lt : d.i * d.B + j < d.B * d.B := by
      have : (d.i + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have : (d.i + 1) * d.B = d.i * d.B + d.B := by ring
      wr_omega
    have hik_lt : d.i * d.k + j < d.k * d.k := by
      have : (d.i + 1) * d.k ≤ d.k * d.k := Nat.mul_le_mul_right d.k (by wr_omega)
      have : (d.i + 1) * d.k = d.i * d.k + d.k := by ring
      wr_omega
    have hv_eq : d.src[d.i * d.B + j]'(by rw [hsrc]; exact hiB_lt) = d.src.getD (d.i * d.B + j) 0 :=
      (List.getD_eq_getElem _ 0 (by rw [hsrc]; exact hiB_lt)).symm
    have hlen_cur : (copyStrideRowList d.src d.dst d.B d.k d.i j).length = d.k * d.k :=
      copyStrideRowList_length _ _ _ _ _ _
    sep_step -- v := mem[pSrc + i * B + j]
    rw [hv_eq] at hv; subst hv
    sep_step -- mem[pDst + i * k + j] := v
    rw [copyStrideRowList_succ hik hj_lt]
    sep_step -- j := j + 1
  · have hjeq : j = d.k := by wr_omega
    subst hjeq
    sep_step -- return 0

/-- Pure `k × k` matrix after copying rows `< r` from `B`-strided `src`. -/
def copyStrideMatList (src dst : List ℕ) (B k r : ℕ) : List ℕ :=
  (List.range (k * k)).map fun idx =>
    if idx / k < r then src.getD ((idx / k) * B + idx % k) 0 else dst.getD idx 0

lemma copyStrideMatList_length (src dst : List ℕ) (B k r : ℕ) :
    (copyStrideMatList src dst B k r).length = k * k := by
  simp [copyStrideMatList]

lemma copyStrideMatList_zero (src dst : List ℕ) (B k : ℕ) (hdst : dst.length = k * k) :
    copyStrideMatList src dst B k 0 = dst := by
  apply List.ext_getElem (by rw [copyStrideMatList_length, hdst])
  intro idx h1 h2
  simp only [copyStrideMatList, List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte]
  exact List.getD_eq_getElem _ 0 h2

lemma copyStrideMatList_succ (src dst : List ℕ) (B k r : ℕ) :
    copyStrideRowList src (copyStrideMatList src dst B k r) B k r k =
      copyStrideMatList src dst B k (r + 1) := by
  apply List.ext_getElem (by simp [copyStrideRowList_length, copyStrideMatList_length])
  intro idx h1 h2
  have hidx : idx < k * k := by simpa [copyStrideMatList_length] using h2
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hidx
    · exact h
  have hr : idx % k < k := Nat.mod_lt _ hk
  simp only [copyStrideRowList, List.getElem_map, List.getElem_range]
  by_cases heq : idx / k = r
  · simp only [heq, hr, and_self, ↓reduceIte]
    simp only [copyStrideMatList, List.getElem_map, List.getElem_range, heq, Nat.lt_succ_self, ↓reduceIte]
  · simp only [heq, false_and, ↓reduceIte]
    rw [List.getD_eq_getElem _ 0 (by rw [copyStrideMatList_length]; exact hidx)]
    simp only [copyStrideMatList, List.getElem_map, List.getElem_range]
    have hiff : (idx / k < r) ↔ (idx / k < r + 1) := by wr_omega
    simp only [hiff]

lemma copyStrideMatList_full (src dst : List ℕ) (B k : ℕ) :
    copyStrideMatList src dst B k k = densePrefixMat src B k := by
  apply List.ext_getElem (by simp [copyStrideMatList_length, densePrefixMat_length])
  intro idx h1 h2
  have hidx : idx < k * k := by simpa [densePrefixMat_length] using h2
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hidx
    · exact h
  have hq : idx / k < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
  simp [copyStrideMatList, densePrefixMat, hq]

def refCopyStrideMatSpec (ws : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (B, k, src) args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, B, pDst, k] ∧
        k ≤ B ∧ src.length = B * B ∧ B * B + k * k + 32 < 2 ^ ws⌝ *
      Assn.list pSrc src * Assn.block pDst (k * k)
  post := fun (B, k, src) args r =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, B, pDst, k] ∧ r = 0⌝ *
      Assn.list pSrc src * Assn.list pDst (densePrefixMat src B k)

theorem refCopyStrideMat_meets {ws : ℕ} {prog : Program} {f copyRowP : ℕ} {Krow : ℕ}
    (hf : prog.procs[f]? = some (refCopyStrideMat copyRowP))
    (hrow : Meets ws prog copyRowP ((refCopyStrideRowSpec ws).withCost fun d _ => Krow * (d.k + 1))) :
    Meets ws prog f ((refCopyStrideMatSpec ws).withCost fun (_, k, _) _ =>
      k * (Krow * (k + 1) + 45) + 35) := by
  sep_enter ⟨B, k, src⟩ with hkB hsrc hws
  sep_apply (show Assn.block pDst (k * k) = ⨆ dst0 : List ℕ, ⌜dst0.length = k * k⌝ * Assn.list pDst dst0 from rfl)
  sep_words
  wr_set stepC := Krow * (k + 1) + 45 with hsc_def
  sep_step -- i := 0
  sep_apply (show Assn.list pDst dst0 = Assn.list pDst (copyStrideMatList src dst0 B k 0) from
    by rw [copyStrideMatList_zero src dst0 B k ‹dst0.length = k * k›])
  sep_while (fun st : ℕ × ℕ =>
    let i := st.1
    (⟨[pSrc, B, pDst, k, i, st.2],
      i ≤ k,
      (k - i) * stepC + 12,
      [Assn.list pSrc src, Assn.list pDst (copyStrideMatList src dst0 B k i)]⟩ : SInv))
    (fun st => k - st.1)
    from (0, 0) with ⟨i, r0⟩
  · have hi_lt : i < k := by wr_omega
    have hstep_split : ((k : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((k : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    have hlen_cur : (copyStrideMatList src dst0 B k i).length = k * k := copyStrideMatList_length ..
    sep_step from (⟨B, k, i, src, copyStrideMatList src dst0 B k i⟩ : CopyStrideRowIn)
    rw [copyStrideMatList_succ src dst0 B k i]
    sep_step -- i := i + 1
  · have hieq : i = k := by wr_omega
    subst hieq
    rw [copyStrideMatList_full]
    sep_step -- return 0

end RefCopyStrideMat

/-! ## Section 2: Subset-Restricted Adjacency OR (`refOrSubAdj`) -/

section RefOrSubAdj

/-- For fixed `a < kSub`, scans `b = 0 .. kSub - 1` and for every pair `(u, v) = (sub[a], sub[b])`
adjacent in `(pSrcV, kSrc, pSrcAdj, strideSrc)`, sets `pDst[idx(u) * kDst + idx(v)] := 1`. -/
wram_def refOrSubAdjRow (idxOfP : ℕ)
    (pSub, kSub, pSrcV, kSrc, pSrcAdj, strideSrc, pDstV, kDst, pDstR, a) {
  u := mem[pSub + a]
  ia := idxOfP(pSrcV, kSrc, u)
  da := idxOfP(pDstV, kDst, u)
  b := 0
  while b < kSub {
    v := mem[pSub + b]
    ib := idxOfP(pSrcV, kSrc, v)
    e := mem[pSrcAdj + ia * strideSrc + ib]
    if e == 1 {
      db := idxOfP(pDstV, kDst, v)
      mem[pDstR + da * kDst + db] := 1
    }
    b := b + 1
  }
  return 0
}

wram_def refOrSubAdj (rowP : ℕ)
    (pSub, kSub, pSrcV, kSrc, pSrcAdj, strideSrc, pDstV, kDst, pDstR) {
  a := 0
  while a < kSub {
    _r := rowP(pSub, kSub, pSrcV, kSrc, pSrcAdj, strideSrc, pDstV, kDst, pDstR, a)
    a := a + 1
  }
  return 0
}

/-- Pure boolean relation after ORing edges `(sub[a], sub[b])` for `b < k` from `(srcV, srcAdj, strideSrc)`. -/
def orSubAdjRowRel (sub srcV srcAdj dstV : List ℕ) (strideSrc : ℕ)
    (R0 : ℕ → ℕ → Bool) (a k : ℕ) (i j : ℕ) : Bool :=
  R0 i j || decide (∃ b < k,
    let u := sub.getD a 0
    let v := sub.getD b 0
    i = dstV.idxOf u ∧ j = dstV.idxOf v ∧
    srcAdj.getD (srcV.idxOf u * strideSrc + srcV.idxOf v) 0 = 1)

/-- Pure boolean relation after ORing all pairs `(sub[a], sub[b])` for `a < r, b < sub.length`. -/
def orSubAdjRel (sub srcV srcAdj dstV : List ℕ) (strideSrc : ℕ)
    (R0 : ℕ → ℕ → Bool) (r : ℕ) (i j : ℕ) : Bool :=
  R0 i j || decide (∃ a < r, ∃ b < sub.length,
    let u := sub.getD a 0
    let v := sub.getD b 0
    i = dstV.idxOf u ∧ j = dstV.idxOf v ∧
    srcAdj.getD (srcV.idxOf u * strideSrc + srcV.idxOf v) 0 = 1)

structure RefOrSubRowIn where
  sub : List ℕ
  srcV : List ℕ
  srcAdj : List ℕ
  strideSrc : ℕ
  dstV : List ℕ
  R0 : ℕ → ℕ → Bool
  a : ℕ

def refOrSubAdjRowSpec (ws : ℕ) : Spec RefOrSubRowIn where
  pre := fun d args =>
    ⨆ (pSub : ℕ) (pSrcV : ℕ) (pSrcAdj : ℕ) (pDstV : ℕ) (pDstR : ℕ),
      ⌜args = [pSub, d.sub.length, pSrcV, d.srcV.length, pSrcAdj, d.strideSrc, pDstV, d.dstV.length, pDstR, d.a] ∧
        d.a < d.sub.length ∧
        d.srcV.length ≤ d.strideSrc ∧ d.srcAdj.length = d.strideSrc * d.strideSrc ∧
        (∀ x ∈ d.sub, x ∈ d.srcV ∧ x ∈ d.dstV) ∧
        d.sub.length + d.strideSrc * d.strideSrc + d.dstV.length * d.dstV.length + 32 < 2 ^ ws⌝ *
      Assn.list pSub d.sub * Assn.list pSrcV d.srcV * Assn.list pSrcAdj d.srcAdj *
      Assn.list pDstV d.dstV * Assn.list pDstR (encodeBoolMat d.dstV.length d.R0)
  post := fun d args r =>
    ⨆ (pSub : ℕ) (pSrcV : ℕ) (pSrcAdj : ℕ) (pDstV : ℕ) (pDstR : ℕ),
      ⌜args = [pSub, d.sub.length, pSrcV, d.srcV.length, pSrcAdj, d.strideSrc, pDstV, d.dstV.length, pDstR, d.a] ∧ r = 0⌝ *
      Assn.list pSub d.sub * Assn.list pSrcV d.srcV * Assn.list pSrcAdj d.srcAdj *
      Assn.list pDstV d.dstV *
      Assn.list pDstR (encodeBoolMat d.dstV.length
        (orSubAdjRowRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 d.a d.sub.length))

theorem refOrSubAdjRow_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ} {Kidx : ℕ}
    (hf : prog.procs[f]? = some (refOrSubAdjRow idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => Kidx * (as.length + 1))) :
    Meets ws prog f ((refOrSubAdjRowSpec ws).withCost fun d _ =>
      (d.sub.length + 1) * (Kidx * (d.srcV.length + d.dstV.length + 2) + 80) + 40) := by
  sep_enter d with ha_lt hsrc_le hadj_len hsub_mem hws
  sep_words
  have hu_mem : d.sub[d.a]'ha_lt ∈ d.sub := List.getElem_mem ha_lt
  have hu_src : d.sub[d.a]'ha_lt ∈ d.srcV := (hsub_mem _ hu_mem).1
  have hu_dst : d.sub[d.a]'ha_lt ∈ d.dstV := (hsub_mem _ hu_mem).2
  have hia_lt : d.srcV.idxOf (d.sub[d.a]'ha_lt) < d.srcV.length := List.idxOf_lt_length_iff.mpr hu_src
  have hda_lt : d.dstV.idxOf (d.sub[d.a]'ha_lt) < d.dstV.length := List.idxOf_lt_length_iff.mpr hu_dst
  have hsrc_pos : 0 < d.strideSrc := by wr_omega
  have hdst_pos : 0 < d.dstV.length := by wr_omega
  have hsrc_le_sq : d.strideSrc ≤ d.strideSrc * d.strideSrc := Nat.le_mul_self _
  have hdst_le_sq : d.dstV.length ≤ d.dstV.length * d.dstV.length := Nat.le_mul_self _
  have hsrcV_ws : d.srcV.length + 2 < 2 ^ ws := by wr_omega
  have hdstV_ws : d.dstV.length + 2 < 2 ^ ws := by wr_omega
  have hpAdj_end : pSrcAdj + d.strideSrc * d.strideSrc ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hadj_len]; exact Nat.mul_pos hsrc_pos hsrc_pos)); wr_omega
  have hlen_R0 : (encodeBoolMat d.dstV.length d.R0).length = d.dstV.length * d.dstV.length :=
    encodeBoolMat_length _ _
  have hpDstR_end : pDstR + d.dstV.length * d.dstV.length ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [hlen_R0]; exact Nat.mul_pos hdst_pos hdst_pos)); wr_omega
  have hu_get : d.sub[d.a]'ha_lt = d.sub.getD d.a 0 := (List.getD_eq_getElem _ 0 ha_lt).symm
  wr_set stepC := Kidx * (d.srcV.length + d.dstV.length + 2) + 80 with hsc_def
  sep_step -- u := mem[pSub + a]
  subst u
  sep_step from (d.srcV, d.sub[d.a]'ha_lt) -- ia := idxOfP(...)
  subst ia
  sep_step from (d.dstV, d.sub[d.a]'ha_lt) -- da := idxOfP(...)
  subst da
  sep_step -- b := 0
  sep_apply (show Assn.list pDstR (encodeBoolMat d.dstV.length d.R0) =
    Assn.list pDstR (encodeBoolMat d.dstV.length
      (orSubAdjRowRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 d.a 0)) from by
    congr 1; apply encodeBoolMat_congr; intro i _ j _; simp [orSubAdjRowRel])
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    let b := st.1
    (⟨[pSub, d.sub.length, pSrcV, d.srcV.length, pSrcAdj, d.strideSrc, pDstV, d.dstV.length, pDstR, d.a,
        d.sub[d.a]'ha_lt, d.srcV.idxOf (d.sub[d.a]'ha_lt), d.dstV.idxOf (d.sub[d.a]'ha_lt),
        b, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      b ≤ d.sub.length,
      (d.sub.length - b) * stepC + 12,
      [Assn.list pSub d.sub, Assn.list pSrcV d.srcV, Assn.list pSrcAdj d.srcAdj,
       Assn.list pDstV d.dstV,
       Assn.list pDstR (encodeBoolMat d.dstV.length
         (orSubAdjRowRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 d.a b))]⟩ : SInv))
    (fun st => d.sub.length - st.1)
    from (0, 0, 0, 0, 0) with ⟨b, v0, ib0, e0, db0⟩
  · have hb_lt : b < d.sub.length := by wr_omega
    have hv_mem : d.sub[b]'hb_lt ∈ d.sub := List.getElem_mem hb_lt
    have hv_src : d.sub[b]'hb_lt ∈ d.srcV := (hsub_mem _ hv_mem).1
    have hv_dst : d.sub[b]'hb_lt ∈ d.dstV := (hsub_mem _ hv_mem).2
    have hib_lt : d.srcV.idxOf (d.sub[b]'hb_lt) < d.srcV.length := List.idxOf_lt_length_iff.mpr hv_src
    have hdb_lt : d.dstV.idxOf (d.sub[b]'hb_lt) < d.dstV.length := List.idxOf_lt_length_iff.mpr hv_dst
    have hv_get : d.sub[b]'hb_lt = d.sub.getD b 0 := (List.getD_eq_getElem _ 0 hb_lt).symm
    have hsrc_idx_lt : d.srcV.idxOf (d.sub[d.a]'ha_lt) * d.strideSrc + d.srcV.idxOf (d.sub[b]'hb_lt) < d.strideSrc * d.strideSrc := by
      have : (d.srcV.idxOf (d.sub[d.a]'ha_lt) + 1) * d.strideSrc ≤ d.strideSrc * d.strideSrc :=
        Nat.mul_le_mul_right d.strideSrc (by wr_omega)
      have : (d.srcV.idxOf (d.sub[d.a]'ha_lt) + 1) * d.strideSrc =
          d.srcV.idxOf (d.sub[d.a]'ha_lt) * d.strideSrc + d.strideSrc := by ring
      wr_omega
    have hdst_idx_lt : d.dstV.idxOf (d.sub[d.a]'ha_lt) * d.dstV.length + d.dstV.idxOf (d.sub[b]'hb_lt) <
        d.dstV.length * d.dstV.length := by
      have : (d.dstV.idxOf (d.sub[d.a]'ha_lt) + 1) * d.dstV.length ≤ d.dstV.length * d.dstV.length :=
        Nat.mul_le_mul_right d.dstV.length (by wr_omega)
      have : (d.dstV.idxOf (d.sub[d.a]'ha_lt) + 1) * d.dstV.length =
          d.dstV.idxOf (d.sub[d.a]'ha_lt) * d.dstV.length + d.dstV.length := by ring
      wr_omega
    have hstep_split : ((d.sub.length : ℤ) - (b : ℤ)) * (stepC : ℤ) =
        ((d.sub.length : ℤ) - ((b + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    have he_eq : d.srcAdj[d.srcV.idxOf (d.sub[d.a]'ha_lt) * d.strideSrc + d.srcV.idxOf (d.sub[b]'hb_lt)]'(by rw [hadj_len]; exact hsrc_idx_lt) =
        d.srcAdj.getD (d.srcV.idxOf (d.sub.getD d.a 0) * d.strideSrc + d.srcV.idxOf (d.sub.getD b 0)) 0 := by
      rw [← hu_get, ← hv_get, List.getD_eq_getElem _ 0 (by rw [hadj_len]; exact hsrc_idx_lt)]
    sep_step -- v := mem[pSub + b]
    subst v
    sep_step from (d.srcV, d.sub[b]'hb_lt) -- ib := idxOfP(...)
    subst ib
    sep_step -- e := mem[pSrcAdj + ia * strideSrc + ib]
    rw [he_eq] at he; subst he
    sep_step -- if e == 1
    · sep_step -- flatten (call ;; store) ;; (b := b + 1)
      sep_step from (d.dstV, d.sub[b]'hb_lt) -- db := idxOfP(...)
      subst db
      have hlen_cur : (encodeBoolMat d.dstV.length
          (orSubAdjRowRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 d.a b)).length =
          d.dstV.length * d.dstV.length := encodeBoolMat_length _ _
      sep_step -- mem[pDstR + da * kDst + db] := 1
      have hmat_eq : (encodeBoolMat d.dstV.length
            (orSubAdjRowRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 d.a b)).set
          (d.dstV.idxOf (d.sub[d.a]'ha_lt) * d.dstV.length + d.dstV.idxOf (d.sub[b]'hb_lt)) 1 =
          encodeBoolMat d.dstV.length
            (orSubAdjRowRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 d.a (b + 1)) := by
        conv_lhs => rw [show (1 : ℕ) = if true then 1 else 0 from rfl, encodeBoolMat_set hda_lt hdb_lt]
        apply encodeBoolMat_congr; intro i _ j _
        unfold orSubAdjRowRel
        by_cases hij : i = d.dstV.idxOf (d.sub[d.a]'ha_lt) ∧ j = d.dstV.idxOf (d.sub[b]'hb_lt)
        · rw [if_pos hij]
          have hex : ∃ b' < b + 1, i = d.dstV.idxOf (d.sub.getD d.a 0) ∧ j = d.dstV.idxOf (d.sub.getD b' 0) ∧
              d.srcAdj.getD (d.srcV.idxOf (d.sub.getD d.a 0) * d.strideSrc + d.srcV.idxOf (d.sub.getD b' 0)) 0 = 1 :=
            ⟨b, Nat.lt_succ_self b, by rw [← hu_get]; exact hij.1, by rw [← hv_get]; exact hij.2, hcond_1⟩
          rw [decide_eq_true hex, Bool.or_true]
        · rw [if_neg hij]
          have hiff : (∃ b' < b, i = d.dstV.idxOf (d.sub.getD d.a 0) ∧ j = d.dstV.idxOf (d.sub.getD b' 0) ∧
                d.srcAdj.getD (d.srcV.idxOf (d.sub.getD d.a 0) * d.strideSrc + d.srcV.idxOf (d.sub.getD b' 0)) 0 = 1) ↔
              (∃ b' < b + 1, i = d.dstV.idxOf (d.sub.getD d.a 0) ∧ j = d.dstV.idxOf (d.sub.getD b' 0) ∧
                d.srcAdj.getD (d.srcV.idxOf (d.sub.getD d.a 0) * d.strideSrc + d.srcV.idxOf (d.sub.getD b' 0)) 0 = 1) := by
            constructor
            · rintro ⟨b', hb', h1, h2, h3⟩; exact ⟨b', by wr_omega, h1, h2, h3⟩
            · rintro ⟨b', hb', h1, h2, h3⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb') with hlt | rfl
              · exact ⟨b', hlt, h1, h2, h3⟩
              · exfalso; apply hij; rw [hu_get, hv_get]; exact ⟨h1, h2⟩
          apply congrArg (d.R0 i j || ·)
          exact decide_eq_decide.mpr hiff
      rw [hmat_eq]
      have hstep_ge : Kidx * (d.srcV.length + 1) + Kidx * (d.dstV.length + 1) + 60 ≤ stepC := by
        have hmul : Kidx * (d.srcV.length + 1) + Kidx * (d.dstV.length + 1) =
            Kidx * (d.srcV.length + d.dstV.length + 2) := by ring
        dsimp only [stepC]; wr_omega
      sep_step -- b := b + 1
    · have hmat_eq : encodeBoolMat d.dstV.length
            (orSubAdjRowRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 d.a b) =
          encodeBoolMat d.dstV.length
            (orSubAdjRowRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 d.a (b + 1)) := by
        apply encodeBoolMat_congr; intro i _ j _
        unfold orSubAdjRowRel
        have hiff : (∃ b' < b, i = d.dstV.idxOf (d.sub.getD d.a 0) ∧ j = d.dstV.idxOf (d.sub.getD b' 0) ∧
              d.srcAdj.getD (d.srcV.idxOf (d.sub.getD d.a 0) * d.strideSrc + d.srcV.idxOf (d.sub.getD b' 0)) 0 = 1) ↔
            (∃ b' < b + 1, i = d.dstV.idxOf (d.sub.getD d.a 0) ∧ j = d.dstV.idxOf (d.sub.getD b' 0) ∧
              d.srcAdj.getD (d.srcV.idxOf (d.sub.getD d.a 0) * d.strideSrc + d.srcV.idxOf (d.sub.getD b' 0)) 0 = 1) := by
          constructor
          · rintro ⟨b', hb', h1, h2, h3⟩; exact ⟨b', by wr_omega, h1, h2, h3⟩
          · rintro ⟨b', hb', h1, h2, h3⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb') with hlt | rfl
            · exact ⟨b', hlt, h1, h2, h3⟩
            · exact absurd h3 hcond_1
        apply congrArg (d.R0 i j || ·)
        exact decide_eq_decide.mpr hiff
      have hstep_ge : Kidx * (d.srcV.length + 1) + 40 ≤ stepC := by
        have hle : Kidx * (d.srcV.length + 1) ≤ Kidx * (d.srcV.length + d.dstV.length + 2) :=
          Nat.mul_le_mul_left Kidx (by wr_omega)
        dsimp only [stepC]; wr_omega
      have hstep_split : ((d.sub.length : ℤ) - (b : ℤ)) * (stepC : ℤ) =
          ((d.sub.length : ℤ) - ((b + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
      sep_step -- skip
      rw [hmat_eq]
      sep_step -- b := b + 1
  · have hbeq : b = d.sub.length := by wr_omega
    subst hbeq
    sep_step -- return 0
  · have hspec : (d.sub.length + 1) * (Kidx * (d.srcV.length + d.dstV.length + 2) + 80) + 40 =
        d.sub.length * stepC + stepC + 40 := by dsimp only [stepC]; ring
    have hge : Kidx * (d.srcV.length + 1) + Kidx * (d.dstV.length + 1) + 60 ≤ stepC := by
      have hmul : Kidx * (d.srcV.length + 1) + Kidx * (d.dstV.length + 1) =
          Kidx * (d.srcV.length + d.dstV.length + 2) := by ring
      dsimp only [stepC]; wr_omega
    rw [hspec]; simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]; wr_omega

structure RefOrSubIn where
  sub : List ℕ
  srcV : List ℕ
  srcAdj : List ℕ
  strideSrc : ℕ
  dstV : List ℕ
  R0 : ℕ → ℕ → Bool

def refOrSubAdjSpec (ws : ℕ) : Spec RefOrSubIn where
  pre := fun d args =>
    ⨆ (pSub : ℕ) (pSrcV : ℕ) (pSrcAdj : ℕ) (pDstV : ℕ) (pDstR : ℕ),
      ⌜args = [pSub, d.sub.length, pSrcV, d.srcV.length, pSrcAdj, d.strideSrc, pDstV, d.dstV.length, pDstR] ∧
        d.srcV.length ≤ d.strideSrc ∧ d.srcAdj.length = d.strideSrc * d.strideSrc ∧
        (∀ x ∈ d.sub, x ∈ d.srcV ∧ x ∈ d.dstV) ∧
        d.sub.length + d.strideSrc * d.strideSrc + d.dstV.length * d.dstV.length + 32 < 2 ^ ws⌝ *
      Assn.list pSub d.sub * Assn.list pSrcV d.srcV * Assn.list pSrcAdj d.srcAdj *
      Assn.list pDstV d.dstV * Assn.list pDstR (encodeBoolMat d.dstV.length d.R0)
  post := fun d args r =>
    ⨆ (pSub : ℕ) (pSrcV : ℕ) (pSrcAdj : ℕ) (pDstV : ℕ) (pDstR : ℕ),
      ⌜args = [pSub, d.sub.length, pSrcV, d.srcV.length, pSrcAdj, d.strideSrc, pDstV, d.dstV.length, pDstR] ∧ r = 0⌝ *
      Assn.list pSub d.sub * Assn.list pSrcV d.srcV * Assn.list pSrcAdj d.srcAdj *
      Assn.list pDstV d.dstV *
      Assn.list pDstR (encodeBoolMat d.dstV.length
        (orSubAdjRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 d.sub.length))

theorem refOrSubAdj_meets {ws : ℕ} {prog : Program} {f rowP : ℕ} {Krow : ℕ}
    (hf : prog.procs[f]? = some (refOrSubAdj rowP))
    (hrow : Meets ws prog rowP ((refOrSubAdjRowSpec ws).withCost fun d _ =>
      Krow * ((d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1)))) :
    Meets ws prog f ((refOrSubAdjSpec ws).withCost fun d _ =>
      d.sub.length * (Krow * ((d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1)) + 45) + 35) := by
  sep_enter d with hsrc_le hadj_len hsub_mem hws
  sep_words
  wr_set stepC := Krow * ((d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1)) + 45 with hsc_def
  sep_step -- a := 0
  sep_apply (show Assn.list pDstR (encodeBoolMat d.dstV.length d.R0) =
    Assn.list pDstR (encodeBoolMat d.dstV.length
      (orSubAdjRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 0)) from by
    congr 1; apply encodeBoolMat_congr; intro i _ j _; simp [orSubAdjRel])
  sep_while (fun st : ℕ × ℕ =>
    let a := st.1
    (⟨[pSub, d.sub.length, pSrcV, d.srcV.length, pSrcAdj, d.strideSrc, pDstV, d.dstV.length, pDstR, a, st.2],
      a ≤ d.sub.length,
      (d.sub.length - a) * stepC + 12,
      [Assn.list pSub d.sub, Assn.list pSrcV d.srcV, Assn.list pSrcAdj d.srcAdj,
       Assn.list pDstV d.dstV,
       Assn.list pDstR (encodeBoolMat d.dstV.length
         (orSubAdjRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 a))]⟩ : SInv))
    (fun st => d.sub.length - st.1)
    from (0, 0) with ⟨a, r0⟩
  · have ha_lt : a < d.sub.length := by wr_omega
    have hstep_split : ((d.sub.length : ℤ) - (a : ℤ)) * (stepC : ℤ) =
        ((d.sub.length : ℤ) - ((a + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step from (⟨d.sub, d.srcV, d.srcAdj, d.strideSrc, d.dstV,
      orSubAdjRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 a, a⟩ : RefOrSubRowIn)
    have hrel_eq : encodeBoolMat d.dstV.length
        (orSubAdjRowRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc
          (orSubAdjRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 a) a d.sub.length) =
        encodeBoolMat d.dstV.length
          (orSubAdjRel d.sub d.srcV d.srcAdj d.dstV d.strideSrc d.R0 (a + 1)) := by
      apply encodeBoolMat_congr; intro i _ j _
      unfold orSubAdjRowRel orSubAdjRel
      rw [Bool.or_assoc]
      apply congrArg (d.R0 i j || ·)
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨a', ha', b, hb, h1, h2, h3⟩ | ⟨b, hb, h1, h2, h3⟩)
        · exact ⟨a', by wr_omega, b, hb, h1, h2, h3⟩
        · exact ⟨a, Nat.lt_succ_self a, b, hb, h1, h2, h3⟩
      · rintro ⟨a', ha', b, hb, h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha') with hlt | rfl
        · exact Or.inl ⟨a', hlt, b, hb, h1, h2, h3⟩
        · exact Or.inr ⟨b, hb, h1, h2, h3⟩
    rw [hrel_eq]
    sep_step -- a := a + 1
  · have haeq : a = d.sub.length := by wr_omega
    subst haeq
    sep_step -- return 0

/-- Deterministic Word-RAM module for lazy Step 2 profile matrix helpers. -/
def refineDfsHelpMod : WordRAM.Module String :=
  ⟨[("refCopyStrideRow", fun _ => refCopyStrideRow),
    ("refCopyStrideMat", fun i => refCopyStrideMat (i "refCopyStrideRow")),
    ("refOrSubAdjRow", fun i => refOrSubAdjRow (i "clIdxOf")),
    ("refOrSubAdj", fun i => refOrSubAdj (i "refOrSubAdjRow"))]⟩

theorem refineDfsHelpMod_noRand : refineDfsHelpMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [refineDfsHelpMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h <;> cases h <;>
    simp [refCopyStrideRow, refCopyStrideMat, refOrSubAdjRow, refOrSubAdj, Stmt.NoRand]

end RefOrSubAdj

end MinorDecomp.Dyn
