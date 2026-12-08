module

public import MinorDecomp.Dyn.WramClosureCore
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Word-RAM Torso & Online Insertion Module `clTorsoMod`

This file implements and verifies the deterministic Word-RAM primitives that compute
`torsoFinGraph (combinedSimpleGraph H_y H_z B J) (Y ∪ Z ∪ B) A` via restricted Floyd–Warshall
(`fwRel`, `torso_adj_iff_fwRel`) and perform online `FixBndIso X` + `candLe X` deduplication
(`clInsertModel`, `clStateRep_clInsertModel`) for the closure automaton `R_{c,ℓ}`
(`[Dyn2023, App. A.2, Lemma A.4]`):

* `clAddGraphRow`, `clAddGraphAdj`, `clFillCombAdj`: constructs the `N × N` adjacency matrix of
  `combinedSimpleGraph H_y H_z B J` on `vList = (Y ∪ Z ∪ B).sort (· ≤ ·)`.
* `clFwRelaxRow`, `clFwRelaxStep`, `clFwAll`: restricted Floyd–Warshall computing `fwRel` for
  `w = 0, …, N - 1`, skipping vertices in `A` (`O(N^3 + N * kA + 1)`).
* `clExtractRow`, `clExtractTorso`: extracts `encodeClEntry c ell (depth, torsoFinGraph ...)`
  (`O(kA^2 * (N + 1) + M^2 + 1)`).
* `clCandInsert`: online `clInsertModel` insertion into the flat state buffer
  (`O(len * (clFixBndIsoCost c ell lx + M * (lx + 1) + E) + E + 1)`).
* Composed deterministic module `clTorsoMod` (`clTorsoMod_noRand`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ### Flat Boolean Matrix Helpers -/

/-- Row-major `N × N` 0/1 encoding of a boolean relation `R : ℕ → ℕ → Bool`. -/
def encodeBoolMat (N : ℕ) (R : ℕ → ℕ → Bool) : List ℕ :=
  (List.range (N * N)).map fun idx => if R (idx / N) (idx % N) then 1 else 0

lemma encodeBoolMat_length (N : ℕ) (R : ℕ → ℕ → Bool) :
    (encodeBoolMat N R).length = N * N := by
  simp [encodeBoolMat]

lemma encodeBoolMat_getElem {N i j : ℕ} (hi : i < N) (hj : j < N) (R : ℕ → ℕ → Bool) :
    (encodeBoolMat N R)[i * N + j]'(by rw [encodeBoolMat_length]; wr_nlinarith) =
      if R i j then 1 else 0 := by
  simp only [encodeBoolMat, List.getElem_map, List.getElem_range]
  have hdiv : (i * N + j) / N = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * N + j) % N = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]

lemma encodeBoolMat_set {N i j : ℕ} (hi : i < N) (hj : j < N) (R : ℕ → ℕ → Bool) (b : Bool) :
    (encodeBoolMat N R).set (i * N + j) (if b then 1 else 0) =
      encodeBoolMat N (fun x y => if x = i ∧ y = j then b else R x y) := by
  apply List.ext_getElem
  · simp [encodeBoolMat_length]
  · intro idx h1 h2
    have hidx : idx < N * N := by simpa [encodeBoolMat_length] using h2
    have hq : idx / N < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
    have hr : idx % N < N := Nat.mod_lt _ (by wr_omega)
    by_cases heq : idx = i * N + j
    · subst heq
      rw [List.getElem_set_self h1, encodeBoolMat_getElem hi hj]
      simp
    · rw [List.getElem_set_ne (Ne.symm heq) h1]
      have hne_pair : ¬ (idx / N = i ∧ idx % N = j) := by
        rintro ⟨hq', hr'⟩
        have hdm := Nat.div_add_mod idx N
        rw [hq', hr', Nat.mul_comm] at hdm
        exact heq hdm.symm
      simp only [encodeBoolMat, List.getElem_map, List.getElem_range, hne_pair, ↓reduceIte]

lemma encodeBoolMat_false (N : ℕ) :
    encodeBoolMat N (fun _ _ => false) = List.replicate (N * N) 0 := by
  apply List.ext_getElem
  · simp [encodeBoolMat_length]
  · intro idx h1 h2
    simp [encodeBoolMat]

private lemma mul_add_lt_mul {a b N : ℕ} (ha : a < N) (hb : b < N) : a * N + b < N * N := by
  have : a * N + N ≤ N * N := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N ha
  wr_omega

lemma encodeBoolMat_congr {N : ℕ} {R1 R2 : ℕ → ℕ → Bool}
    (h : ∀ i < N, ∀ j < N, R1 i j = R2 i j) :
    encodeBoolMat N R1 = encodeBoolMat N R2 := by
  apply List.ext_getElem
  · simp [encodeBoolMat_length]
  · intro idx h1 h2
    have hidx : idx < N * N := by simpa [encodeBoolMat_length] using h1
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | h
      · simp at hidx
      · exact h
    have hq : idx / N < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
    have hr : idx % N < N := Nat.mod_lt _ hN
    simp only [encodeBoolMat, List.getElem_map, List.getElem_range, h _ hq _ hr]

lemma encodeClAdj_eq_encodeBoolMat {M : ℕ} {H : FinGraph} (hcard : H.verts.card ≤ M) :
    encodeClAdj M H = encodeBoolMat M (fun i j =>
      decide (i < H.verts.card ∧ j < H.verts.card ∧
        H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·)).getD i 0) ((H.verts.sort (· ≤ ·)).getD j 0))) := by
  apply List.ext_getElem
  · simp [encodeClAdj_length, encodeBoolMat_length]
  · intro idx h1 h2
    have hidx : idx < M * M := by simpa [encodeClAdj_length] using h1
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with rfl | h
      · simp at hidx
      · exact h
    have hi : idx / M < M := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
    have hj : idx % M < M := Nat.mod_lt _ hM
    have hdm : idx / M * M + idx % M = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx M
    have h1' : (encodeClAdj M H)[idx]'h1 = (encodeClAdj M H).getD (idx / M * M + idx % M) 0 := by
      rw [hdm, List.getD_eq_getElem _ 0 h1]
    rw [h1']
    simp only [encodeBoolMat, List.getElem_map, List.getElem_range]
    by_cases hlt : idx / M < H.verts.card ∧ idx % M < H.verts.card
    · rw [encodeClAdj_getD_lt hcard hlt.1 hlt.2]
      simp [hlt.1, hlt.2]
    · have hzero : (encodeClAdj M H).getD (idx / M * M + idx % M) 0 = 0 := by
        unfold encodeClAdj
        rw [List.getD_eq_getElem _ 0 (by simp; exact mul_add_lt_mul hi hj)]
        simp only [List.getElem_map, List.getElem_range]
        have hdiv : (idx / M * M + idx % M) / M = idx / M := by rw [hdm]
        have hmod : (idx / M * M + idx % M) % M = idx % M := by rw [hdm]
        rw [hdiv, hmod]
        rcases not_and_or.mp hlt with hge | hge
        · have hnone : (H.verts.sort (· ≤ ·))[idx / M]? = none :=
            List.getElem?_eq_none (by rw [Finset.length_sort]; wr_omega)
          rw [hnone]
        · have hnone : (H.verts.sort (· ≤ ·))[idx % M]? = none :=
            List.getElem?_eq_none (by rw [Finset.length_sort]; wr_omega)
          rw [hnone]
          cases (H.verts.sort (· ≤ ·))[idx / M]? <;> rfl
      rw [hzero]
      have hnot3 : ¬ (idx / M < H.verts.card ∧ idx % M < H.verts.card ∧
          H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·)).getD (idx / M) 0)
            ((H.verts.sort (· ≤ ·)).getD (idx % M) 0)) := fun ⟨a, b, _⟩ => hlt ⟨a, b⟩
      simp only [hnot3, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Pure relation after adding edges of `H` from row `a` for columns `< b`. -/
noncomputable def addGraphRowRel (H : FinGraph) (vList : List ℕ) (R0 : ℕ → ℕ → Bool)
    (a b : ℕ) (i j : ℕ) : Bool :=
  R0 i j || decide (∃ c < b,
    i = vList.idxOf ((H.verts.sort (· ≤ ·)).getD a 0) ∧
    j = vList.idxOf ((H.verts.sort (· ≤ ·)).getD c 0) ∧
    H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·)).getD a 0) ((H.verts.sort (· ≤ ·)).getD c 0))

/-- Pure relation after adding edges of `H` from rows `< a`. -/
noncomputable def addGraphAdjRel (H : FinGraph) (vList : List ℕ) (R0 : ℕ → ℕ → Bool)
    (a : ℕ) (i j : ℕ) : Bool :=
  R0 i j || decide (∃ r < a, ∃ c < H.verts.card,
    i = vList.idxOf ((H.verts.sort (· ≤ ·)).getD r 0) ∧
    j = vList.idxOf ((H.verts.sort (· ≤ ·)).getD c 0) ∧
    H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·)).getD r 0) ((H.verts.sort (· ≤ ·)).getD c 0))

lemma addGraphAdjRel_full_iff {H : FinGraph} {vList : List ℕ} (hnd : vList.Nodup)
    (hsub : H.verts ⊆ vList.toFinset) (R0 : ℕ → ℕ → Bool)
    {i j : ℕ} (hi : i < vList.length) (hj : j < vList.length) :
    addGraphAdjRel H vList R0 H.verts.card i j =
      (R0 i j || decide (H.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) := by
  unfold addGraphAdjRel
  congr 1
  rw [decide_eq_decide]
  constructor
  · rintro ⟨r, hr, c, hc, rfl, rfl, hadj⟩
    have hsr : (H.verts.sort (· ≤ ·)).getD r 0 ∈ H.verts := by
      rw [List.getD_eq_getElem _ 0 (by rw [Finset.length_sort]; exact hr)]
      exact (Finset.mem_sort _).mp (List.getElem_mem _)
    have hsc : (H.verts.sort (· ≤ ·)).getD c 0 ∈ H.verts := by
      rw [List.getD_eq_getElem _ 0 (by rw [Finset.length_sort]; exact hc)]
      exact (Finset.mem_sort _).mp (List.getElem_mem _)
    have hmr : (H.verts.sort (· ≤ ·)).getD r 0 ∈ vList := List.mem_toFinset.mp (hsub hsr)
    have hmc : (H.verts.sort (· ≤ ·)).getD c 0 ∈ vList := List.mem_toFinset.mp (hsub hsc)
    have hgr : vList.getD (vList.idxOf ((H.verts.sort (· ≤ ·)).getD r 0)) 0 = (H.verts.sort (· ≤ ·)).getD r 0 := by
      rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hmr), List.getElem_idxOf]
    have hgc : vList.getD (vList.idxOf ((H.verts.sort (· ≤ ·)).getD c 0)) 0 = (H.verts.sort (· ≤ ·)).getD c 0 := by
      rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hmc), List.getElem_idxOf]
    rwa [hgr, hgc]
  · intro hadj
    have hvi : vList.getD i 0 ∈ H.verts := hadj.2.1
    have hvj : vList.getD j 0 ∈ H.verts := hadj.2.2.1
    have hmi : vList.getD i 0 ∈ H.verts.sort (· ≤ ·) := (Finset.mem_sort _).mpr hvi
    have hmj : vList.getD j 0 ∈ H.verts.sort (· ≤ ·) := (Finset.mem_sort _).mpr hvj
    let r := (H.verts.sort (· ≤ ·)).idxOf (vList.getD i 0)
    let c := (H.verts.sort (· ≤ ·)).idxOf (vList.getD j 0)
    have hr : r < H.verts.card := by
      have := List.idxOf_lt_length_iff.mpr hmi; rwa [Finset.length_sort] at this
    have hc : c < H.verts.card := by
      have := List.idxOf_lt_length_iff.mpr hmj; rwa [Finset.length_sort] at this
    have hgr : (H.verts.sort (· ≤ ·)).getD r 0 = vList.getD i 0 := by
      rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hmi), List.getElem_idxOf]
    have hgc : (H.verts.sort (· ≤ ·)).getD c 0 = vList.getD j 0 := by
      rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hmj), List.getElem_idxOf]
    have hi_idx : i = vList.idxOf (vList.getD i 0) := by
      rw [List.getD_eq_getElem _ 0 hi]; exact (List.Nodup.idxOf_getElem hnd i hi).symm
    have hj_idx : j = vList.idxOf (vList.getD j 0) := by
      rw [List.getD_eq_getElem _ 0 hj]; exact (List.Nodup.idxOf_getElem hnd j hj).symm
    exact ⟨r, hr, c, hc, by rw [hgr, ← hi_idx], by rw [hgc, ← hj_idx], by rwa [hgr, hgc]⟩

/-- One Floyd–Warshall relaxation step of `R` through intermediate vertex `w`. -/
def fwRelaxOne (R : ℕ → ℕ → Bool) (w : ℕ) (i j : ℕ) : Bool :=
  R i j || (R i w && R w j)

/-- Partial row relaxation of `R` through `w` for columns `< b` on row `i`. -/
def fwRelaxRowPartial (R : ℕ → ℕ → Bool) (w i b : ℕ) (x y : ℕ) : Bool :=
  if x = i ∧ y < b then R i y || (R i w && R w y) else R x y

/-- Partial step relaxation of `R` through `w` for rows `< r`. -/
def fwRelaxStepPartial (R : ℕ → ℕ → Bool) (w r : ℕ) (x y : ℕ) : Bool :=
  if x < r then R x y || (R x w && R w y) else R x y

lemma fwRelaxRowPartial_skip {R : ℕ → ℕ → Bool} {w i j : ℕ}
    (h : (R i w && R w j) = false) :
    fwRelaxRowPartial R w i (j + 1) = fwRelaxRowPartial R w i j := by
  funext x y
  unfold fwRelaxRowPartial
  by_cases hx : x = i
  · subst hx
    by_cases hy : y = j
    · subst hy; simp [h]
    · by_cases hlt : y < j
      · have hlt' : y < j + 1 := by wr_omega
        simp only [true_and, hlt, hlt', ↓reduceIte]
      · have hnot' : ¬ y < j + 1 := by wr_omega
        simp only [true_and, hlt, hnot', ↓reduceIte]
  · simp only [hx, false_and, ↓reduceIte]

lemma fwRel_succ_eq {G : SimpleGraph ℕ} {vList : List ℕ} {A : Finset ℕ} {w : ℕ} :
    fwRel G vList A (w + 1) =
      if vList.getD w 0 ∈ A then fwRel G vList A w
      else fwRelaxOne (fwRel G vList A w) w := by
  funext i j
  simp only [fwRel]
  split_ifs <;> rfl

section ClTorsoProcs

private lemma idxOf_eq_length_iff_not_mem_ct {xs : List ℕ} {x : ℕ} :
    xs.idxOf x = xs.length ↔ x ∉ xs := by
  constructor
  · intro heq hmem; have := List.idxOf_lt_length_iff.mpr hmem; wr_omega
  · intro hnot
    have hle := List.idxOf_le_length (l := xs) (a := x)
    have hnotlt : ¬ xs.idxOf x < xs.length := fun h => hnot (List.idxOf_lt_length_iff.mp h)
    wr_omega

/-! ### 1. `clAddGraphRow`, `clAddGraphAdj`, `clFillCombAdj` -/

/-- Adds all edges of row `a` of `H` (flat vertices `pv` of length `k`, `M × M` matrix `padj`)
into the `N × N` matrix `pR` indexed by `vList` at `pV` (`O(k * (N + 1) + 1)`). -/
wram_def clAddGraphRow (idxOfP : ℕ) (pv, k, padj, M, pV, N, pR, a) {
  ua := mem[pv + a]
  ia := idxOfP(pV, N, ua)
  rowAdj := padj + a * M
  rowR := pR + ia * N
  b := 0
  while b < k {
    e := mem[rowAdj + b]
    if e == 1 {
      ub := mem[pv + b]
      ib := idxOfP(pV, N, ub)
      mem[rowR + ib] := 1
    }
    b := b + 1
  }
  return 0
}

noncomputable def clAddGraphRowSpec (ws : ℕ) :
    Spec (FinGraph × ℕ × List ℕ × (ℕ → ℕ → Bool) × ℕ) where
  pre := fun (H, M, vList, R0, a) args =>
    ⨆ (pv : ℕ) (padj : ℕ) (pV : ℕ) (pR : ℕ),
      ⌜args = [pv, H.verts.card, padj, M, pV, vList.length, pR, a] ∧
        H.verts.card ≤ M ∧ H.verts ⊆ vList.toFinset ∧ a < H.verts.card ∧
        M * M + vList.length * vList.length + 32 < 2 ^ ws⌝ *
      Assn.list pv (H.verts.sort (· ≤ ·)) *
      Assn.list padj (encodeClAdj M H) *
      Assn.list pV vList *
      Assn.list pR (encodeBoolMat vList.length R0)
  post := fun (H, M, vList, R0, a) args r =>
    ⨆ (pv : ℕ) (padj : ℕ) (pV : ℕ) (pR : ℕ),
      ⌜args = [pv, H.verts.card, padj, M, pV, vList.length, pR, a] ∧ r = 0⌝ *
      Assn.list pv (H.verts.sort (· ≤ ·)) *
      Assn.list padj (encodeClAdj M H) *
      Assn.list pV vList *
      Assn.list pR (encodeBoolMat vList.length (addGraphRowRel H vList R0 a H.verts.card))

private irreducible_def ClAddGraphRowInv (H : FinGraph) (vList : List ℕ) (R0 : ℕ → ℕ → Bool)
    (a b : ℕ) (R : ℕ → ℕ → Bool) : Prop :=
  b ≤ H.verts.card ∧ ∀ i < vList.length, ∀ j < vList.length, R i j = addGraphRowRel H vList R0 a b i j

theorem clAddGraphRow_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ} {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (clAddGraphRow idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => Tidx as.length)) :
    Meets ws prog f ((clAddGraphRowSpec ws).withCost fun (H, _, vList, _, _) _ =>
      (H.verts.card + 1) * (Tidx vList.length + 75) + 60) := by
  sep_enter ⟨H, M, vList, R0, a⟩ with hcard hsub ha hws
  sep_words
  have hM_pos : 0 < M := by wr_omega
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hN_le_N2 : vList.length ≤ vList.length * vList.length := Nat.le_mul_self _
  have hlen_v : (H.verts.sort (· ≤ ·)).length = H.verts.card := Finset.length_sort _
  have ha_v : a < (H.verts.sort (· ≤ ·)).length := by wr_omega
  have hpv_end : pv + H.verts.card ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); rwa [hlen_v] at this
  have hadj_end : padj + M * M ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [encodeClAdj_length]; exact Nat.mul_pos hM_pos hM_pos))
    rwa [encodeClAdj_length] at this
  have hmem_ua : (H.verts.sort (· ≤ ·))[a]'ha_v ∈ vList :=
    List.mem_toFinset.mp (hsub ((Finset.mem_sort _).mp (List.getElem_mem ha_v)))
  have hia_lt : vList.idxOf ((H.verts.sort (· ≤ ·))[a]'ha_v) < vList.length :=
    List.idxOf_lt_length_iff.mpr hmem_ua
  have hN_pos : 0 < vList.length := by wr_omega
  have hpR_end : pR + vList.length * vList.length ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [encodeBoolMat_length]; exact Nat.mul_pos hN_pos hN_pos))
    rwa [encodeBoolMat_length] at this
  have hN_ws : vList.length + 2 < 2 ^ ws := by wr_omega
  have haM_lt : a * M < M * M := Nat.mul_lt_mul_of_pos_right (by wr_omega) hM_pos
  have hiaN_lt : vList.idxOf ((H.verts.sort (· ≤ ·))[a]'ha_v) * vList.length < vList.length * vList.length :=
    Nat.mul_lt_mul_of_pos_right hia_lt hN_pos
  have hrowAdj_ws : padj + a * M < 2 ^ ws := by wr_omega
  have hrowR_ws : pR + vList.idxOf ((H.verts.sort (· ≤ ·))[a]'ha_v) * vList.length < 2 ^ ws := by wr_omega
  sep_step -- ua := mem[pv + a]
  subst ua
  sep_step from (vList, (H.verts.sort (· ≤ ·))[a]'ha_v) -- ia := idxOfP(pV, N, ua)
  subst ia
  sep_step -- rowAdj := padj + a * M
  sep_step -- rowR := pR + ia * N
  sep_step -- b := 0
  generalize hsc_def : Tidx vList.length + 75 = stepC
  wr_set ia0 := vList.idxOf ((H.verts.sort (· ≤ ·))[a]'ha_v)
  have hua_getD : (H.verts.sort (· ≤ ·))[a]'ha_v = (H.verts.sort (· ≤ ·)).getD a 0 :=
    (List.getD_eq_getElem _ 0 ha_v).symm
  sep_while (fun st : ℕ × (ℕ → ℕ → Bool) × ℕ × ℕ × ℕ =>
    (⟨[pv, H.verts.card, padj, M, pV, vList.length, pR, a,
        (H.verts.sort (· ≤ ·))[a]'ha_v, ia0, padj + a * M, pR + ia0 * vList.length,
        st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      ClAddGraphRowInv H vList R0 a st.1 st.2.1,
      (H.verts.card - st.1) * stepC + 12,
      [Assn.list pv (H.verts.sort (· ≤ ·)), Assn.list padj (encodeClAdj M H),
       Assn.list pV vList, Assn.list pR (encodeBoolMat vList.length st.2.1)]⟩ : SInv))
    (fun st => H.verts.card - st.1)
    from (0, R0, 0, 0, 0)
    with ⟨b, R, e0, ub0, ib0⟩
  · rw [ClAddGraphRowInv_def] at hinv
    rcases hinv with ⟨hb_le, hR_eq⟩
    have hb_lt : b < H.verts.card := by wr_omega
    have hb_v : b < (H.verts.sort (· ≤ ·)).length := by wr_omega
    have hb1_ws : b + 1 < 2 ^ ws := by wr_omega
    have hidx_adj : a * M + b < M * M := mul_add_lt_mul (by wr_omega) (by wr_omega)
    have hidx_adj_len : a * M + b < (encodeClAdj M H).length := by rw [encodeClAdj_length]; exact hidx_adj
    have hrowAdj_b : padj + a * M + b < 2 ^ ws := by wr_omega
    have he_val : (encodeClAdj M H)[a * M + b]'hidx_adj_len =
        if H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·)).getD a 0) ((H.verts.sort (· ≤ ·)).getD b 0)
        then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 hidx_adj_len, encodeClAdj_getD_lt hcard ha hb_lt]
    have hsc_eq : (stepC : ℤ) = Tidx vList.length + 75 := by rw [← hsc_def]; push_cast; ring
    have hmul_b : ((H.verts.card : ℤ) - (b : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((H.verts.card : ℤ) - ((b : ℤ) + 1)) * (stepC : ℤ) := by ring
    sep_step -- e := mem[rowAdj + b]
    try subst e
    sep_step -- if e == 1
    · have hadj_ab : H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·)).getD a 0) ((H.verts.sort (· ≤ ·)).getD b 0) := by
        rw [he_val] at hcond_1
        by_contra hnot; simp only [hnot, ↓reduceIte] at hcond_1; wr_omega
      have hmem_ub : (H.verts.sort (· ≤ ·))[b]'hb_v ∈ vList :=
        List.mem_toFinset.mp (hsub ((Finset.mem_sort _).mp (List.getElem_mem hb_v)))
      have hib_lt : vList.idxOf ((H.verts.sort (· ≤ ·))[b]'hb_v) < vList.length :=
        List.idxOf_lt_length_iff.mpr hmem_ub
      have hub_getD : (H.verts.sort (· ≤ ·))[b]'hb_v = (H.verts.sort (· ≤ ·)).getD b 0 :=
        (List.getD_eq_getElem _ 0 hb_v).symm
      have hpv_b : pv + b < 2 ^ ws := by wr_omega
      have hidxR_lt : ia0 * vList.length + vList.idxOf ((H.verts.sort (· ≤ ·))[b]'hb_v) < vList.length * vList.length :=
        mul_add_lt_mul hia_lt hib_lt
      have hidxR_len : ia0 * vList.length + vList.idxOf ((H.verts.sort (· ≤ ·))[b]'hb_v) <
          (encodeBoolMat vList.length R).length := by rw [encodeBoolMat_length]; exact hidxR_lt
      have hrowR_ib : pR + ia0 * vList.length + vList.idxOf ((H.verts.sort (· ≤ ·))[b]'hb_v) < 2 ^ ws := by wr_omega
      sep_step -- seq_assoc
      sep_step -- ub := mem[pv + b]
      try subst ub
      sep_step -- seq_assoc
      sep_step from (vList, (H.verts.sort (· ≤ ·))[b]'hb_v) -- ib := idxOfP(pV, N, ub)
      try subst ib
      sep_step -- mem[rowR + ib] := 1
      let R' := fun x y => if x = ia0 ∧ y = vList.idxOf ((H.verts.sort (· ≤ ·))[b]'hb_v) then true else R x y
      have hset_R : (encodeBoolMat vList.length R).set (ia0 * vList.length + vList.idxOf ((H.verts.sort (· ≤ ·))[b]'hb_v)) 1 =
          encodeBoolMat vList.length R' := by
        simpa [R'] using encodeBoolMat_set hia_lt hib_lt R true
      sep_apply (show Assn.list pR ((encodeBoolMat vList.length R).set
          (ia0 * vList.length + vList.idxOf ((H.verts.sort (· ≤ ·))[b]'hb_v)) 1) =
        Assn.list pR (encodeBoolMat vList.length R') from congrArg _ hset_R)
      have hinv' : ClAddGraphRowInv H vList R0 a (b + 1) R' := by
        rw [ClAddGraphRowInv_def]
        refine ⟨by wr_omega, fun i hi j hj => ?_⟩
        dsimp only [R']
        by_cases hpair : i = ia0 ∧ j = vList.idxOf ((H.verts.sort (· ≤ ·))[b]'hb_v)
        · rcases hpair with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          unfold addGraphRowRel
          have hex : ∃ c < b + 1, ia0 = vList.idxOf ((H.verts.sort (· ≤ ·)).getD a 0) ∧
              vList.idxOf ((H.verts.sort (· ≤ ·))[b]'hb_v) = vList.idxOf ((H.verts.sort (· ≤ ·)).getD c 0) ∧
              H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·)).getD a 0) ((H.verts.sort (· ≤ ·)).getD c 0) :=
            ⟨b, by wr_omega, by rw [← hua_getD], by rw [← hub_getD], hadj_ab⟩
          rw [decide_eq_true hex, Bool.or_true]
        · simp only [hpair, ↓reduceIte, hR_eq i hi j hj]
          unfold addGraphRowRel
          congr 1; rw [decide_eq_decide]
          constructor
          · rintro ⟨c, hc, h1, h2, h3⟩; exact ⟨c, by wr_omega, h1, h2, h3⟩
          · rintro ⟨c, hc, h1, h2, h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
            · exact ⟨c, hlt, h1, h2, h3⟩
            · exact absurd ⟨by rw [← hua_getD] at h1; exact h1, by rw [← hub_getD] at h2; exact h2⟩ hpair
      sep_step -- b := b + 1
    · have hnot_adj : ¬ H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·)).getD a 0) ((H.verts.sort (· ≤ ·)).getD b 0) := by
        rw [he_val] at hcond_1
        intro h; simp only [h, ↓reduceIte] at hcond_1; exact hcond_1 rfl
      sep_step -- skip
      have hinv' : ClAddGraphRowInv H vList R0 a (b + 1) R := by
        rw [ClAddGraphRowInv_def]
        refine ⟨by wr_omega, fun i hi j hj => ?_⟩
        rw [hR_eq i hi j hj]
        unfold addGraphRowRel
        congr 1; rw [decide_eq_decide]
        constructor
        · rintro ⟨c, hc, h1, h2, h3⟩; exact ⟨c, by wr_omega, h1, h2, h3⟩
        · rintro ⟨c, hc, h1, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
          · exact ⟨c, hlt, h1, h2, h3⟩
          · exact absurd h3 hnot_adj
      have hTidx_nn : (0 : ℤ) ≤ Tidx vList.length := Nat.cast_nonneg _
      sep_step -- b := b + 1
  · rw [ClAddGraphRowInv_def] at hinv
    rcases hinv with ⟨hb_le, hR_eq⟩
    have hb_eq : b = H.verts.card := by wr_omega
    subst hb_eq
    sep_apply (show Assn.list pR (encodeBoolMat vList.length R) =
      Assn.list pR (encodeBoolMat vList.length (addGraphRowRel H vList R0 a H.verts.card)) from
      congrArg _ (encodeBoolMat_congr hR_eq))
    sep_step -- return 0
  · rw [ClAddGraphRowInv_def]; exact ⟨by wr_omega, fun i _ j _ => by simp [addGraphRowRel]⟩

/-- Adds all edges of `H` (flat vertices `pv` of length `k`, `M × M` matrix `padj`) into the
`N × N` matrix `pR` indexed by `vList` (`O(k * (k + 1) * (N + 1) + 1)`). -/
wram_def clAddGraphAdj (addRowP : ℕ) (pv, k, padj, M, pV, N, pR) {
  a := 0
  while a < k {
    _r := addRowP(pv, k, padj, M, pV, N, pR, a)
    a := a + 1
  }
  return 0
}

noncomputable def clAddGraphAdjSpec (ws : ℕ) :
    Spec (FinGraph × ℕ × List ℕ × (ℕ → ℕ → Bool)) where
  pre := fun (H, M, vList, R0) args =>
    ⨆ (pv : ℕ) (padj : ℕ) (pV : ℕ) (pR : ℕ),
      ⌜args = [pv, H.verts.card, padj, M, pV, vList.length, pR] ∧
        H.verts.card ≤ M ∧ H.verts ⊆ vList.toFinset ∧ vList.Nodup ∧
        M * M + vList.length * vList.length + 32 < 2 ^ ws⌝ *
      Assn.list pv (H.verts.sort (· ≤ ·)) *
      Assn.list padj (encodeClAdj M H) *
      Assn.list pV vList *
      Assn.list pR (encodeBoolMat vList.length R0)
  post := fun (H, M, vList, R0) args r =>
    ⨆ (pv : ℕ) (padj : ℕ) (pV : ℕ) (pR : ℕ),
      ⌜args = [pv, H.verts.card, padj, M, pV, vList.length, pR] ∧ r = 0⌝ *
      Assn.list pv (H.verts.sort (· ≤ ·)) *
      Assn.list padj (encodeClAdj M H) *
      Assn.list pV vList *
      Assn.list pR (encodeBoolMat vList.length (fun i j =>
        R0 i j || decide (H.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))))

private irreducible_def ClAddGraphAdjInv (H : FinGraph) (vList : List ℕ) (R0 : ℕ → ℕ → Bool)
    (a : ℕ) (R : ℕ → ℕ → Bool) : Prop :=
  a ≤ H.verts.card ∧ ∀ i < vList.length, ∀ j < vList.length, R i j = addGraphAdjRel H vList R0 a i j

theorem clAddGraphAdj_meets {ws : ℕ} {prog : Program} {f addRowP : ℕ} {Trow : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clAddGraphAdj addRowP))
    (hrow : Meets ws prog addRowP ((clAddGraphRowSpec ws).withCost fun (H, _, vList, _, _) _ =>
      Trow H.verts.card vList.length)) :
    Meets ws prog f ((clAddGraphAdjSpec ws).withCost fun (H, _, vList, _) _ =>
      H.verts.card * (Trow H.verts.card vList.length + 50) + 35) := by
  sep_enter ⟨H, M, vList, R0⟩ with hcard hsub hnd hws
  sep_words
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  sep_step -- a := 0
  generalize hsc_def : Trow H.verts.card vList.length + 50 = stepC
  sep_while (fun st : ℕ × (ℕ → ℕ → Bool) × ℕ =>
    (⟨[pv, H.verts.card, padj, M, pV, vList.length, pR, st.1, st.2.2],
      ClAddGraphAdjInv H vList R0 st.1 st.2.1,
      (H.verts.card - st.1) * stepC + 12,
      [Assn.list pv (H.verts.sort (· ≤ ·)), Assn.list padj (encodeClAdj M H),
       Assn.list pV vList, Assn.list pR (encodeBoolMat vList.length st.2.1)]⟩ : SInv))
    (fun st => H.verts.card - st.1)
    from (0, R0, 0)
    with ⟨a, R, r0⟩
  · rw [ClAddGraphAdjInv_def] at hinv
    rcases hinv with ⟨ha_le, hR_eq⟩
    have ha_lt : a < H.verts.card := by wr_omega
    have ha1_ws : a + 1 < 2 ^ ws := by wr_omega
    have hsc_eq : (stepC : ℤ) = Trow H.verts.card vList.length + 50 := by rw [← hsc_def]; push_cast; ring
    have hmul_a : ((H.verts.card : ℤ) - (a : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((H.verts.card : ℤ) - ((a : ℤ) + 1)) * (stepC : ℤ) := by ring
    sep_step from (H, M, vList, R, a) -- _r := addRowP(...)
    have hinv' : ClAddGraphAdjInv H vList R0 (a + 1) (addGraphRowRel H vList R a H.verts.card) := by
      rw [ClAddGraphAdjInv_def]
      refine ⟨by wr_omega, fun i hi j hj => ?_⟩
      unfold addGraphRowRel addGraphAdjRel
      rw [hR_eq i hi j hj]
      unfold addGraphAdjRel
      rw [Bool.or_assoc]
      congr 1
    sep_step -- a := a + 1
  · rw [ClAddGraphAdjInv_def] at hinv
    rcases hinv with ⟨ha_le, hR_eq⟩
    have ha_eq : a = H.verts.card := by wr_omega
    subst ha_eq
    have hR_final : ∀ i < vList.length, ∀ j < vList.length,
        R i j = (R0 i j || decide (H.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) := by
      intro i hi j hj
      rw [hR_eq i hi j hj, addGraphAdjRel_full_iff hnd hsub R0 hi hj]
    sep_apply (show Assn.list pR (encodeBoolMat vList.length R) =
      Assn.list pR (encodeBoolMat vList.length (fun i j =>
        R0 i j || decide (H.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0)))) from
      congrArg _ (encodeBoolMat_congr hR_final))
    sep_step -- return 0
  · rw [ClAddGraphAdjInv_def]; exact ⟨by wr_omega, fun i _ j _ => by simp [addGraphAdjRel]⟩

/-- Builds the `N × N` adjacency matrix `pR` of `combinedSimpleGraph H_y H_z H_B.verts H_B.edges`
on `vList` (`O(M^2 * (N + 1) + N^2 + 1)`). -/
wram_def clFillCombAdj (fillP addAdjP : ℕ)
    (pvY, kY, padjY, pvZ, kZ, padjZ, pvB, kB, padjB, M, pV, N, pR) {
  nn := N * N
  _r := fillP(pR, nn, 0)
  _r := addAdjP(pvY, kY, padjY, M, pV, N, pR)
  _r := addAdjP(pvZ, kZ, padjZ, M, pV, N, pR)
  _r := addAdjP(pvB, kB, padjB, M, pV, N, pR)
  return 0
}

noncomputable def clFillCombAdjSpec (ws : ℕ) :
    Spec (FinGraph × FinGraph × FinGraph × ℕ × List ℕ) where
  pre := fun (Hy, Hz, HB, M, vList) args =>
    ⨆ (pvY : ℕ) (padjY : ℕ) (pvZ : ℕ) (padjZ : ℕ) (pvB : ℕ) (padjB : ℕ) (pV : ℕ) (pR : ℕ),
      ⌜args = [pvY, Hy.verts.card, padjY, pvZ, Hz.verts.card, padjZ, pvB, HB.verts.card, padjB,
          M, pV, vList.length, pR] ∧
        Hy.verts.card ≤ M ∧ Hz.verts.card ≤ M ∧ HB.verts.card ≤ M ∧
        Hy.verts ⊆ vList.toFinset ∧ Hz.verts ⊆ vList.toFinset ∧ HB.verts ⊆ vList.toFinset ∧
        vList.Nodup ∧ M * M + vList.length * vList.length + 32 < 2 ^ ws⌝ *
      Assn.list pvY (Hy.verts.sort (· ≤ ·)) * Assn.list padjY (encodeClAdj M Hy) *
      Assn.list pvZ (Hz.verts.sort (· ≤ ·)) * Assn.list padjZ (encodeClAdj M Hz) *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) * Assn.list padjB (encodeClAdj M HB) *
      Assn.list pV vList * Assn.block pR (vList.length * vList.length)
  post := fun (Hy, Hz, HB, M, vList) args r =>
    ⨆ (pvY : ℕ) (padjY : ℕ) (pvZ : ℕ) (padjZ : ℕ) (pvB : ℕ) (padjB : ℕ) (pV : ℕ) (pR : ℕ),
      ⌜args = [pvY, Hy.verts.card, padjY, pvZ, Hz.verts.card, padjZ, pvB, HB.verts.card, padjB,
          M, pV, vList.length, pR] ∧ r = 0⌝ *
      Assn.list pvY (Hy.verts.sort (· ≤ ·)) * Assn.list padjY (encodeClAdj M Hy) *
      Assn.list pvZ (Hz.verts.sort (· ≤ ·)) * Assn.list padjZ (encodeClAdj M Hz) *
      Assn.list pvB (HB.verts.sort (· ≤ ·)) * Assn.list padjB (encodeClAdj M HB) *
      Assn.list pV vList *
      Assn.list pR (encodeBoolMat vList.length (fun i j =>
        decide ((combinedSimpleGraph Hy Hz HB.verts HB.edges).Adj (vList.getD i 0) (vList.getD j 0))))

theorem clFillCombAdj_meets {ws : ℕ} {prog : Program} {f fillP addAdjP : ℕ}
    {Tfill : ℕ → ℕ} {Tadj : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clFillCombAdj fillP addAdjP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hadj : Meets ws prog addAdjP ((clAddGraphAdjSpec ws).withCost fun (H, _, vList, _) _ =>
      Tadj H.verts.card vList.length))
    (hadj_mono : ∀ k1 k2 n, k1 ≤ k2 → Tadj k1 n ≤ Tadj k2 n) :
    Meets ws prog f ((clFillCombAdjSpec ws).withCost fun (_, _, _, M, vList) _ =>
      Tfill (vList.length * vList.length) + 3 * Tadj M vList.length + 120) := by
  sep_enter ⟨Hy, Hz, HB, M, vList⟩ with hcY hcZ hcB hsY hsZ hsB hnd hws
  sep_apply (show Assn.block pR (vList.length * vList.length) =
    ⨆ initR : List ℕ, ⌜initR.length = vList.length * vList.length⌝ * Assn.list pR initR from rfl)
  sep_words
  have hnn_ws : vList.length * vList.length < 2 ^ ws := by wr_omega
  sep_step -- nn := N * N
  sep_step -- _r := fillP(pR, nn, 0)
  have hinitR_len : initR.length = vList.length * vList.length := by assumption
  sep_apply (show Assn.list pR (List.replicate initR.length 0) =
    Assn.list pR (encodeBoolMat vList.length (fun _ _ => false)) from by
    rw [hinitR_len, encodeBoolMat_false])
  sep_step from (Hy, M, vList, fun _ _ => false) -- _r := addAdjP(Hy)
  sep_step from (Hz, M, vList, fun i j => false || decide (Hy.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) -- _r := addAdjP(Hz)
  sep_step from (HB, M, vList, fun i j =>
    (false || decide (Hy.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) ||
    decide (Hz.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) -- _r := addAdjP(HB)
  have hcomb_eq : ∀ i < vList.length, ∀ j < vList.length,
      (((false || decide (Hy.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) ||
        decide (Hz.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) ||
        decide (HB.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) =
      decide ((combinedSimpleGraph Hy Hz HB.verts HB.edges).Adj (vList.getD i 0) (vList.getD j 0)) := by
    intro i _ j _
    simp only [Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    simp [combinedSimpleGraph, FinGraph.toSimpleGraph, or_assoc]
  sep_apply (show Assn.list pR (encodeBoolMat vList.length (fun i j =>
      ((false || decide (Hy.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) ||
        decide (Hz.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0))) ||
        decide (HB.toSimpleGraph.Adj (vList.getD i 0) (vList.getD j 0)))) =
    Assn.list pR (encodeBoolMat vList.length (fun i j =>
      decide ((combinedSimpleGraph Hy Hz HB.verts HB.edges).Adj (vList.getD i 0) (vList.getD j 0)))) from
    congrArg _ (encodeBoolMat_congr hcomb_eq))
  have hTY : (Tadj Hy.verts.card vList.length : ℤ) ≤ Tadj M vList.length := Nat.cast_le.mpr (hadj_mono _ _ _ hcY)
  have hTZ : (Tadj Hz.verts.card vList.length : ℤ) ≤ Tadj M vList.length := Nat.cast_le.mpr (hadj_mono _ _ _ hcZ)
  have hTB : (Tadj HB.verts.card vList.length : ℤ) ≤ Tadj M vList.length := Nat.cast_le.mpr (hadj_mono _ _ _ hcB)
  have hTF : (Tfill initR.length : ℤ) = Tfill (vList.length * vList.length) := by rw [hinitR_len]
  sep_step -- return 0

/-! ### 2. Restricted Floyd–Warshall: `clFwRelaxRow`, `clFwRelaxStep`, `clFwAll` -/

/-- Relaxes row `i` of `N × N` matrix `pR` through intermediate vertex `w` (`O(N + 1)`). -/
wram_def clFwRelaxRow (pR, N, w, i) {
  rowI := pR + i * N
  riw := mem[rowI + w]
  if riw == 0 {
    return 0
  }
  rowW := pR + w * N
  j := 0
  while j < N {
    rwj := mem[rowW + j]
    if rwj == 1 {
      mem[rowI + j] := 1
    }
    j := j + 1
  }
  return 0
}

noncomputable def clFwRelaxRowSpec (ws : ℕ) :
    Spec (ℕ × (ℕ → ℕ → Bool) × ℕ × ℕ) where
  pre := fun (N, R, w, i) args =>
    ⨆ pR : ℕ,
      ⌜args = [pR, N, w, i] ∧ w < N ∧ i < N ∧ N * N + 32 < 2 ^ ws⌝ *
      Assn.list pR (encodeBoolMat N R)
  post := fun (N, R, w, i) args r =>
    ⨆ pR : ℕ,
      ⌜args = [pR, N, w, i] ∧ r = 0⌝ *
      Assn.list pR (encodeBoolMat N (fwRelaxRowPartial R w i N))

private irreducible_def ClFwRelaxRowInv (N : ℕ) (R : ℕ → ℕ → Bool) (w i j : ℕ)
    (cur : ℕ → ℕ → Bool) : Prop :=
  j ≤ N ∧ ∀ x < N, ∀ y < N, cur x y = fwRelaxRowPartial R w i j x y

theorem clFwRelaxRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clFwRelaxRow) :
    Meets ws prog f ((clFwRelaxRowSpec ws).withCost fun (N, _, _, _) _ => 45 * N + 50) := by
  sep_enter ⟨N, R, w, i⟩ with hw hi hws
  sep_words
  have hN_pos : 0 < N := by wr_omega
  have hN_le_N2 : N ≤ N * N := Nat.le_mul_self N
  have hpR_end : pR + N * N ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [encodeBoolMat_length]; exact Nat.mul_pos hN_pos hN_pos))
    rwa [encodeBoolMat_length] at this
  have hiN_lt : i * N < N * N := Nat.mul_lt_mul_of_pos_right hi hN_pos
  have hwN_lt : w * N < N * N := Nat.mul_lt_mul_of_pos_right hw hN_pos
  have hrowI_ws : pR + i * N < 2 ^ ws := by wr_omega
  have hrowW_ws : pR + w * N < 2 ^ ws := by wr_omega
  have hiw_lt : i * N + w < N * N := mul_add_lt_mul hi hw
  have hiw_len : i * N + w < (encodeBoolMat N R).length := by rw [encodeBoolMat_length]; exact hiw_lt
  have hiw_ws : pR + i * N + w < 2 ^ ws := by wr_omega
  have hriw_val : (encodeBoolMat N R)[i * N + w]'hiw_len =
      if R i w then 1 else 0 := encodeBoolMat_getElem hi hw R
  sep_step -- rowI := pR + i * N
  try subst rowI
  sep_step -- riw := mem[rowI + w]
  try subst riw
  sep_step -- if riw == 0
  · have hRiw_f : R i w = false := by
      rw [hriw_val] at hcond
      cases h : R i w <;> simp [h] at hcond ⊢
    have hno_chg : ∀ x < N, ∀ y < N, R x y = fwRelaxRowPartial R w i N x y := by
      intro x _ y _
      unfold fwRelaxRowPartial
      split_ifs with hxy
      · rcases hxy with ⟨rfl, _⟩; simp [hRiw_f]
      · rfl
    sep_apply (show Assn.list pR (encodeBoolMat N R) =
      Assn.list pR (encodeBoolMat N (fwRelaxRowPartial R w i N)) from
      congrArg _ (encodeBoolMat_congr hno_chg))
    sep_step -- return 0
  · have hRiw_t : R i w = true := by
      rw [hriw_val] at hcond
      cases h : R i w <;> simp [h] at hcond ⊢
    sep_step -- skip
    sep_step -- rowW := pR + w * N
    try subst rowW
    sep_step -- j := 0
    sep_while (fun st : ℕ × (ℕ → ℕ → Bool) × ℕ =>
      (⟨[pR, N, w, i, pR + i * N, if R i w then 1 else 0, pR + w * N, st.1, st.2.2],
        ClFwRelaxRowInv N R w i st.1 st.2.1,
        45 * (N - st.1) + 12,
        [Assn.list pR (encodeBoolMat N st.2.1)]⟩ : SInv))
      (fun st => N - st.1)
      from (0, R, 0)
      with ⟨j, cur, rwj0⟩
    · rw [ClFwRelaxRowInv_def] at hinv
      rcases hinv with ⟨hj_le, hcur_eq⟩
      have hj_lt : j < N := by wr_omega
      have hj1_ws : j + 1 < 2 ^ ws := by wr_omega
      have hwj_lt : w * N + j < N * N := mul_add_lt_mul hw hj_lt
      have hij_lt : i * N + j < N * N := mul_add_lt_mul hi hj_lt
      have hwj_len : w * N + j < (encodeBoolMat N cur).length := by rw [encodeBoolMat_length]; exact hwj_lt
      have hij_len : i * N + j < (encodeBoolMat N cur).length := by rw [encodeBoolMat_length]; exact hij_lt
      have hwj_ws : pR + w * N + j < 2 ^ ws := by wr_omega
      have hij_ws : pR + i * N + j < 2 ^ ws := by wr_omega
      have hcur_wj : cur w j = R w j := by
        rw [hcur_eq w hw j hj_lt]
        unfold fwRelaxRowPartial
        by_cases hwi : w = i
        · subst hwi; split_ifs <;> simp [hRiw_t]
        · simp [hwi]
      have hrwj_val : (encodeBoolMat N cur)[w * N + j]'hwj_len =
          if R w j then 1 else 0 := by
        rw [encodeBoolMat_getElem hw hj_lt cur, hcur_wj]
      sep_step -- rwj := mem[rowW + j]
      try subst rwj
      sep_step -- if rwj == 1
      · have hRwj_t : R w j = true := by
          rw [hrwj_val] at hcond_2
          cases h : R w j <;> simp [h] at hcond_2 ⊢
        sep_step -- mem[rowI + j] := 1
        let cur' := fun x y => if x = i ∧ y = j then true else cur x y
        have hset : (encodeBoolMat N cur).set (i * N + j) 1 = encodeBoolMat N cur' := by
          simpa [cur'] using encodeBoolMat_set hi hj_lt cur true
        sep_apply (show Assn.list pR ((encodeBoolMat N cur).set (i * N + j) 1) =
          Assn.list pR (encodeBoolMat N cur') from congrArg _ hset)
        have hinv' : ClFwRelaxRowInv N R w i (j + 1) cur' := by
          rw [ClFwRelaxRowInv_def]
          refine ⟨by wr_omega, fun x hx y hy => ?_⟩
          dsimp only [cur']
          by_cases hxy : x = i ∧ y = j
          · rcases hxy with ⟨rfl, rfl⟩
            simp [fwRelaxRowPartial, hRiw_t, hRwj_t]
          · simp only [hxy, ↓reduceIte, hcur_eq x hx y hy]
            unfold fwRelaxRowPartial
            by_cases hlt : x = i ∧ y < j + 1
            · have hyj : y < j := by wr_omega
              simp [hlt.1, hlt.2, hyj]
            · have hnot : ¬ (x = i ∧ y < j) := fun ⟨a, b⟩ => hlt ⟨a, by wr_omega⟩
              simp only [hlt, hnot, ↓reduceIte]
        sep_step -- j := j + 1
      · have hRwj_f : R w j = false := by
          rw [hrwj_val] at hcond_2
          cases h : R w j <;> simp [h] at hcond_2 ⊢
        sep_step -- skip
        have hinv' : ClFwRelaxRowInv N R w i (j + 1) cur := by
          rw [ClFwRelaxRowInv_def]
          refine ⟨by wr_omega, fun x hx y hy => ?_⟩
          rw [hcur_eq x hx y hy, fwRelaxRowPartial_skip (by simp [hRwj_f])]
        sep_step -- j := j + 1
    · rw [ClFwRelaxRowInv_def] at hinv
      rcases hinv with ⟨hj_le, hcur_eq⟩
      have hj_eq : j = N := by wr_omega
      subst j
      sep_apply (show Assn.list pR (encodeBoolMat N cur) =
        Assn.list pR (encodeBoolMat N (fwRelaxRowPartial R w i N)) from
        congrArg _ (encodeBoolMat_congr hcur_eq))
      sep_step -- return 0
    · rw [ClFwRelaxRowInv_def]; exact ⟨by wr_omega, fun x _ y _ => by simp [fwRelaxRowPartial]⟩

/-- Relaxes all `N` rows of `pR` through intermediate vertex `w` (`O(N^2 + 1)`). -/
wram_def clFwRelaxStep (relaxRowP : ℕ) (pR, N, w) {
  i := 0
  while i < N {
    _r := relaxRowP(pR, N, w, i)
    i := i + 1
  }
  return 0
}

noncomputable def clFwRelaxStepSpec (ws : ℕ) : Spec (ℕ × (ℕ → ℕ → Bool) × ℕ) where
  pre := fun (N, R, w) args =>
    ⨆ pR : ℕ,
      ⌜args = [pR, N, w] ∧ w < N ∧ N * N + 32 < 2 ^ ws⌝ *
      Assn.list pR (encodeBoolMat N R)
  post := fun (N, R, w) args r =>
    ⨆ pR : ℕ,
      ⌜args = [pR, N, w] ∧ r = 0⌝ *
      Assn.list pR (encodeBoolMat N (fwRelaxOne R w))

private irreducible_def ClFwRelaxStepInv (N : ℕ) (R : ℕ → ℕ → Bool) (w r : ℕ)
    (cur : ℕ → ℕ → Bool) : Prop :=
  r ≤ N ∧ ∀ x < N, ∀ y < N, cur x y = fwRelaxStepPartial R w r x y

theorem clFwRelaxStep_meets {ws : ℕ} {prog : Program} {f relaxRowP : ℕ} {Trow : ℕ → ℕ}
    (hp : prog.procs[f]? = some (clFwRelaxStep relaxRowP))
    (hrow : Meets ws prog relaxRowP ((clFwRelaxRowSpec ws).withCost fun (N, _, _, _) _ => Trow N)) :
    Meets ws prog f ((clFwRelaxStepSpec ws).withCost fun (N, _, _) _ =>
      N * (Trow N + 45) + 35) := by
  sep_enter ⟨N, R, w⟩ with hw hws
  sep_words
  have hN_le_N2 : N ≤ N * N := Nat.le_mul_self N
  sep_step -- i := 0
  generalize hsc_def : Trow N + 45 = stepC
  sep_while (fun st : ℕ × (ℕ → ℕ → Bool) × ℕ =>
    (⟨[pR, N, w, st.1, st.2.2],
      ClFwRelaxStepInv N R w st.1 st.2.1,
      (N - st.1) * stepC + 12,
      [Assn.list pR (encodeBoolMat N st.2.1)]⟩ : SInv))
    (fun st => N - st.1)
    from (0, R, 0)
    with ⟨i, cur, r0⟩
  · rw [ClFwRelaxStepInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur_eq⟩
    have hi_lt : i < N := by wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have hsc_eq : (stepC : ℤ) = Trow N + 45 := by rw [← hsc_def]; push_cast; ring
    have hmul_i : ((N : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((N : ℤ) - ((i : ℤ) + 1)) * (stepC : ℤ) := by ring
    sep_step from (N, cur, w, i) -- _r := relaxRowP(pR, N, w, i)
    have hinv' : ClFwRelaxStepInv N R w (i + 1) (fwRelaxRowPartial cur w i N) := by
      rw [ClFwRelaxStepInv_def]
      refine ⟨by wr_omega, fun x hx y hy => ?_⟩
      unfold fwRelaxRowPartial fwRelaxStepPartial
      by_cases hxi : x = i
      · subst hxi
        simp only [hy, and_self, ↓reduceIte, lt_add_iff_pos_right, Nat.lt_one_iff]
        have h1 : cur x y = R x y := by rw [hcur_eq x hx y hy]; simp [fwRelaxStepPartial]
        have h2 : cur x w = R x w := by rw [hcur_eq x hx w hw]; simp [fwRelaxStepPartial]
        have h3 : cur w y = R w y := by
          rw [hcur_eq w hw y hy]; unfold fwRelaxStepPartial
          split_ifs with hwx
          · cases hww : R w w <;> cases hwy : R w y <;> simp
          · rfl
        rw [h1, h2, h3]
      · simp only [hxi, false_and, ↓reduceIte, hcur_eq x hx y hy]
        unfold fwRelaxStepPartial
        by_cases hlt : x < i
        · have hlt' : x < i + 1 := by wr_omega
          simp [hlt, hlt']
        · have hnot' : ¬ x < i + 1 := by wr_omega
          simp [hlt, hnot']
    sep_step -- i := i + 1
  · rw [ClFwRelaxStepInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur_eq⟩
    have hi_eq : i = N := by wr_omega
    subst i
    have hfin : ∀ x < N, ∀ y < N, cur x y = fwRelaxOne R w x y := fun x hx y hy => by
      rw [hcur_eq x hx y hy]; simp [fwRelaxStepPartial, fwRelaxOne, hx]
    sep_apply (show Assn.list pR (encodeBoolMat N cur) =
      Assn.list pR (encodeBoolMat N (fwRelaxOne R w)) from
      congrArg _ (encodeBoolMat_congr hfin))
    sep_step -- return 0
  · rw [ClFwRelaxStepInv_def]; exact ⟨by wr_omega, fun x _ y _ => by simp [fwRelaxStepPartial]⟩

/-- Restricted Floyd–Warshall: relaxes `pR` through every `w < N` with `vList[w] ∉ A`, turning
`fwRel G vList A 0` into `fwRel G vList A N` (`O(N * (N^2 + kA + 1) + 1)`). -/
wram_def clFwAll (idxOfP relaxStepP : ℕ) (pV, N, pA, kA, pR) {
  w := 0
  while w < N {
    vw := mem[pV + w]
    idx := idxOfP(pA, kA, vw)
    if idx == kA {
      _r := relaxStepP(pR, N, w)
    }
    w := w + 1
  }
  return 0
}

noncomputable def clFwAllSpec (ws : ℕ) : Spec (SimpleGraph ℕ × List ℕ × Finset ℕ) where
  pre := fun (G, vList, A) args =>
    ⨆ (pV : ℕ) (pA : ℕ) (pR : ℕ),
      ⌜args = [pV, vList.length, pA, A.card, pR] ∧
        vList.length * vList.length + A.card + 32 < 2 ^ ws⌝ *
      Assn.list pV vList *
      Assn.list pA (A.sort (· ≤ ·)) *
      Assn.list pR (encodeBoolMat vList.length (fwRel G vList A 0))
  post := fun (G, vList, A) args r =>
    ⨆ (pV : ℕ) (pA : ℕ) (pR : ℕ),
      ⌜args = [pV, vList.length, pA, A.card, pR] ∧ r = 0⌝ *
      Assn.list pV vList *
      Assn.list pA (A.sort (· ≤ ·)) *
      Assn.list pR (encodeBoolMat vList.length (fwRel G vList A vList.length))

private irreducible_def ClFwAllInv (G : SimpleGraph ℕ) (vList : List ℕ) (A : Finset ℕ)
    (w : ℕ) (cur : ℕ → ℕ → Bool) : Prop :=
  w ≤ vList.length ∧ ∀ x < vList.length, ∀ y < vList.length, cur x y = fwRel G vList A w x y

theorem clFwAll_meets {ws : ℕ} {prog : Program} {f idxOfP relaxStepP : ℕ}
    {Tidx Tstep : ℕ → ℕ}
    (hp : prog.procs[f]? = some (clFwAll idxOfP relaxStepP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => Tidx as.length))
    (hstep : Meets ws prog relaxStepP ((clFwRelaxStepSpec ws).withCost fun (N, _, _) _ => Tstep N)) :
    Meets ws prog f ((clFwAllSpec ws).withCost fun (_, vList, A) _ =>
      vList.length * (Tidx A.card + Tstep vList.length + 60) + 35) := by
  sep_enter ⟨G, vList, A⟩ with hws
  sep_words
  have hN_le_N2 : vList.length ≤ vList.length * vList.length := Nat.le_mul_self _
  have hlenA : (A.sort (· ≤ ·)).length = A.card := Finset.length_sort _
  have hA_ws : (A.sort (· ≤ ·)).length + 2 < 2 ^ ws := by wr_omega
  sep_step -- w := 0
  generalize hsc_def : Tidx A.card + Tstep vList.length + 60 = stepC
  sep_while (fun st : ℕ × (ℕ → ℕ → Bool) × ℕ × ℕ × ℕ =>
    (⟨[pV, vList.length, pA, A.card, pR, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      ClFwAllInv G vList A st.1 st.2.1,
      (vList.length - st.1) * stepC + 12,
      [Assn.list pV vList, Assn.list pA (A.sort (· ≤ ·)),
       Assn.list pR (encodeBoolMat vList.length st.2.1)]⟩ : SInv))
    (fun st => vList.length - st.1)
    from (0, fwRel G vList A 0, 0, 0, 0)
    with ⟨w, cur, vw0, idx0, r0⟩
  · rw [ClFwAllInv_def] at hinv
    rcases hinv with ⟨hw_le, hcur_eq⟩
    have hw_lt : w < vList.length := by wr_omega
    have hw1_ws : w + 1 < 2 ^ ws := by wr_omega
    have hpV_w : pV + w < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hvw_getD : vList[w]'hw_lt = vList.getD w 0 := (List.getD_eq_getElem _ 0 hw_lt).symm
    have hsc_eq : (stepC : ℤ) = Tidx A.card + Tstep vList.length + 60 := by rw [← hsc_def]; push_cast; ring
    have hmul_w : ((vList.length : ℤ) - (w : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((vList.length : ℤ) - ((w : ℤ) + 1)) * (stepC : ℤ) := by ring
    sep_step -- vw := mem[pV + w]
    sep_step from (A.sort (· ≤ ·), vList[w]'hw_lt) -- idx := idxOfP(pA, kA, vw)
    try subst idx
    sep_step -- if idx == kA
    · have hnotA : vList.getD w 0 ∉ A := by
        rw [← hvw_getD, ← Finset.mem_sort (· ≤ ·), ← idxOf_eq_length_iff_not_mem_ct, hlenA]
        exact hcond_1
      sep_step from (vList.length, cur, w) -- _r := relaxStepP(pR, N, w)
      have hinv' : ClFwAllInv G vList A (w + 1) (fwRelaxOne cur w) := by
        rw [ClFwAllInv_def]
        refine ⟨by wr_omega, fun x hx y hy => ?_⟩
        rw [fwRel_succ_eq]; simp only [hnotA, ↓reduceIte, fwRelaxOne]
        rw [hcur_eq x hx y hy, hcur_eq x hx w hw_lt, hcur_eq w hw_lt y hy]
      rw [hlenA]
      sep_step -- w := w + 1
    · have hmemA : vList.getD w 0 ∈ A := by
        by_contra hnot
        apply hcond_1
        rw [← hlenA, idxOf_eq_length_iff_not_mem_ct, Finset.mem_sort, hvw_getD]
        exact hnot
      sep_step -- skip
      have hinv' : ClFwAllInv G vList A (w + 1) cur := by
        rw [ClFwAllInv_def]
        refine ⟨by wr_omega, fun x hx y hy => ?_⟩
        rw [fwRel_succ_eq]; simp only [hmemA, ↓reduceIte, hcur_eq x hx y hy]
      have hTs_nn : (0 : ℤ) ≤ Tstep vList.length := Nat.cast_nonneg _
      rw [hlenA]
      sep_step -- w := w + 1
  · rw [ClFwAllInv_def] at hinv
    rcases hinv with ⟨hw_le, hcur_eq⟩
    have hw_eq : w = vList.length := by wr_omega
    subst hw_eq
    sep_apply (show Assn.list pR (encodeBoolMat vList.length cur) =
      Assn.list pR (encodeBoolMat vList.length (fwRel G vList A vList.length)) from
      congrArg _ (encodeBoolMat_congr hcur_eq))
    sep_step -- return 0

/-! ### 3. `clExtractRow` & `clExtractTorso` -/

/-- Extracts row `a` of the `M × M` torso adjacency matrix `padj` from `pR = fwRel G vList A N`
(`O(kA * (N + 1) + 1)`). -/
wram_def clExtractRow (idxOfP : ℕ) (pV, N, pA, kA, pR, M, padj, a) {
  ua := mem[pA + a]
  ia := idxOfP(pV, N, ua)
  rowR := pR + ia * N
  rowAdj := padj + a * M
  b := 0
  while b < kA {
    if a == b {
      mem[rowAdj + b] := 0
    } else {
      ub := mem[pA + b]
      ib := idxOfP(pV, N, ub)
      v := mem[rowR + ib]
      mem[rowAdj + b] := v
    }
    b := b + 1
  }
  return 0
}

/-- Partial relation after extracting torso rows `< a` and row `a` columns `< b`. -/
noncomputable def extractRowRel (G : SimpleGraph ℕ) (vList : List ℕ) (A : Finset ℕ)
    (R0 : ℕ → ℕ → Bool) (a b : ℕ) (x y : ℕ) : Bool :=
  if x = a ∧ y < b then
    decide (x ≠ y ∧ (torso G vList.toFinset A).Adj ((A.sort (· ≤ ·)).getD x 0) ((A.sort (· ≤ ·)).getD y 0))
  else R0 x y

noncomputable def clExtractRowSpec (ws : ℕ) :
    Spec (SimpleGraph ℕ × List ℕ × Finset ℕ × ℕ × (ℕ → ℕ → Bool) × ℕ) where
  pre := fun (G, vList, A, M, R0, a) args =>
    ⨆ (pV : ℕ) (pA : ℕ) (pR : ℕ) (padj : ℕ),
      ⌜args = [pV, vList.length, pA, A.card, pR, M, padj, a] ∧
        vList.Nodup ∧ A ⊆ vList.toFinset ∧ A.card ≤ M ∧ a < A.card ∧
        M * M + vList.length * vList.length + 32 < 2 ^ ws⌝ *
      Assn.list pV vList *
      Assn.list pA (A.sort (· ≤ ·)) *
      Assn.list pR (encodeBoolMat vList.length (fwRel G vList A vList.length)) *
      Assn.list padj (encodeBoolMat M R0)
  post := fun (G, vList, A, M, R0, a) args r =>
    ⨆ (pV : ℕ) (pA : ℕ) (pR : ℕ) (padj : ℕ),
      ⌜args = [pV, vList.length, pA, A.card, pR, M, padj, a] ∧ r = 0⌝ *
      Assn.list pV vList *
      Assn.list pA (A.sort (· ≤ ·)) *
      Assn.list pR (encodeBoolMat vList.length (fwRel G vList A vList.length)) *
      Assn.list padj (encodeBoolMat M (extractRowRel G vList A R0 a A.card))

private irreducible_def ClExtractRowInv (G : SimpleGraph ℕ) (vList : List ℕ) (A : Finset ℕ)
    (M : ℕ) (R0 : ℕ → ℕ → Bool) (a b : ℕ) (cur : ℕ → ℕ → Bool) : Prop :=
  b ≤ A.card ∧ ∀ x < M, ∀ y < M, cur x y = extractRowRel G vList A R0 a b x y

theorem clExtractRow_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ} {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (clExtractRow idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (as, _) _ => Tidx as.length)) :
    Meets ws prog f ((clExtractRowSpec ws).withCost fun (_, vList, A, _, _, _) _ =>
      (A.card + 1) * (Tidx vList.length + 80) + 60) := by
  sep_enter ⟨G, vList, A, M, R0, a⟩ with hnd hsub hcard ha hws
  sep_words
  have hM_pos : 0 < M := by wr_omega
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hN_le_N2 : vList.length ≤ vList.length * vList.length := Nat.le_mul_self _
  have hlenA : (A.sort (· ≤ ·)).length = A.card := Finset.length_sort _
  have ha_A : a < (A.sort (· ≤ ·)).length := by wr_omega
  have hpA_end : pA + A.card ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); rwa [hlenA] at this
  have hmem_ua_A : (A.sort (· ≤ ·))[a]'ha_A ∈ A := (Finset.mem_sort _).mp (List.getElem_mem ha_A)
  have hmem_ua : (A.sort (· ≤ ·))[a]'ha_A ∈ vList := List.mem_toFinset.mp (hsub hmem_ua_A)
  have hia_lt : vList.idxOf ((A.sort (· ≤ ·))[a]'ha_A) < vList.length :=
    List.idxOf_lt_length_iff.mpr hmem_ua
  have hN_pos : 0 < vList.length := by wr_omega
  have hpR_end : pR + vList.length * vList.length ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [encodeBoolMat_length]; exact Nat.mul_pos hN_pos hN_pos))
    rwa [encodeBoolMat_length] at this
  have hpadj_end : padj + M * M ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [encodeBoolMat_length]; exact Nat.mul_pos hM_pos hM_pos))
    rwa [encodeBoolMat_length] at this
  have hN_ws : vList.length + 2 < 2 ^ ws := by wr_omega
  have hiaN_lt : vList.idxOf ((A.sort (· ≤ ·))[a]'ha_A) * vList.length < vList.length * vList.length :=
    Nat.mul_lt_mul_of_pos_right hia_lt hN_pos
  have haM_lt : a * M < M * M := Nat.mul_lt_mul_of_pos_right (by wr_omega) hM_pos
  have hrowR_ws : pR + vList.idxOf ((A.sort (· ≤ ·))[a]'ha_A) * vList.length < 2 ^ ws := by wr_omega
  have hrowAdj_ws : padj + a * M < 2 ^ ws := by wr_omega
  sep_step -- ua := mem[pA + a]
  subst ua
  sep_step from (vList, (A.sort (· ≤ ·))[a]'ha_A) -- ia := idxOfP(pV, N, ua)
  subst ia
  sep_step -- rowR := pR + ia * N
  sep_step -- rowAdj := padj + a * M
  sep_step -- b := 0
  generalize hsc_def : Tidx vList.length + 80 = stepC
  wr_set ia0 := vList.idxOf ((A.sort (· ≤ ·))[a]'ha_A)
  have hvia_eq : vList.getD ia0 0 = (A.sort (· ≤ ·)).getD a 0 := by
    rw [List.getD_eq_getElem _ 0 hia_lt, List.getElem_idxOf hia_lt, List.getD_eq_getElem _ 0 ha_A]
  sep_while (fun st : ℕ × (ℕ → ℕ → Bool) × ℕ × ℕ × ℕ =>
    (⟨[pV, vList.length, pA, A.card, pR, M, padj, a,
        (A.sort (· ≤ ·))[a]'ha_A, ia0, pR + ia0 * vList.length, padj + a * M,
        st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      ClExtractRowInv G vList A M R0 a st.1 st.2.1,
      (A.card - st.1) * stepC + 12,
      [Assn.list pV vList, Assn.list pA (A.sort (· ≤ ·)),
       Assn.list pR (encodeBoolMat vList.length (fwRel G vList A vList.length)),
       Assn.list padj (encodeBoolMat M st.2.1)]⟩ : SInv))
    (fun st => A.card - st.1)
    from (0, R0, 0, 0, 0)
    with ⟨b, cur, ub0, ib0, v0⟩
  · rw [ClExtractRowInv_def] at hinv
    rcases hinv with ⟨hb_le, hcur_eq⟩
    have hb_lt : b < A.card := by wr_omega
    have hb_A : b < (A.sort (· ≤ ·)).length := by wr_omega
    have hb_M : b < M := by wr_omega
    have ha_M : a < M := by wr_omega
    have hb1_ws : b + 1 < 2 ^ ws := by wr_omega
    have hadj_idx : a * M + b < M * M := mul_add_lt_mul ha_M hb_M
    have hadj_len : a * M + b < (encodeBoolMat M cur).length := by rw [encodeBoolMat_length]; exact hadj_idx
    have hrowAdj_b : padj + a * M + b < 2 ^ ws := by wr_omega
    have hsc_eq : (stepC : ℤ) = Tidx vList.length + 80 := by rw [← hsc_def]; push_cast; ring
    have hmul_b : ((A.card : ℤ) - (b : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((A.card : ℤ) - ((b : ℤ) + 1)) * (stepC : ℤ) := by ring
    sep_step -- if a == b
    · sep_step -- mem[rowAdj + b] := 0
      let cur' := fun x y => if x = a ∧ y = b then false else cur x y
      have hset : (encodeBoolMat M cur).set (a * M + b) 0 = encodeBoolMat M cur' := by
        simpa [cur'] using encodeBoolMat_set ha_M hb_M cur false
      sep_apply (show Assn.list padj ((encodeBoolMat M cur).set (a * M + b) 0) =
        Assn.list padj (encodeBoolMat M cur') from congrArg _ hset)
      have hinv' : ClExtractRowInv G vList A M R0 a (b + 1) cur' := by
        rw [ClExtractRowInv_def]
        refine ⟨by wr_omega, fun x hx y hy => ?_⟩
        dsimp only [cur']
        by_cases hxy : x = a ∧ y = b
        · rcases hxy with ⟨rfl, rfl⟩
          simp [extractRowRel, hcond_1]
        · simp only [hxy, ↓reduceIte, hcur_eq x hx y hy]
          unfold extractRowRel
          by_cases hlt : x = a ∧ y < b + 1
          · have hyb : y < b := by wr_omega
            simp only [hlt.1, hlt.2, hyb, and_self, ↓reduceIte]
          · have hnot : ¬ (x = a ∧ y < b) := fun ⟨p, q⟩ => hlt ⟨p, by wr_omega⟩
            simp only [hlt, hnot, ↓reduceIte]
      have hTidx_nn : (0 : ℤ) ≤ Tidx vList.length := Nat.cast_nonneg _
      sep_step -- b := b + 1
    · have hmem_ub_A : (A.sort (· ≤ ·))[b]'hb_A ∈ A := (Finset.mem_sort _).mp (List.getElem_mem hb_A)
      have hmem_ub : (A.sort (· ≤ ·))[b]'hb_A ∈ vList := List.mem_toFinset.mp (hsub hmem_ub_A)
      have hib_lt : vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A) < vList.length :=
        List.idxOf_lt_length_iff.mpr hmem_ub
      have hvib_eq : vList.getD (vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A)) 0 = (A.sort (· ≤ ·)).getD b 0 := by
        rw [List.getD_eq_getElem _ 0 hib_lt, List.getElem_idxOf hib_lt, List.getD_eq_getElem _ 0 hb_A]
      have hne_ia_ib : ia0 ≠ vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A) := by
        intro heq
        have hndA : (A.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
        have heq_u : (A.sort (· ≤ ·))[a]'ha_A = (A.sort (· ≤ ·))[b]'hb_A := by
          have h1 := List.getElem_idxOf hia_lt
          have h2 := List.getElem_idxOf hib_lt
          rw [← h1, ← h2]
          congr 1
        have h1 := List.Nodup.idxOf_getElem hndA a ha_A
        have h2 := List.Nodup.idxOf_getElem hndA b hb_A
        exact hcond_1 (by rw [← h1, ← h2, heq_u])
      have hpA_b : pA + b < 2 ^ ws := by wr_omega
      have hR_idx : ia0 * vList.length + vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A) < vList.length * vList.length :=
        mul_add_lt_mul hia_lt hib_lt
      have hR_len : ia0 * vList.length + vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A) <
          (encodeBoolMat vList.length (fwRel G vList A vList.length)).length := by
        rw [encodeBoolMat_length]; exact hR_idx
      have hrowR_ib : pR + ia0 * vList.length + vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A) < 2 ^ ws := by wr_omega
      have hfw_val : (encodeBoolMat vList.length (fwRel G vList A vList.length))[
          ia0 * vList.length + vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A)]'hR_len =
          if fwRel G vList A vList.length ia0 (vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A)) then 1 else 0 :=
        encodeBoolMat_getElem hia_lt hib_lt _
      sep_step -- seq_assoc
      sep_step -- ub := mem[pA + b]
      try subst ub
      sep_step -- seq_assoc
      sep_step from (vList, (A.sort (· ≤ ·))[b]'hb_A) -- ib := idxOfP(pV, N, ub)
      try subst ib
      sep_step -- seq_assoc
      sep_step -- v := mem[rowR + ib]
      try subst v
      sep_step -- mem[rowAdj + b] := v
      let bit := fwRel G vList A vList.length ia0 (vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A))
      let cur' := fun x y => if x = a ∧ y = b then bit else cur x y
      have hset : (encodeBoolMat M cur).set (a * M + b)
          ((encodeBoolMat vList.length (fwRel G vList A vList.length))[
            ia0 * vList.length + vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A)]'hR_len) =
          encodeBoolMat M cur' := by
        rw [hfw_val]
        exact encodeBoolMat_set ha_M hb_M cur bit
      sep_apply (show Assn.list padj ((encodeBoolMat M cur).set (a * M + b)
          ((encodeBoolMat vList.length (fwRel G vList A vList.length))[
            ia0 * vList.length + vList.idxOf ((A.sort (· ≤ ·))[b]'hb_A)]'hR_len)) =
        Assn.list padj (encodeBoolMat M cur') from congrArg _ hset)
      have hbit_iff : bit = decide (a ≠ b ∧
          (torso G vList.toFinset A).Adj ((A.sort (· ≤ ·)).getD a 0) ((A.sort (· ≤ ·)).getD b 0)) := by
        have htorso := torso_adj_iff_fwRel (G := G) (A := A) hnd hia_lt hib_lt hne_ia_ib
          (by rw [hvia_eq, List.getD_eq_getElem _ 0 ha_A]; exact hmem_ua_A)
          (by rw [hvib_eq, List.getD_eq_getElem _ 0 hb_A]; exact hmem_ub_A)
        rw [hvia_eq, hvib_eq] at htorso
        cases hbi : bit
        · symm; rw [decide_eq_false_iff_not]; rintro ⟨_, hadj⟩
          have := htorso.mpr hadj; simp [bit, hbi] at this
        · symm; rw [decide_eq_true_eq]
          exact ⟨hcond_1, htorso.mp hbi⟩
      have hinv' : ClExtractRowInv G vList A M R0 a (b + 1) cur' := by
        rw [ClExtractRowInv_def]
        refine ⟨by wr_omega, fun x hx y hy => ?_⟩
        dsimp only [cur']
        by_cases hxy : x = a ∧ y = b
        · rcases hxy with ⟨rfl, rfl⟩
          simp [extractRowRel, hbit_iff]
        · simp only [hxy, ↓reduceIte, hcur_eq x hx y hy]
          unfold extractRowRel
          by_cases hlt : x = a ∧ y < b + 1
          · have hyb : y < b := by wr_omega
            simp only [hlt.1, hlt.2, hyb, and_self, ↓reduceIte]
          · have hnot : ¬ (x = a ∧ y < b) := fun ⟨p, q⟩ => hlt ⟨p, by wr_omega⟩
            simp only [hlt, hnot, ↓reduceIte]
      sep_step -- b := b + 1
  · rw [ClExtractRowInv_def] at hinv
    rcases hinv with ⟨hb_le, hcur_eq⟩
    have hb_eq : b = A.card := by wr_omega
    subst hb_eq
    sep_apply (show Assn.list padj (encodeBoolMat M cur) =
      Assn.list padj (encodeBoolMat M (extractRowRel G vList A R0 a A.card)) from
      congrArg _ (encodeBoolMat_congr hcur_eq))
    sep_step -- return 0
  · rw [ClExtractRowInv_def]; exact ⟨by wr_omega, fun x _ y _ => by simp [extractRowRel]⟩

/-- Writes `encodeClEntry c ell (depth, torsoFinGraph G vList.toFinset A)` into `pout`
from `pR = fwRel G vList A N` (`O(kA * (kA + 1) * (N + 1) + M^2 + 1)`). -/
wram_def clExtractTorso (copyP fillP extractRowP : ℕ) (pV, N, pA, kA, pR, depth, M, pout) {
  mem[pout] := depth
  mem[pout + 1] := kA
  pv := pout + 2
  _r := copyP(pA, pv, kA)
  rem := M - kA
  _r := fillP(pv + kA, rem, 0)
  padj := pv + M
  mm := M * M
  _r := fillP(padj, mm, 0)
  a := 0
  while a < kA {
    _r := extractRowP(pV, N, pA, kA, pR, M, padj, a)
    a := a + 1
  }
  return 0
}

noncomputable def clExtractTorsoSpec (ws : ℕ) :
    Spec (ℕ × ℕ × SimpleGraph ℕ × List ℕ × Finset ℕ × ℕ) where
  pre := fun (c, ell, G, vList, A, depth) args =>
    ⨆ (pV : ℕ) (pA : ℕ) (pR : ℕ) (pout : ℕ),
      let M := clMaxVerts c ell
      ⌜args = [pV, vList.length, pA, A.card, pR, depth, M, pout] ∧
        vList.Nodup ∧ A ⊆ vList.toFinset ∧ A.card ≤ M ∧ depth < 2 ^ ws ∧
        M * M + vList.length * vList.length + 32 < 2 ^ ws⌝ *
      Assn.list pV vList *
      Assn.list pA (A.sort (· ≤ ·)) *
      Assn.list pR (encodeBoolMat vList.length (fwRel G vList A vList.length)) *
      Assn.block pout (clEntryWords c ell)
  post := fun (c, ell, G, vList, A, depth) args r =>
    ⨆ (pV : ℕ) (pA : ℕ) (pR : ℕ) (pout : ℕ),
      let M := clMaxVerts c ell
      ⌜args = [pV, vList.length, pA, A.card, pR, depth, M, pout] ∧ r = 0⌝ *
      Assn.list pV vList *
      Assn.list pA (A.sort (· ≤ ·)) *
      Assn.list pR (encodeBoolMat vList.length (fwRel G vList A vList.length)) *
      Assn.list pout (encodeClEntry c ell (depth, torsoFinGraph G vList.toFinset A))

private irreducible_def ClExtractTorsoInv (G : SimpleGraph ℕ) (vList : List ℕ) (A : Finset ℕ)
    (M a : ℕ) (cur : ℕ → ℕ → Bool) : Prop :=
  a ≤ A.card ∧ ∀ x < M, ∀ y < M, cur x y =
    decide (x < a ∧ y < A.card ∧ x ≠ y ∧
      (torso G vList.toFinset A).Adj ((A.sort (· ≤ ·)).getD x 0) ((A.sort (· ≤ ·)).getD y 0))

theorem clExtractTorso_meets {ws : ℕ} {prog : Program} {f copyP fillP extractRowP : ℕ}
    {Tcopy Tfill : ℕ → ℕ} {Trow : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (clExtractTorso copyP fillP extractRowP))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Tcopy x.1.length))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hrow : Meets ws prog extractRowP ((clExtractRowSpec ws).withCost fun (_, vList, A, _, _, _) _ =>
      Trow A.card vList.length))
    (hcopy_mono : ∀ a b, a ≤ b → Tcopy a ≤ Tcopy b)
    (hfill_mono : ∀ a b, a ≤ b → Tfill a ≤ Tfill b) :
    Meets ws prog f ((clExtractTorsoSpec ws).withCost fun (c, ell, _, vList, A, _) _ =>
      let M := clMaxVerts c ell
      Tcopy M + Tfill M + Tfill (M * M) + A.card * (Trow A.card vList.length + 50) + 120) := by
  sep_enter ⟨c, ell, G, vList, A, depth⟩ with hnd hsub hcard hdepth_ws hws
  sep_apply (show Assn.block pout (clEntryWords c ell) =
    ⨆ initO : List ℕ, ⌜initO.length = clEntryWords c ell⌝ * Assn.list pout initO from rfl)
  sep_words
  let M := clMaxVerts c ell
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
  have hM2_pos : 0 < clMaxVerts c ell * clMaxVerts c ell := Nat.mul_pos hM_pos hM_pos
  have hlenA : (A.sort (· ≤ ·)).length = A.card := Finset.length_sort _
  have hinitO_len : initO.length = clEntryWords c ell := by assumption
  have hpout_end : pout + clEntryWords c ell ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hinitO_len]; exact clEntryWords_pos c ell))
    rwa [hinitO_len] at this
  sep_apply (Assn.list_le_block (a := pout) hinitO_len)
  have hsplit_out : Assn.block pout (clEntryWords c ell) =
      Assn.block pout 2 * Assn.block (pout + 2) A.card *
      Assn.block (pout + 2 + A.card) (M - A.card) *
      Assn.block (pout + 2 + M) (M * M) := by
    unfold clEntryWords
    have h1 : 2 + clMaxVerts c ell + clMaxVerts c ell * clMaxVerts c ell =
        2 + (A.card + (M - A.card) + M * M) := by dsimp only [M]; wr_omega
    conv_lhs => rw [h1, Assn.block_add, Assn.block_add, Assn.block_add]
    simp only [Nat.add_assoc, show A.card + (M - A.card) = M by wr_omega]; ac_rfl
  sep_apply hsplit_out
  sep_apply (show Assn.block pout 2 = ⨆ hdr : List ℕ, ⌜hdr.length = 2⌝ * Assn.list pout hdr from rfl)
  have hhdr_len : hdr.length = 2 := by assumption
  have hpout_1 : pout + 1 < 2 ^ ws := by unfold clEntryWords at hpout_end; dsimp only at hpout_end; wr_omega
  have hpout_2 : pout + 2 < 2 ^ ws := by unfold clEntryWords at hpout_end; dsimp only at hpout_end; wr_omega
  have hpout_2k : pout + 2 + A.card < 2 ^ ws := by
    unfold clEntryWords at hpout_end; dsimp only [M] at hpout_end ⊢; wr_omega
  have hpout_2M : pout + 2 + M < 2 ^ ws := by
    unfold clEntryWords at hpout_end; dsimp only [M] at hpout_end ⊢; wr_omega
  have hM2_ws : M * M < 2 ^ ws := by dsimp only [M]; wr_omega
  sep_step -- mem[pout] := depth
  sep_step -- mem[pout + 1] := kA
  have hhdr_set : (hdr.set 0 depth).set 1 A.card = [depth, A.card] := by
    rcases hdr with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hhdr_len ⊢
  sep_apply (show Assn.list pout ((hdr.set 0 depth).set 1 A.card) = Assn.list pout [depth, A.card] from
    congrArg _ hhdr_set)
  sep_step -- pv := pout + 2
  sep_apply (show Assn.block (pout + 2) A.card =
    ⨆ initV : List ℕ, ⌜initV.length = A.card⌝ * Assn.list (pout + 2) initV from rfl)
  have hinitV_len : initV.length = A.card := by assumption
  sep_step from (A.sort (· ≤ ·), initV) -- _r := copyP(pA, pv, kA)
  sep_step -- rem := M - kA
  try subst rem
  sep_apply (show Assn.block (pout + 2 + A.card) (M - A.card) =
    ⨆ initPad : List ℕ, ⌜initPad.length = M - A.card⌝ * Assn.list (pout + 2 + A.card) initPad from rfl)
  have hinitPad_len : initPad.length = M - A.card := by assumption
  sep_step -- _r := fillP(pv + kA, rem, 0)
  sep_apply (show Assn.list (pout + 2 + A.card) (List.replicate initPad.length 0) =
    Assn.list (pout + 2 + A.card) (List.replicate (M - A.card) 0) from by rw [hinitPad_len])
  sep_step -- padj := pv + M
  try subst padj
  sep_step -- mm := M * M
  try subst mm
  sep_apply (show Assn.block (pout + 2 + M) (M * M) =
    ⨆ initAdj : List ℕ, ⌜initAdj.length = M * M⌝ * Assn.list (pout + 2 + M) initAdj from rfl)
  have hinitAdj_len : initAdj.length = M * M := by assumption
  have hinitAdj_len' : clMaxVerts c ell * clMaxVerts c ell = initAdj.length := hinitAdj_len.symm
  sep_step -- _r := fillP(padj, mm, 0)
  sep_apply (show Assn.list (pout + 2 + M) (List.replicate initAdj.length 0) =
    Assn.list (pout + 2 + M) (encodeBoolMat M (fun _ _ => false)) from by
    rw [hinitAdj_len, encodeBoolMat_false])
  sep_step -- a := 0
  generalize hsc_def : Trow A.card vList.length + 50 = stepC
  have hTcopy_le : (Tcopy (A.sort (· ≤ ·)).length : ℤ) ≤ Tcopy M :=
    Nat.cast_le.mpr (by rw [hlenA]; exact hcopy_mono _ _ hcard)
  have hTfill1_le : (Tfill initPad.length : ℤ) ≤ Tfill M :=
    Nat.cast_le.mpr (by rw [hinitPad_len]; exact hfill_mono _ _ (Nat.sub_le _ _))
  have hTfill2_eq : (Tfill initAdj.length : ℤ) = Tfill (M * M) := by rw [hinitAdj_len]
  sep_while (fun st : ℕ × (ℕ → ℕ → Bool) × ℕ =>
    (⟨[pV, vList.length, pA, A.card, pR, depth, M, pout,
        pout + 2, st.2.2, M - A.card, pout + 2 + M, M * M, st.1],
      ClExtractTorsoInv G vList A M st.1 st.2.1,
      (A.card - st.1) * stepC + 12,
      [Assn.list pV vList, Assn.list pA (A.sort (· ≤ ·)),
       Assn.list pR (encodeBoolMat vList.length (fwRel G vList A vList.length)),
       Assn.list pout [depth, A.card],
       Assn.list (pout + 2) (A.sort (· ≤ ·)),
       Assn.list (pout + 2 + A.card) (List.replicate (M - A.card) 0),
       Assn.list (pout + 2 + M) (encodeBoolMat M st.2.1)]⟩ : SInv))
    (fun st => A.card - st.1)
    from (0, fun _ _ => false, 0)
    with ⟨a, cur, r0⟩
  · rw [ClExtractTorsoInv_def] at hinv
    rcases hinv with ⟨ha_le, hcur_eq⟩
    have ha_lt : a < A.card := by wr_omega
    have ha1_ws : a + 1 < 2 ^ ws := by wr_omega
    have hsc_eq : (stepC : ℤ) = Trow A.card vList.length + 50 := by rw [← hsc_def]; push_cast; ring
    have hmul_a : ((A.card : ℤ) - (a : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((A.card : ℤ) - ((a : ℤ) + 1)) * (stepC : ℤ) := by ring
    sep_step from (G, vList, A, M, cur, a) -- _r := extractRowP(...)
    have hinv' : ClExtractTorsoInv G vList A M (a + 1) (extractRowRel G vList A cur a A.card) := by
      rw [ClExtractTorsoInv_def]
      refine ⟨by wr_omega, fun x hx y hy => ?_⟩
      unfold extractRowRel
      by_cases hxa : x = a
      · subst hxa
        by_cases hyA : y < A.card
        · simp [hyA]
        · simp only [hyA, and_false, ↓reduceIte, hcur_eq x hx y hy]
          simp [hyA]
      · simp only [hxa, false_and, ↓reduceIte, hcur_eq x hx y hy]
        by_cases hlt : x < a
        · have hlt' : x < a + 1 := by wr_omega
          simp [hlt, hlt']
        · have hnot' : ¬ x < a + 1 := by wr_omega
          simp [hlt, hnot']
    sep_step -- a := a + 1
  · rw [ClExtractTorsoInv_def] at hinv
    rcases hinv with ⟨ha_le, hcur_eq⟩
    have ha_eq : a = A.card := by wr_omega
    subst ha_eq
    wr_set H := torsoFinGraph G vList.toFinset A
    have hH_verts : H.verts = A := rfl
    have hH_adj : encodeBoolMat M cur = encodeClAdj M H := by
      rw [encodeClAdj_eq_encodeBoolMat (by rw [hH_verts]; exact hcard)]
      apply encodeBoolMat_congr
      intro x hx y hy
      rw [hcur_eq x hx y hy, hH_verts]
      rw [decide_eq_decide]
      rw [torsoFinGraph_toSimpleGraph]
      constructor
      · rintro ⟨hxA, hyA, _, hadj⟩; exact ⟨hxA, hyA, hadj⟩
      · rintro ⟨hxA, hyA, hadj⟩
        have hne_xy : x ≠ y := by
          rintro rfl; exact (torso G vList.toFinset A).loopless.irrefl _ hadj
        exact ⟨hxA, hyA, hne_xy, hadj⟩
    sep_apply (show Assn.list (pout + 2 + M) (encodeBoolMat M cur) =
      Assn.list (pout + 2 + M) (encodeClAdj M H) from congrArg _ hH_adj)
    have hrepack := (assn_encodeClEntry_split (c := c) (ell := ell) (q := (depth, H)) pout (by rw [hH_verts]; exact hcard)).symm
    simp only [hH_verts] at hrepack
    sep_apply hrepack
    sep_step -- return 0
  · rw [← hsc_def]
    dsimp only [M] at hTcopy_le hTfill1_le hTfill2_eq ⊢
    push_cast
    wr_linarith
  · rw [ClExtractTorsoInv_def]; exact ⟨by wr_omega, fun x _ y _ => by simp⟩

/-! ### 4. `clCandInsert`: Online `FixBndIso X` + `candLe X` Deduplication -/

/-- Splits `Assn.list pcur (encodeClState c ell qs)` at index `i < qs.length`. -/
lemma assn_encodeClState_split_at {c ell : ℕ} {X : Finset ℕ} {qs : List (ℕ × FinGraph)}
    (pcur : ℕ) (hX : X.card ≤ ell + 1) (hval : ∀ q ∈ qs, ClEntryValid c ell X q)
    {i : ℕ} (hi : i < qs.length) :
    Assn.list pcur (encodeClState c ell qs) =
      Assn.list pcur (encodeClState c ell (qs.take i)) *
      Assn.list (pcur + i * clEntryWords c ell) (encodeClEntry c ell (qs[i]'hi)) *
      Assn.list (pcur + (i + 1) * clEntryWords c ell) (encodeClState c ell (qs.drop (i + 1))) := by
  have hlen_pre : (encodeClState c ell (qs.take i)).length = i * clEntryWords c ell := by
    rw [encodeClState_length (fun q hq => clEntryValid_card_le hX (hval q (List.mem_of_mem_take hq))),
      List.length_take_of_le (by wr_omega)]
  have hlen_qi : (encodeClEntry c ell (qs[i]'hi)).length = clEntryWords c ell :=
    encodeClEntry_length (clEntryValid_card_le hX (hval _ (List.getElem_mem hi)))
  have hqs_eq : qs = qs.take i ++ [qs[i]'hi] ++ qs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [hqs_eq]
  simp only [encodeClState, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Assn.list_append, Assn.list_append]
  change Assn.list pcur (encodeClState c ell (qs.take i)) *
      Assn.list (pcur + (encodeClState c ell (qs.take i)).length) (encodeClEntry c ell (qs[i]'hi)) *
      Assn.list (pcur + ((encodeClState c ell (qs.take i)) ++ encodeClEntry c ell (qs[i]'hi)).length)
        (encodeClState c ell (qs.drop (i + 1))) = _
  rw [List.length_append, hlen_pre, hlen_qi, show i * clEntryWords c ell + clEntryWords c ell =
    (i + 1) * clEntryWords c ell by ring]
  rfl

private lemma list_set_eq_take_drop {α : Type*} (qs : List α) (i : ℕ) (hi : i < qs.length) (x : α) :
    qs.set i x = qs.take i ++ [x] ++ qs.drop (i + 1) := by
  induction qs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at hi
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih j (by wr_omega)

lemma encodeClState_set {c ell : ℕ} {qs : List (ℕ × FinGraph)} {i : ℕ} (hi : i < qs.length)
    (cand : ℕ × FinGraph) :
    encodeClState c ell (qs.set i cand) =
      encodeClState c ell (qs.take i) ++ encodeClEntry c ell cand ++
      encodeClState c ell (qs.drop (i + 1)) := by
  rw [list_set_eq_take_drop qs i hi cand]
  simp [encodeClState]

/-- Online insertion of `pcand` into flat representative array `pcur` of length `len` (entry stride `E`).
Returns the new length (`len` or `len + 1`). -/
wram_def clCandInsert (isoP candLeP copyP : ℕ) (pcur, len, pcand, M, E, px, lx, pscr) {
  i := 0
  while i < len {
    pe := pcur + i * E
    iso := isoP(pe, pcand, M, px, lx, pscr)
    if iso == 1 {
      le := candLeP(pcand, pe, M, px, lx, pscr)
      if le == 1 {
        _r := copyP(pcand, pe, E)
      }
      return len
    }
    i := i + 1
  }
  pdst := pcur + len * E
  _r := copyP(pcand, pdst, E)
  return len + 1
}

noncomputable def clCandInsertSpec (ws : ℕ) :
    Spec (ℕ × ℕ × Finset ℕ × List (ℕ × FinGraph) × (ℕ × FinGraph) × ℕ) where
  pre := fun (c, ell, X, qs, cand, cap) args =>
    ⨆ (pcur : ℕ) (pcand : ℕ) (px : ℕ) (pscr : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      ⌜args = [pcur, qs.length, pcand, M, E, px, X.card, pscr] ∧
        X.card ≤ ell + 1 ∧ (∀ q ∈ qs, ClEntryValid c ell X q) ∧ ClEntryValid c ell X cand ∧
        qs.length ≤ cap ∧ (clInsertModel X qs cand).length ≤ cap ∧
        cap * E + 6 * M + X.card + 32 < 2 ^ ws⌝ *
      Assn.list pcur (encodeClState c ell qs) *
      Assn.block (pcur + qs.length * E) ((cap - qs.length) * E) *
      Assn.list pcand (encodeClEntry c ell cand) *
      Assn.list px (X.sort (· ≤ ·)) *
      Assn.block pscr (clFixBndIsoScrWords M)
  post := fun (c, ell, X, qs, cand, cap) args newLen =>
    ⨆ (pcur : ℕ) (pcand : ℕ) (px : ℕ) (pscr : ℕ),
      let M := clMaxVerts c ell
      let E := clEntryWords c ell
      let qs' := clInsertModel X qs cand
      ⌜args = [pcur, qs.length, pcand, M, E, px, X.card, pscr] ∧ newLen = qs'.length⌝ *
      Assn.list pcur (encodeClState c ell qs') *
      Assn.block (pcur + qs'.length * E) ((cap - qs'.length) * E) *
      Assn.list pcand (encodeClEntry c ell cand) *
      Assn.list px (X.sort (· ≤ ·)) *
      Assn.block pscr (clFixBndIsoScrWords M)

private irreducible_def ClCandInsertInv (X : Finset ℕ) (qs : List (ℕ × FinGraph))
    (cand : ℕ × FinGraph) (i : ℕ) : Prop :=
  i ≤ qs.length ∧ ∀ j (hj : j < qs.length), j < i → ¬ FixBndIso X (qs[j]'hj).2 cand.2

theorem clCandInsert_meets {ws : ℕ} {prog : Program} {f isoP candLeP copyP : ℕ}
    {Tiso Tcle : ℕ → ℕ → ℕ → ℕ} {Tcopy : ℕ → ℕ}
    (hp : prog.procs[f]? = some (clCandInsert isoP candLeP copyP))
    (hiso : Meets ws prog isoP ((clFixBndIsoSpec ws).withCost fun (c, ell, X, _, _) _ => Tiso c ell X.card))
    (hcle : Meets ws prog candLeP ((clCandLeSpec ws).withCost fun (c, ell, X, _, _) _ => Tcle c ell X.card))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Tcopy x.1.length)) :
    Meets ws prog f ((clCandInsertSpec ws).withCost fun (c, ell, X, qs, _, _) _ =>
      qs.length * (Tiso c ell X.card + 60) + Tcle c ell X.card + Tcopy (clEntryWords c ell) + 90) := by
  sep_enter ⟨c, ell, X, qs, cand, cap⟩ with hX hqs_val hcand_val hlen_cap hins_cap hws
  sep_apply (show Assn.block (pcur + qs.length * clEntryWords c ell) ((cap - qs.length) * clEntryWords c ell) =
    ⨆ initRem : List ℕ, ⌜initRem.length = (cap - qs.length) * clEntryWords c ell⌝ *
      Assn.list (pcur + qs.length * clEntryWords c ell) initRem from rfl)
  sep_words
  let M := clMaxVerts c ell
  let E := clEntryWords c ell
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hE_pos : 0 < E := clEntryWords_pos c ell
  have hlen_qs_enc : (encodeClState c ell qs).length = qs.length * E :=
    encodeClState_length (fun q hq => clEntryValid_card_le hX (hqs_val q hq))
  have hlen_cand : (encodeClEntry c ell cand).length = E :=
    encodeClEntry_length (clEntryValid_card_le hX hcand_val)
  have hinitRem_len : initRem.length = (cap - qs.length) * E := by assumption
  have hpcur_end : cap > 0 → pcur + cap * E ≤ 2 ^ ws := fun hcap_pos => by
    by_cases hq0 : qs.length = 0
    · have hne : initRem ≠ [] := List.ne_nil_of_length_pos (by rw [hinitRem_len, hq0, Nat.sub_zero]; exact Nat.mul_pos hcap_pos hE_pos)
      have := hwords_2 hne
      rw [hinitRem_len, hq0, Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at this
      exact this
    · by_cases hrem : cap - qs.length = 0
      · have hne : encodeClState c ell qs ≠ [] :=
          List.ne_nil_of_length_pos (by rw [hlen_qs_enc]; exact Nat.mul_pos (by wr_omega) hE_pos)
        have := hwords hne
        rw [hlen_qs_enc] at this
        have hcap_eq : cap = qs.length := by wr_omega
        rwa [hcap_eq]
      · have hne : initRem ≠ [] :=
          List.ne_nil_of_length_pos (by rw [hinitRem_len]; exact Nat.mul_pos (by wr_omega) hE_pos)
        have := hwords_2 hne
        rw [hinitRem_len] at this
        have hsum : qs.length * E + (cap - qs.length) * E = cap * E := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hlen_cap]
        dsimp only [E] at hsum this ⊢
        wr_omega
  sep_apply (Assn.list_le_block (a := pcur + qs.length * E) hinitRem_len)
  have hM2_le_E : M * M < E := by unfold E clEntryWords; dsimp only [M]; wr_omega
  have hcap_E_ge : qs.length * E ≤ cap * E := Nat.mul_le_mul_right E hlen_cap
  have hws_iso : 6 * M + M * M + X.card + 32 < 2 ^ ws := by
    by_cases hcap0 : cap = 0
    · have hq0 : qs.length = 0 := by wr_omega
      have : (clInsertModel X qs cand).length = 1 := by
        have hnil : qs = [] := List.eq_nil_of_length_eq_zero hq0
        subst hnil; simp [clInsertModel]
      wr_omega
    · have h1E : E ≤ cap * E := Nat.le_mul_of_pos_left E (by wr_omega)
      dsimp only [M, E] at hM2_le_E h1E hws ⊢; wr_omega
  have hws_cle : 2 * M + X.card + 32 < 2 ^ ws := by dsimp only [M] at hws_iso ⊢; wr_omega
  have hlen1_ws : qs.length + 1 < 2 ^ ws := by
    have h1 : qs.length ≤ qs.length * E := Nat.le_mul_of_pos_right _ hE_pos
    dsimp only [E] at h1 hcap_E_ge ⊢; wr_omega
  sep_step -- i := 0
  generalize hsc_def : Tiso c ell X.card + 60 = stepC
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pcur, qs.length, pcand, M, E, px, X.card, pscr,
        st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, 0],
      ClCandInsertInv X qs cand st.1,
      (qs.length - st.1) * stepC + Tcle c ell X.card + Tcopy E + 55,
      [Assn.list pcur (encodeClState c ell qs),
       Assn.block (pcur + qs.length * E) ((cap - qs.length) * E),
       Assn.list pcand (encodeClEntry c ell cand),
       Assn.list px (X.sort (· ≤ ·)),
       Assn.block pscr (clFixBndIsoScrWords M)]⟩ : SInv))
    (fun st => qs.length - st.1)
    from (0, 0, 0, 0, 0)
    with ⟨i, pe0, iso0, le0, r0⟩
  · rw [ClCandInsertInv_def] at hinv
    rcases hinv with ⟨hi_le, hpre⟩
    have hi_lt : i < qs.length := by wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have hiE_le : i * E < cap * E := Nat.mul_lt_mul_of_pos_right (by wr_omega) hE_pos
    have hiE_ws : i * E < 2 ^ ws := by wr_omega
    have hpe_ws : pcur + i * E < 2 ^ ws := by have := hpcur_end (by wr_omega); wr_omega
    have hsc_eq : (stepC : ℤ) = Tiso c ell X.card + 60 := by rw [← hsc_def]; push_cast; ring
    have hmul_i : ((qs.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((qs.length : ℤ) - ((i : ℤ) + 1)) * (stepC : ℤ) := by ring
    have hrem_nn : (0 : ℤ) ≤ ((qs.length : ℤ) - ((i : ℤ) + 1)) * (stepC : ℤ) := by
      have : (0 : ℤ) ≤ (qs.length : ℤ) - ((i : ℤ) + 1) := by wr_omega
      positivity
    have hqi_val : ClEntryValid c ell X (qs[i]'hi_lt) := hqs_val _ (List.getElem_mem hi_lt)
    sep_step -- pe := pcur + i * E
    try subst pe
    sep_apply (assn_encodeClState_split_at pcur hX hqs_val hi_lt)
    sep_step from (c, ell, X, qs[i]'hi_lt, cand) -- iso := isoP(pe, pcand, M, px, lx, pscr)
    subst iso
    sep_step -- if iso == 1
    · have hiso_i : FixBndIso X (qs[i]'hi_lt).2 cand.2 := by
        by_contra hnot; simp only [hnot, ↓reduceIte] at hcond_1; wr_omega
      have hfind_i : qs.findIdx? (fun q => decide (FixBndIso X q.2 cand.2)) = some i := by
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨hi_lt, by simp [hiso_i], fun j hj => ?_⟩
        simp [hpre j (by wr_omega) hj]
      have hins_eq : clInsertModel X qs cand =
          if candLe X cand (qs[i]'hi_lt) then qs.set i cand else qs := by
        unfold clInsertModel
        rw [hfind_i]
        dsimp only
        rw [List.getD_eq_getElem _ _ hi_lt]
      have hins_len : (clInsertModel X qs cand).length = qs.length := by
        rw [hins_eq]; split_ifs <;> simp
      have hsplit_scr : Assn.block pscr (clFixBndIsoScrWords M) =
          Assn.block pscr (clCandLeScrWords M) * Assn.block (pscr + clCandLeScrWords M) (4 * M) := by
        unfold clFixBndIsoScrWords clCandLeScrWords
        rw [show 6 * M = 2 * M + 4 * M by wr_omega, Assn.block_add]
      sep_apply hsplit_scr
      sep_step -- seq_assoc
      sep_step from (c, ell, X, cand, qs[i]'hi_lt) -- le := candLeP(pcand, pe, M, px, lx, pscr)
      subst le
      sep_apply hsplit_scr.symm
      sep_step -- seq_assoc
      sep_step -- if le == 1
      · have hle_i : candLe X cand (qs[i]'hi_lt) := by
          by_contra hnot; simp only [hnot, ↓reduceIte] at hcond_2; wr_omega
        have hins_set : clInsertModel X qs cand = qs.set i cand := by
          rw [hins_eq]; simp only [hle_i, ↓reduceIte]
        have hlen_qi : (encodeClEntry c ell (qs[i]'hi_lt)).length = E :=
          encodeClEntry_length (clEntryValid_card_le hX hqi_val)
        sep_step from (encodeClEntry c ell cand, encodeClEntry c ell (qs[i]'hi_lt)) -- _r := copyP(pcand, pe, E)
        have hrepack : Assn.list pcur (encodeClState c ell (qs.take i)) *
            Assn.list (pcur + i * E) (encodeClEntry c ell cand) *
            Assn.list (pcur + (i + 1) * E) (encodeClState c ell (qs.drop (i + 1))) =
            Assn.list pcur (encodeClState c ell (clInsertModel X qs cand)) := by
          rw [hins_set, encodeClState_set hi_lt cand, Assn.list_append, Assn.list_append]
          have h1 : (encodeClState c ell (qs.take i)).length = i * E := by
            rw [encodeClState_length (fun q hq => clEntryValid_card_le hX (hqs_val q (List.mem_of_mem_take hq))),
              List.length_take_of_le (by wr_omega)]
          rw [List.length_append, h1, hlen_cand, show i * E + E = (i + 1) * E by ring]
        sep_apply hrepack
        sep_apply (show Assn.block (pcur + qs.length * E) ((cap - qs.length) * E) =
          Assn.block (pcur + (clInsertModel X qs cand).length * E)
            ((cap - (clInsertModel X qs cand).length) * E) from by rw [hins_len])
        rw [hlen_cand]
        sep_step -- return len
      · have hnot_le : ¬ candLe X cand (qs[i]'hi_lt) := by
          by_contra h; simp only [h, ↓reduceIte] at hcond_2; exact hcond_2 rfl
        have hins_keep : clInsertModel X qs cand = qs := by
          rw [hins_eq]; simp only [hnot_le, ↓reduceIte]
        sep_step -- skip
        sep_apply (assn_encodeClState_split_at pcur hX hqs_val hi_lt).symm
        sep_apply (show Assn.list pcur (encodeClState c ell qs) =
          Assn.list pcur (encodeClState c ell (clInsertModel X qs cand)) from by rw [hins_keep])
        sep_apply (show Assn.block (pcur + qs.length * E) ((cap - qs.length) * E) =
          Assn.block (pcur + (clInsertModel X qs cand).length * E)
            ((cap - (clInsertModel X qs cand).length) * E) from by rw [hins_keep])
        have hTcopy_nn : (0 : ℤ) ≤ Tcopy E := Nat.cast_nonneg _
        sep_step -- return len
    · have hnot_iso : ¬ FixBndIso X (qs[i]'hi_lt).2 cand.2 := by
        by_contra h; simp only [h, ↓reduceIte] at hcond_1; exact hcond_1 rfl
      sep_step -- skip
      sep_apply (assn_encodeClState_split_at pcur hX hqs_val hi_lt).symm
      have hinv' : ClCandInsertInv X qs cand (i + 1) := by
        rw [ClCandInsertInv_def]
        refine ⟨by wr_omega, fun j hj hji => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hlt | rfl
        · exact hpre j hj hlt
        · exact hnot_iso
      sep_step -- i := i + 1
  · rw [ClCandInsertInv_def] at hinv
    rcases hinv with ⟨hi_le, hpre⟩
    have hi_eq : i = qs.length := by wr_omega
    subst hi_eq
    have hfind_none : qs.findIdx? (fun q => decide (FixBndIso X q.2 cand.2)) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      simp [hpre j hj hj]
    have hins_app : clInsertModel X qs cand = qs ++ [cand] := by
      unfold clInsertModel; rw [hfind_none]
    have hqs_lt_cap : qs.length < cap := by
      rw [hins_app, List.length_append, List.length_singleton] at hins_cap; wr_omega
    have hlenE_ws : qs.length * E < 2 ^ ws := by
      have : qs.length * E ≤ cap * E := Nat.mul_le_mul_right E (by wr_omega)
      dsimp only [E] at this ⊢; wr_omega
    have hpdst_ws : pcur + qs.length * E < 2 ^ ws := by
      have := hpcur_end (by wr_omega)
      have : qs.length * E < cap * E := Nat.mul_lt_mul_of_pos_right hqs_lt_cap hE_pos
      wr_omega
    sep_step -- pdst := pcur + len * E
    have hsplit_rem : Assn.block (pcur + qs.length * E) ((cap - qs.length) * E) =
        Assn.block (pcur + qs.length * E) E *
        Assn.block (pcur + (qs.length + 1) * E) ((cap - (qs.length + 1)) * E) := by
      have h1 : (cap - qs.length) * E = E + (cap - (qs.length + 1)) * E := by
        have : cap - qs.length = 1 + (cap - (qs.length + 1)) := by wr_omega
        conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
      conv_lhs => rw [h1, Assn.block_add]
      rw [Nat.add_assoc, show qs.length * E + E = (qs.length + 1) * E by ring]
    sep_apply hsplit_rem
    sep_apply (show Assn.block (pcur + qs.length * E) E =
      ⨆ initSlot : List ℕ, ⌜initSlot.length = E⌝ * Assn.list (pcur + qs.length * E) initSlot from rfl)
    have hslot_len : initSlot.length = E := by assumption
    sep_step from (encodeClEntry c ell cand, initSlot) -- _r := copyP(pcand, pdst, E)
    have hrepack : Assn.list pcur (encodeClState c ell qs) *
        Assn.list (pcur + qs.length * E) (encodeClEntry c ell cand) =
        Assn.list pcur (encodeClState c ell (clInsertModel X qs cand)) := by
      rw [hins_app]
      simp only [encodeClState, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [Assn.list_append]
      change Assn.list pcur (encodeClState c ell qs) *
        Assn.list (pcur + qs.length * E) (encodeClEntry c ell cand) =
        Assn.list pcur (encodeClState c ell qs) *
        Assn.list (pcur + (encodeClState c ell qs).length) (encodeClEntry c ell cand)
      rw [hlen_qs_enc]
    sep_apply hrepack
    have hins_len : (clInsertModel X qs cand).length = qs.length + 1 := by rw [hins_app]; simp
    sep_apply (show Assn.block (pcur + (qs.length + 1) * E) ((cap - (qs.length + 1)) * E) =
      Assn.block (pcur + (clInsertModel X qs cand).length * E)
        ((cap - (clInsertModel X qs cand).length) * E) from by rw [hins_len])
    have hTcle_nn : (0 : ℤ) ≤ Tcle c ell X.card := Nat.cast_nonneg _
    rw [hlen_cand]
    sep_step -- return len + 1
  · dsimp only [E]; push_cast; wr_linarith

/-! ### 5. Composed Deterministic Torso Module `clTorsoMod` -/

/-- Word-RAM torso & online insertion module for the closure automaton `R_{c,ℓ}`. -/
def clTorsoMod : Module String :=
  ⟨[
    ("clAddGraphRow", fun i => clAddGraphRow (i "clIdxOf")),
    ("clAddGraphAdj", fun i => clAddGraphAdj (i "clAddGraphRow")),
    ("clFillCombAdj", fun i => clFillCombAdj (i "fill") (i "clAddGraphAdj")),
    ("clFwRelaxRow", fun _ => clFwRelaxRow),
    ("clFwRelaxStep", fun i => clFwRelaxStep (i "clFwRelaxRow")),
    ("clFwAll", fun i => clFwAll (i "clIdxOf") (i "clFwRelaxStep")),
    ("clExtractRow", fun i => clExtractRow (i "clIdxOf")),
    ("clExtractTorso", fun i => clExtractTorso (i "copy") (i "fill") (i "clExtractRow")),
    ("clCandInsert", fun i => clCandInsert (i "clFixBndIso") (i "clCandLe") (i "copy"))
  ]⟩

theorem clTorsoMod_noRand : clTorsoMod.NoRand := by
  wram_no_rand

end ClTorsoProcs

end MinorDecomp.Dyn
