module

public import MinorDecomp.Lean.SmallLeanTree
public import MinorDecomp.Lean.UnbrLeanEnumMark
import MinorDecomp.Wram.FastArithHook

/-!
# The tree decomposition in memory (for Lemma 15.22)

The programs of Lemma 15.22 (`lem:smallleanfindminiwitness`) read a tree
decomposition `D` of a graph on `n` vertices as two arrays.
* `slBM D n`, the bag marks: the cell `t · n + v` is `1` when `v ∈ bag(t)` and `0` otherwise.
* `slDM D`, the distance matrix of `T`: the cell `x · |V(T)| + y` is `dist(x, y)`.

This file gives their lengths and cells, and the value of the weight that the program of the
weights computes (`slWt_eq`).
-/

@[expose] public section

open Finset

namespace MinorDecomp

/-! ## Blocks of equal length -/

lemma length_flatMap_range_const (f : ℕ → List ℕ) (K n : ℕ) (hf : ∀ t, (f t).length = n) :
    ((List.range K).flatMap f).length = K * n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, Nat.succ_mul]

lemma getElem_flatMap_range_const (f : ℕ → List ℕ) (K n : ℕ) (hf : ∀ t, (f t).length = n)
    {t i : ℕ} (ht : t < K) (hi : i < n) (h : t * n + i < ((List.range K).flatMap f).length) :
    ((List.range K).flatMap f)[t * n + i] = (f t)[i]'(by rw [hf]; exact hi) := by
  induction K with
  | zero => wr_omega
  | succ K ih =>
    have hlen := length_flatMap_range_const f K n hf
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
    · have hlt : t * n + i < ((List.range K).flatMap f).length := by
        rw [hlen]
        calc t * n + i < t * n + n := by wr_omega
          _ = (t + 1) * n := by ring
          _ ≤ K * n := Nat.mul_le_mul_right _ ht'
      rw [List.getElem_append_left hlt]
      exact ih ht' hlt
    · have hge : ((List.range t).flatMap f).length ≤ t * n + i := by rw [hlen]; wr_omega
      rw [List.getElem_append_right hge]
      congr 1
      rw [hlen]; wr_omega

namespace TreeDecomp

/-! ## The two arrays -/

/-- The bag marks of `D`: block `t` is `wsMarks n (bag(t))`. -/
noncomputable def slBM (D : TreeDecomp) (n : ℕ) : List ℕ :=
  (List.range D.k).flatMap fun t => wsMarks n (D.bag t)

/-- The distance matrix of the tree of `D`: block `x` lists `dist(x, y)` for `y < |V(T)|`. -/
noncomputable def slDM (D : TreeDecomp) : List ℕ :=
  (List.range D.k).flatMap fun x => (List.range D.k).map fun y => D.tdist x y

@[simp] lemma length_slBM (D : TreeDecomp) (n : ℕ) : (D.slBM n).length = D.k * n :=
  length_flatMap_range_const _ _ _ fun _ => by simp [wsMarks]

@[simp] lemma length_slDM (D : TreeDecomp) : D.slDM.length = D.k * D.k :=
  length_flatMap_range_const _ _ _ fun _ => by simp

lemma getElem_slBM (D : TreeDecomp) (n : ℕ) {t v : ℕ} (ht : t < D.k) (hv : v < n)
    (h : t * n + v < (D.slBM n).length) :
    (D.slBM n)[t * n + v] = if v ∈ D.bag t then 1 else 0 := by
  have e := getElem_flatMap_range_const (fun t => wsMarks n (D.bag t)) D.k n
    (fun _ => by simp [wsMarks]) ht hv h
  exact e.trans (by simp [wsMarks])

lemma getElem_slDM (D : TreeDecomp) {x y : ℕ} (hx : x < D.k) (hy : y < D.k)
    (h : x * D.k + y < D.slDM.length) :
    D.slDM[x * D.k + y] = D.tdist x y := by
  have e := getElem_flatMap_range_const (fun x => (List.range D.k).map fun y => D.tdist x y) D.k
    D.k (fun _ => by simp) hx hy h
  exact e.trans (by simp)

lemma tdist_lt (D : TreeDecomp) (hT : D.tree.IsTree) (x y : ℕ) (hk : 0 < D.k) :
    D.tdist x y < D.k := by
  unfold tdist
  split_ifs with h
  · exact D.dist_lt_k hT _ _
  · exact hk

/-! ## The weights -/

/-- The weight that the program computes for the vertex `v`:
`|V(T)| · n + d_{t₁,t₂}(v)`, with `d_{t₁,t₂}(v)` written as the minimum `mnr2` of `slVDArg`. -/
noncomputable def slWt (D : TreeDecomp) (n t₁ t₂ v : ℕ) : ℕ :=
  D.k * n + mnr2 (D.slVDArg t₁ t₂ v) D.k D.k D.k

/-- For a tree decomposition of `G`, the weight that the program computes is the weight
`w(v) = |V(T)| · |V(G)| + d_{t₁,t₂}(v)` of Lemma 15.22 at every vertex `v` of `G`, by
`vDist_eq_mnr2`: some bag contains `v`. -/
lemma slWt_eq {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G) (t₁ t₂ : Fin D.k)
    {v : ℕ} (hv : v < G.n) : D.slWt G.n t₁ t₂ v = D.slWeight G t₁ t₂ v := by
  unfold slWt slWeight
  rw [D.vDist_eq_mnr2 hD.2.2.1 t₁ t₂ (hD.2.2.2.2.2.1 v hv)]

end TreeDecomp

/-- The size condition of the programs of Lemma 15.22 on the stored decomposition: every
address into the two arrays, and every weight, fits in a word. -/
def SlFits (w K n : ℕ) : Prop := K * (n + K + 2) < 2 ^ w

lemma SlFits.mul_n {w K n : ℕ} (h : SlFits w K n) : K * n + K < 2 ^ w := by
  unfold SlFits at h; wr_nlinarith

lemma SlFits.mul_K {w K n : ℕ} (h : SlFits w K n) : K * K + K < 2 ^ w := by
  unfold SlFits at h; wr_nlinarith

end MinorDecomp
