module

public import MinorDecomp.Lean.UnbrLeanMergeEquiv
public import MinorDecomp.Lean.SmallLeanStore
public import MinorDecomp.Lean.SmallLeanTree
import MinorDecomp.Wram.FastArithHook

/-!
# The decomposition of Lemma 15.13, written as lists

The program of Lemma 15.13 (`slLean`) keeps its decomposition `D` as a table of bag marks
(`slBM`) and a table of tree distances (`slDM`). Main Lemma 4.9 writes it out as lists: the bag of
node `t` is the list of the vertices `v < n` with `v ∈ bag(t)`, in increasing order, and the tree
edges are the pairs `(a, b)` with `a < b` at distance `1`, in increasing order. This is
`TreeDecomp.sorted D n`. It has the same bags and the same tree as `D`, so it is lean when `D` is
(`TreeDecomp.sorted_isLean`, by `TreeDecomp.isLean_of_equiv`).
-/

@[expose] public section

namespace MinorDecomp

namespace TreeDecomp

/-- The bag of node `t` as the increasing list of its vertices below `n`. -/
def sortedBag (D : TreeDecomp) (n t : ℕ) : List ℕ := (List.range n).filter (· ∈ D.bag t)

/-- The tree edges `(a, b)` with `a < b` from node `a`, in increasing order of `b`. -/
noncomputable def sortedRow (D : TreeDecomp) (a : ℕ) : List (ℕ × ℕ) :=
  (((List.range D.k).filter fun b => a < b ∧ D.tdist a b = 1).map fun b => (a, b))

/-- `D` written as lists, with the bags cut to the vertices below `n`. -/
noncomputable def sorted (D : TreeDecomp) (n : ℕ) : TreeDecomp :=
  ⟨(List.range D.k).map (D.sortedBag n), (List.range D.k).flatMap D.sortedRow⟩

variable {D : TreeDecomp}

@[simp] lemma sorted_k (D : TreeDecomp) (n : ℕ) : (D.sorted n).k = D.k := by
  simp [sorted, TreeDecomp.k]

lemma sorted_bag (D : TreeDecomp) (n : ℕ) {t : ℕ} (ht : t < D.k) :
    (D.sorted n).bag t = D.bag t ∩ Finset.range n := by
  classical
  have ht' : t < ((List.range D.k).map (D.sortedBag n)).length := by simpa using ht
  simp only [sorted, TreeDecomp.bag]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
  ext v
  simp [sortedBag, TreeDecomp.bag, and_comm]

lemma mem_sorted_treeEdges (D : TreeDecomp) (n : ℕ) {e : ℕ × ℕ} :
    e ∈ (D.sorted n).treeEdges ↔ e.1 < e.2 ∧ e.2 < D.k ∧ D.tdist e.1 e.2 = 1 := by
  simp only [sorted, sortedRow, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, b, ⟨hb, hab, hd⟩, rfl⟩
    exact ⟨hab, hb, hd⟩
  · rintro ⟨hab, hb, hd⟩
    exact ⟨e.1, by wr_omega, e.2, ⟨hb, hab, hd⟩, rfl⟩

lemma tdist_eq_one_iff (D : TreeDecomp) (a b : Fin D.k) :
    D.tdist a b = 1 ↔ D.tree.Adj a b := by
  rw [D.tdist_fin]; exact SimpleGraph.dist_eq_one_iff_adj

lemma sorted_adj_iff (D : TreeDecomp) (n : ℕ) (a b : Fin (D.sorted n).k) :
    (D.sorted n).tree.Adj a b ↔
      D.tree.Adj ⟨a.1, by simpa using a.2⟩ ⟨b.1, by simpa using b.2⟩ := by
  have ha : a.1 < D.k := by simpa using a.2
  have hb : b.1 < D.k := by simpa using b.2
  rw [← tdist_eq_one_iff D ⟨a.1, ha⟩ ⟨b.1, hb⟩]
  show (a ≠ b ∧ ∃ e ∈ (D.sorted n).treeEdges, Joins e a b) ↔ _
  simp only [mem_sorted_treeEdges, Joins]
  constructor
  · rintro ⟨-, e, ⟨he1, he2, hd⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [← h1, ← h2]; exact hd
    · have hsym : D.tdist e.2 e.1 = 1 := by
        rw [D.tdist_fin ⟨e.2, he2⟩ ⟨e.1, by wr_omega⟩, SimpleGraph.dist_comm, ← D.tdist_fin]
        exact hd
      rw [← h1, ← h2]; exact hsym
  · intro hd
    have hne : a.1 ≠ b.1 := by
      intro h
      have : D.tdist a.1 b.1 = 0 := by
        rw [h, D.tdist_fin ⟨b.1, hb⟩ ⟨b.1, hb⟩]; exact SimpleGraph.dist_self
      wr_omega
    refine ⟨fun h => hne (congrArg Fin.val h), ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a.1, b.1), ⟨hlt, hb, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
    · have hsym : D.tdist b.1 a.1 = 1 := by
        rw [D.tdist_fin ⟨b.1, hb⟩ ⟨a.1, ha⟩, SimpleGraph.dist_comm, ← D.tdist_fin]
        exact hd
      exact ⟨(b.1, a.1), ⟨hgt, ha, hsym⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- **`D` written as lists is lean when `D` is.** -/
theorem sorted_isLean {G : Graph} {h : ℕ} (hD : D.IsLean G h) : (D.sorted G.n).IsLean G h := by
  have hk : D.k = (D.sorted G.n).k := (sorted_k D G.n).symm
  refine isLean_of_equiv hD (fun e he => ?_) ?_ (finCongr hk) (fun i => ?_) (fun i j => ?_)
  · rw [mem_sorted_treeEdges] at he
    rw [sorted_k]
    exact ⟨by wr_omega, he.2.1, by wr_omega⟩
  · -- the pairs are increasing, so equal unordered pairs are equal pairs
    have hinj : ∀ e₁ ∈ (D.sorted G.n).treeEdges, ∀ e₂ ∈ (D.sorted G.n).treeEdges,
        s(e₁.1, e₁.2) = s(e₂.1, e₂.2) → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ h
      rw [mem_sorted_treeEdges] at h₁ h₂
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · wr_omega
    refine List.Nodup.map_on hinj ?_
    simp only [sorted]
    refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
    · exact ((List.nodup_range).filter _).map (fun b₁ b₂ h => by simpa using h)
    · refine (List.nodup_range).pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro e h₁ h₂
      simp only [sortedRow, List.mem_map, List.mem_filter] at h₁ h₂
      obtain ⟨b₁, -, rfl⟩ := h₁
      obtain ⟨b₂, -, h⟩ := h₂
      exact hne (congrArg Prod.fst h).symm
  · have hi := i.2
    change (D.sorted G.n).bag i.1 = D.bag i.1
    rw [sorted_bag D G.n hi]
    ext v
    simp only [Finset.mem_inter, Finset.mem_range, and_iff_left_iff_imp]
    exact hD.1.2.2.2.2.1 i v
  · rw [sorted_adj_iff]
    exact Iff.rfl

end TreeDecomp

end MinorDecomp
