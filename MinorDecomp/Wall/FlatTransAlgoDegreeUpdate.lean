module

public import MinorDecomp.Wall.FlatTransAlgoDegree
public import MinorDecomp.Wall.FlatTransAlgoAddLeaf
import MinorDecomp.Wram.FastArithHook

/-!
# Updating the encoded forest degrees

The parent-link program overwrites a new child's parent and increments its
parent's child counter. This file proves that the encoded degrees change in
exactly the same way as the mathematical operation of adding a new leaf.
Thus the degree arrays can be related directly to the forest maintained by
the extension proof, without traversing the forest at run time.
-/

namespace MinorDecomp.Wall

public section

private theorem getD_set_other (xs : List ℕ) {i j v : ℕ} (h : j ≠ i) :
    (xs.set i v).getD j 0 = xs.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, ↓reduceIte]

private theorem getD_set_self (xs : List ℕ) {i v : ℕ} (h : i < xs.length) :
    (xs.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_set_self]

/-- A parent-link update changes only the degrees of its two endpoints. -/
theorem flatForestDegree_attach {n : ℕ} {parents kids : List ℕ}
    (hparents : parents.length = n) (hkids : kids.length = n)
    {parent child v : ℕ} (hp : parent < n) (hc : child < n) (hne : parent ≠ child) :
    flatForestDegree n (parents.set child parent)
      (kids.set parent (kids.getD parent 0 + 1)) v =
      if v = parent then flatForestDegree n parents kids v + 1
      else if v = child then kids.getD child 0 + 1
      else flatForestDegree n parents kids v := by
  have hpK : parent < kids.length := hkids ▸ hp
  have hcP : child < parents.length := hparents ▸ hc
  by_cases hvp : v = parent
  · subst v
    simp only [flatForestDegree, getD_set_self kids hpK, getD_set_other parents hne,
      ite_true]
    split_ifs <;> wr_omega
  · by_cases hvc : v = child
    · subst v
      simp only [flatForestDegree, getD_set_other kids (Ne.symm hne),
        getD_set_self parents hcP, hp, hvp, ite_true, ite_false]
    · simp only [flatForestDegree, getD_set_other kids hvp, getD_set_other parents hvc,
        hvp, hvc, ite_false]

/-- A vertex outside a finite subgraph has degree zero. -/
theorem FinSubgraph.deg_eq_zero_of_not_mem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (F : FinSubgraph G) {v : V} (hv : v ∉ F.verts) : F.deg v = 0 := by
  classical
  unfold FinSubgraph.deg
  have heq : F.verts.filter (F.adj.Adj v) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact hv (F.mem_of_adj (Finset.mem_filter.mp hu).2)
  rw [heq, Finset.card_empty]

/-- The parent-link update preserves the agreement of the encoded degrees
with the mathematical forest after adding a new leaf. -/
theorem flatForestDegree_attach_agrees {G : SimpleGraph ℕ} (F : FinSubgraph G)
    {n : ℕ} {parents kids : List ℕ} (hparents : parents.length = n) (hkids : kids.length = n)
    (hdegrees : ∀ v < n, flatForestDegree n parents kids v = F.deg v)
    {parent child : ℕ} (hp : parent < n) (hc : child < n)
    (hpF : parent ∈ F.verts) (hcF : child ∉ F.verts) (hedge : G.Adj parent child) :
    ∀ v < n, flatForestDegree n (parents.set child parent)
      (kids.set parent (kids.getD parent 0 + 1)) v =
      (flatAddForestLeaf F parent child hpF hedge).deg v := by
  have hzero : kids.getD child 0 = 0 := by
    have h := hdegrees child hc
    rw [F.deg_eq_zero_of_not_mem hcF] at h
    dsimp only [flatForestDegree] at h
    wr_omega
  intro v hv
  rw [flatForestDegree_attach hparents hkids hp hc hedge.ne]
  by_cases hvp : v = parent
  · subst v
    rw [ite_eq_left rfl, hdegrees parent hp, flatAddForestLeaf_parent_degree F hpF hcF hedge]
  · rw [ite_eq_right hvp]
    by_cases hvc : v = child
    · subst v
      rw [ite_eq_left rfl, hzero, flatAddForestLeaf_child_degree F hpF hcF hedge]
    · rw [ite_eq_right hvc, hdegrees v hv, flatAddForestLeaf_other_degree F hpF hedge hvp hvc]

end

end MinorDecomp.Wall
