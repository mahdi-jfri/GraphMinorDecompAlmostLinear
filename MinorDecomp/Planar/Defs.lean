module

public import MinorDecomp.Planar.Statement
public import MinorDecomp.Grid.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Definitions for the proof of Leaf and Seymour (2015), Theorem 1.2

This file defines the structural objects used in Sections 2–5 of A. Leaf and P. Seymour,
*Tree-width and planar minors*, J. Combin. Theory Ser. B **111** (2015), 38–53:

- **Section 2 (Grills and pregrills):** `completeBipartite` (`K_{a,b}`) and `Graph.IsSimplePath`.
- **Section 3 (`Z`-proper linkages):** `Graph.IsZProperPath` and `Graph.HasZProperLinkage`.
- **Section 4 (Linked sets and left-containment):** `Graph.IsLinkedSet` and `Graph.LeftContains`.
- **Section 5 (Numerical reductions and `K_{h,h}` minor):** `completeGraph_hasMinor_completeBipartite`
  (`K_h ≼ K_{h,h}`) and `ls15_5_2_to_5_3` (verifying that the bound
  `3 * (160 * h^4)^m + 3 * h / 2 + 2` stays below `planarForcingBound h = 2^{15h} h^{8h}` for
  all `h ≥ 3` and `m ≤ 2h - 6`, accommodating the `+2` slack of the `GM10` tangle route).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Complete bipartite graphs `K_{a,b}` -/

/-- The complete bipartite graph `K_{a, b}` on vertices `0, …, a - 1` (left part) and
`a, …, a + b - 1` (right part), with edges `(i, a + j)` for `i < a` and `j < b`. -/
def completeBipartite (a b : ℕ) : Graph where
  n := a + b
  edges :=
    (List.range a).flatMap fun i =>
      (List.range b).map fun j => (i, a + j)

/-! ## Section 2: Simple paths, grills, and pregrills -/

namespace Graph

/-- A simple path in `G`, represented as a nonempty duplicate-free list of vertices of `G` in
which consecutive vertices are adjacent in `G`. -/
def IsSimplePath (G : Graph) (P : List ℕ) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ (∀ v ∈ P, v < G.n) ∧
    ∀ (i : ℕ) (hi : i + 1 < P.length), G.adj.Adj P[i] P[i + 1]

/-! ## Section 3: `Z`-proper paths and linkages -/

/-- A `Z`-proper path in `G` (Leaf and Seymour, JCTB 2015, Section 3): a simple path of length
at least `1` with both endpoints in `Z` and no internal vertex in `Z`. -/
def IsZProperPath (G : Graph) (Z : Finset ℕ) {u v : ℕ} (p : G.adj.Walk u v) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ u ∈ Z ∧ v ∈ Z ∧
    ∀ w ∈ p.support, w ∈ Z → w = u ∨ w = v

/-- A `Z`-proper `(A, B)`-linkage of cardinality `k` in `G` (Leaf and Seymour, JCTB 2015,
Section 3): `k` pairwise vertex-disjoint `Z`-proper paths from `A` to `B`. -/
def HasZProperLinkage (G : Graph) (Z A B : Finset ℕ) (k : ℕ) : Prop :=
  ∃ P : Fin k → G.XYPath A B,
    (∀ i, G.IsZProperPath Z (P i).walk) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v, v ∈ (P i).walk.support → v ∉ (P j).walk.support

/-! ## Section 4: Linked sets, brambles, and left-containment -/

/-- `Z ⊆ V(G)` is *linked* in `G` (Leaf and Seymour, JCTB 2015, Section 4): for any two subsets
`A, B ⊆ Z` with `A.card = B.card`, `G` has `A.card` pairwise vertex-disjoint `(A, B)`-paths. -/
def IsLinkedSet (G : Graph) (Z : Finset ℕ) : Prop :=
  Z ⊆ Finset.range G.n ∧
  ∀ A B : Finset ℕ, A ⊆ Z → B ⊆ Z → A.card = B.card → G.HasDisjointPaths A B A.card

/-- A separation `(A, B)` of `G` *left-contains* `H` (Leaf and Seymour, JCTB 2015, Section 4):
`(A, B)` is a separation of `G` of order `H.n`, and `G` has an `H`-minor model whose branch sets
lie in `A`, each meeting `A ∩ B` in a unique vertex (injectively across `Fin H.n`). -/
def LeftContains (G : Graph) (A B : Finset ℕ) (H : Graph) : Prop :=
  G.IsSeparation A B ∧ (A ∩ B).card = H.n ∧
  ∃ M : MinorModel, M.IsModel H G ∧
    (∀ x < H.n, ∀ v ∈ M.branchSet x, v ∈ A) ∧
    (∀ x < H.n, ∃! z, z ∈ M.branchSet x ∧ z ∈ A ∩ B)

end Graph

end

public section

/-! ## Properties of `completeBipartite` -/

lemma mem_completeBipartite_edges_iff {a b : ℕ} {e : ℕ × ℕ} :
    e ∈ (completeBipartite a b).edges ↔ e.1 < a ∧ a ≤ e.2 ∧ e.2 < a + b := by
  simp only [completeBipartite, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨hi, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨e.1, h1, e.2 - a, by omega, Prod.ext rfl (by omega)⟩

theorem completeBipartite_isValid (a b : ℕ) : (completeBipartite a b).IsValid := by
  intro e he
  rw [mem_completeBipartite_edges_iff] at he
  exact ⟨by change e.1 < a + b; omega, he.2.2⟩

theorem completeBipartite_isSimple (a b : ℕ) : (completeBipartite a b).IsSimple := by
  refine ⟨completeBipartite_isValid a b, ?_, ?_⟩
  · intro e he
    rw [mem_completeBipartite_edges_iff] at he
    omega
  · have hnodup_edges : (completeBipartite a b).edges.Nodup := by
      unfold completeBipartite
      dsimp only
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · exact List.nodup_range.map (fun j₁ j₂ h => by
          have := congrArg Prod.snd h; omega)
      · exact List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ => by
          simp only [List.mem_map, List.mem_range] at he₁ he₂
          rcases he₁ with ⟨j₁, _, rfl⟩
          rcases he₂ with ⟨j₂, _, heq⟩
          exact hne (congrArg Prod.fst heq).symm) List.nodup_range
    refine (List.nodup_map_iff_inj_on hnodup_edges).mpr fun e₁ he₁ e₂ he₂ hs => ?_
    rw [mem_completeBipartite_edges_iff] at he₁ he₂
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega

lemma completeBipartite_adj_lr {a b i j : ℕ} (hi : i < a) (hj : j < b) :
    (completeBipartite a b).adj.Adj i (a + j) := by
  refine ⟨by omega, (i, a + j), ?_, Or.inl ⟨rfl, rfl⟩⟩
  rw [mem_completeBipartite_edges_iff]
  exact ⟨hi, by omega, by omega⟩

/-- Every `K_h` is a minor of `K_{h, h}` (contracting the perfect matching `{(i, h + i)}`). -/
theorem completeGraph_hasMinor_completeBipartite (h : ℕ) :
    (completeGraph h).HasMinor (completeBipartite h h) := by
  let B : Fin (completeGraph h).n → List ℕ := fun i => [i.1, h + i.1]
  have hvalid : (completeGraph h).IsValid := completeGraph_isValid h
  obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := completeBipartite h h) hvalid B
    (fun i v hv => by
      simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hv
      have hi : i.1 < h := i.2
      rcases hv with rfl | rfl <;> change _ < h + h <;> omega)
    (fun i => by
      apply isConnectedSet_of_chain (by simp [B])
      intro k hk
      simp only [B, List.length_cons, List.length_nil] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact completeBipartite_adj_lr i.2 i.2)
    (fun i j hne => by
      refine Set.disjoint_left.mpr fun v hvi hvj => ?_
      change v ∈ B i at hvi
      change v ∈ B j at hvj
      simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
      have hi : i.1 < h := i.2
      have hj : j.1 < h := j.2
      have hne' : i.1 ≠ j.1 := fun heq => hne (Fin.ext heq)
      rcases hvi with rfl | rfl <;> rcases hvj with h1 | h2 <;> omega)
    (fun j => by
      have he : ((completeGraph h).edge j).1 < ((completeGraph h).edge j).2 ∧
          ((completeGraph h).edge j).2 < h :=
        mem_completeGraph_edges_iff.mp (List.getElem_mem j.2)
      refine ⟨by change _ < h; omega, he.2, ((completeGraph h).edge j).1, ?_,
        h + ((completeGraph h).edge j).2, ?_, ?_⟩
      · simp [B]
      · simp [B]
      · exact completeBipartite_adj_lr (by omega) he.2)
  exact ⟨M, hM⟩

/-! ## Section 5 numerical reductions (`5.1 → 5.2 → 5.3`) -/

/-- The numerical reduction from Leaf and Seymour `5.2` to `5.3` (`Theorem 1.2`, p. 14),
including `+ 2` slack for the `GM10` hypergraph-tangle route:
for every `h ≥ 3` and `m ≤ 2h - 6`, `3 * (160 * h^4)^m + 3 * h / 2 + 2 ≤ 2^{15h} h^{8h}`. -/
theorem ls15_5_2_to_5_3 {h m : ℕ} (hh : 3 ≤ h) (hm : m + 6 ≤ 2 * h) :
    3 * (160 * h ^ 4) ^ m + 3 * h / 2 + 2 ≤ planarForcingBound h := by
  unfold planarForcingBound
  have hm_le : m ≤ 2 * h - 6 := by omega
  have hbase_pos : 1 ≤ 160 * h ^ 4 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hpow_le : (160 * h ^ 4) ^ m ≤ (160 * h ^ 4) ^ (2 * h - 6) :=
    Nat.pow_le_pow_right hbase_pos hm_le
  have hsplit : (160 * h ^ 4) ^ (2 * h - 6) * 160 ^ 6 ≤ 2 ^ (15 * h) * h ^ (8 * h) := by
    have h160 : 160 ^ 2 ≤ 2 ^ 15 := by decide
    have h2h : 2 * h - 6 + 6 = 2 * h := by omega
    have hpow160 : 160 ^ (2 * h - 6) * 160 ^ 6 ≤ 2 ^ (15 * h) := by
      calc
        160 ^ (2 * h - 6) * 160 ^ 6 = 160 ^ (2 * h - 6 + 6) := (Nat.pow_add 160 _ _).symm
        _ = 160 ^ (2 * h) := by rw [h2h]
        _ = (160 ^ 2) ^ h := by rw [Nat.pow_mul]
        _ ≤ (2 ^ 15) ^ h := Nat.pow_le_pow_left h160 h
        _ = 2 ^ (15 * h) := by rw [← Nat.pow_mul]
    have hpowh : (h ^ 4) ^ (2 * h - 6) ≤ h ^ (8 * h) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc
      (160 * h ^ 4) ^ (2 * h - 6) * 160 ^ 6
        = 160 ^ (2 * h - 6) * (h ^ 4) ^ (2 * h - 6) * 160 ^ 6 := by rw [Nat.mul_pow]
      _ = (160 ^ (2 * h - 6) * 160 ^ 6) * (h ^ 4) ^ (2 * h - 6) := by ring
      _ ≤ 2 ^ (15 * h) * h ^ (8 * h) := Nat.mul_le_mul hpow160 hpowh
  have hlin : 3 * h / 2 + 2 ≤ 2 ^ (15 * h) := by
    have h2 : 2 * h + 2 ≤ 2 ^ (2 * h + 2) := Nat.lt_pow_self (by omega : 1 < 2) |>.le
    have h15 : 2 * h + 2 ≤ 15 * h := by omega
    have h3 : 2 ^ (2 * h + 2) ≤ 2 ^ (15 * h) := Nat.pow_le_pow_right (by omega) h15
    omega
  have h3h : 3 * h / 2 + 2 ≤ 2 ^ (15 * h) * h ^ (8 * h) :=
    hlin.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h160_6 : 4 ≤ 160 ^ 6 := by decide
  have hterm1 : 3 * (160 * h ^ 4) ^ m ≤ 3 * (160 * h ^ 4) ^ (2 * h - 6) :=
    Nat.mul_le_mul_left 3 hpow_le
  rcases Nat.eq_or_lt_of_le hh with rfl | hh4
  · -- `h = 3`: `m = 0`
    have hm0 : m = 0 := by omega
    subst hm0
    have h9 : 3 * (160 * 3 ^ 4) ^ 0 + 3 * 3 / 2 + 2 ≤ 160 ^ 6 := by decide
    have hle : 160 ^ 6 ≤ 2 ^ (15 * 3) * 3 ^ (8 * 3) := by decide
    exact h9.trans hle
  · -- `h ≥ 4`: `2 * h - 6 ≥ 2`, so `3 * h / 2 + 2 ≤ (160 * h ^ 4) ^ (2 * h - 6)`
    have hpow_ge_1 : 1 ≤ 2 * h - 6 := by omega
    have hge_base : 160 * h ^ 4 ≤ (160 * h ^ 4) ^ (2 * h - 6) := by
      calc
        160 * h ^ 4 = (160 * h ^ 4) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (160 * h ^ 4) ^ (2 * h - 6) := Nat.pow_le_pow_right hbase_pos hpow_ge_1
    have hlin_le : 3 * h / 2 + 2 ≤ 160 * h ^ 4 := by
      have : h ≤ h ^ 4 := by
        calc h = h ^ 1 := (Nat.pow_one h).symm
          _ ≤ h ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    calc
      3 * (160 * h ^ 4) ^ m + 3 * h / 2 + 2
        ≤ 3 * (160 * h ^ 4) ^ (2 * h - 6) + (160 * h ^ 4) ^ (2 * h - 6) := by omega
      _ = (160 * h ^ 4) ^ (2 * h - 6) * 4 := by ring
      _ ≤ (160 * h ^ 4) ^ (2 * h - 6) * 160 ^ 6 := Nat.mul_le_mul_left _ h160_6
      _ ≤ 2 ^ (15 * h) * h ^ (8 * h) := hsplit

end

end MinorDecomp
