module

public import MinorDecomp.Society.OrderedBags
public import MinorDecomp.Flow.Corollaries
public import MinorDecomp.Wram.Induced
public import Mathlib.Data.Nat.Log
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical foundations for the Word-RAM algorithm of Lemma 11.1

This file provides the pure mathematical definitions and lemmas bridging the Word-RAM recursive
bisection algorithm for **Lemma 11.1 (Ordered bags under a depth bound)** (Section 11) to
`MinorDecomp/Society/OrderedBags.lean`, `MinorDecomp/Society/Uncrossing.lean`,
`MinorDecomp/Flow/Corollaries.lean`, and `MinorDecomp/Wram/Induced.lean`.

## Contents
* **Local child subgraphs and renumbering**: `ordMarkB`, `ordEdgePredA`, `ordEdgePredB`,
  `ordChildGraphA`, `ordChildGraphB`, `ordChildOrigV`, `ordMapIds`, together with vertex/edge
  sum bounds (`n₁ + n₂ = n + |S| ≤ n + d` and `m₁ + m₂ ≤ m`) and isomorphism/min-cut transfer
  (`minCut_subGraph_le`).
* **Recursive invariants**: `OrdCutInv` (every prefix–suffix split has min-cut `≤ d` in the local
  graph `H`) and `OrdResult` (the output lists `Ds, Ps` of global vertices form a valid path
  decomposition `B_i = D_i ∪̇ P_i` with `D_i = {y_i} ∪ leftAdhesion ∪ rightAdhesion`, end-set
  coverage, and adhesion `≤ d`).
* **Base case, uncrossing transfer, and combination**: `ordResult_leaf`, `ordCutInv_left`,
  `ordCutInv_right`, `ordResult_combine`, `ordCutInv_of_society`, and `ordResult_top_to_lemma_11_1`.
* **Potential, time, and space recurrences**: `ordPot`, `ordPot_split`, `ordPot_le_log`,
  `ordRecSpace`, `orderedBagsSpace`, and `orderedBagsCostShape` proving the exact
  `O((d + 1)(n + m + (d + 1)t) log(t + 1))` running-time bound.
-/

@[expose] public section

namespace MinorDecomp

open MinorDecomp.Wram MinorDecomp.Flow

/-! ## Local child subgraphs and renumbering -/

/-- The `0/1` mark list of length `n` for side `B = (Finset.range n \ A) ∪ S` built from
`markA` (marking `A`) and `markS` (marking `S`). -/
def ordMarkB (markA markS : List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map fun u => if markA.getD u 0 = 0 ∨ markS.getD u 0 ≠ 0 then 1 else 0

/-- Edge predicate for left child `H_A`: both ends in `A` and not both in `S`. -/
def ordEdgePredA (markA markS : List ℕ) (e : ℕ × ℕ) : Bool :=
  markPred markA e.1 && markPred markA e.2 && !(markPred markS e.1 && markPred markS e.2)

/-- Edge predicate for right child `H_B`: not both ends in `A` and not both in `S`.
Under a valid cut split `(A, B)` with `S = A ∩ B`, for every edge `e ∈ H.edges` this holds iff
both ends lie in `B` and not both in `S`. -/
def ordEdgePredB (markA markS : List ℕ) (e : ℕ × ℕ) : Bool :=
  !(markPred markA e.1 && markPred markA e.2) && !(markPred markS e.1 && markPred markS e.2)

/-- The renumbered left child graph `H_A = H[A] - E(S)` on `0, …, |A| - 1`. -/
def ordChildGraphA (H : Graph) (markA markS : List ℕ) : Graph :=
  subGraph H (markPred markA) (ordEdgePredA markA markS)

/-- The renumbered right child graph `H_B = H[B] - E(S)` on `0, …, |B| - 1`. -/
def ordChildGraphB (H : Graph) (markA markS : List ℕ) : Graph :=
  subGraph H (markPred (ordMarkB markA markS H.n)) (ordEdgePredB markA markS)

/-- Original global vertex IDs for a child subgraph marked by `mark`. -/
def ordChildOrigV (origV mark : List ℕ) (n : ℕ) : List ℕ :=
  (subOrigV n (markPred mark)).map fun u => origV.getD u 0

/-- Renumber a list of local parent vertices into child local indices using `mark`. -/
def ordMapIds (mark xs : List ℕ) : List ℕ :=
  xs.map fun u => subNewId (markPred mark) u

/-- Global bags `B_i = (D_i ++ P_i).toFinset` reconstructed from retained lists `Ds` and private
lists `Ps`. -/
def ordBagsOf (Ds Ps : List (List ℕ)) : List (Finset ℕ) :=
  List.zipWith (fun D P => (D ++ P).toFinset) Ds Ps

/-! ## Basic properties of `ordMarkB`, child graphs, and renumbering -/

lemma length_ordMarkB (markA markS : List ℕ) (n : ℕ) : (ordMarkB markA markS n).length = n := by
  simp [ordMarkB]

lemma ordMarkB_getD (markA markS : List ℕ) {n u : ℕ} (hu : u < n) :
    (ordMarkB markA markS n).getD u 0 =
      if markA.getD u 0 = 0 ∨ markS.getD u 0 ≠ 0 then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [length_ordMarkB]; exact hu)]
  simp [ordMarkB]

lemma markPred_eq_true_iff {M : List ℕ} {v : ℕ} :
    markPred M v = true ↔ M.getD v 0 ≠ 0 := by
  simp [markPred]

lemma list_toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext x; simp

lemma mem_subOrigV_markPred_iff {n : ℕ} {M : List ℕ} {A : Finset ℕ}
    (hM : ∀ v < n, M.getD v 0 ≠ 0 ↔ v ∈ A) {u : ℕ} :
    u ∈ subOrigV n (markPred M) ↔ u < n ∧ u ∈ A := by
  rw [mem_subOrigV_iff, markPred_eq_true_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hM u h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hM u h1).mpr h2⟩⟩

lemma subOrigV_toFinset_eq {n : ℕ} {M : List ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range n) (hM : ∀ v < n, M.getD v 0 ≠ 0 ↔ v ∈ A) :
    (subOrigV n (markPred M)).toFinset = A := by
  ext u
  rw [List.mem_toFinset, mem_subOrigV_markPred_iff hM]
  exact ⟨And.right, fun hu => ⟨Finset.mem_range.mp (hA hu), hu⟩⟩

lemma subOrigV_length_eq_card {n : ℕ} {M : List ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range n) (hM : ∀ v < n, M.getD v 0 ≠ 0 ↔ v ∈ A) :
    (subOrigV n (markPred M)).length = A.card := by
  rw [← subOrigV_toFinset_eq hA hM, List.toFinset_card_of_nodup (subOrigV_nodup n _)]

lemma ordMarkB_spec {n : ℕ} {markA markS : List ℕ} {A S : Finset ℕ}
    (hA : ∀ v < n, markA.getD v 0 ≠ 0 ↔ v ∈ A)
    (hS : ∀ v < n, markS.getD v 0 ≠ 0 ↔ v ∈ S) :
    ∀ v < n, (ordMarkB markA markS n).getD v 0 ≠ 0 ↔ v ∈ (Finset.range n \ A) ∪ S := by
  intro v hv
  rw [ordMarkB_getD markA markS hv]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range, hv, true_and]
  have h1 := hA v hv
  have h2 := hS v hv
  split_ifs with h
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    rcases h with h0 | hs
    · exact Or.inl (fun ha => h1.mpr ha h0)
    · exact Or.inr (h2.mp hs)
  · simp only [ne_eq, not_true_eq_false, false_iff, not_or]
    push Not at h
    exact ⟨fun hna => hna (h1.mp h.1), fun hs => h2.mpr hs h.2⟩

lemma ordEdgePredA_iff {H : Graph} {markA markS : List ℕ} {A S : Finset ℕ}
    (hA : ∀ v < H.n, markA.getD v 0 ≠ 0 ↔ v ∈ A)
    (hS : ∀ v < H.n, markS.getD v 0 ≠ 0 ↔ v ∈ S)
    {e : ℕ × ℕ} (he1 : e.1 < H.n) (he2 : e.2 < H.n) :
    ordEdgePredA markA markS e = true ↔ e.1 ∈ A ∧ e.2 ∈ A ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S) := by
  simp only [ordEdgePredA, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    markPred, decide_eq_true_eq, decide_eq_false_iff_not, not_not]
  have hA1 := hA e.1 he1; have hA2 := hA e.2 he2
  have hS1 := hS e.1 he1; have hS2 := hS e.2 he2
  tauto

lemma ordEdgePredB_iff_of_isCutSplit {H : Graph} (hH : H.IsValid)
    {markA markS : List ℕ} {X Z A B S : Finset ℕ}
    (hsplit : H.IsCutSplit (Finset.range H.n) X Z A B) (hS_eq : A ∩ B = S)
    (hA : ∀ v < H.n, markA.getD v 0 ≠ 0 ↔ v ∈ A)
    (hS : ∀ v < H.n, markS.getD v 0 ≠ 0 ↔ v ∈ S)
    {e : ℕ × ℕ} (he : e ∈ H.edges) :
    ordEdgePredB markA markS e = true ↔ e.1 ∈ B ∧ e.2 ∈ B ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S) := by
  have ⟨he1, he2⟩ := hH e he
  have h1V : e.1 ∈ A ∪ B := hsplit.1.symm ▸ Finset.mem_range.mpr he1
  have h2V : e.2 ∈ A ∪ B := hsplit.1.symm ▸ Finset.mem_range.mpr he2
  simp only [ordEdgePredB, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    markPred, decide_eq_false_iff_not, not_not]
  have hA1 := hA e.1 he1; have hA2 := hA e.2 he2
  have hS1 := hS e.1 he1; have hS2 := hS e.2 he2
  constructor
  · rintro ⟨hnotA, hnotS⟩
    have hnotA' : e.1 ∉ A ∨ e.2 ∉ A := by tauto
    have hnotS' : ¬ (e.1 ∈ S ∧ e.2 ∈ S) := by tauto
    refine ⟨?_, ?_, hnotS'⟩
    · rcases Finset.mem_union.mp h1V with h1A | h1B
      · by_cases h1B' : e.1 ∈ B
        · exact h1B'
        · exfalso
          rcases hnotA' with h1nA | h2nA
          · exact h1nA h1A
          · have h2B : e.2 ∈ B := (Finset.mem_union.mp h2V).resolve_left h2nA
            have hne : e.1 ≠ e.2 := fun h => h2nA (h ▸ h1A)
            exact hsplit.2.2.2.1 e.1 (Finset.mem_sdiff.mpr ⟨h1A, h1B'⟩)
              e.2 (Finset.mem_sdiff.mpr ⟨h2B, h2nA⟩) ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact h1B
    · rcases Finset.mem_union.mp h2V with h2A | h2B
      · by_cases h2B' : e.2 ∈ B
        · exact h2B'
        · exfalso
          rcases hnotA' with h1nA | h2nA
          · have h1B : e.1 ∈ B := (Finset.mem_union.mp h1V).resolve_left h1nA
            have hne : e.2 ≠ e.1 := fun h => h1nA (h ▸ h2A)
            exact hsplit.2.2.2.1 e.2 (Finset.mem_sdiff.mpr ⟨h2A, h2B'⟩)
              e.1 (Finset.mem_sdiff.mpr ⟨h1B, h1nA⟩) ⟨hne, e, he, Or.inr ⟨rfl, rfl⟩⟩
          · exact h2nA h2A
      · exact h2B
  · rintro ⟨h1B, h2B, hnotS⟩
    have hnotBothA : ¬ (e.1 ∈ A ∧ e.2 ∈ A) := by
      rintro ⟨h1A, h2A⟩
      apply hnotS
      rw [← hS_eq]
      exact ⟨Finset.mem_inter.mpr ⟨h1A, h1B⟩, Finset.mem_inter.mpr ⟨h2A, h2B⟩⟩
    tauto

lemma ordChildGraphA_isValid {H : Graph} (hH : H.IsValid) (markA markS : List ℕ) :
    (ordChildGraphA H markA markS).IsValid :=
  subGraph_isValid hH fun _ h => by
    simp only [ordEdgePredA, Bool.and_eq_true] at h
    exact h.1

lemma ordChildGraphB_isValid {H : Graph} (hH : H.IsValid)
    {markA markS : List ℕ} {X Z A B S : Finset ℕ}
    (hsplit : H.IsCutSplit (Finset.range H.n) X Z A B) (hS_eq : A ∩ B = S)
    (hA : ∀ v < H.n, markA.getD v 0 ≠ 0 ↔ v ∈ A)
    (hS : ∀ v < H.n, markS.getD v 0 ≠ 0 ↔ v ∈ S) :
    (ordChildGraphB H markA markS).IsValid := by
  intro e he
  simp only [ordChildGraphB, subGraph, subEdges, List.mem_map, mem_subOrigE_iff] at he
  rcases he with ⟨j, ⟨hj, hQ⟩, rfl⟩
  have hmem : H.edges.getD j (0, 0) ∈ H.edges := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have ⟨h1, h2⟩ := hH _ hmem
  have hB := (ordEdgePredB_iff_of_isCutSplit hH hsplit hS_eq hA hS hmem).mp hQ
  have hB_eq : B = (Finset.range H.n \ A) ∪ S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · intro hvB
      by_cases hvA : v ∈ A
      · exact Or.inr (hS_eq ▸ Finset.mem_inter.mpr ⟨hvA, hvB⟩)
      · exact Or.inl ⟨Finset.mem_range.mp (hsplit.1 ▸ Finset.mem_union_right A hvB), hvA⟩
    · rintro (⟨hv, hvnA⟩ | hvS)
      · exact (Finset.mem_union.mp (hsplit.1.symm ▸ Finset.mem_range.mpr hv)).resolve_left hvnA
      · exact (Finset.mem_inter.mp (hS_eq.symm ▸ hvS)).2
  have hp1 : markPred (ordMarkB markA markS H.n) (H.edges.getD j (0, 0)).1 = true := by
    rw [markPred_eq_true_iff, ordMarkB_spec hA hS _ h1, ← hB_eq]; exact hB.1
  have hp2 : markPred (ordMarkB markA markS H.n) (H.edges.getD j (0, 0)).2 = true := by
    rw [markPred_eq_true_iff, ordMarkB_spec hA hS _ h2, ← hB_eq]; exact hB.2.1
  exact ⟨subNewId_lt h1 hp1, subNewId_lt h2 hp2⟩

lemma ordChildGraph_n_sum {H : Graph} {markA markS : List ℕ} {X Z A B S : Finset ℕ}
    (hsplit : H.IsCutSplit (Finset.range H.n) X Z A B) (hS_eq : A ∩ B = S)
    (hA : ∀ v < H.n, markA.getD v 0 ≠ 0 ↔ v ∈ A)
    (hS : ∀ v < H.n, markS.getD v 0 ≠ 0 ↔ v ∈ S) :
    (ordChildGraphA H markA markS).n + (ordChildGraphB H markA markS).n = H.n + S.card := by
  have hAV : A ⊆ Finset.range H.n := by rw [← hsplit.1]; exact Finset.subset_union_left
  have hBV : B ⊆ Finset.range H.n := by rw [← hsplit.1]; exact Finset.subset_union_right
  have hB_eq : B = (Finset.range H.n \ A) ∪ S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · intro hvB
      by_cases hvA : v ∈ A
      · exact Or.inr (hS_eq ▸ Finset.mem_inter.mpr ⟨hvA, hvB⟩)
      · exact Or.inl ⟨Finset.mem_range.mp (hBV hvB), hvA⟩
    · rintro (⟨hv, hvnA⟩ | hvS)
      · exact (Finset.mem_union.mp (hsplit.1.symm ▸ Finset.mem_range.mpr hv)).resolve_left hvnA
      · exact (Finset.mem_inter.mp (hS_eq.symm ▸ hvS)).2
  have hnA : (ordChildGraphA H markA markS).n = A.card :=
    subOrigV_length_eq_card hAV hA
  have hnB : (ordChildGraphB H markA markS).n = B.card :=
    subOrigV_length_eq_card hBV (fun v hv => hB_eq ▸ ordMarkB_spec hA hS v hv)
  rw [hnA, hnB, ← hS_eq, ← Finset.card_union_add_card_inter, hsplit.1, Finset.card_range]

lemma ordChildGraph_m_sum (H : Graph) (markA markS : List ℕ) :
    (ordChildGraphA H markA markS).m + (ordChildGraphB H markA markS).m ≤ H.m := by
  simp only [ordChildGraphA, ordChildGraphB, subGraph_m, subOrigE]
  have hdisj : ∀ l : List ℕ,
      (l.filter fun j => ordEdgePredA markA markS (H.edges.getD j (0, 0))).length +
      (l.filter fun j => ordEdgePredB markA markS (H.edges.getD j (0, 0))).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hA : ordEdgePredA markA markS (H.edges.getD j (0, 0)) <;>
      cases hB : ordEdgePredB markA markS (H.edges.getD j (0, 0))
      · simp only [Bool.false_eq_true, ↓reduceIte]; wr_omega
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; wr_omega
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; wr_omega
      · exfalso
        simp only [ordEdgePredA, ordEdgePredB, Bool.and_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff] at hA hB
        rcases hB.1 with h | h
        · rw [h] at hA; exact Bool.false_ne_true hA.1.1
        · rw [h] at hA; exact Bool.false_ne_true hA.1.2
  simpa using hdisj (List.range H.m)

lemma ordChildOrigV_length (origV mark : List ℕ) (n : ℕ) :
    (ordChildOrigV origV mark n).length = (subOrigV n (markPred mark)).length := by
  simp [ordChildOrigV]

lemma ordChildOrigV_nodup {origV mark : List ℕ} {n : ℕ}
    (hlen : origV.length = n) (hnd : origV.Nodup) :
    (ordChildOrigV origV mark n).Nodup := by
  unfold ordChildOrigV
  rw [List.nodup_map_iff_inj_on (subOrigV_nodup n (markPred mark))]
  intro x hx y hy hxy
  have hx' : x < origV.length := hlen ▸ (mem_subOrigV_iff.mp hx).1
  have hy' : y < origV.length := hlen ▸ (mem_subOrigV_iff.mp hy).1
  rw [List.getD_eq_getElem _ _ hx', List.getD_eq_getElem _ _ hy'] at hxy
  exact (List.Nodup.getElem_inj_iff hnd).mp hxy

lemma ordChildOrigV_getD_subNewId {origV mark : List ℕ} {n u : ℕ}
    (hu : u < n) (hp : markPred mark u = true) :
    (ordChildOrigV origV mark n).getD (subNewId (markPred mark) u) 0 = origV.getD u 0 := by
  have hlt := subNewId_lt hu hp
  rw [ordChildOrigV, List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hlt, subOrigV_getD_subNewId hu hp]

lemma ordChildOrigV_toFinset {origV mark : List ℕ} {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range n) (hM : ∀ v < n, mark.getD v 0 ≠ 0 ↔ v ∈ A) :
    (ordChildOrigV origV mark n).toFinset = A.image (fun u => origV.getD u 0) := by
  rw [ordChildOrigV, list_toFinset_map, subOrigV_toFinset_eq hA hM]

lemma ordMapIds_length (mark xs : List ℕ) : (ordMapIds mark xs).length = xs.length := by
  simp [ordMapIds]

lemma ordMapIds_lt {mark xs : List ℕ} {n : ℕ}
    (hxs : ∀ u ∈ xs, u < n ∧ markPred mark u = true) :
    ∀ v ∈ ordMapIds mark xs, v < (subOrigV n (markPred mark)).length := by
  intro v hv
  simp only [ordMapIds, List.mem_map] at hv
  rcases hv with ⟨u, hu, rfl⟩
  exact subNewId_lt (hxs u hu).1 (hxs u hu).2

lemma ordMapIds_nodup {mark xs : List ℕ} {n : ℕ} (hnd : xs.Nodup)
    (hxs : ∀ u ∈ xs, u < n ∧ markPred mark u = true) :
    (ordMapIds mark xs).Nodup := by
  unfold ordMapIds
  rw [List.nodup_map_iff_inj_on hnd]
  intro x hx y hy hxy
  have h1 := subOrigV_getD_subNewId (hxs x hx).1 (hxs x hx).2
  have h2 := subOrigV_getD_subNewId (hxs y hy).1 (hxs y hy).2
  rw [← h1, hxy, h2]

lemma ordMapIds_map_origV {origV mark xs : List ℕ} {n : ℕ}
    (hxs : ∀ u ∈ xs, u < n ∧ markPred mark u = true) :
    (ordMapIds mark xs).map (fun v => (ordChildOrigV origV mark n).getD v 0) =
      xs.map (fun u => origV.getD u 0) := by
  rw [ordMapIds, List.map_map]
  refine List.map_congr_left fun u hu => ?_
  exact ordChildOrigV_getD_subNewId (hxs u hu).1 (hxs u hu).2

/-! ## Min-cut transfer through vertex renumbering -/

/-- Renumbering a subgraph `subGraph H P Q` whose edges lie in `H'` does not increase minimum
vertex cuts: `minCut` of the renumbered terminal sets in `subGraph H P Q` is at most `minCut`
of the original terminal sets in `H'`. -/
theorem minCut_subGraph_le {H H' : Graph} {P : ℕ → Bool} {Q : ℕ × ℕ → Bool}
    {A X Z : Finset ℕ}
    (hH : H.IsValid) (hH'n : H'.n = H.n)
    (hA : A ⊆ Finset.range H.n)
    (hPA : ∀ v < H.n, P v = true ↔ v ∈ A)
    (hQP : ∀ e ∈ H.edges, Q e = true → P e.1 = true ∧ P e.2 = true)
    (hQH' : ∀ e ∈ H.edges, Q e = true → e ∈ H'.edges)
    (hXA : X ⊆ A) (hZA : Z ⊆ A) :
    (subGraph H P Q).minCut (X.image (subNewId P)) (Z.image (subNewId P)) ≤ H'.minCut X Z := by
  obtain ⟨T, hT_sep, hT_card⟩ := H'.exists_minCut_separator X Z
  let T' : Finset ℕ := (T ∩ A).image (subNewId P)
  have hcard : T'.card ≤ T.card :=
    le_trans Finset.card_image_le (Finset.card_le_card Finset.inter_subset_left)
  have hsep : (subGraph H P Q).SeparatesComponents
      (X.image (subNewId P)) (Z.image (subNewId P)) T' := by
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
      have hvA : v ∈ A := (Finset.mem_inter.mp hv).2
      have hv_lt : v < H.n := Finset.mem_range.mp (hA hvA)
      exact Finset.mem_range.mpr (subNewId_lt hv_lt ((hPA v hv_lt).mpr hvA))
    · intro u hu hu_lt v hv hv_lt hreach
      have huX' := (Finset.mem_sdiff.mp hu).1
      have huT := (Finset.mem_sdiff.mp hu).2
      have hvZ' := (Finset.mem_sdiff.mp hv).1
      have hvT := (Finset.mem_sdiff.mp hv).2
      rcases Finset.mem_image.mp huX' with ⟨x, hxX, rfl⟩
      rcases Finset.mem_image.mp hvZ' with ⟨z, hzZ, rfl⟩
      have hx_lt : x < H.n := Finset.mem_range.mp (hA (hXA hxX))
      have hz_lt : z < H.n := Finset.mem_range.mp (hA (hZA hzZ))
      have hxP : P x = true := (hPA x hx_lt).mpr (hXA hxX)
      have hzP : P z = true := (hPA z hz_lt).mpr (hZA hzZ)
      have hxT : x ∉ T := fun h => huT (Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨h, hXA hxX⟩, rfl⟩)
      have hzT : z ∉ T := fun h => hvT (Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨h, hZA hzZ⟩, rfl⟩)
      obtain ⟨w⟩ := hreach
      have hliftV : ∀ {i : ℕ}, i < (subGraph H P Q).n → i ∉ T' →
          (subOrigV H.n P).getD i 0 < H'.n ∧ (subOrigV H.n P).getD i 0 ∉ T := by
        intro i hi hiT'
        obtain ⟨hvu, hvP⟩ := subOrigV_getD_lt_and_pred hi
        refine ⟨hH'n ▸ hvu, fun hmemT => hiT' ?_⟩
        have hvA : (subOrigV H.n P).getD i 0 ∈ A := (hPA _ hvu).mp hvP
        refine Finset.mem_image.mpr ⟨(subOrigV H.n P).getD i 0, Finset.mem_inter.mpr ⟨hmemT, hvA⟩, ?_⟩
        exact subNewId_subOrigV_getD hi
      have hadj_lift : ∀ {i j : ℕ}, (subGraph H P Q).adj.Adj i j →
          H'.adj.Adj ((subOrigV H.n P).getD i 0) ((subOrigV H.n P).getD j 0) := by
        intro i j ⟨hne, e', he', hjoin⟩
        simp only [subGraph, subEdges, List.mem_map, mem_subOrigE_iff] at he'
        rcases he' with ⟨k, ⟨hk, hQ⟩, rfl⟩
        have hmem : H.edges.getD k (0, 0) ∈ H.edges := by
          rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        have ⟨h1, h2⟩ := hH _ hmem
        have ⟨hp1, hp2⟩ := hQP _ hmem hQ
        have hlt1 : subNewId P (H.edges.getD k (0, 0)).1 < (subGraph H P Q).n := subNewId_lt h1 hp1
        have hlt2 : subNewId P (H.edges.getD k (0, 0)).2 < (subGraph H P Q).n := subNewId_lt h2 hp2
        have ⟨hi, hj⟩ : i < (subGraph H P Q).n ∧ j < (subGraph H P Q).n := by
          rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hlt1, hlt2⟩
          · exact ⟨hlt2, hlt1⟩
        refine ⟨?_, H.edges.getD k (0, 0), hQH' _ hmem hQ, ?_⟩
        · intro heq
          apply hne
          have hni := subNewId_subOrigV_getD hi
          have hnj := subNewId_subOrigV_getD hj
          rw [← hni, heq, hnj]
        · rcases hjoin with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · left
            rw [← h1', ← h2', subOrigV_getD_subNewId h1 hp1, subOrigV_getD_subNewId h2 hp2]
            exact ⟨rfl, rfl⟩
          · right
            rw [← h1', ← h2', subOrigV_getD_subNewId h1 hp1, subOrigV_getD_subNewId h2 hp2]
            exact ⟨rfl, rfl⟩
      have hwalk : ∀ {a b : {i : ℕ // i < (subGraph H P Q).n ∧ i ∉ T'}},
          ((subGraph H P Q).adj.induce {i | i < (subGraph H P Q).n ∧ i ∉ T'}).Walk a b →
          (H'.adj.induce {w | w < H'.n ∧ w ∉ T}).Reachable
            ⟨(subOrigV H.n P).getD a.1 0, hliftV a.2.1 a.2.2⟩
            ⟨(subOrigV H.n P).getD b.1 0, hliftV b.2.1 b.2.2⟩ := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a c b hac rest ih =>
          have hadj : (H'.adj.induce {w | w < H'.n ∧ w ∉ T}).Adj
              ⟨(subOrigV H.n P).getD a.1 0, hliftV a.2.1 a.2.2⟩
              ⟨(subOrigV H.n P).getD c.1 0, hliftV c.2.1 c.2.2⟩ := hadj_lift hac
          exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) ih
      exact hT_sep.2 x (Finset.mem_sdiff.mpr ⟨hxX, hxT⟩) (hH'n ▸ hx_lt)
        z (Finset.mem_sdiff.mpr ⟨hzZ, hzT⟩) (hH'n ▸ hz_lt) (by
          have hr := hwalk w
          have heq1 : (⟨(subOrigV H.n P).getD (subNewId P x) 0, hliftV hu_lt huT⟩ :
              {w : ℕ // w < H'.n ∧ w ∉ T}) = ⟨x, hH'n ▸ hx_lt, hxT⟩ :=
            Subtype.ext (subOrigV_getD_subNewId hx_lt hxP)
          have heq2 : (⟨(subOrigV H.n P).getD (subNewId P z) 0, hliftV hv_lt hvT⟩ :
              {w : ℕ // w < H'.n ∧ w ∉ T}) = ⟨z, hH'n ▸ hz_lt, hzT⟩ :=
            Subtype.ext (subOrigV_getD_subNewId hz_lt hzP)
          rwa [heq1, heq2] at hr)
  exact le_trans ((subGraph H P Q).minCut_le_of_separatesComponents hsep) (le_trans hcard (le_of_eq hT_card))

/-! ## Recursive invariants `OrdCutInv` and `OrdResult` -/

/-- Cut-bound invariant on a local recursive call `(H, Y, L, R)`: every split `I ++ J = Y` into
nonempty prefix and suffix has minimum `(L ∪ I, J ∪ R)`-cut at most `d` in `H`. -/
def OrdCutInv (d : ℕ) (H : Graph) (Y L R : List ℕ) : Prop :=
  ∀ I J : List ℕ, I ≠ [] → J ≠ [] → I ++ J = Y →
    H.minCut (L.toFinset ∪ I.toFinset) (J.toFinset ∪ R.toFinset) ≤ d

/-- Inductive postcondition for a recursive call on `(H, origV, Y, L, R)` returning retained lists
`Ds` and private lists `Ps` (in global vertex IDs via `f u := origV.getD u 0`). -/
def OrdResult (d : ℕ) (H : Graph) (origV Y L R : List ℕ) (Ds Ps : List (List ℕ)) : Prop :=
  let f : ℕ → ℕ := fun u => origV.getD u 0
  let Bs := ordBagsOf Ds Ps
  Ds.length = Y.length ∧
  Ps.length = Y.length ∧
  (∀ i : Fin Y.length,
    (Ds.getD i.1 []).Nodup ∧
    (Ps.getD i.1 []).Nodup ∧
    Disjoint (Ds.getD i.1 []).toFinset (Ps.getD i.1 []).toFinset) ∧
  (∀ i : Fin Y.length, Bs.getD i.1 ∅ ⊆ origV.toFinset) ∧
  (∀ u < H.n, ∃ i : Fin Y.length, f u ∈ Bs.getD i.1 ∅) ∧
  (∀ e ∈ H.edges, ∃ i : Fin Y.length, f e.1 ∈ Bs.getD i.1 ∅ ∧ f e.2 ∈ Bs.getD i.1 ∅) ∧
  (∀ v, ∀ i j l : Fin Y.length, i ≤ j → j ≤ l →
    v ∈ Bs.getD i.1 ∅ → v ∈ Bs.getD l.1 ∅ → v ∈ Bs.getD j.1 ∅) ∧
  (∀ i : Fin Y.length, f Y[i] ∈ Bs.getD i.1 ∅) ∧
  (0 < Y.length → (L.map f).toFinset ⊆ Bs.getD 0 ∅) ∧
  (0 < Y.length → (R.map f).toFinset ⊆ Bs.getD (Y.length - 1) ∅) ∧
  PathAdhesionAtMost Bs d ∧
  (∀ i : Fin Y.length,
    (Ds.getD i.1 []).toFinset =
      {f Y[i]} ∪
      (if i.1 = 0 then (L.map f).toFinset else Bs.getD (i.1 - 1) ∅ ∩ Bs.getD i.1 ∅) ∪
      (if i.1 + 1 = Y.length then (R.map f).toFinset else Bs.getD i.1 ∅ ∩ Bs.getD (i.1 + 1) ∅))

/-! ## Helper lemmas on `ordBagsOf` -/

lemma ordBagsOf_length {Ds Ps : List (List ℕ)} (h : Ds.length = Ps.length) :
    (ordBagsOf Ds Ps).length = Ds.length := by
  simp [ordBagsOf, h]

lemma ordBagsOf_append {Ds₁ Ps₁ Ds₂ Ps₂ : List (List ℕ)} (h : Ds₁.length = Ps₁.length) :
    ordBagsOf (Ds₁ ++ Ds₂) (Ps₁ ++ Ps₂) = ordBagsOf Ds₁ Ps₁ ++ ordBagsOf Ds₂ Ps₂ := by
  unfold ordBagsOf
  exact List.zipWith_append (h := h)

lemma ordBagsOf_getD {Ds Ps : List (List ℕ)} (h : Ds.length = Ps.length) {i : ℕ} (hi : i < Ds.length) :
    (ordBagsOf Ds Ps).getD i ∅ = (Ds.getD i [] ++ Ps.getD i []).toFinset := by
  rw [List.getD_eq_getElem _ _ (by rw [ordBagsOf_length h]; exact hi),
    List.getD_eq_getElem Ds [] hi, List.getD_eq_getElem Ps [] (by wr_omega)]
  simp [ordBagsOf]

/-! ## Leaf case of `OrdResult` -/

lemma ordResult_leaf {d : ℕ} {H : Graph} {origV Y L R markD : List ℕ}
    (hH : H.IsValid) (hov_len : origV.length = H.n) (hov_nd : origV.Nodup)
    (hY_len : Y.length = 1) (hY_lt : ∀ y ∈ Y, y < H.n)
    (hL_lt : ∀ v ∈ L, v < H.n) (hR_lt : ∀ v ∈ R, v < H.n)
    (hM : ∀ u < H.n, markD.getD u 0 ≠ 0 ↔ u = Y.getD 0 0 ∨ u ∈ L ∨ u ∈ R) :
    OrdResult d H origV Y L R
      [(subOrigV H.n (markPred markD)).map (fun u => origV.getD u 0)]
      [(subOrigV H.n (fun u => !markPred markD u)).map (fun u => origV.getD u 0)] := by
  wr_set f : ℕ → ℕ := fun u => origV.getD u 0
  wr_set D₀ := (subOrigV H.n (markPred markD)).map f
  wr_set P₀ := (subOrigV H.n (fun u => !markPred markD u)).map f
  have hf_inj : ∀ u < H.n, ∀ v < H.n, f u = f v → u = v := by
    intro u hu v hv heq
    dsimp only [f] at heq
    rw [List.getD_eq_getElem _ _ (hov_len ▸ hu), List.getD_eq_getElem _ _ (hov_len ▸ hv)] at heq
    exact (List.Nodup.getElem_inj_iff hov_nd).mp heq
  have hD_nd : D₀.Nodup := by
    rw [List.nodup_map_iff_inj_on (subOrigV_nodup H.n _)]
    intro x hx y hy hxy
    exact hf_inj x (mem_subOrigV_iff.mp hx).1 y (mem_subOrigV_iff.mp hy).1 hxy
  have hP_nd : P₀.Nodup := by
    rw [List.nodup_map_iff_inj_on (subOrigV_nodup H.n _)]
    intro x hx y hy hxy
    exact hf_inj x (mem_subOrigV_iff.mp hx).1 y (mem_subOrigV_iff.mp hy).1 hxy
  have hdisj : Disjoint D₀.toFinset P₀.toFinset := by
    rw [Finset.disjoint_left]
    intro v hvD hvP
    simp only [D₀, P₀, List.mem_toFinset, List.mem_map, mem_subOrigV_iff] at hvD hvP
    rcases hvD with ⟨x, ⟨hx, hxm⟩, rfl⟩
    rcases hvP with ⟨y, ⟨hy, hym⟩, hxy⟩
    have hEq := hf_inj y hy x hx hxy
    subst hEq
    simp [hxm] at hym
  have hB0 : (D₀ ++ P₀).toFinset = origV.toFinset := by
    ext v
    simp only [D₀, P₀, List.mem_toFinset, List.mem_append, List.mem_map, mem_subOrigV_iff]
    constructor
    · rintro (⟨u, ⟨hu, _⟩, rfl⟩ | ⟨u, ⟨hu, _⟩, rfl⟩) <;>
        · dsimp only [f]; rw [List.getD_eq_getElem _ _ (hov_len ▸ hu)]; exact List.getElem_mem _
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨u, hu, rfl⟩
      have hu' : u < H.n := hov_len ▸ hu
      have hfu : f u = origV[u] := List.getD_eq_getElem _ _ hu
      cases hm : markPred markD u
      · exact Or.inr ⟨u, ⟨hu', by simp [hm]⟩, hfu⟩
      · exact Or.inl ⟨u, ⟨hu', hm⟩, hfu⟩
  have hBs : ordBagsOf [D₀] [P₀] = [origV.toFinset] := by
    simp only [ordBagsOf, List.zipWith_cons_cons, List.zipWith_nil_left, hB0]
  have hfu_mem : ∀ u < H.n, f u ∈ origV.toFinset := fun u hu => by
    rw [List.mem_toFinset]
    dsimp only [f]
    rw [List.getD_eq_getElem _ _ (hov_len ▸ hu)]
    exact List.getElem_mem _
  refine ⟨by simp [hY_len], by simp [hY_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi0 : i.1 = 0 := by wr_omega
    simp only [hi0, List.getD_cons_zero]
    exact ⟨hD_nd, hP_nd, hdisj⟩
  · intro i
    have hi0 : i.1 = 0 := by wr_omega
    simp only [hBs, hi0, List.getD_cons_zero]
    exact Finset.Subset.refl _
  · intro u hu
    refine ⟨⟨0, by wr_omega⟩, ?_⟩
    simp only [hBs, List.getD_cons_zero]
    exact hfu_mem u hu
  · intro e he
    refine ⟨⟨0, by wr_omega⟩, ?_⟩
    simp only [hBs, List.getD_cons_zero]
    exact ⟨hfu_mem e.1 (hH e he).1, hfu_mem e.2 (hH e he).2⟩
  · intro v i j l _ _ hi _
    have hi0 : i.1 = 0 := by wr_omega
    have hj0 : j.1 = 0 := by wr_omega
    simpa only [hi0, hj0] using hi
  · intro i
    have hi0 : i.1 = 0 := by wr_omega
    simp only [hBs, hi0, List.getD_cons_zero]
    exact hfu_mem Y[i] (hY_lt Y[i] (List.getElem_mem i.2))
  · intro _
    simp only [hBs, List.getD_cons_zero]
    intro v hv
    simp only [List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    exact hfu_mem u (hL_lt u hu)
  · intro _
    simp only [hBs, hY_len, Nat.sub_self, List.getD_cons_zero]
    intro v hv
    simp only [List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    exact hfu_mem u (hR_lt u hu)
  · intro i hi
    simp [hBs] at hi
  · intro i
    have hi0 : i.1 = 0 := by wr_omega
    have hi1 : 0 + 1 = Y.length := by wr_omega
    simp only [hi0, hi1, ↓reduceIte, List.getD_cons_zero]
    ext v
    simp only [D₀, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_map,
      mem_subOrigV_iff, markPred_eq_true_iff]
    have hY0 : Y[i] = Y.getD 0 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      simp only [Fin.getElem_fin, hi0]
    rw [hY0]
    constructor
    · rintro ⟨u, ⟨hu, hmu⟩, rfl⟩
      rcases (hM u hu).mp hmu with h1 | h2 | h3
      · exact Or.inl (Or.inl (congrArg f h1))
      · exact Or.inl (Or.inr ⟨u, h2, rfl⟩)
      · exact Or.inr ⟨u, h3, rfl⟩
    · rintro ((rfl | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
      · have h0lt : Y.getD 0 0 < H.n := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]
          exact hY_lt _ (List.getElem_mem (by wr_omega))
        exact ⟨Y.getD 0 0, ⟨h0lt, (hM _ h0lt).mpr (Or.inl rfl)⟩, rfl⟩
      · exact ⟨u, ⟨hL_lt u hu, (hM u (hL_lt u hu)).mpr (Or.inr (Or.inl hu))⟩, rfl⟩
      · exact ⟨u, ⟨hR_lt u hu, (hM u (hR_lt u hu)).mpr (Or.inr (Or.inr hu))⟩, rfl⟩

/-! ## Uncrossing transfer to renumbered children -/

lemma ordCutInv_left {d : ℕ} {H : Graph} {Y L R markA markS S_list : List ℕ}
    {A B : Finset ℕ}
    (hH : H.IsValid) (hY_ge : 2 ≤ Y.length) (hY_lt : ∀ y ∈ Y, y < H.n)
    (hL_lt : ∀ v ∈ L, v < H.n) (hR_lt : ∀ v ∈ R, v < H.n)
    (hcuts : OrdCutInv d H Y L R)
    (hsplit : H.IsCutSplit (Finset.range H.n)
      (L.toFinset ∪ (Y.take (Y.length / 2)).toFinset)
      ((Y.drop (Y.length / 2)).toFinset ∪ R.toFinset) A B)
    (hS_eq : A ∩ B = S_list.toFinset)
    (hA : ∀ v < H.n, markA.getD v 0 ≠ 0 ↔ v ∈ A)
    (hS : ∀ v < H.n, markS.getD v 0 ≠ 0 ↔ v ∈ S_list.toFinset) :
    OrdCutInv d (ordChildGraphA H markA markS)
      (ordMapIds markA (Y.take (Y.length / 2)))
      (ordMapIds markA L)
      (ordMapIds markA S_list) := by
  wr_set k := Y.length / 2
  wr_set I := Y.take k
  wr_set J := Y.drop k
  have hk_pos : 0 < k := by wr_omega
  have hk_lt : k < Y.length := by wr_omega
  have hI_ne : I ≠ [] := List.length_pos_iff.mp (by simp [I]; wr_omega)
  have hJ_ne : J ≠ [] := List.length_pos_iff.mp (by simp [J]; wr_omega)
  have hIJ : I ++ J = Y := List.take_append_drop k Y
  have hE : ∀ e ∈ H.edges, e.1 ∈ Finset.range H.n ∧ e.2 ∈ Finset.range H.n :=
    fun e he => ⟨Finset.mem_range.mpr (hH e he).1, Finset.mem_range.mpr (hH e he).2⟩
  have hAV : A ⊆ Finset.range H.n := by rw [← hsplit.1]; exact Finset.subset_union_left
  have hL_subV : L.toFinset ⊆ Finset.range H.n := fun v hv =>
    Finset.mem_range.mpr (hL_lt v (List.mem_toFinset.mp hv))
  have hR_subV : R.toFinset ⊆ Finset.range H.n := fun v hv =>
    Finset.mem_range.mpr (hR_lt v (List.mem_toFinset.mp hv))
  have hI_subV : I.toFinset ⊆ Finset.range H.n := fun v hv =>
    Finset.mem_range.mpr (hY_lt v (hIJ ▸ List.mem_append_left J (List.mem_toFinset.mp hv)))
  have hJ_subV : J.toFinset ⊆ Finset.range H.n := fun v hv =>
    Finset.mem_range.mpr (hY_lt v (hIJ ▸ List.mem_append_right I (List.mem_toFinset.mp hv)))
  have hXmV : L.toFinset ∪ I.toFinset ⊆ Finset.range H.n := Finset.union_subset hL_subV hI_subV
  have hYmV : J.toFinset ∪ R.toFinset ⊆ Finset.range H.n := Finset.union_subset hJ_subV hR_subV
  have hLA : L.toFinset ⊆ A := Finset.subset_union_left.trans hsplit.2.1
  have hIA : I.toFinset ⊆ A := Finset.subset_union_right.trans hsplit.2.1
  have hSA : S_list.toFinset ⊆ A := hS_eq ▸ Finset.inter_subset_left
  intro I₁' I₂' hI₁'_ne hI₂'_ne hI₁₂'
  -- Pull the split `I₁' ++ I₂' = ordMapIds markA I` back to `I₁ ++ I₂ = I`.
  wr_set m₁ := I₁'.length
  wr_set I₁ := I.take m₁
  wr_set I₂ := I.drop m₁
  have hm₁_len : I₁'.length + I₂'.length = I.length := by
    have := congrArg List.length hI₁₂'
    simp only [List.length_append, ordMapIds_length] at this
    exact this
  have hI₁_ne : I₁ ≠ [] := List.length_pos_iff.mp (by
    have := List.length_pos_iff.mpr hI₁'_ne; simp [I₁]; wr_omega)
  have hI₂_ne : I₂ ≠ [] := List.length_pos_iff.mp (by
    have := List.length_pos_iff.mpr hI₂'_ne; simp [I₂]; wr_omega)
  have hI₁₂ : I₁ ++ I₂ = I := List.take_append_drop m₁ I
  have hI₁'_eq : I₁' = ordMapIds markA I₁ := by
    have h := congrArg (List.take m₁) hI₁₂'
    rw [List.take_left, ordMapIds, ← List.map_take] at h
    exact h
  have hI₂'_eq : I₂' = ordMapIds markA I₂ := by
    have h := congrArg (List.drop m₁) hI₁₂'
    rw [List.drop_left, ordMapIds, ← List.map_drop] at h
    exact h
  have hI₁_sub : I₁.toFinset ⊆ I.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hI₁₂ ▸ List.mem_append_left I₂ (List.mem_toFinset.mp hv))
  have hI₂_sub : I₂.toFinset ⊆ I.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hI₁₂ ▸ List.mem_append_right I₁ (List.mem_toFinset.mp hv))
  have hpar : H.minCut (L.toFinset ∪ I₁.toFinset) (I₂.toFinset ∪ (J.toFinset ∪ R.toFinset)) ≤ d := by
    have h := hcuts I₁ (I₂ ++ J) hI₁_ne (by simp [hI₂_ne]) (by rw [← List.append_assoc, hI₁₂, hIJ])
    rwa [List.toFinset_append, Finset.union_assoc] at h
  have hunc : (H.restrictOmit A S_list.toFinset).minCut
      (L.toFinset ∪ I₁.toFinset) (I₂.toFinset ∪ S_list.toFinset) ≤ d := by
    have hu := uncrossing_left (H := H.restrictOmit A S_list.toFinset) (Finset.Subset.refl _) hE hXmV hYmV
      (Finset.union_subset_union_right hI₁_sub)
      (Finset.union_subset (hI₂_sub.trans hI_subV) hYmV)
      Finset.subset_union_right
      hsplit hAV (fun e he => Graph.restrictOmit_edges_in he)
      (fun _ _ _ _ hadj => Graph.restrictOmit_adj_le hadj)
      (Finset.union_subset (hI₂_sub.trans hIA) hSA)
      (Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (hS_eq ▸ Finset.subset_union_right))
    exact le_trans hu hpar
  -- Transfer via `minCut_subGraph_le`.
  have hXeq : (ordMapIds markA L).toFinset ∪ I₁'.toFinset =
      (L.toFinset ∪ I₁.toFinset).image (subNewId (markPred markA)) := by
    rw [hI₁'_eq, ordMapIds, ordMapIds, list_toFinset_map, list_toFinset_map, Finset.image_union]
  have hZeq : I₂'.toFinset ∪ (ordMapIds markA S_list).toFinset =
      (I₂.toFinset ∪ S_list.toFinset).image (subNewId (markPred markA)) := by
    rw [hI₂'_eq, ordMapIds, ordMapIds, list_toFinset_map, list_toFinset_map, Finset.image_union]
  rw [hXeq, hZeq]
  refine le_trans ?_ hunc
  exact minCut_subGraph_le hH rfl hAV
    (fun v hv => by rw [markPred_eq_true_iff]; exact hA v hv)
    (fun e _ hQ => by simp only [ordEdgePredA, Bool.and_eq_true] at hQ; exact hQ.1)
    (fun e he hQ => Graph.restrictOmit_edges_mem.mpr
      ⟨he, (ordEdgePredA_iff hA hS (hH e he).1 (hH e he).2).mp hQ⟩)
    (Finset.union_subset hLA (hI₁_sub.trans hIA))
    (Finset.union_subset (hI₂_sub.trans hIA) hSA)

lemma ordCutInv_right {d : ℕ} {H : Graph} {Y L R markA markS S_list : List ℕ}
    {A B : Finset ℕ}
    (hH : H.IsValid) (hY_ge : 2 ≤ Y.length) (hY_lt : ∀ y ∈ Y, y < H.n)
    (hL_lt : ∀ v ∈ L, v < H.n) (hR_lt : ∀ v ∈ R, v < H.n)
    (hcuts : OrdCutInv d H Y L R)
    (hsplit : H.IsCutSplit (Finset.range H.n)
      (L.toFinset ∪ (Y.take (Y.length / 2)).toFinset)
      ((Y.drop (Y.length / 2)).toFinset ∪ R.toFinset) A B)
    (hS_eq : A ∩ B = S_list.toFinset)
    (hA : ∀ v < H.n, markA.getD v 0 ≠ 0 ↔ v ∈ A)
    (hS : ∀ v < H.n, markS.getD v 0 ≠ 0 ↔ v ∈ S_list.toFinset) :
    OrdCutInv d (ordChildGraphB H markA markS)
      (ordMapIds (ordMarkB markA markS H.n) (Y.drop (Y.length / 2)))
      (ordMapIds (ordMarkB markA markS H.n) S_list)
      (ordMapIds (ordMarkB markA markS H.n) R) := by
  wr_set k := Y.length / 2
  wr_set I := Y.take k
  wr_set J := Y.drop k
  wr_set mB := ordMarkB markA markS H.n
  have hk_pos : 0 < k := by wr_omega
  have hk_lt : k < Y.length := by wr_omega
  have hI_ne : I ≠ [] := List.length_pos_iff.mp (by simp [I]; wr_omega)
  have hJ_ne : J ≠ [] := List.length_pos_iff.mp (by simp [J]; wr_omega)
  have hIJ : I ++ J = Y := List.take_append_drop k Y
  have hE : ∀ e ∈ H.edges, e.1 ∈ Finset.range H.n ∧ e.2 ∈ Finset.range H.n :=
    fun e he => ⟨Finset.mem_range.mpr (hH e he).1, Finset.mem_range.mpr (hH e he).2⟩
  have hBV : B ⊆ Finset.range H.n := by rw [← hsplit.1]; exact Finset.subset_union_right
  have hB_eq : B = (Finset.range H.n \ A) ∪ S_list.toFinset := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · intro hvB
      by_cases hvA : v ∈ A
      · exact Or.inr (hS_eq ▸ Finset.mem_inter.mpr ⟨hvA, hvB⟩)
      · exact Or.inl ⟨Finset.mem_range.mp (hBV hvB), hvA⟩
    · rintro (⟨hv, hvnA⟩ | hvS)
      · exact (Finset.mem_union.mp (hsplit.1.symm ▸ Finset.mem_range.mpr hv)).resolve_left hvnA
      · exact (Finset.mem_inter.mp (hS_eq.symm ▸ hvS)).2
  have hmB : ∀ v < H.n, mB.getD v 0 ≠ 0 ↔ v ∈ B := fun v hv => hB_eq ▸ ordMarkB_spec hA hS v hv
  have hL_subV : L.toFinset ⊆ Finset.range H.n := fun v hv =>
    Finset.mem_range.mpr (hL_lt v (List.mem_toFinset.mp hv))
  have hR_subV : R.toFinset ⊆ Finset.range H.n := fun v hv =>
    Finset.mem_range.mpr (hR_lt v (List.mem_toFinset.mp hv))
  have hI_subV : I.toFinset ⊆ Finset.range H.n := fun v hv =>
    Finset.mem_range.mpr (hY_lt v (hIJ ▸ List.mem_append_left J (List.mem_toFinset.mp hv)))
  have hJ_subV : J.toFinset ⊆ Finset.range H.n := fun v hv =>
    Finset.mem_range.mpr (hY_lt v (hIJ ▸ List.mem_append_right I (List.mem_toFinset.mp hv)))
  have hXmV : L.toFinset ∪ I.toFinset ⊆ Finset.range H.n := Finset.union_subset hL_subV hI_subV
  have hYmV : J.toFinset ∪ R.toFinset ⊆ Finset.range H.n := Finset.union_subset hJ_subV hR_subV
  have hJB : J.toFinset ⊆ B := Finset.subset_union_left.trans hsplit.2.2.1
  have hRB : R.toFinset ⊆ B := Finset.subset_union_right.trans hsplit.2.2.1
  have hSB : S_list.toFinset ⊆ B := hS_eq ▸ Finset.inter_subset_right
  intro J₁' J₂' hJ₁'_ne hJ₂'_ne hJ₁₂'
  wr_set m₁ := J₁'.length
  wr_set J₁ := J.take m₁
  wr_set J₂ := J.drop m₁
  have hm₁_len : J₁'.length + J₂'.length = J.length := by
    have := congrArg List.length hJ₁₂'
    simp only [List.length_append, ordMapIds_length] at this
    exact this
  have hJ₁_ne : J₁ ≠ [] := List.length_pos_iff.mp (by
    have := List.length_pos_iff.mpr hJ₁'_ne; simp [J₁]; wr_omega)
  have hJ₂_ne : J₂ ≠ [] := List.length_pos_iff.mp (by
    have := List.length_pos_iff.mpr hJ₂'_ne; simp [J₂]; wr_omega)
  have hJ₁₂ : J₁ ++ J₂ = J := List.take_append_drop m₁ J
  have hJ₁'_eq : J₁' = ordMapIds mB J₁ := by
    have h := congrArg (List.take m₁) hJ₁₂'
    rw [List.take_left, ordMapIds, ← List.map_take] at h
    exact h
  have hJ₂'_eq : J₂' = ordMapIds mB J₂ := by
    have h := congrArg (List.drop m₁) hJ₁₂'
    rw [List.drop_left, ordMapIds, ← List.map_drop] at h
    exact h
  have hJ₁_sub : J₁.toFinset ⊆ J.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hJ₁₂ ▸ List.mem_append_left J₂ (List.mem_toFinset.mp hv))
  have hJ₂_sub : J₂.toFinset ⊆ J.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hJ₁₂ ▸ List.mem_append_right J₁ (List.mem_toFinset.mp hv))
  have hpar : H.minCut ((L.toFinset ∪ I.toFinset) ∪ J₁.toFinset) (J₂.toFinset ∪ R.toFinset) ≤ d := by
    have h := hcuts (I ++ J₁) J₂ (by simp [hI_ne]) hJ₂_ne (by rw [List.append_assoc, hJ₁₂, hIJ])
    rwa [List.toFinset_append, ← Finset.union_assoc] at h
  have hunc : (H.restrictOmit B S_list.toFinset).minCut
      (S_list.toFinset ∪ J₁.toFinset) (J₂.toFinset ∪ R.toFinset) ≤ d := by
    have hu := uncrossing_right (H := H.restrictOmit B S_list.toFinset) (Finset.Subset.refl _) hE hXmV hYmV
      (Finset.union_subset hXmV (hJ₁_sub.trans hJ_subV))
      Finset.subset_union_left
      (Finset.union_subset_union_left hJ₂_sub)
      hsplit hBV (fun e he => Graph.restrictOmit_edges_in he)
      (fun _ _ _ _ hadj => Graph.restrictOmit_adj_le hadj)
      (Finset.union_subset hSB (hJ₁_sub.trans hJB))
      (Finset.union_subset
        (hS_eq ▸ Finset.subset_union_right)
        (Finset.subset_union_right.trans Finset.subset_union_left))
    exact le_trans hu hpar
  have hXeq : (ordMapIds mB S_list).toFinset ∪ J₁'.toFinset =
      (S_list.toFinset ∪ J₁.toFinset).image (subNewId (markPred mB)) := by
    rw [hJ₁'_eq, ordMapIds, ordMapIds, list_toFinset_map, list_toFinset_map, Finset.image_union]
  have hZeq : J₂'.toFinset ∪ (ordMapIds mB R).toFinset =
      (J₂.toFinset ∪ R.toFinset).image (subNewId (markPred mB)) := by
    rw [hJ₂'_eq, ordMapIds, ordMapIds, list_toFinset_map, list_toFinset_map, Finset.image_union]
  rw [hXeq, hZeq]
  refine le_trans ?_ hunc
  exact minCut_subGraph_le hH rfl hBV
    (fun v hv => by rw [markPred_eq_true_iff]; exact hmB v hv)
    (fun e he hQ => by
      have hB' := (ordEdgePredB_iff_of_isCutSplit hH hsplit hS_eq hA hS he).mp hQ
      exact ⟨(markPred_eq_true_iff.mpr ((hmB _ (hH e he).1).mpr hB'.1)),
        (markPred_eq_true_iff.mpr ((hmB _ (hH e he).2).mpr hB'.2.1))⟩)
    (fun e he hQ => Graph.restrictOmit_edges_mem.mpr
      ⟨he, (ordEdgePredB_iff_of_isCutSplit hH hsplit hS_eq hA hS he).mp hQ⟩)
    (Finset.union_subset hSB (hJ₁_sub.trans hJB))
    (Finset.union_subset (hJ₂_sub.trans hJB) hRB)

/-! ## Combining child `OrdResult`s across a cut split -/

private lemma pathAdhesionAtMost_append {BsL BsR : List (Finset ℕ)} {d : ℕ}
    (hLpos : 0 < BsL.length) (hRpos : 0 < BsR.length)
    (hadhL : PathAdhesionAtMost BsL d) (hadhR : PathAdhesionAtMost BsR d)
    (hjoin : (BsL.getD (BsL.length - 1) ∅ ∩ BsR.getD 0 ∅).card ≤ d) :
    PathAdhesionAtMost (BsL ++ BsR) d := by
  intro i hi
  have hlen : (BsL ++ BsR).length = BsL.length + BsR.length := List.length_append
  by_cases hlt : i + 1 < BsL.length
  · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
    exact hadhL i hlt
  · by_cases hge : BsL.length ≤ i
    · rw [List.getElem_append_right hge, List.getElem_append_right (by wr_omega)]
      have hidx : i + 1 - BsL.length = (i - BsL.length) + 1 := by wr_omega
      have hRlt : (i - BsL.length) + 1 < BsR.length := by wr_omega
      simpa only [hidx] using hadhR (i - BsL.length) hRlt
    · have hi_eq : i = BsL.length - 1 := by wr_omega
      have hi1_eq : BsL.length - 1 + 1 - BsL.length = 0 := by wr_omega
      rw [List.getElem_append_left (by wr_omega), List.getElem_append_right (by wr_omega)]
      simp only [hi_eq, hi1_eq]
      rwa [List.getD_eq_getElem BsL ∅ (by wr_omega), List.getD_eq_getElem BsR ∅ hRpos] at hjoin

private lemma ordResult_combine_retained {k : ℕ} {Y L R S_list : List ℕ}
    {DsL PsL DsR PsR : List (List ℕ)} {f : ℕ → ℕ}
    (hk_pos : 0 < k) (hk_lt : k < Y.length)
    (hDL_len : DsL.length = k) (hPL_len : PsL.length = k)
    (hBsL_len : (ordBagsOf DsL PsL).length = k)
    (hjoin : (ordBagsOf DsL PsL).getD (k - 1) ∅ ∩ (ordBagsOf DsR PsR).getD 0 ∅ =
      (S_list.map f).toFinset)
    (hD_eqL : ∀ i < k, (DsL.getD i []).toFinset =
      {f (Y.getD i 0)} ∪
      (if i = 0 then (L.map f).toFinset else (ordBagsOf DsL PsL).getD (i - 1) ∅ ∩ (ordBagsOf DsL PsL).getD i ∅) ∪
      (if i + 1 = k then (S_list.map f).toFinset else (ordBagsOf DsL PsL).getD i ∅ ∩ (ordBagsOf DsL PsL).getD (i + 1) ∅))
    (hD_eqR : ∀ j < Y.length - k, (DsR.getD j []).toFinset =
      {f (Y.getD (k + j) 0)} ∪
      (if j = 0 then (S_list.map f).toFinset else (ordBagsOf DsR PsR).getD (j - 1) ∅ ∩ (ordBagsOf DsR PsR).getD j ∅) ∪
      (if j + 1 = Y.length - k then (R.map f).toFinset else (ordBagsOf DsR PsR).getD j ∅ ∩ (ordBagsOf DsR PsR).getD (j + 1) ∅)) :
    ∀ i : Fin Y.length,
      ((DsL ++ DsR).getD i.1 []).toFinset =
        {f Y[i]} ∪
        (if i.1 = 0 then (L.map f).toFinset
          else (ordBagsOf (DsL ++ DsR) (PsL ++ PsR)).getD (i.1 - 1) ∅ ∩
            (ordBagsOf (DsL ++ DsR) (PsL ++ PsR)).getD i.1 ∅) ∪
        (if i.1 + 1 = Y.length then (R.map f).toFinset
          else (ordBagsOf (DsL ++ DsR) (PsL ++ PsR)).getD i.1 ∅ ∩
            (ordBagsOf (DsL ++ DsR) (PsL ++ PsR)).getD (i.1 + 1) ∅) := by
  have hBs_eq : ordBagsOf (DsL ++ DsR) (PsL ++ PsR) = ordBagsOf DsL PsL ++ ordBagsOf DsR PsR :=
    ordBagsOf_append (by wr_omega)
  have hL : ∀ j < k, (ordBagsOf (DsL ++ DsR) (PsL ++ PsR)).getD j ∅ = (ordBagsOf DsL PsL).getD j ∅ := by
    intro j hj; rw [hBs_eq, List.getD_append _ _ _ _ (by wr_omega)]
  have hR : ∀ j, k ≤ j → (ordBagsOf (DsL ++ DsR) (PsL ++ PsR)).getD j ∅ = (ordBagsOf DsR PsR).getD (j - k) ∅ := by
    intro j hj; rw [hBs_eq, List.getD_append_right _ _ _ _ (by wr_omega), hBsL_len]
  intro i
  have hYi : Y.getD i.1 0 = Y[i] := List.getD_eq_getElem Y 0 i.2
  by_cases hi : i.1 < k
  · rw [List.getD_append _ _ _ _ (by wr_omega), hD_eqL i.1 hi, hYi]
    congr 1
    · congr 1
      split_ifs with h0
      · rfl
      · rw [hL (i.1 - 1) (by wr_omega), hL i.1 hi]
    · by_cases hlastL : i.1 + 1 = k
      · have hnotY : ¬ (i.1 + 1 = Y.length) := by wr_omega
        simp only [hnotY, ↓reduceIte]
        simp only [hlastL, ↓reduceIte]
        have hi_eq : i.1 = k - 1 := by wr_omega
        rw [hi_eq, hL (k - 1) (by wr_omega), hR k le_rfl, Nat.sub_self, hjoin]
      · have hnotY : ¬ (i.1 + 1 = Y.length) := by wr_omega
        simp only [hlastL, hnotY, ↓reduceIte]
        rw [hL i.1 hi, hL (i.1 + 1) (by wr_omega)]
  · have hi_ge : k ≤ i.1 := Nat.le_of_not_lt hi
    rw [List.getD_append_right _ _ _ _ (by wr_omega), hDL_len, hD_eqR (i.1 - k) (by wr_omega),
      Nat.add_sub_cancel' hi_ge, hYi]
    congr 1
    · congr 1
      by_cases hfirstR : i.1 - k = 0
      · have hne0 : i.1 ≠ 0 := by wr_omega
        have hik : i.1 = k := by wr_omega
        simp only [hfirstR, hne0, ↓reduceIte]
        rw [hik, hL (k - 1) (by wr_omega), hR k le_rfl, Nat.sub_self, hjoin]
      · have hne0 : i.1 ≠ 0 := by wr_omega
        simp only [hfirstR, hne0, ↓reduceIte]
        rw [hR (i.1 - 1) (by wr_omega), hR i.1 hi_ge, show i.1 - 1 - k = i.1 - k - 1 by wr_omega]
    · have hiff : i.1 - k + 1 = Y.length - k ↔ i.1 + 1 = Y.length := by wr_omega
      by_cases hlastR : i.1 + 1 = Y.length
      · simp only [hiff.mpr hlastR, hlastR, ↓reduceIte]
      · simp only [mt hiff.mp hlastR, hlastR, ↓reduceIte]
        rw [hR i.1 hi_ge, hR (i.1 + 1) (by wr_omega), show i.1 + 1 - k = i.1 - k + 1 by wr_omega]

lemma ordResult_combine {d : ℕ} {H : Graph} {origV Y L R markA markS S_list : List ℕ}
    {A B : Finset ℕ} {DsL PsL DsR PsR : List (List ℕ)}
    (hH : H.IsValid) (hov_len : origV.length = H.n) (hov_nd : origV.Nodup)
    (hY_ge : 2 ≤ Y.length) (hY_lt : ∀ y ∈ Y, y < H.n)
    (hL_lt : ∀ v ∈ L, v < H.n) (hR_lt : ∀ v ∈ R, v < H.n)
    (hsplit : H.IsCutSplit (Finset.range H.n)
      (L.toFinset ∪ (Y.take (Y.length / 2)).toFinset)
      ((Y.drop (Y.length / 2)).toFinset ∪ R.toFinset) A B)
    (hS_eq : A ∩ B = S_list.toFinset)
    (hS_card : S_list.toFinset.card ≤ d)
    (hA : ∀ v < H.n, markA.getD v 0 ≠ 0 ↔ v ∈ A)
    (hS : ∀ v < H.n, markS.getD v 0 ≠ 0 ↔ v ∈ S_list.toFinset)
    (hResL : OrdResult d (ordChildGraphA H markA markS)
      (ordChildOrigV origV markA H.n)
      (ordMapIds markA (Y.take (Y.length / 2)))
      (ordMapIds markA L)
      (ordMapIds markA S_list) DsL PsL)
    (hResR : OrdResult d (ordChildGraphB H markA markS)
      (ordChildOrigV origV (ordMarkB markA markS H.n) H.n)
      (ordMapIds (ordMarkB markA markS H.n) (Y.drop (Y.length / 2)))
      (ordMapIds (ordMarkB markA markS H.n) S_list)
      (ordMapIds (ordMarkB markA markS H.n) R) DsR PsR) :
    OrdResult d H origV Y L R (DsL ++ DsR) (PsL ++ PsR) := by
  wr_set k := Y.length / 2
  wr_set I := Y.take k
  wr_set J := Y.drop k
  wr_set mB := ordMarkB markA markS H.n
  wr_set f : ℕ → ℕ := fun u => origV.getD u 0
  wr_set fA : ℕ → ℕ := fun u => (ordChildOrigV origV markA H.n).getD u 0
  wr_set fB : ℕ → ℕ := fun u => (ordChildOrigV origV mB H.n).getD u 0
  wr_set BsL := ordBagsOf DsL PsL
  wr_set BsR := ordBagsOf DsR PsR
  wr_set Bs := ordBagsOf (DsL ++ DsR) (PsL ++ PsR)
  have hk_pos : 0 < k := by wr_omega
  have hk_lt : k < Y.length := by wr_omega
  have hI_len : I.length = k := by simp [I]; wr_omega
  have hJ_len : J.length = Y.length - k := by simp [J]
  have hIJ : I ++ J = Y := List.take_append_drop k Y
  have hAV : A ⊆ Finset.range H.n := by rw [← hsplit.1]; exact Finset.subset_union_left
  have hBV : B ⊆ Finset.range H.n := by rw [← hsplit.1]; exact Finset.subset_union_right
  have hB_eq : B = (Finset.range H.n \ A) ∪ S_list.toFinset := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · intro hvB
      by_cases hvA : v ∈ A
      · exact Or.inr (hS_eq ▸ Finset.mem_inter.mpr ⟨hvA, hvB⟩)
      · exact Or.inl ⟨Finset.mem_range.mp (hBV hvB), hvA⟩
    · rintro (⟨hv, hvnA⟩ | hvS)
      · exact (Finset.mem_union.mp (hsplit.1.symm ▸ Finset.mem_range.mpr hv)).resolve_left hvnA
      · exact (Finset.mem_inter.mp (hS_eq.symm ▸ hvS)).2
  have hmB : ∀ v < H.n, mB.getD v 0 ≠ 0 ↔ v ∈ B := fun v hv => hB_eq ▸ ordMarkB_spec hA hS v hv
  have hLA : L.toFinset ⊆ A := Finset.subset_union_left.trans hsplit.2.1
  have hIA : I.toFinset ⊆ A := Finset.subset_union_right.trans hsplit.2.1
  have hJB : J.toFinset ⊆ B := Finset.subset_union_left.trans hsplit.2.2.1
  have hRB : R.toFinset ⊆ B := Finset.subset_union_right.trans hsplit.2.2.1
  have hSA : S_list.toFinset ⊆ A := hS_eq ▸ Finset.inter_subset_left
  have hSB : S_list.toFinset ⊆ B := hS_eq ▸ Finset.inter_subset_right
  have hS_lt : ∀ v ∈ S_list, v < H.n := fun v hv =>
    Finset.mem_range.mp (hAV (hSA (List.mem_toFinset.mpr hv)))
  -- Unpack `hResL` and `hResR`.
  rcases hResL with ⟨hDL_len, hPL_len, hndL, hsubL, hcovL, hedgeL, hintL, hsiteL, hL_first, hS_last, hadhL, hD_eqL⟩
  rcases hResR with ⟨hDR_len, hPR_len, hndR, hsubR, hcovR, hedgeR, hintR, hsiteR, hS_first, hR_last, hadhR, hD_eqR⟩
  rw [ordMapIds_length, hI_len] at hDL_len hPL_len
  rw [ordMapIds_length, hJ_len] at hDR_len hPR_len
  have hBsL_len : BsL.length = k := by rw [ordBagsOf_length (by wr_omega), hDL_len]
  have hBsR_len : BsR.length = Y.length - k := by rw [ordBagsOf_length (by wr_omega), hDR_len]
  have hBs_eq : Bs = BsL ++ BsR := ordBagsOf_append (by wr_omega)
  have hBs_len : Bs.length = Y.length := by rw [hBs_eq, List.length_append, hBsL_len, hBsR_len]; wr_omega
  -- Global image sets for `A`, `B`, `S`, `L`, `R`.
  have hovA_fin : (ordChildOrigV origV markA H.n).toFinset = A.image f :=
    ordChildOrigV_toFinset hAV hA
  have hovB_fin : (ordChildOrigV origV mB H.n).toFinset = B.image f :=
    ordChildOrigV_toFinset hBV hmB
  have hov_fin : origV.toFinset = (Finset.range H.n).image f := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨u, hu, rfl⟩
      exact ⟨u, hov_len ▸ hu, List.getD_eq_getElem _ _ hu⟩
    · rintro ⟨u, hu, rfl⟩
      dsimp only [f]; rw [List.getD_eq_getElem _ _ (hov_len ▸ hu)]; exact List.getElem_mem _
  have hf_inj : ∀ u < H.n, ∀ v < H.n, f u = f v → u = v := by
    intro u hu v hv heq
    dsimp only [f] at heq
    rw [List.getD_eq_getElem _ _ (hov_len ▸ hu), List.getD_eq_getElem _ _ (hov_len ▸ hv)] at heq
    exact (List.Nodup.getElem_inj_iff hov_nd).mp heq
  have hAB_inter_img : A.image f ∩ B.image f = (S_list.map f).toFinset := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨u, huA, rfl⟩, ⟨w, hwB, hwu⟩⟩
      have huw := hf_inj w (Finset.mem_range.mp (hBV hwB)) u (Finset.mem_range.mp (hAV huA)) hwu
      subst huw
      have hwS : w ∈ S_list.toFinset := hS_eq ▸ Finset.mem_inter.mpr ⟨huA, hwB⟩
      exact ⟨w, List.mem_toFinset.mp hwS, rfl⟩
    · rintro ⟨u, huS, rfl⟩
      have huS' : u ∈ S_list.toFinset := List.mem_toFinset.mpr huS
      exact ⟨⟨u, hSA huS', rfl⟩, ⟨u, hSB huS', rfl⟩⟩
  have hL_map : (ordMapIds markA L).map fA = L.map f :=
    ordMapIds_map_origV fun u hu =>
      ⟨hL_lt u hu, markPred_eq_true_iff.mpr ((hA u (hL_lt u hu)).mpr (hLA (List.mem_toFinset.mpr hu)))⟩
  have hSA_map : (ordMapIds markA S_list).map fA = S_list.map f :=
    ordMapIds_map_origV fun u hu =>
      ⟨hS_lt u hu, markPred_eq_true_iff.mpr ((hA u (hS_lt u hu)).mpr (hSA (List.mem_toFinset.mpr hu)))⟩
  have hSB_map : (ordMapIds mB S_list).map fB = S_list.map f :=
    ordMapIds_map_origV fun u hu =>
      ⟨hS_lt u hu, markPred_eq_true_iff.mpr ((hmB u (hS_lt u hu)).mpr (hSB (List.mem_toFinset.mpr hu)))⟩
  have hR_map : (ordMapIds mB R).map fB = R.map f :=
    ordMapIds_map_origV fun u hu =>
      ⟨hR_lt u hu, markPred_eq_true_iff.mpr ((hmB u (hR_lt u hu)).mpr (hRB (List.mem_toFinset.mpr hu)))⟩
  have hI_map : (ordMapIds markA I).map fA = I.map f :=
    ordMapIds_map_origV fun u hu =>
      ⟨hY_lt u (hIJ ▸ List.mem_append_left J hu),
        markPred_eq_true_iff.mpr ((hA u (hY_lt u (hIJ ▸ List.mem_append_left J hu))).mpr
          (hIA (List.mem_toFinset.mpr hu)))⟩
  have hJ_map : (ordMapIds mB J).map fB = J.map f :=
    ordMapIds_map_origV fun u hu =>
      ⟨hY_lt u (hIJ ▸ List.mem_append_right I hu),
        markPred_eq_true_iff.mpr ((hmB u (hY_lt u (hIJ ▸ List.mem_append_right I hu))).mpr
          (hJB (List.mem_toFinset.mpr hu)))⟩
  have hS_last' : (S_list.map f).toFinset ⊆ BsL.getD (k - 1) ∅ := by
    have h := hS_last (by rw [ordMapIds_length, hI_len]; wr_omega)
    rwa [hSA_map, ordMapIds_length, hI_len] at h
  have hS_first' : (S_list.map f).toFinset ⊆ BsR.getD 0 ∅ := by
    have h := hS_first (by rw [ordMapIds_length, hJ_len]; wr_omega)
    rwa [hSB_map] at h
  -- Join adhesion equals `(S_list.map f).toFinset`.
  have hjoin_inter : BsL.getD (k - 1) ∅ ∩ BsR.getD 0 ∅ = (S_list.map f).toFinset := by
    apply Finset.Subset.antisymm
    · have h1 : BsL.getD (k - 1) ∅ ⊆ A.image f :=
        hovA_fin ▸ hsubL ⟨k - 1, by rw [ordMapIds_length, hI_len]; wr_omega⟩
      have h2 : BsR.getD 0 ∅ ⊆ B.image f :=
        hovB_fin ▸ hsubR ⟨0, by rw [ordMapIds_length, hJ_len]; wr_omega⟩
      exact (Finset.inter_subset_inter h1 h2).trans (le_of_eq hAB_inter_img)
    · exact Finset.subset_inter hS_last' hS_first'
  have hS_img_card : (S_list.map f).toFinset.card ≤ d := by
    rw [list_toFinset_map]
    exact le_trans Finset.card_image_le hS_card
  -- Helpers for indexing into `Bs = BsL ++ BsR`, `DsL ++ DsR`, `PsL ++ PsR`.
  have hBs_left : ∀ i < k, Bs.getD i ∅ = BsL.getD i ∅ := fun i hi => by
    rw [hBs_eq, List.getD_append _ _ _ _ (by wr_omega)]
  have hBs_right : ∀ i, k ≤ i → Bs.getD i ∅ = BsR.getD (i - k) ∅ := fun i hi => by
    rw [hBs_eq, List.getD_append_right _ _ _ _ (by wr_omega), hBsL_len]
  refine ⟨by rw [List.length_append, hDL_len, hDR_len]; wr_omega,
    by rw [List.length_append, hPL_len, hPR_len]; wr_omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Nodup` and `Disjoint`
    intro i
    by_cases hi : i.1 < k
    · rw [List.getD_append _ _ _ _ (by wr_omega), List.getD_append _ _ _ _ (by wr_omega)]
      exact hndL ⟨i.1, by rw [ordMapIds_length, hI_len]; exact hi⟩
    · rw [List.getD_append_right _ _ _ _ (by wr_omega), List.getD_append_right _ _ _ _ (by wr_omega),
        hDL_len, hPL_len]
      exact hndR ⟨i.1 - k, by rw [ordMapIds_length, hJ_len]; wr_omega⟩
  · -- `Bs.getD i ∅ ⊆ origV.toFinset`
    intro i
    by_cases hi : i.1 < k
    · rw [hBs_left i.1 hi]
      exact (hsubL ⟨i.1, by rw [ordMapIds_length, hI_len]; exact hi⟩).trans
        (by rw [hovA_fin, hov_fin]; exact Finset.image_subset_image hAV)
    · rw [hBs_right i.1 (Nat.le_of_not_lt hi)]
      exact (hsubR ⟨i.1 - k, by rw [ordMapIds_length, hJ_len]; wr_omega⟩).trans
        (by rw [hovB_fin, hov_fin]; exact Finset.image_subset_image hBV)
  · -- Vertex coverage
    intro u hu
    have huAB : u ∈ A ∪ B := hsplit.1.symm ▸ Finset.mem_range.mpr hu
    rcases Finset.mem_union.mp huAB with huA | huB
    · have hp : markPred markA u = true := markPred_eq_true_iff.mpr ((hA u hu).mpr huA)
      have hu_lt : subNewId (markPred markA) u < (ordChildGraphA H markA markS).n :=
        subNewId_lt hu hp
      obtain ⟨i, hi⟩ := hcovL _ hu_lt
      have hi_lt : i.1 < k := by simpa only [ordMapIds_length, hI_len] using i.2
      refine ⟨⟨i.1, by wr_omega⟩, ?_⟩
      rw [hBs_left i.1 hi_lt]
      simpa only [fA, ordChildOrigV_getD_subNewId hu hp] using hi
    · have hp : markPred mB u = true := markPred_eq_true_iff.mpr ((hmB u hu).mpr huB)
      have hu_lt : subNewId (markPred mB) u < (ordChildGraphB H markA markS).n :=
        subNewId_lt hu hp
      obtain ⟨j, hj⟩ := hcovR _ hu_lt
      have hj_lt : j.1 < Y.length - k := by simpa only [ordMapIds_length, hJ_len] using j.2
      refine ⟨⟨k + j.1, by wr_omega⟩, ?_⟩
      rw [hBs_right (k + j.1) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simpa only [fB, ordChildOrigV_getD_subNewId hu hp] using hj
  · -- Edge coverage
    intro e he
    have ⟨he1, he2⟩ := hH e he
    by_cases hbothS : e.1 ∈ S_list.toFinset ∧ e.2 ∈ S_list.toFinset
    · refine ⟨⟨k - 1, by wr_omega⟩, ?_, ?_⟩
      · rw [hBs_left (k - 1) (by wr_omega)]
        exact hS_last' (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e.1, List.mem_toFinset.mp hbothS.1, rfl⟩))
      · rw [hBs_left (k - 1) (by wr_omega)]
        exact hS_last' (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e.2, List.mem_toFinset.mp hbothS.2, rfl⟩))
    · by_cases hbothA : e.1 ∈ A ∧ e.2 ∈ A
      · have hQA : ordEdgePredA markA markS e = true :=
          (ordEdgePredA_iff hA hS he1 he2).mpr ⟨hbothA.1, hbothA.2, hbothS⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem he
        have he_memA : (subNewId (markPred markA) e.1, subNewId (markPred markA) e.2) ∈
            (ordChildGraphA H markA markS).edges := by
          simp only [ordChildGraphA, subGraph, subEdges, List.mem_map, mem_subOrigE_iff]
          refine ⟨idx, ⟨hidx, ?_⟩, ?_⟩
          · rw [List.getD_eq_getElem _ _ hidx, hidx_eq]; exact hQA
          · rw [List.getD_eq_getElem _ _ hidx, hidx_eq]
        obtain ⟨i, h1, h2⟩ := hedgeL _ he_memA
        have hi_lt : i.1 < k := by simpa only [ordMapIds_length, hI_len] using i.2
        have hp1 : markPred markA e.1 = true := markPred_eq_true_iff.mpr ((hA e.1 he1).mpr hbothA.1)
        have hp2 : markPred markA e.2 = true := markPred_eq_true_iff.mpr ((hA e.2 he2).mpr hbothA.2)
        refine ⟨⟨i.1, by wr_omega⟩, ?_, ?_⟩
        · rw [hBs_left i.1 hi_lt]; simpa only [fA, ordChildOrigV_getD_subNewId he1 hp1] using h1
        · rw [hBs_left i.1 hi_lt]; simpa only [fA, ordChildOrigV_getD_subNewId he2 hp2] using h2
      · have hQB : ordEdgePredB markA markS e = true := by
          simp only [ordEdgePredB, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            markPred, decide_eq_false_iff_not, not_not]
          constructor
          · by_cases h1 : e.1 ∈ A
            · right; exact not_ne_iff.mp fun h2 => hbothA ⟨h1, (hA e.2 he2).mp h2⟩
            · left; exact not_ne_iff.mp fun h1' => h1 ((hA e.1 he1).mp h1')
          · by_cases h1 : e.1 ∈ S_list.toFinset
            · right; exact not_ne_iff.mp fun h2 => hbothS ⟨h1, (hS e.2 he2).mp h2⟩
            · left; exact not_ne_iff.mp fun h1' => h1 ((hS e.1 he1).mp h1')
        have hbothB := (ordEdgePredB_iff_of_isCutSplit hH hsplit hS_eq hA hS he).mp hQB
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem he
        have he_memB : (subNewId (markPred mB) e.1, subNewId (markPred mB) e.2) ∈
            (ordChildGraphB H markA markS).edges := by
          simp only [ordChildGraphB, subGraph, subEdges, List.mem_map, mem_subOrigE_iff]
          refine ⟨idx, ⟨hidx, ?_⟩, ?_⟩
          · rw [List.getD_eq_getElem _ _ hidx, hidx_eq]; exact hQB
          · rw [List.getD_eq_getElem _ _ hidx, hidx_eq]
        obtain ⟨j, h1, h2⟩ := hedgeR _ he_memB
        have hj_lt : j.1 < Y.length - k := by
          simpa only [ordMapIds_length, hJ_len] using j.2
        have hp1 : markPred mB e.1 = true := markPred_eq_true_iff.mpr ((hmB e.1 he1).mpr hbothB.1)
        have hp2 : markPred mB e.2 = true := markPred_eq_true_iff.mpr ((hmB e.2 he2).mpr hbothB.2.1)
        refine ⟨⟨k + j.1, by wr_omega⟩, ?_, ?_⟩
        · rw [hBs_right (k + j.1) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          simpa only [fB, ordChildOrigV_getD_subNewId he1 hp1] using h1
        · rw [hBs_right (k + j.1) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          simpa only [fB, ordChildOrigV_getD_subNewId he2 hp2] using h2
  · -- Interval occurrence
    intro v i j l hij hjl hvi hvl
    by_cases hl : l.1 < k
    · have hi : i.1 < k := by wr_omega
      have hj : j.1 < k := by wr_omega
      rw [hBs_left i.1 hi] at hvi; rw [hBs_left l.1 hl] at hvl; rw [hBs_left j.1 hj]
      exact hintL v ⟨i.1, by rw [ordMapIds_length, hI_len]; wr_omega⟩
        ⟨j.1, by rw [ordMapIds_length, hI_len]; wr_omega⟩
        ⟨l.1, by rw [ordMapIds_length, hI_len]; wr_omega⟩ hij hjl hvi hvl
    · by_cases hi : k ≤ i.1
      · have hj : k ≤ j.1 := by wr_omega
        have hl' : k ≤ l.1 := by wr_omega
        rw [hBs_right i.1 hi] at hvi; rw [hBs_right l.1 hl'] at hvl; rw [hBs_right j.1 hj]
        exact hintR v ⟨i.1 - k, by rw [ordMapIds_length, hJ_len]; wr_omega⟩
          ⟨j.1 - k, by rw [ordMapIds_length, hJ_len]; wr_omega⟩
          ⟨l.1 - k, by rw [ordMapIds_length, hJ_len]; wr_omega⟩
          (by change i.1 - k ≤ j.1 - k; wr_omega)
          (by change j.1 - k ≤ l.1 - k; wr_omega) hvi hvl
      · have hi_lt : i.1 < k := Nat.lt_of_not_le hi
        have hl_ge : k ≤ l.1 := Nat.le_of_not_lt hl
        rw [hBs_left i.1 hi_lt] at hvi; rw [hBs_right l.1 hl_ge] at hvl
        have hvA : v ∈ A.image f := hovA_fin ▸ hsubL ⟨i.1, by rw [ordMapIds_length, hI_len]; exact hi_lt⟩ hvi
        have hvB : v ∈ B.image f := hovB_fin ▸ hsubR ⟨l.1 - k, by rw [ordMapIds_length, hJ_len]; wr_omega⟩ hvl
        have hvS : v ∈ (S_list.map f).toFinset := hAB_inter_img ▸ Finset.mem_inter.mpr ⟨hvA, hvB⟩
        by_cases hj : j.1 < k
        · rw [hBs_left j.1 hj]
          exact hintL v ⟨i.1, by rw [ordMapIds_length, hI_len]; wr_omega⟩
            ⟨j.1, by rw [ordMapIds_length, hI_len]; wr_omega⟩
            ⟨k - 1, by rw [ordMapIds_length, hI_len]; wr_omega⟩
            hij (by change j.1 ≤ k - 1; wr_omega) hvi (hS_last' hvS)
        · have hj_ge : k ≤ j.1 := Nat.le_of_not_lt hj
          rw [hBs_right j.1 hj_ge]
          exact hintR v ⟨0, by rw [ordMapIds_length, hJ_len]; wr_omega⟩
            ⟨j.1 - k, by rw [ordMapIds_length, hJ_len]; wr_omega⟩
            ⟨l.1 - k, by rw [ordMapIds_length, hJ_len]; wr_omega⟩
            (Nat.zero_le _) (by change j.1 - k ≤ l.1 - k; wr_omega) (hS_first' hvS) hvl
  · -- Society vertex containment
    intro i
    by_cases hi : i.1 < k
    · rw [hBs_left i.1 hi]
      have hs := hsiteL ⟨i.1, by rw [ordMapIds_length, hI_len]; exact hi⟩
      have hYi : fA ((ordMapIds markA I)[i.1]'(by rw [ordMapIds_length, hI_len]; exact hi)) = f Y[i] := by
        have h1 : ((ordMapIds markA I).map fA)[i.1]'(by rw [List.length_map, ordMapIds_length, hI_len]; exact hi) =
            (I.map f)[i.1]'(by rw [List.length_map, hI_len]; exact hi) := by simp [hI_map]
        simpa [I] using h1
      dsimp only [f, fA] at hYi ⊢
      simpa only [Fin.getElem_fin, hYi] using hs
    · have hi_ge : k ≤ i.1 := Nat.le_of_not_lt hi
      rw [hBs_right i.1 hi_ge]
      have hs := hsiteR ⟨i.1 - k, by rw [ordMapIds_length, hJ_len]; wr_omega⟩
      have hYi : fB ((ordMapIds mB J)[i.1 - k]'(by rw [ordMapIds_length, hJ_len]; wr_omega)) = f Y[i] := by
        have h1 : ((ordMapIds mB J).map fB)[i.1 - k]'(by rw [List.length_map, ordMapIds_length, hJ_len]; wr_omega) =
            (J.map f)[i.1 - k]'(by rw [List.length_map, hJ_len]; wr_omega) := by simp [hJ_map]
        simp only [List.getElem_map, J, List.getElem_drop, Fin.getElem_fin] at h1 ⊢
        have hidx : k + (i.1 - k) = i.1 := Nat.add_sub_cancel' hi_ge
        simpa only [hidx] using h1
      dsimp only [f, fB] at hYi ⊢
      simpa only [Fin.getElem_fin, hYi] using hs
  · -- Left end set `L ⊆ Bs[0]`
    intro _
    rw [hBs_left 0 hk_pos, ← hL_map]
    exact hL_first (by rw [ordMapIds_length, hI_len]; exact hk_pos)
  · -- Right end set `R ⊆ Bs[Y.length - 1]`
    intro _
    rw [hBs_right (Y.length - 1) (by wr_omega), ← hR_map]
    have hsub : Y.length - 1 - k = (ordMapIds mB J).length - 1 := by
      rw [ordMapIds_length, hJ_len]; wr_omega
    rw [hsub]
    exact hR_last (by rw [ordMapIds_length, hJ_len]; wr_omega)
  · -- `PathAdhesionAtMost Bs d`
    rw [ordBagsOf_append (by wr_omega : DsL.length = PsL.length)]
    exact pathAdhesionAtMost_append (hBsL_len.symm ▸ hk_pos)
      (by rw [ordBagsOf_length (by wr_omega), hDR_len]; wr_omega) hadhL hadhR (by
        rw [hBsL_len, hjoin_inter]; exact hS_img_card)
  · -- Exact retained bag identity for every `i`
    refine ordResult_combine_retained hk_pos hk_lt hDL_len hPL_len hBsL_len hjoin_inter ?_ ?_
    · intro i hi
      have hDL := hD_eqL ⟨i, by rw [ordMapIds_length, hI_len]; exact hi⟩
      have hYi : fA ((ordMapIds markA I)[i]'(by rw [ordMapIds_length, hI_len]; exact hi)) = f (Y.getD i 0) := by
        have h1 : ((ordMapIds markA I).map fA)[i]'(by rw [List.length_map, ordMapIds_length, hI_len]; exact hi) =
            (I.map f)[i]'(by rw [List.length_map, hI_len]; exact hi) := by simp [hI_map]
        rw [List.getD_eq_getElem Y 0 (by wr_omega)]
        simpa [I] using h1
      dsimp only [f, fA] at hYi hL_map hSA_map
      simpa only [Fin.getElem_fin, hYi, ordMapIds_length, hI_len, hL_map, hSA_map] using hDL
    · intro j hj
      have hDR := hD_eqR ⟨j, by rw [ordMapIds_length, hJ_len]; exact hj⟩
      have hYj : fB ((ordMapIds mB J)[j]'(by rw [ordMapIds_length, hJ_len]; exact hj)) = f (Y.getD (k + j) 0) := by
        have h1 : ((ordMapIds mB J).map fB)[j]'(by rw [List.length_map, ordMapIds_length, hJ_len]; exact hj) =
            (J.map f)[j]'(by rw [List.length_map, hJ_len]; exact hj) := by simp [hJ_map]
        rw [List.getD_eq_getElem Y 0 (by wr_omega)]
        simpa [J] using h1
      dsimp only [f, fB] at hYj hSB_map hR_map
      simpa only [Fin.getElem_fin, hYj, ordMapIds_length, hJ_len, hSB_map, hR_map] using hDR

/-! ## Top-level bridge to Lemma 11.1 -/

private lemma isIntervalPartition_of_append' {Ω I J : List ℕ} (hnd : Ω.Nodup)
    (hI : I ≠ []) (hJ : J ≠ []) (hIJ : I ++ J = Ω) :
    IsIntervalPartition Ω I.toFinset J.toFinset := by
  have hlen : I.length + J.length = Ω.length := by rw [← hIJ, List.length_append]
  have hΩ_pos : 0 < Ω.length := by have := List.length_pos_iff.mpr hI; wr_omega
  have hsegI : IsSegment Ω (I.toFinset : Set ℕ) := by
    refine ⟨0, I.length, by wr_omega, ?_⟩
    ext v
    simp only [Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      subst hIJ; exact List.getElem_append_left hj
    · rintro ⟨j, hj, rfl⟩
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      subst hIJ; rw [List.getElem_append_left hj]; exact List.getElem_mem hj
  have hsegJ : IsSegment Ω (J.toFinset : Set ℕ) := by
    refine ⟨I.length, J.length, by wr_omega, ?_⟩
    ext v
    simp only [Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      rw [Nat.mod_eq_of_lt (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      subst hIJ
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · rintro ⟨j, hj, rfl⟩
      rw [Nat.mod_eq_of_lt (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      subst hIJ
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact List.getElem_mem hj
  have hAne : I.toFinset.Nonempty := by
    cases I with | nil => exact (hI rfl).elim | cons a _ => exact ⟨a, by simp⟩
  have hBne : J.toFinset.Nonempty := by
    cases J with | nil => exact (hJ rfl).elim | cons b _ => exact ⟨b, by simp⟩
  have hdisj : Disjoint I.toFinset J.toFinset := by
    rw [Finset.disjoint_left]
    intro v hvI hvJ
    have hnd' : (I ++ J).Nodup := hIJ ▸ hnd
    exact (List.nodup_append.mp hnd').2.2 v (List.mem_toFinset.mp hvI) v
      (List.mem_toFinset.mp hvJ) rfl
  exact ⟨hsegI, hsegJ, hAne, hBne, hdisj, by rw [← List.toFinset_append, hIJ]⟩

/-- Any valid society of depth at most `d` satisfies `OrdCutInv` at the root (via Lemma 8.5). -/
theorem ordCutInv_of_society {F : Society} {d : ℕ} (hF : F.IsValid) (hd : F.depth ≤ d) :
    OrdCutInv d F.graph F.sites [] [] := by
  intro I J hI hJ hIJ
  simp only [List.toFinset_nil, Finset.empty_union, Finset.union_empty]
  have hpart := isIntervalPartition_of_append' hF.2.1 hI hJ hIJ
  have hle_max : F.graph.minCut I.toFinset J.toFinset ≤ F.maxIntervalCut :=
    le_csSup F.bddAbove_intervalCuts ⟨I.toFinset, J.toFinset, hpart, rfl⟩
  rw [← lemma_8_5 hF] at hle_max
  exact le_trans hle_max hd

/-- Full Lemma 11.1 consequence of a root `OrdResult`: the lists `Ds`, `Ps` and combined bags
`B_i = (D_i ++ P_i).toFinset` satisfy every structural conclusion of `lemma_11_1_ordered_bags`, with
`Ds[i]` duplicate-free of length `≤ 2d + 1` representing `D_i`, `Ps[i]` duplicate-free representing
`P_i`, and `Ds[i] ++ Ps[i]` duplicate-free representing `B_i`. -/
theorem ordResult_top_to_lemma_11_1 {F : Society} {d : ℕ} {Ds Ps : List (List ℕ)}
    (hF : F.IsValid) (hne : F.sites ≠ [])
    (hRes : OrdResult d F.graph (List.range F.graph.n) F.sites [] [] Ds Ps) :
    let B := ordBagsOf Ds Ps
    B.length = F.sites.length ∧
    F.graph.IsPathDecomposition B ∧
    (∀ i : Fin F.sites.length, F.sites[i] ∈ B.getD i.1 ∅) ∧
    PathAdhesionAtMost B d ∧
    (∀ i : Fin F.sites.length,
      (Ds.getD i.1 []).Nodup ∧
      (Ps.getD i.1 []).Nodup ∧
      (Ds.getD i.1 [] ++ Ps.getD i.1 []).Nodup ∧
      (Ds.getD i.1 []).toFinset = retainedBag F.sites B i.1 ∧
      (Ds.getD i.1 []).length ≤ 2 * d + 1 ∧
      (Ps.getD i.1 []).toFinset = privateBag F.sites B i.1 ∧
      (Ds.getD i.1 [] ++ Ps.getD i.1 []).toFinset = B.getD i.1 ∅) ∧
    (∀ i : Fin F.sites.length,
      retainedBag F.sites B i.1 = retainedSet F.sites B ∩ B.getD i.1 ∅) ∧
    (∀ i : Fin F.sites.length, (retainedBag F.sites B i.1).card ≤ 2 * d + 1) ∧
    (∀ i : Fin F.sites.length, ∀ v ∈ privateBag F.sites B i.1,
      ∀ j : Fin B.length, v ∈ B[j] → j.1 = i.1) ∧
    (∀ i : Fin F.sites.length,
      F.graph.openNbr (privateBag F.sites B i.1) ⊆ retainedBag F.sites B i.1) ∧
    (∀ v : ℕ, v ∈ retainedSet F.sites B ↔ ∃ i : Fin F.sites.length, v ∈ Ds.getD i.1 []) := by
  rcases hRes with ⟨hD_len, hP_len, hnd, hsub, hcov, hedge, hint, hsites, _, _, hadh, hD_eq⟩
  wr_set B := ordBagsOf Ds Ps
  have hB_len : B.length = F.sites.length := by rw [ordBagsOf_length (by wr_omega), hD_len]
  have hf_id : ∀ u < F.graph.n, (List.range F.graph.n).getD u 0 = u := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_range]
  have hrange_fin : (List.range F.graph.n).toFinset = Finset.range F.graph.n := by
    ext v; simp
  have hn_ne0 : F.graph.n ≠ 0 := by
    cases h : F.sites with
    | nil => exact (hne h).elim
    | cons y _ => have := hF.2.2 y (by simp [h]); wr_omega
  have hPD : F.graph.IsPathDecomposition B := by
    refine ⟨List.length_pos_iff.mp (by rw [hB_len]; exact List.length_pos_iff.mpr hne),
      fun h0 => (hn_ne0 h0).elim, ?_, ?_, ?_, ?_⟩
    · intro i
      have hi : i.1 < F.sites.length := hB_len ▸ i.2
      simp only [Fin.getElem_fin]
      rw [← List.getD_eq_getElem B ∅ i.2, ← hrange_fin]
      exact hsub ⟨i.1, hi⟩
    · intro v hv
      obtain ⟨i, hi⟩ := hcov v hv
      dsimp only at hi
      rw [hf_id v hv] at hi
      refine ⟨⟨i.1, hB_len.symm ▸ i.2⟩, ?_⟩
      simp only [Fin.getElem_fin]
      rwa [← List.getD_eq_getElem B ∅ (hB_len.symm ▸ i.2)]
    · intro e he
      obtain ⟨i, h1, h2⟩ := hedge e he
      dsimp only at h1 h2
      rw [hf_id e.1 (hF.1 e he).1] at h1
      rw [hf_id e.2 (hF.1 e he).2] at h2
      refine ⟨⟨i.1, hB_len.symm ▸ i.2⟩, ?_, ?_⟩
      · simp only [Fin.getElem_fin]; rwa [← List.getD_eq_getElem B ∅ (hB_len.symm ▸ i.2)]
      · simp only [Fin.getElem_fin]; rwa [← List.getD_eq_getElem B ∅ (hB_len.symm ▸ i.2)]
    · intro v i j l hij hjl hvi hvl
      simp only [Fin.getElem_fin] at hvi hvl ⊢
      rw [← List.getD_eq_getElem B ∅ i.2] at hvi
      rw [← List.getD_eq_getElem B ∅ l.2] at hvl
      rw [← List.getD_eq_getElem B ∅ j.2]
      exact hint v ⟨i.1, hB_len ▸ i.2⟩ ⟨j.1, hB_len ▸ j.2⟩ ⟨l.1, hB_len ▸ l.2⟩ hij hjl hvi hvl
  have hsites' : ∀ i : Fin F.sites.length, F.sites[i] ∈ B.getD i.1 ∅ := fun i => by
    have h := hsites i
    dsimp only at h
    rwa [hf_id F.sites[i] (hF.2.2 _ (List.getElem_mem i.2))] at h
  have hDi_eq : ∀ i : Fin F.sites.length, (Ds.getD i.1 []).toFinset = retainedBag F.sites B i.1 := by
    intro i
    have h := hD_eq i
    dsimp only at h
    rw [hf_id F.sites[i] (hF.2.2 _ (List.getElem_mem i.2))] at h
    rw [h]
    unfold retainedBag leftAdhesion rightAdhesion
    simp only [List.map_nil, List.toFinset_nil]
    have hsite_eq : F.sites[i] = F.sites.getD i.1 0 := (List.getD_eq_getElem _ _ i.2).symm
    rw [hsite_eq]
    congr 1
    by_cases hlast : i.1 + 1 = F.sites.length
    · simp only [hlast, ↓reduceIte]
      have hge : B.length ≤ F.sites.length := by wr_omega
      rw [List.getD_eq_default B ∅ hge, Finset.inter_empty]
    · simp only [hlast, ↓reduceIte]
  have hlist_props : ∀ i : Fin F.sites.length,
      (Ds.getD i.1 []).Nodup ∧ (Ps.getD i.1 []).Nodup ∧
      (Ds.getD i.1 [] ++ Ps.getD i.1 []).Nodup ∧
      (Ds.getD i.1 []).toFinset = retainedBag F.sites B i.1 ∧
      (Ds.getD i.1 []).length ≤ 2 * d + 1 ∧
      (Ps.getD i.1 []).toFinset = privateBag F.sites B i.1 ∧
      (Ds.getD i.1 [] ++ Ps.getD i.1 []).toFinset = B.getD i.1 ∅ := by
    intro i
    obtain ⟨hDnd, hPnd, hdisj⟩ := hnd i
    have hDP_nd : (Ds.getD i.1 [] ++ Ps.getD i.1 []).Nodup := by
      rw [List.nodup_append]
      refine ⟨hDnd, hPnd, fun x hx y hy hxy => ?_⟩
      subst hxy
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
    have hB_eq : (Ds.getD i.1 [] ++ Ps.getD i.1 []).toFinset = B.getD i.1 ∅ :=
      (ordBagsOf_getD (by wr_omega) (by wr_omega)).symm
    have hD_len_le : (Ds.getD i.1 []).length ≤ 2 * d + 1 := by
      rw [← List.toFinset_card_of_nodup hDnd, hDi_eq i]
      exact retainedBag_card_le hadh i.1
    have hP_eq : (Ps.getD i.1 []).toFinset = privateBag F.sites B i.1 := by
      unfold privateBag
      rw [← hB_eq, ← hDi_eq i, List.toFinset_append, Finset.union_sdiff_cancel_left hdisj]
    exact ⟨hDnd, hPnd, hDP_nd, hDi_eq i, hD_len_le, hP_eq, hB_eq⟩
  have hret_iff : ∀ v : ℕ, v ∈ retainedSet F.sites B ↔ ∃ i : Fin F.sites.length, v ∈ Ds.getD i.1 [] := by
    intro v
    constructor
    · intro hv
      simp only [retainedSet, Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion,
        Finset.mem_range] at hv
      rcases hv with hv | ⟨k, hk, hvk⟩
      · rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
        refine ⟨⟨i, hi⟩, List.mem_toFinset.mp ?_⟩
        rw [hDi_eq ⟨i, hi⟩]
        simp only [retainedBag, Finset.mem_union, Finset.mem_singleton]
        left; left; exact (List.getD_eq_getElem _ _ hi).symm
      · refine ⟨⟨k, by wr_omega⟩, List.mem_toFinset.mp ?_⟩
        rw [hDi_eq ⟨k, by wr_omega⟩]
        exact Finset.mem_union_right _ hvk
    · rintro ⟨i, hi⟩
      have hvDi : v ∈ retainedBag F.sites B i.1 := hDi_eq i ▸ List.mem_toFinset.mpr hi
      rw [retainedBag_eq_inter hPD hB_len hsites' i] at hvDi
      exact (Finset.mem_inter.mp hvDi).1
  exact ⟨hB_len, hPD, hsites', hadh, hlist_props,
    fun i => retainedBag_eq_inter hPD hB_len hsites' i,
    fun i => retainedBag_card_le hadh i.1,
    fun i v hv j hj => privateBag_unique_occ hPD (i := ⟨i.1, hB_len.symm ▸ i.2⟩) hv hj,
    fun i => openNbr_privateBag_subset hPD ⟨i.1, hB_len.symm ▸ i.2⟩,
    hret_iff⟩

/-! ## Potential function, space, and time bounds -/

/-- The recursion potential measuring total vertex/edge/split occurrences across all
`Nat.clog 2 t + 1` levels of the bisection tree. -/
def ordPot (d n m t : ℕ) : ℕ :=
  (n + m + (d + 1) * (t - 1)) * (Nat.clog 2 t + 1) + (2 * t - 1)

/-- Heap space budget (in words) for a recursive call of `ordRec`. -/
def ordRecSpace (d n m t : ℕ) : ℕ :=
  40 * ordPot d n m t

/-- Total heap space budget (in words) for `orderedBagsMain`. -/
def orderedBagsSpace (d n m t : ℕ) : ℕ :=
  ordRecSpace d n m t + 3 * n + 3 * t + 10

/-- Asymptotic running-time shape of Lemma 11.1:
`(d + 1) * (n + m + (d + 1) * t) * Nat.log 2 (t + 1)`. -/
def orderedBagsCostShape (d n m t : ℕ) : ℕ :=
  (d + 1) * (n + m + (d + 1) * t) * Nat.log 2 (t + 1)

lemma ordPot_one (d n m : ℕ) : ordPot d n m 1 = n + m + 1 := by
  simp [ordPot]

lemma clog2_split_left {t : ℕ} (ht : 2 ≤ t) : Nat.clog 2 (t / 2) + 1 ≤ Nat.clog 2 t := by
  have h1 : Nat.clog 2 t = Nat.clog 2 (t - t / 2) + 1 := by
    rw [Nat.clog_of_two_le (by norm_num) ht, show (t + 2 - 1) / 2 = t - t / 2 by wr_omega]
  have h2 : Nat.clog 2 (t / 2) ≤ Nat.clog 2 (t - t / 2) := Nat.clog_mono_right 2 (by wr_omega)
  wr_omega

lemma clog2_split_right {t : ℕ} (ht : 2 ≤ t) : Nat.clog 2 (t - t / 2) + 1 ≤ Nat.clog 2 t := by
  have h1 : Nat.clog 2 t = Nat.clog 2 (t - t / 2) + 1 := by
    rw [Nat.clog_of_two_le (by norm_num) ht, show (t + 2 - 1) / 2 = t - t / 2 by wr_omega]
  wr_omega

/-- Key potential decrease at every bisection split: because `n₁ + n₂ ≤ n + d`, `m₁ + m₂ ≤ m`,
and both halves decrease `Nat.clog 2` by at least `1`, the potential drops by at least `n + m + 1`. -/
theorem ordPot_split {d n m t n₁ m₁ n₂ m₂ : ℕ} (ht : 2 ≤ t)
    (hn : n₁ + n₂ ≤ n + d) (hm : m₁ + m₂ ≤ m) :
    ordPot d n₁ m₁ (t / 2) + ordPot d n₂ m₂ (t - t / 2) + (n + m + 1) ≤ ordPot d n m t := by
  wr_set t₁ := t / 2
  wr_set t₂ := t - t / 2
  have ht₁ : 1 ≤ t₁ := by wr_omega
  have ht₂ : 1 ≤ t₂ := by wr_omega
  have hcl₁ : Nat.clog 2 t₁ + 1 ≤ Nat.clog 2 t := clog2_split_left ht
  have hcl₂ : Nat.clog 2 t₂ + 1 ≤ Nat.clog 2 t := clog2_split_right ht
  wr_set w₁ := n₁ + m₁ + (d + 1) * (t₁ - 1)
  wr_set w₂ := n₂ + m₂ + (d + 1) * (t₂ - 1)
  wr_set w := n + m + (d + 1) * (t - 1)
  have hw_sum : w₁ + w₂ ≤ w := by
    have hmul : (d + 1) * (t₁ - 1) + (d + 1) * (t₂ - 1) = (d + 1) * (t - 2) := by
      rw [← Nat.mul_add]; congr 1; wr_omega
    have hmul2 : (d + 1) * (t - 2) + (d + 1) = (d + 1) * (t - 1) := by
      rw [← Nat.mul_succ]; congr 1; wr_omega
    dsimp only [w₁, w₂, w]
    wr_omega
  have h1 : w₁ * (Nat.clog 2 t₁ + 1) ≤ w₁ * Nat.clog 2 t := Nat.mul_le_mul_left w₁ hcl₁
  have h2 : w₂ * (Nat.clog 2 t₂ + 1) ≤ w₂ * Nat.clog 2 t := Nat.mul_le_mul_left w₂ hcl₂
  have h3 : (w₁ + w₂) * Nat.clog 2 t ≤ w * Nat.clog 2 t := Nat.mul_le_mul_right _ hw_sum
  have h4 : w₁ * Nat.clog 2 t + w₂ * Nat.clog 2 t = (w₁ + w₂) * Nat.clog 2 t :=
    (Nat.add_mul w₁ w₂ _).symm
  have h5 : w * (Nat.clog 2 t + 1) = w * Nat.clog 2 t + w := Nat.mul_succ w _
  have hw_ge : n + m ≤ w := by dsimp only [w]; wr_omega
  unfold ordPot
  change w₁ * (Nat.clog 2 t₁ + 1) + (2 * t₁ - 1) + (w₂ * (Nat.clog 2 t₂ + 1) + (2 * t₂ - 1)) +
      (n + m + 1) ≤ w * (Nat.clog 2 t + 1) + (2 * t - 1)
  wr_omega

theorem ordRecSpace_split {d n m t n₁ m₁ n₂ m₂ : ℕ} (ht : 2 ≤ t)
    (hn : n₁ + n₂ ≤ n + d) (hm : m₁ + m₂ ≤ m) :
    ordRecSpace d n₁ m₁ (t / 2) + ordRecSpace d n₂ m₂ (t - t / 2) + 40 * (n + m + 1) ≤
      ordRecSpace d n m t := by
  have h := ordPot_split ht hn hm
  unfold ordRecSpace
  wr_omega

lemma clog2_le_log2_succ_add_one (t : ℕ) :
    Nat.clog 2 t ≤ Nat.log 2 (t + 1) + 1 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have hlt : t + 1 < 2 ^ (Nat.log 2 (t + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (t + 1)
  wr_omega

lemma one_le_log2_succ {t : ℕ} (ht : 1 ≤ t) : 1 ≤ Nat.log 2 (t + 1) := by
  rw [Nat.le_log_iff_pow_le (by norm_num) (by wr_omega)]
  wr_omega

/-- Upper bound relating `ordPot` to the paper's `log(t + 1)` expression. -/
theorem ordPot_le_log {d n m t : ℕ} (ht : 1 ≤ t) :
    ordPot d n m t ≤ 5 * (n + m + (d + 1) * t) * Nat.log 2 (t + 1) := by
  have hcl := clog2_le_log2_succ_add_one t
  have hlog : 1 ≤ Nat.log 2 (t + 1) := one_le_log2_succ ht
  have hcl3 : Nat.clog 2 t + 1 ≤ 3 * Nat.log 2 (t + 1) := by wr_omega
  have hw : n + m + (d + 1) * (t - 1) ≤ n + m + (d + 1) * t :=
    Nat.add_le_add_left (Nat.mul_le_mul_left (d + 1) (Nat.sub_le t 1)) (n + m)
  have h1 : (n + m + (d + 1) * (t - 1)) * (Nat.clog 2 t + 1) ≤
      (n + m + (d + 1) * t) * (3 * Nat.log 2 (t + 1)) :=
    Nat.mul_le_mul hw hcl3
  have h2 : 2 * t - 1 ≤ 2 * (n + m + (d + 1) * t) * Nat.log 2 (t + 1) := by
    have hdt : t ≤ (d + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos d)
    have h3 : 2 * t ≤ 2 * (n + m + (d + 1) * t) := by wr_omega
    have h4 : 2 * (n + m + (d + 1) * t) ≤ 2 * (n + m + (d + 1) * t) * Nat.log 2 (t + 1) :=
      Nat.le_mul_of_pos_right _ hlog
    wr_omega
  unfold ordPot
  have hmul : (n + m + (d + 1) * t) * (3 * Nat.log 2 (t + 1)) =
      3 * (n + m + (d + 1) * t) * Nat.log 2 (t + 1) := by ring
  have h5 : 3 * (n + m + (d + 1) * t) * Nat.log 2 (t + 1) +
      2 * (n + m + (d + 1) * t) * Nat.log 2 (t + 1) =
      5 * (n + m + (d + 1) * t) * Nat.log 2 (t + 1) := by ring
  wr_omega

/-- Full asymptotic domination: any linear combination of `(d + 1) * ordPot d n m t`, `n`,
`(d + 1) * t`, and `1` is `O((d + 1)(n + m + (d + 1)t) log(t + 1))` for `1 ≤ t`. -/
theorem orderedBags_time_dom {C₁ C₂ : ℕ} {d n m t : ℕ} (ht : 1 ≤ t) :
    C₁ * ((d + 1) * ordPot d n m t) + C₂ * (n + (d + 1) * t + 1) ≤
      (5 * C₁ + 2 * C₂) * orderedBagsCostShape d n m t := by
  have hpot := ordPot_le_log (d := d) (n := n) (m := m) ht
  have hlog : 1 ≤ Nat.log 2 (t + 1) := one_le_log2_succ ht
  have h1 : (d + 1) * ordPot d n m t ≤ 5 * orderedBagsCostShape d n m t := by
    unfold orderedBagsCostShape
    have := Nat.mul_le_mul_left (d + 1) hpot
    calc (d + 1) * ordPot d n m t
        ≤ (d + 1) * (5 * (n + m + (d + 1) * t) * Nat.log 2 (t + 1)) := this
      _ = 5 * ((d + 1) * (n + m + (d + 1) * t) * Nat.log 2 (t + 1)) := by ring
  have h2 : n + (d + 1) * t + 1 ≤ 2 * orderedBagsCostShape d n m t := by
    unfold orderedBagsCostShape
    have hdt : 1 ≤ (d + 1) * t := Nat.mul_pos (Nat.succ_pos d) ht
    have ha : n + (d + 1) * t + 1 ≤ 2 * (n + m + (d + 1) * t) := by wr_omega
    have hb : n + m + (d + 1) * t ≤ (d + 1) * (n + m + (d + 1) * t) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
    have hc : (d + 1) * (n + m + (d + 1) * t) ≤
        (d + 1) * (n + m + (d + 1) * t) * Nat.log 2 (t + 1) :=
      Nat.le_mul_of_pos_right _ hlog
    wr_omega
  have h3 := Nat.mul_le_mul_left C₁ h1
  have h4 := Nat.mul_le_mul_left C₂ h2
  calc C₁ * ((d + 1) * ordPot d n m t) + C₂ * (n + (d + 1) * t + 1)
      ≤ C₁ * (5 * orderedBagsCostShape d n m t) + C₂ * (2 * orderedBagsCostShape d n m t) :=
        Nat.add_le_add h3 h4
    _ = (5 * C₁ + 2 * C₂) * orderedBagsCostShape d n m t := by ring

end MinorDecomp
