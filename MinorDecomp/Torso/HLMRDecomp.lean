module

public import MinorDecomp.Lean.Balance
public import MinorDecomp.Planar.TangleTree
import GraphMinor.GM10.TangleLemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# `[HLMR, Lemma 18]`: `Z`-focused tangles versus bounded-width induced decompositions

This file formalizes **Lemma 18** of Hodor, La, Micek, and Rambaud (`[HLMR]`,
`arXiv:2404.17306v2`), used in Section 5 (Lemma 5.1) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

* **`IsFocusedTangle`**: a tangle `𝒯` of order `k` in `toHypergraph J hJ` is `Z`-focused when
  no `(A, B) ∈ 𝒯` has `Z ⊆ A.vertexSet`.
* **`glueTreeDecomps`**: glues a list of child tree decompositions onto a new root bag `B₀`,
  producing a valid tree decomposition (`IsTree`, `IsInducedTreeDecomp`, bag size bound).
* **`hlmr_lemma_18`**: for every valid graph `J`, vertex subset `Z ⊆ V(J)`, and integer `k ≥ 2`,
  either `toHypergraph J hJ` admits a `Z`-focused tangle of order `k`, or there exist
  `U ⊆ Finset.range J.n` with `Z ⊆ U` and a tree decomposition `D` of `J[U]`
  (`D.IsInducedTreeDecomp J U`) with `OmittedComponentsInBag J U D` and every bag of cardinality
  at most `10 * k - 11` (width at most `10 * k - 12`).
-/

namespace MinorDecomp

open GraphMinor GraphMinor.Hypergraph GraphMinor.GM10

/-! ## `Z`-focused tangles -/

@[expose] public section

/-- A tangle `𝒯` of order `k` in `toHypergraph J hJ` is `Z`-focused when no separation
`(A, B) ∈ 𝒯` puts all of `Z` on its small side `A` (`[HLMR]`). -/
def IsFocusedTangle {J : Graph} (hJ : J.IsValid) (Z : Finset ℕ) (k : ℕ)
    (𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin J.m) × GraphMinor.Hypergraph ℕ (Fin J.m))) : Prop :=
  GM10.IsTangle (toHypergraph J hJ) k 𝒯 ∧
    ∀ A B, (A, B) ∈ 𝒯 → ¬ ((Z : Set ℕ) ⊆ A.vertexSet)

end

/-! ## Gluing child tree decompositions onto a root bag -/

section GlueTree

private def childOffset (Ds : List TreeDecomp) (i : ℕ) : ℕ :=
  1 + ((Ds.take i).map fun D => D.k).sum

private lemma childOffset_zero (Ds : List TreeDecomp) : childOffset Ds 0 = 1 := by
  simp [childOffset]

private lemma childOffset_succ (Ds : List TreeDecomp) {i : ℕ} (hi : i < Ds.length) :
    childOffset Ds (i + 1) = childOffset Ds i + (Ds[i]'hi).k := by
  unfold childOffset
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  omega

private lemma childOffset_mono (Ds : List TreeDecomp) {i j : ℕ} (hij : i ≤ j) :
    childOffset Ds i ≤ childOffset Ds j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega)
      by_cases hm : m < Ds.length
      · rw [childOffset_succ Ds hm]; omega
      · have htm1 : Ds.take (m + 1) = Ds := List.take_of_length_le (by omega)
        have htm : Ds.take m = Ds := List.take_of_length_le (by omega)
        have heq : childOffset Ds (m + 1) = childOffset Ds m := by
          unfold childOffset; rw [htm1, htm]
        omega

private lemma childOffset_add_le (Ds : List TreeDecomp) {i j : ℕ} (hi : i < Ds.length)
    (hij : i < j) : childOffset Ds i + (Ds[i]'hi).k ≤ childOffset Ds j := by
  rw [← childOffset_succ Ds hi]
  exact childOffset_mono Ds hij

private noncomputable def glueTreeDecomps (B₀ : Finset ℕ) (Ds : List TreeDecomp) : TreeDecomp where
  bags := B₀.toList :: Ds.flatMap fun D => D.bags
  treeEdges :=
    (List.finRange Ds.length).flatMap fun i =>
      let off := childOffset Ds i.1
      (0, off) :: (Ds[i.1]'i.2).treeEdges.map fun e => (off + e.1, off + e.2)

private lemma glue_k (B₀ : Finset ℕ) (Ds : List TreeDecomp) :
    (glueTreeDecomps B₀ Ds).k = childOffset Ds Ds.length := by
  unfold glueTreeDecomps TreeDecomp.k childOffset
  rw [List.length_cons, List.take_length, List.length_flatMap]
  have : (Ds.map fun D => D.bags.length) = (Ds.map fun D => D.k) := rfl
  rw [this]; omega

private lemma glue_bag_zero (B₀ : Finset ℕ) (Ds : List TreeDecomp) :
    (glueTreeDecomps B₀ Ds).bag 0 = B₀ := by
  ext v
  simp [TreeDecomp.bag, glueTreeDecomps]

private lemma getD_append_left {α : Type} {l₁ l₂ : List α} {n : ℕ} {d : α}
    (hn : n < l₁.length) : (l₁ ++ l₂).getD n d = l₁.getD n d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hn, List.getD_eq_getElem _ _ hn]

private lemma getD_append_right {α : Type} {l₁ l₂ : List α} {n : ℕ} {d : α}
    (hn : l₁.length ≤ n) : (l₁ ++ l₂).getD n d = l₂.getD (n - l₁.length) d := by
  by_cases h2 : n - l₁.length < l₂.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_right hn, List.getD_eq_getElem _ _ h2]
  · rw [List.getD_eq_default _ _ (by rw [List.length_append]; omega),
        List.getD_eq_default _ _ (by omega)]

private lemma flatMap_bags_getD (L : List TreeDecomp) (i : ℕ) (hi : i < L.length)
    (t : ℕ) (ht : t < (L[i]'hi).k) :
    (L.flatMap fun D => D.bags).getD (((L.take i).map fun D => D.k).sum + t) [] =
      (L[i]'hi).bags.getD t [] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons D rest ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons,
        List.getElem_cons_zero]
      exact getD_append_left ht
    | succ i' =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.getElem_cons_succ]
      rw [Nat.add_assoc, getD_append_right (by change D.k ≤ _; omega)]
      have hsub : D.k + (((rest.take i').map fun D => D.k).sum + t) - D.bags.length =
          ((rest.take i').map fun D => D.k).sum + t := by
        change D.k + _ - D.k = _; omega
      rw [hsub]
      exact ih i' (by simpa using hi) ht

private lemma glue_bag_child (B₀ : Finset ℕ) (Ds : List TreeDecomp)
    (i : Fin Ds.length) (t : Fin (Ds[i.1]'i.2).k) :
    (glueTreeDecomps B₀ Ds).bag (childOffset Ds i.1 + t.1) = (Ds[i.1]'i.2).bag t.1 := by
  ext v
  simp only [TreeDecomp.bag, glueTreeDecomps, List.mem_toFinset]
  have hidx : childOffset Ds i.1 + t.1 = (((Ds.take i.1).map fun D => D.k).sum + t.1) + 1 := by
    unfold childOffset; omega
  rw [hidx, List.getD_cons_succ, flatMap_bags_getD Ds i.1 i.2 t.1 t.2]

private lemma glue_node_cases (B₀ : Finset ℕ) (Ds : List TreeDecomp)
    (x : Fin (glueTreeDecomps B₀ Ds).k) :
    x.1 = 0 ∨
    ∃ (i : Fin Ds.length) (t : Fin (Ds[i.1]'i.2).k), x.1 = childOffset Ds i.1 + t.1 := by
  by_cases hx0 : x.1 = 0
  · exact Or.inl hx0
  · right
    have hxlt : x.1 < childOffset Ds Ds.length := by rw [← glue_k B₀ Ds]; exact x.2
    have haux : ∀ (n : ℕ) (hn : n ≤ Ds.length), x.1 < childOffset Ds n →
        ∃ (i : Fin Ds.length) (t : Fin (Ds[i.1]'i.2).k), x.1 = childOffset Ds i.1 + t.1 := by
      intro n
      induction n with
      | zero => intro _ hlt; rw [childOffset_zero] at hlt; omega
      | succ m ih =>
        intro hm hlt
        by_cases hltm : x.1 < childOffset Ds m
        · exact ih (by omega) hltm
        · have hm' : m < Ds.length := by omega
          rw [childOffset_succ Ds hm'] at hlt
          let i : Fin Ds.length := ⟨m, hm'⟩
          have hge : childOffset Ds i.1 ≤ x.1 := not_lt.mp hltm
          have hlt' : x.1 < childOffset Ds i.1 + (Ds[i.1]'i.2).k := hlt
          exact ⟨i, ⟨x.1 - childOffset Ds i.1, Nat.sub_lt_left_of_lt_add hge hlt'⟩, (Nat.add_sub_of_le hge).symm⟩
    exact haux Ds.length le_rfl hxlt

private lemma glueTreeDecomps_isTree (B₀ : Finset ℕ) (Ds : List TreeDecomp)
    (hDs_valid : ∀ i : Fin Ds.length, ∀ e ∈ (Ds[i.1]'i.2).treeEdges,
      e.1 < (Ds[i.1]'i.2).k ∧ e.2 < (Ds[i.1]'i.2).k ∧ e.1 ≠ e.2)
    (hDs_nodup : ∀ i : Fin Ds.length, ((Ds[i.1]'i.2).treeEdges.map fun e => s(e.1, e.2)).Nodup)
    (hDs_tree : ∀ i : Fin Ds.length, (Ds[i.1]'i.2).tree.IsTree)
    (hDs_pos : ∀ i : Fin Ds.length, 0 < (Ds[i.1]'i.2).k) :
    let D := glueTreeDecomps B₀ Ds
    (∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2) ∧
    (D.treeEdges.map fun e => s(e.1, e.2)).Nodup ∧
    D.tree.IsTree ∧
    (∀ i : Fin Ds.length, ∀ t : Fin (Ds[i.1]'i.2).k, childOffset Ds i.1 + t.1 < D.k) ∧
    (∀ i : Fin Ds.length,
      D.tree.Adj ⟨0, by rw [glue_k]; unfold childOffset; omega⟩
        ⟨childOffset Ds i.1 + 0, by
          rw [glue_k]
          have h2 := childOffset_mono Ds i.2; rw [childOffset_succ Ds i.2] at h2
          have := hDs_pos i; omega⟩) ∧
    (∀ (i : Fin Ds.length) (a b : Fin (Ds[i.1]'i.2).k)
      (ha : childOffset Ds i.1 + a.1 < D.k) (hb : childOffset Ds i.1 + b.1 < D.k),
      (Ds[i.1]'i.2).tree.Adj a b → D.tree.Adj ⟨childOffset Ds i.1 + a.1, ha⟩ ⟨childOffset Ds i.1 + b.1, hb⟩) := by
  intro D
  have hroot_lt : 0 < D.k := by rw [glue_k]; unfold childOffset; omega
  have hchild_lt : ∀ (i : Fin Ds.length) (t : Fin (Ds[i.1]'i.2).k),
      childOffset Ds i.1 + t.1 < D.k := fun i t => by
    rw [glue_k]
    have h2 : childOffset Ds (i.1 + 1) ≤ childOffset Ds Ds.length := childOffset_mono Ds i.2
    rw [childOffset_succ Ds i.2] at h2
    have := t.2; omega
  have hchild_inj : ∀ (i₁ i₂ : Fin Ds.length) (t₁ : Fin (Ds[i₁.1]'i₁.2).k)
      (t₂ : Fin (Ds[i₂.1]'i₂.2).k),
      childOffset Ds i₁.1 + t₁.1 = childOffset Ds i₂.1 + t₂.1 → i₁ = i₂ ∧ t₁.1 = t₂.1 := by
    intro i₁ i₂ t₁ t₂ heq
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heqi | hgt
    · have h1 := childOffset_add_le Ds i₁.2 hlt; have := t₁.2; omega
    · have hi : i₁ = i₂ := Fin.ext heqi
      subst hi; exact ⟨rfl, by omega⟩
    · have h1 := childOffset_add_le Ds i₂.2 hgt; have := t₂.2; omega
  have hchild_pos : ∀ (i : Fin Ds.length), 0 < childOffset Ds i.1 := fun i => by
    unfold childOffset; omega
  have hmem_te : ∀ e : ℕ × ℕ, e ∈ D.treeEdges ↔
      (∃ i : Fin Ds.length, e = (0, childOffset Ds i.1)) ∨
      (∃ i : Fin Ds.length, ∃ e' ∈ (Ds[i.1]'i.2).treeEdges,
        e = (childOffset Ds i.1 + e'.1, childOffset Ds i.1 + e'.2)) := by
    intro e
    simp only [D, glueTreeDecomps, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.mem_map]
    constructor
    · rintro ⟨i, rfl | ⟨e', he', rfl⟩⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, e', he', rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, e', he', rfl⟩)
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr ⟨e', he', rfl⟩⟩
  have hte_valid : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2 := by
    intro e he
    rcases (hmem_te e).mp he with ⟨i, rfl⟩ | ⟨i, e', he', rfl⟩
    · have h0 : childOffset Ds i.1 + 0 < D.k := hchild_lt i ⟨0, hDs_pos i⟩
      exact ⟨hroot_lt, by omega, by have := hchild_pos i; omega⟩
    · obtain ⟨h1, h2, hne⟩ := hDs_valid i e' he'
      exact ⟨hchild_lt i ⟨e'.1, h1⟩, hchild_lt i ⟨e'.2, h2⟩, by omega⟩
  have hte_nodup : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup := by
    have hmap_eq : (D.treeEdges.map fun e => s(e.1, e.2)) =
        (List.finRange Ds.length).flatMap fun i =>
          s(0, childOffset Ds i.1) ::
            ((Ds[i.1]'i.2).treeEdges.map fun e => s(childOffset Ds i.1 + e.1, childOffset Ds i.1 + e.2)) := by
      simp [D, glueTreeDecomps, List.map_flatMap, Function.comp_def]
    rw [hmap_eq, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨e', _, heq⟩ := hmem
        rw [Sym2.eq_iff] at heq
        have hp := hchild_pos i
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · have hnd_i := hDs_nodup i
        have hcomp : ((Ds[i.1]'i.2).treeEdges.map fun e =>
              s(childOffset Ds i.1 + e.1, childOffset Ds i.1 + e.2)) =
            ((Ds[i.1]'i.2).treeEdges.map fun e => s(e.1, e.2)).map
              (Sym2.map fun x => childOffset Ds i.1 + x) := by
          rw [List.map_map]; rfl
        rw [hcomp]
        exact hnd_i.map (Sym2.map.injective (fun a b h => by omega))
    · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne s hs₁ hs₂ => ?_) (List.nodup_finRange _)
      have hsub : ∀ (i : Fin Ds.length) (x : Sym2 ℕ),
          x ∈ s(0, childOffset Ds i.1) ::
            ((Ds[i.1]'i.2).treeEdges.map fun e => s(childOffset Ds i.1 + e.1, childOffset Ds i.1 + e.2)) →
          ∃ t : Fin (Ds[i.1]'i.2).k, childOffset Ds i.1 + t.1 ∈ x := by
        intro i x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨⟨0, hDs_pos i⟩, by simp⟩
        · rw [List.mem_map] at htl
          obtain ⟨e', he', rfl⟩ := htl
          exact ⟨⟨e'.1, (hDs_valid i e' he').1⟩, by simp⟩
      have hall : ∀ (i : Fin Ds.length) (x : Sym2 ℕ),
          x ∈ s(0, childOffset Ds i.1) ::
            ((Ds[i.1]'i.2).treeEdges.map fun e => s(childOffset Ds i.1 + e.1, childOffset Ds i.1 + e.2)) →
          ∀ y ∈ x, y = 0 ∨ ∃ t : Fin (Ds[i.1]'i.2).k, y = childOffset Ds i.1 + t.1 := by
        intro i x hx y hy
        rcases List.mem_cons.mp hx with rfl | htl
        · simp only [Sym2.mem_iff] at hy
          rcases hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨0, hDs_pos i⟩, by simp⟩
        · rw [List.mem_map] at htl
          obtain ⟨e', he', rfl⟩ := htl
          have hv := hDs_valid i e' he'
          simp only [Sym2.mem_iff] at hy
          rcases hy with rfl | rfl
          · exact Or.inr ⟨⟨e'.1, hv.1⟩, rfl⟩
          · exact Or.inr ⟨⟨e'.2, hv.2.1⟩, rfl⟩
      obtain ⟨t₁, ht₁⟩ := hsub i₁ s hs₁
      rcases hall i₂ s hs₂ _ ht₁ with h0 | ⟨t₂, heq⟩
      · have := hchild_pos i₁; omega
      · exact hne (hchild_inj i₁ i₂ t₁ t₂ heq).1
  let root : Fin D.k := ⟨0, hroot_lt⟩
  let emb : ∀ i : Fin Ds.length, Fin (Ds[i.1]'i.2).k → Fin D.k := fun i t =>
    ⟨childOffset Ds i.1 + t.1, hchild_lt i t⟩
  have hadj_root : ∀ i : Fin Ds.length, D.tree.Adj root (emb i ⟨0, hDs_pos i⟩) := fun i => by
    refine ⟨by intro h; have h1 := congrArg Fin.val h; have h2 := hchild_pos i; dsimp [root, emb] at h1; omega,
      (0, childOffset Ds i.1), (hmem_te _).mpr (Or.inl ⟨i, rfl⟩), Or.inl ⟨rfl, by simp [emb]⟩⟩
  have hadj_child : ∀ (i : Fin Ds.length) (a b : Fin (Ds[i.1]'i.2).k),
      (Ds[i.1]'i.2).tree.Adj a b → D.tree.Adj (emb i a) (emb i b) := by
    intro i a b ⟨hne, e, he, hj⟩
    refine ⟨by intro h; exact hne (Fin.ext (by have h1 := congrArg Fin.val h; dsimp [emb] at h1; omega)),
      (childOffset Ds i.1 + e.1, childOffset Ds i.1 + e.2),
      (hmem_te _).mpr (Or.inr ⟨i, e, he, rfl⟩), ?_⟩
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simp [emb, h1], by simp [emb, h2]⟩
    · exact Or.inr ⟨by simp [emb, h1], by simp [emb, h2]⟩
  have hadj_iff : ∀ u v : Fin D.k, D.tree.Adj u v →
      (u = root ∧ ∃ i : Fin Ds.length, v = emb i ⟨0, hDs_pos i⟩) ∨
      (v = root ∧ ∃ i : Fin Ds.length, u = emb i ⟨0, hDs_pos i⟩) ∨
      ∃ (i : Fin Ds.length) (a b : Fin (Ds[i.1]'i.2).k),
        u = emb i a ∧ v = emb i b ∧ (Ds[i.1]'i.2).tree.Adj a b := by
    rintro u v ⟨hne, e, he, hj⟩
    rcases (hmem_te e).mp he with ⟨i, rfl⟩ | ⟨i, e', he', rfl⟩
    · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only at h1 h2
        exact Or.inl ⟨Fin.ext h1.symm, i, Fin.ext (by simp [emb, h2.symm])⟩
      · dsimp only at h1 h2
        exact Or.inr (Or.inl ⟨Fin.ext h1.symm, i, Fin.ext (by simp [emb, h2.symm])⟩)
    · right; right
      obtain ⟨h1, h2, hne'⟩ := hDs_valid i e' he'
      rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨i, ⟨e'.1, h1⟩, ⟨e'.2, h2⟩, Fin.ext ha.symm, Fin.ext hb.symm,
          ⟨fun h => hne' (congrArg Fin.val h), e', he', Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨i, ⟨e'.2, h2⟩, ⟨e'.1, h1⟩, Fin.ext hb.symm, Fin.ext ha.symm,
          ⟨fun h => hne' (congrArg Fin.val h).symm, e', he', Or.inr ⟨rfl, rfl⟩⟩⟩
  have hwalk_child : ∀ (i : Fin Ds.length) {a b : Fin (Ds[i.1]'i.2).k},
      (Ds[i.1]'i.2).tree.Reachable a b → D.tree.Reachable (emb i a) (emb i b) := by
    intro i a b ⟨w⟩
    exact ⟨w.map ⟨emb i, fun h => hadj_child i _ _ h⟩⟩
  have hreach_root : ∀ x : Fin D.k, D.tree.Reachable root x := by
    intro x
    rcases glue_node_cases B₀ Ds x with hx0 | ⟨i, t, hxt⟩
    · rw [show x = root from Fin.ext hx0]
    · rw [show x = emb i t from Fin.ext hxt]
      exact (hadj_root i).reachable.trans (hwalk_child i ((hDs_tree i).connected ⟨0, hDs_pos i⟩ t))
  have hD_conn : D.tree.Connected :=
    { preconnected := fun u v => (hreach_root u).symm.trans (hreach_root v), nonempty := ⟨root⟩ }
  have hD_acyc : D.tree.IsAcyclic := by
    intro s c hc
    by_cases hrt : root ∈ c.support
    · let c' := c.rotate root hrt
      have hc' : c'.IsCycle := hc.rotate hrt
      cases hcc : c' with
      | nil => exact hc'.ne_nil hcc
      | @cons _ u _ hu p =>
        rw [hcc] at hc'
        rcases hadj_iff root u hu with ⟨_, i, rfl⟩ | ⟨hru, _⟩ | ⟨i, a, _, h1, _, _⟩
        · have hnd_tail : (SimpleGraph.Walk.cons hu p).support.tail.Nodup := hc'.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd_tail
          have hplen : 2 ≤ p.length := by
            have := hc'.three_le_length; rw [SimpleGraph.Walk.length_cons] at this; omega
          have hpen : ∀ {x y : Fin D.k} (q : D.tree.Walk x y),
              y = root → (∃ t, x = emb i t) → q.support.Nodup →
              ∃ (w : Fin D.k), D.tree.Adj w root ∧ w ∈ q.support ∧ ∃ t, w = emb i t := by
            intro x y q
            induction q with
            | nil =>
              rintro rfl ⟨t, ht⟩ _
              have hv := congrArg Fin.val ht; have hp := hchild_pos i; dsimp [emb, root] at hv; omega
            | @cons a b d hab q' ih =>
              rintro rfl ⟨ta, rfl⟩ hnd
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              rcases hadj_iff (emb i ta) b hab with ⟨h1, _⟩ | ⟨rfl, _, _⟩ | ⟨j, x1, x2, h1, h2', _⟩
              · have hv := congrArg Fin.val h1; have hp := hchild_pos i; dsimp [emb, root] at hv; omega
              · exact ⟨emb i ta, hab, by simp, ta, rfl⟩
              · have hi := (hchild_inj i j ta x1 (congrArg Fin.val h1)).1
                subst hi
                obtain ⟨w, hwr, hwq, tw, htw⟩ := ih rfl ⟨x2, h2'⟩ hnd.2
                exact ⟨w, hwr, List.mem_cons_of_mem _ hwq, tw, htw⟩
          have hstep2 : ∀ {x y : Fin D.k} (q : D.tree.Walk x y),
              y = root → x = emb i ⟨0, hDs_pos i⟩ → 2 ≤ q.length → q.support.Nodup → False := by
            intro x y q hy hx hql hnd
            cases q with
            | nil => simp at hql
            | @cons _ b _ hbu q' =>
              subst hy; subst hx
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              rcases hadj_iff (emb i ⟨0, hDs_pos i⟩) b hbu with ⟨h1, _⟩ | ⟨rfl, _, _⟩ | ⟨j, x1, x2, h1, h2', _⟩
              · have hv := congrArg Fin.val h1; have hp := hchild_pos i; dsimp [emb, root] at hv; omega
              · cases q' with
                | nil => simp at hql
                | cons _ q'' =>
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.2.1 q''.end_mem_support
              · have hi := (hchild_inj i j ⟨0, hDs_pos i⟩ x1 (congrArg Fin.val h1)).1
                subst hi
                obtain ⟨w, hwr, hwq, tw, htw⟩ := hpen q' rfl ⟨x2, h2'⟩ hnd.2
                rcases hadj_iff w root hwr with ⟨h1', _⟩ | ⟨_, j', h2''⟩ | ⟨j', _, y2, _, h2'', _⟩
                · rw [htw] at h1'; have hv := congrArg Fin.val h1'; have hp := hchild_pos i; dsimp [emb, root] at hv; omega
                · rw [htw] at h2''
                  have ⟨hij, htw0⟩ := hchild_inj i j' tw ⟨0, hDs_pos j'⟩ (congrArg Fin.val h2'')
                  subst hij
                  have hweq : w = emb i ⟨0, hDs_pos i⟩ := htw.trans h2''
                  exact hnd.1 (hweq ▸ hwq)
                · have hv := congrArg Fin.val h2''; have hp := hchild_pos j'; dsimp [emb, root] at hv; omega
          exact hstep2 p rfl rfl hplen hnd_tail
        · exact hu.ne hru.symm
        · have hv := congrArg Fin.val h1; have hp := hchild_pos i; dsimp [emb, root] at hv; omega
    · have hs_ne : s.1 ≠ 0 := fun h => by
        have hsr : s = root := Fin.ext h
        exact hrt (hsr ▸ c.start_mem_support)
      rcases glue_node_cases B₀ Ds s with hs0 | ⟨i, ts, hts⟩
      · exact absurd hs0 hs_ne
      · have hs_eq : s = emb i ts := Fin.ext hts
        have hlift_walk : ∀ {a b : Fin D.k} (q : D.tree.Walk a b) (ta : Fin (Ds[i.1]'i.2).k),
            a = emb i ta → root ∉ q.support →
            ∃ (tb : Fin (Ds[i.1]'i.2).k) (q' : (Ds[i.1]'i.2).tree.Walk ta tb),
              b = emb i tb ∧ q'.support.map (emb i) = q.support ∧
              q'.edges.map (Sym2.map (emb i)) = q.edges := by
          intro a b q
          induction q with
          | nil => intro ta ha _; exact ⟨ta, .nil, ha, by simp [ha], rfl⟩
          | @cons u v w huv q' ih =>
            intro tu hu hno
            have hv_ne : v ≠ root := fun h => hno (by rw [← h]; exact List.mem_cons_of_mem _ q'.start_mem_support)
            have hno' : root ∉ q'.support := fun h => hno (List.mem_cons_of_mem _ h)
            rcases hadj_iff u v huv with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨j, x1, x2, h1, h2, hadj'⟩
            · exact absurd (hu.symm.trans h1) (fun h => by
                have hv := congrArg Fin.val h; have hp := hchild_pos i; dsimp [emb, root] at hv; omega)
            · exact absurd h2 hv_ne
            · have ⟨hij, htx⟩ := hchild_inj i j tu x1 (congrArg Fin.val (hu.symm.trans h1))
              subst hij
              have htu : tu = x1 := Fin.ext htx
              subst htu
              obtain ⟨tw, q'', hweq, hsupp, hed⟩ := ih x2 h2 hno'
              exact ⟨tw, .cons hadj' q'', hweq, by simp [hu, hsupp], by simp [hu, h2, hed]⟩
        obtain ⟨tb, q', hbe, hsupp, hed⟩ := hlift_walk c ts hs_eq hrt
        have htb : tb = ts := Fin.ext (hchild_inj i i tb ts (congrArg Fin.val (hbe.symm.trans hs_eq))).2
        subst htb
        have hq'_cyc : q'.IsCycle := by
          have hlen_eq : q'.length = c.length := by
            have := congrArg List.length hsupp
            simp only [List.length_map, SimpleGraph.Walk.length_support] at this; omega
          have hne_nil : q' ≠ .nil := fun h => by
            subst h; simp only [SimpleGraph.Walk.length_nil] at hlen_eq
            cases c with
            | nil => exact hc.ne_nil rfl
            | cons _ _ => simp at hlen_eq
          have hnd_tail : q'.support.tail.Nodup := by
            have h1 : (q'.support.tail).map (emb i) = c.support.tail := by
              rw [List.map_tail, hsupp]
            exact List.Nodup.of_map (emb i) (h1 ▸ hc.support_nodup)
          have hnd_edges : q'.edges.Nodup :=
            List.Nodup.of_map (Sym2.map (emb i)) (hed ▸ hc.edges_nodup)
          exact { edges_nodup := hnd_edges, ne_nil := hne_nil, support_nodup := hnd_tail }
        exact (hDs_tree i).isAcyclic q' hq'_cyc
  exact ⟨hte_valid, hte_nodup, ⟨hD_conn, hD_acyc⟩, hchild_lt, hadj_root,
    fun i a b _ _ h => hadj_child i a b h⟩

private lemma glueTreeDecomps_isInduced {J : Graph} {B₀ : Finset ℕ}
    {Ds : List TreeDecomp} {Us : Fin Ds.length → Finset ℕ}
    (hB₀_ne : Ds ≠ [] → B₀.Nonempty)
    (hDs_ind : ∀ i : Fin Ds.length, (Ds[i.1]'i.2).IsInducedTreeDecomp J (Us i))
    (hDs_pos : ∀ i : Fin Ds.length, 0 < (Ds[i.1]'i.2).k)
    (hB₀_attach : ∀ i : Fin Ds.length, B₀ ∩ Us i ⊆ (Ds[i.1]'i.2).bag 0)
    (hUs_inter : ∀ i j : Fin Ds.length, i ≠ j → Us i ∩ Us j ⊆ B₀)
    (hNoCross : ∀ i j : Fin Ds.length, i ≠ j →
      ∀ u ∈ Us i \ B₀, ∀ v ∈ Us j \ B₀, ¬ J.adj.Adj u v)
    (hNoB₀Edge : ∀ i : Fin Ds.length, ∀ u ∈ B₀ \ Us i, ∀ v ∈ Us i \ B₀, ¬ J.adj.Adj u v) :
    let U : Finset ℕ := B₀ ∪ Finset.univ.biUnion Us
    let D := glueTreeDecomps B₀ Ds
    D.IsInducedTreeDecomp J U ∧
    D.bag 0 = B₀ ∧
    (∀ t : Fin D.k, D.bag t.1 = B₀ ∨
      ∃ (i : Fin Ds.length) (s : Fin (Ds[i.1]'i.2).k), D.bag t.1 = (Ds[i.1]'i.2).bag s.1) := by
  intro U D
  obtain ⟨hte_valid, hte_nodup, hD_tree, hchild_lt, hadj_root, hadj_child'⟩ :=
    glueTreeDecomps_isTree B₀ Ds (fun i => (hDs_ind i).1) (fun i => (hDs_ind i).2.1)
      (fun i => (hDs_ind i).2.2.1) hDs_pos
  have hroot_lt : 0 < D.k := by rw [glue_k]; unfold childOffset; omega
  let root : Fin D.k := ⟨0, hroot_lt⟩
  let emb : ∀ i : Fin Ds.length, Fin (Ds[i.1]'i.2).k → Fin D.k := fun i t =>
    ⟨childOffset Ds i.1 + t.1, hchild_lt i t⟩
  have hadj_child : ∀ (i : Fin Ds.length) (a b : Fin (Ds[i.1]'i.2).k),
      (Ds[i.1]'i.2).tree.Adj a b → D.tree.Adj (emb i a) (emb i b) :=
    fun i a b h => hadj_child' i a b (hchild_lt i a) (hchild_lt i b) h
  have hbag_cls : ∀ t : Fin D.k, D.bag t.1 = B₀ ∨
      ∃ (i : Fin Ds.length) (s : Fin (Ds[i.1]'i.2).k), D.bag t.1 = (Ds[i.1]'i.2).bag s.1 := by
    intro t
    rcases glue_node_cases B₀ Ds t with ht0 | ⟨i, s, hts⟩
    · left; rw [ht0]; exact glue_bag_zero B₀ Ds
    · right; exact ⟨i, s, by rw [hts]; exact glue_bag_child B₀ Ds i s⟩
  refine ⟨⟨hte_valid, hte_nodup, hD_tree, ?_, ?_, ?_, ?_, ?_⟩,
    glue_bag_zero B₀ Ds, hbag_cls⟩
  · intro hU0
    have hDs_empty : Ds = [] := by
      by_contra hne
      obtain ⟨v, hv⟩ := hB₀_ne hne
      have : v ∈ U := Finset.mem_union_left _ hv
      rw [hU0] at this; exact Finset.notMem_empty _ this
    subst hDs_empty; rw [glue_k]; simp [childOffset]
  · intro t v hv
    rcases hbag_cls t with h | ⟨i, s, h⟩
    · rw [h] at hv; exact Finset.mem_union_left _ hv
    · rw [h] at hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hDs_ind i).2.2.2.2.1 s hv⟩)
  · intro v hv
    rcases Finset.mem_union.mp hv with hv0 | hvi
    · exact ⟨root, by change v ∈ D.bag 0; rw [glue_bag_zero]; exact hv0⟩
    · obtain ⟨i, _, hvu⟩ := Finset.mem_biUnion.mp hvi
      obtain ⟨s, hs⟩ := (hDs_ind i).2.2.2.2.2.1 v hvu
      exact ⟨emb i s, by change v ∈ D.bag (childOffset Ds i.1 + s.1); rw [glue_bag_child]; exact hs⟩
  · intro u hu v hv hadj
    by_cases hu0 : u ∈ B₀
    · by_cases hv0 : v ∈ B₀
      · exact ⟨root, by change u ∈ D.bag 0; rw [glue_bag_zero]; exact hu0,
          by change v ∈ D.bag 0; rw [glue_bag_zero]; exact hv0⟩
      · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hv).resolve_left hv0)
        have hui : u ∈ Us i := by
          by_contra hnot
          exact hNoB₀Edge i u (Finset.mem_sdiff.mpr ⟨hu0, hnot⟩) v (Finset.mem_sdiff.mpr ⟨hvi, hv0⟩) hadj
        obtain ⟨s, hs1, hs2⟩ := (hDs_ind i).2.2.2.2.2.2.1 u hui v hvi hadj
        exact ⟨emb i s, by rw [glue_bag_child]; exact hs1,
          by rw [glue_bag_child]; exact hs2⟩
    · obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hu).resolve_left hu0)
      by_cases hv0 : v ∈ B₀
      · have hvi : v ∈ Us i := by
          by_contra hnot
          exact hNoB₀Edge i v (Finset.mem_sdiff.mpr ⟨hv0, hnot⟩) u (Finset.mem_sdiff.mpr ⟨hui, hu0⟩) (J.adj.adj_symm hadj)
        obtain ⟨s, hs1, hs2⟩ := (hDs_ind i).2.2.2.2.2.2.1 u hui v hvi hadj
        exact ⟨emb i s, by rw [glue_bag_child]; exact hs1,
          by rw [glue_bag_child]; exact hs2⟩
      · obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hv).resolve_left hv0)
        have hij : i = j := by
          by_contra hne
          exact hNoCross i j hne u (Finset.mem_sdiff.mpr ⟨hui, hu0⟩) v (Finset.mem_sdiff.mpr ⟨hvj, hv0⟩) hadj
        subst hij
        obtain ⟨s, hs1, hs2⟩ := (hDs_ind i).2.2.2.2.2.2.1 u hui v hvj hadj
        exact ⟨emb i s, by rw [glue_bag_child]; exact hs1,
          by rw [glue_bag_child]; exact hs2⟩
  · intro v hv
    by_cases hv0 : v ∈ B₀
    · have hrt_mem : v ∈ D.bag root.1 := by change v ∈ D.bag 0; rw [glue_bag_zero]; exact hv0
      refine { nonempty := ⟨⟨root, hrt_mem⟩⟩, preconnected := fun x y => ?_ }
      have hto_root : ∀ z : {t : Fin D.k | v ∈ D.bag t.1},
          (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Reachable ⟨root, hrt_mem⟩ z := by
        rintro ⟨z, hz⟩
        rcases glue_node_cases B₀ Ds z with hz0 | ⟨i, s, hzs⟩
        · have : (⟨z, hz⟩ : {t : Fin D.k | v ∈ D.bag t.1}) = ⟨root, hrt_mem⟩ := Subtype.ext (Fin.ext hz0)
          rw [this]
        · have hz_eq : z = emb i s := Fin.ext hzs
          have hvs : v ∈ (Ds[i.1]'i.2).bag s.1 := by
            have hz' : v ∈ D.bag (childOffset Ds i.1 + s.1) := by rwa [← hzs]
            rwa [glue_bag_child B₀ Ds i s] at hz'
          have hvi : v ∈ Us i := (hDs_ind i).2.2.2.2.1 s hvs
          have hv_i0 : v ∈ (Ds[i.1]'i.2).bag (⟨0, hDs_pos i⟩ : Fin (Ds[i.1]'i.2).k).1 :=
            hB₀_attach i (Finset.mem_inter.mpr ⟨hv0, hvi⟩)
          have h1 : (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Adj ⟨root, hrt_mem⟩
              ⟨emb i ⟨0, hDs_pos i⟩, by change v ∈ D.bag (childOffset Ds i.1 + 0); rw [glue_bag_child B₀ Ds i ⟨0, hDs_pos i⟩]; exact hv_i0⟩ :=
            hadj_root i
          obtain ⟨w⟩ := ((hDs_ind i).2.2.2.2.2.2.2 v hvi).preconnected
            ⟨⟨0, hDs_pos i⟩, hv_i0⟩ ⟨s, hvs⟩
          let mapI : (Ds[i.1]'i.2).tree.induce {t | v ∈ (Ds[i.1]'i.2).bag t.1} →g
              D.tree.induce {t | v ∈ D.bag t.1} :=
            ⟨fun x => ⟨emb i x.1, by change v ∈ D.bag _; rw [glue_bag_child]; exact x.2⟩, fun h => hadj_child i _ _ h⟩
          have h2 : (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Reachable
              ⟨emb i ⟨0, hDs_pos i⟩, by change v ∈ D.bag (childOffset Ds i.1 + 0); rw [glue_bag_child B₀ Ds i ⟨0, hDs_pos i⟩]; exact hv_i0⟩
              ⟨z, hz⟩ :=
            ⟨(w.map mapI).copy rfl (Subtype.ext hz_eq.symm)⟩
          exact h1.reachable.trans h2
      exact (hto_root x).symm.trans (hto_root y)
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hv).resolve_left hv0)
      obtain ⟨s₀, hs₀⟩ := (hDs_ind i).2.2.2.2.2.1 v hvi
      refine { nonempty := ⟨⟨emb i s₀, by change v ∈ D.bag _; rw [glue_bag_child]; exact hs₀⟩⟩,
               preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
      have hloc : ∀ (z : Fin D.k), v ∈ D.bag z.1 →
          ∃ (s : Fin (Ds[i.1]'i.2).k), z = emb i s ∧ v ∈ (Ds[i.1]'i.2).bag s.1 := by
        intro z hz
        rcases glue_node_cases B₀ Ds z with hz0 | ⟨j, s, hzs⟩
        · have : v ∈ D.bag 0 := by rwa [← hz0]
          rw [glue_bag_zero] at this; exact absurd this hv0
        · have hz_eq : z = emb j s := Fin.ext hzs
          have hvs : v ∈ (Ds[j.1]'j.2).bag s.1 := by
            have hz' : v ∈ D.bag (childOffset Ds j.1 + s.1) := by rwa [← hzs]
            rwa [glue_bag_child B₀ Ds j s] at hz'
          have hvj : v ∈ Us j := (hDs_ind j).2.2.2.2.1 s hvs
          have hij : i = j := by
            by_contra hne
            exact hv0 (hUs_inter i j hne (Finset.mem_inter.mpr ⟨hvi, hvj⟩))
          subst hij
          exact ⟨s, hz_eq, hvs⟩
      obtain ⟨sx, hxeq, hsx⟩ := hloc x hx
      obtain ⟨sy, hyeq, hsy⟩ := hloc y hy
      obtain ⟨w⟩ := ((hDs_ind i).2.2.2.2.2.2.2 v hvi).preconnected ⟨sx, hsx⟩ ⟨sy, hsy⟩
      let mapI : (Ds[i.1]'i.2).tree.induce {t | v ∈ (Ds[i.1]'i.2).bag t.1} →g
          D.tree.induce {t | v ∈ D.bag t.1} :=
        ⟨fun x => ⟨emb i x.1, by change v ∈ D.bag _; rw [glue_bag_child]; exact x.2⟩, fun h => hadj_child i _ _ h⟩
      exact ⟨(w.map mapI).copy (Subtype.ext hxeq.symm) (Subtype.ext hyeq.symm)⟩

end GlueTree

/-! ## `[HLMR, Lemma 18]`: Modular step lemmas and main induction -/

section HLMR18

private lemma sep_no_cross_adj {J : Graph} (hJ : J.IsValid)
    {A B : GraphMinor.Hypergraph ℕ (Fin J.m)}
    (hsep : (toHypergraph J hJ).IsSeparation A B)
    {u v : ℕ} (hu : u ∈ A.vertexSet ∧ u ∉ B.vertexSet)
    (hv : v ∈ B.vertexSet ∧ v ∉ A.vertexSet) : ¬ J.adj.Adj u v := by
  have hgs := hypergraph_sep_to_graph_sep hJ hsep
  exact hgs.2 u (Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).mpr hu.1,
      fun h => hu.2 ((Set.Finite.mem_toFinset _).mp h)⟩)
    v (Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).mpr hv.1,
      fun h => hv.2 ((Set.Finite.mem_toFinset _).mp h)⟩)

private lemma isSep_symm {m : ℕ} {H A B : GraphMinor.Hypergraph ℕ (Fin m)}
    (hsep : H.IsSeparation A B) : H.IsSeparation B A :=
  ⟨hsep.right_le, hsep.left_le, by
    rw [← hsep.union_eq]
    exact GraphMinor.Hypergraph.ext (Set.union_comm _ _) (Set.union_comm _ _)
      (by funext e v; exact propext or_comm),
    by
      have hcomm : (B ∩ A).edgeSet = (A ∩ B).edgeSet := Set.inter_comm _ _
      rw [hcomm]; exact hsep.edgeSet_inter_eq⟩

private lemma sepOrder_comm {m : ℕ} (A B : GraphMinor.Hypergraph ℕ (Fin m)) :
    A.separationOrder B = B.separationOrder A := by
  unfold Hypergraph.separationOrder
  congr 1; ext x; simp [and_comm]

private lemma sepOrder_eq_card {m : ℕ} (A B : GraphMinor.Hypergraph ℕ (Fin m)) :
    A.separationOrder B = (A.vertexSet_finite.toFinset ∩ B.vertexSet_finite.toFinset).card := by
  unfold Hypergraph.separationOrder
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

private lemma sep_subset_union {J : Graph} (hJ : J.IsValid)
    {A B : GraphMinor.Hypergraph ℕ (Fin J.m)}
    (hsep : (toHypergraph J hJ).IsSeparation A B) {W : Finset ℕ} (hWJ : W ⊆ Finset.range J.n) :
    W ⊆ A.vertexSet_finite.toFinset ∪ B.vertexSet_finite.toFinset := by
  intro x hx
  have hxH : x ∈ (toHypergraph J hJ).vertexSet := Finset.mem_coe.mpr (hWJ hx)
  rw [← hsep.union_eq] at hxH
  rcases hxH with hxA | hxB
  · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hxA)
  · exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hxB)

private noncomputable def compInAvoiding (J : Graph) (W S : Finset ℕ) (w : ℕ) : Finset ℕ :=
  letI := Classical.decPred fun u =>
    ∃ (hw : w ∈ W \ S) (hu : u ∈ W \ S),
      (J.adj.induce {x : ℕ | x ∈ W \ S}).Reachable ⟨w, hw⟩ ⟨u, hu⟩
  (W \ S).filter fun u =>
    ∃ (hw : w ∈ W \ S) (hu : u ∈ W \ S),
      (J.adj.induce {x : ℕ | x ∈ W \ S}).Reachable ⟨w, hw⟩ ⟨u, hu⟩

/-- The inductive goal on a separated piece `(W, R)` of `J`. -/
private def PieceDecomp (J : Graph) (Z : Finset ℕ) (k : ℕ) (W R : Finset ℕ) : Prop :=
  ∃ (U : Finset ℕ) (D : TreeDecomp) (_ : 0 < D.k),
    R ⊆ U ∧ U ⊆ W ∧ Z ∩ W ⊆ U ∧
    D.IsInducedTreeDecomp J U ∧
    R ⊆ D.bag 0 ∧
    (∀ t : Fin D.k, (D.bag t.1).card ≤ 10 * k - 11) ∧
    (∀ w : ℕ, ∀ hw : w ∈ W ∧ w ∉ U, ∃ t : Fin D.k,
      ∀ u ∈ U,
        (∃ w' : ℕ, ∃ hw' : w' ∈ W ∧ w' ∉ U,
          (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ U}).Reachable ⟨w, hw⟩ ⟨w', hw'⟩ ∧
          J.adj.Adj w' u) →
        u ∈ D.bag t.1)

/-- Step for the not-`Z`-focused case: `(A, B)` has order `< k`, `|Af ∩ R| ≤ 3k - 4`, and `Z ⊆ A`. -/
private lemma hlmr_step_not_focused {J : Graph} (hJ : J.IsValid) {Z W R : Finset ℕ} {k : ℕ}
    (hk : 2 ≤ k) (hWJ : W ⊆ Finset.range J.n) (hRW : R ⊆ W) (hReq : R.card = 7 * k - 8)
    (hbdry : ∀ u ∈ W \ R, ∀ v < J.n, v ∉ W → ¬ J.adj.Adj u v)
    {A B : GraphMinor.Hypergraph ℕ (Fin J.m)}
    (hsep : (toHypergraph J hJ).IsSeparation A B)
    (hord_lt : A.separationOrder B < k)
    (hRA_le : (A.vertexSet_finite.toFinset ∩ R).card ≤ 3 * k - 4)
    (hZA : (Z : Set ℕ) ⊆ A.vertexSet)
    (ih : ∀ W' R', W' ⊆ Finset.range J.n → R' ⊆ W' → R'.card ≤ 7 * k - 8 →
      2 * W'.card - R'.card < 2 * W.card - R.card →
      (∀ u ∈ W' \ R', ∀ v < J.n, v ∉ W' → ¬ J.adj.Adj u v) →
      PieceDecomp J Z k W' R') :
    PieceDecomp J Z k W R := by
  classical
  let Af := A.vertexSet_finite.toFinset
  let Bf := B.vertexSet_finite.toFinset
  change (Af ∩ R).card ≤ 3 * k - 4 at hRA_le
  have hord : (Af ∩ Bf).card < k := by rw [← sepOrder_eq_card]; exact hord_lt
  have hWcov : W ⊆ Af ∪ Bf := sep_subset_union hJ hsep hWJ
  let W' := W ∩ Af
  let S := W ∩ (Af ∩ Bf)
  let R' := (R ∩ Af) ∪ S
  let B₀ := R ∪ S
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hR'W' : R' ⊆ W' := Finset.union_subset
    (Finset.inter_subset_inter_right hRW)
    (Finset.inter_subset_inter_left Finset.inter_subset_left)
  have hR'card : R'.card ≤ 7 * k - 8 := by
    have h1 : R'.card ≤ (R ∩ Af).card + S.card := Finset.card_union_le _ _
    have h2 : (R ∩ Af).card = (Af ∩ R).card := by rw [Finset.inter_comm]
    have h3 : S.card ≤ (Af ∩ Bf).card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hWdiff : 4 * k - 4 ≤ W.card - W'.card := by
    have hsub : R \ Af ⊆ W \ W' := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hRW (Finset.mem_sdiff.mp hx).1, fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).2⟩
    have hc1 : (R \ Af).card + (R ∩ Af).card = R.card := Finset.card_sdiff_add_card_inter R Af
    have hc2 : (W \ W').card + W'.card = W.card := by
      have := Finset.card_sdiff_add_card_inter W W'
      rwa [Finset.inter_eq_right.mpr Finset.inter_subset_left] at this
    have hle := Finset.card_le_card hsub
    rw [Finset.inter_comm] at hc1; omega
  have hm' : 2 * W'.card - R'.card < 2 * W.card - R.card := by
    have h1 : W'.card ≤ W.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : R'.card ≤ W'.card := Finset.card_le_card hR'W'
    have h3 : R.card ≤ W.card := Finset.card_le_card hRW
    omega
  have hbdry' : ∀ u ∈ W' \ R', ∀ v < J.n, v ∉ W' → ¬ J.adj.Adj u v := by
    intro u hu v hv hvW' hadj
    have huW' := (Finset.mem_sdiff.mp hu).1; have huR' := (Finset.mem_sdiff.mp hu).2
    have huW := (Finset.mem_inter.mp huW').1; have huA := (Finset.mem_inter.mp huW').2
    have huR : u ∉ R := fun h => huR' (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, huA⟩))
    have huB : u ∉ Bf := fun h => huR' (Finset.mem_union_right _
      (Finset.mem_inter.mpr ⟨huW, Finset.mem_inter.mpr ⟨huA, h⟩⟩))
    have hvW : v ∈ W := by by_contra h; exact hbdry u (Finset.mem_sdiff.mpr ⟨huW, huR⟩) v hv h hadj
    have hvA : v ∉ Af := fun h => hvW' (Finset.mem_inter.mpr ⟨hvW, h⟩)
    have hvB : v ∈ Bf := (Finset.mem_union.mp (hWcov hvW)).resolve_left hvA
    exact sep_no_cross_adj hJ hsep
      ⟨(Set.Finite.mem_toFinset _).mp huA, fun h => huB ((Set.Finite.mem_toFinset _).mpr h)⟩
      ⟨(Set.Finite.mem_toFinset _).mp hvB, fun h => hvA ((Set.Finite.mem_toFinset _).mpr h)⟩ hadj
  obtain ⟨U', D', hD'k, hR'U', hU'W', hZW', hD'ind, hR'0, hD'card, homit'⟩ :=
    ih W' R' (Finset.inter_subset_left.trans hWJ) hR'W' hR'card hm' hbdry'
  have hB₀_inter : B₀ ∩ U' ⊆ D'.bag 0 := fun x hx => by
    have hxB₀ := (Finset.mem_inter.mp hx).1; have hxU' := (Finset.mem_inter.mp hx).2
    have hxA := (Finset.mem_inter.mp (hU'W' hxU')).2
    apply hR'0
    rcases Finset.mem_union.mp hxB₀ with hxR | hxS
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxR, hxA⟩)
    · exact Finset.mem_union_right _ hxS
  have hNoB₀E : ∀ u ∈ B₀ \ U', ∀ v ∈ U' \ B₀, ¬ J.adj.Adj u v := by
    intro u hu v hv hadj
    have huB₀ := (Finset.mem_sdiff.mp hu).1; have huU' := (Finset.mem_sdiff.mp hu).2
    have hvU' := (Finset.mem_sdiff.mp hv).1; have hvB₀ := (Finset.mem_sdiff.mp hv).2
    have hvW := (Finset.mem_inter.mp (hU'W' hvU')).1; have hvA := (Finset.mem_inter.mp (hU'W' hvU')).2
    have hvB : v ∉ Bf := fun h => hvB₀ (Finset.mem_union_right _
      (Finset.mem_inter.mpr ⟨hvW, Finset.mem_inter.mpr ⟨hvA, h⟩⟩))
    have huA : u ∉ Af := fun h => by
      rcases Finset.mem_union.mp huB₀ with huR | huS
      · exact huU' (hR'U' (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huR, h⟩)))
      · exact huU' (hR'U' (Finset.mem_union_right _ huS))
    have huW : u ∈ W := by rcases Finset.mem_union.mp huB₀ with h | h; exact hRW h; exact (Finset.mem_inter.mp h).1
    have huB : u ∈ Bf := (Finset.mem_union.mp (hWcov huW)).resolve_left huA
    exact sep_no_cross_adj hJ hsep
      ⟨(Set.Finite.mem_toFinset _).mp hvA, fun h => hvB ((Set.Finite.mem_toFinset _).mpr h)⟩
      ⟨(Set.Finite.mem_toFinset _).mp huB, fun h => huA ((Set.Finite.mem_toFinset _).mpr h)⟩
      (J.adj.adj_symm hadj)
  have hglue := glueTreeDecomps_isInduced (J := J) (B₀ := B₀) (Ds := [D']) (Us := fun _ => U')
    (fun _ => hRne.mono Finset.subset_union_left)
    (fun i => by have : i.1 = 0 := Nat.lt_one_iff.mp i.2; simpa [this] using hD'ind)
    (fun i => by have : i.1 = 0 := Nat.lt_one_iff.mp i.2; simpa [this] using hD'k)
    (fun i => by have : i.1 = 0 := Nat.lt_one_iff.mp i.2; simpa [this] using hB₀_inter)
    (fun i j hne => absurd (Fin.ext (by have := i.2; have := j.2; simp at *)) hne)
    (fun i j hne => absurd (Fin.ext (by have := i.2; have := j.2; simp at *)) hne)
    (fun _ => hNoB₀E)
  have hUeq : B₀ ∪ (Finset.univ : Finset (Fin [D'].length)).biUnion (fun _ => U') = B₀ ∪ U' := by ext x; simp
  dsimp only at hglue
  rw [hUeq] at hglue
  let D := glueTreeDecomps B₀ [D']
  have hDk : 0 < D.k := by rw [glue_k]; unfold childOffset; omega
  have hB₀card : B₀.card ≤ 10 * k - 11 := by
    have h1 : B₀.card ≤ R.card + S.card := Finset.card_union_le R S
    have h2 : S.card ≤ (Af ∩ Bf).card := Finset.card_le_card Finset.inter_subset_right
    omega
  refine ⟨B₀ ∪ U', D, hDk, Finset.subset_union_left.trans Finset.subset_union_left,
    Finset.union_subset (Finset.union_subset hRW Finset.inter_subset_left)
      (hU'W'.trans Finset.inter_subset_left), ?_, hglue.1,
    by rw [hglue.2.1]; exact Finset.subset_union_left, ?_, ?_⟩
  · intro x hx
    have hxZ := (Finset.mem_inter.mp hx).1; have hxW := (Finset.mem_inter.mp hx).2
    have hxA : x ∈ Af := (Set.Finite.mem_toFinset _).mpr (hZA (Finset.mem_coe.mpr hxZ))
    exact Finset.mem_union_right _ (hZW' (Finset.mem_inter.mpr ⟨hxZ, Finset.mem_inter.mpr ⟨hxW, hxA⟩⟩))
  · intro t
    rcases hglue.2.2 t with ht | ⟨i, s, ht⟩
    · rw [ht]; exact hB₀card
    · have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
      rw [ht]; simpa [hi0] using hD'card ⟨s.1, by simpa [hi0] using s.2⟩
  · intro w hw
    by_cases hwA : w ∈ Af
    · obtain ⟨t', ht'⟩ := homit' w ⟨Finset.mem_inter.mpr ⟨hw.1, hwA⟩, fun h => hw.2 (Finset.mem_union_right _ h)⟩
      refine ⟨⟨childOffset [D'] 0 + t'.1, by
        rw [glue_k]
        have h1 := childOffset_succ [D'] (show 0 < ([D'] : List TreeDecomp).length by simp)
        simp only [List.length_cons, List.length_nil, List.getElem_cons_zero] at h1 ⊢
        have := t'.2; omega⟩, ?_⟩
      change ∀ u ∈ B₀ ∪ U', _ → u ∈ D.bag (childOffset [D'] 0 + t'.1)
      rw [glue_bag_child B₀ [D'] ⟨0, by simp⟩ t']
      intro u hu ⟨w', hw', ⟨p⟩, hadj⟩
      have hwalkA : ∀ {x y : {v : ℕ // v ∈ W ∧ v ∉ B₀ ∪ U'}},
          (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ B₀ ∪ U'}).Walk x y → x.1 ∈ Af → y.1 ∈ Af := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons a b c hab _ ihq =>
          intro haA
          have haB : a.1 ∉ Bf := fun h => a.2.2 (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨a.2.1, Finset.mem_inter.mpr ⟨haA, h⟩⟩)))
          have hbA : b.1 ∈ Af := by
            by_contra hbA
            have hbB : b.1 ∈ Bf := (Finset.mem_union.mp (hWcov b.2.1)).resolve_left hbA
            exact sep_no_cross_adj hJ hsep
              ⟨(Set.Finite.mem_toFinset _).mp haA, fun h => haB ((Set.Finite.mem_toFinset _).mpr h)⟩
              ⟨(Set.Finite.mem_toFinset _).mp hbB, fun h => hbA ((Set.Finite.mem_toFinset _).mpr h)⟩ hab
          exact ihq hbA
      have hlift : ∀ {x y : {v : ℕ // v ∈ W ∧ v ∉ B₀ ∪ U'}}
          (q : (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ B₀ ∪ U'}).Walk x y) (hxA : x.1 ∈ Af) (hyA : y.1 ∈ Af),
          (J.adj.induce {v : ℕ | v ∈ W' ∧ v ∉ U'}).Reachable
            ⟨x.1, Finset.mem_inter.mpr ⟨x.2.1, hxA⟩, fun h => x.2.2 (Finset.mem_union_right _ h)⟩
            ⟨y.1, Finset.mem_inter.mpr ⟨y.2.1, hyA⟩, fun h => y.2.2 (Finset.mem_union_right _ h)⟩ := by
        intro x y q
        induction q with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | @cons a b c hab q' ihq =>
          intro haA hcA
          have hbA := hwalkA (.cons hab .nil) haA
          have hstep : (J.adj.induce {v : ℕ | v ∈ W' ∧ v ∉ U'}).Adj
              ⟨a.1, Finset.mem_inter.mpr ⟨a.2.1, haA⟩, fun h => a.2.2 (Finset.mem_union_right _ h)⟩
              ⟨b.1, Finset.mem_inter.mpr ⟨b.2.1, hbA⟩, fun h => b.2.2 (Finset.mem_union_right _ h)⟩ := hab
          exact hstep.reachable.trans (ihq hbA hcA)
      have hw'A : w' ∈ Af := hwalkA p hwA
      have hw'B : w' ∉ Bf := fun h => hw'.2 (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw'.1, Finset.mem_inter.mpr ⟨hw'A, h⟩⟩)))
      have huW : u ∈ W := by
        rcases Finset.mem_union.mp hu with h | h
        · rcases Finset.mem_union.mp h with hR | hS; exact hRW hR; exact (Finset.mem_inter.mp hS).1
        · exact (Finset.mem_inter.mp (hU'W' h)).1
      have huA : u ∈ Af := by
        by_contra huA
        have huB : u ∈ Bf := (Finset.mem_union.mp (hWcov huW)).resolve_left huA
        exact sep_no_cross_adj hJ hsep
          ⟨(Set.Finite.mem_toFinset _).mp hw'A, fun h => hw'B ((Set.Finite.mem_toFinset _).mpr h)⟩
          ⟨(Set.Finite.mem_toFinset _).mp huB, fun h => huA ((Set.Finite.mem_toFinset _).mpr h)⟩ hadj
      have huU' : u ∈ U' := by
        rcases Finset.mem_union.mp hu with h | h
        · apply hR'U'
          rcases Finset.mem_union.mp h with hR | hS
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hR, huA⟩)
          · exact Finset.mem_union_right _ hS
        · exact h
      exact ht' u huU' ⟨w', ⟨Finset.mem_inter.mpr ⟨hw'.1, hw'A⟩, fun h => hw'.2 (Finset.mem_union_right _ h)⟩,
        hlift p hwA hw'A, hadj⟩
    · refine ⟨⟨0, hDk⟩, ?_⟩
      change ∀ u ∈ B₀ ∪ U', _ → u ∈ D.bag 0
      rw [hglue.2.1]
      intro u hu ⟨w', hw', ⟨p⟩, hadj⟩
      have hwalkNotA : ∀ {x y : {v : ℕ // v ∈ W ∧ v ∉ B₀ ∪ U'}},
          (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ B₀ ∪ U'}).Walk x y → x.1 ∉ Af → y.1 ∉ Af := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons a b c hab _ ihq =>
          intro haA
          have haB : a.1 ∈ Bf := (Finset.mem_union.mp (hWcov a.2.1)).resolve_left haA
          have hbA : b.1 ∉ Af := fun hbA => by
            have hbB : b.1 ∉ Bf := fun h => b.2.2 (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨b.2.1, Finset.mem_inter.mpr ⟨hbA, h⟩⟩)))
            exact sep_no_cross_adj hJ hsep
              ⟨(Set.Finite.mem_toFinset _).mp hbA, fun h => hbB ((Set.Finite.mem_toFinset _).mpr h)⟩
              ⟨(Set.Finite.mem_toFinset _).mp haB, fun h => haA ((Set.Finite.mem_toFinset _).mpr h)⟩
              (J.adj.adj_symm hab)
          exact ihq hbA
      have hw'A : w' ∉ Af := hwalkNotA p hwA
      have hw'B : w' ∈ Bf := (Finset.mem_union.mp (hWcov hw'.1)).resolve_left hw'A
      by_contra huB₀
      have huU' := (Finset.mem_union.mp hu).resolve_left huB₀
      have huW := (Finset.mem_inter.mp (hU'W' huU')).1; have huA := (Finset.mem_inter.mp (hU'W' huU')).2
      have huB : u ∉ Bf := fun h => huB₀ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨huW, Finset.mem_inter.mpr ⟨huA, h⟩⟩))
      exact sep_no_cross_adj hJ hsep
        ⟨(Set.Finite.mem_toFinset _).mp huA, fun h => huB ((Set.Finite.mem_toFinset _).mpr h)⟩
        ⟨(Set.Finite.mem_toFinset _).mp hw'B, fun h => hw'A ((Set.Finite.mem_toFinset _).mpr h)⟩
        (J.adj.adj_symm hadj)

/-- Step for Axiom (T2) failure: three separations `(A_i, B_i)` of order `< k` with
`|A_i ∩ R| ≤ 3k - 4` cover `toHypergraph J hJ`. -/
private lemma hlmr_step_T2 {J : Graph} (hJ : J.IsValid) {Z W R : Finset ℕ} {k : ℕ}
    (hk : 2 ≤ k) (hWJ : W ⊆ Finset.range J.n) (hRW : R ⊆ W) (hReq : R.card = 7 * k - 8)
    (hbdry : ∀ u ∈ W \ R, ∀ v < J.n, v ∉ W → ¬ J.adj.Adj u v)
    {A₁ B₁ A₂ B₂ A₃ B₃ : GraphMinor.Hypergraph ℕ (Fin J.m)}
    (h1 : (toHypergraph J hJ).IsSeparation A₁ B₁ ∧ A₁.separationOrder B₁ < k ∧
      (A₁.vertexSet_finite.toFinset ∩ R).card ≤ 3 * k - 4)
    (h2 : (toHypergraph J hJ).IsSeparation A₂ B₂ ∧ A₂.separationOrder B₂ < k ∧
      (A₂.vertexSet_finite.toFinset ∩ R).card ≤ 3 * k - 4)
    (h3 : (toHypergraph J hJ).IsSeparation A₃ B₃ ∧ A₃.separationOrder B₃ < k ∧
      (A₃.vertexSet_finite.toFinset ∩ R).card ≤ 3 * k - 4)
    (hcov : A₁ ∪ A₂ ∪ A₃ = toHypergraph J hJ)
    (ih : ∀ W' R', W' ⊆ Finset.range J.n → R' ⊆ W' → R'.card ≤ 7 * k - 8 →
      2 * W'.card - R'.card < 2 * W.card - R.card →
      (∀ u ∈ W' \ R', ∀ v < J.n, v ∉ W' → ¬ J.adj.Adj u v) →
      PieceDecomp J Z k W' R') :
    PieceDecomp J Z k W R := by
  classical
  let Af₁ := A₁.vertexSet_finite.toFinset; let Bf₁ := B₁.vertexSet_finite.toFinset
  let Af₂ := A₂.vertexSet_finite.toFinset; let Bf₂ := B₂.vertexSet_finite.toFinset
  let Af₃ := A₃.vertexSet_finite.toFinset; let Bf₃ := B₃.vertexSet_finite.toFinset
  let S := W ∩ ((Af₁ ∩ Bf₁) ∪ (Af₂ ∩ Bf₂) ∪ (Af₃ ∩ Bf₃))
  let B₀ := R ∪ S
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hScard : S.card ≤ 3 * k - 3 := by
    have hle1 : S.card ≤ ((Af₁ ∩ Bf₁) ∪ (Af₂ ∩ Bf₂) ∪ (Af₃ ∩ Bf₃)).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hle2 : ((Af₁ ∩ Bf₁) ∪ (Af₂ ∩ Bf₂) ∪ (Af₃ ∩ Bf₃)).card ≤
        (Af₁ ∩ Bf₁).card + (Af₂ ∩ Bf₂).card + (Af₃ ∩ Bf₃).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have ho1 : (Af₁ ∩ Bf₁).card < k := by rw [← sepOrder_eq_card]; exact h1.2.1
    have ho2 : (Af₂ ∩ Bf₂).card < k := by rw [← sepOrder_eq_card]; exact h2.2.1
    have ho3 : (Af₃ ∩ Bf₃).card < k := by rw [← sepOrder_eq_card]; exact h3.2.1
    omega
  have hB₀card : B₀.card ≤ 10 * k - 11 := by
    have h1 : B₀.card ≤ R.card + S.card := Finset.card_union_le R S
    omega
  have hB₀sub : B₀ ⊆ W := Finset.union_subset hRW Finset.inter_subset_left
  let compsSet : Finset (Finset ℕ) := (W \ B₀).image (compInAvoiding J W B₀)
  let comps : List (Finset ℕ) := compsSet.toList
  have hcomp_prop : ∀ C ∈ comps,
      C.Nonempty ∧ C ⊆ W \ B₀ ∧
      (∀ u ∈ C, ∀ v ∈ W \ B₀, J.adj.Adj u v → v ∈ C) ∧
      (∃ i : Fin 3,
        let Ai := match i with | ⟨0, _⟩ => Af₁ | ⟨1, _⟩ => Af₂ | ⟨2, _⟩ => Af₃
        let Bi := match i with | ⟨0, _⟩ => Bf₁ | ⟨1, _⟩ => Bf₂ | ⟨2, _⟩ => Bf₃
        C ⊆ Ai \ Bi ∧ (Ai ∩ R).card ≤ 3 * k - 4 ∧
          ∀ u ∈ C, ∀ v ∈ W, J.adj.Adj u v → v ∈ Ai) := by
    intro C hC
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hC)
    have hself : w₀ ∈ compInAvoiding J W B₀ w₀ := by
      simp only [compInAvoiding, Finset.mem_filter]
      exact ⟨hw₀, hw₀, hw₀, SimpleGraph.Reachable.refl _⟩
    have hsub : compInAvoiding J W B₀ w₀ ⊆ W \ B₀ := fun x hx => by
      simp only [compInAvoiding, Finset.mem_filter] at hx
      exact hx.1
    have hclosed : ∀ u ∈ compInAvoiding J W B₀ w₀, ∀ v ∈ W \ B₀, J.adj.Adj u v →
        v ∈ compInAvoiding J W B₀ w₀ := by
      intro u hu v hv huv
      simp only [compInAvoiding, Finset.mem_filter] at hu ⊢
      obtain ⟨_, hw', hu', hr⟩ := hu
      exact ⟨hv, hw', hv, hr.trans (SimpleGraph.Adj.reachable (show (J.adj.induce {x | x ∈ W \ B₀}).Adj ⟨u, hu'⟩ ⟨v, hv⟩ from huv))⟩
    have hw₀H : w₀ ∈ (toHypergraph J hJ).vertexSet := Finset.mem_coe.mpr (hWJ (Finset.mem_sdiff.mp hw₀).1)
    rw [← hcov] at hw₀H
    have hchoose : ∀ (Ai Bi : GraphMinor.Hypergraph ℕ (Fin J.m)),
        (toHypergraph J hJ).IsSeparation Ai Bi →
        (Ai.vertexSet_finite.toFinset ∩ R).card ≤ 3 * k - 4 →
        (Ai.vertexSet_finite.toFinset ∩ Bi.vertexSet_finite.toFinset) ∩ W ⊆ S →
        w₀ ∈ Ai.vertexSet →
        compInAvoiding J W B₀ w₀ ⊆ Ai.vertexSet_finite.toFinset \ Bi.vertexSet_finite.toFinset ∧
        (Ai.vertexSet_finite.toFinset ∩ R).card ≤ 3 * k - 4 ∧
        ∀ u ∈ compInAvoiding J W B₀ w₀, ∀ v ∈ W, J.adj.Adj u v → v ∈ Ai.vertexSet_finite.toFinset := by
      intro Ai Bi hsepAi hRAi hSi hw₀Ai
      have hWcovAi := sep_subset_union hJ hsepAi hWJ
      have hwalk_Ai : ∀ {x y : {v : ℕ // v ∈ W \ B₀}},
          (J.adj.induce {v : ℕ | v ∈ W \ B₀}).Walk x y →
          x.1 ∈ Ai.vertexSet_finite.toFinset → y.1 ∈ Ai.vertexSet_finite.toFinset := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons a b c hab _ ihq =>
          intro haA
          have haW := (Finset.mem_sdiff.mp a.2).1; have haB₀ := (Finset.mem_sdiff.mp a.2).2
          have haB : a.1 ∉ Bi.vertexSet_finite.toFinset := fun h => haB₀
            (Finset.mem_union_right _ (hSi (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨haA, h⟩, haW⟩)))
          have hbA : b.1 ∈ Ai.vertexSet_finite.toFinset := by
            by_contra hbA
            have hbB := (Finset.mem_union.mp (hWcovAi (Finset.mem_sdiff.mp b.2).1)).resolve_left hbA
            exact sep_no_cross_adj hJ hsepAi
              ⟨(Set.Finite.mem_toFinset _).mp haA, fun h => haB ((Set.Finite.mem_toFinset _).mpr h)⟩
              ⟨(Set.Finite.mem_toFinset _).mp hbB, fun h => hbA ((Set.Finite.mem_toFinset _).mpr h)⟩ hab
          exact ihq hbA
      have hCin : compInAvoiding J W B₀ w₀ ⊆ Ai.vertexSet_finite.toFinset \ Bi.vertexSet_finite.toFinset := by
        intro u hu
        simp only [compInAvoiding, Finset.mem_filter] at hu
        obtain ⟨huSdiff, _, _, ⟨p⟩⟩ := hu
        have huA := hwalk_Ai p ((Set.Finite.mem_toFinset _).mpr hw₀Ai)
        have huB : u ∉ Bi.vertexSet_finite.toFinset := fun h => (Finset.mem_sdiff.mp huSdiff).2
          (Finset.mem_union_right _ (hSi (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨huA, h⟩, (Finset.mem_sdiff.mp huSdiff).1⟩)))
        exact Finset.mem_sdiff.mpr ⟨huA, huB⟩
      refine ⟨hCin, hRAi, fun u hu v hvW huv => ?_⟩
      have huAB := Finset.mem_sdiff.mp (hCin hu)
      by_contra hvA
      have hvB := (Finset.mem_union.mp (hWcovAi hvW)).resolve_left hvA
      exact sep_no_cross_adj hJ hsepAi
        ⟨(Set.Finite.mem_toFinset _).mp huAB.1, fun h => huAB.2 ((Set.Finite.mem_toFinset _).mpr h)⟩
        ⟨(Set.Finite.mem_toFinset _).mp hvB, fun h => hvA ((Set.Finite.mem_toFinset _).mpr h)⟩ huv
    refine ⟨⟨w₀, hself⟩, hsub, hclosed, ?_⟩
    rcases hw₀H with (hw₀1 | hw₀2) | hw₀3
    · exact ⟨⟨0, by omega⟩, hchoose A₁ B₁ h1.1 h1.2.2 (fun x hx => by
        have h1' := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨h1'.2, Finset.mem_union_left _ (Finset.mem_union_left _ h1'.1)⟩) hw₀1⟩
    · exact ⟨⟨1, by omega⟩, hchoose A₂ B₂ h2.1 h2.2.2 (fun x hx => by
        have h1' := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨h1'.2, Finset.mem_union_left _ (Finset.mem_union_right _ h1'.1)⟩) hw₀2⟩
    · exact ⟨⟨2, by omega⟩, hchoose A₃ B₃ h3.1 h3.2.2 (fun x hx => by
        have h1' := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨h1'.2, Finset.mem_union_right _ h1'.1⟩) hw₀3⟩
  let nbrC (C : Finset ℕ) : Finset ℕ := B₀.filter fun u => ∃ v ∈ C, J.adj.Adj v u
  have hchild_ex : ∀ idx : Fin comps.length,
      PieceDecomp J Z k (comps[idx.1]'idx.2 ∪ nbrC (comps[idx.1]'idx.2)) (nbrC (comps[idx.1]'idx.2)) := by
    intro idx
    set C := comps[idx.1]'idx.2
    set Rc := nbrC C
    set Wc := C ∪ Rc
    obtain ⟨_, hCsub, hCclosed, j, hCj, hRjcard, hCadjA⟩ := hcomp_prop C (List.getElem_mem idx.2)
    set Aj := match j with | ⟨0, _⟩ => Af₁ | ⟨1, _⟩ => Af₂ | ⟨2, _⟩ => Af₃
    have hWc_sub_W : Wc ⊆ W := Finset.union_subset (hCsub.trans Finset.sdiff_subset)
      ((Finset.filter_subset _ _).trans hB₀sub)
    have hRc_sub_Aj : Rc ⊆ Aj := fun u hu => by
      obtain ⟨huB₀, v, hvC, hvu⟩ := Finset.mem_filter.mp hu
      exact hCadjA v hvC u (hB₀sub huB₀) hvu
    have hWc_sub_Aj : Wc ⊆ Aj := Finset.union_subset (hCj.trans Finset.sdiff_subset) hRc_sub_Aj
    have hRc_card : Rc.card ≤ 7 * k - 8 := by
      have hsub : Rc ⊆ (Aj ∩ R) ∪ S := fun u hu => by
        have huB₀ := (Finset.mem_filter.mp hu).1; have huAj := hRc_sub_Aj hu
        rcases Finset.mem_union.mp huB₀ with huR | huS
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huAj, huR⟩)
        · exact Finset.mem_union_right _ huS
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hWdiff : 4 * k - 4 ≤ W.card - Wc.card := by
      have hsub : R \ Aj ⊆ W \ Wc := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hRW (Finset.mem_sdiff.mp hx).1, fun h => (Finset.mem_sdiff.mp hx).2 (hWc_sub_Aj h)⟩
      have hc1 : (R \ Aj).card + (R ∩ Aj).card = R.card := Finset.card_sdiff_add_card_inter R Aj
      have hc2 : (W \ Wc).card + Wc.card = W.card := by
        have := Finset.card_sdiff_add_card_inter W Wc
        rwa [Finset.inter_eq_right.mpr hWc_sub_W] at this
      have hle := Finset.card_le_card hsub
      rw [Finset.inter_comm] at hc1; omega
    have hm' : 2 * Wc.card - Rc.card < 2 * W.card - R.card := by
      have h1 : Wc.card ≤ W.card := Finset.card_le_card hWc_sub_W
      have h2 : Rc.card ≤ Wc.card := Finset.card_le_card Finset.subset_union_right
      have h3 : R.card ≤ W.card := Finset.card_le_card hRW
      omega
    have hbdry' : ∀ u ∈ Wc \ Rc, ∀ v < J.n, v ∉ Wc → ¬ J.adj.Adj u v := by
      intro u hu v hv hvWc hadj
      have huC : u ∈ C := (Finset.mem_union.mp (Finset.mem_sdiff.mp hu).1).resolve_right (Finset.mem_sdiff.mp hu).2
      have huW := (Finset.mem_sdiff.mp (hCsub huC)).1
      have huR : u ∉ R := fun h => (Finset.mem_sdiff.mp (hCsub huC)).2 (Finset.mem_union_left _ h)
      have hvW : v ∈ W := by by_contra h; exact hbdry u (Finset.mem_sdiff.mpr ⟨huW, huR⟩) v hv h hadj
      by_cases hvB₀ : v ∈ B₀
      · exact hvWc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvB₀, u, huC, hadj⟩))
      · exact hvWc (Finset.mem_union_left _ (hCclosed u huC v (Finset.mem_sdiff.mpr ⟨hvW, hvB₀⟩) hadj))
    exact ih Wc Rc (hWc_sub_W.trans hWJ) Finset.subset_union_right hRc_card hm' hbdry'
  choose Uc Dc hDck hRcUc hUcWc hZWc hDcind hRc0 hDccard homitc using hchild_ex
  let DsList : List TreeDecomp := List.ofFn Dc
  have hDsLen : DsList.length = comps.length := List.length_ofFn
  let Us' : Fin DsList.length → Finset ℕ := fun i => Uc ⟨i.1, hDsLen ▸ i.2⟩
  have hDsGet : ∀ i : Fin DsList.length, DsList[i.1]'i.2 = Dc ⟨i.1, hDsLen ▸ i.2⟩ := fun i => by simp [DsList]
  have hcomps_disj : ∀ i j : Fin comps.length, i ≠ j → Disjoint (comps[i.1]'i.2) (comps[j.1]'j.2) := by
    intro i j hne
    have hnd : comps.Nodup := Finset.nodup_toList compsSet
    have hne_set : comps[i.1]'i.2 ≠ comps[j.1]'j.2 := fun h => hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    obtain ⟨w₁, _, heq₁⟩ := Finset.mem_image.mp (Finset.mem_toList.mp (List.getElem_mem i.2))
    obtain ⟨w₂, _, heq₂⟩ := Finset.mem_image.mp (Finset.mem_toList.mp (List.getElem_mem j.2))
    rw [← heq₁, ← heq₂] at hne_set ⊢
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂; apply hne_set
    simp only [compInAvoiding, Finset.mem_filter] at hx₁ hx₂
    obtain ⟨_, hw1', _, hr1⟩ := hx₁; obtain ⟨_, hw2', _, hr2⟩ := hx₂
    ext y; simp only [compInAvoiding, Finset.mem_filter]
    exact ⟨fun ⟨hy, _, hy', hry⟩ => ⟨hy, hw2', hy', hr2.trans (hr1.symm.trans hry)⟩,
           fun ⟨hy, _, hy', hry⟩ => ⟨hy, hw1', hy', hr1.trans (hr2.symm.trans hry)⟩⟩
  have hglue := glueTreeDecomps_isInduced (J := J) (B₀ := B₀) (Ds := DsList) (Us := Us')
    (fun _ => hRne.mono Finset.subset_union_left)
    (fun i => by rw [hDsGet i]; exact hDcind _)
    (fun i => by rw [hDsGet i]; exact hDck _)
    (fun i => by
      rw [hDsGet i]; intro x hx
      have hxB₀ := (Finset.mem_inter.mp hx).1; have hxWc := hUcWc ⟨i.1, hDsLen ▸ i.2⟩ (Finset.mem_inter.mp hx).2
      have hxNotC : x ∉ comps[i.1]'(hDsLen ▸ i.2) := fun h =>
        (Finset.mem_sdiff.mp ((hcomp_prop _ (List.getElem_mem _)).2.1 h)).2 hxB₀
      exact hRc0 ⟨i.1, hDsLen ▸ i.2⟩ ((Finset.mem_union.mp hxWc).resolve_left hxNotC))
    (fun i j hne x hx => by
      by_contra hxB₀
      have hxi := hUcWc ⟨i.1, hDsLen ▸ i.2⟩ (Finset.mem_inter.mp hx).1
      have hxj := hUcWc ⟨j.1, hDsLen ▸ j.2⟩ (Finset.mem_inter.mp hx).2
      have hxCi := (Finset.mem_union.mp hxi).resolve_right (fun h => hxB₀ (Finset.mem_filter.mp h).1)
      have hxCj := (Finset.mem_union.mp hxj).resolve_right (fun h => hxB₀ (Finset.mem_filter.mp h).1)
      exact Finset.disjoint_left.mp (hcomps_disj ⟨i.1, hDsLen ▸ i.2⟩ ⟨j.1, hDsLen ▸ j.2⟩
        (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))) hxCi hxCj)
    (fun i j hne u hu v hv hadj => by
      have huB₀ := (Finset.mem_sdiff.mp hu).2; have hvB₀ := (Finset.mem_sdiff.mp hv).2
      have huCi := (Finset.mem_union.mp (hUcWc _ (Finset.mem_sdiff.mp hu).1)).resolve_right
        (fun h => huB₀ (Finset.mem_filter.mp h).1)
      have hvCj := (Finset.mem_union.mp (hUcWc _ (Finset.mem_sdiff.mp hv).1)).resolve_right
        (fun h => hvB₀ (Finset.mem_filter.mp h).1)
      have hvCi := (hcomp_prop _ (List.getElem_mem _)).2.2.1 u huCi v
        ((hcomp_prop _ (List.getElem_mem _)).2.1 hvCj) hadj
      exact Finset.disjoint_left.mp (hcomps_disj ⟨i.1, hDsLen ▸ i.2⟩ ⟨j.1, hDsLen ▸ j.2⟩
        (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))) hvCi hvCj)
    (fun i u hu v hv hadj => by
      have huB₀ := (Finset.mem_sdiff.mp hu).1; have huUi := (Finset.mem_sdiff.mp hu).2
      have hvCi := (Finset.mem_union.mp (hUcWc _ (Finset.mem_sdiff.mp hv).1)).resolve_right
        (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mp h).1)
      exact huUi (hRcUc _ (Finset.mem_filter.mpr ⟨huB₀, v, hvCi, J.adj.adj_symm hadj⟩)))
  let U := B₀ ∪ Finset.univ.biUnion Us'
  let D := glueTreeDecomps B₀ DsList
  have hDk : 0 < D.k := by rw [glue_k]; unfold childOffset; omega
  refine ⟨U, D, hDk, Finset.subset_union_left.trans Finset.subset_union_left,
    Finset.union_subset hB₀sub (Finset.biUnion_subset.mpr fun i _ =>
      (hUcWc ⟨i.1, hDsLen ▸ i.2⟩).trans (Finset.union_subset
        ((hcomp_prop _ (List.getElem_mem _)).2.1.trans Finset.sdiff_subset)
        ((Finset.filter_subset _ _).trans hB₀sub))), ?_, hglue.1,
    by rw [hglue.2.1]; exact Finset.subset_union_left, ?_, ?_⟩
  · intro x hx
    have hxZ := (Finset.mem_inter.mp hx).1; have hxW := (Finset.mem_inter.mp hx).2
    by_cases hxB₀ : x ∈ B₀
    · exact Finset.mem_union_left _ hxB₀
    · have hmemC : compInAvoiding J W B₀ x ∈ comps :=
        Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hxB₀⟩, rfl⟩)
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmemC
      have hxC : x ∈ comps[idx]'hidx := by
        rw [hget]; simp only [compInAvoiding, Finset.mem_filter]
        exact ⟨Finset.mem_sdiff.mpr ⟨hxW, hxB₀⟩, Finset.mem_sdiff.mpr ⟨hxW, hxB₀⟩,
          Finset.mem_sdiff.mpr ⟨hxW, hxB₀⟩, SimpleGraph.Reachable.refl _⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨idx, hDsLen.symm ▸ hidx⟩,
        Finset.mem_univ _, hZWc ⟨idx, hidx⟩ (Finset.mem_inter.mpr ⟨hxZ, Finset.mem_union_left _ hxC⟩)⟩)
  · intro t
    rcases hglue.2.2 t with ht | ⟨i, s, ht⟩
    · rw [ht]; exact hB₀card
    · rw [ht]
      have h1 : DsList[i.1]'i.2 = Dc ⟨i.1, hDsLen ▸ i.2⟩ := hDsGet i
      exact (congrArg (fun X : TreeDecomp => (X.bag s.1).card) h1).trans_le
        (hDccard ⟨i.1, hDsLen ▸ i.2⟩ ⟨s.1, h1 ▸ s.2⟩)
  · intro w hw
    have hwB₀ : w ∉ B₀ := fun h => hw.2 (Finset.mem_union_left _ h)
    have hmemC : compInAvoiding J W B₀ w ∈ comps :=
      Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hw.1, hwB₀⟩, rfl⟩)
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmemC
    have hwC : w ∈ comps[idx]'hidx := by
      rw [hget]; simp only [compInAvoiding, Finset.mem_filter]
      exact ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwB₀⟩, Finset.mem_sdiff.mpr ⟨hw.1, hwB₀⟩,
        Finset.mem_sdiff.mpr ⟨hw.1, hwB₀⟩, SimpleGraph.Reachable.refl _⟩
    have hwUc : w ∉ Uc ⟨idx, hidx⟩ := fun h => hw.2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨idx, hDsLen.symm ▸ hidx⟩, Finset.mem_univ _, h⟩))
    obtain ⟨tc, htc⟩ := homitc ⟨idx, hidx⟩ w ⟨Finset.mem_union_left _ hwC, hwUc⟩
    let iD : Fin DsList.length := ⟨idx, hDsLen.symm ▸ hidx⟩
    let tc' : Fin (DsList[iD.1]'iD.2).k := ⟨tc.1, by rw [hDsGet iD]; exact tc.2⟩
    refine ⟨⟨childOffset DsList iD.1 + tc'.1, by
      rw [glue_k]; have hle := childOffset_mono DsList iD.2
      rw [childOffset_succ DsList iD.2] at hle; have := tc'.2; omega⟩, ?_⟩
    change ∀ u ∈ U, _ → u ∈ D.bag (childOffset DsList iD.1 + tc'.1)
    rw [glue_bag_child B₀ DsList iD tc']
    have hbag_eq : (DsList[iD.1]'iD.2).bag tc'.1 = (Dc ⟨idx, hidx⟩).bag tc.1 := by
      have h1 : DsList[iD.1]'iD.2 = Dc ⟨idx, hidx⟩ := by
        simpa [iD] using hDsGet iD
      change (DsList[iD.1]'iD.2).bag tc.1 = (Dc ⟨idx, hidx⟩).bag tc.1
      rw [h1]
    rw [hbag_eq]
    intro u hu ⟨w', hw', ⟨p⟩, hadj⟩
    have hwalk_C : ∀ {x y : {v : ℕ // v ∈ W ∧ v ∉ U}},
        (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ U}).Walk x y →
        x.1 ∈ comps[idx]'hidx → y.1 ∈ comps[idx]'hidx := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons a b c hab _ ihq =>
        intro haC
        have hbSdiff : b.1 ∈ W \ B₀ := Finset.mem_sdiff.mpr ⟨b.2.1, fun h => b.2.2 (Finset.mem_union_left _ h)⟩
        exact ihq ((hcomp_prop _ (List.getElem_mem hidx)).2.2.1 a.1 haC b.1 hbSdiff hab)
    have hwalk_lift : ∀ {x y : {v : ℕ // v ∈ W ∧ v ∉ U}}
        (q : (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ U}).Walk x y)
        (hxC : x.1 ∈ comps[idx]'hidx) (hyC : y.1 ∈ comps[idx]'hidx),
        (J.adj.induce {v : ℕ | v ∈ comps[idx]'hidx ∪ nbrC (comps[idx]'hidx) ∧ v ∉ Uc ⟨idx, hidx⟩}).Reachable
          ⟨x.1, Finset.mem_union_left _ hxC, fun h => x.2.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨iD, Finset.mem_univ _, h⟩))⟩
          ⟨y.1, Finset.mem_union_left _ hyC, fun h => y.2.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨iD, Finset.mem_univ _, h⟩))⟩ := by
      intro x y q
      induction q with
      | nil => intro _ _; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab q' ihq =>
        intro haC hcC
        have hbC := hwalk_C (.cons hab .nil) haC
        have hstep : (J.adj.induce {v : ℕ | v ∈ comps[idx]'hidx ∪ nbrC (comps[idx]'hidx) ∧ v ∉ Uc ⟨idx, hidx⟩}).Adj
            ⟨a.1, Finset.mem_union_left _ haC, fun h => a.2.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨iD, Finset.mem_univ _, h⟩))⟩
            ⟨b.1, Finset.mem_union_left _ hbC, fun h => b.2.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨iD, Finset.mem_univ _, h⟩))⟩ := hab
        exact hstep.reachable.trans (ihq hbC hcC)
    have hw'C : w' ∈ comps[idx]'hidx := hwalk_C p hwC
    have huUc : u ∈ Uc ⟨idx, hidx⟩ := by
      by_cases huB₀ : u ∈ B₀
      · exact hRcUc ⟨idx, hidx⟩ (Finset.mem_filter.mpr ⟨huB₀, w', hw'C, hadj⟩)
      · obtain ⟨jD, _, huj⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hu).resolve_left huB₀)
        have huCj := (Finset.mem_union.mp (hUcWc _ huj)).resolve_right (fun h => huB₀ (Finset.mem_filter.mp h).1)
        have huCi := (hcomp_prop _ (List.getElem_mem hidx)).2.2.1 w' hw'C u
          ((hcomp_prop _ (List.getElem_mem _)).2.1 huCj) hadj
        have hij : (⟨idx, hidx⟩ : Fin comps.length) = ⟨jD.1, hDsLen ▸ jD.2⟩ := by
          by_contra hne; exact Finset.disjoint_left.mp (hcomps_disj _ _ hne) huCi huCj
        rw [hij]; exact huj
    exact htc u huUc ⟨w', ⟨Finset.mem_union_left _ hw'C, fun h => hw'.2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨iD, Finset.mem_univ _, h⟩))⟩,
      hwalk_lift p hwC hw'C, hadj⟩

/-- Step for Axiom (T1) failure: `(A, B)` has order `< k` and both `|Af ∩ R|, |Bf ∩ R| > 3k - 4`. -/
private lemma hlmr_step_T1 {J : Graph} (hJ : J.IsValid) {Z W R : Finset ℕ} {k : ℕ}
    (hk : 2 ≤ k) (hWJ : W ⊆ Finset.range J.n) (hRW : R ⊆ W) (hReq : R.card = 7 * k - 8)
    (hbdry : ∀ u ∈ W \ R, ∀ v < J.n, v ∉ W → ¬ J.adj.Adj u v)
    {A B : GraphMinor.Hypergraph ℕ (Fin J.m)}
    (hsep : (toHypergraph J hJ).IsSeparation A B)
    (hord_lt : A.separationOrder B < k)
    (hRA_gt : 3 * k - 4 < (A.vertexSet_finite.toFinset ∩ R).card)
    (hRB_gt : 3 * k - 4 < (B.vertexSet_finite.toFinset ∩ R).card)
    (ih : ∀ W' R', W' ⊆ Finset.range J.n → R' ⊆ W' → R'.card ≤ 7 * k - 8 →
      2 * W'.card - R'.card < 2 * W.card - R.card →
      (∀ u ∈ W' \ R', ∀ v < J.n, v ∉ W' → ¬ J.adj.Adj u v) →
      PieceDecomp J Z k W' R') :
    PieceDecomp J Z k W R := by
  classical
  let Af := A.vertexSet_finite.toFinset
  let Bf := B.vertexSet_finite.toFinset
  change 3 * k - 4 < (Af ∩ R).card at hRA_gt
  change 3 * k - 4 < (Bf ∩ R).card at hRB_gt
  have hord : (Af ∩ Bf).card < k := by rw [← sepOrder_eq_card]; exact hord_lt
  have hWcov : W ⊆ Af ∪ Bf := sep_subset_union hJ hsep hWJ
  have hRcov : R ⊆ Af ∪ Bf := hRW.trans hWcov
  let S := W ∩ (Af ∩ Bf)
  let W₁ := W ∩ Af; let R₁ := (R ∩ Af) ∪ S
  let W₂ := W ∩ Bf; let R₂ := (R ∩ Bf) ∪ S
  let B₀ := R ∪ S
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hScard : S.card ≤ k - 1 := by
    have : S.card ≤ (Af ∩ Bf).card := Finset.card_le_card Finset.inter_subset_right; omega
  have hR_sum : (R ∩ Af).card + (R ∩ Bf).card = R.card + (R ∩ (Af ∩ Bf)).card := by
    have h1 := Finset.card_union_add_card_inter (R ∩ Af) (R ∩ Bf)
    have hu : (R ∩ Af) ∪ (R ∩ Bf) = R := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hx =>
        (Finset.mem_union.mp (hRcov hx)).imp (fun hA => ⟨hx, hA⟩) (fun hB => ⟨hx, hB⟩)⟩
    have hi : (R ∩ Af) ∩ (R ∩ Bf) = R ∩ (Af ∩ Bf) := by ext x; simp [and_left_comm]
    rw [hu, hi] at h1; exact h1.symm
  have hRA_eq : (R ∩ Af).card = (Af ∩ R).card := by rw [Finset.inter_comm]
  have hRB_eq : (R ∩ Bf).card = (Bf ∩ R).card := by rw [Finset.inter_comm]
  have hR₁_W₁ : R₁ ⊆ W₁ := Finset.union_subset
    (Finset.inter_subset_inter_right hRW) (Finset.inter_subset_inter_left Finset.inter_subset_left)
  have hR₂_W₂ : R₂ ⊆ W₂ := Finset.union_subset
    (Finset.inter_subset_inter_right hRW) (Finset.inter_subset_inter_left Finset.inter_subset_right)
  have hR₁_card : R₁.card ≤ 7 * k - 8 := by
    have h1 := Finset.card_union_add_card_inter (R ∩ Af) S
    have hi : (R ∩ Af) ∩ S = R ∩ (Af ∩ Bf) := by
      ext x; simp only [S, Finset.mem_inter]
      exact ⟨fun ⟨⟨hR, _⟩, _, hA, hB⟩ => ⟨hR, hA, hB⟩, fun ⟨hR, hA, hB⟩ => ⟨⟨hR, hA⟩, hRW hR, hA, hB⟩⟩
    rw [hi] at h1; change R₁.card + (R ∩ (Af ∩ Bf)).card = (R ∩ Af).card + S.card at h1; omega
  have hR₂_card : R₂.card ≤ 7 * k - 8 := by
    have h1 := Finset.card_union_add_card_inter (R ∩ Bf) S
    have hi : (R ∩ Bf) ∩ S = R ∩ (Af ∩ Bf) := by
      ext x; simp only [S, Finset.mem_inter]
      exact ⟨fun ⟨⟨hR, _⟩, _, hA, hB⟩ => ⟨hR, hA, hB⟩, fun ⟨hR, hA, hB⟩ => ⟨⟨hR, hB⟩, hRW hR, hA, hB⟩⟩
    rw [hi] at h1; change R₂.card + (R ∩ (Af ∩ Bf)).card = (R ∩ Bf).card + S.card at h1; omega
  have hRAB_le : (R ∩ (Af ∩ Bf)).card ≤ k - 1 := by
    have : (R ∩ (Af ∩ Bf)).card ≤ (Af ∩ Bf).card := Finset.card_le_card Finset.inter_subset_right; omega
  have hm₁ : 2 * W₁.card - R₁.card < 2 * W.card - R.card := by
    have hsub : R \ Af ⊆ W \ W₁ := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hRW (Finset.mem_sdiff.mp hx).1, fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).2⟩
    have hc1 := Finset.card_sdiff_add_card_inter R Af
    have hc2 : (W \ W₁).card + W₁.card = W.card := by
      have := Finset.card_sdiff_add_card_inter W W₁
      rwa [Finset.inter_eq_right.mpr Finset.inter_subset_left] at this
    have hle := Finset.card_le_card hsub
    have hge : (R ∩ Af).card ≤ R₁.card := Finset.card_le_card Finset.subset_union_left
    have h1 : R₁.card ≤ W₁.card := Finset.card_le_card hR₁_W₁
    have h2 : R.card ≤ W.card := Finset.card_le_card hRW
    omega
  have hm₂ : 2 * W₂.card - R₂.card < 2 * W.card - R.card := by
    have hsub : R \ Bf ⊆ W \ W₂ := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hRW (Finset.mem_sdiff.mp hx).1, fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).2⟩
    have hc1 := Finset.card_sdiff_add_card_inter R Bf
    have hc2 : (W \ W₂).card + W₂.card = W.card := by
      have := Finset.card_sdiff_add_card_inter W W₂
      rwa [Finset.inter_eq_right.mpr Finset.inter_subset_left] at this
    have hle := Finset.card_le_card hsub
    have hge : (R ∩ Bf).card ≤ R₂.card := Finset.card_le_card Finset.subset_union_left
    have h1 : R₂.card ≤ W₂.card := Finset.card_le_card hR₂_W₂
    have h2 : R.card ≤ W.card := Finset.card_le_card hRW
    omega
  have hbdry₁ : ∀ u ∈ W₁ \ R₁, ∀ v < J.n, v ∉ W₁ → ¬ J.adj.Adj u v := by
    intro u hu v hv hvW₁ hadj
    have huW₁ := (Finset.mem_sdiff.mp hu).1; have huR₁ := (Finset.mem_sdiff.mp hu).2
    have huW := (Finset.mem_inter.mp huW₁).1; have huA := (Finset.mem_inter.mp huW₁).2
    have huR : u ∉ R := fun h => huR₁ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, huA⟩))
    have huB : u ∉ Bf := fun h => huR₁ (Finset.mem_union_right _
      (Finset.mem_inter.mpr ⟨huW, Finset.mem_inter.mpr ⟨huA, h⟩⟩))
    have hvW : v ∈ W := by by_contra h; exact hbdry u (Finset.mem_sdiff.mpr ⟨huW, huR⟩) v hv h hadj
    have hvA : v ∉ Af := fun h => hvW₁ (Finset.mem_inter.mpr ⟨hvW, h⟩)
    have hvB := (Finset.mem_union.mp (hWcov hvW)).resolve_left hvA
    exact sep_no_cross_adj hJ hsep
      ⟨(Set.Finite.mem_toFinset _).mp huA, fun h => huB ((Set.Finite.mem_toFinset _).mpr h)⟩
      ⟨(Set.Finite.mem_toFinset _).mp hvB, fun h => hvA ((Set.Finite.mem_toFinset _).mpr h)⟩ hadj
  have hbdry₂ : ∀ u ∈ W₂ \ R₂, ∀ v < J.n, v ∉ W₂ → ¬ J.adj.Adj u v := by
    intro u hu v hv hvW₂ hadj
    have huW₂ := (Finset.mem_sdiff.mp hu).1; have huR₂ := (Finset.mem_sdiff.mp hu).2
    have huW := (Finset.mem_inter.mp huW₂).1; have huB := (Finset.mem_inter.mp huW₂).2
    have huR : u ∉ R := fun h => huR₂ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, huB⟩))
    have huA : u ∉ Af := fun h => huR₂ (Finset.mem_union_right _
      (Finset.mem_inter.mpr ⟨huW, Finset.mem_inter.mpr ⟨h, huB⟩⟩))
    have hvW : v ∈ W := by by_contra h; exact hbdry u (Finset.mem_sdiff.mpr ⟨huW, huR⟩) v hv h hadj
    have hvB : v ∉ Bf := fun h => hvW₂ (Finset.mem_inter.mpr ⟨hvW, h⟩)
    have hvA := (Finset.mem_union.mp (hWcov hvW)).resolve_right hvB
    exact sep_no_cross_adj hJ hsep
      ⟨(Set.Finite.mem_toFinset _).mp hvA, fun h => hvB ((Set.Finite.mem_toFinset _).mpr h)⟩
      ⟨(Set.Finite.mem_toFinset _).mp huB, fun h => huA ((Set.Finite.mem_toFinset _).mpr h)⟩
      (J.adj.adj_symm hadj)
  obtain ⟨U₁, D₁, hD₁k, hR₁U₁, hU₁W₁, hZW₁, hD₁ind, hR₁0, hD₁card, homit₁⟩ :=
    ih W₁ R₁ (Finset.inter_subset_left.trans hWJ) hR₁_W₁ hR₁_card hm₁ hbdry₁
  obtain ⟨U₂, D₂, hD₂k, hR₂U₂, hU₂W₂, hZW₂, hD₂ind, hR₂0, hD₂card, homit₂⟩ :=
    ih W₂ R₂ (Finset.inter_subset_left.trans hWJ) hR₂_W₂ hR₂_card hm₂ hbdry₂
  let DsList : List TreeDecomp := [D₁, D₂]
  let Us' : Fin 2 → Finset ℕ := fun i => if i.1 = 0 then U₁ else U₂
  have hglue := glueTreeDecomps_isInduced (J := J) (B₀ := B₀) (Ds := DsList) (Us := Us')
    (fun _ => hRne.mono Finset.subset_union_left)
    (fun i => by fin_cases i <;> simpa [DsList, Us'])
    (fun i => by fin_cases i <;> simpa [DsList, Us'])
    (fun i => by
      fin_cases i
      · intro x hx
        have hxB₀ := (Finset.mem_inter.mp hx).1; have hxA := (Finset.mem_inter.mp (hU₁W₁ (Finset.mem_inter.mp hx).2)).2
        apply hR₁0
        rcases Finset.mem_union.mp hxB₀ with hxR | hxS
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxR, hxA⟩)
        · exact Finset.mem_union_right _ hxS
      · intro x hx
        have hxB₀ := (Finset.mem_inter.mp hx).1; have hxB := (Finset.mem_inter.mp (hU₂W₂ (Finset.mem_inter.mp hx).2)).2
        apply hR₂0
        rcases Finset.mem_union.mp hxB₀ with hxR | hxS
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxR, hxB⟩)
        · exact Finset.mem_union_right _ hxS)
    (fun i j hne x hx => by
      have h1 : x ∈ W₁ ∧ x ∈ W₂ := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · exact ⟨hU₁W₁ (Finset.mem_inter.mp hx).1, hU₂W₂ (Finset.mem_inter.mp hx).2⟩
        · exact ⟨hU₁W₁ (Finset.mem_inter.mp hx).2, hU₂W₂ (Finset.mem_inter.mp hx).1⟩
        · exact absurd rfl hne
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp h1.1).1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1.1).2, (Finset.mem_inter.mp h1.2).2⟩⟩))
    (fun i j hne u hu v hv hadj => by
      have hcross : ∀ a ∈ U₁ \ B₀, ∀ b ∈ U₂ \ B₀, ¬ J.adj.Adj a b := by
        intro a ha b hb hab
        have haW₁ := hU₁W₁ (Finset.mem_sdiff.mp ha).1; have haB₀ := (Finset.mem_sdiff.mp ha).2
        have hbW₂ := hU₂W₂ (Finset.mem_sdiff.mp hb).1; have hbB₀ := (Finset.mem_sdiff.mp hb).2
        have haA := (Finset.mem_inter.mp haW₁).2
        have haB : a ∉ Bf := fun h => haB₀ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haW₁).1, Finset.mem_inter.mpr ⟨haA, h⟩⟩))
        have hbB := (Finset.mem_inter.mp hbW₂).2
        have hbA : b ∉ Af := fun h => hbB₀ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbW₂).1, Finset.mem_inter.mpr ⟨h, hbB⟩⟩))
        exact sep_no_cross_adj hJ hsep
          ⟨(Set.Finite.mem_toFinset _).mp haA, fun h => haB ((Set.Finite.mem_toFinset _).mpr h)⟩
          ⟨(Set.Finite.mem_toFinset _).mp hbB, fun h => hbA ((Set.Finite.mem_toFinset _).mpr h)⟩ hab
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact hcross u hu v hv hadj
      · exact hcross v hv u hu (J.adj.adj_symm hadj)
      · exact absurd rfl hne)
    (fun i u hu v hv hadj => by
      fin_cases i
      · have huB₀ := (Finset.mem_sdiff.mp hu).1; have huU₁ := (Finset.mem_sdiff.mp hu).2
        have hvW₁ := hU₁W₁ (Finset.mem_sdiff.mp hv).1; have hvB₀ := (Finset.mem_sdiff.mp hv).2
        have hvA := (Finset.mem_inter.mp hvW₁).2
        have hvB : v ∉ Bf := fun h => hvB₀ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvW₁).1, Finset.mem_inter.mpr ⟨hvA, h⟩⟩))
        have huA : u ∉ Af := fun h => by
          rcases Finset.mem_union.mp huB₀ with huR | huS
          · exact huU₁ (hR₁U₁ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huR, h⟩)))
          · exact huU₁ (hR₁U₁ (Finset.mem_union_right _ huS))
        have huW : u ∈ W := by rcases Finset.mem_union.mp huB₀ with h | h; exact hRW h; exact (Finset.mem_inter.mp h).1
        have huB := (Finset.mem_union.mp (hWcov huW)).resolve_left huA
        exact sep_no_cross_adj hJ hsep
          ⟨(Set.Finite.mem_toFinset _).mp hvA, fun h => hvB ((Set.Finite.mem_toFinset _).mpr h)⟩
          ⟨(Set.Finite.mem_toFinset _).mp huB, fun h => huA ((Set.Finite.mem_toFinset _).mpr h)⟩ (J.adj.adj_symm hadj)
      · have huB₀ := (Finset.mem_sdiff.mp hu).1; have huU₂ := (Finset.mem_sdiff.mp hu).2
        have hvW₂ := hU₂W₂ (Finset.mem_sdiff.mp hv).1; have hvB₀ := (Finset.mem_sdiff.mp hv).2
        have hvB := (Finset.mem_inter.mp hvW₂).2
        have hvA : v ∉ Af := fun h => hvB₀ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvW₂).1, Finset.mem_inter.mpr ⟨h, hvB⟩⟩))
        have huB : u ∉ Bf := fun h => by
          rcases Finset.mem_union.mp huB₀ with huR | huS
          · exact huU₂ (hR₂U₂ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huR, h⟩)))
          · exact huU₂ (hR₂U₂ (Finset.mem_union_right _ huS))
        have huW : u ∈ W := by rcases Finset.mem_union.mp huB₀ with h | h; exact hRW h; exact (Finset.mem_inter.mp h).1
        have huA := (Finset.mem_union.mp (hWcov huW)).resolve_right huB
        exact sep_no_cross_adj hJ hsep
          ⟨(Set.Finite.mem_toFinset _).mp huA, fun h => huB ((Set.Finite.mem_toFinset _).mpr h)⟩
          ⟨(Set.Finite.mem_toFinset _).mp hvB, fun h => hvA ((Set.Finite.mem_toFinset _).mpr h)⟩ hadj)
  let U := B₀ ∪ Finset.univ.biUnion Us'
  let D := glueTreeDecomps B₀ DsList
  have hU_eq : U = U₁ ∪ U₂ := by
    ext x; simp only [U, Us', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two]
    constructor
    · rintro (hxB₀ | (h | h))
      · rcases Finset.mem_union.mp hxB₀ with hxR | hxS
        · rcases Finset.mem_union.mp (hRcov hxR) with hxA | hxB
          · exact Or.inl (hR₁U₁ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxR, hxA⟩)))
          · exact Or.inr (hR₂U₂ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxR, hxB⟩)))
        · exact Or.inl (hR₁U₁ (Finset.mem_union_right _ hxS))
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hB₀card : B₀.card ≤ 10 * k - 11 := by
    have h1 : B₀.card ≤ R.card + S.card := Finset.card_union_le R S
    omega
  have hDk : 0 < D.k := by rw [glue_k]; unfold childOffset; omega
  have hUW : U ⊆ W := by
    rw [hU_eq]
    exact Finset.union_subset (hU₁W₁.trans Finset.inter_subset_left)
      (hU₂W₂.trans Finset.inter_subset_left)
  have hR0 : R ⊆ D.bag 0 := by rw [hglue.2.1]; exact Finset.subset_union_left
  refine ⟨U, D, hDk, Finset.subset_union_left.trans Finset.subset_union_left,
    hUW, ?_, hglue.1, hR0, ?_, ?_⟩
  · intro x hx; rw [hU_eq]
    have hxZ := (Finset.mem_inter.mp hx).1; have hxW := (Finset.mem_inter.mp hx).2
    rcases Finset.mem_union.mp (hWcov hxW) with hxA | hxB
    · exact Finset.mem_union_left _ (hZW₁ (Finset.mem_inter.mpr ⟨hxZ, Finset.mem_inter.mpr ⟨hxW, hxA⟩⟩))
    · exact Finset.mem_union_right _ (hZW₂ (Finset.mem_inter.mpr ⟨hxZ, Finset.mem_inter.mpr ⟨hxW, hxB⟩⟩))
  · intro t
    rcases hglue.2.2 t with ht | ⟨i, s, ht⟩
    · rw [ht]; exact hB₀card
    · fin_cases i
      · rw [ht]; exact hD₁card s
      · rw [ht]; exact hD₂card s
  · intro w hw
    have hw_notU1 : w ∉ U₁ := fun h => hw.2 (by rw [hU_eq]; exact Finset.mem_union_left _ h)
    have hw_notU2 : w ∉ U₂ := fun h => hw.2 (by rw [hU_eq]; exact Finset.mem_union_right _ h)
    by_cases hwA : w ∈ Af
    · obtain ⟨t₁, ht₁⟩ := homit₁ w ⟨Finset.mem_inter.mpr ⟨hw.1, hwA⟩, hw_notU1⟩
      refine ⟨⟨childOffset DsList 0 + t₁.1, by
        rw [glue_k]; have hle := childOffset_mono DsList (show 1 ≤ DsList.length by simp [DsList])
        rw [childOffset_succ DsList (show 0 < DsList.length by simp [DsList])] at hle
        have hk0 : (DsList[0]'(by simp [DsList])).k = D₁.k := rfl
        rw [hk0] at hle
        have := t₁.2; omega⟩, ?_⟩
      change ∀ u ∈ U, _ → u ∈ D.bag (childOffset DsList 0 + t₁.1)
      rw [glue_bag_child B₀ DsList ⟨0, by simp [DsList]⟩ t₁]
      intro u hu ⟨w', hw', ⟨p⟩, hadj⟩
      have hwalkA : ∀ {x y : {v : ℕ // v ∈ W ∧ v ∉ U}},
          (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ U}).Walk x y → x.1 ∈ Af → y.1 ∈ Af := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons a b c hab _ ihq =>
          intro haA
          have haB : a.1 ∉ Bf := fun h => a.2.2 (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨a.2.1, Finset.mem_inter.mpr ⟨haA, h⟩⟩)))
          have hbA : b.1 ∈ Af := by
            by_contra hbA
            have hbB := (Finset.mem_union.mp (hWcov b.2.1)).resolve_left hbA
            exact sep_no_cross_adj hJ hsep
              ⟨(Set.Finite.mem_toFinset _).mp haA, fun h => haB ((Set.Finite.mem_toFinset _).mpr h)⟩
              ⟨(Set.Finite.mem_toFinset _).mp hbB, fun h => hbA ((Set.Finite.mem_toFinset _).mpr h)⟩ hab
          exact ihq hbA
      have hU1_sub : U₁ ⊆ U := hU_eq.symm ▸ Finset.subset_union_left
      have hliftA : ∀ {x y : {v : ℕ // v ∈ W ∧ v ∉ U}}
          (q : (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ U}).Walk x y) (hxA : x.1 ∈ Af) (hyA : y.1 ∈ Af),
          (J.adj.induce {v : ℕ | v ∈ W₁ ∧ v ∉ U₁}).Reachable
            ⟨x.1, Finset.mem_inter.mpr ⟨x.2.1, hxA⟩, fun h => x.2.2 (hU1_sub h)⟩
            ⟨y.1, Finset.mem_inter.mpr ⟨y.2.1, hyA⟩, fun h => y.2.2 (hU1_sub h)⟩ := by
        intro x y q
        induction q with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | @cons a b c hab q' ihq =>
          intro haA hcA
          have hbA := hwalkA (.cons hab .nil) haA
          have hstep : (J.adj.induce {v : ℕ | v ∈ W₁ ∧ v ∉ U₁}).Adj
              ⟨a.1, Finset.mem_inter.mpr ⟨a.2.1, haA⟩, fun h => a.2.2 (hU1_sub h)⟩
              ⟨b.1, Finset.mem_inter.mpr ⟨b.2.1, hbA⟩, fun h => b.2.2 (hU1_sub h)⟩ := hab
          exact hstep.reachable.trans (ihq hbA hcA)
      have hw'A : w' ∈ Af := hwalkA p hwA
      have hw'B : w' ∉ Bf := fun h => hw'.2 (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw'.1, Finset.mem_inter.mpr ⟨hw'A, h⟩⟩)))
      have huW : u ∈ W := by
        rw [hU_eq] at hu
        rcases Finset.mem_union.mp hu with h | h
        · exact (Finset.mem_inter.mp (hU₁W₁ h)).1
        · exact (Finset.mem_inter.mp (hU₂W₂ h)).1
      have huA : u ∈ Af := by
        by_contra huA
        have huB := (Finset.mem_union.mp (hWcov huW)).resolve_left huA
        exact sep_no_cross_adj hJ hsep
          ⟨(Set.Finite.mem_toFinset _).mp hw'A, fun h => hw'B ((Set.Finite.mem_toFinset _).mpr h)⟩
          ⟨(Set.Finite.mem_toFinset _).mp huB, fun h => huA ((Set.Finite.mem_toFinset _).mpr h)⟩ hadj
      have huU₁ : u ∈ U₁ := by
        rw [hU_eq] at hu
        rcases Finset.mem_union.mp hu with h | h
        · exact h
        · exact hR₁U₁ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨huW, Finset.mem_inter.mpr ⟨huA, (Finset.mem_inter.mp (hU₂W₂ h)).2⟩⟩))
      exact ht₁ u huU₁ ⟨w', ⟨Finset.mem_inter.mpr ⟨hw'.1, hw'A⟩, fun h => hw'.2 (hU1_sub h)⟩,
        hliftA p hwA hw'A, hadj⟩
    · have hwB := (Finset.mem_union.mp (hWcov hw.1)).resolve_left hwA
      obtain ⟨t₂, ht₂⟩ := homit₂ w ⟨Finset.mem_inter.mpr ⟨hw.1, hwB⟩, hw_notU2⟩
      refine ⟨⟨childOffset DsList 1 + t₂.1, by
        rw [glue_k]; have hle := childOffset_mono DsList (show 2 ≤ DsList.length by simp [DsList])
        rw [childOffset_succ DsList (show 1 < DsList.length by simp [DsList])] at hle
        have hk1 : (DsList[1]'(by simp [DsList])).k = D₂.k := rfl
        rw [hk1] at hle
        have := t₂.2; omega⟩, ?_⟩
      change ∀ u ∈ U, _ → u ∈ D.bag (childOffset DsList 1 + t₂.1)
      rw [glue_bag_child B₀ DsList ⟨1, by simp [DsList]⟩ t₂]
      intro u hu ⟨w', hw', ⟨p⟩, hadj⟩
      have hwalkB : ∀ {x y : {v : ℕ // v ∈ W ∧ v ∉ U}},
          (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ U}).Walk x y → x.1 ∈ Bf → y.1 ∈ Bf := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons a b c hab _ ihq =>
          intro haB
          have haA : a.1 ∉ Af := fun h => a.2.2 (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨a.2.1, Finset.mem_inter.mpr ⟨h, haB⟩⟩)))
          have hbB : b.1 ∈ Bf := by
            by_contra hbB
            have hbA := (Finset.mem_union.mp (hWcov b.2.1)).resolve_right hbB
            exact sep_no_cross_adj hJ hsep
              ⟨(Set.Finite.mem_toFinset _).mp hbA, fun h => hbB ((Set.Finite.mem_toFinset _).mpr h)⟩
              ⟨(Set.Finite.mem_toFinset _).mp haB, fun h => haA ((Set.Finite.mem_toFinset _).mpr h)⟩
              (J.adj.adj_symm hab)
          exact ihq hbB
      have hU2_sub : U₂ ⊆ U := hU_eq.symm ▸ Finset.subset_union_right
      have hliftB : ∀ {x y : {v : ℕ // v ∈ W ∧ v ∉ U}}
          (q : (J.adj.induce {v : ℕ | v ∈ W ∧ v ∉ U}).Walk x y) (hxB : x.1 ∈ Bf) (hyB : y.1 ∈ Bf),
          (J.adj.induce {v : ℕ | v ∈ W₂ ∧ v ∉ U₂}).Reachable
            ⟨x.1, Finset.mem_inter.mpr ⟨x.2.1, hxB⟩, fun h => x.2.2 (hU2_sub h)⟩
            ⟨y.1, Finset.mem_inter.mpr ⟨y.2.1, hyB⟩, fun h => y.2.2 (hU2_sub h)⟩ := by
        intro x y q
        induction q with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | @cons a b c hab q' ihq =>
          intro haB hcB
          have hbB := hwalkB (.cons hab .nil) haB
          have hstep : (J.adj.induce {v : ℕ | v ∈ W₂ ∧ v ∉ U₂}).Adj
              ⟨a.1, Finset.mem_inter.mpr ⟨a.2.1, haB⟩, fun h => a.2.2 (hU2_sub h)⟩
              ⟨b.1, Finset.mem_inter.mpr ⟨b.2.1, hbB⟩, fun h => b.2.2 (hU2_sub h)⟩ := hab
          exact hstep.reachable.trans (ihq hbB hcB)
      have hw'B : w' ∈ Bf := hwalkB p hwB
      have hw'A : w' ∉ Af := fun h => hw'.2 (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw'.1, Finset.mem_inter.mpr ⟨h, hw'B⟩⟩)))
      have huW : u ∈ W := by
        rw [hU_eq] at hu
        rcases Finset.mem_union.mp hu with h | h
        · exact (Finset.mem_inter.mp (hU₁W₁ h)).1
        · exact (Finset.mem_inter.mp (hU₂W₂ h)).1
      have huB : u ∈ Bf := by
        by_contra huB
        have huA := (Finset.mem_union.mp (hWcov huW)).resolve_right huB
        exact sep_no_cross_adj hJ hsep
          ⟨(Set.Finite.mem_toFinset _).mp huA, fun h => huB ((Set.Finite.mem_toFinset _).mpr h)⟩
          ⟨(Set.Finite.mem_toFinset _).mp hw'B, fun h => hw'A ((Set.Finite.mem_toFinset _).mpr h)⟩
          (J.adj.adj_symm hadj)
      have huU₂ : u ∈ U₂ := by
        rw [hU_eq] at hu
        rcases Finset.mem_union.mp hu with h | h
        · exact hR₂U₂ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨huW, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hU₁W₁ h)).2, huB⟩⟩))
        · exact h
      exact ht₂ u huU₂ ⟨w', ⟨Finset.mem_inter.mpr ⟨hw'.1, hw'B⟩, fun h => hw'.2 (hU2_sub h)⟩,
        hliftB p hwB hw'B, hadj⟩

private lemma hlmr_lemma_18_ind {J : Graph} (hJ : J.IsValid) {Z : Finset ℕ} {k : ℕ}
    (hk : 2 ≤ k) (hno : ∀ 𝒯, ¬ IsFocusedTangle hJ Z k 𝒯) :
    ∀ (m : ℕ) (W R : Finset ℕ),
      W ⊆ Finset.range J.n → R ⊆ W → R.card ≤ 7 * k - 8 →
      2 * W.card - R.card ≤ m →
      (∀ u ∈ W \ R, ∀ v < J.n, v ∉ W → ¬ J.adj.Adj u v) →
      PieceDecomp J Z k W R := by
  classical
  let H := toHypergraph J hJ
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W R hWJ hRW hRcard hm hbdry
    by_cases hWsmall : W.card ≤ 10 * k - 11
    · let D0 := glueTreeDecomps W []
      have hglue := glueTreeDecomps_isInduced (J := J) (B₀ := W) (Ds := [])
        (Us := fun i => Fin.elim0 i) (by simp) (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      have hUeq : W ∪ (Finset.univ : Finset (Fin ([] : List TreeDecomp).length)).biUnion (fun i => Fin.elim0 i) = W := by simp
      dsimp only at hglue
      rw [hUeq] at hglue
      have hDk : 0 < D0.k := by rw [glue_k]; unfold childOffset; omega
      refine ⟨W, D0, hDk, hRW, Finset.Subset.refl _, Finset.inter_subset_right,
        hglue.1, by rw [hglue.2.1]; exact hRW, ?_, fun w ⟨hwW, hwnot⟩ => absurd hwW hwnot⟩
      intro t
      rcases hglue.2.2 t with ht | ⟨i, _⟩
      · rw [ht]; exact hWsmall
      · exact Fin.elim0 i
    by_cases hRlt : R.card < 7 * k - 8
    · have hne : (W \ R).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h0
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0); omega
      obtain ⟨v, hv⟩ := hne
      let R' := insert v R
      have hR'sub : R' ⊆ W := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hRW⟩
      have hR'card : R'.card = R.card + 1 := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2
      have hWgtR : R.card < W.card := by omega
      obtain ⟨U, D, hDk, hRU, hUW, hZW, hDind, hR0, hDcard, homit⟩ :=
        ih (2 * W.card - R'.card) (by omega) W R' hWJ hR'sub (by omega) le_rfl
          (fun u hu => hbdry u (Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hu).1, fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem h)⟩))
      exact ⟨U, D, hDk, (Finset.subset_insert v R).trans hRU, hUW, hZW, hDind,
        (Finset.subset_insert v R).trans hR0, hDcard, homit⟩
    have hReq : R.card = 7 * k - 8 := by omega
    let 𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin J.m) × GraphMinor.Hypergraph ℕ (Fin J.m)) :=
      {p | H.IsSeparation p.1 p.2 ∧ p.1.separationOrder p.2 < k ∧
        (p.1.vertexSet ∩ (R : Set ℕ)).ncard ≤ 3 * k - 4}
    have hncard_inter : ∀ (A : GraphMinor.Hypergraph ℕ (Fin J.m)),
        (A.vertexSet ∩ (R : Set ℕ)).ncard = (A.vertexSet_finite.toFinset ∩ R).card := fun A => by
      rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
    have ih' : ∀ W' R', W' ⊆ Finset.range J.n → R' ⊆ W' → R'.card ≤ 7 * k - 8 →
        2 * W'.card - R'.card < 2 * W.card - R.card →
        (∀ u ∈ W' \ R', ∀ v < J.n, v ∉ W' → ¬ J.adj.Adj u v) → PieceDecomp J Z k W' R' :=
      fun W' R' h1 h2 h3 hlt h4 => ih (2 * W'.card - R'.card) (by omega) W' R' h1 h2 h3 le_rfl h4
    by_cases hT1 : GM10.TangleAxiom1 H k 𝒯
    · by_cases hT2 : GM10.TangleAxiom2 H 𝒯
      · have hT3 : GM10.TangleAxiom3 H 𝒯 := by
          intro A B hAB hAeq
          have hsub : (R : Set ℕ) ⊆ A.vertexSet := by
            rw [hAeq]; intro x hx; exact Finset.mem_coe.mpr (hWJ (hRW hx))
          have hle := hAB.2.2
          rw [Set.inter_eq_right.mpr hsub, Set.ncard_coe_finset] at hle; omega
        have h𝒯_tangle : GM10.IsTangle H k 𝒯 :=
          ⟨by omega, fun _ _ h => h.1, fun _ _ h => h.2.1, hT1, hT2, hT3⟩
        have hexZ : ∃ A B, (A, B) ∈ 𝒯 ∧ (Z : Set ℕ) ⊆ A.vertexSet := by
          by_contra hnone; push Not at hnone; exact hno 𝒯 ⟨h𝒯_tangle, hnone⟩
        obtain ⟨A, B, hAB, hZA⟩ := hexZ
        exact hlmr_step_not_focused hJ hk hWJ hRW hReq hbdry hAB.1 hAB.2.1
          (by rw [← hncard_inter]; exact hAB.2.2) hZA ih'
      · unfold GM10.TangleAxiom2 at hT2; push Not at hT2
        obtain ⟨A₁, B₁, A₂, B₂, A₃, B₃, h1, h2, h3, hcov⟩ := hT2
        exact hlmr_step_T2 hJ hk hWJ hRW hReq hbdry
          ⟨h1.1, h1.2.1, by rw [← hncard_inter]; exact h1.2.2⟩
          ⟨h2.1, h2.2.1, by rw [← hncard_inter]; exact h2.2.2⟩
          ⟨h3.1, h3.2.1, by rw [← hncard_inter]; exact h3.2.2⟩ hcov ih'
    · unfold GM10.TangleAxiom1 at hT1; push Not at hT1
      obtain ⟨A, B, hsep, hord_lt, hnotAB, hnotBA⟩ := hT1
      have hRA_gt : 3 * k - 4 < (A.vertexSet_finite.toFinset ∩ R).card := by
        by_contra hle; push Not at hle
        exact hnotAB ⟨hsep, hord_lt, by rw [hncard_inter]; exact hle⟩
      have hRB_gt : 3 * k - 4 < (B.vertexSet_finite.toFinset ∩ R).card := by
        by_contra hle; push Not at hle
        exact hnotBA ⟨isSep_symm hsep, by rw [sepOrder_comm]; exact hord_lt, by rw [hncard_inter]; exact hle⟩
      exact hlmr_step_T1 hJ hk hWJ hRW hReq hbdry hsep hord_lt hRA_gt hRB_gt ih'

end HLMR18

public section

/-- **`[HLMR, Lemma 18]`:** For every valid graph `J`, vertex subset `Z ⊆ V(J)`, and `k ≥ 2`,
either `toHypergraph J hJ` admits a `Z`-focused tangle of order `k`, or there exist
`U ⊆ Finset.range J.n` with `Z ⊆ U` and a tree decomposition `D` of `J[U]`
(`D.IsInducedTreeDecomp J U`) with `OmittedComponentsInBag J U D` and every bag of size
at most `10 * k - 11`. -/
theorem hlmr_lemma_18 {J : Graph} (hJ : J.IsValid) {Z : Finset ℕ} (hZJ : Z ⊆ Finset.range J.n)
    {k : ℕ} (hk : 2 ≤ k) :
    (∃ 𝒯, IsFocusedTangle hJ Z k 𝒯) ∨
    (∃ (U : Finset ℕ) (D : TreeDecomp),
      Z ⊆ U ∧ U ⊆ Finset.range J.n ∧
      D.IsInducedTreeDecomp J U ∧ OmittedComponentsInBag J U D ∧
      ∀ t : Fin D.k, (D.bag t.1).card ≤ 10 * k - 11) := by
  by_cases hex : ∃ 𝒯, IsFocusedTangle hJ Z k 𝒯
  · exact Or.inl hex
  · right
    push Not at hex
    obtain ⟨U, D, _, _, hUJ, hZU, hDind, _, hDcard, homit⟩ :=
      hlmr_lemma_18_ind hJ hk hex (2 * J.n) (Finset.range J.n) ∅
        (Finset.Subset.refl _) (Finset.empty_subset _) (by simp)
        (by simp) (fun _ _ v hv hnot => absurd (Finset.mem_range.mpr hv) hnot)
    refine ⟨U, D, by rwa [Finset.inter_eq_left.mpr hZJ] at hZU, hUJ, hDind, ?_, hDcard⟩
    intro w ⟨hwlt, hwnot⟩
    obtain ⟨t, ht⟩ := homit w ⟨Finset.mem_range.mpr hwlt, hwnot⟩
    refine ⟨t, fun u hu ⟨w', hw', hreach, hadj⟩ => ht u hu ⟨w', ⟨Finset.mem_range.mpr hw'.1, hw'.2⟩, ?_, hadj⟩⟩
    obtain ⟨p⟩ := hreach
    let emb : J.adj.induce {v : ℕ | v < J.n ∧ v ∉ U} →g J.adj.induce {v : ℕ | v ∈ Finset.range J.n ∧ v ∉ U} :=
      ⟨fun x => ⟨x.1, Finset.mem_range.mpr x.2.1, x.2.2⟩, fun h => h⟩
    exact ⟨p.map emb⟩

end

end MinorDecomp
