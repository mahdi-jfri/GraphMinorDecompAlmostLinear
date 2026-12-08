module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Nest.ScanAlgo
public import MinorDecomp.Nest.Lemma104
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Perm.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematics of `par:crooked-fixed-banks`, `par:surface-crop`, and the Lemma 10.4 restriction test

This file formalizes the mathematical correctness (soundness and completeness) of:
1. **Paths on allowed pairs** (`par:crooked-fixed-banks`, Section 11): encoding
   partial matchings on a named set `X` as detail-0 edgeless `ConcreteRow`s (`matchingConcreteRow`)
   and proving equivalence between `RowModel` / `RowWitness` and pairwise vertex-disjoint simple
   paths realizing the matching with no internal vertices in `X` (`realizesMatching_iff_hasModel`).
2. **Test path pairings at a cycle** (`par:surface-crop`, Section 10): soundness
   and completeness of running the matching test on the restricted graph
   `J = cropGraph S.graph eMask rayEdges delV` at cycle `C_c` (`c ≥ 2` zero-indexed, i.e. `C_3`
   one-indexed), using Claim 10.A (`inner_outer_partition`) and Lemma 10.3 Parts 1 and 3
   (`crop_test_completeness`, `crop_test_soundness`).
3. **Lemma 10.4 restriction reduction** (`lem:root-crooked`, Section 10): connecting
   `TracedMap.lemma_10_4_exists` to the restricted query on crooked boundary permutations `π` with
   `π 0 ≠ r - 1 ∧ π (r - 1) ≠ 0` (`lemma_10_4_crop_hit`, `lemma_10_4_crop_miss`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## 1. Partial matchings and detail-0 edgeless concrete rows (`par:crooked-fixed-banks`) -/

/-- A list of pairs `pairs` is a valid partial matching on `a` society vertex positions
`0, …, a - 1` when every endpoint is `< a`, no pair is a self-pair, and all endpoints across all
pairs are distinct. -/
def IsPartialMatching (a : ℕ) (pairs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ pairs, p.1 < a ∧ p.2 < a ∧ p.1 ≠ p.2) ∧
  (pairs.flatMap fun p => [p.1, p.2]).Nodup

/-- Society vertex positions `< a` not occurring in any pair of `pairs`, in increasing order. -/
def matchingUnused (a : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
  (List.range a).filter fun x => !(pairs.any fun p => p.1 == x || p.2 == x)

/-- The detail-0 edgeless `ConcreteRow` encoding a partial matching `pairs` on `a` society vertices:
one vertex with 2-element label `[u, v]` for each `(u, v) ∈ pairs`, plus one singleton vertex `[x]`
for each unused position `x ∈ matchingUnused a pairs`. -/
def matchingConcreteRow (a : ℕ) (pairs : List (ℕ × ℕ)) : ConcreteRow :=
  let lbs := (pairs.map fun p => [p.1, p.2]) ++ ((matchingUnused a pairs).map fun x => [x])
  ⟨⟨lbs.length, []⟩, lbs⟩

theorem mem_matchingUnused_iff {a : ℕ} {pairs : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ matchingUnused a pairs ↔ x < a ∧ ∀ p ∈ pairs, p.1 ≠ x ∧ p.2 ≠ x := by
  simp only [matchingUnused, List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or]

theorem mem_flatMap_pairs_iff {pairs : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ (pairs.flatMap fun p => [p.1, p.2]) ↔ ∃ p ∈ pairs, p.1 = x ∨ p.2 = x := by
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  · rintro ⟨p, hp, h1 | h2⟩
    · exact ⟨p, hp, Or.inl h1.symm⟩
    · exact ⟨p, hp, Or.inr h2.symm⟩

theorem matchingUnused_nodup (a : ℕ) (pairs : List (ℕ × ℕ)) :
    (matchingUnused a pairs).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem matchingUnused_length {a : ℕ} {pairs : List (ℕ × ℕ)} (hm : IsPartialMatching a pairs) :
    (matchingUnused a pairs).length + 2 * pairs.length = a := by
  have hflat_len : (pairs.flatMap fun p => [p.1, p.2]).length = 2 * pairs.length := by
    induction pairs with
    | nil => simp
    | cons p tl ih => simp [List.flatMap_cons]; wr_omega
  have hcard_u : (matchingUnused a pairs).toFinset.card = (matchingUnused a pairs).length :=
    List.toFinset_card_of_nodup (matchingUnused_nodup a pairs)
  have hcard_f : (pairs.flatMap fun p => [p.1, p.2]).toFinset.card = 2 * pairs.length := by
    rw [List.toFinset_card_of_nodup hm.2, hflat_len]
  have hdisj : Disjoint (matchingUnused a pairs).toFinset
      (pairs.flatMap fun p => [p.1, p.2]).toFinset := by
    rw [Finset.disjoint_left]
    intro x hxu hxf
    rw [List.mem_toFinset, mem_matchingUnused_iff] at hxu
    rw [List.mem_toFinset, mem_flatMap_pairs_iff] at hxf
    obtain ⟨p, hp, h1 | h2⟩ := hxf
    · exact (hxu.2 p hp).1 h1
    · exact (hxu.2 p hp).2 h2
  have hunion : (matchingUnused a pairs).toFinset ∪
      (pairs.flatMap fun p => [p.1, p.2]).toFinset = Finset.range a := by
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, mem_matchingUnused_iff,
      mem_flatMap_pairs_iff, Finset.mem_range]
    constructor
    · rintro (⟨hx, _⟩ | ⟨p, hp, h1 | h2⟩)
      · exact hx
      · rw [← h1]; exact (hm.1 p hp).1
      · rw [← h2]; exact (hm.1 p hp).2.1
    · intro hx
      by_cases h : ∃ p ∈ pairs, p.1 = x ∨ p.2 = x
      · exact Or.inr h
      · left; refine ⟨hx, fun p hp => ?_⟩
        push Not at h
        exact h p hp
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range, hcard_u, hcard_f] at hsum
  wr_omega

theorem matchingConcreteRow_n {a : ℕ} {pairs : List (ℕ × ℕ)} (hm : IsPartialMatching a pairs) :
    (matchingConcreteRow a pairs).graph.n = a - pairs.length := by
  have hu := matchingUnused_length hm
  simp only [matchingConcreteRow, List.length_append, List.length_map]
  wr_omega

theorem matchingConcreteRow_isValid {a : ℕ} {pairs : List (ℕ × ℕ)} (hm : IsPartialMatching a pairs) :
    (matchingConcreteRow a pairs).IsValid a := by
  have hflat_disj : ∀ (i j : ℕ) (hi : i < pairs.length) (hj : j < pairs.length), i ≠ j →
      Disjoint ([pairs[i].1, pairs[i].2] : List ℕ).toFinset ([pairs[j].1, pairs[j].2] : List ℕ).toFinset := by
    intro i j hi hj hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
    have hnd := hm.2
    have hfl_len : ∀ l : List (ℕ × ℕ), (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons p tl ih => simp [List.flatMap_cons]; wr_omega
    have hidx : ∀ (l : List (ℕ × ℕ)) (k : ℕ) (hk : k < l.length) (b : ℕ) (hb : b < 2),
        (l.flatMap fun p => [p.1, p.2])[2 * k + b]'(by rw [hfl_len]; wr_omega) =
          if b = 0 then l[k].1 else l[k].2 := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons p tl ih =>
        intro k hk b hb
        cases k with
        | zero =>
          cases b with
          | zero => simp [List.flatMap_cons]
          | succ b' =>
            have hb0 : b' = 0 := by wr_omega
            subst hb0; simp [List.flatMap_cons]
        | succ k' =>
          have hk' : k' < tl.length := by simpa using hk
          have hidx_eq : 2 * (k' + 1) + b = (2 * k' + b) + 2 := by wr_omega
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx_eq,
            List.getElem_cons_succ]
          exact ih k' hk' b hb
    have hget : ∀ k (hk : k < pairs.length),
        x = pairs[k].1 ∨ x = pairs[k].2 → ∃ b : ℕ, ∃ hb : b < 2,
          (pairs.flatMap fun p => [p.1, p.2])[2 * k + b]'(by rw [hfl_len]; wr_omega) = x := by
      intro k hk h
      rcases h with rfl | rfl
      · exact ⟨0, by wr_omega, by simpa using hidx pairs k hk 0 (by wr_omega)⟩
      · exact ⟨1, by wr_omega, by simpa using hidx pairs k hk 1 (by wr_omega)⟩
    obtain ⟨bi, hbi, hgi⟩ := hget i hi hxi
    obtain ⟨bj, hbj, hgj⟩ := hget j hj hxj
    have heq := (List.Nodup.getElem_inj_iff hnd).mp (hgi.trans hgj.symm)
    wr_omega
  refine ⟨⟨fun _ h => by simp [matchingConcreteRow] at h,
    fun _ h => by simp [matchingConcreteRow] at h, by simp [matchingConcreteRow]⟩, rfl, ?_, ?_⟩
  · intro u hu
    simp only [matchingConcreteRow] at hu ⊢
    rw [List.getD_eq_getElem _ _ hu]
    by_cases hlt : u < pairs.length
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      have hp := hm.1 _ (List.getElem_mem hlt)
      refine ⟨by simp [hp.2.2], fun i hi => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hp.1
      · exact hp.2.1
    · have hu' : u - pairs.length < (matchingUnused a pairs).length := by
        simp only [List.length_append, List.length_map] at hu; wr_omega
      rw [List.getElem_append_right (by simp; wr_omega), List.getElem_map]
      simp only [List.length_map]
      have hmem := mem_matchingUnused_iff.mp (List.getElem_mem hu')
      refine ⟨List.nodup_singleton _, fun i hi => ?_⟩
      simp only [List.mem_singleton] at hi; subst hi; exact hmem.1
  · intro u hu v hv huv
    simp only [matchingConcreteRow] at hu hv ⊢
    rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]
    by_cases hlu : u < pairs.length <;> by_cases hlv : v < pairs.length
    · rw [List.getElem_append_left (by simp [hlu]), List.getElem_map,
          List.getElem_append_left (by simp [hlv]), List.getElem_map]
      exact hflat_disj u v hlu hlv huv
    · have hv' : v - pairs.length < (matchingUnused a pairs).length := by
        simp only [List.length_append, List.length_map] at hv; wr_omega
      rw [List.getElem_append_left (by simp [hlu]), List.getElem_map,
          List.getElem_append_right (by simp; wr_omega), List.getElem_map]
      simp only [List.length_map]
      have hmem := mem_matchingUnused_iff.mp (List.getElem_mem hv')
      rw [Finset.disjoint_left]
      intro x hxu hxv
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxu hxv
      have hp := hmem.2 _ (List.getElem_mem hlu)
      rcases hxu with rfl | rfl
      · exact hp.1 hxv
      · exact hp.2 hxv
    · have hu' : u - pairs.length < (matchingUnused a pairs).length := by
        simp only [List.length_append, List.length_map] at hu; wr_omega
      rw [List.getElem_append_right (by simp; wr_omega), List.getElem_map,
          List.getElem_append_left (by simp [hlv]), List.getElem_map]
      simp only [List.length_map]
      have hmem := mem_matchingUnused_iff.mp (List.getElem_mem hu')
      rw [Finset.disjoint_left]
      intro x hxu hxv
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxu hxv
      have hp := hmem.2 _ (List.getElem_mem hlv)
      rcases hxv with rfl | rfl
      · exact hp.1 hxu
      · exact hp.2 hxu
    · have hu' : u - pairs.length < (matchingUnused a pairs).length := by
        simp only [List.length_append, List.length_map] at hu; wr_omega
      have hv' : v - pairs.length < (matchingUnused a pairs).length := by
        simp only [List.length_append, List.length_map] at hv; wr_omega
      rw [List.getElem_append_right (by simp; wr_omega), List.getElem_map,
          List.getElem_append_right (by simp; wr_omega), List.getElem_map]
      simp only [List.length_map]
      rw [Finset.disjoint_left]
      intro x hxu hxv
      simp only [List.mem_toFinset, List.mem_singleton] at hxu hxv
      have heq := (List.Nodup.getElem_inj_iff (matchingUnused_nodup a pairs)).mp (hxu.symm.trans hxv)
      wr_omega

theorem matchingConcreteRow_detail (a : ℕ) (pairs : List (ℕ × ℕ)) :
    (matchingConcreteRow a pairs).detail = 0 := by
  unfold ConcreteRow.detail
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro u hu
  rw [List.mem_range] at hu
  simp only [matchingConcreteRow] at hu ⊢
  rw [List.getD_eq_getElem _ _ hu]
  by_cases hlt : u < pairs.length
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]; simp
  · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_map]; simp

theorem matchingConcreteRow_encode_length {a : ℕ} {pairs : List (ℕ × ℕ)}
    (hm : IsPartialMatching a pairs) :
    (matchingConcreteRow a pairs).encode.length = 3 + 2 * a - pairs.length := by
  have hu := matchingUnused_length hm
  have hflat1 : ∀ l : List (ℕ × ℕ),
      ((l.map fun p => [p.1, p.2]).flatMap encList).length = 3 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons p tl ih => simp [encList, ih]; wr_omega
  have hflat2 : ∀ l : List ℕ, ((l.map fun x => [x]).flatMap encList).length = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x tl ih => simp [encList, ih]; wr_omega
  simp only [ConcreteRow.encode, Graph.encode, encPairs, encLists, matchingConcreteRow,
    List.length_append, List.length_cons, List.flatMap_append, List.flatMap_nil, List.length_nil,
    hflat1, hflat2]
  wr_omega

/-! ## 2. Realizing a partial matching by disjoint paths (`par:crooked-fixed-banks`) -/

/-- A list of paths `Ps` realizes the partial matching `pairs` on named society vertices `X` in `G`
when:
* `Ps.length = pairs.length`;
* each `Ps[k]` is a simple path in `G` from `X[pairs[k].1]` to `X[pairs[k].2]` with no internal
  vertex in `X`;
* distinct paths in `Ps` are pairwise vertex-disjoint. -/
def RealizesMatching (G : Graph) (X : List ℕ) (pairs : List (ℕ × ℕ)) (Ps : List Path) : Prop :=
  Ps.length = pairs.length ∧
  (∀ k (hk : k < pairs.length),
    let P := Ps.getD k ⟨[], []⟩
    let p := pairs[k]'hk
    P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    P.first = X.getD p.1 0 ∧ P.last = X.getD p.2 0 ∧
    ∀ w ∈ P.inner, w ∉ X) ∧
  (∀ k₁ < pairs.length, ∀ k₂ < pairs.length, k₁ ≠ k₂ →
    Disjoint {w | w ∈ (Ps.getD k₁ ⟨[], []⟩).verts} {w | w ∈ (Ps.getD k₂ ⟨[], []⟩).verts})

private theorem path_mem_verts_cases {P : Path} {v : ℕ} (hv : v ∈ P.verts) :
    v = P.first ∨ v = P.last ∨ v ∈ P.inner := by
  unfold Path.first Path.last Path.inner
  cases h : P.verts with
  | nil => rw [h] at hv; simp at hv
  | cons a tl =>
    rw [h] at hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | htl
    · exact Or.inl rfl
    · induction tl using List.reverseRecOn with
      | nil => simp at htl
      | append_singleton init b _ =>
        simp only [List.mem_append, List.mem_singleton] at htl
        rcases htl with hi | rfl
        · exact Or.inr (Or.inr (by simp [hi]))
        · exact Or.inr (Or.inl (by rw [List.getLastD_cons]; simp))

private theorem path_connected_on_verts {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) :
    (G.adj.induce (P.verts.toFinset : Set ℕ)).Connected := by
  have hne : Nonempty (P.verts.toFinset : Set ℕ) := by
    cases h : P.verts with
    | nil => exact (hP.1 h).elim
    | cons a _ => exact ⟨⟨a, by simp⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
  have hreach_idx : ∀ i (hi : i < P.verts.length),
      (G.adj.induce (P.verts.toFinset : Set ℕ)).Reachable
        ⟨P.verts[0]'(Nat.pos_of_ne_zero (List.length_pos_iff.mpr hP.1).ne'),
          List.mem_toFinset.mpr (List.getElem_mem _)⟩
        ⟨P.verts[i]'hi, List.mem_toFinset.mpr (List.getElem_mem hi)⟩ := by
    intro i hi
    induction i with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have hlen := hP.2.2.1
      have hk : k < P.verts.length := by wr_omega
      have hke : k < P.edges.length := by wr_omega
      obtain ⟨hgm, _, hjoin⟩ := hP.2.2.2.2 ⟨k, hke⟩
      have hne_kv : P.verts[k]'hk ≠ P.verts[k + 1]'hi := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq
        wr_omega
      have hadj : (G.adj.induce (P.verts.toFinset : Set ℕ)).Adj
          ⟨P.verts[k]'hk, List.mem_toFinset.mpr (List.getElem_mem hk)⟩
          ⟨P.verts[k + 1]'hi, List.mem_toFinset.mpr (List.getElem_mem hi)⟩ := by
        refine ⟨hne_kv, G.edge ⟨P.edges[k]'hke, hgm⟩, List.getElem_mem hgm, ?_⟩
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi] at hjoin
        exact hjoin
      exact (ih hk).trans hadj.reachable
  rw [Finset.mem_coe, List.mem_toFinset] at hu hv
  obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
  exact (hreach_idx iu hiu).symm.trans (hreach_idx iv hiv)

/-- **Completeness of `par:crooked-fixed-banks`:** any pairwise vertex-disjoint
family of simple paths in `G` realizing `pairs` on `X` with no internal vertices in `X` induces a
`RowModel` of `matchingConcreteRow X.length pairs` in `(G, X)`. -/
theorem realizesMatching_to_rowModel {G : Graph} {X : List ℕ} (hnd : X.Nodup)
    (hX : ∀ v ∈ X, v < G.n) {pairs : List (ℕ × ℕ)} (hm : IsPartialMatching X.length pairs)
    {Ps : List Path} (hPs : RealizesMatching G X pairs Ps) :
    ((matchingConcreteRow X.length pairs).toRow X hnd (matchingConcreteRow_isValid hm)).HasModel G := by
  let R := matchingConcreteRow X.length pairs
  have hR := matchingConcreteRow_isValid hm
  have hRn : R.graph.n = pairs.length + (matchingUnused X.length pairs).length := by
    simp [R, matchingConcreteRow]
  let hbranch : Fin R.graph.n → Finset ℕ := fun u =>
    if h : u.1 < pairs.length then (Ps.getD u.1 ⟨[], []⟩).verts.toFinset
    else {(X.getD ((matchingUnused X.length pairs).getD (u.1 - pairs.length) 0) 0)}
  refine ⟨{
    branch := hbranch
    branch_subset := fun u v hv => by
      dsimp only [hbranch] at hv
      split_ifs at hv with hlt
      · exact (hPs.2.1 u.1 hlt).1.2.2.2.1 v (List.mem_toFinset.mp hv)
      · simp only [Finset.mem_singleton] at hv; subst hv
        have hu' : u.1 - pairs.length < (matchingUnused X.length pairs).length := by wr_omega
        have humem : (matchingUnused X.length pairs).getD (u.1 - pairs.length) 0 ∈
            matchingUnused X.length pairs := by
          rw [List.getD_eq_getElem _ _ hu']; exact List.getElem_mem hu'
        have hpos := (mem_matchingUnused_iff.mp humem).1
        rw [List.getD_eq_getElem _ _ hpos]
        exact hX _ (List.getElem_mem hpos)
    branch_connected := fun u => by
      dsimp only [hbranch]
      split_ifs with hlt
      · exact path_connected_on_verts (hPs.2.1 u.1 hlt).1
      · have : Nonempty ({X.getD ((matchingUnused X.length pairs).getD (u.1 - pairs.length) 0) 0} : Finset ℕ) :=
          ⟨⟨_, Finset.mem_singleton_self _⟩⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        have ha : a.1 = X.getD ((matchingUnused X.length pairs).getD (u.1 - pairs.length) 0) 0 :=
          Finset.mem_singleton.mp a.2
        have hb : b.1 = X.getD ((matchingUnused X.length pairs).getD (u.1 - pairs.length) 0) 0 :=
          Finset.mem_singleton.mp b.2
        have : a = b := Subtype.ext (ha.trans hb.symm)
        subst this; exact SimpleGraph.Reachable.refl _
    branch_disjoint := fun u v huv => by
      have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
      have hu_n : u.1 < R.graph.n := u.2
      have hv_n : v.1 < R.graph.n := v.2
      dsimp only [hbranch]
      by_cases hlu : u.1 < pairs.length <;> by_cases hlv : v.1 < pairs.length
      · simp only [hlu, hlv, ↓reduceDIte]
        rw [Finset.disjoint_left]
        intro x hxu hxv
        exact Set.disjoint_left.mp (hPs.2.2 u.1 hlu v.1 hlv hne)
          (List.mem_toFinset.mp hxu) (List.mem_toFinset.mp hxv)
      · simp only [hlu, hlv, ↓reduceDIte]
        rw [Finset.disjoint_left]
        intro x hxu hxv
        simp only [Finset.mem_singleton] at hxv; subst hxv
        have hv' : v.1 - pairs.length < (matchingUnused X.length pairs).length := by wr_omega
        wr_set idx := (matchingUnused X.length pairs).getD (v.1 - pairs.length) 0
        have hidx_mem : idx ∈ matchingUnused X.length pairs := by
          dsimp only [idx]; rw [List.getD_eq_getElem _ _ hv']; exact List.getElem_mem hv'
        have hidx_lt : idx < X.length := (mem_matchingUnused_iff.mp hidx_mem).1
        have hidx_un := (mem_matchingUnused_iff.mp hidx_mem).2 _ (List.getElem_mem hlu)
        have hxX : X.getD idx 0 ∈ X := by
          rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
        have hspec := hPs.2.1 u.1 hlu
        rcases path_mem_verts_cases (List.mem_toFinset.mp hxu) with hf | hl | hin
        · rw [hspec.2.1] at hf
          have := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hidx_lt)
            (Finset.mem_range.mpr (hm.1 _ (List.getElem_mem hlu)).1) hf
          exact hidx_un.1 this.symm
        · rw [hspec.2.2.1] at hl
          have := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hidx_lt)
            (Finset.mem_range.mpr (hm.1 _ (List.getElem_mem hlu)).2.1) hl
          exact hidx_un.2 this.symm
        · exact hspec.2.2.2 _ hin hxX
      · simp only [hlu, hlv, ↓reduceDIte]
        rw [Finset.disjoint_left]
        intro x hxu hxv
        simp only [Finset.mem_singleton] at hxu; subst hxu
        have hu' : u.1 - pairs.length < (matchingUnused X.length pairs).length := by wr_omega
        wr_set idx := (matchingUnused X.length pairs).getD (u.1 - pairs.length) 0
        have hidx_mem : idx ∈ matchingUnused X.length pairs := by
          dsimp only [idx]; rw [List.getD_eq_getElem _ _ hu']; exact List.getElem_mem hu'
        have hidx_lt : idx < X.length := (mem_matchingUnused_iff.mp hidx_mem).1
        have hidx_un := (mem_matchingUnused_iff.mp hidx_mem).2 _ (List.getElem_mem hlv)
        have hxX : X.getD idx 0 ∈ X := by
          rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
        have hspec := hPs.2.1 v.1 hlv
        rcases path_mem_verts_cases (List.mem_toFinset.mp hxv) with hf | hl | hin
        · rw [hspec.2.1] at hf
          have := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hidx_lt)
            (Finset.mem_range.mpr (hm.1 _ (List.getElem_mem hlv)).1) hf
          exact hidx_un.1 this.symm
        · rw [hspec.2.2.1] at hl
          have := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hidx_lt)
            (Finset.mem_range.mpr (hm.1 _ (List.getElem_mem hlv)).2.1) hl
          exact hidx_un.2 this.symm
        · exact hspec.2.2.2 _ hin hxX
      · simp only [hlu, hlv, ↓reduceDIte]
        rw [Finset.disjoint_left]
        intro x hxu hxv
        simp only [Finset.mem_singleton] at hxu hxv; subst hxu
        have hu' : u.1 - pairs.length < (matchingUnused X.length pairs).length := by wr_omega
        have hv' : v.1 - pairs.length < (matchingUnused X.length pairs).length := by wr_omega
        have humem : (matchingUnused X.length pairs).getD (u.1 - pairs.length) 0 ∈
            matchingUnused X.length pairs := by
          rw [List.getD_eq_getElem _ _ hu']; exact List.getElem_mem hu'
        have hvmem : (matchingUnused X.length pairs).getD (v.1 - pairs.length) 0 ∈
            matchingUnused X.length pairs := by
          rw [List.getD_eq_getElem _ _ hv']; exact List.getElem_mem hv'
        have hiu := (mem_matchingUnused_iff.mp humem).1
        have hiv := (mem_matchingUnused_iff.mp hvmem).1
        have hEq := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hiu) (Finset.mem_range.mpr hiv) hxv
        rw [List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv'] at hEq
        have := (List.Nodup.getElem_inj_iff (matchingUnused_nodup X.length pairs)).mp hEq
        wr_omega
    branch_inter_names := fun u => by
      have hu_lt : u.1 < R.graph.n := u.2
      have hlbl_all : ∀ k (hk : k < R.graph.n), R.labels.getD k [] =
          if hlt : k < pairs.length then [(pairs[k]'hlt).1, (pairs[k]'hlt).2]
          else [(matchingUnused X.length pairs).getD (k - pairs.length) 0] := by
        intro k hk
        dsimp only [R, matchingConcreteRow]
        rw [List.getD_eq_getElem _ [] (by simp; wr_omega)]
        split_ifs with hlt
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
        · have hk' : k - pairs.length < (matchingUnused X.length pairs).length := by wr_omega
          rw [List.getElem_append_right (by simp; wr_omega), List.getElem_map]
          simp only [List.length_map]
          rw [List.getD_eq_getElem _ _ hk']
      have hlbl_get := hlbl_all u.1 hu_lt
      change hbranch u ∩ X.toFinset = ((R.labels.getD u.1 []).map fun i => X.getD i 0).toFinset
      rw [hlbl_get]
      dsimp only [hbranch]
      split_ifs with hlt
      · have hspec := hPs.2.1 u.1 hlt
        have hp := hm.1 _ (List.getElem_mem hlt)
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨hvx, hxX⟩
          rcases path_mem_verts_cases hvx with rfl | rfl | hin
          · exact Or.inl hspec.2.1
          · exact Or.inr hspec.2.2.1
          · exact (hspec.2.2.2 _ hin hxX).elim
        · rintro (rfl | rfl)
          · refine ⟨?_, by rw [List.getD_eq_getElem _ _ hp.1]; exact List.getElem_mem hp.1⟩
            rw [← hspec.2.1]
            cases hvv : (Ps.getD u.1 ⟨[], []⟩).verts with
            | nil => exact (hspec.1.1 hvv).elim
            | cons a _ => unfold Path.first; rw [hvv]; simp
          · refine ⟨?_, by rw [List.getD_eq_getElem _ _ hp.2.1]; exact List.getElem_mem hp.2.1⟩
            rw [← hspec.2.2.1]
            unfold Path.last
            have hne := hspec.1.1
            generalize (Ps.getD u.1 ⟨[], []⟩).verts = vs at hne ⊢
            induction vs using List.reverseRecOn with
            | nil => exact (hne rfl).elim
            | append_singleton _ _ _ => simp
      · have hu' : u.1 - pairs.length < (matchingUnused X.length pairs).length := by wr_omega
        have humem : (matchingUnused X.length pairs).getD (u.1 - pairs.length) 0 ∈
            matchingUnused X.length pairs := by
          rw [List.getD_eq_getElem _ _ hu']; exact List.getElem_mem hu'
        have hlt_x := (mem_matchingUnused_iff.mp humem).1
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton, List.mem_toFinset, List.map_cons,
          List.map_nil, List.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl
          exact ⟨rfl, by rw [List.getD_eq_getElem _ _ hlt_x]; exact List.getElem_mem hlt_x⟩
    has_join := fun u v huv => by
      obtain ⟨_, e, he, _⟩ := huv
      simp [matchingConcreteRow] at he
  }⟩

/-- Extract a simple `Path` in `G` using only edges from `T` and vertices from `B` between any two
vertices `s, t ∈ B` whenever `(branchTreeGraph G T).induce B` is connected. -/
theorem exists_path_in_branchTree {G : Graph} {B : Finset ℕ} {T : List ℕ}
    (hB : ∀ v ∈ B, v < G.n)
    (hconn : ((branchTreeGraph G T).induce (B : Set ℕ)).Connected)
    {s t : ℕ} (hs : s ∈ B) (ht : t ∈ B) :
    ∃ P : Path, P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
      P.first = s ∧ P.last = t ∧ (∀ v ∈ P.verts, v ∈ B) ∧ (∀ e ∈ P.edges, e ∈ T) := by
  classical
  obtain ⟨w, hw_path⟩ := (hconn ⟨s, hs⟩ ⟨t, ht⟩).exists_isPath
  -- Build the `Path` recursively along the simple walk `w`.
  have hbuild : ∀ {a b : (B : Set ℕ)} (wk : ((branchTreeGraph G T).induce (B : Set ℕ)).Walk a b),
      wk.IsPath →
      ∃ P : Path, P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
        P.verts = wk.support.map Subtype.val ∧
        (∀ e ∈ P.edges, e ∈ T) := by
    intro a b wk hwk
    induction wk with
    | @nil u =>
      refine ⟨⟨[u.1], []⟩, ⟨by simp, List.nodup_singleton _, rfl,
        fun v hv => by simp at hv; subst hv; exact hB u.1 u.2, fun i => Fin.elim0 i⟩, by simp,
        fun _ h => by simp at h⟩
    | @cons x y z hxy rest ih =>
      have hrest_path : rest.IsPath := hwk.of_cons
      obtain ⟨P, hP, hPv, hPe⟩ := ih hrest_path
      obtain ⟨_, eid, heid, hgm, hjoin⟩ := hxy
      have hx_not_mem : x.1 ∉ P.verts := by
        rw [hPv, List.mem_map]
        rintro ⟨w, hw, hw_eq⟩
        have : x = w := Subtype.ext hw_eq.symm
        subst this
        have hnd : (x :: rest.support).Nodup := hwk.support_nodup
        exact (List.nodup_cons.mp hnd).1 hw
      have hPfirst : P.verts.getD 0 0 = y.1 := by
        rw [hPv]
        cases rest with
        | nil => rfl
        | cons _ _ => rfl
      refine ⟨⟨x.1 :: P.verts, eid :: P.edges⟩, ?_, by rw [hPv]; rfl, ?_⟩
      · refine ⟨by simp, List.nodup_cons.mpr ⟨hx_not_mem, hP.2.1⟩,
          by simp [hP.2.2.1], ?_, ?_⟩
        · intro v hv
          simp only [List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact hB x.1 x.2
          · exact hP.2.2.2.1 v hv
        · intro ⟨idx, hidx⟩
          cases idx with
          | zero =>
            refine ⟨hgm, hgm, ?_⟩
            change Joins (G.edge ⟨eid, hgm⟩) x.1 (P.verts.getD 0 0)
            rw [hPfirst, Graph.edge, ← List.getD_eq_getElem _ (0, 0) hgm]
            exact hjoin
          | succ j =>
            have hj : j < P.edges.length := by simpa using hidx
            obtain ⟨hjm, _, hj_join⟩ := hP.2.2.2.2 ⟨j, hj⟩
            exact ⟨hjm, hjm, hj_join⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact heid
        · exact hPe e he
  obtain ⟨P, hP, hPv, hPe⟩ := hbuild w hw_path
  have hfirst : P.first = s := by
    unfold Path.first; rw [hPv]; cases w <;> simp
  have hlast : P.last = t := by
    unfold Path.last; rw [hPv]
    have hne : w.support ≠ [] := SimpleGraph.Walk.support_ne_nil w
    have h1 : (w.support.map Subtype.val).getLastD 0 = (w.support.getLast hne).1 := by
      generalize w.support = l at hne ⊢
      induction l using List.reverseRecOn with
      | nil => exact (hne rfl).elim
      | append_singleton _ _ _ => simp
    rw [h1, SimpleGraph.Walk.getLast_support]
  refine ⟨P, hP, hfirst, hlast, fun v hv => ?_, hPe⟩
  rw [hPv, List.mem_map] at hv
  obtain ⟨a, _, rfl⟩ := hv
  exact a.2

/-- **Soundness of `par:crooked-fixed-banks`:** any valid `RowWitness` for
`matchingConcreteRow X.length pairs` in `(G, X)` trims to pairwise vertex-disjoint simple paths
in `G` realizing `pairs` on `X`, with each path drawn from its branch tree `W.branchTrees[k]`. -/
theorem rowWitness_to_realizesMatching {G : Graph} {X : List ℕ}
    {pairs : List (ℕ × ℕ)} (_hm : IsPartialMatching X.length pairs)
    {W : RowWitness} (hW : W.IsValid G X (matchingConcreteRow X.length pairs)) :
    ∃ Ps : List Path, RealizesMatching G X pairs Ps ∧
      ∀ k (_hk : k < pairs.length),
        (∀ v ∈ (Ps.getD k ⟨[], []⟩).verts, v ∈ W.branches.getD k []) ∧
        (∀ e ∈ (Ps.getD k ⟨[], []⟩).edges, e ∈ W.branchTrees.getD k []) := by
  classical
  have hRn : (matchingConcreteRow X.length pairs).graph.n =
      pairs.length + (matchingUnused X.length pairs).length := by
    simp [matchingConcreteRow]
  have hstep : ∀ k : Fin pairs.length,
      ∃ P : Path, P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
        P.first = X.getD (pairs[k.1]'k.2).1 0 ∧
        P.last = X.getD (pairs[k.1]'k.2).2 0 ∧
        (∀ v ∈ P.verts, v ∈ W.branches.getD k.1 []) ∧
        (∀ e ∈ P.edges, e ∈ W.branchTrees.getD k.1 []) ∧
        (∀ w ∈ P.inner, w ∉ X) := by
    intro k
    have hk_n : k.1 < (matchingConcreteRow X.length pairs).graph.n := by wr_omega
    have hWk := hW.2.2.2.1 k.1 hk_n
    have hlbl : (matchingConcreteRow X.length pairs).labels.getD k.1 [] =
        [(pairs[k.1]'k.2).1, (pairs[k.1]'k.2).2] := by
      simp only [matchingConcreteRow]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_append_left (by simp [k.2]), List.getElem_map]
    have hinter := hWk.2.2.1
    rw [hlbl] at hinter
    have hs : X.getD (pairs[k.1]'k.2).1 0 ∈ (W.branches.getD k.1 []).toFinset := by
      have : X.getD (pairs[k.1]'k.2).1 0 ∈
          (W.branches.getD k.1 []).toFinset ∩ X.toFinset := by
        rw [hinter]; simp
      exact (Finset.mem_inter.mp this).1
    have ht : X.getD (pairs[k.1]'k.2).2 0 ∈ (W.branches.getD k.1 []).toFinset := by
      have : X.getD (pairs[k.1]'k.2).2 0 ∈
          (W.branches.getD k.1 []).toFinset ∩ X.toFinset := by
        rw [hinter]; simp
      exact (Finset.mem_inter.mp this).1
    obtain ⟨P, hP, hf, hl, hvB, heT⟩ :=
      exists_path_in_branchTree hWk.2.1 hWk.2.2.2.2.2.1 hs ht
    refine ⟨P, hP, hf, hl, fun v hv => List.mem_toFinset.mp (hvB v hv), heT, fun w hw hwX => ?_⟩
    have hw_inter : w ∈ (W.branches.getD k.1 []).toFinset ∩ X.toFinset :=
      Finset.mem_inter.mpr ⟨hvB w (by
        unfold Path.inner at hw
        exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hw)), List.mem_toFinset.mpr hwX⟩
    rw [hinter] at hw_inter
    simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at hw_inter
    -- `w ∈ P.inner` cannot equal `P.first` or `P.last` since `P.verts.Nodup`.
    have hndP := hP.2.1
    cases hvs : P.verts with
    | nil => exact (hP.1 hvs).elim
    | cons a tl =>
      unfold Path.inner at hw
      rw [hvs] at hndP hw
      simp only [List.tail_cons] at hw
      rcases hw_inter with rfl | rfl
      · rw [← hf] at hw
        simp only [Path.first, hvs, List.headD_cons] at hw
        exact (List.nodup_cons.mp hndP).1 (List.mem_of_mem_dropLast hw)
      · rw [← hl] at hw
        have htl_nd : tl.Nodup := (List.nodup_cons.mp hndP).2
        induction tl using List.reverseRecOn with
        | nil => simp at hw
        | append_singleton init b _ =>
          simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hw
          have hlast_b : P.last = b := by unfold Path.last; rw [hvs, List.getLastD_cons]; simp
          rw [hlast_b] at hw
          have hnd_ab := List.nodup_append.mp htl_nd
          exact hnd_ab.2.2 b hw b (List.mem_singleton_self b) rfl
  choose fP hfP using hstep
  let Ps : List Path := List.ofFn fP
  refine ⟨Ps, ⟨by simp [Ps], ?_, ?_⟩, ?_⟩
  · intro k hk
    have hget : Ps.getD k ⟨[], []⟩ = fP ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [Ps, hk])]; simp [Ps]
    rw [hget]
    exact ⟨(hfP ⟨k, hk⟩).1, (hfP ⟨k, hk⟩).2.1, (hfP ⟨k, hk⟩).2.2.1, (hfP ⟨k, hk⟩).2.2.2.2.2⟩
  · intro k₁ hk₁ k₂ hk₂ hne
    have hg1 : Ps.getD k₁ ⟨[], []⟩ = fP ⟨k₁, hk₁⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [Ps, hk₁])]; simp [Ps]
    have hg2 : Ps.getD k₂ ⟨[], []⟩ = fP ⟨k₂, hk₂⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [Ps, hk₂])]; simp [Ps]
    rw [hg1, hg2, Set.disjoint_left]
    intro v hv1 hv2
    exact Finset.disjoint_left.mp
      (hW.2.2.2.2.1 k₁ (by wr_omega) k₂ (by wr_omega) hne)
      (List.mem_toFinset.mpr ((hfP ⟨k₁, hk₁⟩).2.2.2.1 v hv1))
      (List.mem_toFinset.mpr ((hfP ⟨k₂, hk₂⟩).2.2.2.1 v hv2))
  · intro k hk
    have hget : Ps.getD k ⟨[], []⟩ = fP ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [Ps, hk])]; simp [Ps]
    rw [hget]
    exact ⟨(hfP ⟨k, hk⟩).2.2.2.1, (hfP ⟨k, hk⟩).2.2.2.2.1⟩

/-- **Exact equivalence of `par:crooked-fixed-banks`:** `matchingConcreteRow` has
a `RowModel` in `(G, X)` iff there exist pairwise vertex-disjoint simple paths in `G` realizing
`pairs` on `X` with no internal vertex in `X`. -/
theorem realizesMatching_iff_hasModel {G : Graph} {X : List ℕ} (hnd : X.Nodup)
    (hX : ∀ v ∈ X, v < G.n) {pairs : List (ℕ × ℕ)} (hm : IsPartialMatching X.length pairs) :
    (∃ Ps : List Path, RealizesMatching G X pairs Ps) ↔
      ((matchingConcreteRow X.length pairs).toRow X hnd (matchingConcreteRow_isValid hm)).HasModel G := by
  constructor
  · rintro ⟨Ps, hPs⟩
    exact realizesMatching_to_rowModel hnd hX hm hPs
  · rintro ⟨M⟩
    obtain ⟨W, hW⟩ := RowWitness.exists_of_rowModel hnd (matchingConcreteRow_isValid hm) M
    obtain ⟨Ps, hPs, _⟩ := rowWitness_to_realizesMatching hm hW
    exact ⟨Ps, hPs⟩

/-! ## 3. Lifting paths from `cropGraph` and soundness/completeness of `par:surface-crop` -/

/-- Lift a path in `cropGraph G eMask rayEdges delV` back to `G` by mapping each edge ID through
`origE = cropOrigE G eMask rayEdges delV`. Vertices stay identical since `cropGraph` preserves
vertex IDs. -/
def liftPath (origE : List ℕ) (P : Path) : Path where
  verts := P.verts
  edges := P.edges.map fun e => origE.getD e 0

theorem liftPath_first (origE : List ℕ) (P : Path) : (liftPath origE P).first = P.first := rfl
theorem liftPath_last (origE : List ℕ) (P : Path) : (liftPath origE P).last = P.last := rfl

private theorem graph_edge_eq_getD (G : Graph) (e : ℕ) (h : e < G.m) :
    G.edge ⟨e, h⟩ = G.edges.getD e (0, 0) :=
  (List.getD_eq_getElem G.edges (0, 0) h).symm

/-- Lifting a valid path from `J = cropGraph G eMask rayEdges delV` produces a valid path in `G`
whose edges all satisfy `cropKeepEdge` (hence every vertex incident to an edge has `delV[v] = 0`). -/
theorem liftPath_isPath {G : Graph} {eMask rayEdges delV : List ℕ}
    {P : Path} (hP : P.IsPathIn (cropGraph G eMask rayEdges delV)
      {v | v < (cropGraph G eMask rayEdges delV).n} {e | e < (cropGraph G eMask rayEdges delV).m}) :
    let Q := liftPath (cropOrigE G eMask rayEdges delV) P
    Q.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    (∀ e ∈ Q.edges, e < G.m ∧ cropKeepEdge G eMask rayEdges delV e = true) ∧
    (∀ v ∈ Q.verts, 0 < Q.edges.length → delV.getD v 0 = 0) := by
  let J := cropGraph G eMask rayEdges delV
  let origE := cropOrigE G eMask rayEdges delV
  let Q := liftPath origE P
  have hback : ∀ e < J.m, origE.getD e 0 < G.m ∧
      cropKeepEdge G eMask rayEdges delV (origE.getD e 0) = true ∧
      J.edges.getD e (0, 0) = G.edges.getD (origE.getD e 0) (0, 0) := by
    intro e he
    have he' : e < origE.length := by rwa [← cropGraph_m G eMask rayEdges delV]
    have hmem : origE.getD e 0 ∈ origE := by
      rw [List.getD_eq_getElem _ _ he']; exact List.getElem_mem he'
    simp only [origE, cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range] at hmem
    exact ⟨hmem.1, hmem.2, (cropGraph_edge_back eMask rayEdges delV he).2.1⟩
  have hQ_path : Q.IsPathIn G {v | v < G.n} {e | e < G.m} := by
    refine ⟨hP.1, hP.2.1, by simp [Q, liftPath, hP.2.2.1], hP.2.2.2.1, ?_⟩
    intro i
    have hi : i.1 < Q.edges.length := i.2
    have hiP : i.1 < P.edges.length := by simpa [Q, liftPath] using hi
    obtain ⟨hmJ, _, hjoin⟩ := hP.2.2.2.2 ⟨i.1, hiP⟩
    obtain ⟨hgm, _, hedgeEq⟩ := hback _ hmJ
    have hQe : Q.edges[i] = origE.getD (P.edges[(⟨i.1, hiP⟩ : Fin P.edges.length)]) 0 := by
      simp only [Q, liftPath]; exact List.getElem_map _
    refine ⟨by rwa [hQe], by rwa [hQe], ?_⟩
    rw [graph_edge_eq_getD G _ _, hQe, ← hedgeEq]
    rw [graph_edge_eq_getD J _ hmJ] at hjoin
    exact hjoin
  have hQ_edges : ∀ e ∈ Q.edges, e < G.m ∧ cropKeepEdge G eMask rayEdges delV e = true := by
    intro e he
    simp only [Q, liftPath, List.mem_map] at he
    obtain ⟨eJ, heJ, rfl⟩ := he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heJ
    obtain ⟨hmJ, _, _⟩ := hP.2.2.2.2 ⟨i, hi⟩
    exact ⟨(hback _ hmJ).1, (hback _ hmJ).2.1⟩
  have hQ_del : ∀ v ∈ Q.verts, 0 < Q.edges.length → delV.getD v 0 = 0 := by
    intro v hv hpos
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hlenQ : Q.edges.length + 1 = Q.verts.length := hQ_path.2.2.1
    by_cases hlt : k < Q.edges.length
    · obtain ⟨hgm, _, hj⟩ := hQ_path.2.2.2.2 ⟨k, hlt⟩
      have hkeep := (hQ_edges _ (List.getElem_mem hlt)).2
      simp only [cropKeepEdge, Bool.and_eq_true, decide_eq_true_eq] at hkeep
      rw [Graph.edge, ← List.getD_eq_getElem _ (0, 0) hgm, List.getD_eq_getElem _ _ hk] at hj
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; exact hkeep.1.2
      · rw [← h2]; exact hkeep.2
    · have hk1 : k - 1 < Q.edges.length := by wr_omega
      obtain ⟨hgm, _, hj⟩ := hQ_path.2.2.2.2 ⟨k - 1, hk1⟩
      have hkeep := (hQ_edges _ (List.getElem_mem hk1)).2
      simp only [cropKeepEdge, Bool.and_eq_true, decide_eq_true_eq] at hkeep
      have hk_eq : k - 1 + 1 = k := by wr_omega
      rw [Graph.edge, ← List.getD_eq_getElem _ (0, 0) hgm, hk_eq, List.getD_eq_getElem _ _ hk] at hj
      rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [← h2]; exact hkeep.2
      · rw [← h1]; exact hkeep.1.2
  exact ⟨hQ_path, hQ_edges, hQ_del⟩

/-- **Completeness of `par:surface-crop` (Section 10):**
Given a nest `C` and restriction cycle `C_c` (`2 ≤ c.1`), let
`J = cropGraph S.graph eMask rayEdges delV` where `eMask` marks the edges of `I_{c-2}`, `rayEdges`
contains the edges of available radial paths, and `delV` marks `S.sites \ X`. Any pairwise
vertex-disjoint proper linkage `Ps` in `S` realizing a partial matching `pairs` on `X` whose edges
in `O_{c-2}` all belong to `rayEdges` lifts to a linkage `Ps_J` realizing `pairs` in `J` (hence
`matchingConcreteRow X.length pairs` has a `RowModel` in `(J, X)`). -/
theorem crop_test_completeness {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (c : Fin s) (hc : 2 ≤ c.1)
    {X : List ℕ} {eMask rayEdges delV : List ℕ}
    (heMask : ∀ e < S.graph.m,
      e ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c.1 - 2, by wr_omega⟩)
          (hN.avoids_center ⟨c.1 - 2, by wr_omega⟩))).edges →
      eMask.getD e 0 ≠ 0)
    (hdelV : ∀ v < S.graph.n, delV.getD v 0 ≠ 0 → v ∈ S.sites ∧ v ∉ X)
    {pairs : List (ℕ × ℕ)} (hm : IsPartialMatching X.length pairs) {Ps : List Path}
    (hPs : RealizesMatching S.graph X pairs Ps)
    (hproper : ∀ k < pairs.length, ∀ v ∈ (Ps.getD k ⟨[], []⟩).inner, v ∉ S.sites)
    (houter_in_rays : ∀ k < pairs.length, ∀ e ∈ (Ps.getD k ⟨[], []⟩).edges,
      e ∈ (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c.1 - 2, by wr_omega⟩)
          (hN.avoids_center ⟨c.1 - 2, by wr_omega⟩))).edges →
      e ∈ rayEdges) :
    ∃ Ps_J : List Path, RealizesMatching (cropGraph S.graph eMask rayEdges delV) X pairs Ps_J := by
  let J := cropGraph S.graph eMask rayEdges delV
  let origE := cropOrigE S.graph eMask rayEdges delV
  let c2 : Fin s := ⟨c.1 - 2, by wr_omega⟩
  have hpart := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded c2) (hN.avoids_center c2)) (hN.separates c2)
  have hcov : ∀ e < S.graph.m,
      e ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded c2) (hN.avoids_center c2))).edges ∨
      e ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded c2) (hN.avoids_center c2))).edges := by
    intro e he
    have : e ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded c2) (hN.avoids_center c2))).edges ∪
        (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded c2) (hN.avoids_center c2))).edges := by
      rw [hpart.2.2.2.2.2.1]; exact he
    exact this
  have hkeep_edge : ∀ k (hk : k < pairs.length), ∀ i (hi : i < (Ps.getD k ⟨[], []⟩).edges.length),
      (Ps.getD k ⟨[], []⟩).edges[i]'hi ∈ origE := by
    intro k hk i hi
    let P := Ps.getD k ⟨[], []⟩
    have hspec := hPs.2.1 k hk
    dsimp only at hspec
    have hp := hm.1 _ (List.getElem_mem hk)
    obtain ⟨hgm, _, hj⟩ := hspec.1.2.2.2.2 ⟨i, hi⟩
    have hke_mem : P.edges[i]'hi ∈ P.edges := List.getElem_mem hi
    have hmark : eMask.getD (P.edges[i]'hi) 0 ≠ 0 ∨ P.edges[i]'hi ∈ rayEdges := by
      rcases hcov _ hgm with hI | hO
      · exact Or.inl (heMask _ hgm hI)
      · exact Or.inr (houter_in_rays k hk _ hke_mem hO)
    have hnot_del : ∀ v ∈ P.verts, delV.getD v 0 = 0 := by
      intro v hv
      by_contra hne
      obtain ⟨hvS, hvX⟩ := hdelV v (hspec.1.2.2.2.1 v hv) hne
      rcases path_mem_verts_cases hv with rfl | rfl | hin
      · rw [hspec.2.1] at hvX
        exact hvX (by rw [List.getD_eq_getElem _ _ hp.1]; exact List.getElem_mem hp.1)
      · rw [hspec.2.2.1] at hvX
        exact hvX (by rw [List.getD_eq_getElem _ _ hp.2.1]; exact List.getElem_mem hp.2.1)
      · exact hproper k hk v hin hvS
    have hlenP : (Ps.getD k ⟨[], []⟩).edges.length + 1 = P.verts.length := hspec.1.2.2.1
    have hv1 : P.verts.getD i 0 ∈ P.verts := by
      have hi1 : i < P.verts.length := by wr_omega
      rw [List.getD_eq_getElem _ _ hi1]; exact List.getElem_mem hi1
    have hv2 : P.verts.getD (i + 1) 0 ∈ P.verts := by
      have hi2 : i + 1 < P.verts.length := by wr_omega
      rw [List.getD_eq_getElem _ _ hi2]; exact List.getElem_mem hi2
    have hdel1 : delV.getD (S.graph.edges.getD (P.edges[i]'hi) (0, 0)).1 0 = 0 ∧
        delV.getD (S.graph.edges.getD (P.edges[i]'hi) (0, 0)).2 0 = 0 := by
      rw [Graph.edge, ← List.getD_eq_getElem _ (0, 0) hgm] at hj
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hnot_del _ hv1, h2 ▸ hnot_del _ hv2⟩
      · exact ⟨h1 ▸ hnot_del _ hv2, h2 ▸ hnot_del _ hv1⟩
    simp only [origE, cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range,
      cropKeepEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨hgm, ⟨hmark, hdel1.1⟩, hdel1.2⟩
  let toJ (P : Path) : Path := ⟨P.verts, P.edges.map fun e => origE.idxOf e⟩
  refine ⟨Ps.map toJ, ⟨by simp [hPs.1], ?_, ?_⟩⟩
  · intro k hk
    have hkP : k < Ps.length := by rw [hPs.1]; exact hk
    have hget : (Ps.map toJ).getD k ⟨[], []⟩ = toJ (Ps.getD k ⟨[], []⟩) := by
      rw [List.getD_eq_getElem _ _ (by simp [hkP]), List.getElem_map,
        ← List.getD_eq_getElem _ _ hkP]
    rw [hget]
    have hspec := hPs.2.1 k hk
    dsimp only at hspec
    refine ⟨?_, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
    refine ⟨hspec.1.1, hspec.1.2.1, by simp only [toJ, List.length_map]; exact hspec.1.2.2.1,
      hspec.1.2.2.2.1, ?_⟩
    intro i
    have hi : i.1 < (toJ (Ps.getD k ⟨[], []⟩)).edges.length := i.2
    have hiP : i.1 < (Ps.getD k ⟨[], []⟩).edges.length := by simpa [toJ] using hi
    have hmem : (Ps.getD k ⟨[], []⟩).edges[i.1]'hiP ∈ origE := hkeep_edge k hk i.1 hiP
    have hidx_lt : origE.idxOf ((Ps.getD k ⟨[], []⟩).edges[i.1]'hiP) < J.m := by
      rw [cropGraph_m]; exact List.idxOf_lt_length_of_mem hmem
    obtain ⟨hgm, _, hj⟩ := hspec.1.2.2.2.2 ⟨i.1, hiP⟩
    have htoJe : (toJ (Ps.getD k ⟨[], []⟩)).edges[i] =
        origE.idxOf ((Ps.getD k ⟨[], []⟩).edges[i.1]'hiP) := by simp [toJ]
    refine ⟨by rwa [htoJe], by rwa [htoJe], ?_⟩
    have hback := (cropGraph_edge_back eMask rayEdges delV hidx_lt).2.1
    have hget_idx : origE.getD (origE.idxOf ((Ps.getD k ⟨[], []⟩).edges[i.1]'hiP)) 0 =
        (Ps.getD k ⟨[], []⟩).edges[i.1]'hiP := by
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
    rw [hget_idx] at hback
    rw [graph_edge_eq_getD J _ _, htoJe, hback]
    rw [graph_edge_eq_getD S.graph _ hgm] at hj
    exact hj
  · intro k₁ hk₁ k₂ hk₂ hne
    have h1 : (Ps.map toJ).getD k₁ ⟨[], []⟩ = toJ (Ps.getD k₁ ⟨[], []⟩) := by
      rw [List.getD_eq_getElem _ _ (by simp [hPs.1, hk₁]), List.getElem_map,
        ← List.getD_eq_getElem _ _ (by rw [hPs.1]; exact hk₁)]
    have h2 : (Ps.map toJ).getD k₂ ⟨[], []⟩ = toJ (Ps.getD k₂ ⟨[], []⟩) := by
      rw [List.getD_eq_getElem _ _ (by simp [hPs.1, hk₂]), List.getElem_map,
        ← List.getD_eq_getElem _ _ (by rw [hPs.1]; exact hk₂)]
    rw [h1, h2]
    exact hPs.2.2 k₁ hk₁ k₂ hk₂ hne

/-- **Soundness of `par:surface-crop` (Section 10):**
Given a nest `C` and restriction cycle `C_c` (`2 ≤ c.1`) with pairwise vertex-disjoint orthogonal
radial paths `Rs : Fin K → Path`, let `X := List.ofFn (fun i => (Rs i).first)` and
`J := cropGraph S.graph eMask rayEdges delV` where `eMask` marks only edges in `I_{c-2}`, `rayEdges`
contains only edges of `Rs`, and `delV` marks every vertex in `S.sites \ X`. Then lifting any `Ps_J`
realizing a valid partial matching `pairs` in `(J, X)` via `liftPath (cropOrigE ...)` produces
pairwise vertex-disjoint **proper** paths `Ps` in `S` realizing `pairs` on `X`, such that every path
`Ps[k]` agrees with its two prescribed radial paths `[Rs u_k, Rs v_k]` on `O_c` (hence `Ps` is
coterminal with its used radial paths on `O_c`). -/
theorem crop_test_soundness {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (c : Fin s) (hc : 2 ≤ c.1)
    {K : ℕ} (Rs : Fin K → Path)
    (hRs_orth : ∀ i : Fin K, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (Rs i))
    (hRs_disj : ∀ i₁ i₂ : Fin K, i₁ ≠ i₂ →
      Disjoint {v | v ∈ (Rs i₁).verts} {v | v ∈ (Rs i₂).verts})
    {eMask rayEdges delV : List ℕ}
    (heMask : ∀ e < S.graph.m, eMask.getD e 0 ≠ 0 →
      e ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c.1 - 2, by wr_omega⟩)
          (hN.avoids_center ⟨c.1 - 2, by wr_omega⟩))).edges)
    (hray : ∀ e ∈ rayEdges, ∃ i : Fin K, e ∈ (Rs i).edges)
    (hdelV : ∀ v ∈ S.sites, v ∉ List.ofFn (fun i : Fin K => (Rs i).first) → delV.getD v 0 ≠ 0)
    {pairs : List (ℕ × ℕ)} (hm : IsPartialMatching K pairs)
    {Ps_J : List Path}
    (hPs_J : RealizesMatching (cropGraph S.graph eMask rayEdges delV)
      (List.ofFn fun i : Fin K => (Rs i).first) pairs Ps_J) :
    let X := List.ofFn fun i : Fin K => (Rs i).first
    let Ps := Ps_J.map (liftPath (cropOrigE S.graph eMask rayEdges delV))
    RealizesMatching S.graph X pairs Ps ∧
    (∀ k < pairs.length, ∀ v ∈ (Ps.getD k ⟨[], []⟩).inner, v ∉ S.sites) ∧
    (∀ k (hk : k < pairs.length),
      let p := pairs[k]'hk
      (Ps.getD k ⟨[], []⟩).toSubgraph.AgreesOn
        (unionPaths [Rs ⟨p.1, (hm.1 _ (List.getElem_mem hk)).1⟩,
          Rs ⟨p.2, (hm.1 _ (List.getElem_mem hk)).2.1⟩])
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded c) (hN.avoids_center c)))) ∧
    IsCoterminal Ps
      (pairs.flatMap fun p =>
        if h : p.1 < K ∧ p.2 < K then [Rs ⟨p.1, h.1⟩, Rs ⟨p.2, h.2⟩] else [])
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded c) (hN.avoids_center c))) := by
  let X := List.ofFn fun i : Fin K => (Rs i).first
  let origE := cropOrigE S.graph eMask rayEdges delV
  let Ps := Ps_J.map (liftPath origE)
  let c2 : Fin s := ⟨c.1 - 2, by wr_omega⟩
  let c1 : Fin s := ⟨c.1 - 1, by wr_omega⟩
  have hc21 : c2 < c1 := Fin.mk_lt_mk.mpr (by wr_omega)
  have hc1c : c1 < c := Fin.mk_lt_mk.mpr (by wr_omega)
  have hX_nd : X.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    have hiK : i < K := by simpa [X] using hi
    have hjK : j < K := by simpa [X] using hj
    simp only [X, List.getElem_ofFn] at hEq
    by_contra hne
    have hij : (⟨i, hiK⟩ : Fin K) ≠ ⟨j, hjK⟩ := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
    have hfi : (Rs ⟨i, hiK⟩).first ∈ (Rs ⟨i, hiK⟩).verts := by
      cases h : (Rs ⟨i, hiK⟩).verts with
      | nil => exact ((hRs_orth ⟨i, hiK⟩).1.1.1 h).elim
      | cons a _ => simp [Path.first, h]
    have hfj : (Rs ⟨j, hjK⟩).first ∈ (Rs ⟨j, hjK⟩).verts := by
      cases h : (Rs ⟨j, hjK⟩).verts with
      | nil => exact ((hRs_orth ⟨j, hjK⟩).1.1.1 h).elim
      | cons a _ => simp [Path.first, h]
    exact Set.disjoint_left.mp (hRs_disj _ _ hij) hfi (hEq ▸ hfj)
  -- Helper: `Ps[k] = liftPath origE (Ps_J[k])`.
  have hPs_get : ∀ k (hk : k < pairs.length),
      Ps.getD k ⟨[], []⟩ = liftPath origE (Ps_J.getD k ⟨[], []⟩) := by
    intro k hk
    have hkP : k < Ps_J.length := by rw [hPs_J.1]; exact hk
    rw [List.getD_eq_getElem _ _ (by simp [Ps, hkP]), List.getElem_map,
      ← List.getD_eq_getElem _ _ hkP]
  -- 1. `RealizesMatching S.graph X pairs Ps`
  have hReal : RealizesMatching S.graph X pairs Ps := by
    refine ⟨by simp [Ps, hPs_J.1], ?_, ?_⟩
    · intro k hk
      rw [hPs_get k hk]
      have hspec := hPs_J.2.1 k hk
      exact ⟨(liftPath_isPath hspec.1).1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
    · intro k₁ hk₁ k₂ hk₂ hne
      rw [hPs_get k₁ hk₁, hPs_get k₂ hk₂]
      exact hPs_J.2.2 k₁ hk₁ k₂ hk₂ hne
  -- 2. Properness: every internal vertex avoids `S.sites`.
  have hProper : ∀ k < pairs.length, ∀ v ∈ (Ps.getD k ⟨[], []⟩).inner, v ∉ S.sites := by
    intro k hk v hv hvS
    rw [hPs_get k hk] at hv
    have hspec := hPs_J.2.1 k hk
    have hp := hm.1 _ (List.getElem_mem hk)
    have hfl_ne : (liftPath origE (Ps_J.getD k ⟨[], []⟩)).first ≠
        (liftPath origE (Ps_J.getD k ⟨[], []⟩)).last := by
      rw [liftPath_first, liftPath_last, hspec.2.1, hspec.2.2.1]
      intro hEq
      have hXlen : X.length = K := by simp [X]
      exact hp.2.2 (injOn_getD_of_nodup hX_nd
        (Finset.mem_range.mpr (hXlen.symm ▸ hp.1))
        (Finset.mem_range.mpr (hXlen.symm ▸ hp.2.1)) hEq)
    wr_set Q0 := liftPath origE (Ps_J.getD k ⟨[], []⟩)
    have hQ0_path : Q0.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (liftPath_isPath hspec.1).1
    have hlenQ0 : Q0.edges.length + 1 = Q0.verts.length := hQ0_path.2.2.1
    have hepos : 0 < Q0.edges.length := by
      by_contra h0
      have hz : Q0.edges.length = 0 := by wr_omega
      have hlen1 : Q0.verts.length = 1 := by wr_omega
      cases hvs : Q0.verts with
      | nil => rw [hvs] at hlen1; simp at hlen1
      | cons a tl =>
        cases tl with
        | nil => exact hfl_ne (by unfold Path.first Path.last; rw [hvs]; simp)
        | cons _ _ => rw [hvs] at hlen1; simp at hlen1
    have hv_in : v ∈ Q0.verts := by
      unfold Path.inner at hv
      exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
    have hdel0 := (liftPath_isPath hspec.1).2.2 v hv_in hepos
    have hv_notX : v ∉ X := hspec.2.2.2 v hv
    exact hdelV v hvS hv_notX hdel0
  -- 3. Build the subgraph `H` agreeing with `Rs` on `O_{c-1}` and apply `lemma_10_3_part3`.
  have hpart1 := T.lemma_10_3_part1 hR hCyl arcChoice hN hc21
  have hI2_sub := (T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded c2) (hN.avoids_center c2)) (hN.separates c2)).1
  let H : Subgraph :=
    { verts := {v | ∃ e ∈ origE,
          v = (S.graph.edges.getD e (0, 0)).1 ∨ v = (S.graph.edges.getD e (0, 0)).2} ∪
        (unionPaths (List.ofFn Rs)).verts
      edges := {e | e ∈ origE} ∪ (unionPaths (List.ofFn Rs)).edges }
  have hH_sub : H.IsSubgraphOf S.graph := by
    refine ⟨?_, ?_⟩
    · rintro v (⟨e, he, rfl | rfl⟩ | ⟨P, hP, hvP⟩)
      · simp only [origE, cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range] at he
        have hmem : S.graph.edges.getD e (0, 0) ∈ S.graph.edges := by
          rw [List.getD_eq_getElem _ _ he.1]; exact List.getElem_mem he.1
        exact (hS.1 _ hmem).1
      · simp only [origE, cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range] at he
        have hmem : S.graph.edges.getD e (0, 0) ∈ S.graph.edges := by
          rw [List.getD_eq_getElem _ _ he.1]; exact List.getElem_mem he.1
        exact (hS.1 _ hmem).2
      · rw [List.mem_ofFn] at hP
        obtain ⟨i, rfl⟩ := hP
        exact (hRs_orth i).1.1.2.2.2.1 v hvP
    · rintro e (he | ⟨P, hP, heP⟩)
      · simp only [origE, cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range] at he
        refine ⟨he.1, ?_, ?_⟩
        · left; refine ⟨e, ?_, Or.inl ?_⟩
          · simp only [origE, cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range]; exact he
          · unfold Graph.edge; rw [List.getD_eq_getElem _ (0, 0) he.1]
        · left; refine ⟨e, ?_, Or.inr ?_⟩
          · simp only [origE, cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range]; exact he
          · unfold Graph.edge; rw [List.getD_eq_getElem _ (0, 0) he.1]
      · rw [List.mem_ofFn] at hP
        obtain ⟨i, rfl⟩ := hP
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp heP
        obtain ⟨hgm, _, hj⟩ := (hRs_orth i).1.1.2.2.2.2 ⟨idx, hidx⟩
        have hlen := (hRs_orth i).1.1.2.2.1
        have hv1 : (Rs i).verts.getD idx 0 ∈ (Rs i).verts := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hv2 : (Rs i).verts.getD (idx + 1) 0 ∈ (Rs i).verts := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        refine ⟨hgm, ?_, ?_⟩
        · right; refine ⟨Rs i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
          rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1 ▸ hv1
          · exact h1 ▸ hv2
        · right; refine ⟨Rs i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
          rcases hj with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 ▸ hv2
          · exact h2 ▸ hv1
  have hH_agree : H.AgreesOn (unionPaths (List.ofFn Rs))
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded c1) (hN.avoids_center c1))) := by
    have hedge_ray_of_not_I2 : ∀ e ∈ origE,
        (e ∉ (T.innerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded c2) (hN.avoids_center c2))).edges) →
        ∃ i : Fin K, e ∈ (Rs i).edges := by
      intro e he hnotI
      simp only [origE, cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range,
        cropKeepEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
      rcases he.2.1.1 with hmask | hre
      · exact (hnotI (heMask e he.1 hmask)).elim
      · exact hray e hre
    constructor
    · ext v; simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hvH, hvO1⟩
        refine ⟨?_, hvO1⟩
        rcases hvH with ⟨e, he, hv_end⟩ | hvR
        · have hnotI : e ∉ (T.innerSubgraph arcChoice
              (T.fullTrace hR (hN.grounded c2) (hN.avoids_center c2))).edges := by
            intro heI
            have hsub := hI2_sub.2 e heI
            have hgm : e < S.graph.m := hsub.1
            have hvI : v ∈ (T.innerSubgraph arcChoice
                (T.fullTrace hR (hN.grounded c2) (hN.avoids_center c2))).verts := by
              have hge : S.graph.edge ⟨e, hgm⟩ = S.graph.edges.getD e (0, 0) := by
                unfold Graph.edge; exact (List.getD_eq_getElem _ (0, 0) hgm).symm
              rcases hv_end with rfl | rfl
              · rw [← hge]; exact hsub.2.1
              · rw [← hge]; exact hsub.2.2
            exact Set.disjoint_left.mp hpart1.1 (Or.inl hvI) (Or.inl hvO1)
          obtain ⟨i, hi_e⟩ := hedge_ray_of_not_I2 e he hnotI
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hi_e
          obtain ⟨hgm, _, hj⟩ := (hRs_orth i).1.1.2.2.2.2 ⟨idx, hidx⟩
          have hlen := (hRs_orth i).1.1.2.2.1
          have hv1 : (Rs i).verts.getD idx 0 ∈ (Rs i).verts := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hv2 : (Rs i).verts.getD (idx + 1) 0 ∈ (Rs i).verts := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          rw [Graph.edge, ← List.getD_eq_getElem _ (0, 0) hgm] at hj
          refine ⟨Rs i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
          rcases hv_end with rfl | rfl <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1 ▸ hv1
          · exact h1 ▸ hv2
          · exact h2 ▸ hv2
          · exact h2 ▸ hv1
        · exact hvR
      · rintro ⟨hvR, hvO1⟩; exact ⟨Or.inr hvR, hvO1⟩
    · ext e; simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨heH, heO1⟩
        refine ⟨?_, heO1⟩
        rcases heH with he | heR
        · have hnotI : e ∉ (T.innerSubgraph arcChoice
              (T.fullTrace hR (hN.grounded c2) (hN.avoids_center c2))).edges := fun heI =>
            Set.disjoint_left.mp hpart1.2 (Or.inl heI) (Or.inl heO1)
          obtain ⟨i, hi_e⟩ := hedge_ray_of_not_I2 e he hnotI
          exact ⟨Rs i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi_e⟩
        · exact heR
      · rintro ⟨heR, heO1⟩; exact ⟨Or.inr heR, heO1⟩
  have hAgree_each : ∀ k (hk : k < pairs.length),
      let p := pairs[k]'hk
      (Ps.getD k ⟨[], []⟩).toSubgraph.AgreesOn
        (unionPaths [Rs ⟨p.1, (hm.1 _ (List.getElem_mem hk)).1⟩,
          Rs ⟨p.2, (hm.1 _ (List.getElem_mem hk)).2.1⟩])
        (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded c) (hN.avoids_center c))) := by
    intro k hk
    let p := pairs[k]'hk
    have hp := hm.1 _ (List.getElem_mem hk)
    let Q := Ps.getD k ⟨[], []⟩
    have hQspec := hReal.2.1 k hk
    dsimp only at hQspec
    have hQlift := hPs_get k hk
    have hQ_path_H : Q.IsPathIn S.graph H.verts H.edges := by
      have hQ_edges_orig : ∀ e ∈ Q.edges, e ∈ origE := by
        intro e he
        dsimp only [Q] at he
        rw [hQlift] at he
        have hlt_keep := (liftPath_isPath (hPs_J.2.1 k hk).1).2.1 e he
        simp only [origE, cropOrigE, cropOrigEPrefix, List.mem_filter, List.mem_range]
        exact hlt_keep
      have hQ_ne : Q.first ≠ Q.last := by
        dsimp only [Q]
        rw [hQspec.2.1, hQspec.2.2.1]
        intro hEq
        have hXlen : X.length = K := by simp [X]
        exact hp.2.2 (injOn_getD_of_nodup hX_nd
          (Finset.mem_range.mpr (hXlen.symm ▸ hp.1))
          (Finset.mem_range.mpr (hXlen.symm ▸ hp.2.1)) hEq)
      have hlenQ : Q.edges.length + 1 = Q.verts.length := hQspec.1.2.2.1
      have hepos : 0 < Q.edges.length := by
        by_contra h0
        have hz : Q.edges.length = 0 := by wr_omega
        have hlen1 : Q.verts.length = 1 := by wr_omega
        cases hvs : Q.verts with
        | nil => simp [hvs] at hlen1
        | cons a tl =>
          cases tl with
          | nil => exact hQ_ne (by simp [Path.first, Path.last, hvs])
          | cons _ _ => simp [hvs] at hlen1
      refine ⟨hQspec.1.1, hQspec.1.2.1, hQspec.1.2.2.1, ?_, ?_⟩
      · intro v hv
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
        by_cases hlt : idx < Q.edges.length
        · obtain ⟨hgm, _, hj⟩ := hQspec.1.2.2.2.2 ⟨idx, hlt⟩
          have he_orig := hQ_edges_orig _ (List.getElem_mem hlt)
          rw [Graph.edge, ← List.getD_eq_getElem _ (0, 0) hgm, List.getD_eq_getElem _ _ hidx] at hj
          left; refine ⟨Q.edges[idx]'hlt, he_orig, ?_⟩
          rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
        · have hidx1 : idx - 1 < Q.edges.length := by wr_omega
          obtain ⟨hgm, _, hj⟩ := hQspec.1.2.2.2.2 ⟨idx - 1, hidx1⟩
          have he_orig := hQ_edges_orig _ (List.getElem_mem hidx1)
          have hsub : idx - 1 + 1 = idx := by wr_omega
          rw [Graph.edge, ← List.getD_eq_getElem _ (0, 0) hgm, hsub, List.getD_eq_getElem _ _ hidx] at hj
          left; refine ⟨Q.edges[idx - 1]'hidx1, he_orig, ?_⟩
          rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2.symm
          · exact Or.inl h1.symm
      · intro i
        obtain ⟨hgm, _, hj⟩ := hQspec.1.2.2.2.2 i
        exact ⟨hgm, Or.inl (hQ_edges_orig _ (List.getElem_mem i.2)), hj⟩
    have hQf : Q.first = (Rs ⟨p.1, hp.1⟩).first := by
      dsimp only [Q, p]; rw [hQspec.2.1, List.getD_eq_getElem _ _ (by simp [X, hp.1])]; simp [X]
    have hQl : Q.last = (Rs ⟨p.2, hp.2.1⟩).first := by
      dsimp only [Q, p]; rw [hQspec.2.2.1, List.getD_eq_getElem _ _ (by simp [X, hp.2.1])]; simp [X]
    exact T.lemma_10_3_part3 hR hCyl arcChoice hs hN hc1c Rs hRs_orth hRs_disj hH_sub hH_agree
      (fun h => hp.2.2 (congrArg Fin.val h)) hQ_path_H hQf hQl
  -- 4. Aggregate per-path agreement into `IsCoterminal`.
  have hCot : IsCoterminal Ps
      (pairs.flatMap fun p =>
        if h : p.1 < K ∧ p.2 < K then [Rs ⟨p.1, h.1⟩, Rs ⟨p.2, h.2⟩] else [])
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded c) (hN.avoids_center c))) := by
    constructor
    · ext v; simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨P, hP, hvP⟩, hvO⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
        have hk' : k < pairs.length := by rwa [hReal.1] at hk
        have hspec := (hAgree_each k hk').1
        have hmem : v ∈ (Ps.getD k ⟨[], []⟩).toSubgraph.verts ∩
            (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded c) (hN.avoids_center c))).verts :=
          ⟨by rw [List.getD_eq_getElem _ _ hk]; exact hvP, hvO⟩
        rw [hspec] at hmem
        obtain ⟨⟨R0, hR0, hvR0⟩, _⟩ := hmem
        refine ⟨⟨R0, ?_, hvR0⟩, hvO⟩
        rw [List.mem_flatMap]
        have hp := hm.1 _ (List.getElem_mem hk')
        refine ⟨pairs[k]'hk', List.getElem_mem hk', ?_⟩
        simp only [hp.1, hp.2.1, and_self, ↓reduceDIte]
        exact hR0
      · rintro ⟨⟨R0, hR0, hvR0⟩, hvO⟩
        rw [List.mem_flatMap] at hR0
        obtain ⟨p, hp_mem, hR0p⟩ := hR0
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp_mem
        have hp := hm.1 _ (List.getElem_mem hk)
        simp only [hp.1, hp.2.1, and_self, ↓reduceDIte] at hR0p
        have hspec := (hAgree_each k hk).1
        have hmem : v ∈ (unionPaths [Rs ⟨(pairs[k]'hk).1, hp.1⟩,
            Rs ⟨(pairs[k]'hk).2, hp.2.1⟩]).verts ∩
            (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded c) (hN.avoids_center c))).verts :=
          ⟨⟨R0, hR0p, hvR0⟩, hvO⟩
        rw [← hspec] at hmem
        have hkP : k < Ps.length := by rw [hReal.1]; exact hk
        refine ⟨⟨Ps[k]'hkP, List.getElem_mem hkP, ?_⟩, hvO⟩
        have := hmem.1
        rwa [List.getD_eq_getElem _ _ hkP] at this
    · ext e; simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨P, hP, heP⟩, heO⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
        have hk' : k < pairs.length := by rwa [hReal.1] at hk
        have hspec := (hAgree_each k hk').2
        have hmem : e ∈ (Ps.getD k ⟨[], []⟩).toSubgraph.edges ∩
            (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded c) (hN.avoids_center c))).edges :=
          ⟨by rw [List.getD_eq_getElem _ _ hk]; exact heP, heO⟩
        rw [hspec] at hmem
        obtain ⟨⟨R0, hR0, heR0⟩, _⟩ := hmem
        refine ⟨⟨R0, ?_, heR0⟩, heO⟩
        rw [List.mem_flatMap]
        have hp := hm.1 _ (List.getElem_mem hk')
        refine ⟨pairs[k]'hk', List.getElem_mem hk', ?_⟩
        simp only [hp.1, hp.2.1, and_self, ↓reduceDIte]
        exact hR0
      · rintro ⟨⟨R0, hR0, heR0⟩, heO⟩
        rw [List.mem_flatMap] at hR0
        obtain ⟨p, hp_mem, hR0p⟩ := hR0
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp_mem
        have hp := hm.1 _ (List.getElem_mem hk)
        simp only [hp.1, hp.2.1, and_self, ↓reduceDIte] at hR0p
        have hspec := (hAgree_each k hk).2
        have hmem : e ∈ (unionPaths [Rs ⟨(pairs[k]'hk).1, hp.1⟩,
            Rs ⟨(pairs[k]'hk).2, hp.2.1⟩]).edges ∩
            (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded c) (hN.avoids_center c))).edges :=
          ⟨⟨R0, hR0p, heR0⟩, heO⟩
        rw [← hspec] at hmem
        have hkP : k < Ps.length := by rw [hReal.1]; exact hk
        refine ⟨⟨Ps[k]'hkP, List.getElem_mem hkP, ?_⟩, heO⟩
        have := hmem.1
        rwa [List.getD_eq_getElem _ _ hkP] at this
  exact ⟨hReal, hProper, hAgree_each, hCot⟩

/-! ## 4. Crooked boundary bijections and Lemma 10.4 restriction reduction -/

/-- Convert a permutation list `π` of `0, …, r - 1` into the `r` boundary pairs `(i, r + π[i])` on
`2r` society vertex indices `0, …, 2r - 1`. -/
def permToBankPairs (r : ℕ) (π : List ℕ) : List (ℕ × ℕ) :=
  (List.range r).map fun i => (i, r + π.getD i 0)

/-- Predicate characterizing a crooked bijection list `π` on `0, …, r - 1`
(`par:crooked-fixed-banks`): `π` is a permutation of `List.range r` with
`π[0] ≠ r - 1` and `π[r - 1] ≠ 0`. -/
def IsCrookedPermList (r : ℕ) (π : List ℕ) : Prop :=
  π.Perm (List.range r) ∧ π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0

theorem isPartialMatching_permToBankPairs {r : ℕ} {π : List ℕ} (hπ : π.Perm (List.range r)) :
    IsPartialMatching (2 * r) (permToBankPairs r π) := by
  have hlen : π.length = r := hπ.length_eq.trans List.length_range
  have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  have hlt : ∀ i < r, π.getD i 0 < r := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_range.mp (hπ.subset (List.getElem_mem _))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [permToBankPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have := hlt i hi
    exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
  · have hflat : (permToBankPairs r π).flatMap (fun p => [p.1, p.2]) =
        ((List.range r).flatMap fun i => [i, r + π.getD i 0]) := by
      simp [permToBankPairs, List.flatMap_map]
    rw [hflat, List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    have hfl_len : ∀ k, ((List.range k).flatMap fun i => [i, r + π.getD i 0]).length = 2 * k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; wr_omega
    have hfl_get : ∀ k (idx : ℕ) (hidx : idx < ((List.range k).flatMap fun i => [i, r + π.getD i 0]).length),
        ((List.range k).flatMap fun i => [i, r + π.getD i 0])[idx]'hidx =
          if idx % 2 = 0 then idx / 2 else r + π.getD (idx / 2) 0 := by
      intro k
      induction k with
      | zero => intro idx hidx; simp at hidx
      | succ k ih =>
        intro idx hidx
        rw [hfl_len] at hidx
        have hsplit : (List.range (k + 1)).flatMap (fun i => [i, r + π.getD i 0]) =
            ((List.range k).flatMap fun i => [i, r + π.getD i 0]) ++ [k, r + π.getD k 0] := by
          rw [List.range_succ, List.flatMap_append]; simp
        simp only [hsplit]
        by_cases hlt' : idx < 2 * k
        · rw [List.getElem_append_left (by rw [hfl_len]; exact hlt')]
          exact ih idx (by rw [hfl_len]; exact hlt')
        · rw [List.getElem_append_right (by rw [hfl_len]; wr_omega)]
          have hsub : idx - ((List.range k).flatMap fun i => [i, r + π.getD i 0]).length = idx - 2 * k := by
            rw [hfl_len]
          simp only [hsub]
          have hcase : idx = 2 * k ∨ idx = 2 * k + 1 := by wr_omega
          rcases hcase with rfl | rfl
          · simp
          · simp [show (2 * k + 1) / 2 = k by wr_omega]
    have ha_eq := hfl_get r a ha
    have hb_eq := hfl_get r b hb
    rw [hfl_len] at ha hb
    dsimp only at hEq
    rw [ha_eq, hb_eq] at hEq
    apply Fin.ext
    dsimp only
    split_ifs at hEq with hma hmb hmb
    · wr_omega
    · wr_omega
    · wr_omega
    · have hget_eq : π.getD (a / 2) 0 = π.getD (b / 2) 0 := by wr_omega
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hget_eq
      have hdiv := (List.Nodup.getElem_inj_iff hnd).mp hget_eq
      wr_omega

/-- **Lemma 10.4 restriction reduction (Hit):**
Under the hypotheses of `TracedMap.lemma_10_4_exists`, if `Ps_J` realizes `permToBankPairs r π` for
any crooked permutation list `π` in the restricted graph `J` at `C_{6r+13}` (`idx = 6r + 12`), then
the lifted transaction `Q := ⟨Ps_J.map (liftPath origE)⟩` is a **proper crooked `r`-transaction** in
`S` between the two prescribed boundaries, coterminal with the `2r` prescribed radial paths on
`O_{6r+12}^{full}`. -/
theorem lemma_10_4_crop_hit {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {r : ℕ} (hr : 4 ≤ r) {s : ℕ} (hs : 6 * r + 13 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (Rs : Fin (2 * r) → Path)
    (hRs_orth : ∀ i : Fin (2 * r), T.IsOrthogonal arcChoice (by wr_omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (Rs i))
    (hRs_disj : ∀ i₁ i₂ : Fin (2 * r), i₁ ≠ i₂ →
      Disjoint {v | v ∈ (Rs i₁).verts} {v | v ∈ (Rs i₂).verts})
    (hRs_cyc : CyclicSublist (List.ofFn fun i : Fin (2 * r) => (Rs i).first) S.sites)
    {eMask rayEdges delV : List ℕ}
    (heMask : ∀ e < S.graph.m, eMask.getD e 0 ≠ 0 →
      e ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨6 * r + 10, by wr_omega⟩)
          (hN.avoids_center ⟨6 * r + 10, by wr_omega⟩))).edges)
    (hray : ∀ e ∈ rayEdges, ∃ i : Fin (2 * r), e ∈ (Rs i).edges)
    (hdelV : ∀ v ∈ S.sites, v ∉ List.ofFn (fun i : Fin (2 * r) => (Rs i).first) →
      delV.getD v 0 ≠ 0)
    {π : List ℕ} (hπ : IsCrookedPermList r π)
    {Ps_J : List Path}
    (hPs_J : RealizesMatching (cropGraph S.graph eMask rayEdges delV)
      (List.ofFn fun i : Fin (2 * r) => (Rs i).first) (permToBankPairs r π) Ps_J) :
    let Q : Transaction := ⟨Ps_J.map (liftPath (cropOrigE S.graph eMask rayEdges delV))⟩
    Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧ Q.paths.length = r ∧
    IsCoterminal Q.paths (List.ofFn Rs)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨6 * r + 12, by wr_omega⟩)
          (hN.avoids_center ⟨6 * r + 12, by wr_omega⟩))) := by
  have hm := isPartialMatching_permToBankPairs hπ.1
  obtain ⟨hReal, hProper, _, hCot_flat⟩ :=
    crop_test_soundness T hS hR hCyl arcChoice (by wr_omega) hN ⟨6 * r + 12, by wr_omega⟩
      (by dsimp only; wr_omega) Rs hRs_orth hRs_disj heMask hray hdelV hm hPs_J
  let X := List.ofFn fun i : Fin (2 * r) => (Rs i).first
  let Q : Transaction := ⟨Ps_J.map (liftPath (cropOrigE S.graph eMask rayEdges delV))⟩
  have hQlen : Q.paths.length = r := by
    have := hReal.1; simp [Q, permToBankPairs] at this ⊢; exact this
  -- Build the `Equiv.Perm (Fin r)` corresponding to `π`.
  have hπlen : π.length = r := hπ.1.length_eq.trans List.length_range
  have hπnd : π.Nodup := hπ.1.nodup_iff.mpr List.nodup_range
  have hπlt : ∀ i : Fin r, π.getD i.1 0 < r := fun i => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_range.mp (hπ.1.subset (List.getElem_mem _))
  let fπ : Fin r → Fin r := fun i => ⟨π.getD i.1 0, hπlt i⟩
  have hfπ_inj : Function.Injective fπ := by
    intro i j hEq
    have hv : π.getD i.1 0 = π.getD j.1 0 := congrArg Fin.val hEq
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hv
    exact Fin.ext ((List.Nodup.getElem_inj_iff hπnd).mp hv)
  let eπ : Equiv.Perm (Fin r) := Equiv.ofBijective fπ (Finite.injective_iff_bijective.mp hfπ_inj)
  let bankA : Fin r → ℕ := fun i => (Rs ⟨i.1, by wr_omega⟩).first
  let bankB : Fin r → ℕ := fun j => (Rs ⟨r + j.1, by wr_omega⟩).first
  have hX_split : List.ofFn bankA ++ List.ofFn bankB = X := by
    apply List.ext_getElem (by simp [X]; wr_omega)
    intro i hi1 hi2
    simp only [X, List.getElem_ofFn]
    by_cases hlt : i < r
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn]
      dsimp only [bankB]; congr 2; ext; simp; wr_omega
  have hQ_ends : (Q.paths.map fun p => (p.first, p.last)) = bijectionPairs bankA bankB eπ := by
    apply List.ext_getElem (by simp [hQlen, bijectionPairs])
    intro i hi1 hi2
    have hir : i < r := by simpa [hQlen] using hi1
    have hiQ : i < Q.paths.length := by wr_omega
    have hget := hReal.2.1 i (by simp [permToBankPairs, hir])
    dsimp only at hget
    simp only [List.getElem_map, bijectionPairs, List.getElem_ofFn]
    have hQi : Q.paths.getD i ⟨[], []⟩ = Q.paths[i]'hiQ := List.getD_eq_getElem _ _ hiQ
    rw [hQi] at hget
    have hpair : (permToBankPairs r π)[i]'(by simp [permToBankPairs, hir]) = (i, r + π.getD i 0) := by
      simp [permToBankPairs]
    rw [hpair] at hget
    have h1 : X.getD i 0 = bankA ⟨i, hir⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [X]; wr_omega)]; simp [X, bankA]
    have h2 : X.getD (r + π.getD i 0) 0 = bankB (eπ ⟨i, hir⟩) := by
      have hlt' : π.getD i 0 < r := hπlt ⟨i, hir⟩
      rw [List.getD_eq_getElem _ _ (by simp only [X, List.length_ofFn]; wr_omega)]
      simp only [X, List.getElem_ofFn, bankB, eπ, Equiv.ofBijective_apply, fπ]
    dsimp only [X] at h1 h2
    rw [h1] at hget; rw [h2] at hget
    exact Prod.ext hget.2.1 hget.2.2.1
  have hord_ab : CyclicSublist (List.ofFn bankA ++ List.ofFn bankB) S.sites := hX_split ▸ hRs_cyc
  have hQ_trans : Q.IsTransaction S := by
    obtain ⟨rot, hsub⟩ := hord_ab
    have hrot_len : (S.sites.rotate rot).length = S.sites.length := List.length_rotate S.sites rot
    have hsplit_ex : ∃ m ≤ S.sites.length,
        (List.ofFn bankA).Sublist ((S.sites.rotate rot).take m) ∧
        (List.ofFn bankB).Sublist ((S.sites.rotate rot).drop m) := by
      have haux : ∀ (l₁ l₂ l : List ℕ), (l₁ ++ l₂).Sublist l →
          ∃ m ≤ l.length, l₁.Sublist (l.take m) ∧ l₂.Sublist (l.drop m) := by
        intro l₁ l₂ l hs'
        induction l₁ generalizing l with
        | nil => exact ⟨0, Nat.zero_le _, List.nil_sublist _, by simpa using hs'⟩
        | cons a tl ih =>
          simp only [List.cons_append] at hs'
          induction l with
          | nil => cases hs'
          | cons x xs ihx =>
            cases hs' with
            | cons _ hsub' =>
              obtain ⟨m, hm, h1, h2⟩ := ihx hsub'
              exact ⟨m + 1, by simp; wr_omega, h1.trans (by simp), by simpa using h2⟩
            | cons_cons _ hsub' =>
              obtain ⟨m, hm, h1, h2⟩ := ih xs hsub'
              exact ⟨m + 1, by simp; wr_omega, by simpa using List.Sublist.cons_cons a h1, by simpa using h2⟩
      obtain ⟨m, hm, h1, h2⟩ := haux _ _ _ hsub
      exact ⟨m, by rwa [hrot_len] at hm, h1, h2⟩
    obtain ⟨m, hm_le, hA_take, hB_drop⟩ := hsplit_ex
    let segA : Set ℕ := {v | ∃ j < m, S.sites.getD ((rot + j) % S.sites.length) 0 = v}
    let segB : Set ℕ := {v | ∃ j < S.sites.length - m, S.sites.getD ((rot + m + j) % S.sites.length) 0 = v}
    have hsegA : IsSegment S.sites segA := ⟨rot, m, hm_le, rfl⟩
    have hsegB : IsSegment S.sites segB := ⟨rot + m, S.sites.length - m, Nat.sub_le _ _, rfl⟩
    have hdisjAB : Disjoint segA segB := by
      rw [Set.disjoint_left]
      rintro v ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, hEq⟩
      have hpos : 0 < S.sites.length := by wr_omega
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos),
        List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)] at hEq
      have hmod := (List.Nodup.getElem_inj_iff hS.2.1).mp hEq
      have hmod' : (rot % S.sites.length + j₁) % S.sites.length =
          (rot % S.sites.length + (m + j₂)) % S.sites.length := by
        rw [Nat.add_mod (rot % _), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod (rot % _), Nat.mod_mod, ← Nat.add_mod]
        simpa [Nat.add_assoc] using hmod.symm
      wr_set L := S.sites.length
      wr_set r0 := rot % L
      have hr0 : r0 < L := Nat.mod_lt rot hpos
      have hlt1 : j₁ < L := by wr_omega
      have hlt2 : m + j₂ < L := by wr_omega
      have h1 : (r0 + j₁) % L = if r0 + j₁ < L then r0 + j₁ else r0 + j₁ - L := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
      have h2 : (r0 + (m + j₂)) % L = if r0 + (m + j₂) < L then r0 + (m + j₂) else r0 + (m + j₂) - L := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
      rw [h1, h2] at hmod'
      split_ifs at hmod' <;> wr_omega
    have hmem_take_segA : ∀ v ∈ (S.sites.rotate rot).take m, v ∈ segA := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have hjm : j < m := by simp [hrot_len] at hj; wr_omega
      have hpos : 0 < S.sites.length := by wr_omega
      refine ⟨j, hjm, ?_⟩
      rw [List.getElem_take, List.getElem_rotate, List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
      congr 2; wr_omega
    have hmem_drop_segB : ∀ v ∈ (S.sites.rotate rot).drop m, v ∈ segB := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have hjm : j < S.sites.length - m := by simp [hrot_len] at hj; wr_omega
      have hpos : 0 < S.sites.length := by wr_omega
      refine ⟨j, hjm, ?_⟩
      rw [List.getElem_drop, List.getElem_rotate, List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
      congr 2; wr_omega
    refine ⟨?_, ?_, segA, segB, hsegA, hsegB, hdisjAB, ?_⟩
    · intro P hP
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
      have hk' : k < (permToBankPairs r π).length := by simp [permToBankPairs]; wr_omega
      have hget := hReal.2.1 k hk'
      have hpr := hProper k hk'
      rw [List.getD_eq_getElem _ _ hk] at hget hpr
      exact ⟨hget.1, hpr⟩
    · intro i j hij v hvi hvj
      have hi' : i.1 < (permToBankPairs r π).length := by simp [permToBankPairs]; have := i.2; wr_omega
      have hj' : j.1 < (permToBankPairs r π).length := by simp [permToBankPairs]; have := j.2; wr_omega
      have hdisj := hReal.2.2 i.1 hi' j.1 hj' (Fin.val_ne_of_ne hij)
      rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at hdisj
      exact Set.disjoint_left.mp hdisj hvi hvj
    · intro P hP
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
      have hkr : k < r := by wr_omega
      have heq : (Q.paths[k]'hk).first = bankA ⟨k, hkr⟩ ∧
          (Q.paths[k]'hk).last = bankB (eπ ⟨k, hkr⟩) := by
        have h1 := congrArg (fun l => l.getD k (0, 0)) hQ_ends
        rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map,
          List.getD_eq_getElem _ _ (by simp [bijectionPairs, hkr])] at h1
        simp only [bijectionPairs, List.getElem_ofFn] at h1
        exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
      left
      refine ⟨hmem_take_segA _ (hA_take.subset (List.mem_ofFn.mpr ⟨⟨k, hkr⟩, heq.1.symm⟩)),
        hmem_drop_segB _ (hB_drop.subset (List.mem_ofFn.mpr ⟨eπ ⟨k, hkr⟩, heq.2.symm⟩))⟩
  have hQ_crooked : Q.IsCrooked S.sites := by
    have hperm_eq : (Q.paths.map fun P => s(P.first, P.last)) =
        ((bijectionPairs bankA bankB eπ).map fun p => s(p.1, p.2)) := by
      rw [← hQ_ends]
      exact (@List.map_map _ _ _ (fun p : ℕ × ℕ => s(p.1, p.2)) (fun p : Path => (p.first, p.last)) Q.paths).symm
    rw [Transaction.isCrooked_bijection_iff (by wr_omega : 2 ≤ r) hS.2.1 bankA bankB hord_ab eπ Q
      (hperm_eq ▸ List.Perm.refl _)]
    refine ⟨?_, ?_⟩
    · intro hEq
      have hv : π.getD 0 0 = r - 1 := congrArg Fin.val hEq
      exact hπ.2.1 hv
    · intro hEq
      have hv : π.getD (r - 1) 0 = 0 := congrArg Fin.val hEq
      exact hπ.2.2 hv
  -- Show `unionPaths (flatMap ...) = unionPaths (List.ofFn Rs)` since `π` is a bijection on `Fin r`!
  have hCot_eq : unionPaths
      ((permToBankPairs r π).flatMap fun p =>
        if h : p.1 < 2 * r ∧ p.2 < 2 * r then [Rs ⟨p.1, h.1⟩, Rs ⟨p.2, h.2⟩] else []) =
      unionPaths (List.ofFn Rs) := by
    have hmem_iff : ∀ P : Path,
        P ∈ ((permToBankPairs r π).flatMap fun p =>
          if h : p.1 < 2 * r ∧ p.2 < 2 * r then [Rs ⟨p.1, h.1⟩, Rs ⟨p.2, h.2⟩] else []) ↔
        P ∈ List.ofFn Rs := by
      intro P
      simp only [List.mem_flatMap, List.mem_ofFn]
      constructor
      · rintro ⟨p, hp, hP⟩
        have hltp := hm.1 p hp
        simp only [hltp.1, hltp.2.1, and_self, ↓reduceDIte, List.mem_cons,
          List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl
        · exact ⟨⟨p.1, hltp.1⟩, rfl⟩
        · exact ⟨⟨p.2, hltp.2.1⟩, rfl⟩
      · rintro ⟨⟨idx, hidx⟩, rfl⟩
        by_cases hlt : idx < r
        · refine ⟨(idx, r + π.getD idx 0), ?_, ?_⟩
          · simp only [permToBankPairs, List.mem_map, List.mem_range]; exact ⟨idx, hlt, rfl⟩
          · have hlt2 : π.getD idx 0 < r := hπlt ⟨idx, hlt⟩
            have hcond : idx < 2 * r ∧ r + π.getD idx 0 < 2 * r := ⟨by wr_omega, by wr_omega⟩
            simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, List.mem_cons, true_or]
        · have hj_mem : idx - r ∈ π := hπ.1.symm.subset (List.mem_range.mpr (by wr_omega))
          obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hj_mem
          have hir : i < r := by wr_omega
          have hget : π.getD i 0 = idx - r := by rw [List.getD_eq_getElem _ _ hi]; exact hi_eq
          refine ⟨(i, r + π.getD i 0), ?_, ?_⟩
          · simp only [permToBankPairs, List.mem_map, List.mem_range]; exact ⟨i, hir, rfl⟩
          · have hcond : i < 2 * r ∧ r + π.getD i 0 < 2 * r := ⟨by wr_omega, by wr_omega⟩
            have heq_idx : (⟨r + π.getD i 0, hcond.2⟩ : Fin (2 * r)) = ⟨idx, hidx⟩ :=
              Fin.ext (by dsimp only; wr_omega)
            simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, List.mem_cons,
              List.not_mem_nil, or_false]
            right; exact congrArg Rs heq_idx.symm
    unfold unionPaths
    congr 1
    · ext x; constructor
      · rintro ⟨P, hP, hx⟩; exact ⟨P, (hmem_iff P).mp hP, hx⟩
      · rintro ⟨P, hP, hx⟩; exact ⟨P, (hmem_iff P).mpr hP, hx⟩
    · ext x; constructor
      · rintro ⟨P, hP, hx⟩; exact ⟨P, (hmem_iff P).mp hP, hx⟩
      · rintro ⟨P, hP, hx⟩; exact ⟨P, (hmem_iff P).mpr hP, hx⟩
  have hCot : IsCoterminal Q.paths (List.ofFn Rs)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨6 * r + 12, by wr_omega⟩)
          (hN.avoids_center ⟨6 * r + 12, by wr_omega⟩))) := by
    constructor
    · rw [← hCot_eq]; exact hCot_flat.1
    · rw [← hCot_eq]; exact hCot_flat.2
  exact ⟨hQ_trans, hQ_crooked, hQlen, hCot⟩

/-- **Lemma 10.4 restriction reduction (Miss):**
Under the hypotheses of `TracedMap.lemma_10_4_exists`, if no crooked boundary row
`matchingConcreteRow (2 * r) (permToBankPairs r π)` (with `IsCrookedPermList r π`) has a
`RowModel` in the restricted graph `J` at `C_{6r+13}` (`I_{6r+10}` + the `2r` prescribed radial
paths), then **the whole society `S` has no proper crooked transaction of order at least `r`**. -/
theorem lemma_10_4_crop_miss {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {r : ℕ} (hr : 4 ≤ r) {s : ℕ} (hs : 6 * r + 13 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin (4 * r) → Path)
    (hP_orth : ∀ c : Fin (4 * r), T.IsOrthogonal arcChoice (by wr_omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin (4 * r), c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    (sel : Fin (2 * r) → Fin (4 * r))
    (hsel_cyc : CyclicSublist (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first) S.sites)
    {eMask rayEdges delV : List ℕ}
    (heMask : ∀ e < S.graph.m,
      e ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨6 * r + 10, by wr_omega⟩)
          (hN.avoids_center ⟨6 * r + 10, by wr_omega⟩))).edges →
      eMask.getD e 0 ≠ 0)
    (hray : ∀ i : Fin (2 * r), ∀ e ∈ (P (sel i)).edges, e ∈ rayEdges)
    (hdelV : ∀ v < S.graph.n, delV.getD v 0 ≠ 0 →
      v ∈ S.sites ∧ v ∉ List.ofFn (fun i : Fin (2 * r) => (P (sel i)).first))
    (hmiss : ∀ (π : List ℕ) (hπ : IsCrookedPermList r π)
      (hX_nd : (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first).Nodup),
      ¬ ((matchingConcreteRow (2 * r) (permToBankPairs r π)).toRow
          (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first) hX_nd
          (by simpa using matchingConcreteRow_isValid (isPartialMatching_permToBankPairs hπ.1))).HasModel
        (cropGraph S.graph eMask rayEdges delV)) :
    ∀ Q₀ : Transaction, Q₀.IsTransaction S → Q₀.IsCrooked S.sites → ¬ r ≤ Q₀.paths.length := by
  intro Q₀ hQ₀ hC₀ hord₀
  obtain ⟨Q, π, hQ, _, hQlen, hπ0, hπr, hQends, _, hQcot_all⟩ :=
    T.lemma_10_4_exists hS hR hCyl arcChoice hr hs hN P hP_orth hP_disj sel hsel_cyc hQ₀ hC₀ hord₀
  have hQcot10 := (hQcot_all ⟨6 * r + 10, by wr_omega⟩ (by dsimp only; wr_omega)).1
  let X := List.ofFn fun i : Fin (2 * r) => (P (sel i)).first
  have hX_nd : X.Nodup := by
    obtain ⟨rot, hsub⟩ := hsel_cyc
    exact (List.nodup_rotate.mpr hS.2.1).sublist hsub
  let πL : List ℕ := List.ofFn fun i : Fin r => (π i).1
  have hπL_perm : πL.Perm (List.range r) := by
    have hnd : πL.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      have hi' : i < r := by simpa [πL] using hi
      have hj' : j < r := by simpa [πL] using hj
      simp only [πL, List.getElem_ofFn] at hEq
      have := π.injective (Fin.ext hEq)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro x
    simp only [πL, List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact (π i).2
    · intro hx; exact ⟨π.symm ⟨x, hx⟩, by simp⟩
  have hπL_cr : IsCrookedPermList r πL := by
    refine ⟨hπL_perm, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [πL]; wr_omega)]
      simp only [πL, List.getElem_ofFn]
      intro hEq; exact hπ0 (Fin.ext hEq)
    · rw [List.getD_eq_getElem _ _ (by simp [πL]; wr_omega)]
      simp only [πL, List.getElem_ofFn]
      intro hEq; exact hπr (Fin.ext hEq)
  have hm := isPartialMatching_permToBankPairs hπL_perm
  -- Show `Q.paths` realizes `permToBankPairs r πL` on `X` in `S.graph`.
  have hReal_S : RealizesMatching S.graph X (permToBankPairs r πL) Q.paths := by
    refine ⟨by simp [hQlen, permToBankPairs], ?_, ?_⟩
    · intro k hk
      have hkr : k < r := by simpa [permToBankPairs] using hk
      have hkQ : k < Q.paths.length := by wr_omega
      have hQk_mem : Q.paths.getD k ⟨[], []⟩ ∈ Q.paths := by
        rw [List.getD_eq_getElem _ _ hkQ]; exact List.getElem_mem hkQ
      have hQk_spec := hQ.1 _ hQk_mem
      have h1 := congrArg (fun l => l.getD k (0, 0)) hQends
      rw [List.getD_eq_getElem _ _ (by simp [hkQ]), List.getElem_map,
        List.getD_eq_getElem _ _ (by simp [bijectionPairs, hkr])] at h1
      simp only [bijectionPairs, List.getElem_ofFn] at h1
      have hpair : (permToBankPairs r πL)[k]'hk = (k, r + (π ⟨k, hkr⟩).1) := by
        simp only [permToBankPairs, List.getElem_map, List.getElem_range]
        congr 2
        rw [List.getD_eq_getElem _ _ (by simp [πL, hkr])]; simp [πL]
      rw [hpair]
      have hXf : X.getD k 0 = (P (sel ⟨k, by wr_omega⟩)).first := by
        rw [List.getD_eq_getElem _ _ (by simp [X]; wr_omega)]; simp [X]
      have hXl : X.getD (r + (π ⟨k, hkr⟩).1) 0 = (P (sel ⟨r + (π ⟨k, hkr⟩).1, by wr_omega⟩)).first := by
        rw [List.getD_eq_getElem _ _ (by simp [X]; wr_omega)]; simp [X]
      refine ⟨hQk_spec.1, ?_, ?_, fun w hw hwX => hQk_spec.2 w hw (by
        obtain ⟨rot, hsub⟩ := hsel_cyc
        exact (List.mem_rotate.mp (hsub.subset hwX)))⟩
      · rw [List.getD_eq_getElem _ _ hkQ, hXf]; exact congrArg Prod.fst h1
      · rw [List.getD_eq_getElem _ _ hkQ, hXl]; exact congrArg Prod.snd h1
    · intro k₁ hk₁ k₂ hk₂ hne
      have hk1 : k₁ < Q.paths.length := by simp [permToBankPairs] at hk₁; wr_omega
      have hk2 : k₂ < Q.paths.length := by simp [permToBankPairs] at hk₂; wr_omega
      rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2, Set.disjoint_left]
      intro v hv1 hv2
      exact hQ.2.1 ⟨k₁, hk1⟩ ⟨k₂, hk2⟩ (fun h => hne (congrArg Fin.val h)) v hv1 hv2
  -- Apply `crop_test_completeness` at `c = 6r + 12` (`c - 2 = 6r + 10`)!
  obtain ⟨Ps_J, hPs_J⟩ :=
    crop_test_completeness T hR hCyl arcChoice hN ⟨6 * r + 12, by wr_omega⟩ (by dsimp only; wr_omega)
      heMask hdelV (by simpa [X] using hm) hReal_S
      (fun k hk v hv => by
        have hkQ : k < Q.paths.length := by simp [permToBankPairs] at hk; wr_omega
        rw [List.getD_eq_getElem _ _ hkQ] at hv
        exact (hQ.1 _ (List.getElem_mem hkQ)).2 v hv)
      (fun k hk e he heO => by
        have hkQ : k < Q.paths.length := by simp [permToBankPairs] at hk; wr_omega
        have hmem : e ∈ (unionPaths Q.paths).edges ∩
            (T.outerSubgraph arcChoice
              (T.fullTrace hR (hN.grounded ⟨6 * r + 10, by wr_omega⟩)
                (hN.avoids_center ⟨6 * r + 10, by wr_omega⟩))).edges :=
          ⟨⟨Q.paths.getD k ⟨[], []⟩, by rw [List.getD_eq_getElem _ _ hkQ]; exact List.getElem_mem hkQ, he⟩, heO⟩
        rw [hQcot10.2] at hmem
        obtain ⟨⟨R0, hR0, heR0⟩, _⟩ := hmem
        rw [List.mem_ofFn] at hR0
        obtain ⟨i, rfl⟩ := hR0
        exact hray i e heR0)
  have hX_lt : ∀ v ∈ X, v < (cropGraph S.graph eMask rayEdges delV).n := fun v hv => by
    obtain ⟨rot, hsub⟩ := hsel_cyc
    exact hS.2.2 v (List.mem_rotate.mp (hsub.subset hv))
  have hmod := realizesMatching_to_rowModel hX_nd hX_lt (by simpa [X] using hm) hPs_J
  exact hmiss πL hπL_cr hX_nd (by simpa [X] using hmod)

end MinorDecomp
