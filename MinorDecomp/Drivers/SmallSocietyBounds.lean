module

public import MinorDecomp.Statement.Society
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Bounds for transaction search

Count the vertices used by the paths of a transaction. This bounds its
encoding length. A prefix of the paths remains a transaction, which lets
the depth test search for one order.
-/

public section

namespace MinorDecomp

private theorem pathWords_le {G : Graph} {V E : Set ℕ} {ps : List Path}
    (hp : ∀ P ∈ ps, P.IsPathIn G V E) :
    (ps.flatMap Path.encode).length ≤ 4 * (ps.flatMap Path.verts).length := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    have hlen := (hp P (by simp)).2.2.1
    have htail := ih (fun Q hQ => hp Q (List.mem_cons_of_mem _ hQ))
    simp only [List.flatMap_cons, List.length_append, Path.encode, encList, List.length_cons]
    omega

/-- Once each path is simple, distinctness of the concatenated vertex list
is exactly the pairwise disjointness clause of a transaction. -/
theorem Transaction.nodup_flatMap_verts_iff {T : Transaction}
    (hpaths : ∀ P ∈ T.paths, P.verts.Nodup) :
    (T.paths.flatMap Path.verts).Nodup ↔
      ∀ i j : Fin T.paths.length, i ≠ j → ∀ v ∈ T.paths[i].verts, v ∉ T.paths[j].verts := by
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨_, hdisj⟩ i j hne v hvi hvj
    have hPairs := List.pairwise_iff_getElem.mp hdisj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hPairs i.val j.val i.isLt j.isLt hlt hvi hvj
    · exact hPairs j.val i.val j.isLt i.isLt hgt hvj hvi
  · intro hd
    refine ⟨hpaths, List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_⟩
    exact fun v hv => hd ⟨i, hi⟩ ⟨j, hj⟩ (fun he => hij.ne (congrArg Fin.val he)) v hv

/-- A transaction supported on vertices below `n` uses at most `4n + 2` words with its tag. -/
theorem Transaction.tagged_encode_length_le {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    {T : Transaction} {n : ℕ} (ht : T.IsTransactionIn G V E Ω)
    (hV : ∀ v ∈ V, v < n) : (0 :: T.encode).length ≤ 4 * n + 2 := by
  have hp : ∀ P ∈ T.paths, P.IsPathIn G V E := fun P hP => (ht.1 P hP).1
  have hnd :=
    (T.nodup_flatMap_verts_iff (fun P hP => (hp P hP).2.1)).mpr ht.2.1
  have hsub : (T.paths.flatMap Path.verts).toFinset ⊆ Finset.range n := by
    intro v hv
    obtain ⟨P, hP, hvP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (hV v ((hp P hP).2.2.2.1 v hvP))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
  have hlen := pathWords_le hp
  simp only [Transaction.encode, List.length_cons]
  omega

/-- Keeping the first `k` paths preserves the transaction and its two segments. -/
theorem Transaction.isTransactionIn_take {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    {T : Transaction} (ht : T.IsTransactionIn G V E Ω) (k : ℕ) :
    (Transaction.mk (T.paths.take k)).IsTransactionIn G V E Ω := by
  refine ⟨fun P hP => ht.1 P (List.mem_of_mem_take hP), ?_, ?_⟩
  · intro i j hij
    have hi : i.val < T.paths.length := lt_of_lt_of_le i.isLt (by simp [List.length_take])
    have hj : j.val < T.paths.length := lt_of_lt_of_le j.isLt (by simp [List.length_take])
    have hne : (⟨i.val, hi⟩ : Fin T.paths.length) ≠ ⟨j.val, hj⟩ :=
      fun h => hij (Fin.ext (congrArg (Fin.val : Fin T.paths.length → ℕ) h))
    simpa only [Fin.getElem_fin, List.getElem_take] using ht.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
  · obtain ⟨A, B, hA, hB, hd, hends⟩ := ht.2.2
    exact ⟨A, B, hA, hB, hd, fun P hP => hends P (List.mem_of_mem_take hP)⟩

/-- A segment start can be chosen from the society vertex indices, or as zero for an empty society
vertex list. -/
theorem isSegment_iff_bounded_start (Ω : List ℕ) (A : Set ℕ) :
    IsSegment Ω A ↔
      ∃ i len, i < max 1 Ω.length ∧ len ≤ Ω.length ∧
        A = {v | ∃ j < len, Ω.getD ((i + j) % Ω.length) 0 = v} := by
  constructor
  · rintro ⟨i, len, hlen, hA⟩
    by_cases he : Ω.length = 0
    · have hz : len = 0 := by omega
      exact ⟨0, len, by simp, hlen, by simpa [hz] using hA⟩
    · have hn : 0 < Ω.length := Nat.pos_of_ne_zero he
      refine ⟨i % Ω.length, len, lt_of_lt_of_le (Nat.mod_lt _ hn) (le_max_right _ _),
        hlen, ?_⟩
      simpa only [Nat.mod_add_mod] using hA
  · rintro ⟨i, len, _, hlen, hA⟩
    exact ⟨i, len, hlen, hA⟩

private theorem path_encode_words_le {G : Graph} {V E : Set ℕ} {P : Path}
    (hp : P.IsPathIn G V E) (hV : ∀ v ∈ V, v < G.n) {word : ℕ}
    (hw : word ∈ P.encode) : word ≤ G.n + G.m := by
  obtain ⟨_, hnd, hshape, hverts, hedges⟩ := hp
  have hvlen : P.verts.length ≤ G.n := by
    have hs : P.verts.toFinset ⊆ Finset.range G.n :=
      fun v hv => Finset.mem_range.mpr (hV v (hverts v (List.mem_toFinset.mp hv)))
    have hcard := Finset.card_le_card hs
    rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
  simp only [Path.encode, encList, List.mem_append, List.mem_cons] at hw
  rcases hw with (rfl | hv) | (rfl | he)
  · omega
  · have := hV word (hverts word hv)
    omega
  · omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have h := (hedges ⟨i, hi⟩).choose
    change P.edges[i] < G.m at h
    omega

/-- Every word of a tagged transaction is bounded by its graph size plus the
bound on its encoding length. This gives a finite alphabet for depth testing. -/
theorem Transaction.tagged_encode_words_le {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    {T : Transaction} (ht : T.IsTransactionIn G V E Ω) (hV : ∀ v ∈ V, v < G.n)
    {word : ℕ} (hw : word ∈ 0 :: T.encode) : word ≤ 4 * G.n + G.m + 2 := by
  have hlen := T.tagged_encode_length_le ht hV
  have hcount : T.paths.length ≤ (T.paths.flatMap Path.encode).length := by
    have hpos : ∀ P ∈ T.paths, 1 ≤ P.encode.length := by
      intro P _
      simp [Path.encode, encList]
    generalize T.paths = paths at *
    clear ht hlen hw
    induction paths with
    | nil => simp
    | cons P ps ih =>
      have h1 := hpos P (by simp)
      have h2 := ih (fun Q hQ => hpos Q (List.mem_cons_of_mem _ hQ))
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  simp only [Transaction.encode, List.mem_cons] at hw
  rcases hw with rfl | rfl | hmem
  · omega
  · simp only [Transaction.encode, List.length_cons] at hlen
    omega
  · obtain ⟨P, hP, hw⟩ := List.mem_flatMap.mp hmem
    have := path_encode_words_le (ht.1 P hP).1 hV hw
    omega

end MinorDecomp
