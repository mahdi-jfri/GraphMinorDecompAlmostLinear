module

public import MinorDecomp.Drivers.DecomposeMain
public import MinorDecomp.Drivers.WidthModule
public import MinorDecomp.Bridge.Wagner
public import MinorDecomp.Rim.PlanarOps
import WordRAM.Entry
import MinorDecomp.Wram.FastArithHook

/-!
# Existence and elementary size bounds for small decomposition inputs

This file provides three building blocks for `SmallDecompositionContract`:
1. `planar_iff_no_k5_k33`: Wagner's theorem in both directions, reducing `H.EmbedsIn 2 True`
   for simple `H` to excluding `K_5` and `K_{3,3}` minors.
2. `trivialDecomp` and `trivialDecomp_valid`: the single-bag decomposition of `G` with bag
   `Finset.range G.n`, valid whenever `¬ H.HasMinor G` and `G.n ≤ β`, with encoding length `G.n + 6`.
3. `exists_dedup_minorModel` and `hasMinor_iff_exists_dedupTaggedMinor`: every `H`-minor model in
   `G` can be deduplicated to a tagged encoding `0 :: M.encode` of length at most
   `2 * (H.size + G.size) + 3` with every word below `H.size + G.size + 2`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Wagner's characterization of planarity -/

/-- A finite simple graph embeds in the sphere iff it has neither a `K_5`-minor nor a
`K_{3,3}`-minor (`wagnerStatement`, `not_k5_minor_of_planar`, `not_k33_minor_of_planar`). -/
theorem planar_iff_no_k5_k33 {H : Graph} (hH : H.IsSimple) :
    H.EmbedsIn 2 True ↔
      ¬ (completeGraph 5).HasMinor H ∧ ¬ (completeBipartite 3 3).HasMinor H :=
  ⟨fun h => ⟨not_k5_minor_of_planar hH.1 h, not_k33_minor_of_planar hH.1 h⟩,
   fun ⟨h5, h33⟩ => wagnerStatement H hH h5 h33⟩

/-! ## Trivial one-bag decomposition -/

/-- The one-bag tree decomposition putting all vertices `0, …, G.n - 1` into a single bag with no
almost embedding (`embeddings = [none]`). -/
def trivialDecomp (G : Graph) : Decomposition :=
  ⟨⟨[List.range G.n], []⟩, [none]⟩

theorem trivialDecomp_tagged_encode (G : Graph) :
    1 :: (trivialDecomp G).encode = [1, 1, G.n] ++ List.range G.n ++ [0, 1, 0] := by
  simp [trivialDecomp, Decomposition.encode, TreeDecomp.encode, encLists, encList, encPairs]

theorem trivialDecomp_tagged_encode_length (G : Graph) :
    (1 :: (trivialDecomp G).encode).length = G.n + 6 := by
  rw [trivialDecomp_tagged_encode]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_range]
  wr_omega

/-- Whenever `G` has no `H`-minor and `G.n ≤ β`, `trivialDecomp G` is a valid decomposition answer
for `(H, G, β)`. -/
theorem trivialDecomp_valid {H G : Graph} {β : ℕ}
    (hG : G.IsSimple) (hno : ¬ H.HasMinor G) (hβ : G.n ≤ β) :
    IsDecompositionAnswer H G β (1 :: (trivialDecomp G).encode) := by
  refine Or.inr ⟨hno, trivialDecomp G, ?_, rfl⟩
  have htree : (trivialDecomp G).td.tree.IsTree := by
    have : Nonempty (Fin (trivialDecomp G).td.k) := ⟨⟨0, by change 0 < 1; wr_omega⟩⟩
    refine ⟨⟨fun u v => ?_⟩, ?_⟩
    · have huv : u = v := Fin.ext (by
        have hu := u.isLt; have hv := v.isLt
        change u.val < 1 at hu; change v.val < 1 at hv; wr_omega)
      subst huv
      exact SimpleGraph.Reachable.refl _
    · intro u p
      cases p with
      | nil => exact fun h => h.ne_nil rfl
      | cons h _ =>
        obtain ⟨_, _, he, _⟩ := h
        exact (List.not_mem_nil he).elim
  have hbag0 : (trivialDecomp G).td.bag 0 = Finset.range G.n := by
    simp [trivialDecomp, TreeDecomp.bag, List.toFinset_range]
  refine ⟨⟨fun _ h => (List.not_mem_nil h).elim, by simp [trivialDecomp],
    htree, fun _ => rfl, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩
  · intro t v hv
    have ht : t.val = 0 := Nat.lt_one_iff.mp t.isLt
    rw [ht, hbag0] at hv
    exact Finset.mem_range.mp hv
  · intro v hv
    exact ⟨⟨0, by change 0 < 1; wr_omega⟩, by rw [hbag0]; exact Finset.mem_range.mpr hv⟩
  · intro e he
    have hval := hG.1 e he
    exact ⟨⟨0, by change 0 < 1; wr_omega⟩, by rw [hbag0]; exact Finset.mem_range.mpr hval.1,
      by rw [hbag0]; exact Finset.mem_range.mpr hval.2⟩
  · intro v hv
    have : Nonempty {t : Fin (trivialDecomp G).td.k | v ∈ (trivialDecomp G).td.bag t} :=
      ⟨⟨⟨0, by change 0 < 1; wr_omega⟩,
        by change v ∈ (trivialDecomp G).td.bag 0; rw [hbag0]; exact Finset.mem_range.mpr hv⟩⟩
    refine ⟨fun u w => ?_⟩
    have huw : u = w := Subtype.ext (Fin.ext (by
      have hu := u.1.isLt; have hw := w.1.isLt
      change u.1.val < 1 at hu; change w.1.val < 1 at hw; wr_omega))
    subst huw
    exact SimpleGraph.Reachable.refl _
  · intro s t hadj
    obtain ⟨_, _, he, _⟩ := hadj
    exact (List.not_mem_nil he).elim
  · intro t
    have ht : t.val = 0 := Nat.lt_one_iff.mp t.isLt
    rw [ht]
    simp only [trivialDecomp, List.getD_cons_zero]
    change ((trivialDecomp G).td.bag 0).card ≤ β
    rw [hbag0, Finset.card_range]
    exact hβ

/-! ## Deduplicated minor models and size bounds -/

/-- A minor model whose branch lists have no duplicate vertices. -/
def IsDedupMinorModel (H G : Graph) (M : MinorModel) : Prop :=
  M.IsModel H G ∧ ∀ b ∈ M.branch, b.Nodup

/-- `ws` is the tagged encoding `0 :: M.encode` of a duplicate-free `H`-minor model in `G`. -/
def IsDedupTaggedMinor (H G : Graph) (ws : List ℕ) : Prop :=
  ∃ M : MinorModel, IsDedupMinorModel H G M ∧ ws = 0 :: M.encode

/-- Upper bound on the length of a deduplicated tagged `H`-minor model in `G`. -/
def minorWordBound (hSize gSize : ℕ) : ℕ :=
  2 * (hSize + gSize) + 3

/-- Strict upper bound on every word of a deduplicated tagged `H`-minor model in `G`. -/
def minorDigitBase (hSize gSize : ℕ) : ℕ :=
  hSize + gSize + 2

/-- If `G` has an `H`-minor model, then `H.n ≤ G.n`. -/
theorem hasMinor_le_n {H G : Graph} (hHas : H.HasMinor G) : H.n ≤ G.n := by
  obtain ⟨M, _, _, hlt, hconn, hdisj, _⟩ := hHas
  have hf : ∀ x : Fin H.n, ∃ v, v ∈ M.branchSet x.1 := fun x => by
    obtain ⟨⟨v, hv⟩⟩ := (hconn x.1 x.2).nonempty
    exact ⟨v, hv⟩
  choose f hf using hf
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hd := hdisj x.1 x.2 y.1 y.2 (fun h => hne (Fin.ext h))
    exact Set.disjoint_left.mp hd (hf x) (hxy ▸ hf y)
  have hsub : Finset.univ.image f ⊆ Finset.range G.n := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (hlt x.1 x.2 (f x) (hf x))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, Finset.card_range] at hcard
  exact hcard

/-- Every `H`-minor model in `G` deduplicates to a tagged encoding of length at most
`minorWordBound H.size G.size` with all words strictly below `minorDigitBase H.size G.size`. -/
theorem exists_dedup_minorModel {H G : Graph} (hHas : H.HasMinor G) :
    ∃ ws : List ℕ, IsDedupTaggedMinor H G ws ∧
      ws.length ≤ minorWordBound H.size G.size ∧
      ∀ x ∈ ws, x < minorDigitBase H.size G.size := by
  obtain ⟨M, hblen, helen, hlt, hconn, hdisj, hedge⟩ := hHas
  let M' : MinorModel := ⟨M.branch.map List.dedup, M.edge⟩
  have hmem_set : ∀ x, M'.branchSet x = M.branchSet x := by
    intro x
    ext v
    simp only [MinorModel.branchSet, M', Set.mem_ofPred_eq]
    rcases Nat.lt_or_ge x M.branch.length with hx | hx
    · have hx' : x < (M.branch.map List.dedup).length := by simpa using hx
      rw [List.getD_eq_getElem _ _ hx', List.getD_eq_getElem _ _ hx, List.getElem_map,
        List.mem_dedup]
    · have hx' : (M.branch.map List.dedup).length ≤ x := by simpa using hx
      rw [List.getD_eq_default _ _ hx', List.getD_eq_default _ _ hx]
  have hM'_model : M'.IsModel H G := by
    refine ⟨by simpa [M'] using hblen, helen, ?_, ?_, ?_, ?_⟩
    · intro x hx v hv; rw [hmem_set] at hv; exact hlt x hx v hv
    · intro x hx; rw [hmem_set]; exact hconn x hx
    · intro x hx y hy hxy; rw [hmem_set, hmem_set]; exact hdisj x hx y hy hxy
    · intro j
      obtain ⟨he, a, ha, b, hb, hj⟩ := hedge j
      exact ⟨he, a, (hmem_set _).symm ▸ ha, b, (hmem_set _).symm ▸ hb, hj⟩
  have hM'_nd : ∀ b ∈ M'.branch, b.Nodup := by
    intro b hb
    obtain ⟨b0, -, rfl⟩ := List.mem_map.mp hb
    exact List.nodup_dedup b0
  have hflat_nd : M'.branch.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨hM'_nd, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.disjoint_iff_ne]
    intro u hu v hv huv
    subst huv
    have hi' : i < H.n := by simpa [M', hblen] using hi
    have hj' : j < H.n := by simpa [M', hblen] using hj
    have hd := hM'_model.2.2.2.2.1 i hi' j hj' (Nat.ne_of_lt hij)
    have hu' : u ∈ M'.branchSet i := by
      simp only [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hi]
      exact hu
    have hv' : u ∈ M'.branchSet j := by
      simp only [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hj]
      exact hv
    exact Set.disjoint_left.mp hd hu' hv'
  have hflat_sub : M'.branch.flatten.toFinset ⊆ Finset.range G.n := by
    intro v hv
    have hv' := List.mem_toFinset.mp hv
    obtain ⟨b, hb, hvb⟩ := List.mem_flatten.mp hv'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hi' : i < H.n := by simpa [M', hblen] using hi
    have hvs : v ∈ M'.branchSet i := by
      simp only [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hi]
      exact hvb
    exact Finset.mem_range.mpr (hM'_model.2.2.1 i hi' v hvs)
  have hsum_le : (M'.branch.map List.length).sum ≤ G.n := by
    have hc := Finset.card_le_card hflat_sub
    rw [List.toFinset_card_of_nodup hflat_nd, Finset.card_range, List.length_flatten] at hc
    exact hc
  have hlen_enc : (0 :: M'.encode).length ≤ minorWordBound H.size G.size := by
    have hfl : (M'.branch.flatMap encList).length = M'.branch.length + (M'.branch.map List.length).sum := by
      induction M'.branch with
      | nil => simp
      | cons b bs ih =>
        simp only [List.flatMap_cons, List.length_append, encList, List.length_cons,
          List.map_cons, List.sum_cons]
        wr_omega
    simp only [MinorModel.encode, encLists, encList, List.length_cons, List.length_append, hfl,
      hM'_model.1, hM'_model.2.1]
    unfold minorWordBound Graph.size
    wr_omega
  have hwords : ∀ x ∈ 0 :: M'.encode, x < minorDigitBase H.size G.size := by
    intro x hx
    unfold minorDigitBase Graph.size
    simp only [MinorModel.encode, encLists, encList, List.mem_cons, List.mem_append,
      List.mem_flatMap] at hx
    rcases hx with rfl | (rfl | ⟨b, hb, rfl | hxb⟩) | rfl | hx_e
    · wr_omega
    · rw [hM'_model.1]; wr_omega
    · have hbl : b.length ≤ (M'.branch.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hb)
      wr_omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hi' : i < H.n := by simpa [M', hblen] using hi
      have hvs : x ∈ M'.branchSet i := by
        simp only [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hi]
        exact hxb
      have hxlt := hM'_model.2.2.1 i hi' x hvs
      wr_omega
    · rw [hM'_model.2.1]; wr_omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx_e
      have hj' : j < H.m := by simpa [hM'_model.2.1] using hj
      obtain ⟨he, _⟩ := hM'_model.2.2.2.2.2 ⟨j, hj'⟩
      rw [List.getD_eq_getElem _ _ hj] at he
      wr_omega
  exact ⟨0 :: M'.encode, ⟨M', ⟨hM'_model, hM'_nd⟩, rfl⟩, hlen_enc, hwords⟩

/-- Existence of an `H`-minor in `G` is equivalent to existence of a bounded deduplicated tagged
encoding. -/
theorem hasMinor_iff_exists_dedupTaggedMinor {H G : Graph} :
    H.HasMinor G ↔
      ∃ ws : List ℕ, IsDedupTaggedMinor H G ws ∧
        ws.length ≤ minorWordBound H.size G.size ∧
        ∀ x ∈ ws, x < minorDigitBase H.size G.size :=
  ⟨exists_dedup_minorModel, fun ⟨_, ⟨M, hM, _⟩, _, _⟩ => ⟨M, hM.1⟩⟩

end MinorDecomp
