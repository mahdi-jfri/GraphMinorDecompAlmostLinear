module

public import MinorDecomp.Crooked.GridAug
import MinorDecomp.Wram.FastArithHook

/-!
# Arm trimming, segment decomposition, and cap laminarity (Lemma 12.1)

This file formalizes the first half of "Restrict the returned paths" in **Lemma 12.1**
(`lem:r5s-selector`, Section 12) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

Given a hit `Ps` from `RootedMinor` realizing an allowed rotated crooked matching
`M ∈ rotatedCrookedMatchings u` (`2 ≤ u`) on `augTerminals S (2 * u)` in `augGridGraph S (2 * u)`:

1. **Every path reaches `G` (`paths_reach_orig`)**: a path avoiding `V(G)` forms a left-to-left
   cap in the rectangle; taking an innermost such path and applying `grid_left_cap_separates`
   forces consecutive mates in `M`, contradicting crookedness.
2. **Trimming initial and final arms (`lemma_12_1_trim_arms`)**: trimming each path `P ∈ Ps` at
   its first and last vertices in `V(G)` yields `u` pairwise vertex-disjoint paths whose `2u`
   endpoints are distinct society vertices in strictly increasing linearized `Ω`-order along the
   left-to-bottom arms (`grid_left_bottom_monotone`), preserving `IsCrookedPairing S.sites`.
3. **Segment decomposition (`splitAtSites`, `lemma_12_1_segments`)**: splitting each trimmed path
   at every visited society vertex of `Ω` produces a chain of segments, each either a proper
   `G`-path or a grid excursion ("cap"). Because each society vertex has only one grid attachment,
   neither end segment of any chain is a cap, no two consecutive segments are caps, all arm tips and
   cap endpoints are pairwise distinct, no arm tip lies strictly inside any cap's bottom interval,
   and all cap intervals are laminar (nested or disjoint, by `grid_bottom_cap_separates`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## 1. Path slicing and coordinate walks -/

private theorem path_verts_zero_eq_first {P : Path} (h0 : 0 < P.verts.length) :
    P.verts[0]'h0 = P.first := by
  have h : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := by
    intro l; cases l <;> simp
  exact h P.verts h0

private theorem augGridGraph_edge_orig_eq {S : Society} {m eid : ℕ}
    (hlt : eid < S.graph.m) (hgm : eid < (augGridGraph S m).m) :
    (augGridGraph S m).edge ⟨eid, hgm⟩ = S.graph.edge ⟨eid, hlt⟩ := by
  simp only [Graph.edge]
  rw [← List.getD_eq_getElem _ (0, 0) hgm, ← List.getD_eq_getElem _ (0, 0) hlt]
  exact augGridGraph_edge_orig hlt

private theorem path_verts_last_eq_last {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = P.last := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)]
  rfl

/-- The contiguous subpath of `P` from vertex index `lo` through vertex index `hi` (inclusive). -/
def slicePath (P : Path) (lo hi : ℕ) : Path where
  verts := (P.verts.drop lo).take (hi - lo + 1)
  edges := (P.edges.drop lo).take (hi - lo)

theorem slicePath_verts_length {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (slicePath P lo hi).verts.length = hi - lo + 1 := by
  simp only [slicePath, List.length_take, List.length_drop]
  wr_omega

theorem slicePath_edges_length {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ P.edges.length) :
    (slicePath P lo hi).edges.length = hi - lo := by
  simp only [slicePath, List.length_take, List.length_drop]
  wr_omega

theorem slicePath_verts_getElem {P : Path} {lo hi i : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    (hi' : i < (slicePath P lo hi).verts.length) :
    (slicePath P lo hi).verts[i]'hi' = P.verts[lo + i]'(by
      have := slicePath_verts_length hlo hhi; wr_omega) := by
  simp only [slicePath, List.getElem_take, List.getElem_drop]

theorem slicePath_edges_getElem {P : Path} {lo hi i : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ P.edges.length)
    (hi' : i < (slicePath P lo hi).edges.length) :
    (slicePath P lo hi).edges[i]'hi' = P.edges[lo + i]'(by
      have := slicePath_edges_length hlo hhi; wr_omega) := by
  simp only [slicePath, List.getElem_take, List.getElem_drop]

theorem slicePath_first {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (slicePath P lo hi).first = P.verts[lo]'(by wr_omega) := by
  have hlen := slicePath_verts_length hlo hhi
  unfold Path.first
  have h0 : 0 < (slicePath P lo hi).verts.length := by wr_omega
  cases h : (slicePath P lo hi).verts with
  | nil => rw [h] at h0; simp at h0
  | cons a tl =>
    simp only [List.headD_cons]
    have hget := slicePath_verts_getElem hlo hhi (i := 0) h0
    simp only [h, List.getElem_cons_zero, Nat.add_zero] at hget
    exact hget

theorem slicePath_last {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (slicePath P lo hi).last = P.verts[hi]'hhi := by
  have hlen := slicePath_verts_length hlo hhi
  have hpos : 0 < (slicePath P lo hi).verts.length := by wr_omega
  have hne : (slicePath P lo hi).verts ≠ [] := List.ne_nil_of_length_pos hpos
  have hlast_eq : ∀ (l : List ℕ) (h : l ≠ []), l.getLastD 0 = l[l.length - 1]'(by
      have := List.length_pos_of_ne_nil h; wr_omega) := by
    intro l h
    induction l using List.reverseRecOn with
    | nil => exact (h rfl).elim
    | append_singleton init x _ => simp
  unfold Path.last
  rw [hlast_eq _ hne]
  have hget := slicePath_verts_getElem hlo hhi (i := (slicePath P lo hi).verts.length - 1) (by wr_omega)
  have hidx : lo + ((slicePath P lo hi).verts.length - 1) = hi := by wr_omega
  simpa [hidx] using hget

theorem slicePath_mem_verts_iff {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    {v : ℕ} :
    v ∈ (slicePath P lo hi).verts ↔ ∃ i, ∃ hi' : i < P.verts.length, lo ≤ i ∧ i ≤ hi ∧ P.verts[i]'hi' = v := by
  rw [List.mem_iff_getElem]
  have hlen := slicePath_verts_length hlo hhi
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨lo + k, by wr_omega, by wr_omega, by wr_omega, ?_⟩
    exact (slicePath_verts_getElem hlo hhi hk).symm
  · rintro ⟨i, hi', h1, h2, hveq⟩
    refine ⟨i - lo, by wr_omega, ?_⟩
    rw [slicePath_verts_getElem hlo hhi (by wr_omega)]
    rw [← hveq]; congr 1; wr_omega

theorem slicePath_mem_inner_iff {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    {v : ℕ} :
    v ∈ (slicePath P lo hi).inner ↔ ∃ i, ∃ hi' : i < P.verts.length, lo < i ∧ i < hi ∧ P.verts[i]'hi' = v := by
  have hlen := slicePath_verts_length hlo hhi
  have hinner : (slicePath P lo hi).inner = ((slicePath P lo hi).verts.drop 1).take (hi - lo - 1) := by
    unfold Path.inner
    rw [← List.drop_one, List.dropLast_eq_take, List.length_drop, hlen]
    congr 1
  rw [hinner, List.mem_iff_getElem]
  have hilen : (((slicePath P lo hi).verts.drop 1).take (hi - lo - 1)).length = hi - lo - 1 := by
    simp only [List.length_take, List.length_drop, hlen]; wr_omega
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < hi - lo - 1 := by wr_omega
    rw [List.getElem_take, List.getElem_drop, slicePath_verts_getElem hlo hhi (by wr_omega)]
    exact ⟨lo + (1 + k), by wr_omega, by wr_omega, by wr_omega, rfl⟩
  · rintro ⟨i, hi', h1, h2, hveq⟩
    refine ⟨i - lo - 1, by wr_omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop, slicePath_verts_getElem hlo hhi (by wr_omega)]
    rw [← hveq]; congr 1; wr_omega

theorem slicePath_isPathIn {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (slicePath P lo hi).IsPathIn G V E := by
  have hPe := hP.2.2.1
  have hvl := slicePath_verts_length hlo hhi
  have hel := slicePath_edges_length (P := P) hlo (by wr_omega)
  refine ⟨List.ne_nil_of_length_pos (by wr_omega),
    ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hP.2.1,
    by wr_omega, fun v hv => by
      obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff hlo hhi).mp hv
      exact hP.2.2.2.1 _ (List.getElem_mem hi'), ?_⟩
  intro ⟨k, hk⟩
  have heq := slicePath_edges_getElem (P := P) hlo (by wr_omega) hk
  obtain ⟨hgm, heE, hjoin⟩ := hP.2.2.2.2 ⟨lo + k, by wr_omega⟩
  simp only [Fin.getElem_fin]
  refine ⟨by rwa [heq], by rwa [heq], ?_⟩
  have hv0 : (slicePath P lo hi).verts.getD k 0 = P.verts.getD (lo + k) 0 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    exact slicePath_verts_getElem hlo hhi (by wr_omega)
  have hv1 : (slicePath P lo hi).verts.getD (k + 1) 0 = P.verts.getD (lo + k + 1) 0 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    rw [slicePath_verts_getElem hlo hhi (by wr_omega)]
    simp only [Nat.add_assoc]
  rw [hv0, hv1]
  simpa [Graph.edge, heq] using hjoin

theorem slicePath_disjoint {P : Path} (hnd : P.verts.Nodup) {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (h1 : lo₁ ≤ hi₁) (h2 : lo₂ ≤ hi₂) (hsep : hi₁ < lo₂) (hhi₂ : hi₂ < P.verts.length) :
    ∀ v ∈ (slicePath P lo₁ hi₁).verts, v ∉ (slicePath P lo₂ hi₂).verts := by
  intro v hv1 hv2
  obtain ⟨i, _, hi1, hi2, rfl⟩ := (slicePath_mem_verts_iff h1 (by wr_omega)).mp hv1
  obtain ⟨j, _, hj1, hj2, heq⟩ := (slicePath_mem_verts_iff h2 hhi₂).mp hv2
  have := (List.Nodup.getElem_inj_iff hnd).mp heq
  wr_omega

/-- Injectivity of `augCoord S m` on `IsRectVert S m`. -/
theorem augCoord_injOn_rect {S : Society} (hS : S.IsValid) {m u v : ℕ}
    (hu : IsRectVert S m u) (hv : IsRectVert S m v)
    (heq : augCoord S m u = augCoord S m v) : u = v := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  rcases hu with huS | ⟨hu_ge, hu_lt⟩ <;> rcases hv with hvS | ⟨hv_ge, hv_lt⟩
  · have hu1 := hS.2.2 u huS
    have hv1 := hS.2.2 v hvS
    unfold augCoord at h2; simp only [hu1, hv1, ↓reduceIte] at h2
    have hi : S.sites.idxOf u = S.sites.idxOf v := by wr_omega
    have hlu := List.idxOf_lt_length_of_mem huS
    have hlv := List.idxOf_lt_length_of_mem hvS
    have gu := List.getElem_idxOf hlu
    have gv := List.getElem_idxOf hlv
    rw [← gu, ← gv]; simp [hi]
  · have hu1 := hS.2.2 u huS
    have hv1 : ¬ v < S.graph.n := by wr_omega
    unfold augCoord at h1; simp only [hu1, hv1, ↓reduceIte] at h1
    split_ifs at h1
  · have hv1 := hS.2.2 v hvS
    have hu1 : ¬ u < S.graph.n := by wr_omega
    unfold augCoord at h1; simp only [hu1, hv1, ↓reduceIte] at h1
    split_ifs at h1
  · have hu1 : ¬ u < S.graph.n := by wr_omega
    have hv1 : ¬ v < S.graph.n := by wr_omega
    unfold augCoord at h1 h2; simp only [hu1, hv1, ↓reduceIte] at h1 h2
    split_ifs at h1 h2 with hm1 hm2 hm2
    · have hn : 0 < S.sites.length := by
        by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, Nat.mul_zero] at hm1; wr_omega
      have hd : (u - S.graph.n) / S.sites.length = (v - S.graph.n) / S.sites.length := by wr_omega
      have hmo : (u - S.graph.n) % S.sites.length = (v - S.graph.n) % S.sites.length := by wr_omega
      have hda := Nat.div_add_mod (u - S.graph.n) S.sites.length
      have hdb := Nat.div_add_mod (v - S.graph.n) S.sites.length
      rw [hd, hmo] at hda; wr_omega
    · wr_omega

/-- Any non-trivial subpath of `augGridGraph S m` using only non-`G` edges (`≥ S.graph.m`) maps
under `augCoord S m` to a `Nodup` `IsGridWalk (m + 1) (S.sites.length + 1)`. -/
theorem slicePath_to_gridWalk {S : Society} (hS : S.IsValid) {m : ℕ} {P : Path}
    (hP : P.IsPathIn (augGridGraph S m)
      {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < P.verts.length)
    (hnonG : ∀ i, lo ≤ i → (hi' : i < hi) → S.graph.m ≤ P.edges[i]'(by have := hP.2.2.1; wr_omega)) :
    let W := (slicePath P lo hi).verts.map (augCoord S m)
    IsGridWalk (m + 1) (S.sites.length + 1) W ∧
    W.Nodup ∧
    (∀ v ∈ (slicePath P lo hi).verts, IsRectVert S m v) ∧
    W[0]'(by simp [W, slicePath_verts_length (le_of_lt hlo) hhi]) = augCoord S m (P.verts[lo]'(by wr_omega)) ∧
    W[W.length - 1]'(by simp [W, slicePath_verts_length (le_of_lt hlo) hhi]) = augCoord S m (P.verts[hi]'hhi) := by
  have hPe := hP.2.2.1
  have hvl := slicePath_verts_length (le_of_lt hlo) hhi
  have hrect : ∀ v ∈ (slicePath P lo hi).verts, IsRectVert S m v := by
    intro v hv
    obtain ⟨i, hi', hi1, hi2, rfl⟩ := (slicePath_mem_verts_iff (le_of_lt hlo) hhi).mp hv
    by_cases hlt : i < hi
    · obtain ⟨hgm, _, hjoin⟩ := hP.2.2.2.2 ⟨i, by wr_omega⟩
      have hge := hnonG i hi1 hlt
      have hed := augGridGraph_nonOrig_edge hS hge hgm
      simp only [Graph.edge, Fin.getElem_fin] at hjoin
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hjoin
      rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ hed.1
      · exact h2 ▸ hed.2.1
    · have hieq : i = hi := by wr_omega
      subst i
      obtain ⟨hgm, _, hjoin⟩ := hP.2.2.2.2 ⟨hi - 1, by wr_omega⟩
      have hge := hnonG (hi - 1) (by wr_omega) (by wr_omega)
      have hed := augGridGraph_nonOrig_edge hS hge hgm
      simp only [Graph.edge, Fin.getElem_fin] at hjoin
      have hsub : hi - 1 + 1 = hi := by wr_omega
      rw [List.getD_eq_getElem _ _ (by wr_omega), hsub, List.getD_eq_getElem _ _ hhi] at hjoin
      rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ hed.2.1
      · exact h1 ▸ hed.1
  have hW_walk : IsGridWalk (m + 1) (S.sites.length + 1) ((slicePath P lo hi).verts.map (augCoord S m)) := by
    refine ⟨by simp [List.ne_nil_of_length_pos (show 0 < (slicePath P lo hi).verts.length by wr_omega)],
      fun x hx => ?_, fun k hk => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      exact augCoord_bounds hS (hrect v hv)
    · have hk' : k + 1 < (slicePath P lo hi).verts.length := by simpa using hk
      rw [List.getElem_map, List.getElem_map,
          slicePath_verts_getElem (le_of_lt hlo) hhi (by wr_omega),
          slicePath_verts_getElem (le_of_lt hlo) hhi hk']
      obtain ⟨hgm, _, hjoin⟩ := hP.2.2.2.2 ⟨lo + k, by wr_omega⟩
      have hge := hnonG (lo + k) (by wr_omega) (by wr_omega)
      have hed := augGridGraph_nonOrig_edge hS hge hgm
      simp only [Graph.edge, Fin.getElem_fin] at hjoin
      have hadd : lo + (k + 1) = lo + k + 1 := by wr_omega
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hjoin
      simp only [hadd]
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hed.2.2.1
      · rw [← h1, ← h2]
        rcases hed.2.2.1 with ⟨a, b | b⟩ | ⟨a, b | b⟩
        · exact Or.inl ⟨a.symm, Or.inr b⟩
        · exact Or.inl ⟨a.symm, Or.inl b⟩
        · exact Or.inr ⟨a.symm, Or.inr b⟩
        · exact Or.inr ⟨a.symm, Or.inl b⟩
  have hW_nd : ((slicePath P lo hi).verts.map (augCoord S m)).Nodup := by
    have hsp_nd : (slicePath P lo hi).verts.Nodup := (slicePath_isPathIn hP (le_of_lt hlo) hhi).2.1
    rw [List.nodup_map_iff_inj_on hsp_nd]
    intro a ha b hb heq
    exact augCoord_injOn_rect hS (hrect a ha) (hrect b hb) heq
  refine ⟨hW_walk, hW_nd, hrect, ?_, ?_⟩
  · rw [List.getElem_map, slicePath_verts_getElem (le_of_lt hlo) hhi (by wr_omega)]
    simp
  · rw [List.getElem_map, slicePath_verts_getElem (le_of_lt hlo) hhi (by simp [hvl])]
    congr 2; simp [hvl]; wr_omega

/-! ## 2. Every path returned by `RootedMinor` reaches `V(G)` -/

/-- If a vertex `v` of a path `P` in `augGridGraph S m` satisfies `S.graph.n ≤ v`, then any edge
of `P` incident to `v` has index `≥ S.graph.m`. -/
private theorem edge_ge_of_vert_ge {S : Society} (hS : S.IsValid) {m : ℕ} {P : Path}
    (hP : P.IsPathIn (augGridGraph S m)
      {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    {i : ℕ} (hi : i < P.edges.length)
    (hge : S.graph.n ≤ P.verts[i]'(by have := hP.2.2.1; wr_omega) ∨
           S.graph.n ≤ P.verts[i + 1]'(by have := hP.2.2.1; wr_omega)) :
    S.graph.m ≤ P.edges[i]'hi := by
  by_contra hlt
  have hlt' : P.edges[i]'hi < S.graph.m := by wr_omega
  obtain ⟨hgm, _, hjoin⟩ := hP.2.2.2.2 ⟨i, hi⟩
  have hgm' : P.edges[i]'hi < (augGridGraph S m).m := hgm
  have hed := augGridGraph_edge_orig_eq (S := S) (m := m) hlt' hgm'
  have hjoin' : Joins (S.graph.edge ⟨P.edges[i]'hi, hlt'⟩)
      (P.verts.getD i 0) (P.verts.getD (i + 1) 0) := hed ▸ hjoin
  change Joins (S.graph.edges[P.edges[i]'hi]'hlt') (P.verts.getD i 0) (P.verts.getD (i + 1) 0) at hjoin'
  rw [List.getD_eq_getElem _ _ (by have := hP.2.2.1; wr_omega),
      List.getD_eq_getElem _ _ (by have := hP.2.2.1; wr_omega)] at hjoin'
  have hbounds := hS.1 _ (List.getElem_mem hlt')
  rcases hjoin' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hge with h | h <;> wr_omega

/-- **Step 4a of Lemma 12.1:** Every path in `Ps` realizing a rotated crooked
matching `M ∈ rotatedCrookedMatchings u` on `augTerminals S (2 * u)` must visit `V(G)`. -/
theorem paths_reach_orig {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 2 ≤ u)
    (h2u : 2 * u ≤ S.sites.length) {M : List (ℕ × ℕ)} (hM : M ∈ rotatedCrookedMatchings u)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps) :
    ∀ k (_hk : k < u), ∃ i, ∃ hi : i < (Ps.getD k ⟨[], []⟩).verts.length,
      (Ps.getD k ⟨[], []⟩).verts[i]'hi < S.graph.n := by
  classical
  have ⟨hM_len, hM_cr⟩ := rotatedCrookedMatchings_isCrooked hu hM
  have hM_pm : IsPartialMatching (2 * u) M := rotatedCrookedMatchings_isPartialMatching M hM
  let m := 2 * u
  let n := S.sites.length
  have hm_ge : 4 ≤ m := by wr_omega
  have hn_ge : 4 ≤ n := by wr_omega
  -- Helper: every `r < 2 * u` is an endpoint of a unique path `k < u`.
  have hcover : ∀ r < m, ∃ k, ∃ hk : k < u,
      (M[k]'(by wr_omega)).1 = r ∨ (M[k]'(by wr_omega)).2 = r := by
    intro r hr
    have hcard : (pairEnds M).toFinset.card = m := by
      rw [List.toFinset_card_of_nodup hM_cr.1.1, length_pairEnds, hM_len]
    have hsub : (pairEnds M).toFinset ⊆ Finset.range m := by
      intro x hx
      obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp (List.mem_toFinset.mp hx)
      · exact Finset.mem_range.mpr (hM_pm.1 p hp).1
      · exact Finset.mem_range.mpr (hM_pm.1 p hp).2.1
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
    have hrmem : r ∈ pairEnds M := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_range.mpr hr)
    obtain ⟨p, hp, hpr⟩ := mem_pairEnds_iff.mp hrmem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨k, by wr_omega, by rcases hpr with h | h; exact Or.inl h.symm; exact Or.inr h.symm⟩
  -- For any path `P_k` avoiding `V(G)`, define its span `|r₁ - r₂|`.
  by_contra hnot
  push Not at hnot
  -- Predicate: there is a path `k < u` avoiding `V(G)` with span `d`.
  have hex_span : ∃ d, ∃ k, ∃ hk : k < u,
      (∀ i (hi : i < (Ps.getD k ⟨[], []⟩).verts.length), S.graph.n ≤ (Ps.getD k ⟨[], []⟩).verts[i]'hi) ∧
      max (M[k]'(by wr_omega)).1 (M[k]'(by wr_omega)).2 - min (M[k]'(by wr_omega)).1 (M[k]'(by wr_omega)).2 = d := by
    obtain ⟨k, hk, hall⟩ := hnot
    exact ⟨_, k, hk, hall, rfl⟩
  let d0 := Nat.find hex_span
  obtain ⟨k0, hk0, hall0, hd0⟩ := Nat.find_spec hex_span
  have hmk0 := hM_pm.1 _ (List.getElem_mem (show k0 < M.length by wr_omega))
  let a := min (M[k0]'(by wr_omega)).1 (M[k0]'(by wr_omega)).2
  let b := max (M[k0]'(by wr_omega)).1 (M[k0]'(by wr_omega)).2
  have hab : a < b := by dsimp only [a, b]; wr_omega
  have hb_lt : b < m := by dsimp only [b]; wr_omega
  have hd0_eq : b - a = d0 := hd0
  -- Orient `P_k0` so it runs from `t_a` to `t_b`.
  let P0raw := Ps.getD k0 ⟨[], []⟩
  have hP0raw := hReal.2.1 k0 (by wr_omega)
  let P0 : Path := if (M[k0]'(by wr_omega)).1 < (M[k0]'(by wr_omega)).2 then P0raw else P0raw.reverse
  have hP0_path : P0.IsPathIn (augGridGraph S m)
      {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m} := by
    dsimp only [P0]; split_ifs
    · exact hP0raw.1
    · exact Path.reverse_isPathIn hP0raw.1
  have hP0_verts : ∀ v, v ∈ P0.verts ↔ v ∈ P0raw.verts := by
    intro v; dsimp only [P0]; split_ifs
    · rfl
    · exact List.mem_reverse
  have hP0_ge : ∀ i (hi : i < P0.verts.length), S.graph.n ≤ P0.verts[i]'hi := by
    intro i hi
    have hv := (hP0_verts _).mp (List.getElem_mem hi)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hv
    rw [← hjeq]; exact hall0 j hj
  have hP0_first : P0.first = augTermVert S.graph.n m n a := by
    dsimp only [P0, a]; split_ifs with hlt
    · rw [Nat.min_eq_left (le_of_lt hlt), hP0raw.2.1, augTerminals_getD S m _ hmk0.1]
    · rw [Nat.min_eq_right (by wr_omega), Path.reverse_first hP0raw.1.1, hP0raw.2.2.1,
        augTerminals_getD S m _ hmk0.2.1]
  have hP0_last : P0.last = augTermVert S.graph.n m n b := by
    dsimp only [P0, b]; split_ifs with hlt
    · rw [Nat.max_eq_right (le_of_lt hlt), hP0raw.2.2.1, augTerminals_getD S m _ hmk0.2.1]
    · rw [Nat.max_eq_left (by wr_omega), Path.reverse_last hP0raw.1.1, hP0raw.2.1,
        augTerminals_getD S m _ hmk0.1]
  have hP0_len2 : 2 ≤ P0.verts.length := by
    by_contra hlt
    have h1 : P0.verts.length = 1 := by have := List.length_pos_of_ne_nil hP0_path.1; wr_omega
    cases hv : P0.verts with
    | nil => exact hP0_path.1 hv
    | cons x tl =>
      cases tl with
      | nil =>
        have hf : P0.first = x := by unfold Path.first; rw [hv]; rfl
        have hl : P0.last = x := by unfold Path.last; rw [hv]; rfl
        rw [hP0_first] at hf; rw [hP0_last] at hl
        have heq := hf.trans hl.symm
        unfold augTermVert at heq; wr_omega
      | cons _ _ => simp [hv] at h1
  -- Build the grid walk `W₁` for `P0` from `(a + 1, 0)` to `(b + 1, 0)`.
  have hW1 := slicePath_to_gridWalk hS hP0_path (lo := 0) (hi := P0.verts.length - 1) (by wr_omega) (by wr_omega)
    (fun i _ hi' => edge_ge_of_vert_ge hS hP0_path (by have := hP0_path.2.2.1; wr_omega)
      (Or.inl (hP0_ge i (by wr_omega))))
  let W₁ := (slicePath P0 0 (P0.verts.length - 1)).verts.map (augCoord S m)
  have hW1_s : W₁[0]'(List.length_pos_of_ne_nil hW1.1.1) = (a + 1, 0) := by
    rw [hW1.2.2.2.1, path_verts_zero_eq_first (by wr_omega), hP0_first, augCoord_term]
  have hW1_e : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW1.1.1) Nat.one_pos) = (b + 1, 0) := by
    rw [hW1.2.2.2.2, path_verts_last_eq_last hP0_path.1, hP0_last, augCoord_term]
  -- Case 1: `a + 1 = b`, contradicting crookedness of `M`.
  by_cases hadj : a + 1 = b
  · have hmem_M : (M[k0]'(by wr_omega)) ∈ M := List.getElem_mem (by wr_omega)
    have hconsec : ConsecutiveIn (List.range m) (pairEnds M) (M[k0]'(by wr_omega)).1 (M[k0]'(by wr_omega)).2 := by
      have heq_pe : ∀ z, z ∈ pairEnds M ↔ z ∈ List.range m := by
        intro z
        constructor
        · intro hz
          obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp hz
          · exact List.mem_range.mpr (hM_pm.1 p hp).1
          · exact List.mem_range.mpr (hM_pm.1 p hp).2.1
        · intro hz
          obtain ⟨k, hk, hkr⟩ := hcover z (List.mem_range.mp hz)
          exact mem_pairEnds_iff.mpr ⟨M[k]'(by wr_omega), List.getElem_mem (by wr_omega),
            by rcases hkr with h | h; exact Or.inl h.symm; exact Or.inr h.symm⟩
      have hcongr : ConsecutiveIn (List.range m) (pairEnds M) (M[k0]'(by wr_omega)).1 (M[k0]'(by wr_omega)).2 ↔
          ConsecutiveIn (List.range m) (List.range m) (M[k0]'(by wr_omega)).1 (M[k0]'(by wr_omega)).2 := by
        unfold ConsecutiveIn; simp only [heq_pe]
      rw [hcongr, consecutiveIn_self_iff List.nodup_range (List.mem_range.mpr hmk0.1)
        (List.mem_range.mpr hmk0.2.1) hmk0.2.2]
      have hidx1 : (List.range m).idxOf (M[k0]'(by wr_omega)).1 = (M[k0]'(by wr_omega)).1 := by
        have h := List.nodup_range.idxOf_getElem (M[k0]'(by wr_omega)).1 (by rw [List.length_range]; exact hmk0.1)
        rwa [List.getElem_range] at h
      have hidx2 : (List.range m).idxOf (M[k0]'(by wr_omega)).2 = (M[k0]'(by wr_omega)).2 := by
        have h := List.nodup_range.idxOf_getElem (M[k0]'(by wr_omega)).2 (by rw [List.length_range]; exact hmk0.2.1)
        rwa [List.getElem_range] at h
      rw [hidx1, hidx2, List.length_range]
      dsimp only [a, b] at hadj
      by_cases hlt : (M[k0]'(by wr_omega)).1 < (M[k0]'(by wr_omega)).2
      · left; rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
      · right; rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
    exact hM_cr.2 _ hmem_M hconsec
  · -- Case 2: `a + 1 < b`. Take `r = a + 1` and its path `P_k` (`k ≠ k0`).
    let r := a + 1
    have hr_lt : r < m := by wr_omega
    obtain ⟨k, hk, hkr⟩ := hcover r hr_lt
    have hk_ne : k ≠ k0 := by
      intro heq; subst heq; dsimp only [r, a, b] at hkr; wr_omega
    let Praw := Ps.getD k ⟨[], []⟩
    have hPraw := hReal.2.1 k (by wr_omega)
    have hmk := hM_pm.1 _ (List.getElem_mem (show k < M.length by wr_omega))
    -- Orient `P` so it starts at `t_r` and ends at `t_{r'}`.
    let r' := if (M[k]'(by wr_omega)).1 = r then (M[k]'(by wr_omega)).2 else (M[k]'(by wr_omega)).1
    have hr'_lt : r' < m := by dsimp only [r']; split_ifs; exact hmk.2.1; exact hmk.1
    let P : Path := if (M[k]'(by wr_omega)).1 = r then Praw else Praw.reverse
    have hP_path : P.IsPathIn (augGridGraph S m)
        {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m} := by
      dsimp only [P]; split_ifs; exact hPraw.1; exact Path.reverse_isPathIn hPraw.1
    have hP_verts : ∀ v, v ∈ P.verts ↔ v ∈ Praw.verts := by
      intro v; dsimp only [P]; split_ifs; rfl; exact List.mem_reverse
    have hP_first : P.first = augTermVert S.graph.n m n r := by
      dsimp only [P]; split_ifs with h1
      · rw [hPraw.2.1, h1, augTerminals_getD S m r hr_lt]
      · rcases hkr with h | h
        · exact (h1 h).elim
        · rw [Path.reverse_first hPraw.1.1, hPraw.2.2.1, h, augTerminals_getD S m r hr_lt]
    have hP_last : P.last = augTermVert S.graph.n m n r' := by
      dsimp only [P, r']; split_ifs with h1
      · rw [hPraw.2.2.1, augTerminals_getD S m _ hmk.2.1]
      · rw [Path.reverse_last hPraw.1.1, hPraw.2.1, augTerminals_getD S m _ hmk.1]
    have hdisj_P0_P : ∀ v ∈ P0.verts, v ∉ P.verts := fun v hv1 hv2 =>
      Set.disjoint_left.mp (hReal.2.2 k0 (by wr_omega) k (by wr_omega) hk_ne.symm)
        ((hP0_verts v).mp hv1) ((hP_verts v).mp hv2)
    have hP_disj_W1 : ∀ {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < P.verts.length)
        (hnonG : ∀ i, lo ≤ i → (hi' : i < hi) → S.graph.m ≤ P.edges[i]'(by have := hP_path.2.2.1; wr_omega)),
        ∀ x ∈ W₁, x ∉ (slicePath P lo hi).verts.map (augCoord S m) := by
      intro lo hi hlo hhi hnonG x hx1 hx2
      have hW2 := slicePath_to_gridWalk hS hP_path hlo hhi hnonG
      obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨v2, hv2, heq⟩ := List.mem_map.mp hx2
      have hv12 := augCoord_injOn_rect hS (hW1.2.2.1 v1 hv1) (hW2.2.2.1 v2 hv2) heq.symm
      subst hv12
      have hv1_P0 : v1 ∈ P0.verts := by
        obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff (by wr_omega) (by wr_omega)).mp hv1
        exact List.getElem_mem hi'
      have hv1_P : v1 ∈ P.verts := by
        obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff (le_of_lt hlo) hhi).mp hv2
        exact List.getElem_mem hi'
      exact hdisj_P0_P v1 hv1_P0 hv1_P
    -- Check whether `P` ever hits `V(G)`.
    by_cases hhit : ∃ i, ∃ hi : i < P.verts.length, P.verts[i]'hi < S.graph.n
    · -- Let `i1` be the FIRST index where `P` hits `V(G)`.
      let i1 := Nat.find hhit
      obtain ⟨hi1_lt, hi1_v⟩ := Nat.find_spec hhit
      have hi1_pos : 0 < i1 := by
        by_contra h0
        have hi0 : i1 = 0 := by wr_omega
        have hf : P.verts[i1]'hi1_lt = P.first := by
          have : P.verts[i1]'hi1_lt = P.verts[0]'(by wr_omega) := by congr 1
          rw [this, path_verts_zero_eq_first (by wr_omega)]
        rw [hf, hP_first] at hi1_v
        unfold augTermVert at hi1_v; wr_omega
      have hnonG : ∀ i, 0 ≤ i → (hi' : i < i1) → S.graph.m ≤ P.edges[i]'(by have := hP_path.2.2.1; wr_omega) := by
        intro i _ hi'
        have hnot_i : ¬ P.verts[i]'(by wr_omega) < S.graph.n := fun h =>
          Nat.find_min hhit hi' ⟨by wr_omega, h⟩
        exact edge_ge_of_vert_ge hS hP_path (by have := hP_path.2.2.1; wr_omega) (Or.inl (by wr_omega))
      have hW2 := slicePath_to_gridWalk hS hP_path hi1_pos hi1_lt hnonG
      -- `P.verts[i1]` is a society vertex in `S.sites`, so its coord is `(0, c + 1)`.
      have hi1_site : P.verts[i1]'hi1_lt ∈ S.sites := by
        have hrect := hW2.2.2.1 (P.verts[i1]'hi1_lt)
          ((slicePath_mem_verts_iff (le_of_lt hi1_pos) hi1_lt).mpr ⟨i1, hi1_lt, by wr_omega, le_rfl, rfl⟩)
        rcases hrect with hs | ⟨hge, _⟩
        · exact hs
        · exfalso; exact Nat.not_le.mpr hi1_v hge
      have hW2_s : ((slicePath P 0 i1).verts.map (augCoord S m))[0]'(List.length_pos_of_ne_nil hW2.1.1) = (r + 1, 0) := by
        rw [hW2.2.2.2.1, path_verts_zero_eq_first (by wr_omega), hP_first, augCoord_term]
      have hW2_e : ((slicePath P 0 i1).verts.map (augCoord S m))[((slicePath P 0 i1).verts.map (augCoord S m)).length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW2.1.1) Nat.one_pos) = (0, S.sites.idxOf (P.verts[i1]'hi1_lt) + 1) := by
        rw [hW2.2.2.2.2]
        have hvlt : P.verts[i1]'hi1_lt < S.graph.n := hi1_v
        dsimp only [augCoord]; simp [hvlt]
      have hsep := grid_left_cap_separates (R := m + 1) (C := n + 1) (by wr_omega) (by wr_omega)
        hW1.1 hW1.2.1 hW2.1 (hP_disj_W1 hi1_pos hi1_lt hnonG)
        (a := a + 1) (b := b + 1) (k := r + 1) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        hW1_s hW1_e hW2_s hW2_e
        (Or.inr ⟨rfl, by wr_omega, by have := List.idxOf_lt_length_of_mem hi1_site; wr_omega⟩)
      wr_omega
    · -- `P` avoids `V(G)` completely! By `grid_left_cap_separates`, `a < r' < b`, giving smaller span!
      push Not at hhit
      have hP_len2 : 2 ≤ P.verts.length := by
        by_contra hlt
        have h1 : P.verts.length = 1 := by have := List.length_pos_of_ne_nil hP_path.1; wr_omega
        cases hv : P.verts with
        | nil => exact hP_path.1 hv
        | cons x tl =>
          cases tl with
          | nil =>
            have hf : P.first = x := by unfold Path.first; rw [hv]; rfl
            have hl : P.last = x := by unfold Path.last; rw [hv]; rfl
            rw [hP_first] at hf; rw [hP_last] at hl
            have heq := hf.trans hl.symm
            unfold augTermVert at heq
            dsimp only [r'] at heq; split_ifs at heq <;> rcases hkr with h | h <;> wr_omega
          | cons _ _ => simp [hv] at h1
      have hnonG : ∀ i, 0 ≤ i → (hi' : i < P.verts.length - 1) → S.graph.m ≤ P.edges[i]'(by have := hP_path.2.2.1; wr_omega) :=
        fun i _ hi' => edge_ge_of_vert_ge hS hP_path (by have := hP_path.2.2.1; wr_omega) (Or.inl (hhit i (by wr_omega)))
      have hW2 := slicePath_to_gridWalk hS hP_path (lo := 0) (hi := P.verts.length - 1) (by wr_omega) (by wr_omega) hnonG
      have hW2_s : ((slicePath P 0 (P.verts.length - 1)).verts.map (augCoord S m))[0]'(List.length_pos_of_ne_nil hW2.1.1) = (r + 1, 0) := by
        rw [hW2.2.2.2.1, path_verts_zero_eq_first (by wr_omega), hP_first, augCoord_term]
      have hW2_e : ((slicePath P 0 (P.verts.length - 1)).verts.map (augCoord S m))[((slicePath P 0 (P.verts.length - 1)).verts.map (augCoord S m)).length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW2.1.1) Nat.one_pos) = (r' + 1, 0) := by
        rw [hW2.2.2.2.2, path_verts_last_eq_last hP_path.1, hP_last, augCoord_term]
      have hsep := grid_left_cap_separates (R := m + 1) (C := n + 1) (by wr_omega) (by wr_omega)
        hW1.1 hW1.2.1 hW2.1 (hP_disj_W1 (by wr_omega) (by wr_omega) hnonG)
        (a := a + 1) (b := b + 1) (k := r + 1) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        hW1_s hW1_e hW2_s hW2_e (Or.inl ⟨by wr_omega, by wr_omega, rfl⟩)
      have hall_k : ∀ i (hi : i < Praw.verts.length), S.graph.n ≤ Praw.verts[i]'hi := by
        intro i hi
        have hv := (hP_verts _).mpr (List.getElem_mem hi)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hv
        rw [← hjeq]; exact hhit j hj
      have hspan_lt : max (M[k]'(by wr_omega)).1 (M[k]'(by wr_omega)).2 -
          min (M[k]'(by wr_omega)).1 (M[k]'(by wr_omega)).2 < d0 := by
        dsimp only [r'] at hsep
        split_ifs at hsep with h1
        · wr_omega
        · rcases hkr with h | h
          · exact (h1 h).elim
          · wr_omega
      exact Nat.find_min hex_span hspan_lt ⟨k, hk, hall_k, rfl⟩

/-! ## 3. Arm trimming, order preservation, and segment decomposition -/

/-- First index `i` of a path `P` whose vertex lies in `V(G)` (`< S.graph.n`). -/
def firstOrigIdx (S : Society) (P : Path) : ℕ :=
  ((List.range P.verts.length).filter fun i => decide (P.verts.getD i 0 < S.graph.n)).headD 0

/-- Last index `i` of a path `P` whose vertex lies in `V(G)` (`< S.graph.n`). -/
def lastOrigIdx (S : Society) (P : Path) : ℕ :=
  ((List.range P.verts.length).filter fun i => decide (P.verts.getD i 0 < S.graph.n)).getLastD 0

theorem firstOrigIdx_spec {S : Society} {P : Path}
    (hex : ∃ i, ∃ hi : i < P.verts.length, P.verts[i]'hi < S.graph.n) :
    ∃ hlt : firstOrigIdx S P < P.verts.length,
      P.verts[firstOrigIdx S P]'hlt < S.graph.n ∧
      ∀ j (hj : j < P.verts.length), j < firstOrigIdx S P → S.graph.n ≤ P.verts[j]'hj := by
  let L := (List.range P.verts.length).filter fun i => decide (P.verts.getD i 0 < S.graph.n)
  have hne : L ≠ [] := by
    obtain ⟨i, hi, hlt⟩ := hex
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
      rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hi]; exact hlt⟩)
  have hpw : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  cases hL : L with
  | nil => exact (hne hL).elim
  | cons a tl =>
    have hf : firstOrigIdx S P = a := by
      unfold firstOrigIdx; change L.headD 0 = a; rw [hL]; rfl
    have ha_mem : a ∈ L := hL ▸ List.mem_cons_self
    have ha_lt : a < P.verts.length := List.mem_range.mp (List.mem_filter.mp ha_mem).1
    have ha_v : P.verts[a]'ha_lt < S.graph.n := by
      have := of_decide_eq_true (List.mem_filter.mp ha_mem).2
      rwa [List.getD_eq_getElem _ _ ha_lt] at this
    refine ⟨by wr_omega, by simpa [hf] using ha_v, fun j hj hltj => ?_⟩
    by_contra hlt
    have hj_mem : j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hj,
      decide_eq_true (by rw [List.getD_eq_getElem _ _ hj]; wr_omega)⟩
    rw [hL, List.mem_cons] at hj_mem
    rcases hj_mem with rfl | hjtl
    · wr_omega
    · rw [hL] at hpw
      have := (List.pairwise_cons.mp hpw).1 j hjtl
      wr_omega

theorem lastOrigIdx_spec {S : Society} {P : Path}
    (hex : ∃ i, ∃ hi : i < P.verts.length, P.verts[i]'hi < S.graph.n) :
    ∃ hlt : lastOrigIdx S P < P.verts.length,
      P.verts[lastOrigIdx S P]'hlt < S.graph.n ∧
      ∀ j (hj : j < P.verts.length), lastOrigIdx S P < j → S.graph.n ≤ P.verts[j]'hj := by
  let L := (List.range P.verts.length).filter fun i => decide (P.verts.getD i 0 < S.graph.n)
  have hne : L ≠ [] := by
    obtain ⟨i, hi, hlt⟩ := hex
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
      rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hi]; exact hlt⟩)
  have hpw : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hlast_eq : L.getLastD 0 = L.getLast hne := by
    generalize L = l at hne ⊢
    induction l using List.reverseRecOn with
    | nil => exact (hne rfl).elim
    | append_singleton _ _ _ => simp
  have hmem : lastOrigIdx S P ∈ L := by
    change L.getLastD 0 ∈ L; rw [hlast_eq]; exact List.getLast_mem hne
  have hlt : lastOrigIdx S P < P.verts.length := List.mem_range.mp (List.mem_filter.mp hmem).1
  have hv : P.verts[lastOrigIdx S P]'hlt < S.graph.n := by
    have := of_decide_eq_true (List.mem_filter.mp hmem).2
    rwa [List.getD_eq_getElem _ _ hlt] at this
  refine ⟨hlt, hv, fun j hj hgt => ?_⟩
  by_contra hltv
  have hj_mem : j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hj,
    decide_eq_true (by rw [List.getD_eq_getElem _ _ hj]; wr_omega)⟩
  have hle_last : ∀ (l : List ℕ) (hne' : l ≠ []), l.Pairwise (· < ·) → ∀ x ∈ l, x ≤ l.getLast hne' := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons x tl ih =>
      intro _ hp' y hy
      cases tl with
      | nil => simp only [List.mem_singleton] at hy; simp [hy]
      | cons z tl' =>
        rw [List.getLast_cons (List.cons_ne_nil _ _)]
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_of_lt ((List.pairwise_cons.mp hp').1 _ (List.getLast_mem _))
        · exact ih (List.cons_ne_nil _ _) (List.pairwise_cons.mp hp').2 y hy'
  have hle := hle_last L hne hpw j hj_mem
  change L.getLastD 0 < j at hgt
  rw [hlast_eq] at hgt
  wr_omega

/-- A segment of a trimmed path between two consecutive society-society vertex visits. -/
structure PathSeg where
  /-- Index `k < u` of the path in `Ps`. -/
  pathIdx : ℕ
  /-- Start vertex index in `Ps[pathIdx]`. -/
  lo : ℕ
  /-- End vertex index in `Ps[pathIdx]` (`lo < hi`). -/
  hi : ℕ
  /-- Society vertex index `S.sites.idxOf (Ps[pathIdx].verts[lo])` (`< S.sites.length`). -/
  startPos : ℕ
  /-- Society vertex index `S.sites.idxOf (Ps[pathIdx].verts[hi])` (`< S.sites.length`). -/
  endPos : ℕ
  /-- `true` if this segment is an excursion in the rectangle (`edges[lo] ≥ S.graph.m`),
  `false` if it is a proper `G`-path. -/
  isCap : Bool

/-- Ordered list of all indices `i ∈ [lo .. hi]` where `P.verts[i] ∈ S.sites`. -/
def siteIndicesIn (S : Society) (P : Path) (lo hi : ℕ) : List ℕ :=
  (List.range (hi + 1)).filter fun i => decide (lo ≤ i ∧ P.verts.getD i 0 ∈ S.sites)

/-- Split the trimmed path `P[lo .. hi]` into consecutive `PathSeg` records between adjacent
entries of `siteIndicesIn S P lo hi`. -/
def splitPathSegs (S : Society) (k : ℕ) (P : Path) (lo hi : ℕ) : List PathSeg :=
  let idxs := siteIndicesIn S P lo hi
  (List.range (idxs.length - 1)).map fun j =>
    let a := idxs.getD j 0
    let b := idxs.getD (j + 1) 0
    { pathIdx := k
      lo := a
      hi := b
      startPos := S.sites.idxOf (P.verts.getD a 0)
      endPos := S.sites.idxOf (P.verts.getD b 0)
      isCap := decide (S.graph.m ≤ P.edges.getD a 0) }

/-- Complete structural summary of the trimmed paths and their segment chains after Steps 4a–4b
of Lemma 12.1. -/
structure TrimmedSegFamily (S : Society) (u : ℕ) (Ps : List Path) where
  /-- For each `k < u`, the segment chain of trimmed path `k`. -/
  chains : Fin u → List PathSeg
  /-- Every chain is nonempty. -/
  chains_nonempty : ∀ k : Fin u, 0 < (chains k).length
  /-- Every segment in `chains k` has `pathIdx = k`, `lo < hi < Ps[k].verts.length`,
  valid `startPos, endPos < S.sites.length`, matching `P.verts[lo]` / `P.verts[hi]`, and
  adjacent segments in `chains k` chain `lo` to `hi` and `startPos` to `endPos`. -/
  seg_valid : ∀ k : Fin u, ∀ j (hj : j < (chains k).length),
    let s := (chains k)[j]'hj
    let P := Ps.getD k.1 ⟨[], []⟩
    s.pathIdx = k.1 ∧ s.lo < s.hi ∧ s.hi < P.verts.length ∧
    s.startPos < S.sites.length ∧ s.endPos < S.sites.length ∧
    P.verts.getD s.lo 0 = S.sites.getD s.startPos 0 ∧
    P.verts.getD s.hi 0 = S.sites.getD s.endPos 0
  seg_chain : ∀ k : Fin u, ∀ j (hj : j + 1 < (chains k).length),
    ((chains k)[j]'(by wr_omega)).hi = ((chains k)[j + 1]'hj).lo ∧
    ((chains k)[j]'(by wr_omega)).endPos = ((chains k)[j + 1]'hj).startPos
  /-- Every non-cap segment is a proper simple path in `S.graph`. -/
  nonCap_proper : ∀ k : Fin u, ∀ s ∈ chains k, s.isCap = false →
    let Q := slicePath (Ps.getD k.1 ⟨[], []⟩) s.lo s.hi
    Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    (∀ v ∈ Q.inner, v ∉ S.sites)
  /-- Every cap has distinct endpoints, neither end segment of any chain is a cap, and no two
  consecutive segments in any chain are caps. -/
  cap_ne : ∀ k : Fin u, ∀ s ∈ chains k, s.isCap = true → s.startPos ≠ s.endPos
  first_not_cap : ∀ k : Fin u, ((chains k)[0]'(chains_nonempty k)).isCap = false
  last_not_cap : ∀ k : Fin u,
    ((chains k)[(chains k).length - 1]'(Nat.sub_lt (chains_nonempty k) Nat.one_pos)).isCap = false
  no_adj_caps : ∀ k : Fin u, ∀ j (hj : j + 1 < (chains k).length),
    ((chains k)[j]'(by wr_omega)).isCap = true → ((chains k)[j + 1]'hj).isCap = false
  /-- The `u` trimmed paths are pairwise vertex-disjoint and their endpoint pairing is crooked. -/
  paths_disj : ∀ k₁ k₂ : Fin u, k₁ ≠ k₂ →
    ∀ v ∈ (Ps.getD k₁.1 ⟨[], []⟩).verts, v ∉ (Ps.getD k₂.1 ⟨[], []⟩).verts
  paths_nodup : ∀ k : Fin u, (Ps.getD k.1 ⟨[], []⟩).verts.Nodup
  tips_crooked : IsCrookedPairing S.sites
    (List.ofFn fun k : Fin u =>
      let c := chains k
      let s0 := c[0]'(chains_nonempty k)
      let sL := c[c.length - 1]'(Nat.sub_lt (chains_nonempty k) Nat.one_pos)
      (S.sites.getD s0.startPos 0, S.sites.getD sL.endPos 0))
  /-- All `2u` arm tips are distinct from all cap endpoints, and distinct caps have disjoint
  endpoints. -/
  tip_ne_cap : ∀ k₁ k₂ : Fin u, ∀ s ∈ chains k₂, s.isCap = true →
    let c := chains k₁
    let t1 := (c[0]'(chains_nonempty k₁)).startPos
    let t2 := (c[c.length - 1]'(Nat.sub_lt (chains_nonempty k₁) Nat.one_pos)).endPos
    t1 ≠ s.startPos ∧ t1 ≠ s.endPos ∧ t2 ≠ s.startPos ∧ t2 ≠ s.endPos
  cap_ends_disj : ∀ k₁ k₂ : Fin u, ∀ j₁ (hj₁ : j₁ < (chains k₁).length) j₂ (hj₂ : j₂ < (chains k₂).length),
    (k₁ ≠ k₂ ∨ j₁ ≠ j₂) →
    let s₁ := (chains k₁)[j₁]'hj₁
    let s₂ := (chains k₂)[j₂]'hj₂
    s₁.isCap = true → s₂.isCap = true →
    s₁.startPos ≠ s₂.startPos ∧ s₁.startPos ≠ s₂.endPos ∧
    s₁.endPos ≠ s₂.startPos ∧ s₁.endPos ≠ s₂.endPos
  /-- No arm tip lies strictly inside any cap's bottom interval `(min, max)`. -/
  no_tip_in_cap : ∀ k₁ k₂ : Fin u, ∀ s ∈ chains k₂, s.isCap = true →
    let c := chains k₁
    let t1 := (c[0]'(chains_nonempty k₁)).startPos
    let t2 := (c[c.length - 1]'(Nat.sub_lt (chains_nonempty k₁) Nat.one_pos)).endPos
    let l := min s.startPos s.endPos
    let r := max s.startPos s.endPos
    ¬ (l < t1 ∧ t1 < r) ∧ ¬ (l < t2 ∧ t2 < r)
  /-- Laminarity: no two caps have crossing bottom intervals. -/
  caps_laminar : ∀ k₁ k₂ : Fin u, ∀ j₁ (hj₁ : j₁ < (chains k₁).length) j₂ (hj₂ : j₂ < (chains k₂).length),
    (k₁ ≠ k₂ ∨ j₁ ≠ j₂) →
    let s₁ := (chains k₁)[j₁]'hj₁
    let s₂ := (chains k₂)[j₂]'hj₂
    s₁.isCap = true → s₂.isCap = true →
    let l₁ := min s₁.startPos s₁.endPos
    let r₁ := max s₁.startPos s₁.endPos
    let l₂ := min s₂.startPos s₂.endPos
    let r₂ := max s₂.startPos s₂.endPos
    ¬ (l₁ < l₂ ∧ l₂ < r₁ ∧ r₁ < r₂)

private theorem isGridWalk_reverse {R C : ℕ} {W : List (ℕ × ℕ)} (hW : IsGridWalk R C W) :
    IsGridWalk R C W.reverse := by
  refine ⟨by simp [hW.1], fun x hx => hW.2.1 x (List.mem_reverse.mp hx), fun i hi => ?_⟩
  rw [List.getElem_reverse, List.getElem_reverse]
  have hi' : i + 1 < W.length := by simpa using hi
  have hadj := hW.2.2 (W.length - 1 - (i + 1)) (by wr_omega)
  have hidx : W.length - 1 - (i + 1) + 1 = W.length - 1 - i := by wr_omega
  simp only [hidx] at hadj
  rcases hadj with ⟨a, b | b⟩ | ⟨a, b | b⟩
  · exact Or.inl ⟨a.symm, Or.inr b⟩
  · exact Or.inl ⟨a.symm, Or.inl b⟩
  · exact Or.inr ⟨a.symm, Or.inr b⟩
  · exact Or.inr ⟨a.symm, Or.inl b⟩

private theorem firstLastOrigIdx_props {S : Society} (hS : S.IsValid) {m r₁ r₂ : ℕ} {P : Path}
    (hP : P.IsPathIn (augGridGraph S m)
      {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    (hf : P.first = augTermVert S.graph.n m S.sites.length r₁)
    (hl : P.last = augTermVert S.graph.n m S.sites.length r₂)
    (hex : ∃ i, ∃ hi : i < P.verts.length, P.verts[i]'hi < S.graph.n) :
    let i1 := firstOrigIdx S P
    let i2 := lastOrigIdx S P
    0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
    P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
    P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
    P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
    (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
    (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0) := by
  obtain ⟨hi1_lt, hi1_v, hi1_bef⟩ := firstOrigIdx_spec hex
  obtain ⟨hi2_lt, hi2_v, hi2_aft⟩ := lastOrigIdx_spec hex
  have hi1_pos : 0 < firstOrigIdx S P := by
    by_contra h0
    have h0' : firstOrigIdx S P = 0 := by wr_omega
    have hfe : P.verts[firstOrigIdx S P]'hi1_lt = P.first := by
      have : P.verts[firstOrigIdx S P]'hi1_lt = P.verts[0]'(by wr_omega) := by congr 1
      rw [this, path_verts_zero_eq_first (by wr_omega)]
    rw [hfe, hf] at hi1_v; unfold augTermVert at hi1_v; wr_omega
  have hi2_end : lastOrigIdx S P + 1 < P.verts.length := by
    by_contra h0
    have h0' : lastOrigIdx S P = P.verts.length - 1 := by wr_omega
    have hle : P.verts[lastOrigIdx S P]'hi2_lt = P.last := by
      have : P.verts[lastOrigIdx S P]'hi2_lt = P.verts[P.verts.length - 1]'(by wr_omega) := by congr 1
      rw [this, path_verts_last_eq_last hP.1]
    rw [hle, hl] at hi2_v; unfold augTermVert at hi2_v; wr_omega
  have hi1_le_i2 : firstOrigIdx S P ≤ lastOrigIdx S P := by
    by_contra hgt; have := hi2_aft (firstOrigIdx S P) hi1_lt (by wr_omega); wr_omega
  have hPe := hP.2.2.1
  have he1_ge : S.graph.m ≤ P.edges[firstOrigIdx S P - 1]'(by wr_omega) :=
    edge_ge_of_vert_ge hS hP (by wr_omega) (Or.inl (hi1_bef (firstOrigIdx S P - 1) (by wr_omega) (by wr_omega)))
  obtain ⟨he1_m, _, he1_join⟩ := hP.2.2.2.2 ⟨firstOrigIdx S P - 1, by wr_omega⟩
  have he1_m' : P.edges[firstOrigIdx S P - 1]'(by wr_omega) < (augGridGraph S m).m := he1_m
  have he1_join' : Joins ((augGridGraph S m).edges[P.edges[firstOrigIdx S P - 1]'(by wr_omega)]'he1_m')
      (P.verts.getD (firstOrigIdx S P - 1) 0) (P.verts.getD (firstOrigIdx S P - 1 + 1) 0) := he1_join
  have hed1 := augGridGraph_nonOrig_edge hS he1_ge he1_m'
  have hsub1 : firstOrigIdx S P - 1 + 1 = firstOrigIdx S P := by wr_omega
  rw [List.getD_eq_getElem _ _ (by wr_omega), hsub1, List.getD_eq_getElem _ _ hi1_lt] at he1_join'
  have ⟨hs1, hprev1⟩ : P.verts[firstOrigIdx S P]'hi1_lt ∈ S.sites ∧
      P.verts[firstOrigIdx S P - 1]'(by wr_omega) =
        augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts[firstOrigIdx S P]'hi1_lt)) := by
    rcases he1_join' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2' : ((augGridGraph S m).edges[P.edges[firstOrigIdx S P - 1]'(by wr_omega)]'he1_m').2 < S.graph.n := by
        rw [h2]; exact hi1_v
      obtain ⟨hs, hbot⟩ := hed1.2.2.2.2.1 h2'
      rw [h2] at hs; rw [h1, h2] at hbot; exact ⟨hs, hbot⟩
    · exact (hed1.2.2.2.1 (h1 ▸ hi1_v)).elim
  have he2_ge : S.graph.m ≤ P.edges[lastOrigIdx S P]'(by wr_omega) :=
    edge_ge_of_vert_ge hS hP (by wr_omega) (Or.inr (hi2_aft (lastOrigIdx S P + 1) (by wr_omega) (by wr_omega)))
  obtain ⟨he2_m, _, he2_join⟩ := hP.2.2.2.2 ⟨lastOrigIdx S P, by wr_omega⟩
  have he2_m' : P.edges[lastOrigIdx S P]'(by wr_omega) < (augGridGraph S m).m := he2_m
  have he2_join' : Joins ((augGridGraph S m).edges[P.edges[lastOrigIdx S P]'(by wr_omega)]'he2_m')
      (P.verts.getD (lastOrigIdx S P) 0) (P.verts.getD (lastOrigIdx S P + 1) 0) := he2_join
  have hed2 := augGridGraph_nonOrig_edge hS he2_ge he2_m'
  rw [List.getD_eq_getElem _ _ hi2_lt, List.getD_eq_getElem _ _ (by wr_omega)] at he2_join'
  have ⟨hs2, hnext2⟩ : P.verts[lastOrigIdx S P]'hi2_lt ∈ S.sites ∧
      P.verts[lastOrigIdx S P + 1]'(by wr_omega) =
        augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts[lastOrigIdx S P]'hi2_lt)) := by
    rcases he2_join' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hed2.2.2.2.1 (h1 ▸ hi2_v)).elim
    · have h2' : ((augGridGraph S m).edges[P.edges[lastOrigIdx S P]'(by wr_omega)]'he2_m').2 < S.graph.n := by
        rw [h2]; exact hi2_v
      obtain ⟨hs, hbot⟩ := hed2.2.2.2.2.1 h2'
      rw [h2] at hs; rw [h1, h2] at hbot; exact ⟨hs, hbot⟩
  have hi1_lt_i2 : firstOrigIdx S P < lastOrigIdx S P := by
    by_contra hge
    have heq : firstOrigIdx S P = lastOrigIdx S P := by wr_omega
    have hv_eq : P.verts[firstOrigIdx S P - 1]'(by wr_omega) = P.verts[lastOrigIdx S P + 1]'(by wr_omega) := by
      rw [hprev1, hnext2]; congr 2; simp [heq]
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp hv_eq
    wr_omega
  refine ⟨hi1_pos, hi1_lt_i2, hi2_end, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [List.getD_eq_getElem _ _ hi1_lt]
  · rwa [List.getD_eq_getElem _ _ hi2_lt]
  · rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hi1_lt]
  · rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hi2_lt]
  · intro j hj; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hi1_bef j (by wr_omega) hj
  · intro j hj1 hj2; rw [List.getD_eq_getElem _ _ hj2]; exact hi2_aft j hj2 hj1

private theorem siteIndicesIn_props {S : Society} {P : Path} {i1 i2 : ℕ}
    (hlt : i1 < i2) (_hi2 : i2 < P.verts.length)
    (hs1 : P.verts.getD i1 0 ∈ S.sites) (hs2 : P.verts.getD i2 0 ∈ S.sites) :
    let idxs := siteIndicesIn S P i1 i2
    2 ≤ idxs.length ∧
    idxs.Pairwise (· < ·) ∧
    idxs.getD 0 0 = i1 ∧
    idxs.getD (idxs.length - 1) 0 = i2 ∧
    (∀ i, i ∈ idxs ↔ i1 ≤ i ∧ i ≤ i2 ∧ P.verts.getD i 0 ∈ S.sites) := by
  let idxs := siteIndicesIn S P i1 i2
  have hmem : ∀ i, i ∈ idxs ↔ i1 ≤ i ∧ i ≤ i2 ∧ P.verts.getD i 0 ∈ S.sites := by
    intro i
    simp only [idxs, siteIndicesIn, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hi_lt, hi1, hs⟩; exact ⟨hi1, by wr_omega, hs⟩
    · rintro ⟨hi1, hi2', hs⟩; exact ⟨by wr_omega, hi1, hs⟩
  have hpw : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hi1_mem : i1 ∈ idxs := (hmem i1).mpr ⟨le_rfl, le_of_lt hlt, hs1⟩
  have hi2_mem : i2 ∈ idxs := (hmem i2).mpr ⟨le_of_lt hlt, le_rfl, hs2⟩
  have hlen2 : 2 ≤ idxs.length := by
    obtain ⟨a, ha, hga⟩ := List.mem_iff_getElem.mp hi1_mem
    obtain ⟨b, hb, hgb⟩ := List.mem_iff_getElem.mp hi2_mem
    have hne : a ≠ b := fun h => by subst a; have : i1 = i2 := hga.symm.trans hgb; wr_omega
    wr_omega
  have hhead : idxs.getD 0 0 = i1 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have h0_ge : i1 ≤ idxs[0]'(by wr_omega) := ((hmem _).mp (List.getElem_mem _)).1
    obtain ⟨a, ha, hga⟩ := List.mem_iff_getElem.mp hi1_mem
    by_cases ha0 : a = 0
    · subst ha0; exact hga
    · have := List.pairwise_iff_getElem.mp hpw 0 a (by wr_omega) ha (by wr_omega)
      rw [hga] at this; wr_omega
  have hlast : idxs.getD (idxs.length - 1) 0 = i2 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have hL_le : idxs[idxs.length - 1]'(by wr_omega) ≤ i2 := ((hmem _).mp (List.getElem_mem _)).2.1
    obtain ⟨a, ha, hga⟩ := List.mem_iff_getElem.mp hi2_mem
    by_cases haL : a = idxs.length - 1
    · subst haL; exact hga
    · have := List.pairwise_iff_getElem.mp hpw a (idxs.length - 1) ha (by wr_omega) (by wr_omega)
      rw [hga] at this; wr_omega
  exact ⟨hlen2, hpw, hhead, hlast, hmem⟩

private theorem splitPathSegs_props {S : Society} (hS : S.IsValid) {m k : ℕ} {P : Path}
    (hP : P.IsPathIn (augGridGraph S m)
      {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    {i1 i2 : ℕ} (hlt : i1 < i2) (hi2 : i2 < P.verts.length)
    (hs1 : P.verts.getD i1 0 ∈ S.sites) (hs2 : P.verts.getD i2 0 ∈ S.sites)
    {j : ℕ} (hj : j < (splitPathSegs S k P i1 i2).length) :
    let s := (splitPathSegs S k P i1 i2)[j]'hj
    s.pathIdx = k ∧ s.lo < s.hi ∧ s.hi < P.verts.length ∧
    s.startPos < S.sites.length ∧ s.endPos < S.sites.length ∧
    P.verts.getD s.lo 0 = S.sites.getD s.startPos 0 ∧
    P.verts.getD s.hi 0 = S.sites.getD s.endPos 0 ∧
    (∀ t, s.lo < t → t < s.hi → P.verts.getD t 0 ∉ S.sites) ∧
    (s.isCap = true →
      (∀ t, s.lo ≤ t → t < s.hi → S.graph.m ≤ P.edges.getD t 0) ∧
      (∀ t, s.lo < t → t < s.hi → S.graph.n ≤ P.verts.getD t 0) ∧
      P.verts.getD (s.lo + 1) 0 = augGridVert S.graph.n S.sites.length 0 s.startPos ∧
      P.verts.getD (s.hi - 1) 0 = augGridVert S.graph.n S.sites.length 0 s.endPos) ∧
    (s.isCap = false →
      (∀ t, s.lo ≤ t → t < s.hi → P.edges.getD t 0 < S.graph.m) ∧
      (∀ t, s.lo ≤ t → t ≤ s.hi → P.verts.getD t 0 < S.graph.n)) := by
  have hPe := hP.2.2.1
  have hsp := siteIndicesIn_props hlt hi2 hs1 hs2
  let idxs := siteIndicesIn S P i1 i2
  have hidxs_len : 2 ≤ idxs.length := hsp.1
  have hidxs_pw : idxs.Pairwise (· < ·) := hsp.2.1
  have hj' : j < idxs.length - 1 := by simpa [splitPathSegs, idxs] using hj
  have hs_eq : (splitPathSegs S k P i1 i2)[j]'hj =
      { pathIdx := k, lo := idxs[j]'(by wr_omega), hi := idxs[j + 1]'(by wr_omega),
        startPos := S.sites.idxOf (P.verts.getD (idxs[j]'(by wr_omega)) 0),
        endPos := S.sites.idxOf (P.verts.getD (idxs[j + 1]'(by wr_omega)) 0),
        isCap := decide (S.graph.m ≤ P.edges.getD (idxs[j]'(by wr_omega)) 0) } := by
    simp only [splitPathSegs, List.getElem_map, List.getElem_range]
    change PathSeg.mk k (idxs.getD j 0) (idxs.getD (j + 1) 0) _ _ _ = _
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  wr_set s := (splitPathSegs S k P i1 i2)[j]'hj
  have hlo_mem : s.lo ∈ idxs := by rw [hs_eq]; exact List.getElem_mem (by wr_omega)
  have hhi_mem : s.hi ∈ idxs := by rw [hs_eq]; exact List.getElem_mem (by wr_omega)
  have hlo_lt : s.lo < s.hi := by
    rw [hs_eq]; exact List.pairwise_iff_getElem.mp hidxs_pw j (j + 1) (by wr_omega) (by wr_omega) (by wr_omega)
  have hlo_props := (hsp.2.2.2.2 s.lo).mp hlo_mem
  have hhi_props := (hsp.2.2.2.2 s.hi).mp hhi_mem
  have hhi_lt : s.hi < P.verts.length := by wr_omega
  have hsp_eq : s.startPos = S.sites.idxOf (P.verts.getD s.lo 0) := by rw [hs_eq]
  have hep_eq : s.endPos = S.sites.idxOf (P.verts.getD s.hi 0) := by rw [hs_eq]
  have hsp_lt : s.startPos < S.sites.length := hsp_eq ▸ List.idxOf_lt_length_of_mem hlo_props.2.2
  have hep_lt : s.endPos < S.sites.length := hep_eq ▸ List.idxOf_lt_length_of_mem hhi_props.2.2
  have hlo_site : P.verts.getD s.lo 0 = S.sites.getD s.startPos 0 := by
    rw [hsp_eq, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hlo_props.2.2)]
    exact (List.getElem_idxOf _).symm
  have hhi_site : P.verts.getD s.hi 0 = S.sites.getD s.endPos 0 := by
    rw [hep_eq, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hhi_props.2.2)]
    exact (List.getElem_idxOf _).symm
  have hno_site : ∀ t, s.lo < t → t < s.hi → P.verts.getD t 0 ∉ S.sites := by
    intro t ht1 ht2 hts
    have ht_mem : t ∈ idxs := (hsp.2.2.2.2 t).mpr ⟨by wr_omega, by wr_omega, hts⟩
    obtain ⟨a, ha, hga⟩ := List.mem_iff_getElem.mp ht_mem
    have ha_gt : j < a := by
      by_contra hle
      rcases eq_or_lt_of_le (show a ≤ j by wr_omega) with rfl | hlt'
      · rw [hs_eq] at ht1; dsimp only at ht1; rw [hga] at ht1; wr_omega
      · have := List.pairwise_iff_getElem.mp hidxs_pw a j ha (by wr_omega) hlt'
        rw [hs_eq] at ht1; dsimp only at ht1; rw [hga] at this; wr_omega
    have ha_lt : a < j + 1 := by
      by_contra hge
      rcases eq_or_lt_of_le (show j + 1 ≤ a by wr_omega) with rfl | hlt'
      · rw [hs_eq] at ht2; dsimp only at ht2; rw [hga] at ht2; wr_omega
      · have := List.pairwise_iff_getElem.mp hidxs_pw (j + 1) a (by wr_omega) ha hlt'
        rw [hs_eq] at ht2; dsimp only at ht2; rw [hga] at this; wr_omega
    wr_omega
  have hno_cross : ∀ t, s.lo < t → t < s.hi →
      (P.verts.getD t 0 < S.graph.n ↔ P.verts.getD (s.lo + 1) 0 < S.graph.n) := by
    intro t ht1 ht2
    have hstep : ∀ d, s.lo + 1 + d < s.hi →
        (P.verts.getD (s.lo + 1 + d) 0 < S.graph.n ↔ P.verts.getD (s.lo + 1) 0 < S.graph.n) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        rw [← ih (by wr_omega)]
        obtain ⟨hgm, _, hjoin⟩ := hP.2.2.2.2 ⟨s.lo + 1 + d, by wr_omega⟩
        have hgm' : P.edges[s.lo + 1 + d]'(by wr_omega) < (augGridGraph S m).m := hgm
        have hadd : s.lo + 1 + (d + 1) = s.lo + 1 + d + 1 := by wr_omega
        rw [hadd]
        by_cases he : P.edges[s.lo + 1 + d]'(by wr_omega) < S.graph.m
        · have hed := augGridGraph_edge_orig_eq (S := S) (m := m) he hgm'
          have hjoin' : Joins (S.graph.edge ⟨P.edges[s.lo + 1 + d]'(by wr_omega), he⟩)
              (P.verts.getD (s.lo + 1 + d) 0) (P.verts.getD (s.lo + 1 + d + 1) 0) := hed ▸ hjoin
          change Joins (S.graph.edges[P.edges[s.lo + 1 + d]'(by wr_omega)]'he)
              (P.verts.getD (s.lo + 1 + d) 0) (P.verts.getD (s.lo + 1 + d + 1) 0) at hjoin'
          have hbnd := hS.1 _ (List.getElem_mem he)
          rcases hjoin' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> exact ⟨fun _ => by wr_omega, fun _ => by wr_omega⟩
        · have hjoin' : Joins ((augGridGraph S m).edges[P.edges[s.lo + 1 + d]'(by wr_omega)]'hgm')
              (P.verts.getD (s.lo + 1 + d) 0) (P.verts.getD (s.lo + 1 + d + 1) 0) := hjoin
          have hed := augGridGraph_nonOrig_edge hS (by wr_omega) hgm'
          have ha_ns : P.verts.getD (s.lo + 1 + d) 0 ∉ S.sites := hno_site _ (by wr_omega) (by wr_omega)
          have hb_ns : P.verts.getD (s.lo + 1 + d + 1) 0 ∉ S.sites := hno_site _ (by wr_omega) (by wr_omega)
          have hnot_a : ¬ P.verts.getD (s.lo + 1 + d) 0 < S.graph.n := fun h => by
            rcases hjoin' with ⟨h1', _⟩ | ⟨_, h2'⟩
            · exact hed.2.2.2.1 (h1'.symm ▸ h)
            · exact ha_ns (h2' ▸ (hed.2.2.2.2.1 (h2'.symm ▸ h)).1)
          have hnot_b : ¬ P.verts.getD (s.lo + 1 + d + 1) 0 < S.graph.n := fun h => by
            rcases hjoin' with ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact hb_ns (h2' ▸ (hed.2.2.2.2.1 (h2'.symm ▸ h)).1)
            · exact hed.2.2.2.1 (h1'.symm ▸ h)
          exact ⟨fun h => (hnot_b h).elim, fun h => (hnot_a h).elim⟩
    have hEq : s.lo + 1 + (t - (s.lo + 1)) = t := by wr_omega
    simpa [hEq] using hstep (t - (s.lo + 1)) (by wr_omega)
  have hisCap_eq : s.isCap = decide (S.graph.m ≤ P.edges.getD s.lo 0) := by rw [hs_eq]
  refine ⟨by rw [hs_eq], hlo_lt, hhi_lt, hsp_lt, hep_lt, hlo_site, hhi_site, hno_site, ?_, ?_⟩
  · intro hcap
    have hge0_d : S.graph.m ≤ P.edges.getD s.lo 0 := of_decide_eq_true (hisCap_eq ▸ hcap)
    have hge0 : S.graph.m ≤ P.edges[s.lo]'(by wr_omega) := by
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hge0_d
    obtain ⟨he0_m, _, he0_join⟩ := hP.2.2.2.2 ⟨s.lo, by wr_omega⟩
    have he0_m' : P.edges[s.lo]'(by wr_omega) < (augGridGraph S m).m := he0_m
    have he0_join' : Joins ((augGridGraph S m).edges[P.edges[s.lo]'(by wr_omega)]'he0_m')
        (P.verts.getD s.lo 0) (P.verts.getD (s.lo + 1) 0) := he0_join
    have hed0 := augGridGraph_nonOrig_edge hS hge0 he0_m'
    have hv_lo_lt : P.verts.getD s.lo 0 < S.graph.n := hS.2.2 _ hlo_props.2.2
    have hv_lo1 : P.verts.getD (s.lo + 1) 0 = augGridVert S.graph.n S.sites.length 0 s.startPos := by
      rw [hsp_eq]
      rcases he0_join' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact (hed0.2.2.2.1 (h1' ▸ hv_lo_lt)).elim
      · have h2 := (hed0.2.2.2.2.1 (h2' ▸ hv_lo_lt)).2
        rwa [h1', h2'] at h2
    have hv_lo1_ge : S.graph.n ≤ P.verts.getD (s.lo + 1) 0 := by
      rw [hv_lo1]; unfold augGridVert; wr_omega
    have hall_ge : ∀ t, s.lo < t → t < s.hi → S.graph.n ≤ P.verts.getD t 0 := by
      intro t ht1 ht2; have := hno_cross t ht1 ht2; wr_omega
    have hall_e : ∀ t, s.lo ≤ t → t < s.hi → S.graph.m ≤ P.edges.getD t 0 := by
      intro t ht1 ht2
      by_cases hteq : t = s.lo
      · subst hteq; exact hge0_d
      · rw [List.getD_eq_getElem _ _ (by wr_omega)]
        have hgt := hall_ge t (by wr_omega) ht2
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at hgt
        exact edge_ge_of_vert_ge hS hP (by wr_omega) (Or.inl hgt)
    have hv_hi1 : P.verts.getD (s.hi - 1) 0 = augGridVert S.graph.n S.sites.length 0 s.endPos := by
      have hge_last := hall_e (s.hi - 1) (by wr_omega) (by wr_omega)
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hge_last
      obtain ⟨hel_m, _, hel_join⟩ := hP.2.2.2.2 ⟨s.hi - 1, by wr_omega⟩
      have hel_m' : P.edges[s.hi - 1]'(by wr_omega) < (augGridGraph S m).m := hel_m
      have hel_join' : Joins ((augGridGraph S m).edges[P.edges[s.hi - 1]'(by wr_omega)]'hel_m')
          (P.verts.getD (s.hi - 1) 0) (P.verts.getD (s.hi - 1 + 1) 0) := hel_join
      have hedl := augGridGraph_nonOrig_edge hS hge_last hel_m'
      have hsub : s.hi - 1 + 1 = s.hi := by wr_omega
      rw [hsub] at hel_join'
      have hv_hi_lt : P.verts.getD s.hi 0 < S.graph.n := hS.2.2 _ hhi_props.2.2
      rw [hep_eq]
      rcases hel_join' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have h2 := (hedl.2.2.2.2.1 (h2' ▸ hv_hi_lt)).2
        rwa [h1', h2'] at h2
      · exact (hedl.2.2.2.1 (h1' ▸ hv_hi_lt)).elim
    exact ⟨hall_e, hall_ge, hv_lo1, hv_hi1⟩
  · intro hncap
    have hlt0_d : P.edges.getD s.lo 0 < S.graph.m := by
      have hne : ¬ (S.graph.m ≤ P.edges.getD s.lo 0) := by
        intro h; have := decide_eq_true h; rw [← hisCap_eq, hncap] at this; exact Bool.false_ne_true this
      wr_omega
    have hlt0 : P.edges[s.lo]'(by wr_omega) < S.graph.m := by
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hlt0_d
    obtain ⟨he0_m, _, he0_join⟩ := hP.2.2.2.2 ⟨s.lo, by wr_omega⟩
    have he0_m' : P.edges[s.lo]'(by wr_omega) < (augGridGraph S m).m := he0_m
    have hed0 := augGridGraph_edge_orig_eq (S := S) (m := m) hlt0 he0_m'
    have he0_join' : Joins (S.graph.edge ⟨P.edges[s.lo]'(by wr_omega), hlt0⟩)
        (P.verts.getD s.lo 0) (P.verts.getD (s.lo + 1) 0) := hed0 ▸ he0_join
    change Joins (S.graph.edges[P.edges[s.lo]'(by wr_omega)]'hlt0)
        (P.verts.getD s.lo 0) (P.verts.getD (s.lo + 1) 0) at he0_join'
    have hbnd0 := hS.1 _ (List.getElem_mem hlt0)
    have hv_lo1_lt : P.verts.getD (s.lo + 1) 0 < S.graph.n := by
      rcases he0_join' with ⟨_, h2'⟩ | ⟨h1', _⟩ <;> wr_omega
    have hall_v : ∀ t, s.lo ≤ t → t ≤ s.hi → P.verts.getD t 0 < S.graph.n := by
      intro t ht1 ht2
      by_cases h1' : t = s.lo
      · subst h1'; exact hS.2.2 _ hlo_props.2.2
      · by_cases h2' : t = s.hi
        · subst h2'; exact hS.2.2 _ hhi_props.2.2
        · exact (hno_cross t (by wr_omega) (by wr_omega)).mpr hv_lo1_lt
    have hall_e : ∀ t, s.lo ≤ t → t < s.hi → P.edges.getD t 0 < S.graph.m := by
      intro t ht1 ht2
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      by_contra hge
      obtain ⟨het_m, _, het_join⟩ := hP.2.2.2.2 ⟨t, by wr_omega⟩
      have het_m' : P.edges[t]'(by wr_omega) < (augGridGraph S m).m := het_m
      have het_join' : Joins ((augGridGraph S m).edges[P.edges[t]'(by wr_omega)]'het_m')
          (P.verts.getD t 0) (P.verts.getD (t + 1) 0) := het_join
      have hedt := augGridGraph_nonOrig_edge hS (by wr_omega) het_m'
      rcases het_join' with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact hedt.2.2.2.1 (h1' ▸ hall_v t ht1 (by wr_omega))
      · exact hedt.2.2.2.1 (h1' ▸ hall_v (t + 1) (by wr_omega) (by wr_omega))
    exact ⟨hall_e, hall_v⟩

/-- Helper: transferring crookedness of `M ∈ rotatedCrookedMatchings u` along a strictly monotone
map `tipPos : Fin (2 * u) → ℕ` into `S.sites`. -/
private theorem tips_crooked_of_strictMono {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 2 ≤ u)
    {M : List (ℕ × ℕ)} (hM : M ∈ rotatedCrookedMatchings u)
    (tipPos : Fin (2 * u) → ℕ)
    (htip_lt : ∀ r : Fin (2 * u), tipPos r < S.sites.length)
    (htip_mono : ∀ r₁ r₂ : Fin (2 * u), r₁ < r₂ → tipPos r₁ < tipPos r₂)
    (hM_len : M.length = u) (hM_pm : IsPartialMatching (2 * u) M) :
    IsCrookedPairing S.sites
      (List.ofFn fun k : Fin u =>
        let p := M[k.1]'(by wr_omega)
        let hp := hM_pm.1 p (List.getElem_mem (by wr_omega))
        (S.sites.getD (tipPos ⟨p.1, hp.1⟩) 0, S.sites.getD (tipPos ⟨p.2, hp.2.1⟩) 0)) := by
  let fTip : Fin (2 * u) → ℕ := fun r => S.sites.getD (tipPos r) 0
  have htip_sub : (List.ofFn fTip).Sublist S.sites := by
    have hsub_idx : (List.ofFn tipPos).Sublist (List.range S.sites.length) := by
      have haux : ∀ (l : List ℕ) (N : ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, x < N) →
          l.Sublist (List.range N) := by
        intro l N
        induction N generalizing l with
        | zero =>
          intro _ hlt; cases l with
          | nil => exact List.Sublist.slnil
          | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
        | succ N ih =>
          intro hpw hlt
          rw [List.range_succ]
          by_cases hmem : N ∈ l
          · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
            have hl2_nil : l2 = [] := by
              cases l2 with
              | nil => rfl
              | cons y ys =>
                have hltN := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 y List.mem_cons_self
                have hyN := hlt y (by simp)
                wr_omega
            subst hl2_nil
            have hl1_lt : ∀ x ∈ l1, x < N := fun x hx =>
              (List.pairwise_append.mp hpw).2.2 x hx N (by simp)
            have hl1_pw : l1.Pairwise (· < ·) := (List.pairwise_append.mp hpw).1
            exact (ih l1 hl1_pw hl1_lt).append (List.Sublist.refl [N])
          · have hlt' : ∀ x ∈ l, x < N := fun x hx => by
              have := hlt x hx; have : x ≠ N := fun h => hmem (h ▸ hx); wr_omega
            exact (ih l hpw hlt').trans (List.sublist_append_left _ _)
      apply haux
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn]
        exact htip_mono ⟨i, hi⟩ ⟨j, hj⟩ hij
      · intro x hx
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
        exact htip_lt r
    have hrange : (List.range S.sites.length).map (fun c => S.sites.getD c 0) = S.sites := by
      apply List.ext_getElem (by simp)
      intro i hi _; have hi' : i < S.sites.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem _ _ hi'
    rw [← hrange]
    have hmap_eq : List.ofFn fTip = (List.ofFn tipPos).map (fun c => S.sites.getD c 0) := by
      simp [fTip, List.map_ofFn, Function.comp_def]
    rw [hmap_eq]
    exact hsub_idx.map _
  obtain ⟨s, hs, π, hπ, rfl⟩ := (rotatedCrookedMatchings_spec M).mp hM
  let a : Fin u → ℕ := fun i => fTip ⟨(s + i.1) % (2 * u), Nat.mod_lt _ (by wr_omega)⟩
  let b : Fin u → ℕ := fun j => fTip ⟨(s + u + j.1) % (2 * u), Nat.mod_lt _ (by wr_omega)⟩
  let eπ : Equiv.Perm (Fin u) := listToPerm π hπ.1
  have hord : CyclicSublist (List.ofFn a ++ List.ofFn b) S.sites := by
    have hrot_eq : List.ofFn a ++ List.ofFn b = (List.ofFn fTip).rotate s := by
      apply List.ext_getElem (by simp; wr_omega)
      intro k hk _
      rw [List.getElem_rotate, List.getElem_ofFn]
      simp only [List.length_ofFn]
      by_cases hku : k < u
      · rw [List.getElem_append_left (by simp [hku]), List.getElem_ofFn]
        dsimp only [a]; congr 1; apply Fin.ext; dsimp only; congr 1; wr_omega
      · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn]
        simp only [List.length_ofFn, b]; congr 1; apply Fin.ext; dsimp only; congr 1; wr_omega
    rw [hrot_eq]
    exact (CyclicSublist.of_sublist htip_sub).rotate s
  have hbp : (List.ofFn fun k : Fin u =>
      let p := (rotPermToPairs u s π)[k.1]'(by wr_omega)
      let hp := hM_pm.1 p (List.getElem_mem (by wr_omega))
      (S.sites.getD (tipPos ⟨p.1, hp.1⟩) 0, S.sites.getD (tipPos ⟨p.2, hp.2.1⟩) 0)) =
      bijectionPairs a b eπ := by
    apply List.ext_getElem (by simp [bijectionPairs])
    intro k hk _
    have hku : k < u := by simpa using hk
    simp only [List.getElem_ofFn, bijectionPairs, a, b, eπ, listToPerm,
      rotPermToPairs, List.getElem_map, List.getElem_range]
    rfl
  rw [hbp]
  apply (isCrookedPairing_bijection_iff hu hS.2.1 a b hord eπ).mpr
  exact ⟨fun h => hπ.2.1 (congrArg Fin.val h), fun h => hπ.2.2 (congrArg Fin.val h)⟩

/-- Helper: a cap grid walk from `(0, sp + 1)` to `(0, ep + 1)` separates any bottom tip `(0, tp + 1)`
with `min sp ep < tp < max sp ep` from the left boundary `(r + 1, 0)`. -/
private theorem cap_walk_excludes_tip {m n sp ep tp r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hsp : sp < n) (hep : ep < n) (hr : r < m)
    {Wcap Warm : List (ℕ × ℕ)} (hcap_ne : Wcap ≠ []) (harm_ne : Warm ≠ [])
    (hcap_w : IsGridWalk (m + 1) (n + 1) Wcap) (hcap_nd : Wcap.Nodup)
    (harm_w : IsGridWalk (m + 1) (n + 1) Warm)
    (hcap_s : Wcap[0]'(List.length_pos_of_ne_nil hcap_ne) = (0, sp + 1))
    (hcap_e : Wcap[Wcap.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hcap_ne) Nat.one_pos) = (0, ep + 1))
    (harm_s : Warm[0]'(List.length_pos_of_ne_nil harm_ne) = (r + 1, 0))
    (harm_e : Warm[Warm.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil harm_ne) Nat.one_pos) = (0, tp + 1))
    (hdisj : ∀ x ∈ Wcap, x ∉ Warm) :
    ¬ (min sp ep < tp ∧ tp < max sp ep) := by
  rintro ⟨h1', h2'⟩
  let W₁ := if sp < ep then Wcap else Wcap.reverse
  have hW1_walk : IsGridWalk (m + 1) (n + 1) W₁ := by
    dsimp only [W₁]; split_ifs; exact hcap_w; exact isGridWalk_reverse hcap_w
  have hW1_nd : W₁.Nodup := by
    dsimp only [W₁]; split_ifs; exact hcap_nd; exact List.nodup_reverse.mpr hcap_nd
  have hW1_s : W₁[0]'(List.length_pos_of_ne_nil hW1_walk.1) = (0, min sp ep + 1) := by
    dsimp only [W₁]; split_ifs with hlt
    · rw [Nat.min_eq_left (le_of_lt hlt)]; exact hcap_s
    · rw [Nat.min_eq_right (by wr_omega), List.getElem_reverse]; simpa using hcap_e
  have hW1_e : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW1_walk.1) Nat.one_pos) = (0, max sp ep + 1) := by
    dsimp only [W₁]; split_ifs with hlt
    · rw [Nat.max_eq_right (le_of_lt hlt)]; exact hcap_e
    · rw [Nat.max_eq_left (by wr_omega)]
      simp only [List.length_reverse, List.getElem_reverse, Nat.sub_self]
      exact hcap_s
  have hW2_walk : IsGridWalk (m + 1) (n + 1) Warm.reverse := isGridWalk_reverse harm_w
  have hW2_s : Warm.reverse[0]'(List.length_pos_of_ne_nil hW2_walk.1) = (0, tp + 1) := by
    rw [List.getElem_reverse]; simpa using harm_e
  have hW2_e : Warm.reverse[Warm.reverse.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW2_walk.1) Nat.one_pos) = (r + 1, 0) := by
    simp only [List.length_reverse, List.getElem_reverse, Nat.sub_self]
    exact harm_s
  have hdisjW : ∀ x ∈ W₁, x ∉ Warm.reverse := fun x hx1 hx2 =>
    hdisj x (by dsimp only [W₁] at hx1; split_ifs at hx1; exact hx1; exact List.mem_reverse.mp hx1)
      (List.mem_reverse.mp hx2)
  have hsep := grid_bottom_cap_separates (R := m + 1) (C := n + 1) (by wr_omega) (by wr_omega)
    hW1_walk hW1_nd hW2_walk hdisjW
    (x := min sp ep + 1) (y := max sp ep + 1) (z := tp + 1)
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    hW1_s hW1_e hW2_s hW2_e (Or.inl ⟨by wr_omega, by wr_omega, rfl⟩)
  wr_omega

/-- Helper: two disjoint bottom-to-bottom cap grid walks have laminar bottom intervals. -/
private theorem cap_walks_laminar {m n sp1 ep1 sp2 ep2 : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (_hsp1 : sp1 < n) (_hep1 : ep1 < n) (hsp2 : sp2 < n) (hep2 : ep2 < n)
    {Wc1 Wc2 : List (ℕ × ℕ)} (h1_ne : Wc1 ≠ []) (h2_ne : Wc2 ≠ [])
    (h1_w : IsGridWalk (m + 1) (n + 1) Wc1) (h1_nd : Wc1.Nodup)
    (h2_w : IsGridWalk (m + 1) (n + 1) Wc2)
    (h1_s : Wc1[0]'(List.length_pos_of_ne_nil h1_ne) = (0, sp1 + 1))
    (h1_e : Wc1[Wc1.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h1_ne) Nat.one_pos) = (0, ep1 + 1))
    (h2_s : Wc2[0]'(List.length_pos_of_ne_nil h2_ne) = (0, sp2 + 1))
    (h2_e : Wc2[Wc2.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h2_ne) Nat.one_pos) = (0, ep2 + 1))
    (hdisj : ∀ x ∈ Wc1, x ∉ Wc2) :
    ¬ (min sp1 ep1 < min sp2 ep2 ∧ min sp2 ep2 < max sp1 ep1 ∧ max sp1 ep1 < max sp2 ep2) := by
  rintro ⟨hl12, hl2r1, hr12⟩
  let W₁ := if sp1 < ep1 then Wc1 else Wc1.reverse
  let W₂ := if sp2 < ep2 then Wc2 else Wc2.reverse
  have hW1_walk : IsGridWalk (m + 1) (n + 1) W₁ := by dsimp only [W₁]; split_ifs; exact h1_w; exact isGridWalk_reverse h1_w
  have hW1_nd : W₁.Nodup := by dsimp only [W₁]; split_ifs; exact h1_nd; exact List.nodup_reverse.mpr h1_nd
  have hW2_walk : IsGridWalk (m + 1) (n + 1) W₂ := by dsimp only [W₂]; split_ifs; exact h2_w; exact isGridWalk_reverse h2_w
  have hW1_s : W₁[0]'(List.length_pos_of_ne_nil hW1_walk.1) = (0, min sp1 ep1 + 1) := by
    dsimp only [W₁]; split_ifs with hlt
    · rw [Nat.min_eq_left (le_of_lt hlt)]; exact h1_s
    · rw [Nat.min_eq_right (by wr_omega), List.getElem_reverse]; simpa using h1_e
  have hW1_e : W₁[W₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW1_walk.1) Nat.one_pos) = (0, max sp1 ep1 + 1) := by
    dsimp only [W₁]; split_ifs with hlt
    · rw [Nat.max_eq_right (le_of_lt hlt)]; exact h1_e
    · rw [Nat.max_eq_left (by wr_omega)]
      simp only [List.length_reverse, List.getElem_reverse, Nat.sub_self]
      exact h1_s
  have hW2_s : W₂[0]'(List.length_pos_of_ne_nil hW2_walk.1) = (0, min sp2 ep2 + 1) := by
    dsimp only [W₂]; split_ifs with hlt
    · rw [Nat.min_eq_left (le_of_lt hlt)]; exact h2_s
    · rw [Nat.min_eq_right (by wr_omega), List.getElem_reverse]; simpa using h2_e
  have hW2_e : W₂[W₂.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hW2_walk.1) Nat.one_pos) = (0, max sp2 ep2 + 1) := by
    dsimp only [W₂]; split_ifs with hlt
    · rw [Nat.max_eq_right (le_of_lt hlt)]; exact h2_e
    · rw [Nat.max_eq_left (by wr_omega)]
      simp only [List.length_reverse, List.getElem_reverse, Nat.sub_self]
      exact h2_s
  have hdisjW : ∀ x ∈ W₁, x ∉ W₂ := fun x hx1 hx2 =>
    hdisj x (by dsimp only [W₁] at hx1; split_ifs at hx1; exact hx1; exact List.mem_reverse.mp hx1)
      (by dsimp only [W₂] at hx2; split_ifs at hx2; exact hx2; exact List.mem_reverse.mp hx2)
  have hsep := grid_bottom_cap_separates (R := m + 1) (C := n + 1) (by wr_omega) (by wr_omega)
    hW1_walk hW1_nd hW2_walk hdisjW
    (x := min sp1 ep1 + 1) (y := max sp1 ep1 + 1) (z := min sp2 ep2 + 1)
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    hW1_s hW1_e hW2_s hW2_e (Or.inr ⟨rfl, by wr_omega, by wr_omega⟩)
  wr_omega

/-- Helper: a non-cap segment from `splitPathSegs` slices to a proper `G`-path. -/
private theorem nonCap_seg_proper {S : Society} (_hS : S.IsValid) {m : ℕ} {P : Path}
    (hP : P.IsPathIn (augGridGraph S m)
      {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    {s : PathSeg} (hlo_lt : s.lo < s.hi) (hhi_lt : s.hi < P.verts.length)
    (hno_site : ∀ t, s.lo < t → t < s.hi → P.verts.getD t 0 ∉ S.sites)
    (he_lt : ∀ t, s.lo ≤ t → t < s.hi → P.edges.getD t 0 < S.graph.m)
    (hv_lt : ∀ t, s.lo ≤ t → t ≤ s.hi → P.verts.getD t 0 < S.graph.n) :
    (slicePath P s.lo s.hi).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    ∀ v ∈ (slicePath P s.lo s.hi).inner, v ∉ S.sites := by
  have hsp := slicePath_isPathIn hP (le_of_lt hlo_lt) hhi_lt
  refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1, fun v hv => ?_, fun ⟨i, hi⟩ => ?_⟩, fun v hv => ?_⟩
  · obtain ⟨t, ht', ht1, ht2, rfl⟩ := (slicePath_mem_verts_iff (le_of_lt hlo_lt) hhi_lt).mp hv
    have hlt := hv_lt t ht1 ht2
    rwa [List.getD_eq_getElem _ _ ht'] at hlt
  · have hslen := slicePath_edges_length (P := P) (le_of_lt hlo_lt) (by have := hP.2.2.1; wr_omega)
    have hlt_pe : s.lo + i < P.edges.length := by have := hP.2.2.1; wr_omega
    have heq := slicePath_edges_getElem (P := P) (le_of_lt hlo_lt) (by have := hP.2.2.1; wr_omega) hi
    have hltm := he_lt (s.lo + i) (by wr_omega) (by wr_omega)
    rw [List.getD_eq_getElem _ _ hlt_pe] at hltm
    obtain ⟨hgm, _, hjoin⟩ := hsp.2.2.2.2 ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hgm hjoin ⊢
    have hltm' : (slicePath P s.lo s.hi).edges[i]'hi < S.graph.m := by rwa [heq]
    refine ⟨hltm', hltm', ?_⟩
    have hed := augGridGraph_edge_orig_eq (S := S) (m := m) hltm' hgm
    exact hed ▸ hjoin
  · obtain ⟨t, ht', ht1, ht2, rfl⟩ := (slicePath_mem_inner_iff (le_of_lt hlo_lt) hhi_lt).mp hv
    have hns := hno_site t ht1 ht2
    rwa [List.getD_eq_getElem _ _ ht'] at hns

/-- Helper: a cap segment from `splitPathSegs` maps to a simple grid walk between its two bottom
society vertex coordinates `(0, s.startPos + 1)` and `(0, s.endPos + 1)`. -/
private theorem cap_seg_gridWalk {S : Society} (hS : S.IsValid) {m : ℕ} {P : Path}
    (hP : P.IsPathIn (augGridGraph S m)
      {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    {s : PathSeg} (hlo_lt : s.lo < s.hi) (hhi_lt : s.hi < P.verts.length)
    (hsp_lt : s.startPos < S.sites.length) (hep_lt : s.endPos < S.sites.length)
    (hlo_site : P.verts.getD s.lo 0 = S.sites.getD s.startPos 0)
    (hhi_site : P.verts.getD s.hi 0 = S.sites.getD s.endPos 0)
    (he_ge : ∀ t, s.lo ≤ t → t < s.hi → S.graph.m ≤ P.edges.getD t 0) :
    let W := (slicePath P s.lo s.hi).verts.map (augCoord S m)
    ∃ hne : W ≠ [],
    IsGridWalk (m + 1) (S.sites.length + 1) W ∧ W.Nodup ∧
    (∀ v ∈ (slicePath P s.lo s.hi).verts, IsRectVert S m v) ∧
    W[0]'(List.length_pos_of_ne_nil hne) = (0, s.startPos + 1) ∧
    W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = (0, s.endPos + 1) := by
  have hnonG : ∀ t, s.lo ≤ t → (ht : t < s.hi) →
      S.graph.m ≤ P.edges[t]'(by have := hP.2.2.1; wr_omega) := fun t ht1 ht2 => by
    have h := he_ge t ht1 ht2
    rwa [List.getD_eq_getElem _ _ (by have := hP.2.2.1; wr_omega)] at h
  have hgw := slicePath_to_gridWalk hS hP hlo_lt hhi_lt hnonG
  refine ⟨hgw.1.1, hgw.1, hgw.2.1, hgw.2.2.1, ?_, ?_⟩
  · rw [hgw.2.2.2.1, ← List.getD_eq_getElem _ 0 (by wr_omega), hlo_site, augCoord_site hS m _ hsp_lt]
  · rw [hgw.2.2.2.2, ← List.getD_eq_getElem _ 0 hhi_lt, hhi_site, augCoord_site hS m _ hep_lt]

/-- Helper: an initial or reversed final arm of a path `P` maps to a simple grid walk from
`(r + 1, 0)` on the left boundary to `(0, tipPos + 1)` on the bottom boundary. -/
private theorem arm_gridWalk_aux {S : Society} (hS : S.IsValid) {m r : ℕ} (hr : r < m) {P : Path}
    (hP : P.IsPathIn (augGridGraph S m)
      {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    (hfl : let i1 := firstOrigIdx S P; let i2 := lastOrigIdx S P
      0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
      P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
      P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
      P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
      (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
      (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0))
    {b : Bool} (hend : if b then P.first = (augTerminals S m).getD r 0
      else P.last = (augTerminals S m).getD r 0) :
    let arm := if b then slicePath P 0 (firstOrigIdx S P)
               else (slicePath P (lastOrigIdx S P) (P.verts.length - 1)).reverse
    let tp := if b then S.sites.idxOf (P.verts.getD (firstOrigIdx S P) 0)
              else S.sites.idxOf (P.verts.getD (lastOrigIdx S P) 0)
    tp < S.sites.length ∧
    (let W := arm.verts.map (augCoord S m)
     ∃ hne : W ≠ [],
     IsGridWalk (m + 1) (S.sites.length + 1) W ∧ W.Nodup ∧
     (∀ v ∈ arm.verts, IsRectVert S m v) ∧
     W[0]'(List.length_pos_of_ne_nil hne) = (r + 1, 0) ∧
     W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = (0, tp + 1)) := by
  have hi1_pos : 0 < firstOrigIdx S P := hfl.1
  have hi1_lt_i2 : firstOrigIdx S P < lastOrigIdx S P := hfl.2.1
  have hi2_end : lastOrigIdx S P + 1 < P.verts.length := hfl.2.2.1
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hend ⊢
    have hsite : P.verts.getD (lastOrigIdx S P) 0 ∈ S.sites := hfl.2.2.2.2.1
    have hnonG : ∀ i, lastOrigIdx S P ≤ i → (hi' : i < P.verts.length - 1) →
        S.graph.m ≤ P.edges[i]'(by have := hP.2.2.1; wr_omega) := fun i hi1 hi2 => by
      have hge := hfl.2.2.2.2.2.2.2.2 (i + 1) (by wr_omega) (by wr_omega)
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hge
      exact edge_ge_of_vert_ge hS hP (by have := hP.2.2.1; wr_omega) (Or.inr hge)
    have hgw := slicePath_to_gridWalk hS hP (lo := lastOrigIdx S P) (hi := P.verts.length - 1) (by wr_omega) (by wr_omega) hnonG
    let W0 := (slicePath P (lastOrigIdx S P) (P.verts.length - 1)).verts.map (augCoord S m)
    have hmap_rev : ((slicePath P (lastOrigIdx S P) (P.verts.length - 1)).reverse.verts).map (augCoord S m) =
        W0.reverse := by simp [Path.reverse, W0, List.map_reverse]
    have hrev_walk := isGridWalk_reverse hgw.1
    refine ⟨List.idxOf_lt_length_of_mem hsite, hmap_rev ▸ hrev_walk.1, hmap_rev ▸ hrev_walk,
      hmap_rev ▸ List.nodup_reverse.mpr hgw.2.1,
      fun v hv => hgw.2.2.1 v (List.mem_reverse.mp hv), ?_, ?_⟩
    · have h0 : ((slicePath P (lastOrigIdx S P) (P.verts.length - 1)).reverse.verts.map (augCoord S m))[0]'(by rw [hmap_rev]; exact List.length_pos_of_ne_nil hrev_walk.1) =
          W0[W0.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hgw.1.1) Nat.one_pos) := by
        simp only [hmap_rev, List.getElem_reverse, Nat.sub_zero]
      rw [h0, hgw.2.2.2.2, path_verts_last_eq_last hP.1, hend, augTerminals_getD S m r hr, augCoord_term]
    · have hL : ((slicePath P (lastOrigIdx S P) (P.verts.length - 1)).reverse.verts.map (augCoord S m))[((slicePath P (lastOrigIdx S P) (P.verts.length - 1)).reverse.verts.map (augCoord S m)).length - 1]'(by rw [hmap_rev]; exact Nat.sub_lt (List.length_pos_of_ne_nil hrev_walk.1) Nat.one_pos) =
          W0[0]'(List.length_pos_of_ne_nil hgw.1.1) := by
        simp only [hmap_rev, List.length_reverse, List.getElem_reverse, Nat.sub_self]
      rw [hL, hgw.2.2.2.1, ← List.getD_eq_getElem _ 0 (by wr_omega)]
      have hvlt : P.verts.getD (lastOrigIdx S P) 0 < S.graph.n := hS.2.2 _ hsite
      dsimp only [augCoord]; simp only [hvlt, ↓reduceIte]
  · simp only [↓reduceIte] at hend ⊢
    have hsite : P.verts.getD (firstOrigIdx S P) 0 ∈ S.sites := hfl.2.2.2.1
    have hnonG : ∀ i, 0 ≤ i → (hi' : i < firstOrigIdx S P) →
        S.graph.m ≤ P.edges[i]'(by have := hP.2.2.1; wr_omega) := fun i _ hi' => by
      have hge := hfl.2.2.2.2.2.2.2.1 i hi'
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hge
      exact edge_ge_of_vert_ge hS hP (by have := hP.2.2.1; wr_omega) (Or.inl hge)
    have hgw := slicePath_to_gridWalk hS hP hi1_pos (by wr_omega) hnonG
    refine ⟨List.idxOf_lt_length_of_mem hsite, hgw.1.1, hgw.1, hgw.2.1, hgw.2.2.1, ?_, ?_⟩
    · rw [hgw.2.2.2.1, path_verts_zero_eq_first (by wr_omega), hend, augTerminals_getD S m r hr, augCoord_term]
    · rw [hgw.2.2.2.2, ← List.getD_eq_getElem _ 0 (by wr_omega)]
      have hvlt : P.verts.getD (firstOrigIdx S P) 0 < S.graph.n := hS.2.2 _ hsite
      dsimp only [augCoord]; simp only [hvlt, ↓reduceIte]

/-- Helper: on a single path `P` trimmed at `i1 = firstOrigIdx S P` and `i2 = lastOrigIdx S P`,
the first and last segments of `splitPathSegs` are non-caps, no two caps are adjacent, and
`lo`/`hi` are monotone along the chain. -/
private theorem single_chain_cap_structure {S : Society} (hS : S.IsValid) {m k : ℕ} {P : Path}
    (hP : P.IsPathIn (augGridGraph S m)
      {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    (hfl : let i1 := firstOrigIdx S P; let i2 := lastOrigIdx S P
      0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
      P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
      P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
      P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
      (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
      (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0)) :
    let c := splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P)
    ∃ hne : 0 < c.length,
      (c[0]'hne).lo = firstOrigIdx S P ∧
      (c[c.length - 1]'(Nat.sub_lt hne Nat.one_pos)).hi = lastOrigIdx S P ∧
      (c[0]'hne).isCap = false ∧
      (c[c.length - 1]'(Nat.sub_lt hne Nat.one_pos)).isCap = false ∧
      (∀ j (hj : j + 1 < c.length), (c[j]'(by wr_omega)).isCap = true → (c[j + 1]'hj).isCap = false) ∧
      (∀ j₁ (hj₁ : j₁ < c.length) j₂ (hj₂ : j₂ < c.length), j₁ < j₂ → (c[j₁]'hj₁).hi ≤ (c[j₂]'hj₂).lo) := by
  dsimp only
  have hsi := siteIndicesIn_props hfl.2.1 (by have := hfl.2.2.1; wr_omega) hfl.2.2.2.1 hfl.2.2.2.2.1
  have hclen : (splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P)).length =
      (siteIndicesIn S P (firstOrigIdx S P) (lastOrigIdx S P)).length - 1 := by
    simp [splitPathSegs]
  have hne : 0 < (splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P)).length := by
    have := hsi.1; wr_omega
  have hall := fun j (hj : j < (splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P)).length) =>
    splitPathSegs_props hS hP hfl.2.1 (by have := hfl.2.2.1; wr_omega) hfl.2.2.2.1 hfl.2.2.2.2.1 hj
  have hlo0 : ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[0]'hne).lo = firstOrigIdx S P := by
    simp only [splitPathSegs, List.getElem_map, List.getElem_range]; exact hsi.2.2.1
  have hhiL : ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[(splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P)).length - 1]'(Nat.sub_lt hne Nat.one_pos)).hi = lastOrigIdx S P := by
    simp only [splitPathSegs, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have hidx : (siteIndicesIn S P (firstOrigIdx S P) (lastOrigIdx S P)).length - 1 - 1 + 1 =
        (siteIndicesIn S P (firstOrigIdx S P) (lastOrigIdx S P)).length - 1 := by wr_omega
    rw [hidx]; exact hsi.2.2.2.1
  refine ⟨hne, hlo0, hhiL, ?_, ?_, ?_, ?_⟩
  · cases hcap : ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[0]'hne).isCap
    · rfl
    · exfalso
      have hval := hall 0 hne
      have hdich := hval.2.2.2.2.2.2.2.2.1 hcap
      have hv_eq : P.verts[firstOrigIdx S P - 1]'(by wr_omega) = P.verts[firstOrigIdx S P + 1]'(by wr_omega) := by
        rw [← List.getD_eq_getElem P.verts 0 (by wr_omega), ← List.getD_eq_getElem P.verts 0 (by wr_omega), hfl.2.2.2.2.2.1]
        have hsp_eq : ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[0]'hne).startPos =
            S.sites.idxOf (P.verts.getD (firstOrigIdx S P) 0) := by
          have hsite := hval.2.2.2.2.2.1; rw [hlo0] at hsite
          rw [hsite, List.getD_eq_getElem _ _ hval.2.2.2.1, hS.2.1.idxOf_getElem _ hval.2.2.2.1]
        have h2 := hdich.2.2.1; rw [hlo0, hsp_eq] at h2; exact h2.symm
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp hv_eq; wr_omega
  · have hjL := Nat.sub_lt hne Nat.one_pos
    cases hcap : ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[(splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P)).length - 1]'hjL).isCap
    · rfl
    · exfalso
      have hval := hall _ hjL
      have hdich := hval.2.2.2.2.2.2.2.2.1 hcap
      have hv_eq : P.verts[lastOrigIdx S P - 1]'(by wr_omega) = P.verts[lastOrigIdx S P + 1]'(by wr_omega) := by
        rw [← List.getD_eq_getElem P.verts 0 (by wr_omega), ← List.getD_eq_getElem P.verts 0 (by wr_omega), hfl.2.2.2.2.2.2.1]
        have hep_eq : ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[(splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P)).length - 1]'hjL).endPos =
            S.sites.idxOf (P.verts.getD (lastOrigIdx S P) 0) := by
          have hsite := hval.2.2.2.2.2.2.1; rw [hhiL] at hsite
          rw [hsite, List.getD_eq_getElem _ _ hval.2.2.2.2.1, hS.2.1.idxOf_getElem _ hval.2.2.2.2.1]
        have h2 := hdich.2.2.2; rw [hhiL, hep_eq] at h2; exact h2
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp hv_eq; wr_omega
  · intro j hj hcap1
    cases hcap2 : ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[j + 1]'hj).isCap
    · rfl
    · exfalso
      have hval1 := hall j (by wr_omega)
      have hval2 := hall (j + 1) hj
      have hch : ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[j]'(by wr_omega)).hi =
          ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[j + 1]'hj).lo ∧
          ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[j]'(by wr_omega)).endPos =
          ((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[j + 1]'hj).startPos := by
        simp [splitPathSegs]
      have hd1 := hval1.2.2.2.2.2.2.2.2.1 hcap1
      have hd2 := hval2.2.2.2.2.2.2.2.2.1 hcap2
      have hv_eq : P.verts[((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[j]'(by wr_omega)).hi - 1]'(by wr_omega) =
          P.verts[((splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P))[j + 1]'hj).lo + 1]'(by wr_omega) := by
        rw [← List.getD_eq_getElem P.verts 0 (by wr_omega), ← List.getD_eq_getElem P.verts 0 (by wr_omega),
          hd1.2.2.2, hd2.2.2.1, hch.2]
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp hv_eq; wr_omega
  · intro j₁ hj₁ j₂ hj₂ hlt
    have hj1' : j₁ < (siteIndicesIn S P (firstOrigIdx S P) (lastOrigIdx S P)).length - 1 := by wr_omega
    have hj2' : j₂ < (siteIndicesIn S P (firstOrigIdx S P) (lastOrigIdx S P)).length - 1 := by wr_omega
    simp only [splitPathSegs, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    rcases eq_or_lt_of_le (show j₁ + 1 ≤ j₂ by wr_omega) with rfl | hlt'
    · exact le_rfl
    · exact le_of_lt (List.pairwise_iff_getElem.mp hsi.2.1 (j₁ + 1) j₂ (by wr_omega) (by wr_omega) hlt')

/-- Helper: planar cap-arm and cap-cap separation properties from disjoint grid walks. -/
private theorem cap_geometry_from_walks {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 2 ≤ u)
    (h2u : 2 * u ≤ S.sites.length) {Ps : List Path}
    (chains : Fin u → List PathSeg) (hchains_ne : ∀ k : Fin u, 0 < (chains k).length)
    (armPath : Fin (2 * u) → Path) (tipPos : Fin (2 * u) → ℕ)
    (M : List (ℕ × ℕ)) (hM_len : M.length = u) (hM_pm : IsPartialMatching (2 * u) M)
    (hseg_val : ∀ k : Fin u, ∀ j (hj : j < (chains k).length),
      let s := (chains k)[j]'hj
      let P := Ps.getD k.1 ⟨[], []⟩
      s.pathIdx = k.1 ∧ s.lo < s.hi ∧ s.hi < P.verts.length ∧
      s.startPos < S.sites.length ∧ s.endPos < S.sites.length ∧
      P.verts.getD s.lo 0 = S.sites.getD s.startPos 0 ∧
      P.verts.getD s.hi 0 = S.sites.getD s.endPos 0)
    (htip_match : ∀ k : Fin u,
      ((chains k)[0]'(hchains_ne k)).startPos = tipPos ⟨(M[k.1]'(by wr_omega)).1, (hM_pm.1 _ (List.getElem_mem (by wr_omega))).1⟩ ∧
      ((chains k)[(chains k).length - 1]'(Nat.sub_lt (hchains_ne k) Nat.one_pos)).endPos =
        tipPos ⟨(M[k.1]'(by wr_omega)).2, (hM_pm.1 _ (List.getElem_mem (by wr_omega))).2.1⟩)
    (harm_props : ∀ r : Fin (2 * u),
      tipPos r < S.sites.length ∧
      (let W := (armPath r).verts.map (augCoord S (2 * u))
       ∃ hne : W ≠ [],
       IsGridWalk (2 * u + 1) (S.sites.length + 1) W ∧ W.Nodup ∧
       (∀ v ∈ (armPath r).verts, IsRectVert S (2 * u) v) ∧
       W[0]'(List.length_pos_of_ne_nil hne) = (r.1 + 1, 0) ∧
       W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = (0, tipPos r + 1)))
    (hcap_walk : ∀ k : Fin u, ∀ j (hj : j < (chains k).length),
      ((chains k)[j]'hj).isCap = true →
      let P := Ps.getD k.1 ⟨[], []⟩
      let s := (chains k)[j]'hj
      let W := (slicePath P s.lo s.hi).verts.map (augCoord S (2 * u))
      ∃ hne : W ≠ [],
      IsGridWalk (2 * u + 1) (S.sites.length + 1) W ∧ W.Nodup ∧
      (∀ v ∈ (slicePath P s.lo s.hi).verts, IsRectVert S (2 * u) v) ∧
      W[0]'(List.length_pos_of_ne_nil hne) = (0, s.startPos + 1) ∧
      W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = (0, s.endPos + 1))
    (hcap_disj_arm : ∀ k : Fin u, ∀ j (hj : j < (chains k).length),
      ((chains k)[j]'hj).isCap = true → ∀ r : Fin (2 * u),
      ∀ v ∈ (slicePath (Ps.getD k.1 ⟨[], []⟩) ((chains k)[j]'hj).lo ((chains k)[j]'hj).hi).verts,
        v ∉ (armPath r).verts)
    (hcap_disj_cap : ∀ k₁ k₂ : Fin u, ∀ j₁ (hj₁ : j₁ < (chains k₁).length) j₂ (hj₂ : j₂ < (chains k₂).length),
      (k₁ ≠ k₂ ∨ j₁ ≠ j₂) →
      ((chains k₁)[j₁]'hj₁).isCap = true → ((chains k₂)[j₂]'hj₂).isCap = true →
      ∀ v ∈ (slicePath (Ps.getD k₁.1 ⟨[], []⟩) ((chains k₁)[j₁]'hj₁).lo ((chains k₁)[j₁]'hj₁).hi).verts,
        v ∉ (slicePath (Ps.getD k₂.1 ⟨[], []⟩) ((chains k₂)[j₂]'hj₂).lo ((chains k₂)[j₂]'hj₂).hi).verts) :
    (∀ k₁ k₂ : Fin u, ∀ s ∈ chains k₂, s.isCap = true →
      let t1 := ((chains k₁)[0]'(hchains_ne k₁)).startPos
      let t2 := ((chains k₁)[(chains k₁).length - 1]'(Nat.sub_lt (hchains_ne k₁) Nat.one_pos)).endPos
      t1 ≠ s.startPos ∧ t1 ≠ s.endPos ∧ t2 ≠ s.startPos ∧ t2 ≠ s.endPos) ∧
    (∀ k₁ k₂ : Fin u, ∀ j₁ (hj₁ : j₁ < (chains k₁).length) j₂ (hj₂ : j₂ < (chains k₂).length),
      (k₁ ≠ k₂ ∨ j₁ ≠ j₂) →
      ((chains k₁)[j₁]'hj₁).isCap = true → ((chains k₂)[j₂]'hj₂).isCap = true →
      let s₁ := (chains k₁)[j₁]'hj₁
      let s₂ := (chains k₂)[j₂]'hj₂
      s₁.startPos ≠ s₂.startPos ∧ s₁.startPos ≠ s₂.endPos ∧
      s₁.endPos ≠ s₂.startPos ∧ s₁.endPos ≠ s₂.endPos) ∧
    (∀ k₁ k₂ : Fin u, ∀ s ∈ chains k₂, s.isCap = true →
      let t1 := ((chains k₁)[0]'(hchains_ne k₁)).startPos
      let t2 := ((chains k₁)[(chains k₁).length - 1]'(Nat.sub_lt (hchains_ne k₁) Nat.one_pos)).endPos
      ¬ (min s.startPos s.endPos < t1 ∧ t1 < max s.startPos s.endPos) ∧
      ¬ (min s.startPos s.endPos < t2 ∧ t2 < max s.startPos s.endPos)) ∧
    (∀ k₁ k₂ : Fin u, ∀ j₁ (hj₁ : j₁ < (chains k₁).length) j₂ (hj₂ : j₂ < (chains k₂).length),
      (k₁ ≠ k₂ ∨ j₁ ≠ j₂) →
      ((chains k₁)[j₁]'hj₁).isCap = true → ((chains k₂)[j₂]'hj₂).isCap = true →
      let s₁ := (chains k₁)[j₁]'hj₁
      let s₂ := (chains k₂)[j₂]'hj₂
      ¬ (min s₁.startPos s₁.endPos < min s₂.startPos s₂.endPos ∧
         min s₂.startPos s₂.endPos < max s₁.startPos s₁.endPos ∧
         max s₁.startPos s₁.endPos < max s₂.startPos s₂.endPos)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ s hs hcap
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    have htm := htip_match k₁
    have hmk := hM_pm.1 _ (List.getElem_mem (show k₁.1 < M.length by wr_omega))
    let r1 : Fin (2 * u) := ⟨(M[k₁.1]'(by wr_omega)).1, hmk.1⟩
    let r2 : Fin (2 * u) := ⟨(M[k₁.1]'(by wr_omega)).2, hmk.2.1⟩
    have hcheck : ∀ r : Fin (2 * u), tipPos r ≠ ((chains k₂)[j]'hj).startPos ∧
        tipPos r ≠ ((chains k₂)[j]'hj).endPos := by
      intro r
      have hdisj := hcap_disj_arm k₂ j hj hcap r
      obtain ⟨_, _, _, hcr, hcs, hce⟩ := hcap_walk k₂ j hj hcap
      obtain ⟨_, _, _, _, har, _, hae⟩ := harm_props r
      have hdisjW : ∀ x ∈ (slicePath (Ps.getD k₂.1 ⟨[], []⟩) ((chains k₂)[j]'hj).lo ((chains k₂)[j]'hj).hi).verts.map (augCoord S (2 * u)),
          x ∉ (armPath r).verts.map (augCoord S (2 * u)) := by
        intro x hx1 hx2
        obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨v2, hv2, heq⟩ := List.mem_map.mp hx2
        exact hdisj v1 hv1 (augCoord_injOn_rect hS (hcr v1 hv1) (har v2 hv2) heq.symm ▸ hv2)
      constructor <;> intro heq
      · exact hdisjW (0, ((chains k₂)[j]'hj).startPos + 1) (hcs ▸ List.getElem_mem _) (heq ▸ hae ▸ List.getElem_mem _)
      · exact hdisjW (0, ((chains k₂)[j]'hj).endPos + 1) (hce ▸ List.getElem_mem _) (heq ▸ hae ▸ List.getElem_mem _)
    dsimp only; rw [htm.1, htm.2]
    exact ⟨(hcheck r1).1, (hcheck r1).2, (hcheck r2).1, (hcheck r2).2⟩
  · intro k₁ k₂ j₁ hj₁ j₂ hj₂ hne hc1 hc2
    have hdisj := hcap_disj_cap k₁ k₂ j₁ hj₁ j₂ hj₂ hne hc1 hc2
    obtain ⟨_, _, _, hcr1, hcs1, hce1⟩ := hcap_walk k₁ j₁ hj₁ hc1
    obtain ⟨_, _, _, hcr2, hcs2, hce2⟩ := hcap_walk k₂ j₂ hj₂ hc2
    have hdisjW : ∀ x ∈ (slicePath (Ps.getD k₁.1 ⟨[], []⟩) ((chains k₁)[j₁]'hj₁).lo ((chains k₁)[j₁]'hj₁).hi).verts.map (augCoord S (2 * u)),
        x ∉ (slicePath (Ps.getD k₂.1 ⟨[], []⟩) ((chains k₂)[j₂]'hj₂).lo ((chains k₂)[j₂]'hj₂).hi).verts.map (augCoord S (2 * u)) := by
      intro x hx1 hx2
      obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨v2, hv2, heq⟩ := List.mem_map.mp hx2
      exact hdisj v1 hv1 (augCoord_injOn_rect hS (hcr1 v1 hv1) (hcr2 v2 hv2) heq.symm ▸ hv2)
    refine ⟨fun h => hdisjW _ (hcs1 ▸ List.getElem_mem _) (h ▸ hcs2 ▸ List.getElem_mem _),
      fun h => hdisjW _ (hcs1 ▸ List.getElem_mem _) (h ▸ hce2 ▸ List.getElem_mem _),
      fun h => hdisjW _ (hce1 ▸ List.getElem_mem _) (h ▸ hcs2 ▸ List.getElem_mem _),
      fun h => hdisjW _ (hce1 ▸ List.getElem_mem _) (h ▸ hce2 ▸ List.getElem_mem _)⟩
  · intro k₁ k₂ s hs hcap
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    have hval := hseg_val k₂ j hj
    have htm := htip_match k₁
    have hmk := hM_pm.1 _ (List.getElem_mem (show k₁.1 < M.length by wr_omega))
    let r1 : Fin (2 * u) := ⟨(M[k₁.1]'(by wr_omega)).1, hmk.1⟩
    let r2 : Fin (2 * u) := ⟨(M[k₁.1]'(by wr_omega)).2, hmk.2.1⟩
    have hcheck : ∀ r : Fin (2 * u), ¬ (min ((chains k₂)[j]'hj).startPos ((chains k₂)[j]'hj).endPos < tipPos r ∧
        tipPos r < max ((chains k₂)[j]'hj).startPos ((chains k₂)[j]'hj).endPos) := by
      intro r
      have hdisj := hcap_disj_arm k₂ j hj hcap r
      obtain ⟨hcne, hcw_w, hcw_nd, hcr, hcs, hce⟩ := hcap_walk k₂ j hj hcap
      obtain ⟨_, hane, haw_w, _, har, has, hae⟩ := harm_props r
      exact cap_walk_excludes_tip (by wr_omega) (by wr_omega) hval.2.2.2.1 hval.2.2.2.2.1 r.2
        hcne hane hcw_w hcw_nd haw_w hcs hce has hae (fun x hx1 hx2 => by
          obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨v2, hv2, heq⟩ := List.mem_map.mp hx2
          exact hdisj v1 hv1 (augCoord_injOn_rect hS (hcr v1 hv1) (har v2 hv2) heq.symm ▸ hv2))
    dsimp only; rw [htm.1, htm.2]
    exact ⟨hcheck r1, hcheck r2⟩
  · intro k₁ k₂ j₁ hj₁ j₂ hj₂ hne hc1 hc2
    have hdisj := hcap_disj_cap k₁ k₂ j₁ hj₁ j₂ hj₂ hne hc1 hc2
    obtain ⟨h1ne, hcw1_w, hcw1_nd, hcr1, hcs1, hce1⟩ := hcap_walk k₁ j₁ hj₁ hc1
    obtain ⟨h2ne, hcw2_w, _, hcr2, hcs2, hce2⟩ := hcap_walk k₂ j₂ hj₂ hc2
    have hval1 := hseg_val k₁ j₁ hj₁
    have hval2 := hseg_val k₂ j₂ hj₂
    exact cap_walks_laminar (by wr_omega) (by wr_omega)
      hval1.2.2.2.1 hval1.2.2.2.2.1 hval2.2.2.2.1 hval2.2.2.2.2.1
      h1ne h2ne hcw1_w hcw1_nd hcw2_w hcs1 hce1 hcs2 hce2 (fun x hx1 hx2 => by
        obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨v2, hv2, heq⟩ := List.mem_map.mp hx2
        exact hdisj v1 hv1 (augCoord_injOn_rect hS (hcr1 v1 hv1) (hcr2 v2 hv2) heq.symm ▸ hv2))

/-- Helper: cap-arm and cap-cap vertex disjointness from path disjointness and `no_adj_caps`. -/
private theorem cap_disj_aux {S : Society} {u : ℕ} {M : List (ℕ × ℕ)} (hM_len : M.length = u)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps)
    (chains : Fin u → List PathSeg) (hchains_ne : ∀ k : Fin u, 0 < (chains k).length)
    (owner : Fin (2 * u) → Fin u)
    (hfl : ∀ k : Fin u,
      let P := Ps.getD k.1 ⟨[], []⟩
      0 < firstOrigIdx S P ∧ firstOrigIdx S P < lastOrigIdx S P ∧
      lastOrigIdx S P + 1 < P.verts.length)
    (hseg_val : ∀ k : Fin u, ∀ j (hj : j < (chains k).length),
      let s := (chains k)[j]'hj
      s.lo < s.hi ∧ s.hi < (Ps.getD k.1 ⟨[], []⟩).verts.length)
    (hchain_first_lo : ∀ k : Fin u, ((chains k)[0]'(hchains_ne k)).lo = firstOrigIdx S (Ps.getD k.1 ⟨[], []⟩))
    (hchain_last_hi : ∀ k : Fin u,
      ((chains k)[(chains k).length - 1]'(Nat.sub_lt (hchains_ne k) Nat.one_pos)).hi =
        lastOrigIdx S (Ps.getD k.1 ⟨[], []⟩))
    (hfirst_nc : ∀ k : Fin u, ((chains k)[0]'(hchains_ne k)).isCap = false)
    (hlast_nc : ∀ k : Fin u,
      ((chains k)[(chains k).length - 1]'(Nat.sub_lt (hchains_ne k) Nat.one_pos)).isCap = false)
    (hno_adj : ∀ k : Fin u, ∀ j (hj : j + 1 < (chains k).length),
      ((chains k)[j]'(by wr_omega)).isCap = true → ((chains k)[j + 1]'hj).isCap = false)
    (hseg_ord : ∀ k : Fin u, ∀ j₁ (hj₁ : j₁ < (chains k).length) j₂ (hj₂ : j₂ < (chains k).length),
      j₁ < j₂ → ((chains k)[j₁]'hj₁).hi ≤ ((chains k)[j₂]'hj₂).lo) :
    let armPath (r : Fin (2 * u)) : Path :=
      let k := owner r
      let P := Ps.getD k.1 ⟨[], []⟩
      if (M[k.1]'(by wr_omega)).1 = r.1 then slicePath P 0 (firstOrigIdx S P)
      else (slicePath P (lastOrigIdx S P) (P.verts.length - 1)).reverse
    (∀ k : Fin u, ∀ j (hj : j < (chains k).length),
      ((chains k)[j]'hj).isCap = true → ∀ r : Fin (2 * u),
      ∀ v ∈ (slicePath (Ps.getD k.1 ⟨[], []⟩) ((chains k)[j]'hj).lo ((chains k)[j]'hj).hi).verts,
        v ∉ (armPath r).verts) ∧
    (∀ k₁ k₂ : Fin u, ∀ j₁ (hj₁ : j₁ < (chains k₁).length) j₂ (hj₂ : j₂ < (chains k₂).length),
      (k₁ ≠ k₂ ∨ j₁ ≠ j₂) →
      ((chains k₁)[j₁]'hj₁).isCap = true → ((chains k₂)[j₂]'hj₂).isCap = true →
      ∀ v ∈ (slicePath (Ps.getD k₁.1 ⟨[], []⟩) ((chains k₁)[j₁]'hj₁).lo ((chains k₁)[j₁]'hj₁).hi).verts,
        v ∉ (slicePath (Ps.getD k₂.1 ⟨[], []⟩) ((chains k₂)[j₂]'hj₂).lo ((chains k₂)[j₂]'hj₂).hi).verts) := by
  intro armPath
  constructor
  · intro k j hj hcap r v hv1 hv2
    have hval := hseg_val k j hj
    by_cases hsame : owner r = k
    · have hPk := hReal.2.1 k.1 (by wr_omega)
      have h1 := hfl k
      have hj0 : 0 < j := by
        by_contra h; have hjz : j = 0 := by wr_omega
        subst hjz; have := hfirst_nc k; rw [hcap] at this; exact Bool.false_ne_true this.symm
      have hjL : j < (chains k).length - 1 := by
        by_contra h; have hje : j = (chains k).length - 1 := by wr_omega
        have := hlast_nc k; simp only [← hje, hcap] at this; exact Bool.false_ne_true this.symm
      have hlo_gt : firstOrigIdx S (Ps.getD k.1 ⟨[], []⟩) < ((chains k)[j]'hj).lo := by
        have h0 := hchain_first_lo k
        have h0v := hseg_val k 0 (hchains_ne k)
        have hord := hseg_ord k 0 (hchains_ne k) j hj hj0
        wr_omega
      have hhi_lt : ((chains k)[j]'hj).hi < lastOrigIdx S (Ps.getD k.1 ⟨[], []⟩) := by
        have hL := hchain_last_hi k
        have hLv := hseg_val k ((chains k).length - 1) (Nat.sub_lt (hchains_ne k) Nat.one_pos)
        have hord := hseg_ord k j hj ((chains k).length - 1) (Nat.sub_lt (hchains_ne k) Nat.one_pos) hjL
        wr_omega
      have hv2' : v ∈ (if (M[k.1]'(by wr_omega)).1 = r.1 then slicePath (Ps.getD k.1 ⟨[], []⟩) 0 (firstOrigIdx S (Ps.getD k.1 ⟨[], []⟩))
          else (slicePath (Ps.getD k.1 ⟨[], []⟩) (lastOrigIdx S (Ps.getD k.1 ⟨[], []⟩)) ((Ps.getD k.1 ⟨[], []⟩).verts.length - 1)).reverse).verts := by
        dsimp only [armPath] at hv2; simpa only [hsame] using hv2
      split_ifs at hv2'
      · exact slicePath_disjoint hPk.1.2.1 (by wr_omega) (le_of_lt hval.1) hlo_gt hval.2 v hv2' hv1
      · exact slicePath_disjoint hPk.1.2.1 (le_of_lt hval.1) (by wr_omega) hhi_lt (by wr_omega) v hv1 (List.mem_reverse.mp hv2')
    · have hv_mem_cap : v ∈ (Ps.getD k.1 ⟨[], []⟩).verts := by
        obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff (le_of_lt hval.1) hval.2).mp hv1
        exact List.getElem_mem hi'
      have hv_mem_arm : v ∈ (Ps.getD (owner r).1 ⟨[], []⟩).verts := by
        have h1 := hfl (owner r)
        dsimp only [armPath] at hv2; split_ifs at hv2
        · obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff (by wr_omega) (by wr_omega)).mp hv2; exact List.getElem_mem hi'
        · obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff (by wr_omega) (by wr_omega)).mp (List.mem_reverse.mp hv2)
          exact List.getElem_mem hi'
      exact Set.disjoint_left.mp (hReal.2.2 k.1 (by wr_omega) (owner r).1 (by wr_omega)
        (fun h => hsame (Fin.ext h.symm))) hv_mem_cap hv_mem_arm
  · intro k₁ k₂ j₁ hj₁ j₂ hj₂ hne hc1 hc2 v hv1 hv2
    have hval1 := hseg_val k₁ j₁ hj₁
    have hval2 := hseg_val k₂ j₂ hj₂
    by_cases hkk : k₁ = k₂
    · subst hkk
      have hjne : j₁ ≠ j₂ := hne.resolve_left (fun h => h rfl)
      have hPk := hReal.2.1 k₁.1 (by wr_omega)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · have hnot_adj : j₁ + 1 < j₂ := by
          by_contra hge
          have heq : j₂ = j₁ + 1 := by wr_omega
          subst heq; have := hno_adj k₁ j₁ hj₂ hc1; rw [hc2] at this; exact Bool.false_ne_true this.symm
        have hmid := hseg_val k₁ (j₁ + 1) (by wr_omega)
        have hord1 := hseg_ord k₁ j₁ hj₁ (j₁ + 1) (by wr_omega) (by wr_omega)
        have hord2 := hseg_ord k₁ (j₁ + 1) (by wr_omega) j₂ hj₂ hnot_adj
        exact slicePath_disjoint hPk.1.2.1 (le_of_lt hval1.1) (le_of_lt hval2.1)
          (by wr_omega) hval2.2 v hv1 hv2
      · have hnot_adj : j₂ + 1 < j₁ := by
          by_contra hge
          have heq : j₁ = j₂ + 1 := by wr_omega
          subst heq; have := hno_adj k₁ j₂ hj₁ hc2; rw [hc1] at this; exact Bool.false_ne_true this.symm
        have hmid := hseg_val k₁ (j₂ + 1) (by wr_omega)
        have hord1 := hseg_ord k₁ j₂ hj₂ (j₂ + 1) (by wr_omega) (by wr_omega)
        have hord2 := hseg_ord k₁ (j₂ + 1) (by wr_omega) j₁ hj₁ hnot_adj
        exact slicePath_disjoint hPk.1.2.1 (le_of_lt hval2.1) (le_of_lt hval1.1)
          (by wr_omega) hval1.2 v hv2 hv1
    · have hv_1 : v ∈ (Ps.getD k₁.1 ⟨[], []⟩).verts := by
        obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff (le_of_lt hval1.1) hval1.2).mp hv1
        exact List.getElem_mem hi'
      have hv_2 : v ∈ (Ps.getD k₂.1 ⟨[], []⟩).verts := by
        obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff (le_of_lt hval2.1) hval2.2).mp hv2
        exact List.getElem_mem hi'
      exact Set.disjoint_left.mp (hReal.2.2 k₁.1 (by wr_omega) k₂.1 (by wr_omega)
        (fun h => hkk (Fin.ext h))) hv_1 hv_2

@[irreducible] private def trimChains (S : Society) (Ps : List Path) (u : ℕ) (k : Fin u) : List PathSeg :=
  let P := Ps.getD k.1 ⟨[], []⟩
  splitPathSegs S k.1 P (firstOrigIdx S P) (lastOrigIdx S P)

private theorem trimChains_eq (S : Society) (Ps : List Path) (u : ℕ) (k : Fin u) :
    trimChains S Ps u k =
      splitPathSegs S k.1 (Ps.getD k.1 ⟨[], []⟩)
        (firstOrigIdx S (Ps.getD k.1 ⟨[], []⟩)) (lastOrigIdx S (Ps.getD k.1 ⟨[], []⟩)) := by
  unfold trimChains; rfl

private def trimArmPath (S : Society) (M : List (ℕ × ℕ)) (Ps : List Path) (u : ℕ)
    (owner : Fin (2 * u) → Fin u) (r : Fin (2 * u)) : Path :=
  let k := owner r
  let P := Ps.getD k.1 ⟨[], []⟩
  if (M.getD k.1 (0, 0)).1 = r.1 then slicePath P 0 (firstOrigIdx S P)
  else (slicePath P (lastOrigIdx S P) (P.verts.length - 1)).reverse

private def trimTipPos (S : Society) (M : List (ℕ × ℕ)) (Ps : List Path) (u : ℕ)
    (owner : Fin (2 * u) → Fin u) (r : Fin (2 * u)) : ℕ :=
  let k := owner r
  let P := Ps.getD k.1 ⟨[], []⟩
  if (M.getD k.1 (0, 0)).1 = r.1 then S.sites.idxOf (P.verts.getD (firstOrigIdx S P) 0)
  else S.sites.idxOf (P.verts.getD (lastOrigIdx S P) 0)

/-- Helper: arm ownership, disjointness, strict bottom-tip monotonicity, and crookedness of tips. -/
private theorem arm_tips_aux {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 2 ≤ u)
    {M : List (ℕ × ℕ)} (hM : M ∈ rotatedCrookedMatchings u)
    (hM_len : M.length = u) (hM_cr : IsCrookedPairing (List.range (2 * u)) M)
    (hM_pm : IsPartialMatching (2 * u) M)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps)
    (hfl : ∀ k : Fin u,
      let P := Ps.getD k.1 ⟨[], []⟩
      let i1 := firstOrigIdx S P
      let i2 := lastOrigIdx S P
      0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
      P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
      P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
      P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
      (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
      (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0)) :
    ∃ (owner : Fin (2 * u) → Fin u),
      (∀ r : Fin (2 * u),
        trimTipPos S M Ps u owner r < S.sites.length ∧
        (let W := (trimArmPath S M Ps u owner r).verts.map (augCoord S (2 * u))
         ∃ hne : W ≠ [],
         IsGridWalk (2 * u + 1) (S.sites.length + 1) W ∧ W.Nodup ∧
         (∀ v ∈ (trimArmPath S M Ps u owner r).verts, IsRectVert S (2 * u) v) ∧
         W[0]'(List.length_pos_of_ne_nil hne) = (r.1 + 1, 0) ∧
         W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) =
           (0, trimTipPos S M Ps u owner r + 1))) ∧
      (∀ k : Fin u, ∀ r : Fin (2 * u),
        ((M[k.1]'(by wr_omega)).1 = r.1 ∨ (M[k.1]'(by wr_omega)).2 = r.1) → owner r = k) ∧
      IsCrookedPairing S.sites
        (List.ofFn fun k : Fin u =>
          let p := M[k.1]'(by wr_omega)
          let hp := hM_pm.1 p (List.getElem_mem (by wr_omega))
          (S.sites.getD (trimTipPos S M Ps u owner ⟨p.1, hp.1⟩) 0,
           S.sites.getD (trimTipPos S M Ps u owner ⟨p.2, hp.2.1⟩) 0)) := by
  classical
  have hcover : ∀ r : Fin (2 * u), ∃ k : Fin u,
      (M[k.1]'(by wr_omega)).1 = r.1 ∨ (M[k.1]'(by wr_omega)).2 = r.1 := by
    intro r
    have hcard : (pairEnds M).toFinset.card = 2 * u := by
      rw [List.toFinset_card_of_nodup hM_cr.1.1, length_pairEnds, hM_len]
    have hsub : (pairEnds M).toFinset ⊆ Finset.range (2 * u) := by
      intro x hx
      obtain ⟨p, hp, rfl | rfl⟩ := mem_pairEnds_iff.mp (List.mem_toFinset.mp hx)
      · exact Finset.mem_range.mpr (hM_pm.1 p hp).1
      · exact Finset.mem_range.mpr (hM_pm.1 p hp).2.1
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
    have hrmem : r.1 ∈ pairEnds M := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_range.mpr r.2)
    obtain ⟨p, hp, hpr⟩ := mem_pairEnds_iff.mp hrmem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨k, by wr_omega⟩, by rcases hpr with h | h; exact Or.inl h.symm; exact Or.inr h.symm⟩
  choose owner howner using hcover
  refine ⟨owner, ?_⟩
  have hgetM : ∀ k : Fin u, M.getD k.1 (0, 0) = M[k.1]'(by wr_omega) := fun k =>
    List.getD_eq_getElem M (0, 0) (by wr_omega)
  have harm_props : ∀ r : Fin (2 * u),
      trimTipPos S M Ps u owner r < S.sites.length ∧
      (let W := (trimArmPath S M Ps u owner r).verts.map (augCoord S (2 * u))
       ∃ hne : W ≠ [],
       IsGridWalk (2 * u + 1) (S.sites.length + 1) W ∧ W.Nodup ∧
       (∀ v ∈ (trimArmPath S M Ps u owner r).verts, IsRectVert S (2 * u) v) ∧
       W[0]'(List.length_pos_of_ne_nil hne) = (r.1 + 1, 0) ∧
       W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) =
         (0, trimTipPos S M Ps u owner r + 1)) := by
    intro r
    have hPk := hReal.2.1 (owner r).1 (by wr_omega)
    have haux := arm_gridWalk_aux hS r.2 hPk.1 (hfl (owner r))
      (b := decide ((M[(owner r).1]'(by wr_omega)).1 = r.1)) (by
        by_cases hfst : (M[(owner r).1]'(by wr_omega)).1 = r.1
        · simp only [hfst, decide_true, ↓reduceIte]; rw [hPk.2.1, hfst]
        · have hsnd := (howner r).resolve_left hfst
          simp only [hfst, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [hPk.2.2.1, hsnd])
    simpa only [trimArmPath, trimTipPos, hgetM, decide_eq_true_eq] using haux
  have harm_disj : ∀ r₁ r₂ : Fin (2 * u), r₁ ≠ r₂ →
      ∀ v ∈ (trimArmPath S M Ps u owner r₁).verts, v ∉ (trimArmPath S M Ps u owner r₂).verts := by
    intro r₁ r₂ hr12 v hv1 hv2
    by_cases hsame : owner r₁ = owner r₂
    · have hPk := hReal.2.1 (owner r₁).1 (by wr_omega)
      have h1 := hfl (owner r₁)
      have hi1_lt_i2 : firstOrigIdx S (Ps.getD (owner r₁).1 ⟨[], []⟩) < lastOrigIdx S (Ps.getD (owner r₁).1 ⟨[], []⟩) := h1.2.1
      have hi2_end : lastOrigIdx S (Ps.getD (owner r₁).1 ⟨[], []⟩) + 1 < (Ps.getD (owner r₁).1 ⟨[], []⟩).verts.length := h1.2.2.1
      have hv2' : v ∈ (if (M[(owner r₁).1]'(by wr_omega)).1 = r₂.1 then slicePath (Ps.getD (owner r₁).1 ⟨[], []⟩) 0 (firstOrigIdx S (Ps.getD (owner r₁).1 ⟨[], []⟩))
          else (slicePath (Ps.getD (owner r₁).1 ⟨[], []⟩) (lastOrigIdx S (Ps.getD (owner r₁).1 ⟨[], []⟩)) ((Ps.getD (owner r₁).1 ⟨[], []⟩).verts.length - 1)).reverse).verts := by
        dsimp only [trimArmPath] at hv2; simpa only [hsame, hgetM] using hv2
      dsimp only [trimArmPath] at hv1; rw [hgetM] at hv1
      split_ifs at hv1 with h1f <;> split_ifs at hv2' with h2f
      · exact hr12 (Fin.ext (h1f.symm.trans h2f))
      · exact slicePath_disjoint hPk.1.2.1 (by wr_omega) (by wr_omega) hi1_lt_i2 (by wr_omega) v hv1 (List.mem_reverse.mp hv2')
      · exact slicePath_disjoint hPk.1.2.1 (by wr_omega) (by wr_omega) hi1_lt_i2 (by wr_omega) v hv2' (List.mem_reverse.mp hv1)
      · have hs1 := (howner r₁).resolve_left h1f
        have hs2 : (M[(owner r₁).1]'(by wr_omega)).2 = r₂.1 := by
          have := howner r₂; rw [← hsame] at this; exact this.resolve_left h2f
        exact hr12 (Fin.ext (hs1.symm.trans hs2))
    · have hv_mem_arm : ∀ r : Fin (2 * u), ∀ w ∈ (trimArmPath S M Ps u owner r).verts,
          w ∈ (Ps.getD (owner r).1 ⟨[], []⟩).verts := by
        intro r w hw
        have h1 := hfl (owner r)
        dsimp only [trimArmPath] at hw; split_ifs at hw
        · obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff (by wr_omega) (by wr_omega)).mp hw; exact List.getElem_mem hi'
        · obtain ⟨i, hi', _, _, rfl⟩ := (slicePath_mem_verts_iff (by wr_omega) (by wr_omega)).mp (List.mem_reverse.mp hw)
          exact List.getElem_mem hi'
      exact Set.disjoint_left.mp (hReal.2.2 (owner r₁).1 (by wr_omega) (owner r₂).1 (by wr_omega)
        (fun h => hsame (Fin.ext h))) (hv_mem_arm r₁ v hv1) (hv_mem_arm r₂ v hv2)
  have htip_strictMono : ∀ r₁ r₂ : Fin (2 * u), r₁ < r₂ →
      trimTipPos S M Ps u owner r₁ < trimTipPos S M Ps u owner r₂ := by
    intro r₁ r₂ hlt
    obtain ⟨ht1, _, hw1, hnd1, hr1, hs1, he1⟩ := harm_props r₁
    obtain ⟨ht2, _, hw2, _, hr2, hs2, he2⟩ := harm_props r₂
    have hdisjW : ∀ x ∈ (trimArmPath S M Ps u owner r₁).verts.map (augCoord S (2 * u)),
        x ∉ (trimArmPath S M Ps u owner r₂).verts.map (augCoord S (2 * u)) := by
      intro x hx1 hx2
      obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨v2, hv2, heq⟩ := List.mem_map.mp hx2
      have hv12 := augCoord_injOn_rect hS (hr1 v1 hv1) (hr2 v2 hv2) heq.symm
      exact harm_disj r₁ r₂ (ne_of_lt hlt) v1 hv1 (hv12 ▸ hv2)
    have hle := grid_left_bottom_monotone (R := 2 * u + 1) (C := S.sites.length + 1) (by wr_omega) (by wr_omega)
      hw1 hnd1 hw2 hdisjW
      (r₁ := r₁.1 + 1) (r₂ := r₂.1 + 1)
      (c₁ := trimTipPos S M Ps u owner r₁ + 1) (c₂ := trimTipPos S M Ps u owner r₂ + 1)
      (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      hs1 he1 hs2 he2
    have hne : trimTipPos S M Ps u owner r₁ ≠ trimTipPos S M Ps u owner r₂ := by
      intro heq
      have hmem1 : (0, trimTipPos S M Ps u owner r₁ + 1) ∈
          (trimArmPath S M Ps u owner r₁).verts.map (augCoord S (2 * u)) := he1 ▸ List.getElem_mem _
      have hmem2 : (0, trimTipPos S M Ps u owner r₂ + 1) ∈
          (trimArmPath S M Ps u owner r₂).verts.map (augCoord S (2 * u)) := he2 ▸ List.getElem_mem _
      exact hdisjW _ hmem1 (heq ▸ hmem2)
    wr_omega
  refine ⟨harm_props, ?_, tips_crooked_of_strictMono hS hu hM (trimTipPos S M Ps u owner)
    (fun r => (harm_props r).1) htip_strictMono hM_len hM_pm⟩
  intro k r hr
  by_contra hne
  have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hM_pm.2).2
  have hmem_of : ∀ (j : Fin u), ((M[j.1]'(by wr_omega)).1 = r.1 ∨ (M[j.1]'(by wr_omega)).2 = r.1) →
      r.1 ∈ [(M[j.1]'(by wr_omega)).1, (M[j.1]'(by wr_omega)).2] := fun j hj => by
    rcases hj with h | h <;> simp [h]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hpw (owner r).1 k.1 (by wr_omega) (by wr_omega) hlt (hmem_of (owner r) (howner r)) (hmem_of k hr)
  · exact hpw k.1 (owner r).1 (by wr_omega) (by wr_omega) hgt (hmem_of k hr) (hmem_of (owner r) (howner r))

private theorem trimChains_structure {S : Society} (hS : S.IsValid) {u : ℕ}
    {M : List (ℕ × ℕ)} (hM_len : M.length = u)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps)
    (k : Fin u)
    (hflk : let P := Ps.getD k.1 ⟨[], []⟩; let i1 := firstOrigIdx S P; let i2 := lastOrigIdx S P
      0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
      P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
      P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
      P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
      (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
      (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0)) :
    let c := trimChains S Ps u k
    ∃ hne : 0 < c.length,
      (c[0]'hne).lo = firstOrigIdx S (Ps.getD k.1 ⟨[], []⟩) ∧
      (c[c.length - 1]'(Nat.sub_lt hne Nat.one_pos)).hi = lastOrigIdx S (Ps.getD k.1 ⟨[], []⟩) ∧
      (c[0]'hne).isCap = false ∧
      (c[c.length - 1]'(Nat.sub_lt hne Nat.one_pos)).isCap = false ∧
      (∀ j (hj : j + 1 < c.length), (c[j]'(Nat.lt_of_succ_lt hj)).isCap = true → (c[j + 1]'hj).isCap = false) ∧
      (∀ j₁ (hj₁ : j₁ < c.length) j₂ (hj₂ : j₂ < c.length), j₁ < j₂ → (c[j₁]'hj₁).hi ≤ (c[j₂]'hj₂).lo) := by
  rw [trimChains_eq]
  exact single_chain_cap_structure hS (k := k.1) (hReal.2.1 k.1 (hM_len.symm ▸ k.2)).1 hflk

private theorem trimChains_seg_valid {S : Society} (hS : S.IsValid) {u : ℕ}
    {M : List (ℕ × ℕ)} (hM_len : M.length = u)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps)
    (k : Fin u)
    (hflk : let P := Ps.getD k.1 ⟨[], []⟩; let i1 := firstOrigIdx S P; let i2 := lastOrigIdx S P
      0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
      P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
      P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
      P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
      (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
      (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0))
    {j : ℕ} (hj : j < (trimChains S Ps u k).length) :
    let s := (trimChains S Ps u k)[j]'hj
    let P := Ps.getD k.1 ⟨[], []⟩
    s.pathIdx = k.1 ∧ s.lo < s.hi ∧ s.hi < P.verts.length ∧
    s.startPos < S.sites.length ∧ s.endPos < S.sites.length ∧
    P.verts.getD s.lo 0 = S.sites.getD s.startPos 0 ∧
    P.verts.getD s.hi 0 = S.sites.getD s.endPos 0 := by
  simp only [trimChains_eq] at hj ⊢
  have h := splitPathSegs_props hS (hReal.2.1 k.1 (hM_len.symm ▸ k.2)).1 hflk.2.1
    (Nat.lt_of_succ_lt hflk.2.2.1) hflk.2.2.2.1 hflk.2.2.2.2.1 hj
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private theorem trimChains_nonCap_proper {S : Society} (hS : S.IsValid) {u : ℕ}
    {M : List (ℕ × ℕ)} (hM_len : M.length = u)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps)
    (k : Fin u)
    (hflk : let P := Ps.getD k.1 ⟨[], []⟩; let i1 := firstOrigIdx S P; let i2 := lastOrigIdx S P
      0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
      P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
      P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
      P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
      (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
      (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0))
    {s : PathSeg} (hs : s ∈ trimChains S Ps u k) (hnc : s.isCap = false) :
    let Q := slicePath (Ps.getD k.1 ⟨[], []⟩) s.lo s.hi
    Q.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧ ∀ v ∈ Q.inner, v ∉ S.sites := by
  rw [trimChains_eq] at hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  have hall := splitPathSegs_props hS (hReal.2.1 k.1 (hM_len.symm ▸ k.2)).1 hflk.2.1
    (Nat.lt_of_succ_lt hflk.2.2.1) hflk.2.2.2.1 hflk.2.2.2.2.1 hj
  have hnc' := hall.2.2.2.2.2.2.2.2.2 hnc
  exact nonCap_seg_proper hS (hReal.2.1 k.1 (hM_len.symm ▸ k.2)).1 hall.2.1 hall.2.2.1
    hall.2.2.2.2.2.2.2.1 hnc'.1 hnc'.2

private theorem trimChains_cap_ne {S : Society} (hS : S.IsValid) {u : ℕ}
    {M : List (ℕ × ℕ)} (hM_len : M.length = u)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps)
    (k : Fin u)
    (hflk : let P := Ps.getD k.1 ⟨[], []⟩; let i1 := firstOrigIdx S P; let i2 := lastOrigIdx S P
      0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
      P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
      P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
      P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
      (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
      (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0))
    {s : PathSeg} (hs : s ∈ trimChains S Ps u k) (_hcap : s.isCap = true) :
    s.startPos ≠ s.endPos := by
  intro heq
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  have hPk := hReal.2.1 k.1 (hM_len.symm ▸ k.2)
  have hval := trimChains_seg_valid hS hM_len hReal k hflk hj
  have hv_eq : (Ps.getD k.1 ⟨[], []⟩).verts[((trimChains S Ps u k)[j]'hj).lo]'(Nat.lt_trans hval.2.1 hval.2.2.1) =
      (Ps.getD k.1 ⟨[], []⟩).verts[((trimChains S Ps u k)[j]'hj).hi]'hval.2.2.1 := by
    rw [← List.getD_eq_getElem _ 0 (Nat.lt_trans hval.2.1 hval.2.2.1),
      ← List.getD_eq_getElem _ 0 hval.2.2.1, hval.2.2.2.2.2.1, hval.2.2.2.2.2.2, heq]
  have := (List.Nodup.getElem_inj_iff hPk.1.2.1).mp hv_eq
  exact Nat.ne_of_lt hval.2.1 this

private theorem trimChains_cap_walk {S : Society} (hS : S.IsValid) {u : ℕ}
    {M : List (ℕ × ℕ)} (hM_len : M.length = u)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps)
    (k : Fin u)
    (hflk : let P := Ps.getD k.1 ⟨[], []⟩; let i1 := firstOrigIdx S P; let i2 := lastOrigIdx S P
      0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
      P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
      P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
      P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
      (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
      (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0))
    {j : ℕ} (hj : j < (trimChains S Ps u k).length) (hcap : ((trimChains S Ps u k)[j]'hj).isCap = true) :
    let P := Ps.getD k.1 ⟨[], []⟩
    let s := (trimChains S Ps u k)[j]'hj
    let W := (slicePath P s.lo s.hi).verts.map (augCoord S (2 * u))
    ∃ hne : W ≠ [],
    IsGridWalk (2 * u + 1) (S.sites.length + 1) W ∧ W.Nodup ∧
    (∀ v ∈ (slicePath P s.lo s.hi).verts, IsRectVert S (2 * u) v) ∧
    W[0]'(List.length_pos_of_ne_nil hne) = (0, s.startPos + 1) ∧
    W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = (0, s.endPos + 1) := by
  simp only [trimChains_eq] at hj hcap ⊢
  have hval := splitPathSegs_props hS (hReal.2.1 k.1 (hM_len.symm ▸ k.2)).1 hflk.2.1
    (Nat.lt_of_succ_lt hflk.2.2.1) hflk.2.2.2.1 hflk.2.2.2.2.1 hj
  exact cap_seg_gridWalk hS (hReal.2.1 k.1 (hM_len.symm ▸ k.2)).1 hval.2.1 hval.2.2.1 hval.2.2.2.1
    hval.2.2.2.2.1 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.1 (hval.2.2.2.2.2.2.2.2.1 hcap).1

/-- **Steps 4a–4b + Cap Laminarity of Lemma 12.1 (`lem:r5s-selector`):**
Every hit `Ps` realizing `M ∈ rotatedCrookedMatchings u` on `augTerminals S (2 * u)` in
`augGridGraph S (2 * u)` trims at its first and last original society vertices and splits at all
visited society vertices into a valid `TrimmedSegFamily S u Ps`. -/
theorem lemma_12_1_trim_arms {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 2 ≤ u)
    (h2u : 2 * u ≤ S.sites.length) {M : List (ℕ × ℕ)} (hM : M ∈ rotatedCrookedMatchings u)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps) :
    ∃ F : TrimmedSegFamily S u Ps,
      ∀ k : Fin u, F.chains k = splitPathSegs S k.1 (Ps.getD k.1 ⟨[], []⟩)
        (firstOrigIdx S (Ps.getD k.1 ⟨[], []⟩)) (lastOrigIdx S (Ps.getD k.1 ⟨[], []⟩)) := by
  have ⟨hM_len, hM_cr⟩ := rotatedCrookedMatchings_isCrooked hu hM
  have hM_pm : IsPartialMatching (2 * u) M := rotatedCrookedMatchings_isPartialMatching M hM
  have hreach := paths_reach_orig hS hu h2u hM hReal
  have hfl : ∀ k : Fin u,
      let P := Ps.getD k.1 ⟨[], []⟩
      let i1 := firstOrigIdx S P
      let i2 := lastOrigIdx S P
      0 < i1 ∧ i1 < i2 ∧ i2 + 1 < P.verts.length ∧
      P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
      P.verts.getD (i1 - 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i1 0)) ∧
      P.verts.getD (i2 + 1) 0 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf (P.verts.getD i2 0)) ∧
      (∀ j < i1, S.graph.n ≤ P.verts.getD j 0) ∧
      (∀ j, i2 < j → j < P.verts.length → S.graph.n ≤ P.verts.getD j 0) := fun k => by
    have hkM : k.1 < M.length := by rw [hM_len]; exact k.2
    have hPk := hReal.2.1 k.1 hkM
    have hmk := hM_pm.1 _ (List.getElem_mem hkM)
    exact firstLastOrigIdx_props hS hPk.1
      (hPk.2.1.trans (augTerminals_getD S (2 * u) _ hmk.1))
      (hPk.2.2.1.trans (augTerminals_getD S (2 * u) _ hmk.2.1))
      (hreach k.1 k.2)
  obtain ⟨owner, harm_props, howner_eq, htips_base⟩ :=
    arm_tips_aux hS hu hM hM_len hM_cr hM_pm hReal hfl
  have hstr := fun k : Fin u => trimChains_structure hS hM_len hReal k (hfl k)
  have hchains_ne : ∀ k : Fin u, 0 < (trimChains S Ps u k).length := fun k => (hstr k).1
  have hseg_val := fun k : Fin u => fun j (hj : j < (trimChains S Ps u k).length) =>
    trimChains_seg_valid hS hM_len hReal k (hfl k) hj
  have hseg_ch : ∀ k : Fin u, ∀ j (hj : j + 1 < (trimChains S Ps u k).length),
      ((trimChains S Ps u k)[j]'(Nat.lt_of_succ_lt hj)).hi = ((trimChains S Ps u k)[j + 1]'hj).lo ∧
      ((trimChains S Ps u k)[j]'(Nat.lt_of_succ_lt hj)).endPos = ((trimChains S Ps u k)[j + 1]'hj).startPos :=
    fun k j hj => by simp [trimChains_eq, splitPathSegs]
  have hnc_prop := fun k : Fin u => fun s (hs : s ∈ trimChains S Ps u k) (hnc : s.isCap = false) =>
    trimChains_nonCap_proper hS hM_len hReal k (hfl k) hs hnc
  have hcap_ne := fun k : Fin u => fun s (hs : s ∈ trimChains S Ps u k) (hcap : s.isCap = true) =>
    trimChains_cap_ne hS hM_len hReal k (hfl k) hs hcap
  have hcap_walk := fun k : Fin u => fun j (hj : j < (trimChains S Ps u k).length)
      (hcap : ((trimChains S Ps u k)[j]'hj).isCap = true) =>
    trimChains_cap_walk hS hM_len hReal k (hfl k) hj hcap
  have hchain_first_lo : ∀ k : Fin u,
      ((trimChains S Ps u k)[0]'(hchains_ne k)).lo = firstOrigIdx S (Ps.getD k.1 ⟨[], []⟩) :=
    fun k => (hstr k).2.1
  have hchain_last_hi : ∀ k : Fin u,
      ((trimChains S Ps u k)[(trimChains S Ps u k).length - 1]'(Nat.sub_lt (hchains_ne k) Nat.one_pos)).hi =
        lastOrigIdx S (Ps.getD k.1 ⟨[], []⟩) :=
    fun k => (hstr k).2.2.1
  have hfirst_nc : ∀ k : Fin u, ((trimChains S Ps u k)[0]'(hchains_ne k)).isCap = false :=
    fun k => (hstr k).2.2.2.1
  have hlast_nc : ∀ k : Fin u,
      ((trimChains S Ps u k)[(trimChains S Ps u k).length - 1]'(Nat.sub_lt (hchains_ne k) Nat.one_pos)).isCap = false :=
    fun k => (hstr k).2.2.2.2.1
  have hno_adj : ∀ k : Fin u, ∀ j (hj : j + 1 < (trimChains S Ps u k).length),
      ((trimChains S Ps u k)[j]'(Nat.lt_of_succ_lt hj)).isCap = true →
        ((trimChains S Ps u k)[j + 1]'hj).isCap = false :=
    fun k => (hstr k).2.2.2.2.2.1
  have hseg_ord : ∀ k : Fin u, ∀ j₁ (hj₁ : j₁ < (trimChains S Ps u k).length) j₂ (hj₂ : j₂ < (trimChains S Ps u k).length),
      j₁ < j₂ → ((trimChains S Ps u k)[j₁]'hj₁).hi ≤ ((trimChains S Ps u k)[j₂]'hj₂).lo :=
    fun k => (hstr k).2.2.2.2.2.2
  have hgetM : ∀ k : Fin u, M.getD k.1 (0, 0) = M[k.1]'(hM_len.symm ▸ k.2) := fun k =>
    List.getD_eq_getElem M (0, 0) (hM_len.symm ▸ k.2)
  have htip_match : ∀ k : Fin u,
      ((trimChains S Ps u k)[0]'(hchains_ne k)).startPos =
        trimTipPos S M Ps u owner ⟨(M[k.1]'(hM_len.symm ▸ k.2)).1, (hM_pm.1 _ (List.getElem_mem (hM_len.symm ▸ k.2))).1⟩ ∧
      ((trimChains S Ps u k)[(trimChains S Ps u k).length - 1]'(Nat.sub_lt (hchains_ne k) Nat.one_pos)).endPos =
        trimTipPos S M Ps u owner ⟨(M[k.1]'(hM_len.symm ▸ k.2)).2, (hM_pm.1 _ (List.getElem_mem (hM_len.symm ▸ k.2))).2.1⟩ := by
    intro k
    have hkM : k.1 < M.length := hM_len.symm ▸ k.2
    have hmk := hM_pm.1 _ (List.getElem_mem hkM)
    have ho1 : owner ⟨(M[k.1]'hkM).1, hmk.1⟩ = k := howner_eq k _ (Or.inl rfl)
    have ho2 : owner ⟨(M[k.1]'hkM).2, hmk.2.1⟩ = k := howner_eq k _ (Or.inr rfl)
    constructor
    · have hv := hseg_val k 0 (hchains_ne k)
      have hlo0 := hchain_first_lo k
      dsimp only [trimTipPos]; simp only [ho1, hgetM, ↓reduceIte]
      have hsite := hv.2.2.2.2.2.1; rw [hlo0] at hsite
      rw [hsite, List.getD_eq_getElem _ _ hv.2.2.2.1, hS.2.1.idxOf_getElem _ hv.2.2.2.1]
    · have hv := hseg_val k ((trimChains S Ps u k).length - 1) (Nat.sub_lt (hchains_ne k) Nat.one_pos)
      have hhiL := hchain_last_hi k
      dsimp only [trimTipPos]; simp only [ho2, hgetM, hmk.2.2, ↓reduceIte]
      have hsite := hv.2.2.2.2.2.2; rw [hhiL] at hsite
      rw [hsite, List.getD_eq_getElem _ _ hv.2.2.2.2.1, hS.2.1.idxOf_getElem _ hv.2.2.2.2.1]
  have ⟨hcap_disj_arm, hcap_disj_cap⟩ := cap_disj_aux hM_len hReal (trimChains S Ps u) hchains_ne owner
    (fun k => ⟨(hfl k).1, (hfl k).2.1, (hfl k).2.2.1⟩)
    (fun k j hj => ⟨(hseg_val k j hj).2.1, (hseg_val k j hj).2.2.1⟩)
    hchain_first_lo hchain_last_hi hfirst_nc hlast_nc hno_adj hseg_ord
  have hcap_disj_arm' : ∀ k : Fin u, ∀ j (hj : j < (trimChains S Ps u k).length),
      ((trimChains S Ps u k)[j]'hj).isCap = true →
      ∀ r : Fin (2 * u), ∀ v ∈ (slicePath (Ps.getD k.1 ⟨[], []⟩) ((trimChains S Ps u k)[j]'hj).lo
        ((trimChains S Ps u k)[j]'hj).hi).verts, v ∉ (trimArmPath S M Ps u owner r).verts := by
    intro k j hj hcap r v hv1 hv2
    have h1 := hcap_disj_arm k j hj hcap r v hv1
    dsimp only [trimArmPath] at hv2; rw [hgetM] at hv2
    exact h1 hv2
  have htips_cr : IsCrookedPairing S.sites
      (List.ofFn fun k : Fin u =>
        let c := trimChains S Ps u k
        let s0 := c[0]'(hchains_ne k)
        let sL := c[c.length - 1]'(Nat.sub_lt (hchains_ne k) Nat.one_pos)
        (S.sites.getD s0.startPos 0, S.sites.getD sL.endPos 0)) := by
    have heq : (List.ofFn fun k : Fin u =>
        let c := trimChains S Ps u k
        let s0 := c[0]'(hchains_ne k)
        let sL := c[c.length - 1]'(Nat.sub_lt (hchains_ne k) Nat.one_pos)
        (S.sites.getD s0.startPos 0, S.sites.getD sL.endPos 0)) =
        (List.ofFn fun k : Fin u =>
          let p := M[k.1]'(hM_len.symm ▸ k.2)
          let hp := hM_pm.1 p (List.getElem_mem (hM_len.symm ▸ k.2))
          (S.sites.getD (trimTipPos S M Ps u owner ⟨p.1, hp.1⟩) 0,
           S.sites.getD (trimTipPos S M Ps u owner ⟨p.2, hp.2.1⟩) 0)) := by
      apply List.ext_getElem (by simp)
      intro k hk _
      have hku : k < u := by simpa using hk
      have htm := htip_match ⟨k, hku⟩
      simp only [List.getElem_ofFn, htm.1, htm.2]
    rwa [heq]
  have hgeom := cap_geometry_from_walks hS hu h2u (trimChains S Ps u) hchains_ne
    (trimArmPath S M Ps u owner) (trimTipPos S M Ps u owner) M hM_len hM_pm
    hseg_val htip_match harm_props hcap_walk hcap_disj_arm' hcap_disj_cap
  refine ⟨{
    chains := trimChains S Ps u
    chains_nonempty := hchains_ne
    seg_valid := hseg_val
    seg_chain := hseg_ch
    nonCap_proper := hnc_prop
    cap_ne := hcap_ne
    first_not_cap := hfirst_nc
    last_not_cap := hlast_nc
    no_adj_caps := hno_adj
    paths_disj := fun k₁ k₂ hne v hv1 hv2 =>
      Set.disjoint_left.mp (hReal.2.2 k₁.1 (hM_len.symm ▸ k₁.2) k₂.1 (hM_len.symm ▸ k₂.2)
        (fun h => hne (Fin.ext h))) hv1 hv2
    paths_nodup := fun k => (hReal.2.1 k.1 (hM_len.symm ▸ k.2)).1.2.1
    tips_crooked := htips_cr
    tip_ne_cap := hgeom.1
    cap_ends_disj := hgeom.2.1
    no_tip_in_cap := hgeom.2.2.1
    caps_laminar := hgeom.2.2.2
  }, fun k => trimChains_eq S Ps u k⟩

end MinorDecomp
