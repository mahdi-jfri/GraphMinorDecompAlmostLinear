module

public import MinorDecomp.Crooked.FinalAlgo
public import MinorDecomp.Nest.CropAlgo
public import MinorDecomp.Wram.Incidence
public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Folio.Contract
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Helpers, Thresholds, and Budget Bounds for Lemma 12.1
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## Section 1: Pure helpers for Lemma 12.1 orchestration and memory layout -/

theorem cp_free_split (h a b : ℕ) :
    Assn.free h (a + b) = Assn.free h a * Assn.free (h + a) b := by
  rw [Assn.free, Assn.free, Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

theorem cp_free_eq_tank_debt (h n : ℕ) :
    Assn.free h n = Assn.tank h n * $ (-(n : ℤ)) := by
  rw [Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

theorem cp_tank_le_block_gc (h n : ℕ) :
    Assn.tank h n ≤ Assn.block h n * Assn.gc := by
  unfold Assn.tank
  exact Assn.mul_le_mul_of_le (Assn.free_le_block h n) (Assn.credits_le_gc (Nat.cast_nonneg n))

theorem cp_tank_le_free_gc (h n : ℕ) :
    Assn.tank h n ≤ Assn.free h n * Assn.gc := by
  unfold Assn.tank
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg n))

theorem cp_free_le_gc (h n : ℕ) : Assn.free h n ≤ Assn.gc :=
  le_trans (Assn.free_le_block h n) (Assn.noDebt_block h n)

theorem cp_point_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  have := Assn.list_le_block (a := a) (l := [v]) (n := 1) rfl
  simpa [Assn.list_cons, Assn.list_nil] using this

/-- If `|Ω| < 4q - 4`, then `S` has no improper crooked transaction of order `2q - 2`. -/
theorem lemma_12_1_small_sites {S : Society} (hS : S.IsValid) {q : ℕ} (hq : 4 ≤ q)
    (hlt : S.sites.length < 4 * q - 4) : CrookedPathsResult q S none := by
  intro ⟨T, hT, hcr, hlen⟩
  have h := (lemma_12_1_completeness hS (u := 2 * q - 2) (by wr_omega) hT hcr hlen).1
  wr_omega

/-- A miss from `pathsOnAllowedPairs` on `(augGridGraph S (4q-4), augTerminals S (4q-4),
rotatedCrookedMatchings (2q-2))` certifies that `S` has no improper crooked transaction of order
`2q - 2` (`lemma_12_1_completeness`). -/
theorem lemma_12_1_miss_of_allowedPairs {S : Society} (hS : S.IsValid) {q : ℕ} (hq : 4 ≤ q)
    (hmiss : AllowedPairsResult (augGridGraph S (4 * q - 4)) (augTerminals S (4 * q - 4))
      (rotatedCrookedMatchings (2 * q - 2)) none) :
    CrookedPathsResult q S none := by
  intro ⟨T, hT, hcr, hlen⟩
  obtain ⟨_, M, hM, Ps, hReal⟩ := lemma_12_1_completeness hS (u := 2 * q - 2) (by wr_omega) hT hcr hlen
  have h4 : 2 * (2 * q - 2) = 4 * q - 4 := by wr_omega
  rw [h4] at hReal
  exact hmiss M hM ⟨Ps, hReal⟩

/-- Upper bound on the encoded length of any realizing transaction in `augGridGraph S (4q-4)`. -/
def cpMaxSegs (q N : ℕ) : ℕ :=
  2 * (2 * q - 2) * ((12 * q - 10) * N + 8 * q - 7) + 1

theorem realizesMatching_tx_encode_le {S : Society} (hS : S.IsValid) {q : ℕ} (hq : 4 ≤ q)
    {M : List (ℕ × ℕ)} (hM : M ∈ rotatedCrookedMatchings (2 * q - 2))
    {Ps : List Path}
    (hReal : RealizesMatching (augGridGraph S (4 * q - 4)) (augTerminals S (4 * q - 4)) M Ps) :
    Ps.length = 2 * q - 2 ∧ (Transaction.mk Ps).encode.length ≤ cpMaxSegs q S.size := by
  let u := 2 * q - 2
  let m := 4 * q - 4
  let G' := augGridGraph S m
  have hM_len : M.length = u := (rotatedCrookedMatchings_isCrooked (by wr_omega : 2 ≤ u) hM).1
  have hPs_len : Ps.length = u := hReal.1.trans hM_len
  refine ⟨hPs_len, ?_⟩
  have hG'_le : G'.size ≤ (3 * m + 2) * S.size + 2 * m := augGridGraph_size_le hS m
  have hpath_le : ∀ k (hk : k < Ps.length), (Path.encode (Ps[k]'hk)).length ≤ 2 * G'.size + 1 := by
    intro k hk
    have hkM : k < M.length := by wr_omega
    have hP := (hReal.2.1 k hkM).1
    rw [List.getD_eq_getElem Ps ⟨[], []⟩ hk] at hP
    have hcard : (Ps[k]'hk).verts.length ≤ G'.n := by
      have hsub : (Ps[k]'hk).verts.toFinset ⊆ Finset.range G'.n := by
        intro v hv
        exact Finset.mem_range.mpr (hP.2.2.2.1 v (List.mem_toFinset.mp hv))
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hP.2.1, Finset.card_range] at hc
      exact hc
    have hne : 1 ≤ (Ps[k]'hk).verts.length := by
      cases hv : (Ps[k]'hk).verts with
      | nil => exact (hP.1 hv).elim
      | cons _ _ => simp
    have hpe : (Ps[k]'hk).edges.length + 1 = (Ps[k]'hk).verts.length := hP.2.2.1
    have hlen_enc := path_encode_length (Ps[k]'hk)
    have hgn_le : G'.n ≤ G'.size := by simp [Graph.size]
    wr_omega
  have hflat_le : (Ps.flatMap Path.encode).length ≤ Ps.length * (2 * G'.size + 1) := by
    have haux : ∀ (ls : List Path), (∀ P ∈ ls, (Path.encode P).length ≤ 2 * G'.size + 1) →
        (ls.flatMap Path.encode).length ≤ ls.length * (2 * G'.size + 1) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons P tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [Nat.add_one_mul]
        have h1 := hls P (List.mem_cons_self ..)
        have h2 := ih (fun Q hQ => hls Q (List.mem_cons_of_mem _ hQ))
        rw [Nat.add_comm]
        exact Nat.add_le_add h2 h1
    apply haux
    intro P hP
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
    exact hpath_le k hk
  have htx_len : (Transaction.mk Ps).encode.length = 1 + (Ps.flatMap Path.encode).length := by
    simp [Transaction.encode]; wr_omega
  have h2G : 2 * G'.size + 1 ≤ 2 * ((12 * q - 10) * S.size + 8 * q - 7) := by
    have h3m : 3 * m + 2 = 12 * q - 10 := by dsimp only [m]; wr_omega
    have h2m : 2 * m = 8 * q - 8 := by dsimp only [m]; wr_omega
    rw [h3m, h2m] at hG'_le
    wr_omega
  have hmul : u * (2 * G'.size + 1) ≤ u * (2 * ((12 * q - 10) * S.size + 8 * q - 7)) :=
    Nat.mul_le_mul_left u h2G
  rw [hPs_len] at hflat_le
  unfold cpMaxSegs
  rw [htx_len]
  have hr : u * (2 * ((12 * q - 10) * S.size + 8 * q - 7)) =
      2 * (2 * q - 2) * ((12 * q - 10) * S.size + 8 * q - 7) := by dsimp only [u]; ring
  wr_omega

/-- Upper bound on the encoded concrete-row table length for `rotatedCrookedMatchings (2q-2)`. -/
def rotRowsCap (q : ℕ) : ℕ :=
  1 + (2 * q - 2) * Nat.factorial (2 * q - 2) * (8 * q - 5)

theorem rotRowsLen_le {q : ℕ} (hq : 4 ≤ q) :
    (encodeConcreteRows ((rotatedCrookedMatchings (2 * q - 2)).map
      (matchingConcreteRow (4 * q - 4)))).length ≤ rotRowsCap q := by
  let u := 2 * q - 2
  have hpm : ∀ M ∈ rotatedCrookedMatchings u, IsPartialMatching (4 * q - 4) M := by
    intro M hM
    have h := rotatedCrookedMatchings_isPartialMatching M hM
    rwa [show 2 * u = 4 * q - 4 by dsimp only [u]; wr_omega] at h
  have h1 := encodeConcreteRows_matching_length_le hpm
  have h2 := rotatedCrookedMatchings_length_le u
  have h3 : (rotatedCrookedMatchings u).length * (2 * (4 * q - 4) + 3) ≤
      (u * Nat.factorial u) * (8 * q - 5) :=
    Nat.mul_le_mul h2 (by wr_omega)
  dsimp only [u] at h1 h3
  unfold rotRowsCap
  wr_omega

/-- Helper: every added edge of `augGridGraph S m` touching a vertex `< S.graph.n` is a bottom edge,
so that vertex belongs to `S.sites`. -/
private theorem augGridGraph_cross_site {S : Society} (hS : S.IsValid) {m e a b : ℕ}
    (he : e < (augGridGraph S m).m) (ha : a < S.graph.n) (hb : S.graph.n ≤ b)
    (hj : Joins ((augGridGraph S m).edge ⟨e, he⟩) a b) : a ∈ S.sites := by
  simp only [Graph.edge] at hj
  have hmem : ((augGridGraph S m).edges[e]'he) ∈ (augGridGraph S m).edges := List.getElem_mem he
  simp only [augGridGraph, List.mem_append] at hmem
  have hnot_orig : ((augGridGraph S m).edges[e]'he) ∉ S.graph.edges := by
    intro ho
    have ⟨h1, h2⟩ := hS.1 _ ho
    rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> wr_omega
  have hnot_horiz : ((augGridGraph S m).edges[e]'he) ∉ augHorizEdges S.graph.n m S.sites.length := by
    intro hh
    simp only [augHorizEdges, List.mem_flatMap, List.mem_map] at hh
    obtain ⟨_, _, _, _, heq⟩ := hh
    rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [← heq] at h1; simp [augGridVert] at h1; wr_omega
    · rw [← heq] at h2; simp [augGridVert] at h2; wr_omega
  have hnot_vert : ((augGridGraph S m).edges[e]'he) ∉ augVertEdges S.graph.n m S.sites.length := by
    intro hv
    simp only [augVertEdges, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨_, _, _, _, heq⟩ := hv
    rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [← heq] at h1; simp [augGridVert] at h1; wr_omega
    · rw [← heq] at h2; simp [augGridVert] at h2; wr_omega
  have hnot_term : ((augGridGraph S m).edges[e]'he) ∉ augTermEdges S.graph.n m S.sites.length := by
    intro ht
    unfold augTermEdges at ht
    split_ifs at ht
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp ht
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← heq] at h1; simp [augTermVert] at h1; wr_omega
      · rw [← heq] at h2; simp [augGridVert] at h2; wr_omega
    · simp at ht
  have hbot : ((augGridGraph S m).edges[e]'he) ∈ augBotEdges S.graph.n m S.sites := by
    rcases hmem with (((h | h) | h) | h) | h
    · exact (hnot_orig h).elim
    · exact (hnot_horiz h).elim
    · exact (hnot_vert h).elim
    · exact (hnot_term h).elim
    · exact h
  unfold augBotEdges at hbot
  split_ifs at hbot with hm0
  · obtain ⟨c, hc, heq⟩ := List.mem_map.mp hbot
    have hclt : c < S.sites.length := List.mem_range.mp hc
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← heq] at h1; simp [augGridVert] at h1; wr_omega
    · rw [← heq] at h2; dsimp only at h2; rw [← h2, List.getD_eq_getElem _ _ hclt]
      exact List.getElem_mem hclt
  · simp at hbot

/-- Derives the per-path endpoint and `firstOrigIdx`/`lastOrigIdx` hypotheses required by
`extractSegmentsSpec` directly from `RealizesMatching` and `lemma_12_1_trim_arms`. -/
theorem realizesMatching_pathProps {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 2 ≤ u)
    (h2u : 2 * u ≤ S.sites.length) {M : List (ℕ × ℕ)} (hM : M ∈ rotatedCrookedMatchings u)
    {Ps : List Path} (hReal : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps)
    {F : TrimmedSegFamily S u Ps}
    (hchains : ∀ j : Fin u, F.chains j = splitPathSegs S j.1 (Ps.getD j.1 ⟨[], []⟩)
      (firstOrigIdx S (Ps.getD j.1 ⟨[], []⟩)) (lastOrigIdx S (Ps.getD j.1 ⟨[], []⟩))) :
    ∀ j : Fin u,
      let P := Ps.getD j.1 ⟨[], []⟩
      P.verts.length = P.edges.length + 1 ∧
      firstOrigIdx S P < lastOrigIdx S P ∧
      lastOrigIdx S P < P.verts.length ∧
      P.verts.getD (firstOrigIdx S P) 0 ∈ S.sites ∧
      P.verts.getD (lastOrigIdx S P) 0 ∈ S.sites := by
  have hM_len : M.length = u := (rotatedCrookedMatchings_isCrooked hu hM).1
  have hM_pm : IsPartialMatching (2 * u) M := rotatedCrookedMatchings_isPartialMatching M hM
  have hreach := paths_reach_orig hS hu h2u hM hReal
  intro j
  wr_set P := Ps.getD j.1 ⟨[], []⟩ with hP_def
  have hjM : j.1 < M.length := by wr_omega
  obtain ⟨hP, hP_first, hP_last, _⟩ := hReal.2.1 j.1 hjM
  rw [← hP_def] at hP hP_first hP_last
  have hPe : P.verts.length = P.edges.length + 1 := hP.2.2.1.symm
  have hreach_j := hreach j.1 j.2
  rw [← hP_def] at hreach_j
  have ⟨hi1_lt, hi1_v, hi1_min⟩ := firstOrigIdx_spec hreach_j
  have ⟨hi2_lt, hi2_v, hi2_max⟩ := lastOrigIdx_spec hreach_j
  have hpm_j := hM_pm.1 (M[j.1]'hjM) (List.getElem_mem hjM)
  have h0_ge : S.graph.n ≤ P.verts[0]'(by wr_omega) := by
    have hfirst_eq : P.first = P.verts[0]'(by wr_omega) := by
      unfold Path.first
      have hne := hP.1
      have hhead : ∀ (vs : List ℕ) (h : vs ≠ []),
          vs.headD 0 = vs[0]'(Nat.pos_of_ne_zero (fun h0 => h (List.eq_nil_of_length_eq_zero h0))) := by
        intro vs h; cases vs with | nil => exact (h rfl).elim | cons _ _ => rfl
      exact hhead P.verts hne
    rw [← hfirst_eq, hP_first, List.getD_eq_getElem _ _ (by rw [augTerminals_length]; exact hpm_j.1)]
    have := augTerminals_getD S (2 * u) (M[j.1]'hjM).1 hpm_j.1
    rw [List.getD_eq_getElem _ _ (by rw [augTerminals_length]; exact hpm_j.1)] at this
    rw [this]; unfold augTermVert; wr_omega
  have hlast_ge : S.graph.n ≤ P.verts[P.verts.length - 1]'(by wr_omega) := by
    have hlast_eq : P.last = P.verts[P.verts.length - 1]'(by wr_omega) := by
      unfold Path.last
      have hne := hP.1
      have hgl : ∀ (vs : List ℕ) (h : vs ≠ []),
          vs.getLastD 0 = vs[vs.length - 1]'(by cases vs with | nil => exact (h rfl).elim | cons _ _ => simp) := by
        intro vs h
        induction vs using List.reverseRecOn with
        | nil => exact (h rfl).elim
        | append_singleton _ _ _ => simp
      exact hgl P.verts hne
    rw [← hlast_eq, hP_last, List.getD_eq_getElem _ _ (by rw [augTerminals_length]; exact hpm_j.2.1)]
    have := augTerminals_getD S (2 * u) (M[j.1]'hjM).2 hpm_j.2.1
    rw [List.getD_eq_getElem _ _ (by rw [augTerminals_length]; exact hpm_j.2.1)] at this
    rw [this]; unfold augTermVert; wr_omega
  have hi1_pos : 0 < firstOrigIdx S P := by
    by_contra h0
    have h0' : firstOrigIdx S P = 0 := by wr_omega
    simp only [h0'] at hi1_v; wr_omega
  have hi2_end : lastOrigIdx S P + 1 < P.verts.length := by
    by_contra hge
    have heq : lastOrigIdx S P = P.verts.length - 1 := by wr_omega
    simp only [heq] at hi2_v; wr_omega
  have hi1_site : P.verts.getD (firstOrigIdx S P) 0 ∈ S.sites := by
    obtain ⟨he, _, hjoin⟩ := hP.2.2.2.2 ⟨firstOrigIdx S P - 1, by wr_omega⟩
    have hjoin' : Joins ((augGridGraph S (2 * u)).edge ⟨P.edges[firstOrigIdx S P - 1]'(by wr_omega), he⟩)
        (P.verts.getD (firstOrigIdx S P) 0) (P.verts.getD (firstOrigIdx S P - 1) 0) := by
      have hidx : firstOrigIdx S P - 1 + 1 = firstOrigIdx S P := by wr_omega
      rw [hidx] at hjoin
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
    have hv1 : P.verts.getD (firstOrigIdx S P) 0 < S.graph.n := by
      rwa [List.getD_eq_getElem _ _ hi1_lt]
    have hv0 : S.graph.n ≤ P.verts.getD (firstOrigIdx S P - 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact hi1_min (firstOrigIdx S P - 1) (by wr_omega) (by wr_omega)
    exact augGridGraph_cross_site hS he hv1 hv0 hjoin'
  have hi2_site : P.verts.getD (lastOrigIdx S P) 0 ∈ S.sites := by
    obtain ⟨he, _, hjoin⟩ := hP.2.2.2.2 ⟨lastOrigIdx S P, by wr_omega⟩
    have hv2 : P.verts.getD (lastOrigIdx S P) 0 < S.graph.n := by
      rwa [List.getD_eq_getElem _ _ hi2_lt]
    have hv3 : S.graph.n ≤ P.verts.getD (lastOrigIdx S P + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact hi2_max (lastOrigIdx S P + 1) (by wr_omega) (by wr_omega)
    exact augGridGraph_cross_site hS he hv2 hv3 hjoin
  have hi1_le_i2 : firstOrigIdx S P ≤ lastOrigIdx S P := by
    by_contra hlt
    have := hi2_max (firstOrigIdx S P) hi1_lt (by wr_omega)
    wr_omega
  have hi12 : firstOrigIdx S P < lastOrigIdx S P := by
    have hne := F.chains_nonempty j
    rw [hchains j, ← hP_def] at hne
    have hlen_sp : (splitPathSegs S j.1 P (firstOrigIdx S P) (lastOrigIdx S P)).length =
        (siteIndicesIn S P (firstOrigIdx S P) (lastOrigIdx S P)).length - 1 := by
      simp [splitPathSegs]
    have hlen_si : (siteIndicesIn S P (firstOrigIdx S P) (lastOrigIdx S P)).length ≤
        lastOrigIdx S P + 1 - firstOrigIdx S P := by
      unfold siteIndicesIn
      have hr : List.range (lastOrigIdx S P + 1) =
          List.range (firstOrigIdx S P) ++
          (List.range (lastOrigIdx S P + 1 - firstOrigIdx S P)).map (firstOrigIdx S P + ·) := by
        have := List.range_add (n := firstOrigIdx S P) (m := lastOrigIdx S P + 1 - firstOrigIdx S P)
        rwa [Nat.add_sub_of_le (by wr_omega)] at this
      rw [hr, List.filter_append, List.length_append]
      have h0 : (List.range (firstOrigIdx S P)).filter
          (fun i => decide (firstOrigIdx S P ≤ i ∧ P.verts.getD i 0 ∈ S.sites)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        have hlt : i < firstOrigIdx S P := List.mem_range.mp hi
        simp [Nat.not_le.mpr hlt]
      rw [h0, List.length_nil, Nat.zero_add]
      exact (List.length_filter_le _ _).trans (by simp)
    wr_omega
  exact ⟨hPe, hi12, hi2_lt, hi1_site, hi2_site⟩

/-! ## Section 2: Almost-linear budget, computable threshold, and polynomial cap -/

/-- Upper bound on `buildAugGridSpace S (4q - 4)` in terms of `(q, S.size)`. -/
def cpAugSpace (q N : ℕ) : ℕ :=
  2 + 2 * (12 * q * N + 8 * q) + 4 * q

/-- Upper bound on `buildAugGridCost S (4q - 4)` in terms of `(q, S.size)`. -/
def cpAugCost (q N : ℕ) : ℕ :=
  80 * N + (4 * q) * (100 * N + 340) + 50 * N + 450

/-- Monotone envelope of `T_RM (4q - 4, 0) k` over `N ≤ k ≤ 12 * q * N + 8 * q + rotRowsCap q`. -/
def rmEnv (T_RM : ℕ × ℕ → ℕ → ℕ) (q N : ℕ) : ℕ :=
  (List.range (12 * q * N + 8 * q + rotRowsCap q + 1 - N)).foldr
    (fun d acc => max (T_RM (4 * q - 4, 0) (N + d)) acc) 0

private theorem le_foldr_max {l : List ℕ} {f : ℕ → ℕ} {x : ℕ} (hx : x ∈ l) :
    f x ≤ l.foldr (fun y acc => max (f y) acc) 0 := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (ih htl) (le_max_right _ _)

private theorem foldr_max_eq_zero_or_mem (l : List ℕ) (f : ℕ → ℕ) :
    l.foldr (fun y acc => max (f y) acc) 0 = 0 ∨
    ∃ x ∈ l, l.foldr (fun y acc => max (f y) acc) 0 = f x := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a tl ih =>
    simp only [List.foldr_cons]
    rcases le_total (f a) (tl.foldr (fun y acc => max (f y) acc) 0) with hle | hge
    · rw [max_eq_right hle]
      rcases ih with h0 | ⟨x, hx, heq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, heq⟩
    · rw [max_eq_left hge]
      exact Or.inr ⟨a, List.mem_cons_self .., rfl⟩

theorem le_rmEnv {T_RM : ℕ × ℕ → ℕ → ℕ} {q N k : ℕ}
    (hlo : N ≤ k) (hhi : k ≤ 12 * q * N + 8 * q + rotRowsCap q) :
    T_RM (4 * q - 4, 0) k ≤ rmEnv T_RM q N := by
  unfold rmEnv
  have hmem : k - N ∈ List.range (12 * q * N + 8 * q + rotRowsCap q + 1 - N) := by
    rw [List.mem_range]; wr_omega
  have h := le_foldr_max (f := fun d => T_RM (4 * q - 4, 0) (N + d)) hmem
  rwa [Nat.add_sub_of_le hlo] at h

theorem rmEnv_eq_zero_or_exists (T_RM : ℕ × ℕ → ℕ → ℕ) (q N : ℕ) :
    rmEnv T_RM q N = 0 ∨
    ∃ k, N ≤ k ∧ k ≤ 12 * q * N + 8 * q + rotRowsCap q ∧ rmEnv T_RM q N = T_RM (4 * q - 4, 0) k := by
  unfold rmEnv
  rcases foldr_max_eq_zero_or_mem _ (fun d => T_RM (4 * q - 4, 0) (N + d)) with h0 | ⟨d, hd, heq⟩
  · exact Or.inl h0
  · rw [List.mem_range] at hd
    exact Or.inr ⟨N + d, by wr_omega, by wr_omega, heq⟩

/-- Non-`RootedMinor` budget terms of `pathsOnAllowedPairs` at `m = 4q - 4`, `u = 2q - 2`. -/
def cpPairsNonRM (q N : ℕ) : ℕ :=
  let u := 2 * q - 2
  let m := 4 * q - 4
  let K := u * Nat.factorial u
  let rCap := rotRowsCap q
  let gCap := 12 * q * N + 8 * q
  2 + (m + rCap) + encodeMatchingRowsCost m K +
    trimWorkSpace m gCap gCap + trimOutSpace m gCap + trimWitnessToPathsCost m gCap gCap + 160

/-- Total post-hit scratch + output space in `crookedPathsMain`. -/
def cpPostSpace (q N : ℕ) : ℕ :=
  let m := 4 * q - 4
  let ms := cpMaxSegs q N
  N + 6 * ms + m + m + m + N + 4 + q + (2 * ms + 3 * q + 1)

/-- Total post-hit time cost in `crookedPathsMain`. -/
def cpPostTime (q N : ℕ) : ℕ :=
  let u := 2 * q - 2
  let ms := cpMaxSegs q N
  buildSitePosCost N N + extractSegmentsCost N ms u +
    cropCapsLoopCost N ms u + cropVisitsLoopCost ms u + finalizeTxCost q ms

/-- All non-`RootedMinor` space + time budget terms of `crookedPathsMain`. -/
def crookedPathsNonRM (q N : ℕ) : ℕ :=
  let u := 2 * q - 2
  2 + 2 * cpAugSpace q N + cpAugCost q N +
    2 * genRotCrookedSpace u + genRotCrookedMatchingsCost u +
    cpPairsNonRM q N +
    2 * cpPostSpace q N + cpPostTime q N + 500

/-- Full time and space budget of `CrookedPaths` (`crookedPathsMain`) as a function of `(q, S.size)`. -/
def crookedPathsBudget (T_RM : ℕ × ℕ → ℕ → ℕ) (q N : ℕ) : ℕ :=
  crookedPathsNonRM q N + rmEnv T_RM q N

/-- Computable base threshold `cpBaseThresh q = 1000000 * (q + 1)^8 * (2q)!`. -/
def cpBaseThresh (q : ℕ) : ℕ :=
  1000000 * (q + 1) ^ 8 * Nat.factorial (2 * q)

/-- Computable threshold for `CrookedPaths`, combining `cpBaseThresh` with `θ_RM (4q - 4, 0)`. -/
def cpThresh (θ_RM : ℕ × ℕ → ℕ) (q : ℕ) : ℕ :=
  max (cpBaseThresh q) (θ_RM (4 * q - 4, 0))

theorem computable_rotRowsCap : Computable rotRowsCap := by
  unfold rotRowsCap
  have h2q : Computable (fun q : ℕ => 2 * q - 2) :=
    Primrec.nat_sub.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
      (Computable.const 2)
  have hfac : Computable (fun q : ℕ => Nat.factorial (2 * q - 2)) :=
    computable_factorial.comp h2q
  have h8q : Computable (fun q : ℕ => 8 * q - 5) :=
    Primrec.nat_sub.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 8) Computable.id)
      (Computable.const 5)
  exact Primrec.nat_add.to_comp.comp (Computable.const 1)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp h2q hfac) h8q)

theorem computable_cpBaseThresh : Computable cpBaseThresh := by
  unfold cpBaseThresh
  have hq1 : Computable (fun q : ℕ => q + 1) :=
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)
  have hq2 : Computable (fun q : ℕ => (q + 1) * (q + 1)) :=
    Primrec.nat_mul.to_comp.comp hq1 hq1
  have hq4 : Computable (fun q : ℕ => ((q + 1) * (q + 1)) * ((q + 1) * (q + 1))) :=
    Primrec.nat_mul.to_comp.comp hq2 hq2
  have hpow : Computable (fun q : ℕ => (q + 1) ^ 8) := by
    have heq : (fun q : ℕ => (q + 1) ^ 8) =
        fun q => (((q + 1) * (q + 1)) * ((q + 1) * (q + 1))) * (((q + 1) * (q + 1)) * ((q + 1) * (q + 1))) := by
      funext q; ring
    rw [heq]
    exact Primrec.nat_mul.to_comp.comp hq4 hq4
  have h2q : Computable (fun q : ℕ => 2 * q) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  have hfac : Computable (fun q : ℕ => Nat.factorial (2 * q)) :=
    computable_factorial.comp h2q
  exact Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 1000000) hpow) hfac

theorem computable_cpThresh {θ_RM : ℕ × ℕ → ℕ} (hθ : Computable θ_RM) :
    Computable (cpThresh θ_RM) := by
  unfold cpThresh
  have harg : Computable (fun q : ℕ => (4 * q - 4, 0)) :=
    Computable.pair
      (Primrec.nat_sub.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 4) Computable.id)
        (Computable.const 4))
      (Computable.const 0)
  exact Primrec.nat_max.to_comp.comp computable_cpBaseThresh (hθ.comp harg)

set_option maxHeartbeats 400000 in
/-- Elementary linear bound: `crookedPathsNonRM q N ≤ cpBaseThresh q * (N + 1)` for all `q, N`. -/
theorem crookedPathsNonRM_le_baseThresh (q N : ℕ) :
    crookedPathsNonRM q N ≤ cpBaseThresh q * (N + 1) := by
  wr_set Q := q + 1
  wr_set F := Nat.factorial (2 * q)
  have hQ1 : 1 ≤ Q := by wr_omega
  have hQ2 : Q ≤ Q ^ 2 := by wr_nlinarith
  have hQ3 : Q ^ 2 ≤ Q ^ 3 := by wr_nlinarith
  have hQ4 : Q ^ 3 ≤ Q ^ 4 := by wr_nlinarith
  have hQ5 : Q ^ 4 ≤ Q ^ 5 := by wr_nlinarith
  have hQ6 : Q ^ 5 ≤ Q ^ 6 := by wr_nlinarith
  have hQ7 : Q ^ 6 ≤ Q ^ 7 := by wr_nlinarith
  have hQ8 : Q ^ 7 ≤ Q ^ 8 := by wr_nlinarith
  have hF1 : 1 ≤ F := Nat.factorial_pos (2 * q)
  have hfac_le : Nat.factorial (2 * q - 2) ≤ F := Nat.factorial_le (by wr_omega)
  have hP : Q ^ 8 ≤ Q ^ 8 * F := Nat.le_mul_of_pos_right _ hF1
  have hu_le : 2 * q - 2 ≤ 2 * Q := by wr_omega
  have hm_le : 4 * q - 4 ≤ 4 * Q := by wr_omega
  have hq_le : q ≤ Q := by wr_omega
  have hqN : q * N ≤ Q * N := Nat.mul_le_mul_right N hq_le
  have hN_le : N ≤ Q * N := Nat.le_mul_of_pos_left N hQ1
  have hQN_exp : Q * (N + 1) = Q * N + Q := by first | (clear_value *; ring1) | ring
  have h1QN : 1 ≤ Q * (N + 1) := Nat.mul_pos hQ1 (Nat.succ_pos N)
  have hms_le : cpMaxSegs q N ≤ 49 * Q ^ 2 * (N + 1) := by
    unfold cpMaxSegs
    have h1 : (12 * q - 10) * N + 8 * q - 7 ≤ 12 * Q * (N + 1) := by
      have ha : (12 * q - 10) * N ≤ 12 * Q * N := Nat.mul_le_mul_right N (by wr_omega)
      have hb : 8 * q ≤ 12 * Q := by wr_omega
      have hc : (12 * q - 10) * N + 8 * q - 7 ≤ (12 * q - 10) * N + 8 * q := Nat.sub_le _ _
      wr_linarith
    have h2 : (2 * q - 2) * ((12 * q - 10) * N + 8 * q - 7) ≤ (2 * Q) * (12 * Q * (N + 1)) :=
      Nat.mul_le_mul hu_le h1
    have h1le : 1 ≤ Q ^ 2 * (N + 1) := by wr_nlinarith
    wr_nlinarith
  have hrot_le : rotRowsCap q ≤ 16 * Q ^ 2 * F + 1 := by
    unfold rotRowsCap
    have h1 : (2 * q - 2) * Nat.factorial (2 * q - 2) ≤ 2 * Q * F := Nat.mul_le_mul hu_le hfac_le
    have h2 : (2 * q - 2) * Nat.factorial (2 * q - 2) * (8 * q - 5) ≤ (2 * Q * F) * (8 * Q) :=
      Nat.mul_le_mul h1 (by wr_omega)
    wr_nlinarith
  have haug_le : 2 * cpAugSpace q N + cpAugCost q N ≤ 1000 * Q * (N + 1) + 2000 * Q := by
    unfold cpAugSpace cpAugCost
    have h12 : 12 * q * N = 12 * (q * N) := by first | (clear_value *; ring1) | ring
    have h4q : 4 * q * (100 * N + 340) = 400 * (q * N) + 1360 * q := by first | (clear_value *; ring1) | ring
    have h1000 : 1000 * Q * (N + 1) = 1000 * (Q * N) + 1000 * Q := by first | (clear_value *; ring1) | ring
    wr_linarith
  have hgen_le : 2 * genRotCrookedSpace (2 * q - 2) + genRotCrookedMatchingsCost (2 * q - 2) ≤
      2000 * Q ^ 2 * F + 1000 * Q := by
    unfold genRotCrookedSpace genRotCrookedMatchingsCost
    have h1 : (2 * q - 2) * Nat.factorial (2 * q - 2) ≤ 2 * Q * F := Nat.mul_le_mul hu_le hfac_le
    have h2 : (2 * q - 2) * Nat.factorial (2 * q - 2) * (1 + 2 * (2 * q - 2)) ≤ (2 * Q * F) * (5 * Q) :=
      Nat.mul_le_mul h1 (by wr_omega)
    have h3 : Nat.factorial (2 * q - 2) * (210 * (2 * q - 2) + 250) + 120 ≤ 800 * Q * F := by
      have ha : Nat.factorial (2 * q - 2) * (210 * (2 * q - 2) + 250) ≤ F * (670 * Q) :=
        Nat.mul_le_mul hfac_le (by wr_omega)
      have hb : 1 ≤ Q * F := Nat.mul_pos hQ1 hF1
      wr_nlinarith
    have h4 : (2 * q - 2) * (Nat.factorial (2 * q - 2) * (210 * (2 * q - 2) + 250) + 120) ≤
        (2 * Q) * (800 * Q * F) := Nat.mul_le_mul hu_le h3
    wr_nlinarith
  have hpairs_le : cpPairsNonRM q N ≤ 40000 * Q ^ 2 * F * (N + 1) + 40000 * Q ^ 2 * F := by
    have hK_le : (2 * q - 2) * Nat.factorial (2 * q - 2) ≤ 2 * Q * F := Nat.mul_le_mul hu_le hfac_le
    have henc_le : encodeMatchingRowsCost (4 * q - 4) ((2 * q - 2) * Nat.factorial (2 * q - 2)) ≤
        1480 * Q ^ 2 * F + 140 * Q + 150 := by
      unfold encodeMatchingRowsCost
      have h := Nat.mul_le_mul (show 130 * (4 * q - 4) + 220 ≤ 740 * Q by wr_omega) hK_le
      have hr : 740 * Q * (2 * Q * F) = 1480 * Q ^ 2 * F := by first | (clear_value *; ring1) | ring
      wr_linarith
    have hgCap_le : 12 * q * N + 8 * q ≤ 12 * Q * (N + 1) := by
      have h12 : 12 * q * N = 12 * (q * N) := by first | (clear_value *; ring1) | ring
      have hQ12 : 12 * Q * (N + 1) = 12 * (Q * N) + 12 * Q := by first | (clear_value *; ring1) | ring
      wr_linarith
    have htw_le : trimWorkSpace (4 * q - 4) (12 * q * N + 8 * q) (12 * q * N + 8 * q) ≤
        600 * Q ^ 2 * (N + 1) := by
      unfold trimWorkSpace
      have h1 : 6 * (12 * q * N + 8 * q + (12 * q * N + 8 * q)) + 3 ≤ 150 * Q * (N + 1) := by
        wr_linarith
      calc (4 * q - 4) * (6 * (12 * q * N + 8 * q + (12 * q * N + 8 * q)) + 3)
          ≤ (4 * Q) * (150 * Q * (N + 1)) := Nat.mul_le_mul hm_le h1
        _ = 600 * Q ^ 2 * (N + 1) := by first | (clear_value *; ring1) | ring
    have hto_le : trimOutSpace (4 * q - 4) (12 * q * N + 8 * q) ≤
        120 * Q ^ 2 * (N + 1) + 1 := by
      unfold trimOutSpace
      have h1 : 2 * (12 * q * N + 8 * q) + 3 ≤ 30 * Q * (N + 1) := by wr_linarith
      have h2 : (4 * q - 4) * (2 * (12 * q * N + 8 * q) + 3) ≤ 120 * Q ^ 2 * (N + 1) :=
        calc (4 * q - 4) * (2 * (12 * q * N + 8 * q) + 3)
            ≤ (4 * Q) * (30 * Q * (N + 1)) := Nat.mul_le_mul hm_le h1
          _ = 120 * Q ^ 2 * (N + 1) := by first | (clear_value *; ring1) | ring
      wr_omega
    have htc_le : trimWitnessToPathsCost (4 * q - 4) (12 * q * N + 8 * q) (12 * q * N + 8 * q) ≤
        33000 * Q ^ 2 * (N + 1) + 300 := by
      unfold trimWitnessToPathsCost
      have h1 : 210 * (12 * q * N + 8 * q) + 400 * (12 * q * N + 8 * q) + 700 ≤ 8250 * Q * (N + 1) := by
        wr_linarith
      have h2 : (4 * q - 4) * (210 * (12 * q * N + 8 * q) + 400 * (12 * q * N + 8 * q) + 700) ≤
          33000 * Q ^ 2 * (N + 1) :=
        calc (4 * q - 4) * (210 * (12 * q * N + 8 * q) + 400 * (12 * q * N + 8 * q) + 700)
            ≤ (4 * Q) * (8250 * Q * (N + 1)) := Nat.mul_le_mul hm_le h1
          _ = 33000 * Q ^ 2 * (N + 1) := by first | (clear_value *; ring1) | ring
      exact Nat.add_le_add_right h2 300
    have hQ2_F0 : Q ^ 2 ≤ Q ^ 2 * F := Nat.le_mul_of_pos_right (Q ^ 2) hF1
    have hQ2_F : Q ^ 2 * (N + 1) ≤ Q ^ 2 * F * (N + 1) := Nat.mul_le_mul_right (N + 1) hQ2_F0
    have hQ1_F : Q ≤ Q ^ 2 * F := le_trans hQ2 hQ2_F0
    have h1_F : 1 ≤ Q ^ 2 * F := le_trans hQ1 hQ1_F
    unfold cpPairsNonRM
    wr_linarith
  have hpostS_le : 2 * cpPostSpace q N ≤ 1000 * Q ^ 2 * (N + 1) := by
    unfold cpPostSpace
    have hQ2N : Q * (N + 1) ≤ Q ^ 2 * (N + 1) := Nat.mul_le_mul_right (N + 1) hQ2
    have hN1 : N ≤ Q ^ 2 * (N + 1) := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ (by wr_nlinarith))
    have hQ1N : Q ≤ Q ^ 2 * (N + 1) := le_trans hQ2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))
    have h1Q2N : 1 ≤ Q ^ 2 * (N + 1) := le_trans hQ1 hQ1N
    wr_linarith
  have hfind_le : findCrookedSplitCost (2 * q - 2) ≤ 3400 * Q ^ 2 := by
    unfold findCrookedSplitCost
    have hsq : (2 * q - 2) * (2 * q - 2) ≤ 4 * Q ^ 2 :=
      calc (2 * q - 2) * (2 * q - 2) ≤ (2 * Q) * (2 * Q) := Nat.mul_le_mul hu_le hu_le
        _ = 4 * Q ^ 2 := by first | (clear_value *; ring1) | ring
    wr_linarith
  have htry_le : trySingleCropCost (2 * q - 2) ≤ 3500 * Q ^ 2 := by
    unfold trySingleCropCost; wr_linarith
  have hdoub_le : doDoubleCropCost (2 * q - 2) ≤ 7500 * Q ^ 3 := by
    unfold doDoubleCropCost
    have h1 : (2 * q - 2) * (findCrookedSplitCost (2 * q - 2) + 120) ≤ 7040 * Q ^ 3 :=
      calc (2 * q - 2) * (findCrookedSplitCost (2 * q - 2) + 120)
          ≤ (2 * Q) * (3520 * Q ^ 2) := Nat.mul_le_mul hu_le (by wr_linarith)
        _ = 7040 * Q ^ 3 := by first | (clear_value *; ring1) | ring
    wr_linarith
  have hcapStep_le : cropCapStepCost (2 * q - 2) ≤ 15000 * Q ^ 3 := by
    unfold cropCapStepCost findActiveSliceCost; wr_linarith
  have hvisStep_le : cropVisitStepCost (2 * q - 2) ≤ 25000 * Q ^ 3 := by
    unfold cropVisitStepCost; wr_linarith
  have hpostT_le : cpPostTime q N ≤ 3000000 * Q ^ 5 * (N + 1) := by
    unfold cpPostTime buildSitePosCost extractSegmentsCost cropCapsLoopCost cropVisitsLoopCost
      findTwoVisitsCost finalizeTxCost finalizeThinCost finalizeCrossCost emitFinalTxCost
    have h1 : cpMaxSegs q N * (cropCapStepCost (2 * q - 2) + 55) ≤
        737695 * Q ^ 5 * (N + 1) :=
      calc cpMaxSegs q N * (cropCapStepCost (2 * q - 2) + 55)
          ≤ (49 * Q ^ 2 * (N + 1)) * (15055 * Q ^ 3) := Nat.mul_le_mul hms_le (by wr_linarith)
        _ = 737695 * Q ^ 5 * (N + 1) := by first | (clear_value *; ring1) | ring
    have h2 : cpMaxSegs q N * (cropVisitStepCost (2 * q - 2) + (120 * (2 * q - 2) + 80) + 50) ≤
        1244600 * Q ^ 5 * (N + 1) :=
      calc cpMaxSegs q N * (cropVisitStepCost (2 * q - 2) + (120 * (2 * q - 2) + 80) + 50)
          ≤ (49 * Q ^ 2 * (N + 1)) * (25400 * Q ^ 3) := Nat.mul_le_mul hms_le (by wr_linarith)
        _ = 1244600 * Q ^ 5 * (N + 1) := by first | (clear_value *; ring1) | ring
    have hQ5_ge_Q3 : Q ^ 3 ≤ Q ^ 5 * (N + 1) :=
      le_trans (le_trans hQ4 hQ5) (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))
    have hQ5_ge_Q2N : Q ^ 2 * (N + 1) ≤ Q ^ 5 * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) (le_trans hQ3 (le_trans hQ4 hQ5))
    have hQ5_ge_N : N ≤ Q ^ 5 * (N + 1) :=
      le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hQ1))
    have hQ5_ge_Q : Q ≤ Q ^ 5 * (N + 1) := le_trans (le_trans hQ2 hQ3) hQ5_ge_Q3
    have hQ5_ge_1 : 1 ≤ Q ^ 5 * (N + 1) := le_trans hQ1 hQ5_ge_Q
    have hQ5_ge_Q2 : Q ^ 2 ≤ Q ^ 5 * (N + 1) := le_trans hQ3 hQ5_ge_Q3
    wr_linarith
  by_cases hq2 : q ≤ 1
  · clear hQ1 hQ2 hQ3 hQ4 hQ5 hQ6 hQ7 hQ8 hF1 hfac_le hP hu_le hm_le hq_le hqN hN_le hQN_exp h1QN
      hms_le hrot_le haug_le hgen_le hpairs_le hpostS_le hfind_le htry_le hdoub_le hcapStep_le
      hvisStep_le hpostT_le
    rcases (show q = 0 ∨ q = 1 by wr_omega) with rfl | rfl
    · simp only [crookedPathsNonRM, cpAugSpace, cpAugCost, genRotCrookedSpace, genRotCrookedMatchingsCost,
        cpPairsNonRM, encodeMatchingRowsCost, trimWorkSpace, trimOutSpace, trimWitnessToPathsCost,
        cpPostSpace, cpPostTime, cpMaxSegs, rotRowsCap, buildSitePosCost, extractSegmentsCost,
        cropCapsLoopCost, cropCapStepCost, findActiveSliceCost, trySingleCropCost, doDoubleCropCost,
        findCrookedSplitCost, cropVisitsLoopCost, cropVisitStepCost, findTwoVisitsCost, finalizeTxCost,
        finalizeThinCost, finalizeCrossCost, emitFinalTxCost, cpBaseThresh]
      norm_num; wr_omega
    · simp only [crookedPathsNonRM, cpAugSpace, cpAugCost, genRotCrookedSpace, genRotCrookedMatchingsCost,
        cpPairsNonRM, encodeMatchingRowsCost, trimWorkSpace, trimOutSpace, trimWitnessToPathsCost,
        cpPostSpace, cpPostTime, cpMaxSegs, rotRowsCap, buildSitePosCost, extractSegmentsCost,
        cropCapsLoopCost, cropCapStepCost, findActiveSliceCost, trySingleCropCost, doDoubleCropCost,
        findCrookedSplitCost, cropVisitsLoopCost, cropVisitStepCost, findTwoVisitsCost, finalizeTxCost,
        finalizeThinCost, finalizeCrossCost, emitFinalTxCost, cpBaseThresh]
      norm_num; wr_omega
  · have hQ3_ge : 27 ≤ Q ^ 3 := by
      have h3 : 3 ≤ Q := by wr_omega
      have h9 : 9 ≤ Q * Q := Nat.mul_le_mul h3 h3
      have h27 : 27 ≤ Q * Q * Q := Nat.mul_le_mul h9 h3
      have hr : Q * Q * Q = Q ^ 3 := by first | (clear_value *; ring1) | ring
      wr_omega
    have hQ5_8 : 27 * Q ^ 5 ≤ Q ^ 8 := by
      calc 27 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right (Q ^ 5) hQ3_ge
        _ = Q ^ 8 := by first | (clear_value *; ring1) | ring
    have hQ2_8 : Q ^ 2 ≤ Q ^ 8 := le_trans hQ3 (le_trans hQ4 (le_trans hQ5 (le_trans hQ6 (le_trans hQ7 hQ8))))
    have hQ1_8 : Q ≤ Q ^ 8 := le_trans hQ2 hQ2_8
    have hQ5F : 27 * (Q ^ 5 * (N + 1)) ≤ Q ^ 8 * F * (N + 1) := by
      have h1 : 27 * Q ^ 5 ≤ Q ^ 8 * F := le_trans hQ5_8 hP
      have h2 := Nat.mul_le_mul_right (N + 1) h1
      have hr : 27 * Q ^ 5 * (N + 1) = 27 * (Q ^ 5 * (N + 1)) := by first | (clear_value *; ring1) | ring
      wr_omega
    have hQ2F : Q ^ 2 * F * (N + 1) ≤ Q ^ 8 * F * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) (Nat.mul_le_mul_right F hQ2_8)
    have hQ2FN : Q ^ 2 * F ≤ Q ^ 8 * F * (N + 1) :=
      le_trans (Nat.le_mul_of_pos_right (Q ^ 2 * F) (Nat.succ_pos N)) hQ2F
    have hQ2N : Q ^ 2 * (N + 1) ≤ Q ^ 8 * F * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) (le_trans hQ2_8 hP)
    have hQN : Q * (N + 1) ≤ Q ^ 8 * F * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) (le_trans hQ1_8 hP)
    have hQ_le : Q ≤ Q ^ 8 * F * (N + 1) :=
      le_trans (Nat.le_mul_of_pos_right Q (Nat.succ_pos N)) hQN
    have h1_le : 1 ≤ Q ^ 8 * F * (N + 1) := le_trans hQ1 hQ_le
    have hB_eq : cpBaseThresh q * (N + 1) = 1000000 * (Q ^ 8 * F * (N + 1)) := by
      unfold cpBaseThresh; dsimp only [Q, F]; ring
    rw [hB_eq]; unfold crookedPathsNonRM
    wr_linarith

theorem almostLinear_crookedPathsNonRM : AlmostLinear crookedPathsNonRM := by
  refine AlmostLinear.of_le (fun q N => ?_)
    (AlmostLinear.linear computable_cpBaseThresh computable_cpBaseThresh)
  have h := crookedPathsNonRM_le_baseThresh q N
  wr_linarith

theorem almostLinear_rmEnv {T_RM : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T_RM) :
    AlmostLinear (rmEnv T_RM) := by
  obtain ⟨C, hC, hbound⟩ := hT
  let M : ℕ → ℕ := fun q => 20 * q + rotRowsCap q + 1
  have hM : Computable M := by
    dsimp only [M]
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 20) Computable.id)
        computable_rotRowsCap)
      (Computable.const 1)
  have harg : Computable (fun q : ℕ => (4 * q - 4, 0)) :=
    Computable.pair
      (Primrec.nat_sub.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 4) Computable.id)
        (Computable.const 4))
      (Computable.const 0)
  refine ⟨fun q j => C (4 * q - 4, 0) j * (M q * M q),
    Primrec.nat_mul.to_comp.comp
      (hC.comp (harg.comp Computable.fst) Computable.snd)
      (Primrec.nat_mul.to_comp.comp (hM.comp Computable.fst) (hM.comp Computable.fst)),
    fun q N j => ?_⟩
  rcases rmEnv_eq_zero_or_exists T_RM q N with h0 | ⟨k, _, hk_le, hEq⟩
  · rw [h0]; simp only [Nat.cast_zero]; positivity
  · rw [hEq]
    have hbase : (k : ℝ) + 2 ≤ (M q : ℝ) * ((N : ℝ) + 2) := by
      have hnat : k + 2 ≤ M q * (N + 2) := by
        dsimp only [M]
        have h1 : 12 * q * N ≤ 20 * q * N := Nat.mul_le_mul_right N (by wr_omega)
        wr_nlinarith
      exact_mod_cast hnat
    have hexp_pos : (0 : ℝ) ≤ 1 + 1 / ((j : ℝ) + 1) := by positivity
    have hexp_le : (1 : ℝ) + 1 / ((j : ℝ) + 1) ≤ 2 := by
      have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; wr_linarith [Nat.cast_nonneg (α := ℝ) j]
      wr_linarith
    have hM1 : (1 : ℝ) ≤ (M q : ℝ) := by
      dsimp only [M]; push_cast; wr_linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) (rotRowsCap q)]
    have hM_rpow : (M q : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) ≤ (M q : ℝ) * (M q : ℝ) := by
      calc (M q : ℝ) ^ (1 + 1 / ((j : ℝ) + 1))
          ≤ (M q : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hexp_le
        _ = (M q : ℝ) * (M q : ℝ) := by rw [Real.rpow_two, sq]
    have hpow : ((k : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) ≤
        ((M q : ℝ) * (M q : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := by
      calc ((k : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1))
          ≤ ((M q : ℝ) * ((N : ℝ) + 2)) ^ (1 + 1 / ((j : ℝ) + 1)) :=
            Real.rpow_le_rpow (by positivity) hbase hexp_pos
        _ = (M q : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ ((M q : ℝ) * (M q : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hM_rpow (by positivity)
    push_cast
    calc (T_RM (4 * q - 4, 0) k : ℝ)
        ≤ (C (4 * q - 4, 0) j : ℝ) * ((k : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := hbound (4 * q - 4, 0) k j
      _ ≤ (C (4 * q - 4, 0) j : ℝ) * (((M q : ℝ) * (M q : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = (C (4 * q - 4, 0) j : ℝ) * ((M q : ℝ) * (M q : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := by
          ring

theorem almostLinear_crookedPathsBudget {T_RM : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T_RM) :
    AlmostLinear (crookedPathsBudget T_RM) :=
  AlmostLinear.add almostLinear_crookedPathsNonRM (almostLinear_rmEnv hT)

theorem crookedPathsBudget_poly_cap {T_RM : ℕ × ℕ → ℕ → ℕ} {θ_RM : ℕ × ℕ → ℕ} {dSpace_RM : ℕ}
    (hcap : ∀ a d N, θ_RM (a, d) ≤ N → T_RM (a, d) N ≤ (N + 2) ^ dSpace_RM)
    {q N : ℕ} (_hq : 4 ≤ q) (hN : cpThresh θ_RM q ≤ N) :
    crookedPathsBudget T_RM q N ≤ (N + 2) ^ (2 * dSpace_RM + 3) := by
  have hbase_le : cpBaseThresh q ≤ N := le_trans (le_max_left _ _) hN
  have hrm_th : θ_RM (4 * q - 4, 0) ≤ N := le_trans (le_max_right _ _) hN
  have hnonRM : crookedPathsNonRM q N ≤ (N + 2) ^ 2 := by
    have h1 := crookedPathsNonRM_le_baseThresh q N
    have h2 : cpBaseThresh q * (N + 1) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_nlinarith
  have hrm : rmEnv T_RM q N ≤ (N + 2) ^ (2 * dSpace_RM) := by
    rcases rmEnv_eq_zero_or_exists T_RM q N with h0 | ⟨k, hNk, hk_le, hEq⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [hEq]
      have h1 : T_RM (4 * q - 4, 0) k ≤ (k + 2) ^ dSpace_RM :=
        hcap (4 * q - 4) 0 k (le_trans hrm_th hNk)
      have hrot_le : 12 * q + 8 * q + rotRowsCap q + 2 ≤ cpBaseThresh q := by
        unfold rotRowsCap cpBaseThresh
        have h1' : (2 * q - 2) * Nat.factorial (2 * q - 2) ≤ (2 * (q + 1)) * Nat.factorial (2 * q) :=
          Nat.mul_le_mul (by wr_omega) (Nat.factorial_le (by wr_omega))
        have h2' : (2 * q - 2) * Nat.factorial (2 * q - 2) * (8 * q - 5) ≤
            (2 * (q + 1) * Nat.factorial (2 * q)) * (8 * (q + 1)) :=
          Nat.mul_le_mul h1' (by wr_omega)
        have hpow : (q + 1) ^ 2 ≤ (q + 1) ^ 8 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
        have hfac1 : 1 ≤ Nat.factorial (2 * q) := Nat.factorial_pos _
        have hmul1 : 16 * (q + 1) ^ 2 * Nat.factorial (2 * q) ≤
            16 * (q + 1) ^ 8 * Nat.factorial (2 * q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hpow)
        wr_nlinarith
      have hk2 : k + 2 ≤ (N + 2) ^ 2 := by
        have hlin : 12 * q * N + 8 * q + rotRowsCap q + 2 ≤ (12 * q + 8 * q + rotRowsCap q + 2) * (N + 1) := by
          wr_nlinarith
        have hmul : (12 * q + 8 * q + rotRowsCap q + 2) * (N + 1) ≤ (N + 2) * (N + 2) :=
          Nat.mul_le_mul (by wr_omega) (by wr_omega)
        wr_nlinarith
      calc T_RM (4 * q - 4, 0) k ≤ (k + 2) ^ dSpace_RM := h1
        _ ≤ ((N + 2) ^ 2) ^ dSpace_RM := Nat.pow_le_pow_left hk2 dSpace_RM
        _ = (N + 2) ^ (2 * dSpace_RM) := by rw [← pow_mul]
  have hpow1 : (N + 2) ^ 2 ≤ (N + 2) ^ (2 * dSpace_RM + 2) :=
    Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hpow2 : (N + 2) ^ (2 * dSpace_RM) ≤ (N + 2) ^ (2 * dSpace_RM + 2) :=
    Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hpow3 : 2 * (N + 2) ^ (2 * dSpace_RM + 2) ≤ (N + 2) ^ (2 * dSpace_RM + 3) := by
    conv_rhs => rw [pow_succ']
    exact Nat.mul_le_mul_right ((N + 2) ^ (2 * dSpace_RM + 2)) (by wr_omega)
  unfold crookedPathsBudget
  wr_omega


end MinorDecomp
