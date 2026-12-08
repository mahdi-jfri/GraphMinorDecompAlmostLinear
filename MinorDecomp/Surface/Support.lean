module

public import MinorDecomp.Surface.Linkage
import MinorDecomp.Wram.FastArithHook

/-!
# Support of a linkage at a cycle, and parts of a linkage

The proof of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), uses two facts about a linkage on radial paths that agrees with its radial paths outside
cycle `i`:

* it is supported at every cycle `k ≥ i`: outside the closed inner graph of cycle
  `k` it is the union of the prefixes of its radial paths through their first contact with cycle `k`
  (`IsRayLinkage.supported`);
* each of its paths agrees with its own two radial paths outside every cycle `j > i` (Lemma 10.3,
  part 3), so the paths at any set of positions again form a linkage on radial paths outside cycle
  `j` (`IsRayLinkage.sub`).
-/

namespace MinorDecomp

public section

namespace TracedMap

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {hs : 0 < s} {K : ℕ} {P : Fin K → Path}

/-- Every selected radial path is a radial path of the list. -/
theorem mem_selectedRays {pairs : List (ℕ × ℕ)} {Q : Path} (hQ : Q ∈ selectedRays P pairs) :
    ∃ x, Q = P x := by
  simp only [selectedRays, List.mem_flatMap] at hQ
  obtain ⟨q, _, hq⟩ := hQ
  split_ifs at hq with h
  · rcases List.mem_pair.mp hq with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · simp at hq

/-- The facts about one radial path at cycle `k` that the support uses: its first contact with `C k`
is at the index `findIdx`, the radial path is outside cycle `k` up to that index, and in the closed
inner graph of cycle `k` after it. -/
private theorem ray_at_ring (hCyl : R.IsCylindrical) (hP : T.IsRays hR arcChoice hN hs P)
    (x : Fin K) (k : Fin s) :
    ∃ a₀, ∃ ha : a₀ < (P x).verts.length,
      (P x).verts.findIdx (fun v => decide (v ∈ (C k).verts)) = a₀ ∧
      (∀ j (_hj : j ≤ a₀), (P x).verts[j]'(by wr_omega) ∈ (T.ringOuter hR arcChoice hN k).verts) ∧
      (∀ j (_hj : j < a₀) (hj' : j < (P x).edges.length),
        (P x).edges[j] ∈ (T.ringOuter hR arcChoice hN k).edges) ∧
      (∀ j (hj : j < (P x).verts.length), a₀ < j →
        (P x).verts[j] ∈ (T.ringClosedInner hR arcChoice hN k).verts) ∧
      (∀ j (hj : j < (P x).edges.length), a₀ ≤ j →
        (P x).edges[j] ∈ (T.ringClosedInner hR arcChoice hN k).edges) := by
  have hΓ := T.fullTrace_isCycle hR (hN.grounded k) (hN.avoids_center k)
  have hlast : (P x).last ∈
      (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded k) (hN.avoids_center k))).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ k from Nat.zero_le _)).1
      (hP.1 x).1.2.2.1
  obtain ⟨a₀, a₁, ha01, ha1lt, hV_iff, hE_iff, hprefV, hprefE, _, hsufV, hsufE, _, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓ (hN.separates k)
      (T.trackNodes_fullTrace_subset hR (hN.grounded k) (hN.avoids_center k))
      (hP.1 x).1.1 (hP.1 x).1.2.1 hlast ((hP.1 x).2 k)
  have hfind : (P x).verts.findIdx (fun v => decide (v ∈ (C k).verts)) = a₀ := by
    rw [List.findIdx_eq (by wr_omega)]
    refine ⟨decide_eq_true ((hV_iff ⟨a₀, by wr_omega⟩).mpr ⟨le_refl _, ha01⟩), fun j hj => ?_⟩
    refine decide_eq_false fun hmem => ?_
    have := (hV_iff ⟨j, by wr_omega⟩).mp hmem
    dsimp only at this
    wr_omega
  refine ⟨a₀, by wr_omega, hfind, fun j hj => hprefV j hj, fun j hj hj' => hprefE j hj, ?_, ?_⟩
  · intro j hj hlt
    by_cases hle : j ≤ a₁
    · exact Or.inr ((hV_iff ⟨j, hj⟩).mpr ⟨by dsimp only; wr_omega, hle⟩)
    · exact Or.inl (hsufV j hj (by wr_omega))
  · intro j hj hle
    by_cases hlt : j < a₁
    · exact Or.inr ((hE_iff ⟨j, hj⟩).mpr ⟨hle, hlt⟩)
    · exact Or.inl (hsufE j hj (by wr_omega))

/-- **Support at a cycle** (Lemma 10.1): a linkage on radial paths that agrees with its
radial paths outside cycle `i` is supported at every cycle `k ≥ i`. -/
theorem IsRayLinkage.supported (hCyl : R.IsCylindrical) (hP : T.IsRays hR arcChoice hN hs P)
    {pairs : List (ℕ × ℕ)} {L : List Path} {i k : Fin s}
    (h : IsRayLinkage S P pairs L (T.ringOuter hR arcChoice hN i)) (hik : i ≤ k) :
    IsSupportedAt L (selectedRays P pairs) (T.ringClosedInner hR arcChoice hN k) (C k) := by
  have hcot : IsCoterminal L (selectedRays P pairs) (T.ringOuter hR arcChoice hN k) :=
    (h.mono (ringOuter_anti arcChoice hN hik)).2.2.2
  have hΓ := T.fullTrace_isCycle hR (hN.grounded k) (hN.avoids_center k)
  obtain ⟨_, _, _, hIO_union, _, hE_union, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ (hN.separates k)
  obtain ⟨hlen, hpath, _⟩ := h.2.1
  have hLpath : ∀ Q ∈ L, Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
    intro Q hQ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hQ
    have := (hpath j (by wr_omega)).1
    rwa [List.getD_eq_getElem _ _ hj] at this
  -- A vertex or edge of `L` outside the closed inner graph is outside cycle `k`.
  have hvO : ∀ v ∈ (unionPaths L).verts, v ∉ (T.ringClosedInner hR arcChoice hN k).verts →
      v ∈ (unionPaths (selectedRays P pairs)).verts ∧
        v ∈ (T.ringOuter hR arcChoice hN k).verts := by
    rintro v ⟨Q, hQ, hvQ⟩ hnot
    have hlt : v < S.graph.n := (hLpath Q hQ).2.2.2.1 v hvQ
    have hio : v ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded k) (hN.avoids_center k))).verts ∪
        (T.ringOuter hR arcChoice hN k).verts := by
      change v ∈ _ ∪ (T.outerSubgraph arcChoice _).verts
      rw [hIO_union]; exact hlt
    have hO : v ∈ (T.ringOuter hR arcChoice hN k).verts :=
      hio.resolve_left fun hI => hnot (Or.inl hI)
    have hmem : v ∈ (unionPaths L).verts ∩ (T.ringOuter hR arcChoice hN k).verts :=
      ⟨⟨Q, hQ, hvQ⟩, hO⟩
    rw [hcot.1] at hmem
    exact hmem
  have heO : ∀ e ∈ (unionPaths L).edges, e ∉ (T.ringClosedInner hR arcChoice hN k).edges →
      e ∈ (unionPaths (selectedRays P pairs)).edges ∧
        e ∈ (T.ringOuter hR arcChoice hN k).edges := by
    rintro e ⟨Q, hQ, heQ⟩ hnot
    have hlt : e < S.graph.m := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp heQ
      exact ((hLpath Q hQ).2.2.2.2 ⟨j, hj⟩).1
    have hio : e ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded k) (hN.avoids_center k))).edges ∪
        (T.ringOuter hR arcChoice hN k).edges := by
      change e ∈ _ ∪ (T.outerSubgraph arcChoice _).edges
      rw [hE_union]; exact hlt
    have hO : e ∈ (T.ringOuter hR arcChoice hN k).edges :=
      hio.resolve_left fun hI => hnot (Or.inl hI)
    have hmem : e ∈ (unionPaths L).edges ∩ (T.ringOuter hR arcChoice hN k).edges :=
      ⟨⟨Q, hQ, heQ⟩, hO⟩
    rw [hcot.2] at hmem
    exact hmem
  refine ⟨fun v hv => ?_, fun e he => ?_, ?_, ?_⟩
  · by_cases hI : v ∈ (T.ringClosedInner hR arcChoice hN k).verts
    · exact Or.inl hI
    · right
      obtain ⟨⟨Q, hQ, hvQ⟩, _⟩ := hvO v hv hI
      obtain ⟨x, rfl⟩ := mem_selectedRays hQ
      obtain ⟨a₀, ha, hfind, _, _, hin, _⟩ := ray_at_ring hCyl hP x k
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvQ
      refine ⟨_, List.mem_map_of_mem hQ, ?_⟩
      have hjle : j ≤ a₀ := by
        by_contra hgt
        exact hI (hin j hj (by wr_omega))
      change _ ∈ List.take _ _
      rw [hfind]
      exact List.mem_take_iff_getElem.mpr ⟨j, by wr_omega, rfl⟩
  · by_cases hI : e ∈ (T.ringClosedInner hR arcChoice hN k).edges
    · exact Or.inl hI
    · right
      obtain ⟨⟨Q, hQ, heQ⟩, _⟩ := heO e he hI
      obtain ⟨x, rfl⟩ := mem_selectedRays hQ
      obtain ⟨a₀, ha, hfind, _, _, _, hin⟩ := ray_at_ring hCyl hP x k
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp heQ
      refine ⟨_, List.mem_map_of_mem hQ, ?_⟩
      have hjlt : j < a₀ := by
        by_contra hge
        exact hI (hin j hj (by wr_omega))
      change _ ∈ List.take _ _
      rw [hfind]
      exact List.mem_take_iff_getElem.mpr ⟨j, by wr_omega, rfl⟩
  · rintro v ⟨Q', hQ', hvQ'⟩
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hQ'
    obtain ⟨x, rfl⟩ := mem_selectedRays hQ
    obtain ⟨a₀, ha, hfind, hout, _, _, _⟩ := ray_at_ring hCyl hP x k
    change _ ∈ List.take _ _ at hvQ'
    rw [hfind] at hvQ'
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hvQ'
    have hmem : (P x).verts[j] ∈ (unionPaths (selectedRays P pairs)).verts ∩
        (T.ringOuter hR arcChoice hN k).verts :=
      ⟨⟨P x, hQ, List.getElem_mem _⟩, hout j (by wr_omega)⟩
    rw [← hcot.1] at hmem
    exact hmem.1
  · rintro e ⟨Q', hQ', heQ'⟩
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hQ'
    obtain ⟨x, rfl⟩ := mem_selectedRays hQ
    obtain ⟨a₀, ha, hfind, _, hout, _, _⟩ := ray_at_ring hCyl hP x k
    change _ ∈ List.take _ _ at heQ'
    rw [hfind] at heQ'
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp heQ'
    have hmem : (P x).edges[j] ∈ (unionPaths (selectedRays P pairs)).edges ∩
        (T.ringOuter hR arcChoice hN k).edges :=
      ⟨⟨P x, hQ, List.getElem_mem _⟩, hout j (by wr_omega) _⟩
    rw [← hcot.2] at hmem
    exact hmem.1

/-! ## Parts of a linkage -/

/-- The union of a list of paths, each agreeing on `W` with its own list of paths, agrees on `W`
with the union of all these lists. -/
private theorem agreesOn_unionPaths {ι : Type} (l : List ι) (f : ι → Path) (g : ι → List Path)
    (W : Subgraph) (h : ∀ a ∈ l, (f a).toSubgraph.AgreesOn (unionPaths (g a)) W) :
    (unionPaths (l.map f)).AgreesOn (unionPaths (l.flatMap g)) W := by
  constructor
  · ext v
    simp only [unionPaths, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨⟨Q, ⟨a, ha, rfl⟩, hv⟩, hW⟩
      have hmem : v ∈ (f a).toSubgraph.verts ∩ W.verts := ⟨hv, hW⟩
      rw [(h a ha).1] at hmem
      obtain ⟨⟨Q', hQ', hv'⟩, _⟩ := hmem
      exact ⟨⟨Q', ⟨a, ha, hQ'⟩, hv'⟩, hW⟩
    · rintro ⟨⟨Q', ⟨a, ha, hQ'⟩, hv'⟩, hW⟩
      have hmem : v ∈ (unionPaths (g a)).verts ∩ W.verts := ⟨⟨Q', hQ', hv'⟩, hW⟩
      rw [← (h a ha).1] at hmem
      exact ⟨⟨f a, ⟨a, ha, rfl⟩, hmem.1⟩, hW⟩
  · ext e
    simp only [unionPaths, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨⟨Q, ⟨a, ha, rfl⟩, he⟩, hW⟩
      have hmem : e ∈ (f a).toSubgraph.edges ∩ W.edges := ⟨he, hW⟩
      rw [(h a ha).2] at hmem
      obtain ⟨⟨Q', hQ', he'⟩, _⟩ := hmem
      exact ⟨⟨Q', ⟨a, ha, hQ'⟩, he'⟩, hW⟩
    · rintro ⟨⟨Q', ⟨a, ha, hQ'⟩, he'⟩, hW⟩
      have hmem : e ∈ (unionPaths (g a)).edges ∩ W.edges := ⟨⟨Q', hQ', he'⟩, hW⟩
      rw [← (h a ha).2] at hmem
      exact ⟨⟨f a, ⟨a, ha, rfl⟩, hmem.1⟩, hW⟩

/-- The two radial paths of a pair are selected. -/
theorem mem_selectedRays_of_mem {pairs : List (ℕ × ℕ)} {q : ℕ × ℕ} (hq : q ∈ pairs)
    (h : q.1 < K ∧ q.2 < K) :
    P ⟨q.1, h.1⟩ ∈ selectedRays P pairs ∧ P ⟨q.2, h.2⟩ ∈ selectedRays P pairs := by
  constructor <;>
  · simp only [selectedRays, List.mem_flatMap]
    exact ⟨q, hq, by rw [dite_eq_left h]; simp⟩

/-- When the pairs use every radial path, the selected radial paths have the same union as all the
radial paths. -/
theorem unionPaths_selectedRays_of_cover {pairs : List (ℕ × ℕ)}
    (hm : ∀ q ∈ pairs, q.1 < K ∧ q.2 < K) (hcover : ∀ x < K, ∃ q ∈ pairs, q.1 = x ∨ q.2 = x) :
    unionPaths (selectedRays P pairs) = unionPaths (List.ofFn P) := by
  have hiff : ∀ Q, (∃ Q' ∈ selectedRays P pairs, Q' = Q) ↔ ∃ Q' ∈ List.ofFn P, Q' = Q := by
    intro Q
    constructor
    · rintro ⟨Q', hQ', rfl⟩
      obtain ⟨x, rfl⟩ := mem_selectedRays hQ'
      exact ⟨P x, List.mem_ofFn.mpr ⟨x, rfl⟩, rfl⟩
    · rintro ⟨Q', hQ', rfl⟩
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hQ'
      obtain ⟨q, hq, hx⟩ := hcover x.1 x.2
      rcases hx with hx | hx
      · refine ⟨_, (mem_selectedRays_of_mem hq (hm q hq)).1, ?_⟩
        exact congrArg P (Fin.ext hx)
      · refine ⟨_, (mem_selectedRays_of_mem hq (hm q hq)).2, ?_⟩
        exact congrArg P (Fin.ext hx)
  have hmem : ∀ Q, Q ∈ selectedRays P pairs ↔ Q ∈ List.ofFn P := fun Q => by
    simpa using hiff Q
  simp only [unionPaths, hmem]

private theorem ofFn_first_getD {a : ℕ} (ha : a < K) :
    (List.ofFn fun i => (P i).first).getD a 0 = (P ⟨a, ha⟩).first := by
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]

/-- **Parts of a linkage** (Lemma 10.3, part 3): let `L` be a linkage on radial paths
whose pairs use every radial path and which agrees with its radial paths outside cycle `i`. Then the
paths of `L` at any list of distinct positions form a linkage on radial paths that agrees with its
radial paths outside every cycle `j > i`. -/
theorem IsRayLinkage.sub (hCyl : R.IsCylindrical) (hP : T.IsRays hR arcChoice hN hs P)
    {pairs : List (ℕ × ℕ)} {L : List Path} {i j : Fin s}
    (h : IsRayLinkage S P pairs L (T.ringOuter hR arcChoice hN i)) (hij : i < j)
    (hcover : ∀ x < K, ∃ q ∈ pairs, q.1 = x ∨ q.2 = x)
    {idx : List ℕ} (hidx : idx.Nodup) (hidx_lt : ∀ a ∈ idx, a < pairs.length) :
    IsRayLinkage S P (idx.map fun a => pairs.getD a (0, 0))
      (idx.map fun a => L.getD a ⟨[], []⟩) (T.ringOuter hR arcChoice hN j) := by
  obtain ⟨⟨hm1, hm2⟩, ⟨hlen, hpath, hdisj⟩, hprop, hcot⟩ := h
  have hget : ∀ a (ha : a < pairs.length), pairs.getD a (0, 0) = pairs[a] := fun a ha =>
    List.getD_eq_getElem _ _ ha
  have hmK : ∀ q ∈ pairs, q.1 < K ∧ q.2 < K := fun q hq => ⟨(hm1 q hq).1, (hm1 q hq).2.1⟩
  have hidx_get : ∀ k (hk : k < idx.length), idx[k] < pairs.length := fun k hk =>
    hidx_lt _ (List.getElem_mem hk)
  -- The partial matching.
  have hpm : IsPartialMatching K (idx.map fun a => pairs.getD a (0, 0)) := by
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      rw [hget a (hidx_lt a ha)]
      exact hm1 _ (List.getElem_mem _)
    · rw [List.flatMap_map, List.nodup_flatMap]
      rw [List.nodup_flatMap] at hm2
      have hpw := List.pairwise_iff_getElem.mp hm2.2
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [hget a (hidx_lt a ha)]
        exact hm2.1 _ (List.getElem_mem _)
      · refine hidx.imp_of_mem fun {a b} ha hb hab => ?_
        simp only [Function.onFun]
        rw [hget a (hidx_lt a ha), hget b (hidx_lt b hb)]
        rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
        · exact hpw a b (hidx_lt a ha) (hidx_lt b hb) hlt
        · exact (hpw b a (hidx_lt b hb) (hidx_lt a ha) hlt).symm
  have hLget : ∀ k (hk : k < idx.length),
      (idx.map fun a => L.getD a ⟨[], []⟩).getD k ⟨[], []⟩ = L.getD idx[k] ⟨[], []⟩ := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  have hLmem : ∀ a < pairs.length, L.getD a ⟨[], []⟩ ∈ L := fun a ha => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  -- The graph `H` of `L`.
  let H := unionPaths L
  have hLpath : ∀ Q ∈ L, Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
    intro Q hQ
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hQ
    have := (hpath a (by wr_omega)).1
    rwa [List.getD_eq_getElem _ _ ha] at this
  have hH_sub : H.IsSubgraphOf S.graph := by
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · rcases hv with ⟨Q, hQ, hvQ⟩; exact (hLpath Q hQ).2.2.2.1 v hvQ
    · rcases he with ⟨Q, hQ, heQ⟩
      have hpin := hLpath Q hQ
      rcases List.mem_iff_getElem.mp heQ with ⟨a, ha, rfl⟩
      obtain ⟨hlt, _, hJ⟩ := hpin.2.2.2.2 ⟨a, ha⟩
      have hEL := hpin.2.2.1
      rw [List.getD_eq_getElem _ _ (by wr_omega : a < Q.verts.length),
          List.getD_eq_getElem _ _ (by wr_omega : a + 1 < Q.verts.length)] at hJ
      refine ⟨hlt, ?_, ?_⟩
      · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨Q, hQ, h1 ▸ List.getElem_mem _⟩
        · exact ⟨Q, hQ, h1 ▸ List.getElem_mem _⟩
      · rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨Q, hQ, h2 ▸ List.getElem_mem _⟩
        · exact ⟨Q, hQ, h2 ▸ List.getElem_mem _⟩
  have hH_agree : H.AgreesOn (unionPaths (List.ofFn P)) (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))) := by
    rw [← unionPaths_selectedRays_of_cover hmK hcover]
    exact hcot
  -- Each path of `L` agrees with its two radial paths outside cycle `j`.
  have hsingle : ∀ a ∈ idx, (L.getD a ⟨[], []⟩).toSubgraph.AgreesOn
      (unionPaths ((fun q => if h : q.1 < K ∧ q.2 < K then [P ⟨q.1, h.1⟩, P ⟨q.2, h.2⟩] else [])
        (pairs.getD a (0, 0)))) (T.ringOuter hR arcChoice hN j) := by
    intro a ha
    have ha' := hidx_lt a ha
    have hq := hmK _ (List.getElem_mem ha')
    obtain ⟨hQp, hQf, hQl, _⟩ := hpath a ha'
    have hpi_H : (L.getD a ⟨[], []⟩).IsPathIn S.graph H.verts H.edges :=
      ⟨hQp.1, hQp.2.1, hQp.2.2.1, fun v hv => ⟨_, hLmem a ha', hv⟩,
        fun e => ⟨(hQp.2.2.2.2 e).1, ⟨_, hLmem a ha', List.getElem_mem e.2⟩,
          (hQp.2.2.2.2 e).2.2⟩⟩
    simp only [hget a ha', dite_eq_left hq]
    exact T.lemma_10_3_part3 hR hCyl arcChoice hs hN hij P (fun x => (hP.1 x)) hP.2.1 hH_sub
      hH_agree (a := ⟨pairs[a].1, hq.1⟩) (b := ⟨pairs[a].2, hq.2⟩)
      (fun he => (hm1 _ (List.getElem_mem ha')).2.2 (Fin.mk.inj he)) hpi_H
      (by rw [hQf, ofFn_first_getD hq.1]) (by rw [hQl, ofFn_first_getD hq.2])
  refine ⟨hpm, ⟨by simp, fun k hk => ?_, fun k₁ hk₁ k₂ hk₂ hne => ?_⟩, fun k hk => ?_, ?_⟩
  · have hk' : k < idx.length := by simpa using hk
    rw [hLget k hk']
    simp only [List.getElem_map]
    rw [hget _ (hidx_get k hk')]
    obtain ⟨hQp, hQf, hQl, hQin⟩ := hpath _ (hidx_get k hk')
    exact ⟨hQp, hQf, hQl, hQin⟩
  · have hk₁' : k₁ < idx.length := by simpa using hk₁
    have hk₂' : k₂ < idx.length := by simpa using hk₂
    rw [hLget k₁ hk₁', hLget k₂ hk₂']
    exact hdisj _ (hidx_get k₁ hk₁') _ (hidx_get k₂ hk₂')
      (fun he => hne ((List.Nodup.getElem_inj_iff hidx).mp he))
  · have hk' : k < idx.length := by simpa using hk
    rw [hLget k hk']
    exact hprop _ (hidx_get k hk')
  · unfold IsCoterminal
    have hsel : selectedRays P (idx.map fun a => pairs.getD a (0, 0)) =
        idx.flatMap fun a =>
          (fun q => if h : q.1 < K ∧ q.2 < K then [P ⟨q.1, h.1⟩, P ⟨q.2, h.2⟩] else [])
            (pairs.getD a (0, 0)) := by
      simp only [selectedRays, List.flatMap_map]
    rw [hsel]
    exact agreesOn_unionPaths idx _ _ _ hsingle

end TracedMap

end

end MinorDecomp
