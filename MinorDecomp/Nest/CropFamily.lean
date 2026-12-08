module

public import MinorDecomp.Nest.WallStripBridge
public import MinorDecomp.Wall.Lemma106
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Restricting Orthogonal Radial Paths, Linkages, and Planar Families at `C_g`

This file provides the cycle-restricting glue for **Lemma 10.7** (`lem:band-step`):

1. **`cropOrthogonalRadialAtRing`:** given a cycle restriction
   `rc : RingCropData T hR arcChoice hN g` (`0 < g.1`) and an orthogonal radial path `P`, finds its
   unique last contact index `b` with `rc.Ω_g` (inside its connected contact with `C g`), proves
   `P[b..end]` lies in `I(C_g)` with all interior vertices off `rc.Ω_g`, and pulls it back to an
   orthogonal radial path of `(rc.T_g, rc.C_sub)` in `rc.S_g`.
2. **`cropLinkagePathAtRing`:** given a linkage `L` coterminal with pairwise disjoint orthogonal
   radial paths `R_all` on `O(C_c)` (`c < g.1`), proves every path `Q` between `(R_all a).first` and
   `(R_all b).first` begins with `(R_all a)[0..b_a]` and ends with `(R_all b)[0..b_b].reverse`
   verbatim, has no other contacts with `rc.Ω_g`, pulls back to a proper path in `rc.S_g`, and
   splits into two orthogonal radial paths on the sub-nest `C_{c+1}, …, C_{g-1}`
   (`Wall.IsOrthogonalTransactionPath`).
3. **`wall_lemma_10_6_single_strip` and `wall_lemma_10_6_two_strip`:** unconditional planar
   single-family (with guards) and two-family strip extraction on `rc.S_g` via
   `Wall.lemma_10_6_single`, `Wall.lemma_10_6_two`, and `drawnIsolatedStrip_of_wall`.
-/

namespace MinorDecomp

/-! ## 1. Helper: path suffix in `I_g` after its last `Ω_g`-vertex -/

/-- If `P` is a path in `S.graph` starting in `O(Γ_g)` and ending in `I(Γ_g) \ Ω_g`, then `P`
has a unique last index `b < P.verts.length` with `P.verts[b] ∈ Ω_g`, and for every `k > b`,
`P.verts[k] ∈ I(Γ_g) \ Ω_g`, and for every `k ≥ b`, `P.edges[k] ∈ I(Γ_g).edges`. -/
private theorem path_last_track_suffix {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hfirst : P.first ∈ (T.outerSubgraph arcChoice Γ).verts)
    (hlast_I : P.last ∈ (T.innerSubgraph arcChoice Γ).verts)
    (hlast_not_O : P.last ∉ (T.outerSubgraph arcChoice Γ).verts) :
    ∃ (b : ℕ) (hb : b < P.verts.length),
      P.verts[b]'hb ∈ T.trackNodes Γ ∧
      (∀ k (hk : k < P.verts.length), b < k →
        P.verts[k]'hk ∈ (T.innerSubgraph arcChoice Γ).verts ∧
        P.verts[k]'hk ∉ (T.outerSubgraph arcChoice Γ).verts ∧
        P.verts[k]'hk ∉ T.trackNodes Γ) ∧
      (∀ k (hk : k < P.edges.length), b ≤ k →
        P.edges[k]'hk ∈ (T.innerSubgraph arcChoice Γ).edges) := by
  classical
  obtain ⟨hI_sub, hO_sub, hIO_inter, _, _, hE_union, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ hsep
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  have hEL := hP.2.2.1
  -- Some index `k < P.verts.length` satisfies `P.verts[k] ∈ T.trackNodes Γ`!
  have hex : ∃ k : Fin P.verts.length, P.verts[k] ∈ T.trackNodes Γ := by
    by_contra hnone
    push Not at hnone
    -- By induction on `k`, `P.verts[k] ∈ O(Γ) \ I(Γ)` for all `k`, contradicting `hlast_not_O`!
    have hall : ∀ k (hk : k < P.verts.length), P.verts[k]'hk ∈ (T.outerSubgraph arcChoice Γ).verts := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : P.verts[0]'hk = P.first := by
          unfold Path.first
          rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hk]; rfl
        rwa [h0]
      | succ k ih =>
        intro hk
        have hkO := ih (by omega)
        have hknotI : P.verts[k]'(by omega) ∉ (T.innerSubgraph arcChoice Γ).verts := fun hkI => by
          have hm : P.verts[k]'(by omega) ∈ (T.innerSubgraph arcChoice Γ).verts ∩ (T.outerSubgraph arcChoice Γ).verts := ⟨hkI, hkO⟩
          rw [hIO_inter] at hm; exact hnone ⟨k, by omega⟩ hm
        obtain ⟨helt, _, hJ⟩ := hP.2.2.2.2 ⟨k, by omega⟩
        rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
            List.getD_eq_getElem _ _ hk] at hJ
        have he_u : P.edges[k]'(by omega) ∈ (T.innerSubgraph arcChoice Γ).edges ∪ (T.outerSubgraph arcChoice Γ).edges := by
          rw [hE_union]; exact helt
        rcases he_u with heI | heO
        · obtain ⟨_, h1, h2⟩ := hI_sub.2 _ heI
          exfalso; apply hknotI
          rcases hJ with ⟨h1', _⟩ | ⟨_, h2'⟩; exact h1'.symm ▸ h1; exact h2'.symm ▸ h2
        · obtain ⟨_, h1, h2⟩ := hO_sub.2 _ heO
          rcases hJ with ⟨_, h2'⟩ | ⟨h1', _⟩; exact h2'.symm ▸ h2; exact h1'.symm ▸ h1
    have hlast_eq : P.verts[P.verts.length - 1]'(by omega) = P.last := by
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : P.verts.length - 1 < P.verts.length)]; rfl
    exact hlast_not_O (hlast_eq ▸ hall (P.verts.length - 1) (by omega))
  let S_tr : Finset (Fin P.verts.length) := Finset.univ.filter fun k => P.verts[k] ∈ T.trackNodes Γ
  have hS_ne : S_tr.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let bFin : Fin P.verts.length := S_tr.max' hS_ne
  have hb_mem : P.verts[bFin] ∈ T.trackNodes Γ := (Finset.mem_filter.mp (Finset.max'_mem S_tr hS_ne)).2
  have hb_max : ∀ k (hk : k < P.verts.length), bFin.1 < k → P.verts[k]'hk ∉ T.trackNodes Γ := by
    intro k hk hgt htr
    have hle := Finset.le_max' S_tr ⟨k, hk⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩)
    change k ≤ bFin.1 at hle; omega
  -- Backward induction from `P.verts.length - 1` down to `bFin.1 + 1`!
  have hsuff : ∀ d (hd : d < P.verts.length - 1 - bFin.1),
      let k := P.verts.length - 1 - d
      have hk : k < P.verts.length := by omega
      P.verts[k]'hk ∈ (T.innerSubgraph arcChoice Γ).verts ∧
      P.verts[k]'hk ∉ (T.outerSubgraph arcChoice Γ).verts ∧
      P.edges[k - 1]'(by omega) ∈ (T.innerSubgraph arcChoice Γ).edges := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hk_eq : P.verts.length - 1 - 0 = P.verts.length - 1 := by omega
      have hlast_eq : P.verts[P.verts.length - 1 - 0]'(by omega) = P.last := by
        unfold Path.last
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by omega : P.verts.length - 1 < P.verts.length)]
        simp [hk_eq]
      have h1 : P.verts[P.verts.length - 1 - 0]'(by omega) ∈ (T.innerSubgraph arcChoice Γ).verts :=
        hlast_eq.symm ▸ hlast_I
      have h2 : P.verts[P.verts.length - 1 - 0]'(by omega) ∉ (T.outerSubgraph arcChoice Γ).verts :=
        hlast_eq.symm ▸ hlast_not_O
      refine ⟨h1, h2, ?_⟩
      obtain ⟨helt, _, hJ⟩ := hP.2.2.2.2 ⟨P.verts.length - 1 - 0 - 1, by omega⟩
      rw [List.getD_eq_getElem _ _ (by omega : P.verts.length - 1 - 0 - 1 < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : P.verts.length - 1 - 0 - 1 + 1 < P.verts.length)] at hJ
      have heq_idx : P.verts.length - 1 - 0 - 1 + 1 = P.verts.length - 1 - 0 := by omega
      have he_u : P.edges[P.verts.length - 1 - 0 - 1]'(by omega) ∈
          (T.innerSubgraph arcChoice Γ).edges ∪ (T.outerSubgraph arcChoice Γ).edges := by
        rw [hE_union]; exact helt
      rcases he_u with heI | heO
      · exact heI
      · exfalso; apply h2
        obtain ⟨_, ho1, ho2⟩ := hO_sub.2 _ heO
        rcases hJ with ⟨_, hj2⟩ | ⟨hj1, _⟩
        · have : P.verts[P.verts.length - 1 - 0 - 1 + 1]'(by omega) = P.verts[P.verts.length - 1 - 0]'(by omega) := by congr 1
          rw [this] at hj2; exact hj2.symm ▸ ho2
        · have : P.verts[P.verts.length - 1 - 0 - 1 + 1]'(by omega) = P.verts[P.verts.length - 1 - 0]'(by omega) := by congr 1
          rw [this] at hj1; exact hj1.symm ▸ ho1
    | succ d ih =>
      intro hd
      obtain ⟨_, _, he_prev⟩ := ih (by omega)
      have he_eq : P.verts.length - 1 - d - 1 = P.verts.length - 1 - (d + 1) := by omega
      have heI : P.edges[P.verts.length - 1 - (d + 1)]'(by omega) ∈ (T.innerSubgraph arcChoice Γ).edges := by
        convert he_prev using 2
      obtain ⟨_, _, hJ_prev⟩ := hP.2.2.2.2 ⟨P.verts.length - 1 - (d + 1), by omega⟩
      rw [List.getD_eq_getElem _ _ (by omega : P.verts.length - 1 - (d + 1) < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : P.verts.length - 1 - (d + 1) + 1 < P.verts.length)] at hJ_prev
      obtain ⟨_, hi1, hi2⟩ := hI_sub.2 _ heI
      have h1 : P.verts[P.verts.length - 1 - (d + 1)]'(by omega) ∈ (T.innerSubgraph arcChoice Γ).verts := by
        rcases hJ_prev with ⟨hj1, _⟩ | ⟨_, hj2⟩
        · exact hj1.symm ▸ hi1
        · exact hj2.symm ▸ hi2
      have h2 : P.verts[P.verts.length - 1 - (d + 1)]'(by omega) ∉ (T.outerSubgraph arcChoice Γ).verts := fun ho => by
        have hm : P.verts[P.verts.length - 1 - (d + 1)]'(by omega) ∈
            (T.innerSubgraph arcChoice Γ).verts ∩ (T.outerSubgraph arcChoice Γ).verts := ⟨h1, ho⟩
        rw [hIO_inter] at hm
        exact hb_max _ (by omega) (by omega) hm
      refine ⟨h1, h2, ?_⟩
      obtain ⟨helt, _, hJ⟩ := hP.2.2.2.2 ⟨P.verts.length - 1 - (d + 1) - 1, by omega⟩
      rw [List.getD_eq_getElem _ _ (by omega : P.verts.length - 1 - (d + 1) - 1 < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : P.verts.length - 1 - (d + 1) - 1 + 1 < P.verts.length)] at hJ
      have he_u : P.edges[P.verts.length - 1 - (d + 1) - 1]'(by omega) ∈
          (T.innerSubgraph arcChoice Γ).edges ∪ (T.outerSubgraph arcChoice Γ).edges := by
        rw [hE_union]; exact helt
      rcases he_u with heI' | heO'
      · exact heI'
      · exfalso; apply h2
        obtain ⟨_, ho1, ho2⟩ := hO_sub.2 _ heO'
        have hidx : P.verts[P.verts.length - 1 - (d + 1) - 1 + 1]'(by omega) =
            P.verts[P.verts.length - 1 - (d + 1)]'(by omega) := by congr 1; omega
        rcases hJ with ⟨_, hj2⟩ | ⟨hj1, _⟩
        · rw [hidx] at hj2; exact hj2.symm ▸ ho2
        · rw [hidx] at hj1; exact hj1.symm ▸ ho1
  refine ⟨bFin.1, bFin.2, hb_mem, ?_, ?_⟩
  · intro k hk hgt
    have hd : P.verts.length - 1 - k < P.verts.length - 1 - bFin.1 := by omega
    obtain ⟨h1, h2, _⟩ := hsuff (P.verts.length - 1 - k) hd
    have hkeq : P.verts.length - 1 - (P.verts.length - 1 - k) = k := by omega
    have hget : P.verts[P.verts.length - 1 - (P.verts.length - 1 - k)]'(by omega) = P.verts[k]'hk := by
      congr 1
    exact ⟨hget ▸ h1, hget ▸ h2, hb_max k hk hgt⟩
  · intro k hk hge
    have hd : P.verts.length - 1 - (k + 1) < P.verts.length - 1 - bFin.1 := by omega
    obtain ⟨_, _, he⟩ := hsuff (P.verts.length - 1 - (k + 1)) hd
    have hget : P.edges[P.verts.length - 1 - (P.verts.length - 1 - (k + 1)) - 1]'(by omega) = P.edges[k]'hk := by
      congr 1; omega
    exact hget ▸ he

/-! ## 1b. Small helper lemmas for `posTrace`, nested cycles, and `completeGraph` -/

private lemma trackNodes_posTrace_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (v : ℕ) :
    v ∈ T.trackNodes (T.posTrace Γ) ↔ v ∈ T.trackNodes Γ := by
  have halign : ∀ u, u ∈ T.trackNodes (Map.alignOrient T.orient Γ) ↔ u ∈ T.trackNodes Γ := by
    intro u
    simp only [TracedMap.trackNodes, Set.mem_ofPred_eq, Map.alignOrient, List.mem_map]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hlab⟩
      refine ⟨g, hg, ?_⟩
      split_ifs at hlab
      · exact hlab
      · exact ((T.valid.2.1 g).2.symm.trans hlab)
    · rintro ⟨g, hg, hlab⟩
      refine ⟨if T.orient g then g else T.map.t2 g, ⟨g, hg, rfl⟩, ?_⟩
      split_ifs
      · exact hlab
      · exact (T.valid.2.1 g).2.trans hlab
  have hrev : ∀ (Δ : List (Fin T.map.F)), T.map.IsCycle Δ →
      ∀ u, u ∈ T.trackNodes (T.map.toMap.reverseCycle Δ) ↔ u ∈ T.trackNodes Δ := by
    intro Δ hΔ u
    have hlab_sv : ∀ a b : Fin T.map.F, T.map.SameVertex a b → T.map.lab a = T.map.lab b := by
      intro a b hab
      have hgen := Map.sameVertex_iff_eqvGen.mp hab
      clear hab
      induction hgen with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel x y hxy => rcases hxy with rfl | rfl; exact (T.valid.2.1 x).1.symm; exact (T.valid.2.1 x).2.symm
    simp only [TracedMap.trackNodes, Set.mem_ofPred_eq, Map.reverseCycle, List.mem_map, List.mem_reverse]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hlab⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
      have hsv : T.map.SameVertex (T.map.t0 (Δ[i]'hi)) (Δ[(i + 1) % Δ.length]'(Nat.mod_lt _ hΔ.1)) :=
        hΔ.2.2.2 ⟨i, hi⟩
      refine ⟨Δ[(i + 1) % Δ.length]'(Nat.mod_lt _ hΔ.1), List.getElem_mem _, ?_⟩
      rw [← hlab_sv _ _ hsv, ← (T.valid.2.1 (T.map.t0 (Δ[i]'hi))).2]; exact hlab
    · rintro ⟨g, hg, hlab⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      let i := if j = 0 then Δ.length - 1 else j - 1
      have hi : i < Δ.length := by have := hΔ.1; dsimp only [i]; split_ifs <;> omega
      have hmod : (i + 1) % Δ.length = j := by
        have := hΔ.1; dsimp only [i]; split_ifs with h0
        · subst h0; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]
      have hsv : T.map.SameVertex (T.map.t0 (Δ[i]'hi)) (Δ[j]'hj) := by
        simpa [hmod] using hΔ.2.2.2 ⟨i, hi⟩
      refine ⟨T.map.t2 (T.map.t0 (Δ[i]'hi)), ⟨Δ[i]'hi, List.getElem_mem hi, rfl⟩, ?_⟩
      rw [(T.valid.2.1 _).2, hlab_sv _ _ hsv]; exact hlab
  unfold TracedMap.posTrace
  split_ifs
  · exact halign v
  · exact (hrev _ (Map.alignOrient_isCycle T.valid.1 T.orient hΓ) v).trans (halign v)

private lemma innerSubgraph_posTrace_eq {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) :
    T.innerSubgraph arcChoice (T.posTrace Γ) = T.innerSubgraph arcChoice Γ := by
  unfold TracedMap.innerSubgraph
  congr 1
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, trackNodes_posTrace_iff T hΓ,
      TracedMap.onDiskSide, T.posTrace_sameFaceSide_iff]
  · ext e
    simp only [Set.mem_ofPred_eq, TracedMap.onDiskSide, T.posTrace_sameFaceSide_iff]

private lemma outerSubgraph_posTrace_eq {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) :
    T.outerSubgraph arcChoice (T.posTrace Γ) = T.outerSubgraph arcChoice Γ := by
  unfold TracedMap.outerSubgraph
  congr 1
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, trackNodes_posTrace_iff T hΓ,
      TracedMap.onOuterSide, T.posTrace_sameFaceSide_iff]
  · ext e
    simp only [Set.mem_ofPred_eq, TracedMap.onOuterSide, T.posTrace_sameFaceSide_iff]

private lemma cycle_lt_in_inner {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) {i j : Fin s} (hij : i < j) :
    (∀ v ∈ (C i).verts, v ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded j) (hN.avoids_center j))).verts) ∧
    (∀ e ∈ (C i).edges, e ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded j) (hN.avoids_center j))).edges) := by
  let Γj := T.fullTrace hR (hN.grounded j) (hN.avoids_center j)
  have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hij
  obtain ⟨_, _, _, hV_union, _, hE_union, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded j) (hN.avoids_center j)) (hN.separates j)
  constructor
  · intro v hv
    have hvlt : v < S.graph.n := (hN.grounded i).1.2.2.2.2.1 v hv
    have hmem : v ∈ (T.innerSubgraph arcChoice Γj).verts ∪ (T.outerSubgraph arcChoice Γj).verts := by
      rw [hV_union]; exact hvlt
    exact hmem.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hv) (Or.inl hO)
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have helt : (C i).edges[k]'hk < S.graph.m := ((hN.grounded i).1.2.2.2.2.2 ⟨k, hk⟩).1
    have hmem : (C i).edges[k]'hk ∈ (T.innerSubgraph arcChoice Γj).edges ∪ (T.outerSubgraph arcChoice Γj).edges := by
      rw [hE_union]; exact helt
    exact hmem.resolve_right fun hO => Set.disjoint_left.mp hpart.2 (Or.inr (List.getElem_mem hk)) (Or.inl hO)

private lemma cycle_gt_in_outer {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) {i j : Fin s} (hij : i < j) :
    ∀ v ∈ (C j).verts, v ∈ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))).verts := by
  intro v hv
  let Γi := T.fullTrace hR (hN.grounded i) (hN.avoids_center i)
  have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hij
  obtain ⟨_, _, _, hV_union, _, _, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)) (hN.separates i)
  have hvlt : v < S.graph.n := (hN.grounded j).1.2.2.2.2.1 v hv
  have hmem : v ∈ (T.innerSubgraph arcChoice Γi).verts ∪ (T.outerSubgraph arcChoice Γi).verts := by
    rw [hV_union]; exact hvlt
  exact hmem.resolve_left fun hI => Set.disjoint_left.mp hpart.1 (Or.inl hI) (Or.inr hv)

private lemma list_dropLast_tail_eq {α : Type*} (l : List α) :
    l.dropLast.tail = l.tail.dropLast := by
  cases l with
  | nil => rfl
  | cons a tl =>
    cases tl with
    | nil => rfl
    | cons b rest => rfl

private lemma completeGraph_eq_wall (p : ℕ) : completeGraph p = Wall.completeGraph p := by
  unfold completeGraph Wall.completeGraph
  congr 1
  apply List.flatMap_congr
  intro u hu
  have hgo : ∀ m : ℕ, ((List.range m).filterMap fun v => if u < v then some (u, v) else none) =
      (List.range (m - (u + 1))).map fun d => (u, u + 1 + d) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filterMap_append, ih, List.filterMap_cons, List.filterMap_nil]
      by_cases h : u < m
      · have hsub : m + 1 - (u + 1) = (m - (u + 1)) + 1 := by omega
        have hsum : u + 1 + (m - (u + 1)) = m := by omega
        rw [ite_eq_left h, hsub, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp only [hsum]
      · have hsub : m + 1 - (u + 1) = m - (u + 1) := by omega
        rw [ite_eq_right h, hsub, List.append_nil]
  exact hgo p

/-! ## 2. Restricting an orthogonal radial path at `C_g` -/

/-- Restrict an orthogonal radial path `P` at cycle `g` (`0 < g.1`) using a cycle restriction
`rc : RingCropData T hR arcChoice hN g`: finds its unique last `rc.Ω_g`-vertex index `b`, proves
`b` lies inside `P`'s `C g`-contact interval, and pulls `P[b..end]` back to an orthogonal radial
path `P_sub` of `(rc.T_g, rc.C_sub)` in `rc.S_g`. -/
public theorem cropOrthogonalRadialAtRing {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (g : Fin s) (hg_pos : 0 < g.1)
    (rc : RingCropData T hR arcChoice hN g)
    {P : Path}
    (hP_orth : T.IsOrthogonal arcChoice hs
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C P) :
    ∃ (b : ℕ) (hb : b < P.verts.length),
      P.verts[b]'hb ∈ rc.Ω_g ∧
      P.verts[b]'hb ∈ (C g).verts ∧
      (∀ k (hk : k < P.verts.length), b < k →
        P.verts[k]'hk ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧
        P.verts[k]'hk ∉ rc.Ω_g) ∧
      (∀ k (hk : k < P.edges.length), b ≤ k →
        P.edges[k]'hk ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges) ∧
      (∀ (j : Fin g.1), ∀ k (hk : k ≤ b), P.verts[k]'(by omega) ∉ (C ⟨j.1, lt_trans j.2 g.2⟩).verts) ∧
      (let P_sub := pullPath rc.vInv rc.eInv (P.subpath b (P.verts.length - 1))
       rc.T_g.IsOrthogonal rc.arcChoice_g hg_pos
         (fun j => rc.T_g.fullTrace rc.hR_g (rc.hN_g.grounded j) (rc.hN_g.avoids_center j))
         rc.C_sub P_sub ∧
       rc.emb.vEmb P_sub.first = P.verts[b]'hb ∧
       rc.emb.pushPath P_sub = P.subpath b (P.verts.length - 1)) := by
  have hP := hP_orth.1.1
  have hfirst := hP_orth.1.2.1
  have hlast0 := hP_orth.1.2.2.1
  have hΓg_cyc : T.map.IsCycle rc.Γ_g := rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  have hdisk_iff : ∀ z, T.onDiskSide rc.Γ_g z ↔ T.onDiskSide (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) z := by
    intro z; rw [rc.hΓ_eq]; exact T.posTrace_sameFaceSide_iff _ z T.centerFlag
  have houter_iff : ∀ z, T.onOuterSide rc.Γ_g z ↔ T.onOuterSide (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) z := by
    intro z; rw [rc.hΓ_eq]; exact T.posTrace_sameFaceSide_iff _ z T.outerFlag
  have htrack_iff : ∀ v, v ∈ T.trackNodes rc.Γ_g ↔ v ∈ T.trackNodes (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) := by
    intro v; rw [rc.hΓ_eq]; exact trackNodes_posTrace_iff T (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)) v
  have hI_eq : T.innerSubgraph arcChoice rc.Γ_g =
      T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) :=
    rc.hΓ_eq ▸ innerSubgraph_posTrace_eq T arcChoice (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hO_eq : T.outerSubgraph arcChoice rc.Γ_g =
      T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) :=
    rc.hΓ_eq ▸ outerSubgraph_posTrace_eq T arcChoice (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  obtain ⟨_, _, _, _, _, _, hsites_O, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hpart1_0g := T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨0, hs⟩ : Fin s) < g from Fin.mk_lt_mk.mpr hg_pos)
  have hlast_I : P.last ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
    rw [hI_eq]
    exact (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ g from Nat.zero_le g.1)).1 hlast0
  have hlast_not_O : P.last ∉ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
    rw [hO_eq]; exact fun ho => Set.disjoint_left.mp hpart1_0g.1 (Or.inl hlast0) (Or.inl ho)
  obtain ⟨b, hb, hb_tr, hsuff_V, hsuff_E⟩ :=
    path_last_track_suffix T hR hCyl arcChoice hΓg_cyc hΓg_sep hP (hsites_O _ hfirst) hlast_I hlast_not_O
  have hb_Ω : P.verts[b]'hb ∈ rc.Ω_g := (rc.hΩ_track _).mpr hb_tr
  have htr_sub : T.trackNodes rc.Γ_g ⊆ {v | v ∈ (C g).verts} := fun v hv =>
    T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g) ((htrack_iff v).mp hv)
  have hb_Cg : P.verts[b]'hb ∈ (C g).verts := htr_sub hb_tr
  -- Compare `b` with `[a₀, a₁]` of `P` on `C g`:
  obtain ⟨a₀, a₁, ha01, ha1lt, hCg_V, _, _, _, hlt_a0_notI, _, _, _, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓg_cyc hΓg_sep htr_sub hP hfirst hlast_I (hP_orth.2 g)
  have hb_le_a1 : b ≤ a₁ := ((hCg_V ⟨b, hb⟩).mp hb_Cg).2
  have hpref_miss_Cj : ∀ (j : Fin g.1), ∀ k (hk : k ≤ b), P.verts[k]'(by omega) ∉ (C ⟨j.1, lt_trans j.2 g.2⟩).verts := by
    intro j k hk hmem
    by_cases hka0 : k < a₀
    · have hIn : P.verts[k]'(by omega) ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
        rw [hI_eq]
        exact (cycle_lt_in_inner T hR hCyl arcChoice hN (show (⟨j.1, lt_trans j.2 g.2⟩ : Fin s) < g from j.2)).1 _ hmem
      exact hlt_a0_notI k hka0 hIn
    · have hCg_k : P.verts[k]'(by omega) ∈ (C g).verts :=
        (hCg_V ⟨k, by omega⟩).mpr ⟨by dsimp only; omega, le_trans hk hb_le_a1⟩
      exact Set.disjoint_left.mp (hN.disjoint ⟨j.1, lt_trans j.2 g.2⟩ g
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)) hmem hCg_k
  -- Now pull `Q := P.subpath b (P.verts.length - 1)` back to `rc.S_g`!
  let Q := P.subpath b (P.verts.length - 1)
  have hQ_sub : Q.IsPathIn S.graph (T.innerSubgraph arcChoice rc.Γ_g).verts (T.innerSubgraph arcChoice rc.Γ_g).edges := by
    have hQ_path := Path.subpath_isPathIn hP (by omega : b ≤ P.verts.length - 1) (by omega)
    refine ⟨hQ_path.1, hQ_path.2.1, hQ_path.2.2.1, ?_, ?_⟩
    · intro v hv
      obtain ⟨q, hqb, hqle, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv
      by_cases hqe : q = b
      · subst hqe; exact Or.inl (Or.inl hb_tr)
      · exact (hsuff_V q hqlt (by omega)).1
    · intro i
      obtain ⟨hlt, _, hJ⟩ := hQ_path.2.2.2.2 i
      have hi_len : i.1 < P.verts.length - 1 - b := by simpa [Q, Path.subpath] using i.2
      have hget_e : Q.edges[i] = P.edges[b + i.1]'(by have := hP.2.2.1; omega) :=
        Path.subpath_edges_getElem hi_len (by have := hP.2.2.1; omega)
      exact ⟨hlt, hget_e ▸ hsuff_E (b + i.1) (by have := hP.2.2.1; omega) (by omega), hJ⟩
  let P_sub := pullPath rc.vInv rc.eInv Q
  have hP_sub_path : P_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} :=
    pullPath_isPathIn rc.emb rc.hS_g rc.hv_right rc.he_right hQ_sub
  have hpush_eq : rc.emb.pushPath P_sub = Q := by
    dsimp only [SocietyEmbed.pushPath, P_sub, pullPath]
    cases hQ_eq : Q with | mk qv qe =>
    rw [hQ_eq] at hQ_sub
    congr 1
    · rw [List.map_map]; apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp only [List.getElem_map, Function.comp_apply]
      exact (rc.hv_right (qv[k]'hk2) (hQ_sub.2.2.2.1 _ (List.getElem_mem hk2))).1
    · rw [List.map_map]; apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp only [List.getElem_map, Function.comp_apply]
      exact (rc.he_right (qe[k]'hk2) (hQ_sub.2.2.2.2 ⟨k, hk2⟩).2.1).1
  have hfirst_emb : rc.emb.vEmb P_sub.first = P.verts[b]'hb := by
    have h1 : Q.first = P.verts[b]'hb := Path.subpath_first (by omega) (by omega)
    have h2 : rc.emb.vEmb P_sub.first = Q.first := by
      cases hvs : Q.verts with
      | nil => exact (hQ_sub.1 hvs).elim
      | cons x xs =>
        simp only [P_sub, pullPath, Path.first, hvs, List.map_cons, List.headD_cons]
        exact (rc.hv_right x (hQ_sub.2.2.2.1 x (hvs ▸ List.mem_cons_self ..))).1
    exact h2.trans h1
  have hfirst_site : P_sub.first ∈ rc.S_g.sites := by
    have hm : rc.emb.vEmb P_sub.first ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ hfirst_emb.symm ▸ hb_Ω
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
    have hlt_f : P_sub.first < rc.S_g.graph.n := by
      cases hvs : P_sub.verts with
      | nil => exact (hP_sub_path.1 hvs).elim
      | cons x xs =>
        have hfx : P_sub.first = x := by simp [Path.first, hvs]
        rw [hfx]; exact hP_sub_path.2.2.2.1 x (hvs ▸ List.mem_cons_self ..)
    exact (rc.emb.hv_inj (rc.hS_g.2.2 u hu) hlt_f heq) ▸ hu
  have hlast_I0 : P_sub.last ∈ (rc.T_g.innerSubgraph rc.arcChoice_g
      (rc.T_g.fullTrace rc.hR_g (rc.hN_g.grounded ⟨0, hg_pos⟩) (rc.hN_g.avoids_center ⟨0, hg_pos⟩))).verts := by
    have hlt_l : P_sub.last < rc.S_g.graph.n := by
      have hpos : 0 < P_sub.verts.length := List.length_pos_of_ne_nil hP_sub_path.1
      have hle : P_sub.last = P_sub.verts[P_sub.verts.length - 1]'(by omega) := by
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
      exact hP_sub_path.2.2.2.1 _ (hle ▸ List.getElem_mem _)
    rw [rc.hinner_verts_iff ⟨0, hg_pos⟩ P_sub.last hlt_l]
    have hlast_eq : rc.emb.vEmb P_sub.last = P.last := by
      have h1 : Q.last = P.last := by
        rw [Path.subpath_last (by omega) (by omega)]
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
      have hposQ : 0 < Q.verts.length := List.length_pos_of_ne_nil hQ_sub.1
      have hposP : 0 < P_sub.verts.length := by simpa [P_sub, pullPath] using hposQ
      have h2 : P_sub.last = rc.vInv Q.last := by
        unfold Path.last
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : P_sub.verts.length - 1 < P_sub.verts.length),
            List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : Q.verts.length - 1 < Q.verts.length)]
        simp only [Option.getD_some, P_sub, pullPath, List.getElem_map, List.length_map]
      rw [h2, (rc.hv_right Q.last (hQ_sub.2.2.2.1 Q.last (by
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _))).1, h1]
    exact hlast_eq.symm ▸ hlast0
  have hP_sub_inner : ∀ v ∈ P_sub.inner, v ∉ rc.S_g.sites := by
    intro v hv hvs
    have hmv : rc.emb.vEmb v ∈ rc.Ω_g := by
      have h1 := List.mem_map_of_mem (f := rc.emb.vEmb) hvs
      rw [rc.emb.hsites] at h1; exact h1
    have hvQ : rc.emb.vEmb v ∈ Q.inner := by
      unfold Path.inner at hv ⊢
      rw [← hpush_eq]; dsimp only [SocietyEmbed.pushPath]
      rw [← List.map_tail, ← List.map_dropLast]
      exact List.mem_map_of_mem hv
    -- Every vertex of `Q.inner` is `P.verts[q]` for `b < q < P.verts.length - 1`!
    obtain ⟨d, hd, hget⟩ := List.mem_iff_getElem.mp hvQ
    have hq_idx : Q.inner[d]'hd = Q.verts[d + 1]'(by unfold Path.inner at hd; simp at hd; omega) := by
      simp [Path.inner]
    have hq_P := Path.subpath_verts_getElem (P := P) (lo := b) (hi := P.verts.length - 1) (d := d + 1)
      (by unfold Path.inner at hd; simp [Q, Path.subpath] at hd; omega)
      (by unfold Path.inner at hd; simp [Q, Path.subpath] at hd; omega)
    have hveq : rc.emb.vEmb v = P.verts[b + (d + 1)]'(by unfold Path.inner at hd; simp [Q, Path.subpath] at hd; omega) :=
      hget.symm.trans (hq_idx.trans hq_P)
    exact (hsuff_V (b + (d + 1)) (by unfold Path.inner at hd; simp [Q, Path.subpath] at hd; omega) (by omega)).2.2
      ((rc.hΩ_track _).mp (hveq ▸ hmv))
  -- Orthogonality of `P_sub` to every cycle `rc.C_sub j` (`j : Fin g.1`)!
  have horth_sub : ∀ j : Fin g.1, IsOrthogonalToCycle P_sub (rc.C_sub j) := by
    intro j
    let j' : Fin s := ⟨j.1, lt_trans j.2 g.2⟩
    obtain ⟨c0, c1, hc01, hc1lt, hV_j, hE_j⟩ := hP_orth.2 j'
    have hc0_gt : b < c0 := by
      by_contra hle; push Not at hle
      exact hpref_miss_Cj j c0 hle ((hV_j ⟨c0, by omega⟩).mpr ⟨le_rfl, hc01⟩)
    have hlen_sub : P_sub.verts.length = P.verts.length - 1 - b + 1 := by
      simp [P_sub, pullPath, Q, Path.subpath]
    have hlen_sub_e : P_sub.edges.length = P.verts.length - 1 - b := by
      simp [P_sub, pullPath, Q, Path.subpath]
    refine ⟨c0 - b, c1 - b, by omega, by omega, ?_, ?_⟩
    · intro k
      have hkP : b + k.1 < P.verts.length := by omega
      have hgetV : rc.emb.vEmb P_sub.verts[k] = P.verts[b + k.1]'hkP := by
        have h1 : (rc.emb.pushPath P_sub).verts[k.1]? = some (rc.emb.vEmb P_sub.verts[k]) := by
          simp [SocietyEmbed.pushPath]
        have h2 : Q.verts[k.1]? = some (P.verts[b + k.1]'hkP) := by
          rw [List.getElem?_eq_getElem (by dsimp only [Q]; rw [Path.subpath_verts_length]; omega)]
          exact congrArg some (Path.subpath_verts_getElem (by omega) hkP)
        have h3 : (rc.emb.pushPath P_sub).verts[k.1]? = Q.verts[k.1]? := congrArg (fun R => R.verts[k.1]?) hpush_eq
        exact Option.some.inj (h1.symm.trans (h3.trans h2))
      have hCj_iff : P_sub.verts[k] ∈ (rc.C_sub j).verts ↔ P.verts[b + k.1]'hkP ∈ (C j').verts := by
        rw [rc.hC_sub j]; dsimp only [pullCycle]; rw [List.mem_map]
        constructor
        · rintro ⟨v, hv, heq⟩
          have hvI : v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
            rw [hI_eq]; exact (cycle_lt_in_inner T hR hCyl arcChoice hN (show j' < g from j.2)).1 v hv
          have hveq : P.verts[b + k.1]'hkP = v := by rw [← hgetV, ← heq, (rc.hv_right v hvI).1]
          exact hveq.symm ▸ hv
        · intro hv
          refine ⟨P.verts[b + k.1]'hkP, hv, ?_⟩
          rw [← hgetV, rc.hv_left (P_sub.verts[k]) (hP_sub_path.2.2.2.1 _ (List.getElem_mem k.2))]
      rw [hCj_iff]
      have hV' := hV_j ⟨b + k.1, hkP⟩
      simp only [Fin.getElem_fin] at hV'
      rw [hV']; omega
    · intro k
      have hkPe : b + k.1 < P.edges.length := by have := hP.2.2.1; omega
      have hgetE : rc.emb.eEmb P_sub.edges[k] = P.edges[b + k.1]'hkPe := by
        have h1 : (rc.emb.pushPath P_sub).edges[k.1]? = some (rc.emb.eEmb P_sub.edges[k]) := by
          simp [SocietyEmbed.pushPath]
        have h2 : Q.edges[k.1]? = some (P.edges[b + k.1]'hkPe) := by
          rw [List.getElem?_eq_getElem (by dsimp only [Q]; rw [Path.subpath_edges_length]; omega)]
          exact congrArg some (Path.subpath_edges_getElem (by omega) hkPe)
        have h3 : (rc.emb.pushPath P_sub).edges[k.1]? = Q.edges[k.1]? := congrArg (fun R => R.edges[k.1]?) hpush_eq
        exact Option.some.inj (h1.symm.trans (h3.trans h2))
      have hCj_iff : P_sub.edges[k] ∈ (rc.C_sub j).edges ↔ P.edges[b + k.1]'hkPe ∈ (C j').edges := by
        rw [rc.hC_sub j]; dsimp only [pullCycle]; rw [List.mem_map]
        constructor
        · rintro ⟨e, he, heq⟩
          have heI : e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges := by
            rw [hI_eq]; exact (cycle_lt_in_inner T hR hCyl arcChoice hN (show j' < g from j.2)).2 e he
          have heeq : P.edges[b + k.1]'hkPe = e := by rw [← hgetE, ← heq, (rc.he_right e heI).1]
          exact heeq.symm ▸ he
        · intro he
          refine ⟨P.edges[b + k.1]'hkPe, he, ?_⟩
          rw [← hgetE, rc.he_left (P_sub.edges[k]) (hP_sub_path.2.2.2.2 k).1]
      rw [hCj_iff]
      have hE' := hE_j ⟨b + k.1, hkPe⟩
      simp only [Fin.getElem_fin] at hE'
      rw [hE']; omega
  exact ⟨b, hb, hb_Ω, hb_Cg, fun k hk hgt => ⟨(hsuff_V k hk hgt).1, fun h => (hsuff_V k hk hgt).2.2 ((rc.hΩ_track _).mp h)⟩,
    hsuff_E, hpref_miss_Cj, ⟨⟨hP_sub_path, hfirst_site, hlast_I0, hP_sub_inner⟩, horth_sub⟩, hfirst_emb, hpush_eq⟩

/-! ## 3. Restricting a path from a restricted linkage and re-attaching outer prefixes -/

/-- Restrict a path `Q` belonging to a linkage `L` coterminal with pairwise vertex-disjoint
orthogonal radial paths `R_all : Fin k → Path` on `O(C_c)` (`c < g.1`) at cycle `g`:
* `Q` starts with `(R_all a)[0..b_a]` and ends with `(R_all b)[0..b_b].reverse` verbatim;
* `Q_sub := pullPath rc.vInv rc.eInv (Q.subpath b_a (Q.verts.length - 1 - b_b))` is a proper path
  in `rc.S_g` joining `rc.vInv ((R_all a).verts[b_a])` to `rc.vInv ((R_all b).verts[b_b])`;
* for any sub-nest `C_sub_off` starting at `c + 1` (`c + 1 < g.1`), `Q_sub` satisfies
  `Wall.IsOrthogonalTransactionPath`! -/
public theorem cropLinkagePathAtRing {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {c : ℕ} (g : Fin s) (hcg : c < g.1)
    (rc : RingCropData T hR arcChoice hN g)
    {k : ℕ} (R_all : Fin k → Path)
    (hR_orth : ∀ r : Fin k, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_all r))
    (hR_disj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (R_all r₁).verts} {v | v ∈ (R_all r₂).verts})
    {L : List Path}
    (hL_path : ∀ P ∈ L, P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (_hL_disj : ∀ i j : Fin L.length, i ≠ j → Disjoint {v | v ∈ L[i].verts} {v | v ∈ L[j].verts})
    (hcot : IsCoterminal L (List.ofFn R_all)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, lt_trans hcg g.2⟩) (hN.avoids_center ⟨c, lt_trans hcg g.2⟩))))
    {a b : Fin k} (hab : a ≠ b)
    {Q : Path} (hQL : Q ∈ L)
    (hQ_first : Q.first = (R_all a).first) (hQ_last : Q.last = (R_all b).first)
    {ba bb : ℕ} (hba : ba < (R_all a).verts.length) (hbb : bb < (R_all b).verts.length)
    (hba_Cg : (R_all a).verts[ba]'hba ∈ (C g).verts) (hbb_Cg : (R_all b).verts[bb]'hbb ∈ (C g).verts)
    (hba_Ω : (R_all a).verts[ba]'hba ∈ rc.Ω_g) (hbb_Ω : (R_all b).verts[bb]'hbb ∈ rc.Ω_g)
    (hba_suf : ∀ t (ht : t < (R_all a).verts.length), ba < t → (R_all a).verts[t]'ht ∉ rc.Ω_g)
    (hbb_suf : ∀ t (ht : t < (R_all b).verts.length), bb < t → (R_all b).verts[t]'ht ∉ rc.Ω_g) :
    ba + bb + 1 < Q.verts.length ∧
    (∀ m (hm : m ≤ ba), ∃ hqm : m < Q.verts.length, Q.verts[m]'hqm = (R_all a).verts[m]'(by omega)) ∧
    (∀ m (hm : m < ba), ∃ hqm : m < Q.edges.length,
      Q.edges[m]'hqm = (R_all a).edges[m]'(by have := (hR_orth a).1.1.2.2.1; omega)) ∧
    (∀ m (hm : m ≤ bb), ∃ hqm : m < Q.verts.length,
      Q.verts[Q.verts.length - 1 - m]'(by omega) = (R_all b).verts[m]'(by omega)) ∧
    (∀ m (hm : m < bb), ∃ hqm : m < Q.edges.length,
      Q.edges[Q.edges.length - 1 - m]'(by omega) = (R_all b).edges[m]'(by have := (hR_orth b).1.1.2.2.1; omega)) ∧
    (let Q_mid := Q.subpath ba (Q.verts.length - 1 - bb)
     let Q_sub := pullPath rc.vInv rc.eInv Q_mid
     Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
     (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
     rc.emb.vEmb Q_sub.first = (R_all a).verts[ba]'hba ∧
     rc.emb.vEmb Q_sub.last = (R_all b).verts[bb]'hbb ∧
     rc.emb.pushPath Q_sub = Q_mid) := by
  classical
  let cFin : Fin s := ⟨c, lt_trans hcg g.2⟩
  let Γc := T.fullTrace hR (hN.grounded cFin) (hN.avoids_center cFin)
  have hΓc := T.fullTrace_isCycle hR (hN.grounded cFin) (hN.avoids_center cFin)
  have hpart_cg := T.lemma_10_3_part1 hR hCyl arcChoice hN (show cFin < g from hcg)
  -- For every radial path `R_all r`, let `a0_c r` be its first contact with `C cFin`!
  have hdec_c : ∀ r : Fin k, ∃ a0 : ℕ, ∃ ha0 : a0 < (R_all r).verts.length,
      (∀ m (hm : m < a0), (R_all r).verts[m]'(by omega) ∉ (C cFin).verts) ∧
      (∀ m (hm : m < (R_all r).verts.length), (R_all r).verts[m]'hm ∈ (C g).verts → m < a0) := by
    intro r
    have hlast_c : (R_all r).last ∈ (T.innerSubgraph arcChoice Γc).verts :=
      (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ cFin from Nat.zero_le c)).1 (hR_orth r).1.2.2.1
    obtain ⟨a0, a1, ha01, ha1lt, hVc, _, _, _, _, hsuffV, _, _, _, _⟩ :=
      T.orthogonal_ray_decomp hR hCyl arcChoice hΓc (hN.separates cFin)
        (T.trackNodes_fullTrace_subset hR (hN.grounded cFin) (hN.avoids_center cFin))
        (hR_orth r).1.1 (hR_orth r).1.2.1 hlast_c ((hR_orth r).2 cFin)
    refine ⟨a0, by omega, fun m hm hmem => by
        have := ((hVc ⟨m, by omega⟩).mp hmem).1; dsimp only at this; omega,
      fun m hm hmem => by
        by_contra hge; push Not at hge
        have hcl : (R_all r).verts[m]'hm ∈ (T.closedInnerSubgraph arcChoice Γc (C cFin)).verts := by
          by_cases hle : m ≤ a1
          · exact Or.inr ((hVc ⟨m, hm⟩).mpr ⟨hge, hle⟩)
          · exact Or.inl (hsuffV m hm (by omega))
        exact Set.disjoint_left.mp hpart_cg.1 hcl (Or.inr hmem)⟩
  choose a0_c ha0_lt ha0_first ha0_gt_Cg using hdec_c
  have hba_lt_a0 : ba < a0_c a := ha0_gt_Cg a ba hba hba_Cg
  have hbb_lt_a0 : bb < a0_c b := ha0_gt_Cg b bb hbb hbb_Cg
  have hQ_in_L : Q.IsPathIn S.graph (unionPaths L).verts (unionPaths L).edges := by
    have hQp := hL_path Q hQL
    refine ⟨hQp.1, hQp.2.1, hQp.2.2.1, fun v hv => ⟨Q, hQL, hv⟩, fun i => ?_⟩
    obtain ⟨hlt, _, hJ⟩ := hQp.2.2.2.2 i
    exact ⟨hlt, ⟨Q, hQL, List.getElem_mem i.2⟩, hJ⟩
  have hUL_sub : (unionPaths L).IsSubgraphOf S.graph := by
    refine ⟨fun v ⟨P, hP, hv⟩ => (hL_path P hP).2.2.2.1 v hv, fun e ⟨P, hP, he⟩ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hlt, _, hJ⟩ := (hL_path P hP).2.2.2.2 ⟨i, hi⟩
    have hlen := (hL_path P hP).2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : i < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : i + 1 < P.verts.length)] at hJ
    refine ⟨hlt, ?_, ?_⟩
    · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1.symm ▸ ⟨P, hP, List.getElem_mem _⟩
      · exact h1.symm ▸ ⟨P, hP, List.getElem_mem _⟩
    · rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.symm ▸ ⟨P, hP, List.getElem_mem _⟩
      · exact h2.symm ▸ ⟨P, hP, List.getElem_mem _⟩
  have hforce := T.pendant_prefix_forced hR hCyl arcChoice hs hN cFin R_all hR_orth hR_disj
    hUL_sub hcot a0_c ha0_lt ha0_first hab hQ_in_L hQ_first hQ_last
  have hQ_len_gt : ba + bb + 1 < Q.verts.length := by
    -- `Q[0..ba]` = `R_all a[0..ba]` and `Q[end-bb..end]` = `R_all b[0..bb].reverse`, which are vertex-disjoint!
    obtain ⟨hq1, hq1_eq⟩ := hforce.1 ba (le_of_lt hba_lt_a0)
    obtain ⟨hq2, hq2_eq⟩ := hforce.2.2.1 bb (le_of_lt hbb_lt_a0)
    by_contra hle; push Not at hle
    have hge : Q.verts.length - 1 - bb ≤ ba := by omega
    have hlt_len : Q.verts.length - 1 - bb < Q.verts.length := by omega
    obtain ⟨hq3, hq3_eq⟩ := hforce.1 (Q.verts.length - 1 - bb) (le_trans hge (le_of_lt hba_lt_a0))
    have hveq : (R_all a).verts[Q.verts.length - 1 - bb]'(by omega) = (R_all b).verts[bb]'hbb :=
      hq3_eq.symm.trans hq2_eq
    exact Set.disjoint_left.mp (hR_disj a b hab) (List.getElem_mem _) (hveq ▸ List.getElem_mem hbb)
  -- No vertex strictly between `ba` and `Q.verts.length - 1 - bb` belongs to `rc.Ω_g`!
  have hno_inner_Ω : ∀ q (hq : q < Q.verts.length), ba < q → q < Q.verts.length - 1 - bb →
      Q.verts[q]'hq ∉ rc.Ω_g := by
    intro q hq hq1 hq2 hΩ
    have hvCg : Q.verts[q]'hq ∈ (C g).verts :=
      T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g)
        ((trackNodes_posTrace_iff T (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)) _).mp
          (rc.hΓ_eq ▸ (rc.hΩ_track _).mp hΩ))
    have hvOc : Q.verts[q]'hq ∈ (T.outerSubgraph arcChoice Γc).verts :=
      cycle_gt_in_outer T hR hCyl arcChoice hN (show cFin < g from hcg) _ hvCg
    have hm : Q.verts[q]'hq ∈ (unionPaths L).verts ∩ (T.outerSubgraph arcChoice Γc).verts :=
      ⟨⟨Q, hQL, List.getElem_mem hq⟩, hvOc⟩
    rw [hcot.1] at hm
    obtain ⟨P_r, hPr_mem, hvPr⟩ := hm.1
    rw [List.mem_ofFn] at hPr_mem
    obtain ⟨r, rfl⟩ := hPr_mem
    obtain ⟨t, ht, hget_t⟩ := List.mem_iff_getElem.mp hvPr
    have ht_lt_a0 : t < a0_c r := ha0_gt_Cg r t ht (hget_t.symm ▸ hvCg)
    by_cases hra : r = a
    · subst hra
      by_cases htba : t ≤ ba
      · obtain ⟨hqt, hqt_eq⟩ := hforce.1 t (le_trans htba (le_of_lt hba_lt_a0))
        have heq_idx : q = t := (List.Nodup.getElem_inj_iff (hL_path Q hQL).2.1).mp (hget_t.symm.trans hqt_eq.symm)
        omega
      · exact hba_suf t ht (by omega) (hget_t ▸ hΩ)
    · by_cases hrb : r = b
      · subst hrb
        by_cases htbb : t ≤ bb
        · obtain ⟨hqt, hqt_eq⟩ := hforce.2.2.1 t (le_trans htbb (le_of_lt hbb_lt_a0))
          have heq_idx : q = Q.verts.length - 1 - t :=
            (List.Nodup.getElem_inj_iff (hL_path Q hQL).2.1).mp (hget_t.symm.trans hqt_eq.symm)
          omega
        · exact hbb_suf t ht (by omega) (hget_t ▸ hΩ)
      · exact hforce.2.2.2.2 r hra hrb t ht_lt_a0 (hget_t ▸ List.getElem_mem hq)
  -- Every vertex strictly between `ba` and `Q.verts.length - 1 - bb` is in `I(Γ_g)` (and edges too)!
  have hΓg_cyc : T.map.IsCycle rc.Γ_g := rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨hI_sub, hO_sub, hIO_inter, hIO_union, _, hE_union, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  -- `Q.verts[ba + 1]` is in `I(Γ_g) \ Ω_g` (since `ba + 1 ≤ a0_c a` → `Q.verts[ba + 1] = (R_all a).verts[ba + 1]`!).
  have hba1_not_O : Q.verts[ba + 1]'(by omega) ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧
      Q.verts[ba + 1]'(by omega) ∉ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
    have hI_eq : T.innerSubgraph arcChoice rc.Γ_g =
        T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) :=
      rc.hΓ_eq ▸ innerSubgraph_posTrace_eq T arcChoice (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
    have hO_eq : T.outerSubgraph arcChoice rc.Γ_g =
        T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) :=
      rc.hΓ_eq ▸ outerSubgraph_posTrace_eq T arcChoice (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
    have hpart1_0g := T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨0, hs⟩ : Fin s) < g from Fin.mk_lt_mk.mpr (by omega))
    have hRa_lastI : (R_all a).last ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
      rw [hI_eq]; exact (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ g from Nat.zero_le g.1)).1 (hR_orth a).1.2.2.1
    have hRa_lastNotO : (R_all a).last ∉ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
      rw [hO_eq]; exact fun ho => Set.disjoint_left.mp hpart1_0g.1 (Or.inl (hR_orth a).1.2.2.1) (Or.inl ho)
    have hsites_O := (T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.2.2.2.2.1
    obtain ⟨ba', hba', hba'_tr, hsuf_a, _⟩ :=
      path_last_track_suffix T hR hCyl arcChoice hΓg_cyc hΓg_sep (hR_orth a).1.1
        (hsites_O _ (hR_orth a).1.2.1) hRa_lastI hRa_lastNotO
    have hba_eq : ba' = ba := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hsuf_a ba hba hlt).2.2 ((rc.hΩ_track _).mp hba_Ω)
      · exact hba_suf ba' hba' hgt ((rc.hΩ_track _).mpr hba'_tr)
    have hba1_lt : ba + 1 < (R_all a).verts.length := by have := ha0_lt a; omega
    obtain ⟨hq_ba1, hq_ba1_eq⟩ := hforce.1 (ba + 1) (by omega)
    have hmem := hsuf_a (ba + 1) hba1_lt (by omega)
    exact ⟨hq_ba1_eq.symm ▸ hmem.1, hq_ba1_eq.symm ▸ hmem.2.1⟩
  -- Induct across `q ∈ [ba + 1 .. Q.verts.length - 2 - bb]`: since none is in `Ω_g = I ∩ O`, all stay in `I \ O`!
  have hmid_in : ∀ q (hq : q < Q.verts.length), ba < q → q < Q.verts.length - 1 - bb →
      Q.verts[q]'hq ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧
      Q.verts[q]'hq ∉ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
    intro q
    induction q with
    | zero => intro _ h1 _; omega
    | succ q ih =>
      intro hq hq1 hq2
      by_cases hbase : q = ba
      · subst hbase; exact hba1_not_O
      · obtain ⟨hqI, hqNotO⟩ := ih (by omega) (by omega) (by omega)
        obtain ⟨helt, _, hJ⟩ := (hL_path Q hQL).2.2.2.2 ⟨q, by have := (hL_path Q hQL).2.2.1; omega⟩
        rw [List.getD_eq_getElem _ _ (by omega : q < Q.verts.length),
            List.getD_eq_getElem _ _ hq] at hJ
        have he_u : Q.edges[q]'(by have := (hL_path Q hQL).2.2.1; omega) ∈
            (T.innerSubgraph arcChoice rc.Γ_g).edges ∪ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
          rw [hE_union]; exact helt
        have heI : Q.edges[q]'(by have := (hL_path Q hQL).2.2.1; omega) ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges := by
          rcases he_u with hI | hO
          · exact hI
          · exfalso; apply hqNotO
            obtain ⟨_, ho1, ho2⟩ := hO_sub.2 _ hO
            rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1.symm ▸ ho1; exact h2.symm ▸ ho2
        obtain ⟨_, hi1, hi2⟩ := hI_sub.2 _ heI
        have hq1I : Q.verts[q + 1]'hq ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
          rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2.symm ▸ hi2; exact h1.symm ▸ hi1
        refine ⟨hq1I, fun ho => ?_⟩
        have hm : Q.verts[q + 1]'hq ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∩ (T.outerSubgraph arcChoice rc.Γ_g).verts :=
          ⟨hq1I, ho⟩
        rw [hIO_inter] at hm
        exact hno_inner_Ω (q + 1) hq hq1 hq2 ((rc.hΩ_track _).mpr hm)
  let Q_mid := Q.subpath ba (Q.verts.length - 1 - bb)
  have hQ_mid_sub : Q_mid.IsPathIn S.graph (T.innerSubgraph arcChoice rc.Γ_g).verts (T.innerSubgraph arcChoice rc.Γ_g).edges := by
    have hQm := Path.subpath_isPathIn (hL_path Q hQL) (by omega : ba ≤ Q.verts.length - 1 - bb) (by omega)
    refine ⟨hQm.1, hQm.2.1, hQm.2.2.1, ?_, ?_⟩
    · intro v hv
      obtain ⟨q, hq1, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv
      by_cases h1 : q = ba
      · obtain ⟨_, hEq⟩ := hforce.1 ba (le_of_lt hba_lt_a0)
        have hqg : Q.verts[q]'hqlt = Q.verts[ba]'(by omega) := by congr 1
        exact Or.inl (Or.inl ((rc.hΩ_track _).mp (hqg ▸ hEq.symm ▸ hba_Ω)))
      · by_cases h2 : q = Q.verts.length - 1 - bb
        · obtain ⟨_, hEq⟩ := hforce.2.2.1 bb (le_of_lt hbb_lt_a0)
          have hqg : Q.verts[q]'hqlt = Q.verts[Q.verts.length - 1 - bb]'(by omega) := by congr 1
          exact Or.inl (Or.inl ((rc.hΩ_track _).mp (hqg ▸ hEq.symm ▸ hbb_Ω)))
        · exact (hmid_in q hqlt (by omega) (by omega)).1
    · intro i
      obtain ⟨hlt, _, hJ⟩ := hQm.2.2.2.2 i
      have hi_len : i.1 < Q.verts.length - 1 - bb - ba := by simpa [Q_mid, Path.subpath] using i.2
      have hqe_lt : ba + i.1 < Q.edges.length := by have := (hL_path Q hQL).2.2.1; omega
      have hget_e : Q_mid.edges[i] = Q.edges[ba + i.1]'hqe_lt :=
        Path.subpath_edges_getElem hi_len hqe_lt
      have he_u : Q.edges[ba + i.1]'hqe_lt ∈
          (T.innerSubgraph arcChoice rc.Γ_g).edges ∪ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
        rw [hE_union]; exact (hL_path Q hQL).2.2.2.2 ⟨ba + i.1, hqe_lt⟩ |>.1
      have heI : Q.edges[ba + i.1]'hqe_lt ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges := by
        rcases he_u with hI | hO
        · exact hI
        · exfalso
          obtain ⟨_, _, hJQ⟩ := (hL_path Q hQL).2.2.2.2 ⟨ba + i.1, hqe_lt⟩
          rw [List.getD_eq_getElem _ _ (by omega : ba + i.1 < Q.verts.length),
              List.getD_eq_getElem _ _ (by omega : ba + i.1 + 1 < Q.verts.length)] at hJQ
          obtain ⟨_, ho1, ho2⟩ := hO_sub.2 _ hO
          by_cases hi0 : i.1 = 0
          · have hba1_lt_end : ba + 1 < Q.verts.length - 1 - bb := by
              by_contra hge
              have heq_idx : ba + 1 = Q.verts.length - 1 - bb := by omega
              obtain ⟨hq1, hq1_eq⟩ := hforce.1 (ba + 1) (by omega)
              obtain ⟨hq2, hq2_eq⟩ := hforce.2.2.1 bb (le_of_lt hbb_lt_a0)
              have hqg : Q.verts[ba + 1]'hq1 = Q.verts[Q.verts.length - 1 - bb]'(by omega) := by congr 1
              have hveq : (R_all a).verts[ba + 1]'(by have := ha0_lt a; omega) = (R_all b).verts[bb]'hbb :=
                hq1_eq.symm.trans (hqg.trans hq2_eq)
              exact Set.disjoint_left.mp (hR_disj a b hab) (List.getElem_mem _) (hveq ▸ List.getElem_mem hbb)
            have hnotO := (hmid_in (ba + 1) (by omega) (by omega) hba1_lt_end).2
            have hidx : Q.verts[ba + i.1 + 1]'(by omega) = Q.verts[ba + 1]'(by omega) := by congr 1; omega
            rcases hJQ with ⟨_, h2⟩ | ⟨h1, _⟩
            · rw [hidx] at h2; exact hnotO (h2.symm ▸ ho2)
            · rw [hidx] at h1; exact hnotO (h1.symm ▸ ho1)
          · have hnotO := (hmid_in (ba + i.1) (by omega) (by omega) (by omega)).2
            rcases hJQ with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hnotO (h1.symm ▸ ho1)
            · exact hnotO (h2.symm ▸ ho2)
      exact ⟨hlt, hget_e ▸ heI, hJ⟩
  let Q_sub := pullPath rc.vInv rc.eInv Q_mid
  have hQ_sub_path : Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} :=
    pullPath_isPathIn rc.emb rc.hS_g rc.hv_right rc.he_right hQ_mid_sub
  have hpush_eq : rc.emb.pushPath Q_sub = Q_mid := by
    dsimp only [SocietyEmbed.pushPath, Q_sub, pullPath]
    cases hQm_eq : Q_mid with | mk qv qe =>
    rw [hQm_eq] at hQ_mid_sub
    congr 1
    · rw [List.map_map]; apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp only [List.getElem_map, Function.comp_apply]
      exact (rc.hv_right (qv[k]'hk2) (hQ_mid_sub.2.2.2.1 _ (List.getElem_mem hk2))).1
    · rw [List.map_map]; apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp only [List.getElem_map, Function.comp_apply]
      exact (rc.he_right (qe[k]'hk2) (hQ_mid_sub.2.2.2.2 ⟨k, hk2⟩).2.1).1
  have hfirst_emb : rc.emb.vEmb Q_sub.first = (R_all a).verts[ba]'hba := by
    have h1 : Q_mid.first = Q.verts[ba]'(by omega) := Path.subpath_first (by omega) (by omega)
    obtain ⟨_, h2⟩ := hforce.1 ba (le_of_lt hba_lt_a0)
    have h3 : rc.emb.vEmb Q_sub.first = Q_mid.first := by
      cases hvs : Q_mid.verts with
      | nil => exact (hQ_mid_sub.1 hvs).elim
      | cons x xs =>
        simp only [Q_sub, pullPath, Path.first, hvs, List.map_cons, List.headD_cons]
        exact (rc.hv_right x (hQ_mid_sub.2.2.2.1 x (hvs ▸ List.mem_cons_self ..))).1
    exact h3.trans (h1.trans h2)
  have hlast_emb : rc.emb.vEmb Q_sub.last = (R_all b).verts[bb]'hbb := by
    have h1 : Q_mid.last = Q.verts[Q.verts.length - 1 - bb]'(by omega) := Path.subpath_last (by omega) (by omega)
    obtain ⟨_, h2⟩ := hforce.2.2.1 bb (le_of_lt hbb_lt_a0)
    have hposQ : 0 < Q_mid.verts.length := List.length_pos_of_ne_nil hQ_mid_sub.1
    have hposP : 0 < Q_sub.verts.length := by simpa [Q_sub, pullPath] using hposQ
    have h3 : rc.emb.vEmb Q_sub.last = Q_mid.last := by
      have hl : Q_sub.last = rc.vInv Q_mid.last := by
        unfold Path.last
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : Q_sub.verts.length - 1 < Q_sub.verts.length),
            List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : Q_mid.verts.length - 1 < Q_mid.verts.length)]
        simp only [Option.getD_some, Q_sub, pullPath, List.getElem_map, List.length_map]
      rw [hl]
      exact (rc.hv_right Q_mid.last (hQ_mid_sub.2.2.2.1 Q_mid.last (by
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _))).1
    exact h3.trans (h1.trans h2)
  have hinner_proper : ∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites := by
    intro v hv hvs
    have hmv : rc.emb.vEmb v ∈ rc.Ω_g := by
      have h1 := List.mem_map_of_mem (f := rc.emb.vEmb) hvs
      rw [rc.emb.hsites] at h1; exact h1
    have hvQ : rc.emb.vEmb v ∈ Q_mid.inner := by
      unfold Path.inner at hv ⊢
      rw [← hpush_eq]; dsimp only [SocietyEmbed.pushPath]
      rw [← List.map_tail, ← List.map_dropLast]
      exact List.mem_map_of_mem hv
    obtain ⟨d, hd, hget⟩ := List.mem_iff_getElem.mp hvQ
    have hq_idx : Q_mid.inner[d]'hd = Q_mid.verts[d + 1]'(by unfold Path.inner at hd; simp at hd; omega) := by
      simp [Path.inner]
    have hq_Q := Path.subpath_verts_getElem (P := Q) (lo := ba) (hi := Q.verts.length - 1 - bb) (d := d + 1)
      (by unfold Path.inner at hd; simp [Q_mid, Path.subpath] at hd; omega)
      (by unfold Path.inner at hd; simp [Q_mid, Path.subpath] at hd; omega)
    have hveq : rc.emb.vEmb v = Q.verts[ba + (d + 1)]'(by unfold Path.inner at hd; simp [Q_mid, Path.subpath] at hd; omega) :=
      hget.symm.trans (hq_idx.trans hq_Q)
    exact hno_inner_Ω (ba + (d + 1)) (by unfold Path.inner at hd; simp [Q_mid, Path.subpath] at hd; omega)
      (by omega) (by unfold Path.inner at hd; simp [Q_mid, Path.subpath] at hd; omega) (hveq ▸ hmv)
  exact ⟨hQ_len_gt, fun m hm => hforce.1 m (le_trans hm (le_of_lt hba_lt_a0)),
    fun m hm => hforce.2.1 m (lt_trans hm hba_lt_a0),
    fun m hm => hforce.2.2.1 m (le_trans hm (le_of_lt hbb_lt_a0)),
    fun m hm => hforce.2.2.2.1 m (lt_trans hm hbb_lt_a0),
    hQ_sub_path, hinner_proper, hfirst_emb, hlast_emb, hpush_eq⟩

/-! ## 4. Proving `Wall.IsOrthogonalTransactionPath` on the `L` cycles `c + 1 .. c + L` inside `S_g`
-/

/-- A restricted path `Q_sub` in `rc.S_g` (coming from a linkage coterminal with pairwise disjoint
orthogonal radial paths `R_all` on `O(C_c)`) satisfies `Wall.IsOrthogonalTransactionPath` on any
sub-nest `C_sub_off : Fin L → Cycle` (`C_sub_off k = rc.C_sub ⟨c + 1 + k.1, _⟩`, `0 < L`,
`c + 1 + L ≤ g.1`). -/
public theorem cropPath_isOrthogonalTransactionPath {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {c L : ℕ} (hL_pos : 0 < L) (g : Fin s) (hcgL : c + 1 + L ≤ g.1)
    (rc : RingCropData T hR arcChoice hN g)
    (C_off : Fin L → Cycle) (hC_off : ∀ j : Fin L, C_off j = rc.C_sub ⟨c + 1 + j.1, by omega⟩)
    (hN_off : rc.T_g.IsNest rc.hR_g C_off)
    {k : ℕ} (R_all : Fin k → Path)
    (hR_orth : ∀ r : Fin k, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_all r))
    (hR_disj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (R_all r₁).verts} {v | v ∈ (R_all r₂).verts})
    {L_paths : List Path}
    (hL_path : ∀ P ∈ L_paths, P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hcot : IsCoterminal L_paths (List.ofFn R_all)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, by omega⟩) (hN.avoids_center ⟨c, by omega⟩))))
    {a b : Fin k} (hab : a ≠ b)
    {Q : Path} (hQL : Q ∈ L_paths)
    (hQ_first : Q.first = (R_all a).first) (hQ_last : Q.last = (R_all b).first)
    {ba bb : ℕ} (hba : ba < (R_all a).verts.length) (hbb : bb < (R_all b).verts.length)
    (hba_Cg : (R_all a).verts[ba]'hba ∈ (C g).verts) (hbb_Cg : (R_all b).verts[bb]'hbb ∈ (C g).verts)
    (hba_Ω : (R_all a).verts[ba]'hba ∈ rc.Ω_g) (hbb_Ω : (R_all b).verts[bb]'hbb ∈ rc.Ω_g)
    (hba_suf : ∀ t (ht : t < (R_all a).verts.length), ba < t → (R_all a).verts[t]'ht ∉ rc.Ω_g)
    (hbb_suf : ∀ t (ht : t < (R_all b).verts.length), bb < t → (R_all b).verts[t]'ht ∉ rc.Ω_g)
    (hba_miss : ∀ j : Fin g.1, ∀ t (ht : t ≤ ba), (R_all a).verts[t]'(by omega) ∉ (C ⟨j.1, lt_trans j.2 g.2⟩).verts)
    (hbb_miss : ∀ j : Fin g.1, ∀ t (ht : t ≤ bb), (R_all b).verts[t]'(by omega) ∉ (C ⟨j.1, lt_trans j.2 g.2⟩).verts)
    (hQ_sub_len : ba + bb + 1 < Q.verts.length)
    (hQ_sub_path : (pullPath rc.vInv rc.eInv (Q.subpath ba (Q.verts.length - 1 - bb))).IsPathIn
      rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (hQ_sub_proper : ∀ v ∈ (pullPath rc.vInv rc.eInv (Q.subpath ba (Q.verts.length - 1 - bb))).inner,
      v ∉ rc.S_g.sites)
    (hQ_push : rc.emb.pushPath (pullPath rc.vInv rc.eInv (Q.subpath ba (Q.verts.length - 1 - bb))) =
      Q.subpath ba (Q.verts.length - 1 - bb)) :
    Wall.IsOrthogonalTransactionPath rc.T_g rc.hR_g rc.arcChoice_g hL_pos hN_off
      (pullPath rc.vInv rc.eInv (Q.subpath ba (Q.verts.length - 1 - bb))) := by
  classical
  let cFin : Fin s := ⟨c, by omega⟩
  let c1Fin : Fin s := ⟨c + 1, by omega⟩
  let Γc := T.fullTrace hR (hN.grounded cFin) (hN.avoids_center cFin)
  let Γc1 := T.fullTrace hR (hN.grounded c1Fin) (hN.avoids_center c1Fin)
  have hΓc := T.fullTrace_isCycle hR (hN.grounded cFin) (hN.avoids_center cFin)
  have hΓc1 := T.fullTrace_isCycle hR (hN.grounded c1Fin) (hN.avoids_center c1Fin)
  have hpart_cc1 := T.lemma_10_3_part1 hR hCyl arcChoice hN (show cFin < c1Fin from Fin.mk_lt_mk.mpr (by omega))
  -- Apply `pendant_prefix_forced` at cycle `c`:
  have hdec_c : ∀ r : Fin k, ∃ a0 : ℕ, ∃ ha0 : a0 < (R_all r).verts.length,
      (∀ m (hm : m < a0), (R_all r).verts[m]'(by omega) ∉ (C cFin).verts) ∧
      (R_all r).verts[a0]'ha0 ∈ (C cFin).verts ∧
      (∀ j' : Fin s, cFin < j' → ∀ m (hm : m < (R_all r).verts.length),
        (R_all r).verts[m]'hm ∈ (C j').verts → m < a0) := by
    intro r
    have hlast_c : (R_all r).last ∈ (T.innerSubgraph arcChoice Γc).verts :=
      (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ cFin from Nat.zero_le c)).1 (hR_orth r).1.2.2.1
    obtain ⟨a0, a1, ha01, ha1lt, hVc, _, _, _, _, hsuffV, _, _, _, _⟩ :=
      T.orthogonal_ray_decomp hR hCyl arcChoice hΓc (hN.separates cFin)
        (T.trackNodes_fullTrace_subset hR (hN.grounded cFin) (hN.avoids_center cFin))
        (hR_orth r).1.1 (hR_orth r).1.2.1 hlast_c ((hR_orth r).2 cFin)
    refine ⟨a0, by omega,
      fun m hm hmem => by have := ((hVc ⟨m, by omega⟩).mp hmem).1; dsimp only at this; omega,
      (hVc ⟨a0, by omega⟩).mpr ⟨le_rfl, ha01⟩,
      fun j' hcj' m hm hmem => by
        by_contra hge; push Not at hge
        have hpart_cj' := T.lemma_10_3_part1 hR hCyl arcChoice hN hcj'
        have hcl : (R_all r).verts[m]'hm ∈ (T.closedInnerSubgraph arcChoice Γc (C cFin)).verts := by
          by_cases hle : m ≤ a1
          · exact Or.inr ((hVc ⟨m, hm⟩).mpr ⟨hge, hle⟩)
          · exact Or.inl (hsuffV m hm (by omega))
        exact Set.disjoint_left.mp hpart_cj'.1 hcl (Or.inr hmem)⟩
  choose a0_c ha0_lt ha0_first ha0_mem_c ha0_gt_outer using hdec_c
  have hQ_in_L : Q.IsPathIn S.graph (unionPaths L_paths).verts (unionPaths L_paths).edges := by
    have hQp := hL_path Q hQL
    refine ⟨hQp.1, hQp.2.1, hQp.2.2.1, fun v hv => ⟨Q, hQL, hv⟩, fun i => ?_⟩
    obtain ⟨hlt, _, hJ⟩ := hQp.2.2.2.2 i
    exact ⟨hlt, ⟨Q, hQL, List.getElem_mem i.2⟩, hJ⟩
  have hUL_sub : (unionPaths L_paths).IsSubgraphOf S.graph := by
    refine ⟨fun v ⟨P, hP, hv⟩ => (hL_path P hP).2.2.2.1 v hv, fun e ⟨P, hP, he⟩ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hlt, _, hJ⟩ := (hL_path P hP).2.2.2.2 ⟨i, hi⟩
    have hlen := (hL_path P hP).2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : i < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : i + 1 < P.verts.length)] at hJ
    refine ⟨hlt, ?_, ?_⟩
    · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1.symm ▸ ⟨P, hP, List.getElem_mem _⟩
    · rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2.symm ▸ ⟨P, hP, List.getElem_mem _⟩
  have hforce := T.pendant_prefix_forced hR hCyl arcChoice hs hN cFin R_all hR_orth hR_disj
    hUL_sub hcot a0_c ha0_lt ha0_first hab hQ_in_L hQ_first hQ_last
  have hlast_c1_a : (R_all a).last ∈ (T.innerSubgraph arcChoice Γc1).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ c1Fin from Nat.zero_le _)).1 (hR_orth a).1.2.2.1
  obtain ⟨a0_1a, a1_1a, ha01_a, ha1lt_a, hV1a, _, _, _, _, hsuffV1a, _, hsuffNotO1a, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓc1 (hN.separates c1Fin)
      (T.trackNodes_fullTrace_subset hR (hN.grounded c1Fin) (hN.avoids_center c1Fin))
      (hR_orth a).1.1 (hR_orth a).1.2.1 hlast_c1_a ((hR_orth a).2 c1Fin)
  have hlast_c1_b : (R_all b).last ∈ (T.innerSubgraph arcChoice Γc1).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ c1Fin from Nat.zero_le _)).1 (hR_orth b).1.2.2.1
  obtain ⟨a0_1b, a1_1b, ha01_b, ha1lt_b, hV1b, _, _, _, _, _, _, _, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓc1 (hN.separates c1Fin)
      (T.trackNodes_fullTrace_subset hR (hN.grounded c1Fin) (hN.avoids_center c1Fin))
      (hR_orth b).1.1 (hR_orth b).1.2.1 hlast_c1_b ((hR_orth b).2 c1Fin)
  have ha1_a_lt_a0c : a1_1a < a0_c a :=
    ha0_gt_outer a c1Fin (Fin.mk_lt_mk.mpr (by omega)) a1_1a ha1lt_a ((hV1a ⟨a1_1a, ha1lt_a⟩).mpr ⟨ha01_a, le_rfl⟩)
  have ha1_b_lt_a0c : a1_1b < a0_c b :=
    ha0_gt_outer b c1Fin (Fin.mk_lt_mk.mpr (by omega)) a1_1b ha1lt_b ((hV1b ⟨a1_1b, ha1lt_b⟩).mpr ⟨ha01_b, le_rfl⟩)
  have hba_lt_a01a : ba < a0_1a := by
    by_contra hle; push Not at hle
    exact hba_miss ⟨c + 1, by omega⟩ a0_1a hle ((hV1a ⟨a0_1a, by omega⟩).mpr ⟨le_rfl, ha01_a⟩)
  have hbb_lt_a01b : bb < a0_1b := by
    by_contra hle; push Not at hle
    exact hbb_miss ⟨c + 1, by omega⟩ a0_1b hle ((hV1b ⟨a0_1b, by omega⟩).mpr ⟨le_rfl, ha01_b⟩)
  have hm_lt_end : a1_1a + 1 < Q.verts.length - 1 - a1_1b := by
    obtain ⟨hq1, hq1_eq⟩ := hforce.1 (a1_1a + 1) ha1_a_lt_a0c
    obtain ⟨hq2, hq2_eq⟩ := hforce.2.2.1 a1_1b (le_of_lt ha1_b_lt_a0c)
    by_contra hge; push Not at hge
    have hle_m : Q.verts.length - 1 - a1_1b ≤ a1_1a + 1 := hge
    obtain ⟨hq3, hq3_eq⟩ := hforce.1 (Q.verts.length - 1 - a1_1b) (le_trans hle_m ha1_a_lt_a0c)
    have hveq : (R_all a).verts[Q.verts.length - 1 - a1_1b]'(by have := ha0_lt a; omega) = (R_all b).verts[a1_1b]'ha1lt_b :=
      hq3_eq.symm.trans hq2_eq
    exact Set.disjoint_left.mp (hR_disj a b hab) (List.getElem_mem _) (hveq ▸ List.getElem_mem ha1lt_b)
  let Q_mid := Q.subpath ba (Q.verts.length - 1 - bb)
  let Q_sub := pullPath rc.vInv rc.eInv Q_mid
  have hQsub_len : Q_sub.verts.length = Q.verts.length - 1 - bb - ba + 1 := by
    simp [Q_sub, pullPath, Q_mid, Path.subpath]
  have hQsub_elen : Q_sub.edges.length = Q.verts.length - 1 - bb - ba := by
    simp [Q_sub, pullPath, Q_mid, Path.subpath]
  let m := a1_1a + 1 - ba
  have hm_lt : m < Q_sub.verts.length := by omega
  have hQsub_emb_get : ∀ d (hd : d < Q_sub.verts.length),
      rc.emb.vEmb (Q_sub.verts[d]'hd) = Q.verts[ba + d]'(by omega) := fun d hd => by
    have h1 : (rc.emb.pushPath Q_sub).verts[d]? = some (rc.emb.vEmb (Q_sub.verts[d]'hd)) := by
      simp [SocietyEmbed.pushPath, List.getElem?_eq_getElem hd]
    have h2 : Q_mid.verts[d]? = some (Q.verts[ba + d]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by simp [Q_mid, Path.subpath]; omega)]
      exact congrArg some (Path.subpath_verts_getElem (by omega) (by omega))
    have h3 : (rc.emb.pushPath Q_sub).verts[d]? = Q_mid.verts[d]? := congrArg (fun P => P.verts[d]?) hQ_push
    exact Option.some.inj (h1.symm.trans (h3.trans h2))
  have hQsub_emb_edge : ∀ d (hd : d < Q_sub.edges.length),
      rc.emb.eEmb (Q_sub.edges[d]'hd) = Q.edges[ba + d]'(by have := (hL_path Q hQL).2.2.1; omega) := fun d hd => by
    have h1 : (rc.emb.pushPath Q_sub).edges[d]? = some (rc.emb.eEmb (Q_sub.edges[d]'hd)) := by
      simp [SocietyEmbed.pushPath, List.getElem?_eq_getElem hd]
    have h2 : Q_mid.edges[d]? = some (Q.edges[ba + d]'(by have := (hL_path Q hQL).2.2.1; omega)) := by
      rw [List.getElem?_eq_getElem (by simp [Q_mid, Path.subpath]; omega)]
      exact congrArg some (Path.subpath_edges_getElem (by omega) (by have := (hL_path Q hQL).2.2.1; omega))
    have h3 : (rc.emb.pushPath Q_sub).edges[d]? = Q_mid.edges[d]? := congrArg (fun P => P.edges[d]?) hQ_push
    exact Option.some.inj (h1.symm.trans (h3.trans h2))
  have hm_emb : rc.emb.vEmb (Q_sub.verts[m]'hm_lt) = (R_all a).verts[a1_1a + 1]'(by have := ha0_lt a; omega) := by
    rw [hQsub_emb_get m hm_lt]
    obtain ⟨hqm, hqm_eq⟩ := hforce.1 (a1_1a + 1) ha1_a_lt_a0c
    have hidx : ba + m = a1_1a + 1 := by omega
    have hg : Q.verts[ba + m]'(by omega) = Q.verts[a1_1a + 1]'hqm := by congr 1
    exact hg.trans hqm_eq
  have hI_eq : T.innerSubgraph arcChoice rc.Γ_g =
      T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) :=
    rc.hΓ_eq ▸ innerSubgraph_posTrace_eq T arcChoice (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hCoff_v_iff : ∀ (j : Fin L) (u : ℕ), u < rc.S_g.graph.n →
      (u ∈ (C_off j).verts ↔ rc.emb.vEmb u ∈ (C ⟨c + 1 + j.1, by omega⟩).verts) := by
    intro j u hu
    rw [hC_off j, rc.hC_sub ⟨c + 1 + j.1, by omega⟩]; dsimp only [pullCycle]; rw [List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvI : v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
        rw [hI_eq]
        exact (cycle_lt_in_inner T hR hCyl arcChoice hN (show (⟨c + 1 + j.1, by omega⟩ : Fin s) < g from Fin.mk_lt_mk.mpr (by omega))).1 v hv
      rwa [(rc.hv_right v hvI).1]
    · intro hv; exact ⟨rc.emb.vEmb u, hv, rc.hv_left u hu⟩
  have hCoff_e_iff : ∀ (j : Fin L) (e : ℕ), e < rc.S_g.graph.m →
      (e ∈ (C_off j).edges ↔ rc.emb.eEmb e ∈ (C ⟨c + 1 + j.1, by omega⟩).edges) := by
    intro j e he
    rw [hC_off j, rc.hC_sub ⟨c + 1 + j.1, by omega⟩]; dsimp only [pullCycle]; rw [List.mem_map]
    constructor
    · rintro ⟨e0, he0, rfl⟩
      have heI : e0 ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges := by
        rw [hI_eq]
        exact (cycle_lt_in_inner T hR hCyl arcChoice hN (show (⟨c + 1 + j.1, by omega⟩ : Fin s) < g from Fin.mk_lt_mk.mpr (by omega))).2 e0 he0
      rwa [(rc.he_right e0 heI).1]
    · intro he0; exact ⟨rc.emb.eEmb e, he0, rc.he_left e he⟩
  have hm_not_C0 : Q_sub.verts[m]'hm_lt ∉ (C_off ⟨0, hL_pos⟩).verts := by
    rw [hCoff_v_iff ⟨0, hL_pos⟩ _ (hQ_sub_path.2.2.2.1 _ (List.getElem_mem hm_lt)), hm_emb]
    intro hmem
    have := ((hV1a ⟨a1_1a + 1, by have := ha0_lt a; omega⟩).mp hmem).2; dsimp only at this; omega
  have hm_in_I0 : Q_sub.verts[m]'hm_lt ∈ (rc.T_g.innerSubgraph rc.arcChoice_g
      (rc.T_g.fullTrace rc.hR_g (hN_off.grounded ⟨0, hL_pos⟩) (hN_off.avoids_center ⟨0, hL_pos⟩))).verts := by
    have hlt_m : Q_sub.verts[m]'hm_lt < rc.S_g.graph.n := hQ_sub_path.2.2.2.1 _ (List.getElem_mem hm_lt)
    have hft_eq : rc.T_g.fullTrace rc.hR_g (hN_off.grounded ⟨0, hL_pos⟩) (hN_off.avoids_center ⟨0, hL_pos⟩) =
        rc.T_g.fullTrace rc.hR_g (rc.hN_g.grounded ⟨c + 1, by omega⟩) (rc.hN_g.avoids_center ⟨c + 1, by omega⟩) := by
      congr 1; exact hC_off ⟨0, hL_pos⟩
    rw [hft_eq, rc.hinner_verts_iff ⟨c + 1, by omega⟩ _ hlt_m, hm_emb]
    exact hsuffV1a (a1_1a + 1) (by have := ha0_lt a; omega) (by omega)
  -- Helper: `Q_sub.first ∈ rc.S_g.sites` and `Q_sub.last ∈ rc.S_g.sites`!
  have hQsub_first_site : Q_sub.first ∈ rc.S_g.sites := by
    have h1 : rc.emb.vEmb Q_sub.first = (R_all a).verts[ba]'hba := by
      have hf : Q_sub.first = Q_sub.verts[0]'(by omega) := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hf, hQsub_emb_get 0 (by omega)]
      obtain ⟨_, hEq⟩ := hforce.1 ba (le_of_lt (lt_trans hba_lt_a01a (lt_of_le_of_lt ha01_a ha1_a_lt_a0c)))
      have hg : Q.verts[ba + 0]'(by omega) = Q.verts[ba]'(by omega) := by congr 1
      exact hg.trans hEq
    have hm : rc.emb.vEmb Q_sub.first ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ h1.symm ▸ hba_Ω
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
    have hlt_f : Q_sub.first < rc.S_g.graph.n := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      exact hQ_sub_path.2.2.2.1 _ (List.getElem_mem _)
    exact (rc.emb.hv_inj (rc.hS_g.2.2 u hu) hlt_f heq) ▸ hu
  have hQsub_last_site : Q_sub.last ∈ rc.S_g.sites := by
    have h1 : rc.emb.vEmb Q_sub.last = (R_all b).verts[bb]'hbb := by
      have hl : Q_sub.last = Q_sub.verts[Q_sub.verts.length - 1]'(by omega) := by
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hl, hQsub_emb_get (Q_sub.verts.length - 1) (by omega)]
      obtain ⟨_, hEq⟩ := hforce.2.2.1 bb (le_of_lt (lt_trans hbb_lt_a01b (lt_of_le_of_lt ha01_b ha1_b_lt_a0c)))
      have hg : Q.verts[ba + (Q_sub.verts.length - 1)]'(by omega) = Q.verts[Q.verts.length - 1 - bb]'(by omega) := by
        congr 1; omega
      exact hg.trans hEq
    have hm : rc.emb.vEmb Q_sub.last ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ h1.symm ▸ hbb_Ω
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
    have hlt_l : Q_sub.last < rc.S_g.graph.n := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      exact hQ_sub_path.2.2.2.1 _ (List.getElem_mem _)
    exact (rc.emb.hv_inj (rc.hS_g.2.2 u hu) hlt_l heq) ▸ hu
  -- Every vertex/edge of `Q` in `C_{c+1+j}` lies in `(R_all a)[0..a1_ja]` (`< m_orig`) or `(R_all b)[0..a1_jb]` (`> m_orig`)!
  have hQ_ring_v_iff : ∀ (j : Fin L) (q : Fin Q.verts.length),
      Q.verts[q] ∈ (C ⟨c + 1 + j.1, by omega⟩).verts ↔
      (∃ hqa : q.1 < a0_c a, (R_all a).verts[q.1]'(by have := ha0_lt a; omega) ∈ (C ⟨c + 1 + j.1, by omega⟩).verts) ∨
      (∃ hqb : Q.verts.length - 1 - q.1 < a0_c b,
        (R_all b).verts[Q.verts.length - 1 - q.1]'(by have := ha0_lt b; omega) ∈ (C ⟨c + 1 + j.1, by omega⟩).verts) := by
    intro j q
    let jFin : Fin s := ⟨c + 1 + j.1, by omega⟩
    constructor
    · intro hmem
      have hvOc : Q.verts[q] ∈ (T.outerSubgraph arcChoice Γc).verts :=
        cycle_gt_in_outer T hR hCyl arcChoice hN (show cFin < jFin from Fin.mk_lt_mk.mpr (by omega)) _ hmem
      have hm : Q.verts[q] ∈ (unionPaths L_paths).verts ∩ (T.outerSubgraph arcChoice Γc).verts :=
        ⟨⟨Q, hQL, List.getElem_mem q.2⟩, hvOc⟩
      rw [hcot.1] at hm
      obtain ⟨P_r, hPr_mem, hvPr⟩ := hm.1
      rw [List.mem_ofFn] at hPr_mem; obtain ⟨r, rfl⟩ := hPr_mem
      obtain ⟨t, ht, hget_t⟩ := List.mem_iff_getElem.mp hvPr
      have ht_lt : t < a0_c r := ha0_gt_outer r jFin (Fin.mk_lt_mk.mpr (by omega)) t ht (hget_t.symm ▸ hmem)
      by_cases hra : r = a
      · subst hra
        obtain ⟨hqt, hqt_eq⟩ := hforce.1 t (le_of_lt ht_lt)
        have hqe : q.1 = t := (List.Nodup.getElem_inj_iff (hL_path Q hQL).2.1).mp (hget_t.symm.trans hqt_eq.symm)
        left; exact ⟨hqe ▸ ht_lt, by convert hget_t.symm ▸ hmem using 2⟩
      · by_cases hrb : r = b
        · subst hrb
          obtain ⟨hqt, hqt_eq⟩ := hforce.2.2.1 t (le_of_lt ht_lt)
          have hqe : q.1 = Q.verts.length - 1 - t :=
            (List.Nodup.getElem_inj_iff (hL_path Q hQL).2.1).mp (hget_t.symm.trans hqt_eq.symm)
          have hte : Q.verts.length - 1 - q.1 = t := by omega
          right; exact ⟨hte ▸ ht_lt, by convert hget_t.symm ▸ hmem using 2⟩
        · exact (hforce.2.2.2.2 r hra hrb t ht_lt (hget_t ▸ List.getElem_mem q.2)).elim
    · rintro (⟨hqa, hmem⟩ | ⟨hqb, hmem⟩)
      · obtain ⟨_, hEq⟩ := hforce.1 q.1 (le_of_lt hqa); exact hEq.symm ▸ hmem
      · obtain ⟨_, hEq⟩ := hforce.2.2.1 (Q.verts.length - 1 - q.1) (le_of_lt hqb)
        have hg : Q.verts[Q.verts.length - 1 - (Q.verts.length - 1 - q.1)]'(by omega) = Q.verts[q] := by congr 1; omega
        exact (hg.symm.trans hEq).symm ▸ hmem
  -- On `j : Fin L`, every vertex of `R_all a` (resp. `R_all b`) in `C_{c+1+j}` has index `≤ a1_1a` (resp. `≤ a1_1b`):
  have hle_a1a : ∀ (j : Fin L) (t : ℕ) (ht : t < (R_all a).verts.length),
      (R_all a).verts[t]'ht ∈ (C ⟨c + 1 + j.1, by omega⟩).verts → t ≤ a1_1a := by
    intro j t ht hmem
    by_cases hj0 : j.1 = 0
    · have h1 : (⟨c + 1 + j.1, by omega⟩ : Fin s) = c1Fin := Fin.ext (show c + 1 + j.1 = c + 1 by omega)
      rw [h1] at hmem; exact ((hV1a ⟨t, ht⟩).mp hmem).2
    · by_contra hgt; push Not at hgt
      have hlt : c1Fin < (⟨c + 1 + j.1, by omega⟩ : Fin s) := Fin.mk_lt_mk.mpr (show c + 1 < c + 1 + j.1 by omega)
      exact hsuffNotO1a t ht hgt (cycle_gt_in_outer T hR hCyl arcChoice hN hlt _ hmem)
  have hle_a1b : ∀ (j : Fin L) (t : ℕ) (ht : t < (R_all b).verts.length),
      (R_all b).verts[t]'ht ∈ (C ⟨c + 1 + j.1, by omega⟩).verts → t ≤ a1_1b := by
    intro j t ht hmem
    by_cases hj0 : j.1 = 0
    · have h1 : (⟨c + 1 + j.1, by omega⟩ : Fin s) = c1Fin := Fin.ext (show c + 1 + j.1 = c + 1 by omega)
      rw [h1] at hmem; exact ((hV1b ⟨t, ht⟩).mp hmem).2
    · by_contra hgt; push Not at hgt
      have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN (show c1Fin < ⟨c + 1 + j.1, by omega⟩ from Fin.mk_lt_mk.mpr (show c + 1 < c + 1 + j.1 by omega))
      have hnotI : (R_all b).verts[t]'ht ∉ (T.closedInnerSubgraph arcChoice Γc1 (C c1Fin)).verts := fun hcl =>
        Set.disjoint_left.mp hpart.1 hcl (Or.inr hmem)
      obtain ⟨u0, u1, hu01, hu1lt, hVu, _, _, _, _, hsV, _, _, _, _⟩ :=
        T.orthogonal_ray_decomp hR hCyl arcChoice hΓc1 (hN.separates c1Fin)
          (T.trackNodes_fullTrace_subset hR (hN.grounded c1Fin) (hN.avoids_center c1Fin))
          (hR_orth b).1.1 (hR_orth b).1.2.1 hlast_c1_b ((hR_orth b).2 c1Fin)
      have hu1_eq : u1 = a1_1b := by
        have h1 := ((hV1b ⟨u1, hu1lt⟩).mp ((hVu ⟨u1, hu1lt⟩).mpr ⟨hu01, le_rfl⟩)).2
        have h2 := ((hVu ⟨a1_1b, ha1lt_b⟩).mp ((hV1b ⟨a1_1b, ha1lt_b⟩).mpr ⟨ha01_b, le_rfl⟩)).2
        dsimp only at h1 h2; omega
      exact hnotI (Or.inl (hsV t ht (by omega)))
  -- Helper: `Wall.pathSlice Q_sub lo hi` is a valid path in `rc.S_g`!
  have hslice_path : ∀ lo hi (hlo : lo ≤ hi) (hhi : hi < Q_sub.verts.length),
      (Wall.pathSlice Q_sub lo hi hlo hhi).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} := by
    intro lo hi hlo hhi
    have heq : Wall.pathSlice Q_sub lo hi hlo hhi = Q_sub.subpath lo hi := by
      dsimp only [Wall.pathSlice, Path.subpath]
      congr 1
      · apply List.ext_getElem (by simp)
        intro d hd1 hd2; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem _ _ (by simp at hd1; omega)).symm
      · apply List.ext_getElem (by simp)
        intro d hd1 hd2; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [heq]; exact Path.subpath_isPathIn hQ_sub_path hlo hhi
  have hslice_inner_sub : ∀ lo hi (hlo : lo ≤ hi) (hhi : hi < Q_sub.verts.length) v,
      v ∈ (Wall.pathSlice Q_sub lo hi hlo hhi).inner → v ∈ Q_sub.inner := by
    intro lo hi hlo hhi v hv
    obtain ⟨d, hd, hget⟩ := List.mem_iff_getElem.mp hv
    have hd_lt : d + 1 < hi - lo + 1 := by unfold Path.inner at hd; simp [Wall.pathSlice] at hd; omega
    have hv_eq : v = Q_sub.verts[lo + (d + 1)]'(by omega) := by
      have h1 : (Wall.pathSlice Q_sub lo hi hlo hhi).inner[d]'hd =
          (Wall.pathSlice Q_sub lo hi hlo hhi).verts[d + 1]'(by simp [Wall.pathSlice, hd_lt]) := by
        simp [Path.inner]
      exact hget.symm.trans (h1.trans (Wall.pathSlice_getElem hlo hhi (d + 1) (by simp [Wall.pathSlice, hd_lt])))
    have hq_in : lo + d < Q_sub.inner.length := by
      unfold Path.inner at hd ⊢; simp [Wall.pathSlice] at hd ⊢; omega
    have hg_in : Q_sub.inner[lo + d]'hq_in = Q_sub.verts[lo + (d + 1)]'(by omega) := by
      simp only [Path.inner, List.getElem_dropLast, List.getElem_tail]; congr 1
    rw [hv_eq, ← hg_in]; exact List.getElem_mem hq_in
  refine ⟨m, hm_lt, hm_not_C0, ?_, ?_⟩
  · -- First half: `P1 := Wall.pathSlice Q_sub 0 m`!
    let P1 := Wall.pathSlice Q_sub 0 m (Nat.zero_le m) hm_lt
    have hP1 := hslice_path 0 m (Nat.zero_le m) hm_lt
    have hP1_f : P1.first = Q_sub.first := by
      unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [P1, Wall.pathSlice]),
          List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < Q_sub.verts.length)]
      simp [P1, Wall.pathSlice]
    have hP1_l : P1.last = Q_sub.verts[m]'hm_lt := by
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by simp [P1, Wall.pathSlice] : P1.verts.length - 1 < P1.verts.length)]
      simp only [Option.getD_some, P1, Wall.pathSlice, List.length_ofFn, Nat.sub_zero, Nat.add_sub_cancel, List.getElem_ofFn, Nat.zero_add]
    refine ⟨⟨hP1, hP1_f.symm ▸ hQsub_first_site, hP1_l.symm ▸ hm_in_I0,
      fun v hv => hQ_sub_proper v (hslice_inner_sub 0 m (Nat.zero_le m) hm_lt v hv)⟩, fun j => ?_⟩
    let jFin : Fin s := ⟨c + 1 + j.1, by omega⟩
    obtain ⟨u0, u1, hu01, hu1lt, hVu, hEu⟩ := (hR_orth a).2 jFin
    have hu1_le : u1 ≤ a1_1a := hle_a1a j u1 hu1lt ((hVu ⟨u1, hu1lt⟩).mpr ⟨hu01, le_rfl⟩)
    have hba_lt_u0 : ba < u0 := by
      by_contra hle; push Not at hle
      exact hba_miss ⟨c + 1 + j.1, by omega⟩ u0 hle ((hVu ⟨u0, by omega⟩).mpr ⟨le_rfl, hu01⟩)
    refine ⟨u0 - ba, u1 - ba, by omega, by simp [Wall.pathSlice]; omega, ?_, ?_⟩
    · intro k
      have hk_m : k.1 ≤ m := by have := k.2; simp [Wall.pathSlice] at this; omega
      have hget1 : P1.verts[k] = Q_sub.verts[k.1]'(by omega) := by
        simpa [P1] using Wall.pathSlice_getElem (Nat.zero_le m) hm_lt k.1 k.2
      rw [hget1, hCoff_v_iff j _ (hQ_sub_path.2.2.2.1 _ (List.getElem_mem _)), hQsub_emb_get k.1 (by omega)]
      obtain ⟨hqk, hqk_eq⟩ := hforce.1 (ba + k.1) (by omega)
      have hg : Q.verts[ba + k.1]'(by omega) = (R_all a).verts[ba + k.1]'(by have := ha0_lt a; omega) := hqk_eq
      rw [hg]
      have hV' := hVu ⟨ba + k.1, by have := ha0_lt a; omega⟩
      simp only [Fin.getElem_fin] at hV'
      rw [hV']; omega
    · intro k
      have hk_m : k.1 < m := by have := k.2; simp [Wall.pathSlice] at this; omega
      have hk_el : k.1 < Q_sub.edges.length := by rw [hQsub_elen]; omega
      have hgetE1 : P1.edges[k] = Q_sub.edges[k.1]'hk_el := by
        change (List.ofFn fun d : Fin (m - 0) => Q_sub.edges.getD (0 + d.1) 0)[k.1]'k.2 = Q_sub.edges[k.1]'hk_el
        simp only [List.getElem_ofFn, Nat.zero_add]
        exact List.getD_eq_getElem Q_sub.edges 0 hk_el
      have hlt_ek : Q_sub.edges[k.1]'hk_el < rc.S_g.graph.m := (hQ_sub_path.2.2.2.2 ⟨k.1, hk_el⟩).1
      rw [hgetE1, hCoff_e_iff j _ hlt_ek, hQsub_emb_edge k.1 hk_el]
      obtain ⟨hqk, hqk_eq⟩ := hforce.2.1 (ba + k.1) (by omega)
      have hg : Q.edges[ba + k.1]'(by have := (hL_path Q hQL).2.2.1; omega) =
          (R_all a).edges[ba + k.1]'(by have := (hR_orth a).1.1.2.2.1; have := ha0_lt a; omega) := hqk_eq
      rw [hg]
      have hE' := hEu ⟨ba + k.1, by have := (hR_orth a).1.1.2.2.1; have := ha0_lt a; omega⟩
      simp only [Fin.getElem_fin] at hE'
      rw [hE']; omega
  · -- Second half: `P2 := (Wall.pathSlice Q_sub m (Q_sub.verts.length - 1)).reverse`!
    let S2 := Wall.pathSlice Q_sub m (Q_sub.verts.length - 1) (by omega) (by omega)
    let P2 := S2.reverse
    have hS2 := hslice_path m (Q_sub.verts.length - 1) (by omega) (by omega)
    have hP2 := Path.reverse_isPathIn hS2
    have hP2_f : P2.first = Q_sub.last := by
      rw [Path.reverse_first hS2.1]
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by simp [S2, Wall.pathSlice] : S2.verts.length - 1 < S2.verts.length),
          List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by omega : Q_sub.verts.length - 1 < Q_sub.verts.length)]
      simp only [Option.getD_some, S2, Wall.pathSlice, List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
      congr 1; omega
    have hP2_l : P2.last = Q_sub.verts[m]'hm_lt := by
      rw [Path.reverse_last hS2.1]
      unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by simp [S2, Wall.pathSlice] : 0 < S2.verts.length)]
      simp [S2, Wall.pathSlice]
    have hP2_inner : ∀ v ∈ P2.inner, v ∉ rc.S_g.sites := by
      intro v hv
      have hvS2 : v ∈ S2.inner := by
        unfold Path.inner at hv ⊢
        simp only [P2, Path.reverse] at hv
        rw [List.tail_reverse, List.dropLast_reverse, List.mem_reverse, list_dropLast_tail_eq] at hv
        exact hv
      exact hQ_sub_proper v (hslice_inner_sub m (Q_sub.verts.length - 1) (by omega) (by omega) v hvS2)
    refine ⟨⟨hP2, hP2_f.symm ▸ hQsub_last_site, hP2_l.symm ▸ hm_in_I0, hP2_inner⟩, fun j => ?_⟩
    let jFin : Fin s := ⟨c + 1 + j.1, by omega⟩
    obtain ⟨u0, u1, hu01, hu1lt, hVu, hEu⟩ := (hR_orth b).2 jFin
    have hu1_le : u1 ≤ a1_1b := hle_a1b j u1 hu1lt ((hVu ⟨u1, hu1lt⟩).mpr ⟨hu01, le_rfl⟩)
    have hbb_lt_u0 : bb < u0 := by
      by_contra hle; push Not at hle
      exact hbb_miss ⟨c + 1 + j.1, by omega⟩ u0 hle ((hVu ⟨u0, by omega⟩).mpr ⟨le_rfl, hu01⟩)
    have hP2_len : P2.verts.length = Q_sub.verts.length - 1 - m + 1 := by simp [P2, Path.reverse, S2, Wall.pathSlice]
    have hP2_elen : P2.edges.length = Q_sub.verts.length - 1 - m := by simp [P2, Path.reverse, S2, Wall.pathSlice]
    refine ⟨u0 - bb, u1 - bb, by omega, by rw [hP2_len, hQsub_len]; omega, ?_, ?_⟩
    · intro k
      have hk_len : k.1 < P2.verts.length := k.2
      have hget2 : P2.verts[k] = Q_sub.verts[Q_sub.verts.length - 1 - k.1]'(by omega) := by
        have hlenS2 : S2.verts.length = Q_sub.verts.length - 1 - m + 1 := by simp [S2, Wall.pathSlice]
        have hk_s2 : k.1 < S2.verts.reverse.length := by simpa [P2, Path.reverse] using k.2
        have h1 : P2.verts[k] = S2.verts[S2.verts.length - 1 - k.1]'(by simp [List.length_reverse] at hk_s2; omega) :=
          List.getElem_reverse (i := k.1) (h := hk_s2)
        have h2 := Wall.pathSlice_getElem (P := Q_sub) (lo := m) (hi := Q_sub.verts.length - 1)
          (by omega) (by omega) (S2.verts.length - 1 - k.1) (by rw [hlenS2]; omega)
        exact h1.trans (h2.trans (by congr 1; omega))
      rw [hget2, hCoff_v_iff j _ (hQ_sub_path.2.2.2.1 _ (List.getElem_mem _)), hQsub_emb_get _ (by omega)]
      have hq_idx : ba + (Q_sub.verts.length - 1 - k.1) = Q.verts.length - 1 - (bb + k.1) := by omega
      have hq_eq : Q.verts[ba + (Q_sub.verts.length - 1 - k.1)]'(by omega) =
          Q.verts[Q.verts.length - 1 - (bb + k.1)]'(by omega) := by congr 1
      rw [hq_eq]
      by_cases hlt_b : bb + k.1 < a0_c b
      · obtain ⟨_, hEq⟩ := hforce.2.2.1 (bb + k.1) (le_of_lt hlt_b)
        rw [hEq]
        have hV' := hVu ⟨bb + k.1, by have := ha0_lt b; omega⟩
        simp only [Fin.getElem_fin] at hV'
        rw [hV']; omega
      · have hgt_u1 : ¬ (u0 - bb ≤ k.1 ∧ k.1 ≤ u1 - bb) := by omega
        rw [iff_false_right hgt_u1]
        intro hmem
        rcases (hQ_ring_v_iff j ⟨Q.verts.length - 1 - (bb + k.1), by omega⟩).mp hmem with ⟨hqa, hma⟩ | ⟨hqb, _⟩
        · have hle := hle_a1a j _ (by have := ha0_lt a; omega) hma
          dsimp only at hle; omega
        · dsimp only at hqb; omega
    · intro k
      have hk_len : k.1 < P2.edges.length := k.2
      have hidx_el : Q_sub.edges.length - 1 - k.1 < Q_sub.edges.length := by rw [hQsub_elen]; omega
      have hgetE2 : P2.edges[k] = Q_sub.edges[Q_sub.edges.length - 1 - k.1]'hidx_el := by
        have hlenS2 : S2.edges.length = Q_sub.verts.length - 1 - m := by simp [S2, Wall.pathSlice]
        have hk_s2 : k.1 < S2.edges.reverse.length := by simpa [P2, Path.reverse] using k.2
        have h1 : P2.edges[k] = S2.edges[S2.edges.length - 1 - k.1]'(by simp [List.length_reverse] at hk_s2; omega) :=
          List.getElem_reverse (i := k.1) (h := hk_s2)
        have h2 : S2.edges[S2.edges.length - 1 - k.1]'(by simp [List.length_reverse] at hk_s2; omega) =
            Q_sub.edges.getD (m + (S2.edges.length - 1 - k.1)) 0 := by
          simp only [S2, Wall.pathSlice, List.getElem_ofFn]
        have heq_idx : m + (S2.edges.length - 1 - k.1) = Q_sub.edges.length - 1 - k.1 := by omega
        have h3 : Q_sub.edges.getD (m + (S2.edges.length - 1 - k.1)) 0 = Q_sub.edges[Q_sub.edges.length - 1 - k.1]'hidx_el := by
          rw [heq_idx]; exact List.getD_eq_getElem Q_sub.edges 0 hidx_el
        exact h1.trans (h2.trans h3)
      have hlt_ek : Q_sub.edges[Q_sub.edges.length - 1 - k.1]'hidx_el < rc.S_g.graph.m :=
        (hQ_sub_path.2.2.2.2 ⟨Q_sub.edges.length - 1 - k.1, hidx_el⟩).1
      rw [hgetE2, hCoff_e_iff j _ hlt_ek, hQsub_emb_edge _ hidx_el]
      have hq_idx : ba + (Q_sub.edges.length - 1 - k.1) = Q.edges.length - 1 - (bb + k.1) := by
        have := (hL_path Q hQL).2.2.1; omega
      have hq_eq : Q.edges[ba + (Q_sub.edges.length - 1 - k.1)]'(by have := (hL_path Q hQL).2.2.1; omega) =
          Q.edges[Q.edges.length - 1 - (bb + k.1)]'(by have := (hL_path Q hQL).2.2.1; omega) := by congr 1
      rw [hq_eq]
      by_cases hlt_b : bb + k.1 < a0_c b
      · obtain ⟨_, hEq⟩ := hforce.2.2.2.1 (bb + k.1) hlt_b
        rw [hEq]
        have hE' := hEu ⟨bb + k.1, by have := (hR_orth b).1.1.2.2.1; have := ha0_lt b; omega⟩
        simp only [Fin.getElem_fin] at hE'
        rw [hE']; omega
      · have hgt_u1 : ¬ (u0 - bb ≤ k.1 ∧ k.1 < u1 - bb) := by omega
        rw [iff_false_right hgt_u1]
        intro hmem
        -- Any edge of `C jFin` has both endpoints in `(C jFin).verts`!
        have hQp := hL_path Q hQL
        obtain ⟨helt, _, hJ⟩ := hQp.2.2.2.2 ⟨Q.edges.length - 1 - (bb + k.1), by have := hQp.2.2.1; omega⟩
        rw [List.getD_eq_getElem _ _ (by have := hQp.2.2.1; omega : Q.edges.length - 1 - (bb + k.1) < Q.verts.length),
            List.getD_eq_getElem _ _ (by have := hQp.2.2.1; omega : Q.edges.length - 1 - (bb + k.1) + 1 < Q.verts.length)] at hJ
        have hC_cyc := (hN.grounded jFin).1
        obtain ⟨ci, hci, hce⟩ := List.mem_iff_getElem.mp hmem
        change ci < (C jFin).edges.length at hci
        obtain ⟨hlt_c, hJc⟩ := hC_cyc.2.2.2.2.2 ⟨ci, hci⟩
        have hv1_in_C : Q.verts[Q.edges.length - 1 - (bb + k.1)]'(by have := hQp.2.2.1; omega) ∈ (C jFin).verts := by
          have he_fin : (⟨Q.edges[(⟨Q.edges.length - 1 - (bb + k.1), by have := hQp.2.2.1; omega⟩ : Fin Q.edges.length)], helt⟩ : Fin S.graph.m) =
              ⟨(C jFin).edges[(⟨ci, hci⟩ : Fin (C jFin).edges.length)], hlt_c⟩ := Fin.ext hce.symm
          have hJ' : Joins (S.graph.edge ⟨(C jFin).edges[(⟨ci, hci⟩ : Fin (C jFin).edges.length)], hlt_c⟩)
              (Q.verts[Q.edges.length - 1 - (bb + k.1)]'(by have := hQp.2.2.1; omega))
              (Q.verts[Q.edges.length - 1 - (bb + k.1) + 1]'(by have := hQp.2.2.1; omega)) := he_fin ▸ hJ
          have hcm1 : (C jFin).verts.getD ci 0 ∈ (C jFin).verts := by
            have := hC_cyc.2.1
            rw [List.getD_eq_getElem _ _ (by omega : ci < (C jFin).verts.length)]; exact List.getElem_mem _
          have hcm2 : (C jFin).verts.getD ((ci + 1) % (C jFin).verts.length) 0 ∈ (C jFin).verts := by
            rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hC_cyc.1)]; exact List.getElem_mem _
          rcases hJ' with ⟨h1, _⟩ | ⟨_, h2⟩
          · rcases hJc with ⟨hc1, _⟩ | ⟨hc1, _⟩
            · rw [← h1, hc1]; exact hcm1
            · rw [← h1, hc1]; exact hcm2
          · rcases hJc with ⟨_, hc2⟩ | ⟨_, hc2⟩
            · rw [← h2, hc2]; exact hcm2
            · rw [← h2, hc2]; exact hcm1
        have hqidx_lt : Q.edges.length - 1 - (bb + k.1) < Q.verts.length := by have := hQp.2.2.1; omega
        rcases (hQ_ring_v_iff j ⟨Q.edges.length - 1 - (bb + k.1), hqidx_lt⟩).mp hv1_in_C with ⟨hqa, hma⟩ | ⟨hqb, _⟩
        · have hle := hle_a1a j _ (by have := ha0_lt a; omega) hma
          change Q.edges.length - 1 - (bb + k.1) ≤ a1_1a at hle
          have := hQp.2.2.1; have := hQsub_len; have := hP2_elen; omega
        · change Q.verts.length - 1 - (Q.edges.length - 1 - (bb + k.1)) < a0_c b at hqb
          have := hQp.2.2.1; omega

/-! ## 5. Unconditional planar Lemma 10.6 strip extraction via `Wall.lemma_10_6_single` / `two` -/

/-- Match each surviving path of `st` (from `Wall.lemma_10_6_single`/ `two` +
`drawnIsolatedStrip_of_wall`) back to its strictly increasing index
`sel : Fin n → Fin P.paths.length` in the original oriented planar transaction `P`. -/
private theorem matchSurvivingStripPaths {S : Society}
    {Z : Finset ℕ} {n : ℕ} (hn : 2 ≤ n)
    {P : Transaction} {X Y : List ℕ}
    (hX_nd : X.Nodup) (hXY_disj : Disjoint {v | v ∈ X} {v | v ∈ Y})
    (hP_ne : ∀ i : Fin P.paths.length, P.paths[i].verts ≠ [])
    (hP_last : ∀ i : Fin P.paths.length, P.paths[i].last ∈ Y)
    (hP_Xsub : (List.ofFn fun i : Fin P.paths.length => P.paths[i].first).Sublist X)
    (st : DrawnIsolatedStrip S Z n hn)
    (hX'_sub : st.X'.Sublist X)
    (horig : ∀ i : Fin n, ∃ p₀ ∈ P.paths,
      (st.rails i).verts = p₀.verts ∨ (st.rails i).verts = p₀.verts.reverse) :
    ∃ sel : Fin n → Fin P.paths.length,
      StrictMono sel ∧
      (∀ i : Fin n, (st.rails i).verts = P.paths[sel i].verts ∧
        (st.rails i).first = P.paths[sel i].first ∧
        (st.rails i).last = P.paths[sel i].last) := by
  classical
  have hmatch : ∀ i : Fin n, ∃ j : Fin P.paths.length, (st.rails i).verts = P.paths[j].verts := by
    intro i
    obtain ⟨p₀, hp₀, hveq⟩ := horig i
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp₀
    have hfirst_in_X : (st.rails i).first ∈ X :=
      hX'_sub.subset (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rcases hveq with hv | hv
    · exact ⟨⟨j, hj⟩, hv⟩
    · exfalso
      have hne : (P.paths[j]'hj).verts ≠ [] := hP_ne ⟨j, hj⟩
      have hf : (st.rails i).first = (P.paths[j]'hj).last := by
        unfold Path.first Path.last; rw [hv, List.headD_eq_head?, List.head?_reverse, List.getLastD_eq_getLast?]
      exact Set.disjoint_left.mp hXY_disj hfirst_in_X (hf ▸ hP_last ⟨j, hj⟩)
  choose sel hsel_v using hmatch
  have hsel_ends : ∀ i : Fin n,
      (st.rails i).verts = P.paths[sel i].verts ∧
      (st.rails i).first = P.paths[sel i].first ∧
      (st.rails i).last = P.paths[sel i].last := fun i =>
    ⟨hsel_v i, by unfold Path.first; rw [hsel_v i], by unfold Path.last; rw [hsel_v i]⟩
  have hsub_st : (List.ofFn fun i : Fin n => (st.rails i).first).Sublist X :=
    st.hX'_sub.trans hX'_sub
  have hsel_mono : StrictMono sel := by
    intro a b hab
    have h1 : X.idxOf ((st.rails a).first) < X.idxOf ((st.rails b).first) := by
      have := Wall.sublist_idxOf_lt hsub_st hX_nd (i := a.1) (j := b.1) (by simp) (by simp) hab
      simpa using this
    rw [(hsel_ends a).2.1, (hsel_ends b).2.1] at h1
    by_contra hge
    have hle : sel b ≤ sel a := le_of_not_gt hge
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h2 : X.idxOf (P.paths[sel b].first) < X.idxOf (P.paths[sel a].first) := by
        have := Wall.sublist_idxOf_lt hP_Xsub hX_nd (i := (sel b).1) (j := (sel a).1) (by simp) (by simp) hlt
        simpa using this
      omega
    · have hEqF : P.paths[sel b].first = P.paths[sel a].first :=
        congrArg (fun j => P.paths[j].first) heq
      rw [hEqF] at h1; omega
  exact ⟨sel, hsel_mono, hsel_ends⟩

/-- Unconditional planar single-family Lemma 10.6 strip extraction (with guard avoidance), combining
`Wall.lemma_10_6_single` and `drawnIsolatedStrip_of_wall`. -/
public theorem wall_lemma_10_6_single_strip {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {p n : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n)
    {C : Fin (Wall.lemma106L p) → Cycle} (hN : T.IsNest hR C)
    {P : Transaction} {X Y : List ℕ}
    (hOT : Wall.IsOrthogonalPlanarTransaction T hR arcChoice (by simp [Wall.lemma106L]) hN P X Y)
    (horder : Wall.lemma106A p * n ≤ P.paths.length)
    (_hP_first : ∀ i : Fin P.paths.length, P.paths[i].first ∈ X)
    (hP_last : ∀ i : Fin P.paths.length, P.paths[i].last ∈ Y)
    (hP_Xsub : (List.ofFn fun i : Fin P.paths.length => P.paths[i].first).Sublist X)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (guards : List Path)
    (hguards_p : ∀ g ∈ guards,
      g.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      g.first ∈ S.sites ∧ g.last ∈ S.sites ∧ ∀ v ∈ g.inner, v ∉ S.sites)
    (hguards_disj : ∀ i j : Fin guards.length, i ≠ j →
      ∀ v ∈ guards[i].verts, v ∉ guards[j].verts)
    (hguards_miss_P : ∀ g ∈ guards, ∀ q ∈ P.paths,
      Disjoint {v | v ∈ g.verts} {v | v ∈ q.verts})
    (hguards_ends_out : ∀ g ∈ guards,
      g.first ∉ X ∧ g.first ∉ Y ∧ g.last ∉ X ∧ g.last ∉ Y) :
    let r_pen : Fin (Wall.lemma106L p) := ⟨p + 17, by simp [Wall.lemma106L]⟩
    ∃ (Z : Finset ℕ) (sel : Fin n → Fin P.paths.length) (st : DrawnIsolatedStrip S Z n hn),
      Z.card ≤ Wall.lemma106A p ∧
      (∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites ∧ z ∉ (C r_pen).verts ∧
        z ∉ (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts) ∧
      StrictMono sel ∧
      (∀ i : Fin n, (st.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
      (∀ i : Fin n, (st.rails i).verts = P.paths[sel i].verts ∧
        (st.rails i).first = P.paths[sel i].first ∧
        (st.rails i).last = P.paths[sel i].last) ∧
      st.X'.Sublist X ∧ st.Y'.Sublist Y ∧
      (∀ g ∈ guards, ∀ v ∈ g.verts, v ∉ st.V_st) := by
  intro r_pen
  have hnoKp' : ¬ (Wall.completeGraph p).HasMinor S.graph := completeGraph_eq_wall p ▸ hnoKp
  obtain ⟨Z, Q, XQ, YQ, hZcard, hZmiss, hQlen, hQorig, hXQ_sub, hYQ_sub, hQpl, hQiso, hQflat, hQguards⟩ :=
    Wall.lemma_10_6_single T hS hR hCyl arcChoice hp hn hN hOT horder hnoKp'
      guards hguards_p hguards_disj hguards_miss_P hguards_ends_out
  let Z' : Finset ℕ := Z.filter (· < S.graph.n)
  have hZ'_sub : Z' ⊆ Z := Finset.filter_subset _ _
  have hdel_eq : Wall.deleteVertsSociety S Z' = Wall.deleteVertsSociety S Z := by
    unfold Wall.deleteVertsSociety
    have hE : deleteVertsGraph S.graph Z' = deleteVertsGraph S.graph Z := by
      unfold deleteVertsGraph; congr 1
      apply List.filter_congr; intro e he; have hlt := hS.1 e he; simp [Z', hlt.1, hlt.2]
    rw [hE]
  rw [← hdel_eq] at hQpl hQiso hQflat hQguards
  obtain ⟨st, hst_p, hst_v, hX'_sub, hY'_sub, hV_sub_strip⟩ :=
    drawnIsolatedStrip_of_wall hS Z'
      (fun z hz => ⟨(Finset.mem_filter.mp hz).2, (hZmiss z (hZ'_sub hz)).1⟩)
      hn hQlen hQpl hQiso hQflat
  have hX_nd : X.Nodup := Wall.isSegmentList_nodup hS.2.1 hOT.1.2.2.1
  have horig_st : ∀ i : Fin n, ∃ p₀ ∈ P.paths,
      (st.rails i).verts = p₀.verts ∨ (st.rails i).verts = p₀.verts.reverse := by
    intro i
    have hiQ : i.1 < Q.paths.length := by omega
    obtain ⟨p₀, hp₀, hv0⟩ := hQorig _ (List.getElem_mem hiQ)
    refine ⟨p₀, hp₀, ?_⟩
    rcases hst_v i with h1 | h1 <;> rcases hv0 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (congrArg List.reverse h2))
    · exact Or.inl (h1.trans ((congrArg List.reverse h2).trans (List.reverse_reverse _)))
  obtain ⟨sel, hsel_mono, hsel_ends⟩ := matchSurvivingStripPaths hn hX_nd hOT.1.2.2.2.2.1
    (fun i => (hOT.1.1.1 _ (List.getElem_mem i.2)).1.1) hP_last hP_Xsub
    st (hX'_sub.trans hXQ_sub) horig_st
  exact ⟨Z', sel, st, le_trans (Finset.card_le_card hZ'_sub) hZcard,
    fun z hz => ⟨(Finset.mem_filter.mp hz).2, hZmiss z (hZ'_sub hz)⟩,
    hsel_mono, hst_p, hsel_ends, hX'_sub.trans hXQ_sub, hY'_sub.trans hYQ_sub,
    fun g hg v hv hvst => hQguards g hg v hv (hV_sub_strip hvst)⟩

/-- Unconditional planar two-family Lemma 10.6 strip extraction, combining `Wall.lemma_10_6_two`
and `drawnIsolatedStrip_of_wall`. -/
public theorem wall_lemma_10_6_two_strip {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {p n : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n)
    {C : Fin (Wall.lemma106L p) → Cycle} (hN : T.IsNest hR C)
    {P₁ P₂ : Transaction} {X₁ Y₁ X₂ Y₂ : List ℕ}
    (hOT₁ : Wall.IsOrthogonalPlanarTransaction T hR arcChoice (by simp [Wall.lemma106L]) hN P₁ X₁ Y₁)
    (hOT₂ : Wall.IsOrthogonalPlanarTransaction T hR arcChoice (by simp [Wall.lemma106L]) hN P₂ X₂ Y₂)
    (horder₁ : Wall.lemma106A p * n ≤ P₁.paths.length)
    (horder₂ : Wall.lemma106A p * n ≤ P₂.paths.length)
    (_hP₁_first : ∀ i : Fin P₁.paths.length, P₁.paths[i].first ∈ X₁)
    (hP₁_last : ∀ i : Fin P₁.paths.length, P₁.paths[i].last ∈ Y₁)
    (hP₁_Xsub : (List.ofFn fun i : Fin P₁.paths.length => P₁.paths[i].first).Sublist X₁)
    (_hP₂_first : ∀ i : Fin P₂.paths.length, P₂.paths[i].first ∈ X₂)
    (hP₂_last : ∀ i : Fin P₂.paths.length, P₂.paths[i].last ∈ Y₂)
    (hP₂_Xsub : (List.ofFn fun i : Fin P₂.paths.length => P₂.paths[i].first).Sublist X₂)
    (hP_disj : ∀ q₁ ∈ P₁.paths, ∀ q₂ ∈ P₂.paths, Disjoint {v | v ∈ q₁.verts} {v | v ∈ q₂.verts})
    (hbanks_disj : Disjoint {v | v ∈ X₁ ∨ v ∈ Y₁} {v | v ∈ X₂ ∨ v ∈ Y₂})
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r_pen : Fin (Wall.lemma106L p) := ⟨p + 17, by simp [Wall.lemma106L]⟩
    ∃ (Z : Finset ℕ) (sel₁ : Fin n → Fin P₁.paths.length) (sel₂ : Fin n → Fin P₂.paths.length)
      (st₁ : DrawnIsolatedStrip S Z n hn) (st₂ : DrawnIsolatedStrip S Z n hn),
      Z.card ≤ Wall.lemma106A p ∧
      (∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites ∧ z ∉ (C r_pen).verts ∧
        z ∉ (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r_pen) (hN.avoids_center r_pen))).verts) ∧
      StrictMono sel₁ ∧ StrictMono sel₂ ∧
      (∀ i : Fin n, (st₁.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
      (∀ i : Fin n, (st₂.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
      (∀ i : Fin n, (st₁.rails i).verts = P₁.paths[sel₁ i].verts ∧
        (st₁.rails i).first = P₁.paths[sel₁ i].first ∧
        (st₁.rails i).last = P₁.paths[sel₁ i].last) ∧
      (∀ i : Fin n, (st₂.rails i).verts = P₂.paths[sel₂ i].verts ∧
        (st₂.rails i).first = P₂.paths[sel₂ i].first ∧
        (st₂.rails i).last = P₂.paths[sel₂ i].last) ∧
      st₁.X'.Sublist X₁ ∧ st₁.Y'.Sublist Y₁ ∧
      st₂.X'.Sublist X₂ ∧ st₂.Y'.Sublist Y₂ ∧
      Disjoint st₁.V_st st₂.V_st ∧ Disjoint st₁.E_st st₂.E_st := by
  intro r_pen
  have hnoKp' : ¬ (Wall.completeGraph p).HasMinor S.graph := completeGraph_eq_wall p ▸ hnoKp
  obtain ⟨Z, Q₁, XQ₁, YQ₁, Q₂, XQ₂, YQ₂, hZcard, hZmiss, hQ1len, hQ2len, hQ1orig, hQ2orig,
    hXQ1_sub, hYQ1_sub, hXQ2_sub, hYQ2_sub, hQ1pl, hQ1iso, hQ1flat, hQ2pl, hQ2iso, hQ2flat, hdisj_V⟩ :=
    Wall.lemma_10_6_two T hS hR hCyl arcChoice hp hn hN hOT₁ hOT₂ horder₁ horder₂ hP_disj hbanks_disj hnoKp'
  let Z' : Finset ℕ := Z.filter (· < S.graph.n)
  have hZ'_sub : Z' ⊆ Z := Finset.filter_subset _ _
  have hdel_eq : Wall.deleteVertsSociety S Z' = Wall.deleteVertsSociety S Z := by
    unfold Wall.deleteVertsSociety
    have hE : deleteVertsGraph S.graph Z' = deleteVertsGraph S.graph Z := by
      unfold deleteVertsGraph; congr 1
      apply List.filter_congr; intro e he; have hlt := hS.1 e he; simp [Z', hlt.1, hlt.2]
    rw [hE]
  rw [← hdel_eq] at hQ1pl hQ1iso hQ1flat hQ2pl hQ2iso hQ2flat hdisj_V
  obtain ⟨st₁, hst1_p, hst1_v, hX1'_sub, hY1'_sub, hV1_sub⟩ :=
    drawnIsolatedStrip_of_wall hS Z'
      (fun z hz => ⟨(Finset.mem_filter.mp hz).2, (hZmiss z (hZ'_sub hz)).1⟩)
      hn hQ1len hQ1pl hQ1iso hQ1flat
  obtain ⟨st₂, hst2_p, hst2_v, hX2'_sub, hY2'_sub, hV2_sub⟩ :=
    drawnIsolatedStrip_of_wall hS Z'
      (fun z hz => ⟨(Finset.mem_filter.mp hz).2, (hZmiss z (hZ'_sub hz)).1⟩)
      hn hQ2len hQ2pl hQ2iso hQ2flat
  have horig1 : ∀ i : Fin n, ∃ p₀ ∈ P₁.paths,
      (st₁.rails i).verts = p₀.verts ∨ (st₁.rails i).verts = p₀.verts.reverse := by
    intro i; have hiQ : i.1 < Q₁.paths.length := by omega
    obtain ⟨p₀, hp₀, hv0⟩ := hQ1orig _ (List.getElem_mem hiQ)
    refine ⟨p₀, hp₀, ?_⟩
    rcases hst1_v i with h1 | h1 <;> rcases hv0 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (congrArg List.reverse h2))
    · exact Or.inl (h1.trans ((congrArg List.reverse h2).trans (List.reverse_reverse _)))
  have horig2 : ∀ i : Fin n, ∃ p₀ ∈ P₂.paths,
      (st₂.rails i).verts = p₀.verts ∨ (st₂.rails i).verts = p₀.verts.reverse := by
    intro i; have hiQ : i.1 < Q₂.paths.length := by omega
    obtain ⟨p₀, hp₀, hv0⟩ := hQ2orig _ (List.getElem_mem hiQ)
    refine ⟨p₀, hp₀, ?_⟩
    rcases hst2_v i with h1 | h1 <;> rcases hv0 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (congrArg List.reverse h2))
    · exact Or.inl (h1.trans ((congrArg List.reverse h2).trans (List.reverse_reverse _)))
  obtain ⟨sel₁, hsel1_mono, hsel1_ends⟩ := matchSurvivingStripPaths hn
    (Wall.isSegmentList_nodup hS.2.1 hOT₁.1.2.2.1) hOT₁.1.2.2.2.2.1
    (fun i => (hOT₁.1.1.1 _ (List.getElem_mem i.2)).1.1) hP₁_last hP₁_Xsub
    st₁ (hX1'_sub.trans hXQ1_sub) horig1
  obtain ⟨sel₂, hsel2_mono, hsel2_ends⟩ := matchSurvivingStripPaths hn
    (Wall.isSegmentList_nodup hS.2.1 hOT₂.1.2.2.1) hOT₂.1.2.2.2.2.1
    (fun i => (hOT₂.1.1.1 _ (List.getElem_mem i.2)).1.1) hP₂_last hP₂_Xsub
    st₂ (hX2'_sub.trans hXQ2_sub) horig2
  have hV_disj : Disjoint st₁.V_st st₂.V_st := hdisj_V.mono hV1_sub hV2_sub
  have hE_disj : Disjoint st₁.E_st st₂.E_st := by
    rw [Set.disjoint_left]
    intro e he1 he2
    obtain ⟨hlt1, h1, _⟩ := st₁.hE_ends e he1
    obtain ⟨hlt2, h2, _⟩ := st₂.hE_ends e he2
    exact Set.disjoint_left.mp hV_disj h1 h2
  exact ⟨Z', sel₁, sel₂, st₁, st₂, le_trans (Finset.card_le_card hZ'_sub) hZcard,
    fun z hz => ⟨(Finset.mem_filter.mp hz).2, hZmiss z (hZ'_sub hz)⟩,
    hsel1_mono, hsel2_mono, hst1_p, hst2_p, hsel1_ends, hsel2_ends,
    hX1'_sub.trans hXQ1_sub, hY1'_sub.trans hYQ1_sub,
    hX2'_sub.trans hXQ2_sub, hY2'_sub.trans hYQ2_sub, hV_disj, hE_disj⟩

end MinorDecomp
