module

public import MinorDecomp.Nest.Lemma103
public import MinorDecomp.Nest.InnerCrop
import MinorDecomp.Nest.PathOps
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Splitting a Radial path into a Leg (Lemma 10.7 & Lemma 10.8)

Provides the leg split shared by planar, crosscap, handle (Lemma 10.7), and disk-split witness
lifting (Lemma 10.8, `DiskSplitChildWitness`). `orthogonal_leg_split_props`: for an orthogonal
parent radial path `P` split at `p_join` on `C r_mid` (`r_in < r_mid < r_out`), the outer leg
`P_leg = P.subpath 0 p_join` misses `closedInnerSubgraph` at `r_in`, meets `S.sites` only at
`P.first`, and agrees with `P` on `outerSubgraph` at `r_out`, while `P[p_join .. end]` misses
`outerSubgraph` at `r_out`.
-/

namespace MinorDecomp

public section

/-- Given an orthogonal radial path `P` in `(S, R, T, C)` and three cycles `r_in < r_mid < r_out`,
if `P.verts[p_join] ∈ (C r_mid).verts`, then `P_leg := P.subpath 0 p_join` avoids the closed inner
graph of `r_in`, meets `S.sites` only at `P.first`, and matches `P` on `O(C_{r_out})`, while the
suffix of `P` from `p_join` onward avoids `O(C_{r_out})`. -/
theorem orthogonal_leg_split_props {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Path}
    (hP : T.IsOrthogonal arcChoice hs
      (fun r => T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) C P)
    {r_in r_mid r_out : Fin s} (h1 : r_in < r_mid) (h2 : r_mid < r_out)
    {p_join : ℕ} (hp_lt : p_join < P.verts.length)
    (hp_mid : P.verts[p_join]'hp_lt ∈ (C r_mid).verts) :
    let Γ_in := T.fullTrace hR (hN.grounded r_in) (hN.avoids_center r_in)
    let Γ_out := T.fullTrace hR (hN.grounded r_out) (hN.avoids_center r_out)
    let P_leg := P.subpath 0 p_join
    P_leg.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    P_leg.first = P.first ∧
    P_leg.last = P.verts[p_join]'hp_lt ∧
    (∀ v ∈ P_leg.verts, v ∈ S.sites → v = P.first) ∧
    Disjoint {v | v ∈ P_leg.verts} (T.closedInnerSubgraph arcChoice Γ_in (C r_in)).verts ∧
    Disjoint {e | e ∈ P_leg.edges} (T.closedInnerSubgraph arcChoice Γ_in (C r_in)).edges ∧
    (∀ k, p_join ≤ k → ∀ (hlt : k < P.verts.length),
      P.verts[k]'hlt ∉ (T.outerSubgraph arcChoice Γ_out).verts) ∧
    (∀ k, p_join ≤ k → ∀ (hlt : k < P.edges.length),
      P.edges[k]'hlt ∉ (T.outerSubgraph arcChoice Γ_out).edges) ∧
    P_leg.toSubgraph.AgreesOn P.toSubgraph (T.outerSubgraph arcChoice Γ_out) := by
  intro Γ_in Γ_out P_leg
  have hEL := hP.1.1.2.2.1
  have hPleg_path : P_leg.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.subpath_isPathIn hP.1.1 (Nat.zero_le p_join) hp_lt
  have hPleg_first : P_leg.first = P.first := by
    rw [Path.subpath_first (Nat.zero_le p_join) hp_lt]
    unfold Path.first
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  have hPleg_last : P_leg.last = P.verts[p_join]'hp_lt :=
    Path.subpath_last (Nat.zero_le p_join) hp_lt
  have hPleg_sites : ∀ v ∈ P_leg.verts, v ∈ S.sites → v = P.first := by
    intro v hv hvs
    obtain ⟨q, _, hq_le, hq_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le p_join) hp_lt v).mp hv
    by_cases hq0 : q = 0
    · subst hq0; unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hq_lt]; rfl
    · have hq_last : q < P.verts.length - 1 := by
        by_contra hge
        have hq_eq : q = P.verts.length - 1 := by omega
        have hlast_eq : P.verts[q]'hq_lt = P.last := by
          unfold Path.last
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          simp only [Option.getD_some, hq_eq]
        have hlast_in := (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ r_in from Nat.zero_le _)).1 hP.1.2.2.1
        obtain ⟨_, _, _, a1_m, _, hlt_im, _, _, _, hVm, hprefV, _⟩ :=
          T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN hP h1
        have hp_le_m : p_join ≤ a1_m := ((hVm ⟨p_join, hp_lt⟩).mp hp_mid).2
        exact (hprefV q (by omega)).2 (hlast_eq ▸ hlast_in)
      have hin : P.verts[q]'hq_lt ∈ P.inner := by
        have hlen : P.verts.tail.dropLast.length = P.verts.length - 2 := by
          simp [List.length_dropLast, List.length_tail]; omega
        have hget : P.verts.tail.dropLast[q - 1]'(by omega) = P.verts[q]'hq_lt := by
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
        exact hget ▸ List.getElem_mem (l := P.verts.tail.dropLast) (by omega)
      exact (hP.1.2.2.2 _ hin hvs).elim
  -- Prefix `P_leg` avoids `closedInnerSubgraph` at `r_in`:
  obtain ⟨a0_i, _, _, a1_m, _, hlt_im, _, _, hVi, hVm, hprefV, hprefE⟩ :=
    T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN hP h1
  have hp_le_a1m : p_join ≤ a1_m := ((hVm ⟨p_join, hp_lt⟩).mp hp_mid).2
  have hdisj_in_V : Disjoint {v | v ∈ P_leg.verts} (T.closedInnerSubgraph arcChoice Γ_in (C r_in)).verts := by
    rw [Set.disjoint_left]
    intro v hv hc
    obtain ⟨q, _, hq_le, hq_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le p_join) hp_lt v).mp hv
    rcases hc with hin | hCi
    · exact (hprefV q (by omega)).2 hin
    · have := ((hVi ⟨q, hq_lt⟩).mp hCi).1; dsimp only at this; omega
  have hdisj_in_E : Disjoint {e | e ∈ P_leg.edges} (T.closedInnerSubgraph arcChoice Γ_in (C r_in)).edges := by
    rw [Set.disjoint_left]
    intro e he hc
    obtain ⟨q, _, hq_lt, hq_el, rfl⟩ := (Path.mem_subpath_edges_iff (Nat.zero_le p_join) (by omega) e).mp he
    have heO : P.edges[q]'hq_el ∈ (T.outerSubgraph arcChoice Γ_in).edges := hprefE q (by omega)
    have hΓin_cyc := T.fullTrace_isCycle hR (hN.grounded r_in) (hN.avoids_center r_in)
    have hpart_e := (T.inner_outer_partition hR hCyl arcChoice hΓin_cyc (hN.separates r_in)).2.2.2.2.1
    rcases hc with hin | hCi
    · exact Set.disjoint_left.mp hpart_e hin heO
    · -- `P.edges[q] ∈ (C r_in).edges` forces `a0_i ≤ q`, contradicting `q < p_join ≤ a1_m < a0_i`:
      obtain ⟨b0, b1, hb_le, hb_lt, hbV, hbE⟩ := hP.2 r_in
      have hb0_eq : b0 = a0_i := by
        have h1' := (hVi ⟨b0, by omega⟩).mp ((hbV ⟨b0, by omega⟩).mpr ⟨le_refl _, hb_le⟩)
        have h2' := (hbV ⟨a0_i, by omega⟩).mp ((hVi ⟨a0_i, by omega⟩).mpr ⟨le_refl _, by omega⟩)
        dsimp only at h1' h2'; omega
      have hq_ge := ((hbE ⟨q, hq_el⟩).mp hCi).1
      dsimp only at hq_ge; omega
  -- Suffix `P[p_join .. end]` avoids `outerSubgraph` at `r_out`:
  have hlast_mid : P.last ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_mid) (hN.avoids_center r_mid))).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ r_mid from Nat.zero_le _)).1 hP.1.2.2.1
  rcases T.orthogonal_ray_decomp hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded r_mid) (hN.avoids_center r_mid)) (hN.separates r_mid)
      (T.trackNodes_fullTrace_subset hR (hN.grounded r_mid) (hN.avoids_center r_mid))
      hP.1.1 hP.1.2.1 hlast_mid (hP.2 r_mid) with
    ⟨a0_m, a1_m', ha01_m, ha1lt_m, hVm', hEm', _, _, _, hsuffV, hsuffE, _, _, _⟩
  have hp_ge_a0m : a0_m ≤ p_join := ((hVm' ⟨p_join, hp_lt⟩).mp hp_mid).1
  have hpart1_mo := T.lemma_10_3_part1 hR hCyl arcChoice hN h2
  have hsuff_not_out_V : ∀ k (hk : p_join ≤ k) (hlt : k < P.verts.length),
      P.verts[k]'hlt ∉ (T.outerSubgraph arcChoice Γ_out).verts := by
    intro k hk hlt hko
    have hcl : P.verts[k]'hlt ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r_mid) (hN.avoids_center r_mid)) (C r_mid)).verts := by
      by_cases hle : k ≤ a1_m'
      · exact Or.inr ((hVm' ⟨k, hlt⟩).mpr ⟨by dsimp only; omega, hle⟩)
      · exact Or.inl (hsuffV k hlt (by omega))
    exact Set.disjoint_left.mp hpart1_mo.1 hcl (Or.inl hko)
  have hsuff_not_out_E : ∀ k (hk : p_join ≤ k) (hlt : k < P.edges.length),
      P.edges[k]'hlt ∉ (T.outerSubgraph arcChoice Γ_out).edges := by
    intro k hk hlt hko
    have hcl : P.edges[k]'hlt ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r_mid) (hN.avoids_center r_mid)) (C r_mid)).edges := by
      by_cases hlt' : k < a1_m'
      · exact Or.inr ((hEm' ⟨k, hlt⟩).mpr ⟨by dsimp only; omega, hlt'⟩)
      · exact Or.inl (hsuffE k hlt (by omega))
    exact Set.disjoint_left.mp hpart1_mo.2 hcl (Or.inl hko)
  have hagree : P_leg.toSubgraph.AgreesOn P.toSubgraph (T.outerSubgraph arcChoice Γ_out) := by
    constructor
    · ext v
      simp only [Set.mem_inter_iff, Path.toSubgraph, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hv_leg, hvO⟩
        obtain ⟨q, _, _, hq_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le p_join) hp_lt v).mp hv_leg
        exact ⟨List.getElem_mem hq_lt, hvO⟩
      · rintro ⟨hv_P, hvO⟩
        obtain ⟨q, hq_lt, rfl⟩ := List.mem_iff_getElem.mp hv_P
        have hq_le : q ≤ p_join := by
          by_contra hgt; exact hsuff_not_out_V q (by omega) hq_lt hvO
        exact ⟨(Path.mem_subpath_verts_iff (Nat.zero_le p_join) hp_lt _).mpr ⟨q, Nat.zero_le _, hq_le, hq_lt, rfl⟩, hvO⟩
    · ext e
      simp only [Set.mem_inter_iff, Path.toSubgraph, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨he_leg, heO⟩
        exact ⟨subpath_edges_sub_aux (Nat.zero_le p_join) (by omega) he_leg, heO⟩
      · rintro ⟨he_P, heO⟩
        obtain ⟨q, hq_lt, rfl⟩ := List.mem_iff_getElem.mp he_P
        have hq_lt_p : q < p_join := by
          by_contra hge; exact hsuff_not_out_E q (by omega) hq_lt heO
        exact ⟨(Path.mem_subpath_edges_iff (Nat.zero_le p_join) (by omega) _).mpr ⟨q, Nat.zero_le _, hq_lt_p, hq_lt, rfl⟩, heO⟩
  exact ⟨hPleg_path, hPleg_first, hPleg_last, hPleg_sites, hdisj_in_V, hdisj_in_E,
    hsuff_not_out_V, hsuff_not_out_E, hagree⟩
where
  subpath_edges_sub_aux {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ P.edges.length)
      {e : ℕ} (he : e ∈ (P.subpath lo hi).edges) : e ∈ P.edges := by
    obtain ⟨q, _, _, hq, rfl⟩ := (Path.mem_subpath_edges_iff hlo hhi e).mp he
    exact List.getElem_mem hq

end

end MinorDecomp
