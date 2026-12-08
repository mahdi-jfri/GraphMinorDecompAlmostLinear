module

public import MinorDecomp.Nest.PathOps
import MinorDecomp.Nest.KTW46Grid
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# `[KTW, Lemma 4.6]` / Claim 10.B: Rotate specified ends

This file formalizes and proves the paragraph **"Rotate specified ends"** (`\label{par:rotate-ends}`,
Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026), which cites Kawarabayashi, Thomas, and
Wollan, *Quickly Excluding a Non-Planar Graph* (`arXiv:2010.12397v2`, **Lemma 4.6**, pp. 24–25):

> Let `k` be a positive integer denoting the number of paths to be moved. In a cylinder with at
> least `4k + 2` cycles and `4k` orthogonal radial paths, suppose a linkage of `k` `Ω`-paths agrees
> outside the first cycle with selected radial paths. Given any `2k` distinct radial ends in cyclic
> order, there is a linkage realizing the same cyclically indexed pairing at those ends, agreeing
> with its selected radial paths outside the `(4k + 2)`nd cycle.

## Proof structure (following `[KTW]` pp. 24–25, with two minor fixes)
1. Reorder the `m ≥ 4k` orthogonal radial paths in cyclic order along `S.sites` starting at the
   first prescribed end `newSel 0 = 0` (`cyclicSort_distinct`).
2. Assemble `D : KTW46GridData` on the `4k` working cycles `C_2, …, C_{4k+1}` (omitting `C_1`,
   which `[KTW]` p. 24 included in `H'` though it is unused in the Menger argument and could
   intersect the inner cores of `Q`; and aligning the bottom-half cycle cut on `C_{2k+1}` with
   `oldSel 0` while cutting only the smaller-arc vertical segments between `C_{2k+1}` and `C_{2k+2}`).
3. Obtain the ordered `2k`-linkage `L` from `xNew` to `yOld` in `D.E_cut` via
   `KTW46GridData.exists_ordered_linkage` (`KTW46Grid.lean`: Menger + discrete grid no-crossing).
4. Trim each `Q q` at `Y` using `pendant_prefix_forced`, splice `L (pairA q)`, `Q_mid q`, and
   `(L (pairB q)).reverse` into `Q' q`, and verify coterminality with `newSel` at `C_{4k+2}` via
   `KTW46GridData.stub_forced`.
-/

namespace MinorDecomp

namespace TracedMap

private theorem ktw_lemma_4_6_core {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {k : ℕ} (hk : 1 ≤ k) (hs : 4 * k + 2 ≤ s)
    {m : ℕ} (hm : 4 * k ≤ m) (P : Fin m → Path)
    (hP_orth : ∀ c : Fin m, T.IsOrthogonal arcChoice (by omega)
      (fun r => T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    (hP_cyc : CyclicSublist (List.ofFn (fun c => (P c).first)) S.sites)
    (oldSel newSel : Fin (2 * k) → Fin m)
    (hnew0 : newSel ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hnew_mono : ∀ i j : Fin (2 * k), i < j → newSel i < newSel j)
    (hold_mono : let d := (oldSel ⟨0, by omega⟩).1
      ∀ i j : Fin (2 * k), i < j →
        ((oldSel i).1 + m - d) % m < ((oldSel j).1 + m - d) % m)
    (Q : Fin k → Path) (pairA pairB : Fin k → Fin (2 * k))
    (hpair_ne : ∀ q : Fin k, pairA q ≠ pairB q)
    (hQ_path : ∀ q : Fin k,
      (Q q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ (Q q).inner, v ∉ S.sites)
    (hQ_disj : ∀ q₁ q₂ : Fin k, q₁ ≠ q₂ →
      Disjoint {v | v ∈ (Q q₁).verts} {v | v ∈ (Q q₂).verts})
    (hQ_ends : ∀ q : Fin k,
      (Q q).first = (P (oldSel (pairA q))).first ∧ (Q q).last = (P (oldSel (pairB q))).first)
    (hQ_cot : IsCoterminal (List.ofFn Q) (List.ofFn fun i : Fin (2 * k) => P (oldSel i))
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, by omega⟩) (hN.avoids_center ⟨0, by omega⟩)))) :
    ∃ Q' : Fin k → Path,
      (∀ q : Fin k,
        (Q' q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
        ∀ v ∈ (Q' q).inner, v ∉ S.sites) ∧
      (∀ q₁ q₂ : Fin k, q₁ ≠ q₂ →
        Disjoint {v | v ∈ (Q' q₁).verts} {v | v ∈ (Q' q₂).verts}) ∧
      (∀ q : Fin k,
        (Q' q).first = (P (newSel (pairA q))).first ∧ (Q' q).last = (P (newSel (pairB q))).first) ∧
      IsCoterminal (List.ofFn Q') (List.ofFn fun i : Fin (2 * k) => P (newSel i))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨4 * k + 1, by omega⟩) (hN.avoids_center ⟨4 * k + 1, by omega⟩))) := by
  classical
  have hs_pos : 0 < s := by omega
  have hm_pos : 0 < m := by omega
  have hk2 : 0 < 2 * k := by omega
  have h4k : 0 < 4 * k := by omega
  have hnew_inj : Function.Injective newSel := fun i j heq => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (hnew_mono i j hlt))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hnew_mono j i hgt))
  have hold_inj : Function.Injective oldSel := fun i j heq => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := hold_mono i j hlt; rw [heq] at this; exact absurd this (lt_irrefl _)
    · rfl
    · have := hold_mono j i hgt; rw [heq] at this; exact absurd this (lt_irrefl _)
  -- Step 1: Assemble `D : KTW46GridData` on the `4k` working cycles `C_2 .. C_{4k+1}`.
  let rowIdx : Fin (4 * k) → Fin s := fun r => ⟨r.1 + 1, by omega⟩
  let C' : Fin (4 * k) → Cycle := fun r =>
    T.orientedCycle hR (hN.grounded (rowIdx r)) (hN.avoids_center (rowIdx r))
  have hC'_mem_V : ∀ (r : Fin (4 * k)) (v : ℕ), v ∈ (C' r).verts ↔ v ∈ (C (rowIdx r)).verts := fun r v => by
    dsimp only [C']; rw [T.orientedCycle_verts]
    exact T.mem_orientedVerts_iff hR (hN.grounded (rowIdx r)) (hN.avoids_center (rowIdx r)) v
  have hC'_mem_E : ∀ (r : Fin (4 * k)) (e : ℕ), e ∈ (C' r).edges ↔ e ∈ (C (rowIdx r)).edges := fun r e =>
    T.mem_orientedCycle_edges_iff hR (hN.grounded (rowIdx r)) (hN.avoids_center (rowIdx r)) e
  have hring_data : ∀ r : Fin (4 * k),
      ∃ (rot : ℕ) (lo hi : Fin m → ℕ),
        lo ⟨0, hm_pos⟩ = 0 ∧
        (∀ c : Fin m, lo c ≤ hi c ∧ hi c < (C' r).verts.length) ∧
        (∀ c₁ c₂ : Fin m, c₁ < c₂ → hi c₁ < lo c₂) ∧
        (∀ c : Fin m, ∀ v : ℕ, (v ∈ (P c).verts ∧ v ∈ (C (rowIdx r)).verts) ↔
          ∃ q, lo c ≤ q ∧ q ≤ hi c ∧ ∃ hq : q < ((C' r).verts.rotate rot).length,
            ((C' r).verts.rotate rot)[q]'hq = v) := fun r =>
    (T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs_pos hN hm_pos P hP_orth hP_disj hP_cyc (rowIdx r)).1
  choose rot lo hi hlo0 hlo_hi hhi_lt_lo hcontact_iff using hring_data
  have hrad_ring : ∀ (r : Fin (4 * k)) (c : Fin m),
      ∃ a₀ a₁ : ℕ, a₀ ≤ a₁ ∧ a₁ < (P c).verts.length ∧
        (∀ q : Fin (P c).verts.length, (P c).verts[q] ∈ (C (rowIdx r)).verts ↔ a₀ ≤ q.1 ∧ q.1 ≤ a₁) ∧
        (∀ q : Fin (P c).edges.length, (P c).edges[q] ∈ (C (rowIdx r)).edges ↔ a₀ ≤ q.1 ∧ q.1 < a₁) := fun r c =>
    (hP_orth c).2 (rowIdx r)
  choose a₀ a₁ ha01 ha1lt haV haE using hrad_ring
  have hrad_0 : ∀ c : Fin m,
      ∃ a₀_0 a₁_0 : ℕ, a₀_0 ≤ a₁_0 ∧ a₁_0 < (P c).verts.length ∧
        (∀ q : Fin (P c).verts.length, (P c).verts[q] ∈ (C ⟨0, hs_pos⟩).verts ↔ a₀_0 ≤ q.1 ∧ q.1 ≤ a₁_0) := fun c => by
    obtain ⟨x, y, h1, h2, h3, _⟩ := (hP_orth c).2 ⟨0, hs_pos⟩; exact ⟨x, y, h1, h2, h3⟩
  choose a₀_0 a₁_0 ha01_0 ha1lt_0 haV_0 using hrad_0
  have hrad_ord : ∀ (r₁ r₂ : Fin (4 * k)), r₁ < r₂ → ∀ c : Fin m, a₁ r₂ c < a₀ r₁ c := by
    intro r₁ r₂ hr12 c
    rcases T.lemma_10_3_part2_prefix hR hCyl arcChoice hs_pos hN (hP_orth c)
        (show rowIdx r₁ < rowIdx r₂ from Fin.mk_lt_mk.mpr (by omega)) with
      ⟨b0i, b1i, b0j, b1j, hb01j, hb_lt, hb01i, hb1lti, hVi, hVj, _, _⟩
    have h1 : a₀ r₁ c = b0i := by
      have ha_le := ((haV r₁ c ⟨b0i, by omega⟩).mp ((hVi ⟨b0i, by omega⟩).mpr ⟨le_refl _, hb01i⟩)).1
      have hb_le := ((hVi ⟨a₀ r₁ c, by have := ha01 r₁ c; have := ha1lt r₁ c; omega⟩).mp
        ((haV r₁ c ⟨a₀ r₁ c, by have := ha01 r₁ c; have := ha1lt r₁ c; omega⟩).mpr ⟨le_refl _, ha01 r₁ c⟩)).1
      dsimp only at ha_le hb_le; omega
    have h2 : a₁ r₂ c = b1j := by
      have hb_le := ((haV r₂ c ⟨b1j, by omega⟩).mp ((hVj ⟨b1j, by omega⟩).mpr ⟨hb01j, le_refl _⟩)).2
      have ha_le := ((hVj ⟨a₁ r₂ c, ha1lt r₂ c⟩).mp
        ((haV r₂ c ⟨a₁ r₂ c, ha1lt r₂ c⟩).mpr ⟨ha01 r₂ c, le_refl _⟩)).2
      dsimp only at ha_le hb_le; omega
    omega
  have ha1_0_lt_a00 : ∀ c : Fin m, a₁ ⟨0, h4k⟩ c < a₀_0 c := by
    intro c
    rcases T.lemma_10_3_part2_prefix hR hCyl arcChoice hs_pos hN (hP_orth c)
        (show (⟨0, hs_pos⟩ : Fin s) < rowIdx ⟨0, h4k⟩ from Fin.mk_lt_mk.mpr (by omega)) with
      ⟨b0i, b1i, b0j, b1j, hb01j, hb_lt, hb01i, hb1lti, hVi, hVj, _, _⟩
    have h1 : a₀_0 c = b0i := by
      have ha_le := ((haV_0 c ⟨b0i, by omega⟩).mp ((hVi ⟨b0i, by omega⟩).mpr ⟨le_refl _, hb01i⟩)).1
      have hb_le := ((hVi ⟨a₀_0 c, by have := ha01_0 c; have := ha1lt_0 c; omega⟩).mp
        ((haV_0 c ⟨a₀_0 c, by have := ha01_0 c; have := ha1lt_0 c; omega⟩).mpr ⟨le_refl _, ha01_0 c⟩)).1
      dsimp only at ha_le hb_le; omega
    have h2 : a₁ ⟨0, h4k⟩ c = b1j := by
      have hb_le := ((haV ⟨0, h4k⟩ c ⟨b1j, by omega⟩).mp ((hVj ⟨b1j, by omega⟩).mpr ⟨hb01j, le_refl _⟩)).2
      have ha_le := ((hVj ⟨a₁ ⟨0, h4k⟩ c, ha1lt ⟨0, h4k⟩ c⟩).mp
        ((haV ⟨0, h4k⟩ c ⟨a₁ ⟨0, h4k⟩ c, ha1lt ⟨0, h4k⟩ c⟩).mpr ⟨ha01 ⟨0, h4k⟩ c, le_refl _⟩)).2
      dsimp only at ha_le hb_le; omega
    omega
  have hring_not_site : ∀ (r : Fin (4 * k)) (v : ℕ), v ∈ (C (rowIdx r)).verts → v ∉ S.sites := by
    intro r v hv hsite
    have hpart1 := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show rowIdx r < ⟨4 * k + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
    have hsites_O := (T.inner_outer_partition hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded ⟨4 * k + 1, by omega⟩) (hN.avoids_center ⟨4 * k + 1, by omega⟩))
      (hN.separates ⟨4 * k + 1, by omega⟩)).2.2.2.2.2.2.1
    exact Set.disjoint_left.mp hpart1 (Or.inr hv) (Or.inl (hsites_O v hsite))
  have ha0_pos : ∀ (r : Fin (4 * k)) (c : Fin m), 0 < a₀ r c := by
    intro r c; by_contra h0
    have h0' : a₀ r c = 0 := by omega
    have h01 := ha01 r c
    have hpos := List.length_pos_of_ne_nil (hP_orth c).1.1.1
    have hvC := (haV r c ⟨0, hpos⟩).mpr (show a₀ r c ≤ 0 ∧ 0 ≤ a₁ r c by omega)
    have hf : (P c).verts[0]'hpos = (P c).first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
    exact hring_not_site r _ hvC (hf ▸ (hP_orth c).1.2.1)
  let D : KTW46GridData :=
    { G := S.graph, hG := hS.1, k := k, hk := hk, m := m, hm := hm
      C' := C'
      hC'_cyc := fun r => T.orientedCycle_isCycleIn hR (hN.grounded (rowIdx r)) (hN.avoids_center (rowIdx r))
      hC'_disj := fun r₁ r₂ hne => by
        rw [Set.disjoint_left]; intro v hv1 hv2
        have hne_s : rowIdx r₁ ≠ rowIdx r₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only [rowIdx] at this; omega))
        exact Set.disjoint_left.mp (hN.disjoint _ _ hne_s) ((hC'_mem_V r₁ v).mp hv1) ((hC'_mem_V r₂ v).mp hv2)
      rot := rot, lo := lo, hi := hi, hlo0 := hlo0, hlo_hi := hlo_hi, hhi_lt_lo := hhi_lt_lo
      P := P, hP_path := fun c => (hP_orth c).1.1, hP_disj := hP_disj
      a₀ := a₀, a₁ := a₁, ha01 := ha01, ha1lt := ha1lt, ha0_pos := ha0_pos
      haV := fun r c q => (hC'_mem_V r _).trans (haV r c q)
      haE := fun r c q => (hC'_mem_E r _).trans (haE r c q)
      hcontact_iff := fun r c v => by
        simpa only [hC'_mem_V r v] using hcontact_iff r c v
      a₀_0 := a₀_0, ha0_0_lt := fun c => by have := ha01_0 c; have := ha1lt_0 c; omega
      hrad_ord := hrad_ord, ha1_0_lt_a00 := ha1_0_lt_a00
      oldSel := oldSel, newSel := newSel, hnew0 := hnew0, hnew_mono := hnew_mono, hold_mono := hold_mono }
  -- Step 2: Obtain the ordered disjoint linkage `L : Fin (2 * k) → Path` from `D.xNew` to `D.yOld`!
  obtain ⟨L, hL_path, hL_disj, hL_ends⟩ := D.exists_ordered_linkage
  have hL_Vcut : ∀ i v, v ∈ (L i).verts → D.V_cut v := fun i v hv =>
    D.mem_V_cut_of_mem_path (hL_path i) (by
      rw [(hL_ends i).1]; dsimp only [KTW46GridData.xNew, D]
      have hp := List.length_pos_of_ne_nil (hP_orth (newSel i)).1.1.1
      have hf : (P (newSel i)).verts[0]'hp = (P (newSel i)).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
      exact Or.inr (Or.inr (Or.inl ⟨i, 0, ha0_pos ⟨4 * k - 1, by omega⟩ (newSel i), hp, hf⟩))) hv
  -- Step 3: Trim `Q` at `C 0` (`C_1`) via `pendant_prefix_forced` and splice `L` onto `Q_mid`!
  let Γ₀ := T.fullTrace hR (hN.grounded ⟨0, hs_pos⟩) (hN.avoids_center ⟨0, hs_pos⟩)
  let H_Q : Subgraph := unionPaths (List.ofFn Q)
  have hHQ_sub : H_Q.IsSubgraphOf S.graph := by
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · rcases hv with ⟨Q', hQ', hvQ'⟩; rcases List.mem_ofFn.mp hQ' with ⟨q, rfl⟩
      exact (hQ_path q).1.2.2.2.1 v hvQ'
    · rcases he with ⟨Q', hQ', heQ'⟩; rcases List.mem_ofFn.mp hQ' with ⟨q, rfl⟩
      rcases List.mem_iff_getElem.mp heQ' with ⟨idx, hidx, rfl⟩
      obtain ⟨hlt, _, hJ⟩ := (hQ_path q).1.2.2.2.2 ⟨idx, hidx⟩
      have hEL := (hQ_path q).1.2.2.1
      rw [List.getD_eq_getElem _ _ (by omega : idx < (Q q).verts.length),
          List.getD_eq_getElem _ _ (by omega : idx + 1 < (Q q).verts.length)] at hJ
      refine ⟨hlt, ?_, ?_⟩
      · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨Q q, List.mem_ofFn.mpr ⟨q, rfl⟩, h1 ▸ List.getElem_mem _⟩
      · rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact ⟨Q q, List.mem_ofFn.mpr ⟨q, rfl⟩, h2 ▸ List.getElem_mem _⟩
  have hQ_in_HQ : ∀ q : Fin k, (Q q).IsPathIn S.graph H_Q.verts H_Q.edges := fun q => by
    rcases (hQ_path q).1 with ⟨h1, h2, h3, _, h5⟩
    exact ⟨h1, h2, h3, fun v hv => ⟨Q q, List.mem_ofFn.mpr ⟨q, rfl⟩, hv⟩, fun idx =>
      ⟨(h5 idx).1, ⟨Q q, List.mem_ofFn.mpr ⟨q, rfl⟩, List.getElem_mem idx.2⟩, (h5 idx).2.2⟩⟩
  have hforce : ∀ q : Fin k,
      (∀ t (ht : t ≤ a₀_0 (oldSel (pairA q))), ∃ hqt : t < (Q q).verts.length,
        (Q q).verts[t]'hqt = (P (oldSel (pairA q))).verts[t]'(by have := ha01_0 (oldSel (pairA q)); have := ha1lt_0 (oldSel (pairA q)); omega)) ∧
      (∀ t (ht : t ≤ a₀_0 (oldSel (pairB q))), ∃ hqt : t < (Q q).verts.length,
        (Q q).verts[(Q q).verts.length - 1 - t]'(by omega) =
          (P (oldSel (pairB q))).verts[t]'(by have := ha01_0 (oldSel (pairB q)); have := ha1lt_0 (oldSel (pairB q)); omega)) ∧
      (∀ i : Fin (2 * k), i ≠ pairA q → i ≠ pairB q → ∀ t (ht : t < a₀_0 (oldSel i)),
        (P (oldSel i)).verts[t]'(by have := ha01_0 (oldSel i); have := ha1lt_0 (oldSel i); omega) ∉ (Q q).verts) := by
    intro q
    have hf := T.pendant_prefix_forced hR hCyl arcChoice hs_pos hN ⟨0, hs_pos⟩
      (fun i : Fin (2 * k) => P (oldSel i))
      (fun i => hP_orth (oldSel i))
      (fun i₁ i₂ hne => hP_disj (oldSel i₁) (oldSel i₂) (fun h => hne (hold_inj h)))
      hHQ_sub hQ_cot (fun i => a₀_0 (oldSel i))
      (fun i => by have := ha01_0 (oldSel i); have := ha1lt_0 (oldSel i); omega)
      (fun i t ht hmem => by
        have := ha01_0 (oldSel i); have := ha1lt_0 (oldSel i)
        have := (haV_0 (oldSel i) ⟨t, by omega⟩).mp hmem; dsimp only at this; omega)
      (hpair_ne q) (hQ_in_HQ q) (hQ_ends q).1 (hQ_ends q).2
    exact ⟨hf.1, hf.2.2.1, hf.2.2.2.2⟩
  have hQ_mid_ord : ∀ q : Fin k,
      a₀_0 (oldSel (pairA q)) < (Q q).verts.length - 1 - a₀_0 (oldSel (pairB q)) ∧
      a₀_0 (oldSel (pairA q)) < (Q q).verts.length ∧
      a₀_0 (oldSel (pairB q)) < (Q q).verts.length := by
    intro q; obtain ⟨hfa, hfb, _⟩ := hforce q
    have h1 := (hfa (a₀_0 (oldSel (pairA q))) (le_refl _)).1
    have h2 := (hfb (a₀_0 (oldSel (pairB q))) (le_refl _)).1
    refine ⟨?_, h1, h2⟩
    by_contra hge
    let t := (Q q).verts.length - 1 - a₀_0 (oldSel (pairA q))
    obtain ⟨_, hqa⟩ := hfa (a₀_0 (oldSel (pairA q))) (le_refl _)
    obtain ⟨_, hqb⟩ := hfb t (by omega)
    have hge_v : (Q q).verts[(Q q).verts.length - 1 - t]'(by omega) = (Q q).verts[a₀_0 (oldSel (pairA q))]'h1 := by
      congr 1; omega
    rw [hge_v, hqa] at hqb
    exact Set.disjoint_left.mp (hP_disj (oldSel (pairA q)) (oldSel (pairB q)) (fun h => hpair_ne q (hold_inj h)))
      (List.getElem_mem _) (by rw [hqb]; exact List.getElem_mem _)
  -- Helper: every `i : Fin (2 * k)` is an endpoint of some `Q q`!
  have hsites_O0 := (T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded ⟨0, hs_pos⟩) (hN.avoids_center ⟨0, hs_pos⟩))
    (hN.separates ⟨0, hs_pos⟩)).2.2.2.2.2.2.1
  have hsites_Oout := (T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded ⟨4 * k + 1, by omega⟩) (hN.avoids_center ⟨4 * k + 1, by omega⟩))
    (hN.separates ⟨4 * k + 1, by omega⟩)).2.2.2.2.2.2.1
  have hP_first_mem : ∀ c : Fin m, (P c).first ∈ (P c).verts := fun c => by
    have hp := List.length_pos_of_ne_nil (hP_orth c).1.1.1
    have hf : (P c).verts[0]'hp = (P c).first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
    exact hf ▸ List.getElem_mem hp
  have hcover_pair : ∀ i : Fin (2 * k), ∃ q : Fin k, i = pairA q ∨ i = pairB q := by
    intro i
    have hm' : (P (oldSel i)).first ∈ (unionPaths (List.ofFn fun t : Fin (2 * k) => P (oldSel t))).verts ∩
        (T.outerSubgraph arcChoice Γ₀).verts :=
      ⟨⟨P (oldSel i), List.mem_ofFn.mpr ⟨i, rfl⟩, hP_first_mem (oldSel i)⟩, hsites_O0 _ (hP_orth (oldSel i)).1.2.1⟩
    rw [← hQ_cot.1] at hm'
    rcases hm'.1 with ⟨Q', hQ'_m, hvQ'⟩; rcases List.mem_ofFn.mp hQ'_m with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    have hend : (P (oldSel i)).first = (Q q).first ∨ (P (oldSel i)).first = (Q q).last := by
      by_contra hnot; push Not at hnot
      exact (hQ_path q).2 _ ((Path.mem_inner_iff (hQ_path q).1.2.1 (hQ_path q).1.1 _).mpr ⟨hvQ', hnot.1, hnot.2⟩)
        (hP_orth (oldSel i)).1.2.1
    rcases hend with h1 | h2
    · rw [(hQ_ends q).1] at h1; left; apply hold_inj; by_contra hne
      exact Set.disjoint_left.mp (hP_disj _ _ hne) (hP_first_mem _) (h1 ▸ hP_first_mem _)
    · rw [(hQ_ends q).2] at h2; right; apply hold_inj; by_contra hne
      exact Set.disjoint_left.mp (hP_disj _ _ hne) (hP_first_mem _) (h2 ▸ hP_first_mem _)
  -- Helper: any vertex `(Q q).verts[pos_q]` in `Q_mid q` CANNOT lie in `O_0 \ (I_0 ∪ C_0)`.
  have hQ_mid_in_cl0 : ∀ (q : Fin k) (pos_q : ℕ) (hpq1 : a₀_0 (oldSel (pairA q)) ≤ pos_q)
      (hpq2 : pos_q ≤ (Q q).verts.length - 1 - a₀_0 (oldSel (pairB q))) (hpql : pos_q < (Q q).verts.length),
      (Q q).verts[pos_q]'hpql ∈ (T.outerSubgraph arcChoice Γ₀).verts →
      (Q q).verts[pos_q]'hpql ∉ (T.closedInnerSubgraph arcChoice Γ₀ (C ⟨0, hs_pos⟩)).verts → False := by
    intro q pos_q hpq1 hpq2 hpql hv_O0 hv_not_cl0
    have hm' : (Q q).verts[pos_q]'hpql ∈ (unionPaths (List.ofFn Q)).verts ∩ (T.outerSubgraph arcChoice Γ₀).verts :=
      ⟨⟨Q q, List.mem_ofFn.mpr ⟨q, rfl⟩, List.getElem_mem hpql⟩, hv_O0⟩
    rw [hQ_cot.1] at hm'
    rcases hm'.1 with ⟨P', hP'_m, hvP'⟩; rcases List.mem_ofFn.mp hP'_m with ⟨j, rfl⟩
    rcases List.mem_iff_getElem.mp hvP' with ⟨t, ht, ht_eq⟩
    have ht_lt : t < a₀_0 (oldSel j) := by
      by_contra hge
      have hlast_0 : (P (oldSel j)).last ∈ (T.innerSubgraph arcChoice Γ₀).verts := (hP_orth (oldSel j)).1.2.2.1
      rcases T.orthogonal_ray_decomp hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded ⟨0, hs_pos⟩) (hN.avoids_center ⟨0, hs_pos⟩))
          (hN.separates ⟨0, hs_pos⟩)
          (T.trackNodes_fullTrace_subset hR (hN.grounded ⟨0, hs_pos⟩) (hN.avoids_center ⟨0, hs_pos⟩))
          (hP_orth (oldSel j)).1.1 (hP_orth (oldSel j)).1.2.1 hlast_0 ((hP_orth (oldSel j)).2 ⟨0, hs_pos⟩) with
        ⟨d0, d1, hd01, hd1lt, hVd, _, _, _, _, hsuffV, _, _, _, _⟩
      have hd0_eq : d0 = a₀_0 (oldSel j) := by
        have h1 := ((hVd ⟨a₀_0 (oldSel j), by have := ha01_0 (oldSel j); have := ha1lt_0 (oldSel j); omega⟩).mp
          ((haV_0 (oldSel j) ⟨a₀_0 (oldSel j), by have := ha01_0 (oldSel j); have := ha1lt_0 (oldSel j); omega⟩).mpr ⟨le_refl _, ha01_0 _⟩)).1
        have h2 := ((haV_0 (oldSel j) ⟨d0, by omega⟩).mp ((hVd ⟨d0, by omega⟩).mpr ⟨le_refl _, hd01⟩)).1
        dsimp only at h1 h2; omega
      exact hv_not_cl0 (ht_eq ▸ if hle : t ≤ d1 then Or.inr ((hVd ⟨t, ht⟩).mpr ⟨show d0 ≤ t by omega, hle⟩) else Or.inl (hsuffV t ht (by omega)))
    obtain ⟨hfa, hfb, hfc⟩ := hforce q
    by_cases hja : j = pairA q
    · subst hja; obtain ⟨_, hveq⟩ := hfa t (le_of_lt ht_lt)
      have := (List.Nodup.getElem_inj_iff (hQ_path q).1.2.1).mp (ht_eq.symm.trans hveq.symm); omega
    · by_cases hjb : j = pairB q
      · subst hjb; obtain ⟨_, hveq⟩ := hfb t (le_of_lt ht_lt)
        have := (List.Nodup.getElem_inj_iff (hQ_path q).1.2.1).mp (ht_eq.symm.trans hveq.symm)
        have := (hQ_mid_ord q).2.2; omega
      · exact hfc j hja hjb t ht_lt (ht_eq ▸ List.getElem_mem hpql)
  -- Every vertex of `D.V_cut \ Y` lies in `O_0 \ (I_0 ∪ C_0)`.
  have hVcut_outside_closed0 : ∀ v, D.V_cut v → (∀ i : Fin (2 * k), v ≠ D.yOld i) →
      v ∈ (T.outerSubgraph arcChoice Γ₀).verts ∧
      v ∉ (T.closedInnerSubgraph arcChoice Γ₀ (C ⟨0, hs_pos⟩)).verts := by
    intro v hv hnotY
    have hpref_strict : ∀ (c : Fin m) (q : ℕ) (hq : q < a₀_0 c),
        (P c).verts[q]'(by have := ha01_0 c; have := ha1lt_0 c; omega) ∈ (T.outerSubgraph arcChoice Γ₀).verts ∧
        (P c).verts[q]'(by have := ha01_0 c; have := ha1lt_0 c; omega) ∉
          (T.closedInnerSubgraph arcChoice Γ₀ (C ⟨0, hs_pos⟩)).verts := by
      intro c q hq
      have hlt_c : q < (P c).verts.length := by have := ha01_0 c; have := ha1lt_0 c; omega
      have hnotC : (P c).verts[q]'hlt_c ∉ (C ⟨0, hs_pos⟩).verts := fun hc => by
        have := (haV_0 c ⟨q, hlt_c⟩).mp hc; dsimp only at this; omega
      have hpref := T.path_prefix_in_outer hR hCyl arcChoice
        (T.fullTrace_isCycle hR (hN.grounded ⟨0, hs_pos⟩) (hN.avoids_center ⟨0, hs_pos⟩))
        (hN.separates ⟨0, hs_pos⟩) (hP_orth c).1.1 (hsites_O0 _ (hP_orth c).1.2.1)
        (m := a₀_0 c) (by have := ha01_0 c; have := ha1lt_0 c; omega)
        (fun t ht htr => by
          have := (haV_0 c ⟨t, by have := ha01_0 c; have := ha1lt_0 c; omega⟩).mp
            (T.trackNodes_fullTrace_subset hR (hN.grounded ⟨0, hs_pos⟩) (hN.avoids_center ⟨0, hs_pos⟩) htr)
          dsimp only at this; omega)
      exact ⟨hpref.1 q (le_of_lt hq), fun hcl => by rcases hcl with hI | hC; exact hpref.2.2 q hq hI; exact hnotC hC⟩
    rcases hv with ⟨r, hr⟩ | ⟨r, c, q, hq1, hq2, hql, rfl⟩ | ⟨i, q, hq, hql, rfl⟩ | ⟨i, q, hq1, hq2, hql, rfl⟩
    · have hrC := (hC'_mem_V r v).mp hr
      have hpart1 := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨0, hs_pos⟩ : Fin s) < rowIdx r from Fin.mk_lt_mk.mpr (by omega))).1
      have hnot_cl : v ∉ (T.closedInnerSubgraph arcChoice Γ₀ (C ⟨0, hs_pos⟩)).verts := fun hcl =>
        Set.disjoint_left.mp hpart1 hcl (Or.inr hrC)
      have hIO := (T.inner_outer_partition hR hCyl arcChoice
        (T.fullTrace_isCycle hR (hN.grounded ⟨0, hs_pos⟩) (hN.avoids_center ⟨0, hs_pos⟩))
        (hN.separates ⟨0, hs_pos⟩)).2.2.2.1
      have hv_lt : v < S.graph.n := (hN.grounded (rowIdx r)).1.2.2.2.2.1 v hrC
      have hu : v ∈ (T.innerSubgraph arcChoice Γ₀).verts ∪ (T.outerSubgraph arcChoice Γ₀).verts := by rw [hIO]; exact hv_lt
      exact ⟨hu.resolve_left (fun hI => hnot_cl (Or.inl hI)), hnot_cl⟩
    · dsimp only [D] at hq1 hq2 hql
      have hr_lt : r.1 < 4 * k - 1 := r.2
      have hlt_a00 : q < a₀_0 c := by
        have h1 := ha1_0_lt_a00 c
        by_cases hr0 : r.1 = 0
        · have hfin : (⟨r.1, by omega⟩ : Fin (4 * k)) = ⟨0, h4k⟩ := Fin.ext hr0
          rw [hfin] at hq2; have := ha01 ⟨0, h4k⟩ c; omega
        · have := hrad_ord ⟨0, h4k⟩ ⟨r.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) c
          have := ha01 ⟨0, h4k⟩ c; have := ha01 ⟨r.1, by omega⟩ c; omega
      exact hpref_strict c q hlt_a00
    · dsimp only [D] at hq hql
      have hlt_a00 : q < a₀_0 (newSel i) := by
        have := hrad_ord ⟨0, h4k⟩ ⟨4 * k - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (newSel i)
        have := ha01 ⟨0, h4k⟩ (newSel i); have := ha01 ⟨4 * k - 1, by omega⟩ (newSel i)
        have := ha1_0_lt_a00 (newSel i); omega
      exact hpref_strict (newSel i) q hlt_a00
    · dsimp only [D] at hq1 hq2 hql
      have hq_lt : q < a₀_0 (oldSel i) := by
        by_contra hge
        have hqe : q = a₀_0 (oldSel i) := by omega
        exact hnotY i (by dsimp only [KTW46GridData.yOld, D]; congr 1)
      exact hpref_strict (oldSel i) q hq_lt
  let Q_mid : Fin k → Path := fun q =>
    (Q q).subpath (a₀_0 (oldSel (pairA q))) ((Q q).verts.length - 1 - a₀_0 (oldSel (pairB q)))
  have hQ_mid_disj_L : ∀ (q : Fin k) (i : Fin (2 * k)) (v : ℕ),
      v ∈ (Q_mid q).verts → v ∈ (L i).verts →
      (i = pairA q ∧ v = D.yOld (pairA q)) ∨ (i = pairB q ∧ v = D.yOld (pairB q)) := by
    intro q i v hvM hvL
    have hmo := hQ_mid_ord q
    rcases (Path.mem_subpath_verts_iff (le_of_lt hmo.1) (by omega) v).mp hvM with ⟨pos_q, hpq1, hpq2, hpql, rfl⟩
    by_cases hY : ∃ j : Fin (2 * k), (Q q).verts[pos_q]'hpql = D.yOld j
    · rcases hY with ⟨j, hj_eq⟩
      have hj_eq_i : j = i := by
        have hmem_Lj : D.yOld j ∈ (L j).verts := by
          rw [← (hL_ends j).2]; unfold Path.last
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil (hL_path j).1) Nat.one_pos)]
          exact List.getElem_mem _
        by_contra hne
        exact Set.disjoint_left.mp (hL_disj j i hne) hmem_Lj (hj_eq ▸ hvL)
      subst hj_eq_i
      have hj_in : j = pairA q ∨ j = pairB q := by
        by_contra hnot; push Not at hnot
        obtain ⟨q', hq'⟩ := hcover_pair j
        have hq'_ne : q' ≠ q := by rintro rfl; rcases hq' with h | h; exact hnot.1 h; exact hnot.2 h
        have hy_in_q' : D.yOld j ∈ (Q q').verts := by
          obtain ⟨hfa', hfb', _⟩ := hforce q'
          rcases hq' with rfl | rfl
          · obtain ⟨hqt', hveq'⟩ := hfa' (a₀_0 (oldSel (pairA q'))) (le_refl _)
            dsimp only [KTW46GridData.yOld, D]; rw [← hveq']; exact List.getElem_mem hqt'
          · obtain ⟨hqt', hveq'⟩ := hfb' (a₀_0 (oldSel (pairB q'))) (le_refl _)
            dsimp only [KTW46GridData.yOld, D]; rw [← hveq']; exact List.getElem_mem _
        exact Set.disjoint_left.mp (hQ_disj q' q hq'_ne) hy_in_q' (hj_eq ▸ List.getElem_mem hpql)
      rcases hj_in with rfl | rfl
      · exact Or.inl ⟨rfl, hj_eq⟩
      · exact Or.inr ⟨rfl, hj_eq⟩
    · push Not at hY
      obtain ⟨hv_O0, hv_not_cl0⟩ := hVcut_outside_closed0 _ (hL_Vcut i _ hvL) hY
      exact (hQ_mid_in_cl0 q pos_q hpq1 hpq2 hpql hv_O0 hv_not_cl0).elim
  let Q' : Fin k → Path := fun q =>
    ((L (pairA q)).append (Q_mid q)).append (L (pairB q)).reverse
  have hQ_mid_first : ∀ q : Fin k, (Q_mid q).first = D.yOld (pairA q) := fun q => by
    have hmo := hQ_mid_ord q
    rw [Path.subpath_first (le_of_lt hmo.1) (by omega)]
    exact ((hforce q).1 (a₀_0 (oldSel (pairA q))) (le_refl _)).choose_spec
  have hQ_mid_last : ∀ q : Fin k, (Q_mid q).last = D.yOld (pairB q) := fun q => by
    have hmo := hQ_mid_ord q
    rw [Path.subpath_last (le_of_lt hmo.1) (by omega)]
    exact ((hforce q).2.1 (a₀_0 (oldSel (pairB q))) (le_refl _)).choose_spec
  have hL_proper : ∀ i : Fin (2 * k), ∀ v ∈ (L i).inner, v ∉ S.sites := by
    intro i v hv hsite
    rcases (Path.mem_inner_iff (hL_path i).2.1 (hL_path i).1 v).mp hv with ⟨hvL, hnf, _⟩
    rcases hL_Vcut i v hvL with ⟨r, hr⟩ | ⟨r, c, q, hq1, hq2, hql, rfl⟩ | ⟨j, q, hq, hql, rfl⟩ | ⟨j, q, hq1, hq2, hql, rfl⟩
    · exact hring_not_site r v ((hC'_mem_V r v).mp hr) hsite
    · dsimp only [D] at hq1 hq2 hql
      have hr_lt : r.1 < 4 * k - 1 := r.2
      have hinner_P : (P c).verts[q]'hql ∈ (P c).inner := by
        rw [Path.mem_inner_iff (hP_orth c).1.1.2.1 (hP_orth c).1.1.1]
        refine ⟨List.getElem_mem hql, ?_, ?_⟩
        · intro heq
          have hp := List.length_pos_of_ne_nil (hP_orth c).1.1.1
          have hf : (P c).first = (P c).verts[0]'hp := by
            unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
          rw [hf] at heq; have := (List.Nodup.getElem_inj_iff (hP_orth c).1.1.2.1).mp heq; omega
        · intro heq
          have hl : (P c).last = (P c).verts[(P c).verts.length - 1]'(by omega) := by
            unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
          rw [hl] at heq; have := (List.Nodup.getElem_inj_iff (hP_orth c).1.1.2.1).mp heq
          have := ha01 ⟨r.1, by omega⟩ c; have := ha1lt ⟨r.1, by omega⟩ c; omega
      exact (hP_orth c).1.2.2.2 _ hinner_P hsite
    · dsimp only [D] at hq hql
      by_cases hq0 : q = 0
      · subst hq0
        have hxf : (P (newSel j)).verts[0]'hql = D.xNew j := by
          dsimp only [KTW46GridData.xNew, D]; unfold Path.first
          rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hql]; rfl
        rw [hxf] at hvL hnf
        have hjeq : j = i := by
          by_contra hne
          have hx_in_Lj : D.xNew j ∈ (L j).verts := by
            rw [← (hL_ends j).1]; unfold Path.first
            rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil (hL_path j).1)]
            exact List.getElem_mem _
          exact Set.disjoint_left.mp (hL_disj j i hne) hx_in_Lj hvL
        subst hjeq; exact hnf (hL_ends j).1.symm
      · have hinner_P : (P (newSel j)).verts[q]'hql ∈ (P (newSel j)).inner := by
          rw [Path.mem_inner_iff (hP_orth (newSel j)).1.1.2.1 (hP_orth (newSel j)).1.1.1]
          refine ⟨List.getElem_mem hql, ?_, ?_⟩
          · intro heq
            have hf : (P (newSel j)).first = (P (newSel j)).verts[0]'(by omega) := by
              unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
            rw [hf] at heq; have := (List.Nodup.getElem_inj_iff (hP_orth (newSel j)).1.1.2.1).mp heq; omega
          · intro heq
            have hl : (P (newSel j)).last = (P (newSel j)).verts[(P (newSel j)).verts.length - 1]'(by omega) := by
              unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
            rw [hl] at heq; have := (List.Nodup.getElem_inj_iff (hP_orth (newSel j)).1.1.2.1).mp heq
            have := ha01 ⟨4 * k - 1, by omega⟩ (newSel j); have := ha1lt ⟨4 * k - 1, by omega⟩ (newSel j); omega
        exact (hP_orth (newSel j)).1.2.2.2 _ hinner_P hsite
    · dsimp only [D] at hq1 hq2 hql
      have hinner_P : (P (oldSel j)).verts[q]'hql ∈ (P (oldSel j)).inner := by
        rw [Path.mem_inner_iff (hP_orth (oldSel j)).1.1.2.1 (hP_orth (oldSel j)).1.1.1]
        refine ⟨List.getElem_mem hql, ?_, ?_⟩
        · intro heq
          have hf : (P (oldSel j)).first = (P (oldSel j)).verts[0]'(by omega) := by
            unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
          rw [hf] at heq; have := (List.Nodup.getElem_inj_iff (hP_orth (oldSel j)).1.1.2.1).mp heq; omega
        · intro heq
          have hpart1 := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨0, hs_pos⟩ : Fin s) < ⟨4 * k + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
          exact Set.disjoint_left.mp hpart1 (Or.inl (heq ▸ (hP_orth (oldSel j)).1.2.2.1)) (Or.inl (hsites_Oout _ hsite))
      exact (hP_orth (oldSel j)).1.2.2.2 _ hinner_P hsite
  have hQ'_path : ∀ q : Fin k,
      (Q' q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ (Q' q).inner, v ∉ S.sites := by
    intro q; have hmo := hQ_mid_ord q
    have hL_in_G : ∀ i : Fin (2 * k), (L i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := fun i => by
      rcases hL_path i with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4, fun idx => ⟨(h5 idx).1, (h5 idx).1, (h5 idx).2.2⟩⟩
    have hM_in_G := Path.subpath_isPathIn (hQ_path q).1 (le_of_lt hmo.1) (by omega)
    have hj1 : (L (pairA q)).last = (Q_mid q).first := by rw [(hL_ends _).2, hQ_mid_first]
    have hP1 := Path.append_isPathIn (hL_in_G (pairA q)) hM_in_G hj1 (fun v hv1 hv2 => by
      rcases hQ_mid_disj_L q (pairA q) v hv2 hv1 with ⟨_, rfl⟩ | ⟨hab, _⟩
      · exact (hL_ends _).2.symm
      · exact (hpair_ne q hab).elim)
    have hLr := Path.reverse_isPathIn (hL_in_G (pairB q))
    have hj2 : ((L (pairA q)).append (Q_mid q)).last = (L (pairB q)).reverse.first := by
      rw [Path.append_last (hL_path _).1 hM_in_G.1 hj1, hQ_mid_last, Path.reverse_first (hL_path _).1, (hL_ends _).2]
    have hP2 := Path.append_isPathIn hP1 hLr hj2 (fun v hv1 hv2 => by
      have hv2' : v ∈ (L (pairB q)).verts := List.mem_reverse.mp hv2
      rcases (Path.mem_append_verts_iff (hL_path _).1 hM_in_G.1 hj1 v).mp hv1 with h1 | h2
      · exact (Set.disjoint_left.mp (hL_disj (pairA q) (pairB q) (hpair_ne q)) h1 hv2').elim
      · rcases hQ_mid_disj_L q (pairB q) v h2 hv2' with ⟨hba, _⟩ | ⟨_, rfl⟩
        · exact (hpair_ne q hba.symm).elim
        · rw [Path.append_last (hL_path _).1 hM_in_G.1 hj1, hQ_mid_last])
    refine ⟨hP2, fun v hv hsite => ?_⟩
    rcases (Path.mem_inner_iff hP2.2.1 hP2.1 v).mp hv with ⟨hvQ', hnf, hnl⟩
    have hfQ' : (Q' q).first = D.xNew (pairA q) := by
      dsimp only [Q']; rw [Path.append_first hP1.1, Path.append_first (hL_path _).1, (hL_ends _).1]
    have hlQ' : (Q' q).last = D.xNew (pairB q) := by
      dsimp only [Q']; rw [Path.append_last hP1.1 hLr.1 hj2, Path.reverse_last (hL_path _).1, (hL_ends _).1]
    rw [hfQ'] at hnf; rw [hlQ'] at hnl
    have hv_cases : v ∈ (L (pairA q)).verts ∨ v ∈ (Q_mid q).verts ∨ v ∈ (L (pairB q)).verts := by
      rcases (Path.mem_append_verts_iff hP1.1 hLr.1 hj2 v).mp hvQ' with h1 | h2
      · rcases (Path.mem_append_verts_iff (hL_path _).1 hM_in_G.1 hj1 v).mp h1 with ha | hm'
        · exact Or.inl ha
        · exact Or.inr (Or.inl hm')
      · exact Or.inr (Or.inr (List.mem_reverse.mp h2))
    have hy_not_site : ∀ i : Fin (2 * k), D.yOld i ∉ S.sites := fun i hsi => by
      have hpart1 := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨0, hs_pos⟩ : Fin s) < ⟨4 * k + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
      have hyC0 : D.yOld i ∈ (C ⟨0, hs_pos⟩).verts :=
        (haV_0 (oldSel i) ⟨a₀_0 (oldSel i), by have := ha01_0 (oldSel i); have := ha1lt_0 (oldSel i); omega⟩).mpr
          ⟨le_refl _, ha01_0 (oldSel i)⟩
      exact Set.disjoint_left.mp hpart1 (Or.inr hyC0) (Or.inl (hsites_Oout _ hsi))
    rcases hv_cases with ha | hm' | hb
    · exact hL_proper (pairA q) v ((Path.mem_inner_iff (hL_path _).2.1 (hL_path _).1 v).mpr
        ⟨ha, by rw [(hL_ends _).1]; exact hnf, fun h => hy_not_site (pairA q) (by rw [(hL_ends _).2] at h; exact h ▸ hsite)⟩) hsite
    · have hinner_Q : v ∈ (Q q).inner := by
        by_cases h1 : v = D.yOld (pairA q)
        · exact (hy_not_site (pairA q) (h1 ▸ hsite)).elim
        · by_cases h2 : v = D.yOld (pairB q)
          · exact (hy_not_site (pairB q) (h2 ▸ hsite)).elim
          · exact Path.subpath_inner_subset (hQ_path q).1.2.1 (le_of_lt hmo.1) (by omega) v
              ((Path.mem_inner_iff hM_in_G.2.1 hM_in_G.1 v).mpr ⟨hm', by rw [hQ_mid_first]; exact h1, by rw [hQ_mid_last]; exact h2⟩)
      exact (hQ_path q).2 v hinner_Q hsite
    · exact hL_proper (pairB q) v ((Path.mem_inner_iff (hL_path _).2.1 (hL_path _).1 v).mpr
        ⟨hb, by rw [(hL_ends _).1]; exact hnl, fun h => hy_not_site (pairB q) (by rw [(hL_ends _).2] at h; exact h ▸ hsite)⟩) hsite
  have hQ'_ends : ∀ q : Fin k, (Q' q).first = D.xNew (pairA q) ∧ (Q' q).last = D.xNew (pairB q) := fun q => by
    have hmo := hQ_mid_ord q
    have hM_ne := (Path.subpath_isPathIn (hQ_path q).1 (le_of_lt hmo.1) (by omega)).1
    have hj1 : (L (pairA q)).last = (Q_mid q).first := by rw [(hL_ends _).2, hQ_mid_first]
    have hP1_ne : ((L (pairA q)).append (Q_mid q)).verts ≠ [] := by simp [Path.append, (hL_path _).1]
    have hLr_ne : (L (pairB q)).reverse.verts ≠ [] := List.reverse_ne_nil_iff.mpr (hL_path _).1
    have hj2 : ((L (pairA q)).append (Q_mid q)).last = (L (pairB q)).reverse.first := by
      rw [Path.append_last (hL_path _).1 hM_ne hj1, hQ_mid_last, Path.reverse_first (hL_path _).1, (hL_ends _).2]
    exact ⟨by dsimp only [Q']; rw [Path.append_first hP1_ne, Path.append_first (hL_path _).1, (hL_ends _).1],
      by dsimp only [Q']; rw [Path.append_last hP1_ne hLr_ne hj2, Path.reverse_last (hL_path _).1, (hL_ends _).1]⟩
  have hQ'_mem : ∀ q v, v ∈ (Q' q).verts → v ∈ (L (pairA q)).verts ∨ v ∈ (Q_mid q).verts ∨ v ∈ (L (pairB q)).verts := by
    intro q v hv
    have hmo := hQ_mid_ord q
    have hM_ne := (Path.subpath_isPathIn (hQ_path q).1 (le_of_lt hmo.1) (by omega)).1
    have hj1 : (L (pairA q)).last = (Q_mid q).first := by rw [(hL_ends _).2, hQ_mid_first]
    have hP1_ne : ((L (pairA q)).append (Q_mid q)).verts ≠ [] := by simp [Path.append, (hL_path _).1]
    have hLr_ne : (L (pairB q)).reverse.verts ≠ [] := List.reverse_ne_nil_iff.mpr (hL_path _).1
    have hj2 : ((L (pairA q)).append (Q_mid q)).last = (L (pairB q)).reverse.first := by
      rw [Path.append_last (hL_path _).1 hM_ne hj1, hQ_mid_last, Path.reverse_first (hL_path _).1, (hL_ends _).2]
    rcases (Path.mem_append_verts_iff hP1_ne hLr_ne hj2 v).mp hv with h1 | h2
    · rcases (Path.mem_append_verts_iff (hL_path _).1 hM_ne hj1 v).mp h1 with ha | hm'
      · exact Or.inl ha
      · exact Or.inr (Or.inl hm')
    · exact Or.inr (Or.inr (List.mem_reverse.mp h2))
  have hQ'_disj : ∀ q₁ q₂ : Fin k, q₁ ≠ q₂ → Disjoint {v | v ∈ (Q' q₁).verts} {v | v ∈ (Q' q₂).verts} := by
    intro q₁ q₂ hne
    have hmem_Q : ∀ q : Fin k, (Q q).first ∈ (Q q).verts ∧ (Q q).last ∈ (Q q).verts := fun q => by
      have hp := List.length_pos_of_ne_nil (hQ_path q).1.1
      refine ⟨?_, ?_⟩
      · unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; exact List.getElem_mem _
      · unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]; exact List.getElem_mem _
    have hne_end : ∀ (i j : Fin (2 * k)), (P (oldSel i)).first ∈ (Q q₁).verts → (P (oldSel j)).first ∈ (Q q₂).verts → i ≠ j := by
      intro i j h1 h2 heq; subst heq; exact Set.disjoint_left.mp (hQ_disj q₁ q₂ hne) h1 h2
    have hpair_disj : pairA q₁ ≠ pairA q₂ ∧ pairA q₁ ≠ pairB q₂ ∧ pairB q₁ ≠ pairA q₂ ∧ pairB q₁ ≠ pairB q₂ :=
      ⟨hne_end _ _ ((hQ_ends q₁).1 ▸ (hmem_Q q₁).1) ((hQ_ends q₂).1 ▸ (hmem_Q q₂).1),
       hne_end _ _ ((hQ_ends q₁).1 ▸ (hmem_Q q₁).1) ((hQ_ends q₂).2 ▸ (hmem_Q q₂).2),
       hne_end _ _ ((hQ_ends q₁).2 ▸ (hmem_Q q₁).2) ((hQ_ends q₂).1 ▸ (hmem_Q q₂).1),
       hne_end _ _ ((hQ_ends q₁).2 ▸ (hmem_Q q₁).2) ((hQ_ends q₂).2 ▸ (hmem_Q q₂).2)⟩
    rw [Set.disjoint_left]; intro v hv1 hv2
    rcases hQ'_mem q₁ v hv1 with ha1 | hm1 | hb1 <;> rcases hQ'_mem q₂ v hv2 with ha2 | hm2 | hb2
    · exact Set.disjoint_left.mp (hL_disj _ _ hpair_disj.1) ha1 ha2
    · rcases hQ_mid_disj_L q₂ (pairA q₁) v hm2 ha1 with ⟨h, _⟩ | ⟨h, _⟩; exact hpair_disj.1 h; exact hpair_disj.2.1 h
    · exact Set.disjoint_left.mp (hL_disj _ _ hpair_disj.2.1) ha1 hb2
    · rcases hQ_mid_disj_L q₁ (pairA q₂) v hm1 ha2 with ⟨h, _⟩ | ⟨h, _⟩; exact hpair_disj.1 h.symm; exact hpair_disj.2.2.1 h.symm
    · have hm1' : v ∈ (Q q₁).verts := by
        have := (hQ_mid_ord q₁).2.2
        rcases (Path.mem_subpath_verts_iff (le_of_lt (hQ_mid_ord q₁).1) (by omega) v).mp hm1 with ⟨_, _, _, hql, rfl⟩
        exact List.getElem_mem hql
      have hm2' : v ∈ (Q q₂).verts := by
        have := (hQ_mid_ord q₂).2.2
        rcases (Path.mem_subpath_verts_iff (le_of_lt (hQ_mid_ord q₂).1) (by omega) v).mp hm2 with ⟨_, _, _, hql, rfl⟩
        exact List.getElem_mem hql
      exact Set.disjoint_left.mp (hQ_disj q₁ q₂ hne) hm1' hm2'
    · rcases hQ_mid_disj_L q₁ (pairB q₂) v hm1 hb2 with ⟨h, _⟩ | ⟨h, _⟩; exact hpair_disj.2.1 h.symm; exact hpair_disj.2.2.2 h.symm
    · exact Set.disjoint_left.mp (hL_disj _ _ hpair_disj.2.2.1) hb1 ha2
    · rcases hQ_mid_disj_L q₂ (pairB q₁) v hm2 hb1 with ⟨h, _⟩ | ⟨h, _⟩; exact hpair_disj.2.2.1 h; exact hpair_disj.2.2.2 h
    · exact Set.disjoint_left.mp (hL_disj _ _ hpair_disj.2.2.2) hb1 hb2
  -- Step 4: Coterminality of `Q'` with `fun i => P (newSel i)` at `C_{4k+2}` (0-indexed `4 * k + 1`).
  let Γ_out := T.fullTrace hR (hN.grounded ⟨4 * k + 1, by omega⟩) (hN.avoids_center ⟨4 * k + 1, by omega⟩)
  let O_out := T.outerSubgraph arcChoice Γ_out
  let Γ_top := T.fullTrace hR (hN.grounded ⟨4 * k, by omega⟩) (hN.avoids_center ⟨4 * k, by omega⟩)
  have hpart1_out := T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨4 * k, by omega⟩ : Fin s) < ⟨4 * k + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
  have hrad_ge_in_cl_top : ∀ (c : Fin m) (t : ℕ) (ht : t < (P c).verts.length),
      a₀ ⟨4 * k - 1, by omega⟩ c ≤ t →
      (P c).verts[t]'ht ∈ (T.closedInnerSubgraph arcChoice Γ_top (C ⟨4 * k, by omega⟩)).verts := by
    intro c t ht hge
    have hlast_top : (P c).last ∈ (T.innerSubgraph arcChoice Γ_top).verts :=
      (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs_pos⟩ : Fin s) ≤ ⟨4 * k, by omega⟩ from Nat.zero_le _)).1 (hP_orth c).1.2.2.1
    rcases T.orthogonal_ray_decomp hR hCyl arcChoice
        (T.fullTrace_isCycle hR (hN.grounded ⟨4 * k, by omega⟩) (hN.avoids_center ⟨4 * k, by omega⟩))
        (hN.separates ⟨4 * k, by omega⟩)
        (T.trackNodes_fullTrace_subset hR (hN.grounded ⟨4 * k, by omega⟩) (hN.avoids_center ⟨4 * k, by omega⟩))
        (hP_orth c).1.1 (hP_orth c).1.2.1 hlast_top ((hP_orth c).2 ⟨4 * k, by omega⟩) with
      ⟨d0, d1, hd01, hd1lt, hVd, _, _, _, _, hsuffV, _, _, _, _⟩
    have hrow_eq : rowIdx ⟨4 * k - 1, by omega⟩ = ⟨4 * k, by omega⟩ := Fin.ext (by dsimp only [rowIdx]; omega)
    have hd0_eq : d0 = a₀ ⟨4 * k - 1, by omega⟩ c := by
      have h1 := ((hVd ⟨a₀ ⟨4 * k - 1, by omega⟩ c, by have := ha01 ⟨4 * k - 1, by omega⟩ c; have := ha1lt ⟨4 * k - 1, by omega⟩ c; omega⟩).mp
        (hrow_eq ▸ (haV ⟨4 * k - 1, by omega⟩ c ⟨a₀ ⟨4 * k - 1, by omega⟩ c, by have := ha01 ⟨4 * k - 1, by omega⟩ c; have := ha1lt ⟨4 * k - 1, by omega⟩ c; omega⟩).mpr
          ⟨le_refl _, ha01 _ _⟩)).1
      have h2 := ((haV ⟨4 * k - 1, by omega⟩ c ⟨d0, by omega⟩).mp (hrow_eq.symm ▸ (hVd ⟨d0, by omega⟩).mpr ⟨le_refl _, hd01⟩)).1
      dsimp only at h1 h2; omega
    exact if hle : t ≤ d1 then Or.inr ((hVd ⟨t, ht⟩).mpr ⟨show d0 ≤ t by omega, hle⟩) else Or.inl (hsuffV t ht (by omega))
  have hnot_top_not_Oout : ∀ v, D.V_cut v → ¬ D.isTopV v → v ∉ O_out.verts := by
    intro v hv hnt hvO
    have hcl : v ∈ (T.closedInnerSubgraph arcChoice Γ_top (C ⟨4 * k, by omega⟩)).verts := by
      rcases hv with ⟨r, hr⟩ | ⟨r, c, q, hq1, hq2, hql, rfl⟩ | htop | ⟨i, q, hq1, hq2, hql, rfl⟩
      · have hrC := (hC'_mem_V r v).mp hr
        by_cases hr_last : r.1 = 4 * k - 1
        · have hrow_eq : rowIdx r = ⟨4 * k, by omega⟩ := Fin.ext (by dsimp only [rowIdx]; omega)
          exact Or.inr (hrow_eq ▸ hrC)
        · have hpart1' := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show rowIdx r < ⟨4 * k, by omega⟩ from Fin.mk_lt_mk.mpr (show (rowIdx r).1 < 4 * k by dsimp only [rowIdx]; omega))).1
          have hIO := (T.inner_outer_partition hR hCyl arcChoice
            (T.fullTrace_isCycle hR (hN.grounded ⟨4 * k, by omega⟩) (hN.avoids_center ⟨4 * k, by omega⟩))
            (hN.separates ⟨4 * k, by omega⟩)).2.2.2.1
          have hv_lt : v < S.graph.n := (hN.grounded (rowIdx r)).1.2.2.2.2.1 v hrC
          have hu : v ∈ (T.innerSubgraph arcChoice Γ_top).verts ∪ (T.outerSubgraph arcChoice Γ_top).verts := by rw [hIO]; exact hv_lt
          exact Or.inl (hu.resolve_right (fun hO => Set.disjoint_left.mp hpart1' (Or.inr hrC) (Or.inl hO)))
      · dsimp only [D] at hq1 hq2 hql
        have hr_lt : r.1 < 4 * k - 1 := r.2
        apply hrad_ge_in_cl_top c q hql
        by_cases hr_last : r.1 + 1 = 4 * k - 1
        · have hfin : (⟨r.1 + 1, by omega⟩ : Fin (4 * k)) = ⟨4 * k - 1, by omega⟩ := Fin.ext hr_last
          rw [hfin] at hq1; have := ha01 ⟨4 * k - 1, by omega⟩ c; omega
        · have := hrad_ord ⟨r.1 + 1, by omega⟩ ⟨4 * k - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) c
          have := ha01 ⟨4 * k - 1, by omega⟩ c; have := ha01 ⟨r.1 + 1, by omega⟩ c; omega
      · exact (hnt htop).elim
      · dsimp only [D] at hq1 hq2 hql
        apply hrad_ge_in_cl_top (oldSel i) q hql
        have := hrad_ord ⟨0, h4k⟩ ⟨4 * k - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (oldSel i)
        have := ha01 ⟨0, h4k⟩ (oldSel i); have := ha01 ⟨4 * k - 1, by omega⟩ (oldSel i); omega
    exact Set.disjoint_left.mp hpart1_out.1 hcl (Or.inl hvO)
  have hQ'_cot : IsCoterminal (List.ofFn Q') (List.ofFn fun i : Fin (2 * k) => P (newSel i)) O_out := by
    have hO_sub := (T.inner_outer_partition hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded ⟨4 * k + 1, by omega⟩) (hN.avoids_center ⟨4 * k + 1, by omega⟩))
      (hN.separates ⟨4 * k + 1, by omega⟩)).2.1
    have hL_in_Q'_verts : ∀ i v, v ∈ (L i).verts → v ∈ (unionPaths (List.ofFn Q')).verts := by
      intro i v hv; obtain ⟨q, rfl | rfl⟩ := hcover_pair i
      · refine ⟨Q' q, List.mem_ofFn.mpr ⟨q, rfl⟩, ?_⟩
        have hmo := hQ_mid_ord q
        have hM_ne := (Path.subpath_isPathIn (hQ_path q).1 (le_of_lt hmo.1) (by omega)).1
        have hj1 : (L (pairA q)).last = (Q_mid q).first := by rw [(hL_ends _).2, hQ_mid_first]
        have hP1_ne : ((L (pairA q)).append (Q_mid q)).verts ≠ [] := by simp [Path.append, (hL_path _).1]
        have hLr_ne : (L (pairB q)).reverse.verts ≠ [] := List.reverse_ne_nil_iff.mpr (hL_path _).1
        have hj2 : ((L (pairA q)).append (Q_mid q)).last = (L (pairB q)).reverse.first := by
          rw [Path.append_last (hL_path _).1 hM_ne hj1, hQ_mid_last, Path.reverse_first (hL_path _).1, (hL_ends _).2]
        exact (Path.mem_append_verts_iff hP1_ne hLr_ne hj2 v).mpr
          (Or.inl ((Path.mem_append_verts_iff (hL_path _).1 hM_ne hj1 v).mpr (Or.inl hv)))
      · refine ⟨Q' q, List.mem_ofFn.mpr ⟨q, rfl⟩, ?_⟩
        have hmo := hQ_mid_ord q
        have hM_ne := (Path.subpath_isPathIn (hQ_path q).1 (le_of_lt hmo.1) (by omega)).1
        have hj1 : (L (pairA q)).last = (Q_mid q).first := by rw [(hL_ends _).2, hQ_mid_first]
        have hP1_ne : ((L (pairA q)).append (Q_mid q)).verts ≠ [] := by simp [Path.append, (hL_path _).1]
        have hLr_ne : (L (pairB q)).reverse.verts ≠ [] := List.reverse_ne_nil_iff.mpr (hL_path _).1
        have hj2 : ((L (pairA q)).append (Q_mid q)).last = (L (pairB q)).reverse.first := by
          rw [Path.append_last (hL_path _).1 hM_ne hj1, hQ_mid_last, Path.reverse_first (hL_path _).1, (hL_ends _).2]
        exact (Path.mem_append_verts_iff hP1_ne hLr_ne hj2 v).mpr (Or.inr (List.mem_reverse.mpr hv))
    have hL_in_Q'_edges : ∀ i e, e ∈ (L i).edges → e ∈ (unionPaths (List.ofFn Q')).edges := by
      intro i e he; obtain ⟨q, rfl | rfl⟩ := hcover_pair i
      · exact ⟨Q' q, List.mem_ofFn.mpr ⟨q, rfl⟩, (Path.mem_append_edges_iff _ _ e).mpr (Or.inl ((Path.mem_append_edges_iff _ _ e).mpr (Or.inl he)))⟩
      · exact ⟨Q' q, List.mem_ofFn.mpr ⟨q, rfl⟩, (Path.mem_append_edges_iff _ _ e).mpr (Or.inr (List.mem_reverse.mpr he))⟩
    have hQ_mid_not_Oout : ∀ q v, v ∈ (Q_mid q).verts → v ∉ O_out.verts := by
      intro q v hvM hvO
      have hmo := hQ_mid_ord q
      rcases (Path.mem_subpath_verts_iff (le_of_lt hmo.1) (by omega) v).mp hvM with ⟨pos_q, hpq1, hpq2, hpql, rfl⟩
      have hpart1_0 := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show (⟨0, hs_pos⟩ : Fin s) < ⟨4 * k + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
      have hO_anti := (hN.fullTrace_outer_anti arcChoice (show (⟨0, hs_pos⟩ : Fin s) ≤ ⟨4 * k + 1, by omega⟩ from Nat.zero_le _)).1
      exact hQ_mid_in_cl0 q pos_q hpq1 hpq2 hpql (hO_anti hvO) (fun hcl => Set.disjoint_left.mp hpart1_0 hcl (Or.inl hvO))
    constructor
    · ext v; constructor
      · rintro ⟨⟨Q'', hQ''_m, hvQ''⟩, hvO⟩
        rcases List.mem_ofFn.mp hQ''_m with ⟨q, rfl⟩
        have hv_Vcut : D.V_cut v := by
          rcases hQ'_mem q v hvQ'' with ha | hm' | hb
          · exact hL_Vcut _ v ha
          · exact (hQ_mid_not_Oout q v hm' hvO).elim
          · exact hL_Vcut _ v hb
        have hv_top : D.isTopV v := by by_contra hnt; exact hnot_top_not_Oout v hv_Vcut hnt hvO
        rcases hv_top with ⟨i, t, _, htl, rfl⟩
        exact ⟨⟨P (newSel i), List.mem_ofFn.mpr ⟨i, rfl⟩, List.getElem_mem htl⟩, hvO⟩
      · rintro ⟨⟨P', hP'_m, hvP'⟩, hvO⟩
        rcases List.mem_ofFn.mp hP'_m with ⟨i, rfl⟩
        rcases List.mem_iff_getElem.mp hvP' with ⟨t, ht, rfl⟩
        have ht_lt : t < a₀ ⟨4 * k - 1, by omega⟩ (newSel i) := by
          by_contra hge; exact Set.disjoint_left.mp hpart1_out.1 (hrad_ge_in_cl_top (newSel i) t ht (by omega)) (Or.inl hvO)
        obtain ⟨hlt, hveq⟩ := (D.stub_forced (hL_path i) (hL_ends i).1 (hL_ends i).2).1 t (le_of_lt ht_lt)
        exact ⟨hL_in_Q'_verts i _ (hveq ▸ List.getElem_mem hlt), hvO⟩
    · ext e; constructor
      · rintro ⟨⟨Q'', hQ''_m, heQ''⟩, heO⟩
        rcases List.mem_ofFn.mp hQ''_m with ⟨q, rfl⟩
        obtain ⟨helt, h1O, _⟩ := hO_sub.2 e heO
        have he_L : ∃ i : Fin (2 * k), e ∈ (L i).edges := by
          rcases (Path.mem_append_edges_iff _ _ e).mp heQ'' with h1 | h2
          · rcases (Path.mem_append_edges_iff _ _ e).mp h1 with ha | hm'
            · exact ⟨pairA q, ha⟩
            · exfalso
              rcases List.mem_iff_getElem.mp hm' with ⟨idx, hidx, rfl⟩
              have hmo := hQ_mid_ord q
              have hM_in := Path.subpath_isPathIn (hQ_path q).1 (le_of_lt hmo.1) (by omega)
              obtain ⟨_, _, hJ⟩ := hM_in.2.2.2.2 ⟨idx, hidx⟩
              have hEL : (Q_mid q).edges.length + 1 = (Q_mid q).verts.length := hM_in.2.2.1
              rw [List.getD_eq_getElem _ _ (by omega : idx < (Q_mid q).verts.length),
                  List.getD_eq_getElem _ _ (by omega : idx + 1 < (Q_mid q).verts.length)] at hJ
              rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hQ_mid_not_Oout q _ (List.getElem_mem _) (h1 ▸ h1O)
          · exact ⟨pairB q, List.mem_reverse.mp h2⟩
        rcases he_L with ⟨i, heLi⟩
        rcases List.mem_iff_getElem.mp heLi with ⟨idx, hidx, rfl⟩
        obtain ⟨hlt', ⟨_, he_cut⟩, _⟩ := (hL_path i).2.2.2.2 ⟨idx, hidx⟩
        have hv1_top : D.isTopV (S.graph.edge ⟨(L i).edges[idx]'hidx, hlt'⟩).1 := by
          by_contra hnt; exact hnot_top_not_Oout _ (D.mem_V_cut_of_mem_E_cut _ he_cut _ (Or.inl rfl)) hnt h1O
        have he_top := D.mem_E_top_of_mem_E_cut_of_isTopV he_cut hv1_top (Or.inl rfl)
        rcases Finset.mem_biUnion.mp he_top with ⟨j, _, hje⟩
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hje
        rcases hje with ⟨q', hq'_r, heq⟩
        have hq'_lt := Finset.mem_range.mp hq'_r
        dsimp only [D] at hq'_lt
        have heq_val : (L i).edges[idx]'hidx = (P (newSel j)).edges[q']'(by
            have := ha01 ⟨4 * k - 1, by omega⟩ (newSel j); have := ha1lt ⟨4 * k - 1, by omega⟩ (newSel j)
            have := (hP_orth (newSel j)).1.1.2.2.1; omega) := (congrArg Fin.val heq).symm
        exact ⟨⟨P (newSel j), List.mem_ofFn.mpr ⟨j, rfl⟩, heq_val ▸ List.getElem_mem _⟩, heO⟩
      · rintro ⟨⟨P', hP'_m, heP'⟩, heO⟩
        rcases List.mem_ofFn.mp hP'_m with ⟨i, rfl⟩
        rcases List.mem_iff_getElem.mp heP' with ⟨t, ht, rfl⟩
        obtain ⟨_, h1O, h2O⟩ := hO_sub.2 _ heO
        have hEL := (hP_orth (newSel i)).1.1.2.2.1
        have hJr := ((hP_orth (newSel i)).1.1.2.2.2.2 ⟨t, ht⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : t < (P (newSel i)).verts.length),
            List.getD_eq_getElem _ _ (by omega : t + 1 < (P (newSel i)).verts.length)] at hJr
        have ht1_O : (P (newSel i)).verts[t + 1]'(by omega) ∈ O_out.verts := by
          rcases hJr with ⟨_, b2⟩ | ⟨b1, _⟩; exact b2 ▸ h2O; exact b1 ▸ h1O
        have ht_lt : t < a₀ ⟨4 * k - 1, by omega⟩ (newSel i) := by
          by_contra hge
          exact Set.disjoint_left.mp hpart1_out.1 (hrad_ge_in_cl_top (newSel i) (t + 1) (by omega) (by omega)) (Or.inl ht1_O)
        obtain ⟨hlt, heeq⟩ := (D.stub_forced (hL_path i) (hL_ends i).1 (hL_ends i).2).2 t ht_lt
        exact ⟨hL_in_Q'_edges i _ (heeq ▸ List.getElem_mem hlt), heO⟩
  exact ⟨Q', hQ'_path, hQ'_disj, hQ'_ends, hQ'_cot⟩

public section

/-- **`[KTW, Lemma 4.6]` / Claim 10.B ("Rotate specified ends", Section 10).**
In a cylinder with at least `4k + 2` cycles (`k ≥ 1`) and `m ≥ 4k` pairwise vertex-disjoint
orthogonal radial paths `P`, let `Q` be a linkage of `k` pairwise vertex-disjoint proper society
paths realizing a pairing `(pairA, pairB)` on `2k` cyclically ordered radial ends `oldSel`,
coterminal with `fun i => P (oldSel i)` at the first cycle `C_1` (0-indexed `0`). Then for any `2k`
distinct radial ends `newSel` in cyclic order, there is a linkage `Q'` of `k` pairwise
vertex-disjoint proper society paths realizing the same cyclically indexed pairing `(pairA, pairB)`
on `newSel`, coterminal with `fun i => P (newSel i)` at the `(4k + 2)`nd cycle `C_{4k+2}` (0-indexed
`4k + 1`).
-/
theorem ktw_lemma_4_6 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {k : ℕ} (hk : 1 ≤ k) (hs : 4 * k + 2 ≤ s)
    {m : ℕ} (hm : 4 * k ≤ m) (P : Fin m → Path)
    (hP_orth : ∀ c : Fin m, T.IsOrthogonal arcChoice (by omega)
      (fun r => T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    (oldSel newSel : Fin (2 * k) → Fin m)
    (hold_cyc : CyclicSublist (List.ofFn fun i : Fin (2 * k) => (P (oldSel i)).first) S.sites)
    (hnew_cyc : CyclicSublist (List.ofFn fun i : Fin (2 * k) => (P (newSel i)).first) S.sites)
    (Q : Fin k → Path) (pairA pairB : Fin k → Fin (2 * k))
    (hpair_ne : ∀ q : Fin k, pairA q ≠ pairB q)
    (hQ_path : ∀ q : Fin k,
      (Q q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ (Q q).inner, v ∉ S.sites)
    (hQ_disj : ∀ q₁ q₂ : Fin k, q₁ ≠ q₂ →
      Disjoint {v | v ∈ (Q q₁).verts} {v | v ∈ (Q q₂).verts})
    (hQ_ends : ∀ q : Fin k,
      (Q q).first = (P (oldSel (pairA q))).first ∧ (Q q).last = (P (oldSel (pairB q))).first)
    (hQ_cot : IsCoterminal (List.ofFn Q) (List.ofFn fun i : Fin (2 * k) => P (oldSel i))
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, by omega⟩) (hN.avoids_center ⟨0, by omega⟩)))) :
    ∃ Q' : Fin k → Path,
      (∀ q : Fin k,
        (Q' q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
        ∀ v ∈ (Q' q).inner, v ∉ S.sites) ∧
      (∀ q₁ q₂ : Fin k, q₁ ≠ q₂ →
        Disjoint {v | v ∈ (Q' q₁).verts} {v | v ∈ (Q' q₂).verts}) ∧
      (∀ q : Fin k,
        (Q' q).first = (P (newSel (pairA q))).first ∧ (Q' q).last = (P (newSel (pairB q))).first) ∧
      IsCoterminal (List.ofFn Q') (List.ofFn fun i : Fin (2 * k) => P (newSel i))
        (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨4 * k + 1, by omega⟩) (hN.avoids_center ⟨4 * k + 1, by omega⟩))) := by
  have hm_pos : 0 < m := by omega
  have hk2 : 0 < 2 * k := by omega
  have hf_inj : Function.Injective (fun c : Fin m => (P c).first) := fun c₁ c₂ heq => by
    by_contra hne
    have hmem : ∀ c : Fin m, (P c).first ∈ (P c).verts := fun c => by
      have hp := List.length_pos_of_ne_nil (hP_orth c).1.1.1
      have hf : (P c).verts[0]'hp = (P c).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl
      exact hf ▸ List.getElem_mem hp
    have hfeq : (P c₁).first = (P c₂).first := heq
    exact Set.disjoint_left.mp (hP_disj c₁ c₂ hne) (hmem c₁) (hfeq ▸ hmem c₂)
  obtain ⟨ord, hord0, hord_cyc, hord_mono⟩ :=
    cyclicSort_distinct hS.2.1 hm_pos (fun c => (P c).first) hf_inj (fun c => (hP_orth c).1.2.1)
      (newSel ⟨0, hk2⟩)
  let P_ord : Fin m → Path := fun c => P (ord c)
  let oldSel' : Fin (2 * k) → Fin m := fun i => ord.symm (oldSel i)
  let newSel' : Fin (2 * k) → Fin m := fun i => ord.symm (newSel i)
  have hnew0' : newSel' ⟨0, hk2⟩ = ⟨0, hm_pos⟩ := by
    dsimp only [newSel']; rw [← hord0, ord.symm_apply_apply]
  have hnew_mono' : ∀ i j : Fin (2 * k), i < j → newSel' i < newSel' j := by
    intro i j hij
    have hm' := hord_mono hk2 newSel hnew_cyc i j hij
    have hd0 : (ord.symm (newSel ⟨0, hk2⟩)).1 = 0 := congrArg Fin.val hnew0'
    simp only [hd0, Nat.sub_zero, Nat.add_mod_right,
        Nat.mod_eq_of_lt (ord.symm (newSel i)).2, Nat.mod_eq_of_lt (ord.symm (newSel j)).2] at hm'
    exact hm'
  have hold_mono' : let d := (oldSel' ⟨0, hk2⟩).1
      ∀ i j : Fin (2 * k), i < j →
        ((oldSel' i).1 + m - d) % m < ((oldSel' j).1 + m - d) % m :=
    hord_mono hk2 oldSel hold_cyc
  have hP_ord_old : ∀ i, P_ord (oldSel' i) = P (oldSel i) := fun i => by simp [P_ord, oldSel']
  have hP_ord_new : ∀ i, P_ord (newSel' i) = P (newSel i) := fun i => by simp [P_ord, newSel']
  have hres := T.ktw_lemma_4_6_core hS hR hCyl arcChoice hN hk hs hm P_ord
    (fun c => hP_orth (ord c))
    (fun c₁ c₂ hne => hP_disj (ord c₁) (ord c₂) (fun h => hne (ord.injective h)))
    hord_cyc oldSel' newSel' hnew0' hnew_mono' hold_mono'
    Q pairA pairB hpair_ne hQ_path hQ_disj
    (fun q => by simpa only [hP_ord_old] using hQ_ends q)
    (by simpa only [hP_ord_old] using hQ_cot)
  simpa only [hP_ord_new] using hres

end

end TracedMap

public section

end

end MinorDecomp
