/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107BandData
public import MinorDecomp.Nest.Lemma107Layers
public import MinorDecomp.Nest.ChildMapLemmas
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Row 4 Uniqueness Lemma & Deterministic Level-Cycle Splicing / Tracing (Lemma 10.7)

Pure mathematical definitions and correctness theorems for the level-cycle and tracing half of
the band-layers step of **Lemma 10.7** (`lem:band-step` of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)):

1. **Row 4 Uniqueness Lemma (`trace_onCycle_unique`, `bandSphere_masks_unique`):** proves
   explicitly that ANY two simple map cycles `Γ₁, Γ₂` meeting `Γ_cyc`, `Γ_len` (`≥ 3`), `Γ_lab`,
   `Γ_nodes`, and `PieceChordMatch` for a level cycle `D` have identical `M.OnCycle` and
   `M.SameFaceSide` predicates, and therefore identical `insideV`, `insideE`, `coreV`, and `coreE`.
2. **Level-cycle splicing (`spliceCycleDet`)** matching
   `Path.subpath`, `cycleArcPath`, and `gluePathsToCycle` (`Nest/Lemma107Layers.lean`).
3. **Deterministic chord-cycle tracer (`traceCycleNodeIdxs`, `traceCycleDet`,
   `traceCycleDet_spec`)** producing a concrete traced cycle `Γ_det` whose `OnCycle` and
   `onChosenSide` predicates coincide with ANY `BandSphere` trace `Γ` for `D`.
-/

namespace MinorDecomp

/-! ## 1. Row 4 Uniqueness Lemma: Trace Equivalence and Mask Uniqueness -/

section TraceUniqueness

private lemma cycle_arc_stays_in_cell {G : Graph} {M : NodeMap} {cs : List Cell}
    (hcell_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_sh : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ v ∈ cs[k₁].verts, v ∈ cs[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin cs.length, e ∈ cs[k].edges)
    {a b : Fin D.verts.length} (hab : a ≠ b)
    (hmid : ∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1) →
      ¬ M.IsNode (D.verts[(a.1 + d) % D.verts.length]'(Nat.mod_lt _ hD.1)))
    {k : Fin cs.length} (he0 : D.edges[a.1]'(hD.2.1.symm ▸ a.2) ∈ cs[k].edges) :
    D.verts[a] ∈ cs[k].verts ∧ D.verts[b] ∈ cs[k].verts := by
  let L := D.verts.length
  let dist := if a.1 < b.1 then b.1 - a.1 else b.1 + L - a.1
  have hdist_pos : 0 < dist := by
    dsimp [dist, L]; split_ifs <;> have := a.2 <;> have := b.2 <;> wr_omega
  have hdist_lt : dist < L := by
    dsimp [dist, L]; split_ifs with h
    · have := b.2; wr_omega
    · have : a.1 ≠ b.1 := fun heq => hab (Fin.ext heq)
      have := a.2; have := b.2; wr_omega
  have hmod_b : (a.1 + dist) % L = b.1 := by
    dsimp [dist]; split_ifs with h
    · rw [show a.1 + (b.1 - a.1) = b.1 by wr_omega, Nat.mod_eq_of_lt b.2]
    · rw [show a.1 + (b.1 + L - a.1) = b.1 + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  have hedge_verts : ∀ (j : ℕ) (hj : j < L) (k' : Fin cs.length),
      D.edges[j]'(hD.2.1.symm ▸ hj) ∈ cs[k'].edges →
      D.verts[j]'hj ∈ cs[k'].verts ∧ D.verts[(j + 1) % L]'(Nat.mod_lt _ hD.1) ∈ cs[k'].verts := by
    intro j hj k' hej
    obtain ⟨hlt, h1, h2⟩ := hcell_edges cs[k'] (List.getElem_mem k'.2) _ hej
    have hJ := hD.edge_joins ⟨j, hD.2.1.symm ▸ hj⟩
    have heq : G.edge ⟨D.edges[j]'(hD.2.1.symm ▸ hj), hlt⟩ =
        G.edge ⟨D.edges[(⟨j, hD.2.1.symm ▸ hj⟩ : Fin D.edges.length)], hD.edge_lt _⟩ := rfl
    rw [heq] at h1 h2
    rcases hJ with ⟨hva, hvb⟩ | ⟨hva, hvb⟩
    · exact ⟨hva ▸ h1, hvb ▸ h2⟩
    · exact ⟨hvb ▸ h2, hva ▸ h1⟩
  have hstay : ∀ d < dist, D.edges[(a.1 + d) % L]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1) ∈ cs[k].edges := by
    intro d
    induction d with
    | zero =>
      intro _
      have ha0 : (a.1 + 0) % L = a.1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt a.2]
      exact (show D.edges[(a.1 + 0) % L]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1) =
        D.edges[a.1]'(hD.2.1.symm ▸ a.2) by congr 1) ▸ he0
    | succ d ih =>
      intro hd
      have hed := ih (by wr_omega)
      have hv_in_k : D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hD.1) ∈ cs[k].verts := by
        have h2 := (hedge_verts ((a.1 + d) % L) (Nat.mod_lt _ hD.1) k hed).2
        have hmod : ((a.1 + d) % L + 1) % L = (a.1 + (d + 1)) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [hmod] using h2
      obtain ⟨k', hk'⟩ := hD_cov (D.edges[(a.1 + (d + 1)) % L]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1))
        (List.getElem_mem _)
      have hv_in_k' : D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hD.1) ∈ cs[k'].verts :=
        (hedge_verts ((a.1 + (d + 1)) % L) (Nat.mod_lt _ hD.1) k' hk').1
      by_cases hkk' : k' = k
      · exact hkk' ▸ hk'
      · exact absurd (hcell_sh k' k hkk' _ hv_in_k' hv_in_k) (hmid (d + 1) (by wr_omega) hd)
  have hfirst := (hedge_verts a.1 a.2 k he0).1
  have hlast_e := hstay (dist - 1) (by wr_omega)
  have hlast := (hedge_verts ((a.1 + (dist - 1)) % L) (Nat.mod_lt _ hD.1) k hlast_e).2
  have hmod_last : ((a.1 + (dist - 1)) % L + 1) % L = b.1 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.1 + (dist - 1) + 1 = a.1 + dist by wr_omega,
      hmod_b]
  exact ⟨hfirst, by simpa [hmod_last] using hlast⟩

private lemma nodeIdxs_mid_not_node {G : Graph} {M : NodeMap} {D : Cycle} (hD : D.IsCycleIn G)
    (nodeIdxs : List (Fin D.verts.length)) (hK2 : 2 ≤ nodeIdxs.length)
    (hmono : ∀ i j : Fin nodeIdxs.length, i < j → (nodeIdxs[i]).1 < (nodeIdxs[j]).1)
    (hcomp : ∀ q : Fin D.verts.length, M.IsNode D.verts[q] → q ∈ nodeIdxs)
    (t : Fin nodeIdxs.length) :
    let a := nodeIdxs[t]
    let b := nodeIdxs[(t.1 + 1) % nodeIdxs.length]'(Nat.mod_lt _ (by wr_omega))
    ∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1) →
      ¬ M.IsNode (D.verts[(a.1 + d) % D.verts.length]'(Nat.mod_lt _ hD.1)) := by
  have hKpos : 0 < nodeIdxs.length := by wr_omega
  intro a b d hd1 hd2 hnode
  let q : Fin D.verts.length := ⟨(a.1 + d) % D.verts.length, Nat.mod_lt _ hD.1⟩
  have hq_mem : q ∈ nodeIdxs := hcomp q hnode
  obtain ⟨r, hr, hqr⟩ := List.mem_iff_getElem.mp hq_mem
  have hqr_val : (nodeIdxs[r]'hr).1 = (a.1 + d) % D.verts.length := congrArg Fin.val hqr
  by_cases htlast : t.1 + 1 < nodeIdxs.length
  · have hb_eq : b = nodeIdxs[t.1 + 1]'htlast := by
      dsimp [b]; congr 1; exact Nat.mod_eq_of_lt htlast
    have hab_lt : a.1 < b.1 := hb_eq ▸ hmono t ⟨t.1 + 1, htlast⟩ (by simp [Fin.lt_def])
    have hd_lt : d < b.1 - a.1 := by simpa [hab_lt] using hd2
    have hq_val : (a.1 + d) % D.verts.length = a.1 + d := Nat.mod_eq_of_lt (by have := b.2; wr_omega)
    have h1 : (nodeIdxs[t]).1 < (nodeIdxs[r]'hr).1 := by rw [hqr_val, hq_val]; dsimp [a]; wr_omega
    have h2 : (nodeIdxs[r]'hr).1 < (nodeIdxs[t.1 + 1]'htlast).1 := by
      rw [hqr_val, hq_val, ← hb_eq]; wr_omega
    have hr_gt : t.1 < r := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
      · exact Nat.lt_irrefl _ h1
      · exact Nat.lt_asymm h1 (hmono ⟨r, hr⟩ t hlt)
    have hr_lt : r < t.1 + 1 := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · exact Nat.lt_irrefl _ h2
      · exact Nat.lt_asymm h2 (hmono ⟨t.1 + 1, htlast⟩ ⟨r, hr⟩ hlt)
    wr_omega
  · have ht_eq : t.1 + 1 = nodeIdxs.length := by wr_omega
    have hb_eq : b = nodeIdxs[0]'hKpos := by dsimp [b]; congr 1; rw [ht_eq, Nat.mod_self]
    have hba_lt : b.1 < a.1 := hb_eq ▸ hmono ⟨0, hKpos⟩ t (by simp [Fin.lt_def]; wr_omega)
    have hnot_lt : ¬ a.1 < b.1 := by wr_omega
    have hd_lt : d < b.1 + D.verts.length - a.1 := by simpa [hnot_lt] using hd2
    have hr_ge0 : (nodeIdxs[0]'hKpos).1 ≤ (nodeIdxs[r]'hr).1 := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact le_rfl
      · exact le_of_lt (hmono ⟨0, hKpos⟩ ⟨r, hr⟩ (by simp [Fin.lt_def]; wr_omega))
    have hr_let : (nodeIdxs[r]'hr).1 ≤ a.1 := by
      by_cases hrt : r = t.1
      · subst hrt; exact le_rfl
      · exact le_of_lt (hmono ⟨r, hr⟩ t (by simp [Fin.lt_def]; wr_omega))
    by_cases hwrap : a.1 + d < D.verts.length
    · have hq_val : (a.1 + d) % D.verts.length = a.1 + d := Nat.mod_eq_of_lt hwrap
      rw [hq_val] at hqr_val; wr_omega
    · have hq_val : (a.1 + d) % D.verts.length = a.1 + d - D.verts.length := by
        have haL : a.1 < D.verts.length := a.2
        have hbL : b.1 < D.verts.length := b.2
        conv_lhs => rw [show a.1 + d = (a.1 + d - D.verts.length) + D.verts.length by wr_omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      rw [hq_val] at hqr_val; rw [hb_eq] at hba_lt hd_lt; wr_omega

private lemma nodeIdxs_chords_disj {G : Graph} {M : NodeMap} {cs : List Cell}
    (refs : ∀ k : Fin cs.length, CellRefinement M cs[k])
    (hcell_chords : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ a ∈ cs[k₁].ports, ∀ b ∈ cs[k₁].ports, a ≠ b →
      ∀ a' ∈ cs[k₂].ports, ∀ b' ∈ cs[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs k₁).chord a b) ((refs k₂).chord a' b'))
    {D : Cycle} (hD : D.IsCycleIn G)
    (nodeIdxs : List (Fin D.verts.length)) (hK3 : 3 ≤ nodeIdxs.length)
    (hidx_inj : Function.Injective fun t : Fin nodeIdxs.length => nodeIdxs[t])
    (kOf : Fin nodeIdxs.length → Fin cs.length)
    (hch_ports : ∀ t : Fin nodeIdxs.length,
      let nxt : Fin nodeIdxs.length := ⟨(t.1 + 1) % nodeIdxs.length, Nat.mod_lt _ (by wr_omega)⟩
      D.verts[nodeIdxs[t]] ∈ cs[kOf t].ports ∧ D.verts[nodeIdxs[nxt]] ∈ cs[kOf t].ports ∧
      D.verts[nodeIdxs[t]] ≠ D.verts[nodeIdxs[nxt]]) :
    let nxt (t : Fin nodeIdxs.length) : Fin nodeIdxs.length :=
      ⟨(t.1 + 1) % nodeIdxs.length, Nat.mod_lt _ (by wr_omega)⟩
    ∀ s t : Fin nodeIdxs.length, s ≠ t →
      ¬ M.SameEdge
        ((refs (kOf s)).chord D.verts[nodeIdxs[s]] D.verts[nodeIdxs[nxt s]])
        ((refs (kOf t)).chord D.verts[nodeIdxs[t]] D.verts[nodeIdxs[nxt t]]) := by
  intro nxt s t hst hse
  obtain ⟨has, hbs, habs⟩ := hch_ports s
  obtain ⟨hat, hbt, habt⟩ := hch_ports t
  have hch_eq : ∀ {k₁ k₂ : Fin cs.length}, k₁ = k₂ → ∀ a b : ℕ,
      (refs k₁).chord a b = (refs k₂).chord a b := by rintro k _ rfl a b; rfl
  have hport_eq : ∀ {k₁ k₂ : Fin cs.length}, k₁ = k₂ → cs[k₁].ports = cs[k₂].ports := by
    rintro k _ rfl; rfl
  by_cases hk : kOf s = kOf t
  · have hse' : M.SameEdge
        ((refs (kOf s)).chord D.verts[nodeIdxs[s]] D.verts[nodeIdxs[nxt s]])
        ((refs (kOf s)).chord D.verts[nodeIdxs[t]] D.verts[nodeIdxs[nxt t]]) := by
      simpa only [hch_eq hk] using hse
    have hat' : D.verts[nodeIdxs[t]] ∈ cs[kOf s].ports := (hport_eq hk).symm ▸ hat
    have hbt' : D.verts[nodeIdxs[nxt t]] ∈ cs[kOf s].ports := (hport_eq hk).symm ▸ hbt
    have hpair := ((refs (kOf s)).chord_sameEdge_iff _ has _ hbs habs _ hat' _ hbt' habt).mp hse'
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hst (hidx_inj (Fin.ext ((List.Nodup.getElem_inj_iff hD.2.2.1).mp h1)))
    · have hs_eq : s = nxt t := hidx_inj (Fin.ext ((List.Nodup.getElem_inj_iff hD.2.2.1).mp h1))
      have ht_eq : nxt s = t := hidx_inj (Fin.ext ((List.Nodup.getElem_inj_iff hD.2.2.1).mp h2))
      have h1v : s.1 = (t.1 + 1) % nodeIdxs.length := congrArg Fin.val hs_eq
      have h2v : (s.1 + 1) % nodeIdxs.length = t.1 := congrArg Fin.val ht_eq
      have hmod : (t.1 + 2) % nodeIdxs.length = t.1 := by
        have hstep : ((t.1 + 1) % nodeIdxs.length + 1) % nodeIdxs.length =
            (t.1 + 2) % nodeIdxs.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [← hstep, ← h1v, h2v]
      by_cases ht2 : t.1 + 2 < nodeIdxs.length
      · rw [Nat.mod_eq_of_lt ht2] at hmod; wr_omega
      · conv_lhs at hmod =>
          rw [show t.1 + 2 = (t.1 + 2 - nodeIdxs.length) + nodeIdxs.length by wr_omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hmod; wr_omega
  · exact hcell_chords (kOf s) (kOf t) hk _ has _ hbs habs _ hat _ hbt habt hse

private lemma trace_onCycle_unique_core {G : Graph} {M : NodeMap} (hM : M.IsValid)
    {cs : List Cell} (refs : ∀ k : Fin cs.length, CellRefinement M cs[k])
    (hcell_chords : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ a ∈ cs[k₁].ports, ∀ b ∈ cs[k₁].ports, a ≠ b →
      ∀ a' ∈ cs[k₂].ports, ∀ b' ∈ cs[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs k₁).chord a b) ((refs k₂).chord a' b'))
    (hcell_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ → ∀ e, e ∈ cs[k₁].edges → e ∉ cs[k₂].edges)
    (hcell_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ v ∈ cs[k₁].verts, v ∈ cs[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin cs.length, e ∈ cs[k].edges)
    {Γ₁ Γ₂ : List (Fin M.F)}
    (hΓ₁ : M.IsCycle Γ₁) (hlen_eq : Γ₁.length = Γ₂.length)
    (hΓ₁_len : 3 ≤ Γ₁.length)
    (hΓ₁_match : PieceChordMatch G M cs refs D Γ₁)
    (hΓ₂_match : PieceChordMatch G M cs refs D Γ₂)
    (nodeIdxs : List (Fin D.verts.length))
    (hidx_len : nodeIdxs.length = Γ₁.length)
    (hidx_mono : ∀ i j : Fin nodeIdxs.length, i < j → (nodeIdxs[i]).1 < (nodeIdxs[j]).1)
    (hidx_isNode : ∀ t : Fin nodeIdxs.length, M.IsNode D.verts[nodeIdxs[t]])
    (hidx_comp : ∀ q : Fin D.verts.length, M.IsNode D.verts[q] → q ∈ nodeIdxs) :
    (∀ z : Fin M.F, M.OnCycle Γ₁ z ↔ M.OnCycle Γ₂ z) ∧
    (∀ a b : Fin M.F, M.SameFaceSide Γ₁ a b ↔ M.SameFaceSide Γ₂ a b) := by
  classical
  have hK3 : 3 ≤ nodeIdxs.length := by wr_omega
  have hKpos : 0 < nodeIdxs.length := by wr_omega
  have hidx_inj : Function.Injective (fun t : Fin nodeIdxs.length => nodeIdxs[t]) := fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact Nat.ne_of_lt (hidx_mono i j h) (congrArg Fin.val hij)
    · exact Nat.ne_of_lt (hidx_mono j i h) (congrArg Fin.val hij.symm)
  have hmid_not := nodeIdxs_mid_not_node hD nodeIdxs (by wr_omega) hidx_mono hidx_comp
  have hcells_cov_unique : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ k : Fin cs.length, e ∈ cs[k].edges ∧ ∀ k' : Fin cs.length, e ∈ cs[k'].edges → k' = k := by
    rintro e ⟨c, hc, he⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    refine ⟨⟨k, hk⟩, he, fun k' hk' => ?_⟩
    by_contra hne; exact hcell_edisj ⟨k, hk⟩ k' (Ne.symm hne) e he hk'
  have hD_cov' : ∀ e ∈ D.edges, ∃ c ∈ cs, e ∈ c.edges := fun e he => by
    obtain ⟨k, hk⟩ := hD_cov e he; exact ⟨cs[k], List.getElem_mem k.2, hk⟩
  have hcm₁ := cycle_chord_match_of_pieces hM refs hcell_edges hcells_cov_unique hcell_np hcell_sh hD hD_cov' hΓ₁_match
  have hcm₂ := cycle_chord_match_of_pieces hM refs hcell_edges hcells_cov_unique hcell_np hcell_sh hD hD_cov' hΓ₂_match
  have hcell_of : ∀ t : Fin nodeIdxs.length, ∃ k : Fin cs.length,
      D.edges[(nodeIdxs[t]).1]'(by rw [hD.2.1]; exact (nodeIdxs[t]).2) ∈ cs[k].edges := fun t =>
    hD_cov _ (List.getElem_mem _)
  let kOf (t : Fin nodeIdxs.length) : Fin cs.length := (hcell_of t).choose
  have hkOf_mem : ∀ t : Fin nodeIdxs.length,
      D.edges[(nodeIdxs[t]).1]'(by rw [hD.2.1]; exact (nodeIdxs[t]).2) ∈ cs[kOf t].edges :=
    fun t => (hcell_of t).choose_spec
  let nxt (t : Fin nodeIdxs.length) : Fin nodeIdxs.length :=
    ⟨(t.1 + 1) % nodeIdxs.length, Nat.mod_lt _ hKpos⟩
  have hne_nxt : ∀ t : Fin nodeIdxs.length, nodeIdxs[t] ≠ nodeIdxs[nxt t] := fun t heq => by
    have h2 : t.1 = (t.1 + 1) % nodeIdxs.length := congrArg Fin.val (hidx_inj heq)
    by_cases ht : t.1 + 1 < nodeIdxs.length
    · rw [Nat.mod_eq_of_lt ht] at h2; wr_omega
    · rw [show t.1 + 1 = nodeIdxs.length by wr_omega, Nat.mod_self] at h2; wr_omega
  let ch (t : Fin nodeIdxs.length) : Fin M.F :=
    (refs (kOf t)).chord D.verts[nodeIdxs[t]] D.verts[nodeIdxs[nxt t]]
  have hch_on1 : ∀ t : Fin nodeIdxs.length, M.OnCycle Γ₁ (ch t) := fun t =>
    hcm₁ (nodeIdxs[t]) (nodeIdxs[nxt t]) (hne_nxt t) (hidx_isNode t) (hidx_isNode (nxt t))
      (hmid_not t) (kOf t) (hkOf_mem t)
  have hch_on2 : ∀ t : Fin nodeIdxs.length, M.OnCycle Γ₂ (ch t) := fun t =>
    hcm₂ (nodeIdxs[t]) (nodeIdxs[nxt t]) (hne_nxt t) (hidx_isNode t) (hidx_isNode (nxt t))
      (hmid_not t) (kOf t) (hkOf_mem t)
  have hch_ports : ∀ t : Fin nodeIdxs.length,
      D.verts[nodeIdxs[t]] ∈ cs[kOf t].ports ∧ D.verts[nodeIdxs[nxt t]] ∈ cs[kOf t].ports ∧
      D.verts[nodeIdxs[t]] ≠ D.verts[nodeIdxs[nxt t]] := fun t => by
    obtain ⟨haV, hbV⟩ := cycle_arc_stays_in_cell hcell_edges hcell_sh hD hD_cov
      (hne_nxt t) (hmid_not t) (hkOf_mem t)
    refine ⟨hcell_np _ (List.getElem_mem _) _ haV (hidx_isNode t),
      hcell_np _ (List.getElem_mem _) _ hbV (hidx_isNode (nxt t)), fun h => hne_nxt t ?_⟩
    exact Fin.ext ((List.Nodup.getElem_inj_iff hD.2.2.1).mp h)
  have hch_disj := nodeIdxs_chords_disj refs hcell_chords hD nodeIdxs hK3 hidx_inj kOf hch_ports
  have hex : ∀ t : Fin nodeIdxs.length, ∃ i : Fin Γ₁.length, M.SameEdge Γ₁[i] (ch t) := fun t => by
    obtain ⟨c, hc, hse⟩ := hch_on1 t
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨⟨i, hi⟩, hse⟩
  let φ : Fin nodeIdxs.length → Fin Γ₁.length := fun t => (hex t).choose
  have hφ_se : ∀ t : Fin nodeIdxs.length, M.SameEdge Γ₁[φ t] (ch t) := fun t => (hex t).choose_spec
  have hφ_inj : Function.Injective φ := fun s t heq => by
    by_contra hne
    have hΓeq : Γ₁[φ s] = Γ₁[φ t] := congrArg (fun i : Fin Γ₁.length => Γ₁[i]) heq
    exact hch_disj s t hne ((hφ_se s).symm.trans (hΓeq ▸ hφ_se t))
  let ψ : Fin nodeIdxs.length → Fin nodeIdxs.length := fun t => (finCongr hidx_len).symm (φ t)
  have hψ_surj : Function.Surjective ψ :=
    Finite.injective_iff_surjective.mp ((finCongr hidx_len).symm.injective.comp hφ_inj)
  have hsub : ∀ c ∈ Γ₁, M.OnCycle Γ₂ c := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨t, ht⟩ := hψ_surj ((finCongr hidx_len).symm ⟨i, hi⟩)
    have hφt : φ t = ⟨i, hi⟩ := (finCongr hidx_len).symm.injective ht
    have hse1 : M.SameEdge (Γ₁[i]'hi) (ch t) := by
      have : Γ₁[φ t] = Γ₁[i]'hi := congrArg (fun j : Fin Γ₁.length => Γ₁[j]) hφt
      exact this ▸ hφ_se t
    obtain ⟨d, hd, hse2⟩ := hch_on2 t
    exact ⟨d, hd, hse2.trans hse1.symm⟩
  have honC := Map.onCycle_iff_of_subset_eq_len hΓ₁ hlen_eq hsub
  exact ⟨honC, Map.sameFaceSide_iff_of_onCycle_iff honC⟩

public section

/-- **Row 4 Uniqueness Lemma (trace equivalence):** any two simple map cycles `Γ₁, Γ₂` meeting
`Γ_cyc`, `Γ_len` (`3 ≤ Γ₁.length`), `Γ_lab`, `Γ_nodes`, and `PieceChordMatch` for a level cycle
`D` have the exact same `M.OnCycle` and `M.SameFaceSide` predicates. -/
theorem trace_onCycle_unique {G : Graph} {M : NodeMap} (hM : M.IsValid)
    {cs : List Cell} (refs : ∀ k : Fin cs.length, CellRefinement M cs[k])
    (hcell_chords : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ a ∈ cs[k₁].ports, ∀ b ∈ cs[k₁].ports, a ≠ b →
      ∀ a' ∈ cs[k₂].ports, ∀ b' ∈ cs[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs k₁).chord a b) ((refs k₂).chord a' b'))
    (hcell_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ → ∀ e, e ∈ cs[k₁].edges → e ∉ cs[k₂].edges)
    (hcell_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ v ∈ cs[k₁].verts, v ∈ cs[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin cs.length, e ∈ cs[k].edges)
    {Γ₁ Γ₂ : List (Fin M.F)}
    (hΓ₁ : M.IsCycle Γ₁) (hΓ₂ : M.IsCycle Γ₂)
    (hΓ₁_len : 3 ≤ Γ₁.length)
    (hΓ₁_lab : ∀ c ∈ Γ₁, ∃ v, M.lab c = some v)
    (hΓ₂_lab : ∀ c ∈ Γ₂, ∃ v, M.lab c = some v)
    (hΓ₁_nodes : ∀ v, (∃ c ∈ Γ₁, M.lab c = some v) ↔ v ∈ D.verts ∧ M.IsNode v)
    (hΓ₂_nodes : ∀ v, (∃ c ∈ Γ₂, M.lab c = some v) ↔ v ∈ D.verts ∧ M.IsNode v)
    (hΓ₁_match : PieceChordMatch G M cs refs D Γ₁)
    (hΓ₂_match : PieceChordMatch G M cs refs D Γ₂) :
    (∀ z : Fin M.F, M.OnCycle Γ₁ z ↔ M.OnCycle Γ₂ z) ∧
    (∀ a b : Fin M.F, M.SameFaceSide Γ₁ a b ↔ M.SameFaceSide Γ₂ a b) := by
  classical
  let _ := Classical.decPred M.IsNode
  have hlen₁ := NodeMap.cycle_length_eq_filter_nodes hM hΓ₁ hΓ₁_lab hD.2.2.1 hΓ₁_nodes
  have hlen₂ := NodeMap.cycle_length_eq_filter_nodes hM hΓ₂ hΓ₂_lab hD.2.2.1 hΓ₂_nodes
  let nodeIdxs : List (Fin D.verts.length) :=
    (List.finRange D.verts.length).filter fun idx => decide (M.IsNode D.verts[idx])
  have hidx_len : nodeIdxs.length = Γ₁.length := by
    have hmap : nodeIdxs.map (fun idx : Fin D.verts.length => D.verts[idx]) =
        D.verts.filter (fun v => decide (M.IsNode v)) := by
      have h1 : D.verts = (List.finRange D.verts.length).map (fun idx => D.verts[idx]) := by
        apply List.ext_getElem (by simp); intro i h1 h2; simp
      conv_rhs => rw [h1]
      rw [List.filter_map]; rfl
    have := congrArg List.length hmap
    simpa [hlen₁] using this
  have hidx_mono : ∀ i j : Fin nodeIdxs.length, i < j → (nodeIdxs[i]).1 < (nodeIdxs[j]).1 := by
    have hsort : nodeIdxs.Pairwise (fun a b : Fin D.verts.length => a.1 < b.1) := by
      apply List.Pairwise.filter
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
    intro i j hij; exact (List.pairwise_iff_getElem.mp hsort) i.1 j.1 i.2 j.2 hij
  have hidx_isNode : ∀ t : Fin nodeIdxs.length, M.IsNode D.verts[nodeIdxs[t]] := fun t => by
    simpa [nodeIdxs] using (List.mem_filter.mp (List.getElem_mem t.2)).2
  have hidx_comp : ∀ q : Fin D.verts.length, M.IsNode D.verts[q] → q ∈ nodeIdxs := fun q hq =>
    List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hq⟩
  exact trace_onCycle_unique_core hM refs hcell_chords hcell_edges hcell_edisj hcell_np hcell_sh
    hD hD_cov hΓ₁ (hlen₁.trans hlen₂.symm) hΓ₁_len hΓ₁_match hΓ₂_match
    nodeIdxs hidx_len hidx_mono hidx_isNode hidx_comp

/-- **Row 4 Uniqueness Lemma (BandSphere side masks):** for any `BandSphere` `B`, replacing its
trace `B.Γ i` by ANY other simple cycle `Γ'` meeting `Γ_cyc`, `Γ_lab`, `Γ_nodes`, and
`PieceChordMatch` for `B.D i` leaves `onChosenSide`, `insideV`, `insideE`, `coreV`, and `coreE`
literally unchanged. -/
theorem bandSphere_masks_unique {G : Graph} {n : ℕ} (B : BandSphere G n)
    (i : Fin (3 * n + 2)) {Γ' : List (Fin B.M.F)}
    (hcyc : B.M.IsCycle Γ')
    (hlab : ∀ c ∈ Γ', ∃ v, B.M.lab c = some v)
    (hnodes : ∀ v, (∃ c ∈ Γ', B.M.lab c = some v) ↔ v ∈ (B.D i).verts ∧ B.M.IsNode v)
    (hmatch : PieceChordMatch G B.M B.cells B.refs (B.D i) Γ') :
    (∀ z : Fin B.M.F, B.M.OnCycle Γ' z ↔ B.M.OnCycle (B.Γ i) z) ∧
    (∀ z : Fin B.M.F, onChosenSide B.M.toMap Γ' B.fOpen z ↔ onChosenSide B.M.toMap (B.Γ i) B.fOpen z) ∧
    ({v | (∃ z, onChosenSide B.M.toMap Γ' B.fOpen z ∧ B.M.lab z = some v) ∨
      (∃ k : Fin B.cells.length, onChosenSide B.M.toMap Γ' B.fOpen (B.refs k).faceA ∧
        v ∈ B.cells[k].verts) ∨ v ∈ (B.D i).verts} = B.insideV i) ∧
    ({e | (∃ k : Fin B.cells.length, onChosenSide B.M.toMap Γ' B.fOpen (B.refs k).faceA ∧
        e ∈ B.cells[k].edges) ∨ e ∈ (B.D i).edges} = B.insideE i) ∧
    (i = BandSphere.top n →
      {v | (∃ z, (onChosenSide B.M.toMap Γ' B.fOpen z ∨ B.M.OnCycle Γ' z) ∧
          B.M.lab z = some v) ∨
        ∃ k : Fin B.cells.length, onChosenSide B.M.toMap Γ' B.fOpen (B.refs k).faceA ∧
          v ∈ B.cells[k].verts} = B.coreV ∧
      {e | ∃ k : Fin B.cells.length, onChosenSide B.M.toMap Γ' B.fOpen (B.refs k).faceA ∧
          e ∈ B.cells[k].edges} = B.coreE) := by
  have hBlen : 3 ≤ (B.Γ i).length := by have := B.Γ_len i; wr_omega
  have hBlab : ∀ c ∈ B.Γ i, ∃ v, B.M.lab c = some v := fun c hc => by
    obtain ⟨⟨v, _, hv⟩, _⟩ := B.Γ_lab i c hc; exact ⟨v, hv⟩
  obtain ⟨honC, hsfs⟩ := trace_onCycle_unique B.valid B.refs B.cell_chords B.cell_edges
    B.cell_edisj B.cell_np B.cell_sh (B.D_cyc i) (B.D_cov i) (B.Γ_cyc i) hcyc hBlen
    hBlab hlab (B.Γ_nodes i) hnodes (B.Γ_match i) hmatch
  have honC' : ∀ z, B.M.OnCycle Γ' z ↔ B.M.OnCycle (B.Γ i) z := fun z => (honC z).symm
  have hside : ∀ z, onChosenSide B.M.toMap Γ' B.fOpen z ↔ onChosenSide B.M.toMap (B.Γ i) B.fOpen z :=
    fun z => (hsfs z B.fOpen).symm
  refine ⟨honC', hside, ?_, ?_, ?_⟩
  · ext v; simp [BandSphere.insideV, hside]
  · ext e; simp [BandSphere.insideE, hside]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · ext v; simp [BandSphere.coreV, hside, honC']
    · ext e; simp [BandSphere.coreE, hside]

end

end TraceUniqueness

/-! ## 2. Deterministic Level-Cycle Splicing and Chord-Cycle Tracing -/

@[expose] public section

/-- Deterministic level-cycle splicing: glue a cyclic list of simple paths into a `Cycle`
(identical to `gluePathsToCycle`, `Nest/Lemma107Layers.lean`). -/
def spliceCycleDet (segs : List Path) : Cycle :=
  gluePathsToCycle segs

/-- Indices along `D.verts` that are map nodes (`isNode` holds). -/
def traceCycleNodeIdxs (D : Cycle) (isNode : ℕ → Bool) : List ℕ :=
  (List.range D.verts.length).filter fun i => isNode (D.verts.getD i 0)

/-- Deterministic chord-cycle tracer: collects the vertex indices along `D` where `isNode` holds
and emits the chord flag `chordFn (edgeCell D.edges[i]) D.verts[i] D.verts[j]` for each cyclic
consecutive pair `(i, j)`. -/
def traceCycleDet (D : Cycle) (isNode : ℕ → Bool) (edgeCell : ℕ → ℕ)
    (chordFn : ℕ → ℕ → ℕ → ℕ) : List ℕ :=
  let idxs := traceCycleNodeIdxs D isNode
  let K := idxs.length
  (List.range K).map fun t =>
    let i := idxs.getD t 0
    let j := idxs.getD ((t + 1) % K) 0
    let u := D.verts.getD i 0
    let v := D.verts.getD j 0
    let c := edgeCell (D.edges.getD i 0)
    chordFn c u v

end

set_option maxHeartbeats 400000 in
private lemma traceCycleDet_core {G : Graph} {M : NodeMap} (hM : M.IsValid)
    {cs : List Cell} (refs : ∀ k : Fin cs.length, CellRefinement M cs[k])
    (hcell_chords : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ a ∈ cs[k₁].ports, ∀ b ∈ cs[k₁].ports, a ≠ b →
      ∀ a' ∈ cs[k₂].ports, ∀ b' ∈ cs[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs k₁).chord a b) ((refs k₂).chord a' b'))
    (hcell_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ → ∀ e, e ∈ cs[k₁].edges → e ∉ cs[k₂].edges)
    (hcell_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ v ∈ cs[k₁].verts, v ∈ cs[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin cs.length, e ∈ cs[k].edges)
    {Γ : List (Fin M.F)} (hΓ_len : 3 ≤ Γ.length)
    (hΓ_match : PieceChordMatch G M cs refs D Γ)
    (nodeIdxs : List (Fin D.verts.length))
    (hBlen : Γ.length = nodeIdxs.length)
    (hidx_mono : ∀ s t : Fin nodeIdxs.length, s < t → (nodeIdxs[s]).1 < (nodeIdxs[t]).1)
    (hidx_isNode : ∀ t : Fin nodeIdxs.length, M.IsNode D.verts[nodeIdxs[t]])
    (hidx_comp : ∀ q : Fin D.verts.length, M.IsNode D.verts[q] → q ∈ nodeIdxs)
    (edgeCell : ℕ → ℕ) (chordFn : ℕ → ℕ → ℕ → ℕ)
    (hedgeCell : ∀ (k : Fin cs.length), ∀ e ∈ cs[k].edges, edgeCell e = k.1)
    (hchordFn : ∀ (k : Fin cs.length), ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports,
      a ≠ b → chordFn k.1 a b = ((refs k).chord a b).1) :
    ∃ (Γ_det : List (Fin M.F)) (hΓ : Γ_det.length = nodeIdxs.length),
      (∀ t : Fin nodeIdxs.length,
        let nxt : Fin nodeIdxs.length := ⟨(t.1 + 1) % nodeIdxs.length, Nat.mod_lt _ (by wr_omega)⟩
        (Γ_det[t.1]'(hΓ.symm ▸ t.2)).1 =
          chordFn (edgeCell (D.edges.getD (nodeIdxs[t]).1 0))
            (D.verts.getD (nodeIdxs[t]).1 0)
            (D.verts.getD (nodeIdxs[nxt]).1 0)) ∧
      M.IsCycle Γ_det ∧
      (∀ z : Fin M.F, M.OnCycle Γ_det z ↔ M.OnCycle Γ z) ∧
      (∀ a b : Fin M.F, M.SameFaceSide Γ_det a b ↔ M.SameFaceSide Γ a b) := by
  classical
  have hK3 : 3 ≤ nodeIdxs.length := by wr_omega
  have hKpos : 0 < nodeIdxs.length := by wr_omega
  have hidx_inj : Function.Injective (fun t : Fin nodeIdxs.length => nodeIdxs[t]) := fun s t hij => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact Nat.ne_of_lt (hidx_mono s t h) (congrArg Fin.val hij)
    · exact Nat.ne_of_lt (hidx_mono t s h) (congrArg Fin.val hij.symm)
  let nxt (t : Fin nodeIdxs.length) : Fin nodeIdxs.length :=
    ⟨(t.1 + 1) % nodeIdxs.length, Nat.mod_lt _ hKpos⟩
  have hne_nxt : ∀ t : Fin nodeIdxs.length, nodeIdxs[t] ≠ nodeIdxs[nxt t] := fun t heq => by
    have h2 : t.1 = (t.1 + 1) % nodeIdxs.length := congrArg Fin.val (hidx_inj heq)
    by_cases ht : t.1 + 1 < nodeIdxs.length
    · rw [Nat.mod_eq_of_lt ht] at h2; wr_omega
    · rw [show t.1 + 1 = nodeIdxs.length by wr_omega, Nat.mod_self] at h2; wr_omega
  have hmid_not := nodeIdxs_mid_not_node hD nodeIdxs (by wr_omega) hidx_mono hidx_comp
  have hcell_of : ∀ t : Fin nodeIdxs.length, ∃ k : Fin cs.length,
      D.edges[(nodeIdxs[t]).1]'(by rw [hD.2.1]; exact (nodeIdxs[t]).2) ∈ cs[k].edges := fun t =>
    hD_cov _ (List.getElem_mem _)
  let kOf (t : Fin nodeIdxs.length) : Fin cs.length := (hcell_of t).choose
  have hkOf_mem : ∀ t : Fin nodeIdxs.length,
      D.edges[(nodeIdxs[t]).1]'(by rw [hD.2.1]; exact (nodeIdxs[t]).2) ∈ cs[kOf t].edges :=
    fun t => (hcell_of t).choose_spec
  let ch (t : Fin nodeIdxs.length) : Fin M.F :=
    (refs (kOf t)).chord D.verts[nodeIdxs[t]] D.verts[nodeIdxs[nxt t]]
  let Γ_det : List (Fin M.F) := List.ofFn ch
  have hch_ports : ∀ t : Fin nodeIdxs.length,
      D.verts[nodeIdxs[t]] ∈ cs[kOf t].ports ∧
      D.verts[nodeIdxs[nxt t]] ∈ cs[kOf t].ports ∧
      D.verts[nodeIdxs[t]] ≠ D.verts[nodeIdxs[nxt t]] := fun t => by
    obtain ⟨haV, hbV⟩ := cycle_arc_stays_in_cell hcell_edges hcell_sh hD hD_cov
      (hne_nxt t) (hmid_not t) (hkOf_mem t)
    refine ⟨hcell_np _ (List.getElem_mem _) _ haV (hidx_isNode t),
      hcell_np _ (List.getElem_mem _) _ hbV (hidx_isNode (nxt t)), fun h => hne_nxt t ?_⟩
    exact Fin.ext ((List.Nodup.getElem_inj_iff hD.2.2.1).mp h)
  have hch_lab : ∀ t : Fin nodeIdxs.length,
      M.lab (ch t) = some D.verts[nodeIdxs[t]] ∧
      M.lab (M.t0 (ch t)) = some D.verts[nodeIdxs[nxt t]] := by
    intro t; obtain ⟨ha, hb, hab⟩ := hch_ports t
    exact (refs (kOf t)).chord_lab _ ha _ hb hab
  have hch_disj := nodeIdxs_chords_disj refs hcell_chords hD nodeIdxs hK3 hidx_inj kOf hch_ports
  have hΓlen : Γ_det.length = nodeIdxs.length := List.length_ofFn
  have hΓ_cyc : M.IsCycle Γ_det := by
    refine ⟨by wr_omega, ?_, ?_, ?_⟩
    · intro s t hst hsv
      have hs : s.1 < nodeIdxs.length := hΓlen ▸ s.2
      have ht : t.1 < nodeIdxs.length := hΓlen ▸ t.2
      let sF : Fin nodeIdxs.length := ⟨s.1, hs⟩
      let tF : Fin nodeIdxs.length := ⟨t.1, ht⟩
      have hls : M.lab (Γ_det[s]) = some D.verts[nodeIdxs[sF]] := by
        simpa [Γ_det, sF] using (hch_lab sF).1
      have hlt : M.lab (Γ_det[t]) = some D.verts[nodeIdxs[tF]] := by
        simpa [Γ_det, tF] using (hch_lab tF).1
      have hveq : D.verts[nodeIdxs[sF]] = D.verts[nodeIdxs[tF]] := by
        have := hls.symm.trans ((hM.lab_eq_of_sameVertex hsv).trans hlt)
        exact Option.some.inj this
      have haeq : nodeIdxs[sF] = nodeIdxs[tF] :=
        Fin.ext ((List.Nodup.getElem_inj_iff hD.2.2.1).mp hveq)
      have hkeq : sF = tF := hidx_inj haeq
      exact hst (Fin.ext (congrArg (Fin.val : Fin nodeIdxs.length → ℕ) hkeq))
    · intro s t hst hse
      have hs : s.1 < nodeIdxs.length := hΓlen ▸ s.2
      have ht : t.1 < nodeIdxs.length := hΓlen ▸ t.2
      let sF : Fin nodeIdxs.length := ⟨s.1, hs⟩
      let tF : Fin nodeIdxs.length := ⟨t.1, ht⟩
      have hne : sF ≠ tF := fun h => hst (Fin.ext (congrArg (Fin.val : Fin nodeIdxs.length → ℕ) h))
      have hse' : M.SameEdge (ch sF) (ch tF) := by simpa [Γ_det] using hse
      exact hch_disj sF tF hne hse'
    · intro s
      have hs : s.1 < nodeIdxs.length := hΓlen ▸ s.2
      let sF : Fin nodeIdxs.length := ⟨s.1, hs⟩
      have hΓs : Γ_det[s] = ch sF := by simp [Γ_det, sF]
      have hΓn : Γ_det[(s.1 + 1) % Γ_det.length]'(Nat.mod_lt _ (by wr_omega)) = ch (nxt sF) := by
        simp [Γ_det, nxt, sF]
      rw [hΓs, hΓn]
      exact hM.2.2 _ _ _ (hch_lab sF).2 (hch_lab (nxt sF)).1
  have hcells_cov_unique : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ k : Fin cs.length, e ∈ cs[k].edges ∧ ∀ k' : Fin cs.length, e ∈ cs[k'].edges → k' = k := by
    rintro e ⟨c, hc, he⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    refine ⟨⟨k, hk⟩, he, fun k' hk' => ?_⟩
    by_contra hne; exact hcell_edisj ⟨k, hk⟩ k' (Ne.symm hne) e he hk'
  have hD_cov' : ∀ e ∈ D.edges, ∃ c ∈ cs, e ∈ c.edges := fun e he => by
    obtain ⟨k, hk⟩ := hD_cov e he; exact ⟨cs[k], List.getElem_mem k.2, hk⟩
  have hcmB := cycle_chord_match_of_pieces hM refs hcell_edges hcells_cov_unique
    hcell_np hcell_sh hD hD_cov' hΓ_match
  have hsub : ∀ c ∈ Γ_det, M.OnCycle Γ c := by
    intro c hc
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hc
    exact hcmB (nodeIdxs[t]) (nodeIdxs[nxt t]) (hne_nxt t) (hidx_isNode t)
      (hidx_isNode (nxt t)) (hmid_not t) (kOf t) (hkOf_mem t)
  have honC := Map.onCycle_iff_of_subset_eq_len hΓ_cyc (by rw [hΓlen, hBlen]) hsub
  have hsfs := Map.sameFaceSide_iff_of_onCycle_iff honC
  refine ⟨Γ_det, hΓlen, fun t => ?_, hΓ_cyc, honC, hsfs⟩
  obtain ⟨ha, hb, hab⟩ := hch_ports t
  have ge : edgeCell (D.edges.getD (nodeIdxs[t]).1 0) = (kOf t).1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hD.2.1]; exact (nodeIdxs[t]).2)]
    exact hedgeCell (kOf t) _ (hkOf_mem t)
  simp only [Γ_det, List.getElem_ofFn]
  rw [ge, List.getD_eq_getElem D.verts 0 (nodeIdxs[t]).2,
    List.getD_eq_getElem D.verts 0 (nodeIdxs[nxt t]).2]
  exact (hchordFn (kOf t) _ ha _ hb hab).symm

public section

/-- **Deterministic chord-cycle tracer correctness (`traceCycleDet_spec`):** on any level cycle
`D` of a `BandSphere` `B`, `traceCycleDet` produces a valid `M`-cycle `Γ_det` whose `OnCycle` and
`onChosenSide` predicates coincide with ANY mathematical trace `Γ` of `D` (in particular `B.Γ i`),
so its side masks equal `B.insideV`, `B.insideE`, `B.coreV`, `B.coreE`. -/
theorem traceCycleDet_spec {G : Graph} {n : ℕ} (B : BandSphere G n) (i : Fin (3 * n + 2))
    (isNode : ℕ → Bool) (edgeCell : ℕ → ℕ) (chordFn : ℕ → ℕ → ℕ → ℕ)
    (hisNode : ∀ v < G.n, isNode v = true ↔ B.M.IsNode v)
    (hedgeCell : ∀ (k : Fin B.cells.length), ∀ e ∈ B.cells[k].edges, edgeCell e = k.1)
    (hchordFn : ∀ (k : Fin B.cells.length), ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports,
      a ≠ b → chordFn k.1 a b = ((B.refs k).chord a b).1) :
    let out := traceCycleDet (B.D i) isNode edgeCell chordFn
    ∃ (Γ_det : List (Fin B.M.F)),
      Γ_det.map Fin.val = out ∧
      B.M.IsCycle Γ_det ∧
      (∀ z : Fin B.M.F, B.M.OnCycle Γ_det z ↔ B.M.OnCycle (B.Γ i) z) ∧
      (∀ z : Fin B.M.F, onChosenSide B.M.toMap Γ_det B.fOpen z ↔
        onChosenSide B.M.toMap (B.Γ i) B.fOpen z) := by
  classical
  let D := B.D i
  have hD := B.D_cyc i
  have hisNode_D : ∀ (idx : ℕ) (hidx : idx < D.verts.length),
      isNode (D.verts.getD idx 0) = true ↔ B.M.IsNode (D.verts[idx]'hidx) := by
    intro idx hidx
    rw [List.getD_eq_getElem _ _ hidx]
    exact hisNode _ (hD.2.2.2.2.1 _ (List.getElem_mem hidx))
  let _ := Classical.decPred B.M.IsNode
  let nodeIdxs : List (Fin D.verts.length) :=
    (List.finRange D.verts.length).filter fun idx => decide (B.M.IsNode D.verts[idx])
  have hidxs_eq : traceCycleNodeIdxs D isNode = nodeIdxs.map Fin.val := by
    unfold traceCycleNodeIdxs
    have hrg : List.range D.verts.length = (List.finRange D.verts.length).map Fin.val := by
      apply List.ext_getElem (by simp); intro j h1 h2; simp
    rw [hrg, List.filter_map]
    congr 1
    apply List.filter_congr
    intro idx _
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hisNode_D idx.1 idx.2
  have hBlen : (B.Γ i).length = nodeIdxs.length := by
    have hBlab : ∀ c ∈ B.Γ i, ∃ v, B.M.lab c = some v := fun c hc => by
      obtain ⟨⟨v, _, hv⟩, _⟩ := B.Γ_lab i c hc; exact ⟨v, hv⟩
    have h1 := NodeMap.cycle_length_eq_filter_nodes B.valid (B.Γ_cyc i) hBlab hD.2.2.1 (B.Γ_nodes i)
    have hmap : nodeIdxs.map (fun idx : Fin D.verts.length => D.verts[idx]) =
        D.verts.filter (fun v => decide (B.M.IsNode v)) := by
      have hv : D.verts = (List.finRange D.verts.length).map (fun idx => D.verts[idx]) := by
        apply List.ext_getElem (by simp); intro j h1 h2; simp
      conv_rhs => rw [hv]
      rw [List.filter_map]; rfl
    have h2 := congrArg List.length hmap
    simpa [h1] using h2.symm
  have hidx_mono : ∀ s t : Fin nodeIdxs.length, s < t → (nodeIdxs[s]).1 < (nodeIdxs[t]).1 := by
    have hsort : nodeIdxs.Pairwise (fun a b : Fin D.verts.length => a.1 < b.1) := by
      apply List.Pairwise.filter
      rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simp [hab]
    intro s t hst; exact (List.pairwise_iff_getElem.mp hsort) s.1 t.1 s.2 t.2 hst
  have hidx_isNode : ∀ t : Fin nodeIdxs.length, B.M.IsNode D.verts[nodeIdxs[t]] := fun t => by
    simpa [nodeIdxs] using (List.mem_filter.mp (List.getElem_mem t.2)).2
  have hidx_comp : ∀ q : Fin D.verts.length, B.M.IsNode D.verts[q] → q ∈ nodeIdxs := fun q hq =>
    List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hq⟩
  obtain ⟨Γ_det, hΓlen, hΓval, hΓcyc, honC, hsfs⟩ :=
    traceCycleDet_core B.valid B.refs B.cell_chords B.cell_edges B.cell_edisj B.cell_np B.cell_sh
      hD (B.D_cov i) (by have := B.Γ_len i; wr_omega) (B.Γ_match i)
      nodeIdxs hBlen hidx_mono hidx_isNode hidx_comp edgeCell chordFn hedgeCell hchordFn
  refine ⟨Γ_det, ?_, hΓcyc, honC, fun z => hsfs z B.fOpen⟩
  apply List.ext_getElem
  · change (Γ_det.map Fin.val).length = (traceCycleDet D isNode edgeCell chordFn).length
    simp [traceCycleDet, hΓlen, hidxs_eq]
  · intro t h1 h2
    have htK : t < nodeIdxs.length := by simpa [hΓlen] using h1
    have hKpos : 0 < nodeIdxs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) htK
    simp only [List.getElem_map, traceCycleDet, List.getElem_range]
    have gi : (traceCycleNodeIdxs D isNode).getD t 0 = (nodeIdxs[t]'htK).1 := by
      rw [hidxs_eq, List.getD_eq_getElem _ _ (by simp [htK]), List.getElem_map]
    have gj : (traceCycleNodeIdxs D isNode).getD ((t + 1) % (traceCycleNodeIdxs D isNode).length) 0 =
        (nodeIdxs[(t + 1) % nodeIdxs.length]'(Nat.mod_lt _ hKpos)).1 := by
      rw [hidxs_eq, List.length_map, List.getD_eq_getElem _ _ (by simp [Nat.mod_lt _ hKpos]),
        List.getElem_map]
    rw [gi, gj]
    exact hΓval ⟨t, htK⟩

end

end MinorDecomp
