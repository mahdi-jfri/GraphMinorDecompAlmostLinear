/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertCycles
public import MinorDecomp.Nest.BandAlgoLetterHostCertNear
public import MinorDecomp.Nest.Lemma107LetterOfChords
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 4b Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertChords`)

Certifies the four chords `W1`, `S1`, `W2`, `S2` and their peeled pieces in `letterCrossSphereDet`:
1. `letterChord_of_tracePathDet`: adapts `tracePathDet_spec` to a refined cell family
   `(M, cs, refs)` to construct a `LetterChord M f Ω` whose `Φ` and `nds` equal `tracePathDet`
   verbatim and whose flags satisfy `OnCells refs`.
2. `lcBuildChordPiece_spec`: certifies `lcChordCycleDet` and `lcBuildChordPiece` against
   `LetterChord.C`, `LetterChord.side`, and `LetterHostCert.lcPeelDet_spec`.
3. `letterCrossChords_cert`: builds `ch : rfc.toSetup.Chords` matching `sp.W1`, `sp.S1`, `sp.W2`,
   `sp.S2` (`LetterCrossChordDet.Matches`) together with the four piece isomorphisms `ψ0..ψ3`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
open MinorDecomp.LetterHostCert

public section

/-! ## 1. Deterministic `LetterChord` from `tracePathDet` -/

private lemma map_getD_range_eq (l : List ℕ) :
    (List.range l.length).map (fun idx => l.getD idx 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem l 0 h2

/-- **A deterministic `LetterChord` from `tracePathDet`:** constructs `ch : LetterChord M f Ω`
whose flags and nodes equal `tracePathDet Q (lcIsNodeFn M G.n) (lcEdgeCellFn cs G.m) chordOf`
verbatim, with `ch.nds.Sublist Q.verts` and `ch.OnCells refs`. -/
theorem letterChord_of_tracePathDet {G : Graph} {M : NodeMap} (hM : M.IsValid)
    (hχ : M.eulerChar = 2) {f : Fin M.F} {Ω : List ℕ} (hΩ : M.faceLabs f = Ω.map some)
    (hΩnd : Ω.Nodup) {cs : List Cell} (refs : ∀ i : Fin cs.length, CellRefinement M cs[i])
    (hcells_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ i : Fin cs.length, e ∈ cs[i].edges ∧ ∀ i' : Fin cs.length, e ∈ cs[i'].edges → i' = i)
    (hcells_node_port : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_shared : ∀ i j : Fin cs.length, i ≠ j →
      ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    {chordOf : ℕ → ℕ → ℕ → ℕ}
    (hchordOf : ∀ (i : Fin cs.length), ∀ a ∈ cs[i].ports, ∀ b ∈ cs[i].ports, a ≠ b →
      chordOf i.1 a b = ((refs i).chord a b).1)
    {Q : Path} (hQ : Q.IsPathIn G {v | v < G.n} {e | e < G.m}) (hQ_len : 2 ≤ Q.verts.length)
    (hQ_edges : ∀ e ∈ Q.edges, ∃ c ∈ cs, e ∈ c.edges)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < Ω.length) (hi₂ : i₂ < Ω.length)
    (hfirst : Q.first = Ω[i₁]) (hlast : Q.last = Ω[i₂])
    (hinner : ∀ v ∈ Q.verts, v ∈ Ω → v = Q.first ∨ v = Q.last)
    (hsteps : 2 ≤ letterSteps Ω.length i₁ i₂) :
    let tr := tracePathDet Q (lcIsNodeFn M G.n) (lcEdgeCellFn cs G.m) chordOf
    ∃ ch : LetterChord M f Ω,
      ch.Φ.map Fin.val = tr.1 ∧ ch.nds = tr.2 ∧ ch.i₁ = i₁ ∧ ch.i₂ = i₂ ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ Q.verts ∧ M.IsNode v) ∧ ch.nds.Sublist Q.verts ∧
      ch.OnCells refs := by
  intro tr
  let isNode := lcIsNodeFn M G.n
  let edgeCell := lcEdgeCellFn cs G.m
  have hisNode : ∀ v < G.n, isNode v = true ↔ M.IsNode v :=
    fun v hv => lcIsNodeFn_spec M G.n hv
  have hedgeCell : ∀ e ∈ Q.edges,
      ∃ h : edgeCell e < cs.length, e ∈ (cs[edgeCell e]'h).edges := by
    intro e he
    obtain ⟨i, hi_mem, hi_uniq⟩ := hcells_cov e (hQ_edges e he)
    obtain ⟨he_lt, _, _⟩ := hcells_edges cs[i] (List.getElem_mem i.2) e hi_mem
    have heq : edgeCell e = i.1 := lcEdgeCellFn_eq cs G.m he_lt hi_mem hi_uniq
    exact ⟨heq ▸ i.2, by simpa [heq] using hi_mem⟩
  -- Endpoints are nodes of `M` since they appear on `f`.
  have hnodeΩ : ∀ v ∈ Ω, M.IsNode v := by
    intro v hv
    have hm : some v ∈ M.faceLabs f := by rw [hΩ]; exact List.mem_map_of_mem hv
    simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
    obtain ⟨_, ⟨i, rfl⟩, hlab⟩ := hm
    exact ⟨_, hlab⟩
  have hf_node : M.IsNode Q.first := hfirst ▸ hnodeΩ _ (List.getElem_mem hi₁)
  have hl_node : M.IsNode Q.last := hlast ▸ hnodeΩ _ (List.getElem_mem hi₂)
  -- Index list of map-node vertices along `Q`.
  let nodeIdxs : List ℕ := (List.range Q.verts.length).filter fun idx => isNode (Q.verts.getD idx 0)
  have hmem_idx : ∀ idx, idx ∈ nodeIdxs ↔ ∃ h : idx < Q.verts.length, M.IsNode Q.verts[idx] := by
    intro idx
    simp only [nodeIdxs, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hlt, hn⟩
      rw [List.getD_eq_getElem _ _ hlt] at hn
      exact ⟨hlt, (hisNode _ (hQ.2.2.2.1 _ (List.getElem_mem hlt))).mp hn⟩
    · rintro ⟨hlt, hn⟩
      refine ⟨hlt, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt]
      exact (hisNode _ (hQ.2.2.2.1 _ (List.getElem_mem hlt))).mpr hn
  have hpw_idx : nodeIdxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hnd_idx : nodeIdxs.Nodup := List.nodup_range.filter _
  have hsorted : ∀ a b : Fin nodeIdxs.length, a < b → nodeIdxs[a] < nodeIdxs[b] := fun a b hab =>
    List.pairwise_iff_getElem.mp hpw_idx a.1 b.1 a.2 b.2 hab
  have hlt_idx : ∀ a : Fin nodeIdxs.length, nodeIdxs[a] < Q.verts.length := fun a =>
    ((hmem_idx nodeIdxs[a]).mp (List.getElem_mem a.2)).1
  have h0_mem : 0 ∈ nodeIdxs := (hmem_idx 0).mpr ⟨by wr_omega, by
    rwa [← letterPath_first_eq (by wr_omega)]⟩
  have hlast_mem : Q.verts.length - 1 ∈ nodeIdxs := (hmem_idx _).mpr ⟨by wr_omega, by
    rwa [← letterPath_last_eq (by wr_omega)]⟩
  have hlen_ge2 : 2 ≤ nodeIdxs.length := by
    obtain ⟨i0, hi0, h0⟩ := List.mem_iff_getElem.mp h0_mem
    obtain ⟨il, hil, hl⟩ := List.mem_iff_getElem.mp hlast_mem
    have hne : i0 ≠ il := fun h => by subst h; wr_omega
    wr_omega
  have hhead_idx : nodeIdxs[0]'(by wr_omega) = 0 := by
    obtain ⟨j, hj, h0⟩ := List.mem_iff_getElem.mp h0_mem
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact h0
    · have hlt := hsorted ⟨0, by wr_omega⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr hpos)
      simp only [Fin.getElem_fin] at hlt; wr_omega
  have hlast_idx : nodeIdxs[nodeIdxs.length - 1]'(by wr_omega) = Q.verts.length - 1 := by
    obtain ⟨j, hj, hl⟩ := List.mem_iff_getElem.mp hlast_mem
    have hle : j ≤ nodeIdxs.length - 1 := by wr_omega
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hl
    · have h1 := hsorted ⟨j, hj⟩ ⟨nodeIdxs.length - 1, by wr_omega⟩ (Fin.mk_lt_mk.mpr hlt)
      have h2 := hlt_idx ⟨nodeIdxs.length - 1, by wr_omega⟩
      simp only [Fin.getElem_fin] at h1 h2; wr_omega
  have hΦ_len : tr.1.length = nodeIdxs.length - 1 := by simp [tr, tracePathDet, nodeIdxs, isNode]
  have hnds_len : tr.2.length = nodeIdxs.length := by simp [tr, tracePathDet, nodeIdxs, isNode]
  have hnds_get : ∀ (k : ℕ) (hk : k < nodeIdxs.length),
      tr.2[k]'(by wr_omega) = Q.verts[nodeIdxs[k]'hk]'(hlt_idx ⟨k, hk⟩) := by
    intro k hk
    simp only [tr, tracePathDet, nodeIdxs, isNode, List.getElem_map]
    exact List.getD_eq_getElem _ _ (hlt_idx ⟨k, hk⟩)
  have hnds_nd : tr.2.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    rw [hnds_get a.1 (by wr_omega), hnds_get b.1 (by wr_omega)] at hab
    have hidx := (List.Nodup.getElem_inj_iff hQ.2.1).mp hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_idx).mp hidx)
  have hnds_sub : tr.2.Sublist Q.verts := by
    change (nodeIdxs.map fun idx => Q.verts.getD idx 0).Sublist Q.verts
    conv_rhs => rw [← map_getD_range_eq Q.verts]
    exact (List.filter_sublist).map _
  have hnds_iff : ∀ v, v ∈ tr.2 ↔ v ∈ Q.verts ∧ M.IsNode v := by
    intro v
    constructor
    · intro hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [hnds_get k (by wr_omega)]
      exact ⟨List.getElem_mem _, ((hmem_idx _).mp (List.getElem_mem (by wr_omega))).2⟩
    · rintro ⟨hvP, hvN⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hvP
      have hm : idx ∈ nodeIdxs := (hmem_idx idx).mpr ⟨hidx, hvN⟩
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hm
      have hget := hnds_get k hk
      simp only [hk_eq] at hget
      rw [← hget]
      exact List.getElem_mem _
  have h0 : tr.2[0]'(by wr_omega) = Q.first := by
    rw [hnds_get 0 (by wr_omega)]
    simp only [hhead_idx]
    exact (letterPath_first_eq (by wr_omega)).symm
  have hL : tr.2[tr.1.length]'(by wr_omega) = Q.last := by
    rw [hnds_get tr.1.length (by wr_omega)]
    have heq : nodeIdxs[tr.1.length]'(by wr_omega) = Q.verts.length - 1 := by
      have : nodeIdxs[tr.1.length]'(by wr_omega) = nodeIdxs[nodeIdxs.length - 1]'(by wr_omega) := by
        congr 1
      exact this.trans hlast_idx
    simp only [heq]
    exact (letterPath_last_eq (by wr_omega)).symm
  have hfl : Q.first ≠ Q.last := by
    rw [letterPath_first_eq (by wr_omega), letterPath_last_eq (by wr_omega)]
    intro h
    have := (List.Nodup.getElem_inj_iff hQ.2.1).mp h
    wr_omega
  have hne : i₁ ≠ i₂ := by rintro rfl; exact hfl (hfirst.trans hlast.symm)
  -- Each consecutive pair `(tr.2[k], tr.2[k+1])` lies in a single cell `cs[i]`, with `tr.1[k]` its chord.
  have hstep : ∀ k : Fin tr.1.length,
      ∃ (hΦk : tr.1[k] < M.F) (i : Fin cs.length),
        tr.2[k.1]'(by wr_omega) ∈ cs[i].ports ∧
        tr.2[k.1 + 1]'(by wr_omega) ∈ cs[i].ports ∧
        tr.2[k.1]'(by wr_omega) ≠ tr.2[k.1 + 1]'(by wr_omega) ∧
        (⟨tr.1[k], hΦk⟩ : Fin M.F) =
          (refs i).chord (tr.2[k.1]'(by wr_omega)) (tr.2[k.1 + 1]'(by wr_omega)) := by
    intro k
    let a := nodeIdxs[k.1]'(by wr_omega)
    let b := nodeIdxs[k.1 + 1]'(by wr_omega)
    have hab_lt : a < b := hsorted ⟨k.1, by wr_omega⟩ ⟨k.1 + 1, by wr_omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have ha_lt : a < Q.verts.length := hlt_idx ⟨k.1, by wr_omega⟩
    have hb_lt : b < Q.verts.length := hlt_idx ⟨k.1 + 1, by wr_omega⟩
    have hea_lt : a < Q.edges.length := by have := hQ.2.2.1; wr_omega
    obtain ⟨_, _, hJa⟩ := hQ.2.2.2.2 ⟨a, hea_lt⟩
    obtain ⟨hi_lt, hi_mem⟩ := hedgeCell (Q.edges[a]'hea_lt) (List.getElem_mem hea_lt)
    let i : Fin cs.length := ⟨edgeCell (Q.edges[a]'hea_lt), hi_lt⟩
    have hall_i : ∀ t (ht : t < Q.edges.length), a ≤ t → t < b → Q.edges[t]'ht ∈ cs[i].edges := by
      intro t ht hta htb
      induction t with
      | zero =>
        have ha0 : a = 0 := by wr_omega
        have hpe : Q.edges[0]'ht = Q.edges[a]'hea_lt := by congr 1; exact ha0.symm
        rw [hpe]; exact hi_mem
      | succ t ih =>
        rcases Nat.eq_or_lt_of_le hta with heq | hgt
        · have hpe : Q.edges[t + 1]'ht = Q.edges[a]'hea_lt := by congr 1; exact heq.symm
          rw [hpe]; exact hi_mem
        · have hprev := ih (by wr_omega) (by wr_omega) (by wr_omega)
          have ht1_lt : t + 1 < Q.verts.length := by wr_omega
          have hnot_node : ¬ M.IsNode (Q.verts[t + 1]'ht1_lt) := by
            intro hn
            have hm : t + 1 ∈ nodeIdxs := (hmem_idx (t + 1)).mpr ⟨ht1_lt, hn⟩
            obtain ⟨c, hc, hgc⟩ := List.mem_iff_getElem.mp hm
            rcases lt_trichotomy c (k.1 + 1) with hlt | rfl | hgt'
            · rcases lt_trichotomy c k.1 with hlt2 | rfl | hgt2
              · have hs := hsorted ⟨c, hc⟩ ⟨k.1, by wr_omega⟩ hlt2
                simp only [Fin.getElem_fin] at hs; dsimp only [a] at hgt; wr_omega
              · dsimp only [a] at hgt; wr_omega
              · wr_omega
            · dsimp only [b] at htb; wr_omega
            · have hs := hsorted ⟨k.1 + 1, by wr_omega⟩ ⟨c, hc⟩ hgt'
              simp only [Fin.getElem_fin] at hs; dsimp only [b] at htb; wr_omega
          obtain ⟨_, _, hJ_t1⟩ := hQ.2.2.2.2 ⟨t + 1, ht⟩
          obtain ⟨_, _, hJ_t⟩ := hQ.2.2.2.2 ⟨t, by wr_omega⟩
          rw [List.getD_eq_getElem _ _ (by wr_omega : t < Q.verts.length),
              List.getD_eq_getElem _ _ ht1_lt] at hJ_t
          rw [List.getD_eq_getElem _ _ ht1_lt,
              List.getD_eq_getElem _ _ (by wr_omega : t + 1 + 1 < Q.verts.length)] at hJ_t1
          have hv_in_i : Q.verts[t + 1]'ht1_lt ∈ cs[i].verts := by
            obtain ⟨_, hv1, hv2⟩ := hcells_edges cs[i] (List.getElem_mem i.2) _ hprev
            rcases hJ_t with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm ▸ hv2
            · exact h1.symm ▸ hv1
          obtain ⟨hj_lt, hj_mem⟩ := hedgeCell (Q.edges[t + 1]'ht) (List.getElem_mem ht)
          let j : Fin cs.length := ⟨edgeCell (Q.edges[t + 1]'ht), hj_lt⟩
          have hv_in_j : Q.verts[t + 1]'ht1_lt ∈ cs[j].verts := by
            obtain ⟨_, hv1, hv2⟩ := hcells_edges cs[j] (List.getElem_mem j.2) _ hj_mem
            rcases hJ_t1 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1.symm ▸ hv1
            · exact h2.symm ▸ hv2
          have hij : i = j := by
            by_contra hne_ij
            exact hnot_node (hcells_shared i j hne_ij _ hv_in_i hv_in_j)
          have hce : cs[i].edges = cs[j].edges :=
            congrArg (fun x : Fin cs.length => cs[x].edges) hij
          rw [hce]; exact hj_mem
    have hva_in : Q.verts[a]'ha_lt ∈ cs[i].verts := by
      obtain ⟨_, hv1, hv2⟩ := hcells_edges cs[i] (List.getElem_mem i.2) _ hi_mem
      rw [List.getD_eq_getElem _ _ ha_lt,
          List.getD_eq_getElem _ _ (by wr_omega : a + 1 < Q.verts.length)] at hJa
      rcases hJa with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1.symm ▸ hv1
      · exact h2.symm ▸ hv2
    have hvb_in : Q.verts[b]'hb_lt ∈ cs[i].verts := by
      have heb_lt : b - 1 < Q.edges.length := by have := hQ.2.2.1; wr_omega
      have hbm := hall_i (b - 1) heb_lt (by wr_omega) (by wr_omega)
      obtain ⟨_, hv1, hv2⟩ := hcells_edges cs[i] (List.getElem_mem i.2) _ hbm
      obtain ⟨_, _, hJb⟩ := hQ.2.2.2.2 ⟨b - 1, heb_lt⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega : b - 1 < Q.verts.length),
          List.getD_eq_getElem _ _ (by wr_omega : b - 1 + 1 < Q.verts.length)] at hJb
      have hidx : Q.verts[b - 1 + 1]'(by wr_omega) = Q.verts[b]'hb_lt := by congr 1; wr_omega
      rw [hidx] at hJb
      rcases hJb with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2.symm ▸ hv2
      · exact h1.symm ▸ hv1
    have hva_port : Q.verts[a]'ha_lt ∈ cs[i].ports :=
      hcells_node_port cs[i] (List.getElem_mem i.2) _ hva_in ((hmem_idx a).mp (List.getElem_mem _)).2
    have hvb_port : Q.verts[b]'hb_lt ∈ cs[i].ports :=
      hcells_node_port cs[i] (List.getElem_mem i.2) _ hvb_in ((hmem_idx b).mp (List.getElem_mem _)).2
    have hne_ab : Q.verts[a]'ha_lt ≠ Q.verts[b]'hb_lt := fun heq => by
      have := (List.Nodup.getElem_inj_iff hQ.2.1).mp heq; wr_omega
    have hΦk_eq : tr.1[k] = ((refs i).chord (Q.verts[a]'ha_lt) (Q.verts[b]'hb_lt)).1 := by
      have hstep1 : tr.1[k.1]'k.2 = chordOf (edgeCell (Q.edges.getD (nodeIdxs.getD k.1 0) 0))
          (Q.verts.getD (nodeIdxs.getD k.1 0) 0) (Q.verts.getD (nodeIdxs.getD (k.1 + 1) 0) 0) := by
        simp only [tr, tracePathDet, nodeIdxs, isNode, edgeCell, List.getElem_map, List.getElem_range]
      change tr.1[k.1]'k.2 = _
      rw [hstep1, List.getD_eq_getElem _ _ (by wr_omega : k.1 < nodeIdxs.length),
          List.getD_eq_getElem _ _ (by wr_omega : k.1 + 1 < nodeIdxs.length)]
      change chordOf (edgeCell (Q.edges.getD a 0)) (Q.verts.getD a 0) (Q.verts.getD b 0) = _
      rw [List.getD_eq_getElem _ _ hea_lt, List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt]
      exact hchordOf i _ hva_port _ hvb_port hne_ab
    have hΦk_lt : tr.1[k] < M.F := hΦk_eq ▸ ((refs i).chord _ _).2
    have hnd_k : tr.2[k.1]'(by wr_omega) = Q.verts[a]'ha_lt := hnds_get k.1 (by wr_omega)
    have hnd_k1 : tr.2[k.1 + 1]'(by wr_omega) = Q.verts[b]'hb_lt := hnds_get (k.1 + 1) (by wr_omega)
    refine ⟨hΦk_lt, i, hnd_k ▸ hva_port, hnd_k1 ▸ hvb_port, hnd_k ▸ hnd_k1 ▸ hne_ab, ?_⟩
    rw [hnd_k, hnd_k1]
    exact Fin.ext hΦk_eq
  let Φ_fin : List (Fin M.F) := (List.finRange tr.1.length).map fun k => ⟨tr.1[k], (hstep k).choose⟩
  have hΦ_fin_len : Φ_fin.length = tr.1.length := by simp [Φ_fin]
  have hΦ_map : Φ_fin.map Fin.val = tr.1 := by
    apply List.ext_getElem (by simp [Φ_fin])
    intro k h1 h2
    simp [Φ_fin]
  have hin : ∀ k (_ : 0 < k) (hk : k < Φ_fin.length), tr.2[k]'(by wr_omega) ∉ Ω := by
    intro k hk0 hk hkΩ
    have hmem : tr.2[k]'(by wr_omega) ∈ Q.verts := ((hnds_iff _).mp (List.getElem_mem _)).1
    rcases hinner _ hmem hkΩ with h | h
    · rw [← h0] at h
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h
      wr_omega
    · rw [← hL] at h
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h
      wr_omega
  have hΦ_get : ∀ k : Fin Φ_fin.length,
      Φ_fin[k] = ⟨tr.1[k.1]'(hΦ_fin_len ▸ k.2), (hstep ⟨k.1, hΦ_fin_len ▸ k.2⟩).choose⟩ := by
    intro k; simp [Φ_fin]
  have hlab : ∀ k : Fin Φ_fin.length,
      M.lab Φ_fin[k] = some (tr.2[k.1]'(by wr_omega)) ∧
      M.lab (M.t0 Φ_fin[k]) = some (tr.2[k.1 + 1]'(by wr_omega)) := by
    intro k
    obtain ⟨i, ha, hb, hab, hch⟩ := (hstep ⟨k.1, hΦ_fin_len ▸ k.2⟩).choose_spec
    rw [hΦ_get k]
    have hch' : (⟨tr.1[k.1]'(hΦ_fin_len ▸ k.2), (hstep ⟨k.1, hΦ_fin_len ▸ k.2⟩).choose⟩ : Fin M.F) =
        (refs i).chord (tr.2[k.1]'(by wr_omega)) (tr.2[k.1 + 1]'(by wr_omega)) := hch
    rw [hch']
    exact (refs i).chord_lab _ ha _ hb hab
  have hlast_eq : tr.2[Φ_fin.length]'(by wr_omega) = Ω[i₂] := by
    have : tr.2[Φ_fin.length]'(by wr_omega) = tr.2[tr.1.length]'(by wr_omega) := by congr 1
    exact this.trans (hL.trans hlast)
  refine ⟨⟨hM, hχ, hΩ, hΩnd, Φ_fin, tr.2, i₁, i₂, by wr_omega, by wr_omega, hnds_nd, hlab, hi₁, hi₂,
    hne, h0.trans hfirst, hlast_eq, hin, by wr_omega⟩, hΦ_map, rfl, rfl, rfl, hnds_iff, hnds_sub,
    fun k => ?_⟩
  obtain ⟨i, ha, hb, hab, hch⟩ := (hstep ⟨k.1, hΦ_fin_len ▸ k.2⟩).choose_spec
  exact ⟨i, _, ha, _, hb, hab, (hΦ_get k).trans hch⟩

/-! ## 2. Certifying `lcChordCycleDet` and `lcBuildChordPiece` -/

/-- The single-chord cycle `lcChordCycleDet` matches `(ch.C, ch.side)`. -/
theorem lcChordCycleDet_eq {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) :
    lcChordCycleDet M f Ω.length ch.i₁ ch.i₂ (ch.Φ.map Fin.val) = (ch.C, ch.side) := by
  have hlen : M.faceLength f = Ω.length := by
    have := congrArg List.length ch.hΩ
    simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have harc : ((List.range ch.steps).map fun d => M.faceStep^[(ch.i₂ + d) % Ω.length] f) =
      letterArcFlags M.toMap f ch.i₂ ch.steps := by
    unfold letterArcFlags
    refine List.map_congr_left fun d _ => ?_
    rw [← hlen, M.toMap.faceStep_iterate_mod_faceLength]
  unfold lcChordCycleDet
  dsimp only
  rw [show (ch.i₁ + Ω.length - ch.i₂) % Ω.length = ch.steps from rfl, harc, lcFlagsFin_map_val]
  rfl

/-- **Certifying `lcBuildChordPiece`:** matches `ch` (`Matches`), marks `SameFaceSide ch.C ch.side`,
and provides an isomorphism `ψ : NodeMapIso ch.piece pc.piece` aligning `otn` and `bdry`. -/
theorem lcBuildChordPiece_spec {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) :
    let pc := lcBuildChordPiece M f.1 Ω (ch.Φ.map Fin.val) ch.nds
    pc.Matches ch ∧
    (∀ z : Fin M.F, pc.side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide ch.C ch.side z) ∧
    ∃ ψ : NodeMapIso ch.piece pc.piece,
      (∀ z hz, (ψ.e (M.toMap.splitIn ch.hM.1 ch.hχ ch.C ch.isCycle ch.side z hz)).1 =
        pc.otn.getD z.1 0) ∧
      (ψ.e (M.toMap.splitBdryFlag ch.hM.1 ch.hχ ch.C ch.isCycle ch.side)).1 = pc.bdry := by
  intro pc
  have hi1 : Ω.idxOf (ch.nds.getD 0 0) = ch.i₁ := by
    rw [List.getD_eq_getElem _ _ (by have := ch.hlen; wr_omega), ch.hfirst]
    exact List.Nodup.idxOf_getElem ch.hΩnd ch.i₁ ch.hi₁
  have hi2 : Ω.idxOf (ch.nds.getLastD 0) = ch.i₂ := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ch.hlen,
      show ch.Φ.length + 1 - 1 = ch.Φ.length by wr_omega,
      List.getElem?_eq_getElem (by rw [ch.hlen]; wr_omega), Option.getD_some, ch.hlast]
    exact List.Nodup.idxOf_getElem ch.hΩnd ch.i₂ ch.hi₂
  have hpc : pc =
      let pl := lcPeelDet M ch.C ch.side
      { Φ := ch.Φ.map Fin.val, nds := ch.nds, i1 := ch.i₁, i2 := ch.i₂
        piece := pl.1, side := pl.2.1, otn := pl.2.2.1, bdry := pl.2.2.2 } := by
    dsimp only [pc, lcBuildChordPiece]
    rw [dite_eq_left f.2, hi1, hi2, lcChordCycleDet_eq ch]
  obtain ⟨hside, ψ, hotn, hbdry⟩ := lcPeelDet_spec ch.hM ch.hχ ch.isCycle ch.side
  rw [hpc]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, hside, ψ, hotn, hbdry⟩

private theorem lcBuildChordPiece_spec_of {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) {pc : LetterCrossChordDet}
    (hpc : pc = lcBuildChordPiece M f.1 Ω (ch.Φ.map Fin.val) ch.nds) :
    pc.Matches ch ∧
    (∀ z : Fin M.F, pc.side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide ch.C ch.side z) ∧
    ∃ ψ : NodeMapIso ch.piece pc.piece,
      (∀ z hz, (ψ.e (M.toMap.splitIn ch.hM.1 ch.hχ ch.C ch.isCycle ch.side z hz)).1 =
        pc.otn.getD z.1 0) ∧
      (ψ.e (M.toMap.splitBdryFlag ch.hM.1 ch.hχ ch.C ch.isCycle ch.side)).1 = pc.bdry := by
  subst hpc; exact lcBuildChordPiece_spec ch

/-! ## 3. Stage 4b Certificate (`LetterCrossChordsCert` and `letterCrossChords_cert`) -/

/-- Certified Stage 4b bundle: `ch : rfc.toSetup.Chords` matching `sp.W1..sp.S2` together with
side masks and piece isomorphisms `ψ0..ψ3`. -/
structure LetterCrossChordsCert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc) where
  ch : rfc.toSetup.Chords
  hW1_m : (letterCrossStage4 idx st).W1.Matches ch.W1
  hS1_m : (letterCrossStage4 idx st).S1.Matches ch.S1
  hW2_m : (letterCrossStage4 idx st).W2.Matches ch.W2
  hS2_m : (letterCrossStage4 idx st).S2.Matches ch.S2
  hW1_side : ∀ z : Fin rfc.msA.M'.F,
    (letterCrossStage4 idx st).W1.side.getD z.1 0 = 1 ↔
      rfc.msA.M'.toMap.SameFaceSide ch.W1.C ch.W1.side z
  hS1_side : ∀ z : Fin rfc.msR.M'.F,
    (letterCrossStage4 idx st).S1.side.getD z.1 0 = 1 ↔
      rfc.msR.M'.toMap.SameFaceSide ch.S1.C ch.S1.side z
  hW2_side : ∀ z : Fin rfc.msA.M'.F,
    (letterCrossStage4 idx st).W2.side.getD z.1 0 = 1 ↔
      rfc.msA.M'.toMap.SameFaceSide ch.W2.C ch.W2.side z
  hS2_side : ∀ z : Fin rfc.msR.M'.F,
    (letterCrossStage4 idx st).S2.side.getD z.1 0 = 1 ↔
      rfc.msR.M'.toMap.SameFaceSide ch.S2.C ch.S2.side z
  ψ0 : NodeMapIso ch.W1.piece (letterCrossStage4 idx st).W1.piece
  hψ0_otn : ∀ z hz,
    (ψ0.e (rfc.msA.M'.toMap.splitIn ch.W1.hM.1 ch.W1.hχ ch.W1.C ch.W1.isCycle ch.W1.side z hz)).1 =
      (letterCrossStage4 idx st).W1.otn.getD z.1 0
  hψ0_bdry :
    (ψ0.e (rfc.msA.M'.toMap.splitBdryFlag ch.W1.hM.1 ch.W1.hχ ch.W1.C ch.W1.isCycle ch.W1.side)).1 =
      (letterCrossStage4 idx st).W1.bdry
  ψ1 : NodeMapIso ch.S1.piece (letterCrossStage4 idx st).S1.piece
  hψ1_otn : ∀ z hz,
    (ψ1.e (rfc.msR.M'.toMap.splitIn ch.S1.hM.1 ch.S1.hχ ch.S1.C ch.S1.isCycle ch.S1.side z hz)).1 =
      (letterCrossStage4 idx st).S1.otn.getD z.1 0
  hψ1_bdry :
    (ψ1.e (rfc.msR.M'.toMap.splitBdryFlag ch.S1.hM.1 ch.S1.hχ ch.S1.C ch.S1.isCycle ch.S1.side)).1 =
      (letterCrossStage4 idx st).S1.bdry
  ψ2 : NodeMapIso ch.W2.piece (letterCrossStage4 idx st).W2.piece
  hψ2_otn : ∀ z hz,
    (ψ2.e (rfc.msA.M'.toMap.splitIn ch.W2.hM.1 ch.W2.hχ ch.W2.C ch.W2.isCycle ch.W2.side z hz)).1 =
      (letterCrossStage4 idx st).W2.otn.getD z.1 0
  hψ2_bdry :
    (ψ2.e (rfc.msA.M'.toMap.splitBdryFlag ch.W2.hM.1 ch.W2.hχ ch.W2.C ch.W2.isCycle ch.W2.side)).1 =
      (letterCrossStage4 idx st).W2.bdry
  ψ3 : NodeMapIso ch.S2.piece (letterCrossStage4 idx st).S2.piece
  hψ3_otn : ∀ z hz,
    (ψ3.e (rfc.msR.M'.toMap.splitIn ch.S2.hM.1 ch.S2.hχ ch.S2.C ch.S2.isCycle ch.S2.side z hz)).1 =
      (letterCrossStage4 idx st).S2.otn.getD z.1 0
  hψ3_bdry :
    (ψ3.e (rfc.msR.M'.toMap.splitBdryFlag ch.S2.hM.1 ch.S2.hχ ch.S2.C ch.S2.isCycle ch.S2.side)).1 =
      (letterCrossStage4 idx st).S2.bdry

/-- **Stage 4b certification (`letterCrossChords_cert`):** builds `ch : rfc.toSetup.Chords` from
`tracePathDet` and certifies the four pieces `W1`, `S1`, `W2`, `S2`. -/
theorem letterCrossChords_cert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc)
    (cycC : LetterCrossCyclesCert idx hn hs hc_room hK cc st sc rc rfc) :
    Nonempty (LetterCrossChordsCert idx hn hs hc_room hK cc st sc rc rfc) := by
  let su := rfc.toSetup
  let rf := letterCrossRefineDet (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
  have hA := letterAnnulus_props su.ext.rc su.msA
  have hCA := letterAnnulus_cells su.ext.rc su.msA
  have hR := letterRect_props su.ext.rc su.prep.rect su.msR
  have hCR := letterRect_cells su.ext.rc su.prep.rect su.msR
  have ha := su.aS_inner
  have hb := su.bS_inner
  have hwXa := su.Xb_pos (su.wX_inX ha)
  have hwXb := su.Xb_pos (su.wX_inX hb)
  have hwYa := su.Yb_pos (su.wY_inY ha)
  have hwYb := su.Yb_pos (su.wY_inY hb)
  have hcXa := su.Xb_pos (su.cX_inX ha)
  have hcXb := su.Xb_pos (su.cX_inX hb)
  have hcYa := su.Yb_pos (su.cY_inY ha)
  have hcYb := su.Yb_pos (su.cY_inY hb)
  have hLΩ := su.Ωc_length
  have hLΛ := su.Λ_length
  -- 1. `W1`.
  have hW1p := su.pathW1_props
  have hmY := su.mem_Yb_of_inY (su.wY_inY ha)
  have hmX := su.mem_Xb_of_inX (su.wX_inX hb)
  have hi₁ : su.Ωc.idxOf (su.wY su.aS) < su.Ωc.length := by rw [su.Ωc_idx_Y hmY]; wr_omega
  have hi₂ : su.Ωc.idxOf (su.wX su.bS) < su.Ωc.length := by rw [su.Ωc_idx_X hmX]; wr_omega
  obtain ⟨W1, hW1Φ, hW1nds, h1, h2, h3, h4, h5⟩ :=
    letterChord_of_tracePathDet hA.1 hA.2.1 su.hole_labs su.Ωc_nodup su.msA.refs
      hCA.1 hCA.2.1 hCA.2.2.1 hCA.2.2.2.1 rfc.hchordA
      hW1p.1 hW1p.2.1 (fun e he => hCA.2.2.2.2 e (hW1p.2.2.2.2.2.1 e he)) hi₁ hi₂
      (by rw [List.getElem_idxOf]; exact hW1p.2.2.1)
      (by rw [List.getElem_idxOf]; exact hW1p.2.2.2.1)
      (fun v hv hvΩ => hW1p.2.2.2.2.2.2 v hv (su.mem_Ωc.mp hvΩ))
      (by rw [letterSteps_of_lt (by rw [su.Ωc_idx_Y hmY, su.Ωc_idx_X hmX]; wr_omega) hi₁,
        su.Ωc_idx_Y hmY, su.Ωc_idx_X hmX]; wr_omega)
  -- 2. `W2`.
  have hW2p := su.pathW2_props
  have hmX' := su.mem_Xb_of_inX (su.wX_inX ha)
  have hmY' := su.mem_Yb_of_inY (su.wY_inY hb)
  have hj₁ : su.Ωc.idxOf (su.wX su.aS) < su.Ωc.length := by rw [su.Ωc_idx_X hmX']; wr_omega
  have hj₂ : su.Ωc.idxOf (su.wY su.bS) < su.Ωc.length := by rw [su.Ωc_idx_Y hmY']; wr_omega
  obtain ⟨W2, hW2Φ, hW2nds, k1, k2, k3, k4, k5⟩ :=
    letterChord_of_tracePathDet hA.1 hA.2.1 su.hole_labs su.Ωc_nodup su.msA.refs
      hCA.1 hCA.2.1 hCA.2.2.1 hCA.2.2.2.1 rfc.hchordA
      hW2p.1 hW2p.2.1 (fun e he => hCA.2.2.2.2 e (hW2p.2.2.2.2.2.1 e he)) hj₁ hj₂
      (by rw [List.getElem_idxOf]; exact hW2p.2.2.1)
      (by rw [List.getElem_idxOf]; exact hW2p.2.2.2.1)
      (fun v hv hvΩ => hW2p.2.2.2.2.2.2 v hv (su.mem_Ωc.mp hvΩ))
      (by rw [letterSteps_of_gt (by rw [su.Ωc_idx_Y hmY', su.Ωc_idx_X hmX']; wr_omega) hj₂,
        su.Ωc_idx_Y hmY', su.Ωc_idx_X hmX']; wr_omega)
  -- 3. `S1`.
  have hS1p := su.rail_props su.aS ha.1 ha.2
  have hcX := su.mem_Xb_of_inX (su.cX_inX ha)
  have hcY := su.mem_Yb_of_inY (su.cY_inY ha)
  have hl₁ : su.Λ.idxOf (su.cX su.aS) < su.Λ.length := by rw [su.Λ_idx_X hcX]; wr_omega
  have hl₂ : su.Λ.idxOf (su.cY su.aS) < su.Λ.length := by rw [su.Λ_idx_Y hcY]; wr_omega
  obtain ⟨S1, hS1Φ, hS1nds, l1, l2, l3, l4, l5⟩ :=
    letterChord_of_tracePathDet hR.1 hR.2.1 su.cap_labs su.Λ_nodup su.msR.refs
      hCR.1 hCR.2.1 hCR.2.2.1 hCR.2.2.2.1 rfc.hchordR
      hS1p.1 hS1p.2.1 (fun e he => hCR.2.2.2.2 e (hS1p.2.2.2.2.1 e he)) hl₁ hl₂
      (by rw [List.getElem_idxOf]; exact hS1p.2.2.1)
      (by rw [List.getElem_idxOf]; exact hS1p.2.2.2.1)
      hS1p.2.2.2.2.2
      (by rw [letterSteps_of_gt (by rw [su.Λ_idx_Y hcY, su.Λ_idx_X hcX]; wr_omega) hl₂,
        su.Λ_idx_Y hcY, su.Λ_idx_X hcX]; wr_omega)
  -- 4. `S2`.
  have hS2p := su.rail_props su.bS hb.1 hb.2
  have hne : (su.ext.rc.emb.pushPath (su.ext.st.rails su.bS)).verts ≠ [] := hS2p.1.1
  have hcX' := su.mem_Xb_of_inX (su.cX_inX hb)
  have hcY' := su.mem_Yb_of_inY (su.cY_inY hb)
  have hm₁ : su.Λ.idxOf (su.cY su.bS) < su.Λ.length := by rw [su.Λ_idx_Y hcY']; wr_omega
  have hm₂ : su.Λ.idxOf (su.cX su.bS) < su.Λ.length := by rw [su.Λ_idx_X hcX']; wr_omega
  obtain ⟨S2, hS2Φ, hS2nds, m1, m2, m3, m4, m5⟩ :=
    letterChord_of_tracePathDet (Q := su.pathS2) hR.1 hR.2.1 su.cap_labs su.Λ_nodup su.msR.refs
      hCR.1 hCR.2.1 hCR.2.2.1 hCR.2.2.2.1 rfc.hchordR
      (Path.reverse_isPathIn hS2p.1) (by simpa [LetterCrossSetup.pathS2, Path.reverse] using hS2p.2.1)
      (fun e he => hCR.2.2.2.2 e (hS2p.2.2.2.2.1 e (by simpa [LetterCrossSetup.pathS2, Path.reverse] using he)))
      hm₁ hm₂
      (by rw [List.getElem_idxOf, LetterCrossSetup.pathS2, Path.reverse_first hne]; exact hS2p.2.2.2.1)
      (by rw [List.getElem_idxOf, LetterCrossSetup.pathS2, Path.reverse_last hne]; exact hS2p.2.2.1)
      (fun v hv hvΛ => by
        rw [LetterCrossSetup.pathS2, Path.reverse_first hne, Path.reverse_last hne]
        exact (hS2p.2.2.2.2.2 v (by simpa [LetterCrossSetup.pathS2, Path.reverse] using hv) hvΛ).symm)
      (by rw [letterSteps_of_lt (by rw [su.Λ_idx_Y hcY', su.Λ_idx_X hcX']; wr_omega) hm₁,
        su.Λ_idx_Y hcY', su.Λ_idx_X hcX']; wr_omega)
  -- 5. Align each `sp.W1/S1/W2/S2` with `lcBuildChordPiece` on `W1/S1/W2/S2`.
  have hW1_eq : (letterCrossStage4 idx st).W1 =
      lcBuildChordPiece su.msA.M'.toNodeMap su.fa.1 su.Ωc (W1.Φ.map Fin.val) W1.nds :=
    cycC.hW1.trans (congrArg₂ (lcBuildChordPiece _ _ _) hW1Φ.symm hW1nds.symm)
  have hW2_eq : (letterCrossStage4 idx st).W2 =
      lcBuildChordPiece su.msA.M'.toNodeMap su.fa.1 su.Ωc (W2.Φ.map Fin.val) W2.nds :=
    cycC.hW2.trans (congrArg₂ (lcBuildChordPiece _ _ _) hW2Φ.symm hW2nds.symm)
  have hS1_eq : (letterCrossStage4 idx st).S1 =
      lcBuildChordPiece su.msR.M'.toNodeMap su.fr.1 su.Λ (S1.Φ.map Fin.val) S1.nds :=
    cycC.hS1.trans (congrArg₂ (lcBuildChordPiece _ _ _) hS1Φ.symm hS1nds.symm)
  have hS2_eq : (letterCrossStage4 idx st).S2 =
      lcBuildChordPiece su.msR.M'.toNodeMap su.fr.1 su.Λ (S2.Φ.map Fin.val) S2.nds :=
    cycC.hS2.trans (congrArg₂ (lcBuildChordPiece _ _ _) hS2Φ.symm hS2nds.symm)
  obtain ⟨hW1_m, hW1_side, ψ0, hψ0_otn, hψ0_bdry⟩ := lcBuildChordPiece_spec_of W1 hW1_eq
  obtain ⟨hW2_m, hW2_side, ψ2, hψ2_otn, hψ2_bdry⟩ := lcBuildChordPiece_spec_of W2 hW2_eq
  obtain ⟨hS1_m, hS1_side, ψ1, hψ1_otn, hψ1_bdry⟩ := lcBuildChordPiece_spec_of S1 hS1_eq
  obtain ⟨hS2_m, hS2_side, ψ3, hψ3_otn, hψ3_bdry⟩ := lcBuildChordPiece_spec_of S2 hS2_eq
  exact ⟨{
    ch := ⟨W1, S1, W2, S2, h1, h2, l1, l2, k1, k2, m1, m2, h3, l3, k3, m3, h4, l4, k4, m4,
      h5, l5, k5, m5⟩
    hW1_m := hW1_m, hS1_m := hS1_m, hW2_m := hW2_m, hS2_m := hS2_m
    hW1_side := hW1_side, hS1_side := hS1_side, hW2_side := hW2_side, hS2_side := hS2_side
    ψ0 := ψ0, hψ0_otn := hψ0_otn, hψ0_bdry := hψ0_bdry
    ψ1 := ψ1, hψ1_otn := hψ1_otn, hψ1_bdry := hψ1_bdry
    ψ2 := ψ2, hψ2_otn := hψ2_otn, hψ2_bdry := hψ2_bdry
    ψ3 := ψ3, hψ3_otn := hψ3_otn, hψ3_bdry := hψ3_bdry
  }⟩

end

end MinorDecomp
