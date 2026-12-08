module

public import MinorDecomp.Nest.Lemma107LetterMaps
public import MinorDecomp.Nest.Lemma107LetterCrossCuts
public import MinorDecomp.Nest.Lemma107LetterTrace
public import MinorDecomp.Nest.Lemma107BandData
public import MinorDecomp.Nest.Lemma107PlanarCrop
import MinorDecomp.Nest.PlanarGapRadials
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Shared kept-side tracing for letter-band gap radial paths

Common annulus-chord tracing machinery shared by crosscap (`LetterCrossRaysSide.lean`) and handle
(`LetterHandleRaysSide.lean`) bands in the proof of Lemma 10.7 (`lem:band-step`):

1. `letterOuter_not_chord_side`: if a simple path `U` in the outer annulus connects `S.sites` to
   `Ωc` while avoiding `W.ν`, then `letterOuter rc msA` is not on the kept side of `W`.
2. `edge_in_maximal_node_seg`: for any edge of a simple path whose endpoints are nodes of `M`,
   finds the maximal node-free interval around it and shows all its edges lie in one cell.
3. `letter_trace_subpath_kept`: traces any subpath of a gap radial path ending in the kept arc of
   `W` onto the kept side of `W`, placing every crossed cell's faces on `W.side` and showing the
   start vertex is a node of `W.piece`.
-/

namespace MinorDecomp

public section

/-- If a simple path `U` in the outer-annulus cells starts on `S.sites`, ends on `Ωc`, and avoids
`W.ν`, then the outer face `letterOuter rc msA` lies on the far (non-kept) side of `W`. -/
theorem letterOuter_not_chord_side {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    (msA : MultiCellStep (letterBM rc.M_out) rc.outerCells)
    {fa : Fin msA.M'.F} {Ωc : List ℕ} (W : LetterChord msA.M'.toNodeMap fa Ωc)
    (hhole_labs : msA.M'.toNodeMap.faceLabs fa = Ωc.map some)
    {U : Path}
    (hU_path : U.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hU_cov : ∀ e ∈ U.edges, ∃ i : Fin rc.outerCells.length, e ∈ rc.outerCells[i].edges)
    (hU_miss_ν : ∀ v ∈ U.verts, v ∉ W.ν)
    (hU_first_site : U.first ∈ S.sites)
    (hU_last_Ωc : U.last ∈ Ωc) :
    ¬ onChosenSide msA.M'.toMap W.C W.side (letterOuter rc msA) := by
  have hA := letterAnnulus_props rc msA
  have hC := letterAnnulus_cells rc msA
  have hU_miss : ∀ v ∈ U.verts, ∀ c ∈ W.C, msA.M'.lab c ≠ some v := by
    intro v hv c hc hlab
    obtain ⟨⟨u, hu, hlu⟩, _⟩ := W.lab_mem c hc
    rw [hlab, Option.some.injEq] at hlu
    exact hU_miss_ν v hv (hlu ▸ hu)
  obtain ⟨r_o, hro, pos_o, _, _, hlab_o⟩ := hA.2.2.2.2.2.2.1
  obtain ⟨io, hio, hio_eq⟩ := List.mem_iff_getElem.mp hU_first_site
  let zs : Fin msA.M'.F := msA.M'.faceStep^[pos_o ⟨io, hio⟩] r_o
  have hzs_f : msA.M'.SameFace (letterOuter rc msA) zs :=
    hro.trans (msA.M'.toMap.sameFace_faceStep_iterate r_o _)
  have hzs_lab : msA.M'.lab zs = some U.first := (hlab_o ⟨io, hio⟩).trans (congrArg some hio_eq)
  have hlast_fl : some U.last ∈ msA.M'.toNodeMap.faceLabs fa := by
    rw [hhole_labs]
    exact List.mem_map_of_mem hU_last_Ωc
  simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hlast_fl
  obtain ⟨ze, ⟨ie, rfl⟩, hze_lab⟩ := hlast_fl
  have hze_f : msA.M'.SameFace fa (msA.M'.faceStep^[ie.1] fa) :=
    msA.M'.toMap.sameFace_faceStep_iterate fa ie.1
  have hed : ∀ k₁ k₂ : Fin rc.outerCells.length, k₁ ≠ k₂ → ∀ e,
      e ∈ rc.outerCells[k₁].edges → e ∉ rc.outerCells[k₂].edges := by
    intro k₁ k₂ hne e he1 he2
    obtain ⟨i, _, huniq⟩ := hC.2.1 e ⟨_, List.getElem_mem k₁.2, he1⟩
    exact hne ((huniq k₁ he1).trans (huniq k₂ he2).symm)
  have hsfs := sameFaceSide_of_path_miss_cycle hA.1 msA.refs hC.1 hed hC.2.2.1 hC.2.2.2.1
    msA.chords_disjoint W.isCycle
    (fun c hc => let ⟨⟨v, _, hl⟩, _⟩ := W.lab_mem c hc; ⟨v, hl⟩)
    hU_path hU_cov hU_miss hzs_lab hze_lab
  intro hkept
  have hfa_kept : onChosenSide msA.M'.toMap W.C W.side fa :=
    Relation.EqvGen.trans _ _ _
      (LetterChord.sameFaceSide_of_sameFace hze_f)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsfs)
        (Relation.EqvGen.trans _ _ _
          (LetterChord.sameFaceSide_of_sameFace hzs_f.symm) hkept))
  exact W.face_not_side (msA.M'.toMap.sameFace_refl fa) hfa_kept

/-- A chord of an outer-annulus cell with at least one terminal off `W.nds` is not on the cut
cycle `W.C`. -/
private theorem letter_chord_not_onCycle {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    (msA : MultiCellStep (letterBM rc.M_out) rc.outerCells)
    {fa : Fin msA.M'.F} {Ωc : List ℕ} (W : LetterChord msA.M'.toNodeMap fa Ωc)
    (hfa_hole : msA.M'.SameFace (letterHole rc msA) fa)
    (i : Fin rc.outerCells.length)
    {a b : ℕ} (ha : a ∈ rc.outerCells[i].ports)
    (hb : b ∈ rc.outerCells[i].ports) (hab : a ≠ b)
    (hoff : a ∉ W.nds ∨ b ∉ W.nds) :
    ¬ msA.M'.OnCycle W.C ((msA.refs i).chord a b) := by
  have hch_off := letterAnnulus_chord_off rc msA i ha hb hab
  apply W.not_onCycle
  · intro h; exact hch_off.1 (hfa_hole.trans h)
  · intro h; exact hch_off.2.1 (hfa_hole.trans h)
  · intro c hc hse
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
    have hlab_c := W.hlab ⟨m, hm⟩
    have hlab_ch := (msA.refs i).chord_lab a ha b hb hab
    have hA := (letterAnnulus_props rc msA).1
    have hmem_a : a ∈ W.nds ∧ b ∈ W.nds := by
      rcases (Map.sameEdge_iff hA.1).mp hse with h | h | h | h
      · have h1 : some a = some (W.nds[m]'(by have := W.hlen; omega)) :=
          hlab_ch.1.symm.trans (h.symm ▸ hlab_c.1)
        have h2 : some b = some (W.nds[m + 1]'(by have := W.hlen; omega)) :=
          hlab_ch.2.symm.trans (by rw [h]; exact hlab_c.2)
        exact ⟨Option.some.inj h1 ▸ List.getElem_mem _, Option.some.inj h2 ▸ List.getElem_mem _⟩
      · have h1 : some a = some (W.nds[m + 1]'(by have := W.hlen; omega)) :=
          hlab_ch.1.symm.trans (h.symm ▸ hlab_c.2)
        have h2 : some b = some (W.nds[m]'(by have := W.hlen; omega)) :=
          hlab_ch.2.symm.trans (by rw [h, hA.1.t0_t0]; exact hlab_c.1)
        exact ⟨Option.some.inj h1 ▸ List.getElem_mem _, Option.some.inj h2 ▸ List.getElem_mem _⟩
      · have h1 : some a = some (W.nds[m]'(by have := W.hlen; omega)) :=
          hlab_ch.1.symm.trans (by rw [h, (hA.2.1 _).2]; exact hlab_c.1)
        have h2 : some b = some (W.nds[m + 1]'(by have := W.hlen; omega)) :=
          hlab_ch.2.symm.trans (by rw [h, hA.1.t0_t2, (hA.2.1 _).2]; exact hlab_c.2)
        exact ⟨Option.some.inj h1 ▸ List.getElem_mem _, Option.some.inj h2 ▸ List.getElem_mem _⟩
      · have h1 : some a = some (W.nds[m + 1]'(by have := W.hlen; omega)) :=
          hlab_ch.1.symm.trans (by rw [h, hA.1.t0_t2, (hA.2.1 _).2]; exact hlab_c.2)
        have h2 : some b = some (W.nds[m]'(by have := W.hlen; omega)) :=
          hlab_ch.2.symm.trans (by rw [h, hA.1.t0_t0, (hA.2.1 _).2]; exact hlab_c.1)
        exact ⟨Option.some.inj h1 ▸ List.getElem_mem _, Option.some.inj h2 ▸ List.getElem_mem _⟩
    rcases hoff with h | h
    · exact h hmem_a.1
    · exact h hmem_a.2

/-- If a chord of cell `i` lies on the kept side of `W` and has a terminal off `W.nds`, then both
`faceA` and `faceB` of cell `i` lie on the kept side of `W`. -/
private theorem letter_cell_faces_kept {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    (msA : MultiCellStep (letterBM rc.M_out) rc.outerCells)
    {fa : Fin msA.M'.F} {Ωc : List ℕ} (W : LetterChord msA.M'.toNodeMap fa Ωc)
    (hfa_hole : msA.M'.SameFace (letterHole rc msA) fa)
    (i : Fin rc.outerCells.length)
    {a b : ℕ} (ha : a ∈ rc.outerCells[i].ports)
    (hb : b ∈ rc.outerCells[i].ports) (hab : a ≠ b)
    (hside : onChosenSide msA.M'.toMap W.C W.side ((msA.refs i).chord a b))
    (hoff : a ∉ W.nds ∨ b ∉ W.nds) :
    onChosenSide msA.M'.toMap W.C W.side (msA.refs i).faceA ∧
    onChosenSide msA.M'.toMap W.C W.side (msA.refs i).faceB := by
  have hfA : onChosenSide msA.M'.toMap W.C W.side (msA.refs i).faceA :=
    Relation.EqvGen.trans _ _ _
      (LetterChord.sameFaceSide_of_sameFace ((msA.refs i).chord_sameFace_faceA a ha b hb hab).symm)
      hside
  refine ⟨hfA, ?_⟩
  by_cases h2 : rc.outerCells[i].ports.length = 2
  · have ht2 := W.t2_side hside (letter_chord_not_onCycle rc msA W hfa_hole i ha hb hab hoff)
    exact Relation.EqvGen.trans _ _ _
      (LetterChord.sameFaceSide_of_sameFace ((msA.refs i).chord_t2_faceB_of_two h2 a ha b hb hab).symm)
      ht2
  · rw [(msA.refs i).faceB_eq_of_ne_two h2]
    exact hfA

/-- For any edge `e` of a simple path `P` whose endpoints are nodes of `M`, there is a maximal
node-free index interval `[p, q]` around `e` such that every edge of `P` in `[p, q)` lies in the
same cell as `e`. -/
theorem edge_in_maximal_node_seg {G : Graph} {M : NodeMap}
    {cs : List Cell}
    (hcells_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ i : Fin cs.length, e ∈ cs[i].edges ∧ ∀ i' : Fin cs.length, e ∈ cs[i'].edges → i' = i)
    (hcells_shared : ∀ i j : Fin cs.length, i ≠ j →
      ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    {P : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hfirst_n : M.IsNode P.first) (hlast_n : M.IsNode P.last)
    (hP_edges : ∀ e ∈ P.edges, ∃ c ∈ cs, e ∈ c.edges)
    {t : ℕ} (ht : t < P.edges.length) :
    ∃ (p q : ℕ) (hp : p < q) (hq : q < P.verts.length) (i : Fin cs.length),
      p ≤ t ∧ t < q ∧
      M.IsNode (P.verts[p]'(by omega)) ∧ M.IsNode (P.verts[q]'hq) ∧
      (∀ r (_ : p < r) (_ : r < q), ¬ M.IsNode (P.verts[r]'(by omega))) ∧
      P.edges[p]'(by have := hP.2.2.1; omega) ∈ cs[i].edges ∧
      P.edges[t]'ht ∈ cs[i].edges := by
  classical
  have hEL := hP.2.2.1
  have h0_n : M.IsNode (P.verts[0]'(by omega)) := by
    rw [← letterPath_first_eq (by omega)]; exact hfirst_n
  have hl_n : M.IsNode (P.verts[P.verts.length - 1]'(by omega)) := by
    rw [← letterPath_last_eq (by omega)]; exact hlast_n
  -- `p` = largest node index `≤ t`.
  let preSet := (Finset.range (t + 1)).filter fun r =>
    ∃ hr : r < P.verts.length, M.IsNode (P.verts[r]'hr)
  have hpre_ne : preSet.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, h0_n⟩⟩
  let p := preSet.max' hpre_ne
  have hp_mem := Finset.mem_filter.mp (Finset.max'_mem preSet hpre_ne)
  have hp_le : p ≤ t := by have := Finset.mem_range.mp hp_mem.1; omega
  have hp_n : M.IsNode (P.verts[p]'(by omega)) := hp_mem.2.2
  have hp_max : ∀ r (hr : r < P.verts.length), p < r → r ≤ t → ¬ M.IsNode (P.verts[r]'hr) := by
    intro r hr h1 h2 hn
    have hle := Finset.le_max' preSet r (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hr, hn⟩)
    omega
  -- `q` = smallest node index `> t`.
  have hq_ex : ∃ q : ℕ, t < q ∧ ∃ hq : q < P.verts.length, M.IsNode (P.verts[q]'hq) :=
    ⟨P.verts.length - 1, by omega, by omega, hl_n⟩
  let q := Nat.find hq_ex
  have hq_spec := Nat.find_spec hq_ex
  have hq_gt : t < q := hq_spec.1
  have hq_lt : q < P.verts.length := hq_spec.2.1
  have hq_n : M.IsNode (P.verts[q]'hq_lt) := hq_spec.2.2
  have hq_min : ∀ r (hr : r < P.verts.length), t < r → r < q → ¬ M.IsNode (P.verts[r]'hr) := by
    intro r hr h1 h2 hn
    exact Nat.find_min hq_ex h2 ⟨h1, hr, hn⟩
  have hmid : ∀ r (hr1 : p < r) (hr2 : r < q), ¬ M.IsNode (P.verts[r]'(by omega)) := by
    intro r hr1 hr2
    by_cases hrt : r ≤ t
    · exact hp_max r (by omega) hr1 hrt
    · exact hq_min r (by omega) (by omega) hr2
  obtain ⟨i, hi_mem, _⟩ := hcells_cov (P.edges[p]'(by omega))
    (hP_edges _ (List.getElem_mem (by omega)))
  have hsame : ∀ d, ∀ _hd : p + d ≤ t, P.edges[p + d]'(by omega) ∈ cs[i].edges := by
    intro d
    induction d with
    | zero => intro _; simpa using hi_mem
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      obtain ⟨j, hj_mem, _⟩ := hcells_cov (P.edges[p + (d + 1)]'(by omega))
        (hP_edges _ (List.getElem_mem (by omega)))
      by_cases hij : i = j
      · exact hij ▸ hj_mem
      · exfalso
        have hv1 : P.verts[p + d + 1]'(by omega) ∈ cs[i].verts := by
          obtain ⟨hlt, h1, h2⟩ := hcells_edges _ (List.getElem_mem i.2) _ hprev
          have hJ := (hP.2.2.2.2 ⟨p + d, by omega⟩).2.2
          simp only [Fin.getElem_fin] at hJ
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hJ
          have heq : G.edge ⟨P.edges[p + d]'(by omega), (hP.2.2.2.2 ⟨p + d, by omega⟩).1⟩ =
              G.edge ⟨P.edges[p + d]'(by omega), hlt⟩ := rfl
          rw [heq] at hJ
          rcases hJ with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact hb ▸ h2
          · exact ha ▸ h1
        have hv2 : P.verts[p + d + 1]'(by omega) ∈ cs[j].verts := by
          obtain ⟨hlt, h1, h2⟩ := hcells_edges _ (List.getElem_mem j.2) _ hj_mem
          have hJ := (hP.2.2.2.2 ⟨p + (d + 1), by omega⟩).2.2
          simp only [Fin.getElem_fin] at hJ
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hJ
          have heq : G.edge ⟨P.edges[p + (d + 1)]'(by omega), (hP.2.2.2.2 ⟨p + (d + 1), by omega⟩).1⟩ =
              G.edge ⟨P.edges[p + (d + 1)]'(by omega), hlt⟩ := rfl
          rw [heq] at hJ
          rcases hJ with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact ha ▸ h1
          · exact hb ▸ h2
        exact hmid (p + d + 1) (by omega) (by omega) (hcells_shared i j hij _ hv1 hv2)
  have ht_in : P.edges[t]'ht ∈ cs[i].edges := by
    have h := hsame (t - p) (by omega)
    exact (show P.edges[t]'ht = P.edges[p + (t - p)]'(by omega) by congr 1; omega) ▸ h
  exact ⟨p, q, by omega, hq_lt, i, hp_le, hq_gt, hp_n, hq_n, hmid, hi_mem, ht_in⟩

/-- **Core kept-side tracing lemma (shared by crosscap and handle bands).**
Let `t₀ < fg` be an annulus node on a simple path `P` such that `P[fg]` sits strictly inside the
kept arc of `W` (and off `W.nds`), all strictly intermediate vertices `P[t]` (`t₀ < t < fg`) miss
`W.ν`, and every edge of `P.subpath t₀ fg` belongs to an outer-annulus cell. Then:
1. `P[t₀]` is a node of `W.piece`;
2. every edge of `P.subpath t₀ fg` belongs to an outer-annulus cell whose two faces lie on the
   kept side of `W`. -/
theorem letter_trace_subpath_kept {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    (msA : MultiCellStep (letterBM rc.M_out) rc.outerCells)
    {fa : Fin msA.M'.F} {Ωc : List ℕ} (W : LetterChord msA.M'.toNodeMap fa Ωc)
    (hfa_hole : msA.M'.SameFace (letterHole rc msA) fa)
    (hhole_labs : msA.M'.toNodeMap.faceLabs fa = Ωc.map some)
    {P : Path} {fg : ℕ} (hfg : fg < P.verts.length)
    (hP_path : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hfg_Ωc : P.verts[fg]'hfg ∈ Ωc)
    (hfg_arc : ∃ d : ℕ, 0 < d ∧ d < W.steps ∧ Ωc.getD ((W.i₂ + d) % Ωc.length) 0 = P.verts[fg]'hfg)
    (hfg_not_nds : P.verts[fg]'hfg ∉ W.nds)
    {t₀ : ℕ} (ht₀ : t₀ < fg)
    (ht₀_node : msA.M'.IsNode (P.verts[t₀]'(lt_trans ht₀ hfg)))
    (hmiss : ∀ t (ht : t < fg), t₀ < t → P.verts[t]'(lt_trans ht hfg) ∉ W.ν)
    (hSub_edges : ∀ e ∈ (P.subpath t₀ fg).edges, ∃ c ∈ rc.outerCells, e ∈ c.edges) :
    W.piece.IsNode (P.verts[t₀]'(lt_trans ht₀ hfg)) ∧
    ∀ e ∈ (P.subpath t₀ fg).edges,
      ∃ i : Fin rc.outerCells.length, e ∈ rc.outerCells[i].edges ∧
        onChosenSide msA.M'.toMap W.C W.side (msA.refs i).faceA ∧
        onChosenSide msA.M'.toMap W.C W.side (msA.refs i).faceB := by
  have hA := letterAnnulus_props rc msA
  have hC := letterAnnulus_cells rc msA
  obtain ⟨d, hd0, hd_lt, hd_eq⟩ := hfg_arc
  let Psub := P.subpath t₀ fg
  let Prev := Psub.reverse
  have hPsub_path : Psub.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.subpath_isPathIn hP_path (le_of_lt ht₀) hfg
  have hPrev_path : Prev.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.reverse_isPathIn hPsub_path
  have hPsub_vlen : Psub.verts.length = fg - t₀ + 1 := Path.subpath_verts_length P t₀ fg
  have hPrev_vlen : Prev.verts.length = fg - t₀ + 1 := by simp [Prev, Path.reverse, hPsub_vlen]
  have hPrev_len : 2 ≤ Prev.verts.length := by omega
  have hPrev_first : Prev.first = P.verts[fg]'hfg := by
    rw [Path.reverse_first hPsub_path.1, Path.subpath_last (le_of_lt ht₀) hfg]
  have hPrev_last : Prev.last = P.verts[t₀]'(lt_trans ht₀ hfg) := by
    rw [Path.reverse_last hPsub_path.1, Path.subpath_first (le_of_lt ht₀) hfg]
  have hPrev_first_n : msA.M'.IsNode Prev.first := by
    rw [hPrev_first]
    have hm : some (P.verts[fg]'hfg) ∈ msA.M'.toNodeMap.faceLabs fa := by
      rw [hhole_labs]
      exact List.mem_map_of_mem hfg_Ωc
    simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
    obtain ⟨z, -, hlab⟩ := hm
    exact ⟨z, hlab⟩
  have hPrev_last_n : msA.M'.IsNode Prev.last := hPrev_last.symm ▸ ht₀_node
  have hPrev_edges : ∀ e ∈ Prev.edges, ∃ c ∈ rc.outerCells, e ∈ c.edges :=
    fun e he => hSub_edges e (List.mem_reverse.mp he)
  obtain ⟨Ψ, nds, hΨ_pos, hnds_len, hnds_nd, hhead, hlast, hnds_iff, hΨ_props, _, _, _,
      hΨ_link, _, hΨ_seg⟩ :=
    traceSimplePath_in_cells hA.1 msA.refs hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
      msA.chords_disjoint hPrev_path hPrev_len hPrev_first_n hPrev_last_n hPrev_edges
  have hnds0 : nds[0]'(by omega) = P.verts[fg]'hfg := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact (Option.some.inj hhead).trans hPrev_first
  have hndsL : nds[Ψ.length]'(by omega) = P.verts[t₀]'(lt_trans ht₀ hfg) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    have hidx : nds[nds.length - 1]'(by omega) = nds[Ψ.length]'(by omega) := by congr 1; omega
    exact (hidx.symm.trans (Option.some.inj hlast)).trans hPrev_last
  have hinner_miss : ∀ m (hm0 : 0 < m) (hmL : m < Ψ.length), nds[m]'(by omega) ∉ W.ν := by
    intro m hm0 hmL
    have hv_prev : nds[m]'(by omega) ∈ Prev.verts := ((hnds_iff _).mp (List.getElem_mem _)).1
    have hv_sub : nds[m]'(by omega) ∈ Psub.verts := List.mem_reverse.mp hv_prev
    obtain ⟨t, ht1, ht2, ht_lt, hteq⟩ := (Path.mem_subpath_verts_iff (le_of_lt ht₀) hfg _).mp hv_sub
    have ht_ne0 : t ≠ t₀ := by
      rintro rfl
      have h1 : nds[m]'(by omega) = nds[Ψ.length]'(by omega) := hteq.symm.trans hndsL.symm
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h1
      omega
    have ht_nefg : t ≠ fg := by
      rintro rfl
      have h1 : nds[m]'(by omega) = nds[0]'(by omega) := hteq.symm.trans hnds0.symm
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h1
      omega
    rw [← hteq]
    exact hmiss t (by omega) (by omega)
  have hΨ_side : ∀ c ∈ Ψ, onChosenSide msA.M'.toMap W.C W.side c := by
    let f0 : Fin Ψ.length := ⟨0, hΨ_pos⟩
    have h0_eq : Ψ[0]'hΨ_pos = Ψ[f0] := rfl
    apply W.path_side d hd0 hd_lt hΨ_pos
    · rw [h0_eq, (hΨ_props f0).1]
      change some (nds[0]'(by omega)) = _
      rw [hnds0, hd_eq]
    · obtain ⟨i₀, -, ha₀, hb₀, hch₀⟩ := (hΨ_props f0).2.2
      have hne₀ : nds[0]'(by omega) ≠ nds[1]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hnds_nd).mp h; omega
      rw [h0_eq, hch₀]
      intro hsf
      exact (letterAnnulus_chord_off rc msA i₀ ha₀ hb₀ hne₀).1 (hfa_hole.trans hsf)
    · intro m hm
      exact hΨ_link ⟨m, by omega⟩ hm
    · intro m hm
      exact ⟨nds[m + 1]'(by omega), (hΨ_props ⟨m, by omega⟩).2.1,
        hinner_miss (m + 1) (by omega) hm⟩
  constructor
  · have hlast_side : onChosenSide msA.M'.toMap W.C W.side
        (msA.M'.t0 (Ψ[Ψ.length - 1]'(by omega))) :=
      Relation.EqvGen.trans _ _ _
        (LetterChord.sameFaceSide_of_sameFace (msA.M'.toMap.sameFace_t0 _).symm)
        (hΨ_side _ (List.getElem_mem _))
    have hlast_lab : msA.M'.lab (msA.M'.t0 (Ψ[Ψ.length - 1]'(by omega))) =
        some (P.verts[t₀]'(lt_trans ht₀ hfg)) := by
      have h := (hΨ_props ⟨Ψ.length - 1, by omega⟩).2.1
      dsimp only at h
      have hidx : nds[Ψ.length - 1 + 1]'(by omega) = nds[Ψ.length]'(by omega) := by congr 1; omega
      exact h.trans (congrArg some (hidx.trans hndsL))
    exact W.node_of hlast_side hlast_lab
  · intro e he
    have he_rev : e ∈ Prev.edges := List.mem_reverse.mpr he
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he_rev
    obtain ⟨p, q, hpq, hq_lt, i, -, -, hp_n, hq_n, hmid, hp_edge, ht_edge⟩ :=
      edge_in_maximal_node_seg hC.1 hC.2.1 hC.2.2.2.1 hPrev_path hPrev_first_n hPrev_last_n
        hPrev_edges ht
    obtain ⟨hp_port, hq_port, m, hΨm⟩ := hΨ_seg p q hpq hq_lt hp_n hq_n hmid i hp_edge
    have hne_pq : Prev.verts[p]'(by omega) ≠ Prev.verts[q]'hq_lt := fun h => by
      have := (List.Nodup.getElem_inj_iff hPrev_path.2.1).mp h; omega
    have hside_ch : onChosenSide msA.M'.toMap W.C W.side
        ((msA.refs i).chord (Prev.verts[p]'(by omega)) (Prev.verts[q]'hq_lt)) :=
      hΨm ▸ hΨ_side _ (List.getElem_mem m.2)
    have hp_not_nds : Prev.verts[p]'(by omega) ∉ W.nds := by
      by_cases hp0 : p = 0
      · have h0 : Prev.verts[p]'(by omega) = P.verts[fg]'hfg := by
          subst hp0
          exact (letterPath_first_eq (by omega)).symm.trans hPrev_first
        rw [h0]
        exact hfg_not_nds
      · have hpmem : Prev.verts[p]'(by omega) ∈ Psub.verts :=
          List.mem_reverse.mp (List.getElem_mem (l := Prev.verts) (by omega))
        obtain ⟨r, hr1, hr2, hr_lt, hreq⟩ :=
          (Path.mem_subpath_verts_iff (le_of_lt ht₀) hfg _).mp hpmem
        have hr_ne0 : r ≠ t₀ := by
          rintro rfl
          have hlast_eq : Prev.verts[Prev.verts.length - 1]'(by omega) = Prev.verts[p]'(by omega) :=
            (letterPath_last_eq (by omega)).symm.trans (hPrev_last.trans hreq)
          have := (List.Nodup.getElem_inj_iff hPrev_path.2.1).mp hlast_eq
          omega
        have hr_nefg : r ≠ fg := by
          rintro rfl
          have hfirst_eq : Prev.verts[0]'(by omega) = Prev.verts[p]'(by omega) :=
            (letterPath_first_eq (by omega)).symm.trans (hPrev_first.trans hreq)
          have := (List.Nodup.getElem_inj_iff hPrev_path.2.1).mp hfirst_eq
          omega
        intro hnds_p
        have hvν_p : Prev.verts[p]'(by omega) ∈ W.ν := by
          rw [W.nds_eq] at hnds_p
          rw [W.ν_eq]
          simp only [List.mem_append, List.mem_singleton] at hnds_p ⊢
          rcases hnds_p with (h1 | hmid) | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr hmid)
          · right
            have hst_pos : 0 < W.steps := W.steps_spec.1
            have hst_le : W.steps ≤ Ωc.length := le_of_lt W.steps_spec.2.1
            have h0_lt : 0 < ((Ωc.rotate W.i₂).take W.steps).length := by
              simp only [List.length_take, List.length_rotate]; omega
            have h0_eq : ((Ωc.rotate W.i₂).take W.steps)[0]'h0_lt = Ωc[W.i₂]'W.hi₂ := by
              rw [List.getElem_take, List.getElem_rotate]
              congr 1
              rw [Nat.zero_add, Nat.mod_eq_of_lt W.hi₂]
            rw [h2, ← h0_eq]
            exact List.getElem_mem h0_lt
        exact hmiss r (by omega) (by omega) (hreq.symm ▸ hvν_p)
    obtain ⟨hfA, hfB⟩ :=
      letter_cell_faces_kept rc msA W hfa_hole i hp_port hq_port hne_pq hside_ch (Or.inl hp_not_nds)
    exact ⟨i, ht_edge, hfA, hfB⟩

/-! ## Shared unpack, direct gap radial, join-node, and assembly lemmas -/

theorem letter_mem_faceLabs_exists_sameFace {M : NodeMap} {f : Fin M.F} {v : ℕ}
    (h : some v ∈ M.faceLabs f) : ∃ z : Fin M.F, M.SameFace f z ∧ M.lab z = some v := by
  simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at h
  obtain ⟨z, ⟨i, rfl⟩, hl⟩ := h
  exact ⟨_, M.toMap.sameFace_faceStep_iterate f i.1, hl⟩

theorem letter_fOpen_lab_of_mem_ports {G : Graph} {n : ℕ} (sph : BandSphere G n)
    {v : ℕ} (hvp : v ∈ sph.ports) :
    ∃ z : Fin sph.M.F, sph.M.SameFace sph.fOpen z ∧ sph.M.lab z = some v := by
  obtain ⟨r, hr, pos, _, _, hlab⟩ := sph.ports_app
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvp
  exact ⟨sph.M.faceStep^[pos ⟨i, hi⟩] r,
    hr.trans (sph.M.toMap.sameFace_faceStep_iterate r _), hlab ⟨i, hi⟩⟩

theorem letter_sublist_dropLast_of_not_last {l a : List ℕ} (hane : a ≠ [])
    (hsub : l.Sublist a) (hnl : a.getLast hane ∉ l) : l.Sublist a.dropLast := by
  have hsp : a.dropLast ++ [a.getLast hane] = a := List.dropLast_append_getLast hane
  rw [← hsp] at hsub
  obtain ⟨l₁, l₂, hl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hsub
  have hl₂ : l₂ = [] := by
    rcases List.sublist_singleton.mp hs₂ with h | h
    · exact h
    · exfalso; apply hnl; rw [hl, h]; simp
  rw [hl, hl₂, List.append_nil]
  exact hs₁

theorem letter_firstContact_eq_getElem {Q : Path} {Cy : Cycle}
    {t : ℕ} (ht : t < Q.verts.length) (htC : Q.verts[t]'ht ∈ Cy.verts) :
    let idx := Q.verts.findIdx (fun v => decide (v ∈ Cy.verts))
    idx ≤ t ∧ (∃ hidx : idx < Q.verts.length,
      (firstContactPrefix Q Cy).last = Q.verts[idx]'hidx ∧ Q.verts[idx]'hidx ∈ Cy.verts) := by
  intro idx
  have hle : idx ≤ t := by
    by_contra hlt
    have hnot := List.not_of_lt_findIdx (p := fun v => decide (v ∈ Cy.verts)) (xs := Q.verts)
      (i := t) (by wr_omega)
    simp only [decide_eq_false_iff_not] at hnot
    exact hnot htC
  have hidx_lt : idx < Q.verts.length := lt_of_le_of_lt hle ht
  have hidx_mem : Q.verts[idx]'hidx_lt ∈ Cy.verts := by
    have h := List.findIdx_getElem (p := fun v => decide (v ∈ Cy.verts)) (xs := Q.verts)
      (w := hidx_lt)
    simpa only [decide_eq_true_eq] using h
  refine ⟨hle, hidx_lt, ?_, hidx_mem⟩
  have hlen : (firstContactPrefix Q Cy).verts.length = idx + 1 := by
    unfold firstContactPrefix; simp only [List.length_take]; wr_omega
  rw [letterPath_last_eq (by wr_omega)]
  unfold firstContactPrefix
  simp only [List.getElem_take]
  congr 1; simp only [List.length_take]; wr_omega

theorem letter_ray_contacts {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    (sph : BandSphere S.graph n) (D : Fin (3 * n + 3) → Cycle)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = D ⟨i.1, by wr_omega⟩)
    {Q : Path} {fg : ℕ} (hfg : fg < Q.verts.length)
    (hQ_orth : T.IsOrthogonal arcChoice hs
      (fun r => T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) C Q)
    (hCg : Q.verts[fg]'hfg ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts)
    (hrings : ∀ i3 : Fin (3 * n + 3),
      ∀ v, (v ∈ (Q.subpath 0 fg).verts ∧ v ∈ (D i3).verts) ↔
        (v ∈ Q.verts ∧ v ∈ (C ⟨c + Wall.lemma106L p + 1 + 1 + i3.1, by
          have := i3.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts))
    (i : Fin (3 * n + 2)) :
    (∀ j ≤ fg, (Q.verts.getD j 0 ∈ (sph.D i).verts ↔
      Q.verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
        have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
    ∀ j < Q.verts.length,
      Q.verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
        have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
      j < fg := by
  let i3 : Fin (3 * n + 3) := ⟨i.1, by wr_omega⟩
  have hiff := hrings i3
  have hr_eq : (⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
      have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩ : Fin s) =
      ⟨c + Wall.lemma106L p + 1 + 1 + i3.1, by
        have := i3.2; have := bandStep_g_room hn hc_room; wr_omega⟩ := by
    ext; dsimp only [i3]; wr_omega
  rw [hD i, hr_eq]
  constructor
  · intro j hj
    have hj_lt : j < Q.verts.length := lt_of_le_of_lt hj hfg
    rw [List.getD_eq_getElem _ _ hj_lt]
    have hv_out : Q.verts[j]'hj_lt ∈ (Q.subpath 0 fg).verts :=
      (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩
    have h := hiff (Q.verts[j]'hj_lt)
    exact ⟨fun hD' => (h.mp ⟨hv_out, hD'⟩).2, fun hC' => (h.mpr ⟨List.getElem_mem hj_lt, hC'⟩).2⟩
  · intro j hj hC
    rw [List.getD_eq_getElem _ _ hj] at hC
    have hv_out : Q.verts[j]'hj ∈ (Q.subpath 0 fg).verts :=
      ((hiff _).mpr ⟨List.getElem_mem hj, hC⟩).1
    obtain ⟨q, -, hq_le, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mp hv_out
    have hqj : q = j := (List.Nodup.getElem_inj_iff hQ_orth.1.1.2.1).mp hq_eq
    subst hqj
    rcases lt_or_eq_of_le hq_le with hlt | rfl
    · exact hlt
    · exfalso
      have hne : (⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩ : Fin s) ≠
          ⟨c + Wall.lemma106L p + 1 + 1 + i3.1, by
            have := i3.2; have := bandStep_g_room hn hc_room; wr_omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; wr_omega
      exact Set.disjoint_left.mp (hN.disjoint _ _ hne) hCg hC

theorem letter_ray_off {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    {Z Z_g : Finset ℕ} (hZ : ∀ z ∈ Z, ∃ u ∈ Z_g, z = rc.emb.vEmb u)
    (hZ_miss : ∀ v ∈ Z_g.image rc.emb.vEmb, v ∉ (T.outerSubgraph arcChoice rc.Γ_g).verts)
    {Q : Path} {fg : ℕ} (hfg : fg < Q.verts.length)
    (hPout : ∀ v ∈ (Q.subpath 0 fg).verts, v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts)
    {j : ℕ} (hj : j ≤ fg) : Q.verts.getD j 0 ∉ Z := by
  intro hvZ
  have hj_lt : j < Q.verts.length := lt_of_le_of_lt hj hfg
  rw [List.getD_eq_getElem _ _ hj_lt] at hvZ
  obtain ⟨u, hu, heq⟩ := hZ _ hvZ
  have hv_img : Q.verts[j]'hj_lt ∈ Z_g.image rc.emb.vEmb :=
    Finset.mem_image.mpr ⟨u, hu, heq.symm⟩
  have hv_out : Q.verts[j]'hj_lt ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts :=
    hPout _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩)
  exact hZ_miss _ hv_img hv_out

theorem letter_ray_gap_hw {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    (sph : BandSphere S.graph n) (D : Fin (3 * n + 3) → Cycle)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = D ⟨i.1, by wr_omega⟩)
    {Q : Path} {fg : ℕ} (hfg : fg < Q.verts.length)
    (hQ_orth : T.IsOrthogonal arcChoice hs
      (fun r => T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) C Q)
    (i : Fin (3 * n + 2))
    (hcont :
      (∀ j ≤ fg, (Q.verts.getD j 0 ∈ (sph.D i).verts ↔
        Q.verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
          have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
      ∀ j < Q.verts.length,
        Q.verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
          have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
        j < fg) :
    (firstContactPrefix Q (sph.D i)).last ∈ (Q.subpath 0 fg).verts ∧
    (firstContactPrefix Q (sph.D i)).last ∈ (D ⟨i.1, by wr_omega⟩).verts := by
  obtain ⟨a₀, a₁, ha01, ha1_lt, ha_iff, _⟩ := hQ_orth.2
    ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
      have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩
  have ha0_lt : a₀ < Q.verts.length := lt_of_le_of_lt ha01 ha1_lt
  have ha0_C : Q.verts.getD a₀ 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
      have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts := by
    rw [List.getD_eq_getElem _ _ ha0_lt]
    exact (ha_iff ⟨a₀, ha0_lt⟩).mpr ⟨le_refl _, ha01⟩
  have ha0_lt_fg : a₀ < fg := hcont.2 a₀ ha0_lt ha0_C
  have ha0_D : Q.verts[a₀]'ha0_lt ∈ (sph.D i).verts := by
    rw [← List.getD_eq_getElem _ _ ha0_lt]
    exact (hcont.1 a₀ (le_of_lt ha0_lt_fg)).mpr ha0_C
  obtain ⟨hidx_le, hidx_lt, hlast_eq, hidx_D⟩ := letter_firstContact_eq_getElem ha0_lt ha0_D
  refine ⟨?_, by rw [hlast_eq, ← hD i]; exact hidx_D⟩
  rw [hlast_eq]
  exact (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr
    ⟨_, Nat.zero_le _, le_of_lt (lt_of_le_of_lt hidx_le ha0_lt_fg), hidx_lt, rfl⟩

theorem letter_ray_leg_outside {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    (sph : BandSphere S.graph n) {Q : Path} {fg : ℕ} (hfg : fg < Q.verts.length)
    (hQ_orth : T.IsOrthogonal arcChoice hs
      (fun r => T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) C Q)
    {j : ℕ} (hj : j ≤ fg)
    (hj_D : Q.verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts)
    (hcont_top : ∀ j' ≤ fg, Q.verts.getD j' 0 ∈ (sph.D (BandSphere.top n)).verts ↔
      Q.verts.getD j' 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
        have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts) :
    ∀ v ∈ (Q.subpath 0 j).verts,
      v ∉ (T.ringClosedInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).verts := by
  have hj_lt : j < Q.verts.length := lt_of_le_of_lt hj hfg
  let r₁ : Fin s := ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
    have := bandStep_g_room hn hc_room; wr_omega⟩
  let r₂ : Fin s := ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
    have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩
  have hr12 : r₁ < r₂ := Fin.mk_lt_mk.mpr (by dsimp only [r₁, r₂, BandSphere.top]; wr_omega)
  have hj_C2 : Q.verts[j]'hj_lt ∈ (C r₂).verts := by
    rw [← List.getD_eq_getElem _ _ hj_lt]
    exact (hcont_top j hj).mp hj_D
  obtain ⟨a₀_1, a₁_1, a₀_2, a₁_2, _, hlt12, _, _, hV1, hV2, hpref, _⟩ :=
    T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN hQ_orth hr12
  have hj_le : j ≤ a₁_2 := ((hV2 ⟨j, hj_lt⟩).mp hj_C2).2
  intro v hv hmem
  obtain ⟨q, -, hqj, hq_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hj_lt v).mp hv
  have hq_le : q ≤ a₁_2 := le_trans hqj hj_le
  rcases hmem with hI | hC1
  · exact (hpref q hq_le).2 hI
  · have hq1 := ((hV1 ⟨q, hq_lt⟩).mp hC1).1
    dsimp only at hq1
    wr_omega

theorem letter_ray_orth {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    (sph : BandSphere S.graph n) {Q : Path} {fg : ℕ} (hfg : fg < Q.verts.length)
    (hQ_orth : T.IsOrthogonal arcChoice hs
      (fun r => T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) C Q)
    (hcont : ∀ (i : Fin (3 * n + 2)) (j' : ℕ), j' ≤ fg →
      (Q.verts.getD j' 0 ∈ (sph.D i).verts ↔
        Q.verts.getD j' 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
          have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts))
    {j : ℕ} (hj : j ≤ fg)
    (hj_D : Q.verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts)
    (i : Fin (3 * n + 2))
    (hPout_orth : IsOrthogonalToCycle (Q.subpath 0 fg) (sph.D i)) :
    IsOrthogonalToCycle (Q.subpath j fg) (sph.D i) := by
  have hj_lt : j < Q.verts.length := lt_of_le_of_lt hj hfg
  have hEL : Q.edges.length + 1 = Q.verts.length := hQ_orth.1.1.2.2.1
  obtain ⟨a₀, a₁, ha01, ha1_lt, hv_iff, he_iff⟩ := hPout_orth
  have hPout_vlen : (Q.subpath 0 fg).verts.length = fg + 1 := by
    simpa using Path.subpath_verts_length Q 0 fg
  have hPout_elen : (Q.subpath 0 fg).edges.length = fg := by
    simpa using Path.subpath_edges_length Q 0 fg
  have hsub_vlen : (Q.subpath j fg).verts.length = fg - j + 1 := Path.subpath_verts_length Q j fg
  have hsub_elen : (Q.subpath j fg).edges.length = fg - j := Path.subpath_edges_length Q j fg
  have hv_iff' : ∀ q (hq : q ≤ fg),
      Q.verts[q]'(lt_of_le_of_lt hq hfg) ∈ (sph.D i).verts ↔ a₀ ≤ q ∧ q ≤ a₁ := by
    intro q hq
    have hget : (Q.subpath 0 fg).verts[q]'(by wr_omega) = Q.verts[q]'(lt_of_le_of_lt hq hfg) := by
      simpa using Path.subpath_verts_getElem (P := Q) (lo := 0) (hi := fg) (d := q) (by wr_omega) (by wr_omega)
    rw [← hget]
    exact hv_iff ⟨q, by wr_omega⟩
  have he_iff' : ∀ q (hq : q < fg),
      Q.edges[q]'(by wr_omega) ∈ (sph.D i).edges ↔ a₀ ≤ q ∧ q < a₁ := by
    intro q hq
    have hget : (Q.subpath 0 fg).edges[q]'(by wr_omega) = Q.edges[q]'(by wr_omega) := by
      simpa using Path.subpath_edges_getElem (P := Q) (lo := 0) (hi := fg) (d := q) (by wr_omega) (by wr_omega)
    rw [← hget]
    exact he_iff ⟨q, by wr_omega⟩
  by_cases hitop : i = BandSphere.top n
  · subst hitop
    have hj_in : a₀ ≤ j ∧ j ≤ a₁ := by
      rw [List.getD_eq_getElem _ _ hj_lt] at hj_D
      exact (hv_iff' j hj).mp hj_D
    refine ⟨0, a₁ - j, Nat.zero_le _, by wr_omega, ?_, ?_⟩
    · intro q
      have hget : (Q.subpath j fg).verts[q] = Q.verts[j + q.1]'(by wr_omega) :=
        Path.subpath_verts_getElem (by wr_omega) (by wr_omega)
      rw [hget, hv_iff' (j + q.1) (by wr_omega)]
      wr_omega
    · intro q
      have hget : (Q.subpath j fg).edges[q] = Q.edges[j + q.1]'(by wr_omega) :=
        Path.subpath_edges_getElem (by wr_omega) (by wr_omega)
      rw [hget, he_iff' (j + q.1) (by wr_omega)]
      wr_omega
  · have hi_lt : i.1 < (BandSphere.top n).1 := by
      have hi2 := i.2
      have hne : i.1 ≠ 3 * n + 1 := fun h => hitop (Fin.ext h)
      change i.1 < 3 * n + 1
      wr_omega
    let r₁ : Fin s := ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
      have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩
    let r₂ : Fin s := ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
      have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩
    have hr12 : r₁ < r₂ := Fin.mk_lt_mk.mpr (by wr_omega)
    obtain ⟨b₀_1, b₁_1, b₀_2, b₁_2, _, hlt12, _, _, hV1, hV2, _, _⟩ :=
      T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN hQ_orth hr12
    have hj_C2 : Q.verts[j]'hj_lt ∈ (C r₂).verts := by
      rw [← List.getD_eq_getElem _ _ hj_lt]
      exact (hcont (BandSphere.top n) j hj).mp hj_D
    have hj_le_b12 : j ≤ b₁_2 := ((hV2 ⟨j, hj_lt⟩).mp hj_C2).2
    have ha0_le_fg : a₀ ≤ fg := by wr_omega
    have ha0_C1 : Q.verts[a₀]'(lt_of_le_of_lt ha0_le_fg hfg) ∈ (C r₁).verts := by
      have ha0_D : Q.verts[a₀]'(lt_of_le_of_lt ha0_le_fg hfg) ∈ (sph.D i).verts :=
        (hv_iff' a₀ ha0_le_fg).mpr ⟨le_refl _, ha01⟩
      rw [← List.getD_eq_getElem _ _ (lt_of_le_of_lt ha0_le_fg hfg)]
      exact (hcont i a₀ ha0_le_fg).mp (by
        rw [List.getD_eq_getElem _ _ (lt_of_le_of_lt ha0_le_fg hfg)]; exact ha0_D)
    have hb01_le_a0 : b₀_1 ≤ a₀ := ((hV1 ⟨a₀, lt_of_le_of_lt ha0_le_fg hfg⟩).mp ha0_C1).1
    have hj_lt_a0 : j < a₀ := by wr_omega
    refine ⟨a₀ - j, a₁ - j, by wr_omega, by wr_omega, ?_, ?_⟩
    · intro q
      have hget : (Q.subpath j fg).verts[q] = Q.verts[j + q.1]'(by wr_omega) :=
        Path.subpath_verts_getElem (by wr_omega) (by wr_omega)
      rw [hget, hv_iff' (j + q.1) (by wr_omega)]
      wr_omega
    · intro q
      have hget : (Q.subpath j fg).edges[q] = Q.edges[j + q.1]'(by wr_omega) :=
        Path.subpath_edges_getElem (by wr_omega) (by wr_omega)
      rw [hget, he_iff' (j + q.1) (by wr_omega)]
      wr_omega

/-- Shared existence of a node of `sph.M` on `Q ∩ sph.D (BandSphere.top n)` strictly before `fg`. -/
theorem letter_exists_sph_node_on_top {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    (msA : MultiCellStep (letterBM rc.M_out) rc.outerCells)
    {fa : Fin msA.M'.F} {Ωc : List ℕ} (W : LetterChord msA.M'.toNodeMap fa Ωc)
    (hfa_hole : msA.M'.SameFace (letterHole rc msA) fa)
    (hhole_labs : msA.M'.toNodeMap.faceLabs fa = Ωc.map some)
    (houter_not_side : ¬ onChosenSide msA.M'.toMap W.C W.side (letterOuter rc msA))
    (sph : BandSphere S.graph n)
    {Q : Path} {fg : ℕ} (hfg : fg < Q.verts.length)
    (hQ_path : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_first_site : Q.first ∈ S.sites)
    (hfg_Ωc : Q.verts[fg]'hfg ∈ Ωc)
    (hfg_arc : ∃ d : ℕ, 0 < d ∧ d < W.steps ∧ Ωc.getD ((W.i₂ + d) % Ωc.length) 0 = Q.verts[fg]'hfg)
    (hPout_edges : ∀ e ∈ (Q.subpath 0 fg).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges)
    (hmid_of_ν : ∀ (t : ℕ) (ht : t < fg), Q.verts[t]'(lt_trans ht hfg) ∈ W.ν →
      Q.verts[t]'(lt_trans ht hfg) ∈ W.mid)
    (hkept_of_max : ∀ {t₀ : ℕ} (ht₀ : t₀ < fg),
      msA.M'.IsNode (Q.verts[t₀]'(lt_trans ht₀ hfg)) →
      (∀ t (ht : t < fg), t₀ < t → Q.verts[t]'(lt_trans ht hfg) ∉ W.ν) →
      ∀ e ∈ (Q.subpath t₀ fg).edges,
        ∃ i : Fin rc.outerCells.length, e ∈ rc.outerCells[i].edges ∧
          onChosenSide msA.M'.toMap W.C W.side (msA.refs i).faceA ∧
          onChosenSide msA.M'.toMap W.C W.side (msA.refs i).faceB)
    (hkept_mem_sph : ∀ k : Fin rc.outerCells.length,
      (onChosenSide msA.M'.toMap W.C W.side (msA.refs k).faceA ∧
       onChosenSide msA.M'.toMap W.C W.side (msA.refs k).faceB) →
      ∃ t : Fin sph.cells.length, sph.cells[t] = rc.outerCells[k])
    (hfOut_lab : ∀ {v : ℕ}, v ∈ W.mid →
      ∃ z : Fin sph.M.F, sph.M.SameFace sph.fOut z ∧ sph.M.lab z = some v)
    (hfOpen_lab : ∃ z : Fin sph.M.F, sph.M.SameFace sph.fOpen z ∧ sph.M.lab z = some (Q.verts[fg]'hfg))
    (hcont_top :
      (∀ j ≤ fg, (Q.verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts ↔
        Q.verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
          have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
      ∀ j < Q.verts.length,
        Q.verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
          have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
        j < fg) :
    ∃ j < fg, Q.verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts ∧
      sph.M.IsNode (Q.verts.getD j 0) := by
  classical
  have hA := letterAnnulus_props rc msA
  have hC := letterAnnulus_cells rc msA
  obtain ⟨d, hd0, hd_lt, hd_eq⟩ := hfg_arc
  let Pout := Q.subpath 0 fg
  let Prev := Pout.reverse
  have hfg_pos : 0 < fg := by
    by_contra h0
    have hfg0 : fg = 0 := by wr_omega
    have hfirst_eq : Q.first = Q.verts[fg]'hfg := by
      rw [letterPath_first_eq (by wr_omega)]; simp [hfg0]
    have hsite : Q.verts[fg]'hfg ∈ S.sites := hfirst_eq ▸ hQ_first_site
    obtain ⟨ro, hro, poso, _, _, hlabo⟩ := hA.2.2.2.2.2.2.1
    obtain ⟨io, hio, hio_eq⟩ := List.mem_iff_getElem.mp hsite
    let zo := msA.M'.faceStep^[poso ⟨io, hio⟩] ro
    have hzo_f : msA.M'.SameFace (letterOuter rc msA) zo :=
      hro.trans (msA.M'.toMap.sameFace_faceStep_iterate ro _)
    have hzo_lab : msA.M'.lab zo = some (Ωc.getD ((W.i₂ + d) % Ωc.length) 0) :=
      (hlabo ⟨io, hio⟩).trans (congrArg some (hio_eq.trans hd_eq.symm))
    have hzo_not_fa : ¬ msA.M'.SameFace fa zo := fun h =>
      hA.2.2.2.2.2.2.2 ((hfa_hole.trans h).trans hzo_f.symm)
    have hzo_side := W.corner_side d hd0 hd_lt hzo_lab hzo_not_fa
    exact houter_not_side
      (Relation.EqvGen.trans _ _ _ (LetterChord.sameFaceSide_of_sameFace hzo_f) hzo_side)
  have hPout_path : Pout.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.subpath_isPathIn hQ_path (Nat.zero_le _) hfg
  have hPrev_path : Prev.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.reverse_isPathIn hPout_path
  have hPout_vlen : Pout.verts.length = fg + 1 := by simpa using Path.subpath_verts_length Q 0 fg
  have hPrev_vlen : Prev.verts.length = fg + 1 := by simp [Prev, Path.reverse, hPout_vlen]
  have hPrev_len : 2 ≤ Prev.verts.length := by wr_omega
  have hPrev_first : Prev.first = Q.verts[fg]'hfg := by
    rw [Path.reverse_first hPout_path.1, Path.subpath_last (Nat.zero_le _) hfg]
  have hPrev_last : Prev.last = Q.first := by
    rw [Path.reverse_last hPout_path.1, Path.subpath_first (Nat.zero_le _) hfg]
    exact (letterPath_first_eq (by wr_omega)).symm
  have hPrev_first_n : msA.M'.IsNode Prev.first := by
    rw [hPrev_first]
    have hm : some (Q.verts[fg]'hfg) ∈ msA.M'.toNodeMap.faceLabs fa := by
      rw [hhole_labs]; exact List.mem_map_of_mem hfg_Ωc
    simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
    obtain ⟨z, -, hlab⟩ := hm; exact ⟨z, hlab⟩
  have hPrev_last_n : msA.M'.IsNode Prev.last := by
    rw [hPrev_last]
    obtain ⟨ro, _, poso, _, _, hlabo⟩ := hA.2.2.2.2.2.2.1
    obtain ⟨io, hio, hio_eq⟩ := List.mem_iff_getElem.mp hQ_first_site
    exact ⟨_, (hlabo ⟨io, hio⟩).trans (congrArg some hio_eq)⟩
  have hPrev_edges : ∀ e ∈ Prev.edges, ∃ c ∈ rc.outerCells, e ∈ c.edges := fun e he =>
    hC.2.2.2.2 e (hPout_edges e (List.mem_reverse.mp he))
  obtain ⟨Ψ, nds, hΨ_pos, hnds_len, hnds_nd, hhead, hlast, hnds_iff, hΨ_props, _, _, _,
      hΨ_link, _, _⟩ :=
    traceSimplePath_in_cells hA.1 msA.refs hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
      msA.chords_disjoint hPrev_path hPrev_len hPrev_first_n hPrev_last_n hPrev_edges
  have hnds0 : nds[0]'(by wr_omega) = Q.verts[fg]'hfg := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at hhead
    exact (Option.some.inj hhead).trans hPrev_first
  have hndsL : nds[Ψ.length]'(by wr_omega) = Q.first := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at hlast
    have hidx : nds[nds.length - 1]'(by wr_omega) = nds[Ψ.length]'(by wr_omega) := by congr 1; wr_omega
    exact (hidx.symm.trans (Option.some.inj hlast)).trans hPrev_last
  have hex_hit : ∃ (m : ℕ) (_hm : m < Ψ.length), nds[m + 1]'(by wr_omega) ∈ W.ν := by
    by_contra hnone
    push Not at hnone
    have hΨ_side : ∀ c ∈ Ψ, onChosenSide msA.M'.toMap W.C W.side c := by
      let f0 : Fin Ψ.length := ⟨0, hΨ_pos⟩
      have h0_eq : Ψ[0]'hΨ_pos = Ψ[f0] := rfl
      apply W.path_side d hd0 hd_lt hΨ_pos
      · rw [h0_eq, (hΨ_props f0).1]
        change some (nds[0]'(by wr_omega)) = _
        rw [hnds0, hd_eq]
      · obtain ⟨i₀, -, ha₀, hb₀, hch₀⟩ := (hΨ_props f0).2.2
        have hne₀ : nds[0]'(by wr_omega) ≠ nds[1]'(by wr_omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hnds_nd).mp h; wr_omega
        rw [h0_eq, hch₀]
        intro hsf
        exact (letterAnnulus_chord_off rc msA i₀ ha₀ hb₀ hne₀).1 (hfa_hole.trans hsf)
      · intro m hm; exact hΨ_link ⟨m, by wr_omega⟩ hm
      · intro m hm; exact ⟨nds[m + 1]'(by wr_omega), (hΨ_props ⟨m, by wr_omega⟩).2.1, hnone m (by wr_omega)⟩
    have hlast_not_ν : Q.first ∉ W.ν := by
      have h := hnone (Ψ.length - 1) (by wr_omega)
      have hidx : nds[Ψ.length - 1 + 1]'(by wr_omega) = Q.first := by convert hndsL using 2; wr_omega
      exact hidx ▸ h
    have hlast_side : onChosenSide msA.M'.toMap W.C W.side
        (msA.M'.t0 (Ψ[Ψ.length - 1]'(by wr_omega))) :=
      Relation.EqvGen.trans _ _ _
        (LetterChord.sameFaceSide_of_sameFace (msA.M'.toMap.sameFace_t0 _).symm)
        (hΨ_side _ (List.getElem_mem _))
    have hlast_lab : msA.M'.lab (msA.M'.t0 (Ψ[Ψ.length - 1]'(by wr_omega))) = some Q.first := by
      have h := (hΨ_props ⟨Ψ.length - 1, by wr_omega⟩).2.1
      dsimp only at h
      have hidx : nds[Ψ.length - 1 + 1]'(by wr_omega) = Q.first := by convert hndsL using 2; wr_omega
      exact h.trans (congrArg some hidx)
    have hfirst_piece : W.piece.IsNode Q.first := W.node_of hlast_side hlast_lab
    obtain ⟨ro, hro, poso, _, _, hlabo⟩ := hA.2.2.2.2.2.2.1
    obtain ⟨io, hio, hio_eq⟩ := List.mem_iff_getElem.mp hQ_first_site
    let zo := msA.M'.faceStep^[poso ⟨io, hio⟩] ro
    have hzo_side := W.node_off hfirst_piece hlast_not_ν
      ((hlabo ⟨io, hio⟩).trans (congrArg some hio_eq))
    have hzo_f : msA.M'.SameFace (letterOuter rc msA) zo :=
      hro.trans (msA.M'.toMap.sameFace_faceStep_iterate ro _)
    exact houter_not_side
      (Relation.EqvGen.trans _ _ _ (LetterChord.sameFaceSide_of_sameFace hzo_f) hzo_side)
  let hitSet := (Finset.range fg).filter fun t =>
    ∃ ht : t < fg, Q.verts[t]'(lt_trans ht hfg) ∈ W.ν
  have hhit_ne : hitSet.Nonempty := by
    obtain ⟨m, hm, hm_ν⟩ := hex_hit
    have hv_sub : nds[m + 1]'(by wr_omega) ∈ Pout.verts :=
      List.mem_reverse.mp ((hnds_iff _).mp (List.getElem_mem _)).1
    obtain ⟨t, -, ht_le, ht_lt, hteq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mp hv_sub
    have ht_ne : t ≠ fg := by
      rintro rfl
      have h1 : nds[m + 1]'(by wr_omega) = nds[0]'(by wr_omega) := hteq.symm.trans hnds0.symm
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h1
      wr_omega
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), by wr_omega, hteq ▸ hm_ν⟩⟩
  let t₀ := hitSet.max' hhit_ne
  have ht₀_mem := Finset.mem_filter.mp (Finset.max'_mem hitSet hhit_ne)
  have ht₀_lt : t₀ < fg := Finset.mem_range.mp ht₀_mem.1
  have ht₀_ν : Q.verts[t₀]'(lt_trans ht₀_lt hfg) ∈ W.ν := ht₀_mem.2.2
  have ht₀_max : ∀ t (ht : t < fg), t₀ < t → Q.verts[t]'(lt_trans ht hfg) ∉ W.ν := by
    intro t ht hgt hvν
    have hle := Finset.le_max' hitSet t (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ht, ht, hvν⟩)
    wr_omega
  have ht₀_mid : Q.verts[t₀]'(lt_trans ht₀_lt hfg) ∈ W.mid := hmid_of_ν t₀ ht₀_lt ht₀_ν
  have ht₀_ann : msA.M'.IsNode (Q.verts[t₀]'(lt_trans ht₀_lt hfg)) := by
    obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp ht₀_ν
    exact ⟨_, hm_eq ▸ W.lab_C ⟨m, W.len_eq ▸ hm⟩⟩
  have hkept := hkept_of_max ht₀_lt ht₀_ann ht₀_max
  let Pseg := Q.subpath t₀ fg
  have hPseg_path : Pseg.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.subpath_isPathIn hQ_path (le_of_lt ht₀_lt) hfg
  have hPseg_cov : ∀ e ∈ Pseg.edges, ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges := by
    intro e he
    obtain ⟨i, hei, hfA, hfB⟩ := hkept e he
    obtain ⟨t, ht_eq⟩ := hkept_mem_sph i ⟨hfA, hfB⟩
    exact ⟨t, ht_eq ▸ hei⟩
  obtain ⟨zs, hzs_f, hzs_lab⟩ := hfOut_lab ht₀_mid
  obtain ⟨ze, hze_f, hze_lab⟩ := hfOpen_lab
  have hPseg_first : Pseg.first = Q.verts[t₀]'(lt_trans ht₀_lt hfg) :=
    Path.subpath_first (le_of_lt ht₀_lt) hfg
  have hPseg_last : Pseg.last = Q.verts[fg]'hfg := Path.subpath_last (le_of_lt ht₀_lt) hfg
  have hsep : ¬ sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) sph.fOut sph.fOpen := fun h =>
    sph.Γ_sep (BandSphere.top n) (Relation.EqvGen.symm _ _ h)
  obtain ⟨idx, c_top, hc_top, hlc_top⟩ := path_hits_cycle_of_sep sph.valid sph.refs
    sph.cell_edges sph.cell_edisj sph.cell_np sph.cell_sh sph.cell_chords
    (sph.Γ_cyc (BandSphere.top n))
    (fun c hc => let ⟨⟨v, _, hl⟩, _⟩ := sph.Γ_lab (BandSphere.top n) c hc; ⟨v, hl⟩)
    hsep hPseg_path hPseg_cov hzs_f (hzs_lab.trans (congrArg some hPseg_first.symm))
    hze_f (hze_lab.trans (congrArg some hPseg_last.symm))
  have hPseg_vlen : Pseg.verts.length = fg - t₀ + 1 := Path.subpath_verts_length Q t₀ fg
  have hget : Pseg.verts[idx] = Q.verts[t₀ + idx.1]'(by wr_omega) :=
    Path.subpath_verts_getElem (by wr_omega) (by wr_omega)
  rw [hget] at hlc_top
  obtain ⟨hD_top, hnode_top⟩ := (sph.Γ_nodes (BandSphere.top n) _).mp ⟨c_top, hc_top, hlc_top⟩
  have hj_le : t₀ + idx.1 ≤ fg := by wr_omega
  have hj_vlt : t₀ + idx.1 < Q.verts.length := lt_of_le_of_lt hj_le hfg
  have hj_D_getD : Q.verts.getD (t₀ + idx.1) 0 ∈ (sph.D (BandSphere.top n)).verts := by
    rw [List.getD_eq_getElem _ _ hj_vlt]; exact hD_top
  have hj_C := (hcont_top.1 (t₀ + idx.1) hj_le).mp hj_D_getD
  have hj_lt : t₀ + idx.1 < fg := hcont_top.2 (t₀ + idx.1) hj_vlt hj_C
  refine ⟨t₀ + idx.1, hj_lt, hj_D_getD, ?_⟩
  rw [List.getD_eq_getElem _ _ hj_vlt]; exact hnode_top

/-- Shared assembly of the 11-conjunct gap-radial-path witness for any 1-opening letter band
(`crosscap` or `handle`). -/
theorem letter_rays_assemble {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} (hn : 10 ≤ n)
    {C : Fin s → Cycle} {hN : T.IsNest hR C} (hc_room : c + wallBandStepD p * n < s)
    {K : ℕ} (P : Fin K → Path) (lk : SurfaceLetter)
    (nG : Fin (BandKind.letter lk).openings → ℕ)
    (gap : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → Fin K)
    (sph : BandSphere S.graph n) (Z : Finset ℕ)
    (o0 : Fin (BandKind.letter lk).openings)
    (fg : Fin (nG o0) → ℕ)
    (hfg : ∀ k, fg k < (P (gap o0 k)).verts.length)
    (hcut_open : ∀ k,
      (P (gap o0 k)).verts.getD (fg k) 0 ∈ sph.ports ∧
      (P (gap o0 k)).verts.getD (fg k) 0 ∈
        (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
      ∀ j < fg k, (P (gap o0 k)).verts.getD j 0 ∉ sph.ports)
    (hcontacts : ∀ k (i : Fin (3 * n + 2)),
      (∀ j ≤ fg k, ((P (gap o0 k)).verts.getD j 0 ∈ (sph.D i).verts ↔
        (P (gap o0 k)).verts.getD j 0 ∈
          (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
      ∀ j < (P (gap o0 k)).verts.length,
        (P (gap o0 k)).verts.getD j 0 ∈
          (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
        j < fg k)
    (hray_off : ∀ k (j : ℕ), j ≤ fg k → (P (gap o0 k)).verts.getD j 0 ∉ Z)
    (hray_cells : ∀ k {j : ℕ}, j ≤ fg k →
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      sph.M.IsNode ((P (gap o0 k)).verts.getD j 0) →
      ∀ e ∈ ((P (gap o0 k)).subpath j (fg k)).edges,
        ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges)
    (hray_orth : ∀ k {j : ℕ}, j ≤ fg k →
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      ∀ i : Fin (3 * n + 2),
        IsOrthogonalToCycle ((P (gap o0 k)).subpath j (fg k)) (sph.D i))
    (hex_top : ∀ k, ∃ j < fg k,
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts ∧
      sph.M.IsNode ((P (gap o0 k)).verts.getD j 0))
    (hsph_iff_R : ∀ k {j : ℕ}, j ≤ fg k →
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      (sph.M.IsNode ((P (gap o0 k)).verts.getD j 0) ↔
        R.map.IsNode ((P (gap o0 k)).verts.getD j 0)))
    (hgap_order : ∀ i : Fin (3 * n + 2),
      CyclicSublist (List.ofFn fun k : Fin (nG o0) =>
        (firstContactPrefix (P (gap o0 k)) (sph.D i)).last) (sph.D i).verts)
    (hleg_out : ∀ k {j : ℕ}, j ≤ fg k →
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      ∀ v ∈ ((P (gap o0 k)).subpath 0 j).verts,
        v ∉ (T.ringClosedInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
          have := bandStep_g_room hn hc_room; wr_omega⟩).verts) :
    ∃ (cut join enter : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → ℕ),
      (∀ o k, enter o k ≤ join o k) ∧
      (∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length) ∧
      (∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ sph.ports ∧
        (P (gap o k)).verts.getD (cut o k) 0 ∈
          (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
        ∀ j < cut o k, ∀ _o' : Fin (BandKind.letter lk).openings,
          (P (gap o k)).verts.getD j 0 ∉ sph.ports) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ (sph.D i).verts ↔
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
        ∀ j < (P (gap o k)).verts.length,
          (P (gap o k)).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
            have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
          j < cut o k) ∧
      (∀ o k, ∀ j ≤ cut o k, (P (gap o k)).verts.getD j 0 ∉ Z ∧
        ∀ o', o' ≠ o → (P (gap o k)).verts.getD j 0 ∉ sph.insideV (BandSphere.top n)) ∧
      (∀ o k, sph.M.IsNode ((P (gap o k)).verts.getD (enter o k) 0) ∧
        ((P (gap o k)).verts.getD (enter o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∨
          ∃ z, sph.M.lab z = some ((P (gap o k)).verts.getD (enter o k) 0) ∧
            sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) z sph.fOut)) ∧
      (∀ o k, ∀ e ∈ ((P (gap o k)).subpath (enter o k) (cut o k)).edges,
        ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges) ∧
      (∀ o k (i : Fin (3 * n + 2)),
        IsOrthogonalToCycle ((P (gap o k)).subpath (enter o k) (cut o k)) (sph.D i)) ∧
      (∀ o k, (P (gap o k)).verts.getD (join o k) 0 ∈ (sph.D (BandSphere.top n)).verts ∧
        R.map.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
        sph.M.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
        ∀ j, join o k < j → j ≤ cut o k →
          (P (gap o k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
          ¬ R.map.IsNode ((P (gap o k)).verts.getD j 0) ∧
          ¬ sph.M.IsNode ((P (gap o k)).verts.getD j 0)) ∧
      (∀ o (i : Fin (3 * n + 2)),
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts ∨
        CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (sph.D i)).last)
          (sph.D i).verts.reverse) ∧
      (∀ o k, ∀ v ∈ ((P (gap o k)).subpath 0 (join o k)).verts,
        v ∉ (T.ringClosedInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
          have := bandStep_g_room hn hc_room; wr_omega⟩).verts) := by
  classical
  have hopen : (BandKind.letter lk).openings = 1 := by cases lk <;> rfl
  have ho_eq : ∀ o : Fin (BandKind.letter lk).openings, o = o0 := fun ⟨v, hv⟩ =>
    Fin.ext (by
      have hv' : v < 1 := hopen ▸ hv
      have h0 : o0.1 < 1 := hopen ▸ o0.2
      wr_omega)
  let topNodes (k : Fin (nG o0)) : Finset ℕ :=
    (Finset.range (fg k)).filter fun j =>
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts ∧
      sph.M.IsNode ((P (gap o0 k)).verts.getD j 0)
  have htop_ne : ∀ k : Fin (nG o0), (topNodes k).Nonempty := fun k => by
    obtain ⟨j, hj, hD_j, hN_j⟩ := hex_top k
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hD_j, hN_j⟩⟩
  let join0 : Fin (nG o0) → ℕ := fun k => (topNodes k).max' (htop_ne k)
  have hjoin0_lt : ∀ k, join0 k < fg k := fun k =>
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (topNodes k) (htop_ne k))).1
  have hjoin0_D : ∀ k, (P (gap o0 k)).verts.getD (join0 k) 0 ∈ (sph.D (BandSphere.top n)).verts :=
    fun k => (Finset.mem_filter.mp (Finset.max'_mem (topNodes k) (htop_ne k))).2.1
  have hjoin0_node : ∀ k, sph.M.IsNode ((P (gap o0 k)).verts.getD (join0 k) 0) :=
    fun k => (Finset.mem_filter.mp (Finset.max'_mem (topNodes k) (htop_ne k))).2.2
  have hjoin0_max : ∀ k j, join0 k < j → j ≤ fg k →
      (P (gap o0 k)).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts →
      ¬ sph.M.IsNode ((P (gap o0 k)).verts.getD j 0) := by
    intro k j hgt hle hjD hjN
    have hj_lt : j < fg k := by
      have hj_vlt : j < (P (gap o0 k)).verts.length := lt_of_le_of_lt hle (hfg k)
      exact (hcontacts k (BandSphere.top n)).2 j hj_vlt
        (((hcontacts k (BandSphere.top n)).1 j hle).mp hjD)
    have hle' : j ≤ join0 k := Finset.le_max' (topNodes k) j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hjD, hjN⟩)
    wr_omega
  let cut : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → ℕ :=
    fun o k => fg ((ho_eq o) ▸ k)
  let join : (o : Fin (BandKind.letter lk).openings) → Fin (nG o) → ℕ :=
    fun o k => join0 ((ho_eq o) ▸ k)
  have hcut0 : ∀ k, cut o0 k = fg k := fun k => rfl
  have hjoin0 : ∀ k, join o0 k = join0 k := fun k => rfl
  refine ⟨cut, join, join, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o k; exact le_refl _
  · intro o k; rcases ho_eq o with rfl; exact ⟨hjoin0_lt k, hfg k⟩
  · intro o k; rcases ho_eq o with rfl
    have hco := hcut_open k
    exact ⟨hco.1, hco.2.1, fun j hj _ => hco.2.2 j hj⟩
  · intro o k i; rcases ho_eq o with rfl; exact hcontacts k i
  · intro o k j hj; rcases ho_eq o with rfl
    exact ⟨hray_off k j hj, fun o' ho' => absurd (ho_eq o') ho'⟩
  · intro o k; rcases ho_eq o with rfl; exact ⟨hjoin0_node k, Or.inl (hjoin0_D k)⟩
  · intro o k; rcases ho_eq o with rfl
    exact hray_cells k (le_of_lt (hjoin0_lt k)) (hjoin0_D k) (hjoin0_node k)
  · intro o k i; rcases ho_eq o with rfl
    exact hray_orth k (le_of_lt (hjoin0_lt k)) (hjoin0_D k) i
  · intro o k; rcases ho_eq o with rfl
    have hle_j : join0 k ≤ fg k := le_of_lt (hjoin0_lt k)
    have hiff_j := hsph_iff_R k hle_j (hjoin0_D k)
    refine ⟨hjoin0_D k, hiff_j.mp (hjoin0_node k), hjoin0_node k, fun j hj1 hj2 hjD => ?_⟩
    have hnsph := hjoin0_max k j hj1 hj2 hjD
    exact ⟨fun hR_n => hnsph ((hsph_iff_R k hj2 hjD).mpr hR_n), hnsph⟩
  · intro o i; rcases ho_eq o with rfl; exact Or.inl (hgap_order i)
  · intro o k; rcases ho_eq o with rfl
    exact hleg_out k (le_of_lt (hjoin0_lt k)) (hjoin0_D k)

end

end MinorDecomp
