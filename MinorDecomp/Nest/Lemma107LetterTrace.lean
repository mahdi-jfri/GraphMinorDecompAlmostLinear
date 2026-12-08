module

public import MinorDecomp.Nest.Lemma107LetterCut
public import MinorDecomp.Nest.Lemma107PlanarCore
import MinorDecomp.Wram.FastArithHook

/-!
# Chords from paths of the graph, and the cells on the kept side

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into pieces. Each piece is cut off a sphere `M` (the refined annulus, or a
refined rectangle with its cap) along a chord of a face `f`. The chord is a path of the graph
between two corners of `f` that meets `f` only at its ends. Its trace through the cells of `M`
(`traceSimplePath_in_cells`) gives the chord of a `LetterChord` (`letterChord_of_path`).

The cells of the piece are the cells of `M` on the kept side of the cut. A flag that is off `f`
on both of its sides, and off the edges of the chord, is not on the cut (`not_onCycle`). So its
`t2` is on the same side (`t2_side`). A flag at an inner corner of the arc, off `f`, is on the
kept side (`corner_side`).
-/

namespace MinorDecomp

@[expose] public section

/-- The first vertex of a path is its vertex `0`. -/
theorem letterPath_first_eq {P : Path} (h : 0 < P.verts.length) :
    P.first = P.verts[0] := by
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h]
  rfl

/-- The last vertex of a path is its last vertex in the list. -/
theorem letterPath_last_eq {P : Path} (h : 0 < P.verts.length) :
    P.last = P.verts[P.verts.length - 1] := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rfl

/-- **A chord from a path of the graph.** Let `f` be a face of a sphere `M` with distinct labels
`Ω`, and let `Q` be a path of the graph with at least two vertices whose edges lie in the cells
of `M`. Suppose `Q` runs from corner `i₁` of `f` to corner `i₂`, meets the labels of `f` only at
its ends, and the arc of `f` from `i₂` forward to `i₁` has at least two edges. Then the trace of
`Q` is the chord of a `LetterChord`. Its nodes are the vertices of `Q` that are nodes of `M`, in
the order of `Q`. Each of its flags is the chord of a cell that holds an edge of `Q`. -/
theorem letterChord_of_path {G : Graph} {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {f : Fin M.F} {Ω : List ℕ} (hΩ : M.faceLabs f = Ω.map some) (hΩnd : Ω.Nodup)
    {cs : List Cell} (refs : ∀ i : Fin cs.length, CellRefinement M cs[i])
    (hcells_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ i : Fin cs.length, e ∈ cs[i].edges ∧ ∀ i' : Fin cs.length, e ∈ cs[i'].edges → i' = i)
    (hcells_node_port : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_shared : ∀ i j : Fin cs.length, i ≠ j →
      ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    (hchords_disj : ∀ i j : Fin cs.length, i ≠ j →
      ∀ a ∈ cs[i].ports, ∀ b ∈ cs[i].ports, a ≠ b →
      ∀ a' ∈ cs[j].ports, ∀ b' ∈ cs[j].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs i).chord a b) ((refs j).chord a' b'))
    {Q : Path} (hQ : Q.IsPathIn G {v | v < G.n} {e | e < G.m}) (hQ_len : 2 ≤ Q.verts.length)
    (hQ_edges : ∀ e ∈ Q.edges, ∃ c ∈ cs, e ∈ c.edges)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < Ω.length) (hi₂ : i₂ < Ω.length)
    (hfirst : Q.first = Ω[i₁]) (hlast : Q.last = Ω[i₂])
    (hinner : ∀ v ∈ Q.verts, v ∈ Ω → v = Q.first ∨ v = Q.last)
    (hsteps : 2 ≤ letterSteps Ω.length i₁ i₂) :
    ∃ ch : LetterChord M f Ω, ch.i₁ = i₁ ∧ ch.i₂ = i₂ ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ Q.verts ∧ M.IsNode v) ∧
      ch.nds.Sublist Q.verts ∧
      ∀ k : Fin ch.Φ.length, ∃ i : Fin cs.length,
        (∃ e ∈ Q.edges, e ∈ cs[i].edges) ∧
        ch.nds[k.1]'(by have := ch.hlen; omega) ∈ cs[i].ports ∧
        ch.nds[k.1 + 1]'(by have := ch.hlen; omega) ∈ cs[i].ports ∧
        ch.Φ[k] = (refs i).chord (ch.nds[k.1]'(by have := ch.hlen; omega))
          (ch.nds[k.1 + 1]'(by have := ch.hlen; omega)) := by
  have hpos : 0 < Q.verts.length := by omega
  -- The ends of `Q` are labels of `f`, so they are nodes.
  have hnodeΩ : ∀ v ∈ Ω, M.IsNode v := by
    intro v hv
    have hm : some v ∈ M.faceLabs f := by rw [hΩ]; exact List.mem_map_of_mem hv
    simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
    obtain ⟨_, ⟨i, rfl⟩, hlab⟩ := hm
    exact ⟨_, hlab⟩
  have hf_node : M.IsNode Q.first := hfirst ▸ hnodeΩ _ (List.getElem_mem hi₁)
  have hl_node : M.IsNode Q.last := hlast ▸ hnodeΩ _ (List.getElem_mem hi₂)
  obtain ⟨Φ, nds, hΦ_pos, hnds_len, hnd, hhead, hlast', hnds_iff, hΦ_props, _, _, _, _,
      hsub, _⟩ :=
    traceSimplePath_in_cells hM refs hcells_edges hcells_cov hcells_node_port hcells_shared
      hchords_disj hQ hQ_len hf_node hl_node hQ_edges
  have h0 : nds[0]'(by omega) = Q.first := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact Option.some.inj hhead
  have hL : nds[Φ.length]'(by omega) = Q.last := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast'
    have hidx : nds[nds.length - 1]'(by omega) = nds[Φ.length]'(by omega) := by
      congr 1; omega
    exact hidx.symm.trans (Option.some.inj hlast')
  -- The two ends of `Q` differ.
  have hfl : Q.first ≠ Q.last := by
    rw [letterPath_first_eq hpos, letterPath_last_eq hpos]
    intro h
    have := (List.Nodup.getElem_inj_iff hQ.2.1).mp h
    omega
  have hne : i₁ ≠ i₂ := by
    rintro rfl
    exact hfl (hfirst.trans hlast.symm)
  have hin : ∀ k (_ : 0 < k) (hk : k < Φ.length), nds[k]'(by omega) ∉ Ω := by
    intro k hk0 hk hkΩ
    have hmem : nds[k]'(by omega) ∈ Q.verts := ((hnds_iff _).mp (List.getElem_mem _)).1
    rcases hinner _ hmem hkΩ with h | h
    · rw [← h0] at h
      have := (List.Nodup.getElem_inj_iff hnd).mp h
      omega
    · rw [← hL] at h
      have := (List.Nodup.getElem_inj_iff hnd).mp h
      omega
  exact ⟨⟨hM, hχ, hΩ, hΩnd, Φ, nds, i₁, i₂, hnds_len, hΦ_pos, hnd,
    fun k => ⟨(hΦ_props k).1, (hΦ_props k).2.1⟩, hi₁, hi₂, hne, h0.trans hfirst,
    hL.trans hlast, hin, by omega⟩, rfl, rfl, hnds_iff, hsub, fun k => (hΦ_props k).2.2⟩

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- **Off the cut.** A flag that is off `f` on both sides of its edge, and not on an edge of the
chord, is not on the cut. The cut is made of the chord and of edges of `f`. -/
theorem not_onCycle {z : Fin M.F} (hz : ¬ M.SameFace f z) (hz2 : ¬ M.SameFace f (M.t2 z))
    (hΦ : ∀ c ∈ ch.Φ, ¬ M.SameEdge c z) : ¬ M.OnCycle ch.C z := by
  rintro ⟨c, hc, hse⟩
  rcases List.mem_append.mp hc with hcΦ | hcA
  · exact hΦ c hcΦ hse
  · obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hcA
    have hlen : (letterArcFlags M.toMap f ch.i₂ ch.steps).length = ch.steps := by
      simp [letterArcFlags]
    have hcf : M.SameFace f (letterArcFlags M.toMap f ch.i₂ ch.steps)[d] := by
      simp only [letterArcFlags, List.getElem_map, List.getElem_range]
      exact M.toMap.sameFace_faceStep_iterate f _
    rcases (M.toMap.sameEdge_iff ch.hM.1).mp hse with h | h | h | h
    · exact hz (h ▸ hcf)
    · exact hz (h ▸ hcf.trans (M.toMap.sameFace_t0 _))
    · rw [h, ch.hM.1.t2_t2] at hz2
      exact hz2 hcf
    · rw [h, ← ch.hM.1.t0_t2, ch.hM.1.t2_t2] at hz2
      exact hz2 (hcf.trans (M.toMap.sameFace_t0 _))

/-- A flag off the cut has its `t2` on the same side. -/
theorem t2_side {z : Fin M.F} (hs : onChosenSide M.toMap ch.C ch.side z)
    (hoff : ¬ M.OnCycle ch.C z) : onChosenSide M.toMap ch.C ch.side (M.t2 z) :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hoff⟩))) hs

/-- **A flag at an inner corner of the arc.** A flag off `f` whose label is the label of an inner
corner of the arc lies on the kept side. This is `path_side` for a path of one flag. -/
theorem corner_side (d : ℕ) (hd0 : 0 < d) (hd : d < ch.steps) {z : Fin M.F}
    (hlab : M.lab z = some (Ω.getD ((ch.i₂ + d) % Ω.length) 0)) (hoff : ¬ M.SameFace f z) :
    onChosenSide M.toMap ch.C ch.side z :=
  ch.path_side d hd0 hd (Ψ := [z]) (by simp) hlab hoff (fun _ hk => by simp at hk)
    (fun _ hk => by simp at hk) z List.mem_cons_self

end LetterChord

end

end MinorDecomp
