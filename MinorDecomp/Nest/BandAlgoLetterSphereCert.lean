module

public import MinorDecomp.Nest.Lemma107LetterTraceCycle
public import MinorDecomp.Nest.BandAlgoLayersTraceMath
public import MinorDecomp.Nest.BandAlgoPlanarKind
import MinorDecomp.Wram.FastArithHook

/-!
# The traces of the program on a traced sphere (Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) reads each level cycle `D_l` in
the child sphere as a cycle of the map, its trace. The proof builds the trace with `letterTrace`
(`Nest/Lemma107LetterTraceCycle.lean`): for each node of `D`, the chord of the cell of the next
edge, from the node to the next node. The program builds it with `traceCycleDet`
(`Nest/BandAlgoLayersTraceMath.lean`) in the same way, from three functions: a test for the nodes,
the cell of each edge, and the chords.

Here we show, for any kind of band:

* when the three functions are right, the trace of the program is the trace `letterTrace` of the
  proof, so it has all the facts of `letterTrace` (`traceCycleDet_traceProps`);
* a traced sphere `B` may take the traces of the program in place of its own
  (`BandSphere.withDetTraces`). Everything but the traces stays the same, and so do the closed
  insides, since the new traces lie on the same flags as the old ones. The labels of the new top
  trace hold, in order, any list of nodes that `D` holds in order
  (`BandSphere.withDetTraces_topList`).
-/

namespace MinorDecomp

public section

/-! ## The trace of the program is a trace -/

section Trace

variable {G : Graph} {M : NodeMap} {cs : List Cell}
  (refs : ∀ k : Fin cs.length, CellRefinement M cs[k])

/-- **The trace of the program is a trace** (`letterTraceCycle`, with the trace of the program).
Let `D` be a cycle of `G` whose edges lie in the cells `cs` of a valid map, with at least three
nodes. Let `isNode` test the nodes of the map, let `edgeCell` give the place of the cell of each
edge of a cell, and let `chordFn` give the chords of each cell. Then the trace of `D` that the
program computes is the list of values of a trace with all the facts of `letterTrace`. -/
theorem traceCycleDet_traceProps (hM : M.IsValid)
    (h_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (h_edisj : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ → ∀ e, e ∈ cs[k₁].edges → e ∉ cs[k₂].edges)
    (h_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (h_sh : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ v ∈ cs[k₁].verts, v ∈ cs[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin cs.length, e ∈ cs[k].edges)
    {l₀ : List ℕ} (hl₀ : l₀.Nodup) (hl₀3 : 3 ≤ l₀.length)
    (hl₀D : ∀ v ∈ l₀, v ∈ D.verts ∧ M.IsNode v)
    (isNode : ℕ → Bool) (edgeCell : ℕ → ℕ) (chordFn : ℕ → ℕ → ℕ → ℕ)
    (hisNode : ∀ v < G.n, isNode v = true ↔ M.IsNode v)
    (hedgeCell : ∀ (k : Fin cs.length), ∀ e ∈ cs[k].edges, edgeCell e = k.1)
    (hchordFn : ∀ (k : Fin cs.length), ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports,
      a ≠ b → chordFn k.1 a b = ((refs k).chord a b).1) :
    ∃ Γ : List (Fin M.F), Γ.map Fin.val = traceCycleDet D isNode edgeCell chordFn ∧
      LetterTraceProps G M cs refs D Γ := by
  classical
  -- The test for the nodes, and a cell for each edge of `D`, as in `letterTraceCycle`.
  let P : ℕ → Bool := fun t => decide (M.IsNode (D.verts.getD t 0))
  have hL := hD.1
  have hE0 : D.edges.getD 0 0 ∈ D.edges := by
    rw [List.getD_eq_getElem _ _ (by rw [hD.2.1]; exact hL)]; exact List.getElem_mem _
  obtain ⟨k₀, -⟩ := hD_cov _ hE0
  have hex : ∀ t, ∃ k : Fin cs.length, t < D.verts.length → D.edges.getD t 0 ∈ cs[k].edges := by
    intro t
    by_cases ht : t < D.verts.length
    · have hE : D.edges.getD t 0 ∈ D.edges := by
        rw [List.getD_eq_getElem _ _ (by rw [hD.2.1]; exact ht)]; exact List.getElem_mem _
      obtain ⟨k, hk⟩ := hD_cov _ hE
      exact ⟨k, fun _ => hk⟩
    · exact ⟨k₀, fun h => absurd h ht⟩
  choose cell hcell using hex
  have h3 : 3 ≤ (letterNP D.verts.length P).length := by
    have h := hl₀.length_le_of_subset (l₂ := (letterNP D.verts.length P).map fun t =>
      D.verts.getD t 0) fun v hv => by
        obtain ⟨hvD, hvn⟩ := hl₀D v hv
        obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hvD
        refine List.mem_map.mpr ⟨x, letterNP_mem.mpr ⟨hx, ?_⟩, List.getD_eq_getElem _ _ hx⟩
        simp only [P, decide_eq_true_eq, List.getD_eq_getElem _ _ hx]
        exact hvn
    simp only [List.length_map] at h
    wr_omega
  have H : LetterTraceHyp G M cs D P cell :=
    { edges := h_edges
      uniq := fun e i i' h h' => by
        by_contra hne
        exact h_edisj i i' hne e h h'
      np := h_np
      sh := h_sh
      cyc := hD
      hP := fun t => by simp only [P, decide_eq_true_eq]
      hcell := fun t ht => hcell t ht
      three := h3 }
  -- The node positions of the program are those of the proof.
  have hnp : letterNP D.verts.length P = traceCycleNodeIdxs D isNode := by
    apply List.filter_congr
    intro t ht
    have ht' := List.mem_range.mp ht
    simp only [P]
    rw [List.getD_eq_getElem _ _ ht']
    exact Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq]
      exact (hisNode _ (hD.2.2.2.2.1 _ (List.getElem_mem ht'))).symm)
  refine ⟨letterTrace refs D P cell, ?_, H.isCycle refs hM, fun l hnd hl => H.length_le refs hnd hl,
    fun c hc => H.lab_mem refs hc, H.lab_iff refs, H.chordMatch refs,
    fun l hl hn => H.sublist refs hl hn, fun c hc => H.chord_of refs hc,
    fun s m hs hsm hin hout => H.seam refs hs hsm hin hout⟩
  apply List.ext_getElem
  · simp [letterTrace_length, traceCycleDet, hnp]
  · intro k h1 h2
    have hk : k < (letterNP D.verts.length P).length := by
      simpa [letterTrace_length] using h1
    rw [List.getElem_map, letterTrace_getElem refs D P cell (by simpa using h1)]
    simp only [traceCycleDet, List.getElem_map, List.getElem_range]
    rw [← hnp, hedgeCell _ _ (H.hcell _ (letterNP_lt hk)),
      hchordFn _ _ (H.port_cur hk) _ (H.port_next hk) (H.ne_next hk)]

end Trace

/-! ## A traced sphere with the traces of the program -/

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n) (isNode : ℕ → Bool) (edgeCell : ℕ → ℕ)
  (chordFn : ℕ → ℕ → ℕ → ℕ) (hisNode : ∀ v < G.n, isNode v = true ↔ B.M.IsNode v)
  (hedgeCell : ∀ (k : Fin B.cells.length), ∀ e ∈ B.cells[k].edges, edgeCell e = k.1)
  (hchordFn : ∀ (k : Fin B.cells.length), ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports,
    a ≠ b → chordFn k.1 a b = ((B.refs k).chord a b).1)

include hisNode hedgeCell hchordFn in
/-- The trace of the program of level `i` is a trace of `D i` with the facts of `letterTrace`,
and it lies on the same flags as the trace `B.Γ i`. -/
theorem detTrace_exists (i : Fin (3 * n + 2)) :
    ∃ Γ : List (Fin B.M.F), Γ.map Fin.val = traceCycleDet (B.D i) isNode edgeCell chordFn ∧
      LetterTraceProps G B.M B.cells B.refs (B.D i) Γ ∧
      ∀ z, B.M.OnCycle Γ z ↔ B.M.OnCycle (B.Γ i) z := by
  classical
  have hD := B.D_cyc i
  -- The nodes of `D i` are as many as the flags of `B.Γ i`, so at least four.
  have hBlab : ∀ c ∈ B.Γ i, ∃ v, B.M.lab c = some v := fun c hc => by
    obtain ⟨⟨v, _, hv⟩, _⟩ := B.Γ_lab i c hc; exact ⟨v, hv⟩
  have hlen := NodeMap.cycle_length_eq_filter_nodes B.valid (B.Γ_cyc i) hBlab hD.2.2.1
    (B.Γ_nodes i)
  have h4 := B.Γ_len i
  obtain ⟨Γ, hval, hprops⟩ := traceCycleDet_traceProps B.refs B.valid B.cell_edges B.cell_edisj
    B.cell_np B.cell_sh hD (B.D_cov i) (hD.2.2.1.filter _) (l₀ := (B.D i).verts.filter
      fun v => decide (B.M.IsNode v)) (by wr_omega)
    (fun v hv => by simpa using List.mem_filter.mp hv) isNode edgeCell chordFn hisNode hedgeCell
    hchordFn
  obtain ⟨Γ_det, hdet, -, honC, -⟩ := traceCycleDet_spec B i isNode edgeCell chordFn hisNode
    hedgeCell hchordFn
  have hΓ : Γ = Γ_det := List.map_injective_iff.mpr Fin.val_injective (hval.trans hdet.symm)
  exact ⟨Γ, hval, hprops, hΓ ▸ honC⟩

/-- **The traced sphere `B` with the traces of the program.** -/
@[expose] noncomputable def withDetTraces : BandSphere G n :=
  B.withTracesOfOnCycle
    (fun i => (B.detTrace_exists isNode edgeCell chordFn hisNode hedgeCell hchordFn i).choose)
    (fun i => (B.detTrace_exists isNode edgeCell chordFn hisNode hedgeCell hchordFn i).choose_spec.2.1.1)
    (fun i => by
      classical
      have hBlab : ∀ c ∈ B.Γ i, ∃ v, B.M.lab c = some v := fun c hc => by
        obtain ⟨⟨v, _, hv⟩, _⟩ := B.Γ_lab i c hc; exact ⟨v, hv⟩
      have hlen := NodeMap.cycle_length_eq_filter_nodes B.valid (B.Γ_cyc i) hBlab
        (B.D_cyc i).2.2.1 (B.Γ_nodes i)
      have h := (B.detTrace_exists isNode edgeCell chordFn hisNode hedgeCell hchordFn
        i).choose_spec.2.1.2.1 ((B.D i).verts.filter fun v => decide (B.M.IsNode v))
        ((B.D_cyc i).2.2.1.filter _) (fun v hv => by simpa using List.mem_filter.mp hv)
      have := B.Γ_len i
      wr_omega)
    (fun i => (B.detTrace_exists isNode edgeCell chordFn hisNode hedgeCell hchordFn i).choose_spec.2.2)

/-- The values of the trace of level `i` are the trace of the program. -/
theorem withDetTraces_Γ (i : Fin (3 * n + 2)) :
    ((B.withDetTraces isNode edgeCell chordFn hisNode hedgeCell hchordFn).Γ i).map Fin.val =
      traceCycleDet (B.D i) isNode edgeCell chordFn :=
  (B.detTrace_exists isNode edgeCell chordFn hisNode hedgeCell hchordFn i).choose_spec.1

/-- The trace of level `i` has the facts of `letterTrace`. -/
theorem withDetTraces_props (i : Fin (3 * n + 2)) :
    LetterTraceProps G B.M B.cells B.refs (B.D i)
      ((B.withDetTraces isNode edgeCell chordFn hisNode hedgeCell hchordFn).Γ i) :=
  (B.detTrace_exists isNode edgeCell chordFn hisNode hedgeCell hchordFn i).choose_spec.2.1

/-- The labels of the new top trace hold, in order, any list of nodes that the top level cycle
holds in order (the clause `sublist` of `letterTrace`). -/
theorem withDetTraces_topList {l : List ℕ} (hl : l.Sublist (B.D (top n)).verts)
    (hn : ∀ v ∈ l, B.M.IsNode v) :
    l.Sublist (B.withDetTraces isNode edgeCell chordFn hisNode hedgeCell hchordFn).topList :=
  (B.withDetTraces_props isNode edgeCell chordFn hisNode hedgeCell hchordFn (top n)).2.2.2.2.2.1
    l hl hn

end BandSphere

end

end MinorDecomp
