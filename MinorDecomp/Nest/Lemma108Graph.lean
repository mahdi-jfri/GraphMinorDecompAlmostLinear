module

public import MinorDecomp.Nest.DiskSplitPrep
public import MinorDecomp.Nest.Defs
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Graph tools for Lemma 10.8

The separation step of Lemma 10.8 (`lem:disk-split`) works in the graph of the
region edges and the blue legs, not in the induced graph. This file gives the tools.

* `Graph.keepEdges`: the graph with only the edges whose numbers lie in a set `E`.
* `walk_to_pathE`: a simple walk of this graph is a path of the original graph whose edges lie in
  `E`.
* `Path.connected_keepEdges`, `Cycle.connected_keepEdges`: the vertices of a path or a cycle
  whose edges lie in `E` are connected in it.
-/

namespace MinorDecomp

@[expose] public section

namespace Graph

/-- The graph `G` with only the edges whose numbers lie in `E`. -/
noncomputable def keepEdges (G : Graph) (E : Set ℕ) : Graph := by
  classical
  exact ⟨G.n, ((List.finRange G.m).filter fun j => decide (j.1 ∈ E)).map G.edge⟩

theorem mem_keepEdges {G : Graph} {E : Set ℕ} {e : ℕ × ℕ} :
    e ∈ (G.keepEdges E).edges ↔ ∃ j : Fin G.m, j.1 ∈ E ∧ G.edge j = e := by
  classical
  unfold keepEdges
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

theorem keepEdges_adj {G : Graph} {E : Set ℕ} {u v : ℕ} :
    (G.keepEdges E).adj.Adj u v ↔ u ≠ v ∧ ∃ j : Fin G.m, j.1 ∈ E ∧ Joins (G.edge j) u v := by
  show (u ≠ v ∧ ∃ e ∈ (G.keepEdges E).edges, Joins e u v) ↔ _
  constructor
  · rintro ⟨h, e, he, hj⟩
    obtain ⟨j, hjE, rfl⟩ := mem_keepEdges.mp he
    exact ⟨h, j, hjE, hj⟩
  · rintro ⟨h, j, hjE, hj⟩
    exact ⟨h, _, mem_keepEdges.mpr ⟨j, hjE, rfl⟩, hj⟩

end Graph

/-- A simple walk of `G` with only the edges in `E` is a path of `G` with edges in `E`. -/
theorem walk_to_pathE {G : Graph} {E V : Set ℕ} {u v : ℕ}
    (p : (G.keepEdges E).adj.Walk u v) (hp : p.IsPath) (hpV : ∀ w ∈ p.support, w ∈ V) :
    ∃ P : Path, P.IsPathIn G V E ∧ P.verts = p.support ∧ P.first = u ∧ P.last = v := by
  classical
  induction p with
  | @nil u0 =>
    refine ⟨⟨[u0], []⟩, ⟨List.cons_ne_nil _ _, List.nodup_singleton _, rfl,
      fun w hw => hpV w (by simpa using hw), fun i => Fin.elim0 i⟩, rfl, rfl, rfl⟩
  | @cons a b c hab rest ih =>
    have hrest_p : rest.IsPath := hp.of_cons
    have hrest_V : ∀ w ∈ rest.support, w ∈ V := fun w hw => hpV w (List.mem_cons_of_mem _ hw)
    obtain ⟨P0, hP0, hverts0, hfirst0, hlast0⟩ := ih hrest_p hrest_V
    obtain ⟨_, j, hjE, hJ⟩ := Graph.keepEdges_adj.mp hab
    have ha_not : a ∉ rest.support := by
      have hnd : (a :: rest.support).Nodup := hp.support_nodup
      exact (List.nodup_cons.mp hnd).1
    refine ⟨⟨a :: P0.verts, j.1 :: P0.edges⟩, ⟨List.cons_ne_nil _ _,
      List.nodup_cons.mpr ⟨hverts0 ▸ ha_not, hP0.2.1⟩,
      by simp [hP0.2.2.1],
      fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hpV w (List.mem_cons_self ..)
        · exact hP0.2.2.2.1 w hw',
      fun ⟨i, hi⟩ => ?_⟩, by change a :: P0.verts = a :: rest.support; rw [hverts0], rfl, ?_⟩
    · cases i with
      | zero =>
        refine ⟨j.2, hjE, ?_⟩
        have hget0 : (a :: P0.verts).getD 0 0 = a := rfl
        have hget1 : (a :: P0.verts).getD 1 0 = b := by
          rw [← hfirst0]
          cases hvs : P0.verts with
          | nil => exact (hP0.1 hvs).elim
          | cons x xs => simp [Path.first, hvs]
        rw [hget0, hget1]
        exact hJ
      | succ i' =>
        have hi' : i' < P0.edges.length := by simpa using hi
        obtain ⟨hlt, hmem, hJ'⟩ := hP0.2.2.2.2 ⟨i', hi'⟩
        refine ⟨hlt, hmem, ?_⟩
        simpa using hJ'
    · have hne0 : P0.verts ≠ [] := hP0.1
      unfold Path.last at hlast0 ⊢
      cases hvs : P0.verts with
      | nil => exact (hne0 hvs).elim
      | cons x xs => simp only [hvs, List.getLastD_cons] at hlast0 ⊢; exact hlast0

/-- Vertex `i` of a path and vertex `0` are joined by a walk on its first `i + 1` vertices in `G`
with only the edges in `E`, when the edges of the path lie in `E`. -/
theorem Path.reachable_keepEdges {G : Graph} {V E' E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E') (hE : ∀ e ∈ P.edges, e ∈ E) :
    ∀ i (hi : i < P.verts.length),
      ((G.keepEdges E).adj.induce {v | v ∈ P.verts}).Reachable
        ⟨P.verts[0]'(by omega), List.getElem_mem _⟩ ⟨P.verts[i], List.getElem_mem _⟩ := by
  intro i
  induction i with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ i ih =>
    intro hi
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    have hlen := hP.2.2.1
    obtain ⟨hlt, _, hJ⟩ := hP.2.2.2.2 ⟨i, by omega⟩
    rw [SimpleGraph.induce_adj]
    refine Graph.keepEdges_adj.mpr ⟨fun h => ?_, ⟨_, hlt⟩, hE _ (List.getElem_mem _), ?_⟩
    · have := (List.Nodup.getElem_inj_iff hP.2.1).mp h
      omega
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hJ
      exact hJ

/-- The vertices of a path whose edges lie in `E` are connected in `G` with only the edges in
`E`. -/
theorem Path.connected_keepEdges {G : Graph} {V E' E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E') (hE : ∀ e ∈ P.edges, e ∈ E) :
    ((G.keepEdges E).adj.induce {v | v ∈ P.verts}).Connected := by
  have h0 : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  have : Nonempty {v | v ∈ P.verts} := ⟨⟨P.verts[0], List.getElem_mem _⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp a.2
  obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp b.2
  have ha : a = ⟨P.verts[i], List.getElem_mem _⟩ := Subtype.ext hia.symm
  have hb : b = ⟨P.verts[j], List.getElem_mem _⟩ := Subtype.ext hjb.symm
  rw [ha, hb]
  exact (Path.reachable_keepEdges hP hE i hi).symm.trans (Path.reachable_keepEdges hP hE j hj)

/-- Vertex `i` of a cycle and vertex `0` are joined in `G` with only the edges in `E`, when the
edges of the cycle lie in `E`. -/
theorem Cycle.reachable_keepEdges {G : Graph} {E : Set ℕ} {C : Cycle} (hC : C.IsCycleIn G)
    (hE : ∀ e ∈ C.edges, e ∈ E) :
    ∀ i (hi : i < C.verts.length),
      ((G.keepEdges E).adj.induce {v | v ∈ C.verts}).Reachable
        ⟨C.verts[0]'(by omega), List.getElem_mem _⟩ ⟨C.verts[i], List.getElem_mem _⟩ := by
  intro i
  induction i with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ i ih =>
    intro hi
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    obtain ⟨_, hlen, hnd, _, _, hJall⟩ := hC
    obtain ⟨hlt, hJ⟩ := hJall ⟨i, by omega⟩
    rw [SimpleGraph.induce_adj]
    refine Graph.keepEdges_adj.mpr ⟨fun h => ?_, ⟨_, hlt⟩, hE _ (List.getElem_mem _), ?_⟩
    · have := (List.Nodup.getElem_inj_iff hnd).mp h
      omega
    · rw [List.getD_eq_getElem _ _ (by omega), Nat.mod_eq_of_lt hi,
        List.getD_eq_getElem _ _ (by omega)] at hJ
      exact hJ

/-- The vertices of a cycle whose edges lie in `E` are connected in `G` with only the edges in
`E`. -/
theorem Cycle.connected_keepEdges {G : Graph} {E : Set ℕ} {C : Cycle} (hC : C.IsCycleIn G)
    (hE : ∀ e ∈ C.edges, e ∈ E) :
    ((G.keepEdges E).adj.induce {v | v ∈ C.verts}).Connected := by
  have h0 : 0 < C.verts.length := hC.1
  have : Nonempty {v | v ∈ C.verts} := ⟨⟨C.verts[0], List.getElem_mem _⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp a.2
  obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp b.2
  have ha : a = ⟨C.verts[i], List.getElem_mem _⟩ := Subtype.ext hia.symm
  have hb : b = ⟨C.verts[j], List.getElem_mem _⟩ := Subtype.ext hjb.symm
  rw [ha, hb]
  exact (Cycle.reachable_keepEdges hC hE i hi).symm.trans (Cycle.reachable_keepEdges hC hE j hj)

end

end MinorDecomp
