module

public import MinorDecomp.Statement.Society
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Vortex transactions on the original edge numbers

Keep the edge numbers of the input graph and replace edges outside the cell
by loops. A transaction path joins distinct society vertices and cannot use a loop.
-/

@[expose] public section

namespace MinorDecomp

/-- The graph of a cell for the ordinary transaction checker, retaining the input
edge numbers by replacing edges outside the cell by loops. -/
def cellCheckSociety (G : Graph) (c : Cell) : Society :=
  ⟨⟨G.n, List.ofFn fun i : Fin G.m => if i.val ∈ c.edges then G.edge i else (0, 0)⟩, c.ports⟩

theorem cellCheckSociety_m (G : Graph) (c : Cell) : (cellCheckSociety G c).graph.m = G.m := by
  simp [cellCheckSociety, Graph.m]

theorem cellCheckSociety_edge (G : Graph) (c : Cell) (i : Fin (cellCheckSociety G c).graph.m) :
    (cellCheckSociety G c).graph.edge i =
      if i.val ∈ c.edges then G.edge ⟨i.val, cellCheckSociety_m G c ▸ i.isLt⟩ else (0, 0) := by
  simp [cellCheckSociety, Graph.edge]

private theorem Path.edge_getD_ne {G : Graph} {V E : Set ℕ} {P : Path}
    (hp : P.IsPathIn G V E) (i : Fin P.edges.length) :
    P.verts.getD i 0 ≠ P.verts.getD (i.val + 1) 0 := by
  have hi : i.val < P.verts.length := by have := hp.2.2.1; omega
  have hj : i.val + 1 < P.verts.length := by have := hp.2.2.1; omega
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp hp.2.1 _ _ hi hj (by omega)

private theorem Path.edges_nonempty_of_distinct_ends {G : Graph} {V E : Set ℕ} {P : Path}
    (hp : P.IsPathIn G V E) (hne : P.first ≠ P.last) : 0 < P.edges.length := by
  by_contra! hz
  have hl : P.verts.length = 1 := by have := hp.2.2.1; omega
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hl
  exact hne (by simp [Path.first, Path.last, hv])

private theorem Path.forall_verts_of_edges {P : Path} {A : ℕ → Prop}
    (h : P.edges.length + 1 = P.verts.length) (hne : 0 < P.edges.length)
    (he : ∀ i : Fin P.edges.length, A (P.verts.getD i 0) ∧ A (P.verts.getD (i.val + 1) 0)) :
    ∀ v ∈ P.verts, A v := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  by_cases hz : i < P.edges.length
  · simpa only [List.getD_eq_getElem _ _ hi] using (he ⟨i, hz⟩).1
  · have hk : i - 1 < P.edges.length := by omega
    have heq : i - 1 + 1 = i := by omega
    have ha := (he ⟨i - 1, hk⟩).2
    change A (P.verts.getD (i - 1 + 1) 0) at ha
    simpa only [heq, List.getD_eq_getElem _ _ hi] using ha

/-- When the cell lists the ends of all its edges, transactions in its vortex
society are exactly ordinary transactions on the graph with the unused edges masked. -/
theorem cellCheckSociety_isTransaction_iff {G : Graph} {c : Cell} {T : Transaction}
    (hv : ∀ v ∈ c.verts, v < G.n)
    (he : ∀ j ∈ c.edges, ∃ hj : j < G.m,
      (G.edge ⟨j, hj⟩).1 ∈ c.verts ∧ (G.edge ⟨j, hj⟩).2 ∈ c.verts) :
    T.IsTransaction (cellCheckSociety G c) ↔
      T.IsTransactionIn G {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports := by
  let S := cellCheckSociety G c
  change T.IsTransaction S ↔ _
  have hm : S.graph.m = G.m := cellCheckSociety_m G c
  change (T.IsTransactionIn S.graph {v | v < G.n} {j | j < S.graph.m} c.ports) ↔ _
  constructor
  · rintro ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩
    refine ⟨?_, hdisj, A, B, hA, hB, hAB, hends⟩
    intro P hP
    obtain ⟨hp, hinter⟩ := hpaths P hP
    have hend : P.first ≠ P.last := by
      intro heq
      rcases hends P hP with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · exact Set.disjoint_left.mp hAB hf (heq ▸ hl)
      · exact Set.disjoint_left.mp hAB (heq ▸ hl) hf
    have hEdge (i : Fin P.edges.length) : ∃ hj : P.edges[i] < G.m, P.edges[i] ∈ c.edges ∧
        Joins (G.edge ⟨P.edges[i], hj⟩) (P.verts.getD i 0) (P.verts.getD (i.val + 1) 0) := by
      obtain ⟨hj, _, hjn⟩ := hp.2.2.2.2 i
      rw [cellCheckSociety_edge] at hjn
      split at hjn
      · exact ⟨hm ▸ hj, ‹_›, hjn⟩
      · have hne := Path.edge_getD_ne hp i
        rcases hjn with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hne (h1.symm.trans h2)).elim
        · exact (hne (h2.symm.trans h1)).elim
    refine ⟨⟨hp.1, hp.2.1, hp.2.2.1, ?_, hEdge⟩, hinter⟩
    change ∀ v ∈ P.verts, v ∈ c.verts
    apply Path.forall_verts_of_edges (A := fun v => v ∈ c.verts) hp.2.2.1 (Path.edges_nonempty_of_distinct_ends hp hend)
    intro i
    obtain ⟨_, hj, hjoin⟩ := hEdge i
    obtain ⟨_, h1, h2⟩ := he _ hj
    rcases hjoin with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ h1, hb ▸ h2⟩
    · exact ⟨hb ▸ h2, ha ▸ h1⟩
  · rintro ⟨hpaths, hdisj, hends⟩
    refine ⟨?_, hdisj, hends⟩
    intro P hP
    obtain ⟨hp, hinter⟩ := hpaths P hP
    refine ⟨⟨hp.1, hp.2.1, hp.2.2.1, fun v hm => hv v (hp.2.2.2.1 v hm), ?_⟩, hinter⟩
    intro i
    obtain ⟨hj, hmem, hjoin⟩ := hp.2.2.2.2 i
    refine ⟨hm.symm ▸ hj, hm.symm ▸ hj, ?_⟩
    change P.edges[i] ∈ c.edges at hmem
    rw [cellCheckSociety_edge]
    simpa only [Fin.val_mk, ite_eq_left hmem] using hjoin

end MinorDecomp
