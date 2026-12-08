module

public import MinorDecomp.Wall.Claim13AEscapeAlgo
public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wram.FastArithHook

/-!
# Reading an escape-path result as a graph walk

The existing escape search returns a simple vertex list. The mathematical
forest extension uses a simple graph walk with that same support. This
file supplies the conversion without changing any vertices or endpoints.
It connects the escape search to the graph proofs in GSW Lemma 7.1.
-/

namespace MinorDecomp.Wall

public section

/-- A simple vertex list determines a graph walk with exactly that support. -/
theorem flatSimplePath_walk {V : Type*} {G : SimpleGraph V} {P : List V} {u v : V}
    (hP : IsSimplePath G P) (hu : P.head? = some u) (hv : P.getLast? = some v) :
    ∃ w : G.Walk u v, w.IsPath ∧ w.support = P := by
  induction P generalizing u with
  | nil => simp at hu
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hv
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
    | cons b t' =>
      have hlast : (b :: t').getLast? = some v := by simpa using hv
      have hab : G.Adj a b := hP.2.2 0 (by simp)
      have ht_path : IsSimplePath G (b :: t') := by
        refine ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hP.2.1).2, fun i hi => ?_⟩
        exact hP.2.2 (i + 1) (by simpa using hi)
      obtain ⟨w, hw_path, hw_supp⟩ := ih ht_path rfl hlast
      refine ⟨SimpleGraph.Walk.cons hab w, ?_, by simp [hw_supp]⟩
      rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨hw_path, ?_⟩
      rw [hw_supp]
      exact (List.nodup_cons.mp hP.2.1).1

/-- An escape-path result is simple in the graph's existing adjacency relation. -/
theorem flatEscapePath_simple {G : Graph} {S T B : Set ℕ} {vs : List ℕ}
    (h : IsEscapePath G S T B vs) : IsSimplePath G.adj vs := by
  obtain ⟨hlen, hnd, _, _, _, _, hedges⟩ := h
  refine ⟨by intro heq; simp only [heq, List.length_nil] at hlen; wr_omega, hnd, ?_⟩
  intro i hi
  have hne : vs[i]'(by wr_omega) ≠ vs[i + 1]'hi := by
    intro heq
    have := hnd.getElem_inj_iff.mp heq
    wr_omega
  exact Wram.adj_iff_mem_incNbrList.mpr
    ⟨hne, (mem_incNbrList_hasEdge_iff G _ _).mpr (hedges i hi)⟩

/-- The canonical walk has the exact support and endpoints returned by the
escape search. In particular no extra vertices are chosen in this conversion. -/
theorem flatEscapePath_walk {G : Graph} {S T B : Set ℕ} {vs : List ℕ}
    (h : IsEscapePath G S T B vs) :
    ∃ w : G.adj.Walk (vs.headD 0) (vs.getLastD 0), w.IsPath ∧ w.support = vs := by
  have hsimple := flatEscapePath_simple h
  have hhead : vs.head? = some (vs.headD 0) := by
    cases vs with
    | nil => exact (hsimple.1 rfl).elim
    | cons a t => rfl
  have hlast : vs.getLast? = some (vs.getLastD 0) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hsimple.1]
    rfl
  exact flatSimplePath_walk hsimple hhead hlast

end

end MinorDecomp.Wall
