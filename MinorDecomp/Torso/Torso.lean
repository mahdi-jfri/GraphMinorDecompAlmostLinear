module

public import MinorDecomp.Lean.Balance
public import MinorDecomp.Society.OrderedBags
import MinorDecomp.Wram.FastArithHook

/-!
# The torso `J⟨K⟩` of a vertex set and components off a set

This file formalizes the torso `J⟨K⟩` of a vertex subset `K ⊆ V(J)` from
Section 5 ("Recursion on a completed torso") of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

> For a graph `J` and a set `P` of its vertices, consider the components `C` of `J - P`. Define
> `J⟨P⟩` as `J[P]` with `N_J(C)` completed to a clique for every such component `C`.

It reuses `completedGraph` from `MinorDecomp/Lean/Balance.lean` (`Graph.torso := completedGraph`)
and provides the component-off-a-set API used by Lemmas 5.1, 6.1 and 7.1:

* `Graph.torso J K`: `J⟨K⟩` (an `abbrev` for `completedGraph J K`).
* `Graph.compOff J K w hw`: the connected component `C` of `w` in `J - K`.
* `Graph.compOffNbr J K w hw`: the neighbourhood `N_J(C)` in `K` of that component.
* `SimpleGraph.deleteSet H A`: the subgraph `H - A` obtained by removing vertices in `A`.
* `Graph.compOffNbr_eq_openNbr_compOff`: for a valid graph `J`, `J.compOffNbr K w hw = J.openNbr (J.compOff K w hw)`.
* `Graph.torso_adj_iff`: exact characterization of `(J.torso K).Adj` in terms of `J.adj` and
  `J.compOffNbr`.
-/

namespace MinorDecomp

@[expose] public section

/-- The torso `J⟨K⟩` of a vertex set `K` in `J` (Section 5): `J[K]` with the
neighbourhood `N_J(C)` of each connected component `C` of `J - K` completed to a clique. This is
definitionally `completedGraph J K` from `MinorDecomp/Lean/Balance.lean`. -/
abbrev Graph.torso (J : Graph) (K : Finset ℕ) : SimpleGraph ℕ :=
  completedGraph J K

/-- The connected component of `w` in `J - K`, as a finite set of vertices. -/
noncomputable def Graph.compOff (J : Graph) (K : Finset ℕ) (w : ℕ) (hw : w < J.n ∧ w ∉ K) :
    Finset ℕ :=
  letI := Classical.decPred fun w' =>
    ∃ hw' : w' < J.n ∧ w' ∉ K,
      (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ K}).Reachable ⟨w, hw⟩ ⟨w', hw'⟩
  (Finset.range J.n).filter fun w' =>
    ∃ hw' : w' < J.n ∧ w' ∉ K,
      (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ K}).Reachable ⟨w, hw⟩ ⟨w', hw'⟩

/-- The neighbourhood `N_J(C)` in `K` of the connected component `C = J.compOff K w hw` of `w`
in `J - K`. When `J.IsValid`, this equals the full open neighbourhood `J.openNbr C`
(`Graph.compOffNbr_eq_openNbr_compOff`). -/
noncomputable def Graph.compOffNbr (J : Graph) (K : Finset ℕ) (w : ℕ) (hw : w < J.n ∧ w ∉ K) :
    Finset ℕ :=
  letI := Classical.decPred fun u => ∃ w' ∈ J.compOff K w hw, J.adj.Adj w' u
  K.filter fun u => ∃ w' ∈ J.compOff K w hw, J.adj.Adj w' u

/-- Deleting a set `A` of vertices from a simple graph on `ℕ`: keep only edges with neither end
in `A`. -/
def deleteSet (H : SimpleGraph ℕ) (A : Finset ℕ) : SimpleGraph ℕ where
  Adj u v := u ∉ A ∧ v ∉ A ∧ H.Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, H.adj_symm hadj⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ => H.loopless.irrefl _ hadj⟩

/-- Completing a vertex set `X` to a clique inside a simple graph `H`: `H + K_X` (Section 5: "Write
`+ K_X` for completing a specified set `X`"). -/
def addClique (H : SimpleGraph ℕ) (X : Finset ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ (H.Adj u v ∨ (u ∈ X ∧ v ∈ X))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.imp H.adj_symm fun ⟨hu, hv⟩ => ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

end

public section

namespace Graph

lemma mem_compOff_iff {J : Graph} {K : Finset ℕ} {w : ℕ} {hw : w < J.n ∧ w ∉ K} {w' : ℕ} :
    w' ∈ J.compOff K w hw ↔
      ∃ hw' : w' < J.n ∧ w' ∉ K,
        (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ K}).Reachable ⟨w, hw⟩ ⟨w', hw'⟩ := by
  classical
  simp only [compOff, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hw', _⟩
  exact hw'.1

lemma self_mem_compOff {J : Graph} {K : Finset ℕ} {w : ℕ} (hw : w < J.n ∧ w ∉ K) :
    w ∈ J.compOff K w hw :=
  mem_compOff_iff.mpr ⟨hw, SimpleGraph.Reachable.refl _⟩

lemma compOff_mem_lt_and_notMem {J : Graph} {K : Finset ℕ} {w : ℕ} {hw : w < J.n ∧ w ∉ K}
    {w' : ℕ} (h : w' ∈ J.compOff K w hw) : w' < J.n ∧ w' ∉ K :=
  (mem_compOff_iff.mp h).1

lemma compOff_eq_of_mem {J : Graph} {K : Finset ℕ} {w w' : ℕ} {hw : w < J.n ∧ w ∉ K}
    (hw' : w' < J.n ∧ w' ∉ K) (hmem : w' ∈ J.compOff K w hw) :
    J.compOff K w' hw' = J.compOff K w hw := by
  obtain ⟨_, hreach⟩ := mem_compOff_iff.mp hmem
  ext x
  rw [mem_compOff_iff, mem_compOff_iff]
  exact ⟨fun ⟨hx, hr⟩ => ⟨hx, hreach.trans hr⟩, fun ⟨hx, hr⟩ => ⟨hx, hreach.symm.trans hr⟩⟩

lemma mem_compOffNbr_iff {J : Graph} {K : Finset ℕ} {w : ℕ} {hw : w < J.n ∧ w ∉ K} {u : ℕ} :
    u ∈ J.compOffNbr K w hw ↔ u ∈ K ∧ ∃ w' ∈ J.compOff K w hw, J.adj.Adj w' u := by
  classical
  simp [compOffNbr]

lemma compOffNbr_subset {J : Graph} {K : Finset ℕ} {w : ℕ} (hw : w < J.n ∧ w ∉ K) :
    J.compOffNbr K w hw ⊆ K := by
  intro u hu
  exact (mem_compOffNbr_iff.mp hu).1

lemma compOffNbr_eq_of_mem {J : Graph} {K : Finset ℕ} {w w' : ℕ} {hw : w < J.n ∧ w ∉ K}
    (hw' : w' < J.n ∧ w' ∉ K) (hmem : w' ∈ J.compOff K w hw) :
    J.compOffNbr K w' hw' = J.compOffNbr K w hw := by
  ext u
  rw [mem_compOffNbr_iff, mem_compOffNbr_iff, compOff_eq_of_mem hw' hmem]

/-- In a valid graph `J`, the neighbours in `K` of a connected component `C` of `J - K` are
precisely all open neighbours `N_J(C)` of `C` in `J`. -/
theorem compOffNbr_eq_openNbr_compOff {J : Graph} (hJ : J.IsValid) {K : Finset ℕ}
    {w : ℕ} (hw : w < J.n ∧ w ∉ K) :
    J.compOffNbr K w hw = J.openNbr (J.compOff K w hw) := by
  ext u
  rw [mem_compOffNbr_iff, Graph.mem_openNbr]
  constructor
  · rintro ⟨huK, w', hw'C, hadj⟩
    refine ⟨(hJ.adj_lt hadj).2, ?_, w', hw'C, hadj⟩
    intro huC
    exact (compOff_mem_lt_and_notMem huC).2 huK
  · rintro ⟨hult, hu_notC, w', hw'C, hadj⟩
    refine ⟨?_, w', hw'C, hadj⟩
    by_contra hu_notK
    obtain ⟨hw', hr⟩ := mem_compOff_iff.mp hw'C
    have hstep : (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ K}).Adj ⟨w', hw'⟩ ⟨u, hult, hu_notK⟩ := hadj
    exact hu_notC (mem_compOff_iff.mpr ⟨⟨hult, hu_notK⟩, hr.trans hstep.reachable⟩)

/-- Characterization of edges in the set torso `J⟨K⟩` (`Graph.torso J K`): two distinct vertices
of `K` are adjacent iff they are adjacent in `J` or both lie in the neighbourhood `N_J(C)` of some
connected component `C` of `J - K`. -/
theorem torso_adj_iff {J : Graph} {K : Finset ℕ} {a b : ℕ} :
    (J.torso K).Adj a b ↔
      a ≠ b ∧ a ∈ K ∧ b ∈ K ∧
        (J.adj.Adj a b ∨
          ∃ (w : ℕ) (hw : w < J.n ∧ w ∉ K),
            a ∈ J.compOffNbr K w hw ∧ b ∈ J.compOffNbr K w hw) := by
  change (a ≠ b ∧ a ∈ K ∧ b ∈ K ∧
      (J.adj.Adj a b ∨
        ∃ (w₁ : ℕ) (hw₁ : w₁ < J.n ∧ w₁ ∉ K) (w₂ : ℕ) (hw₂ : w₂ < J.n ∧ w₂ ∉ K),
          (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ K}).Reachable ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ∧
          J.adj.Adj w₁ a ∧ J.adj.Adj w₂ b)) ↔ _
  refine and_congr_right fun _ => and_congr_right fun haK => and_congr_right fun hbK =>
    or_congr_right ?_
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hr, h1, h2⟩
    refine ⟨w₁, hw₁, ?_, ?_⟩
    · exact mem_compOffNbr_iff.mpr ⟨haK, w₁, self_mem_compOff hw₁, h1⟩
    · exact mem_compOffNbr_iff.mpr ⟨hbK, w₂, mem_compOff_iff.mpr ⟨hw₂, hr⟩, h2⟩
  · rintro ⟨w, hw, ha, hb⟩
    obtain ⟨_, w₁, hw₁C, h1⟩ := mem_compOffNbr_iff.mp ha
    obtain ⟨_, w₂, hw₂C, h2⟩ := mem_compOffNbr_iff.mp hb
    obtain ⟨hw₁, hr₁⟩ := mem_compOff_iff.mp hw₁C
    obtain ⟨hw₂, hr₂⟩ := mem_compOff_iff.mp hw₂C
    exact ⟨w₁, hw₁, w₂, hw₂, hr₁.symm.trans hr₂, h1, h2⟩

end Graph

lemma addClique_adj_iff {H : SimpleGraph ℕ} {X : Finset ℕ} {u v : ℕ} :
    (addClique H X).Adj u v ↔ u ≠ v ∧ (H.Adj u v ∨ (u ∈ X ∧ v ∈ X)) :=
  Iff.rfl

end

end MinorDecomp
