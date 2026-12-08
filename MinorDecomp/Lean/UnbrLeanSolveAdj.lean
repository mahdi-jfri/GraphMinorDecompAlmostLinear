module

public import MinorDecomp.Lean.UnbrLeanEnumMath
public import MinorDecomp.Wram.Incidence
import MinorDecomp.Wram.FastArithHook

/-!
# The incidence lists of a simple graph are adjacency lists

The program of Main Lemma 4.9 builds the graph of each leaf as a list of edges, and then its
incidence lists with `Wram.incBuild`. Lemma 15.13 needs adjacency lists: each list without repeats,
and with exactly the neighbours. For a simple graph the incidence lists are such lists
(`isAdjList_incNbrList`).

The first three lemmas repeat private lemmas of `SparsifierWram.lean`, with the same proofs.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

private theorem ml_dirIncidences_projNbr_nodup {G : Graph} (hG : G.IsSimple) :
    ((dirIncidences G).map fun t => (t.1, t.2.1)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  simp only [List.length_map, length_dirIncidences] at ha hb
  simp only [List.getElem_map] at heq
  have hget : ∀ i (hi : i < G.m + G.m),
      (dirIncidences G)[i]'(by rw [length_dirIncidences]; exact hi) =
      if i % 2 = 0 then
        ((G.edges.getD (i / 2) (0, 0)).1, (G.edges.getD (i / 2) (0, 0)).2, i / 2)
      else
        ((G.edges.getD (i / 2) (0, 0)).2, (G.edges.getD (i / 2) (0, 0)).1, i / 2) := by
    intro i hi
    have h1 := List.getD_eq_getElem (dirIncidences G) (0, 0, 0)
      (by rw [length_dirIncidences]; exact hi)
    rw [← h1]
    by_cases hev : i % 2 = 0
    · rw [ite_eq_left hev]
      have hdiv : i = i / 2 + i / 2 := by wr_omega
      conv_lhs => rw [hdiv]
      exact dirIncidences_getD_even G (by wr_omega)
    · rw [ite_eq_right hev]
      have hdiv : i = i / 2 + i / 2 + 1 := by wr_omega
      conv_lhs => rw [hdiv]
      exact dirIncidences_getD_odd G (by wr_omega)
  have hga := hget a ha
  have hgb := hget b hb
  rw [hga, hgb] at heq
  have hja : a / 2 < G.m := by wr_omega
  have hjb : b / 2 < G.m := by wr_omega
  have hea_eq : G.edges.getD (a / 2) (0, 0) = G.edges[a / 2]'hja :=
    List.getD_eq_getElem _ _ hja
  have heb_eq : G.edges.getD (b / 2) (0, 0) = G.edges[b / 2]'hjb :=
    List.getD_eq_getElem _ _ hjb
  have hsym : s((G.edges[a / 2]'hja).1, (G.edges[a / 2]'hja).2) =
      s((G.edges[b / 2]'hjb).1, (G.edges[b / 2]'hjb).2) := by
    rw [← hea_eq, ← heb_eq]
    by_cases h1 : a % 2 = 0 <;> by_cases h2 : b % 2 = 0 <;>
      simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
    · rw [heq.1, heq.2]
    · rw [heq.1, heq.2]; exact Sym2.eq_swap
    · rw [heq.1, heq.2]; exact Sym2.eq_swap
    · rw [heq.1, heq.2]
  have hnd_e := List.nodup_iff_injective_getElem.mp hG.2.2
  have hdiv_eq : a / 2 = b / 2 := by
    have h := hnd_e (a₁ := ⟨a / 2, by simpa [Graph.m] using hja⟩)
      (a₂ := ⟨b / 2, by simpa [Graph.m] using hjb⟩) (by simp only [List.getElem_map]; exact hsym)
    exact congrArg Fin.val h
  have hloop : (G.edges.getD (a / 2) (0, 0)).1 ≠ (G.edges.getD (a / 2) (0, 0)).2 := by
    rw [hea_eq]; exact hG.2.1 _ (List.getElem_mem hja)
  rw [hdiv_eq] at heq hloop
  apply Fin.ext; dsimp only
  by_cases h1 : a % 2 = 0 <;> by_cases h2 : b % 2 = 0 <;>
    simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
  · wr_omega
  · exact (hloop heq.1).elim
  · exact (hloop heq.1.symm).elim
  · wr_omega

theorem ml_incNbrList_nodup {G : Graph} (hG : G.IsSimple) (u : ℕ) :
    (incNbrList G u).Nodup := by
  have hnd := (ml_dirIncidences_projNbr_nodup hG)
  have hsub : ((dirIncidences G).filter fun t => t.1 = u).Sublist (dirIncidences G) :=
    List.filter_sublist
  have hnd2 : (((dirIncidences G).filter fun t => t.1 = u).map fun t => (t.1, t.2.1)).Nodup :=
    hnd.sublist (hsub.map _)
  have heq : incNbrList G u =
      (((dirIncidences G).filter fun t => t.1 = u).map fun t => (t.1, t.2.1)).map Prod.snd := by
    simp [incNbrList, incidences, List.map_map]
  rw [heq]
  refine hnd2.map_on ?_
  intro p₁ hp₁ p₂ hp₂ hsnd
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp₁ hp₂
  obtain ⟨t₁, ⟨_, ht₁⟩, rfl⟩ := hp₁
  obtain ⟨t₂, ⟨_, ht₂⟩, rfl⟩ := hp₂
  exact Prod.ext (ht₁.trans ht₂.symm) hsnd

theorem ml_mem_incNbrList_iff {G : Graph} (hG : G.IsSimple) {u v : ℕ} :
    v ∈ incNbrList G u ↔ G.adj.Adj u v := by
  rw [adj_iff_mem_incNbrList]
  refine ⟨fun hv => ⟨?_, hv⟩, fun h => h.2⟩
  intro heq; subst heq
  obtain ⟨e, he, hje⟩ := mem_incNbrList_iff.mp hv
  rcases hje with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hG.2.1 e he (by wr_omega)
  · exact hG.2.1 e he (by wr_omega)

/-- **The incidence lists of a simple graph are adjacency lists.** -/
theorem isAdjList_incNbrList {G : Graph} (hG : G.IsSimple) : G.IsAdjList (incNbrList G) :=
  fun u _ => ⟨ml_incNbrList_nodup hG u, fun _ => ml_mem_incNbrList_iff hG⟩

end MinorDecomp
