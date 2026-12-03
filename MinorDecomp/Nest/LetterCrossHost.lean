module

public import MinorDecomp.Nest.Lemma107LetterHost
public import MinorDecomp.Nest.LetterCrossHostCells
import all MinorDecomp.Nest.CycleSplit

/-!
# The host of a crosscap (Lemma 10.7)

This file proves `letterCrossHost : LetterCrossHostStatement`, constructing the projective-plane
host rendition for a crosscap band in Lemma 10.7 (`lem:band-step`, and 2056–2061 of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026)).

Using the assembled cell list `D.allCells` and map `D.M` from `LetterCrossHostCells.lean`, we prove
the remaining rendition conditions (edge containment and uniqueness, vertex coverage,
node-in-terminals, and shared-vertex-is-node) and package the result as a
`LetterHost S Z Vout Eout sph .crosscap`.
-/

namespace MinorDecomp

namespace LetterCrossHostInput.CrossHostMapData

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {I : LetterCrossHostInput S Z Vout Eout sph} (D : LetterCrossHostInput.CrossHostMapData I)

private theorem cell_edges : ∀ c ∈ D.allCells, ∀ e ∈ c.edges,
    ∃ h : e < S.graph.m, e ∈ bandHostE S.graph Z Eout (fun _ : Fin 1 => sph) ∧
      (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts := by
  intro c hc e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hV_c := D.cell_verts_V _ (List.getElem_mem hi)
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at he; simp [holeCell] at he
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ sph.cells[t].edges := by rwa [hEq, (D.nearCellOf_pve t).2.2] at he
    obtain ⟨hlt, h1, h2⟩ := sph.cell_edges _ (List.getElem_mem t.2) e he'
    have hv1 : (S.graph.edge ⟨e, hlt⟩).1 ∈ D.allCells[i].verts := by rw [hEq, (D.nearCellOf_pve t).2.1]; exact h1
    have hv2 : (S.graph.edge ⟨e, hlt⟩).2 ∈ D.allCells[i].verts := by rw [hEq, (D.nearCellOf_pve t).2.1]; exact h2
    have heout : e ∉ Eout := by
      rcases I.sph_cell_src t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at he'; exact I.src_Eout _ (List.mem_append_left _ (List.getElem_mem k'.2)) e he'
      · rw [hcs] at he'; exact I.src_Eout _ (List.mem_append_right _ (List.getElem_mem k'.2)) e he'
    have hncore : e ∉ sph.coreE := by
      rintro ⟨t', ht', het'⟩
      exact sph.cell_edisj t' t (fun h => sph.not_both (BandSphere.top n) (h ▸ ht') ht) e het' he'
    exact ⟨hlt, ⟨hlt, (hV_c _ hv1).2.1, (hV_c _ hv2).2.1, heout, fun _ => hncore⟩, hv1, hv2⟩
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ I.Ma.cells[k].edges := by rwa [hEq, (D.farACellOf_pve k).2.2] at he
    obtain ⟨hlt, h1, h2⟩ := I.Ma.cell_edges _ (List.getElem_mem k.2) e he'
    have hv1 : (S.graph.edge ⟨e, hlt⟩).1 ∈ D.allCells[i].verts := by rw [hEq, (D.farACellOf_pve k).2.1]; exact h1
    have hv2 : (S.graph.edge ⟨e, hlt⟩).2 ∈ D.allCells[i].verts := by rw [hEq, (D.farACellOf_pve k).2.1]; exact h2
    have hncore : e ∉ sph.coreE := by
      rintro ⟨t', _, het'⟩
      rcases I.sph_cell_src t' with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at het'; exact I.Ma.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
      · rw [hcs] at het'; exact I.shared_edges _ (List.getElem_mem k.2) _ (List.getElem_mem k'.2) e he' het'
    exact ⟨hlt, ⟨hlt, (hV_c _ hv1).2.1, (hV_c _ hv2).2.1,
      I.src_Eout _ (List.mem_append_left _ (List.getElem_mem k.2)) e he', fun _ => hncore⟩, hv1, hv2⟩
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ I.Mr.cells[k].edges := by rwa [hEq, (D.farRCellOf_pve k).2.2] at he
    obtain ⟨hlt, h1, h2⟩ := I.Mr.cell_edges _ (List.getElem_mem k.2) e he'
    have hv1 : (S.graph.edge ⟨e, hlt⟩).1 ∈ D.allCells[i].verts := by rw [hEq, (D.farRCellOf_pve k).2.1]; exact h1
    have hv2 : (S.graph.edge ⟨e, hlt⟩).2 ∈ D.allCells[i].verts := by rw [hEq, (D.farRCellOf_pve k).2.1]; exact h2
    have hncore : e ∉ sph.coreE := by
      rintro ⟨t', _, het'⟩
      rcases I.sph_cell_src t' with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
      · rw [hcs] at het'; exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.getElem_mem k.2) e het' he'
      · rw [hcs] at het'; exact I.Mr.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
    exact ⟨hlt, ⟨hlt, (hV_c _ hv1).2.1, (hV_c _ hv2).2.1,
      I.src_Eout _ (List.mem_append_right _ (List.getElem_mem k.2)) e he', fun _ => hncore⟩, hv1, hv2⟩

private theorem edge_unique : ∀ e ∈ bandHostE S.graph Z Eout (fun _ : Fin 1 => sph),
    ∃ i : Fin D.allCells.length, e ∈ D.allCells[i].edges ∧
      ∀ i' : Fin D.allCells.length, e ∈ D.allCells[i'].edges → i' = i := by
  intro e ⟨hlt, hz1, hz2, heout, hncore⟩
  have hncore0 : e ∉ sph.coreE := hncore ⟨0, by decide⟩
  have hexists : ∃ c ∈ D.allCells, e ∈ c.edges := by
    rcases I.cover_E e hlt hz1 hz2 heout with ⟨c, hc, hec⟩ | ⟨c, hc, hec⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : I.IsKeptA ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := I.keptA_mem_sph hkept
        have het : e ∈ sph.cells[t].edges := ht_eq.symm ▸ hec
        have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA :=
          (sph.two_sides (BandSphere.top n) (sph.refs t).faceA).resolve_left fun hin =>
            hncore0 ⟨t, hin, het⟩
        refine ⟨D.nearCellOf t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨t, (D.mem_nearIdx t).mpr hout, rfl⟩))), ?_⟩
        rw [(D.nearCellOf_pve t).2.2]; exact het
      · refine ⟨D.farACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farAIdx _).mpr hkept, rfl⟩))), ?_⟩
        rw [(D.farACellOf_pve ⟨k, hk⟩).2.2]; exact hec
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : I.IsKeptR ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := I.keptR_mem_sph hkept
        have het : e ∈ sph.cells[t].edges := ht_eq.symm ▸ hec
        have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA :=
          (sph.two_sides (BandSphere.top n) (sph.refs t).faceA).resolve_left fun hin =>
            hncore0 ⟨t, hin, het⟩
        refine ⟨D.nearCellOf t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨t, (D.mem_nearIdx t).mpr hout, rfl⟩))), ?_⟩
        rw [(D.nearCellOf_pve t).2.2]; exact het
      · refine ⟨D.farRCellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRIdx _).mpr hkept, rfl⟩)), ?_⟩
        rw [(D.farRCellOf_pve ⟨k, hk⟩).2.2]; exact hec
  obtain ⟨c, hc, hec⟩ := hexists
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨⟨i, hi⟩, hec, fun i' hi' => ?_⟩
  by_contra hne
  exact D.cell_edisj i' ⟨i, hi⟩ hne hi' hec

private theorem vert_cover : ∀ v ∈ bandHostV S.graph Z Vout (fun _ : Fin 1 => sph),
    D.M.IsNode v ∨ ∃ c ∈ D.allCells, v ∈ c.verts := by
  intro v ⟨hlt, hz, hvout, hcore⟩
  by_cases htop : v ∈ sph.topList
  · exact Or.inr ⟨D.holeCell, List.mem_cons_self, htop⟩
  have hncore : v ∉ sph.coreV := fun hc => htop (hcore ⟨0, by decide⟩ hc)
  have hfrom_sph_node : sph.M.IsNode v → D.M.IsNode v := fun ⟨z, hlz⟩ => by
    have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut z :=
      (sph.two_sides (BandSphere.top n) z).resolve_left fun hin => hncore (Or.inl ⟨z, Or.inl hin, hlz⟩)
    exact (D.isNode_iff v).mpr (Or.inr (Or.inr
      ((NodeMap.splitSide_isNode_iff sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) v).mpr
        ⟨z, Or.inl hout, hlz⟩)))
  rcases I.cover_V v hlt hz hvout with (hMa | ⟨c, hc, hvc⟩) | (hMr | ⟨c, hc, hvc⟩)
  · rcases I.farA.node_cover hMa with hfar | hW1 | hW2
    · exact Or.inl ((D.isNode_iff v).mpr (Or.inl hfar))
    · exact Or.inl (hfrom_sph_node (I.sph_isNode_of_piece (Or.inl hW1)))
    · exact Or.inl (hfrom_sph_node (I.sph_isNode_of_piece (Or.inr (Or.inr (Or.inl hW2)))))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkept : I.IsKeptA ⟨k, hk⟩
    · obtain ⟨t, ht_eq⟩ := I.keptA_mem_sph hkept
      have hvt : v ∈ sph.cells[t].verts := ht_eq.symm ▸ hvc
      have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA :=
        (sph.two_sides (BandSphere.top n) (sph.refs t).faceA).resolve_left fun hin =>
          hncore (Or.inr ⟨t, hin, hvt⟩)
      exact Or.inr ⟨D.nearCellOf t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨t, (D.mem_nearIdx t).mpr hout, rfl⟩))), by rw [(D.nearCellOf_pve t).2.1]; exact hvt⟩
    · exact Or.inr ⟨D.farACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farAIdx _).mpr hkept, rfl⟩))),
        by rw [(D.farACellOf_pve ⟨k, hk⟩).2.1]; exact hvc⟩
  · rcases I.farR.node_cover hMr with hfar | hS2 | hS1
    · exact Or.inl ((D.isNode_iff v).mpr (Or.inr (Or.inl hfar)))
    · exact Or.inl (hfrom_sph_node (I.sph_isNode_of_piece (Or.inr (Or.inr (Or.inr hS2)))))
    · exact Or.inl (hfrom_sph_node (I.sph_isNode_of_piece (Or.inr (Or.inl hS1))))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkept : I.IsKeptR ⟨k, hk⟩
    · obtain ⟨t, ht_eq⟩ := I.keptR_mem_sph hkept
      have hvt : v ∈ sph.cells[t].verts := ht_eq.symm ▸ hvc
      have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA :=
        (sph.two_sides (BandSphere.top n) (sph.refs t).faceA).resolve_left fun hin =>
          hncore (Or.inr ⟨t, hin, hvt⟩)
      exact Or.inr ⟨D.nearCellOf t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨t, (D.mem_nearIdx t).mpr hout, rfl⟩))), by rw [(D.nearCellOf_pve t).2.1]; exact hvt⟩
    · exact Or.inr ⟨D.farRCellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRIdx _).mpr hkept, rfl⟩)),
        by rw [(D.farRCellOf_pve ⟨k, hk⟩).2.1]; exact hvc⟩

private theorem node_in_ports : ∀ c ∈ D.allCells, ∀ v ∈ c.verts, D.M.IsNode v → v ∈ c.ports := by
  intro c hc v hvc hvnode
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hMa_of_Mr : I.Ma.HasVert v → I.Mr.M.IsNode v → I.Ma.M.IsNode v := fun h1 h2 =>
    I.isNode_Ma_of_mem_Ωa (I.mem_Ωa_of_banks
      (by simpa [Xb, Yb, List.append_assoc] using I.shared v h1 (Or.inl h2)))
  have hMr_of_Ma : I.Ma.M.IsNode v → I.Mr.HasVert v → I.Mr.M.IsNode v := fun h1 h2 =>
    I.isNode_Mr_of_mem_Ωr (I.mem_Ωr_of_banks
      (by simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inl h1) h2))
  have hMa_or_Mr_of_near : I.nearMap.IsNode v → I.Ma.M.IsNode v ∨ I.Mr.M.IsNode v := fun hN => by
    rcases I.sph_isNode_imp (I.nearMap_isNode_imp hN) with h | h | h | h
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp h
      exact Or.inl ⟨z, hl⟩
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.S1.hM I.S1.hχ I.S1.isCycle v).mp h
      exact Or.inr ⟨z, hl⟩
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp h
      exact Or.inl ⟨z, hl⟩
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.S2.hM I.S2.hχ I.S2.isCycle v).mp h
      exact Or.inr ⟨z, hl⟩
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at hvc ⊢; exact hvc
  · rw [Fin.getElem_fin] at hEq
    rw [hEq, (D.nearCellOf_pve t).2.1] at hvc; rw [hEq, (D.nearCellOf_pve t).1]
    rcases (D.isNode_iff v).mp hvnode with hA | hR | hN
    · rcases I.sph_cell_src t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at hvc ⊢; exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvc (I.farA.farMap_isNode_imp hA)
      · rw [hcs] at hvc ⊢
        exact I.Mr.cell_np _ (List.getElem_mem k'.2) v hvc
          (hMr_of_Ma (I.farA.farMap_isNode_imp hA) (Or.inr ⟨_, List.getElem_mem k'.2, hvc⟩))
    · rcases I.sph_cell_src t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at hvc ⊢
        exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvc
          (hMa_of_Mr (Or.inr ⟨_, List.getElem_mem k'.2, hvc⟩) (I.farR.farMap_isNode_imp hR))
      · rw [hcs] at hvc ⊢; exact I.Mr.cell_np _ (List.getElem_mem k'.2) v hvc (I.farR.farMap_isNode_imp hR)
    · exact sph.cell_np _ (List.getElem_mem t.2) v hvc (I.nearMap_isNode_imp hN)
  · rw [Fin.getElem_fin] at hEq
    rw [hEq, (D.farACellOf_pve k).2.1] at hvc; rw [hEq, (D.farACellOf_pve k).1]
    have hMa : I.Ma.M.IsNode v := by
      rcases (D.isNode_iff v).mp hvnode with hA | hR | hN
      · exact I.farA.farMap_isNode_imp hA
      · exact hMa_of_Mr (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩) (I.farR.farMap_isNode_imp hR)
      · rcases hMa_or_Mr_of_near hN with h | h
        · exact h
        · exact hMa_of_Mr (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩) h
    exact I.Ma.cell_np _ (List.getElem_mem k.2) v hvc hMa
  · rw [Fin.getElem_fin] at hEq
    rw [hEq, (D.farRCellOf_pve k).2.1] at hvc; rw [hEq, (D.farRCellOf_pve k).1]
    have hMr : I.Mr.M.IsNode v := by
      rcases (D.isNode_iff v).mp hvnode with hA | hR | hN
      · exact hMr_of_Ma (I.farA.farMap_isNode_imp hA) (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩)
      · exact I.farR.farMap_isNode_imp hR
      · rcases hMa_or_Mr_of_near hN with h | h
        · exact hMr_of_Ma h (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩)
        · exact h
    exact I.Mr.cell_np _ (List.getElem_mem k.2) v hvc hMr

private theorem cell_shared (i j : Fin D.allCells.length) (hij : i ≠ j) {v : ℕ}
    (hvi : v ∈ D.allCells[i].verts) (hvj : v ∈ D.allCells[j].verts) : D.M.IsNode v := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hfrom_farA_cell : ∀ k, ¬ I.IsKeptA k → v ∈ I.Ma.cells[k].verts → I.Ma.M.IsNode v → D.M.IsNode v :=
    fun k hk hv hMa => (D.isNode_iff v).mpr (Or.inl (I.farA_isNode_of_port hk
      (I.Ma.cell_np _ (List.getElem_mem k.2) v hv hMa)))
  have hfrom_farR_cell : ∀ k, ¬ I.IsKeptR k → v ∈ I.Mr.cells[k].verts → I.Mr.M.IsNode v → D.M.IsNode v :=
    fun k hk hv hMr => (D.isNode_iff v).mpr (Or.inr (Or.inl (I.farR_isNode_of_port hk
      (I.Mr.cell_np _ (List.getElem_mem k.2) v hv hMr))))
  have hshared_Ma : I.Ma.HasVert v → I.Mr.HasVert v → I.Ma.M.IsNode v := fun h1 h2 =>
    I.isNode_Ma_of_mem_Ωa (I.mem_Ωa_of_banks
      (by simpa [Xb, Yb, List.append_assoc] using I.shared v h1 h2))
  have hshared_Mr : I.Ma.HasVert v → I.Mr.HasVert v → I.Mr.M.IsNode v := fun h1 h2 =>
    I.isNode_Mr_of_mem_Ωr (I.mem_Ωr_of_banks
      (by simpa [Xb, Yb, List.append_assoc] using I.shared v h1 h2))
  rcases D.idx_classify i with ⟨hi0, hiEq⟩ | ⟨ti, pi, hpi, hi1, hiEq, hti⟩ |
      ⟨ki, pi, hpi, hi1, hiEq, hki⟩ | ⟨ki, pi, hpi, hi1, hiEq, hki⟩ <;>
  rcases D.idx_classify j with ⟨hj0, hjEq⟩ | ⟨tj, pj, hpj, hj1, hjEq, htj⟩ |
      ⟨kj, pj, hpj, hj1, hjEq, hkj⟩ | ⟨kj, pj, hpj, hj1, hjEq, hkj⟩
  · exact absurd (by wr_omega) hne
  · rw [hiEq] at hvi; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (I.mem_topList_isNode_nearMap hvi)))
  · rw [hiEq] at hvi; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (I.mem_topList_isNode_nearMap hvi)))
  · rw [hiEq] at hvi; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (I.mem_topList_isNode_nearMap hvi)))
  · rw [hjEq] at hvj; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (I.mem_topList_isNode_nearMap hvj)))
  · rw [hiEq, (D.nearCellOf_pve ti).2.1] at hvi; rw [hjEq, (D.nearCellOf_pve tj).2.1] at hvj
    have htne : ti ≠ tj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.nearIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    have hport := sph.cell_np _ (List.getElem_mem ti.2) v hvi (sph.cell_sh ti tj htne v hvi hvj)
    obtain ⟨z, hz, hlz⟩ := (sph.refs ti).port_in_faceA v hport
    exact (D.isNode_iff v).mpr (Or.inr (Or.inr
      ((NodeMap.splitSide_isNode_iff sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) v).mpr
        ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hti), hlz⟩)))
  · rw [hiEq, (D.nearCellOf_pve ti).2.1] at hvi; rw [hjEq, (D.farACellOf_pve kj).2.1] at hvj
    rcases I.sph_cell_src ti with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hvi
      exact hfrom_farA_cell kj hkj hvj (I.Ma.cell_sh k' kj (fun h => hkj (h ▸ hk')) v hvi hvj)
    · rw [hcs] at hvi
      exact hfrom_farA_cell kj hkj hvj
        (hshared_Ma (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvi⟩))
  · rw [hiEq, (D.nearCellOf_pve ti).2.1] at hvi; rw [hjEq, (D.farRCellOf_pve kj).2.1] at hvj
    rcases I.sph_cell_src ti with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
    · rw [hcs] at hvi
      exact hfrom_farR_cell kj hkj hvj
        (hshared_Mr (Or.inr ⟨_, List.getElem_mem k'.2, hvi⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩))
    · rw [hcs] at hvi
      exact hfrom_farR_cell kj hkj hvj (I.Mr.cell_sh k' kj (fun h => hkj (h ▸ hk')) v hvi hvj)
  · rw [hjEq] at hvj; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (I.mem_topList_isNode_nearMap hvj)))
  · rw [hiEq, (D.farACellOf_pve ki).2.1] at hvi; rw [hjEq, (D.nearCellOf_pve tj).2.1] at hvj
    rcases I.sph_cell_src tj with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hvj
      exact hfrom_farA_cell ki hki hvi (I.Ma.cell_sh ki k' (fun h => hki (h.symm ▸ hk')) v hvi hvj)
    · rw [hcs] at hvj
      exact hfrom_farA_cell ki hki hvi
        (hshared_Ma (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvj⟩))
  · rw [hiEq, (D.farACellOf_pve ki).2.1] at hvi; rw [hjEq, (D.farACellOf_pve kj).2.1] at hvj
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farAIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact hfrom_farA_cell ki hki hvi (I.Ma.cell_sh ki kj hkne v hvi hvj)
  · rw [hiEq, (D.farACellOf_pve ki).2.1] at hvi; rw [hjEq, (D.farRCellOf_pve kj).2.1] at hvj
    exact hfrom_farA_cell ki hki hvi
      (hshared_Ma (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩))
  · rw [hjEq] at hvj; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (I.mem_topList_isNode_nearMap hvj)))
  · rw [hiEq, (D.farRCellOf_pve ki).2.1] at hvi; rw [hjEq, (D.nearCellOf_pve tj).2.1] at hvj
    rcases I.sph_cell_src tj with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
    · rw [hcs] at hvj
      exact hfrom_farR_cell ki hki hvi
        (hshared_Mr (Or.inr ⟨_, List.getElem_mem k'.2, hvj⟩) (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩))
    · rw [hcs] at hvj
      exact hfrom_farR_cell ki hki hvi (I.Mr.cell_sh ki k' (fun h => hki (h.symm ▸ hk')) v hvi hvj)
  · rw [hiEq, (D.farRCellOf_pve ki).2.1] at hvi; rw [hjEq, (D.farACellOf_pve kj).2.1] at hvj
    exact hfrom_farR_cell ki hki hvi
      (hshared_Mr (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩) (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩))
  · rw [hiEq, (D.farRCellOf_pve ki).2.1] at hvi; rw [hjEq, (D.farRCellOf_pve kj).2.1] at hvj
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farRIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact hfrom_farR_cell ki hki hvi (I.Mr.cell_sh ki kj hkne v hvi hvj)

private noncomputable def toLetterHost (D : LetterCrossHostInput.CrossHostMapData I) :
    LetterHost S Z Vout Eout sph .crosscap where
  host := D.toRendition
  hole := ⟨0, by simp [toRendition, allCells]⟩
  host_rend :=
    ⟨D.valid, D.nodes_V, ⟨D.outer.2, D.outer_app⟩, D.cell_valid, D.cell_ne_outer,
      D.cell_faces, D.cell_edges, D.edge_unique, D.vert_cover, D.node_in_ports,
      fun i j hij v hvi hvj => D.cell_shared i j hij hvi hvj⟩
  host_euler := D.euler
  host_orient := ⟨fun h => absurd h D.nonorient, fun h => by cases h⟩
  host_ordinary := fun i hi => by
    let i' : Fin D.allCells.length := i
    have hi0 : i'.1 ≠ 0 := fun h => hi (Fin.ext h)
    rcases D.idx_classify i' with ⟨h0, _⟩ | ⟨t, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩
    · exact absurd h0 hi0
    · change D.allCells[i'].ports.length ≤ 3
      rw [hEq, (D.nearCellOf_pve t).1]; exact sph.cell_ord _ (List.getElem_mem t.2)
    · change D.allCells[i'].ports.length ≤ 3
      rw [hEq, (D.farACellOf_pve k).1]; exact I.Ma.cell_ord _ (List.getElem_mem k.2)
    · change D.allCells[i'].ports.length ≤ 3
      rw [hEq, (D.farRCellOf_pve k).1]; exact I.Mr.cell_ord _ (List.getElem_mem k.2)
  hole_ports := rfl
  hole_verts := rfl
  hole_edges := rfl

/-- **The host of `D`.** The data `D` give a host whose rendition is `D.toRendition`, with the
vortex cell first. The programs use it with the data of their own pasted map. -/
public theorem exists_letterHost :
    ∃ H : LetterHost S Z Vout Eout sph .crosscap, H.host = D.toRendition ∧ H.hole.1 = 0 :=
  ⟨D.toLetterHost, rfl, rfl⟩

end LetterCrossHostInput.CrossHostMapData

/-- **The host of a crosscap** (Lemma 10.7):
from `LetterCrossHostInput`, there is a projective-plane host rendition with one vortex cell bounded
by the top trace `sph.topList`. -/
public theorem letterCrossHost : LetterCrossHostStatement :=
  fun _ _ _ _ _ _ I => let ⟨D⟩ := I.buildCrossHostMap; ⟨D.toLetterHost⟩

end MinorDecomp
