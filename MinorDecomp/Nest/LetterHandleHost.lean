module

public import MinorDecomp.Nest.Lemma107LetterHandleHost
public import MinorDecomp.Nest.LetterHandleHostCells
import MinorDecomp.Nest.LetterCrossHostCells
import all MinorDecomp.Nest.CycleSplit

/-!
# The host of a handle (Lemma 10.7)

This file proves `letterHandleHost : LetterHandleHostStatement`, constructing the torus host
rendition for a handle band in Lemma 10.7 (`lem:band-step`, and 2056–2061 of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026)).

Using the assembled cell list `D.allCells` and map `D.M` from `LetterHandleHostCells.lean`, we
prove the remaining rendition conditions (edge containment and uniqueness, vertex coverage,
node-in-terminals, and shared-vertex-is-node) and package the result as a
`LetterHost S Z Vout Eout sph .handle`.
-/

namespace MinorDecomp

namespace HandleHost.HandleHostMapData

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {I : LetterHandleHostInput S Z Vout Eout sph} (D : HandleHostMapData I)

private theorem cell_edges : ∀ c ∈ D.allCells, ∀ e ∈ c.edges,
    ∃ h : e < S.graph.m, e ∈ bandHostE S.graph Z Eout (fun _ : Fin 1 => sph) ∧
      (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts := by
  intro c hc e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hV_c := D.cell_verts_V _ (List.getElem_mem hi)
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ |
      ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at he; simp [holeCell] at he
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ sph.cells[t].edges := by rwa [hEq, (D.nearCellOf_pve t).2.2] at he
    obtain ⟨hlt, h1, h2⟩ := sph.cell_edges _ (List.getElem_mem t.2) e he'
    have hv1 : (S.graph.edge ⟨e, hlt⟩).1 ∈ D.allCells[i].verts := by rw [hEq, (D.nearCellOf_pve t).2.1]; exact h1
    have hv2 : (S.graph.edge ⟨e, hlt⟩).2 ∈ D.allCells[i].verts := by rw [hEq, (D.nearCellOf_pve t).2.1]; exact h2
    have heout : e ∉ Eout := by
      rcases sph_cell_src I t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at he'
        exact I.src_Eout _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem k'.2))) e he'
      · rw [hcs] at he'
        exact I.src_Eout _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem k'.2))) e he'
      · rw [hcs] at he'
        exact I.src_Eout _ (List.mem_append_right _ (List.getElem_mem k'.2)) e he'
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
      rcases sph_cell_src I t' with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at het'; exact I.Ma.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
      · rw [hcs] at het'
        exact I.shared_edges _ (List.getElem_mem k.2) _ (List.mem_append_left _ (List.getElem_mem k'.2)) e he' het'
      · rw [hcs] at het'
        exact I.shared_edges _ (List.getElem_mem k.2) _ (List.mem_append_right _ (List.getElem_mem k'.2)) e he' het'
    exact ⟨hlt, ⟨hlt, (hV_c _ hv1).2.1, (hV_c _ hv2).2.1,
      I.src_Eout _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem k.2))) e he',
      fun _ => hncore⟩, hv1, hv2⟩
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ I.MA.cells[k].edges := by rwa [hEq, (D.farRACellOf_pve k).2.2] at he
    obtain ⟨hlt, h1, h2⟩ := I.MA.cell_edges _ (List.getElem_mem k.2) e he'
    have hv1 : (S.graph.edge ⟨e, hlt⟩).1 ∈ D.allCells[i].verts := by rw [hEq, (D.farRACellOf_pve k).2.1]; exact h1
    have hv2 : (S.graph.edge ⟨e, hlt⟩).2 ∈ D.allCells[i].verts := by rw [hEq, (D.farRACellOf_pve k).2.1]; exact h2
    have hncore : e ∉ sph.coreE := by
      rintro ⟨t', _, het'⟩
      rcases sph_cell_src I t' with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at het'
        exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_left _ (List.getElem_mem k.2)) e het' he'
      · rw [hcs] at het'; exact I.MA.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
      · rw [hcs] at het'; exact I.shared_edges_AB _ (List.getElem_mem k.2) _ (List.getElem_mem k'.2) e he' het'
    exact ⟨hlt, ⟨hlt, (hV_c _ hv1).2.1, (hV_c _ hv2).2.1,
      I.src_Eout _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem k.2))) e he',
      fun _ => hncore⟩, hv1, hv2⟩
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ I.MB.cells[k].edges := by rwa [hEq, (D.farRBCellOf_pve k).2.2] at he
    obtain ⟨hlt, h1, h2⟩ := I.MB.cell_edges _ (List.getElem_mem k.2) e he'
    have hv1 : (S.graph.edge ⟨e, hlt⟩).1 ∈ D.allCells[i].verts := by rw [hEq, (D.farRBCellOf_pve k).2.1]; exact h1
    have hv2 : (S.graph.edge ⟨e, hlt⟩).2 ∈ D.allCells[i].verts := by rw [hEq, (D.farRBCellOf_pve k).2.1]; exact h2
    have hncore : e ∉ sph.coreE := by
      rintro ⟨t', _, het'⟩
      rcases sph_cell_src I t' with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
      · rw [hcs] at het'
        exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_right _ (List.getElem_mem k.2)) e het' he'
      · rw [hcs] at het'; exact I.shared_edges_AB _ (List.getElem_mem k'.2) _ (List.getElem_mem k.2) e het' he'
      · rw [hcs] at het'; exact I.MB.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
    exact ⟨hlt, ⟨hlt, (hV_c _ hv1).2.1, (hV_c _ hv2).2.1,
      I.src_Eout _ (List.mem_append_right _ (List.getElem_mem k.2)) e he',
      fun _ => hncore⟩, hv1, hv2⟩

private theorem edge_unique : ∀ e ∈ bandHostE S.graph Z Eout (fun _ : Fin 1 => sph),
    ∃ i : Fin D.allCells.length, e ∈ D.allCells[i].edges ∧
      ∀ i' : Fin D.allCells.length, e ∈ D.allCells[i'].edges → i' = i := by
  intro e ⟨hlt, hz1, hz2, heout, hncore⟩
  have hncore0 : e ∉ sph.coreE := hncore ⟨0, by decide⟩
  have hfrom_sph : ∀ t : Fin sph.cells.length, e ∈ sph.cells[t].edges →
      ∃ c ∈ D.allCells, e ∈ c.edges := fun t het => by
    have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA :=
      (sph.two_sides (BandSphere.top n) (sph.refs t).faceA).resolve_left fun hin =>
        hncore0 ⟨t, hin, het⟩
    refine ⟨D.nearCellOf t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨t, (D.mem_nearIdx t).mpr hout, rfl⟩)))), ?_⟩
    rw [(D.nearCellOf_pve t).2.2]; exact het
  have hexists : ∃ c ∈ D.allCells, e ∈ c.edges := by
    rcases I.cover_E e hlt hz1 hz2 heout with ⟨c, hc, hec⟩ | ⟨c, hc, hec⟩ | ⟨c, hc, hec⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : IsKeptA I ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := keptA_mem_sph I hkept
        exact hfrom_sph t (ht_eq.symm ▸ hec)
      · refine ⟨D.farACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farAIdx _).mpr hkept, rfl⟩)))), ?_⟩
        rw [(D.farACellOf_pve ⟨k, hk⟩).2.2]; exact hec
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : IsKeptRA I ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := keptRA_mem_sph I hkept
        exact hfrom_sph t (ht_eq.symm ▸ hec)
      · refine ⟨D.farRACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_right _
            (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRAIdx _).mpr hkept, rfl⟩))), ?_⟩
        rw [(D.farRACellOf_pve ⟨k, hk⟩).2.2]; exact hec
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : IsKeptRB I ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := keptRB_mem_sph I hkept
        exact hfrom_sph t (ht_eq.symm ▸ hec)
      · refine ⟨D.farRBCellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRBIdx _).mpr hkept, rfl⟩)), ?_⟩
        rw [(D.farRBCellOf_pve ⟨k, hk⟩).2.2]; exact hec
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
    exact (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr
      ((NodeMap.splitSide_isNode_iff sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) v).mpr
        ⟨z, Or.inl hout, hlz⟩))))
  have hfrom_sph_cell : ∀ t : Fin sph.cells.length, v ∈ sph.cells[t].verts →
      ∃ c ∈ D.allCells, v ∈ c.verts := fun t hvt => by
    have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA :=
      (sph.two_sides (BandSphere.top n) (sph.refs t).faceA).resolve_left fun hin =>
        hncore (Or.inr ⟨t, hin, hvt⟩)
    exact ⟨D.nearCellOf t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨t, (D.mem_nearIdx t).mpr hout, rfl⟩)))),
      by rw [(D.nearCellOf_pve t).2.1]; exact hvt⟩
  rcases I.cover_V v hlt hz hvout with (hMa | ⟨c, hc, hvc⟩) | (hMA | ⟨c, hc, hvc⟩) | (hMB | ⟨c, hc, hvc⟩)
  · rcases (farA I).node_cover hMa with hfar | hW1 | hW2 | hW3 | hW4
    · exact Or.inl ((D.isNode_iff v).mpr (Or.inl hfar))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inl hW1)))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hW2)))))))))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hW3)))))))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inr (Or.inr (Or.inl hW4)))))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkept : IsKeptA I ⟨k, hk⟩
    · obtain ⟨t, ht_eq⟩ := keptA_mem_sph I hkept
      exact Or.inr (hfrom_sph_cell t (ht_eq.symm ▸ hvc))
    · exact Or.inr ⟨D.farACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farAIdx _).mpr hkept, rfl⟩)))),
        by rw [(D.farACellOf_pve ⟨k, hk⟩).2.1]; exact hvc⟩
  · rcases (farRA I).node_cover hMA with hfar | hSA2 | hSA1
    · exact Or.inl ((D.isNode_iff v).mpr (Or.inr (Or.inl hfar)))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hSA2)))))))))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inr (Or.inr (Or.inr (Or.inl hSA1))))))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkept : IsKeptRA I ⟨k, hk⟩
    · obtain ⟨t, ht_eq⟩ := keptRA_mem_sph I hkept
      exact Or.inr (hfrom_sph_cell t (ht_eq.symm ▸ hvc))
    · exact Or.inr ⟨D.farRACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRAIdx _).mpr hkept, rfl⟩))),
        by rw [(D.farRACellOf_pve ⟨k, hk⟩).2.1]; exact hvc⟩
  · rcases (farRB I).node_cover hMB with hfar | hSB2 | hSB1
    · exact Or.inl ((D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inl hfar))))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hSB2))))))))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inr (Or.inl hSB1))))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkept : IsKeptRB I ⟨k, hk⟩
    · obtain ⟨t, ht_eq⟩ := keptRB_mem_sph I hkept
      exact Or.inr (hfrom_sph_cell t (ht_eq.symm ▸ hvc))
    · exact Or.inr ⟨D.farRBCellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRBIdx _).mpr hkept, rfl⟩)),
        by rw [(D.farRBCellOf_pve ⟨k, hk⟩).2.1]; exact hvc⟩

private theorem node_in_ports : ∀ c ∈ D.allCells, ∀ v ∈ c.verts, D.M.IsNode v → v ∈ c.ports := by
  intro c hc v hvc hvnode
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hMa_of_MA : I.Ma.HasVert v → I.MA.M.IsNode v → I.Ma.M.IsNode v := fun h1 h2 =>
    isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksA I
      (by simpa [XbA, YbA, List.append_assoc] using I.shared_A v h1 (Or.inl h2)))
  have hMa_of_MB : I.Ma.HasVert v → I.MB.M.IsNode v → I.Ma.M.IsNode v := fun h1 h2 =>
    isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksB I
      (by simpa [XbB, YbB, List.append_assoc] using I.shared_B v h1 (Or.inl h2)))
  have hMA_of_Ma : I.Ma.M.IsNode v → I.MA.HasVert v → I.MA.M.IsNode v := fun h1 h2 =>
    isNode_MA_of_mem_ΩA I (mem_ΩA_of_banksA I
      (by simpa [XbA, YbA, List.append_assoc] using I.shared_A v (Or.inl h1) h2))
  have hMB_of_Ma : I.Ma.M.IsNode v → I.MB.HasVert v → I.MB.M.IsNode v := fun h1 h2 =>
    isNode_MB_of_mem_ΩB I (mem_ΩB_of_banksB I
      (by simpa [XbB, YbB, List.append_assoc] using I.shared_B v (Or.inl h1) h2))
  have hsrc_of_near : (nearMap I).IsNode v →
      I.Ma.M.IsNode v ∨ I.MA.M.IsNode v ∨ I.MB.M.IsNode v := fun hN => by
    rcases sph_isNode_imp I (nearMap_isNode_imp I hN) with h | h | h | h | h | h | h | h
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp h; exact Or.inl ⟨z, hl⟩
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.SB1.hM I.SB1.hχ I.SB1.isCycle v).mp h; exact Or.inr (Or.inr ⟨z, hl⟩)
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W4.hM I.W4.hχ I.W4.isCycle v).mp h; exact Or.inl ⟨z, hl⟩
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.SA1.hM I.SA1.hχ I.SA1.isCycle v).mp h; exact Or.inr (Or.inl ⟨z, hl⟩)
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W3.hM I.W3.hχ I.W3.isCycle v).mp h; exact Or.inl ⟨z, hl⟩
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.SB2.hM I.SB2.hχ I.SB2.isCycle v).mp h; exact Or.inr (Or.inr ⟨z, hl⟩)
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp h; exact Or.inl ⟨z, hl⟩
    · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.SA2.hM I.SA2.hχ I.SA2.isCycle v).mp h; exact Or.inr (Or.inl ⟨z, hl⟩)
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, _⟩ |
      ⟨k, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at hvc ⊢; exact hvc
  · rw [Fin.getElem_fin] at hEq
    rw [hEq, (D.nearCellOf_pve t).2.1] at hvc; rw [hEq, (D.nearCellOf_pve t).1]
    rcases (D.isNode_iff v).mp hvnode with hA | hRA | hRB | hN
    · rcases sph_cell_src I t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at hvc ⊢; exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvc ((farA I).farMap_isNode_imp hA)
      · rw [hcs] at hvc ⊢
        exact I.MA.cell_np _ (List.getElem_mem k'.2) v hvc
          (hMA_of_Ma ((farA I).farMap_isNode_imp hA) (Or.inr ⟨_, List.getElem_mem k'.2, hvc⟩))
      · rw [hcs] at hvc ⊢
        exact I.MB.cell_np _ (List.getElem_mem k'.2) v hvc
          (hMB_of_Ma ((farA I).farMap_isNode_imp hA) (Or.inr ⟨_, List.getElem_mem k'.2, hvc⟩))
    · rcases sph_cell_src I t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at hvc ⊢
        exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvc
          (hMa_of_MA (Or.inr ⟨_, List.getElem_mem k'.2, hvc⟩) ((farRA I).farMap_isNode_imp hRA))
      · rw [hcs] at hvc ⊢; exact I.MA.cell_np _ (List.getElem_mem k'.2) v hvc ((farRA I).farMap_isNode_imp hRA)
      · rw [hcs] at hvc ⊢
        exact absurd (Or.inr ⟨_, List.getElem_mem k'.2, hvc⟩)
          (I.shared_AB v (Or.inl ((farRA I).farMap_isNode_imp hRA)))
    · rcases sph_cell_src I t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at hvc ⊢
        exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvc
          (hMa_of_MB (Or.inr ⟨_, List.getElem_mem k'.2, hvc⟩) ((farRB I).farMap_isNode_imp hRB))
      · rw [hcs] at hvc ⊢
        exact absurd (Or.inl ((farRB I).farMap_isNode_imp hRB))
          (I.shared_AB v (Or.inr ⟨_, List.getElem_mem k'.2, hvc⟩))
      · rw [hcs] at hvc ⊢; exact I.MB.cell_np _ (List.getElem_mem k'.2) v hvc ((farRB I).farMap_isNode_imp hRB)
    · exact sph.cell_np _ (List.getElem_mem t.2) v hvc (nearMap_isNode_imp I hN)
  · rw [Fin.getElem_fin] at hEq
    rw [hEq, (D.farACellOf_pve k).2.1] at hvc; rw [hEq, (D.farACellOf_pve k).1]
    have hMa : I.Ma.M.IsNode v := by
      rcases (D.isNode_iff v).mp hvnode with hA | hRA | hRB | hN
      · exact (farA I).farMap_isNode_imp hA
      · exact hMa_of_MA (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩) ((farRA I).farMap_isNode_imp hRA)
      · exact hMa_of_MB (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩) ((farRB I).farMap_isNode_imp hRB)
      · rcases hsrc_of_near hN with h | h | h
        · exact h
        · exact hMa_of_MA (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩) h
        · exact hMa_of_MB (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩) h
    exact I.Ma.cell_np _ (List.getElem_mem k.2) v hvc hMa
  · rw [Fin.getElem_fin] at hEq
    rw [hEq, (D.farRACellOf_pve k).2.1] at hvc; rw [hEq, (D.farRACellOf_pve k).1]
    have hMA : I.MA.M.IsNode v := by
      rcases (D.isNode_iff v).mp hvnode with hA | hRA | hRB | hN
      · exact hMA_of_Ma ((farA I).farMap_isNode_imp hA) (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩)
      · exact (farRA I).farMap_isNode_imp hRA
      · exact absurd (Or.inl ((farRB I).farMap_isNode_imp hRB))
          (I.shared_AB v (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩))
      · rcases hsrc_of_near hN with h | h | h
        · exact hMA_of_Ma h (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩)
        · exact h
        · exact absurd (Or.inl h) (I.shared_AB v (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩))
    exact I.MA.cell_np _ (List.getElem_mem k.2) v hvc hMA
  · rw [Fin.getElem_fin] at hEq
    rw [hEq, (D.farRBCellOf_pve k).2.1] at hvc; rw [hEq, (D.farRBCellOf_pve k).1]
    have hMB : I.MB.M.IsNode v := by
      rcases (D.isNode_iff v).mp hvnode with hA | hRA | hRB | hN
      · exact hMB_of_Ma ((farA I).farMap_isNode_imp hA) (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩)
      · exact absurd (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩)
          (I.shared_AB v (Or.inl ((farRA I).farMap_isNode_imp hRA)))
      · exact (farRB I).farMap_isNode_imp hRB
      · rcases hsrc_of_near hN with h | h | h
        · exact hMB_of_Ma h (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩)
        · exact absurd (Or.inr ⟨_, List.getElem_mem k.2, hvc⟩) (I.shared_AB v (Or.inl h))
        · exact h
    exact I.MB.cell_np _ (List.getElem_mem k.2) v hvc hMB

/-! ## Shared vertex of two distinct cells is a node -/

private theorem from_farA_cell {v : ℕ} (k : Fin I.Ma.cells.length) (hk : ¬ IsKeptA I k)
    (hv : v ∈ I.Ma.cells[k].verts) (hMa : I.Ma.M.IsNode v) : D.M.IsNode v :=
  (D.isNode_iff v).mpr (Or.inl (farA_isNode_of_port I hk (I.Ma.cell_np _ (List.getElem_mem k.2) v hv hMa)))

private theorem from_farRA_cell {v : ℕ} (k : Fin I.MA.cells.length) (hk : ¬ IsKeptRA I k)
    (hv : v ∈ I.MA.cells[k].verts) (hMA : I.MA.M.IsNode v) : D.M.IsNode v :=
  (D.isNode_iff v).mpr (Or.inr (Or.inl (farRA_isNode_of_port I hk (I.MA.cell_np _ (List.getElem_mem k.2) v hv hMA))))

private theorem from_farRB_cell {v : ℕ} (k : Fin I.MB.cells.length) (hk : ¬ IsKeptRB I k)
    (hv : v ∈ I.MB.cells[k].verts) (hMB : I.MB.M.IsNode v) : D.M.IsNode v :=
  (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inl (farRB_isNode_of_port I hk (I.MB.cell_np _ (List.getElem_mem k.2) v hv hMB)))))

private theorem shared_Ma_of_A {v : ℕ} (h1 : I.Ma.HasVert v) (h2 : I.MA.HasVert v) : I.Ma.M.IsNode v :=
  isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksA I (by simpa [XbA, YbA, List.append_assoc] using I.shared_A v h1 h2))

private theorem shared_Ma_of_B {v : ℕ} (h1 : I.Ma.HasVert v) (h2 : I.MB.HasVert v) : I.Ma.M.IsNode v :=
  isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksB I (by simpa [XbB, YbB, List.append_assoc] using I.shared_B v h1 h2))

private theorem shared_MA_of_A {v : ℕ} (h1 : I.Ma.HasVert v) (h2 : I.MA.HasVert v) : I.MA.M.IsNode v :=
  isNode_MA_of_mem_ΩA I (mem_ΩA_of_banksA I (by simpa [XbA, YbA, List.append_assoc] using I.shared_A v h1 h2))

private theorem shared_MB_of_B {v : ℕ} (h1 : I.Ma.HasVert v) (h2 : I.MB.HasVert v) : I.MB.M.IsNode v :=
  isNode_MB_of_mem_ΩB I (mem_ΩB_of_banksB I (by simpa [XbB, YbB, List.append_assoc] using I.shared_B v h1 h2))

private theorem cell_shared_near_left (ti : Fin sph.cells.length) (pi : Fin D.nearIdx.length)
    (hpi : D.nearIdx[pi] = ti) (hti : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs ti).faceA)
    {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1) (hi1 : i.1 = 1 + pi.1)
    {v : ℕ} (hvi : v ∈ sph.cells[ti].verts) (hvj : v ∈ D.allCells[j].verts) : D.M.IsNode v := by
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, pj, hpj, hj1, hjEq, _⟩ |
      ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩ | ⟨kj, _, _, _, hjEq, hkj⟩
  · rw [hjEq] at hvj; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr (mem_topList_isNode_nearMap I hvj))))
  · rw [hjEq, (D.nearCellOf_pve tj).2.1] at hvj
    have htne : ti ≠ tj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.nearIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    have hport := sph.cell_np _ (List.getElem_mem ti.2) v hvi (sph.cell_sh ti tj htne v hvi hvj)
    obtain ⟨z, hz, hlz⟩ := (sph.refs ti).port_in_faceA v hport
    exact (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr
      ((NodeMap.splitSide_isNode_iff sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) v).mpr
        ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hti), hlz⟩))))
  · rw [hjEq, (D.farACellOf_pve kj).2.1] at hvj
    rcases sph_cell_src I ti with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hvi
      exact D.from_farA_cell kj hkj hvj (I.Ma.cell_sh k' kj (fun h => hkj (h ▸ hk')) v hvi hvj)
    · rw [hcs] at hvi
      exact D.from_farA_cell kj hkj hvj
        (shared_Ma_of_A (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvi⟩))
    · rw [hcs] at hvi
      exact D.from_farA_cell kj hkj hvj
        (shared_Ma_of_B (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvi⟩))
  · rw [hjEq, (D.farRACellOf_pve kj).2.1] at hvj
    rcases sph_cell_src I ti with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hvi
      exact D.from_farRA_cell kj hkj hvj
        (shared_MA_of_A (Or.inr ⟨_, List.getElem_mem k'.2, hvi⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩))
    · rw [hcs] at hvi
      exact D.from_farRA_cell kj hkj hvj (I.MA.cell_sh k' kj (fun h => hkj (h ▸ hk')) v hvi hvj)
    · rw [hcs] at hvi
      exact absurd (Or.inr ⟨_, List.getElem_mem k'.2, hvi⟩)
        (I.shared_AB v (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩))
  · rw [hjEq, (D.farRBCellOf_pve kj).2.1] at hvj
    rcases sph_cell_src I ti with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
    · rw [hcs] at hvi
      exact D.from_farRB_cell kj hkj hvj
        (shared_MB_of_B (Or.inr ⟨_, List.getElem_mem k'.2, hvi⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩))
    · rw [hcs] at hvi
      exact absurd (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩)
        (I.shared_AB v (Or.inr ⟨_, List.getElem_mem k'.2, hvi⟩))
    · rw [hcs] at hvi
      exact D.from_farRB_cell kj hkj hvj (I.MB.cell_sh k' kj (fun h => hkj (h ▸ hk')) v hvi hvj)

private theorem cell_shared_farA_left (ki : Fin I.Ma.cells.length) (pi : Fin D.farAIdx.length)
    (hpi : D.farAIdx[pi] = ki) (hki : ¬ IsKeptA I ki) {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + pi.1) {v : ℕ}
    (hvi : v ∈ I.Ma.cells[ki].verts) (hvj : v ∈ D.allCells[j].verts) : D.M.IsNode v := by
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, _⟩ |
      ⟨kj, pj, hpj, hj1, hjEq, _⟩ | ⟨kj, _, _, _, hjEq, _⟩ | ⟨kj, _, _, _, hjEq, _⟩
  · rw [hjEq] at hvj; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr (mem_topList_isNode_nearMap I hvj))))
  · rw [hjEq, (D.nearCellOf_pve tj).2.1] at hvj
    rcases sph_cell_src I tj with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hvj
      exact D.from_farA_cell ki hki hvi (I.Ma.cell_sh ki k' (fun h => hki (h.symm ▸ hk')) v hvi hvj)
    · rw [hcs] at hvj
      exact D.from_farA_cell ki hki hvi
        (shared_Ma_of_A (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvj⟩))
    · rw [hcs] at hvj
      exact D.from_farA_cell ki hki hvi
        (shared_Ma_of_B (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvj⟩))
  · rw [hjEq, (D.farACellOf_pve kj).2.1] at hvj
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farAIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact D.from_farA_cell ki hki hvi (I.Ma.cell_sh ki kj hkne v hvi hvj)
  · rw [hjEq, (D.farRACellOf_pve kj).2.1] at hvj
    exact D.from_farA_cell ki hki hvi
      (shared_Ma_of_A (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩))
  · rw [hjEq, (D.farRBCellOf_pve kj).2.1] at hvj
    exact D.from_farA_cell ki hki hvi
      (shared_Ma_of_B (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩))

private theorem cell_shared_farRA_left (ki : Fin I.MA.cells.length) (pi : Fin D.farRAIdx.length)
    (hpi : D.farRAIdx[pi] = ki) (hki : ¬ IsKeptRA I ki) {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + D.farAIdx.length + pi.1) {v : ℕ}
    (hvi : v ∈ I.MA.cells[ki].verts) (hvj : v ∈ D.allCells[j].verts) : D.M.IsNode v := by
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, _⟩ |
      ⟨kj, _, _, _, hjEq, _⟩ | ⟨kj, pj, hpj, hj1, hjEq, _⟩ | ⟨kj, _, _, _, hjEq, _⟩
  · rw [hjEq] at hvj; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr (mem_topList_isNode_nearMap I hvj))))
  · rw [hjEq, (D.nearCellOf_pve tj).2.1] at hvj
    rcases sph_cell_src I tj with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
    · rw [hcs] at hvj
      exact D.from_farRA_cell ki hki hvi
        (shared_MA_of_A (Or.inr ⟨_, List.getElem_mem k'.2, hvj⟩) (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩))
    · rw [hcs] at hvj
      exact D.from_farRA_cell ki hki hvi (I.MA.cell_sh ki k' (fun h => hki (h.symm ▸ hk')) v hvi hvj)
    · rw [hcs] at hvj
      exact absurd (Or.inr ⟨_, List.getElem_mem k'.2, hvj⟩)
        (I.shared_AB v (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩))
  · rw [hjEq, (D.farACellOf_pve kj).2.1] at hvj
    exact D.from_farRA_cell ki hki hvi
      (shared_MA_of_A (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩) (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩))
  · rw [hjEq, (D.farRACellOf_pve kj).2.1] at hvj
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farRAIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact D.from_farRA_cell ki hki hvi (I.MA.cell_sh ki kj hkne v hvi hvj)
  · rw [hjEq, (D.farRBCellOf_pve kj).2.1] at hvj
    exact absurd (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩)
      (I.shared_AB v (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩))

private theorem cell_shared_farRB_left (ki : Fin I.MB.cells.length) (pi : Fin D.farRBIdx.length)
    (hpi : D.farRBIdx[pi] = ki) (hki : ¬ IsKeptRB I ki) {i j : Fin D.allCells.length} (hne : i.1 ≠ j.1)
    (hi1 : i.1 = 1 + D.nearIdx.length + D.farAIdx.length + D.farRAIdx.length + pi.1) {v : ℕ}
    (hvi : v ∈ I.MB.cells[ki].verts) (hvj : v ∈ D.allCells[j].verts) : D.M.IsNode v := by
  rcases D.idx_classify j with ⟨_, hjEq⟩ | ⟨tj, _, _, _, hjEq, _⟩ |
      ⟨kj, _, _, _, hjEq, _⟩ | ⟨kj, _, _, _, hjEq, _⟩ | ⟨kj, pj, hpj, hj1, hjEq, _⟩
  · rw [hjEq] at hvj; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr (mem_topList_isNode_nearMap I hvj))))
  · rw [hjEq, (D.nearCellOf_pve tj).2.1] at hvj
    rcases sph_cell_src I tj with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
    · rw [hcs] at hvj
      exact D.from_farRB_cell ki hki hvi
        (shared_MB_of_B (Or.inr ⟨_, List.getElem_mem k'.2, hvj⟩) (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩))
    · rw [hcs] at hvj
      exact absurd (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩)
        (I.shared_AB v (Or.inr ⟨_, List.getElem_mem k'.2, hvj⟩))
    · rw [hcs] at hvj
      exact D.from_farRB_cell ki hki hvi (I.MB.cell_sh ki k' (fun h => hki (h.symm ▸ hk')) v hvi hvj)
  · rw [hjEq, (D.farACellOf_pve kj).2.1] at hvj
    exact D.from_farRB_cell ki hki hvi
      (shared_MB_of_B (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩) (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩))
  · rw [hjEq, (D.farRACellOf_pve kj).2.1] at hvj
    exact absurd (Or.inr ⟨_, List.getElem_mem ki.2, hvi⟩)
      (I.shared_AB v (Or.inr ⟨_, List.getElem_mem kj.2, hvj⟩))
  · rw [hjEq, (D.farRBCellOf_pve kj).2.1] at hvj
    have hkne : ki ≠ kj := fun h => hne (by
      have hp : pi.1 = pj.1 := (List.Nodup.getElem_inj_iff D.farRBIdx_nd).mp (hpi.trans (h.trans hpj.symm))
      wr_omega)
    exact D.from_farRB_cell ki hki hvi (I.MB.cell_sh ki kj hkne v hvi hvj)

private theorem cell_shared (i j : Fin D.allCells.length) (hij : i ≠ j) {v : ℕ}
    (hvi : v ∈ D.allCells[i].verts) (hvj : v ∈ D.allCells[j].verts) : D.M.IsNode v := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases D.idx_classify i with ⟨_, hiEq⟩ | ⟨ti, pi, hpi, hi1, hiEq, hti⟩ |
      ⟨ki, pi, hpi, hi1, hiEq, hki⟩ | ⟨ki, pi, hpi, hi1, hiEq, hki⟩ | ⟨ki, pi, hpi, hi1, hiEq, hki⟩
  · rw [hiEq] at hvi; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr (mem_topList_isNode_nearMap I hvi))))
  · rw [hiEq, (D.nearCellOf_pve ti).2.1] at hvi
    exact D.cell_shared_near_left ti pi hpi hti hne hi1 hvi hvj
  · rw [hiEq, (D.farACellOf_pve ki).2.1] at hvi
    exact D.cell_shared_farA_left ki pi hpi hki hne hi1 hvi hvj
  · rw [hiEq, (D.farRACellOf_pve ki).2.1] at hvi
    exact D.cell_shared_farRA_left ki pi hpi hki hne hi1 hvi hvj
  · rw [hiEq, (D.farRBCellOf_pve ki).2.1] at hvi
    exact D.cell_shared_farRB_left ki pi hpi hki hne hi1 hvi hvj

private noncomputable def toLetterHost (D : HandleHostMapData I) :
    LetterHost S Z Vout Eout sph .handle where
  host := D.toRendition
  hole := ⟨0, by simp [toRendition, allCells]⟩
  host_rend :=
    ⟨D.valid, D.nodes_V, ⟨D.outer.2, D.outer_app⟩, D.cell_valid, D.cell_ne_outer,
      D.cell_faces, D.cell_edges, D.edge_unique, D.vert_cover, D.node_in_ports,
      fun i j hij v hvi hvj => D.cell_shared i j hij hvi hvj⟩
  host_euler := D.euler
  host_orient := ⟨fun _ => rfl, fun _ => D.orient⟩
  host_ordinary := fun i hi => by
    let i' : Fin D.allCells.length := i
    have hi0 : i'.1 ≠ 0 := fun h => hi (Fin.ext h)
    rcases D.idx_classify i' with ⟨h0, _⟩ | ⟨t, _, _, _, hEq, _⟩ |
        ⟨k, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩
    · exact absurd h0 hi0
    · change D.allCells[i'].ports.length ≤ 3
      rw [hEq, (D.nearCellOf_pve t).1]; exact sph.cell_ord _ (List.getElem_mem t.2)
    · change D.allCells[i'].ports.length ≤ 3
      rw [hEq, (D.farACellOf_pve k).1]; exact I.Ma.cell_ord _ (List.getElem_mem k.2)
    · change D.allCells[i'].ports.length ≤ 3
      rw [hEq, (D.farRACellOf_pve k).1]; exact I.MA.cell_ord _ (List.getElem_mem k.2)
    · change D.allCells[i'].ports.length ≤ 3
      rw [hEq, (D.farRBCellOf_pve k).1]; exact I.MB.cell_ord _ (List.getElem_mem k.2)
  hole_ports := rfl
  hole_verts := rfl
  hole_edges := rfl

/-- **The host of `D`.** The data `D` give a host whose rendition is `D.toRendition`, with the
vortex cell first. The programs use it with the data of their own pasted map. -/
public theorem exists_letterHost :
    ∃ H : LetterHost S Z Vout Eout sph .handle, H.host = D.toRendition ∧ H.hole.1 = 0 :=
  ⟨D.toLetterHost, rfl, rfl⟩

end HandleHost.HandleHostMapData

/-- **The host of a handle** (Lemma 10.7):
from `LetterHandleHostInput`, there is a torus host rendition with one vortex cell bounded by the
top trace `sph.topList`. -/
public theorem letterHandleHost : LetterHandleHostStatement :=
  fun _ _ _ _ _ _ I => let ⟨D⟩ := HandleHost.buildHandleHostMap I; ⟨D.toLetterHost⟩

end MinorDecomp
