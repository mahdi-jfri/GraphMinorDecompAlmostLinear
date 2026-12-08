module

public import MinorDecomp.Nest.Lemma107LetterHandleHost
public import MinorDecomp.Nest.LetterHandleHostCells
import MinorDecomp.Nest.LetterCrossHostCells
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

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
  have hmk : ∀ {c₀ : Cell} {hEq : D.allCells[i] = c₀}
      (he' : e ∈ c₀.edges)
      (hce : ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ c₀.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c₀.verts)
      (heout : e ∉ Eout) (hncore : e ∉ sph.coreE),
      ∃ h : e < S.graph.m, e ∈ bandHostE S.graph Z Eout (fun _ : Fin 1 => sph) ∧
        (S.graph.edge ⟨e, h⟩).1 ∈ D.allCells[i].verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ D.allCells[i].verts := by
    intro c₀ hEq _ ⟨hlt, h1, h2⟩ heout hncore
    have hv1 : (S.graph.edge ⟨e, hlt⟩).1 ∈ D.allCells[i].verts := hEq ▸ h1
    have hv2 : (S.graph.edge ⟨e, hlt⟩).2 ∈ D.allCells[i].verts := hEq ▸ h2
    exact ⟨hlt, ⟨hlt, (hV_c _ hv1).2.1, (hV_c _ hv2).2.1, heout, fun _ => hncore⟩, hv1, hv2⟩
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ |
      ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at he; simp [holeCell] at he
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ sph.cells[t].edges := by rwa [hEq, (D.nearCellOf_pve t).2.2] at he
    have heout : e ∉ Eout := by
      rcases sph_cell_src I t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ <;> rw [hcs] at he'
      · exact I.src_Eout _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem k'.2))) e he'
      · exact I.src_Eout _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem k'.2))) e he'
      · exact I.src_Eout _ (List.mem_append_right _ (List.getElem_mem k'.2)) e he'
    have hncore : e ∉ sph.coreE := fun ⟨t', ht', het'⟩ =>
      sph.cell_edisj t' t (fun h => sph.not_both (BandSphere.top n) (h ▸ ht') ht) e het' he'
    exact hmk (hEq := hEq) (by rw [(D.nearCellOf_pve t).2.2]; exact he')
      (by rw [(D.nearCellOf_pve t).2.1]; exact sph.cell_edges _ (List.getElem_mem t.2) e he') heout hncore
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ I.Ma.cells[k].edges := by rwa [hEq, (D.farACellOf_pve k).2.2] at he
    have hncore : e ∉ sph.coreE := fun ⟨t', _, het'⟩ => by
      rcases sph_cell_src I t' with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ <;> rw [hcs] at het'
      · exact I.Ma.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
      · exact I.shared_edges _ (List.getElem_mem k.2) _ (List.mem_append_left _ (List.getElem_mem k'.2)) e he' het'
      · exact I.shared_edges _ (List.getElem_mem k.2) _ (List.mem_append_right _ (List.getElem_mem k'.2)) e he' het'
    exact hmk (hEq := hEq) (by rw [(D.farACellOf_pve k).2.2]; exact he')
      (by rw [(D.farACellOf_pve k).2.1]; exact I.Ma.cell_edges _ (List.getElem_mem k.2) e he')
      (I.src_Eout _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem k.2))) e he') hncore
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ I.MA.cells[k].edges := by rwa [hEq, (D.farRACellOf_pve k).2.2] at he
    have hncore : e ∉ sph.coreE := fun ⟨t', _, het'⟩ => by
      rcases sph_cell_src I t' with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ <;> rw [hcs] at het'
      · exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_left _ (List.getElem_mem k.2)) e het' he'
      · exact I.MA.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
      · exact I.shared_edges_AB _ (List.getElem_mem k.2) _ (List.getElem_mem k'.2) e he' het'
    exact hmk (hEq := hEq) (by rw [(D.farRACellOf_pve k).2.2]; exact he')
      (by rw [(D.farRACellOf_pve k).2.1]; exact I.MA.cell_edges _ (List.getElem_mem k.2) e he')
      (I.src_Eout _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem k.2))) e he') hncore
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ I.MB.cells[k].edges := by rwa [hEq, (D.farRBCellOf_pve k).2.2] at he
    have hncore : e ∉ sph.coreE := fun ⟨t', _, het'⟩ => by
      rcases sph_cell_src I t' with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ <;> rw [hcs] at het'
      · exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.mem_append_right _ (List.getElem_mem k.2)) e het' he'
      · exact I.shared_edges_AB _ (List.getElem_mem k'.2) _ (List.getElem_mem k.2) e het' he'
      · exact I.MB.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
    exact hmk (hEq := hEq) (by rw [(D.farRBCellOf_pve k).2.2]; exact he')
      (by rw [(D.farRBCellOf_pve k).2.1]; exact I.MB.cell_edges _ (List.getElem_mem k.2) e he')
      (I.src_Eout _ (List.mem_append_right _ (List.getElem_mem k.2)) e he') hncore

private theorem edge_unique : ∀ e ∈ bandHostE S.graph Z Eout (fun _ : Fin 1 => sph),
    ∃ i : Fin D.allCells.length, e ∈ D.allCells[i].edges ∧
      ∀ i' : Fin D.allCells.length, e ∈ D.allCells[i'].edges → i' = i := by
  intro e ⟨hlt, hz1, hz2, heout, hncore⟩
  have hncore0 : e ∉ sph.coreE := hncore ⟨0, by decide⟩
  have hfrom_sph : ∀ t : Fin sph.cells.length, e ∈ sph.cells[t].edges →
      ∃ c ∈ D.allCells, e ∈ c.edges := fun t het => by
    have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA :=
      (sph.two_sides (BandSphere.top n) (sph.refs t).faceA).resolve_left fun hin => hncore0 ⟨t, hin, het⟩
    exact ⟨D.nearCellOf t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨t, (D.mem_nearIdx t).mpr hout, rfl⟩)))),
      by rw [(D.nearCellOf_pve t).2.2]; exact het⟩
  have hexists : ∃ c ∈ D.allCells, e ∈ c.edges := by
    rcases I.cover_E e hlt hz1 hz2 heout with ⟨c, hc, hec⟩ | ⟨c, hc, hec⟩ | ⟨c, hc, hec⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : IsKeptA I ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := keptA_mem_sph I hkept; exact hfrom_sph t (ht_eq.symm ▸ hec)
      · exact ⟨D.farACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farAIdx _).mpr hkept, rfl⟩)))),
          by rw [(D.farACellOf_pve ⟨k, hk⟩).2.2]; exact hec⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : IsKeptRA I ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := keptRA_mem_sph I hkept; exact hfrom_sph t (ht_eq.symm ▸ hec)
      · exact ⟨D.farRACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRAIdx _).mpr hkept, rfl⟩))),
          by rw [(D.farRACellOf_pve ⟨k, hk⟩).2.2]; exact hec⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : IsKeptRB I ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := keptRB_mem_sph I hkept; exact hfrom_sph t (ht_eq.symm ▸ hec)
      · exact ⟨D.farRBCellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRBIdx _).mpr hkept, rfl⟩)),
          by rw [(D.farRBCellOf_pve ⟨k, hk⟩).2.2]; exact hec⟩
  obtain ⟨c, hc, hec⟩ := hexists
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  exact ⟨⟨i, hi⟩, hec, fun i' hi' => by by_contra hne; exact D.cell_edisj i' ⟨i, hi⟩ hne hi' hec⟩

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
      (sph.two_sides (BandSphere.top n) (sph.refs t).faceA).resolve_left fun hin => hncore (Or.inr ⟨t, hin, hvt⟩)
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
    · obtain ⟨t, ht_eq⟩ := keptA_mem_sph I hkept; exact Or.inr (hfrom_sph_cell t (ht_eq.symm ▸ hvc))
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
    · obtain ⟨t, ht_eq⟩ := keptRA_mem_sph I hkept; exact Or.inr (hfrom_sph_cell t (ht_eq.symm ▸ hvc))
    · exact Or.inr ⟨D.farRACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRAIdx _).mpr hkept, rfl⟩))),
        by rw [(D.farRACellOf_pve ⟨k, hk⟩).2.1]; exact hvc⟩
  · rcases (farRB I).node_cover hMB with hfar | hSB2 | hSB1
    · exact Or.inl ((D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inl hfar))))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hSB2))))))))
    · exact Or.inl (hfrom_sph_node (sph_isNode_of_piece I (Or.inr (Or.inl hSB1))))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkept : IsKeptRB I ⟨k, hk⟩
    · obtain ⟨t, ht_eq⟩ := keptRB_mem_sph I hkept; exact Or.inr (hfrom_sph_cell t (ht_eq.symm ▸ hvc))
    · exact Or.inr ⟨D.farRBCellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRBIdx _).mpr hkept, rfl⟩)),
        by rw [(D.farRBCellOf_pve ⟨k, hk⟩).2.1]; exact hvc⟩

private theorem shared_Ma_of_A {v : ℕ} (h1 : I.Ma.HasVert v) (h2 : I.MA.HasVert v) : I.Ma.M.IsNode v :=
  isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksA I (by simpa [XbA, YbA, List.append_assoc] using I.shared_A v h1 h2))

private theorem shared_Ma_of_B {v : ℕ} (h1 : I.Ma.HasVert v) (h2 : I.MB.HasVert v) : I.Ma.M.IsNode v :=
  isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksB I (by simpa [XbB, YbB, List.append_assoc] using I.shared_B v h1 h2))

private theorem shared_MA_of_A {v : ℕ} (h1 : I.Ma.HasVert v) (h2 : I.MA.HasVert v) : I.MA.M.IsNode v :=
  isNode_MA_of_mem_ΩA I (mem_ΩA_of_banksA I (by simpa [XbA, YbA, List.append_assoc] using I.shared_A v h1 h2))

private theorem shared_MB_of_B {v : ℕ} (h1 : I.Ma.HasVert v) (h2 : I.MB.HasVert v) : I.MB.M.IsNode v :=
  isNode_MB_of_mem_ΩB I (mem_ΩB_of_banksB I (by simpa [XbB, YbB, List.append_assoc] using I.shared_B v h1 h2))

private theorem node_in_ports : ∀ c ∈ D.allCells, ∀ v ∈ c.verts, D.M.IsNode v → v ∈ c.ports := by
  intro c hc v hvc hvnode
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hch : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω),
      ch.piece.IsNode v → M.IsNode v := fun ch h =>
    let ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle v).mp h; ⟨z, hl⟩
  have hsrc : I.Ma.M.IsNode v ∨ I.MA.M.IsNode v ∨ I.MB.M.IsNode v := by
    rcases (D.isNode_iff v).mp hvnode with hA | hRA | hRB | hN
    · exact Or.inl ((farA I).farMap_isNode_imp hA)
    · exact Or.inr (Or.inl ((farRA I).farMap_isNode_imp hRA))
    · exact Or.inr (Or.inr ((farRB I).farMap_isNode_imp hRB))
    · rcases sph_isNode_imp I (nearMap_isNode_imp I hN) with h | h | h | h | h | h | h | h
      · exact Or.inl (hch I.W1 h)
      · exact Or.inr (Or.inr (hch I.SB1 h))
      · exact Or.inl (hch I.W4 h)
      · exact Or.inr (Or.inl (hch I.SA1 h))
      · exact Or.inl (hch I.W3 h)
      · exact Or.inr (Or.inr (hch I.SB2 h))
      · exact Or.inl (hch I.W2 h)
      · exact Or.inr (Or.inl (hch I.SA2 h))
  have hMa_c : ∀ k : Fin I.Ma.cells.length, v ∈ I.Ma.cells[k].verts → v ∈ I.Ma.cells[k].ports := fun k h =>
    I.Ma.cell_np _ (List.getElem_mem k.2) v h (by
      rcases hsrc with h1 | h1 | h1
      · exact h1
      · exact shared_Ma_of_A (Or.inr ⟨_, List.getElem_mem k.2, h⟩) (Or.inl h1)
      · exact shared_Ma_of_B (Or.inr ⟨_, List.getElem_mem k.2, h⟩) (Or.inl h1))
  have hMA_c : ∀ k : Fin I.MA.cells.length, v ∈ I.MA.cells[k].verts → v ∈ I.MA.cells[k].ports := fun k h =>
    I.MA.cell_np _ (List.getElem_mem k.2) v h (by
      rcases hsrc with h1 | h1 | h1
      · exact shared_MA_of_A (Or.inl h1) (Or.inr ⟨_, List.getElem_mem k.2, h⟩)
      · exact h1
      · exact absurd (Or.inl h1) (I.shared_AB v (Or.inr ⟨_, List.getElem_mem k.2, h⟩)))
  have hMB_c : ∀ k : Fin I.MB.cells.length, v ∈ I.MB.cells[k].verts → v ∈ I.MB.cells[k].ports := fun k h =>
    I.MB.cell_np _ (List.getElem_mem k.2) v h (by
      rcases hsrc with h1 | h1 | h1
      · exact shared_MB_of_B (Or.inl h1) (Or.inr ⟨_, List.getElem_mem k.2, h⟩)
      · exact absurd (Or.inr ⟨_, List.getElem_mem k.2, h⟩) (I.shared_AB v (Or.inl h1))
      · exact h1)
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, _⟩ |
      ⟨k, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at hvc ⊢; exact hvc
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.nearCellOf_pve t).2.1] at hvc; rw [hEq, (D.nearCellOf_pve t).1]
    rcases sph_cell_src I t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ <;> rw [hcs] at hvc ⊢
    · exact hMa_c k' hvc
    · exact hMA_c k' hvc
    · exact hMB_c k' hvc
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farACellOf_pve k).2.1] at hvc; rw [hEq, (D.farACellOf_pve k).1]
    exact hMa_c k hvc
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farRACellOf_pve k).2.1] at hvc; rw [hEq, (D.farRACellOf_pve k).1]
    exact hMA_c k hvc
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farRBCellOf_pve k).2.1] at hvc; rw [hEq, (D.farRBCellOf_pve k).1]
    exact hMB_c k hvc

/-! ## Shared vertex of two distinct cells is a node -/

private theorem cell_shared (i j : Fin D.allCells.length) (hij : i ≠ j) {v : ℕ}
    (hvi : v ∈ D.allCells[i].verts) (hvj : v ∈ D.allCells[j].verts) : D.M.IsNode v := by
  have fromA : ∀ k, ¬ IsKeptA I k → v ∈ I.Ma.cells[k].verts → I.Ma.M.IsNode v → D.M.IsNode v :=
    fun k hk hv h => (D.isNode_iff v).mpr (Or.inl (farA_isNode_of_port I hk (I.Ma.cell_np _ (List.getElem_mem k.2) v hv h)))
  have fromRA : ∀ k, ¬ IsKeptRA I k → v ∈ I.MA.cells[k].verts → I.MA.M.IsNode v → D.M.IsNode v :=
    fun k hk hv h => (D.isNode_iff v).mpr (Or.inr (Or.inl (farRA_isNode_of_port I hk (I.MA.cell_np _ (List.getElem_mem k.2) v hv h))))
  have fromRB : ∀ k, ¬ IsKeptRB I k → v ∈ I.MB.cells[k].verts → I.MB.M.IsNode v → D.M.IsNode v :=
    fun k hk hv h => (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inl (farRB_isNode_of_port I hk (I.MB.cell_np _ (List.getElem_mem k.2) v hv h)))))
  refine hostPair_of_lt (P := fun a b => v ∈ D.allCells[a].verts → v ∈ D.allCells[b].verts → D.M.IsNode v)
    (fun _ _ h h1 h2 => h h2 h1) (fun a b hlt ha hb => ?_) i j hij hvi hvj
  rcases D.idx_classify a with ⟨ha0, haEq⟩ | ⟨ti, pi, hpi, ha1, haEq, hti⟩ |
      ⟨ki, pi, hpi, ha1, haEq, hki⟩ | ⟨ki, pi, hpi, ha1, haEq, hki⟩ | ⟨ki, pi, hpi, ha1, haEq, hki⟩
  · rw [haEq] at ha; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr (mem_topList_isNode_nearMap I ha))))
  · rw [haEq, (D.nearCellOf_pve ti).2.1] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨tj, pj, hpj, hb1, hbEq, _⟩ |
        ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · rw [hbEq, (D.nearCellOf_pve tj).2.1] at hb
      have htne := hostIdx_ne_of_nodup D.nearIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1
      obtain ⟨z, hz, hlz⟩ := (sph.refs ti).port_in_faceA v
        (sph.cell_np _ (List.getElem_mem ti.2) v ha (sph.cell_sh ti tj htne v ha hb))
      exact (D.isNode_iff v).mpr (Or.inr (Or.inr (Or.inr
        ((NodeMap.splitSide_isNode_iff sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) v).mpr
          ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hti), hlz⟩))))
    · rw [hbEq, (D.farACellOf_pve kj).2.1] at hb
      rcases sph_cell_src I ti with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ <;> rw [hcs] at ha
      · exact fromA kj hkj hb (I.Ma.cell_sh k' kj (fun h => hkj (h ▸ hk')) v ha hb)
      · exact fromA kj hkj hb (shared_Ma_of_A (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩) (Or.inr ⟨_, List.getElem_mem k'.2, ha⟩))
      · exact fromA kj hkj hb (shared_Ma_of_B (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩) (Or.inr ⟨_, List.getElem_mem k'.2, ha⟩))
    · rw [hbEq, (D.farRACellOf_pve kj).2.1] at hb
      rcases sph_cell_src I ti with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩ <;> rw [hcs] at ha
      · exact fromRA kj hkj hb (shared_MA_of_A (Or.inr ⟨_, List.getElem_mem k'.2, ha⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩))
      · exact fromRA kj hkj hb (I.MA.cell_sh k' kj (fun h => hkj (h ▸ hk')) v ha hb)
      · exact absurd (Or.inr ⟨_, List.getElem_mem k'.2, ha⟩) (I.shared_AB v (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩))
    · rw [hbEq, (D.farRBCellOf_pve kj).2.1] at hb
      rcases sph_cell_src I ti with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩ <;> rw [hcs] at ha
      · exact fromRB kj hkj hb (shared_MB_of_B (Or.inr ⟨_, List.getElem_mem k'.2, ha⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩))
      · exact absurd (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩) (I.shared_AB v (Or.inr ⟨_, List.getElem_mem k'.2, ha⟩))
      · exact fromRB kj hkj hb (I.MB.cell_sh k' kj (fun h => hkj (h ▸ hk')) v ha hb)
  · rw [haEq, (D.farACellOf_pve ki).2.1] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨kj, pj, hpj, hb1, hbEq, _⟩ | ⟨kj, _, _, _, hbEq, _⟩ | ⟨kj, _, _, _, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farACellOf_pve kj).2.1] at hb
      exact fromA ki hki ha (I.Ma.cell_sh ki kj (hostIdx_ne_of_nodup D.farAIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) v ha hb)
    · rw [hbEq, (D.farRACellOf_pve kj).2.1] at hb
      exact fromA ki hki ha (shared_Ma_of_A (Or.inr ⟨_, List.getElem_mem ki.2, ha⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩))
    · rw [hbEq, (D.farRBCellOf_pve kj).2.1] at hb
      exact fromA ki hki ha (shared_Ma_of_B (Or.inr ⟨_, List.getElem_mem ki.2, ha⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩))
  · rw [haEq, (D.farRACellOf_pve ki).2.1] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨_, pj, _, hb1, _, _⟩ | ⟨kj, pj, hpj, hb1, hbEq, _⟩ | ⟨kj, _, _, _, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farRACellOf_pve kj).2.1] at hb
      exact fromRA ki hki ha (I.MA.cell_sh ki kj (hostIdx_ne_of_nodup D.farRAIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) v ha hb)
    · rw [hbEq, (D.farRBCellOf_pve kj).2.1] at hb
      exact absurd (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩) (I.shared_AB v (Or.inr ⟨_, List.getElem_mem ki.2, ha⟩))
  · rw [haEq, (D.farRBCellOf_pve ki).2.1] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨_, pj, _, hb1, _, _⟩ | ⟨_, pj, _, hb1, _, _⟩ | ⟨kj, pj, hpj, hb1, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farRBCellOf_pve kj).2.1] at hb
      exact fromRB ki hki ha (I.MB.cell_sh ki kj (hostIdx_ne_of_nodup D.farRBIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) v ha hb)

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
