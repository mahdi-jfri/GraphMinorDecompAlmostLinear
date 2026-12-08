module

public import MinorDecomp.Nest.Lemma107LetterHost
public import MinorDecomp.Nest.LetterCrossHostCells
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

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
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, ht⟩ | ⟨k, _, _, _, hEq, hk⟩ | ⟨k, _, _, _, hEq, hk⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at he; simp [holeCell] at he
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ sph.cells[t].edges := by rwa [hEq, (D.nearCellOf_pve t).2.2] at he
    have heout : e ∉ Eout := by
      rcases I.sph_cell_src t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at he'; exact I.src_Eout _ (List.mem_append_left _ (List.getElem_mem k'.2)) e he'
      · rw [hcs] at he'; exact I.src_Eout _ (List.mem_append_right _ (List.getElem_mem k'.2)) e he'
    have hncore : e ∉ sph.coreE := fun ⟨t', ht', het'⟩ =>
      sph.cell_edisj t' t (fun h => sph.not_both (BandSphere.top n) (h ▸ ht') ht) e het' he'
    exact hmk (hEq := hEq) (by rw [(D.nearCellOf_pve t).2.2]; exact he')
      (by rw [(D.nearCellOf_pve t).2.1]; exact sph.cell_edges _ (List.getElem_mem t.2) e he') heout hncore
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ I.Ma.cells[k].edges := by rwa [hEq, (D.farACellOf_pve k).2.2] at he
    have hncore : e ∉ sph.coreE := fun ⟨t', _, het'⟩ => by
      rcases I.sph_cell_src t' with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at het'; exact I.Ma.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
      · rw [hcs] at het'; exact I.shared_edges _ (List.getElem_mem k.2) _ (List.getElem_mem k'.2) e he' het'
    exact hmk (hEq := hEq) (by rw [(D.farACellOf_pve k).2.2]; exact he')
      (by rw [(D.farACellOf_pve k).2.1]; exact I.Ma.cell_edges _ (List.getElem_mem k.2) e he')
      (I.src_Eout _ (List.mem_append_left _ (List.getElem_mem k.2)) e he') hncore
  · rw [Fin.getElem_fin] at hEq
    have he' : e ∈ I.Mr.cells[k].edges := by rwa [hEq, (D.farRCellOf_pve k).2.2] at he
    have hncore : e ∉ sph.coreE := fun ⟨t', _, het'⟩ => by
      rcases I.sph_cell_src t' with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
      · rw [hcs] at het'; exact I.shared_edges _ (List.getElem_mem k'.2) _ (List.getElem_mem k.2) e het' he'
      · rw [hcs] at het'; exact I.Mr.cell_edisj k' k (fun h => hk (h ▸ hk')) e het' he'
    exact hmk (hEq := hEq) (by rw [(D.farRCellOf_pve k).2.2]; exact he')
      (by rw [(D.farRCellOf_pve k).2.1]; exact I.Mr.cell_edges _ (List.getElem_mem k.2) e he')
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
    refine ⟨D.nearCellOf t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨t, (D.mem_nearIdx t).mpr hout, rfl⟩))), by rw [(D.nearCellOf_pve t).2.2]; exact het⟩
  have hexists : ∃ c ∈ D.allCells, e ∈ c.edges := by
    rcases I.cover_E e hlt hz1 hz2 heout with ⟨c, hc, hec⟩ | ⟨c, hc, hec⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : I.IsKeptA ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := I.keptA_mem_sph hkept; exact hfrom_sph t (ht_eq.symm ▸ hec)
      · exact ⟨D.farACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farAIdx _).mpr hkept, rfl⟩))),
          by rw [(D.farACellOf_pve ⟨k, hk⟩).2.2]; exact hec⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkept : I.IsKeptR ⟨k, hk⟩
      · obtain ⟨t, ht_eq⟩ := I.keptR_mem_sph hkept; exact hfrom_sph t (ht_eq.symm ▸ hec)
      · exact ⟨D.farRCellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRIdx _).mpr hkept, rfl⟩)),
          by rw [(D.farRCellOf_pve ⟨k, hk⟩).2.2]; exact hec⟩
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
    exact (D.isNode_iff v).mpr (Or.inr (Or.inr
      ((NodeMap.splitSide_isNode_iff sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) v).mpr
        ⟨z, Or.inl hout, hlz⟩)))
  have hfrom_sph_cell : ∀ t : Fin sph.cells.length, v ∈ sph.cells[t].verts →
      ∃ c ∈ D.allCells, v ∈ c.verts := fun t hvt => by
    have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA :=
      (sph.two_sides (BandSphere.top n) (sph.refs t).faceA).resolve_left fun hin => hncore (Or.inr ⟨t, hin, hvt⟩)
    exact ⟨D.nearCellOf t, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨t, (D.mem_nearIdx t).mpr hout, rfl⟩))), by rw [(D.nearCellOf_pve t).2.1]; exact hvt⟩
  rcases I.cover_V v hlt hz hvout with (hMa | ⟨c, hc, hvc⟩) | (hMr | ⟨c, hc, hvc⟩)
  · rcases I.farA.node_cover hMa with hfar | hW1 | hW2
    · exact Or.inl ((D.isNode_iff v).mpr (Or.inl hfar))
    · exact Or.inl (hfrom_sph_node (I.sph_isNode_of_piece (Or.inl hW1)))
    · exact Or.inl (hfrom_sph_node (I.sph_isNode_of_piece (Or.inr (Or.inr (Or.inl hW2)))))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkept : I.IsKeptA ⟨k, hk⟩
    · obtain ⟨t, ht_eq⟩ := I.keptA_mem_sph hkept; exact Or.inr (hfrom_sph_cell t (ht_eq.symm ▸ hvc))
    · exact Or.inr ⟨D.farACellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farAIdx _).mpr hkept, rfl⟩))),
        by rw [(D.farACellOf_pve ⟨k, hk⟩).2.1]; exact hvc⟩
  · rcases I.farR.node_cover hMr with hfar | hS2 | hS1
    · exact Or.inl ((D.isNode_iff v).mpr (Or.inr (Or.inl hfar)))
    · exact Or.inl (hfrom_sph_node (I.sph_isNode_of_piece (Or.inr (Or.inr (Or.inr hS2)))))
    · exact Or.inl (hfrom_sph_node (I.sph_isNode_of_piece (Or.inr (Or.inl hS1))))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkept : I.IsKeptR ⟨k, hk⟩
    · obtain ⟨t, ht_eq⟩ := I.keptR_mem_sph hkept; exact Or.inr (hfrom_sph_cell t (ht_eq.symm ▸ hvc))
    · exact Or.inr ⟨D.farRCellOf ⟨k, hk⟩, List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨k, hk⟩, (D.mem_farRIdx _).mpr hkept, rfl⟩)),
        by rw [(D.farRCellOf_pve ⟨k, hk⟩).2.1]; exact hvc⟩

private theorem node_in_ports : ∀ c ∈ D.allCells, ∀ v ∈ c.verts, D.M.IsNode v → v ∈ c.ports := by
  intro c hc v hvc hvnode
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hMa_of_Mr : I.Ma.HasVert v → I.Mr.M.IsNode v → I.Ma.M.IsNode v := fun h1 h2 =>
    I.isNode_Ma_of_mem_Ωa (I.mem_Ωa_of_banks (by simpa [Xb, Yb, List.append_assoc] using I.shared v h1 (Or.inl h2)))
  have hMr_of_Ma : I.Ma.M.IsNode v → I.Mr.HasVert v → I.Mr.M.IsNode v := fun h1 h2 =>
    I.isNode_Mr_of_mem_Ωr (I.mem_Ωr_of_banks (by simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inl h1) h2))
  have hMa_or_Mr : D.M.IsNode v → I.Ma.M.IsNode v ∨ I.Mr.M.IsNode v := fun h => by
    rcases (D.isNode_iff v).mp h with hA | hR | hN
    · exact Or.inl (I.farA.farMap_isNode_imp hA)
    · exact Or.inr (I.farR.farMap_isNode_imp hR)
    · rcases I.sph_isNode_imp (I.nearMap_isNode_imp hN) with h | h | h | h
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp h; exact Or.inl ⟨z, hl⟩
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.S1.hM I.S1.hχ I.S1.isCycle v).mp h; exact Or.inr ⟨z, hl⟩
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp h; exact Or.inl ⟨z, hl⟩
      · obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff I.S2.hM I.S2.hχ I.S2.isCycle v).mp h; exact Or.inr ⟨z, hl⟩
  have hMa_of_cell : ∀ k : Fin I.Ma.cells.length, v ∈ I.Ma.cells[k].verts → v ∈ I.Ma.cells[k].ports := fun k h =>
    I.Ma.cell_np _ (List.getElem_mem k.2) v h ((hMa_or_Mr hvnode).elim id (hMa_of_Mr (Or.inr ⟨_, List.getElem_mem k.2, h⟩)))
  have hMr_of_cell : ∀ k : Fin I.Mr.cells.length, v ∈ I.Mr.cells[k].verts → v ∈ I.Mr.cells[k].ports := fun k h =>
    I.Mr.cell_np _ (List.getElem_mem k.2) v h ((hMa_or_Mr hvnode).elim (fun h1 => hMr_of_Ma h1 (Or.inr ⟨_, List.getElem_mem k.2, h⟩)) id)
  rcases D.idx_classify ⟨i, hi⟩ with ⟨_, hEq⟩ | ⟨t, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩ | ⟨k, _, _, _, hEq, _⟩
  · rw [Fin.getElem_fin] at hEq; rw [hEq] at hvc ⊢; exact hvc
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.nearCellOf_pve t).2.1] at hvc; rw [hEq, (D.nearCellOf_pve t).1]
    rcases I.sph_cell_src t with ⟨k', _, hcs⟩ | ⟨k', _, hcs⟩ <;> rw [hcs] at hvc ⊢
    · exact hMa_of_cell k' hvc
    · exact hMr_of_cell k' hvc
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farACellOf_pve k).2.1] at hvc; rw [hEq, (D.farACellOf_pve k).1]
    exact hMa_of_cell k hvc
  · rw [Fin.getElem_fin] at hEq; rw [hEq, (D.farRCellOf_pve k).2.1] at hvc; rw [hEq, (D.farRCellOf_pve k).1]
    exact hMr_of_cell k hvc

private theorem cell_shared (i j : Fin D.allCells.length) (hij : i ≠ j) {v : ℕ}
    (hvi : v ∈ D.allCells[i].verts) (hvj : v ∈ D.allCells[j].verts) : D.M.IsNode v := by
  have hfrom_farA_cell : ∀ k, ¬ I.IsKeptA k → v ∈ I.Ma.cells[k].verts → I.Ma.M.IsNode v → D.M.IsNode v :=
    fun k hk hv hMa => (D.isNode_iff v).mpr (Or.inl (I.farA_isNode_of_port hk
      (I.Ma.cell_np _ (List.getElem_mem k.2) v hv hMa)))
  have hfrom_farR_cell : ∀ k, ¬ I.IsKeptR k → v ∈ I.Mr.cells[k].verts → I.Mr.M.IsNode v → D.M.IsNode v :=
    fun k hk hv hMr => (D.isNode_iff v).mpr (Or.inr (Or.inl (I.farR_isNode_of_port hk
      (I.Mr.cell_np _ (List.getElem_mem k.2) v hv hMr))))
  have hshared_Ma : I.Ma.HasVert v → I.Mr.HasVert v → I.Ma.M.IsNode v := fun h1 h2 =>
    I.isNode_Ma_of_mem_Ωa (I.mem_Ωa_of_banks (by simpa [Xb, Yb, List.append_assoc] using I.shared v h1 h2))
  have hshared_Mr : I.Ma.HasVert v → I.Mr.HasVert v → I.Mr.M.IsNode v := fun h1 h2 =>
    I.isNode_Mr_of_mem_Ωr (I.mem_Ωr_of_banks (by simpa [Xb, Yb, List.append_assoc] using I.shared v h1 h2))
  refine hostPair_of_lt (P := fun a b => v ∈ D.allCells[a].verts → v ∈ D.allCells[b].verts → D.M.IsNode v)
    (fun _ _ h h1 h2 => h h2 h1) (fun a b hlt ha hb => ?_) i j hij hvi hvj
  rcases D.idx_classify a with ⟨ha0, haEq⟩ | ⟨ti, pi, hpi, ha1, haEq, hti⟩ |
      ⟨ki, pi, hpi, ha1, haEq, hki⟩ | ⟨ki, pi, hpi, ha1, haEq, hki⟩
  · rw [haEq] at ha; exact (D.isNode_iff v).mpr (Or.inr (Or.inr (I.mem_topList_isNode_nearMap ha)))
  · rw [haEq, (D.nearCellOf_pve ti).2.1] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨tj, pj, hpj, hb1, hbEq, _⟩ |
        ⟨kj, _, _, _, hbEq, hkj⟩ | ⟨kj, _, _, _, hbEq, hkj⟩
    · wr_omega
    · rw [hbEq, (D.nearCellOf_pve tj).2.1] at hb
      have htne := hostIdx_ne_of_nodup D.nearIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1
      obtain ⟨z, hz, hlz⟩ := (sph.refs ti).port_in_faceA v
        (sph.cell_np _ (List.getElem_mem ti.2) v ha (sph.cell_sh ti tj htne v ha hb))
      exact (D.isNode_iff v).mpr (Or.inr (Or.inr
        ((NodeMap.splitSide_isNode_iff sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) v).mpr
          ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hti), hlz⟩)))
    · rw [hbEq, (D.farACellOf_pve kj).2.1] at hb
      rcases I.sph_cell_src ti with ⟨k', hk', hcs⟩ | ⟨k', _, hcs⟩
      · rw [hcs] at ha; exact hfrom_farA_cell kj hkj hb (I.Ma.cell_sh k' kj (fun h => hkj (h ▸ hk')) v ha hb)
      · rw [hcs] at ha; exact hfrom_farA_cell kj hkj hb
          (hshared_Ma (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩) (Or.inr ⟨_, List.getElem_mem k'.2, ha⟩))
    · rw [hbEq, (D.farRCellOf_pve kj).2.1] at hb
      rcases I.sph_cell_src ti with ⟨k', _, hcs⟩ | ⟨k', hk', hcs⟩
      · rw [hcs] at ha; exact hfrom_farR_cell kj hkj hb
          (hshared_Mr (Or.inr ⟨_, List.getElem_mem k'.2, ha⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩))
      · rw [hcs] at ha; exact hfrom_farR_cell kj hkj hb (I.Mr.cell_sh k' kj (fun h => hkj (h ▸ hk')) v ha hb)
  · rw [haEq, (D.farACellOf_pve ki).2.1] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨kj, pj, hpj, hb1, hbEq, _⟩ | ⟨kj, _, _, _, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farACellOf_pve kj).2.1] at hb
      exact hfrom_farA_cell ki hki ha (I.Ma.cell_sh ki kj
        (hostIdx_ne_of_nodup D.farAIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) v ha hb)
    · rw [hbEq, (D.farRCellOf_pve kj).2.1] at hb
      exact hfrom_farA_cell ki hki ha
        (hshared_Ma (Or.inr ⟨_, List.getElem_mem ki.2, ha⟩) (Or.inr ⟨_, List.getElem_mem kj.2, hb⟩))
  · rw [haEq, (D.farRCellOf_pve ki).2.1] at ha
    rcases D.idx_classify b with ⟨hb0, _⟩ | ⟨_, pj, _, hb1, _, _⟩ |
        ⟨_, pj, _, hb1, _, _⟩ | ⟨kj, pj, hpj, hb1, hbEq, _⟩
    · wr_omega
    · have := pj.2; wr_omega
    · have := pj.2; wr_omega
    · rw [hbEq, (D.farRCellOf_pve kj).2.1] at hb
      exact hfrom_farR_cell ki hki ha (I.Mr.cell_sh ki kj
        (hostIdx_ne_of_nodup D.farRIdx_nd hpi hpj (Nat.ne_of_lt hlt) ha1 hb1) v ha hb)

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
