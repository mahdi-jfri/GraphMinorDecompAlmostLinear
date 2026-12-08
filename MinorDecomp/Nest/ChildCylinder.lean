module

public import MinorDecomp.Nest.ChildMapLemmas
public import MinorDecomp.Nest.ChildTraced
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Shared child-cylinder builder (`ChildCylinder`)

Combines `ChildTraced.buildChildTraced` with `ChildMapLemmas` to build a standalone traced
cylindrical rendition and pulled-back nest (`ChildCylinderResult`) on a child subgraph `(H_c, Ω_c)`
whose host sphere map `M_c` has already-refined interior cells and 2-terminal boundary cells.
-/

namespace MinorDecomp

private theorem childCylinder_onCycle_eq_aux {G : Graph} {H_c : Subgraph} {Ω_c : List ℕ}
    {S_c : Society} {emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c}
    {vInv eInv : ℕ → ℕ}
    (hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n)
    (he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m)
    {M_c : NodeMap} (hMc_val : M_c.IsValid)
    (_c_ctr : Cell) (ordCells : List Cell)
    (hord_edges : ∀ c ∈ ordCells, ∀ e ∈ c.edges, e ∈ H_c.edges)
    (isInt : Fin ordCells.length → Bool)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k])
    {R_c : Rendition} (hR_c : R_c.IsRendition S_c)
    (hRc_center : R_c.center = 0)
    (hRc_len : R_c.cells.length = 1 + ordCells.length)
    (hRc_cell_succ : ∀ k : Fin ordCells.length,
      R_c.cells[k.1 + 1]'(by omega) =
        ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩)
    (T_c : TracedMap S_c R_c)
    (liftF : Fin M_c.F → Fin T_c.map.F)
    (hse_lift : ∀ a b : Fin M_c.F, T_c.map.SameEdge (liftF a) (liftF b) ↔ M_c.SameEdge a b)
    (hchord_int : ∀ (j : Fin R_c.cells.length) (hj : j.1 ≠ R_c.center)
      (hk : isInt ⟨j.1 - 1, by omega⟩ = true) (a b : ℕ),
      (T_c.cellData j hj).chord a b = liftF ((intRef ⟨j.1 - 1, by omega⟩ hk).chord (emb.vEmb a) (emb.vEmb b)))
    (hnode_pull : ∀ v ∈ H_c.verts, R_c.map.IsNode (vInv v) ↔ M_c.IsNode v)
    {D : Cycle} (hD_cyc : D.IsCycleIn G ∧ (∀ v ∈ D.verts, v ∈ H_c.verts) ∧ (∀ e ∈ D.edges, e ∈ H_c.edges))
    (hD_int_cells : ∀ k : Fin ordCells.length, (∃ e ∈ D.edges, e ∈ ordCells[k].edges) → isInt k = true)
    {Γ : List (Fin M_c.F)} (hΓ_cyc : M_c.IsCycle Γ)
    (hΓ_lab_some : ∀ c ∈ Γ, ∃ v, M_c.lab c = some v)
    (hΓ_nodes : ∀ v, (∃ c ∈ Γ, M_c.lab c = some v) ↔ v ∈ D.verts ∧ M_c.IsNode v)
    (hΓ_match : ∀ (a b : Fin D.verts.length), a ≠ b →
      M_c.IsNode D.verts[a] → M_c.IsNode D.verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1) →
        ¬ M_c.IsNode (D.verts[(a.1 + d) % D.verts.length]'(Nat.mod_lt _ hD_cyc.1.1))) →
      ∀ (k : Fin ordCells.length) (hk : isInt k = true),
        D.edges[a.1]'(hD_cyc.1.2.1.symm ▸ a.2) ∈ ordCells[k].edges →
        M_c.OnCycle Γ ((intRef k hk).chord D.verts[a] D.verts[b]))
    (hCc_grounded : Rendition.IsGrounded S_c R_c (pullCycle vInv eInv D))
    (hCc_avoids : Rendition.AvoidsCenter R_c (pullCycle vInv eInv D)) :
    ∀ z : Fin T_c.map.F,
      T_c.map.OnCycle (T_c.fullTrace hR_c hCc_grounded hCc_avoids) z ↔
      T_c.map.OnCycle (Γ.map liftF) z := by
  classical
  let C_c := pullCycle vInv eInv D
  let Ft := T_c.fullTrace hR_c hCc_grounded hCc_avoids
  let Γ' := Γ.map liftF
  have hFt_cyc : T_c.map.IsCycle Ft := T_c.fullTrace_isCycle hR_c hCc_grounded hCc_avoids
  have hlen_Ft : Ft.length = Γ'.length := by
    rw [T_c.fullTrace_length hR_c hCc_grounded hCc_avoids]
    have hlen_Γ : Γ.length = (D.verts.filter fun v => decide (M_c.IsNode v)).length :=
      NodeMap.cycle_length_eq_filter_nodes hMc_val hΓ_cyc hΓ_lab_some hD_cyc.1.2.2.1 hΓ_nodes
    have hfilt_eq : Rendition.cycleNodes R_c C_c =
        (D.verts.filter fun v => decide (M_c.IsNode v)).map vInv := by
      unfold Rendition.cycleNodes; dsimp only [C_c, pullCycle]; rw [List.filter_map]; congr 1
      apply List.filter_congr; intro v hv; simp only [Function.comp_apply, decide_eq_decide]
      exact hnode_pull v (hD_cyc.2.1 v hv)
    rw [hfilt_eq, List.length_map, ← hlen_Γ]; simp [Γ']
  have hsub : ∀ c ∈ Ft, T_c.map.OnCycle Γ' c := by
    intro c hc
    unfold Ft TracedMap.fullTrace at hc
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hc
    let ps := nodePositions R_c C_c
    have hps2 : 2 ≤ ps.length := by
      have h2 : 2 ≤ (Rendition.cycleNodes R_c C_c).length := hCc_grounded.cycleNodes_length_ge_two hR_c
      have hmap_len : ps.length = (Rendition.cycleNodes R_c C_c).length := by
        have hmap : C_c.verts = (List.finRange C_c.verts.length).map (fun k => C_c.verts[k.1]'k.2) :=
          List.ext_getElem (by simp) (fun i _ _ => by simp)
        have hEq : ps.map (fun k => C_c.verts[k.1]'k.2) = Rendition.cycleNodes R_c C_c := by
          unfold ps nodePositions Rendition.cycleNodes
          conv_rhs => rw [hmap, List.filter_map]
          rfl
        rw [← hEq, List.length_map]
      omega
    let a := ps[idx]
    let b := ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))
    have hlen_D : C_c.verts.length = D.verts.length := List.length_map _
    let aD : Fin D.verts.length := ⟨a.1, hlen_D ▸ a.2⟩
    let bD : Fin D.verts.length := ⟨b.1, hlen_D ▸ b.2⟩
    have ha_mem : a ∈ ps := List.getElem_mem idx.2
    have hb_mem : b ∈ ps := List.getElem_mem (Nat.mod_lt _ (Fin.pos idx))
    have ha_n : M_c.IsNode D.verts[aD] := by
      have h1 : R_c.map.IsNode (C_c.verts[a.1]'a.2) := by
        simp only [ps, nodePositions, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha_mem
        exact ha_mem
      have h2 : C_c.verts[a.1]'a.2 = vInv D.verts[aD] := List.getElem_map _
      rw [h2] at h1; exact (hnode_pull _ (hD_cyc.2.1 _ (List.getElem_mem aD.2))).mp h1
    have hb_n : M_c.IsNode D.verts[bD] := by
      have h1 : R_c.map.IsNode (C_c.verts[b.1]'b.2) := by
        simp only [ps, nodePositions, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hb_mem
        exact hb_mem
      have h2 : C_c.verts[b.1]'b.2 = vInv D.verts[bD] := List.getElem_map _
      rw [h2] at h1; exact (hnode_pull _ (hD_cyc.2.1 _ (List.getElem_mem bD.2))).mp h1
    have hidx_lt : idx.1 < ps.length := idx.2
    have hab_ne : aD ≠ bD := by
      have hpw : ps.Pairwise (· < ·) := List.Pairwise.filter _ (List.pairwise_lt_finRange _)
      have hnd : ps.Nodup := hpw.imp ne_of_lt
      have hr_ne : idx.1 ≠ (idx.1 + 1) % ps.length := by
        by_cases hl : idx.1 + 1 = ps.length
        · rw [hl, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      intro heq
      have hab_eq : a = b := Fin.ext (congrArg (Fin.val (n := D.verts.length)) heq)
      exact hr_ne ((List.Nodup.getElem_inj_iff hnd).mp hab_eq)
    have hmid : ∀ d : ℕ, 0 < d → d < (if aD.1 < bD.1 then bD.1 - aD.1 else bD.1 + D.verts.length - aD.1) →
        ¬ M_c.IsNode (D.verts[(aD.1 + d) % D.verts.length]'(Nat.mod_lt _ hD_cyc.1.1)) := by
      intro d hd0 hdlt hn
      have hpw : ps.Pairwise (· < ·) := List.Pairwise.filter _ (List.pairwise_lt_finRange _)
      have hord : ∀ p q (hp : p < ps.length) (hq : q < ps.length), p < q → ps[p]'hp < ps[q]'hq :=
        fun p q hp hq hpq => List.pairwise_iff_getElem.mp hpw p q hp hq hpq
      let mC : Fin C_c.verts.length := ⟨(aD.1 + d) % D.verts.length, hlen_D.symm ▸ Nat.mod_lt _ hD_cyc.1.1⟩
      have hmC_mem : mC ∈ ps := by
        simp only [ps, nodePositions, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        have hget : C_c.verts[mC.1]'mC.2 = vInv (D.verts[mC.1]'(Nat.mod_lt _ hD_cyc.1.1)) := List.getElem_map _
        rw [hget]; exact (hnode_pull _ (hD_cyc.2.1 _ (List.getElem_mem _))).mpr hn
      obtain ⟨q, hq, hqm⟩ := List.mem_iff_getElem.mp hmC_mem
      have haD_val : aD.1 = a.1 := rfl
      have hbD_val : bD.1 = b.1 := rfl
      have haD_lt := aD.2
      have hbD_lt := bD.2
      by_cases hlast : idx.1 + 1 < ps.length
      · have hb_eq : b = ps[idx.1 + 1]'hlast := by dsimp only [b]; congr 1; exact Nat.mod_eq_of_lt hlast
        have hab_lt : aD.1 < bD.1 := by
          have := hord idx.1 (idx.1 + 1) idx.2 hlast (by omega); simpa [aD, bD, a, hb_eq] using this
        simp only [hab_lt, ↓reduceIte] at hdlt
        have hm_val : mC.1 = aD.1 + d := Nat.mod_eq_of_lt (by omega)
        have h1 : a < mC := show a.1 < mC.1 by omega
        have h2 : mC < b := show mC.1 < b.1 by omega
        have hq1 : idx.1 < q := by
          by_contra hle; rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
          · exact ne_of_lt h1 hqm
          · exact lt_asymm h1 (hqm ▸ hord q idx.1 hq idx.2 hlt)
        have hq2 : q < idx.1 + 1 := by
          by_contra hle; rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
          · exact ne_of_lt h2 (hqm.symm.trans hb_eq.symm)
          · exact lt_asymm h2 (by rw [← hqm, hb_eq]; exact hord (idx.1 + 1) q hlast hq hlt)
        omega
      · have hidx_end : idx.1 = ps.length - 1 := by omega
        have hb_eq : b = ps[0]'(by omega) := by
          dsimp only [b]; congr 1; rw [show idx.1 + 1 = ps.length by omega, Nat.mod_self]
        have hba_lt : bD.1 < aD.1 := by
          have := hord 0 idx.1 (by omega) idx.2 (by omega); simpa [aD, bD, a, hb_eq] using this
        simp only [show ¬ aD.1 < bD.1 by omega, ↓reduceIte] at hdlt
        by_cases hwrap : aD.1 + d < D.verts.length
        · have hm_val : mC.1 = aD.1 + d := Nat.mod_eq_of_lt hwrap
          have h1 : a < mC := show a.1 < mC.1 by omega
          rcases eq_or_lt_of_le (show q ≤ idx.1 by omega) with rfl | hlt
          · exact ne_of_lt h1 hqm
          · exact lt_asymm h1 (hqm ▸ hord q idx.1 hq idx.2 hlt)
        · have hm_val : mC.1 = aD.1 + d - D.verts.length := by
            dsimp only [mC]
            have hs : aD.1 + d = (aD.1 + d - D.verts.length) + D.verts.length := by omega
            conv_lhs => rw [hs]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : mC < b := show mC.1 < b.1 by omega
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · exact ne_of_lt h2 (hqm.symm.trans hb_eq.symm)
          · exact lt_asymm h2 (by rw [← hqm, hb_eq]; exact hord 0 q (by omega) hq hpos)
    let j_cell := Rendition.cycleCellAt hR_c hCc_grounded.1 a.1
    have hj_ne0 : j_cell.1 ≠ 0 := by
      intro h0
      have hm := Rendition.cellOfEdge_mem hR_c (hCc_grounded.1.edge_lt ⟨a.1, hCc_grounded.1.2.1.symm ▸ a.2⟩)
      have hce : Rendition.cellOfEdge hR_c (hCc_grounded.1.edge_lt ⟨a.1, hCc_grounded.1.2.1.symm ▸ a.2⟩) = j_cell :=
        (Rendition.cycleCellAt_eq_of_lt hR_c hCc_grounded.1 a.2).symm
      have hfin : j_cell = ⟨0, by omega⟩ := Fin.ext h0
      have hc_eq : R_c.cells[Rendition.cellOfEdge hR_c (hCc_grounded.1.edge_lt ⟨a.1, hCc_grounded.1.2.1.symm ▸ a.2⟩)] =
          R_c.cells[0]'(by omega) :=
        congrArg (fun j : Fin R_c.cells.length => R_c.cells[j]) (hce.trans hfin)
      rw [hc_eq] at hm
      exact hCc_avoids (by omega) _ (List.getElem_mem _) (by simpa [hRc_center] using hm)
    let k_ord : Fin ordCells.length := ⟨j_cell.1 - 1, by omega⟩
    have heD_in : D.edges[aD.1]'(hD_cyc.1.2.1.symm ▸ aD.2) ∈ ordCells[k_ord].edges := by
      have hm := Rendition.cellOfEdge_mem hR_c (hCc_grounded.1.edge_lt ⟨a.1, hCc_grounded.1.2.1.symm ▸ a.2⟩)
      have hce : Rendition.cellOfEdge hR_c (hCc_grounded.1.edge_lt ⟨a.1, hCc_grounded.1.2.1.symm ▸ a.2⟩) = j_cell :=
        (Rendition.cycleCellAt_eq_of_lt hR_c hCc_grounded.1 a.2).symm
      have hfin : j_cell = ⟨k_ord.1 + 1, by omega⟩ := Fin.ext (by change j_cell.1 = j_cell.1 - 1 + 1; omega)
      have hc_eq : R_c.cells[Rendition.cellOfEdge hR_c (hCc_grounded.1.edge_lt ⟨a.1, hCc_grounded.1.2.1.symm ▸ a.2⟩)] =
          R_c.cells[k_ord.1 + 1]'(by omega) :=
        congrArg (fun j : Fin R_c.cells.length => R_c.cells[j]) (hce.trans hfin)
      rw [hc_eq, hRc_cell_succ k_ord] at hm
      simp only [Fin.getElem_fin] at hm
      change C_c.edges[a.1]'(hCc_grounded.1.2.1.symm ▸ a.2) ∈ _ at hm
      have hget_e : C_c.edges[a.1]'(hCc_grounded.1.2.1.symm ▸ a.2) =
          eInv (D.edges[aD.1]'(hD_cyc.1.2.1.symm ▸ aD.2)) := List.getElem_map _
      rw [hget_e, List.mem_map] at hm
      obtain ⟨e1, he1k, heq⟩ := hm
      have he1E : e1 ∈ H_c.edges := hord_edges _ (List.getElem_mem k_ord.2) e1 he1k
      have heDE : D.edges[aD.1]'(hD_cyc.1.2.1.symm ▸ aD.2) ∈ H_c.edges := hD_cyc.2.2 _ (List.getElem_mem _)
      have hEq : e1 = D.edges[aD.1]'(hD_cyc.1.2.1.symm ▸ aD.2) := by
        rw [← (he_right e1 he1E).1, ← (he_right _ heDE).1, heq]
      exact hEq ▸ he1k
    have hk_int : isInt k_ord = true := hD_int_cells k_ord ⟨_, List.getElem_mem _, heD_in⟩
    obtain ⟨d, hd, hse_d⟩ := hΓ_match aD bD hab_ne ha_n hb_n hmid k_ord hk_int heD_in
    refine ⟨liftF d, List.mem_map_of_mem hd, ?_⟩
    change T_c.map.SameEdge (liftF d) ((T_c.cellData j_cell _).chord (C_c.verts[a.1]'a.2) (C_c.verts[b.1]'b.2))
    rw [hchord_int j_cell (by rw [hRc_center]; exact hj_ne0) hk_int]
    have ha_v : emb.vEmb (C_c.verts[a.1]'a.2) = D.verts[aD] := by
      have h1 : C_c.verts[a.1]'a.2 = vInv D.verts[aD] := List.getElem_map _
      rw [h1]; exact (hv_right _ (hD_cyc.2.1 _ (List.getElem_mem aD.2))).1
    have hb_v : emb.vEmb (C_c.verts[b.1]'b.2) = D.verts[bD] := by
      have h1 : C_c.verts[b.1]'b.2 = vInv D.verts[bD] := List.getElem_map _
      rw [h1]; exact (hv_right _ (hD_cyc.2.1 _ (List.getElem_mem bD.2))).1
    rw [ha_v, hb_v, hse_lift]; exact hse_d
  exact Map.onCycle_iff_of_subset_eq_len hFt_cyc hlen_Ft hsub


/-- Step 4 of `buildChildCylinder`: characterize the interior and exterior vertices and
edges of the child cylinder in terms of `M_c`, `c_ctr`, `ordCells`, `D i`, and `Γ i`. -/
private theorem childCylinder_subgraphs_aux {G : Graph} {H_c : Subgraph} {Ω_c : List ℕ}
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    {S_c : Society} {emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c}
    {vInv eInv : ℕ → ℕ}
    (hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u)
    (hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n)
    (he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i)
    (he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m)
    {R_c : Rendition} (hR_c : R_c.IsRendition S_c)
    (hRc_center : R_c.center = 0)
    (hRc_len : R_c.cells.length = 1 + ordCells.length)
    (hRc_cell_zero : ∀ h0 : 0 < R_c.cells.length,
      R_c.cells[0]'h0 = ⟨c_ctr.ports.map vInv, c_ctr.verts.map vInv, c_ctr.edges.map eInv, c_ctr.face⟩)
    (hRc_cell_succ : ∀ k : Fin ordCells.length,
      R_c.cells[k.1 + 1]'(by omega) =
        ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩)
    (T_c : TracedMap S_c R_c) (liftF : Fin M_c.F → Fin T_c.map.F)
    (hlab_lift : ∀ z : Fin M_c.F, T_c.map.lab (liftF z) = (M_c.lab z).map vInv)
    (hctr_eq : T_c.centerFlag = liftF centerF)
    (houter_eq : T_c.outerFlag = liftF outerF)
    (hnode_pull : ∀ v ∈ H_c.verts, R_c.map.IsNode (vInv v) ↔ M_c.IsNode v)
    (hnode_Rc : ∀ u, R_c.map.IsNode u → ∃ (w : Fin M_c.F) (v : ℕ), M_c.lab w = some v ∧ vInv v = u)
    (hshrunk_faceA : ∀ (Γ : List (Fin M_c.F)) (k : Fin ordCells.length) (hfk : ordCells[k].face < M_c.F),
      T_c.map.SameFaceSide (Γ.map liftF)
        (T_c.shrunkFace (fun _ => false) ⟨k.1 + 1, by omega⟩) (liftF ⟨ordCells[k].face, hfk⟩))
    {s_c : ℕ} (D : Fin s_c → Cycle) (Γ : Fin s_c → List (Fin M_c.F))
    (hD_V : ∀ i : Fin s_c, ∀ v ∈ (D i).verts, v ∈ H_c.verts)
    (C_c : Fin s_c → Cycle) (hCc_eq : ∀ i, C_c i = pullCycle vInv eInv (D i))
    (hN_c : T_c.IsNest hR_c C_c)
    (hOnCycle_eq : ∀ i : Fin s_c, ∀ z : Fin T_c.map.F,
      T_c.map.OnCycle (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i)) z ↔
      T_c.map.OnCycle ((Γ i).map liftF) z)
    (hSFS_eq : ∀ (i : Fin s_c) (a b : Fin M_c.F),
      T_c.map.SameFaceSide (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i)) (liftF a) (liftF b) ↔
      M_c.SameFaceSide (Γ i) a b) :
    let arcChoice_c : Fin R_c.cells.length → Bool := fun _ => false
    (∀ (i : Fin s_c) (u : ℕ), u < S_c.graph.n →
      (u ∈ (T_c.innerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).verts ↔
        (emb.vEmb u ∈ (D i).verts ∧ M_c.IsNode (emb.vEmb u)) ∨
        emb.vEmb u ∈ c_ctr.verts ∨
        (∃ k : Fin ordCells.length, ∃ hfk : ordCells[k].face < M_c.F,
          M_c.SameFaceSide (Γ i) ⟨ordCells[k].face, hfk⟩ centerF ∧ emb.vEmb u ∈ ordCells[k].verts) ∨
        (∃ z : Fin M_c.F, M_c.lab z = some (emb.vEmb u) ∧ M_c.SameFaceSide (Γ i) z centerF))) ∧
    (∀ (i : Fin s_c) (u : ℕ), u < S_c.graph.n →
      (u ∈ (T_c.outerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).verts ↔
        (emb.vEmb u ∈ (D i).verts ∧ M_c.IsNode (emb.vEmb u)) ∨
        (∃ k : Fin ordCells.length, ∃ hfk : ordCells[k].face < M_c.F,
          M_c.SameFaceSide (Γ i) ⟨ordCells[k].face, hfk⟩ outerF ∧ emb.vEmb u ∈ ordCells[k].verts) ∨
        (∃ z : Fin M_c.F, M_c.lab z = some (emb.vEmb u) ∧ M_c.SameFaceSide (Γ i) z outerF))) ∧
    (∀ (i : Fin s_c) (e : ℕ), e < S_c.graph.m →
      (e ∈ (T_c.innerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).edges ↔
        emb.eEmb e ∈ c_ctr.edges ∨
        ∃ k : Fin ordCells.length, ∃ hfk : ordCells[k].face < M_c.F,
          M_c.SameFaceSide (Γ i) ⟨ordCells[k].face, hfk⟩ centerF ∧ emb.eEmb e ∈ ordCells[k].edges)) ∧
    (∀ (i : Fin s_c) (e : ℕ), e < S_c.graph.m →
      (e ∈ (T_c.outerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).edges ↔
        ∃ k : Fin ordCells.length, ∃ hfk : ordCells[k].face < M_c.F,
          M_c.SameFaceSide (Γ i) ⟨ordCells[k].face, hfk⟩ outerF ∧ emb.eEmb e ∈ ordCells[k].edges)) := by
  classical
  intro arcChoice_c
  have hord_f_lt : ∀ k : Fin ordCells.length, ordCells[k].face < M_c.F := fun k =>
    (hR_host.2.2.2.2.1 ordCells[k] (List.mem_cons_of_mem c_ctr (List.getElem_mem k.2))).2.2.2.1
  have hshrunk_sfs : ∀ (i : Fin s_c) (k : Fin ordCells.length) (target : Fin M_c.F),
      T_c.map.SameFaceSide (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))
        (T_c.shrunkFace arcChoice_c ⟨k.1 + 1, by omega⟩) (liftF target) ↔
      M_c.SameFaceSide (Γ i) ⟨ordCells[k].face, hord_f_lt k⟩ target := by
    intro i k target
    have hfb := (Map.sameFaceSide_iff_of_onCycle_iff (hOnCycle_eq i) _ _).mpr (hshrunk_faceA (Γ i) k (hord_f_lt k))
    exact ⟨fun h => (hSFS_eq i _ target).mp (Relation.EqvGen.trans _ _ _ hfb.symm h),
      fun h => Relation.EqvGen.trans _ _ _ hfb ((hSFS_eq i _ target).mpr h)⟩
  have htrack_iff : ∀ (i : Fin s_c) (u : ℕ), u < S_c.graph.n →
      (u ∈ T_c.trackNodes (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i)) ↔
        emb.vEmb u ∈ (D i).verts ∧ M_c.IsNode (emb.vEmb u)) := by
    intro i u hu
    have hlab_ft := (T_c.fullTrace_labs hR_c (hN_c.grounded i) (hN_c.avoids_center i)).1
    constructor
    · rintro ⟨c, hc, hlc⟩
      have hsome : some u ∈ (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i)).map T_c.map.lab :=
        List.mem_map.mpr ⟨c, hc, hlc⟩
      rw [hlab_ft, List.mem_map] at hsome
      obtain ⟨u', hu', heq⟩ := hsome
      have hu_eq : u' = u := Option.some.inj heq
      subst hu_eq
      unfold Rendition.cycleNodes at hu'
      rw [hCc_eq i, List.mem_filter] at hu'
      obtain ⟨v, hvD, rfl⟩ := List.mem_map.mp hu'.1
      have hv_eq : emb.vEmb (vInv v) = v := (hv_right v (hD_V i v hvD)).1
      rw [hv_eq]
      exact ⟨hvD, (hnode_pull v (hD_V i v hvD)).mp (of_decide_eq_true hu'.2)⟩
    · rintro ⟨hvD, hvn⟩
      have hu_eq : vInv (emb.vEmb u) = u := hv_left u hu
      have hu_cn : u ∈ Rendition.cycleNodes R_c (C_c i) := by
        unfold Rendition.cycleNodes
        rw [hCc_eq i, List.mem_filter]
        exact ⟨hu_eq ▸ List.mem_map_of_mem hvD,
          decide_eq_true (hu_eq ▸ (hnode_pull _ (hD_V i _ hvD)).mpr hvn)⟩
      have hsome : some u ∈ (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i)).map T_c.map.lab := by
        rw [hlab_ft]; exact List.mem_map_of_mem hu_cn
      obtain ⟨c, hc, hlc⟩ := List.mem_map.mp hsome
      exact ⟨c, hc, hlc⟩
  have hnode_sfs_iff : ∀ (i : Fin s_c) (u : ℕ) (hu : u < S_c.graph.n) (target : Fin M_c.F),
      ¬ (emb.vEmb u ∈ (D i).verts ∧ M_c.IsNode (emb.vEmb u)) →
      ((∃ z : Fin T_c.map.F, T_c.map.lab z = some u ∧
          T_c.map.SameFaceSide (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i)) z (liftF target)) ↔
        ∃ z : Fin M_c.F, M_c.lab z = some (emb.vEmb u) ∧ M_c.SameFaceSide (Γ i) z target) := by
    intro i u hu target hnot_on
    have hnot_tr : ∀ c ∈ T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i), T_c.map.lab c ≠ some u :=
      fun c hc hl => hnot_on ((htrack_iff i u hu).mp ⟨c, hc, hl⟩)
    constructor
    · rintro ⟨z, hlz, hsfs⟩
      obtain ⟨w, v, hlv, hvu⟩ := hnode_Rc u ((T_c.isNode_iff u).mp ⟨z, hlz⟩)
      have hvV : v ∈ H_c.verts := hR_host.2.2.1 v ⟨w, hlv⟩
      have hveq : v = emb.vEmb u := by rw [← (hv_right v hvV).1, hvu]
      have hlw_tr : T_c.map.lab (liftF w) = some u := by rw [hlab_lift w, hlv, Option.map_some, hvu]
      have hzw := NodeMap.sameFaceSide_of_sameVertex_not_onCycle T_c.valid
        (T_c.fullTrace_isCycle hR_c (hN_c.grounded i) (hN_c.avoids_center i)) hnot_tr hlz hlw_tr
      exact ⟨w, hveq ▸ hlv, (hSFS_eq i w target).mp (Relation.EqvGen.trans _ _ _ hzw.symm hsfs)⟩
    · rintro ⟨w, hlw, hsfs⟩
      exact ⟨liftF w, by rw [hlab_lift w, hlw, Option.map_some, hv_left u hu], (hSFS_eq i w target).mpr hsfs⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i u hu
    constructor
    · rintro ((htr | ⟨j, hjd, huj⟩) | ⟨z, hlz, hzd⟩)
      · exact Or.inl ((htrack_iff i u hu).mp htr)
      · by_cases hj0 : j.1 = 0
        · have hget : R_c.cells[j] = R_c.cells[0]'(by omega) := by simp only [Fin.getElem_fin, hj0]
          rw [hget, hRc_cell_zero] at huj
          obtain ⟨v, hv, hvu⟩ := List.mem_map.mp huj
          have hvV := (hR_host.2.2.2.2.1 c_ctr List.mem_cons_self).2.2.1 v hv
          exact Or.inr (Or.inl (by rw [← hvu, (hv_right v hvV).1]; exact hv))
        · let k : Fin ordCells.length := ⟨j.1 - 1, by omega⟩
          have hj_eq : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
          rw [hj_eq] at hjd huj
          simp only [Fin.getElem_fin] at huj
          rw [hRc_cell_succ k, List.mem_map] at huj
          obtain ⟨v, hv, hvu⟩ := huj
          have hvV := (hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.2.1 v hv
          exact Or.inr (Or.inr (Or.inl ⟨k, hord_f_lt k, (hshrunk_sfs i k centerF).mp (hctr_eq ▸ hjd),
            by rw [← hvu, (hv_right v hvV).1]; exact hv⟩))
      · by_cases hon : emb.vEmb u ∈ (D i).verts ∧ M_c.IsNode (emb.vEmb u)
        · exact Or.inl hon
        · exact Or.inr (Or.inr (Or.inr ((hnode_sfs_iff i u hu centerF hon).mp ⟨z, hlz, hctr_eq ▸ hzd⟩)))
    · rintro (hon | hctr | ⟨k, hfk, hsfs, hv⟩ | ⟨z, hlz, hsfs⟩)
      · exact Or.inl (Or.inl ((htrack_iff i u hu).mpr hon))
      · refine Or.inl (Or.inr ⟨⟨0, by omega⟩, ?_, ?_⟩)
        · simp [TracedMap.onDiskSide, TracedMap.shrunkFace, hRc_center]; exact Relation.EqvGen.refl _
        · simp only [Fin.getElem_fin]; rw [hRc_cell_zero]; exact hv_left u hu ▸ List.mem_map_of_mem hctr
      · refine Or.inl (Or.inr ⟨⟨k.1 + 1, by omega⟩, ?_, ?_⟩)
        · change T_c.map.SameFaceSide _ _ T_c.centerFlag; rw [hctr_eq]; exact (hshrunk_sfs i k centerF).mpr hsfs
        · simp only [Fin.getElem_fin]; rw [hRc_cell_succ k]; exact hv_left u hu ▸ List.mem_map_of_mem hv
      · refine Or.inr ⟨liftF z, by rw [hlab_lift z, hlz, Option.map_some, hv_left u hu], ?_⟩
        change T_c.map.SameFaceSide _ _ T_c.centerFlag; rw [hctr_eq]; exact (hSFS_eq i z centerF).mpr hsfs
  · intro i u hu
    constructor
    · rintro ((htr | ⟨j, hjo, huj⟩) | ⟨z, hlz, hzo⟩)
      · exact Or.inl ((htrack_iff i u hu).mp htr)
      · by_cases hj0 : j.1 = 0
        · have hsf : T_c.shrunkFace arcChoice_c j = T_c.centerFlag := by
            unfold TracedMap.shrunkFace; rw [dite_eq_left (hj0.trans hRc_center.symm)]
          rw [hsf] at hjo; exact (hN_c.separates i hjo).elim
        · let k : Fin ordCells.length := ⟨j.1 - 1, by omega⟩
          have hj_eq : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
          rw [hj_eq] at hjo huj
          simp only [Fin.getElem_fin] at huj
          rw [hRc_cell_succ k, List.mem_map] at huj
          obtain ⟨v, hv, hvu⟩ := huj
          have hvV := (hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.2.1 v hv
          exact Or.inr (Or.inl ⟨k, hord_f_lt k, (hshrunk_sfs i k outerF).mp (houter_eq ▸ hjo),
            by rw [← hvu, (hv_right v hvV).1]; exact hv⟩)
      · by_cases hon : emb.vEmb u ∈ (D i).verts ∧ M_c.IsNode (emb.vEmb u)
        · exact Or.inl hon
        · exact Or.inr (Or.inr ((hnode_sfs_iff i u hu outerF hon).mp ⟨z, hlz, houter_eq ▸ hzo⟩))
    · rintro (hon | ⟨k, hfk, hsfs, hv⟩ | ⟨z, hlz, hsfs⟩)
      · exact Or.inl (Or.inl ((htrack_iff i u hu).mpr hon))
      · refine Or.inl (Or.inr ⟨⟨k.1 + 1, by omega⟩, ?_, ?_⟩)
        · change T_c.map.SameFaceSide _ _ T_c.outerFlag; rw [houter_eq]; exact (hshrunk_sfs i k outerF).mpr hsfs
        · simp only [Fin.getElem_fin]; rw [hRc_cell_succ k]; exact hv_left u hu ▸ List.mem_map_of_mem hv
      · refine Or.inr ⟨liftF z, by rw [hlab_lift z, hlz, Option.map_some, hv_left u hu], ?_⟩
        change T_c.map.SameFaceSide _ _ T_c.outerFlag; rw [houter_eq]; exact (hSFS_eq i z outerF).mpr hsfs
  · intro i e he
    constructor
    · rintro ⟨j, hjd, hej⟩
      by_cases hj0 : j.1 = 0
      · have hget : R_c.cells[j] = R_c.cells[0]'(by omega) := by simp only [Fin.getElem_fin, hj0]
        rw [hget, hRc_cell_zero, List.mem_map] at hej
        obtain ⟨e0, he0, he0_eq⟩ := hej
        have he0E := (hR_host.2.2.2.2.2.2.2.1 c_ctr List.mem_cons_self e0 he0).2.1
        exact Or.inl (by rw [← he0_eq, (he_right e0 he0E).1]; exact he0)
      · let k : Fin ordCells.length := ⟨j.1 - 1, by omega⟩
        have hj_eq : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [hj_eq] at hjd hej
        simp only [Fin.getElem_fin] at hej
        rw [hRc_cell_succ k, List.mem_map] at hej
        obtain ⟨e0, he0, he0_eq⟩ := hej
        have he0E := (hR_host.2.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2)) e0 he0).2.1
        exact Or.inr ⟨k, hord_f_lt k, (hshrunk_sfs i k centerF).mp (hctr_eq ▸ hjd),
          by rw [← he0_eq, (he_right e0 he0E).1]; exact he0⟩
    · rintro (hctr | ⟨k, hfk, hsfs, hek⟩)
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · simp [TracedMap.onDiskSide, TracedMap.shrunkFace, hRc_center]; exact Relation.EqvGen.refl _
        · simp only [Fin.getElem_fin]; rw [hRc_cell_zero]; exact he_left e he ▸ List.mem_map_of_mem hctr
      · refine ⟨⟨k.1 + 1, by omega⟩, ?_, ?_⟩
        · change T_c.map.SameFaceSide _ _ T_c.centerFlag; rw [hctr_eq]; exact (hshrunk_sfs i k centerF).mpr hsfs
        · simp only [Fin.getElem_fin]; rw [hRc_cell_succ k]; exact he_left e he ▸ List.mem_map_of_mem hek
  · intro i e he
    constructor
    · rintro ⟨j, hjo, hej⟩
      by_cases hj0 : j.1 = 0
      · have hsf : T_c.shrunkFace arcChoice_c j = T_c.centerFlag := by
          unfold TracedMap.shrunkFace; rw [dite_eq_left (hj0.trans hRc_center.symm)]
        rw [hsf] at hjo; exact (hN_c.separates i hjo).elim
      · let k : Fin ordCells.length := ⟨j.1 - 1, by omega⟩
        have hj_eq : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [hj_eq] at hjo hej
        simp only [Fin.getElem_fin] at hej
        rw [hRc_cell_succ k, List.mem_map] at hej
        obtain ⟨e0, he0, he0_eq⟩ := hej
        have he0E := (hR_host.2.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2)) e0 he0).2.1
        exact ⟨k, hord_f_lt k, (hshrunk_sfs i k outerF).mp (houter_eq ▸ hjo),
          by rw [← he0_eq, (he_right e0 he0E).1]; exact he0⟩
    · rintro ⟨k, hfk, hsfs, hek⟩
      refine ⟨⟨k.1 + 1, by omega⟩, ?_, ?_⟩
      · change T_c.map.SameFaceSide _ _ T_c.outerFlag; rw [houter_eq]; exact (hshrunk_sfs i k outerF).mpr hsfs
      · simp only [Fin.getElem_fin]; rw [hRc_cell_succ k]; exact he_left e he ▸ List.mem_map_of_mem hek

/-- Step 3 of `buildChildCylinder`: assemble `T_c.IsNest hR_c C_c` and the `OnCycle` / `SameFaceSide`
correspondences between `T_c.fullTrace` and `Γ i`. -/
private theorem childCylinder_nest_aux {G : Graph} {H_c : Subgraph} {Ω_c : List ℕ}
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (isInt : Fin ordCells.length → Bool)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k])
    {S_c : Society} {emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c}
    (hS_c : S_c.IsValid) {vInv eInv : ℕ → ℕ}
    (hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n)
    (he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m)
    {R_c : Rendition} (hR_c : R_c.IsRendition S_c) (hCyl_c : R_c.IsCylindrical)
    (hRc_center : R_c.center = 0)
    (hRc_len : R_c.cells.length = 1 + ordCells.length)
    (hRc_cell_zero : ∀ h0 : 0 < R_c.cells.length,
      R_c.cells[0]'h0 = ⟨c_ctr.ports.map vInv, c_ctr.verts.map vInv, c_ctr.edges.map eInv, c_ctr.face⟩)
    (hRc_cell_succ : ∀ k : Fin ordCells.length,
      R_c.cells[k.1 + 1]'(by omega) =
        ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩)
    (T_c : TracedMap S_c R_c) (liftF : Fin M_c.F → Fin T_c.map.F)
    (hMtr_se : ∀ a b : Fin M_c.F, T_c.map.SameEdge (liftF a) (liftF b) ↔ M_c.SameEdge a b)
    (hctr_eq : T_c.centerFlag = liftF centerF)
    (houter_eq : T_c.outerFlag = liftF outerF)
    (hnode_pull : ∀ v ∈ H_c.verts, R_c.map.IsNode (vInv v) ↔ M_c.IsNode v)
    (hMtr_sfs : ∀ (Γ : List (Fin M_c.F)) (a b : Fin M_c.F),
      T_c.map.SameFaceSide (Γ.map liftF) (liftF a) (liftF b) ↔ M_c.SameFaceSide Γ a b)
    (hchord_int : ∀ (j : Fin R_c.cells.length) (hj : j.1 ≠ R_c.center)
      (hk : isInt ⟨j.1 - 1, by omega⟩ = true) (a b : ℕ),
      (T_c.cellData j hj).chord a b = liftF ((intRef ⟨j.1 - 1, by omega⟩ hk).chord (emb.vEmb a) (emb.vEmb b)))
    {s_c : ℕ} (D : Fin s_c → Cycle) (Γ : Fin s_c → List (Fin M_c.F))
    (hD_cyc : ∀ i : Fin s_c, (D i).IsCycleIn G ∧
      (∀ v ∈ (D i).verts, v ∈ H_c.verts) ∧ (∀ e ∈ (D i).edges, e ∈ H_c.edges))
    (hD_disj : ∀ i j : Fin s_c, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts})
    (hD_avoids_ctr : ∀ i : Fin s_c, ∀ e ∈ (D i).edges, e ∉ c_ctr.edges)
    (hD_two_cells : ∀ i : Fin s_c, ∃ k₁ k₂ : Fin ordCells.length, k₁ ≠ k₂ ∧
      (∃ e ∈ (D i).edges, e ∈ ordCells[k₁].edges) ∧ (∃ e ∈ (D i).edges, e ∈ ordCells[k₂].edges))
    (hD_int_cells : ∀ i : Fin s_c, ∀ k : Fin ordCells.length,
      (∃ e ∈ (D i).edges, e ∈ ordCells[k].edges) → isInt k = true)
    (hΓ_cyc : ∀ i : Fin s_c, M_c.IsCycle (Γ i))
    (hΓ_lab_some : ∀ i : Fin s_c, ∀ c ∈ Γ i, ∃ v, M_c.lab c = some v)
    (hΓ_nodes : ∀ i : Fin s_c, ∀ v, (∃ c ∈ Γ i, M_c.lab c = some v) ↔ v ∈ (D i).verts ∧ M_c.IsNode v)
    (hΓ_sep : ∀ i : Fin s_c, ¬ M_c.SameFaceSide (Γ i) centerF outerF)
    (hΓ_nested : ∀ i j : Fin s_c, i < j → ∀ c ∈ Γ i, M_c.SameFaceSide (Γ j) c centerF)
    (hΓ_match : ∀ i : Fin s_c, ∀ (a b : Fin (D i).verts.length), a ≠ b →
      M_c.IsNode (D i).verts[a] → M_c.IsNode (D i).verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (D i).verts.length - a.1) →
        ¬ M_c.IsNode ((D i).verts[(a.1 + d) % (D i).verts.length]'(Nat.mod_lt _ (hD_cyc i).1.1))) →
      ∀ (k : Fin ordCells.length) (hk : isInt k = true),
        (D i).edges[a.1]'((hD_cyc i).1.2.1.symm ▸ a.2) ∈ ordCells[k].edges →
        M_c.OnCycle (Γ i) ((intRef k hk).chord (D i).verts[a] (D i).verts[b])) :
    ∃ (C_c : Fin s_c → Cycle) (hN_c : T_c.IsNest hR_c C_c),
      (∀ i : Fin s_c, C_c i = pullCycle vInv eInv (D i)) ∧
      (∀ i : Fin s_c, ∀ z : Fin T_c.map.F,
        T_c.map.OnCycle (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i)) z ↔
        T_c.map.OnCycle ((Γ i).map liftF) z) ∧
      (∀ (i : Fin s_c) (a b : Fin M_c.F),
        T_c.map.SameFaceSide (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i)) (liftF a) (liftF b) ↔
        M_c.SameFaceSide (Γ i) a b) := by
  classical
  let C_c : Fin s_c → Cycle := fun i => pullCycle vInv eInv (D i)
  have hCc_cyc : ∀ i : Fin s_c, (C_c i).IsCycleIn S_c.graph := fun i =>
    pullCycle_isCycleIn emb hS_c hv_right he_right (hD_cyc i).1 (hD_cyc i).2.1 (hD_cyc i).2.2
  have hCc_avoids : ∀ i : Fin s_c, Rendition.AvoidsCenter R_c (C_c i) := fun i h0 e he hec => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    have hec0 : eInv e0 ∈ (R_c.cells[0]'(by omega)).edges := by simpa [hRc_center] using hec
    rw [hRc_cell_zero] at hec0
    obtain ⟨e1, he1, heq⟩ := List.mem_map.mp hec0
    have he1E : e1 ∈ H_c.edges := (hR_host.2.2.2.2.2.2.2.1 c_ctr List.mem_cons_self e1 he1).2.1
    have hEq : e0 = e1 := by rw [← (he_right e0 ((hD_cyc i).2.2 e0 he0)).1, ← (he_right e1 he1E).1, heq]
    exact hD_avoids_ctr i e0 he0 (hEq ▸ he1)
  have hCc_grounded : ∀ i : Fin s_c, Rendition.IsGrounded S_c R_c (C_c i) := fun i => by
    refine ⟨hCc_cyc i, fun e he c hc hec => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hj0 : j = 0
      · subst hj0; exact (hCc_avoids i (by omega) e he (by simpa [hRc_center] using hec)).elim
      · exact hCyl_c.2 ⟨j, hj⟩ (by rw [hRc_center]; exact hj0)
    · obtain ⟨k₁, k₂, hkne, ⟨e₁, he₁D, he₁k⟩, ⟨e₂, he₂D, he₂k⟩⟩ := hD_two_cells i
      refine ⟨⟨k₁.1 + 1, by omega⟩, ⟨k₂.1 + 1, by omega⟩,
        fun h => hkne (Fin.ext (Nat.succ.inj (congrArg Fin.val h))),
        ⟨eInv e₁, List.mem_map_of_mem he₁D, by simp only [Fin.getElem_fin]; rw [hRc_cell_succ k₁]; exact List.mem_map_of_mem he₁k⟩,
        ⟨eInv e₂, List.mem_map_of_mem he₂D, by simp only [Fin.getElem_fin]; rw [hRc_cell_succ k₂]; exact List.mem_map_of_mem he₂k⟩⟩
  have hOnCycle_eq : ∀ i : Fin s_c, ∀ z : Fin T_c.map.F,
      T_c.map.OnCycle (T_c.fullTrace hR_c (hCc_grounded i) (hCc_avoids i)) z ↔
      T_c.map.OnCycle ((Γ i).map liftF) z := fun i =>
    childCylinder_onCycle_eq_aux hv_right he_right hR_host.1 c_ctr ordCells
      (fun c hc e he => (hR_host.2.2.2.2.2.2.2.1 c (List.mem_cons_of_mem c_ctr hc) e he).2.1)
      isInt intRef hR_c hRc_center hRc_len hRc_cell_succ T_c liftF hMtr_se hchord_int
      hnode_pull (hD_cyc i) (hD_int_cells i) (hΓ_cyc i) (hΓ_lab_some i) (hΓ_nodes i) (hΓ_match i)
      (hCc_grounded i) (hCc_avoids i)
  have hSFS_eq : ∀ (i : Fin s_c) (a b : Fin M_c.F),
      T_c.map.SameFaceSide (T_c.fullTrace hR_c (hCc_grounded i) (hCc_avoids i)) (liftF a) (liftF b) ↔
      M_c.SameFaceSide (Γ i) a b := fun i a b =>
    (Map.sameFaceSide_iff_of_onCycle_iff (hOnCycle_eq i) (liftF a) (liftF b)).trans (hMtr_sfs (Γ i) a b)
  have hN_c : T_c.IsNest hR_c C_c := {
    grounded := hCc_grounded
    avoids_center := hCc_avoids
    disjoint := fun i j hij => by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hu1
      obtain ⟨v₂, hv₂, heq⟩ := List.mem_map.mp hu2
      have hveq : v₁ = v₂ := by
        rw [← (hv_right v₁ ((hD_cyc i).2.1 v₁ hv₁)).1, ← (hv_right v₂ ((hD_cyc j).2.1 v₂ hv₂)).1, heq.symm]
      exact Set.disjoint_left.mp (hD_disj i j hij) hv₁ (hveq ▸ hv₂)
    separates := fun i h => hΓ_sep i ((hSFS_eq i centerF outerF).mp (hctr_eq ▸ houter_eq ▸ h))
    nested := fun i j hij c hc => by
      obtain ⟨d, hd, hse⟩ := (hOnCycle_eq i c).mp ⟨c, hc, T_c.map.toMap.sameEdge_refl c⟩
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
      have hnot_j : ¬ T_c.map.OnCycle (T_c.fullTrace hR_c (hCc_grounded j) (hCc_avoids j)) (liftF d0) := by
        intro hon
        obtain ⟨e, he, hse_e⟩ := hon
        have hdisj_ft := T_c.fullTrace_disjoint hR_c (hCc_grounded i) (hCc_avoids i)
          (hCc_grounded j) (hCc_avoids j) (by
            rw [Set.disjoint_left]; intro u hu1 hu2
            obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hu1
            obtain ⟨v₂, hv₂, heq⟩ := List.mem_map.mp hu2
            have hveq : v₁ = v₂ := by
              rw [← (hv_right v₁ ((hD_cyc i).2.1 v₁ hv₁)).1, ← (hv_right v₂ ((hD_cyc j).2.1 v₂ hv₂)).1, heq.symm]
            exact Set.disjoint_left.mp (hD_disj i j (ne_of_lt hij)) hv₁ (hveq ▸ hv₂))
        exact (hdisj_ft.2 c hc e he) (hse.symm.trans hse_e.symm)
      have hc_d0 : T_c.map.SameFaceSide (T_c.fullTrace hR_c (hCc_grounded j) (hCc_avoids j)) c (liftF d0) := by
        rcases (T_c.map.toMap.sameEdge_iff T_c.valid.1).mp hse with rfl | rfl | rfl | rfl
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_j⟩))
        · exact Relation.EqvGen.trans _ (T_c.map.t2 (liftF d0)) _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_j⟩)))
      change T_c.map.SameFaceSide _ c T_c.centerFlag
      rw [hctr_eq]
      exact Relation.EqvGen.trans _ (liftF d0) _ hc_d0 ((hSFS_eq j d0 centerF).mpr (hΓ_nested i j hij d0 hd0)) }
  exact ⟨C_c, hN_c, fun _ => rfl, hOnCycle_eq, hSFS_eq⟩


public section

/-- Bundled child cylinder produced by `buildChildCylinder`, shared by planar, crosscap, handle,
and Lemma 10.8 splits. -/
structure ChildCylinderResult {G : Graph} (H_c : Subgraph) (Ω_c : List ℕ)
    (M_c : NodeMap) (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    {s_c : ℕ} (D : Fin s_c → Cycle) (Γ : Fin s_c → List (Fin M_c.F)) where
  S_c : Society
  emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  R_c : Rendition
  hR_c : R_c.IsRendition S_c
  hCyl_c : R_c.IsCylindrical
  T_c : TracedMap S_c R_c
  arcChoice_c : Fin R_c.cells.length → Bool
  C_c : Fin s_c → Cycle
  hN_c : T_c.IsNest hR_c C_c
  hS_c : S_c.IsValid
  hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n
  he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m
  hCc_eq : ∀ i : Fin s_c, C_c i = pullCycle vInv eInv (D i)
  hinner_verts : ∀ (i : Fin s_c) (u : ℕ), u < S_c.graph.n →
    (u ∈ (T_c.innerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).verts ↔
      (emb.vEmb u ∈ (D i).verts ∧ M_c.IsNode (emb.vEmb u)) ∨
      emb.vEmb u ∈ c_ctr.verts ∨
      (∃ k : Fin ordCells.length, ∃ hfk : ordCells[k].face < M_c.F,
        M_c.SameFaceSide (Γ i) ⟨ordCells[k].face, hfk⟩ centerF ∧ emb.vEmb u ∈ ordCells[k].verts) ∨
      (∃ z : Fin M_c.F, M_c.lab z = some (emb.vEmb u) ∧ M_c.SameFaceSide (Γ i) z centerF))
  houter_verts : ∀ (i : Fin s_c) (u : ℕ), u < S_c.graph.n →
    (u ∈ (T_c.outerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).verts ↔
      (emb.vEmb u ∈ (D i).verts ∧ M_c.IsNode (emb.vEmb u)) ∨
      (∃ k : Fin ordCells.length, ∃ hfk : ordCells[k].face < M_c.F,
        M_c.SameFaceSide (Γ i) ⟨ordCells[k].face, hfk⟩ outerF ∧ emb.vEmb u ∈ ordCells[k].verts) ∨
      (∃ z : Fin M_c.F, M_c.lab z = some (emb.vEmb u) ∧ M_c.SameFaceSide (Γ i) z outerF))
  hinner_edges : ∀ (i : Fin s_c) (e : ℕ), e < S_c.graph.m →
    (e ∈ (T_c.innerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).edges ↔
      emb.eEmb e ∈ c_ctr.edges ∨
      ∃ k : Fin ordCells.length, ∃ hfk : ordCells[k].face < M_c.F,
        M_c.SameFaceSide (Γ i) ⟨ordCells[k].face, hfk⟩ centerF ∧ emb.eEmb e ∈ ordCells[k].edges)
  houter_edges : ∀ (i : Fin s_c) (e : ℕ), e < S_c.graph.m →
    (e ∈ (T_c.outerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).edges ↔
      ∃ k : Fin ordCells.length, ∃ hfk : ordCells[k].face < M_c.F,
        M_c.SameFaceSide (Γ i) ⟨ordCells[k].face, hfk⟩ outerF ∧ emb.eEmb e ∈ ordCells[k].edges)

/-- Parametric child-cylinder construction from any explicit `d : ChildTracedData`: builds
`ChildCylinderResult` using `d.S_c`, `d.emb`, `d.vInv`, `d.eInv`, `d.R_c`, `d.T_c` verbatim. -/
theorem buildChildCylinder_of_traced {G : Graph} {H_c : Subgraph}
    {Ω_c : List ℕ}
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (isInt : Fin ordCells.length → Bool)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k])
    (d : ChildTracedData (G := G) H_c Ω_c M_c outerF centerF c_ctr ordCells isInt intRef)
    {s_c : ℕ} (D : Fin s_c → Cycle) (Γ : Fin s_c → List (Fin M_c.F))
    (hD_cyc : ∀ i : Fin s_c, (D i).IsCycleIn G ∧
      (∀ v ∈ (D i).verts, v ∈ H_c.verts) ∧ (∀ e ∈ (D i).edges, e ∈ H_c.edges))
    (hD_disj : ∀ i j : Fin s_c, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts})
    (hD_avoids_ctr : ∀ i : Fin s_c, ∀ e ∈ (D i).edges, e ∉ c_ctr.edges)
    (hD_two_cells : ∀ i : Fin s_c, ∃ k₁ k₂ : Fin ordCells.length, k₁ ≠ k₂ ∧
      (∃ e ∈ (D i).edges, e ∈ ordCells[k₁].edges) ∧ (∃ e ∈ (D i).edges, e ∈ ordCells[k₂].edges))
    (hD_int_cells : ∀ i : Fin s_c, ∀ k : Fin ordCells.length,
      (∃ e ∈ (D i).edges, e ∈ ordCells[k].edges) → isInt k = true)
    (hΓ_cyc : ∀ i : Fin s_c, M_c.IsCycle (Γ i))
    (hΓ_lab_some : ∀ i : Fin s_c, ∀ c ∈ Γ i, ∃ v, M_c.lab c = some v)
    (hΓ_nodes : ∀ i : Fin s_c, ∀ v, (∃ c ∈ Γ i, M_c.lab c = some v) ↔ v ∈ (D i).verts ∧ M_c.IsNode v)
    (hΓ_sep : ∀ i : Fin s_c, ¬ M_c.SameFaceSide (Γ i) centerF outerF)
    (hΓ_nested : ∀ i j : Fin s_c, i < j → ∀ c ∈ Γ i, M_c.SameFaceSide (Γ j) c centerF)
    (hΓ_match : ∀ i : Fin s_c, ∀ (a b : Fin (D i).verts.length), a ≠ b →
      M_c.IsNode (D i).verts[a] → M_c.IsNode (D i).verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (D i).verts.length - a.1) →
        ¬ M_c.IsNode ((D i).verts[(a.1 + d) % (D i).verts.length]'(Nat.mod_lt _ (hD_cyc i).1.1))) →
      ∀ (k : Fin ordCells.length) (hk : isInt k = true),
        (D i).edges[a.1]'((hD_cyc i).1.2.1.symm ▸ a.2) ∈ ordCells[k].edges →
        M_c.OnCycle (Γ i) ((intRef k hk).chord (D i).verts[a] (D i).verts[b])) :
    ∃ res : ChildCylinderResult (G := G) H_c Ω_c M_c outerF centerF c_ctr ordCells D Γ,
      res.S_c = d.S_c ∧ res.vInv = d.vInv ∧ res.eInv = d.eInv ∧
      res.R_c = d.R_c ∧ res.T_c.map = d.T_c.map := by
  classical
  let liftF (z : Fin M_c.F) : Fin d.T_c.map.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 d.hF_tr⟩
  obtain ⟨C_c, hN_c, hCc_eq, hOnCycle_eq, hSFS_eq⟩ :=
    childCylinder_nest_aux outerF centerF c_ctr ordCells hR_host isInt intRef d.hS_c d.hv_right d.he_right
      d.hR_c d.hCyl_c d.hRc_center d.hRc_len d.hRc_cell_zero d.hRc_cell_succ d.T_c liftF d.hMtr_se d.hctr_eq d.houter_eq
      d.hnode_pull d.hMtr_sfs d.hchord_int D Γ hD_cyc hD_disj hD_avoids_ctr hD_two_cells hD_int_cells
      hΓ_cyc hΓ_lab_some hΓ_nodes hΓ_sep hΓ_nested hΓ_match
  obtain ⟨hIV, hOV, hIE, hOE⟩ :=
    childCylinder_subgraphs_aux outerF centerF c_ctr ordCells hR_host d.hv_left d.hv_right d.he_left d.he_right
      d.hR_c d.hRc_center d.hRc_len d.hRc_cell_zero d.hRc_cell_succ d.T_c liftF d.hlab_lift d.hctr_eq d.houter_eq
      d.hnode_pull d.hnode_Rc d.hshrunk_faceA D Γ (fun i => (hD_cyc i).2.1) C_c hCc_eq hN_c hOnCycle_eq hSFS_eq
  exact ⟨⟨d.S_c, d.emb, d.vInv, d.eInv, d.R_c, d.hR_c, d.hCyl_c, d.T_c, fun _ => false, C_c, hN_c,
    d.hS_c, d.hv_left, d.hv_right, d.he_left, d.he_right, hCc_eq, hIV, hOV, hIE, hOE⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Bundled child-cylinder construction shared by planar, crosscap, handle, and Lemma 10.8 splits:
given a sphere `NodeMap` `M_c` realizing a valid cylindrical rendition on `(H_c, Ω_c)` with
already-refined interior cells (`isInt k = true`) and unrefined 2-terminal boundary cells
(`isInt k = false`), plus `s_c` nested simple cycles `D i` traced through the interior cells by
`Γ i`, compacts `(H_c, Ω_c)` to a standalone valid society `S_c`, refines the boundary 2-terminal
cells via `refineTwoPortList`, constructs `(R_c, T_c, arcChoice_c, C_c, hN_c)`, and certifies exact
`innerSubgraph` / `outerSubgraph` correspondence for every cycle `i : Fin s_c`. -/
theorem buildChildCylinder {G : Graph} {H_c : Subgraph} (hH_c : H_c.IsSubgraphOf G)
    {Ω_c : List ℕ} (hΩ_nd : Ω_c.Nodup) (hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts)
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hc_ctr_face : c_ctr.face = centerF.1)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (hord_le3 : ∀ c ∈ ordCells, c.ports.length ≤ 3)
    (isInt : Fin ordCells.length → Bool)
    (hbdry_two : ∀ k : Fin ordCells.length, isInt k = false → ordCells[k].ports.length = 2)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k])
    (hint_faceA : ∀ (k : Fin ordCells.length) (hk : isInt k = true) (hfk : ordCells[k].face < M_c.F),
      M_c.SameFace (intRef k hk).faceA ⟨ordCells[k].face, hfk⟩)
    (hint_ne_outer : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA outerF ∧ ¬ M_c.SameFace (intRef k hk).faceB outerF)
    (hint_ne_center : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA centerF ∧ ¬ M_c.SameFace (intRef k hk).faceB centerF)
    (hint_ne_bdry : ∀ (k : Fin ordCells.length) (hk : isInt k = true)
      (j : Fin ordCells.length), isInt j = false → ∀ (hj : ordCells[j].face < M_c.F),
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceA ∧
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceB)
    (hint_faces_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceB ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceB)
    (hint_chords_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
      ∀ a ∈ ordCells[k₁].ports, ∀ b ∈ ordCells[k₁].ports, a ≠ b →
      ∀ a' ∈ ordCells[k₂].ports, ∀ b' ∈ ordCells[k₂].ports, a' ≠ b' →
        ¬ M_c.SameEdge ((intRef k₁ hk₁).chord a b) ((intRef k₂ hk₂).chord a' b'))
    {s_c : ℕ} (D : Fin s_c → Cycle) (Γ : Fin s_c → List (Fin M_c.F))
    (hD_cyc : ∀ i : Fin s_c, (D i).IsCycleIn G ∧
      (∀ v ∈ (D i).verts, v ∈ H_c.verts) ∧ (∀ e ∈ (D i).edges, e ∈ H_c.edges))
    (hD_disj : ∀ i j : Fin s_c, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts})
    (hD_avoids_ctr : ∀ i : Fin s_c, ∀ e ∈ (D i).edges, e ∉ c_ctr.edges)
    (hD_two_cells : ∀ i : Fin s_c, ∃ k₁ k₂ : Fin ordCells.length, k₁ ≠ k₂ ∧
      (∃ e ∈ (D i).edges, e ∈ ordCells[k₁].edges) ∧ (∃ e ∈ (D i).edges, e ∈ ordCells[k₂].edges))
    (hD_int_cells : ∀ i : Fin s_c, ∀ k : Fin ordCells.length,
      (∃ e ∈ (D i).edges, e ∈ ordCells[k].edges) → isInt k = true)
    (hΓ_cyc : ∀ i : Fin s_c, M_c.IsCycle (Γ i))
    (hΓ_lab_some : ∀ i : Fin s_c, ∀ c ∈ Γ i, ∃ v, M_c.lab c = some v)
    (hΓ_nodes : ∀ i : Fin s_c, ∀ v, (∃ c ∈ Γ i, M_c.lab c = some v) ↔ v ∈ (D i).verts ∧ M_c.IsNode v)
    (hΓ_sep : ∀ i : Fin s_c, ¬ M_c.SameFaceSide (Γ i) centerF outerF)
    (hΓ_nested : ∀ i j : Fin s_c, i < j → ∀ c ∈ Γ i, M_c.SameFaceSide (Γ j) c centerF)
    (hΓ_match : ∀ i : Fin s_c, ∀ (a b : Fin (D i).verts.length), a ≠ b →
      M_c.IsNode (D i).verts[a] → M_c.IsNode (D i).verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (D i).verts.length - a.1) →
        ¬ M_c.IsNode ((D i).verts[(a.1 + d) % (D i).verts.length]'(Nat.mod_lt _ (hD_cyc i).1.1))) →
      ∀ (k : Fin ordCells.length) (hk : isInt k = true),
        (D i).edges[a.1]'((hD_cyc i).1.2.1.symm ▸ a.2) ∈ ordCells[k].edges →
        M_c.OnCycle (Γ i) ((intRef k hk).chord (D i).verts[a] (D i).verts[b])) :
    Nonempty (ChildCylinderResult (G := G) H_c Ω_c M_c outerF centerF c_ctr ordCells D Γ) := by
  obtain ⟨d⟩ :=
    buildChildTraced hH_c hΩ_nd hΩ_sub outerF centerF c_ctr ordCells hc_ctr_face hR_host hord_le3
      isInt hbdry_two intRef hint_faceA hint_ne_outer hint_ne_center hint_ne_bdry hint_faces_disj hint_chords_disj
  obtain ⟨res, _⟩ :=
    buildChildCylinder_of_traced outerF centerF c_ctr ordCells hR_host isInt intRef d D Γ
      hD_cyc hD_disj hD_avoids_ctr hD_two_cells hD_int_cells hΓ_cyc hΓ_lab_some hΓ_nodes hΓ_sep hΓ_nested hΓ_match
  exact ⟨res⟩


end

end MinorDecomp
