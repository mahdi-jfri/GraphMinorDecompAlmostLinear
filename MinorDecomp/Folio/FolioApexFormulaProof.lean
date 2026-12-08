/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexFormulaSound
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Soundness and Completeness of the apex-or-folio step's Dynamic MSO₂ Formula (`folioApexFormula`)

This file proves the completeness of `irrelevantSiteFormula` and combines it with
`irrelevantSiteFormula_sound` (`FolioApexFormulaSound.lean`) and `apexGridDynFormula_satisfies_iff`
(`FolioApexGridQuery.lean`) to establish `folioApexFormula_sound` and `folioApexFormula_complete`
for **the apex-or-folio step of Lemma 14.1**.
-/

namespace MinorDecomp

open Dyn

namespace FolioApexMso

/-! ## Section 4: Completeness of `irrelevantSiteFormula` -/

set_option maxHeartbeats 2000000 in
private lemma folioApexComplete_wall {Q : Graph} (hQ : Q.IsValid)
    {X A_wall SPer SCompInt SComp : Finset ℕ}
    {a y kApex q η M_snap N h nv ne vWallBase vScr vsScr : ℕ} {C : ColoredGraph (a + 1)}
    (hN_eq : N = 8 * (q + 2)) (hh_eq : h = 3 * N + 16)
    (hnv_eq : nv = (folioApexWallCoords h).length) (hne_eq : ne = (folioApexWallEdges h).length)
    (hvWall_eq : vWallBase = 1 + kApex)
    (hvScr_eq : vScr = vWallBase + nv + M_snap + η)
    (hvsScr_eq : vsScr = 8 + ne + N * N + (M_snap + η))
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    (hcolY : C.color ⟨a, Nat.lt_succ_self a⟩ = {y})
    (havoid_iff : ∀ v : ℕ, (∀ c : Fin (a + 1), v ∉ C.color ⟨c.1, lt_of_lt_of_le c.2 le_rfl⟩) ↔ v ∉ insert y X)
    (W : Wall (deleteVertsGraph Q (insert y X ∪ A_wall)) h h)
    (hW_flat : W.IsFlat) (hW_noY : ∀ v ∈ W.compassVerts, ¬ Q.adj.Adj y v)
    (hcomp_clean : ∀ v ∈ W.compassVerts, v ∉ insert y X ∪ A_wall)
    (hGc_adj_iff : ∀ u v, (deleteVertsGraph Q (insert y X ∪ A_wall)).adj.Adj u v ↔
      C.adj.Adj u v ∧ u ∉ insert y X ∪ A_wall ∧ v ∉ insert y X ∪ A_wall)
    {fWall : Fin nv → ℕ} (hfWall_inj : Function.Injective fWall)
    (hfWall_eq : ∀ i : Fin nv, fWall i =
      W.subdiv.vertMap (gridVertex (2 * h) ((folioApexWallCoords h).getD i.1 (0, 0)).1 ((folioApexWallCoords h).getD i.1 (0, 0)).2))
    {he1_of : ∀ k : Fin ne, ((folioApexWallEdges h).getD k.1 (0, 0)).1 < nv}
    {he2_of : ∀ k : Fin ne, ((folioApexWallEdges h).getD k.1 (0, 0)).2 < nv}
    {wCOf : ∀ k : Fin ne, C.adj.Walk (fWall ⟨((folioApexWallEdges h).getD k.1 (0, 0)).1, he1_of k⟩)
      (fWall ⟨((folioApexWallEdges h).getD k.1 (0, 0)).2, he2_of k⟩)}
    (hwCOf_path : ∀ k : Fin ne, (wCOf k).IsPath)
    (hwCOf_sup : ∀ k : Fin ne, (wCOf k).support.toFinset =
      (W.subdiv.edgePath s(gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).1 (0, 0)).1
          ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).1 (0, 0)).2,
        gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).2 (0, 0)).1
          ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).2 (0, 0)).2)).verts.toFinset)
    (hwCOf_edges : ∀ k : Fin ne, (wCOf k).edges.toFinset ⊆ C.edges)
    (hfWallP_sub : ∀ k : Fin ne, (wCOf k).support.toFinset ⊆ Finset.range C.n)
    (hSPer_iff : ∀ x, x ∈ SPer ↔ x ∈ W.perimeterVerts)
    (hSComp_iff : ∀ x, x ∈ SComp ↔ x ∈ W.compassVerts)
    (hSCompInt_iff : ∀ x, x ∈ SCompInt ↔ x ∈ W.compassVerts ∧ x ∉ W.perimeterVerts)
    (hSCompInt_sub : SCompInt ⊆ Finset.range C.n)
    (hSComp_sub : SComp ⊆ Finset.range C.n)
    (hSComp_lt_G : ∀ x ∈ SComp, x < (deleteVertsGraph Q (insert y X ∪ A_wall)).n)
    (hAdj_Gc_S : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ (deleteVertsGraph Q (insert y X ∪ A_wall)).adj.Adj x y')
    {envInner : MSO2Formula.Env}
    (heVWall : ∀ i : Fin nv, envInner.vEnv (vWallBase + i.1) = fWall i)
    (heVSA : envInner.vsEnv 0 = A_wall) (heVSPer : envInner.vsEnv 1 = SPer)
    (heVSCI : envInner.vsEnv 2 = SCompInt) (heVSComp : envInner.vsEnv 3 = SComp)
    (heVSWallP : ∀ k : Fin ne, envInner.vsEnv (8 + k.1) = (wCOf k).support.toFinset)
    (heESWallE : ∀ k : Fin ne, envInner.esEnv (0 + k.1) = (wCOf k).edges.toFinset)
    (hW_corner : ∀ j : Fin 4, envInner.vEnv (vWallBase + folioApexWallCornerIdx h j) = W.corner j)
    (hW_vInner : envInner.vEnv (vWallBase + folioApexWallInnerIdx h) = W.subdiv.vertMap (gridVertex (2 * h) 1 2)) :
    (conj ((List.range nv).flatMap fun i =>
      (List.range (nv - (i + 1))).map fun d' =>
        .neg (.vEq (vWallBase + i) (vWallBase + (i + 1 + d'))))).Sat C envInner ∧
    (conj ((List.range nv).map fun i =>
      .and (vAvoidsColors (a + 1) le_rfl (vWallBase + i)) (.neg (.vMem (vWallBase + i) 0)))).Sat C envInner ∧
    (conj ((List.range ne).map fun k =>
      let e := (folioApexWallEdges h).getD k (0, 0)
      .and (simplePathForm vScr (vScr + 1) vsScr (8 + k) (0 + k) (vWallBase + e.1) (vWallBase + e.2))
        (.and (vsAvoidsColors vScr (a + 1) le_rfl (8 + k))
          (.and (vDisjointAt vScr (8 + k) 0)
            (conj ((List.range nv).filterMap fun w =>
              if w ≠ e.1 && w ≠ e.2 then some (.neg (.vMem (vWallBase + w) (8 + k))) else none)))))).Sat C envInner ∧
    (conj ((List.range ne).flatMap fun k₁ =>
      let e₁ := (folioApexWallEdges h).getD k₁ (0, 0)
      (List.range (ne - (k₁ + 1))).map fun d' =>
        let k₂ := k₁ + 1 + d'
        let e₂ := (folioApexWallEdges h).getD k₂ (0, 0)
        .neg (.existsV vScr
          (.and (.vMem vScr (8 + k₁))
            (.and (.vMem vScr (8 + k₂))
              (.and (.neg (.vEq vScr (vWallBase + e₁.1)))
                (.and (.neg (.vEq vScr (vWallBase + e₁.2)))
                  (.and (.neg (.vEq vScr (vWallBase + e₂.1)))
                    (.neg (.vEq vScr (vWallBase + e₂.2))))))))))).Sat C envInner ∧
    (allV vScr (iffForm (.vMem vScr 1)
      (disj ((folioApexWallPerimEdgeIdxs h).map fun k => .vMem vScr (8 + k))))).Sat C envInner ∧
    (MSO2Formula.and (vsAvoidsColors vScr (a + 1) le_rfl 2)
      (.and (vDisjointAt vScr 2 0)
        (.and (vDisjointAt vScr 2 1)
          (.and (.vMem (vWallBase + folioApexWallInnerIdx h) 2)
            (.and (vConnectedAt vScr (vScr + 1) vsScr 2)
              (.neg (.existsV vScr (.existsV (vScr + 1)
                (.and (.vMem vScr 2)
                  (.and (vAvoidsColors (a + 1) le_rfl (vScr + 1))
                    (.and (.neg (.vMem (vScr + 1) 0))
                      (.and (.neg (.vMem (vScr + 1) 1))
                        (.and (.neg (.vMem (vScr + 1) 2)) (adj vScr (vScr + 1))))))))))))))).Sat C envInner ∧
    (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 3) (orForm (.vMem vScr 1) (.vMem vScr 2))))
      (.and
        (.neg (.existsV vScr (.existsV (vScr + 1)
          (.and (.vMem vScr 3) (.and (.col ⟨a, Nat.lt_succ_self a⟩ (vScr + 1)) (adj vScr (vScr + 1)))))))
        (noCrossForm vScr (vScr + 1) vsScr (vsScr + 1) (vsScr + 2) 3
          (vWallBase + folioApexWallCornerIdx h ⟨0, by decide⟩)
          (vWallBase + folioApexWallCornerIdx h ⟨1, by decide⟩)
          (vWallBase + folioApexWallCornerIdx h ⟨2, by decide⟩)
          (vWallBase + folioApexWallCornerIdx h ⟨3, by decide⟩)))).Sat C envInner := by
  classical
  have hh4 : 4 ≤ h := by wr_omega
  let G_clean := deleteVertsGraph Q (insert y X ∪ A_wall)
  have hGc_valid : G_clean.IsValid := deleteVertsGraph_isValid hQ _
  let fWallP : Fin ne → Finset ℕ := fun k => (wCOf k).support.toFinset
  let fWallE : Fin ne → Finset (Sym2 ℕ) := fun k => (wCOf k).edges.toFinset
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `wallVertsDistinct`
    rw [sat_conj']; intro φ hφ
    obtain ⟨i, hi, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hi hd'
    dsimp only [MSO2Formula.Sat]; rw [heVWall ⟨i, hi⟩, heVWall ⟨i + 1 + d', by wr_omega⟩]
    intro heq; have := congrArg Fin.val (hfWall_inj heq); dsimp at this; wr_omega
  · -- 2. `wallVertsClean`
    rw [sat_conj']; intro φ hφ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ; rw [List.mem_range] at hi
    have hmemW : fWall ⟨i, hi⟩ ∈ W.compassVerts := by
      rw [hfWall_eq ⟨i, hi⟩]
      exact W.verts_subset_compassVerts (Or.inl ⟨_, mem_elemWallVerts_iff_folioApex.mpr ⟨i, hnv_eq ▸ hi, rfl⟩, rfl⟩)
    have hcl := hcomp_clean _ hmemW
    refine ⟨?_, ?_⟩
    · rw [sat_vAvoidsColors, heVWall ⟨i, hi⟩]
      exact (havoid_iff _).mpr (fun hm => hcl (Finset.mem_union_left _ hm))
    · dsimp only [MSO2Formula.Sat]; rw [heVWall ⟨i, hi⟩, heVSA]
      exact fun hm => hcl (Finset.mem_union_right _ hm)
  · -- 3. `wallPaths`
    rw [sat_conj']; intro φ hφ
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hφ; rw [List.mem_range] at hk
    wr_set e := (folioApexWallEdges h).getD k (0, 0)
    have hsp := folioApexWallEdges_getD_spec (hne_eq ▸ hk)
    have he1_lt : e.1 < nv := he1_of ⟨k, hk⟩
    have he2_lt : e.2 < nv := he2_of ⟨k, hk⟩
    have he_lt : e.1 < e.2 := hsp.1
    have hu1 : gridVertex (2 * h) ((folioApexWallCoords h).getD e.1 (0, 0)).1 ((folioApexWallCoords h).getD e.1 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨e.1, hnv_eq ▸ he1_lt, rfl⟩
    have hu2 : gridVertex (2 * h) ((folioApexWallCoords h).getD e.2 (0, 0)).1 ((folioApexWallCoords h).getD e.2 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨e.2, hnv_eq ▸ he2_lt, rfl⟩
    have hfP_in_comp : ∀ x ∈ fWallP ⟨k, hk⟩, x ∈ W.compassVerts := fun x hx => by
      dsimp only [fWallP] at hx
      rw [hwCOf_sup ⟨k, hk⟩, List.mem_toFinset] at hx
      exact W.verts_subset_compassVerts (Or.inr ⟨_, hu1, _, hu2, hsp.2.2.2, hx⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sat_simplePathForm (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (by rw [heVSWallP ⟨k, hk⟩]; exact hfWallP_sub ⟨k, hk⟩)
        (by rw [heESWallE ⟨k, hk⟩]; exact hwCOf_edges ⟨k, hk⟩)]
      rw [heVWall ⟨e.1, he1_lt⟩, heVWall ⟨e.2, he2_lt⟩, heVSWallP ⟨k, hk⟩, heESWallE ⟨k, hk⟩]
      exact ⟨fun heq => by have := congrArg Fin.val (hfWall_inj heq); dsimp at this; wr_omega,
        wCOf ⟨k, hk⟩, hwCOf_path ⟨k, hk⟩, rfl, rfl⟩
    · rw [sat_vsAvoidsColors (by rw [heVSWallP ⟨k, hk⟩]; exact hfWallP_sub ⟨k, hk⟩), heVSWallP ⟨k, hk⟩]
      intro x hx; exact (havoid_iff x).mpr (fun hm => hcomp_clean x (hfP_in_comp x hx) (Finset.mem_union_left _ hm))
    · rw [sat_vDisjointAt (by rw [heVSWallP ⟨k, hk⟩]; exact hfWallP_sub ⟨k, hk⟩), heVSWallP ⟨k, hk⟩, heVSA, Finset.disjoint_left]
      intro x hx hm; exact hcomp_clean x (hfP_in_comp x hx) (Finset.mem_union_right _ hm)
    · rw [sat_conj']; intro ψ hψ
      obtain ⟨w, hw_r, hEq⟩ := List.mem_filterMap.mp hψ
      rw [List.mem_range] at hw_r
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq] at hEq
      obtain ⟨⟨hw1, hw2⟩, rfl⟩ := hEq
      dsimp only [MSO2Formula.Sat]; rw [heVWall ⟨w, hw_r⟩, heVSWallP ⟨k, hk⟩, hwCOf_sup ⟨k, hk⟩, List.mem_toFinset]
      intro hmem
      have hval := W.subdiv.edgePath_valid _ hu1 _ hu2 hsp.2.2.2
      have hne1 : fWall ⟨w, hw_r⟩ ≠ (W.subdiv.edgePath s(_, _)).first := fun h => by
        rcases hval.2 with ⟨hf, _⟩ | ⟨hf, _⟩
        · exact hw1 (congrArg Fin.val (hfWall_inj (h.trans (hf.trans (hfWall_eq ⟨e.1, he1_of ⟨k, hk⟩⟩).symm))))
        · exact hw2 (congrArg Fin.val (hfWall_inj (h.trans (hf.trans (hfWall_eq ⟨e.2, he2_of ⟨k, hk⟩⟩).symm))))
      have hne2 : fWall ⟨w, hw_r⟩ ≠ (W.subdiv.edgePath s(_, _)).last := fun h => by
        rcases hval.2 with ⟨_, hl⟩ | ⟨_, hl⟩
        · exact hw2 (congrArg Fin.val (hfWall_inj (h.trans (hl.trans (hfWall_eq ⟨e.2, he2_of ⟨k, hk⟩⟩).symm))))
        · exact hw1 (congrArg Fin.val (hfWall_inj (h.trans (hl.trans (hfWall_eq ⟨e.1, he1_of ⟨k, hk⟩⟩).symm))))
      have hin := (mem_inner_iff_of_path hval.1.2.1 hval.1.1 _).mpr ⟨hmem, hne1, hne2⟩
      rw [hfWall_eq ⟨w, hw_r⟩] at hin
      exact W.subdiv.inner_disjoint_verts _ hu1 _ hu2 hsp.2.2.2 _ (mem_elemWallVerts_iff_folioApex.mpr ⟨w, hnv_eq ▸ hw_r, rfl⟩) hin
  · -- 4. `wallPathsDisj`
    rw [sat_conj']; intro φ hφ
    obtain ⟨k₁, hk1, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hk1 hd'
    wr_set k₂ := k₁ + 1 + d'
    have hk2 : k₂ < ne := by wr_omega
    rintro ⟨x, _, hx1, hx2, hne11, hne12, hne21, hne22⟩
    simp only [MSO2Formula.Sat, Function.update_self,
      Function.update_of_ne (show vWallBase + ((folioApexWallEdges h).getD k₁ (0, 0)).1 ≠ vScr by have hlt : ((folioApexWallEdges h).getD k₁ (0, 0)).1 < nv := he1_of ⟨k₁, hk1⟩; wr_omega),
      Function.update_of_ne (show vWallBase + ((folioApexWallEdges h).getD k₁ (0, 0)).2 ≠ vScr by have hlt : ((folioApexWallEdges h).getD k₁ (0, 0)).2 < nv := he2_of ⟨k₁, hk1⟩; wr_omega),
      Function.update_of_ne (show vWallBase + ((folioApexWallEdges h).getD k₂ (0, 0)).1 ≠ vScr by have hlt : ((folioApexWallEdges h).getD k₂ (0, 0)).1 < nv := he1_of ⟨k₂, hk2⟩; wr_omega),
      Function.update_of_ne (show vWallBase + ((folioApexWallEdges h).getD k₂ (0, 0)).2 ≠ vScr by have hlt : ((folioApexWallEdges h).getD k₂ (0, 0)).2 < nv := he2_of ⟨k₂, hk2⟩; wr_omega)] at hx1 hx2 hne11 hne12 hne21 hne22
    rw [heVSWallP ⟨k₁, hk1⟩] at hx1
    rw [heVSWallP ⟨k₂, hk2⟩] at hx2
    rw [heVWall ⟨_, he1_of ⟨k₁, hk1⟩⟩, hfWall_eq] at hne11
    rw [heVWall ⟨_, he2_of ⟨k₁, hk1⟩⟩, hfWall_eq] at hne12
    rw [heVWall ⟨_, he1_of ⟨k₂, hk2⟩⟩, hfWall_eq] at hne21
    rw [heVWall ⟨_, he2_of ⟨k₂, hk2⟩⟩, hfWall_eq] at hne22
    rw [hwCOf_sup ⟨k₁, hk1⟩, List.mem_toFinset] at hx1
    rw [hwCOf_sup ⟨k₂, hk2⟩, List.mem_toFinset] at hx2
    have hsp1 := folioApexWallEdges_getD_spec (hne_eq ▸ hk1)
    have hsp2 := folioApexWallEdges_getD_spec (hne_eq ▸ hk2)
    have hu1a := mem_elemWallVerts_iff_folioApex.mpr ⟨_, hnv_eq ▸ he1_of ⟨k₁, hk1⟩, rfl⟩
    have hu1b := mem_elemWallVerts_iff_folioApex.mpr ⟨_, hnv_eq ▸ he2_of ⟨k₁, hk1⟩, rfl⟩
    have hu2a := mem_elemWallVerts_iff_folioApex.mpr ⟨_, hnv_eq ▸ he1_of ⟨k₂, hk2⟩, rfl⟩
    have hu2b := mem_elemWallVerts_iff_folioApex.mpr ⟨_, hnv_eq ▸ he2_of ⟨k₂, hk2⟩, rfl⟩
    have hval1 := W.subdiv.edgePath_valid _ hu1a _ hu1b hsp1.2.2.2
    have hne_f : x ≠ (W.subdiv.edgePath s(_, _)).first := fun h => by
      rcases hval1.2 with ⟨hf, _⟩ | ⟨hf, _⟩; exact hne11 (h.trans hf); exact hne12 (h.trans hf)
    have hne_l : x ≠ (W.subdiv.edgePath s(_, _)).last := fun h => by
      rcases hval1.2 with ⟨_, hl⟩ | ⟨_, hl⟩; exact hne12 (h.trans hl); exact hne11 (h.trans hl)
    have hin1 := (mem_inner_iff_of_path hval1.1.2.1 hval1.1.1 x).mpr ⟨hx1, hne_f, hne_l⟩
    have hsym_ne : s(gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k₁ (0, 0)).1 (0, 0)).1
        ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k₁ (0, 0)).1 (0, 0)).2,
      gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k₁ (0, 0)).2 (0, 0)).1
        ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k₁ (0, 0)).2 (0, 0)).2) ≠
      s(gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k₂ (0, 0)).1 (0, 0)).1
        ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k₂ (0, 0)).1 (0, 0)).2,
      gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k₂ (0, 0)).2 (0, 0)).1
        ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k₂ (0, 0)).2 (0, 0)).2) := by
      intro heq
      have he_eq : (folioApexWallEdges h).getD k₁ (0, 0) = (folioApexWallEdges h).getD k₂ (0, 0) := by
        have h1a := hsp1.1; have h1b := hsp1.2.1; have h2a := hsp2.1; have h2b := hsp2.2.1
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (folioApexWallCoords_gridVertex_inj (by wr_omega) (by wr_omega) ha)
            (folioApexWallCoords_gridVertex_inj h1b h2b hb)
        · have h1 := folioApexWallCoords_gridVertex_inj (by wr_omega) h2b ha
          have h2 := folioApexWallCoords_gridVertex_inj h1b (by wr_omega) hb
          wr_omega
      rw [List.getD_eq_getElem _ _ (hne_eq ▸ hk1), List.getD_eq_getElem _ _ (hne_eq ▸ hk2)] at he_eq
      have := (List.Nodup.getElem_inj_iff (folioApexWallEdges_nodup h)).mp he_eq; wr_omega
    exact W.subdiv.edgePath_disjoint _ hu1a _ hu1b hsp1.2.2.2 _ hu2a _ hu2b hsp2.2.2.2 hsym_ne x hin1 hx2
  · -- 5. `perDef`
    rw [sat_allV]; intro x _; rw [sat_iffForm]
    simp only [MSO2Formula.Sat, Function.update_self, heVSPer, hSPer_iff, sat_disj, List.mem_map]
    constructor
    · intro hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj_e, hmem⟩
      · obtain ⟨v, hv, hadj_e⟩ := elemWallOuterBoundary_has_perim_edge hh4 hu
        obtain ⟨k, hk, hsym⟩ := exists_folioApexWallEdge_of_adj hadj_e
        have hmem_p : k ∈ folioApexWallPerimEdgeIdxs h := mem_folioApexWallPerimEdgeIdxs_iff.mpr ⟨hk, by
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
          · exact ⟨h1.symm ▸ hv, h2.symm ▸ hu⟩⟩
        refine ⟨_, ⟨k, hmem_p, rfl⟩, ?_⟩
        dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSWallP ⟨k, hne_eq.symm ▸ hk⟩, hwCOf_sup ⟨k, hne_eq.symm ▸ hk⟩, List.mem_toFinset, hsym]
        have hval := W.subdiv.edgePath_valid u (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu)
          v (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hv) hadj_e
        rcases hval.2 with ⟨hf, _⟩ | ⟨_, hl⟩
        · rw [← hf]; exact path_first_mem hval.1.1
        · rw [← hl]; exact path_last_mem hval.1.1
      · obtain ⟨k, hk, hsym⟩ := exists_folioApexWallEdge_of_adj hadj_e
        have hmem_p : k ∈ folioApexWallPerimEdgeIdxs h := mem_folioApexWallPerimEdgeIdxs_iff.mpr ⟨hk, by
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
          · exact ⟨h1.symm ▸ hv, h2.symm ▸ hu⟩⟩
        refine ⟨_, ⟨k, hmem_p, rfl⟩, ?_⟩
        dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSWallP ⟨k, hne_eq.symm ▸ hk⟩, hwCOf_sup ⟨k, hne_eq.symm ▸ hk⟩, List.mem_toFinset, hsym]
        exact hmem
    · rintro ⟨_, ⟨k, hk_p, rfl⟩, hxP⟩
      obtain ⟨hk_lt, hp1, hp2⟩ := mem_folioApexWallPerimEdgeIdxs_iff.mp hk_p
      dsimp only [MSO2Formula.Sat] at hxP
      rw [Function.update_self, heVSWallP ⟨k, hne_eq.symm ▸ hk_lt⟩, hwCOf_sup ⟨k, hne_eq.symm ▸ hk_lt⟩, List.mem_toFinset] at hxP
      exact Or.inr ⟨_, hp1, _, hp2, (folioApexWallEdges_getD_spec hk_lt).2.2.2, hxP⟩
  · -- 6. `compIntDef`
    have hCI_off : ∀ x, x ∈ SCompInt ↔
        x < G_clean.n ∧ x ∉ W.perimeterVerts ∧
        Relation.ReflTransGen (Wall.OffPerAdj G_clean W) (W.subdiv.vertMap (gridVertex (2 * h) 1 2)) x := fun x => by
      rw [hSCompInt_iff, wall_compassVerts_eq_union_compOf hGc_valid hh4 W]
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun h => ⟨Or.inr h, h.2.1⟩⟩
    have hvIn_CI : W.subdiv.vertMap (gridVertex (2 * h) 1 2) ∈ SCompInt := by
      have ⟨hvIn, _⟩ := wall_insideVerts_connected hGc_valid hh4 W
      exact (hSCompInt_iff _).mpr ⟨W.verts_subset_compassVerts hvIn.1, hvIn.2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sat_vsAvoidsColors (by rw [heVSCI]; exact hSCompInt_sub), heVSCI]
      intro x hx; exact (havoid_iff x).mpr (fun hm => hcomp_clean x ((hSCompInt_iff x).mp hx).1 (Finset.mem_union_left _ hm))
    · rw [sat_vDisjointAt (by rw [heVSCI]; exact hSCompInt_sub), heVSCI, heVSA, Finset.disjoint_left]
      intro x hx hm; exact hcomp_clean x ((hSCompInt_iff x).mp hx).1 (Finset.mem_union_right _ hm)
    · rw [sat_vDisjointAt (by rw [heVSCI]; exact hSCompInt_sub), heVSCI, heVSPer, Finset.disjoint_left]
      intro x hx hm; exact ((hSCompInt_iff x).mp hx).2 ((hSPer_iff x).mp hm)
    · dsimp only [MSO2Formula.Sat]; rw [hW_vInner, heVSCI]; exact hvIn_CI
    · rw [sat_vConnectedAt (by wr_omega) (by wr_omega) (by rw [heVSCI]; exact hSCompInt_sub), heVSCI]
      refine { nonempty := ⟨⟨_, hvIn_CI⟩⟩, preconnected := fun a' b' => ?_ }
      have hreach_from : ∀ (x : (SCompInt : Set ℕ)),
          (C.adj.induce (SCompInt : Set ℕ)).Reachable ⟨_, hvIn_CI⟩ x := fun x => by
        obtain ⟨_, _, hr⟩ := (hCI_off x.1).mp x.2
        suffices ∀ (y' : ℕ) (hy' : Relation.ReflTransGen (Wall.OffPerAdj G_clean W) (W.subdiv.vertMap (gridVertex (2 * h) 1 2)) y')
            (hyCI : y' ∈ SCompInt), (C.adj.induce (SCompInt : Set ℕ)).Reachable ⟨_, hvIn_CI⟩ ⟨y', hyCI⟩ from
          this x.1 hr x.2
        intro y' hy'
        induction hy' with
        | refl => intro _; exact .refl _
        | @tail u v hr_u hstep ih =>
          intro hvCI
          have huCI : u ∈ SCompInt := (hCI_off u).mpr ⟨hstep.1, hstep.2.2.1, hr_u⟩
          have hadj_C : C.adj.Adj u v := ((hGc_adj_iff u v).mp hstep.2.2.2.2).1
          exact (ih huCI).trans (show (C.adj.induce (SCompInt : Set ℕ)).Adj ⟨u, huCI⟩ ⟨v, hvCI⟩ from hadj_C).reachable
      exact (hreach_from a').symm.trans (hreach_from b')
    · rintro ⟨u, _, v, hv_lt, huCI, hvAv, hvNotA, hvNotPer, hvNotCI, huv⟩
      simp only [MSO2Formula.Sat, Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega),
        heVSCI, heVSA, heVSPer, sat_vAvoidsColors, sat_adj'] at huCI hvAv hvNotA hvNotPer hvNotCI huv
      have hu_off := (hCI_off u).mp huCI
      have hv_cl : v ∉ insert y X ∪ A_wall := fun hm => by
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact (havoid_iff v).mp hvAv h1
        · exact hvNotA h2
      have hstep : Wall.OffPerAdj G_clean W u v :=
        ⟨hu_off.1, hn ▸ hv_lt, hu_off.2.1, fun hp => hvNotPer ((hSPer_iff v).mpr hp),
          (hGc_adj_iff u v).mpr ⟨huv, hcomp_clean u ((hSCompInt_iff u).mp huCI).1, hv_cl⟩⟩
      exact hvNotCI ((hCI_off v).mpr ⟨hn ▸ hv_lt, hstep.2.2.2.1, hu_off.2.2.tail hstep⟩)
  · -- 7. `compDef`
    refine ⟨?_, ?_, ?_⟩
    · rw [sat_allV]; intro x _; rw [sat_iffForm, sat_orForm]
      simp only [MSO2Formula.Sat, Function.update_self, heVSComp, heVSPer, heVSCI,
        hSComp_iff, hSPer_iff, hSCompInt_iff]
      exact ⟨fun hx => by by_cases hp : x ∈ W.perimeterVerts; exact Or.inl hp; exact Or.inr ⟨hx, hp⟩,
        fun h => h.elim Or.inl And.left⟩
    · rintro ⟨u, _, v, _, huC, hvY, huv⟩
      simp only [MSO2Formula.Sat, Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega),
        heVSComp, hcolY, Finset.mem_singleton, sat_adj'] at huC hvY huv
      subst hvY; exact hW_noY u ((hSComp_iff u).mp huC) (hadj ▸ huv.symm)
    · change MSO2Formula.Sat C envInner (noCrossForm vScr (vScr + 1) vsScr (vsScr + 1) (vsScr + 2) 3
        (vWallBase + folioApexWallCornerIdx h 0) (vWallBase + folioApexWallCornerIdx h 1)
        (vWallBase + folioApexWallCornerIdx h 2) (vWallBase + folioApexWallCornerIdx h 3))
      rw [sat_noCrossForm hGc_valid W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_Gc_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))
        (hW_corner 0) (hW_corner 1) (hW_corner 2) (hW_corner 3)]
      exact (W.isFlat_iff_no_cross hGc_valid (by wr_omega) (by wr_omega)).mp hW_flat

set_option maxHeartbeats 2000000 in
private lemma folioApexComplete_grid {Q : Graph}
    {X A_wall SPer SComp : Finset ℕ}
    {a y kApex q η M_snap vWallBase vSnapBase vScr vsPartBase vsSnapPBase vsScr : ℕ}
    {C : ColoredGraph (a + 1)}
    (hvWall_eq : vWallBase = 1 + kApex)
    (hvSnap_eq : vSnapBase = vWallBase + (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length)
    (hvScr_eq : vScr = vSnapBase + M_snap + η)
    (hvsPart_eq : vsPartBase = 8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length)
    (hvsSnapP_eq : vsSnapPBase = vsPartBase + (8 * (q + 2)) * (8 * (q + 2)))
    (hvsScr_eq : vsScr = vsSnapPBase + (M_snap + η))
    (W : Wall (deleteVertsGraph Q (insert y X ∪ A_wall)) (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16))
    (PG : PublicGridData W)
    {fPart : Fin ((8 * (q + 2)) * (8 * (q + 2))) → Finset ℕ}
    (hfPart_sub : ∀ idx, fPart idx ⊆ Finset.range C.n)
    (hfPart_rc : ∀ (r c : Fin (8 * (q + 2))) (hidx : r.1 * (8 * (q + 2)) + c.1 < (8 * (q + 2)) * (8 * (q + 2))),
      fPart ⟨r.1 * (8 * (q + 2)) + c.1, hidx⟩ = PG.Part r c)
    (hfPart_div : ∀ idx : Fin ((8 * (q + 2)) * (8 * (q + 2))),
      fPart idx = PG.Part ⟨idx.1 / (8 * (q + 2)), Nat.div_lt_of_lt_mul idx.2⟩
        ⟨idx.1 % (8 * (q + 2)), Nat.mod_lt idx.1 (by wr_omega)⟩)
    (hSPer_iff : ∀ x, x ∈ SPer ↔ x ∈ W.perimeterVerts)
    (hSComp_iff : ∀ x, x ∈ SComp ↔ x ∈ W.compassVerts)
    (hSComp_sub : SComp ⊆ Finset.range C.n)
    (hSZ_sub : PG.Z ⊆ Finset.range C.n)
    (hSMarks_sub : PG.Marks ⊆ Finset.range C.n)
    (hSD_sub : PG.D ⊆ Finset.range C.n)
    (hSB_sub : PG.B ⊆ Finset.range C.n)
    (hSComp_lt_G : ∀ x ∈ SComp, x < (deleteVertsGraph Q (insert y X ∪ A_wall)).n)
    (hZ_sub_Comp : PG.Z ⊆ SComp)
    (hAdj_comp_S : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y')
    {envInner : MSO2Formula.Env}
    (heVSPer : envInner.vsEnv 1 = SPer) (heVSComp : envInner.vsEnv 3 = SComp)
    (heVSZ : envInner.vsEnv 4 = PG.Z) (heVSMarks : envInner.vsEnv 5 = PG.Marks)
    (heVSD : envInner.vsEnv 6 = PG.D) (heVSB : envInner.vsEnv 7 = PG.B)
    (heVSPart : ∀ idx : Fin ((8 * (q + 2)) * (8 * (q + 2))), envInner.vsEnv (vsPartBase + idx.1) = fPart idx)
    (hW_corner : ∀ j : Fin 4, envInner.vEnv (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) j) = W.corner j) :
    (linkedBag4Form vScr (vScr + 1) (vScr + 2) (vScr + 3) (vScr + 4) (vScr + 5)
      vsScr (vsScr + 1) (vsScr + 2) (vsScr + 3) (vsScr + 4) 3 4
      (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨0, by decide⟩)
      (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨1, by decide⟩)
      (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨2, by decide⟩)
      (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨3, by decide⟩)).Sat C envInner ∧
    (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 5)
        (.and (.vMem vScr 4) (orForm (.vMem vScr 1)
          (.existsVS vsScr (.and (vSubsetAt (vScr + 1) vsScr 3)
            (.and (vDisjointAt (vScr + 1) vsScr 4)
              (.and (vConnectedAt (vScr + 1) (vScr + 2) (vsScr + 1) vsScr)
                (.and (.existsV (vScr + 1) (.and (.vMem (vScr + 1) vsScr) (.vMem (vScr + 1) 1)))
                      (vAdjSetAt (vScr + 1) vScr vsScr))))))))))
      (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 5)).Sat C envInner ∧
    (MSO2Formula.and (vSubsetAt vScr 6 4)
      (.and (vDisjointAt vScr 6 5)
        (.and (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 6)
          (allV vScr (allV (vScr + 1)
            (impForm (.and (.vMem vScr 6)
                           (torsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))
                     (orForm (.vMem (vScr + 1) 6) (.vMem (vScr + 1) 5)))))))).Sat C envInner ∧
    (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 7)
        (.and (.vMem vScr 6) (.existsV (vScr + 1)
          (.and (.vMem (vScr + 1) 5) (torsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))))))
      (.and (vNonemptyAt vScr 7)
        (.existsVS (vsScr + 3) (.and
          (allV vScr (iffForm (.vMem vScr (vsScr + 3)) (.and (.vMem vScr 4) (.neg (.vMem vScr 6)))))
          (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 (vsScr + 3)))))).Sat C envInner ∧
    (MSO2Formula.and (conj ((List.range ((8 * (q + 2)) * (8 * (q + 2)))).map fun idx =>
        .and (vSubsetAt vScr (vsPartBase + idx) 6)
             (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 (vsPartBase + idx))))
      (.and (conj ((List.range ((8 * (q + 2)) * (8 * (q + 2)))).flatMap fun i =>
          (List.range ((8 * (q + 2)) * (8 * (q + 2)) - (i + 1))).map fun d' =>
            vDisjointAt vScr (vsPartBase + i) (vsPartBase + (i + 1 + d'))))
        (.and (allV vScr (impForm (.vMem vScr 6)
            (disj ((List.range ((8 * (q + 2)) * (8 * (q + 2)))).map fun idx => .vMem vScr (vsPartBase + idx)))))
          (.and (conj ((List.range (8 * (q + 2))).flatMap fun r =>
              (List.range ((8 * (q + 2)) - 1)).map fun c =>
                torsoJoinForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4
                  (vsPartBase + r * (8 * (q + 2)) + c) (vsPartBase + r * (8 * (q + 2)) + (c + 1))))
            (conj ((List.range ((8 * (q + 2)) - 1)).flatMap fun r =>
              (List.range (8 * (q + 2))).map fun c =>
                torsoJoinForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4
                  (vsPartBase + r * (8 * (q + 2)) + c) (vsPartBase + (r + 1) * (8 * (q + 2)) + c))))))).Sat C envInner := by
  classical
  let N := 8 * (q + 2)
  let h := 3 * N + 16
  have hh4 : 4 ≤ h := by dsimp [h, N]; wr_omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 8. `linkedZ`
    have hcorners_nd_v : ([vWallBase + folioApexWallCornerIdx h 0, vWallBase + folioApexWallCornerIdx h 1,
        vWallBase + folioApexWallCornerIdx h 2, vWallBase + folioApexWallCornerIdx h 3] : List ℕ).Nodup := by
      have hinj := elemWallCorner_injective (h := h) (r := h) (by wr_omega) (by wr_omega)
      have hne_c : ∀ i j : Fin 4, i ≠ j → folioApexWallCornerIdx h i ≠ folioApexWallCornerIdx h j := fun i j hij heq => by
        have h1 := (folioApexWallCornerIdx_spec (by wr_omega : 2 ≤ h) i).2
        have h2 := (folioApexWallCornerIdx_spec (by wr_omega : 2 ≤ h) j).2
        rw [heq] at h1; exact hij (hinj (h1.symm.trans h2))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨fun h => hne_c 0 1 (by decide) (by wr_omega), fun h => hne_c 0 2 (by decide) (by wr_omega),
        fun h => hne_c 0 3 (by decide) (by wr_omega)⟩,
        ⟨fun h => hne_c 1 2 (by decide) (by wr_omega), fun h => hne_c 1 3 (by decide) (by wr_omega)⟩,
        fun h => hne_c 2 3 (by decide) (by wr_omega)⟩
    have hcorners_lt : ∀ k : Fin 4, vWallBase + folioApexWallCornerIdx h k < vScr := fun k => by
      have := (folioApexWallCornerIdx_spec (by wr_omega : 2 ≤ h) k).1; dsimp only [h, N] at this ⊢; wr_omega
    have hv_nd_lb : ([vScr, vScr + 1, vScr + 2, vScr + 3, vScr + 4, vScr + 5,
        vWallBase + folioApexWallCornerIdx h 0, vWallBase + folioApexWallCornerIdx h 1,
        vWallBase + folioApexWallCornerIdx h 2, vWallBase + folioApexWallCornerIdx h 3] : List ℕ).Nodup := by
      have h0 := hcorners_lt 0; have h1 := hcorners_lt 1; have h2 := hcorners_lt 2; have h3 := hcorners_lt 3
      change ([vScr, vScr + 1, vScr + 2, vScr + 3, vScr + 4, vScr + 5] ++
        [vWallBase + folioApexWallCornerIdx h 0, vWallBase + folioApexWallCornerIdx h 1,
         vWallBase + folioApexWallCornerIdx h 2, vWallBase + folioApexWallCornerIdx h 3]).Nodup
      rw [List.nodup_append]
      refine ⟨by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true, not_or]; wr_omega, hcorners_nd_v, fun a' ha b' hb => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> wr_omega
    have hvs_nd_lb : ([vsScr, vsScr + 1, vsScr + 2, vsScr + 3, vsScr + 4, 3, 4] : List ℕ).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      refine ⟨⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩,
        ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩,
        ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩,
        ⟨by wr_omega, by wr_omega, by wr_omega⟩, ⟨by wr_omega, by wr_omega⟩, by wr_omega⟩
    change MSO2Formula.Sat C envInner (linkedBag4Form vScr (vScr + 1) (vScr + 2) (vScr + 3) (vScr + 4) (vScr + 5)
      vsScr (vsScr + 1) (vsScr + 2) (vsScr + 3) (vsScr + 4) 3 4
      (vWallBase + folioApexWallCornerIdx h 0) (vWallBase + folioApexWallCornerIdx h 1)
      (vWallBase + folioApexWallCornerIdx h 2) (vWallBase + folioApexWallCornerIdx h 3))
    rw [sat_linkedBag4Form W hv_nd_lb hvs_nd_lb
      (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
      (by rw [heVSZ]; exact hSZ_sub) (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
      (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))
      (hW_corner 0) (hW_corner 1) (hW_corner 2) (hW_corner 3) (W.cornerList_nodup (by wr_omega) (by wr_omega))]
    rw [heVSZ, heVSComp]
    exact ⟨hZ_sub_Comp, PG.hZ⟩
  · -- 9. `marksDef`
    refine ⟨?_, ?_⟩
    · rw [sat_allV]; intro z' _; rw [sat_iffForm]
      simp only [MSO2Formula.Sat, Function.update_self, heVSMarks, heVSZ, sat_orForm, heVSPer]
      rw [PG.hMarks_def z']
      refine and_congr_right fun hzZ => or_congr (hSPer_iff z').symm ⟨?_, ?_⟩
      · rintro ⟨w, hwlt, hwnZ, hwP, hzN⟩
        obtain ⟨_, u, hu, hreach, huz⟩ := (mem_omittedCompNbrs_iff ⟨hwlt, hwnZ⟩).mp hzN
        obtain ⟨p⟩ := hreach
        let K : Finset ℕ := (p.support.map Subtype.val).toFinset
        have hK_off : ∀ x ∈ K, x < W.compassGraph.n ∧ x ∉ PG.Z := fun x hx => by
          obtain ⟨y', _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact y'.2
        have hK_comp : K ⊆ SComp := fun x hx => by
          obtain ⟨y', hy', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
          rw [hSComp_iff]
          cases p with
          | nil => simp at hy'; rw [hy']; exact Or.inl hwP
          | @cons a' b' _ hab' _ =>
            have hmem_c : ∀ {s t : {x | x < W.compassGraph.n ∧ x ∉ PG.Z}}
                (q' : (W.compassGraph.adj.induce _).Walk s t),
                ∀ v ∈ q'.support, (v = s → s.1 ∈ W.compassVerts) → v.1 ∈ W.compassVerts := by
              intro s t q'; induction q' with
              | nil => intro v hv hs; simp at hv; exact hv ▸ hs hv
              | @cons c' d' _ hcd' _ ih =>
                intro v hv _; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                have hcd_c : c'.1 ∈ W.compassVerts ∧ d'.1 ∈ W.compassVerts := by
                  obtain ⟨_, e, he, hj⟩ := hcd'; rw [W.compassGraph_edge_mem_iff] at he
                  obtain ⟨_, _, he1, he2⟩ := he
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · dsimp only [Function.Embedding.subtype_apply] at h1 h2
                    exact ⟨h1 ▸ he1, h2 ▸ he2⟩
                  · dsimp only [Function.Embedding.subtype_apply] at h1 h2
                    exact ⟨h2 ▸ he2, h1 ▸ he1⟩
                rcases hv with rfl | hr; exact hcd_c.1; exact ih v hr (fun _ => hcd_c.2)
            exact hmem_c _ y' hy' (fun _ => Or.inl hwP)
        have hKsub : K ⊆ Finset.range C.n := hK_comp.trans hSComp_sub
        have hwK : w ∈ K := List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨w, hwlt, hwnZ⟩, SimpleGraph.Walk.start_mem_support p, rfl⟩)
        have huK : u ∈ K := List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨u, hu⟩, SimpleGraph.Walk.end_mem_support p, rfl⟩)
        have hKconn : (C.adj.induce (K : Set ℕ)).Connected := by
          refine { nonempty := ⟨⟨w, hwK⟩⟩, preconnected := fun a' b' => ?_ }
          have hrp : ∀ {s t : {x | x < W.compassGraph.n ∧ x ∉ PG.Z}}
              (q' : (W.compassGraph.adj.induce _).Walk s t) (hsub : ∀ v ∈ q'.support, v.1 ∈ K)
              (hs : s.1 ∈ K) (x : (K : Set ℕ)), (∃ v ∈ q'.support, v.1 = x.1) →
              (C.adj.induce (K : Set ℕ)).Reachable ⟨s.1, hs⟩ x := by
            intro s t q'; induction q' with
            | @nil s' =>
              rintro _ hs x ⟨v, hv, hvx⟩; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
              rw [hv] at hvx
              have : x = ⟨s'.1, hs⟩ := Subtype.ext hvx.symm; rw [this]
            | @cons c' d' _ hcd' _ ih =>
              rintro hsub hc x ⟨v, hv, hvx⟩; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
              rcases hv with hvc | hr
              · rw [hvc] at hvx
                have : x = ⟨c'.1, hc⟩ := Subtype.ext hvx.symm; rw [this]
              · have hd : d'.1 ∈ K := hsub d' (by simp)
                exact (show (C.adj.induce (K : Set ℕ)).Adj ⟨c'.1, hc⟩ ⟨d'.1, hd⟩ from
                  (hAdj_comp_S c'.1 (hK_comp hc) d'.1 (hK_comp hd)).mpr hcd').reachable.trans
                  (ih (fun v' hv' => hsub v' (List.mem_cons_of_mem _ hv')) hd x ⟨v, hr, hvx⟩)
          have hsub_p : ∀ v ∈ p.support, v.1 ∈ K := fun v hv => List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
          exact (hrp p hsub_p hwK a' (List.mem_map.mp (List.mem_toFinset.mp a'.2))).symm.trans
            (hrp p hsub_p hwK b' (List.mem_map.mp (List.mem_toFinset.mp b'.2)))
        refine ⟨K, hKsub, ?_, ?_, ?_, ?_, ?_⟩
        · rw [sat_vSubsetAt (by dsimp only; rw [Function.update_self]; exact hKsub)]; simp only [Function.update_self, Function.update_of_ne (show 3 ≠ vsScr by wr_omega), heVSComp]; exact hK_comp
        · rw [sat_vDisjointAt (by dsimp only; rw [Function.update_self]; exact hKsub)]; simp only [Function.update_self, Function.update_of_ne (show 4 ≠ vsScr by wr_omega), heVSZ]
          exact Finset.disjoint_left.mpr fun x hx => (hK_off x hx).2
        · rw [sat_vConnectedAt (by wr_omega) (by wr_omega) (by dsimp only; rw [Function.update_self]; exact hKsub)]; dsimp only; rw [Function.update_self]; exact hKconn
        · refine ⟨w, Finset.mem_range.mp (hKsub hwK), ?_⟩
          simp only [Function.update_of_ne (show 1 ≠ vsScr by wr_omega), heVSPer]
          exact ⟨hwK, (hSPer_iff w).mpr hwP⟩
        · rw [sat_vAdjSetAt (by wr_omega) (by dsimp only; rw [Function.update_self]; exact hKsub)]
          simp only [Function.update_self]
          exact ⟨u, huK, ((hAdj_comp_S u (hK_comp huK) z' (hZ_sub_Comp hzZ)).mpr huz).symm⟩
      · rintro ⟨K, hKsub, hKcomp, hKdisj, hKconn, hKper, hKadj⟩
        rw [sat_vSubsetAt (by dsimp only; rw [Function.update_self]; exact hKsub)] at hKcomp; simp only [Function.update_self, Function.update_of_ne (show 3 ≠ vsScr by wr_omega), heVSComp] at hKcomp
        rw [sat_vDisjointAt (by dsimp only; rw [Function.update_self]; exact hKsub)] at hKdisj; simp only [Function.update_self, Function.update_of_ne (show 4 ≠ vsScr by wr_omega), heVSZ] at hKdisj
        rw [sat_vConnectedAt (by wr_omega) (by wr_omega) (by dsimp only; rw [Function.update_self]; exact hKsub)] at hKconn; dsimp only at hKconn; rw [Function.update_self] at hKconn
        obtain ⟨w, _, hwK, hwP⟩ := hKper
        simp only [Function.update_of_ne (show 1 ≠ vsScr by wr_omega), heVSPer] at hwK hwP
        rw [sat_vAdjSetAt (by wr_omega) (by dsimp only; rw [Function.update_self]; exact hKsub)] at hKadj
        simp only [Function.update_self] at hKadj
        obtain ⟨u, huK, hzu⟩ := hKadj
        have hK_off : ∀ x ∈ K, x < W.compassGraph.n ∧ x ∉ PG.Z := fun x hx =>
          ⟨hSComp_lt_G x (hKcomp hx), Finset.disjoint_left.mp hKdisj hx⟩
        obtain ⟨p⟩ := hKconn.preconnected ⟨w, hwK⟩ ⟨u, huK⟩
        have hreach : (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Reachable
            ⟨w, hK_off w hwK⟩ ⟨u, hK_off u huK⟩ := by
          suffices ∀ {a' b' : (K : Set ℕ)} (q' : (C.adj.induce (K : Set ℕ)).Walk a' b'),
              (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Reachable
                ⟨a'.1, hK_off a'.1 a'.2⟩ ⟨b'.1, hK_off b'.1 b'.2⟩ from this p
          intro a' b' q'; induction q' with
          | nil => exact .refl _
          | @cons s t _ hst _ ih =>
            exact (show (W.compassGraph.adj.induce _).Adj ⟨s.1, hK_off s.1 s.2⟩ ⟨t.1, hK_off t.1 t.2⟩ from
              (hAdj_comp_S s.1 (hKcomp s.2) t.1 (hKcomp t.2)).mp hst).reachable.trans ih
        exact ⟨w, (hK_off w hwK).1, (hK_off w hwK).2, (hSPer_iff w).mp hwP,
          (mem_omittedCompNbrs_iff (hK_off w hwK)).mpr ⟨hzZ, u, hK_off u huK, hreach,
            ((hAdj_comp_S z' (hZ_sub_Comp hzZ) u (hKcomp huK)).mp hzu).symm⟩⟩
    · rw [sat_torsoConnForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSMarks]; exact hSMarks_sub)
        (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))]
      rw [heVSZ, heVSMarks]; exact PG.hMarks_conn
  · -- 10. `dDef`
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sat_vSubsetAt (by rw [heVSD]; exact hSD_sub), heVSD, heVSZ]; exact PG.hD_sub.trans Finset.sdiff_subset
    · rw [sat_vDisjointAt (by rw [heVSD]; exact hSD_sub), heVSD, heVSMarks, Finset.disjoint_left]
      intro x hx; exact (Finset.mem_sdiff.mp (PG.hD_sub hx)).2
    · rw [sat_torsoConnForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSD]; exact hSD_sub)
        (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))]
      rw [heVSZ, heVSD]; exact PG.hD_conn
    · rw [sat_allV]; intro u _; rw [sat_allV]; intro v _; rw [sat_impForm]
      rintro ⟨huD, hadj_S⟩
      simp only [MSO2Formula.Sat, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega), Function.update_self, heVSD] at huD
      rw [sat_torsoAdjForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))] at hadj_S
      simp only [Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega), heVSZ] at hadj_S
      rw [sat_orForm]
      simpa only [MSO2Formula.Sat, Function.update_self, heVSD, heVSMarks] using PG.hD_comp u huD v hadj_S.2.2.1 hadj_S
  · -- 11. `bDef`
    refine ⟨?_, ?_, ?_⟩
    · rw [sat_allV]; intro v _; rw [sat_iffForm]
      simp only [MSO2Formula.Sat, Function.update_self, heVSB, heVSD]
      rw [PG.hB_def v]
      refine and_congr_right fun hvD => ⟨?_, ?_⟩
      · rintro ⟨m, hmM, hmAdj⟩
        refine ⟨m, Finset.mem_range.mp (hSMarks_sub hmM), by rw [heVSMarks]; exact hmM, ?_⟩
        rw [sat_torsoAdjForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
          (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
          (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
          (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))]
        simpa only [Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega), heVSZ, Wall.compassSociety] using hmAdj
      · rintro ⟨m, _, hmM, hmAdj⟩
        simp only [heVSMarks] at hmM
        rw [sat_torsoAdjForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
          (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
          (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
          (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))] at hmAdj
        simp only [Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega), heVSZ] at hmAdj
        exact ⟨m, hmM, hmAdj⟩
    · rw [sat_vNonemptyAt (by rw [heVSB]; exact hSB_sub), heVSB]; exact PG.hB_ne
    · refine ⟨PG.Z \ PG.D, Finset.sdiff_subset.trans hSZ_sub, ?_, ?_⟩
      · rw [sat_allV]; intro x _; rw [sat_iffForm]
        simp only [MSO2Formula.Sat, Function.update_self, Function.update_of_ne (show 4 ≠ vsScr + 3 by wr_omega),
          Function.update_of_ne (show 6 ≠ vsScr + 3 by wr_omega), heVSZ, heVSD, Finset.mem_sdiff]
      · rw [sat_torsoConnForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
          (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
          (fun x => by simp only [Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSComp]; exact hSComp_iff x)
          (by simp only [Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSComp]; exact hSComp_sub)
          (by simp only [Function.update_of_ne (show 4 ≠ vsScr + 3 by wr_omega), Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSZ, heVSComp]; exact hZ_sub_Comp)
          (by simp only [Function.update_self]; exact Finset.sdiff_subset.trans hSZ_sub)
          (fun x hx => by simp only [Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSComp] at hx; exact hSComp_lt_G x hx)
          (fun x hx y' hy' => by
            simp only [Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSComp] at hx hy'
            exact hAdj_comp_S x hx y' hy')]
        dsimp only
        rw [Function.update_self, Function.update_of_ne (show 4 ≠ vsScr + 3 by wr_omega), heVSZ]
        exact PG.hZD_conn
  · -- 12. `partCells`
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sat_conj']; intro φ hφ
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hφ; rw [List.mem_range] at hidx
      refine ⟨?_, ?_⟩
      · rw [sat_vSubsetAt (by rw [heVSPart ⟨idx, hidx⟩]; exact hfPart_sub _), heVSPart ⟨idx, hidx⟩, heVSD, hfPart_div]
        exact PG.hP_sub _ _
      · rw [sat_torsoConnForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
          (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
          (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
          (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSPart ⟨idx, hidx⟩]; exact hfPart_sub _)
          (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
          (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))]
        rw [heVSZ, heVSPart ⟨idx, hidx⟩, hfPart_div]
        obtain ⟨v₀, hv₀⟩ := PG.hP_ne ⟨idx / N, Nat.div_lt_of_lt_mul hidx⟩ ⟨idx % N, Nat.mod_lt idx (by dsimp [N]; wr_omega)⟩
        refine { nonempty := ⟨⟨v₀, hv₀⟩⟩, preconnected := fun a' b' => ?_ }
        obtain ⟨w, hw⟩ := PG.hP_conn _ _ a'.1 a'.2 b'.1 b'.2
        suffices ∀ {s t : ℕ} (q' : (setTorso W.compassSociety.graph PG.Z).Walk s t)
            (hq' : ∀ x ∈ q'.support, x ∈ PG.Part ⟨idx / N, Nat.div_lt_of_lt_mul hidx⟩ ⟨idx % N, Nat.mod_lt idx (by dsimp [N]; wr_omega)⟩),
            ((setTorso W.compassSociety.graph PG.Z).induce (PG.Part ⟨idx / N, Nat.div_lt_of_lt_mul hidx⟩ ⟨idx % N, Nat.mod_lt idx (by dsimp [N]; wr_omega)⟩ : Set ℕ)).Reachable
              ⟨s, hq' s (by simp)⟩ ⟨t, hq' t (by simp)⟩ from this w hw
        intro s t q'; induction q' with
        | nil => intro _; exact .refl _
        | @cons x y' _ hxy _ ih =>
          intro hq'
          exact (show ((setTorso W.compassSociety.graph PG.Z).induce _).Adj ⟨x, hq' x (by simp)⟩ ⟨y', hq' y' (by simp)⟩ from hxy).reachable.trans
            (ih (fun z' hz' => hq' z' (List.mem_cons_of_mem _ hz')))
    · rw [sat_conj']; intro φ hφ
      obtain ⟨i, hi, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hi hd'
      rw [sat_vDisjointAt (by rw [heVSPart ⟨i, hi⟩]; exact hfPart_sub _),
        heVSPart ⟨i, hi⟩, heVSPart ⟨i + 1 + d', by wr_omega⟩, hfPart_div, hfPart_div]
      apply PG.hP_disj
      intro heq
      have h1 : i / N = (i + 1 + d') / N := congrArg (fun p => p.1.1) heq
      have h2 : i % N = (i + 1 + d') % N := congrArg (fun p => p.2.1) heq
      have h3 : N * (i / N) + i % N = i := Nat.div_add_mod i N
      have h4 : N * ((i + 1 + d') / N) + (i + 1 + d') % N = i + 1 + d' := Nat.div_add_mod _ N
      rw [h1, h2] at h3; wr_omega
    · rw [sat_allV]; intro x _; rw [sat_impForm]
      intro hxD
      simp only [MSO2Formula.Sat, Function.update_self, heVSD] at hxD
      obtain ⟨r, c, hxrc⟩ := PG.hP_cov x hxD
      have hidx : r.1 * N + c.1 < N * N := by have := r.2; have := c.2; dsimp [N] at *; wr_nlinarith
      rw [sat_disj]
      refine ⟨_, List.mem_map.mpr ⟨r.1 * N + c.1, List.mem_range.mpr hidx, rfl⟩, ?_⟩
      dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSPart ⟨_, hidx⟩, hfPart_rc r c hidx]
      exact hxrc
    · rw [sat_conj']; intro φ hφ
      obtain ⟨r, hr, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hr hc
      have hi1 : r * N + c < N * N := by
        calc r * N + c < r * N + N := Nat.add_lt_add_left (by dsimp [N]; wr_omega) _
          _ = (r + 1) * N := by ring
          _ ≤ N * N := Nat.mul_le_mul_right N hr
      have hi2 : r * N + (c + 1) < N * N := by
        calc r * N + (c + 1) < r * N + N := Nat.add_lt_add_left (by dsimp [N]; wr_omega) _
          _ = (r + 1) * N := by ring
          _ ≤ N * N := Nat.mul_le_mul_right N hr
      rw [Nat.add_assoc, Nat.add_assoc,
        sat_torsoJoinForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSPart ⟨_, hi1⟩]; exact hfPart_sub _)
        (by rw [heVSPart ⟨_, hi2⟩]; exact hfPart_sub _)
        (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))]
      rw [heVSZ, heVSPart ⟨_, hi1⟩, heVSPart ⟨_, hi2⟩, hfPart_rc ⟨r, hr⟩ ⟨c, by wr_omega⟩ hi1,
        hfPart_rc ⟨r, hr⟩ ⟨c + 1, by wr_omega⟩ hi2]
      exact PG.hP_adj (⟨r, hr⟩, ⟨c, by wr_omega⟩) (⟨r, hr⟩, ⟨c + 1, by wr_omega⟩) (by dsimp [CellGridAdj]; wr_omega)
    · rw [sat_conj']; intro φ hφ
      obtain ⟨r, hr, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hr hc
      have hi1 : r * N + c < N * N := by
        calc r * N + c < r * N + N := Nat.add_lt_add_left hc _
          _ = (r + 1) * N := by ring
          _ ≤ N * N := Nat.mul_le_mul_right N (by dsimp [N]; wr_omega)
      have hi2 : (r + 1) * N + c < N * N := by
        calc (r + 1) * N + c < (r + 1) * N + N := Nat.add_lt_add_left hc _
          _ = (r + 2) * N := by ring
          _ ≤ N * N := Nat.mul_le_mul_right N (by dsimp [N]; wr_omega)
      rw [Nat.add_assoc, Nat.add_assoc,
        sat_torsoJoinForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSPart ⟨_, hi1⟩]; exact hfPart_sub _)
        (by rw [heVSPart ⟨_, hi2⟩]; exact hfPart_sub _)
        (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))]
      rw [heVSZ, heVSPart ⟨_, hi1⟩, heVSPart ⟨_, hi2⟩, hfPart_rc ⟨r, by wr_omega⟩ ⟨c, hc⟩ hi1,
        hfPart_rc ⟨r + 1, by wr_omega⟩ ⟨c, hc⟩ hi2]
      exact PG.hP_adj (⟨r, by wr_omega⟩, ⟨c, hc⟩) (⟨r + 1, by wr_omega⟩, ⟨c, hc⟩) (by dsimp [CellGridAdj]; wr_omega)

private lemma sat_blockStampBody_mpr {a mA q lam η μ M_snap : ℕ} {bi bj : Fin 3}
    {vApBase vSnapBase vScr vsComp vsZ vsD vsB vsPartBase vsSnapPBase vsScr esSnapBase : ℕ}
    {C : ColoredGraph (a + 1)} {env : MSO2Formula.Env}
    (h1 : (conj ((List.range (2 * q + 4)).flatMap fun i =>
      (List.range (2 * q + 4)).map fun j =>
        vDisjointAt vScr (vsPartBase + (q + 2 + bi.1 * (2 * q + 4) + i) * (8 * (q + 2)) +
          (q + 2 + bj.1 * (2 * q + 4) + j)) vsB)).Sat C env)
    (h2 : (disj ((List.range (q / lam + 1 - μ)).map fun idx =>
      let s := idx + 1
      let t0 := lam * s - 1
      let upCell := wsCellVs vsPartBase q bi bj (q - 1 - t0) (q - 1 - t0)
      .and (.vMem 0 upCell)
        (conj ((List.range (μ - 1)).map fun j =>
          let ℓ₁ := lam * (s + j) - 1
          let ℓ₂ := lam * (s + j + 1) - 1
          conj ((allValidSnapPatterns M_snap (a + mA) η).map fun pat =>
            iffForm
              (snapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ₁ pat)
              (snapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ₂ pat)))))).Sat C env) :
    (blockStampBody a mA q lam η μ M_snap bi bj vApBase vSnapBase vScr vsComp vsZ vsD vsB
      vsPartBase vsSnapPBase vsScr esSnapBase).Sat C env :=
  ⟨h1, h2⟩

set_option maxHeartbeats 2000000 in
private lemma folioApexComplete_block {F Q : Graph} (hF : F.IsValid)
    {U_cur U_full X A_wall SComp : Finset ℕ} (hU_full : U_full ⊆ Finset.range F.n)
    (hXU : X ⊆ U_cur) (hU_sub : U_cur ⊆ U_full)
    {a y z δ_star t kApex q lam η μ M_snap mA vWallBase vSnapBase vScr vsPartBase vsSnapPBase vsScr : ℕ}
    {C : ColoredGraph (a + 1)}
    (hM_eq : M_snap = 3 * (δ_star + t))
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    {xOf : Fin a → ℕ}
    (hcolX : ∀ i : Fin a, C.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {xOf i})
    (hxOf_mem : ∀ v, v ∈ X ↔ ∃ i : Fin a, xOf i = v)
    (hU_Q : U_cur ⊆ Finset.range Q.n)
    (hQ_adj_U : ∀ u ∈ U_cur, ∀ v ∈ U_cur, Q.adj.Adj u v ↔ F.adj.Adj u v)
    (hlam2 : 2 ≤ lam) (hμ1 : 1 ≤ μ) (hmA_le : mA ≤ kApex)
    (hvWall_eq : vWallBase = 1 + kApex)
    (hvSnap_eq : vSnapBase = vWallBase + (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length)
    (hvScr_eq : vScr = vSnapBase + M_snap + η)
    (hvsPart_eq : vsPartBase = 8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length)
    (hvsSnapP_eq : vsSnapPBase = vsPartBase + (8 * (q + 2)) * (8 * (q + 2)))
    (hvsScr_eq : vsScr = vsSnapPBase + (M_snap + η))
    (hA_wall_sub : A_wall ⊆ U_cur \ X)
    {fAp : Fin mA → ℕ} (hfAp_mem : ∀ i, fAp i ∈ A_wall) (hfAp_surj : ∀ v ∈ A_wall, ∃ i, fAp i = v)
    (hfAp_lt : ∀ i, fAp i < C.n)
    (W : Wall (deleteVertsGraph Q (insert y X ∪ A_wall)) (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16))
    (PG : PublicGridData W)
    (DG : DiskPlaneGraphData PG F.n)
    (I : FlpszInstance)
    (hIA : I.A = X ∪ A_wall) (hIt : I.t = t) (hIδ : I.δ_star = δ_star)
    (hIroots : I.G.roots = X)
    (hIadj : I.G.graph.adj = (rootedGraphOfInduced F hF U_full X hU_full (hXU.trans hU_sub)).graph.adj)
    (hIG0_verts : I.D.G0.verts = PG.D ∪ DG.Fresh)
    (hIdiskExt : ∀ (W' : Workspace I.D.plane (2 * q)), W'.verts ⊆ PG.D →
      ∀ ℓ' x, x ∈ I.diskExtVerts W' ℓ' ↔
        x ∈ W'.diskVerts ℓ' ∨
        (x < W.compassGraph.n ∧ x ∈ W.compassVerts ∧ x ∉ PG.Z ∧
          (omittedCompNbrs W.compassGraph PG.Z x).Nonempty ∧
          omittedCompNbrs W.compassGraph PG.Z x ⊆ W'.diskVerts ℓ'))
    (W_ws : Workspace I.D.plane (2 * q))
    (hW_sub_D' : W_ws.verts ⊆ PG.D)
    (hW_cell' : ∀ (i j : Fin (2 * q)), W_ws.cell i j =
      PG.Part ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bi.2; wr_omega : PG.bi.1 ≤ 2); have := i.2; wr_omega⟩
        ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bj.2; wr_omega : PG.bj.1 ≤ 2); have := j.2; wr_omega⟩)
    {s : ℕ} (hstamp : I.IsRedundantStamp W_ws lam η μ s)
    (hlt_rc : q - 1 - (lam * s - 1) < 2 * q)
    (hz_cell : z ∈ W_ws.cell ⟨q - 1 - (lam * s - 1), hlt_rc⟩ ⟨q - 1 - (lam * s - 1), hlt_rc⟩)
    (hcomp_sub_U : ∀ v ∈ W.compassVerts, v ∈ U_cur \ (X ∪ A_wall))
    (hcomp_sub_Ufull : ∀ v ∈ W.compassVerts, v ∈ U_full \ (X ∪ A_wall))
    (hSComp_iff : ∀ x, x ∈ SComp ↔ x ∈ W.compassVerts)
    (hSComp_sub : SComp ⊆ Finset.range C.n)
    (hSComp_lt_G : ∀ x ∈ SComp, x < (deleteVertsGraph Q (insert y X ∪ A_wall)).n)
    (hAdj_comp_S : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y')
    {fPart : Fin ((8 * (q + 2)) * (8 * (q + 2))) → Finset ℕ}
    (hfPart_sub : ∀ idx, fPart idx ⊆ Finset.range C.n)
    (hfPart_rc : ∀ (r c : Fin (8 * (q + 2))) (hidx : r.1 * (8 * (q + 2)) + c.1 < (8 * (q + 2)) * (8 * (q + 2))),
      fPart ⟨r.1 * (8 * (q + 2)) + c.1, hidx⟩ = PG.Part r c)
    {envInner : MSO2Formula.Env}
    (heV0 : envInner.vEnv 0 = z)
    (heVAp : ∀ i : Fin mA, envInner.vEnv (1 + i.1) = fAp i)
    (heVSComp : envInner.vsEnv 3 = SComp)
    (heVSZ : envInner.vsEnv 4 = PG.Z)
    (heVSD : envInner.vsEnv 6 = PG.D)
    (heVSB : envInner.vsEnv 7 = PG.B)
    (heVSPart : ∀ idx : Fin ((8 * (q + 2)) * (8 * (q + 2))), envInner.vsEnv (vsPartBase + idx.1) = fPart idx) :
    (disj ((List.finRange 3).flatMap fun bi =>
      (List.finRange 3).map fun bj =>
        blockStampBody a mA q lam η μ M_snap bi bj 1 vSnapBase vScr 3 4 6 7 vsPartBase vsSnapPBase vsScr
          (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length)).Sat C envInner := by
  classical
  let N := 8 * (q + 2)
  rw [sat_disj]
  refine ⟨_, List.mem_flatMap.mpr ⟨PG.bi, List.mem_finRange _,
    List.mem_map.mpr ⟨PG.bj, List.mem_finRange _, rfl⟩⟩, ?_⟩
  apply sat_blockStampBody_mpr
  · -- `bFree`
    rw [sat_conj']; intro φ hφ
    obtain ⟨i, hi, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hi hj
    have hbi2 : PG.bi.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bi.2; wr_omega)
    have hbj2 : PG.bj.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bj.2; wr_omega)
    have h1 : q + 2 + PG.bi.1 * (2 * q + 4) + i < 8 * (q + 2) := by wr_omega
    have h2 : q + 2 + PG.bj.1 * (2 * q + 4) + j < 8 * (q + 2) := by wr_omega
    have hidx : (q + 2 + PG.bi.1 * (2 * q + 4) + i) * (8 * (q + 2)) + (q + 2 + PG.bj.1 * (2 * q + 4) + j) < (8 * (q + 2)) * (8 * (q + 2)) := by
      calc (q + 2 + PG.bi.1 * (2 * q + 4) + i) * (8 * (q + 2)) + (q + 2 + PG.bj.1 * (2 * q + 4) + j)
          < (q + 2 + PG.bi.1 * (2 * q + 4) + i) * (8 * (q + 2)) + 8 * (q + 2) := Nat.add_lt_add_left h2 _
        _ = (q + 2 + PG.bi.1 * (2 * q + 4) + i + 1) * (8 * (q + 2)) := by ring
        _ ≤ (8 * (q + 2)) * (8 * (q + 2)) := Nat.mul_le_mul_right _ h1
    rw [Nat.add_assoc, sat_vDisjointAt (by rw [heVSPart ⟨_, hidx⟩]; exact hfPart_sub _),
      heVSPart ⟨_, hidx⟩, heVSB, hfPart_rc ⟨_, h1⟩ ⟨_, h2⟩ hidx]
    exact PG.hBlock_Bfree ⟨i, hi⟩ ⟨j, hj⟩
  · -- `stampDisj` via `sat_stampDisj_iff`!
    let ap : Fin (a + mA) → ℕ := fun i =>
      if h : i.1 < a then xOf ⟨i.1, h⟩ else fAp ⟨i.1 - a, by have := i.2; wr_omega⟩
    have hap_mem : ∀ i : Fin (a + mA), ap i ∈ I.A := fun i => by
      rw [hIA]; dsimp only [ap]; split_ifs with h1
      · exact Finset.mem_union_left _ ((hxOf_mem _).mpr ⟨⟨i.1, h1⟩, rfl⟩)
      · exact Finset.mem_union_right _ (hfAp_mem _)
    have hap_surj : ∀ x ∈ I.A, ∃ i : Fin (a + mA), ap i = x := fun x hx => by
      rw [hIA] at hx
      rcases Finset.mem_union.mp hx with hxX | hxA
      · obtain ⟨i, rfl⟩ := (hxOf_mem x).mp hxX
        exact ⟨⟨i.1, by wr_omega⟩, by dsimp only [ap]; simp [i.2]⟩
      · obtain ⟨j, rfl⟩ := hfAp_surj x hxA
        refine ⟨⟨a + j.1, by wr_omega⟩, ?_⟩
        dsimp only [ap]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))]
        exact congrArg fAp (Fin.ext (by simp))
    have hI_snapBound : I.snapBound = M_snap := by unfold FlpszInstance.snapBound; rw [hIδ, hIt, hM_eq]
    have hDiskExt_sub_comp : ∀ ℓ', ∀ x ∈ I.diskExtVerts W_ws ℓ', x ∈ W.compassVerts := fun ℓ' x hx => by
      rcases (hIdiskExt W_ws hW_sub_D' ℓ' x).mp hx with h1 | h2
      · exact PG.hZ_comp x (PG.hD_sub.trans Finset.sdiff_subset (hW_sub_D' (W_ws.diskVerts_sub_verts ℓ' h1)))
      · exact h2.2.1
    have hFresh_disj_D : ∀ ℓ' < q, ∀ x ∈ I.D.G0.verts, x ∈ I.diskExtVerts W_ws ℓ' → x ∈ PG.D := fun ℓ' _ x hxG0 hxDE => by
      rw [hIG0_verts] at hxG0
      rcases Finset.mem_union.mp hxG0 with hxD | hxFr
      · exact hxD
      · exfalso
        have h1 := Finset.mem_range.mp (hU_full (Finset.mem_sdiff.mp (hcomp_sub_Ufull x (hDiskExt_sub_comp ℓ' x hxDE))).1)
        have h2 := DG.hFresh_ge x hxFr
        wr_omega
    have hA_disj : ∀ ℓ' < q, Disjoint I.A (I.diskExtVerts W_ws ℓ') := fun ℓ' _ => by
      rw [Finset.disjoint_left]; intro x hxA hxDE
      exact (Finset.mem_sdiff.mp (hcomp_sub_Ufull x (hDiskExt_sub_comp ℓ' x hxDE))).2 (hIA ▸ hxA)
    have hroots_disj : ∀ ℓ' < q, Disjoint I.G.roots (I.diskExtVerts W_ws ℓ') := fun ℓ' hℓ =>
      Disjoint.mono_left (hIroots.symm ▸ hIA.symm ▸ Finset.subset_union_left) (hA_disj ℓ' hℓ)
    have hAdj_I : ∀ ℓ' < q, ∀ x ∈ I.diskExtVerts W_ws ℓ', ∀ y' ∈ I.diskExtVerts W_ws ℓ',
        C.adj.Adj x y' ↔ (I.starG W_ws ℓ').adj.Adj x y' := fun ℓ' _ x hx y' hy' => by
      have hxU := (Finset.mem_sdiff.mp (hcomp_sub_U x (hDiskExt_sub_comp ℓ' x hx))).1
      have hyU := (Finset.mem_sdiff.mp (hcomp_sub_U y' (hDiskExt_sub_comp ℓ' y' hy'))).1
      rw [hadj, hQ_adj_U x hxU y' hyU]
      simp only [FlpszInstance.starG, FinSimpleGraph.induce, hIadj]
      change F.adj.Adj x y' ↔ (F.adj.Adj x y' ∧ x ∈ U_full ∧ y' ∈ U_full) ∧
        x ∈ I.diskExtVerts W_ws ℓ' ∧ y' ∈ I.diskExtVerts W_ws ℓ'
      exact ⟨fun hFxy => ⟨⟨hFxy, hU_sub hxU, hU_sub hyU⟩, hx, hy'⟩, fun h => h.1.1⟩
    have hAdj_ap : ∀ ℓ' < q, ∀ (i : Fin (a + mA)) (x : ℕ), x ∈ I.diskExtVerts W_ws ℓ' →
        (C.adj.Adj x (ap i) ↔ I.G.graph.adj.Adj (ap i) x) := fun ℓ' _ i x hx => by
      have hxU := (Finset.mem_sdiff.mp (hcomp_sub_U x (hDiskExt_sub_comp ℓ' x hx))).1
      have hapU : ap i ∈ U_cur := by
        dsimp only [ap]; split_ifs with h1
        · exact hXU ((hxOf_mem _).mpr ⟨⟨i.1, h1⟩, rfl⟩)
        · exact (Finset.mem_sdiff.mp (hA_wall_sub (hfAp_mem _))).1
      rw [hadj, hQ_adj_U x hxU (ap i) hapU, hIadj]
      change F.adj.Adj x (ap i) ↔ F.adj.Adj (ap i) x ∧ ap i ∈ U_full ∧ x ∈ U_full
      exact ⟨fun h => ⟨h.symm, hU_sub hapU, hU_sub hxU⟩, fun h => h.1.symm⟩
    have hAp_lt : ∀ i : Fin (a + mA), ap i < C.n := fun i => by
      dsimp only [ap]; split_ifs with h1
      · exact hn ▸ Finset.mem_range.mp (hU_Q (hXU ((hxOf_mem _).mpr ⟨⟨i.1, h1⟩, rfl⟩)))
      · exact hfAp_lt _
    rw [← hI_snapBound]
    exact (sat_stampDisj_iff (I := I) (W_ws := W_ws) (PG := PG)
      (vApBase := 1) (vSnapBase := vSnapBase) (vScr := vScr)
      (vsComp := 3) (vsZ := 4) (vsD := 6)
      (vsPartBase := vsPartBase) (vsSnapPBase := vsSnapPBase) (vsScr := vsScr)
      (esSnapBase := (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length) (env := envInner)
      (ap := ap) hap_mem hap_surj hlam2 hμ1 hW_sub_D'
      (hIG0_verts.symm ▸ Finset.subset_union_left) hFresh_disj_D hroots_disj hA_disj
      (by wr_omega) (by rw [hI_snapBound]; wr_omega) (by wr_omega) (by rw [hI_snapBound]; wr_omega)
      ⟨by wr_omega, by wr_omega, by wr_omega⟩
      (fun x => by rw [heVSComp]; exact hSComp_iff x)
      (by rw [heVSComp]; exact hSComp_sub)
      (by rw [heVSZ]) (by rw [heVSD])
      (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
      (fun x hx y' hy' => hAdj_comp_S x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))
      hAdj_I (fun ℓ' _ x hx => hSComp_sub ((hSComp_iff x).mpr (hDiskExt_sub_comp ℓ' x hx)))
      (fun r c => by
        have hidx : r.1 * N + c.1 < N * N := by have := r.2; have := c.2; dsimp [N] at *; wr_nlinarith
        rw [Nat.add_assoc, heVSPart ⟨_, hidx⟩, hfPart_rc r c hidx])
      hW_cell' (hIdiskExt W_ws hW_sub_D')
      (fun i => by dsimp only [ap]; simp [i.2, hcolX i])
      (fun j => by rw [heVAp j]; dsimp only [ap]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))]; exact congrArg fAp (Fin.ext (by simp)))
      hAdj_ap hAp_lt).mpr ⟨s, hstamp, hlt_rc, heV0.symm ▸ hz_cell⟩

set_option maxHeartbeats 2000000 in
private lemma folioApexComplete_transportWall {Q : Graph} (hQ : Q.IsValid)
    {U_cur X A_raw : Finset ℕ} {a y h : ℕ} {C : ColoredGraph (a + 1)}
    (hh4 : 4 ≤ h) (hadj : C.adj = Q.adj)
    (hQ_iso : ∀ u v, Q.adj.Adj u v → u ∈ insert y U_cur ∧ v ∈ insert y U_cur)
    (W_raw : Wall (deleteVertsGraph Q (insert y X ∪ A_raw)) h h)
    (hW_raw_flat : W_raw.IsFlat)
    (hW_raw_disj : Disjoint W_raw.compassVerts ((insert y X ∪ A_raw) : Set ℕ))
    (hW_raw_noY : ∀ v ∈ W_raw.compassVerts, ¬ Q.adj.Adj y v) :
    let A_wall := A_raw ∩ (U_cur \ X)
    let G_clean := deleteVertsGraph Q (insert y X ∪ A_wall)
    ∃ W : Wall G_clean h h,
      W.IsFlat ∧
      (∀ v ∈ W.compassVerts, ¬ Q.adj.Adj y v) ∧
      (∀ v ∈ W.compassVerts, v ∉ insert y X ∪ A_wall) ∧
      (∀ v ∈ W.compassVerts, v ∈ U_cur \ (X ∪ A_wall)) ∧
      (∀ u v, G_clean.adj.Adj u v ↔ C.adj.Adj u v ∧ u ∉ insert y X ∪ A_wall ∧ v ∉ insert y X ∪ A_wall) := by
  classical
  let A_wall : Finset ℕ := A_raw ∩ (U_cur \ X)
  let G_raw : Graph := deleteVertsGraph Q (insert y X ∪ A_raw)
  let G_clean : Graph := deleteVertsGraph Q (insert y X ∪ A_wall)
  have hGraw_valid : G_raw.IsValid := deleteVertsGraph_isValid hQ _
  have hGc_valid : G_clean.IsValid := deleteVertsGraph_isValid hQ _
  have hAdj_raw_clean : G_raw.adj = G_clean.adj := by
    ext u v
    have hm_iff : ∀ w ∈ insert y U_cur, (w ∈ insert y X ∪ A_raw ↔ w ∈ insert y X ∪ A_wall) := fun w hw => by
      simp only [Finset.mem_union, Finset.mem_insert, A_wall, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ((rfl | hX) | hA)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hX)
        · by_cases hX : w ∈ X
          · exact Or.inl (Or.inr hX)
          · rcases Finset.mem_insert.mp hw with rfl | hwU
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hA, hwU, hX⟩
      · rintro ((rfl | hX) | ⟨hA, _, _⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hX)
        · exact Or.inr hA
    have hdel_adj : ∀ (S : Finset ℕ), (deleteVertsGraph Q S).adj.Adj u v ↔
        Q.adj.Adj u v ∧ u ∉ S ∧ v ∉ S := fun S => by
      constructor
      · rintro ⟨hne, e, he, hj⟩
        simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
          decide_eq_false_iff_not] at he
        refine ⟨⟨hne, e, he.1, hj⟩, ?_, ?_⟩
        · rcases hj with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact he.2.1; exact he.2.2
        · rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact he.2.2; exact he.2.1
      · rintro ⟨⟨hne, e, he, hj⟩, hu, hv⟩
        refine ⟨hne, e, List.mem_filter.mpr ⟨he, ?_⟩, hj⟩
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨hu, hv⟩; exact ⟨hv, hu⟩
    rw [hdel_adj, hdel_adj]
    constructor
    · rintro ⟨hQ_uv, hu, hv⟩
      have ⟨hu1, hv1⟩ := hQ_iso u v hQ_uv
      exact ⟨hQ_uv, (hm_iff u hu1).not.mp hu, (hm_iff v hv1).not.mp hv⟩
    · rintro ⟨hQ_uv, hu, hv⟩
      have ⟨hu1, hv1⟩ := hQ_iso u v hQ_uv
      exact ⟨hQ_uv, (hm_iff u hu1).not.mpr hu, (hm_iff v hv1).not.mpr hv⟩
  have hlift_path : ∀ (P : Path), P.IsPathIn G_raw {x | x < G_raw.n} {e | e < G_raw.m} →
      ∃ P' : Path, P'.IsPathIn G_clean {x | x < G_clean.n} {e | e < G_clean.m} ∧
        P'.first = P.first ∧ P'.last = P.last ∧ P'.verts = P.verts := by
    intro P hP
    obtain ⟨w, hw_path, hw_sup⟩ := pathIn_to_walk_exact hP
    let w' : G_clean.adj.Walk P.first P.last := w.map ⟨id, fun h => hAdj_raw_clean ▸ h⟩
    have hw'_sup : w'.support = P.verts := by rw [SimpleGraph.Walk.support_map]; simpa using hw_sup
    have hw'_path : w'.IsPath := SimpleGraph.Walk.IsPath.mk' (hw'_sup.symm ▸ hP.2.1)
    have hf_lt : P.first < G_clean.n := by
      apply hP.2.2.2.1
      cases hv : P.verts with
      | nil => exact absurd hv hP.1 | cons a as => simp [Path.first, hv]
    obtain ⟨P', hP', hP'1, hP'2, hP'sup⟩ := walk_to_pathIn_exact hGc_valid w' hw'_path hf_lt
    exact ⟨P', hP', hP'1, hP'2, hP'sup.trans hw'_sup⟩
  let epClean : Sym2 ℕ → Path := fun s =>
    if hs : ∃ u ∈ elemWallVerts h h, ∃ v ∈ elemWallVerts h h, (elemWallAdj h h).Adj u v ∧ s(u, v) = s then
      (hlift_path (W_raw.subdiv.edgePath s) (by
        obtain ⟨u, hu, v, hv, ha, rfl⟩ := hs
        exact (W_raw.subdiv.edgePath_valid u hu v hv ha).1)).choose
    else ⟨[], []⟩
  have hepClean_spec : ∀ u ∈ elemWallVerts h h, ∀ v ∈ elemWallVerts h h, (elemWallAdj h h).Adj u v →
      (epClean s(u, v)).IsPathIn G_clean {x | x < G_clean.n} {e | e < G_clean.m} ∧
      (epClean s(u, v)).first = (W_raw.subdiv.edgePath s(u, v)).first ∧
      (epClean s(u, v)).last = (W_raw.subdiv.edgePath s(u, v)).last ∧
      (epClean s(u, v)).verts = (W_raw.subdiv.edgePath s(u, v)).verts := by
    intro u hu v hv ha
    have hex : ∃ u' ∈ elemWallVerts h h, ∃ v' ∈ elemWallVerts h h, (elemWallAdj h h).Adj u' v' ∧ s(u', v') = s(u, v) :=
      ⟨u, hu, v, hv, ha, rfl⟩
    dsimp only [epClean]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact (hlift_path (W_raw.subdiv.edgePath s(u, v)) (W_raw.subdiv.edgePath_valid u hu v hv ha).1).choose_spec
  let Sub : Subdivision (elemWallAdj h h) (elemWallVerts h h) G_clean :=
    { vertMap := W_raw.subdiv.vertMap
      edgePath := epClean
      vertMap_lt := W_raw.subdiv.vertMap_lt
      vertMap_inj := W_raw.subdiv.vertMap_inj
      edgePath_valid := fun u hu v hv ha => by
        obtain ⟨h1, h2, h3, _⟩ := hepClean_spec u hu v hv ha
        exact ⟨h1, by rw [h2, h3]; exact (W_raw.subdiv.edgePath_valid u hu v hv ha).2⟩
      edgePath_disjoint := fun u₁ hu₁ v₁ hv₁ ha₁ u₂ hu₂ v₂ hv₂ ha₂ hne x hx1 hx2 => by
        obtain ⟨_, _, _, hv1⟩ := hepClean_spec u₁ hu₁ v₁ hv₁ ha₁
        obtain ⟨_, _, _, hv2⟩ := hepClean_spec u₂ hu₂ v₂ hv₂ ha₂
        have hin1 : x ∈ (W_raw.subdiv.edgePath s(u₁, v₁)).inner := by unfold Path.inner at hx1 ⊢; rwa [hv1] at hx1
        rw [hv2] at hx2
        exact W_raw.subdiv.edgePath_disjoint u₁ hu₁ v₁ hv₁ ha₁ u₂ hu₂ v₂ hv₂ ha₂ hne x hin1 hx2
      inner_disjoint_verts := fun u hu v hv ha w hw hin => by
        obtain ⟨_, _, _, hve⟩ := hepClean_spec u hu v hv ha
        have hin' : W_raw.subdiv.vertMap w ∈ (W_raw.subdiv.edgePath s(u, v)).inner := by
          unfold Path.inner at hin ⊢; rwa [hve] at hin
        exact W_raw.subdiv.inner_disjoint_verts u hu v hv ha w hw hin' }
  let W : Wall G_clean h h := Wall.ofSubdivision (by wr_omega) (by wr_omega) Sub
  have hW_subdiv : W.subdiv = Sub := Wall.ofSubdivision_subdiv (by wr_omega) (by wr_omega) Sub
  have hW_per_eq : W.perimeterVerts = W_raw.perimeterVerts := by
    ext x; simp only [Wall.perimeterVerts, hW_subdiv, Sub, Set.mem_ofPred_eq]
    constructor
    · rintro (h1 | ⟨u, hu, v, hv, ha, hmem⟩)
      · exact Or.inl h1
      · obtain ⟨_, _, _, hve⟩ := hepClean_spec u (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu)
          v (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hv) ha
        exact Or.inr ⟨u, hu, v, hv, ha, hve ▸ hmem⟩
    · rintro (h1 | ⟨u, hu, v, hv, ha, hmem⟩)
      · exact Or.inl h1
      · obtain ⟨_, _, _, hve⟩ := hepClean_spec u (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu)
          v (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hv) ha
        exact Or.inr ⟨u, hu, v, hv, ha, hve.symm ▸ hmem⟩
  have hW_offPer_eq : ∀ u v, Wall.OffPerAdj G_clean W u v ↔ Wall.OffPerAdj G_raw W_raw u v := fun u v => by
    simp only [Wall.OffPerAdj, hW_per_eq, hAdj_raw_clean]; rfl
  have hW_comp_eq : W.compassVerts = W_raw.compassVerts := by
    rw [wall_compassVerts_eq_union_compOf hGc_valid hh4 W,
        wall_compassVerts_eq_union_compOf hGraw_valid hh4 W_raw, hW_per_eq]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, hW_subdiv, Sub]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    have heq : Wall.OffPerAdj G_clean W = Wall.OffPerAdj G_raw W_raw := by
      funext a' b'; exact propext (hW_offPer_eq a' b')
    rw [heq]
  have hW_corner_eq : ∀ j : Fin 4, W.corner j = W_raw.corner j := fun j => by
    simp only [Wall.corner, hW_subdiv, Sub]
  have hW_flat : W.IsFlat := by
    rw [W.isFlat_iff_no_cross hGc_valid (by wr_omega) (by wr_omega)]
    have hnc_raw := (W_raw.isFlat_iff_no_cross hGraw_valid (by wr_omega) (by wr_omega)).mp hW_raw_flat
    rintro ⟨P₁, P₂, hP1, hP2, hdisj, hc1, hc2⟩
    apply hnc_raw
    have hback : ∀ (P : Path), P.IsPathIn G_clean W.compassVerts {e | e < G_clean.m} →
        ∃ P' : Path, P'.IsPathIn G_raw W_raw.compassVerts {e | e < G_raw.m} ∧
          P'.first = P.first ∧ P'.last = P.last ∧ P'.verts = P.verts := by
      intro P hP
      obtain ⟨w, _, hw_sup⟩ := pathIn_to_walk_exact hP
      let w' : G_raw.adj.Walk P.first P.last := w.map ⟨id, fun h => hAdj_raw_clean.symm ▸ h⟩
      have hw'_sup : w'.support = P.verts := by rw [SimpleGraph.Walk.support_map]; simpa using hw_sup
      have hw'_path : w'.IsPath := SimpleGraph.Walk.IsPath.mk' (hw'_sup.symm ▸ hP.2.1)
      have hf_lt : P.first < G_raw.n := by
        have hm : P.first ∈ P.verts := path_first_mem_verts hP.1
        exact W_raw.compassVerts_lt (by wr_omega) (by wr_omega) (hW_comp_eq ▸ hP.2.2.2.1 _ hm)
      obtain ⟨P', hP', hP'1, hP'2, hP'sup⟩ := walk_to_pathIn_exact hGraw_valid w' hw'_path hf_lt
      refine ⟨P', ⟨hP'.1, hP'.2.1, hP'.2.2.1, fun x hx => ?_, hP'.2.2.2.2⟩, hP'1, hP'2, hP'sup.trans hw'_sup⟩
      rw [hP'sup, hw'_sup] at hx
      exact hW_comp_eq ▸ hP.2.2.2.1 x hx
    obtain ⟨Q₁, hQ1, hQ1f, hQ1l, hQ1v⟩ := hback P₁ hP1
    obtain ⟨Q₂, hQ2, hQ2f, hQ2l, hQ2v⟩ := hback P₂ hP2
    refine ⟨Q₁, Q₂, hQ1, hQ2, fun v hv1 hv2 => hdisj v (hQ1v ▸ hv1) (hQ2v ▸ hv2), ?_, ?_⟩
    · rwa [hQ1f, hQ1l, ← hW_corner_eq 0, ← hW_corner_eq 2]
    · rwa [hQ2f, hQ2l, ← hW_corner_eq 1, ← hW_corner_eq 3]
  have hW_noY : ∀ v ∈ W.compassVerts, ¬ Q.adj.Adj y v := fun v hv => hW_raw_noY v (hW_comp_eq ▸ hv)
  have hW_disj : Disjoint W.compassVerts ((insert y X ∪ A_wall) : Set ℕ) :=
    Set.disjoint_left.mpr fun v hv hm => by
      apply Set.disjoint_left.mp hW_raw_disj (hW_comp_eq ▸ hv)
      rcases hm with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_coe.mp h2)).1)
  have hGc_adj_iff : ∀ u v, G_clean.adj.Adj u v ↔
      C.adj.Adj u v ∧ u ∉ insert y X ∪ A_wall ∧ v ∉ insert y X ∪ A_wall := fun u v => by
    rw [hadj]
    constructor
    · rintro ⟨hne, e, he, hj⟩
      simp only [G_clean, deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at he
      refine ⟨⟨hne, e, he.1, hj⟩, ?_, ?_⟩
      · rcases hj with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact he.2.1; exact he.2.2
      · rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact he.2.2; exact he.2.1
    · rintro ⟨⟨hne, e, he, hj⟩, hu, hv⟩
      refine ⟨hne, e, List.mem_filter.mpr ⟨he, ?_⟩, hj⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨hu, hv⟩; exact ⟨hv, hu⟩
  have hcomp_clean : ∀ v ∈ W.compassVerts, v ∉ insert y X ∪ A_wall := fun v hv hm =>
    Set.disjoint_left.mp hW_disj hv (by
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact Or.inl (Finset.coe_insert y X ▸ Finset.mem_coe.mpr h1)
      · exact Or.inr (Finset.mem_coe.mpr h2))
  have hcomp_sub_U : ∀ v ∈ W.compassVerts, v ∈ U_cur \ (X ∪ A_wall) := fun v hv => by
    obtain ⟨w, hvw⟩ := wall_compassVerts_has_adj hGc_valid hh4 W hv
    have hQvw : Q.adj.Adj v w := hadj ▸ ((hGc_adj_iff v w).mp hvw).1
    have hv1 := (hQ_iso v w hQvw).1
    have hvcl := hcomp_clean v hv
    refine Finset.mem_sdiff.mpr ⟨?_, fun hm => ?_⟩
    · rcases Finset.mem_insert.mp hv1 with hvy | hvU
      · exact absurd (hvy.symm ▸ Finset.mem_union_left _ (Finset.mem_insert_self y X)) hvcl
      · exact hvU
    · rcases Finset.mem_union.mp hm with h1 | h2
      · exact hvcl (Finset.mem_union_left _ (Finset.mem_insert_of_mem h1))
      · exact hvcl (Finset.mem_union_right _ h2)
  exact ⟨W, hW_flat, hW_noY, hcomp_clean, hcomp_sub_U, hGc_adj_iff⟩

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2000000 in
private lemma irrelevantSiteFormulaOf_mpr {a kApex q lam η μ M_snap z mA : ℕ}
    {C : ColoredGraph (a + 1)} (hmA : mA ≤ kApex)
    {fAp : Fin mA → ℕ} (hfAp_lt : ∀ i, fAp i < C.n)
    {SA SPer SCompInt SComp SZ SMarks SD SB : Finset ℕ}
    (hSA_sub : SA ⊆ Finset.range C.n)
    (hSPer_sub : SPer ⊆ Finset.range C.n) (hSCompInt_sub : SCompInt ⊆ Finset.range C.n)
    (hSComp_sub : SComp ⊆ Finset.range C.n) (hSZ_sub : SZ ⊆ Finset.range C.n)
    (hSMarks_sub : SMarks ⊆ Finset.range C.n) (hSD_sub : SD ⊆ Finset.range C.n)
    (hSB_sub : SB ⊆ Finset.range C.n)
    {fWall : Fin (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length → ℕ}
    (hfWall_lt : ∀ i, fWall i < C.n)
    {fWallP : Fin (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length → Finset ℕ}
    (hfWallP_sub : ∀ k, fWallP k ⊆ Finset.range C.n)
    {fWallE : Fin (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length → Finset (Sym2 ℕ)}
    (hfWallE_sub : ∀ k, fWallE k ⊆ C.edges)
    {fPart : Fin ((8 * (q + 2)) * (8 * (q + 2))) → Finset ℕ}
    (hfPart_sub : ∀ idx, fPart idx ⊆ Finset.range C.n)
    (hav : (vAvoidsColors (a + 1) le_rfl 0).Sat C
      { vEnv := fun _ => z, eEnv := fun _ => s(0, 0), vsEnv := fun _ => ∅, esEnv := fun _ => ∅ })
    (hapD : (conj ((List.range mA).flatMap fun i =>
      (List.range (mA - (i + 1))).map fun d' => .neg (.vEq (1 + i) (1 + (i + 1 + d'))))).Sat C
      { vEnv := fun v => if h : 1 ≤ v ∧ v < 1 + mA then fAp ⟨v - 1, by wr_omega⟩ else z
        eEnv := fun _ => s(0, 0), vsEnv := Function.update (fun _ => ∅) 0 SA, esEnv := fun _ => ∅ })
    (hapC : (conj ((List.range mA).map fun i => vAvoidsColors (a + 1) le_rfl (1 + i))).Sat C
      { vEnv := fun v => if h : 1 ≤ v ∧ v < 1 + mA then fAp ⟨v - 1, by wr_omega⟩ else z
        eEnv := fun _ => s(0, 0), vsEnv := Function.update (fun _ => ∅) 0 SA, esEnv := fun _ => ∅ })
    (hvsA :
      let N := 8 * (q + 2)
      let h := 3 * N + 16
      let nv := (folioApexWallCoords h).length
      let vScr := 1 + kApex + nv + M_snap + η
      (allV vScr (iffForm (.vMem vScr 0) (disj ((List.range mA).map fun i => .vEq vScr (1 + i))))).Sat C
      { vEnv := fun v => if h : 1 ≤ v ∧ v < 1 + mA then fAp ⟨v - 1, by wr_omega⟩ else z
        eEnv := fun _ => s(0, 0), vsEnv := Function.update (fun _ => ∅) 0 SA, esEnv := fun _ => ∅ })
    (hbody :
      let N := 8 * (q + 2)
      let h := 3 * N + 16
      let nv := (folioApexWallCoords h).length
      let ne := (folioApexWallEdges h).length
      let vWallBase := 1 + kApex
      let vSnapBase := vWallBase + nv
      let vScr := vSnapBase + M_snap + η
      let vsPartBase := 8 + ne
      let vsSnapPBase := vsPartBase + N * N
      let vsScr := vsSnapPBase + (M_snap + η)
      let envInner := folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart
      (conj ((List.range nv).flatMap fun i =>
        (List.range (nv - (i + 1))).map fun d' =>
          .neg (.vEq (vWallBase + i) (vWallBase + (i + 1 + d'))))).Sat C envInner ∧
      (conj ((List.range nv).map fun i =>
        .and (vAvoidsColors (a + 1) le_rfl (vWallBase + i)) (.neg (.vMem (vWallBase + i) 0)))).Sat C envInner ∧
      (conj ((List.range ne).map fun k =>
        let e := (folioApexWallEdges h).getD k (0, 0)
        .and (simplePathForm vScr (vScr + 1) vsScr (8 + k) (0 + k) (vWallBase + e.1) (vWallBase + e.2))
          (.and (vsAvoidsColors vScr (a + 1) le_rfl (8 + k))
            (.and (vDisjointAt vScr (8 + k) 0)
              (conj ((List.range nv).filterMap fun w =>
                if w ≠ e.1 && w ≠ e.2 then some (.neg (.vMem (vWallBase + w) (8 + k))) else none)))))).Sat C envInner ∧
      (conj ((List.range ne).flatMap fun k₁ =>
        let e₁ := (folioApexWallEdges h).getD k₁ (0, 0)
        (List.range (ne - (k₁ + 1))).map fun d' =>
          let k₂ := k₁ + 1 + d'
          let e₂ := (folioApexWallEdges h).getD k₂ (0, 0)
          .neg (.existsV vScr
            (.and (.vMem vScr (8 + k₁))
              (.and (.vMem vScr (8 + k₂))
                (.and (.neg (.vEq vScr (vWallBase + e₁.1)))
                  (.and (.neg (.vEq vScr (vWallBase + e₁.2)))
                    (.and (.neg (.vEq vScr (vWallBase + e₂.1)))
                      (.neg (.vEq vScr (vWallBase + e₂.2))))))))))).Sat C envInner ∧
      (allV vScr (iffForm (.vMem vScr 1)
        (disj ((folioApexWallPerimEdgeIdxs h).map fun k => .vMem vScr (8 + k))))).Sat C envInner ∧
      (MSO2Formula.and (vsAvoidsColors vScr (a + 1) le_rfl 2)
        (.and (vDisjointAt vScr 2 0)
          (.and (vDisjointAt vScr 2 1)
            (.and (.vMem (vWallBase + folioApexWallInnerIdx h) 2)
              (.and (vConnectedAt vScr (vScr + 1) vsScr 2)
                (.neg (.existsV vScr (.existsV (vScr + 1)
                  (.and (.vMem vScr 2)
                    (.and (vAvoidsColors (a + 1) le_rfl (vScr + 1))
                      (.and (.neg (.vMem (vScr + 1) 0))
                        (.and (.neg (.vMem (vScr + 1) 1))
                          (.and (.neg (.vMem (vScr + 1) 2)) (adj vScr (vScr + 1))))))))))))))).Sat C envInner ∧
      (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 3) (orForm (.vMem vScr 1) (.vMem vScr 2))))
        (.and
          (.neg (.existsV vScr (.existsV (vScr + 1)
            (.and (.vMem vScr 3) (.and (.col ⟨a, Nat.lt_succ_self a⟩ (vScr + 1)) (adj vScr (vScr + 1)))))))
          (noCrossForm vScr (vScr + 1) vsScr (vsScr + 1) (vsScr + 2) 3
            (vWallBase + folioApexWallCornerIdx h ⟨0, by decide⟩)
            (vWallBase + folioApexWallCornerIdx h ⟨1, by decide⟩)
            (vWallBase + folioApexWallCornerIdx h ⟨2, by decide⟩)
            (vWallBase + folioApexWallCornerIdx h ⟨3, by decide⟩)))).Sat C envInner ∧
      (linkedBag4Form vScr (vScr + 1) (vScr + 2) (vScr + 3) (vScr + 4) (vScr + 5)
        vsScr (vsScr + 1) (vsScr + 2) (vsScr + 3) (vsScr + 4) 3 4
        (vWallBase + folioApexWallCornerIdx h ⟨0, by decide⟩)
        (vWallBase + folioApexWallCornerIdx h ⟨1, by decide⟩)
        (vWallBase + folioApexWallCornerIdx h ⟨2, by decide⟩)
        (vWallBase + folioApexWallCornerIdx h ⟨3, by decide⟩)).Sat C envInner ∧
      (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 5)
          (.and (.vMem vScr 4) (orForm (.vMem vScr 1)
            (.existsVS vsScr (.and (vSubsetAt (vScr + 1) vsScr 3)
              (.and (vDisjointAt (vScr + 1) vsScr 4)
                (.and (vConnectedAt (vScr + 1) (vScr + 2) (vsScr + 1) vsScr)
                  (.and (.existsV (vScr + 1) (.and (.vMem (vScr + 1) vsScr) (.vMem (vScr + 1) 1)))
                        (vAdjSetAt (vScr + 1) vScr vsScr))))))))))
        (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 5)).Sat C envInner ∧
      (MSO2Formula.and (vSubsetAt vScr 6 4)
        (.and (vDisjointAt vScr 6 5)
          (.and (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 6)
            (allV vScr (allV (vScr + 1)
              (impForm (.and (.vMem vScr 6)
                             (torsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))
                       (orForm (.vMem (vScr + 1) 6) (.vMem (vScr + 1) 5)))))))).Sat C envInner ∧
      (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 7)
          (.and (.vMem vScr 6) (.existsV (vScr + 1)
            (.and (.vMem (vScr + 1) 5) (torsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))))))
        (.and (vNonemptyAt vScr 7)
          (.existsVS (vsScr + 3) (.and
            (allV vScr (iffForm (.vMem vScr (vsScr + 3)) (.and (.vMem vScr 4) (.neg (.vMem vScr 6)))))
            (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 (vsScr + 3)))))).Sat C envInner ∧
      (MSO2Formula.and (conj ((List.range (N * N)).map fun idx =>
          .and (vSubsetAt vScr (vsPartBase + idx) 6)
               (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 (vsPartBase + idx))))
        (.and (conj ((List.range (N * N)).flatMap fun i =>
            (List.range (N * N - (i + 1))).map fun d' =>
              vDisjointAt vScr (vsPartBase + i) (vsPartBase + (i + 1 + d'))))
          (.and (allV vScr (impForm (.vMem vScr 6)
              (disj ((List.range (N * N)).map fun idx => .vMem vScr (vsPartBase + idx)))))
            (.and (conj ((List.range N).flatMap fun r =>
                (List.range (N - 1)).map fun c =>
                  torsoJoinForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4
                    (vsPartBase + r * N + c) (vsPartBase + r * N + (c + 1))))
              (conj ((List.range (N - 1)).flatMap fun r =>
                (List.range N).map fun c =>
                  torsoJoinForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4
                    (vsPartBase + r * N + c) (vsPartBase + (r + 1) * N + c))))))).Sat C envInner ∧
      (disj ((List.finRange 3).flatMap fun bi =>
        (List.finRange 3).map fun bj =>
          blockStampBody a mA q lam η μ M_snap bi bj 1 vSnapBase vScr 3 4 6 7 vsPartBase vsSnapPBase vsScr ne)).Sat C envInner) :
    (irrelevantSiteFormulaOf a kApex q lam η μ M_snap).HoldsOne C z := by
  unfold MSO2Formula.HoldsOne irrelevantSiteFormulaOf
  refine ⟨hav, ?_⟩
  rw [sat_disj]
  refine ⟨_, List.mem_map.mpr ⟨mA, List.mem_range.mpr (by wr_omega), rfl⟩, ?_⟩
  rw [sat_exVRange]
  refine ⟨fAp, hfAp_lt, SA, hSA_sub, hapD, hapC, hvsA, ?_⟩
  rw [sat_exVRange]
  refine ⟨fWall, hfWall_lt, SPer, hSPer_sub, SCompInt, hSCompInt_sub, SComp, hSComp_sub,
    SZ, hSZ_sub, SMarks, hSMarks_sub, SD, hSD_sub, SB, hSB_sub, ?_⟩
  rw [sat_exVSRange']
  refine ⟨fWallP, hfWallP_sub, ?_⟩
  rw [sat_exESRange]
  refine ⟨fWallE, hfWallE_sub, ?_⟩
  rw [sat_exVSRange']
  refine ⟨fPart, hfPart_sub, ?_⟩
  refine sat_eq_env_symm (e₂ := folioApexEnvInner z mA kApex
    (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length
    (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length (8 * (q + 2))
    fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart) ?_
    (env_eq_of_fields rfl rfl (by
      funext v; dsimp only [folioApexEnvInner]
      exact dite_congr rfl (fun _ => rfl) fun _ =>
        dite_congr rfl (fun _ => rfl) fun _ => vsEnv_eq_chain v) rfl)
  exact hbody

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2000000 in
private lemma folioApexComplete_sat {F Q : Graph} (hF : F.IsValid) (hQ : Q.IsValid)
    {U_cur U_full X A_wall : Finset ℕ} (hU_full : U_full ⊆ Finset.range F.n)
    (hXU : X ⊆ U_cur) (hU_sub : U_cur ⊆ U_full)
    {a y z δ_star t kApex q lam η μ M_snap : ℕ} {C : ColoredGraph (a + 1)}
    (hM_eq : M_snap = 3 * (δ_star + t))
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    {xOf : Fin a → ℕ}
    (hcolX : ∀ i : Fin a, C.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {xOf i})
    (hxOf_mem : ∀ v, v ∈ X ↔ ∃ i : Fin a, xOf i = v)
    (hcolY : C.color ⟨a, Nat.lt_succ_self a⟩ = {y})
    (hy_notU : y ∉ U_cur)
    (hU_Q : U_cur ⊆ Finset.range Q.n)
    (hQ_adj_U : ∀ u ∈ U_cur, ∀ v ∈ U_cur, Q.adj.Adj u v ↔ F.adj.Adj u v)
    (hlam2 : 2 ≤ lam) (hμ1 : 1 ≤ μ)
    (hA_wall_sub : A_wall ⊆ U_cur \ X)
    (hA_wall_card : A_wall.card ≤ kApex)
    (W : Wall (deleteVertsGraph Q (insert y X ∪ A_wall)) (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16))
    (hW_flat : W.IsFlat) (hW_noY : ∀ v ∈ W.compassVerts, ¬ Q.adj.Adj y v)
    (hcomp_clean : ∀ v ∈ W.compassVerts, v ∉ insert y X ∪ A_wall)
    (hcomp_sub_U : ∀ v ∈ W.compassVerts, v ∈ U_cur \ (X ∪ A_wall))
    (hcomp_sub_Ufull : ∀ v ∈ W.compassVerts, v ∈ U_full \ (X ∪ A_wall))
    (hGc_adj_iff : ∀ u v, (deleteVertsGraph Q (insert y X ∪ A_wall)).adj.Adj u v ↔
      C.adj.Adj u v ∧ u ∉ insert y X ∪ A_wall ∧ v ∉ insert y X ∪ A_wall)
    (hAdj_Gc : ∀ x ∈ W.compassVerts, ∀ y' ∈ W.compassVerts,
      C.adj.Adj x y' ↔ (deleteVertsGraph Q (insert y X ∪ A_wall)).adj.Adj x y')
    (hAdj_comp : ∀ x ∈ W.compassVerts, ∀ y' ∈ W.compassVerts,
      C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y')
    (PG : PublicGridData W) (DG : DiskPlaneGraphData PG F.n) (I : FlpszInstance)
    (hIA : I.A = X ∪ A_wall) (hIt : I.t = t) (hIδ : I.δ_star = δ_star)
    (hIroots : I.G.roots = X)
    (hIadj : I.G.graph.adj = (rootedGraphOfInduced F hF U_full X hU_full (hXU.trans hU_sub)).graph.adj)
    (hIG0_verts : I.D.G0.verts = PG.D ∪ DG.Fresh)
    (hIdiskExt : ∀ (W' : Workspace I.D.plane (2 * q)), W'.verts ⊆ PG.D →
      ∀ ℓ' x, x ∈ I.diskExtVerts W' ℓ' ↔
        x ∈ W'.diskVerts ℓ' ∨
        (x < W.compassGraph.n ∧ x ∈ W.compassVerts ∧ x ∉ PG.Z ∧
          (omittedCompNbrs W.compassGraph PG.Z x).Nonempty ∧
          omittedCompNbrs W.compassGraph PG.Z x ⊆ W'.diskVerts ℓ'))
    (W_ws : Workspace I.D.plane (2 * q))
    (hW_sub_D' : W_ws.verts ⊆ PG.D)
    (hW_cell' : ∀ (i j : Fin (2 * q)), W_ws.cell i j =
      PG.Part ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bi.2; wr_omega : PG.bi.1 ≤ 2); have := i.2; wr_omega⟩
        ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bj.2; wr_omega : PG.bj.1 ≤ 2); have := j.2; wr_omega⟩)
    {s : ℕ} (hstamp : I.IsRedundantStamp W_ws lam η μ s)
    (hlt_rc : q - 1 - (lam * s - 1) < 2 * q)
    (hz_cell : z ∈ W_ws.cell ⟨q - 1 - (lam * s - 1), hlt_rc⟩ ⟨q - 1 - (lam * s - 1), hlt_rc⟩)
    (hz_comp : z ∈ W.compassVerts) :
    (irrelevantSiteFormulaOf a kApex q lam η μ M_snap).HoldsOne C z := by
  classical
  let N := 8 * (q + 2)
  let h := 3 * N + 16
  let nv := (folioApexWallCoords h).length
  let ne := (folioApexWallEdges h).length
  have hh4 : 4 ≤ h := by dsimp [h, N]; wr_omega
  let G_clean : Graph := deleteVertsGraph Q (insert y X ∪ A_wall)
  have havoid_iff : ∀ v : ℕ, (∀ c : Fin (a + 1), v ∉ C.color ⟨c.1, lt_of_lt_of_le c.2 le_rfl⟩) ↔
      v ∉ insert y X := by
    intro v; constructor
    · intro h' hv
      rcases Finset.mem_insert.mp hv with rfl | hvX
      · exact h' ⟨a, Nat.lt_succ_self a⟩ (by simp [hcolY])
      · obtain ⟨i, rfl⟩ := (hxOf_mem v).mp hvX
        exact h' ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (by simp [hcolX i])
    · intro hv c hc
      by_cases hca : c.1 < a
      · have hceq : (⟨c.1, lt_of_lt_of_le c.2 le_rfl⟩ : Fin (a + 1)) = ⟨c.1, Nat.lt_succ_of_lt hca⟩ := Fin.ext rfl
        rw [hceq, hcolX ⟨c.1, hca⟩, Finset.mem_singleton] at hc
        exact hv (Finset.mem_insert_of_mem ((hxOf_mem v).mpr ⟨⟨c.1, hca⟩, hc.symm⟩))
      · have hca' : c.1 = a := by have := c.2; wr_omega
        have hceq : (⟨c.1, lt_of_lt_of_le c.2 le_rfl⟩ : Fin (a + 1)) = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext hca'
        rw [hceq, hcolY, Finset.mem_singleton] at hc
        exact hv (Finset.mem_insert.mpr (Or.inl hc))
  let mA := A_wall.card
  have hmA_le : mA ≤ kApex := hA_wall_card
  have hAlen : A_wall.toList.length = mA := Finset.length_toList A_wall
  have hAnd : A_wall.toList.Nodup := Finset.nodup_toList A_wall
  let fAp : Fin mA → ℕ := fun i => A_wall.toList[i.1]'(hAlen.symm ▸ i.2)
  have hfAp_mem : ∀ i : Fin mA, fAp i ∈ A_wall := fun i => Finset.mem_toList.mp (List.getElem_mem _)
  have hfAp_surj : ∀ v ∈ A_wall, ∃ i : Fin mA, fAp i = v := fun v hv => by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hv)
    exact ⟨⟨k, hAlen ▸ hk⟩, hget⟩
  have hfAp_inj : Function.Injective fAp := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hAnd).mp hij)
  have hfAp_lt : ∀ i : Fin mA, fAp i < C.n := fun i =>
    hn ▸ Finset.mem_range.mp (hU_Q (Finset.mem_sdiff.mp (hA_wall_sub (hfAp_mem i))).1)
  have hA_sub_C : A_wall ⊆ Finset.range C.n := fun v hv =>
    hn ▸ hU_Q (Finset.mem_sdiff.mp (hA_wall_sub hv)).1
  let fWall : Fin nv → ℕ := fun i =>
    let p := (folioApexWallCoords h).getD i.1 (0, 0)
    W.subdiv.vertMap (gridVertex (2 * h) p.1 p.2)
  have hfWall_lt : ∀ i : Fin nv, fWall i < C.n := fun i => by
    have hm : gridVertex (2 * h) ((folioApexWallCoords h).getD i.1 (0, 0)).1 ((folioApexWallCoords h).getD i.1 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨i.1, i.2, rfl⟩
    exact hn ▸ W.subdiv.vertMap_lt _ hm
  have hfWall_inj : Function.Injective fWall := fun i j hij => by
    have hm1 : gridVertex (2 * h) ((folioApexWallCoords h).getD i.1 (0, 0)).1 ((folioApexWallCoords h).getD i.1 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨i.1, i.2, rfl⟩
    have hm2 : gridVertex (2 * h) ((folioApexWallCoords h).getD j.1 (0, 0)).1 ((folioApexWallCoords h).getD j.1 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨j.1, j.2, rfl⟩
    exact Fin.ext (folioApexWallCoords_gridVertex_inj i.2 j.2 (W.subdiv.vertMap_inj _ hm1 _ hm2 hij))
  have hwallWalk_ex : ∀ k : Fin ne,
      let e := (folioApexWallEdges h).getD k.1 (0, 0)
      let p₁ := (folioApexWallCoords h).getD e.1 (0, 0)
      let p₂ := (folioApexWallCoords h).getD e.2 (0, 0)
      let P := W.subdiv.edgePath s(gridVertex (2 * h) p₁.1 p₁.2, gridVertex (2 * h) p₂.1 p₂.2)
      ∃ (he1 : e.1 < nv) (he2 : e.2 < nv) (wC : C.adj.Walk (fWall ⟨e.1, he1⟩) (fWall ⟨e.2, he2⟩)),
        wC.IsPath ∧ wC.support.toFinset = P.verts.toFinset ∧ wC.edges.toFinset ⊆ C.edges := by
    intro k
    have hsp := folioApexWallEdges_getD_spec k.2
    wr_set e := (folioApexWallEdges h).getD k.1 (0, 0)
    have he1 : e.1 < nv := by wr_omega
    have he2 : e.2 < nv := hsp.2.1
    have hu1 : gridVertex (2 * h) ((folioApexWallCoords h).getD e.1 (0, 0)).1 ((folioApexWallCoords h).getD e.1 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨e.1, he1, rfl⟩
    have hu2 : gridVertex (2 * h) ((folioApexWallCoords h).getD e.2 (0, 0)).1 ((folioApexWallCoords h).getD e.2 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨e.2, he2, rfl⟩
    have hval := W.subdiv.edgePath_valid _ hu1 _ hu2 hsp.2.2.2
    wr_set P := W.subdiv.edgePath s(gridVertex (2 * h) ((folioApexWallCoords h).getD e.1 (0, 0)).1 ((folioApexWallCoords h).getD e.1 (0, 0)).2,
      gridVertex (2 * h) ((folioApexWallCoords h).getD e.2 (0, 0)).1 ((folioApexWallCoords h).getD e.2 (0, 0)).2)
    obtain ⟨wG, hwG_path, hwG_sup⟩ := pathIn_to_walk_exact hval.1
    let toC : G_clean.adj →g C.adj := ⟨id, fun h => ((hGc_adj_iff _ _).mp h).1⟩
    have hwalk_edges_sub : ∀ {a' b' : ℕ} (q : C.adj.Walk a' b'), q.edges.toFinset ⊆ C.edges := by
      intro a' b' q ed hed
      rw [List.mem_toFinset] at hed
      have : ∀ {s t : ℕ} (p : C.adj.Walk s t), ∀ e' ∈ p.edges, e' ∈ C.edges := by
        intro s t p; induction p with
        | nil => intro _ h; simp at h
        | @cons x y' _ hxy _ ih =>
          intro e' he'; rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
          rcases he' with rfl | hr
          · exact hxy.2
          · exact ih e' hr
      exact this q ed hed
    refine ⟨he1, he2, ?_⟩
    rcases hval.2 with ⟨hf, hl⟩ | ⟨hf, hl⟩
    · have hcast : ∀ {a' b' : ℕ} (ha : a' = fWall ⟨e.1, he1⟩) (hb : b' = fWall ⟨e.2, he2⟩)
          (q : G_clean.adj.Walk a' b'), q.IsPath → q.support = P.verts →
          ∃ wC : C.adj.Walk (fWall ⟨e.1, he1⟩) (fWall ⟨e.2, he2⟩),
            wC.IsPath ∧ wC.support.toFinset = P.verts.toFinset ∧ wC.edges.toFinset ⊆ C.edges := by
        rintro _ _ rfl rfl q hqp hqs
        have hmap_id : List.map (⇑toC) q.support = q.support := List.map_id q.support
        refine ⟨q.map toC, ?_, ?_, hwalk_edges_sub _⟩
        · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map, hmap_id]; exact hqp.support_nodup
        · rw [SimpleGraph.Walk.support_map, hmap_id, hqs]
      exact hcast hf hl wG hwG_path hwG_sup
    · have hcast : ∀ {a' b' : ℕ} (ha : a' = fWall ⟨e.2, he2⟩) (hb : b' = fWall ⟨e.1, he1⟩)
          (q : G_clean.adj.Walk a' b'), q.IsPath → q.support = P.verts →
          ∃ wC : C.adj.Walk (fWall ⟨e.1, he1⟩) (fWall ⟨e.2, he2⟩),
            wC.IsPath ∧ wC.support.toFinset = P.verts.toFinset ∧ wC.edges.toFinset ⊆ C.edges := by
        rintro _ _ rfl rfl q hqp hqs
        have hmap_id : List.map (⇑toC) q.support.reverse = q.support.reverse := List.map_id _
        refine ⟨(q.reverse).map toC, ?_, ?_, hwalk_edges_sub _⟩
        · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_reverse, hmap_id]
          exact List.nodup_reverse.mpr hqp.support_nodup
        · rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_reverse, hmap_id, hqs]; simp
      exact hcast hf hl wG hwG_path hwG_sup
  choose he1_of he2_of wCOf hwCOf_path hwCOf_sup hwCOf_edges using hwallWalk_ex
  let fWallP : Fin ne → Finset ℕ := fun k => (wCOf k).support.toFinset
  let fWallE : Fin ne → Finset (Sym2 ℕ) := fun k => (wCOf k).edges.toFinset
  have hfWallP_sub : ∀ k : Fin ne, fWallP k ⊆ Finset.range C.n := fun k x hx => by
    dsimp only [fWallP] at hx
    rw [hwCOf_sup k, List.mem_toFinset] at hx
    have hsp := folioApexWallEdges_getD_spec k.2
    have hu1 : gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).1 (0, 0)).1
        ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).1 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨_, he1_of k, rfl⟩
    have hu2 : gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).2 (0, 0)).1
        ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).2 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨_, he2_of k, rfl⟩
    exact Finset.mem_range.mpr (hn.symm ▸ (W.subdiv.edgePath_valid _ hu1 _ hu2 hsp.2.2.2).1.2.2.2.1 x hx)
  let SPer : Finset ℕ := (Finset.range C.n).filter fun x => x ∈ W.perimeterVerts
  let SComp : Finset ℕ := (Finset.range C.n).filter fun x => x ∈ W.compassVerts
  let SCompInt : Finset ℕ := SComp \ SPer
  have hSPer_iff : ∀ x, x ∈ SPer ↔ x ∈ W.perimeterVerts := fun x => by
    simp only [SPer, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hx; exact hn.symm ▸ W.compassVerts_lt (by wr_omega) (by wr_omega) (Or.inl hx)
  have hSComp_iff : ∀ x, x ∈ SComp ↔ x ∈ W.compassVerts := fun x => by
    simp only [SComp, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hx; exact hn.symm ▸ W.compassVerts_lt (by wr_omega) (by wr_omega) hx
  have hSCompInt_iff : ∀ x, x ∈ SCompInt ↔ x ∈ W.compassVerts ∧ x ∉ W.perimeterVerts := fun x => by
    simp only [SCompInt, Finset.mem_sdiff, hSComp_iff, hSPer_iff]
  have hSPer_sub : SPer ⊆ Finset.range C.n := Finset.filter_subset _ _
  have hSComp_sub : SComp ⊆ Finset.range C.n := Finset.filter_subset _ _
  have hSCompInt_sub : SCompInt ⊆ Finset.range C.n := Finset.sdiff_subset.trans hSComp_sub
  have hSZ_sub : PG.Z ⊆ Finset.range C.n := fun x hx => hSComp_sub ((hSComp_iff x).mpr (PG.hZ_comp x hx))
  have hSMarks_sub : PG.Marks ⊆ Finset.range C.n := PG.hMarks_sub.trans hSZ_sub
  have hSD_sub : PG.D ⊆ Finset.range C.n := (PG.hD_sub.trans Finset.sdiff_subset).trans hSZ_sub
  have hSB_sub : PG.B ⊆ Finset.range C.n := PG.hB_sub.trans hSD_sub
  let fPart : Fin (N * N) → Finset ℕ := fun idx =>
    PG.Part ⟨idx.1 / N, Nat.div_lt_of_lt_mul idx.2⟩ ⟨idx.1 % N, Nat.mod_lt idx.1 (by dsimp [N]; wr_omega)⟩
  have hfPart_sub : ∀ idx : Fin (N * N), fPart idx ⊆ Finset.range C.n := fun idx =>
    (PG.hP_sub _ _).trans hSD_sub
  have hfPart_rc : ∀ (r c : Fin N) (hidx : r.1 * N + c.1 < N * N), fPart ⟨r.1 * N + c.1, hidx⟩ = PG.Part r c := by
    intro r c hidx
    dsimp only [fPart]
    have hNpos : 0 < N := by dsimp [N]; wr_omega
    have hdiv : (r.1 * N + c.1) / N = r.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt c.2, Nat.zero_add]
    have hmod : (r.1 * N + c.1) % N = c.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
    congr 1 <;> exact Fin.ext (by assumption)
  -- Assemble via `irrelevantSiteFormulaOf_mpr` (zero unfolding of `irrelevantSiteFormulaOf` here!)
  let vApBase := 1
  let vWallBase := 1 + kApex
  let vSnapBase := vWallBase + nv
  let vScr := vSnapBase + M_snap + η
  let vsPartBase := 8 + ne
  let vsSnapPBase := vsPartBase + N * N
  let vsScr := vsSnapPBase + (M_snap + η)
  have hav : (vAvoidsColors (a + 1) le_rfl 0).Sat C
      { vEnv := fun _ => z, eEnv := fun _ => s(0, 0), vsEnv := fun _ => ∅, esEnv := fun _ => ∅ } := by
    rw [sat_vAvoidsColors]
    exact (havoid_iff z).mpr (fun hm => hcomp_clean z hz_comp (Finset.mem_union_left _ hm))
  have hapD : (conj ((List.range mA).flatMap fun i =>
      (List.range (mA - (i + 1))).map fun d' => .neg (.vEq (1 + i) (1 + (i + 1 + d'))))).Sat C
      { vEnv := fun v => if h : 1 ≤ v ∧ v < 1 + mA then fAp ⟨v - 1, by wr_omega⟩ else z
        eEnv := fun _ => s(0, 0), vsEnv := Function.update (fun _ => ∅) 0 A_wall, esEnv := fun _ => ∅ } := by
    rw [sat_conj']; intro φ hφ
    obtain ⟨i, hi, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hi hd'
    dsimp only [MSO2Formula.Sat]
    rw [dite_eq_left_of_eq_true (eq_true (by wr_omega)), dite_eq_left_of_eq_true (eq_true (by wr_omega))]
    intro heq
    have := congrArg Fin.val (hfAp_inj heq); dsimp at this; wr_omega
  have hapC : (conj ((List.range mA).map fun i => vAvoidsColors (a + 1) le_rfl (1 + i))).Sat C
      { vEnv := fun v => if h : 1 ≤ v ∧ v < 1 + mA then fAp ⟨v - 1, by wr_omega⟩ else z
        eEnv := fun _ => s(0, 0), vsEnv := Function.update (fun _ => ∅) 0 A_wall, esEnv := fun _ => ∅ } := by
    rw [sat_conj']; intro φ hφ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ; rw [List.mem_range] at hi
    rw [sat_vAvoidsColors]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
    refine (havoid_iff _).mpr fun hm => ?_
    have hmA := hA_wall_sub (hfAp_mem ⟨1 + i - 1, by wr_omega⟩)
    rcases Finset.mem_insert.mp hm with heq | hX
    · exact hy_notU (heq ▸ (Finset.mem_sdiff.mp hmA).1)
    · exact (Finset.mem_sdiff.mp hmA).2 hX
  have hvsA : (allV vScr (iffForm (.vMem vScr 0) (disj ((List.range mA).map fun i => .vEq vScr (1 + i))))).Sat C
      { vEnv := fun v => if h : 1 ≤ v ∧ v < 1 + mA then fAp ⟨v - 1, by wr_omega⟩ else z
        eEnv := fun _ => s(0, 0), vsEnv := Function.update (fun _ => ∅) 0 A_wall, esEnv := fun _ => ∅ } := by
    rw [sat_allV]; intro v _; rw [sat_iffForm]
    simp only [MSO2Formula.Sat, Function.update_self, sat_disj, List.mem_map, List.mem_range]
    constructor
    · intro hvA
      obtain ⟨i, rfl⟩ := hfAp_surj v hvA
      refine ⟨_, ⟨i.1, i.2, rfl⟩, ?_⟩
      dsimp only [MSO2Formula.Sat]
      rw [Function.update_self, Function.update_of_ne (by dsimp [vScr, vSnapBase, vWallBase]; wr_omega : 1 + i.1 ≠ vScr),
        dite_eq_left_of_eq_true (eq_true (by wr_omega))]
      exact congrArg fAp (Fin.ext (by dsimp only; wr_omega))
    · rintro ⟨_, ⟨i, hi, rfl⟩, heq⟩
      dsimp only [MSO2Formula.Sat] at heq
      rw [Function.update_self, Function.update_of_ne (by dsimp [vScr, vSnapBase, vWallBase]; wr_omega : 1 + i ≠ vScr),
        dite_eq_left_of_eq_true (eq_true (by wr_omega))] at heq
      rw [heq]; exact hfAp_mem _
  let envInner : MSO2Formula.Env :=
    folioApexEnvInner z mA kApex nv ne N fAp fWall A_wall SPer SCompInt SComp PG.Z PG.Marks PG.D PG.B fWallP fWallE fPart
  have heV0 : envInner.vEnv 0 = z := folioApexEnvInner_v0
  have heVAp : ∀ i : Fin mA, envInner.vEnv (1 + i.1) = fAp i := folioApexEnvInner_vAp hmA_le
  have heVWall : ∀ i : Fin nv, envInner.vEnv (vWallBase + i.1) = fWall i := folioApexEnvInner_vWall
  have heVSA : envInner.vsEnv 0 = A_wall := folioApexEnvInner_vs0
  have heVSPer : envInner.vsEnv 1 = SPer := folioApexEnvInner_vs1
  have heVSCI : envInner.vsEnv 2 = SCompInt := folioApexEnvInner_vs2
  have heVSComp : envInner.vsEnv 3 = SComp := folioApexEnvInner_vs3
  have heVSZ : envInner.vsEnv 4 = PG.Z := folioApexEnvInner_vs4
  have heVSMarks : envInner.vsEnv 5 = PG.Marks := folioApexEnvInner_vs5
  have heVSD : envInner.vsEnv 6 = PG.D := folioApexEnvInner_vs6
  have heVSB : envInner.vsEnv 7 = PG.B := folioApexEnvInner_vs7
  have heVSWallP : ∀ k : Fin ne, envInner.vsEnv (8 + k.1) = fWallP k := folioApexEnvInner_vsWallP
  have heVSPart : ∀ idx : Fin (N * N), envInner.vsEnv (vsPartBase + idx.1) = fPart idx := folioApexEnvInner_vsPart
  have heESWallE : ∀ k : Fin ne, envInner.esEnv (0 + k.1) = fWallE k := folioApexEnvInner_esWall
  have hW_corner : ∀ j : Fin 4, envInner.vEnv (vWallBase + folioApexWallCornerIdx h j) = W.corner j := fun j => by
    have ⟨hidx_lt, hgv⟩ := folioApexWallCornerIdx_spec (by wr_omega : 2 ≤ h) j
    rw [heVWall ⟨folioApexWallCornerIdx h j, hidx_lt⟩, Wall.corner]; dsimp only [fWall]; rw [hgv]
  have hW_vInner : envInner.vEnv (vWallBase + folioApexWallInnerIdx h) =
      W.subdiv.vertMap (gridVertex (2 * h) 1 2) := by
    have ⟨hidx_lt, hget, _, _⟩ := folioApexWallInnerIdx_spec hh4
    rw [heVWall ⟨folioApexWallInnerIdx h, hidx_lt⟩]; dsimp only [fWall]; rw [hget]
  have hSComp_lt_G : ∀ x ∈ SComp, x < G_clean.n := fun x hx => hn ▸ Finset.mem_range.mp (hSComp_sub hx)
  have hZ_sub_Comp : PG.Z ⊆ SComp := fun x hx => (hSComp_iff x).mpr (PG.hZ_comp x hx)
  have hAdj_Gc_S : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ G_clean.adj.Adj x y' :=
    fun x hx y' hy' => hAdj_Gc x ((hSComp_iff x).mp hx) y' ((hSComp_iff y').mp hy')
  have hAdj_comp_S : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y' :=
    fun x hx y' hy' => hAdj_comp x ((hSComp_iff x).mp hx) y' ((hSComp_iff y').mp hy')
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    folioApexComplete_wall (M_snap := M_snap) (η := η) hQ rfl rfl rfl rfl rfl rfl rfl hn hadj hcolY havoid_iff W hW_flat hW_noY
      hcomp_clean hGc_adj_iff hfWall_inj (fun _ => rfl) hwCOf_path hwCOf_sup hwCOf_edges
      hfWallP_sub hSPer_iff hSComp_iff hSCompInt_iff hSCompInt_sub hSComp_sub hSComp_lt_G
      hAdj_Gc_S heVWall heVSA heVSPer heVSCI heVSComp heVSWallP heESWallE hW_corner hW_vInner
  have ⟨h8, h9, h10, h11, h12⟩ :=
    folioApexComplete_grid (M_snap := M_snap) (η := η) rfl rfl rfl rfl rfl rfl W PG hfPart_sub hfPart_rc (fun _ => rfl)
      hSPer_iff hSComp_iff hSComp_sub hSZ_sub hSMarks_sub hSD_sub hSB_sub hSComp_lt_G
      hZ_sub_Comp hAdj_comp_S heVSPer heVSComp heVSZ heVSMarks heVSD heVSB heVSPart hW_corner
  have h13 :=
    folioApexComplete_block hF hU_full hXU hU_sub hM_eq hn hadj hcolX hxOf_mem hU_Q hQ_adj_U
      hlam2 hμ1 hmA_le rfl rfl rfl rfl rfl rfl hA_wall_sub hfAp_mem hfAp_surj hfAp_lt
      W PG DG I hIA hIt hIδ hIroots hIadj hIG0_verts hIdiskExt W_ws hW_sub_D' hW_cell'
      hstamp hlt_rc hz_cell hcomp_sub_U hcomp_sub_Ufull hSComp_iff hSComp_sub hSComp_lt_G
      hAdj_comp_S hfPart_sub hfPart_rc heV0 heVAp heVSComp heVSZ heVSD heVSB heVSPart
  exact irrelevantSiteFormulaOf_mpr hmA_le hfAp_lt hA_sub_C hSPer_sub hSCompInt_sub hSComp_sub
    hSZ_sub hSMarks_sub hSD_sub hSB_sub hfWall_lt hfWallP_sub hwCOf_edges hfPart_sub
    hav hapD hapC hvsA ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

set_option maxHeartbeats 2000000 in
private theorem irrelevantSiteFormulaOf_complete {F Q : Graph} (hF : F.IsValid) (hQ : Q.IsValid)
    {U_cur U_full X : Finset ℕ} (hU_full : U_full ⊆ Finset.range F.n)
    (hXU : X ⊆ U_cur) (hU_sub : U_cur ⊆ U_full)
    {p a d y δ_star t kApex q lam η μ M_snap : ℕ} {C : ColoredGraph (a + 1)}
    (hδ_eq : δ_star = folioApexDeltaStar a d)
    (ht_eq : t = folioApexT p a)
    (hkApex_eq : kApex = (p * p + 1).choose 2)
    (hq_eq : q = folioApexQ p a d)
    (hlam_eq : lam = FlpszInstance.flpszLambda GraphMinor.GM22.hBound δ_star t)
    (hη_eq : η = FlpszInstance.flpszEta GraphMinor.GM22.hBound δ_star t)
    (hμ_eq : μ = FlpszInstance.flpszMu δ_star t)
    (hM_eq : M_snap = 3 * (δ_star + t))
    (hp : 2 ≤ p) (hXa : X.card = a)
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    {xOf : Fin a → ℕ}
    (hcolX : ∀ i : Fin a, C.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {xOf i})
    (hxOf_mem : ∀ v, v ∈ X ↔ ∃ i : Fin a, xOf i = v)
    (hcolY : C.color ⟨a, Nat.lt_succ_self a⟩ = {y})
    (hy_lt : y < Q.n) (hy_notU : y ∉ U_cur)
    (hU_Q : U_cur ⊆ Finset.range Q.n)
    (hQ_adj_U : ∀ u ∈ U_cur, ∀ v ∈ U_cur, Q.adj.Adj u v ↔ F.adj.Adj u v)
    (hQ_iso : ∀ u v, Q.adj.Adj u v → u ∈ insert y U_cur ∧ v ∈ insert y U_cur)
    (hQ_y_nbr : ∀ u ∈ U_cur, ∀ s ∈ U_full \ U_cur, F.adj.Adj u s → Q.adj.Adj u y)
    (hnoApex : ¬ HasApexGridMinorOff Q X p)
    (htw : (inducedSubgraph Q (Finset.range Q.n \ insert y X)).TreewidthGt
      (planarForcingBound ((2 * claim13AHeight (p * p + 1) (p * (folioApexCompassWallH p a d + 4) + 4)) ^ 2))) :
    ∃ z ∈ U_cur \ X, (irrelevantSiteFormulaOf a kApex q lam η μ M_snap).HoldsOne C z := by
  classical
  let N := 8 * (q + 2)
  let h := 3 * N + 16
  let nv := (folioApexWallCoords h).length
  let ne := (folioApexWallEdges h).length
  let maxSnapEdges := M_snap + η
  let vApBase := 1
  let vWallBase := vApBase + kApex
  let vSnapBase := vWallBase + nv
  let vScr := vSnapBase + M_snap + η
  let vsA := 0
  let vsPer := 1
  let vsCompInt := 2
  let vsComp := 3
  let vsZ := 4
  let vsMarks := 5
  let vsD := 6
  let vsB := 7
  let vsWallPBase := 8
  let vsPartBase := vsWallPBase + ne
  let vsSnapPBase := vsPartBase + N * N
  let vsScr := vsSnapPBase + maxSnapEdges
  let esWallBase := 0
  let esSnapBase := ne
  have hq1 : 1 ≤ q := hq_eq ▸ one_le_flpszQ_d4 p a d
  have hlam2 : 2 ≤ lam := by rw [hlam_eq, hδ_eq, ht_eq]; exact two_le_flpszLambda_d4 p a d
  have hμ1 : 1 ≤ μ := by rw [hμ_eq, hδ_eq, ht_eq]; exact one_le_flpszMu_d4 p a d
  have hh4 : 4 ≤ h := by dsimp [h, N]; wr_omega
  have hh_eq : folioApexCompassWallH p a d = h := by
    unfold folioApexCompassWallH folioApexInnerWallH folioApexGridN; rw [← hq_eq]
  have hh_even : Even h := ⟨12 * (q + 2) + 8, by dsimp [h, N]; wr_omega⟩
  have hX_Q : X ⊆ Finset.range Q.n := hXU.trans hU_Q
  have hy_notX : y ∉ X := fun h => hy_notU (hXU h)
  -- 1. Extract flat compass wall `W` avoiding `N_Q(y)`!
  obtain ⟨A_raw, W_raw, _hA_raw_sub, hA_raw_card, hW_raw_flat, hW_raw_disj, hW_raw_noY⟩ :=
    exists_flat_compass_avoiding_nbrs hQ hX_Q hy_lt hy_notX hp hh4 hh_even hnoApex (hh_eq ▸ htw)
  -- Replace `A_raw` by `A_wall := A_raw ∩ (U_cur \ X)` and transport `W_raw` to `G_clean`!
  let A_wall : Finset ℕ := A_raw ∩ (U_cur \ X)
  let G_clean : Graph := deleteVertsGraph Q (insert y X ∪ A_wall)
  have hGc_valid : G_clean.IsValid := deleteVertsGraph_isValid hQ _
  have hA_wall_sub : A_wall ⊆ U_cur \ X := Finset.inter_subset_right
  have hA_wall_card : A_wall.card ≤ kApex :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) (hkApex_eq.symm ▸ hA_raw_card)
  obtain ⟨W, hW_flat, hW_noY, hcomp_clean, hcomp_sub_U, hGc_adj_iff⟩ :=
    folioApexComplete_transportWall hQ hh4 hadj hQ_iso W_raw hW_raw_flat hW_raw_disj hW_raw_noY
  -- 2. Build `PG : PublicGridData W`, `DG`, `I`, `W_ws`, and extract a redundant stamp `s` + vertex `z`!
  obtain ⟨PG⟩ := exists_publicGrid_and_Bfree_block hGc_valid hq1 W hW_flat
  have hcomp_sub_Ufull : ∀ v ∈ W.compassVerts, v ∈ U_full \ (X ∪ A_wall) := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp (hcomp_sub_U v hv)
    exact Finset.mem_sdiff.mpr ⟨hU_sub h1, h2⟩
  have hAdj_Gc : ∀ x ∈ W.compassVerts, ∀ y' ∈ W.compassVerts, C.adj.Adj x y' ↔ G_clean.adj.Adj x y' :=
    fun x hx y' hy' => by rw [hGc_adj_iff]; exact ⟨fun h => ⟨h, hcomp_clean x hx, hcomp_clean y' hy'⟩, fun h => h.1⟩
  have hAdj_comp : ∀ x ∈ W.compassVerts, ∀ y' ∈ W.compassVerts, C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y' :=
    fun x hx y' hy' => by rw [hAdj_Gc x hx y' hy', wall_compassGraph_adj_iff W hx hy']
  have hcomp_adj_F : ∀ u ∈ W.compassVerts, ∀ v ∈ W.compassVerts,
      W.compassGraph.adj.Adj u v ↔ F.adj.Adj u v := fun u hu v hv => by
    rw [← hAdj_comp u hu v hv, hadj, hQ_adj_U u (Finset.mem_sdiff.mp (hcomp_sub_U u hu)).1
      v (Finset.mem_sdiff.mp (hcomp_sub_U v hv)).1]
  have hcomp_sep_F : ∀ u ∈ W.compassVerts, ∀ v ∈ U_full \ (X ∪ A_wall),
      F.adj.Adj u v → v ∉ W.compassVerts → u ∈ W.perimeterVerts := by
    intro u hu v hv hFuv hvnC
    have huU := (Finset.mem_sdiff.mp (hcomp_sub_U u hu)).1
    obtain ⟨hvUf, hvNotXA⟩ := Finset.mem_sdiff.mp hv
    have hvU : v ∈ U_cur := by
      by_contra hvnU
      exact hW_noY u hu (hQ_y_nbr u huU v (Finset.mem_sdiff.mpr ⟨hvUf, hvnU⟩) hFuv).symm
    have hv_cl : v ∉ insert y X ∪ A_wall := fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hX
        · exact hy_notU hvU
        · exact hvNotXA (Finset.mem_union_left _ hX)
      · exact hvNotXA (Finset.mem_union_right _ h2)
    have hGc_uv : G_clean.adj.Adj u v :=
      (hGc_adj_iff u v).mpr ⟨hadj.symm ▸ (hQ_adj_U u huU v hvU).mpr hFuv, hcomp_clean u hu, hv_cl⟩
    by_contra hunP
    have hvnP : v ∉ W.perimeterVerts := fun h => hvnC (Or.inl h)
    have hu_in := (wall_compassVerts_eq_union_compOf hGc_valid hh4 W ▸ hu).resolve_left hunP
    have hv_lt : v < G_clean.n := (hGc_valid.adj_lt hGc_uv).2
    have hv_in : v ∈ W.compassVerts := by
      rw [wall_compassVerts_eq_union_compOf hGc_valid hh4 W]
      exact Or.inr ⟨hv_lt, hvnP, hu_in.2.2.tail ⟨hu_in.1, hv_lt, hunP, hvnP, hGc_uv⟩⟩
    exact hvnC hv_in
  have hD_lt : ∀ v ∈ PG.D, v < F.n := fun v hv =>
    Finset.mem_range.mp (hU_full (Finset.mem_sdiff.mp (hcomp_sub_Ufull v (PG.hZ_comp v (PG.hD_sub.trans Finset.sdiff_subset hv)))).1)
  have hA_card : (X ∪ A_wall).card ≤ t := by
    have h1 := Finset.card_union_le X A_wall
    rw [ht_eq]; unfold folioApexT
    exact le_trans h1 (le_trans (Nat.add_le_add (by wr_omega) (hkApex_eq ▸ hA_wall_card)) (le_max_right 1 _))
  obtain ⟨DG⟩ := build_disk_planeGraph PG F.n hD_lt
  obtain ⟨I, hIA, hIt, hIδ, hIroots, hIlab, hIverts, hIadj, hIplane, hIG0_verts, hIflaps_disj, hIdiskExt⟩ :=
    buildFlpszInstance (δ_star := δ_star) hF hGc_valid hU_full (hXU.trans hU_sub)
      (hA_wall_sub.trans (Finset.sdiff_subset_sdiff hU_sub Finset.Subset.rfl)) hA_card W PG DG
      hcomp_sub_Ufull hcomp_adj_F hcomp_sep_F
  obtain ⟨W_ws_raw, hW_sub_D, hW_cell⟩ := buildWorkspaceFromPublicGrid hq1 PG DG hD_lt
  let W_ws := W_ws_raw.cast hIplane.symm rfl
  have hW_verts_eq : W_ws.verts = W_ws_raw.verts := W_ws_raw.cast_verts hIplane.symm rfl
  have hW_sub_D' : W_ws.verts ⊆ PG.D := hW_verts_eq ▸ hW_sub_D
  have hW_cell' : ∀ (i j : Fin (2 * q)), W_ws.cell i j =
      PG.Part ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bi.2; wr_omega : PG.bi.1 ≤ 2); have := i.2; wr_omega⟩
        ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bj.2; wr_omega : PG.bj.1 ≤ 2); have := j.2; wr_omega⟩ := fun i j => by
    rw [W_ws_raw.cast_cell hIplane.symm i j]; exact hW_cell i j
  -- Extract a `μ`-redundancy stamp `s` via `lemma_13_2_folioApex`!
  have hq_I : q = FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t := by rw [hq_eq, hIδ, hIt, hδ_eq, ht_eq]; rfl
  have hlam_I : lam = FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t := by rw [hlam_eq, hIδ, hIt]
  have hη_I : η = FlpszInstance.flpszEta GraphMinor.GM22.hBound I.δ_star I.t := by rw [hη_eq, hIδ, hIt]
  have hμ_I : μ = FlpszInstance.flpszMu I.δ_star I.t := by rw [hμ_eq, hIδ, hIt]
  obtain ⟨s, hstamp⟩ : ∃ s, I.IsRedundantStamp W_ws lam η μ s := by
    obtain ⟨s, h1⟩ := I.lemma_13_2_folioApex (h := GraphMinor.GM22.hBound) (congrArg (2 * ·) hq_I ▸ W_ws)
      (by rw [hIt, ht_eq]; exact one_le_folioApexT p a)
      (by rw [hIδ, hδ_eq]; exact one_le_folioApexDeltaStar a d)
      (by rw [hIroots, hXa, hIδ, hδ_eq]; exact le_folioApexDeltaStar a d)
    exact ⟨s, isRedundantStamp_cast hq_I W_ws (by rw [hlam_I, hη_I, hμ_I]; exact h1)⟩
  have hs_le : s ≤ q / lam := by have := hstamp.2.1; wr_omega
  have h1s : lam * s ≤ q := le_trans (Nat.mul_le_mul_left lam hs_le) (Nat.mul_div_le q lam)
  have h2s : 1 ≤ lam * s := Nat.mul_pos (by wr_omega) hstamp.1
  have hlt_rc : q - 1 - (lam * s - 1) < 2 * q := by wr_omega
  obtain ⟨z, hz_cell⟩ := W_ws.cell_nonempty ⟨q - 1 - (lam * s - 1), hlt_rc⟩ ⟨q - 1 - (lam * s - 1), hlt_rc⟩
  have hz_W : z ∈ W_ws.verts := W_ws.cell_sub_verts _ _ hz_cell
  have hz_comp : z ∈ W.compassVerts := PG.hZ_comp z (PG.hD_sub.trans Finset.sdiff_subset (hW_sub_D' hz_W))
  have hz_UX : z ∈ U_cur \ X := by
    have h1 := hcomp_sub_U z hz_comp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ h)⟩
  -- 3. Instantiate every existential quantifier of `irrelevantSiteFormula p a d` at `z`!
  exact ⟨z, hz_UX, folioApexComplete_sat hF hQ hU_full hXU hU_sub hM_eq hn hadj hcolX hxOf_mem hcolY
    hy_notU hU_Q hQ_adj_U hlam2 hμ1 hA_wall_sub hA_wall_card W hW_flat hW_noY hcomp_clean
    hcomp_sub_U hcomp_sub_Ufull hGc_adj_iff hAdj_Gc hAdj_comp PG DG I hIA hIt hIδ hIroots hIadj
    hIG0_verts hIdiskExt W_ws hW_sub_D' hW_cell' hstamp hlt_rc hz_cell hz_comp⟩

private theorem irrelevantSiteFormula_complete {F Q : Graph} (hF : F.IsValid) (hQ : Q.IsValid)
    {U_cur U_full X : Finset ℕ} (hU_full : U_full ⊆ Finset.range F.n)
    (hXU : X ⊆ U_cur) (hU_sub : U_cur ⊆ U_full)
    {p a d y : ℕ} {C : ColoredGraph (a + 1)}
    (hp : 2 ≤ p) (hXa : X.card = a)
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    {xOf : Fin a → ℕ}
    (hcolX : ∀ i : Fin a, C.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {xOf i})
    (hxOf_mem : ∀ v, v ∈ X ↔ ∃ i : Fin a, xOf i = v)
    (hcolY : C.color ⟨a, Nat.lt_succ_self a⟩ = {y})
    (hy_lt : y < Q.n) (hy_notU : y ∉ U_cur)
    (hU_Q : U_cur ⊆ Finset.range Q.n)
    (hQ_adj_U : ∀ u ∈ U_cur, ∀ v ∈ U_cur, Q.adj.Adj u v ↔ F.adj.Adj u v)
    (hQ_iso : ∀ u v, Q.adj.Adj u v → u ∈ insert y U_cur ∧ v ∈ insert y U_cur)
    (hQ_y_nbr : ∀ u ∈ U_cur, ∀ s ∈ U_full \ U_cur, F.adj.Adj u s → Q.adj.Adj u y)
    (hnoApex : ¬ HasApexGridMinorOff Q X p)
    (htw : (inducedSubgraph Q (Finset.range Q.n \ insert y X)).TreewidthGt
      (planarForcingBound ((2 * claim13AHeight (p * p + 1) (p * (folioApexCompassWallH p a d + 4) + 4)) ^ 2))) :
    ∃ z ∈ U_cur \ X, (irrelevantSiteFormula p a d).HoldsOne C z :=
  irrelevantSiteFormulaOf_complete hF hQ hU_full hXU hU_sub rfl rfl rfl rfl rfl rfl rfl rfl
    hp hXa hn hadj hcolX hxOf_mem hcolY hy_lt hy_notU hU_Q hQ_adj_U hQ_iso hQ_y_nbr hnoApex htw

/-! ## Section 5: Combined `folioApexFormula_sound` and `folioApexFormula_complete` -/

/-- **Soundness of `folioApexFormula p a d` (the apex-or-folio step of Lemma 14.1):**
if `(folioApexFormula p a d).HoldsOne C z` holds on the `(a + 1)`-colored suffix-quotient graph `C`
representing `(Q, X, y)`, then either:
* `z = y` and `HasApexGridMinorOff Q X p`, or
* `z ∈ U_cur \ X`, `z ≠ y`, and `folioOn F (U_full.erase z) X d = folioOn F U_full X d`. -/
public theorem folioApexFormula_sound {F Q : Graph} (hF : F.IsValid) (hQ : Q.IsValid)
    {U_cur U_full X : Finset ℕ} (hU_full : U_full ⊆ Finset.range F.n)
    (hXU : X ⊆ U_cur) (hU_sub : U_cur ⊆ U_full)
    {p a d y z : ℕ} {C : ColoredGraph (a + 1)}
    (hXa : X.card = a)
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    {xOf : Fin a → ℕ}
    (hcolX : ∀ i : Fin a, C.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {xOf i})
    (hxOf_mem : ∀ v, v ∈ X ↔ ∃ i : Fin a, xOf i = v)
    (hcolY : C.color ⟨a, Nat.lt_succ_self a⟩ = {y})
    (hy_notU : y ∉ U_cur)
    (hU_Q : U_cur ⊆ Finset.range Q.n)
    (hQ_adj_U : ∀ u ∈ U_cur, ∀ v ∈ U_cur, Q.adj.Adj u v ↔ F.adj.Adj u v)
    (hQ_iso : ∀ u v, Q.adj.Adj u v → u ∈ insert y U_cur ∧ v ∈ insert y U_cur)
    (hQ_y_nbr : ∀ u ∈ U_cur, ∀ s ∈ U_full \ U_cur, F.adj.Adj u s → Q.adj.Adj u y)
    (hsat : (folioApexFormula p a d).HoldsOne C z) :
    (z = y ∧ HasApexGridMinorOff Q X p) ∨
      (z ∈ U_cur \ X ∧ z ≠ y ∧ folioOn F (U_full.erase z) X d = folioOn F U_full X d) := by
  unfold MSO2Formula.HoldsOne folioApexFormula at hsat
  rw [sat_orForm] at hsat
  rcases hsat with h1 | h2
  · left
    have hcolX_iff : ∀ v, v ∈ X ↔ ∃ c : Fin a, v ∈ C.color ⟨c.1, Nat.lt_succ_of_lt c.2⟩ := fun v => by
      rw [hxOf_mem v]; exact exists_congr fun i => by simp [hcolX i, eq_comm]
    have hcolY_iff : ∀ v, v ∈ C.color ⟨a, Nat.lt_succ_self a⟩ ↔ v = y := fun v => by
      simp [hcolY]
    exact (apexGridDynFormula_holdsOne_iff hn hadj hcolX_iff hcolY_iff).mp h1
  · right
    exact irrelevantSiteFormula_sound hF hQ hU_full hXU hU_sub hXa hn hadj hcolX hxOf_mem
      hcolY hy_notU hU_Q hQ_adj_U hQ_iso hQ_y_nbr h2

/-- **Completeness of `folioApexFormula p a d` (the apex-or-folio step of Lemma 14.1):**
1. If `HasApexGridMinorOff Q X p`, then `(folioApexFormula p a d).HoldsOne C y`.
2. If `¬ HasApexGridMinorOff Q X p` and `tw(Q - (X ∪ {y})) > planarForcingBound ((2 * H_big)^2)`,
   then there exists `z ∈ U_cur \ X` such that `(folioApexFormula p a d).HoldsOne C z`. -/
public theorem folioApexFormula_complete {F Q : Graph} (hF : F.IsValid) (hQ : Q.IsValid)
    {U_cur U_full X : Finset ℕ} (hU_full : U_full ⊆ Finset.range F.n)
    (hXU : X ⊆ U_cur) (hU_sub : U_cur ⊆ U_full)
    {p a d y : ℕ} {C : ColoredGraph (a + 1)}
    (hp : 2 ≤ p) (hXa : X.card = a)
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    {xOf : Fin a → ℕ}
    (hcolX : ∀ i : Fin a, C.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {xOf i})
    (hxOf_mem : ∀ v, v ∈ X ↔ ∃ i : Fin a, xOf i = v)
    (hcolY : C.color ⟨a, Nat.lt_succ_self a⟩ = {y})
    (hy_lt : y < Q.n) (hy_notU : y ∉ U_cur)
    (hU_Q : U_cur ⊆ Finset.range Q.n)
    (hQ_adj_U : ∀ u ∈ U_cur, ∀ v ∈ U_cur, Q.adj.Adj u v ↔ F.adj.Adj u v)
    (hQ_iso : ∀ u v, Q.adj.Adj u v → u ∈ insert y U_cur ∧ v ∈ insert y U_cur)
    (hQ_y_nbr : ∀ u ∈ U_cur, ∀ s ∈ U_full \ U_cur, F.adj.Adj u s → Q.adj.Adj u y) :
    (HasApexGridMinorOff Q X p → (folioApexFormula p a d).HoldsOne C y) ∧
    (¬ HasApexGridMinorOff Q X p →
      (inducedSubgraph Q (Finset.range Q.n \ insert y X)).TreewidthGt
        (planarForcingBound ((2 * claim13AHeight (p * p + 1) (p * (folioApexCompassWallH p a d + 4) + 4)) ^ 2)) →
      ∃ z ∈ U_cur \ X, (folioApexFormula p a d).HoldsOne C z) := by
  constructor
  · intro hApex
    unfold MSO2Formula.HoldsOne folioApexFormula
    rw [sat_orForm]; left
    have hcolX_iff : ∀ v, v ∈ X ↔ ∃ c : Fin a, v ∈ C.color ⟨c.1, Nat.lt_succ_of_lt c.2⟩ := fun v => by
      rw [hxOf_mem v]; exact exists_congr fun i => by simp [hcolX i, eq_comm]
    have hcolY_iff : ∀ v, v ∈ C.color ⟨a, Nat.lt_succ_self a⟩ ↔ v = y := fun v => by
      simp [hcolY]
    exact (apexGridDynFormula_holdsOne_iff hn hadj hcolX_iff hcolY_iff).mpr ⟨rfl, hApex⟩
  · intro hnoApex htw
    obtain ⟨z, hz, hsat⟩ := irrelevantSiteFormula_complete hF hQ hU_full hXU hU_sub hp hXa hn hadj
      hcolX hxOf_mem hcolY hy_lt hy_notU hU_Q hQ_adj_U hQ_iso hQ_y_nbr hnoApex htw
    exact ⟨z, hz, by unfold MSO2Formula.HoldsOne folioApexFormula; rw [sat_orForm]; right; exact hsat⟩

end FolioApexMso

end MinorDecomp


