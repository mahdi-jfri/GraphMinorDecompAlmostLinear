/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexFormulaWall
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Soundness of the apex-or-folio step's Irrelevant-Vertex MSO₂ Formula (`irrelevantSiteFormula`)

This file proves `irrelevantSiteFormula_sound` (the apex-or-folio step of Lemma 14.1): whenever
`(irrelevantSiteFormula p a d).HoldsOne C z` holds on the `(a + 1)`-colored suffix-quotient graph
`C`, `z ∈ U_cur \ X`, `z ≠ y`, and `folioOn F (U_full.erase z) X d = folioOn F U_full X d`.
-/

namespace MinorDecomp

open Dyn

namespace FolioApexMso

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2000000 in
private lemma folioApexSound_extractWall {Q : Graph} (hQ : Q.IsValid)
    {U_cur X SA SPer SCompInt SComp : Finset ℕ}
    {a y kApex q η M_snap N h nv ne vWallBase vScr vsScr : ℕ} {C : ColoredGraph (a + 1)}
    (hN_eq : N = 8 * (q + 2)) (hh_eq : h = 3 * N + 16)
    (hnv_eq : nv = (folioApexWallCoords h).length) (hne_eq : ne = (folioApexWallEdges h).length)
    (hvWall_eq : vWallBase = 1 + kApex)
    (hvScr_eq : vScr = vWallBase + nv + M_snap + η)
    (hvsScr_eq : vsScr = 8 + ne + N * N + (M_snap + η))
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    (hcolY : C.color ⟨a, Nat.lt_succ_self a⟩ = {y})
    (hQ_iso : ∀ u v, Q.adj.Adj u v → u ∈ insert y U_cur ∧ v ∈ insert y U_cur)
    (_hq1 : 1 ≤ q)
    (havoid_iff : ∀ v : ℕ, (∀ c : Fin (a + 1), v ∉ C.color ⟨c.1, lt_of_lt_of_le c.2 le_rfl⟩) ↔ v ∉ insert y X)
    {envInner : MSO2Formula.Env}
    {fWall : Fin nv → ℕ} (hfWall_lt : ∀ i, fWall i < C.n)
    (hSPer_sub : SPer ⊆ Finset.range C.n)
    (hSCompInt_sub : SCompInt ⊆ Finset.range C.n)
    (hSComp_sub : SComp ⊆ Finset.range C.n)
    {fWallP : Fin ne → Finset ℕ} (hfWallP_sub : ∀ k, fWallP k ⊆ Finset.range C.n)
    {fWallE : Fin ne → Finset (Sym2 ℕ)} (hfWallE_sub : ∀ k, fWallE k ⊆ C.edges)
    (heVWall : ∀ i : Fin nv, envInner.vEnv (vWallBase + i.1) = fWall i)
    (heVSA : envInner.vsEnv 0 = SA) (heVSPer : envInner.vsEnv 1 = SPer)
    (heVSCI : envInner.vsEnv 2 = SCompInt) (heVSComp : envInner.vsEnv 3 = SComp)
    (heVSWallP : ∀ k : Fin ne, envInner.vsEnv (8 + k.1) = fWallP k)
    (heESWallE : ∀ k : Fin ne, envInner.esEnv (0 + k.1) = fWallE k)
    (hWallDist : (conj ((List.range nv).flatMap fun i =>
        (List.range (nv - (i + 1))).map fun d' =>
          .neg (.vEq (vWallBase + i) (vWallBase + (i + 1 + d'))))).Sat C envInner)
    (hWallClean : (conj ((List.range nv).map fun i =>
        .and (vAvoidsColors (a + 1) (Nat.le_refl _) (vWallBase + i))
             (.neg (.vMem (vWallBase + i) 0)))).Sat C envInner)
    (hWallPaths : (conj ((List.range ne).map fun k =>
        let e := (folioApexWallEdges h).getD k (0, 0)
        let pk := 8 + k
        let ek := 0 + k
        let vu := vWallBase + e.1
        let vv := vWallBase + e.2
        .and (simplePathForm vScr (vScr + 1) vsScr pk ek vu vv)
          (.and (vsAvoidsColors vScr (a + 1) (Nat.le_refl _) pk)
            (.and (vDisjointAt vScr pk 0)
              (conj ((List.range nv).filterMap fun w =>
                if w ≠ e.1 && w ≠ e.2 then some (.neg (.vMem (vWallBase + w) pk)) else none)))))).Sat C envInner)
    (hWallPDisj : (conj ((List.range ne).flatMap fun k₁ =>
        let e₁ := (folioApexWallEdges h).getD k₁ (0, 0)
        (List.range (ne - (k₁ + 1))).map fun d' =>
          let k₂ := k₁ + 1 + d'
          let e₂ := (folioApexWallEdges h).getD k₂ (0, 0)
          .neg (.existsV vScr (.and (.vMem vScr (8 + k₁))
            (.and (.vMem vScr (8 + k₂))
              (.and (.neg (.vEq vScr (vWallBase + e₁.1)))
                (.and (.neg (.vEq vScr (vWallBase + e₁.2)))
                  (.and (.neg (.vEq vScr (vWallBase + e₂.1)))
                        (.neg (.vEq vScr (vWallBase + e₂.2))))))))))).Sat C envInner)
    (hPerDef : (allV vScr (iffForm (.vMem vScr 1)
        (disj ((folioApexWallPerimEdgeIdxs h).map fun k => .vMem vScr (8 + k))))).Sat C envInner)
    (hCompIntDef : (MSO2Formula.and (vsAvoidsColors vScr (a + 1) (Nat.le_refl _) 2)
        (.and (vDisjointAt vScr 2 0)
          (.and (vDisjointAt vScr 2 1)
            (.and (.vMem (vWallBase + folioApexWallInnerIdx h) 2)
              (.and (vConnectedAt vScr (vScr + 1) vsScr 2)
                (.neg (.existsV vScr (.existsV (vScr + 1)
                  (.and (.vMem vScr 2)
                    (.and (vAvoidsColors (a + 1) (Nat.le_refl _) (vScr + 1))
                      (.and (.neg (.vMem (vScr + 1) 0))
                        (.and (.neg (.vMem (vScr + 1) 1))
                          (.and (.neg (.vMem (vScr + 1) 2))
                                (adj vScr (vScr + 1))))))))))))))).Sat C envInner)
    (hCompDef : (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 3) (orForm (.vMem vScr 1) (.vMem vScr 2))))
        (.and (.neg (.existsV vScr (.existsV (vScr + 1)
            (.and (.vMem vScr 3) (.and (.col ⟨a, Nat.lt_succ_self a⟩ (vScr + 1)) (adj vScr (vScr + 1)))))))
          (noCrossForm vScr (vScr + 1) vsScr (vsScr + 1) (vsScr + 2) 3
            (vWallBase + folioApexWallCornerIdx h ⟨0, by decide⟩)
            (vWallBase + folioApexWallCornerIdx h ⟨1, by decide⟩)
            (vWallBase + folioApexWallCornerIdx h ⟨2, by decide⟩)
            (vWallBase + folioApexWallCornerIdx h ⟨3, by decide⟩)))).Sat C envInner) :
    let G_clean := deleteVertsGraph Q (insert y X ∪ SA)
    ∃ W : Wall G_clean h h,
      W.IsFlat ∧
      (∀ j : Fin 4, envInner.vEnv (vWallBase + folioApexWallCornerIdx h j) = W.corner j) ∧
      (∀ x, x ∈ SPer ↔ x ∈ W.perimeterVerts) ∧
      (∀ x, x ∈ SComp ↔ x ∈ W.compassVerts) ∧
      (∀ x ∈ W.compassVerts, x ∈ U_cur \ (X ∪ SA)) ∧
      (∀ x ∈ W.compassVerts, ¬ Q.adj.Adj y x) ∧
      (∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y') ∧
      (∀ x ∈ SComp, x < G_clean.n) := by
  classical
  subst hnv_eq hne_eq
  let nv := (folioApexWallCoords h).length
  let ne := (folioApexWallEdges h).length
  let vsWallPBase := 8
  have hh4 : 4 ≤ h := by wr_omega
  -- 2. Construct `G_clean := deleteVertsGraph Q (insert y X ∪ SA)` and `W : Wall G_clean h h`!
  let G_clean : Graph := deleteVertsGraph Q (insert y X ∪ SA)
  have hGc : G_clean.IsValid := deleteVertsGraph_isValid hQ _
  have hGc_n : G_clean.n = Q.n := rfl
  have hGc_adj_iff : ∀ u v, G_clean.adj.Adj u v ↔
      C.adj.Adj u v ∧ u ∉ insert y X ∪ SA ∧ v ∉ insert y X ∪ SA := by
    intro u v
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
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu, hv⟩
      · exact ⟨hv, hu⟩
  -- Wall vertices distinct & clean
  have hfWall_inj : Function.Injective fWall := by
    intro i j hij
    by_contra hne
    rw [sat_conj'] at hWallDist
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hd := hWallDist _ (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
        List.mem_map.mpr ⟨j.1 - i.1 - 1, List.mem_range.mpr (by wr_omega), rfl⟩⟩)
      dsimp only [MSO2Formula.Sat] at hd
      have hidx : i.1 + 1 + (j.1 - i.1 - 1) = j.1 := by wr_omega
      rw [hidx, heVWall i, heVWall j] at hd
      exact hd hij
    · have hd := hWallDist _ (List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2,
        List.mem_map.mpr ⟨i.1 - j.1 - 1, List.mem_range.mpr (by wr_omega), rfl⟩⟩)
      dsimp only [MSO2Formula.Sat] at hd
      have hidx : j.1 + 1 + (i.1 - j.1 - 1) = i.1 := by wr_omega
      rw [hidx, heVWall j, heVWall i] at hd
      exact hd hij.symm
  have hfWall_clean : ∀ i : Fin nv, fWall i ∉ insert y X ∪ SA := fun i => by
    rw [sat_conj'] at hWallClean
    have hc := hWallClean _ (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩)
    obtain ⟨hav, hnotA⟩ := hc
    rw [sat_vAvoidsColors, heVWall i] at hav
    dsimp only [MSO2Formula.Sat] at hnotA; rw [heVWall i, heVSA] at hnotA
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (havoid_iff _).mp hav h1
    · exact hnotA h2
  -- Extract exact `Path` in `G_clean` for each `k : Fin ne`!
  have hwallPath_ex : ∀ k : Fin ne,
      let e := (folioApexWallEdges h).getD k.1 (0, 0)
      ∃ (he1 : e.1 < nv) (he2 : e.2 < nv) (P : Path),
        P.IsPathIn G_clean {x | x < G_clean.n} {e | e < G_clean.m} ∧
        P.first = fWall ⟨e.1, he1⟩ ∧ P.last = fWall ⟨e.2, he2⟩ ∧
        (∀ x, x ∈ P.verts ↔ x ∈ fWallP k) ∧
        (∀ w : Fin nv, w.1 ≠ e.1 → w.1 ≠ e.2 → fWall w ∉ P.verts) := by
    intro k
    have ⟨h12, h2lt, _, _⟩ := folioApexWallEdges_getD_spec k.2
    wr_set e := (folioApexWallEdges h).getD k.1 (0, 0)
    have he1 : e.1 < nv := by wr_omega
    have he2 : e.2 < nv := h2lt
    rw [sat_conj'] at hWallPaths
    have hk_sat := hWallPaths _ (List.mem_map.mpr ⟨k.1, List.mem_range.mpr k.2, rfl⟩)
    obtain ⟨hsp, havC, hdisjA, hnoOther⟩ := hk_sat
    have he1' : ((folioApexWallEdges h).getD k.1 (0, 0)).1 < nv := he1
    have he2' : ((folioApexWallEdges h).getD k.1 (0, 0)).2 < nv := he2
    rw [sat_simplePathForm (by wr_omega)
      (by have := k.2; wr_omega)
      (by wr_omega)
      (by wr_omega)
      (by rw [heVSWallP k]; exact hfWallP_sub k) (by rw [heESWallE k]; exact hfWallE_sub k)] at hsp
    rw [heVWall ⟨e.1, he1⟩, heVWall ⟨e.2, he2⟩, heVSWallP k, heESWallE k] at hsp
    obtain ⟨hne, wC, hwC_path, hwC_sup, _⟩ := hsp
    rw [sat_vsAvoidsColors (by rw [heVSWallP k]; exact hfWallP_sub k), heVSWallP k] at havC
    rw [sat_vDisjointAt (by rw [heVSWallP k]; exact hfWallP_sub k), heVSWallP k, heVSA] at hdisjA
    have hP_clean : ∀ x ∈ fWallP k, x ∉ insert y X ∪ SA := fun x hx hmem => by
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact (havoid_iff x).mp (havC x hx) h1
      · exact Finset.disjoint_left.mp hdisjA hx h2
    -- Lift `wC` to a walk in `G_clean` with identical support!
    have hlift : ∀ {a' b' : ℕ} (w : C.adj.Walk a' b'),
        (∀ x ∈ w.support, x ∈ fWallP k) →
        { w' : G_clean.adj.Walk a' b' // w'.support = w.support } := by
      intro a' b' w
      induction w with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons p1 p2 _ h12' rest ih =>
        intro hsub
        have hp1 := hP_clean p1 (hsub p1 (by simp))
        have hp2 := hP_clean p2 (hsub p2 (by simp))
        obtain ⟨w', hw'⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        exact ⟨SimpleGraph.Walk.cons ((hGc_adj_iff p1 p2).mpr ⟨h12', hp1, hp2⟩) w',
          by rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, hw']⟩
    obtain ⟨wG, hwG_sup⟩ := hlift wC (fun x hx => hwC_sup ▸ List.mem_toFinset.mpr hx)
    have hwG_path : wG.IsPath := SimpleGraph.Walk.IsPath.mk' (hwG_sup.symm ▸ hwC_path.support_nodup)
    obtain ⟨P, hP, hP1, hP2, hPsup⟩ := walk_to_pathIn_exact hGc wG hwG_path (hn ▸ hfWall_lt ⟨e.1, he1⟩)
    refine ⟨he1, he2, P, hP, hP1, hP2, fun x => ?_, fun w hw1 hw2 hmem => ?_⟩
    · rw [hPsup, hwG_sup, ← List.mem_toFinset, hwC_sup]
    · rw [sat_conj'] at hnoOther
      have hfilt : (.neg (.vMem (vWallBase + w.1) (vsWallPBase + k.1)) : MSO2Formula (a + 1)) ∈
          (List.range nv).filterMap (fun w' =>
            if w' ≠ e.1 && w' ≠ e.2 then some (.neg (.vMem (vWallBase + w') (vsWallPBase + k.1))) else none) :=
        List.mem_filterMap.mpr ⟨w.1, List.mem_range.mpr w.2, by simp [hw1, hw2]⟩
      have hnot := hnoOther _ hfilt
      dsimp only [MSO2Formula.Sat] at hnot
      rw [heVWall w, heVSWallP k] at hnot
      exact hnot (by rw [hPsup, hwG_sup, ← List.mem_toFinset, hwC_sup] at hmem; exact hmem)
  choose he1_of he2_of POf hPOf_in hPOf_1 hPOf_2 hPOf_verts hPOf_noOther using hwallPath_ex
  -- Build `Subdivision (elemWallAdj h h) (elemWallVerts h h) G_clean`!
  let vertMap : ℕ → ℕ := fun u =>
    if hu : u ∈ elemWallVerts h h then
      fWall ⟨(mem_elemWallVerts_iff_folioApex.mp hu).choose, (mem_elemWallVerts_iff_folioApex.mp hu).choose_spec.1⟩
    else 0
  have hvertMap_k : ∀ k : Fin nv,
      let p := (folioApexWallCoords h).getD k.1 (0, 0)
      vertMap (gridVertex (2 * h) p.1 p.2) = fWall k := by
    intro k
    have hu : gridVertex (2 * h) ((folioApexWallCoords h).getD k.1 (0, 0)).1 ((folioApexWallCoords h).getD k.1 (0, 0)).2 ∈ elemWallVerts h h :=
      mem_elemWallVerts_iff_folioApex.mpr ⟨k.1, k.2, rfl⟩
    dsimp only [vertMap]
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    have hspec := (mem_elemWallVerts_iff_folioApex.mp hu).choose_spec
    have heq := folioApexWallCoords_gridVertex_inj hspec.1 k.2 hspec.2.symm
    exact congrArg fWall (Fin.ext heq)
  let edgePath : Sym2 ℕ → Path := fun s =>
    if hs : ∃ k : Fin ne,
        let e := (folioApexWallEdges h).getD k.1 (0, 0)
        let p₁ := (folioApexWallCoords h).getD e.1 (0, 0)
        let p₂ := (folioApexWallCoords h).getD e.2 (0, 0)
        s(gridVertex (2 * h) p₁.1 p₁.2, gridVertex (2 * h) p₂.1 p₂.2) = s
    then POf hs.choose else ⟨[], []⟩
  have hedgePath_k : ∀ k : Fin ne,
      let e := (folioApexWallEdges h).getD k.1 (0, 0)
      let p₁ := (folioApexWallCoords h).getD e.1 (0, 0)
      let p₂ := (folioApexWallCoords h).getD e.2 (0, 0)
      edgePath s(gridVertex (2 * h) p₁.1 p₁.2, gridVertex (2 * h) p₂.1 p₂.2) = POf k := by
    intro k
    dsimp only [edgePath]
    have hex : ∃ k' : Fin ne,
        let e' := (folioApexWallEdges h).getD k'.1 (0, 0)
        let q₁ := (folioApexWallCoords h).getD e'.1 (0, 0)
        let q₂ := (folioApexWallCoords h).getD e'.2 (0, 0)
        s(gridVertex (2 * h) q₁.1 q₁.2, gridVertex (2 * h) q₂.1 q₂.2) =
        s(gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).1 (0, 0)).1
                             ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).1 (0, 0)).2,
          gridVertex (2 * h) ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).2 (0, 0)).1
                             ((folioApexWallCoords h).getD ((folioApexWallEdges h).getD k.1 (0, 0)).2 (0, 0)).2) := ⟨k, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hk_eq : hex.choose = k := by
      wr_set k' := hex.choose with hk'_def
      have hspec := hex.choose_spec
      rw [← hk'_def] at hspec
      have hsp1 := folioApexWallEdges_getD_spec k'.2
      have hsp2 := folioApexWallEdges_getD_spec k.2
      have he_eq : (folioApexWallEdges h).getD k'.1 (0, 0) = (folioApexWallEdges h).getD k.1 (0, 0) := by
        have h1a := hsp1.1; have h1b := hsp1.2.1; have h2a := hsp2.1; have h2b := hsp2.2.1
        rcases Sym2.eq_iff.mp hspec with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 := folioApexWallCoords_gridVertex_inj (by wr_omega) (by wr_omega) ha
          have h2 := folioApexWallCoords_gridVertex_inj h1b h2b hb
          exact Prod.ext h1 h2
        · have h1 := folioApexWallCoords_gridVertex_inj (by wr_omega) h2b ha
          have h2 := folioApexWallCoords_gridVertex_inj h1b (by wr_omega) hb
          wr_omega
      rw [List.getD_eq_getElem _ _ k'.2, List.getD_eq_getElem _ _ k.2] at he_eq
      exact Fin.ext ((List.Nodup.getElem_inj_iff (folioApexWallEdges_nodup h)).mp he_eq)
    rw [hk_eq]
  have hS_valid : ∀ u ∈ elemWallVerts h h, ∀ v ∈ elemWallVerts h h, (elemWallAdj h h).Adj u v →
      let P := edgePath s(u, v)
      P.IsPathIn G_clean {x | x < G_clean.n} {e | e < G_clean.m} ∧
      ((P.first = vertMap u ∧ P.last = vertMap v) ∨ (P.first = vertMap v ∧ P.last = vertMap u)) := by
    intro u hu v hv hadj_e
    obtain ⟨k, hk, hsym⟩ := exists_folioApexWallEdge_of_adj hadj_e
    have hPe : edgePath s(u, v) = POf ⟨k, hk⟩ := hsym ▸ hedgePath_k ⟨k, hk⟩
    rw [hPe]
    refine ⟨hPOf_in ⟨k, hk⟩, ?_⟩
    rw [hPOf_1 ⟨k, hk⟩, hPOf_2 ⟨k, hk⟩]
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [← h1, ← h2, hvertMap_k ⟨_, he1_of ⟨k, hk⟩⟩, hvertMap_k ⟨_, he2_of ⟨k, hk⟩⟩]; exact ⟨rfl, rfl⟩
    · right; rw [← h1, ← h2, hvertMap_k ⟨_, he1_of ⟨k, hk⟩⟩, hvertMap_k ⟨_, he2_of ⟨k, hk⟩⟩]; exact ⟨rfl, rfl⟩
  let Sub : Subdivision (elemWallAdj h h) (elemWallVerts h h) G_clean :=
    { vertMap := vertMap
      edgePath := edgePath
      vertMap_lt := fun u hu => by
        dsimp only [vertMap]; rw [dite_eq_left_of_eq_true (eq_true hu)]; exact hn ▸ hfWall_lt _
      vertMap_inj := fun u hu v hv heq => by
        obtain ⟨ku, hku, rfl⟩ := mem_elemWallVerts_iff_folioApex.mp hu
        obtain ⟨kv, hkv, rfl⟩ := mem_elemWallVerts_iff_folioApex.mp hv
        rw [hvertMap_k ⟨ku, hku⟩, hvertMap_k ⟨kv, hkv⟩] at heq
        have hidx := congrArg Fin.val (hfWall_inj heq)
        dsimp only at hidx; rw [hidx]
      edgePath_valid := hS_valid
      edgePath_disjoint := fun u₁ hu₁ v₁ hv₁ ha₁ u₂ hu₂ v₂ hv₂ ha₂ hne x hx1 hx2 => by
        obtain ⟨k₁, hk₁, hsym₁⟩ := exists_folioApexWallEdge_of_adj ha₁
        obtain ⟨k₂, hk₂, hsym₂⟩ := exists_folioApexWallEdge_of_adj ha₂
        have hP1 : edgePath s(u₁, v₁) = POf ⟨k₁, hk₁⟩ := hsym₁ ▸ hedgePath_k ⟨k₁, hk₁⟩
        have hP2 : edgePath s(u₂, v₂) = POf ⟨k₂, hk₂⟩ := hsym₂ ▸ hedgePath_k ⟨k₂, hk₂⟩
        rw [hP1] at hx1; rw [hP2] at hx2
        have hk_ne : k₁ ≠ k₂ := fun heq => hne (hsym₁.symm.trans ((by subst heq; rfl : _ = _).trans hsym₂))
        have hx1' := (mem_inner_iff_of_path (hPOf_in ⟨k₁, hk₁⟩).2.1 (hPOf_in ⟨k₁, hk₁⟩).1 x).mp hx1
        rw [hPOf_1, hPOf_2] at hx1'
        have hx1_fP : x ∈ fWallP ⟨k₁, hk₁⟩ := (hPOf_verts ⟨k₁, hk₁⟩ x).mp hx1'.1
        have hx2_fP : x ∈ fWallP ⟨k₂, hk₂⟩ := (hPOf_verts ⟨k₂, hk₂⟩ x).mp hx2
        -- Check whether `x` is an endpoint of `POf k₂`: if so, `x = fWall w`, contradicting `hPOf_noOther` on `k₁`!
        by_cases hx2_e1 : x = fWall ⟨((folioApexWallEdges h).getD k₂ (0, 0)).1, he1_of ⟨k₂, hk₂⟩⟩
        · have hw1 : ((folioApexWallEdges h).getD k₂ (0, 0)).1 ≠ ((folioApexWallEdges h).getD k₁ (0, 0)).1 := fun h =>
            hx1'.2.1 (hx2_e1.trans (congrArg fWall (Fin.ext h)))
          have hw2 : ((folioApexWallEdges h).getD k₂ (0, 0)).1 ≠ ((folioApexWallEdges h).getD k₁ (0, 0)).2 := fun h =>
            hx1'.2.2 (hx2_e1.trans (congrArg fWall (Fin.ext h)))
          exact hPOf_noOther ⟨k₁, hk₁⟩ ⟨_, he1_of ⟨k₂, hk₂⟩⟩ hw1 hw2 (hx2_e1 ▸ hx1'.1)
        · by_cases hx2_e2 : x = fWall ⟨((folioApexWallEdges h).getD k₂ (0, 0)).2, he2_of ⟨k₂, hk₂⟩⟩
          · have hw1 : ((folioApexWallEdges h).getD k₂ (0, 0)).2 ≠ ((folioApexWallEdges h).getD k₁ (0, 0)).1 := fun h =>
              hx1'.2.1 (hx2_e2.trans (congrArg fWall (Fin.ext h)))
            have hw2 : ((folioApexWallEdges h).getD k₂ (0, 0)).2 ≠ ((folioApexWallEdges h).getD k₁ (0, 0)).2 := fun h =>
              hx1'.2.2 (hx2_e2.trans (congrArg fWall (Fin.ext h)))
            exact hPOf_noOther ⟨k₁, hk₁⟩ ⟨_, he2_of ⟨k₂, hk₂⟩⟩ hw1 hw2 (hx2_e2 ▸ hx1'.1)
          · -- Neither endpoint of `k₁` nor of `k₂` → violates `hWallPDisj`!
            rw [sat_conj'] at hWallPDisj
            have hx_lt : x < C.n := Finset.mem_range.mp (hfWallP_sub ⟨k₁, hk₁⟩ hx1_fP)
            have hne_11 : vWallBase + ((folioApexWallEdges h).getD k₁ (0, 0)).1 ≠ vScr := by
              have hlt : ((folioApexWallEdges h).getD k₁ (0, 0)).1 < nv := he1_of ⟨k₁, hk₁⟩; wr_omega
            have hne_12 : vWallBase + ((folioApexWallEdges h).getD k₁ (0, 0)).2 ≠ vScr := by
              have hlt : ((folioApexWallEdges h).getD k₁ (0, 0)).2 < nv := he2_of ⟨k₁, hk₁⟩; wr_omega
            have hne_21 : vWallBase + ((folioApexWallEdges h).getD k₂ (0, 0)).1 ≠ vScr := by
              have hlt : ((folioApexWallEdges h).getD k₂ (0, 0)).1 < nv := he1_of ⟨k₂, hk₂⟩; wr_omega
            have hne_22 : vWallBase + ((folioApexWallEdges h).getD k₂ (0, 0)).2 ≠ vScr := by
              have hlt : ((folioApexWallEdges h).getD k₂ (0, 0)).2 < nv := he2_of ⟨k₂, hk₂⟩; wr_omega
            rcases lt_or_gt_of_ne hk_ne with hlt | hgt
            · have hnd := hWallPDisj _ (List.mem_flatMap.mpr ⟨k₁, List.mem_range.mpr hk₁,
                List.mem_map.mpr ⟨k₂ - k₁ - 1, List.mem_range.mpr (by wr_omega), rfl⟩⟩)
              apply hnd
              have hidx : k₁ + 1 + (k₂ - k₁ - 1) = k₂ := by wr_omega
              refine ⟨x, hx_lt, ?_⟩
              simp only [MSO2Formula.Sat, Function.update_self, hidx,
                Function.update_of_ne hne_11, Function.update_of_ne hne_12,
                Function.update_of_ne hne_21, Function.update_of_ne hne_22]
              rw [heVSWallP ⟨k₁, hk₁⟩, heVSWallP ⟨k₂, hk₂⟩,
                heVWall ⟨_, he1_of ⟨k₁, hk₁⟩⟩, heVWall ⟨_, he2_of ⟨k₁, hk₁⟩⟩,
                heVWall ⟨_, he1_of ⟨k₂, hk₂⟩⟩, heVWall ⟨_, he2_of ⟨k₂, hk₂⟩⟩]
              exact ⟨hx1_fP, hx2_fP, hx1'.2.1, hx1'.2.2, hx2_e1, hx2_e2⟩
            · have hnd := hWallPDisj _ (List.mem_flatMap.mpr ⟨k₂, List.mem_range.mpr hk₂,
                List.mem_map.mpr ⟨k₁ - k₂ - 1, List.mem_range.mpr (by wr_omega), rfl⟩⟩)
              apply hnd
              have hidx : k₂ + 1 + (k₁ - k₂ - 1) = k₁ := by wr_omega
              refine ⟨x, hx_lt, ?_⟩
              simp only [MSO2Formula.Sat, Function.update_self, hidx,
                Function.update_of_ne hne_11, Function.update_of_ne hne_12,
                Function.update_of_ne hne_21, Function.update_of_ne hne_22]
              rw [heVSWallP ⟨k₁, hk₁⟩, heVSWallP ⟨k₂, hk₂⟩,
                heVWall ⟨_, he1_of ⟨k₁, hk₁⟩⟩, heVWall ⟨_, he2_of ⟨k₁, hk₁⟩⟩,
                heVWall ⟨_, he1_of ⟨k₂, hk₂⟩⟩, heVWall ⟨_, he2_of ⟨k₂, hk₂⟩⟩]
              exact ⟨hx2_fP, hx1_fP, hx2_e1, hx2_e2, hx1'.2.1, hx1'.2.2⟩
      inner_disjoint_verts := fun u hu v hv ha w hw hin => by
        obtain ⟨k, hk, hsym⟩ := exists_folioApexWallEdge_of_adj ha
        have hP : edgePath s(u, v) = POf ⟨k, hk⟩ := hsym ▸ hedgePath_k ⟨k, hk⟩
        rw [hP] at hin
        have hin' := (mem_inner_iff_of_path (hPOf_in ⟨k, hk⟩).2.1 (hPOf_in ⟨k, hk⟩).1 _).mp hin
        rw [hPOf_1, hPOf_2] at hin'
        obtain ⟨kw, hkw, rfl⟩ := mem_elemWallVerts_iff_folioApex.mp hw
        rw [hvertMap_k ⟨kw, hkw⟩] at hin'
        have hw1 : kw ≠ ((folioApexWallEdges h).getD k (0, 0)).1 := fun h =>
          hin'.2.1 (congrArg fWall (Fin.ext h))
        have hw2 : kw ≠ ((folioApexWallEdges h).getD k (0, 0)).2 := fun h =>
          hin'.2.2 (congrArg fWall (Fin.ext h))
        exact hPOf_noOther ⟨k, hk⟩ ⟨kw, hkw⟩ hw1 hw2 hin'.1 }
  let W : Wall G_clean h h := Wall.ofSubdivision (by wr_omega) (by wr_omega) Sub
  have hW_subdiv : W.subdiv = Sub := Wall.ofSubdivision_subdiv (by wr_omega) (by wr_omega) Sub
  -- Check corners and `vInner`!
  have hW_corner : ∀ j : Fin 4, envInner.vEnv (vWallBase + folioApexWallCornerIdx h j) = W.corner j := fun j => by
    have ⟨hidx_lt, hgv⟩ := folioApexWallCornerIdx_spec (by wr_omega : 2 ≤ h) j
    rw [heVWall ⟨folioApexWallCornerIdx h j, hidx_lt⟩, Wall.corner, hW_subdiv, ← hgv]
    exact (hvertMap_k ⟨folioApexWallCornerIdx h j, hidx_lt⟩).symm
  have hW_vInner : envInner.vEnv (vWallBase + folioApexWallInnerIdx h) =
      W.subdiv.vertMap (gridVertex (2 * h) 1 2) := by
    have ⟨hidx_lt, hget, _, _⟩ := folioApexWallInnerIdx_spec hh4
    rw [heVWall ⟨folioApexWallInnerIdx h, hidx_lt⟩, hW_subdiv]
    have h1 := hvertMap_k ⟨folioApexWallInnerIdx h, hidx_lt⟩
    rw [hget] at h1
    exact h1.symm
  -- 3. Prove `SPer = W.perimeterVerts`, `SCompInt = comp(vInner)`, `SComp = W.compassVerts`!
  have hSPer_iff : ∀ x, x ∈ SPer ↔ x ∈ W.perimeterVerts := by
    intro x
    rw [sat_allV] at hPerDef
    constructor
    · intro hx
      have h1 := (sat_iffForm.mp (hPerDef x (Finset.mem_range.mp (hSPer_sub hx)))).mp
        (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSPer]; exact hx)
      rw [sat_disj] at h1
      obtain ⟨_, hmem, hxP⟩ := h1
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨hk_lt, hp1, hp2⟩ := mem_folioApexWallPerimEdgeIdxs_iff.mp hk
      have hsp := folioApexWallEdges_getD_spec hk_lt
      dsimp only [MSO2Formula.Sat] at hxP
      rw [Function.update_self, heVSWallP ⟨k, hk_lt⟩] at hxP
      refine Or.inr ⟨_, hp1, _, hp2, hsp.2.2.2, ?_⟩
      rw [hW_subdiv]; dsimp only [Sub]; rw [hedgePath_k ⟨k, hk_lt⟩]
      exact (hPOf_verts ⟨k, hk_lt⟩ x).mpr hxP
    · intro hx
      have hx_edge : ∃ k ∈ folioApexWallPerimEdgeIdxs h, ∃ hk : k < ne, x ∈ fWallP ⟨k, hk⟩ := by
        rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj_e, hmem⟩
        · obtain ⟨v, hv, hadj_e⟩ := elemWallOuterBoundary_has_perim_edge hh4 hu
          obtain ⟨k, hk, hsym⟩ := exists_folioApexWallEdge_of_adj hadj_e
          have hmem_p : k ∈ folioApexWallPerimEdgeIdxs h := mem_folioApexWallPerimEdgeIdxs_iff.mpr ⟨hk, by
            rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
            · exact ⟨h1.symm ▸ hv, h2.symm ▸ hu⟩⟩
          have hval := hS_valid u (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu)
            v (elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hv) hadj_e
          have hPe : edgePath s(u, v) = POf ⟨k, hk⟩ := hsym ▸ hedgePath_k ⟨k, hk⟩
          rw [hPe] at hval
          have hxV : W.subdiv.vertMap u ∈ (POf ⟨k, hk⟩).verts := by
            rw [hW_subdiv]; dsimp only [Sub]
            rcases hval.2 with ⟨hf, _⟩ | ⟨_, hl⟩
            · exact hf ▸ path_first_mem hval.1.1
            · exact hl ▸ path_last_mem hval.1.1
          exact ⟨k, hmem_p, hk, (hPOf_verts ⟨k, hk⟩ _).mp hxV⟩
        · obtain ⟨k, hk, hsym⟩ := exists_folioApexWallEdge_of_adj hadj_e
          have hmem_p : k ∈ folioApexWallPerimEdgeIdxs h := mem_folioApexWallPerimEdgeIdxs_iff.mpr ⟨hk, by
            rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
            · exact ⟨h1.symm ▸ hv, h2.symm ▸ hu⟩⟩
          have hPe : edgePath s(u, v) = POf ⟨k, hk⟩ := hsym ▸ hedgePath_k ⟨k, hk⟩
          rw [hW_subdiv] at hmem; dsimp only [Sub] at hmem; rw [hPe] at hmem
          exact ⟨k, hmem_p, hk, (hPOf_verts ⟨k, hk⟩ _).mp hmem⟩
      obtain ⟨k, hk_p, hk_lt, hxP⟩ := hx_edge
      have hx_lt : x < C.n := Finset.mem_range.mp (hfWallP_sub ⟨k, hk_lt⟩ hxP)
      have h1 := (sat_iffForm.mp (hPerDef x hx_lt)).mpr (by
        rw [sat_disj]
        refine ⟨_, List.mem_map.mpr ⟨k, hk_p, rfl⟩, ?_⟩
        dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSWallP ⟨k, hk_lt⟩]; exact hxP)
      dsimp only [MSO2Formula.Sat] at h1; rw [Function.update_self, heVSPer] at h1; exact h1
  -- `SCompInt` = component of `vInner` in `G_clean - W.perimeterVerts`
  obtain ⟨hCI_avC, hCI_disjA, hCI_disjPer, hCI_vIn, hCI_conn, hCI_max⟩ := hCompIntDef
  rw [sat_vsAvoidsColors (by rw [heVSCI]; exact hSCompInt_sub), heVSCI] at hCI_avC
  rw [sat_vDisjointAt (by rw [heVSCI]; exact hSCompInt_sub), heVSCI, heVSA] at hCI_disjA
  rw [sat_vDisjointAt (by rw [heVSCI]; exact hSCompInt_sub), heVSCI, heVSPer] at hCI_disjPer
  dsimp only [MSO2Formula.Sat] at hCI_vIn; rw [hW_vInner, heVSCI] at hCI_vIn
  rw [sat_vConnectedAt (by wr_omega) (by wr_omega) (by rw [heVSCI]; exact hSCompInt_sub), heVSCI] at hCI_conn
  have hCI_clean : ∀ x ∈ SCompInt, x ∉ insert y X ∪ SA := fun x hx hmem => by
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (havoid_iff x).mp (hCI_avC x hx) h1
    · exact Finset.disjoint_left.mp hCI_disjA hx h2
  have hSCompInt_iff : ∀ x, x ∈ SCompInt ↔
      x < G_clean.n ∧ x ∉ W.perimeterVerts ∧
      Relation.ReflTransGen (Wall.OffPerAdj G_clean W) (W.subdiv.vertMap (gridVertex (2 * h) 1 2)) x := by
    intro x; constructor
    · intro hx
      refine ⟨hn ▸ Finset.mem_range.mp (hSCompInt_sub hx),
        fun hp => Finset.disjoint_left.mp hCI_disjPer hx ((hSPer_iff x).mpr hp), ?_⟩
      obtain ⟨w⟩ := hCI_conn.preconnected ⟨_, hCI_vIn⟩ ⟨x, hx⟩
      suffices ∀ {a' b' : (SCompInt : Set ℕ)} (p : (C.adj.induce (SCompInt : Set ℕ)).Walk a' b'),
          Relation.ReflTransGen (Wall.OffPerAdj G_clean W) a'.1 b'.1 from this w
      intro a' b' p
      induction p with
      | nil => exact .refl
      | @cons u v _ huv _ ih =>
        have hstep : Wall.OffPerAdj G_clean W u.1 v.1 :=
          ⟨hn ▸ Finset.mem_range.mp (hSCompInt_sub u.2),
           hn ▸ Finset.mem_range.mp (hSCompInt_sub v.2),
           fun hp => Finset.disjoint_left.mp hCI_disjPer u.2 ((hSPer_iff u.1).mpr hp),
           fun hp => Finset.disjoint_left.mp hCI_disjPer v.2 ((hSPer_iff v.1).mpr hp),
           (hGc_adj_iff u.1 v.1).mpr ⟨huv, hCI_clean u.1 u.2, hCI_clean v.1 v.2⟩⟩
        exact Relation.ReflTransGen.head hstep ih
    · rintro ⟨hxlt, hxnp, hr⟩
      induction hr with
      | refl => exact hCI_vIn
      | @tail u v _ hstep ih =>
        have hu_in : u ∈ SCompInt := ih hstep.1 hstep.2.2.1
        by_contra hvNot
        apply hCI_max
        refine ⟨u, Finset.mem_range.mp (hSCompInt_sub hu_in), v, hn.symm ▸ hstep.2.1, ?_⟩
        have hGc_uv := (hGc_adj_iff u v).mp hstep.2.2.2.2
        simp only [MSO2Formula.Sat, Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega),
          heVSCI, heVSA, heVSPer, sat_vAvoidsColors, sat_adj']
        exact ⟨hu_in, (havoid_iff v).mpr (fun hm => hGc_uv.2.2 (Finset.mem_union_left _ hm)),
          fun hm => hGc_uv.2.2 (Finset.mem_union_right _ hm),
          fun hm => hstep.2.2.2.1 ((hSPer_iff v).mp hm), hvNot, hGc_uv.1⟩
  -- `SComp = W.compassVerts`, avoids `N(y)`, and `W.IsFlat`!
  obtain ⟨hCompUnion, hNoYNbr, hNoCross⟩ := hCompDef
  have hSComp_iff : ∀ x, x ∈ SComp ↔ x ∈ W.compassVerts := by
    intro x
    rw [wall_compassVerts_eq_union_compOf hGc hh4 W]
    rw [sat_allV] at hCompUnion
    constructor
    · intro hx
      have h1 := (sat_iffForm.mp (hCompUnion x (Finset.mem_range.mp (hSComp_sub hx)))).mp
        (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSComp]; exact hx)
      rw [sat_orForm] at h1
      simp only [MSO2Formula.Sat, Function.update_self, heVSPer, heVSCI] at h1
      rcases h1 with hP | hCI
      · exact Or.inl ((hSPer_iff x).mp hP)
      · exact Or.inr ((hSCompInt_iff x).mp hCI)
    · rintro (hP | hCI)
      · have hP' := (hSPer_iff x).mpr hP
        have hx_lt := Finset.mem_range.mp (hSPer_sub hP')
        have h1 := (sat_iffForm.mp (hCompUnion x hx_lt)).mpr (by
          rw [sat_orForm]; left; dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSPer]; exact hP')
        dsimp only [MSO2Formula.Sat] at h1; rw [Function.update_self, heVSComp] at h1; exact h1
      · have hCI' := (hSCompInt_iff x).mpr hCI
        have hx_lt := Finset.mem_range.mp (hSCompInt_sub hCI')
        have h1 := (sat_iffForm.mp (hCompUnion x hx_lt)).mpr (by
          rw [sat_orForm]; right; dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSCI]; exact hCI')
        dsimp only [MSO2Formula.Sat] at h1; rw [Function.update_self, heVSComp] at h1; exact h1
  have hSComp_clean : ∀ x ∈ SComp, x ∉ insert y X ∪ SA := fun x hx => by
    rcases (wall_compassVerts_eq_union_compOf hGc hh4 W ▸ (hSComp_iff x).mp hx) with hP | hCI
    · have hP' := (hSPer_iff x).mpr hP
      have h1 := (sat_iffForm.mp (sat_allV.mp hPerDef x (Finset.mem_range.mp (hSPer_sub hP')))).mp
        (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSPer]; exact hP')
      rw [sat_disj] at h1
      obtain ⟨_, hmem, hxP⟩ := h1
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      have hk_lt := (mem_folioApexWallPerimEdgeIdxs_iff.mp hk).1
      dsimp only [MSO2Formula.Sat] at hxP; rw [Function.update_self, heVSWallP ⟨k, hk_lt⟩] at hxP
      rw [sat_conj'] at hWallPaths
      obtain ⟨_, havC, hdisjA, _⟩ := hWallPaths _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩)
      rw [sat_vsAvoidsColors (by rw [heVSWallP ⟨k, hk_lt⟩]; exact hfWallP_sub ⟨k, hk_lt⟩), heVSWallP ⟨k, hk_lt⟩] at havC
      rw [sat_vDisjointAt (by rw [heVSWallP ⟨k, hk_lt⟩]; exact hfWallP_sub ⟨k, hk_lt⟩), heVSWallP ⟨k, hk_lt⟩, heVSA] at hdisjA
      intro hm; rcases Finset.mem_union.mp hm with h1' | h2'
      · exact (havoid_iff x).mp (havC x hxP) h1'
      · exact Finset.disjoint_left.mp hdisjA hxP h2'
    · exact hCI_clean x ((hSCompInt_iff x).mpr hCI)
  have hSComp_sub_U : ∀ x ∈ W.compassVerts, x ∈ U_cur \ (X ∪ SA) := fun x hx => by
    obtain ⟨w, hxw⟩ := wall_compassVerts_has_adj hGc hh4 W hx
    have hQ_xw : Q.adj.Adj x w := hadj ▸ ((hGc_adj_iff x w).mp hxw).1
    have hx_in := (hQ_iso x w hQ_xw).1
    have hx_cl := hSComp_clean x ((hSComp_iff x).mpr hx)
    refine Finset.mem_sdiff.mpr ⟨?_, fun hm => ?_⟩
    · rcases Finset.mem_insert.mp hx_in with rfl | hxU
      · exact absurd (Finset.mem_union_left _ (Finset.mem_insert_self x X)) hx_cl
      · exact hxU
    · rcases Finset.mem_union.mp hm with hxX | hxA
      · exact hx_cl (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxX))
      · exact hx_cl (Finset.mem_union_right _ hxA)
  have hSComp_noY : ∀ x ∈ W.compassVerts, ¬ Q.adj.Adj y x := fun x hx hQyx => by
    apply hNoYNbr
    have hxS := (hSComp_iff x).mpr hx
    have hy_lt : y < C.n := hn ▸ (hQ.adj_lt hQyx).1
    refine ⟨x, Finset.mem_range.mp (hSComp_sub hxS), y, hy_lt, ?_⟩
    simp only [MSO2Formula.Sat, Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega),
      heVSComp, hcolY, Finset.mem_singleton, sat_adj']
    exact ⟨hxS, trivial, hadj.symm ▸ hQyx.symm⟩
  -- Adjacency agreements on `SComp`
  have hAdj_Gc : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ G_clean.adj.Adj x y' := fun x hx y' hy' => by
    rw [hGc_adj_iff]
    exact ⟨fun h => ⟨h, hSComp_clean x hx, hSComp_clean y' hy'⟩, fun h => h.1⟩
  have hAdj_comp : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y' := fun x hx y' hy' => by
    rw [hAdj_Gc x hx y' hy', wall_compassGraph_adj_iff W ((hSComp_iff x).mp hx) ((hSComp_iff y').mp hy')]
  have hSComp_lt_G : ∀ x ∈ SComp, x < G_clean.n := fun x hx => hn ▸ Finset.mem_range.mp (hSComp_sub hx)
  -- Flatness of `W`
  change MSO2Formula.Sat C envInner (noCrossForm vScr (vScr + 1) vsScr (vsScr + 1) (vsScr + 2) 3
    (vWallBase + folioApexWallCornerIdx h 0) (vWallBase + folioApexWallCornerIdx h 1)
    (vWallBase + folioApexWallCornerIdx h 2) (vWallBase + folioApexWallCornerIdx h 3)) at hNoCross
  rw [sat_noCrossForm hGc W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
    (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
    (fun x hx y' hy' => hAdj_Gc x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))
    (hW_corner 0) (hW_corner 1) (hW_corner 2) (hW_corner 3)] at hNoCross
  have hW_flat : W.IsFlat := (W.isFlat_iff_no_cross hGc (by wr_omega) (by wr_omega)).mpr hNoCross
  have hP_valid : W.compassSociety.IsValid := W.compassSociety_isValid hGc (by wr_omega) (by wr_omega)
  have hcomp_valid : W.compassGraph.IsValid := W.compassGraph_isValid hGc
  have hnc : ¬ W.compassSociety.HasProperCross := (lemma_8_3_iff hP_valid).mp hW_flat
  exact ⟨W, hW_flat, hW_corner, hSPer_iff, hSComp_iff, hSComp_sub_U, hSComp_noY, hAdj_comp, hSComp_lt_G⟩

set_option maxHeartbeats 2000000 in
private lemma folioApexSound_extractMarksDB {Q : Graph} (hQ : Q.IsValid)
    {X SA SPer SComp SZ SMarks SD SB : Finset ℕ}
    {a y kApex q η M_snap vWallBase vSnapBase vScr vsPartBase vsSnapPBase vsScr : ℕ}
    {C : ColoredGraph (a + 1)}
    (hq1 : 1 ≤ q)
    (hvWall_eq : vWallBase = 1 + kApex)
    (hvSnap_eq : vSnapBase = vWallBase + (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length)
    (hvScr_eq : vScr = vSnapBase + M_snap + η)
    (hvsPart_eq : vsPartBase = 8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length)
    (hvsSnapP_eq : vsSnapPBase = vsPartBase + (8 * (q + 2)) * (8 * (q + 2)))
    (hvsScr_eq : vsScr = vsSnapPBase + (M_snap + η))
    {envInner : MSO2Formula.Env}
    (hSComp_sub : SComp ⊆ Finset.range C.n)
    (hSZ_sub : SZ ⊆ Finset.range C.n)
    (hSMarks_sub : SMarks ⊆ Finset.range C.n)
    (hSD_sub : SD ⊆ Finset.range C.n)
    (hSB_sub : SB ⊆ Finset.range C.n)
    (heVSPer : envInner.vsEnv 1 = SPer) (heVSComp : envInner.vsEnv 3 = SComp)
    (heVSZ : envInner.vsEnv 4 = SZ) (heVSMarks : envInner.vsEnv 5 = SMarks)
    (heVSD : envInner.vsEnv 6 = SD) (heVSB : envInner.vsEnv 7 = SB)
    (W : Wall (deleteVertsGraph Q (insert y X ∪ SA)) (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16))
    (hW_flat : W.IsFlat)
    (hW_corner : ∀ j : Fin 4, envInner.vEnv (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) j) = W.corner j)
    (hSPer_iff : ∀ x, x ∈ SPer ↔ x ∈ W.perimeterVerts)
    (hSComp_iff : ∀ x, x ∈ SComp ↔ x ∈ W.compassVerts)
    (hAdj_comp : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y')
    (hSComp_lt_G : ∀ x ∈ SComp, x < (deleteVertsGraph Q (insert y X ∪ SA)).n)
    (hLinkedZ : (linkedBag4Form vScr (vScr + 1) (vScr + 2) (vScr + 3) (vScr + 4) (vScr + 5)
        vsScr (vsScr + 1) (vsScr + 2) (vsScr + 3) (vsScr + 4) 3 4
        (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨0, by decide⟩)
        (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨1, by decide⟩)
        (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨2, by decide⟩)
        (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨3, by decide⟩)).Sat C envInner)
    (hMarksDef : (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 5)
          (.and (.vMem vScr 4) (orForm (.vMem vScr 1)
            (.existsVS vsScr (.and (vSubsetAt (vScr + 1) vsScr 3)
              (.and (vDisjointAt (vScr + 1) vsScr 4)
                (.and (vConnectedAt (vScr + 1) (vScr + 2) (vsScr + 1) vsScr)
                  (.and (.existsV (vScr + 1) (.and (.vMem (vScr + 1) vsScr) (.vMem (vScr + 1) 1)))
                        (vAdjSetAt (vScr + 1) vScr vsScr))))))))))
        (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 5)).Sat C envInner)
    (hDDef : (MSO2Formula.and (vSubsetAt vScr 6 4)
        (.and (vDisjointAt vScr 6 5)
          (.and (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 6)
            (allV vScr (allV (vScr + 1)
              (impForm (.and (.vMem vScr 6)
                             (torsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))
                       (orForm (.vMem (vScr + 1) 6) (.vMem (vScr + 1) 5)))))))).Sat C envInner)
    (hBDef : (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 7)
          (.and (.vMem vScr 6) (.existsV (vScr + 1)
            (.and (.vMem (vScr + 1) 5) (torsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))))))
        (.and (vNonemptyAt vScr 7)
          (.existsVS (vsScr + 3) (.and
            (allV vScr (iffForm (.vMem vScr (vsScr + 3)) (.and (.vMem vScr 4) (.neg (.vMem vScr 6)))))
            (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 (vsScr + 3)))))).Sat C envInner) :
    SZ ⊆ SComp ∧
    IsLinkedBag W.compassSociety.graph W.compassSociety.sites.toFinset SZ 4 ∧
    (∀ U : Finset ℕ, U.Nonempty → U ⊆ SZ → Disjoint U W.compassSociety.sites.toFinset →
      4 ≤ (torsoNbrs W.compassSociety.graph SZ U).card) ∧
    (∀ z' ∈ SZ, z' ∈ W.compassVerts) ∧
    Nonempty (ExteriorDiskDrawing (setTorso W.compassSociety.graph SZ) SZ W.compassSociety.sites
      SZ (setTorso W.compassSociety.graph SZ) none) ∧
    (∀ z', z' ∈ SMarks ↔ z' ∈ SZ ∧
      (z' ∈ W.perimeterVerts ∨ ∃ w < W.compassGraph.n, w ∉ SZ ∧ w ∈ W.perimeterVerts ∧
        z' ∈ omittedCompNbrs W.compassGraph SZ w)) ∧
    SMarks ⊆ SZ ∧
    W.compassSociety.sites.toFinset ⊆ SMarks ∧
    ((setTorso W.compassSociety.graph SZ).induce (SMarks : Set ℕ)).Connected ∧
    SD ⊆ SZ \ SMarks ∧ SD.Nonempty ∧
    ((setTorso W.compassSociety.graph SZ).induce (SD : Set ℕ)).Connected ∧
    (∀ u ∈ SD, ∀ v ∈ SZ, (setTorso W.compassSociety.graph SZ).Adj u v → v ∈ SD ∨ v ∈ SMarks) ∧
    (∀ v, v ∈ SB ↔ v ∈ SD ∧ ∃ m ∈ SMarks, (setTorso W.compassSociety.graph SZ).Adj v m) ∧
    SB ⊆ SD ∧ SB.Nonempty ∧
    (∀ u ∈ SD, ∀ v ∈ SZ \ SD, (setTorso W.compassSociety.graph SZ).Adj u v → u ∈ SB) ∧
    ((setTorso W.compassSociety.graph SZ).induce ((SZ \ SD : Finset ℕ) : Set ℕ)).Connected := by
  classical
  let N := 8 * (q + 2)
  let h := 3 * N + 16
  have hh4 : 4 ≤ h := by dsimp [h, N]; wr_omega
  have hGc : (deleteVertsGraph Q (insert y X ∪ SA)).IsValid := deleteVertsGraph_isValid hQ _
  have hP_valid : W.compassSociety.IsValid := W.compassSociety_isValid hGc (by wr_omega) (by wr_omega)
  have hcomp_valid : W.compassGraph.IsValid := W.compassGraph_isValid hGc
  have hnc : ¬ W.compassSociety.HasProperCross := (lemma_8_3_iff hP_valid).mp hW_flat
  -- 4. Reconstruct `PublicGridData W`!
  have hcorners_nd_v : ([vWallBase + folioApexWallCornerIdx h 0, vWallBase + folioApexWallCornerIdx h 1,
      vWallBase + folioApexWallCornerIdx h 2, vWallBase + folioApexWallCornerIdx h 3] : List ℕ).Nodup := by
    have hinj := elemWallCorner_injective (h := h) (r := h) (by wr_omega) (by wr_omega)
    have hne_c : ∀ i j : Fin 4, i ≠ j → folioApexWallCornerIdx h i ≠ folioApexWallCornerIdx h j := fun i j hij heq => by
      have h1 := (folioApexWallCornerIdx_spec (by wr_omega : 2 ≤ h) i).2
      have h2 := (folioApexWallCornerIdx_spec (by wr_omega : 2 ≤ h) j).2
      rw [heq] at h1
      exact hij (hinj (h1.symm.trans h2))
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
        not_false_eq_true, and_true, not_or]; wr_omega, hcorners_nd_v, fun a ha b hb => ?_⟩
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
    (vWallBase + folioApexWallCornerIdx h 2) (vWallBase + folioApexWallCornerIdx h 3)) at hLinkedZ
  rw [sat_linkedBag4Form W hv_nd_lb hvs_nd_lb
    (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
    (by rw [heVSZ]; exact hSZ_sub) (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
    (fun x hx y' hy' => hAdj_comp x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))
    (hW_corner 0) (hW_corner 1) (hW_corner 2) (hW_corner 3) (W.cornerList_nodup (by wr_omega) (by wr_omega))] at hLinkedZ
  rw [heVSZ, heVSComp] at hLinkedZ
  obtain ⟨hZ_sub_Comp, hZ_linked⟩ := hLinkedZ
  have hZ_comp : ∀ z' ∈ SZ, z' ∈ W.compassVerts := fun z' hz' => (hSComp_iff z').mp (hZ_sub_Comp hz')
  have h4_Z : ∀ U : Finset ℕ, U.Nonempty → U ⊆ SZ → Disjoint U W.compassSociety.sites.toFinset →
      4 ≤ (torsoNbrs W.compassSociety.graph SZ U).card := fun U hUne hUZ hUd =>
    lemma_8_2_c hcomp_valid hZ_linked.1 hZ_linked.2.1 hZ_linked.2.2.2 hUne hUZ hUd
  have hED_ne := torso_exteriorDiskDrawing hP_valid (by simp [Wall.compassSociety, Wall.cornerList]) hZ_linked hnc
  -- Unpack `hMarksDef`
  obtain ⟨hMarks_char, hMarks_conn_sat⟩ := hMarksDef
  have hMarks_def : ∀ z', z' ∈ SMarks ↔ z' ∈ SZ ∧
      (z' ∈ W.perimeterVerts ∨ ∃ w < W.compassGraph.n, w ∉ SZ ∧ w ∈ W.perimeterVerts ∧
        z' ∈ omittedCompNbrs W.compassGraph SZ w) := by
    intro z'
    rw [sat_allV] at hMarks_char
    constructor
    · intro hzM
      have h1 := (sat_iffForm.mp (hMarks_char z' (Finset.mem_range.mp (hSMarks_sub hzM)))).mp
        (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSMarks]; exact hzM)
      obtain ⟨hzZ, hdis⟩ := h1
      simp only [MSO2Formula.Sat, Function.update_self, heVSZ] at hzZ
      rw [sat_orForm] at hdis
      refine ⟨hzZ, ?_⟩
      rcases hdis with hP | ⟨K, hKsub, hKcomp, hKdisj, hKconn, hKper, hKadj⟩
      · left; exact (hSPer_iff z').mp (by dsimp only [MSO2Formula.Sat] at hP; rw [Function.update_self, heVSPer] at hP; exact hP)
      · right
        rw [sat_vSubsetAt (by dsimp only; rw [Function.update_self]; exact hKsub)] at hKcomp; simp only [Function.update_self, Function.update_of_ne (show 3 ≠ vsScr by wr_omega), heVSComp] at hKcomp
        rw [sat_vDisjointAt (by dsimp only; rw [Function.update_self]; exact hKsub)] at hKdisj; simp only [Function.update_self, Function.update_of_ne (show 4 ≠ vsScr by wr_omega), heVSZ] at hKdisj
        rw [sat_vConnectedAt (by wr_omega) (by wr_omega) (by dsimp only; rw [Function.update_self]; exact hKsub)] at hKconn; dsimp only at hKconn; rw [Function.update_self] at hKconn
        obtain ⟨w, _, hwK, hwP⟩ := hKper
        simp only [MSO2Formula.Sat, Function.update_self, Function.update_of_ne (show 1 ≠ vsScr by wr_omega), heVSPer] at hwK hwP
        rw [sat_vAdjSetAt (by wr_omega) (by dsimp only; rw [Function.update_self]; exact hKsub)] at hKadj
        simp only [Function.update_self] at hKadj
        obtain ⟨u, huK, hzu⟩ := hKadj
        have hK_off : ∀ x ∈ K, x < W.compassGraph.n ∧ x ∉ SZ := fun x hx =>
          ⟨hSComp_lt_G x (hKcomp hx), Finset.disjoint_left.mp hKdisj hx⟩
        obtain ⟨p⟩ := hKconn.preconnected ⟨w, hwK⟩ ⟨u, huK⟩
        have hreach : (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ SZ}).Reachable
            ⟨w, hK_off w hwK⟩ ⟨u, hK_off u huK⟩ := by
          suffices ∀ {a' b' : (K : Set ℕ)} (q' : (C.adj.induce (K : Set ℕ)).Walk a' b'),
              (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ SZ}).Reachable
                ⟨a'.1, hK_off a'.1 a'.2⟩ ⟨b'.1, hK_off b'.1 b'.2⟩ from this p
          intro a' b' q'; induction q' with
          | nil => exact .refl _
          | @cons s t _ hst _ ih =>
            exact (show (W.compassGraph.adj.induce _).Adj ⟨s.1, hK_off s.1 s.2⟩ ⟨t.1, hK_off t.1 t.2⟩ from
              (hAdj_comp s.1 (hKcomp s.2) t.1 (hKcomp t.2)).mp hst).reachable.trans ih
        refine ⟨w, (hK_off w hwK).1, (hK_off w hwK).2, (hSPer_iff w).mp hwP, ?_⟩
        exact (mem_omittedCompNbrs_iff (hK_off w hwK)).mpr ⟨hzZ, u, hK_off u huK, hreach,
          ((hAdj_comp z' (hZ_sub_Comp hzZ) u (hKcomp huK)).mp hzu).symm⟩
    · rintro ⟨hzZ, hP | ⟨w, hwlt, hwnZ, hwP, hzN⟩⟩
      · have h1 := (sat_iffForm.mp (hMarks_char z' (Finset.mem_range.mp (hSZ_sub hzZ)))).mpr
          ⟨by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSZ]; exact hzZ,
           sat_orForm.mpr (Or.inl (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSPer]; exact (hSPer_iff z').mpr hP))⟩
        dsimp only [MSO2Formula.Sat] at h1; rw [Function.update_self, heVSMarks] at h1; exact h1
      · obtain ⟨_, u, hu, hreach, huz⟩ := (mem_omittedCompNbrs_iff ⟨hwlt, hwnZ⟩).mp hzN
        obtain ⟨p⟩ := hreach
        let K : Finset ℕ := (p.support.map Subtype.val).toFinset
        have hK_off : ∀ x ∈ K, x < W.compassGraph.n ∧ x ∉ SZ := fun x hx => by
          obtain ⟨y', _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact y'.2
        have hK_comp : K ⊆ SComp := fun x hx => by
          obtain ⟨y', hy', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
          rw [hSComp_iff]
          cases p with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy'
            rw [hy']; exact Or.inl hwP
          | @cons a' b' _ hab' _ =>
            have hmem_c : ∀ {s t : {x | x < W.compassGraph.n ∧ x ∉ SZ}}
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
          have hrp : ∀ {s t : {x | x < W.compassGraph.n ∧ x ∉ SZ}}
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
                  (hAdj_comp c'.1 (hK_comp hc) d'.1 (hK_comp hd)).mpr hcd').reachable.trans
                  (ih (fun z' hz' => hsub z' (List.mem_cons_of_mem _ hz')) hd x ⟨v, hr, hvx⟩)
          have hsub_p : ∀ v ∈ p.support, v.1 ∈ K := fun v hv => List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
          exact (hrp p hsub_p hwK a' (List.mem_map.mp (List.mem_toFinset.mp a'.2))).symm.trans
            (hrp p hsub_p hwK b' (List.mem_map.mp (List.mem_toFinset.mp b'.2)))
        have h1 := (sat_iffForm.mp (hMarks_char z' (Finset.mem_range.mp (hSZ_sub hzZ)))).mpr
          (And.intro
            (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSZ]; exact hzZ)
            (sat_orForm.mpr (Or.inr ⟨K, hKsub,
              by rw [sat_vSubsetAt (by dsimp only; rw [Function.update_self]; exact hKsub)]; simp only [Function.update_self, Function.update_of_ne (show 3 ≠ vsScr by wr_omega), heVSComp]; exact hK_comp,
              by rw [sat_vDisjointAt (by dsimp only; rw [Function.update_self]; exact hKsub)]; simp only [Function.update_self, Function.update_of_ne (show 4 ≠ vsScr by wr_omega), heVSZ]; exact Finset.disjoint_left.mpr fun x hx => (hK_off x hx).2,
              by rw [sat_vConnectedAt (by wr_omega) (by wr_omega) (by dsimp only; rw [Function.update_self]; exact hKsub)]; dsimp only; rw [Function.update_self]; exact hKconn,
              ⟨w, Finset.mem_range.mp (hKsub hwK), by simp only [MSO2Formula.Sat, Function.update_self, Function.update_of_ne (show 1 ≠ vsScr by wr_omega), heVSPer]; exact ⟨hwK, (hSPer_iff w).mpr hwP⟩⟩,
              by rw [sat_vAdjSetAt (by wr_omega) (by dsimp only; rw [Function.update_self]; exact hKsub)]; simp only [Function.update_self]; exact ⟨u, huK, ((hAdj_comp u (hK_comp huK) z' (hZ_sub_Comp hzZ)).mpr huz).symm⟩⟩)))
        dsimp only [MSO2Formula.Sat] at h1; rw [Function.update_self, heVSMarks] at h1; exact h1
  have hMarks_sub : SMarks ⊆ SZ := fun x hx => ((hMarks_def x).mp hx).1
  have hΩ_sub_Marks : W.compassSociety.sites.toFinset ⊆ SMarks := fun v hv => by
    refine (hMarks_def v).mpr ⟨hZ_linked.1 hv, Or.inl ?_⟩
    simp only [Wall.compassSociety, Wall.cornerList, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact W.corner_mem_perimeterVerts (by wr_omega) (by wr_omega) _
  rw [sat_torsoConnForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
    (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSMarks]; exact hSMarks_sub)
    (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
    (fun x hx y' hy' => hAdj_comp x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))] at hMarks_conn_sat
  rw [heVSZ, heVSMarks] at hMarks_conn_sat
  -- Unpack `hDDef`
  obtain ⟨hD_subZ, hD_disjM, hD_conn_sat, hD_comp_sat⟩ := hDDef
  rw [sat_vSubsetAt (by rw [heVSD]; exact hSD_sub), heVSD, heVSZ] at hD_subZ
  rw [sat_vDisjointAt (by rw [heVSD]; exact hSD_sub), heVSD, heVSMarks] at hD_disjM
  rw [sat_torsoConnForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
    (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSD]; exact hSD_sub)
    (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
    (fun x hx y' hy' => hAdj_comp x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))] at hD_conn_sat
  rw [heVSZ, heVSD] at hD_conn_sat
  have hD_sub : SD ⊆ SZ \ SMarks := fun x hx => Finset.mem_sdiff.mpr ⟨hD_subZ hx, Finset.disjoint_left.mp hD_disjM hx⟩
  have hD_ne : SD.Nonempty := by obtain ⟨⟨v, hv⟩⟩ := hD_conn_sat.nonempty; exact ⟨v, hv⟩
  have hD_comp : ∀ u ∈ SD, ∀ v ∈ SZ, (setTorso W.compassSociety.graph SZ).Adj u v → v ∈ SD ∨ v ∈ SMarks := by
    intro u hu v hv hadj_S
    rw [sat_allV] at hD_comp_sat
    have h1 := sat_allV.mp (hD_comp_sat u (Finset.mem_range.mp (hSD_sub hu))) v (Finset.mem_range.mp (hSZ_sub hv))
    have h2 := sat_impForm.mp h1 ⟨by dsimp only [MSO2Formula.Sat]; rw [Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega), Function.update_self, heVSD]; exact hu, ?_⟩
    · rw [sat_orForm] at h2
      simpa only [MSO2Formula.Sat, Function.update_self, heVSD, heVSMarks] using h2
    · rw [sat_torsoAdjForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_comp x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))]
      simpa only [Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega), heVSZ, Wall.compassSociety] using hadj_S
  -- Unpack `hBDef`
  obtain ⟨hB_char, hB_ne_sat, hZD_ex⟩ := hBDef
  have hB_def : ∀ v, v ∈ SB ↔ v ∈ SD ∧ ∃ m ∈ SMarks, (setTorso W.compassSociety.graph SZ).Adj v m := by
    intro v
    rw [sat_allV] at hB_char
    constructor
    · intro hvB
      have h1 := (sat_iffForm.mp (hB_char v (Finset.mem_range.mp (hSB_sub hvB)))).mp (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSB]; exact hvB)
      obtain ⟨hvD, m, hm_lt, hmM, hmAdj⟩ := h1
      simp only [MSO2Formula.Sat, Function.update_self, heVSD] at hvD
      simp only [MSO2Formula.Sat, Function.update_self, heVSMarks] at hmM
      rw [sat_torsoAdjForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_comp x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))] at hmAdj
      simp only [Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega), heVSZ] at hmAdj
      exact ⟨hvD, m, hmM, hmAdj⟩
    · rintro ⟨hvD, m, hmM, hmAdj⟩
      have h1 := (sat_iffForm.mp (hB_char v (Finset.mem_range.mp (hSD_sub hvD)))).mpr
        ⟨by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSD]; exact hvD,
         m, Finset.mem_range.mp (hSMarks_sub hmM),
         by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSMarks]; exact hmM, ?_⟩
      · dsimp only [MSO2Formula.Sat] at h1; rw [Function.update_self, heVSB] at h1; exact h1
      · rw [sat_torsoAdjForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
          (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
          (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
          (fun x hx y' hy' => hAdj_comp x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))]
        simpa only [Function.update_self, Function.update_of_ne (show vScr ≠ vScr + 1 by wr_omega), heVSZ, Wall.compassSociety] using hmAdj
  have hB_sub : SB ⊆ SD := fun v hv => ((hB_def v).mp hv).1
  rw [sat_vNonemptyAt (by rw [heVSB]; exact hSB_sub), heVSB] at hB_ne_sat
  have hB_sep : ∀ u ∈ SD, ∀ v ∈ SZ \ SD, (setTorso W.compassSociety.graph SZ).Adj u v → u ∈ SB := by
    intro u hu v hv hadj_S
    obtain ⟨hvZ, hvnD⟩ := Finset.mem_sdiff.mp hv
    have hvM : v ∈ SMarks := (hD_comp u hu v hvZ hadj_S).resolve_left hvnD
    exact (hB_def u).mpr ⟨hu, v, hvM, hadj_S⟩
  obtain ⟨SZD, hSZD_sub, hSZD_char, hSZD_conn⟩ := hZD_ex
  have hSZD_eq : SZD = SZ \ SD := by
    ext x
    rw [sat_allV] at hSZD_char
    simp only [Finset.mem_sdiff]
    constructor
    · intro hx
      have h1 := (sat_iffForm.mp (hSZD_char x (Finset.mem_range.mp (hSZD_sub hx)))).mp
        (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, Function.update_self]; exact hx)
      simpa only [MSO2Formula.Sat, Function.update_self, Function.update_of_ne (show 4 ≠ vsScr + 3 by wr_omega),
        Function.update_of_ne (show 6 ≠ vsScr + 3 by wr_omega), heVSZ, heVSD] using h1
    · rintro ⟨hxZ, hxnD⟩
      have h1 := (sat_iffForm.mp (hSZD_char x (Finset.mem_range.mp (hSZ_sub hxZ)))).mpr
        (by simpa only [MSO2Formula.Sat, Function.update_self, Function.update_of_ne (show 4 ≠ vsScr + 3 by wr_omega),
          Function.update_of_ne (show 6 ≠ vsScr + 3 by wr_omega), heVSZ, heVSD] using And.intro hxZ hxnD)
      dsimp only [MSO2Formula.Sat] at h1; rw [Function.update_self, Function.update_self] at h1; exact h1
  rw [sat_torsoConnForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (fun x => by simp only [Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSComp]; exact hSComp_iff x)
    (by simp only [Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSComp]; exact hSComp_sub)
    (by simp only [Function.update_of_ne (show 4 ≠ vsScr + 3 by wr_omega), Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSZ, heVSComp]; exact hZ_sub_Comp)
    (by simp only [Function.update_self]; exact hSZD_sub)
    (fun x hx => by simp only [Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSComp] at hx; exact hSComp_lt_G x hx)
    (fun x hx y' hy' => by
      simp only [Function.update_of_ne (show 3 ≠ vsScr + 3 by wr_omega), heVSComp] at hx hy'
      exact hAdj_comp x hx y' hy')] at hSZD_conn
  dsimp only at hSZD_conn
  rw [show Function.update envInner.vsEnv (vsScr + 3) SZD (vsScr + 3) = SZ \ SD by
        rw [Function.update_self, hSZD_eq],
      show Function.update envInner.vsEnv (vsScr + 3) SZD 4 = SZ by
        rw [Function.update_of_ne (show 4 ≠ vsScr + 3 by wr_omega), heVSZ]] at hSZD_conn
  exact ⟨hZ_sub_Comp, hZ_linked, h4_Z, hZ_comp, hED_ne, hMarks_def, hMarks_sub, hΩ_sub_Marks,
    hMarks_conn_sat, hD_sub, hD_ne, hD_conn_sat, hD_comp, hB_def, hB_sub, hB_ne_sat, hB_sep, hSZD_conn⟩

set_option maxHeartbeats 2000000 in
private lemma folioApexSound_extractPublicGrid {Q : Graph} (hQ : Q.IsValid)
    {X SA SPer SComp SZ SMarks SD SB : Finset ℕ}
    {a y kApex q lam η μ M_snap mA vWallBase vSnapBase vScr vsPartBase vsSnapPBase vsScr : ℕ}
    {C : ColoredGraph (a + 1)}
    (hq1 : 1 ≤ q)
    (hvWall_eq : vWallBase = 1 + kApex)
    (hvSnap_eq : vSnapBase = vWallBase + (folioApexWallCoords (3 * (8 * (q + 2)) + 16)).length)
    (hvScr_eq : vScr = vSnapBase + M_snap + η)
    (hvsPart_eq : vsPartBase = 8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length)
    (hvsSnapP_eq : vsSnapPBase = vsPartBase + (8 * (q + 2)) * (8 * (q + 2)))
    (hvsScr_eq : vsScr = vsSnapPBase + (M_snap + η))
    {envInner : MSO2Formula.Env}
    (hSComp_sub : SComp ⊆ Finset.range C.n)
    (hSZ_sub : SZ ⊆ Finset.range C.n)
    (hSMarks_sub : SMarks ⊆ Finset.range C.n)
    (hSD_sub : SD ⊆ Finset.range C.n)
    (hSB_sub : SB ⊆ Finset.range C.n)
    {fPart : Fin ((8 * (q + 2)) * (8 * (q + 2))) → Finset ℕ}
    (hfPart_sub : ∀ idx, fPart idx ⊆ Finset.range C.n)
    (heVSPer : envInner.vsEnv 1 = SPer) (heVSComp : envInner.vsEnv 3 = SComp)
    (heVSZ : envInner.vsEnv 4 = SZ) (heVSMarks : envInner.vsEnv 5 = SMarks)
    (heVSD : envInner.vsEnv 6 = SD) (heVSB : envInner.vsEnv 7 = SB)
    (heVSPart : ∀ idx : Fin ((8 * (q + 2)) * (8 * (q + 2))), envInner.vsEnv (vsPartBase + idx.1) = fPart idx)
    (W : Wall (deleteVertsGraph Q (insert y X ∪ SA)) (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16))
    (hW_flat : W.IsFlat)
    (hW_corner : ∀ j : Fin 4, envInner.vEnv (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) j) = W.corner j)
    (hSPer_iff : ∀ x, x ∈ SPer ↔ x ∈ W.perimeterVerts)
    (hSComp_iff : ∀ x, x ∈ SComp ↔ x ∈ W.compassVerts)
    (hAdj_comp : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y')
    (hSComp_lt_G : ∀ x ∈ SComp, x < (deleteVertsGraph Q (insert y X ∪ SA)).n)
    (hLinkedZ : (linkedBag4Form vScr (vScr + 1) (vScr + 2) (vScr + 3) (vScr + 4) (vScr + 5)
        vsScr (vsScr + 1) (vsScr + 2) (vsScr + 3) (vsScr + 4) 3 4
        (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨0, by decide⟩)
        (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨1, by decide⟩)
        (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨2, by decide⟩)
        (vWallBase + folioApexWallCornerIdx (3 * (8 * (q + 2)) + 16) ⟨3, by decide⟩)).Sat C envInner)
    (hMarksDef : (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 5)
          (.and (.vMem vScr 4) (orForm (.vMem vScr 1)
            (.existsVS vsScr (.and (vSubsetAt (vScr + 1) vsScr 3)
              (.and (vDisjointAt (vScr + 1) vsScr 4)
                (.and (vConnectedAt (vScr + 1) (vScr + 2) (vsScr + 1) vsScr)
                  (.and (.existsV (vScr + 1) (.and (.vMem (vScr + 1) vsScr) (.vMem (vScr + 1) 1)))
                        (vAdjSetAt (vScr + 1) vScr vsScr))))))))))
        (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 5)).Sat C envInner)
    (hDDef : (MSO2Formula.and (vSubsetAt vScr 6 4)
        (.and (vDisjointAt vScr 6 5)
          (.and (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 6)
            (allV vScr (allV (vScr + 1)
              (impForm (.and (.vMem vScr 6)
                             (torsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))
                       (orForm (.vMem (vScr + 1) 6) (.vMem (vScr + 1) 5)))))))).Sat C envInner)
    (hBDef : (MSO2Formula.and (allV vScr (iffForm (.vMem vScr 7)
          (.and (.vMem vScr 6) (.existsV (vScr + 1)
            (.and (.vMem (vScr + 1) 5) (torsoAdjForm (vScr + 2) (vScr + 3) vsScr (vsScr + 1) 3 4 vScr (vScr + 1)))))))
        (.and (vNonemptyAt vScr 7)
          (.existsVS (vsScr + 3) (.and
            (allV vScr (iffForm (.vMem vScr (vsScr + 3)) (.and (.vMem vScr 4) (.neg (.vMem vScr 6)))))
            (torsoConnForm vScr (vScr + 1) (vScr + 2) (vScr + 3) vsScr (vsScr + 1) (vsScr + 2) 3 4 (vsScr + 3)))))).Sat C envInner)
    (hPartCells : (MSO2Formula.and (conj ((List.range ((8 * (q + 2)) * (8 * (q + 2)))).map fun idx =>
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
                    (vsPartBase + r * (8 * (q + 2)) + c) (vsPartBase + (r + 1) * (8 * (q + 2)) + c))))))).Sat C envInner)
    (hBlockDisj : (disj ((List.finRange 3).flatMap fun bi =>
        (List.finRange 3).map fun bj =>
          blockStampBody a mA q lam η μ M_snap bi bj 1 vSnapBase vScr 3 4 6 7 vsPartBase vsSnapPBase vsScr
            (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length)).Sat C envInner) :
    ∃ PG : PublicGridData W,
      PG.Z = SZ ∧ PG.D = SD ∧ PG.B = SB ∧
      (∀ (r c : Fin (8 * (q + 2))), PG.Part r c = fPart ⟨r.1 * (8 * (q + 2)) + c.1, by have := r.2; have := c.2; wr_nlinarith⟩) ∧
      (blockStampBody a mA q lam η μ M_snap PG.bi PG.bj 1 vSnapBase vScr 3 4 6 7 vsPartBase vsSnapPBase vsScr
        (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length).Sat C envInner := by
  classical
  let N := 8 * (q + 2)
  obtain ⟨hZ_sub_Comp, hZ_linked, h4_Z, hZ_comp, ⟨ED⟩, hMarks_def, hMarks_sub, hΩ_sub_Marks,
    hMarks_conn_sat, hD_sub, hD_ne, hD_conn_sat, hD_comp, hB_def, hB_sub, hB_ne_sat, hB_sep, hSZD_conn⟩ :=
    folioApexSound_extractMarksDB hQ hq1 hvWall_eq hvSnap_eq hvScr_eq hvsPart_eq hvsSnapP_eq hvsScr_eq
      hSComp_sub hSZ_sub hSMarks_sub hSD_sub hSB_sub heVSPer heVSComp heVSZ heVSMarks heVSD heVSB
      W hW_flat hW_corner hSPer_iff hSComp_iff hAdj_comp hSComp_lt_G hLinkedZ hMarksDef hDDef hBDef
  -- Unpack `hPartCells`
  obtain ⟨hP_sub_conn, hP_disj_sat, hP_cov_sat, hP_horiz, hP_vert⟩ := hPartCells
  let Part (r c : Fin N) : Finset ℕ := fPart ⟨r.1 * N + c.1, by have hr := r.2; have hc := c.2; dsimp [N] at *; wr_nlinarith⟩
  have hP_sub : ∀ r c, Part r c ⊆ SD := fun r c => by
    rw [sat_conj'] at hP_sub_conn
    have hidx : r.1 * N + c.1 < N * N := by have hr := r.2; have hc := c.2; dsimp [N] at *; wr_nlinarith
    have hpair := hP_sub_conn _ (List.mem_map.mpr ⟨r.1 * N + c.1, List.mem_range.mpr hidx, rfl⟩)
    dsimp only [MSO2Formula.Sat] at hpair
    have h1 := hpair.1
    rw [sat_vSubsetAt (by rw [heVSPart ⟨_, hidx⟩]; exact hfPart_sub _), heVSPart ⟨_, hidx⟩, heVSD] at h1
    exact h1
  have hP_conn_ind : ∀ r c, ((setTorso W.compassSociety.graph SZ).induce (Part r c : Set ℕ)).Connected := fun r c => by
    rw [sat_conj'] at hP_sub_conn
    have hidx : r.1 * N + c.1 < N * N := by have hr := r.2; have hc := c.2; dsimp [N] at *; wr_nlinarith
    have hpair := hP_sub_conn _ (List.mem_map.mpr ⟨r.1 * N + c.1, List.mem_range.mpr hidx, rfl⟩)
    dsimp only [MSO2Formula.Sat] at hpair
    have h2 := hpair.2
    have hidx' : r.1 * N + c.1 < (8 * (q + 2)) * (8 * (q + 2)) := hidx
    rw [sat_torsoConnForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
      (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSPart ⟨_, hidx⟩]; exact hfPart_sub _)
      (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
      (fun x hx y' hy' => hAdj_comp x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))] at h2
    rw [heVSZ, heVSPart ⟨_, hidx⟩] at h2
    exact h2
  have hP_ne : ∀ r c, (Part r c).Nonempty := fun r c => by
    obtain ⟨⟨v, hv⟩⟩ := (hP_conn_ind r c).nonempty; exact ⟨v, hv⟩
  have hP_conn : ∀ r c, ∀ u ∈ Part r c, ∀ v ∈ Part r c,
      ∃ w : (setTorso W.compassSociety.graph SZ).Walk u v, ∀ x ∈ w.support, x ∈ Part r c := fun r c u hu v hv => by
    obtain ⟨w⟩ := (hP_conn_ind r c).preconnected ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨w.map (SimpleGraph.Embedding.induce _).toHom, fun x hx => ?_⟩
    change x ∈ (w.map (SimpleGraph.Embedding.induce _).toHom).support at hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y', _, rfl⟩ := hx; exact y'.2
  have hP_disj : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (Part r₁ c₁) (Part r₂ c₂) := fun r₁ c₁ r₂ c₂ hne => by
    have h1 : r₁.1 * N + c₁.1 < N * N := by have hr := r₁.2; have hc := c₁.2; dsimp [N] at *; wr_nlinarith
    have h2 : r₂.1 * N + c₂.1 < N * N := by have hr := r₂.2; have hc := c₂.2; dsimp [N] at *; wr_nlinarith
    have hne_idx : r₁.1 * N + c₁.1 ≠ r₂.1 * N + c₂.1 := fun heq => by
      have hr : r₁.1 = r₂.1 := by wr_nlinarith [c₁.2, c₂.2]
      have hc : c₁.1 = c₂.1 := by wr_nlinarith
      exact hne (Prod.ext (Fin.ext hr) (Fin.ext hc))
    rw [sat_conj'] at hP_disj_sat
    rcases lt_or_gt_of_ne hne_idx with hlt | hgt
    · have hd := hP_disj_sat _ (List.mem_flatMap.mpr ⟨r₁.1 * N + c₁.1, List.mem_range.mpr h1,
        List.mem_map.mpr ⟨(r₂.1 * N + c₂.1) - (r₁.1 * N + c₁.1) - 1,
          List.mem_range.mpr (by change _ < N * N - _; wr_omega), rfl⟩⟩)
      have hidx : r₁.1 * N + c₁.1 + 1 + (r₂.1 * N + c₂.1 - (r₁.1 * N + c₁.1) - 1) = r₂.1 * N + c₂.1 := by wr_omega
      rw [hidx, sat_vDisjointAt (by rw [heVSPart ⟨_, h1⟩]; exact hfPart_sub _), heVSPart ⟨_, h1⟩, heVSPart ⟨_, h2⟩] at hd
      exact hd
    · have hd := hP_disj_sat _ (List.mem_flatMap.mpr ⟨r₂.1 * N + c₂.1, List.mem_range.mpr h2,
        List.mem_map.mpr ⟨(r₁.1 * N + c₁.1) - (r₂.1 * N + c₂.1) - 1,
          List.mem_range.mpr (by change _ < N * N - _; wr_omega), rfl⟩⟩)
      have hidx : r₂.1 * N + c₂.1 + 1 + (r₁.1 * N + c₁.1 - (r₂.1 * N + c₂.1) - 1) = r₁.1 * N + c₁.1 := by wr_omega
      rw [hidx, sat_vDisjointAt (by rw [heVSPart ⟨_, h2⟩]; exact hfPart_sub _), heVSPart ⟨_, h2⟩, heVSPart ⟨_, h1⟩] at hd
      exact hd.symm
  have hP_cov : ∀ v ∈ SD, ∃ r c, v ∈ Part r c := fun v hv => by
    rw [sat_allV] at hP_cov_sat
    have h1 := sat_impForm.mp (hP_cov_sat v (Finset.mem_range.mp (hSD_sub hv)))
      (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, heVSD]; exact hv)
    rw [sat_disj] at h1
    obtain ⟨_, hmem, hvP⟩ := h1
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hidx
    dsimp only [MSO2Formula.Sat] at hvP; rw [Function.update_self, heVSPart ⟨idx, hidx⟩] at hvP
    have hNpos : 0 < N := by dsimp [N]; wr_omega
    refine ⟨⟨idx / N, Nat.div_lt_of_lt_mul hidx⟩, ⟨idx % N, Nat.mod_lt idx hNpos⟩, ?_⟩
    dsimp only [Part]
    have heq : (idx / N) * N + idx % N = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx N
    simpa only [heq] using hvP
  have hP_adj : ∀ p₁ p₂ : Fin N × Fin N, CellGridAdj p₁ p₂ →
      ∃ u ∈ Part p₁.1 p₁.2, ∃ v ∈ Part p₂.1 p₂.2, (setTorso W.compassSociety.graph SZ).Adj u v := by
    have hhor : ∀ (r : Fin N) (c : ℕ) (hc : c + 1 < N),
        ∃ u ∈ Part r ⟨c, by wr_omega⟩, ∃ v ∈ Part r ⟨c + 1, hc⟩, (setTorso W.compassSociety.graph SZ).Adj u v := by
      intro r c hc
      rw [sat_conj'] at hP_horiz
      have h1 := hP_horiz _ (List.mem_flatMap.mpr ⟨r.1, List.mem_range.mpr r.2,
        List.mem_map.mpr ⟨c, List.mem_range.mpr (by wr_omega), rfl⟩⟩)
      have hi1 : r.1 * N + c < N * N := by have hr := r.2; dsimp [N] at *; wr_nlinarith
      have hi2 : r.1 * N + (c + 1) < N * N := by have hr := r.2; dsimp [N] at *; wr_nlinarith
      rw [Nat.add_assoc, Nat.add_assoc,
        sat_torsoJoinForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSPart ⟨_, hi1⟩]; exact hfPart_sub _)
        (by rw [heVSPart ⟨_, hi2⟩]; exact hfPart_sub _)
        (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_comp x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))] at h1
      rw [heVSZ, heVSPart ⟨_, hi1⟩, heVSPart ⟨_, hi2⟩] at h1
      exact h1
    have hver : ∀ (r : ℕ) (hr : r + 1 < N) (c : Fin N),
        ∃ u ∈ Part ⟨r, by wr_omega⟩ c, ∃ v ∈ Part ⟨r + 1, hr⟩ c, (setTorso W.compassSociety.graph SZ).Adj u v := by
      intro r hr c
      rw [sat_conj'] at hP_vert
      have h1 := hP_vert _ (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by wr_omega),
        List.mem_map.mpr ⟨c.1, List.mem_range.mpr c.2, rfl⟩⟩)
      have hi1 : r * N + c.1 < N * N := by have hc := c.2; dsimp [N] at *; wr_nlinarith
      have hi2 : (r + 1) * N + c.1 < N * N := by have hc := c.2; dsimp [N] at *; wr_nlinarith
      rw [Nat.add_assoc, Nat.add_assoc,
        sat_torsoJoinForm W (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (fun x => by rw [heVSComp]; exact hSComp_iff x) (by rw [heVSComp]; exact hSComp_sub)
        (by rw [heVSZ, heVSComp]; exact hZ_sub_Comp) (by rw [heVSPart ⟨_, hi1⟩]; exact hfPart_sub _)
        (by rw [heVSPart ⟨_, hi2⟩]; exact hfPart_sub _)
        (fun x hx => hSComp_lt_G x (by rwa [heVSComp] at hx))
        (fun x hx y' hy' => hAdj_comp x (by rwa [heVSComp] at hx) y' (by rwa [heVSComp] at hy'))] at h1
      rw [heVSZ, heVSPart ⟨_, hi1⟩, heVSPart ⟨_, hi2⟩] at h1
      exact h1
    intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hga
    dsimp only [CellGridAdj] at hga
    have hcases : (r₁.1 = r₂.1 ∧ c₁.1 + 1 = c₂.1) ∨ (r₁.1 = r₂.1 ∧ c₂.1 + 1 = c₁.1) ∨
        (c₁.1 = c₂.1 ∧ r₁.1 + 1 = r₂.1) ∨ (c₁.1 = c₂.1 ∧ r₂.1 + 1 = r₁.1) := by wr_omega
    rcases hcases with ⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩
    · have hr' : r₁ = r₂ := Fin.ext hr
      have hc' : c₂ = ⟨c₁.1 + 1, by wr_omega⟩ := Fin.ext hc.symm
      rw [← hr', hc']; exact hhor r₁ c₁.1 (by wr_omega)
    · have hr' : r₁ = r₂ := Fin.ext hr
      have hc' : c₁ = ⟨c₂.1 + 1, by wr_omega⟩ := Fin.ext hc.symm
      rw [hr', hc']
      obtain ⟨u, hu, v, hv, hadj_S⟩ := hhor r₂ c₂.1 (by wr_omega)
      exact ⟨v, hv, u, hu, hadj_S.symm⟩
    · have hc' : c₁ = c₂ := Fin.ext hc
      have hr' : r₂ = ⟨r₁.1 + 1, by wr_omega⟩ := Fin.ext hr.symm
      rw [← hc', hr']; exact hver r₁.1 (by wr_omega) c₁
    · have hc' : c₁ = c₂ := Fin.ext hc
      have hr' : r₁ = ⟨r₂.1 + 1, by wr_omega⟩ := Fin.ext hr.symm
      rw [hc', hr']
      obtain ⟨u, hu, v, hv, hadj_S⟩ := hver r₂.1 (by wr_omega) c₂
      exact ⟨v, hv, u, hu, hadj_S.symm⟩
  -- Unpack `hBlockDisj` to get `(bi, bj)`, `bFree`, and `stampDisj`!
  rw [sat_disj] at hBlockDisj
  obtain ⟨_, hmem_blk, hblk_sat⟩ := hBlockDisj
  obtain ⟨bi, _, hmem_blk'⟩ := List.mem_flatMap.mp hmem_blk
  obtain ⟨bj, _, rfl⟩ := List.mem_map.mp hmem_blk'
  have hbFree : (conj ((List.range (2 * q + 4)).flatMap fun i =>
      (List.range (2 * q + 4)).map fun j =>
        vDisjointAt vScr (vsPartBase + (q + 2 + bi.1 * (2 * q + 4) + i) * (8 * (q + 2)) +
          (q + 2 + bj.1 * (2 * q + 4) + j)) 7)).Sat C envInner := And.left hblk_sat
  have hBlock_Bfree : ∀ (i j : Fin (2 * q + 4)),
      Disjoint (Part ⟨q + 2 + bi.1 * (2 * q + 4) + i.1, by have := Nat.mul_le_mul_right (2 * q + 4) (by have := bi.2; wr_omega : bi.1 ≤ 2); have := i.2; dsimp [N]; wr_omega⟩
                     ⟨q + 2 + bj.1 * (2 * q + 4) + j.1, by have := Nat.mul_le_mul_right (2 * q + 4) (by have := bj.2; wr_omega : bj.1 ≤ 2); have := j.2; dsimp [N]; wr_omega⟩) SB := by
    intro i j
    rw [sat_conj'] at hbFree
    have hd := hbFree _ (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
      List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩⟩)
    have hbi2 : bi.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := bi.2; wr_omega)
    have hbj2 : bj.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := bj.2; wr_omega)
    have hidx : (q + 2 + bi.1 * (2 * q + 4) + i.1) * N + (q + 2 + bj.1 * (2 * q + 4) + j.1) < N * N := by
      have hi := i.2; have hj := j.2; dsimp [N] at *; wr_nlinarith
    rw [Nat.add_assoc, sat_vDisjointAt (by rw [heVSPart ⟨_, hidx⟩]; exact hfPart_sub _),
      heVSPart ⟨_, hidx⟩, heVSB] at hd
    exact hd
  let PG : PublicGridData W :=
    { Z := SZ
      hZ := hZ_linked
      h4 := h4_Z
      hZ_comp := hZ_comp
      ED := ED
      Marks := SMarks
      hMarks_def := hMarks_def
      hMarks_sub := hMarks_sub
      hΩ_sub_Marks := hΩ_sub_Marks
      hMarks_conn := hMarks_conn_sat
      D := SD
      hD_sub := hD_sub
      hD_ne := hD_ne
      hD_conn := hD_conn_sat
      hD_comp := hD_comp
      B := SB
      hB_def := hB_def
      hB_sub := hB_sub
      hB_ne := hB_ne_sat
      hB_sep := hB_sep
      hZD_conn := hSZD_conn
      Part := Part
      hP_sub := hP_sub
      hP_ne := hP_ne
      hP_disj := hP_disj
      hP_cov := hP_cov
      hP_conn := hP_conn
      hP_adj := hP_adj
      bi := bi
      bj := bj
      hBlock_Bfree := hBlock_Bfree }
  exact ⟨PG, rfl, rfl, rfl, fun _ _ => rfl, hblk_sat⟩

private lemma allValidSnapPatterns_bounds {M aPlusM η : ℕ} {pat : FolioApexSnapPattern}
    (hmem : pat ∈ allValidSnapPatterns M aPlusM η) :
    pat.tCard ≤ M ∧ pat.s ≤ η ∧ pat.outMask.length = pat.tCard ∧
      ∀ mask ∈ pat.outMask, ∀ idx ∈ mask, idx < aPlusM := by
  have hsub : ∀ {α : Type} (L : List α) (S : List α),
      S ∈ allValidSnapPatterns.subsets L → ∀ x ∈ S, x ∈ L := by
    intro α L; induction L with
    | nil =>
      intro S hS x hx
      simp [allValidSnapPatterns.subsets] at hS
      subst hS; simp at hx
    | cons a tl ih =>
      intro S hS x hx
      simp only [allValidSnapPatterns.subsets, List.mem_append, List.mem_map] at hS
      rcases hS with h1 | ⟨S', hS', rfl⟩
      · exact List.mem_cons_of_mem _ (ih S h1 x hx)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih S' hS' x hx')
  have hlen : ∀ {α : Type} (pool : List α) (k : ℕ) (L : List α),
      L ∈ allValidSnapPatterns.listsOfLen pool k → L.length = k ∧ ∀ x ∈ L, x ∈ pool := by
    intro α pool k; induction k with
    | zero =>
      intro L hL
      simp [allValidSnapPatterns.listsOfLen] at hL
      subst hL; exact ⟨rfl, fun _ h => by simp at h⟩
    | succ k ih =>
      intro L hL
      simp only [allValidSnapPatterns.listsOfLen, List.mem_flatMap, List.mem_map] at hL
      obtain ⟨tl, htl, a, ha, rfl⟩ := hL
      obtain ⟨hl, hm⟩ := ih tl htl
      exact ⟨by simp [hl], fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hm x hx'⟩
  unfold allValidSnapPatterns at hmem
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hmem
  obtain ⟨tCard, ht, s, hs, _, _, outMask, hout, _, _, _, rfl⟩ := hmem
  obtain ⟨hmlen, hmmem⟩ := hlen _ tCard outMask hout
  refine ⟨by dsimp only; wr_omega, by dsimp only; wr_omega, hmlen, fun mask hmask idx hidx => ?_⟩
  exact List.mem_range.mp (hsub _ mask (hmmem mask hmask) idx hidx)

set_option maxHeartbeats 2000000 in
private lemma folioApexSound_flpsz {F Q : Graph} (hF : F.IsValid) (hQ : Q.IsValid)
    {U_cur U_full X SA SComp SZ SD : Finset ℕ} (hU_full : U_full ⊆ Finset.range F.n)
    (hXU : X ⊆ U_cur) (hU_sub : U_cur ⊆ U_full)
    {p a d y z δ_star t kApex q lam η μ M_snap mA : ℕ} {C : ColoredGraph (a + 1)}
    (hδ_eq : δ_star = folioApexDeltaStar a d)
    (ht_eq : t = folioApexT p a)
    (hkApex_eq : kApex = (p * p + 1).choose 2)
    (hq_eq : q = folioApexQ p a d)
    (hlam_eq : lam = FlpszInstance.flpszLambda GraphMinor.GM22.hBound δ_star t)
    (hη_eq : η = FlpszInstance.flpszEta GraphMinor.GM22.hBound δ_star t)
    (hμ_eq : μ = FlpszInstance.flpszMu δ_star t)
    (hM_eq : M_snap = 3 * (δ_star + t))
    (hXa : X.card = a)
    (hn : C.n = Q.n) (hadj : C.adj = Q.adj)
    {xOf : Fin a → ℕ}
    (hcolX : ∀ i : Fin a, C.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {xOf i})
    (hxOf_mem : ∀ v, v ∈ X ↔ ∃ i : Fin a, xOf i = v)
    (hy_notU : y ∉ U_cur)
    (hU_Q : U_cur ⊆ Finset.range Q.n)
    (hQ_adj_U : ∀ u ∈ U_cur, ∀ v ∈ U_cur, Q.adj.Adj u v ↔ F.adj.Adj u v)
    (hQ_iso : ∀ u v, Q.adj.Adj u v → u ∈ insert y U_cur ∧ v ∈ insert y U_cur)
    (hQ_y_nbr : ∀ u ∈ U_cur, ∀ s ∈ U_full \ U_cur, F.adj.Adj u s → Q.adj.Adj u y)
    (hq1 : 1 ≤ q) (hlam2 : 2 ≤ lam) (hμ1 : 1 ≤ μ)
    (hz_not_yX : z ∉ insert y X) (hmA_le : mA ≤ kApex)
    {fAp : Fin mA → ℕ} (hfAp_lt : ∀ i, fAp i < C.n)
    (_hfAp_inj : Function.Injective fAp) (hfAp_not_yX : ∀ i, fAp i ∉ insert y X)
    (hSA_iff : ∀ v, v ∈ SA ↔ ∃ i : Fin mA, fAp i = v) (hSA_card : SA.card = mA)
    (hSComp_sub : SComp ⊆ Finset.range C.n)
    {fPart : Fin ((8 * (q + 2)) * (8 * (q + 2))) → Finset ℕ}
    {envInner : MSO2Formula.Env}
    (heV0 : envInner.vEnv 0 = z)
    (heVAp : ∀ i : Fin mA, envInner.vEnv (1 + i.1) = fAp i)
    (heVSComp : envInner.vsEnv 3 = SComp)
    (heVSZ : envInner.vsEnv 4 = SZ)
    (heVSD : envInner.vsEnv 6 = SD)
    (heVSPart : ∀ idx : Fin ((8 * (q + 2)) * (8 * (q + 2))),
      envInner.vsEnv (8 + (folioApexWallEdges (3 * (8 * (q + 2)) + 16)).length + idx.1) = fPart idx)
    (W : Wall (deleteVertsGraph Q (insert y X ∪ SA)) (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16))
    (hSComp_iff : ∀ x, x ∈ SComp ↔ x ∈ W.compassVerts)
    (hSComp_sub_U : ∀ x ∈ W.compassVerts, x ∈ U_cur \ (X ∪ SA))
    (hSComp_noY : ∀ x ∈ W.compassVerts, ¬ Q.adj.Adj y x)
    (hAdj_comp : ∀ x ∈ SComp, ∀ y' ∈ SComp, C.adj.Adj x y' ↔ W.compassGraph.adj.Adj x y')
    (hSComp_lt_G : ∀ x ∈ SComp, x < (deleteVertsGraph Q (insert y X ∪ SA)).n)
    (PG : PublicGridData W)
    (hPG_Z : PG.Z = SZ) (hPG_D : PG.D = SD)
    (hPG_Part : ∀ (r c : Fin (8 * (q + 2))), PG.Part r c = fPart ⟨r.1 * (8 * (q + 2)) + c.1, by have := r.2; have := c.2; wr_nlinarith⟩)
    (hblk_sat :
      let N := 8 * (q + 2)
      let h := 3 * N + 16
      let nv := (folioApexWallCoords h).length
      let ne := (folioApexWallEdges h).length
      let vSnapBase := 1 + kApex + nv
      let vScr := vSnapBase + M_snap + η
      let vsPartBase := 8 + ne
      let vsSnapPBase := vsPartBase + N * N
      let vsScr := vsSnapPBase + (M_snap + η)
      (blockStampBody a mA q lam η μ M_snap PG.bi PG.bj 1 vSnapBase vScr 3 4 6 7 vsPartBase vsSnapPBase vsScr ne).Sat C envInner) :
    z ∈ U_cur \ X ∧ z ≠ y ∧ folioOn F (U_full.erase z) X d = folioOn F U_full X d := by
  classical
  have hstampDisj := hblk_sat.2
  dsimp only at hstampDisj
  let N := 8 * (q + 2)
  let h := 3 * N + 16
  let nv := (folioApexWallCoords h).length
  let ne := (folioApexWallEdges h).length
  let vApBase := 1
  wr_set vWallBase := 1 + kApex
  wr_set vSnapBase := vWallBase + nv
  wr_set vScr := vSnapBase + M_snap + η
  wr_set maxSnapEdges := M_snap + η
  let vsComp := 3
  let vsZ := 4
  let vsD := 6
  wr_set vsPartBase := 8 + ne
  wr_set vsSnapPBase := vsPartBase + N * N
  wr_set vsScr := vsSnapPBase + maxSnapEdges
  let esSnapBase := ne
  have hh4 : 4 ≤ h := by dsimp [h, N]; wr_omega
  let G_clean : Graph := deleteVertsGraph Q (insert y X ∪ SA)
  have hGc : G_clean.IsValid := deleteVertsGraph_isValid hQ _
  have hGc_n : G_clean.n = Q.n := rfl
  have hSComp_clean : ∀ x ∈ SComp, x ∉ insert y X ∪ SA := fun x hx hm => by
    have h1 := hSComp_sub_U x ((hSComp_iff x).mp hx)
    obtain ⟨hxU, hxnot⟩ := Finset.mem_sdiff.mp h1
    rcases Finset.mem_union.mp hm with h1' | h2'
    · rcases Finset.mem_insert.mp h1' with rfl | hxX
      · exact hy_notU hxU
      · exact hxnot (Finset.mem_union_left _ hxX)
    · exact hxnot (Finset.mem_union_right _ h2')
  have hGc_adj_iff : ∀ u v, G_clean.adj.Adj u v ↔
      C.adj.Adj u v ∧ u ∉ insert y X ∪ SA ∧ v ∉ insert y X ∪ SA := by
    intro u v; rw [hadj]; constructor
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
  have hPG_Z' : envInner.vsEnv 4 = PG.Z := heVSZ.trans hPG_Z.symm
  have hPG_D' : envInner.vsEnv 6 = PG.D := heVSD.trans hPG_D.symm
  have hPG_P' : ∀ (r c : Fin N), envInner.vsEnv (vsPartBase + r.1 * N + c.1) = PG.Part r c := fun r c => by
    have hidx : r.1 * N + c.1 < N * N := by have hr := r.2; have hc := c.2; dsimp [N] at *; wr_nlinarith
    rw [Nat.add_assoc, heVSPart ⟨_, hidx⟩, hPG_Part r c]
  -- 5. Restrict apex set `SA` to `A_wall := SA ∩ (U_full \ X)` and build `DG`, `I`, `W_ws`!
  let A_wall : Finset ℕ := SA ∩ (U_full \ X)
  have hA_wall_sub : A_wall ⊆ U_full \ X := Finset.inter_subset_right
  have hA_wall_card : A_wall.card ≤ kApex :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) (by wr_omega)
  have hA_card : (X ∪ A_wall).card ≤ t := by
    have h1 := Finset.card_union_le X A_wall
    rw [ht_eq]; unfold folioApexT
    exact le_trans h1 (le_trans (Nat.add_le_add (by wr_omega) (hkApex_eq ▸ hA_wall_card)) (le_max_right 1 _))
  have hcomp_sub_Ufull : ∀ v ∈ W.compassVerts, v ∈ U_full \ (X ∪ A_wall) := fun v hv => by
    have hvU := hSComp_sub_U v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hvU
    refine Finset.mem_sdiff.mpr ⟨hU_sub hv1, fun hm => ?_⟩
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact hv2 (Finset.mem_union_left _ h1)
    · exact hv2 (Finset.mem_union_right _ (Finset.mem_inter.mp h2).1)
  have hcomp_adj_F : ∀ u ∈ W.compassVerts, ∀ v ∈ W.compassVerts,
      W.compassGraph.adj.Adj u v ↔ F.adj.Adj u v := fun u hu v hv => by
    have huU := (Finset.mem_sdiff.mp (hSComp_sub_U u hu)).1
    have hvU := (Finset.mem_sdiff.mp (hSComp_sub_U v hv)).1
    rw [← hAdj_comp u ((hSComp_iff u).mpr hu) v ((hSComp_iff v).mpr hv), hadj, hQ_adj_U u huU v hvU]
  have hcomp_sep_F : ∀ u ∈ W.compassVerts, ∀ v ∈ U_full \ (X ∪ A_wall),
      F.adj.Adj u v → v ∉ W.compassVerts → u ∈ W.perimeterVerts := by
    intro u hu v hv hFuv hvnC
    have huU := (Finset.mem_sdiff.mp (hSComp_sub_U u hu)).1
    obtain ⟨hvUf, hvNotXA⟩ := Finset.mem_sdiff.mp hv
    have hvU : v ∈ U_cur := by
      by_contra hvnU
      have hQ_uy := hQ_y_nbr u huU v (Finset.mem_sdiff.mpr ⟨hvUf, hvnU⟩) hFuv
      exact hSComp_noY u hu hQ_uy.symm
    have hv_clean : v ∉ insert y X ∪ SA := by
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hvX
        · exact hy_notU hvU
        · exact hvNotXA (Finset.mem_union_left _ hvX)
      · exact hvNotXA (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, Finset.mem_sdiff.mpr ⟨hvUf, fun hvX => hvNotXA (Finset.mem_union_left _ hvX)⟩⟩))
    have hu_clean := hSComp_clean u ((hSComp_iff u).mpr hu)
    have hGc_uv : G_clean.adj.Adj u v :=
      (hGc_adj_iff u v).mpr ⟨hadj.symm ▸ (hQ_adj_U u huU v hvU).mpr hFuv, hu_clean, hv_clean⟩
    by_contra hunP
    have hvnP : v ∉ W.perimeterVerts := fun h => hvnC (Or.inl h)
    have hu_ci := (wall_compassVerts_eq_union_compOf hGc hh4 W ▸ hu).resolve_left hunP
    have hv_lt : v < G_clean.n := (hGc.adj_lt hGc_uv).2
    have hstep : Wall.OffPerAdj G_clean W u v := ⟨hu_ci.1, hv_lt, hunP, hvnP, hGc_uv⟩
    have hv_in : v ∈ W.compassVerts := by
      rw [wall_compassVerts_eq_union_compOf hGc hh4 W]
      exact Or.inr ⟨hv_lt, hvnP, hu_ci.2.2.tail hstep⟩
    exact hvnC hv_in
  have hD_lt : ∀ v ∈ PG.D, v < F.n := fun v hv =>
    Finset.mem_range.mp (hU_full (Finset.mem_sdiff.mp (hcomp_sub_Ufull v (PG.hZ_comp v (PG.hD_sub.trans Finset.sdiff_subset hv)))).1)
  obtain ⟨DG⟩ := build_disk_planeGraph PG F.n hD_lt
  obtain ⟨I, hIA, hIt, hIδ, hIroots, hIlab, hIverts, hIadj, hIplane, hIG0_verts, hIflaps_disj, hIdiskExt⟩ :=
    buildFlpszInstance (δ_star := δ_star) hF hGc hU_full (hXU.trans hU_sub) hA_wall_sub hA_card W PG DG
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
  -- 6. Remap `stampDisj` from `SA` (`mA` apexes) to `A_wall` (`mA'` apexes) and invoke `sat_stampDisj_iff`!
  let keepFins : List (Fin mA) := (List.finRange mA).filter fun j => decide (fAp j ∈ U_full \ X)
  let mA' := keepFins.length
  have hmA'_le : mA' ≤ mA := by
    have := List.length_filter_le (fun j : Fin mA => decide (fAp j ∈ U_full \ X)) (List.finRange mA)
    simpa [mA', keepFins] using this
  have hkeep_pw : keepFins.Pairwise (fun i j : Fin mA => i.1 < j.1) := by
    have hpw : (List.finRange mA).Pairwise (fun i j : Fin mA => i.1 < j.1) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt
      simp [hlt]
    exact hpw.filter _
  have hkeep_mem : ∀ (j : Fin mA'), fAp (keepFins[j.1]'j.2) ∈ A_wall := fun j => by
    have hm := List.mem_filter.mp (List.getElem_mem j.2)
    exact Finset.mem_inter.mpr ⟨(hSA_iff _).mpr ⟨_, rfl⟩, of_decide_eq_true hm.2⟩
  have hkeep_surj : ∀ v ∈ A_wall, ∃ j : Fin mA', fAp (keepFins[j.1]'j.2) = v := fun v hv => by
    obtain ⟨hvSA, hvUX⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, rfl⟩ := (hSA_iff v).mp hvSA
    have hi_in : i ∈ keepFins := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hvUX⟩
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hi_in
    exact ⟨⟨j, hj⟩, by rw [hget]⟩
  -- Define `ap' : Fin (a + mA') → ℕ` and order-preserving injection `ι : ℕ → ℕ`!
  let ap' : Fin (a + mA') → ℕ := fun i =>
    if h : i.1 < a then xOf ⟨i.1, h⟩ else fAp (keepFins[i.1 - a]'(by have := i.2; wr_omega))
  let ι : ℕ → ℕ := fun idx =>
    if h1 : idx < a then idx
    else if h2 : idx < a + mA' then a + (keepFins[idx - a]'(by wr_omega)).1
    else idx
  have hι_lt_a : ∀ idx < a, ι idx = idx := fun idx h1 => by dsimp only [ι]; rw [dite_eq_left_of_eq_true (eq_true h1)]
  have hι_ge_a : ∀ idx, a ≤ idx → a ≤ ι idx := fun idx h1 => by
    dsimp only [ι]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))]; split_ifs <;> wr_omega
  have hι_mono : ∀ i j, i < j → j < a + mA' → ι i < ι j := by
    intro i j hij hj
    dsimp only [ι]
    by_cases hi : i < a
    · by_cases hj' : j < a
      · simp only [hi, hj', ↓reduceDIte]; exact hij
      · simp only [hi, hj', hj, ↓reduceDIte]; wr_omega
    · have hj' : ¬ j < a := by wr_omega
      simp only [hi, hj', show i < a + mA' by wr_omega, hj, ↓reduceDIte]
      have hpw := (List.pairwise_iff_getElem.mp hkeep_pw) (i - a) (j - a) (by wr_omega) (by wr_omega) (by wr_omega)
      wr_omega
  have hι_lt : ∀ i < a + mA', ι i < a + mA := by
    intro i hi
    dsimp only [ι]
    by_cases h1 : i < a
    · simp only [h1, ↓reduceDIte]; wr_omega
    · simp only [h1, hi, ↓reduceDIte]; have := (keepFins[i - a]'(by wr_omega)).2; wr_omega
  -- Construct `env'` with `vApBase + j ↦ ap' (a + j)` and identical everywhere else!
  let env' : MSO2Formula.Env :=
    { envInner with vEnv := fun v =>
        if h : vApBase ≤ v ∧ v < vApBase + mA' then fAp (keepFins[v - vApBase]'(by wr_omega))
        else envInner.vEnv v }
  have hI_snapBound : I.snapBound = M_snap := by
    unfold FlpszInstance.snapBound; rw [hIδ, hIt, hM_eq]
  -- Transfer `hstampDisj` from `envInner` (`a + mA`) to `env'` (`a + mA'`)!
  have hstampDisj' : (disj ((List.range (q / lam + 1 - μ)).map fun idx =>
      let s := idx + 1
      let t0 := lam * s - 1
      let upCell := wsCellVs vsPartBase q PG.bi PG.bj (q - 1 - t0) (q - 1 - t0)
      .and (.vMem 0 upCell)
        (conj ((List.range (μ - 1)).map fun j =>
          let ℓ₁ := lam * (s + j) - 1
          let ℓ₂ := lam * (s + j + 1) - 1
          conj ((allValidSnapPatterns I.snapBound (a + mA') η).map fun pat =>
            iffForm
              (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ₁ pat)
              (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ₂ pat)))))).Sat C env' := by
    rw [sat_disj] at hstampDisj ⊢
    obtain ⟨_, hmem_idx, hidx_sat⟩ := hstampDisj
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hmem_idx
    refine ⟨_, List.mem_map.mpr ⟨idx, hidx, rfl⟩, ?_, ?_⟩
    · have hz0 : env'.vEnv 0 = envInner.vEnv 0 := by
        dsimp only [env']; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))]
      change env'.vEnv 0 ∈ env'.vsEnv _
      rw [hz0]; exact hidx_sat.1
    · rw [sat_conj']; intro φ hφ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hφ
      rw [sat_conj']; intro ψ hψ
      obtain ⟨pat, hpat_mem, rfl⟩ := List.mem_map.mp hψ
      rw [sat_iffForm]
      have hpat_bnds := allValidSnapPatterns_bounds hpat_mem
      have hpat_remap : remapPat ι pat ∈ allValidSnapPatterns M_snap (a + mA) η :=
        remapPat_mem_allValidSnapPatterns hι_mono hι_lt (hI_snapBound ▸ hpat_mem)
      have hidx2 := hidx_sat.2; rw [sat_conj'] at hidx2
      have h1_sat := hidx2 _ (List.mem_map.mpr ⟨j, hj, rfl⟩); rw [sat_conj'] at h1_sat
      have h2_sat := sat_iffForm.mp (h1_sat _ (List.mem_map.mpr ⟨remapPat ι pat, hpat_remap, rfl⟩))
      have hrem : ∀ ℓ',
          (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
            vsPartBase vsSnapPBase vsScr esSnapBase ℓ' (remapPat ι pat)).Sat C envInner ↔
          (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
            vsPartBase vsSnapPBase vsScr esSnapBase ℓ' pat).Sat C env' := fun ℓ' =>
        sat_snapRealizableForm_remapPat hι_lt_a hι_ge_a
          (fun idx' hge' u hu hidx_in => by
            have hmask_lt : idx' < a + mA' := by
              have hmlen : u < pat.outMask.length := hpat_bnds.2.2.1.symm ▸ hu
              have hmin : pat.outMask.getD u [] ∈ pat.outMask := by
                rw [List.getD_eq_getElem _ _ hmlen]; exact List.getElem_mem hmlen
              exact hpat_bnds.2.2.2 _ hmin idx' hidx_in
            have hι_eq : ι idx' = a + (keepFins[idx' - a]'(by wr_omega)).1 := by
              dsimp only [ι]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)), dite_eq_left_of_eq_true (eq_true hmask_lt)]
            rw [hι_eq, show a + (keepFins[idx' - a]'(by wr_omega)).1 - a = (keepFins[idx' - a]'(by wr_omega)).1 by wr_omega,
              heVAp (keepFins[idx' - a]'(by wr_omega))]
            dsimp only [env']; rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
            have hsub_eq : vApBase + (idx' - a) - vApBase = idx' - a := Nat.add_sub_cancel_left vApBase (idx' - a)
            simp only [hsub_eq])
          (fun idx' hge' u hu hidx_in => by
            have hmask_lt : idx' < a + mA' := by
              have hmlen : u < pat.outMask.length := hpat_bnds.2.2.1.symm ▸ hu
              have hmin : pat.outMask.getD u [] ∈ pat.outMask := by
                rw [List.getD_eq_getElem _ _ hmlen]; exact List.getElem_mem hmlen
              exact hpat_bnds.2.2.2 _ hmin idx' hidx_in
            have := hι_lt idx' hmask_lt; wr_omega)
          (fun v hv => by dsimp only [env']; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))])
          rfl rfl (by have := hpat_bnds.1; have := hpat_bnds.2.1; wr_omega)
      exact ((hrem _).symm.trans h2_sat).trans (hrem _)
  -- Verify every hypothesis of `sat_stampDisj_iff` on `(I, W_ws, env', ap')`!
  have hap'_mem : ∀ i : Fin (a + mA'), ap' i ∈ I.A := fun i => by
    rw [hIA]; dsimp only [ap']; split_ifs with h1
    · exact Finset.mem_union_left _ ((hxOf_mem _).mpr ⟨⟨i.1, h1⟩, rfl⟩)
    · exact Finset.mem_union_right _ (hkeep_mem ⟨i.1 - a, by have := i.2; wr_omega⟩)
  have hap'_surj : ∀ x ∈ I.A, ∃ i : Fin (a + mA'), ap' i = x := fun x hx => by
    rw [hIA] at hx
    rcases Finset.mem_union.mp hx with hxX | hxA
    · obtain ⟨i, rfl⟩ := (hxOf_mem x).mp hxX
      exact ⟨⟨i.1, by wr_omega⟩, by dsimp only [ap']; simp [i.2]⟩
    · obtain ⟨j, rfl⟩ := hkeep_surj x hxA
      refine ⟨⟨a + j.1, by wr_omega⟩, ?_⟩
      dsimp only [ap']; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))]
      congr 1; exact Fin.ext (by simp)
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
      C.adj.Adj x y' ↔ (I.starG W_ws ℓ').adj.Adj x y' := fun ℓ' hℓ x hx y' hy' => by
    have hxC : x ∈ W.compassVerts := hDiskExt_sub_comp ℓ' x hx
    have hyC : y' ∈ W.compassVerts := hDiskExt_sub_comp ℓ' y' hy'
    have hxU : x ∈ U_cur := (Finset.mem_sdiff.mp (hSComp_sub_U x hxC)).1
    have hyU : y' ∈ U_cur := (Finset.mem_sdiff.mp (hSComp_sub_U y' hyC)).1
    have hxA : x ∉ I.A := fun h => Finset.disjoint_left.mp (hA_disj ℓ' hℓ) h hx
    have hyA : y' ∉ I.A := fun h => Finset.disjoint_left.mp (hA_disj ℓ' hℓ) h hy'
    rw [hadj, hQ_adj_U x hxU y' hyU]
    simp only [FlpszInstance.starG, FinSimpleGraph.induce, hIadj]
    exact ⟨fun hFxy => ⟨⟨hFxy, hU_sub hxU, hU_sub hyU⟩, hx, hy'⟩, fun h => h.1.1⟩
  have hAdj_ap : ∀ ℓ' < q, ∀ (i : Fin (a + mA')) (x : ℕ), x ∈ I.diskExtVerts W_ws ℓ' →
      (C.adj.Adj x (ap' i) ↔ I.G.graph.adj.Adj (ap' i) x) := fun ℓ' _ i x hx => by
    have hxC := hDiskExt_sub_comp ℓ' x hx
    have hxU := (Finset.mem_sdiff.mp (hSComp_sub_U x hxC)).1
    have hap_Uf : ap' i ∈ U_full := by
      have hm := hap'_mem i; rw [hIA] at hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hU_sub (hXU h1)
      · exact (Finset.mem_sdiff.mp (hA_wall_sub h2)).1
    have hI_iff : I.G.graph.adj.Adj (ap' i) x ↔ F.adj.Adj (ap' i) x := by
      rw [hIadj]; exact ⟨fun h => h.1, fun h => ⟨h, hap_Uf, hU_sub hxU⟩⟩
    rw [hI_iff, hadj]
    by_cases hapU : ap' i ∈ U_cur
    · rw [hQ_adj_U x hxU (ap' i) hapU]; exact ⟨fun h => h.symm, fun h => h.symm⟩
    · -- `ap' i ∈ U_full \ U_cur`: then `ap' i` is isolated in `Q` AND cannot be adj to `x` in `F` (else `Q.adj x y`!)
      have hnoQ : ¬ Q.adj.Adj x (ap' i) := fun h => by
        have h2 := (hQ_iso x (ap' i) h).2
        rcases Finset.mem_insert.mp h2 with heq | hm
        · have hmA := hap'_mem i; rw [hIA] at hmA
          rcases Finset.mem_union.mp hmA with h1 | h2'
          · exact hy_notU (heq ▸ hXU h1)
          · have : y ∈ SA := heq ▸ (Finset.mem_inter.mp h2').1
            obtain ⟨k, hk⟩ := (hSA_iff y).mp this
            exact hfAp_not_yX k (hk ▸ Finset.mem_insert_self y X)
        · exact hapU hm
      have hnoF : ¬ F.adj.Adj (ap' i) x := fun h =>
        hSComp_noY x hxC (hQ_y_nbr x hxU (ap' i) (Finset.mem_sdiff.mpr ⟨hap_Uf, hapU⟩) h.symm).symm
      exact iff_of_false hnoQ hnoF
  have hAp'_lt : ∀ i : Fin (a + mA'), ap' i < C.n := fun i => by
    dsimp only [ap']; split_ifs with h1
    · exact hn ▸ Finset.mem_range.mp (hU_Q (hXU ((hxOf_mem _).mpr ⟨⟨i.1, h1⟩, rfl⟩)))
    · exact hfAp_lt _
  obtain ⟨s, hstamp, hlt_rc, hz_cell⟩ := (sat_stampDisj_iff (I := I) (W_ws := W_ws) (PG := PG)
    (vApBase := vApBase) (vSnapBase := vSnapBase) (vScr := vScr)
    (vsComp := 3) (vsZ := 4) (vsD := 6)
    (vsPartBase := vsPartBase) (vsSnapPBase := vsSnapPBase) (vsScr := vsScr)
    (esSnapBase := esSnapBase) (env := env')
    (ap := ap') hap'_mem hap'_surj hlam2 hμ1 hW_sub_D'
    (hIG0_verts.symm ▸ Finset.subset_union_left) hFresh_disj_D hroots_disj hA_disj
    (by dsimp only [vSnapBase, vWallBase, vApBase]; wr_omega)
    (by rw [hI_snapBound])
    le_rfl
    (by rw [hI_snapBound])
    ⟨by dsimp only [vsPartBase]; wr_omega, by dsimp only [vsPartBase]; wr_omega, by dsimp only [vsPartBase]; wr_omega⟩
    (fun x => by change x ∈ envInner.vsEnv 3 ↔ _; rw [heVSComp]; exact hSComp_iff x)
    (by change envInner.vsEnv 3 ⊆ _; rw [heVSComp]; exact hSComp_sub)
    hPG_Z'
    hPG_D'
    (fun x hx => by change x ∈ envInner.vsEnv 3 at hx; rw [heVSComp] at hx; exact hSComp_lt_G x hx)
    (fun x hx y' hy' => by
      change x ∈ envInner.vsEnv 3 at hx; change y' ∈ envInner.vsEnv 3 at hy'
      rw [heVSComp] at hx hy'; exact hAdj_comp x hx y' hy')
    hAdj_I
    (fun ℓ' _ x hx => hSComp_sub ((hSComp_iff x).mpr (hDiskExt_sub_comp ℓ' x hx)))
    hPG_P'
    hW_cell'
    (hIdiskExt W_ws hW_sub_D')
    (fun i => by dsimp only [ap']; simp [i.2, hcolX i])
    (fun j => by
      have hj := j.2
      dsimp only [env', ap', vApBase]
      rw [dite_eq_left_of_eq_true (eq_true (by wr_omega)), dite_eq_right_of_eq_false (eq_false (by wr_omega))]
      have h1 : 1 + j.1 - 1 = j.1 := Nat.add_sub_cancel_left 1 j.1
      have h2 : a + j.1 - a = j.1 := Nat.add_sub_cancel_left a j.1
      simp only [h1, h2])
    hAdj_ap hAp'_lt).mp hstampDisj'
  -- Rewrite `env'.vEnv 0 = z` and apply `folioOn_erase_of_redundantStamp`!
  have hz_eq0 : env'.vEnv 0 = z := by
    dsimp only [env', vApBase]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))]; exact heV0
  rw [hz_eq0] at hz_cell
  have hz_W : z ∈ W_ws.verts := W_ws.cell_sub_verts _ _ hz_cell
  have hz_comp : z ∈ W.compassVerts := PG.hZ_comp z (PG.hD_sub.trans Finset.sdiff_subset (hW_sub_D' hz_W))
  have hz_UX : z ∈ U_cur \ X := by
    have h1 := hSComp_sub_U z hz_comp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ h)⟩
  have hlam_eta : 2 * η + 3 ≤ lam := by rw [hlam_eq, hη_eq]; exact le_max_right _ _
  have hs_le : s ≤ q / lam := by have := hstamp.2.1; wr_omega
  have h1s : lam * s ≤ q := le_trans (Nat.mul_le_mul_left lam hs_le) (Nat.mul_div_le q lam)
  have h2s : 1 ≤ lam * s := Nat.mul_pos (by wr_omega) hstamp.1
  have ht0_lt : lam * s - 1 < q := by wr_omega
  have hfr_rc : Workspace.inFrame q (lam * s - 1) ⟨q - 1 - (lam * s - 1), hlt_rc⟩ ⟨q - 1 - (lam * s - 1), hlt_rc⟩ :=
    ⟨ht0_lt, Or.inl ⟨rfl, le_rfl, by dsimp only; wr_omega⟩⟩
  have hside_rc : Workspace.frameSide q (lam * s - 1) ⟨q - 1 - (lam * s - 1), hlt_rc⟩ ⟨q - 1 - (lam * s - 1), hlt_rc⟩ = .up := by
    simp [Workspace.frameSide]
  have hW_sub_UfX : W_ws.verts ⊆ U_full \ X := fun v hv => by
    have h1 := hcomp_sub_Ufull v (PG.hZ_comp v (PG.hD_sub.trans Finset.sdiff_subset (hW_sub_D' hv)))
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ h)⟩
  have hfol := folioOn_erase_of_redundantStamp hF hU_full (hXU.trans hU_sub) I W_ws
    (by rw [hq_eq, hIδ, hIt, hδ_eq, ht_eq]; rfl)
    (by rw [hlam_eq, hIδ, hIt]) (by rw [hη_eq, hIδ, hIt]) (by rw [hμ_eq, hIδ, hIt])
    (by rw [hIt, ht_eq]; exact one_le_folioApexT p a)
    (by rw [hIδ, hδ_eq]; exact one_le_folioApexDeltaStar a d)
    (by rw [hIδ, hδ_eq, hXa]; exact le_folioApexDeltaStar a d)
    (by rw [hIδ, hδ_eq, hXa]; exact Nat.le_add_right _ _)
    hIroots hIlab hIverts hIadj DG.hFresh_ge hW_sub_UfX hIflaps_disj hstamp hfr_rc hside_rc hz_cell
  exact ⟨hz_UX, fun heq => hz_not_yX (heq ▸ Finset.mem_insert_self y X), hfol⟩

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 4000000 in
private theorem irrelevantSiteFormulaOf_sound {F Q : Graph} (hF : F.IsValid) (hQ : Q.IsValid)
    {U_cur U_full X : Finset ℕ} (hU_full : U_full ⊆ Finset.range F.n)
    (hXU : X ⊆ U_cur) (hU_sub : U_cur ⊆ U_full)
    {p a d y z δ_star t kApex q lam η μ M_snap : ℕ} {C : ColoredGraph (a + 1)}
    (hδ_eq : δ_star = folioApexDeltaStar a d)
    (ht_eq : t = folioApexT p a)
    (hkApex_eq : kApex = (p * p + 1).choose 2)
    (hq_eq : q = folioApexQ p a d)
    (hlam_eq : lam = FlpszInstance.flpszLambda GraphMinor.GM22.hBound δ_star t)
    (hη_eq : η = FlpszInstance.flpszEta GraphMinor.GM22.hBound δ_star t)
    (hμ_eq : μ = FlpszInstance.flpszMu δ_star t)
    (hM_eq : M_snap = 3 * (δ_star + t))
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
    (hsat : (irrelevantSiteFormulaOf a kApex q lam η μ M_snap).HoldsOne C z) :
    z ∈ U_cur \ X ∧ z ≠ y ∧ folioOn F (U_full.erase z) X d = folioOn F U_full X d := by
  classical
  -- Unpack `HoldsOne` first, zeta-reduce `irrelevantSiteFormulaOf`, then `set` all large expressions!
  unfold MSO2Formula.HoldsOne irrelevantSiteFormulaOf at hsat
  dsimp only at hsat
  let N := 8 * (q + 2)
  let h := 3 * N + 16
  let nv := (folioApexWallCoords h).length
  let ne := (folioApexWallEdges h).length
  let vApBase := 1
  wr_set vWallBase := 1 + kApex
  wr_set vSnapBase := vWallBase + nv
  wr_set vScr := vSnapBase + M_snap + η
  wr_set maxSnapEdges := M_snap + η
  let vsA := 0
  let vsPer := 1
  let vsCompInt := 2
  let vsComp := 3
  let vsZ := 4
  let vsMarks := 5
  let vsD := 6
  let vsB := 7
  let vsWallPBase := 8
  wr_set vsPartBase := 8 + ne
  wr_set vsSnapPBase := vsPartBase + N * N
  wr_set vsScr := vsSnapPBase + maxSnapEdges
  let esWallBase := 0
  let esSnapBase := ne
  have hq1 : 1 ≤ q := hq_eq ▸ one_le_flpszQ_d4 p a d
  have hlam2 : 2 ≤ lam := by rw [hlam_eq, hδ_eq, ht_eq]; exact two_le_flpszLambda_d4 p a d
  have hμ1 : 1 ≤ μ := by rw [hμ_eq, hδ_eq, ht_eq]; exact one_le_flpszMu_d4 p a d
  have hh4 : 4 ≤ h := by dsimp [h, N]; wr_omega
  -- Helper: avoiding all `a + 1` colors means `∉ insert y X`.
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
  obtain ⟨hz_av, hdisj⟩ := hsat
  rw [sat_vAvoidsColors] at hz_av
  have hz_not_yX : z ∉ insert y X := (havoid_iff z).mp hz_av
  rw [sat_disj] at hdisj
  obtain ⟨_, hmem_mA, hmA_sat⟩ := hdisj
  obtain ⟨mA, hmA_range, rfl⟩ := List.mem_map.mp hmem_mA
  clear hmem_mA
  rw [List.mem_range] at hmA_range
  have hmA_le : mA ≤ kApex := by wr_omega
  -- Unpack `exVRange vApBase mA (.existsVS vsA ...)`
  rw [sat_exVRange] at hmA_sat
  obtain ⟨fAp, hfAp_lt, SA, hSA_sub, hapDistinct, hapClean, hvsADef, hwall_sat⟩ := hmA_sat
  -- Unpack wall & public-grid existential quantifiers
  rw [sat_exVRange] at hwall_sat
  obtain ⟨fWall, hfWall_lt, SPer, hSPer_sub, SCompInt, hSCompInt_sub, SComp, hSComp_sub,
    SZ, hSZ_sub, SMarks, hSMarks_sub, SD, hSD_sub, SB, hSB_sub, hwp_sat⟩ := hwall_sat
  rw [sat_exVSRange'] at hwp_sat
  obtain ⟨fWallP, hfWallP_sub, hwe_sat⟩ := hwp_sat
  rw [sat_exESRange] at hwe_sat
  obtain ⟨fWallE, hfWallE_sub, hpart_sat⟩ := hwe_sat
  rw [sat_exVSRange'] at hpart_sat
  obtain ⟨fPart, hfPart_sub, hbody⟩ := hpart_sat
  -- Name the inner environment via top-level `folioApexEnvInner` so the kernel never zeta-expands
  -- it!
  let envInner : MSO2Formula.Env :=
    folioApexEnvInner z mA kApex nv ne N fAp fWall SA SPer SCompInt SComp SZ SMarks SD SB fWallP fWallE fPart
  have hbody' := sat_eq_env hbody (e₂ := envInner)
    (env_eq_of_fields rfl rfl (by
      funext v; dsimp only [envInner, folioApexEnvInner]
      exact dite_congr rfl (fun _ => rfl) fun _ =>
        dite_congr rfl (fun _ => rfl) fun _ => vsEnv_eq_chain v) rfl)
  clear hbody
  -- Helper evaluation equations for `envInner`
  have heV0 : envInner.vEnv 0 = z := folioApexEnvInner_v0
  have heVAp : ∀ i : Fin mA, envInner.vEnv (1 + i.1) = fAp i := folioApexEnvInner_vAp hmA_le
  have heVWall : ∀ i : Fin nv, envInner.vEnv (vWallBase + i.1) = fWall i := folioApexEnvInner_vWall
  have heVSA : envInner.vsEnv 0 = SA := folioApexEnvInner_vs0
  have heVSPer : envInner.vsEnv 1 = SPer := folioApexEnvInner_vs1
  have heVSCI : envInner.vsEnv 2 = SCompInt := folioApexEnvInner_vs2
  have heVSComp : envInner.vsEnv 3 = SComp := folioApexEnvInner_vs3
  have heVSZ : envInner.vsEnv 4 = SZ := folioApexEnvInner_vs4
  have heVSMarks : envInner.vsEnv 5 = SMarks := folioApexEnvInner_vs5
  have heVSD : envInner.vsEnv 6 = SD := folioApexEnvInner_vs6
  have heVSB : envInner.vsEnv 7 = SB := folioApexEnvInner_vs7
  have heVSWallP : ∀ k : Fin ne, envInner.vsEnv (8 + k.1) = fWallP k := folioApexEnvInner_vsWallP
  have heVSPart : ∀ idx : Fin (N * N), envInner.vsEnv (vsPartBase + idx.1) = fPart idx := folioApexEnvInner_vsPart
  have heESWallE : ∀ k : Fin ne, envInner.esEnv (0 + k.1) = fWallE k := folioApexEnvInner_esWall
  -- 1. Extract apex set `SA` properties!
  have hfAp_inj : Function.Injective fAp := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rw [sat_conj'] at hapDistinct
      have hd := hapDistinct _ (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
        List.mem_map.mpr ⟨j.1 - i.1 - 1, List.mem_range.mpr (by wr_omega), rfl⟩⟩)
      dsimp only [MSO2Formula.Sat] at hd
      have h1 : (if h : vApBase ≤ vApBase + i.1 ∧ vApBase + i.1 < vApBase + mA then fAp ⟨vApBase + i.1 - vApBase, by wr_omega⟩ else z) = fAp i := by
        rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]; exact congrArg fAp (Fin.ext (by dsimp [vApBase]; wr_omega))
      have h2 : (if h : vApBase ≤ vApBase + (i.1 + 1 + (j.1 - i.1 - 1)) ∧ vApBase + (i.1 + 1 + (j.1 - i.1 - 1)) < vApBase + mA
          then fAp ⟨vApBase + (i.1 + 1 + (j.1 - i.1 - 1)) - vApBase, by wr_omega⟩ else z) = fAp j := by
        rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]; exact congrArg fAp (Fin.ext (by dsimp [vApBase]; wr_omega))
      exact hd (h1.trans (hij.trans h2.symm))
    · rw [sat_conj'] at hapDistinct
      have hd := hapDistinct _ (List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2,
        List.mem_map.mpr ⟨i.1 - j.1 - 1, List.mem_range.mpr (by wr_omega), rfl⟩⟩)
      dsimp only [MSO2Formula.Sat] at hd
      have h1 : (if h : vApBase ≤ vApBase + j.1 ∧ vApBase + j.1 < vApBase + mA then fAp ⟨vApBase + j.1 - vApBase, by wr_omega⟩ else z) = fAp j := by
        rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]; exact congrArg fAp (Fin.ext (by dsimp [vApBase]; wr_omega))
      have h2 : (if h : vApBase ≤ vApBase + (j.1 + 1 + (i.1 - j.1 - 1)) ∧ vApBase + (j.1 + 1 + (i.1 - j.1 - 1)) < vApBase + mA
          then fAp ⟨vApBase + (j.1 + 1 + (i.1 - j.1 - 1)) - vApBase, by wr_omega⟩ else z) = fAp i := by
        rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]; exact congrArg fAp (Fin.ext (by dsimp [vApBase]; wr_omega))
      exact hd (h1.trans (hij.symm.trans h2.symm))
  have hfAp_not_yX : ∀ i : Fin mA, fAp i ∉ insert y X := fun i => by
    rw [sat_conj'] at hapClean
    have hc := hapClean _ (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩)
    rw [sat_vAvoidsColors] at hc
    have h1 : (if h : vApBase ≤ vApBase + i.1 ∧ vApBase + i.1 < vApBase + mA then fAp ⟨vApBase + i.1 - vApBase, by wr_omega⟩ else z) = fAp i := by
      rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]; exact congrArg fAp (Fin.ext (by dsimp [vApBase]; wr_omega))
    exact (havoid_iff (fAp i)).mp (fun c => h1 ▸ hc c)
  have hSA_iff : ∀ v, v ∈ SA ↔ ∃ i : Fin mA, fAp i = v := by
    intro v
    rw [sat_allV] at hvsADef
    constructor
    · intro hv
      have h1 := sat_iffForm.mp (hvsADef v (Finset.mem_range.mp (hSA_sub hv)))
      have h2 := h1.mp (by dsimp only [MSO2Formula.Sat]; rw [Function.update_self, Function.update_self]; exact hv)
      rw [sat_disj] at h2
      obtain ⟨_, hmem, heq⟩ := h2
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
      rw [List.mem_range] at hi
      dsimp only [MSO2Formula.Sat] at heq
      rw [Function.update_self, Function.update_of_ne (by dsimp [vApBase, vScr, vSnapBase, vWallBase]; wr_omega : vApBase + i ≠ vScr)] at heq
      have h3 : (if h : vApBase ≤ vApBase + i ∧ vApBase + i < vApBase + mA then fAp ⟨vApBase + i - vApBase, by wr_omega⟩ else z) = fAp ⟨i, hi⟩ := by
        rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]; exact congrArg fAp (Fin.ext (by dsimp [vApBase]; wr_omega))
      exact ⟨⟨i, hi⟩, h3.symm.trans heq.symm⟩
    · rintro ⟨i, rfl⟩
      have h1 := sat_iffForm.mp (hvsADef (fAp i) (hfAp_lt i))
      have h2 : (disj ((List.range mA).map fun j => .vEq vScr (vApBase + j))).Sat C
          { vEnv := Function.update (fun v => if h : vApBase ≤ v ∧ v < vApBase + mA then fAp ⟨v - vApBase, by wr_omega⟩ else z) vScr (fAp i)
            eEnv := fun _ => s(0, 0), vsEnv := Function.update (fun _ => ∅) vsA SA, esEnv := fun _ => ∅ } := by
        rw [sat_disj]
        refine ⟨_, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩, ?_⟩
        dsimp only [MSO2Formula.Sat]
        rw [Function.update_self, Function.update_of_ne (by dsimp [vApBase, vScr, vSnapBase, vWallBase]; wr_omega : vApBase + i.1 ≠ vScr)]
        rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
        exact congrArg fAp (Fin.ext (by dsimp [vApBase]; wr_omega))
      have h3 := h1.mpr h2
      dsimp only [MSO2Formula.Sat] at h3
      rw [Function.update_self, Function.update_self] at h3
      exact h3
  have hSA_card : SA.card = mA := by
    have hEq : SA = Finset.univ.image fAp := by ext v; simp [hSA_iff]
    rw [hEq, Finset.card_image_of_injective _ hfAp_inj, Finset.card_univ, Fintype.card_fin]
  -- Unpack the 12 conjuncts of `hbody`!
  obtain ⟨hWallDist, hWallClean, hWallPaths, hWallPDisj, hPerDef, hCompIntDef, hCompDef,
    hLinkedZ, hMarksDef, hDDef, hBDef, hPartCells, hBlockDisj⟩ := hbody'
  obtain ⟨W, hW_flat, hW_corner, hSPer_iff, hSComp_iff, hSComp_sub_U, hSComp_noY, hAdj_comp, hSComp_lt_G⟩ :=
    folioApexSound_extractWall hQ rfl rfl rfl rfl rfl rfl rfl hn hadj hcolY hQ_iso hq1 havoid_iff hfWall_lt
      hSPer_sub hSCompInt_sub hSComp_sub hfWallP_sub hfWallE_sub heVWall heVSA heVSPer heVSCI heVSComp
      heVSWallP heESWallE hWallDist hWallClean hWallPaths hWallPDisj hPerDef hCompIntDef hCompDef
  obtain ⟨PG, hPG_Z, hPG_D, hPG_B, hPG_Part, hstampDisj⟩ :=
    folioApexSound_extractPublicGrid hQ hq1 rfl rfl rfl rfl rfl rfl hSComp_sub hSZ_sub hSMarks_sub hSD_sub
      hSB_sub hfPart_sub heVSPer heVSComp heVSZ heVSMarks heVSD heVSB heVSPart W hW_flat hW_corner
      hSPer_iff hSComp_iff hAdj_comp hSComp_lt_G hLinkedZ hMarksDef hDDef hBDef hPartCells hBlockDisj
  exact folioApexSound_flpsz hF hQ hU_full hXU hU_sub hδ_eq ht_eq hkApex_eq hq_eq hlam_eq hη_eq hμ_eq hM_eq
    hXa hn hadj hcolX hxOf_mem hy_notU hU_Q hQ_adj_U hQ_iso hQ_y_nbr hq1 hlam2 hμ1 hz_not_yX hmA_le
    hfAp_lt hfAp_inj hfAp_not_yX hSA_iff hSA_card hSComp_sub heV0 heVAp heVSComp heVSZ heVSD heVSPart
    W hSComp_iff hSComp_sub_U hSComp_noY hAdj_comp hSComp_lt_G PG hPG_Z hPG_D hPG_Part hstampDisj

public theorem irrelevantSiteFormula_sound {F Q : Graph} (hF : F.IsValid) (hQ : Q.IsValid)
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
    (hsat : (irrelevantSiteFormula p a d).HoldsOne C z) :
    z ∈ U_cur \ X ∧ z ≠ y ∧ folioOn F (U_full.erase z) X d = folioOn F U_full X d :=
  irrelevantSiteFormulaOf_sound hF hQ hU_full hXU hU_sub rfl rfl rfl rfl rfl rfl rfl rfl
    hXa hn hadj hcolX hxOf_mem hcolY hy_notU hU_Q hQ_adj_U hQ_iso hQ_y_nbr hsat


end FolioApexMso

end MinorDecomp
