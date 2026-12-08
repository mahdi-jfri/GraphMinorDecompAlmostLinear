module

public import MinorDecomp.Dyn.WramRefineGraftBridge3b

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3a Pure Semantic Bridge (Part 3): Target Leaves & Grouping (`WramRefineGraftBridge3c`)

Proves `refGraftDeepestTopModel_spec`, `refGraftDeepestTopModel_congr`, `refGraftLeafOf`, and
`refGraft_phase3a_spec` (validating `RefGraftFindOneLeafValid` on the copied local arrays
`(locRight, locBL, locBag)` with stride `B` and sentinel `localCap`, and packaging
`refGraftFindLeavesLoopModel` + `refGraftGroupByLeafModel` into `RefGraftPhase3aOut`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 3: Leaf Selection & Grouping (`refGraftFindLeavesLoopModel` + `refGraftGroupByLeafModel`) -/

section RefGraftLeavesGroupBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `refGraftDeepestTopModel` depends only on the `k`-element prefix of `ifaceRow` and returns a
node `rStar < ms` maximizing `D_s.tree.depth` over `{D_s.topNode v | v ∈ ifaceRow[0..k)}` (or
`D_s.tree.root` when `k = 0`). -/
lemma refGraftDeepestTopModel_spec {ms : ℕ} {H : SimpleGraph ℕ} {X : Finset ℕ}
    {D_s : RootedTD (Fin ms)} {ifaceRow mapV depS : List ℕ}
    (hDs : D_s.IsRootedTD H X)
    (hdep : ∀ r : Fin ms, depS.getD r.1 0 = D_s.tree.depth r)
    (hmap : ∀ v (hv : v ∈ X), mapV.getD v 0 = (D_s.topNode hDs hv).1 + 1)
    {k : ℕ} (hsubX : ∀ j < k, ifaceRow.getD j 0 ∈ X) :
    let res := refGraftDeepestTopModel ifaceRow mapV depS D_s.tree.root.1 k
    res.1 < ms ∧
    (∀ hlt : res.1 < ms, res.2 = D_s.tree.depth ⟨res.1, hlt⟩) ∧
    (k = 0 → res.1 = D_s.tree.root.1) ∧
    (0 < k → ∃ (j : ℕ) (hj : j < k), res.1 = (D_s.topNode hDs (hsubX j hj)).1) ∧
    (∀ j (hj : j < k), D_s.tree.depth (D_s.topNode hDs (hsubX j hj)) ≤ res.2) := by
  induction k with
  | zero =>
    dsimp only [refGraftDeepestTopModel]
    exact ⟨D_s.tree.root.2, fun _ => D_s.tree.depth_root.symm, fun _ => rfl, fun h => by wr_omega, fun _ h => by wr_omega⟩
  | succ k ih =>
    obtain ⟨h1, h2, h0, hpos, hmax⟩ := ih (fun j hj => hsubX j (by wr_omega))
    dsimp only [refGraftDeepestTopModel]
    let prev := refGraftDeepestTopModel ifaceRow mapV depS D_s.tree.root.1 k
    have hvk : ifaceRow.getD k 0 ∈ X := hsubX k (Nat.lt_succ_self k)
    let topK := D_s.topNode hDs hvk
    have hrk : mapV.getD (ifaceRow.getD k 0) 0 - 1 = topK.1 := by rw [hmap _ hvk]; wr_omega
    have hdk : depS.getD (mapV.getD (ifaceRow.getD k 0) 0 - 1) 0 = D_s.tree.depth topK := by
      rw [hrk]; exact hdep topK
    by_cases hlt : prev.2 < D_s.tree.depth topK
    · have hlt' : prev.2 < depS.getD (mapV.getD (ifaceRow.getD k 0) 0 - 1) 0 := by rwa [hdk]
      rw [ite_eq_left_iff.mpr fun h => absurd hlt' h]
      refine ⟨by rw [hrk]; exact topK.2, fun hlt_ms => ?_, fun h => by wr_omega, fun _ => ⟨k, Nat.lt_succ_self k, hrk⟩, fun j hj => ?_⟩
      · have : (⟨mapV.getD (ifaceRow.getD k 0) 0 - 1, hlt_ms⟩ : Fin ms) = topK := Fin.ext hrk
        rw [this, hdk]
      · rw [hdk]
        by_cases hjk : j < k
        · exact le_of_lt (lt_of_le_of_lt (hmax j hjk) hlt)
        · have hj_eq : j = k := by wr_omega
          subst hj_eq; exact le_rfl
    · have hge' : ¬ prev.2 < depS.getD (mapV.getD (ifaceRow.getD k 0) 0 - 1) 0 := by rwa [hdk]
      rw [ite_eq_right_iff.mpr fun h => absurd h hge']
      refine ⟨h1, fun hlt_ms => h2 hlt_ms, fun h => by wr_omega, fun _ => ?_, fun j hj => ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0
          have hdep0 : prev.2 = 0 := rfl
          have : D_s.tree.depth topK = 0 := by wr_omega
          have htop_rt := D_s.tree.depth_eq_zero_iff.mp this
          exact ⟨0, Nat.lt_succ_self 0, by rw [h0 rfl]; exact congrArg Fin.val htop_rt.symm⟩
        · obtain ⟨j, hj, hjeq⟩ := hpos (by wr_omega)
          exact ⟨j, by wr_omega, hjeq⟩
      · by_cases hjk : j < k
        · exact hmax j hjk
        · have hj_eq : j = k := by wr_omega
          subst hj_eq; exact Nat.not_lt.mp hlt

/-- `refGraftDeepestTopModel` depends only on the `k`-element prefix of `ifaceRow`. -/
lemma refGraftDeepestTopModel_congr {iface1 iface2 mapV depS : List ℕ} {rootX k : ℕ}
    (h : iface1.take k = iface2.take k) :
    refGraftDeepestTopModel iface1 mapV depS rootX k =
      refGraftDeepestTopModel iface2 mapV depS rootX k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev : iface1.take k = iface2.take k := by
      have := congrArg (List.take k) h
      rwa [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_succ k)] at this
    have hk : iface1.getD k 0 = iface2.getD k 0 := by
      have h1 := congrArg (fun l => l.getD k 0) h
      by_cases hlt1 : k < iface1.length <;> by_cases hlt2 : k < iface2.length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; wr_omega), List.getElem_take,
          List.getD_eq_getElem _ _ (by rw [List.length_take]; wr_omega), List.getElem_take] at h1
        rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2, h1]
      · have hlen := congrArg List.length h
        rw [List.length_take, List.length_take] at hlen; wr_omega
      · have hlen := congrArg List.length h
        rw [List.length_take, List.length_take] at hlen; wr_omega
      · rw [List.getD_eq_default _ _ (by wr_omega), List.getD_eq_default _ _ (by wr_omega)]
    dsimp only [refGraftDeepestTopModel]
    rw [ih hprev, hk]

/-- Pure deterministic target-leaf selector `leafOf : Finset ℕ → Fin mX` matching
`refGraftFindOneLeafModel` on any interface `B_set ⊆ X`. -/
noncomputable def refGraftLeafOf {ms BX capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase mapV depS : List ℕ}
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (_hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (_hmX_le : expandSubBase inBL ms ms ≤ capX)
    (B_set : Finset ℕ) : Fin (expandSubBase inBL ms ms) :=
  let sub := B_set.sort (· ≤ ·)
  let rStar := (refGraftDeepestTopModel sub mapV depS D_s.tree.root.1 sub.length).1
  if hr : rStar < ms then
    let r : Fin ms := ⟨rStar, hr⟩
    let bl := (D_s.bag r).card
    let src := (D_s.bag r).sort (· ≤ ·)
    let j := subsetMaskLeafGo (subsetBitmaskOf src sub) bl
    let leaf := expandSubBase inBL ms rStar + j
    ⟨leaf, expandSubBase_slot_lt inBL hr (by
      rw [(hIn.2.2.2.2.2.2 r).2.1]
      exact (subsetMaskLeafGo_bounds _ bl).2)⟩
  else
    ⟨D_s.tree.root.1, lt_of_lt_of_le (lt_of_lt_of_le D_s.tree.root.2 (by wr_omega : ms ≤ 2 * ms))
      (expandSubBase_ge inBL ms ms)⟩

/-- Semantic summary of Phase 3a (`refGraftFindLeavesLoopModel` + `refGraftGroupByLeafModel`):
produces `leafOf` and `xsOf` meeting every hypothesis of `refGraft_lemma_5_23_attached`, plus
exact agreement with `targetLeaf`, `leafHead`, `leafNext`, `leafCount`. -/
structure RefGraftPhase3aOut (G : SimpleGraph ℕ) (VG : Finset ℕ) (AT : AnnotatedTD V)
    (Tpref : Finset V) (X : Finset ℕ) (n B BX cap nTot nBlk ms capIn capX : ℕ)
    (nid : V → ℕ) (blkL : List ℕ)
    (D_s : RootedTD (Fin ms))
    (inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL) where
  leafOf : Finset ℕ → Fin (expandSubBase inBL ms ms)
  xsOf : Finset ℕ → List (RefGraftUnit V)
  targetLeaf : List ℕ
  leafHead : List ℕ
  leafNext : List ℕ
  leafCount : List ℕ
  htgt_len : targetLeaf.length = p1.numComps
  hhead_len : leafHead.length = expandSubBase inBL ms ms
  hnext_len : leafNext.length = p1.numComps
  hcnt_len : leafCount.length = expandSubBase inBL ms ms
  hleafOf_spec : ∀ B_set ∈ refGraftAllIfaces G VG AT.toRootedTD Tpref X,
    (expandedTD hIn hExp hmX_le).tree.children (leafOf B_set) = ∅ ∧
    (expandedTD hIn hExp hmX_le).bag (leafOf B_set) = B_set
  hleafOf_inj : ∀ B₁ ∈ refGraftAllIfaces G VG AT.toRootedTD Tpref X,
    ∀ B₂ ∈ refGraftAllIfaces G VG AT.toRootedTD Tpref X,
    leafOf B₁ = leafOf B₂ → B₁ = B₂
  hxsOf_nd : ∀ B_set ∈ refGraftAllIfaces G VG AT.toRootedTD Tpref X, (xsOf B_set).Nodup
  hxsOf_mem : ∀ B_set ∈ refGraftAllIfaces G VG AT.toRootedTD Tpref X,
    ∀ u, u ∈ xsOf B_set ↔ u ∈ refGraftInvIface G VG AT.toRootedTD Tpref X B_set
  htgt_eq : ∀ cid (hcid : cid < p1.numComps),
    targetLeaf.getD cid 0 = (leafOf (refGraftUnitIface G VG AT.toRootedTD Tpref X (p1.eUnit ⟨cid, hcid⟩).1)).1
  hgroup_cnt : ∀ ell < expandSubBase inBL ms ms,
    leafCount.getD ell 0 = (refGraftLeafComps targetLeaf p1.numComps ell).length
  hgroup_walk : ∀ ell < expandSubBase inBL ms ms,
    refGraftWalkLeaf leafNext (leafHead.getD ell 0) (leafCount.getD ell 0) =
      refGraftLeafComps targetLeaf p1.numComps ell
  hgroup_xsOf : ∀ ell (hell : ell < expandSubBase inBL ms ms),
    0 < leafCount.getD ell 0 →
      let B_set := (expandedTD hIn hExp hmX_le).bag ⟨ell, hell⟩
      B_set ∈ refGraftAllIfaces G VG AT.toRootedTD Tpref X ∧
      leafOf B_set = ⟨ell, hell⟩ ∧
      xsOf B_set = (refGraftLeafComps targetLeaf p1.numComps ell).attach.map
        fun ⟨cid, hmem⟩ => (p1.eUnit ⟨cid, (refGraftLeafComps_mem_iff .. |>.mp hmem).1⟩).1
  hgroup_zero : ∀ ell (hell : ell < expandSubBase inBL ms ms),
    leafCount.getD ell 0 = 0 →
      ∀ B_set ∈ refGraftAllIfaces G VG AT.toRootedTD Tpref X, leafOf B_set ≠ ⟨ell, hell⟩

/-- Full Phase 3a semantic bridge: proves `RefGraftFindOneLeafValid` for every `cid < p1.numComps`
on the copied local arrays `(locRight, locBL, locBag)` (stride `B`, sentinel `localCap`) and
packages `refGraftFindLeavesLoopModel` + `refGraftGroupByLeafModel` into `RefGraftPhase3aOut`. -/
noncomputable def refGraft_phase3a_spec
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {X : Finset ℕ}
    {n B BX cap nTot nBlk ms capIn capX localCap : ℕ} {nid : V → ℕ}
    {blkL : List ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    {locRight locBL locBag ifaceLen ifaceFlat mapV depS targetLeaf0 leafHead0 leafNext0 leafCount0 : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hDs : D_s.IsRootedTD (torso G VG X) X)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hmX_loc : expandSubBase inBL ms ms ≤ localCap)
    (hBX_le : BX ≤ B)
    (hlrL : locRight.length = localCap) (hlblL : locBL.length = localCap)
    (hlbfL : locBag.length = localCap * B)
    (hloc_r : ∀ r : Fin ms,
      locRight.getD r.1 localCap = expandSubBase inBL ms r.1 ∧
      locBL.getD r.1 0 = inBL.getD r.1 0 ∧
      (flatRow locBag B r.1).take (locBL.getD r.1 0) = (D_s.bag r).sort (· ≤ ·))
    (hXn : ∀ v ∈ X, v < n)
    (hmvL : mapV.length = n) (hdepL : depS.length = ms)
    (hdep : ∀ r : Fin ms, depS.getD r.1 0 = D_s.tree.depth r)
    (hmap : ∀ v (hv : v ∈ X), mapV.getD v 0 = (D_s.topNode hDs hv).1 + 1)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (hif_len : ifaceLen.length = p1.numComps) (hif_flat : ifaceFlat.length = p1.numComps * B)
    (hif_spec : ∀ cid (hcid : cid < p1.numComps),
      let I := refGraftUnitIface G VG AT.toRootedTD Tpref X (p1.eUnit ⟨cid, hcid⟩).1
      ifaceLen.getD cid 0 = I.card ∧ I.card ≤ B ∧
      (flatRow ifaceFlat B cid).take (ifaceLen.getD cid 0) = I.sort (· ≤ ·))
    (htl0 : targetLeaf0.length = p1.numComps)
    (hlh0 : leafHead0.length = expandSubBase inBL ms ms)
    (hln0 : leafNext0.length = p1.numComps)
    (hlc0 : leafCount0.length = expandSubBase inBL ms ms)
    (hlc_zero : ∀ ell < expandSubBase inBL ms ms, leafCount0.getD ell 0 = 0) :
    let tl := refGraftFindLeavesLoopModel D_s.tree.root.1 B localCap locRight locBL locBag
      ifaceLen ifaceFlat mapV depS p1.numComps targetLeaf0
    let grp := refGraftGroupByLeafModel tl p1.numComps (leafHead0, leafNext0, leafCount0)
    { out : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
        D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1 //
      out.targetLeaf = tl ∧ out.leafHead = grp.1 ∧ out.leafNext = grp.2.1 ∧ out.leafCount = grp.2.2 ∧
      (∀ cid < p1.numComps,
        RefGraftFindOneLeafValid (RefGraftFindOneLeafIn.mk cid D_s.tree.root.1 B localCap p1.numComps
          locRight locBL locBag ifaceLen ifaceFlat mapV depS
          (refGraftFindLeavesLoopModel D_s.tree.root.1 B localCap locRight locBL locBag
            ifaceLen ifaceFlat mapV depS cid targetLeaf0))) } := by
  wr_set D := AT.toRootedTD
  wr_set mX := expandSubBase inBL ms ms
  wr_set DX := expandedTD hIn hExp hmX_le
  -- Every interface B_set ∈ refGraftAllIfaces is a subset of X and a clique in torso G VG X!
  have hiface_clique : ∀ B_set ∈ refGraftAllIfaces G VG D Tpref X,
      B_set ⊆ X ∧ ∀ u ∈ B_set, ∀ v ∈ B_set, u ≠ v → (torso G VG X).Adj u v := by
    intro B_set hB
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
    rcases Finset.mem_union.mp hu with hL | hR
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hL
      have hcol := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp (Finset.mem_filter.mp hC).1
      dsimp only [refGraftUnitIface]
      have hsub_ci := openNeigh_subset_collInterface hAT.1 hpref hne hmin hcol
      exact ⟨Finset.Subset.trans hsub_ci (collInterface_subset_X hAT.1 hpref hne hmin hcol),
        fun u hu v hv hne_uv => collInterface_clique_in_torso hAT.1 hpref hne hmin hcol u (hsub_ci hu) v (hsub_ci hv) hne_uv⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hR
      have hbB : b ∈ blockages G VG D Tpref X := (Finset.mem_filter.mp hb).1
      dsimp only [refGraftUnitIface]
      exact ⟨Finset.inter_subset_right, refGraft_blocked_bag_inter_X_clique hAT.1 hbB⟩
  -- For every B_set ∈ refGraftAllIfaces, refGraftLeafOf B_set is a leaf of DX with bag B_set!
  let leafOf := refGraftLeafOf (mapV := mapV) (depS := depS) hIn hExp hmX_le
  have hleafOf_props : ∀ B_set ∈ refGraftAllIfaces G VG D Tpref X,
      let sub := B_set.sort (· ≤ ·)
      let rStar := (refGraftDeepestTopModel sub mapV depS D_s.tree.root.1 sub.length).1
      ∃ hr : rStar < ms,
        B_set ⊆ D_s.bag ⟨rStar, hr⟩ ∧
        DX.tree.children (leafOf B_set) = ∅ ∧ DX.bag (leafOf B_set) = B_set ∧
        (leafOf B_set).1 = locRight.getD rStar localCap +
          subsetMaskLeafGo (subsetBitmaskOf ((flatRow locBag B rStar).take (locBL.getD rStar 0)) sub) (locBL.getD rStar 0) := by
    intro B_set hB
    obtain ⟨hBX, hBclique⟩ := hiface_clique B_set hB
    wr_set sub := B_set.sort (· ≤ ·)
    have hsubX : ∀ j < sub.length, sub.getD j 0 ∈ X := fun j hj => by
      rw [List.getD_eq_getElem _ _ hj]
      exact hBX ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))
    obtain ⟨hr_lt, hdep_eq, h0, hpos, hmax⟩ := refGraftDeepestTopModel_spec hDs hdep hmap hsubX
    let rStar := (refGraftDeepestTopModel sub mapV depS D_s.tree.root.1 sub.length).1
    have hsub_bag : B_set ⊆ D_s.bag ⟨rStar, hr_lt⟩ := by
      by_cases hneB : B_set.Nonempty
      · have hlen_pos : 0 < sub.length := by rw [Finset.length_sort]; exact Finset.card_pos.mpr hneB
        obtain ⟨jStar, hjStar, hjEq⟩ := hpos hlen_pos
        wr_set vStar := sub.getD jStar 0
        have hvStar_mem : vStar ∈ B_set := by
          dsimp only [vStar]; rw [List.getD_eq_getElem _ _ hjStar]
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hjStar)
        have hr_eq : (⟨rStar, hr_lt⟩ : Fin ms) = D_s.topNode hDs (hBX hvStar_mem) := Fin.ext hjEq
        rw [hr_eq]
        refine refGraft_clique_subset_deepest_topNode hDs hBX hBclique hvStar_mem fun u hu => ?_
        obtain ⟨ju, hju, hju_eq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hu)
        have hju_get : sub.getD ju 0 = u := (List.getD_eq_getElem _ _ hju).trans hju_eq
        have hm := hmax ju hju
        rw [hdep_eq hr_lt, hr_eq] at hm
        have htop_eq : D_s.topNode hDs (hsubX ju hju) = D_s.topNode hDs (hBX hu) := by
          congr 1
        rwa [← htop_eq]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hneB]; exact Finset.empty_subset _
    have hleaf_thm := expandedTD_leaf_of_subset hIn hExp hmX_le ⟨rStar, hr_lt⟩ hsub_bag
    have hinv_r := hExp.2.2.2.2.2.2 rStar hr_lt
    have hin_r := hIn.2.2.2.2.2.2 ⟨rStar, hr_lt⟩
    obtain ⟨hlR_r, hlBL_r, hlBag_r⟩ := hloc_r ⟨rStar, hr_lt⟩
    have hleaf_eq : (leafOf B_set).1 = subBase.getD rStar 0 +
        subsetMaskLeafGo (subsetBitmaskOf ((D_s.bag ⟨rStar, hr_lt⟩).sort (· ≤ ·)) sub) (D_s.bag ⟨rStar, hr_lt⟩).card := by
      dsimp only [leafOf, refGraftLeafOf]
      rw [dite_eq_left hr_lt, hinv_r.1]
    have hfin_eq : leafOf B_set = ⟨_, hleaf_thm.choose⟩ := Fin.ext hleaf_eq
    refine ⟨hr_lt, hsub_bag, hfin_eq ▸ hleaf_thm.choose_spec.1, hfin_eq ▸ hleaf_thm.choose_spec.2, ?_⟩
    rw [hleaf_eq, hinv_r.1, hlR_r, hlBag_r, hlBL_r, hin_r.2.1]
  have hleafOf_spec : ∀ B_set ∈ refGraftAllIfaces G VG D Tpref X,
      DX.tree.children (leafOf B_set) = ∅ ∧ DX.bag (leafOf B_set) = B_set := fun B_set hB =>
    let h := (hleafOf_props B_set hB).choose_spec; ⟨h.2.1, h.2.2.1⟩
  have hleafOf_inj : ∀ B₁ ∈ refGraftAllIfaces G VG D Tpref X,
      ∀ B₂ ∈ refGraftAllIfaces G VG D Tpref X, leafOf B₁ = leafOf B₂ → B₁ = B₂ := fun B₁ h1 B₂ h2 hEq => by
    rw [← (hleafOf_spec B₁ h1).2, ← (hleafOf_spec B₂ h2).2, hEq]
  -- Exact getD of refGraftFindLeavesLoopModel
  have htl_get : ∀ m ≤ p1.numComps,
      let tl_m := refGraftFindLeavesLoopModel D_s.tree.root.1 B localCap locRight locBL locBag
        ifaceLen ifaceFlat mapV depS m targetLeaf0
      tl_m.length = p1.numComps ∧
      ∀ cid < m, tl_m.getD cid 0 =
        refGraftFindOneLeafModel D_s.tree.root.1 B localCap cid locRight locBL locBag ifaceLen ifaceFlat mapV depS := by
    intro m; induction m with
    | zero => intro _; exact ⟨htl0, fun _ h => by wr_omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨hlen, hprev⟩ := ih (by wr_omega)
      dsimp only [refGraftFindLeavesLoopModel]
      refine ⟨by rw [List.length_set, hlen], fun cid hcid => ?_⟩
      by_cases hcm : cid = m
      · subst hcm
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; wr_omega), List.getElem_set_self]
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; wr_omega),
          List.getElem_set_ne (Ne.symm hcm), ← List.getD_eq_getElem _ _ (by rw [hlen]; wr_omega)]
        exact hprev cid (by wr_omega)
  -- For each cid < p1.numComps, refGraftFindOneLeafModel agrees with leafOf and is valid!
  have hone_eq_and_valid : ∀ cid (hcid : cid < p1.numComps),
      refGraftFindOneLeafModel D_s.tree.root.1 B localCap cid locRight locBL locBag ifaceLen ifaceFlat mapV depS =
        (leafOf (refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1)).1 ∧
      RefGraftFindOneLeafValid (RefGraftFindOneLeafIn.mk cid D_s.tree.root.1 B localCap p1.numComps
        locRight locBL locBag ifaceLen ifaceFlat mapV depS
        (refGraftFindLeavesLoopModel D_s.tree.root.1 B localCap locRight locBL locBag
          ifaceLen ifaceFlat mapV depS cid targetLeaf0)) := by
    intro cid hcid
    wr_set I := refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1
    have hI_mem : I ∈ refGraftAllIfaces G VG D Tpref X :=
      Finset.mem_image.mpr ⟨(p1.eUnit ⟨cid, hcid⟩).1, (p1.eUnit ⟨cid, hcid⟩).2, rfl⟩
    obtain ⟨hif_c, hif_le, hif_sort⟩ := hif_spec cid hcid
    obtain ⟨hr_lt, _, _, _, hleaf_formula⟩ := hleafOf_props I hI_mem
    have hlen_I : (I.sort (· ≤ ·)).length = ifaceLen.getD cid 0 := by rw [Finset.length_sort, hif_c]
    have htake_eq : (flatRow ifaceFlat B cid).take (ifaceLen.getD cid 0) =
        (I.sort (· ≤ ·)).take (ifaceLen.getD cid 0) := by
      rw [hif_sort, List.take_of_length_le (le_of_eq hlen_I)]
    have hdeep_eq : refGraftDeepestTopModel (flatRow ifaceFlat B cid) mapV depS D_s.tree.root.1 (ifaceLen.getD cid 0) =
        refGraftDeepestTopModel (I.sort (· ≤ ·)) mapV depS D_s.tree.root.1 (I.sort (· ≤ ·)).length := by
      rw [hlen_I]; exact refGraftDeepestTopModel_congr htake_eq
    wr_set rStar := (refGraftDeepestTopModel (I.sort (· ≤ ·)) mapV depS D_s.tree.root.1 (I.sort (· ≤ ·)).length).1
    obtain ⟨hlR_r, hlBL_r, _⟩ := hloc_r ⟨rStar, hr_lt⟩
    have hin_r := hIn.2.2.2.2.2.2 ⟨rStar, hr_lt⟩
    constructor
    · dsimp only [refGraftFindOneLeafModel]
      rw [hdeep_eq, hif_sort, hleaf_formula]
    · rw [RefGraftFindOneLeafValid_def]
      dsimp only
      rw [hdeep_eq]
      refine ⟨hcid, by rw [hdepL]; exact D_s.tree.root.2,
        by rw [hdepL]; exact le_trans (by wr_omega : ms ≤ 2 * ms) (le_trans (expandSubBase_ge inBL ms ms) hmX_loc),
        hlrL, hlblL, hlbfL, hif_len, hif_flat,
        (htl_get cid (by wr_omega)).1, by rw [hif_c]; exact hif_le,
        by rw [hlBL_r, hin_r.2.1]; exact le_trans hin_r.1 hBX_le,
        lt_of_lt_of_le (lt_of_lt_of_le hr_lt (by wr_omega : ms ≤ 2 * ms)) (le_trans (expandSubBase_ge inBL ms ms) hmX_loc),
        fun j hj => ?_, ?_⟩
      · have hrow_len : (flatRow ifaceFlat B cid).length = B := flatRow_length hif_flat hcid
        have hv_mem : (flatRow ifaceFlat B cid).getD j 0 ∈ I := by
          have hj_take : j < ((flatRow ifaceFlat B cid).take (ifaceLen.getD cid 0)).length := by
            rw [List.length_take, hrow_len]; wr_omega
          have hget : (flatRow ifaceFlat B cid).getD j 0 = ((flatRow ifaceFlat B cid).take (ifaceLen.getD cid 0))[j]'hj_take := by
            rw [List.getElem_take, List.getD_eq_getElem _ _ (by rw [hrow_len]; wr_omega)]
          have hm : (flatRow ifaceFlat B cid).getD j 0 ∈ (flatRow ifaceFlat B cid).take (ifaceLen.getD cid 0) := by
            rw [hget]; exact List.getElem_mem hj_take
          rw [hif_sort, Finset.mem_sort] at hm; exact hm
        have hvX : (flatRow ifaceFlat B cid).getD j 0 ∈ X := (hiface_clique I hI_mem).1 hv_mem
        rw [hmvL, hdepL, hmap _ hvX]
        exact ⟨hXn _ hvX, by wr_omega, by have := (D_s.topNode hDs hvX).2; wr_omega⟩
      · rw [hlR_r, hlBL_r]
        have h1 : expandSubBase inBL ms rStar + (2 ^ (inBL.getD rStar 0 + 1) - 1) = expandSubBase inBL ms (rStar + 1) := rfl
        rw [h1]; exact le_trans (expandSubBase_mono inBL ms hr_lt) hmX_loc
  -- Extract targetLeaf and groupByLeaf results
  wr_set tl := refGraftFindLeavesLoopModel D_s.tree.root.1 B localCap locRight locBL locBag
    ifaceLen ifaceFlat mapV depS p1.numComps targetLeaf0
  wr_set grp := refGraftGroupByLeafModel tl p1.numComps (leafHead0, leafNext0, leafCount0)
  have htl_len : tl.length = p1.numComps := (htl_get p1.numComps le_rfl).1
  have htl_eq : ∀ cid (hcid : cid < p1.numComps),
      tl.getD cid 0 = (leafOf (refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1)).1 := fun cid hcid =>
    ((htl_get p1.numComps le_rfl).2 cid hcid).trans (hone_eq_and_valid cid hcid).1
  have htl_lt : ∀ cid < p1.numComps, tl.getD cid 0 < mX := fun cid hcid => by
    rw [htl_eq cid hcid]; exact (leafOf _).2
  have hgrp_lens := refGraftGroupByLeafModel_lengths tl p1.numComps leafHead0 leafNext0 leafCount0
  have hgrp_spec := refGraftGroupByLeafModel_spec hlh0 hln0 hlc0 hlc_zero htl_lt p1.numComps le_rfl
  -- Define xsOf B_set := eUnit-image of refGraftLeafComps tl numComps (leafOf B_set).1
  let xsOf : Finset ℕ → List (RefGraftUnit V) := fun B_set =>
    (refGraftLeafComps tl p1.numComps (leafOf B_set).1).attach.map
      fun ⟨cid, hmem⟩ => (p1.eUnit ⟨cid, (refGraftLeafComps_mem_iff .. |>.mp hmem).1⟩).1
  refine ⟨{
    leafOf := leafOf
    xsOf := xsOf
    targetLeaf := tl
    leafHead := grp.1
    leafNext := grp.2.1
    leafCount := grp.2.2
    htgt_len := htl_len
    hhead_len := hgrp_lens.1.trans hlh0
    hnext_len := hgrp_lens.2.1.trans hln0
    hcnt_len := hgrp_lens.2.2.trans hlc0
    hleafOf_spec := hleafOf_spec
    hleafOf_inj := hleafOf_inj
    hxsOf_nd := fun B_set _ => by
      dsimp only [xsOf]
      refine List.Nodup.map ?_ (List.nodup_attach.mpr (refGraftLeafComps_nodup tl p1.numComps (leafOf B_set).1))
      intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ hEq
      have hfin := p1.eUnit.injective (Subtype.ext hEq)
      exact Subtype.ext (congrArg Fin.val hfin)
    hxsOf_mem := fun B_set hB u => by
      dsimp only [xsOf, refGraftInvIface]
      rw [List.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨⟨cid, hmem⟩, _, rfl⟩
        have ⟨hcid, ht_c⟩ := (refGraftLeafComps_mem_iff ..).mp hmem
        refine ⟨(p1.eUnit ⟨cid, hcid⟩).2, ?_⟩
        have hI_mem : refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1 ∈ refGraftAllIfaces G VG D Tpref X :=
          Finset.mem_image.mpr ⟨_, (p1.eUnit ⟨cid, hcid⟩).2, rfl⟩
        rw [htl_eq cid hcid] at ht_c
        exact hleafOf_inj _ hI_mem B_set hB (Fin.ext ht_c)
      · rintro ⟨hu_mem, hu_if⟩
        obtain ⟨⟨cid, hcid⟩, hcu⟩ := p1.eUnit.surjective ⟨u, hu_mem⟩
        have hmem : cid ∈ refGraftLeafComps tl p1.numComps (leafOf B_set).1 :=
          (refGraftLeafComps_mem_iff ..).mpr ⟨hcid, by rw [htl_eq cid hcid, congrArg Subtype.val hcu, hu_if]⟩
        exact ⟨⟨cid, hmem⟩, List.mem_attach _ _, congrArg Subtype.val hcu⟩
    htgt_eq := htl_eq
    hgroup_cnt := fun ell hell => (hgrp_spec ell hell).1
    hgroup_walk := fun ell hell => (hgrp_spec ell hell).2
    hgroup_xsOf := fun ell hell hpos => by
      rw [(hgrp_spec ell hell).1] at hpos
      have hne_l : refGraftLeafComps tl p1.numComps ell ≠ [] := List.ne_nil_of_length_pos hpos
      obtain ⟨cid, hmem⟩ := List.exists_mem_of_ne_nil _ hne_l
      obtain ⟨hcid, ht_c⟩ := (refGraftLeafComps_mem_iff ..).mp hmem
      wr_set I := refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1
      have hI_mem : I ∈ refGraftAllIfaces G VG D Tpref X :=
        Finset.mem_image.mpr ⟨_, (p1.eUnit ⟨cid, hcid⟩).2, rfl⟩
      rw [htl_eq cid hcid] at ht_c
      have hleaf_eq : leafOf I = ⟨ell, hell⟩ := Fin.ext ht_c
      have hbag_eq : DX.bag ⟨ell, hell⟩ = I := by rw [← hleaf_eq]; exact (hleafOf_spec I hI_mem).2
      dsimp only; rw [hbag_eq]
      exact ⟨hI_mem, hleaf_eq, by dsimp only [xsOf]; rw [hleaf_eq]⟩
    hgroup_zero := fun ell hell h0 B_set hB hEq => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨⟨cid, hcid⟩, hcu⟩ := p1.eUnit.surjective ⟨u, hu⟩
      have hmem : cid ∈ refGraftLeafComps tl p1.numComps ell :=
        (refGraftLeafComps_mem_iff ..).mpr ⟨hcid, by rw [htl_eq cid hcid, congrArg Subtype.val hcu, hEq]⟩
      have hlen_pos : 0 < (refGraftLeafComps tl p1.numComps ell).length :=
        List.length_pos_of_mem hmem
      rw [(hgrp_spec ell hell).1] at h0; wr_omega
  }, rfl, rfl, rfl, rfl, fun cid hcid => (hone_eq_and_valid cid hcid).2⟩

end RefGraftLeavesGroupBridge

end MinorDecomp.Dyn
