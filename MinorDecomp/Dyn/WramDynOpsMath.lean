module

public import MinorDecomp.Dyn.WramDynOpsPath
public import MinorDecomp.Dyn.WramDynInitMath
public import MinorDecomp.Dyn.WramStrengthenGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical Bridges for `dynDelEdge`, `dynFlipColor`, and `dynQuery`

Proves the pure graph, tree-decomposition, automaton-invariance, rebuild-precondition, and
query-extraction lemmas needed by the three steady-state operations:

* **Section 1 (Height-based `topEdgeNode` and root paths):** proves that on any root path the
  descendant has strictly smaller height (`dynHeight_lt_of_strict_ancestor`), so `dynClearEdgeH`
  selects `topEdgeNode u v` without exact cached depths (`dynClearEdgeHNode_eq_topEdgeNode`);
  defines `dynNodePath` and relates `tdPathModel` with fuel `heightL + 1` to
  the bottom-up node list from `x` to `root`.
* **Section 2 (Edge deletion and colour flip):** constructs `dynDelEdgeTD` (`D` with `s(u, v)`
  erased at `topEdgeNode u v`), proves it is an annotated TD of `s.delEdge u v` with unchanged
  underlying `RootedTD`, width, height, and potential; proves `dynWitCtxList_flipColor` matching
  `tdFlipVertexColor` on `pWitCtx + 8`.
* **Section 3 (Off-path automaton run invariance):** proves that for any node `w` not an ancestor
  of `x`, the canonical runs of `closureAutomaton` and `hornerWitnessAutomaton` are unchanged by
  `dynDelEdgeTD` (at `x = topEdgeNode u v`) and by `flipColor` (at `x = topNode u`).
* **Section 4 (Generic root-path rebuild bridge and `DynTDCoreValid` assembly):** proves
  `dynPathRebuild_pre` and `dynPathRebuild_represents` for any symmetric `DetTDAutomaton`, plus
  `dynDelEdge_coreValid` and `dynFlipColor_coreValid`.
* **Section 5 (Witness query extraction):** splits the root row of `pWitState` into `base`,
  `wit0` (at offset `localColCount ℓ`), and tail, and bridges `witExtractModel` via
  `witExtractModel_eq_extractWitnessOf` and `horner_claim_B_2` to the three postconditions of
  `dynQuerySpec`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Height Comparison, `topEdgeNode`, and Root Paths -/

section HeightAndPath

/-- Strict ancestors in a rooted tree have strictly larger `height`. -/
lemma dynHeight_lt_of_strict_ancestor {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {a b : V} (hanc : T.Ancestor a b) (hne : a ≠ b) :
    T.height b < T.height a := by
  have hb_nr : b ≠ T.root := fun hbr => by
    subst hbr
    exact hne (T.ancestor_antisymm hanc (T.root_ancestor a))
  obtain ⟨p, hp⟩ : ∃ p, T.parent b = some p := by
    cases h : T.parent b with
    | none => exact absurd ((T.parent_eq_none_iff).mp h) hb_nr
    | some p => exact ⟨p, rfl⟩
  have hap : T.Ancestor a p := T.ancestor_parent_of_ne hanc hne hp
  have hbp : b ∈ T.children p := (T.mem_children_iff).mpr hp
  have hle_sup : T.height b ≤ (T.children p).sup T.height := Finset.le_sup (f := T.height) hbp
  have hhp : T.height p = 1 + (T.children p).sup T.height :=
    T.height_eq_succ_sup_children ⟨b, hbp⟩
  have hpa : T.height p ≤ T.height a := T.height_le_of_ancestor hap
  wr_omega

/-- For any edge `G.Adj u v`, `topEdgeNode u v` is whichever of `topNode u` and `topNode v` has
strictly smaller height (breaking ties to `topNode u`). -/
lemma dynTopEdgeNode_eq_of_height {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) (hadj : G.Adj u v) :
    D.topEdgeNode hD hu hv =
      if D.tree.height (D.topNode hD hv) < D.tree.height (D.topNode hD hu)
      then D.topNode hD hv else D.topNode hD hu := by
  wr_set tu := D.topNode hD hu
  wr_set tv := D.topNode hD hv
  obtain ⟨s, hus, hvs⟩ := hD.2.2.1 u hu v hv hadj
  have htu_s := D.topNode_ancestor_of_mem_bag hD hu hus
  have htv_s := D.topNode_ancestor_of_mem_bag hD hv hvs
  unfold RootedTD.topEdgeNode
  by_cases heq : tu = tv
  · change (if D.tree.depth tu ≤ D.tree.depth tv then tv else tu) =
      if D.tree.height tv < D.tree.height tu then tv else tu
    simp [heq]
  · rcases D.tree.ancestor_total htu_s htv_s with huv | hvu
    · have hdep_lt : D.tree.depth tu < D.tree.depth tv := by
        have hle := D.tree.depth_le_of_ancestor huv
        by_contra hge
        exact heq (D.tree.eq_of_ancestor_of_depth_eq huv (by dsimp only [tu, tv] at *; wr_omega))
      have hht_lt : D.tree.height tv < D.tree.height tu :=
        dynHeight_lt_of_strict_ancestor D.tree huv heq
      change (if D.tree.depth tu ≤ D.tree.depth tv then tv else tu) =
        if D.tree.height tv < D.tree.height tu then tv else tu
      simp [le_of_lt hdep_lt, hht_lt]
    · have hdep_lt : D.tree.depth tv < D.tree.depth tu := by
        have hle := D.tree.depth_le_of_ancestor hvu
        by_contra hge
        exact heq (D.tree.eq_of_ancestor_of_depth_eq hvu (by dsimp only [tu, tv] at *; wr_omega)).symm
      have hht_lt : D.tree.height tu < D.tree.height tv :=
        dynHeight_lt_of_strict_ancestor D.tree hvu (Ne.symm heq)
      change (if D.tree.depth tu ≤ D.tree.depth tv then tv else tu) =
        if D.tree.height tv < D.tree.height tu then tv else tu
      simp [show ¬ D.tree.depth tu ≤ D.tree.depth tv by wr_omega,
        show ¬ D.tree.height tv < D.tree.height tu by wr_omega]

/-- On a valid `DynTDCoreValid` state with `s(u, v) ∈ s.edges`, `dynClearEdgeHNode` selects
`nid (D.toRootedTD.topEdgeNode hD hu hv)`. -/
lemma dynClearEdgeHNode_eq_topEdgeNode {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (hedge : s(u, v) ∈ s.edges) :
    let hD := hv.isAnn.1
    (if a.height.getD (a.top.getD v 0) 0 < a.height.getD (a.top.getD u 0) 0
     then a.top.getD v 0 else a.top.getD u 0) =
      nid (D.toRootedTD.topEdgeNode hD (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)) := by
  intro hD
  wr_set tu := D.toRootedTD.topNode hD (Finset.mem_range.mpr hu)
  wr_set tv := D.toRootedTD.topNode hD (Finset.mem_range.mpr hv_lt)
  have hne : u ≠ v := by
    have := (s.edges_valid s(u, v) hedge).1
    rwa [Sym2.mk_isDiag_iff] at this
  have hadj : s.adj.Adj u v := ⟨hne, hedge⟩
  have htop_len : a.top.length = s.n := hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have htu_eq : a.top.getD u 0 = nid tu := by
    have h1 : a.top.getD u h.cap = nid tu := hv.clRep.top_eq u hu
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢
    exact h1
  have htv_eq : a.top.getD v 0 = nid tv := by
    have h1 : a.top.getD v h.cap = nid tv := hv.clRep.top_eq v hv_lt
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢
    exact h1
  have hht_tu : a.height.getD (nid tu) 0 = D.tree.height tu := hv.clRep.height_eq tu
  have hht_tv : a.height.getD (nid tv) 0 = D.tree.height tv := hv.clRep.height_eq tv
  rw [htu_eq, htv_eq, hht_tu, hht_tv,
    dynTopEdgeNode_eq_of_height hD (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt) hadj]
  split_ifs <;> rfl

/-- Bottom-up list of tree nodes from `x` to `T.root` (`[x, parent x, ..., root]`). -/
noncomputable def dynNodePathAux {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) : ℕ → V → List V
  | 0, _ => []
  | fuel + 1, cur =>
    match T.parent cur with
    | none => [cur]
    | some p => cur :: dynNodePathAux T fuel p

/-- Exact bottom-up root path `[x, parent x, ..., T.root]` of length `T.depth x + 1`. -/
noncomputable def dynNodePath {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (x : V) : List V :=
  dynNodePathAux T (T.depth x + 1) x

lemma dynNodePath_eq_cons {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {x p : V} (hp : T.parent x = some p) :
    dynNodePath T x = x :: dynNodePath T p := by
  unfold dynNodePath
  have hd := T.depth_eq_succ_of_parent hp
  rw [show T.depth x + 1 = (T.depth p + 1) + 1 by wr_omega]
  simp only [dynNodePathAux, hp]

lemma dynNodePath_root {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) :
    dynNodePath T T.root = [T.root] := by
  unfold dynNodePath
  rw [T.depth_root]
  simp [dynNodePathAux, T.parent_root]

lemma dynNodePath_length {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (x : V) :
    (dynNodePath T x).length = T.depth x + 1 := by
  induction hd : T.depth x generalizing x with
  | zero =>
    have hx := (T.depth_eq_zero_iff).mp hd
    subst hx; rw [dynNodePath_root]; simp
  | succ d ih =>
    have hnr : x ≠ T.root := fun h => by rw [h, T.depth_root] at hd; wr_omega
    obtain ⟨p, hp⟩ : ∃ p, T.parent x = some p := by
      cases h : T.parent x with
      | none => exact absurd ((T.parent_eq_none_iff).mp h) hnr
      | some p => exact ⟨p, rfl⟩
    have hdp := T.depth_eq_succ_of_parent hp
    rw [dynNodePath_eq_cons T hp, List.length_cons, ih p (by wr_omega)]

lemma dynNodePath_mem_iff {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (x w : V) :
    w ∈ dynNodePath T x ↔ T.Ancestor w x := by
  induction hd : T.depth x generalizing x with
  | zero =>
    have hx := (T.depth_eq_zero_iff).mp hd
    subst hx
    rw [dynNodePath_root, List.mem_singleton]
    exact ⟨fun h => h ▸ T.ancestor_refl _, fun h => T.ancestor_antisymm h (T.root_ancestor w)⟩
  | succ d ih =>
    have hnr : x ≠ T.root := fun h => by rw [h, T.depth_root] at hd; wr_omega
    obtain ⟨p, hp⟩ : ∃ p, T.parent x = some p := by
      cases h : T.parent x with
      | none => exact absurd ((T.parent_eq_none_iff).mp h) hnr
      | some p => exact ⟨p, rfl⟩
    have hdp := T.depth_eq_succ_of_parent hp
    rw [dynNodePath_eq_cons T hp, List.mem_cons, ih p (by wr_omega)]
    constructor
    · rintro (rfl | hwp)
      · exact T.ancestor_refl _
      · exact T.ancestor_trans hwp (T.ancestor_of_parent hp)
    · intro hwx
      by_cases heq : w = x
      · exact Or.inl heq
      · exact Or.inr (T.ancestor_parent_of_ne hwx heq hp)

lemma dynNodePath_nodup {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (x : V) : (dynNodePath T x).Nodup := by
  induction hd : T.depth x generalizing x with
  | zero =>
    have hx := (T.depth_eq_zero_iff).mp hd
    subst hx; rw [dynNodePath_root]; exact List.nodup_singleton _
  | succ d ih =>
    have hnr : x ≠ T.root := fun h => by rw [h, T.depth_root] at hd; wr_omega
    obtain ⟨p, hp⟩ : ∃ p, T.parent x = some p := by
      cases h : T.parent x with
      | none => exact absurd ((T.parent_eq_none_iff).mp h) hnr
      | some p => exact ⟨p, rfl⟩
    have hdp := T.depth_eq_succ_of_parent hp
    rw [dynNodePath_eq_cons T hp, List.nodup_cons]
    refine ⟨fun hx_mem => ?_, ih p (by wr_omega)⟩
    have hxp : T.Ancestor x p := (dynNodePath_mem_iff T p x).mp hx_mem
    have := T.depth_le_of_ancestor hxp
    wr_omega

lemma dynNodePath_depth_getElem {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (x : V) :
    ∀ (i : ℕ) (hi : i < (dynNodePath T x).length),
      T.depth ((dynNodePath T x)[i]'hi) = T.depth x - i := by
  induction hd : T.depth x generalizing x with
  | zero =>
    have hx := (T.depth_eq_zero_iff).mp hd
    subst hx
    intro i hi
    simp only [dynNodePath_root] at hi ⊢
    have hi0 : i = 0 := by simp at hi; wr_omega
    subst hi0; simp [T.depth_root]
  | succ d ih =>
    have hnr : x ≠ T.root := fun h => by rw [h, T.depth_root] at hd; wr_omega
    obtain ⟨p, hp⟩ : ∃ p, T.parent x = some p := by
      cases h : T.parent x with
      | none => exact absurd ((T.parent_eq_none_iff).mp h) hnr
      | some p => exact ⟨p, rfl⟩
    have hdp := T.depth_eq_succ_of_parent hp
    intro i hi
    have hcons := dynNodePath_eq_cons T hp
    cases i with
    | zero =>
      simp only [hcons, List.getElem_cons_zero, Nat.sub_zero, hd]
    | succ j =>
      have hj : j < (dynNodePath T p).length := by rw [hcons, List.length_cons] at hi; wr_omega
      have hget : (dynNodePath T x)[j + 1]'hi = (dynNodePath T p)[j]'hj := by
        simp [hcons]
      rw [hget, ih p (by wr_omega) j hj]
      wr_omega

/-- Any child of `path[i]` that appears in `path` must appear strictly before `i`. -/
lemma dynNodePath_child_not_after {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (x : V) {i j : ℕ}
    (hi : i < (dynNodePath T x).length) (hj : j < (dynNodePath T x).length)
    (hch : T.parent ((dynNodePath T x)[j]'hj) = some ((dynNodePath T x)[i]'hi)) :
    j < i := by
  have hdi := dynNodePath_depth_getElem T x i hi
  have hdj := dynNodePath_depth_getElem T x j hj
  have hstep := T.depth_eq_succ_of_parent hch
  have hlen := dynNodePath_length T x
  wr_omega

/-- Every node's depth plus 1 is at most the height of the root. -/
lemma dynDepth_succ_le_height_root {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (x : V) :
    T.depth x + 1 ≤ T.height T.root := by
  have hmem : x ∈ T.subtree T.root := (T.mem_subtree_iff).mpr (T.root_ancestor x)
  have hle := Finset.le_sup (f := fun u => T.depth u - T.depth T.root + 1) hmem
  simpa [RootedTree.height, T.depth_root] using hle

/-- Ghost depth-based rank on node slots: equals `D.tree.depth v` on live slot `nid v` and `0` on
retired slots. Strictly decreases along parent links and is bounded by both `D.tree.height root`
and `m - 1 < cap`. -/
noncomputable def dynDepthRank {m : ℕ} (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ) (x : ℕ) : ℕ :=
  if hex : ∃ v : Fin m, nid v = x then D.tree.depth (Classical.choose hex) else 0

lemma dynDepthRank_nid {m : ℕ} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hinj : Function.Injective nid) (v : Fin m) :
    dynDepthRank D nid (nid v) = D.tree.depth v := by
  unfold dynDepthRank
  have hex : ∃ w : Fin m, nid w = nid v := ⟨v, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex), hinj (Classical.choose_spec hex)]

/-- `dynDepthRank` strictly decreases along parent links in any `DynTDCoreValid` state. -/
lemma dynDepthRank_dec {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) :
    ∀ x < h.cap, a.par.getD x h.cap < h.cap →
      dynDepthRank D nid (a.par.getD x h.cap) < dynDepthRank D nid x := by
  intro x hx hpx
  by_cases hex : ∃ v : Fin m, nid v = x
  · rcases hex with ⟨v, rfl⟩
    have hpar := hv.clRep.parent_eq v
    cases hp : D.tree.parent v with
    | none => rw [hp] at hpar; change a.par.getD (nid v) h.cap = h.cap at hpar; wr_omega
    | some p =>
      rw [hp] at hpar
      change a.par.getD (nid v) h.cap = nid p at hpar
      rw [hpar, dynDepthRank_nid hv.clRep.nid_inj p, dynDepthRank_nid hv.clRep.nid_inj v]
      have hd := D.tree.depth_eq_succ_of_parent hp
      wr_omega
  · have hret := (hv.retired_zero x hx (fun v hve => hex ⟨v, hve⟩)).2
    wr_omega

/-- Any node in an `m`-node tree has `depth x + 1 ≤ m` (its root path has distinct nodes). -/
lemma dynDepth_succ_le_m {m : ℕ} (D : AnnotatedTD (Fin m)) (x : Fin m) :
    D.tree.depth x + 1 ≤ m := by
  have hlen := dynNodePath_length D.tree x
  have hnd := dynNodePath_nodup D.tree x
  have hcard : (dynNodePath D.tree x).length ≤ Fintype.card (Fin m) := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  rw [Fintype.card_fin] at hcard
  wr_omega

/-- Exact agreement between `tdPathModel` (for any fuel `≥ D.tree.depth x + 1`) and
`(dynNodePath D.tree x).map nid`. -/
lemma dynPathModel_eq_map_nid_of_fuel {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) (x : Fin m) {fuel : ℕ}
    (hfuel : D.tree.depth x + 1 ≤ fuel) :
    tdPathModel h.cap a.par fuel (nid x) = (dynNodePath D.tree x).map nid := by
  have hcongr : tdPathModel h.cap a.par fuel (nid x) =
      tdPathModel h.cap a.par (D.tree.depth x + 1) (nid x) := by
    refine tdPathToRootH_model_congr h.cap a.par (dynDepthRank D nid)
      (dynDepthRank_dec hv)
      (fun _ => by rw [dynDepthRank_nid hv.clRep.nid_inj x]; exact hfuel)
      (fun _ => by rw [dynDepthRank_nid hv.clRep.nid_inj x])
  rw [hcongr]
  clear hcongr hfuel
  have hnid_lt : ∀ v : Fin m, nid v < h.cap := hv.clRep.nid_lt
  induction hd : D.tree.depth x generalizing x with
  | zero =>
    have hx := (D.tree.depth_eq_zero_iff).mp hd
    subst hx
    rw [dynNodePath_root]
    have hpar := hv.clRep.parent_eq D.tree.root
    rw [D.tree.parent_root] at hpar
    change a.par.getD (nid D.tree.root) h.cap = h.cap at hpar
    simp [tdPathModel, hnid_lt D.tree.root]
  | succ d ih =>
    have hnr : x ≠ D.tree.root := fun h => by rw [h, D.tree.depth_root] at hd; wr_omega
    obtain ⟨p, hp⟩ : ∃ p, D.tree.parent x = some p := by
      cases h' : D.tree.parent x with
      | none => exact absurd ((D.tree.parent_eq_none_iff).mp h') hnr
      | some p => exact ⟨p, rfl⟩
    have hdp := D.tree.depth_eq_succ_of_parent hp
    have hpar := hv.clRep.parent_eq x
    rw [hp] at hpar
    change a.par.getD (nid x) h.cap = nid p at hpar
    rw [dynNodePath_eq_cons D.tree hp, List.map_cons]
    conv_lhs => unfold tdPathModel
    simp only [hnid_lt x, ↓reduceIte, hpar]
    congr 1
    exact ih p (by wr_omega)

end HeightAndPath

/-! ## Section 2: Edge Deletion TD & Colour Flip Context -/

section DelEdgeAndFlipColor

/-- The annotated tree decomposition after deleting edge `{u, v}`: identical tree and bags, with
`s(u, v)` erased from the edge annotation of `topEdgeNode u v`. -/
noncomputable def dynDelEdgeTD {m : ℕ} (D : AnnotatedTD (Fin m)) (x : Fin m)
    (u v : ℕ) : AnnotatedTD (Fin m) where
  toRootedTD := D.toRootedTD
  edges := fun w => if w = x then (D.edges w).erase s(u, v) else D.edges w

/-- `dynDelEdgeTD D x u v` (with `x = topEdgeNode u v`) is a valid annotated tree decomposition
of `s.delEdge u v`. -/
theorem dynDelEdgeTD_isAnnotatedTD {numColors m : ℕ} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} (hD : D.IsAnnotatedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) :
    let x := D.toRootedTD.topEdgeNode hD.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
    (dynDelEdgeTD D x u v).IsAnnotatedTD (s.delEdge u v).adj (Finset.range s.n) := by
  intro x
  rcases hD with ⟨hR, hE⟩
  have hR' : (dynDelEdgeTD D x u v).toRootedTD.IsRootedTD (s.delEdge u v).adj (Finset.range s.n) := by
    refine ⟨hR.1, hR.2.1, fun a ha b hb hadj => ?_, hR.2.2.2⟩
    exact hR.2.2.1 a ha b hb ⟨hadj.1, Finset.mem_of_mem_erase hadj.2⟩
  refine ⟨hR', fun w e => ?_⟩
  simp only [dynDelEdgeTD]
  split_ifs with hwx
  · subst hwx
    rw [Finset.mem_erase, hE x e]
    constructor
    · rintro ⟨hne, a, ha, b, hb, ha', hb', hadj, rfl, htop⟩
      exact ⟨a, ha, b, hb, ha', hb', ⟨hadj.1, Finset.mem_erase.mpr ⟨hne, hadj.2⟩⟩, rfl, htop⟩
    · rintro ⟨a, ha, b, hb, ha', hb', hadj, rfl, htop⟩
      have hne : s(a, b) ≠ s(u, v) := (Finset.mem_erase.mp hadj.2).1
      exact ⟨hne, a, ha, b, hb, ha', hb', ⟨hadj.1, Finset.mem_of_mem_erase hadj.2⟩, rfl, htop⟩
  · rw [hE w e]
    constructor
    · rintro ⟨a, ha, b, hb, ha', hb', hadj, rfl, htop⟩
      have hne : s(a, b) ≠ s(u, v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwx htop.symm
        · have hsym : D.toRootedTD.topEdgeNode hR hb' ha' =
              D.toRootedTD.topEdgeNode hR ha' hb' := by
            have h1 := D.toRootedTD.topEdgeNode_spec hR hb' ha' hadj.symm
            have h2 := D.toRootedTD.topEdgeNode_spec hR ha' hb' hadj
            exact D.tree.ancestor_antisymm (h1.2 _ h2.1.2 h2.1.1) (h2.2 _ h1.1.2 h1.1.1)
          exact hwx (htop.symm.trans hsym.symm)
      exact ⟨a, ha, b, hb, ha', hb', ⟨hadj.1, Finset.mem_erase.mpr ⟨hne, hadj.2⟩⟩, rfl, htop⟩
    · rintro ⟨a, ha, b, hb, ha', hb', hadj, rfl, htop⟩
      exact ⟨a, ha, b, hb, ha', hb', ⟨hadj.1, Finset.mem_of_mem_erase hadj.2⟩, rfl, htop⟩

/-- Flipping colour `col` of vertex `u` XORs `(s.colorMask u).1` by `1 <<< col.1` and leaves all
other vertices' colour masks unchanged. -/
lemma dynColorMask_flipColor {numColors : ℕ} (s : ColoredGraph numColors)
    {u : ℕ} (hu : u < s.n) (col : Fin numColors) (v : ℕ) :
    ((s.flipColor hu col).colorMask v).1 =
      if v = u then (s.colorMask u).1 ^^^ (1 <<< col.1) else (s.colorMask v).1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hvu : v = u
  · subst hvu
    simp only [↓reduceIte, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hi : i < numColors
    · have h1 := testBit_packColorBits (fun c : Fin numColors => decide (v ∈ (s.flipColor hu col).color c)) ⟨i, hi⟩
      have h2 := testBit_packColorBits (fun c : Fin numColors => decide (v ∈ s.color c)) ⟨i, hi⟩
      change ((s.flipColor hu col).colorMask v).1.testBit i = _
      unfold ColoredGraph.colorMask
      dsimp only
      rw [h1, h2]
      by_cases hic : col.1 = i
      · have hci : (⟨i, hi⟩ : Fin numColors) = col := Fin.ext hic.symm
        subst hci
        simp only [ColoredGraph.flipColor, ↓reduceIte]
        by_cases hmem : v ∈ s.color ⟨i, hi⟩ <;> simp [hmem]
      · have hne : (⟨i, hi⟩ : Fin numColors) ≠ col := fun h => hic (congrArg Fin.val h).symm
        simp [ColoredGraph.flipColor, hne, hic]
    · have hlt1 : ((s.flipColor hu col).colorMask v).1 < 2 ^ i :=
        lt_of_lt_of_le (packColorBits_lt _) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
      have hlt2 : (s.colorMask v).1 < 2 ^ i :=
        lt_of_lt_of_le (packColorBits_lt _) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
      simp [show col.1 ≠ i by wr_omega]
  · simp only [hvu, ↓reduceIte]
    by_cases hi : i < numColors
    · have h1 := testBit_packColorBits (fun c : Fin numColors => decide (v ∈ (s.flipColor hu col).color c)) ⟨i, hi⟩
      have h2 := testBit_packColorBits (fun c : Fin numColors => decide (v ∈ s.color c)) ⟨i, hi⟩
      unfold ColoredGraph.colorMask
      dsimp only
      rw [h1, h2]
      simp only [ColoredGraph.flipColor]
      split_ifs with h1 <;> simp [h1, hvu]
    · have hlt1 : ((s.flipColor hu col).colorMask v).1 < 2 ^ i :=
        lt_of_lt_of_le (packColorBits_lt _) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
      have hlt2 : (s.colorMask v).1 < 2 ^ i :=
        lt_of_lt_of_le (packColorBits_lt _) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Updating the vertex-colour slice of `witCtxList` at index `u` by XORing with `1 <<< col.1`
yields the exact `witCtxList` for `s.flipColor hu col`. -/
lemma dynWitCtxList_flipColor {numColors : ℕ} (ℓ : ℕ) (s : ColoredGraph numColors)
    {u : ℕ} (hu : u < s.n) (col : Fin numColors)
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    let vcols := (List.range s.n).map fun v => (s.colorMask v).1
    witCtxList ℓ s.n numColors (s.flipColor hu col).colorMask A =
      [ℓ, s.n, numColors, A.numStates, A.init.1, localColCount ℓ, 3 ^ (ℓ + 1), 2 ^ numColors] ++
      (vcols.set u ((vcols.getD u 0) ^^^ (1 <<< col.1))) ++
      encodeWitDelta A := by
  intro vcols
  unfold witCtxList
  congr 2
  apply List.ext_getElem
  · simp [vcols]
  · intro i h1 h2
    have hi : i < s.n := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [dynColorMask_flipColor s hu col i]
    by_cases hiu : i = u
    · subst hiu
      rw [List.getElem_set_self, List.getD_eq_getElem _ _ (by simp [vcols]; exact hi)]
      simp [vcols]
    · rw [List.getElem_set_ne (Ne.symm hiu)]
      simp [vcols, hiu]

end DelEdgeAndFlipColor

/-! ## Section 3: Off-Path Automaton Run Invariance -/

section OffPathInvariance

/-- For `dynDelEdgeTD D x u v`, every node `w` not an ancestor of `x` keeps the exact same
canonical run for ANY symmetric `DetTDAutomaton` (covering both `closureAutomaton` and
`hornerWitnessAutomaton`). -/
theorem dynRun_eq_off_path_delEdge {numColors m ell : ℕ} {Q : Type*}
    {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD s.adj (Finset.range s.n)) (hbin : D.tree.IsBinary)
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n)
    (A : DetTDAutomaton ell Q) (hsym : A.IsSymmetric) :
    let x := D.toRootedTD.topEdgeNode hD.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
    let D' := dynDelEdgeTD D x u v
    let hD' := dynDelEdgeTD_isAnnotatedTD hD hu hv
    let BG : BoundariedGraph :=
      ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let BG' : BoundariedGraph :=
      ⟨(s.delEdge u v).adj, Finset.range s.n, ∅, Finset.empty_subset _,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    ∀ w : Fin m, ¬ D.tree.Ancestor w x →
      A.run hsym (BoundariedTD.ofAnnotatedTD D') (BG := BG') ⟨hD', Finset.empty_subset _, rfl⟩ hbin w =
      A.run hsym (BoundariedTD.ofAnnotatedTD D) (BG := BG) ⟨hD, Finset.empty_subset _, rfl⟩ hbin w := by
  intro x D' hD' BG BG' w hna
  let BT := BoundariedTD.ofAnnotatedTD D
  let BT' := BoundariedTD.ofAnnotatedTD D'
  have hBT : BT.IsBoundariedTD BG := ⟨hD, Finset.empty_subset _, rfl⟩
  have hBT' : BT'.IsBoundariedTD BG' := ⟨hD', Finset.empty_subset _, rfl⟩
  have hrun := A.run_isRun hsym BT hBT hbin
  have hrun' := A.run_isRun hsym BT' hBT' hbin
  induction hsz : D.tree.size w using Nat.strongRecOn generalizing w with
  | ind sz ih =>
    have hwx : w ≠ x := fun h => hna (h ▸ D.tree.ancestor_refl x)
    have hch_not_anc : ∀ c ∈ D.tree.children w, ¬ D.tree.Ancestor c x := fun c hc hcx =>
      hna (D.tree.ancestor_trans (D.tree.ancestor_of_parent ((D.tree.mem_children_iff).mp hc)) hcx)
    have hch_sz : ∀ c ∈ D.tree.children w, D.tree.size c < sz := fun c hc => by
      have h1 := D.tree.size_eq_one_add_sum_children w
      have h2 := Finset.single_le_sum (f := D.tree.size) (fun _ _ => Nat.zero_le _) hc
      wr_omega
    have hedges_w : D'.edges w = D.edges w := by simp [D', dynDelEdgeTD, hwx]
    have hcard_le : (D.tree.children w).card ≤ 2 := hbin w
    rcases Nat.lt_or_eq_of_le hcard_le with hlt | hcard2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt0 | hcard1
      · have hch0 : D.tree.children w = ∅ := Finset.card_eq_zero.mp (by wr_omega)
        rw [hrun'.1 w hch0, hrun.1 w hch0]
        congr 1
        have hbg1 := leafBG_eq_inducedBG hBT' hch0
        have hbg2 := leafBG_eq_inducedBG hBT hch0
        rw [← hbg1, ← hbg2]
        simp only [BT', BT, BoundariedTD.ofAnnotatedTD, BoundariedTD.bAdhesion, D', dynDelEdgeTD,
          hwx, ↓reduceIte]
      · obtain ⟨y, hch1⟩ := Finset.card_eq_one.mp hcard1
        have hy_mem : y ∈ D.tree.children w := by rw [hch1]; simp
        rw [hrun'.2.1 w y hch1, hrun.2.1 w y hch1,
          ih (D.tree.size y) (hch_sz y hy_mem) y (hch_not_anc y hy_mem) rfl]
        simp only [BT', BT, BoundariedTD.ofAnnotatedTD, BoundariedTD.bAdhesion, D', dynDelEdgeTD,
          hwx, ↓reduceIte]
    · obtain ⟨y, z, hyz, hch2⟩ := Finset.card_eq_two.mp hcard2
      have hy_mem : y ∈ D.tree.children w := by rw [hch2]; simp
      have hz_mem : z ∈ D.tree.children w := by rw [hch2]; simp
      have ihy := ih (D.tree.size y) (hch_sz y hy_mem) y (hch_not_anc y hy_mem) rfl
      have ihz := ih (D.tree.size z) (hch_sz z hz_mem) z (hch_not_anc z hz_mem) rfl
      have hsame_tr : ∀ qy qz,
          A.trans (BT'.bag w) (BT'.bAdhesion w) (BT'.bAdhesion y) (BT'.bAdhesion z) (BT'.edges w) qy (some qz) =
          A.trans (BT.bag w) (BT.bAdhesion w) (BT.bAdhesion y) (BT.bAdhesion z) (BT.edges w) qy (some qz) :=
        fun qy qz => by
          simp only [BT', BT, BoundariedTD.ofAnnotatedTD, BoundariedTD.bAdhesion, D', dynDelEdgeTD,
            hwx, ↓reduceIte]
      have hsame_tr2 : ∀ qz qy,
          A.trans (BT'.bag w) (BT'.bAdhesion w) (BT'.bAdhesion z) (BT'.bAdhesion y) (BT'.edges w) qz (some qy) =
          A.trans (BT.bag w) (BT.bAdhesion w) (BT.bAdhesion z) (BT.bAdhesion y) (BT.edges w) qz (some qy) :=
        fun qz qy => by
          simp only [BT', BT, BoundariedTD.ofAnnotatedTD, BoundariedTD.bAdhesion, D', dynDelEdgeTD,
            hwx, ↓reduceIte]
      rcases hrun'.2.2 w y z hyz hch2 with h1' | h2' <;>
      rcases hrun.2.2 w y z hyz hch2 with h1 | h2
      · rw [h1', h1, ihy, ihz, hsame_tr]
      · rw [h1', h2, ihy, ihz, hsame_tr, hsym]
      · rw [h2', h1, ihy, ihz, hsame_tr2, hsym]
      · rw [h2', h2, ihy, ihz, hsame_tr2]

/-- Local colour-attachment codes agree at any bag where `vcol₁` and `vcol₂` agree on `B \ X`. -/
private lemma dynLocalAttachCodes_congr {ℓ numColors : ℕ}
    {vcol₁ vcol₂ : ℕ → Fin (2 ^ numColors)} {B X : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {colMap : ℕ → Fin (ℓ + 1)}
    (hagree : ∀ v ∈ B \ X, vcol₁ v = vcol₂ v) :
    localAttachCodes ℓ numColors vcol₁ B X J colMap =
      localAttachCodes ℓ numColors vcol₂ B X J colMap := by
  unfold localAttachCodes
  congr 1
  apply List.map_congr_left
  intro v hv
  rw [hagree v ((Finset.mem_sort _).mp hv)]

/-- `hornerWitnessAutomatonOf`'s `init` agrees when `vcol₁` and `vcol₂` agree on `BG.verts \ BG.bnd`. -/
private lemma dynWitnessInitOf_congr {ℓ numColors : ℕ}
    {vcol₁ vcol₂ : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {BG : BoundariedGraph} (hagree : ∀ v ∈ BG.verts \ BG.bnd, vcol₁ v = vcol₂ v) :
    witnessInitOf ℓ numColors vcol₁ A BG = witnessInitOf ℓ numColors vcol₂ A BG := by
  apply WitnessStateOf.ext <;> funext π
  · simp only [witnessInitOf]
    rw [dynLocalAttachCodes_congr hagree]
  · funext target
    simp only [witnessInitOf]
    rw [dynLocalAttachCodes_congr hagree]

/-- `hornerWitnessAutomatonOf`'s `trans` agrees when `vcol₁` and `vcol₂` agree on `B \ X`. -/
private lemma dynHornerTrans_congr {ℓ numColors : ℕ}
    {vcol₁ vcol₂ : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {q₁ : WitnessStateOf ℓ A.numStates} {q₂opt : Option (WitnessStateOf ℓ A.numStates)}
    (hagree : ∀ v ∈ B \ X, vcol₁ v = vcol₂ v) :
    (hornerWitnessAutomatonOf ℓ numColors vcol₁ A).trans B X Y Z J q₁ q₂opt =
      (hornerWitnessAutomatonOf ℓ numColors vcol₂ A).trans B X Y Z J q₁ q₂opt := by
  have hord : ∀ Y₁ Y₂ q₁' q₂',
      witnessTransOrderedOf ℓ numColors vcol₁ A B X Y₁ Y₂ J q₁' q₂' =
        witnessTransOrderedOf ℓ numColors vcol₂ A B X Y₁ Y₂ J q₁' q₂' := fun Y₁ Y₂ q₁' q₂' => by
    apply WitnessStateOf.ext <;> funext π
    · simp only [witnessTransOrderedOf]
      rw [dynLocalAttachCodes_congr hagree]
    · funext target
      simp only [witnessTransOrderedOf]
      rw [dynLocalAttachCodes_congr hagree]
  simp only [hornerWitnessAutomatonOf]
  cases q₂opt with
  | none => exact hord Y ∅ q₁ none
  | some q₂ => dsimp only; split_ifs <;> exact hord _ _ _ _

/-- For `s.flipColor hu col`, every node `w` not an ancestor of `topNode u` keeps the exact same
canonical run of `hornerWitnessAutomaton` (since `u` is only born at `topNode u`). -/
theorem dynRun_eq_off_path_flipColor {numColors m ell : ℕ}
    {s : ColoredGraph numColors} {φ : MSO2Formula numColors}
    {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD s.adj (Finset.range s.n)) (hbin : D.tree.IsBinary)
    {u : ℕ} (hu : u < s.n) (col : Fin numColors) :
    let tu := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hu)
    let s' := s.flipColor hu col
    let BG : BoundariedGraph :=
      ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    ∀ w : Fin m, ¬ D.tree.Ancestor w tu →
      (hornerWitnessAutomaton ell numColors s'.colorMask φ).run
        (hornerWitnessAutomaton_isSymmetric _ _ _ _)
        (BoundariedTD.ofAnnotatedTD D) (BG := BG) ⟨hD, Finset.empty_subset _, rfl⟩ hbin w =
      (hornerWitnessAutomaton ell numColors s.colorMask φ).run
        (hornerWitnessAutomaton_isSymmetric _ _ _ _)
        (BoundariedTD.ofAnnotatedTD D) (BG := BG) ⟨hD, Finset.empty_subset _, rfl⟩ hbin w := by
  intro tu s' BG w hna
  let BT := BoundariedTD.ofAnnotatedTD D
  have hBT : BT.IsBoundariedTD BG := ⟨hD, Finset.empty_subset _, rfl⟩
  let A₁ := hornerWitnessAutomaton ell numColors s'.colorMask φ
  let A₂ := hornerWitnessAutomaton ell numColors s.colorMask φ
  have hrun₁ := A₁.run_isRun (hornerWitnessAutomaton_isSymmetric _ _ _ _) BT hBT hbin
  have hrun₂ := A₂.run_isRun (hornerWitnessAutomaton_isSymmetric _ _ _ _) BT hBT hbin
  induction hsz : D.tree.size w using Nat.strongRecOn generalizing w with
  | ind sz ih =>
    have hwtu : w ≠ tu := fun h => hna (h ▸ D.tree.ancestor_refl tu)
    have hu_not_born : u ∉ D.bag w \ D.adhesion w := by
      intro hmem
      obtain ⟨huw, hunadh⟩ := Finset.mem_sdiff.mp hmem
      have htu_w := D.toRootedTD.topNode_ancestor_of_mem_bag hD.1 (Finset.mem_range.mpr hu) huw
      have hnr : w ≠ D.tree.root := fun hwr => by
        subst hwr
        exact hwtu (D.tree.ancestor_antisymm (D.tree.root_ancestor tu) htu_w)
      obtain ⟨p, hp⟩ : ∃ p, D.tree.parent w = some p := by
        cases h' : D.tree.parent w with
        | none => exact absurd ((D.tree.parent_eq_none_iff).mp h') hnr
        | some p => exact ⟨p, rfl⟩
      have htu_p : D.tree.Ancestor tu p := D.tree.ancestor_parent_of_ne htu_w hwtu.symm hp
      have hup : u ∈ D.bag p := D.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD.1
        (Finset.mem_range.mpr hu) htu_p (D.tree.ancestor_of_parent hp) huw
      have huadh : u ∈ D.adhesion w := by
        unfold RootedTD.adhesion; rw [hp]; exact Finset.mem_inter.mpr ⟨huw, hup⟩
      exact hunadh huadh
    have hadh_eq : BT.bAdhesion w = D.adhesion w := by
      unfold BoundariedTD.bAdhesion RootedTD.adhesion BT BoundariedTD.ofAnnotatedTD
      cases D.tree.parent w <;> rfl
    have hagree : ∀ v ∈ D.bag w \ D.adhesion w, s'.colorMask v = s.colorMask v := fun v hv => by
      have hvu : v ≠ u := fun h => hu_not_born (h ▸ hv)
      exact Fin.ext (by rw [dynColorMask_flipColor s hu col v, ite_eq_right (fun h => hvu h)])
    have hch_not_anc : ∀ c ∈ D.tree.children w, ¬ D.tree.Ancestor c tu := fun c hc hctu =>
      hna (D.tree.ancestor_trans (D.tree.ancestor_of_parent ((D.tree.mem_children_iff).mp hc)) hctu)
    have hch_sz : ∀ c ∈ D.tree.children w, D.tree.size c < sz := fun c hc => by
      have h1 := D.tree.size_eq_one_add_sum_children w
      have h2 := Finset.single_le_sum (f := D.tree.size) (fun _ _ => Nat.zero_le _) hc
      wr_omega
    have hcard_le : (D.tree.children w).card ≤ 2 := hbin w
    rcases Nat.lt_or_eq_of_le hcard_le with hlt | hcard2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt0 | hcard1
      · have hch0 : D.tree.children w = ∅ := Finset.card_eq_zero.mp (by wr_omega)
        rw [hrun₁.1 w hch0, hrun₂.1 w hch0]
        apply dynWitnessInitOf_congr
        rw [← leafBG_eq_inducedBG hBT hch0]
        intro v hv
        simp only [leafBG, bagFinGraph, hadh_eq] at hv
        obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
        exact hagree v (Finset.mem_sdiff.mpr ⟨hv1, fun h => hv2 (Finset.mem_inter.mpr ⟨h, hv1⟩)⟩)
      · obtain ⟨y, hch1⟩ := Finset.card_eq_one.mp hcard1
        have hy_mem : y ∈ D.tree.children w := by rw [hch1]; simp
        rw [hrun₁.2.1 w y hch1, hrun₂.2.1 w y hch1,
          ih (D.tree.size y) (hch_sz y hy_mem) y (hch_not_anc y hy_mem) rfl]
        exact dynHornerTrans_congr _ (by rw [hadh_eq]; exact hagree)
    · obtain ⟨y, z, hyz, hch2⟩ := Finset.card_eq_two.mp hcard2
      have hy_mem : y ∈ D.tree.children w := by rw [hch2]; simp
      have hz_mem : z ∈ D.tree.children w := by rw [hch2]; simp
      have ihy := ih (D.tree.size y) (hch_sz y hy_mem) y (hch_not_anc y hy_mem) rfl
      have ihz := ih (D.tree.size z) (hch_sz z hz_mem) z (hch_not_anc z hz_mem) rfl
      have htr1 : ∀ qy qz, A₁.trans (BT.bag w) (BT.bAdhesion w) (BT.bAdhesion y) (BT.bAdhesion z)
            (BT.edges w) qy (some qz) =
          A₂.trans (BT.bag w) (BT.bAdhesion w) (BT.bAdhesion y) (BT.bAdhesion z)
            (BT.edges w) qy (some qz) :=
        fun _ _ => dynHornerTrans_congr _ (by rw [hadh_eq]; exact hagree)
      have htr2 : ∀ qz qy, A₁.trans (BT.bag w) (BT.bAdhesion w) (BT.bAdhesion z) (BT.bAdhesion y)
            (BT.edges w) qz (some qy) =
          A₂.trans (BT.bag w) (BT.bAdhesion w) (BT.bAdhesion z) (BT.bAdhesion y)
            (BT.edges w) qz (some qy) :=
        fun _ _ => dynHornerTrans_congr _ (by rw [hadh_eq]; exact hagree)
      rcases hrun₁.2.2 w y z hyz hch2 with h1' | h2' <;>
      rcases hrun₂.2.2 w y z hyz hch2 with h1 | h2
      · rw [h1', h1, ihy, ihz, htr1]
      · rw [h1', h2, ihy, ihz, htr1, hornerWitnessAutomaton_isSymmetric]
      · rw [h2', h1, ihy, ihz, htr2, hornerWitnessAutomaton_isSymmetric]
      · rw [h2', h2, ihy, ihz, htr2]

end OffPathInvariance

end MinorDecomp.Dyn
