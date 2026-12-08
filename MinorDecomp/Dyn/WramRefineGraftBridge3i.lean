module

public import MinorDecomp.Dyn.WramRefineGraftBridge3g
public import MinorDecomp.Dyn.WramRefineGraftBridge3h
public import MinorDecomp.Dyn.WramRefineGraftSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3b-6 Pure Semantic Bridge: Local TD Bundle & Per-Unit `BTree` Realization

Defines the Phase 3b → Phase 4 interface (`RefGraftLocV`, `RefGraftLocalTDOut`), blockage
and bag-encoding helpers, `refGraftWeightedLTree_map`, and the per-unit realization lemma
`refGraft_unit_real` (realizing `refGraftUnitBTree` for every `cid < p1.numComps` via
`RefGraftBTreeReal.of_rootedTDToBTree`, plus pairwise disjointness of unit node sets).
The full assembly `refGraft_phase3b_spec` lives in `WramRefineGraftBridge3j.lean`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Vertex Type, Output Bundle, and Blockage Helpers -/

section RefGraftLocalTDBundle

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex type of the locally assembled grafted decomposition: the `kNew` newly allocated
nodes (`Fin kNew`) together with all kept nodes lying in blockage subtrees of `D`. -/
abbrev RefGraftLocV (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X : Finset ℕ) (kNew : ℕ) :=
  Fin kNew ⊕ { x : V // ∃ b ∈ blockages G VG D Tpref X, D.tree.Ancestor b x }

/-- Output bundle of Phase 3b handed to the Phase 4 installation bridges (`Bridge4a`/`Bridge4b`). -/
structure RefGraftLocalTDOut {ms capIn capX : ℕ}
    (G : SimpleGraph ℕ) (VG : Finset ℕ) (AT : AnnotatedTD V)
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} (X : Finset ℕ)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (n B BX cap nTot nBlk S_base localCap : ℕ) (nid : V → ℕ) (blkL : List ℕ)
    (D_s : RootedTD (Fin ms))
    (inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (p3a : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1) where
  kNew : ℕ
  rootLoc : Fin kNew
  locPar : List ℕ
  locLeft : List ℕ
  locRight : List ℕ
  locBL : List ℕ
  locBag : List ℕ
  D_loc : RootedTD (RefGraftLocV G VG AT.toRootedTD Tpref X kNew)
  hkNew_le : kNew ≤ S_base
  hpar_len : locPar.length = localCap
  hleft_len : locLeft.length = localCap
  hright_len : locRight.length = localCap
  hbl_len : locBL.length = localCap
  hbag_len : locBag.length = localCap * B
  hroot_eq : D_loc.tree.root = Sum.inl rootLoc
  hiso : Nonempty (RefGraftTDIso D_loc
    (refGraftFinal hAT.1 hbin hpref hne hmin (expandedTD hIn hExp hmX_le) hbinX p3a.leafOf p3a.xsOf).toRootedTD)
  hpar_new_none : locPar.getD rootLoc.1 localCap = localCap
  hpar_new_some : ∀ u : Fin kNew, u ≠ rootLoc →
    ∃ p : Fin kNew, locPar.getD u.1 localCap = p.1 ∧
      D_loc.tree.parent (Sum.inl u) = some (Sum.inl p)
  hpar_blk : ∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
    ∀ hb : b ∈ blockages G VG AT.toRootedTD Tpref X,
      ∃ p : Fin kNew, locPar.getD (S_base + bIdx) localCap = p.1 ∧
        D_loc.tree.parent (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩) = some (Sum.inl p)
  hpar_kept_nonblk : ∀ x : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
    x.1 ∉ blockages G VG AT.toRootedTD Tpref X →
    ∃ q : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
      AT.tree.parent x.1 = some q.1 ∧ D_loc.tree.parent (Sum.inr x) = some (Sum.inr q)
  hch_new : ∀ u : Fin kNew,
    let l := locLeft.getD u.1 localCap
    let r := locRight.getD u.1 localCap
    l ≤ localCap ∧ r ≤ localCap ∧ (l < localCap → r < localCap → l ≠ r) ∧
    (∀ cU < localCap, (cU = l ∨ cU = r) →
      (∃ v : Fin kNew, cU = v.1 ∧ D_loc.tree.parent (Sum.inl v) = some (Sum.inl u)) ∨
      (∃ bIdx < nBlk, ∃ b : V, ∃ hb : b ∈ blockages G VG AT.toRootedTD Tpref X,
        cU = S_base + bIdx ∧ blkL.getD bIdx 0 = nid b ∧
        D_loc.tree.parent (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩) = some (Sum.inl u))) ∧
    (∀ v : Fin kNew, D_loc.tree.parent (Sum.inl v) = some (Sum.inl u) → v.1 = l ∨ v.1 = r) ∧
    (∀ x : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
      D_loc.tree.parent (Sum.inr x) = some (Sum.inl u) →
      ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid x.1 ∧ (S_base + bIdx = l ∨ S_base + bIdx = r))
  hbag_new : ∀ u : Fin kNew,
    locBL.getD u.1 0 = (D_loc.bag (Sum.inl u)).card ∧
    (D_loc.bag (Sum.inl u)).card ≤ B ∧
    flatRow locBag B u.1 = encodeBagRow B (D_loc.bag (Sum.inl u))
  hbag_kept : ∀ x : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
    D_loc.bag (Sum.inr x) = AT.bag x.1
  hadh_blk : ∀ (b : V) (hb : b ∈ blockages G VG AT.toRootedTD Tpref X),
    D_loc.adhesion (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩) = AT.toRootedTD.adhesion b

/-- Distinct blockages have disjoint subtrees in `D.tree`. -/
lemma refGraft_blockages_eq_of_common_desc {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty) {X : Finset ℕ}
    {b₁ b₂ x : V} (hb₁ : b₁ ∈ blockages G VG D Tpref X) (hb₂ : b₂ ∈ blockages G VG D Tpref X)
    (ha₁ : D.tree.Ancestor b₁ x) (ha₂ : D.tree.Ancestor b₂ x) : b₁ = b₂ := by
  have hApp := appendices_exploration_eq_blockages G VG hpref hne X
  have hEpref := exploration_isPrefix G VG D Tpref X
  rcases D.tree.ancestor_total ha₁ ha₂ with h12 | h21
  · by_contra hne12
    have h2' := (D.tree.mem_appendices_iff).mp (hApp ▸ hb₂)
    obtain ⟨p, hpE, hp2⟩ := h2'.2
    have hb1E : b₁ ∈ exploration G VG D Tpref X :=
      D.tree.ancestor_mem_of_isPrefix hEpref hpE (D.tree.ancestor_parent_of_ne h12 hne12 hp2)
    exact ((D.tree.mem_appendices_iff).mp (hApp ▸ hb₁)).1 hb1E
  · by_contra hne12
    have h1' := (D.tree.mem_appendices_iff).mp (hApp ▸ hb₁)
    obtain ⟨p, hpE, hp1⟩ := h1'.2
    have hb2E : b₂ ∈ exploration G VG D Tpref X :=
      D.tree.ancestor_mem_of_isPrefix hEpref hpE (D.tree.ancestor_parent_of_ne h21 (Ne.symm hne12) hp1)
    exact ((D.tree.mem_appendices_iff).mp (hApp ▸ hb₂)).1 hb2E

omit [Fintype V] [DecidableEq V] in
/-- Any node strictly below a blockage `b` has a parent `q` also in `b`'s subtree. -/
lemma refGraft_kept_parent_spec {D : RootedTD V} {b x : V}
    (hanc : D.tree.Ancestor b x) (hne_bx : x ≠ b) :
    ∃ q : V, D.tree.parent x = some q ∧ D.tree.Ancestor b q := by
  cases hpx : D.tree.parent x with
  | none =>
    have hx_root := D.tree.parent_eq_none_iff.mp hpx
    have hbr := D.tree.ancestor_antisymm hanc (hx_root ▸ D.tree.root_ancestor b)
    exact absurd hbr.symm hne_bx
  | some q =>
    exact ⟨q, rfl, D.tree.ancestor_parent_of_ne hanc (Ne.symm hne_bx) hpx⟩

/-- For an isolated blockage `b ∈ blockages` with `D.adhesion b ⊆ X`, `D.bag b ∩ X = D.adhesion b`. -/
lemma refGraft_blk_bag_inter_X_eq_adh {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref)
    {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    {b : V} (hb : b ∈ blockages G VG D Tpref X) (hadh_sub : D.adhesion b ⊆ X) :
    D.bag b ∩ X = D.adhesion b := by
  have hdisj := lemma_4_13 hD hpref hmin (mem_blockages_iff.mp hb)
  ext v; rw [Finset.mem_inter]
  constructor
  · rintro ⟨hvB, hvX⟩
    by_contra hvA
    have hvC : v ∈ D.component b := (D.mem_component_iff).mpr ⟨⟨b, D.tree.ancestor_refl b, hvB⟩, hvA⟩
    exact Finset.disjoint_left.mp hdisj hvC hvX
  · intro hvA; exact ⟨D.adhesion_subset_bag b hvA, hadh_sub hvA⟩

/-- For an unblocked component `C` and an associated blockage `b ∈ assocBlockages C` with
`D.tree.parent b = some p`, `D.bag b ∩ compBag C p = D.adhesion b`. -/
lemma refGraft_blk_adh_eq_inter_compBag {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) (hunb : IsUnblocked G VG D Tpref X C)
    {b p : V} (hb : b ∈ assocBlockages G VG D Tpref X C) (hpb : D.tree.parent b = some p) :
    D.bag b ∩ compBag G VG D Tpref X C p = D.adhesion b := by
  have hspec := assocBlockages_spec hD hpref hne hmin hcol hunb hb
  have hdisj := lemma_4_13 hD hpref hmin (mem_blockages_iff.mp hspec.1)
  have hpF : p ∈ exploration G VG D Tpref X := (hspec.2.2.2 p hpb).1
  have hcomp_eq : compBag G VG D Tpref X C p =
      (D.bag p ∩ closedNeigh G VG C) ∪ pullNei G VG D C p := by
    unfold compBag; simp only [hunb, hpF, and_self, ↓reduceIte]
  ext v; rw [Finset.mem_inter]
  constructor
  · rintro ⟨hvB, hvCB⟩
    rw [hcomp_eq, Finset.mem_union] at hvCB
    rcases hvCB with h1 | h2
    · unfold RootedTD.adhesion; rw [hpb]; exact Finset.mem_inter.mpr ⟨hvB, (Finset.mem_inter.mp h1).1⟩
    · exfalso
      have hvO : v ∈ openNeigh G VG C := (Finset.mem_inter.mp h2).1
      have hvNP : v ∉ D.bag p := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
      have hvX : v ∈ X := collInterface_subset_X hD hpref hne hmin hcol
        (openNeigh_subset_collInterface hD hpref hne hmin hcol hvO)
      have hvNA : v ∉ D.adhesion b := fun ha => hvNP (D.adhesion_subset_parent_bag hpb ha)
      have hvC : v ∈ D.component b := (D.mem_component_iff).mpr ⟨⟨b, D.tree.ancestor_refl b, hvB⟩, hvNA⟩
      exact Finset.disjoint_left.mp hdisj hvC hvX
  · intro hvA
    have hvp : v ∈ D.bag p := D.adhesion_subset_parent_bag hpb hvA
    have hvb : v ∈ D.bag b := D.adhesion_subset_bag b hvA
    refine ⟨hvb, ?_⟩
    rw [hcomp_eq, Finset.mem_union]
    exact Or.inl (Finset.mem_inter.mpr ⟨hvp, hspec.2.2.1 hvb⟩)

/-- Extracting a bag `Finset ℕ` from a zero-padded `encodeBagRow B S`. -/
lemma refGraft_encodeBagRow_take_toFinset {B : ℕ} {S : Finset ℕ} :
    ((encodeBagRow B S).take S.card).toFinset = S := by
  unfold encodeBagRow
  rw [List.take_append_of_le_length (by rw [Finset.length_sort]),
    List.take_of_length_le (by rw [Finset.length_sort])]
  ext x; simp

/-- Every blockage `b ∈ blockages` either lies in `assocBlockages C` for a unique unblocked
component `C`, or forms an isolated unit `RefGraftUnit.blocked b`. -/
lemma refGraft_blockage_owner_unit {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    {b : V} (hb : b ∈ blockages G VG D Tpref X) :
    (∃ C, RefGraftUnit.unblocked C ∈ refGraftUnits G VG D Tpref X ∧
      b ∈ assocBlockages G VG D Tpref X C) ∨
    RefGraftUnit.blocked b ∈ refGraftUnits G VG D Tpref X := by
  by_cases hadh : D.adhesion b ⊆ X
  · right
    simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    exact Or.inr ⟨b, ⟨hb, hadh⟩, rfl⟩
  · left
    rw [Finset.not_subset] at hadh
    obtain ⟨w, hwA, hwNX⟩ := hadh
    have hwVG : w ∈ VG := hD.1 b (D.adhesion_subset_bag b hwA)
    have hwE : w ∈ exploredVertices G VG D Tpref X := adhesion_subset_exploredVertices hpref hne X hb hwA
    obtain ⟨C, hC_col, hwC⟩ := exists_collectedComp_of_mem_sdiff hD hpref hne hmin (Finset.mem_sdiff.mpr ⟨hwVG, hwNX⟩)
    have hunb : IsUnblocked G VG D Tpref X C := ⟨w, hwC, hwE⟩
    refine ⟨C, ?_, ?_⟩
    · simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inl ⟨C, ⟨hC_col, hunb⟩, rfl⟩
    · simp only [assocBlockages, hunb, ↓reduceIte, Finset.mem_filter]
      exact ⟨hb, ⟨w, Finset.mem_inter.mpr ⟨hwC, D.adhesion_subset_bag b hwA⟩⟩⟩

/-- Mapping a weighted `LTree` along a weight-preserving function `f : α → β` yields
`refGraftWeightedLTree` on `xs.map f`. -/
lemma refGraftWeightedLTree_map {α β : Type*} (wA : α → ℕ) (wB : β → ℕ) (f : α → β)
    (xs : List α) (hne : xs ≠ []) (hw : ∀ a ∈ xs, wB (f a) = wA a) :
    (refGraftWeightedLTree wA xs hne).map f =
      refGraftWeightedLTree wB (xs.map f) (by simp [hne]) := by
  have hQ : ((xs.map f).map wB).sum = (xs.map wA).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun a ha => hw a ha
  unfold refGraftWeightedLTree
  dsimp only []
  rw [List.length_map, hQ]
  wr_set Q := (xs.map wA).sum
  wr_set Ck := LTree.ceilLog2 xs.length
  wr_set GA : ℕ → List α := fun i => xs.filter fun a => decide (refGraftCappedBucket xs.length Q (wA a) = i)
  wr_set GB : ℕ → List β := fun i => (xs.map f).filter fun b => decide (refGraftCappedBucket xs.length Q (wB b) = i)
  have hGB_eq : ∀ i, GB i = (GA i).map f := fun i => by
    dsimp only [GA, GB]
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun a ha => by simp [Function.comp, hw a ha]
  wr_set tsA := (List.range (Ck + 1)).filterMap fun i =>
    if h : GA i = [] then none else some (refGraftHeapLTree (GA i) h)
  wr_set tsB := (List.range (Ck + 1)).filterMap fun i =>
    if h : GB i = [] then none else some (refGraftHeapLTree (GB i) h)
  have hts_map : tsA.map (LTree.map f) = tsB := by
    dsimp only [tsA, tsB]
    rw [List.map_filterMap]
    refine List.filterMap_congr fun i _ => ?_
    by_cases h0 : GA i = []
    · have h0' : GB i = [] := by rw [hGB_eq i, h0]; rfl
      simp only [h0, h0', ↓reduceDIte, Option.map_none]
    · have h0' : GB i ≠ [] := by rw [hGB_eq i]; exact fun h => h0 (List.map_eq_nil_iff.mp h)
      simp only [h0, h0', ↓reduceDIte, Option.map_some]
      congr 1
      rw [refGraftHeapLTree_map]
      have hcongr : ∀ (l1 l2 : List β) (h1 : l1 ≠ []) (h2 : l2 ≠ []), l1 = l2 →
          refGraftHeapLTree l1 h1 = refGraftHeapLTree l2 h2 := by
        intro l1 l2 h1 h2 heq; subst heq; rfl
      exact hcongr _ _ _ _ (hGB_eq i).symm
  by_cases hneA : tsA = []
  · have hneB : tsB = [] := by rw [← hts_map, hneA]; rfl
    rw [dite_eq_left hneA, dite_eq_left hneB]
    simp only [LTree.map, List.head_map]
  · have hneB : tsB ≠ [] := fun h => hneA (List.map_eq_nil_iff.mp (hts_map.trans h))
    rw [dite_eq_right hneA, dite_eq_right hneB, refGraftJoinSpine_map]
    have hcongr : ∀ (l1 l2 : List (LTree β)) (h1 : l1 ≠ []) (h2 : l2 ≠ []), l1 = l2 →
        refGraftJoinSpine l1 h1 = refGraftJoinSpine l2 h2 := by
      intro l1 l2 h1 h2 heq; subst heq; rfl
    exact hcongr _ _ _ _ hts_map

end RefGraftLocalTDBundle

/-! ## Section 2: Per-Unit `RefGraftBTreeReal` & Disjointness -/

section RefGraftUnitRealSec

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Node set in `RefGraftLocV` belonging to unit `cid < p1.numComps`. -/
noncomputable def refGraftUnitLocSet {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {X : Finset ℕ}
    {n B cap nTot nBlk maxNodes mX kNew : ℕ} {nid : V → ℕ} {blkL : List ℕ}
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1)
    (hmX_cn_le : mX + cn.nCN ≤ kNew) (cid : ℕ) (hcid : cid < p1.numComps) :
    Finset (RefGraftLocV G VG AT.toRootedTD Tpref X kNew) :=
  match (p1.eUnit ⟨cid, hcid⟩).1 with
  | RefGraftUnit.unblocked C =>
    ((Finset.range cn.nCN).filter fun e => cn.ownerCid e = cid).attach.image
      (fun ⟨e, he⟩ => Sum.inl ⟨mX + e, by have := Finset.mem_range.mp (Finset.mem_filter.mp he).1; wr_omega⟩) ∪
    Finset.univ.filter (fun v =>
      match v with
      | Sum.inl _ => False
      | Sum.inr x => ∃ b ∈ assocBlockages G VG AT.toRootedTD Tpref X C, AT.tree.Ancestor b x.1)
  | RefGraftUnit.blocked b =>
    Finset.univ.filter (fun v =>
      match v with
      | Sum.inl _ => False
      | Sum.inr x => AT.tree.Ancestor b x.1)

/-- Root node in `RefGraftLocV` of unit `cid < p1.numComps`. -/
noncomputable def refGraftUnitLocRoot {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {X : Finset ℕ}
    {n B cap nTot nBlk maxNodes mX S_base localCap kNew : ℕ} {nid : V → ℕ} {blkL : List ℕ}
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1)
    (p2b : RefGraftPhase2bOut G VG AT Tpref X n B cap nTot nBlk maxNodes mX S_base localCap nid blkL p1 cn)
    (hmX_cn_le : mX + cn.nCN ≤ kNew) (cid : ℕ) (hcid : cid < p1.numComps) :
    RefGraftLocV G VG AT.toRootedTD Tpref X kNew :=
  if hu : p1.isUnb.getD cid 0 = 1 then
    have hC_ex := (p1.hisUnb_iff cid hcid).mp hu
    have hr := (p2b.hroot_unb cid hcid hC_ex.choose hC_ex.choose_spec).1
    have he_lt := cn.hchain_lt cid hcid (cn.compCount.getD cid 0 - 1)
      (by have := cn.hunb_pos cid hcid hC_ex.choose hC_ex.choose_spec; wr_omega)
    Sum.inl ⟨p2b.unitRoot.getD cid 0, by rw [hr]; wr_omega⟩
  else
    have hb_ex := (p1.hisUnb_zero_iff cid hcid).mp ((p1.hisUnb_bool cid hcid).resolve_left hu)
    have hb_mem : hb_ex.choose ∈ blockages G VG AT.toRootedTD Tpref X := by
      have hm := (p1.eUnit ⟨cid, hcid⟩).2
      rw [hb_ex.choose_spec.1] at hm
      simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm
      rcases hm with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩
      · cases hEq
      · cases hEq; exact hb'.1
    Sum.inr ⟨hb_ex.choose, hb_ex.choose, hb_mem, AT.tree.ancestor_refl _⟩

/-- Distinct units `c₁ ≠ c₂` have disjoint node sets `refGraftUnitLocSet`. -/
lemma refGraftUnitLocSet_disjoint
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {X : Finset ℕ}
    {n B cap nTot nBlk maxNodes mX kNew : ℕ} {nid : V → ℕ} {blkL : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1)
    (hmX_cn_le : mX + cn.nCN ≤ kNew)
    {c1 c2 : ℕ} (h1 : c1 < p1.numComps) (h2 : c2 < p1.numComps) (hne12 : c1 ≠ c2) :
    Disjoint (refGraftUnitLocSet p1 cn hmX_cn_le c1 h1) (refGraftUnitLocSet p1 cn hmX_cn_le c2 h2) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  dsimp only [refGraftUnitLocSet] at hv1 hv2
  have hunit_ne : (p1.eUnit ⟨c1, h1⟩).1 ≠ (p1.eUnit ⟨c2, h2⟩).1 := fun h =>
    hne12 (congrArg Fin.val (p1.eUnit.injective (Subtype.ext h)))
  have hblk_uniq : ∀ (C1 C2 : Finset ℕ) (b : V),
      RefGraftUnit.unblocked C1 ∈ refGraftUnits G VG AT.toRootedTD Tpref X →
      RefGraftUnit.unblocked C2 ∈ refGraftUnits G VG AT.toRootedTD Tpref X →
      b ∈ assocBlockages G VG AT.toRootedTD Tpref X C1 →
      b ∈ assocBlockages G VG AT.toRootedTD Tpref X C2 → C1 = C2 := by
    intro C1 C2 b hm1 hm2 ha1 ha2
    have h1' : C1 ∈ collectedComps G VG AT.toRootedTD Tpref X ∧ IsUnblocked G VG AT.toRootedTD Tpref X C1 := by
      simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm1
      rcases hm1 with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
      · cases hEq
    have h2' : C2 ∈ collectedComps G VG AT.toRootedTD Tpref X ∧ IsUnblocked G VG AT.toRootedTD Tpref X C2 := by
      simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm2
      rcases hm2 with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
      · cases hEq
    have hcol1 := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp h1'.1
    have hcol2 := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp h2'.1
    have hsub1 := (assocBlockages_spec hAT.1 hpref hne hmin hcol1 h1'.2 ha1).2.1
    have hsub2 := (assocBlockages_spec hAT.1 hpref hne hmin hcol2 h2'.2 ha2).2.1
    by_contra hneC
    have hdisj := collectedComps_disjoint hAT.1 hpref hne hmin hcol1 hcol2 hneC
    rcases hcol1 with ⟨hC1ne, K1, hK1sub, _, hK1c, hK1m, hK1p⟩
    rcases hcol2 with ⟨hC2ne, K2, hK2sub, _, hK2c, hK2m, hK2p⟩
    have hb1K : Sum.inr b ∈ K1 :=
      (refGraft_assocBlockages_iff_mem_K hAT.1 hpref hne hmin hK1sub hK1c hK1m hK1p hC1ne h1'.2 b).mp ha1
    have hb2K : Sum.inr b ∈ K2 :=
      (refGraft_assocBlockages_iff_mem_K hAT.1 hpref hne hmin hK2sub hK2c hK2m hK2p hC2ne h2'.2 b).mp ha2
    have hsub_of_conn : ∀ (A B : Finset (ℕ ⊕ V)),
        A ⊆ explorationMinusX G VG AT.toRootedTD Tpref X →
        ((explorationGraph G VG AT.toRootedTD Tpref X).induce (A : Set (ℕ ⊕ V))).Connected →
        (∀ u ∈ B, ∀ v ∈ explorationMinusX G VG AT.toRootedTD Tpref X,
          (explorationGraph G VG AT.toRootedTD Tpref X).Adj u v → v ∈ B) →
        Sum.inr b ∈ A → Sum.inr b ∈ B → A ⊆ B := by
      intro A B hAsub hAc hBm hrA hrB x hxA
      obtain ⟨w⟩ := hAc ⟨Sum.inr b, hrA⟩ ⟨x, hxA⟩
      have hwalk : ∀ {p q : (A : Set (ℕ ⊕ V))},
          ((explorationGraph G VG AT.toRootedTD Tpref X).induce (A : Set (ℕ ⊕ V))).Walk p q →
          p.1 ∈ B → q.1 ∈ B := by
        intro p q w'
        induction w' with
        | nil => exact id
        | cons hadj _ ih => intro hpB; exact ih (hBm _ hpB _ (hAsub (Subtype.property _)) hadj)
      exact hwalk w hrB
    have hKeq : K1 = K2 := Finset.Subset.antisymm
      (hsub_of_conn K1 K2 hK1sub hK1c hK2m hb1K hb2K)
      (hsub_of_conn K2 K1 hK2sub hK2c hK1m hb2K hb1K)
    exact hneC (by ext z; rw [hK1p, hK2p, hKeq])
  cases hu1 : (p1.eUnit ⟨c1, h1⟩).1 with
  | unblocked C1 =>
    rw [hu1] at hv1
    cases hu2 : (p1.eUnit ⟨c2, h2⟩).1 with
    | unblocked C2 =>
      rw [hu2] at hv2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv1 hv2
      rcases hv1 with ⟨⟨e1, he1⟩, rfl⟩ | hR1 <;> rcases hv2 with ⟨⟨e2, he2⟩, hEq⟩ | hR2
      · simp only [Sum.inl.injEq, Fin.mk.injEq] at hEq
        have he_eq : e1 = e2 := by wr_omega
        have ho1 := (Finset.mem_filter.mp he1).2
        have ho2 := (Finset.mem_filter.mp he2).2
        exact hne12 (ho1.symm.trans (he_eq ▸ ho2))
      · exact hR2
      · subst hEq; exact hR1
      · cases v with
        | inl _ => exact hR1
        | inr x =>
          obtain ⟨b1, hb1, ha1⟩ := hR1
          obtain ⟨b2, hb2, ha2⟩ := hR2
          have hb1B : b1 ∈ blockages G VG AT.toRootedTD Tpref X := by
            have hm1 := (p1.eUnit ⟨c1, h1⟩).2; rw [hu1] at hm1
            have hunb1 : IsUnblocked G VG AT.toRootedTD Tpref X C1 := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm1
              rcases hm1 with ⟨_, hC', hE⟩ | ⟨_, _, hE⟩; · cases hE; exact hC'.2
              · cases hE
            have : b1 ∈ blockages G VG AT.toRootedTD Tpref X ∧ (C1 ∩ AT.bag b1).Nonempty := by
              simpa [assocBlockages, hunb1] using hb1
            exact this.1
          have hb2B : b2 ∈ blockages G VG AT.toRootedTD Tpref X := by
            have hm2 := (p1.eUnit ⟨c2, h2⟩).2; rw [hu2] at hm2
            have hunb2 : IsUnblocked G VG AT.toRootedTD Tpref X C2 := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm2
              rcases hm2 with ⟨_, hC', hE⟩ | ⟨_, _, hE⟩; · cases hE; exact hC'.2
              · cases hE
            have : b2 ∈ blockages G VG AT.toRootedTD Tpref X ∧ (C2 ∩ AT.bag b2).Nonempty := by
              simpa [assocBlockages, hunb2] using hb2
            exact this.1
          have hbeq := refGraft_blockages_eq_of_common_desc hpref hne hb1B hb2B ha1 ha2
          subst hbeq
          have hCeq := hblk_uniq C1 C2 b1 (hu1 ▸ (p1.eUnit ⟨c1, h1⟩).2) (hu2 ▸ (p1.eUnit ⟨c2, h2⟩).2) hb1 hb2
          exact hunit_ne (by rw [hu1, hu2, hCeq])
    | blocked b2 =>
      rw [hu2] at hv2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv1 hv2
      cases v with
      | inl _ => exact hv2
      | inr x =>
        rcases hv1 with ⟨_, hEq⟩ | ⟨b1, hb1, ha1⟩
        · cases hEq
        · have hm1 := (p1.eUnit ⟨c1, h1⟩).2; rw [hu1] at hm1
          have h1' : C1 ∈ collectedComps G VG AT.toRootedTD Tpref X ∧ IsUnblocked G VG AT.toRootedTD Tpref X C1 := by
            simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm1
            rcases hm1 with ⟨_, hC', hE⟩ | ⟨_, _, hE⟩; · cases hE; exact hC'
            · cases hE
          have hcol1 := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp h1'.1
          have hb1B := (assocBlockages_spec hAT.1 hpref hne hmin hcol1 h1'.2 hb1).1
          have hm2 := (p1.eUnit ⟨c2, h2⟩).2; rw [hu2] at hm2
          have h2' : b2 ∈ blockages G VG AT.toRootedTD Tpref X ∧ AT.toRootedTD.adhesion b2 ⊆ X := by
            simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm2
            rcases hm2 with ⟨_, _, hE⟩ | ⟨_, hb', hE⟩; · cases hE
            · cases hE; exact hb'
          have hbeq := refGraft_blockages_eq_of_common_desc hpref hne hb1B h2'.1 ha1 hv2
          subst hbeq
          have ha1' : b1 ∈ blockages G VG AT.toRootedTD Tpref X ∧ (C1 ∩ AT.bag b1).Nonempty := by
            simpa [assocBlockages, h1'.2] using hb1
          obtain ⟨u, hu⟩ := ha1'.2; obtain ⟨huC, hub⟩ := Finset.mem_inter.mp hu
          have huNX : u ∉ X := (Finset.mem_sdiff.mp (hcol1.subset_vg_sdiff_X hAT.1 hpref hne hmin huC)).2
          have huComp : u ∈ AT.toRootedTD.component b1 := (AT.toRootedTD.mem_component_iff).mpr
            ⟨⟨b1, AT.tree.ancestor_refl b1, hub⟩, fun ha => huNX (h2'.2 ha)⟩
          have hdisj := refGraftUnits_disjoint_verts hAT.1 hpref hne hmin
            (p1.eUnit ⟨c1, h1⟩).2 (p1.eUnit ⟨c2, h2⟩).2 hunit_ne
          rw [hu1, hu2] at hdisj
          exact Finset.disjoint_left.mp hdisj huC huComp
  | blocked b1 =>
    rw [hu1] at hv1
    cases hu2 : (p1.eUnit ⟨c2, h2⟩).1 with
    | unblocked C2 =>
      rw [hu2] at hv2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv1 hv2
      cases v with
      | inl _ => exact hv1
      | inr x =>
        rcases hv2 with ⟨_, hEq⟩ | ⟨b2, hb2, ha2⟩
        · cases hEq
        · have hm2 := (p1.eUnit ⟨c2, h2⟩).2; rw [hu2] at hm2
          have h2' : C2 ∈ collectedComps G VG AT.toRootedTD Tpref X ∧ IsUnblocked G VG AT.toRootedTD Tpref X C2 := by
            simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm2
            rcases hm2 with ⟨_, hC', hE⟩ | ⟨_, _, hE⟩; · cases hE; exact hC'
            · cases hE
          have hcol2 := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp h2'.1
          have hb2B := (assocBlockages_spec hAT.1 hpref hne hmin hcol2 h2'.2 hb2).1
          have hm1 := (p1.eUnit ⟨c1, h1⟩).2; rw [hu1] at hm1
          have h1' : b1 ∈ blockages G VG AT.toRootedTD Tpref X ∧ AT.toRootedTD.adhesion b1 ⊆ X := by
            simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm1
            rcases hm1 with ⟨_, _, hE⟩ | ⟨_, hb', hE⟩; · cases hE
            · cases hE; exact hb'
          have hbeq := refGraft_blockages_eq_of_common_desc hpref hne h1'.1 hb2B hv1 ha2
          subst hbeq
          have ha2' : b1 ∈ blockages G VG AT.toRootedTD Tpref X ∧ (C2 ∩ AT.bag b1).Nonempty := by
            simpa [assocBlockages, h2'.2] using hb2
          obtain ⟨u, hu⟩ := ha2'.2; obtain ⟨huC, hub⟩ := Finset.mem_inter.mp hu
          have huNX : u ∉ X := (Finset.mem_sdiff.mp (hcol2.subset_vg_sdiff_X hAT.1 hpref hne hmin huC)).2
          have huComp : u ∈ AT.toRootedTD.component b1 := (AT.toRootedTD.mem_component_iff).mpr
            ⟨⟨b1, AT.tree.ancestor_refl b1, hub⟩, fun ha => huNX (h1'.2 ha)⟩
          have hdisj := refGraftUnits_disjoint_verts hAT.1 hpref hne hmin
            (p1.eUnit ⟨c1, h1⟩).2 (p1.eUnit ⟨c2, h2⟩).2 hunit_ne
          rw [hu1, hu2] at hdisj
          exact Finset.disjoint_left.mp hdisj huComp huC
    | blocked b2 =>
      rw [hu2] at hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      cases v with
      | inl _ => exact hv1
      | inr x =>
        have hm1 := (p1.eUnit ⟨c1, h1⟩).2; rw [hu1] at hm1
        have hm2 := (p1.eUnit ⟨c2, h2⟩).2; rw [hu2] at hm2
        have hb1B : b1 ∈ blockages G VG AT.toRootedTD Tpref X := by
          simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm1
          rcases hm1 with ⟨_, _, hE⟩ | ⟨_, hb', hE⟩; · cases hE
          · cases hE; exact hb'.1
        have hb2B : b2 ∈ blockages G VG AT.toRootedTD Tpref X := by
          simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm2
          rcases hm2 with ⟨_, _, hE⟩ | ⟨_, hb', hE⟩; · cases hE
          · cases hE; exact hb'.1
        have hbeq := refGraft_blockages_eq_of_common_desc hpref hne hb1B hb2B hv1 hv2
        exact hunit_ne (by rw [hu1, hu2, hbeq])

/-- Per-unit `RefGraftBTreeReal` realization: given any `parLoc`/`bagLoc` agreeing with `p2b`
on component-tree nodes `mX .. mX + cn.nCN - 1` and blockage sentinels `S_base .. S_base + nBlk - 1`,
every unit `cid < p1.numComps` realizes `refGraftUnitBTree` on `refGraftUnitLocSet`. -/
lemma refGraft_unit_real
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {X : Finset ℕ}
    {n B cap nTot nBlk maxNodes mX S_base localCap kNew : ℕ}
    {nid : V → ℕ} {blkL : List ℕ}
    {parLoc : RefGraftLocV G VG AT.toRootedTD Tpref X kNew → Option (RefGraftLocV G VG AT.toRootedTD Tpref X kNew)}
    {bagLoc : RefGraftLocV G VG AT.toRootedTD Tpref X kNew → Finset ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hnid_inj : Function.Injective nid)
    (hblkL_len : nBlk ≤ blkL.length)
    (hblkL_mem : ∀ s, s ∈ blkL.take nBlk ↔ ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, nid b = s)
    (_hmX_pos : 0 < mX) (hkNew_le : kNew ≤ S_base)
    (hlocalCap : localCap = S_base + nBlk)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1)
    (p2b : RefGraftPhase2bOut G VG AT Tpref X n B cap nTot nBlk maxNodes mX S_base localCap nid blkL p1 cn)
    (hmX_cn_le : mX + cn.nCN ≤ kNew)
    (locPar : List ℕ)
    (hpar_cn_eq : ∀ e < cn.nCN,
      (∀ cid < p1.numComps, mX + e ≠ p2b.unitRoot.getD cid 0) →
      locPar.getD (mX + e) localCap = p2b.locPar.getD (mX + e) localCap)
    (hpar_blk_eq : ∀ bIdx < nBlk,
      (∀ cid < p1.numComps, S_base + bIdx ≠ p2b.unitRoot.getD cid 0) →
      locPar.getD (S_base + bIdx) localCap = p2b.locPar.getD (S_base + bIdx) localCap)
    (hparLoc_inl : ∀ u : Fin kNew, ∀ p : Fin kNew, locPar.getD u.1 localCap = p.1 →
      parLoc (Sum.inl u) = some (Sum.inl p))
    (hparLoc_blk : ∀ (b : V) (hb : b ∈ blockages G VG AT.toRootedTD Tpref X) (bIdx : ℕ),
      bIdx < nBlk → blkL.getD bIdx 0 = nid b →
      ∀ p : Fin kNew, locPar.getD (S_base + bIdx) localCap = p.1 →
        parLoc (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩) = some (Sum.inl p))
    (hparLoc_nonblk : ∀ x : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
      x.1 ∉ blockages G VG AT.toRootedTD Tpref X →
      ∃ q : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
        AT.tree.parent x.1 = some q.1 ∧ parLoc (Sum.inr x) = some (Sum.inr q))
    (hbagLoc_cn : ∀ cid (hcid : cid < p1.numComps) (C : Finset ℕ),
      (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
      ∀ k (hk : k < cn.compCount.getD cid 0),
        let e := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
        ∀ t : V, cn.cnNode.getD e 0 = nid t →
          bagLoc (Sum.inl ⟨mX + e, by have := cn.hchain_lt cid hcid k hk; wr_omega⟩) =
            compBag G VG AT.toRootedTD Tpref X C t)
    (hbagLoc_inr : ∀ x : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
      bagLoc (Sum.inr x) = AT.bag x.1) :
    ∀ (cid : ℕ) (hcid : cid < p1.numComps) (p : Fin kNew),
      locPar.getD (p2b.unitRoot.getD cid 0) localCap = p.1 →
      RefGraftBTreeReal parLoc bagLoc
        (refGraftUnitBTree hAT.1 hbin hpref hne hmin (p1.eUnit ⟨cid, hcid⟩).1)
        (refGraftUnitLocRoot p1 cn p2b hmX_cn_le cid hcid)
        (some (Sum.inl p))
        (refGraftUnitLocSet p1 cn hmX_cn_le cid hcid) := by
  let D := AT.toRootedTD
  have hblk_idx_ex : ∀ b ∈ blockages G VG D Tpref X, ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid b := fun b hb => by
    have hmem : nid b ∈ blkL.take nBlk := (hblkL_mem (nid b)).mpr ⟨b, hb, rfl⟩
    rw [List.mem_iff_getElem] at hmem; obtain ⟨i, hi, heq⟩ := hmem
    rw [List.length_take] at hi
    refine ⟨i, by wr_omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; rwa [List.getElem_take] at heq
  have hnTot_le : nTot ≤ p1.expOrd.length := by
    by_contra hlt; push Not at hlt
    have hcard : (p1.expOrd.take nTot).length = nTot := by
      have htoF : (p1.expOrd.take nTot).toFinset = (exploration G VG D Tpref X).image nid := by
        ext s; rw [List.mem_toFinset, Finset.mem_image, p1.hexp_mem]
      rw [← List.toFinset_card_of_nodup p1.hexp_nd, htoF, Finset.card_image_of_injective _ hnid_inj, p1.hnTot]
    rw [List.length_take] at hcard; wr_omega
  intro cid hcid p hpar_r
  rcases p1.hisUnb_bool cid hcid with hu | hb
  · obtain ⟨C, hC⟩ := (p1.hisUnb_iff cid hcid).mp hu
    have hC_mem : C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C := by
      have hm := (p1.eUnit ⟨cid, hcid⟩).2; rw [hC] at hm
      simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm
      rcases hm with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
      · cases hEq
    have hcol := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp hC_mem.1
    wr_set DC := compTD hAT.1 hpref hne hmin hcol
    have hnode_mem : ∀ t : { t : V // t ∈ compNodes G VG D Tpref X C },
        (t.1 ∈ exploration G VG D Tpref X ∧
          ∃ k < cn.compCount.getD cid 0, cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k) 0 = nid t.1) ∨
        (t.1 ∉ exploration G VG D Tpref X ∧
          ∃ b ∈ assocBlockages G VG D Tpref X C, AT.tree.Ancestor b t.1) := by
      intro t; have ht := t.2
      dsimp only [compNodes] at ht
      simp only [hC_mem.2, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at ht
      rcases ht with ⟨htE, hne_Ct⟩ | ⟨b, hbA, htb⟩
      · exact Or.inl ⟨htE, (cn.hunb_chain_iff cid hcid C hC t.1).mpr ⟨htE, hne_Ct⟩⟩
      · have hbB := (assocBlockages_spec hAT.1 hpref hne hmin hcol hC_mem.2 hbA).1
        have hanc := (AT.tree.mem_subtree_iff).mp htb
        exact Or.inr ⟨fun htE => (mem_exploration_iff.mp htE) b hanc (mem_blockages_iff.mp hbB), b, hbA, hanc⟩
    let fC : { t : V // t ∈ compNodes G VG D Tpref X C } → RefGraftLocV G VG D Tpref X kNew := fun t =>
      if htE : t.1 ∈ exploration G VG D Tpref X then
        have hex := (hnode_mem t).elim And.right (fun h => absurd htE h.1)
        let e := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) hex.choose
        Sum.inl ⟨mX + e, by have := cn.hchain_lt cid hcid hex.choose hex.choose_spec.1; wr_omega⟩
      else
        have hex := (hnode_mem t).elim (fun h => absurd h.1 htE) And.right
        Sum.inr ⟨t.1, hex.choose, (assocBlockages_spec hAT.1 hpref hne hmin hcol hC_mem.2 hex.choose_spec.1).1,
          hex.choose_spec.2⟩
    have hnode_inj_cid : ∀ k1 < cn.compCount.getD cid 0, ∀ k2 < cn.compCount.getD cid 0,
        cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k1) 0 =
          cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k2) 0 → k1 = k2 := by
      intro k1 h1 k2 h2 heq; by_contra hne12
      have he1 := cn.hchain_expIdx_lt _ (cn.hchain_lt cid hcid k1 h1)
      have he2 := cn.hchain_expIdx_lt _ (cn.hchain_lt cid hcid k2 h2)
      have hg1 : (p1.expOrd.take nTot)[cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k1)]'(by rw [List.length_take]; wr_omega) =
          cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k1) 0 := by
        rw [List.getElem_take, ← List.getD_eq_getElem _ _ (by wr_omega), he1.2]
      have hg2 : (p1.expOrd.take nTot)[cn.expIdxOf (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k2)]'(by rw [List.length_take]; wr_omega) =
          cn.cnNode.getD (refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k2) 0 := by
        rw [List.getElem_take, ← List.getD_eq_getElem _ _ (by wr_omega), he2.2]
      have hexp_eq := (List.Nodup.getElem_inj_iff p1.hexp_nd).mp (hg1.trans (heq.trans hg2.symm))
      rcases Nat.lt_or_gt_of_ne hne12 with hlt | hgt
      · have := cn.hchain_strictDec cid hcid k1 k2 hlt h2; wr_omega
      · have := cn.hchain_strictDec cid hcid k2 k1 hgt h1; wr_omega
    have hrealC := RefGraftBTreeReal.of_rootedTDToBTree (par := parLoc) (bag := bagLoc)
      DC (compTree_isBinary hAT.1 hbin hpref hne hmin hcol) (fun _ => none) fC
      (fun _ => Sum.inl ⟨0, by wr_omega⟩) (fun _ => ∅) DC.tree.root
      (fun x _ y _ hxy => by
        dsimp only [fC] at hxy
        by_cases hx : x.1 ∈ exploration G VG D Tpref X <;> by_cases hy : y.1 ∈ exploration G VG D Tpref X
        · simp only [hx, hy, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at hxy
          wr_set hexX := (hnode_mem x).elim And.right (fun h => absurd hx h.1)
          wr_set hexY := (hnode_mem y).elim And.right (fun h => absurd hy h.1)
          have he_eq : refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) hexX.choose =
              refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) hexY.choose := by wr_omega
          exact Subtype.ext (hnid_inj (hexX.choose_spec.2.symm.trans (by rw [he_eq]; exact hexY.choose_spec.2)))
        · simp only [hx, hy, ↓reduceDIte] at hxy; cases hxy
        · simp only [hx, hy, ↓reduceDIte] at hxy; cases hxy
        · simp only [hx, hy, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at hxy; exact Subtype.ext hxy)
      (fun w _ => by
        dsimp only [fC, DC, compTD]
        by_cases hw : w.1 ∈ exploration G VG D Tpref X
        · simp only [hw, ↓reduceDIte]
          wr_set hex := (hnode_mem w).elim And.right (fun h => absurd hw h.1)
          exact hbagLoc_cn cid hcid C hC hex.choose hex.choose_spec.1 w.1 hex.choose_spec.2
        · simp only [hw, ↓reduceDIte]; rw [hbagLoc_inr]
          unfold compBag; exact (ite_eq_right (fun h => absurd h.2 hw)).symm)
      (fun w _ pW _ hpw => by
        have hpw_spec : w.1 ≠ homeBag G VG D Tpref X C ∧ AT.tree.parent w.1 = some pW.1 := by
          dsimp only [DC, compTD, compTree] at hpw
          by_cases hwr : w.1 = homeBag G VG AT.toRootedTD Tpref X C
          · simp only [hwr, ↓reduceDIte] at hpw; cases hpw
          · simp only [hwr, ↓reduceDIte] at hpw
            split at hpw
            · cases hpw
            · rename_i q hpar
              have hpu : q = pW.1 := congrArg Subtype.val (Option.some.inj hpw)
              exact ⟨hwr, hpu ▸ hpar⟩
        by_cases hw : w.1 ∈ exploration G VG D Tpref X
        · have hpE : pW.1 ∈ exploration G VG D Tpref X :=
            D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) hw (D.tree.ancestor_of_parent hpw_spec.2)
          dsimp only [fC]; simp only [hw, hpE, ↓reduceDIte]
          wr_set hexW := (hnode_mem w).elim And.right (fun h => absurd hw h.1)
          wr_set hexP := (hnode_mem pW).elim And.right (fun h => absurd hpE h.1)
          wr_set eW := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) hexW.choose
          wr_set eP := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) hexP.choose
          have heW_lt : eW < cn.nCN := cn.hchain_lt cid hcid hexW.choose hexW.choose_spec.1
          have heP_lt : eP < cn.nCN := cn.hchain_lt cid hcid hexP.choose hexP.choose_spec.1
          obtain ⟨kp, hkp_lt, hkp_nid, hkp_par⟩ :=
            (p2b.hnode_par cid hcid C hC hexW.choose hexW.choose_spec.1 w.1 hexW.choose_spec.2).2 pW.1 hpw_spec.2 hpw_spec.1
          have hkp_eq : kp = hexP.choose :=
            hnode_inj_cid kp hkp_lt hexP.choose hexP.choose_spec.1 (hkp_nid.trans hexP.choose_spec.2.symm)
          subst hkp_eq
          have heW_nr : ∀ c' < p1.numComps, mX + eW ≠ p2b.unitRoot.getD c' 0 := by
            intro c' hc' heq
            rcases p1.hisUnb_bool c' hc' with hu' | hb'
            · obtain ⟨C', hC'⟩ := (p1.hisUnb_iff c' hc').mp hu'
              have hr' := p2b.hroot_unb c' hc' C' hC'
              have he'_eq : refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) hexW.choose =
                  refGraftChainAt cn.cnNext (cn.compHead.getD c' 0) (cn.compCount.getD c' 0 - 1) := by
                rw [hr'.1] at heq; dsimp only [eW] at heq; wr_omega
              have hcid_eq : cid = c' := by
                have ho1 := cn.hchain_owner cid hcid hexW.choose hexW.choose_spec.1
                have ho2 := cn.hchain_owner c' hc' (cn.compCount.getD c' 0 - 1) (by have := cn.hunb_pos c' hc' C' hC'; wr_omega)
                rw [← ho1, he'_eq, ho2]
              subst hcid_eq
              have hCeq : C = C' := by have := hC.symm.trans hC'; cases this; rfl
              subst hCeq
              exact hpw_spec.1 (hnid_inj (hexW.choose_spec.2.symm.trans (by rw [he'_eq]; exact hr'.2.1)))
            · obtain ⟨b', hb'_eq, hbIdx', hbEq', _⟩ := (p1.hisUnb_zero_iff c' hc').mp hb'
              rw [(p2b.hroot_blk c' hc' b' hb'_eq _ hbIdx' hbEq').1] at heq; wr_omega
          exact hparLoc_inl ⟨mX + eW, by wr_omega⟩ ⟨mX + eP, by wr_omega⟩
            ((hpar_cn_eq eW heW_lt heW_nr).trans hkp_par)
        · dsimp only [fC]; simp only [hw, ↓reduceDIte]
          by_cases hwb : w.1 ∈ blockages G VG D Tpref X
          · have hpE : pW.1 ∈ exploration G VG D Tpref X := by
              have hApp := (D.tree.mem_appendices_iff).mp ((appendices_exploration_eq_blockages G VG hpref hne X) ▸ hwb)
              obtain ⟨p', hp'E, hp'w⟩ := hApp.2; rw [hp'w] at hpw_spec; cases hpw_spec.2; exact hp'E
            simp only [hpE, ↓reduceDIte]
            obtain ⟨bIdx, hbIdx, hbEq⟩ := hblk_idx_ex w.1 hwb
            wr_set hexP := (hnode_mem pW).elim And.right (fun h => absurd hpE h.1)
            wr_set eP := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) hexP.choose
            have heP_lt : eP < cn.nCN := cn.hchain_lt cid hcid hexP.choose hexP.choose_spec.1
            have hb_assoc : w.1 ∈ assocBlockages G VG D Tpref X C := by
              obtain ⟨b', hb'A, hanc'⟩ := (hnode_mem w).elim (fun h => absurd h.1 hw) And.right
              have hb'B := (assocBlockages_spec hAT.1 hpref hne hmin hcol hC_mem.2 hb'A).1
              exact (refGraft_blockages_eq_of_common_desc hpref hne hb'B hwb hanc' (AT.tree.ancestor_refl w.1)) ▸ hb'A
            have hb_nr : ∀ c' < p1.numComps, S_base + bIdx ≠ p2b.unitRoot.getD c' 0 := by
              intro c' hc' heq
              rcases p1.hisUnb_bool c' hc' with hu' | hb'
              · obtain ⟨C', hC'⟩ := (p1.hisUnb_iff c' hc').mp hu'
                have hr' := (p2b.hroot_unb c' hc' C' hC').1
                have he' := cn.hchain_lt c' hc' (cn.compCount.getD c' 0 - 1) (by have := cn.hunb_pos c' hc' C' hC'; wr_omega)
                rw [hr'] at heq; wr_omega
              · obtain ⟨b', hb'_eq, hbIdx', hbEq', _⟩ := (p1.hisUnb_zero_iff c' hc').mp hb'
                have hr' := (p2b.hroot_blk c' hc' b' hb'_eq _ hbIdx' hbEq').1
                rw [hr'] at heq
                have hi_eq : bIdx = p1.blkOfCid.getD c' 0 := by wr_omega
                have hbw_eq : w.1 = b' := hnid_inj (hbEq.symm.trans (hi_eq ▸ hbEq'))
                subst hbw_eq
                have hm' := (p1.eUnit ⟨c', hc'⟩).2; rw [hb'_eq] at hm'
                have hadhX : D.adhesion w.1 ⊆ X := by
                  simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm'
                  rcases hm' with ⟨_, _, hE⟩ | ⟨_, hb'', hE⟩; · cases hE
                  · cases hE; exact hb''.2
                have ha' : w.1 ∈ blockages G VG D Tpref X ∧ (C ∩ AT.bag w.1).Nonempty := by
                  simpa [assocBlockages, hC_mem.2] using hb_assoc
                obtain ⟨v, hv⟩ := ha'.2; obtain ⟨hvC, hvb⟩ := Finset.mem_inter.mp hv
                have hvNX : v ∉ X := (Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hAT.1 hpref hne hmin hvC)).2
                have hvComp : v ∈ D.component w.1 := (D.mem_component_iff).mpr
                  ⟨⟨w.1, AT.tree.ancestor_refl w.1, hvb⟩, fun ha => hvNX (hadhX ha)⟩
                have hdisj := refGraftUnits_disjoint_verts hAT.1 hpref hne hmin
                  (p1.eUnit ⟨cid, hcid⟩).2 (p1.eUnit ⟨c', hc'⟩).2 (by rw [hC, hb'_eq]; intro h; cases h)
                rw [hC, hb'_eq] at hdisj
                exact Finset.disjoint_left.mp hdisj hvC hvComp
            have hp2b_par : p2b.locPar.getD (S_base + bIdx) localCap = mX + eP := by
              rcases p2b.hblk_par bIdx hbIdx w.1 hbEq with
                ⟨c', hc', C', hC', hbA', kp, hkp_lt, p', hp'b, hkp_nid, hpar_eq⟩ | ⟨c', hc', hb'_eq, _⟩
              · have hcid_eq : cid = c' :=
                  ((p1.hunb_blk_iff cid hcid C hC bIdx hbIdx w.1 hbEq).mp hb_assoc).symm.trans
                    ((p1.hunb_blk_iff c' hc' C' hC' bIdx hbIdx w.1 hbEq).mp hbA')
                subst hcid_eq
                have hp_eq : p' = pW.1 := Option.some.inj (hp'b.symm.trans hpw_spec.2)
                subst hp_eq
                have hkp_eq : kp = hexP.choose :=
                  hnode_inj_cid kp hkp_lt hexP.choose hexP.choose_spec.1 (hkp_nid.trans hexP.choose_spec.2.symm)
                rw [hkp_eq] at hpar_eq; exact hpar_eq
              · exact absurd (p2b.hroot_blk c' hc' w.1 hb'_eq bIdx hbIdx hbEq).1.symm (hb_nr c' hc')
            have heq_sub : (⟨w.1, _⟩ : { x : V // ∃ b ∈ blockages G VG D Tpref X, D.tree.Ancestor b x }) =
                ⟨w.1, w.1, hwb, AT.tree.ancestor_refl w.1⟩ := rfl
            rw [heq_sub]
            exact hparLoc_blk w.1 hwb bIdx hbIdx hbEq ⟨mX + eP, by wr_omega⟩
              ((hpar_blk_eq bIdx hbIdx hb_nr).trans hp2b_par)
          · have hpNE : pW.1 ∉ exploration G VG D Tpref X := by
              obtain ⟨b', hb'A, hanc'⟩ := (hnode_mem w).elim (fun h => absurd h.1 hw) And.right
              have hb'B := (assocBlockages_spec hAT.1 hpref hne hmin hcol hC_mem.2 hb'A).1
              have hanc_p := D.tree.ancestor_parent_of_ne hanc' (fun he => hwb (he.symm ▸ hb'B)) hpw_spec.2
              exact fun hpE => (mem_exploration_iff.mp hpE) b' hanc_p (mem_blockages_iff.mp hb'B)
            simp only [hpNE, ↓reduceDIte]
            obtain ⟨q, hqp, hpar_q⟩ := hparLoc_nonblk ⟨w.1, _⟩ hwb
            rw [hpar_q]
            exact congrArg (some ∘ Sum.inr) (Subtype.ext (Option.some.inj (hqp.symm.trans hpw_spec.2))))
      (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl)
      (fun _ _ _ _ h => Finset.notMem_empty _ h) (fun _ _ _ _ _ => Finset.disjoint_empty_left _)
      DC.tree.root (DC.tree.self_mem_subtree _) (some (Sum.inl p)) (by
        have hr_mem : DC.tree.root.1 ∈ exploration G VG D Tpref X :=
          ((cn.hunb_chain_iff cid hcid C hC (homeBag G VG D Tpref X C)).mp
            ⟨cn.compCount.getD cid 0 - 1, by have := cn.hunb_pos cid hcid C hC; wr_omega,
              cn.hunb_last_home cid hcid C hC⟩).1
        dsimp only [fC]; simp only [hr_mem, ↓reduceDIte]
        wr_set hexR := (hnode_mem DC.tree.root).elim And.right (fun h => absurd hr_mem h.1)
        have hlast_eq : hexR.choose = cn.compCount.getD cid 0 - 1 :=
          hnode_inj_cid hexR.choose hexR.choose_spec.1 (cn.compCount.getD cid 0 - 1)
            (by have := cn.hunb_pos cid hcid C hC; wr_omega)
            (hexR.choose_spec.2.trans (cn.hunb_last_home cid hcid C hC).symm)
        have he_eq : mX + refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) hexR.choose = p2b.unitRoot.getD cid 0 := by
          rw [hlast_eq, ← (p2b.hroot_unb cid hcid C hC).1]
        exact hparLoc_inl _ p (by dsimp only; rw [he_eq]; exact hpar_r))
    have hfC_root : fC DC.tree.root = refGraftUnitLocRoot p1 cn p2b hmX_cn_le cid hcid := by
      have hr_mem : DC.tree.root.1 ∈ exploration G VG D Tpref X :=
        ((cn.hunb_chain_iff cid hcid C hC (homeBag G VG D Tpref X C)).mp
          ⟨cn.compCount.getD cid 0 - 1, by have := cn.hunb_pos cid hcid C hC; wr_omega,
            cn.hunb_last_home cid hcid C hC⟩).1
      dsimp only [fC, refGraftUnitLocRoot]; simp only [hr_mem, hu, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq]
      wr_set hexR := (hnode_mem DC.tree.root).elim And.right (fun h => absurd hr_mem h.1)
      have hlast_eq : hexR.choose = cn.compCount.getD cid 0 - 1 :=
        hnode_inj_cid hexR.choose hexR.choose_spec.1 (cn.compCount.getD cid 0 - 1)
          (by have := cn.hunb_pos cid hcid C hC; wr_omega)
          (hexR.choose_spec.2.trans (cn.hunb_last_home cid hcid C hC).symm)
      rw [hlast_eq, ← (p2b.hroot_unb cid hcid C hC).1]
    have hS_eq : (DC.tree.subtree DC.tree.root).image fC ∪ (DC.tree.subtree DC.tree.root).biUnion (fun _ => ∅) =
        refGraftUnitLocSet p1 cn hmX_cn_le cid hcid := by
      have hbi : ((DC.tree.subtree DC.tree.root).biUnion fun _ => (∅ : Finset (RefGraftLocV G VG D Tpref X kNew))) = ∅ := by ext; simp
      rw [hbi, Finset.union_empty]
      have hsub_univ : DC.tree.subtree DC.tree.root = Finset.univ := by
        ext t; simp [DC.tree.mem_subtree_iff, DC.tree.root_ancestor]
      rw [hsub_univ]; dsimp only [refGraftUnitLocSet]; rw [hC]
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_attach, Finset.mem_filter]
      constructor
      · rintro ⟨t, rfl⟩
        dsimp only [fC]
        by_cases ht : t.1 ∈ exploration G VG D Tpref X
        · simp only [ht, ↓reduceDIte]; left
          wr_set hex := (hnode_mem t).elim And.right (fun h => absurd ht h.1)
          wr_set e := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) hex.choose
          have he_mem : e ∈ (Finset.range cn.nCN).filter fun e => cn.ownerCid e = cid :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (cn.hchain_lt cid hcid hex.choose hex.choose_spec.1),
              cn.hchain_owner cid hcid hex.choose hex.choose_spec.1⟩
          exact ⟨⟨e, he_mem⟩, rfl⟩
        · simp only [ht, ↓reduceDIte]; right
          exact (hnode_mem t).elim (fun h => absurd h.1 ht) And.right
      · rintro (⟨⟨e, he⟩, rfl⟩ | hR)
        · have he_f := Finset.mem_filter.mp he
          have he_lt := Finset.mem_range.mp he_f.1
          obtain ⟨_, k, hk_lt, hke⟩ := cn.howner_in_chain e he_lt
          rw [he_f.2] at hk_lt hke
          have hexp := cn.hchain_expIdx_lt e he_lt
          have hmem_exp : cn.cnNode.getD e 0 ∈ p1.expOrd.take nTot := by
            rw [hexp.2, List.getD_eq_getElem _ _ (by wr_omega)]
            have : p1.expOrd[cn.expIdxOf e]'(by wr_omega) = (p1.expOrd.take nTot)[cn.expIdxOf e]'(by rw [List.length_take]; wr_omega) := by
              rw [List.getElem_take]
            rw [this]; exact List.getElem_mem _
          obtain ⟨t, htE, htnid⟩ := (p1.hexp_mem _).mp hmem_exp
          have ht_spec := (cn.hunb_chain_iff cid hcid C hC t).mp ⟨k, hk_lt, by rw [hke, htnid]⟩
          have ht_cn : t ∈ compNodes G VG D Tpref X C := by
            dsimp only [compNodes]; simp only [hC_mem.2, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
            exact Or.inl ht_spec
          refine ⟨⟨t, ht_cn⟩, ?_⟩
          have htE' : t ∈ exploration G VG D Tpref X := htE
          dsimp only [fC]; simp only [htE', ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq]
          wr_set hex := (hnode_mem ⟨t, ht_cn⟩).elim And.right (fun h => absurd htE h.1)
          have hk_eq := hnode_inj_cid hex.choose hex.choose_spec.1 k hk_lt (hex.choose_spec.2.trans (by rw [hke, htnid]))
          rw [hk_eq, hke]
        · cases v with
          | inl _ => exact False.elim hR
          | inr x =>
            obtain ⟨b, hbA, hanc⟩ := hR
            have hbB := (assocBlockages_spec hAT.1 hpref hne hmin hcol hC_mem.2 hbA).1
            have hxNE : x.1 ∉ exploration G VG D Tpref X := fun hxE =>
              (mem_exploration_iff.mp hxE) b hanc (mem_blockages_iff.mp hbB)
            have hx_cn : x.1 ∈ compNodes G VG D Tpref X C := by
              dsimp only [compNodes]; simp only [hC_mem.2, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]
              exact Or.inr ⟨b, hbA, (AT.tree.mem_subtree_iff).mpr hanc⟩
            refine ⟨⟨x.1, hx_cn⟩, ?_⟩
            dsimp only [fC]; simp only [hxNE, ↓reduceDIte]
    have hbt_eq : refGraftUnitBTree hAT.1 hbin hpref hne hmin (p1.eUnit ⟨cid, hcid⟩).1 =
        rootedTDToBTree DC (compTree_isBinary hAT.1 hbin hpref hne hmin hcol) (fun _ => none) DC.tree.root := by
      rw [hC]; dsimp only [refGraftUnitBTree]; rw [dite_eq_left hC_mem.1]
    rw [hbt_eq, ← hfC_root, ← hS_eq]; exact hrealC
  · obtain ⟨b, hb_eq, hbIdx, hbEq, _⟩ := (p1.hisUnb_zero_iff cid hcid).mp hb
    have hb_mem : b ∈ blockages G VG D Tpref X := by
      have hm := (p1.eUnit ⟨cid, hcid⟩).2; rw [hb_eq] at hm
      simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hm
      rcases hm with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩; · cases hEq
      · cases hEq; exact hb'.1
    let fB : V → RefGraftLocV G VG D Tpref X kNew := fun x =>
      if h : ∃ b' ∈ blockages G VG D Tpref X, D.tree.Ancestor b' x then Sum.inr ⟨x, h⟩
      else Sum.inl ⟨0, by wr_omega⟩
    have hrealB := RefGraftBTreeReal.of_rootedTDToBTree (par := parLoc) (bag := bagLoc)
      D hbin (fun _ => none) fB (fun _ => Sum.inl ⟨0, by wr_omega⟩) (fun _ => ∅) b
      (fun x hx y hy hxy => by
        have hx' : ∃ b' ∈ blockages G VG D Tpref X, D.tree.Ancestor b' x := ⟨b, hb_mem, (D.tree.mem_subtree_iff).mp hx⟩
        have hy' : ∃ b' ∈ blockages G VG D Tpref X, D.tree.Ancestor b' y := ⟨b, hb_mem, (D.tree.mem_subtree_iff).mp hy⟩
        dsimp only [fB] at hxy; simp only [hx', hy', ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at hxy; exact hxy)
      (fun w hw => by
        have hw' : ∃ b' ∈ blockages G VG D Tpref X, D.tree.Ancestor b' w := ⟨b, hb_mem, (D.tree.mem_subtree_iff).mp hw⟩
        dsimp only [fB]; simp only [hw', ↓reduceDIte]; exact hbagLoc_inr _)
      (fun w hw pW hpW hpw => by
        have hw_anc := (D.tree.mem_subtree_iff).mp hw
        have hp_anc := (D.tree.mem_subtree_iff).mp hpW
        have hne_wb : w ≠ b := fun he => by
          subst he; have := D.tree.depth_le_of_ancestor hp_anc; have := D.tree.depth_eq_succ_of_parent hpw; wr_omega
        have hwnb : w ∉ blockages G VG D Tpref X := fun hwb =>
          hne_wb (refGraft_blockages_eq_of_common_desc hpref hne hwb hb_mem (D.tree.ancestor_refl w) hw_anc)
        have hw' : ∃ b' ∈ blockages G VG D Tpref X, D.tree.Ancestor b' w := ⟨b, hb_mem, hw_anc⟩
        have hp' : ∃ b' ∈ blockages G VG D Tpref X, D.tree.Ancestor b' pW := ⟨b, hb_mem, hp_anc⟩
        dsimp only [fB]; simp only [hw', hp', ↓reduceDIte]
        obtain ⟨q, hqp, hpar_q⟩ := hparLoc_nonblk ⟨w, hw'⟩ hwnb
        rw [hpar_q]; exact congrArg (some ∘ Sum.inr) (Subtype.ext (Option.some.inj (hqp.symm.trans hpw))))
      (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl)
      (fun _ _ _ _ h => Finset.notMem_empty _ h) (fun _ _ _ _ _ => Finset.disjoint_empty_left _)
      b (D.tree.self_mem_subtree b) (some (Sum.inl p)) (by
        have hb' : ∃ b' ∈ blockages G VG D Tpref X, D.tree.Ancestor b' b := ⟨b, hb_mem, D.tree.ancestor_refl b⟩
        dsimp only [fB]; simp only [hb', ↓reduceDIte]
        have hr_eq := (p2b.hroot_blk cid hcid b hb_eq _ hbIdx hbEq).1
        exact hparLoc_blk b hb_mem _ hbIdx hbEq p (hr_eq ▸ hpar_r))
    have hne1 : p1.isUnb.getD cid 0 ≠ 1 := by wr_omega
    have hfB_root : fB b = refGraftUnitLocRoot p1 cn p2b hmX_cn_le cid hcid := by
      have hb' : ∃ b' ∈ blockages G VG D Tpref X, D.tree.Ancestor b' b := ⟨b, hb_mem, D.tree.ancestor_refl b⟩
      dsimp only [fB, refGraftUnitLocRoot]; simp only [hb', hne1, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq]
      have hch := (p1.hisUnb_zero_iff cid hcid).mp ((p1.hisUnb_bool cid hcid).resolve_left hne1)
      have := hb_eq.symm.trans hch.choose_spec.1; cases this; rfl
    have hS_eq : (D.tree.subtree b).image fB ∪ (D.tree.subtree b).biUnion (fun _ => ∅) =
        refGraftUnitLocSet p1 cn hmX_cn_le cid hcid := by
      have hbi : ((D.tree.subtree b).biUnion fun _ => (∅ : Finset (RefGraftLocV G VG D Tpref X kNew))) = ∅ := by ext; simp
      rw [hbi, Finset.union_empty]
      dsimp only [refGraftUnitLocSet]; rw [hb_eq]
      ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, D.tree.mem_subtree_iff]
      constructor
      · rintro ⟨x, hanc, rfl⟩
        have hx' : ∃ b' ∈ blockages G VG D Tpref X, D.tree.Ancestor b' x := ⟨b, hb_mem, hanc⟩
        dsimp only [fB]; simp only [hx', ↓reduceDIte]; exact hanc
      · intro hv; cases v with
        | inl _ => exact False.elim hv
        | inr x => refine ⟨x.1, hv, ?_⟩; dsimp only [fB]; simp only [x.2, ↓reduceDIte]
    have hbt_eq : refGraftUnitBTree hAT.1 hbin hpref hne hmin (p1.eUnit ⟨cid, hcid⟩).1 =
        rootedTDToBTree D hbin (fun _ => none) b := by rw [hb_eq]; rfl
    rw [hbt_eq, ← hfB_root, ← hS_eq]; exact hrealB

end RefGraftUnitRealSec

end MinorDecomp.Dyn
