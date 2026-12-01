module

public import MinorDecomp.Lean.TangleUnbrAlgoSplitEdges
import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Lean.TangleUnbrAlgoContractMath
import MinorDecomp.Lean.TangleUnbrAlgoLocalTorso
import MinorDecomp.Lean.TangleUnbrAlgoSplitIncidence

/-!
# The remaining local store's forward edge map

After contracting the chip in the parent local graph, only its new boundary
edge needs a new forward label. The stored split keeps every other parent
arena edge. Updating that one map entry therefore preserves a bijective
edge correspondence with the remaining torso. Fresh boundary half-edges
prove that the new label cannot collide with a surviving old label.
-/

public section

namespace MinorDecomp

/-- The actual one-cell parent-label update matches exactly the contracted
local graph and the remaining torso produced by the stored split. -/
theorem connChipParent_forward_labels {G K T : HGraph ℕ ℕ} {S S' : SBDState}
    {t eNew : ℕ} {C mapOut F : List ℕ} {A : Finset ℕ}
    (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hEdges : K.edges.image (fun e => F.getD e 0) = S.torsoEdgeSet t)
    (hInj : Set.InjOn (fun e => F.getD e 0) K.edges)
    (hA : A ⊆ K.edges) (hArena : A.image (fun e => F.getD e 0) = C.toFinset)
    (hNew : eNew ∉ K.edges) (hIndex : eNew < F.length)
    (hT : T.edges = insert eNew (K.edges \ A)) :
    let p := S'.hTorsoE.getD (2*S.teNext) 0
    T.edges.image (fun e => (F.set eNew p).getD e 0) = S'.torsoEdgeSet t ∧
      Set.InjOn (fun e => (F.set eNew p).getD e 0) T.edges := by
  dsimp only
  have hSelf := hg_getD_set_self (x := S'.hTorsoE.getD (2*S.teNext) 0) hIndex
  have hKeep (e : ℕ) (he : e ∈ K.edges \ A) :
      (F.set eNew (S'.hTorsoE.getD (2*S.teNext) 0)).getD e 0 = F.getD e 0 := by
    have hne : eNew ≠ e := fun hEq => hNew (hEq.symm ▸ (Finset.mem_sdiff.mp he).1)
    exact hg_getD_set_ne hne
  have hSurv : (K.edges \ A).image (fun e => F.getD e 0) = S.torsoEdgeSet t \ C.toFinset := by
    rw [Finset.image_sdiff_of_injOn hInj hA,hEdges,hArena]
  have hImageKeep : (K.edges \ A).image
      (fun e => (F.set eNew (S'.hTorsoE.getD (2*S.teNext) 0)).getD e 0) =
      (K.edges \ A).image (fun e => F.getD e 0) := Finset.image_congr hKeep
  have hFresh (e : ℕ) (he : e ∈ K.edges \ A) :
      S'.hTorsoE.getD (2*S.teNext) 0 ≠ F.getD e 0 := by
    have heArena : F.getD e 0 ∈ S.torsoEdgeSet t \ C.toFinset :=
      hSurv ▸ Finset.mem_image_of_mem (fun e => F.getD e 0) he
    exact (connChipSplit_boundary_ne_survivor hV hSp (Finset.mem_sdiff.mp heArena).1
      (fun hc => (Finset.mem_sdiff.mp heArena).2 (List.mem_toFinset.mpr hc))).1
  constructor
  · rw [hT,Finset.image_insert]
    rw [hSelf,hImageKeep,hSurv,connChipSplit_parent_edges hSp]
  · intro a ha b hb heq
    have ha' : a = eNew ∨ a ∈ K.edges \ A := by
      change a ∈ T.edges at ha
      rw [hT] at ha
      exact Finset.mem_insert.mp ha
    have hb' : b = eNew ∨ b ∈ K.edges \ A := by
      change b ∈ T.edges at hb
      rw [hT] at hb
      exact Finset.mem_insert.mp hb
    dsimp only at heq
    rcases ha' with rfl | haOld
    · rcases hb' with rfl | hbOld
      · rfl
      · rw [hSelf,hKeep b hbOld] at heq
        exact (hFresh b hbOld heq).elim
    · rcases hb' with rfl | hbOld
      · rw [hKeep a haOld,hSelf] at heq
        exact (hFresh a haOld heq.symm).elim
      · rw [hKeep a haOld,hKeep b hbOld] at heq
        exact hInj (Finset.mem_sdiff.mp haOld).1 (Finset.mem_sdiff.mp hbOld).1 heq

/-- The unchanged parent vertex labels and one updated edge label retain
the full incidence correspondence after both local contraction and stored
splitting. -/
theorem connChipParent_incidence_labels {G K T : HGraph ℕ ℕ} {S S' : SBDState}
    {eNew : ℕ} {C mapOut F : List ℕ} {A : Finset ℕ} {vm : ℕ → ℕ}
    (hVA : S.ValidAdh G) {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN)
    (hSp : IsSplitState S S' tN.val C mapOut)
    (hEdges : K.edges.image (fun e => F.getD e 0) = S.torsoEdgeSet tN.val)
    (hInj : Set.InjOn (fun e => F.getD e 0) K.edges) (hVM : Set.InjOn vm K.verts)
    (hInc : ∀ e ∈ K.edges, (K.inc e).image vm =
      (S.hg.toHGraph.inc (F.getD e 0)).image (fun v => S.vGlob.getD v 0))
    (hA : A ⊆ K.edges) (hArena : A.image (fun e => F.getD e 0) = C.toFinset)
    (hNew : eNew ∉ K.edges) (hIndex : eNew < F.length)
    (hT : T.edges = insert eNew (K.edges \ A)) (hTNew : T.inc eNew = K.bd A)
    (hTOld : ∀ e ∈ K.edges \ A, T.inc e = K.inc e) :
    let p := S'.hTorsoE.getD (2*S.teNext) 0
    Set.InjOn vm T.verts ∧
      ∀ e ∈ T.edges, (T.inc e).image vm =
        (S'.hg.toHGraph.inc ((F.set eNew p).getD e 0)).image (fun v => S'.vGlob.getD v 0) := by
  dsimp only
  have hVertices := connChipContract_verts_subset hT hTNew hTOld
  refine ⟨hVM.mono (Finset.coe_subset.mpr hVertices),?_⟩
  intro e he
  rw [hT] at he
  rcases Finset.mem_insert.mp he with rfl | he
  · rw [hg_getD_set_self hIndex,hTNew]
    have hBoundary := connChipLocal_boundary_image hVA ht hEdges hInj hVM hInc hA
    rw [hArena] at hBoundary
    exact hBoundary.trans (connChipSplit_boundary_incidence hSp).1.symm
  · have heOld := (Finset.mem_sdiff.mp he).1
    have hNe : eNew ≠ e := fun hEq => hNew (hEq.symm ▸ heOld)
    rw [hg_getD_set_ne hNe,hTOld e he]
    have hSurv : (K.edges \ A).image (fun e => F.getD e 0) =
        S.torsoEdgeSet tN.val \ C.toFinset := by
      rw [Finset.image_sdiff_of_injOn hInj hA,hEdges,hArena]
    have heArena := Finset.mem_sdiff.mp
      (hSurv ▸ Finset.mem_image_of_mem (fun e => F.getD e 0) he)
    exact (hInc e heOld).trans (connChipSplit_parent_incidence hVA.1 hSp heArena.1
      (fun hc => heArena.2 (List.mem_toFinset.mpr hc))).symm

end MinorDecomp
