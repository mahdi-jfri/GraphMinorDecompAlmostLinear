module

public import MinorDecomp.Lean.TangleUnbrAlgoSplitEdges
public import MinorDecomp.Lean.TangleUnbrAlgoSplitLabelsMath
import MinorDecomp.Lean.TangleUnbrAlgoCopyLabelData
import Mathlib.Data.List.GetD

/-!
# The new child local store's two edge maps

Child copying numbers the chip edges consecutively and puts its boundary
edge next. The split-label program writes exactly those labels and their
reverse entries. The existing split relation supplies bounds, distinctness,
and avoidance of the boundary labels, so the reverse map is a left inverse
of the child's forward map on every active edge.
-/

public section

namespace MinorDecomp

/-- The child forward and reverse arrays returned by label maintenance give
a bijective edge correspondence with the new stored torso. -/
theorem connChipChild_forward_labels {G H : HGraph ℕ ℕ} {S S' : SBDState}
    {t parentLocal : ℕ} {C mapOut D R : List ℕ}
    (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hLen : C.length ≤ mapOut.length) (hD : C.length < D.length)
    (hR : S'.hg.capE ≤ R.length) (hH : H.edges = Finset.range (C.length+1)) :
    let p := S'.hTorsoE.getD (2*S.teNext) 0
    let c := S'.hTorsoE.getD (2*S.teNext+1) 0
    let forward := (mapOut.take C.length ++ D.drop C.length).set C.length c
    let reverse := ((connChipSplitInversePrefix R mapOut C.length).set p parentLocal).set c C.length
    H.edges.image (fun e => forward.getD e 0) = S'.torsoEdgeSet S.nodeNext ∧
      Set.InjOn (fun e => forward.getD e 0) H.edges ∧
      ∀ e ∈ H.edges, reverse.getD (forward.getD e 0) 0 = e := by
  dsimp only
  let forward := (mapOut.take C.length ++ D.drop C.length).set C.length
    (S'.hTorsoE.getD (2*S.teNext+1) 0)
  let reverse := ((connChipSplitInversePrefix R mapOut C.length).set
    (S'.hTorsoE.getD (2*S.teNext) 0) parentLocal).set
    (S'.hTorsoE.getD (2*S.teNext+1) 0) C.length
  have hTakeLen : (mapOut.take C.length).length = C.length := by
    rw [List.length_take,Nat.min_eq_left hLen]
  have hPrefixImage : (Finset.range C.length).image (fun i => forward.getD i 0) =
      (mapOut.take C.length).toFinset := by
    rw [← connChipCopy_getD_image (mapOut.take C.length),hTakeLen]
    apply Finset.image_congr
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp only [forward]
    rw [connChipSplitLabels_child_forward hLen hi',
      List.getD_eq_getElem (mapOut.take C.length) 0 (by rw [hTakeLen]; exact hi'),
      List.getD_eq_getElem mapOut 0 (lt_of_lt_of_le hi' hLen)]
    exact List.getElem_take.symm
  have hImage : H.edges.image (fun i => forward.getD i 0) = S'.torsoEdgeSet S.nodeNext := by
    rw [hH,Finset.range_add_one,Finset.image_insert]
    have hBoundary : forward.getD C.length 0 = S'.hTorsoE.getD (2*S.teNext+1) 0 :=
      connChipSplitLabels_child_boundary hLen hD
    rw [hBoundary,hPrefixImage]
    exact (connChipSplit_child_edges hV hSp hLen).symm
  have hNodup := connChipSplit_moved_nodup hV hSp hLen
  have hBounds : ∀ i < C.length, mapOut.getD i 0 < R.length := by
    intro i hi
    exact (connChipSplit_moved_labels hV hSp hi).1.trans_le hR
  have hChildBound := (connChipSplit_boundary_labels hSp).2.1.trans_le hR
  have hLeftInverse : ∀ i < C.length+1, reverse.getD (forward.getD i 0) 0 = i := by
    intro i hi
    by_cases hi' : i < C.length
    · have hFresh := connChipSplit_moved_labels hV hSp hi'
      change _ = i
      rw [show forward.getD i 0 = mapOut.getD i 0 from connChipSplitLabels_child_forward hLen hi']
      exact connChipSplitLabels_moved_reverse hLen hNodup hBounds hi' hFresh.2.1 hFresh.2.2
    · have hEq : i = C.length := by wr_omega
      subst i
      rw [show forward.getD C.length 0 = S'.hTorsoE.getD (2*S.teNext+1) 0 from
        connChipSplitLabels_child_boundary hLen hD]
      exact connChipSplitLabels_child_reverse hChildBound
  refine ⟨hImage,?_,?_⟩
  · intro a ha b hb heq
    have ha' : a < C.length+1 := by simpa only [Finset.mem_coe,hH,Finset.mem_range] using ha
    have hb' : b < C.length+1 := by simpa only [Finset.mem_coe,hH,Finset.mem_range] using hb
    calc a = reverse.getD (forward.getD a 0) 0 := (hLeftInverse a ha').symm
         _ = reverse.getD (forward.getD b 0) 0 := congrArg (fun e => reverse.getD e 0) heq
         _ = b := hLeftInverse b hb'
  · intro e he
    have hi : e < C.length+1 := by rwa [hH,Finset.mem_range] at he
    exact hLeftInverse e hi

end MinorDecomp
