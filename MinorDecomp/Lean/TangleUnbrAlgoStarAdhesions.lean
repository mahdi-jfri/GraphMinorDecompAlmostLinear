module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInvariant
import MinorDecomp.Lean.SBDContractHelpers

/-!
# Accuracy of the initial star's stored adhesion lists

The arena loop records each allocated list and its exact length. The stored
slot traversal recovers that same list. If the original vertex labels are
injective on the boundary and fit the original-vertex capacity, the stored
list has no repeated vertices and meets the adhesion conditions of `SBDState.Valid`.
-/

public section

namespace MinorDecomp

/-- The stored traversal represents the mapped singleton boundary, without
needing any injectivity assumption on the original vertex labels. -/
theorem ConnChipStarArenaInv.adhesion_image {G : HGraph ℕ ℕ} {S : SBDState} {i startInc e : ℕ}
    (hI : ConnChipStarArenaInv G S i startInc) (he : e < i) :
    ((S.teAdhSlots (e+1)).map (fun a => S.aVert.getD a 0)).toFinset =
      (G.bd {e}).image (fun v => S.vGlob.getD v 0) := by
  obtain ⟨slots,hs,_,hm⟩ := hI.adhesion e he
  have hslots : slots = S.teAdhSlots (e+1) :=
    slotWalk_eq_of_validSLL hs hI.structural.adhNext_le
  rwa [hslots] at hm

/-- Every processed star edge has the required stored adhesion SLL, length,
distinct original vertex labels, and exact mapped boundary. -/
theorem ConnChipStarArenaInv.adhesion_facts {G : HGraph ℕ ℕ} {S : SBDState} {i startInc e : ℕ}
    (hI : ConnChipStarArenaInv G S i startInc) (he : e < i)
    (hinj : Set.InjOn (fun v => S.vGlob.getD v 0) (G.bd {e}))
    (hbound : ∀ v ∈ G.bd {e}, S.vGlob.getD v 0 < S.capVG) :
    ValidSLL (S.teAdhHead.getD (e+1) 0) S.aNext S.adhNext (S.teAdhSlots (e+1)) ∧
    (S.teAdhSlots (e+1)).length = S.teAdhLen.getD (e+1) 0 ∧
    ((S.teAdhSlots (e+1)).map (fun a => S.aVert.getD a 0)).Nodup ∧
    (∀ a ∈ S.teAdhSlots (e+1), S.aVert.getD a 0 < S.capVG) ∧
    ((S.teAdhSlots (e+1)).map (fun a => S.aVert.getD a 0)).toFinset =
      (G.bd {e}).image (fun v => S.vGlob.getD v 0) := by
  obtain ⟨slots,hs,hsl,hm⟩ := hI.adhesion e he
  have hslots : slots = S.teAdhSlots (e+1) :=
    slotWalk_eq_of_validSLL hs hI.structural.adhNext_le
  rw [← hslots]
  refine ⟨hs,hsl.trans (hI.adhesionLen e he).symm,?_,?_,hm⟩
  · have hc : (slots.map (fun a => S.aVert.getD a 0)).toFinset.card =
        (slots.map (fun a => S.aVert.getD a 0)).length := by
      rw [hm,Finset.card_image_of_injOn hinj,List.length_map,hsl]
      rfl
    have hn : ((slots.map (fun a => S.aVert.getD a 0)) : Multiset ℕ).Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup.mp hc
    exact Multiset.coe_nodup.mp hn
  · intro a ha
    have hmema : S.aVert.getD a 0 ∈ (slots.map (fun b => S.aVert.getD b 0)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rw [hm] at hmema
    obtain ⟨v,hv,hlabel⟩ := Finset.mem_image.mp hmema
    rw [← hlabel]
    exact hbound v hv

end MinorDecomp
