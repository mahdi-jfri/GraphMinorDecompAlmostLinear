module

public import MinorDecomp.Lean.TangleUnbrAlgoPrepareStarDefs
public import MinorDecomp.Lean.TangleUnbrAlgoStarCopyTorsoData

/-!
# Semantic input of the copying-and-star caller

The copied torso's edge and inverse vertex arrays determine the labels of
its initial star. This file applies the stored-torso correspondence to the
concrete input assembled by the caller, deriving the semantic conditions
from the copy's postcondition and destination capacity bounds.
-/

public section

namespace MinorDecomp

/-- The actual copied arrays satisfy the semantic precondition of the
star allocation called by `connChipPrepareStar`. -/
theorem ConnChipPrepareStarIn.starInput_semantic {x : ConnChipPrepareStarIn}
    {copy : HGState} {vs bd : List ℕ} {n copyH starH : ℕ}
    (hSource : x.prep.init.S.hg.Valid)
    (hCS : x.prep.init.C.toFinset = x.prep.init.S.torsoEdgeSet x.prep.init.t)
    (hCsub : ∀ e ∈ x.prep.init.C, e ∈ x.prep.init.S.hg.toHGraph.edges)
    (hC : x.prep.init.C.Nodup)
    (hKC : copy.toHGraph.edges = Finset.range x.prep.init.C.length)
    (hv : (vs.take n).Nodup)
    (hvset : (vs.take n).toFinset = x.prep.init.S.hg.toHGraph.edgeVerts x.prep.init.C.toFinset)
    (hn : n = (x.prep.init.S.hg.toHGraph.edgeVerts x.prep.init.C.toFinset).card)
    (hverts : ∀ e ∈ copy.toHGraph.edges, ∀ v ∈ copy.toHGraph.inc e, v < n)
    (hinc : ∀ i (hi : i < x.prep.init.C.length),
      (copy.toHGraph.inc i).image (fun j => vs.getD j 0) =
        x.prep.init.S.hg.toHGraph.inc (x.prep.init.C[i]'hi))
    (hN : x.prep.init.C.length+1 ≤ x.capN)
    (hTE : x.prep.init.C.length+2 ≤ x.capTE)
    (hE : x.prep.init.C.length ≤ x.capE)
    (hm : 3 ≤ x.prep.init.C.length)
    (hA : 1 ≤ x.capA) (hI : 1 ≤ x.capI)
    (hVG : x.prep.init.S.hg.capV ≤ x.capVG) :
    connChipStarSemanticData (x.prep.init.S.torsoHGraph x.prep.init.t)
      (x.starInput copy vs bd n copyH starH) := by
  have hTEpos : 1 ≤ x.capTE := by wr_omega
  have hStruct := connChipStar_empty_structValid x.capN x.capTE x.capA x.capV
    x.capE x.capI x.capVG hTEpos hA hI
  apply connChipStarSemanticData_of_torso_copy hStruct rfl hSource hCS hCsub rfl hC hKC
    hv hvset hn hverts hinc rfl
  · exact hN
  · exact hTE
  · exact hE
  · exact hm
  · exact hVG

/-- The caller's operational star conditions follow from raw capacities,
source size, buffer lengths and address bounds. The inverse-label prefix
stays immutable and may be shorter than its enclosing copied array. -/
theorem ConnChipPrepareStarIn.starInput_conditions {w : ℕ} {x : ConnChipPrepareStarIn}
    {copy : HGState} {vs bd : List ℕ}
    {n copyH starH edgeP labelP singleP vP bP mapP hdr : ℕ}
    (hcopy : copy.Valid)
    (hKC : copy.toHGraph.edges = Finset.range x.prep.init.C.length)
    (hvlen : n ≤ vs.length) (hcapV : copy.capV = n)
    (hsize : copy.toHGraph.size = (x.prep.init.S.torsoHGraph x.prep.init.t).size)
    (hm : 1 ≤ x.prep.init.C.length)
    (hN : x.prep.init.C.length+1 ≤ x.capN)
    (hTE : x.prep.init.C.length+2 ≤ x.capTE)
    (hE : x.prep.init.C.length ≤ x.capE) (hV : n ≤ x.capV)
    (hI : 1+(x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.capI)
    (hA : 1+(x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.capA)
    (hBuffers : (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.vertices.length ∧
      (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ bd.length ∧
      (x.prep.init.S.torsoHGraph x.prep.init.t).size ≤ x.mapped.length)
    (hSrcSpace : copyH+hgSpace copy.capV copy.capE copy.capI < 2^w)
    (hDstSpace : starH+x.starSpace < 2^w) (hGmW : x.gmP + x.capVG < 2^w)
    (hmWord : 2*x.prep.init.C.length+5 < 2^w)
    (hSlotsWord : x.capI+x.capE+3 < 2^w)
    (hBufWords : edgeP+x.prep.init.C.length < 2^w ∧ labelP+vs.length < 2^w ∧
      singleP+1 < 2^w ∧ vP+x.vertices.length < 2^w ∧
      bP+bd.length < 2^w ∧ mapP+x.mapped.length < 2^w ∧ hdr+2 < 2^w) :
    connChipStarInitConditions w (x.starInput copy vs bd n copyH starH)
      edgeP labelP singleP vP bP mapP hdr := by
  have hVL : (vs.take n).length = n := by
    rw [List.length_take,Nat.min_eq_left hvlen]
  have hI' : 1+copy.toHGraph.size ≤ x.capI := by rwa [hsize]
  have hA' : 1+copy.toHGraph.size ≤ x.capA := by rwa [hsize]
  have hBuffers' : copy.toHGraph.size ≤ x.vertices.length ∧
      copy.toHGraph.size ≤ bd.length ∧ copy.toHGraph.size ≤ x.mapped.length := by
    rwa [hsize]
  have hV' : (vs.take n).length ≤ x.capV := by rwa [hVL]
  have hSrcV : copy.capV ≤ x.capV := by rwa [hcapV]
  have hPrefixWord : labelP+(vs.take n).length < 2^w := by
    rw [hVL]
    exact lt_of_le_of_lt (Nat.add_le_add_left hvlen _) hBufWords.2.1
  exact connChipStarInitConditions_of_size hcopy hKC rfl rfl rfl hm rfl hN hTE hE
    hV' hSrcV hI' hA' hBuffers' hSrcSpace hDstSpace hGmW hmWord hSlotsWord
    ⟨hBufWords.1,hPrefixWord,hBufWords.2.2⟩

end MinorDecomp
