module

public import MinorDecomp.Lean.TangleUnbrAlgoPrepareStarDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Contract of copying a torso and building its initial star

The input owns the torso-copy work area and a separately framed reservation
for its star. The inverse vertex array supplies immutable original labels.
Two additional scratch arrays keep those labels separate from mutable work.
The output retains the source decomposition and a star with accurate
adhesions, together with the exact remainder of the star's reservation.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Run-time arguments passed from torso preparation to the star allocator. -/
def connChipPrepareStarArgs (x : ConnChipPrepareStarIn) (copyH starH cPtr vOutP n
    singleP verticesP bdOutP mappedP starHdr : ℕ) : List ℕ :=
  [copyH,starH,cPtr,x.prep.init.C.length,vOutP,n,singleP,verticesP,bdOutP,mappedP,starHdr,
    x.capN,x.capTE,x.capA,x.capV,x.capE,x.capI,x.gmP]

/-- Operational contract of the initialization stage of Lemma 11.4.
The costs of both calls are charged separately from the reserved tank's
own credits. All capacities are supplied as run-time arguments. -/
def connChipPrepareStarSpec (w : ℕ) : Spec (ConnChipPrepareStarIn × ℕ) where
  pre := fun (x,rem) args =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (dstH : ℕ)
      (singleP : ℕ) (verticesP : ℕ) (mappedP : ℕ) (starHdr : ℕ)
      (scratch : ℕ) (a0 : ℕ) (a1 : ℕ),
    let z := x.prep.init
    let n := (z.S.hg.toHGraph.edgeVerts z.C.toFinset).card
    let size := (z.S.torsoHGraph z.t).size
    ⌜args = [z.L.hgL.descP,z.L.nParEdgeP,z.L.nEdgeHeadP,z.L.hEdgeP,z.L.hNextP,z.L.hTorsoEP,
      z.L.hNodeP,z.t,cPtr,vOutP,bdOutP,outHdr,dstH,z.r,z.C.length,
      singleP,verticesP,mappedP,starHdr,x.capN,x.capTE,x.capA,x.capV,x.capE,x.capI,x.gmP] ∧
      3 ≤ z.C.length ∧ z.C.length+1 ≤ x.capN ∧ z.C.length+2 ≤ x.capTE ∧
      z.C.length ≤ x.capE ∧ n ≤ x.capV ∧ z.S.hg.capV ≤ x.capVG ∧
      1+size ≤ x.capI ∧ 1+size ≤ x.capA ∧
      size ≤ x.vertices.length ∧ size ≤ z.bdOut.length ∧ size ≤ x.mapped.length ∧
      dstH+connChipPrepareSpace x.prep+x.starSpace < 2^w ∧
      2*z.C.length+5 < 2^w ∧ x.capI+x.capE+3 < 2^w ∧
      singleP+1 < 2^w ∧ verticesP+x.vertices.length < 2^w ∧
      mappedP+x.mapped.length < 2^w ∧ starHdr+2 < 2^w ∧ x.gmP + x.capVG < 2^w⌝ *
    (connChipPrepareNextFrameSpec w).pre (x.prep,x.starSpace+rem)
      [z.L.hgL.descP,z.L.nParEdgeP,z.L.nEdgeHeadP,z.L.hEdgeP,z.L.hNextP,z.L.hTorsoEP,
        z.L.hNodeP,z.t,cPtr,vOutP,bdOutP,outHdr,dstH,z.r] *
    Assn.list singleP [scratch] * Assn.list verticesP x.vertices * Assn.list mappedP x.mapped *
    (starHdr ↦ a0) * (starHdr+1 ↦ a1) * Assn.list x.gmP (List.replicate x.capVG 0)
  post := fun (x,rem) args result =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (dstH : ℕ)
      (singleP : ℕ) (verticesP : ℕ) (mappedP : ℕ) (starHdr : ℕ)
      (copy : HGState) (vs : List ℕ) (bd : List ℕ) (n : ℕ) (bdLen : ℕ),
    let z := x.prep.init
    let starH := dstH+connChipPrepareSpace x.prep
    let y := x.starInput copy vs bd n dstH starH
    ⌜args = [z.L.hgL.descP,z.L.nParEdgeP,z.L.nEdgeHeadP,z.L.hEdgeP,z.L.hNextP,z.L.hTorsoEP,
      z.L.hNodeP,z.t,cPtr,vOutP,bdOutP,outHdr,dstH,z.r,z.C.length,
      singleP,verticesP,mappedP,starHdr,x.capN,x.capTE,x.capA,x.capV,x.capE,x.capI,x.gmP] ∧
      copy.Valid ∧ copy.toHGraph.IsUnbreakable z.s z.k ∧ copy.toHGraph.rank ≤ z.r ∧
      copy.toHGraph.size = (z.S.torsoHGraph z.t).size ∧
      n ≤ vs.length ∧ vs.length = z.vOut.length ∧
      copy.capV = (z.S.hg.toHGraph.edgeVerts z.C.toFinset).card ∧
      copy.capE = 2*(z.C.length+1) ∧ copy.capI = z.dstCapI ∧ copy.edgeNext = z.C.length+1 ∧
      copy.incNext = 1 + (z.C.map fun e => (z.S.hg.toHGraph.inc e).card).sum +
        z.S.hg.toHGraph.lam z.C.toFinset ∧
      n = (z.S.hg.toHGraph.edgeVerts z.C.toFinset).card ∧
      copy.toHGraph.verts = Finset.range n ∧
      connChipStarSemanticData (z.S.torsoHGraph z.t) y⌝ *
    (connChipStarAllocSpec w).post (z.S.torsoHGraph z.t,y,rem)
      (connChipPrepareStarArgs x dstH starH cPtr vOutP n singleP verticesP bdOutP mappedP starHdr)
      result *
    hgAssn z.L.hgL z.S.hg *
    SBDState.collectAssn z.L z.S * Assn.list z.L.hNodeP z.S.hNode *
    Assn.list (vOutP+n) (vs.drop n) * (outHdr ↦ n) * (outHdr+1 ↦ bdLen)

end MinorDecomp
