module

public import MinorDecomp.Lean.TangleUnbrAlgoPrepareNext
public import MinorDecomp.Lean.TangleUnbrAlgoStarRoom
import MinorDecomp.Wram.FastArithHook

/-!
# Data for copying a torso and allocating its initial star

The initialization in Lemma 11.4 copies one selected torso and uses its
inverse vertex prefix as the star's original labels. The copied inverse
array is kept separate from the two vertex scratch arrays. All destination
capacities and scratch addresses are arguments of the composed program.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Source torso preparation, destination capacities, and the two additional
scratch buffers for the initial-star caller. -/
structure ConnChipPrepareStarIn where
  prep : ConnChipPrepareIn
  capN : ℕ
  capTE : ℕ
  capA : ℕ
  capV : ℕ
  capE : ℕ
  capI : ℕ
  capVG : ℕ
  vertices : List ℕ
  mapped : List ℕ
  /-- The address of the shared `gMark` array of `capVG` words. -/
  gmP : ℕ

/-- Space of the separately reserved destination store. Its `gMark` array is the shared one, so
it takes no space here. -/
def ConnChipPrepareStarIn.starSpace (x : ConnChipPrepareStarIn) : ℕ :=
  sbdSpace x.capN x.capTE x.capA x.capV x.capE x.capI 0

/-- Fresh destination described only by the caller's capacities. -/
def ConnChipPrepareStarIn.fresh (x : ConnChipPrepareStarIn) : SBDState :=
  emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG

/-- The star builder consumes the actual copied store and its actual inverse
vertex prefix. Its boundary scratch array is reused from torso copying. -/
def ConnChipPrepareStarIn.starInput (x : ConnChipPrepareStarIn)
    (copy : HGState) (vs bd : List ℕ) (n copyH starH : ℕ) : ConnChipStarInitIn where
  loop := {
    srcL := mkHGLayout copyH copy.capV copy.capE copy.capI
    src := copy
    L := mkSBDLayoutG starH x.capN x.capTE x.capA x.capV x.capE x.capI x.gmP
    S := x.fresh
    m := x.prep.init.C.length
    vertices := x.vertices
    boundary := bd
    mapped := x.mapped }
  edgeLabels := x.prep.init.C
  vertexLabels := vs.take n

/-- Copy the selected torso, read its computed inverse-prefix length, then
build the labelled star from that prefix. The copied inverse labels are not
used as a mutable vertex buffer. -/
wram_def connChipPrepareStar (prepareP starP : ℕ)
    (descP, parP, headP, edgeP, nextP, torsoP, nodeP, t, cPtr, vOut, bdOut, outHdr, dstH, r,
      m, singleP, verticesP, mappedP, starHdr,
      capN, capTE, capA, capV, capE, capI, capVG) {
  starH := prepareP(descP, parP, headP, edgeP, nextP, torsoP, nodeP, t,
    cPtr, vOut, bdOut, outHdr, dstH, r)
  n := mem[outHdr]
  result := starP(dstH, starH, cPtr, m, vOut, n, singleP, verticesP, bdOut, mappedP, starHdr,
    capN, capTE, capA, capV, capE, capI, capVG)
  return result
}

end MinorDecomp
