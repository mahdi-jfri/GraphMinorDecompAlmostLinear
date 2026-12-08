module

public import MinorDecomp.Lean.SBDSplitFinish
public import MinorDecomp.Lean.TangleUnbrAlgoSplitLabels
import MinorDecomp.Wram.FastArithHook

/-!
# Stored chipping split with its local edge-label update

Lemma 11.4 splits the selected torso and uses the returned moved-edge labels
to keep its local search stores in correspondence with the arena. This
caller reads the two boundary labels from the new half-edges. Its contract
retains the complete stored-split postcondition and all three label arrays.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Stored split inputs and the local/arena label arrays that accompany it. -/
structure ConnChipSplitStepIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  t : ℕ
  C : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ
  parent : List ℕ
  child : List ℕ
  reverse : List ℕ
  parentLocal : ℕ

/-- The exact input to the existing Lemma 8.2 procedure. -/
def ConnChipSplitStepIn.splitInput (x : ConnChipSplitStepIn) :
    HGraph ℕ ℕ × SBDLayout × SBDState × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  (x.G,x.L,x.S,x.t,x.C,x.vOut,x.bdOut,x.gBdOut,x.touched,x.mapOut)

wram_def connChipSplitStep (splitP labelsP : ℕ)
    (sbdDescP, t, cPtr, cLen, vOutP, bdOutP, gBdOutP, touchedP, mapOutP, outHdrP, out2P, outM2P,
      parentP, childP, reverseP, parentLocal) {
  hdrP := mem[sbdDescP]
  teNew := mem[hdrP+1]
  hTorsoEP := mem[sbdDescP+17]
  result := splitP(sbdDescP, t, cPtr, cLen, vOutP, bdOutP, gBdOutP, touchedP, mapOutP, outHdrP, out2P, outM2P)
  parentArena := mem[hTorsoEP+teNew+teNew]
  childArena := mem[hTorsoEP+teNew+teNew+1]
  z := labelsP(parentP,childP,reverseP,mapOutP,cLen,parentLocal,parentArena,childArena)
  return result
}

/-- The same raw split input and its unchanged capacity reservations suffice
for the label update, with room in the three additional label arrays. -/
def connChipSplitStepSpec (w : ℕ) : Spec ConnChipSplitStepIn where
  pre x args := ⨆ (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (parentP : ℕ) (childP : ℕ) (reverseP : ℕ),
    ⌜args = [x.L.descP,x.t,cP,x.C.length,vOutP,bdOutP,gBdOutP,tcP,moP,ohP,o2P,om2P,
        parentP,childP,reverseP,x.parentLocal] ∧
      x.parentLocal < x.parent.length ∧ x.C.length < x.child.length ∧
      x.S.hg.capE ≤ x.reverse.length ∧
      parentP+x.parent.length < 2^w ∧ childP+x.child.length < 2^w ∧
      reverseP+x.reverse.length < 2^w⌝ *
    (sbdSplitSpec w).pre x.splitInput
      [x.L.descP,x.t,cP,x.C.length,vOutP,bdOutP,gBdOutP,tcP,moP,ohP,o2P,om2P] *
    Assn.list parentP x.parent * Assn.list childP x.child * Assn.list reverseP x.reverse
  post := fun x args r =>
    let G := x.G
    let L := x.L
    let S := x.S
    let t := x.t
    let C := x.C
    let vOut := x.vOut
    let bdOut := x.bdOut
    let gBdOut := x.gBdOut
    let touched := x.touched
    let mapOut := x.mapOut
    ⨆ (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (parentP : ℕ) (childP : ℕ) (reverseP : ℕ)
      (S' : SBDState) (vOut' : List ℕ) (bdOut' : List ℕ) (gBdOut' : List ℕ)
      (touched' : List ℕ) (mapOut' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ),
      let pArena := S'.hTorsoE.getD (2*S.teNext) 0
      let cArena := S'.hTorsoE.getD (2*S.teNext+1) 0
      let sumC := (C.map fun e => (S.hg.toHGraph.inc e).card).sum
      ⌜args = [L.descP, t, cP, C.length, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,parentP,childP,reverseP,x.parentLocal] ∧
        r = S.nodeNext ∧
        IsSplitState S S' t C mapOut' ∧
        S'.ValidAdh G ∧
        S'.hg.capV = S.hg.capV ∧ S'.hg.capE = S.hg.capE ∧ S'.hg.capI = S.hg.capI ∧
        S'.nodeNext = S.nodeNext + 1 ∧
        S'.teNext = S.teNext + 1 ∧
        S'.adhNext ≤ S.adhNext + sumC ∧
        S'.vNext ≤ S.vNext + 2 * sumC ∧
        S'.hg.edgeNext = S.hg.edgeNext + C.length + 2 ∧
        S'.hg.incNext ≤ S.hg.incNext + 3 * sumC ∧
        S'.hg.numEdges = S.hg.numEdges + 2 ∧
        S'.hg.totalInc = S.hg.totalInc + 2 * S.hg.toHGraph.lam C.toFinset ∧
        (∀ lv < S.hg.capV, S'.hg.vDeg.getD lv 0 ≤ S.hg.vDeg.getD lv 0 + C.length + 2) ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        gBdOut'.length = gBdOut.length ∧ touched'.length = touched.length ∧
        mapOut'.length = mapOut.length ∧
        L.AddrsOk S' w ∧ (mapOut'.take C.length).Nodup⌝ *
      sbdAssn L S' * Assn.list cP C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      Assn.list gBdOutP gBdOut' * Assn.list tcP touched' * Assn.list moP mapOut' *
      (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') * (om2P ↦ c0') * (om2P + 1 ↦ c1') *
      Assn.list parentP (x.parent.set x.parentLocal pArena) *
      Assn.list childP ((mapOut'.take C.length ++ x.child.drop C.length).set C.length cArena) *
      Assn.list reverseP (((connChipSplitInversePrefix x.reverse mapOut' C.length).set
        pArena x.parentLocal).set cArena C.length)

end MinorDecomp
