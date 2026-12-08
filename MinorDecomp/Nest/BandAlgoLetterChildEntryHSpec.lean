/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs2
public import MinorDecomp.Nest.BandAlgoLetterHandleCertDiag
public import MinorDecomp.Nest.BandAlgoGluePlanarRef
import MinorDecomp.Wram.FastArithHook

/-!
# The child cylinder call of the handle program (`lhRunChildCylSpec`)

The handle program (`letterHandleDet`) writes the words `cyl'` of the child cylinder of its band
in call 31, just before `"bandLetterBuild"`. The run takes this call by the spec
`lhRunChildCylSpec`, in the same form as `lcRunChildCylSpec` of the crosscap
(`Nest/BandAlgoLetterCrossRunTabs2.lean`):

* the post writes `(letterHandleDet idx st).cyl'`;
* the pre holds, as pure facts, `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .handle` and the post
  of the strip entry on `st` (`lhRunStripPost`), since the link to the child program goes through
  the certificate of the handle, and the certificate needs these facts. It also holds
  `LhRunSphChordOk idx st`: the chord table of stage (d) reads the chords of the sphere, as the
  packing of the sphere words reads it. Stage (d) proves it.
* the memory is `lhRunChildCylSpace` and the time `lhRunChildCylCost` of the lengths of the
  cylinder words, of the sphere words (`lpSphereWords` of `lhSphRec`) and of the `idx.n` gap
  radial paths.

The call reads the input words, the sphere tables of stage (d) (`lhRunSphereTabs`) and six
tables of stage (f): the opening, the two outstanding masks, the cuts, the joins and the selected
radial paths of `letterHandleOutDet`. These six tables are `lhRunOutAuxTabs`, with a descriptor of
seven words, as for the crosscap.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Pointers to the six tables of stage (f) that call 31 reads: `opening`, `voutMask`,
`eoutMask`, `cut`, `join`, `sel`, and to their descriptor. -/
structure LhRunOutAuxPtrs where
  pDesc : ℕ
  pOpening : ℕ
  pVout : ℕ
  pEout : ℕ
  pCut : ℕ
  pJoin : ℕ
  pSel : ℕ

/-- The descriptor of seven words at `pt.pDesc`:
`[pOpening, pVout, pEout, pCut, pJoin, pSel, out.opening.length]`. -/
noncomputable def lhRunOutAuxDesc (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunOutAuxPtrs) : List ℕ :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let out := letterHandleOutDet idx cr rc sp
  [pt.pOpening, pt.pVout, pt.pEout, pt.pCut, pt.pJoin, pt.pSel, out.opening.length]

/-- The six tables of stage (f) that call 31 reads, with their descriptor. -/
noncomputable def lhRunOutAuxTabs (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunOutAuxPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let out := letterHandleOutDet idx cr rc sp
  Assn.list pt.pDesc (lhRunOutAuxDesc idx st pt) *
  Assn.list pt.pOpening out.opening *
  Assn.list pt.pVout out.voutMask *
  Assn.list pt.pEout out.eoutMask *
  Assn.list pt.pCut out.cut *
  Assn.list pt.pJoin out.join *
  Assn.list pt.pSel out.sel

/-- The tables of `lhRunOutAuxTabs` fit in words of size `w`. -/
def LhRunOutAuxPtrs.Fits (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunOutAuxPtrs) (w : ℕ) : Prop :=
  let G := idx.S.graph
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let out := letterHandleOutDet idx cr rc sp
  pt.pDesc + 7 < 2 ^ w ∧
  pt.pOpening + out.opening.length < 2 ^ w ∧
  pt.pVout + G.n < 2 ^ w ∧
  pt.pEout + G.m < 2 ^ w ∧
  pt.pCut + idx.n < 2 ^ w ∧
  pt.pJoin + idx.n < 2 ^ w ∧
  pt.pSel + idx.n < 2 ^ w

/-- **The chord table of stage (d) reads the chords of the sphere** of
`letterHandleSphereDet`, as `lpPackSphereWords` reads it: the face lists have one entry per cell,
the table has ten words per cell, and `lpChordLookup10` of the table gives `sp.sphChord` on every
pair of terminals of a cell. Stage (d) proves it. -/
noncomputable def LhRunSphChordOk (idx : Lemma107Idx) (st : LetterHandleStripOut) : Prop :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let chTab := lhRunSphChordTab cr rc rfA rfR sp
  sp.sphFaceAs.length = sp.sphCells.length ∧ sp.sphFaceBs.length = sp.sphCells.length ∧
    10 * sp.sphCells.length ≤ chTab.length ∧
    ∀ k < sp.sphCells.length, ∀ a ∈ (sp.sphCells.getD k emptyCell).ports,
      ∀ b ∈ (sp.sphCells.getD k emptyCell).ports,
        lpChordLookup10 chTab k a b = sp.sphChord k a b

/-- The memory of call 31: linear in the words of the cylinder (`cylLen`), the words of the
sphere (`sphLen`) and the number `nG` of gap radial paths, as for the crosscap
(`lcRunChildCylSpace`). -/
def lhRunChildCylSpace (n cylLen sphLen nG : ℕ) : ℕ :=
  400 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- The time of call 31, in the same form as its memory. -/
def lhRunChildCylCost (n cylLen sphLen nG : ℕ) : ℕ :=
  60000 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- **The spec of call 31 of the handle program.** The call takes the input words, the sphere
tables of stage (d), the six tables of stage (f) and free memory at `hpCyl`, under the pure facts
`Lemma107Pre wallBandStepD idx`, `idx.ℓ = .handle`, `lhRunStripPost idx st` and
`LhRunSphChordOk idx st`. It writes `cyl' = (letterHandleDet idx st).cyl'` at `pCyl`, stores
`(pCyl, cyl'.length)` at `(hpCyl, hpCyl + 1)`, and returns `v ≤ hpCyl + cylSpace`. The memory
`cylSpace` is `lhRunChildCylSpace` of the lengths of the cylinder words, of the sphere words
`lpSphereWords (lhSphRec sp out.opening)` and of the `idx.n` gap radial paths; the time is
`lhRunChildCylCost` of the same lengths (by `Spec.withCost`). -/
noncomputable def lhRunChildCylSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunSpherePtrs ×
      LhRunOutAuxPtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptSp, ptAux, rem) args =>
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let out := letterHandleOutDet idx cr rc sp
    let sphLen := (lpSphereWords (lhSphRec (idx := idx) sp out.opening)).length
    let cylSpace := lhRunChildCylSpace idx.n idx.cylEnc.length sphLen idx.n
    ⨆ (hpCyl : ℕ),
      ⌜args = [idx.n, ptIn.cylPtr, ptIn.gapPtr, ptSp.pDesc, ptAux.pDesc, hpCyl] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
        LhRunSphChordOk idx st ∧ ptIn.Fits idx w ∧ ptSp.Fits idx cr rc rfA rfR w ∧
        ptAux.Fits idx st w ∧ hpCyl + cylSpace + rem < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      lhRunInputTabs idx ptIn *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      lhRunOutAuxTabs idx st ptAux *
      Assn.free hpCyl (cylSpace + rem)
  post := fun (idx, st, ptIn, ptSp, ptAux, rem) args v =>
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let out := letterHandleOutDet idx cr rc sp
    let sphLen := (lpSphereWords (lhSphRec (idx := idx) sp out.opening)).length
    let cylSpace := lhRunChildCylSpace idx.n idx.cylEnc.length sphLen idx.n
    let cyl' := (letterHandleDet idx st).cyl'
    ⨆ (hpCyl : ℕ) (pCyl : ℕ),
      ⌜args = [idx.n, ptIn.cylPtr, ptIn.gapPtr, ptSp.pDesc, ptAux.pDesc, hpCyl] ∧
        hpCyl + 2 ≤ pCyl ∧ pCyl + cyl'.length ≤ v ∧ v ≤ hpCyl + cylSpace⌝ *
      lhRunInputTabs idx ptIn *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      lhRunOutAuxTabs idx st ptAux *
      (hpCyl ↦ pCyl) * (hpCyl + 1 ↦ cyl'.length) *
      Assn.block (hpCyl + 2) (pCyl - (hpCyl + 2)) *
      Assn.list pCyl cyl' *
      Assn.block (pCyl + cyl'.length) (v - (pCyl + cyl'.length)) *
      Assn.free v rem

end

end MinorDecomp
