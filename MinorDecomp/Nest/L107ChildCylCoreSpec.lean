module

public import MinorDecomp.Nest.L107ChildPrepSpecs
import MinorDecomp.Wram.FastArithHook

/-!
# Parts-Only Child Cylinder Core Specification (`L107ChildCylCoreSpec`)

Kind-generic Word-RAM specification for `l107ChildCylCore`, valid for EVERY `κ : BandKind`
(`.planar`, `.letter .cross`, `.letter .handle`) and every opening `o : Fin κ.openings`.

Every input part comes by its own pointer; `d.words` is NOT mentioned anywhere in the
arguments, precondition, postcondition, space bound, or time bound. Both the planar wrapper
(`l107ChildCylWords`) and the letter programs (`crossrun` / `handlerun`) call `l107ChildCylCore`
through this contract.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Logical input for `l107ChildCylCore`, valid for any `κ : BandKind` and any opening `o`. -/
abbrev L107CylCoreInput := L107RayInnerInput

/-- Total heap space (`Assn.free hp space`) required by `l107ChildCylCore`, depending only on
`n`, `cylEnc.length`, `B.words.length`, and `nG o` (linear in `(n + 1) * (cylLen + sphLen + nG + 1)`). -/
def l107ChildCylCoreSpace (n cylLen sphLen nG : ℕ) : ℕ :=
  200 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- Time budget required by `l107ChildCylCore`, depending only on `n`, `cylEnc.length`,
`B.words.length`, and `nG o` (linear in `(n + 1) * (cylLen + sphLen + nG + 1)`). -/
def l107ChildCylCoreCost (n cylLen sphLen nG : ℕ) : ℕ :=
  50000 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- Kind-generic, parts-only Word-RAM specification for `l107ChildCylCore`.

* **Arguments (19):**
  `[n, m, o, rev, cylP, cylLen, sphP, sphLen, coreVP, coreEP, regVP, regEP, z2P, sideP,
    gapP, cutP, joinP, nG, hp]`.
* **Precondition:** owns the 11 input arrays (`cylEnc`, `B.words`, `coreV`, `coreE`, `regV`,
  `regE`, `Z₂`, `side`, `gap`, `cut`, `join`) plus `Assn.free hp space` and `cost` credits.
  Does NOT mention `d.words`.
* **Postcondition:** preserves all 11 input arrays unchanged, writes the 8-word header
  `[outP, out.length, rayEndP, nG, vListP, vList.length, eListP, eList.length]` at `hp`,
  followed tightly by `vList`, `eList`, `rayEnds`, and the encoded child cylinder `out`,
  leaves ONE trailing `Assn.block (hp + used) (space - used)`, and returns `hp + used`. -/
noncomputable def l107ChildCylCoreSpec (w : ℕ) : Spec L107CylCoreInput where
  pre := fun s args =>
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let nG := s.nG s.o
    let space := l107ChildCylCoreSpace s.n cylEnc.length B.words.length nG
    let cost := l107ChildCylCoreCost s.n cylEnc.length B.words.length nG
    ⨆ (cylP : ℕ) (sphP : ℕ) (coreVP : ℕ) (coreEP : ℕ) (regVP : ℕ) (regEP : ℕ)
      (z2P : ℕ) (sideP : ℕ) (gapP : ℕ) (cutP : ℕ) (joinP : ℕ) (hp : ℕ),
      ⌜args = [s.n, s.m, s.o.1, (s.d.rev s.o).toNat, cylP, cylEnc.length,
               sphP, B.words.length, coreVP, coreEP, regVP, regEP, z2P, sideP,
               gapP, cutP, joinP, nG, hp] ∧
        s.S.graph.IsValid ∧
        cylP + cylEnc.length < 2 ^ w ∧ sphP + B.words.length < 2 ^ w ∧
        coreVP + nV < 2 ^ w ∧ coreEP + nE < 2 ^ w ∧
        regVP + nV < 2 ^ w ∧ regEP + nE < 2 ^ w ∧
        z2P + nV < 2 ^ w ∧ sideP + nV < 2 ^ w ∧
        gapP + nG < 2 ^ w ∧ cutP + nG < 2 ^ w ∧ joinP + nG < 2 ^ w ∧
        hp + space < 2 ^ w⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      Assn.list coreVP (setMask nV B.coreV) *
      Assn.list coreEP (setMask nE B.coreE) *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
      Assn.list joinP (List.ofFn fun k => s.d.join s.o k) *
      Assn.free hp space *
      $ (cost : ℤ)
  post := fun s args ret =>
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let nG := s.nG s.o
    let space := l107ChildCylCoreSpace s.n cylEnc.length B.words.length nG
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k
    let M_tr := l107ChildTracedMap vList eList (B.l107PeelMap s.m hm) (B.l107PeelOuterF s.m hm).1
      ⟨B.l107PeelCtrPorts s.m hm, V_ctr, E_ctr, (B.l107PeelCenterF s.m hm).1⟩
      (B.l107PeelOrdCells s.m hm) (B.l107PeelIsInt s.m hm) (B.l107PeelOrdCells_face_lt s.m hm)
    ⨆ (cylP : ℕ) (sphP : ℕ) (coreVP : ℕ) (coreEP : ℕ) (regVP : ℕ) (regEP : ℕ)
      (z2P : ℕ) (sideP : ℕ) (gapP : ℕ) (cutP : ℕ) (joinP : ℕ) (hp : ℕ)
      (chData : B.L107SphereChildData s.m s.q (by have := s.hmq; wr_omega)
        V_ctr E_ctr (s.d.rev s.o) vList eList M_tr),
      let out := encodeCylinder chData.ch.T_c chData.ch.hR_c (fun _ => false)
        chData.ch.hN_c (s.d.childRay s.hP s.hmq chData.ch)
      let vListP := hp + 8
      let eListP := vListP + vList.length
      let rayEndP := eListP + eList.length
      let outP := rayEndP + nG
      let used := 8 + vList.length + eList.length + nG + out.length
      ⌜args = [s.n, s.m, s.o.1, (s.d.rev s.o).toNat, cylP, cylEnc.length,
               sphP, B.words.length, coreVP, coreEP, regVP, regEP, z2P, sideP,
               gapP, cutP, joinP, nG, hp] ∧
        used ≤ space ∧ ret = hp + used⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      Assn.list coreVP (setMask nV B.coreV) *
      Assn.list coreEP (setMask nE B.coreE) *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
      Assn.list joinP (List.ofFn fun k => s.d.join s.o k) *
      Assn.list hp [outP, out.length, rayEndP, nG, vListP, vList.length, eListP, eList.length] *
      Assn.list vListP vList *
      Assn.list eListP eList *
      Assn.list rayEndP rayEnds *
      Assn.list outP out *
      Assn.block (hp + used) (space - used)

end

end MinorDecomp
