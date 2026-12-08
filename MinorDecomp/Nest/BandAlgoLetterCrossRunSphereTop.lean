/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereTopInit
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereTopSplit
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Crosscap Stage (d) Sphere Builder (`lcRunSphere`)

Implements and verifies the top-level entry procedures for Stage (d) of the crosscap Lemma 10.7
program (`letterCrossSphereDet`, calls 18–21):

1. `lcRunSphereEndPtr` — pure arithmetic helper computing
   `pLvlBuf + lcRunSphereLevelsSpace (3 * n + 2) S nG mG`.
2. `lcRunSphereBody` — partitions `[hp, hp + lcRunSphereTotalSpace n nG mG S)` into the 75-word
   descriptor at `hp`, `pPrepBuf`, `pChordsBuf` (containing `pWork`), `pMapBuf` (containing
   `pPasteBuf` and `pCellsBuf`), and `pLvlBuf`, computes `newHp` via `lcRunSphereEndPtr`, calls
   `lcRunSpherePrep`, `lcRunSphereChords`, `lcRunSphereMap`, `lcRunSphereLevels`, and
   `lcRunSphereWriteDesc`, and returns `newHp`.
3. `lcRunSphere` — reads header parameters `(s, K, nG, mG, r)` from `pCyl` and `pCropDesc` /
   `P_crop`, calls `lcRunSphereTopInit` for `S = lcRunSphereSize idx st`, delegates to
   `lcRunSphereBody`, and returns `newHp`.

Verifies `lcRunSphere_meets_main` against `(lcRunMainSphereSpec w).withCost fun x _ =>
lcRunSphereCost x.1 x.2.1`, using kernel-opaque abstract wrappers (`lcRunSphereBodyAux_meets` and
`lcRunSphereTopAux_meets`) so the `sep_step` proofs never unfold `letterCross*Det` in the kernel.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Pure arithmetic helper computing `pLvlBuf + lcRunSphereLevelsSpace (3 * n + 2) S nG mG`. -/
wram_def lcRunSphereEndPtr (pLvlBuf, n, nG, mG, S) {
  L := 3 * n + 2
  LS := L * S
  Ln := L * nG
  Lm := L * mG
  h1 := pLvlBuf + 278 * S
  h2 := h1 + 172
  h3 := h2 + 24 * LS
  h4 := h3 + 3 * L
  h5 := h4 + 3
  h6 := h5 + 3 * nG
  h7 := h6 + mG
  h8 := h7 + Ln
  h9 := h8 + 2 * Lm
  return h9
}

/-- Constant time bound of `lcRunSphereEndPtr`. -/
def lcRunSphereEndPtrCost : ℕ := 100

/-- Specification of `lcRunSphereEndPtr`. -/
def lcRunSphereEndPtrSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pLvlBuf, n, nG, mG, S) args =>
    ⌜args = [pLvlBuf, n, nG, mG, S] ∧ 1 ≤ S ∧
      pLvlBuf + lcRunSphereLevelsSpace (3 * n + 2) S nG mG < 2 ^ w⌝
  post := fun (pLvlBuf, n, nG, mG, S) args ret =>
    ⌜args = [pLvlBuf, n, nG, mG, S] ∧
      ret = pLvlBuf + lcRunSphereLevelsSpace (3 * n + 2) S nG mG⌝

/-- Body of Stage (d): partitions `[hp, hp + lcRunSphereTotalSpace n nG mG S)`, runs
`prepP`, `chordsP`, `mapP`, `levelsP`, and `descP`, and returns `newHp`. -/
wram_def lcRunSphereBody (endPtrP prepP chordsP mapP levelsP descP : ℕ)
    (n, pCyl, pCropDesc, pRectDesc, pRefDesc, hp, s, K, r, nG, mG, S) {
  pPrepBuf := hp + 75
  nRails := 8 * n
  pCh0 := pPrepBuf + 3 * nG
  pCh1 := pCh0 + 2 * mG
  pChordsBuf := pCh1 + nRails
  pW0 := pChordsBuf + 14 * S
  pWork := pW0 + 161
  pM0 := pChordsBuf + 215 * S
  pMapBuf := pM0 + 285
  pPa0 := pMapBuf + 656 * S
  pPasteBuf := pPa0 + 485
  pCe0 := pPasteBuf + 2692 * S
  pCellsBuf := pCe0 + 1566
  pLv0 := pMapBuf + 3430 * S
  pLvlBuf := pLv0 + 2058
  newHp := endPtrP(pLvlBuf, n, nG, mG, S)
  t := prepP(pCropDesc, pRectDesc, pRefDesc, nG, mG, nRails, pPrepBuf)
  t := chordsP(pCyl, pCropDesc, pRectDesc, pRefDesc, pPrepBuf, s, K, r, n, nG, mG, S, pChordsBuf)
  t := mapP(pCropDesc, pRectDesc, pRefDesc, pWork, nG, mG, S, pMapBuf)
  t := levelsP(pCyl, pCropDesc, pRectDesc, pPrepBuf, pPasteBuf, pCellsBuf, s, K, r, n, nG, mG, S, pLvlBuf)
  t := descP(hp, pRectDesc, n, nG, mG, S)
  return newHp
}

/-- Top-level Stage (d) sphere builder for the crosscap Lemma 10.7 program.
Reads `(s, K, nG, mG, r)`, computes `S = lcRunSphereSize idx st` via `topInitP`, delegates the
workspace partitioning and five sub-stages to `bodyP`, and returns `newHp`. -/
wram_def lcRunSphere (topInitP bodyP : ℕ)
    (p, n, pCyl, pCropDesc, pRectDesc, pRefDesc, hp) {
  s0 := mem[pCyl + 1]
  s1 := mem[pCyl + 2]
  a0 := pCyl + s0
  s := mem[a0]
  K := mem[a0 + 1]
  a1 := pCyl + s1
  nG := mem[a1]
  mG := mem[a1 + 1]
  pPcrop := mem[pCropDesc + 24]
  r := mem[pPcrop]
  S := topInitP(n, pCyl, pCropDesc, pRectDesc, pRefDesc)
  newHp := bodyP(n, pCyl, pCropDesc, pRectDesc, pRefDesc, hp, s, K, r, nG, mG, S)
  return newHp
}

end

/-! ## 1. Verification of `lcRunSphereEndPtr` -/

public theorem lcRunSphereEndPtr_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hproc : p.procs[fn]? = some lcRunSphereEndPtr) :
    Meets w p fn ((lcRunSphereEndPtrSpec w).withCost fun _ _ => lcRunSphereEndPtrCost) := by
  sep_enter ⟨pLvlBuf, n, nG, mG, S⟩ with hS1 hFit
  have hSp : lcRunSphereLevelsSpace (3 * n + 2) S nG mG =
      278 * S + 172 + 2 * nG + 24 * ((3 * n + 2) * S) + 3 * (3 * n + 2 + 1) +
        (3 * n + 2) * nG + 2 * ((3 * n + 2) * mG) + nG + mG := by
    unfold lcRunSphereLevelsSpace; simp only [Nat.mul_assoc]
  rw [hSp] at hFit
  wr_set LSv := (3 * n + 2) * S
  wr_set Lnv := (3 * n + 2) * nG
  wr_set Lmv := (3 * n + 2) * mG
  have hLin : pLvlBuf + (278 * S + 172 + 2 * nG + 24 * LSv + 3 * (3 * n + 2) + 3 +
      Lnv + 2 * Lmv + nG + mG) < 2 ^ w := by wr_omega
  sep_step; subst hL
  sep_step; subst hLS
  sep_step; subst hLn
  sep_step; subst hLm
  sep_step; subst hh1
  sep_step; subst hh2
  sep_step; subst hh3
  sep_step; subst hh4
  sep_step; subst hh5
  sep_step; subst hh6
  sep_step; subst hh7
  sep_step; subst hh8
  sep_step; subst hh9
  unfold lcRunSphereEndPtrCost
  sep_step

/-! ## 2. Private Kernel-Opaque Abstract Proofs for `lcRunSphereBody` and `lcRunSphere` -/

section SphereTopAux

private structure SphereTopAuxIn where
  pVal : ℕ
  nVal : ℕ
  pCyl : ℕ
  pCropDesc : ℕ
  pRectDesc : ℕ
  pRefDesc : ℕ
  hp : ℕ
  rem : ℕ
  s0 : ℕ
  s1 : ℕ
  sVal : ℕ
  KVal : ℕ
  nG : ℕ
  mG : ℕ
  pPcrop : ℕ
  rVal : ℕ
  S : ℕ
  lvlSpace : ℕ
  sphSpace : ℕ
  cylEnc : List ℕ
  cropDesc : List ℕ
  pCropEnc : List ℕ
  initCost : ℕ
  prepCost : ℕ
  chordsCost : ℕ
  mapCost : ℕ
  levelsCost : ℕ
  descCost : ℕ
  sphCost : ℕ
  PIn : Assn
  PCr : Assn
  PRc : Assn
  PRf : Assn
  PHdrRem : Assn
  PInitRO : Assn
  PInitRem : Assn
  PPrepRO : Assn
  PPrepRem : Assn
  PPrepOut : Assn
  PChordsRO : Assn
  PChordsRem : Assn
  PChordsOut : Assn
  PMapRO : Assn
  PMapRem : Assn
  PMapOut : Assn
  PLevelsRO : Assn
  PLevelsRem : Assn
  PLevelsOut : Assn
  PDescRO : Assn
  PDescRem : Assn
  PDescOut : Assn
  PSphTabs : Assn

private def sphereTopAuxPrepPtr (x : SphereTopAuxIn) : ℕ :=
  x.hp + 75

private def sphereTopAuxChordsPtr (x : SphereTopAuxIn) : ℕ :=
  x.hp + 75 + 3 * x.nG + 2 * x.mG + 8 * x.nVal

private def sphereTopAuxWorkPtr (x : SphereTopAuxIn) : ℕ :=
  sphereTopAuxChordsPtr x + 14 * x.S + 161

private def sphereTopAuxMapPtr (x : SphereTopAuxIn) : ℕ :=
  sphereTopAuxChordsPtr x + 215 * x.S + 285

private def sphereTopAuxPastePtr (x : SphereTopAuxIn) : ℕ :=
  sphereTopAuxMapPtr x + 656 * x.S + 485

private def sphereTopAuxCellsPtr (x : SphereTopAuxIn) : ℕ :=
  sphereTopAuxPastePtr x + 2692 * x.S + 1566

private def sphereTopAuxLvlPtr (x : SphereTopAuxIn) : ℕ :=
  sphereTopAuxMapPtr x + 3430 * x.S + 2058

private def sphereTopAuxTotSpace (x : SphereTopAuxIn) : ℕ :=
  75 + (3 * x.nG + 2 * x.mG + 8 * x.nVal) + (215 * x.S + 285) + (3430 * x.S + 2058) +
    x.lvlSpace

private def sphereTopAuxBodyCost (x : SphereTopAuxIn) : ℕ :=
  lcRunSphereEndPtrCost + x.prepCost + x.chordsCost + x.mapCost + x.levelsCost + x.descCost + 200

private def sphereTopAuxInitSpec (x : SphereTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.nVal, x.pCyl, x.pCropDesc, x.pRectDesc, x.pRefDesc]⌝ * x.PInitRO
  post := fun () args ret =>
    ⌜args = [x.nVal, x.pCyl, x.pCropDesc, x.pRectDesc, x.pRefDesc] ∧ ret = x.S⌝ * x.PInitRO

private def sphereTopAuxEndPtrSpec (x : SphereTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [sphereTopAuxLvlPtr x, x.nVal, x.nG, x.mG, x.S]⌝
  post := fun () args ret =>
    ⌜args = [sphereTopAuxLvlPtr x, x.nVal, x.nG, x.mG, x.S] ∧
      ret = sphereTopAuxLvlPtr x + x.lvlSpace⌝

private def sphereTopAuxPrepSpec (x : SphereTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.pCropDesc, x.pRectDesc, x.pRefDesc, x.nG, x.mG, 8 * x.nVal,
        sphereTopAuxPrepPtr x]⌝ *
      x.PPrepRO * Assn.free (sphereTopAuxPrepPtr x) (3 * x.nG + 2 * x.mG + 8 * x.nVal)
  post := fun () args _ =>
    ⌜args = [x.pCropDesc, x.pRectDesc, x.pRefDesc, x.nG, x.mG, 8 * x.nVal,
        sphereTopAuxPrepPtr x]⌝ *
      x.PPrepRO * x.PPrepOut

private def sphereTopAuxChordsSpec (x : SphereTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.pCyl, x.pCropDesc, x.pRectDesc, x.pRefDesc, sphereTopAuxPrepPtr x,
        x.sVal, x.KVal, x.rVal, x.nVal, x.nG, x.mG, x.S, sphereTopAuxChordsPtr x]⌝ *
      x.PChordsRO * Assn.free (sphereTopAuxChordsPtr x) (215 * x.S + 285)
  post := fun () args _ =>
    ⌜args = [x.pCyl, x.pCropDesc, x.pRectDesc, x.pRefDesc, sphereTopAuxPrepPtr x,
        x.sVal, x.KVal, x.rVal, x.nVal, x.nG, x.mG, x.S, sphereTopAuxChordsPtr x]⌝ *
      x.PChordsRO * x.PChordsOut

private def sphereTopAuxMapSpec (x : SphereTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.pCropDesc, x.pRectDesc, x.pRefDesc, sphereTopAuxWorkPtr x,
        x.nG, x.mG, x.S, sphereTopAuxMapPtr x]⌝ *
      x.PMapRO * Assn.free (sphereTopAuxMapPtr x) (3430 * x.S + 2058)
  post := fun () args _ =>
    ⌜args = [x.pCropDesc, x.pRectDesc, x.pRefDesc, sphereTopAuxWorkPtr x,
        x.nG, x.mG, x.S, sphereTopAuxMapPtr x]⌝ *
      x.PMapRO * x.PMapOut

private def sphereTopAuxLevelsSpec (x : SphereTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.pCyl, x.pCropDesc, x.pRectDesc, sphereTopAuxPrepPtr x,
        sphereTopAuxPastePtr x, sphereTopAuxCellsPtr x,
        x.sVal, x.KVal, x.rVal, x.nVal, x.nG, x.mG, x.S, sphereTopAuxLvlPtr x]⌝ *
      x.PLevelsRO * Assn.free (sphereTopAuxLvlPtr x) x.lvlSpace
  post := fun () args _ =>
    ⌜args = [x.pCyl, x.pCropDesc, x.pRectDesc, sphereTopAuxPrepPtr x,
        sphereTopAuxPastePtr x, sphereTopAuxCellsPtr x,
        x.sVal, x.KVal, x.rVal, x.nVal, x.nG, x.mG, x.S, sphereTopAuxLvlPtr x]⌝ *
      x.PLevelsRO * x.PLevelsOut

private def sphereTopAuxDescSpec (x : SphereTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.hp, x.pRectDesc, x.nVal, x.nG, x.mG, x.S]⌝ *
      x.PDescRO * Assn.free x.hp 75
  post := fun () args _ =>
    ⌜args = [x.hp, x.pRectDesc, x.nVal, x.nG, x.mG, x.S]⌝ *
      x.PDescRO * x.PDescOut

private def sphereTopAuxBodySpec (x : SphereTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.nVal, x.pCyl, x.pCropDesc, x.pRectDesc, x.pRefDesc, x.hp,
        x.sVal, x.KVal, x.rVal, x.nG, x.mG, x.S]⌝ *
    x.PIn * x.PCr * x.PRc * x.PRf *
    Assn.free x.hp (x.sphSpace + x.rem)
  post := fun () args ret =>
    ⌜args = [x.nVal, x.pCyl, x.pCropDesc, x.pRectDesc, x.pRefDesc, x.hp,
        x.sVal, x.KVal, x.rVal, x.nG, x.mG, x.S] ∧
      ret = x.hp + sphereTopAuxTotSpace x⌝ *
    x.PIn * x.PCr * x.PRc * x.PRf * x.PSphTabs *
    Assn.free (x.hp + sphereTopAuxTotSpace x) x.rem * Assn.gc

private def sphereTopAuxMainSpec (x : SphereTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.pVal, x.nVal, x.pCyl, x.pCropDesc, x.pRectDesc, x.pRefDesc, x.hp]⌝ *
    x.PIn * x.PCr * x.PRc * x.PRf *
    Assn.free x.hp (x.sphSpace + x.rem)
  post := fun () args ret =>
    ⌜args = [x.pVal, x.nVal, x.pCyl, x.pCropDesc, x.pRectDesc, x.pRefDesc, x.hp] ∧
      ret = x.hp + sphereTopAuxTotSpace x⌝ *
    x.PIn * x.PCr * x.PRc * x.PRf * x.PSphTabs *
    Assn.free (x.hp + sphereTopAuxTotSpace x) x.rem * Assn.gc

private lemma free_peel (q a b : ℕ) :
    Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

private theorem sphereTopAux_free_split (x : SphereTopAuxIn)
    (hSpLe : sphereTopAuxTotSpace x ≤ x.sphSpace) :
    Assn.free x.hp (x.sphSpace + x.rem) =
      Assn.free x.hp 75 *
      Assn.free (sphereTopAuxPrepPtr x) (3 * x.nG + 2 * x.mG + 8 * x.nVal) *
      Assn.free (sphereTopAuxChordsPtr x) (215 * x.S + 285) *
      Assn.free (sphereTopAuxMapPtr x) (3430 * x.S + 2058) *
      Assn.free (sphereTopAuxLvlPtr x) x.lvlSpace *
      Assn.free (x.hp + sphereTopAuxTotSpace x) x.rem *
      Assn.free (x.hp + sphereTopAuxTotSpace x + x.rem) (x.sphSpace - sphereTopAuxTotSpace x) := by
  wr_set a1 := 3 * x.nG + 2 * x.mG + 8 * x.nVal
  wr_set a2 := 215 * x.S + 285
  wr_set a3 := 3430 * x.S + 2058
  wr_set a4 := x.lvlSpace
  wr_set a5 := x.sphSpace - sphereTopAuxTotSpace x
  have hsum : x.sphSpace + x.rem = 75 + (a1 + (a2 + (a3 + (a4 + (x.rem + a5))))) := by
    dsimp only [a1, a2, a3, a4, a5]; unfold sphereTopAuxTotSpace at hSpLe ⊢; wr_omega
  rw [hsum, free_peel x.hp 75, free_peel (x.hp + 75) a1, free_peel (x.hp + 75 + a1) a2,
    free_peel (x.hp + 75 + a1 + a2) a3, free_peel (x.hp + 75 + a1 + a2 + a3) a4,
    free_peel (x.hp + 75 + a1 + a2 + a3 + a4) x.rem]
  have hp1 : x.hp + 75 = sphereTopAuxPrepPtr x := rfl
  have hp2 : x.hp + 75 + a1 = sphereTopAuxChordsPtr x := by
    clear hSpLe hsum; dsimp only [a1]; unfold sphereTopAuxChordsPtr; wr_omega
  have hp3 : x.hp + 75 + a1 + a2 = sphereTopAuxMapPtr x := by
    rw [hp2]; clear hSpLe hsum hp2; dsimp only [a2]; unfold sphereTopAuxMapPtr; wr_omega
  have hp4 : x.hp + 75 + a1 + a2 + a3 = sphereTopAuxLvlPtr x := by
    rw [hp3]; clear hSpLe hsum hp3; dsimp only [a3]; unfold sphereTopAuxLvlPtr; wr_omega
  have hp5 : x.hp + 75 + a1 + a2 + a3 + a4 = x.hp + sphereTopAuxTotSpace x := by
    clear hSpLe hsum hp1 hp2 hp3 hp4; dsimp only [a1, a2, a3, a4]; unfold sphereTopAuxTotSpace; wr_omega
  rw [hp5, hp4, hp3, hp2, hp1]
  simp only [mul_assoc]

private theorem sphereTopAux_finish {cred : ℤ} (hcred : 0 ≤ cred)
    {L : List Assn}
    {PIn PCr PRc PRf PPrepOut PChordsOut PMapOut PLevelsOut PDescOut PSphTabs PFree PExtra : Assn}
    (hL : L.prod = (PIn * PCr * PRc * PRf * PFree) *
      (PPrepOut * PChordsOut * PMapOut * PLevelsOut * PDescOut) * PExtra)
    (hRepack : PPrepOut * PChordsOut * PMapOut * PLevelsOut * PDescOut ≤ PSphTabs * Assn.gc)
    (hExtra : PExtra.NoDebt) :
    $ cred * L.prod ≤
    (PIn * PCr * PRc * PRf * PSphTabs * PFree * Assn.gc) * Assn.gc := by
  have hDrop : $ cred * PExtra ≤ Assn.gc := (Assn.noDebt_credits hcred).mul hExtra
  rw [hL]
  calc $ cred * ((PIn * PCr * PRc * PRf * PFree) *
          (PPrepOut * PChordsOut * PMapOut * PLevelsOut * PDescOut) * PExtra)
      = (PIn * PCr * PRc * PRf * PFree) *
          (PPrepOut * PChordsOut * PMapOut * PLevelsOut * PDescOut) * ($ cred * PExtra) := by ac_rfl
    _ ≤ (PIn * PCr * PRc * PRf * PFree) * (PSphTabs * Assn.gc) * Assn.gc :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hRepack) hDrop
    _ = (PIn * PCr * PRc * PRf * PSphTabs * PFree * Assn.gc) * Assn.gc := by ac_rfl

private lemma ptr_bds_aux {hp n nG mG S lv M : ℕ}
    (h : hp + 75 + (3 * nG + 2 * mG + 8 * n) + (215 * S + 285) + (3430 * S + 2058) + lv < M) :
    let ch := hp + 75 + 3 * nG + 2 * mG + 8 * n
    let mp := ch + 215 * S + 285
    let pa := mp + 656 * S + 485
    ch + 215 * S + 285 + (3430 * S + 2058) < M ∧
    mp + 3430 * S + 2058 < M ∧
    pa + 2692 * S + 1566 < M := by
  dsimp only; wr_omega

private theorem lcRunSphereBodyAux_meets {w : ℕ} {p : Program}
    {fn endPtrP prepP chordsP mapP levelsP descP : ℕ} (x : SphereTopAuxIn)
    (hproc : p.procs[fn]? = some (lcRunSphereBody endPtrP prepP chordsP mapP levelsP descP))
    (hS1 : 1 ≤ x.S)
    (hSpLe : sphereTopAuxTotSpace x ≤ x.sphSpace)
    (hFit : x.hp + x.sphSpace + x.rem < 2 ^ w)
    (hSplitPrep : x.PCr * x.PRc * x.PRf = x.PPrepRO * x.PPrepRem)
    (hSplitChords : x.PIn * x.PCr * x.PRc * x.PRf * x.PPrepOut = x.PChordsRO * x.PChordsRem)
    (hSplitMap : x.PCr * x.PRc * x.PRf * x.PChordsOut = x.PMapRO * x.PMapRem)
    (hSplitLevels : x.PIn * x.PCr * x.PRc * x.PPrepOut * x.PMapOut = x.PLevelsRO * x.PLevelsRem)
    (hSplitDesc : x.PRc * x.PChordsOut * x.PMapOut * x.PLevelsOut = x.PDescRO * x.PDescRem)
    (hRepack : x.PPrepOut * x.PChordsOut * x.PMapOut * x.PLevelsOut * x.PDescOut ≤
      x.PSphTabs * Assn.gc)
    (hEndPtr : Meets w p endPtrP ((sphereTopAuxEndPtrSpec x).withCost fun _ _ => lcRunSphereEndPtrCost))
    (hPrep : Meets w p prepP ((sphereTopAuxPrepSpec x).withCost fun _ _ => x.prepCost))
    (hChords : Meets w p chordsP ((sphereTopAuxChordsSpec x).withCost fun _ _ => x.chordsCost))
    (hMap : Meets w p mapP ((sphereTopAuxMapSpec x).withCost fun _ _ => x.mapCost))
    (hLevels : Meets w p levelsP ((sphereTopAuxLevelsSpec x).withCost fun _ _ => x.levelsCost))
    (hDesc : Meets w p descP ((sphereTopAuxDescSpec x).withCost fun _ _ => x.descCost)) :
    Meets w p fn ((sphereTopAuxBodySpec x).withCost fun _ _ => sphereTopAuxBodyCost x) := by
  have hTotFit : x.hp + 75 + (3 * x.nG + 2 * x.mG + 8 * x.nVal) + (215 * x.S + 285) +
      (3430 * x.S + 2058) + x.lvlSpace < 2 ^ w := by
    unfold sphereTopAuxTotSpace at hSpLe; wr_omega
  have hLvlTot : sphereTopAuxLvlPtr x + x.lvlSpace = x.hp + sphereTopAuxTotSpace x := by
    unfold sphereTopAuxLvlPtr sphereTopAuxMapPtr sphereTopAuxChordsPtr sphereTopAuxTotSpace; wr_omega
  have hBPrep : x.hp + 75 = sphereTopAuxPrepPtr x := rfl
  have hBCh : sphereTopAuxPrepPtr x + 3 * x.nG + 2 * x.mG + 8 * x.nVal =
      sphereTopAuxChordsPtr x := rfl
  have hBWork : sphereTopAuxChordsPtr x + 14 * x.S + 161 = sphereTopAuxWorkPtr x := rfl
  have hBMap : sphereTopAuxChordsPtr x + 215 * x.S + 285 = sphereTopAuxMapPtr x := rfl
  have hBPaste : sphereTopAuxMapPtr x + 656 * x.S + 485 = sphereTopAuxPastePtr x := rfl
  have hBCells : sphereTopAuxPastePtr x + 2692 * x.S + 1566 = sphereTopAuxCellsPtr x := rfl
  have hBLvl : sphereTopAuxMapPtr x + 3430 * x.S + 2058 = sphereTopAuxLvlPtr x := rfl
  have ⟨hBd1, hBd2, hBd3⟩ :
      sphereTopAuxChordsPtr x + 215 * x.S + 285 + (3430 * x.S + 2058) < 2 ^ w ∧
      sphereTopAuxMapPtr x + 3430 * x.S + 2058 < 2 ^ w ∧
      sphereTopAuxPastePtr x + 2692 * x.S + 1566 < 2 ^ w :=
    ptr_bds_aux hTotFit
  sep_enter _u
  sep_apply (sphereTopAux_free_split x hSpLe)
  sep_step; rw [hBPrep] at hpPrepBuf; subst hpPrepBuf
  sep_step; subst hnRails
  sep_step; subst hpCh0
  sep_step; subst hpCh1
  sep_step; rw [hBCh] at hpChordsBuf; subst hpChordsBuf
  sep_step; subst hpW0
  sep_step; rw [hBWork] at hpWork; subst hpWork
  sep_step; subst hpM0
  sep_step; rw [hBMap] at hpMapBuf; subst hpMapBuf
  sep_step; subst hpPa0
  sep_step; rw [hBPaste] at hpPasteBuf; subst hpPasteBuf
  sep_step; subst hpCe0
  sep_step; rw [hBCells] at hpCellsBuf; subst hpCellsBuf
  sep_step; subst hpLv0
  sep_step; rw [hBLvl] at hpLvlBuf; subst hpLvlBuf
  clear hS1 hTotFit hSpLe hFit hBPrep hBCh hBWork hBMap hBPaste hBCells hBLvl hBd1 hBd2 hBd3
  -- Call 0: endPtrP
  sep_step from ()
  rw [hLvlTot] at hnewHp; subst hnewHp; clear hLvlTot
  -- Call 1: prepP
  sep_apply hSplitPrep
  sep_step from ()
  sep_apply hSplitPrep.symm
  -- Call 2: chordsP
  sep_apply hSplitChords
  sep_step from ()
  sep_apply hSplitChords.symm
  -- Call 3: mapP
  sep_apply hSplitMap
  sep_step from ()
  sep_apply hSplitMap.symm
  -- Call 4: levelsP
  sep_apply hSplitLevels
  sep_step from ()
  sep_apply hSplitLevels.symm
  -- Call 5: descP
  sep_apply hSplitDesc
  sep_step from ()
  sep_apply hSplitDesc.symm
  -- Return newHp and repack into PSphTabs * free * gc
  refine SE.ret (v := x.hp + sphereTopAuxTotSpace x) (n := 2) (EvalsTo.reg 27) rfl rfl ?_
  dsimp only [Spec.withCost, sphereTopAuxBodySpec, sphereTopAuxBodyCost]
  refine le_trans (sphereTopAux_finish
    (PIn := x.PIn) (PCr := x.PCr) (PRc := x.PRc) (PRf := x.PRf)
    (PFree := Assn.free (x.hp + sphereTopAuxTotSpace x) x.rem)
    (PExtra := Assn.free (x.hp + sphereTopAuxTotSpace x + x.rem) (x.sphSpace - sphereTopAuxTotSpace x))
    (hL := by simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl)
    (hRepack := hRepack) (hExtra := Assn.noDebt_free _ _) ?_) ?_
  · unfold lcRunSphereEndPtrCost; wr_omega
  refine Assn.mul_le_mul_of_le ?_ le_rfl
  exact le_trans (Assn.le_pure_mul
    (And.intro
      (rfl : [x.nVal, x.pCyl, x.pCropDesc, x.pRectDesc, x.pRefDesc, x.hp,
          x.sVal, x.KVal, x.rVal, x.nG, x.mG, x.S] = _)
      (rfl : (Outcome.returned (x.hp + sphereTopAuxTotSpace x)).value = _)) le_rfl)
    (le_of_eq (by simp [mul_assoc, Outcome.value]))

private theorem lcRunSphereTopAux_meets {w : ℕ} {p : Program}
    {fn topInitP bodyP : ℕ} (x : SphereTopAuxIn)
    (hproc : p.procs[fn]? = some (lcRunSphere topInitP bodyP))
    (hCyl1 : 1 < x.cylEnc.length) (hCyl2 : 2 < x.cylEnc.length)
    (hCylS0 : x.s0 + 1 < x.cylEnc.length) (hCylS1 : x.s1 + 1 < x.cylEnc.length)
    (hCylAt1 : x.cylEnc[1]'hCyl1 = x.s0) (hCylAt2 : x.cylEnc[2]'hCyl2 = x.s1)
    (hCylAtS0 : x.cylEnc[x.s0]'(by wr_omega) = x.sVal)
    (hCylAtS01 : x.cylEnc[x.s0 + 1]'hCylS0 = x.KVal)
    (hCylAtS1 : x.cylEnc[x.s1]'(by wr_omega) = x.nG)
    (hCylAtS11 : x.cylEnc[x.s1 + 1]'hCylS1 = x.mG)
    (hCr24 : 24 < x.cropDesc.length) (hCrAt24 : x.cropDesc[24]'hCr24 = x.pPcrop)
    (hPc0 : 0 < x.pCropEnc.length) (hPcAt0 : x.pCropEnc[0]'hPc0 = x.rVal)
    (hCylFit : x.pCyl + x.cylEnc.length < 2 ^ w)
    (hCrFit : x.pCropDesc + x.cropDesc.length < 2 ^ w)
    (hPcFit : x.pPcrop + x.pCropEnc.length < 2 ^ w)
    (hCost : x.initCost + sphereTopAuxBodyCost x + 100 ≤ x.sphCost)
    (hSplitHdr : x.PIn * x.PCr =
      (Assn.list x.pCyl x.cylEnc * Assn.list x.pCropDesc x.cropDesc *
        Assn.list x.pPcrop x.pCropEnc) * x.PHdrRem)
    (hSplitInit : x.PIn * x.PCr * x.PRc * x.PRf = x.PInitRO * x.PInitRem)
    (hInit : Meets w p topInitP ((sphereTopAuxInitSpec x).withCost fun _ _ => x.initCost))
    (hBody : Meets w p bodyP ((sphereTopAuxBodySpec x).withCost fun _ _ => sphereTopAuxBodyCost x)) :
    Meets w p fn ((sphereTopAuxMainSpec x).withCost fun _ _ => x.sphCost) := by
  sep_enter _u
  -- 1. Header loads (s0, s1, a0, s, K, a1, nG, mG, pPcrop, r)
  sep_apply hSplitHdr
  sep_step; rw [hCylAt1] at hs0; subst hs0
  sep_step; rw [hCylAt2] at hs1; subst hs1
  sep_step; subst ha0
  sep_step; rw [hCylAtS0] at hs; subst hs
  sep_step; rw [hCylAtS01] at hK; subst hK
  sep_step; subst ha1
  sep_step; rw [hCylAtS1] at hnG; subst hnG
  sep_step; rw [hCylAtS11] at hmG; subst hmG
  sep_step; rw [hCrAt24] at hpPcrop; subst hpPcrop
  sep_step; rw [hPcAt0] at hr; subst hr
  sep_apply hSplitHdr.symm
  -- 2. Call topInitP
  sep_apply hSplitInit
  sep_step from ()
  sep_apply hSplitInit.symm
  -- 3. Call bodyP and return newHp
  sep_step from ()
  sep_step

end SphereTopAux

/-! ## 3. Concrete Top-Level Instantiation (`lcRunSphere_meets_main`) -/

section SphereTopConcrete

private theorem sphereTop_ptr_eqs (hp n nG mG S : ℕ) :
    hp + 75 = lcRunSphPrepPtr hp ∧
    hp + 75 + 3 * nG + 2 * mG + 8 * n = lcRunSphChordsPtr hp n nG mG ∧
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 14 * S + 161 = lcRunSphWorkPtr hp n nG mG S ∧
    lcRunSphChordsPtr hp n nG mG + 24 + 14 * S + 137 = lcRunSphWorkPtr hp n nG mG S ∧
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 215 * S + 285 = lcRunSphMapPtr hp n nG mG S ∧
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 215 * S + 285 + 656 * S + 485 =
      lcRunSphMapPtr hp n nG mG S + lcRunMapPasteOff S ∧
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 215 * S + 285 + 656 * S + 485 + 2692 * S + 1566 =
      lcRunSphMapPtr hp n nG mG S + lcRunMapCellsOff S ∧
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 215 * S + 285 + 3430 * S + 2058 =
      lcRunSphLvlPtr hp n nG mG S ∧
    lcRunSphereChordsSpace S = 215 * S + 285 ∧
    lcRunSphereMapSpace S = 3430 * S + 2058 ∧
    75 + (3 * nG + 2 * mG + 8 * n) + (215 * S + 285) + (3430 * S + 2058) +
      lcRunSphereLevelsSpace (3 * n + 2) S nG mG = lcRunSphereTotalSpace n nG mG S := by
  simp only [lcRunSphPrepPtr, lcRunSphChordsPtr, lcRunSphWorkPtr, lcRunSphMapPtr, lcRunSphLvlPtr,
    lcRunMapPasteOff, lcRunMapCellsOff, lcRunSphereChordsSpace, lcRunSphereChordsCopySpace,
    lcRunChordsWorkSpace, lcRunSphereMapSpace, lcRunSphereTotalSpace]
  refine ⟨trivial, trivial, by wr_omega, trivial, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    trivial, by wr_omega⟩

private lemma slt_of_tot {hp n nG mG S tot sp rem M : ℕ}
    (h1 : 75 + (3 * nG + 2 * mG + 8 * n) + (215 * S + 285) + (3430 * S + 2058) +
      lcRunSphereLevelsSpace (3 * n + 2) S nG mG = tot)
    (h2 : tot ≤ sp) (h3 : hp + sp + rem < M) : S < M := by wr_omega

private lemma lvl_fit_of_tot {hp n nG mG S tot sp rem M : ℕ}
    (h1 : 75 + (3 * nG + 2 * mG + 8 * n) + (215 * S + 285) + (3430 * S + 2058) +
      lcRunSphereLevelsSpace (3 * n + 2) S nG mG = tot)
    (h2 : tot ≤ sp) (h3 : hp + sp + rem < M) :
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 215 * S + 285 + 3430 * S + 2058 +
      lcRunSphereLevelsSpace (3 * n + 2) S nG mG < M := by wr_omega

private lemma cost_with_body {c0 c1 c2 c3 c4 c5 cAll : ℕ}
    (h : c0 + c1 + c2 + c3 + c4 + c5 + 1000 ≤ cAll) :
    c0 + (lcRunSphereEndPtrCost + c1 + c2 + c3 + c4 + c5 + 200) + 100 ≤ cAll := by
  unfold lcRunSphereEndPtrCost; wr_omega

private theorem sphereTop_prep_slots (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs) :
    let u := lcRunSphPrepIn idx st ptCr ptRc ptRf
    u.nG = idx.S.graph.n ∧ u.mG = idx.S.graph.m ∧
    u.dCrop[0]! = ptCr.pOmG ∧ u.dCrop[13]! = ptCr.pOutEF ∧ u.dCrop[14]! = ptCr.pOutEO ∧
    u.dRect[3]! = ptRc.pRailsS ∧ u.dRect[14]! = ptRc.pRectEF ∧ u.dRect[15]! = ptRc.pRectEO ∧
    u.dRef[3]! = ptRf.pALb ∧ u.dRef[10]! = ptRf.pRLb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sphereTop_chords_slots (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (hMA : (letterCrossCropDet idx).hole_out < (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hMR : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    let u := lcRunSphChordsIn idx st ptCr ptRc ptRf hMA hMR
    u.s = idx.s ∧ u.K = idx.K ∧ u.r = idx.r ∧ u.n = idx.n ∧
    u.nG = idx.S.graph.n ∧ u.mG = idx.S.graph.m ∧ u.S = lcRunSphereSize idx st ∧
    u.dCrop[0]! = ptCr.pOmG ∧
    u.dRect[2]! = ptRc.pSelAll ∧ u.dRect[3]! = ptRc.pRailsS ∧
    u.dRect[18]! = ptRc.pInX ∧ u.dRect[19]! = ptRc.pInR ∧
    u.dRect[20]! = ptRc.pInY ∧ u.dRect[21]! = ptRc.pInL ∧
    u.dRef[0]! = ptRf.pAT0 ∧ u.dRef[1]! = ptRf.pAT1 ∧ u.dRef[2]! = ptRf.pAT2 ∧
    u.dRef[3]! = ptRf.pALb ∧ u.dRef[6]! = ptRf.pChordA ∧
    u.dRef[7]! = ptRf.pRT0 ∧ u.dRef[8]! = ptRf.pRT1 ∧ u.dRef[9]! = ptRf.pRT2 ∧
    u.dRef[10]! = ptRf.pRLb ∧ u.dRef[13]! = ptRf.pChordR :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sphereTop_other_fields (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs) (hp : ℕ)
    (hMA : (letterCrossCropDet idx).hole_out < (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hMR : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    let uMap := lcRunSphMapIn idx st ptCr ptRc ptRf hMA hMR
    let uLvl := lcRunSphLevelsIn idx st ptCr ptRc
    let uDesc := lcRunSphDescBIn idx st ptRc hp hMA hMR
    uMap.nG = idx.S.graph.n ∧ uMap.mG = idx.S.graph.m ∧ uMap.S = lcRunSphereSize idx st ∧
    uLvl.s = idx.s ∧ uLvl.K = idx.K ∧ uLvl.r = idx.r ∧ uLvl.n = idx.n ∧
    uLvl.nG = idx.S.graph.n ∧ uLvl.mG = idx.S.graph.m ∧
    uLvl.S = lcRunSphereSize idx st ∧ uLvl.L = 3 * idx.n + 2 ∧
    uDesc.hp = hp ∧ uDesc.n = idx.n ∧ uDesc.nG = idx.S.graph.n ∧
    uDesc.mG = idx.S.graph.m ∧ uDesc.S = lcRunSphereSize idx st ∧
    (lcRunCropDesc idx ptCr).length = 46 ∧
    (lcRunCropDesc idx ptCr)[24]'(by unfold lcRunCropDesc; simp) = ptCr.pPcrop ∧
    (lcRunSphereBuildPtrs hp idx.n idx.S.graph.n idx.S.graph.m (lcRunSphereSize idx st)).pDesc = hp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet lcRunSphChordTab lcRunSphereSize lcRunStageSize
  lcRunSphereSpace lcRunSphereCost lcRunSphereTotalSpace lcRunSphereBuildPtrs
  lcRunInputTabs lcRunCropTabs lcRunRectTabs lcRunRefineTabs lcRunSphereTabs
  lcRunCropDesc lcRunRectDesc lcRunRefineDesc lcRunSphereDesc
  lcRunSpherePrepOut lcRunSphereChordsOut lcRunSphereMapOut lcRunSphereLevelsOut
  lcRunSphereChordsRO lcRunSphereMapRO lcRunSphereLevelsRO lcRunSphereDescBRO
  lcRunSphPrepIn lcRunSphBuildChordsIn lcRunSphChordsIn lcRunSphMapIn
  lcRunSphLevelsIn lcRunSphDescBIn
  lcRunSphereTopInitCost lcRunSpherePrepCost lcRunSphereChordsCost
  lcRunSphereMapCost lcRunSphereLevelsCost lcRunSphereWriteDescCost

set_option maxHeartbeats 400000 in
/-- **Top-level verification of `lcRunSphere` against `lcRunMainSphereSpec`:**
meets `(lcRunMainSphereSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1` given the verified
Stage (d) procedures `lcRunSphereTopInit`, `lcRunSphereEndPtr`, `lcRunSphereBody`,
`lcRunSpherePrep`, `lcRunSphereChords`, `lcRunSphereMap`, `lcRunSphereLevels`, and
`lcRunSphereWriteDesc`. -/
public theorem lcRunSphere_meets_main {w : ℕ} {p : Program}
    {fn topInitP bodyP endPtrP prepP chordsP mapP levelsP descP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunSphere topInitP bodyP))
    (hBodyProc : p.procs[bodyP]? = some (lcRunSphereBody endPtrP prepP chordsP mapP levelsP descP))
    (hInit : Meets w p topInitP
      ((lcRunSphereTopInitSpec w).withCost fun _ _ => lcRunSphereTopInitCost))
    (hEndPtr : Meets w p endPtrP
      ((lcRunSphereEndPtrSpec w).withCost fun _ _ => lcRunSphereEndPtrCost))
    (hPrep : Meets w p prepP
      ((lcRunSpherePrepSpec w).withCost fun x _ => lcRunSpherePrepCost x))
    (hChords : Meets w p chordsP
      ((lcRunSphereChordsSpec w).withCost fun x _ => lcRunSphereChordsCost x))
    (hMap : Meets w p mapP
      ((lcRunSphereMapSpec w).withCost fun x _ => lcRunSphereMapCost x.S))
    (hLevels : Meets w p levelsP
      ((lcRunSphereLevelsSpec w).withCost fun x _ => lcRunSphereLevelsCost x.L x.S))
    (hDesc : Meets w p descP
      ((lcRunSphereWriteDescSpec w).withCost fun _ _ => lcRunSphereWriteDescCost)) :
    Meets w p fn ((lcRunMainSphereSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1) := by
  refine ⟨lcRunSphere topInitP bodyP, hproc, ?_⟩
  intro ⟨idx, st, ptIn, ptCr, ptRc, ptRf, rem⟩ args st0 ω h0 hf c0 hP hd hin hok hw
  obtain ⟨hregs, hpre0⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lcRunMainSphereSpec] at hpre0
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre1, hcr1⟩ := hpre0
  obtain ⟨hp, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  obtain ⟨⟨hargs, hpre, hℓ, hVal, hInF, hCrF, hRcF, hRfF, hhp⟩, hmem0⟩ :=
    Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpre2)
  have hF := lcRunSphereFacts_of_valid idx hℓ hpre hVal
  have hChordOk := lcRunSphChordOk_of_valid idx hℓ hpre hVal
  have hHdr := lcRunSph_header_facts idx hℓ hpre hVal
  obtain ⟨s0, s1, hCyl1, hCyl2, hCylS0, hCylS1,
    hCylAt1, hCylAt2, hCylAtS0, hCylAtS01, hCylAtS1, hCylAtS11⟩ := hHdr.2.2.2.2.1
  have hPc0 := hHdr.2.2.2.2.2.1
  have hPcAt0 := hHdr.2.2.2.2.2.2
  have hSpLe := lcRunSph_space_le idx st hF
  have hCostLe := lcRunSph_cost_le idx st ptCr ptRc ptRf hF
  have hPrepPre := lcRunSph_prep_pre idx st ptCr ptRc ptRf hp rem hF hCrF hRcF hRfF hhp
  have hChordsPre := lcRunSph_chords_pre w idx st ptIn ptCr ptRc ptRf hp rem hF hInF hCrF hRcF hRfF hhp
  have hMapOut := lcRunSph_map_out_eq idx st ptCr ptRc ptRf hF
  obtain ⟨hEL, -⟩ := hMapOut
  have hMapPre := lcRunSph_map_pre w idx st ptCr ptRc ptRf hp rem hF hCrF hRcF hRfF hhp
  have hLevelsPre := lcRunSph_levels_pre w idx st ptIn ptCr ptRc ptRf hp rem hF hInF hCrF hRcF hhp
  have hDescPre := lcRunSph_desc_pre w idx st ptRc hp rem hF hRcF hhp
  have hPtrsFits := lcRunSph_ptrs_fits w idx st ptCr ptRc ptRf hp rem hF hhp
  obtain ⟨RHdr, hSplitHdr⟩ := lcRunSph_split_hdr idx ptIn ptCr
  obtain ⟨RInit, hSplitInit⟩ := lcRunSph_split_init idx st ptIn ptCr ptRc ptRf
  obtain ⟨RPrep, hSplitPrep⟩ := lcRunSph_split_prep idx st ptCr ptRc ptRf
  obtain ⟨RChords, hSplitChords⟩ :=
    lcRunSph_split_chords idx st ptIn ptCr ptRc ptRf (lcRunSphPrepPtr hp) hF.hMA_val.2.2 hF.hMR_val.2.2
  obtain ⟨RMap, hSplitMap⟩ := lcRunSph_split_map idx st ptCr ptRc ptRf hp hF
  obtain ⟨RLevels, hSplitLevels⟩ :=
    lcRunSph_split_levels idx st ptIn ptCr ptRc ptRf (lcRunSphPrepPtr hp)
      (lcRunSphMapPtr hp idx.n idx.S.graph.n idx.S.graph.m (lcRunSphereSize idx st)) hF hEL
  obtain ⟨RDesc, hSplitDesc⟩ := lcRunSph_split_desc idx st ptCr ptRc ptRf hp hF hEL
  have hRepack := lcRunSph_repack_tabs idx st ptCr ptRc ptRf hp hF hEL
  wr_set nG := idx.S.graph.n
  wr_set mG := idx.S.graph.m
  wr_set S := lcRunSphereSize idx st
  wr_set uPrep := lcRunSphPrepIn idx st ptCr ptRc ptRf
  wr_set uCh := lcRunSphChordsIn idx st ptCr ptRc ptRf hF.hMA_val.2.2 hF.hMR_val.2.2
  wr_set uMap := lcRunSphMapIn idx st ptCr ptRc ptRf hF.hMA_val.2.2 hF.hMR_val.2.2
  wr_set uLvl := lcRunSphLevelsIn idx st ptCr ptRc
  wr_set uDesc := lcRunSphDescBIn idx st ptRc hp hF.hMA_val.2.2 hF.hMR_val.2.2
  wr_set pPrep := lcRunSphPrepPtr hp
  wr_set pChBuf := lcRunSphChordsPtr hp idx.n nG mG
  wr_set pDescBuf := pChBuf + 24 + 14 * S
  wr_set pWork := pDescBuf + 137
  wr_set pMapBuf := lcRunSphMapPtr hp idx.n nG mG S
  wr_set pLvlBuf := lcRunSphLvlPtr hp idx.n nG mG S
  wr_set ptSp := lcRunSphereBuildPtrs hp idx.n nG mG S
  wr_set chPtrs := lcRunChordsBuildPtrs
    ptCr.pOmG ptRc.pInX ptRc.pInY ptRc.pInR ptRc.pInL
    ptRf.pAT0 ptRf.pAT1 ptRf.pAT2 ptRf.pALb ptRf.pChordA
    ptRf.pRT0 ptRf.pRT1 ptRf.pRT2 ptRf.pRLb ptRf.pChordR
    pPrep pChBuf pWork nG mG S
  obtain ⟨hEqPrep, hEqCh, hEqWork, hWorkEq, hEqMap, hEqPaste, hEqCells, hEqLvl,
    hChSp, hMapSp, hTotEq⟩ := sphereTop_ptr_eqs hp idx.n nG mG S
  obtain ⟨hPrepN, hPrepM, hPrCr0, hPrCr13, hPrCr14, hPrRc3, hPrRc14, hPrRc15, hPrRf3, hPrRf10⟩ :=
    sphereTop_prep_slots idx st ptCr ptRc ptRf
  obtain ⟨hChS, hChK, hChR, hChN, hChNG, hChMG, hChSz,
    hChCr0, hChRc2, hChRc3, hChRc18, hChRc19, hChRc20, hChRc21,
    hChRf0, hChRf1, hChRf2, hChRf3, hChRf6, hChRf7, hChRf8, hChRf9, hChRf10, hChRf13⟩ :=
    sphereTop_chords_slots idx st ptCr ptRc ptRf hF.hMA_val.2.2 hF.hMR_val.2.2
  obtain ⟨hMapNG, hMapMG, hMapSz, hLvlS, hLvlK, hLvlR, hLvlN, hLvlNG, hLvlMG, hLvlSz, hLvlL,
    hDescHp, hDescN, hDescNG, hDescMG, hDescSz, hCrLen, hCrAt24, hPtSpDesc⟩ :=
    sphereTop_other_fields idx st ptCr ptRc ptRf hp hF.hMA_val.2.2 hF.hMR_val.2.2
  have hrL : uPrep.rails_S.length = 8 * idx.n := by
    dsimp only [uPrep]; unfold lcRunSphPrepIn; exact hF.hRailsS.1
  have hCylFit : ptIn.cylPtr + idx.cylEnc.length < 2 ^ w := hInF.1
  have hCrDescFit : ptCr.pDesc + (lcRunCropDesc idx ptCr).length < 2 ^ w := by
    rw [hCrLen]; exact hCrF.1
  have hPcFit : ptCr.pPcrop + (letterCrossCropDet idx).P_crop.encode.length < 2 ^ w :=
    hCrF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let x : SphereTopAuxIn := {
    pVal := idx.p, nVal := idx.n, pCyl := ptIn.cylPtr
    pCropDesc := ptCr.pDesc, pRectDesc := ptRc.pDesc, pRefDesc := ptRf.pDesc
    hp := hp, rem := rem
    s0 := s0, s1 := s1, sVal := idx.s, KVal := idx.K, nG := nG, mG := mG
    pPcrop := ptCr.pPcrop, rVal := idx.r, S := S
    lvlSpace := lcRunSphereLevelsSpace (3 * idx.n + 2) S nG mG
    sphSpace := lcRunSphereSpace idx st
    cylEnc := idx.cylEnc, cropDesc := lcRunCropDesc idx ptCr
    pCropEnc := (letterCrossCropDet idx).P_crop.encode
    initCost := lcRunSphereTopInitCost
    prepCost := lcRunSpherePrepCost uPrep
    chordsCost := lcRunSphereChordsCost uCh
    mapCost := lcRunSphereMapCost S
    levelsCost := lcRunSphereLevelsCost (3 * idx.n + 2) S
    descCost := lcRunSphereWriteDescCost
    sphCost := lcRunSphereCost idx st
    PIn := lcRunInputTabs idx ptIn, PCr := lcRunCropTabs idx ptCr
    PRc := lcRunRectTabs idx st ptRc, PRf := lcRunRefineTabs idx st ptRf
    PHdrRem := RHdr
    PInitRO := Assn.list ptIn.cylPtr idx.cylEnc *
      Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
      Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf)
    PInitRem := RInit
    PPrepRO :=
      let eOut := uPrep.outerCells.map Cell.edges
      let eRect := uPrep.rectCells.map Cell.edges
      Assn.list ptCr.pDesc uPrep.dCrop * Assn.list ptRc.pDesc uPrep.dRect *
      Assn.list ptRf.pDesc uPrep.dRef *
      Assn.list ptCr.pOmG uPrep.Ω_g *
      Assn.list ptCr.pOutEF eOut.flatten * Assn.list ptCr.pOutEO (csrListOffs eOut) *
      Assn.list ptRc.pRailsS (Transaction.mk uPrep.rails_S).encode *
      Assn.list ptRc.pRectEF eRect.flatten * Assn.list ptRc.pRectEO (csrListOffs eRect) *
      Assn.list ptRf.pALb (nodeMapLabEnc uPrep.M_A) *
      Assn.list ptRf.pRLb (nodeMapLabEnc uPrep.M_R)
    PPrepRem := RPrep
    PPrepOut := lcRunSpherePrepOut uPrep pPrep
    PChordsRO := lcRunSphereChordsRO uCh ptIn.cylPtr ptCr.pDesc ptRc.pDesc ptRf.pDesc pPrep
      ptCr.pOmG ptRc.pInX ptRc.pInY ptRc.pInR ptRc.pInL ptRc.pSelAll ptRc.pRailsS
      ptRf.pAT0 ptRf.pAT1 ptRf.pAT2 ptRf.pALb ptRf.pChordA
      ptRf.pRT0 ptRf.pRT1 ptRf.pRT2 ptRf.pRLb ptRf.pChordR
    PChordsRem := RChords
    PChordsOut := lcRunSphereChordsOut uCh chPtrs pDescBuf
    PMapRO := lcRunSphereMapRO uMap ptCr.pDesc ptRc.pDesc ptRf.pDesc pWork
    PMapRem := RMap
    PMapOut := lcRunSphereMapOut uMap pMapBuf hEL
    PLevelsRO := lcRunSphereLevelsRO uLvl ptIn.cylPtr ptCr.pDesc ptRc.pDesc pPrep
      (pMapBuf + lcRunMapPasteOff S) (pMapBuf + lcRunMapCellsOff S)
    PLevelsRem := RLevels
    PLevelsOut := lcRunSphereLevelsOut uLvl pLvlBuf
    PDescRO := lcRunSphereDescBRO uDesc ptRc.pDesc
    PDescRem := RDesc
    PDescOut := Assn.list hp (uDesc.pref40 ++ uDesc.tail35)
    PSphTabs := lcRunSphereTabs idx st ptSp
  }
  have hAuxTotEq : sphereTopAuxTotSpace x = lcRunSphereTotalSpace idx.n nG mG S := hTotEq
  have hSltW : S < 2 ^ w := slt_of_tot hTotEq hSpLe hhp
  have hS1 : 1 ≤ S := Nat.le_trans (by decide) (lcRunSph_S_basic idx st hF).1
  have hLvlFit : sphereTopAuxLvlPtr x + lcRunSphereLevelsSpace (3 * idx.n + 2) S nG mG < 2 ^ w := by
    dsimp only [sphereTopAuxLvlPtr, sphereTopAuxMapPtr, sphereTopAuxChordsPtr, x]
    exact lvl_fit_of_tot hTotEq hSpLe hhp
  -- Wrap each of the 7 sub-procedure Meets into its abstract Spec Unit
  have hInitAux : Meets w p topInitP ((sphereTopAuxInitSpec x).withCost fun _ _ => x.initCost) := by
    obtain ⟨b0, hp0, ht0⟩ := hInit
    refine ⟨b0, hp0, fun () a => ?_⟩
    refine Tri.mono_post (Tri.mono_pre (ht0 (idx, st, ptIn, ptCr, ptRc, ptRf) a) ?_) ?_
    · intro ρ h c hh
      dsimp only [Spec.withCost, sphereTopAuxInitSpec, lcRunSphereTopInitSpec, x] at hh ⊢
      obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
      obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
      obtain ⟨harg, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpreA1)
      refine Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl, ?_, hcrA1⟩
      simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
        ⟨⟨harg, hpre, hℓ, hVal, hInF, hCrF.1, hRcF.1, hRfF.1, hSltW⟩, hmem⟩
    · intro o ρ
      dsimp only [Spec.withCost, sphereTopAuxInitSpec, lcRunSphereTopInitSpec, x]
      exact le_of_eq (by simp only [mul_assoc]; rfl)
  have hEndPtrAux : Meets w p endPtrP
      ((sphereTopAuxEndPtrSpec x).withCost fun _ _ => lcRunSphereEndPtrCost) := by
    obtain ⟨b0, hp0, ht0⟩ := hEndPtr
    refine ⟨b0, hp0, fun () a => ?_⟩
    refine Tri.mono_post (Tri.mono_pre (ht0 (sphereTopAuxLvlPtr x, idx.n, nG, mG, S) a) ?_) ?_
    · intro ρ h c hh
      dsimp only [Spec.withCost, sphereTopAuxEndPtrSpec, lcRunSphereEndPtrSpec, x] at hh ⊢
      obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
      obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
      obtain ⟨harg, hmem⟩ := hpreA1
      exact Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl,
        ⟨⟨harg, hS1, hLvlFit⟩, hmem⟩, hcrA1⟩
    · intro o ρ
      dsimp only [Spec.withCost, sphereTopAuxEndPtrSpec, lcRunSphereEndPtrSpec, x]
      exact le_rfl
  have hPrepAux : Meets w p prepP ((sphereTopAuxPrepSpec x).withCost fun _ _ => x.prepCost) := by
    obtain ⟨b0, hp0, ht0⟩ := hPrep
    refine ⟨b0, hp0, fun () a => ?_⟩
    by_cases ha : a = [ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, nG, mG, 8 * idx.n, hp + 75]
    · subst ha
      have hPrepSp : lcRunSpherePrepSpace uPrep.nG uPrep.mG uPrep.rails_S.length =
          3 * nG + 2 * mG + 8 * idx.n := by
        unfold lcRunSpherePrepSpace; rw [hPrepN, hPrepM, hrL]
      refine Tri.mono_post (Tri.mono_pre (ht0 uPrep [ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, nG, mG, 8 * idx.n, hp + 75]) ?_) ?_
      · intro ρ h c hh
        dsimp only [Spec.withCost, sphereTopAuxPrepSpec, lcRunSpherePrepSpec,
          sphereTopAuxPrepPtr, x] at hh ⊢
        obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
        obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
        obtain ⟨harg, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpreA1)
        refine Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl, ?_, hcrA1⟩
        refine (Assn.iSup_apply _ _ _).mpr ⟨ptCr.pDesc, (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pDesc,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pDesc, (Assn.iSup_apply _ _ _).mpr ⟨pPrep,
          (Assn.iSup_apply _ _ _).mpr ⟨ptCr.pOmG, (Assn.iSup_apply _ _ _).mpr ⟨ptCr.pOutEF,
          (Assn.iSup_apply _ _ _).mpr ⟨ptCr.pOutEO, (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pRailsS,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pRectEF, (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pRectEO,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pALb, (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pRLb,
            ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        rw [← hPrepSp, hEqPrep] at hmem
        simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
          ⟨⟨by rw [hPrepN, hPrepM, hrL, hEqPrep], hPrepPre⟩, hmem⟩
      · intro o ρ
        dsimp only [Spec.withCost, sphereTopAuxPrepSpec, lcRunSpherePrepSpec,
          sphereTopAuxPrepPtr, x]
        refine iSup_le fun pCr' => iSup_le fun pRc' => iSup_le fun pRf' =>
          iSup_le fun pB' => iSup_le fun pOmG' => iSup_le fun pOutEF' =>
          iSup_le fun pOutEO' => iSup_le fun pRlS' => iSup_le fun pRcEF' =>
          iSup_le fun pRcEO' => iSup_le fun pALb' => iSup_le fun pRLb' => ?_
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun h => ?_
        obtain ⟨harg, -, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
        simp only [List.cons.injEq, and_true] at harg
        obtain ⟨rfl, rfl, rfl, -, -, -, hpB⟩ := harg
        rw [hPrCr0] at h0; rw [hPrCr13] at h1; rw [hPrCr14] at h2
        rw [hPrRc3] at h3; rw [hPrRc14] at h4; rw [hPrRc15] at h5
        rw [hPrRf3] at h6; rw [hPrRf10] at h7
        subst h0 h1 h2 h3 h4 h5 h6 h7
        rw [← hpB, hEqPrep]
        exact Assn.le_pure_mul trivial le_rfl
    · intro stA ωA hA hfA cA hPA _ _ _ _
      obtain ⟨-, _, _, _, _, _, _, _, hpre1, -⟩ := Assn.pure_mul_apply.mp hPA
      dsimp only [Spec.withCost, sphereTopAuxPrepSpec, sphereTopAuxPrepPtr, x] at hpre1
      obtain ⟨harg, -⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpre1)
      exact (ha harg).elim
  have hChordsAux : Meets w p chordsP ((sphereTopAuxChordsSpec x).withCost fun _ _ => x.chordsCost) := by
    obtain ⟨b0, hp0, ht0⟩ := hChords
    refine ⟨b0, hp0, fun () a => ?_⟩
    by_cases ha : a = [ptIn.cylPtr, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, hp + 75,
        idx.s, idx.K, idx.r, idx.n, nG, mG, S, hp + 75 + 3 * nG + 2 * mG + 8 * idx.n]
    · subst ha
      refine Tri.mono_post (Tri.mono_pre (ht0 uCh
        [ptIn.cylPtr, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, hp + 75,
          idx.s, idx.K, idx.r, idx.n, nG, mG, S, hp + 75 + 3 * nG + 2 * mG + 8 * idx.n]) ?_) ?_
      · intro ρ h c hh
        dsimp only [Spec.withCost, sphereTopAuxChordsSpec, lcRunSphereChordsSpec,
          sphereTopAuxPrepPtr, sphereTopAuxChordsPtr, x] at hh ⊢
        obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
        obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
        obtain ⟨harg, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpreA1)
        refine Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl, ?_, hcrA1⟩
        refine (Assn.iSup_apply _ _ _).mpr ⟨ptIn.cylPtr, (Assn.iSup_apply _ _ _).mpr ⟨ptCr.pDesc,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pDesc, (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pDesc,
          (Assn.iSup_apply _ _ _).mpr ⟨pPrep, (Assn.iSup_apply _ _ _).mpr ⟨pChBuf,
          (Assn.iSup_apply _ _ _).mpr ⟨ptCr.pOmG, (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pInX,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pInY, (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pInR,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pInL, (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pSelAll,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pRailsS, (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pAT0,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pAT1, (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pAT2,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pALb, (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pChordA,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pRT0, (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pRT1,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pRT2, (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pRLb,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pChordR, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        rw [hChS, hChK, hChR, hChN, hChNG, hChMG, hChSz, hChSp]
        rw [hEqCh] at hmem
        simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
          ⟨⟨by rw [hEqCh, hEqPrep], hChordsPre⟩, hmem⟩
      · intro o ρ
        dsimp only [Spec.withCost, sphereTopAuxChordsSpec, lcRunSphereChordsSpec,
          sphereTopAuxPrepPtr, sphereTopAuxChordsPtr, x]
        refine iSup_le fun pCy' => iSup_le fun pCr' => iSup_le fun pRc' =>
          iSup_le fun pRf' => iSup_le fun pPr' => iSup_le fun pB' =>
          iSup_le fun pOmG' => iSup_le fun pInX' => iSup_le fun pInY' =>
          iSup_le fun pInR' => iSup_le fun pInL' => iSup_le fun pSel' =>
          iSup_le fun pRlS' => iSup_le fun pAT0' => iSup_le fun pAT1' =>
          iSup_le fun pAT2' => iSup_le fun pALb' => iSup_le fun pChA' =>
          iSup_le fun pRT0' => iSup_le fun pRT1' => iSup_le fun pRT2' =>
          iSup_le fun pRLb' => iSup_le fun pChR' => ?_
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun h => ?_
        obtain ⟨harg, -, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
        simp only [List.cons.injEq, and_true] at harg
        obtain ⟨rfl, rfl, rfl, rfl, hpPr, -, -, -, -, -, -, -, hpB⟩ := harg
        rw [hChCr0] at h0; rw [hChRc2] at h1; rw [hChRc3] at h2
        rw [hChRc18] at h3; rw [hChRc19] at h4; rw [hChRc20] at h5; rw [hChRc21] at h6
        rw [hChRf0] at h7; rw [hChRf1] at h8; rw [hChRf2] at h9; rw [hChRf3] at h10
        rw [hChRf6] at h11; rw [hChRf7] at h12; rw [hChRf8] at h13; rw [hChRf9] at h14
        rw [hChRf10] at h15; rw [hChRf13] at h16
        subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
        rw [← hpPr, ← hpB, hEqCh, hEqPrep, hChNG, hChMG, hChSz]
        exact Assn.le_pure_mul trivial le_rfl
    · intro stA ωA hA hfA cA hPA _ _ _ _
      obtain ⟨-, _, _, _, _, _, _, _, hpre1, -⟩ := Assn.pure_mul_apply.mp hPA
      dsimp only [Spec.withCost, sphereTopAuxChordsSpec, sphereTopAuxPrepPtr,
        sphereTopAuxChordsPtr, x] at hpre1
      obtain ⟨harg, -⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpre1)
      exact (ha harg).elim
  have hMapAux : Meets w p mapP ((sphereTopAuxMapSpec x).withCost fun _ _ => x.mapCost) := by
    obtain ⟨b0, hp0, ht0⟩ := hMap
    refine ⟨b0, hp0, fun () a => ?_⟩
    by_cases ha : a = [ptCr.pDesc, ptRc.pDesc, ptRf.pDesc,
        hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 14 * S + 161, nG, mG, S,
        hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 215 * S + 285]
    · subst ha
      refine Tri.mono_post (Tri.mono_pre (ht0 uMap
        [ptCr.pDesc, ptRc.pDesc, ptRf.pDesc,
          hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 14 * S + 161, nG, mG, S,
          hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 215 * S + 285]) ?_) ?_
      · intro ρ h c hh
        dsimp only [Spec.withCost, sphereTopAuxMapSpec, lcRunSphereMapSpec,
          sphereTopAuxWorkPtr, sphereTopAuxMapPtr, sphereTopAuxChordsPtr, x] at hh ⊢
        obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
        obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
        obtain ⟨harg, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpreA1)
        rw [hMapSz]
        refine Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl, ?_, hcrA1⟩
        refine (Assn.iSup_apply _ _ _).mpr ⟨ptCr.pDesc, (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pDesc,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRf.pDesc, (Assn.iSup_apply _ _ _).mpr ⟨pWork,
          (Assn.iSup_apply _ _ _).mpr ⟨pMapBuf, ?_⟩⟩⟩⟩⟩
        have hPW : pWork = lcRunSphWorkPtr hp idx.n nG mG S := hWorkEq
        rw [hMapNG, hMapMG, hMapSp, hPW]
        rw [hPW, hEqMap] at hmem
        simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
          ⟨⟨by rw [hEqWork, hEqMap], hMapPre⟩, hmem⟩
      · intro o ρ
        dsimp only [Spec.withCost, sphereTopAuxMapSpec, lcRunSphereMapSpec,
          sphereTopAuxWorkPtr, sphereTopAuxMapPtr, sphereTopAuxChordsPtr, x]
        refine iSup_le fun pCr' => iSup_le fun pRc' => iSup_le fun pRf' =>
          iSup_le fun pWk' => iSup_le fun pMB' => ?_
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun h => ?_
        obtain ⟨harg, -⟩ := h
        simp only [List.cons.injEq, and_true] at harg
        obtain ⟨rfl, rfl, rfl, hpWk, -, -, -, hpMB⟩ := harg
        simp only [hEL, ↓reduceDIte]
        rw [← hpWk, ← hpMB, hEqWork, ← hWorkEq, hEqMap]
        exact Assn.le_pure_mul trivial le_rfl
    · intro stA ωA hA hfA cA hPA _ _ _ _
      obtain ⟨-, _, _, _, _, _, _, _, hpre1, -⟩ := Assn.pure_mul_apply.mp hPA
      dsimp only [Spec.withCost, sphereTopAuxMapSpec, sphereTopAuxWorkPtr,
        sphereTopAuxMapPtr, sphereTopAuxChordsPtr, x] at hpre1
      obtain ⟨harg, -⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpre1)
      exact (ha harg).elim
  have hLevelsAux : Meets w p levelsP ((sphereTopAuxLevelsSpec x).withCost fun _ _ => x.levelsCost) := by
    obtain ⟨b0, hp0, ht0⟩ := hLevels
    refine ⟨b0, hp0, fun () a => ?_⟩
    by_cases ha : a = [ptIn.cylPtr, ptCr.pDesc, ptRc.pDesc, hp + 75,
        hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 215 * S + 285 + 656 * S + 485,
        hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 215 * S + 285 + 656 * S + 485 + 2692 * S + 1566,
        idx.s, idx.K, idx.r, idx.n, nG, mG, S,
        hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 215 * S + 285 + 3430 * S + 2058]
    · subst ha
      refine Tri.mono_post (Tri.mono_pre (ht0 uLvl
        [ptIn.cylPtr, ptCr.pDesc, ptRc.pDesc, hp + 75,
          hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 215 * S + 285 + 656 * S + 485,
          hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 215 * S + 285 + 656 * S + 485 + 2692 * S + 1566,
          idx.s, idx.K, idx.r, idx.n, nG, mG, S,
          hp + 75 + 3 * nG + 2 * mG + 8 * idx.n + 215 * S + 285 + 3430 * S + 2058]) ?_) ?_
      · intro ρ h c hh
        dsimp only [Spec.withCost, sphereTopAuxLevelsSpec, lcRunSphereLevelsSpec,
          sphereTopAuxPrepPtr, sphereTopAuxPastePtr, sphereTopAuxCellsPtr,
          sphereTopAuxLvlPtr, sphereTopAuxMapPtr, sphereTopAuxChordsPtr, x] at hh ⊢
        obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
        obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
        obtain ⟨harg, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpreA1)
        rw [hLvlL, hLvlSz]
        refine Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl, ?_, hcrA1⟩
        refine (Assn.iSup_apply _ _ _).mpr ⟨ptIn.cylPtr, (Assn.iSup_apply _ _ _).mpr ⟨ptCr.pDesc,
          (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pDesc, (Assn.iSup_apply _ _ _).mpr ⟨pPrep,
          (Assn.iSup_apply _ _ _).mpr ⟨pMapBuf + lcRunMapPasteOff S,
          (Assn.iSup_apply _ _ _).mpr ⟨pMapBuf + lcRunMapCellsOff S,
          (Assn.iSup_apply _ _ _).mpr ⟨pLvlBuf, ?_⟩⟩⟩⟩⟩⟩⟩
        rw [hLvlS, hLvlK, hLvlR, hLvlN, hLvlNG, hLvlMG]
        rw [hEqLvl] at hmem
        simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
          ⟨⟨by rw [hEqCells, hEqPaste, hEqLvl, hEqPrep], hLevelsPre⟩, hmem⟩
      · intro o ρ
        dsimp only [Spec.withCost, sphereTopAuxLevelsSpec, lcRunSphereLevelsSpec,
          sphereTopAuxPrepPtr, sphereTopAuxPastePtr, sphereTopAuxCellsPtr,
          sphereTopAuxLvlPtr, sphereTopAuxMapPtr, sphereTopAuxChordsPtr, x]
        refine iSup_le fun pCy' => iSup_le fun pCr' => iSup_le fun pRc' =>
          iSup_le fun pPr' => iSup_le fun pPa' => iSup_le fun pCe' =>
          iSup_le fun pLv' => ?_
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun h => ?_
        obtain ⟨harg, -⟩ := h
        simp only [List.cons.injEq, and_true] at harg
        obtain ⟨rfl, rfl, rfl, hpPr, hpPa, hpCe, -, -, -, -, -, -, -, hpLv⟩ := harg
        rw [← hpPr, ← hpPa, ← hpCe, ← hpLv, hEqCells, hEqPaste, hEqLvl, hEqPrep]
        exact Assn.le_pure_mul trivial le_rfl
    · intro stA ωA hA hfA cA hPA _ _ _ _
      obtain ⟨-, _, _, _, _, _, _, _, hpre1, -⟩ := Assn.pure_mul_apply.mp hPA
      dsimp only [Spec.withCost, sphereTopAuxLevelsSpec, sphereTopAuxPrepPtr,
        sphereTopAuxPastePtr, sphereTopAuxCellsPtr, sphereTopAuxLvlPtr,
        sphereTopAuxMapPtr, sphereTopAuxChordsPtr, x] at hpre1
      obtain ⟨harg, -⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpre1)
      exact (ha harg).elim
  have hDescAux : Meets w p descP ((sphereTopAuxDescSpec x).withCost fun _ _ => x.descCost) := by
    obtain ⟨b0, hp0, ht0⟩ := hDesc
    refine ⟨b0, hp0, fun () a => ?_⟩
    by_cases ha : a = [hp, ptRc.pDesc, idx.n, nG, mG, S]
    · subst ha
      refine Tri.mono_post (Tri.mono_pre (ht0 uDesc [hp, ptRc.pDesc, idx.n, nG, mG, S]) ?_) ?_
      · intro ρ h c hh
        dsimp only [Spec.withCost, sphereTopAuxDescSpec, lcRunSphereWriteDescSpec, x] at hh ⊢
        obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
        obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
        obtain ⟨harg, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpreA1)
        refine Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl, ?_, hcrA1⟩
        refine (Assn.iSup_apply _ _ _).mpr ⟨ptRc.pDesc, ?_⟩
        rw [← hDescHp] at hmem
        simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
          ⟨⟨by rw [hDescHp, hDescN, hDescNG, hDescMG, hDescSz], hDescPre⟩, hmem⟩
      · intro o ρ
        dsimp only [Spec.withCost, sphereTopAuxDescSpec, lcRunSphereWriteDescSpec, x]
        refine iSup_le fun pRc' => ?_
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun h => ?_
        obtain ⟨harg, -⟩ := h
        simp only [List.cons.injEq, and_true] at harg
        obtain ⟨-, rfl, -, -, -, -⟩ := harg
        rw [hDescHp]
        exact Assn.le_pure_mul trivial le_rfl
    · intro stA ωA hA hfA cA hPA _ _ _ _
      obtain ⟨-, _, _, _, _, _, _, _, hpre1, -⟩ := Assn.pure_mul_apply.mp hPA
      dsimp only [Spec.withCost, sphereTopAuxDescSpec, x] at hpre1
      obtain ⟨harg, -⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpre1)
      exact (ha harg).elim
  -- Compose the two kernel-opaque abstract proofs
  have hBodyAux := lcRunSphereBodyAux_meets x hBodyProc hS1
    (by rw [hAuxTotEq]; exact hSpLe) hhp
    hSplitPrep hSplitChords hSplitMap hSplitLevels hSplitDesc hRepack
    hEndPtrAux hPrepAux hChordsAux hMapAux hLevelsAux hDescAux
  obtain ⟨bAux, hpAux, htAux⟩ := lcRunSphereTopAux_meets x hproc
    hCyl1 hCyl2 hCylS0 hCylS1 hCylAt1 hCylAt2 hCylAtS0 hCylAtS01 hCylAtS1 hCylAtS11
    (by dsimp only [x]; rw [hCrLen]; decide) hCrAt24 hPc0 hPcAt0
    hCylFit hCrDescFit hPcFit (cost_with_body hCostLe)
    hSplitHdr hSplitInit hInitAux hBodyAux
  rw [hpAux] at hproc; injection hproc with hbody; subst hbody
  have hP_aux : (⌜st0.regs = argRegs args⌝ *
      ((sphereTopAuxMainSpec x).withCost fun _ _ => x.sphCost).pre () args)
      (h1.union h2) (c1 + c2) := by
    refine Assn.pure_mul_apply.mpr ⟨hregs, h1, h2, c1, c2, hd12, rfl, rfl, ?_, hcr1⟩
    dsimp only [sphereTopAuxMainSpec, x]
    simpa only [mul_assoc] using Assn.pure_mul_apply.mpr ⟨hargs, hmem0⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    htAux () args st0 ω (h1.union h2) hf (c1 + c2) hP_aux hd hin hok hw
  refine ⟨o, st', k, h', c', hrun, ?_, hd', hin', hok', hk⟩
  obtain ⟨hq1, hq2, cq1, cq2, hdq, rfl, rfl, hqPost, hqGc⟩ := hq
  refine ⟨hq1, hq2, cq1, cq2, hdq, rfl, rfl, ?_, hqGc⟩
  dsimp only [Spec.withCost, sphereTopAuxMainSpec, lcRunMainSphereSpec] at hqPost ⊢
  obtain ⟨⟨harg1, hret⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hqPost)
  rw [hAuxTotEq] at hret hmem
  dsimp only [x] at harg1 hret hmem
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr
    ⟨hp + lcRunSphereTotalSpace idx.n nG mG S,
      (Assn.iSup_apply _ _ _).mpr ⟨ptSp, ?_⟩⟩⟩
  simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
    ⟨⟨harg1, hret, hPtSpDesc, hPtrsFits, hChordOk, Nat.le_add_right _ _,
      Nat.add_le_add_left hSpLe hp⟩, hmem⟩

end SphereTopConcrete

end MinorDecomp
