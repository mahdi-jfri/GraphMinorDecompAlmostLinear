/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelsFacts
public import WordRAM.Sep.Exec
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): one turn of the level loop (statement)

The proof of `lhRunSphereLevels_meets` has two parts. The first lays out the tables, runs the
loop and closes the tables at the end. The second is one turn of the loop: level `i` runs
`lhRunSphLevelStep` and grows the tables by one level. This file states the second part, so
that the two parts can be proved apart.

* `lhRunSphLvBody` is the body of the loop of `lhRunSphereLevels`, with the same registers.
* `lhRunSphLvInv` is the state at the top of turn `i`: the registers, a fact, the credits and the
  atoms. The tables hold the first `i` levels (the definitions of
  `BandAlgoLetterHandleRunSphereLevelsFacts`).
* `LhRunSphLevelsIterMeets` says that one turn takes the state at `i` to the state at `i + 1`.
  It is the premise `hbody` of the loop rule `SE.for_seq_any_words` for this invariant.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The body of the loop of `lhRunSphereLevels`. The registers before the loop are parameters,
in the order of `lhRunSphereLevels.vars`, so the body gets the same register numbers as in
`lhRunSphereLevels`: the counter `i` is register 44, and `pCVSlot`, `u2`, `lenD`, `lenG` are
registers 45 to 48. -/
wram_def lhRunSphLvBody (levelStepP : ℕ) (pLvlIn, hp, pLvlOut, n, N, M, F, capRayBuf,
    capRailBuf, capMid, capD, capCi, pRails0, pRails1, nLv, capDFlat, perScr, pDVFlat, pDVOffs,
    pDEFlat, pDEOffs, pGamFlat, pGamOffs, pInV, pInE, pCoreE, pCoreVTop, pCoreETop, pGamTop,
    pDTopV, pTxOff0, pTxOff1, pCoreVScr, pStepOut, pAllScr, hpEnd, u0, u1, offD, offG, offDTop,
    offGTop, lenDTop, lenGTop, i) {
  mem[pDVOffs + i] := offD
  mem[pDEOffs + i] := offD
  mem[pGamOffs + i] := offG
  pCVSlot := pCoreVScr + i * N
  if i == nLv - 1 {
    pCVSlot := pCoreVTop
    offDTop := offD
    offGTop := offG
  }
  u2 := levelStepP(pLvlIn, pTxOff0, pTxOff1, i,
    pDVFlat + offD, pDEFlat + offD, pGamFlat + offG,
    pInV + i * N, pInE + i * M, pCVSlot, pCoreE + i * M,
    pAllScr + i * perScr, pStepOut)
  lenD := mem[pStepOut + 0]
  lenG := mem[pStepOut + 1]
  if i == nLv - 1 {
    lenDTop := lenD
    lenGTop := lenG
  }
  offD := offD + lenD
  offG := offG + lenG
}

set_option hygiene false in
local notation "PT" => lhRunSphLevelsOutPtrs x hp

set_option hygiene false in
local notation "LvTX0" => (lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD

set_option hygiene false in
local notation "LvTX1" => LvTX0 + 8 * x.n

set_option hygiene false in
local notation "LvCVS" => LvTX1 + 8 * x.n

set_option hygiene false in
local notation "LvSO" => LvCVS + (3 * x.n + 2) * x.N

set_option hygiene false in
local notation "LvAS" => LvSO + 2

set_option hygiene false in
local notation "SCR" => lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid x.capD x.capCi
  x.N x.A_sph.F

set_option hygiene false in
local notation "LvEND" => LvAS + (3 * x.n + 2) * SCR

/-- The state of `lhRunSphereLevels` at the top of turn `i` of its loop, for `i ≤ 3n + 2`.

* The registers: those set before the loop, the offsets `offD`, `offG` of level `i` in the flat
  tables, the offsets and lengths of the top level (set at the last turn), the counter `i`, and
  `b`, the values of `pCVSlot`, `lenD` and `lenG` left by the last turn.
* The fact: `i ≤ 3n + 2`, and the traces of the first `i` levels fit in `capD` words.
* The credits: those of the spec, less the two calls of `lhRunTxOffs`, the code before the loop,
  the control of the loop, and `lhRunSphLevelStepCost x j + 391` for each level `j < i`.
* The atoms: the input, the offset tables of the paths, the tables holding the first `i`
  levels with their free tails, the core-vertex slots and the scratch of the first `i` levels
  (as blocks), and the two words at `pStepOut`. -/
def lhRunSphLvInv (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut i : ℕ) (b : ℕ × ℕ × ℕ) : SInv :=
  ⟨[pLvlIn, hp, pLvlOut, x.n, x.N, x.M, x.A_sph.F, x.capRayBuf, x.capRailBuf, x.capMid,
      x.capD, x.capCi, x.pt.pRails0, x.pt.pRails1, 3 * x.n + 2, (3 * x.n + 2) * x.capD, SCR,
      hp, (PT).pDVOffs, (PT).pDEFlat, (PT).pDEOffs, (PT).pGamFlat, (PT).pGamOffs, (PT).pInV,
      (PT).pInE,
      (PT).pCoreE, (PT).pCoreVTop, (PT).pCoreETop, (PT).pGamTop, (PT).pDTopV, LvTX0,
      LvTX1, LvCVS, LvSO, LvAS, LvEND,
      (Transaction.mk x.rails0).encode.length, (Transaction.mk x.rails1).encode.length,
      lhRunSphLvSD x i, lhRunSphLvSG x i,
      if i = 3 * x.n + 2 then lhRunSphLvSD x (3 * x.n + 1) else 0,
      if i = 3 * x.n + 2 then lhRunSphLvSG x (3 * x.n + 1) else 0,
      if i = 3 * x.n + 2 then (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length else 0,
      if i = 3 * x.n + 2 then (lhRunSphLvGam x (3 * x.n + 1)).length else 0,
      i, b.1, 0, b.2.1, b.2.2, 0, 0, 0],
    i ≤ 3 * x.n + 2 ∧ ∀ j < i, (lhRunSphLvGam x j).length ≤ x.capD,
    (lhRunSphLevelsCost x : ℤ) - ((2 * lhRunTxOffsCost (8 * x.n) : ℕ) : ℤ) - 600 -
      9 * ((3 * x.n + 2 : ℕ) : ℤ) -
      (((List.range i).map (lhRunSphLevelStepCost x)).sum : ℤ) - 391 * (i : ℤ),
    [Assn.list pLvlIn x.words, lhRunSphLevelsInAssn x, Assn.free pLvlOut 17,
      Assn.free LvEND x.rem,
      Assn.list LvTX0 (lhRunTxOffsList x.rails0),
      Assn.list LvTX1 (lhRunTxOffsList x.rails1),
      Assn.list hp (lhRunSphLvDV x i),
      Assn.free (hp + lhRunSphLvSD x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i),
      Assn.list (PT).pDVOffs
        ((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0),
      Assn.list (PT).pDEFlat (lhRunSphLvDE x i),
      Assn.free ((PT).pDEFlat + lhRunSphLvSD x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i),
      Assn.list (PT).pDEOffs
        ((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0),
      Assn.list (PT).pGamFlat (lhRunSphLvGF x i),
      Assn.free ((PT).pGamFlat + lhRunSphLvSG x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSG x i),
      Assn.list (PT).pGamOffs
        ((List.range i).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0),
      Assn.list (PT).pInV (lhRunSphLvInVT x i),
      Assn.free ((PT).pInV + i * x.N) ((3 * x.n + 2 - i) * x.N),
      Assn.list (PT).pInE (lhRunSphLvInET x i),
      Assn.free ((PT).pInE + i * x.M) ((3 * x.n + 2 - i) * x.M),
      Assn.list (PT).pCoreE (lhRunSphLvCET x i),
      Assn.free ((PT).pCoreE + i * x.M) ((3 * x.n + 2 - i) * x.M),
      Assn.list (PT).pCoreVTop (lhRunSphLvCVT x i), Assn.free (PT).pCoreETop x.M,
      Assn.free (PT).pGamTop x.capD, Assn.free (PT).pDTopV x.capD,
      Assn.block LvCVS (i * x.N),
      Assn.free (LvCVS + i * x.N) ((3 * x.n + 2 - i) * x.N),
      Assn.block LvSO 2,
      Assn.block LvAS (i * SCR),
      Assn.free (LvAS + i * SCR) ((3 * x.n + 2 - i) * SCR)]⟩

/-- One turn of the loop of `lhRunSphereLevels`, given the published spec of
`lhRunSphLevelStep`: from the state `lhRunSphLvInv … i b` at the top of turn `i < 3n + 2`, the
body `lhRunSphLvBody` ends normally in the state at `i + 1` for some values `b'` of the three
temporaries, with the counter register 44 still holding `i` (the loop adds one after the body).
This is the premise `hbody` of `SE.for_seq_any_words` for the invariant `lhRunSphLvInv`. The
post `Q` of a `return` is arbitrary, as the body never returns. -/
def LhRunSphLevelsIterMeets (w : ℕ) (p : Program) (levelStepP : ℕ) : Prop :=
  Meets w p levelStepP ((lhRunSphLevelStepSpec w).withCost fun y _ =>
      lhRunSphLevelStepCost y.1 y.2) →
    ∀ (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut : ℕ),
      LhRunSphLevelsValid w x pLvlIn hp pLvlOut →
      ∀ (Q : Outcome → Regs → Assn) (i : ℕ) (b : ℕ × ℕ × ℕ), i < 3 * x.n + 2 →
        (lhRunSphLvInv x pLvlIn hp pLvlOut i b).fact →
        SE w p lhRunSphereLevels.vars (lhRunSphLvInv x pLvlIn hp pLvlOut i b).regs
          (lhRunSphLvInv x pLvlIn hp pLvlOut i b).credits
          (lhRunSphLvInv x pLvlIn hp pLvlOut i b).own (lhRunSphLvBody levelStepP)
          (outcomePost (fun ρ => ⨆ b', ((lhRunSphLvInv x pLvlIn hp pLvlOut (i + 1) b').setReg
            44 i).assn ρ) fun u => Q (.returned u))

end

end MinorDecomp
