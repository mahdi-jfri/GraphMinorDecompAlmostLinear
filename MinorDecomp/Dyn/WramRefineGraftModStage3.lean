module

public import MinorDecomp.Dyn.WramRefineGraftModStage2

import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The third stage of the graft (`refGraftStage3`)

`refGraftStage3` clears the work array of the items of the buckets and runs Phase 3
(`refGraftPhase3`) on the arrays of `D_X`, the outputs of Phase 2 and the buffers `33` to `45`.
Its post names the local decomposition by `RefGraftRun.out3b`, which the installation reads,
and keeps the marks that Phase 3 leaves in `mapV`, which the graft clears at the end. The
buffers that no later stage reads come back as blocks.

As for `refGraftStage2`, the program runs on the buffers cut where Phase 3 reads them
(`refGraftStage3Raw_meets`), and the pure lemmas `RefGraftRun.stage3_pre_eq` and
`RefGraftRun.stage3_post_le` cut the buffers and put them back together.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-- Clears the work array of the items of the buckets (buffer `44`) and runs Phase 3 on the
buffers of the scratch at `pScr`, of `L` words each. -/
wram_def refGraftStage3 (fillP p3P : ℕ)
    (mX, capX, BX, B, ms, rootX, numComps, nCN, cap, localCap, pXPar, pXLeft, pXRight, pXBL,
     pXBag, pMapV, pScr, L) {
  b16 := pScr + 16 * L
  b17 := pScr + 17 * L
  b24 := pScr + 24 * L
  b25 := pScr + 25 * L
  b26 := pScr + 26 * L
  b27 := pScr + 27 * L
  b28 := pScr + 28 * L
  b31 := pScr + 31 * L
  b32 := pScr + 32 * L
  b33 := pScr + 33 * L
  b34 := pScr + 34 * L
  b35 := pScr + 35 * L
  b36 := pScr + 36 * L
  b37 := pScr + 37 * L
  b38 := pScr + 38 * L
  b39 := pScr + 39 * L
  b40 := pScr + 40 * L
  b41 := pScr + 41 * L
  b42 := pScr + 42 * L
  b43 := pScr + 43 * L
  b44 := pScr + 44 * L
  b45 := pScr + 45 * L
  _u := fillP(b44, L, 0)
  nLog := numComps + numComps + 2
  nf0 := mX + nCN
  nf := p3P(mX, capX, localCap, BX, B, ms, rootX, numComps, nLog, nf0, cap,
    pXPar, pXLeft, pXRight, pXBL, pXBag, b24, b25, b26, b27, b28, b33, b34, pMapV, b16, b17,
    b35, b36, b37, b38, b32, b31, b39, b40, b41, b42, b43, b44, b45)
  return nf
}

/-- The input of Phase 3 of a run, with fields that reduce. -/
noncomputable abbrev RefGraftRun.d3r {ws : ℕ} (R : RefGraftRun ws) : RefGraftPhase3In where
  mX := expandSubBase R.d.sBL R.d.ms R.d.ms
  capX := refExpandCap R.d.ms (dynEllAut R.d.k)
  localCap := R.d.localCap
  BX := dynEllAut R.d.k
  B := dynBagCap R.d.k
  ms := R.d.ms
  rootX := R.d.Ds.tree.root.1
  numComps := R.p1.numComps
  nLog := R.nLog
  nf0 := expandSubBase R.d.sBL R.d.ms R.d.ms + R.cn.nCN
  cap := R.d.h.cap
  xPar := R.d.xPar
  xLeft := R.d.xLeft
  xRight := R.d.xRight
  xBL := R.d.xBL
  xBag := R.d.xBag
  locPar0 := R.p2b.locPar
  locLeft0 := R.p2b.locLeft
  locRight0 := R.p2b.locRight
  locBL0 := R.p2b.locBL
  locBag0 := R.p2b.locBag
  queue0 := (R.s 33).take R.d.ms
  depS0 := (R.s 34).take R.d.ms
  mapV0 := R.p1.mapV
  ifaceLen := R.d2.rIf.1
  ifaceFlat := R.d2.rIf.2
  targetLeaf0 := (R.s 35).take R.p1.numComps
  leafHead0 := (R.s 36).take (expandSubBase R.d.sBL R.d.ms R.d.ms)
  leafNext0 := (R.s 37).take R.p1.numComps
  leafCount0 := (R.s 38).take (expandSubBase R.d.sBL R.d.ms R.d.ms)
  unitWeight := R.p2b.unitWeight
  unitRoot := R.p2b.unitRoot
  logTbl0 := (R.s 39).take R.nLog
  out3 := (R.s 40).take 3
  bCount0 := R.s 41
  bOff0 := R.s 42
  bCur0 := R.s 43
  bItems0 := List.replicate R.d.bufLen 0
  bRoots0 := R.s 45

/-- The input of Phase 3 of a run is `RefGraftRun.d3`. -/
lemma RefGraftRun.d3r_eq {ws : ℕ} (R : RefGraftRun ws) : R.d3r = R.d3 := rfl

/-- **Specification of `refGraftStage3`.** The pre holds the arrays of `D_X`, the marks `mapV`
of Phase 1, the local trees of Phase 2, the interfaces and the units of Phase 2, and the
buffers `33` to `45` holding `R.s i`. The post holds the local decomposition of Phase 3
(`RefGraftRun.out3b`) and the marks that Phase 3 leaves in `mapV`; the other buffers are
blocks. The return value is the number of nodes of the local decomposition. -/
noncomputable def refGraftStage3Spec (ws : ℕ) : Spec (RefGraftRun ws) where
  pre := fun R args =>
    ⨆ (pScr : ℕ),
      ⌜args = [R.d.mX, refExpandCap R.d.ms
        (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
          R.d.rootX, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      Assn.list (R.d.hpX) R.d.xPar *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k)) R.d.xRight *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xBag *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list (pScr + 24 * R.d.bufLen) R.p2b.locPar *
      Assn.list (pScr + 25 * R.d.bufLen) R.p2b.locLeft *
      Assn.list (pScr + 26 * R.d.bufLen) R.p2b.locRight *
      Assn.list (pScr + 27 * R.d.bufLen) R.p2b.locBL *
      Assn.list (pScr + 28 * R.d.bufLen) R.p2b.locBag *
      Assn.list (pScr + 16 * R.d.bufLen) R.d2.rIf.1 *
      Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps) *
      Assn.list (pScr + 17 * R.d.bufLen) R.d2.rIf.2 *
      Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k) ((R.s 17).drop
        (R.p1.numComps * dynBagCap R.d.k)) *
      Assn.list (pScr + 31 * R.d.bufLen) R.p2b.unitRoot *
      Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps) *
      Assn.list (pScr + 32 * R.d.bufLen) R.p2b.unitWeight *
      Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps) *
      Assn.list (pScr + 33 * R.d.bufLen) (R.s 33) *
      Assn.list (pScr + 34 * R.d.bufLen) (R.s 34) *
      Assn.list (pScr + 35 * R.d.bufLen) (R.s 35) *
      Assn.list (pScr + 36 * R.d.bufLen) (R.s 36) *
      Assn.list (pScr + 37 * R.d.bufLen) (R.s 37) *
      Assn.list (pScr + 38 * R.d.bufLen) (R.s 38) *
      Assn.list (pScr + 39 * R.d.bufLen) (R.s 39) *
      Assn.list (pScr + 40 * R.d.bufLen) (R.s 40) *
      Assn.list (pScr + 41 * R.d.bufLen) (R.s 41) *
      Assn.list (pScr + 42 * R.d.bufLen) (R.s 42) *
      Assn.list (pScr + 43 * R.d.bufLen) (R.s 43) *
      Assn.list (pScr + 44 * R.d.bufLen) (R.s 44) *
      Assn.list (pScr + 45 * R.d.bufLen) (R.s 45)
  post := fun R args o =>
    ⨆ (pScr : ℕ),
      ⌜args = [R.d.mX, refExpandCap R.d.ms
        (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
          R.d.rootX, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
        o = R.d3.stF.nextFree⌝ *
      Assn.list (R.d.hpX) R.d.xPar *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k)) R.d.xRight *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xBag *
      Assn.list R.d.pMapV R.d3.mapV2 *
      Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
      Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
      Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
      Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
      Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag *
      Assn.block (pScr + 16 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 17 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 31 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 32 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 33 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 34 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 35 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 36 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 37 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 38 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 39 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 40 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 41 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 42 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 43 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 44 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 45 * R.d.bufLen) R.d.bufLen

section Stage3Internal

-- `refExpandCap` holds `2 ^ (dynEllAut k + 1)`, which `whnf` unfolds once per unit of the
-- numeral in `dynEllAut k`. Keep it irreducible across the lemmas and steps below.
attribute [local irreducible] refExpandCap

private lemma stage3_reord11 (P X5 M L5 I2 U1 U2 Q2 T4 O2 B3 B44 B45 : Assn) :
    P * X5 * M * L5 * I2 * U1 * U2 * Q2 * T4 * O2 * B3 * B44 * B45 =
    P * B44 * (X5 * L5 * Q2 * M * I2 * T4 * U2 * U1 * O2 * B3 * B45) := by
  have h : ∀ M L5 I2 U1 U2 Q2 T4 O2 B3 B44 B45 : Assn,
      M * L5 * I2 * U1 * U2 * Q2 * T4 * O2 * B3 * B44 * B45 =
      B44 * (L5 * Q2 * M * I2 * T4 * U2 * U1 * O2 * B3 * B45) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => by ac_rfl
  calc P * X5 * M * L5 * I2 * U1 * U2 * Q2 * T4 * O2 * B3 * B44 * B45
      = (P * X5) * (M * L5 * I2 * U1 * U2 * Q2 * T4 * O2 * B3 * B44 * B45) := by
        simp only [mul_assoc]
    _ = (P * X5) * (B44 * (L5 * Q2 * M * I2 * T4 * U2 * U1 * O2 * B3 * B45)) := by
        rw [h M L5 I2 U1 U2 Q2 T4 O2 B3 B44 B45]
    _ = P * B44 * (X5 * L5 * Q2 * M * I2 * T4 * U2 * U1 * O2 * B3 * B45) := by
        have h3 : ∀ P X5 B44 Rest : Assn, (P * X5) * (B44 * Rest) = P * B44 * (X5 * Rest) :=
          fun _ _ _ _ => by ac_rfl
        simpa only [mul_assoc] using h3 P X5 B44 (L5 * Q2 * M * I2 * T4 * U2 * U1 * O2 * B3 * B45)

private lemma stage3_reord11_post (P X5 M L5 I2 U1 U2 Q2 T4 O2 B5 : Assn) :
    P * (X5 * L5 * Q2 * M * I2 * T4 * U2 * U1 * O2 * B5) =
    P * X5 * M * L5 * I2 * U1 * U2 * Q2 * T4 * O2 * B5 := by
  have h : ∀ M L5 I2 U1 U2 Q2 T4 O2 : Assn,
      L5 * Q2 * M * I2 * T4 * U2 * U1 * O2 = M * L5 * I2 * U1 * U2 * Q2 * T4 * O2 :=
    fun _ _ _ _ _ _ _ _ => by ac_rfl
  calc P * (X5 * L5 * Q2 * M * I2 * T4 * U2 * U1 * O2 * B5)
      = (P * X5) * (L5 * Q2 * M * I2 * T4 * U2 * U1 * O2) * B5 := by simp only [mul_assoc]
    _ = (P * X5) * (M * L5 * I2 * U1 * U2 * Q2 * T4 * O2) * B5 := by
        rw [h M L5 I2 U1 U2 Q2 T4 O2]
    _ = P * X5 * M * L5 * I2 * U1 * U2 * Q2 * T4 * O2 * B5 := by simp only [mul_assoc]

private irreducible_def stage3LiveNo44 {ws : ℕ} (R : RefGraftRun ws) (pScr : ℕ) : Assn :=
  Assn.list (R.d.hpX) R.d.xPar *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k)) R.d.xRight *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
      (dynEllAut R.d.k)) R.d.xBag *
  Assn.list (pScr + 24 * R.d.bufLen) R.p2b.locPar *
  Assn.list (pScr + 25 * R.d.bufLen) R.p2b.locLeft *
  Assn.list (pScr + 26 * R.d.bufLen) R.p2b.locRight *
  Assn.list (pScr + 27 * R.d.bufLen) R.p2b.locBL *
  Assn.list (pScr + 28 * R.d.bufLen) R.p2b.locBag *
  Assn.list (pScr + 33 * R.d.bufLen) ((R.s 33).take R.d.ms) *
  Assn.list (pScr + 34 * R.d.bufLen) ((R.s 34).take R.d.ms) *
  Assn.list R.d.pMapV R.p1.mapV *
  Assn.list (pScr + 16 * R.d.bufLen) R.d2.rIf.1 *
  Assn.list (pScr + 17 * R.d.bufLen) R.d2.rIf.2 *
  Assn.list (pScr + 35 * R.d.bufLen) ((R.s 35).take R.p1.numComps) *
  Assn.list (pScr + 36 * R.d.bufLen) ((R.s 36).take (expandSubBase R.d.sBL R.d.ms R.d.ms)) *
  Assn.list (pScr + 37 * R.d.bufLen) ((R.s 37).take R.p1.numComps) *
  Assn.list (pScr + 38 * R.d.bufLen) ((R.s 38).take (expandSubBase R.d.sBL R.d.ms R.d.ms)) *
  Assn.list (pScr + 32 * R.d.bufLen) R.p2b.unitWeight *
  Assn.list (pScr + 31 * R.d.bufLen) R.p2b.unitRoot *
  Assn.list (pScr + 39 * R.d.bufLen) ((R.s 39).take R.nLog) *
  Assn.list (pScr + 40 * R.d.bufLen) ((R.s 40).take 3) *
  Assn.list (pScr + 41 * R.d.bufLen) (R.s 41) *
  Assn.list (pScr + 42 * R.d.bufLen) (R.s 42) *
  Assn.list (pScr + 43 * R.d.bufLen) (R.s 43) *
  Assn.list (pScr + 45 * R.d.bufLen) (R.s 45)

private lemma stage3_pack_pre {ws : ℕ} (R : RefGraftRun ws) (pScr : ℕ) :
    stage3LiveNo44 R pScr * Assn.list (pScr + 44 * R.d.bufLen) (List.replicate R.d.bufLen 0) =
    refGraftPhase3PreHeap R.d3r R.d.hpX
      (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k))
      (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k))
      (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) +
        refExpandCap R.d.ms (dynEllAut R.d.k))
      (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) +
        refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k))
      (pScr + 24 * R.d.bufLen) (pScr + 25 * R.d.bufLen) (pScr + 26 * R.d.bufLen)
      (pScr + 27 * R.d.bufLen) (pScr + 28 * R.d.bufLen) (pScr + 33 * R.d.bufLen)
      (pScr + 34 * R.d.bufLen) R.d.pMapV (pScr + 16 * R.d.bufLen) (pScr + 17 * R.d.bufLen)
      (pScr + 35 * R.d.bufLen) (pScr + 36 * R.d.bufLen) (pScr + 37 * R.d.bufLen)
      (pScr + 38 * R.d.bufLen) (pScr + 32 * R.d.bufLen) (pScr + 31 * R.d.bufLen)
      (pScr + 39 * R.d.bufLen) (pScr + 40 * R.d.bufLen) (pScr + 41 * R.d.bufLen)
      (pScr + 42 * R.d.bufLen) (pScr + 43 * R.d.bufLen) (pScr + 44 * R.d.bufLen)
      (pScr + 45 * R.d.bufLen) := by
  rw [stage3LiveNo44_def, refGraftPhase3PreHeap_def]
  dsimp only [RefGraftRun.d3r]
  have h : ∀ A B C : Assn, (A * B) * C = (A * C) * B := fun _ _ _ => by ac_rfl
  exact h ..

private irreducible_def stage3Drops {ws : ℕ} (R : RefGraftRun ws) (pScr : ℕ) : Assn :=
  Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps) *
  Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k)
    ((R.s 17).drop (R.p1.numComps * dynBagCap R.d.k)) *
  Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps) *
  Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps) *
  Assn.list (pScr + 33 * R.d.bufLen + R.d.ms) ((R.s 33).drop R.d.ms) *
  Assn.list (pScr + 34 * R.d.bufLen + R.d.ms) ((R.s 34).drop R.d.ms) *
  Assn.list (pScr + 35 * R.d.bufLen + R.p1.numComps) ((R.s 35).drop R.p1.numComps) *
  Assn.list (pScr + 36 * R.d.bufLen + expandSubBase R.d.sBL R.d.ms R.d.ms)
    ((R.s 36).drop (expandSubBase R.d.sBL R.d.ms R.d.ms)) *
  Assn.list (pScr + 37 * R.d.bufLen + R.p1.numComps) ((R.s 37).drop R.p1.numComps) *
  Assn.list (pScr + 38 * R.d.bufLen + expandSubBase R.d.sBL R.d.ms R.d.ms)
    ((R.s 38).drop (expandSubBase R.d.sBL R.d.ms R.d.ms)) *
  Assn.list (pScr + 39 * R.d.bufLen + R.nLog) ((R.s 39).drop R.nLog) *
  Assn.list (pScr + 40 * R.d.bufLen + 3) ((R.s 40).drop 3)

/-- The spec of `refGraftStage3` with buffers bundled into `b44`, `stage3LiveNo44` /
`refGraftPhase3PostHeap`, and `stage3Drops` so the entire stage runs on a 3-atom heap. -/
private noncomputable def refGraftStage3RawSpec (ws : ℕ) : Spec (RefGraftRun ws) where
  pre := fun R args =>
    ⨆ (pScr : ℕ),
      ⌜args = [expandSubBase R.d.sBL R.d.ms R.d.ms, refExpandCap R.d.ms
        (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
          R.d.Ds.tree.root.1, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      Assn.list (pScr + 44 * R.d.bufLen) (R.s 44) *
      stage3LiveNo44 R pScr *
      stage3Drops R pScr
  post := fun R args o =>
    ⨆ (pScr : ℕ),
      ⌜args = [expandSubBase R.d.sBL R.d.ms R.d.ms, refExpandCap R.d.ms
        (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
          R.d.Ds.tree.root.1, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
        o = R.d3r.stF.nextFree⌝ *
      refGraftPhase3PostHeap R.d3r R.d.hpX
        (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k))
        (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k))
        (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) +
          refExpandCap R.d.ms (dynEllAut R.d.k))
        (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) +
          refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k))
        (pScr + 24 * R.d.bufLen) (pScr + 25 * R.d.bufLen) (pScr + 26 * R.d.bufLen)
        (pScr + 27 * R.d.bufLen) (pScr + 28 * R.d.bufLen) (pScr + 33 * R.d.bufLen)
        (pScr + 34 * R.d.bufLen) R.d.pMapV (pScr + 16 * R.d.bufLen) (pScr + 17 * R.d.bufLen)
        (pScr + 35 * R.d.bufLen) (pScr + 36 * R.d.bufLen) (pScr + 37 * R.d.bufLen)
        (pScr + 38 * R.d.bufLen) (pScr + 32 * R.d.bufLen) (pScr + 31 * R.d.bufLen)
        (pScr + 39 * R.d.bufLen) (pScr + 40 * R.d.bufLen) (pScr + 41 * R.d.bufLen)
        (pScr + 42 * R.d.bufLen) (pScr + 43 * R.d.bufLen) (pScr + 44 * R.d.bufLen)
        (pScr + 45 * R.d.bufLen) *
      stage3Drops R pScr

/-- The pre of `refGraftStage3Spec` is the pre of `refGraftStage3RawSpec`, peeled linearly. -/
private lemma RefGraftRun.stage3_pre_eq {ws : ℕ} (R : RefGraftRun ws) (args : List ℕ) (pScr : ℕ) :
    (⌜args = [R.d.mX, refExpandCap R.d.ms
      (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
          R.d.rootX, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      Assn.list (R.d.hpX) R.d.xPar *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k)) R.d.xRight *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xBag *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list (pScr + 24 * R.d.bufLen) R.p2b.locPar *
      Assn.list (pScr + 25 * R.d.bufLen) R.p2b.locLeft *
      Assn.list (pScr + 26 * R.d.bufLen) R.p2b.locRight *
      Assn.list (pScr + 27 * R.d.bufLen) R.p2b.locBL *
      Assn.list (pScr + 28 * R.d.bufLen) R.p2b.locBag *
      Assn.list (pScr + 16 * R.d.bufLen) R.d2.rIf.1 *
      Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps) *
      Assn.list (pScr + 17 * R.d.bufLen) R.d2.rIf.2 *
      Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k) ((R.s 17).drop
        (R.p1.numComps * dynBagCap R.d.k)) *
      Assn.list (pScr + 31 * R.d.bufLen) R.p2b.unitRoot *
      Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps) *
      Assn.list (pScr + 32 * R.d.bufLen) R.p2b.unitWeight *
      Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps) *
      Assn.list (pScr + 33 * R.d.bufLen) (R.s 33) *
      Assn.list (pScr + 34 * R.d.bufLen) (R.s 34) *
      Assn.list (pScr + 35 * R.d.bufLen) (R.s 35) *
      Assn.list (pScr + 36 * R.d.bufLen) (R.s 36) *
      Assn.list (pScr + 37 * R.d.bufLen) (R.s 37) *
      Assn.list (pScr + 38 * R.d.bufLen) (R.s 38) *
      Assn.list (pScr + 39 * R.d.bufLen) (R.s 39) *
      Assn.list (pScr + 40 * R.d.bufLen) (R.s 40) *
      Assn.list (pScr + 41 * R.d.bufLen) (R.s 41) *
      Assn.list (pScr + 42 * R.d.bufLen) (R.s 42) *
      Assn.list (pScr + 43 * R.d.bufLen) (R.s 43) *
      Assn.list (pScr + 44 * R.d.bufLen) (R.s 44) *
      Assn.list (pScr + 45 * R.d.bufLen) (R.s 45)) =
    (⌜args = [expandSubBase R.d.sBL R.d.ms R.d.ms, refExpandCap R.d.ms
      (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
          R.d.Ds.tree.root.1, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      Assn.list (pScr + 44 * R.d.bufLen) (R.s 44) *
      stage3LiveNo44 R pScr *
      stage3Drops R pScr) := by
  rw [R.hp.mX_eq, ← R.hp.ds_root]
  obtain ⟨c1, -, -, -, -, -, c7⟩ := R.buf2
  obtain ⟨s1, -, -, s4, s5, -, -⟩ := R.sizes3
  have q1 : R.d.ms ≤ R.d.bufLen := by wr_omega
  -- Pull the 12 drop tails linearly to the right.
  have hp17 : ∀ L R1 a b : Assn, (L * R1) * a * b = (L * a) * (R1 * b) :=
    fun _ _ _ _ => by ac_rfl
  rw [hp17 _ (Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps))
      (Assn.list (pScr + 17 * R.d.bufLen) R.d2.rIf.2)
      (Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k)
        ((R.s 17).drop (R.p1.numComps * dynBagCap R.d.k))),
    hp17 _ _ (Assn.list (pScr + 31 * R.d.bufLen) R.p2b.unitRoot)
      (Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps)),
    hp17 _ _ (Assn.list (pScr + 32 * R.d.bufLen) R.p2b.unitWeight)
      (Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps)),
    assn_split_pull (refGraftP1_split (p := pScr + 33 * R.d.bufLen) (k := R.d.ms)
      (xs := R.s 33) (by rw [R.sL 33 (by norm_num)]; exact q1)),
    assn_split_pull (refGraftP1_split (p := pScr + 34 * R.d.bufLen) (k := R.d.ms)
      (xs := R.s 34) (by rw [R.sL 34 (by norm_num)]; exact q1)),
    assn_split_pull (refGraftP1_split (p := pScr + 35 * R.d.bufLen) (k := R.p1.numComps)
      (xs := R.s 35) (by rw [R.sL 35 (by norm_num)]; exact c1)),
    assn_split_pull (refGraftP1_split (p := pScr + 36 * R.d.bufLen)
      (k := expandSubBase R.d.sBL R.d.ms R.d.ms) (xs := R.s 36)
      (by rw [R.sL 36 (by norm_num)]; exact s4)),
    assn_split_pull (refGraftP1_split (p := pScr + 37 * R.d.bufLen) (k := R.p1.numComps)
      (xs := R.s 37) (by rw [R.sL 37 (by norm_num)]; exact c1)),
    assn_split_pull (refGraftP1_split (p := pScr + 38 * R.d.bufLen)
      (k := expandSubBase R.d.sBL R.d.ms R.d.ms) (xs := R.s 38)
      (by rw [R.sL 38 (by norm_num)]; exact s4)),
    assn_split_pull (refGraftP1_split (p := pScr + 39 * R.d.bufLen) (k := R.nLog)
      (xs := R.s 39) (by rw [R.sL 39 (by norm_num)]; exact s5)),
    assn_split_pull (refGraftP1_split (p := pScr + 40 * R.d.bufLen) (k := 3)
      (xs := R.s 40) (by rw [R.sL 40 (by norm_num)]; exact le_trans (by norm_num) c7)),
    assn_keep_left (A := Assn.list (pScr + 41 * R.d.bufLen) (R.s 41)),
    assn_keep_left (A := Assn.list (pScr + 42 * R.d.bufLen) (R.s 42)),
    assn_keep_left (A := Assn.list (pScr + 43 * R.d.bufLen) (R.s 43)),
    assn_keep_left (A := Assn.list (pScr + 44 * R.d.bufLen) (R.s 44)),
    assn_keep_left (A := Assn.list (pScr + 45 * R.d.bufLen) (R.s 45))]
  rw [← stage3Drops_def R pScr]
  congr 1
  rw [stage3LiveNo44_def]
  have h := stage3_reord11
    ⌜args = [expandSubBase R.d.sBL R.d.ms R.d.ms, refExpandCap R.d.ms
      (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
        R.d.Ds.tree.root.1, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
        R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
        R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k),
        R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
      pScr + 53 * R.d.bufLen < 2 ^ ws⌝
    (Assn.list (R.d.hpX) R.d.xPar *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k)) R.d.xRight *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xBag)
    (Assn.list R.d.pMapV R.p1.mapV)
    (Assn.list (pScr + 24 * R.d.bufLen) R.p2b.locPar *
      Assn.list (pScr + 25 * R.d.bufLen) R.p2b.locLeft *
      Assn.list (pScr + 26 * R.d.bufLen) R.p2b.locRight *
      Assn.list (pScr + 27 * R.d.bufLen) R.p2b.locBL *
      Assn.list (pScr + 28 * R.d.bufLen) R.p2b.locBag)
    (Assn.list (pScr + 16 * R.d.bufLen) R.d2.rIf.1 *
      Assn.list (pScr + 17 * R.d.bufLen) R.d2.rIf.2)
    (Assn.list (pScr + 31 * R.d.bufLen) R.p2b.unitRoot)
    (Assn.list (pScr + 32 * R.d.bufLen) R.p2b.unitWeight)
    (Assn.list (pScr + 33 * R.d.bufLen) ((R.s 33).take R.d.ms) *
      Assn.list (pScr + 34 * R.d.bufLen) ((R.s 34).take R.d.ms))
    (Assn.list (pScr + 35 * R.d.bufLen) ((R.s 35).take R.p1.numComps) *
      Assn.list (pScr + 36 * R.d.bufLen) ((R.s 36).take (expandSubBase R.d.sBL R.d.ms R.d.ms)) *
      Assn.list (pScr + 37 * R.d.bufLen) ((R.s 37).take R.p1.numComps) *
      Assn.list (pScr + 38 * R.d.bufLen) ((R.s 38).take (expandSubBase R.d.sBL R.d.ms R.d.ms)))
    (Assn.list (pScr + 39 * R.d.bufLen) ((R.s 39).take R.nLog) *
      Assn.list (pScr + 40 * R.d.bufLen) ((R.s 40).take 3))
    (Assn.list (pScr + 41 * R.d.bufLen) (R.s 41) *
      Assn.list (pScr + 42 * R.d.bufLen) (R.s 42) *
      Assn.list (pScr + 43 * R.d.bufLen) (R.s 43))
    (Assn.list (pScr + 44 * R.d.bufLen) (R.s 44))
    (Assn.list (pScr + 45 * R.d.bufLen) (R.s 45))
  simp only [← mul_assoc] at h ⊢
  exact h

/-- The post of `refGraftStage3RawSpec` gives the post of `refGraftStage3Spec`, peeled linearly. -/
private lemma RefGraftRun.stage3_post_le {ws : ℕ} (R : RefGraftRun ws) (args : List ℕ) (o pScr : ℕ) :
    (⌜args = [expandSubBase R.d.sBL R.d.ms R.d.ms, refExpandCap R.d.ms
      (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
          R.d.Ds.tree.root.1, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
        o = R.d3r.stF.nextFree⌝ *
      refGraftPhase3PostHeap R.d3r R.d.hpX
        (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k))
        (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k))
        (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) +
          refExpandCap R.d.ms (dynEllAut R.d.k))
        (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) +
          refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k))
        (pScr + 24 * R.d.bufLen) (pScr + 25 * R.d.bufLen) (pScr + 26 * R.d.bufLen)
        (pScr + 27 * R.d.bufLen) (pScr + 28 * R.d.bufLen) (pScr + 33 * R.d.bufLen)
        (pScr + 34 * R.d.bufLen) R.d.pMapV (pScr + 16 * R.d.bufLen) (pScr + 17 * R.d.bufLen)
        (pScr + 35 * R.d.bufLen) (pScr + 36 * R.d.bufLen) (pScr + 37 * R.d.bufLen)
        (pScr + 38 * R.d.bufLen) (pScr + 32 * R.d.bufLen) (pScr + 31 * R.d.bufLen)
        (pScr + 39 * R.d.bufLen) (pScr + 40 * R.d.bufLen) (pScr + 41 * R.d.bufLen)
        (pScr + 42 * R.d.bufLen) (pScr + 43 * R.d.bufLen) (pScr + 44 * R.d.bufLen)
        (pScr + 45 * R.d.bufLen) *
      stage3Drops R pScr) ≤
    (⌜args = [R.d.mX, refExpandCap R.d.ms
      (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
          R.d.rootX, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
        o = R.d3.stF.nextFree⌝ *
      Assn.list (R.d.hpX) R.d.xPar *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k)) R.d.xRight *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xBag *
      Assn.list R.d.pMapV R.d3.mapV2 *
      Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
      Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
      Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
      Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
      Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag *
      Assn.block (pScr + 16 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 17 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 31 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 32 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 33 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 34 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 35 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 36 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 37 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 38 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 39 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 40 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 41 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 42 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 43 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 44 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 45 * R.d.bufLen) R.d.bufLen) := by
  rw [R.hp.mX_eq, ← R.hp.ds_root]
  obtain ⟨c1, c2, -, -, -, -, c7⟩ := R.buf2
  obtain ⟨s1, -, -, s4, s5, -, -⟩ := R.sizes3
  have q1 : R.d.ms ≤ R.d.bufLen := by wr_omega
  have x16 : R.p1.numComps + ((R.s 16).drop R.p1.numComps).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 16 (by norm_num)]; exact Nat.add_sub_cancel' c1
  have x17 : R.p1.numComps * dynBagCap R.d.k + ((R.s 17).drop
      (R.p1.numComps * dynBagCap R.d.k)).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 17 (by norm_num)]; exact Nat.add_sub_cancel' c2
  have x31 : R.p1.numComps + ((R.s 31).drop R.p1.numComps).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 31 (by norm_num)]; exact Nat.add_sub_cancel' c1
  have x32 : R.p1.numComps + ((R.s 32).drop R.p1.numComps).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 32 (by norm_num)]; exact Nat.add_sub_cancel' c1
  have x33 : R.d.ms + ((R.s 33).drop R.d.ms).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 33 (by norm_num)]; exact Nat.add_sub_cancel' q1
  have x34 : R.d.ms + ((R.s 34).drop R.d.ms).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 34 (by norm_num)]; exact Nat.add_sub_cancel' q1
  have x35 : R.p1.numComps + ((R.s 35).drop R.p1.numComps).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 35 (by norm_num)]; exact Nat.add_sub_cancel' c1
  have x36 : expandSubBase R.d.sBL R.d.ms R.d.ms + ((R.s 36).drop
      (expandSubBase R.d.sBL R.d.ms R.d.ms)).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 36 (by norm_num)]; exact Nat.add_sub_cancel' s4
  have x37 : R.p1.numComps + ((R.s 37).drop R.p1.numComps).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 37 (by norm_num)]; exact Nat.add_sub_cancel' c1
  have x38 : expandSubBase R.d.sBL R.d.ms R.d.ms + ((R.s 38).drop
      (expandSubBase R.d.sBL R.d.ms R.d.ms)).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 38 (by norm_num)]; exact Nat.add_sub_cancel' s4
  have x39 : R.nLog + ((R.s 39).drop R.nLog).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 39 (by norm_num)]; exact Nat.add_sub_cancel' s5
  have x40 : 3 + ((R.s 40).drop 3).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 40 (by norm_num)]; exact Nat.add_sub_cancel' (le_trans (by norm_num) c7)
  obtain ⟨-, -, o1, o2, o3, o4, o5⟩ := R.out3b_spec
  obtain ⟨e16, e17, -⟩ := R.if2
  obtain ⟨e33, e34⟩ := R.bfs_lens
  obtain ⟨e36, e37, e38⟩ := R.grp_lens
  obtain ⟨b1, b2, b3, b4, b5⟩ := R.blens
  have hlive :
      (⌜args = [expandSubBase R.d.sBL R.d.ms R.d.ms, refExpandCap R.d.ms
        (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
            R.d.Ds.tree.root.1, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
            R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
            R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
                (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                  (dynEllAut R.d.k),
            R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
          o = R.d3r.stF.nextFree⌝ *
        refGraftPhase3PostHeap R.d3r R.d.hpX
          (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k))
          (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k))
          (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) +
            refExpandCap R.d.ms (dynEllAut R.d.k))
          (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) +
            refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k))
          (pScr + 24 * R.d.bufLen) (pScr + 25 * R.d.bufLen) (pScr + 26 * R.d.bufLen)
          (pScr + 27 * R.d.bufLen) (pScr + 28 * R.d.bufLen) (pScr + 33 * R.d.bufLen)
          (pScr + 34 * R.d.bufLen) R.d.pMapV (pScr + 16 * R.d.bufLen) (pScr + 17 * R.d.bufLen)
          (pScr + 35 * R.d.bufLen) (pScr + 36 * R.d.bufLen) (pScr + 37 * R.d.bufLen)
          (pScr + 38 * R.d.bufLen) (pScr + 32 * R.d.bufLen) (pScr + 31 * R.d.bufLen)
          (pScr + 39 * R.d.bufLen) (pScr + 40 * R.d.bufLen) (pScr + 41 * R.d.bufLen)
          (pScr + 42 * R.d.bufLen) (pScr + 43 * R.d.bufLen) (pScr + 44 * R.d.bufLen)
          (pScr + 45 * R.d.bufLen)) =
      (⌜args = [expandSubBase R.d.sBL R.d.ms R.d.ms, refExpandCap R.d.ms
        (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
            R.d.Ds.tree.root.1, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
            R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
            R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
                (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                  (dynEllAut R.d.k),
            R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
          o = R.d3.stF.nextFree⌝ *
        Assn.list (R.d.hpX) R.d.xPar *
        Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
        Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xRight *
        Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
        Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k)) R.d.xBag *
        Assn.list R.d.pMapV R.d3.mapV2 *
        Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
        Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
        Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
        Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
        Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag *
        Assn.list (pScr + 16 * R.d.bufLen) R.d2.rIf.1 *
        Assn.list (pScr + 17 * R.d.bufLen) R.d2.rIf.2 *
        Assn.list (pScr + 31 * R.d.bufLen) R.p2b.unitRoot *
        Assn.list (pScr + 32 * R.d.bufLen) R.p2b.unitWeight *
        Assn.list (pScr + 33 * R.d.bufLen) R.d3.bfs.2.1 *
        Assn.list (pScr + 34 * R.d.bufLen) R.d3.bfs.2.2.1 *
        Assn.list (pScr + 35 * R.d.bufLen) R.d3.tl *
        Assn.list (pScr + 36 * R.d.bufLen) R.d3.grp.1 *
        Assn.list (pScr + 37 * R.d.bufLen) R.d3.grp.2.1 *
        Assn.list (pScr + 38 * R.d.bufLen) R.d3.grp.2.2 *
        Assn.list (pScr + 39 * R.d.bufLen) (refGraftLogTblList R.nLog) *
        Assn.block (pScr + 40 * R.d.bufLen) 3 *
        Assn.list (pScr + 41 * R.d.bufLen) R.d3.stF.bCount *
        Assn.list (pScr + 42 * R.d.bufLen) R.d3.stF.bOff *
        Assn.list (pScr + 43 * R.d.bufLen) R.d3.stF.bCur *
        Assn.list (pScr + 44 * R.d.bufLen) R.d3.stF.bItems *
        Assn.list (pScr + 45 * R.d.bufLen) R.d3.stF.bRoots) := by
    rw [refGraftPhase3PostHeap_def,
      show R.d3r.stF.locPar = R.out3b.locPar from o1.symm,
      show R.d3r.stF.locLeft = R.out3b.locLeft from o2.symm,
      show R.d3r.stF.locRight = R.out3b.locRight from o3.symm,
      show R.d3r.stF.locBL = R.out3b.locBL from o4.symm,
      show R.d3r.stF.locBag = R.out3b.locBag from o5.symm]
    have h := stage3_reord11_post
      ⌜args = [expandSubBase R.d.sBL R.d.ms R.d.ms, refExpandCap R.d.ms
        (dynEllAut R.d.k), dynEllAut R.d.k, dynBagCap R.d.k, R.d.ms,
          R.d.Ds.tree.root.1, R.p1.numComps, R.cn.nCN, R.d.h.cap, R.d.localCap, R.d.hpX,
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
              (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                (dynEllAut R.d.k),
          R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.pMapV, pScr, R.d.bufLen] ∧
        o = R.d3.stF.nextFree⌝
      (Assn.list (R.d.hpX) R.d.xPar *
        Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
        Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xRight *
        Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
        Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k)) R.d.xBag)
      (Assn.list R.d.pMapV R.d3.mapV2)
      (Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
        Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
        Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
        Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
        Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag)
      (Assn.list (pScr + 16 * R.d.bufLen) R.d2.rIf.1 *
        Assn.list (pScr + 17 * R.d.bufLen) R.d2.rIf.2)
      (Assn.list (pScr + 31 * R.d.bufLen) R.p2b.unitRoot)
      (Assn.list (pScr + 32 * R.d.bufLen) R.p2b.unitWeight)
      (Assn.list (pScr + 33 * R.d.bufLen) R.d3.bfs.2.1 *
        Assn.list (pScr + 34 * R.d.bufLen) R.d3.bfs.2.2.1)
      (Assn.list (pScr + 35 * R.d.bufLen) R.d3.tl *
        Assn.list (pScr + 36 * R.d.bufLen) R.d3.grp.1 *
        Assn.list (pScr + 37 * R.d.bufLen) R.d3.grp.2.1 *
        Assn.list (pScr + 38 * R.d.bufLen) R.d3.grp.2.2)
      (Assn.list (pScr + 39 * R.d.bufLen) (refGraftLogTblList R.nLog) *
        Assn.block (pScr + 40 * R.d.bufLen) 3)
      (Assn.list (pScr + 41 * R.d.bufLen) R.d3.stF.bCount *
        Assn.list (pScr + 42 * R.d.bufLen) R.d3.stF.bOff *
        Assn.list (pScr + 43 * R.d.bufLen) R.d3.stF.bCur *
        Assn.list (pScr + 44 * R.d.bufLen) R.d3.stF.bItems *
        Assn.list (pScr + 45 * R.d.bufLen) R.d3.stF.bRoots)
    simp only [← mul_assoc] at h ⊢
    exact h
  rw [hlive, stage3Drops_def]
  have hpeel1 : ∀ {L₁ L₂ R A B : Assn}, L₁ * R ≤ L₂ → A ≤ B → (L₁ * A) * R ≤ L₂ * B := by
    intro _ _ _ _ _ h1 h2; rw [← assn_keep_left]; exact Assn.mul_le_mul_of_le h1 h2
  refine hpeel1 ?_ (Assn.list_le_block b5)
  refine hpeel1 ?_ (Assn.list_le_block b4)
  refine hpeel1 ?_ (Assn.list_le_block b3)
  refine hpeel1 ?_ (Assn.list_le_block b2)
  refine hpeel1 ?_ (Assn.list_le_block b1)
  refine assn_peel_merge ?_ (refGraftMod_block_join x40)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block (refGraftLogTblList_length _) x39)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block e38 x38)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block e37 x37)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block e36 x36)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block R.tl_len x35)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block e34 x34)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block e33 x33)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block R.p2b.hweight_len x32)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block R.p2b.hroot_len x31)
  refine assn_peel_merge ?_ (refGraftP1_join_le_block e17 x17)
  rw [mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (refGraftP1_join_le_block e16 x16)

/-- `refGraftStage3` meets `refGraftStage3RawSpec`, for a Phase 3 and a fill with the given
constants. -/
private theorem refGraftStage3Raw_meets {ws : ℕ} {prog : Program} {f fillP p3P K Kf : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage3 fillP p3P))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kf * (x.1.length + 1)))
    (hp3 : Meets ws prog p3P ((refGraftPhase3Spec ws).withCost fun d _ =>
      K * refGraftPhase3Cost d)) :
    Meets ws prog f ((refGraftStage3RawSpec ws).withCost fun R _ =>
      K * refGraftPhase3Cost R.d3 + Kf * (R.d.bufLen + 1) + 250) := by
  sep_enter R with hws
  sep_words
  have hb4 : 4 ≤ R.d.bufLen := by have := R.bufLen_eq; wr_omega
  have h64 : 64 < 2 ^ ws := by wr_omega
  have hw : R.d.bufLen < 2 ^ ws := by wr_omega
  have hf1 : expandSubBase R.d.sBL R.d.ms R.d.ms + R.cn.nCN < 2 ^ ws := by
    have := R.sizes3.2.2.1
    have := R.buf2.2.2.2.2.1
    wr_omega
  have hf2 : R.p1.numComps + R.p1.numComps + 2 < 2 ^ ws := by
    have := R.sizes3.2.2.2.2.2.1
    wr_omega
  -- The facts with `R.d.bufLen` are kept in a conjunction, so that `subst_vars` leaves `L`.
  have hlens : (R.s 44).length = R.d.bufLen ∧ True := ⟨R.sL 44 (by norm_num), trivial⟩
  generalize hL0 : R.d.bufLen = L at *
  replace hL0 : R.d.bufLen = L ∧ True := ⟨hL0, trivial⟩
  -- The size of the arrays of `D_X` is a variable during the steps, so that the steps do not
  -- unfold it.
  generalize hC0 : refExpandCap R.d.ms (dynEllAut R.d.k) = capX at *
  replace hC0 : refExpandCap R.d.ms (dynEllAut R.d.k) = capX ∧ True := ⟨hC0, trivial⟩
  obtain ⟨hm16, ha16⟩ := refGraftMod_addr_lt (i := 16) (by norm_num) hws
  obtain ⟨hm17, ha17⟩ := refGraftMod_addr_lt (i := 17) (by norm_num) hws
  obtain ⟨hm24, ha24⟩ := refGraftMod_addr_lt (i := 24) (by norm_num) hws
  obtain ⟨hm25, ha25⟩ := refGraftMod_addr_lt (i := 25) (by norm_num) hws
  obtain ⟨hm26, ha26⟩ := refGraftMod_addr_lt (i := 26) (by norm_num) hws
  obtain ⟨hm27, ha27⟩ := refGraftMod_addr_lt (i := 27) (by norm_num) hws
  obtain ⟨hm28, ha28⟩ := refGraftMod_addr_lt (i := 28) (by norm_num) hws
  obtain ⟨hm31, ha31⟩ := refGraftMod_addr_lt (i := 31) (by norm_num) hws
  obtain ⟨hm32, ha32⟩ := refGraftMod_addr_lt (i := 32) (by norm_num) hws
  obtain ⟨hm33, ha33⟩ := refGraftMod_addr_lt (i := 33) (by norm_num) hws
  obtain ⟨hm34, ha34⟩ := refGraftMod_addr_lt (i := 34) (by norm_num) hws
  obtain ⟨hm35, ha35⟩ := refGraftMod_addr_lt (i := 35) (by norm_num) hws
  obtain ⟨hm36, ha36⟩ := refGraftMod_addr_lt (i := 36) (by norm_num) hws
  obtain ⟨hm37, ha37⟩ := refGraftMod_addr_lt (i := 37) (by norm_num) hws
  obtain ⟨hm38, ha38⟩ := refGraftMod_addr_lt (i := 38) (by norm_num) hws
  obtain ⟨hm39, ha39⟩ := refGraftMod_addr_lt (i := 39) (by norm_num) hws
  obtain ⟨hm40, ha40⟩ := refGraftMod_addr_lt (i := 40) (by norm_num) hws
  obtain ⟨hm41, ha41⟩ := refGraftMod_addr_lt (i := 41) (by norm_num) hws
  obtain ⟨hm42, ha42⟩ := refGraftMod_addr_lt (i := 42) (by norm_num) hws
  obtain ⟨hm43, ha43⟩ := refGraftMod_addr_lt (i := 43) (by norm_num) hws
  obtain ⟨hm44, ha44⟩ := refGraftMod_addr_lt (i := 44) (by norm_num) hws
  obtain ⟨hm45, ha45⟩ := refGraftMod_addr_lt (i := 45) (by norm_num) hws
  apply se_hide_Q; intro Qpost hQpost
  apply se_hide_Hs; intro Hpre hHpre
  iterate 22 sep_step
  subst_vars
  apply se_unhide_Hs hHpre; clear hHpre
  sep_step from ((R.s 44, 0))
  rw [hlens.1]
  sep_step
  sep_step
  obtain ⟨hL0, -⟩ := hL0
  subst hL0
  obtain ⟨hC0, -⟩ := hC0
  subst hC0
  subst_vars
  sep_apply stage3_pack_pre R pScr
  -- The facts for the call of Phase 3 come after the steps above, so that the steps do not
  -- look through them.
  have hv : RefGraftPhase3Valid ws R.d3r := R.valid3
  have hmX : R.d.mX = expandSubBase R.d.sBL R.d.ms R.d.ms := R.hp.mX_eq
  have hroot : R.d.Ds.tree.root.1 = R.d.rootX := R.hp.ds_root
  have hnLog : R.p1.numComps + R.p1.numComps + 2 = R.nLog := by unfold RefGraftRun.nLog; wr_omega
  have hcost : K * refGraftPhase3Cost R.d3r = K * refGraftPhase3Cost R.d3 := rfl
  rw [hnLog]
  sep_step from R.d3r
  rw [hQpost.1]; clear hQpost
  sep_step

end Stage3Internal

/-- **`refGraftStage3` meets its spec**, for a Phase 3 and a fill with the given constants. -/
theorem refGraftStage3_meets {ws : ℕ} {prog : Program} {f fillP p3P K Kf : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage3 fillP p3P))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kf * (x.1.length + 1)))
    (hp3 : Meets ws prog p3P ((refGraftPhase3Spec ws).withCost fun d _ =>
      K * refGraftPhase3Cost d)) :
    Meets ws prog f ((refGraftStage3Spec ws).withCost fun R _ =>
      K * refGraftPhase3Cost R.d3 + Kf * (R.d.bufLen + 1) + 250) :=
  refGraftMod_weaken (refGraftStage3Raw_meets hp hfill hp3)
    (fun R args => iSup_mono fun pScr => (R.stage3_pre_eq args pScr).le)
    (fun R args o => iSup_mono fun pScr => R.stage3_post_le args o pScr)

end MinorDecomp.Dyn
