/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostTopEmit
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Crosscap Stage (e) Host Builder (`lcRunHost`)

Implements and verifies the top-level entry procedure `lcRunHost` for Stage (e) of the crosscap
Lemma 10.7 program (`letterCrossHostDet`, calls 22–24):

1. `lcRunHostReadSize` — reads the uniform linear stride `S = lcRunHostSize idx st`;
2. partitions `[hp, hp + 3 + 18380 * S)` into the 3-word Stage (e) descriptor at `hp`,
   `pHostEnc := hp + 3` (`2300 * S`), `pEmitScr := pHostEnc + 2300 * S` (`280 * S`), and
   `pCore := pEmitScr + 280 * S` (`15800 * S`), with `newHp := pCore + 15800 * S`;
3. `lcRunHostCore` — builds the crosscap host skeleton `B_host`, peels `farA`, `farR`, `near`,
   pastes them via `lhRunPasteRing`, and writes the 13-word header at `pCore`;
4. `lcRunHostEmitAll` — emits `topNodes`, `nearCells`, `farACells`, `farRCells`, and the encoded
   projective-plane host rendition `hs.H.encode` into `pHostEnc`, returning `hs.H.encode.length`;
5. writes the 3-word descriptor `[pHostEnc, hLen, 0]` at `[hp, hp + 3)` and returns `newHp`.

Verifies `lcRunHost_meets_main` against `(lcRunMainHostSpec w).withCost fun x _ =>
lcRunHostCost x.1 x.2.1`, using a kernel-opaque abstract wrapper `lcRunHostAux_meets` so the
`sep_step` proof never unfolds `letterCross*Det` in the kernel.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Top-level Stage (e) projective-plane host builder for the crosscap Lemma 10.7 program.
Calls `readSizeP` (`lcRunHostReadSize`), `hostCoreP` (`lcRunHostCore`), and `emitAllP`
(`lcRunHostEmitAll`), writes `[pHostEnc, hLen, 0]` at `[hp, hp + 3)`, and returns `newHp`. -/
wram_def lcRunHost (readSizeP hostCoreP emitAllP : ℕ)
    (p, n, cylPtr, pCrDesc, pRcDesc, pRfDesc, pSpDesc, hp) {
  S := readSizeP(n, pCrDesc, pRcDesc, pRfDesc)
  pHostEnc := hp + 3
  pEmitScr := pHostEnc + 2300 * S
  pCore := pEmitScr + 280 * S
  newHp := pCore + 15800 * S
  s2 := hostCoreP(n, pCrDesc, pRcDesc, pRfDesc, pSpDesc, pCore)
  hLen := emitAllP(pCrDesc, pRcDesc, pRfDesc, pSpDesc, pCore, S, pEmitScr, pHostEnc)
  mem[hp] := pHostEnc
  mem[hp + 1] := hLen
  mem[hp + 2] := 0
  return newHp
}

end

/-! ## Private Kernel-Opaque Abstract Proof -/

section HostTopAux

private structure HostTopAuxIn where
  pVal : ℕ
  nVal : ℕ
  cylPtr : ℕ
  pCrDesc : ℕ
  pRcDesc : ℕ
  pRfDesc : ℕ
  pSpDesc : ℕ
  hp : ℕ
  rem : ℕ
  S : ℕ
  hLenVal : ℕ
  hMapLen : ℕ
  readCost : ℕ
  coreCost : ℕ
  emitCost : ℕ
  hostCost : ℕ
  PIn : Assn
  PCr : Assn
  PRc : Assn
  PRf : Assn
  PSp : Assn
  PReadIn : Assn
  PReadRem : Assn
  PCoreIn : Assn
  PCoreRem : Assn
  PEmitIn : Assn
  PEmitRem : Assn
  PLive : ℕ → ℕ → Assn
  PHostEnc : ℕ → Assn

private def hostTopAuxReadSpec (x : HostTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.nVal, x.pCrDesc, x.pRcDesc, x.pRfDesc]⌝ * x.PReadIn
  post := fun () args ret =>
    ⌜args = [x.nVal, x.pCrDesc, x.pRcDesc, x.pRfDesc] ∧ ret = x.S⌝ * x.PReadIn

private def hostTopAuxCoreSpec (w : ℕ) (x : HostTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⨆ (pCore : ℕ),
      ⌜args = [x.nVal, x.pCrDesc, x.pRcDesc, x.pRfDesc, x.pSpDesc, pCore] ∧
        pCore + 15800 * x.S < 2 ^ w⌝ *
      x.PCoreIn * Assn.free pCore (15800 * x.S)
  post := fun () args ret =>
    ⨆ (pCore : ℕ) (pHMap : ℕ) (junkCore : Assn),
      ⌜args = [x.nVal, x.pCrDesc, x.pRcDesc, x.pRfDesc, x.pSpDesc, pCore] ∧
        ret = x.S ∧
        pHMap + x.hMapLen < 2 ^ w ∧
        x.PLive pCore pHMap * junkCore ≤ Assn.block pCore (15800 * x.S)⌝ *
      x.PCoreIn * x.PLive pCore pHMap * junkCore

private def hostTopAuxEmitSpec (w : ℕ) (x : HostTopAuxIn) : Spec ℕ where
  pre := fun pHMap args =>
    ⨆ (pCore : ℕ) (pEmitScr : ℕ) (pHostEnc : ℕ),
      ⌜args = [x.pCrDesc, x.pRcDesc, x.pRfDesc, x.pSpDesc, pCore, x.S, pEmitScr, pHostEnc] ∧
        pHMap + x.hMapLen < 2 ^ w ∧
        pCore + 38 + 15694 * x.S < 2 ^ w ∧
        pEmitScr + 280 * x.S < 2 ^ w ∧
        pHostEnc + 2300 * x.S < 2 ^ w⌝ *
      x.PEmitIn * x.PLive pCore pHMap *
      Assn.free pEmitScr (280 * x.S) * Assn.free pHostEnc (2300 * x.S)
  post := fun pHMap args ret =>
    ⨆ (pCore : ℕ) (pEmitScr : ℕ) (pHostEnc : ℕ),
      ⌜args = [x.pCrDesc, x.pRcDesc, x.pRfDesc, x.pSpDesc, pCore, x.S, pEmitScr, pHostEnc] ∧
        ret = x.hLenVal⌝ *
      x.PEmitIn * x.PLive pCore pHMap *
      Assn.block pEmitScr (280 * x.S) *
      x.PHostEnc pHostEnc *
      Assn.block (pHostEnc + x.hLenVal) (2300 * x.S - x.hLenVal)

private def hostTopAuxMainSpec (x : HostTopAuxIn) : Spec Unit where
  pre := fun () args =>
    ⌜args = [x.pVal, x.nVal, x.cylPtr, x.pCrDesc, x.pRcDesc, x.pRfDesc, x.pSpDesc, x.hp]⌝ *
    x.PIn * x.PCr * x.PRc * x.PRf * x.PSp *
    Assn.free x.hp (3 + 18380 * x.S + x.rem)
  post := fun () args ret =>
    ⌜args = [x.pVal, x.nVal, x.cylPtr, x.pCrDesc, x.pRcDesc, x.pRfDesc, x.pSpDesc, x.hp] ∧
      ret = x.hp + 3 + 18380 * x.S⌝ *
    x.PIn * x.PCr * x.PRc * x.PRf * x.PSp *
    ((x.hp ↦ x.hp + 3) * (x.hp + 1 ↦ x.hLenVal) * (x.hp + 2 ↦ 0) * x.PHostEnc (x.hp + 3)) *
    Assn.free (x.hp + 3 + 18380 * x.S) x.rem * Assn.gc

private theorem hostTopAux_free_split (hp S rem : ℕ) :
    Assn.free hp (3 + 18380 * S + rem) =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) *
      Assn.free (hp + 3) (2300 * S) *
      Assn.free (hp + 3 + 2300 * S) (280 * S) *
      Assn.free (hp + 3 + 2300 * S + 280 * S) (15800 * S) *
      Assn.free (hp + 3 + 2300 * S + 280 * S + 15800 * S) rem := by
  have hsum : 3 + 18380 * S + rem = 3 + (2300 * S + (280 * S + (15800 * S + rem))) := by wr_omega
  have h3 : Assn.free hp 3 = (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) := by
    simp [Assn.free, Assn.list_cons, Assn.list_nil, mul_assoc]
  rw [hsum, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', h3]
  simp only [mul_assoc, Nat.add_assoc]

private theorem hostTopAux_finish {cred : ℤ} (hcred : 0 ≤ cred)
    {hp hLen pCore S pEmitScr : ℕ}
    {PIn PCr PRc PRf PSp PFree PLive PJunk PEnc : Assn}
    (hCoreJunk : PLive * PJunk ≤ Assn.block pCore (15800 * S)) :
    $ cred *
      [PIn, PCr, PRc, PRf, PSp,
       hp ↦ hp + 3, hp + 1 ↦ hLen, hp + 2 ↦ 0,
       PFree, PJunk, PLive,
       Assn.block pEmitScr (280 * S), PEnc,
       Assn.block (hp + 3 + hLen) (2300 * S - hLen)].prod ≤
    (PIn * PCr * PRc * PRf * PSp *
      ((hp ↦ hp + 3) * (hp + 1 ↦ hLen) * (hp + 2 ↦ 0) * PEnc) *
      PFree * Assn.gc) * Assn.gc := by
  have hdrop :
      ($ cred * (PLive * PJunk) * Assn.block pEmitScr (280 * S) *
        Assn.block (hp + 3 + hLen) (2300 * S - hLen)) ≤ Assn.gc := by
    calc $ cred * (PLive * PJunk) * Assn.block pEmitScr (280 * S) *
            Assn.block (hp + 3 + hLen) (2300 * S - hLen)
        ≤ $ cred * Assn.block pCore (15800 * S) * Assn.block pEmitScr (280 * S) *
            Assn.block (hp + 3 + hLen) (2300 * S - hLen) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le le_rfl hCoreJunk) le_rfl) le_rfl
      _ ≤ Assn.gc :=
          (((Assn.noDebt_credits hcred).mul (Assn.noDebt_block _ _)).mul
            (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)
  have hEq :
      $ cred *
      [PIn, PCr, PRc, PRf, PSp,
       hp ↦ hp + 3, hp + 1 ↦ hLen, hp + 2 ↦ 0,
       PFree, PJunk, PLive,
       Assn.block pEmitScr (280 * S), PEnc,
       Assn.block (hp + 3 + hLen) (2300 * S - hLen)].prod =
      (PIn * PCr * PRc * PRf * PSp *
        ((hp ↦ hp + 3) * (hp + 1 ↦ hLen) * (hp + 2 ↦ 0) * PEnc) * PFree) *
      ($ cred * (PLive * PJunk) * Assn.block pEmitScr (280 * S) *
        Assn.block (hp + 3 + hLen) (2300 * S - hLen)) := by
    simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  rw [hEq]
  exact le_trans (Assn.mul_le_mul_of_le le_rfl hdrop) (Assn.le_mul_gc _)

private theorem lcRunHostAux_meets {w : ℕ} {p : Program}
    {fn readSizeP hostCoreP emitAllP : ℕ} (x : HostTopAuxIn)
    (hproc : p.procs[fn]? = some (lcRunHost readSizeP hostCoreP emitAllP))
    (hSpos : 1 ≤ x.S)
    (hFit : x.hp + 3 + 18380 * x.S + x.rem < 2 ^ w)
    (hCost : x.readCost + x.coreCost + x.emitCost + 400 ≤ x.hostCost)
    (hSplitRead : x.PCr * x.PRc * x.PRf = x.PReadIn * x.PReadRem)
    (hSplitCore : x.PCr * x.PRc * x.PRf * x.PSp = x.PCoreIn * x.PCoreRem)
    (hSplitEmit : x.PCr * x.PRc * x.PRf * x.PSp = x.PEmitIn * x.PEmitRem)
    (hRead : Meets w p readSizeP ((hostTopAuxReadSpec x).withCost fun _ _ => x.readCost))
    (hCore : Meets w p hostCoreP ((hostTopAuxCoreSpec w x).withCost fun _ _ => x.coreCost))
    (hEmit : Meets w p emitAllP ((hostTopAuxEmitSpec w x).withCost fun _ _ => x.emitCost)) :
    Meets w p fn ((hostTopAuxMainSpec x).withCost fun _ _ => x.hostCost) := by
  sep_enter _u
  -- 1. Call readSizeP
  sep_apply hSplitRead
  sep_step from ()
  sep_apply hSplitRead.symm
  -- 2. Split free heap and compute partition pointers
  sep_apply (hostTopAux_free_split x.hp x.S x.rem)
  sep_step; sep_step; sep_step; sep_step
  subst hpHostEnc; subst hpEmitScr; subst hpCore; subst hnewHp
  -- 3. Call hostCoreP
  sep_apply hSplitCore
  sep_step from ()
  have hCoreJunk : x.PLive (x.hp + 3 + 2300 * x.S + 280 * x.S) pHMap * junkCore ≤
      Assn.block (x.hp + 3 + 2300 * x.S + 280 * x.S) (15800 * x.S) := by assumption
  sep_apply hSplitCore.symm
  -- 4. Call emitAllP
  sep_apply hSplitEmit
  sep_step from pHMap
  sep_apply hSplitEmit.symm
  -- 5. Write 3-word descriptor at [x.hp, x.hp + 3) and return newHp
  sep_step; sep_step; sep_step
  have hNewEq : x.hp + 3 + 2300 * x.S + 280 * x.S + 15800 * x.S = x.hp + 3 + 18380 * x.S := by wr_omega
  refine SE.ret (v := x.hp + 3 + 18380 * x.S) (n := 2) ((EvalsTo.reg 12).congr_val hNewEq) rfl rfl ?_
  dsimp only [Spec.withCost, hostTopAuxMainSpec]
  rw [hNewEq]
  refine le_trans (hostTopAux_finish (hCoreJunk := hCoreJunk) ?_) ?_
  · wr_omega
  refine Assn.mul_le_mul_of_le ?_ le_rfl
  exact le_trans (Assn.le_pure_mul
    (And.intro (rfl : [x.pVal, x.nVal, x.cylPtr, x.pCrDesc, x.pRcDesc, x.pRfDesc, x.pSpDesc, x.hp] = _)
      (rfl : (Outcome.returned (x.hp + 3 + 18380 * x.S)).value = _)) le_rfl)
    (le_of_eq (by simp [mul_assoc, Outcome.value]))

end HostTopAux

/-! ## Concrete Top-Level Instantiation (`lcRunHost_meets_main`) -/

section HostTopConcrete

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunCropDesc lcRunRectDesc lcRunRefineDesc
  lcRunSphereDesc lcRunHostDesc lcRunHostB lcRunHostFarA lcRunHostFarR lcRunHostNear
  lcRunHostPcs lcRunHostTopNodes lcRunHostRestCells lcRunHostSize
  lcRunInputTabs lcRunCropTabs lcRunRectTabs lcRunRefineTabs lcRunSphereTabs
  lcRunHostCoreInTabs lcRunHostEmitInTabs lcRunHostCoreLive
  lcRunHostSpace lcRunHostCost lcRunHostCoreSpace lcRunHostCoreCost
  lcRunHostReadSizeCost lcRunHostEmitAllCost

private theorem lcRunHostTabs_eq_ptrs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hp pHostEnc : ℕ) (hHole : (letterCrossHostDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)))).holeIdx.1 = 0) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    (hp ↦ pHostEnc) * (hp + 1 ↦ hs.H.encode.length) * (hp + 2 ↦ 0) *
      Assn.list pHostEnc hs.H.encode =
      lcRunHostTabs idx st ⟨hp, pHostEnc⟩ := by
  unfold lcRunHostTabs lcRunHostDesc; dsimp only
  rw [hHole]
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, show (1 : ℕ) + 1 = 2 by rfl]
  ac_rfl

/-- **Top-level verification of `lcRunHost` against `lcRunMainHostSpec`:**
meets `(lcRunMainHostSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1` given the verified
sub-procedures `lcRunHostReadSize`, `lcRunHostCore`, and `lcRunHostEmitAll`. -/
public theorem lcRunHost_meets_main {w : ℕ} {p : Program}
    {fn readSizeP hostCoreP emitAllP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHost readSizeP hostCoreP emitAllP))
    (hRead : Meets w p readSizeP ((lcRunHostReadSizeSpec w).withCost fun _ _ =>
      lcRunHostReadSizeCost))
    (hCore : Meets w p hostCoreP ((lcRunHostCoreSpec w).withCost fun x _ =>
      lcRunHostCoreCost x.1 x.2.1))
    (hEmit : Meets w p emitAllP ((lcRunHostEmitAllSpec w).withCost fun x _ =>
      lcRunHostEmitAllCost x.1 x.2.1)) :
    Meets w p fn ((lcRunMainHostSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1) := by
  refine ⟨lcRunHost readSizeP hostCoreP emitAllP, hproc, ?_⟩
  intro ⟨idx, st, ptIn, ptCr, ptRc, ptRf, ptSp, rem⟩ args st0 ω h0 hf c0 hP hd hin hok hw
  obtain ⟨hregs, hpre0⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lcRunMainHostSpec] at hpre0
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre1, hcr1⟩ := hpre0
  obtain ⟨hp, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  obtain ⟨⟨hargs, hpre, hℓ, hVal, _hChordOk, hInF, hCrF, hRcF, hRfF, hSpF, hhp⟩, hmem0⟩ :=
    Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpre2)
  obtain ⟨hFacts, hSpos, hSpEq, -, -, hSw, hgn, h3n2, hw24, hw4,
    hhp3, hHostFit, -, -, -, -, -, hCostBud⟩ :=
    lcRunHostMain_pre_facts idx st ptIn ptCr ptSp hp rem w hpre hℓ hVal hInF hCrF hSpF hhp
  obtain ⟨RRead, hSplitRead⟩ := lcRunHostMain_tabs_split_readSize idx st ptCr ptRc ptRf
  obtain ⟨RCore, hSplitCore⟩ := lcRunHostMain_tabs_split_core idx st ptCr ptRc ptRf ptSp
  obtain ⟨REmit, hSplitEmit⟩ := lcRunHostMain_tabs_split_emit idx st ptCr ptRc ptRf ptSp
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set hs := letterCrossHostDet cr rc2 rf sp
  wr_set res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  let x : HostTopAuxIn := {
    pVal := idx.p, nVal := idx.n, cylPtr := ptIn.cylPtr
    pCrDesc := ptCr.pDesc, pRcDesc := ptRc.pDesc, pRfDesc := ptRf.pDesc, pSpDesc := ptSp.pDesc
    hp := hp, rem := rem, S := lcRunHostSize idx st
    hLenVal := hs.H.encode.length, hMapLen := res.1.encode.length
    readCost := lcRunHostReadSizeCost, coreCost := lcRunHostCoreCost idx st
    emitCost := lcRunHostEmitAllCost idx st, hostCost := lcRunHostCost idx st
    PIn := lcRunInputTabs idx ptIn, PCr := lcRunCropTabs idx ptCr
    PRc := lcRunRectTabs idx st ptRc, PRf := lcRunRefineTabs idx st ptRf
    PSp := lcRunSphereTabs idx st ptSp
    PReadIn := Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
      Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf)
    PReadRem := RRead
    PCoreIn := lcRunHostCoreInTabs idx st ptCr ptRc ptRf ptSp
    PCoreRem := RCore
    PEmitIn := lcRunHostEmitInTabs idx st ptCr ptRc ptRf ptSp
    PEmitRem := REmit
    PLive := lcRunHostCoreLive idx st
    PHostEnc := fun pH => Assn.list pH hs.H.encode
  }
  have hReadAux : Meets w p readSizeP ((hostTopAuxReadSpec x).withCost fun _ _ => x.readCost) := by
    obtain ⟨bR, hpR, htR⟩ := hRead
    refine ⟨bR, hpR, fun () a => ?_⟩
    refine Tri.mono_post (Tri.mono_pre (htR (idx, st, ptCr, ptRc, ptRf) a) ?_) ?_
    · intro ρ h c hh
      dsimp only [Spec.withCost, hostTopAuxReadSpec, lcRunHostReadSizeSpec, x] at hh ⊢
      obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
      obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
      obtain ⟨harg, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpreA1)
      refine Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl, ?_, hcrA1⟩
      simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
        ⟨⟨harg, hCrF.1, hRcF.1, hRfF.1, hSw⟩, hmem⟩
    · intro o ρ
      dsimp only [Spec.withCost, hostTopAuxReadSpec, lcRunHostReadSizeSpec, x]
      exact le_of_eq (by simp only [mul_assoc])
  have hCoreAux : Meets w p hostCoreP ((hostTopAuxCoreSpec w x).withCost fun _ _ => x.coreCost) := by
    obtain ⟨bC, hpC, htC⟩ := hCore
    refine ⟨bC, hpC, fun () a => ?_⟩
    refine Tri.mono_post (Tri.mono_pre (htC (idx, st, ptCr, ptRc, ptRf, ptSp) a) ?_) ?_
    · intro ρ h c hh
      dsimp only [Spec.withCost, hostTopAuxCoreSpec, lcRunHostCoreSpec, x] at hh ⊢
      obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
      obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
      obtain ⟨pCore, hpreA1⟩ := (Assn.iSup_apply _ _ _).mp hpreA1
      obtain ⟨⟨harg, hfitC⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpreA1)
      refine Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl,
        (Assn.iSup_apply _ _ _).mpr ⟨pCore, ?_⟩, hcrA1⟩
      have hCSp : lcRunHostCoreSpace idx st = 15800 * lcRunHostSize idx st := by
        unfold lcRunHostCoreSpace; rfl
      rw [hCSp]
      simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
        ⟨⟨harg, hFacts, hCrF, hRcF, hRfF, hSpF, hfitC, hgn, h3n2, hw24⟩, hmem⟩
    · intro o ρ
      dsimp only [Spec.withCost, hostTopAuxCoreSpec, lcRunHostCoreSpec, x]
      have hCSp : lcRunHostCoreSpace idx st = 15800 * lcRunHostSize idx st := by
        unfold lcRunHostCoreSpace; rfl
      rw [hCSp]
  have hEmitAux : Meets w p emitAllP ((hostTopAuxEmitSpec w x).withCost fun _ _ => x.emitCost) := by
    obtain ⟨bE, hpE, htE⟩ := hEmit
    refine ⟨bE, hpE, fun pHMap a => ?_⟩
    refine Tri.mono_post (Tri.mono_pre (htE (idx, st, ptCr, ptRc, ptRf, ptSp, pHMap) a) ?_) ?_
    · intro ρ h c hh
      dsimp only [Spec.withCost, hostTopAuxEmitSpec, lcRunHostEmitAllSpec, x] at hh ⊢
      obtain ⟨hr, hpreA⟩ := Assn.pure_mul_apply.mp hh
      obtain ⟨ha1, ha2, ca1, ca2, hda, rfl, rfl, hpreA1, hcrA1⟩ := hpreA
      obtain ⟨pCore, hpreA1⟩ := (Assn.iSup_apply _ _ _).mp hpreA1
      obtain ⟨pEmitScr, hpreA1⟩ := (Assn.iSup_apply _ _ _).mp hpreA1
      obtain ⟨pHostEnc, hpreA1⟩ := (Assn.iSup_apply _ _ _).mp hpreA1
      obtain ⟨⟨harg, hf1, hf2, hf3, hf4⟩, hmem⟩ :=
        Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpreA1)
      refine Assn.pure_mul_apply.mpr ⟨hr, ha1, ha2, ca1, ca2, hda, rfl, rfl,
        (Assn.iSup_apply _ _ _).mpr ⟨pCore,
          (Assn.iSup_apply _ _ _).mpr ⟨pEmitScr, (Assn.iSup_apply _ _ _).mpr ⟨pHostEnc, ?_⟩⟩⟩, hcrA1⟩
      simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
        ⟨⟨harg, hFacts, hCrF, hRcF, hRfF, hSpF, hf1, hf2, hf3, hf4, hw4⟩, hmem⟩
    · intro o ρ
      dsimp only [Spec.withCost, hostTopAuxEmitSpec, lcRunHostEmitAllSpec, x]
      exact le_rfl
  obtain ⟨bAux, hpAux, htAux⟩ := lcRunHostAux_meets x hproc hSpos (by dsimp only [x]; wr_omega) hCostBud
    hSplitRead hSplitCore hSplitEmit hReadAux hCoreAux hEmitAux
  rw [hpAux] at hproc; injection hproc with hbody; subst hbody
  have hP_aux : (⌜st0.regs = argRegs args⌝ *
      ((hostTopAuxMainSpec x).withCost fun _ _ => x.hostCost).pre () args)
      (h1.union h2) (c1 + c2) := by
    refine Assn.pure_mul_apply.mpr ⟨hregs, h1, h2, c1, c2, hd12, rfl, rfl, ?_, hcr1⟩
    dsimp only [hostTopAuxMainSpec, x]
    rw [hSpEq] at hmem0
    simpa only [mul_assoc] using Assn.pure_mul_apply.mpr ⟨hargs, hmem0⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    htAux () args st0 ω (h1.union h2) hf (c1 + c2) hP_aux hd hin hok hw
  refine ⟨o, st', k, h', c', hrun, ?_, hd', hin', hok', hk⟩
  obtain ⟨hq1, hq2, cq1, cq2, hdq, rfl, rfl, hqPost, hqGc⟩ := hq
  refine ⟨hq1, hq2, cq1, cq2, hdq, rfl, rfl, ?_, hqGc⟩
  dsimp only [Spec.withCost, hostTopAuxMainSpec, lcRunMainHostSpec, x] at hqPost ⊢
  obtain ⟨⟨harg1, hret⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hqPost)
  have hHostLenLe : hs.H.encode.length ≤ 2300 * lcRunHostSize idx st :=
    hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hHoleZero : hs.holeIdx.1 = 0 := hFacts.hPaste.2.2.1
  have hHostPtrFits : LcRunHostPtrs.Fits idx st ⟨hp, hp + 3⟩ w := by
    dsimp only [LcRunHostPtrs.Fits]
    change hp + 3 < 2 ^ w ∧ (hp + 3) + hs.H.encode.length < 2 ^ w
    exact ⟨hhp3, by wr_omega⟩
  have hTabsEq := lcRunHostTabs_eq_ptrs idx st hp (hp + 3) hHoleZero
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr
    ⟨hp + 3 + 18380 * lcRunHostSize idx st,
      (Assn.iSup_apply _ _ _).mpr ⟨⟨hp, hp + 3⟩, ?_⟩⟩⟩
  have hMemEq :
      lcRunInputTabs idx ptIn * (lcRunCropTabs idx ptCr * (lcRunRectTabs idx st ptRc *
        (lcRunRefineTabs idx st ptRf * (lcRunSphereTabs idx st ptSp *
          ((hp ↦ hp + 3) * ((hp + 1 ↦ hs.H.encode.length) * ((hp + 2 ↦ 0) *
            (Assn.list (hp + 3) hs.H.encode *
              (Assn.free (hp + 3 + 18380 * lcRunHostSize idx st) rem * Assn.gc))))))))) =
      lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCr * lcRunRectTabs idx st ptRc *
        lcRunRefineTabs idx st ptRf * lcRunSphereTabs idx st ptSp *
        lcRunHostTabs idx st ⟨hp, hp + 3⟩ *
        Assn.free (hp + 3 + 18380 * lcRunHostSize idx st) rem * Assn.gc := by
    rw [← hTabsEq]; ac_rfl
  rw [hMemEq] at hmem
  have hEnd :
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, ptSp.pDesc, hp] ∧
        o.value = hp + 3 + 18380 * lcRunHostSize idx st ∧
        (⟨hp, hp + 3⟩ : LcRunHostPtrs).pDesc = hp ∧
        LcRunHostPtrs.Fits idx st ⟨hp, hp + 3⟩ w ∧
        hp ≤ hp + 3 + 18380 * lcRunHostSize idx st ∧
        hp + 3 + 18380 * lcRunHostSize idx st ≤ hp + lcRunHostSpace idx st⌝ *
      (lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCr * lcRunRectTabs idx st ptRc *
        lcRunRefineTabs idx st ptRf * lcRunSphereTabs idx st ptSp *
        lcRunHostTabs idx st ⟨hp, hp + 3⟩ *
        Assn.free (hp + 3 + 18380 * lcRunHostSize idx st) rem * Assn.gc) =
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, ptSp.pDesc, hp] ∧
        o.value = hp + 3 + 18380 * lcRunHostSize idx st ∧
        (⟨hp, hp + 3⟩ : LcRunHostPtrs).pDesc = hp ∧
        LcRunHostPtrs.Fits idx st ⟨hp, hp + 3⟩ w ∧
        hp ≤ hp + 3 + 18380 * lcRunHostSize idx st ∧
        hp + 3 + 18380 * lcRunHostSize idx st ≤ hp + lcRunHostSpace idx st⌝ *
      lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCr * lcRunRectTabs idx st ptRc *
        lcRunRefineTabs idx st ptRf * lcRunSphereTabs idx st ptSp *
        lcRunHostTabs idx st ⟨hp, hp + 3⟩ *
        Assn.free (hp + 3 + 18380 * lcRunHostSize idx st) rem * Assn.gc := by
    simp only [mul_assoc]
  rw [← hEnd]
  exact Assn.pure_mul_apply.mpr ⟨⟨harg1, hret, rfl, hHostPtrFits, by wr_omega, by wr_omega⟩, hmem⟩

end HostTopConcrete

end MinorDecomp
