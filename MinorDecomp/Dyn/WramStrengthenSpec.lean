module

public import MinorDecomp.Dyn.WramStrengthenGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Specification of the Edge-Insertion Strengthening Driver (`WramStrengthenSpec`, `[Dyn2023, §7.1]`)

Defines the top-level deterministic Word-RAM edge-insertion strengthening procedure `dynStrengthen`
and its credits-form specification mirroring `refRefineSpec` (`WramRefineDriverSpec`):

* `dynStrengthen (geomP rebP refineP : ℕ) (b, u, v, pScr)`: reads `(n, B, cap, scrSize)` from
  the 36-word `DynHdr` at `b`, partitions the scratch arena `pScr[0 .. scrSize)` without clearing
  the `2(n + cap)`-word zero prefix, runs `geomP`, `rebP`, and `refineP`, and returns `0`.
* `DynStrengthenIn`, `DynStrengthenIn.unit`, `DynStrengthenIn.credits`, `dynStrengthenSpec`:
  credits-form specification charging `K * d.credits` on entry and returning
  `K * (d.unit * Φ(D'))` credits plus the potential bound `Φ(D') ≤ Φ(D) + dynStrengthenWork` on
  exit. Its word-size preconditions (`pScr + scrSize < 2 ^ ws`,
  `pScr + dynScrZeroWords hdr + refRefineWordBound < 2 ^ ws`, and
  `dynStrengthenWordBound < 2 ^ ws`) match `dynRep_refRefine_ws_of_scrSize` (`DynMSO2RepWs`).
* `dynStrengthenSpec_mono`: allows callers to raise the cost constant `K`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section StrengthenDriverDef

/-- Top-level deterministic edge-insertion strengthening driver
`dynStrengthen (geomP rebP refineP : ℕ) (b, u, v, pScr)` (`[Dyn2023, §7.1]`).
Borrows the middle `cap`-word zero slice `pMark = pScr + 2n` of the `2(n + cap)`-word zero prefix
for `geomP` (which restores it to zero), shares the `refRefineScrWords`-word region at
`pAutScr = pScr + 2(n + cap)` across `geomP`, `rebP`, and `refineP`, and stores the bottom-up
path prefix `W` in the trailing `cap` words `pW = pScr + (scrSize - cap)`. -/
wram_def dynStrengthen (geomP rebP refineP : ℕ) (b, u, v, pScr) {
  n := mem[b]
  B := mem[b + 4]
  cap := mem[b + 6]
  scrSize := mem[b + 34]
  twoN := 2 * n
  pMark := pScr + twoN
  z := twoN + 2 * cap
  pAutScr := pScr + z
  pTmp := pAutScr
  pTmpBag := pTmp + cap
  pTmpMat := pTmpBag + B
  wOff := scrSize - cap
  pW := pScr + wOff
  kW := geomP(b, u, v, pMark, pW, pTmp, pTmpBag, pTmpMat)
  _r1 := rebP(b, pW, kW, pAutScr)
  _r2 := refineP(b, pW, kW, pScr)
  return 0
}

/-- Input bundle for `dynStrengthenSpec`: colored graph `s`, formula `φ`, parameters `(M, k)`,
active decomposition `D` on `m` nodes, header `hdr`, and distinct endpoints `u ≠ v` of the edge
to insert. -/
structure DynStrengthenIn where
  numColors : ℕ
  φ : MSO2Formula numColors
  s : ColoredGraph numColors
  M : ℕ
  k : ℕ
  m : ℕ
  D : AnnotatedTD (Fin m)
  hdr : DynHdr
  u : ℕ
  v : ℕ
  hu : u < s.n
  hv : v < s.n
  huv : u ≠ v

/-- Per-node work unit of `dynStrengthen`, matching `RefRefineIn.unit`. Kept irreducible so credit
arithmetic never unfolds `witnessDTA`. -/
@[irreducible] def DynStrengthenIn.unit (d : DynStrengthenIn) : ℕ :=
  refRefineUnit d.M d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates

/-- Credits of `dynStrengthen` before the constant `K`: `d.unit` times the input potential plus
`dynStrengthenWork` (absorbing `addVertexOnPrefix`, `refRefineWork`, and prep stages). -/
noncomputable def DynStrengthenIn.credits (d : DynStrengthenIn) : ℕ :=
  d.unit * (tdPotential (leanDynWidth d.k) d.D.toRootedTD +
    dynStrengthenWork d.M d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates d.s.n)

/-- **Specification of `dynStrengthen`** (`args = [b, u, v, pScr]`) in the credits form of
`refRefineSpec`:
* Pre: valid steady-state decomposition `D` (`DynTDCoreValid`) with `m < shrinkT`,
  `height < heightL`, `TreewidthAtMost (s.addEdge hu hv huv) k`, linear bound
  `C (2k + 3) + C' * (2k + 2) ≤ M`, scratch capacity
  `dynScrZeroWords hdr + dynStrengthenScrWords ≤ hdr.scrSize`, and word-size bounds
  `pScr + hdr.scrSize < 2 ^ ws`, `pScr + dynScrZeroWords hdr + refRefineWordBound < 2 ^ ws`, and
  `dynStrengthenWordBound < 2 ^ ws`. Owns `DynTDCoreHeap`, the `dynScrZeroWords`-word zero prefix
  at `pScr`, and the remaining `scrSize - dynScrZeroWords` words of scratch. Charged `K * d.credits`
  via `withCost`.
* Post: returns `0`, preserves all fixed header fields (`DynHdr.FixedEq`), produces a valid
  steady-state decomposition `D'` of `s.addEdge hu hv huv` satisfying
  `Φ(D') ≤ Φ(D) + dynStrengthenWork`, restores the zero prefix and scratch arena, and returns
  `K * (d.unit * Φ(D'))` credits. -/
noncomputable def dynStrengthenSpec (ws : ℕ) (C : ℕ → ℕ) (C' K : ℕ) : Spec DynStrengthenIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pScr : ℕ) (a : DynTDArrays) (nid : Fin d.m → ℕ),
      let Q := (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates
      ⌜args = [b, d.u, d.v, pScr] ∧
        DynTDCoreValid d.M d.k d.φ d.hdr a d.s d.D nid ∧
        d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        d.D.tree.height d.D.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        TreewidthAtMost (d.s.addEdge d.hu d.hv d.huv).adj (Finset.range d.s.n) d.k ∧
        C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
        dynScrZeroWords d.hdr + dynStrengthenScrWords d.M d.k d.s.n ≤ d.hdr.scrSize ∧
        pScr + d.hdr.scrSize < 2 ^ ws ∧
        pScr + dynScrZeroWords d.hdr + refRefineWordBound d.M d.k d.s.n < 2 ^ ws ∧
        dynStrengthenWordBound d.M d.k d.numColors Q d.s.n < 2 ^ ws⌝ *
      DynTDCoreHeap b d.hdr a d.s d.φ *
      Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr)
  post := fun d args r =>
    ⨆ (b : ℕ) (pScr : ℕ) (h' : DynHdr) (a' : DynTDArrays)
      (m' : ℕ) (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ),
      let Q := (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates
      ⌜args = [b, d.u, d.v, pScr] ∧ r = 0 ∧
        h'.FixedEq d.hdr ∧
        DynTDCoreValid d.M d.k d.φ h' a' (d.s.addEdge d.hu d.hv d.huv) D' nid' ∧
        tdPotential (leanDynWidth d.k) D'.toRootedTD ≤
          tdPotential (leanDynWidth d.k) d.D.toRootedTD +
            dynStrengthenWork d.M d.k Q d.s.n⌝ *
      DynTDCoreHeap b h' a' (d.s.addEdge d.hu d.hv d.huv) d.φ *
      Assn.list pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') *
      $ ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ)

/-- **A caller may raise the constant `K`** of `dynStrengthenSpec`: the extra input credits
`(K' - K) * d.credits` cover `(K' - K) * (d.unit * Φ(D'))` on exit. -/
theorem dynStrengthenSpec_mono {ws : ℕ} {prog : Program} {f : ℕ} {C : ℕ → ℕ} {C' K K' : ℕ}
    (h : Meets ws prog f ((dynStrengthenSpec ws C C' K).withCost fun d _ => K * d.credits))
    (hK : K ≤ K') :
    Meets ws prog f ((dynStrengthenSpec ws C C' K').withCost fun d _ => K' * d.credits) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun d args => ?_⟩
  have hsplit : ((K' * d.credits : ℕ) : ℤ) =
      ((K * d.credits : ℕ) : ℤ) + (((K' - K) * d.credits : ℕ) : ℤ) := by
    have : K' * d.credits = K * d.credits + (K' - K) * d.credits := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hK]
    rw [this]; push_cast; ring
  refine ((ht d args).frame ($ (((K' - K) * d.credits : ℕ) : ℤ))).conseq (fun ρ => ?_)
    (fun o ρ => ?_)
  · simp only [Spec.withCost, dynStrengthenSpec]
    rw [hsplit, Assn.credits_add]
    refine le_trans (le_of_eq ?_) (Assn.le_mul_gc _)
    ac_rfl
  · simp only [Spec.withCost, dynStrengthenSpec, Assn.iSup_mul]
    refine iSup_mono fun b => iSup_mono fun pScr => iSup_mono fun h' => iSup_mono fun a' =>
      iSup_mono fun m' => iSup_mono fun D' => iSup_mono fun nid' => ?_
    have hshift : ∀ {P : Prop} {H₁ H₂ H₃ : Assn} {a b c : ℤ}, (P → b ≤ a + c) →
        ⌜P⌝ * H₁ * H₂ * H₃ * $ a * $ c ≤ ⌜P⌝ * H₁ * H₂ * H₃ * $ b * Assn.gc := by
      intro P H₁ H₂ H₃ a b c hle
      have h4 := refCredits_shift (P := P) (H₁ := H₁) (H₂ := H₂) (H₃ := H₃) (H₄ := 1) hle
      simpa only [mul_one] using h4
    refine hshift ?_
    rintro ⟨-, -, -, -, hpot⟩
    have hle : d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD ≤ d.credits := by
      unfold DynStrengthenIn.credits
      exact Nat.mul_le_mul_left _ hpot
    have := Nat.mul_le_mul_left (K' - K) hle
    have hK' : K' * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) =
        K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) +
          (K' - K) * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hK]
    have hN : K' * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) ≤
        K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) + (K' - K) * d.credits := by
      wr_omega
    exact_mod_cast hN

end StrengthenDriverDef

end MinorDecomp.Dyn
