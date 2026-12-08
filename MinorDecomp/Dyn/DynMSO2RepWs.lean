module

public import MinorDecomp.Dyn.DynMSO2Rep
public import MinorDecomp.Dyn.WramDynInitPre
import MinorDecomp.Wram.FastArithHook

/-!
# Word-Size Bridge from `dynRep` to `refRefineSpec` (`DynMSO2RepWs`)

Derives the scratch-plus-word-bound inequality
`h.pScr + dynScrZeroWords h + refRefineWordBound M k n < 2 ^ w` required by `refRefineSpec`
(`WramRefineDriverSpec.lean`), `dynStrengthen`, and `dynImproveHeightSpec`
(`WramImproveHeightSpec.lean`) directly from the two invariants carried by `dynRep`
(`DynMSO2Rep.lean`):
* `hp + dynWsNeed M k numColors φ n < 2 ^ w`, and
* `h.pScr + h.scrSize ≤ hp + dynInitSpace M k numColors φ n`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open MinorDecomp.Mso

/-- **Main word-size bridge from `dynRep` to `refRefineSpec`:** since
`dynWsNeed M k numColors φ n = dynInitSpace M k numColors φ n + dynInitWsExtra … + refRefineWordBound M k n`
(`WramDynInitPre.lean`), the scratch-end bound `h.pScr + h.scrSize ≤ hp + dynInitSpace …`
together with `dynScrZeroWords h ≤ h.scrSize` yields
`h.pScr + dynScrZeroWords h + refRefineWordBound M k n < 2 ^ w`. -/
theorem dynRep_refRefine_ws {w M k numColors n hp : ℕ} {φ : MSO2Formula numColors} {h : DynHdr}
    (hws : hp + dynWsNeed M k numColors φ n < 2 ^ w)
    (hend : h.pScr + h.scrSize ≤ hp + dynInitSpace M k numColors φ n)
    (hzero : dynScrZeroWords h ≤ h.scrSize) :
    h.pScr + dynScrZeroWords h + refRefineWordBound M k n < 2 ^ w := by
  unfold dynWsNeed at hws
  wr_omega

/-- Variant of `dynRep_refRefine_ws` discharging `dynScrZeroWords h ≤ h.scrSize` from
`h.scrSize = dynInitScrSize M k n` and the header scalar equalities of `DynTDCoreValid`. -/
theorem dynRep_refRefine_ws_of_scrSize {w M k numColors n hp : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr}
    (hM : 1 ≤ M) (hn : h.n = n) (hcap : h.cap = dynCap M k n)
    (hscr : h.scrSize = dynInitScrSize M k n)
    (hws : hp + dynWsNeed M k numColors φ n < 2 ^ w)
    (hend : h.pScr + h.scrSize ≤ hp + dynInitSpace M k numColors φ n) :
    h.pScr + dynScrZeroWords h + refRefineWordBound M k n < 2 ^ w := by
  have hzero : dynScrZeroWords h ≤ h.scrSize := by
    rw [hscr]; unfold dynScrZeroWords; rw [hn, hcap]
    exact dynScrZero_le_dynInitScrSize hM k n
  exact dynRep_refRefine_ws hws hend hzero

end MinorDecomp.Dyn
