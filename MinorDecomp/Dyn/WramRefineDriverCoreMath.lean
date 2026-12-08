module

public import MinorDecomp.Dyn.WramRefineDriverCoreSpec
public import MinorDecomp.Dyn.WramRefineDriverGraftPre
import MinorDecomp.Wram.FastArithHook

/-!
# The facts between the stages of `refRefineCore`

`refRefineCore` runs four stages, and the post of each stage, with the input facts of
`refRefine`, gives the pre of the next. This file proves the parts of these steps that do not
touch the memory, so that the proof of `refRefineCore` only puts them together.

* `RefDynValid.withDep`: the stage of the depths changes only the array `dep`, so the input is
  still valid.
* `RefLayoutEq.facts`: the addresses of the layout, as sums from the start of the scratch.
* `refCore_frontFits`, `refCore_midFits`, `refCore_backFits`: the bounds on the word size that
  the front, the middle and the graft ask for. Each follows from the bound of `refRefine` on the
  word size, since `refRefineNeed` is at most the scratch (`refRefineNeed_le`).
* `refFront_zeta`: the facts of the closure that the front gives, in the names of the middle.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp MinorDecomp.Mso

section RefCoreMath

/-- The stage of the depths changes only the array `dep`, so the input of `refRefine` is still
valid with the new array. -/
lemma RefDynValid.withDep {numColors m M k : ℕ} {φ : MSO2Formula numColors} {h : DynHdr}
    {a : DynTDArrays} {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    {W : Finset (Fin m)} (hv : RefDynValid M k φ h a s D nid W) {dep : List ℕ}
    (hlen : dep.length = h.cap) : RefDynValid M k φ h { a with dep := dep } s D nid W :=
  { hv with dep_len := hlen }

/-- The eight arrays, with a new array `dep`, and `refCoreIdle` are the arrays that the back
owns. -/
lemma refCoreArrays_join_dep {numColors : ℕ} {s : ColoredGraph numColors}
    {φ : MSO2Formula numColors} (h : DynHdr) (a : DynTDArrays) (dep : List ℕ) :
    Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
        Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
        Assn.list h.pDep dep * Assn.list h.pClState a.clState * refCoreIdle h a s φ =
      refCoreArrays h { a with dep := dep } s φ := by
  unfold refCoreArrays refCoreIdle
  ac_rfl

/-- The addresses of the layout: the variable zone starts after the zero prefix and the fixed
zone, and the arrays that the stages get one by one lie before it. -/
lemma RefLayoutEq.facts {pScr cap n bB pInX pInBlk pMapV pIsApp pLens pSelIdx pLamIdx pVToX pCBag
    pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG pOrderOut pScrG pTabs : ℕ}
    (hL : RefLayoutEq pScr cap n bB pInX pInBlk pMapV pIsApp pLens pSelIdx pLamIdx pVToX pCBag
      pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG pOrderOut pScrG pTabs) :
    pTabs = pScr + 2 * (n + cap) + refFixedWords cap n bB ∧ pCfgZ + 22 + 2 ≤ pTabs ∧
      pOutHdr + 9 + 16 ≤ pTabs ∧ pResM + 3 ≤ pTabs ∧ pXHdr + 9 ≤ pTabs ∧
      pScrG + 256 * ((cap + 1) * (bB * bB + 1)) = pTabs ∧ cap ≤ pTabs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩ := hL
  unfold refFixedWords refZone1 refZone2 refZone3
  rw [Nat.mul_assoc 256]
  subst h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wr_omega

/-- The bounds on the word size that the front asks for, and the one of the stage of the
depths. -/
lemma refCore_frontFits {M k ws pScr n m kW : ℕ} {h : DynHdr} {pInX pInBlk pMapV pIsApp pLens
    pSelIdx pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG
    pOrderOut pScrG pTabs : ℕ}
    (hL : RefLayoutEq pScr h.cap n (dynEllAut k + 1) pInX pInBlk pMapV pIsApp pLens pSelIdx
      pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG
      pOrderOut pScrG pTabs)
    (hws : pScr + dynScrZeroWords h + refRefineWordBound M k n < 2 ^ ws) (hn : h.n = n)
    (hcap : h.cap = dynCap M k n)
    (hN : refRefineNeed M k h n m kW 0 ≤ refRefineScrWords M k n) :
    pTabs + refClosureWords k h n m kW + 2 * refFrontVWords M k h n +
        2 * (h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1))) + 512 < 2 ^ ws ∧
      pCfgZ + 22 < 2 ^ ws ∧ pCfgZ + 22 + 2 < 2 ^ ws ∧ pOutHdr + 9 < 2 ^ ws ∧
      h.cap < 2 ^ ws := by
  obtain ⟨hT, h1, h2, -, -, -, h6⟩ := hL.facts
  unfold dynScrZeroWords refRefineWordBound at hws
  rw [hn, ← hcap] at hws
  unfold refRefineNeed at hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wr_omega

/-- The bounds on the word size that the middle asks for. The expansion starts at the end `hp` of
the arrays of `D_s`, which is in the variable zone of the front. -/
lemma refCore_midFits {M k ws pScr n m kW ms capOut pOutPar xLen : ℕ} {h : DynHdr} {pInX pInBlk
    pMapV pIsApp pLens pSelIdx pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf
    pXHdr pBlk pCfgG pOrderOut pScrG pTabs : ℕ}
    (hL : RefLayoutEq pScr h.cap n (dynEllAut k + 1) pInX pInBlk pMapV pIsApp pLens pSelIdx
      pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG
      pOrderOut pScrG pTabs)
    (hws : pScr + dynScrZeroWords h + refRefineWordBound M k n < 2 ^ ws) (hn : h.n = n)
    (hcap : h.cap = dynCap M k n) (hell : h.ell_aut = dynEllAut k)
    (hN : refRefineNeed M k h n m kW ms ≤ refRefineScrWords M k n)
    (hend : pOutPar + 4 * capOut + capOut * h.ell_aut ≤ pTabs + refFrontVWords M k h n)
    (hx : xLen ≤ n) :
    pOutPar + 4 * capOut + capOut * h.ell_aut + refExpandSpace ms (dynEllAut k) < 2 ^ ws ∧
      pXHdr + 9 < 2 ^ ws ∧
      capOut * (9 * (2 * k + 1) + 9) + xLen + 64 < 2 ^ ws ∧
      refExpandCap ms (9 * (2 * k + 1) + 9) * (9 * (2 * k + 1) + 9) +
          capOut * (9 * (2 * k + 1) + 9) + 2 ^ (9 * (2 * k + 1) + 9 + 1) +
          2 * (9 * (2 * k + 1) + 9) + 64 < 2 ^ ws ∧
      h.cap * dynScl k + h.cap * (dynBagCap k * dynBagCap k) + n +
          clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
            clMaxVerts (leanSmallClosureC k) (dynEllAut k) + 2 * dynBagCap k + 128 < 2 ^ ws ∧
      pOutHdr + 9 + 16 < 2 ^ ws ∧ pResM + 3 < 2 ^ ws := by
  have hbs : 9 * (2 * k + 1) + 9 = dynEllAut k := by unfold dynEllAut leanDynWidth; ring
  have hB : dynBagCap k = dynEllAut k + 1 := rfl
  rw [hbs, hB, hell]
  rw [hell] at hend
  obtain ⟨hT, -, h2, h3, h4, -, -⟩ := hL.facts
  unfold dynScrZeroWords refRefineWordBound at hws
  rw [hn, ← hcap] at hws
  unfold refRefineNeed at hN
  rw [hB] at hN
  -- The parts of the sums that are not linear.
  have hp2 : 2 ≤ 2 ^ (dynEllAut k + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (dynEllAut k + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hE : refExpandCap ms (dynEllAut k) * dynEllAut k + 2 ^ (dynEllAut k + 1) ≤
      refExpandSpace ms (dynEllAut k) := by
    unfold refExpandSpace; wr_omega
  have hcO : capOut * dynEllAut k ≤ pTabs + refFrontVWords M k h n := by wr_omega
  have hMv : dynEllAut k + 1 ≤ clMaxVerts (leanSmallClosureC k) (dynEllAut k) := by
    unfold clMaxVerts; wr_omega
  have hMv2 : 2 * (dynEllAut k + 1) ≤ clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
      clMaxVerts (leanSmallClosureC k) (dynEllAut k) :=
    le_trans (Nat.mul_le_mul_left 2 hMv) (Nat.mul_le_mul_right _ (by wr_omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wr_omega

/-- The bound on the word size that the graft asks for: its scratch and its addresses are part
of `refRefineNeed`, since `|W|` and `|EV|` are at most `cap` and `D_X` has at most
`refExpandCap` nodes. -/
lemma refCore_backFits {M k ws pScr n m kW ms : ℕ} {h : DynHdr} {pInX pInBlk pMapV pIsApp pLens
    pSelIdx pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG
    pOrderOut pScrG pTabs : ℕ}
    (hL : RefLayoutEq pScr h.cap n (dynEllAut k + 1) pInX pInBlk pMapV pIsApp pLens pSelIdx
      pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG
      pOrderOut pScrG pTabs)
    (hws : pScr + dynScrZeroWords h + refRefineWordBound M k n < 2 ^ ws) (hn : h.n = n)
    (hcap : h.cap = dynCap M k n)
    (hN : refRefineNeed M k h n m kW ms ≤ refRefineScrWords M k n) {g : RefGraftIn}
    (hgk : g.k = k) (hgh : g.h = h) (hgn : g.n = n) (hgms : g.ms = ms)
    (hgW : g.W.length ≤ h.cap) (hgEV : g.EV.length ≤ h.cap)
    (hgmX : g.mX ≤ refExpandCap ms (dynEllAut k)) :
    pScrG + refGraftWordNeed g < 2 ^ ws := by
  obtain ⟨hT, -, -, -, -, h5, -⟩ := hL.facts
  unfold dynScrZeroWords refRefineWordBound at hws
  rw [hn, ← hcap] at hws
  unfold refRefineNeed at hN
  unfold refGraftWordNeed refGraftScrWords RefGraftIn.size
  rw [hgk, hgh, hgn, hgms]
  wr_set Q := dynBagCap k * dynBagCap k + 1
  wr_set E := refExpandCap ms (dynEllAut k)
  have h1 : 256 * (g.W.length + g.EV.length + g.mX + 1) * Q ≤
      256 * (2 * h.cap + n + E + 1) * Q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by wr_omega))
  have h2 : 64 * (h.cap + n + E + 1) * Q ≤ 64 * (2 * h.cap + n + E + 1) * Q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by wr_omega))
  have h3 : 256 * (2 * h.cap + n + E + 1) * Q + 64 * (2 * h.cap + n + E + 1) * Q =
      320 * (2 * h.cap + n + E + 1) * Q := by ring
  wr_omega

/-- The facts of the closure that the front gives, in the names that the middle and the graft
use: the marks of `X`, the choice `lam` on the appendices, the minimality of `X`, and the size
of `X`. -/
lemma refFront_zeta {ws : ℕ} {d : RefClosurePhaseIn}
    {hv : RefDynValid d.M d.k d.φ d.h d.a d.s d.D d.nid d.Wl.toFinset}
    {hW : RefPrefixOk d.D d.Wl} {pIsApp : ℕ} {isAppF : List ℕ} {A : List (Fin d.m)}
    {tabsF lensF selIdxF lamIdxF inXF xToVF vToXF : List ℕ}
    {esOf : Fin d.m → List (ZetaEntry (2 * d.k + 1) (leanSmallClosureC d.k + dynEllAut d.k))}
    {qsOf : Fin d.m → List (ℕ × FinGraph)} {lam : Fin d.m → ℕ × FinGraph}
    (hlam : lam = decodeLamEntry (refFrontTC d hv hW pIsApp isAppF A tabsF lensF esOf qsOf)
      lamIdxF)
    (hz : RefZetaStageOut ws (refClosureZetaIn d hv hW pIsApp isAppF A) tabsF lensF esOf qsOf
      selIdxF lamIdxF inXF xToVF vToXF) :
    MarkSetRep d.s.n inXF xToVF vToXF (lambdaVerts d.D d.Wl.toFinset lam) ∧
      (∀ hAT : d.D.IsAnnotatedTD d.s.adj (Finset.range d.s.n),
        IsLambdaOn (leanSmallClosureC d.k) d.D hAT (d.D.tree.appendices d.Wl.toFinset) lam) ∧
      IsWeightMinimal d.s.adj (Finset.range d.s.n) d.D.toRootedTD d.Wl.toFinset d.k
        (leanSmallClosureC d.k) (fun v => (d.D.toRootedTD.depthFun hv.isAnn.1 v : ℤ))
        (lambdaVerts d.D d.Wl.toFinset lam) ∧
      (lambdaVerts d.D d.Wl.toFinset lam).card ≤
        (d.Wl.toFinset.card + (d.D.tree.appendices d.Wl.toFinset).card) *
          clMaxVerts (leanSmallClosureC d.k) (dynEllAut d.k) := by
  subst hlam
  obtain ⟨htcV, -, -, hlamI, -, hmark, hlamOn, -, -, hmin⟩ := id hz
  exact ⟨hmark, fun _ => hlamOn, hmin, refX_card_le htcV hlamI⟩

end RefCoreMath

end MinorDecomp.Dyn
