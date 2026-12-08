module

public import MinorDecomp.Dyn.WramRefineDriverFrontMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The front of `refRefine`: closure, torso and prefix profiles

The first three phases of `refRefine` run in one procedure, `refRefineFront`.

* The closure phase (`refClosurePhase`) finds the closure `X` of the prefix `W`, with the marks
  and the chosen pieces.
* The torso phase (`refTorsoPhase`) writes the torso of `X` as a graph `G` on the indices of
  `X`, its shallow decomposition `D_s`, and the lookup data of `D_s`.
* The prefix phase (`refPrefPhase`) fills the profile rows of the nodes of `W`.

The closure phase and the torso phase use the same words, the variable zone at `pTabs`: the
tables of the closure DP are dead when the torso phase starts. The variable zone has
`refFrontVWords M k h n` words, enough for both. The procedure returns the end of the arrays of
`D_s`. From there to the end of the variable zone the words are free, and the next phase builds
the expanded decomposition there.

The post (`RefFrontOut`) gives the closure, the torso graph `G` with its adjacency (a copy of the
torso of `X` through `xToV`), the shallow decomposition, and the profile rows of `W` as valid
rows of the blockage search (`refFront_rowValid`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section RefFront

/-! ## Sizes -/

/-- The number of vertices of a closure state at `k`, the factor of the raw edges of the torso. -/
def refFrontMv (k : ℕ) : ℕ :=
  clMaxVerts (leanSmallClosureC k) (dynEllAut k)

/-- The largest scratch of the torso phase: at most `n` vertices in `X` and at most
`3 cap Mv²` raw edges, since the order has at most `3 |W| ≤ 3 cap` nodes. -/
def refFrontTorsoMax (M k : ℕ) (h : DynHdr) (n : ℕ) : ℕ :=
  refTorsoPhaseWords M (2 * k + 1) n (3 * h.cap * (refFrontMv k * refFrontMv k))

/-- The variable zone of the front: the tables of the closure DP, and then the torso phase. The
two use the same words, so the zone is their sum. -/
def refFrontVWords (M k : ℕ) (h : DynHdr) (n : ℕ) : ℕ :=
  refZetaTabWords k h + refFrontTorsoMax M k h n

/-- The scratch of the torso phase grows with the number of vertices and of raw edges. -/
lemma refTorsoPhaseWords_mono {M w nX nX' c c' : ℕ} (hn : nX ≤ nX') (hc : c ≤ c') :
    refTorsoPhaseWords M w nX c ≤ refTorsoPhaseWords M w nX' c' := by
  have hb : refTorsoBud M nX c ≤ refTorsoBud M nX' c' := by
    unfold refTorsoBud
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by wr_omega)) (Nat.mul_le_mul_left _ (by wr_omega))
  have h1 := refShallowWordsB_mono (w := w) hb
  have h2 : refTorsoLookupWords w nX (refTorsoBud M nX c) ≤
      refTorsoLookupWords w nX' (refTorsoBud M nX' c') := by
    unfold refTorsoLookupWords
    have := Nat.mul_le_mul_right ((9 * w + 9) * (9 * w + 9)) (Nat.mul_le_mul_left 4 hb)
    wr_omega
  unfold refTorsoPhaseWords refTorsoScrWords
  wr_omega

/-! ## The procedure -/

/-- The front of `refRefine`. Runs the closure phase with `closureP`, the torso phase with
`torsoP` on the variable zone at `pTabs`, and the prefix phase with `prefP`. Returns the end
`pOutPar + 4 capOut + capOut ell` of the arrays of `D_s`. -/
wram_def refRefineFront (closureP torsoP prefP : ℕ)
    (k, c, ell, cap, scl, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pClState, root,
     pW, kW, pMark, pOrder, pIsApp, pCfgZ, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX,
     pRes, M, pOutHdr, pCBag, pProf) {
  _c := closureP(k, c, ell, cap, scl, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep,
    pClState, root, pW, kW, pMark, pOrder, pIsApp, pCfgZ, pTabs, pLens, pSelIdx, pLamIdx, pInX,
    pXToV, pVToX, pRes)
  nApp := mem[pRes]
  nX := mem[pRes + 1]
  ordLen := nApp + kW
  mv := c + ell + 1
  capRaw := ordLen * (mv * mv)
  bs1 := ell + 1
  ew := 2 + mv + mv * mv
  w := 2 * k + 1
  hpEnd := torsoP(pOrder, ordLen, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx, nX, pVToX,
    capRaw, bs1, mv, ew, scl, w, M, pTabs, pOutHdr)
  capOut := mem[pOutHdr + 2]
  pOutPar := mem[pOutHdr + 3]
  pDepL := hpEnd + capOut + capOut
  pTopL := pDepL + capOut
  pEdgesL := pTopL + nX
  _p := prefP(pW, kW, pBagLen, pBag, bs1, pVToX, pCBag, pOutPar, capOut, ell, pDepL, pTopL,
    pEdgesL, pProf)
  pXs := pOutPar + 4 * capOut + capOut * ell
  return pXs
}

/-! ## The specification -/

/-- The traced context of the closure stage of the front. -/
noncomputable def refFrontTC (d : RefClosurePhaseIn)
    (hv : RefDynValid d.M d.k d.φ d.h d.a d.s d.D d.nid d.Wl.toFinset) (hW : RefPrefixOk d.D d.Wl)
    (pIsApp : ℕ) (isAppF : List ℕ) (A : List (Fin d.m)) (tabsF lensF : List ℕ)
    (esOf : Fin d.m → List (ZetaEntry (2 * d.k + 1) (leanSmallClosureC d.k + dynEllAut d.k)))
    (qsOf : Fin d.m → List (ℕ × FinGraph)) : ZetaTraceCtx (Fin d.m) :=
  ⟨(refClosureZetaIn d hv hW pIsApp isAppF A).dp.ctx, d.s.n, tabsF, lensF, esOf, qsOf⟩

/-- What the front gives besides its memory: the appendices `A`, the closure (`RefZetaStageOut`),
the torso graph `G` with its adjacency and treewidth, the shallow decomposition of `G`, and the
profile rows of the nodes of `W`. -/
structure RefFrontOut (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) (d : RefClosurePhaseIn)
    (pIsApp pTabs : ℕ) (A : List (Fin d.m))
    (isAppF tabsF lensF selIdxF lamIdxF inXF xToVF vToXF : List ℕ)
    (G : Graph) (K rootOut ms capOut pOutPar : ℕ) (out : RcOutTD) (profF : List ℕ) : Prop where
  app_nodup : A.Nodup
  app_mem : ∀ y, y ∈ A ↔ y ∈ d.D.tree.appendices d.Wl.toFinset
  app_len : A.length ≤ 2 * d.Wl.length
  isApp_len : isAppF.length = d.h.cap
  G_n : G.n = xToVF.length
  G_m : G.m ≤ (A.length + d.Wl.length) * (refFrontMv d.k * refFrontMv d.k)
  G_simple : G.IsSimple
  G_tw : ¬ G.TreewidthGt (2 * d.k + 1)
  K_pos : 1 ≤ K
  K_le : K ≤ leanBudget (C (2 * d.k + 3)) C' G
  ms_pos : 1 ≤ ms
  ms_le : ms ≤ capOut
  capOut_le : capOut ≤ 4 * K
  root_par : out.outPar.getD rootOut capOut = capOut
  tabs_le : pTabs ≤ pOutPar
  end_le : pOutPar + 4 * capOut + capOut * d.h.ell_aut ≤
    pTabs + refFrontVWords d.M d.k d.h d.s.n
  shallow : RefShallowTD (2 * d.k + 1) G K rootOut ms capOut out
  prof_len : profF.length = d.h.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1))
  zeta : ∃ (hv : RefDynValid d.M d.k d.φ d.h d.a d.s d.D d.nid d.Wl.toFinset)
      (hW : RefPrefixOk d.D d.Wl) (esOf : _) (qsOf : _),
    RefZetaStageOut ws (refClosureZetaIn d hv hW pIsApp isAppF A) tabsF lensF esOf qsOf
      selIdxF lamIdxF inXF xToVF vToXF ∧
    (∀ i < xToVF.length, ∀ j < xToVF.length, G.adj.Adj i j ↔
      (torso d.s.adj (Finset.range d.s.n) (lambdaVerts d.D d.Wl.toFinset
        (decodeLamEntry (refFrontTC d hv hW pIsApp isAppF A tabsF lensF esOf qsOf) lamIdxF))).Adj
        (xToVF.getD i 0) (xToVF.getD j 0)) ∧
    ∀ v ∈ d.Wl.toFinset, ProfRowValid d.s.adj (Finset.range d.s.n)
      (lambdaVerts d.D d.Wl.toFinset
        (decodeLamEntry (refFrontTC d hv hW pIsApp isAppF A tabsF lensF esOf qsOf) lamIdxF))
      d.D (dynEllAut d.k + 1) profF d.nid v

/-- **Specification of `refRefineFront`.**

* Pre: as for the closure phase (so `dep` holds the depths of the nodes of `W ∪ App(W)`), with
  `C (2k + 3) ≤ M` and `C' ≤ M` for the lean algorithm, a variable zone of
  `refFrontVWords M k h n` words at `pTabs`, the header block of `D_s` at `pOutHdr`, and two
  blocks for the prefix phase: `cap B` words at `pCBag` and `cap B²` words at `pProf`, with
  `B = dynEllAut k + 1`. One bound on the word size covers the phases.
* Post: the facts `RefFrontOut`. The memory holds the arrays of the dynamic structure as on
  entry, the outputs of the closure phase, the arrays of `D_s` at `pOutPar` with their header,
  and the profile rows at `pProf`. The words of the variable zone before `pOutPar` and after the
  arrays of `D_s` (from the return value on) come back as blocks. -/
noncomputable def refRefineFrontSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec RefClosurePhaseIn where
  pre := fun d args =>
    ⨆ (pW : ℕ) (pMark : ℕ) (pOrder : ℕ) (pIsApp : ℕ) (pCfgZ : ℕ) (pTabs : ℕ) (pLens : ℕ)
      (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pRes : ℕ) (pOutHdr : ℕ)
      (pCBag : ℕ) (pProf : ℕ),
      ⌜args = [d.h.k, d.h.cCl, d.h.ell_aut, d.h.cap, d.h.Scl, d.h.pPar,
          d.h.pLeft, d.h.pRight, d.h.pBagLen, d.h.pBag, d.h.pEdges, d.h.pDep, d.h.pClState,
          d.h.root, pW, d.Wl.length, pMark, pOrder, pIsApp, pCfgZ, pTabs, pLens,
          pSelIdx, pLamIdx, pInX, pXToV, pVToX, pRes, d.h.M, pOutHdr, pCBag, pProf] ∧
        RefDynValid d.M d.k d.φ d.h d.a d.s d.D d.nid d.Wl.toFinset ∧
        RefPrefixOk d.D d.Wl ∧
        (∀ v ∈ dpNodes d.D.tree d.Wl.toFinset, d.a.dep.getD (d.nid v) 0 = d.D.tree.depth v) ∧
        TreewidthAtMost d.s.adj (Finset.range d.s.n) d.k ∧
        C (2 * d.k + 3) ≤ d.M ∧ C' ≤ d.M ∧
        pTabs + refClosureWords d.k d.h d.s.n d.m d.Wl.length +
          2 * refFrontVWords d.M d.k d.h d.s.n +
          2 * (d.h.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1))) + 512 < 2 ^ ws ∧
        pCfgZ + 22 < 2 ^ ws ∧ pRes + 2 < 2 ^ ws ∧ pOutHdr + 9 < 2 ^ ws⌝ *
      Assn.list d.h.pPar d.a.par * Assn.list d.h.pLeft d.a.left *
      Assn.list d.h.pRight d.a.right * Assn.list d.h.pBagLen d.a.bagLen *
      Assn.list d.h.pBag d.a.bag * Assn.list d.h.pEdges d.a.edges *
      Assn.list d.h.pDep d.a.dep * Assn.list d.h.pClState d.a.clState *
      Assn.list pW (d.Wl.map d.nid) * Assn.list pMark (List.replicate d.h.cap 0) *
      Assn.list pInX (List.replicate d.s.n 0) *
      Assn.block pOrder (3 * d.Wl.length) * Assn.block pIsApp d.h.cap * Assn.block pCfgZ 22 *
      Assn.block pTabs (refFrontVWords d.M d.k d.h d.s.n) * Assn.block pLens d.h.cap *
      Assn.block pSelIdx d.h.cap * Assn.block pLamIdx d.h.cap * Assn.block pXToV d.s.n *
      Assn.block pVToX d.s.n * Assn.block pRes 2 * Assn.block pOutHdr 9 *
      Assn.block pCBag (d.h.cap * (dynEllAut d.k + 1)) *
      Assn.block pProf (d.h.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)))
  post := fun d args r =>
    ⨆ (pW : ℕ) (pMark : ℕ) (pOrder : ℕ) (pIsApp : ℕ) (pCfgZ : ℕ) (pTabs : ℕ) (pLens : ℕ)
      (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pRes : ℕ) (pOutHdr : ℕ)
      (pCBag : ℕ) (pProf : ℕ) (A : List (Fin d.m)) (isAppF : List ℕ) (tabsF : List ℕ)
      (lensF : List ℕ) (selIdxF : List ℕ) (lamIdxF : List ℕ) (inXF : List ℕ) (xToVF : List ℕ)
      (vToXF : List ℕ) (G : Graph) (K : ℕ) (rootOut : ℕ) (ms : ℕ) (capOut : ℕ) (pOutPar : ℕ)
      (hpEnd : ℕ) (out : RcOutTD) (profF : List ℕ),
      ⌜args = [d.h.k, d.h.cCl, d.h.ell_aut, d.h.cap, d.h.Scl, d.h.pPar,
          d.h.pLeft, d.h.pRight, d.h.pBagLen, d.h.pBag, d.h.pEdges, d.h.pDep, d.h.pClState,
          d.h.root, pW, d.Wl.length, pMark, pOrder, pIsApp, pCfgZ, pTabs, pLens,
          pSelIdx, pLamIdx, pInX, pXToV, pVToX, pRes, d.h.M, pOutHdr, pCBag, pProf] ∧
        r = pOutPar + 4 * capOut + capOut * d.h.ell_aut ∧
        RefFrontOut ws C C' d pIsApp pTabs A isAppF tabsF lensF selIdxF lamIdxF inXF xToVF vToXF
          G K rootOut ms capOut pOutPar out profF⌝ *
      Assn.list d.h.pPar d.a.par * Assn.list d.h.pLeft d.a.left *
      Assn.list d.h.pRight d.a.right * Assn.list d.h.pBagLen d.a.bagLen *
      Assn.list d.h.pBag d.a.bag * Assn.list d.h.pEdges d.a.edges *
      Assn.list d.h.pDep d.a.dep * Assn.list d.h.pClState d.a.clState *
      Assn.list pW (d.Wl.map d.nid) * Assn.list pMark (List.replicate d.h.cap 0) *
      Assn.list pInX inXF *
      Assn.list pOrder ((A ++ d.Wl).map d.nid) *
      Assn.block (pOrder + (A ++ d.Wl).length) (3 * d.Wl.length - (A ++ d.Wl).length) *
      Assn.list pIsApp isAppF * Assn.block pCfgZ 22 *
      Assn.block pLens d.h.cap * Assn.block pSelIdx d.h.cap * Assn.list pLamIdx lamIdxF *
      Assn.list pXToV xToVF * Assn.block (pXToV + xToVF.length) (d.s.n - xToVF.length) *
      Assn.list pVToX vToXF * Assn.list pRes [A.length, xToVF.length] *
      Assn.block pTabs (pOutPar - pTabs) * rcOutArraysAssn pOutPar capOut out *
      Assn.block r (pTabs + refFrontVWords d.M d.k d.h d.s.n - r) *
      Assn.list pOutHdr [rootOut, ms, capOut, pOutPar, pOutPar + capOut,
        pOutPar + capOut + capOut, pOutPar + capOut + capOut + capOut,
        pOutPar + capOut + capOut + capOut + capOut, hpEnd] *
      Assn.block pCBag (d.h.cap * (dynEllAut d.k + 1)) * Assn.list pProf profF

/-! ## The proof -/

/-- The cost of the torso phase of the front, in the size of `W`: the order has at most `3 |W|`
nodes, `X` has at most `3 |W| Mv` vertices (`refX_card_le`), and the torso has at most
`3 |W| Mv²` raw edges. -/
def refFrontTorsoCost (M k kW : ℕ) : ℕ :=
  3 * kW * (refFrontMv k * refFrontMv k + 1) +
    refTorsoPhaseWords M (2 * k + 1) (3 * kW * refFrontMv k)
      (3 * kW * (refFrontMv k * refFrontMv k)) + 1

/-- The cost of the prefix phase of the front: `refPrefPhaseCost` with `B = ell_aut + 1` and the
stride `9 (2k + 1) + 9` of `D_s`. -/
def refFrontPrefCost (k kW : ℕ) : ℕ :=
  kW * ((dynEllAut k + 1) * ((dynEllAut k + 1) * (9 * (2 * k + 1) + 9 + 1) + 1) + 1) + 1

/-- The words of the torso phase before the arrays of `D_s` make one block: the graph `G`, the
rest of its raw space, the scratch of `refExtractTorso`, and the shallow space before `pOutPar`. -/
lemma refFront_memLo {hp capRaw nX pOutPar : ℕ} {G : Graph} (hm : G.m ≤ capRaw)
    (hle : refTorsoHs hp nX capRaw ≤ pOutPar) :
    Assn.list hp G.encode * Assn.block (hp + 2 + 2 * G.m) (2 * (capRaw - G.m)) *
        Assn.block (hp + (2 + 2 * capRaw)) (refTorsoScrWords nX capRaw) *
        Assn.block (refTorsoHs hp nX capRaw) (pOutPar - refTorsoHs hp nX capRaw) ≤
      Assn.block hp (pOutPar - hp) := by
  have h1 : Assn.list hp G.encode ≤ Assn.block hp (2 * G.m + 2) :=
    Assn.list_le_block (refGraph_encode_length G)
  have h2 : Assn.block hp (2 * G.m + 2) * Assn.block (hp + 2 + 2 * G.m) (2 * (capRaw - G.m)) *
        Assn.block (hp + (2 + 2 * capRaw)) (refTorsoScrWords nX capRaw) *
        Assn.block (refTorsoHs hp nX capRaw) (pOutPar - refTorsoHs hp nX capRaw) =
      Assn.block hp (pOutPar - hp) := by
    unfold refTorsoHs at hle ⊢
    rw [refBlock_cat (a := hp) (b := hp + 2 + 2 * G.m) (n := 2 * G.m + 2)
        (k := 2 * (capRaw - G.m)) (by wr_omega),
      refBlock_cat (a := hp) (b := hp + (2 + 2 * capRaw)) (n := 2 * G.m + 2 + 2 * (capRaw - G.m))
        (k := refTorsoScrWords nX capRaw) (by wr_omega),
      refBlock_cat (a := hp) (b := hp + (2 + 2 * capRaw) + refTorsoScrWords nX capRaw)
        (n := 2 * G.m + 2 + 2 * (capRaw - G.m) + refTorsoScrWords nX capRaw)
        (k := pOutPar - (hp + (2 + 2 * capRaw) + refTorsoScrWords nX capRaw)) (by wr_omega)]
    congr 1
    wr_omega
  rw [← h2]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) le_rfl)
    le_rfl

/-- The words of the torso phase after the arrays of `D_s` make one block, together with the rest
of the variable zone: the free words up to the end `e` of the shallow space, the lookup arrays,
the rest of the scratch of the torso phase up to `t`, and the `r` words after it. -/
lemma refFront_memHi {e0 e c nX bb t r a S : ℕ} {dep top edges : List ℕ}
    (hdep : dep.length = c) (htop : top.length = nX) (hedges : edges.length = c * bb)
    (h1 : e0 ≤ e) (h2 : e + c + c + c + nX + c * bb ≤ t) (ha : a = e0) (hS : S = t + r - e0) :
    Assn.block e0 (e - e0) * Assn.block e c * Assn.block (e + c) c *
        Assn.list (e + c + c) dep * Assn.list (e + c + c + c) top *
        Assn.list (e + c + c + c + nX) edges *
        Assn.block (e + c + c + c + nX + c * bb) (t - (e + c + c + c + nX + c * bb)) *
        Assn.block t r ≤
      Assn.block a S := by
  subst a S
  have hL := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.list_le_block (a := e + c + c) hdep) (Assn.list_le_block (a := e + c + c + c) htop))
    (Assn.list_le_block (a := e + c + c + c + nX) hedges)
  have h3 : Assn.block e0 (e - e0) * Assn.block e c * Assn.block (e + c) c *
        (Assn.block (e + c + c) c * Assn.block (e + c + c + c) nX *
          Assn.block (e + c + c + c + nX) (c * bb)) *
        Assn.block (e + c + c + c + nX + c * bb) (t - (e + c + c + c + nX + c * bb)) *
        Assn.block t r =
      Assn.block e0 (t + r - e0) := by
    simp only [← mul_assoc]
    rw [refBlock_cat (a := e0) (b := e) (n := e - e0) (k := c) (by wr_omega),
      refBlock_cat (a := e0) (b := e + c) (n := e - e0 + c) (k := c) (by wr_omega),
      refBlock_cat (a := e0) (b := e + c + c) (n := e - e0 + c + c) (k := c) (by wr_omega),
      refBlock_cat (a := e0) (b := e + c + c + c) (n := e - e0 + c + c + c) (k := nX) (by wr_omega),
      refBlock_cat (a := e0) (b := e + c + c + c + nX) (n := e - e0 + c + c + c + nX)
        (k := c * bb) (by wr_omega),
      refBlock_cat (a := e0) (b := e + c + c + c + nX + c * bb)
        (n := e - e0 + c + c + c + nX + c * bb) (k := t - (e + c + c + c + nX + c * bb))
        (by wr_omega),
      refBlock_cat (a := e0) (b := t)
        (n := e - e0 + c + c + c + nX + c * bb + (t - (e + c + c + c + nX + c * bb))) (k := r)
        (by wr_omega)]
    congr 1
    wr_omega
  rw [← h3]
  calc _ = Assn.block e0 (e - e0) * Assn.block e c * Assn.block (e + c) c *
        (Assn.list (e + c + c) dep * Assn.list (e + c + c + c) top *
          Assn.list (e + c + c + c + nX) edges) *
        Assn.block (e + c + c + c + nX + c * bb) (t - (e + c + c + c + nX + c * bb)) *
        Assn.block t r := by simp only [mul_assoc]
    _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le le_rfl hL) le_rfl) le_rfl

set_option maxHeartbeats 2000000 in
/-- `refRefineFront` meets `refRefineFrontSpec`, with the costs of its three phases and a
constant. -/
theorem refRefineFront_meets {ws : ℕ} {prog : Program} {f closureP torsoP prefP : ℕ}
    {C : ℕ → ℕ} {C' : ℕ} {Kc Kt Kp : ℕ}
    (hf : prog.procs[f]? = some (refRefineFront closureP torsoP prefP))
    (hcl : Meets ws prog closureP ((refClosurePhaseSpec ws).withCost fun d _ =>
      Kc * refClosurePhaseCost d))
    (htorso : Meets ws prog torsoP ((refTorsoPhaseSpec ws C C').withCost fun d _ =>
      Kt * refTorsoPhaseCost d))
    (hpref : Meets ws prog prefP ((refPrefPhaseSpec ws).withCost fun d _ =>
      Kp * refPrefPhaseCost d)) :
    Meets ws prog f ((refRefineFrontSpec ws C C').withCost fun d _ =>
      Kc * refClosurePhaseCost d + Kt * refFrontTorsoCost d.M d.k d.Wl.length +
        Kp * refFrontPrefCost d.k d.Wl.length + 200) := by
  sep_enter d with hv hW hdep htw hCM hC'M hws hpC hpR hpO
  obtain ⟨-, hk, -, hell, -, hcCl, -, -, -, -, hScl, -, -, hM⟩ := hv.params
  apply ref_se_hide_Q; intro Qpost hQpost
  sep_apply (show Assn.block pTabs (refFrontVWords d.M d.k d.h d.s.n) =
      Assn.block pTabs (refZetaTabWords d.k d.h) *
      Assn.block (pTabs + refZetaTabWords d.k d.h) (refFrontTorsoMax d.M d.k d.h d.s.n) from
    Assn.block_add _ _ _)
  have hwsCl : pTabs + refClosureWords d.k d.h d.s.n d.m d.Wl.length < 2 ^ ws := by wr_omega
  sep_step from d with hAnd hAmem hAlen hisL hfin
  sep_apply (Assn.block_add pTabs (refZetaTabWords d.k d.h)
    (refFrontTorsoMax d.M d.k d.h d.s.n)).symm
  -- Sizes of the registers.
  have hWcap : d.Wl.length ≤ d.h.cap := refWl_length_le hv hW.nodup
  have hMvE : refFrontMv d.k = d.h.cCl + d.h.ell_aut + 1 := by
    unfold refFrontMv clMaxVerts; rw [hcCl, hell]
  have hMv2 : refFrontMv d.k * refFrontMv d.k ≤ refClosureWords d.k d.h d.s.n d.m d.Wl.length := by
    unfold refClosureWords refFrontMv clMaxVerts; dsimp only; wr_omega
  have hkMv : 2 * d.k + 1 ≤ refFrontMv d.k := by
    unfold refFrontMv clMaxVerts dynEllAut leanDynWidth; wr_omega
  have hMv1 : refFrontMv d.k ≤ refFrontMv d.k * refFrontMv d.k :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hcapB : (A.length + d.Wl.length) * (refFrontMv d.k * refFrontMv d.k) ≤
      refFrontTorsoMax d.M d.k d.h d.s.n := by
    have h1 : (A.length + d.Wl.length) * (refFrontMv d.k * refFrontMv d.k) ≤
        3 * d.h.cap * (refFrontMv d.k * refFrontMv d.k) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    unfold refFrontTorsoMax refTorsoPhaseWords
    wr_omega
  have hVW : refFrontTorsoMax d.M d.k d.h d.s.n ≤ refFrontVWords d.M d.k d.h d.s.n := by
    unfold refFrontVWords; wr_omega
  have hW1 : 1 ≤ d.Wl.length := List.length_pos_iff.mpr hW.ne
  have hMvT : refFrontMv d.k * refFrontMv d.k ≤
      (A.length + d.Wl.length) * (refFrontMv d.k * refFrontMv d.k) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hW3 : 3 * d.Wl.length ≤ refClosureWords d.k d.h d.s.n d.m d.Wl.length := by
    unfold refClosureWords; dsimp only; wr_omega
  rw [hMvE] at hMv2 hkMv hMv1 hcapB hMvT
  have hb0 : A.length + d.Wl.length < 2 ^ ws := by wr_omega
  have hb1 : 2 * d.h.k + 1 < 2 ^ ws := by wr_omega
  have hb2 : (d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1) +
      (d.h.cCl + d.h.ell_aut + 1) + 2 < 2 ^ ws := by wr_omega
  have hb3 : (A.length + d.Wl.length) *
      ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)) < 2 ^ ws := by wr_omega
  sep_step -- nApp
  sep_step -- nX
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnApp hnX
  subst hnApp hnX
  apply ref_se_hide_Hs; intro Hmid1 hHmid1
  sep_step -- ordLen
  subst hordLen
  sep_step -- mv
  subst hmv
  sep_step -- capRaw
  sep_step -- bs1
  sep_step -- ew
  sep_step -- w
  subst hcapRaw hbs1 hew hw
  apply ref_se_unhide_Hs hHmid1; clear hHmid1
  -- The closure, and the facts for the torso phase.
  obtain ⟨hv', hW', esOf, qsOf, hZ⟩ := hfin
  have hord := refOrder_bottomUp hW hAnd hAmem
  obtain ⟨htcV, hselL, hlamL, hlam, htr, hmark, hlamOn, htwX, hadjT, hmin⟩ := id hZ
  have hMvE' : clMaxVerts (leanSmallClosureC d.k) (dynEllAut d.k) =
      d.h.cCl + d.h.ell_aut + 1 := hMvE
  have hEW : clEntryWords (leanSmallClosureC d.k) (dynEllAut d.k) =
      2 + (d.h.cCl + d.h.ell_aut + 1) +
        (d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1) := by
    unfold clEntryWords; rw [hMvE']
  have hScl' : d.h.Scl = clStateRowWords (leanSmallClosureC d.k) (dynEllAut d.k) := hScl
  have hCM' : C (2 * d.k + 1 + 2) ≤ d.M := by
    rw [show 2 * d.k + 1 + 2 = 2 * d.k + 3 by ring]; exact hCM
  have hM1 : 1 ≤ d.M := hv.one_le_M
  have hnX : xToVF.length ≤ d.s.n := markSetRep_le_n hmark
  have hPT : refTorsoPhaseWords d.M (2 * d.k + 1) xToVF.length
      ((A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1))) ≤
      refFrontTorsoMax d.M d.k d.h d.s.n := by
    unfold refFrontTorsoMax
    rw [hMvE]
    exact refTorsoPhaseWords_mono hnX (Nat.mul_le_mul_right _ (by wr_omega))
  let TC := refFrontTC d hv' hW' pIsApp isAppF A tabsF lensF esOf qsOf
  have htcV' : TC.Valid ws := htcV
  have hord' : IsBottomUpDPOrder TC.ctx.AT TC.ctx.Tpref (A ++ d.Wl) := hord
  have hlamL' : lamIdxF.length = TC.ctx.cfg.cap := hlamL
  have hlam' : ∀ a ∈ TC.ctx.AT.tree.appendices TC.ctx.Tpref,
      lamIdxF.getD (TC.ctx.nid a) 0 < (TC.qsOf a).length := hlam
  have hmark' : MarkSetRep TC.n inXF xToVF vToXF
      (lambdaVerts TC.ctx.AT TC.ctx.Tpref (decodeLamEntry TC lamIdxF)) := hmark
  have htwX' : TreewidthAtMost (lambdaGraph TC.ctx.AT TC.ctx.Tpref (decodeLamEntry TC lamIdxF))
      (lambdaVerts TC.ctx.AT TC.ctx.Tpref (decodeLamEntry TC lamIdxF)) (2 * TC.ctx.k + 1) := htwX
  have hraw : (A ++ d.Wl).length * (clMaxVerts TC.ctx.c TC.ctx.ell *
      clMaxVerts TC.ctx.c TC.ctx.ell) ≤
      (A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)) := by
    show (A ++ d.Wl).length * (clMaxVerts (leanSmallClosureC d.k) (dynEllAut d.k) *
      clMaxVerts (leanSmallClosureC d.k) (dynEllAut d.k)) ≤ _
    rw [hMvE', List.length_append]
  have hcw : d.h.cap * clStateRowWords (leanSmallClosureC d.k) (dynEllAut d.k) +
      d.h.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)) +
      clMaxVerts (leanSmallClosureC d.k) (dynEllAut d.k) *
        clMaxVerts (leanSmallClosureC d.k) (dynEllAut d.k) + 2 * d.s.n ≤
      refClosureWords d.k d.h d.s.n d.m d.Wl.length := by
    have hrw : (refZetaCfgIn d.k d.h 0).cfg.clRowW =
        clStateRowWords (leanSmallClosureC d.k) (dynEllAut d.k) := rfl
    unfold refClosureWords; dsimp only
    rw [hrw]
    unfold clMaxVerts
    wr_omega
  have hwsT : (A ++ d.Wl).length + TC.ctx.cfg.cap * ((TC.ctx.ell + 1) * (TC.ctx.ell + 1)) +
      TC.ctx.cfg.cap * clStateRowWords TC.ctx.c TC.ctx.ell +
      clMaxVerts TC.ctx.c TC.ctx.ell * clMaxVerts TC.ctx.c TC.ctx.ell + TC.n +
      (A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)) +
      64 < 2 ^ ws := by
    show (A ++ d.Wl).length + d.h.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)) +
      d.h.cap * clStateRowWords (leanSmallClosureC d.k) (dynEllAut d.k) +
      clMaxVerts (leanSmallClosureC d.k) (dynEllAut d.k) *
        clMaxVerts (leanSmallClosureC d.k) (dynEllAut d.k) + d.s.n + _ + 64 < 2 ^ ws
    rw [List.length_append]
    have hAW : A.length + d.Wl.length ≤ (A.length + d.Wl.length) *
        ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    wr_omega
  obtain ⟨hpreT, hcanT⟩ := refTorso_pre htcV' hord' hlamL' hlam' hmark' hraw hwsT
  have htwT : ∀ G : Graph, G.n = xToVF.length → G.IsSimple →
      (∀ a b, G.adj.Adj a b ↔ RefTorsoAdj (refTorsoIn TC (A ++ d.Wl) lamIdxF inXF xToVF vToXF
        ((A.length + d.Wl.length) *
          ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)))) a b) →
      ¬ G.TreewidthGt (2 * d.k + 1) := fun G hn hs hadj =>
    refTorso_not_treewidthGt htcV' hord' hlam' hmark' htwX' hn hs hadj
  have hcanT' : ∀ i < ((A ++ d.Wl).map d.nid).length,
      (refNodeGraph TC lamIdxF (((A ++ d.Wl).map d.nid).getD i 0)).IsCanonical ∧
      (refNodeGraph TC lamIdxF (((A ++ d.Wl).map d.nid).getD i 0)).verts ⊆
        lambdaVerts d.D d.Wl.toFinset (decodeLamEntry TC lamIdxF) := fun i hi =>
    hcanT i (by rw [List.length_map] at hi; exact hi)
  have hwsP : pTabs + 2 * refTorsoPhaseWords d.M (2 * d.k + 1) xToVF.length
      ((A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1))) +
      512 < 2 ^ ws := by wr_omega
  sep_apply (show Assn.block pTabs (refZetaTabWords d.k d.h + refFrontTorsoMax d.M d.k d.h d.s.n) =
      Assn.block pTabs (refTorsoPhaseWords d.M (2 * d.k + 1) xToVF.length
        ((A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)))) *
      Assn.block (pTabs + refTorsoPhaseWords d.M (2 * d.k + 1) xToVF.length
        ((A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1))))
        (refZetaTabWords d.k d.h + refFrontTorsoMax d.M d.k d.h d.s.n -
          refTorsoPhaseWords d.M (2 * d.k + 1) xToVF.length
            ((A.length + d.Wl.length) *
              ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)))) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  have hpreT' : RefCollectTorsoIn.Pre ws ⟨leanSmallClosureC d.k, dynEllAut d.k, d.h.cap, d.s.n,
      (A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)),
      (A ++ d.Wl).map d.nid, isAppF, d.a.bagLen, d.a.bag, d.a.edges, d.a.clState, lamIdxF, vToXF,
      refNodeGraph TC lamIdxF, refAppAdh TC, refAppR TC, refAppQs TC⟩ := hpreT
  have hmarkL : MarkSetRep d.s.n inXF xToVF vToXF
      (lambdaVerts d.D d.Wl.toFinset (decodeLamEntry TC lamIdxF)) := hmark'
  have htwT' : ∀ G : Graph, G.n = xToVF.length → G.IsSimple →
      (∀ a b, G.adj.Adj a b ↔ RefTorsoAdj ⟨⟨leanSmallClosureC d.k, dynEllAut d.k, d.h.cap, d.s.n,
        (A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)),
        (A ++ d.Wl).map d.nid, isAppF, d.a.bagLen, d.a.bag, d.a.edges, d.a.clState, lamIdxF,
        vToXF, refNodeGraph TC lamIdxF, refAppAdh TC, refAppR TC, refAppQs TC⟩, inXF, xToVF,
        lambdaVerts d.D d.Wl.toFinset (decodeLamEntry TC lamIdxF)⟩ a b) →
      ¬ G.TreewidthGt (2 * d.k + 1) := htwT
  have hXc : xToVF.length ≤ 3 * d.Wl.length * (d.h.cCl + d.h.ell_aut + 1) := by
    have h1 := refX_card_le htcV' hlam'
    rw [← markSetRep_card hmark'] at h1
    have h2 : TC.ctx.Tpref.card = d.Wl.length := List.toFinset_card_of_nodup hW.nodup
    have h3 : (TC.ctx.AT.tree.appendices TC.ctx.Tpref).card = A.length := by
      have hA : A.toFinset = d.D.tree.appendices d.Wl.toFinset := by
        ext y; rw [List.mem_toFinset]; exact hAmem y
      show (d.D.tree.appendices d.Wl.toFinset).card = A.length
      rw [← hA, List.toFinset_card_of_nodup hAnd]
    have h4 : clMaxVerts TC.ctx.c TC.ctx.ell = d.h.cCl + d.h.ell_aut + 1 := hMvE'
    rw [h2, h3, h4] at h1
    calc xToVF.length ≤ (d.Wl.length + A.length) * (d.h.cCl + d.h.ell_aut + 1) := h1
      _ ≤ 3 * d.Wl.length * (d.h.cCl + d.h.ell_aut + 1) := Nat.mul_le_mul_right _ (by wr_omega)
  have hGadj : ∀ G : Graph, (∀ a b, G.adj.Adj a b ↔ RefTorsoAdj
        ⟨⟨leanSmallClosureC d.k, dynEllAut d.k, d.h.cap, d.s.n,
        (A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)),
        (A ++ d.Wl).map d.nid, isAppF, d.a.bagLen, d.a.bag, d.a.edges, d.a.clState, lamIdxF,
        vToXF, refNodeGraph TC lamIdxF, refAppAdh TC, refAppR TC, refAppQs TC⟩, inXF, xToVF,
        lambdaVerts d.D d.Wl.toFinset (decodeLamEntry TC lamIdxF)⟩ a b) →
      ∀ i < xToVF.length, ∀ j < xToVF.length, G.adj.Adj i j ↔
        (torso d.s.adj (Finset.range d.s.n) (lambdaVerts d.D d.Wl.toFinset
          (decodeLamEntry TC lamIdxF))).Adj (xToVF.getD i 0) (xToVF.getD j 0) :=
    fun G hG i hi j hj =>
      (refTorso_adj_iff htcV' hord' hlam' hmark' (fun a b => hG a b) i hi j hj).trans
        (hadjT _ _)
  have hsubX : ∀ v ∈ d.Wl.toFinset,
      d.D.bag v ⊆ lambdaVerts d.D d.Wl.toFinset (decodeLamEntry TC lamIdxF) :=
    fun _ hv => refBag_sub_lambdaVerts hv
  have hpm := refFront_prefMap hv rfl hmarkL hsubX
  have hTC : refTorsoPhaseCost (⟨⟨⟨leanSmallClosureC d.k, dynEllAut d.k, d.h.cap, d.s.n,
        (A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)),
        (A ++ d.Wl).map d.nid, isAppF, d.a.bagLen, d.a.bag, d.a.edges, d.a.clState, lamIdxF,
        vToXF, refNodeGraph TC lamIdxF, refAppAdh TC, refAppR TC, refAppQs TC⟩, inXF, xToVF,
        lambdaVerts d.D d.Wl.toFinset (decodeLamEntry TC lamIdxF)⟩, 2 * d.k + 1, d.M⟩ :
          RefTorsoPhaseIn) ≤ refFrontTorsoCost d.M d.k d.Wl.length := by
    unfold refTorsoPhaseCost refFrontTorsoCost
    dsimp only
    rw [List.length_map, List.length_append, hMvE', hMvE]
    have h1 : refTorsoPhaseWords d.M (2 * d.k + 1) xToVF.length
        ((A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1))) ≤
        refTorsoPhaseWords d.M (2 * d.k + 1) (3 * d.Wl.length * (d.h.cCl + d.h.ell_aut + 1))
          (3 * d.Wl.length * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1))) :=
      refTorsoPhaseWords_mono hXc (Nat.mul_le_mul_right _ (by wr_omega))
    have h2 : (A.length + d.Wl.length) *
        ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1) + 1) ≤
        3 * d.Wl.length * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1) + 1) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  clear hpreT hcanT htwT htcV hselL hlamL hlam htr hmark hlamOn htwX hmin htcV' hord' hlamL'
    hlam' htwX' hraw hcw hwsT hord hmark'
  sep_step from (⟨⟨⟨leanSmallClosureC d.k, dynEllAut d.k, d.h.cap, d.s.n,
      (A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)),
      (A ++ d.Wl).map d.nid, isAppF, d.a.bagLen, d.a.bag, d.a.edges, d.a.clState, lamIdxF, vToXF,
      refNodeGraph TC lamIdxF, refAppAdh TC, refAppR TC, refAppQs TC⟩, inXF, xToVF,
      lambdaVerts d.D d.Wl.toFinset (decodeLamEntry TC lamIdxF)⟩, 2 * d.k + 1, d.M⟩ :
        RefTorsoPhaseIn) with ha1 ha2 ha3 ha4 ha5 ha6 ha7 hGn hGm hGs hGadjT hK1 hKle hms1 hmsle
    hcapK hroot hhs hend1 hend2 hend3 hsh hlv hlok
  sep_step -- capOut
  sep_step -- pOutPar
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcapOut_1 hpOutPar_1
  subst hcapOut_1 hpOutPar_1
  clear ha1 ha2 ha3 ha4 ha5 ha6 ha7
  obtain ⟨hTopL, hDepL, hBLL, hBagLL, hEdgesL, hlvW⟩ := id hlv
  have hbs : d.h.ell_aut = 9 * (2 * d.k + 1) + 9 := by
    rw [hell]; unfold dynEllAut leanDynWidth; wr_omega
  apply ref_se_hide_Hs; intro Hmid2 hHmid2
  sep_step -- pDepL
  sep_step -- pTopL
  sep_step -- pEdgesL
  subst hpDepL hpEdgesL
  apply ref_se_unhide_Hs hHmid2; clear hHmid2
  -- The facts for the prefix phase.
  have hWnd : (d.Wl.map d.nid).Nodup := hW.nodup.map hv.clRep.nid_inj
  have hWS := hv.clRep.wellSized
  unfold FlatTD.WellSized at hWS
  obtain ⟨-, -, -, -, hblL, hbagL, -⟩ := hWS
  have hblL' : d.a.bagLen.length = d.h.cap := hblL
  have hbagL' : d.a.bag.length = d.h.cap * (dynEllAut d.k + 1) := hbagL
  clear hblL hbagL
  have hnidW : ∀ x ∈ d.Wl.map d.nid, x < d.h.cap := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact hv.clRep.nid_lt v
  have hblB := refBagLen_le hv
  have hpm' : ∀ x ∈ d.Wl.map d.nid, ∀ j < d.a.bagLen.getD x 0,
      d.a.bag.getD (x * (dynEllAut d.k + 1) + j) 0 < vToXF.length ∧
      vToXF.getD (d.a.bag.getD (x * (dynEllAut d.k + 1) + j) 0) 0 < G.n := by
    rw [hGn]; exact hpm
  have hcB : d.h.cap * (dynEllAut d.k + 1) ≤
      d.h.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by wr_omega))
  have hcB2 : d.h.cap ≤ d.h.cap * (dynEllAut d.k + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hcB3 : (dynEllAut d.k + 1) * (dynEllAut d.k + 1) ≤
      d.h.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hB2 : dynEllAut d.k + 1 + 1 ≤ (dynEllAut d.k + 1) * (dynEllAut d.k + 1) := by
    unfold dynEllAut leanDynWidth; wr_nlinarith
  have hcB4 : d.h.cap * (dynEllAut d.k + 1) + d.h.cap ≤
      d.h.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)) := by
    have := Nat.mul_le_mul_left d.h.cap hB2
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have hwP1 : pOutPar_1 + 4 * capOut_1 + capOut_1 * (9 * (2 * d.k + 1) + 9) < 2 ^ ws := by
    wr_omega
  have hwP2 : 2 * (d.h.cap * (dynEllAut d.k + 1)) + (d.Wl.map d.nid).length + d.h.cap + 16 <
      2 ^ ws := by
    rw [List.length_map]; wr_omega
  have hwP3 : d.h.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)) + (d.Wl.map d.nid).length +
      (dynEllAut d.k + 1) * (dynEllAut d.k + 1) + 32 < 2 ^ ws := by
    rw [List.length_map]; wr_omega
  sep_step from (⟨d.Wl.map d.nid, d.a.bagLen, d.a.bag, vToXF, d.h.cap, dynEllAut d.k + 1, out,
    capOut_1, 9 * (2 * d.k + 1) + 9, G.n, topList, depList, edgesFlat, G.adj⟩ : RefPrefPhaseIn)
    with hq1 hq2 hq3 hprofL hrows
  -- The memory of the variable zone.
  have hTopL' : topList.length = xToVF.length := by rw [← hGn]; exact hTopL
  have hDepL' : depList.length = capOut_1 := hDepL
  have hEdgesL' : edgesFlat.length =
      capOut_1 * ((9 * (2 * d.k + 1) + 9) * (9 * (2 * d.k + 1) + 9)) := hEdgesL
  have hcE : capOut_1 * d.h.ell_aut = capOut_1 * (9 * (2 * d.k + 1) + 9) := by rw [hbs]
  sep_apply (refFront_memLo (hp := pTabs)
    (capRaw := (A.length + d.Wl.length) *
      ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1)))
    (nX := xToVF.length) (pOutPar := pOutPar_1) (G := G) hGm hhs)
  sep_apply (refFront_memHi (e0 := pOutPar_1 + 4 * capOut_1 + capOut_1 * (9 * (2 * d.k + 1) + 9))
    (e := hpEnd) (c := capOut_1) (nX := xToVF.length)
    (bb := (9 * (2 * d.k + 1) + 9) * (9 * (2 * d.k + 1) + 9))
    (t := pTabs + refTorsoPhaseWords d.M (2 * d.k + 1) xToVF.length
      ((A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1))))
    (r := refZetaTabWords d.k d.h + refFrontTorsoMax d.M d.k d.h d.s.n -
      refTorsoPhaseWords d.M (2 * d.k + 1) xToVF.length
        ((A.length + d.Wl.length) * ((d.h.cCl + d.h.ell_aut + 1) * (d.h.cCl + d.h.ell_aut + 1))))
    (a := pOutPar_1 + 4 * capOut_1 + capOut_1 * d.h.ell_aut)
    (S := pTabs + refFrontVWords d.M d.k d.h d.s.n -
      (pOutPar_1 + 4 * capOut_1 + capOut_1 * d.h.ell_aut))
    hDepL' hTopL' hEdgesL' hend1 hend3 (by wr_omega) (by unfold refFrontVWords; wr_omega))
  -- The facts of the post.
  have hKle' : K ≤ leanBudget (C (2 * d.k + 3)) C' G := by
    rw [show 2 * d.k + 3 = 2 * d.k + 1 + 2 by ring]; exact hKle
  have hOut : RefFrontOut ws C C' d pIsApp pTabs A isAppF tabsF lensF selIdxF lamIdxF inXF xToVF
      vToXF G K rootOut ms capOut_1 pOutPar_1 out profF :=
    { app_nodup := hAnd, app_mem := hAmem, app_len := hAlen, isApp_len := hisL, G_n := hGn,
      G_m := by rw [hMvE]; exact hGm
      G_simple := hGs, G_tw := htwT' G hGn hGs hGadjT, K_pos := hK1, K_le := hKle',
      ms_pos := hms1, ms_le := hmsle,
      capOut_le := hcapK, root_par := hroot
      tabs_le := by unfold refTorsoHs at hhs; wr_omega
      end_le := by unfold refFrontVWords; wr_omega
      shallow := hsh, prof_len := hprofL
      zeta := ⟨hv', hW', esOf, qsOf, hZ, hGadj G hGadjT,
        refFront_rowValid hv rfl hmarkL hsubX (pd := ⟨d.Wl.map d.nid, d.a.bagLen, d.a.bag, vToXF,
          d.h.cap, dynEllAut d.k + 1, out, capOut_1, 9 * (2 * d.k + 1) + 9, G.n, topList, depList,
          edgesFlat, G.adj⟩) rfl rfl rfl rfl rfl (hGadj G hGadjT) hrows⟩ }
  have hPC : refPrefPhaseCost (⟨d.Wl.map d.nid, d.a.bagLen, d.a.bag, vToXF, d.h.cap,
      dynEllAut d.k + 1, out, capOut_1, 9 * (2 * d.k + 1) + 9, G.n, topList, depList, edgesFlat,
      G.adj⟩ : RefPrefPhaseIn) = refFrontPrefCost d.k d.Wl.length := by
    unfold refPrefPhaseCost refFrontPrefCost
    rw [List.length_map]
  have hTCk := Nat.mul_le_mul_left Kt hTC
  have hPCk := Nat.mul_le_mul_left Kp hPC.le
  apply ref_se_hide_Hs; intro Hfin hHfin
  sep_step -- pXs
  apply ref_se_unhide_Hs hHfin; clear hHfin
  rw [hQpost.1]; clear hQpost
  sep_step -- return
  sep_exists pW, pMark, pOrder, pIsApp, pCfgZ, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX,
    pRes, pOutHdr, pCBag, pProf, A, isAppF, tabsF, lensF, selIdxF, lamIdxF, inXF, xToVF, vToXF, G,
    K, rootOut, ms, capOut_1, pOutPar_1, hpEnd, out, profF

/-- The cost of the front up to a constant: the closure phase, the torso phase and the prefix
phase. -/
noncomputable def refFrontCost (d : RefClosurePhaseIn) : ℕ :=
  refClosurePhaseCost d + refFrontTorsoCost d.M d.k d.Wl.length +
    refFrontPrefCost d.k d.Wl.length

/-- The cost form of `refRefineFront_meets`, for phases with the given constants `Kc`, `Kt` and
`Kp`. The constant is the same for every word size and program. -/
theorem refRefineFront_meetsO (Kc Kt Kp : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f closureP torsoP prefP : ℕ} {C : ℕ → ℕ} {C' : ℕ},
      prog.procs[f]? = some (refRefineFront closureP torsoP prefP) →
      Meets ws prog closureP ((refClosurePhaseSpec ws).withCost fun d _ =>
        Kc * refClosurePhaseCost d) →
      Meets ws prog torsoP ((refTorsoPhaseSpec ws C C').withCost fun d _ =>
        Kt * refTorsoPhaseCost d) →
      Meets ws prog prefP ((refPrefPhaseSpec ws).withCost fun d _ => Kp * refPrefPhaseCost d) →
      Meets ws prog f ((refRefineFrontSpec ws C C').withCost fun d _ => K * refFrontCost d) := by
  refine ⟨Kc + Kt + Kp + 200, fun hf hKc hKt hKp =>
    (refRefineFront_meets hf hKc hKt hKp).withCost_mono fun d _ => ?_⟩
  unfold refFrontCost
  have hc1 : 1 ≤ refFrontPrefCost d.k d.Wl.length := by unfold refFrontPrefCost; wr_omega
  wr_set a := refClosurePhaseCost d
  wr_set b := refFrontTorsoCost d.M d.k d.Wl.length
  wr_set c := refFrontPrefCost d.k d.Wl.length
  have ha : Kc * a ≤ Kc * (a + b + c) := Nat.mul_le_mul_left _ (by wr_omega)
  have hb : Kt * b ≤ Kt * (a + b + c) := Nat.mul_le_mul_left _ (by wr_omega)
  have hc : Kp * c ≤ Kp * (a + b + c) := Nat.mul_le_mul_left _ (by wr_omega)
  have hR : (Kc + Kt + Kp + 200) * (a + b + c) =
      Kc * (a + b + c) + Kt * (a + b + c) + Kp * (a + b + c) + 200 * (a + b + c) := by ring
  wr_omega

end RefFront

end MinorDecomp.Dyn
