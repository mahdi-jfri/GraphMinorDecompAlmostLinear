module

public import MinorDecomp.Dyn.WramRefineGraftInstall2
public import MinorDecomp.Dyn.WramPrefixEngine
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 4b Composite (`refGraftInstallAux`)

Composes all Phase 4b Word-RAM subroutines into `refGraftInstallAux`, computing the top-down BFS
order `topOrd[0..kNew)` of the installed prefix `T★`, reversing it into `pOrderOut[0..kNew)`,
updating depths (`dep`), heights (`height`), top pointers (`top`), and placing all `nEdges`
extracted edges into `edges` in `O(kNew * (B² + 1) + nEdges * (B + 1) + 1)` time. Its
postcondition matches the exact pure state verified by `refGraft_phase4b_spec`
(`WramRefineGraftBridge4bSpec.lean`).
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

/-- Bundled active geometry + auxiliary arrays `(par, left, right, bagLen, bag, edges, dep, height, top)`. -/
irreducible_def RefGraftAuxActiveAssn
    (pPar pLeft pRight pBagLen pBag pEdges pDep pHeight pTop : ℕ)
    (g : TdGeomArrays) (dep height top : List ℕ) : Assn :=
  Assn.list pPar g.parList * Assn.list pLeft g.leftList * Assn.list pRight g.rightList *
  Assn.list pBagLen g.blList * Assn.list pBag g.bagFlat * Assn.list pEdges g.edgesFlat *
  Assn.list pDep dep * Assn.list pHeight height * Assn.list pTop top

/-- Runs the full Phase 4b auxiliary-data update on the installed prefix `T★` starting at `rootG`:
BFS order, reverse into `pOrderOut[0..kNew)`, depths, heights, `top`, and edge placement.
Returns `kNew`. -/
wram_def refGraftInstallAux
    (bfsOrdP revP compDepP updHgtP updTopP placeEdgP : ℕ)
    (rootG, cap, B, nEdges,
     pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pHeight, pTop,
     pInBlk, pEdgeU, pEdgeV, pTopOrd, pOrderOut) {
  kNew := bfsOrdP(rootG, cap, pLeft, pRight, pInBlk, pTopOrd)
  _u := revP(kNew, pTopOrd, pOrderOut)
  _u := compDepP(pTopOrd, kNew, pPar, pDep, cap)
  _u := updHgtP(kNew, cap, pOrderOut, pLeft, pRight, pHeight)
  _u := updTopP(pPar, pBagLen, pBag, pTop, pOrderOut, kNew, cap, B)
  _u := placeEdgP(nEdges, B, pEdgeU, pEdgeV, pTop, pDep, pBagLen, pBag, pEdges)
  return kNew
}

structure RefGraftInstallAuxIn where
  kNew : ℕ
  rootG : ℕ
  cap : ℕ
  n : ℕ
  B : ℕ
  nEdges : ℕ
  g : TdGeomArrays
  dep0 : List ℕ
  height0 : List ℕ
  top0 : List ℕ
  inBlk : List ℕ
  edgeU : List ℕ
  edgeV : List ℕ
  topOrd0 : List ℕ
  ordOut0 : List ℕ
  bagOf : ℕ → Finset ℕ
  edgeOf0 : ℕ → Finset (Sym2 ℕ)

irreducible_def RefGraftInstallAuxValid (ws : ℕ) (d : RefGraftInstallAuxIn) : Prop :=
  let topOrd := (refGraftBfsOrdModel d.cap d.g.leftList d.g.rightList d.inBlk d.kNew
    (1, d.topOrd0.set 0 d.rootG)).2
  let ordOut := (topOrd.take d.kNew).reverse ++ d.ordOut0.drop d.kNew
  let ord := ordOut.take d.kNew
  let dep1 := computeDepthsModel d.cap topOrd d.g.parList d.dep0 d.kNew
  let top1 := updateTopListModel d.cap ord d.g.parList d.bagOf d.top0 d.kNew
  d.topOrd0.length = d.kNew ∧
  d.kNew ≤ d.ordOut0.length ∧
  d.g.parList.length = d.cap ∧
  d.g.leftList.length = d.cap ∧
  d.g.rightList.length = d.cap ∧
  d.g.blList.length = d.cap ∧
  d.g.bagFlat.length = d.cap * d.B ∧
  d.g.edgesFlat.length = d.cap * (d.B * d.B) ∧
  d.dep0.length = d.cap ∧
  d.height0.length = d.cap ∧
  d.top0.length = d.n ∧
  d.inBlk.length = d.cap ∧
  RefGraftBfsOrderValid ⟨d.kNew, d.rootG, d.cap, d.g.leftList, d.g.rightList, d.inBlk, d.topOrd0⟩ ∧
  (∀ i (hi : i < topOrd.length), topOrd[i]'hi < d.cap ∧ d.g.parList.getD (topOrd[i]'hi) d.cap ≤ d.cap) ∧
  (∀ i (hi : i < topOrd.length),
    let dcur := computeDepthsModel d.cap topOrd d.g.parList d.dep0 i
    let p := d.g.parList.getD (topOrd[i]'hi) d.cap
    p < d.cap → dcur.getD p 0 + 1 < 2 ^ ws) ∧
  (∀ i < d.kNew, ordOut.getD i 0 < d.cap) ∧
  (∀ i < d.kNew,
    (refGraftUpdateHeightsModel d.cap ordOut d.g.leftList d.g.rightList (i + 1) d.height0).getD
      (ordOut.getD i 0) 0 < 2 ^ ws) ∧
  (∀ i (hi : i < ord.length),
    let x := ord[i]'hi
    let p := d.g.parList.getD x d.cap
    x < d.cap ∧ p ≤ d.cap ∧
    d.g.blList.getD x 0 = (d.bagOf x).card ∧ (d.bagOf x).card ≤ d.B ∧
    flatRow d.g.bagFlat d.B x = encodeBagRow d.B (d.bagOf x) ∧
    (∀ u ∈ d.bagOf x, u < d.n) ∧
    (p < d.cap →
      p ≠ x ∧
      d.g.blList.getD p 0 = (d.bagOf p).card ∧ (d.bagOf p).card ≤ d.B ∧
      flatRow d.g.bagFlat d.B p = encodeBagRow d.B (d.bagOf p))) ∧
  RefGraftPlaceEdgesValid ⟨d.nEdges, d.cap, d.n, d.B, d.edgeU, d.edgeV,
    top1, dep1, d.g.blList, d.g.bagFlat, d.g.edgesFlat, d.bagOf, d.edgeOf0⟩ ∧
  d.cap * (d.B * d.B) + d.cap * d.B + d.cap + d.n + d.B + d.ordOut0.length + d.kNew + d.nEdges + 64 < 2 ^ ws

def refGraftInstallAuxSpec (ws : ℕ) : Spec RefGraftInstallAuxIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pDep : ℕ) (pHeight : ℕ) (pTop : ℕ)
      (pInBlk : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ) (pTopOrd : ℕ) (pOrderOut : ℕ),
      ⌜args = [d.rootG, d.cap, d.B, d.nEdges,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pHeight, pTop,
          pInBlk, pEdgeU, pEdgeV, pTopOrd, pOrderOut] ∧
        RefGraftInstallAuxValid ws d⌝ *
      RefGraftAuxActiveAssn pPar pLeft pRight pBagLen pBag pEdges pDep pHeight pTop
        d.g d.dep0 d.height0 d.top0 *
      Assn.list pInBlk d.inBlk * Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV *
      Assn.list pTopOrd d.topOrd0 * Assn.list pOrderOut d.ordOut0
  post := fun d args o =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pDep : ℕ) (pHeight : ℕ) (pTop : ℕ)
      (pInBlk : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ) (pTopOrd : ℕ) (pOrderOut : ℕ),
      let topOrd := (refGraftBfsOrdModel d.cap d.g.leftList d.g.rightList d.inBlk d.kNew
        (1, d.topOrd0.set 0 d.rootG)).2
      let ordOut := (topOrd.take d.kNew).reverse ++ d.ordOut0.drop d.kNew
      let ord := ordOut.take d.kNew
      let dep1 := computeDepthsModel d.cap topOrd d.g.parList d.dep0 d.kNew
      let height1 := refGraftUpdateHeightsModel d.cap ordOut d.g.leftList d.g.rightList d.kNew d.height0
      let top1 := updateTopListModel d.cap ord d.g.parList d.bagOf d.top0 d.kNew
      let edges1 := refGraftPlaceEdgesFlat d.B top1 dep1 d.edgeU d.edgeV d.bagOf d.edgeOf0 d.g.edgesFlat d.nEdges
      let g' : TdGeomArrays := ⟨d.g.parList, d.g.leftList, d.g.rightList, d.g.blList, d.g.bagFlat, edges1⟩
      ⌜args = [d.rootG, d.cap, d.B, d.nEdges,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pHeight, pTop,
          pInBlk, pEdgeU, pEdgeV, pTopOrd, pOrderOut] ∧
        o = d.kNew⌝ *
      RefGraftAuxActiveAssn pPar pLeft pRight pBagLen pBag pEdges pDep pHeight pTop
        g' dep1 height1 top1 *
      Assn.list pInBlk d.inBlk * Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV *
      Assn.list pTopOrd topOrd * Assn.list pOrderOut ordOut

set_option maxHeartbeats 1200000 in
theorem refGraftInstallAux_meets {ws : ℕ} {prog : Program}
    {f bfsOrdP revP compDepP updHgtP updTopP placeEdgP Ktop Kplace : ℕ}
    (hp : prog.procs[f]? = some
      (refGraftInstallAux bfsOrdP revP compDepP updHgtP updTopP placeEdgP))
    (hbfs : Meets ws prog bfsOrdP ((refGraftBfsOrderSpec ws).withCost fun d _ => 135 * d.kNew + 40))
    (hrev : Meets ws prog revP ((refGraftReverseArrSpec ws).withCost fun (k, _, _) _ => 50 * k + 30))
    (hdep : Meets ws prog compDepP ((tdComputeDepthsSpec ws).withCost fun (_, order, _, _) _ => 80 * order.length + 30))
    (hhgt : Meets ws prog updHgtP ((refGraftUpdateHeightsSpec ws).withCost fun d _ => 115 * d.kNew + 30))
    (htop : Meets ws prog updTopP ((tdUpdateTopListSpec ws).withCost fun d _ =>
      Ktop * (d.nodes.length * (d.B * d.B + 1) + 1)))
    (hplace : Meets ws prog placeEdgP ((refGraftPlaceEdgesSpec ws).withCost fun d _ =>
      Kplace * (d.nEdges * (d.B + 1) + 1))) :
    Meets ws prog f ((refGraftInstallAuxSpec ws).withCost fun d _ =>
      (Ktop + 420) * (d.kNew * (d.B * d.B + 1) + 1) + Kplace * (d.nEdges * (d.B + 1) + 1) + 250) := by
  sep_enter d with hvalid
  rw [RefGraftInstallAuxValid_def] at hvalid
  rcases hvalid with ⟨htop0L, hord0L, hparL, hleftL, hrightL, hblL, hbagL, hedgL,
    hdep0L, hh0L, ht0L, hinBlkL, hbfsV, hdepDom, hdepWs, hordLt, hhWs, htopDom, hplaceV, hws⟩
  sep_words
  obtain ⟨topOrd, htopOrd_def⟩ : ∃ v, v = (refGraftBfsOrdModel d.cap d.g.leftList d.g.rightList d.inBlk d.kNew
    (1, d.topOrd0.set 0 d.rootG)).2 := ⟨_, rfl⟩
  obtain ⟨ordOut, hordOut_def⟩ : ∃ v, v = (topOrd.take d.kNew).reverse ++ d.ordOut0.drop d.kNew := ⟨_, rfl⟩
  obtain ⟨ord, hord_def⟩ : ∃ v, v = ordOut.take d.kNew := ⟨_, rfl⟩
  obtain ⟨dep1, hdep1_def⟩ : ∃ v, v = computeDepthsModel d.cap topOrd d.g.parList d.dep0 d.kNew := ⟨_, rfl⟩
  obtain ⟨height1, hheight1_def⟩ : ∃ v, v = refGraftUpdateHeightsModel d.cap ordOut d.g.leftList d.g.rightList d.kNew d.height0 := ⟨_, rfl⟩
  obtain ⟨top1, htop1_def⟩ : ∃ v, v = updateTopListModel d.cap ord d.g.parList d.bagOf d.top0 d.kNew := ⟨_, rfl⟩
  obtain ⟨edges1, hedges1_def⟩ : ∃ v, v = refGraftPlaceEdgesFlat d.B top1 dep1 d.edgeU d.edgeV d.bagOf d.edgeOf0 d.g.edgesFlat d.nEdges := ⟨_, rfl⟩
  rw [← htopOrd_def] at hdepDom hdepWs
  rw [← htopOrd_def, ← hordOut_def] at hordLt hhWs
  rw [← htopOrd_def, ← hordOut_def, ← hord_def] at htopDom
  rw [← htopOrd_def, ← hordOut_def, ← hord_def, ← hdep1_def, ← htop1_def] at hplaceV
  have htopOrdL : topOrd.length = d.kNew := by
    rw [htopOrd_def, refGraftBfsOrdModel_length, List.length_set, htop0L]
  have hordOutL : ordOut.length = d.ordOut0.length := by
    rw [hordOut_def, List.length_append, List.length_reverse, List.length_take, htopOrdL,
      Nat.min_self, List.length_drop]; wr_omega
  have hordL : ord.length = d.kNew := by
    rw [hord_def, List.length_take, hordOutL, Nat.min_eq_left hord0L]
  sep_apply (show RefGraftAuxActiveAssn pPar pLeft pRight pBagLen pBag pEdges pDep pHeight pTop
      d.g d.dep0 d.height0 d.top0 =
      Assn.list pPar d.g.parList * Assn.list pLeft d.g.leftList * Assn.list pRight d.g.rightList *
      Assn.list pBagLen d.g.blList * Assn.list pBag d.g.bagFlat * Assn.list pEdges d.g.edgesFlat *
      Assn.list pDep d.dep0 * Assn.list pHeight d.height0 * Assn.list pTop d.top0 from by
    rw [RefGraftAuxActiveAssn_def])
  sep_words
  -- Call 1: `bfsOrdP`
  sep_step from ((⟨d.kNew, d.rootG, d.cap, d.g.leftList, d.g.rightList, d.inBlk, d.topOrd0⟩ :
    RefGraftBfsOrderIn))
  rw [← htopOrd_def]
  -- Call 2: `revP`
  sep_step from ((d.kNew, topOrd, d.ordOut0))
  rw [← hordOut_def]
  -- Call 3: `compDepP`
  have hws_dep : d.cap + topOrd.length + 32 < 2 ^ ws := by rw [htopOrdL]; wr_omega
  sep_step from ((d.cap, topOrd, d.g.parList, d.dep0))
  rw [htopOrdL, ← hdep1_def]
  -- Call 4: `updHgtP`
  have hws_hgt : d.cap + ordOut.length + 32 < 2 ^ ws := by rw [hordOutL]; wr_omega
  sep_step from ((⟨d.kNew, d.cap, ordOut, d.g.leftList, d.g.rightList, d.height0⟩ :
    RefGraftUpdateHeightsIn))
  rw [← hheight1_def]
  -- Call 5: `updTopP` (split `ordOut` at `kNew`, then rejoin)
  sep_apply (refGraft_assn_split_take (p := pOrderOut) (xs := ordOut) (k := d.kNew) (by wr_omega))
  rw [← hord_def]
  have hws_top : d.cap * d.B + d.n + d.B + ord.length + 32 < 2 ^ ws := by rw [hordL]; wr_omega
  sep_step from ((⟨d.cap, d.n, d.B, ord, d.g.parList, d.g.blList, d.g.bagFlat, d.top0, d.bagOf⟩ :
    TdUpdateTopListIn))
  rw [hordL, ← htop1_def, hord_def]
  sep_apply (refGraft_assn_split_take (p := pOrderOut) (xs := ordOut) (k := d.kNew) (by wr_omega)).symm
  -- Call 6: `placeEdgP`
  sep_step from ((⟨d.nEdges, d.cap, d.n, d.B, d.edgeU, d.edgeV,
    top1, dep1, d.g.blList, d.g.bagFlat, d.g.edgesFlat, d.bagOf, d.edgeOf0⟩ : RefGraftPlaceEdgesIn))
  rw [← hedges1_def]
  -- Repack active bundle and return `kNew`
  sep_apply (show Assn.list pPar d.g.parList * Assn.list pLeft d.g.leftList * Assn.list pRight d.g.rightList *
      Assn.list pBagLen d.g.blList * Assn.list pBag d.g.bagFlat * Assn.list pEdges edges1 *
      Assn.list pDep dep1 * Assn.list pHeight height1 * Assn.list pTop top1 =
      RefGraftAuxActiveAssn pPar pLeft pRight pBagLen pBag pEdges pDep pHeight pTop
        ⟨d.g.parList, d.g.leftList, d.g.rightList, d.g.blList, d.g.bagFlat, edges1⟩ dep1 height1 top1 from by
    rw [RefGraftAuxActiveAssn_def])
  sep_step -- return kNew

end

end MinorDecomp.Dyn
