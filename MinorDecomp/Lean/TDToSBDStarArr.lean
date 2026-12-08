module

public import MinorDecomp.Lean.TDToSBDStar
public import MinorDecomp.Lean.TDToSBDAff
import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# The tree arrays of the star

The builder of Main Lemma 4.2 starts from a star: a center node `0` and a leaf node `e + 1` for
each hyperedge `e < N`, joined by tree edge `e + 1`, whose half-edges are `2 (e + 1)` (at the
center) and `2 (e + 1) + 1` (at the leaf). The program `tdsStarArr` writes the node, tree-edge
and half-edge arrays of this star, and the identity maps `eToH` and `vGlob`, in `O(N)` steps.
The adhesions and the arena are written by `tdsStarHG` (in `TDToSBDStarHG.lean`).

* `starArr S N n` is the store `S` after these writes.
* The center lists its half-edges as `2, 4, ..., 2 N` in the doubly linked list of `hNext`
  and `hPrev`, and each leaf lists its one half-edge.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The store `S` after the writes of `tdsStarArr`. -/
@[expose] def starArr (S : SBDState) (N n : ℕ) : SBDState :=
  { S with
    nActive := affList S.nActive 1 0 0 1 (N + 1)
    nIsLeaf := affList S.nIsLeaf 1 1 0 1 N
    nLeafEdge := affList S.nLeafEdge 1 1 1 0 N
    nDeg := (affList S.nDeg 1 1 0 1 N).set 0 N
    nParEdge := affList S.nParEdge 1 1 1 1 N
    nEdgeHead := (affList S.nEdgeHead 1 1 2 3 N).set 0 2
    teActive := affList S.teActive 1 1 0 1 N
    hNode := affList S.hNode 2 3 1 1 N
    hOpp := affList (affList S.hOpp 2 2 2 3 N) 2 3 2 2 N
    hEdge := affList (affList S.hEdge 2 2 1 1 N) 2 3 1 1 N
    hPrev := affList S.hPrev 2 4 2 2 (N - 1)
    hNext := affList S.hNext 2 2 2 4 (N - 1)
    hTorsoE := affList S.hTorsoE 2 2 1 0 N
    eToH := affList S.eToH 1 0 2 2 N
    vGlob := affList S.vGlob 1 0 1 0 n }

/-! ## The node arrays -/

wram_def tdsStarNodes (affP : ℕ) (aP, lP, leP, dP, pP, hP, nn) {
  z := affP(aP, nn + 1, 1, 0, 0, 1)
  z := affP(lP, nn, 1, 1, 0, 1)
  z := affP(leP, nn, 1, 1, 1, 0)
  z := affP(dP, nn, 1, 1, 0, 1)
  mem[dP] := nn
  z := affP(pP, nn, 1, 1, 1, 1)
  z := affP(hP, nn, 1, 1, 2, 3)
  mem[hP] := 2
  return 0
}

/-- `tdsStarNodes` writes the node arrays of the star. -/
@[expose] def tdsStarNodesSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (xa, xl, xle, xd, xp, xh, N) args => ⨆ (aP : ℕ) (lP : ℕ) (leP : ℕ) (dP : ℕ)
      (pP : ℕ) (hP : ℕ),
    ⌜args = [aP, lP, leP, dP, pP, hP, N] ∧ 1 ≤ N ∧ N < xa.length ∧ N < xl.length ∧
      N < xle.length ∧ N < xd.length ∧ N < xp.length ∧ N < xh.length ∧
      aP + xa.length < 2 ^ w ∧ lP + xl.length < 2 ^ w ∧ leP + xle.length < 2 ^ w ∧
      dP + xd.length < 2 ^ w ∧ pP + xp.length < 2 ^ w ∧ hP + xh.length < 2 ^ w ∧
      2 * N + 5 < 2 ^ w⌝ *
    Assn.list aP xa * Assn.list lP xl * Assn.list leP xle * Assn.list dP xd * Assn.list pP xp *
    Assn.list hP xh
  post := fun (xa, xl, xle, xd, xp, xh, N) args r => ⨆ (aP : ℕ) (lP : ℕ) (leP : ℕ) (dP : ℕ)
      (pP : ℕ) (hP : ℕ),
    ⌜args = [aP, lP, leP, dP, pP, hP, N] ∧ r = 0⌝ *
    Assn.list aP (affList xa 1 0 0 1 (N + 1)) * Assn.list lP (affList xl 1 1 0 1 N) *
    Assn.list leP (affList xle 1 1 1 0 N) * Assn.list dP ((affList xd 1 1 0 1 N).set 0 N) *
    Assn.list pP (affList xp 1 1 1 1 N) * Assn.list hP ((affList xh 1 1 2 3 N).set 0 2)

theorem tdsStarNodes_meets {w : ℕ} {p : Program} {f affP : ℕ}
    (hp : p.procs[f]? = some (tdsStarNodes affP))
    (haff : Meets w p affP ((affWriteSpec w).withCost fun x _ => 25 * x.2.1 + 12)) :
    Meets w p f ((tdsStarNodesSpec w).withCost fun x _ => 160 * x.2.2.2.2.2.2 + 150) := by
  sep_enter ⟨xa, xl, xle, xd, xp, xh, N⟩ with hN1 l1 l2 l3 l4 l5 l6 a1 a2 a3 a4 a5 a6 hw
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (xa, N + 1, 1, 0, 0, 1)
  sep_step from (xl, N, 1, 1, 0, 1)
  sep_step from (xle, N, 1, 1, 1, 0)
  sep_step from (xd, N, 1, 1, 0, 1)
  have hd0 : 0 < (affList xd 1 1 0 1 N).length := by rw [length_affList]; wr_omega
  sep_step
  sep_step from (xp, N, 1, 1, 1, 1)
  sep_step from (xh, N, 1, 1, 2, 3)
  have he0 : 0 < (affList xh 1 1 2 3 N).length := by rw [length_affList]; wr_omega
  sep_run

/-! ## The tree-edge and half-edge arrays -/

wram_def tdsStarHalves (affP : ℕ) (taP, nP, oP, eP, prP, nxP, tP, nn) {
  m1 := nn - 1
  z := affP(taP, nn, 1, 1, 0, 1)
  z := affP(nP, nn, 2, 3, 1, 1)
  z := affP(oP, nn, 2, 2, 2, 3)
  z := affP(oP, nn, 2, 3, 2, 2)
  z := affP(eP, nn, 2, 2, 1, 1)
  z := affP(eP, nn, 2, 3, 1, 1)
  z := affP(prP, m1, 2, 4, 2, 2)
  z := affP(nxP, m1, 2, 2, 2, 4)
  z := affP(tP, nn, 2, 2, 1, 0)
  return 0
}

/-- `tdsStarHalves` writes the tree-edge and half-edge arrays of the star. -/
@[expose] def tdsStarHalvesSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (xa, xn, xo, xe, xpr, xnx, xt, cap, N) args => ⨆ (taP : ℕ) (nP : ℕ) (oP : ℕ)
      (eP : ℕ) (prP : ℕ) (nxP : ℕ) (tP : ℕ),
    ⌜args = [taP, nP, oP, eP, prP, nxP, tP, N] ∧ 1 ≤ N ∧ N + 2 ≤ cap ∧ xa.length = cap ∧
      xn.length = 2 * cap ∧ xo.length = 2 * cap ∧ xe.length = 2 * cap ∧ xpr.length = 2 * cap ∧
      xnx.length = 2 * cap ∧ xt.length = 2 * cap ∧
      taP + cap < 2 ^ w ∧ nP + 2 * cap < 2 ^ w ∧ oP + 2 * cap < 2 ^ w ∧ eP + 2 * cap < 2 ^ w ∧
      prP + 2 * cap < 2 ^ w ∧ nxP + 2 * cap < 2 ^ w ∧ tP + 2 * cap < 2 ^ w ∧
      2 * N + 5 < 2 ^ w⌝ *
    Assn.list taP xa * Assn.list nP xn * Assn.list oP xo * Assn.list eP xe * Assn.list prP xpr *
    Assn.list nxP xnx * Assn.list tP xt
  post := fun (xa, xn, xo, xe, xpr, xnx, xt, _cap, N) args r => ⨆ (taP : ℕ) (nP : ℕ) (oP : ℕ)
      (eP : ℕ) (prP : ℕ) (nxP : ℕ) (tP : ℕ),
    ⌜args = [taP, nP, oP, eP, prP, nxP, tP, N] ∧ r = 0⌝ *
    Assn.list taP (affList xa 1 1 0 1 N) * Assn.list nP (affList xn 2 3 1 1 N) *
    Assn.list oP (affList (affList xo 2 2 2 3 N) 2 3 2 2 N) *
    Assn.list eP (affList (affList xe 2 2 1 1 N) 2 3 1 1 N) *
    Assn.list prP (affList xpr 2 4 2 2 (N - 1)) * Assn.list nxP (affList xnx 2 2 2 4 (N - 1)) *
    Assn.list tP (affList xt 2 2 1 0 N)

theorem tdsStarHalves_meets {w : ℕ} {p : Program} {f affP : ℕ}
    (hp : p.procs[f]? = some (tdsStarHalves affP))
    (haff : Meets w p affP ((affWriteSpec w).withCost fun x _ => 25 * x.2.1 + 12)) :
    Meets w p f ((tdsStarHalvesSpec w).withCost fun x _ => 240 * x.2.2.2.2.2.2.2.2 + 200) := by
  sep_enter ⟨xa, xn, xo, xe, xpr, xnx, xt, cap, N⟩
    with hN1 hcap l1 l2 l3 l4 l5 l6 l7 a1 a2 a3 a4 a5 a6 a7 hw
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step
  sep_step from (xa, N, 1, 1, 0, 1)
  sep_step from (xn, N, 2, 3, 1, 1)
  sep_step from (xo, N, 2, 2, 2, 3)
  have l3' : (affList xo 2 2 2 3 N).length = 2 * cap := by rw [length_affList, l3]
  sep_step from (affList xo 2 2 2 3 N, N, 2, 3, 2, 2)
  sep_step from (xe, N, 2, 2, 1, 1)
  have l4' : (affList xe 2 2 1 1 N).length = 2 * cap := by rw [length_affList, l4]
  sep_step from (affList xe 2 2 1 1 N, N, 2, 3, 1, 1)
  sep_step from (xpr, N - 1, 2, 4, 2, 2)
  sep_step from (xnx, N - 1, 2, 2, 2, 4)
  sep_step from (xt, N, 2, 2, 1, 0)
  sep_run

/-! ## The whole star -/

wram_def tdsStarArr (affP nodesP halvesP : ℕ) (descP, nn, n) {
  nActiveP := mem[descP + 2]
  nIsLeafP := mem[descP + 3]
  nLeafEdgeP := mem[descP + 4]
  nDegP := mem[descP + 5]
  nParEdgeP := mem[descP + 7]
  nEdgeHeadP := mem[descP + 8]
  teActiveP := mem[descP + 9]
  hNodeP := mem[descP + 12]
  hOppP := mem[descP + 13]
  hEdgeP := mem[descP + 14]
  hPrevP := mem[descP + 15]
  hNextP := mem[descP + 16]
  hTorsoEP := mem[descP + 17]
  vGlobP := mem[descP + 20]
  eToHP := mem[descP + 21]
  z := nodesP(nActiveP, nIsLeafP, nLeafEdgeP, nDegP, nParEdgeP, nEdgeHeadP, nn)
  z := halvesP(teActiveP, hNodeP, hOppP, hEdgeP, hPrevP, hNextP, hTorsoEP, nn)
  z := affP(eToHP, nn, 1, 0, 2, 2)
  z := affP(vGlobP, n, 1, 0, 1, 0)
  return 0
}

/-- `tdsStarArr` writes the tree arrays of the star with `N` leaves, and the identity on the
first `n` local vertices. -/
@[expose] def tdsStarArrSpec (w : ℕ) : Spec (SBDLayout × SBDState × ℕ × ℕ) where
  pre := fun (L, S, N, n) args =>
    ⌜args = [L.descP, N, n] ∧ S.StructValid ∧ L.AddrsOk S w ∧ 1 ≤ N ∧
      N + 1 ≤ S.capN ∧ N + 2 ≤ S.capTE ∧ N ≤ S.hg.capE ∧ n ≤ S.hg.capV ∧ 2 * N + 5 < 2 ^ w⌝ *
    sbdAssn L S
  post := fun (L, S, N, n) args r =>
    ⌜args = [L.descP, N, n] ∧ r = 0⌝ * sbdAssn L (starArr S N n)

theorem tdsStarArr_meets {w : ℕ} {p : Program} {f affP nodesP halvesP : ℕ}
    (hp : p.procs[f]? = some (tdsStarArr affP nodesP halvesP))
    (haff : Meets w p affP ((affWriteSpec w).withCost fun x _ => 25 * x.2.1 + 12))
    (hnodes : Meets w p nodesP ((tdsStarNodesSpec w).withCost fun x _ =>
      160 * x.2.2.2.2.2.2 + 150))
    (hhalves : Meets w p halvesP ((tdsStarHalvesSpec w).withCost fun x _ =>
      240 * x.2.2.2.2.2.2.2.2 + 200)) :
    Meets w p f ((tdsStarArrSpec w).withCost fun x _ => 500 * x.2.2.1 + 25 * x.2.2.2 + 600) := by
  sep_enter ⟨L, S, N, n⟩ with hSV hA hN1 hcN hcTE hcE hcV hw
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  have hD23 := hA.descP
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  clear hD23
  sep_apply (sbdNodeAssn_unfold L S)
  have l1 := hSV.len_nActive; have l2 := hSV.len_nIsLeaf; have l3 := hSV.len_nLeafEdge
  have l4 := hSV.len_nDeg; have l5 := hSV.len_nParEdge; have l6 := hSV.len_nEdgeHead
  have a1 := hA.nActiveP; have a2 := hA.nIsLeafP; have a3 := hA.nLeafEdgeP; have a4 := hA.nDegP
  have a5 := hA.nParEdgeP; have a6 := hA.nEdgeHeadP
  sep_step from (S.nActive, S.nIsLeaf, S.nLeafEdge, S.nDeg, S.nParEdge, S.nEdgeHead, N)
  clear l1 l2 l3 l4 l5 l6 a1 a2 a3 a4 a5 a6
  sep_apply (sbdNodeAssn_unfold L (starArr S N n)).symm
  sep_apply (sbdEdgeAssn_unfold L S)
  have l7 := hSV.len_teActive; have l8 := hSV.len_hNode; have l9 := hSV.len_hOpp
  have l10 := hSV.len_hEdge; have l11 := hSV.len_hPrev; have l12 := hSV.len_hNext
  have l13 := hSV.len_hTorsoE
  have a7 := hA.teActiveP; have a8 := hA.hNodeP; have a9 := hA.hOppP; have a10 := hA.hEdgeP
  have a11 := hA.hPrevP; have a12 := hA.hNextP; have a13 := hA.hTorsoEP
  sep_step from (S.teActive, S.hNode, S.hOpp, S.hEdge, S.hPrev, S.hNext, S.hTorsoE, S.capTE, N)
  clear l7 l8 l9 l10 l11 l12 l13 a7 a8 a9 a10 a11 a12 a13
  sep_apply (sbdEdgeAssn_unfold L (starArr S N n)).symm
  sep_apply (sbdArenaAssn_unfold L S)
  have l14 := hSV.len_eToH; have l15 := hSV.len_vGlob
  have a14 := hA.eToHP; have a15 := hA.vGlobP
  sep_step from (S.eToH, N, 1, 0, 2, 2)
  sep_step from (S.vGlob, n, 1, 0, 1, 0)
  clear l14 l15 a14 a15
  sep_apply (sbdArenaAssn_unfold L (starArr S N n)).symm
  sep_apply (show sbdAdhAssn L S = sbdAdhAssn L (starArr S N n) from rfl)
  sep_apply (show Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] =
    Assn.list L.hdrP [(starArr S N n).nodeNext, (starArr S N n).teNext, (starArr S N n).adhNext,
      (starArr S N n).vNext, (starArr S N n).root] from rfl)
  sep_apply (sbdAssn_unfold L (starArr S N n)).symm
  sep_step

end MinorDecomp
