module

public import MinorDecomp.Lean.DownMultChain
public import MinorDecomp.Lean.SBDSplit
import MinorDecomp.Wram.FastArithHook

/-!
# One pair split of Lemma 9.4 as a program

The fix of Lemma 9.4 (`lem:algdownwlsemiconmult`) splits a node `t` again and again by two of its
hyperedges `g, e` below its parent. `muPair` writes `[g, e]` into a buffer, calls the single split
of Lemma 8.2 (`sbdSplit`), and returns the new hyperedge of `t`, which sits at the new half-edge
`2 · teNext` of `t`. It costs `O(|V(g)| + |V(e)|)`.

The scratch cells of `sbdSplit` are one assertion `MuScr.assn` of blocks with any contents, so
that the loops that call `muPair` carry them as one atom with no state. The room in the store is
stated against a start `S₀` with the room `DwCaps` of Lemma 9.9: the store `S` has used at most
`U` of it (`DwRes`), and the split uses at most `3K + 4` more, for `K` a bound on
`|V(g)| + |V(e)|`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The scratch areas of `sbdSplit`: the two cells of `C` at `cP`, three areas of `K` cells, one
of `2K` cells, and four pairs of cells. -/
structure MuScr where
  cP : ℕ
  vOutP : ℕ
  bdOutP : ℕ
  gBdOutP : ℕ
  tcP : ℕ
  moP : ℕ
  ohP : ℕ
  o2P : ℕ
  om2P : ℕ
  K : ℕ

/-- The scratch areas, with any contents. -/
def MuScr.assn (sc : MuScr) : Assn :=
  Assn.block sc.cP 2 * Assn.block sc.vOutP sc.K * Assn.block sc.bdOutP sc.K *
  Assn.block sc.gBdOutP sc.K * Assn.block sc.tcP (2 * sc.K) * Assn.block sc.moP 2 *
  Assn.block sc.ohP 2 * Assn.block sc.o2P 2 * Assn.block sc.om2P 2

/-- The scratch areas are below `2 ^ w`. -/
def MuScr.Ok (w : ℕ) (sc : MuScr) : Prop :=
  sc.cP + 2 < 2 ^ w ∧ sc.vOutP + sc.K < 2 ^ w ∧ sc.bdOutP + sc.K < 2 ^ w ∧
    sc.gBdOutP + sc.K < 2 ^ w ∧ sc.tcP + 2 * sc.K < 2 ^ w ∧ sc.moP + 2 < 2 ^ w ∧
    sc.ohP + 2 < 2 ^ w ∧ sc.o2P + 2 < 2 ^ w ∧ sc.om2P + 2 < 2 ^ w

lemma block_two_eq (a : ℕ) : Assn.block a 2 = ⨆ (x : ℕ) (y : ℕ), (a ↦ x) * (a + 1 ↦ y) := by
  rw [Assn.block_succ]
  congr 1; funext x
  rw [Assn.block_succ, Assn.mul_iSup]
  congr 1; funext y
  rw [Assn.block_zero, mul_one]

lemma cells_le_block_two (a x y : ℕ) : (a ↦ x) * (a + 1 ↦ y) ≤ Assn.block a 2 := by
  rw [block_two_eq]
  exact Assn.le_iSup_of x (Assn.le_iSup_of y le_rfl)

lemma block_eq_list (a n : ℕ) :
    Assn.block a n = ⨆ (l : List ℕ), ⌜l.length = n⌝ * Assn.list a l := rfl

/-- The scratch areas as lists and cells. -/
lemma MuScr.assn_eq (sc : MuScr) :
    sc.assn = Assn.block sc.cP 2 * Assn.block sc.vOutP sc.K * Assn.block sc.bdOutP sc.K *
      Assn.block sc.gBdOutP sc.K * Assn.block sc.tcP (2 * sc.K) * Assn.block sc.moP 2 *
      Assn.block sc.ohP 2 * Assn.block sc.o2P 2 * Assn.block sc.om2P 2 := rfl

/-- The input of `muPair`: the start `S₀` with the room `M` and the room `U` used so far, the
store `S`, the node `t`, the two hyperedges `g, e`, and the scratch areas. -/
structure MuPairIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S0 : SBDState
  M : ℕ
  U : ℕ
  S : SBDState
  t : ℕ
  g : ℕ
  e : ℕ
  sc : MuScr

/-- The program: write `[g, e]` at `cP`, split `t` by it (Lemma 8.2), and return the new
hyperedge of `t`. -/
wram_def muPair (splitP : ℕ)
    (sbdDescP, t, g, e, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  hdrP := mem[sbdDescP]
  hTorsoEP := mem[sbdDescP + 17]
  teNew := mem[hdrP + 1]
  mem[cP] := g
  mem[cP + 1] := e
  z := splitP(sbdDescP, t, cP, 2, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
  hh := 2 * teNew
  r := mem[hTorsoEP + hh]
  return r
}

namespace SBDState

/-- **One pair split.** For two different hyperedges `g, e` of the torso of an internal node `t`
of degree at least `4`, with `|V(g)| + |V(e)| ≤ K`, `muPair` splits `t` by `{g, e}` (Lemma 8.2)
and returns the new hyperedge of `t`. The store uses at most `3K + 4` more of each array. -/
def muPairSpec (w : ℕ) : Spec MuPairIn where
  pre := fun x args =>
    ⌜args = [x.L.descP, x.t, x.g, x.e, x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP, x.sc.tcP,
        x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      x.S.ValidAdh x.G ∧ x.t < x.S.capN ∧ x.S.nActive.getD x.t 0 = 1 ∧
      x.S.nIsLeaf.getD x.t 0 = 0 ∧ x.g ≠ x.e ∧ x.g ∈ x.S.torsoEdgeSet x.t ∧
      x.e ∈ x.S.torsoEdgeSet x.t ∧ 4 ≤ x.S.nDeg.getD x.t 0 ∧
      (x.S.hg.toHGraph.inc x.g).card + (x.S.hg.toHGraph.inc x.e).card ≤ x.sc.K ∧
      DwCaps w x.S0 x.M ∧ DwRes x.L w x.S0 x.U x.S ∧ x.S.capN = x.S0.capN ∧
      x.U + 3 * x.sc.K + 4 ≤ x.M ∧ x.S.nSize.getD x.t 0 ≤ x.M ∧ MuScr.Ok w x.sc⌝ *
    sbdAssn x.L x.S * x.sc.assn
  post := fun x args r => ⨆ (S' : SBDState) (mapOut : List ℕ),
    ⌜args = [x.L.descP, x.t, x.g, x.e, x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP, x.sc.tcP,
        x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      r = S'.hTorsoE.getD (2 * x.S.teNext) 0 ∧ IsSplitState x.S S' x.t [x.g, x.e] mapOut ∧
      S'.ValidAdh x.G ∧ DwRes x.L w x.S0 (x.U + 3 * x.sc.K + 4) S' ∧ S'.capN = x.S0.capN⌝ *
    sbdAssn x.L S' * x.sc.assn

/-- The capacities and word bounds of `sbdSplit` for the pair, from the room of the start. -/
private lemma pair_room {w M U K sumC : ℕ} {L : SBDLayout} {S0 S : SBDState} {t : ℕ}
    {G : HGraph ℕ ℕ} (hV : S.Valid G) (hcap : DwCaps w S0 M) (hR : DwRes L w S0 U S)
    (hcN : S.capN = S0.capN) (hU : U + 3 * K + 4 ≤ M) (hs : sumC ≤ K)
    (hsz : S.nSize.getD t 0 ≤ M) :
    S.nodeNext + 1 ≤ S.capN ∧ S.teNext + 1 ≤ S.capTE ∧ S.adhNext + sumC ≤ S.capA ∧
      S.vNext + 2 * sumC ≤ S.hg.capV ∧ S.hg.edgeNext + 2 + 2 ≤ S.hg.capE ∧
      S.hg.incNext + 3 * sumC ≤ S.hg.capI ∧ S.nodeNext + 1 < 2 ^ w ∧
      2 * (S.teNext + 1) < 2 ^ w ∧ S.adhNext + sumC < 2 ^ w ∧
      S.vNext + 2 * sumC + 1 < 2 ^ w ∧ 2 * sumC + 1 < 2 ^ w ∧ S.hg.numEdges + 4 < 2 ^ w ∧
      S.hg.totalInc + 3 * sumC < 2 ^ w ∧
      (∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + 2 + 3 < 2 ^ w) ∧
      S.nSize.getD t 0 + sumC + 2 < 2 ^ w ∧ 2 + 2 * sumC + 2 < 2 ^ w := by
  have r1 := hR.nodeNext; have r2 := hR.teNext; have r3 := hR.adhNext; have r4 := hR.vNext
  have r5 := hR.edgeNext; have r6 := hR.incNext; have r7 := hR.numEdges; have r8 := hR.totalInc
  have c1 := hcap.nCap; have c2 := hcap.teCap; have c3 := hcap.aCap; have c4 := hcap.vCap
  have c5 := hcap.eCap; have c6 := hcap.iCap; have c7 := hcap.wN; have c8 := hcap.wTE
  have c9 := hcap.wA; have c10 := hcap.wV; have c11 := hcap.wNum; have c12 := hcap.wTot
  have c13 := hcap.wI; have c14 := hcap.wM
  have e1 := hR.capTE; have e2 := hR.capA; have e3 := hR.capV; have e4 := hR.capE
  have e5 := hR.capI
  have hnN := hV.nodeNext_le; have htN := hV.teNext_le; have haN := hV.adhNext_le
  have hvN := hV.vNext_le
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, fun lv hlv => ?_, by wr_omega, by wr_omega⟩
  have := vDeg_le_capI' hV.hg_valid hlv
  wr_omega

/-- The room used by a pair split. -/
lemma DwRes.pair {L : SBDLayout} {w U K : ℕ} {S0 S S' : SBDState} {G : HGraph ℕ ℕ} {t g e : ℕ}
    {mapOut : List ℕ} (hR : DwRes L w S0 U S) (hV : S.Valid G)
    (hSp : IsSplitState S S' t [g, e] mapOut)
    (hK : ([g, e].map fun x => (S.hg.toHGraph.inc x).card).sum ≤ K)
    (h9 : S'.hg.capV = S.hg.capV) (h10 : S'.hg.capE = S.hg.capE) (h11 : S'.hg.capI = S.hg.capI)
    (h14 : S'.adhNext ≤ S.adhNext + ([g, e].map fun x => (S.hg.toHGraph.inc x).card).sum)
    (h15 : S'.vNext ≤ S.vNext + 2 * ([g, e].map fun x => (S.hg.toHGraph.inc x).card).sum)
    (h16 : S'.hg.edgeNext = S.hg.edgeNext + [g, e].length + 2)
    (h17 : S'.hg.incNext ≤ S.hg.incNext + 3 * ([g, e].map fun x => (S.hg.toHGraph.inc x).card).sum)
    (h18 : S'.hg.numEdges = S.hg.numEdges + 2)
    (h19 : S'.hg.totalInc = S.hg.totalInc + 2 * S.hg.toHGraph.lam [g, e].toFinset)
    (hA : L.AddrsOk S' w) : DwRes L w S0 (U + 3 * K + 4) S' := by
  have hCE : ∀ x ∈ [g, e], x ∈ S.hg.toHGraph.edges := by
    intro x hx
    let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
    exact hV.torsoEdge_mem tN (hV.two_le_degree' tN hSp.t_int) (hSp.C_sub x hx)
  have hlam := lam_le_sumC S.hg.toHGraph hCE
  have p1 := hSp.nodeNext_eq; have p2 := hSp.teNext_eq
  simp only [List.length_cons, List.length_nil] at h16
  exact ⟨hA, hSp.capTE_eq.trans hR.capTE, hSp.capA_eq.trans hR.capA, h9.trans hR.capV,
    h10.trans hR.capE, h11.trans hR.capI, by have := hR.nodeNext; wr_omega,
    by have := hR.teNext; wr_omega, by have := hR.adhNext; wr_omega, by have := hR.vNext; wr_omega,
    by have := hR.edgeNext; wr_omega, by have := hR.incNext; wr_omega,
    by have := hR.numEdges; wr_omega, by have := hR.totalInc; wr_omega, hSp.capN_eq.trans hR.capN⟩

set_option maxHeartbeats 1600000 in
theorem muPair_meets {w : ℕ} {p : Program} {f splitP : ℕ}
    (hp : p.procs[f]? = some (muPair splitP))
    (hsplit : Meets w p splitP ((sbdSplitSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.2.1.hg.toHGraph x.2.2.2.2.1 + 2200)) :
    Meets w p f ((muPairSpec w).withCost fun x _ => 1700 * x.sc.K + 7500) := by
  sep_enter ⟨G, L, S0, M, U, S, t, g, e, sc⟩ with hVA htc hta htl hge hgT heT hdeg hK hcap hR
    hcN hU hsz hsc
  obtain ⟨hcPw, hvOw, hbdw, hgbdw, htcw, hmow, hohw, ho2w, hom2w⟩ := hsc
  have hV := hVA.1
  have hAd := hR.addrs
  wr_set sumC := ([g, e].map fun x => (S.hg.toHGraph.inc x).card).sum with hsumC
  have hsumC' : sumC = (S.hg.toHGraph.inc g).card + (S.hg.toHGraph.inc e).card := by
    simp [hsumC]
  have hsK : sumC ≤ sc.K := by wr_omega
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16⟩ :=
    pair_room (t := t) hV hcap hR hcN hU hsK hsz
  have hwork : edgeSetWork S.hg.toHGraph [g, e] ≤ sc.K + 3 := by
    unfold edgeSetWork; simp; wr_omega
  have hD := hAd.descP; have hH := hAd.hdrP; have hTE := hAd.hTorsoEP
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_apply (MuScr.assn_eq sc)
  sep_apply (block_two_eq sc.cP)
  sep_step; sep_step
  have hcl : (sc.cP ↦ g) * (sc.cP + 1 ↦ e) = Assn.list sc.cP [g, e] := by
    simp only [Assn.list, mul_one]
  sep_apply hcl
  sep_apply (block_eq_list sc.vOutP sc.K)
  sep_apply (block_eq_list sc.bdOutP sc.K)
  sep_apply (block_eq_list sc.gBdOutP sc.K)
  sep_apply (block_eq_list sc.tcP (2 * sc.K))
  sep_apply (block_eq_list sc.moP 2)
  sep_apply (block_two_eq sc.ohP)
  sep_apply (block_two_eq sc.o2P)
  sep_apply (block_two_eq sc.om2P)
  have hgC : ∀ x ∈ [g, e], x ∈ S.torsoEdgeSet t := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hgT
    · exact heT
  have hnd : [g, e].Nodup := by simp [hge]
  sep_step from (G, L, S, t, [g, e], l, l_1, l_2, l_3, l_4)
  have hSp : IsSplitState S S' t [g, e] mapOut' := by assumption
  have hVA' : S'.ValidAdh G := by assumption
  have hR' : DwRes L w S0 (U + 3 * sc.K + 4) S' :=
    hR.pair hV hSp hsK ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  have hcN' : S'.capN = S0.capN := hSp.capN_eq.trans hcN
  have hlT : S'.hTorsoE.length = 2 * S'.capTE := hVA'.1.len_hTorsoE
  have hcTE : S'.capTE = S.capTE := hSp.capTE_eq
  have hi : 2 * S.teNext < S'.hTorsoE.length := by wr_omega
  have hTE' : L.hTorsoEP + S'.hTorsoE.length < 2 ^ w := by
    rw [hlT, hcTE]; exact hTE
  have hget : S'.hTorsoE[2 * S.teNext]'hi = S'.hTorsoE.getD (2 * S.teNext) 0 :=
    (List.getD_eq_getElem _ _ _).symm
  sep_step
  sep_apply (sbdAssn_unfold L S')
  sep_apply (sbdEdgeAssn_unfold L S')
  sep_step; rw [hget] at *
  sep_apply (sbdEdgeAssn_unfold L S').symm
  sep_apply (sbdAssn_unfold L S').symm
  sep_apply (Assn.list_le_block (a := sc.cP) (l := [g, e]) (n := 2) rfl)
  sep_apply (Assn.list_le_block (a := sc.vOutP) (l := vOut') (n := sc.K) (by wr_omega))
  sep_apply (Assn.list_le_block (a := sc.bdOutP) (l := bdOut') (n := sc.K) (by wr_omega))
  sep_apply (Assn.list_le_block (a := sc.gBdOutP) (l := gBdOut') (n := sc.K) (by wr_omega))
  sep_apply (Assn.list_le_block (a := sc.tcP) (l := touched') (n := 2 * sc.K) (by wr_omega))
  sep_apply (Assn.list_le_block (a := sc.moP) (l := mapOut') (n := 2) (by wr_omega))
  sep_apply (cells_le_block_two sc.ohP a0' a1')
  sep_apply (cells_le_block_two sc.o2P b0' b1')
  sep_apply (cells_le_block_two sc.om2P c0' c1')
  sep_apply (MuScr.assn_eq sc).symm
  sep_step
  sep_exists S', mapOut'

end SBDState

end MinorDecomp
