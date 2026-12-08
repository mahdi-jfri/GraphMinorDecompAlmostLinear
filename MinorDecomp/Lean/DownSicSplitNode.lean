module

public import MinorDecomp.Lean.DownSicPart
public import MinorDecomp.Lean.DownSicBag
public import MinorDecomp.Lean.DownWLSplitNode
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 9.2 at one node: split it by the parts

Let `y` be an internal node other than the root. Lemma 9.2 (`lem:algdownwlsemicon`) splits the
hyperedges of `torso(y)` other than the hyperedge `e_p` of the parent edge into the unions of
internal components with the same boundary (`scPart`), and then splits `y` by the parts of size
at least two with Lemma 8.3. The program `scSplitNode` does this in three calls, after it finds
`e_p` (`parArena`):

1. `dwCollect` writes the arena hyperedges of `y` below the parent into a buffer;
2. `scPart` reorders them into parts `D` and writes the ends of the parts;
3. if there are at least two parts, a `0` before the ends makes them offsets of a family, and
   `sbdSplitFamily` (Lemma 8.3) splits `y` by this family.

It takes the same arguments as `dwSplitNode`, so that the loop of Lemma 9.9 can call it. Its
cost is at most `dwSplitCost kk kk |A| (∑ |V(e)|)`, the cost of Case 3 of Lemma 9.9 for
adhesion size `kk`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

/-- Lemma 9.2 at the node `y`. -/
wram_def scSplitNode (collectP partP famP : ℕ)
    (sbdDescP, y, kk, aP, fP, tP, stP, outP, hP, sI, sQ, blkP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  hgDescP := mem[sbdDescP + 1]
  nParP := mem[sbdDescP + 7]
  nHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  hTorsoEP := mem[sbdDescP + 17]
  n := collectP(nParP, nHeadP, hEdgeP, hNextP, hTorsoEP, y, aP)
  te := mem[nParP + y]
  h0 := 2 * te
  z := mem[hNodeP + h0]
  hh := h0 + 1 - (z == y)
  ep := mem[hTorsoEP + hh]
  out1 := outP + 1
  h := partP(hgDescP, aP, n, ep, out1, blkP, sI)
  if 1 < h {
    mem[outP] := 0
    z := famP(sbdDescP, y, outP, aP, h, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P,
      om2P)
  } else {
  }
  return h
}

/-- `scSplitNode` makes no random choice. -/
theorem scSplitNode_noRand (collectP partP famP : ℕ) :
    (scSplitNode collectP partP famP).NoRand := by
  wram_no_rand

/-- The cost of `scPart` is at most that of Lemma 9.6, when the order of `e_p` is at most
`kk` and the hyperedges have at most `kk · n` vertices in all. -/
lemma scPartCost_le {b kk n s : ℕ} (hb : b ≤ kk) (hs : s ≤ kk * n) :
    scPartCost b n s + 10000 ≤ pwPartCost kk kk n := by
  unfold scPartCost pwPartCost pwTestCost pwWlBound
  have h2 : 1 ≤ 2 ^ kk := Nat.one_le_two_pow
  have h6 : 1 ≤ 6 ^ kk := Nat.one_le_pow _ _ (by norm_num)
  have hbk : 2 ^ b ≤ 2 ^ kk := Nat.pow_le_pow_right (by norm_num) hb
  generalize hQ : (kk + 1) * (kk + 1) = Q
  have hQ1 : kk * kk + 1 ≤ Q := by rw [← hQ]; wr_nlinarith
  generalize hW : 32000 * Q * 6 ^ kk * (Q * (n + 1)) = W
  have e2 : 32000 * (Q * (n + 1)) ≤ W := by
    rw [← hW]
    calc 32000 * (Q * (n + 1)) = 32000 * 1 * 1 * (Q * (n + 1)) := by ring
      _ ≤ 32000 * Q * 6 ^ kk * (Q * (n + 1)) := by gcongr <;> wr_omega
  have e1 : (40 * b + 1800) * s ≤ 1840 * (Q * n) := by
    have h1 : (40 * b + 1800) * s ≤ (40 * kk + 1800) * (kk * n) := Nat.mul_le_mul (by wr_omega) hs
    have h3 : (40 * kk + 1800) * kk ≤ 1840 * Q := by wr_nlinarith
    calc (40 * b + 1800) * s ≤ (40 * kk + 1800) * (kk * n) := h1
      _ = (40 * kk + 1800) * kk * n := by ring
      _ ≤ 1840 * Q * n := Nat.mul_le_mul_right n h3
      _ = 1840 * (Q * n) := by ring
  have e3 : n ≤ Q * n := Nat.le_mul_of_pos_left _ (by wr_omega)
  have e4 : Q * (n + 1) = Q * n + Q := by ring
  have e5 : 2 * W + 660 * 2 ^ kk ≤ 2 * 2 ^ kk * (W + 100 * n + 300 + 30) := by
    have : W ≤ 2 ^ kk * W := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_nlinarith
  wr_omega

namespace SBDState

/-- The hyperedge of the parent edge of `y`, as `scSplitNode` computes it. -/
lemma parArena_eq_sub (S : SBDState) (y : ℕ) :
    S.parArena y = S.hTorsoE.getD (2 * S.nParEdge.getD y 0 + 1 -
      (if S.hNode.getD (2 * S.nParEdge.getD y 0) 0 = y then 1 else 0)) 0 := by
  unfold parArena
  split_ifs <;> rfl

/-- What `scSplitNode` proves about its output: the parts `D` of Lemma 9.2 and the new store. -/
@[expose] def ScSplitOk (w : ℕ) (x : DwSplitIn) (D : List (List ℕ)) (S' : SBDState)
    (nodeOut' : List ℕ) : Prop :=
  D.flatten.Perm (x.S.childArena x.y) ∧ (∀ C ∈ D, C ≠ []) ∧
    (∀ C ∈ D, x.S.hg.toHGraph.IsSemiInternallyConnected C.toFinset) ∧
    (∀ C ∈ D, x.S.hg.toHGraph.bd C.toFinset ⊆ x.S.hg.toHGraph.inc (x.S.parArena x.y)) ∧
    D.length ≤ 2 ^ x.kk ∧
    ((D.length ≤ 1 ∧ S' = x.S) ∨ (2 ≤ D.length ∧ SplitFamilyPost (dwFam x D) S' nodeOut')) ∧
    x.L.AddrsOk S' w

/-- **Lemma 9.2 at one node.** -/
@[expose] abbrev scSplitNodeSpec (w : ℕ) : Spec DwSplitNodeIn :=
  dwSplitNodeSpecGen w (fun kk => 1 ≤ kk) (ScSplitOk w)

set_option maxHeartbeats 4000000 in
/-- **Korhonen, Lemma 9.2 (`lem:algdownwlsemicon`), at one node**, the program. -/
theorem scSplitNode_meets {w : ℕ} {p : Program} {f collectP partP famP : ℕ}
    (hp : p.procs[f]? = some (scSplitNode collectP partP famP))
    (hcol : Meets w p collectP ((dwCollectSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.y).length + 30))
    (hpart : Meets w p partP ((scPartSpec w).withCost fun x _ =>
      scPartCost (x.2.1.toHGraph.inc x.2.2.2).card x.2.2.1.length
        (lsSumInc x.2.1.toHGraph x.2.2.1)))
    (hfam : Meets w p famP ((sbdSplitFamilySpec w).withCost fun I _ =>
      1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60)) :
    Meets w p f ((scSplitNodeSpec w).withCost fun x _ =>
      dwSplitCost x.kk x.kk (x.S.childArena x.y).length
        (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y))) := by
  sep_enter ⟨G, L, S, y, kk, NB, dw⟩ with hVA hyc hya hyl hyr hadh hk1 hNB hsI hsQ hA0M hnM hsumM
    hFam hAd hw1 hw2 hblkP hdwOk
  have hV := hVA.1
  wr_set yN : S.ActiveNode := ⟨y, hyc, hya⟩
  have ht : 2 ≤ S.activeTree.degree yN := by
    by_contra hlt
    have h1 := (hV.leaf_flag yN).1.mpr (by wr_omega)
    change S.nIsLeaf.getD y 0 = 1 at h1
    wr_omega
  obtain ⟨hpv, hp_in, hp_edge, hnd, hset, hpmem, hpar, hlen⟩ := hV.childArena_facts yN hyr ht
  have hlen' : (S.childArena y).length + 1 = (S.nodeHalfEdges y).length := hlen
  have hnd' : (S.childArena y).Nodup := hnd
  have hdegL : (S.nodeHalfEdges y).length = S.activeTree.degree yN := by
    rw [(hV.node_dll y hyc hya).2.1]; exact sbd_node_deg_eq hV yN
  obtain ⟨hpaT, hpaset, -⟩ := parArena_facts hV yN hyr ht
  have hpaset' : (S.childArena y).toFinset = S.torsoEdgeSet y \ {S.parArena y} := hpaset
  wr_set Ar := S.childArena y with hAr
  have hAne : Ar ≠ [] := by
    intro h0
    have : Ar.length = 0 := by rw [h0]; rfl
    wr_omega
  have hsubT : ∀ e ∈ Ar, e ∈ S.torsoEdgeSet y := by
    intro e he
    have : e ∈ Ar.toFinset := List.mem_toFinset.mpr he
    rw [hpaset'] at this; exact (Finset.mem_sdiff.mp this).1
  have hsub : ∀ e ∈ Ar, e ∈ S.hg.toHGraph.edges := fun e he => hV.torsoEdgeSet_sub ht (hsubT e he)
  have hrank : ∀ e ∈ Ar, (S.hg.toHGraph.inc e).card ≤ kk := fun e he =>
    (arena_card_inc_le hVA ht (hsubT e he)).trans (hadh hV)
  have hsumI := lsSumInc_le_mul S.hg.toHGraph hrank
  have hpaE : S.parArena y ∈ S.hg.toHGraph.edges := hV.torsoEdgeSet_sub ht hpaT
  have hbk : (S.hg.toHGraph.inc (S.parArena y)).card ≤ kk :=
    (arena_card_inc_le hVA ht hpaT).trans (hadh hV)
  have hbdK : ∀ e ∈ Ar, S.hg.toHGraph.bd (S.hg.toHGraph.intComp Ar.toFinset e) =
      S.hg.toHGraph.edgeVerts (S.hg.toHGraph.intComp Ar.toFinset e) ∩
        S.hg.toHGraph.inc (S.parArena y) := by
    intro e _; rw [hpaset']; exact arena_bd_intComp hV ht hpaT e
  have hpb : 10 ≤ pwBlk sI sQ := by unfold pwBlk; wr_omega
  have hNBk : 2 * 2 ^ kk * 10 ≤ NB * pwBlk sI sQ := Nat.mul_le_mul hNB hpb
  have h2kk : 2 ^ kk < 2 ^ w := by wr_omega
  have hbw : 2 ^ (S.hg.toHGraph.inc (S.parArena y)).card < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hbk) h2kk
  have hctx : ScPartCtx w L.hgL S.hg Ar (S.parArena y) sI :=
    ⟨⟨hV.hg_valid, hpaE, hbw, hAd.hgDescP, hAd.hgVMarkP, hAd.hgEIncHeadP, hAd.hgIncVP,
      hAd.hgEiNextP⟩, hnd', hsub, hbdK, by wr_omega, by wr_omega, hAd.hgVDegP⟩
  have hnsI : Ar.length ≤ sI := by
    have : Ar.length ≤ kk * Ar.length := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hwords : scPartWords Ar.length sI (S.hg.toHGraph.inc (S.parArena y)).card ≤
      NB * pwBlk sI sQ := by
    unfold scPartWords
    have hb2 : 2 ^ (S.hg.toHGraph.inc (S.parArena y)).card ≤ 2 ^ kk :=
      Nat.pow_le_pow_right (by norm_num) hbk
    have h1 : 2 * 2 ^ kk * pwBlk sI sQ ≤ NB * pwBlk sI sQ := Nat.mul_le_mul_right _ hNB
    have h3 : 2 * pwBlk sI sQ ≤ 2 * 2 ^ kk * pwBlk sI sQ := by
      have : 1 ≤ 2 ^ kk := Nat.one_le_two_pow
      wr_nlinarith
    have h4 : 2 * 2 ^ kk * 10 ≤ 2 * 2 ^ kk * pwBlk sI sQ := Nat.mul_le_mul_left _ hpb
    unfold pwBlk at h1 h3 h4 ⊢
    wr_omega
  have hcost := scPartCost_le (n := Ar.length) hbk hsumI
  have hpvE := ((hV.node_dll y hyc hya).2.2.1 hpv).mp hp_in
  have hteL : S.nParEdge.getD y 0 < S.capTE := by
    have := hpvE.1.1.2.1; rw [hp_edge] at this; exact lt_of_lt_of_le this hV.teNext_le
  have hD := hAd.descP
  have hdl : L.descList.length = 23 := rfl
  have hdwOk' := hdwOk
  obtain ⟨-, haP_ok, -, -, -, houtP_ok, -⟩ := hdwOk'
  -- Split `sbdAssn` (5 atoms!) and `dw.c3Assn` (5 atoms — `pwAssn` and `famAssn` stay packed!).
  sep_apply (scSbd_split L S)
  sep_apply (dw.c3Assn_split)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  change hgDescP = L.hgL.descP at hhgDescP
  change nParP = L.nParEdgeP at hnParP
  change nHeadP = L.nEdgeHeadP at hnHeadP
  change hNodeP = L.hNodeP at hhNodeP
  change hEdgeP = L.hEdgeP at hhEdgeP
  change hNextP = L.hNextP at hhNextP
  change hTorsoEP = L.hTorsoEP at hhTorsoEP
  subst hhgDescP hnParP hnHeadP hhNodeP hhEdgeP hhNextP hhTorsoEP
  -- Unpack `aP` for `dwCollect`.
  sep_apply (dw_block_eq_list dw.aP dw.M)
  rename' l => A0
  sep_step from (⟨G, L, S, y, A0⟩ : DwCollectIn)
  have hAtake : A.take Ar.length = Ar := by rw [hAr]; assumption
  have hAlen : A.length = A0.length := by assumption
  rw [← hAr] at hn
  subst hn
  -- Read `ep = S.parArena y` using `collectAssn` + `hNode`.
  sep_apply (collectAssn_unfold L S)
  have hyN : y < S.nParEdge.length := by rw [hV.len_nParEdge]; exact hyc
  sep_step
  have hteG : te = S.nParEdge.getD y 0 := by rw [hte, List.getD_eq_getElem _ 0 hyN]
  have hteC : te < S.capTE := by rw [hteG]; exact hteL
  have h2te : 2 * te + 1 < 2 ^ w := by
    have h1 := hFam.teW
    have h2 : te < S.teNext := by rw [hteG]; have := hpvE.1.1.2.1; rwa [hp_edge] at this
    wr_omega
  sep_step
  have hh0 : 2 * te < S.hNode.length := by rw [hV.len_hNode]; wr_omega
  sep_step
  sep_step
  have hhT : hh < S.hTorsoE.length := by
    rw [hV.len_hTorsoE, hhh]; split_ifs <;> wr_omega
  sep_step
  have hpa : ep = S.parArena y := by
    rw [hep, ← List.getD_eq_getElem _ 0 hhT, hhh, hz, ← List.getD_eq_getElem _ 0 hh0, hteG,
      parArena_eq_sub]
  have hout1 : dw.outP + 1 < 2 ^ w := by wr_omega
  sep_step
  subst hout1_1
  sep_apply (collectAssn_unfold L S).symm
  -- Split `A` into `Ar` + tail block and `outP + 1` into `o` + tail block, then call `scPart`.
  sep_apply (list_split dw.aP (xs := A) (h := Ar.length) (by wr_omega))
  rw [hAtake]
  sep_apply Assn.list_le_block (a := dw.aP + Ar.length)
    (show (A.drop Ar.length).length = dw.M - Ar.length by simp; wr_omega)
  sep_apply (dw_block_split_le (dw.outP + 1) Ar.length dw.M hnM)
  sep_apply (dw_block_eq_list (dw.outP + 1) Ar.length)
  rename' l => o0L
  have haP' : dw.aP + Ar.length < 2 ^ w := by wr_omega
  have houtP' : dw.outP + 1 + Ar.length < 2 ^ w := by wr_omega
  subst hpa
  sep_step from ((L.hgL, S.hg, Ar, S.parArena y) : HGLayout × HGState × List ℕ × ℕ)
  -- Immediately refold `sbdAssn` and hand off to the shared `se_dwSplitNode_tail`!
  sep_apply (scSbd_split L S).symm
  have hPerm : D.flatten.Perm Ar := by assumption
  have hDne : ∀ C ∈ D, C ≠ [] := by assumption
  have hDsic : ∀ C ∈ D, S.hg.toHGraph.IsSemiInternallyConnected C.toFinset ∧
      S.hg.toHGraph.bd C.toFinset ⊆ S.hg.toHGraph.inc (S.parArena y) := by assumption
  have hDlen0 : D.length ≤ 2 ^ (S.hg.toHGraph.inc (S.parArena y)).card := by assumption
  have hoLen : o.length = Ar.length := by assumption
  have hoTake : o.take D.length = pwEnds 0 D := by assumption
  have hsic : ∀ C ∈ D, S.hg.toHGraph.IsSemiInternallyConnected C.toFinset :=
    fun C hC => (hDsic C hC).1
  have hbdD : ∀ C ∈ D, S.hg.toHGraph.bd C.toFinset ⊆ S.hg.toHGraph.inc (S.parArena y) :=
    fun C hC => (hDsic C hC).2
  have hDk : D.length ≤ 2 ^ kk := hDlen0.trans (Nat.pow_le_pow_right (by norm_num) hbk)
  refine se_dwSplitNode_tail (Extra := fun kk => 1 ≤ kk) (x := ⟨G, L, S, y, kk, NB, dw⟩)
    (sI := sI) (sQ := sQ) (blkP := blkP) (D := D) (o := o) hfam hVA hyc hya hyl hFam hAd hw2
    hdwOk hnM hsumM hnd' hsubT hlen' hPerm hDne hoLen hoTake
    (fun xs S' no' _ hL hS hy hkk hbr hAd' => by
      subst hL hS hy hkk
      exact ⟨hPerm, hDne, hsic, hbdD, hDk, hbr, hAd'⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp) (by decide) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_of_eq (by ac_rfl)
  · clear * - hlen' hcost
    unfold dwSplitCost; dsimp only [Ar] at hlen' hcost ⊢; omega

end SBDState

end MinorDecomp
