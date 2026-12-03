module

public import MinorDecomp.Lean.DownSicPart
public import MinorDecomp.Lean.DownSicBag
public import MinorDecomp.Lean.DownWLSplitNode
import WordRAM.Std.Sort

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

/-- **Lemma 9.2 at one node.** For an internal node `y` other than the root of a store of
adhesion size at most `kk`, `scSplitNode` returns the number of parts `D` of Lemma 9.2 on the
hyperedges `A = childArena S y` of `torso(y)` below the parent. The parts list `A`, are
non-empty and semi-internally connected, their boundaries lie in the parent hyperedge
`parArena S y`, and there are at most `2^{kk}` of them. With at least two parts, the new store is
`y` split by them (Lemma 8.3). Otherwise the store is unchanged. -/
@[expose] def scSplitNodeSpec (w : ℕ) : Spec DwSplitIn where
  pre := fun x args =>
    ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ) (sI : ℕ) (sQ : ℕ) (blkP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ)
      (o2P : ℕ) (om2P : ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ) (a1 : ℕ)
      (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      let n := (x.S.childArena x.y).length
      let sumE := lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)
      ⌜args = [x.L.descP, x.y, x.kk, aP, fP, tP, stP, outP, hP, sI, sQ, blkP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        x.S.ValidAdh x.G ∧ x.y < x.S.capN ∧ x.S.nActive.getD x.y 0 = 1 ∧
        x.S.nIsLeaf.getD x.y 0 = 0 ∧ x.y ≠ x.S.root ∧
        (∀ hV : x.S.Valid x.G, hV.toSBD.adhSize ≤ x.kk) ∧ 1 ≤ x.kk ∧
        2 * 2 ^ x.kk ≤ x.NB ∧ x.kk * n ≤ sI ∧ x.kk * x.kk * n ≤ sQ ∧
        (x.S.nodeHalfEdges x.y).length ≤ x.A0.length ∧
        x.F.length = n ∧ x.T.length = n ∧ x.stk.length = n ∧ x.o.length = n ∧
        DwFamCtx w x.S x.y n sumE ∧
        n ≤ x.nodeOut.length ∧ sumE ≤ x.vOut.length ∧ sumE ≤ x.bdOut.length ∧
        sumE ≤ x.gBdOut.length ∧ 2 * sumE ≤ x.touched.length ∧ n ≤ x.mapOut.length ∧
        x.L.AddrsOk x.S w ∧ n + sI + 2 < 2 ^ w ∧ 23 < 2 ^ w ∧
        aP + x.A0.length < 2 ^ w ∧ fP + n < 2 ^ w ∧ tP + n < 2 ^ w ∧ stP + n < 2 ^ w ∧
        outP + n + 1 < 2 ^ w ∧ hP + 3 < 2 ^ w ∧ blkP + x.NB * pwBlk sI sQ < 2 ^ w ∧
        nodeOutP + x.nodeOut.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
        bdOutP + x.bdOut.length < 2 ^ w ∧ gBdOutP + x.gBdOut.length < 2 ^ w ∧
        tcP + x.touched.length < 2 ^ w ∧ moP + x.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn x.L x.S * Assn.list aP x.A0 * Assn.list fP x.F * Assn.list tP x.T *
      Assn.list stP x.stk * (outP ↦ o0) * Assn.list (outP + 1) x.o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.tank blkP (x.NB * pwBlk sI sQ) *
      Assn.list nodeOutP x.nodeOut * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
      Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched * Assn.list moP x.mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x args v =>
    ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ) (sI : ℕ) (sQ : ℕ) (blkP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ)
      (o2P : ℕ) (om2P : ℕ) (D : List (List ℕ)) (S' : SBDState) (A : List ℕ) (F : List ℕ)
      (T : List ℕ) (stk : List ℕ) (o : List ℕ) (nodeOut' : List ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ)
      (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ)
      (c0 : ℕ) (c1 : ℕ),
      let Ar := x.S.childArena x.y
      ⌜args = [x.L.descP, x.y, x.kk, aP, fP, tP, stP, outP, hP, sI, sQ, blkP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        v = D.length ∧ D.flatten.Perm Ar ∧ (∀ C ∈ D, C ≠ []) ∧
        (∀ C ∈ D, x.S.hg.toHGraph.IsSemiInternallyConnected C.toFinset) ∧
        (∀ C ∈ D, x.S.hg.toHGraph.bd C.toFinset ⊆ x.S.hg.toHGraph.inc (x.S.parArena x.y)) ∧
        D.length ≤ 2 ^ x.kk ∧
        ((D.length ≤ 1 ∧ S' = x.S) ∨
          (2 ≤ D.length ∧ SplitFamilyPost (dwFam x D) S' nodeOut')) ∧
        x.L.AddrsOk S' w ∧
        A.take Ar.length = D.flatten ∧ A.length = x.A0.length ∧
        o.take D.length = pwEnds 0 D ∧
        F.length = Ar.length ∧ T.length = Ar.length ∧ stk.length = Ar.length ∧
        o.length = Ar.length ∧
        nodeOut'.length = x.nodeOut.length ∧ vOut'.length = x.vOut.length ∧
        bdOut'.length = x.bdOut.length ∧ gBdOut'.length = x.gBdOut.length ∧
        touched'.length = x.touched.length ∧ mapOut'.length = x.mapOut.length⌝ *
      sbdAssn x.L S' * Assn.list aP A * Assn.list fP F * Assn.list tP T *
      Assn.list stP stk * (outP ↦ o0) * Assn.list (outP + 1) o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP nodeOut' * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      Assn.list gBdOutP gBdOut' * Assn.list tcP touched' * Assn.list moP mapOut' *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)


private lemma sc_edgeSetWork_eq (H : HGraph ℕ ℕ) (C : List ℕ) :
    edgeSetWork H C = lsSumInc H C + C.length + 1 := by
  unfold edgeSetWork lsSumInc
  induction C with
  | nil => simp
  | cons e C ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; wr_omega

private lemma sc_length_le_flatten {D : List (List ℕ)} (hne : ∀ C ∈ D, C ≠ []) :
    D.length ≤ D.flatten.length := by
  induction D with
  | nil => simp
  | cons C D ih =>
    have h1 := List.length_pos_of_ne_nil (hne C (List.mem_cons_self ..))
    have h2 := ih fun C' h => hne C' (List.mem_cons_of_mem _ h)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    wr_omega

private lemma sc_off_fold (a : ℕ) {o E : List ℕ} {m : ℕ} (h : o.take m = E) :
    (a ↦ 0) * Assn.list (a + 1) (o.take m) = Assn.list a (0 :: E) := by
  rw [h, Assn.list_cons]

private lemma sc_off_unfold (a : ℕ) (E : List ℕ) :
    Assn.list a (0 :: E) = (a ↦ 0) * Assn.list (a + 1) E := Assn.list_cons a 0 E

private lemma scFam_buf_unfold (x : DwSplitIn) (D : List (List ℕ))
    (offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (nodeOut' vOut' bdOut' gBdOut' touched' mapOut' : List ℕ)
    (a0' a1' b0' b1' c0' c1' : ℕ) :
    sbdSplitFamBufAssn (dwFam x D) offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P
        om2P nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1' =
      Assn.list offP (0 :: pwEnds 0 D) * Assn.list edgesP D.flatten * Assn.list nodeOutP nodeOut' *
      Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * Assn.list gBdOutP gBdOut' *
      Assn.list tcP touched' * Assn.list moP mapOut' *
      (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') *
      (om2P ↦ c0') * (om2P + 1 ↦ c1') := rfl

set_option maxHeartbeats 16000000 in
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
  sep_enter ⟨G, L, S, y, kk, NB, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut, touched,
    mapOut⟩ with hVA hyc hya hyl hyr hadh hk1 hNB hsI hsQ hA0 hF hT hstk ho hFam hno hvo hbdo
    hgbdo htc hmo hAd hw1 hw2 haP hfP htP hstP houtP hhP hblkP hnoP hvOP hbdOP hgbdOP htcP hmoP
    hohP ho2P hom2P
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
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (collectAssn_unfold L S).symm
  sep_step from (⟨G, L, S, y, A0⟩ : DwCollectIn)
  rw [← hAr] at h_1 hn
  subst hn hhgDescP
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
  have hout1 : outP + 1 < 2 ^ w := by wr_omega
  sep_step
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdArenaAssn_unfold L S)
  sep_apply (list_split aP (xs := A) (h := Ar.length) (by wr_omega))
  rw [h_1]
  have houtP' : outP + 1 + Ar.length < 2 ^ w := by wr_omega
  have haP' : aP + Ar.length < 2 ^ w := by wr_omega
  subst hpa
  sep_step from ((L.hgL, S.hg, Ar, S.parArena y) : HGLayout × HGState × List ℕ × ℕ)
  have hsic : ∀ C ∈ D, S.hg.toHGraph.IsSemiInternallyConnected C.toFinset :=
    fun C hC => (h_6 C hC).1
  have hbdD : ∀ C ∈ D, S.hg.toHGraph.bd C.toFinset ⊆ S.hg.toHGraph.inc (S.parArena y) :=
    fun C hC => (h_6 C hC).2
  have hDk : D.length ≤ 2 ^ kk := h_7.trans (Nat.pow_le_pow_right (by norm_num) hbk)
  have hDle := sc_length_le_flatten h_5
  have hDflat : D.flatten.length = Ar.length := h_4.length_eq
  have hsumE : (D.flatten.map fun e => (S.hg.toHGraph.inc e).card).sum =
      lsSumInc S.hg.toHGraph Ar := (h_4.map _).sum_eq
  have hwork : edgeSetWork S.hg.toHGraph D.flatten = lsSumInc S.hg.toHGraph Ar + Ar.length + 1 := by
    have h1 : lsSumInc S.hg.toHGraph D.flatten = lsSumInc S.hg.toHGraph Ar := hsumE
    rw [sc_edgeSetWork_eq, hDflat, h1]
  have hAj : (D.flatten ++ List.drop Ar.length A).take Ar.length = D.flatten := by
    rw [List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]
  have hAl : (D.flatten ++ List.drop Ar.length A).length = A0.length := by
    rw [List.length_append, List.length_drop]; wr_omega
  sep_apply (sbdArenaAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step -- if 1 < h
  · -- At least two parts: split `y` by them.
    have hD2 : 2 ≤ D.length := by wr_omega
    sep_step
    sep_step -- mem[outP] := 0
    sep_apply (list_split (outP + 1) (xs := o_1) (h := D.length) (by wr_omega))
    sep_apply (sc_off_fold outP h_8)
    sep_apply (scFam_buf_unfold ⟨G, L, S, y, kk, NB, A0, F, T, stk, o, nodeOut, vOut, bdOut,
      gBdOut, touched, mapOut⟩ D outP aP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
      nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1).symm
    have hCSR := validCSROff_pwEnds D
    have hEnd : D.flatten.Nodup := h_4.nodup_iff.mpr hnd'
    have hEsub : ∀ e ∈ D.flatten, e ∈ S.torsoEdgeSet y := fun e he => hsubT e (h_4.subset he)
    have hnDeg : S.nDeg.getD y 0 = D.flatten.length + 1 := by
      rw [← (hV.node_dll y hyc hya).2.1, ← hlen', hDflat]
    have hdeg3 := pw_split_deg D h_5 hD2 hnDeg
    have hF1 := hFam.nCap; have hF2 := hFam.teCap; have hF3 := hFam.aCap
    have hF4 := hFam.vCap; have hF5 := hFam.eCap; have hF6 := hFam.iCap
    have hF7 := hFam.npW; have hF8 := hFam.nW; have hF9 := hFam.teW; have hF10 := hFam.aW
    have hF11 := hFam.vW; have hF12 := hFam.sW; have hF13 := hFam.numW; have hF14 := hFam.totW
    have hF16 := hFam.szW; have hF17 := hFam.cW
    have hF15 : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + D.flatten.length + 2 * D.length + 3 <
        2 ^ w := fun lv hlv => by have := hFam.degW lv hlv; wr_omega
    have hoff : outP + (0 :: pwEnds 0 D).length < 2 ^ w := by simp; wr_omega
    have hedg : aP + D.flatten.length < 2 ^ w := by wr_omega
    sep_step from (dwFam ⟨G, L, S, y, kk, NB, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut,
      touched, mapOut⟩ D)
    sep_apply (scFam_buf_unfold ⟨G, L, S, y, kk, NB, A0, F, T, stk, o, nodeOut, vOut, bdOut,
      gBdOut, touched, mapOut⟩ D outP aP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
      nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1')
    sep_apply (sc_off_unfold outP (pwEnds 0 D))
    sep_apply (list_join (outP + 1) (xs := pwEnds 0 D) (ys := o_1.drop D.length)
      (length_pwEnds 0 D))
    sep_apply (list_join aP (xs := D.flatten) (ys := A.drop Ar.length) hDflat)
    have hoj : (pwEnds 0 D ++ o_1.drop D.length).take D.length = pwEnds 0 D := by simp
    have hol : (pwEnds 0 D ++ o_1.drop D.length).length = Ar.length := by simp; wr_omega
    sep_step
    all_goals (try (refine Or.inr ⟨hD2, ?_⟩; assumption))
    all_goals (try dsimp only [dwFam])
    all_goals (try rw [hwork])
    all_goals (try exact (‹SplitFamilyPost _ _ _›).nodeOut_len)
    all_goals (try (unfold dwSplitCost))
    all_goals (try assumption)
    all_goals (try rw [hsumE])
    all_goals wr_omega
  · -- One part: nothing to split.
    sep_apply (list_join aP (xs := D.flatten) (ys := A.drop Ar.length) hDflat)
    sep_step
    sep_step
    all_goals (try (refine Or.inl ⟨hcond, ?_⟩; rfl))
    all_goals (try (unfold dwSplitCost))
    all_goals (try assumption)
    all_goals wr_omega

end SBDState

end MinorDecomp
