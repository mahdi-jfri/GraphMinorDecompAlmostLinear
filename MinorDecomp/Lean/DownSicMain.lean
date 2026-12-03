module

public import MinorDecomp.Lean.DownSicLoop
public import MinorDecomp.Lean.DownWLMain
import MinorDecomp.Lean.SmallAdhesionCost
import WordRAM.Std.Sort

/-!
# Lemma 9.2 as a program

**Korhonen, Lemma 9.2** (`lem:algdownwlsemicon`):

> There is an algorithm that, given a rooted superbranch decomposition `𝒯` of a hypergraph `G`
> and an integer `k ≥ 1` so that `𝒯` is `(2k, k)`-unbreakable and `adhsize(𝒯) ≤ 2k`, in time
> `2^{O(k)} · ‖𝒯‖` outputs a rooted superbranch decomposition `𝒯'` of `G` so that `𝒯'` is
> downwards semi-internally connected, `(2k, k)`-unbreakable, and `adhsize(𝒯') ≤ 2k`.

The hypotheses are `ScHyp` and the output is `ScOut`, on the stored decomposition by node
numbers. As for Lemma 9.9, the root is assumed internal. The program is `dwMain` of Lemma 9.9
with the loop of Lemma 9.2: it lists the nodes from the root down and runs the turns from the
last node up. The paper bounds the time by the potential `2^{ck} |P| + ∑ ‖torso(t)‖`; here each
node has one turn with the budget `dwStepCost k ‖torso₀(t)‖`, and the budgets sum to at most
`dwTotal k G = 2^{O(k)} · |E(G)|` (`dwSum_le_dwTotal`).

The paper contracts a new node `t'` of `P_s` into its parent at once. Here `t'` waits in `P_s`
and its parent contracts it at the parent's turn (Case 2). The bag of `t'` lies in the boundary
of its side, so the merged bag of the parent is the same, and the output is the same
decomposition.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std Finset

namespace MinorDecomp

open DownWL

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The hypotheses of Lemma 9.2 on the store `S₀`: `ScPre` without the order of the nodes. -/
structure ScHyp (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) : Prop where
  k_pos : 1 ≤ k
  va : S0.ValidAdh G
  adh : ∀ hV : S0.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root_int : S0.nIsLeaf.getD S0.root 0 = 0
  unbr : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → S0.nIsLeaf.getD x 0 = 0 →
    G.IsUnbreakableSet (2 * k) k (bagOf G S0 x)

lemma ScHyp.pre {k : ℕ} {S0 : SBDState} {q : List ℕ} (h : ScHyp G k S0) (hq : S0.IsTopOrder q) :
    ScPre G k S0 q :=
  ⟨h.k_pos, h.va, h.adh, h.root_int, hq, h.unbr⟩

/-- **Lemma 9.2.** From a store with the hypotheses `ScHyp` and room `M ≥ dwTotal k G`, `dwMain`
with the loop of Lemma 9.2 reaches a downwards semi-internally connected store (`ScOut`) in the
same arrays. It uses at most `M` new entries of each array of the store, and at most `M` words of
the tank. -/
@[expose] def scMainSpec (w : ℕ) : Spec DwMainIn where
  pre := fun x args =>
    ⨆ (qP : ℕ) (psP : ℕ) (bufP : ℕ) (hpP : ℕ) (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ)
      (hP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ)
      (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜args = [x.L.descP, qP, psP, bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP, aP, fP,
          tP, stP, outP, hP, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        ScHyp x.G x.k x.S ∧ DwCaps w x.S x.M ∧ dwTotal x.k x.G ≤ x.M ∧ x.L.AddrsOk x.S w ∧
        x.M ≤ x.R ∧ x.b + x.R < 2 ^ w ∧ x.q0.length = x.S.capN ∧
        DwAreas w x.M x.q0 x.S.capN x.B x.A0 x.F x.T x.stk x.o x.nodeOut x.vOut x.bdOut
          x.gBdOut x.tc x.mapOut qP psP bufP hpP aP fP tP stP outP hP nodeOutP vOutP bdOutP
          gBdOutP tcP moP ohP o2P om2P⌝ *
      sbdAssn x.L x.S * Assn.list qP x.q0 * Assn.list psP (List.replicate x.S.capN 0) *
      Assn.list bufP x.B * (hpP ↦ x.b) * Assn.tank x.b x.R *
      Assn.list aP x.A0 * Assn.list fP x.F * Assn.list tP x.T *
      Assn.list stP x.stk * (outP ↦ o0) * Assn.list (outP + 1) x.o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP x.nodeOut * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
      Assn.list gBdOutP x.gBdOut * Assn.list tcP x.tc * Assn.list moP x.mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x args r =>
    ⨆ (qP : ℕ) (psP : ℕ) (bufP : ℕ) (hpP : ℕ) (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ)
      (hP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (S' : SBDState) (q : List ℕ) (ps' : List ℕ) (b' : ℕ)
      (R' : ℕ) (B : List ℕ) (A : List ℕ) (F : List ℕ) (T : List ℕ) (stk : List ℕ) (o : List ℕ)
      (nodeOut : List ℕ) (vOut : List ℕ) (bdOut : List ℕ) (gBdOut : List ℕ) (tc : List ℕ)
      (mapOut : List ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ)
      (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜args = [x.L.descP, qP, psP, bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP, aP, fP,
          tP, stP, outP, hP, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        r = 0 ∧ ScOut x.G x.k S' ∧ DwRes x.L w x.S x.M S' ∧ b' + R' < 2 ^ w ∧
        q.length = x.S.capN ∧ ps'.length = x.S.capN ∧ B.length = x.B.length ∧
        A.length = x.A0.length ∧ F.length = x.F.length ∧ T.length = x.T.length ∧
        stk.length = x.stk.length ∧ o.length = x.o.length ∧
        nodeOut.length = x.nodeOut.length ∧ vOut.length = x.vOut.length ∧
        bdOut.length = x.bdOut.length ∧ gBdOut.length = x.gBdOut.length ∧
        tc.length = x.tc.length ∧ mapOut.length = x.mapOut.length⌝ *
      sbdAssn x.L S' * Assn.list qP q * Assn.list psP ps' * Assn.list bufP B *
      (hpP ↦ b') * Assn.tank b' R' *
      Assn.list aP A * Assn.list fP F * Assn.list tP T *
      Assn.list stP stk * (outP ↦ o0) * Assn.list (outP + 1) o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP nodeOut * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      Assn.list gBdOutP gBdOut * Assn.list tcP tc * Assn.list moP mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)

set_option maxHeartbeats 4000000 in
theorem scMain_meets {w : ℕ} {p : Program} {f bfsP loopP : ℕ}
    (hp : p.procs[f]? = some (dwMain bfsP loopP))
    (hbfs : Meets w p bfsP ((saBfsSpec w).withCost fun x _ => 100 * bfsWork x.2.2.1 [] + 60))
    (hloop : Meets w p loopP ((scLoopSpec w).withCost fun x _ =>
      dwSum x.S0 x.k x.q + 100 * x.q.length + 30)) :
    Meets w p f ((scMainSpec w).withCost fun x _ =>
      dwTotal x.k x.G + 800 * x.G.edges.card + 200) := by
  sep_enter ⟨G, L, k, S, M, b, R, q0, B, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut, tc,
    mapOut⟩ with hH hcap hMT hAd hMR hbR hq0 hAr
  have hVA := hH.va
  have hV : S.Valid G := hVA.1
  have hD := hAd.descP; have hH' := hAd.hdrP
  have hbw := hV.bfsWork_le
  have hAr0 := hAr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hqP, -⟩ := hAr0
  rw [hq0] at hqP
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (bfsAssn_unfold L S).symm
  sep_step from (G, L, S, q0)
  have hqlen : q.length = S.capN := by assumption
  have hnc : n ≤ S.capN := by assumption
  have htop : S.IsTopOrder (q.take n) := by assumption
  have hnE := htop.n_eq (by wr_omega)
  have hcard := hV.card_active_le
  have hsum := dwSum_le_dwTotal hVA (hH.adh hV) htop
  have hP := hH.pre htop
  have hC : DwCtx w k S (q.take n) M := hcap.ctx (by wr_omega)
  have htl : (q.take n).length = n := by rw [List.length_take]; wr_omega
  have hAr1 := hAr.of_q (q' := q.take n) (by rw [htl, hq0]; wr_omega)
  sep_apply (bfsAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_apply (list_split qP (xs := q) (h := n) (by wr_omega))
  sep_step from (⟨G, L, k, S, q.take n, M, b, R, B, A0, F, T, stk, o, nodeOut, vOut, bdOut,
    gBdOut, tc, mapOut⟩ : DwLoopIn)
  have hRes2 : DwRes L w S M S' :=
    (‹DwRes L w S (dwSum S k (List.take n q)) S'›).mono (by wr_omega)
  sep_apply (list_join qP (xs := q.take n) (ys := q.drop n) htl)
  sep_run

end SBDState

end MinorDecomp
