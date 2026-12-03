module

public import MinorDecomp.Lean.DownWLRoot
public import MinorDecomp.Lean.DownMultMain

/-!
# Main Lemma 4.3 as a program

**Korhonen, Main Lemma 4.3** (`the:highlevel:downwlalgo`):

> There is an algorithm that, given a superbranch decomposition `𝒯` of a hypergraph `G`, and an
> integer `k ≥ 1` so that `𝒯` is `(2k, k)`-unbreakable and `adhsize(𝒯) ≤ 2k`, in time
> `2^{O(k)} · ‖G‖` outputs a rooted superbranch decomposition `𝒯'` of `G` so that `𝒯'` is
> downwards well-linked, `(2^{O(k)}, k)`-unbreakable, and `adhsize(𝒯') ≤ 2k`.

The proof combines Lemmas 9.2, 9.4 and 9.9. `dwLemma43` first moves a leaf root to
its neighbor (`dwRoot`, the first step of the proof of Lemma 9.2), then runs Lemma 9.2
(`dwMain` with the loop of Lemma 9.2), Lemma 9.4 (`muMain`) and Lemma 9.9 (`dwMain` with its own
loop) on the same store. Each of the three uses at most `M` new entries of each array of the store,
so the input asks for room `3M`. Each has its own tank, since the tank of Lemmas 9.2 and 9.9
comes back with no bound on what is left, and Lemma 9.9 has its own zeroed array `ps`.

The input needs at least three hyperedges in `G`, so that the decomposition has an internal node
(`SuperbranchDecomp.internals_nonempty`): the paper picks "an arbitrary internal node as the root".

The cost is `2 dwTotal k G + muTotal k (4k) G + 2400 |E(G)| + 1000`, which is
`2^{O(k)} · |E(G)|` (`dwTotal` is `2^{O(k)} · |E(G)|` and `muTotal` is `O(k²) · |E(G)|`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

variable {G : HGraph ℕ ℕ}

namespace SBDState

/-- The room left after a step that used at most `U` new entries. -/
lemma DwCaps.of_res {L : SBDLayout} {w M M0 U : ℕ} {S S' : SBDState} (h : DwCaps w S M0)
    (hR : DwRes L w S U S') (hM : M + U ≤ M0) : DwCaps w S' M := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := h
  have := hR.nodeNext; have := hR.teNext; have := hR.adhNext; have := hR.vNext
  have := hR.edgeNext; have := hR.incNext; have := hR.numEdges; have := hR.totalInc
  have := hR.capN; have := hR.capTE; have := hR.capA; have := hR.capV; have := hR.capE
  have := hR.capI
  exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- Two steps one after the other use at most the sum of their new entries. -/
lemma DwRes.trans {L : SBDLayout} {w U V : ℕ} {S0 S1 S2 : SBDState} (h1 : DwRes L w S0 U S1)
    (h2 : DwRes L w S1 V S2) : DwRes L w S0 (U + V) S2 :=
  ⟨h2.addrs, h2.capTE.trans h1.capTE, h2.capA.trans h1.capA, h2.capV.trans h1.capV,
    h2.capE.trans h1.capE, h2.capI.trans h1.capI, by have := h1.nodeNext; have := h2.nodeNext; wr_omega,
    by have := h1.teNext; have := h2.teNext; wr_omega,
    by have := h1.adhNext; have := h2.adhNext; wr_omega,
    by have := h1.vNext; have := h2.vNext; wr_omega,
    by have := h1.edgeNext; have := h2.edgeNext; wr_omega,
    by have := h1.incNext; have := h2.incNext; wr_omega,
    by have := h1.numEdges; have := h2.numEdges; wr_omega,
    by have := h1.totalInc; have := h2.totalInc; wr_omega, h2.capN.trans h1.capN⟩

/-- The work areas of Lemma 9.2 serve Lemma 9.9: their lengths did not change. -/
lemma DwAreas.next {w M capN : ℕ} {q0 q : List ℕ}
    {B A0 F T stk o nodeOut vOut bdOut gBdOut tc mapOut : List ℕ}
    {B' A' F' T' stk' o' nodeOut' vOut' bdOut' gBdOut' tc' mapOut' : List ℕ}
    {qP psP ps2P bufP hpP hp3P aP fP tP stP outP hP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P
      om2P : ℕ}
    (h : DwAreas w M q0 capN B A0 F T stk o nodeOut vOut bdOut gBdOut tc mapOut qP psP bufP hpP
      aP fP tP stP outP hP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P)
    (hq : q.length = q0.length) (hps : ps2P + capN < 2 ^ w) (hhp : hp3P < 2 ^ w)
    (hl : B'.length = B.length ∧ A'.length = A0.length ∧ F'.length = F.length ∧
      T'.length = T.length ∧ stk'.length = stk.length ∧ o'.length = o.length ∧
      nodeOut'.length = nodeOut.length ∧ vOut'.length = vOut.length ∧
      bdOut'.length = bdOut.length ∧ gBdOut'.length = gBdOut.length ∧
      tc'.length = tc.length ∧ mapOut'.length = mapOut.length) :
    DwAreas w M q capN B' A' F' T' stk' o' nodeOut' vOut' bdOut' gBdOut' tc' mapOut' qP ps2P
      bufP hp3P aP fP tP stP outP hP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := hl
  unfold DwAreas at h ⊢
  wr_omega

end SBDState

/-- The scratch areas of Lemma 9.4 can be dropped. -/
lemma MuScr.assn_le_gc (sc : MuScr) : sc.assn ≤ Assn.gc := by
  refine Assn.NoDebt.le_gc ?_
  unfold MuScr.assn
  exact ((((((((Assn.noDebt_block _ _).mul (Assn.noDebt_block _ _)).mul
    (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul
    (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul
    (Assn.noDebt_block _ _)

open SBDState

/-! ## The program -/

/-- **Main Lemma 4.3.** Move a leaf root to its neighbor, then run Lemmas 9.2, 9.4 and 9.9. -/
wram_def dwLemma43 (rootP scP muP dwP : ℕ)
    (sbdDescP, qP, psP, ps2P, bufP, kk, nb, hpP, hp2P, hp3P, aP, fP, tP, stP, outP, hP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
     cP2, vOutP2, bdOutP2, gBdOutP2, tcP2, moP2, ohP2, o2P2, om2P2) {
  z := rootP(sbdDescP)
  z := scP(sbdDescP, qP, psP, bufP, kk, nb, hpP, aP, fP, tP, stP, outP, hP,
    nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
  z := muP(sbdDescP, qP, kk, hp2P, cP2, vOutP2, bdOutP2, gBdOutP2, tcP2, moP2, ohP2, o2P2, om2P2)
  z := dwP(sbdDescP, qP, ps2P, bufP, kk, nb, hp3P, aP, fP, tP, stP, outP, hP,
    nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
  return 0
}

/-- The input of `dwLemma43`: the store `S`, the room `M` of each of the three lemmas, the three
tanks, a buffer `q0` for the order of the nodes, the work areas of Lemmas 9.2 and 9.9, and the
scratch areas `sc` of Lemma 9.4. -/
structure Dw43In where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S : SBDState
  M : ℕ
  b1 : ℕ
  R1 : ℕ
  b2 : ℕ
  R2 : ℕ
  b3 : ℕ
  R3 : ℕ
  q0 : List ℕ
  B : List ℕ
  A0 : List ℕ
  F : List ℕ
  T : List ℕ
  stk : List ℕ
  o : List ℕ
  nodeOut : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  tc : List ℕ
  mapOut : List ℕ
  sc : MuScr

/-- **Main Lemma 4.3.** From the output of Main Lemma 4.2 (a superbranch decomposition of `G` that
is `(2k, k)`-unbreakable with adhesion size at most `2k`), with at least three hyperedges in `G`,
`dwLemma43` reaches a rooted decomposition in the same arrays that is downwards well-linked,
`(dwBound k, k)`-unbreakable, with adhesion size at most `2k` (`DwOut`). It uses at most `3M`
new entries of each array of the store. -/
def dw43Spec (w : ℕ) : Spec Dw43In where
  pre := fun x args =>
    ⨆ (qP : ℕ) (psP : ℕ) (ps2P : ℕ) (bufP : ℕ) (hpP : ℕ) (hp2P : ℕ) (hp3P : ℕ) (aP : ℕ)
      (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ)
      (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (o0 : ℕ) (s0 : ℕ)
      (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ) (a1 : ℕ) (c0 : ℕ) (c1 : ℕ) (d0 : ℕ) (d1 : ℕ),
      ⌜args = [x.L.descP, qP, psP, ps2P, bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP, hp2P, hp3P, aP,
          fP, tP, stP, outP, hP, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
          x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP, x.sc.tcP, x.sc.moP, x.sc.ohP,
          x.sc.o2P, x.sc.om2P] ∧
        1 ≤ x.k ∧
        (∃ hVA : x.S.ValidAdh x.G, hVA.1.toSBD.IsUnbreakable (2 * x.k) x.k ∧
          hVA.1.toSBD.adhSize ≤ 2 * x.k) ∧
        3 ≤ x.G.edges.card ∧ DwCaps w x.S (3 * x.M) ∧ dwTotal x.k x.G ≤ x.M ∧
        muTotalU x.k x.sc.K x.G ≤ x.M ∧ x.L.AddrsOk x.S w ∧
        x.M ≤ x.R1 ∧ x.b1 + x.R1 < 2 ^ w ∧ muTotalT x.k x.G ≤ x.R2 ∧ x.b2 + x.R2 < 2 ^ w ∧
        x.M ≤ x.R3 ∧ x.b3 + x.R3 < 2 ^ w ∧ x.q0.length = x.S.capN ∧
        ps2P + x.S.capN < 2 ^ w ∧ hp3P < 2 ^ w ∧
        DwAreas w x.M x.q0 x.S.capN x.B x.A0 x.F x.T x.stk x.o x.nodeOut x.vOut x.bdOut
          x.gBdOut x.tc x.mapOut qP psP bufP hpP aP fP tP stP outP hP nodeOutP vOutP bdOutP
          gBdOutP tcP moP ohP o2P om2P ∧
        x.sc.K = 4 * x.k ∧ MuScr.Ok w x.sc⌝ *
      sbdAssn x.L x.S * Assn.list qP x.q0 * Assn.list psP (List.replicate x.S.capN 0) *
      Assn.list ps2P (List.replicate x.S.capN 0) * Assn.list bufP x.B *
      (hpP ↦ x.b1) * Assn.tank x.b1 x.R1 * (hp2P ↦ x.b2) * Assn.tank x.b2 x.R2 *
      (hp3P ↦ x.b3) * Assn.tank x.b3 x.R3 *
      Assn.list aP x.A0 * Assn.list fP x.F * Assn.list tP x.T *
      Assn.list stP x.stk * (outP ↦ o0) * Assn.list (outP + 1) x.o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP x.nodeOut * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
      Assn.list gBdOutP x.gBdOut * Assn.list tcP x.tc * Assn.list moP x.mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ c0) * (o2P + 1 ↦ c1) * (om2P ↦ d0) * (om2P + 1 ↦ d1) *
      x.sc.assn
  post := fun x _args r => ⨆ (S' : SBDState),
    ⌜r = 0 ∧ DwOut x.G x.k S' ∧ DwRes x.L w x.S (3 * x.M) S'⌝ * sbdAssn x.L S' * Assn.gc

set_option maxHeartbeats 8000000 in
theorem dwLemma43_meets {w : ℕ} {p : Program} {f rootP scP muP dwP : ℕ}
    (hp : p.procs[f]? = some (dwLemma43 rootP scP muP dwP))
    (hroot : Meets w p rootP ((dwRootSpec w).withCost fun _ _ => 150))
    (hsc : Meets w p scP ((scMainSpec w).withCost fun x _ =>
      dwTotal x.k x.G + 800 * x.G.edges.card + 200))
    (hmu : Meets w p muP ((muMainSpec w).withCost fun x _ =>
      muTotal x.k x.sc.K x.G + 800 * x.G.edges.card + 200))
    (hdw : Meets w p dwP ((dwMainSpec w).withCost fun x _ =>
      dwTotal x.k x.G + 800 * x.G.edges.card + 200)) :
    Meets w p f ((dw43Spec w).withCost fun x _ =>
      2 * dwTotal x.k x.G + muTotal x.k (4 * x.k) x.G + 2400 * x.G.edges.card + 1000) := by
  sep_enter ⟨G, L, k, S, M, b1, R1, b2, R2, b3, R3, q0, B, A0, F, T, stk, o, nodeOut, vOut,
    bdOut, gBdOut, tc, mapOut, sc⟩ with
    hk hSb h3 hcap hMT hMU hAd hMR1 hbR1 hRT2 hbR2 hMR3 hbR3 hq0 hps2 hhp3 hAr hK hsc0
  sep_step from (⟨G, L, k, S⟩ : DwRtIn)
  rename' S' => S0, h => hH0, h_1 => hR0
  have hcap0 : DwCaps w S0 M := hcap.of_res hR0 (by wr_omega)
  have hcapA : DwCaps w S0 (3 * M) := hcap.of_res hR0 (by wr_omega)
  have hAd0 : L.AddrsOk S0 w := hR0.addrs
  have hq00 : q0.length = S0.capN := hq0.trans hR0.capN.symm
  have hAr0 := hAr
  rw [← hR0.capN] at hAr0
  sep_step from (⟨G, L, k, S0, M, b1, R1, q0, B, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut,
    tc, mapOut⟩ : DwMainIn)
  rename' S' => S1, h_1 => hO1, h_2 => hR1, h_4 => hq1, h_5 => hps1
  have hcap1 : DwCaps w S1 M := hcapA.of_res hR1 (by wr_omega)
  have hcapB : DwCaps w S1 (2 * M) := hcapA.of_res hR1 (by wr_omega)
  have hAd1 : L.AddrsOk S1 w := hR1.addrs
  have hq1' : q.length = S1.capN := hq1.trans hR1.capN.symm
  have hqP1 : qP + S1.capN < 2 ^ w := by
    have := hAr.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hR1.capN, hR0.capN, ← hq0]; exact this
  have hK4 : 4 * k ≤ sc.K := by wr_omega
  sep_step from (⟨G, L, k, S1, M, sc, hp2P, b2, R2, q⟩ : MuMainIn)
  rename' S' => S2, h => hH2, h_1 => hcN2, h_2 => hR2, h_18 => hq2
  have hcap2 : DwCaps w S2 M := hcapB.of_res hR2 (by wr_omega)
  have hAd2 : L.AddrsOk S2 w := hR2.addrs
  have hcN : S2.capN = S.capN := hcN2.trans (hR1.capN.trans hR0.capN)
  have hq2' : q_1.length = S2.capN := by rw [hq2, hcN2]
  have hAr2 := hAr.next (q := q_1) (B' := B_1) (A' := A) (F' := F_1) (T' := T_1) (stk' := stk_1)
    (o' := o_1) (nodeOut' := nodeOut_1) (vOut' := vOut_1) (bdOut' := bdOut_1)
    (gBdOut' := gBdOut_1) (tc' := tc_1) (mapOut' := mapOut_1)
    (by rw [hq2, hq0, hR1.capN, hR0.capN]) hps2 hhp3
    ⟨h_6, h_7, h_8, h_9, h_10, h_11, h_12, h_13, h_14, h_15, h_16, h_17⟩
  rw [← hcN] at hAr2
  rw [← hcN]
  sep_step from (⟨G, L, k, S2, M, b3, R3, q_1, B_1, A, F_1, T_1, stk_1, o_1, nodeOut_1, vOut_1,
    bdOut_1, gBdOut_1, tc_1, mapOut_1⟩ : DwMainIn)
  rename' S' => S3, h_1 => hO3, h_2 => hR3
  have hR : DwRes L w S (3 * M) S3 :=
    ((hR0.trans hR1).trans (hR2.trans hR3)).mono (by wr_omega)
  rw [hK] at *
  sep_apply (MuScr.assn_le_gc sc)
  sep_run

end MinorDecomp
