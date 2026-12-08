module

public import MinorDecomp.Lean.DownWLRoot
public import MinorDecomp.Lean.DownMultMain
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.3 as a program

**Korhonen, Main Lemma 4.3** (`the:highlevel:downwlalgo`):

> There is an algorithm that, given a superbranch decomposition `𝒯` of a hypergraph `G`, and an
> integer `k ≥ 1` so that `𝒯` is `(2k, k)`-unbreakable and `adhsize(𝒯) ≤ 2k`, in time
> `2^{O(k)} · ‖G‖` outputs a rooted superbranch decomposition `𝒯'` of `G` so that `𝒯'` is
> downwards well-linked, `(2^{O(k)}, k)`-unbreakable, and `adhsize(𝒯') ≤ 2k`.

The proof combines Lemmas 9.2, 9.4 and 9.9. `dwLemma43` first moves a leaf root to
its neighbor (`dwRoot`), then runs Lemma 9.2 (`scMain`), Lemma 9.4 (`muMain`) and Lemma 9.9
(`dwMain`) on the same store, carrying the scratch work areas as two opaque block assertions
`x.dw.assn` and `x.sc.assn`.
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

/-- The input of `dwLemma43`: the store `S`, the three tanks, a buffer `q0` for the order of the
nodes, the scratch areas `dw` of Lemmas 9.2 and 9.9 (with size parameter `dw.M`), and the scratch
areas `sc` of Lemma 9.4. -/
structure Dw43In where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S : SBDState
  b1 : ℕ
  R1 : ℕ
  b2 : ℕ
  R2 : ℕ
  b3 : ℕ
  R3 : ℕ
  q0 : List ℕ
  dw : DwScr
  sc : MuScr

/-- **Main Lemma 4.3.** From the output of Main Lemma 4.2 (a superbranch decomposition of `G` that
is `(2k, k)`-unbreakable with adhesion size at most `2k`), with at least three hyperedges in `G`,
`dwLemma43` reaches a rooted decomposition in the same arrays that is downwards well-linked,
`(dwBound k, k)`-unbreakable, with adhesion size at most `2k` (`DwOut`). It uses at most `3 * dw.M`
new entries of each array of the store. -/
def dw43Spec (w : ℕ) : Spec Dw43In where
  pre := fun x args =>
    ⨆ (qP : ℕ) (psP : ℕ) (ps2P : ℕ) (hpP : ℕ) (hp2P : ℕ) (hp3P : ℕ),
      ⌜args = [x.L.descP, qP, psP, ps2P, x.dw.bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP, hp2P, hp3P,
          x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP, x.dw.nodeOutP, x.dw.vOutP,
          x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P,
          x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP, x.sc.tcP, x.sc.moP, x.sc.ohP,
          x.sc.o2P, x.sc.om2P] ∧
        1 ≤ x.k ∧
        (∃ hVA : x.S.ValidAdh x.G, hVA.1.toSBD.IsUnbreakable (2 * x.k) x.k ∧
          hVA.1.toSBD.adhSize ≤ 2 * x.k) ∧
        3 ≤ x.G.edges.card ∧ DwCaps w x.S (3 * x.dw.M) ∧ dwTotal x.k x.G ≤ x.dw.M ∧
        muTotalU x.k x.sc.K x.G ≤ x.dw.M ∧ x.L.AddrsOk x.S w ∧
        x.dw.M ≤ x.R1 ∧ x.b1 + x.R1 < 2 ^ w ∧ muTotalT x.k x.G ≤ x.R2 ∧ x.b2 + x.R2 < 2 ^ w ∧
        x.dw.M ≤ x.R3 ∧ x.b3 + x.R3 < 2 ^ w ∧ x.q0.length = x.S.capN ∧
        qP + x.S.capN < 2 ^ w ∧ psP + x.S.capN < 2 ^ w ∧ ps2P + x.S.capN < 2 ^ w ∧
        hpP < 2 ^ w ∧ hp3P < 2 ^ w ∧ x.dw.Ok w ∧
        x.sc.K = 4 * x.k ∧ MuScr.Ok w x.sc⌝ *
      sbdAssn x.L x.S * Assn.list qP x.q0 * Assn.list psP (List.replicate x.S.capN 0) *
      Assn.list ps2P (List.replicate x.S.capN 0) *
      (hpP ↦ x.b1) * Assn.tank x.b1 x.R1 * (hp2P ↦ x.b2) * Assn.tank x.b2 x.R2 *
      (hp3P ↦ x.b3) * Assn.tank x.b3 x.R3 * x.dw.assn * x.sc.assn
  post := fun x _args r => ⨆ (S' : SBDState),
    ⌜r = 0 ∧ DwOut x.G x.k S' ∧ DwRes x.L w x.S (3 * x.dw.M) S'⌝ * sbdAssn x.L S' * Assn.gc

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
  sep_enter ⟨G, L, k, S, b1, R1, b2, R2, b3, R3, q0, dw, sc⟩ with
    hk hSb h3 hcap hMT hMU hAd hMR1 hbR1 hRT2 hbR2 hMR3 hbR3 hq0 hqP hpsP hps2 hhpP hhp3 hdwOk
    hK hsc0
  sep_step from (⟨G, L, k, S⟩ : DwRtIn)
  rename' S' => S0, h => hH0, h_1 => hR0
  have hcap0 : DwCaps w S0 dw.M := hcap.of_res hR0 (by wr_omega)
  have hcapA : DwCaps w S0 (3 * dw.M) := hcap.of_res hR0 (by wr_omega)
  have hAd0 : L.AddrsOk S0 w := hR0.addrs
  have hq00 : q0.length = S0.capN := hq0.trans hR0.capN.symm
  have hqP0 : qP + S0.capN < 2 ^ w := by rw [hR0.capN]; exact hqP
  have hpsP0 : psP + S0.capN < 2 ^ w := by rw [hR0.capN]; exact hpsP
  rw [← hR0.capN]
  sep_step from (⟨G, L, k, S0, b1, R1, q0, dw⟩ : DwMainIn)
  rename' S' => S1, h_1 => hO1, h_2 => hR1, h_4 => hq1, h_5 => hps1
  have hcap1 : DwCaps w S1 dw.M := hcapA.of_res hR1 (by wr_omega)
  have hcapB : DwCaps w S1 (2 * dw.M) := hcapA.of_res hR1 (by wr_omega)
  have hAd1 : L.AddrsOk S1 w := hR1.addrs
  have hq1' : q.length = S1.capN := hq1.trans hR1.capN.symm
  have hqP1 : qP + S1.capN < 2 ^ w := by rw [hR1.capN]; exact hqP0
  have hK4 : 4 * k ≤ sc.K := by wr_omega
  sep_step from (⟨G, L, k, S1, dw.M, sc, hp2P, b2, R2, q⟩ : MuMainIn)
  rename' S' => S2, h => hH2, h_1 => hcN2, h_2 => hR2
  have hq2 : q_1.length = S1.capN := by assumption
  have hcap2 : DwCaps w S2 dw.M := hcapB.of_res hR2 (by wr_omega)
  have hAd2 : L.AddrsOk S2 w := hR2.addrs
  have hcN0 : S2.capN = S0.capN := hcN2.trans hR1.capN
  have hcN : S2.capN = S.capN := hcN0.trans hR0.capN
  have hq2' : q_1.length = S2.capN := by rw [hq2, hcN2]
  have hqP2 : qP + S2.capN < 2 ^ w := by rw [hcN]; exact hqP
  have hps2' : ps2P + S2.capN < 2 ^ w := by rw [hcN]; exact hps2
  rw [← hcN0]
  sep_step from (⟨G, L, k, S2, b3, R3, q_1, dw⟩ : DwMainIn)
  rename' S' => S3, h_1 => hO3, h_2 => hR3
  have hR : DwRes L w S (3 * dw.M) S3 :=
    ((hR0.trans hR1).trans (hR2.trans hR3)).mono (by wr_omega)
  rw [hK] at *
  sep_apply (dw.assn_le_gc)
  sep_apply (MuScr.assn_le_gc sc)
  sep_run

end MinorDecomp
