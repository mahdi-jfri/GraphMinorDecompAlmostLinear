module

public import MinorDecomp.Lean.TangleUnbrAlgoGeometry
public import MinorDecomp.Lean.TangleUnbrAlgoCost
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Lemma 11.2 as a program

Section 11 of arXiv:2411.02658v1 tests a candidate connchip first by its
geometric conditions, then by Lemmas 7.4 and 7.2. This program follows that
order. Separate work areas let the geometric checks release their temporary
data before the two local linkedness tests.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Work areas for the geometric and linkedness parts of Lemma 11.2. -/
structure ConnChipTestIn extends ConnChipLinkedIn where
  geoV : List ℕ
  geoB : List ℕ
  geoEs : List ℕ

/-- Test an `(s,k)`-connchip or return a multiplicity-3 violator, as in Lemma 11.2. -/
wram_def connChipTest (geometryP linkedP : ℕ)
    (descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP,
      mP, qP, outP, posP, bestP, resP, s, k, r, p, gBufP, lsTankP, fP,
      geoVP, geoBP, geoHP, geoEP, geoTP, total) {
  ok := geometryP(descP, aP, aLen, geoVP, geoBP, geoHP, geoEP, geoTP, total, s, k)
  if ok == 0 { return 0 }
  result := linkedP(descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP,
    cP, cntP, mP, qP, outP, posP, bestP, resP, s, k, r, p, gBufP, lsTankP, fP)
  return result
}

/-- **Korhonen, Lemma 11.2.** For a stored `(s,k)`-unbreakable hypergraph with
`s ≥ k ≥ 1`, test the duplicate-free list `A`. Return 0 if it is not a connchip,
1 if it is, or 2 with a multiplicity-3 violator in `mP`. The graph, `A`, and the
violator array are retained. Workspace capacities and address bounds are explicit.
-/
def connChipTestSpec (w : ℕ) : Spec ConnChipTestIn where
  pre := fun x args => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (b0 : ℕ) (b1 : ℕ) (gBufP : ℕ) (lsTankP : ℕ) (fP : ℕ) (g0 : ℕ) (g1 : ℕ)
      (geoVP : ℕ) (geoBP : ℕ) (geoHP : ℕ) (geoEP : ℕ) (geoTP : ℕ)
      (ga0 : ℕ) (ga1 : ℕ) (ga2 : ℕ) (gb0 : ℕ) (gb1 : ℕ) (geoRem : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP,
        cP, cntP, mP, qP, outP, posP, bestP, resP, x.s, x.k, x.r, x.p, gBufP, lsTankP, fP, geoVP, geoBP, geoHP, geoEP, geoTP, x.S.numEdges] ∧ x.toConnChipLinkedIn.toKwMainIn.Ok w ∧ x.p = 3 ∧
      x.k ≤ x.s ∧
      lsSumInc x.S.toHGraph x.A ≤ x.geoV.length ∧
      lsSumInc x.S.toHGraph x.A ≤ x.geoB.length ∧
      2 * lsSumInc x.S.toHGraph x.A ≤ x.geoEs.length ∧
      geoVP + x.geoV.length < 2 ^ w ∧ geoBP + x.geoB.length < 2 ^ w ∧
      geoHP + 3 < 2 ^ w ∧ geoEP + 2 + x.geoEs.length < 2 ^ w ∧
      geoTP + (3 * (x.A.length + lsSumInc x.S.toHGraph x.A) + 1 +
        4 * lsSumInc x.S.toHGraph x.A) < 2 ^ w ∧
      lsSumInc x.S.toHGraph x.A ≤ x.vOut.length ∧
      lsSumInc x.S.toHGraph x.A ≤ x.bdOut.length ∧
      2 * lsSumSq x.S.toHGraph x.A ≤ x.gEs.length ∧ x.flags.length = x.A.length ∧
      x.A.length + lsSumInc x.S.toHGraph x.A + 2 < 2 ^ w ∧ 15 < 2 ^ w ∧
      gBufP + 2 + x.gEs.length < 2 ^ w ∧
      lsTankP + (lsSumInc x.S.toHGraph x.A + 1 + 4 * lsSumSq x.S.toHGraph x.A +
        (20 * lsSumInc x.S.toHGraph x.A + 5)) < 2 ^ w ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧ bdAP + x.bdA.length < 2 ^ w ∧
      xsP + x.xbuf.length < 2 ^ w ∧ zP + x.zbuf.length < 2 ^ w ∧ iP + x.ibuf.length < 2 ^ w ∧
      vOutP + x.vOut.length < 2 ^ w ∧ bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.s + 1) < 2 ^ w ∧ qP + (x.toConnChipLinkedIn.toKwMainIn.T + 1) < 2 ^ w ∧ outP + x.out.length < 2 ^ w ∧
      bestP + x.best.length < 2 ^ w ∧ resP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list aP (x.A ++ x.arest) * Assn.list bdAP x.bdA *
    Assn.list dP x.dbuf * Assn.list xsP x.xbuf * Assn.list zP x.zbuf *
    Assn.list emAP (List.replicate x.S.capE 0) * Assn.list iP x.ibuf *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP x.vOut *
    Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP x.cb *
    Assn.list cntP (List.replicate (x.s + 1) 0) * Assn.list mP x.mb * Assn.list qP x.qb *
    Assn.list outP x.out * (posP ↦ z) * Assn.list bestP x.best * (resP ↦ b0) * (resP + 1 ↦ b1) *
    (gBufP ↦ g0) * (gBufP + 1 ↦ g1) * Assn.list (gBufP + 2) x.gEs *
    Assn.tank lsTankP (lsSumInc x.S.toHGraph x.A + 1 + 4 * lsSumSq x.S.toHGraph x.A +
      (20 * lsSumInc x.S.toHGraph x.A + 5)) * Assn.list fP x.flags *
    Assn.list geoVP x.geoV * Assn.list geoBP x.geoB *
    (geoHP ↦ ga0) * (geoHP + 1 ↦ ga1) * (geoHP + 2 ↦ ga2) *
    (geoEP ↦ gb0) * (geoEP + 1 ↦ gb1) * Assn.list (geoEP + 2) x.geoEs *
    Assn.tank geoTP (3 * (x.A.length + lsSumInc x.S.toHGraph x.A) + 1 +
      4 * lsSumInc x.S.toHGraph x.A + geoRem)
  post := fun x args r => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ)
      (iP : ℕ) (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ)
      (qP : ℕ) (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (gBufP : ℕ) (lsTankP : ℕ)
      (fP : ℕ) (geoVP : ℕ) (geoBP : ℕ) (geoHP : ℕ) (geoEP : ℕ) (geoTP : ℕ)
      (mb' : List ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP,
        hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s, x.k, x.r, x.p,
        gBufP, lsTankP, fP, geoVP, geoBP, geoHP, geoEP, geoTP, x.S.numEdges] ∧ mb'.length = x.mb.length ∧
      ConnChipTestOut x.S.toHGraph x.s x.k x.A.toFinset r mb'⌝ *
    hgAssn x.L x.S * Assn.list aP x.A * Assn.list mP mb' *
    Assn.list emAP (List.replicate x.S.capE 0) *
    Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list cntP (List.replicate (x.s + 1) 0)

/-- The cost of all calls in Lemma 11.2 and their control overhead. -/
def connChipTestCost (x : ConnChipTestIn) : ℕ :=
  connChipSearchBound x.A.length x.s x.k x.r x.p + 2200 * edgeSetWork x.S.toHGraph x.A + 2000

set_option maxHeartbeats 1600000 in
/-- **Korhonen, Lemma 11.2**, with the costs of the geometric checks and the two
local-search procedures. -/
theorem lemma_11_2 {w : ℕ} {prog : Program} {f geometryP linkedP : ℕ}
    (hp : prog.procs[f]? = some (connChipTest geometryP linkedP))
    (hgeo : Meets w prog geometryP ((connChipGeometrySpec w).withCost fun x _ =>
      2200 * edgeSetWork x.S.toHGraph x.A + 1800))
    (hlinked : Meets w prog linkedP ((connChipLinkedSpec w).withCost fun x _ =>
      connChipLinkedCost x)) :
    Meets w prog f ((connChipTestSpec w).withCost fun x _ => connChipTestCost x) := by
  sep_enter x with hOk hp3 hks hgv hgb hge hgvP hgbP hghP hgeP hgtP
    hv hb hsq hf hfit hw hgP htP haP hbdAP hxsP hzP hiP hvOutP hbdOutP
    hhdrP hcntP hqP houtP hbestP hresP
  have hV := hOk.hV
  have hnd := hOk.hAn
  have hAE := hOk.hAE
  have hA : x.A.toFinset ⊆ x.S.toHGraph.edges := fun e he => hAE e (List.mem_toFinset.mp he)
  have hcard : x.A.toFinset.card = x.A.length := List.toFinset_card_of_nodup hnd
  obtain ⟨hdesc, hdeg, _, hmark, hhead, hinc, _, _, hnext⟩ := hOk.hA
  unfold connChipTestCost
  simp only [lsSumInc] at *
  sep_apply (Assn.list_append aP x.A x.arest)
  sep_step from (ConnChipGeometryIn.mk x.L x.S x.A x.geoV x.geoB x.geoEs x.s x.k)
  sep_step
  · have hgood : ConnChipTestOut x.S.toHGraph x.s x.k x.A.toFinset 0 x.mb := by
      refine Or.inl ⟨rfl, fun hchip => ?_⟩
      have hpass : ok = 1 := h_1.mpr ⟨hchip.2.1, hcard ▸ hchip.2.2.1,
        hchip.2.2.2.1, hchip.2.2.2.2.1, hchip.2.2.2.2.2.1⟩
      wr_omega
    sep_run
  · have hpassed := h_1.mp (show ok = 1 by wr_omega)
    have hsearch := connChipLinkedCost_le (x := x.toConnChipLinkedIn) hpassed.1.le
      (fun e he => card_inc_le_of_rank hOk.hrk (hAE e he))
    obtain ⟨hboundary, hleft, hright, hvertices, hconnected⟩ := hpassed
    sep_step
    sep_apply (Assn.list_append aP x.A x.arest).symm
    rw [show (x.A.map fun e => (x.S.toHGraph.inc e).card).sum =
      lsSumInc x.S.toHGraph x.A from rfl]
    -- restore folded lsSumInc bounds for linkedP
    have hfit' : x.A.length + lsSumInc x.S.toHGraph x.A + 2 < 2 ^ w := hfit
    have htP' : lsTankP + (lsSumInc x.S.toHGraph x.A + 1 + 4 * lsSumSq x.S.toHGraph x.A +
      (20 * lsSumInc x.S.toHGraph x.A + 5)) < 2 ^ w := htP
    sep_step from x.toConnChipLinkedIn
    sep_run

end MinorDecomp
