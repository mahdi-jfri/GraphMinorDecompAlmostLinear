module

public import MinorDecomp.Lean.TangleUnbrAlgoTestCost
public import MinorDecomp.Lean.TangleUnbrAlgoOneMain
import MinorDecomp.Wram.FastArithHook

/-!
# The connchip test for all parameters in Korhonen's Lemma 11.2

Use the direct zero-boundary test when `s=1` (then `k=1`), and the geometric
and linkedness tests when `s≥2`. This gives one program with the stated
`s^{O(k+r)}` cost for every `s≥k≥1`, including the base-one case.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Dispatch on the runtime parameter `s`. Both branches satisfy the same connchip
specification, and neither parameter is built into the program. -/
wram_def connChipTestAll (oneP testP : ℕ)
    (descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP,
      mP, qP, outP, posP, bestP, resP, s, k, r, p, gBufP, lsTankP, fP,
      geoVP, geoBP, geoHP, geoEP, geoTP, total) {
  if s == 1 {
    answer := oneP(descP, aP, aLen, geoVP, geoBP, geoHP, geoEP, geoTP, total, s, k)
    return answer
  }
  answer := testP(descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP,
    cP, cntP, mP, qP, outP, posP, bestP, resP, s, k, r, p, gBufP, lsTankP, fP,
    geoVP, geoBP, geoHP, geoEP, geoTP, total)
  return answer
}

/-- The two branches of the uniform Lemma 11.2 test. -/
def connChipTestAllCost (x : ConnChipTestIn) : ℕ :=
  if x.s = 1 then 4600 * (x.A.length + 1) else connChipTestCost x + 100

set_option maxHeartbeats 1600000 in
/-- **Korhonen, Lemma 11.2**, including `s=k=1`. -/
theorem connChipTestAll_meets {w : ℕ} {prog : Program} {f oneP testP : ℕ}
    (hp : prog.procs[f]? = some (connChipTestAll oneP testP))
    (hone : Meets w prog oneP ((connChipOneSpec w).withCost fun x _ => 4500 * (x.A.length + 1)))
    (htest : Meets w prog testP ((connChipTestSpec w).withCost fun x _ => connChipTestCost x)) :
    Meets w prog f ((connChipTestSpec w).withCost fun x _ => connChipTestAllCost x) := by
  sep_enter x with hOk hp3 hks hgv hgb hge hgvP hgbP hghP hgeP hgtP
    hv hb hsq hf hfit hw hgP htP haP hbdAP hxsP hzP hiP hvOutP hbdOutP
    hhdrP hcntP hqP houtP hbestP hresP
  unfold connChipTestAllCost
  sep_step
  · simp only [ite_eq_left hcond]
    have hk : x.k = 1 := by have := hOk.hk; wr_omega
    have hV := hOk.hV
    have hnd := hOk.hAn
    have hAE := hOk.hAE
    obtain ⟨hdesc, hdeg, _, hmark, hhead, hinc, _, _, hnext⟩ := hOk.hA
    sep_apply (Assn.list_append aP x.A x.arest)
    simp only [lsSumInc] at *
    sep_step
    sep_step from (ConnChipGeometryIn.mk x.L x.S x.A x.geoV x.geoB x.geoEs x.s x.k)
    have hdec : ConnChipTestOut x.S.toHGraph x.s x.k x.A.toFinset answer x.mb := by
      rcases h with hzero | hone
      · refine Or.inl ⟨hzero, fun hchip => ?_⟩
        have hchip' : x.S.toHGraph.IsConnChip 1 1 x.A.toFinset := by
          simpa only [hcond, hk] using hchip
        have hanswer : answer = 1 := h_1.mpr hchip'
        wr_omega
      · refine Or.inr (Or.inl ⟨hone, ?_⟩)
        have hchip := h_1.mp hone
        simpa only [hcond, hk] using hchip
    sep_run
  · simp only [ite_eq_right hcond]
    sep_step
    sep_step from x
    sep_run

/-- The full test has the paper's base `s` for every `s ≥ k ≥ 1`. -/
theorem connChipTestAllCost_le {x : ConnChipTestIn}
    (hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges) (hrk : x.S.toHGraph.rank ≤ x.r)
    (hs : 1 ≤ x.s) (hk : 1 ≤ x.k) (hp : x.p = 3) :
    connChipTestAllCost x ≤ 2000100 * (x.A.length + 1) * x.s ^ (14 * (x.k + x.r)) := by
  unfold connChipTestAllCost
  split_ifs with h
  · rw [h]
    simp only [one_pow, Nat.mul_one]
    wr_omega
  · have hs2 : 2 ≤ x.s := by wr_omega
    have hcost := connChipTestCost_le_paper hAE hrk hs2 hk hp
    have hunit : 1 ≤ (x.A.length + 1) * x.s ^ (14 * (x.k + x.r)) := by
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    wr_nlinarith only [hcost, hunit]

end MinorDecomp
