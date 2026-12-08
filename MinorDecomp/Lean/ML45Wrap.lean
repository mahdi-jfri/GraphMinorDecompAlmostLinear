module

public import MinorDecomp.Lean.ML45Bridge
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.5 in the form of a stage

The stage spec of Main Lemma 4.5 (`ml45Spec`, `MainLemmaSpecs.lean`) gives the store, `k`, `s`,
`capN` and a scratch area of `R` zero words, each with one credit. The program `tangleUnbrMain`
(`TangleUnbrAlgoMain.lean`) needs a shared array of `capVG` zero words for the marks of the
vertices of `G`, and a tank of `tangleUnbrMainSpace` words. The program `ml45Wrap` puts the shared
array at the start of the scratch area, with `capVG = capN` words (all arrays of the store have
`capN` slots), and gives the rest of the scratch area to `tangleUnbrMain` as its tank.

The time of `tangleUnbrMain` is `2·10^{12} s^{67k} (‖G‖ + 1) + 100 nodeNext + 200`
(`tangleUnbrMainCost_le`). The last two terms do not fit in the time bound
`(s+1)^{200(k+1)} (‖G‖ + 1)` of the stage, since the store may have many inactive nodes. So the
wrapper pays `100 capN + 100` steps with the credits of the scratch area, which has more than
`200 (6 capN + 1)` words. All other sizes fit in the time bound by `ml45_sizes_le`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState HGraph

/-- The stride and `2k` are at most `(s+8)^{16k+30} (N + 1)`. -/
lemma ml45_geom_le {s k N : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    (s + (k - 1) + 4) * connChipSeedStride s (k - 1) (2 * k) ≤
        (s + 8) ^ (16 * k + 30) * (N + 1) ∧
      2 * k ≤ (s + 8) ^ (16 * k + 30) * (N + 1) := by
  have hst := ml45_stride_le (s := s) (kB := k - 1) (r := 2 * k) (by wr_omega) (by wr_omega)
  have hk' : 8 * (k - 1 + 1) + 12 = 8 * k + 12 := by wr_omega
  rw [hk'] at hst
  have pm : ∀ {a c : ℕ}, a ≤ c → (s + 8) ^ a ≤ (s + 8) ^ c :=
    fun h => Nat.pow_le_pow_right (by wr_omega) h
  have hN : (s + 8) ^ (16 * k + 30) ≤ (s + 8) ^ (16 * k + 30) * (N + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have h2 : s + (k - 1) + 4 ≤ (s + 8) ^ 2 := by wr_nlinarith
  constructor
  · calc (s + (k - 1) + 4) * connChipSeedStride s (k - 1) (2 * k)
        ≤ (s + 8) ^ 2 * (s + 8) ^ (8 * k + 12) := Nat.mul_le_mul h2 hst
      _ = (s + 8) ^ (8 * k + 14) := by rw [← pow_add]; congr 1; wr_omega
      _ ≤ (s + 8) ^ (16 * k + 30) := pm (by wr_omega)
      _ ≤ _ := hN
  · have h1 : 2 * k ≤ (s + 8) ^ 2 := by wr_nlinarith
    exact (h1.trans (pm (by wr_omega))).trans hN

/-- The scratch area of the stage, cut into the shared array of `capN` words, `P` credits to pay
steps, and the tank of `Rt` words of `tangleUnbrMain`. The cells of the paid credits go to the
garbage. -/
lemma ml45_tank_split (sc capN P Rt R : ℕ) (hR : capN + (P + Rt) = R) :
    Assn.tank sc R ≤ Assn.list sc (List.replicate capN 0) * $ (P : ℤ) *
      Assn.tank (sc + capN) Rt * Assn.gc := by
  subst hR
  calc Assn.tank sc (capN + (P + Rt))
      ≤ Assn.list sc (List.replicate capN 0) * Assn.tank (sc + capN) (P + Rt) * Assn.gc :=
        Assn.tank_take sc capN (P + Rt)
    _ ≤ Assn.list sc (List.replicate capN 0) *
          ($ (P : ℤ) * Assn.tank (sc + capN) Rt * Assn.gc) * Assn.gc :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.tank_pay _ P Rt)) le_rfl
    _ = Assn.list sc (List.replicate capN 0) * $ (P : ℤ) * Assn.tank (sc + capN) Rt *
          (Assn.gc * Assn.gc) := by ac_rfl
    _ = _ := by rw [Assn.gc_mul_gc]

/-- **The stage of Main Lemma 4.5.** The shared array of marks is the first `capN` words of the
scratch area, and the tank of `tangleUnbrMain` (`mainP`) starts after it. -/
wram_def ml45Wrap (mainP : ℕ) (descP, k, s, capN, sc, R) {
  workP := sc + capN
  z := mainP(descP, sc, s, k, workP)
  return 0
}

set_option maxHeartbeats 2000000 in
/-- **Main Lemma 4.5 as a stage**: `ml45Wrap` meets the stage spec `ml45Spec` with the constant
`200`, given `tangleUnbrMain`. -/
theorem ml45Wrap_meets {w : ℕ} {p : Program} {f mainP : ℕ}
    (hp : p.procs[f]? = some (ml45Wrap mainP))
    (hmain : 1 < 2 ^ w →
      Meets w p mainP
        ((tangleUnbrMainSpec w).withCost fun I _ => tangleUnbrMainCost I.S0 I.s I.k)) :
    Meets w p f ((ml45Spec w 200).withCost fun x _ => ml45Bound 200 x) := by
  sep_enter ⟨G, L, k, s, S, M, R⟩ with hk h3 hks hmix hAd hU hcap hBM hBR hsc
  have hw : 1 < 2 ^ w := by have := hcap.wN; wr_omega
  have hmM := hmain hw
  clear hmain
  obtain ⟨hVA, hMix0, hOne0, hUnbr, hAdh0⟩ := mixedOut_mainPre hmix
  have hNN : S.nodeNext ≤ S.capN := hVA.1.nodeNext_le
  have hcs : S.capSum = 6 * S.capN := hU.capSum_eq
  have hUV : S.hg.capV = S.capN := hU.2.2.1
  have hWork := ml45_refineWork_le hVA hk hks hAdh0
  have hCaps := ml45_refCaps_le S s k
  have hSpace := ml45_collectRemSpace_le hVA hk hks hAdh0
  have hSizes := ml45_sizes_le (N := G.size) hk hks
  have hcost := tangleUnbrMainCost_le hVA hk hks hAdh0
  obtain ⟨hGeom, h2k⟩ := ml45_geom_le (N := G.size) hk hks
  have hE3 : mainRefCapE S = 3 * mainRefCapN S := rfl
  have hI2 : mainRefCapI S k = 2 * mainRefCapA S k + mainRefSizeSum S := rfl
  have hGr : mainRefGrowthBound S s k = mainRefCapV S s k + mainRefCapE S + mainRefCapI S k := rfl
  have hBe : ml45Bound 200 ⟨G, L, k, s, S, M, R⟩ = (s + 1) ^ (200 * (k + 1)) * (G.size + 1) := rfl
  generalize ml45Bound 200 ⟨G, L, k, s, S, M, R⟩ = B at hBM hBR hBe ⊢
  generalize 2000000000000 * s ^ (67 * k) * (G.size + 1) = Y at hWork hSizes hcost
  generalize (s + 8) ^ (16 * k + 30) * (G.size + 1) = Z at hSpace hSizes hGeom h2k
  have hVDeg : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 ≤ S.hg.numEdges :=
    fun lv hlv => hVA.1.hg_valid.vDeg_le_numEdges hlv
  have hOk : TangleUnbrMainOk w ⟨L, G, S, s, k, S.capN, sc,
      R - S.capN - (100 * S.capN + 100)⟩ (sc + S.capN) :=
    { hVA0 := hVA
      hk1 := hk
      hks := hks
      hMix0 := hMix0
      hOne0 := hOne0
      hUnbr := hUnbr
      hAdh0 := hAdh0
      hCapV := by have := hcap.vCap; dsimp only; wr_omega
      hCapN := by have := hcap.nCap; dsimp only; wr_omega
      hCapTE := by have := hcap.teCap; dsimp only; wr_omega
      hCapA := by have := hcap.aCap; dsimp only; wr_omega
      hCapE := by have := hcap.eCap; dsimp only; wr_omega
      hCapI := by have := hcap.iCap; dsimp only; wr_omega
      hNumE := by have := hcap.wNum; dsimp only; wr_omega
      hTotI := by have := hcap.wTot; dsimp only; wr_omega
      hVDeg := fun lv hlv => by have := hVDeg lv hlv; have := hcap.wNum; dsimp only; wr_omega
      h2TE := by have := hcap.teCap; have := hcap.wTE; dsimp only; wr_omega
      hCapVG := by dsimp only; wr_omega
      hAddrs0 := hAd
      hTankLen := by unfold tangleUnbrMainSpace; dsimp only; wr_omega
      hWorkAddr := by dsimp only; wr_omega
      hGeomFit := by have := hcap.wM; dsimp only; wr_omega
      h2kW := by have := hcap.wM; dsimp only; wr_omega
      h28 := by have := hcap.wM; wr_omega
      hGmW := by dsimp only; wr_omega }
  have hRsum : S.capN + ((100 * S.capN + 100) + (R - S.capN - (100 * S.capN + 100))) = R := by
    wr_omega
  sep_apply (ml45_tank_split sc S.capN (100 * S.capN + 100) _ R hRsum)
  sep_step
  subst_vars
  sep_step from (⟨L, G, S, s, k, S.capN, sc, R - S.capN - (100 * S.capN + 100)⟩ : TangleUnbrMainIn)
  have hsa : SAPre G k S' := mainPost_sAPre h_1
  have hres : DwRes L w S (ml45Bound 200 ⟨G, L, k, s, S, M, R⟩) S' :=
    h_2.mono (by rw [hGr, hE3, hI2]; dsimp only [ml45Bound]; wr_omega)
  sep_run

end MinorDecomp
