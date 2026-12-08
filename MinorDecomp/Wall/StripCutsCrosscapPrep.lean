module

public import MinorDecomp.Wall.StripCutsCrosscapLabels
public import MinorDecomp.Wall.FlatTransAlgoJumpElimPasses
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Specification for `flatPrepareInnerLabels`

Proves that the **existing** planar Word-RAM procedure `flatPrepareInnerLabels`
(`MinorDecomp/Wall/FlatTransAlgoJumpElimPasses.lean`) also meets
`ccStripPrepareInnerLabelsSpec` for any `CrosscapOrthTransData` without modification,
by delegating directly to `flatPrepareInnerLabels_meets_core`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Ghost input bundle for `flatPrepareInnerLabels` in the crosscap case. -/
structure CcFlatPrepInput where
  S : Society
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  arcChoice : Fin R.cells.length → Bool
  s : ℕ
  hs : 0 < s
  C : Fin s → Cycle
  hN : T.IsNest hR C
  P : Transaction
  X : List ℕ
  Y : List ℕ
  D : CrosscapOrthTransData T hR arcChoice hs hN P X Y P.paths.length

/-- Crosscap specification for the existing `flatPrepareInnerLabels` Word-RAM procedure. -/
def ccStripPrepareInnerLabelsSpec (w : ℕ) : Spec CcFlatPrepInput where
  pre := fun x =>
    (flatPrepareInnerLabelsCoreSpec w x.S.graph.n x.P ⟨List.ofFn x.D.pO⟩
      x.X (x.C ⟨0, x.hs⟩).verts x.D.ccStripInnerColumnLabels
      (x.S.IsValid ∧ IsCrosscapWithSegments x.S x.P x.X x.Y)).pre ()
  post := fun x =>
    (flatPrepareInnerLabelsCoreSpec w x.S.graph.n x.P ⟨List.ofFn x.D.pO⟩
      x.X (x.C ⟨0, x.hs⟩).verts x.D.ccStripInnerColumnLabels
      (x.S.IsValid ∧ IsCrosscapWithSegments x.S x.P x.X x.Y)).post ()

end

public section

private lemma ccPrep_path_first_mem' {Q : Path} (h : Q.verts ≠ []) : Q.first ∈ Q.verts := by
  cases hv : Q.verts with
  | nil => exact (h hv).elim
  | cons _ _ => simp [Path.first, hv]

/-- The **existing** `flatPrepareInnerLabels` Word-RAM procedure also meets
`ccStripPrepareInnerLabelsSpec` for crosscap transactions without modification. -/
theorem ccStripPrepareInnerLabels_meets {w : ℕ} {prog : Program}
    {f markRingP orientTxP prepRingP readWitP alignRingP buildLabP : ℕ}
    (hp : prog.procs[f]? = some (flatPrepareInnerLabels markRingP orientTxP prepRingP readWitP alignRingP buildLabP))
    (hmark : Meets w prog markRingP ((flatMarkRingSpec w).withCost fun x _ => 14 * x.1.length + 50 * x.2.length + 80))
    (horient : Meets w prog orientTxP ((flatOrientTransactionSpec w).withCost fun x _ => 300 * x.1.encode.length + 50))
    (hprep : Meets w prog prepRingP ((flatPrepareRingSpec w).withCost fun x _ =>
      14 * x.2.2.1.length + 50 * x.2.1.length + 600 * x.1.encode.length + 180))
    (hwit : Meets w prog readWitP ((flatReadAlignWitnessesSpec w).withCost fun x _ =>
      14 * x.2.1.length + 50 * x.1.encode.length + 450))
    (halign : Meets w prog alignRingP ((flatAlignRingSpec w).withCost fun x _ => 300 * x.1.length + 350))
    (hbuild : Meets w prog buildLabP ((flatBuildColumnLabelsSpec w).withCost fun (P, ring, old, _, _) _ =>
      40 * old.length + 60 * ring.length + 500 * P.encode.length + 300)) :
    Meets w prog f ((ccStripPrepareInnerLabelsSpec w).withCost fun x _ =>
      flatPrepCost x.S.graph.n x.X.length (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length) := by
  refine ⟨_, hp, fun x args => ?_⟩
  let r0 : Fin x.s := ⟨0, x.hs⟩
  let Qtx : Transaction := ⟨List.ofFn x.D.pO⟩
  have hhyp : FlatPrepCoreHyp x.S.graph.n x.P Qtx x.X (x.C r0).verts
      ((x.D.ringCyc r0).verts.rotate (x.D.rot r0)) x.D.ccStripInnerColumnLabels
      (x.D.ccStripContactBounds r0) (x.S.IsValid ∧ IsCrosscapWithSegments x.S x.P x.X x.Y) :=
    ⟨by simp [Qtx], fun ⟨hS, hC⟩ hw3 => by
      have hQ0 : Qtx.paths.getD 0 ⟨[], []⟩ = x.D.pO ⟨0, by wr_omega⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp [Qtx]; wr_omega)]; simp [Qtx]
      have hQ1 : Qtx.paths.getD 1 ⟨[], []⟩ = x.D.pO ⟨1, by wr_omega⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp [Qtx]; wr_omega)]; simp [Qtx]
      have hQ2 : Qtx.paths.getD 2 ⟨[], []⟩ = x.D.pO ⟨2, by wr_omega⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp [Qtx]; wr_omega)]; simp [Qtx]
      have hb0 : x.D.ccStripContactBounds r0 0 =
          (x.D.xLo ⟨0, by wr_omega⟩ r0, x.D.xHi ⟨0, by wr_omega⟩ r0 + 1, x.D.yLo ⟨0, by wr_omega⟩ r0, x.D.yHi ⟨0, by wr_omega⟩ r0 + 1) := by
        simp [CrosscapOrthTransData.ccStripContactBounds, show 0 < x.P.paths.length by wr_omega]
      have hb1 : x.D.ccStripContactBounds r0 1 =
          (x.D.xLo ⟨1, by wr_omega⟩ r0, x.D.xHi ⟨1, by wr_omega⟩ r0 + 1, x.D.yLo ⟨1, by wr_omega⟩ r0, x.D.yHi ⟨1, by wr_omega⟩ r0 + 1) := by
        simp [CrosscapOrthTransData.ccStripContactBounds, show 1 < x.P.paths.length by wr_omega]
      have hb2 : x.D.ccStripContactBounds r0 2 =
          (x.D.xLo ⟨2, by wr_omega⟩ r0, x.D.xHi ⟨2, by wr_omega⟩ r0 + 1, x.D.yLo ⟨2, by wr_omega⟩ r0, x.D.yHi ⟨2, by wr_omega⟩ r0 + 1) := by
        simp [CrosscapOrthTransData.ccStripContactBounds, show 2 < x.P.paths.length by wr_omega]
      have hinner : flatLabelTransactionPrefix Qtx (List.replicate x.S.graph.n 0)
          (x.D.ccStripContactBounds r0) Qtx.paths.length = x.D.ccStripInnerPathLabels := by
        simp only [Qtx, List.length_ofFn, CrosscapOrthTransData.ccStripInnerPathLabels]; rfl
      refine ⟨fun v hv => hS.2.2 v (isSegmentList_subset hC.2.2.1 v hv),
        fun v hv => (x.hN.grounded r0).1.2.2.2.2.1 v hv,
        fun Q hQ => ⟨(hC.1.1 Q hQ).1.1, (hC.1.1 Q hQ).1.2.2.2.1 _ (ccPrep_path_first_mem' (hC.1.1 Q hQ).1.1)⟩,
        fun marksX hlen hiff => ccPrep_orient_tx_eq_pO x.D hC marksX hlen hiff,
        fun i hi => by
          have hiw : i < x.P.paths.length := by simpa only [Qtx, List.length_ofFn] using hi
          dsimp only
          simp only [Qtx, List.getElem_ofFn, CrosscapOrthTransData.ccStripContactBounds, hiw, ↓reduceDIte]
          have hord := x.D.hxy_ord ⟨i, hiw⟩ r0
          refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega,
            fun v hv => (x.D.hpO_path ⟨i, hiw⟩).1.2.2.2.1 v hv, ?_⟩
          intro j hj
          rw [List.getD_eq_getElem _ _ hj, x.D.hxy_mem_C ⟨i, hiw⟩ r0 j hj]; wr_omega,
        ccPrep_ring0_rot_or_rev_aligned x.D hw3,
        by simp only [hQ0, hQ1, hQ2, hb0, hb1, hb2]; exact ccPrep_align_ring0_witnesses x.D hw3,
        fun v hv => (x.hN.grounded r0).1.2.2.2.2.1 v ((x.D.hringCyc_verts r0 v).mp (List.mem_rotate.mp hv)),
        by rw [hinner]; exact x.D.ccStripInnerPathLabels_length,
        by rw [hinner]; rfl⟩⟩
  exact flatPrep_tri_of_unit_meets x args hp le_rfl (fun _ => le_rfl)
    (flatPrepareInnerLabels_meets_core hp hmark horient hprep hwit halign hbuild hhyp)

end

end MinorDecomp.Wall
