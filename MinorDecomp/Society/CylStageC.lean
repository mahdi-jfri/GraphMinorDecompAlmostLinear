module

public import MinorDecomp.Society.CylStages
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Non-rural Stage C (`Lift_1` and `Lift_2`) for Lemma 8.1 (`Cylinder`)

This file implements and verifies the final non-rural lift stage of **Lemma 8.1 (`Cylinder`)**
(`lem:promised-cylinder`) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

1. `cylMainMissC1`: `Lift_1 : T → J_σ → J` via `cylRunLift(3, 3 * u + 7, ...)`.
2. `cylMainMissC`: calls `cylMainMissC1` followed by `Lift_2 : J → G_π → G` via
   `cylRunLift(6 * u + 15, 3 * u + 15, ...)`, assembling a depth-`(18 * u + 4)` cylindrical
   rendition of `(G, Ω)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Section 1: Stage C1 (`Lift_1`: `T → J_σ → J`) -/

/-- First half of Stage C: lift the cylindrical rendition `R_T` of `(T, Ω_T)` back through the
torso `T → J_σ → J` via `cylRunLift(3, 3 * u + 7, ...)`. -/
wram_def cylMainMissC1 (runLiftP : ℕ) (u, infoPtr, hpB2) {
  inv2Ptr := mem[infoPtr + 6]
  hdr2Ptr := mem[infoPtr + 7]
  rtPtr := mem[infoPtr + 8]
  d1 := 3 * u + 7
  hp1 := runLiftP(3, d1, hdr2Ptr, rtPtr, inv2Ptr, hpB2)
  return hp1
}

/-- Bundled input state for `cylMainMissC1`. -/
structure CylMissC1Input where
  u : ℕ
  hpA2 : ℕ
  hpB1 : ℕ
  hpB2 : ℕ
  rtPtr : ℕ
  J : Graph
  Ω1 : List ℕ
  B_bag : Finset ℕ
  M_B : List ℕ
  outB1 : CylB1Out
  pad : ℕ
  R_T : Rendition
  r : ℕ

/-- Input size for `Lift_1` (`T → J_σ → J`). -/
def CylMissC1Input.liftInSz (x : CylMissC1Input) : ℕ :=
  x.J.size + x.outB1.T.size + x.R_T.encode.length + x.outB1.numC

/-- Pure validity predicate on `CylMissC1Input`. -/
def CylMissC1Input.Valid (w C_disk : ℕ) (x : CylMissC1Input) : Prop :=
  let σ : ℕ → ℕ := fun v => (buildPermArr x.M_B x.J.n).getD v 0
  let J2 := relabelGraph σ x.J
  let Ω2 := x.Ω1.map σ
  let nB := buildPermCount x.M_B x.J.n
  let L1 := liftTimeConst C_disk 3 * (x.liftInSz + 1)
  4 ≤ x.u ∧ (Society.mk x.J x.Ω1).IsValid ∧
  x.M_B.length = x.J.n ∧ Wram.markSet x.M_B = (x.B_bag : Set ℕ) ∧
  DiskBagGuarantees ⟨x.J, x.Ω1⟩ x.B_bag ∧ (Society.mk x.J x.Ω1).HasProperCross ∧
  CylTorsoProps nB J2 Ω2 x.outB1.T x.outB1.numC x.outB1.L x.outB1.N ∧
  x.outB1.T.m ≤ x.J.m + 9 * x.J.n ∧
  x.hpA2 + cylRelabelSocSpace x.J.n x.J.m x.Ω1.length + 10 ≤ x.outB1.hBk ∧
  x.outB1.hpT = x.outB1.hBk + 5 + ((x.J.m + 9 * x.J.n) + (x.J.m + 9 * x.J.n)) + nB +
    (x.J.m + 9 * x.J.n) + (1 + x.outB1.numC + start x.outB1.N x.outB1.numC) +
    x.J.n + x.J.m + x.outB1.T.m ∧
  x.hpB1 = x.outB1.hpT + (Society.mk (padLoops x.outB1.T Ω2 x.pad) Ω2).encode.length ∧
  x.R_T.IsRendition ⟨x.outB1.T, Ω2⟩ ∧ x.R_T.IsCylindrical ∧
  x.R_T.DepthAtMost ⟨x.outB1.T, Ω2⟩ (cylD x.u) ∧
  x.hpB1 ≤ x.rtPtr ∧ x.rtPtr + x.R_T.encode.length ≤ x.hpB2 ∧
  x.liftInSz + 2 < 2 ^ w ∧
  x.hpB2 + (L1 + L1) + x.r < 2 ^ w ∧
  cylK x.u < 2 ^ w

def cylMainMissC1Spec (w C_disk : ℕ) : Spec CylMissC1Input where
  pre := fun x args => ⨆ (infoPtr : ℕ),
    let nB := buildPermCount x.M_B x.J.n
    let inv2Ptr := x.hpA2 + x.J.n
    let hdr2Ptr := x.hpA2 + cylRelabelSocSpace x.J.n x.J.m x.Ω1.length
    let L1 := liftTimeConst C_disk 3 * (x.liftInSz + 1)
    ⌜args = [x.u, infoPtr, x.hpB2] ∧
      x.Valid w C_disk ∧ infoPtr + 10 < 2 ^ w⌝ *
    (infoPtr + 6 ↦ inv2Ptr) * (infoPtr + 7 ↦ hdr2Ptr) * (infoPtr + 8 ↦ x.rtPtr) *
    cylB1LiveAssn x.hpA2 x.J x.Ω1 x.M_B nB x.pad x.outB1 *
    Assn.block x.hpB1 (x.rtPtr - x.hpB1) *
    Assn.list x.rtPtr x.R_T.encode *
    Assn.block (x.rtPtr + x.R_T.encode.length) (x.hpB2 - (x.rtPtr + x.R_T.encode.length)) *
    Assn.free x.hpB2 ((L1 + L1) + x.r) *
    $ ((152 * L1 + 600 : ℕ) : ℤ)
  post := fun x args v => ⨆ (infoPtr : ℕ) (outPtr : ℕ) (R_out : Rendition),
    let inv2Ptr := x.hpA2 + x.J.n
    let hdr2Ptr := x.hpA2 + cylRelabelSocSpace x.J.n x.J.m x.Ω1.length
    let L1 := liftTimeConst C_disk 3 * (x.liftInSz + 1)
    ⌜args = [x.u, infoPtr, x.hpB2] ∧
      x.hpB2 + 2 ≤ outPtr ∧ v = outPtr + R_out.encode.length ∧
      R_out.encode.length ≤ L1 ∧ v ≤ x.hpB2 + (L1 + L1) ∧
      R_out.IsRendition ⟨x.J, x.Ω1⟩ ∧ R_out.IsCylindrical ∧
      R_out.DepthAtMost ⟨x.J, x.Ω1⟩ (cylD x.u + 2 * (3 / 2) + 6)⌝ *
    (infoPtr + 6 ↦ inv2Ptr) * (infoPtr + 7 ↦ hdr2Ptr) * (infoPtr + 8 ↦ x.rtPtr) *
    Assn.block x.hpA2 (x.hpB2 - x.hpA2) *
    (x.hpB2 ↦ outPtr) * (x.hpB2 + 1 ↦ R_out.encode.length) *
    Assn.block (x.hpB2 + 2) (outPtr - (x.hpB2 + 2)) *
    Assn.list outPtr R_out.encode *
    Assn.free v x.r

section
attribute [local irreducible] cylB1LiveAssn cylTorsoScrAssn cylLiftLiveAssn
  cylRelabelSocSpace liftTimeConst

private lemma cylMissC_d1_fits_aux {w jN jM jEnc om1L spRel2 hBkT tN tM tEnc pLenT nB hpA2 hpT hpB1 rtPtr rtEnc hpB2 spL1 r d1In : ℕ}
    (hD1_lt : d1In + 2 < 2 ^ w)
    (hspRel2 : spRel2 = jN + jN + jEnc + (1 + om1L))
    (h1 : hpA2 + spRel2 + 10 ≤ hBkT)
    (h2 : hpT = hBkT + 5 + ((jM + 9 * jN) + (jM + 9 * jN)) + nB + (jM + 9 * jN) + pLenT + jN + jM + tM)
    (h3 : tN = nB) (h4 : tM ≤ jM + 9 * jN) (h5 : tEnc = 2 + 2 * tM)
    (h6 : hpT ≤ hpB1) (h7 : hpB1 ≤ rtPtr) (h8 : rtPtr + rtEnc ≤ hpB2)
    (h9 : hpB2 + spL1 + r < 2 ^ w) :
    d1In + 2 < 2 ^ w ∧
    hpA2 + spRel2 + 10 < 2 ^ w ∧
    hpA2 + jN + jN + jEnc < 2 ^ w ∧
    hBkT + 3 + tEnc < 2 ^ w ∧
    hpA2 + jN + jN + jEnc + (1 + om1L) < 2 ^ w ∧
    hBkT + 5 + ((jM + 9 * jN) + (jM + 9 * jN)) + nB + (jM + 9 * jN) + pLenT < 2 ^ w ∧
    hBkT + 5 + ((jM + 9 * jN) + (jM + 9 * jN)) + nB + (jM + 9 * jN) + pLenT + jN < 2 ^ w ∧
    hBkT + 5 + ((jM + 9 * jN) + (jM + 9 * jN)) + tN < 2 ^ w ∧
    hBkT + 5 + ((jM + 9 * jN) + (jM + 9 * jN)) + nB + (jM + 9 * jN) + pLenT + jN + jM < 2 ^ w ∧
    hBkT + 5 + ((jM + 9 * jN) + (jM + 9 * jN)) + nB + tM < 2 ^ w ∧
    hBkT + 5 + ((jM + 9 * jN) + (jM + 9 * jN)) + nB + (jM + 9 * jN) + pLenT + jN + jM + tM < 2 ^ w ∧
    rtPtr + rtEnc < 2 ^ w := by
  wr_omega

private lemma cylMissC_col_b1 {hpA2 hpT hpB1 hBkT nB numCT pad : ℕ}
    {J T : Graph} {Ω1 M_B LT : List ℕ} {NT : ℕ → List ℕ} {ptrs1 : LiftPtrs}
    (h1 : hpA2 + cylRelabelSocSpace J.n J.m Ω1.length + 10 ≤ hBkT)
    (hTm : T.m ≤ J.m + 9 * J.n) (hL : LT.length = J.n) (hTn : T.n = nB) (hnB : nB ≤ J.n)
    (hOE : (Wram.inducedOrigE (relabelGraph (fun x => (buildPermArr M_B J.n).getD x 0) J)
      (cylPrefixMarks nB (relabelGraph (fun x => (buildPermArr M_B J.n).getD x 0) J).n)).length ≤ T.m)
    (hTeq : T = compactGraph (Wram.inducedGraph (relabelGraph (fun x => (buildPermArr M_B J.n).getD x 0) J)
      (cylPrefixMarks nB (relabelGraph (fun x => (buildPermArr M_B J.n).getD x 0) J).n)) numCT NT id (torsoRep NT))
    (hhpT : hpT = hBkT + 5 + ((J.m + 9 * J.n) + (J.m + 9 * J.n)) + nB + (J.m + 9 * J.n) +
      (1 + numCT + start NT numCT) + J.n + J.m + T.m)
    (hhpB1 : hpB1 = hpT + (Society.mk (padLoops T (Ω1.map fun x => (buildPermArr M_B J.n).getD x 0) pad)
      (Ω1.map fun x => (buildPermArr M_B J.n).getD x 0)).encode.length) :
    let P2 := buildPermArr M_B J.n
    let Q2 := buildInvArr M_B J.n
    let σ : ℕ → ℕ := fun x => P2.getD x 0
    let J2 := relabelGraph σ J
    let Ω2 := Ω1.map σ
    let C_B := Wram.inducedGraph J2 (cylPrefixMarks nB J2.n)
    let origET := Wram.inducedOrigE J2 (cylPrefixMarks nB J2.n)
    let hdr2Ptr := hpA2 + cylRelabelSocSpace J.n J.m Ω1.length
    let capET := J2.m + 9 * J2.n
    let ovjPtrT := hBkT + 5 + (capET + capET)
    let oejPtrT := ovjPtrT + C_B.n
    let hpEndT := oejPtrT + capET
    let pLenT := 1 + numCT + start NT numCT
    Assn.list hpA2 P2 * Assn.list (hpA2 + J.n) Q2 * Assn.list (hpA2 + J.n + J.n) J2.encode *
    Assn.list (hpA2 + J.n + J.n + J.encode.length) (encList Ω2) * Assn.list hdr2Ptr ptrs1.toList *
    cylTorsoScrAssn (hdr2Ptr + 10) hBkT hBkT T.encode.length ovjPtrT oejPtrT capET T.m *
    Assn.list (hBkT + 3) T.encode *
    cylLiftLiveAssn hpEndT pLenT J2.n J2.m ovjPtrT oejPtrT
      (cylPortsList numCT NT) (cylOwnerVG LT numCT) (cylOwnerVJ C_B.n numCT NT (torsoRep NT))
      (cylOwnerEG J2 LT numCT) (cylOwnerEJ C_B.m numCT (torsoRep NT)) (cylBaseJtoG origET T.m) *
    Assn.list hpT (Society.mk (padLoops T Ω2 pad) Ω2).encode ≤
    Assn.block hpA2 (hpB1 - hpA2) := by
  intro P2 Q2 σ J2 Ω2 C_B origET hdr2Ptr capET ovjPtrT oejPtrT hpEndT pLenT
  have hJ2n : J2.n = J.n := relabelGraph_n σ J
  have hJ2m : J2.m = J.m := relabelGraph_m σ J
  have hCBn : C_B.n = nB := inducedGraph_cylPrefixMarks_n (hJ2n.symm ▸ hnB)
  have hrel := cylRelabelSoc_collapse (dst := hpA2) (G := J) (Ω := Ω1) (M_R := M_B)
  have hovj_len : (cylOwnerVJ C_B.n numCT NT (torsoRep NT)).length = T.n := by
    rw [cylOwnerVJ_torso, List.length_replicate, hCBn, hTn]
  have hoej_len : (cylOwnerEJ C_B.m numCT (torsoRep NT)).length = T.m := by
    rw [hTeq, length_cylOwnerEJ C_B numCT (torsoRep NT)]
    exact (cylEdgeOff_eq_length C_B NT id (torsoRep NT) numCT).symm
  have hTenc : T.encode.length = 2 + (T.m + T.m) := by rw [graph_encode_length T]; ring
  have hcs0 := cylTorso_collapse (hp := hdr2Ptr + 10) (hBk := hBkT) (stPtr := hBkT)
    (ovjPtr := ovjPtrT) (oejPtr := oejPtrT) (capE := capET) (hpEnd := hpEndT)
    (gN := J2.n) (gM := J2.m) (pLen := pLenT) (T := T)
    (ports := cylPortsList numCT NT) (ovg := cylOwnerVG LT numCT)
    (ovj := cylOwnerVJ C_B.n numCT NT (torsoRep NT))
    (oeg := cylOwnerEG J2 LT numCT) (oej := cylOwnerEJ C_B.m numCT (torsoRep NT))
    (base := cylBaseJtoG origET T.m)
    h1 (by wr_omega) (by wr_omega) (by dsimp only [oejPtrT]; rw [hTn, hCBn]) rfl (by wr_omega)
    (length_cylPortsList_enc numCT NT) (by simp [cylOwnerVG, hL, hJ2n]) hovj_len
    (by simp [cylOwnerEG]) hoej_len (Wram.length_padList hOE)
  have hEnd_eq : hpEndT + pLenT + J2.n + J2.m + T.m = hpT := by
    dsimp only [hpEndT, oejPtrT, ovjPtrT, capET, pLenT]; rw [hhpT, hJ2n, hJ2m, hCBn]
  have hcs : cylTorsoScrAssn (hdr2Ptr + 10) hBkT hBkT T.encode.length ovjPtrT oejPtrT capET T.m *
      Assn.list (hBkT + 3) T.encode *
      cylLiftLiveAssn hpEndT pLenT J2.n J2.m ovjPtrT oejPtrT
        (cylPortsList numCT NT) (cylOwnerVG LT numCT) (cylOwnerVJ C_B.n numCT NT (torsoRep NT))
        (cylOwnerEG J2 LT numCT) (cylOwnerEJ C_B.m numCT (torsoRep NT)) (cylBaseJtoG origET T.m) ≤
      Assn.block (hdr2Ptr + 10) (hpT - (hdr2Ptr + 10)) := by simpa only [hEnd_eq] using hcs0
  have hpt1 : Assn.list hdr2Ptr ptrs1.toList ≤ Assn.block hdr2Ptr 10 := Assn.list_le_block rfl
  change hpB1 = hpT + (Society.mk (padLoops T Ω2 pad) Ω2).encode.length at hhpB1
  calc _ = (Assn.list hpA2 P2 * Assn.list (hpA2 + J.n) Q2 * Assn.list (hpA2 + J.n + J.n) J2.encode *
            Assn.list (hpA2 + J.n + J.n + J.encode.length) (encList Ω2)) * Assn.list hdr2Ptr ptrs1.toList *
            (cylTorsoScrAssn (hdr2Ptr + 10) hBkT hBkT T.encode.length ovjPtrT oejPtrT capET T.m *
             Assn.list (hBkT + 3) T.encode *
             cylLiftLiveAssn hpEndT pLenT J2.n J2.m ovjPtrT oejPtrT
              (cylPortsList numCT NT) (cylOwnerVG LT numCT) (cylOwnerVJ C_B.n numCT NT (torsoRep NT))
              (cylOwnerEG J2 LT numCT) (cylOwnerEJ C_B.m numCT (torsoRep NT)) (cylBaseJtoG origET T.m)) *
            Assn.list hpT (Society.mk (padLoops T Ω2 pad) Ω2).encode := by ac_rfl
    _ ≤ Assn.block hpA2 (cylRelabelSocSpace J.n J.m Ω1.length) *
            Assn.block hdr2Ptr 10 * Assn.block (hdr2Ptr + 10) (hpT - (hdr2Ptr + 10)) *
            Assn.block hpT (Society.mk (padLoops T Ω2 pad) Ω2).encode.length :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hrel hpt1) hcs)
            (Assn.list_le_block rfl)
    _ = Assn.block hpA2 (hpB1 - hpA2) := by
        rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega)]
        exact congrArg (Assn.block hpA2) (by wr_omega)

private lemma cylMissC_col_rt {hpA2 hpB1 rtPtr hpB2 : ℕ} {R_T : Rendition}
    (h1 : hpA2 ≤ hpB1) (h2 : hpB1 ≤ rtPtr) (h3 : rtPtr + R_T.encode.length ≤ hpB2) :
    Assn.block hpA2 (hpB1 - hpA2) *
    Assn.block hpB1 (rtPtr - hpB1) * Assn.list rtPtr R_T.encode *
    Assn.block (rtPtr + R_T.encode.length) (hpB2 - (rtPtr + R_T.encode.length)) ≤
    Assn.block hpA2 (hpB2 - hpA2) := by
  calc _ ≤ Assn.block hpA2 (hpB1 - hpA2) * Assn.block hpB1 (rtPtr - hpB1) *
            Assn.block rtPtr R_T.encode.length *
            Assn.block (rtPtr + R_T.encode.length) (hpB2 - (rtPtr + R_T.encode.length)) :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl le_rfl) (Assn.list_le_block rfl))
            le_rfl
    _ = Assn.block hpA2 (hpB2 - hpA2) := by
        rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega)]
        exact congrArg (Assn.block hpA2) (by wr_omega)

theorem cylMainMissC1_meets {w C_disk : ℕ} {p : Program} {f runLiftP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMainMissC1 runLiftP))
    (hlift : Meets w p runLiftP (cylRunLiftSpec w C_disk)) :
    Meets w p f (cylMainMissC1Spec w C_disk) := by
  sep_enter x with hVal hinfoFit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylMainMissC1Spec w C_disk).post x [x.u, infoPtr, x.hpB2] o.value) = postFn
  obtain ⟨hu, hSJ, hMB_len, hMB_set, hBagB, hJcross, hTProps, hTm_cap,
    hhBkT, hhpT, hhpB1, hRT_rend, hRT_cyl, hRT_dep, hrt1, hrt2, hD1_lt, hhpFit, hkW⟩ := hVal
  wr_set P2 := buildPermArr x.M_B x.J.n
  wr_set Q2 := buildInvArr x.M_B x.J.n
  wr_set σ : ℕ → ℕ := fun v => P2.getD v 0
  wr_set nB := buildPermCount x.M_B x.J.n
  wr_set J2 := relabelGraph σ x.J
  wr_set Ω2 := x.Ω1.map σ
  obtain ⟨_, _, hnB_le, hσ, hM2_iff, _, _⟩ := buildPerm_isVertPerm x.M_B x.J.n
  have hSJ2 : (Society.mk J2 Ω2).IsValid := relabelSociety_isValid hSJ hσ
  have hB_iff : ∀ v < x.J.n, v ∈ x.B_bag ↔ σ v < nB := fun v hv => by
    have h1 := Set.ext_iff.mp hMB_set v
    simp only [Wram.markSet, hMB_len, Set.mem_ofPred_eq, Finset.mem_coe] at h1
    rw [← h1, and_iff_right hv]; exact hM2_iff v hv
  have hLinked_J2 : IsLinkedBag J2 Ω2.toFinset (Finset.range nB) 4 :=
    cyl_relabel_isLinkedBag hSJ.1 hσ hnB_le hB_iff hBagB.1
  obtain ⟨portsT, PJ2, PT, AJ2, AT, hportsT_eq, htfT, hcompT, hArrT⟩ := hTProps.edgeAssm
  have hST : (Society.mk x.outB1.T Ω2).IsValid :=
    ⟨hTProps.tValid, hSJ2.2.1, fun v hv => by rw [hTProps.tN]; exact Finset.mem_range.mp (hLinked_J2.1 (List.mem_toFinset.mpr hv))⟩
  have hJ2cross : (Society.mk J2 Ω2).HasProperCross :=
    (relabelSociety_hasProperCross_iff hSJ hσ).mpr hJcross
  have hTcross : (Society.mk x.outB1.T Ω2).HasProperCross :=
    cyl_hasProperCross_of_exchange hSJ2 hST AJ2 AT htfT hLinked_J2.1 hJ2cross
  have hTnoOrd : ¬ (Society.mk x.outB1.T Ω2).HasOrdinaryRendition :=
    fun hord => (lemma_8_3_iff hST).mp hord hTcross
  let C_B := Wram.inducedGraph J2 (cylPrefixMarks nB J2.n)
  let origET := Wram.inducedOrigE J2 (cylPrefixMarks nB J2.n)
  let D1 : LiftInputData :=
    ⟨J2, x.outB1.T, C_B, Ω2, Finset.range nB, x.outB1.numC, 3, cylD x.u, portsT,
     cylPortsList x.outB1.numC x.outB1.N, PJ2, PT, AJ2, AT,
     cylOwnerVG x.outB1.L x.outB1.numC,
     cylOwnerVJ C_B.n x.outB1.numC x.outB1.N (torsoRep x.outB1.N),
     cylOwnerEG J2 x.outB1.L x.outB1.numC,
     cylOwnerEJ C_B.m x.outB1.numC (torsoRep x.outB1.N),
     cylBaseJtoG origET x.outB1.T.m, x.R_T⟩
  have hD1_valid : D1.IsValid := by
    refine ⟨hSJ2, hST, hLinked_J2.1, fun i => ?_, htfT, hcompT, hTnoOrd, hRT_rend, hRT_cyl, hRT_dep, ?_⟩
    · dsimp only [D1]; rw [hportsT_eq i]; exact le_trans (List.toFinset_card_le _) (hTProps.nLe3 i.1 i.2)
    · exact hArrT (cylD x.u) x.R_T
  have hD1_inSz : D1.inputSize = x.liftInSz := by
    change J2.size + x.outB1.T.size + x.R_T.encode.length + x.outB1.numC = _
    rw [relabelGraph_size σ x.J]; rfl
  wr_set j2Ptr := x.hpA2 + x.J.n + x.J.n
  wr_set om2Ptr := j2Ptr + x.J.encode.length
  wr_set hdr2Ptr := x.hpA2 + cylRelabelSocSpace x.J.n x.J.m x.Ω1.length
  wr_set capET := J2.m + 9 * J2.n
  wr_set ovjPtrT := x.outB1.hBk + 5 + (capET + capET)
  wr_set oejPtrT := ovjPtrT + C_B.n
  wr_set hpEndT := oejPtrT + capET
  wr_set pLenT := 1 + x.outB1.numC + start x.outB1.N x.outB1.numC
  let ptrs1 : LiftPtrs := ⟨j2Ptr, x.outB1.hBk + 3, om2Ptr, hpEndT, hpEndT + pLenT, ovjPtrT,
    hpEndT + pLenT + J2.n, oejPtrT, hpEndT + pLenT + J2.n + J2.m, x.rtPtr⟩
  have hspRel2 : cylRelabelSocSpace x.J.n x.J.m x.Ω1.length =
      x.J.n + x.J.n + x.J.encode.length + (1 + x.Ω1.length) := by
    unfold cylRelabelSocSpace; rw [graph_encode_length]
  have hD1_fits : ptrs1.Fits w hdr2Ptr D1 := by
    have hCBn : C_B.n = nB := inducedGraph_cylPrefixMarks_n (by rw [relabelGraph_n]; exact hnB_le)
    have hJ2n : J2.n = x.J.n := relabelGraph_n σ x.J
    have hJ2m : J2.m = x.J.m := relabelGraph_m σ x.J
    have hJ2enc : J2.encode.length = x.J.encode.length := by rw [graph_encode_length, graph_encode_length, hJ2m]
    have hΩ2len : (encList Ω2).length = 1 + x.Ω1.length := by simp [encList, Ω2]; ring
    have hTenc : x.outB1.T.encode.length = 2 + 2 * x.outB1.T.m := graph_encode_length x.outB1.T
    have hpLen_eq : (encLists (cylPortsList x.outB1.numC x.outB1.N)).length = pLenT :=
      length_cylPortsList_enc x.outB1.numC x.outB1.N
    have hTn_eq : x.outB1.T.n = nB := hTProps.tN
    dsimp only [LiftPtrs.Fits, ptrs1, D1, j2Ptr, om2Ptr, hdr2Ptr, capET, ovjPtrT, oejPtrT, hpEndT, pLenT]
    rw [hD1_inSz, hJ2enc, hΩ2len, hpLen_eq, hJ2n, hJ2m, hCBn]
    exact cylMissC_d1_fits_aux hD1_lt hspRel2 hhBkT hhpT hTn_eq hTm_cap hTenc (by wr_omega) hrt1 hrt2 hhpFit
  have hinv2_lt : x.hpA2 + x.J.n < 2 ^ w := by wr_omega
  have hinv2_fit : x.hpA2 + x.J.n + x.J.n < 2 ^ w := by wr_omega
  have hhdr2_lt : hdr2Ptr < 2 ^ w := by wr_omega
  have hrt_lt : x.rtPtr < 2 ^ w := by wr_omega
  have hd1_lt : 3 * x.u + 7 < 2 ^ w := by unfold cylK at hkW; wr_omega
  have hD1_s : D1.s < 2 ^ w := by dsimp only [D1]; unfold cylK at hkW; wr_omega
  have hhpFit_D1 : x.hpB2 + (liftTimeConst C_disk 3 * (D1.inputSize + 1) +
      liftTimeConst C_disk 3 * (D1.inputSize + 1)) + x.r < 2 ^ w := by
    rw [hD1_inSz]; exact hhpFit
  sep_step; sep_step; sep_step; sep_step -- inv2Ptr, hdr2Ptr, rtPtr, d1
  have hd1_eq : d1 = cylD x.u := by unfold cylD; wr_omega
  subst hd1_eq
  unfold cylB1LiveAssn cylLiftLiveAssn; dsimp only
  sep_apply (congrArg (fun z => Assn.free x.hpB2 ((liftTimeConst C_disk 3 * (z + 1) +
      liftTimeConst C_disk 3 * (z + 1)) + x.r)) hD1_inSz.symm)
  sep_step from (D1, ptrs1, x.J, x.Ω1, P2, Q2, x.r)
    with hrj_lo hRJ_len hRJ_rend hRJ_cyl hRJ_dep hhp1_hi hhp1_eq -- hp1 := runLiftP(...)
  unfold liftInputAssn
  sep_apply (show Assn.list hpEndT (encLists (cylPortsList x.outB1.numC x.outB1.N)) *
      Assn.list (hpEndT + pLenT) (cylOwnerVG x.outB1.L x.outB1.numC) *
      Assn.list ovjPtrT (cylOwnerVJ C_B.n x.outB1.numC x.outB1.N (torsoRep x.outB1.N)) *
      Assn.list (hpEndT + pLenT + J2.n) (cylOwnerEG J2 x.outB1.L x.outB1.numC) *
      Assn.list oejPtrT (cylOwnerEJ C_B.m x.outB1.numC (torsoRep x.outB1.N)) *
      Assn.list (hpEndT + pLenT + J2.n + J2.m) (cylBaseJtoG origET x.outB1.T.m) =
      cylLiftLiveAssn hpEndT pLenT J2.n J2.m ovjPtrT oejPtrT
        (cylPortsList x.outB1.numC x.outB1.N) (cylOwnerVG x.outB1.L x.outB1.numC)
        (cylOwnerVJ C_B.n x.outB1.numC x.outB1.N (torsoRep x.outB1.N))
        (cylOwnerEG J2 x.outB1.L x.outB1.numC) (cylOwnerEJ C_B.m x.outB1.numC (torsoRep x.outB1.N))
        (cylBaseJtoG origET x.outB1.T.m) by unfold cylLiftLiveAssn; rfl)
  sep_apply cylMissC_col_b1 (ptrs1 := ptrs1) hhBkT hTm_cap (by rw [← relabelGraph_n σ x.J]; exact hTProps.lLen)
    hTProps.tN hnB_le hTProps.origE_le hTProps.tEq hhpT hhpB1
  sep_apply cylMissC_col_rt (by wr_omega) hrt1 hrt2
  sep_step -- return hp1
  subst hPost; dsimp only [cylMainMissC1Spec]
  dsimp only [D1] at hRJ_len hRJ_dep hhp1_hi ⊢
  rw [hD1_inSz] at hRJ_len hhp1_hi
  sep_exists infoPtr, outPtr, R_out
  · rw [hD1_inSz]; push_cast; wr_omega

end

/-! ## Section 2: Stage C2 (`Lift_2`: `J → G_π → G`) and Stage C (`cylMainMissC`) -/

/-- Second half of Stage C: lift the cylindrical rendition `R_J` of `(J, Ω')` back through the
component replacement `J → G_π → G` via `cylRunLift(6 * u + 15, 3 * u + 15, ...)`, write the output
`(outPtr, rLen)` to `[h, h + 2)`, and collapse all Stage A/B/C scratch into `[hpD, outPtr)`. -/
wram_def cylMainMissC2 (runLiftP : ℕ) (u, h, infoPtr, hpB2, hp1) {
  rjPtr := mem[hpB2]
  inv1Ptr := mem[infoPtr]
  hdr1Ptr := mem[infoPtr + 1]
  s2 := 6 * u + 15
  d2 := 3 * u + 15
  hp2 := runLiftP(s2, d2, hdr1Ptr, rjPtr, inv1Ptr, hp1)
  outPtr := mem[hp1]
  rLen := mem[hp1 + 1]
  mem[h] := outPtr
  mem[h + 1] := rLen
  return hp2
}

/-- Bundled input state for `cylMainMissC2`. -/
structure CylMissC2Input (m_rm : ℕ → ℕ) where
  u : ℕ
  S : Society
  hpD : ℕ
  hp1 : ℕ
  hpA1 : ℕ
  hpA2 : ℕ
  hpB2 : ℕ
  rjPtr : ℕ
  hpC1 : ℕ
  M_R : List ℕ
  R_bag : Finset ℕ
  outA2 : CylA2Out
  R_J : Rendition
  r : ℕ

/-- Input size for `Lift_2` (`J → G_π → G`). -/
def CylMissC2Input.liftInSz {m_rm : ℕ → ℕ} (x : CylMissC2Input m_rm) : ℕ :=
  x.S.size + x.outA2.J.size + x.R_J.encode.length + x.outA2.numC

/-- Pure validity predicate on `CylMissC2Input`. -/
def CylMissC2Input.Valid {m_rm : ℕ → ℕ} (w C_disk : ℕ) (x : CylMissC2Input m_rm) : Prop :=
  let k := cylK x.u
  let π : ℕ → ℕ := fun v => (buildPermArr x.M_R x.S.graph.n).getD v 0
  let Ω1 := x.S.sites.map π
  let L2 := liftTimeConst C_disk (k - 1) * (x.liftInSz + 1)
  4 ≤ x.u ∧ x.S.IsValid ∧ x.S.HasProperCross ∧
  x.M_R.length = x.S.graph.n ∧ Wram.markSet x.M_R = (x.R_bag : Set ℕ) ∧
  IsLinkedBag x.S.graph x.S.sites.toFinset x.R_bag k ∧
  x.outA2.Valid m_rm x.u x.S x.M_R x.hpA1 x.hpA2 ∧
  x.R_J.IsRendition ⟨x.outA2.J, Ω1⟩ ∧ x.R_J.IsCylindrical ∧
  x.R_J.DepthAtMost ⟨x.outA2.J, Ω1⟩ (3 * x.u + 15) ∧
  x.hpD ≤ x.hp1 ∧ x.hp1 + cylRelabelSocSpace x.S.graph.n x.S.graph.m x.S.sites.length ≤ x.hpA1 ∧
  x.hpA2 ≤ x.hpB2 ∧ x.hpB2 + 2 ≤ x.rjPtr ∧ x.hpC1 = x.rjPtr + x.R_J.encode.length ∧
  x.liftInSz + 2 < 2 ^ w ∧
  x.hpC1 + (L2 + L2) + x.r < 2 ^ w ∧
  k < 2 ^ w

def cylMainMissC2Spec (w C_disk : ℕ) (m_rm : ℕ → ℕ) : Spec (CylMissC2Input m_rm) where
  pre := fun x args => ⨆ (h : ℕ) (infoPtr : ℕ) (v0 : ℕ) (v1 : ℕ) (i6 : ℕ) (i7 : ℕ) (i8 : ℕ) (i9 : ℕ),
    let k := cylK x.u
    let M := cylM m_rm x.u
    let π : ℕ → ℕ := fun v => (buildPermArr x.M_R x.S.graph.n).getD v 0
    let G1 := relabelGraph π x.S.graph
    let nR := buildPermCount x.M_R x.S.graph.n
    let inv1Ptr := x.hp1 + x.S.graph.n
    let g1Ptr := inv1Ptr + x.S.graph.n
    let om1Ptr := g1Ptr + x.S.graph.encode.length
    let L2 := liftTimeConst C_disk (k - 1) * (x.liftInSz + 1)
    ⌜args = [x.u, h, infoPtr, x.hpB2, x.hpC1] ∧
      x.Valid w C_disk ∧ infoPtr + 10 < 2 ^ w⌝ *
    (h ↦ v0) * (h + 1 ↦ v1) *
    (infoPtr ↦ inv1Ptr) * (infoPtr + 1 ↦ x.hpA1) * (infoPtr + 2 ↦ x.outA2.stPtr + 3) *
    (infoPtr + 3 ↦ om1Ptr) * (infoPtr + 4 ↦ M) * (infoPtr + 5 ↦ x.outA2.bPtr) *
    (infoPtr + 6 ↦ i6) * (infoPtr + 7 ↦ i7) * (infoPtr + 8 ↦ i8) * (infoPtr + 9 ↦ i9) *
    cylA1LiveAssn x.hpD x.hp1 x.hpA1 x.S x.M_R *
    cylA2LiveAssn x.hpA1 x.hpA2 g1Ptr om1Ptr G1 nR M x.outA2 *
    Assn.block x.hpA2 (x.hpB2 - x.hpA2) *
    (x.hpB2 ↦ x.rjPtr) * (x.hpB2 + 1 ↦ x.R_J.encode.length) *
    Assn.block (x.hpB2 + 2) (x.rjPtr - (x.hpB2 + 2)) *
    Assn.list x.rjPtr x.R_J.encode *
    Assn.free x.hpC1 ((L2 + L2) + x.r) *
    $ ((152 * L2 + 700 : ℕ) : ℤ)
  post := fun x args v => ⨆ (h : ℕ) (infoPtr : ℕ) (outPtr : ℕ) (R_out : Rendition),
    let k := cylK x.u
    let L2 := liftTimeConst C_disk (k - 1) * (x.liftInSz + 1)
    ⌜args = [x.u, h, infoPtr, x.hpB2, x.hpC1] ∧
      x.hpC1 + 2 ≤ outPtr ∧ v = outPtr + R_out.encode.length ∧
      v ≤ x.hpC1 + (L2 + L2) ∧
      R_out.IsRendition x.S ∧ R_out.IsCylindrical ∧ R_out.DepthAtMost x.S (18 * x.u + 4)⌝ *
    (h ↦ outPtr) * (h + 1 ↦ R_out.encode.length) *
    Assn.block infoPtr 10 *
    Assn.block x.hpD (outPtr - x.hpD) *
    Assn.list outPtr R_out.encode *
    Assn.free v x.r

/-- Stage C of the MISS branch: run `cylMainMissC1` (`Lift_1 : T → J`) followed by
`cylMainMissC2` (`Lift_2 : J → G`) to produce a depth-`(18 * u + 4)` cylindrical rendition of `(G, Ω)`. -/
wram_def cylMainMissC (c1P c2P : ℕ) (u, h, infoPtr, hpB2) {
  hp1 := c1P(u, infoPtr, hpB2)
  hp2 := c2P(u, h, infoPtr, hpB2, hp1)
  return hp2
}

def cylMissCSpace (C_disk k R_rim M N : ℕ) : ℕ :=
  2000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * (R_rim + (M * M + 1) * (N + 1))

def cylMissCCost (C_disk k R_rim M N : ℕ) : ℕ :=
  120000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * (R_rim + (M * M + 1) * (N + 1)) + 1500

/-- Bundled input state for Stage C (`cylMainMissC`), using bundled stage outputs `CylA2Out` and `CylB1Out`. -/
structure CylMissCInput (m_rm : ℕ → ℕ) where
  u : ℕ
  S : Society
  R_rim : ℕ
  hpD : ℕ
  hp1 : ℕ
  hpA1 : ℕ
  hpA2 : ℕ
  hpB1 : ℕ
  hpB2 : ℕ
  rtPtr : ℕ
  M_R : List ℕ
  R_bag : Finset ℕ
  outA2 : CylA2Out
  outB1 : CylB1Out
  pad : ℕ
  R_T : Rendition
  r : ℕ

def CylMissCInput.Valid {m_rm : ℕ → ℕ} (w C_disk : ℕ) (x : CylMissCInput m_rm) : Prop :=
  let k := cylK x.u
  let M := cylM m_rm x.u
  let π : ℕ → ℕ := fun v => (buildPermArr x.M_R x.S.graph.n).getD v 0
  let Ω1 := x.S.sites.map π
  let σ : ℕ → ℕ := fun v => (buildPermArr x.outA2.M_B x.outA2.J.n).getD v 0
  let Ω2 := Ω1.map σ
  4 ≤ x.u ∧ x.S.IsValid ∧ x.S.HasProperCross ∧
  x.M_R.length = x.S.graph.n ∧ Wram.markSet x.M_R = (x.R_bag : Set ℕ) ∧
  IsLinkedBag x.S.graph x.S.sites.toFinset x.R_bag k ∧
  x.outA2.Valid m_rm x.u x.S x.M_R x.hpA1 x.hpA2 ∧
  x.outB1.Valid x.S.size x.outA2.J Ω1 x.outA2.M_B x.hpA2 x.hpB1 ∧
  x.pad = cylPadCount x.outB1.T x.S.size ∧
  x.R_T.IsRendition ⟨x.outB1.T, Ω2⟩ ∧ x.R_T.IsCylindrical ∧
  x.R_T.DepthAtMost ⟨x.outB1.T, Ω2⟩ (cylD x.u) ∧
  x.R_T.encode.length ≤ 700 * (x.R_rim + (M * M + 1) * (x.S.size + 1)) ∧
  x.hpD ≤ x.hp1 ∧ x.hp1 + cylRelabelSocSpace x.S.graph.n x.S.graph.m x.S.sites.length ≤ x.hpA1 ∧
  x.hpB1 ≤ x.rtPtr ∧ x.rtPtr + x.R_T.encode.length ≤ x.hpB2 ∧
  x.hpB2 + cylMissCSpace C_disk k x.R_rim M x.S.size + x.r < 2 ^ w ∧
  k < 2 ^ w

def cylMainMissCSpec (w C_disk : ℕ) (m_rm : ℕ → ℕ) : Spec (CylMissCInput m_rm) where
  pre := fun x args => ⨆ (h : ℕ) (infoPtr : ℕ) (v0 : ℕ) (v1 : ℕ) (i9 : ℕ),
    let k := cylK x.u
    let M := cylM m_rm x.u
    let π : ℕ → ℕ := fun v => (buildPermArr x.M_R x.S.graph.n).getD v 0
    let G1 := relabelGraph π x.S.graph
    let Ω1 := x.S.sites.map π
    let nR := buildPermCount x.M_R x.S.graph.n
    let nB := buildPermCount x.outA2.M_B x.outA2.J.n
    let inv1Ptr := x.hp1 + x.S.graph.n
    let g1Ptr := inv1Ptr + x.S.graph.n
    let om1Ptr := g1Ptr + x.S.graph.encode.length
    let inv2Ptr := x.hpA2 + x.outA2.J.n
    let hdr2Ptr := x.hpA2 + cylRelabelSocSpace x.outA2.J.n x.outA2.J.m Ω1.length
    ⌜args = [x.u, h, infoPtr, x.hpB2] ∧
      x.Valid w C_disk ∧ infoPtr + 10 < 2 ^ w⌝ *
    (h ↦ v0) * (h + 1 ↦ v1) *
    (infoPtr ↦ inv1Ptr) * (infoPtr + 1 ↦ x.hpA1) * (infoPtr + 2 ↦ x.outA2.stPtr + 3) *
    (infoPtr + 3 ↦ om1Ptr) * (infoPtr + 4 ↦ M) * (infoPtr + 5 ↦ x.outA2.bPtr) *
    (infoPtr + 6 ↦ inv2Ptr) * (infoPtr + 7 ↦ hdr2Ptr) * (infoPtr + 8 ↦ x.rtPtr) *
    (infoPtr + 9 ↦ i9) *
    cylA1LiveAssn x.hpD x.hp1 x.hpA1 x.S x.M_R *
    cylA2LiveAssn x.hpA1 x.hpA2 g1Ptr om1Ptr G1 nR M x.outA2 *
    cylB1LiveAssn x.hpA2 x.outA2.J Ω1 x.outA2.M_B nB x.pad x.outB1 *
    Assn.block x.hpB1 (x.rtPtr - x.hpB1) *
    Assn.list x.rtPtr x.R_T.encode *
    Assn.block (x.rtPtr + x.R_T.encode.length) (x.hpB2 - (x.rtPtr + x.R_T.encode.length)) *
    Assn.free x.hpB2 (cylMissCSpace C_disk k x.R_rim M x.S.size + x.r) *
    $ (cylMissCCost C_disk k x.R_rim M x.S.size : ℤ)
  post := fun x args v => ⨆ (h : ℕ) (infoPtr : ℕ) (outPtr : ℕ) (R_out : Rendition),
    let k := cylK x.u
    let M := cylM m_rm x.u
    ⌜args = [x.u, h, infoPtr, x.hpB2] ∧
      x.hpB2 ≤ outPtr ∧ v = outPtr + R_out.encode.length ∧
      v ≤ x.hpB2 + cylMissCSpace C_disk k x.R_rim M x.S.size ∧
      R_out.IsRendition x.S ∧ R_out.IsCylindrical ∧ R_out.DepthAtMost x.S (18 * x.u + 4)⌝ *
    (h ↦ outPtr) * (h + 1 ↦ R_out.encode.length) *
    Assn.block infoPtr 10 *
    Assn.block x.hpD (outPtr - x.hpD) *
    Assn.list outPtr R_out.encode *
    Assn.free v x.r

section
attribute [local irreducible] cylA1LiveAssn cylA2LiveAssn cylB1LiveAssn
  cylCompactScrAssn cylTorsoScrAssn cylLiftLiveAssn cylRelabelSocSpace
  cylMissCSpace cylMissCCost compactOrderBound liftTimeConst

lemma cylM_info10_collapse {infoPtr v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℕ} :
    (infoPtr ↦ v0) * (infoPtr + 1 ↦ v1) * (infoPtr + 2 ↦ v2) * (infoPtr + 3 ↦ v3) *
    (infoPtr + 4 ↦ v4) * (infoPtr + 5 ↦ v5) * (infoPtr + 6 ↦ v6) * (infoPtr + 7 ↦ v7) *
    (infoPtr + 8 ↦ v8) * (infoPtr + 9 ↦ v9) ≤ Assn.block infoPtr 10 := by
  have h1 : (infoPtr ↦ v0) * (infoPtr + 1 ↦ v1) * (infoPtr + 2 ↦ v2) * (infoPtr + 3 ↦ v3) *
      (infoPtr + 4 ↦ v4) * (infoPtr + 5 ↦ v5) * (infoPtr + 6 ↦ v6) * (infoPtr + 7 ↦ v7) *
      (infoPtr + 8 ↦ v8) * (infoPtr + 9 ↦ v9) =
      Assn.list infoPtr [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl
  rw [h1]; exact Assn.list_le_block rfl

private lemma cylMissC_d2_fits_aux {w gN gM gEnc omL spRel1 hp1 hpA1 hBkJ stPtr jN jM jEnc ovjPtr oejPtr hpLoop0 hpEnd pLenJ capV capE hpComp hpA2 hpB2 outPtr rOutEnc hp1L r spC d2In : ℕ}
    (hD2_lt : d2In + 2 < 2 ^ w)
    (hspRel1 : spRel1 = gN + gN + gEnc + (1 + omL))
    (h1 : hp1 + spRel1 ≤ hpA1) (h2 : hpA1 + 10 ≤ hBkJ) (h3 : hBkJ ≤ stPtr + 3)
    (h4 : stPtr + 3 + jEnc ≤ ovjPtr) (h5 : ovjPtr + capV = oejPtr) (h6 : oejPtr + capE = hpLoop0)
    (h7 : hpLoop0 ≤ hpEnd) (h8 : hpComp = hpEnd + pLenJ + gN + gM + jM)
    (h9 : hpComp ≤ hpA2) (h10 : hpA2 ≤ hpB2)
    (h11 : jN ≤ capV) (h12 : jM ≤ capE)
    (h13 : outPtr + rOutEnc ≤ hp1L) (h14 : hp1L ≤ hpB2 + spC)
    (h15 : hpB2 + spC + r < 2 ^ w) :
    d2In + 2 < 2 ^ w ∧
    hpA1 + 10 < 2 ^ w ∧
    hp1 + gN + gN + gEnc < 2 ^ w ∧
    stPtr + 3 + jEnc < 2 ^ w ∧
    hp1 + gN + gN + gEnc + (1 + omL) < 2 ^ w ∧
    hpEnd + pLenJ < 2 ^ w ∧
    hpEnd + pLenJ + gN < 2 ^ w ∧
    ovjPtr + jN < 2 ^ w ∧
    hpEnd + pLenJ + gN + gM < 2 ^ w ∧
    oejPtr + jM < 2 ^ w ∧
    hpEnd + pLenJ + gN + gM + jM < 2 ^ w ∧
    outPtr + rOutEnc < 2 ^ w := by
  wr_omega

private lemma cylMissC_col_tail {hpA2 hpB2 outPtr hp1 outPtr_1 : ℕ} {R_out R_out_1 : Rendition}
    (h1 : hpA2 ≤ hpB2) (h2 : hpB2 + 2 ≤ outPtr) (h3 : outPtr + R_out.encode.length = hp1)
    (h4 : hp1 + 2 ≤ outPtr_1) :
    Assn.block hpA2 (hpB2 - hpA2) *
    (hpB2 ↦ outPtr) * (hpB2 + 1 ↦ R_out.encode.length) *
    Assn.block (hpB2 + 2) (outPtr - (hpB2 + 2)) * Assn.list outPtr R_out.encode *
    (hp1 ↦ outPtr_1) * (hp1 + 1 ↦ R_out_1.encode.length) *
    Assn.block (hp1 + 2) (outPtr_1 - (hp1 + 2)) ≤ Assn.block hpA2 (outPtr_1 - hpA2) := by
  calc _ ≤ Assn.block hpA2 (hpB2 - hpA2) *
            Assn.block hpB2 1 * Assn.block (hpB2 + 1) 1 *
            Assn.block (hpB2 + 2) (outPtr - (hpB2 + 2)) * Assn.block outPtr R_out.encode.length *
            Assn.block hp1 1 * Assn.block (hp1 + 1) 1 *
            Assn.block (hp1 + 2) (outPtr_1 - (hp1 + 2)) :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le
                  (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le
                      (Assn.mul_le_mul_of_le le_rfl (cylM_pt_le_block _ _))
                      (cylM_pt_le_block _ _))
                    le_rfl)
                  (Assn.list_le_block rfl))
                (cylM_pt_le_block _ _))
              (cylM_pt_le_block _ _))
            le_rfl
    _ = Assn.block hpA2 (outPtr_1 - hpA2) := by
        rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
          cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
          cylM_block_merge (by wr_omega)]
        exact congrArg (Assn.block hpA2) (by wr_omega)

private lemma cylMissC_L1L2_bounds {C_disk k R_rim M N d1In d2In : ℕ}
    (hk40 : 40 ≤ k) (hd1 : d1In + 1 ≤ 720 * (R_rim + (M * M + 1) * (N + 1)))
    (hd2 : d2In + 1 ≤ 725 * (liftTimeConst C_disk 3 + 1) * (R_rim + (M * M + 1) * (N + 1))) :
    let U := R_rim + (M * M + 1) * (N + 1)
    let L1 := liftTimeConst C_disk 3 * (d1In + 1)
    let L2 := liftTimeConst C_disk (k - 1) * (d2In + 1)
    L1 ≤ 720 * liftTimeConst C_disk 3 * U ∧
    L1 + L1 + (L2 + L2) ≤ cylMissCSpace C_disk k R_rim M N ∧
    152 * L1 + 152 * L2 + 1500 ≤ cylMissCCost C_disk k R_rim M N := by
  intro U L1 L2
  have hLmono : liftTimeConst C_disk (k - 1) ≤ liftTimeConst C_disk k := by unfold liftTimeConst; wr_omega
  have hL1_le : L1 ≤ 720 * liftTimeConst C_disk 3 * U := by
    calc liftTimeConst C_disk 3 * (d1In + 1)
        ≤ liftTimeConst C_disk 3 * (720 * U) := Nat.mul_le_mul_left _ hd1
      _ = 720 * liftTimeConst C_disk 3 * U := by ring
  have hL2_le : L2 ≤ 725 * liftTimeConst C_disk k * (liftTimeConst C_disk 3 + 1) * U := by
    calc liftTimeConst C_disk (k - 1) * (d2In + 1)
        ≤ liftTimeConst C_disk k * (725 * (liftTimeConst C_disk 3 + 1) * U) := Nat.mul_le_mul hLmono hd2
      _ = 725 * liftTimeConst C_disk k * (liftTimeConst C_disk 3 + 1) * U := by ring
  have hLk_ge : 8000 ≤ liftTimeConst C_disk k + 1 := by unfold liftTimeConst; wr_omega
  wr_set Q := (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * U
  have h2L1 : L1 + L1 ≤ 100 * Q := by
    have hLk_big : 1440 ≤ 100 * (liftTimeConst C_disk k + 1) := by wr_omega
    calc L1 + L1 ≤ 720 * liftTimeConst C_disk 3 * U + 720 * liftTimeConst C_disk 3 * U := Nat.add_le_add hL1_le hL1_le
      _ = 1440 * (liftTimeConst C_disk 3 * U) := by ring
      _ ≤ (100 * (liftTimeConst C_disk k + 1)) * ((liftTimeConst C_disk 3 + 1) * U) :=
          Nat.mul_le_mul hLk_big (Nat.mul_le_mul_right U (by wr_omega))
      _ = 100 * Q := by dsimp only [Q]; ring
  have h2L2 : L2 + L2 ≤ 1450 * Q := by
    have h1 : 1450 * liftTimeConst C_disk k ≤ 1450 * (liftTimeConst C_disk k + 1) := Nat.mul_le_mul_left _ (by wr_omega)
    calc L2 + L2 ≤ 725 * liftTimeConst C_disk k * (liftTimeConst C_disk 3 + 1) * U +
          725 * liftTimeConst C_disk k * (liftTimeConst C_disk 3 + 1) * U := Nat.add_le_add hL2_le hL2_le
      _ = (1450 * liftTimeConst C_disk k) * ((liftTimeConst C_disk 3 + 1) * U) := by ring
      _ ≤ (1450 * (liftTimeConst C_disk k + 1)) * ((liftTimeConst C_disk 3 + 1) * U) := Nat.mul_le_mul_right _ h1
      _ = 1450 * Q := by dsimp only [Q]; ring
  have h152L1 : 152 * L1 ≤ 1000 * Q := by
    have h1 : 152 * L1 ≤ 109440 * (liftTimeConst C_disk 3 * U) := by
      calc 152 * L1 ≤ 152 * (720 * liftTimeConst C_disk 3 * U) := Nat.mul_le_mul_left _ hL1_le
        _ = 109440 * (liftTimeConst C_disk 3 * U) := by ring
    have h2 : 109440 ≤ 1000 * (liftTimeConst C_disk k + 1) := by wr_omega
    calc 152 * L1 ≤ 109440 * (liftTimeConst C_disk 3 * U) := h1
      _ ≤ (1000 * (liftTimeConst C_disk k + 1)) * ((liftTimeConst C_disk 3 + 1) * U) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul_right U (by wr_omega))
      _ = 1000 * Q := by dsimp only [Q]; ring
  have h152L2 : 152 * L2 ≤ 110200 * Q := by
    have h1 : 110200 * liftTimeConst C_disk k ≤ 110200 * (liftTimeConst C_disk k + 1) := Nat.mul_le_mul_left _ (by wr_omega)
    calc 152 * L2 ≤ 152 * (725 * liftTimeConst C_disk k * (liftTimeConst C_disk 3 + 1) * U) := Nat.mul_le_mul_left _ hL2_le
      _ = (110200 * liftTimeConst C_disk k) * ((liftTimeConst C_disk 3 + 1) * U) := by ring
      _ ≤ (110200 * (liftTimeConst C_disk k + 1)) * ((liftTimeConst C_disk 3 + 1) * U) := Nat.mul_le_mul_right _ h1
      _ = 110200 * Q := by dsimp only [Q]; ring
  refine ⟨hL1_le, ?_, ?_⟩
  · have hsp : cylMissCSpace C_disk k R_rim M N = 2000 * Q := by
      unfold cylMissCSpace; dsimp only [Q, U]; ring
    rw [hsp]; wr_omega
  · have hcc : cylMissCCost C_disk k R_rim M N = 120000 * Q + 1500 := by
      unfold cylMissCCost; dsimp only [Q, U]; ring
    rw [hcc]; wr_omega

private lemma cylMissC_col_a2 {hpA1 hpComp hpA2 hBkJ stPtrJ ovjPtrJ oejPtrJ hpLoop0J hpEndJ bPtr numCJ nR M : ℕ}
    {G1 J : Graph} {LJ M_B : List ℕ} {NJ : ℕ → List ℕ} {H_rep : ℕ → Graph} {ptrs2 : LiftPtrs}
    (h1 : hpA1 + 10 ≤ hBkJ) (h2 : hBkJ ≤ stPtrJ + 3) (h3 : stPtrJ + 3 + J.encode.length ≤ ovjPtrJ)
    (h4 : ovjPtrJ + (G1.n + G1.n * (M * M)) = oejPtrJ) (h5 : oejPtrJ + (G1.m + G1.n * (M * M)) = hpLoop0J)
    (h6 : hpLoop0J ≤ hpEndJ) (hJn : J.n ≤ G1.n + G1.n * (M * M)) (hJm : J.m ≤ G1.m + G1.n * (M * M))
    (hL : LJ.length = G1.n)
    (hJeq : J = compactGraph (Wram.inducedGraph G1 (cylPrefixMarks nR G1.n)) numCJ NJ id H_rep)
    (hOE : (Wram.inducedOrigE G1 (cylPrefixMarks nR G1.n)).length ≤ J.m)
    (hcomp : hpComp = hpEndJ + (1 + numCJ + start NJ numCJ) + G1.n + G1.m + J.m)
    (hb1 : hpComp ≤ bPtr) (hb2 : bPtr + J.n ≤ hpA2) (hMB : M_B.length = J.n) :
    let C_R := Wram.inducedGraph G1 (cylPrefixMarks nR G1.n)
    let origEJ := Wram.inducedOrigE G1 (cylPrefixMarks nR G1.n)
    let pLenJ := 1 + numCJ + start NJ numCJ
    Assn.list hpA1 ptrs2.toList *
    cylCompactScrAssn (hpA1 + 10) hBkJ stPtrJ J.encode.length ovjPtrJ
      (G1.n + G1.n * (M * M)) J.n oejPtrJ (G1.m + G1.n * (M * M)) J.m hpLoop0J hpEndJ *
    Assn.list (stPtrJ + 3) J.encode *
    cylLiftLiveAssn hpEndJ pLenJ G1.n G1.m ovjPtrJ oejPtrJ
      (cylPortsList numCJ NJ) (cylOwnerVG LJ numCJ) (cylOwnerVJ C_R.n numCJ NJ H_rep)
      (cylOwnerEG G1 LJ numCJ) (cylOwnerEJ C_R.m numCJ H_rep) (cylBaseJtoG origEJ J.m) *
    Assn.block hpComp (bPtr - hpComp) * Assn.list bPtr M_B *
    Assn.block (bPtr + J.n) (hpA2 - (bPtr + J.n)) ≤
    Assn.block hpA1 (hpA2 - hpA1) := by
  intro C_R origEJ pLenJ
  have hpt2 : Assn.list hpA1 ptrs2.toList ≤ Assn.block hpA1 10 := Assn.list_le_block rfl
  have hovj_len : (cylOwnerVJ C_R.n numCJ NJ H_rep).length = J.n := by
    rw [hJeq]; exact length_cylOwnerVJ C_R.n numCJ NJ H_rep
  have hoej_len : (cylOwnerEJ C_R.m numCJ H_rep).length = J.m := by
    rw [hJeq, length_cylOwnerEJ C_R numCJ H_rep]
    exact (cylEdgeOff_eq_length C_R NJ id H_rep numCJ).symm
  have hcs := cylCompactScr_collapse h1 h2 h3 h4 h5 h6 hovj_len hJn hoej_len hJm hL hOE hcomp
  calc _ = Assn.list hpA1 ptrs2.toList *
            (cylCompactScrAssn (hpA1 + 10) hBkJ stPtrJ J.encode.length ovjPtrJ
              (G1.n + G1.n * (M * M)) J.n oejPtrJ (G1.m + G1.n * (M * M)) J.m hpLoop0J hpEndJ *
             Assn.list (stPtrJ + 3) J.encode *
             cylLiftLiveAssn hpEndJ pLenJ G1.n G1.m ovjPtrJ oejPtrJ
              (cylPortsList numCJ NJ) (cylOwnerVG LJ numCJ) (cylOwnerVJ C_R.n numCJ NJ H_rep)
              (cylOwnerEG G1 LJ numCJ) (cylOwnerEJ C_R.m numCJ H_rep) (cylBaseJtoG origEJ J.m)) *
            Assn.block hpComp (bPtr - hpComp) * Assn.list bPtr M_B *
            Assn.block (bPtr + J.n) (hpA2 - (bPtr + J.n)) := by ac_rfl
    _ ≤ Assn.block hpA1 10 * Assn.block (hpA1 + 10) (hpComp - (hpA1 + 10)) *
            Assn.block hpComp (bPtr - hpComp) * Assn.block bPtr J.n *
            Assn.block (bPtr + J.n) (hpA2 - (bPtr + J.n)) :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hpt2 hcs) le_rfl)
              (Assn.list_le_block hMB))
            le_rfl
    _ = Assn.block hpA1 (hpA2 - hpA1) := by
        rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
          cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega)]
        exact congrArg (Assn.block hpA1) (by wr_omega)

private lemma cylA1Live_pack (hp0 hp1 hp3 : ℕ) (S : Society) (M_R : List ℕ) :
    Assn.block hp0 (hp1 - hp0) * Assn.list hp1 (buildPermArr M_R S.graph.n) *
    Assn.list (hp1 + S.graph.n) (buildInvArr M_R S.graph.n) *
    Assn.list (hp1 + S.graph.n + S.graph.n)
      (relabelGraph (fun v => (buildPermArr M_R S.graph.n).getD v 0) S.graph).encode *
    Assn.list (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
      (encList (S.sites.map fun v => (buildPermArr M_R S.graph.n).getD v 0)) *
    Assn.block (hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length)
      (hp3 - (hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length)) =
    cylA1LiveAssn hp0 hp1 hp3 S M_R := by
  unfold cylA1LiveAssn; rfl

private lemma cylLiftLive_pack (hpEnd pLen gN gM ovjPtr oejPtr : ℕ)
    (ports : List (List ℕ)) (ovg ovj oeg oej base : List ℕ) :
    Assn.list hpEnd (encLists ports) *
    Assn.list (hpEnd + pLen) ovg *
    Assn.list ovjPtr ovj *
    Assn.list (hpEnd + pLen + gN) oeg *
    Assn.list oejPtr oej *
    Assn.list (hpEnd + pLen + gN + gM) base =
    cylLiftLiveAssn hpEnd pLen gN gM ovjPtr oejPtr ports ovg ovj oeg oej base := by
  unfold cylLiftLiveAssn; rfl

private lemma cylMissC_pre_bounds {w C_disk k R_rim M N gN gM jN jM tN tM numCT rTLen hpB2 r : ℕ}
    (hM3 : 3 ≤ M) (hN_eq : N = gN + gM)
    (hjN : jN ≤ gN + gN * M) (hjM : jM ≤ gM + gN * (M * M))
    (htN : tN ≤ jN) (htM : tM ≤ jM + 3 * jN) (hncT : numCT ≤ jN)
    (hRT : rTLen ≤ 700 * (R_rim + (M * M + 1) * (N + 1)))
    (hhpFit : hpB2 + cylMissCSpace C_disk k R_rim M N + r < 2 ^ w) :
    let U := R_rim + (M * M + 1) * (N + 1)
    let d1In := (jN + jM) + (tN + tM) + rTLen + numCT
    let L1 := liftTimeConst C_disk 3 * (d1In + 1)
    jN + jM ≤ 2 * M * M * N ∧
    d1In + 1 ≤ 720 * U ∧
    L1 ≤ 720 * liftTimeConst C_disk 3 * U ∧
    L1 + L1 ≤ cylMissCSpace C_disk k R_rim M N ∧
    d1In + 2 < 2 ^ w := by
  intro U d1In L1
  have hMM : 1 + M ≤ M * M := by have := Nat.mul_le_mul_right M hM3; wr_omega
  have hJsz_le : jN + jM ≤ 2 * M * M * N := by
    have h2MM : 2 * M * M = 2 * (M * M) := by ring
    have ha : gN * (1 + M + M * M) ≤ gN * (2 * M * M) := Nat.mul_le_mul_left _ (by rw [h2MM]; wr_omega)
    have ha' : gN + gN * M + gN * (M * M) = gN * (1 + M + M * M) := by ring
    have hb : gM ≤ gM * (2 * M * M) := Nat.le_mul_of_pos_right _ (by rw [h2MM]; wr_omega)
    have hc : gN * (2 * M * M) + gM * (2 * M * M) = 2 * M * M * N := by rw [hN_eq]; ring
    wr_omega
  have hMMN_U : M * M * N ≤ U := by
    have : M * M * N ≤ (M * M + 1) * (N + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hU_ge1 : 1 ≤ U := by
    have : 1 ≤ (M * M + 1) * (N + 1) := Nat.mul_pos (by wr_omega) (Nat.succ_pos _)
    wr_omega
  have h2MM : 2 * M * M * N = 2 * (M * M * N) := by ring
  have hD1_sz : d1In + 1 ≤ 720 * U := by dsimp only [d1In]; wr_omega
  have hL1_le : L1 ≤ 720 * liftTimeConst C_disk 3 * U := by
    calc liftTimeConst C_disk 3 * (d1In + 1)
        ≤ liftTimeConst C_disk 3 * (720 * U) := Nat.mul_le_mul_left _ hD1_sz
      _ = 720 * liftTimeConst C_disk 3 * U := by ring
  have hL3_ge : 1 ≤ liftTimeConst C_disk 3 := by unfold liftTimeConst; wr_omega
  have hspC_ge_L1 : L1 + L1 ≤ cylMissCSpace C_disk k R_rim M N := by
    have h1 : 1440 * liftTimeConst C_disk 3 ≤ 2000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) := by
      have ha : 1 ≤ liftTimeConst C_disk k + 1 := by wr_omega
      have hc : 1440 ≤ 2000 * (liftTimeConst C_disk k + 1) := by
        have := Nat.le_mul_of_pos_right 2000 ha; wr_omega
      exact Nat.mul_le_mul hc (by wr_omega)
    have h2 : L1 + L1 ≤ 2000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * U := by
      calc L1 + L1 ≤ 720 * liftTimeConst C_disk 3 * U + 720 * liftTimeConst C_disk 3 * U := Nat.add_le_add hL1_le hL1_le
        _ = (1440 * liftTimeConst C_disk 3) * U := by ring
        _ ≤ _ := Nat.mul_le_mul_right U h1
    unfold cylMissCSpace; exact h2
  have hD1_lt : d1In + 2 < 2 ^ w := by
    have h1 : 1 * (d1In + 1) ≤ L1 := Nat.mul_le_mul_right _ hL3_ge
    wr_omega
  exact ⟨hJsz_le, hD1_sz, hL1_le, hspC_ge_L1, hD1_lt⟩

private lemma cylMissC_step2_bounds {w u gN gEnc omL spRel1 hp1 hpA1 hpComp hpA2 hpB2 rjPtr hpC1 spL2 r : ℕ}
    (hkW : cylK u < 2 ^ w) (hspRel1 : spRel1 = gN + gN + gEnc + (1 + omL))
    (h1 : hp1 + spRel1 ≤ hpA1) (h2 : hpA1 ≤ hpComp) (h3 : hpComp ≤ hpA2) (h4 : hpA2 ≤ hpB2)
    (h5 : hpB2 + 2 ≤ rjPtr) (h6 : rjPtr ≤ hpC1) (h7 : hpC1 + spL2 + r < 2 ^ w) :
    6 * u + 15 < 2 ^ w ∧
    3 * u + 15 < 2 ^ w ∧
    cylK u - 1 < 2 ^ w ∧
    1 < 2 ^ w ∧
    hp1 + gN < 2 ^ w ∧
    hp1 + gN + gN < 2 ^ w ∧
    hpA1 < 2 ^ w ∧
    hpB2 < 2 ^ w ∧
    rjPtr < 2 ^ w := by
  unfold cylK at hkW ⊢; wr_omega

theorem cylMainMissC2_meets {w C_disk : ℕ} {m_rm : ℕ → ℕ}
    {p : Program} {f runLiftP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMainMissC2 runLiftP))
    (hlift : Meets w p runLiftP (cylRunLiftSpec w C_disk)) :
    Meets w p f (cylMainMissC2Spec w C_disk m_rm) := by
  sep_enter x with hVal hinfoFit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylMainMissC2Spec w C_disk m_rm).post x [x.u, h, infoPtr, x.hpB2, x.hpC1] o.value) = postFn
  obtain ⟨hu, hS, hcross, hMR_len, hMR_set, hLinked1, hA2_val, hRJ_rend, hRJ_cyl, hRJ_dep,
    hhpD1, hhp1A1, hA2_le_B2, hrj_lo, hhp1_eq, hD2_lt, hhpFit, hkW⟩ := hVal
  obtain ⟨hCProps, hJn_cap, hJm_cap, hhBkJ, hstJ, hovjJ, hoejJ, hlp0J, hhpEndJ, hhpComp,
    hb1, hb2, hMB_len, _, _, hJcross⟩ := hA2_val
  wr_set k := cylK x.u
  wr_set P1 := buildPermArr x.M_R x.S.graph.n
  wr_set Q1 := buildInvArr x.M_R x.S.graph.n
  wr_set π : ℕ → ℕ := fun v => P1.getD v 0
  wr_set nR := buildPermCount x.M_R x.S.graph.n
  wr_set G1 := relabelGraph π x.S.graph
  wr_set Ω1 := x.S.sites.map π
  obtain ⟨hP1_len, hQ1_len, hnR_le, hπ, hM1_iff, _, _⟩ := buildPerm_isVertPerm x.M_R x.S.graph.n
  have hSG1 : (Society.mk G1 Ω1).IsValid := relabelSociety_isValid hS hπ
  have hR_iff : ∀ v < x.S.graph.n, v ∈ x.R_bag ↔ π v < nR := fun v hv => by
    have h1 := Set.ext_iff.mp hMR_set v
    simp only [Wram.markSet, hMR_len, Set.mem_ofPred_eq, Finset.mem_coe] at h1
    rw [← h1, and_iff_right hv]; exact hM1_iff v hv
  have hLinked_G1 : IsLinkedBag G1 Ω1.toFinset (Finset.range nR) k :=
    cyl_relabel_isLinkedBag hS.1 hπ hnR_le hR_iff hLinked1
  obtain ⟨portsJ, PG, PJ, AG, AJ, hportsJ_eq, htfJ, hcompJ, hArrJ⟩ := hCProps.assemblies
  have hSJ : (Society.mk x.outA2.J Ω1).IsValid :=
    ⟨hCProps.jValid, hSG1.2.1, fun v hv => AJ.toAssembly.ctx_lt v (hLinked_G1.1 (List.mem_toFinset.mpr hv))⟩
  have hJnoOrd : ¬ (Society.mk x.outA2.J Ω1).HasOrdinaryRendition :=
    fun hord => (lemma_8_3_iff hSJ).mp hord hJcross
  let C_R := Wram.inducedGraph G1 (cylPrefixMarks nR G1.n)
  let origEJ := Wram.inducedOrigE G1 (cylPrefixMarks nR G1.n)
  let D2 : LiftInputData :=
    ⟨G1, x.outA2.J, C_R, Ω1, Finset.range nR, x.outA2.numC, k - 1, 3 * x.u + 15, portsJ,
     cylPortsList x.outA2.numC x.outA2.N, PG, PJ, AG, AJ,
     cylOwnerVG x.outA2.L x.outA2.numC,
     cylOwnerVJ C_R.n x.outA2.numC x.outA2.N x.outA2.H_rep,
     cylOwnerEG G1 x.outA2.L x.outA2.numC,
     cylOwnerEJ C_R.m x.outA2.numC x.outA2.H_rep,
     cylBaseJtoG origEJ x.outA2.J.m, x.R_J⟩
  have hD2_valid : D2.IsValid := by
    refine ⟨hSG1, hSJ, hLinked_G1.1, fun i => ?_, htfJ, hcompJ, hJnoOrd, hRJ_rend, hRJ_cyl, hRJ_dep, ?_⟩
    · dsimp only [D2]; rw [hportsJ_eq i]; have := hCProps.nLt_k i.1 i.2
      have := List.toFinset_card_le (x.outA2.N i.1); wr_omega
    · exact hArrJ (k - 1) (3 * x.u + 15) x.R_J
  have hD2_inSz : D2.inputSize = x.liftInSz := by
    change G1.size + x.outA2.J.size + x.R_J.encode.length + x.outA2.numC = _
    rw [relabelGraph_size π x.S.graph]; rfl
  wr_set inv1Ptr := x.hp1 + x.S.graph.n
  wr_set g1Ptr := inv1Ptr + x.S.graph.n
  wr_set om1Ptr := g1Ptr + x.S.graph.encode.length
  wr_set pLenJ := 1 + x.outA2.numC + start x.outA2.N x.outA2.numC
  let ptrs2 : LiftPtrs := ⟨g1Ptr, x.outA2.stPtr + 3, om1Ptr, x.outA2.hpEnd, x.outA2.hpEnd + pLenJ,
    x.outA2.ovjPtr, x.outA2.hpEnd + pLenJ + G1.n, x.outA2.oejPtr,
    x.outA2.hpEnd + pLenJ + G1.n + G1.m, x.rjPtr⟩
  have hspRel1 : cylRelabelSocSpace x.S.graph.n x.S.graph.m x.S.sites.length =
      x.S.graph.n + x.S.graph.n + x.S.graph.encode.length + (1 + x.S.sites.length) := by
    unfold cylRelabelSocSpace; rw [graph_encode_length]
  have hD2_fits : ptrs2.Fits w x.hpA1 D2 := by
    have hG1n : G1.n = x.S.graph.n := relabelGraph_n π x.S.graph
    have hG1m : G1.m = x.S.graph.m := relabelGraph_m π x.S.graph
    have hG1enc : G1.encode.length = x.S.graph.encode.length := by rw [graph_encode_length, graph_encode_length, hG1m]
    have hΩ1len : (encList Ω1).length = 1 + x.S.sites.length := by simp [encList, Ω1]; wr_omega
    have hpLen_eq : (encLists (cylPortsList x.outA2.numC x.outA2.N)).length = pLenJ :=
      length_cylPortsList_enc x.outA2.numC x.outA2.N
    have hhpComp' : x.outA2.hpComp = x.outA2.hpEnd + pLenJ + x.S.graph.n + x.S.graph.m + x.outA2.J.m := by
      rw [← hG1n, ← hG1m]; exact hhpComp
    dsimp only [LiftPtrs.Fits, ptrs2, D2, inv1Ptr, g1Ptr, om1Ptr, pLenJ]
    rw [hD2_inSz, hG1enc, hΩ1len, hpLen_eq, hG1n, hG1m]
    exact cylMissC_d2_fits_aux (hpB2 := x.hpC1) (hp1L := x.hpC1)
      (spC := liftTimeConst C_disk (k - 1) * (x.liftInSz + 1) + liftTimeConst C_disk (k - 1) * (x.liftInSz + 1))
      hD2_lt hspRel1 hhp1A1 hhBkJ hstJ hovjJ hoejJ hlp0J hhpEndJ
      hhpComp' (by wr_omega) (by wr_omega) hJn_cap hJm_cap (by wr_omega) (by wr_omega) hhpFit
  obtain ⟨hs2_lt, hd2_lt, hD2_s, hw1, hinv1_lt, hinv1_fit, hhdr1_lt, hhpB2_lt, hrj_lt⟩ :=
    cylMissC_step2_bounds hkW hspRel1 hhp1A1
      (by wr_omega : x.hpA1 ≤ x.outA2.hpComp) (by wr_omega : x.outA2.hpComp ≤ x.hpA2) hA2_le_B2
      hrj_lo (by wr_omega : x.rjPtr ≤ x.hpC1) hhpFit
  have hD2_d : D2.d < 2 ^ w := hd2_lt
  have hD2_s' : D2.s < 2 ^ w := hD2_s
  have hhpC1_fit : x.hpC1 + (liftTimeConst C_disk D2.s * (D2.inputSize + 1) +
      liftTimeConst C_disk D2.s * (D2.inputSize + 1)) + x.r < 2 ^ w := by
    dsimp only [D2]; rw [hD2_inSz]; exact hhpFit
  sep_step; sep_step; sep_step; sep_step; sep_step -- rjPtr, inv1Ptr, hdr1Ptr, s2, d2
  have hs2_eq : s2 = k - 1 := by unfold k cylK; wr_omega
  have hd2_eq : d2 = 3 * x.u + 15 := by wr_omega
  subst hs2_eq hd2_eq
  unfold cylA1LiveAssn cylA2LiveAssn cylLiftLiveAssn; dsimp only
  sep_apply (congrArg (fun z => Assn.free x.hpC1 ((liftTimeConst C_disk (k - 1) * (z + 1) +
      liftTimeConst C_disk (k - 1) * (z + 1)) + x.r)) hD2_inSz.symm)
  sep_step from (D2, ptrs2, x.S.graph, x.S.sites, P1, Q1, x.r)
    with hout2_lo hR2_len hR2_rend hR2_cyl hR2_dep hhp2_hi hhp2_eq -- hp2 := runLiftP(...)
  dsimp only [D2] at hR2_len hR2_dep hhp2_hi
  rw [hD2_inSz] at hR2_len hhp2_hi
  sep_step; sep_step -- outPtr, rLen
  clear hs2_lt hd2_lt hD2_s hinv1_lt hinv1_fit hhdr1_lt hhpB2_lt hrj_lt hD2_d hD2_s' hhpC1_fit
    hD2_fits hD2_valid hLinked_G1 hR_iff hSG1 hP1_len hQ1_len hnR_le hπ hM1_iff hSJ hJnoOrd
    hspRel1 hMR_len hMR_set hLinked1 hcross hRJ_rend hRJ_cyl hRJ_dep htfJ hcompJ hArrJ hportsJ_eq
    hD2_lt hkW
  sep_apply cylM_info10_collapse (infoPtr := infoPtr)
  unfold liftInputAssn
  sep_apply cylA1Live_pack x.hpD x.hp1 x.hpA1 x.S x.M_R
  sep_apply cylA1Live_collapse hhpD1 hhp1A1
  sep_apply cylLiftLive_pack x.outA2.hpEnd pLenJ G1.n G1.m x.outA2.ovjPtr x.outA2.oejPtr
    (cylPortsList x.outA2.numC x.outA2.N) (cylOwnerVG x.outA2.L x.outA2.numC)
    (cylOwnerVJ C_R.n x.outA2.numC x.outA2.N x.outA2.H_rep)
    (cylOwnerEG G1 x.outA2.L x.outA2.numC) (cylOwnerEJ C_R.m x.outA2.numC x.outA2.H_rep)
    (cylBaseJtoG origEJ x.outA2.J.m)
  sep_apply cylMissC_col_a2 (ptrs2 := ptrs2) hhBkJ hstJ hovjJ hoejJ hlp0J hhpEndJ hJn_cap hJm_cap
    hCProps.lLen hCProps.jEq hCProps.origE_le hhpComp hb1 hb2 hMB_len
  sep_apply cylMissC_col_tail hA2_le_B2 hrj_lo hhp1_eq.symm hout2_lo
  have hD_A1 : x.hpD ≤ x.hpA1 := by wr_omega
  have hA1_A2 : x.hpA1 ≤ x.hpA2 := by wr_omega
  have hA2_out : x.hpA2 ≤ outPtr := by wr_omega
  sep_apply (show Assn.block x.hpD (x.hpA1 - x.hpD) * Assn.block x.hpA1 (x.hpA2 - x.hpA1) *
      Assn.block x.hpA2 (outPtr - x.hpA2) =
      Assn.block x.hpD (outPtr - x.hpD) by
    rw [cylM_block_range hD_A1 hA1_A2, cylM_block_range (le_trans hD_A1 hA1_A2) hA2_out])
  have hdep_final : R_out.DepthAtMost x.S (18 * x.u + 4) := by
    have hdb : (3 * x.u + 15) + 2 * ((k - 1) / 2) + 6 ≤ 18 * x.u + 4 := by
      have := cyl_depth_bound hu; unfold k cylK; wr_omega
    intro c hc h4 Tr hTr
    exact le_trans (hR2_dep c hc h4 Tr hTr) hdb
  have hout_lt : outPtr < 2 ^ w := by wr_omega
  have hhp2_lt : hp2 < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step -- mem[h] := outPtr; mem[h + 1] := rLen; return hp2
  subst hPost; dsimp only [cylMainMissC2Spec]
  sep_exists h, infoPtr, outPtr, R_out
  · dsimp only [D2]; rw [hD2_inSz]; push_cast; wr_omega

theorem cylMainMissC_meets {w C_disk : ℕ} {m_rm : ℕ → ℕ}
    {p : Program} {f c1P c2P : ℕ}
    (hp_proc : p.procs[f]? = some (cylMainMissC c1P c2P))
    (hc1 : Meets w p c1P (cylMainMissC1Spec w C_disk))
    (hc2 : Meets w p c2P (cylMainMissC2Spec w C_disk m_rm)) :
    Meets w p f (cylMainMissCSpec w C_disk m_rm) := by
  sep_enter x with hVal hinfoFit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylMainMissCSpec w C_disk m_rm).post x [x.u, h, infoPtr, x.hpB2] o.value) = postFn
  obtain ⟨hu, hS, hcross, hMR_len, hMR_set, hLinked1, hA2_val, hB1_val, hpad_eq,
    hRT_rend, hRT_cyl, hRT_dep, hRT_enc_le, hhpD1, hhp1A1, hrt1, hrt2, hhpFit, hkW⟩ := hVal
  wr_set k := cylK x.u
  wr_set M := cylM m_rm x.u
  wr_set U := x.R_rim + (M * M + 1) * (x.S.size + 1)
  wr_set P1 := buildPermArr x.M_R x.S.graph.n
  wr_set π : ℕ → ℕ := fun v => P1.getD v 0
  wr_set nR := buildPermCount x.M_R x.S.graph.n
  wr_set G1 := relabelGraph π x.S.graph
  wr_set Ω1 := x.S.sites.map π
  obtain ⟨_, _, hnR_le, hπ, hM1_iff, _, _⟩ := buildPerm_isVertPerm x.M_R x.S.graph.n
  have hSG1 : (Society.mk G1 Ω1).IsValid := relabelSociety_isValid hS hπ
  have hR_iff : ∀ v < x.S.graph.n, v ∈ x.R_bag ↔ π v < nR := fun v hv => by
    have h1 := Set.ext_iff.mp hMR_set v
    simp only [Wram.markSet, hMR_len, Set.mem_ofPred_eq, Finset.mem_coe] at h1
    rw [← h1, and_iff_right hv]; exact hM1_iff v hv
  have hLinked_G1 : IsLinkedBag G1 Ω1.toFinset (Finset.range nR) k :=
    cyl_relabel_isLinkedBag hS.1 hπ hnR_le hR_iff hLinked1
  have hSJ : (Society.mk x.outA2.J Ω1).IsValid := by
    obtain ⟨_, _, _, _, AJ, _, _, _, _⟩ := hA2_val.1.assemblies
    exact ⟨hA2_val.1.jValid, hSG1.2.1, fun v hv => AJ.toAssembly.ctx_lt v (hLinked_G1.1 (List.mem_toFinset.mpr hv))⟩
  have hM3 : 3 ≤ M := three_le_compactOrderBound m_rm k
  obtain ⟨_, _, hnB_le, _, _, _, _⟩ := buildPerm_isVertPerm x.outA2.M_B x.outA2.J.n
  let spC := cylMissCSpace C_disk k x.R_rim M x.S.size
  let xC1_inSz := x.outA2.J.size + x.outB1.T.size + x.R_T.encode.length + x.outB1.numC
  wr_set L1 := liftTimeConst C_disk 3 * (xC1_inSz + 1)
  obtain ⟨hJsz_le, hD1_sz, hL1_le, hspC_ge_L1, hD1_lt⟩ :=
    cylMissC_pre_bounds (w := w) (C_disk := C_disk) (k := k) (R_rim := x.R_rim) (M := M) (N := x.S.size)
      (gN := x.S.graph.n) (gM := x.S.graph.m) (jN := x.outA2.J.n) (jM := x.outA2.J.m)
      (tN := x.outB1.T.n) (tM := x.outB1.T.m) (numCT := x.outB1.numC) (rTLen := x.R_T.encode.length)
      (hpB2 := x.hpB2) (r := x.r) hM3 rfl
      (by have := hA2_val.1.jN_le; rwa [relabelGraph_n] at this)
      (by have := hA2_val.1.jM_le; rwa [relabelGraph_n, relabelGraph_m] at this)
      (by rw [hB1_val.1.tN]; exact hnB_le)
      (by have := hB1_val.1.tM_le; rwa [relabelGraph_m, relabelGraph_n] at this)
      (by have := hB1_val.1.numC_le; rwa [relabelGraph_n] at this)
      hRT_enc_le hhpFit
  change xC1_inSz + 1 ≤ 720 * U at hD1_sz
  change L1 ≤ 720 * liftTimeConst C_disk 3 * U at hL1_le
  change L1 + L1 ≤ spC at hspC_ge_L1
  change xC1_inSz + 2 < 2 ^ w at hD1_lt
  let xC1 : CylMissC1Input :=
    ⟨x.u, x.hpA2, x.hpB1, x.hpB2, x.rtPtr, x.outA2.J, Ω1, x.outA2.B, x.outA2.M_B,
     x.outB1, x.pad, x.R_T, (spC - (L1 + L1)) + x.r⟩
  have hxC1_valid : xC1.Valid w C_disk := by
    dsimp only [CylMissC1Input.Valid, xC1, CylMissC1Input.liftInSz]
    refine ⟨hu, hSJ, hA2_val.2.2.2.2.2.2.2.2.2.2.2.2.1, hA2_val.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hA2_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA2_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hB1_val.1, hB1_val.2.1, hB1_val.2.2.1, hB1_val.2.2.2.1,
      by have h1 := hB1_val.2.2.2.2; rw [← hpad_eq] at h1; exact h1,
      hRT_rend, hRT_cyl, hRT_dep, hrt1, hrt2, hD1_lt, ?_, hkW⟩
    dsimp only [L1, xC1_inSz, spC] at hspC_ge_L1 ⊢; wr_omega
  sep_apply (show Assn.free x.hpB2 (cylMissCSpace C_disk k x.R_rim M x.S.size + x.r) =
      Assn.free xC1.hpB2 ((liftTimeConst C_disk 3 * (xC1.liftInSz + 1) +
        liftTimeConst C_disk 3 * (xC1.liftInSz + 1)) + xC1.r) by
    dsimp only [xC1, CylMissC1Input.liftInSz]
    exact congrArg (Assn.free x.hpB2) (by dsimp only [L1, spC, xC1_inSz] at hspC_ge_L1 ⊢; wr_omega))
  sep_step from xC1 with hrj_lo hRJ_len hRJ_rend hRJ_cyl hRJ_dep hhp1_hi hhp1_eq -- hp1 := c1P(...)
  dsimp only [xC1, CylMissC1Input.liftInSz] at hrj_lo hRJ_len hRJ_rend hRJ_cyl hRJ_dep hhp1_hi hhp1_eq
  have hL1_eq : liftTimeConst C_disk 3 * (x.outA2.J.size + x.outB1.T.size + x.R_T.encode.length + x.outB1.numC + 1) = L1 := rfl
  rw [hL1_eq] at hRJ_len hhp1_hi
  have hA2_le_B2 : x.hpA2 ≤ x.hpB2 := by
    have := hB1_val.2.2.1; have := hB1_val.2.2.2.1; have := hB1_val.2.2.2.2; wr_omega
  let xC2_inSz := x.S.size + x.outA2.J.size + R_out.encode.length + x.outA2.numC
  have hD2_sz : xC2_inSz + 1 ≤ 725 * (liftTimeConst C_disk 3 + 1) * U := by
    have hncJ : x.outA2.numC ≤ x.S.graph.n := by have := hA2_val.1.numC_le; rwa [relabelGraph_n] at this
    have hMMN_U : M * M * x.S.size ≤ U := by
      have : M * M * x.S.size ≤ (M * M + 1) * (x.S.size + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      wr_omega
    have hN_U : x.S.size + 1 ≤ U := by
      have : x.S.size + 1 ≤ (M * M + 1) * (x.S.size + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
      wr_omega
    have h2MM : 2 * M * M * x.S.size = 2 * (M * M * x.S.size) := by ring
    have h4 : x.S.size + x.outA2.J.size + x.outA2.numC + 1 ≤ 4 * U := by
      change x.S.graph.n + x.S.graph.m + 1 ≤ _ at hN_U
      change x.S.graph.n + x.S.graph.m + (x.outA2.J.n + x.outA2.J.m) + x.outA2.numC + 1 ≤ 4 * U
      wr_omega
    have hR : R_out.encode.length ≤ 720 * liftTimeConst C_disk 3 * U := le_trans hRJ_len hL1_le
    have hsum : 4 * U + 720 * liftTimeConst C_disk 3 * U ≤ 725 * (liftTimeConst C_disk 3 + 1) * U := by
      have h1 : 4 + 720 * liftTimeConst C_disk 3 ≤ 725 * (liftTimeConst C_disk 3 + 1) := by wr_omega
      calc 4 * U + 720 * liftTimeConst C_disk 3 * U = (4 + 720 * liftTimeConst C_disk 3) * U := by ring
        _ ≤ (725 * (liftTimeConst C_disk 3 + 1)) * U := Nat.mul_le_mul_right U h1
        _ = 725 * (liftTimeConst C_disk 3 + 1) * U := by ring
    dsimp only [xC2_inSz]; wr_omega
  wr_set L2 := liftTimeConst C_disk (k - 1) * (xC2_inSz + 1)
  have hk40 : 40 ≤ k := by unfold k cylK; wr_omega
  obtain ⟨_, hL1L2_le, hcost_C_nat⟩ :=
    cylMissC_L1L2_bounds (C_disk := C_disk) (k := k) (R_rim := x.R_rim) (M := M) (N := x.S.size)
      (d1In := xC1_inSz) (d2In := xC2_inSz) hk40 hD1_sz hD2_sz
  have hD2_lt : xC2_inSz + 2 < 2 ^ w := by
    have hLk1 : 1 ≤ liftTimeConst C_disk (k - 1) := by unfold liftTimeConst; wr_omega
    have : 1 * (xC2_inSz + 1) ≤ L2 := Nat.mul_le_mul_right _ hLk1
    wr_omega
  have hD2_dep_eq : cylD x.u + 2 * (3 / 2) + 6 = 3 * x.u + 15 := by unfold cylD; wr_omega
  let xC2 : CylMissC2Input m_rm :=
    ⟨x.u, x.S, x.hpD, x.hp1, x.hpA1, x.hpA2, x.hpB2, outPtr, hp1,
     x.M_R, x.R_bag, x.outA2, R_out, (spC - (L1 + L1) - (L2 + L2)) + x.r⟩
  have hxC2_valid : xC2.Valid w C_disk := by
    dsimp only [CylMissC2Input.Valid, xC2, CylMissC2Input.liftInSz]
    refine ⟨hu, hS, hcross, hMR_len, hMR_set, hLinked1, hA2_val, hRJ_rend, hRJ_cyl,
      hD2_dep_eq ▸ hRJ_dep, hhpD1, hhp1A1, hA2_le_B2, hrj_lo, hhp1_eq, hD2_lt, ?_, hkW⟩
    dsimp only [L2, xC2_inSz, spC, k] at hL1L2_le hhpFit ⊢; wr_omega
  sep_apply (show Assn.free hp1 ((spC - (L1 + L1)) + x.r) =
      Assn.free xC2.hpC1 ((liftTimeConst C_disk (cylK xC2.u - 1) * (xC2.liftInSz + 1) +
        liftTimeConst C_disk (cylK xC2.u - 1) * (xC2.liftInSz + 1)) + xC2.r) by
    dsimp only [xC2, CylMissC2Input.liftInSz]
    exact congrArg (Assn.free hp1) (by dsimp only [L2, xC2_inSz, spC, k] at hL1L2_le ⊢; wr_omega))
  sep_step from xC2 with hout2_lo hR2_rend hR2_cyl hR2_dep hhp2_hi hhp2_eq -- hp2 := c2P(...)
  dsimp only [xC2, CylMissC2Input.liftInSz] at hout2_lo hhp2_hi hhp2_eq
  sep_apply cylM_free_drop
  have hout2_ge : x.hpB2 ≤ outPtr_1 := by wr_omega
  have hhp2_sp : hp2 ≤ x.hpB2 + cylMissCSpace C_disk k x.R_rim M x.S.size := by
    dsimp only [L2, xC2_inSz, spC, k] at hL1L2_le hhp2_hi ⊢; wr_omega
  have hcost_z : ((152 * L1 + 152 * L2 + 1500 : ℕ) : ℤ) ≤ (cylMissCCost C_disk k x.R_rim M x.S.size : ℤ) :=
    Int.ofNat_le.mpr hcost_C_nat
  sep_step -- return hp2
  subst hPost; dsimp only [cylMainMissCSpec]
  sep_exists h, infoPtr, outPtr_1, R_out_1
  · dsimp only [xC1, xC2, CylMissC1Input.liftInSz, CylMissC2Input.liftInSz, L1, L2, xC1_inSz, xC2_inSz, k] at hcost_z ⊢
    push_cast at hcost_z ⊢
    wr_omega

end

end

end MinorDecomp
