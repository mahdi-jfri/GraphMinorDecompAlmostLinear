module

public import MinorDecomp.Society.CylStageC
import WordRAM.Std.ListFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pure mathematical and budget lemmas for `cylMain` (Lemma 8.1)

This file collects the non-`SE` helper lemmas used by `MinorDecomp/Society/CylMain.lean` to verify
the top-level `Cylinder` program (`lem:promised-cylinder`):

- `cylMain_miss_all_bounds`: proves that `cylBudget` covers the sum of space budgets, the sum of
  time costs, and the parameter fit bounds (`M`, `2k`, `b`) of all five non-rural stages.
- `cylMain_hit_credits` and `cylMain_miss_credits`: integer credit inequalities for the hit and
  miss branches, factored out of `sep_*` proofs.
- `cylM_free12_split`, `cylMain_disk_hit_collapse`, `cylMain_disk_miss_collapse`, and
  `cylMain_miss_final_collapse`: separation-logic block/free merging helpers.
- `cylMain_stageB1_math`: pure validity, size, and address-fit obligations entering Stage B1.
- `cylMain_stageB2_math` and `cylMain_stageB2_fits`: pure `FindRim` precondition bridge
  (`RimHypotheses`, `FourNeighbourOff`, `T_rim ≤ R_rim`, `(T, Ω₂).IsValid`) and pointer fits
  entering Stage B2.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

section
attribute [local irreducible] compactOrderBound sumBoundCost rimBudgetRange
  cylCompactOnRelabBudget linkedBagTimeConst liftTimeConst cylBudget
  cylMissA1Space cylMissA2Space cylMissB1Space cylMissB2Space cylMissCSpace
  cylMissA1Cost cylMissA2Cost cylMissB1Cost cylMissB2Cost cylMissCCost cylRelabelSocSpace

/-- Budget arithmetic for the five non-rural stages of Lemma 8.1 (`Cylinder`): `cylBudget`
dominates the combined space, combined time cost, and parameter bounds `M`, `2k`, `b`. -/
lemma cylMain_miss_all_bounds {C'_lean C_disk u : ℕ}
    {C_lean m_rm T_m : ℕ → ℕ} {T_rm T_rim : ℕ × ℕ → ℕ → ℕ} {S : Society}
    (hu : 4 ≤ u) (hΩ_le : S.sites.length ≤ S.graph.n) :
    let k := cylK u
    let M := cylM m_rm u
    let R_rim := rimBudgetRange T_rim m_rm u S.size
    let Btot := cylBudget C_lean C'_lean C_disk m_rm T_m T_rm T_rim u S.size
    let tDisk := C_disk * (S.size + 1)
    let spA1 := cylMissA1Space C_lean C'_lean T_m u S
    let spA2 := cylMissA2Space C_disk m_rm T_rm u S.size
    let spB1 := cylMissB1Space M S.size
    let spB2 := cylMissB2Space R_rim M S.size
    let spC := cylMissCSpace C_disk k R_rim M S.size
    3 ≤ M ∧
    12 + tDisk + spA1 + spA2 + spB1 + spB2 + spC + 20 ≤ Btot ∧
    tDisk + cylMissA1Cost C_lean C'_lean T_m u S +
      cylMissA2Cost C_disk m_rm T_rm u S.size + cylMissB1Cost M S.size +
      cylMissB2Cost R_rim M S.size + cylMissCCost C_disk k R_rim M S.size + 250 ≤ Btot ∧
    compactOrderBound m_rm k ≤ Btot ∧ 2 * k ≤ Btot ∧ cylB m_rm u ≤ Btot := by
  intro k M R_rim Btot tDisk spA1 spA2 spB1 spB2 spC
  wr_set U := R_rim + (M * M + 1) * (S.size + 1)
  obtain ⟨hM3, hk40, _, hL3, hLk, hB_main, _⟩ :=
    cyl_miss_budget_bounds (C_lean := C_lean) (C'_lean := C'_lean) (C_disk := C_disk)
      (m_rm := m_rm) (T_m := T_m) (T_rm := T_rm) (T_rim := T_rim) (N := S.size) hu
  change 3 ≤ M at hM3
  change 40 ≤ k at hk40
  change 200 * (k + 1) + 12000 * C_disk + 6000 ≤ liftTimeConst C_disk k at hLk
  change 200000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * U +
    linkedBagTimeConst C_lean C'_lean k * (S.size + 1) +
    sumBoundCost T_m k + cylCompactOnRelabBudget m_rm T_rm k S.size ≤ Btot at hB_main
  wr_set Lprod := (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1)
  have hLprod_ge : 10000000 ≤ Lprod := by
    have := Nat.mul_le_mul (show 14000 ≤ liftTimeConst C_disk k + 1 by wr_omega)
      (show 6800 ≤ liftTimeConst C_disk 3 + 1 by wr_omega); wr_omega
  have hCdisk_Lprod : C_disk ≤ Lprod := by
    calc C_disk = 1 * C_disk := (Nat.one_mul _).symm
      _ ≤ Lprod := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have hU_ge1 : 1 ≤ U := by
    have : 1 ≤ (M * M + 1) * (S.size + 1) := Nat.mul_pos (by wr_omega) (Nat.succ_pos _)
    wr_omega
  have hMMN_U : (M * M + 1) * (S.size + 1) ≤ U := Nat.le_add_left _ _
  have hN_U : S.size + 1 ≤ U := le_trans (Nat.le_mul_of_pos_left _ (by wr_omega)) hMMN_U
  have h200k : 200000 * (Lprod * U) =
      200000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * U := by
    dsimp only [Lprod]; ring
  have hDisk_le : tDisk ≤ Lprod * U := Nat.mul_le_mul hCdisk_Lprod hN_U
  have hRel_le : cylRelabelSocSpace S.graph.n S.graph.m S.sites.length ≤ 4 * U := by
    unfold cylRelabelSocSpace; change S.graph.n + S.graph.m + 1 ≤ _ at hN_U; wr_omega
  have hA2_ov : (2 * C_disk + 20) * (M * M + 1) * (S.size + 1) ≤ 3 * (Lprod * U) := by
    calc _ = (2 * C_disk + 20) * ((M * M + 1) * (S.size + 1)) := by first | (clear_value *; ring1) | ring
      _ ≤ (3 * Lprod) * U := Nat.mul_le_mul (by wr_omega) hMMN_U
      _ = 3 * (Lprod * U) := by first | (clear_value *; ring1) | ring
  have hB1_le : spB1 ≤ Lprod * U := by
    unfold spB1 cylMissB1Space
    have h1 : 200 * (M * M + 1) * (S.size + 1) + 100 ≤ 300 * U := by
      have : 200 * (M * M + 1) * (S.size + 1) = 200 * ((M * M + 1) * (S.size + 1)) := by first | (clear_value *; ring1) | ring
      wr_omega
    exact le_trans h1 (Nat.mul_le_mul_right U (by wr_omega))
  have hB2_le : spB2 ≤ Lprod * U := by
    unfold spB2 cylMissB2Space; change 4000 * U + 100 ≤ Lprod * U
    exact le_trans (show 4000 * U + 100 ≤ 4100 * U by wr_omega) (Nat.mul_le_mul_right U (by wr_omega))
  have hC_le : spC = 2000 * (Lprod * U) := by
    unfold spC cylMissCSpace; dsimp only [Lprod, U]; ring
  have hconst : 12 + 4 * U + 1 + 10 + 20 ≤ Lprod * U :=
    le_trans (show 12 + 4 * U + 1 + 10 + 20 ≤ 50 * U by wr_omega) (Nat.mul_le_mul_right U (by wr_omega))
  have hsp_tot : 12 + tDisk + spA1 + spA2 + spB1 + spB2 + spC + 20 ≤ Btot := by
    unfold spA1 cylMissA1Space spA2 cylMissA2Space
    change 12 + tDisk + (linkedBagTimeConst C_lean C'_lean k * (S.size + 1) +
        cylRelabelSocSpace S.graph.n S.graph.m S.sites.length + (1 + sumBoundCost T_m k)) +
        (10 + cylCompactOnRelabBudget m_rm T_rm k S.size +
          (2 * C_disk + 20) * (M * M + 1) * (S.size + 1)) +
        spB1 + spB2 + spC + 20 ≤ Btot
    wr_omega
  have h80k : 80 * k ≤ Lprod * U :=
    le_trans (by wr_omega : 80 * k ≤ liftTimeConst C_disk k + 1)
      (le_trans (Nat.le_mul_of_pos_right _ (by wr_omega)) (Nat.le_mul_of_pos_right _ hU_ge1))
  have hA2c : (2 * C_disk + 300) * (M * M + 1) * (S.size + 1) ≤ 3 * (Lprod * U) := by
    calc _ = (2 * C_disk + 300) * ((M * M + 1) * (S.size + 1)) := by first | (clear_value *; ring1) | ring
      _ ≤ (3 * Lprod) * U := Nat.mul_le_mul (by wr_omega) hMMN_U
      _ = 3 * (Lprod * U) := by first | (clear_value *; ring1) | ring
  have hB1c : 10000 * (M * M + 1) * (S.size + 1) + 2500 ≤ Lprod * U := by
    have h1 : 10000 * (M * M + 1) * (S.size + 1) + 2500 ≤ 12500 * U := by
      have hmul : 10000 * (M * M + 1) * (S.size + 1) =
          10000 * ((M * M + 1) * (S.size + 1)) := by first | (clear_value *; ring1) | ring
      wr_linarith only [hMMN_U, hU_ge1, hmul]
    exact le_trans h1 (Nat.mul_le_mul_right U (by wr_linarith only [hLprod_ge]))
  have hB2c : 400000 * U + 50000 ≤ Lprod * U :=
    le_trans (show 400000 * U + 50000 ≤ 450000 * U by wr_linarith only [hU_ge1])
      (Nat.mul_le_mul_right U (by wr_linarith only [hLprod_ge]))
  have hCc : 120000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * U + 1500 ≤
      121000 * (Lprod * U) := by
    have h1 : 120000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * U =
        120000 * (Lprod * U) := by dsimp only [Lprod]; ring
    have h2 : 1500 ≤ Lprod * U :=
      le_trans (by wr_linarith only [hLprod_ge]) (Nat.le_mul_of_pos_right Lprod hU_ge1)
    wr_linarith only [h1, h2]
  have hsmall :
      130 * S.graph.n + 110 * S.graph.m + 40 * S.sites.length + 300 + 600 + 600 + 250 ≤
        Lprod * U := by
    have h1 : 130 * S.graph.n + 110 * S.graph.m + 40 * S.sites.length + 1750 ≤ 2000 * U := by
      change S.graph.n + S.graph.m + 1 ≤ U at hN_U; wr_linarith only [hN_U, hΩ_le, hU_ge1]
    exact le_trans h1 (Nat.mul_le_mul_right U (by wr_linarith only [hLprod_ge]))
  have hcost_tot : tDisk + cylMissA1Cost C_lean C'_lean T_m u S +
      cylMissA2Cost C_disk m_rm T_rm u S.size + cylMissB1Cost M S.size +
      cylMissB2Cost R_rim M S.size + cylMissCCost C_disk k R_rim M S.size + 250 ≤ Btot := by
    have hA1c_eq : cylMissA1Cost C_lean C'_lean T_m u S =
        linkedBagTimeConst C_lean C'_lean k * (S.size + 1) +
        (130 * S.graph.n + 110 * S.graph.m + 40 * S.sites.length + 300) +
        sumBoundCost T_m k + 80 * k + 600 := by
      unfold cylMissA1Cost cylRelabelSocCost; rfl
    have hA2c_eq : cylMissA2Cost C_disk m_rm T_rm u S.size =
        cylCompactOnRelabBudget m_rm T_rm k S.size +
        (2 * C_disk + 300) * (M * M + 1) * (S.size + 1) + 600 := by
      unfold cylMissA2Cost; rfl
    have hB1c_eq : cylMissB1Cost M S.size = 10000 * (M * M + 1) * (S.size + 1) + 2500 := by
      unfold cylMissB1Cost; rfl
    have hB2c_eq : cylMissB2Cost R_rim M S.size = 400000 * U + 50000 := by
      unfold cylMissB2Cost; rfl
    have hCc_eq : cylMissCCost C_disk k R_rim M S.size =
        120000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * U + 1500 := by
      unfold cylMissCCost; rfl
    rw [hA1c_eq, hA2c_eq, hB1c_eq, hB2c_eq, hCc_eq]
    wr_linarith only [hB_main, h200k, hDisk_le, h80k, hA2c, hB1c, hB2c, hCc, hsmall]
  have h10LU_Btot : 10 * (Lprod * U) ≤ Btot := by
    have h200 : 10 * (Lprod * U) ≤ 200000 * (Lprod * U) := Nat.mul_le_mul_right _ (by decide)
    rw [h200k] at h200
    exact le_trans h200
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) hB_main)))
  have hM_le : M ≤ Btot := by
    have h1 : M ≤ M * M := Nat.le_mul_self M
    have h2 : M * M ≤ U :=
      le_trans (Nat.le_succ _) (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hMMN_U)
    have h3 : U ≤ Lprod * U := Nat.le_mul_of_pos_left U (by wr_linarith only [hLprod_ge])
    wr_linarith only [h1, h2, h3, h10LU_Btot]
  have h2k_le : 2 * k ≤ Btot := by
    have h1 : 2 * k ≤ Lprod :=
      le_trans (by wr_linarith only [hLk]) (Nat.le_mul_of_pos_right _ (by wr_linarith only [hL3]))
    have h2 : Lprod ≤ Lprod * U := Nat.le_mul_of_pos_right Lprod hU_ge1
    wr_linarith only [h1, h2, h10LU_Btot]
  have hb_le : cylB m_rm u ≤ Btot := by
    have h1 : cylB m_rm u ≤ 6 * k + 3 * M := by
      unfold cylB cylM; change 3 * (2 * k - 2 + M) ≤ _; wr_omega
    have h2 : 6 * k ≤ Lprod :=
      le_trans (by wr_linarith only [hLk]) (Nat.le_mul_of_pos_right _ (by wr_linarith only [hL3]))
    have h3 : 3 * M ≤ 3 * U := by
      have hm1 : M ≤ M * M := Nat.le_mul_self M
      have hm2 : M * M ≤ U :=
        le_trans (Nat.le_succ _) (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hMMN_U)
      wr_linarith only [hm1, hm2]
    have h4 : Lprod ≤ Lprod * U := Nat.le_mul_of_pos_right Lprod hU_ge1
    have h5 : U ≤ Lprod * U := Nat.le_mul_of_pos_left U (by wr_linarith only [hLprod_ge])
    wr_linarith only [h1, h2, h3, h4, h5, h10LU_Btot]
  exact ⟨hM3, hsp_tot, hcost_tot, hM_le, h2k_le, hb_le⟩

end

/-! ## Credit and heap-merging helpers -/

/-- Integer credit sufficiency for the `Disk` hit branch of `cylMain`. -/
lemma cylMain_hit_credits {Btot C_disk sz rLen : ℕ}
    (hB : 100 * C_disk * (sz + 1) + 10000 ≤ Btot)
    (hr : rLen ≤ C_disk * (sz + 1)) :
    0 ≤ (Btot : ℤ) - ((C_disk * (sz + 1) : ℕ) : ℤ) - ((30 * rLen + 760 : ℕ) : ℤ) - 100 := by
  have h1 : 100 * (C_disk * (sz + 1)) = 100 * C_disk * (sz + 1) := by ring
  have hnat : C_disk * (sz + 1) + (30 * rLen + 760) + 100 ≤ Btot := by wr_linarith only [hB, hr, h1]
  have hz : ((C_disk * (sz + 1) : ℕ) : ℤ) + ((30 * rLen + 760 : ℕ) : ℤ) + 100 ≤ (Btot : ℤ) := by
    exact_mod_cast hnat
  wr_linarith only [hz]

/-- Integer credit sufficiency for the five-stage `Disk` miss branch of `cylMain`. -/
lemma cylMain_miss_credits {Btot tD cA1 cA2 cB1 cB2 cC ov : ℕ}
    (hcost : tD + cA1 + cA2 + cB1 + cB2 + cC + 250 ≤ Btot) (hov : ov ≤ 250) :
    0 ≤ (Btot : ℤ) - (tD : ℤ) - (cA1 : ℤ) - (cA2 : ℤ) - (cB1 : ℤ) - (cB2 : ℤ) - (cC : ℤ) -
      (ov : ℤ) := by
  wr_omega

/-- Split `Assn.free h 12` into the 2-word output header `(h, h+1)` and the 10-word `infoPtr`
record at `h + 2 .. h + 11`. -/
lemma cylM_free12_split (h : ℕ) :
    Assn.free h 12 =
      (h ↦ 0) * (h + 1 ↦ 0) *
      (h + 2 ↦ 0) * (h + 2 + 1 ↦ 0) * (h + 2 + 2 ↦ 0) * (h + 2 + 3 ↦ 0) *
      (h + 2 + 4 ↦ 0) * (h + 2 + 5 ↦ 0) * (h + 2 + 6 ↦ 0) * (h + 2 + 7 ↦ 0) *
      (h + 2 + 8 ↦ 0) * (h + 2 + 9 ↦ 0) := by
  change Assn.list h [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = _
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl

/-- Collapse the `infoPtr` block and `Disk` hit output into `Assn.block (h + 2) (vD - (h + 2))`. -/
lemma cylMain_disk_hit_collapse {h bPtr outPtr vD : ℕ} {M_B : List ℕ} {R_G : Rendition}
    (h1 : h + 12 + 4 ≤ bPtr) (h2 : bPtr + M_B.length ≤ outPtr)
    (h3 : outPtr + R_G.encode.length ≤ vD) :
    Assn.block (h + 2) 10 *
    (h + 12 ↦ 1) * (h + 12 + 1 ↦ bPtr) * (h + 12 + 2 ↦ outPtr) * (h + 12 + 3 ↦ R_G.encode.length) *
    Assn.block (h + 12 + 4) (bPtr - (h + 12 + 4)) * Assn.list bPtr M_B *
    Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) * Assn.list outPtr R_G.encode *
    Assn.block (outPtr + R_G.encode.length) (vD - (outPtr + R_G.encode.length)) ≤
    Assn.block (h + 2) (vD - (h + 2)) := by
  calc _ ≤ Assn.block (h + 2) 10 *
            Assn.block (h + 12) 1 * Assn.block (h + 12 + 1) 1 *
            Assn.block (h + 12 + 2) 1 * Assn.block (h + 12 + 3) 1 *
            Assn.block (h + 12 + 4) (bPtr - (h + 12 + 4)) * Assn.block bPtr M_B.length *
            Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) *
            Assn.block outPtr R_G.encode.length *
            Assn.block (outPtr + R_G.encode.length) (vD - (outPtr + R_G.encode.length)) :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le
                  (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le
                      (Assn.mul_le_mul_of_le
                        (Assn.mul_le_mul_of_le
                          (Assn.mul_le_mul_of_le le_rfl (cylM_pt_le_block _ _))
                          (cylM_pt_le_block _ _))
                        (cylM_pt_le_block _ _))
                      (cylM_pt_le_block _ _))
                    le_rfl)
                  (Assn.list_le_block rfl))
                le_rfl)
              (Assn.list_le_block rfl))
            le_rfl
    _ = Assn.block (h + 2) (vD - (h + 2)) := by
        rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
          cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
          cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega)]
        exact congrArg (Assn.block (h + 2)) (by wr_omega)

/-- Collapse the `Disk` miss output into `Assn.block (h + 12) (vD - (h + 12))`. -/
lemma cylMain_disk_miss_collapse {h bPtr outPtr vD : ℕ} {M_B : List ℕ}
    (h1 : h + 12 + 4 ≤ bPtr) (h2 : bPtr + M_B.length ≤ outPtr) (h3 : outPtr ≤ vD) :
    (h + 12 ↦ 0) * (h + 12 + 1 ↦ bPtr) * (h + 12 + 2 ↦ outPtr) * (h + 12 + 3 ↦ 0) *
    Assn.block (h + 12 + 4) (bPtr - (h + 12 + 4)) * Assn.list bPtr M_B *
    Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) *
    Assn.block outPtr (vD - outPtr) ≤ Assn.block (h + 12) (vD - (h + 12)) := by
  calc _ ≤ Assn.block (h + 12) 1 * Assn.block (h + 12 + 1) 1 *
            Assn.block (h + 12 + 2) 1 * Assn.block (h + 12 + 3) 1 *
            Assn.block (h + 12 + 4) (bPtr - (h + 12 + 4)) * Assn.block bPtr M_B.length *
            Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) *
            Assn.block outPtr (vD - outPtr) :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le
                  (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le
                      (Assn.mul_le_mul_of_le (cylM_pt_le_block _ _) (cylM_pt_le_block _ _))
                      (cylM_pt_le_block _ _))
                    (cylM_pt_le_block _ _))
                  le_rfl)
                (Assn.list_le_block rfl))
              le_rfl)
            le_rfl
    _ = Assn.block (h + 12) (vD - (h + 12)) := by
        rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
          cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
          cylM_block_merge (by wr_omega)]
        exact congrArg (Assn.block (h + 12)) (by wr_omega)

/-- Merge the `infoPtr` block, `Disk` miss block, and Stage C prefix block into
`Assn.block (h + 2) (outPtr - (h + 2))`. -/
lemma cylMain_miss_final_collapse {h vD outPtr : ℕ} (h1 : h + 12 ≤ vD) (h2 : vD ≤ outPtr) :
    Assn.block (h + 2) 10 * Assn.block (h + 12) (vD - (h + 12)) * Assn.block vD (outPtr - vD) =
      Assn.block (h + 2) (outPtr - (h + 2)) := by
  rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega)]
  exact congrArg (Assn.block (h + 2)) (by wr_omega)

/-! ## Pure mathematical bridges for Stages B1 and B2 -/

/-- Pure mathematical and address-fit bridge from Stages A1/A2 outputs to the Stage B1
preconditions (`(J, Ω₁).IsValid`, `J.size ≤ 2 * M^2 * S.size`, `IsLinkedBag J Ω₁ B 4`,
and fit bounds for `J`, `Ω₁`, `M_B`). -/
lemma cylMain_stageB1_math {w u hp1 hpA1 hpA2 spB1 remB1 : ℕ} {m_rm : ℕ → ℕ}
    {S : Society} {M_R : List ℕ} {R : Finset ℕ} {outA2 : CylA2Out}
    (hS : S.IsValid) (hM3 : 3 ≤ cylM m_rm u)
    (hΩ4 : 4 ≤ S.sites.length) (hΩ_le : S.sites.length ≤ S.graph.n)
    (hMR_len : M_R.length = S.graph.n) (hMR_set : Wram.markSet M_R = (R : Set ℕ))
    (hLinked_R : IsLinkedBag S.graph S.sites.toFinset R (cylK u))
    (hhpA1_lo : hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length ≤ hpA1)
    (hA2 : outA2.Valid m_rm u S M_R hpA1 hpA2)
    (hfit_B1 : hpA2 + spB1 + remB1 < 2 ^ w) :
    let M := cylM m_rm u
    let π : ℕ → ℕ := fun v => (buildPermArr M_R S.graph.n).getD v 0
    let Ω1 := S.sites.map π
    4 ≤ Ω1.length ∧ Ω1.length ≤ S.size ∧
    (Society.mk outA2.J Ω1).IsValid ∧
    outA2.J.size ≤ 2 * M * M * S.size ∧
    outA2.M_B.length = outA2.J.n ∧
    Wram.markSet outA2.M_B = (outA2.B : Set ℕ) ∧
    IsLinkedBag outA2.J Ω1.toFinset outA2.B 4 ∧
    outA2.stPtr + 3 + outA2.J.encode.length < 2 ^ w ∧
    hp1 + S.graph.n + S.graph.n + S.graph.encode.length + (encList Ω1).length < 2 ^ w ∧
    outA2.bPtr + outA2.J.n < 2 ^ w := by
  intro M π Ω1
  wr_set G1 := relabelGraph π S.graph
  wr_set nR := buildPermCount M_R S.graph.n
  obtain ⟨_, _, hnR_le, hπ, hM1_iff, _, _⟩ := buildPerm_isVertPerm M_R S.graph.n
  have hR_iff : ∀ v < S.graph.n, v ∈ R ↔ π v < nR := fun v hv => by
    have h1 := Set.ext_iff.mp hMR_set v
    simp only [Wram.markSet, hMR_len, Set.mem_ofPred_eq, Finset.mem_coe] at h1
    rw [← h1, and_iff_right hv]; exact hM1_iff v hv
  have hSG1 : (Society.mk G1 Ω1).IsValid := relabelSociety_isValid hS hπ
  have hLinked_G1 : IsLinkedBag G1 Ω1.toFinset (Finset.range nR) (cylK u) :=
    cyl_relabel_isLinkedBag hS.1 hπ hnR_le hR_iff hLinked_R
  have hSJ : (Society.mk outA2.J Ω1).IsValid := by
    obtain ⟨_, _, _, _, AJ, _, _, _, _⟩ := hA2.1.assemblies
    exact ⟨hA2.1.jValid, hSG1.2.1,
      fun v hv => AJ.toAssembly.ctx_lt v (hLinked_G1.1 (List.mem_toFinset.mpr hv))⟩
  have hM3' : 3 ≤ M := hM3
  have hMM : 1 + M ≤ M * M := by have := Nat.mul_le_mul_right M hM3'; wr_omega
  have hJsz_le : outA2.J.size ≤ 2 * M * M * S.size := by
    have h1 := hA2.1.jN_le; have h2 := hA2.1.jM_le
    rw [relabelGraph_n] at h1 h2; rw [relabelGraph_m] at h2
    change outA2.J.n ≤ S.graph.n + S.graph.n * M at h1
    change outA2.J.m ≤ S.graph.m + S.graph.n * (M * M) at h2
    have h2MM : 2 * M * M = 2 * (M * M) := by ring
    have ha : S.graph.n * (1 + M + M * M) ≤ S.graph.n * (2 * M * M) :=
      Nat.mul_le_mul_left _ (by rw [h2MM]; wr_omega)
    have ha' : S.graph.n + S.graph.n * M + S.graph.n * (M * M) =
        S.graph.n * (1 + M + M * M) := by ring
    have hb : S.graph.m ≤ S.graph.m * (2 * M * M) := Nat.le_mul_of_pos_right _ (by rw [h2MM]; wr_omega)
    have hc : S.graph.n * (2 * M * M) + S.graph.m * (2 * M * M) = 2 * M * M * S.size := by
      change _ = 2 * M * M * (S.graph.n + S.graph.m); ring
    change outA2.J.n + outA2.J.m ≤ _; wr_omega
  have hΩ1len : Ω1.length = S.sites.length := List.length_map ..
  have hΩ1_4 : 4 ≤ Ω1.length := by wr_omega
  have hΩ1_gSz : Ω1.length ≤ S.size := by change Ω1.length ≤ S.graph.n + S.graph.m; wr_omega
  have hΩ1enc : (encList Ω1).length = 1 + S.sites.length := by simp [encList, hΩ1len]; wr_omega
  have hGenc : S.graph.encode.length = 2 + 2 * S.graph.m := graph_encode_length S.graph
  have hspRel1_def : cylRelabelSocSpace S.graph.n S.graph.m S.sites.length =
      S.graph.n + S.graph.n + S.graph.encode.length + (1 + S.sites.length) := by
    unfold cylRelabelSocSpace; rw [hGenc]
  obtain ⟨_, _, _, _, _, h5, h6, h7, h8, h9, _, h11, hMB2_len, hMB2_set, hBagB, _⟩ := hA2
  have hjFit_B1 : outA2.stPtr + 3 + outA2.J.encode.length < 2 ^ w := by wr_omega
  have hom1Fit_B1 : hp1 + S.graph.n + S.graph.n + S.graph.encode.length + (encList Ω1).length < 2 ^ w := by
    wr_omega
  have hbFit_B1 : outA2.bPtr + outA2.J.n < 2 ^ w := by wr_omega
  exact ⟨hΩ1_4, hΩ1_gSz, hSJ, hJsz_le, hMB2_len, hMB2_set, hBagB.1, hjFit_B1, hom1Fit_B1, hbFit_B1⟩

/-- Pure mathematical bridge from Stages A1/A2/B1 outputs to the `FindRim` preconditions of
Stage B2 (`RimHypotheses`, `FourNeighbourOff`, `T_rim ≤ R_rim`, and `(T, Ω₂).IsValid`). -/
lemma cylMain_stageB2_math {m_rm : ℕ → ℕ} {T_rim : ℕ × ℕ → ℕ → ℕ} {u hpA1 hpA2 hpB1 : ℕ}
    {S : Society} {M_R : List ℕ} {R : Finset ℕ} {outA2 : CylA2Out} {outB1 : CylB1Out}
    (hu : 4 ≤ u) (hS : S.IsValid)
    (hnoCr : ¬ ∃ Tr : Transaction, Tr.IsImproperTransaction S ∧ Tr.IsCrooked S.sites ∧
      Tr.paths.length = u)
    (hΩ4 : 4 ≤ S.sites.length) (hΩ_le : S.sites.length ≤ S.graph.n)
    (hM3 : 3 ≤ cylM m_rm u)
    (hMR_len : M_R.length = S.graph.n) (hMR_set : Wram.markSet M_R = (R : Set ℕ))
    (hLinked_R : IsLinkedBag S.graph S.sites.toFinset R (cylK u))
    (hA2 : outA2.Valid m_rm u S M_R hpA1 hpA2)
    (hB1 : outB1.Valid S.size outA2.J
      (S.sites.map fun v => (buildPermArr M_R S.graph.n).getD v 0)
      outA2.M_B hpA2 hpB1) :
    let π : ℕ → ℕ := fun v => (buildPermArr M_R S.graph.n).getD v 0
    let Ω1 := S.sites.map π
    let σ : ℕ → ℕ := fun v => (buildPermArr outA2.M_B outA2.J.n).getD v 0
    let Ω2 := Ω1.map σ
    let pad := cylPadCount outB1.T S.size
    let M := cylM m_rm u
    let R_rim := rimBudgetRange T_rim m_rm u S.size
    (Society.mk outB1.T Ω2).IsValid ∧
    outA2.J.n ≤ S.graph.n + S.graph.n * M ∧ outA2.J.m ≤ S.graph.m + S.graph.n * (M * M) ∧
    outB1.T.n ≤ outA2.J.n ∧ outB1.T.m ≤ outA2.J.m + 3 * outA2.J.n ∧
    FourNeighbourOff outB1.T Ω2 ∧
    RimHypotheses (padLoops outB1.T Ω2 pad) Ω2 (cylD u) (cylB m_rm u) ∧
    T_rim (cylD u, cylB m_rm u) (Society.mk (padLoops outB1.T Ω2 pad) Ω2).size ≤ R_rim := by
  intro π Ω1 σ Ω2 pad M R_rim
  obtain ⟨hCProps, _, _, _, _, _, _, _, _, _, _, _, hMB2_len, hMB2_set, hBagB, hJcross⟩ := hA2
  obtain ⟨hTProps, _, _, _, _⟩ := hB1
  wr_set G1 := relabelGraph π S.graph
  wr_set nR := buildPermCount M_R S.graph.n
  wr_set J2 := relabelGraph σ outA2.J
  wr_set nB := buildPermCount outA2.M_B outA2.J.n
  obtain ⟨_, _, hnR_le, hπ, hM1_iff, _, _⟩ := buildPerm_isVertPerm M_R S.graph.n
  have hR_iff : ∀ v < S.graph.n, v ∈ R ↔ π v < nR := fun v hv => by
    have h1 := Set.ext_iff.mp hMR_set v
    simp only [Wram.markSet, hMR_len, Set.mem_ofPred_eq, Finset.mem_coe] at h1
    rw [← h1, and_iff_right hv]; exact hM1_iff v hv
  have hSG1 : (Society.mk G1 Ω1).IsValid := relabelSociety_isValid hS hπ
  have hLinked_G1 : IsLinkedBag G1 Ω1.toFinset (Finset.range nR) (cylK u) :=
    cyl_relabel_isLinkedBag hS.1 hπ hnR_le hR_iff hLinked_R
  obtain ⟨_, _, _, _, AJ, _, _, _, _⟩ := hCProps.assemblies
  have hSJ : (Society.mk outA2.J Ω1).IsValid :=
    ⟨hCProps.jValid, hSG1.2.1,
      fun v hv => AJ.toAssembly.ctx_lt v (hLinked_G1.1 (List.mem_toFinset.mpr hv))⟩
  obtain ⟨_, _, hnB_le, hσ, hM2_iff, _, _⟩ := buildPerm_isVertPerm outA2.M_B outA2.J.n
  have hB_iff : ∀ v < outA2.J.n, v ∈ outA2.B ↔ σ v < nB := fun v hv => by
    have h1 := Set.ext_iff.mp hMB2_set v
    simp only [Wram.markSet, hMB2_len, Set.mem_ofPred_eq, Finset.mem_coe] at h1
    rw [← h1, and_iff_right hv]; exact hM2_iff v hv
  have hSJ2 : (Society.mk J2 Ω2).IsValid := relabelSociety_isValid hSJ hσ
  have hLinked_J2 : IsLinkedBag J2 Ω2.toFinset (Finset.range nB) 4 :=
    cyl_relabel_isLinkedBag hSJ.1 hσ hnB_le hB_iff hBagB.1
  have hnoCr_G1 : ¬ ∃ Tr : Transaction, Tr.IsImproperTransaction ⟨G1, Ω1⟩ ∧ Tr.IsCrooked Ω1 ∧
      Tr.paths.length = u := by
    intro h; exact hnoCr ((relabelSociety_improperCrooked_iff hS hπ).mp h)
  obtain ⟨W, hW_emb⟩ := cylCompact_id_witness hSG1.1 hnR_le hLinked_G1 hCProps
  obtain ⟨_, _, _, AJ2, AT, _, htfT, _, _⟩ := hTProps.edgeAssm
  have hTn_eq : outB1.T.n = nB := hTProps.tN
  have hRimH : RimHypotheses (padLoops outB1.T Ω2 pad) Ω2 (cylD u) (cylB m_rm u) := by
    have hk_eq : cylK u = 2 * (3 * u + 7) + 2 := by unfold cylK; wr_omega
    have hb_eq : cylB m_rm u =
        3 * (2 * (2 * (3 * u + 7) + 2) - 2 + compactOrderBound m_rm (2 * (3 * u + 7) + 2)) := by
      unfold cylB cylM; rw [hk_eq]
    have hΩ1_W' : ∀ (k0 : ℕ) (hk : k0 = 2 * (3 * u + 7) + 2)
        (W0 : CompactionWitness G1 Ω1.toFinset k0 (compactOrderBound m_rm k0) outA2.J),
        (∀ v ∈ Finset.range nR, W0.embR v = v) → Ω1.map (hk ▸ W0).embR = Ω1 := by
      intro k0 hk W0 h0; subst hk
      conv_rhs => rw [← List.map_id Ω1]
      exact List.map_congr_left fun v hv => h0 v (hLinked_G1.1 (List.mem_toFinset.mpr hv))
    have hΩ1_W : Ω1.map (hk_eq ▸ W).embR = Ω1 := hΩ1_W' (cylK u) hk_eq W hW_emb
    have hRim_aux : ∀ (n0 : ℕ) (hn : n0 ≤ outA2.J.n)
        (hL : IsLinkedBag J2 Ω2.toFinset (Finset.range n0) 4)
        (hAdj : outB1.T.adj = J2.torso (Finset.range n0))
        (base0 : Graph) (numC0 : ℕ) (ports0 : Fin numC0 → Finset ℕ)
        (PJ0 PT0 : (i : Fin numC0) → Piece (ports0 i))
        (AJ0 : EdgeAssembly J2 base0 (Finset.range n0) ports0 PJ0)
        (AT0 : EdgeAssembly outB1.T base0 (Finset.range n0) ports0 PT0)
        (htf0 : ∀ i, (PJ0 i).terminalFolio = (PT0 i).terminalFolio),
        outB1.T.n = n0 →
        RimHypotheses (padLoops outB1.T Ω2 pad) Ω2 (cylD u)
          (3 * (2 * (2 * (3 * u + 7) + 2) - 2 +
            compactOrderBound m_rm (2 * (3 * u + 7) + 2))) := by
      intro n0 hn hL hAdj base0 numC0 ports0 PJ0 PT0 AJ0 AT0 htf0 hEq
      subst hEq
      exact rimHypotheses_of_compaction_torso hu hSG1 hnoCr_G1 (hk_eq ▸ W)
        (hΩ1_W.symm ▸ hJcross) hσ (by rw [hΩ1_W]) (by simp [Ω2, Ω1]; wr_omega)
        hTProps.tValid hL hn hAdj AJ0 AT0 htf0
    rw [hb_eq]
    exact hRim_aux nB hnB_le hLinked_J2 hTProps.tAdj _ _ _ _ _ AJ2 AT htfT hTn_eq
  have h4n_T : FourNeighbourOff outB1.T Ω2 := by
    intro Uset hUne hUsub
    have hUB : Uset ⊆ Finset.range nB :=
      fun v hv => hTn_eq ▸ (Finset.mem_sdiff.mp (hUsub hv)).1
    have hUΩ : Disjoint Uset Ω2.toFinset :=
      Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hUsub hv)).2
    have h4 := lemma_8_2_c hSJ2.1 hLinked_J2.1 hLinked_J2.2.1 hLinked_J2.2.2.2 hUne hUB hUΩ
    have htorso_eq : J2.torso (Finset.range nB) = setTorso J2 (Finset.range nB) := by
      ext a b; rw [Graph.torso_adj_iff]
    have heq : outB1.T.openNbr Uset = torsoNbrs J2 (Finset.range nB) Uset := by
      ext v; simp only [Graph.mem_openNbr, torsoNbrs, Finset.mem_filter, Finset.mem_range,
        hTProps.tAdj, htorso_eq, hTn_eq]
    rw [heq]; exact h4
  have hST : (Society.mk outB1.T Ω2).IsValid :=
    ⟨hTProps.tValid, hSJ2.2.1,
      fun v hv => by rw [hTn_eq]; exact Finset.mem_range.mp (hLinked_J2.1 (List.mem_toFinset.mpr hv))⟩
  have hJn_le : outA2.J.n ≤ S.graph.n + S.graph.n * M := by
    have := hCProps.jN_le; rwa [relabelGraph_n] at this
  have hJm_le : outA2.J.m ≤ S.graph.m + S.graph.n * (M * M) := by
    have := hCProps.jM_le; rwa [relabelGraph_n, relabelGraph_m] at this
  have hTn_le : outB1.T.n ≤ outA2.J.n := by rw [hTn_eq]; exact hnB_le
  have hTm_le : outB1.T.m ≤ outA2.J.m + 3 * outA2.J.n := by
    have := hTProps.tM_le; rwa [relabelGraph_n, relabelGraph_m] at this
  have hSizes0 := cyl_miss_graph_sizes (G := S.graph) (J := outA2.J) (T := outB1.T) (Ω := Ω2)
    (M := M) (pad := pad) (cLen := 0) (wLen := 0) (ehLen := 0) (R_rim := R_rim)
    hM3 (by simp [Ω2, Ω1]; exact hΩ_le) (by simp [Ω2, Ω1]; wr_omega)
    hJn_le hJm_le hTn_le hTm_le rfl (by wr_omega)
  have hTrim_le : T_rim (cylD u, cylB m_rm u) (Society.mk (padLoops outB1.T Ω2 pad) Ω2).size ≤
      R_rim :=
    le_rimBudgetRange hSizes0.2.2.1 hSizes0.2.2.2.1
  exact ⟨hST, hJn_le, hJm_le, hTn_le, hTm_le, h4n_T, hRimH, hTrim_le⟩

/-- Pointer fit bounds entering Stage B2. -/
lemma cylMain_stageB2_fits {w jN jM jEnc om1L spRel2 hpA2 hBkT tM tEnc nB pLenT hpT padEnc hpB1
    spB2 spC tail0 r : ℕ}
    (hspRel2 : spRel2 = jN + jN + jEnc + (1 + om1L))
    (h1 : hpA2 + spRel2 + 10 ≤ hBkT)
    (h2 : hpT = hBkT + 5 + ((jM + 9 * jN) + (jM + 9 * jN)) + nB + (jM + 9 * jN) + pLenT +
      jN + jM + tM)
    (h3 : tM ≤ jM + 9 * jN) (h4 : tEnc = 2 + 2 * tM)
    (h5 : hpB1 = hpT + padEnc)
    (h6 : hpB1 + spB2 + 10 + (spC + (tail0 + r)) < 2 ^ w) :
    hBkT + 3 + tEnc < 2 ^ w ∧
    hpA2 + jN + jN + jEnc + (1 + om1L) < 2 ^ w ∧
    hpT + padEnc < 2 ^ w ∧
    hpA2 + spRel2 + 10 < 2 ^ w := by
  wr_omega

end

end MinorDecomp
