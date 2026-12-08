module

public import MinorDecomp.Drivers.DecomposeTheorem
public import MinorDecomp.Drivers.WidthModule
import MinorDecomp.Wram.DerecDet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 2.1 from module contracts (without recursion)

This file proves **Theorem 2.1** (`DecompositionStatement`, `MinorDecomp/Statement/Main.lean`)
from the module contracts of Section 2, with a deterministic word-RAM program without recursion
(`Program.IsNonRecursive`, `WordRAM/Space.lean`):
* `theorem_2_1_nonRec_of_parts`: from the unpacked fields of `SplitContract`, `WidthTestContract`,
  and `RootedMinorContract`.
* `theorem_2_1_of_widthContract`: from `SplitContract`, `WidthTestContract`, and
  `RootedMinorContract`.
* `theorem_2_1_of_contracts`: from `SplitContract`, `RootedMinorContract`, and `LeanContract`
  (reducing `WidthTestContract` via `widthTestContract_of_leanContract` from
  `MinorDecomp/Drivers/WidthModule.lean`).

The proof proceeds in three steps:
1. Bound `decomposeMainTime` (with `splitTimeCoeff := (G.size + 2) ^ d_sp`) by a fixed polynomial
   `K₀ * M ^ d₀` in `M = inp.length + inp.foldr max 0 + 2`, with constants `K₀` and `d₀`
   independent of `H` and `G` (`decomposeMainTime_poly_bound`).
2. Apply `decomposeProg_runs_at_wordSize` (`DecomposeTheorem.lean`) to get a deterministic program
   `P` that halts at every word size `w ≥ wordSize c inp` with call-stack depth at most
   `decomposeMainTime ... + 19`.
3. Compile `P` with `derec_wordSize_det` (`MinorDecomp/Wram/DerecDet.lean`) into a deterministic
   program `H'` without recursion at a larger fixed word-size constant `c'` so that
   `F * (K₀ * M ^ d₀ + 19) ≤ 2 ^ (wordSize c' inp - 1)` for every input, and verify that the
   resulting linear overhead keeps the running time `AlmostLinear`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep Planarity Filter Topology MinorDecomp.Wram
open scoped Classical

/-! ## Polynomial bound on `decomposeMainTime` -/

/-- Fixed polynomial exponent (independent of `H` and `G`) bounding `decomposeMainTime` as a
function of `M = inp.length + inp.foldr max 0 + 2`. -/
def decomposeTimeExp (d_sp d_wt d_rm dT_sp dT_wt dT_rm : ℕ) : ℕ :=
  max (2 * (3 * d_sp + 23))
    (max (2 * (max d_wt 1 + 1))
      (max (6 * d_rm)
        (max (2 * (dT_rm + 1))
          (max (2 * (dT_wt + 1))
            (max (2 * (dT_sp + 1)) 2)))))

/-- Fixed leading coefficient (independent of `H` and `G`) in `decomposeMainTime ≤ K₀ * M ^ d₀`. -/
def decomposeTimeCoeff (d_sp d_wt d_rm dF_wt : ℕ) : ℕ :=
  (20 * decomposeScratchExp d_sp d_wt d_rm + 20) + (20 * (dF_wt + 1) + 20) + 10800

private theorem pow_le_pow_sq {x M d : ℕ} (hx : x ≤ M ^ 2) : x ^ d ≤ M ^ (2 * d) := by
  calc x ^ d ≤ (M ^ 2) ^ d := Nat.pow_le_pow_left hx d
    _ = M ^ (2 * d) := (pow_mul M 2 d).symm

private theorem growOutputCoeff_poly {R L d_sp B : ℕ} (hB2 : 2 ≤ B)
    (hR : R ≤ B ^ d_sp) (hL : L ≤ B ^ d_sp) :
    growOutputCoeff R L ≤ B ^ (3 * d_sp + 7) := by
  have hBpos : 0 < B := by omega
  have hBd : 1 ≤ B ^ d_sp := Nat.one_le_pow _ _ hBpos
  have hB2d : B ^ d_sp ≤ B ^ (2 * d_sp) := Nat.pow_le_pow_right hBpos (by omega)
  have hB3d : 1 ≤ B ^ (3 * d_sp) := Nat.one_le_pow _ _ hBpos
  have hR2 : R * R ≤ B ^ (2 * d_sp) := by
    calc R * R ≤ B ^ d_sp * B ^ d_sp := Nat.mul_le_mul hR hR
      _ = B ^ (2 * d_sp) := by rw [← Nat.pow_add, two_mul]
  have hmid : 36 * R * R + 6 * R + 6 ≤ 48 * B ^ (2 * d_sp) := by
    have : 36 * R * R = 36 * (R * R) := by ring
    omega
  have hL1 : L + 1 ≤ 2 * B ^ d_sp := by omega
  have hprod : (L + 1) * (36 * R * R + 6 * R + 6) ≤ 96 * B ^ (3 * d_sp) := by
    calc (L + 1) * (36 * R * R + 6 * R + 6)
        ≤ (2 * B ^ d_sp) * (48 * B ^ (2 * d_sp)) := Nat.mul_le_mul hL1 hmid
      _ = 96 * (B ^ d_sp * B ^ (2 * d_sp)) := by ring
      _ = 96 * B ^ (3 * d_sp) := by rw [← Nat.pow_add, show d_sp + 2 * d_sp = 3 * d_sp by omega]
  have h106 : 106 ≤ B ^ 7 := (by norm_num : 106 ≤ 2 ^ 7).trans (Nat.pow_le_pow_left hB2 7)
  unfold growOutputCoeff
  calc (L + 1) * (36 * R * R + 6 * R + 6) + 10
      ≤ 106 * B ^ (3 * d_sp) := by omega
    _ ≤ B ^ 7 * B ^ (3 * d_sp) := Nat.mul_le_mul_right _ h106
    _ = B ^ (3 * d_sp + 7) := by rw [← Nat.pow_add, Nat.add_comm 7]

private theorem growForestTime_poly {R L d_sp : ℕ} {G : Graph}
    (hR : R ≤ (G.size + 2) ^ d_sp) (hL : L ≤ (G.size + 2) ^ d_sp) :
    let B := G.size + 2
    growForestTime R L (B ^ d_sp) G ≤ B ^ (3 * d_sp + 23) ∧
    17 * growOutputCoeff R L * (G.size + 1) ≤ B ^ (3 * d_sp + 23) := by
  intro B
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  have hBpos : 0 < B := by omega
  have hBd : 1 ≤ B ^ d_sp := Nat.one_le_pow _ _ hBpos
  have hB2d : B ^ d_sp ≤ B ^ (2 * d_sp) := Nat.pow_le_pow_right hBpos (by omega)
  have hB2d_pos : 1 ≤ B ^ (2 * d_sp) := Nat.one_le_pow _ _ hBpos
  have hR' : R ≤ B ^ d_sp := hR
  have hL' : L ≤ B ^ d_sp := hL
  -- Bound `growTimeCoeff R (B ^ d_sp) ≤ B ^ (2 * d_sp + 15)`.
  have htc : growTimeCoeff R (B ^ d_sp) ≤ B ^ (2 * d_sp + 15) := by
    unfold growTimeCoeff
    have h6R : 6 * R + 1 ≤ 7 * B ^ d_sp := by omega
    have hquad : (178 * (6 * R + 1) + 2400) * (6 * R + 1) ≤ 25522 * B ^ (2 * d_sp) := by
      have ha : 178 * (6 * R + 1) + 2400 ≤ 3646 * B ^ d_sp := by omega
      calc (178 * (6 * R + 1) + 2400) * (6 * R + 1)
          ≤ (3646 * B ^ d_sp) * (7 * B ^ d_sp) := Nat.mul_le_mul ha h6R
        _ = 25522 * (B ^ d_sp * B ^ d_sp) := by ring
        _ = 25522 * B ^ (2 * d_sp) := by rw [← Nat.pow_add, two_mul]
    have hsum : 428 * B ^ d_sp + (178 * (6 * R + 1) + 2400) * (6 * R + 1) + 3010 ≤
        28960 * B ^ (2 * d_sp) := by linarith only [hB2d, hB2d_pos, hquad]
    have h28960 : 28960 ≤ B ^ 15 := (by norm_num : 28960 ≤ 2 ^ 15).trans (Nat.pow_le_pow_left hB2 15)
    calc 428 * B ^ d_sp + (178 * (6 * R + 1) + 2400) * (6 * R + 1) + 3010
        ≤ 28960 * B ^ (2 * d_sp) := hsum
      _ ≤ B ^ 15 * B ^ (2 * d_sp) := Nat.mul_le_mul_right _ h28960
      _ = B ^ (2 * d_sp + 15) := by rw [← Nat.pow_add, Nat.add_comm 15]
  -- Bound `growCreditRank (G.n * (3 * R)) + 1 ≤ B ^ (d_sp + 5)`.
  have hrank : growCreditRank (G.n * (3 * R)) + 1 ≤ B ^ (d_sp + 5) := by
    have h1 := growCreditRank_add_one_le (G.n * (3 * R))
    have hlog : Nat.log 2 (G.n * (3 * R)) ≤ G.n * (3 * R) := Nat.log_le_self 2 _
    have hGn : G.n ≤ B := by dsimp only [B, Graph.size]; omega
    have hprod : G.n * (3 * R) ≤ 3 * B ^ (d_sp + 1) := by
      have : G.n * R ≤ B * B ^ d_sp := Nat.mul_le_mul hGn hR'
      rw [pow_succ']
      nlinarith
    have hBd1 : 1 ≤ B ^ (d_sp + 1) := Nat.one_le_pow _ _ hBpos
    have hlin : 3 * (Nat.log 2 (G.n * (3 * R)) + 1) ≤ 12 * B ^ (d_sp + 1) := by nlinarith
    have h12 : 12 ≤ B ^ 4 := (by decide : 12 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
    calc growCreditRank (G.n * (3 * R)) + 1
        ≤ 12 * B ^ (d_sp + 1) := h1.trans hlin
      _ ≤ B ^ 4 * B ^ (d_sp + 1) := Nat.mul_le_mul_right _ h12
      _ = B ^ (d_sp + 5) := by rw [← Nat.pow_add, show 4 + (d_sp + 1) = d_sp + 5 by omega]
  -- Product term in `growForestTime`.
  have hterm1 : growTimeCoeff R (B ^ d_sp) * G.size * (growCreditRank (G.n * (3 * R)) + 1) ≤
      B ^ (3 * d_sp + 21) := by
    have hsz : G.size ≤ B := by dsimp only [B]; omega
    calc growTimeCoeff R (B ^ d_sp) * G.size * (growCreditRank (G.n * (3 * R)) + 1)
        ≤ B ^ (2 * d_sp + 15) * B * B ^ (d_sp + 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul htc hsz) hrank
      _ = B ^ (3 * d_sp + 21) := by
          rw [← pow_succ, ← Nat.pow_add, show 2 * d_sp + 15 + 1 + (d_sp + 5) = 3 * d_sp + 21 by omega]
  -- Linear output term in `growForestTime`.
  have hout : growOutputCoeff R L ≤ B ^ (3 * d_sp + 7) := growOutputCoeff_poly hB2 hR' hL'
  have hB3d7 : 1 ≤ B ^ (3 * d_sp + 7) := Nat.one_le_pow _ _ hBpos
  have hBd_le : B ^ d_sp ≤ B ^ (3 * d_sp + 7) := Nat.pow_le_pow_right hBpos (by omega)
  have hlin_coeff : 178 * (6 * R + 1) + 217 * growOutputCoeff R L + 2500 ≤ B ^ (3 * d_sp + 19) := by
    have hsum : 178 * (6 * R + 1) + 217 * growOutputCoeff R L + 2500 ≤
        3963 * B ^ (3 * d_sp + 7) := by linarith only [hR', hBd_le, hB3d7, hout]
    have h3963 : 3963 ≤ B ^ 12 := (by norm_num : 3963 ≤ 2 ^ 12).trans (Nat.pow_le_pow_left hB2 12)
    calc 178 * (6 * R + 1) + 217 * growOutputCoeff R L + 2500
        ≤ 3963 * B ^ (3 * d_sp + 7) := hsum
      _ ≤ B ^ 12 * B ^ (3 * d_sp + 7) := Nat.mul_le_mul_right _ h3963
      _ = B ^ (3 * d_sp + 19) := by rw [← Nat.pow_add, show 12 + (3 * d_sp + 7) = 3 * d_sp + 19 by omega]
  have hterm2 : (178 * (6 * R + 1) + 217 * growOutputCoeff R L + 2500) * (G.size + 1) ≤
      B ^ (3 * d_sp + 20) := by
    calc (178 * (6 * R + 1) + 217 * growOutputCoeff R L + 2500) * (G.size + 1)
        ≤ B ^ (3 * d_sp + 19) * B := Nat.mul_le_mul hlin_coeff (by dsimp only [B]; omega)
      _ = B ^ (3 * d_sp + 20) := (pow_succ B (3 * d_sp + 19)).symm
  have h2000 : 2000 ≤ B ^ (3 * d_sp + 21) :=
    ((by norm_num : 2000 ≤ 2 ^ 11).trans (Nat.pow_le_pow_left hB2 11)).trans
      (Nat.pow_le_pow_right hBpos (by omega))
  have hterm2_le : B ^ (3 * d_sp + 20) ≤ B ^ (3 * d_sp + 21) :=
    Nat.pow_le_pow_right hBpos (by omega)
  have hgf : growForestTime R L (B ^ d_sp) G ≤ B ^ (3 * d_sp + 23) := by
    unfold growForestTime
    have h4 : 4 ≤ B ^ 2 := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB2 2)
    calc growTimeCoeff R (B ^ d_sp) * G.size * (growCreditRank (G.n * (3 * R)) + 1) +
          (178 * (6 * R + 1) + 217 * growOutputCoeff R L + 2500) * (G.size + 1) + 2000
        ≤ 4 * B ^ (3 * d_sp + 21) := by linarith only [hterm1, hterm2, hterm2_le, h2000]
      _ ≤ B ^ 2 * B ^ (3 * d_sp + 21) := Nat.mul_le_mul_right _ h4
      _ = B ^ (3 * d_sp + 23) := by rw [← Nat.pow_add, show 2 + (3 * d_sp + 21) = 3 * d_sp + 23 by omega]
  have h17out : 17 * growOutputCoeff R L * (G.size + 1) ≤ B ^ (3 * d_sp + 23) := by
    have h17 : 17 ≤ B ^ 5 := (by decide : 17 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hB2 5)
    calc 17 * growOutputCoeff R L * (G.size + 1)
        ≤ B ^ 5 * B ^ (3 * d_sp + 7) * B :=
          Nat.mul_le_mul (Nat.mul_le_mul h17 hout) (by dsimp only [B]; omega)
      _ = B ^ (3 * d_sp + 13) := by
          rw [← Nat.pow_add, ← pow_succ, show 5 + (3 * d_sp + 7) + 1 = 3 * d_sp + 13 by omega]
      _ ≤ B ^ (3 * d_sp + 23) := Nat.pow_le_pow_right hBpos (by omega)
  exact ⟨hgf, h17out⟩

/-- Polynomial upper bound on `decomposeMainTime` (with `splitTimeCoeff := (G.size + 2) ^ d_sp`)
in terms of `M = inp.length + inp.foldr max 0 + 2`, with constants `decomposeTimeCoeff` and
`decomposeTimeExp` independent of `H` and `G`. -/
theorem decomposeMainTime_poly_bound
    {R L θ_sp : List ℕ → ℕ} {d_sp dT_sp : ℕ} {T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ}
    {C_wt θ_wt : ℕ → ℕ} {d_wt dF_wt dT_wt : ℕ} {T_fwt : ℕ → ℕ → ℕ}
    {θ_rm : ℕ × ℕ → ℕ} {T_rm T_frm : ℕ × ℕ → ℕ → ℕ} {m_rm T_m_rm : ℕ → ℕ} {d_rm dT_rm : ℕ}
    (hSp_poly : ∀ target N, θ_sp target ≤ N →
      R target ≤ (N + 2) ^ d_sp ∧
      (∀ n ≤ N, T_sp target n ≤ (N + 2) ^ d_sp) ∧ T_bsp target N ≤ (N + 2) ^ d_sp)
    (hL_poly : ∀ target N, θ_sp target ≤ N → L target ≤ (N + 2) ^ d_sp)
    (hWT_poly : ∀ k N, θ_wt k ≤ N → C_wt k * (N + 1) ≤ (N + 2) ^ d_wt)
    (hRM_poly : ∀ a d N, θ_rm (a, d) ≤ N →
      (∀ n ≤ N, T_rm (a, d) n ≤ (N + 2) ^ d_rm) ∧ m_rm a ≤ (N + 2) ^ d_rm ∧
      T_m_rm a ≤ (N + 2) ^ d_rm)
    (hTfsp_poly : ∀ target N, T_fsp target N ≤ fitsSpace dT_sp target.length N)
    (hTfwt_poly : ∀ k N, T_fwt k N ≤ fitsSpace dT_wt k N)
    (hTfrm_poly : ∀ a d N, T_frm (a, d) N ≤ fitsSpace2 dT_rm a d N)
    (H G : Graph) :
    let inp := H.encode ++ G.encode
    let M := inp.length + inp.foldr max 0 + 2
    decomposeMainTime (decomposeScratchExp d_sp d_wt d_rm) dF_wt R L
      θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp ((G.size + 2) ^ d_sp) H G ≤
      decomposeTimeCoeff d_sp d_wt d_rm dF_wt *
        M ^ decomposeTimeExp d_sp d_wt d_rm dT_sp dT_wt dT_rm := by
  intro inp M
  let E := decomposeScratchExp d_sp d_wt d_rm
  let d₀ := decomposeTimeExp d_sp d_wt d_rm dT_sp dT_wt dT_rm
  let base := H.size + G.size + 2
  let rows := H.encode.length + H.n + 2
  have hHenc : H.encode.length = 2 + 2 * H.m := graph_encode_length H
  have hGenc : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  have hlen_inp : inp.length = 4 + 2 * H.m + 2 * G.m := by
    simp only [inp, List.length_append, hHenc, hGenc]; omega
  have hM_ge6 : 6 ≤ M := by dsimp only [M]; omega
  have hM_ge2 : 2 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  have hHn_le : H.n ≤ inp.foldr max 0 :=
    le_foldr_max_of_mem (List.mem_append_left _ (by simp [Graph.encode]))
  have hGn_le : G.n ≤ inp.foldr max 0 :=
    le_foldr_max_of_mem (List.mem_append_right _ (by simp [Graph.encode]))
  have hbase_le_2M : base ≤ 2 * M := by dsimp only [base, M, Graph.size]; omega
  have hbase_le_M2 : base ≤ M ^ 2 := by
    calc base ≤ 2 * M := hbase_le_2M
      _ ≤ M * M := Nat.mul_le_mul_right M hM_ge2
      _ = M ^ 2 := (sq M).symm
  have hB_le_base : G.size + 2 ≤ base := by dsimp only [base]; omega
  have hB_le_M2 : G.size + 2 ≤ M ^ 2 := hB_le_base.trans hbase_le_M2
  have hbase_ge2 : 2 ≤ base := by dsimp only [base]; omega
  have hrows_le : rows ≤ 2 * base := by dsimp only [rows, base, Graph.size]; omega
  have hGrows_le_base3 : G.size + rows + 2 ≤ base ^ 3 := by
    have h1 : G.size + rows + 2 ≤ 3 * base := by dsimp only [base]; omega
    have h2 : 3 * base ≤ base * base * base := by
      have : 4 ≤ base * base := by nlinarith
      nlinarith
    calc G.size + rows + 2 ≤ 3 * base := h1
      _ ≤ base * base * base := h2
      _ = base ^ 3 := by ring
  -- Exponent inequalities for `d₀`.
  have hd0_sp : 2 * (3 * d_sp + 23) ≤ d₀ := le_max_left _ _
  have hd0_wt : 2 * (max d_wt 1 + 1) ≤ d₀ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hd0_rm : 6 * d_rm ≤ d₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hd0_Trm : 2 * (dT_rm + 1) ≤ d₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hd0_Twt : 2 * (dT_wt + 1) ≤ d₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hd0_Tsp : 2 * (dT_sp + 1) ≤ d₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hd0_2 : 2 ≤ d₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hMd0_ge1 : 1 ≤ M ^ d₀ := Nat.one_le_pow _ _ hM_pos
  have hM2_le : M ^ 2 ≤ M ^ d₀ := Nat.pow_le_pow_right hM_pos hd0_2
  have hM_le : M ≤ M ^ d₀ := (by nlinarith : M ≤ M ^ 2).trans hM2_le
  -- Bound each piece of `preCost`.
  have hplanSp_le : planarIncidenceSpace H.n H.m + planaritySpace H.n H.m ≤ 80 * M ^ d₀ := by
    unfold planarIncidenceSpace planaritySpace
    have h1 : 8 * H.m + (H.n + 1 + 2 * H.m) + (H.n + 1 + 2 * H.m) + 64 * (H.n + H.m + 2) ≤
        80 * base := by dsimp only [base, Graph.size]; omega
    exact h1.trans (Nat.mul_le_mul_left 80 (hbase_le_M2.trans hM2_le))
  have h8300_le : 8300 * (H.n + H.m + 1) ≤ 8300 * M ^ d₀ := by
    have h1 : H.n + H.m + 1 ≤ base := by dsimp only [base, Graph.size]; omega
    exact Nat.mul_le_mul_left 8300 (h1.trans (hbase_le_M2.trans hM2_le))
  have hTfrm_le : T_frm (0, H.n) (G.size + rows) ≤ M ^ d₀ := by
    have h1 : 0 + H.n + (G.size + rows) + 2 ≤ M ^ 2 := by
      have h6M : 0 + H.n + (G.size + rows) + 2 ≤ 6 * M := by
        dsimp only [rows, M, Graph.size]; omega
      calc 0 + H.n + (G.size + rows) + 2 ≤ 6 * M := h6M
        _ ≤ M * M := Nat.mul_le_mul_right M hM_ge6
        _ = M ^ 2 := (sq M).symm
    exact (hTfrm_poly 0 H.n (G.size + rows)).trans
      ((pow_le_pow_sq h1).trans (Nat.pow_le_pow_right hM_pos hd0_Trm))
  -- Above-threshold bound on `T_rm (0, H.n) (G.size + rows)`.
  have hrmBud_le : θ_rm (0, H.n) ≤ G.size + rows → T_rm (0, H.n) (G.size + rows) ≤ M ^ d₀ := by
    intro hthr
    have h1 := (hRM_poly 0 H.n (G.size + rows) hthr).1 (G.size + rows) le_rfl
    have h2 : (G.size + rows + 2) ^ d_rm ≤ base ^ (3 * d_rm) := by
      calc (G.size + rows + 2) ^ d_rm ≤ (base ^ 3) ^ d_rm := Nat.pow_le_pow_left hGrows_le_base3 d_rm
        _ = base ^ (3 * d_rm) := (pow_mul base 3 d_rm).symm
    exact h1.trans (h2.trans ((pow_le_pow_sq hbase_le_M2).trans
      (Nat.pow_le_pow_right hM_pos (by omega : 2 * (3 * d_rm) ≤ d₀))))
  -- Unfold `decomposeMainTime` and bound both branches.
  unfold decomposeMainTime decomposeTimeCoeff
  dsimp only
  change ((20 * E + 20) + (20 * (dF_wt + 1) + 20) +
      (planarIncidenceSpace H.n H.m + planaritySpace H.n H.m) + 8300 * (H.n + H.m + 1) +
      T_frm (0, H.n) (G.size + rows) + 500) + _ ≤
    ((20 * E + 20) + (20 * (dF_wt + 1) + 20) + 10800) * M ^ d₀
  have hconst_le : (20 * E + 20) + (20 * (dF_wt + 1) + 20) ≤
      ((20 * E + 20) + (20 * (dF_wt + 1) + 20)) * M ^ d₀ :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hHenc_le : H.encode.length ≤ M ^ d₀ := (by dsimp only [M]; omega : H.encode.length ≤ M).trans hM_le
  have hHn_Md0 : H.n ≤ M ^ d₀ := (by dsimp only [M]; omega : H.n ≤ M).trans hM_le
  -- Bound the conditional suffix by `1900 * M ^ d₀`.
  suffices hbranch :
      (if H.EmbedsIn 2 True then
        (1150 * H.n + (if planarForcingBound H.n ≤ G.size then
          T_fwt (planarForcingBound H.n) G.size else 0) + 200) +
        if θ_rm (0, H.n) ≤ G.size + rows ∧ planarForcingBound H.n ≤ G.size ∧
            θ_wt (planarForcingBound H.n) ≤ G.size then
          (T_rm (0, H.n) (G.size + rows) + 17 * H.encode.length + 150) +
            max (117 * T_rm (0, H.n) (G.size + rows) + 200)
              ((18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1) +
                17 * decomposePlanarOutputSpace C_wt (planarForcingBound H.n) G.size + 100)
        else 100
      else
        T_fsp H.encode G.size +
        if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size then
          (T_rm (0, H.n) (G.size + rows) + 17 * H.encode.length + 150) +
            max (117 * T_rm (0, H.n) (G.size + rows) + 200)
              (T_bsp H.encode G.size +
                growForestTime (R H.encode) (L H.encode) ((G.size + 2) ^ d_sp) G +
                17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) + 100)
        else 100) ≤ 1900 * M ^ d₀ by
    have hmul : ((20 * E + 20) + (20 * (dF_wt + 1) + 20) + 10800) * M ^ d₀ =
        ((20 * E + 20) + (20 * (dF_wt + 1) + 20)) * M ^ d₀ + 10800 * M ^ d₀ := by ring
    dsimp only [rows] at hbranch
    linarith only [hconst_le, hplanSp_le, h8300_le, hTfrm_le, hMd0_ge1, hbranch, hmul]
  by_cases hP : H.EmbedsIn 2 True
  · rw [ite_eq_left hP]
    by_cases h1 : θ_rm (0, H.n) ≤ G.size + rows ∧ planarForcingBound H.n ≤ G.size ∧
        θ_wt (planarForcingBound H.n) ≤ G.size
    · -- Planar, above thresholds.
      rw [ite_eq_left h1]
      have hrm := hrmBud_le h1.1
      have hwt_f : (if planarForcingBound H.n ≤ G.size then
          T_fwt (planarForcingBound H.n) G.size else 0) ≤ M ^ d₀ := by
        rw [ite_eq_left h1.2.1]
        have harg : planarForcingBound H.n + G.size + 2 ≤ M ^ 2 := by
          have h4M : G.size + G.size + 2 ≤ 4 * M := by dsimp only [M, Graph.size]; omega
          calc planarForcingBound H.n + G.size + 2 ≤ G.size + G.size + 2 := by omega
            _ ≤ 4 * M := h4M
            _ ≤ M * M := Nat.mul_le_mul_right M (by omega)
            _ = M ^ 2 := (sq M).symm
        exact (hTfwt_poly (planarForcingBound H.n) G.size).trans
          ((pow_le_pow_sq harg).trans (Nat.pow_le_pow_right hM_pos hd0_Twt))
      have hCwt : C_wt (planarForcingBound H.n) * (G.size + 1) ≤ M ^ d₀ := by
        have hA := hWT_poly (planarForcingBound H.n) G.size h1.2.2
        have hdw : 2 * d_wt ≤ d₀ := by
          have : d_wt ≤ max d_wt 1 := le_max_left _ _
          omega
        exact hA.trans ((pow_le_pow_sq hB_le_M2).trans (Nat.pow_le_pow_right hM_pos hdw))
      have hG1 : G.size + 1 ≤ M ^ d₀ := (by omega : G.size + 1 ≤ G.size + 2).trans (hB_le_M2.trans hM2_le)
      have hpl_term : (18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1) +
          17 * decomposePlanarOutputSpace C_wt (planarForcingBound H.n) G.size + 100 ≤
          346 * M ^ d₀ := by
        unfold decomposePlanarOutputSpace
        have hring : (18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1) +
            17 * ((2 * C_wt (planarForcingBound H.n) + 2) * (G.size + 1)) =
            52 * (C_wt (planarForcingBound H.n) * (G.size + 1)) + 194 * (G.size + 1) := by ring
        linarith only [hring, hCwt, hG1, hMd0_ge1]
      have hmax : max (117 * T_rm (0, H.n) (G.size + rows) + 200)
          ((18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1) +
            17 * decomposePlanarOutputSpace C_wt (planarForcingBound H.n) G.size + 100) ≤
          346 * M ^ d₀ :=
        max_le (by linarith only [hrm, hMd0_ge1]) hpl_term
      linarith only [hHn_Md0, hwt_f, hrm, hHenc_le, hmax, hMd0_ge1]
    · -- Planar, below threshold: only `cappedForcingBound` (`1150 * H.n`) and `T_fwt` (when `k ≤ G.size`) run.
      rw [ite_eq_right h1]
      have hwt_f : (if planarForcingBound H.n ≤ G.size then
          T_fwt (planarForcingBound H.n) G.size else 0) ≤ M ^ d₀ := by
        split_ifs with hk
        · have harg : planarForcingBound H.n + G.size + 2 ≤ M ^ 2 := by
            have h4M : G.size + G.size + 2 ≤ 4 * M := by dsimp only [M, Graph.size]; omega
            calc planarForcingBound H.n + G.size + 2 ≤ G.size + G.size + 2 := by omega
              _ ≤ 4 * M := h4M
              _ ≤ M * M := Nat.mul_le_mul_right M (by omega)
              _ = M ^ 2 := (sq M).symm
          exact (hTfwt_poly (planarForcingBound H.n) G.size).trans
            ((pow_le_pow_sq harg).trans (Nat.pow_le_pow_right hM_pos hd0_Twt))
        · exact Nat.zero_le _
      linarith only [hHn_Md0, hwt_f, hMd0_ge1]
  · rw [ite_eq_right hP]
    by_cases h2 : θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size
    · -- Non-planar, above thresholds.
      rw [ite_eq_left h2]
      have hrm := hrmBud_le h2.1
      have hsp_f : T_fsp H.encode G.size ≤ M ^ d₀ := by
        have harg : H.encode.length + G.size + 2 ≤ M ^ 2 := by
          have h4M : H.encode.length + G.size + 2 ≤ 4 * M := by dsimp only [M, Graph.size]; omega
          calc H.encode.length + G.size + 2 ≤ 4 * M := h4M
            _ ≤ M * M := Nat.mul_le_mul_right M (by omega)
            _ = M ^ 2 := (sq M).symm
        exact (hTfsp_poly H.encode G.size).trans
          ((pow_le_pow_sq harg).trans (Nat.pow_le_pow_right hM_pos hd0_Tsp))
      obtain ⟨hR_bd, _, hTb_bd⟩ := hSp_poly H.encode G.size h2.2
      have hL_bd := hL_poly H.encode G.size h2.2
      have hTb_le : T_bsp H.encode G.size ≤ M ^ d₀ :=
        hTb_bd.trans ((pow_le_pow_sq hB_le_M2).trans (Nat.pow_le_pow_right hM_pos (by omega)))
      obtain ⟨hgf_B, h17out_B⟩ := growForestTime_poly (G := G) hR_bd hL_bd
      have hgf_le : growForestTime (R H.encode) (L H.encode) ((G.size + 2) ^ d_sp) G ≤ M ^ d₀ :=
        hgf_B.trans ((pow_le_pow_sq hB_le_M2).trans (Nat.pow_le_pow_right hM_pos hd0_sp))
      have h17out_le : 17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) ≤ M ^ d₀ :=
        h17out_B.trans ((pow_le_pow_sq hB_le_M2).trans (Nat.pow_le_pow_right hM_pos hd0_sp))
      have hmax : max (117 * T_rm (0, H.n) (G.size + rows) + 200)
          (T_bsp H.encode G.size +
            growForestTime (R H.encode) (L H.encode) ((G.size + 2) ^ d_sp) G +
            17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) + 100) ≤
          317 * M ^ d₀ :=
        max_le (by linarith only [hrm, hMd0_ge1]) (by linarith only [hTb_le, hgf_le, h17out_le, hMd0_ge1])
      linarith only [hsp_f, hrm, hHenc_le, hmax, hMd0_ge1]
    · -- Non-planar, below threshold: only `T_fsp` runs.
      rw [ite_eq_right h2]
      have hsp_f : T_fsp H.encode G.size ≤ M ^ d₀ := by
        have harg : H.encode.length + G.size + 2 ≤ M ^ 2 := by
          have h4M : H.encode.length + G.size + 2 ≤ 4 * M := by dsimp only [M, Graph.size]; omega
          calc H.encode.length + G.size + 2 ≤ 4 * M := h4M
            _ ≤ M * M := Nat.mul_le_mul_right M (by omega)
            _ = M ^ 2 := (sq M).symm
        exact (hTfsp_poly H.encode G.size).trans
          ((pow_le_pow_sq harg).trans (Nat.pow_le_pow_right hM_pos hd0_Tsp))
      linarith only [hsp_f, hMd0_ge1]

/-! ## Theorem 2.1 without recursion -/

private theorem wordSize_pred_le_sub_one {c : ℕ} (hc : 1 ≤ c) (inp : List ℕ) :
    wordSize (c - 1) inp ≤ wordSize c inp - 1 := by
  unfold wordSize
  have hlog : 1 ≤ Nat.log 2 (inp.length + inp.foldr max 0 + 2) :=
    Nat.le_log_of_pow_le (by decide) (by simp)
  have hmul : (c - 1) * (Nat.log 2 (inp.length + inp.foldr max 0 + 2) + 1) +
      (Nat.log 2 (inp.length + inp.foldr max 0 + 2) + 1) =
      c * (Nat.log 2 (inp.length + inp.foldr max 0 + 2) + 1) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hc]
  omega

/-- **Theorem 2.1 without recursion**, from the unpacked components of `SplitContract`,
`WidthTestContract`, and `RootedMinorContract` together with the polynomial tester-time bounds
and above-threshold bound on `L`. -/
theorem theorem_2_1_nonRec_of_parts
    (R β_sp L θ_sp : List ℕ → ℕ) (d_sp dF_sp dT_sp : ℕ) (T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ)
    (hR_comp : Computable R) (hβsp_comp : Computable β_sp) (hL_comp : Computable L)
    (hθsp_comp : Computable θ_sp)
    (hTsp_al : AlmostLinear T_sp) (hTfsp_al : AlmostLinear T_fsp) (hTbsp_al : AlmostLinear T_bsp)
    (hR_pos : ∀ target, 0 < R target)
    (hSp_poly : ∀ target N, θ_sp target ≤ N →
      R target ≤ (N + 2) ^ d_sp ∧ β_sp target ≤ (N + 2) ^ d_sp ∧
      (∀ n ≤ N, T_sp target n ≤ (N + 2) ^ d_sp) ∧ T_bsp target N ≤ (N + 2) ^ d_sp)
    (hL_poly : ∀ target N, θ_sp target ≤ N → L target ≤ (N + 2) ^ d_sp)
    (hTfsp_poly : ∀ target N, T_fsp target N ≤ fitsSpace dT_sp target.length N)
    (mSp : Module String) (spEntry spFits spBound : String)
    (hSp_nr : mSp.NoRand) (hSp_nd : mSp.names.Nodup)
    (hSp_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mSp.Placed p idx →
      Meets w p (idx spEntry) (splitSpec w R β_sp L T_sp) ∧
      Meets w p (idx spFits) (splitFitsSpec w θ_sp dF_sp T_fsp) ∧
      Meets w p (idx spBound) (splitBoundSpec w R β_sp T_bsp))
    (C_wt θ_wt : ℕ → ℕ) (d_wt dF_wt dT_wt : ℕ) (T_fwt : ℕ → ℕ → ℕ)
    (hCwt_comp : Computable C_wt) (hθwt_comp : Computable θ_wt) (hTfwt_al : AlmostLinear T_fwt)
    (hWT_poly : ∀ k N, θ_wt k ≤ N → C_wt k * (N + 1) ≤ (N + 2) ^ d_wt)
    (hTfwt_poly : ∀ k N, T_fwt k N ≤ fitsSpace dT_wt k N)
    (mWT : Module String) (wtEntry wtFits : String)
    (hWT_nr : mWT.NoRand) (hWT_nd : mWT.names.Nodup)
    (hWT_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mWT.Placed p idx →
      Meets w p (idx wtEntry) (widthTestSpec w C_wt) ∧
      Meets w p (idx wtFits) (thresholdFitsSpec w θ_wt dF_wt T_fwt))
    (T_rm : ℕ × ℕ → ℕ → ℕ) (m_rm T_m_rm : ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ)
    (d_rm dF_rm dT_rm : ℕ) (T_frm : ℕ × ℕ → ℕ → ℕ)
    (hTrm_al : AlmostLinear T_rm) (hθrm_comp : Computable θ_rm) (hTfrm_al : AlmostLinear T_frm)
    (hRM_poly : ∀ a d N, θ_rm (a, d) ≤ N →
      (∀ n ≤ N, T_rm (a, d) n ≤ (N + 2) ^ d_rm) ∧ m_rm a ≤ (N + 2) ^ d_rm ∧
      T_m_rm a ≤ (N + 2) ^ d_rm)
    (hTfrm_poly : ∀ a d N, T_frm (a, d) N ≤ fitsSpace2 dT_rm a d N)
    (mRM : Module String) (rmFolio rmQuery rmGraph rmBound rmFits : String)
    (hRM_nr : mRM.NoRand) (hRM_nd : mRM.names.Nodup)
    (hRM_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mRM.Placed p idx →
      Meets w p (idx rmFolio) (rootedFolioSpec w T_rm) ∧
      Meets w p (idx rmQuery) (rootedQuerySpec w T_rm) ∧
      Meets w p (idx rmGraph) (rootedGraphSpec w m_rm T_rm) ∧
      Meets w p (idx rmBound) (rootedBoundSpec w m_rm T_m_rm) ∧
      Meets w p (idx rmFits) (thresholdFitsSpec2 w θ_rm dF_rm T_frm)) :
    DecompositionStatement := by
  obtain ⟨c, β, D_out, T_tot, P, hβ_comp, hDout_comp, hTtot_al, hP_det, hrun_all⟩ :=
    decomposeProg_runs_at_wordSize
      R β_sp L θ_sp d_sp dF_sp T_sp T_fsp T_bsp
      hR_comp hβsp_comp hL_comp hθsp_comp hTsp_al hTfsp_al hTbsp_al
      hR_pos hSp_poly mSp spEntry spFits spBound hSp_nr hSp_nd hSp_meets
      C_wt θ_wt d_wt dF_wt T_fwt hCwt_comp hθwt_comp hTfwt_al hWT_poly
      mWT wtEntry wtFits hWT_nr hWT_nd hWT_meets
      T_rm m_rm T_m_rm θ_rm d_rm dF_rm T_frm hTrm_al hθrm_comp hTfrm_al hRM_poly
      mRM rmFolio rmQuery rmGraph rmBound rmFits hRM_nr hRM_nd hRM_meets
  -- Compile `P` to a deterministic program `H'` without recursion.
  obtain ⟨H', hH'_nr, hH'_det, A, B, C₀, F, c₀, hsim⟩ := derec_wordSize_det P hP_det
  let K₀ := decomposeTimeCoeff d_sp d_wt d_rm dF_wt
  let d₀ := decomposeTimeExp d_sp d_wt d_rm dT_sp dT_wt dT_rm
  let d₁ := F * (K₀ + 19) + d₀
  let c' : ℕ := max c₀ (max (c + 1) (d₁ + 1))
  -- Build the combined `AlmostLinear` time bound `T'` for `H'`.
  let T' : List ℕ → ℕ → ℕ := fun t N =>
    A * T_tot t N + B * ((t.length + 2 * N + 2) + D_out t * (N + 1)) + C₀
  have hT'_al : AlmostLinear T' := by
    have hA : AlmostLinear (fun t N => A * T_tot t N) := hTtot_al.const_mul A
    have ha_comp : Computable (fun t : List ℕ => B * (2 + D_out t)) :=
      Primrec.nat_mul.to_comp.comp (Computable.const B)
        (Primrec.nat_add.to_comp.comp (Computable.const 2) hDout_comp)
    have hb_comp : Computable (fun t : List ℕ => B * (t.length + 2 + D_out t) + C₀) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const B)
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_add.to_comp.comp Primrec.list_length.to_comp (Computable.const 2))
            hDout_comp))
        (Computable.const C₀)
    have hlin : AlmostLinear (fun t N =>
        B * (2 + D_out t) * N + (B * (t.length + 2 + D_out t) + C₀)) :=
      AlmostLinear.linear ha_comp hb_comp
    refine AlmostLinear.of_le (fun t N => ?_) (hA.add hlin)
    dsimp only [T']
    have hring : B * ((t.length + 2 * N + 2) + D_out t * (N + 1)) + C₀ =
        B * (2 + D_out t) * N + (B * (t.length + 2 + D_out t) + C₀) := by ring
    omega
  have ⟨C', hC'_comp, hC'_bound⟩ := hT'_al
  refine ⟨c', β, D_out, C', hβ_comp, hDout_comp, hC'_comp, H', hH'_det, hH'_nr, fun H hH => ?_⟩
  obtain ⟨K, ε, hε_tendsto, hK_bound⟩ := hT'_al.exists_tendsto H.encode
  refine ⟨K, ε, hε_tendsto, fun G hG ω => ?_⟩
  let inp := H.encode ++ G.encode
  let M := inp.length + inp.foldr max 0 + 2
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; omega
  have hM_pos : 0 < M := by omega
  have hd0_ge2 : 2 ≤ d₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hc'_ge_c0 : c₀ ≤ c' := le_max_left _ _
  have hc'_ge_c1 : c + 1 ≤ c' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc'_ge_d1 : d₁ + 1 ≤ c' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc'_pred_pos : 1 ≤ c' - 1 := by omega
  -- Word-size comparisons: `wordSize c inp ≤ wordSize (c' - 1) inp ≤ wordSize c' inp - 1`.
  have hw_pred_le : wordSize (c' - 1) inp ≤ wordSize c' inp - 1 :=
    wordSize_pred_le_sub_one (by omega) inp
  have hw_c_le : wordSize c inp ≤ wordSize c' inp - 1 :=
    (Nat.mul_le_mul_right _ (by omega : c ≤ c' - 1)).trans hw_pred_le
  have hM_pow_lt : M ^ (c' - 1) < 2 ^ (wordSize c' inp - 1) :=
    lt_of_lt_of_le (pow_lt_two_pow_wordSize hc'_pred_pos inp)
      (Nat.pow_le_pow_right (by decide) hw_pred_le)
  -- Run `P` at word size `wordSize c' inp - 1`.
  obtain ⟨out, cost, -, hrunD, hans, hcost_le, hout_le⟩ :=
    hrun_all H G hH hG ω (wordSize c' inp - 1) hw_c_le
  -- Every input word is `< 2 ^ (wordSize c' inp - 1)`.
  have hwords_lt : ∀ v ∈ inp, v < 2 ^ (wordSize c' inp - 1) := by
    intro v hv
    have hv_le : v ≤ M := (le_foldr_max_of_mem hv).trans (by dsimp only [M]; omega)
    have hM_le : M ≤ M ^ (c' - 1) :=
      (by simp : M ≤ M ^ 1).trans (Nat.pow_le_pow_right hM_pos hc'_pred_pos)
    exact lt_of_le_of_lt (hv_le.trans hM_le) hM_pow_lt
  -- Bound the call-stack depth `D = decomposeMainTime ... + 19` by `K₀ * M ^ d₀ + 19`, hence `F * D ≤ 2 ^ (wordSize c' inp - 1)`.
  have hmain_poly : decomposeMainTime (decomposeScratchExp d_sp d_wt d_rm) dF_wt R L
      θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp ((G.size + 2) ^ d_sp) H G ≤
      K₀ * M ^ d₀ :=
    decomposeMainTime_poly_bound
      (fun target N hN =>
        let h := hSp_poly target N hN
        ⟨h.1, h.2.2.1, h.2.2.2⟩)
      hL_poly hWT_poly hRM_poly hTfsp_poly hTfwt_poly hTfrm_poly H G
  have hFD_le : F * (decomposeMainTime (decomposeScratchExp d_sp d_wt d_rm) dF_wt R L
      θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp ((G.size + 2) ^ d_sp) H G + 19) ≤
      2 ^ (wordSize c' inp - 1) := by
    have hMd0_pos : 1 ≤ M ^ d₀ := Nat.one_le_pow _ _ hM_pos
    have hD_le : decomposeMainTime (decomposeScratchExp d_sp d_wt d_rm) dF_wt R L
        θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp ((G.size + 2) ^ d_sp) H G + 19 ≤
        (K₀ + 19) * M ^ d₀ := by
      have hring : (K₀ + 19) * M ^ d₀ = K₀ * M ^ d₀ + 19 * M ^ d₀ := by ring
      have h19 : 19 ≤ 19 * M ^ d₀ := Nat.le_mul_of_pos_right 19 (by omega)
      omega
    have hFK_le : F * (K₀ + 19) ≤ M ^ (F * (K₀ + 19)) :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hM_ge2 _)
    have hprod_le : F * ((K₀ + 19) * M ^ d₀) ≤ M ^ d₁ := by
      calc F * ((K₀ + 19) * M ^ d₀)
          = (F * (K₀ + 19)) * M ^ d₀ := (Nat.mul_assoc F (K₀ + 19) (M ^ d₀)).symm
        _ ≤ M ^ (F * (K₀ + 19)) * M ^ d₀ := Nat.mul_le_mul_right _ hFK_le
        _ = M ^ d₁ := (Nat.pow_add M (F * (K₀ + 19)) d₀).symm
    exact ((Nat.mul_le_mul_left F hD_le).trans hprod_le).trans
      ((Nat.pow_le_pow_right hM_pos (by omega : d₁ ≤ c' - 1)).trans (Nat.le_of_lt hM_pow_lt))
  -- Simulate `P` by `H'` at word size `wordSize c' inp`.
  obtain ⟨cost', hrunH', hcost'_le⟩ :=
    hsim c' hc'_ge_c0 inp hwords_lt _ hFD_le ω out cost hrunD
  -- Bound `cost' ≤ T' H.encode G.size`.
  have hcost'_T' : cost' ≤ T' H.encode G.size := by
    have hinp_le : inp.length ≤ H.encode.length + 2 * G.size + 2 := by
      have hGenc : G.encode.length = 2 + 2 * G.m := graph_encode_length G
      have hGm : G.m ≤ G.size := Nat.le_add_left G.m G.n
      simp only [inp, List.length_append, hGenc]
      omega
    have h1 : A * cost ≤ A * T_tot H.encode G.size := Nat.mul_le_mul_left A hcost_le
    have h2 : B * (inp.length + out.length) ≤
        B * ((H.encode.length + 2 * G.size + 2) + D_out H.encode * (G.size + 1)) :=
      Nat.mul_le_mul_left B (Nat.add_le_add hinp_le hout_le)
    dsimp only [T']
    omega
  exact ⟨out, cost', hrunH', hans,
    le_trans (Nat.cast_le.mpr hcost'_T') (hK_bound G.size),
    fun k => le_trans (Nat.cast_le.mpr hcost'_T') (hC'_bound H.encode G.size k),
    hout_le⟩

/-- **Theorem 2.1 from `SplitContract`, `WidthTestContract`, and `RootedMinorContract`**
(Section 2; Section 5). -/
theorem theorem_2_1_of_widthContract
    (hSp : SplitContract)
    (hWT : WidthTestContract)
    (hRM : RootedMinorContract) :
    DecompositionStatement := by
  obtain ⟨R, β_sp, L, θ_sp, d_sp, dF_sp, dT_sp, T_sp, T_fsp, T_bsp,
    hR_comp, hβsp_comp, hL_comp, hθsp_comp, hTsp_al, hTfsp_al, hTbsp_al, hTfsp_poly,
    hR_pos, hSp_poly, mSp, spEntry, spFits, spBound,
    hSp_nr, hSp_nd, _, _, _, hSp_meets⟩ := hSp
  obtain ⟨C_wt, θ_wt, d_wt, dF_wt, dT_wt, T_fwt,
    hCwt_comp, hθwt_comp, hTfwt_al, hTfwt_poly, hWT_poly,
    mWT, wtEntry, wtFits, hWT_nr, hWT_nd, _, _, hWT_meets⟩ := hWT
  obtain ⟨T_rm, m_rm, T_m_rm, θ_rm, d_rm, dF_rm, dT_rm, T_frm,
    hTrm_al, _, _, hθrm_comp, hTfrm_al, hTfrm_poly, hRM_poly,
    mRM, rmFolio, rmQuery, rmGraph, rmBound, rmFits,
    hRM_nr, hRM_nd, _, _, _, _, _, hRM_meets⟩ := hRM
  exact theorem_2_1_nonRec_of_parts
    R β_sp L θ_sp d_sp dF_sp dT_sp T_sp T_fsp T_bsp
    hR_comp hβsp_comp hL_comp hθsp_comp hTsp_al hTfsp_al hTbsp_al
    hR_pos
    (fun t N h => let ⟨a, b, c, d, _⟩ := hSp_poly t N h; ⟨a, b, c, d⟩)
    (fun t N h => (hSp_poly t N h).2.2.2.2)
    hTfsp_poly
    mSp spEntry spFits spBound hSp_nr hSp_nd hSp_meets
    C_wt θ_wt d_wt dF_wt dT_wt T_fwt hCwt_comp hθwt_comp hTfwt_al hWT_poly hTfwt_poly
    mWT wtEntry wtFits hWT_nr hWT_nd hWT_meets
    T_rm m_rm T_m_rm θ_rm d_rm dF_rm dT_rm T_frm hTrm_al hθrm_comp hTfrm_al hRM_poly hTfrm_poly
    mRM rmFolio rmQuery rmGraph rmBound rmFits hRM_nr hRM_nd hRM_meets

/-- **Theorem 2.1 from module contracts** (Section 2; Section 5):
given `SplitContract`, `RootedMinorContract`, and `LeanContract`, the single deterministic word-RAM
program without recursion proves `DecompositionStatement`. -/
theorem theorem_2_1_of_contracts
    (hSp : SplitContract)
    (hRM : RootedMinorContract)
    (hLean : LeanContract) :
    DecompositionStatement :=
  theorem_2_1_of_widthContract hSp (widthTestContract_of_leanContract hLean) hRM

end MinorDecomp
