module

public import MinorDecomp.Drivers.SplitMain
public import MinorDecomp.Drivers.SplitFits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Polynomial capacity bounds for Lemma 5.1 (`SplitPolyBounds`)

Proves `splitContract_poly_bounds`: above `splitThreshold P.σ P.Q θ_s θ_lean θ_rm target ≤ N`,
the structural parameters `splitROf`, `splitBetaOf`, the local split budget `splitMainBudget P target n`
(for every `n ≤ N`), and the bound-evaluator cost `splitBoundCost P.Q P.T_sb target N` are all
bounded by `(N + 2) ^ d` for one fixed exponent `d` independent of `target` and `N`.
-/

@[expose] public section

namespace MinorDecomp

/-- Fixed polynomial exponent for `SplitContract`, depending only on the imported exponents
`d_s, d_l, d_rm` and the fixed concrete algorithm constants in `SplitBudgetParams`. -/
def splitContractDegree (K_cent K_tb K_we K_41 K_hc K_51 d_s d_l d_rm : ℕ) : ℕ :=
  let D := max d_s (max d_l (5 * d_rm)) + 9
  let kLog := Nat.log 2 (K_cent + K_tb + K_we + K_41 + K_hc + K_51 + 1) + 1
  D + kLog + 30

private lemma mul_pow_le_pow {c B a e : ℕ} (hB : 2 ≤ B) (hc : c ≤ 2 ^ a) :
    c * B ^ e ≤ B ^ (e + a) := by
  have h1 : c ≤ B ^ a := hc.trans (Nat.pow_le_pow_left hB a)
  calc c * B ^ e ≤ B ^ a * B ^ e := Nat.mul_le_mul_right _ h1
    _ = B ^ (e + a) := by rw [← Nat.pow_add, Nat.add_comm]

private lemma const_le_pow {c B a : ℕ} (hB : 2 ≤ B) (hc : c ≤ 2 ^ a) : c ≤ B ^ a :=
  hc.trans (Nat.pow_le_pow_left hB a)

private lemma poly_s1_bounds {q g R n B D kLog Kwe rmBud tsBud : ℕ}
    (hB2 : 2 ≤ B) (hD9 : 9 ≤ D)
    (hq : q ≤ B) (hg : g ≤ B) (hR : R ≤ B) (hn : n ≤ B)
    (hpow : (g * g + 1) ^ R ≤ B) (hcap : topRowAllowedCap g R ≤ B ^ 4)
    (hKwe : Kwe ≤ B ^ kLog) (hRm : rmBud ≤ B ^ D) (hTs : tsBud ≤ B ^ D) :
    topRowAllowedCap g R + topRowAllowedSpace g R + rmBud +
      wallOutCap n q + wallExtractSpace n q + tsBud ≤ B ^ (D + 3) ∧
    (g * g + 1) ^ R * (90 * (g * g * R) + 210 * (g * g) + 90 * R + 300) +
      rmBud + Kwe * (n + q * q + 1) + tsBud + 2000 * (q * q) + 250 * R + 1000 ≤
      B ^ (D + kLog + 12) := by
  have hBpos : 0 < B := by wr_omega
  have hB12 : B ≤ B ^ 2 := Nat.le_self_pow (by wr_omega) B
  have hB13 : B ≤ B ^ 3 := Nat.le_self_pow (by wr_omega) B
  have hB23 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hBpos (by wr_omega)
  have h1B2 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hBpos
  have h1B3 : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ hBpos
  have hB2D : B ^ 2 ≤ B ^ D := Nat.pow_le_pow_right hBpos (by wr_omega)
  have hB4D : B ^ 4 ≤ B ^ D := Nat.pow_le_pow_right hBpos (by wr_omega)
  have hB9D : B ^ 9 ≤ B ^ D := Nat.pow_le_pow_right hBpos hD9
  have hg2 : g * g ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul hg hg
  have hq2 : q * q ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
  constructor
  · unfold topRowAllowedSpace wallOutCap wallExtractSpace
    have h100 : 100 * B ^ 2 ≤ B ^ 9 := mul_pow_le_pow (a := 7) hB2 (by decide)
    have h4g : 4 * g * g = 4 * (g * g) := by ring
    have h8q : 8 * q * q = 8 * (q * q) := by ring
    have h47q : 47 * q * q = 47 * (q * q) := by ring
    have hmid : (2 + 4 * g * g) + R + g + (6 * n + 8 * q * q + 4) + (23 * n + 47 * q * q + 4) ≤
        100 * B ^ 2 := by
      clear * - h4g h8q h47q hg2 hq2 hg hR hn hB12 h1B2; wr_omega
    refine le_trans ?_ (mul_pow_le_pow (a := 3) (e := D) hB2 (by decide : 6 ≤ 2 ^ 3))
    clear * - hcap hB4D hmid h100 hB9D hRm hTs; wr_omega
  · have hg2R : g * g * R ≤ B ^ 3 := by
      calc g * g * R ≤ B ^ 2 * B := Nat.mul_le_mul hg2 hR
        _ = B ^ 3 := by ring
    have hinner : 90 * (g * g * R) + 210 * (g * g) + 90 * R + 300 ≤ 690 * B ^ 3 := by wr_omega
    have hterm1 : (g * g + 1) ^ R * (90 * (g * g * R) + 210 * (g * g) + 90 * R + 300) ≤
        690 * B ^ 4 := by
      calc _ ≤ B * (690 * B ^ 3) := Nat.mul_le_mul hpow hinner
        _ = 690 * B ^ 4 := by ring
    have hkw : Kwe * (n + q * q + 1) ≤ B ^ (kLog + 4) := by
      have h2 : n + q * q + 1 ≤ 3 * B ^ 2 := by wr_omega
      calc Kwe * (n + q * q + 1) ≤ B ^ kLog * B ^ 4 :=
            Nat.mul_le_mul hKwe (h2.trans (mul_pow_le_pow (a := 2) hB2 (by decide)))
        _ = B ^ (kLog + 4) := (Nat.pow_add B kLog 4).symm
    have hrest : 2000 * (q * q) + 250 * R + 1000 ≤ 3250 * B ^ 2 := by wr_omega
    have hA : B ^ D ≤ B ^ (D + kLog) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hB4' : B ^ 4 ≤ B ^ (D + kLog) := hB4D.trans hA
    have hB2' : B ^ 2 ≤ B ^ (D + kLog) := hB2D.trans hA
    have hkw' : B ^ (kLog + 4) ≤ B ^ (D + kLog) := Nat.pow_le_pow_right hBpos (by wr_omega)
    refine le_trans ?_ (mul_pow_le_pow (a := 12) (e := D + kLog) hB2 (by decide : 3945 ≤ 2 ^ 12))
    wr_linarith only [hterm1, hRm, hkw, hTs, hrest, hA, hB4', hB2', hkw']

private lemma poly_large_aux {s R n B D s1Sp : ℕ}
    (hB2 : 2 ≤ B) (hD8 : 8 ≤ D)
    (hs : s ≤ B) (hR : R ≤ B) (hn : n ≤ B) (hs1 : s1Sp ≤ B ^ (D + 3))
    (hclog : Nat.clog 2 n + 1 ≤ B) :
    lemma61E0Cap s n s1Sp s1Sp ≤ B ^ (D + 10) ∧
    lemma61Space s n s1Sp s1Sp s1Sp ≤ B ^ (D + 13) ∧
    torsoCandCap n (6 * s + 6 + 6 * R) (6 * R) ≤ B ^ 9 ∧
    lemma71Space n n (6 * s + 6 + 6 * R) (6 * R) (lemma61E0Cap s n s1Sp s1Sp) ≤ B ^ (D + 17) := by
  have hBpos : 0 < B := by wr_omega
  have hB12 : B ≤ B ^ 2 := Nat.le_self_pow (by wr_omega) B
  have h1B2 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hBpos
  have hB1D : B ≤ B ^ D := (Nat.le_self_pow (by wr_omega) B).trans (Nat.pow_le_pow_right hBpos hD8)
  have hB2D : B ^ 2 ≤ B ^ D := Nat.pow_le_pow_right hBpos (by wr_omega)
  have hB3D : B ^ 3 ≤ B ^ D := Nat.pow_le_pow_right hBpos (by wr_omega)
  have he0 : lemma61E0Cap s n s1Sp s1Sp ≤ B ^ (D + 10) := by
    unfold lemma61E0Cap
    have h2s : (2 * s + 1) ^ 2 ≤ 9 * B ^ 2 := by
      have h1 : (2 * s + 1) ^ 2 ≤ (3 * B) ^ 2 := Nat.pow_le_pow_left (by wr_omega) 2
      have h2 : (3 * B) ^ 2 = 9 * B ^ 2 := by ring
      wr_omega
    have hfac : (2 * (2 * s + 1) ^ 2 + 2 * s + 4) * n ≤ 24 * B ^ 3 := by
      calc _ ≤ (24 * B ^ 2) * B := Nat.mul_le_mul (by wr_omega) hn
        _ = 24 * B ^ 3 := by ring
    have hB3' : B ^ 3 ≤ B ^ (D + 3) := hB3D.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    have h1' : 1 ≤ B ^ (D + 3) := Nat.one_le_pow _ _ hBpos
    exact (by wr_omega : _ ≤ 100 * B ^ (D + 3)).trans (mul_pow_le_pow (a := 7) hB2 (by decide))
  have hsp41 : lemma61Space s n s1Sp s1Sp s1Sp ≤ B ^ (D + 13) := by
    unfold lemma61Space ordCellsMapSpace lemma61VortWorkSpace
    have hsn : (s + 2) * n ≤ 2 * B ^ 2 := by
      calc (s + 2) * n ≤ (2 * B) * B := Nat.mul_le_mul (by wr_omega) hn
        _ = 2 * B ^ 2 := by ring
    have hB2' : B ^ 2 ≤ B ^ (D + 3) := hB2D.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    have hvort : 40 * ((s + 2) * n + s1Sp) * (Nat.clog 2 n + 1) ≤ 120 * B ^ (D + 4) := by
      calc _ ≤ 40 * (3 * B ^ (D + 3)) * B :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by wr_omega)) hclog
        _ = 120 * B ^ (D + 4) := by rw [pow_succ]; ring
    have h10 : B ^ (D + 10) ≤ B ^ (D + 11) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have h120 : 120 * B ^ (D + 4) ≤ B ^ (D + 11) := mul_pow_le_pow (a := 7) hB2 (by decide)
    have h107 : 107 * B ^ (D + 3) ≤ B ^ (D + 11) := mul_pow_le_pow (a := 8) hB2 (by decide)
    have h105 : 105 * B ≤ B ^ (D + 11) := by
      have := mul_pow_le_pow (a := 7) (e := 1) hB2 (by decide : 105 ≤ 2 ^ 7)
      simpa using this.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    exact (by wr_omega : _ ≤ 4 * B ^ (D + 11)).trans (mul_pow_le_pow (a := 2) hB2 (by decide))
  have hmc : torsoCandCap n (6 * s + 6 + 6 * R) (6 * R) ≤ B ^ 9 := by
    unfold torsoCandCap
    have h1 : (6 * s + 6 + 6 * R) * (n + n) ≤ 30 * B ^ 2 := by
      calc _ ≤ (15 * B) * (2 * B) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
        _ = 30 * B ^ 2 := by ring
    have h2 : 6 * R * (6 * R) ≤ 36 * B ^ 2 := by
      calc _ ≤ (6 * B) * (6 * B) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
        _ = 36 * B ^ 2 := by ring
    exact (by wr_omega : _ ≤ 67 * B ^ 2).trans (mul_pow_le_pow (a := 7) hB2 (by decide))
  have hl71 : lemma71Space n n (6 * s + 6 + 6 * R) (6 * R) (lemma61E0Cap s n s1Sp s1Sp) ≤ B ^ (D + 17) := by
    unfold lemma71Space mapCompressSpace torsoBuildSpace markQuerySpace
    have hB9 : B ^ 9 ≤ B ^ (D + 10) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hB1' : B ≤ B ^ (D + 10) := hB1D.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    have h1' : 1 ≤ B ^ (D + 10) := Nat.one_le_pow _ _ hBpos
    dsimp only; exact (by wr_omega : _ ≤ 120 * B ^ (D + 10)).trans (mul_pow_le_pow (a := 7) hB2 (by decide))
  exact ⟨he0, hsp41, hmc, hl71⟩

private lemma poly_large_bounds {s R n B D kLog s1Sp s1Cost K41 Khc K51 : ℕ}
    (hB2 : 2 ≤ B) (hD8 : 8 ≤ D)
    (hs : s ≤ B) (hR : R ≤ B) (hn : n ≤ B)
    (hs1 : s1Sp ≤ B ^ (D + 3)) (hs1C : s1Cost ≤ B ^ (D + kLog + 12))
    (hK41 : K41 ≤ B ^ kLog) (hKhc : Khc ≤ B ^ kLog) (hK51 : K51 ≤ B ^ kLog)
    (hclog : Nat.clog 2 n + 1 ≤ B) (hlog : Nat.log 2 (n + 1) + 1 ≤ B) :
    let xMax := 6 * R
    let sp41 := lemma61Space s n s1Sp s1Sp s1Sp
    let degB := 6 * s + 6 + 6 * R
    let e0 := lemma61E0Cap s n s1Sp s1Sp
    let mCap := torsoCandCap n degB xMax
    7 + s1Sp + (sp41 + n + (xMax + n) + 2 + splitHeavyCompSpace n n) +
      splitLargeStage2BSpace n n degB xMax e0 n ≤ B ^ (D + 20) ∧
    s1Cost + (K41 * ((s + 1) * (s + 1) * (n + s1Sp + 1) * (Nat.log 2 (n + 1) + 1)) +
        Khc * (n + xMax + 1) + sp41 + splitHeavyCompSpace n n + 25 * (Nat.clog 2 n + 1) + 700) +
      (K51 * ((degB + 1) * (n + 1) + xMax * xMax + e0 + s1Sp + (xMax + 3 * s + 3) + 1) +
        lemma71Space n n degB xMax e0 + 34 * mCap + 34 * n + 17 * e0 + 400) + 500 ≤
      B ^ (D + kLog + 25) := by
  have hBpos : 0 < B := by wr_omega
  have hB1D : B ≤ B ^ D := (Nat.le_self_pow (by wr_omega) B).trans (Nat.pow_le_pow_right hBpos hD8)
  have hB2D : B ^ 2 ≤ B ^ D := Nat.pow_le_pow_right hBpos (by wr_omega)
  obtain ⟨he0, hsp41, hmc, hl71⟩ := poly_large_aux hB2 hD8 hs hR hn hs1 hclog
  dsimp only
  constructor
  · unfold splitLargeStage2BSpace splitHeavyCompSpace
    have hA : B ^ (D + 3) ≤ B ^ (D + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hB' : B ^ (D + 13) ≤ B ^ (D + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have h2e : 2 * B ^ (D + 10) ≤ B ^ (D + 17) :=
      (mul_pow_le_pow (a := 1) hB2 (by decide)).trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    have h4m : 4 * B ^ 9 ≤ B ^ (D + 17) :=
      (mul_pow_le_pow (a := 2) hB2 (by decide)).trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    have h64 : 64 * B ≤ B ^ (D + 17) := by
      have := mul_pow_le_pow (a := 6) (e := 1) hB2 (by decide : 64 ≤ 2 ^ 6)
      simpa using this.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    dsimp only
    refine le_trans ?_ (mul_pow_le_pow (a := 3) hB2 (by decide : 8 ≤ 2 ^ 3))
    wr_omega
  · have hl61_c : K41 * ((s + 1) * (s + 1) * (n + s1Sp + 1) * (Nat.log 2 (n + 1) + 1)) ≤
        B ^ (D + kLog + 10) := by
      have h1 : (s + 1) * (s + 1) ≤ 4 * B ^ 2 := by
        calc _ ≤ (2 * B) * (2 * B) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
          _ = 4 * B ^ 2 := by ring
      have h2 : n + s1Sp + 1 ≤ 3 * B ^ (D + 3) := by
        have : B ≤ B ^ (D + 3) := hB1D.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
        have : 1 ≤ B ^ (D + 3) := Nat.one_le_pow _ _ hBpos
        wr_omega
      have h3 : (s + 1) * (s + 1) * (n + s1Sp + 1) * (Nat.log 2 (n + 1) + 1) ≤ 12 * B ^ (D + 6) := by
        calc _ ≤ (4 * B ^ 2) * (3 * B ^ (D + 3)) * B := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hlog
          _ = 12 * B ^ (D + 6) := by
              rw [show D + 6 = 2 + (D + 3) + 1 by wr_omega, Nat.pow_add, Nat.pow_add, pow_one]; ring
      calc _ ≤ B ^ kLog * B ^ (D + 10) :=
            Nat.mul_le_mul hK41 (h3.trans (mul_pow_le_pow (a := 4) hB2 (by decide)))
        _ = B ^ (D + kLog + 10) := by rw [← Nat.pow_add]; congr 1; wr_omega
    have hhc_c : Khc * (n + 6 * R + 1) ≤ B ^ (D + kLog + 10) := by
      have h2 : 8 * B ≤ B ^ (D + 10) := by
        have := mul_pow_le_pow (a := 3) (e := 1) hB2 (by decide : 8 ≤ 2 ^ 3)
        simpa using this.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
      calc _ ≤ B ^ kLog * B ^ (D + 10) := Nat.mul_le_mul hKhc ((by wr_omega : n + 6 * R + 1 ≤ 8 * B).trans h2)
        _ = B ^ (D + kLog + 10) := by rw [← Nat.pow_add]; congr 1; wr_omega
    have hs2b_c : K51 * ((6 * s + 6 + 6 * R + 1) * (n + 1) + 6 * R * (6 * R) +
        lemma61E0Cap s n s1Sp s1Sp + s1Sp + (6 * R + 3 * s + 3) + 1) ≤ B ^ (D + kLog + 17) := by
      have h1 : (6 * s + 6 + 6 * R + 1) * (n + 1) ≤ 32 * B ^ 2 := by
        calc _ ≤ (16 * B) * (2 * B) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
          _ = 32 * B ^ 2 := by ring
      have h2 : 6 * R * (6 * R) ≤ 36 * B ^ 2 := by
        calc _ ≤ (6 * B) * (6 * B) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
          _ = 36 * B ^ 2 := by ring
      have hB2' : B ^ 2 ≤ B ^ (D + 10) := hB2D.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
      have hB3' : B ^ (D + 3) ≤ B ^ (D + 10) := Nat.pow_le_pow_right hBpos (by wr_omega)
      have hB1' : B ≤ B ^ (D + 10) := hB1D.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
      calc _ ≤ B ^ kLog * B ^ (D + 17) :=
            Nat.mul_le_mul hK51 ((by wr_omega : _ ≤ 85 * B ^ (D + 10)).trans (mul_pow_le_pow (a := 7) hB2 (by decide)))
        _ = B ^ (D + kLog + 17) := by rw [← Nat.pow_add]; congr 1; wr_omega
    unfold splitHeavyCompSpace
    have hbase12 : B ^ (D + kLog + 12) ≤ B ^ (D + kLog + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hbase10 : B ^ (D + kLog + 10) ≤ B ^ (D + kLog + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hbase13 : B ^ (D + 13) ≤ B ^ (D + kLog + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hbase17a : B ^ (D + 17) ≤ B ^ (D + kLog + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hbase10a : B ^ (D + 10) ≤ B ^ (D + kLog + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hbase9 : B ^ 9 ≤ B ^ (D + kLog + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hbase1 : B ≤ B ^ (D + kLog + 17) := hB1D.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    have hconst : 1700 ≤ B ^ (D + kLog + 17) :=
      (const_le_pow (a := 11) hB2 (by decide)).trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    refine le_trans ?_ (mul_pow_le_pow (a := 8) (e := D + kLog + 17) hB2 (by decide : 140 ≤ 2 ^ 8))
    wr_linarith only [hs1C, hl61_c, hhc_c, hsp41, hclog, hs2b_c, hl71, hmc, hn, he0,
      hbase12, hbase10, hbase13, hbase17a, hbase10a, hbase9, hbase1, hconst]

private lemma poly_small_pref_bounds {R a0Sq n B D kLog Kcent Ktb tsbBud leanBud : ℕ}
    (hB2 : 2 ≤ B) (hD8 : 8 ≤ D)
    (hR : R ≤ B) (ha2 : a0Sq ≤ B) (hn : n ≤ B)
    (hKc : Kcent ≤ B ^ kLog) (hKtb : Ktb ≤ B ^ kLog)
    (hTsb : tsbBud ≤ B ^ D) (hLean : leanBud ≤ B ^ D) :
    2 + tsbBud + 2 + leanBud + n + (2 * n + 10 * leanBud + 1) ≤ B ^ (D + 20) ∧
    tsbBud + (1000 * a0Sq + 220) + leanBud + (2 * n + 10 * leanBud + 1) +
      Kcent * (n + leanBud + 1) + 600 ≤ B ^ (D + kLog + 25) ∧
    splitSmallBagOutCap n n R (6 * R) + splitSmallBagSpace n n R (6 * R) ≤ B ^ (D + 20) ∧
    (Ktb + 450) * ((7 * R + 1) * (n + 1) + (6 * R) * (6 * R)) +
      splitSmallBagSpace n n R (6 * R) + 300 ≤ B ^ (D + kLog + 25) := by
  have hBpos : 0 < B := by wr_omega
  have hB12 : B ≤ B ^ 2 := Nat.le_self_pow (by wr_omega) B
  have hB1D : B ≤ B ^ D := (Nat.le_self_pow (by wr_omega) B).trans (Nat.pow_le_pow_right hBpos hD8)
  have h1D : 1 ≤ B ^ D := Nat.one_le_pow _ _ hBpos
  have hmc : torsoCandCap n (7 * R) (6 * R) ≤ B ^ 9 := by
    unfold torsoCandCap
    have h1 : 7 * R * (n + n) ≤ 14 * B ^ 2 := by
      calc _ ≤ (7 * B) * (2 * B) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
        _ = 14 * B ^ 2 := by ring
    have h2 : 6 * R * (6 * R) ≤ 36 * B ^ 2 := by
      calc _ ≤ (6 * B) * (6 * B) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
        _ = 36 * B ^ 2 := by ring
    exact (by wr_omega : _ ≤ 51 * B ^ 2).trans (mul_pow_le_pow (a := 7) hB2 (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (by wr_omega : _ ≤ 20 * B ^ D).trans
      ((mul_pow_le_pow (a := 5) hB2 (by decide)).trans (Nat.pow_le_pow_right hBpos (by wr_omega)))
  · have htermC : Kcent * (n + leanBud + 1) ≤ B ^ (D + kLog + 2) := by
      calc _ ≤ B ^ kLog * (3 * B ^ D) := Nat.mul_le_mul hKc (by wr_omega)
        _ = 3 * B ^ (D + kLog) := by rw [Nat.pow_add]; ring
        _ ≤ B ^ (D + kLog + 2) := mul_pow_le_pow (a := 2) hB2 (by decide)
    have hA : B ^ D ≤ B ^ (D + kLog + 2) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have hB1' : B ≤ B ^ (D + kLog + 2) := hB1D.trans hA
    have h1' : 1 ≤ B ^ (D + kLog + 2) := Nat.one_le_pow _ _ hBpos
    exact (by wr_omega : _ ≤ 1840 * B ^ (D + kLog + 2)).trans
      ((mul_pow_le_pow (a := 11) hB2 (by decide)).trans (Nat.pow_le_pow_right hBpos (by wr_omega)))
  · unfold splitSmallBagOutCap; rw [splitSmallBagSpace_simplified]
    have h9 : B ^ 9 ≤ B ^ (D + 10) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have h1 : B ≤ B ^ (D + 10) := hB1D.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    exact (by wr_omega : _ ≤ 41 * B ^ (D + 10)).trans
      ((mul_pow_le_pow (a := 6) hB2 (by decide)).trans (Nat.pow_le_pow_right hBpos (by wr_omega)))
  · rw [splitSmallBagSpace_simplified]
    have h1k : 1 ≤ B ^ kLog := Nat.one_le_pow _ _ hBpos
    have hinner : (7 * R + 1) * (n + 1) + 6 * R * (6 * R) ≤ 52 * B ^ 2 := by
      have h1 : (7 * R + 1) * (n + 1) ≤ 16 * B ^ 2 := by
        calc _ ≤ (8 * B) * (2 * B) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
          _ = 16 * B ^ 2 := by ring
      have h2 : 6 * R * (6 * R) ≤ 36 * B ^ 2 := by
        calc _ ≤ (6 * B) * (6 * B) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
          _ = 36 * B ^ 2 := by ring
      wr_omega
    have hterm1 : (Ktb + 450) * ((7 * R + 1) * (n + 1) + 6 * R * (6 * R)) ≤ B ^ (kLog + 17) := by
      calc _ ≤ (451 * B ^ kLog) * (52 * B ^ 2) := Nat.mul_le_mul (by wr_omega) hinner
        _ = 23452 * B ^ (kLog + 2) := by rw [Nat.pow_add]; ring
        _ ≤ B ^ (kLog + 17) := mul_pow_le_pow (a := 15) hB2 (by decide)
    have hA : B ^ (kLog + 17) ≤ B ^ (D + kLog + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have h9 : B ^ 9 ≤ B ^ (D + kLog + 17) := Nat.pow_le_pow_right hBpos (by wr_omega)
    have h1 : B ≤ B ^ (D + kLog + 17) := hB1D.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    have hc : 310 ≤ B ^ (D + kLog + 17) :=
      (const_le_pow (a := 9) hB2 (by decide)).trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    exact (by wr_omega : _ ≤ 27 * B ^ (D + kLog + 17)).trans
      ((mul_pow_le_pow (a := 5) hB2 (by decide)).trans (Nat.pow_le_pow_right hBpos (by wr_omega)))

/-- All five polynomial capacity inequalities required by `SplitContract` (`R`, `β`, `T`, `T_b`,
and the linear drawing-length factor `L`) hold above
`splitThreshold P.σ P.Q θ_s θ_lean θ_rm target ≤ N`. -/
theorem splitContract_poly_bounds (P : SplitBudgetParams)
    {θ_s : List ℕ → ℕ} {θ_lean : ℕ → ℕ} {θ_rm : ℕ × ℕ → ℕ} {d_s d_l d_rm : ℕ}
    (hσ10 : ∀ t, 10 ≤ P.σ t)
    (hQge : ∀ t, 3 * P.σ t + 5 ≤ P.Q t)
    (hSurfPoly : ∀ t N, θ_s t ≤ N →
      P.σ t ≤ (N + 2) ^ d_s ∧ P.Q t ≤ (N + 2) ^ d_s ∧
      (∀ n ≤ N, P.T_s t n ≤ (N + 2) ^ d_s) ∧ (∀ n ≤ N, P.T_sb t n ≤ (N + 2) ^ d_s))
    (hLeanPoly : ∀ h N, 1 ≤ h → θ_lean h ≤ N →
      P.C_lean h * (N + 1) + P.C'_lean * (N + 1) ≤ (N + 2) ^ d_l)
    (hRmPoly : ∀ a d N, θ_rm (a, d) ≤ N → ∀ n ≤ N, P.T_rm (a, d) n ≤ (N + 2) ^ d_rm)
    (target : List ℕ) (N : ℕ) (hthr : splitThreshold P.σ P.Q θ_s θ_lean θ_rm target ≤ N) :
    let d := splitContractDegree P.K_cent P.K_tb P.K_we P.K_41 P.K_hc P.K_51 d_s d_l d_rm
    splitROf P.σ P.Q target ≤ (N + 2) ^ d ∧
    splitBetaOf P.σ P.Q target ≤ (N + 2) ^ d ∧
    (∀ n ≤ N, splitMainBudget P target n ≤ (N + 2) ^ d) ∧
    splitBoundCost P.Q P.T_sb target N ≤ (N + 2) ^ d ∧
    splitLinFactorOf P.σ P.Q target ≤ (N + 2) ^ d := by
  intro d
  wr_set s := P.σ target
  wr_set q := P.Q target
  wr_set g := splitG q
  wr_set a0 := splitA q
  wr_set h := splitH s q
  wr_set R := splitR s q
  wr_set β := splitBeta s q
  wr_set B := N + 2
  wr_set D := max d_s (max d_l (5 * d_rm)) + 9
  wr_set Ksum := P.K_cent + P.K_tb + P.K_we + P.K_41 + P.K_hc + P.K_51 + 1
  wr_set kLog := Nat.log 2 Ksum + 1
  have hB2 : 2 ≤ B := by dsimp [B]; wr_omega
  have hBpos : 0 < B := by wr_omega
  have hD9 : 9 ≤ D := by dsimp [D]; wr_omega
  have hD8 : 8 ≤ D := by wr_omega
  have hK_le : Ksum ≤ B ^ kLog :=
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self one_lt_two Ksum)).trans (Nat.pow_le_pow_left hB2 kLog)
  have hθs : θ_s target ≤ N := (le_max_left _ _).trans hthr
  have hmid1 : max β ((g * g + 1) ^ R) ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hthr)
  have hβ_N : β ≤ N := (le_max_left _ _).trans hmid1
  have hpow_N : (g * g + 1) ^ R ≤ N := (le_max_right _ _).trans hmid1
  have hmid2 : max (θ_lean h) (θ_rm (R, g * g - g)) ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hthr)
  have hθl : θ_lean h ≤ N := (le_max_left _ _).trans hmid2
  have hθrm : θ_rm (R, g * g - g) ≤ N := (le_max_right _ _).trans hmid2
  have hch := split_param_chain (hσ10 target) (hQge target)
  have hs_N : s ≤ N := by dsimp [s, q, g, a0, h, R, β] at hch hβ_N ⊢; wr_omega
  have hq_N : q ≤ N := by dsimp [s, q, g, a0, h, R, β] at hch hβ_N ⊢; wr_omega
  have hg_N : g ≤ N := by dsimp [s, q, g, a0, h, R, β] at hch hβ_N ⊢; wr_omega
  have ha2_N : a0 * a0 ≤ N := by dsimp [s, q, g, a0, h, R, β] at hch hβ_N ⊢; wr_omega
  have hR_N : R ≤ N := by dsimp [s, q, g, a0, h, R, β] at hch hβ_N ⊢; wr_omega
  clear hch
  have hs_B : s ≤ B := by dsimp [B]; wr_omega
  have hq_B : q ≤ B := by dsimp [B]; wr_omega
  have hg_B : g ≤ B := by dsimp [B]; wr_omega
  have ha2_B : a0 * a0 ≤ B := by dsimp [B]; wr_omega
  have hR_B : R ≤ B := by dsimp [B]; wr_omega
  have hβ_B : β ≤ B := by dsimp [B]; wr_omega
  have hpow_B : (g * g + 1) ^ R ≤ B := by dsimp [B]; wr_omega
  have hR_d : R ≤ B ^ d := hR_B.trans (Nat.le_self_pow (by dsimp [d, splitContractDegree]; wr_omega) B)
  have hβ_d : β ≤ B ^ d := hβ_B.trans (Nat.le_self_pow (by dsimp [d, splitContractDegree]; wr_omega) B)
  obtain ⟨_, _, hTs_bd, hTsb_bd⟩ := hSurfPoly target N hθs
  have hTsb_N : P.T_sb target N ≤ B ^ D :=
    (hTsb_bd N le_rfl).trans (Nat.pow_le_pow_right hBpos (by dsimp [D]; wr_omega))
  have hBoundCost : splitBoundCost P.Q P.T_sb target N ≤ B ^ d := by
    unfold splitBoundCost
    have h2 : 1500 * B ≤ B ^ 12 := by
      have := mul_pow_le_pow (a := 11) (e := 1) hB2 (by decide : 1500 ≤ 2 ^ 11)
      simpa using this
    have hA : P.T_sb target N ≤ B ^ (D + 4) := hTsb_N.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    have hB' : 1500 * B ≤ B ^ (D + 4) := h2.trans (Nat.pow_le_pow_right hBpos (by wr_omega))
    have h3 : P.T_sb target N + 1200 * (a0 * a0) + 300 ≤ 2 * B ^ (D + 4) := by wr_omega
    refine le_trans ?_ ((mul_pow_le_pow (a := 1) (e := D + 4) hB2 (by decide : 2 ≤ 2 ^ 1)).trans
      (Nat.pow_le_pow_right hBpos (by dsimp [d, splitContractDegree, D]; wr_omega)))
    dsimp [a0, q] at h3 ⊢; exact h3
  have hcap_add : topRowAllowedCap g R + B ≤ B ^ 4 := by
    unfold topRowAllowedCap
    have h5g : 5 * g * g + R + 3 ≤ 5 * N * N + N + 3 := by wr_nlinarith only [hg_N, hR_N]
    have hprod : (g * g + 1) ^ R * (5 * g * g + R + 3) ≤ N * (5 * N * N + N + 3) :=
      Nat.mul_le_mul hpow_N h5g
    have hB4 : (N + 2) ^ 4 = N ^ 4 + 8 * N ^ 3 + 24 * N ^ 2 + 32 * N + 16 := by ring
    dsimp [B]; wr_nlinarith only [hprod, hB4]
  have hcap_B4 : topRowAllowedCap g R ≤ B ^ 4 := by wr_omega
  have hN_le_B4 : N ≤ B ^ 4 := (by dsimp [B]; wr_omega : N ≤ B).trans (Nat.le_self_pow (by wr_omega) B)
  have hB4_ge2 : 2 ≤ B ^ 4 := (by decide : 2 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
  have hh_pos : 1 ≤ h := by dsimp [h]; unfold splitH splitRho; wr_omega
  have hlean_N : P.C_lean h * (N + 1) + P.C'_lean * (N + 1) ≤ B ^ D :=
    (hLeanPoly h N hh_pos hθl).trans (Nat.pow_le_pow_right hBpos (by dsimp [D]; wr_omega))
  have hLinFactor : splitLinFactorOf P.σ P.Q target ≤ B ^ d := by
    unfold splitLinFactorOf splitLinFactor lemma71LinFactor
    have hβ_ge : 4 * s + 3 + 6 * R + (4 * s + 3 + 6 * R + 3 * s) * (2 * s + 1) ≤ β := by
      unfold β splitBeta; exact le_max_right _ _
    have hs10 : 10 ≤ s := hσ10 target
    have hmul : (4 * s + 3 + 6 * R + 1) * (2 * s + 1) ≤ (4 * s + 3 + 6 * R + 3 * s) * (2 * s + 1) :=
      Nat.mul_le_mul_right (2 * s + 1) (by wr_omega)
    have hlin_le : 4 * s + 3 + 6 * R + (4 * s + 3 + 6 * R + 3 * s) * (2 * s + 1) +
        (4 * s + 3 + 6 * R + 1) * (2 * s + 1) + 5 * s + 40 * s + 50 ≤ 72 * B := by
      wr_omega
    have h72 : 72 * B ≤ B ^ 8 := by
      have := mul_pow_le_pow (a := 7) (e := 1) hB2 (by decide : 72 ≤ 2 ^ 7)
      simpa using this
    exact hlin_le.trans (h72.trans (Nat.pow_le_pow_right hBpos (by dsimp [d, splitContractDegree, D]; wr_omega)))
  refine ⟨hR_d, hβ_d, fun n hn => ?_, hBoundCost, hLinFactor⟩
  have hn_B : n ≤ B := by dsimp [B]; wr_omega
  have hTs_n : P.T_s target n ≤ B ^ D :=
    (hTs_bd n hn).trans (Nat.pow_le_pow_right hBpos (by dsimp [D]; wr_omega))
  have hTsb_n : P.T_sb target n ≤ B ^ D :=
    (hTsb_bd n hn).trans (Nat.pow_le_pow_right hBpos (by dsimp [D]; wr_omega))
  have hRm_n : P.T_rm (R, g * g - g) (n + (encodeConcreteRows (topRowGridAllowed g R)).length) ≤ B ^ D := by
    have hal := encodeConcreteRows_topRowGridAllowed_le g R
    have harg : n + (encodeConcreteRows (topRowGridAllowed g R)).length ≤ B ^ 4 := by wr_omega
    have h1 := hRmPoly R (g * g - g) (B ^ 4) (hθrm.trans hN_le_B4) _ harg
    have hbase : B ^ 4 + 2 ≤ B ^ 5 := by
      calc B ^ 4 + 2 ≤ 2 * B ^ 4 := by wr_omega
        _ ≤ B * B ^ 4 := Nat.mul_le_mul_right _ hB2
        _ = B ^ 5 := by ring
    calc _ ≤ (B ^ 4 + 2) ^ d_rm := h1
      _ ≤ (B ^ 5) ^ d_rm := Nat.pow_le_pow_left hbase d_rm
      _ = B ^ (5 * d_rm) := (pow_mul B 5 d_rm).symm
      _ ≤ B ^ D := Nat.pow_le_pow_right hBpos (by dsimp [D]; wr_omega)
  have hlean_n : splitLeanBudMax P target n ≤ B ^ D := by
    unfold splitLeanBudMax
    have h1 : P.C_lean h * (n + 1) ≤ P.C_lean h * (N + 1) := Nat.mul_le_mul_left _ (by wr_omega)
    have h2 : P.C'_lean * (n + 1) ≤ P.C'_lean * (N + 1) := Nat.mul_le_mul_left _ (by wr_omega)
    dsimp [h, s, q] at h1 hlean_N ⊢; wr_omega
  have hclog_B : Nat.clog 2 n + 1 ≤ B := by
    have h1 : Nat.clog 2 n ≤ n := by
      by_cases h0 : n = 0
      · subst h0; simp
      · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    dsimp [B]; wr_omega
  have hlog_B : Nat.log 2 (n + 1) + 1 ≤ B := by
    have h1 : Nat.log 2 (n + 1) ≤ n + 1 := Nat.log_le_self 2 (n + 1)
    dsimp [B]; wr_omega
  have hKc : P.K_cent ≤ B ^ kLog := (by dsimp [Ksum]; wr_omega : P.K_cent ≤ Ksum).trans hK_le
  have hKtb : P.K_tb ≤ B ^ kLog := (by dsimp [Ksum]; wr_omega : P.K_tb ≤ Ksum).trans hK_le
  have hKwe : P.K_we ≤ B ^ kLog := (by dsimp [Ksum]; wr_omega : P.K_we ≤ Ksum).trans hK_le
  have hK41 : P.K_41 ≤ B ^ kLog := (by dsimp [Ksum]; wr_omega : P.K_41 ≤ Ksum).trans hK_le
  have hKhc : P.K_hc ≤ B ^ kLog := (by dsimp [Ksum]; wr_omega : P.K_hc ≤ Ksum).trans hK_le
  have hK51 : P.K_51 ≤ B ^ kLog := (by dsimp [Ksum]; wr_omega : P.K_51 ≤ Ksum).trans hK_le
  have ⟨hs1Sp_le, hs1Cost_le⟩ := poly_s1_bounds hB2 hD9 hq_B hg_B hR_B hn_B hpow_B
    hcap_B4 hKwe hRm_n hTs_n
  have ⟨hlgSp_le, hlgCost_le⟩ := poly_large_bounds hB2 hD8 hs_B hR_B hn_B hs1Sp_le hs1Cost_le
    hK41 hKhc hK51 hclog_B hlog_B
  have ⟨hprefSp_le, hprefCost_le, hsmSp_le, hsmCost_le⟩ :=
    poly_small_pref_bounds hB2 hD8 hR_B ha2_B hn_B hKc hKtb hTsb_n hlean_n
  have h20 : B ^ (D + 20) ≤ B ^ (D + kLog + 25) := Nat.pow_le_pow_right hBpos (by wr_omega)
  have hβ' : β ≤ B ^ (D + kLog + 25) :=
    hβ_B.trans (Nat.le_self_pow (by wr_omega) B)
  have h200 : 200 ≤ B ^ (D + kLog + 25) :=
    (const_le_pow (a := 8) hB2 (by decide)).trans (Nat.pow_le_pow_right hBpos (by wr_omega))
  refine le_trans ?_ ((mul_pow_le_pow (a := 3) (e := D + kLog + 25) hB2 (by decide : 8 ≤ 2 ^ 3)).trans
    (Nat.pow_le_pow_right hBpos (by dsimp [d, splitContractDegree, D, kLog, Ksum]; wr_omega)))
  have h1 : splitPrefSpaceMax P target n ≤ B ^ (D + 20) := hprefSp_le
  have h2 : splitPrefCostMax P target n ≤ B ^ (D + kLog + 25) := hprefCost_le
  have h3 : splitSmallSpaceMax P target n ≤ B ^ (D + 20) := hsmSp_le
  have h4 : splitSmallCostMax P target n ≤ B ^ (D + kLog + 25) := hsmCost_le
  have h5 : splitLargeSpaceMax P target n ≤ B ^ (D + 20) := hlgSp_le
  have h6 : splitLargeCostMax P target n ≤ B ^ (D + kLog + 25) := hlgCost_le
  unfold splitMainBudget
  clear * - h1 h2 h3 h4 h5 h6 h20 hβ' h200
  dsimp only [β, s, q] at hβ'
  wr_omega

end MinorDecomp
