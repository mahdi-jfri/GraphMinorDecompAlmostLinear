module

public import MinorDecomp.Dyn.WramBKChecks
public import MinorDecomp.Dyn.WramDynOpsUnifCl1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Uniform-Constant Verification of Typical Sequences and BK Core/Checks (`WramDynOpsUnifBk1`)

Lifts `typSeqMod`, `bkCoreMod`, and `bkChecksMod` to uniform-constant `Meets` statements
(constants quantified before word size, program, and placement), using the underlying `*_meets`
theorems directly.
-/

public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Standard Array Helpers -/

/-- Uniform-constant verification of `"equal"` in `arrayMod`. -/
theorem equal_meets_unif {w : ℕ} {p : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed p idx) :
    Meets w p (idx "equal") ((equalSpec w).withCost fun x _ => 21 * (x.1.length + 1)) :=
  (equal_meets (ha "equal" (fun _ => equal) (by first | mem_step | simp [arrayMod]))).withCost_mono
    fun x _ => by wr_omega

/-- Uniform-constant verification of `"reverse"` in `arrayMod`. -/
theorem reverse_meets_unif {w : ℕ} {p : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed p idx) :
    Meets w p (idx "reverse") ((reverseSpec w).withCost fun xs _ => 21 * (xs.length + 1)) :=
  (reverse_meets (ha "reverse" (fun _ => reverse) (by first | mem_step | simp [arrayMod]))).withCost_mono
    fun xs _ => by wr_omega

/-- Uniform-constant verification of `"copySlice"` in `arrayMod`. -/
theorem copySlice_meets_unif {w : ℕ} {p : Program} {idx : String → ℕ}
    (ha : arrayMod.Placed p idx) :
    Meets w p (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 21 * (x.2.2.2.2 + 1)) :=
  (copySlice_meets (ha "copySlice" (fun _ => copySlice) (by first | mem_step | simp [arrayMod]))).withCost_mono
    fun x _ => by wr_omega

/-! ## Section 2: `typSeqMod` -/

private theorem typLeft_unif (K1 K2 K3 : ℕ) :
    ∃ K, ∀ {w : ℕ} {p : Program} {f fMin fMax rev : ℕ},
      p.procs[f]? = some (typLeft fMin fMax rev) →
      Meets w p fMin ((firstMinSpec w).withCost fun x _ => K1 * (x.2 + 1)) →
      Meets w p fMax ((firstMaxSpec w).withCost fun x _ => K2 * (x.2 + 1)) →
      Meets w p rev ((reverseSpec w).withCost fun xs _ => K3 * (xs.length + 1)) →
      Meets w p f ((typLeftSpec w).withCost fun x _ => K * ((x.2.1 + 1) * (x.2.1 + 1))) := by
  let Ks := max K1 K2
  refine ⟨Ks + 2 * K3 + 95, fun hp hK1 hK2 hK3 => ?_⟩
  have h1 := hK1.withCost_mono fun x _ => Nat.mul_le_mul_right _ (le_max_left K1 K2)
  have h2 := hK2.withCost_mono fun x _ => Nat.mul_le_mul_right _ (le_max_right K1 K2)
  have hm := typLeft_meets (Tscan := fun n => Ks * (n + 1)) (Trev := fun n => K3 * (n + 1))
    hp h1 h2 hK3
    (fun _ _ hmn => Nat.mul_le_mul_left _ (by wr_omega))
    (fun _ _ hmn => Nat.mul_le_mul_left _ (by wr_omega))
  refine hm.withCost_mono fun ⟨_, len, _, _, _⟩ _ => ?_
  dsimp only
  have hsq1 : len + 1 ≤ (len + 1) * (len + 1) := Nat.le_mul_self _
  have hsq2 : len + 2 ≤ 2 * ((len + 1) * (len + 1)) := Nat.le.intro (k := 2 * len ^ 2 + 3 * len) (by ring)
  have hsq3 : len * (len + 1) ≤ (len + 1) * (len + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h1 : 1 ≤ (len + 1) * (len + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  calc len * (Ks * (len + 1) + 50) + K3 * (len + 1 + 1) + 45
      = Ks * (len * (len + 1)) + 50 * len + K3 * (len + 2) + 45 := by ring
    _ ≤ Ks * ((len + 1) * (len + 1)) + 50 * ((len + 1) * (len + 1)) +
        K3 * (2 * ((len + 1) * (len + 1))) + 45 * ((len + 1) * (len + 1)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left Ks hsq3)
        (Nat.mul_le_mul_left 50 (le_trans (Nat.le_succ _) hsq1)))
        (Nat.mul_le_mul_left K3 hsq2))
        (Nat.le_mul_of_pos_right 45 h1)
    _ = (Ks + 2 * K3 + 95) * ((len + 1) * (len + 1)) := by ring

private theorem typRight_unif (K1 K2 K3 : ℕ) :
    ∃ K, ∀ {w : ℕ} {p : Program} {f copySliceP revP typLeftP : ℕ},
      p.procs[f]? = some (typRight copySliceP revP typLeftP) →
      Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => K1 * (x.2.2.2.2 + 1)) →
      Meets w p revP ((reverseSpec w).withCost fun xs _ => K2 * (xs.length + 1)) →
      Meets w p typLeftP ((typLeftSpec w).withCost fun x _ => K3 * ((x.2.1 + 1) * (x.2.1 + 1))) →
      Meets w p f ((typRightSpec w).withCost fun x _ => K * ((x.2.2.1 + 1) * (x.2.2.1 + 1))) := by
  refine ⟨K1 + 4 * K2 + K3 + 40, fun hp hK1 hK2 hK3 => ?_⟩
  have hm := typRight_meets (Tcs := fun n => K1 * (n + 1)) (Trev := fun n => K2 * (n + 1))
    (Ttl := fun n => K3 * ((n + 1) * (n + 1))) hp hK1 hK2 hK3
    (fun _ _ hmn => Nat.mul_le_mul_left _ (by wr_omega))
  refine hm.withCost_mono fun ⟨_, _, len, _, _, _, _⟩ _ => ?_
  dsimp only
  have hsq1 : len + 1 ≤ (len + 1) * (len + 1) := Nat.le_mul_self _
  have hsq2 : len + 2 ≤ 2 * ((len + 1) * (len + 1)) := Nat.le.intro (k := 2 * len ^ 2 + 3 * len) (by ring)
  have h1 : 1 ≤ (len + 1) * (len + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  calc K1 * (len + 1) + K2 * (len + 1) + K3 * ((len + 1) * (len + 1)) + K2 * (len + 1 + 1) + 40
      = K1 * (len + 1) + K2 * (len + 1) + K2 * (len + 2) + K3 * ((len + 1) * (len + 1)) + 40 := by
        ring
    _ ≤ K1 * ((len + 1) * (len + 1)) + K2 * ((len + 1) * (len + 1)) +
        K2 * (2 * ((len + 1) * (len + 1))) + K3 * ((len + 1) * (len + 1)) +
        40 * ((len + 1) * (len + 1)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left K1 hsq1) (Nat.mul_le_mul_left K2 hsq1))
        (Nat.mul_le_mul_left K2 hsq2)) le_rfl) (Nat.le_mul_of_pos_right 40 h1)
    _ ≤ (K1 + 4 * K2 + K3 + 40) * ((len + 1) * (len + 1)) :=
      Nat.le.intro (k := K2 * ((len + 1) * (len + 1))) (by ring)

private theorem typSeq_unif (K1 K2 K3 K4 K5 K6 : ℕ) :
    ∃ K, ∀ {w : ℕ} {p : Program} {f fMin lMin fMax lMax typLeftP typRightP : ℕ},
      p.procs[f]? = some (typSeq fMin lMin fMax lMax typLeftP typRightP) →
      Meets w p fMin ((firstMinSpec w).withCost fun x _ => K1 * (x.2 + 1)) →
      Meets w p lMin ((lastMinSpec w).withCost fun xs _ => K2 * (xs.length + 1)) →
      Meets w p fMax ((firstMaxSpec w).withCost fun x _ => K3 * (x.2 + 1)) →
      Meets w p lMax ((lastMaxSpec w).withCost fun xs _ => K4 * (xs.length + 1)) →
      Meets w p typLeftP ((typLeftSpec w).withCost fun x _ => K5 * ((x.2.1 + 1) * (x.2.1 + 1))) →
      Meets w p typRightP ((typRightSpec w).withCost fun x _ => K6 * ((x.2.2.1 + 1) * (x.2.2.1 + 1))) →
      Meets w p f ((typSeqSpec w).withCost fun x _ => K * ((x.1.length + 1) * (x.1.length + 1))) := by
  let Ks := max (max K1 K2) (max K3 K4)
  refine ⟨4 * Ks + K5 + K6 + 120,
    fun {w p f fMin lMin fMax lMax typLeftP typRightP} hp hK1 hK2 hK3 hK4 hK5 hK6 => ?_⟩
  have h1 : Meets w p fMin ((firstMinSpec w).withCost fun x _ => Ks * (x.2 + 1)) :=
    hK1.withCost_mono fun x _ => Nat.mul_le_mul_right _ (le_trans (le_max_left K1 K2) (le_max_left _ _))
  have h2 : Meets w p lMin ((lastMinSpec w).withCost fun xs _ => Ks * (xs.length + 1)) :=
    hK2.withCost_mono fun xs _ => Nat.mul_le_mul_right _ (le_trans (le_max_right K1 K2) (le_max_left _ _))
  have h3 : Meets w p fMax ((firstMaxSpec w).withCost fun x _ => Ks * (x.2 + 1)) :=
    hK3.withCost_mono fun x _ => Nat.mul_le_mul_right _ (le_trans (le_max_left K3 K4) (le_max_right _ _))
  have h4 : Meets w p lMax ((lastMaxSpec w).withCost fun xs _ => Ks * (xs.length + 1)) :=
    hK4.withCost_mono fun xs _ => Nat.mul_le_mul_right _ (le_trans (le_max_right K3 K4) (le_max_right _ _))
  have hm := typSeq_meets (Tscan := fun n => Ks * (n + 1))
    (Ttl := fun n => K5 * ((n + 1) * (n + 1))) (Ttr := fun n => K6 * ((n + 1) * (n + 1)))
    hp h1 h2 h3 h4 hK5 hK6
    (fun _ _ hmn => Nat.mul_le_mul_left _ (Nat.mul_le_mul (by wr_omega) (by wr_omega)))
    (fun _ _ hmn => Nat.mul_le_mul_left _ (Nat.mul_le_mul (by wr_omega) (by wr_omega)))
  refine hm.withCost_mono fun ⟨xs, _, _⟩ _ => ?_
  dsimp only
  have hsq1 : xs.length + 1 ≤ (xs.length + 1) * (xs.length + 1) := Nat.le_mul_self _
  have h1' : 1 ≤ (xs.length + 1) * (xs.length + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  calc 4 * (Ks * (xs.length + 1)) + K5 * ((xs.length + 1) * (xs.length + 1)) +
        K6 * ((xs.length + 1) * (xs.length + 1)) + 120
      ≤ 4 * (Ks * ((xs.length + 1) * (xs.length + 1))) + K5 * ((xs.length + 1) * (xs.length + 1)) +
        K6 * ((xs.length + 1) * (xs.length + 1)) + 120 * ((xs.length + 1) * (xs.length + 1)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left Ks hsq1)) le_rfl) le_rfl)
        (Nat.le_mul_of_pos_right 120 h1')
    _ = (4 * Ks + K5 + K6 + 120) * ((xs.length + 1) * (xs.length + 1)) := by ring

private theorem inTypSums_unif (K1 K2 K3 K4 K5 : ℕ) :
    ∃ K, ∀ {w : ℕ} {p : Program} {f fillP odoNextP simP typSeqP eqP : ℕ},
      p.procs[f]? = some (inTypSums fillP odoNextP simP typSeqP eqP) →
      Meets w p fillP ((fillSpec w).withCost fun x _ => K1 * (x.1.length + 1)) →
      Meets w p odoNextP ((odoNextSpec w).withCost fun x _ => K2 * (x.1.length + 1)) →
      Meets w p simP ((simSumPathSpec w).withCost fun x _ => K3 * (x.2.2.1.length + 1)) →
      Meets w p typSeqP ((typSeqSpec w).withCost fun x _ => K4 * ((x.1.length + 1) * (x.1.length + 1))) →
      Meets w p eqP ((equalSpec w).withCost fun x _ => K5 * (x.1.length + 1)) →
      Meets w p f ((inTypSumsSpec w).withCost fun x _ =>
        K * (3 ^ (x.1.length + x.2.1.length - 2) *
          ((x.1.length + x.2.1.length + 1) * (x.1.length + x.2.1.length + 1)))) := by
  refine ⟨2 * K1 + K2 + K3 + 4 * K4 + 2 * K5 + 130, fun hp hK1 hK2 hK3 hK4 hK5 => ?_⟩
  have hm := inTypSums_meets
    (Tfill := fun n => K1 * (n + 1)) (Todo := fun n => K2 * (n + 1))
    (Tsim := fun n => K3 * (n + 1)) (Ttyp := fun n => K4 * ((n + 1) * (n + 1)))
    (Teq := fun n => K5 * (n + 1)) hp hK1 hK2 hK3 hK4 hK5
    (fun _ _ hmn => Nat.mul_le_mul_left _ (Nat.mul_le_mul (by wr_omega) (by wr_omega)))
    (fun _ _ hmn => Nat.mul_le_mul_left _ (by wr_omega))
  refine hm.withCost_mono fun ⟨s, t, _, _⟩ _ => ?_
  dsimp only
  wr_set n := s.length + t.length - 2
  wr_set S := s.length + t.length + 1
  have hpow : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by wr_omega)
  have h1 : 1 ≤ S * S := Nat.mul_pos (by wr_omega) (by wr_omega)
  have hn1 : n + 1 ≤ S * S := le_trans (by wr_omega) (Nat.le_mul_self S)
  have hn2 : n + 1 + 1 ≤ 2 * (S * S) := by
    calc n + 1 + 1 ≤ S + S := by wr_omega
      _ = 2 * S := by ring
      _ ≤ 2 * (S * S) := Nat.mul_le_mul_left 2 (Nat.le_mul_self S)
  have hn2_sq : (n + 1 + 1) * (n + 1 + 1) ≤ 4 * (S * S) := by
    have : n + 1 + 1 ≤ 2 * S := by wr_omega
    calc (n + 1 + 1) * (n + 1 + 1) ≤ (2 * S) * (2 * S) := Nat.mul_le_mul this this
      _ = 4 * (S * S) := by ring
  calc 2 * (K1 * (n + 1)) +
        3 ^ n * (K3 * (n + 1) + K4 * ((n + 1 + 1) * (n + 1 + 1)) + K5 * (n + 1 + 1) + K2 * (n + 1) + 70) + 60
      ≤ 2 * (K1 * (3 ^ n * (S * S))) +
        3 ^ n * (K3 * (S * S) + K4 * (4 * (S * S)) + K5 * (2 * (S * S)) + K2 * (S * S) + 70 * (S * S)) +
        60 * (3 ^ n * (S * S)) := by
          gcongr
          · exact le_trans hn1 (Nat.le_mul_of_pos_left _ (by wr_omega))
          · exact Nat.le_mul_of_pos_right _ (by wr_omega)
          · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by wr_omega) (by wr_omega))
    _ = (2 * K1 + K2 + K3 + 4 * K4 + 2 * K5 + 130) * (3 ^ n * (S * S)) := by ring

/-- Uniform-constant verification of `typSeqMod`. -/
theorem typSeqMod_meets_unif :
    ∃ Kodo Kext Kts Kin : ℕ, ∀ {w : ℕ} {p : Program} {idx : String → ℕ},
      arrayMod.Placed p idx → typSeqMod.Placed p idx →
      Meets w p (idx "odoNext") ((odoNextSpec w).withCost fun x _ => Kodo * (x.1.length + 1)) ∧
      Meets w p (idx "extLe") ((extLeSpec w).withCost fun x _ =>
        Kext * (x.1.length * x.2.length + x.1.length + 1)) ∧
      Meets w p (idx "typSeq") ((typSeqSpec w).withCost fun x _ =>
        Kts * ((x.1.length + 1) * (x.1.length + 1))) ∧
      Meets w p (idx "inTypSums") ((inTypSumsSpec w).withCost fun x _ =>
        Kin * (3 ^ (x.1.length + x.2.1.length - 2) *
          ((x.1.length + x.2.1.length + 1) * (x.1.length + x.2.1.length + 1)))) := by
  obtain ⟨Ktl, hKtl⟩ := typLeft_unif 25 25 21
  obtain ⟨Ktr, hKtr⟩ := typRight_unif 21 21 Ktl
  obtain ⟨Kts, hKts⟩ := typSeq_unif 25 25 25 25 Ktl Ktr
  obtain ⟨Kin, hKin⟩ := inTypSums_unif kUnifFill kUnifOdo 95 Kts 21
  refine ⟨kUnifOdo, 95 + 60, Kts, Kin, fun {w p idx} ha hp => ?_⟩
  have hodo := odoNext_meets_unif (ws := w) hp
  have hextRow : Meets w p (idx "extLeRow")
      ((extLeRowSpec w).withCost fun x _ => 95 * (x.2.1.length + 1)) :=
    (extLeRow_meets (hp "extLeRow" (fun _ => extLeRow) (by first | mem_step | simp [typSeqMod]))).withCost_mono
      fun x _ => by wr_omega
  have hext : Meets w p (idx "extLe")
      ((extLeSpec w).withCost fun x _ => (95 + 60) * (x.1.length * x.2.length + x.1.length + 1)) :=
    (extLe_meets (Trow := fun n => 95 * (n + 1))
      (hp "extLe" (fun i => extLe (i "extLeRow")) (by first | mem_step | simp [typSeqMod])) hextRow).withCost_mono
      fun x _ => by ring_nf; wr_omega
  have hfMin : Meets w p (idx "firstMin") ((firstMinSpec w).withCost fun x _ => 25 * (x.2 + 1)) :=
    (firstMin_meets (hp "firstMin" (fun _ => firstMin) (by first | mem_step | simp [typSeqMod]))).withCost_mono
      fun x _ => by wr_omega
  have hlMin : Meets w p (idx "lastMin") ((lastMinSpec w).withCost fun xs _ => 25 * (xs.length + 1)) :=
    (lastMin_meets (hp "lastMin" (fun _ => lastMin) (by first | mem_step | simp [typSeqMod]))).withCost_mono
      fun xs _ => by wr_omega
  have hfMax : Meets w p (idx "firstMax") ((firstMaxSpec w).withCost fun x _ => 25 * (x.2 + 1)) :=
    (firstMax_meets (hp "firstMax" (fun _ => firstMax) (by first | mem_step | simp [typSeqMod]))).withCost_mono
      fun x _ => by wr_omega
  have hlMax : Meets w p (idx "lastMax") ((lastMaxSpec w).withCost fun xs _ => 25 * (xs.length + 1)) :=
    (lastMax_meets (hp "lastMax" (fun _ => lastMax) (by first | mem_step | simp [typSeqMod]))).withCost_mono
      fun xs _ => by wr_omega
  have hrev := reverse_meets_unif (w := w) ha
  have hcs := copySlice_meets_unif (w := w) ha
  have htl := hKtl (hp "typLeft" (fun i => typLeft (i "firstMin") (i "firstMax") (i "reverse"))
    (by first | mem_step | simp [typSeqMod])) hfMin hfMax hrev
  have htr := hKtr (hp "typRight" (fun i => typRight (i "copySlice") (i "reverse") (i "typLeft"))
    (by first | mem_step | simp [typSeqMod])) hcs hrev htl
  have hts := hKts (hp "typSeq" (fun i => typSeq (i "firstMin") (i "lastMin") (i "firstMax")
    (i "lastMax") (i "typLeft") (i "typRight")) (by first | mem_step | simp [typSeqMod])) hfMin hlMin hfMax hlMax htl htr
  have hsim : Meets w p (idx "simSumPath")
      ((simSumPathSpec w).withCost fun x _ => 95 * (x.2.2.1.length + 1)) :=
    (simSumPath_meets (hp "simSumPath" (fun _ => simSumPath) (by first | mem_step | simp [typSeqMod]))).withCost_mono
      fun x _ => by wr_omega
  have hin := hKin (hp "inTypSums" (fun i => inTypSums (i "fill") (i "odoNext") (i "simSumPath")
    (i "typSeq") (i "equal")) (by first | mem_step | simp [typSeqMod]))
    (fill_meets_unif (ws := w) ha) hodo hsim hts (equal_meets_unif (w := w) ha)
  exact ⟨hodo, hext, hts, hin⟩

/-! ## Section 3: `bkCoreMod` -/

/-- Uniform-constant verification of `bkCoreMod`. -/
theorem bkCoreMod_meets_unif :
    ∃ Kseq Kedges Kst Kanc : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx → bkCoreMod.Placed prog idx →
      Meets ws prog (idx "sliceEqual") ((sliceEqualSpec ws).withCost fun x _ =>
        Kseq * (x.2.2.2.2 + 1)) ∧
      Meets ws prog (idx "bkEdgesCov") ((bkEdgesCovSpec ws).withCost fun (buf, _, _, b, _) _ =>
        Kedges * (b * b * (buf.getD 0 0 + 1) + b + 1)) ∧
      Meets ws prog (idx "bkSameTrunk") ((bkSameTrunkSpec ws).withCost fun (buf1, _, _, W) _ =>
        Kst * (buf1.getD 0 0 * (W + 1) + 1)) ∧
      Meets ws prog (idx "bkAncMat") ((bkAncMatSpec ws).withCost fun (buf, _, _) _ =>
        Kanc * (buf.getD 0 0 * buf.getD 0 0 + 1)) := by
  refine ⟨30, 48 + 40 + 32, 3 * 30 + 40, kUnifFill + 2 * 48 + 2 * 48 + 130,
    fun {ws prog idx} ha hp => ?_⟩
  have hseq : Meets ws prog (idx "sliceEqual")
      ((sliceEqualSpec ws).withCost fun x _ => 30 * (x.2.2.2.2 + 1)) :=
    (sliceEqual_meets (hp "sliceEqual" (fun _ => sliceEqual) (by first | mem_step | simp [bkCoreMod]))).withCost_mono
      fun x _ => by wr_omega
  have hcov : Meets ws prog (idx "bkCoversEdge")
      ((bkCoversEdgeSpec ws).withCost fun (buf, _, _, _, _) _ => 48 * (buf.getD 0 0 + 1)) :=
    (bkCoversEdge_meets (hp "bkCoversEdge" (fun _ => bkCoversEdge) (by first | mem_step | simp [bkCoreMod]))).withCost_mono
      fun (buf, _, _, _, _) _ => by dsimp only; wr_omega
  have hrow : Meets ws prog (idx "bkEdgesCovRow")
      ((bkEdgesCovRowSpec ws).withCost fun (buf, _, _, b, _, _) _ =>
        (48 + 40) * (b * (buf.getD 0 0 + 1) + 1)) :=
    (bkEdgesCovRow_meets (Tcov := fun m => 48 * (m + 1))
      (hp "bkEdgesCovRow" (fun i => bkEdgesCovRow (i "bkCoversEdge")) (by first | mem_step | simp [bkCoreMod]))
      hcov).withCost_mono fun (buf, _, _, b, _, _) _ => by dsimp only; ring_nf; wr_omega
  have hedges : Meets ws prog (idx "bkEdgesCov")
      ((bkEdgesCovSpec ws).withCost fun (buf, _, _, b, _) _ =>
        (48 + 40 + 32) * (b * b * (buf.getD 0 0 + 1) + b + 1)) :=
    (bkEdgesCov_meets (Trow := fun b m => (48 + 40) * (b * (m + 1) + 1))
      (hp "bkEdgesCov" (fun i => bkEdgesCov (i "bkEdgesCovRow")) (by first | mem_step | simp [bkCoreMod]))
      hrow).withCost_mono fun (buf, _, _, b, _) _ => by dsimp only; ring_nf; wr_omega
  have hst : Meets ws prog (idx "bkSameTrunk")
      ((bkSameTrunkSpec ws).withCost fun (buf1, _, _, W) _ =>
        (3 * 30 + 40) * (buf1.getD 0 0 * (W + 1) + 1)) :=
    (bkSameTrunk_meets (Tseq := fun n => 30 * (n + 1))
      (hp "bkSameTrunk" (fun i => bkSameTrunk (i "sliceEqual")) (by first | mem_step | simp [bkCoreMod]))
      hseq).withCost_mono fun (buf1, _, _, W) _ => by
      dsimp only; ring_nf; wr_omega
  have hpb : Meets ws prog (idx "bkCheckParBounds")
      ((bkCheckParBoundsSpec ws).withCost fun (_, _, m) _ => 48 * (m + 1)) :=
    (bkCheckParBounds_meets (hp "bkCheckParBounds" (fun _ => bkCheckParBounds)
      (by first | mem_step | simp [bkCoreMod]))).withCost_mono fun (_, _, m) _ => by dsimp only; wr_omega
  have hwalk : Meets ws prog (idx "bkAncWalk")
      ((bkAncWalkSpec ws).withCost fun (_, _, m, _, _) _ => 48 * (m + 1)) :=
    (bkAncWalk_meets (hp "bkAncWalk" (fun _ => bkAncWalk) (by first | mem_step | simp [bkCoreMod]))).withCost_mono
      fun (_, _, m, _, _) _ => by dsimp only; wr_omega
  have hanc : Meets ws prog (idx "bkAncMat")
      ((bkAncMatSpec ws).withCost fun (buf, _, _) _ =>
        (kUnifFill + 2 * 48 + 2 * 48 + 130) * (buf.getD 0 0 * buf.getD 0 0 + 1)) :=
    (bkAncMat_meets (Tfill := fun n => kUnifFill * (n + 1)) (Tpar := fun m => 48 * (m + 1))
      (Twalk := fun m => 48 * (m + 1))
      (hp "bkAncMat" (fun i => bkAncMat (i "fill") (i "bkCheckParBounds") (i "bkAncWalk"))
        (by first | mem_step | simp [bkCoreMod]))
      (fill_meets_unif (ws := ws) ha) hpb hwalk).withCost_mono fun (buf, _, _) _ => by
      dsimp only
      wr_set m := buf.getD 0 0
      have hm_sq : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_self m
      ring_nf; wr_omega
  exact ⟨hseq, hedges, hst, hanc⟩

/-! ## Section 4: `bkChecksMod` -/

private theorem bkCheckPermNode_unif (K0 K1 K2 K3 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f parP seqP copySliceP extLeP : ℕ},
      prog.procs[f]? = some (bkCheckPermNode parP seqP copySliceP extLeP) →
      Meets ws prog parP ((bkCheckParNodeSpec ws).withCost fun _ _ => K0 * 1) →
      Meets ws prog seqP ((sliceEqualSpec ws).withCost fun x _ => K1 * (x.2.2.2.2 + 1)) →
      Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => K2 * (x.2.2.2.2 + 1)) →
      Meets ws prog extLeP ((extLeSpec ws).withCost fun x _ =>
        K3 * (x.1.length * x.2.length + x.1.length + 1)) →
      Meets ws prog f ((bkCheckPermNodeSpec ws).withCost fun (_, _, tw, W, _, _, _) _ =>
        K * (W + (tw + 1) * (tw + 1) + 1)) := by
  refine ⟨K0 + 8 * K1 + 12 * K2 + 24 * K3 + 120, fun hp hK0 hK1 hK2 hK3 => ?_⟩
  have hm := bkCheckPermNode_meets
    (Tpar := K0 * 1) (Tseq := fun n => K1 * (n + 1)) (Tcopy := fun n => K2 * (n + 1))
    (Text := fun a b => K3 * (a * b + a + 1)) hp hK0 hK1 hK2 hK3
    (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
    (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
    (fun _ _ _ _ h1 h2 => Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul h1 h2) h1) 1))
  refine hm.withCost_mono fun (_, _, tw, W, _, _, _) _ => ?_
  dsimp only
  wr_set S := W + (tw + 1) * (tw + 1) + 1
  have h0 : K0 * 1 ≤ K0 * S := Nat.mul_le_mul_left K0 (by wr_omega)
  have h1a : K1 * (W + 1 + 1) ≤ 2 * K1 * S := by
    calc K1 * (W + 1 + 1) ≤ K1 * (2 * S) := Nat.mul_le_mul_left K1 (by wr_omega)
      _ = 2 * K1 * S := by ring
  have h2t_6 : 2 * tw + 3 + 1 ≤ 6 * S :=
    Nat.le.intro (k := 6 * W + 6 * tw ^ 2 + 10 * tw + 8) (by dsimp only [S]; ring)
  have h1b : K1 * (2 * tw + 3 + 1) ≤ 6 * K1 * S := by
    calc K1 * (2 * tw + 3 + 1) ≤ K1 * (6 * S) := Nat.mul_le_mul_left K1 h2t_6
      _ = 6 * K1 * S := by ring
  have h2 : 2 * (K2 * (2 * tw + 3 + 1)) ≤ 12 * K2 * S := by
    calc 2 * (K2 * (2 * tw + 3 + 1)) ≤ 2 * (K2 * (6 * S)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K2 h2t_6)
      _ = 12 * K2 * S := by ring
  have h3 : K3 * ((2 * tw + 3) * (2 * tw + 3) + (2 * tw + 3) + 1) ≤ 24 * K3 * S := by
    calc K3 * ((2 * tw + 3) * (2 * tw + 3) + (2 * tw + 3) + 1) ≤ K3 * (24 * S) :=
          Nat.mul_le_mul_left K3
            (Nat.le.intro (k := 24 * W + 20 * tw ^ 2 + 34 * tw + 35) (by dsimp only [S]; ring))
      _ = 24 * K3 * S := by ring
  have h4 : 120 ≤ 120 * S := by wr_omega
  have hsum : (K0 + 8 * K1 + 12 * K2 + 24 * K3 + 120) * S =
      K0 * S + 2 * K1 * S + 6 * K1 * S + 12 * K2 * S + 24 * K3 * S + 120 * S := by ring
  wr_omega

private theorem bkCheckPerm_unif (K1 K2 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f bijP nodeP : ℕ},
      prog.procs[f]? = some (bkCheckPerm bijP nodeP) →
      Meets ws prog bijP ((bkCheckBijSpec ws).withCost fun x _ => K1 * (x.length + 1)) →
      Meets ws prog nodeP ((bkCheckPermNodeSpec ws).withCost fun (_, _, tw, W, _, _, _) _ =>
        K2 * (W + (tw + 1) * (tw + 1) + 1)) →
      Meets ws prog f ((bkCheckPermSpec ws).withCost fun (buf1, _, tw, W, _, _) _ =>
        K * (buf1.getD 0 0 * (W + (tw + 1) * (tw + 1) + 1) + 1)) := by
  refine ⟨K1 + K2 + 90, fun hp hK1 hK2 => ?_⟩
  refine (bkCheckPerm_meets (Tbij := fun m => K1 * (m + 1))
    (Tnode := fun tw W => K2 * (W + (tw + 1) * (tw + 1) + 1)) hp hK1 hK2).withCost_mono
    fun (buf1, _, tw, W, _, _) _ => ?_
  dsimp only
  wr_set m := buf1.getD 0 0
  wr_set S := W + (tw + 1) * (tw + 1) + 1
  have h1 : K1 * (m + 1) ≤ K1 * (m * S + 1) := by
    apply Nat.mul_le_mul_left; have := Nat.le_mul_of_pos_right m (show 0 < S by wr_omega); wr_omega
  have h2 : m * (K2 * S + 36) = K2 * (m * S) + 36 * m := by ring
  have h3 : 36 * m + 45 ≤ 90 * (m * S + 1) := by
    have := Nat.le_mul_of_pos_right m (show 0 < S by wr_omega); wr_omega
  have h4 : (K1 + K2 + 90) * (m * S + 1) = K1 * (m * S + 1) + K2 * (m * S) + K2 + 90 * (m * S + 1) := by
    ring
  wr_omega

private theorem bkCharRel_unif (K1 K2 K3 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f fillP odoP checkPermP : ℕ},
      prog.procs[f]? = some (bkCharRel fillP odoP checkPermP) →
      Meets ws prog fillP ((fillSpec ws).withCost fun x _ => K1 * (x.1.length + 1)) →
      Meets ws prog odoP ((odoNextSpec ws).withCost fun x _ => K2 * (x.1.length + 1)) →
      Meets ws prog checkPermP ((bkCheckPermSpec ws).withCost fun (buf1, _, tw, W, _, _) _ =>
        K3 * (buf1.getD 0 0 * (W + (tw + 1) * (tw + 1) + 1) + 1)) →
      Meets ws prog f ((bkCharRelSpec ws).withCost fun (buf1, _, tw, W, _) _ =>
        let m := buf1.getD 0 0
        K * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1)) := by
  refine ⟨2 * K1 + K2 + K3 + 110, fun hp hK1 hK2 hK3 => ?_⟩
  refine (bkCharRel_meets (Tfill := fun m => K1 * (m + 1)) (Todo := fun m => K2 * (m + 1))
    (Tchk := fun m tw W => K3 * (m * (W + (tw + 1) * (tw + 1) + 1) + 1))
    hp hK1 hK2 hK3).withCost_mono fun (buf1, _, tw, W, _) _ => ?_
  dsimp only
  wr_set m := buf1.getD 0 0
  wr_set S := W + (tw + 1) * (tw + 1) + 1
  have h1 : m + 1 ≤ m * S + 1 := by
    have := Nat.le_mul_of_pos_right m (show 0 < S by wr_omega); wr_omega
  have hle2 : m ^ m * (K3 * (m * S + 1) + K2 * (m + 1) + 50) ≤
      m ^ m * ((K2 + K3 + 50) * (m * S + 1)) := by
    apply Nat.mul_le_mul_left
    have hK2 : K2 * (m + 1) ≤ K2 * (m * S + 1) := Nat.mul_le_mul_left K2 h1
    have h50 : 50 ≤ 50 * (m * S + 1) := Nat.le_mul_of_pos_right 50 (by wr_omega)
    have hsum : (K2 + K3 + 50) * (m * S + 1) = K2 * (m * S + 1) + K3 * (m * S + 1) + 50 * (m * S + 1) := by
      ring
    wr_omega
  wr_set P := m ^ m * (m * S + 1)
  have hle3 : m ^ m * ((K2 + K3 + 50) * (m * S + 1)) = (K2 + K3 + 50) * P := by dsimp only [P]; ring
  have hK1 : 2 * (K1 * (m + 1)) ≤ 2 * K1 * (P + m + 1) := by
    calc 2 * (K1 * (m + 1)) = 2 * K1 * (m + 1) := by ring
      _ ≤ 2 * K1 * (P + m + 1) := Nat.mul_le_mul_left (2 * K1) (by wr_omega)
  have h60 : 60 ≤ 60 * (P + m + 1) := Nat.le_mul_of_pos_right 60 (by wr_omega)
  have hP_le : (K2 + K3 + 50) * P ≤ (K2 + K3 + 50) * (P + m + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have htot : (2 * K1 + K2 + K3 + 110) * (P + m + 1) =
      2 * K1 * (P + m + 1) + (K2 + K3 + 50) * (P + m + 1) + 60 * (P + m + 1) := by ring
  wr_omega

private theorem bkCharIso_unif (K : ℕ) {ws : ℕ} {prog : Program} {f relP : ℕ}
    (hp : prog.procs[f]? = some (bkCharIso relP))
    (hK : Meets ws prog relP ((bkCharRelSpec ws).withCost fun (buf1, _, tw, W, _) _ =>
      let m := buf1.getD 0 0
      K * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1))) :
    Meets ws prog f ((bkCharModeSpec ws 0).withCost fun (buf1, _, tw, W) _ =>
      let m := buf1.getD 0 0
      (K + 20) * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1)) := by
  sep_enter ⟨buf1, buf2, tw, W⟩
  sep_words
  sep_step from (buf1, buf2, tw, W, 0)
  sep_run

private theorem bkCharLe_unif (K : ℕ) {ws : ℕ} {prog : Program} {f relP : ℕ}
    (hp : prog.procs[f]? = some (bkCharLe relP))
    (hK : Meets ws prog relP ((bkCharRelSpec ws).withCost fun (buf1, _, tw, W, _) _ =>
      let m := buf1.getD 0 0
      K * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1))) :
    Meets ws prog f ((bkCharModeSpec ws 1).withCost fun (buf1, _, tw, W) _ =>
      let m := buf1.getD 0 0
      (K + 20) * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1)) := by
  sep_enter ⟨buf1, buf2, tw, W⟩
  sep_words
  sep_step from (buf1, buf2, tw, W, 1)
  sep_run

private theorem bkJoinNode_unif (K1 K2 K3 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f acP copySliceP inTypP : ℕ},
      prog.procs[f]? = some (bkJoinNode acP copySliceP inTypP) →
      Meets ws prog acP ((bkAlphaCardSpec ws).withCost fun x _ => K1 * (x.2.2.1 + 1)) →
      Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => K2 * (x.2.2.2.2 + 1)) →
      Meets ws prog inTypP ((inTypSumsSpec ws).withCost fun x _ =>
        K3 * (3 ^ (x.1.length + x.2.1.length - 2) *
          ((x.1.length + x.2.1.length + 1) * (x.1.length + x.2.1.length + 1)))) →
      Meets ws prog f ((bkJoinNodeSpec ws).withCost fun (_, _, _, tw, W, _) _ =>
        K * (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1)) := by
  refine ⟨K1 + 6 * K2 + K3 + 140, fun hp hK1 hK2 hK3 => ?_⟩
  have hm := bkJoinNode_meets
    (Tac := fun W => K1 * (W + 1)) (Tcopy := fun n => K2 * (n + 1))
    (Tin := fun a b => K3 * (3 ^ (a + b - 2) * ((a + b + 1) * (a + b + 1)))) hp hK1 hK2 hK3
    (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
    (fun a1 a2 b1 b2 h1 h2 => Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)) (Nat.mul_le_mul (by wr_omega) (by wr_omega))))
  refine hm.withCost_mono fun (_, _, _, tw, W, _) _ => ?_
  dsimp only
  have h1 : 1 ≤ 3 ^ (4 * tw + 4) := Nat.one_le_pow _ _ (by wr_omega)
  have h2 : 2 * tw + 4 ≤ (4 * tw + 7) * (4 * tw + 7) :=
    Nat.le.intro (k := 16 * tw ^ 2 + 54 * tw + 45) (by ring)
  have h3 : 2 * tw + 4 ≤ 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) :=
    le_trans h2 (Nat.le_mul_of_pos_left _ h1)
  have h4 : 2 * tw + 3 + (2 * tw + 3) - 2 = 4 * tw + 4 := by wr_omega
  have h5 : 2 * tw + 3 + (2 * tw + 3) + 1 = 4 * tw + 7 := by wr_omega
  rw [h4, h5]
  wr_set T := W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1
  have ha : K1 * (W + 1) ≤ K1 * T := Nat.mul_le_mul_left K1 (by wr_omega)
  have hb : 3 * (K2 * (2 * tw + 3 + 1)) ≤ 6 * K2 * T := by
    calc 3 * (K2 * (2 * tw + 3 + 1)) = 3 * K2 * (2 * tw + 4) := by ring
      _ ≤ 6 * K2 * T := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have hc : K3 * (3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7))) ≤ K3 * T :=
    Nat.mul_le_mul_left K3 (by wr_omega)
  have hd : 140 ≤ 140 * T := Nat.le_mul_of_pos_right 140 (by wr_omega)
  have hsum : (K1 + 6 * K2 + K3 + 140) * T = K1 * T + 6 * K2 * T + K3 * T + 140 * T := by ring
  wr_omega

private theorem bkJoinSame_unif (K1 K2 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f sameTrunkP joinNodeP : ℕ},
      prog.procs[f]? = some (bkJoinSame sameTrunkP joinNodeP) →
      Meets ws prog sameTrunkP ((bkSameTrunkSpec ws).withCost fun (buf1, _, _, W) _ =>
        K1 * (buf1.getD 0 0 * (W + 1) + 1)) →
      Meets ws prog joinNodeP ((bkJoinNodeSpec ws).withCost fun (_, _, _, tw, W, _) _ =>
        K2 * (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1)) →
      Meets ws prog f ((bkJoinSameSpec ws).withCost fun (bufY, bufZ, bufB, tw, W) _ =>
        K * ((bufY.getD 0 0 + bufZ.getD 0 0 + bufB.getD 0 0) *
          (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) + 1)) := by
  refine ⟨2 * K1 + K2 + 95, fun hp hK1 hK2 => ?_⟩
  refine (bkJoinSame_meets (Tst := fun m W => K1 * (m * (W + 1) + 1))
    (Tjn := fun tw W => K2 * (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1))
    hp hK1 hK2).withCost_mono fun (bufY, bufZ, bufB, tw, W) _ => ?_
  dsimp only
  wr_set S := W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1
  have hW1 : W + 1 ≤ S := by wr_omega
  have h1 : bufY.getD 0 0 * (W + 1) + 1 ≤ bufY.getD 0 0 * S + 1 := by
    have := Nat.mul_le_mul_left (bufY.getD 0 0) hW1; wr_omega
  have h2 : bufZ.getD 0 0 * (W + 1) + 1 ≤ bufZ.getD 0 0 * S + 1 := by
    have := Nat.mul_le_mul_left (bufZ.getD 0 0) hW1; wr_omega
  wr_set M := bufY.getD 0 0 + bufZ.getD 0 0 + bufB.getD 0 0
  have ha : K1 * (bufY.getD 0 0 * (W + 1) + 1) + K1 * (bufZ.getD 0 0 * (W + 1) + 1) ≤
      2 * K1 * (M * S + 1) := by
    have : bufY.getD 0 0 * (W + 1) + 1 + (bufZ.getD 0 0 * (W + 1) + 1) ≤ 2 * (M * S + 1) := by
      have : M * S = bufY.getD 0 0 * S + bufZ.getD 0 0 * S + bufB.getD 0 0 * S := by dsimp only [M]; ring
      wr_omega
    calc K1 * (bufY.getD 0 0 * (W + 1) + 1) + K1 * (bufZ.getD 0 0 * (W + 1) + 1)
        = K1 * (bufY.getD 0 0 * (W + 1) + 1 + (bufZ.getD 0 0 * (W + 1) + 1)) := by ring
      _ ≤ K1 * (2 * (M * S + 1)) := Nat.mul_le_mul_left K1 this
      _ = 2 * K1 * (M * S + 1) := by ring
  have hb : bufB.getD 0 0 * (K2 * S + 38) ≤ K2 * (M * S + 1) + 38 * (M * S + 1) := by
    have hMS : bufB.getD 0 0 * S ≤ M * S := Nat.mul_le_mul_right S (by wr_omega)
    have hB : bufB.getD 0 0 ≤ M * S + 1 := by
      have := Nat.le_mul_of_pos_right (bufB.getD 0 0) (show 0 < S by wr_omega); wr_omega
    have hK2 : K2 * (bufB.getD 0 0 * S) ≤ K2 * (M * S + 1) := Nat.mul_le_mul_left K2 (by wr_omega)
    have h38 : 38 * bufB.getD 0 0 ≤ 38 * (M * S + 1) := Nat.mul_le_mul_left 38 hB
    have hrew : bufB.getD 0 0 * (K2 * S + 38) = K2 * (bufB.getD 0 0 * S) + 38 * bufB.getD 0 0 := by ring
    wr_omega
  have hc : 55 ≤ 55 * (M * S + 1) := Nat.le_mul_of_pos_right 55 (by wr_omega)
  have hsum : (2 * K1 + K2 + 95) * (M * S + 1) =
      2 * K1 * (M * S + 1) + K2 * (M * S + 1) + 38 * (M * S + 1) + 57 * (M * S + 1) := by ring
  wr_omega

private theorem bkCheckValidNode_unif (K1 K2 K3 K4 K5 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f alphaP seqP copySliceP typSeqP eqP : ℕ},
      prog.procs[f]? = some (bkCheckValidNode alphaP seqP copySliceP typSeqP eqP) →
      Meets ws prog alphaP ((bkCheckNodeAlphaSpec ws).withCost fun x _ => K1 * (x.2.2.1 + 1)) →
      Meets ws prog seqP ((bkCheckNodeSeqSpec ws).withCost fun x _ => K2 * (x.2.1 + 1)) →
      Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => K3 * (x.2.2.2.2 + 1)) →
      Meets ws prog typSeqP ((typSeqSpec ws).withCost fun x _ =>
        K4 * ((x.1.length + 1) * (x.1.length + 1))) →
      Meets ws prog eqP ((equalSpec ws).withCost fun x _ => K5 * (x.1.length + 1)) →
      Meets ws prog f ((bkCheckValidNodeSpec ws).withCost fun (_, tw, W, _, _) _ =>
        K * (W + (tw + 1) * (tw + 1) + 1)) := by
  refine ⟨K1 + 2 * K2 + 8 * K3 + 24 * K4 + 8 * K5 + 120, fun hp hK1 hK2 hK3 hK4 hK5 => ?_⟩
  have hm := bkCheckValidNode_meets
    (Tal := fun W => K1 * (W + 1)) (Tsq := fun tw => K2 * (tw + 1))
    (Tcopy := fun n => K3 * (n + 1)) (Ttyp := fun n => K4 * ((n + 1) * (n + 1)))
    (Teq := fun n => K5 * (n + 1)) hp hK1 hK2 hK3 hK4 hK5
    (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
    (fun _ _ h => Nat.mul_le_mul_left _ (Nat.mul_le_mul (by wr_omega) (by wr_omega)))
    (fun _ _ h => Nat.mul_le_mul_left _ (by wr_omega))
  refine hm.withCost_mono fun (_, tw, W, _, _) _ => ?_
  dsimp only
  wr_set S := W + (tw + 1) * (tw + 1) + 1
  have h1 : K1 * (W + 1) ≤ K1 * S := Nat.mul_le_mul_left K1 (by wr_omega)
  have h2 : K2 * (tw + 1) ≤ 2 * K2 * S :=
    Nat.mul_le_mul (by wr_omega)
      (Nat.le.intro (k := W + tw ^ 2 + tw + 1) (by dsimp only [S]; ring))
  have h2t_8 : 2 * tw + 3 + 1 ≤ 8 * S :=
    Nat.le.intro (k := 8 * W + 8 * tw ^ 2 + 14 * tw + 12) (by dsimp only [S]; ring)
  have h3 : K3 * (2 * tw + 3 + 1) ≤ 8 * K3 * S := by
    calc K3 * (2 * tw + 3 + 1) ≤ K3 * (8 * S) := Nat.mul_le_mul_left K3 h2t_8
      _ = 8 * K3 * S := by ring
  have h4 : K4 * ((2 * tw + 3 + 1) * (2 * tw + 3 + 1)) ≤ 24 * K4 * S := by
    calc K4 * ((2 * tw + 3 + 1) * (2 * tw + 3 + 1)) ≤ K4 * (24 * S) :=
          Nat.mul_le_mul_left K4
            (Nat.le.intro (k := 24 * W + 20 * tw ^ 2 + 32 * tw + 32) (by dsimp only [S]; ring))
      _ = 24 * K4 * S := by ring
  have h5 : K5 * (2 * tw + 3 + 1) ≤ 8 * K5 * S := by
    calc K5 * (2 * tw + 3 + 1) ≤ K5 * (8 * S) := Nat.mul_le_mul_left K5 h2t_8
      _ = 8 * K5 * S := by ring
  have h6 : 120 ≤ 120 * S := Nat.le_mul_of_pos_right 120 (by wr_omega)
  have hsum : (K1 + 2 * K2 + 8 * K3 + 24 * K4 + 8 * K5 + 120) * S =
      K1 * S + 2 * K2 * S + 8 * K3 * S + 24 * K4 * S + 8 * K5 * S + 120 * S := by ring
  wr_omega

private theorem bkCheckValid_unif (K1 K2 K3 : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f ancMatP validNodeP validBndP : ℕ},
      prog.procs[f]? = some (bkCheckValid ancMatP validNodeP validBndP) →
      Meets ws prog ancMatP ((bkAncMatSpec ws).withCost fun (buf, _, _) _ =>
        K1 * (buf.getD 0 0 * buf.getD 0 0 + 1)) →
      Meets ws prog validNodeP ((bkCheckValidNodeSpec ws).withCost fun (_, tw, W, _, _) _ =>
        K2 * (W + (tw + 1) * (tw + 1) + 1)) →
      Meets ws prog validBndP ((bkCheckValidBndSpec ws).withCost fun (buf, _, _, _) _ =>
        K3 * (buf.getD 0 0 + 1)) →
      Meets ws prog f ((bkCheckValidSpec ws).withCost fun (buf, tw, W, b) _ =>
        let m := buf.getD 0 0
        K * (m * m + m * (W + (tw + 1) * (tw + 1) + 1) + b * (m + 1) + 1)) := by
  refine ⟨K1 + K2 + K3 + 160, fun hp hK1 hK2 hK3 => ?_⟩
  refine (bkCheckValid_meets (Tanc := fun m => K1 * (m * m + 1))
    (Tvn := fun tw W => K2 * (W + (tw + 1) * (tw + 1) + 1))
    (Tvb := fun m => K3 * (m + 1)) hp hK1 hK2 hK3).withCost_mono
    fun (buf, tw, W, b) _ => ?_
  dsimp only
  wr_set m := buf.getD 0 0
  wr_set S := W + (tw + 1) * (tw + 1) + 1
  wr_set T := m * m + m * S + b * (m + 1) + 1
  have h1 : K1 * (m * m + 1) ≤ K1 * T := Nat.mul_le_mul_left K1 (by wr_omega)
  have h2 : m * (K2 * S + 36) ≤ K2 * T + 36 * T := by
    have hmT : m ≤ T := by have := Nat.le_mul_of_pos_right m (show 0 < S by wr_omega); wr_omega
    have hK2 : K2 * (m * S) ≤ K2 * T := Nat.mul_le_mul_left K2 (by wr_omega)
    have h36 : 36 * m ≤ 36 * T := Nat.mul_le_mul_left 36 hmT
    have hrew : m * (K2 * S + 36) = K2 * (m * S) + 36 * m := by ring
    wr_omega
  have h3 : b * (K3 * (m + 1) + 36) ≤ K3 * T + 36 * T := by
    have hb1 : b ≤ T := by have := Nat.le_mul_of_pos_right b (show 0 < m + 1 by wr_omega); wr_omega
    have hK3 : K3 * (b * (m + 1)) ≤ K3 * T := Nat.mul_le_mul_left K3 (by wr_omega)
    have h36 : 36 * b ≤ 36 * T := Nat.mul_le_mul_left 36 hb1
    have hrew : b * (K3 * (m + 1) + 36) = K3 * (b * (m + 1)) + 36 * b := by ring
    wr_omega
  have h4 : 80 ≤ 88 * T := by wr_omega
  have hsum : (K1 + K2 + K3 + 160) * T = K1 * T + K2 * T + K3 * T + 36 * T + 36 * T + 88 * T := by
    ring
  wr_omega

/-- Uniform-constant verification of `bkChecksMod`. -/
theorem bkChecksMod_meets_unif :
    ∃ Kcp Kiso Kle Kjs Kcv : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx → typSeqMod.Placed prog idx →
      bkCoreMod.Placed prog idx → bkChecksMod.Placed prog idx →
      Meets ws prog (idx "bkCheckPerm") ((bkCheckPermSpec ws).withCost fun (buf1, _, tw, W, _, _) _ =>
        Kcp * (buf1.getD 0 0 * (W + (tw + 1) * (tw + 1) + 1) + 1)) ∧
      Meets ws prog (idx "bkCharIso") ((bkCharModeSpec ws 0).withCost fun (buf1, _, tw, W) _ =>
        let m := buf1.getD 0 0
        Kiso * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1)) ∧
      Meets ws prog (idx "bkCharLe") ((bkCharModeSpec ws 1).withCost fun (buf1, _, tw, W) _ =>
        let m := buf1.getD 0 0
        Kle * (m ^ m * (m * (W + (tw + 1) * (tw + 1) + 1) + 1) + m + 1)) ∧
      Meets ws prog (idx "bkJoinSame") ((bkJoinSameSpec ws).withCost fun (bufY, bufZ, bufB, tw, W) _ =>
        Kjs * ((bufY.getD 0 0 + bufZ.getD 0 0 + bufB.getD 0 0) *
          (W + 3 ^ (4 * tw + 4) * ((4 * tw + 7) * (4 * tw + 7)) + 1) + 1)) ∧
      Meets ws prog (idx "bkCheckValid") ((bkCheckValidSpec ws).withCost fun (buf, tw, W, b) _ =>
        let m := buf.getD 0 0
        Kcv * (m * m + m * (W + (tw + 1) * (tw + 1) + 1) + b * (m + 1) + 1)) := by
  obtain ⟨Kodo, Kext, Kts, Kin, htyp⟩ := typSeqMod_meets_unif
  obtain ⟨Kseq, _, Kst, Kanc, hcor⟩ := bkCoreMod_meets_unif
  obtain ⟨Kpn, hKpn⟩ := bkCheckPermNode_unif 80 Kseq 21 Kext
  obtain ⟨Kcp, hKcp⟩ := bkCheckPerm_unif (kUnifFill + 50) Kpn
  obtain ⟨Krel, hKrel⟩ := bkCharRel_unif kUnifFill Kodo Kcp
  obtain ⟨Kjn, hKjn⟩ := bkJoinNode_unif 72 21 Kin
  obtain ⟨Kjs, hKjs⟩ := bkJoinSame_unif Kst Kjn
  obtain ⟨Kvn, hKvn⟩ := bkCheckValidNode_unif 100 210 21 Kts 21
  obtain ⟨Kcv, hKcv⟩ := bkCheckValid_unif Kanc Kvn 80
  refine ⟨Kcp, Krel + 20, Krel + 20, Kjs, Kcv, fun {ws prog idx} ha ht hc hp => ?_⟩
  have ⟨hodo, hext, hts, hin⟩ := htyp (w := ws) ha ht
  have ⟨hseq, _, hst, hanc⟩ := hcor (ws := ws) ha hc
  have hfill := fill_meets_unif (ws := ws) ha
  have hcs := copySlice_meets_unif (w := ws) ha
  have heq := equal_meets_unif (w := ws) ha
  have hbij : Meets ws prog (idx "bkCheckBij")
      ((bkCheckBijSpec ws).withCost fun perm _ => (kUnifFill + 50) * (perm.length + 1)) :=
    (bkCheckBij_meets (Tfill := fun n => kUnifFill * (n + 1))
      (hp "bkCheckBij" (fun i => bkCheckBij (i "fill")) (by first | mem_step | simp [bkChecksMod])) hfill).withCost_mono
      fun perm _ => by ring_nf; wr_omega
  have hpar : Meets ws prog (idx "bkCheckParNode")
      ((bkCheckParNodeSpec ws).withCost fun _ _ => 80 * 1) :=
    (bkCheckParNode_meets (hp "bkCheckParNode" (fun _ => bkCheckParNode)
      (by first | mem_step | simp [bkChecksMod]))).withCost_mono fun _ _ => by wr_omega
  have hpn := hKpn (hp "bkCheckPermNode" (fun i => bkCheckPermNode (i "bkCheckParNode")
    (i "sliceEqual") (i "copySlice") (i "extLe")) (by first | mem_step | simp [bkChecksMod])) hpar hseq hcs hext
  have hcp := hKcp (hp "bkCheckPerm" (fun i => bkCheckPerm (i "bkCheckBij") (i "bkCheckPermNode"))
    (by first | mem_step | simp [bkChecksMod])) hbij hpn
  have hrel := hKrel (hp "bkCharRel" (fun i => bkCharRel (i "fill") (i "odoNext") (i "bkCheckPerm"))
    (by first | mem_step | simp [bkChecksMod])) hfill hodo hcp
  have hiso := bkCharIso_unif Krel (hp "bkCharIso" (fun i => bkCharIso (i "bkCharRel"))
    (by first | mem_step | simp [bkChecksMod])) hrel
  have hle := bkCharLe_unif Krel (hp "bkCharLe" (fun i => bkCharLe (i "bkCharRel"))
    (by first | mem_step | simp [bkChecksMod])) hrel
  have hac : Meets ws prog (idx "bkAlphaCard")
      ((bkAlphaCardSpec ws).withCost fun (_, _, W, _) _ => 72 * (W + 1)) :=
    (bkAlphaCard_meets (hp "bkAlphaCard" (fun _ => bkAlphaCard) (by first | mem_step | simp [bkChecksMod]))).withCost_mono
      fun (_, _, W, _) _ => by dsimp only; wr_omega
  have hjn := hKjn (hp "bkJoinNode" (fun i => bkJoinNode (i "bkAlphaCard") (i "copySlice")
    (i "inTypSums")) (by first | mem_step | simp [bkChecksMod])) hac hcs hin
  have hjs := hKjs (hp "bkJoinSame" (fun i => bkJoinSame (i "bkSameTrunk") (i "bkJoinNode"))
    (by first | mem_step | simp [bkChecksMod])) hst hjn
  have hna : Meets ws prog (idx "bkCheckNodeAlpha")
      ((bkCheckNodeAlphaSpec ws).withCost fun (_, _, W, _, _) _ => 100 * (W + 1)) :=
    (bkCheckNodeAlpha_meets (hp "bkCheckNodeAlpha" (fun _ => bkCheckNodeAlpha)
      (by first | mem_step | simp [bkChecksMod]))).withCost_mono fun (_, _, W, _, _) _ => by dsimp only; wr_omega
  have hns : Meets ws prog (idx "bkCheckNodeSeq")
      ((bkCheckNodeSeqSpec ws).withCost fun (_, tw, _, _, _, _) _ => 210 * (tw + 1)) :=
    (bkCheckNodeSeq_meets (hp "bkCheckNodeSeq" (fun _ => bkCheckNodeSeq)
      (by first | mem_step | simp [bkChecksMod]))).withCost_mono fun (_, tw, _, _, _, _) _ => by dsimp only; wr_omega
  have hvn := hKvn (hp "bkCheckValidNode" (fun i => bkCheckValidNode (i "bkCheckNodeAlpha")
    (i "bkCheckNodeSeq") (i "copySlice") (i "typSeq") (i "equal")) (by first | mem_step | simp [bkChecksMod]))
    hna hns hcs hts heq
  have hvb : Meets ws prog (idx "bkCheckValidBnd")
      ((bkCheckValidBndSpec ws).withCost fun (buf, _, _, _) _ => 80 * (buf.getD 0 0 + 1)) :=
    (bkCheckValidBnd_meets (hp "bkCheckValidBnd" (fun _ => bkCheckValidBnd)
      (by first | mem_step | simp [bkChecksMod]))).withCost_mono fun (buf, _, _, _) _ => by dsimp only; wr_omega
  have hcv := hKcv (hp "bkCheckValid" (fun i => bkCheckValid (i "bkAncMat") (i "bkCheckValidNode")
    (i "bkCheckValidBnd")) (by first | mem_step | simp [bkChecksMod])) hanc hvn hvb
  exact ⟨hcp, hiso, hle, hjs, hcv⟩

end MinorDecomp.Dyn
