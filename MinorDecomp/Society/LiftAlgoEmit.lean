module

public import MinorDecomp.Society.LiftAlgoFrame
public import MinorDecomp.Society.LiftAlgoMath3
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 4 Word-RAM emission procedures (Lemma 8.7)

This file implements and verifies the linear-time word-RAM procedures for Phase 4 of
**Lemma 8.7 (Lifting through terminal partitions)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), emitting `(D.R_G_algo R_cap C_D D_algo isSideOut).encode` word for word:

1. `lift_buildCdT1AndOnCD`: copies `pT1` to `cdT1`, patches `cdT1[t0 C_D[i]] ↔ C_D[(i + 1) % L]`,
   and marks all flags on `C_D` in `onCD[0..F-1]`, in `O(F + L + 1)`.
2. `lift_buildKeptFlags`: compacts `{z < F | isSideOut[z] ≠ 0 ∨ isSideOut[t2[z]] ≠ 0}` into
   `ksArr[0..F_out-1]` and inverse table `newFlag[0..F-1]`, matching `keptOutFlags` and `newFlagOf`,
   in `O(F + 1)`.
3. `lift_emitOutMap`: writes `M_out_G.encode` into `outBuf` and marks all map nodes in `inOutV`,
   in `O(F_out + 1)`.
4. `lift_emitOneOrdCell` & `lift_emitOrdCells`: scans `R_cap.cells`, emits `ordCells_G` with
   `D.toG` and `capKind ∈ {0, 2}` filtered via `capOrig`, and marks `inOutV`/`inOutE`, in
   `O((R_cap.cells.flatMap Cell.encode).length + 1)`.
5. `lift_emitVortexCell`: emits `c_new_G.encode` (mapped `D_algo` terminals,
   `terminals ++ {v < G.n | inOutV[v] = 0}` vertices, `{e < G.m | inOutE[e] = 0}` edges, and
   `newFlag[C_D[0]]`), in `O(|D_algo| + G.n + G.m + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## Section 1: `lift_buildCdT1AndOnCD` (`O(F + L + 1)`) -/

/-- Pure prefix of `cdT1` after patching the first `k` cycle flags of `C_D`. -/
def cdT1PatchPrefix (t0 : List ℕ) (cd : List ℕ) (base : List ℕ) : ℕ → List ℕ
  | 0 => base
  | k + 1 =>
    let acc := cdT1PatchPrefix t0 cd base k
    let c := cd.getD k 0
    let t0c := t0.getD c 0
    let nxtI := if k + 1 = cd.length then 0 else k + 1
    let cNxt := cd.getD nxtI 0
    (acc.set t0c cNxt).set cNxt t0c

/-- Pure prefix of `onCD` after marking the first `k` cycle edges of `C_D`. -/
def onCDMarkPrefix (t0 t2 : List ℕ) (cd : List ℕ) (base : List ℕ) : ℕ → List ℕ
  | 0 => base
  | k + 1 =>
    let acc := onCDMarkPrefix t0 t2 cd base k
    let c := cd.getD k 0
    let t0c := t0.getD c 0
    let t2c := t2.getD c 0
    let t0t2c := t0.getD t2c 0
    (((acc.set c 1).set t0c 1).set t2c 1).set t0t2c 1

theorem cdT1PatchPrefix_length (t0 cd base : List ℕ) (k : ℕ) :
    (cdT1PatchPrefix t0 cd base k).length = base.length := by
  induction k with
  | zero => rfl
  | succ k ih => unfold cdT1PatchPrefix; simp [ih]

theorem onCDMarkPrefix_length (t0 t2 cd base : List ℕ) (k : ℕ) :
    (onCDMarkPrefix t0 t2 cd base k).length = base.length := by
  induction k with
  | zero => rfl
  | succ k ih => unfold onCDMarkPrefix; simp [ih]

theorem onCDMarkPrefix_getD_ne_zero (t0 t2 cd base : List ℕ) (k : ℕ)
    (hB : ∀ i < k, cd.getD i 0 < base.length ∧ t0.getD (cd.getD i 0) 0 < base.length ∧
      t2.getD (cd.getD i 0) 0 < base.length ∧ t0.getD (t2.getD (cd.getD i 0) 0) 0 < base.length)
    {z : ℕ} (hz : z < base.length) :
    (onCDMarkPrefix t0 t2 cd base k).getD z 0 ≠ 0 ↔
      base.getD z 0 ≠ 0 ∨
      ∃ i < k, z = cd.getD i 0 ∨ z = t0.getD (cd.getD i 0) 0 ∨
        z = t2.getD (cd.getD i 0) 0 ∨ z = t0.getD (t2.getD (cd.getD i 0) 0) 0 := by
  induction k with
  | zero => simp [onCDMarkPrefix]
  | succ k ih =>
    have ih' := ih (fun i hi => hB i (by wr_omega))
    unfold onCDMarkPrefix; dsimp only
    have hlen := onCDMarkPrefix_length t0 t2 cd base k
    have h4 := hB k (Nat.lt_succ_self k)
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hz])]
    simp only [List.getElem_set]
    split_ifs with h1 h2 h3 h4'
    · exact ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inr h1.symm))⟩, fun _ => Nat.one_ne_zero⟩
    · exact ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inl h2.symm))⟩, fun _ => Nat.one_ne_zero⟩
    · exact ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, Or.inr (Or.inl h3.symm)⟩, fun _ => Nat.one_ne_zero⟩
    · exact ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, Or.inl h4'.symm⟩, fun _ => Nat.one_ne_zero⟩
    · rw [← List.getD_eq_getElem _ _ (by wr_omega), ih']
      constructor
      · rintro (h0 | ⟨i, hi, hdis⟩); exact Or.inl h0; exact Or.inr ⟨i, by wr_omega, hdis⟩
      · rintro (h0 | ⟨i, hi, hdis⟩)
        · exact Or.inl h0
        · have hik : i < k := by
            by_contra hge
            have : i = k := by wr_omega
            subst this
            rcases hdis with rfl | rfl | rfl | rfl
            · exact h4' rfl
            · exact h3 rfl
            · exact h2 rfl
            · exact h1 rfl
          exact Or.inr ⟨i, hik, hdis⟩

/-- Copy `pT1` → `cdT1`, then patch `cdT1` and mark `onCD` along `C_D[0..lenCD-1]`. -/
wram_def lift_buildCdT1AndOnCD (pT0, pT1, pT2, F, pCD, lenCD, cdT1, onCD) {
  for z in 0 .. F {
    mem[cdT1 + z] := mem[pT1 + z]
  }
  for i in 0 .. lenCD {
    c := mem[pCD + i]
    t0c := mem[pT0 + c]
    t2c := mem[pT2 + c]
    t0t2c := mem[pT0 + t2c]
    mem[onCD + c] := 1
    mem[onCD + t0c] := 1
    mem[onCD + t2c] := 1
    mem[onCD + t0t2c] := 1
    nxtI := i + 1
    if nxtI == lenCD {
      nxtI := 0
    }
    cNxt := mem[pCD + nxtI]
    mem[cdT1 + t0c] := cNxt
    mem[cdT1 + cNxt] := t0c
    c := 0
    t0c := 0
    t2c := 0
    t0t2c := 0
    nxtI := 0
    cNxt := 0
  }
  return 0
}

def lift_buildCdT1AndOnCDSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (F, t0, t1, t2, cd, cdT10, onCD0) args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pCD : ℕ) (pCdT1 : ℕ) (pOnCD : ℕ),
      ⌜args = [pT0, pT1, pT2, F, pCD, cd.length, pCdT1, pOnCD] ∧
        t0.length = F ∧ t1.length = F ∧ t2.length = F ∧
        cdT10.length = F ∧ onCD0.length = F ∧
        (∀ z < F, t0.getD z 0 < F ∧ t2.getD z 0 < F) ∧
        (∀ i < cd.length, cd.getD i 0 < F) ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧
        pCD + cd.length < 2 ^ w ∧ pCdT1 + F < 2 ^ w ∧ pOnCD + F < 2 ^ w ∧
        cd.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 t0 * Assn.list pT1 t1 * Assn.list pT2 t2 * Assn.list pCD cd *
      Assn.list pCdT1 cdT10 * Assn.list pOnCD onCD0
  post := fun (F, t0, t1, t2, cd, _cdT10, onCD0) args _ =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pCD : ℕ) (pCdT1 : ℕ) (pOnCD : ℕ),
      ⌜args = [pT0, pT1, pT2, F, pCD, cd.length, pCdT1, pOnCD]⌝ *
      Assn.list pT0 t0 * Assn.list pT1 t1 * Assn.list pT2 t2 * Assn.list pCD cd *
      Assn.list pCdT1 (cdT1PatchPrefix t0 cd t1 cd.length) *
      Assn.list pOnCD (onCDMarkPrefix t0 t2 cd onCD0 cd.length)

set_option maxHeartbeats 600000 in
theorem lift_buildCdT1AndOnCD_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_buildCdT1AndOnCD) :
    Meets w prog f ((lift_buildCdT1AndOnCDSpec w).withCost fun x _ =>
      45 * x.1 + 135 * x.2.2.2.2.1.length + 80) := by
  sep_enter ⟨F, t0, t1, t2, cd, cdT10, onCD0⟩
    with ht0l ht1l ht2l hcd1l honl hB hcdB hfit0 hfit1 hfit2 hfitCD hfitCdT1 hfitOn hcdFit hw1
  sep_for fun z => ⟨[pT0, pT1, pT2, F, pCD, cd.length, pCdT1, pOnCD, z, 0, 0, 0, 0, 0, 0, 0],
      z ≤ F, 30 * (F - z) + 125 * cd.length + 40,
      [Assn.list pT0 t0, Assn.list pT1 t1, Assn.list pT2 t2, Assn.list pCD cd,
       Assn.list pCdT1 (t1.take z ++ cdT10.drop z), Assn.list pOnCD onCD0]⟩
  · have hsucc : t1.take (z + 1) ++ cdT10.drop (z + 1) =
        (t1.take z ++ cdT10.drop z).set z (t1[z]'(by wr_omega)) := by
      have htl : (t1.take z).length = z := by rw [List.length_take]; wr_omega
      rw [list_set_one_at (by wr_omega) htl, List.take_succ_eq_append_getElem (by wr_omega), List.append_assoc]
    rw [hsucc]; sep_run
  · have hcopy : t1.take F ++ cdT10.drop F = t1 := by
      rw [List.take_of_length_le (by wr_omega), List.drop_of_length_le (by wr_omega), List.append_nil]
    rw [hcopy]
    sep_for fun i =>
        ⟨[pT0, pT1, pT2, F, pCD, cd.length, pCdT1, pOnCD, F, i, 0, 0, 0, 0, 0, 0],
         i ≤ cd.length, 105 * (cd.length - i) + 15,
         [Assn.list pT0 t0, Assn.list pT1 t1, Assn.list pT2 t2, Assn.list pCD cd,
          Assn.list pCdT1 (cdT1PatchPrefix t0 cd t1 i),
          Assn.list pOnCD (onCDMarkPrefix t0 t2 cd onCD0 i)]⟩
    · have hc_lt : cd[i]'(by wr_omega) < F := by rw [← List.getD_eq_getElem cd 0 (by wr_omega)]; exact hcdB i hhi
      have ht0c_lt : t0[cd[i]'(by wr_omega)]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hB _ hc_lt).1
      have ht2c_lt : t2[cd[i]'(by wr_omega)]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t2 0 (by wr_omega)]; exact (hB _ hc_lt).2
      have ht0t2_lt : t0[t2[cd[i]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) < F := by
        rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hB _ ht2c_lt).1
      have hcd1_len := cdT1PatchPrefix_length t0 cd t1 i
      have hon_len := onCDMarkPrefix_length t0 t2 cd onCD0 i
      have hc_d : cd.getD i 0 = cd[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have ht0c_d : t0.getD (cd[i]'(by wr_omega)) 0 = t0[cd[i]'(by wr_omega)]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have ht2c_d : t2.getD (cd[i]'(by wr_omega)) 0 = t2[cd[i]'(by wr_omega)]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have ht0t2_d : t0.getD (t2[cd[i]'(by wr_omega)]'(by wr_omega)) 0 = t0[t2[cd[i]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) :=
        List.getD_eq_getElem _ _ (by wr_omega)
      rw [show cdT1PatchPrefix t0 cd t1 (i + 1) =
            let acc := cdT1PatchPrefix t0 cd t1 i
            let t0c := t0.getD (cd.getD i 0) 0
            let nxt := if i + 1 = cd.length then 0 else i + 1
            let cNxt := cd.getD nxt 0
            (acc.set t0c cNxt).set cNxt t0c from rfl,
          show onCDMarkPrefix t0 t2 cd onCD0 (i + 1) =
            let acc := onCDMarkPrefix t0 t2 cd onCD0 i
            let c := cd.getD i 0
            let t0c := t0.getD c 0
            let t2c := t2.getD c 0
            let t0t2c := t0.getD t2c 0
            (((acc.set c 1).set t0c 1).set t2c 1).set t0t2c 1 from rfl]
      dsimp only
      rw [hc_d, ht0c_d, ht2c_d, ht0t2_d]
      sep_step
      sep_step; subst ht0c
      sep_step; subst ht2c
      sep_step; subst ht0t2c
      sep_step; sep_step; sep_step; sep_step -- 4 stores to onCD
      sep_step -- nxtI := i + 1
      sep_step with hwrap
      · rw [ite_eq_left hwrap]
        have h0_lt : 0 < cd.length := by wr_omega
        have hc0_lt : cd[0]'h0_lt < F := by rw [← List.getD_eq_getElem cd 0 h0_lt]; exact hcdB 0 h0_lt
        rw [List.getD_eq_getElem cd 0 h0_lt]
        sep_run
      · rw [ite_eq_right hwrap]
        have hi1_lt : i + 1 < cd.length := by wr_omega
        have hci1_lt : cd[i + 1]'hi1_lt < F := by rw [← List.getD_eq_getElem cd 0 hi1_lt]; exact hcdB (i + 1) hi1_lt
        rw [List.getD_eq_getElem cd 0 hi1_lt]
        sep_run
    · sep_run

/-! ## Section 2: `lift_buildKeptFlags` (`O(F + 1)`) -/

/-- Pure prefix of kept outer-side flags up to `n`. -/
def keptOutPrefix (t2 isSideOut : List ℕ) : ℕ → List ℕ
  | 0 => []
  | z + 1 =>
    let pref := keptOutPrefix t2 isSideOut z
    if isSideOut.getD z 0 ≠ 0 ∨ isSideOut.getD (t2.getD z 0) 0 ≠ 0 then pref ++ [z] else pref

/-- Pure prefix of `newFlag` table up to `n`. -/
def newFlagPrefix (t2 isSideOut nf0 : List ℕ) : ℕ → List ℕ
  | 0 => nf0
  | z + 1 =>
    let acc := newFlagPrefix t2 isSideOut nf0 z
    let cnt := (keptOutPrefix t2 isSideOut z).length
    if isSideOut.getD z 0 ≠ 0 ∨ isSideOut.getD (t2.getD z 0) 0 ≠ 0 then acc.set z cnt else acc

theorem keptOutPrefix_length_le (t2 isSideOut : List ℕ) (n : ℕ) :
    (keptOutPrefix t2 isSideOut n).length ≤ n := by
  induction n with
  | zero => simp [keptOutPrefix]
  | succ n ih =>
    unfold keptOutPrefix; dsimp only
    split_ifs
    · simp only [List.length_append, List.length_singleton]; wr_omega
    · exact Nat.le_succ_of_le ih

theorem newFlagPrefix_length (t2 isSideOut nf0 : List ℕ) (n : ℕ) :
    (newFlagPrefix t2 isSideOut nf0 n).length = nf0.length := by
  induction n with
  | zero => rfl
  | succ n ih => unfold newFlagPrefix; dsimp only; split_ifs <;> simp [ih]

theorem keptOutPrefix_eq_filter (t2 isSideOut : List ℕ) (n : ℕ) :
    keptOutPrefix t2 isSideOut n =
      (List.range n).filter fun z => decide (isSideOut.getD z 0 ≠ 0 ∨ isSideOut.getD (t2.getD z 0) 0 ≠ 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold keptOutPrefix; rw [ih, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hc : isSideOut.getD n 0 ≠ 0 ∨ isSideOut.getD (t2.getD n 0) 0 ≠ 0
    · rw [ite_eq_left hc, decide_eq_true hc]; rfl
    · rw [ite_eq_right hc, decide_eq_false hc]; simp

theorem newFlagPrefix_idxOf (t2 isSideOut nf0 : List ℕ) (n : ℕ) (hn : n ≤ nf0.length) :
    ∀ z < n, (isSideOut.getD z 0 ≠ 0 ∨ isSideOut.getD (t2.getD z 0) 0 ≠ 0) →
      (newFlagPrefix t2 isSideOut nf0 n).getD z 0 = (keptOutPrefix t2 isSideOut n).idxOf z := by
  induction n with
  | zero => intro _ hz; wr_omega
  | succ n ih =>
    intro z hz hcz
    have ih' := ih (by wr_omega)
    have hlen := newFlagPrefix_length t2 isSideOut nf0 n
    rw [show newFlagPrefix t2 isSideOut nf0 (n + 1) =
          let acc := newFlagPrefix t2 isSideOut nf0 n
          let cnt := (keptOutPrefix t2 isSideOut n).length
          if isSideOut.getD n 0 ≠ 0 ∨ isSideOut.getD (t2.getD n 0) 0 ≠ 0 then acc.set n cnt else acc from rfl,
        show keptOutPrefix t2 isSideOut (n + 1) =
          let pref := keptOutPrefix t2 isSideOut n
          if isSideOut.getD n 0 ≠ 0 ∨ isSideOut.getD (t2.getD n 0) 0 ≠ 0 then pref ++ [n] else pref from rfl]
    dsimp only
    by_cases hcn : isSideOut.getD n 0 ≠ 0 ∨ isSideOut.getD (t2.getD n 0) 0 ≠ 0
    · rw [ite_eq_left hcn, ite_eq_left hcn, List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega), List.getElem_set]
      by_cases hzn : n = z
      · subst hzn; rw [ite_eq_left rfl]
        have hnot : n ∉ keptOutPrefix t2 isSideOut n := by
          rw [keptOutPrefix_eq_filter]; simp
        rw [List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, Nat.add_zero]
      · rw [ite_eq_right hzn, ← List.getD_eq_getElem _ _ (by wr_omega), ih' z (by wr_omega) hcz]
        have hmem : z ∈ keptOutPrefix t2 isSideOut n := by
          rw [keptOutPrefix_eq_filter, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨by wr_omega, hcz⟩
        exact (List.idxOf_append_of_mem hmem).symm
    · rw [ite_eq_right hcn, ite_eq_right hcn]
      have hzn : z < n := by
        by_contra hge
        have : z = n := by wr_omega
        subst this
        exact hcn hcz
      exact ih' z hzn hcz

/-- Compact kept outer-side flags into `ksArr[0..FOut-1]` and inverse table `newFlag[0..F-1]`. -/
wram_def lift_buildKeptFlags (pT2, F, isSideOut, ksArr, newFlag) {
  cnt := 0
  for z in 0 .. F {
    take := 0
    if mem[isSideOut + z] {
      take := 1
    } else {
      if mem[isSideOut + mem[pT2 + z]] {
        take := 1
      }
    }
    if take {
      mem[ksArr + cnt] := z
      mem[newFlag + z] := cnt
      cnt := cnt + 1
    }
    take := 0
  }
  return cnt
}

def lift_buildKeptFlagsSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (F, t2, isSideOut, ks0, nf0) args =>
    ⨆ (pT2 : ℕ) (pSO : ℕ) (pKs : ℕ) (pNF : ℕ),
      ⌜args = [pT2, F, pSO, pKs, pNF] ∧
        t2.length = F ∧ isSideOut.length = F ∧ ks0.length = F ∧ nf0.length = F ∧
        (∀ z < F, t2.getD z 0 < F) ∧
        pT2 + F < 2 ^ w ∧ pSO + F < 2 ^ w ∧ pKs + F < 2 ^ w ∧ pNF + F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT2 t2 * Assn.list pSO isSideOut * Assn.list pKs ks0 * Assn.list pNF nf0
  post := fun (F, t2, isSideOut, ks0, nf0) args ret =>
    ⨆ (pT2 : ℕ) (pSO : ℕ) (pKs : ℕ) (pNF : ℕ),
      let ks := keptOutPrefix t2 isSideOut F
      ⌜args = [pT2, F, pSO, pKs, pNF] ∧ ret = ks.length⌝ *
      Assn.list pT2 t2 * Assn.list pSO isSideOut *
      Assn.list pKs (ks ++ ks0.drop ks.length) *
      Assn.list pNF (newFlagPrefix t2 isSideOut nf0 F)

set_option maxHeartbeats 400000 in
theorem lift_buildKeptFlags_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_buildKeptFlags) :
    Meets w prog f ((lift_buildKeptFlagsSpec w).withCost fun x _ => 95 * x.1 + 35) := by
  sep_enter ⟨F, t2, isSideOut, ks0, nf0⟩ with ht2l hsol hksl hnfl hB hfit2 hfitSO hfitKs hfitNF hw1
  sep_step -- cnt := 0
  sep_for fun z =>
      let ks := keptOutPrefix t2 isSideOut z
      ⟨[pT2, F, pSO, pKs, pNF, ks.length, z, 0], z ≤ F, 85 * (F - z) + 10,
       [Assn.list pT2 t2, Assn.list pSO isSideOut,
        Assn.list pKs (ks ++ ks0.drop ks.length),
        Assn.list pNF (newFlagPrefix t2 isSideOut nf0 z)]⟩
  · have hklen := keptOutPrefix_length_le t2 isSideOut z
    have hnflen := newFlagPrefix_length t2 isSideOut nf0 z
    have ht2z_lt : t2[z]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t2 0 (by wr_omega)]; exact hB z hhi
    have hks_len : (keptOutPrefix t2 isSideOut z ++ ks0.drop (keptOutPrefix t2 isSideOut z).length).length = F := by
      simp only [List.length_append, List.length_drop]; wr_omega
    rw [show keptOutPrefix t2 isSideOut (z + 1) =
          let pref := keptOutPrefix t2 isSideOut z
          if isSideOut.getD z 0 ≠ 0 ∨ isSideOut.getD (t2.getD z 0) 0 ≠ 0 then pref ++ [z] else pref from rfl,
        show newFlagPrefix t2 isSideOut nf0 (z + 1) =
          let acc := newFlagPrefix t2 isSideOut nf0 z
          let cnt := (keptOutPrefix t2 isSideOut z).length
          if isSideOut.getD z 0 ≠ 0 ∨ isSideOut.getD (t2.getD z 0) 0 ≠ 0 then acc.set z cnt else acc from rfl]
    dsimp only
    sep_step -- take := 0
    sep_step with hso1
    · have hcond : isSideOut.getD z 0 ≠ 0 ∨ isSideOut.getD (t2.getD z 0) 0 ≠ 0 :=
        Or.inl (by rw [List.getD_eq_getElem isSideOut 0 (by wr_omega)]; exact hso1)
      rw [ite_eq_left hcond, ite_eq_left hcond]
      have hset : (keptOutPrefix t2 isSideOut z ++ ks0.drop (keptOutPrefix t2 isSideOut z).length).set
          (keptOutPrefix t2 isSideOut z).length z =
          (keptOutPrefix t2 isSideOut z ++ [z]) ++ ks0.drop ((keptOutPrefix t2 isSideOut z ++ [z]).length) := by
        rw [list_set_one_at (by wr_omega) rfl, List.length_append, List.length_singleton, List.append_assoc]
      sep_run
    · sep_step with hso2
      · have hcond : isSideOut.getD z 0 ≠ 0 ∨ isSideOut.getD (t2.getD z 0) 0 ≠ 0 :=
          Or.inr (by rw [List.getD_eq_getElem t2 0 (by wr_omega), List.getD_eq_getElem isSideOut 0 (by wr_omega)]; exact hso2)
        rw [ite_eq_left hcond, ite_eq_left hcond]
        have hset : (keptOutPrefix t2 isSideOut z ++ ks0.drop (keptOutPrefix t2 isSideOut z).length).set
            (keptOutPrefix t2 isSideOut z).length z =
            (keptOutPrefix t2 isSideOut z ++ [z]) ++ ks0.drop ((keptOutPrefix t2 isSideOut z ++ [z]).length) := by
          rw [list_set_one_at (by wr_omega) rfl, List.length_append, List.length_singleton, List.append_assoc]
        sep_run
      · have hcond : ¬ (isSideOut.getD z 0 ≠ 0 ∨ isSideOut.getD (t2.getD z 0) 0 ≠ 0) := by
          rw [List.getD_eq_getElem isSideOut 0 (by wr_omega), List.getD_eq_getElem t2 0 (by wr_omega),
            List.getD_eq_getElem isSideOut 0 (by wr_omega)]; wr_omega
        rw [ite_eq_right hcond, ite_eq_right hcond]
        sep_run
  · sep_run

/-! ## Section 3: `lift_emitOutMap` (`O(F_out + 1)`) -/

/-- Pure numeric `toG` helper matching `LiftInputData.toG`. -/
def toGNum (nJ baseG v : ℕ) : ℕ :=
  if v < nJ then v else v - baseG

/-- Pure `inOutV` prefix after marking map labels for the first `k` flags in `ks`. -/
def markMapVertsPrefix (lab ks : List ℕ) (nJ baseG : ℕ) (inV0 : List ℕ) : ℕ → List ℕ
  | 0 => inV0
  | k + 1 =>
    let acc := markMapVertsPrefix lab ks nJ baseG inV0 k
    acc.set (toGNum nJ baseG (lab.getD (ks.getD k 0) 0 - 1)) 1

theorem markMapVertsPrefix_length (lab ks : List ℕ) (nJ baseG : ℕ) (inV0 : List ℕ) (k : ℕ) :
    (markMapVertsPrefix lab ks nJ baseG inV0 k).length = inV0.length := by
  induction k with
  | zero => rfl
  | succ k ih => unfold markMapVertsPrefix; simp [ih]

/-- Emit `M_out_G.encode` (`1 + 4 * FOut` words) into `outBuf` and mark map nodes in `inOutV`. -/
wram_def lift_emitOutMap (pT0, pT2, pLab, cdT1, ksArr, newFlag, FOut, nJ, baseG, inOutV, outBuf) {
  mem[outBuf] := FOut
  off1 := 1 + FOut
  off2 := off1 + FOut
  off3 := off2 + FOut
  for i in 0 .. FOut {
    z := mem[ksArr + i]
    mem[outBuf + 1 + i] := mem[newFlag + mem[pT0 + z]]
    mem[outBuf + off1 + i] := mem[newFlag + mem[cdT1 + z]]
    mem[outBuf + off2 + i] := mem[newFlag + mem[pT2 + z]]
    v := mem[pLab + z] - 1
    if v < nJ {
    } else {
      v := v - baseG
    }
    mem[outBuf + off3 + i] := v + 1
    mem[inOutV + v] := 1
    z := 0
    v := 0
  }
  return off3 + FOut
}

def lift_emitOutMapSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (F, FOut, t0, t2, lab, cdT1, ks, newFlag, nJ, baseG, inV0, out0) args =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCdT1 : ℕ) (pKs : ℕ) (pNF : ℕ) (pInV : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT2, pLab, pCdT1, pKs, pNF, FOut, nJ, baseG, pInV, pOut] ∧
        t0.length = F ∧ t2.length = F ∧ lab.length = F ∧ cdT1.length = F ∧
        newFlag.length = F ∧ FOut ≤ ks.length ∧ 1 + 4 * FOut ≤ out0.length ∧
        (∀ i < FOut, ks.getD i 0 < F) ∧
        (∀ z < F, t0.getD z 0 < F ∧ cdT1.getD z 0 < F ∧ t2.getD z 0 < F ∧ 0 < lab.getD z 0) ∧
        (∀ i < FOut,
          let v := lab.getD (ks.getD i 0) 0 - 1
          (nJ ≤ v → baseG ≤ v) ∧ toGNum nJ baseG v < inV0.length) ∧
        pT0 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧ pCdT1 + F < 2 ^ w ∧
        pKs + ks.length < 2 ^ w ∧ pNF + F < 2 ^ w ∧ pInV + inV0.length < 2 ^ w ∧
        pOut + out0.length < 2 ^ w ∧ inV0.length + 1 < 2 ^ w ∧ nJ < 2 ^ w ∧ baseG < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pT0 t0 * Assn.list pT2 t2 * Assn.list pLab lab * Assn.list pCdT1 cdT1 *
      Assn.list pKs ks * Assn.list pNF newFlag * Assn.list pInV inV0 * Assn.list pOut out0
  post := fun (_F, FOut, t0, t2, lab, cdT1, ks, newFlag, nJ, baseG, inV0, out0) args ret =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCdT1 : ℕ) (pKs : ℕ) (pNF : ℕ) (pInV : ℕ) (pOut : ℕ),
      let encT0 := (List.range FOut).map fun i => newFlag.getD (t0.getD (ks.getD i 0) 0) 0
      let encT1 := (List.range FOut).map fun i => newFlag.getD (cdT1.getD (ks.getD i 0) 0) 0
      let encT2 := (List.range FOut).map fun i => newFlag.getD (t2.getD (ks.getD i 0) 0) 0
      let encLab := (List.range FOut).map fun i => toGNum nJ baseG (lab.getD (ks.getD i 0) 0 - 1) + 1
      let mapWords := [FOut] ++ encT0 ++ encT1 ++ encT2 ++ encLab
      ⌜args = [pT0, pT2, pLab, pCdT1, pKs, pNF, FOut, nJ, baseG, pInV, pOut] ∧
        ret = 1 + 4 * FOut⌝ *
      Assn.list pT0 t0 * Assn.list pT2 t2 * Assn.list pLab lab * Assn.list pCdT1 cdT1 *
      Assn.list pKs ks * Assn.list pNF newFlag *
      Assn.list pInV (markMapVertsPrefix lab ks nJ baseG inV0 FOut) *
      Assn.list pOut (mapWords ++ out0.drop (1 + 4 * FOut))

set_option maxHeartbeats 600000 in
theorem lift_emitOutMap_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_emitOutMap) :
    Meets w prog f ((lift_emitOutMapSpec w).withCost fun x _ => 115 * x.2.1 + 50) := by
  sep_enter ⟨F, FOut, t0, t2, lab, cdT1, ks, newFlag, nJ, baseG, inV0, out0⟩
    with ht0l ht2l hll hcdl hnfl hFOutLe houtLen hksB hmapB htoGB
         hfit0 hfit2 hfitL hfitCd hfitKs hfitNF hfitInV hfitOut hInVfit hnJfit hbaseFit hw1
  let fT0 (i : ℕ) := newFlag.getD (t0.getD (ks.getD i 0) 0) 0
  let fT1 (i : ℕ) := newFlag.getD (cdT1.getD (ks.getD i 0) 0) 0
  let fT2 (i : ℕ) := newFlag.getD (t2.getD (ks.getD i 0) 0) 0
  let fLab (i : ℕ) := toGNum nJ baseG (lab.getD (ks.getD i 0) 0 - 1) + 1
  -- Split `out0` into 5 slices: `[out0[0]]`, `s0`, `s1`, `s2`, `s3`, `rest`:
  let s0 := (out0.drop 1).take FOut
  let s1 := (out0.drop (1 + FOut)).take FOut
  let s2 := (out0.drop (1 + 2 * FOut)).take FOut
  let s3 := (out0.drop (1 + 3 * FOut)).take FOut
  let rest := out0.drop (1 + 4 * FOut)
  have hs0l : s0.length = FOut := by simp [s0]; wr_omega
  have hs1l : s1.length = FOut := by simp [s1]; wr_omega
  have hs2l : s2.length = FOut := by simp [s2]; wr_omega
  have hs3l : s3.length = FOut := by simp [s3]; wr_omega
  have hout0_split : out0.set 0 FOut = [FOut] ++ s0 ++ s1 ++ s2 ++ s3 ++ rest := by
    have hsub : out0.drop 1 = s0 ++ s1 ++ s2 ++ s3 ++ rest := by
      dsimp only [s0, s1, s2, s3, rest]
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      have h1 : ∀ (L : List ℕ) (a b : ℕ), (L.drop a).take b ++ L.drop (a + b) = L.drop a := fun L a b => by
        rw [← List.drop_drop, List.take_append_drop]
      rw [show 1 + 4 * FOut = (1 + 3 * FOut) + FOut by wr_omega, h1,
          show 1 + 3 * FOut = (1 + 2 * FOut) + FOut by wr_omega, h1,
          show 1 + 2 * FOut = (1 + FOut) + FOut by wr_omega, h1,
          h1]
    cases h0 : out0 with
    | nil => simp [h0] at houtLen
    | cons a as =>
      simp only [h0, List.drop_succ_cons, List.drop_zero] at hsub
      simp only [List.set_cons_zero, hsub, List.append_assoc, List.cons_append, List.nil_append]
  sep_step -- mem[outBuf] := FOut
  rw [hout0_split]
  sep_step -- off1 := 1 + FOut
  sep_step -- off2 := off1 + FOut
  sep_step -- off3 := off2 + FOut
  -- Split `Assn.list pOut ([FOut] ++ s0 ++ s1 ++ s2 ++ s3 ++ rest)` into 6 disjoint list chunks!
  have hsplit_assn : Assn.list pOut ([FOut] ++ s0 ++ s1 ++ s2 ++ s3 ++ rest) =
      Assn.list pOut [FOut] *
      Assn.list (pOut + 1) s0 *
      Assn.list (pOut + (1 + FOut)) s1 *
      Assn.list (pOut + (1 + FOut + FOut)) s2 *
      Assn.list (pOut + (1 + FOut + FOut + FOut)) s3 *
      Assn.list (pOut + (1 + 4 * FOut)) rest := by
    simp only [Assn.list_append, List.length_append, List.length_singleton, hs0l, hs1l, hs2l, hs3l,
      show pOut + (1 + FOut + FOut + FOut + FOut) = pOut + (1 + 4 * FOut) by wr_omega]
  rw [hsplit_assn]
  sep_for fun i =>
      ⟨[pT0, pT2, pLab, pCdT1, pKs, pNF, FOut, nJ, baseG, pInV, pOut,
        1 + FOut, 1 + FOut + FOut, 1 + FOut + FOut + FOut, i, 0, 0],
       i ≤ FOut, 105 * (FOut - i) + 10,
       [Assn.list pT0 t0, Assn.list pT2 t2, Assn.list pLab lab, Assn.list pCdT1 cdT1,
        Assn.list pKs ks, Assn.list pNF newFlag,
        Assn.list pInV (markMapVertsPrefix lab ks nJ baseG inV0 i),
        Assn.list pOut [FOut],
        Assn.list (pOut + 1) ((List.range i).map fT0 ++ s0.drop i),
        Assn.list (pOut + (1 + FOut)) ((List.range i).map fT1 ++ s1.drop i),
        Assn.list (pOut + (1 + FOut + FOut)) ((List.range i).map fT2 ++ s2.drop i),
        Assn.list (pOut + (1 + FOut + FOut + FOut)) ((List.range i).map fLab ++ s3.drop i),
        Assn.list (pOut + (1 + 4 * FOut)) rest]⟩
  · have hzi_lt : ks[i]'(by wr_omega) < F := by rw [← List.getD_eq_getElem ks 0 (by wr_omega)]; exact hksB i hhi
    have hz_d : ks.getD i 0 = ks[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hmb := hmapB (ks[i]'(by wr_omega)) hzi_lt
    have ht0z_lt : t0[ks[i]'(by wr_omega)]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact hmb.1
    have hcdz_lt : cdT1[ks[i]'(by wr_omega)]'(by wr_omega) < F := by rw [← List.getD_eq_getElem cdT1 0 (by wr_omega)]; exact hmb.2.1
    have ht2z_lt : t2[ks[i]'(by wr_omega)]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t2 0 (by wr_omega)]; exact hmb.2.2.1
    have hlabz_pos : 0 < lab[ks[i]'(by wr_omega)]'(by wr_omega) := by rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact hmb.2.2.2
    have htg := htoGB i hhi
    rw [hz_d, List.getD_eq_getElem lab 0 (by wr_omega)] at htg
    have hinv_len := markMapVertsPrefix_length lab ks nJ baseG inV0 i
    have hstep_set : ∀ (g : ℕ → ℕ) (s : List ℕ), s.length = FOut →
        ((List.range i).map g ++ s.drop i).set i (g i) = (List.range (i + 1)).map g ++ s.drop (i + 1) := by
      intro g s hsl
      rw [list_set_one_at (by wr_omega) (by simp), List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    have hf0 : newFlag[t0[ks[i]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) = fT0 i := by
      dsimp only [fT0]; rw [hz_d, List.getD_eq_getElem t0 0 (by wr_omega), List.getD_eq_getElem newFlag 0 (by wr_omega)]
    have hf1 : newFlag[cdT1[ks[i]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) = fT1 i := by
      dsimp only [fT1]; rw [hz_d, List.getD_eq_getElem cdT1 0 (by wr_omega), List.getD_eq_getElem newFlag 0 (by wr_omega)]
    have hf2 : newFlag[t2[ks[i]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) = fT2 i := by
      dsimp only [fT2]; rw [hz_d, List.getD_eq_getElem t2 0 (by wr_omega), List.getD_eq_getElem newFlag 0 (by wr_omega)]
    rw [show markMapVertsPrefix lab ks nJ baseG inV0 (i + 1) =
          (markMapVertsPrefix lab ks nJ baseG inV0 i).set
            (toGNum nJ baseG (lab.getD (ks.getD i 0) 0 - 1)) 1 from rfl]
    rw [hz_d, List.getD_eq_getElem lab 0 (by wr_omega)]
    sep_step -- z := mem[ksArr + i]
    sep_step -- mem[outBuf + 1 + i]
    sep_step -- mem[outBuf + off1 + i]
    sep_step -- mem[outBuf + off2 + i]
    sep_step; subst hv -- v := mem[pLab + z] - 1
    sep_step with hv_lt
    · -- `v < nJ`: `toGNum = v`!
      have htg_eq : toGNum nJ baseG (lab[ks[i]'(by wr_omega)]'(by wr_omega) - 1) =
          lab[ks[i]'(by wr_omega)]'(by wr_omega) - 1 := by
        unfold toGNum; rw [ite_eq_left hv_lt]
      have hflab : lab[ks[i]'(by wr_omega)]'(by wr_omega) - 1 + 1 = fLab i := by
        dsimp only [fLab]; rw [hz_d, List.getD_eq_getElem lab 0 (by wr_omega), htg_eq]
      rw [htg_eq]
      sep_run
    · -- `nJ ≤ v`: `toGNum = v - baseG`!
      have htg_eq : toGNum nJ baseG (lab[ks[i]'(by wr_omega)]'(by wr_omega) - 1) =
          lab[ks[i]'(by wr_omega)]'(by wr_omega) - 1 - baseG := by
        unfold toGNum; rw [ite_eq_right (by wr_omega)]
      have hflab : lab[ks[i]'(by wr_omega)]'(by wr_omega) - 1 - baseG + 1 = fLab i := by
        dsimp only [fLab]; rw [hz_d, List.getD_eq_getElem lab 0 (by wr_omega), htg_eq]
      sep_step with hv'; subst hv'
      rw [htg_eq]
      sep_run
  · -- Reassemble the 6 slices back into `Assn.list pOut (mapWords ++ rest)`!
    have hreass :
        Assn.list pOut [FOut] *
        Assn.list (pOut + 1) ((List.range FOut).map fT0 ++ s0.drop FOut) *
        Assn.list (pOut + (1 + FOut)) ((List.range FOut).map fT1 ++ s1.drop FOut) *
        Assn.list (pOut + (1 + FOut + FOut)) ((List.range FOut).map fT2 ++ s2.drop FOut) *
        Assn.list (pOut + (1 + FOut + FOut + FOut)) ((List.range FOut).map fLab ++ s3.drop FOut) *
        Assn.list (pOut + (1 + 4 * FOut)) rest =
        Assn.list pOut (([FOut] ++ (List.range FOut).map fT0 ++ (List.range FOut).map fT1 ++
          (List.range FOut).map fT2 ++ (List.range FOut).map fLab) ++ rest) := by
      simp only [List.drop_of_length_le (le_of_eq hs0l), List.drop_of_length_le (le_of_eq hs1l),
        List.drop_of_length_le (le_of_eq hs2l), List.drop_of_length_le (le_of_eq hs3l), List.append_nil]
      simp only [Assn.list_append, List.length_append, List.length_singleton, List.length_map, List.length_range,
        show pOut + (1 + FOut + FOut + FOut + FOut) = pOut + (1 + 4 * FOut) by wr_omega]
    sep_apply hreass
    sep_run

/-! ## Section 4: `lift_emitOneOrdCell` & `lift_emitOrdCells` (`O(cellsEnc.length + 1)`) -/

/-- Pure single-cell emission helper matching `ordCells_G` (filtering `isSideOut[c.face] ≠ 0 ∧ 0 < c.ports.length`). -/
def emitOrdCell (isSideOut newFlag capKind capOrig : List ℕ) (nJ baseG : ℕ) (c : Cell) : Option Cell :=
  if isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length then
    some
      { ports := c.ports.map (toGNum nJ baseG)
        verts := c.verts.map (toGNum nJ baseG)
        edges := (c.edges.filter fun e => decide (capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2)).map
          fun e => capOrig.getD e 0
        face := newFlag.getD c.face 0 }
  else none

/-- Pure `inOutV` update after scanning a cell `c`. -/
def markCellVertsList (vs : List ℕ) (nJ baseG : ℕ) (inV0 : List ℕ) : ℕ → List ℕ
  | 0 => inV0
  | k + 1 => (markCellVertsList vs nJ baseG inV0 k).set (toGNum nJ baseG (vs.getD k 0)) 1

/-- Pure `inOutE` update after scanning a cell's edge list `es`. -/
def markCellEdgesList (es capKind capOrig : List ℕ) (inE0 : List ℕ) : ℕ → List ℕ
  | 0 => inE0
  | k + 1 =>
    let acc := markCellEdgesList es capKind capOrig inE0 k
    let e := es.getD k 0
    if capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2 then acc.set (capOrig.getD e 0) 1 else acc

/-- Pure filtered edge prefix for one cell. -/
def emitCellEdgesPrefix (es capKind capOrig : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let pref := emitCellEdgesPrefix es capKind capOrig k
    let e := es.getD k 0
    if capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2 then pref ++ [capOrig.getD e 0] else pref

theorem emitCellEdgesPrefix_eq (es capKind capOrig : List ℕ) :
    ∀ k ≤ es.length, emitCellEdgesPrefix es capKind capOrig k =
      ((es.take k).filter fun e => decide (capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2)).map
        fun e => capOrig.getD e 0 := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold emitCellEdgesPrefix
    rw [ih (by wr_omega), List.take_succ_eq_append_getElem (by wr_omega), List.filter_append,
      List.filter_cons, List.filter_nil, List.getD_eq_getElem es 0 (by wr_omega)]
    by_cases hc : capKind.getD es[k] 0 = 0 ∨ capKind.getD es[k] 0 = 2
    · rw [ite_eq_left hc, decide_eq_true hc]; simp
    · rw [ite_eq_right hc, decide_eq_false hc]; simp

theorem markCellVertsList_length (vs : List ℕ) (nJ baseG : ℕ) (inV0 : List ℕ) (k : ℕ) :
    (markCellVertsList vs nJ baseG inV0 k).length = inV0.length := by
  induction k with
  | zero => rfl
  | succ k ih => unfold markCellVertsList; simp [ih]

theorem markCellEdgesList_length (es capKind capOrig inE0 : List ℕ) (k : ℕ) :
    (markCellEdgesList es capKind capOrig inE0 k).length = inE0.length := by
  induction k with
  | zero => rfl
  | succ k ih => unfold markCellEdgesList; dsimp only; split_ifs <;> simp [ih]

theorem markCellEdgesList_getD_ne_zero (es capKind capOrig inE0 : List ℕ) (k : ℕ)
    (hk : k ≤ es.length) {eG : ℕ} (heG : eG < inE0.length) :
    (markCellEdgesList es capKind capOrig inE0 k).getD eG 0 ≠ 0 ↔
      inE0.getD eG 0 ≠ 0 ∨
      ∃ i < k, (capKind.getD (es.getD i 0) 0 = 0 ∨ capKind.getD (es.getD i 0) 0 = 2) ∧
        capOrig.getD (es.getD i 0) 0 = eG := by
  induction k with
  | zero => simp [markCellEdgesList]
  | succ k ih =>
    have ih' := ih (by wr_omega)
    unfold markCellEdgesList; dsimp only
    have hlen := markCellEdgesList_length es capKind capOrig inE0 k
    by_cases hc : capKind.getD (es.getD k 0) 0 = 0 ∨ capKind.getD (es.getD k 0) 0 = 2
    · rw [ite_eq_left hc, List.getD_eq_getElem _ _ (by simp [hlen, heG]), List.getElem_set]
      by_cases heq : capOrig.getD (es.getD k 0) 0 = eG
      · rw [ite_eq_left heq]; exact ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, hc, heq⟩, fun _ => Nat.one_ne_zero⟩
      · rw [ite_eq_right heq, ← List.getD_eq_getElem _ _ (by wr_omega), ih']
        constructor
        · rintro (h0 | ⟨i, hi, h1, h2⟩); exact Or.inl h0; exact Or.inr ⟨i, by wr_omega, h1, h2⟩
        · rintro (h0 | ⟨i, hi, h1, h2⟩)
          · exact Or.inl h0
          · have hik : i < k := by
              by_contra hge
              have : i = k := by wr_omega
              subst this
              exact heq h2
            exact Or.inr ⟨i, hik, h1, h2⟩
    · rw [ite_eq_right hc, ih']
      constructor
      · rintro (h0 | ⟨i, hi, h1, h2⟩); exact Or.inl h0; exact Or.inr ⟨i, by wr_omega, h1, h2⟩
      · rintro (h0 | ⟨i, hi, h1, h2⟩)
        · exact Or.inl h0
        · have hik : i < k := by
            by_contra hge
            have : i = k := by wr_omega
            subst this
            exact hc h1
          exact Or.inr ⟨i, hik, h1, h2⟩

/-- Scan one encoded cell at `pCells + cur`; if `c.ports ≠ []` and `isSideOut[c.face] ≠ 0`, emit
its mapped encoding at `outBuf + mem[statePtr + 1]`, update `inOutV`/`inOutE`, increment
`mem[statePtr]` (cell count), and advance `mem[statePtr + 1]` (output offset). Returns next `cur`. -/
wram_def lift_emitOneOrdCell (pCells, cur, isSideOut, newFlag, capKind, capOrig, nJ, baseG, inOutV, inOutE, outBuf, statePtr) {
  pLen := mem[pCells + cur]
  vPos := cur + 1 + pLen
  vLen := mem[pCells + vPos]
  ePos := vPos + 1 + vLen
  eLen := mem[pCells + ePos]
  fPos := ePos + 1 + eLen
  cf := mem[pCells + fPos]
  if pLen {
    if mem[isSideOut + cf] {
      outPos := mem[statePtr + 1]
      mem[outBuf + outPos] := pLen
      outPos := outPos + 1
      for i in 0 .. pLen {
        v := mem[pCells + cur + 1 + i]
        if v < nJ {
        } else {
          v := v - baseG
        }
        mem[outBuf + outPos] := v
        outPos := outPos + 1
        v := 0
      }
      mem[outBuf + outPos] := vLen
      outPos := outPos + 1
      for i in 0 .. vLen {
        v := mem[pCells + vPos + 1 + i]
        if v < nJ {
        } else {
          v := v - baseG
        }
        mem[outBuf + outPos] := v
        mem[inOutV + v] := 1
        outPos := outPos + 1
        v := 0
      }
      eLenPos := outPos
      outPos := outPos + 1
      eCnt := 0
      for i in 0 .. eLen {
        e := mem[pCells + ePos + 1 + i]
        kd := mem[capKind + e]
        keepE := 0
        if kd == 0 {
          keepE := 1
        }
        if kd == 2 {
          keepE := 1
        }
        if keepE {
          eG := mem[capOrig + e]
          mem[outBuf + outPos] := eG
          mem[inOutE + eG] := 1
          outPos := outPos + 1
          eCnt := eCnt + 1
          eG := 0
        }
        e := 0
        kd := 0
        keepE := 0
      }
      mem[outBuf + eLenPos] := eCnt
      mem[outBuf + outPos] := mem[newFlag + cf]
      outPos := outPos + 1
      mem[statePtr] := mem[statePtr] + 1
      mem[statePtr + 1] := outPos
    }
  }
  return fPos + 1
}

/-- Pure output-word and `(inOutV, inOutE)` state after scanning a list of cells. -/
def emitOrdCellsState (isSideOut newFlag capKind capOrig : List ℕ) (nJ baseG : ℕ) :
    List Cell → List ℕ → List ℕ → List Cell × List ℕ × List ℕ
  | [], inV, inE => ([], inV, inE)
  | c :: cs, inV, inE =>
    let (accC, accV, accE) :=
      match emitOrdCell isSideOut newFlag capKind capOrig nJ baseG c with
      | some c' =>
        ([c'], markCellVertsList c.verts nJ baseG inV c.verts.length,
          markCellEdgesList c.edges capKind capOrig inE c.edges.length)
      | none => ([], inV, inE)
    let (restC, finV, finE) := emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG cs accV accE
    (accC ++ restC, finV, finE)

theorem emitOrdCellsState_cells (isSideOut newFlag capKind capOrig : List ℕ) (nJ baseG : ℕ)
    (cs : List Cell) (inV inE : List ℕ) :
    (emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG cs inV inE).1 =
      cs.filterMap (emitOrdCell isSideOut newFlag capKind capOrig nJ baseG) := by
  induction cs generalizing inV inE with
  | nil => rfl
  | cons c cs ih =>
    unfold emitOrdCellsState; dsimp only
    cases h : emitOrdCell isSideOut newFlag capKind capOrig nJ baseG c with
    | none => simp [h, ih]
    | some c' => simp [h, ih]

def lift_emitOneOrdCellSpec (w : ℕ) :
    Spec (Cell × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ ×
          List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (c, preCells, postCells, isSideOut, newFlag, capKind, capOrig, nJ, baseG,
              inV0, inE0, outPref, outTail, cnt0, F) args =>
    ⨆ (pCells : ℕ) (pSO : ℕ) (pNF : ℕ) (pK : ℕ) (pO : ℕ) (pInV : ℕ) (pInE : ℕ)
      (pOut : ℕ) (pSt : ℕ),
      ⌜args = [pCells, preCells.length, pSO, pNF, pK, pO, nJ, baseG, pInV, pInE, pOut, pSt] ∧
        isSideOut.length = F ∧ newFlag.length = F ∧ capKind.length = capOrig.length ∧
        c.face < F ∧ c.encode.length ≤ outTail.length ∧
        (isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length →
          (∀ v ∈ c.ports, (nJ ≤ v → baseG ≤ v) ∧ toGNum nJ baseG v < inV0.length) ∧
          (∀ v ∈ c.verts, (nJ ≤ v → baseG ≤ v) ∧ toGNum nJ baseG v < inV0.length) ∧
          (∀ e ∈ c.edges, e < capKind.length ∧
            ((capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2) → capOrig.getD e 0 < inE0.length))) ∧
        pCells + (preCells ++ c.encode ++ postCells).length < 2 ^ w ∧
        pSO + F < 2 ^ w ∧ pNF + F < 2 ^ w ∧
        pK + capKind.length < 2 ^ w ∧ pO + capOrig.length < 2 ^ w ∧
        pInV + inV0.length < 2 ^ w ∧ pInE + inE0.length < 2 ^ w ∧
        pOut + (outPref ++ outTail).length < 2 ^ w ∧ pSt + 2 < 2 ^ w ∧
        cnt0 + 1 < 2 ^ w ∧ nJ < 2 ^ w ∧ baseG < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pCells (preCells ++ c.encode ++ postCells) *
      Assn.list pSO isSideOut * Assn.list pNF newFlag *
      Assn.list pK capKind * Assn.list pO capOrig *
      Assn.list pInV inV0 * Assn.list pInE inE0 *
      Assn.list pOut (outPref ++ outTail) *
      Assn.list pSt [cnt0, outPref.length]
  post := fun (c, preCells, postCells, isSideOut, newFlag, capKind, capOrig, nJ, baseG,
               inV0, inE0, outPref, outTail, cnt0, _F) args ret =>
    ⨆ (pCells : ℕ) (pSO : ℕ) (pNF : ℕ) (pK : ℕ) (pO : ℕ) (pInV : ℕ) (pInE : ℕ)
      (pOut : ℕ) (pSt : ℕ),
      let (addW, inV', inE', addC) :=
        match emitOrdCell isSideOut newFlag capKind capOrig nJ baseG c with
        | some c' =>
          (c'.encode, markCellVertsList c.verts nJ baseG inV0 c.verts.length,
           markCellEdgesList c.edges capKind capOrig inE0 c.edges.length, 1)
        | none => ([], inV0, inE0, 0)
      ⌜args = [pCells, preCells.length, pSO, pNF, pK, pO, nJ, baseG, pInV, pInE, pOut, pSt] ∧
        ret = preCells.length + c.encode.length⌝ *
      Assn.list pCells (preCells ++ c.encode ++ postCells) *
      Assn.list pSO isSideOut * Assn.list pNF newFlag *
      Assn.list pK capKind * Assn.list pO capOrig *
      Assn.list pInV inV' * Assn.list pInE inE' *
      Assn.list pOut (outPref ++ addW ++ outTail.drop addW.length) *
      Assn.list pSt [cnt0 + addC, outPref.length + addW.length]

private lemma getElem_idx_eq {α : Type*} {l : List α} {i j : ℕ} (h : i = j) (hj : j < l.length) :
    l[i]'(h ▸ hj) = l[j]'hj := by subst h; rfl

private lemma list_set_append_drop {xs ys : List ℕ} {val pos m : ℕ}
    (hm : m + 1 ≤ ys.length) (hpos : xs.length = pos) :
    (xs ++ ys.drop m).set pos val = (xs ++ [val]) ++ ys.drop (m + 1) := by
  rw [List.drop_eq_getElem_cons (by wr_omega), List.set_append_right _ _ (by wr_omega),
    show pos - xs.length = 0 by wr_omega, List.set_cons_zero, List.append_assoc, List.singleton_append]

set_option maxHeartbeats 2400000 in
theorem lift_emitOneOrdCell_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_emitOneOrdCell) :
    Meets w prog f ((lift_emitOneOrdCellSpec w).withCost fun x _ => 130 * x.1.encode.length + 160) := by
  sep_enter ⟨c, preCells, postCells, isSideOut, newFlag, capKind, capOrig, nJ, baseG,
             inV0, inE0, outPref, outTail, cnt0, F⟩
    with hsol hnfl hkeq hcf houtFit hgood hfitC hfitSO hfitNF hfitK hfitO hfitV hfitE hfitOut hfitSt
         hcntFit hnJfit hbaseFit hw1
  have hc_len : c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 := by
    simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]; wr_omega
  let cellsAll := preCells ++ c.encode ++ postCells
  have hcellsAll_len : cellsAll.length = preCells.length + c.encode.length + postCells.length := by
    simp [cellsAll]; wr_omega
  have hc_at : ∀ k (hk : k < c.encode.length),
      cellsAll[preCells.length + k]'(by wr_omega) = c.encode[k]'hk := by
    intro k hk
    simp only [cellsAll, List.append_assoc, List.getElem_append_right (by wr_omega : preCells.length ≤ preCells.length + k),
      Nat.add_sub_cancel_left, List.getElem_append_left hk]
  have hpLen_at : cellsAll[preCells.length]'(by wr_omega) = c.ports.length := by
    have := hc_at 0 (by wr_omega); simp only [Nat.add_zero] at this; rw [this]
    simp [Cell.encode, encList]
  have hvLen_at : cellsAll[preCells.length + 1 + c.ports.length]'(by wr_omega) = c.verts.length := by
    rw [getElem_idx_eq (show preCells.length + 1 + c.ports.length = preCells.length + (c.ports.length + 1) by wr_omega) (by wr_omega),
      hc_at (c.ports.length + 1) (by wr_omega)]
    simp only [Cell.encode, encList, List.append_assoc, List.cons_append]
    rw [List.getElem_cons_succ, List.getElem_append_right (le_refl _)]
    simp
  have heLen_at : cellsAll[preCells.length + 1 + c.ports.length + 1 + c.verts.length]'(by wr_omega) = c.edges.length := by
    rw [getElem_idx_eq (show preCells.length + 1 + c.ports.length + 1 + c.verts.length =
          preCells.length + (c.ports.length + c.verts.length + 1 + 1) by wr_omega) (by wr_omega),
      hc_at (c.ports.length + c.verts.length + 1 + 1) (by wr_omega)]
    simp only [Cell.encode, encList, List.append_assoc, List.cons_append]
    rw [List.getElem_cons_succ, List.getElem_append_right (by wr_omega),
      getElem_idx_eq (show c.ports.length + c.verts.length + 1 - c.ports.length = c.verts.length + 1 by wr_omega) (by simp),
      List.getElem_cons_succ, List.getElem_append_right (le_refl _)]
    simp
  have hcf_at : cellsAll[preCells.length + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length]'(by wr_omega) = c.face := by
    rw [getElem_idx_eq (show preCells.length + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length =
          preCells.length + (c.ports.length + c.verts.length + c.edges.length + 2 + 1) by wr_omega) (by wr_omega),
      hc_at (c.ports.length + c.verts.length + c.edges.length + 2 + 1) (by wr_omega)]
    simp only [Cell.encode, encList, List.append_assoc, List.cons_append]
    rw [List.getElem_cons_succ, List.getElem_append_right (by wr_omega),
      getElem_idx_eq (show c.ports.length + c.verts.length + c.edges.length + 2 - c.ports.length =
        c.verts.length + c.edges.length + 1 + 1 by wr_omega) (by simp; wr_omega),
      List.getElem_cons_succ, List.getElem_append_right (by wr_omega),
      getElem_idx_eq (show c.verts.length + c.edges.length + 1 - c.verts.length = c.edges.length + 1 by wr_omega) (by simp),
      List.getElem_cons_succ, List.getElem_append_right (le_refl _)]
    simp
  have hport_at : ∀ i (hi : i < c.ports.length),
      cellsAll[preCells.length + i + 1]'(by wr_omega) = c.ports[i]'hi := by
    intro i hi
    rw [getElem_idx_eq (show preCells.length + i + 1 = preCells.length + (i + 1) by wr_omega) (by wr_omega),
      hc_at (i + 1) (by wr_omega)]
    simp only [Cell.encode, encList, List.append_assoc, List.cons_append]
    rw [List.getElem_cons_succ, List.getElem_append_left hi]
  have hvert_at : ∀ i (hi : i < c.verts.length),
      cellsAll[preCells.length + c.ports.length + i + 2]'(by wr_omega) = c.verts[i]'hi := by
    intro i hi
    rw [getElem_idx_eq (show preCells.length + c.ports.length + i + 2 =
          preCells.length + (c.ports.length + i + 1 + 1) by wr_omega) (by wr_omega),
      hc_at (c.ports.length + i + 1 + 1) (by wr_omega)]
    simp only [Cell.encode, encList, List.append_assoc, List.cons_append]
    rw [List.getElem_cons_succ, List.getElem_append_right (by wr_omega),
      getElem_idx_eq (show c.ports.length + i + 1 - c.ports.length = i + 1 by wr_omega) (by simp; wr_omega),
      List.getElem_cons_succ, List.getElem_append_left hi]
  have hedge_at : ∀ i (hi : i < c.edges.length),
      cellsAll[preCells.length + c.ports.length + c.verts.length + i + 3]'(by wr_omega) = c.edges[i]'hi := by
    intro i hi
    rw [getElem_idx_eq (show preCells.length + c.ports.length + c.verts.length + i + 3 =
          preCells.length + (c.ports.length + c.verts.length + i + 2 + 1) by wr_omega) (by wr_omega),
      hc_at (c.ports.length + c.verts.length + i + 2 + 1) (by wr_omega)]
    simp only [Cell.encode, encList, List.append_assoc, List.cons_append]
    rw [List.getElem_cons_succ, List.getElem_append_right (by wr_omega),
      getElem_idx_eq (show c.ports.length + c.verts.length + i + 2 - c.ports.length =
        c.verts.length + i + 1 + 1 by wr_omega) (by simp; wr_omega),
      List.getElem_cons_succ, List.getElem_append_right (by wr_omega),
      getElem_idx_eq (show c.verts.length + i + 1 - c.verts.length = i + 1 by wr_omega) (by simp; wr_omega),
      List.getElem_cons_succ, List.getElem_append_left hi]
  sep_step; rw [hpLen_at] at hpLen; subst hpLen
  sep_step; subst hvPos
  sep_step; rw [hvLen_at] at hvLen; subst hvLen
  sep_step; subst hePos
  sep_step; rw [heLen_at] at heLen; subst heLen
  sep_step; subst hfPos
  sep_step; rw [hcf_at] at hcf_1; subst hcf_1
  sep_step with hp_ne
  · -- `c.ports.length ≠ 0`:
    sep_step with hso_ne
    · -- `isSideOut[c.face] ≠ 0`: emit cell!
      have hcond : isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length :=
        ⟨by rw [List.getD_eq_getElem isSideOut 0 (by wr_omega)]; exact hso_ne, by wr_omega⟩
      obtain ⟨hgp, hgv, hge⟩ := hgood hcond
      dsimp only [lift_emitOneOrdCellSpec, Spec.withCost]
      unfold emitOrdCell; rw [ite_eq_left hcond]; dsimp only
      -- Write `pLen` and map `c.ports`:
      sep_step; sep_step; subst houtPos -- outPos := mem[statePtr + 1] (= outPref.length)
      sep_step; sep_step -- mem[outBuf + outPos] := pLen
      sep_step; sep_step -- outPos := outPos + 1
      have hset_pLen : (outPref ++ outTail).set outPref.length c.ports.length =
          (outPref ++ [c.ports.length]) ++ outTail.drop 1 := by
        simpa [List.drop_zero] using list_set_append_drop (xs := outPref) (ys := outTail) (val := c.ports.length) (pos := outPref.length) (m := 0) (by wr_omega) rfl
      rw [hset_pLen]
      sep_step -- seq_assoc
      sep_for fun i =>
          let ps := (c.ports.take i).map (toGNum nJ baseG)
          ⟨[pCells, preCells.length, pSO, pNF, pK, pO, nJ, baseG, pInV, pInE, pOut, pSt,
            c.ports.length, preCells.length + 1 + c.ports.length, c.verts.length,
            preCells.length + 1 + c.ports.length + 1 + c.verts.length, c.edges.length,
            preCells.length + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length,
            c.face, outPref.length + 1 + i, i, 0, 0, 0, 0, 0, 0, 0],
           i ≤ c.ports.length, 45 * (c.ports.length - i) + 70 * c.verts.length + 125 * c.edges.length + 150,
           [Assn.list pCells cellsAll, Assn.list pSO isSideOut, Assn.list pNF newFlag,
            Assn.list pK capKind, Assn.list pO capOrig, Assn.list pInV inV0, Assn.list pInE inE0,
            Assn.list pOut (outPref ++ [c.ports.length] ++ ps ++ outTail.drop (1 + i)),
            Assn.list pSt [cnt0, outPref.length]]⟩
      · have hv_mem : c.ports[i]'(by wr_omega) ∈ c.ports := List.getElem_mem _
        have hv_good := hgp _ hv_mem
        have hp_get := hport_at i hhi
        have hlen_p : (outPref ++ [c.ports.length] ++ (c.ports.take i).map (toGNum nJ baseG)).length =
            outPref.length + 1 + i := by simp [List.length_take]; wr_omega
        have hset_p : ∀ val,
            (outPref ++ [c.ports.length] ++ (c.ports.take i).map (toGNum nJ baseG) ++ outTail.drop (1 + i)).set
              (outPref.length + 1 + i) val =
            outPref ++ [c.ports.length] ++ ((c.ports.take i).map (toGNum nJ baseG) ++ [val]) ++ outTail.drop (1 + (i + 1)) := by
          intro val
          rw [list_set_append_drop (by wr_omega) hlen_p, show 1 + i + 1 = 1 + (i + 1) by wr_omega]
          simp only [List.append_assoc]
        sep_step; rw [hp_get] at hv; subst hv
        sep_step with hv_lt
        · have htg : toGNum nJ baseG (c.ports[i]'(by wr_omega)) = c.ports[i]'(by wr_omega) := by
            unfold toGNum; rw [ite_eq_left hv_lt]
          sep_run
          rw [hset_p, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, htg]
        · have htg : toGNum nJ baseG (c.ports[i]'(by wr_omega)) = c.ports[i]'(by wr_omega) - baseG := by
            unfold toGNum; rw [ite_eq_right (by wr_omega)]
          sep_step with hv'; subst hv'
          sep_run
          rw [hset_p, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, htg]
      · -- After terminals loop: emit `vLen` and map `c.verts`, marking `inOutV`!
        rw [List.take_length]
        let outP := outPref ++ encList (c.ports.map (toGNum nJ baseG))
        have houtP_eq : outPref ++ [c.ports.length] ++ c.ports.map (toGNum nJ baseG) = outP := by
          simp [outP, encList, List.append_assoc]
        have houtP_len : outP.length = outPref.length + 1 + c.ports.length := by
          simp [outP, encList]; wr_omega
        rw [houtP_eq]
        sep_step; sep_step -- mem[outBuf + outPos] := vLen
        sep_step; sep_step -- outPos := outPos + 1
        have hset_vLen : (outP ++ outTail.drop (1 + c.ports.length)).set (outPref.length + 1 + c.ports.length) c.verts.length =
            (outP ++ [c.verts.length]) ++ outTail.drop (1 + c.ports.length + 1) := by
          rw [list_set_append_drop (by wr_omega) houtP_len]
        rw [hset_vLen]
        sep_step -- seq_assoc
        sep_for fun i =>
            let vs := (c.verts.take i).map (toGNum nJ baseG)
            ⟨[pCells, preCells.length, pSO, pNF, pK, pO, nJ, baseG, pInV, pInE, pOut, pSt,
              c.ports.length, preCells.length + 1 + c.ports.length, c.verts.length,
              preCells.length + 1 + c.ports.length + 1 + c.verts.length, c.edges.length,
              preCells.length + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length,
              c.face, outPref.length + 1 + c.ports.length + 1 + i, i, 0, 0, 0, 0, 0, 0, 0],
             i ≤ c.verts.length, 55 * (c.verts.length - i) + 125 * c.edges.length + 110,
             [Assn.list pCells cellsAll, Assn.list pSO isSideOut, Assn.list pNF newFlag,
              Assn.list pK capKind, Assn.list pO capOrig,
              Assn.list pInV (markCellVertsList c.verts nJ baseG inV0 i), Assn.list pInE inE0,
              Assn.list pOut (outP ++ [c.verts.length] ++ vs ++ outTail.drop (1 + c.ports.length + 1 + i)),
              Assn.list pSt [cnt0, outPref.length]]⟩
        · have hv_mem : c.verts[i]'(by wr_omega) ∈ c.verts := List.getElem_mem _
          have hv_good := hgv _ hv_mem
          have hv_get := hvert_at i hhi
          have hinv_len := markCellVertsList_length c.verts nJ baseG inV0 i
          have hlen_v : (outP ++ [c.verts.length] ++ (c.verts.take i).map (toGNum nJ baseG)).length =
              outPref.length + 1 + c.ports.length + 1 + i := by simp [houtP_len, List.length_take]; wr_omega
          have hset_v : ∀ val,
              (outP ++ [c.verts.length] ++ (c.verts.take i).map (toGNum nJ baseG) ++
                outTail.drop (1 + c.ports.length + 1 + i)).set (outPref.length + 1 + c.ports.length + 1 + i) val =
              outP ++ [c.verts.length] ++ ((c.verts.take i).map (toGNum nJ baseG) ++ [val]) ++
                outTail.drop (1 + c.ports.length + 1 + (i + 1)) := by
            intro val
            rw [list_set_append_drop (by wr_omega) hlen_v, show 1 + c.ports.length + 1 + i + 1 = 1 + c.ports.length + 1 + (i + 1) by wr_omega]
            simp only [List.append_assoc]
          rw [show markCellVertsList c.verts nJ baseG inV0 (i + 1) =
                (markCellVertsList c.verts nJ baseG inV0 i).set (toGNum nJ baseG (c.verts.getD i 0)) 1 from rfl]
          rw [List.getD_eq_getElem c.verts 0 hhi]
          sep_step; rw [hv_get] at hv; subst hv
          sep_step with hv_lt
          · have htg : toGNum nJ baseG (c.verts[i]'(by wr_omega)) = c.verts[i]'(by wr_omega) := by
              unfold toGNum; rw [ite_eq_left hv_lt]
            rw [htg]
            sep_run
            rw [hset_v, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, htg]
          · have htg : toGNum nJ baseG (c.verts[i]'(by wr_omega)) = c.verts[i]'(by wr_omega) - baseG := by
              unfold toGNum; rw [ite_eq_right (by wr_omega)]
            sep_step with hv'; subst hv'
            rw [htg]
            sep_run
            rw [hset_v, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, htg]
        · -- After verts loop: reserve `eLenPos`, filter `c.edges`, write `eCnt` & `newFlag[cf]`!
          rw [List.take_length]
          let outPV := outP ++ encList (c.verts.map (toGNum nJ baseG))
          have houtPV_eq : outP ++ [c.verts.length] ++ c.verts.map (toGNum nJ baseG) = outPV := by
            simp [outPV, encList, List.append_assoc]
          have houtPV_len : outPV.length = outPref.length + 1 + c.ports.length + 1 + c.verts.length := by
            simp [outPV, houtP_len, encList]; wr_omega
          let inV' := markCellVertsList c.verts nJ baseG inV0 c.verts.length
          rw [houtPV_eq]
          let dropPV := 1 + c.ports.length + 1 + c.verts.length
          let eLenSlot := outTail.getD dropPV 0
          have hsplit_eLen : outPV ++ outTail.drop dropPV =
              (outPV ++ [eLenSlot]) ++ outTail.drop (dropPV + 1) := by
            have hlt_d : dropPV < outTail.length := by wr_omega
            rw [show outTail.drop dropPV = eLenSlot :: outTail.drop (dropPV + 1) from by
                  rw [show eLenSlot = outTail[dropPV]'hlt_d from List.getD_eq_getElem outTail 0 hlt_d]
                  exact List.drop_eq_getElem_cons hlt_d,
                ← List.singleton_append, ← List.append_assoc]
          rw [hsplit_eLen]
          sep_step; sep_step; subst heLenPos -- eLenPos := outPos
          sep_step; sep_step; subst houtPos -- outPos := outPos + 1
          sep_step; sep_step -- eCnt := 0
          sep_step -- seq_assoc
          sep_for fun i =>
              let es := emitCellEdgesPrefix c.edges capKind capOrig i
              ⟨[pCells, preCells.length, pSO, pNF, pK, pO, nJ, baseG, pInV, pInE, pOut, pSt,
                c.ports.length, preCells.length + 1 + c.ports.length, c.verts.length,
                preCells.length + 1 + c.ports.length + 1 + c.verts.length, c.edges.length,
                preCells.length + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length,
                c.face, outPref.length + dropPV + 1 + es.length, i, 0,
                outPref.length + dropPV, es.length, 0, 0, 0, 0],
               i ≤ c.edges.length, 105 * (c.edges.length - i) + 60,
               [Assn.list pCells cellsAll, Assn.list pSO isSideOut, Assn.list pNF newFlag,
                Assn.list pK capKind, Assn.list pO capOrig,
                Assn.list pInV inV', Assn.list pInE (markCellEdgesList c.edges capKind capOrig inE0 i),
                Assn.list pOut (outPV ++ [eLenSlot] ++ es ++ outTail.drop (dropPV + 1 + es.length)),
                Assn.list pSt [cnt0, outPref.length]]⟩
          · have he_mem : c.edges[i]'(by wr_omega) ∈ c.edges := List.getElem_mem _
            have he_good := hge _ he_mem
            have he_get := hedge_at i hhi
            have hine_len := markCellEdgesList_length c.edges capKind capOrig inE0 i
            have hes_le : (emitCellEdgesPrefix c.edges capKind capOrig i).length ≤ i := by
              rw [emitCellEdgesPrefix_eq _ _ _ i (by wr_omega), List.length_map]
              exact le_trans (List.length_filter_le _ _) (by rw [List.length_take]; wr_omega)
            have hlen_e : (outPV ++ [eLenSlot] ++ emitCellEdgesPrefix c.edges capKind capOrig i).length =
                outPref.length + dropPV + 1 + (emitCellEdgesPrefix c.edges capKind capOrig i).length := by
              simp [houtPV_len, dropPV]; wr_omega
            rw [show emitCellEdgesPrefix c.edges capKind capOrig (i + 1) =
                  let pref := emitCellEdgesPrefix c.edges capKind capOrig i
                  let e := c.edges.getD i 0
                  if capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2 then pref ++ [capOrig.getD e 0] else pref from rfl,
                show markCellEdgesList c.edges capKind capOrig inE0 (i + 1) =
                  let acc := markCellEdgesList c.edges capKind capOrig inE0 i
                  let e := c.edges.getD i 0
                  if capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2 then acc.set (capOrig.getD e 0) 1 else acc from rfl]
            dsimp only
            rw [List.getD_eq_getElem c.edges 0 hhi, List.getD_eq_getElem capKind 0 (by wr_omega)]
            sep_step; rw [he_get] at he; subst he
            sep_step; subst hkd
            sep_step -- keepE := 0
            sep_step with hkd0
            · -- `kd = 0`:
              have hcondE : capKind[c.edges[i]'(by wr_omega)]'(by wr_omega) = 0 ∨
                  capKind[c.edges[i]'(by wr_omega)]'(by wr_omega) = 2 := Or.inl hkd0
              have heG_lt : capOrig[c.edges[i]'(by wr_omega)]'(by wr_omega) < inE0.length := by
                rw [← List.getD_eq_getElem capOrig 0 (by wr_omega)]
                exact he_good.2 (by rw [List.getD_eq_getElem capKind 0 (by wr_omega)]; exact hcondE)
              rw [ite_eq_left hcondE, ite_eq_left hcondE, List.getD_eq_getElem capOrig 0 (by wr_omega)]
              have hset_e : (outPV ++ [eLenSlot] ++ emitCellEdgesPrefix c.edges capKind capOrig i ++
                    outTail.drop (dropPV + 1 + (emitCellEdgesPrefix c.edges capKind capOrig i).length)).set
                  (outPref.length + dropPV + 1 + (emitCellEdgesPrefix c.edges capKind capOrig i).length)
                  (capOrig[c.edges[i]'(by wr_omega)]'(by wr_omega)) =
                outPV ++ [eLenSlot] ++ (emitCellEdgesPrefix c.edges capKind capOrig i ++
                  [capOrig[c.edges[i]'(by wr_omega)]'(by wr_omega)]) ++
                outTail.drop (dropPV + 1 + (emitCellEdgesPrefix c.edges capKind capOrig i ++
                  [capOrig[c.edges[i]'(by wr_omega)]'(by wr_omega)]).length) := by
                rw [list_set_append_drop (by wr_omega) hlen_e, List.length_append, List.length_singleton,
                  show dropPV + 1 + (emitCellEdgesPrefix c.edges capKind capOrig i).length + 1 =
                    dropPV + 1 + ((emitCellEdgesPrefix c.edges capKind capOrig i).length + 1) by wr_omega]
                simp only [List.append_assoc]
              sep_run
            · sep_step -- nop (`if kd == 0` false)
              sep_step with hkd2
              · -- `kd = 2`:
                have hcondE : capKind[c.edges[i]'(by wr_omega)]'(by wr_omega) = 0 ∨
                    capKind[c.edges[i]'(by wr_omega)]'(by wr_omega) = 2 := Or.inr hkd2
                have heG_lt : capOrig[c.edges[i]'(by wr_omega)]'(by wr_omega) < inE0.length := by
                  rw [← List.getD_eq_getElem capOrig 0 (by wr_omega)]
                  exact he_good.2 (by rw [List.getD_eq_getElem capKind 0 (by wr_omega)]; exact hcondE)
                rw [ite_eq_left hcondE, ite_eq_left hcondE, List.getD_eq_getElem capOrig 0 (by wr_omega)]
                have hset_e : (outPV ++ [eLenSlot] ++ emitCellEdgesPrefix c.edges capKind capOrig i ++
                      outTail.drop (dropPV + 1 + (emitCellEdgesPrefix c.edges capKind capOrig i).length)).set
                    (outPref.length + dropPV + 1 + (emitCellEdgesPrefix c.edges capKind capOrig i).length)
                    (capOrig[c.edges[i]'(by wr_omega)]'(by wr_omega)) =
                  outPV ++ [eLenSlot] ++ (emitCellEdgesPrefix c.edges capKind capOrig i ++
                    [capOrig[c.edges[i]'(by wr_omega)]'(by wr_omega)]) ++
                  outTail.drop (dropPV + 1 + (emitCellEdgesPrefix c.edges capKind capOrig i ++
                    [capOrig[c.edges[i]'(by wr_omega)]'(by wr_omega)]).length) := by
                  rw [list_set_append_drop (by wr_omega) hlen_e, List.length_append, List.length_singleton,
                    show dropPV + 1 + (emitCellEdgesPrefix c.edges capKind capOrig i).length + 1 =
                      dropPV + 1 + ((emitCellEdgesPrefix c.edges capKind capOrig i).length + 1) by wr_omega]
                  simp only [List.append_assoc]
                sep_run
              · -- `kd ∉ {0, 2}`:
                have hcondE : ¬ (capKind[c.edges[i]'(by wr_omega)]'(by wr_omega) = 0 ∨
                    capKind[c.edges[i]'(by wr_omega)]'(by wr_omega) = 2) := by wr_omega
                rw [ite_eq_right hcondE, ite_eq_right hcondE]
                sep_run
          · -- Write `eCnt` at `eLenPos`, write `newFlag[cf]` at `outPos`, update `statePtr`!
            let esOut := (c.edges.filter fun e => decide (capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2)).map
              fun e => capOrig.getD e 0
            have hes_eq : emitCellEdgesPrefix c.edges capKind capOrig c.edges.length = esOut := by
              rw [emitCellEdgesPrefix_eq _ _ _ c.edges.length (le_refl _), List.take_length]
            rw [hes_eq]
            have hes_le : esOut.length ≤ c.edges.length := by
              simp only [esOut, List.length_map]; exact List.length_filter_le _ _
            have hset_eCnt : (outPV ++ [eLenSlot] ++ esOut ++ outTail.drop (dropPV + 1 + esOut.length)).set
                (outPref.length + dropPV) esOut.length =
                (outPV ++ encList esOut) ++ outTail.drop (dropPV + 1 + esOut.length) := by
              have hlen1 : outPV.length = outPref.length + dropPV := by simp [houtPV_len, dropPV]; wr_omega
              rw [List.append_assoc, List.append_assoc, List.set_append_right _ _ (by wr_omega),
                show outPref.length + dropPV - outPV.length = 0 by wr_omega]
              simp [encList, List.append_assoc]
            have hset_face : ((outPV ++ encList esOut) ++ outTail.drop (dropPV + 1 + esOut.length)).set
                (outPref.length + dropPV + 1 + esOut.length) (newFlag[c.face]'(by wr_omega)) =
                outPref ++
                  (Cell.mk (c.ports.map (toGNum nJ baseG)) (c.verts.map (toGNum nJ baseG)) esOut
                    (newFlag.getD c.face 0)).encode ++
                outTail.drop
                  (Cell.mk (c.ports.map (toGNum nJ baseG)) (c.verts.map (toGNum nJ baseG)) esOut
                    (newFlag.getD c.face 0)).encode.length := by
              have hlen2 : (outPV ++ encList esOut).length = outPref.length + dropPV + 1 + esOut.length := by
                simp [houtPV_len, dropPV, encList]; wr_omega
              rw [list_set_append_drop (by wr_omega) hlen2, List.getD_eq_getElem newFlag 0 (by wr_omega)]
              simp only [Cell.encode, outPV, outP, encList, List.append_assoc, List.length_append,
                List.length_cons, List.length_nil, List.length_map, dropPV]
              congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; wr_omega
            have hlen_c' : outPref.length + dropPV + 1 + esOut.length + 1 =
                outPref.length + (Cell.mk (c.ports.map (toGNum nJ baseG)) (c.verts.map (toGNum nJ baseG)) esOut
                  (newFlag.getD c.face 0)).encode.length := by
              simp [Cell.encode, encList, dropPV]; wr_omega
            sep_run
            · rw [hset_eCnt, hset_face]
            · subst outPos; simp only [List.set_cons_zero, List.set_cons_succ, hlen_c']; rfl
          · simp [emitCellEdgesPrefix]
          · simp [emitCellEdgesPrefix, dropPV]; wr_omega
    · -- `isSideOut[c.face] = 0`: skip cell!
      have hcond : ¬ (isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length) := by
        rw [List.getD_eq_getElem isSideOut 0 (by wr_omega)]; wr_omega
      dsimp only [lift_emitOneOrdCellSpec, Spec.withCost]
      unfold emitOrdCell; rw [ite_eq_right hcond]; dsimp only
      sep_run
  · -- `c.ports.length = 0`: skip cell!
    have hcond : ¬ (isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length) := by wr_omega
    dsimp only [lift_emitOneOrdCellSpec, Spec.withCost]
    unfold emitOrdCell; rw [ite_eq_right hcond]; dsimp only
    sep_run

/-- Loop over all `numCells` encoded cells at `pCells`, emitting all non-vortex cells via `emitOne`.
-/
wram_def lift_emitOrdCells (emitOne : ℕ)
    (pCells, numCells, isSideOut, newFlag, capKind, capOrig, nJ, baseG, inOutV, inOutE, outBuf, statePtr) {
  cur := 0
  for i in 0 .. numCells {
    cur := emitOne(pCells, cur, isSideOut, newFlag, capKind, capOrig, nJ, baseG, inOutV, inOutE, outBuf, statePtr)
    cur := cur
  }
  return cur
}

def lift_emitOrdCellsSpec (w : ℕ) :
    Spec (List Cell × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ ×
          List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (cells, isSideOut, newFlag, capKind, capOrig, nJ, baseG, inV0, inE0, outPref, outTail, F) args =>
    ⨆ (pCells : ℕ) (pSO : ℕ) (pNF : ℕ) (pK : ℕ) (pO : ℕ) (pInV : ℕ) (pInE : ℕ)
      (pOut : ℕ) (pSt : ℕ),
      ⌜args = [pCells, cells.length, pSO, pNF, pK, pO, nJ, baseG, pInV, pInE, pOut, pSt] ∧
        isSideOut.length = F ∧ newFlag.length = F ∧ capKind.length = capOrig.length ∧
        (cells.flatMap Cell.encode).length ≤ outTail.length ∧
        (∀ c ∈ cells, c.face < F) ∧
        (∀ c ∈ cells, isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length →
          (∀ v ∈ c.ports, (nJ ≤ v → baseG ≤ v) ∧ toGNum nJ baseG v < inV0.length) ∧
          (∀ v ∈ c.verts, (nJ ≤ v → baseG ≤ v) ∧ toGNum nJ baseG v < inV0.length) ∧
          (∀ e ∈ c.edges, e < capKind.length ∧
            ((capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2) → capOrig.getD e 0 < inE0.length))) ∧
        pCells + (cells.flatMap Cell.encode).length < 2 ^ w ∧
        pSO + F < 2 ^ w ∧ pNF + F < 2 ^ w ∧
        pK + capKind.length < 2 ^ w ∧ pO + capOrig.length < 2 ^ w ∧
        pInV + inV0.length < 2 ^ w ∧ pInE + inE0.length < 2 ^ w ∧
        pOut + (outPref ++ outTail).length < 2 ^ w ∧ pSt + 2 < 2 ^ w ∧
        cells.length + 1 < 2 ^ w ∧ nJ < 2 ^ w ∧ baseG < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pCells (cells.flatMap Cell.encode) *
      Assn.list pSO isSideOut * Assn.list pNF newFlag *
      Assn.list pK capKind * Assn.list pO capOrig *
      Assn.list pInV inV0 * Assn.list pInE inE0 *
      Assn.list pOut (outPref ++ outTail) *
      Assn.list pSt [0, outPref.length]
  post := fun (cells, isSideOut, newFlag, capKind, capOrig, nJ, baseG, inV0, inE0, outPref, outTail, _F) args ret =>
    ⨆ (pCells : ℕ) (pSO : ℕ) (pNF : ℕ) (pK : ℕ) (pO : ℕ) (pInV : ℕ) (pInE : ℕ)
      (pOut : ℕ) (pSt : ℕ),
      let st := emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG cells inV0 inE0
      let encOrd := st.1.flatMap Cell.encode
      ⌜args = [pCells, cells.length, pSO, pNF, pK, pO, nJ, baseG, pInV, pInE, pOut, pSt] ∧
        ret = (cells.flatMap Cell.encode).length⌝ *
      Assn.list pCells (cells.flatMap Cell.encode) *
      Assn.list pSO isSideOut * Assn.list pNF newFlag *
      Assn.list pK capKind * Assn.list pO capOrig *
      Assn.list pInV st.2.1 * Assn.list pInE st.2.2 *
      Assn.list pOut (outPref ++ encOrd ++ outTail.drop encOrd.length) *
      Assn.list pSt [st.1.length, outPref.length + encOrd.length]

theorem emitOrdCellsState_append (isSideOut newFlag capKind capOrig : List ℕ) (nJ baseG : ℕ)
    (cs1 cs2 : List Cell) (inV inE : List ℕ) :
    let s1 := emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG cs1 inV inE
    let s2 := emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG cs2 s1.2.1 s1.2.2
    emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG (cs1 ++ cs2) inV inE =
      (s1.1 ++ s2.1, s2.2.1, s2.2.2) := by
  induction cs1 generalizing inV inE with
  | nil => simp [emitOrdCellsState]
  | cons c cs ih =>
    simp only [List.cons_append]
    rw [show emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG (c :: (cs ++ cs2)) inV inE =
          let (accC, accV, accE) :=
            match emitOrdCell isSideOut newFlag capKind capOrig nJ baseG c with
            | some c' =>
              ([c'], markCellVertsList c.verts nJ baseG inV c.verts.length,
                markCellEdgesList c.edges capKind capOrig inE c.edges.length)
            | none => ([], inV, inE)
          let (restC, finV, finE) := emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG (cs ++ cs2) accV accE
          (accC ++ restC, finV, finE) from rfl,
        show emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG (c :: cs) inV inE =
          let (accC, accV, accE) :=
            match emitOrdCell isSideOut newFlag capKind capOrig nJ baseG c with
            | some c' =>
              ([c'], markCellVertsList c.verts nJ baseG inV c.verts.length,
                markCellEdgesList c.edges capKind capOrig inE c.edges.length)
            | none => ([], inV, inE)
          let (restC, finV, finE) := emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG cs accV accE
          (accC ++ restC, finV, finE) from rfl]
    dsimp only
    cases h : emitOrdCell isSideOut newFlag capKind capOrig nJ baseG c with
    | none => simpa [h] using ih inV inE
    | some c' =>
      have := ih (markCellVertsList c.verts nJ baseG inV c.verts.length)
        (markCellEdgesList c.edges capKind capOrig inE c.edges.length)
      rw [this]; simp

theorem emitOrdCellsState_len_le (isSideOut newFlag capKind capOrig : List ℕ) (nJ baseG : ℕ)
    (cs : List Cell) (inV inE : List ℕ) :
    let st := emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG cs inV inE
    st.1.length ≤ cs.length ∧
    (st.1.flatMap Cell.encode).length ≤ (cs.flatMap Cell.encode).length ∧
    st.2.1.length = inV.length ∧ st.2.2.length = inE.length := by
  induction cs generalizing inV inE with
  | nil => simp [emitOrdCellsState]
  | cons c cs ih =>
    unfold emitOrdCellsState; dsimp only
    cases h : emitOrdCell isSideOut newFlag capKind capOrig nJ baseG c with
    | none =>
      obtain ⟨h1, h2, h3, h4⟩ := ih inV inE
      refine ⟨by simp; wr_omega, ?_, h3, h4⟩
      simp only [List.nil_append, List.flatMap_cons, List.length_append]; wr_omega
    | some c' =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (markCellVertsList c.verts nJ baseG inV c.verts.length)
        (markCellEdgesList c.edges capKind capOrig inE c.edges.length)
      have hc'_le : c'.encode.length ≤ c.encode.length := by
        unfold emitOrdCell at h; split_ifs at h
        simp only [Option.some.injEq] at h; subst h
        simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil, List.length_map]
        have := List.length_filter_le (fun e => decide (capKind.getD e 0 = 0 ∨ capKind.getD e 0 = 2)) c.edges
        wr_omega
      refine ⟨by simp; wr_omega, ?_,
        h3.trans (markCellVertsList_length ..), h4.trans (markCellEdgesList_length ..)⟩
      simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.length_append]; wr_omega

theorem four_mul_length_le_flatMap_encode (cs : List Cell) :
    4 * cs.length ≤ (cs.flatMap Cell.encode).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc4 : 4 ≤ c.encode.length := by
      simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]; wr_omega
    simp only [List.length_cons, List.flatMap_cons, List.length_append]; wr_omega

set_option maxHeartbeats 600000 in
theorem lift_emitOrdCells_meets {w : ℕ} {prog : Program} {f fOne : ℕ}
    (hp : prog.procs[f]? = some (lift_emitOrdCells fOne))
    (hOne : Meets w prog fOne ((lift_emitOneOrdCellSpec w).withCost fun x _ => 130 * x.1.encode.length + 160)) :
    Meets w prog f ((lift_emitOrdCellsSpec w).withCost fun x _ =>
      185 * (x.1.flatMap Cell.encode).length + 40) := by
  sep_enter ⟨cells, isSideOut, newFlag, capKind, capOrig, nJ, baseG, inV0, inE0, outPref, outTail, F⟩
    with hsol hnfl hkeq houtFit hfaceB hgood hfitC hfitSO hfitNF hfitK hfitO hfitV hfitE hfitOut hfitSt
         hclFit hnJfit hbaseFit hw1
  have hcells_4 := four_mul_length_le_flatMap_encode cells
  sep_step -- cur := 0
  sep_for fun i =>
      let st := emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG (cells.take i) inV0 inE0
      let encOrd := st.1.flatMap Cell.encode
      ⟨[pCells, cells.length, pSO, pNF, pK, pO, nJ, baseG, pInV, pInE, pOut, pSt,
        ((cells.take i).flatMap Cell.encode).length, i],
       i ≤ cells.length,
       180 * ((cells.drop i).flatMap Cell.encode).length + 10,
       [Assn.list pCells (cells.flatMap Cell.encode), Assn.list pSO isSideOut, Assn.list pNF newFlag,
        Assn.list pK capKind, Assn.list pO capOrig,
        Assn.list pInV st.2.1, Assn.list pInE st.2.2,
        Assn.list pOut (outPref ++ encOrd ++ outTail.drop encOrd.length),
        Assn.list pSt [st.1.length, outPref.length + encOrd.length]]⟩
  · let c := cells[i]'hhi
    let preC := (cells.take i).flatMap Cell.encode
    let postC := (cells.drop (i + 1)).flatMap Cell.encode
    have hsplit_cells : cells.flatMap Cell.encode = preC ++ c.encode ++ postC := by
      have h1 : cells = cells.take i ++ [c] ++ cells.drop (i + 1) := by
        rw [← List.take_succ_eq_append_getElem hhi, List.take_append_drop]
      conv_lhs => rw [h1]
      simp [preC, postC, List.flatMap_append]
    have hdrop_split : (cells.drop i).flatMap Cell.encode = c.encode ++ postC := by
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons]
    have hc_ge4 : 4 ≤ c.encode.length := by
      simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]; wr_omega
    let st := emitOrdCellsState isSideOut newFlag capKind capOrig nJ baseG (cells.take i) inV0 inE0
    have hst_b := emitOrdCellsState_len_le isSideOut newFlag capKind capOrig nJ baseG (cells.take i) inV0 inE0
    have hst_enc_le : (st.1.flatMap Cell.encode).length ≤ ((cells.take i).flatMap Cell.encode).length := hst_b.2.1
    have hlen_pre_drop : (cells.take i).flatMap Cell.encode ++ (cells.drop i).flatMap Cell.encode =
        cells.flatMap Cell.encode := by rw [← List.flatMap_append, List.take_append_drop]
    have houtTail_rem : c.encode.length ≤ (outTail.drop (st.1.flatMap Cell.encode).length).length := by
      rw [List.length_drop]
      have h1 := congrArg List.length hlen_pre_drop
      have h2 := congrArg List.length hdrop_split
      rw [List.length_append] at h1 h2; wr_omega
    have hout_len_eq : outPref.length + (st.1.flatMap Cell.encode).length =
        (outPref ++ st.1.flatMap Cell.encode).length := (List.length_append ..).symm
    sep_apply (congrArg (Assn.list pCells) hsplit_cells)
    sep_apply (show Assn.list pSt [st.1.length, outPref.length + (st.1.flatMap Cell.encode).length] =
        Assn.list pSt [st.1.length, (outPref ++ st.1.flatMap Cell.encode).length] by rw [hout_len_eq])
    sep_step from
      (c, preC, postC, isSideOut, newFlag, capKind, capOrig, nJ, baseG,
        st.2.1, st.2.2, outPref ++ st.1.flatMap Cell.encode, outTail.drop (st.1.flatMap Cell.encode).length,
        st.1.length, F)
    · have htake1 : cells.take (i + 1) = cells.take i ++ [c] := List.take_succ_eq_append_getElem hhi
      have happ := emitOrdCellsState_append isSideOut newFlag capKind capOrig nJ baseG (cells.take i) [c] inV0 inE0
      have hcur'_eq : preC.length + c.encode.length = ((cells.take (i + 1)).flatMap Cell.encode).length := by
        rw [htake1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
      have hdrop_len : ((cells.drop i).flatMap Cell.encode).length =
          c.encode.length + ((cells.drop (i + 1)).flatMap Cell.encode).length := by
        rw [hdrop_split, List.length_append]
      sep_apply (congrArg (Assn.list pCells) hsplit_cells.symm)
      rw [htake1, happ]; dsimp only [emitOrdCellsState]
      cases h : emitOrdCell isSideOut newFlag capKind capOrig nJ baseG c with
      | none =>
        simp only [List.append_nil, List.flatMap_append, List.drop_zero,
          List.length_nil, Nat.add_zero]
        rw [hcur'_eq] at hcur; subst hcur
        sep_run
        simp only [List.length_append]; rfl
      | some c' =>
        simp only [List.append_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.length_append, List.drop_drop, List.append_assoc]
        rw [Nat.add_comm (st.1.flatMap Cell.encode).length c'.encode.length]
        rw [hcur'_eq] at hcur; subst hcur
        sep_run
        simp only [List.length_singleton]; congr 1; congr 1; wr_omega
    · exact hfaceB c (List.getElem_mem hhi)
    · intro hc; rw [hst_b.2.2.1, hst_b.2.2.2]; exact hgood c (List.getElem_mem hhi) hc
    · rw [← hsplit_cells]; exact hfitC
    · rw [hst_b.2.2.1]; exact hfitV
    · rw [hst_b.2.2.2]; exact hfitE
    · have h1 : st.1.length ≤ (cells.take i).length := hst_b.1
      rw [List.length_take] at h1; wr_omega
  · rw [List.take_length]; sep_run
  · simp only [List.take_zero, emitOrdCellsState, List.flatMap_nil, List.append_nil, List.length_nil, List.drop_zero]
  · simp only [List.drop_zero]; wr_omega

/-! ## Section 5: `lift_emitVortexCell` (`O(|D_algo| + G.n + G.m + 1)`) -/

/-- Pure filtered unmatched-indices prefix (`0..k-1` where `arr[j] == 0`). -/
def filterZeroPrefix (arr : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let pref := filterZeroPrefix arr k
    if arr.getD k 0 = 0 then pref ++ [k] else pref

theorem filterZeroPrefix_eq (arr : List ℕ) (n : ℕ) :
    filterZeroPrefix arr n = (List.range n).filter fun i => decide (arr.getD i 0 = 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold filterZeroPrefix; rw [ih, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases h0 : arr.getD n 0 = 0
    · rw [ite_eq_left h0, decide_eq_true h0]; rfl
    · rw [ite_eq_right h0, decide_eq_false h0]; simp

theorem filterZeroPrefix_length_le (arr : List ℕ) (n : ℕ) :
    (filterZeroPrefix arr n).length ≤ n := by
  rw [filterZeroPrefix_eq]; exact le_trans (List.length_filter_le _ _) (by simp)

/-- Emit `c_new_G.encode` into `outBuf` starting at `outPos`, returning the new `outPos`. -/
wram_def lift_emitVortexCell (pD, lenD, nJ, baseG, nG, mG, inOutV, inOutE, faceV, outBuf, outPos) {
  mem[outBuf + outPos] := lenD
  outPos := outPos + 1
  for i in 0 .. lenD {
    v := mem[pD + i]
    if v < nJ {
    } else {
      v := v - baseG
    }
    mem[outBuf + outPos] := v
    outPos := outPos + 1
    v := 0
  }
  vLenPos := outPos
  outPos := outPos + 1
  vCnt := 0
  for i in 0 .. lenD {
    v := mem[pD + i]
    if v < nJ {
    } else {
      v := v - baseG
    }
    mem[outBuf + outPos] := v
    outPos := outPos + 1
    vCnt := vCnt + 1
    v := 0
  }
  for v in 0 .. nG {
    if mem[inOutV + v] == 0 {
      mem[outBuf + outPos] := v
      outPos := outPos + 1
      vCnt := vCnt + 1
    }
  }
  mem[outBuf + vLenPos] := vCnt
  eLenPos := outPos
  outPos := outPos + 1
  eCnt := 0
  for e in 0 .. mG {
    if mem[inOutE + e] == 0 {
      mem[outBuf + outPos] := e
      outPos := outPos + 1
      eCnt := eCnt + 1
    }
  }
  mem[outBuf + eLenPos] := eCnt
  mem[outBuf + outPos] := faceV
  outPos := outPos + 1
  return outPos
}

def lift_emitVortexCellSpec (w : ℕ) :
    Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (D_algo, nJ, baseG, nG, mG, inOutV, inOutE, faceV, outPref, outTail) args =>
    ⨆ (pD : ℕ) (pInV : ℕ) (pInE : ℕ) (pOut : ℕ),
      ⌜args = [pD, D_algo.length, nJ, baseG, nG, mG, pInV, pInE, faceV, pOut, outPref.length] ∧
        inOutV.length = nG ∧ inOutE.length = mG ∧
        4 + 2 * D_algo.length + nG + mG ≤ outTail.length ∧
        (∀ v ∈ D_algo, nJ ≤ v → baseG ≤ v) ∧
        pD + D_algo.length < 2 ^ w ∧ pInV + nG < 2 ^ w ∧ pInE + mG < 2 ^ w ∧
        pOut + (outPref ++ outTail).length < 2 ^ w ∧
        D_algo.length + nG < 2 ^ w ∧ mG < 2 ^ w ∧ faceV < 2 ^ w ∧
        nJ < 2 ^ w ∧ baseG < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pD D_algo * Assn.list pInV inOutV * Assn.list pInE inOutE *
      Assn.list pOut (outPref ++ outTail)
  post := fun (D_algo, nJ, baseG, nG, mG, inOutV, inOutE, faceV, outPref, outTail) args ret =>
    ⨆ (pD : ℕ) (pInV : ℕ) (pInE : ℕ) (pOut : ℕ),
      let cV : Cell :=
        { ports := D_algo.map (toGNum nJ baseG)
          verts := D_algo.map (toGNum nJ baseG) ++ (List.range nG).filter fun v => decide (inOutV.getD v 0 = 0)
          edges := (List.range mG).filter fun e => decide (inOutE.getD e 0 = 0)
          face := faceV }
      ⌜args = [pD, D_algo.length, nJ, baseG, nG, mG, pInV, pInE, faceV, pOut, outPref.length] ∧
        ret = outPref.length + cV.encode.length⌝ *
      Assn.list pD D_algo * Assn.list pInV inOutV * Assn.list pInE inOutE *
      Assn.list pOut (outPref ++ cV.encode ++ outTail.drop cV.encode.length)

set_option maxHeartbeats 1200000 in
theorem lift_emitVortexCell_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_emitVortexCell) :
    Meets w prog f ((lift_emitVortexCellSpec w).withCost fun x _ =>
      160 * x.1.length + 70 * x.2.2.2.1 + 70 * x.2.2.2.2.1 + 180) := by
  sep_enter ⟨D_algo, nJ, baseG, nG, mG, inOutV, inOutE, faceV, outPref, outTail⟩
    with hVl hEl houtFit hDgood hfitD hfitV hfitE hfitOut hDnfit hmGfit hfaceFit hnJfit hbaseFit hw1
  -- Step 1: emit `ports = encList (D_algo.map toGNum)`
  sep_step -- mem[outBuf + outPos] := lenD
  sep_step; subst houtPos -- outPos := outPos + 1
  have hset_lenD : (outPref ++ outTail).set outPref.length D_algo.length =
      (outPref ++ [D_algo.length]) ++ outTail.drop 1 := by
    simpa [List.drop_zero] using list_set_append_drop (xs := outPref) (ys := outTail) (val := D_algo.length) (pos := outPref.length) (m := 0) (by wr_omega) rfl
  rw [hset_lenD]
  sep_for fun i =>
      let ps := (D_algo.take i).map (toGNum nJ baseG)
      ⟨[pD, D_algo.length, nJ, baseG, nG, mG, pInV, pInE, faceV, pOut, outPref.length + 1 + i,
        i, 0, 0, 0, 0, 0, 0],
       i ≤ D_algo.length, 55 * (D_algo.length - i) + 70 * D_algo.length + 60 * nG + 60 * mG + 120,
       [Assn.list pD D_algo, Assn.list pInV inOutV, Assn.list pInE inOutE,
        Assn.list pOut (outPref ++ [D_algo.length] ++ ps ++ outTail.drop (1 + i))]⟩
  · have hlen_p : (outPref ++ [D_algo.length] ++ (D_algo.take i).map (toGNum nJ baseG)).length =
        outPref.length + 1 + i := by simp [List.length_take]; wr_omega
    have hset_p : ∀ val,
        (outPref ++ [D_algo.length] ++ (D_algo.take i).map (toGNum nJ baseG) ++ outTail.drop (1 + i)).set
          (outPref.length + 1 + i) val =
        outPref ++ [D_algo.length] ++ ((D_algo.take i).map (toGNum nJ baseG) ++ [val]) ++ outTail.drop (1 + (i + 1)) := by
      intro val
      rw [list_set_append_drop (by wr_omega) hlen_p, show 1 + i + 1 = 1 + (i + 1) by wr_omega]
      simp only [List.append_assoc]
    have hmem : D_algo[i]'hhi ∈ D_algo := List.getElem_mem hhi
    sep_step
    sep_step with hv_lt
    · have htg : toGNum nJ baseG (D_algo[i]'hhi) = D_algo[i]'hhi := by
        unfold toGNum; rw [ite_eq_left hv_lt]
      sep_run
      rw [hset_p, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, htg]
    · have hbg := hDgood _ hmem (by wr_omega)
      have htg : toGNum nJ baseG (D_algo[i]'hhi) = D_algo[i]'hhi - baseG := by
        unfold toGNum; rw [ite_eq_right (by wr_omega)]
      sep_step with hv'; subst hv'
      sep_run
      rw [hset_p, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, htg]
  · -- Step 2: reserve `vLenPos`, copy mapped `D_algo`, then append `{v < nG | inOutV[v] == 0}`!
    rw [List.take_length]
    let outP := outPref ++ encList (D_algo.map (toGNum nJ baseG))
    have houtP_eq : outPref ++ [D_algo.length] ++ D_algo.map (toGNum nJ baseG) = outP := by
      simp [outP, encList, List.append_assoc]
    have houtP_len : outP.length = outPref.length + 1 + D_algo.length := by
      simp [outP, encList]; wr_omega
    rw [houtP_eq]
    let dropP := 1 + D_algo.length
    let vSlot := outTail.getD dropP 0
    have hsplit_vSlot : outP ++ outTail.drop dropP = (outP ++ [vSlot]) ++ outTail.drop (dropP + 1) := by
      have hlt : dropP < outTail.length := by wr_omega
      rw [show outTail.drop dropP = vSlot :: outTail.drop (dropP + 1) from by
            rw [show vSlot = outTail[dropP]'hlt from List.getD_eq_getElem outTail 0 hlt]
            exact List.drop_eq_getElem_cons hlt,
          ← List.singleton_append, ← List.append_assoc]
    rw [hsplit_vSlot]
    sep_step; subst hvLenPos
    sep_step; subst houtPos
    sep_step
    sep_for fun i =>
        let vs := (D_algo.take i).map (toGNum nJ baseG)
        ⟨[pD, D_algo.length, nJ, baseG, nG, mG, pInV, pInE, faceV, pOut,
          outPref.length + dropP + 1 + i, i, 0, outPref.length + dropP, i, 0, 0, 0],
         i ≤ D_algo.length, 55 * (D_algo.length - i) + 60 * nG + 60 * mG + 90,
         [Assn.list pD D_algo, Assn.list pInV inOutV, Assn.list pInE inOutE,
          Assn.list pOut (outP ++ [vSlot] ++ vs ++ outTail.drop (dropP + 1 + i))]⟩
    · have hlen_v : (outP ++ [vSlot] ++ (D_algo.take i).map (toGNum nJ baseG)).length =
          outPref.length + dropP + 1 + i := by simp [houtP_len, dropP, List.length_take]; wr_omega
      have hset_v : ∀ val,
          (outP ++ [vSlot] ++ (D_algo.take i).map (toGNum nJ baseG) ++ outTail.drop (dropP + 1 + i)).set
            (outPref.length + dropP + 1 + i) val =
          outP ++ [vSlot] ++ ((D_algo.take i).map (toGNum nJ baseG) ++ [val]) ++ outTail.drop (dropP + 1 + (i + 1)) := by
        intro val
        rw [list_set_append_drop (by wr_omega) hlen_v, show dropP + 1 + i + 1 = dropP + 1 + (i + 1) by wr_omega]
        simp only [List.append_assoc]
      have hmem : D_algo[i]'hhi ∈ D_algo := List.getElem_mem hhi
      sep_step
      sep_step with hv_lt
      · have htg : toGNum nJ baseG (D_algo[i]'hhi) = D_algo[i]'hhi := by
          unfold toGNum; rw [ite_eq_left hv_lt]
        sep_run
        rw [hset_v, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, htg]
      · have hbg := hDgood _ hmem (by wr_omega)
        have htg : toGNum nJ baseG (D_algo[i]'hhi) = D_algo[i]'hhi - baseG := by
          unfold toGNum; rw [ite_eq_right (by wr_omega)]
        sep_step with hv'; subst hv'
        sep_run
        rw [hset_v, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_singleton, htg]
    · -- Loop `for v in 0 .. nG`:
      rw [List.take_length]
      let outPD := outP ++ [vSlot] ++ D_algo.map (toGNum nJ baseG)
      have houtPD_len : outPD.length = outPref.length + dropP + 1 + D_algo.length := by
        simp [outPD, houtP_len, dropP]; wr_omega
      let dropPD := dropP + 1 + D_algo.length
      sep_for fun v =>
          let fv := filterZeroPrefix inOutV v
          ⟨[pD, D_algo.length, nJ, baseG, nG, mG, pInV, pInE, faceV, pOut,
            outPref.length + dropPD + fv.length, D_algo.length, v,
            outPref.length + dropP, D_algo.length + fv.length, 0, 0, 0],
           v ≤ nG, 45 * (nG - v) + 60 * mG + 50,
           [Assn.list pD D_algo, Assn.list pInV inOutV, Assn.list pInE inOutE,
            Assn.list pOut (outPD ++ fv ++ outTail.drop (dropPD + fv.length))]⟩
      · have hfv_le := filterZeroPrefix_length_le inOutV v
        have hlen_fv : (outPD ++ filterZeroPrefix inOutV v).length =
            outPref.length + dropPD + (filterZeroPrefix inOutV v).length := by
          simp [houtPD_len, dropPD]; wr_omega
        rw [show filterZeroPrefix inOutV (v + 1) =
              let pref := filterZeroPrefix inOutV v
              if inOutV.getD v 0 = 0 then pref ++ [v] else pref from rfl]
        dsimp only
        sep_step with hv0
        · rw [← List.getD_eq_getElem inOutV 0 (by wr_omega)] at hv0
          rw [ite_eq_left hv0]
          have hset_fv : (outPD ++ filterZeroPrefix inOutV v ++ outTail.drop (dropPD + (filterZeroPrefix inOutV v).length)).set
              (outPref.length + dropPD + (filterZeroPrefix inOutV v).length) v =
              outPD ++ (filterZeroPrefix inOutV v ++ [v]) ++
              outTail.drop (dropPD + (filterZeroPrefix inOutV v ++ [v]).length) := by
            rw [list_set_append_drop (by wr_omega) hlen_fv, List.length_append, List.length_singleton,
              show dropPD + (filterZeroPrefix inOutV v).length + 1 =
                dropPD + ((filterZeroPrefix inOutV v).length + 1) by wr_omega]
            simp only [List.append_assoc]
          sep_run
        · rw [← List.getD_eq_getElem inOutV 0 (by wr_omega)] at hv0
          rw [ite_eq_right hv0]; sep_run
      · -- Write `vCnt` at `vLenPos`, reserve `eLenPos`, loop `for e in 0 .. mG`, write `eCnt` & `faceV`!
        let fV := (List.range nG).filter fun v => decide (inOutV.getD v 0 = 0)
        have hfV_eq : filterZeroPrefix inOutV nG = fV := filterZeroPrefix_eq inOutV nG
        have hfV_le : fV.length ≤ nG := hfV_eq ▸ filterZeroPrefix_length_le inOutV nG
        rw [hfV_eq]
        let vertsV := D_algo.map (toGNum nJ baseG) ++ fV
        have hset_vCnt : (outPD ++ fV ++ outTail.drop (dropPD + fV.length)).set
            (outPref.length + dropP) (D_algo.length + fV.length) =
            (outP ++ encList vertsV) ++ outTail.drop (dropPD + fV.length) := by
          dsimp only [outPD]
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.set_append_right _ _ (by wr_omega),
            show outPref.length + dropP - outP.length = 0 by wr_omega]
          simp [vertsV, encList, List.append_assoc]
        sep_step -- mem[outBuf + vLenPos] := vCnt
        rw [hset_vCnt]
        let outPV := outP ++ encList vertsV
        have houtPV_len : outPV.length = outPref.length + dropPD + fV.length := by
          simp [outPV, houtP_len, vertsV, encList, dropPD, dropP]; wr_omega
        let dropPV := dropPD + fV.length
        let eSlot := outTail.getD dropPV 0
        have hsplit_eSlot : outPV ++ outTail.drop dropPV = (outPV ++ [eSlot]) ++ outTail.drop (dropPV + 1) := by
          have hlt : dropPV < outTail.length := by wr_omega
          rw [show outTail.drop dropPV = eSlot :: outTail.drop (dropPV + 1) from by
                rw [show eSlot = outTail[dropPV]'hlt from List.getD_eq_getElem outTail 0 hlt]
                exact List.drop_eq_getElem_cons hlt,
              ← List.singleton_append, ← List.append_assoc]
        rw [hsplit_eSlot]
        sep_step; subst heLenPos
        sep_step; subst houtPos
        sep_step
        sep_for fun e =>
            let fe := filterZeroPrefix inOutE e
            ⟨[pD, D_algo.length, nJ, baseG, nG, mG, pInV, pInE, faceV, pOut,
              outPref.length + dropPV + 1 + fe.length, D_algo.length, nG,
              outPref.length + dropP, D_algo.length + fV.length,
              outPref.length + dropPV, fe.length, e],
             e ≤ mG, 45 * (mG - e) + 20,
             [Assn.list pD D_algo, Assn.list pInV inOutV, Assn.list pInE inOutE,
              Assn.list pOut (outPV ++ [eSlot] ++ fe ++ outTail.drop (dropPV + 1 + fe.length))]⟩
        · have hfe_le := filterZeroPrefix_length_le inOutE e
          have hlen_fe : (outPV ++ [eSlot] ++ filterZeroPrefix inOutE e).length =
              outPref.length + dropPV + 1 + (filterZeroPrefix inOutE e).length := by
            simp [houtPV_len, dropPV]; wr_omega
          rw [show filterZeroPrefix inOutE (e + 1) =
                let pref := filterZeroPrefix inOutE e
                if inOutE.getD e 0 = 0 then pref ++ [e] else pref from rfl]
          dsimp only
          sep_step with he0
          · rw [← List.getD_eq_getElem inOutE 0 (by wr_omega)] at he0
            rw [ite_eq_left he0]
            have hset_fe : (outPV ++ [eSlot] ++ filterZeroPrefix inOutE e ++
                  outTail.drop (dropPV + 1 + (filterZeroPrefix inOutE e).length)).set
                (outPref.length + dropPV + 1 + (filterZeroPrefix inOutE e).length) e =
                outPV ++ [eSlot] ++ (filterZeroPrefix inOutE e ++ [e]) ++
                outTail.drop (dropPV + 1 + (filterZeroPrefix inOutE e ++ [e]).length) := by
              rw [list_set_append_drop (by wr_omega) hlen_fe, List.length_append, List.length_singleton,
                show dropPV + 1 + (filterZeroPrefix inOutE e).length + 1 =
                  dropPV + 1 + ((filterZeroPrefix inOutE e).length + 1) by wr_omega]
              simp only [List.append_assoc]
            sep_run
          · rw [← List.getD_eq_getElem inOutE 0 (by wr_omega)] at he0
            rw [ite_eq_right he0]; sep_run
        · -- Write `eCnt` at `eLenPos` and `faceV` at `outPos`!
          let fE := (List.range mG).filter fun e => decide (inOutE.getD e 0 = 0)
          have hfE_eq : filterZeroPrefix inOutE mG = fE := filterZeroPrefix_eq inOutE mG
          have hfE_le : fE.length ≤ mG := hfE_eq ▸ filterZeroPrefix_length_le inOutE mG
          rw [hfE_eq]
          let cV : Cell := { ports := D_algo.map (toGNum nJ baseG), verts := vertsV, edges := fE, face := faceV }
          have hcV_len : cV.encode.length = dropPV + 1 + fE.length + 1 := by
            simp [cV, Cell.encode, encList, vertsV, dropPV, dropPD, dropP]; wr_omega
          have hset_eCnt : (outPV ++ [eSlot] ++ fE ++ outTail.drop (dropPV + 1 + fE.length)).set
              (outPref.length + dropPV) fE.length =
              (outPV ++ encList fE) ++ outTail.drop (dropPV + 1 + fE.length) := by
            rw [List.append_assoc, List.append_assoc, List.set_append_right _ _ (by wr_omega),
              show outPref.length + dropPV - outPV.length = 0 by wr_omega]
            simp [encList, List.append_assoc]
          have hset_face : ((outPV ++ encList fE) ++ outTail.drop (dropPV + 1 + fE.length)).set
              (outPref.length + dropPV + 1 + fE.length) faceV =
              outPref ++ cV.encode ++ outTail.drop cV.encode.length := by
            have hlen_f : (outPV ++ encList fE).length = outPref.length + dropPV + 1 + fE.length := by
              simp [houtPV_len, dropPV, encList]; wr_omega
            rw [list_set_append_drop (by wr_omega) hlen_f, hcV_len]
            simp [cV, Cell.encode, outPV, outP, encList, List.append_assoc]
          have hret : outPref.length + dropPV + 1 + fE.length + 1 = outPref.length + cV.encode.length := by
            rw [hcV_len]; wr_omega
          sep_run
          rw [hset_eCnt, hset_face]
        · simp [filterZeroPrefix]
        · simp [filterZeroPrefix, dropPV]; wr_omega
      · simp only [outPD, dropPD, filterZeroPrefix, List.append_nil, List.length_nil, Nat.add_zero,
          List.append_assoc, List.singleton_append]
      · simp [filterZeroPrefix, dropPD]; wr_omega

end

end MinorDecomp
