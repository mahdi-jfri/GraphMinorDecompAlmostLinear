module

public import MinorDecomp.Wall.Claim13ASpiderModel
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax

/-!
# Low-Level Word-RAM Primitives for the Claim 13.A Spider Forest

This file implements and verifies the reusable linear- and small-parameter-time array primitives
used by `Claim13ASpiderAlgo.lean` and `Claim13AAlgo.lean`:

1. `zeroArr` (`O(len)`): fills `p[0 .. len - 1]` with `0` (converting `Assn.block p len` into
   `Assn.list p (List.replicate len 0)`).
2. `paintMask` (`O(n)`): for every `v < n` with `mask[v] ≠ 0`, writes `dst[v] := val`.
3. `copySlice` (`O(len)`): copies `src[slo .. slo + len - 1]` to `dst[dlo .. dlo + len - 1]`.
4. `copyWithin` and `copyWithinRev` (`O(len)`): copies a non-overlapping slice inside one array
   `buf` forward or in reverse (`buf[slo .. slo + len - 1]` → `buf[dlo .. dlo + len - 1]`),
   avoiding any `Assn.list` splitting on the ray pool `rayBuf`.
5. `markOffWallSlice` (`O(len)`): marks off-wall vertices (`mW[v] == 0`) from `buf[lo .. lo + len - 1]`
   into `mF`.
6. `findInSlice` (`O(len)`): linear scan for the first index `k < len` with `buf[lo + k] == y`.
7. `spiderCoversSkip` (`O(deg)`): tests whether a spider row in `leafTbl` covers subwall `i`
   (using `inId` and `subId`), optionally skipping one leaf slot `skip` (pass `skip = deg` for no skip).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

/-! ## 1. `zeroArr`: zero out an arbitrary `Assn.block p len` -/

wram_def zeroArr (p, len) {
  for i in 0 .. len {
    mem[p + i] := 0
  }
  return 0
}

def zeroArrSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (len, L) args =>
    ⨆ p : ℕ, ⌜args = [p, len] ∧ L.length = len ∧ p + len < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list p L
  post := fun (len, _L) args r =>
    ⨆ p : ℕ, ⌜args = [p, len] ∧ r = 0⌝ * Assn.list p (List.replicate len 0)

private def zeroPrefix (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | k + 1 => (zeroPrefix L k).set k 0

private lemma length_zeroPrefix (L : List ℕ) (k : ℕ) : (zeroPrefix L k).length = L.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zeroPrefix, ih]

private lemma zeroPrefix_getElem_lt {L : List ℕ} {k i : ℕ} (hi : i < k) (hL : k ≤ L.length) :
    (zeroPrefix L k)[i]'(by rw [length_zeroPrefix]; wr_omega) = 0 := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    simp only [zeroPrefix]
    by_cases hik : i = k
    · subst hik; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hik)]; exact ih (by wr_omega) (by wr_omega)

private lemma zeroPrefix_eq_replicate {L : List ℕ} :
    zeroPrefix L L.length = List.replicate L.length 0 := by
  apply List.ext_getElem
  · rw [length_zeroPrefix, List.length_replicate]
  · intro i hi1 _
    rw [length_zeroPrefix] at hi1
    rw [zeroPrefix_getElem_lt hi1 le_rfl, List.getElem_replicate]

theorem zeroArr_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some zeroArr) :
    Meets w prog f ((zeroArrSpec w).withCost fun (len, _) _ => 40 * len + 35) := by
  sep_enter ⟨len, L⟩ with hLlen hfit hw1
  sep_for (fun i =>
    ⟨[p, len, i], i ≤ len, 25 * (len - i) + 10, [Assn.list p (zeroPrefix L i)]⟩)
  · have hlen_i : (zeroPrefix L i).length = len := by rw [length_zeroPrefix, hLlen]
    sep_run
  · have hfin : zeroPrefix L len = List.replicate len 0 := by
      rw [← hLlen]; exact zeroPrefix_eq_replicate
    rw [hfin]
    sep_run

/-! ## 2. `paintMask`: set `dst[v] := val` wherever `mask[v] ≠ 0` -/

wram_def paintMask (n, mask, dst, val) {
  for v in 0 .. n {
    if mem[mask + v] {
      mem[dst + v] := val
    }
  }
  return 0
}

def paintMaskPrefix (M D : List ℕ) (val : ℕ) : ℕ → List ℕ
  | 0 => D
  | k + 1 =>
    let D' := paintMaskPrefix M D val k
    if M.getD k 0 ≠ 0 then D'.set k val else D'

lemma length_paintMaskPrefix (M D : List ℕ) (val k : ℕ) :
    (paintMaskPrefix M D val k).length = D.length := by
  induction k with
  | zero => rfl
  | succ k ih => unfold paintMaskPrefix; dsimp only; split_ifs <;> simp [ih]

lemma getD_paintMaskPrefix (M D : List ℕ) (val k v : ℕ) (hv : v < D.length) :
    (paintMaskPrefix M D val k).getD v 0 =
      if v < k ∧ M.getD v 0 ≠ 0 then val else D.getD v 0 := by
  induction k with
  | zero => simp [paintMaskPrefix]
  | succ k ih =>
    have hlen := length_paintMaskPrefix M D val k
    unfold paintMaskPrefix; dsimp only
    by_cases hM : M.getD k 0 = 0
    · have hM' : ¬ M.getD k 0 ≠ 0 := not_not.mpr hM
      rw [ite_eq_right_iff.mpr (fun h => (hM' h).elim), ih]
      by_cases hvk : v = k
      · subst hvk
        rw [ite_eq_right_iff.mpr (fun h => by wr_omega),
          ite_eq_right_iff.mpr (fun h => (hM' h.2).elim)]
      · by_cases hlt : v < k
        · simp [hlt, show v < k + 1 by wr_omega]
        · simp [hlt, show ¬ v < k + 1 by wr_omega]
    · rw [ite_eq_left_iff.mpr (fun h => (h hM).elim)]
      by_cases hvk : v = k
      · subst hvk
        rw [getD_set_self (by wr_omega),
          ite_eq_left_iff.mpr (fun h => (h ⟨Nat.lt_succ_self _, hM⟩).elim)]
      · rw [getD_set_ne hvk, ih]
        by_cases hlt : v < k
        · simp [hlt, show v < k + 1 by wr_omega]
        · simp [hlt, show ¬ v < k + 1 by wr_omega]

def paintMaskSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, M, D, val) args =>
    ⨆ (pM : ℕ) (pD : ℕ),
      ⌜args = [n, pM, pD, val] ∧ M.length = n ∧ D.length = n ∧
        pM + n < 2 ^ w ∧ pD + n < 2 ^ w ∧ val < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pM M * Assn.list pD D
  post := fun (n, M, D, val) args r =>
    ⨆ (pM : ℕ) (pD : ℕ),
      ⌜args = [n, pM, pD, val] ∧ r = 0⌝ *
      Assn.list pM M * Assn.list pD (paintMaskPrefix M D val n)

theorem paintMask_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some paintMask) :
    Meets w prog f ((paintMaskSpec w).withCost fun (n, _, _, _) _ => 55 * n + 35) := by
  sep_enter ⟨n, M, D, val⟩ with hMlen hDlen hmfit hdfit hvfit hw1
  sep_for (fun v =>
    ⟨[n, pM, pD, val, v], v ≤ n, 40 * (n - v) + 10,
      [Assn.list pM M, Assn.list pD (paintMaskPrefix M D val v)]⟩)
  · have hlen := length_paintMaskPrefix M D val v
    have hget : M[v]'(by wr_omega) = M.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- if mem[mask + v]
    · have hM : M.getD v 0 ≠ 0 := by rw [← hget]; exact hcond
      have hnext : paintMaskPrefix M D val (v + 1) = (paintMaskPrefix M D val v).set v val := by
        simp only [paintMaskPrefix, hM, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [hnext]; sep_run
    · have hM : M.getD v 0 = 0 := by rw [← hget]; exact hcond
      have hnext : paintMaskPrefix M D val (v + 1) = paintMaskPrefix M D val v := by
        simp only [paintMaskPrefix, hM, ↓reduceIte, ne_eq, not_true_eq_false]
      rw [hnext]; sep_run
  · sep_run

/-! ## 3. `copySlice`: copy `src[slo .. slo + len - 1]` into `dst[dlo .. dlo + len - 1]` -/

wram_def copySlice (src, slo, len, dst, dlo) {
  v := 0
  for k in 0 .. len {
    v := mem[src + slo + k]
    mem[dst + dlo + k] := v
  }
  return 0
}

def copySlicePrefix (S D : List ℕ) (slo dlo : ℕ) : ℕ → List ℕ
  | 0 => D
  | k + 1 => (copySlicePrefix S D slo dlo k).set (dlo + k) (S.getD (slo + k) 0)

lemma length_copySlicePrefix (S D : List ℕ) (slo dlo k : ℕ) :
    (copySlicePrefix S D slo dlo k).length = D.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [copySlicePrefix, ih]

lemma getD_copySlicePrefix (S D : List ℕ) (slo dlo k idx : ℕ) (hD : dlo + k ≤ D.length) :
    (copySlicePrefix S D slo dlo k).getD idx 0 =
      if dlo ≤ idx ∧ idx < dlo + k then S.getD (slo + (idx - dlo)) 0 else D.getD idx 0 := by
  induction k with
  | zero => simp [copySlicePrefix]
  | succ k ih =>
    have hlen := length_copySlicePrefix S D slo dlo k
    simp only [copySlicePrefix]
    by_cases heq : idx = dlo + k
    · subst heq
      rw [getD_set_self (by wr_omega)]
      have hsub : dlo + k - dlo = k := by wr_omega
      simp [hsub]
    · rw [getD_set_ne heq, ih (by wr_omega)]
      by_cases h1 : dlo ≤ idx ∧ idx < dlo + k
      · simp [h1.1, h1.2, show idx < dlo + (k + 1) by wr_omega]
      · have h2 : ¬ (dlo ≤ idx ∧ idx < dlo + (k + 1)) := by wr_omega
        simp [h1, h2]

def copySliceSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (S, D, slo, len, dlo) args =>
    ⨆ (pS : ℕ) (pD : ℕ),
      ⌜args = [pS, slo, len, pD, dlo] ∧
        slo + len ≤ S.length ∧ dlo + len ≤ D.length ∧
        pS + S.length < 2 ^ w ∧ pD + D.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pS S * Assn.list pD D
  post := fun (S, D, slo, len, dlo) args r =>
    ⨆ (pS : ℕ) (pD : ℕ),
      ⌜args = [pS, slo, len, pD, dlo] ∧ r = 0⌝ *
      Assn.list pS S * Assn.list pD (copySlicePrefix S D slo dlo len)

theorem copySlice_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some copySlice) :
    Meets w prog f ((copySliceSpec w).withCost fun (_, _, _, len, _) _ => 55 * len + 40) := by
  sep_enter ⟨S, D, slo, len, dlo⟩ with hSlen hDlen hsfit hdfit hw1
  sep_step -- v := 0
  sep_for (fun k v_t =>
    ⟨[pS, slo, len, pD, dlo, v_t, k], k ≤ len, 40 * (len - k) + 10,
      [Assn.list pS S, Assn.list pD (copySlicePrefix S D slo dlo k)]⟩) with v_t
  · have hlen := length_copySlicePrefix S D slo dlo k
    have hget : S[slo + k]'(by wr_omega) = S.getD (slo + k) 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- v := mem[src + slo + k]
    rw [hget] at hv; subst hv
    sep_step -- mem[dst + dlo + k] := v
  · sep_run

/-! ## 4. `copyWithin` & `copyWithinRev`: non-overlapping in-buffer forward/reverse copy -/

wram_def copyWithin (buf, slo, len, dlo) {
  v := 0
  for k in 0 .. len {
    v := mem[buf + slo + k]
    mem[buf + dlo + k] := v
  }
  return 0
}

wram_def copyWithinRev (buf, slo, len, dlo) {
  v := 0
  for k in 0 .. len {
    v := mem[buf + slo + (len - 1 - k)]
    mem[buf + dlo + k] := v
  }
  return 0
}

def copyWithinRevPrefix (S D : List ℕ) (slo len dlo : ℕ) : ℕ → List ℕ
  | 0 => D
  | k + 1 => (copyWithinRevPrefix S D slo len dlo k).set (dlo + k) (S.getD (slo + (len - 1 - k)) 0)

lemma length_copyWithinRevPrefix (S D : List ℕ) (slo len dlo k : ℕ) :
    (copyWithinRevPrefix S D slo len dlo k).length = D.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [copyWithinRevPrefix, ih]

lemma getD_copyWithinRevPrefix (S D : List ℕ) (slo len dlo k idx : ℕ) (hD : dlo + k ≤ D.length) :
    (copyWithinRevPrefix S D slo len dlo k).getD idx 0 =
      if dlo ≤ idx ∧ idx < dlo + k then S.getD (slo + (len - 1 - (idx - dlo))) 0 else D.getD idx 0 := by
  induction k with
  | zero => simp [copyWithinRevPrefix]
  | succ k ih =>
    have hlen := length_copyWithinRevPrefix S D slo len dlo k
    simp only [copyWithinRevPrefix]
    by_cases heq : idx = dlo + k
    · subst heq
      rw [getD_set_self (by wr_omega)]
      have hsub : dlo + k - dlo = k := by wr_omega
      simp [hsub]
    · rw [getD_set_ne heq, ih (by wr_omega)]
      by_cases h1 : dlo ≤ idx ∧ idx < dlo + k
      · simp [h1.1, h1.2, show idx < dlo + (k + 1) by wr_omega]
      · have h2 : ¬ (dlo ≤ idx ∧ idx < dlo + (k + 1)) := by wr_omega
        simp [h1, h2]

def copyWithinSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (B, slo, len, dlo) args =>
    ⨆ pB : ℕ,
      ⌜args = [pB, slo, len, dlo] ∧
        slo + len ≤ B.length ∧ dlo + len ≤ B.length ∧
        (slo + len ≤ dlo ∨ dlo + len ≤ slo) ∧
        pB + B.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pB B
  post := fun (B, slo, len, dlo) args r =>
    ⨆ pB : ℕ,
      ⌜args = [pB, slo, len, dlo] ∧ r = 0⌝ *
      Assn.list pB (copySlicePrefix B B slo dlo len)

def copyWithinRevSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (B, slo, len, dlo) args =>
    ⨆ pB : ℕ,
      ⌜args = [pB, slo, len, dlo] ∧
        slo + len ≤ B.length ∧ dlo + len ≤ B.length ∧
        (slo + len ≤ dlo ∨ dlo + len ≤ slo) ∧
        pB + B.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pB B
  post := fun (B, slo, len, dlo) args r =>
    ⨆ pB : ℕ,
      ⌜args = [pB, slo, len, dlo] ∧ r = 0⌝ *
      Assn.list pB (copyWithinRevPrefix B B slo len dlo len)

theorem copyWithin_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some copyWithin) :
    Meets w prog f ((copyWithinSpec w).withCost fun (_, _, len, _) _ => 55 * len + 40) := by
  sep_enter ⟨B, slo, len, dlo⟩ with hSlen hDlen hdisj hbfit hw1
  sep_step -- v := 0
  sep_for (fun k v_t =>
    ⟨[pB, slo, len, dlo, v_t, k], k ≤ len, 40 * (len - k) + 10,
      [Assn.list pB (copySlicePrefix B B slo dlo k)]⟩) with v_t
  · have hlen := length_copySlicePrefix B B slo dlo k
    have hget : (copySlicePrefix B B slo dlo k)[slo + k]'(by wr_omega) = B.getD (slo + k) 0 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega), getD_copySlicePrefix B B slo dlo k (slo + k) (by wr_omega)]
      have hnot : ¬ (dlo ≤ slo + k ∧ slo + k < dlo + k) := by
        rcases hdisj with h1 | h2 <;> wr_omega
      exact ite_eq_right_iff.mpr (fun h => (hnot h).elim)
    sep_step -- v := mem[buf + slo + k]
    rw [hget] at hv; subst hv
    sep_step -- mem[buf + dlo + k] := v
  · sep_run

theorem copyWithinRev_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some copyWithinRev) :
    Meets w prog f ((copyWithinRevSpec w).withCost fun (_, _, len, _) _ => 65 * len + 40) := by
  sep_enter ⟨B, slo, len, dlo⟩ with hSlen hDlen hdisj hbfit hw1
  sep_step -- v := 0
  sep_for (fun k v_t =>
    ⟨[pB, slo, len, dlo, v_t, k], k ≤ len, 50 * (len - k) + 10,
      [Assn.list pB (copyWithinRevPrefix B B slo len dlo k)]⟩) with v_t
  · have hlen := length_copyWithinRevPrefix B B slo len dlo k
    have hget : (copyWithinRevPrefix B B slo len dlo k)[slo + (len - 1 - k)]'(by wr_omega) =
        B.getD (slo + (len - 1 - k)) 0 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega),
        getD_copyWithinRevPrefix B B slo len dlo k (slo + (len - 1 - k)) (by wr_omega)]
      have hnot : ¬ (dlo ≤ slo + (len - 1 - k) ∧ slo + (len - 1 - k) < dlo + k) := by
        rcases hdisj with h1 | h2 <;> wr_omega
      simp [hnot]
    sep_step -- v := mem[buf + slo + (len - 1 - k)]
    rw [hget] at hv; subst hv
    sep_step -- mem[buf + dlo + k] := v
  · sep_run

/-! ## 5. `markOffWallSlice`: mark off-wall vertices of `buf[lo .. lo + len - 1]` into `mF` -/

wram_def markOffWallSlice (mW, mF, buf, lo, len) {
  v := 0
  for k in 0 .. len {
    v := mem[buf + lo + k]
    if mem[mW + v] == 0 {
      mem[mF + v] := 1
    }
  }
  return 0
}

def markOffWallPrefix (M_W M_F B : List ℕ) (lo : ℕ) : ℕ → List ℕ
  | 0 => M_F
  | k + 1 =>
    let F' := markOffWallPrefix M_W M_F B lo k
    let v := B.getD (lo + k) 0
    if M_W.getD v 0 = 0 then F'.set v 1 else F'

lemma length_markOffWallPrefix (M_W M_F B : List ℕ) (lo k : ℕ) :
    (markOffWallPrefix M_W M_F B lo k).length = M_F.length := by
  induction k with
  | zero => rfl
  | succ k ih => unfold markOffWallPrefix; dsimp only; split_ifs <;> simp [ih]

lemma markSet_markOffWallPrefix {n : ℕ} {M_W M_F B : List ℕ} {lo k : ℕ}
    (hW : M_W.length = n) (hF : M_F.length = n)
    (hlt : ∀ t < k, B.getD (lo + t) 0 < n) :
    markSet (markOffWallPrefix M_W M_F B lo k) =
      markSet M_F ∪ {v | (∃ t < k, B.getD (lo + t) 0 = v) ∧ v ∉ markSet M_W} := by
  induction k with
  | zero => simp [markOffWallPrefix]
  | succ k ih =>
    have hlen := length_markOffWallPrefix M_W M_F B lo k
    have hvlt : B.getD (lo + k) 0 < n := hlt k (Nat.lt_succ_self k)
    have ih' := ih (fun t ht => hlt t (by wr_omega))
    unfold markOffWallPrefix; dsimp only
    split_ifs with hMW
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_cases hxv : x = B.getD (lo + k) 0
      · subst hxv
        have hnotW : B.getD (lo + k) 0 ∉ markSet M_W := fun h => h.2 hMW
        have hset : ((markOffWallPrefix M_W M_F B lo k).set (B.getD (lo + k) 0) 1).getD
            (B.getD (lo + k) 0) 0 = 1 :=
          getD_set_self (by rw [hlen, hF]; exact hvlt)
        simp only [markSet, Set.mem_ofPred_eq, List.length_set, hlen, hF, hset, ne_eq,
          one_ne_zero, not_false_eq_true, and_true, hvlt, true_iff]
        exact Or.inr ⟨⟨k, Nat.lt_succ_self k, rfl⟩, hnotW⟩
      · have hne_set : ((markOffWallPrefix M_W M_F B lo k).set (B.getD (lo + k) 0) 1).getD x 0 =
            (markOffWallPrefix M_W M_F B lo k).getD x 0 :=
          getD_set_ne hxv
        have hxih : x ∈ markSet (markOffWallPrefix M_W M_F B lo k) ↔
            x ∈ markSet M_F ∨ (∃ t < k, B.getD (lo + t) 0 = x) ∧ x ∉ markSet M_W := by
          have := Set.ext_iff.mp ih' x
          simpa only [Set.mem_union, Set.mem_ofPred_eq] using this
        have hmem_eq : x ∈ markSet ((markOffWallPrefix M_W M_F B lo k).set (B.getD (lo + k) 0) 1) ↔
            x ∈ markSet (markOffWallPrefix M_W M_F B lo k) := by
          simp only [markSet, Set.mem_ofPred_eq, List.length_set, hne_set]
        rw [hmem_eq, hxih]
        constructor
        · rintro (h | ⟨⟨t, ht, htx⟩, hnotW⟩)
          · exact Or.inl h
          · exact Or.inr ⟨⟨t, by wr_omega, htx⟩, hnotW⟩
        · rintro (h | ⟨⟨t, ht, htx⟩, hnotW⟩)
          · exact Or.inl h
          · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
            · exact Or.inr ⟨⟨t, ht', htx⟩, hnotW⟩
            · exact (hxv htx.symm).elim
    · rw [ih']
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (h | ⟨⟨t, ht, htx⟩, hnotW⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨t, by wr_omega, htx⟩, hnotW⟩
      · rintro (h | ⟨⟨t, ht, htx⟩, hnotW⟩)
        · exact Or.inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
          · exact Or.inr ⟨⟨t, ht', htx⟩, hnotW⟩
          · exact (hnotW ⟨by rw [← htx, hW]; exact hvlt, by rw [← htx]; exact hMW⟩).elim

def markOffWallSliceSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (n, M_W, M_F, B, lo, len) args =>
    ⨆ (pW : ℕ) (pF : ℕ) (pB : ℕ),
      ⌜args = [pW, pF, pB, lo, len] ∧
        M_W.length = n ∧ M_F.length = n ∧ lo + len ≤ B.length ∧
        (∀ t < len, B.getD (lo + t) 0 < n) ∧
        pW + n < 2 ^ w ∧ pF + n < 2 ^ w ∧ pB + B.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pW M_W * Assn.list pF M_F * Assn.list pB B
  post := fun (_n, M_W, M_F, B, lo, len) args r =>
    ⨆ (pW : ℕ) (pF : ℕ) (pB : ℕ),
      ⌜args = [pW, pF, pB, lo, len] ∧ r = 0⌝ *
      Assn.list pW M_W * Assn.list pF (markOffWallPrefix M_W M_F B lo len) * Assn.list pB B

theorem markOffWallSlice_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some markOffWallSlice) :
    Meets w prog f ((markOffWallSliceSpec w).withCost fun (_, _, _, _, _, len) _ => 65 * len + 40) := by
  sep_enter ⟨n, M_W, M_F, B, lo, len⟩ with hWlen hFlen hBlen hlt hwfit hffit hbfit hw1
  sep_step -- v := 0
  sep_for (fun k v_t =>
    ⟨[pW, pF, pB, lo, len, v_t, k], k ≤ len, 50 * (len - k) + 10,
      [Assn.list pW M_W, Assn.list pF (markOffWallPrefix M_W M_F B lo k), Assn.list pB B]⟩) with v_t
  · have hlen := length_markOffWallPrefix M_W M_F B lo k
    have hvlt : B.getD (lo + k) 0 < n := hlt k (by wr_omega)
    have hgetB : B[lo + k]'(by wr_omega) = B.getD (lo + k) 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetW : M_W[B.getD (lo + k) 0]'(by wr_omega) = M_W.getD (B.getD (lo + k) 0) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- v := mem[buf + lo + k]
    rw [hgetB] at hv; subst hv
    sep_step -- if mem[mW + v] == 0
    · have hW0 : M_W.getD (B.getD (lo + k) 0) 0 = 0 := by rw [← hgetW]; exact hcond
      have hnext : markOffWallPrefix M_W M_F B lo (k + 1) =
          (markOffWallPrefix M_W M_F B lo k).set (B.getD (lo + k) 0) 1 := by
        simp only [markOffWallPrefix, hW0, ↓reduceIte]
      rw [hnext]; sep_run
    · have hW1 : M_W.getD (B.getD (lo + k) 0) 0 ≠ 0 := by rw [← hgetW]; exact hcond
      have hnext : markOffWallPrefix M_W M_F B lo (k + 1) = markOffWallPrefix M_W M_F B lo k := by
        simp only [markOffWallPrefix, hW1, ↓reduceIte]
      rw [hnext]; sep_run
  · sep_run

/-! ## 6. `findInSlice`: find first index `k < len` with `buf[lo + k] == y`, or return `len` -/

wram_def findInSlice (buf, lo, len, y) {
  pos := len
  for k in 0 .. len {
    if pos == len {
      if mem[buf + lo + k] == y {
        pos := k
      }
    }
  }
  return pos
}

def findInSlicePrefix (B : List ℕ) (lo len y : ℕ) : ℕ → ℕ
  | 0 => len
  | k + 1 =>
    let p := findInSlicePrefix B lo len y k
    if p = len ∧ B.getD (lo + k) 0 = y then k else p

lemma findInSlicePrefix_props (B : List ℕ) (lo len y k : ℕ) (hk : k ≤ len) :
    (findInSlicePrefix B lo len y k = len ∧ ∀ t < k, B.getD (lo + t) 0 ≠ y) ∨
    (findInSlicePrefix B lo len y k < k ∧ B.getD (lo + findInSlicePrefix B lo len y k) 0 = y) := by
  induction k with
  | zero => left; exact ⟨rfl, fun _ ht => by wr_omega⟩
  | succ k ih =>
    simp only [findInSlicePrefix]
    rcases ih (by wr_omega) with ⟨hp, hnone⟩ | ⟨hlt, hhit⟩
    · split_ifs with hc
      · right; exact ⟨Nat.lt_succ_self k, hc.2⟩
      · left; refine ⟨hp, fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
        · exact hnone t ht'
        · exact fun heq => hc ⟨hp, heq⟩
    · have hne : findInSlicePrefix B lo len y k ≠ len := by wr_omega
      simp only [hne, false_and, ↓reduceIte]
      right; exact ⟨by wr_omega, hhit⟩

def findInSliceSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (B, lo, len, y) args =>
    ⨆ pB : ℕ,
      ⌜args = [pB, lo, len, y] ∧ lo + len ≤ B.length ∧ pB + B.length < 2 ^ w ∧
        y < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pB B
  post := fun (B, lo, len, y) args pos =>
    ⨆ pB : ℕ,
      ⌜args = [pB, lo, len, y] ∧ pos ≤ len ∧
        (pos < len → B.getD (lo + pos) 0 = y) ∧
        (pos = len → ∀ t < len, B.getD (lo + t) 0 ≠ y)⌝ *
      Assn.list pB B

theorem findInSlice_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some findInSlice) :
    Meets w prog f ((findInSliceSpec w).withCost fun (_, _, len, _) _ => 60 * len + 45) := by
  sep_enter ⟨B, lo, len, y⟩ with hBlen hbfit hyfit hw1
  sep_step -- pos := len
  sep_for (fun k =>
    ⟨[pB, lo, len, y, findInSlicePrefix B lo len y k, k], k ≤ len, 45 * (len - k) + 15,
      [Assn.list pB B]⟩)
  · have hget : B[lo + k]'(by wr_omega) = B.getD (lo + k) 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- if pos == len
    · sep_step -- if mem[buf + lo + k] == y
      · sep_step -- pos := k
        have h1 : findInSlicePrefix B lo len y k = len := by wr_omega
        have h2 : B.getD (lo + k) 0 = y := by rw [← hget]; exact hcond_1
        have hnext : findInSlicePrefix B lo len y (k + 1) = k := by
          simp only [findInSlicePrefix, h1, h2, and_self, ↓reduceIte]
        rw [hnext]
      · have h2 : B.getD (lo + k) 0 ≠ y := by rw [← hget]; exact hcond_1
        have hnext : findInSlicePrefix B lo len y (k + 1) = findInSlicePrefix B lo len y k := by
          simp only [findInSlicePrefix]
          exact ite_eq_right_iff.mpr (fun hc => (h2 hc.2).elim)
        rw [hnext]; sep_run
    · have h1 : findInSlicePrefix B lo len y k ≠ len := by wr_omega
      have hnext : findInSlicePrefix B lo len y (k + 1) = findInSlicePrefix B lo len y k := by
        simp only [findInSlicePrefix]
        exact ite_eq_right_iff.mpr (fun hc => (h1 hc.1).elim)
      rw [hnext]; sep_run
  · have hprops := findInSlicePrefix_props B lo len y len le_rfl
    have hle : findInSlicePrefix B lo len y len ≤ len := by
      rcases hprops with ⟨heq, _⟩ | ⟨hlt, _⟩ <;> wr_omega
    have hlt_imp : findInSlicePrefix B lo len y len < len →
        B.getD (lo + findInSlicePrefix B lo len y len) 0 = y := by
      intro hlt; rcases hprops with ⟨heq, _⟩ | ⟨_, hhit⟩
      · wr_omega
      · exact hhit
    have heq_imp : findInSlicePrefix B lo len y len = len →
        ∀ t < len, B.getD (lo + t) 0 ≠ y := by
      intro heq; rcases hprops with ⟨_, hnone⟩ | ⟨hlt, _⟩
      · exact hnone
      · wr_omega
    sep_run

/-! ## 7. `spiderCoversSkip`: test whether a leaf row covers subwall `i` (skipping index `sk`) -/

wram_def spiderCoversSkip (inId, subId, leafTbl, rowOff, deg, sk, i) {
  hasIn := 0
  hasOut := 0
  u := 0
  for q in 0 .. deg {
    if (q == sk) == 0 {
      u := mem[leafTbl + rowOff + q]
      if mem[inId + u] == i + 1 {
        hasIn := 1
      }
      if (mem[subId + u] == i + 1) == 0 {
        hasOut := 1
      }
    }
  }
  if hasIn {
    if hasOut {
      return 1
    } else {
      return 0
    }
  } else {
    return 0
  }
}

def spiderCovInPrefix (inId L : List ℕ) (rowOff sk i : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 =>
    if q ≠ sk ∧ inId.getD (L.getD (rowOff + q) 0) 0 = i + 1 then 1
    else spiderCovInPrefix inId L rowOff sk i q

def spiderCovOutPrefix (subId L : List ℕ) (rowOff sk i : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 =>
    if q ≠ sk ∧ subId.getD (L.getD (rowOff + q) 0) 0 ≠ i + 1 then 1
    else spiderCovOutPrefix subId L rowOff sk i q

lemma spiderCovInPrefix_eq_one_iff (inId L : List ℕ) (rowOff sk i k : ℕ) :
    spiderCovInPrefix inId L rowOff sk i k ≠ 0 ↔
      ∃ q < k, q ≠ sk ∧ inId.getD (L.getD (rowOff + q) 0) 0 = i + 1 := by
  induction k with
  | zero => simp [spiderCovInPrefix]
  | succ k ih =>
    simp only [spiderCovInPrefix]
    split_ifs with h
    · constructor
      · intro _; exact ⟨k, Nat.lt_succ_self k, h.1, h.2⟩
      · intro _; wr_omega
    · rw [ih]
      constructor
      · rintro ⟨q, hq, hne, heq⟩; exact ⟨q, by wr_omega, hne, heq⟩
      · rintro ⟨q, hq, hne, heq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · exact ⟨q, hq', hne, heq⟩
        · exact (h ⟨hne, heq⟩).elim

lemma spiderCovOutPrefix_eq_one_iff (subId L : List ℕ) (rowOff sk i k : ℕ) :
    spiderCovOutPrefix subId L rowOff sk i k ≠ 0 ↔
      ∃ q < k, q ≠ sk ∧ subId.getD (L.getD (rowOff + q) 0) 0 ≠ i + 1 := by
  induction k with
  | zero => simp [spiderCovOutPrefix]
  | succ k ih =>
    simp only [spiderCovOutPrefix]
    split_ifs with h
    · constructor
      · intro _; exact ⟨k, Nat.lt_succ_self k, h.1, h.2⟩
      · intro _; wr_omega
    · rw [ih]
      constructor
      · rintro ⟨q, hq, hne, heq⟩; exact ⟨q, by wr_omega, hne, heq⟩
      · rintro ⟨q, hq, hne, heq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · exact ⟨q, hq', hne, heq⟩
        · exact (h ⟨hne, heq⟩).elim

lemma spiderCovInPrefix_le_one (inId L : List ℕ) (rowOff sk i k : ℕ) :
    spiderCovInPrefix inId L rowOff sk i k ≤ 1 := by
  induction k with | zero => simp [spiderCovInPrefix] | succ k ih => simp only [spiderCovInPrefix]; split_ifs <;> wr_omega

lemma spiderCovOutPrefix_le_one (subId L : List ℕ) (rowOff sk i k : ℕ) :
    spiderCovOutPrefix subId L rowOff sk i k ≤ 1 := by
  induction k with | zero => simp [spiderCovOutPrefix] | succ k ih => simp only [spiderCovOutPrefix]; split_ifs <;> wr_omega

def spiderCoversSkipSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, inId, subId, L, rowOff, deg, sk, i) args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pL : ℕ),
      ⌜args = [pIn, pSub, pL, rowOff, deg, sk, i] ∧
        inId.length = n ∧ subId.length = n ∧ rowOff + deg ≤ L.length ∧
        (∀ q < deg, L.getD (rowOff + q) 0 < n) ∧
        pIn + n < 2 ^ w ∧ pSub + n < 2 ^ w ∧ pL + L.length < 2 ^ w ∧
        sk < 2 ^ w ∧ i + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pL L
  post := fun (_n, inId, subId, L, rowOff, deg, sk, i) args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pL : ℕ),
      ⌜args = [pIn, pSub, pL, rowOff, deg, sk, i] ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 ↔
          (∃ q < deg, q ≠ sk ∧ inId.getD (L.getD (rowOff + q) 0) 0 = i + 1) ∧
          (∃ q < deg, q ≠ sk ∧ subId.getD (L.getD (rowOff + q) 0) 0 ≠ i + 1))⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pL L

theorem spiderCoversSkip_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some spiderCoversSkip) :
    Meets w prog f ((spiderCoversSkipSpec w).withCost fun (_, _, _, _, _, deg, _, _) _ => 85 * deg + 55) := by
  sep_enter ⟨n, inId, subId, L, rowOff, deg, sk, i⟩ with
    hInLen hSubLen hLlen hlt hinfit hsubfit hlfit hskfit hifit hw1
  sep_step -- hasIn := 0
  sep_step -- hasOut := 0
  sep_step -- u := 0
  sep_for (fun q u_t =>
    ⟨[pIn, pSub, pL, rowOff, deg, sk, i,
      spiderCovInPrefix inId L rowOff sk i q,
      spiderCovOutPrefix subId L rowOff sk i q, u_t, q],
      q ≤ deg, 65 * (deg - q) + 20,
      [Assn.list pIn inId, Assn.list pSub subId, Assn.list pL L]⟩) with u_t
  · have hult : L.getD (rowOff + q) 0 < n := hlt q (by wr_omega)
    have hgetL : L[rowOff + q]'(by wr_omega) = L.getD (rowOff + q) 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetIn : inId[L.getD (rowOff + q) 0]'(by wr_omega) = inId.getD (L.getD (rowOff + q) 0) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetSub : subId[L.getD (rowOff + q) 0]'(by wr_omega) = subId.getD (L.getD (rowOff + q) 0) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hle1 := spiderCovInPrefix_le_one inId L rowOff sk i q
    have hle2 := spiderCovOutPrefix_le_one subId L rowOff sk i q
    sep_step -- if (q == sk) == 0
    · have hqne : q ≠ sk := by intro heq; simp [heq] at hcond
      sep_step -- u := mem[leafTbl + rowOff + q]
      rw [hgetL] at hu; subst hu
      sep_step -- if mem[inId + u] == i + 1
      · have hInEq : inId.getD (L.getD (rowOff + q) 0) 0 = i + 1 := by rw [← hgetIn]; exact hcond_1
        have hnIn : spiderCovInPrefix inId L rowOff sk i (q + 1) = 1 := by
          simp only [spiderCovInPrefix, hqne, hInEq, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        sep_step -- hasIn := 1
        sep_step -- if (mem[subId + u] == i + 1) == 0
        · have hSubNe : subId.getD (L.getD (rowOff + q) 0) 0 ≠ i + 1 := by
            intro heq; rw [← hgetSub] at heq; rw [ite_eq_left_iff.mpr (fun h => (h heq).elim)] at hcond_2
            exact one_ne_zero hcond_2
          have hnOut : spiderCovOutPrefix subId L rowOff sk i (q + 1) = 1 := by
            simp only [spiderCovOutPrefix, hqne, hSubNe, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          rw [hnIn, hnOut]; sep_run
        · have hSubEq : subId.getD (L.getD (rowOff + q) 0) 0 = i + 1 := by
            rw [← hgetSub]; by_contra hne
            rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)] at hcond_2
            exact hcond_2 rfl
          have hnOut : spiderCovOutPrefix subId L rowOff sk i (q + 1) =
              spiderCovOutPrefix subId L rowOff sk i q := by
            simp only [spiderCovOutPrefix, hSubEq, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          rw [hnIn, hnOut]; sep_run
      · have hInNe : inId.getD (L.getD (rowOff + q) 0) 0 ≠ i + 1 := by rw [← hgetIn]; exact hcond_1
        have hnIn : spiderCovInPrefix inId L rowOff sk i (q + 1) =
            spiderCovInPrefix inId L rowOff sk i q := by
          simp only [spiderCovInPrefix, hInNe, and_false, ↓reduceIte]
        sep_step -- skip
        sep_step -- if (mem[subId + u] == i + 1) == 0
        · have hSubNe : subId.getD (L.getD (rowOff + q) 0) 0 ≠ i + 1 := by
            intro heq; rw [← hgetSub] at heq; rw [ite_eq_left_iff.mpr (fun h => (h heq).elim)] at hcond_2
            exact one_ne_zero hcond_2
          have hnOut : spiderCovOutPrefix subId L rowOff sk i (q + 1) = 1 := by
            simp only [spiderCovOutPrefix, hqne, hSubNe, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          rw [hnIn, hnOut]; sep_run
        · have hSubEq : subId.getD (L.getD (rowOff + q) 0) 0 = i + 1 := by
            rw [← hgetSub]; by_contra hne
            rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)] at hcond_2
            exact hcond_2 rfl
          have hnOut : spiderCovOutPrefix subId L rowOff sk i (q + 1) =
              spiderCovOutPrefix subId L rowOff sk i q := by
            simp only [spiderCovOutPrefix, hSubEq, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          rw [hnIn, hnOut]; sep_run
    · have hqeq : q = sk := by by_contra hne; simp [hne] at hcond
      have hnIn : spiderCovInPrefix inId L rowOff sk i (q + 1) =
          spiderCovInPrefix inId L rowOff sk i q := by
        simp only [spiderCovInPrefix, hqeq, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      have hnOut : spiderCovOutPrefix subId L rowOff sk i (q + 1) =
          spiderCovOutPrefix subId L rowOff sk i q := by
        simp only [spiderCovOutPrefix, hqeq, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      rw [hnIn, hnOut]; sep_run
  · have hiff1 := spiderCovInPrefix_eq_one_iff inId L rowOff sk i deg
    have hiff2 := spiderCovOutPrefix_eq_one_iff subId L rowOff sk i deg
    sep_step -- if hasIn
    · sep_step -- if hasOut
      · sep_run
        exact ⟨fun _ => ⟨hiff1.mp hcond, hiff2.mp hcond_1⟩, fun _ => rfl⟩
      · sep_run
        exact ⟨fun h => by wr_omega, fun ⟨_, h2⟩ => (hiff2.mpr h2 hcond_1).elim⟩
    · sep_run
      exact ⟨fun h => by wr_omega, fun ⟨h1, _⟩ => (hiff1.mpr h1 hcond).elim⟩

end MinorDecomp.Wall
