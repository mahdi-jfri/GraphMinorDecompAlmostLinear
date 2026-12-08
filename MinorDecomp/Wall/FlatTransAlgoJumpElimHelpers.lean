module

public import MinorDecomp.Wall.FlatTransAlgoJumpElimMath
public import MinorDecomp.Wall.FlatTransAlgoPathHeader
public import MinorDecomp.Wall.FlatTransAlgoLabelSlice
public import MinorDecomp.Wall.FlatTransAlgoTransactionContacts
public import MinorDecomp.Wall.FlatTransAlgoMaskPrefix
public import WordRAM.Std.Array
import MinorDecomp.Wall.FlatTransAlgoOrientEncoded
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time Word-RAM helpers for two-pass jump elimination

This file implements and verifies the small linear-time array helpers invoked by
`flatJumpElim` (`MinorDecomp/Wall/FlatTransAlgoJumpElimProg.lean`):
1. `flatLiftMaskProc`: lifts a cut mask from `inducedGraph` vertices via `origV`.
2. `flatDiffMaskProc`: computes `a \ b` on `n`-word vertex mark arrays.
3. `flatUnionMaskProc`: computes `a ∪ b` on `n`-word vertex mark arrays.
4. `flatSurvColMapProc`: renumbers unblocked columns into `1 .. w_sub`, returning `w_sub`.
5. `flatRemapLabelsProc`: remaps vertex column labels through `colMap`.
6. `flatUnblockedVertMaskProc`: marks vertices of `H₃` belonging to unblocked Pass-1 columns.
7. `flatMergeBlocked12`: combines Pass-1 and Pass-2 blocked-column masks.
8. `flatMarkHitComps`: marks `H₃ - X_rem` components hit by blocked Pass-1 columns.
9. `flatMarkCompNbrCols`: marks every column appearing in `N_comp c` for any hit component `c`.
10. `flatReadAlignWitnesses`: reads the 3 cyclic-order witness vertices `v0, v1, v2` and marks the
    first `X`-contact interval of path `0` for `flatAlignRing`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

private lemma flatWriteMaskPrefix_eq_ofFn (f : ℕ → ℕ) (init : List ℕ) (n : ℕ)
    (hlen : init.length = n) :
    flatWriteMaskPrefix f init n = List.ofFn (fun i : Fin n => f i.1) := by
  refine List.ext_getElem (by rw [flatWriteMaskPrefix_length, hlen, List.length_ofFn]) fun i hi _ => ?_
  rw [flatWriteMaskPrefix_length, hlen] at hi
  rw [← List.getD_eq_getElem _ 0 (by rw [flatWriteMaskPrefix_length, hlen]; exact hi),
    flatWriteMaskPrefix_getD f init hi (le_of_eq hlen.symm), List.getElem_ofFn]

/-! ## 1. `flatLiftMaskProc` -/

/-- Lift a vertex mask on `inducedGraph` back to `0 .. n - 1` via `origV`. -/
wram_def flatLiftMaskProc (fillP : ℕ) (origV, mask, nc, dst, n) {
  unused := fillP(dst, n, 0)
  v := 0
  for i in 0 .. nc {
    if mem[mask + i] {
      v := mem[origV + i]
      mem[dst + v] := 1
    }
  }
  return 0
}

def flatLiftMaskSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, origV, mask, oldDst) args => ⨆ (op : ℕ) (mp : ℕ) (dst : ℕ),
    ⌜args = [op, mp, origV.length, dst, n] ∧ mask.length = origV.length ∧
      oldDst.length = n ∧ (∀ i < origV.length, origV.getD i 0 < n) ∧
      op + origV.length < 2 ^ w ∧ mp + mask.length < 2 ^ w ∧ dst + n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list op origV * Assn.list mp mask * Assn.list dst oldDst
  post := fun (n, origV, mask, _oldDst) args ret => ⨆ (op : ℕ) (mp : ℕ) (dst : ℕ),
    ⌜args = [op, mp, origV.length, dst, n] ∧ ret = 0⌝ *
      Assn.list op origV * Assn.list mp mask * Assn.list dst (flatLiftMask n origV mask)

theorem flatLiftMaskProc_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (flatLiftMaskProc fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((flatLiftMaskSpec w).withCost fun x _ => 14 * x.1 + 50 * x.2.1.length + 50) := by
  sep_enter ⟨n, origV, mask, oldDst⟩ with hmlen hdstLen hbound hop hmp hdst hw
  sep_step from (oldDst, 0)
  rw [hdstLen]
  sep_step -- v := 0
  sep_for (fun i v_t =>
    ⟨[op, mp, origV.length, dst, n, 0, v_t, i], i ≤ origV.length, 40 * (origV.length - i) + 10,
      [Assn.list op origV, Assn.list mp mask, Assn.list dst (flatLiftMaskPrefix n origV mask i)]⟩) with v_t
  · have hplen := flatLiftMaskPrefix_length n origV mask i
    have hm_get : mask[i]'(by wr_omega) = mask.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have ho_get : origV[i]'(by wr_omega) = origV.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hlt := hbound i hhi
    sep_step -- if mem[mask + i]
    · sep_step -- v := mem[origV + i]
      rw [ho_get]
      sep_step -- mem[dst + v] := 1
      have hstep : (flatLiftMaskPrefix n origV mask i).set (origV.getD i 0) 1 =
          flatLiftMaskPrefix n origV mask (i + 1) := by
        simp only [flatLiftMaskPrefix, hm_get] at hcond ⊢
        rw [ite_eq_left hcond]
      rw [hstep]
    · have hstep : flatLiftMaskPrefix n origV mask i = flatLiftMaskPrefix n origV mask (i + 1) := by
        simp only [flatLiftMaskPrefix, hm_get] at hcond ⊢
        rw [ite_eq_right (not_not.mpr hcond)]
      rw [hstep]; sep_run
  · sep_run

/-! ## 2. `flatDiffMaskProc` -/

/-- Set difference `a \ b` on `n`-word vertex mark arrays. -/
wram_def flatDiffMaskProc (a, b, out, n) {
  for i in 0 .. n {
    if mem[a + i] {
      if mem[b + i] == 0 {
        mem[out + i] := 1
      } else {
        mem[out + i] := 0
      }
    } else {
      mem[out + i] := 0
    }
  }
  return 0
}

def flatDiffMaskSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (a, b, oldOut) args => ⨆ (ap : ℕ) (bp : ℕ) (op : ℕ),
    ⌜args = [ap, bp, op, a.length] ∧ b.length = a.length ∧ oldOut.length = a.length ∧
      ap + a.length < 2 ^ w ∧ bp + b.length < 2 ^ w ∧ op + oldOut.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list ap a * Assn.list bp b * Assn.list op oldOut
  post := fun (a, b, _oldOut) args ret => ⨆ (ap : ℕ) (bp : ℕ) (op : ℕ),
    ⌜args = [ap, bp, op, a.length] ∧ ret = 0⌝ *
      Assn.list ap a * Assn.list bp b * Assn.list op (flatDiffMask a.length a b)

theorem flatDiffMaskProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatDiffMaskProc) :
    Meets w p f ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40) := by
  sep_enter ⟨a, b, oldOut⟩ with hblen holen hap hbp hop hw
  let bit : ℕ → ℕ := fun i => if a.getD i 0 ≠ 0 ∧ b.getD i 0 = 0 then 1 else 0
  sep_for fun i => ⟨[ap, bp, op, a.length, i], i ≤ a.length, 50 * (a.length - i) + 10,
    [Assn.list ap a, Assn.list bp b, Assn.list op (flatWriteMaskPrefix bit oldOut i)]⟩
  · have hplen : (flatWriteMaskPrefix bit oldOut i).length = a.length :=
      (flatWriteMaskPrefix_length ..).trans holen
    have ha_get : a[i]'(by wr_omega) = a.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hb_get : b[i]'(by wr_omega) = b.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[a + i]
    · sep_step -- if mem[b + i] == 0
      · have hbit : bit i = 1 := by simp only [bit, ha_get, hb_get] at hcond hcond_1 ⊢; exact ite_eq_left ⟨hcond, hcond_1⟩
        simp only [flatWriteMaskPrefix, hbit]; sep_run
      · have hbit : bit i = 0 := by simp only [bit, ha_get, hb_get] at hcond hcond_1 ⊢; exact ite_eq_right (fun h => hcond_1 h.2)
        simp only [flatWriteMaskPrefix, hbit]; sep_run
    · have hbit : bit i = 0 := by simp only [bit, ha_get] at hcond ⊢; exact ite_eq_right (fun h => h.1 hcond)
      simp only [flatWriteMaskPrefix, hbit]; sep_run
  · have heq : flatWriteMaskPrefix bit oldOut a.length = flatDiffMask a.length a b :=
      flatWriteMaskPrefix_eq_ofFn bit oldOut a.length holen
    rw [heq]; sep_run

/-! ## 3. `flatUnionMaskProc` -/

/-- Set union `a ∪ b` on `n`-word vertex mark arrays. -/
wram_def flatUnionMaskProc (a, b, out, n) {
  for i in 0 .. n {
    if mem[a + i] {
      mem[out + i] := 1
    } else {
      if mem[b + i] {
        mem[out + i] := 1
      } else {
        mem[out + i] := 0
      }
    }
  }
  return 0
}

def flatUnionMaskSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (a, b, oldOut) args => ⨆ (ap : ℕ) (bp : ℕ) (op : ℕ),
    ⌜args = [ap, bp, op, a.length] ∧ b.length = a.length ∧ oldOut.length = a.length ∧
      ap + a.length < 2 ^ w ∧ bp + b.length < 2 ^ w ∧ op + oldOut.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list ap a * Assn.list bp b * Assn.list op oldOut
  post := fun (a, b, _oldOut) args ret => ⨆ (ap : ℕ) (bp : ℕ) (op : ℕ),
    ⌜args = [ap, bp, op, a.length] ∧ ret = 0⌝ *
      Assn.list ap a * Assn.list bp b * Assn.list op (flatUnionMask a.length a b)

theorem flatUnionMaskProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatUnionMaskProc) :
    Meets w p f ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40) := by
  sep_enter ⟨a, b, oldOut⟩ with hblen holen hap hbp hop hw
  let bit : ℕ → ℕ := fun i => if a.getD i 0 ≠ 0 ∨ b.getD i 0 ≠ 0 then 1 else 0
  sep_for fun i => ⟨[ap, bp, op, a.length, i], i ≤ a.length, 50 * (a.length - i) + 10,
    [Assn.list ap a, Assn.list bp b, Assn.list op (flatWriteMaskPrefix bit oldOut i)]⟩
  · have hplen : (flatWriteMaskPrefix bit oldOut i).length = a.length :=
      (flatWriteMaskPrefix_length ..).trans holen
    have ha_get : a[i]'(by wr_omega) = a.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hb_get : b[i]'(by wr_omega) = b.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[a + i]
    · have hbit : bit i = 1 := by simp only [bit, ha_get] at hcond ⊢; exact ite_eq_left (Or.inl hcond)
      simp only [flatWriteMaskPrefix, hbit]; sep_run
    · sep_step -- if mem[b + i]
      · have hbit : bit i = 1 := by simp only [bit, hb_get] at hcond_1 ⊢; exact ite_eq_left (Or.inr hcond_1)
        simp only [flatWriteMaskPrefix, hbit]; sep_run
      · have hbit : bit i = 0 := by simp only [bit, ha_get, hb_get] at hcond hcond_1 ⊢; exact ite_eq_right (by wr_omega)
        simp only [flatWriteMaskPrefix, hbit]; sep_run
  · have heq : flatWriteMaskPrefix bit oldOut a.length = flatUnionMask a.length a b :=
      flatWriteMaskPrefix_eq_ofFn bit oldOut a.length holen
    rw [heq]; sep_run

/-! ## 4. `flatSurvColMapProc` -/

/-- Renumber unblocked columns `0 .. w - 1` into `1 .. w_sub`, returning `w_sub`. -/
wram_def flatSurvColMapProc (blk, colMap, w) {
  cnt := 0
  for i in 0 .. w {
    if mem[blk + i] == 0 {
      cnt := cnt + 1
      mem[colMap + i] := cnt
    } else {
      mem[colMap + i] := 0
    }
  }
  return cnt
}

def flatSurvColMapSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (blk, oldMap) args => ⨆ (bp : ℕ) (mp : ℕ),
    ⌜args = [bp, mp, blk.length] ∧ oldMap.length = blk.length ∧
      bp + blk.length < 2 ^ w ∧ mp + oldMap.length < 2 ^ w ∧ blk.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bp blk * Assn.list mp oldMap
  post := fun (blk, _oldMap) args ret => ⨆ (bp : ℕ) (mp : ℕ),
    ⌜args = [bp, mp, blk.length] ∧ ret = flatSurvCount blk blk.length⌝ *
      Assn.list bp blk * Assn.list mp (flatSurvColMap blk.length blk)

theorem flatSurvColMapProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatSurvColMapProc) :
    Meets w p f ((flatSurvColMapSpec w).withCost fun x _ => 60 * x.1.length + 40) := by
  sep_enter ⟨blk, oldMap⟩ with hmlen hbp hmp hwfit hw
  let bit : ℕ → ℕ := fun i => if blk.getD i 0 = 0 then flatSurvCount blk i + 1 else 0
  sep_step -- cnt := 0
  sep_for fun i => ⟨[bp, mp, blk.length, flatSurvCount blk i, i], i ≤ blk.length,
    50 * (blk.length - i) + 10,
    [Assn.list bp blk, Assn.list mp (flatWriteMaskPrefix bit oldMap i)]⟩
  · have hplen : (flatWriteMaskPrefix bit oldMap i).length = blk.length :=
      (flatWriteMaskPrefix_length ..).trans hmlen
    have hcnt_le : flatSurvCount blk i ≤ i := by
      clear hplen hhi
      induction i with
      | zero => simp [flatSurvCount]
      | succ k ih => simp only [flatSurvCount]; split_ifs <;> wr_omega
    have hb_get : blk[i]'(by wr_omega) = blk.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[blk + i] == 0
    · have hz : blk.getD i 0 = 0 := hb_get ▸ hcond
      have hbit : bit i = flatSurvCount blk i + 1 := ite_eq_left hz
      have hsc : flatSurvCount blk (i + 1) = flatSurvCount blk i + 1 := by rw [flatSurvCount, ite_eq_left hz]
      simp only [flatWriteMaskPrefix, hbit, hsc]; sep_run
    · have hnz : blk.getD i 0 ≠ 0 := hb_get ▸ hcond
      have hbit : bit i = 0 := ite_eq_right hnz
      have hsc : flatSurvCount blk (i + 1) = flatSurvCount blk i := by rw [flatSurvCount, ite_eq_right hnz, Nat.add_zero]
      simp only [flatWriteMaskPrefix, hbit, hsc]; sep_run
  · have heq : flatWriteMaskPrefix bit oldMap blk.length = flatSurvColMap blk.length blk :=
      flatWriteMaskPrefix_eq_ofFn bit oldMap blk.length hmlen
    rw [heq]; sep_run

/-! ## 5. `flatRemapLabelsProc` -/

/-- Remap original vertex column labels through `colMap`. -/
wram_def flatRemapLabelsProc (labels, colMap, out, n) {
  lab := 0
  c := 0
  for v in 0 .. n {
    lab := mem[labels + v]
    if lab {
      c := mem[colMap + (lab - 1)]
      mem[out + v] := c
    } else {
      mem[out + v] := 0
    }
  }
  return 0
}

def flatRemapLabelsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (labels, colMap, oldOut) args => ⨆ (lp : ℕ) (mp : ℕ) (op : ℕ),
    ⌜args = [lp, mp, op, labels.length] ∧ oldOut.length = labels.length ∧
      (∀ v < labels.length, labels.getD v 0 ≤ colMap.length) ∧
      lp + labels.length < 2 ^ w ∧ mp + colMap.length < 2 ^ w ∧ op + oldOut.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list lp labels * Assn.list mp colMap * Assn.list op oldOut
  post := fun (labels, colMap, _oldOut) args ret => ⨆ (lp : ℕ) (mp : ℕ) (op : ℕ),
    ⌜args = [lp, mp, op, labels.length] ∧ ret = 0⌝ *
      Assn.list lp labels * Assn.list mp colMap * Assn.list op (flatRemapLabels labels.length labels colMap)

theorem flatRemapLabelsProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatRemapLabelsProc) :
    Meets w p f ((flatRemapLabelsSpec w).withCost fun x _ => 65 * x.1.length + 40) := by
  sep_enter ⟨labels, colMap, oldOut⟩ with holen hbound hlp hmp hop hw
  let bit : ℕ → ℕ := fun v =>
    let lab := labels.getD v 0
    if lab = 0 then 0 else colMap.getD (lab - 1) 0
  sep_step; sep_step
  sep_for (fun v (t : ℕ × ℕ) =>
    ⟨[lp, mp, op, labels.length, t.1, t.2, v], v ≤ labels.length, 55 * (labels.length - v) + 10,
      [Assn.list lp labels, Assn.list mp colMap, Assn.list op (flatWriteMaskPrefix bit oldOut v)]⟩)
    with ⟨lab_t, c_t⟩
  · have hplen : (flatWriteMaskPrefix bit oldOut v).length = labels.length :=
      (flatWriteMaskPrefix_length ..).trans holen
    have hl_get : labels[v]'(by wr_omega) = labels.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    have hle := hbound v hhi
    sep_step -- lab := mem[labels + v]
    rw [hl_get]
    sep_step -- if lab
    · have hcm_lt : labels.getD v 0 - 1 < colMap.length := by wr_omega
      have hcm_get : colMap[labels.getD v 0 - 1]'hcm_lt = colMap.getD (labels.getD v 0 - 1) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_step -- c := mem[colMap + (lab - 1)]
      rw [hcm_get] at hc; subst hc
      have hbit : bit v = colMap.getD (labels.getD v 0 - 1) 0 := by simp only [bit]; exact ite_eq_right hcond
      simp only [flatWriteMaskPrefix, hbit]; sep_run
    · have hbit : bit v = 0 := by simp only [bit]; exact ite_eq_left hcond
      simp only [flatWriteMaskPrefix, hbit]; sep_run
  · have heq : flatWriteMaskPrefix bit oldOut labels.length = flatRemapLabels labels.length labels colMap :=
      flatWriteMaskPrefix_eq_ofFn bit oldOut labels.length holen
    rw [heq]; sep_run

/-! ## 6. `flatUnblockedVertMaskProc` -/

/-- Mark every vertex `u < n` whose column label is nonzero and unblocked in `blk1`. -/
wram_def flatUnblockedVertMaskProc (origLab, blk1, out, n) {
  lab := 0
  for u in 0 .. n {
    lab := mem[origLab + u]
    if lab {
      if mem[blk1 + (lab - 1)] == 0 {
        mem[out + u] := 1
      } else {
        mem[out + u] := 0
      }
    } else {
      mem[out + u] := 0
    }
  }
  return 0
}

def flatUnblockedVertMaskSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (origLab, blk1, oldOut) args => ⨆ (lp : ℕ) (bp : ℕ) (op : ℕ),
    ⌜args = [lp, bp, op, origLab.length] ∧ oldOut.length = origLab.length ∧
      (∀ u < origLab.length, origLab.getD u 0 ≤ blk1.length) ∧
      lp + origLab.length < 2 ^ w ∧ bp + blk1.length < 2 ^ w ∧ op + oldOut.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list lp origLab * Assn.list bp blk1 * Assn.list op oldOut
  post := fun (origLab, blk1, _oldOut) args ret => ⨆ (lp : ℕ) (bp : ℕ) (op : ℕ),
    ⌜args = [lp, bp, op, origLab.length] ∧ ret = 0⌝ *
      Assn.list lp origLab * Assn.list bp blk1 *
      Assn.list op (flatUnblockedVertMask origLab.length origLab blk1)

theorem flatUnblockedVertMaskProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatUnblockedVertMaskProc) :
    Meets w p f ((flatUnblockedVertMaskSpec w).withCost fun x _ => 70 * x.1.length + 40) := by
  sep_enter ⟨origLab, blk1, oldOut⟩ with holen hbound hlp hbp hop hw
  let bit : ℕ → ℕ := fun u =>
    let lab := origLab.getD u 0
    if lab ≠ 0 ∧ blk1.getD (lab - 1) 0 = 0 then 1 else 0
  sep_step
  sep_for (fun u lab_t =>
    ⟨[lp, bp, op, origLab.length, lab_t, u], u ≤ origLab.length, 60 * (origLab.length - u) + 10,
      [Assn.list lp origLab, Assn.list bp blk1, Assn.list op (flatWriteMaskPrefix bit oldOut u)]⟩)
    with lab_t
  · have hplen : (flatWriteMaskPrefix bit oldOut u).length = origLab.length :=
      (flatWriteMaskPrefix_length ..).trans holen
    have hl_get : origLab[u]'(by wr_omega) = origLab.getD u 0 := (List.getD_eq_getElem _ _ _).symm
    have hle := hbound u hhi
    sep_step -- lab := mem[origLab + u]
    rw [hl_get]
    sep_step -- if lab
    · have hb_lt : origLab.getD u 0 - 1 < blk1.length := by wr_omega
      have hb_get : blk1[origLab.getD u 0 - 1]'hb_lt = blk1.getD (origLab.getD u 0 - 1) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_step -- if mem[blk1 + (lab - 1)] == 0
      · have hbit : bit u = 1 := by
          simp only [bit]; rw [hb_get] at hcond_1; exact ite_eq_left ⟨hcond, hcond_1⟩
        simp only [flatWriteMaskPrefix, hbit]; sep_run
      · have hbit : bit u = 0 := by
          simp only [bit]; rw [hb_get] at hcond_1; exact ite_eq_right (fun h => hcond_1 h.2)
        simp only [flatWriteMaskPrefix, hbit]; sep_run
    · have hbit : bit u = 0 := by simp only [bit]; exact ite_eq_right (fun h => h.1 hcond)
      simp only [flatWriteMaskPrefix, hbit]; sep_run
  · have heq : flatWriteMaskPrefix bit oldOut origLab.length =
        flatUnblockedVertMask origLab.length origLab blk1 :=
      flatWriteMaskPrefix_eq_ofFn bit oldOut origLab.length holen
    rw [heq]; sep_run

/-! ## 7. `flatMergeBlocked12` -/

/-- Pure merge of Pass-1 and Pass-2 blocked columns via `colMap`. -/
def flatMergeBlocked12List (w : ℕ) (blk1 blk2 colMap : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin w =>
    if blk1.getD i.1 0 ≠ 0 ∨ (colMap.getD i.1 0 ≠ 0 ∧ blk2.getD (colMap.getD i.1 0 - 1) 0 ≠ 0)
    then 1 else 0

theorem flatMergeBlocked12List_length (w : ℕ) (blk1 blk2 colMap : List ℕ) :
    (flatMergeBlocked12List w blk1 blk2 colMap).length = w := by
  simp [flatMergeBlocked12List]

theorem flatMergeBlocked12List_getD_ne_zero_iff (w : ℕ) (blk1 blk2 colMap : List ℕ)
    {i : ℕ} (hi : i < w) :
    (flatMergeBlocked12List w blk1 blk2 colMap).getD i 0 ≠ 0 ↔
      blk1.getD i 0 ≠ 0 ∨ (colMap.getD i 0 ≠ 0 ∧ blk2.getD (colMap.getD i 0 - 1) 0 ≠ 0) := by
  rw [List.getD_eq_getElem _ _ (by simp [flatMergeBlocked12List, hi])]
  simp only [flatMergeBlocked12List, List.getElem_ofFn]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · exact ⟨fun hc => (hc rfl).elim, fun hp => (h hp).elim⟩

/-- Combine Pass-1 and Pass-2 blocked columns into `out` (`w` words). -/
wram_def flatMergeBlocked12 (blk1, blk2, colMap, out, w) {
  cm := 0
  for i in 0 .. w {
    if mem[blk1 + i] {
      mem[out + i] := 1
    } else {
      cm := mem[colMap + i]
      if cm {
        if mem[blk2 + (cm - 1)] {
          mem[out + i] := 1
        } else {
          mem[out + i] := 0
        }
      } else {
        mem[out + i] := 0
      }
    }
  }
  return 0
}

def flatMergeBlocked12Spec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (blk1, blk2, colMap, oldOut) args => ⨆ (b1 : ℕ) (b2 : ℕ) (mp : ℕ) (op : ℕ),
    ⌜args = [b1, b2, mp, op, blk1.length] ∧ colMap.length = blk1.length ∧ oldOut.length = blk1.length ∧
      (∀ i < blk1.length, colMap.getD i 0 ≤ blk2.length) ∧
      b1 + blk1.length < 2 ^ w ∧ b2 + blk2.length < 2 ^ w ∧
      mp + colMap.length < 2 ^ w ∧ op + oldOut.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list b1 blk1 * Assn.list b2 blk2 * Assn.list mp colMap * Assn.list op oldOut
  post := fun (blk1, blk2, colMap, _oldOut) args ret => ⨆ (b1 : ℕ) (b2 : ℕ) (mp : ℕ) (op : ℕ),
    ⌜args = [b1, b2, mp, op, blk1.length] ∧ ret = 0⌝ *
      Assn.list b1 blk1 * Assn.list b2 blk2 * Assn.list mp colMap *
      Assn.list op (flatMergeBlocked12List blk1.length blk1 blk2 colMap)

theorem flatMergeBlocked12_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatMergeBlocked12) :
    Meets w p f ((flatMergeBlocked12Spec w).withCost fun x _ => 80 * x.1.length + 40) := by
  sep_enter ⟨blk1, blk2, colMap, oldOut⟩ with hmlen holen hbound hb1 hb2 hmp hop hw
  let bit : ℕ → ℕ := fun i =>
    if blk1.getD i 0 ≠ 0 ∨ (colMap.getD i 0 ≠ 0 ∧ blk2.getD (colMap.getD i 0 - 1) 0 ≠ 0)
    then 1 else 0
  sep_step
  sep_for (fun i cm_t =>
    ⟨[b1, b2, mp, op, blk1.length, cm_t, i], i ≤ blk1.length, 70 * (blk1.length - i) + 10,
      [Assn.list b1 blk1, Assn.list b2 blk2, Assn.list mp colMap,
       Assn.list op (flatWriteMaskPrefix bit oldOut i)]⟩) with cm_t
  · have hplen : (flatWriteMaskPrefix bit oldOut i).length = blk1.length :=
      (flatWriteMaskPrefix_length ..).trans holen
    have hb1_get : blk1[i]'(by wr_omega) = blk1.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hcm_get : colMap[i]'(by wr_omega) = colMap.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hle := hbound i hhi
    sep_step -- if mem[blk1 + i]
    · have hbit : bit i = 1 := by simp only [bit]; rw [hb1_get] at hcond; exact ite_eq_left (Or.inl hcond)
      simp only [flatWriteMaskPrefix, hbit]; sep_run
    · sep_step -- cm := mem[colMap + i]
      rw [hcm_get]
      sep_step -- if cm
      · have hb2_lt : colMap.getD i 0 - 1 < blk2.length := by wr_omega
        have hb2_get : blk2[colMap.getD i 0 - 1]'hb2_lt = blk2.getD (colMap.getD i 0 - 1) 0 :=
          (List.getD_eq_getElem _ _ _).symm
        sep_step -- if mem[blk2 + (cm - 1)]
        · have hbit : bit i = 1 := by
            simp only [bit]; rw [hb2_get] at hcond_2; exact ite_eq_left (Or.inr ⟨hcond_1, hcond_2⟩)
          simp only [flatWriteMaskPrefix, hbit]; sep_run
        · have hbit : bit i = 0 := by
            simp only [bit]; rw [hb1_get] at hcond; rw [hb2_get] at hcond_2
            exact ite_eq_right (by rintro (h | ⟨_, h⟩); exact h hcond; exact h hcond_2)
          simp only [flatWriteMaskPrefix, hbit]; sep_run
      · have hbit : bit i = 0 := by
          simp only [bit]; rw [hb1_get] at hcond
          exact ite_eq_right (by rintro (h | ⟨h, _⟩); exact h hcond; exact h hcond_1)
        simp only [flatWriteMaskPrefix, hbit]; sep_run
  · have heq : flatWriteMaskPrefix bit oldOut blk1.length =
        flatMergeBlocked12List blk1.length blk1 blk2 colMap :=
      flatWriteMaskPrefix_eq_ofFn bit oldOut blk1.length holen
    rw [heq]; sep_run

/-! ## 8. `flatMarkHitComps` -/

/-- Prefix model for `flatMarkHitComps`. -/
def flatHitCompsPrefix (numComp : ℕ) (lab3 blk1 L_comp : List ℕ) : ℕ → List ℕ
  | 0 => List.replicate numComp 0
  | u + 1 =>
    let prev := flatHitCompsPrefix numComp lab3 blk1 L_comp u
    let lab := lab3.getD u 0
    if lab ≠ 0 ∧ blk1.getD (lab - 1) 0 ≠ 0 then prev.set (L_comp.getD u 0) 1 else prev

theorem flatHitCompsPrefix_length (numComp : ℕ) (lab3 blk1 L_comp : List ℕ) (k : ℕ) :
    (flatHitCompsPrefix numComp lab3 blk1 L_comp k).length = numComp := by
  induction k with
  | zero => simp [flatHitCompsPrefix]
  | succ k ih => simp only [flatHitCompsPrefix]; split_ifs <;> simp [ih]

theorem flatHitCompsPrefix_getD_ne_zero_iff (numComp : ℕ) (lab3 blk1 L_comp : List ℕ) (k : ℕ)
    (hbound : ∀ u < k, lab3.getD u 0 ≠ 0 → blk1.getD (lab3.getD u 0 - 1) 0 ≠ 0 → L_comp.getD u 0 < numComp)
    {c : ℕ} (hc : c < numComp) :
    (flatHitCompsPrefix numComp lab3 blk1 L_comp k).getD c 0 ≠ 0 ↔
      ∃ u < k, lab3.getD u 0 ≠ 0 ∧ blk1.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c := by
  induction k with
  | zero => rw [flatHitCompsPrefix, List.getD_replicate 0 hc]; simp
  | succ k ih =>
    simp only [flatHitCompsPrefix]
    have hlen := flatHitCompsPrefix_length numComp lab3 blk1 L_comp k
    have hbk : ∀ u < k, lab3.getD u 0 ≠ 0 → blk1.getD (lab3.getD u 0 - 1) 0 ≠ 0 → L_comp.getD u 0 < numComp :=
      fun u hu => hbound u (by wr_omega)
    split_ifs with hm
    · by_cases heq : L_comp.getD k 0 = c
      · rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hc), List.getElem_set_self]
        exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, hm.1, hm.2, heq⟩, fun _ => one_ne_zero⟩
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hc),
          List.getElem_set_ne heq, ← List.getD_eq_getElem _ 0 (by wr_omega), ih hbk]
        constructor
        · rintro ⟨u, hu, h1, h2, h3⟩; exact ⟨u, by wr_omega, h1, h2, h3⟩
        · rintro ⟨u, hu, h1, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
          · exact ⟨u, hlt, h1, h2, h3⟩
          · exact (heq h3).elim
    · rw [ih hbk]
      constructor
      · rintro ⟨u, hu, h1, h2, h3⟩; exact ⟨u, by wr_omega, h1, h2, h3⟩
      · rintro ⟨u, hu, h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · exact ⟨u, hlt, h1, h2, h3⟩
        · exact (hm ⟨h1, h2⟩).elim

/-- Mark every component `c < numComp` containing a vertex of `H₃` whose original column is
blocked in Pass 1 (`blk1`). -/
wram_def flatMarkHitComps (fillP : ℕ) (lab3, blk1, L_comp, nc, numComp, compHit) {
  unused := fillP(compHit, numComp, 0)
  lab := 0
  c := 0
  for u in 0 .. nc {
    lab := mem[lab3 + u]
    if lab {
      if mem[blk1 + (lab - 1)] {
        c := mem[L_comp + u]
        mem[compHit + c] := 1
      }
    }
  }
  return 0
}

def flatMarkHitCompsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (lab3, blk1, L_comp, numComp, oldHit) args => ⨆ (lp : ℕ) (bp : ℕ) (cp : ℕ) (hp : ℕ),
    ⌜args = [lp, bp, cp, lab3.length, numComp, hp] ∧
      L_comp.length = lab3.length ∧ oldHit.length = numComp ∧
      (∀ u < lab3.length, lab3.getD u 0 ≤ blk1.length) ∧
      (∀ u < lab3.length, lab3.getD u 0 ≠ 0 → blk1.getD (lab3.getD u 0 - 1) 0 ≠ 0 → L_comp.getD u 0 < numComp) ∧
      lp + lab3.length < 2 ^ w ∧ bp + blk1.length < 2 ^ w ∧
      cp + L_comp.length < 2 ^ w ∧ hp + numComp < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list lp lab3 * Assn.list bp blk1 * Assn.list cp L_comp * Assn.list hp oldHit
  post := fun (lab3, blk1, L_comp, numComp, _oldHit) args ret => ⨆ (lp : ℕ) (bp : ℕ) (cp : ℕ) (hp : ℕ),
    ⌜args = [lp, bp, cp, lab3.length, numComp, hp] ∧ ret = 0⌝ *
      Assn.list lp lab3 * Assn.list bp blk1 * Assn.list cp L_comp *
      Assn.list hp (flatHitCompsPrefix numComp lab3 blk1 L_comp lab3.length)

theorem flatMarkHitComps_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (flatMarkHitComps fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((flatMarkHitCompsSpec w).withCost fun x _ => 14 * x.2.2.2.1 + 70 * x.1.length + 60) := by
  sep_enter ⟨lab3, blk1, L_comp, numComp, oldHit⟩ with hLlen hhitLen hlabB hcompB hlp hbp hcp hhp hw
  sep_step from (oldHit, 0)
  rw [hhitLen]
  sep_step; sep_step
  sep_for (fun u (t : ℕ × ℕ) =>
    ⟨[lp, bp, cp, lab3.length, numComp, hp_1, 0, t.1, t.2, u], u ≤ lab3.length,
      60 * (lab3.length - u) + 10,
      [Assn.list lp lab3, Assn.list bp blk1, Assn.list cp L_comp,
       Assn.list hp_1 (flatHitCompsPrefix numComp lab3 blk1 L_comp u)]⟩) with ⟨lab_t, c_t⟩
  · have hplen := flatHitCompsPrefix_length numComp lab3 blk1 L_comp u
    have hl_get : lab3[u]'(by wr_omega) = lab3.getD u 0 := (List.getD_eq_getElem _ _ _).symm
    have hL_get : L_comp[u]'(by wr_omega) = L_comp.getD u 0 := (List.getD_eq_getElem _ _ _).symm
    have hle := hlabB u hhi
    sep_step -- lab := mem[lab3 + u]
    rw [hl_get]
    sep_step -- if lab
    · have hb_lt : lab3.getD u 0 - 1 < blk1.length := by wr_omega
      have hb_get : blk1[lab3.getD u 0 - 1]'hb_lt = blk1.getD (lab3.getD u 0 - 1) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_step -- if mem[blk1 + (lab - 1)]
      · have hblk_nz : blk1.getD (lab3.getD u 0 - 1) 0 ≠ 0 := hb_get ▸ hcond_1
        have hclt := hcompB u hhi hcond hblk_nz
        sep_step -- c := mem[L_comp + u]
        rw [hL_get]
        sep_step -- mem[compHit + c] := 1
        have hstep : (flatHitCompsPrefix numComp lab3 blk1 L_comp u).set (L_comp.getD u 0) 1 =
            flatHitCompsPrefix numComp lab3 blk1 L_comp (u + 1) := by
          simp only [flatHitCompsPrefix]; exact (ite_eq_left ⟨hcond, hblk_nz⟩).symm
        rw [hstep]
      · have hblk_z : blk1.getD (lab3.getD u 0 - 1) 0 = 0 := hb_get ▸ hcond_1
        have hstep : flatHitCompsPrefix numComp lab3 blk1 L_comp u =
            flatHitCompsPrefix numComp lab3 blk1 L_comp (u + 1) := by
          simp only [flatHitCompsPrefix]; exact (ite_eq_right (fun h => h.2 hblk_z)).symm
        rw [hstep]; sep_run
    · have hstep : flatHitCompsPrefix numComp lab3 blk1 L_comp u =
          flatHitCompsPrefix numComp lab3 blk1 L_comp (u + 1) := by
        simp only [flatHitCompsPrefix]; exact (ite_eq_right (fun h => h.1 hcond)).symm
      rw [hstep]; sep_run
  · sep_run

/-! ## 9. `flatMarkCompNbrCols` -/

/-- Pure update of `out` after marking columns of the first `r` neighbours in `xs`. -/
def flatMarkNbrListPrefix (xs lab3 init : List ℕ) : ℕ → List ℕ
  | 0 => init
  | r + 1 => (flatMarkNbrListPrefix xs lab3 init r).set (lab3.getD (xs.getD r 0) 0 - 1) 1

theorem flatMarkNbrListPrefix_length (xs lab3 init : List ℕ) (r : ℕ) :
    (flatMarkNbrListPrefix xs lab3 init r).length = init.length := by
  induction r with
  | zero => rfl
  | succ r ih => simpa only [flatMarkNbrListPrefix, List.length_set] using ih

theorem flatMarkNbrListPrefix_getD_ne_zero_iff (xs lab3 init : List ℕ) (r : ℕ)
    (hbound : ∀ j < r, 0 < lab3.getD (xs.getD j 0) 0 ∧ lab3.getD (xs.getD j 0) 0 ≤ init.length)
    {i : ℕ} (hi : i < init.length) :
    (flatMarkNbrListPrefix xs lab3 init r).getD i 0 ≠ 0 ↔
      init.getD i 0 ≠ 0 ∨ ∃ j < r, lab3.getD (xs.getD j 0) 0 = i + 1 := by
  induction r with
  | zero => simp [flatMarkNbrListPrefix]
  | succ r ih =>
    simp only [flatMarkNbrListPrefix]
    have hlen := flatMarkNbrListPrefix_length xs lab3 init r
    have hbr : ∀ j < r, 0 < lab3.getD (xs.getD j 0) 0 ∧ lab3.getD (xs.getD j 0) 0 ≤ init.length :=
      fun j hj => hbound j (by wr_omega)
    have hpos := (hbound r (Nat.lt_succ_self r)).1
    by_cases heq : lab3.getD (xs.getD r 0) 0 - 1 = i
    · rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hi), List.getElem_set_self]
      exact ⟨fun _ => Or.inr ⟨r, Nat.lt_succ_self r, by wr_omega⟩, fun _ => one_ne_zero⟩
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hi),
        List.getElem_set_ne heq, ← List.getD_eq_getElem _ 0 (by wr_omega), ih hbr]
      constructor
      · rintro (h0 | ⟨j, hj, hlab⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨j, by wr_omega, hlab⟩
      · rintro (h0 | ⟨j, hj, hlab⟩)
        · exact Or.inl h0
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inr ⟨j, hlt, hlab⟩
          · exact (heq (by wr_omega)).elim

/-- Pure update of `out` after scanning hit components `0 .. c - 1`. -/
def flatMarkCompNbrColsPrefix (compHit : List ℕ) (N_comp : ℕ → List ℕ) (lab3 init : List ℕ) :
    ℕ → List ℕ
  | 0 => init
  | c + 1 =>
    let prev := flatMarkCompNbrColsPrefix compHit N_comp lab3 init c
    if compHit.getD c 0 ≠ 0 then flatMarkNbrListPrefix (N_comp c) lab3 prev (N_comp c).length
    else prev

theorem flatMarkCompNbrColsPrefix_length (compHit : List ℕ) (N_comp : ℕ → List ℕ)
    (lab3 init : List ℕ) (c : ℕ) :
    (flatMarkCompNbrColsPrefix compHit N_comp lab3 init c).length = init.length := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [flatMarkCompNbrColsPrefix]
    split_ifs
    · exact (flatMarkNbrListPrefix_length ..).trans ih
    · exact ih

theorem flatMarkCompNbrColsPrefix_getD_ne_zero_iff (compHit : List ℕ) (N_comp : ℕ → List ℕ)
    (lab3 init : List ℕ) (c : ℕ)
    (hbound : ∀ k < c, ∀ x ∈ N_comp k, 0 < lab3.getD x 0 ∧ lab3.getD x 0 ≤ init.length)
    {i : ℕ} (hi : i < init.length) :
    (flatMarkCompNbrColsPrefix compHit N_comp lab3 init c).getD i 0 ≠ 0 ↔
      init.getD i 0 ≠ 0 ∨
      ∃ k < c, compHit.getD k 0 ≠ 0 ∧ ∃ x ∈ N_comp k, lab3.getD x 0 = i + 1 := by
  induction c with
  | zero => simp [flatMarkCompNbrColsPrefix]
  | succ c ih =>
    simp only [flatMarkCompNbrColsPrefix]
    have hbc : ∀ k < c, ∀ x ∈ N_comp k, 0 < lab3.getD x 0 ∧ lab3.getD x 0 ≤ init.length :=
      fun k hk => hbound k (by wr_omega)
    have hplen := flatMarkCompNbrColsPrefix_length compHit N_comp lab3 init c
    split_ifs with hhit
    · rw [flatMarkNbrListPrefix_getD_ne_zero_iff (N_comp c) lab3 _ (N_comp c).length
        (fun j hj => by
          rw [hplen, List.getD_eq_getElem _ _ hj]
          exact hbound c (Nat.lt_succ_self c) _ (List.getElem_mem hj))
        (by rw [hplen]; exact hi), ih hbc]
      constructor
      · rintro ((h0 | ⟨k, hk, h1, h2⟩) | ⟨j, hj, hlab⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨k, by wr_omega, h1, h2⟩
        · rw [List.getD_eq_getElem _ _ hj] at hlab
          exact Or.inr ⟨c, Nat.lt_succ_self c, hhit, (N_comp c)[j]'hj, List.getElem_mem hj, hlab⟩
      · rintro (h0 | ⟨k, hk, h1, x, hx, hlab⟩)
        · exact Or.inl (Or.inl h0)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact Or.inl (Or.inr ⟨k, hlt, h1, x, hx, hlab⟩)
          · rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
            exact Or.inr ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hlab⟩
    · rw [ih hbc]
      constructor
      · rintro (h0 | ⟨k, hk, h1, h2⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨k, by wr_omega, h1, h2⟩
      · rintro (h0 | ⟨k, hk, h1, h2⟩)
        · exact Or.inl h0
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact Or.inr ⟨k, hlt, h1, h2⟩
          · exact (hhit h1).elim

/-- Inner helper: mark columns of neighbours `lo .. hi` in `nlist`. -/
wram_def flatMarkNbrRange (nlist, lo, hi, lab3, out) {
  x := 0
  lab := 0
  for j in lo .. hi {
    x := mem[nlist + j]
    lab := mem[lab3 + x]
    mem[out + (lab - 1)] := 1
  }
  return 0
}

def flatMarkNbrRangeSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × List ℕ × List ℕ) where
  pre := fun (numComp, N_comp, c, lab3, init) args => ⨆ (nl : ℕ) (lp : ℕ) (op : ℕ),
    ⌜args = [nl, start N_comp c, start N_comp c + (N_comp c).length, lp, op] ∧
      c < numComp ∧
      (∀ x ∈ N_comp c, x < lab3.length ∧ 0 < lab3.getD x 0 ∧ lab3.getD x 0 ≤ init.length) ∧
      nl + start N_comp numComp < 2 ^ w ∧ lp + lab3.length < 2 ^ w ∧ op + init.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list nl (targets numComp N_comp) * Assn.list lp lab3 * Assn.list op init
  post := fun (numComp, N_comp, c, lab3, init) args ret => ⨆ (nl : ℕ) (lp : ℕ) (op : ℕ),
    ⌜args = [nl, start N_comp c, start N_comp c + (N_comp c).length, lp, op] ∧ ret = 0⌝ *
      Assn.list nl (targets numComp N_comp) * Assn.list lp lab3 *
      Assn.list op (flatMarkNbrListPrefix (N_comp c) lab3 init (N_comp c).length)

theorem flatMarkNbrRange_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatMarkNbrRange) :
    Meets w p f ((flatMarkNbrRangeSpec w).withCost fun x _ => 55 * (x.2.1 x.2.2.1).length + 30) := by
  sep_enter ⟨numComp, N_comp, c, lab3, init⟩ with hc hbound hnl hlp hop hw
  sep_step; sep_step
  have hS0 : flatMarkNbrListPrefix (N_comp c) lab3 init (start N_comp c - start N_comp c) = init := by
    rw [Nat.sub_self]; rfl
  sep_apply (congrArg (Assn.list op) hS0).symm
  sep_for (fun j (t : ℕ × ℕ) =>
    ⟨[nl, start N_comp c, start N_comp c + (N_comp c).length, lp, op, t.1, t.2, j],
      start N_comp c ≤ j,
      45 * (start N_comp c + (N_comp c).length - j) + 5,
      [Assn.list nl (targets numComp N_comp), Assn.list lp lab3,
       Assn.list op (flatMarkNbrListPrefix (N_comp c) lab3 init (j - start N_comp c))]⟩)
    with ⟨x_t, lab_t⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start N_comp c + r := ⟨j - start N_comp c, by wr_omega⟩
    have hr : r < (N_comp c).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start N_comp c + r + 1 - start N_comp c = r + 1 by wr_omega]
    have hlt_t := length_targets numComp N_comp
    have hsu := start_succ N_comp c
    have hsn := start_mono N_comp (show c + 1 ≤ numComp by wr_omega)
    have hT : (targets numComp N_comp)[start N_comp c + r]'(by wr_omega) = (N_comp c).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hc hr]
    have hx_mem : (N_comp c).getD r 0 ∈ N_comp c := by
      rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨hx_lt, hlab_pos, hlab_le⟩ := hbound _ hx_mem
    have hplen := flatMarkNbrListPrefix_length (N_comp c) lab3 init r
    sep_step -- x := mem[nlist + j]
    rw [hT] at hx; subst hx
    have hl_get : lab3[(N_comp c).getD r 0]'hx_lt = lab3.getD ((N_comp c).getD r 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    sep_step -- lab := mem[lab3 + x]
    rw [hl_get] at hlab; subst hlab
    simp only [flatMarkNbrListPrefix]
    sep_run
  · rw [Nat.add_sub_cancel_left]; sep_run

/-- Mark every column in `N_comp c` for any hit component `c < numComp`. -/
wram_def flatMarkCompNbrCols (rangeP : ℕ) (compHit, numComp, noff, nlist, lab3, out) {
  lo := 0
  hi := 0
  for c in 0 .. numComp {
    if mem[compHit + c] {
      lo := mem[noff + c]
      hi := mem[noff + c + 1]
      unused := rangeP(nlist, lo, hi, lab3, out)
    }
  }
  return 0
}

def flatMarkCompNbrColsSpec (w : ℕ) : Spec (List ℕ × (ℕ → List ℕ) × List ℕ × List ℕ) where
  pre := fun (compHit, N_comp, lab3, init) args => ⨆ (hp : ℕ) (no : ℕ) (nl : ℕ) (lp : ℕ) (op : ℕ),
    ⌜args = [hp, compHit.length, no, nl, lp, op] ∧
      (∀ c < compHit.length, ∀ x ∈ N_comp c,
        x < lab3.length ∧ 0 < lab3.getD x 0 ∧ lab3.getD x 0 ≤ init.length) ∧
      hp + compHit.length < 2 ^ w ∧ no + compHit.length + 1 < 2 ^ w ∧
      nl + start N_comp compHit.length < 2 ^ w ∧
      lp + lab3.length < 2 ^ w ∧ op + init.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list hp compHit * Assn.adj no nl compHit.length N_comp *
      Assn.list lp lab3 * Assn.list op init
  post := fun (compHit, N_comp, lab3, init) args ret => ⨆ (hp : ℕ) (no : ℕ) (nl : ℕ) (lp : ℕ) (op : ℕ),
    ⌜args = [hp, compHit.length, no, nl, lp, op] ∧ ret = 0⌝ *
      Assn.list hp compHit * Assn.adj no nl compHit.length N_comp *
      Assn.list lp lab3 *
      Assn.list op (flatMarkCompNbrColsPrefix compHit N_comp lab3 init compHit.length)

theorem flatMarkCompNbrCols_meets {w : ℕ} {p : Program} {f rangeP : ℕ}
    (hp : p.procs[f]? = some (flatMarkCompNbrCols rangeP))
    (hrange : Meets w p rangeP ((flatMarkNbrRangeSpec w).withCost fun x _ => 55 * (x.2.1 x.2.2.1).length + 30)) :
    Meets w p f ((flatMarkCompNbrColsSpec w).withCost fun x _ =>
      80 * x.1.length + 55 * start x.2.1 x.1.length + 50) := by
  sep_enter ⟨compHit, N_comp, lab3, init⟩ with hbound hhp hno hnl hlp hop hw
  sep_apply (adj_eq no nl compHit.length N_comp).symm
  sep_step; sep_step
  have hlo := length_offsets compHit.length N_comp
  sep_for (fun c (t : ℕ × ℕ × ℕ) =>
    ⟨[hp_1, compHit.length, no, nl, lp, op, t.1, t.2.1, c, t.2.2], c ≤ compHit.length,
      70 * (compHit.length - c) + 55 * (start N_comp compHit.length - start N_comp c) + 10,
      [Assn.list hp_1 compHit, Assn.list no (offsets compHit.length N_comp),
       Assn.list nl (targets compHit.length N_comp), Assn.list lp lab3,
       Assn.list op (flatMarkCompNbrColsPrefix compHit N_comp lab3 init c)]⟩)
    with ⟨lo_t, hi_t, un_t⟩
  · have hch_get : compHit[c]'(by wr_omega) = compHit.getD c 0 := (List.getD_eq_getElem _ _ _).symm
    have hsu := start_succ N_comp c
    have hsn := start_mono N_comp (show c + 1 ≤ compHit.length by wr_omega)
    have hplen := flatMarkCompNbrColsPrefix_length compHit N_comp lab3 init c
    sep_step -- if mem[compHit + c]
    · have hhit_nz : compHit.getD c 0 ≠ 0 := hch_get ▸ hcond
      have hO0 : (offsets compHit.length N_comp)[c]'(by wr_omega) = start N_comp c := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD N_comp (by wr_omega)]
      have hO1 : (offsets compHit.length N_comp)[c + 1]'(by wr_omega) = start N_comp c + (N_comp c).length := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD N_comp (by wr_omega), start_succ]
      sep_step -- lo := mem[noff + c]
      sep_step -- hi := mem[noff + c + 1]
      rw [hO0] at hlo_2; rw [hO1] at hhi_1; subst hlo_2 hhi_1
      have hbc : ∀ x ∈ N_comp c, x < lab3.length ∧ 0 < lab3.getD x 0 ∧
          lab3.getD x 0 ≤ (flatMarkCompNbrColsPrefix compHit N_comp lab3 init c).length := by
        rw [hplen]; exact hbound c hhi
      sep_step from (compHit.length, N_comp, c, lab3, flatMarkCompNbrColsPrefix compHit N_comp lab3 init c)
      have hstep : flatMarkNbrListPrefix (N_comp c) lab3
          (flatMarkCompNbrColsPrefix compHit N_comp lab3 init c) (N_comp c).length =
          flatMarkCompNbrColsPrefix compHit N_comp lab3 init (c + 1) := by
        simp only [flatMarkCompNbrColsPrefix, ite_eq_left hhit_nz]
      rw [hstep]
    · have hhit_z : compHit.getD c 0 = 0 := hch_get ▸ hcond
      have hstep : flatMarkCompNbrColsPrefix compHit N_comp lab3 init c =
          flatMarkCompNbrColsPrefix compHit N_comp lab3 init (c + 1) := by
        simp only [flatMarkCompNbrColsPrefix, ite_eq_right (not_not.mpr hhit_z)]
      rw [hstep]; sep_run
  · sep_apply (adj_eq no nl compHit.length N_comp); sep_run

/-! ## 10. `flatReadAlignWitnesses` -/

/-- Read the 3 cyclic-order witness vertices `v0, v1, v2` from the first 3 paths of an oriented
transaction `tx` (using `contacts`) and mark the `X`-contact slice `[lo0 .. hi0)` of path `0` in
`x0Mark` (`n` words). -/
wram_def flatReadAlignWitnesses (headerP fillP labelP : ℕ) (tx, hdr, contacts, n, x0Mark, wout) {
  pos := tx + 1
  pos := headerP(pos, hdr)
  vp := mem[hdr]
  lo := mem[contacts]
  hi := mem[contacts + 1]
  v0 := mem[vp + lo]
  mem[wout] := v0
  unused := fillP(x0Mark, n, 0)
  unused := labelP(vp, lo, hi - lo, x0Mark, 1)
  pos := headerP(pos, hdr)
  vp := mem[hdr]
  lo := mem[contacts + 4]
  v1 := mem[vp + lo]
  mem[wout + 1] := v1
  pos := headerP(pos, hdr)
  vp := mem[hdr]
  lo := mem[contacts + 8]
  v2 := mem[vp + lo]
  mem[wout + 2] := v2
  return 0
}

def flatReadAlignWitnessesSpec (w : ℕ) :
    Spec (Transaction × List ℕ × (ℕ → ℕ × ℕ × ℕ × ℕ)) where
  pre := fun (P, oldMark, bounds) args =>
    ⨆ (tx : ℕ) (hdr : ℕ) (contacts : ℕ) (x0Mark : ℕ) (wout : ℕ),
    ⌜args = [tx, hdr, contacts, oldMark.length, x0Mark, wout] ∧ 1 < 2 ^ w ∧
      3 ≤ P.paths.length ∧
      (∀ i < 3,
        let Q := P.paths.getD i ⟨[], []⟩
        (bounds i).1 < (bounds i).2.1 ∧ (bounds i).2.1 ≤ Q.verts.length ∧
        ∀ v ∈ Q.verts, v < oldMark.length) ∧
      tx + P.encode.length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧
      contacts + 4 * P.paths.length < 2 ^ w ∧ x0Mark + oldMark.length < 2 ^ w ∧
      wout + 3 < 2 ^ w⌝ *
      Assn.list tx P.encode * Assn.block hdr 4 *
      Assn.list contacts (flatContactWords bounds P.paths.length) *
      Assn.list x0Mark oldMark * Assn.block wout 3
  post := fun (P, oldMark, bounds) args ret =>
    ⨆ (tx : ℕ) (hdr : ℕ) (contacts : ℕ) (x0Mark : ℕ) (wout : ℕ),
    let Q0 := P.paths.getD 0 ⟨[], []⟩
    let Q1 := P.paths.getD 1 ⟨[], []⟩
    let Q2 := P.paths.getD 2 ⟨[], []⟩
    ⌜args = [tx, hdr, contacts, oldMark.length, x0Mark, wout] ∧ ret = 0⌝ *
      Assn.list tx P.encode * Assn.block hdr 4 *
      Assn.list contacts (flatContactWords bounds P.paths.length) *
      Assn.list x0Mark (flatLabelSlicePrefix Q0.verts (List.replicate oldMark.length 0)
        (bounds 0).1 1 ((bounds 0).2.1 - (bounds 0).1)) *
      Assn.list wout [Q0.verts.getD (bounds 0).1 0, Q1.verts.getD (bounds 1).1 0,
        Q2.verts.getD (bounds 2).1 0]

private lemma path_encode_split (a : ℕ) (Q : Path) :
    Assn.list a Q.encode =
      (a ↦ Q.verts.length) * Assn.list (a + 1) Q.verts *
      (a + 1 + Q.verts.length ↦ Q.edges.length) *
      Assn.list (a + 1 + Q.verts.length + 1) Q.edges := by
  simp only [Path.encode, encList, Assn.list_append, Assn.list_cons,
    List.length_cons, Nat.add_assoc]
  ac_rfl

private lemma tx_split3 (tx : ℕ) (P : Transaction) (h3 : 3 ≤ P.paths.length) :
    let Q0 := P.paths.getD 0 ⟨[], []⟩
    let Q1 := P.paths.getD 1 ⟨[], []⟩
    let Q2 := P.paths.getD 2 ⟨[], []⟩
    let rest := (P.paths.drop 3).flatMap Path.encode
    Assn.list tx P.encode =
      (tx ↦ P.paths.length) *
      Assn.list (tx + 1) Q0.encode *
      Assn.list (tx + 1 + Q0.encode.length) Q1.encode *
      Assn.list (tx + 1 + Q0.encode.length + Q1.encode.length) Q2.encode *
      Assn.list (tx + 1 + Q0.encode.length + Q1.encode.length + Q2.encode.length) rest ∧
    P.encode.length = 1 + Q0.encode.length + Q1.encode.length + Q2.encode.length + rest.length := by
  rcases P with ⟨ps⟩
  cases ps with
  | nil => simp at h3
  | cons Q0 t1 =>
    cases t1 with
    | nil => simp at h3
    | cons Q1 t2 =>
      cases t2 with
      | nil => simp at h3
      | cons Q2 t3 =>
        simp only [Transaction.encode, List.getD_cons_zero, List.getD_cons_succ,
          List.drop_succ_cons, List.drop_zero, List.flatMap_cons, Assn.list_cons, Assn.list_append,
          List.length_cons, List.length_append, Nat.add_assoc]
        exact ⟨by ac_rfl, by wr_omega⟩

private lemma contacts_getElem_eq (bounds : ℕ → ℕ × ℕ × ℕ × ℕ) {n i : ℕ} (hi : i < n) :
    (flatContactWords bounds n).length = 4 * n ∧
    (flatContactWords bounds n)[4 * i]'(by rw [flatContactWords_length]; wr_omega) = (bounds i).1 ∧
    (flatContactWords bounds n)[4 * i + 1]'(by rw [flatContactWords_length]; wr_omega) = (bounds i).2.1 := by
  have hget : ∀ (m : ℕ) (hm : i < m),
      (flatContactWords bounds m)[4 * i]'(by rw [flatContactWords_length]; wr_omega) = (bounds i).1 ∧
      (flatContactWords bounds m)[4 * i + 1]'(by rw [flatContactWords_length]; wr_omega) = (bounds i).2.1 := by
    intro m
    induction m with
    | zero => intro hm; wr_omega
    | succ m ih =>
      intro hm
      have hstep : flatContactWords bounds (m + 1) =
          flatContactWords bounds m ++ [(bounds m).1, (bounds m).2.1, (bounds m).2.2.1, (bounds m).2.2.2] := by
        simp [flatContactWords, List.range_succ]
      have hlen : (flatContactWords bounds m).length = 4 * m := flatContactWords_length bounds m
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · constructor
        · simp only [hstep]
          rw [List.getElem_append_left (by rw [hlen]; wr_omega)]
          exact (ih hlt).1
        · simp only [hstep]
          rw [List.getElem_append_left (by rw [hlen]; wr_omega)]
          exact (ih hlt).2
      · constructor
        · simp only [hstep]
          rw [List.getElem_append_right (by rw [hlen])]
          simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
        · simp only [hstep]
          rw [List.getElem_append_right (by rw [hlen]; wr_omega)]
          simp only [hlen, show 4 * i + 1 - 4 * i = 1 by wr_omega, List.getElem_cons_succ,
            List.getElem_cons_zero]
  exact ⟨flatContactWords_length bounds n, (hget n hi).1, (hget n hi).2⟩

private lemma block_three_eq (a : ℕ) :
    Assn.block a 3 = (⨆ x, a ↦ x) * (⨆ y, a + 1 ↦ y) * (⨆ z, a + 2 ↦ z) := by
  have h1 : ∀ p : ℕ, Assn.block p 1 = ⨆ v, p ↦ v := fun p => by
    rw [Assn.block_succ, Assn.block_zero]; simp
  rw [show (3 : ℕ) = (1 + 1) + 1 by rfl, Assn.block_add, Assn.block_add, h1, h1, h1]

theorem flatReadAlignWitnesses_meets {w : ℕ} {p : Program} {f headerP fillP labelP : ℕ}
    (hp : p.procs[f]? = some (flatReadAlignWitnesses headerP fillP labelP))
    (hheader : Meets w p headerP ((flatPathHeaderSpec w).withCost fun _ _ => 100))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hlabel : Meets w p labelP ((flatLabelSliceSpec w).withCost fun x _ => 50 * x.2.2.2.1 + 30)) :
    Meets w p f ((flatReadAlignWitnessesSpec w).withCost fun x _ =>
      14 * x.2.1.length + 50 * x.1.encode.length + 450) := by
  sep_enter ⟨P, oldMark, bounds⟩ with hw h3 hbounds htx hhdr hct hx0 hwout
  obtain ⟨htx_split, htx_len⟩ := tx_split3 tx P h3
  wr_set Q0 := P.paths.getD 0 ⟨[], []⟩
  wr_set Q1 := P.paths.getD 1 ⟨[], []⟩
  wr_set Q2 := P.paths.getD 2 ⟨[], []⟩
  obtain ⟨hb0a, hb0b, hb0v⟩ := hbounds 0 (by wr_omega)
  obtain ⟨hb1a, hb1b, hb1v⟩ := hbounds 1 (by wr_omega)
  obtain ⟨hb2a, hb2b, hb2v⟩ := hbounds 2 (by wr_omega)
  obtain ⟨hct_len, hct00', hct01'⟩ := contacts_getElem_eq bounds (show 0 < P.paths.length by wr_omega)
  obtain ⟨_, hct10', _⟩ := contacts_getElem_eq bounds (show 1 < P.paths.length by wr_omega)
  obtain ⟨_, hct20', _⟩ := contacts_getElem_eq bounds (show 2 < P.paths.length by wr_omega)
  have hct00 : (flatContactWords bounds P.paths.length)[0]'(by wr_omega) = (bounds 0).1 := hct00'
  have hct01 : (flatContactWords bounds P.paths.length)[1]'(by wr_omega) = (bounds 0).2.1 := hct01'
  have hct10 : (flatContactWords bounds P.paths.length)[4]'(by wr_omega) = (bounds 1).1 := hct10'
  have hct20 : (flatContactWords bounds P.paths.length)[8]'(by wr_omega) = (bounds 2).1 := hct20'
  have h0le : (bounds 0).2.1 ≤ Q0.verts.length := hb0b
  have h0lt : (bounds 0).1 < Q0.verts.length := by wr_omega
  have h1le : (bounds 1).2.1 ≤ Q1.verts.length := hb1b
  have h1lt : (bounds 1).1 < Q1.verts.length := by wr_omega
  have h2le : (bounds 2).2.1 ≤ Q2.verts.length := hb2b
  have h2lt : (bounds 2).1 < Q2.verts.length := by wr_omega
  have hQ0_len : Q0.verts.length ≤ Q0.encode.length := by simp [Path.encode, encList]; wr_omega
  sep_apply htx_split
  sep_apply (block_three_eq wout)
  sep_step -- pos := tx + 1
  -- Path 0
  sep_step from Q0
  sep_apply (path_encode_split (tx + 1) Q0)
  sep_step -- vp := mem[hdr]
  subst hvp
  sep_step -- lo := mem[contacts]
  sep_step -- hi := mem[contacts + 1]
  rw [hct00] at hlo; rw [hct01] at hhi; subst hlo hhi
  sep_step -- v0 := mem[vp + lo]
  sep_step -- mem[wout] := v0
  sep_step from (oldMark, 0)
  have hidx0 : ∀ t < (bounds 0).2.1 - (bounds 0).1,
      Q0.verts.getD ((bounds 0).1 + t) 0 < (List.replicate oldMark.length 0).length := by
    intro t ht; rw [List.length_replicate]
    have hj : (bounds 0).1 + t < Q0.verts.length := by dsimp only [Q0] at *; wr_omega
    rw [List.getD_eq_getElem _ _ hj]; exact hb0v _ (List.getElem_mem hj)
  sep_step from (Q0.verts, List.replicate oldMark.length 0, (bounds 0).1, (bounds 0).2.1 - (bounds 0).1, 1)
  sep_apply (flatPathDescriptor_le_block hdr (tx + 1) Q0)
  sep_apply (path_encode_split (tx + 1) Q0).symm
  -- Path 1
  sep_step from Q1
  sep_apply (path_encode_split (tx + 1 + Q0.encode.length) Q1)
  sep_step -- vp := mem[hdr]
  sep_step -- lo := mem[contacts + 4]
  rw [hct10] at hlo; subst hlo
  sep_step -- v1 := mem[vp + lo]
  sep_step -- mem[wout + 1] := v1
  sep_apply (flatPathDescriptor_le_block hdr (tx + 1 + Q0.encode.length) Q1)
  sep_apply (path_encode_split (tx + 1 + Q0.encode.length) Q1).symm
  -- Path 2
  sep_step from Q2
  sep_apply (path_encode_split (tx + 1 + Q0.encode.length + Q1.encode.length) Q2)
  sep_step -- vp := mem[hdr]
  sep_step -- lo := mem[contacts + 8]
  rw [hct20] at hlo; subst hlo
  sep_step -- v2 := mem[vp + lo]
  sep_step -- mem[wout + 2] := v2
  sep_apply (flatPathDescriptor_le_block hdr (tx + 1 + Q0.encode.length + Q1.encode.length) Q2)
  sep_apply (path_encode_split (tx + 1 + Q0.encode.length + Q1.encode.length) Q2).symm
  sep_apply htx_split.symm
  have hv0_eq : Q0.verts[(bounds 0).1]'(by dsimp only [Q0] at *; wr_omega) = Q0.verts.getD (bounds 0).1 0 :=
    (List.getD_eq_getElem _ _ _).symm
  have hv1_eq : Q1.verts[(bounds 1).1]'(by dsimp only [Q1] at *; wr_omega) = Q1.verts.getD (bounds 1).1 0 :=
    (List.getD_eq_getElem _ _ _).symm
  have hv2_eq : Q2.verts[(bounds 2).1]'(by dsimp only [Q2] at *; wr_omega) = Q2.verts.getD (bounds 2).1 0 :=
    (List.getD_eq_getElem _ _ _).symm
  have hv0' : v0 = Q0.verts.getD (bounds 0).1 0 := hv0.trans hv0_eq
  have hv1' : v1 = Q1.verts.getD (bounds 1).1 0 := by
    rw [hv1, ← hv1_eq]; congr 1; wr_omega
  have hv2' : v2 = Q2.verts.getD (bounds 2).1 0 := by
    rw [hv2, ← hv2_eq]; congr 1; wr_omega
  rw [hv0', hv1', hv2']
  have hwout_join : (wout ↦ Q0.verts.getD (bounds 0).1 0) *
      (wout + 1 ↦ Q1.verts.getD (bounds 1).1 0) *
      (wout + 2 ↦ Q2.verts.getD (bounds 2).1 0) =
      Assn.list wout [Q0.verts.getD (bounds 0).1 0, Q1.verts.getD (bounds 1).1 0,
        Q2.verts.getD (bounds 2).1 0] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
    rw [show (1 + 1 : ℕ) = 2 by rfl]
    ac_rfl
  sep_apply hwout_join
  sep_run

/-! ## Bundled deterministic module for jump-elimination helpers -/

def flatJumpElimHelpersMod : Module String :=
  ⟨[("flat_je_fill", fun _ => fill),
    ("flat_je_path_header", fun _ => flatPathHeader),
    ("flat_je_label_slice", fun _ => flatLabelSlice),
    ("flat_je_lift_mask", fun idx => flatLiftMaskProc (idx "flat_je_fill")),
    ("flat_je_diff_mask", fun _ => flatDiffMaskProc),
    ("flat_je_union_mask", fun _ => flatUnionMaskProc),
    ("flat_je_surv_col_map", fun _ => flatSurvColMapProc),
    ("flat_je_remap_labels", fun _ => flatRemapLabelsProc),
    ("flat_je_unblocked_vert_mask", fun _ => flatUnblockedVertMaskProc),
    ("flat_je_merge_blocked12", fun _ => flatMergeBlocked12),
    ("flat_je_mark_hit_comps", fun idx => flatMarkHitComps (idx "flat_je_fill")),
    ("flat_je_mark_nbr_range", fun _ => flatMarkNbrRange),
    ("flat_je_mark_comp_nbr_cols", fun idx => flatMarkCompNbrCols (idx "flat_je_mark_nbr_range")),
    ("flat_je_read_align_witnesses", fun idx => flatReadAlignWitnesses
      (idx "flat_je_path_header") (idx "flat_je_fill") (idx "flat_je_label_slice"))]⟩

theorem flatJumpElimHelpersMod_deterministic :
    flatJumpElimHelpersMod.NoRand ∧ flatJumpElimHelpersMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatJumpElimHelpersMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [fill, flatPathHeader, flatLabelSlice, flatLiftMaskProc, flatDiffMaskProc,
        flatUnionMaskProc, flatSurvColMapProc, flatRemapLabelsProc, flatUnblockedVertMaskProc,
        flatMergeBlocked12, flatMarkHitComps, flatMarkNbrRange, flatMarkCompNbrCols,
        flatReadAlignWitnesses, forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall
