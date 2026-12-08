module

public import MinorDecomp.Society.DiskAlgoParts3
public import MinorDecomp.Society.DiskAlgoParts4
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (A vortex-free disk test) — Word-RAM subroutines, part 5

This file implements and verifies the cell-encoding streaming helpers and the three cell-family
emitters matching `diskOutputCells` (`MinorDecomp/Society/DiskBuildMath.lean`) and `diskGroupPlan`
(`MinorDecomp/Society/DiskGroupMath.lean`), plus the linear bound on `(diskOutputRendition …).encode.length`:

1. `emitRunAdj`: streams `((listSlice recs i j).map fun r => r.getD kf 0 / dv).flatMap F` using
   `copyAdjSlice` (`DiskAlgoParts3.lean`), shared by all three cell families.
2. `emitRunOrigE`: streams `(listSlice recs i j).map fun r => origE.getD (r.getD kf 0 / 3) 0`,
   shared by 2-terminal edge cells and 1-terminal loop cells.
3. `emitOneCell3` / `emitCells3`, `emitOneCell2` / `emitCells2`, `emitOneCell10` / `emitCells10`:
   exact word-RAM emitters for the three cell families of `diskOutputCells`.
4. `diskGroupPlan_encode_length_le`: linear size bound on `(diskOutputRendition …).encode.length`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

/-! ## Section 1: Pure slice and separation helpers -/

private lemma free_split_add2 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  unfold Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_split_1 (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  change Assn.list a [0] = _; simp [Assn.list_cons, Assn.list_nil]

private lemma free_split_2 (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  change Assn.list a [0, 0] = _; simp [Assn.list_cons, Assn.list_nil]

private lemma free_split_3 (a : ℕ) :
    Assn.free a 3 = (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) := by
  change Assn.list a [0, 0, 0] = _
  simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]; ac_rfl

private lemma free_split_4 (a : ℕ) :
    Assn.free a 4 = (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) := by
  change Assn.list a [0, 0, 0, 0] = _
  simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]; ac_rfl

private lemma list_of_1 (a x : ℕ) : (a ↦ x) = Assn.list a [x] := by
  simp [Assn.list_cons, Assn.list_nil]

private lemma list_of_2 (a x y : ℕ) : (a ↦ x) * (a + 1 ↦ y) = Assn.list a [x, y] := by
  simp [Assn.list_cons, Assn.list_nil]

private lemma list_of_3 (a x y z : ℕ) :
    (a ↦ x) * (a + 1 ↦ y) * (a + 2 ↦ z) = Assn.list a [x, y, z] := by
  simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]; ac_rfl

private lemma list_of_4 (a x0 x1 x2 x3 : ℕ) :
    (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) = Assn.list a [x0, x1, x2, x3] := by
  simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]; ac_rfl

private lemma ite_pos''' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_neg''' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private lemma listSlice_zero {α : Type*} (xs : List α) (i : ℕ) :
    listSlice xs i i = [] := by
  simp [listSlice]

private lemma listSlice_succ {α : Type*} (d : α) {xs : List α} {i t : ℕ}
    (ht : i + t < xs.length) :
    listSlice xs i (i + (t + 1)) = listSlice xs i (i + t) ++ [xs.getD (i + t) d] := by
  unfold listSlice
  rw [show i + (t + 1) - i = t + 1 by wr_omega, show i + t - i = t by wr_omega,
    List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem ht,
    Option.toList_some, List.getD_eq_getElem _ _ ht]

private lemma posRotOrigList_getElem5 {P : PosRot} {d : ℕ} (hd : d < 2 * P.m) :
    (posRotOrigList P)[d]'(by simp [posRotOrigList]; exact hd) = P.origin d := by
  simp [posRotOrigList]

private lemma flatten_getElem_rec5 {m : ℕ} {L : List (List ℕ)} (hU : Uniform m L)
    (j kf : ℕ) {idx : ℕ} (hidx : idx = j * m + kf) (hj : j < L.length) (hkf : kf < m)
    (hlt : idx < L.flatten.length) :
    L.flatten[idx]'hlt = (L.getD j []).getD kf 0 := by
  subst hidx
  rw [List.getD_eq_getElem _ _ hj, ← hU.getD_key 0 hj hkf hlt]

/-! ## Section 2: `emitRunAdj` and `emitRunOrigE` -/

/-- Stream `((listSlice recs i j).map fun r => r.getD kf 0 / dv).flatMap F` into `outPtr ..`,
returning the total number of words written. -/
wram_def emitRunAdj (copyP : ℕ) (rp, pOff, cnt, wRec, dv, fOff, fLst, outPtr) {
  pos := 0
  for t in 0 .. cnt {
    c := mem[rp + pOff] / dv
    pos := copyP(fOff, fLst, c, outPtr, pos)
    pOff := pOff + wRec
    c := 0
  }
  return pos
}

def emitRunAdjSpec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × (ℕ → List ℕ)) where
  pre := fun (recs, i, j, wRec, kf, dv, nF, F) args =>
    ⨆ (rp : ℕ) (fOff : ℕ) (fLst : ℕ) (outPtr : ℕ),
    let out := ((listSlice recs i j).map fun r => r.getD kf 0 / dv).flatMap F
    ⌜args = [rp, i * wRec + kf, j - i, wRec, dv, fOff, fLst, outPtr] ∧
      Uniform wRec recs ∧ i ≤ j ∧ j ≤ recs.length ∧ kf < wRec ∧ 0 < dv ∧
      (∀ t, i ≤ t → t < j → (recs.getD t []).getD kf 0 / dv < nF) ∧
      rp + recs.length * wRec + wRec < 2 ^ w ∧
      fOff + nF + 1 < 2 ^ w ∧ fLst + start F nF < 2 ^ w ∧
      outPtr + out.length + 1 < 2 ^ w ∧ wRec < 2 ^ w ∧ dv < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.adj fOff fLst nF F * Assn.free outPtr out.length
  post := fun (recs, i, j, wRec, kf, dv, nF, F) args v =>
    ⨆ (rp : ℕ) (fOff : ℕ) (fLst : ℕ) (outPtr : ℕ),
    let out := ((listSlice recs i j).map fun r => r.getD kf 0 / dv).flatMap F
    ⌜args = [rp, i * wRec + kf, j - i, wRec, dv, fOff, fLst, outPtr] ∧ v = out.length⌝ *
    Assn.list rp recs.flatten * Assn.adj fOff fLst nF F * Assn.list outPtr out

theorem emitRunAdj_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hproc : p.procs[f]? = some (emitRunAdj copyP))
    (hcopy : Meets w p copyP ((copyAdjSliceSpec w).withCost fun x _ => 50 * (x.2.1 x.2.2.1).length + 45)) :
    Meets w p f ((emitRunAdjSpec w).withCost fun x _ =>
      let (recs, i, j, _, kf, dv, _, F) := x
      let out := ((listSlice recs i j).map fun r => r.getD kf 0 / dv).flatMap F
      110 * (j - i) + 55 * out.length + 40) := by
  sep_enter ⟨recs, i, j, wRec, kf, dv, nF, F⟩ with hU hij hjlen hkf hdv hc_lt hrp hfO hfL hout hwR hdvW hw1
  have hfl : recs.flatten.length = recs.length * wRec := hU.length_flatten
  wr_set pref : ℕ → List ℕ := fun t => ((listSlice recs i (i + t)).map fun r => r.getD kf 0 / dv).flatMap F
  wr_set out := ((listSlice recs i j).map fun r => r.getD kf 0 / dv).flatMap F
  have hpref0 : pref 0 = [] := by simp [pref, listSlice_zero]
  have hpref_end : pref (j - i) = out := by
    simp only [pref, out, show i + (j - i) = j by wr_omega]
  have hpref_step : ∀ t, t < j - i →
      pref (t + 1) = pref t ++ F ((recs.getD (i + t) []).getD kf 0 / dv) := by
    intro t ht
    dsimp only [pref]
    rw [listSlice_succ [] (by wr_omega), List.map_append, List.map_singleton,
      List.flatMap_append, List.flatMap_singleton]
  have hpref_le : ∀ t, t ≤ j - i → (pref t).length ≤ out.length := by
    intro t ht
    have hdiff : ∀ d, t + d ≤ j - i → (pref t).length ≤ (pref (t + d)).length := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by wr_omega)
        have h2 := hpref_step (t + d) (by wr_omega)
        rw [show t + (d + 1) = (t + d) + 1 by wr_omega, h2, List.length_append]
        wr_omega
    have := hdiff (j - i - t) (by wr_omega)
    rwa [show t + (j - i - t) = j - i by wr_omega, hpref_end] at this
  sep_apply (show Assn.free outPtr out.length =
      Assn.list outPtr (pref 0) * Assn.free (outPtr + (pref 0).length) (out.length - (pref 0).length) by
    rw [hpref0]; simp)
  sep_step -- pos := 0
  sep_for fun t =>
    ⟨[rp, (i + t) * wRec + kf, j - i, wRec, dv, fOff, fLst, outPtr, (pref t).length, t, 0],
      t ≤ j - i,
      95 * ((j - i) - t) + 55 * (out.length - (pref t).length) + 15,
      [Assn.list rp recs.flatten, Assn.adj fOff fLst nF F,
       Assn.list outPtr (pref t),
       Assn.free (outPtr + (pref t).length) (out.length - (pref t).length)]⟩
  · have hpt_le := hpref_le t (by wr_omega)
    have hpt1_le := hpref_le (t + 1) (by wr_omega)
    have hstep := hpref_step t hhi
    have hlen1 : (pref (t + 1)).length = (pref t).length + (F ((recs.getD (i + t) []).getD kf 0 / dv)).length := by
      rw [hstep, List.length_append]
    have hit_lt : i + t < recs.length := by wr_omega
    have hidx_lt : (i + t) * wRec + kf < recs.flatten.length := by
      rw [hfl]
      have hmul := Nat.mul_le_mul_right wRec hit_lt
      rw [Nat.succ_mul] at hmul; wr_omega
    have hc_lt_t : (recs.getD (i + t) []).getD kf 0 / dv < nF := hc_lt (i + t) (by wr_omega) (by wr_omega)
    have hsplit :
        Assn.free (outPtr + (pref t).length) (out.length - (pref t).length) =
        Assn.free (outPtr + (pref t).length) (F ((recs.getD (i + t) []).getD kf 0 / dv)).length *
        Assn.free (outPtr + (pref (t + 1)).length) (out.length - (pref (t + 1)).length) := by
      have h1 := free_split_add2 (outPtr + (pref t).length)
        (F ((recs.getD (i + t) []).getD kf 0 / dv)).length (out.length - (pref (t + 1)).length)
      rw [show out.length - (pref t).length =
        (F ((recs.getD (i + t) []).getD kf 0 / dv)).length + (out.length - (pref (t + 1)).length) by wr_omega,
        h1, show outPtr + (pref t).length + (F ((recs.getD (i + t) []).getD kf 0 / dv)).length =
          outPtr + (pref (t + 1)).length by wr_omega]
    sep_step; rw [flatten_getElem_rec5 hU (i + t) kf rfl hit_lt hkf] at hc; subst hc
    sep_apply hsplit
    sep_step from (nF, F, (recs.getD (i + t) []).getD kf 0 / dv, (pref t).length) -- copyP
    have hcat :
        Assn.list outPtr (pref t) *
        Assn.list (outPtr + (pref t).length) (F ((recs.getD (i + t) []).getD kf 0 / dv)) =
        Assn.list outPtr (pref (t + 1)) := by
      rw [← Assn.list_append, hstep]
    sep_apply hcat
    have hp_next : (i + t) * wRec + kf + wRec = (i + (t + 1)) * wRec + kf := by
      rw [show i + (t + 1) = (i + t) + 1 by wr_omega, Nat.succ_mul]; wr_omega
    sep_run
  · sep_apply (show Assn.list outPtr (pref (j - i)) = Assn.list outPtr out by rw [hpref_end])
    sep_apply (show Assn.free (outPtr + (pref (j - i)).length) (out.length - (pref (j - i)).length) = 1 by
      rw [hpref_end, Nat.sub_self]; simp [Assn.free])
    sep_step
    · rw [hpref_end]; wr_omega
    · rw [hpref_end]

/-- Stream `(listSlice recs i j).map fun r => origE.getD (r.getD kf 0 / 3) 0` into `outPtr ..`,
returning `j - i`. -/
wram_def emitRunOrigE (rp, pOff, cnt, wRec, origE, outPtr) {
  for t in 0 .. cnt {
    e := mem[rp + pOff] / 3
    v := mem[origE + e]
    mem[outPtr + t] := v
    pOff := pOff + wRec
    e := 0; v := 0
  }
  return cnt
}

def emitRunOrigESpec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (recs, i, j, wRec, kf, origE) args =>
    ⨆ (rp : ℕ) (oePtr : ℕ) (outPtr : ℕ),
    ⌜args = [rp, i * wRec + kf, j - i, wRec, oePtr, outPtr] ∧
      Uniform wRec recs ∧ i ≤ j ∧ j ≤ recs.length ∧ kf < wRec ∧
      (∀ t, i ≤ t → t < j → (recs.getD t []).getD kf 0 / 3 < origE.length) ∧
      rp + recs.length * wRec + wRec < 2 ^ w ∧
      oePtr + origE.length < 2 ^ w ∧
      outPtr + (j - i) + 1 < 2 ^ w ∧ wRec < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.list oePtr origE * Assn.free outPtr (j - i)
  post := fun (recs, i, j, wRec, kf, origE) args v =>
    ⨆ (rp : ℕ) (oePtr : ℕ) (outPtr : ℕ),
    let out := (listSlice recs i j).map fun r => origE.getD (r.getD kf 0 / 3) 0
    ⌜args = [rp, i * wRec + kf, j - i, wRec, oePtr, outPtr] ∧ v = j - i⌝ *
    Assn.list rp recs.flatten * Assn.list oePtr origE * Assn.list outPtr out

theorem emitRunOrigE_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitRunOrigE) :
    Meets w p f ((emitRunOrigESpec w).withCost fun x _ => 80 * (x.2.2.1 - x.2.1) + 35) := by
  sep_enter ⟨recs, i, j, wRec, kf, origE⟩ with hU hij hjlen hkf he_lt hrp hoe hout hwR hw3
  have hfl : recs.flatten.length = recs.length * wRec := hU.length_flatten
  wr_set pref : ℕ → List ℕ := fun t => (listSlice recs i (i + t)).map fun r => origE.getD (r.getD kf 0 / 3) 0
  have hpref0 : pref 0 = [] := by simp [pref, listSlice_zero]
  have hpref_len : ∀ t, t ≤ j - i → (pref t).length = t := by
    intro t ht
    simp only [pref, listSlice, List.length_map, List.length_take, List.length_drop]; wr_omega
  have hpref_end : pref (j - i) = (listSlice recs i j).map fun r => origE.getD (r.getD kf 0 / 3) 0 := by
    simp only [pref, show i + (j - i) = j by wr_omega]
  sep_apply (show Assn.free outPtr (j - i) =
      Assn.list outPtr (pref 0) * Assn.free (outPtr + 0) ((j - i) - 0) by rw [hpref0]; simp)
  sep_for fun t =>
    ⟨[rp, (i + t) * wRec + kf, j - i, wRec, oePtr, outPtr, t, 0, 0],
      t ≤ j - i, 65 * ((j - i) - t) + 15,
      [Assn.list rp recs.flatten, Assn.list oePtr origE,
       Assn.list outPtr (pref t), Assn.free (outPtr + t) ((j - i) - t)]⟩
  · have hit_lt : i + t < recs.length := by wr_omega
    have hidx_lt : (i + t) * wRec + kf < recs.flatten.length := by
      rw [hfl]
      have hmul := Nat.mul_le_mul_right wRec hit_lt
      rw [Nat.succ_mul] at hmul; wr_omega
    have he_lt_t : (recs.getD (i + t) []).getD kf 0 / 3 < origE.length :=
      he_lt (i + t) (by wr_omega) (by wr_omega)
    have hsp1 : Assn.free (outPtr + t) ((j - i) - t) =
        (outPtr + t ↦ 0) * Assn.free (outPtr + (t + 1)) ((j - i) - (t + 1)) := by
      have h1 := free_split_add2 (outPtr + t) 1 ((j - i) - (t + 1))
      rw [show (j - i) - t = 1 + ((j - i) - (t + 1)) by wr_omega, h1, free_split_1, Nat.add_assoc]
    sep_apply hsp1
    sep_step; rw [flatten_getElem_rec5 hU (i + t) kf rfl hit_lt hkf] at he; subst he
    sep_step; rw [← List.getD_eq_getElem origE 0 he_lt_t] at hv; subst hv
    sep_step -- write
    have hcat : Assn.list outPtr (pref t) *
        (outPtr + t ↦ origE.getD ((recs.getD (i + t) []).getD kf 0 / 3) 0) =
        Assn.list outPtr (pref (t + 1)) := by
      have hstep : pref (t + 1) = pref t ++ [origE.getD ((recs.getD (i + t) []).getD kf 0 / 3) 0] := by
        dsimp only [pref]; rw [listSlice_succ [] hit_lt, List.map_append, List.map_singleton]
      rw [hstep, Assn.list_append, hpref_len t (by wr_omega), list_of_1]
    sep_apply hcat
    have hp_next : (i + t) * wRec + kf + wRec = (i + (t + 1)) * wRec + kf := by
      rw [show i + (t + 1) = (i + t) + 1 by wr_omega, Nat.succ_mul]; wr_omega
    sep_run
  · sep_apply (show Assn.list outPtr (pref (j - i)) =
        Assn.list outPtr ((listSlice recs i j).map fun r => origE.getD (r.getD kf 0 / 3) 0) by
      rw [hpref_end])
    sep_apply (show Assn.free (outPtr + (j - i)) ((j - i) - (j - i)) = 1 by
      rw [Nat.sub_self]; simp [Assn.free])
    sep_step

/-! ## Section 3: Single-cell emitters (`emitOneCell3`, `emitOneCell2`, `emitOneCell10`) -/

/-- Emit `{ mkCell3 P_0 origV V E recs i j curZ with face := 2 * parEnter[curZ] }.encode` into
`outPtr`, returning its exact encoded length. -/
wram_def emitOneCell3 (stepP runAdjP : ℕ)
    (rp, i, j, curZ, p0Next, p0Orig, origV, parEnt, vO, vL, eO, eL, outPtr) {
  z1 := stepP(p0Next, curZ)
  z2 := stepP(p0Next, z1)
  u0 := mem[p0Orig + curZ]
  v0 := mem[origV + u0]
  u1 := mem[p0Orig + z1]
  v1 := mem[origV + u1]
  u2 := mem[p0Orig + z2]
  v2 := mem[origV + u2]
  mem[outPtr] := 3
  mem[outPtr + 1] := v0
  mem[outPtr + 2] := v1
  mem[outPtr + 3] := v2
  mem[outPtr + 5] := v0
  mem[outPtr + 6] := v1
  mem[outPtr + 7] := v2
  pOff := i + i + i + i + 3
  cnt := j - i
  dv := runAdjP(rp, pOff, cnt, 4, 2, vO, vL, outPtr + 8)
  mem[outPtr + 4] := 3 + dv
  ePos := 8 + dv
  de := runAdjP(rp, pOff, cnt, 4, 2, eO, eL, outPtr + ePos + 1)
  mem[outPtr + ePos] := de
  fc := mem[parEnt + curZ]
  mem[outPtr + ePos + 1 + de] := fc + fc
  return ePos + 2 + de
}

def emitOneCell3Spec (w : ℕ) :
    Spec (PosRot × List ℕ × List ℕ × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) ×
      List (List ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (P_0, origV, parEnt, numC, V, E, recs, i, j, curZ) args =>
    ⨆ (rp : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (ovPtr : ℕ) (pePtr : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let cell : Cell := { mkCell3 P_0 origV V E recs i j curZ with face := 2 * parEnt.getD curZ 0 }
    ⌜args = [rp, i, j, curZ, p0Next, p0Orig, ovPtr, pePtr, vO, vL, eO, eL, outPtr] ∧
      P_0.IsValid ∧ P_0.n = origV.length ∧ parEnt.length = 2 * P_0.m ∧
      curZ < 2 * P_0.m ∧ Uniform 4 recs ∧ i ≤ j ∧ j ≤ recs.length ∧
      (∀ t, i ≤ t → t < j → (recs.getD t []).getD 3 0 / 2 < numC) ∧
      rp + recs.length * 4 + 4 < 2 ^ w ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ pePtr + 2 * P_0.m < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      outPtr + cell.encode.length + 1 < 2 ^ w ∧
      2 * parEnt.getD curZ 0 + 1 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.list p0Next (posRotNextList P_0) *
    Assn.list p0Orig (posRotOrigList P_0) * Assn.list ovPtr origV * Assn.list pePtr parEnt *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.free outPtr cell.encode.length
  post := fun (P_0, origV, parEnt, numC, V, E, recs, i, j, curZ) args v =>
    ⨆ (rp : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (ovPtr : ℕ) (pePtr : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let cell : Cell := { mkCell3 P_0 origV V E recs i j curZ with face := 2 * parEnt.getD curZ 0 }
    ⌜args = [rp, i, j, curZ, p0Next, p0Orig, ovPtr, pePtr, vO, vL, eO, eL, outPtr] ∧
      v = cell.encode.length⌝ *
    Assn.list rp recs.flatten * Assn.list p0Next (posRotNextList P_0) *
    Assn.list p0Orig (posRotOrigList P_0) * Assn.list ovPtr origV * Assn.list pePtr parEnt *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.list outPtr cell.encode

set_option maxHeartbeats 400000 in
theorem emitOneCell3_meets {w : ℕ} {p : Program} {f stepP runAdjP : ℕ}
    (hproc : p.procs[f]? = some (emitOneCell3 stepP runAdjP))
    (hstep : Meets w p stepP ((evenStepSpec w).withCost fun _ _ => 30))
    (hradj : Meets w p runAdjP ((emitRunAdjSpec w).withCost fun x _ =>
      let (recs, i, j, _, kf, dv, _, F) := x
      let out := ((listSlice recs i j).map fun r => r.getD kf 0 / dv).flatMap F
      110 * (j - i) + 55 * out.length + 40)) :
    Meets w p f ((emitOneCell3Spec w).withCost fun x _ =>
      let (P_0, origV, parEnt, _, V, E, recs, i, j, curZ) := x
      let cell : Cell := { mkCell3 P_0 origV V E recs i j curZ with face := 2 * parEnt.getD curZ 0 }
      230 * (j - i) + 55 * cell.encode.length + 280) := by
  sep_enter ⟨P_0, origV, parEnt, numC, V, E, recs, i, j, curZ⟩ with
    hP0 hPn hpeL hcurZ hU hij hjlen hc_lt hrp hpN hpO hov hpe hvO hvL heO heL hout hfcW hw4
  have hz1_lt : evenFaceNext P_0 curZ < 2 * P_0.m := evenFaceNext_lt hP0 hcurZ
  have hz2_lt : evenFaceNext P_0 (evenFaceNext P_0 curZ) < 2 * P_0.m := evenFaceNext_lt hP0 hz1_lt
  have hu0_lt : P_0.origin curZ < origV.length := by rw [← hPn]; exact P_0.origin_lt hP0 hcurZ
  have hu1_lt : P_0.origin (evenFaceNext P_0 curZ) < origV.length := by rw [← hPn]; exact P_0.origin_lt hP0 hz1_lt
  have hu2_lt : P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 curZ)) < origV.length := by
    rw [← hPn]; exact P_0.origin_lt hP0 hz2_lt
  have hloO : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  wr_set v0 := origV.getD (P_0.origin curZ) 0
  wr_set v1 := origV.getD (P_0.origin (evenFaceNext P_0 curZ)) 0
  wr_set v2 := origV.getD (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 curZ))) 0
  wr_set cs := (listSlice recs i j).map fun r => r.getD 3 0 / 2
  wr_set vs := cs.flatMap V
  wr_set es := cs.flatMap E
  wr_set cell : Cell := { mkCell3 P_0 origV V E recs i j curZ with face := 2 * parEnt.getD curZ 0 }
  have hcell_len_eq : (Cell.mk (mkCell3 P_0 origV V E recs i j curZ).ports
      (mkCell3 P_0 origV V E recs i j curZ).verts
      (mkCell3 P_0 origV V E recs i j curZ).edges
      (2 * parEnt.getD curZ 0)).encode.length = cell.encode.length := rfl
  have hcell_enc : cell.encode = [3, v0, v1, v2] ++ [3 + vs.length, v0, v1, v2] ++ vs ++ [es.length] ++ es ++ [2 * parEnt.getD curZ 0] := by
    have hvl : (v0 :: v1 :: v2 :: vs).length = 3 + vs.length := by simp; wr_omega
    simp only [cell, mkCell3, Cell.encode, encList, v0, v1, v2, cs, vs, es,
      List.append_assoc, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [show vs.length + 1 + 1 + 1 = 3 + vs.length by wr_omega]
  have hcell_len : cell.encode.length = 8 + vs.length + 1 + es.length + 1 := by
    simp only [hcell_enc, List.length_append, List.length_cons, List.length_nil]
  have hsplit_free :
      Assn.free outPtr cell.encode.length =
      (outPtr ↦ 0) * (outPtr + 1 ↦ 0) * (outPtr + 2 ↦ 0) * (outPtr + 3 ↦ 0) *
      (outPtr + 4 ↦ 0) * (outPtr + 5 ↦ 0) * (outPtr + 6 ↦ 0) * (outPtr + 7 ↦ 0) *
      Assn.free (outPtr + 8) vs.length *
      (outPtr + (8 + vs.length) ↦ 0) *
      Assn.free (outPtr + (8 + vs.length) + 1) es.length *
      (outPtr + (8 + vs.length) + 1 + es.length ↦ 0) := by
    rw [hcell_len]
    have h1 := free_split_add2 outPtr 4 (4 + vs.length + 1 + es.length + 1)
    have h2 := free_split_add2 (outPtr + 4) 4 (vs.length + 1 + es.length + 1)
    have h3 := free_split_add2 (outPtr + 8) vs.length (1 + es.length + 1)
    have h4 := free_split_add2 (outPtr + (8 + vs.length)) 1 (es.length + 1)
    have h5 := free_split_add2 (outPtr + (8 + vs.length) + 1) es.length 1
    rw [show 8 + vs.length + 1 + es.length + 1 = 4 + (4 + vs.length + 1 + es.length + 1) by wr_omega, h1,
      show 4 + vs.length + 1 + es.length + 1 = 4 + (vs.length + 1 + es.length + 1) by wr_omega, h2,
      show outPtr + 4 + 4 = outPtr + 8 by wr_omega,
      show vs.length + 1 + es.length + 1 = vs.length + (1 + es.length + 1) by wr_omega, h3,
      show outPtr + 8 + vs.length = outPtr + (8 + vs.length) by wr_omega,
      show 1 + es.length + 1 = 1 + (es.length + 1) by wr_omega, h4, h5,
      free_split_4, free_split_4, free_split_1, free_split_1,
      show outPtr + 4 + 1 = outPtr + 5 by wr_omega,
      show outPtr + 4 + 2 = outPtr + 6 by wr_omega,
      show outPtr + 4 + 3 = outPtr + 7 by wr_omega]
    ac_rfl
  sep_apply hsplit_free
  sep_step from (P_0, curZ) -- z1
  sep_step from (P_0, evenFaceNext P_0 curZ) -- z2
  subst hz2
  sep_step; rw [posRotOrigList_getElem5 hcurZ] at hu0; subst hu0
  sep_step with hv0_eq; rw [← List.getD_eq_getElem origV 0 hu0_lt] at hv0_eq; subst hv0_eq
  sep_step; rw [posRotOrigList_getElem5 hz1_lt] at hu1; subst hu1
  sep_step with hv1_eq; rw [← List.getD_eq_getElem origV 0 hu1_lt] at hv1_eq; subst hv1_eq
  sep_step; rw [posRotOrigList_getElem5 hz2_lt] at hu2; subst hu2
  sep_step with hv2_eq; rw [← List.getD_eq_getElem origV 0 hu2_lt] at hv2_eq; subst hv2_eq
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- 7 writes
  sep_step -- pOff
  sep_step -- cnt
  have hvs_eq : (List.flatMap V (List.map (fun r => r.getD 3 0 / 2) (listSlice recs i j))).length = vs.length := rfl
  have hes_eq : (List.flatMap E (List.map (fun r => r.getD 3 0 / 2) (listSlice recs i j))).length = es.length := rfl
  have hpar_eq : parEnt[curZ]'(by wr_omega) = parEnt.getD curZ 0 := (List.getD_eq_getElem parEnt 0 (by wr_omega)).symm
  sep_step from (recs, i, j, 4, 3, 2, numC, V) -- dv
  subst hdv
  sep_step -- mem[outPtr + 4] := 3 + dv
  sep_step -- ePos
  subst hePos
  sep_step from (recs, i, j, 4, 3, 2, numC, E) -- de
  subst hde
  sep_step -- mem[outPtr + ePos] := de
  sep_step -- fc := mem[parEnt + curZ]
  sep_step -- mem[outPtr + ePos + 1 + de] := fc + fc
  have hmerge :
      (outPtr ↦ 3) * (outPtr + 1 ↦ v0) * (outPtr + 2 ↦ v1) * (outPtr + 3 ↦ v2) *
      (outPtr + 4 ↦ 3 + vs.length) * (outPtr + 5 ↦ v0) * (outPtr + 6 ↦ v1) * (outPtr + 7 ↦ v2) *
      Assn.list (outPtr + 8) vs *
      (outPtr + (8 + vs.length) ↦ es.length) *
      Assn.list (outPtr + (8 + vs.length) + 1) es *
      (outPtr + (8 + vs.length) + 1 + es.length ↦ parEnt[curZ]'(by wr_omega) + parEnt[curZ]'(by wr_omega)) =
      Assn.list outPtr cell.encode := by
    rw [← List.getD_eq_getElem parEnt 0 (by wr_omega), hcell_enc,
      show parEnt.getD curZ 0 + parEnt.getD curZ 0 = 2 * parEnt.getD curZ 0 by wr_omega]
    have ha : (outPtr ↦ 3) * (outPtr + 1 ↦ v0) * (outPtr + 2 ↦ v1) * (outPtr + 3 ↦ v2) =
        Assn.list outPtr [3, v0, v1, v2] := list_of_4 ..
    have hb : (outPtr + 4 ↦ 3 + vs.length) * (outPtr + 5 ↦ v0) * (outPtr + 6 ↦ v1) * (outPtr + 7 ↦ v2) =
        Assn.list (outPtr + 4) [3 + vs.length, v0, v1, v2] := by
      rw [show outPtr + 5 = outPtr + 4 + 1 by wr_omega, show outPtr + 6 = outPtr + 4 + 2 by wr_omega,
        show outPtr + 7 = outPtr + 4 + 3 by wr_omega]; exact list_of_4 ..
    have hre : Assn.list outPtr [3, v0, v1, v2] * (outPtr + 4 ↦ 3 + vs.length) *
        (outPtr + 5 ↦ v0) * (outPtr + 6 ↦ v1) * (outPtr + 7 ↦ v2) =
        Assn.list outPtr [3, v0, v1, v2] * Assn.list (outPtr + 4) [3 + vs.length, v0, v1, v2] := by
      rw [← hb]; ac_rfl
    rw [ha, hre, list_of_1 (outPtr + (8 + vs.length)), list_of_1 (outPtr + (8 + vs.length) + 1 + es.length)]
    simp only [Assn.list_append, List.length_append, List.length_cons, List.length_nil]
    rw [show outPtr + (4 + 4) = outPtr + 8 by wr_omega,
      show outPtr + (4 + 4 + vs.length) = outPtr + (8 + vs.length) by wr_omega,
      show outPtr + (4 + 4 + vs.length + 1) = outPtr + (8 + vs.length) + 1 by wr_omega,
      show outPtr + (4 + 4 + vs.length + 1 + es.length) = outPtr + (8 + vs.length) + 1 + es.length by wr_omega]
  sep_apply hmerge
  sep_step -- return

/-- Emit `{ mkCell2 origV origE V E recs i j with face := 4 * (m0 + q) }.encode` into `outPtr`,
returning its exact encoded length. -/
wram_def emitOneCell2 (runAdjP runOrigEP : ℕ)
    (rp, i, j, origV, origE, vO, vL, eO, eL, m0, q, outPtr) {
  base := i + i + i
  a := mem[rp + base]
  va := mem[origV + a]
  b := mem[rp + base + 1]
  vb := mem[origV + b]
  kd := mem[rp + base + 2] % 3
  mem[outPtr] := 2
  mem[outPtr + 1] := va
  mem[outPtr + 2] := vb
  cnt := j - i
  pOff := base + 2
  fc := m0 + q
  fc := fc + fc
  fc := fc + fc
  if kd == 1 {
    mem[outPtr + 4] := va
    mem[outPtr + 5] := vb
    dv := runAdjP(rp, pOff, cnt, 3, 3, vO, vL, outPtr + 6)
    mem[outPtr + 3] := 2 + dv
    ePos := 6 + dv
    de := runAdjP(rp, pOff, cnt, 3, 3, eO, eL, outPtr + ePos + 1)
    mem[outPtr + ePos] := de
    mem[outPtr + ePos + 1 + de] := fc
    return ePos + 2 + de
  } else {
    mem[outPtr + 3] := 2
    mem[outPtr + 4] := va
    mem[outPtr + 5] := vb
    mem[outPtr + 6] := cnt
    x := runOrigEP(rp, pOff, cnt, 3, origE, outPtr + 7)
    mem[outPtr + 7 + cnt] := fc
    return 8 + cnt
  }
}

def emitOneCell2Spec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) ×
      List (List ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (origV, origE, numC, V, E, recs, i, j, m0, q) args =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let cell : Cell := { mkCell2 origV origE V E recs i j with face := 4 * (m0 + q) }
    ⌜args = [rp, i, j, ovPtr, oePtr, vO, vL, eO, eL, m0, q, outPtr] ∧
      Uniform 3 recs ∧ i < j ∧ j ≤ recs.length ∧
      (recs.getD i []).getD 0 0 < origV.length ∧
      (recs.getD i []).getD 1 0 < origV.length ∧
      ((recs.getD i []).getD 2 0 % 3 = 1 →
        ∀ t, i ≤ t → t < j → (recs.getD t []).getD 2 0 / 3 < numC) ∧
      ((recs.getD i []).getD 2 0 % 3 ≠ 1 →
        ∀ t, i ≤ t → t < j → (recs.getD t []).getD 2 0 / 3 < origE.length) ∧
      rp + recs.length * 3 + 3 < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ oePtr + origE.length < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      outPtr + cell.encode.length + 1 < 2 ^ w ∧
      4 * (m0 + q) + 4 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.free outPtr cell.encode.length
  post := fun (origV, origE, numC, V, E, recs, i, j, m0, q) args v =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let cell : Cell := { mkCell2 origV origE V E recs i j with face := 4 * (m0 + q) }
    ⌜args = [rp, i, j, ovPtr, oePtr, vO, vL, eO, eL, m0, q, outPtr] ∧
      v = cell.encode.length⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.list outPtr cell.encode

set_option maxHeartbeats 400000 in
theorem emitOneCell2_meets {w : ℕ} {p : Program} {f runAdjP runOrigEP : ℕ}
    (hproc : p.procs[f]? = some (emitOneCell2 runAdjP runOrigEP))
    (hradj : Meets w p runAdjP ((emitRunAdjSpec w).withCost fun x _ =>
      let (recs, i, j, _, kf, dv, _, F) := x
      let out := ((listSlice recs i j).map fun r => r.getD kf 0 / dv).flatMap F
      110 * (j - i) + 55 * out.length + 40))
    (hroe : Meets w p runOrigEP ((emitRunOrigESpec w).withCost fun x _ =>
      80 * (x.2.2.1 - x.2.1) + 35)) :
    Meets w p f ((emitOneCell2Spec w).withCost fun x _ =>
      let (origV, origE, _, V, E, recs, i, j, m0, q) := x
      let cell : Cell := { mkCell2 origV origE V E recs i j with face := 4 * (m0 + q) }
      230 * (j - i) + 55 * cell.encode.length + 250) := by
  sep_enter ⟨origV, origE, numC, V, E, recs, i, j, m0, q⟩ with
    hU hij hjlen ha_lt hb_lt hkd1 hkd2 hrp hov hoe hvO hvL heO heL hout hfcW hw3
  have hfl : recs.flatten.length = recs.length * 3 := hU.length_flatten
  wr_set va := origV.getD ((recs.getD i []).getD 0 0) 0
  wr_set vb := origV.getD ((recs.getD i []).getD 1 0) 0
  wr_set kd := (recs.getD i []).getD 2 0 % 3
  wr_set ids := (listSlice recs i j).map fun r => r.getD 2 0 / 3
  wr_set cell : Cell := { mkCell2 origV origE V E recs i j with face := 4 * (m0 + q) }
  have hcell_len_eq : (Cell.mk (mkCell2 origV origE V E recs i j).ports
      (mkCell2 origV origE V E recs i j).verts
      (mkCell2 origV origE V E recs i j).edges
      (4 * (m0 + q))).encode.length = cell.encode.length := rfl
  have hids_len : ids.length = j - i := by
    simp only [ids, listSlice, List.length_map, List.length_take, List.length_drop]; wr_omega
  have hsplit_head :
      Assn.free outPtr cell.encode.length =
      (outPtr ↦ 0) * (outPtr + 1 ↦ 0) * (outPtr + 2 ↦ 0) *
      Assn.free (outPtr + 3) (cell.encode.length - 3) := by
    have hge3 : 3 ≤ cell.encode.length := by
      have := length_cell_encode cell; wr_omega
    have h1 := free_split_add2 outPtr 3 (cell.encode.length - 3)
    conv_lhs => rw [show cell.encode.length = 3 + (cell.encode.length - 3) by wr_omega]
    rw [h1, free_split_3]
  sep_apply hsplit_head
  sep_step -- base
  sep_step; rw [flatten_getElem_rec5 hU i 0 (by wr_omega) (by wr_omega) (by wr_omega)] at ha; subst ha
  sep_step with hva_eq; rw [← List.getD_eq_getElem origV 0 ha_lt] at hva_eq; subst hva_eq
  sep_step; rw [flatten_getElem_rec5 hU i 1 (by wr_omega) (by wr_omega) (by wr_omega)] at hb; subst hb
  sep_step with hvb_eq; rw [← List.getD_eq_getElem origV 0 hb_lt] at hvb_eq; subst hvb_eq
  sep_step with hkd_eq; rw [flatten_getElem_rec5 hU i 2 (by wr_omega) (by wr_omega) (by wr_omega)] at hkd_eq; subst hkd_eq
  sep_step; sep_step; sep_step -- terminals
  sep_step; sep_step -- cnt, pOff
  sep_step; sep_step; sep_step -- fc
  have hfc4 : fc + fc = 4 * (m0 + q) := by wr_omega
  sep_step -- if kd == 1
  · wr_set vs := ids.flatMap V
    wr_set es := ids.flatMap E
    have hcell_enc : cell.encode = [2, va, vb] ++ [2 + vs.length, va, vb] ++ vs ++ [es.length] ++ es ++ [4 * (m0 + q)] := by
      simp only [cell, mkCell2, ite_pos''' hcond, Cell.encode, encList, va, vb, ids, vs, es,
        List.length_cons, List.length_nil, List.append_assoc, List.cons_append, List.nil_append]
      rw [show vs.length + 1 + 1 = 2 + vs.length by wr_omega]
    have hcell_len : cell.encode.length = 6 + vs.length + 1 + es.length + 1 := by
      simp only [hcell_enc, List.length_append, List.length_cons, List.length_nil]
    have hsp_tail :
        Assn.free (outPtr + 3) (cell.encode.length - 3) =
        (outPtr + 3 ↦ 0) * (outPtr + 4 ↦ 0) * (outPtr + 5 ↦ 0) *
        Assn.free (outPtr + 6) vs.length *
        (outPtr + (6 + vs.length) ↦ 0) *
        Assn.free (outPtr + (6 + vs.length) + 1) es.length *
        (outPtr + (6 + vs.length) + 1 + es.length ↦ 0) := by
      have h1 := free_split_add2 (outPtr + 3) 3 (vs.length + 1 + es.length + 1)
      have h2 := free_split_add2 (outPtr + 6) vs.length (1 + es.length + 1)
      have h3 := free_split_add2 (outPtr + (6 + vs.length)) 1 (es.length + 1)
      have h4 := free_split_add2 (outPtr + (6 + vs.length) + 1) es.length 1
      rw [show cell.encode.length - 3 = 3 + (vs.length + 1 + es.length + 1) by wr_omega, h1,
        show outPtr + 3 + 3 = outPtr + 6 by wr_omega,
        show vs.length + 1 + es.length + 1 = vs.length + (1 + es.length + 1) by wr_omega, h2,
        show outPtr + 6 + vs.length = outPtr + (6 + vs.length) by wr_omega,
        show 1 + es.length + 1 = 1 + (es.length + 1) by wr_omega, h3, h4,
        free_split_3, free_split_1, free_split_1,
        show outPtr + 3 + 1 = outPtr + 4 by wr_omega, show outPtr + 3 + 2 = outPtr + 5 by wr_omega]
      ac_rfl
    sep_apply hsp_tail
    have hc_lt := hkd1 hcond
    have hvs_eq : (List.flatMap V (List.map (fun r => r.getD 2 0 / 3) (listSlice recs i j))).length = vs.length := rfl
    have hes_eq : (List.flatMap E (List.map (fun r => r.getD 2 0 / 3) (listSlice recs i j))).length = es.length := rfl
    sep_step; sep_step -- va, vb
    sep_step from (recs, i, j, 3, 2, 3, numC, V) -- dv
    subst hdv
    sep_step; sep_step -- vLen, ePos
    subst hePos
    sep_step from (recs, i, j, 3, 2, 3, numC, E) -- de
    subst hde
    sep_step; sep_step -- eLen, face
    have hmerge :
        (outPtr ↦ 2) * (outPtr + 1 ↦ va) * (outPtr + 2 ↦ vb) *
        (outPtr + 3 ↦ 2 + vs.length) * (outPtr + 4 ↦ va) * (outPtr + 5 ↦ vb) *
        Assn.list (outPtr + 6) vs *
        (outPtr + (6 + vs.length) ↦ es.length) *
        Assn.list (outPtr + (6 + vs.length) + 1) es *
        (outPtr + (6 + vs.length) + 1 + es.length ↦ fc + fc) =
        Assn.list outPtr cell.encode := by
      rw [hfc4, hcell_enc]
      have ha' := list_of_3 outPtr 2 va vb
      have hb' : (outPtr + 3 ↦ 2 + vs.length) * (outPtr + 4 ↦ va) * (outPtr + 5 ↦ vb) =
          Assn.list (outPtr + 3) [2 + vs.length, va, vb] := by
        rw [show outPtr + 4 = outPtr + 3 + 1 by wr_omega, show outPtr + 5 = outPtr + 3 + 2 by wr_omega]
        exact list_of_3 ..
      have hre : Assn.list outPtr [2, va, vb] * (outPtr + 3 ↦ 2 + vs.length) * (outPtr + 4 ↦ va) * (outPtr + 5 ↦ vb) =
          Assn.list outPtr [2, va, vb] * Assn.list (outPtr + 3) [2 + vs.length, va, vb] := by
        rw [← hb']; ac_rfl
      rw [ha', hre, list_of_1 (outPtr + (6 + vs.length)), list_of_1 (outPtr + (6 + vs.length) + 1 + es.length)]
      simp only [Assn.list_append, List.length_append, List.length_cons, List.length_nil]
      rw [show outPtr + (3 + 3) = outPtr + 6 by wr_omega,
        show outPtr + (3 + 3 + vs.length) = outPtr + (6 + vs.length) by wr_omega,
        show outPtr + (3 + 3 + vs.length + 1) = outPtr + (6 + vs.length) + 1 by wr_omega,
        show outPtr + (3 + 3 + vs.length + 1 + es.length) = outPtr + (6 + vs.length) + 1 + es.length by wr_omega]
    sep_apply hmerge
    sep_step
  · wr_set es := (listSlice recs i j).map fun r => origE.getD (r.getD 2 0 / 3) 0
    have hes_eq : ids.map (fun e => origE.getD e 0) = es := by
      simp [ids, es, List.map_map, Function.comp]
    have hes_len : es.length = j - i := by rw [← hes_eq, List.length_map, hids_len]
    have hcell_enc : cell.encode = [2, va, vb] ++ [2, va, vb] ++ [j - i] ++ es ++ [4 * (m0 + q)] := by
      simp only [cell, mkCell2, ite_neg''' hcond, Cell.encode, encList, va, vb, ids, hes_eq, hes_len,
        List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    have hcell_len : cell.encode.length = 7 + (j - i) + 1 := by
      simp only [hcell_enc, List.length_append, List.length_cons, List.length_nil, hes_len]
    have hout_lt : outPtr + 7 + (j - i) + 1 < 2 ^ w := by wr_omega
    have hbase_eq : base + 2 = i * 3 + 2 := by wr_omega
    have hsp_tail :
        Assn.free (outPtr + 3) (cell.encode.length - 3) =
        (outPtr + 3 ↦ 0) * (outPtr + 4 ↦ 0) * (outPtr + 5 ↦ 0) * (outPtr + 6 ↦ 0) *
        Assn.free (outPtr + 7) (j - i) *
        (outPtr + 7 + (j - i) ↦ 0) := by
      have h1 := free_split_add2 (outPtr + 3) 4 ((j - i) + 1)
      have h2 := free_split_add2 (outPtr + 7) (j - i) 1
      rw [show cell.encode.length - 3 = 4 + ((j - i) + 1) by wr_omega, h1,
        show outPtr + 3 + 4 = outPtr + 7 by wr_omega, h2,
        free_split_4, free_split_1,
        show outPtr + 3 + 1 = outPtr + 4 by wr_omega, show outPtr + 3 + 2 = outPtr + 5 by wr_omega,
        show outPtr + 3 + 3 = outPtr + 6 by wr_omega]
      ac_rfl
    sep_apply hsp_tail
    have he_lt := hkd2 hcond
    sep_step; sep_step; sep_step; sep_step -- 2, va, vb, cnt
    sep_step from (recs, i, j, 3, 2, origE) -- runOrigEP
    sep_step -- face
    have hmerge :
        (outPtr ↦ 2) * (outPtr + 1 ↦ va) * (outPtr + 2 ↦ vb) *
        (outPtr + 3 ↦ 2) * (outPtr + 4 ↦ va) * (outPtr + 5 ↦ vb) *
        (outPtr + 6 ↦ j - i) * Assn.list (outPtr + 7) es *
        (outPtr + 7 + (j - i) ↦ fc + fc) =
        Assn.list outPtr cell.encode := by
      rw [hfc4, hcell_enc]
      have ha' := list_of_3 outPtr 2 va vb
      have hb' : (outPtr + 3 ↦ 2) * (outPtr + 4 ↦ va) * (outPtr + 5 ↦ vb) =
          Assn.list (outPtr + 3) [2, va, vb] := by
        rw [show outPtr + 4 = outPtr + 3 + 1 by wr_omega, show outPtr + 5 = outPtr + 3 + 2 by wr_omega]
        exact list_of_3 ..
      have hre : Assn.list outPtr [2, va, vb] * (outPtr + 3 ↦ 2) * (outPtr + 4 ↦ va) * (outPtr + 5 ↦ vb) =
          Assn.list outPtr [2, va, vb] * Assn.list (outPtr + 3) [2, va, vb] := by
        rw [← hb']; ac_rfl
      rw [ha', hre, list_of_1 (outPtr + 6), list_of_1 (outPtr + 7 + (j - i))]
      simp only [Assn.list_append, List.length_append, List.length_cons, List.length_nil, hes_len]
      rw [show outPtr + (3 + 3) = outPtr + 6 by wr_omega,
        show outPtr + (3 + 3 + 1) = outPtr + 7 by wr_omega,
        show outPtr + (3 + 3 + 1 + (j - i)) = outPtr + 7 + (j - i) by wr_omega]
    sep_apply hmerge
    sep_step

/-- Emit `{ mkCell10 origV origE V E recs i j with face := 4 * (mPar + q) + 2 }.encode` into
`outPtr`, returning its exact encoded length. -/
wram_def emitOneCell10 (runAdjP runOrigEP : ℕ)
    (rp, i, j, origV, origE, vO, vL, eO, eL, mPar, q, outPtr) {
  base := i + i
  u := mem[rp + base]
  kd := mem[rp + base + 1] % 3
  cnt := j - i
  pOff := base + 1
  fc := mPar + q
  fc := fc + fc
  fc := fc + fc + 2
  if kd == 0 {
    mem[outPtr] := 0
    dv := runAdjP(rp, pOff, cnt, 2, 3, vO, vL, outPtr + 2)
    mem[outPtr + 1] := dv
    ePos := 2 + dv
    de := runAdjP(rp, pOff, cnt, 2, 3, eO, eL, outPtr + ePos + 1)
    mem[outPtr + ePos] := de
    mem[outPtr + ePos + 1 + de] := fc
    return ePos + 2 + de
  } else {
    vu := mem[origV + u]
    mem[outPtr] := 1
    mem[outPtr + 1] := vu
    if kd == 1 {
      mem[outPtr + 3] := vu
      dv := runAdjP(rp, pOff, cnt, 2, 3, vO, vL, outPtr + 4)
      mem[outPtr + 2] := 1 + dv
      ePos := 4 + dv
      de := runAdjP(rp, pOff, cnt, 2, 3, eO, eL, outPtr + ePos + 1)
      mem[outPtr + ePos] := de
      mem[outPtr + ePos + 1 + de] := fc
      return ePos + 2 + de
    } else {
      mem[outPtr + 2] := 1
      mem[outPtr + 3] := vu
      mem[outPtr + 4] := cnt
      x := runOrigEP(rp, pOff, cnt, 2, origE, outPtr + 5)
      mem[outPtr + 5 + cnt] := fc
      return 6 + cnt
    }
  }
}

def emitOneCell10Spec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) ×
      List (List ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (origV, origE, numC, V, E, recs, i, j, mPar, q) args =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let cell : Cell := { mkCell10 origV origE V E recs i j with face := 4 * (mPar + q) + 2 }
    ⌜args = [rp, i, j, ovPtr, oePtr, vO, vL, eO, eL, mPar, q, outPtr] ∧
      Uniform 2 recs ∧ i < j ∧ j ≤ recs.length ∧
      (recs.getD i []).getD 0 0 < origV.length ∧
      ((recs.getD i []).getD 1 0 % 3 = 0 ∨ (recs.getD i []).getD 1 0 % 3 = 1 →
        ∀ t, i ≤ t → t < j → (recs.getD t []).getD 1 0 / 3 < numC) ∧
      ((recs.getD i []).getD 1 0 % 3 ≠ 0 ∧ (recs.getD i []).getD 1 0 % 3 ≠ 1 →
        ∀ t, i ≤ t → t < j → (recs.getD t []).getD 1 0 / 3 < origE.length) ∧
      rp + recs.length * 2 + 2 < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ oePtr + origE.length < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      outPtr + cell.encode.length + 1 < 2 ^ w ∧
      4 * (mPar + q) + 4 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.free outPtr cell.encode.length
  post := fun (origV, origE, numC, V, E, recs, i, j, mPar, q) args v =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let cell : Cell := { mkCell10 origV origE V E recs i j with face := 4 * (mPar + q) + 2 }
    ⌜args = [rp, i, j, ovPtr, oePtr, vO, vL, eO, eL, mPar, q, outPtr] ∧
      v = cell.encode.length⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.list outPtr cell.encode

set_option maxHeartbeats 600000 in
theorem emitOneCell10_meets {w : ℕ} {p : Program} {f runAdjP runOrigEP : ℕ}
    (hproc : p.procs[f]? = some (emitOneCell10 runAdjP runOrigEP))
    (hradj : Meets w p runAdjP ((emitRunAdjSpec w).withCost fun x _ =>
      let (recs, i, j, _, kf, dv, _, F) := x
      let out := ((listSlice recs i j).map fun r => r.getD kf 0 / dv).flatMap F
      110 * (j - i) + 55 * out.length + 40))
    (hroe : Meets w p runOrigEP ((emitRunOrigESpec w).withCost fun x _ =>
      80 * (x.2.2.1 - x.2.1) + 35)) :
    Meets w p f ((emitOneCell10Spec w).withCost fun x _ =>
      let (origV, origE, _, V, E, recs, i, j, mPar, q) := x
      let cell : Cell := { mkCell10 origV origE V E recs i j with face := 4 * (mPar + q) + 2 }
      230 * (j - i) + 55 * cell.encode.length + 250) := by
  sep_enter ⟨origV, origE, numC, V, E, recs, i, j, mPar, q⟩ with
    hU hij hjlen hu_lt hkd01 hkd2 hrp hov hoe hvO hvL heO heL hout hfcW hw3
  have hfl : recs.flatten.length = recs.length * 2 := hU.length_flatten
  wr_set vu := origV.getD ((recs.getD i []).getD 0 0) 0
  wr_set ids := (listSlice recs i j).map fun r => r.getD 1 0 / 3
  wr_set cell : Cell := { mkCell10 origV origE V E recs i j with face := 4 * (mPar + q) + 2 }
  have hcell_len_eq : (Cell.mk (mkCell10 origV origE V E recs i j).ports
      (mkCell10 origV origE V E recs i j).verts
      (mkCell10 origV origE V E recs i j).edges
      (4 * (mPar + q) + 2)).encode.length = cell.encode.length := rfl
  have hids_len : ids.length = j - i := by
    simp only [ids, listSlice, List.length_map, List.length_take, List.length_drop]; wr_omega
  sep_step -- base
  sep_step; rw [flatten_getElem_rec5 hU i 0 (by wr_omega) (by wr_omega) (by wr_omega)] at hu; subst hu
  sep_step; rw [flatten_getElem_rec5 hU i 1 (by wr_omega) (by wr_omega) (by wr_omega)] at hkd; subst hkd
  sep_step; sep_step -- cnt, pOff
  sep_step; sep_step; sep_step -- fc
  have hfc4 : fc_1 = 4 * (mPar + q) + 2 := by wr_omega
  subst hfc4
  sep_step -- if kd == 0
  · wr_set vs := ids.flatMap V
    wr_set es := ids.flatMap E
    have hcell_enc : cell.encode = [0, vs.length] ++ vs ++ [es.length] ++ es ++ [4 * (mPar + q) + 2] := by
      simp only [cell, mkCell10, ite_pos''' hcond, Cell.encode, encList, ids, vs, es,
        List.length_nil, List.append_assoc, List.cons_append, List.nil_append]
    have hcell_len : cell.encode.length = 2 + vs.length + 1 + es.length + 1 := by
      simp only [hcell_enc, List.length_append, List.length_cons, List.length_nil]
    have hsp :
        Assn.free outPtr cell.encode.length =
        (outPtr ↦ 0) * (outPtr + 1 ↦ 0) *
        Assn.free (outPtr + 2) vs.length *
        (outPtr + (2 + vs.length) ↦ 0) *
        Assn.free (outPtr + (2 + vs.length) + 1) es.length *
        (outPtr + (2 + vs.length) + 1 + es.length ↦ 0) := by
      have h1 := free_split_add2 outPtr 2 (vs.length + 1 + es.length + 1)
      have h2 := free_split_add2 (outPtr + 2) vs.length (1 + es.length + 1)
      have h3 := free_split_add2 (outPtr + (2 + vs.length)) 1 (es.length + 1)
      have h4 := free_split_add2 (outPtr + (2 + vs.length) + 1) es.length 1
      rw [hcell_len, show 2 + vs.length + 1 + es.length + 1 = 2 + (vs.length + 1 + es.length + 1) by wr_omega, h1,
        show vs.length + 1 + es.length + 1 = vs.length + (1 + es.length + 1) by wr_omega, h2,
        show outPtr + 2 + vs.length = outPtr + (2 + vs.length) by wr_omega,
        show 1 + es.length + 1 = 1 + (es.length + 1) by wr_omega, h3, h4,
        free_split_2, free_split_1, free_split_1]
      ac_rfl
    sep_apply hsp
    have hc_lt := hkd01 (Or.inl hcond)
    have hvs_eq : (List.flatMap V (List.map (fun r => r.getD 1 0 / 3) (listSlice recs i j))).length = vs.length := rfl
    have hes_eq : (List.flatMap E (List.map (fun r => r.getD 1 0 / 3) (listSlice recs i j))).length = es.length := rfl
    sep_step -- mem[outPtr] := 0
    sep_step from (recs, i, j, 2, 1, 3, numC, V) -- dv
    subst hdv
    sep_step; sep_step -- vLen, ePos
    subst hePos
    sep_step from (recs, i, j, 2, 1, 3, numC, E) -- de
    subst hde
    sep_step; sep_step -- eLen, face
    have hmerge :
        (outPtr ↦ 0) * (outPtr + 1 ↦ vs.length) *
        Assn.list (outPtr + 2) vs *
        (outPtr + (2 + vs.length) ↦ es.length) *
        Assn.list (outPtr + (2 + vs.length) + 1) es *
        (outPtr + (2 + vs.length) + 1 + es.length ↦ 4 * (mPar + q) + 2) =
        Assn.list outPtr cell.encode := by
      rw [hcell_enc, list_of_2 outPtr 0 vs.length, list_of_1 (outPtr + (2 + vs.length)),
        list_of_1 (outPtr + (2 + vs.length) + 1 + es.length)]
      simp only [Assn.list_append, List.length_append, List.length_cons, List.length_nil]
      rw [show outPtr + (2 + vs.length + 1) = outPtr + (2 + vs.length) + 1 by wr_omega,
        show outPtr + (2 + vs.length + 1 + es.length) = outPtr + (2 + vs.length) + 1 + es.length by wr_omega]
    sep_apply hmerge
    sep_step
  · have hge2 : 2 ≤ cell.encode.length := by have := length_cell_encode cell; wr_omega
    have hsp_h : Assn.free outPtr cell.encode.length =
        (outPtr ↦ 0) * (outPtr + 1 ↦ 0) * Assn.free (outPtr + 2) (cell.encode.length - 2) := by
      have h1 := free_split_add2 outPtr 2 (cell.encode.length - 2)
      conv_lhs => rw [show cell.encode.length = 2 + (cell.encode.length - 2) by wr_omega]
      rw [h1, free_split_2]
    sep_apply hsp_h
    sep_step with hvu_eq; rw [← List.getD_eq_getElem origV 0 hu_lt] at hvu_eq; subst hvu_eq
    sep_step; sep_step -- 1, vu
    sep_step -- if kd == 1
    · wr_set vs := ids.flatMap V
      wr_set es := ids.flatMap E
      have hcell_enc : cell.encode = [1, vu] ++ [1 + vs.length, vu] ++ vs ++ [es.length] ++ es ++ [4 * (mPar + q) + 2] := by
        simp only [cell, mkCell10, ite_neg''' hcond, ite_pos''' hcond_1, Cell.encode, encList, vu, ids, vs, es,
          List.length_cons, List.length_nil, List.append_assoc, List.cons_append, List.nil_append]
        rw [show vs.length + 1 = 1 + vs.length by wr_omega]
      have hcell_len : cell.encode.length = 4 + vs.length + 1 + es.length + 1 := by
        simp only [hcell_enc, List.length_append, List.length_cons, List.length_nil]
      have hsp_t :
          Assn.free (outPtr + 2) (cell.encode.length - 2) =
          (outPtr + 2 ↦ 0) * (outPtr + 3 ↦ 0) *
          Assn.free (outPtr + 4) vs.length *
          (outPtr + (4 + vs.length) ↦ 0) *
          Assn.free (outPtr + (4 + vs.length) + 1) es.length *
          (outPtr + (4 + vs.length) + 1 + es.length ↦ 0) := by
        have h1 := free_split_add2 (outPtr + 2) 2 (vs.length + 1 + es.length + 1)
        have h2 := free_split_add2 (outPtr + 4) vs.length (1 + es.length + 1)
        have h3 := free_split_add2 (outPtr + (4 + vs.length)) 1 (es.length + 1)
        have h4 := free_split_add2 (outPtr + (4 + vs.length) + 1) es.length 1
        rw [show cell.encode.length - 2 = 2 + (vs.length + 1 + es.length + 1) by wr_omega, h1,
          show outPtr + 2 + 2 = outPtr + 4 by wr_omega,
          show vs.length + 1 + es.length + 1 = vs.length + (1 + es.length + 1) by wr_omega, h2,
          show outPtr + 4 + vs.length = outPtr + (4 + vs.length) by wr_omega,
          show 1 + es.length + 1 = 1 + (es.length + 1) by wr_omega, h3, h4,
          free_split_2, free_split_1, free_split_1,
          show outPtr + 2 + 1 = outPtr + 3 by wr_omega]
        ac_rfl
      sep_apply hsp_t
      have hc_lt := hkd01 (Or.inr hcond_1)
      have hvs_eq : (List.flatMap V (List.map (fun r => r.getD 1 0 / 3) (listSlice recs i j))).length = vs.length := rfl
      have hes_eq : (List.flatMap E (List.map (fun r => r.getD 1 0 / 3) (listSlice recs i j))).length = es.length := rfl
      have hout_lt : outPtr + 4 + vs.length + 1 + es.length + 1 < 2 ^ w := by wr_omega
      sep_step -- vu
      sep_step from (recs, i, j, 2, 1, 3, numC, V) -- dv
      subst hdv
      sep_step; sep_step -- vLen, ePos
      subst hePos
      sep_step from (recs, i, j, 2, 1, 3, numC, E) -- de
      subst hde
      sep_step; sep_step -- eLen, face
      have hmerge :
          (outPtr ↦ 1) * (outPtr + 1 ↦ vu) *
          (outPtr + 2 ↦ 1 + vs.length) * (outPtr + 3 ↦ vu) *
          Assn.list (outPtr + 4) vs *
          (outPtr + (4 + vs.length) ↦ es.length) *
          Assn.list (outPtr + (4 + vs.length) + 1) es *
          (outPtr + (4 + vs.length) + 1 + es.length ↦ 4 * (mPar + q) + 2) =
          Assn.list outPtr cell.encode := by
        rw [hcell_enc]
        have ha' := list_of_2 outPtr 1 vu
        have hb' : (outPtr + 2 ↦ 1 + vs.length) * (outPtr + 3 ↦ vu) =
            Assn.list (outPtr + 2) [1 + vs.length, vu] := by
          rw [show outPtr + 3 = outPtr + 2 + 1 by wr_omega]; exact list_of_2 ..
        have hre : Assn.list outPtr [1, vu] * (outPtr + 2 ↦ 1 + vs.length) * (outPtr + 3 ↦ vu) =
            Assn.list outPtr [1, vu] * Assn.list (outPtr + 2) [1 + vs.length, vu] := by
          rw [← hb']; ac_rfl
        rw [ha', hre, list_of_1 (outPtr + (4 + vs.length)), list_of_1 (outPtr + (4 + vs.length) + 1 + es.length)]
        simp only [Assn.list_append, List.length_append, List.length_cons, List.length_nil]
        rw [show outPtr + (2 + 2) = outPtr + 4 by wr_omega,
          show outPtr + (2 + 2 + vs.length) = outPtr + (4 + vs.length) by wr_omega,
          show outPtr + (2 + 2 + vs.length + 1) = outPtr + (4 + vs.length) + 1 by wr_omega,
          show outPtr + (2 + 2 + vs.length + 1 + es.length) = outPtr + (4 + vs.length) + 1 + es.length by wr_omega]
      sep_apply hmerge
      sep_step
    · wr_set es := (listSlice recs i j).map fun r => origE.getD (r.getD 1 0 / 3) 0
      have hes_eq : ids.map (fun e => origE.getD e 0) = es := by
        simp [ids, es, List.map_map, Function.comp]
      have hes_len : es.length = j - i := by rw [← hes_eq, List.length_map, hids_len]
      have hcell_enc : cell.encode = [1, vu] ++ [1, vu] ++ [j - i] ++ es ++ [4 * (mPar + q) + 2] := by
        simp only [cell, mkCell10, ite_neg''' hcond, ite_neg''' hcond_1, Cell.encode, encList, vu, ids,
          hes_eq, hes_len, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
      have hcell_len : cell.encode.length = 5 + (j - i) + 1 := by
        simp only [hcell_enc, List.length_append, List.length_cons, List.length_nil, hes_len]
      have hout_lt : outPtr + 5 + (j - i) + 1 < 2 ^ w := by wr_omega
      have hsp_t :
          Assn.free (outPtr + 2) (cell.encode.length - 2) =
          (outPtr + 2 ↦ 0) * (outPtr + 3 ↦ 0) * (outPtr + 4 ↦ 0) *
          Assn.free (outPtr + 5) (j - i) *
          (outPtr + 5 + (j - i) ↦ 0) := by
        have h1 := free_split_add2 (outPtr + 2) 3 ((j - i) + 1)
        have h2 := free_split_add2 (outPtr + 5) (j - i) 1
        rw [show cell.encode.length - 2 = 3 + ((j - i) + 1) by wr_omega, h1,
          show outPtr + 2 + 3 = outPtr + 5 by wr_omega, h2,
          free_split_3, free_split_1,
          show outPtr + 2 + 1 = outPtr + 3 by wr_omega, show outPtr + 2 + 2 = outPtr + 4 by wr_omega]
        ac_rfl
      sep_apply hsp_t
      have he_lt := hkd2 ⟨hcond, hcond_1⟩
      have hpOff_eq : i + i + 1 = i * 2 + 1 := by wr_omega
      sep_step; sep_step; sep_step -- 1, vu, cnt
      sep_step from (recs, i, j, 2, 1, origE) -- runOrigEP
      sep_step -- face
      have hmerge :
          (outPtr ↦ 1) * (outPtr + 1 ↦ vu) *
          (outPtr + 2 ↦ 1) * (outPtr + 3 ↦ vu) *
          (outPtr + 4 ↦ j - i) * Assn.list (outPtr + 5) es *
          (outPtr + 5 + (j - i) ↦ 4 * (mPar + q) + 2) =
          Assn.list outPtr cell.encode := by
        rw [hcell_enc]
        have ha' := list_of_2 outPtr 1 vu
        have hb' : (outPtr + 2 ↦ 1) * (outPtr + 3 ↦ vu) = Assn.list (outPtr + 2) [1, vu] := by
          rw [show outPtr + 3 = outPtr + 2 + 1 by wr_omega]; exact list_of_2 ..
        have hre : Assn.list outPtr [1, vu] * (outPtr + 2 ↦ 1) * (outPtr + 3 ↦ vu) =
            Assn.list outPtr [1, vu] * Assn.list (outPtr + 2) [1, vu] := by
          rw [← hb']; ac_rfl
        rw [ha', hre, list_of_1 (outPtr + 4), list_of_1 (outPtr + 5 + (j - i))]
        simp only [Assn.list_append, List.length_append, List.length_cons, List.length_nil, hes_len]
        rw [show outPtr + (2 + 2) = outPtr + 4 by wr_omega,
          show outPtr + (2 + 2 + 1) = outPtr + 5 by wr_omega,
          show outPtr + (2 + 2 + 1 + (j - i)) = outPtr + 5 + (j - i) by wr_omega]
      sep_apply hmerge
      sep_step

/-! ## Section 4: Family scan emitters (`emitCells3`, `emitCells2`, `emitCells10`) -/

private lemma scanCells3_step {P_0 : PosRot} {origV : List ℕ} {V E : ℕ → List ℕ}
    {recs : List (List ℕ)} {i curZ : ℕ} (hi : i < recs.length) :
    scanCells3 P_0 origV V E recs i curZ =
      if (recs.getD i []).getD 3 0 % 2 = 1 then
        (mkCell3 P_0 origV V E recs i (runEnd3 recs i) curZ, curZ) ::
          scanCells3 P_0 origV V E recs (runEnd3 recs i) curZ
      else
        scanCells3 P_0 origV V E recs (i + 1) ((recs.getD i []).getD 3 0 / 2) := by
  conv_lhs => unfold scanCells3
  simp only [hi, ↓reduceDIte, dite_eq_ite]

private lemma scanCells2_step {origV origE : List ℕ} {V E : ℕ → List ℕ}
    {recs : List (List ℕ)} {i curD : ℕ} (hi : i < recs.length) :
    scanCells2 origV origE V E recs i curD =
      if (recs.getD i []).getD 2 0 % 3 = 0 then
        scanCells2 origV origE V E recs (i + 1) ((recs.getD i []).getD 2 0 / 3)
      else
        (mkCell2 origV origE V E recs i (runEnd2 recs i), curD) ::
          scanCells2 origV origE V E recs (runEnd2 recs i) curD := by
  conv_lhs => unfold scanCells2
  simp only [hi, ↓reduceDIte]

private lemma scanCells10_step {origV origE : List ℕ} {V E : ℕ → List ℕ}
    {recs : List (List ℕ)} {i : ℕ} (hi : i < recs.length) :
    scanCells10 origV origE V E recs i =
      (mkCell10 origV origE V E recs i (runEnd10 recs i), (recs.getD i []).getD 0 0) ::
        scanCells10 origV origE V E recs (runEnd10 recs i) := by
  conv_lhs => unfold scanCells10
  simp only [hi, ↓reduceDIte]

/-- Scan `recs3Sorted`, emitting all encoded 3-terminal cells into `outPtr ..`, incrementing
`mem[cntPtr]` by `cells3.length`, and returning the total words written. -/
wram_def emitCells3 (run3P one3P : ℕ)
    (rp, nRec, p0Next, p0Orig, origV, parEnt, vO, vL, eO, eL, outPtr, cntPtr) {
  i := 0
  curZ := 0
  pos := 0
  while i < nRec {
    tg := mem[rp + i + i + i + i + 3]
    if tg % 2 == 1 {
      j := run3P(rp, nRec, i)
      dlen := one3P(rp, i, j, curZ, p0Next, p0Orig, origV, parEnt, vO, vL, eO, eL, outPtr + pos)
      pos := pos + dlen
      nc := mem[cntPtr]
      mem[cntPtr] := nc + 1
      i := j
      j := 0; dlen := 0; nc := 0
    } else {
      curZ := tg / 2
      i := i + 1
    }
    tg := 0
  }
  return pos
}

def emitCells3Spec (w : ℕ) :
    Spec (PosRot × List ℕ × List ℕ × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) ×
      List (List ℕ) × ℕ) where
  pre := fun (P_0, origV, parEnt, numC, V, E, recs, cInit) args =>
    ⨆ (rp : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (ovPtr : ℕ) (pePtr : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ) (cntPtr : ℕ),
    let c3 := (scanCells3 P_0 origV V E recs 0 0).map fun p =>
      { p.1 with face := 2 * parEnt.getD p.2 0 }
    let out := c3.flatMap Cell.encode
    ⌜args = [rp, recs.length, p0Next, p0Orig, ovPtr, pePtr, vO, vL, eO, eL, outPtr, cntPtr] ∧
      P_0.IsValid ∧ P_0.n = origV.length ∧ parEnt.length = 2 * P_0.m ∧
      0 < 2 * P_0.m ∧ Uniform 4 recs ∧
      (∀ r ∈ recs, r.getD 3 0 % 2 = 1 → r.getD 3 0 / 2 < numC) ∧
      (∀ r ∈ recs, r.getD 3 0 % 2 = 0 → r.getD 3 0 / 2 < 2 * P_0.m) ∧
      (∀ x ∈ parEnt, 2 * x + 1 < 2 ^ w) ∧
      rp + recs.length * 4 + 4 < 2 ^ w ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ pePtr + 2 * P_0.m < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      outPtr + out.length + 1 < 2 ^ w ∧
      cInit + recs.length + 1 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.list p0Next (posRotNextList P_0) *
    Assn.list p0Orig (posRotOrigList P_0) * Assn.list ovPtr origV * Assn.list pePtr parEnt *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    Assn.free outPtr out.length * (cntPtr ↦ cInit)
  post := fun (P_0, origV, parEnt, numC, V, E, recs, cInit) args v =>
    ⨆ (rp : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (ovPtr : ℕ) (pePtr : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ) (cntPtr : ℕ),
    let c3 := (scanCells3 P_0 origV V E recs 0 0).map fun p =>
      { p.1 with face := 2 * parEnt.getD p.2 0 }
    let out := c3.flatMap Cell.encode
    ⌜args = [rp, recs.length, p0Next, p0Orig, ovPtr, pePtr, vO, vL, eO, eL, outPtr, cntPtr] ∧
      v = out.length⌝ *
    Assn.list rp recs.flatten * Assn.list p0Next (posRotNextList P_0) *
    Assn.list p0Orig (posRotOrigList P_0) * Assn.list ovPtr origV * Assn.list pePtr parEnt *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    Assn.list outPtr out * (cntPtr ↦ cInit + c3.length)

theorem emitCells3_meets {w : ℕ} {p : Program} {f run3P one3P : ℕ}
    (hproc : p.procs[f]? = some (emitCells3 run3P one3P))
    (hrun3 : Meets w p run3P ((findRunEnd3Spec w).withCost fun x _ =>
      110 * (runEnd3 x.1 x.2 - x.2 + 1) + 60))
    (hone3 : Meets w p one3P ((emitOneCell3Spec w).withCost fun x _ =>
      let (P_0, origV, parEnt, _, V, E, recs, i, j, curZ) := x
      let cell : Cell := { mkCell3 P_0 origV V E recs i j curZ with face := 2 * parEnt.getD curZ 0 }
      230 * (j - i) + 55 * cell.encode.length + 280)) :
    Meets w p f ((emitCells3Spec w).withCost fun x _ =>
      let (P_0, origV, parEnt, _, V, E, recs, _) := x
      let c3 := (scanCells3 P_0 origV V E recs 0 0).map fun p =>
        { p.1 with face := 2 * parEnt.getD p.2 0 }
      950 * recs.length + 60 * (c3.flatMap Cell.encode).length + 50) := by
  sep_enter ⟨P_0, origV, parEnt, numC, V, E, recs, cInit⟩ with
    hP0 hPn hpeL hm0pos hU hodd_lt hev_lt hpeW hrp hpN hpO hov hpe hvO hvL heO heL hout hcInit hw4
  have hfl : recs.flatten.length = recs.length * 4 := hU.length_flatten
  wr_set fMap : Cell × ℕ → Cell := fun p => { p.1 with face := 2 * parEnt.getD p.2 0 }
  wr_set c3All := (scanCells3 P_0 origV V E recs 0 0).map fMap
  wr_set allOut := c3All.flatMap Cell.encode
  sep_apply (show Assn.free outPtr allOut.length =
      Assn.list outPtr ([] : List ℕ) *
      Assn.free (outPtr + ([] : List ℕ).length) (allOut.length - ([] : List ℕ).length) by simp)
  sep_step; sep_step; sep_step -- i, curZ, pos
  sep_while (fun st : ℕ × ℕ × ℕ × List ℕ =>
      let remCells := (scanCells3 P_0 origV V E recs st.1 st.2.1).map fMap
      let remOut := remCells.flatMap Cell.encode
      (⟨[rp, recs.length, p0Next, p0Orig, ovPtr, pePtr, vO, vL, eO, eL, outPtr, cntPtr,
         st.1, st.2.1, st.2.2.2.length, 0, 0, 0, 0],
        st.1 ≤ recs.length ∧ st.2.1 < 2 * P_0.m ∧
          st.2.2.1 + remCells.length = c3All.length ∧
          st.2.2.1 + (recs.length - st.1) ≤ recs.length ∧
          st.2.2.2 ++ remOut = allOut,
        920 * (recs.length - st.1) + 60 * remOut.length + 25,
        [Assn.list rp recs.flatten, Assn.list p0Next (posRotNextList P_0),
         Assn.list p0Orig (posRotOrigList P_0), Assn.list ovPtr origV, Assn.list pePtr parEnt,
         Assn.adj vO vL numC V, Assn.adj eO eL numC E,
         Assn.list outPtr st.2.2.2,
         Assn.free (outPtr + st.2.2.2.length) (allOut.length - st.2.2.2.length),
         cntPtr ↦ cInit + st.2.2.1]⟩ : SInv))
    (fun st => recs.length - st.1) from (0, 0, 0, []) with ⟨i, curZ, nDone, acc⟩
  · sep_step
    rw [flatten_getElem_rec5 hU i 3 (by wr_omega) hcond (by wr_omega)] at htg; subst htg
    sep_step -- if tg % 2 == 1
    · have hsc := scanCells3_step (P_0 := P_0) (origV := origV) (V := V) (E := E) (curZ := curZ) hcond
      rw [ite_pos''' hcond_1] at hsc
      have hgt := runEnd3_gt hcond hcond_1
      wr_set j := runEnd3 recs i
      wr_set cell : Cell := { mkCell3 P_0 origV V E recs i j curZ with face := 2 * parEnt.getD curZ 0 }
      wr_set remNext := ((scanCells3 P_0 origV V E recs j curZ).map fMap).flatMap Cell.encode
      have hout_eq : acc ++ cell.encode ++ remNext = allOut := by
        have h1 := hinv_4; rw [hsc] at h1
        simpa only [List.map_cons, List.flatMap_cons, List.append_assoc, fMap, cell, remNext] using h1
      have hlen_all : acc.length + cell.encode.length + remNext.length = allOut.length := by
        have := congrArg List.length hout_eq; simp only [List.length_append] at this; exact this
      have hc_lt : ∀ t, i ≤ t → t < j → (recs.getD t []).getD 3 0 / 2 < numC := by
        intro t ht1 ht2
        have hbd := runEnd3_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
          ((recs.getD i []).getD 2 0) i (by wr_omega)
        have hodd_t : (recs.getD t []).getD 3 0 % 2 = 1 := (hbd.2.2.1 t ht1 ht2).2.2.2
        have ht_lt : t < recs.length := by wr_omega
        rw [List.getD_eq_getElem _ _ ht_lt] at hodd_t ⊢
        exact hodd_lt _ (List.getElem_mem ht_lt) hodd_t
      have hfcW : 2 * parEnt.getD curZ 0 + 1 < 2 ^ w := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hpeW _ (List.getElem_mem _)
      have hsp :
          Assn.free (outPtr + acc.length) (allOut.length - acc.length) =
          Assn.free (outPtr + acc.length) cell.encode.length *
          Assn.free (outPtr + (acc ++ cell.encode).length) (allOut.length - (acc ++ cell.encode).length) := by
        have h1 := free_split_add2 (outPtr + acc.length) cell.encode.length
          (allOut.length - (acc ++ cell.encode).length)
        rw [show allOut.length - acc.length = cell.encode.length + (allOut.length - (acc ++ cell.encode).length) by
          simp; wr_omega, h1, show outPtr + acc.length + cell.encode.length = outPtr + (acc ++ cell.encode).length by
          simp; wr_omega]
      have hcell_len_eq : (Cell.mk (mkCell3 P_0 origV V E recs i j curZ).ports
          (mkCell3 P_0 origV V E recs i j curZ).verts
          (mkCell3 P_0 origV V E recs i j curZ).edges
          (2 * parEnt.getD curZ 0)).encode.length = cell.encode.length := rfl
      sep_step -- seq_assoc
      sep_step from (recs, i) -- j := run3P
      sep_apply hsp
      sep_step -- seq_assoc
      sep_step from (P_0, origV, parEnt, numC, V, E, recs, i, j, curZ) -- dlen := one3P
      subst hdlen
      have hcat : Assn.list outPtr acc * Assn.list (outPtr + acc.length) cell.encode =
          Assn.list outPtr (acc ++ cell.encode) := (Assn.list_append outPtr acc cell.encode).symm
      sep_apply hcat
      sep_step; sep_step -- pos := pos + dlen
      rw [show acc.length + cell.encode.length = (acc ++ cell.encode).length by simp] at hpos
      subst hpos
      sep_step; sep_step -- nc := mem[cntPtr]
      sep_step; sep_step -- mem[cntPtr] := nc + 1
      sep_apply (show (cntPtr ↦ cInit + nDone + 1) = (cntPtr ↦ cInit + (nDone + 1)) by rw [Nat.add_assoc])
      have hlen_rem : (((scanCells3 P_0 origV V E recs i curZ).map fMap).flatMap Cell.encode).length =
          cell.encode.length + (((scanCells3 P_0 origV V E recs (runEnd3 recs i) curZ).map fMap).flatMap Cell.encode).length := by
        rw [hsc]; simp only [List.map_cons, List.flatMap_cons, List.length_append, fMap, cell, j]
      sep_run
      rw [hsc, List.map_cons, List.length_cons] at hinv_2; dsimp only [j] at hinv_2; wr_omega
    · have hsc := scanCells3_step (P_0 := P_0) (origV := origV) (V := V) (E := E) (curZ := curZ) hcond
      rw [ite_neg''' hcond_1] at hsc
      have hev_i : (recs.getD i []).getD 3 0 % 2 = 0 := by wr_omega
      have hcz_lt : (recs.getD i []).getD 3 0 / 2 < 2 * P_0.m := by
        rw [List.getD_eq_getElem _ _ hcond] at hev_i ⊢
        exact hev_lt _ (List.getElem_mem hcond) hev_i
      sep_run
      · subst hcurZ_1; rw [← hsc]; wr_omega
      · subst hcurZ_1; rw [← hsc]; exact hinv_2
      · subst hcurZ_1; rw [← hsc]; exact hinv_4
  · have hi_eq : i = recs.length := by wr_omega
    subst hi_eq
    have hnil : scanCells3 P_0 origV V E recs recs.length curZ = [] := by unfold scanCells3; simp
    rw [hnil, List.map_nil, List.length_nil] at hinv_2
    rw [hnil, List.map_nil, List.flatMap_nil, List.append_nil] at hinv_4
    have hnd : nDone = c3All.length := by wr_omega
    subst hnd; subst hinv_4
    sep_apply (show Assn.free (outPtr + allOut.length) (allOut.length - allOut.length) = 1 by
      rw [Nat.sub_self]; simp [Assn.free])
    sep_step
  · have hall_def : (List.flatMap Cell.encode (List.map fMap (scanCells3 P_0 origV V E recs 0 0))).length =
        allOut.length := rfl
    wr_omega
  · simp [c3All]

/-- Auxiliary parameterized `c2` encoding from starting index `i` and cell index `q`. -/
private def c2OutFrom (origV origE : List ℕ) (V E : ℕ → List ℕ) (recs : List (List ℕ))
    (m0 i curD q : ℕ) : List ℕ :=
  (((scanCells2 origV origE V E recs i curD).zipIdx q).map fun p =>
    { p.1.1 with face := 4 * (m0 + p.2) }).flatMap Cell.encode

private lemma c2OutFrom_eq_nil {origV origE : List ℕ} {V E : ℕ → List ℕ}
    {recs : List (List ℕ)} {m0 curD q : ℕ} :
    c2OutFrom origV origE V E recs m0 recs.length curD q = [] := by
  unfold c2OutFrom scanCells2; simp

private lemma c2OutFrom_indep_curD (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (m0 i curD1 curD2 q : ℕ) :
    c2OutFrom origV origE V E recs m0 i curD1 q = c2OutFrom origV origE V E recs m0 i curD2 q := by
  unfold c2OutFrom
  by_cases hi : i < recs.length
  · rw [scanCells2_step (curD := curD1) hi, scanCells2_step (curD := curD2) hi]
    split_ifs
    · exact c2OutFrom_indep_curD origV origE V E recs m0 (i + 1) _ _ q
    · have _ : recs.length - runEnd2 recs i < recs.length - i := by
        have := (runEnd2_gt hi).1; wr_omega
      simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons]
      exact congrArg (_ ++ ·) (c2OutFrom_indep_curD origV origE V E recs m0 (runEnd2 recs i) curD1 curD2 (q + 1))
  · unfold scanCells2; simp [hi]
termination_by recs.length - i

/-- Scan `recs2Sorted`, emitting all encoded 2-terminal cells into `outPtr ..`, returning total
words written. -/
wram_def emitCells2 (run2P one2P : ℕ)
    (rp, nRec, origV, origE, vO, vL, eO, eL, m0, outPtr) {
  i := 0
  q := 0
  pos := 0
  while i < nRec {
    kd := mem[rp + i + i + i + 2] % 3
    if kd == 0 {
      i := i + 1
    } else {
      j := run2P(rp, nRec, i)
      dlen := one2P(rp, i, j, origV, origE, vO, vL, eO, eL, m0, q, outPtr + pos)
      pos := pos + dlen
      q := q + 1
      i := j
      j := 0; dlen := 0
    }
    kd := 0
  }
  return pos
}

def emitCells2Spec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × List (List ℕ) × ℕ) where
  pre := fun (origV, origE, numC, V, E, recs, m0) args =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let c2 := (scanCells2 origV origE V E recs 0 0).zipIdx.map fun p =>
      { p.1.1 with face := 4 * (m0 + p.2) }
    let out := c2.flatMap Cell.encode
    ⌜args = [rp, recs.length, ovPtr, oePtr, vO, vL, eO, eL, m0, outPtr] ∧
      Uniform 3 recs ∧
      (∀ r ∈ recs, r.getD 0 0 < origV.length ∧ r.getD 1 0 < origV.length) ∧
      (∀ r ∈ recs, r.getD 2 0 % 3 = 1 → r.getD 2 0 / 3 < numC) ∧
      (∀ r ∈ recs, r.getD 2 0 % 3 = 2 → r.getD 2 0 / 3 < origE.length) ∧
      rp + recs.length * 3 + 3 < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ oePtr + origE.length < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      outPtr + out.length + 1 < 2 ^ w ∧
      4 * (m0 + recs.length) + 4 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.free outPtr out.length
  post := fun (origV, origE, numC, V, E, recs, m0) args v =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let c2 := (scanCells2 origV origE V E recs 0 0).zipIdx.map fun p =>
      { p.1.1 with face := 4 * (m0 + p.2) }
    let out := c2.flatMap Cell.encode
    ⌜args = [rp, recs.length, ovPtr, oePtr, vO, vL, eO, eL, m0, outPtr] ∧
      v = out.length⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.list outPtr out

set_option maxHeartbeats 400000 in
theorem emitCells2_meets {w : ℕ} {p : Program} {f run2P one2P : ℕ}
    (hproc : p.procs[f]? = some (emitCells2 run2P one2P))
    (hrun2 : Meets w p run2P ((findRunEnd2Spec w).withCost fun x _ =>
      95 * (runEnd2 x.1 x.2 - x.2 + 1) + 55))
    (hone2 : Meets w p one2P ((emitOneCell2Spec w).withCost fun x _ =>
      let (origV, origE, _, V, E, recs, i, j, m0, q) := x
      let cell : Cell := { mkCell2 origV origE V E recs i j with face := 4 * (m0 + q) }
      230 * (j - i) + 55 * cell.encode.length + 250)) :
    Meets w p f ((emitCells2Spec w).withCost fun x _ =>
      let (origV, origE, _, V, E, recs, m0) := x
      let c2 := (scanCells2 origV origE V E recs 0 0).zipIdx.map fun p =>
        { p.1.1 with face := 4 * (m0 + p.2) }
      900 * recs.length + 60 * (c2.flatMap Cell.encode).length + 50) := by
  sep_enter ⟨origV, origE, numC, V, E, recs, m0⟩ with
    hU hkeys hk1 hk2 hrp hov hoe hvO hvL heO heL hout h4m hw3
  have hfl : recs.flatten.length = recs.length * 3 := hU.length_flatten
  wr_set allOut := c2OutFrom origV origE V E recs m0 0 0 0
  sep_apply (show Assn.free outPtr (((scanCells2 origV origE V E recs 0 0).zipIdx.map fun p =>
        { p.1.1 with face := 4 * (m0 + p.2) }).flatMap Cell.encode).length =
      Assn.list outPtr ([] : List ℕ) *
      Assn.free (outPtr + ([] : List ℕ).length) (allOut.length - ([] : List ℕ).length) by
    simp [allOut, c2OutFrom])
  sep_step; sep_step; sep_step -- i, q, pos
  sep_while (fun st : ℕ × ℕ × List ℕ =>
      let remOut := c2OutFrom origV origE V E recs m0 st.1 0 st.2.1
      (⟨[rp, recs.length, ovPtr, oePtr, vO, vL, eO, eL, m0, outPtr,
         st.1, st.2.1, st.2.2.length, 0, 0, 0],
        st.1 ≤ recs.length ∧ st.2.1 + (recs.length - st.1) ≤ recs.length ∧
          st.2.2 ++ remOut = allOut,
        870 * (recs.length - st.1) + 60 * remOut.length + 25,
        [Assn.list rp recs.flatten, Assn.list ovPtr origV, Assn.list oePtr origE,
         Assn.adj vO vL numC V, Assn.adj eO eL numC E,
         Assn.list outPtr st.2.2,
         Assn.free (outPtr + st.2.2.length) (allOut.length - st.2.2.length)]⟩ : SInv))
    (fun st => recs.length - st.1) from (0, 0, []) with ⟨i, q, acc⟩
  · sep_step
    rw [flatten_getElem_rec5 hU i 2 (by wr_omega) hcond (by wr_omega)] at hkd; subst hkd
    sep_step -- if kd == 0
    · have hrem : c2OutFrom origV origE V E recs m0 i 0 q = c2OutFrom origV origE V E recs m0 (i + 1) 0 q := by
        unfold c2OutFrom
        rw [scanCells2_step (curD := 0) hcond, ite_pos''' hcond_1]
        exact c2OutFrom_indep_curD origV origE V E recs m0 (i + 1) _ 0 q
      sep_run
      · rw [hrem]; wr_omega
      · rw [← hrem]; exact hinv_2
    · have hgt := runEnd2_gt hcond
      wr_set j := runEnd2 recs i
      wr_set cell : Cell := { mkCell2 origV origE V E recs i j with face := 4 * (m0 + q) }
      wr_set remNext := c2OutFrom origV origE V E recs m0 j 0 (q + 1)
      have hrem : c2OutFrom origV origE V E recs m0 i 0 q = cell.encode ++ remNext := by
        unfold c2OutFrom
        rw [scanCells2_step (curD := 0) hcond, ite_neg''' hcond_1]
        simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons, cell, remNext, c2OutFrom]; rfl
      have hout_eq : acc ++ cell.encode ++ remNext = allOut := by
        rw [List.append_assoc, ← hrem]; exact hinv_2
      have hlen_all : acc.length + cell.encode.length + remNext.length = allOut.length := by
        have := congrArg List.length hout_eq; simp only [List.length_append] at this; exact this
      have hab : (recs.getD i []).getD 0 0 < origV.length ∧ (recs.getD i []).getD 1 0 < origV.length := by
        rw [List.getD_eq_getElem _ _ hcond]; exact hkeys _ (List.getElem_mem hcond)
      have hbd := runEnd2_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
        ((recs.getD i []).getD 2 0 % 3) i (by wr_omega)
      have hkd1_t : (recs.getD i []).getD 2 0 % 3 = 1 →
          ∀ t, i ≤ t → t < j → (recs.getD t []).getD 2 0 / 3 < numC := by
        intro h1 t ht1 ht2
        have hkt : (recs.getD t []).getD 2 0 % 3 = 1 := (hbd.2.2.1 t ht1 ht2).2.2.trans h1
        have ht_lt : t < recs.length := by wr_omega
        rw [List.getD_eq_getElem _ _ ht_lt] at hkt ⊢; exact hk1 _ (List.getElem_mem ht_lt) hkt
      have hkd2_t : (recs.getD i []).getD 2 0 % 3 ≠ 1 →
          ∀ t, i ≤ t → t < j → (recs.getD t []).getD 2 0 / 3 < origE.length := by
        intro hne t ht1 ht2
        have hkt : (recs.getD t []).getD 2 0 % 3 = 2 := by
          have := (hbd.2.2.1 t ht1 ht2).2.2; wr_omega
        have ht_lt : t < recs.length := by wr_omega
        rw [List.getD_eq_getElem _ _ ht_lt] at hkt ⊢; exact hk2 _ (List.getElem_mem ht_lt) hkt
      have hsp :
          Assn.free (outPtr + acc.length) (allOut.length - acc.length) =
          Assn.free (outPtr + acc.length) cell.encode.length *
          Assn.free (outPtr + (acc ++ cell.encode).length) (allOut.length - (acc ++ cell.encode).length) := by
        have h1 := free_split_add2 (outPtr + acc.length) cell.encode.length
          (allOut.length - (acc ++ cell.encode).length)
        rw [show allOut.length - acc.length = cell.encode.length + (allOut.length - (acc ++ cell.encode).length) by
          simp; wr_omega, h1, show outPtr + acc.length + cell.encode.length = outPtr + (acc ++ cell.encode).length by
          simp; wr_omega]
      have hcell_len_eq : (Cell.mk (mkCell2 origV origE V E recs i j).ports
          (mkCell2 origV origE V E recs i j).verts
          (mkCell2 origV origE V E recs i j).edges
          (4 * (m0 + q))).encode.length = cell.encode.length := rfl
      have hall_len_eq : (List.flatMap Cell.encode (List.map (fun p =>
            { ports := p.1.1.ports, verts := p.1.1.verts, edges := p.1.1.edges, face := 4 * (m0 + p.2) })
            (scanCells2 origV origE V E recs 0 0).zipIdx)).length = allOut.length := rfl
      have hrem_next_eq : (c2OutFrom origV origE V E recs m0 (runEnd2 recs i) 0 (q + 1)).length = remNext.length := rfl
      have hj_eq_go : runEnd2.go recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
          ((recs.getD i []).getD 2 0 % 3) i = runEnd2 recs i := rfl
      sep_step -- seq_assoc
      sep_step from (recs, i) -- j := run2P
      sep_apply hsp
      sep_step -- seq_assoc
      sep_step from (origV, origE, numC, V, E, recs, i, j, m0, q) -- dlen := one2P
      subst hdlen
      have hcat : Assn.list outPtr acc * Assn.list (outPtr + acc.length) cell.encode =
          Assn.list outPtr (acc ++ cell.encode) := (Assn.list_append outPtr acc cell.encode).symm
      sep_apply hcat
      sep_step; sep_step -- pos := pos + dlen
      rw [show acc.length + cell.encode.length = (acc ++ cell.encode).length by simp] at hpos
      subst hpos
      have hrem_len : (c2OutFrom origV origE V E recs m0 i 0 q).length = cell.encode.length + remNext.length := by
        rw [hrem, List.length_append]
      have hgt_run : i < runEnd2 recs i := hgt.1
      sep_run
  · have hi_eq : i = recs.length := by wr_omega
    subst hi_eq
    rw [c2OutFrom_eq_nil, List.append_nil] at hinv_2
    subst hinv_2
    sep_apply (show Assn.free (outPtr + allOut.length) (allOut.length - allOut.length) = 1 by
      rw [Nat.sub_self]; simp [Assn.free])
    sep_step
  · simp [c2OutFrom]; wr_omega

/-- Auxiliary parameterized `c10` encoding from starting index `i` and cell index `q`. -/
private def c10OutFrom (origV origE : List ℕ) (V E : ℕ → List ℕ) (recs : List (List ℕ))
    (mPar i q : ℕ) : List ℕ :=
  (((scanCells10 origV origE V E recs i).zipIdx q).map fun p =>
    { p.1.1 with face := 4 * (mPar + p.2) + 2 }).flatMap Cell.encode

private lemma c10OutFrom_eq_nil {origV origE : List ℕ} {V E : ℕ → List ℕ}
    {recs : List (List ℕ)} {mPar q : ℕ} :
    c10OutFrom origV origE V E recs mPar recs.length q = [] := by
  unfold c10OutFrom scanCells10; simp

/-- Scan `recs10Sorted`, emitting all encoded 1-terminal and 0-terminal cells into `outPtr ..`,
returning total words written. -/
wram_def emitCells10 (run10P one10P : ℕ)
    (rp, nRec, origV, origE, vO, vL, eO, eL, mPar, outPtr) {
  i := 0
  q := 0
  pos := 0
  while i < nRec {
    j := run10P(rp, nRec, i)
    dlen := one10P(rp, i, j, origV, origE, vO, vL, eO, eL, mPar, q, outPtr + pos)
    pos := pos + dlen
    q := q + 1
    i := j
    j := 0; dlen := 0
  }
  return pos
}

def emitCells10Spec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × List (List ℕ) × ℕ) where
  pre := fun (origV, origE, numC, V, E, recs, mPar) args =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let c10 := (scanCells10 origV origE V E recs 0).zipIdx.map fun p =>
      { p.1.1 with face := 4 * (mPar + p.2) + 2 }
    let out := c10.flatMap Cell.encode
    ⌜args = [rp, recs.length, ovPtr, oePtr, vO, vL, eO, eL, mPar, outPtr] ∧
      Uniform 2 recs ∧
      (∀ r ∈ recs, r.getD 0 0 < origV.length) ∧
      (∀ r ∈ recs, r.getD 1 0 % 3 = 0 ∨ r.getD 1 0 % 3 = 1 → r.getD 1 0 / 3 < numC) ∧
      (∀ r ∈ recs, r.getD 1 0 % 3 = 2 → r.getD 1 0 / 3 < origE.length) ∧
      rp + recs.length * 2 + 2 < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ oePtr + origE.length < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      outPtr + out.length + 1 < 2 ^ w ∧
      4 * (mPar + recs.length) + 4 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.free outPtr out.length
  post := fun (origV, origE, numC, V, E, recs, mPar) args v =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (outPtr : ℕ),
    let c10 := (scanCells10 origV origE V E recs 0).zipIdx.map fun p =>
      { p.1.1 with face := 4 * (mPar + p.2) + 2 }
    let out := c10.flatMap Cell.encode
    ⌜args = [rp, recs.length, ovPtr, oePtr, vO, vL, eO, eL, mPar, outPtr] ∧
      v = out.length⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E * Assn.list outPtr out

set_option maxHeartbeats 400000 in
theorem emitCells10_meets {w : ℕ} {p : Program} {f run10P one10P : ℕ}
    (hproc : p.procs[f]? = some (emitCells10 run10P one10P))
    (hrun10 : Meets w p run10P ((findRunEnd10Spec w).withCost fun x _ =>
      70 * (runEnd10 x.1 x.2 - x.2 + 1) + 50))
    (hone10 : Meets w p one10P ((emitOneCell10Spec w).withCost fun x _ =>
      let (origV, origE, _, V, E, recs, i, j, mPar, q) := x
      let cell : Cell := { mkCell10 origV origE V E recs i j with face := 4 * (mPar + q) + 2 }
      230 * (j - i) + 55 * cell.encode.length + 250)) :
    Meets w p f ((emitCells10Spec w).withCost fun x _ =>
      let (origV, origE, _, V, E, recs, mPar) := x
      let c10 := (scanCells10 origV origE V E recs 0).zipIdx.map fun p =>
        { p.1.1 with face := 4 * (mPar + p.2) + 2 }
      850 * recs.length + 60 * (c10.flatMap Cell.encode).length + 50) := by
  sep_enter ⟨origV, origE, numC, V, E, recs, mPar⟩ with
    hU hkeys hk01 hk2 hrp hov hoe hvO hvL heO heL hout h4m hw3
  wr_set allOut := c10OutFrom origV origE V E recs mPar 0 0
  sep_apply (show Assn.free outPtr (((scanCells10 origV origE V E recs 0).zipIdx.map fun p =>
        { p.1.1 with face := 4 * (mPar + p.2) + 2 }).flatMap Cell.encode).length =
      Assn.list outPtr ([] : List ℕ) *
      Assn.free (outPtr + ([] : List ℕ).length) (allOut.length - ([] : List ℕ).length) by
    simp [allOut, c10OutFrom])
  sep_step; sep_step; sep_step -- i, q, pos
  sep_while (fun st : ℕ × ℕ × List ℕ =>
      let remOut := c10OutFrom origV origE V E recs mPar st.1 st.2.1
      (⟨[rp, recs.length, ovPtr, oePtr, vO, vL, eO, eL, mPar, outPtr,
         st.1, st.2.1, st.2.2.length, 0, 0],
        st.1 ≤ recs.length ∧ st.2.1 + (recs.length - st.1) ≤ recs.length ∧
          st.2.2 ++ remOut = allOut,
        820 * (recs.length - st.1) + 60 * remOut.length + 25,
        [Assn.list rp recs.flatten, Assn.list ovPtr origV, Assn.list oePtr origE,
         Assn.adj vO vL numC V, Assn.adj eO eL numC E,
         Assn.list outPtr st.2.2,
         Assn.free (outPtr + st.2.2.length) (allOut.length - st.2.2.length)]⟩ : SInv))
    (fun st => recs.length - st.1) from (0, 0, []) with ⟨i, q, acc⟩
  · have hgt := runEnd10_gt hcond
    wr_set j := runEnd10 recs i
    wr_set cell : Cell := { mkCell10 origV origE V E recs i j with face := 4 * (mPar + q) + 2 }
    wr_set remNext := c10OutFrom origV origE V E recs mPar j (q + 1)
    have hrem : c10OutFrom origV origE V E recs mPar i q = cell.encode ++ remNext := by
      unfold c10OutFrom
      rw [scanCells10_step hcond]
      simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons, cell, remNext, c10OutFrom]; rfl
    have hout_eq : acc ++ cell.encode ++ remNext = allOut := by
      rw [List.append_assoc, ← hrem]; exact hinv_2
    have hlen_all : acc.length + cell.encode.length + remNext.length = allOut.length := by
      have := congrArg List.length hout_eq; simp only [List.length_append] at this; exact this
    have hu_lt : (recs.getD i []).getD 0 0 < origV.length := by
      rw [List.getD_eq_getElem _ _ hcond]; exact hkeys _ (List.getElem_mem hcond)
    have hbd := runEnd10_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0 % 3) i (by wr_omega)
    have hkd01_t : (recs.getD i []).getD 1 0 % 3 = 0 ∨ (recs.getD i []).getD 1 0 % 3 = 1 →
        ∀ t, i ≤ t → t < j → (recs.getD t []).getD 1 0 / 3 < numC := by
      intro h01 t ht1 ht2
      have hkt : (recs.getD t []).getD 1 0 % 3 = 0 ∨ (recs.getD t []).getD 1 0 % 3 = 1 := by
        have := (hbd.2.2.1 t ht1 ht2).2; rcases h01 with h0 | h1 <;> [left; right] <;> wr_omega
      have ht_lt : t < recs.length := by wr_omega
      rw [List.getD_eq_getElem _ _ ht_lt] at hkt ⊢; exact hk01 _ (List.getElem_mem ht_lt) hkt
    have hkd2_t : (recs.getD i []).getD 1 0 % 3 ≠ 0 ∧ (recs.getD i []).getD 1 0 % 3 ≠ 1 →
        ∀ t, i ≤ t → t < j → (recs.getD t []).getD 1 0 / 3 < origE.length := by
      intro hne t ht1 ht2
      have hkt : (recs.getD t []).getD 1 0 % 3 = 2 := by
        have := (hbd.2.2.1 t ht1 ht2).2; wr_omega
      have ht_lt : t < recs.length := by wr_omega
      rw [List.getD_eq_getElem _ _ ht_lt] at hkt ⊢; exact hk2 _ (List.getElem_mem ht_lt) hkt
    have hsp :
        Assn.free (outPtr + acc.length) (allOut.length - acc.length) =
        Assn.free (outPtr + acc.length) cell.encode.length *
        Assn.free (outPtr + (acc ++ cell.encode).length) (allOut.length - (acc ++ cell.encode).length) := by
      have h1 := free_split_add2 (outPtr + acc.length) cell.encode.length
        (allOut.length - (acc ++ cell.encode).length)
      rw [show allOut.length - acc.length = cell.encode.length + (allOut.length - (acc ++ cell.encode).length) by
        simp; wr_omega, h1, show outPtr + acc.length + cell.encode.length = outPtr + (acc ++ cell.encode).length by
        simp; wr_omega]
    have hcell_len_eq : (Cell.mk (mkCell10 origV origE V E recs i j).ports
        (mkCell10 origV origE V E recs i j).verts
        (mkCell10 origV origE V E recs i j).edges
        (4 * (mPar + q) + 2)).encode.length = cell.encode.length := rfl
    have hgt_run : i < runEnd10 recs i := hgt.1
    have hall_len_eq : (List.flatMap Cell.encode (List.map (fun p =>
          { ports := p.1.1.ports, verts := p.1.1.verts, edges := p.1.1.edges, face := 4 * (mPar + p.2) + 2 })
          (scanCells10 origV origE V E recs 0).zipIdx)).length = allOut.length := rfl
    have hrem_next_eq : (c10OutFrom origV origE V E recs mPar (runEnd10 recs i) (q + 1)).length = remNext.length := rfl
    have hj_eq_go : runEnd10.go recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0 % 3) i =
        runEnd10 recs i := rfl
    sep_step from (recs, i) -- j := run10P
    sep_apply hsp
    sep_step from (origV, origE, numC, V, E, recs, i, j, mPar, q) -- dlen := one10P
    subst hdlen
    have hcat : Assn.list outPtr acc * Assn.list (outPtr + acc.length) cell.encode =
        Assn.list outPtr (acc ++ cell.encode) := (Assn.list_append outPtr acc cell.encode).symm
    sep_apply hcat
    sep_step -- pos := pos + dlen
    rw [show acc.length + cell.encode.length = (acc ++ cell.encode).length by simp] at hpos
    subst hpos
    have hrem_len : (c10OutFrom origV origE V E recs mPar i q).length = cell.encode.length + remNext.length := by
      rw [hrem, List.length_append]
    sep_run
  · have hi_eq : i = recs.length := by wr_omega
    subst hi_eq
    rw [c10OutFrom_eq_nil, List.append_nil] at hinv_2
    subst hinv_2
    sep_apply (show Assn.free (outPtr + allOut.length) (allOut.length - allOut.length) = 1 by
      rw [Nat.sub_self]; simp [Assn.free])
    sep_step
  · simp [c10OutFrom]; wr_omega

/-! ## Section 5: Linear bound on `R.encode.length` for `diskOutputRendition` -/

private lemma sum_map_encode_le_of_sum_parts {cs : List Cell} :
    (cs.map fun c => c.encode.length).sum =
      4 * cs.length + (cs.map fun c => c.ports.length).sum +
        (cs.map fun c => c.verts.length).sum + (cs.map fun c => c.edges.length).sum := by
  induction cs with
  | nil => simp
  | cons c tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [length_cell_encode]; wr_omega

private lemma list_drop_eq_slice_append {α : Type*} {xs : List α} {i j : ℕ} (hij : i ≤ j) :
    xs.drop i = listSlice xs i j ++ xs.drop j := by
  unfold listSlice
  conv_lhs => rw [← List.take_append_drop (j - i) (xs.drop i)]
  rw [List.drop_drop, show i + (j - i) = j by wr_omega]

private lemma length_flatMap_map_eq {α : Type*} (F : ℕ → List ℕ) (g : α → ℕ) (xs : List α) :
    ((xs.map g).flatMap F).length = (xs.map fun r => (F (g r)).length).sum := by
  induction xs with
  | nil => simp
  | cons r tl ih =>
    rw [List.map_cons, List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]

private lemma sum_verts_edges_scanCells3 (P_0 : PosRot) (origV : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i curZ : ℕ) :
    let cs := (scanCells3 P_0 origV V E recs i curZ).map Prod.fst
    (cs.map fun c => c.ports.length).sum ≤ 3 * cs.length ∧
    (cs.map fun c => c.verts.length).sum ≤
      3 * cs.length + (((recs.drop i).filter fun r => decide (r.getD 3 0 % 2 = 1)).map
        fun r => (V (r.getD 3 0 / 2)).length).sum ∧
    (cs.map fun c => c.edges.length).sum ≤
      (((recs.drop i).filter fun r => decide (r.getD 3 0 % 2 = 1)).map
        fun r => (E (r.getD 3 0 / 2)).length).sum := by
  by_cases hi : i < recs.length
  · rw [scanCells3_step hi]
    by_cases hodd : (recs.getD i []).getD 3 0 % 2 = 1
    · rw [ite_pos''' hodd]
      wr_set j := runEnd3 recs i
      have hgt := runEnd3_gt hi hodd
      have _ : recs.length - j < recs.length - i := by wr_omega
      have ih := sum_verts_edges_scanCells3 P_0 origV V E recs j curZ
      have hdrop : recs.drop i = listSlice recs i j ++ recs.drop j := list_drop_eq_slice_append hgt.1.le
      have hslice_all : ∀ r ∈ listSlice recs i j, r.getD 3 0 % 2 = 1 := by
        intro r hr
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
        have ht_lt : t < j - i := by
          simp only [listSlice, List.length_take, List.length_drop] at ht; wr_omega
        have hget : (listSlice recs i j)[t]'ht = recs.getD (i + t) [] := by
          simp only [listSlice, List.getElem_take, List.getElem_drop,
            List.getD_eq_getElem _ _ (by wr_omega : i + t < recs.length)]
        rw [hget]
        have hbd := runEnd3_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
          ((recs.getD i []).getD 2 0) i (by wr_omega)
        have hj_def : runEnd3.go recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
            ((recs.getD i []).getD 2 0) i = j := rfl
        rw [hj_def] at hbd
        exact (hbd.2.2.1 (i + t) (by wr_omega) (by wr_omega)).2.2.2
      have hfilt_slice : (listSlice recs i j).filter (fun r => decide (r.getD 3 0 % 2 = 1)) =
          listSlice recs i j := by
        rw [List.filter_eq_self]; intro r hr; simp only [decide_eq_true_eq]; exact hslice_all r hr
      simp only [List.map_cons, List.sum_cons, List.length_cons, mkCell3,
        List.length_append, List.length_nil, hdrop, List.filter_append, hfilt_slice,
        List.map_append, List.sum_append, length_flatMap_map_eq] at ih ⊢
      wr_omega
    · rw [ite_neg''' hodd]
      have _ : recs.length - (i + 1) < recs.length - i := by wr_omega
      have ih := sum_verts_edges_scanCells3 P_0 origV V E recs (i + 1) ((recs.getD i []).getD 3 0 / 2)
      have hdrop : recs.drop i = recs[i]'hi :: recs.drop (i + 1) := List.drop_eq_getElem_cons hi
      have hdec : decide ((recs[i]'hi).getD 3 0 % 2 = 1) = false := by
        rw [← List.getD_eq_getElem _ _ hi]; simp only [decide_eq_false_iff_not]; exact hodd
      rw [hdrop, List.filter_cons, hdec]
      simpa using ih
  · unfold scanCells3; simp [hi]
termination_by recs.length - i

private lemma sum_verts_edges_scanCells2 (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i curD : ℕ) :
    let cs := (scanCells2 origV origE V E recs i curD).map Prod.fst
    (cs.map fun c => c.ports.length).sum ≤ 2 * cs.length ∧
    (cs.map fun c => c.verts.length).sum ≤
      2 * cs.length + (((recs.drop i).filter fun r => decide (r.getD 2 0 % 3 = 1)).map
        fun r => (V (r.getD 2 0 / 3)).length).sum ∧
    (cs.map fun c => c.edges.length).sum ≤
      (((recs.drop i).filter fun r => decide (r.getD 2 0 % 3 = 1)).map
        fun r => (E (r.getD 2 0 / 3)).length).sum +
      ((recs.drop i).filter fun r => decide (r.getD 2 0 % 3 = 2)).length := by
  by_cases hi : i < recs.length
  · rw [scanCells2_step hi]
    by_cases h0 : (recs.getD i []).getD 2 0 % 3 = 0
    · rw [ite_pos''' h0]
      have _ : recs.length - (i + 1) < recs.length - i := by wr_omega
      have ih := sum_verts_edges_scanCells2 origV origE V E recs (i + 1) ((recs.getD i []).getD 2 0 / 3)
      have hdrop : recs.drop i = recs[i]'hi :: recs.drop (i + 1) := List.drop_eq_getElem_cons hi
      have h0' : (recs[i]'hi).getD 2 0 % 3 = 0 := by rwa [← List.getD_eq_getElem _ _ hi]
      have hd1 : decide ((recs[i]'hi).getD 2 0 % 3 = 1) = false := by
        simp only [decide_eq_false_iff_not]; wr_omega
      have hd2 : decide ((recs[i]'hi).getD 2 0 % 3 = 2) = false := by
        simp only [decide_eq_false_iff_not]; wr_omega
      rw [hdrop, List.filter_cons, List.filter_cons, hd1, hd2]
      simpa using ih
    · rw [ite_neg''' h0]
      wr_set j := runEnd2 recs i
      have hgt := runEnd2_gt hi
      have _ : recs.length - j < recs.length - i := by wr_omega
      have ih := sum_verts_edges_scanCells2 origV origE V E recs j curD
      have hdrop : recs.drop i = listSlice recs i j ++ recs.drop j := list_drop_eq_slice_append hgt.1.le
      have hslice_kd : ∀ r ∈ listSlice recs i j, r.getD 2 0 % 3 = (recs.getD i []).getD 2 0 % 3 := by
        intro r hr
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
        have ht_lt : t < j - i := by simp only [listSlice, List.length_take, List.length_drop] at ht; wr_omega
        have hget : (listSlice recs i j)[t]'ht = recs.getD (i + t) [] := by
          simp only [listSlice, List.getElem_take, List.getElem_drop,
            List.getD_eq_getElem _ _ (by wr_omega : i + t < recs.length)]
        rw [hget]
        have hbd := runEnd2_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
          ((recs.getD i []).getD 2 0 % 3) i (by wr_omega)
        have hj_def : runEnd2.go recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
            ((recs.getD i []).getD 2 0 % 3) i = j := rfl
        rw [hj_def] at hbd
        exact (hbd.2.2.1 (i + t) (by wr_omega) (by wr_omega)).2.2
      by_cases h1 : (recs.getD i []).getD 2 0 % 3 = 1
      · have hf1 : (listSlice recs i j).filter (fun r => decide (r.getD 2 0 % 3 = 1)) = listSlice recs i j := by
          rw [List.filter_eq_self]; intro r hr; simp only [decide_eq_true_eq]; rw [hslice_kd r hr, h1]
        simp only [List.map_cons, List.sum_cons, List.length_cons, mkCell2, ite_pos''' h1,
          List.length_append, List.length_nil, hdrop, List.filter_append, hf1,
          List.map_append, List.sum_append, length_flatMap_map_eq] at ih ⊢
        wr_omega
      · have h2 : (recs.getD i []).getD 2 0 % 3 = 2 := by wr_omega
        have hf2 : (listSlice recs i j).filter (fun r => decide (r.getD 2 0 % 3 = 2)) = listSlice recs i j := by
          rw [List.filter_eq_self]; intro r hr; simp only [decide_eq_true_eq]; rw [hslice_kd r hr, h2]
        simp only [List.map_cons, List.sum_cons, List.length_cons, mkCell2, ite_neg''' h1,
          List.length_map, List.length_nil, hdrop, List.filter_append, hf2,
          List.map_append, List.sum_append, List.length_append] at ih ⊢
        wr_omega
  · unfold scanCells2; simp [hi]
termination_by recs.length - i

private lemma sum_verts_edges_scanCells10 (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i : ℕ) :
    let cs := (scanCells10 origV origE V E recs i).map Prod.fst
    (cs.map fun c => c.ports.length).sum ≤ cs.length ∧
    (cs.map fun c => c.verts.length).sum ≤
      cs.length + (((recs.drop i).filter fun r => decide (r.getD 1 0 % 3 ≠ 2)).map
        fun r => (V (r.getD 1 0 / 3)).length).sum ∧
    (cs.map fun c => c.edges.length).sum ≤
      (((recs.drop i).filter fun r => decide (r.getD 1 0 % 3 ≠ 2)).map
        fun r => (E (r.getD 1 0 / 3)).length).sum +
      ((recs.drop i).filter fun r => decide (r.getD 1 0 % 3 = 2)).length := by
  by_cases hi : i < recs.length
  · rw [scanCells10_step hi]
    wr_set j := runEnd10 recs i
    have hgt := runEnd10_gt hi
    have _ : recs.length - j < recs.length - i := by wr_omega
    have ih := sum_verts_edges_scanCells10 origV origE V E recs j
    have hdrop : recs.drop i = listSlice recs i j ++ recs.drop j := list_drop_eq_slice_append hgt.1.le
    have hslice_kd : ∀ r ∈ listSlice recs i j, r.getD 1 0 % 3 = (recs.getD i []).getD 1 0 % 3 := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
      have ht_lt : t < j - i := by simp only [listSlice, List.length_take, List.length_drop] at ht; wr_omega
      have hget : (listSlice recs i j)[t]'ht = recs.getD (i + t) [] := by
        simp only [listSlice, List.getElem_take, List.getElem_drop,
          List.getD_eq_getElem _ _ (by wr_omega : i + t < recs.length)]
      rw [hget]
      have hbd := runEnd10_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0 % 3) i (by wr_omega)
      have hj_def : runEnd10.go recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0 % 3) i = j := rfl
      rw [hj_def] at hbd
      exact (hbd.2.2.1 (i + t) (by wr_omega) (by wr_omega)).2
    by_cases h0 : (recs.getD i []).getD 1 0 % 3 = 0
    · have hf0 : (listSlice recs i j).filter (fun r => decide (r.getD 1 0 % 3 ≠ 2)) = listSlice recs i j := by
        rw [List.filter_eq_self]; intro r hr; simp only [decide_eq_true_eq]; rw [hslice_kd r hr, h0]; wr_omega
      simp only [List.map_cons, List.sum_cons, List.length_cons, mkCell10, ite_pos''' h0,
        List.length_nil, List.length_append, hdrop, List.filter_append, hf0, List.map_append,
        List.sum_append, length_flatMap_map_eq] at ih ⊢
      wr_omega
    · by_cases h1 : (recs.getD i []).getD 1 0 % 3 = 1
      · have hf1 : (listSlice recs i j).filter (fun r => decide (r.getD 1 0 % 3 ≠ 2)) = listSlice recs i j := by
          rw [List.filter_eq_self]; intro r hr; simp only [decide_eq_true_eq]; rw [hslice_kd r hr, h1]; wr_omega
        simp only [List.map_cons, List.sum_cons, List.length_cons, mkCell10, ite_neg''' h0, ite_pos''' h1,
          List.length_append, List.length_nil, hdrop, List.filter_append, hf1,
          List.map_append, List.sum_append, length_flatMap_map_eq] at ih ⊢
        wr_omega
      · have h2 : (recs.getD i []).getD 1 0 % 3 = 2 := by wr_omega
        have hf2 : (listSlice recs i j).filter (fun r => decide (r.getD 1 0 % 3 = 2)) = listSlice recs i j := by
          rw [List.filter_eq_self]; intro r hr; simp only [decide_eq_true_eq]; rw [hslice_kd r hr, h2]
        simp only [List.map_cons, List.sum_cons, List.length_cons, mkCell10, ite_neg''' h0, ite_neg''' h1,
          List.length_map, List.length_nil, hdrop, List.filter_append, hf2,
          List.map_append, List.sum_append, List.length_append] at ih ⊢
        wr_omega
  · unfold scanCells10; simp [hi]
termination_by recs.length - i

private lemma sum_range_len_eq_start (F : ℕ → List ℕ) (n : ℕ) :
    ((List.range n).map fun c => (F c).length).sum = start F n := by
  induction n with
  | zero => simp [start]
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, start_succ]

private lemma start_adjOf_le5 {ps : List (ℕ × ℕ)} {n : ℕ} :
    start (adjOf ps) n ≤ ps.length := by
  rw [← sum_range_len_eq_start]
  induction ps with
  | nil =>
    have hz : ((List.range n).map fun u => (adjOf [] u).length).sum = 0 := by
      apply List.sum_eq_zero; intro x hx; simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨_, _, rfl⟩ := hx; simp [adjOf]
    rw [hz]; simp
  | cons p tl ih =>
    have hstep : ∀ u, (adjOf (p :: tl) u).length = (adjOf tl u).length + if p.1 = u then 1 else 0 := by
      intro u; simp only [adjOf, List.filter_cons, List.length_map]
      by_cases h : p.1 = u <;> simp [h, Nat.add_comm]
    simp_rw [hstep]; rw [List.sum_map_add]
    have h1 : ∀ m, ((List.range m).map fun u => if p.1 = u then 1 else 0).sum ≤ 1 := by
      intro m; induction m with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases hk : p.1 = k
        · rw [ite_pos''' hk]
          have hz : ((List.range k).map fun u => if p.1 = u then 1 else 0).sum = 0 := by
            apply List.sum_eq_zero; intro x hx; simp only [List.mem_map, List.mem_range] at hx
            obtain ⟨u, hu, rfl⟩ := hx; rw [ite_neg''' (by wr_omega)]
          rw [hz]
        · rw [ite_neg''' hk]; wr_omega
    have := h1 n; simp only [List.length_cons]; wr_omega

/-- Sum of `(pieceVerts L n numC c).length` over `c < numC` is at most `n`. -/
theorem sum_pieceVerts_le (L : List ℕ) (n numC : ℕ) :
    ((List.range numC).map fun c => (pieceVerts L n numC c).length).sum ≤ n := by
  rw [sum_range_len_eq_start]
  have h1 : start (adjOf (vertPairs L n numC)) numC ≤ (vertPairs L n numC).length := start_adjOf_le5
  have h2 : (vertPairs L n numC).length ≤ n := by simp [vertPairs]
  exact h1.trans h2

/-- Sum of `(pieceEdgeIds G L numC c).length` over `c < numC` is at most `G.m`. -/
theorem sum_pieceEdgeIds_le (G : Graph) (L : List ℕ) (numC : ℕ) :
    ((List.range numC).map fun c => (pieceEdgeIds G L numC c).length).sum ≤ G.m := by
  rw [sum_range_len_eq_start]
  have h1 : start (adjOf (edgePairs G L numC)) numC ≤ (edgePairs G L numC).length := start_adjOf_le5
  have h2 : (edgePairs G L numC).length ≤ G.m := by simp [edgePairs]
  exact h1.trans h2

/-- Helper: sum of `f (r.getD kf 0 / dv)` over `comp*RecsPrefix` is bounded by `∑_{c < numC} f c`. -/
private lemma sum_comp_recs_le {numC : ℕ} (N : ℕ → List ℕ) (embR : List ℕ) (F : ℕ → List ℕ) :
    ((comp3RecsPrefix N embR numC).map fun r => (F (r.getD 3 0 / 2)).length).sum +
    ((comp2RecsPrefix N embR numC).map fun r => (F (r.getD 2 0 / 3)).length).sum +
    ((comp1RecsPrefix N embR numC).map fun r => (F (r.getD 1 0 / 3)).length).sum +
    ((comp0RecsPrefix N numC).map fun r => (F (r.getD 1 0 / 3)).length).sum ≤
      ((List.range numC).map fun c => (F c).length).sum := by
  induction numC with
  | zero => simp [comp3RecsPrefix, comp2RecsPrefix, comp1RecsPrefix, comp0RecsPrefix]
  | succ k ih =>
    have h3 : ((comp3RecsPrefix N embR (k + 1)).map fun r => (F (r.getD 3 0 / 2)).length).sum =
        ((comp3RecsPrefix N embR k).map fun r => (F (r.getD 3 0 / 2)).length).sum +
        (if (N k).length = 3 then (F k).length else 0) := by
      unfold comp3RecsPrefix
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append]
      split_ifs
      · simp only [List.map_singleton, List.sum_singleton]
        obtain ⟨s0, s1, s2, hs, _, _, _⟩ := sort3_spec (embR.getD ((N k).getD 0 0) 0)
          (embR.getD ((N k).getD 1 0) 0) (embR.getD ((N k).getD 2 0) 0)
        rw [hs]; simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
        rw [show (2 * k + 1) / 2 = k by wr_omega]
      · simp
    have h2 : ((comp2RecsPrefix N embR (k + 1)).map fun r => (F (r.getD 2 0 / 3)).length).sum =
        ((comp2RecsPrefix N embR k).map fun r => (F (r.getD 2 0 / 3)).length).sum +
        (if (N k).length = 2 then (F k).length else 0) := by
      unfold comp2RecsPrefix
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append]
      by_cases hl2 : (N k).length = 2
      · rw [ite_pos''' hl2, ite_pos''' hl2]; dsimp only
        split_ifs <;>
        · simp only [List.map_singleton, List.sum_singleton, List.getD_cons_succ, List.getD_cons_zero]
          rw [show (3 * k + 1) / 3 = k by wr_omega]
      · rw [ite_neg''' hl2, ite_neg''' hl2]; simp
    have h1 : ((comp1RecsPrefix N embR (k + 1)).map fun r => (F (r.getD 1 0 / 3)).length).sum =
        ((comp1RecsPrefix N embR k).map fun r => (F (r.getD 1 0 / 3)).length).sum +
        (if (N k).length = 1 then (F k).length else 0) := by
      unfold comp1RecsPrefix
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append]
      split_ifs
      · simp only [List.map_singleton, List.sum_singleton, List.getD_cons_succ, List.getD_cons_zero]
        rw [show (3 * k + 1) / 3 = k by wr_omega]
      · simp
    have h0 : ((comp0RecsPrefix N (k + 1)).map fun r => (F (r.getD 1 0 / 3)).length).sum =
        ((comp0RecsPrefix N k).map fun r => (F (r.getD 1 0 / 3)).length).sum +
        (if (N k).length = 0 then (F k).length else 0) := by
      unfold comp0RecsPrefix
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append]
      split_ifs
      · simp only [List.map_singleton, List.sum_singleton, List.getD_cons_succ, List.getD_cons_zero]
        rw [show (3 * k) / 3 = k by wr_omega]
      · simp
    rw [h3, h2, h1, h0, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    split_ifs <;> wr_omega

/-- Linear bound on `(diskOutputRendition …).encode.length` for `diskGroupPlan`:
`R.encode.length ≤ 160 * S.graph.n + 70 * S.graph.m + 10`. -/
theorem diskGroupPlan_encode_length_le {S : Society} {nB numC : ℕ} {P_0 : PosRot}
    {origV origE embR L : List ℕ} {N : ℕ → List ℕ} {C_B : Graph} {triRecs : List (List ℕ)}
    {isEven : Bool} {d_0 : ℕ}
    (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed) (hP0_n : P_0.n = nB)
    (hP0_loopless : ∀ e < P_0.m, (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2)
    (hnB : nB ≤ S.graph.n) (hnumC : numC ≤ S.graph.n) (hCBm : C_B.m ≤ S.graph.m)
    (hP0m : P_0.m ≤ S.graph.m + 5 * S.graph.n)
    (hrecs3_perm : (recs3Sorted nB triRecs numC N embR).Perm (recs3Raw triRecs numC N embR))
    (hrecs2_perm : (recs2Sorted nB P_0 numC N embR C_B).Perm (recs2Raw P_0 numC N embR C_B))
    (hrecs10_perm : (recs10Sorted nB numC N embR C_B).Perm (recs10Raw numC N embR C_B))
    (htri_even : ∀ r ∈ triRecs, r.getD 3 0 % 2 = 0)
    (hc2_lt : ∀ p ∈ (diskGroupPlan nB P_0 origV origE embR numC N
        (pieceVerts L S.graph.n numC) (pieceEdgeIds S.graph L numC) C_B triRecs).cells2,
        p.2 < 2 * P_0.m)
    (hc10_lt : ∀ p ∈ (diskGroupPlan nB P_0 origV origE embR numC N
        (pieceVerts L S.graph.n numC) (pieceEdgeIds S.graph L numC) C_B triRecs).cells10,
        p.2 < nB) :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let plan := diskGroupPlan nB P_0 origV origE embR numC N V E C_B triRecs
    let R := diskOutputRendition nB (fun u => origV.getD u 0) P_0 plan isEven d_0
    R.encode.length ≤ 160 * S.graph.n + 70 * S.graph.m + 10 := by
  intro V E plan R
  have hsb := diskGroupPlan_size_bounds (S := S) (L := L) (origV := origV) (origE := origE)
    hnB hnumC hCBm hP0m hrecs3_perm hrecs2_perm hrecs10_perm htri_even
  have hfin := diskFinalRot_basic hP0 hCl0 hP0_n hP0_loopless hc2_lt hc10_lt
  have hmap_len : R.map.encode.length = 1 + 16 * (diskFinalRot P_0 nB plan).m :=
    posRot_toNodeMap_encode_length ..
  have hm_fin : (diskFinalRot P_0 nB plan).m ≤ 8 * S.graph.n + 3 * S.graph.m := by
    rw [hfin.2.2.2.2.1]; exact hsb.2.2.2.2.2
  have h3 := sum_verts_edges_scanCells3 P_0 origV V E (recs3Sorted nB triRecs numC N embR) 0 0
  have h2 := sum_verts_edges_scanCells2 origV origE V E (recs2Sorted nB P_0 numC N embR C_B) 0 0
  have h10 := sum_verts_edges_scanCells10 origV origE V E (recs10Sorted nB numC N embR C_B) 0
  simp only [List.drop_zero] at h3 h2 h10
  have hperm_sum : ∀ {xs ys : List (List ℕ)} (h : xs.Perm ys) (p : List ℕ → Bool) (g : List ℕ → ℕ),
      ((xs.filter p).map g).sum = ((ys.filter p).map g).sum :=
    fun h p g => ((h.filter p).map g).sum_eq
  have h3_filt : ∀ (F : ℕ → List ℕ),
      (((recs3Sorted nB triRecs numC N embR).filter fun r => decide (r.getD 3 0 % 2 = 1)).map
        fun r => (F (r.getD 3 0 / 2)).length).sum =
      ((comp3RecsPrefix N embR numC).map fun r => (F (r.getD 3 0 / 2)).length).sum := by
    intro F; rw [hperm_sum hrecs3_perm]; unfold recs3Raw
    rw [List.filter_append, List.map_append, List.sum_append]
    have htri0 : (triRecs.filter fun r => decide (r.getD 3 0 % 2 = 1)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr; have := htri_even r hr
      simp only [decide_eq_true_eq]; wr_omega
    have hc3_all : (comp3RecsPrefix N embR numC).filter (fun r => decide (r.getD 3 0 % 2 = 1)) =
        comp3RecsPrefix N embR numC := by
      rw [List.filter_eq_self]; intro r hr
      simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨c, _, hc⟩ := hr; split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc
        obtain ⟨s0, s1, s2, hs, _, _, _⟩ := sort3_spec (embR.getD ((N c).getD 0 0) 0)
          (embR.getD ((N c).getD 1 0) 0) (embR.getD ((N c).getD 2 0) 0)
        rw [hs]; simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
          decide_eq_true_eq]; wr_omega
      · simp at hc
    rw [htri0, hc3_all]; simp
  have h2_f1 : ∀ (F : ℕ → List ℕ),
      (((recs2Sorted nB P_0 numC N embR C_B).filter fun r => decide (r.getD 2 0 % 3 = 1)).map
        fun r => (F (r.getD 2 0 / 3)).length).sum =
      ((comp2RecsPrefix N embR numC).map fun r => (F (r.getD 2 0 / 3)).length).sum := by
    intro F; rw [hperm_sum hrecs2_perm]; unfold recs2Raw
    rw [List.filter_append, List.filter_append, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have hd0 : (dart2RecsPrefix P_0 (2 * P_0.m)).filter (fun r => decide (r.getD 2 0 % 3 = 1)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr
      simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨d, _, hd⟩ := hr; split_ifs at hd
      · simp only [List.mem_singleton] at hd; subst hd
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp at hd
    have he0 : (edge2RecsPrefix C_B C_B.m).filter (fun r => decide (r.getD 2 0 % 3 = 1)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr
      simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨j, _, hj⟩ := hr; split_ifs at hj
      · simp at hj
      · simp only [List.mem_singleton] at hj; subst hj
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp only [List.mem_singleton] at hj; subst hj
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
    have hc2_all : (comp2RecsPrefix N embR numC).filter (fun r => decide (r.getD 2 0 % 3 = 1)) =
        comp2RecsPrefix N embR numC := by
      rw [List.filter_eq_self]; intro r hr
      simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨c, _, hc⟩ := hr; split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp at hc
    rw [hd0, he0, hc2_all]; simp
  have h2_f2 : ((recs2Sorted nB P_0 numC N embR C_B).filter fun r => decide (r.getD 2 0 % 3 = 2)).length ≤ C_B.m := by
    rw [(hrecs2_perm.filter _).length_eq]; unfold recs2Raw
    rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
    have hd0 : (dart2RecsPrefix P_0 (2 * P_0.m)).filter (fun r => decide (r.getD 2 0 % 3 = 2)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr
      simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨d, _, hd⟩ := hr; split_ifs at hd
      · simp only [List.mem_singleton] at hd; subst hd
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp at hd
    have hc0 : (comp2RecsPrefix N embR numC).filter (fun r => decide (r.getD 2 0 % 3 = 2)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr
      simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨c, _, hc⟩ := hr; split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp at hc
    rw [hd0, hc0]; simp only [List.length_nil, Nat.zero_add]
    exact (List.length_filter_le ..).trans (length_edge2RecsPrefix_le C_B C_B.m)
  have h10_f01 : ∀ (F : ℕ → List ℕ),
      (((recs10Sorted nB numC N embR C_B).filter fun r => decide (r.getD 1 0 % 3 ≠ 2)).map
        fun r => (F (r.getD 1 0 / 3)).length).sum =
      ((comp0RecsPrefix N numC).map fun r => (F (r.getD 1 0 / 3)).length).sum +
      ((comp1RecsPrefix N embR numC).map fun r => (F (r.getD 1 0 / 3)).length).sum := by
    intro F; rw [hperm_sum hrecs10_perm]; unfold recs10Raw
    rw [List.filter_append, List.filter_append, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have hl0 : (loop1RecsPrefix C_B C_B.m).filter (fun r => decide (r.getD 1 0 % 3 ≠ 2)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr
      simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨j, _, hj⟩ := hr; split_ifs at hj
      · simp only [List.mem_singleton] at hj; subst hj
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp at hj
    have hc0_all : (comp0RecsPrefix N numC).filter (fun r => decide (r.getD 1 0 % 3 ≠ 2)) =
        comp0RecsPrefix N numC := by
      rw [List.filter_eq_self]; intro r hr
      simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨c, _, hc⟩ := hr; split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp at hc
    have hc1_all : (comp1RecsPrefix N embR numC).filter (fun r => decide (r.getD 1 0 % 3 ≠ 2)) =
        comp1RecsPrefix N embR numC := by
      rw [List.filter_eq_self]; intro r hr
      simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨c, _, hc⟩ := hr; split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp at hc
    rw [hl0, hc0_all, hc1_all]; simp
  have h10_f2 : ((recs10Sorted nB numC N embR C_B).filter fun r => decide (r.getD 1 0 % 3 = 2)).length ≤ C_B.m := by
    rw [(hrecs10_perm.filter _).length_eq]; unfold recs10Raw
    rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
    have hc0 : (comp0RecsPrefix N numC).filter (fun r => decide (r.getD 1 0 % 3 = 2)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr
      simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨c, _, hc⟩ := hr; split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp at hc
    have hc1 : (comp1RecsPrefix N embR numC).filter (fun r => decide (r.getD 1 0 % 3 = 2)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr
      simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨c, _, hc⟩ := hr; split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.getD_cons_succ, List.getD_cons_zero, decide_eq_true_eq]; wr_omega
      · simp at hc
    rw [hc0, hc1]; simp only [List.length_nil, Nat.zero_add]
    exact (List.length_filter_le ..).trans (length_loop1RecsPrefix_le C_B C_B.m)
  have hsumV := (sum_comp_recs_le N embR V).trans (sum_pieceVerts_le L S.graph.n numC)
  have hsumE := (sum_comp_recs_le N embR E).trans (sum_pieceEdgeIds_le S.graph L numC)
  have hcells_sum :
      (R.cells.map fun c => c.encode.length).sum =
      ((plan.cells3.map Prod.fst).map fun c => c.encode.length).sum +
      ((plan.cells2.map Prod.fst).map fun c => c.encode.length).sum +
      ((plan.cells10.map Prod.fst).map fun c => c.encode.length).sum := by
    have hmap_face : ∀ (xs : List (Cell × ℕ)) (g : Cell × ℕ → ℕ),
        ((xs.map fun p => { p.1 with face := g p }).map fun c => c.encode.length).sum =
        ((xs.map Prod.fst).map fun c => c.encode.length).sum := by
      intro xs g; induction xs with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]; rw [length_cell_encode, length_cell_encode]
    have hmap_face_z : ∀ (xs : List (Cell × ℕ)) (g : ℕ → ℕ),
        ((xs.zipIdx.map fun p =>
          ({ ports := p.1.1.ports, verts := p.1.1.verts, edges := p.1.1.edges, face := g p.2 } : Cell)).map
          fun c => c.encode.length).sum =
        ((xs.map Prod.fst).map fun c => c.encode.length).sum := by
      intro xs g
      rw [List.map_map]
      have : ∀ q, ((xs.zipIdx q).map fun p =>
          ({ ports := p.1.1.ports, verts := p.1.1.verts, edges := p.1.1.edges, face := g p.2 } : Cell).encode.length).sum =
          ((xs.map Prod.fst).map fun c => c.encode.length).sum := by
        induction xs with
        | nil => intro _; simp
        | cons p tl ih =>
          intro q; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (q + 1)]
          rw [length_cell_encode, length_cell_encode]
      exact this 0
    simp only [R, diskOutputRendition, diskOutputCells, List.map_append, List.sum_append]
    rw [hmap_face,
      hmap_face_z plan.cells2 (fun k => 4 * (P_0.m + k)),
      hmap_face_z plan.cells10 (fun k => 4 * (P_0.m + (diskParDarts P_0 nB plan).length + k) + 2)]
  have h3_enc : ((plan.cells3.map Prod.fst).map fun c => c.encode.length).sum ≤
      10 * S.graph.n + ((comp3RecsPrefix N embR numC).map fun r => (V (r.getD 3 0 / 2)).length).sum +
        ((comp3RecsPrefix N embR numC).map fun r => (E (r.getD 3 0 / 2)).length).sum := by
    have h3c : (plan.cells3.map Prod.fst).length ≤ S.graph.n := by rw [List.length_map]; exact hsb.1
    rw [sum_map_encode_le_of_sum_parts]
    have h3a := h3.1; have h3b := h3.2.1; have h3d := h3.2.2
    rw [h3_filt V] at h3b; rw [h3_filt E] at h3d
    dsimp only [plan, diskGroupPlan] at h3c ⊢; wr_omega
  have h2_enc : ((plan.cells2.map Prod.fst).map fun c => c.encode.length).sum ≤
      8 * (S.graph.n + S.graph.m) + ((comp2RecsPrefix N embR numC).map fun r => (V (r.getD 2 0 / 3)).length).sum +
        ((comp2RecsPrefix N embR numC).map fun r => (E (r.getD 2 0 / 3)).length).sum + S.graph.m := by
    have h2c : (plan.cells2.map Prod.fst).length ≤ S.graph.n + S.graph.m := by rw [List.length_map]; exact hsb.2.1
    rw [sum_map_encode_le_of_sum_parts]
    have h2a := h2.1; have h2b := h2.2.1; have h2d := h2.2.2
    rw [h2_f1 V] at h2b; rw [h2_f1 E] at h2d
    dsimp only [plan, diskGroupPlan] at h2c ⊢; wr_omega
  have h10_enc : ((plan.cells10.map Prod.fst).map fun c => c.encode.length).sum ≤
      6 * (S.graph.n + S.graph.m) +
        ((comp0RecsPrefix N numC).map fun r => (V (r.getD 1 0 / 3)).length).sum +
        ((comp1RecsPrefix N embR numC).map fun r => (V (r.getD 1 0 / 3)).length).sum +
        ((comp0RecsPrefix N numC).map fun r => (E (r.getD 1 0 / 3)).length).sum +
        ((comp1RecsPrefix N embR numC).map fun r => (E (r.getD 1 0 / 3)).length).sum + S.graph.m := by
    have h10c : (plan.cells10.map Prod.fst).length ≤ S.graph.n + S.graph.m := by rw [List.length_map]; exact hsb.2.2.1
    rw [sum_map_encode_le_of_sum_parts]
    have h10a := h10.1; have h10b := h10.2.1; have h10d := h10.2.2
    rw [h10_f01 V] at h10b; rw [h10_f01 E] at h10d
    dsimp only [plan, diskGroupPlan] at h10c ⊢; wr_omega
  rw [length_rendition_encode, hmap_len, hcells_sum]
  wr_omega

end MinorDecomp
