module

public import MinorDecomp.Drivers.SmallSocietyOrbits
public import MinorDecomp.Statement.Society
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Distinct faces of a rendition

A face flag may have a different number from another flag of the same
face. Use the orbit test when comparing marked faces.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Test whether the face of `s` differs from every face in the flag list. -/
wram_def checkedFaceAbsent (orbit : ℕ) (a, b, F, faces, n, s) {
  for i in 0 .. n {
    t := mem[faces + i]
    same := orbit(a, b, F, s, t)
    if same == 1 { return 0 }
  }
  return 1
}

/-- All flag words supplied to the orbit routine are bounded by the flag count. -/
def checkedFaceAbsentSpec (w : ℕ) : Spec (Σ M : Map, Fin M.F × List (Fin M.F)) where
  pre := fun ⟨M, s, fs⟩ args => ⨆ (a : ℕ) (b : ℕ) (faces : ℕ),
    ⌜args = [a, b, M.F, faces, fs.length, s.val] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧
      faces + fs.length < 2 ^ w ∧ 1 < 2 ^ w ∧ Function.Involutive M.t0 ∧ Function.Involutive M.t1⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list faces (fs.map Fin.val) * $ (((95 * M.F + 170) * fs.length + 60 : ℕ) : ℤ)
  post := fun ⟨M, s, fs⟩ args r => ⨆ (a : ℕ) (b : ℕ) (faces : ℕ),
    ⌜args = [a, b, M.F, faces, fs.length, s.val] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ t ∈ fs, ¬ M.SameFace s t)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list faces (fs.map Fin.val)

/-- Each iteration tests the face relation for the next listed flag. -/
theorem checkedFaceAbsent_meets {w : ℕ} {p : Program} {f orbit : ℕ}
    (hp : p.procs[f]? = some (checkedFaceAbsent orbit))
    (hOrbit : Meets w p orbit (checkedFlagOrbitSpec w)) :
    Meets w p f (checkedFaceAbsentSpec w) := by
  sep_enter ⟨M, s, fs⟩ with ha hb hfaces hw ht0 ht1
  let as := List.ofFn fun i => (M.t0 i).val
  let bs := List.ofFn fun i => (M.t1 i).val
  let words := fs.map Fin.val
  have hlen : words.length = fs.length := List.length_map _
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, b, M.F, faces, fs.length, s.val, i, r.1, r.2],
      i ≤ fs.length ∧ (∀ j (hj : j < i) (hfs : j < fs.length), ¬ M.SameFace s fs[j]),
      (95 * M.F + 150) * (fs.length - i) + 5,
      [Assn.list a as, Assn.list b bs, Assn.list faces words]⟩) with ⟨oldT, oldSame⟩
  · have hword : words[i]'(by wr_omega) = fs[i].val := by simp [words]
    sep_step
    sep_step from ⟨M.F, M.t0, M.t1, s, fs[i]⟩
    have hSame : same = 1 ↔ M.SameFace s fs[i] := by
      exact h_1.trans ⟨Quot.eqvGen_sound, Quot.eqvGen_exact⟩
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (fs.length : ℤ) - i := by wr_omega
        have hc := mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ 95 * M.F + 150 by positivity)
        push_cast
        wr_linarith only [hc]
      exact ⟨fun h => by wr_omega, fun h => (h fs[i] (List.getElem_mem hhi) (hSame.mp hcond)).elim⟩
    · sep_run
      intro j hj hfs
      rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with hj' | rfl
      · exact hinv_1 _ hj' hfs
      · exact fun h => hcond (hSame.mpr h)
  · sep_run
    refine ⟨fun _ t ht => ?_, fun _ => rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    exact hinv_1 i hi hi

/-- Test successive marked faces against the preceding prefix. -/
wram_def checkedDistinctFaces (absent : ℕ) (a, b, F, faces, n) {
  for i in 0 .. n {
    s := mem[faces + i]
    good := absent(a, b, F, faces, i, s)
    if good == 0 { return 0 }
  }
  return 1
}

/-- The marked faces must be pairwise distinct by the face relation. -/
def checkedDistinctFacesSpec (w : ℕ) : Spec (Σ M : Map, List (Fin M.F)) where
  pre := fun ⟨M, fs⟩ args => ⨆ (a : ℕ) (b : ℕ) (faces : ℕ),
    ⌜args = [a, b, M.F, faces, fs.length] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧
      faces + fs.length < 2 ^ w ∧ 1 < 2 ^ w ∧ Function.Involutive M.t0 ∧ Function.Involutive M.t1⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list faces (fs.map Fin.val) * $ ((((95 * M.F + 170) * fs.length + 150) * fs.length + 60 : ℕ) : ℤ)
  post := fun ⟨M, fs⟩ args r => ⨆ (a : ℕ) (b : ℕ) (faces : ℕ),
    ⌜args = [a, b, M.F, faces, fs.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ fs.Pairwise fun t s => ¬ M.SameFace s t)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list faces (fs.map Fin.val)

/-- Every pair is tested once against the earlier index. -/
theorem checkedDistinctFaces_meets {w : ℕ} {p : Program} {f absent : ℕ}
    (hp : p.procs[f]? = some (checkedDistinctFaces absent))
    (hAbsent : Meets w p absent (checkedFaceAbsentSpec w)) :
    Meets w p f (checkedDistinctFacesSpec w) := by
  sep_enter ⟨M, fs⟩ with ha hb hfaces hw ht0 ht1
  let as := List.ofFn fun i => (M.t0 i).val
  let bs := List.ofFn fun i => (M.t1 i).val
  let words := fs.map Fin.val
  have hlen : words.length = fs.length := List.length_map _
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, b, M.F, faces, fs.length, i, r.1, r.2],
      i ≤ fs.length ∧ (∀ (j k : ℕ) (hj : j < fs.length) (hk : k < fs.length),
        j < k → k < i → ¬ M.SameFace fs[k] fs[j]),
      ((95 * M.F + 170) * fs.length + 125) * (fs.length - i) + 5,
      [Assn.list a as, Assn.list b bs, Assn.list faces words]⟩) with ⟨oldS, oldGood⟩
  · have hword : words[i]'(by wr_omega) = fs[i].val := by simp [words]
    have hiLen : (fs.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hhi)]
    have hSplit : Assn.list faces words =
        Assn.list faces ((fs.take i).map Fin.val) * Assn.list (faces + i) ((fs.drop i).map Fin.val) := by
      have hWords : words = (fs.take i).map Fin.val ++ (fs.drop i).map Fin.val := by
        simp only [words, ← List.map_append, List.take_append_drop]
      conv_lhs => rw [hWords, Assn.list_append, List.length_map, hiLen]
    have hBudget : (95 * (M.F : ℤ) + 170) * (i : ℤ) ≤ (95 * M.F + 170) * fs.length := by
      apply mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt hhi)
      positivity
    sep_step
    sep_apply hSplit
    sep_step from ⟨M, fs[i], fs.take i⟩
    have hBit : good ≤ 1 := by assumption
    have hGood : good = 1 ↔ ∀ t ∈ fs.take i, ¬ M.SameFace fs[i] t := by assumption
    sep_apply hSplit.symm
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (fs.length : ℤ) - i := by wr_omega
        have hc := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ (95 * M.F + 170) * fs.length + 125 by positivity)
        simp only [hiLen, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        wr_linarith only [hBudget, hc]
      refine ⟨fun h => by wr_omega, fun h => ?_⟩
      have he := hGood.mpr (fun t ht => ?_)
      · wr_omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
        have hlt : j < i := by wr_omega
        simpa only [List.getElem_take] using List.pairwise_iff_getElem.mp h _ _ (by wr_omega) hhi hlt
    · sep_run
      · simp only [hiLen, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        wr_nlinarith only [hBudget]
      intro j k hj hk hjk hki
      rcases Nat.lt_or_eq_of_le (show k ≤ i by wr_omega) with hlt | rfl
      · exact hinv_1 j k hj hk hjk hlt
      · have hj' : j < (fs.take k).length := by wr_omega
        have hm := hGood.mp (by wr_omega) _ (List.getElem_mem hj')
        simpa only [List.getElem_take] using hm
  · sep_run
    exact ⟨fun _ => List.pairwise_iff_getElem.mpr fun j k hj hk h => hinv_1 j k hj hk h hk, fun _ => rfl⟩

/-- The marked face list begins with the outside, followed by the cell faces in their listed order. -/
def Rendition.markedFaces (R : Rendition) (ho : R.outer < R.map.F)
    (hc : ∀ c ∈ R.cells, c.face < R.map.F) : List (Fin R.map.F) :=
  ⟨R.outer, ho⟩ :: List.ofFn (fun i : Fin R.cells.length =>
    ⟨R.cells[i].face, hc _ (List.getElem_mem i.isLt)⟩)

/-- Pairwise distinct marked faces encode the two face-separation clauses of Section 4. -/
theorem Rendition.markedFaces_pairwise_iff (R : Rendition) (ho : R.outer < R.map.F)
    (hc : ∀ c ∈ R.cells, c.face < R.map.F) :
    (R.markedFaces ho hc).Pairwise (fun t s => ¬ R.map.SameFace s t) ↔
      (∀ c ∈ R.cells, ∀ (h : c.face < R.map.F), ¬ R.map.SameFace ⟨c.face, h⟩ ⟨R.outer, ho⟩) ∧
      (∀ i j : Fin R.cells.length, i ≠ j → ∀ (hi : R.cells[i].face < R.map.F)
        (hj : R.cells[j].face < R.map.F),
        ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩) := by
  rw [Rendition.markedFaces, List.pairwise_cons]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    List.pairwise_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨hOuter, hPair⟩
    refine ⟨?_, ?_⟩
    · intro c hc' hi
      obtain ⟨i, hl, rfl⟩ := List.mem_iff_getElem.mp hc'
      exact hOuter ⟨i, hl⟩
    · intro i j hne hi hj hsame
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hPair i.val j.val i.isLt j.isLt hij hsame.symm
      · exact hPair j.val i.val j.isLt i.isLt hji hsame
  · rintro ⟨hOuter, hPair⟩
    refine ⟨fun i => hOuter _ (List.getElem_mem i.isLt) _, ?_⟩
    exact fun i j hi hj hij => hPair ⟨j, hj⟩ ⟨i, hi⟩ (by intro h; cases h; wr_omega) _ _

end MinorDecomp
