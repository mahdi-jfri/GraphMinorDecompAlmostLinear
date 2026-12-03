module

public import MinorDecomp.Drivers.SmallSocietyPathArrays
import WordRAM.Sep.Tactic

/-!
# Checking crookedness of a transaction

Replace each endpoint by its position in the society order. For each
path, the two directed open arcs between its ends must both meet
the endpoint list.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Write each endpoint's first position in the society vertex list, or the society vertex count on
a miss. -/
wram_def writeEndPositions (findWord : ℕ) (a, n, e, k, d) {
  for i in 0 .. k {
    v := mem[e + i]
    pos := findWord(a, n, v)
    mem[d + i] := pos
  }
  return 0
}

/-- The output list records the positions used by `ConsecutiveIn` in Section 4. -/
def writeEndPositionsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (Ω, ends, old) args => ⨆ (a : ℕ) (e : ℕ) (d : ℕ),
    ⌜args = [a, Ω.length, e, ends.length, d] ∧ old.length = ends.length ∧
      a + Ω.length < 2 ^ w ∧ e + ends.length < 2 ^ w ∧ d + old.length < 2 ^ w ∧
      1 < 2 ^ w ∧ Ω.Nodup⌝ *
    Assn.list a Ω * Assn.list e ends * Assn.list d old *
    $ (((20 * Ω.length + 120) * ends.length + 40 : ℕ) : ℤ)
  post := fun (Ω, ends, _) args r => ⨆ (a : ℕ) (e : ℕ) (d : ℕ),
    ⌜args = [a, Ω.length, e, ends.length, d] ∧ r = 0⌝ *
    Assn.list a Ω * Assn.list e ends * Assn.list d (ends.map Ω.idxOf)

private theorem findResult_eq_idxOf_of_nodup {xs : List ℕ} {v r : ℕ}
    (hnd : xs.Nodup) (hle : r ≤ xs.length) (hbefore : ∀ j < r, xs.getD j 0 ≠ v)
    (hat : r < xs.length → xs.getD r 0 = v) : r = xs.idxOf v := by
  by_cases hr : r < xs.length
  · have he := hat hr
    rw [List.getD_eq_getElem _ _ hr] at he
    rw [← he, hnd.idxOf_getElem r hr]
  · have hEq : r = xs.length := by wr_omega
    have hn : v ∉ xs := by
      intro hm
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hm
      exact hbefore j (by wr_omega) ((List.getD_eq_getElem _ _ hj).trans hjv)
    exact hEq.trans (List.idxOf_eq_length_iff.mpr hn).symm

/-- The Word-RAM position list agrees with the logical list of indices. -/
theorem writeEndPositions_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (writeEndPositions findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (writeEndPositionsSpec w) := by
  have hcall := find_meets (w := w) hFind
  sep_enter ⟨Ω, ends, old⟩ with hlen ha he hd hw hnd
  let idxs := ends.map Ω.idxOf
  have hi : idxs.length = ends.length := List.length_map _
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[a, Ω.length, e, ends.length, d, i, r.1, r.2],
      i ≤ ends.length, (20 * Ω.length + 100) * (ends.length - i) + 5,
      [Assn.list a Ω, Assn.list e ends, Assn.list d (idxs.take i ++ old.drop i)]⟩)
    with ⟨oldV, oldPos⟩
  · have hid : i < idxs.length := by wr_omega
    have hbuf : (idxs.take i ++ old.drop i).length = ends.length := by
      simp only [List.length_append, List.length_take, List.length_drop, hi, hlen,
        Nat.min_eq_left (by wr_omega : i ≤ ends.length)]
      wr_omega
    sep_step
    sep_step from (Ω, ends[i]) with hle hbefore hat
    have hpos := findResult_eq_idxOf_of_nodup hnd hle hbefore hat
    sep_run
    apply set_take_append_drop hid (by wr_omega)
    simp [idxs, hpos]
  · have hf : idxs.take ends.length ++ old.drop ends.length = idxs := by
      rw [List.take_of_length_le (by wr_omega), List.drop_of_length_le (by wr_omega), List.append_nil]
    sep_apply congrArg (Assn.list d) hf
    sep_run

/-- Check both arcs for each path using the position array. -/
wram_def checkedCrookedEnds (separated : ℕ) (a, n, k) {
  for i in 0 .. k {
    u := mem[a + (i + i)]
    v := mem[a + (i + i + 1)]
    ok := separated(a, n, u, v)
    if ok == 0 { return 0 }
  }
  return 1
}

/-- The endpoint array is written by `writeEndPositions`. The result decides
the crookedness condition of the transaction. -/
def checkedCrookedEndsSpec (w : ℕ) : Spec (List ℕ × Transaction) where
  pre := fun (Ω, T) args => ⨆ a : ℕ,
    ⌜args = [a, T.ends.length, T.paths.length] ∧ a + T.ends.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a (T.ends.map Ω.idxOf) *
    $ (((220 * T.ends.length + 200) * T.paths.length + 40 : ℕ) : ℤ)
  post := fun (Ω, T) args r => ⨆ a : ℕ,
    ⌜args = [a, T.ends.length, T.paths.length] ∧ r ≤ 1 ∧ (r = 1 ↔ T.IsCrooked Ω)⌝ *
    Assn.list a (T.ends.map Ω.idxOf)

/-- The loop accepts precisely when none of the paths has consecutive ends. -/
theorem checkedCrookedEnds_meets {w : ℕ} {p : Program} {f separated : ℕ}
    (hp : p.procs[f]? = some (checkedCrookedEnds separated))
    (hSep : Meets w p separated (checkedEndsSeparatedSpec w)) :
    Meets w p f (checkedCrookedEndsSpec w) := by
  sep_enter ⟨Ω, T⟩ with ha hw
  let idxs := T.ends.map Ω.idxOf
  have hLen := pathEnds_length T.paths
  change T.ends.length = 2 * T.paths.length at hLen
  have hidx : idxs.length = T.ends.length := List.length_map _
  sep_for (fun i (r : ℕ × ℕ × ℕ) =>
    ⟨[a, T.ends.length, T.paths.length, i, r.1, r.2.1, r.2.2],
      i ≤ T.paths.length ∧ (∀ j < i, ∀ hj : j < T.paths.length,
        ¬ ConsecutiveIn Ω T.ends T.paths[j].first T.paths[j].last),
      (220 * T.ends.length + 170) * (T.paths.length - i) + 5,
      [Assn.list a idxs]⟩) with ⟨oldU, oldV, oldOk⟩
  · have hu : idxs[i + i]'(by wr_omega) = Ω.idxOf T.paths[i].first := by
      simp only [idxs, List.getElem_map, pathEnds_get_first T.paths hhi]
    have hv : idxs[i + i + 1]'(by wr_omega) = Ω.idxOf T.paths[i].last := by
      simp only [idxs, List.getElem_map, pathEnds_get_last T.paths hhi]
    sep_step
    sep_step
    sep_step from (Ω, T.ends, T.paths[i].first, T.paths[i].last)
    have hOk : ok = 1 ↔ ¬ ConsecutiveIn Ω T.ends T.paths[i].first T.paths[i].last := by assumption
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (T.paths.length : ℤ) - i := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ 220 * T.ends.length + 170 by positivity)
        push_cast
        wr_linarith only [hm]
      exact ⟨fun he => by wr_omega, fun hall => by
        have := hOk.mpr (hall _ (List.getElem_mem hhi))
        wr_omega⟩
    · sep_run
      intro j hj hj'
      rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with hlt | rfl
      · exact hinv_1 j hlt hj'
      · exact hOk.mp (by wr_omega)
  · sep_run
    refine ⟨fun _ P hP => ?_, fun _ => rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hP
    exact hinv_1 j (by wr_omega) hj

end MinorDecomp
