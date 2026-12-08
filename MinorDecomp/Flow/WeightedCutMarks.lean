module

public import MinorDecomp.Flow.WeightedCutEmit
import MinorDecomp.Wram.FastArithHook

/-!
# The marks of the blow-up of a vertex-weighted graph

For the weighted minimum cut of Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`),
`disjointPaths` runs on the blow-up `wcGraph G w` with the copies of `X₁` and of `X₂` as its
terminals. The programs of this file write, for each copy `x` of a vertex `v`, the mark of `v` in
`X₁`, the mark of `v` in `X₂`, the mark `1` (all copies are allowed), and the owner `v` of `x`.

* `wcCopyRow` writes the four arrays at the copies `o, …, o + a - 1` of one vertex.
* `wcMarks` does this for all vertices.

Each array is written in order of the copies, so after the copies below `t` it is `wcPre F N t`:
the values `F x` below `t` and zeros from `t` on. The work is `O(n + ∑_v w(v))` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## Arrays written in order -/

/-- The array of length `N` that agrees with `F` below `t` and is zero from `t` on. -/
def wcPre (F : ℕ → ℕ) (N t : ℕ) : List ℕ := (List.range N).map fun x => if x < t then F x else 0

@[simp] lemma length_wcPre (F : ℕ → ℕ) (N t : ℕ) : (wcPre F N t).length = N := by simp [wcPre]

lemma wcPre_set (F : ℕ → ℕ) (N t : ℕ) :
    (wcPre F N t).set t (F t) = wcPre F N (t + 1) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, wcPre, List.getElem_map, List.getElem_range]
  by_cases h : t = i
  · subst h; simp
  · simp only [h, ↓reduceIte]
    by_cases hi : i < t
    · simp [hi, show i < t + 1 by wr_omega]
    · simp [hi, show ¬ i < t + 1 by wr_omega]

lemma wcPre_zero (F : ℕ → ℕ) (N : ℕ) : wcPre F N 0 = List.replicate N 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [wcPre]

lemma wcPre_full (F : ℕ → ℕ) (N : ℕ) : wcPre F N N = (List.range N).map F := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [wcPre, List.getElem_map, List.getElem_range]
  simp only [length_wcPre] at h1
  simp [h1]

/-! ## The copies of one vertex -/

/-- The input of `wcCopyRow`: the values `FA`, `FB` and `FO` of three of the arrays, their
length `N`, the first copy `o`, the number `a` of copies, and the values `cA`, `cB`, `v` that the
copies get. -/
structure WcRowArg where
  /-- The values of the first array. -/
  FA : ℕ → ℕ
  /-- The values of the second array. -/
  FB : ℕ → ℕ
  /-- The values of the array of owners. -/
  FO : ℕ → ℕ
  /-- The length of the arrays. -/
  N : ℕ
  /-- The first copy. -/
  o : ℕ
  /-- The number of copies. -/
  a : ℕ
  /-- The value of the copies in the first array. -/
  cA : ℕ
  /-- The value of the copies in the second array. -/
  cB : ℕ
  /-- The owner of the copies. -/
  v : ℕ

/-- Write the four arrays at the copies `o, …, o + a - 1`. -/
wram_def wcCopyRow (pA, pB, pV, pO, o, a, cA, cB, v) {
  for i in 0 .. a {
    mem[pA + o + i] := cA
    mem[pB + o + i] := cB
    mem[pV + o + i] := 1
    mem[pO + o + i] := v
  }
  return 0
}

/-- `wcCopyRow` moves the four arrays from `wcPre F N o` to `wcPre F N (o + a)`. -/
def wcCopyRowSpec (w : ℕ) : Spec WcRowArg where
  pre x args := ⨆ (pA : ℕ) (pB : ℕ) (pV : ℕ) (pO : ℕ),
    ⌜args = [pA, pB, pV, pO, x.o, x.a, x.cA, x.cB, x.v] ∧ x.o + x.a ≤ x.N ∧
      (∀ i < x.a, x.FA (x.o + i) = x.cA ∧ x.FB (x.o + i) = x.cB ∧ x.FO (x.o + i) = x.v) ∧
      1 < 2 ^ w⌝ *
    Assn.list pA (wcPre x.FA x.N x.o) * Assn.list pB (wcPre x.FB x.N x.o) *
      Assn.list pV (wcPre (fun _ => 1) x.N x.o) * Assn.list pO (wcPre x.FO x.N x.o)
  post x args r := ⨆ (pA : ℕ) (pB : ℕ) (pV : ℕ) (pO : ℕ),
    ⌜args = [pA, pB, pV, pO, x.o, x.a, x.cA, x.cB, x.v] ∧ r = 0⌝ *
    Assn.list pA (wcPre x.FA x.N (x.o + x.a)) * Assn.list pB (wcPre x.FB x.N (x.o + x.a)) *
      Assn.list pV (wcPre (fun _ => 1) x.N (x.o + x.a)) *
      Assn.list pO (wcPre x.FO x.N (x.o + x.a))

theorem wcCopyRow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wcCopyRow) :
    Meets w p f ((wcCopyRowSpec w).withCost fun x _ => 45 * x.a + 20) := by
  sep_enter ⟨FA, FB, FO, N, o, a, cA, cB, v⟩ with hfit hF hw
  sep_for fun i => ⟨[pA, pB, pV, pO, o, a, cA, cB, v, i], i ≤ a, 35 * (a - i) + 5,
    [Assn.list pA (wcPre FA N (o + i)), Assn.list pB (wcPre FB N (o + i)),
      Assn.list pV (wcPre (fun _ => 1) N (o + i)), Assn.list pO (wcPre FO N (o + i))]⟩
  · obtain ⟨hA, hB, hO⟩ := hF i hhi
    have hl : o + i < N := by wr_omega
    have hlA : o + i < (wcPre FA N (o + i)).length := by simp; wr_omega
    have hlB : o + i < (wcPre FB N (o + i)).length := by simp; wr_omega
    have hlV : o + i < (wcPre (fun _ => 1) N (o + i)).length := by simp; wr_omega
    have hlO : o + i < (wcPre FO N (o + i)).length := by simp; wr_omega
    sep_step
    rw [show cA = FA (o + i) from hA.symm, wcPre_set FA N (o + i)]
    sep_step
    rw [show cB = FB (o + i) from hB.symm, wcPre_set FB N (o + i)]
    sep_step
    rw [show (1 : ℕ) = (fun _ => 1) (o + i) from rfl, wcPre_set (fun _ => 1) N (o + i)]
    sep_step
    rw [show v = FO (o + i) from hO.symm, wcPre_set FO N (o + i),
      show o + i + 1 = o + (i + 1) by wr_omega]
  · sep_run

/-! ## All vertices -/

/-- The value at the copy `x` of an array of marks `ml` of the vertices: the mark of its owner. -/
def wcMarkF (ml wl : List ℕ) (n x : ℕ) : ℕ := ml.getD (wcOwner (wcW wl) n x) 0

/-- Write, at the copies of each vertex `v < n`, its marks in `mA` and `mB`, the mark `1`, and
the owner `v`. -/
wram_def wcMarks (row : ℕ) (pA, pB, pV, pO, op, wa, mA, mB, n) {
  for v in 0 .. n {
    x := row(pA, pB, pV, pO, mem[op + v], mem[wa + v], mem[mA + v], mem[mB + v], v)
  }
  return 0
}

/-- `wcMarks` writes the marks of the copies and their owners. -/
def wcMarksSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, wl, mlA, mlB) args => ⨆ (pA : ℕ) (pB : ℕ) (pV : ℕ) (pO : ℕ) (op : ℕ) (wa : ℕ)
      (mA : ℕ) (mB : ℕ),
    ⌜args = [pA, pB, pV, pO, op, wa, mA, mB, n] ∧ wl.length = n ∧ mlA.length = n ∧
      mlB.length = n ∧ 1 < 2 ^ w⌝ *
    Assn.list op (wcOffs wl n) * Assn.list wa wl * Assn.list mA mlA * Assn.list mB mlB *
      Assn.list pA (List.replicate (wcOff (wcW wl) n) 0) *
      Assn.list pB (List.replicate (wcOff (wcW wl) n) 0) *
      Assn.list pV (List.replicate (wcOff (wcW wl) n) 0) *
      Assn.list pO (List.replicate (wcOff (wcW wl) n) 0)
  post := fun (n, wl, mlA, mlB) args r => ⨆ (pA : ℕ) (pB : ℕ) (pV : ℕ) (pO : ℕ) (op : ℕ)
      (wa : ℕ) (mA : ℕ) (mB : ℕ),
    ⌜args = [pA, pB, pV, pO, op, wa, mA, mB, n] ∧ r = 0⌝ *
    Assn.list op (wcOffs wl n) * Assn.list wa wl * Assn.list mA mlA * Assn.list mB mlB *
      Assn.list pA ((List.range (wcOff (wcW wl) n)).map (wcMarkF mlA wl n)) *
      Assn.list pB ((List.range (wcOff (wcW wl) n)).map (wcMarkF mlB wl n)) *
      Assn.list pV ((List.range (wcOff (wcW wl) n)).map fun _ => 1) *
      Assn.list pO ((List.range (wcOff (wcW wl) n)).map (wcOwner (wcW wl) n))

theorem wcMarks_meets {w : ℕ} {p : Program} {f row : ℕ} (hp : p.procs[f]? = some (wcMarks row))
    (hrow : Meets w p row ((wcCopyRowSpec w).withCost fun x _ => 45 * x.a + 20)) :
    Meets w p f ((wcMarksSpec w).withCost fun x _ =>
      45 * wcOff (wcW x.2.1) x.1 + 70 * x.1 + 20) := by
  sep_enter ⟨n, wl, mlA, mlB⟩ with hwl hA hB hw
  wr_set W := wcW wl with hW
  wr_set N := wcOff W n with hN
  have hlo := length_wcOffs wl n
  have hz : ∀ F : ℕ → ℕ, List.replicate N 0 = wcPre F N (wcOff W 0) := fun F => by
    rw [show wcOff W 0 = 0 from rfl, wcPre_zero]
  sep_apply (show Assn.list pA (List.replicate N 0) =
    Assn.list pA (wcPre (wcMarkF mlA wl n) N (wcOff W 0)) by rw [← hz])
  sep_apply (show Assn.list pB (List.replicate N 0) =
    Assn.list pB (wcPre (wcMarkF mlB wl n) N (wcOff W 0)) by rw [← hz])
  sep_apply (show Assn.list pV (List.replicate N 0) =
    Assn.list pV (wcPre (fun _ => 1) N (wcOff W 0)) by rw [← hz])
  sep_apply (show Assn.list pO (List.replicate N 0) =
    Assn.list pO (wcPre (wcOwner W n) N (wcOff W 0)) by rw [← hz])
  sep_for fun v => ⟨[pA, pB, pV, pO, op, wa, mA, mB, n, v, 0], v ≤ n,
    45 * (N - wcOff W v) + 55 * (n - v) + 5,
    [Assn.list op (wcOffs wl n), Assn.list wa wl, Assn.list mA mlA, Assn.list mB mlB,
      Assn.list pA (wcPre (wcMarkF mlA wl n) N (wcOff W v)),
      Assn.list pB (wcPre (wcMarkF mlB wl n) N (wcOff W v)),
      Assn.list pV (wcPre (fun _ => 1) N (wcOff W v)),
      Assn.list pO (wcPre (wcOwner W n) N (wcOff W v))]⟩
  · have hv1 := wcOff_mono W (show v + 1 ≤ n by wr_omega)
    rw [wcOff_succ] at hv1
    have ho : (wcOffs wl n)[v]'(by wr_omega) = wcOff W v := getElem_wcOffs wl n _
    have hwv : wl[v]'(by wr_omega) = W v := by rw [hW, wcW, List.getD_eq_getElem _ _ (by wr_omega)]
    have hcopy : ∀ i < W v, wcOwner W n (wcOff W v + i) = v := fun i hi =>
      wcOwner_eq hhi (mem_wcCopies.mpr ⟨by wr_omega, by wr_omega⟩)
    have hF : ∀ i < W v, wcMarkF mlA wl n (wcOff W v + i) = mlA[v]'(by wr_omega) ∧
        wcMarkF mlB wl n (wcOff W v + i) = mlB[v]'(by wr_omega) ∧
        wcOwner W n (wcOff W v + i) = v := fun i hi => by
      refine ⟨?_, ?_, hcopy i hi⟩
      · rw [wcMarkF, ← hW, hcopy i hi, List.getD_eq_getElem _ _ (by wr_omega)]
      · rw [wcMarkF, ← hW, hcopy i hi, List.getD_eq_getElem _ _ (by wr_omega)]
    have hfit : wcOff W v + W v ≤ N := by wr_omega
    sep_step from (WcRowArg.mk (wcMarkF mlA wl n) (wcMarkF mlB wl n) (wcOwner W n) N
      (wcOff W v) (W v) (mlA[v]'(by wr_omega)) (mlB[v]'(by wr_omega)) v)
    all_goals first
      | (rw [← wcOff_succ])
      | (have := wcOff_succ W v; wr_omega)
  · rw [← hN]
    simp only [wcPre_full]
    sep_run

end MinorDecomp.Flow
