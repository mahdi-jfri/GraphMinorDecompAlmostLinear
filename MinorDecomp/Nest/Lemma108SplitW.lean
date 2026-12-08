module

public import WordRAM.Std.Array
public import WordRAM.Std.ListFacts
public import WordRAM.Sep.Layouts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Two small loops of `splitEntry`

* `l108RotW` writes the words `(j + a) mod t` for `j < t`. These are the indices of the parent
  radial paths read from radial path `a` on (`SplitInput.rotBack`), the input of the copy of the
  cylinder with rotated radial paths (S3).
* `l108MoveDown` moves a list down to a lower address. The two places may overlap. The split
  writes its output above all its scratch and then moves it to the start of its free block, where
  `splitEntrySpec` expects it.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The rotated indices -/

/-- The words `(j + a) mod t` for `j < t`. -/
def l108RotWords (t a : ℕ) : List ℕ := List.ofFn fun j : Fin t => (j.1 + a) % t

theorem l108RotWords_length (t a : ℕ) : (l108RotWords t a).length = t := by simp [l108RotWords]

/-- Write `l108RotWords t a` at `dst`. -/
wram_def l108RotW (t, a, dst) {
  for j in 0 .. t {
    mem[dst + j] := (j + a) % t
  }
  return 0
}

/-- `l108RotW` writes `l108RotWords t a` in a free block of `t` words. -/
def l108RotWSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (t, a) args => ⨆ (dst : ℕ),
    ⌜args = [t, a, dst] ∧ 1 < 2 ^ w ∧ t + a < 2 ^ w ∧ dst + t < 2 ^ w⌝ * Assn.free dst t
  post := fun (t, a) args r => ⨆ (dst : ℕ),
    ⌜args = [t, a, dst] ∧ r = 0⌝ * Assn.list dst (l108RotWords t a)

/-- `l108RotW` meets `l108RotWSpec` in time `30 t + 20`. -/
theorem l108RotW_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108RotW) :
    Meets w p f ((l108RotWSpec w).withCost fun x _ => 30 * x.1 + 20) := by
  sep_enter ⟨t, a⟩ with hw hta hdst
  have hl := l108RotWords_length t a
  sep_apply (show Assn.free dst t = Assn.list dst
      ((l108RotWords t a).take 0 ++ (List.replicate t 0).drop 0) by
    simp [Assn.free])
  sep_for (fun j => ⟨[t, a, dst, j], j ≤ t, 20 * (t - j) + 5,
    [Assn.list dst ((l108RotWords t a).take j ++ (List.replicate t 0).drop j)]⟩)
  · have hll : ((l108RotWords t a).take j ++ (List.replicate t 0).drop j).length = t := by
      simp [hl]; wr_omega
    have hg : (l108RotWords t a)[j]'(by wr_omega) = (j + a) % t := by simp [l108RotWords]
    have hmod : (j + a) % t < 2 ^ w := lt_of_lt_of_le (Nat.mod_lt _ (by wr_omega)) (by wr_omega)
    sep_run
    all_goals first
      | wr_omega
      | exact set_take_append_drop (by wr_omega) (by simp only [hl, List.length_replicate, le_refl])
          hg
  · sep_run

/-! ## Moving a list down -/

/-- Move the `n` words at `src` to `dst`, for `dst ≤ src`. Each word is read before the word at
its new place is written, so the two places may overlap. -/
wram_def l108MoveDown (src, dst, n) {
  for i in 0 .. n {
    y := mem[src + i]
    mem[dst + i] := y
  }
  return 0
}

/-- The list moved by `l108MoveDown`: the first `i` words of `xs`, then the old words from `i` on.
-/
theorem l108_move_get {J xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs.take i ++ (J ++ xs).drop i)[J.length + i]'(by simp; wr_omega) = xs[i] := by
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_take, List.getElem_drop]
  rw [List.getElem_append_right (by wr_omega)]
  congr 1
  rw [Nat.min_eq_left hi.le]
  wr_omega

/-- `l108MoveDown` moves `xs` from `src` down to `dst`, over the `src - dst` words `J` before it.
The words after the moved list are left as scratch. -/
def l108MoveDownSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (J, xs) args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, xs.length] ∧ 1 < 2 ^ w ∧ src = dst + J.length ∧
      src + xs.length < 2 ^ w⌝ * Assn.list dst J * Assn.list src xs
  post := fun (J, xs) args r => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, xs.length] ∧ r = 0⌝ *
    Assn.list dst xs * Assn.block (dst + xs.length) J.length

/-- `l108MoveDown` meets `l108MoveDownSpec` in time `40 n + 20`. -/
theorem l108MoveDown_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108MoveDown) :
    Meets w p f ((l108MoveDownSpec w).withCost fun x _ => 40 * x.2.length + 20) := by
  sep_enter ⟨J, xs⟩ with hw hsrc hfit
  subst hsrc
  sep_apply (show Assn.list dst J * Assn.list (dst + J.length) xs =
      Assn.list dst (xs.take 0 ++ (J ++ xs).drop 0) by
    simp [Assn.list_append])
  sep_for (fun i (y : ℕ) => ⟨[dst + J.length, dst, xs.length, i, y], i ≤ xs.length,
    25 * (xs.length - i) + 5,
    [Assn.list dst (xs.take i ++ (J ++ xs).drop i)]⟩) with y0
  · have hll : (xs.take i ++ (J ++ xs).drop i).length = J.length + xs.length := by
      simp; wr_omega
    have hg := l108_move_get (J := J) (xs := xs) (i := i) (by wr_omega)
    sep_run
    all_goals first
      | wr_omega
      | exact set_take_append_drop (by wr_omega) (by simp) (by rw [‹y = _›, hg])
  · sep_apply (show Assn.list dst (xs.take xs.length ++ (J ++ xs).drop xs.length) =
        Assn.list dst xs * Assn.list (dst + xs.length) ((J ++ xs).drop xs.length) by
      rw [List.take_length, Assn.list_append])
    sep_apply (Assn.list_le_block (a := dst + xs.length) (n := J.length)
      (l := (J ++ xs).drop xs.length) (by simp))
    sep_run

end

end MinorDecomp
