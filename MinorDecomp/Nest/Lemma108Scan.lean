module

public import MinorDecomp.Nest.Lemma108MarkOps
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The first hit on a specified additional path (a step of `splitEntry`, the program)

For each side, the witness step walks along a specified additional path and looks for the
first vertex `z` that is reached from the boundary cycle `D_x` of that side. A vertex is reached
from the boundary cycle of opening `o` when it lies in the region at level `x` and its side before
the fans is `o` (`Drawn.reachX_iff_words`, `Lemma108ScanM.lean`). So the test needs two words of the
vertex: its word in the mask of the region, and its side word.

`l108Scan` walks along a slice of a list of words (`l108Win`: the vertices of a path in the words
of `Q`, or of a radial path in the words of the cylinder), forward or backward, and returns `v + 1`
for the first vertex `v` whose mask word is not `0` and whose side word is `t`, or `0` when there is
none. With the mask of the region at level `2x` as both lists and `t = 1`, it also finds the first
vertex of a radial path in that region.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The list read forward (`dir = 0`) or backward. -/
def l108Dir (P : List ℕ) (dir : ℕ) : List ℕ := if dir = 0 then P else P.reverse

theorem l108Dir_length (P : List ℕ) (dir : ℕ) : (l108Dir P dir).length = P.length := by
  unfold l108Dir; split_ifs <;> simp

/-- The test of `l108Scan`: the mask word of `v` is not `0`, and its side word is `t`. -/
def l108Hit (RX SW : List ℕ) (t v : ℕ) : Prop := RX.getD v 0 ≠ 0 ∧ SW.getD v 0 = t

/-- **The answer of the scan** of the list `Pd`: `0` when no vertex passes the test, and
otherwise `v + 1` for the first vertex `v` that passes it. -/
def L108ScanAns (Pd RX SW : List ℕ) (t r : ℕ) : Prop :=
  (r = 0 ∧ ∀ i < Pd.length, ¬ l108Hit RX SW t (Pd.getD i 0)) ∨
    ∃ j < Pd.length, l108Hit RX SW t (Pd.getD j 0) ∧
      (∀ i < j, ¬ l108Hit RX SW t (Pd.getD i 0)) ∧ r = Pd.getD j 0 + 1

/-- The `L` words of `W` from word `off` on. -/
def l108Win (W : List ℕ) (off L : ℕ) : List ℕ := (W.drop off).take L

theorem l108Win_length {W : List ℕ} {off L : ℕ} (h : off + L ≤ W.length) :
    (l108Win W off L).length = L := by
  simp [l108Win]; wr_omega

theorem l108Win_getD {W : List ℕ} {off L j : ℕ} (hj : j < L) (h : off + L ≤ W.length) :
    (l108Win W off L).getD j 0 = W[off + j]'(by wr_omega) := by
  rw [List.getD_eq_getElem _ _ (by rw [l108Win_length h]; exact hj)]
  simp [l108Win]

/-- Walk along the `L` words from word `off` of the list at `pv`, forward (`dir = 0`) or
backward. Return `v + 1` for the first word `v` with `mem[rx + v] ≠ 0` and `mem[sw + v] = t`, or
`0` when there is none. -/
wram_def l108Scan (pv, off, L, dir, rx, sw, t) {
  for j in 0 .. L {
    q := j
    if 0 < dir {
      q := L - 1 - j
    }
    v := mem[pv + off + q]
    a := mem[rx + v]
    b := mem[sw + v]
    if 0 < a {
      if b == t {
        return v + 1
      }
    }
  }
  return 0
}

/-- `l108Scan` returns an answer of the scan of the slice (`L108ScanAns`) and changes nothing. -/
def l108ScanSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (W, off, L, RX, SW, dir, t) args => ⨆ (pv : ℕ) (rx : ℕ) (sw : ℕ),
    ⌜args = [pv, off, L, dir, rx, sw, t] ∧ 1 < 2 ^ w ∧ off + L ≤ W.length ∧
      pv + W.length < 2 ^ w ∧ rx + RX.length < 2 ^ w ∧ sw + SW.length < 2 ^ w ∧
      ∀ v ∈ l108Win W off L, v < RX.length ∧ v < SW.length⌝ *
    Assn.list pv W * Assn.list rx RX * Assn.list sw SW
  post := fun (W, off, L, RX, SW, dir, t) args r => ⨆ (pv : ℕ) (rx : ℕ) (sw : ℕ),
    ⌜args = [pv, off, L, dir, rx, sw, t] ∧
      L108ScanAns (l108Dir (l108Win W off L) dir) RX SW t r⌝ *
    Assn.list pv W * Assn.list rx RX * Assn.list sw SW

theorem l108Dir_getD_zero {P : List ℕ} {dir j : ℕ} (h : ¬ 0 < dir) :
    (l108Dir P dir).getD j 0 = P.getD j 0 := by
  have h0 : dir = 0 := by wr_omega
  simp only [l108Dir, h0, ↓reduceIte]

theorem l108Dir_getD_pos {P : List ℕ} {dir j : ℕ} (h : 0 < dir) (hj : j < P.length) :
    (l108Dir P dir).getD j 0 = P.getD (P.length - 1 - j) 0 := by
  have h0 : dir ≠ 0 := by wr_omega
  simp only [l108Dir, h0, ↓reduceIte]
  rw [List.getD_eq_getElem _ _ (by simpa using hj),
    List.getD_eq_getElem _ _ (by wr_omega), List.getElem_reverse]

theorem l108_scan_miss {Pd RX SW : List ℕ} {t j : ℕ}
    (hinv : ∀ i < j, ¬ l108Hit RX SW t (Pd.getD i 0)) (hj : ¬ l108Hit RX SW t (Pd.getD j 0)) :
    ∀ i < j + 1, ¬ l108Hit RX SW t (Pd.getD i 0) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact hinv i hi
  · exact hj

theorem l108_scan_hit {Pd RX SW : List ℕ} {t j r : ℕ} (hj : j < Pd.length)
    (hinv : ∀ i < j, ¬ l108Hit RX SW t (Pd.getD i 0)) (hh : l108Hit RX SW t (Pd.getD j 0))
    (hr : r = Pd.getD j 0 + 1) : L108ScanAns Pd RX SW t r :=
  Or.inr ⟨j, hj, hh, hinv, hr⟩

/-- `l108Scan` meets `l108ScanSpec` in time `60 L + 20`. -/
theorem l108Scan_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108Scan) :
    Meets w p f ((l108ScanSpec w).withCost fun x _ => 60 * x.2.2.1 + 20) := by
  sep_enter ⟨W, off, L, RX, SW, dir, t⟩ with hw hoff hpv hrx hsw hP
  have hPl := l108Win_length hoff
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pv, off, L, dir, rx, sw, t, j, st.1, st.2.1, st.2.2.1, st.2.2.2],
    j ≤ L ∧ ∀ i < j, ¬ l108Hit RX SW t ((l108Dir (l108Win W off L) dir).getD i 0),
    50 * (L - j) + 5, [Assn.list pv W, Assn.list rx RX, Assn.list sw SW]⟩)
    with ⟨q0, v0, a0, b0⟩
  · have hj1 : L - 1 - j < L := by wr_omega
    have hm0 : W[off + j]'(by wr_omega) ∈ l108Win W off L := by
      rw [← l108Win_getD hhi hoff, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem _
    have hm1 : W[off + (L - 1 - j)]'(by wr_omega) ∈ l108Win W off L := by
      rw [← l108Win_getD hj1 hoff, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem _
    have hr0 := (hP _ hm0).1
    have hs0 := (hP _ hm0).2
    have hr1 := (hP _ hm1).1
    have hs1 := (hP _ hm1).2
    sep_step
    sep_step
    · sep_step
      subst hq
      have e : (l108Dir (l108Win W off L) dir).getD j 0 = W[off + (L - 1 - j)]'(by wr_omega) := by
        rw [l108Dir_getD_pos hcond (by rw [hPl]; exact hhi), hPl, l108Win_getD hj1 hoff]
      have hx := List.getD_eq_getElem RX 0 hr1
      have hy := List.getD_eq_getElem SW 0 hs1
      sep_run
      all_goals subst hv
      all_goals first
        | exact l108_scan_hit (by rw [l108Dir_length, hPl]; exact hhi) hinv_1
            (by unfold l108Hit; rw [e, hx, hy]; wr_omega) (by rw [e])
        | exact l108_scan_miss hinv_1 (by unfold l108Hit; rw [e, hx, hy]; wr_omega)
    · have e : (l108Dir (l108Win W off L) dir).getD j 0 = W[off + j]'(by wr_omega) := by
        rw [l108Dir_getD_zero (by wr_omega), l108Win_getD hhi hoff]
      have hx := List.getD_eq_getElem RX 0 hr0
      have hy := List.getD_eq_getElem SW 0 hs0
      sep_run
      all_goals subst hv
      all_goals first
        | exact l108_scan_hit (by rw [l108Dir_length, hPl]; exact hhi) hinv_1
            (by unfold l108Hit; rw [e, hx, hy]; wr_omega) (by rw [e])
        | exact l108_scan_miss hinv_1 (by unfold l108Hit; rw [e, hx, hy]; wr_omega)
  · sep_run
    exact Or.inl ⟨rfl, by rw [l108Dir_length, hPl]; exact hinv_1⟩

end

end MinorDecomp
