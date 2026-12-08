module

public import MinorDecomp.Surface.CornerSearch
public import WordRAM.Layout
public import WordRAM.Sep.Layouts
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The corner search as a program

The paste of Lemma 10.1 (M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026)) draws a boundary cycle through corners of a
face at which the terminals `ω` appear in order. This file gives the word-RAM programs that find
these corners, following the scan of `MinorDecomp/Surface/CornerSearch.lean`. A map is kept as three
tables `τ₀`, `τ₁` and the labels, each of the form `tab cap f`.

* `pcDict`: the table of keys of the terminals (`surfDictKey`).
* `pcPeriod`: the length of a face.
* `pcScan`: the scan of `surfScan` around a face, and the chain of corners when it succeeds.
* `pcCorners`: scan from `f0`, and when this fails, from `τ₀ f0`. The result names corners for
  the boundary cycle (`NodeMap.IsRimCorners`), in time `O(F + |ω|)`.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Tables -/

@[simp, sep_len] theorem surf_length_tab (n : ℕ) (f : ℕ → ℕ) : (tab n f).length = n := by
  simp [tab]

@[simp] theorem surf_getElem_tab (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (h : i < (tab n f).length) :
    (tab n f)[i] = f i := by
  simp [tab]

theorem surf_tab_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : tab n f = tab n g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [surf_getElem_tab]
  exact h i (by simpa using h1)

theorem surf_tab_set (n : ℕ) (f : ℕ → ℕ) (i v : ℕ) :
    (tab n f).set i v = tab n (Function.update f i v) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_set, surf_getElem_tab, Function.update_apply]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, Ne.symm hj]

theorem surf_replicate_eq_tab (n : ℕ) : List.replicate n 0 = tab n fun _ => 0 := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp

theorem surf_set_acc (acc : List ℕ) {r : ℕ} (hr : 0 < r) (v : ℕ) :
    (acc ++ List.replicate r 0).set acc.length v = (acc ++ [v]) ++ List.replicate (r - 1) 0 := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by wr_omega⟩
  simp [List.replicate_succ]

/-! ## The largest word of a slice -/

/-- The largest of the `n` words from `a` on, or `0` when `n = 0`. -/
wram_def pcMax (a, n) {
  mx := 0
  for i in 0 .. n {
    v := mem[a + i]
    if mx < v { mx := v }
  }
  return mx
}

/-- `pcMax` returns the largest word of the slice of `n` words from position `off` of the list
`W` in memory. -/
def pcMaxSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (W, off, n) args => ⨆ base : ℕ,
    ⌜args = [base + off, n] ∧ off + n ≤ W.length ∧ 1 < 2 ^ w⌝ * Assn.list base W
  post := fun (W, off, n) args v => ⨆ base : ℕ,
    ⌜args = [base + off, n] ∧ v = ((W.drop off).take n).foldl max 0⌝ * Assn.list base W

theorem surf_foldl_max_take_succ (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).foldl max 0 = max ((l.take i).foldl max 0) l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

theorem pcMax_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcMax) :
    Meets w p f ((pcMaxSpec w).withCost fun x _ => 22 * x.2.2 + 15) := by
  sep_enter ⟨W, off, n⟩ with hoff hw1
  sep_step
  sep_for (fun i (st : ℕ) => ⟨[base + off, n, ((W.drop off).take i).foldl max 0, i, st],
    i ≤ n, 13 * (n - i) + 2, [Assn.list base W]⟩) with v0
  · have hi : off + i < W.length := by wr_omega
    have hsl : i < (W.drop off).length := by simp; wr_omega
    have hget : (W.drop off)[i] = W[off + i] := by simp
    sep_step
    rw [surf_foldl_max_take_succ _ hsl, hget, ← hv]
    sep_run
  · sep_run


/-! ## The table of keys of the terminals -/

theorem surfDictKey_nil (c : ℕ) : surfDictKey [] c = 0 := by simp [surfDictKey]

theorem surfDictKey_take_succ {l : List ℕ} (hnd : l.Nodup) {k : ℕ} (hk : k < l.length) (c : ℕ) :
    surfDictKey (l.take (k + 1)) c =
      if c = l[k] + 1 then k + 1 else surfDictKey (l.take k) c := by
  have hnot : l[k] ∉ l.take k := by
    intro hmem
    obtain ⟨j, hj, hjk⟩ := List.mem_iff_getElem.mp hmem
    rw [List.getElem_take] at hjk
    have := (List.Nodup.getElem_inj_iff hnd).mp hjk
    simp at hj
    wr_omega
  have htk : l.take (k + 1) = l.take k ++ [l[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  have hlen : (l.take k).length = k := by simp; wr_omega
  rw [htk]
  unfold surfDictKey
  by_cases hc : c = l[k] + 1
  · subst hc
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.mem_append,
      List.mem_singleton, or_true, List.idxOf_append_of_notMem hnot, hlen, List.idxOf_cons_self,
      add_zero]
  · rw [ite_eq_right hc]
    by_cases h0 : c = 0
    · simp [h0]
    have hne : c - 1 ≠ l[k] := by wr_omega
    simp only [h0, ↓reduceIte, List.mem_append, List.mem_singleton, hne, or_false]
    by_cases hm : c - 1 ∈ l.take k
    · simp only [hm, ↓reduceIte, List.idxOf_append_of_mem hm]
    · simp [hm]

/-- Write `k + 1` at the word `v + 1` of the table at `d`, for the `k`-th of the `n` words `v`
from `a` on. -/
wram_def pcDict (a, n, d) {
  for k in 0 .. n {
    v := mem[a + k]
    mem[d + v + 1] := k + 1
  }
  return 0
}

/-- `pcDict` writes the keys `surfDictKey ω` of the slice `ω` of `n` words from position `off` of
`W` into a free table of `dsz` words. The words of `ω` are distinct and at most `dsz - 2`. -/
def pcDictSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (W, off, n, dsz) args => ⨆ (base : ℕ) (d : ℕ),
    ⌜args = [base + off, n, d] ∧ off + n ≤ W.length ∧ 1 < 2 ^ w ∧
      ((W.drop off).take n).Nodup ∧ ∀ v ∈ (W.drop off).take n, v + 2 ≤ dsz⌝ *
    Assn.list base W * Assn.free d dsz
  post := fun (W, off, n, dsz) args r => ⨆ (base : ℕ) (d : ℕ),
    ⌜args = [base + off, n, d] ∧ r = 0⌝ *
    Assn.list base W * Assn.list d (tab dsz (surfDictKey ((W.drop off).take n)))

theorem pcDict_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcDict) :
    Meets w p f ((pcDictSpec w).withCost fun x _ => 26 * x.2.2.1 + 12) := by
  sep_enter ⟨W, off, n, dsz⟩ with hoff hw1 hnd hsz
  sep_apply (show Assn.free d dsz =
      Assn.list d (tab dsz (surfDictKey (((W.drop off).take n).take 0))) by
    simp only [List.take_zero, Assn.free, surf_replicate_eq_tab]
    congr 1
    exact surf_tab_congr fun i _ => (surfDictKey_nil i).symm)
  sep_for (fun k (st : ℕ) => ⟨[base + off, n, d, k, st], k ≤ n, 16 * (n - k) + 2,
    [Assn.list base W,
      Assn.list d (tab dsz (surfDictKey (((W.drop off).take n).take k)))]⟩) with v0
  · have hi : off + k < W.length := by wr_omega
    have hsl : k < ((W.drop off).take n).length := by simp; wr_omega
    have hget : ((W.drop off).take n)[k] = W[off + k] := by simp
    have hvsz := hsz _ (List.getElem_mem hsl)
    rw [hget] at hvsz
    sep_step
    sep_step
    rw [surf_tab_set]
    refine surf_tab_congr fun c _ => ?_
    rw [surfDictKey_take_succ hnd hsl, hget, ← hv, Function.update_apply]
  · sep_run
    rw [List.take_of_length_le (by simp)]

/-! ## The length of a face -/

/-- The length of the face of `x`: the number of steps `τ₁τ₀` until the walk is back at `x`. -/
wram_def pcPeriod (t0, t1, x, n) {
  y := mem[t0 + x]
  cur := mem[t1 + y]
  for k in 1 .. n + 1 {
    if cur == x { return k }
    y := mem[t0 + cur]
    cur := mem[t1 + y]
  }
  return 0
}

/-- `pcPeriod` returns the length of the face of the flag `x` of the closed map `M`, whose tables
`τ₀` and `τ₁` are in memory with room for `cap ≥ F` flags. -/
def pcPeriodSpec (w : ℕ) : Spec ((M : Map) × ℕ × Fin M.F) where
  pre := fun ⟨M, cap, x⟩ args => ⨆ (t0 : ℕ) (t1 : ℕ),
    ⌜args = [t0, t1, x.1, M.F] ∧ M.IsClosed ∧ M.F ≤ cap ∧ 1 < 2 ^ w ∧ M.F + 1 < 2 ^ w⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N)
  post := fun ⟨M, cap, x⟩ args v => ⨆ (t0 : ℕ) (t1 : ℕ),
    ⌜args = [t0, t1, x.1, M.F] ∧ v = M.faceLength x⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N)

theorem surf_faceLength_le (M : Map) (x : Fin M.F) : M.faceLength x ≤ M.F := by
  have := Function.minimalPeriod_le_card (f := M.faceStep) (x := x)
  show Function.minimalPeriod M.faceStep x ≤ M.F
  simpa using this

theorem pcPeriod_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcPeriod) :
    Meets w p f ((pcPeriodSpec w).withCost fun x _ => 40 * x.1.F + 70) := by
  sep_enter ⟨M, cap, x⟩ with hM hcap hw1 hwF
  have hpos := hM.faceLength_pos x
  have hle := surf_faceLength_le M x
  have hx0 := (M.t0 x).2
  have g0 : (tab cap M.t0N)[x.1]'(by simp; wr_omega) = (M.t0 x).1 := by simp [Map.t0N_val]
  sep_step
  have g1 : (tab cap M.t1N)[y]'(by simp; wr_omega) = (M.faceStep^[1] x).1 := by
    simp [hy, g0, Map.t1N_val]; rfl
  sep_step
  sep_for (fun k (st : ℕ) => ⟨[t0, t1, x.1, M.F, st, (M.faceStep^[k] x).1, k],
    1 ≤ k ∧ k ≤ M.faceLength x, 25 * (M.F + 1 - k) + 2,
    [Assn.list t0 (tab cap M.t0N), Assn.list t1 (tab cap M.t1N)]⟩) with y0
  · sep_step
    · have hk : M.faceStep^[k] x = x := Fin.ext hcond
      have := (show Function.IsPeriodicPt M.faceStep k x from hk).minimalPeriod_le (by wr_omega)
      sep_run
      exact le_antisymm hinv_1 this
    · have hne : M.faceStep^[k] x ≠ x := fun h => hcond (congrArg Fin.val h)
      have hk : k ≠ M.faceLength x := fun h => hne (h ▸ M.faceStep_iterate_faceLength x)
      have hz := (M.faceStep^[k] x).2
      have hz0 := (M.t0 (M.faceStep^[k] x)).2
      have g2 : (tab cap M.t0N)[(M.faceStep^[k] x).1]'(by simp; wr_omega) =
          (M.t0 (M.faceStep^[k] x)).1 := by simp [Map.t0N_val]
      sep_step
      sep_step
      have g3 : (tab cap M.t1N)[y_1]'(by simp; wr_omega) = (M.faceStep^[k + 1] x).1 := by
        simp only [hy_1, g2, surf_getElem_tab, Map.t1N_val, Function.iterate_succ_apply']
        rfl
      sep_run
  · sep_run

/-! ## One step of the scan -/

/-- The key of the label word `c`: word `c` of the table at `dict` of `dsz` words, or `0` when
`c` is past the table. -/
wram_def pcKey (dict, dsz, c) {
  if c < dsz {
    k := mem[dict + c]
    return k
  }
  return 0
}

/-- `pcKey` returns `surfDictKey ω c` from the table of `surfDictKey ω`, whose size `dsz` is
larger than every word of `ω` plus one. -/
def pcKeySpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (ω, dsz, c) args => ⨆ dict : ℕ,
    ⌜args = [dict, dsz, c] ∧ (∀ v ∈ ω, v + 2 ≤ dsz) ∧ 1 < 2 ^ w⌝ *
    Assn.list dict (tab dsz (surfDictKey ω))
  post := fun (ω, dsz, c) args v => ⨆ dict : ℕ,
    ⌜args = [dict, dsz, c] ∧ v = surfDictKey ω c⌝ * Assn.list dict (tab dsz (surfDictKey ω))

theorem surfDictKey_eq_zero_of_le {ω : List ℕ} {dsz c : ℕ} (hsz : ∀ v ∈ ω, v + 2 ≤ dsz)
    (hc : dsz ≤ c) : surfDictKey ω c = 0 := by
  unfold surfDictKey
  have : c - 1 ∉ ω := fun h => by have := hsz _ h; wr_omega
  simp [this]

theorem surfDictKey_le (ω : List ℕ) (c : ℕ) : surfDictKey ω c ≤ ω.length := by
  unfold surfDictKey
  split_ifs with h0 h1
  · wr_omega
  · have := List.idxOf_lt_length_iff.mpr h1
    wr_omega
  · wr_omega

theorem pcKey_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcKey) :
    Meets w p f ((pcKeySpec w).withCost fun _ _ => 16) := by
  sep_enter ⟨ω, dsz, c⟩ with hsz hw1
  sep_step
  · sep_run
  · sep_run
    exact (surfDictKey_eq_zero_of_le hsz hcond).symm

/-- One step of the scan (`surfScanStep`) at position `t` with key `k ≠ 0`, on the tables
`best`, `ends` and `par`. -/
wram_def pcStep (best, ends, par, k, t) {
  if k == 1 {
    mem[best] := t + 1
    mem[ends] := t
    return 0
  }
  b := mem[best + k - 2]
  if b == 0 { return 0 }
  mem[best + k - 1] := b
  mem[ends + k - 1] := t
  e := mem[ends + k - 2]
  mem[par + t] := e
  return 0
}

/-- `pcStep` does one step of the scan at position `t` with key `k`, for `1 ≤ k ≤ m`, on the
first `m` words of `best` and `ends` and the first `P > t` words of `par`. -/
def pcStepSpec (w : ℕ) : Spec (SurfScan × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (S, m, P, k, t) args => ⨆ (best : ℕ) (ends : ℕ) (par : ℕ),
    ⌜args = [best, ends, par, k, t] ∧ 1 ≤ k ∧ k ≤ m ∧ t < P ∧ t + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧
      best + m < 2 ^ w ∧ ends + m < 2 ^ w ∧ par + P < 2 ^ w⌝ *
    Assn.list best (tab m S.best) * Assn.list ends (tab m S.ends) * Assn.list par (tab P S.par)
  post := fun (S, m, P, k, t) args v => ⨆ (best : ℕ) (ends : ℕ) (par : ℕ),
    ⌜args = [best, ends, par, k, t] ∧ v = 0⌝ *
    Assn.list best (tab m (surfScanStep (fun _ => k) S t).best) *
    Assn.list ends (tab m (surfScanStep (fun _ => k) S t).ends) *
    Assn.list par (tab P (surfScanStep (fun _ => k) S t).par)

theorem pcStep_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcStep) :
    Meets w p f ((pcStepSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨S, m, P, k, t⟩ with hk1 hkm htP htw hw2 hbw hew hpw
  sep_step
  · have hst : surfScanStep (fun _ => k) S t =
        ⟨Function.update S.best 0 (t + 1), Function.update S.ends 0 t, S.par⟩ := by
      subst hcond
      simp [surfScanStep]
    sep_run
    all_goals simp only [hst, surf_tab_set]
  · have hk2 : 2 ≤ k := by wr_omega
    sep_step
    sep_step
    sep_step
    · have hst : surfScanStep (fun _ => k) S t = S := by
        simp only [surfScanStep]
        rw [ite_eq_right (show ¬ k = 0 by wr_omega), ite_eq_right hcond,
          ite_eq_left (by simpa [hb] using hcond_1)]
      sep_run
    · have hb' : S.best (k - 2) ≠ 0 := by simpa [hb] using hcond_1
      have hst : surfScanStep (fun _ => k) S t =
          ⟨Function.update S.best (k - 1) (S.best (k - 2)), Function.update S.ends (k - 1) t,
            Function.update S.par t (S.ends (k - 2))⟩ := by
        simp only [surfScanStep]
        rw [ite_eq_right (show ¬ k = 0 by wr_omega), ite_eq_right hcond, ite_eq_right hb']
      sep_run
      all_goals simp only [hst, surf_tab_set, hb, he, surf_getElem_tab,
        Function.update_of_ne (show k - 2 ≠ k - 1 by wr_omega)]

/-! ## The chain of a run -/

theorem surfChain_getElem (par : ℕ → ℕ) (e k j : ℕ) (hj : j ≤ k) :
    (surfChain par e k)[j]'(by rw [surfChain_length]; wr_omega) = par^[k - j] e := by
  induction k generalizing e j with
  | zero =>
    obtain rfl : j = 0 := by wr_omega
    rfl
  | succ k ih =>
    simp only [surfChain]
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · rw [List.getElem_append_left (by rw [surfChain_length]; wr_omega), ih (par e) j (by wr_omega),
        show k + 1 - j = (k - j) + 1 by wr_omega, Function.iterate_succ_apply]
    · obtain rfl : j = k + 1 := by wr_omega
      rw [List.getElem_append_right (by rw [surfChain_length])]
      simp [surfChain_length]

theorem iterate_mem_surfChain (par : ℕ → ℕ) (e k i : ℕ) (hi : i ≤ k) :
    par^[i] e ∈ surfChain par e k := by
  have := surfChain_getElem par e k (k - i) (by wr_omega)
  rw [show k - (k - i) = i by wr_omega] at this
  rw [← this]
  exact List.getElem_mem _

/-- Read the run back from its last position `ends[m - 1]` through `par`, and write the word of
`fl` at each of its `m` positions into `cs`, from the last one to the first one. -/
wram_def pcChain (ends, par, fl, m, cs) {
  e := mem[ends + m - 1]
  for i in 0 .. m {
    v := mem[fl + e]
    mem[cs + m - 1 - i] := v
    e := mem[par + e]
  }
  return 0
}

/-- `pcChain` writes the words of `fl` at the positions of the chain of `m` positions that ends at
`ends[m - 1]` (`surfChain`). -/
def pcChainSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (endsL, parL, flL, m) args => ⨆ (ends : ℕ) (par : ℕ) (fl : ℕ) (cs : ℕ),
    ⌜args = [ends, par, fl, m, cs] ∧ 1 ≤ m ∧ m ≤ endsL.length ∧ flL.length = parL.length ∧
      (∀ q ∈ surfChain (parL.getD · 0) (endsL.getD (m - 1) 0) (m - 1), q < parL.length) ∧
      1 < 2 ^ w ∧ ends + m < 2 ^ w ∧ cs + m < 2 ^ w⌝ *
    Assn.list ends endsL * Assn.list par parL * Assn.list fl flL * Assn.free cs m
  post := fun (endsL, parL, flL, m) args v => ⨆ (ends : ℕ) (par : ℕ) (fl : ℕ) (cs : ℕ),
    ⌜args = [ends, par, fl, m, cs] ∧ v = 0⌝ *
    Assn.list ends endsL * Assn.list par parL * Assn.list fl flL *
    Assn.list cs ((surfChain (parL.getD · 0) (endsL.getD (m - 1) 0) (m - 1)).map (flL.getD · 0))

theorem pcChain_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcChain) :
    Meets w p f ((pcChainSpec w).withCost fun x _ => 32 * x.2.2.2 + 20) := by
  sep_enter ⟨endsL, parL, flL, m⟩ with hm hme hfl hch hw1 hew hcw
  wr_set e₀ := endsL.getD (m - 1) 0 with he₀
  wr_set pr : ℕ → ℕ := (parL.getD · 0) with hpr
  have hget : endsL[m - 1] = e₀ := by rw [he₀, List.getD_eq_getElem _ _ (by wr_omega)]
  sep_step
  sep_apply (show Assn.free cs m = Assn.list cs (tab m fun j =>
      if m ≤ j + 0 then flL.getD (pr^[m - 1 - j] e₀) 0 else 0) by
    rw [Assn.free, surf_replicate_eq_tab]
    congr 1
    exact surf_tab_congr fun j hj => by rw [ite_eq_right (by wr_omega)])
  sep_for (fun i (st : ℕ) => ⟨[ends, par, fl, m, cs, pr^[i] e₀, i, st], i ≤ m,
    22 * (m - i) + 2,
    [Assn.list ends endsL, Assn.list par parL, Assn.list fl flL,
      Assn.list cs (tab m fun j => if m ≤ j + i then flL.getD (pr^[m - 1 - j] e₀) 0 else 0)]⟩)
    with v0
  · have hq := hch _ (iterate_mem_surfChain pr e₀ (m - 1) i (by wr_omega))
    have g1 : flL[pr^[i] e₀]'(by wr_omega) = flL.getD (pr^[i] e₀) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have g2 : parL[pr^[i] e₀]'hq = pr^[i + 1] e₀ := by
      rw [Function.iterate_succ_apply']
      exact (List.getD_eq_getElem _ _ _).symm
    sep_step
    sep_step
    sep_step
    · rw [surf_tab_set]
      refine surf_tab_congr fun j hj => ?_
      rw [Function.update_apply]
      by_cases h1 : j = m - 1 - i
      · rw [ite_eq_left h1, ite_eq_left (by wr_omega), hv, g1, h1,
          show m - 1 - (m - 1 - i) = i by wr_omega]
      · rw [ite_eq_right h1]
        by_cases h2 : m ≤ j + i
        · rw [ite_eq_left h2, ite_eq_left (by wr_omega)]
        · rw [ite_eq_right h2, ite_eq_right (by wr_omega)]
  · sep_run
    apply List.ext_getElem (by simp [surfChain_length]; wr_omega)
    intro j h1 h2
    simp only [surf_getElem_tab, List.getElem_map]
    have hj : j < m := by simpa using h1
    rw [ite_eq_left (by wr_omega), surfChain_getElem pr e₀ (m - 1) j (by wr_omega)]

/-! ## The scan around a face -/

theorem surf_tab_getD (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (tab n f).getD i 0 = if i < n then f i else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), surf_getElem_tab]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

theorem surf_four_le_block {a b c d : ℕ} {l₁ l₂ l₃ l₄ : List ℕ} (hb : b = a + l₁.length)
    (hc : c = b + l₂.length) (hd : d = c + l₃.length) :
    Assn.list a l₁ * Assn.list b l₂ * Assn.list c l₃ * Assn.list d l₄ ≤
      Assn.block a (l₁.length + l₂.length + l₃.length + l₄.length) := by
  subst hb hc hd
  have e1 : Assn.list a l₁ * Assn.list (a + l₁.length) l₂ = Assn.list a (l₁ ++ l₂) :=
    (Assn.list_append a l₁ l₂).symm
  have e2 : Assn.list a (l₁ ++ l₂) * Assn.list (a + l₁.length + l₂.length) l₃ =
      Assn.list a (l₁ ++ l₂ ++ l₃) := by
    rw [Assn.list_append a (l₁ ++ l₂) l₃, List.length_append, Nat.add_assoc]
  have e3 : Assn.list a (l₁ ++ l₂ ++ l₃) * Assn.list (a + l₁.length + l₂.length + l₃.length) l₄ =
      Assn.list a (l₁ ++ l₂ ++ l₃ ++ l₄) := by
    rw [Assn.list_append a (l₁ ++ l₂ ++ l₃) l₄, List.length_append, List.length_append,
      Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  rw [e1, e2, e3]
  exact Assn.list_le_block (by simp; wr_omega)

/-- The corners that the scan names when it finds the terminals at position `t`
(`isRimCorners_of_surfFound`). -/
noncomputable def surfFoundCorners (M : NodeMap) (x : Fin M.F) (ω : List ℕ) (t : ℕ) : List ℕ :=
  (surfChain (surfScan (surfKey M x ω) (t + 1)).par
    ((surfScan (surfKey M x ω) (t + 1)).ends (ω.length - 1)) (ω.length - 1)).map
      fun p => (M.faceStep^[p] x).1

/-- The scan of the face of `x` finds the terminals `ω` first at a position `t` below two turns of
the face, and `csL` are the corners that it names there (`surfFoundCorners`). -/
def NodeMap.IsFirstScanCorners (M : NodeMap) (x : Fin M.F) (ω : List ℕ) (csL : List ℕ) : Prop :=
  ∃ t < 2 * M.faceLength x, SurfFound (surfKey M x ω) ω.length (M.faceLength x) t ∧
    (∀ t' < t, ¬ SurfFound (surfKey M x ω) ω.length (M.faceLength x) t') ∧
    csL = surfFoundCorners M x ω t

/-- `csL` are the corners that `pcCorners` names: those of the first match of the scan from `f₀`,
or, when that scan finds nothing in two turns, those of the first match of the scan from
`τ₀ f₀`. -/
def NodeMap.IsFirstRimCorners (M : NodeMap) (f₀ : Fin M.F) (ω : List ℕ) (csL : List ℕ) : Prop :=
  M.IsFirstScanCorners f₀ ω csL ∨
    ((∀ t < 2 * M.faceLength f₀, ¬ SurfFound (surfKey M f₀ ω) ω.length (M.faceLength f₀) t) ∧
      M.IsFirstScanCorners (M.t0 f₀) ω csL)

/-- When the scan has a run of all `m` keys after position `t`, its chain lies before `t + 1`, and
it reads the same from the tables of `best`, `ends` and `par`. -/
theorem surfScan_chain_tab {κ : ℕ → ℕ} {m t P : ℕ} (hm : 0 < m) (hP : t + 1 ≤ P)
    (hb : (surfScan κ (t + 1)).best (m - 1) ≠ 0) :
    surfChain ((tab P (surfScan κ (t + 1)).par).getD · 0)
        ((tab m (surfScan κ (t + 1)).ends).getD (m - 1) 0) (m - 1) =
      surfChain (surfScan κ (t + 1)).par ((surfScan κ (t + 1)).ends (m - 1)) (m - 1) ∧
    ∀ q ∈ surfChain (surfScan κ (t + 1)).par ((surfScan κ (t + 1)).ends (m - 1)) (m - 1),
      q < t + 1 := by
  obtain ⟨h1, -, h3, -⟩ := (surfScanInv_all κ (t + 1) (m - 1)).2 hb
  have hlast := surfChain_getElem_last (surfScan κ (t + 1)).par
    ((surfScan κ (t + 1)).ends (m - 1)) (m - 1)
  have hall : ∀ q ∈ surfChain (surfScan κ (t + 1)).par ((surfScan κ (t + 1)).ends (m - 1))
      (m - 1), q < t + 1 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [surfChain_length] at hi
    rcases Nat.lt_or_ge i (m - 1) with h | h
    · have := List.pairwise_iff_getElem.mp h1.1 i (m - 1) (by rw [surfChain_length]; wr_omega)
        (by rw [surfChain_length]; wr_omega) h
      rw [hlast] at this
      wr_omega
    · obtain rfl : i = m - 1 := by wr_omega
      rw [hlast]; exact h3
  refine ⟨?_, hall⟩
  rw [surf_tab_getD, ite_eq_left (by wr_omega)]
  exact surfChain_congr (t := P) (fun q hq => by rw [surf_tab_getD, ite_eq_left hq]) _ _
    (by wr_omega) h1.1

/-- Scan the keys around the face of `x` for two turns (`surfScan`), and stop at the first
position where the terminals are found (`SurfFound`); then write the corners into `cs` with
`pcChain` and return that position plus one. Return `0` when the terminals are not found. -/
wram_def pcScan (key step chain : ℕ) (t0, t1, lb, x, dict, dsz, m, len, work, cs) {
  best := work
  ends := work + m
  par := work + m + m
  fl := work + m + m + len + len
  cur := x
  for t in 0 .. len + len {
    mem[fl + t] := cur
    c := mem[lb + cur]
    k := key(dict, dsz, c)
    if k == 0 { skip } else {
      r := step(best, ends, par, k, t)
      if k == m {
        b := mem[best + m - 1]
        if b == 0 { skip } else {
          if t + 1 < b + len {
            r := chain(ends, par, fl, m, cs)
            return t + 1
          }
        }
      }
    }
    y := mem[t0 + cur]
    cur := mem[t1 + y]
  }
  return 0
}

/-- `pcScan` scans the face of the flag `x` of the closed map `M` for the terminals `ω`, with the
table of keys of `ω` at `dict` (`pcDict`). It returns `0` when the terminals are not found in two
turns, and otherwise one more than the first position `t` where they are found, with the corners
`surfFoundCorners M x ω t` at `cs`. -/
def pcScanSpec (w : ℕ) : Spec ((M : NodeMap) × ℕ × Fin M.F × List ℕ × ℕ) where
  pre := fun ⟨M, cap, x, ω, dsz⟩ args => ⨆ (t0 : ℕ) (t1 : ℕ) (lb : ℕ) (dict : ℕ) (work : ℕ)
      (cs : ℕ),
    ⌜args = [t0, t1, lb, x.1, dict, dsz, ω.length, M.faceLength x, work, cs] ∧
      M.IsClosed ∧ M.F ≤ cap ∧ 0 < ω.length ∧ (∀ v ∈ ω, v + 2 ≤ dsz) ∧
      work + 2 * ω.length + 4 * M.faceLength x < 2 ^ w ∧ cs + ω.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) * Assn.list lb (tab cap M.labN) *
    Assn.list dict (tab dsz (surfDictKey ω)) *
    Assn.free work (2 * ω.length + 4 * M.faceLength x) * Assn.free cs ω.length
  post := fun ⟨M, cap, x, ω, dsz⟩ args v => ⨆ (t0 : ℕ) (t1 : ℕ) (lb : ℕ) (dict : ℕ) (work : ℕ)
      (cs : ℕ) (csL : List ℕ),
    ⌜args = [t0, t1, lb, x.1, dict, dsz, ω.length, M.faceLength x, work, cs] ∧
      csL.length = ω.length ∧
      (v = 0 → (∀ t < 2 * M.faceLength x,
        ¬ SurfFound (surfKey M x ω) ω.length (M.faceLength x) t) ∧
        csL = List.replicate ω.length 0) ∧
      (v ≠ 0 → SurfFound (surfKey M x ω) ω.length (M.faceLength x) (v - 1) ∧
        csL = surfFoundCorners M x ω (v - 1)) ∧
      (v ≠ 0 → v ≤ 2 * M.faceLength x ∧
        ∀ t < v - 1, ¬ SurfFound (surfKey M x ω) ω.length (M.faceLength x) t)⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) * Assn.list lb (tab cap M.labN) *
    Assn.list dict (tab dsz (surfDictKey ω)) *
    Assn.block work (2 * ω.length + 4 * M.faceLength x) * Assn.list cs csL

/-- The cost of `pcScan` for `m` terminals on a face of length `L`. -/
def pcScanCost (m L : ℕ) : ℕ := 340 * L + 40 * m + 120

theorem surfScan_best_le {κ : ℕ → ℕ} {m t : ℕ} (hm : 0 < m)
    (hb : (surfScan κ (t + 1)).best (m - 1) ≠ 0) : (surfScan κ (t + 1)).best (m - 1) ≤ t + 1 := by
  obtain ⟨-, h2, -, -⟩ := (surfScanInv_all κ (t + 1) (m - 1)).2 hb
  have h0 := (surfScan_chain_tab (P := t + 1) hm le_rfl hb).2 _
    (List.getElem_mem (by rw [surfChain_length]; wr_omega : 0 < (surfChain (surfScan κ (t + 1)).par
      ((surfScan κ (t + 1)).ends (m - 1)) (m - 1)).length))
  rw [h2] at h0
  wr_omega

/-- The chain that `pcChain` reads from the tables of the scan is the run of the scan. -/
theorem pcScan_chain_pre {κ : ℕ → ℕ} {m t L : ℕ} (hm : 0 < m) (ht : t < L + L)
    (hb : (surfScan κ (t + 1)).best (m - 1) ≠ 0) :
    ∀ q ∈ surfChain ((tab (L + L) (surfScan κ (t + 1)).par).getD · 0)
        ((tab m (surfScan κ (t + 1)).ends).getD (m - 1) 0) (m - 1),
      q < (tab (L + L) (surfScan κ (t + 1)).par).length := by
  have hc := surfScan_chain_tab (P := L + L) hm (by wr_omega) hb
  rw [hc.1, surf_length_tab]
  intro q hq
  have := hc.2 q hq
  wr_omega

/-- The words that `pcChain` writes are the corners `surfFoundCorners`. -/
theorem pcScan_corners_eq {M : NodeMap} {x : Fin M.F} {ω : List ℕ} {t L : ℕ}
    (hm : 0 < ω.length) (ht : t < L + L)
    (hb : (surfScan (surfKey M x ω) (t + 1)).best (ω.length - 1) ≠ 0) :
    (surfChain ((tab (L + L) (surfScan (surfKey M x ω) (t + 1)).par).getD · 0)
      ((tab ω.length (surfScan (surfKey M x ω) (t + 1)).ends).getD (ω.length - 1) 0)
        (ω.length - 1)).map
      ((tab (L + L) fun i => if i < t + 1 then (M.faceStep^[i] x).1 else 0).getD · 0) =
    surfFoundCorners M x ω t := by
  have hc := surfScan_chain_tab (P := L + L) hm (by wr_omega) hb
  rw [hc.1, surfFoundCorners]
  refine List.map_congr_left fun q hq => ?_
  have := hc.2 q hq
  rw [surf_tab_getD, ite_eq_left (by wr_omega), ite_eq_left this]

theorem pcScan_block {work m L c d : ℕ} (hc : c = work + m + m)
    (hd : d = work + m + m + (L + L)) {l₁ l₂ l₃ l₄ : List ℕ} (h1 : l₁.length = m)
    (h2 : l₂.length = m) (h3 : l₃.length = L + L) (h4 : l₄.length = L + L) :
    Assn.list work l₁ * Assn.list (work + m) l₂ * Assn.list c l₃ * Assn.list d l₄ ≤
      Assn.block work (2 * m + 4 * L) := by
  have := surf_four_le_block (a := work) (b := work + m) (c := c) (d := d) (l₁ := l₁) (l₂ := l₂)
    (l₃ := l₃) (l₄ := l₄) (by wr_omega) (by wr_omega) (by wr_omega)
  rwa [h1, h2, h3, h4, show m + m + (L + L) + (L + L) = 2 * m + 4 * L by wr_omega] at this

set_option maxHeartbeats 2000000 in
theorem pcScan_meets {w : ℕ} {p : Program} {f key step chain : ℕ}
    (hp : p.procs[f]? = some (pcScan key step chain))
    (hkey : Meets w p key ((pcKeySpec w).withCost fun _ _ => 16))
    (hstep : Meets w p step ((pcStepSpec w).withCost fun _ _ => 60))
    (hchain : Meets w p chain ((pcChainSpec w).withCost fun x _ => 32 * x.2.2.2 + 20)) :
    Meets w p f ((pcScanSpec w).withCost fun x _ =>
      pcScanCost x.2.2.2.1.length (x.1.toMap.faceLength x.2.2.1)) := by
  sep_enter ⟨M, cap, x, ω, dsz⟩ with hM hcap hm hsz hww hcw hw4
  wr_set κ := surfKey M x ω with hκ
  wr_set L := M.faceLength x with hL
  wr_set m := ω.length with hmdef
  have hLpos : 0 < L := hM.faceLength_pos x
  have hLF : L ≤ M.F := surf_faceLength_le M.toMap x
  sep_apply (show Assn.free work (2 * m + 4 * L) =
      Assn.list work (tab m (surfScan κ 0).best) *
      Assn.list (work + m) (tab m (surfScan κ 0).ends) *
      Assn.list (work + m + m) (tab (L + L) (surfScan κ 0).par) *
      Assn.list (work + m + m + (L + L))
        (tab (L + L) fun i => if i < 0 then (M.faceStep^[i] x).1 else 0) by
    rw [show 2 * m + 4 * L = m + (m + ((L + L) + (L + L))) by wr_omega, Assn.free_add',
      Assn.free_add', Assn.free_add']
    simp only [Assn.free, surf_replicate_eq_tab, Nat.not_lt_zero, ↓reduceIte, mul_assoc]
    rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ) => ⟨[t0, t1, lb, x.1, dict, dsz, m, L, work, cs, work,
      work + m, par, fl, (M.faceStep^[t] x).1, t, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
    t ≤ L + L ∧ ∀ t' < t, ¬ SurfFound κ m L t', 150 * (L + L - t) + 32 * m + 60,
    [Assn.list t0 (tab cap M.t0N), Assn.list t1 (tab cap M.t1N), Assn.list lb (tab cap M.labN),
      Assn.list dict (tab dsz (surfDictKey ω)), Assn.list work (tab m (surfScan κ t).best),
      Assn.list (work + m) (tab m (surfScan κ t).ends),
      Assn.list (work + m + m) (tab (L + L) (surfScan κ t).par),
      Assn.list (work + m + m + (L + L))
        (tab (L + L) fun i => if i < t then (M.faceStep^[i] x).1 else 0),
      Assn.free cs m]⟩) with ⟨c0, k0, r0, b0, y0⟩
  · wr_set z := M.faceStep^[t] x with hz
    have hzF := z.2
    have hzt0 := (M.t0 z).2
    have gt0 : (tab cap M.t0N)[z.1]'(by simp; wr_omega) = (M.t0 z).1 := by simp [Map.t0N_val]
    have gt1 : (tab cap M.t1N)[(M.t0 z).1]'(by simp; wr_omega) = (M.faceStep^[t + 1] x).1 := by
      simp only [surf_getElem_tab, Map.t1N_val, Function.iterate_succ_apply', hz]; rfl
    have glb : (tab cap M.labN)[z.1]'(by simp; wr_omega) = labCode (M.lab z) := by
      simp [NodeMap.labN_val]
    have hfl' : (tab (L + L) fun i => if i < t then (M.faceStep^[i] x).1 else 0).set t z.1 =
        tab (L + L) fun i => if i < t + 1 then (M.faceStep^[i] x).1 else 0 := by
      rw [surf_tab_set]
      refine surf_tab_congr fun i _ => ?_
      rw [Function.update_apply]
      by_cases h1 : i = t
      · subst h1; simp [hz]
      · rw [ite_eq_right h1]
        by_cases h2 : i < t
        · rw [ite_eq_left h2, ite_eq_left (by wr_omega)]
        · rw [ite_eq_right h2, ite_eq_right (by wr_omega)]
    have hkey : surfDictKey ω (labCode (M.lab z)) = κ t := rfl
    have hS1 : surfScanStep (fun _ => κ t) (surfScan κ t) t = surfScan κ (t + 1) := rfl
    have hS0 : κ t = 0 → surfScan κ (t + 1) = surfScan κ t := fun h => by
      show surfScanStep κ (surfScan κ t) t = surfScan κ t
      unfold surfScanStep
      rw [ite_eq_left h]
    have hkm : κ t ≤ m := surfDictKey_le ω _
    have hbval : (tab m (surfScanStep (fun _ => κ t) (surfScan κ t) t).best)[m - 1]'(by simp; wr_omega)
        = (surfScan κ (t + 1)).best (m - 1) := by simp only [surf_getElem_tab]; rfl
    sep_step
    sep_step
    sep_step
    have hk' : surfDictKey ω c = κ t := by rw [hc, glb]; rfl
    rw [hk']
    have hfl2 : fl + t - (work + m + m + (L + L)) = t := by wr_omega
    sep_step
    · sep_run
      · rw [hS0 hcond]
      · rw [hS0 hcond]
      · rw [hS0 hcond]
      · rw [hfl2]; exact hfl'
      · simp only [hy, gt0, gt1]
      · intro t' ht'
        rcases Nat.lt_or_ge t' t with h | h
        · exact hinv_1 t' h
        · obtain rfl : t' = t := by wr_omega
          intro hf
          have := hf.1
          wr_omega
    · sep_run
      all_goals try first
        | (rw [hfl2]; exact hfl')
        | (simp only [hy, gt0, gt1])
        | (intro t' ht'
           rcases Nat.lt_or_ge t' t with h | h
           · exact hinv_1 t' h
           · obtain rfl : t' = t := by wr_omega
             rintro ⟨h1, h2, h3⟩
             try simp only [hb, hbval] at *
             wr_omega)
      · have hbne : (surfScan κ (t + 1)).best (m - 1) ≠ 0 := by rw [← hbval, ← hb]; exact hcond_2
        have := surfScan_best_le hm hbne
        rw [hb, hbval]
        wr_omega
      · have hbne : (surfScan κ (t + 1)).best (m - 1) ≠ 0 := by rw [← hbval, ← hb]; exact hcond_2
        exact pcScan_chain_pre hm hhi hbne
      · sep_apply (pcScan_block (work := work) (m := m) (L := L) hpar (by rw [hfl]; wr_omega)
          (l₁ := tab m (surfScanStep (fun _ => κ t) (surfScan κ t) t).best)
          (l₂ := tab m (surfScanStep (fun _ => κ t) (surfScan κ t) t).ends)
          (l₃ := tab (L + L) (surfScanStep (fun _ => κ t) (surfScan κ t) t).par)
          (l₄ := (tab (L + L) fun i => if i < t then (M.faceStep^[i] x).1 else 0).set
            (fl + t - (work + m + m + (L + L))) z.1) (by simp) (by simp) (by simp) (by simp))
        sep_entail
      all_goals first
        | (simp [surfChain_length]
           wr_omega)
        | (intro _
           rw [Nat.add_sub_cancel]
           exact ⟨by wr_omega, hinv_1⟩)
        | (intro _
           have hbne : (surfScan κ (t + 1)).best (m - 1) ≠ 0 := by
             rw [← hbval, ← hb]; exact hcond_2
           rw [Nat.add_sub_cancel]
           refine ⟨⟨hcond_1, hbne, by rw [hb, hbval] at hcond_3; exact hcond_3⟩, ?_⟩
           simp only [hfl2, hfl']
           exact pcScan_corners_eq hm hhi hbne)
  · sep_apply (surf_four_le_block (a := work) (b := work + m) (c := work + m + m)
      (d := work + m + m + (L + L)) (l₁ := tab m (surfScan κ (L + L)).best)
      (l₂ := tab m (surfScan κ (L + L)).ends) (l₃ := tab (L + L) (surfScan κ (L + L)).par)
      (l₄ := tab (L + L) fun i => if i < L + L then (M.faceStep^[i] x).1 else 0)
      (by simp) (by simp) (by simp))
    sep_apply (show Assn.free cs m = Assn.list cs (List.replicate m 0) from rfl)
    sep_run
    · simp only [surf_length_tab]
      rw [show m + m + (L + L) + (L + L) = 2 * ω.length + 4 * M.faceLength x by wr_omega]
      sep_entail
    · exact fun _ => ⟨fun t' ht' => hinv_1 t' (by wr_omega), rfl⟩
  · simp only [pcScanCost]
    wr_omega

/-! ## The corners of the terminals around a face -/

/-- Find the corners of the face of `f0` at which the terminals appear: scan from `f0`, and when the
terminals are not found, scan again from `τ₀ f0`, the other direction around the face. -/
wram_def pcCorners (period scan : ℕ) (t0, t1, lb, f0, n, dict, dsz, m, work, cs) {
  len := period(t0, t1, f0, n)
  r := scan(t0, t1, lb, f0, dict, dsz, m, len, work, cs)
  if r == 0 {
    x := mem[t0 + f0]
    len2 := period(t0, t1, x, n)
    r := scan(t0, t1, lb, x, dict, dsz, m, len2, work + m + m + len + len + len + len, cs)
  }
  return 0
}

/-- `pcCorners` writes at `cs` corners of the face of `f0` at which the terminals `ω` appear in
order (`NodeMap.IsRimCorners`), when they appear around that face. They are the corners of the first
match of the scan (`NodeMap.IsFirstRimCorners`). -/
def pcCornersSpec (w : ℕ) : Spec ((M : NodeMap) × ℕ × Fin M.F × List ℕ × ℕ) where
  pre := fun ⟨M, cap, f0, ω, dsz⟩ args => ⨆ (t0 : ℕ) (t1 : ℕ) (lb : ℕ) (dict : ℕ) (work : ℕ)
      (cs : ℕ),
    ⌜args = [t0, t1, lb, f0.1, M.F, dict, dsz, ω.length, work, cs] ∧
      M.IsClosed ∧ M.F ≤ cap ∧ 0 < ω.length ∧ ω.Nodup ∧ (∀ v ∈ ω, v + 2 ≤ dsz) ∧
      M.AppearsAround f0 ω ∧
      work + 4 * ω.length + 8 * M.F < 2 ^ w ∧ cs + ω.length < 2 ^ w ∧ 4 < 2 ^ w ∧
      M.F + 1 < 2 ^ w⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) * Assn.list lb (tab cap M.labN) *
    Assn.list dict (tab dsz (surfDictKey ω)) * Assn.free work (4 * ω.length + 8 * M.F) *
    Assn.free cs ω.length
  post := fun ⟨M, cap, f0, ω, dsz⟩ args v => ⨆ (t0 : ℕ) (t1 : ℕ) (lb : ℕ) (dict : ℕ) (work : ℕ)
      (cs : ℕ) (csL : List ℕ),
    ⌜args = [t0, t1, lb, f0.1, M.F, dict, dsz, ω.length, work, cs] ∧ v = 0 ∧
      M.IsRimCorners f0 ω csL ∧ M.IsFirstRimCorners f0 ω csL⌝ *
    Assn.list t0 (tab cap M.t0N) * Assn.list t1 (tab cap M.t1N) * Assn.list lb (tab cap M.labN) *
    Assn.list dict (tab dsz (surfDictKey ω)) * Assn.block work (4 * ω.length + 8 * M.F) *
    Assn.list cs csL

/-- The cost of `pcCorners` for `m` terminals on a map with `F` flags. -/
def pcCornersCost (m F : ℕ) : ℕ := 800 * F + 100 * m + 500

theorem surf_block_free_le {a n k K : ℕ} (h : n + k = K) :
    Assn.block a n * Assn.free (a + n) k ≤ Assn.block a K := by
  subst h
  rw [Assn.block_add]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)

theorem surf_block_block_free_le {a n k j K : ℕ} (h : n + k + j = K) :
    Assn.block a n * Assn.block (a + n) k * Assn.free (a + n + k) j ≤ Assn.block a K := by
  subst h
  rw [Assn.block_add, Assn.block_add, ← Nat.add_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)

set_option maxHeartbeats 1000000 in
theorem pcCorners_meets {w : ℕ} {p : Program} {f period scan : ℕ}
    (hp : p.procs[f]? = some (pcCorners period scan))
    (hperiod : Meets w p period ((pcPeriodSpec w).withCost fun x _ => 40 * x.1.F + 70))
    (hscan : Meets w p scan ((pcScanSpec w).withCost fun x _ =>
      pcScanCost x.2.2.2.1.length (x.1.toMap.faceLength x.2.2.1))) :
    Meets w p f ((pcCornersSpec w).withCost fun x _ => pcCornersCost x.2.2.2.1.length x.1.F) := by
  sep_enter ⟨M, cap, f0, ω, dsz⟩ with hM hcap hm hnd hsz happ hww hcw hw4 hwF
  have hL0 : M.faceLength (M.t0 f0) = M.faceLength f0 :=
    hM.faceLength_eq_of_sameFace (M.sameFace_t0 f0)
  have hLF : M.faceLength f0 ≤ M.F := surf_faceLength_le M.toMap f0
  have hLpos := hM.faceLength_pos f0
  sep_apply (show Assn.free work (4 * ω.length + 8 * M.F) =
      Assn.free work (2 * ω.length + 4 * M.faceLength f0) *
      Assn.free (work + (2 * ω.length + 4 * M.faceLength f0))
        (2 * ω.length + 4 * M.faceLength f0 + 8 * (M.F - M.faceLength f0)) by
    rw [← Assn.free_add']; congr 1; wr_omega)
  sep_step from ⟨M.toMap, cap, f0⟩
  sep_step from ⟨M, cap, f0, ω, dsz⟩
  sep_step
  · obtain ⟨hnf, hcs⟩ := h_1 hcond
    subst hcs
    sep_apply (show Assn.list cs (List.replicate ω.length 0) = Assn.free cs ω.length from rfl)
    sep_apply (show Assn.free (work + (2 * ω.length + 4 * M.faceLength f0))
        (2 * ω.length + 4 * M.faceLength f0 + 8 * (M.F - M.faceLength f0)) =
        Assn.free (work + (2 * ω.length + 4 * M.faceLength f0))
          (2 * ω.length + 4 * M.faceLength (M.t0 f0)) *
        Assn.free (work + (2 * ω.length + 4 * M.faceLength f0) +
          (2 * ω.length + 4 * M.faceLength (M.t0 f0))) (8 * (M.F - M.faceLength f0)) by
      rw [← Assn.free_add', hL0])
    have hx0 : (tab cap M.t0N)[f0.1]'(by simp; wr_omega) = (M.t0 f0).1 := by simp [Map.t0N_val]
    sep_step
    sep_step
    obtain rfl : x = (M.t0 f0).1 := hx.trans hx0
    sep_step
    sep_step from ⟨M.toMap, cap, M.t0 f0⟩
    sep_step from ⟨M, cap, M.t0 f0, ω, dsz⟩
    sep_apply (surf_block_block_free_le (a := work) (n := 2 * ω.length + 4 * M.faceLength f0)
      (k := 2 * ω.length + 4 * M.faceLength (M.t0 f0)) (j := 8 * (M.F - M.faceLength f0))
      (K := 4 * ω.length + 8 * M.F) (by wr_omega))
    sep_run
    all_goals try (simp only [pcCornersCost, pcScanCost, hL0]; push_cast; wr_omega)
    all_goals
      by_cases hr1 : r_1 = 0
      · exfalso
        obtain ⟨hnf2, -⟩ := h_5 hr1
        obtain ⟨y, hy | hy, t, ht, hf⟩ := surfFound_of_appearsAround hM hnd hm happ
        · subst hy; exact hnf t ht hf
        · subst hy; exact hnf2 t ht hf
      obtain ⟨hf, hcs⟩ := h_6 hr1
      have h7 : r_1 ≠ 0 → r_1 ≤ 2 * M.faceLength (M.t0 f0) ∧ ∀ t < r_1 - 1,
          ¬ SurfFound (surfKey M (M.t0 f0) ω) ω.length (M.faceLength (M.t0 f0)) t := by
        assumption
      obtain ⟨hle, hfirst⟩ := h7 hr1
      first
        | (rw [hcs]; exact isRimCorners_of_surfFound hM (M.sameFace_t0 f0) hnd hm hf)
        | exact Or.inr ⟨hnf, r_1 - 1, by wr_omega, hf, hfirst, hcs⟩
  · obtain ⟨hf, hcs⟩ := h_2 hcond
    have h3 : r ≠ 0 → r ≤ 2 * M.faceLength f0 ∧ ∀ t < r - 1,
        ¬ SurfFound (surfKey M f0 ω) ω.length (M.faceLength f0) t := by
      assumption
    obtain ⟨hle, hfirst⟩ := h3 hcond
    have hrim : M.IsRimCorners f0 ω csL := by
      rw [hcs]
      exact isRimCorners_of_surfFound hM (M.sameFace_refl f0) hnd hm hf
    have hfr : M.IsFirstRimCorners f0 ω csL := Or.inl ⟨r - 1, by wr_omega, hf, hfirst, hcs⟩
    sep_apply (surf_block_free_le (a := work) (n := 2 * ω.length + 4 * M.faceLength f0)
      (k := 2 * ω.length + 4 * M.faceLength f0 + 8 * (M.F - M.faceLength f0))
      (K := 4 * ω.length + 8 * M.F) (by wr_omega))
    sep_run
    simp only [pcCornersCost, pcScanCost]
    push_cast
    wr_omega

end MinorDecomp
