module

public import MinorDecomp.Flow.WeightedCutMarks
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the weighted cut off the separator of the blow-up

For the weighted minimum cut of Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`),
`disjointPaths` gives a minimum separator `S'` of the blow-up. The weighted cut is `wcProj w n S'`,
the vertices all of whose copies are in `S'` (`WeightedCutMath.lean`).

* `wcPrefix` writes the offsets `wcOffs`: the first copy of each vertex.
* `wcCount` counts, for each vertex `v`, the copies of `v` in `S'`, with the array of owners.
* `wcPick` marks the vertices whose count is `w(v)`, and clears the counts.

Since `S'` has no repeats, the count of `v` is `w(v)` exactly when all copies of `v` are in `S'`
(`wcPick_eq`). The work is `O(n + |S'|)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## Counts -/

/-- The number of copies of `v` in the list `L`. -/
def wcCnt (W : ℕ → ℕ) (n : ℕ) (L : List ℕ) (v : ℕ) : ℕ := L.countP fun x => wcOwner W n x = v

lemma wcCnt_set (W : ℕ → ℕ) (n : ℕ) (L : List ℕ) (x : ℕ) :
    ((List.range n).map (wcCnt W n L)).set (wcOwner W n x) (wcCnt W n L (wcOwner W n x) + 1) =
      (List.range n).map (wcCnt W n (L ++ [x])) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : wcOwner W n x = i
  · subst h; simp [wcCnt, List.countP_append]
  · simp [h, wcCnt, List.countP_append]

lemma wcCnt_le (W : ℕ → ℕ) (n : ℕ) (L : List ℕ) (v : ℕ) : wcCnt W n L v ≤ L.length :=
  List.countP_le_length

/-- For a list `L` of copies without repeats, the count of `v < n` is `w(v)` exactly when all
copies of `v` are in `L`: the copies of `v` in `L` are the elements of `L` with owner `v`. -/
lemma wcCnt_eq_iff {W : ℕ → ℕ} {n : ℕ} {L : List ℕ} (hnd : L.Nodup)
    (hL : ∀ x ∈ L, x < wcOff W n) {v : ℕ} (hv : v < n) :
    wcCnt W n L v = W v ↔ wcCopies W v ⊆ L.toFinset := by
  classical
  have hfil : (L.filter fun x => wcOwner W n x = v).toFinset = L.toFinset ∩ wcCopies W v := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨hx, (wcOwner_spec (hL x hx)).2⟩
    · rintro ⟨hx, hxv⟩
      exact ⟨hx, wcOwner_eq hv hxv⟩
  have hcnt : wcCnt W n L v = (L.toFinset ∩ wcCopies W v).card := by
    rw [← hfil, List.toFinset_card_of_nodup (hnd.filter _), wcCnt, List.countP_eq_length_filter]
  have hcard : (wcCopies W v).card = W v := by simp [wcCopies]
  rw [hcnt]
  constructor
  · intro h
    have heq : L.toFinset ∩ wcCopies W v = wcCopies W v :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by wr_omega)
    rw [← heq]
    exact Finset.inter_subset_left
  · intro h
    rw [Finset.inter_eq_right.mpr h, hcard]

/-- The marks that `wcPick` writes are the marks of `wcProj W n L`. -/
lemma wcPick_eq {W : ℕ → ℕ} {n : ℕ} {L : List ℕ} (hnd : L.Nodup)
    (hL : ∀ x ∈ L, x < wcOff W n) :
    (List.range n).map (fun v => if wcCnt W n L v = W v then 1 else 0) =
      (List.range n).map (fun v => if v ∈ wcProj W n L.toFinset then 1 else 0) := by
  refine List.map_congr_left fun v hv => ?_
  have hv' := List.mem_range.mp hv
  have h := wcCnt_eq_iff hnd hL hv'
  by_cases hc : wcCnt W n L v = W v
  · have : v ∈ wcProj W n L.toFinset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv', h.mp hc⟩
    simp [hc, this]
  · have : v ∉ wcProj W n L.toFinset := fun hm =>
      hc (h.mpr (Finset.mem_filter.mp hm).2)
    simp [hc, this]

/-! ## Counting the copies in the separator -/

/-- Count the copies of each vertex in the list `S'` that `disjointPaths` wrote at `hf` (after
its tag and its length). -/
wram_def wcCount (hf, pO, cnt) {
  sl := mem[hf + 1]
  for t in 0 .. sl {
    mem[cnt + mem[pO + mem[hf + t + 2]]] := mem[cnt + mem[pO + mem[hf + t + 2]]] + 1
  }
  return sl
}

/-- `wcCount` writes the counts `wcCnt W n S` of the copies in `S`. -/
def wcCountSpec (w : ℕ) : Spec ((ℕ → ℕ) × ℕ × List ℕ × List ℕ) where
  pre := fun (W, n, S, R) args => ⨆ (hf : ℕ) (pO : ℕ) (cnt : ℕ),
    ⌜args = [hf, pO, cnt] ∧ (∀ x ∈ S, x < wcOff W n) ∧ S.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list hf (1 :: S.length :: S ++ R) *
      Assn.list pO ((List.range (wcOff W n)).map (wcOwner W n)) *
      Assn.list cnt (List.replicate n 0)
  post := fun (W, n, S, R) args r => ⨆ (hf : ℕ) (pO : ℕ) (cnt : ℕ),
    ⌜args = [hf, pO, cnt] ∧ r = S.length⌝ *
    Assn.list hf (1 :: S.length :: S ++ R) *
      Assn.list pO ((List.range (wcOff W n)).map (wcOwner W n)) *
      Assn.list cnt ((List.range n).map (wcCnt W n S))

theorem wcCount_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wcCount) :
    Meets w p f ((wcCountSpec w).withCost fun x _ => 40 * x.2.2.1.length + 20) := by
  sep_enter ⟨W, n, S, R⟩ with hS hSl hw
  have hl1 : (1 :: S.length :: S ++ R)[1]'(by simp) = S.length := by simp
  sep_step
  rw [hl1] at hsl
  subst hsl
  have e0 : List.replicate n 0 = (List.range n).map (wcCnt W n (S.take 0)) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [wcCnt]
  sep_apply (show Assn.list cnt (List.replicate n 0) =
    Assn.list cnt ((List.range n).map (wcCnt W n (S.take 0))) by rw [← e0])
  sep_for fun t => ⟨[hf, pO, cnt, S.length, t], t ≤ S.length, 30 * (S.length - t) + 5,
    [Assn.list hf (1 :: S.length :: S ++ R),
      Assn.list pO ((List.range (wcOff W n)).map (wcOwner W n)),
      Assn.list cnt ((List.range n).map (wcCnt W n (S.take t)))]⟩
  · have hx : S[t] < wcOff W n := hS _ (List.getElem_mem hhi)
    obtain ⟨hon, -⟩ := wcOwner_spec hx
    have hr1 : (1 :: S.length :: S ++ R)[t + 2]'(by simp; wr_omega) = S[t] := by
      simp [List.getElem_append_left hhi]
    have hr2 : ((List.range (wcOff W n)).map (wcOwner W n))[S[t]]'(by simp; wr_omega) =
        wcOwner W n S[t] := by simp
    have hr3 : ((List.range n).map (wcCnt W n (S.take t)))[wcOwner W n S[t]]'(by simp; wr_omega) =
        wcCnt W n (S.take t) (wcOwner W n S[t]) := by simp
    have hle : wcCnt W n (S.take t) (wcOwner W n S[t]) + 1 < 2 ^ w := by
      have := wcCnt_le W n (S.take t) (wcOwner W n S[t])
      simp at this
      wr_omega
    have htk : S.take (t + 1) = S.take t ++ [S[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    have hc1 : (1 :: S.length :: S ++ R)[t + 2]'(by simp; wr_omega) <
        ((List.range (wcOff W n)).map (wcOwner W n)).length := by
      simp only [hr1]; simpa using hx
    have hc2 : ((List.range (wcOff W n)).map (wcOwner W n))[(1 :: S.length :: S ++ R)[t + 2]'(by
        simp; wr_omega)]'hc1 < ((List.range n).map (wcCnt W n (S.take t))).length := by
      simp only [hr1, hr2]; simpa using hon
    have hc3 : ((List.range n).map (wcCnt W n (S.take t)))[((List.range (wcOff W n)).map
        (wcOwner W n))[(1 :: S.length :: S ++ R)[t + 2]'(by simp; wr_omega)]'hc1]'hc2 + 1 <
        2 ^ w := by
      simp only [hr1, hr2, hr3]; exact hle
    sep_step
    simp only [hr1, hr2, hr3]
    rw [wcCnt_set, ← htk]
  · sep_run

/-! ## The offsets -/

lemma getElem_wcPre (F : ℕ → ℕ) (N t i : ℕ) (h : i < (wcPre F N t).length) :
    (wcPre F N t)[i] = if i < t then F i else 0 := by
  simp [wcPre]

lemma wcPre_one {F : ℕ → ℕ} (hF : F 0 = 0) (N : ℕ) : wcPre F N 1 = List.replicate N 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [getElem_wcPre]
  by_cases hi : i < 1
  · simp [show i = 0 by wr_omega, hF]
  · simp [hi]

/-- Write the first copy `wcOff w v` of each vertex `v ≤ n` at `op`, and return the number
`wcOff w n` of copies. -/
wram_def wcPrefix (wa, op, n) {
  for v in 0 .. n {
    mem[op + v + 1] := mem[op + v] + mem[wa + v]
  }
  return mem[op + n]
}

/-- `wcPrefix` turns `n + 1` zeros into the offsets `wcOffs wl n`. -/
def wcPrefixSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, wl) args => ⨆ (wa : ℕ) (op : ℕ),
    ⌜args = [wa, op, n] ∧ wl.length = n ∧ wcOff (wcW wl) n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list wa wl * Assn.list op (List.replicate (n + 1) 0)
  post := fun (n, wl) args r => ⨆ (wa : ℕ) (op : ℕ),
    ⌜args = [wa, op, n] ∧ r = wcOff (wcW wl) n⌝ *
    Assn.list wa wl * Assn.list op (wcOffs wl n)

theorem wcPrefix_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wcPrefix) :
    Meets w p f ((wcPrefixSpec w).withCost fun x _ => 30 * x.1 + 20) := by
  sep_enter ⟨n, wl⟩ with hwl hN hw
  wr_set W := wcW wl with hW
  sep_apply (show Assn.list op (List.replicate (n + 1) 0) =
    Assn.list op (wcPre (wcOff W) (n + 1) (0 + 1)) by rw [wcPre_one rfl])
  sep_for fun v => ⟨[wa, op, n, v], v ≤ n, 20 * (n - v) + 5,
    [Assn.list wa wl, Assn.list op (wcPre (wcOff W) (n + 1) (v + 1))]⟩
  · have hv1 := wcOff_mono W (show v + 1 ≤ n by wr_omega)
    rw [wcOff_succ] at hv1
    have hr1 : (wcPre (wcOff W) (n + 1) (v + 1))[v]'(by simp; wr_omega) = wcOff W v := by
      rw [getElem_wcPre]; simp
    have hr2 : wl[v]'(by wr_omega) = W v := by rw [hW, wcW, List.getD_eq_getElem _ _ (by wr_omega)]
    have hb : (wcPre (wcOff W) (n + 1) (v + 1))[v]'(by simp; wr_omega) + wl[v]'(by wr_omega) <
        2 ^ w := by rw [hr1, hr2]; wr_omega
    have hl1 : v < (wcPre (wcOff W) (n + 1) (v + 1)).length := by simp; wr_omega
    have hl2 : v + 1 < (wcPre (wcOff W) (n + 1) (v + 1)).length := by simp; wr_omega
    sep_step
    rw [hr1, hr2, ← wcOff_succ, wcPre_set]
  · have hr : (wcPre (wcOff W) (n + 1) (n + 1))[n]'(by simp) = wcOff W n := by
      rw [getElem_wcPre]; simp
    have hl1 : n < (wcPre (wcOff W) (n + 1) (n + 1)).length := by simp
    sep_step
    rw [wcPre_full]
    all_goals rfl

/-! ## Picking the vertices of the cut -/

/-- The array of length `N` that is zero below `t` and agrees with `F` from `t` on. -/
def wcClr (F : ℕ → ℕ) (N t : ℕ) : List ℕ := (List.range N).map fun x => if x < t then 0 else F x

@[simp] lemma length_wcClr (F : ℕ → ℕ) (N t : ℕ) : (wcClr F N t).length = N := by simp [wcClr]

lemma getElem_wcClr (F : ℕ → ℕ) (N t i : ℕ) (h : i < (wcClr F N t).length) :
    (wcClr F N t)[i] = if i < t then 0 else F i := by
  simp [wcClr]

lemma wcClr_set (F : ℕ → ℕ) (N t : ℕ) : (wcClr F N t).set t 0 = wcClr F N (t + 1) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_set, getElem_wcClr, getElem_wcClr]
  by_cases h : t = i
  · subst h; simp
  · simp only [h, ↓reduceIte]
    by_cases hi : i < t
    · simp [hi, show i < t + 1 by wr_omega]
    · simp [hi, show ¬ i < t + 1 by wr_omega]

/-- Mark the vertices `v < n` whose count is their weight, and clear the counts. -/
wram_def wcPick (cnt, wa, out, n) {
  for v in 0 .. n {
    if mem[cnt + v] == mem[wa + v] {
      mem[out + v] := 1
    } else {
      mem[out + v] := 0
    }
    mem[cnt + v] := 0
  }
  return 0
}

/-- The marks that `wcPick` writes for the counts `cl` and the weights `wl`. -/
def wcPickF (cl wl : List ℕ) (v : ℕ) : ℕ := if cl.getD v 0 = wl.getD v 0 then 1 else 0

/-- `wcPick` writes the marks `wcPickF cl wl` and clears the counts. -/
def wcPickSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, wl, cl) args => ⨆ (cnt : ℕ) (wa : ℕ) (out : ℕ),
    ⌜args = [cnt, wa, out, n] ∧ wl.length = n ∧ cl.length = n ∧ 1 < 2 ^ w⌝ *
    Assn.list cnt cl * Assn.list wa wl * Assn.list out (List.replicate n 0)
  post := fun (n, wl, cl) args r => ⨆ (cnt : ℕ) (wa : ℕ) (out : ℕ),
    ⌜args = [cnt, wa, out, n] ∧ r = 0⌝ *
    Assn.list cnt (List.replicate n 0) * Assn.list wa wl *
      Assn.list out ((List.range n).map (wcPickF cl wl))

theorem wcPick_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wcPick) :
    Meets w p f ((wcPickSpec w).withCost fun x _ => 40 * x.1 + 20) := by
  sep_enter ⟨n, wl, cl⟩ with hwl hcl hw
  have hc0 : Assn.list cnt cl = Assn.list cnt (wcClr (fun v => cl.getD v 0) n 0) := by
    congr 1
    apply List.ext_getElem (by simp [hcl])
    intro i h1 h2
    rw [getElem_wcClr]
    simp only [Nat.not_lt_zero, ite_false]
    exact (List.getD_eq_getElem _ _ _).symm
  sep_apply hc0
  sep_apply (show Assn.list out (List.replicate n 0) =
    Assn.list out (wcPre (wcPickF cl wl) n 0) by rw [wcPre_zero])
  sep_for fun v => ⟨[cnt, wa, out, n, v], v ≤ n, 30 * (n - v) + 5,
    [Assn.list cnt (wcClr (fun v => cl.getD v 0) n v), Assn.list wa wl,
      Assn.list out (wcPre (wcPickF cl wl) n v)]⟩
  · have hr1 : (wcClr (fun v => cl.getD v 0) n v)[v]'(by simp; wr_omega) = cl.getD v 0 := by
      rw [getElem_wcClr]; simp
    have hr2 : wl[v]'(by wr_omega) = wl.getD v 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have hlo : v < (wcPre (wcPickF cl wl) n v).length := by simp; wr_omega
    have hlc : v < (wcClr (fun v => cl.getD v 0) n v).length := by simp; wr_omega
    sep_step
    · have hP : wcPickF cl wl v = 1 := by
        rw [wcPickF, ite_eq_left_iff]; intro h; exact absurd (by rw [← hr1, ← hr2]; exact hcond) h
      sep_run
      all_goals first
        | exact wcClr_set _ _ _
        | (have := wcPre_set (wcPickF cl wl) n v; rw [hP] at this; exact this)
    · have hP : wcPickF cl wl v = 0 := by
        rw [wcPickF, ite_eq_right_iff]; intro h; exact absurd (by rw [hr1, hr2]; exact h) hcond
      sep_run
      all_goals first
        | exact wcClr_set _ _ _
        | (have := wcPre_set (wcPickF cl wl) n v; rw [hP] at this; exact this)
  · have hz : wcClr (fun v => cl.getD v 0) n n = List.replicate n 0 := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      rw [getElem_wcClr]
      simp at h1
      simp [h1]
    rw [hz, wcPre_full]
    sep_run

end MinorDecomp.Flow
