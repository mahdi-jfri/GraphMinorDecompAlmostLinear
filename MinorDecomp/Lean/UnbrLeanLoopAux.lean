module

public import MinorDecomp.Lean.UnbrLeanLoopMath
import MinorDecomp.Wram.FastArithHook

/-!
# The steps of the loop of Korhonen's Lemma 15.12 as programs

Three short programs for the loop of Lemma 15.12 (`lem:leanalglarge`), in the
form of `UnbrLeanLoopMath.lean`:

* `lpInit` marks every vertex as in the root bag and puts the vertices of degree `< s` on the
  stack `Q` (Korhonen: "we initialize `Q` to contain all vertices of degree `< s`");
* `lpMarkS` marks the separator `S` that `alCut` wrote;
* `lpApplyX` does refinement number `j` with the new leaf `X`: it takes `X \ S` out of the root
  bag and sets `rem(v) = j` for those vertices, keeps `S` in the root bag, and puts the vertices
  of `X` of degree `< s` on the stack (Korhonen: "we add all vertices in `A` with degree `< s` to
  `Q`").
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Facts on lists -/

/-- The test of the program for degree `< s`. -/
def lpLow (N : ℕ → List ℕ) (s : ℕ) (v : ℕ) : Bool := decide ((N v).length < s)

lemma lp_deg {n x : ℕ} (N : ℕ → List ℕ) (hx : x < n) :
    (offsets n N)[x + 1]'(by rw [length_offsets]; wr_omega) -
      (offsets n N)[x]'(by rw [length_offsets]; wr_omega) = (N x).length := by
  rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), ← List.getD_eq_getElem _ 0,
    offsets_getD N (by wr_omega), start_succ]
  wr_omega

lemma lp_not_mem_take {X : List ℕ} (h : X.Nodup) {i : ℕ} (hi : i < X.length) :
    X[i] ∉ X.take i := by
  intro hm
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hm
  rw [List.getElem_take] at e
  have := (List.Nodup.getElem_inj_iff h).mp e
  simp at hj
  wr_omega

lemma lp_take_succ {X : List ℕ} {i : ℕ} (hi : i < X.length) :
    X.take (i + 1) = X.take i ++ [X[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

lemma lp_toFinset_take_succ {X : List ℕ} {i : ℕ} (hi : i < X.length) :
    (X.take (i + 1)).toFinset = insert X[i] (X.take i).toFinset := by
  rw [lp_take_succ hi, List.toFinset_append]
  ext v; simp [or_comm]

lemma lp_root_in {R S P : Finset ℕ} {x : ℕ} (hxS : x ∈ S) :
    insert x ((R \ P) ∪ (P ∩ S)) = (R \ insert x P) ∪ (insert x P ∩ S) := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  by_cases hv : v = x
  · subst hv; tauto
  · tauto

lemma lp_root_out {R S P : Finset ℕ} {x : ℕ} (hxS : x ∉ S) :
    ((R \ P) ∪ (P ∩ S)).erase x = (R \ insert x P) ∪ (insert x P ∩ S) := by
  ext v
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_inter]
  by_cases hv : v = x
  · subst hv; tauto
  · tauto

lemma lp_s_in {S P : Finset ℕ} {x : ℕ} : (S \ P).erase x = S \ insert x P := by
  ext v; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto

lemma lp_s_out {S P : Finset ℕ} {x : ℕ} (hxS : x ∉ S) : S \ insert x P = S \ P := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  by_cases hv : v = x
  · subst hv; tauto
  · tauto

lemma lp_p_in {S P : Finset ℕ} {x : ℕ} (hxS : x ∈ S) : insert x P \ S = P \ S := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  by_cases hv : v = x
  · subst hv; tauto
  · tauto

lemma lp_p_out {S P : Finset ℕ} {x : ℕ} (hxS : x ∉ S) : insert x (P \ S) = insert x P \ S := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  by_cases hv : v = x
  · subst hv; tauto
  · tauto

lemma lp_filter_succ (f : ℕ → Bool) {X : List ℕ} {i : ℕ} (hi : i < X.length) :
    (X.take (i + 1)).filter f = (X.take i).filter f ++ (if f X[i] then [X[i]] else []) := by
  rw [lp_take_succ hi, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]

/-! ## The start -/

/-- Mark every vertex as in the root bag, and push the vertices of degree `< s`. Returns the
size of the stack. -/
wram_def lpInit (o, s, n, xm, qs) {
  qn := 0
  for i in 0 .. n {
    mem[xm + i] := 1
    if mem[o + i + 1] - mem[o + i] < s {
      mem[qs + qn] := i
      qn := qn + 1
    }
  }
  return qn
}

/-- The spec of `lpInit` on `(n, N, s, qa)`. -/
def lpInitSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × List ℕ × ℕ) where
  pre := fun (n, N, s, qa, nb) args => ⨆ (o : ℕ) (xm : ℕ) (qs : ℕ),
    ⌜args = [o, s, n, xm, qs] ∧ n ≤ qa.length ∧ qa.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list xm (wsMarks n ∅) * Assn.list qs qa
  post := fun (n, N, s, qa, nb) args v => ⨆ (o : ℕ) (xm : ℕ) (qs : ℕ),
    ⌜args = [o, s, n, xm, qs] ∧ v = ((List.range n).filter (lpLow N s)).length⌝ *
    Assn.adj o nb n N * Assn.list xm (wsMarks n (Finset.range n)) *
      Assn.list qs ((List.range n).filter (lpLow N s) ++
        qa.drop ((List.range n).filter (lpLow N s)).length)

lemma wsMarks_range (n : ℕ) : wsMarks n (Finset.range n) = alFill n alFV n := by
  rw [alFill_full]
  unfold wsMarks
  refine List.map_congr_left fun j hj => ?_
  simp [alFV, List.mem_range.mp hj]

theorem lpInit_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lpInit) :
    Meets w p f ((lpInitSpec w).withCost fun x _ => 40 * x.1 + 20) := by
  sep_enter ⟨n, N, s, qa, nb⟩ with hqa hqw hw
  sep_apply (adj_eq o nb n N).symm
  have hlo := length_offsets n N
  wr_set F : ℕ → List ℕ := fun i => (List.range i).filter (lpLow N s) with hF
  have hFl : ∀ i, (F i).length ≤ i := fun i =>
    (List.length_filter_le _ _).trans (by simp)
  rw [wsMarks_empty, ← alFill_zero n alFV]
  sep_step
  sep_apply (show Assn.list qs qa = Assn.list qs (F 0 ++ qa.drop (F 0).length) by simp [hF])
  sep_for fun i => ⟨[o, s, n, xm, qs, (F i).length, i], i ≤ n, 30 * (n - i) + 5,
    [Assn.list o (offsets n N), Assn.list nb (targets n N), Assn.list xm (alFill n alFV i),
      Assn.list qs (F i ++ qa.drop (F i).length)]⟩
  · have hi : i < n := hhi
    have hd := lp_deg N hi
    have hFs : F (i + 1) = F i ++ (if lpLow N s i then [i] else []) := by
      simp only [hF, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    have hF1 : (N i).length < s → F (i + 1) = F i ++ [i] := fun h => by
      rw [hFs]; simp [lpLow, h]
    have hF0 : ¬ (N i).length < s → F (i + 1) = F i := fun h => by
      rw [hFs]; simp [lpLow, h]
    have hqlt : (F i).length < qa.length := by have := hFl i; wr_omega
    have hpush := alPad_set hqlt i
    have hqs1 : (N i).length < s →
        (F i ++ qa.drop (F i).length).set (F i).length i = F (i + 1) ++ qa.drop (F (i + 1)).length :=
      fun h => by rw [hpush, hF1 h, List.length_append, List.length_singleton]
    have hxl : i < (alFill n alFV i).length := by simp; wr_omega
    have hol : i + 1 < (offsets n N).length := by wr_omega
    sep_run
    all_goals first
      | (exact alFill_set' (c := 1) alFV rfl)
      | (exact hqs1 (by rw [← hd]; wr_omega))
      | (rw [hF1 (by rw [← hd]; wr_omega)]; simp)
      | (rw [hF0 (by rw [← hd]; wr_omega)])
  · sep_apply (adj_eq o nb n N)
    rw [← wsMarks_range]
    sep_run

/-! ## The separator as marks -/

/-- Mark the separator `S`, which `alCut` wrote at `so` after its length. -/
wram_def lpMarkS (zA, so) {
  sl := mem[so]
  for j in 0 .. sl {
    mem[zA + mem[so + 1 + j]] := 1
  }
  return 0
}

/-- The spec of `lpMarkS` on `(n, S, rest)`. -/
def lpMarkSSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, Sl, sr) args => ⨆ (zA : ℕ) (so : ℕ),
    ⌜args = [zA, so] ∧ (∀ v ∈ Sl, v < n) ∧ Sl.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list zA (wsMarks n ∅) * Assn.list so ((Sl.length :: Sl) ++ sr)
  post := fun (n, Sl, sr) args _ => ⨆ (zA : ℕ) (so : ℕ),
    ⌜args = [zA, so]⌝ *
    Assn.list zA (wsMarks n Sl.toFinset) * Assn.list so ((Sl.length :: Sl) ++ sr)

theorem lpMarkS_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lpMarkS) :
    Meets w p f ((lpMarkSSpec w).withCost fun x _ => 20 * x.2.1.length + 20) := by
  sep_enter ⟨n, Sl, sr⟩ with hSn hSw hw
  have hl0 : 0 < ((Sl.length :: Sl) ++ sr).length := by simp
  have hg0 : ((Sl.length :: Sl) ++ sr)[0] = Sl.length := rfl
  sep_step
  rw [hg0] at hsl
  subst hsl
  sep_apply (show Assn.list zA (wsMarks n ∅) = Assn.list zA (wsMarks n (Sl.take 0).toFinset) by
    simp)
  sep_for fun j => ⟨[zA, so, Sl.length, j], j ≤ Sl.length, 10 * (Sl.length - j) + 3,
    [Assn.list zA (wsMarks n (Sl.take j).toFinset), Assn.list so ((Sl.length :: Sl) ++ sr)]⟩
  · have hj : j < Sl.length := hhi
    have hg : ((Sl.length :: Sl) ++ sr)[j + 1]'(by simp; wr_omega) = Sl[j] := by
      rw [List.getElem_eq_iff, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have hx : Sl[j] < (wsMarks n (Sl.take j).toFinset).length := by
      rw [length_wsMarks]; exact hSn _ (List.getElem_mem hj)
    have hl1 : 1 + j < ((Sl.length :: Sl) ++ sr).length := by simp; wr_omega
    sep_step
    rw [hg, wsMarks_set_one, lp_toFinset_take_succ hj]
  · simp only [List.take_length]
    sep_run

/-! ## A refinement -/

/-- Refinement number `jn` with the new leaf `X` (at `xp`, of length `al`), after `lpMarkS`
marked `S` at `zA`. For each `x ∈ X`: if `x ∈ S`, put it back in the root bag and clear its
mark; otherwise take it out of the root bag and set `rem(x) = jn`. If `x` has degree `< s`, push
it on the stack. Returns the new size of the stack. -/
wram_def lpApplyX (o, s, xm, zA, rm, qs, xp, al, jn, qn) {
  for i in 0 .. al {
    x := mem[xp + i]
    if mem[zA + x] == 1 {
      mem[xm + x] := 1
      mem[zA + x] := 0
    } else {
      mem[xm + x] := 0
      mem[rm + x] := jn
    }
    if mem[o + x + 1] - mem[o + x] < s {
      mem[qs + qn] := x
      qn := qn + 1
    }
  }
  return qn
}

/-- The input of `lpApplyX`. -/
structure LpApplyArg where
  /-- The number of vertices. -/
  n : ℕ
  /-- The adjacency lists. -/
  N : ℕ → List ℕ
  /-- The bound on the degree. -/
  s : ℕ
  /-- The root bag before. -/
  R : Finset ℕ
  /-- The separator. -/
  S : Finset ℕ
  /-- The new leaf. -/
  X : List ℕ
  /-- The rest of the array of `X`. -/
  xr : List ℕ
  /-- The array `rem` before. -/
  rem : List ℕ
  /-- The stack array. -/
  qa : List ℕ
  /-- The size of the stack. -/
  qn : ℕ
  /-- The number of the refinement. -/
  jn : ℕ
  /-- The address of the adjacency targets (a ghost: `lpApplyX` reads only the offsets). -/
  nb : ℕ

/-- The spec of `lpApplyX`. -/
def lpApplyXSpec (w : ℕ) : Spec LpApplyArg where
  pre x args := ⨆ (o : ℕ) (xm : ℕ) (zA : ℕ) (rm : ℕ) (qs : ℕ) (xp : ℕ),
    ⌜args = [o, x.s, xm, zA, rm, qs, xp, x.X.length, x.jn, x.qn] ∧ x.X.Nodup ∧
      x.S ⊆ x.X.toFinset ∧ (∀ v ∈ x.X, v < x.n) ∧ x.rem.length = x.n ∧
      x.qn + x.X.length ≤ x.qa.length ∧ x.qa.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj o x.nb x.n x.N * Assn.list xm (wsMarks x.n x.R) * Assn.list zA (wsMarks x.n x.S) *
      Assn.list rm x.rem * Assn.list qs x.qa * Assn.list xp (x.X ++ x.xr)
  post x args v := ⨆ (o : ℕ) (xm : ℕ) (zA : ℕ) (rm : ℕ) (qs : ℕ) (xp : ℕ),
    ⌜args = [o, x.s, xm, zA, rm, qs, xp, x.X.length, x.jn, x.qn] ∧
      v = x.qn + (x.X.filter (lpLow x.N x.s)).length⌝ *
    Assn.adj o x.nb x.n x.N * Assn.list xm (wsMarks x.n ((x.R \ x.X.toFinset) ∪ x.S)) *
      Assn.list zA (wsMarks x.n ∅) * Assn.list rm (lpRem x.rem (x.X.toFinset \ x.S) x.jn) *
      Assn.list qs ((x.qa.take x.qn ++ x.X.filter (lpLow x.N x.s)) ++
        x.qa.drop (x.qn + (x.X.filter (lpLow x.N x.s)).length)) *
      Assn.list xp (x.X ++ x.xr)

theorem lpApplyX_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lpApplyX) :
    Meets w p f ((lpApplyXSpec w).withCost fun x _ => 70 * x.X.length + 20) := by
  sep_enter ⟨n, N, s, R, S, X, xr, rem, qa, qn, jn, nb⟩ with hX hSX hXn hrem hqa hqw hw
  sep_apply (adj_eq o nb n N).symm
  have hlo := length_offsets n N
  wr_set F : ℕ → List ℕ := fun i => (X.take i).filter (lpLow N s) with hF
  have hFl : ∀ i, (F i).length ≤ i := fun i =>
    (List.length_filter_le _ _).trans (by simp)
  sep_apply (show Assn.list xm (wsMarks n R) =
      Assn.list xm (wsMarks n ((R \ (X.take 0).toFinset) ∪ ((X.take 0).toFinset ∩ S))) by simp)
  sep_apply (show Assn.list zA (wsMarks n S) =
      Assn.list zA (wsMarks n (S \ (X.take 0).toFinset)) by simp)
  sep_apply (show Assn.list rm rem =
      Assn.list rm (lpRem rem ((X.take 0).toFinset \ S) jn) by simp [lpRem_empty])
  sep_apply (show Assn.list qs qa =
      Assn.list qs ((qa.take qn ++ F 0) ++ qa.drop (qa.take qn ++ F 0).length) by
    simp [hF, List.length_take, min_eq_left (show qn ≤ qa.length by wr_omega)])
  sep_for (fun i (t : ℕ) => ⟨[o, s, xm, zA, rm, qs, xp, X.length, jn, qn + (F i).length, i, t],
      i ≤ X.length,
    60 * (X.length - i) + 5,
    [Assn.list o (offsets n N), Assn.list nb (targets n N),
      Assn.list xm (wsMarks n ((R \ (X.take i).toFinset) ∪ ((X.take i).toFinset ∩ S))),
      Assn.list zA (wsMarks n (S \ (X.take i).toFinset)),
      Assn.list rm (lpRem rem ((X.take i).toFinset \ S) jn),
      Assn.list qs ((qa.take qn ++ F i) ++ qa.drop (qa.take qn ++ F i).length),
      Assn.list xp (X ++ xr)]⟩) with t
  · have hi : i < X.length := hhi
    have hgx : (X ++ xr)[i]'(by simp; wr_omega) = X[i] := List.getElem_append_left hi
    have hxn : X[i] < n := hXn _ (List.getElem_mem hi)
    have hxP : X[i] ∉ (X.take i).toFinset := by
      rw [List.mem_toFinset]; exact lp_not_mem_take hX hi
    have hz : (wsMarks n (S \ (X.take i).toFinset))[X[i]]'(by rw [length_wsMarks]; exact hxn) =
        if X[i] ∈ S then 1 else 0 := by
      rw [getElem_wsMarks]
      simp only [Finset.mem_sdiff, hxP, not_false_eq_true, and_true]
    have hxl1 : X[i] < (wsMarks n (S \ (X.take i).toFinset)).length := by
      rw [length_wsMarks]; exact hxn
    have hxl2 : X[i] < (wsMarks n ((R \ (X.take i).toFinset) ∪
        ((X.take i).toFinset ∩ S))).length := by rw [length_wsMarks]; exact hxn
    have hxl3 : X[i] < (lpRem rem ((X.take i).toFinset \ S) jn).length := by
      rw [length_lpRem]; wr_omega
    have hd := lp_deg N hxn
    have hTk := lp_toFinset_take_succ hi
    have hFs := lp_filter_succ (lpLow N s) hi
    have hqlen : (qa.take qn ++ F i).length = qn + (F i).length := by
      rw [List.length_append, List.length_take, min_eq_left (by wr_omega)]
    have hqlt : (qa.take qn ++ F i).length < qa.length := by
      rw [hqlen]; have := hFl i; wr_omega
    sep_step
    rw [hgx] at hx
    subst hx
    have hF1 : (N X[i]).length < s → F (i + 1) = F i ++ [X[i]] := fun h => by
      simp only [hF]; rw [hFs]; simp [lpLow, h]
    have hF0 : ¬ (N X[i]).length < s → F (i + 1) = F i := fun h => by
      simp only [hF]; rw [hFs]; simp [lpLow, h]
    have hpush := alPad_set hqlt X[i]
    rw [hqlen] at hpush
    have hqs1 : (N X[i]).length < s →
        (qa.take qn ++ F i ++ qa.drop (qa.take qn ++ F i).length).set (qn + (F i).length) X[i] =
          qa.take qn ++ F (i + 1) ++ qa.drop (qa.take qn ++ F (i + 1)).length := fun h => by
      rw [hqlen, hpush, hF1 h, ← List.append_assoc, List.length_append, hqlen,
        List.length_singleton]
    sep_step
    · rw [hz] at hcond
      have hxS : X[i] ∈ S := by by_contra h; simp [h] at hcond
      sep_run
      all_goals first
        | (rw [wsMarks_set_one, lp_root_in hxS, ← hTk])
        | (rw [wsMarks_set_zero, lp_s_in, ← hTk])
        | (rw [hTk, lp_p_in hxS])
        | (rw [hF1 (by rw [← hd]; wr_omega)]; simp; wr_omega)
        | (exact hqs1 (by rw [← hd]; wr_omega))
        | (rw [hF0 (by rw [← hd]; wr_omega)])
    · rw [hz] at hcond
      have hxS : X[i] ∉ S := by intro h; simp [h] at hcond
      sep_run
      all_goals first
        | (rw [wsMarks_set_zero, lp_root_out hxS, ← hTk])
        | (rw [hTk, lp_s_out hxS])
        | (rw [lpRem_set, lp_p_out hxS, ← hTk])
        | (rw [hF1 (by rw [← hd]; wr_omega)]; simp; wr_omega)
        | (exact hqs1 (by rw [← hd]; wr_omega))
        | (rw [hF0 (by rw [← hd]; wr_omega)])
  · have hSX' : (X.toFinset) ∩ S = S := Finset.inter_eq_right.mpr hSX
    have hSe : S \ X.toFinset = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hSX
    have hqlen : (qa.take qn ++ F X.length).length = qn + (F X.length).length := by
      rw [List.length_append, List.length_take, min_eq_left (by wr_omega)]
    sep_apply (adj_eq o nb n N)
    sep_step
    all_goals (rw [hqlen]; simp only [hF, List.take_length])

end MinorDecomp
