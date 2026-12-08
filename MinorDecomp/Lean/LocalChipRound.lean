module

public import MinorDecomp.Lean.LocalChipNext
import MinorDecomp.Wram.FastArithHook

/-!
# One round of the violator search of Korhonen's Lemma 7.3

A round of the search (see `LocalChipMath.lean`) has a list `C` of hyperedges and a threshold
`t`. The key of `e ∈ C` is its least number above `t` (`lcKey`). The round counts the keys
(`lcCount`), takes a most common key and clears the counts (`lcArgMax`), and keeps the
hyperedges with that key, in place (`lcFilter`). Each step takes `O(Σ_{e ∈ C} (|V(e)| + 1))` or
`O(s)` steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The key of `e` in a round with threshold `t`: its least number above `t`. -/
@[expose] def lcKey (S : HGState) (vm : List ℕ) (t s1 e : ℕ) : ℕ := lcNxt (lcIds S vm e) t s1

/-- The counts of the keys `0, …, n - 1` in `C`. -/
@[expose] def lcCounts (key : ℕ → ℕ) (C : List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map fun d => C.countP fun e => key e = d

@[simp] lemma length_lcCounts (key : ℕ → ℕ) (C : List ℕ) (n : ℕ) :
    (lcCounts key C n).length = n := by simp [lcCounts]

lemma getD_lcCounts {key : ℕ → ℕ} {C : List ℕ} {n d : ℕ} (hd : d < n) :
    (lcCounts key C n).getD d 0 = C.countP fun e => key e = d := by
  simp [lcCounts, List.getD_eq_getElem?_getD, hd]

private lemma lcCounts_snoc (key : ℕ → ℕ) (C : List ℕ) (e n : ℕ) (hd : key e < n) :
    (lcCounts key C n).set (key e) ((lcCounts key C n).getD (key e) 0 + 1) =
      lcCounts key (C ++ [e]) n := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [length_lcCounts] at h2
  rw [List.getElem_set]
  split_ifs with h
  · subst h
    rw [getD_lcCounts hd]
    simp [lcCounts, List.countP_append]
  · simp [lcCounts, List.countP_append, h]

/-- `Σ_{e ∈ C} (60 |V(e)| + c)`. -/
@[expose] def lcWork (G : HGraph ℕ ℕ) (C : List ℕ) (c : ℕ) : ℕ :=
  (C.map fun e => 60 * (G.inc e).card + c).sum

private lemma lcWork_cons (G : HGraph ℕ ℕ) (e : ℕ) (C : List ℕ) (c : ℕ) :
    lcWork G (e :: C) c = 60 * (G.inc e).card + c + lcWork G C c := by
  simp [lcWork]

private lemma lcWork_add (G : HGraph ℕ ℕ) (C : List ℕ) (c d : ℕ) :
    lcWork G C (c + d) = lcWork G C c + d * C.length := by
  induction C with
  | nil => simp [lcWork]
  | cons e C ih =>
    rw [lcWork_cons, lcWork_cons, ih, List.length_cons]; ring

/-! ## Counting the keys -/

wram_def lcCount (nextP : ℕ) (descP, cP, cLen, t, s1, cntP) {
  for i in 0 .. cLen {
    e := mem[cP + i]
    d := nextP(descP, e, t, s1)
    c := mem[cntP + d]
    mem[cntP + d] := c + 1
  }
  return 0
}

/-- `lcCount` counts the keys of the hyperedges of `C`, the first `|C|` cells of the array at
`cP`. -/
@[expose] def lcCountSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (L, S, vm, C, rest, t, s1) args => ⨆ (cP : ℕ) (cntP : ℕ),
    ⌜args = [L.descP, cP, C.length, t, s1, cntP] ∧ S.Valid ∧ vm.length = S.capV ∧
      (∀ e ∈ C, e ∈ S.toHGraph.edges) ∧ C.length + 1 < 2 ^ w ∧
      L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
      L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
      L.eiNextP + S.capI < 2 ^ w ∧ cntP + (s1 + 1) < 2 ^ w⌝ *
    hgAssn L { S with vMark := vm } * Assn.list cP (C ++ rest) *
    Assn.list cntP (List.replicate (s1 + 1) 0)
  post := fun (L, S, vm, C, rest, t, s1) args r => ⨆ (cP : ℕ) (cntP : ℕ),
    ⌜args = [L.descP, cP, C.length, t, s1, cntP] ∧ r = 0⌝ *
    hgAssn L { S with vMark := vm } * Assn.list cP (C ++ rest) *
    Assn.list cntP (lcCounts (lcKey S vm t s1) C (s1 + 1))

theorem lcCount_meets {w : ℕ} {p : Program} {f nextP : ℕ}
    (hp : p.procs[f]? = some (lcCount nextP))
    (hnext : Meets w p nextP ((lcNextSpec w).withCost fun x _ =>
      60 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 80)) :
    Meets w p f ((lcCountSpec w).withCost fun x _ =>
      lcWork x.2.1.toHGraph x.2.2.2.1 120 + 30) := by
  sep_enter ⟨L, S, vm, C, rest, t, s1⟩ with hV hlenM hC hw hdesc hvM heH hiV heiN hcnt
  have hz : List.replicate (s1 + 1) 0 = lcCounts (lcKey S vm t s1) (C.take 0) (s1 + 1) := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp [lcCounts]
  rw [hz]
  sep_for (fun i (st : ℕ × ℕ × ℕ) => ⟨[L.descP, cP, C.length, t, s1, cntP, i, st.1, st.2.1,
      st.2.2],
      i ≤ C.length,
      lcWork S.toHGraph (C.drop i) 110 + 10,
      [hgAssn L { S with vMark := vm }, Assn.list cP (C ++ rest),
        Assn.list cntP (lcCounts (lcKey S vm t s1) (C.take i) (s1 + 1))]⟩) with ⟨e0, d0, c0⟩
  · have hmem : C[i] ∈ C := List.getElem_mem hhi
    have hdrop : C.drop i = C[i] :: C.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have hcost : lcWork S.toHGraph (C.drop i) 110 =
        60 * (S.toHGraph.inc C[i]).card + 110 + lcWork S.toHGraph (C.drop (i + 1)) 110 := by
      rw [hdrop, lcWork_cons]
    have hCi := hC _ hmem
    have hget : (C ++ rest)[i]'(by simp; wr_omega) = C[i] := List.getElem_append_left hhi
    have hkey : lcKey S vm t s1 C[i] < s1 + 1 := Nat.lt_succ_of_le (lcNxt_le _ _ _)
    have htake : C.take (i + 1) = C.take i ++ [C[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
    have hkl : lcKey S vm t s1 C[i] < (lcCounts (lcKey S vm t s1) (C.take i) (s1 + 1)).length := by
      rw [length_lcCounts]; exact hkey
    have hcntle : (lcCounts (lcKey S vm t s1) (C.take i) (s1 + 1)).getD
        (lcKey S vm t s1 C[i]) 0 ≤ C.length := by
      rw [getD_lcCounts hkey]
      exact (List.countP_le_length).trans (by simp)
    sep_step; rw [hget] at he; subst he
    sep_step from (L, S, vm, C[i], t, s1)
    have hd' : d = lcKey S vm t s1 C[i] := hd
    subst hd'
    sep_step
    have hc' : c = (lcCounts (lcKey S vm t s1) (C.take i) (s1 + 1)).getD
        (lcKey S vm t s1 C[i]) 0 := by
      rw [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]; rfl
    subst hc'
    sep_step
    rw [lcCounts_snoc _ _ _ _ hkey, ← htake]
  · rw [List.take_of_length_le (by wr_omega)]
    sep_run
  all_goals first
    | (simp; done)
    | (have h2 := lcWork_add S.toHGraph C 110 10
       simp only [List.drop_zero, show (120 : ℕ) = 110 + 10 from rfl, h2]
       wr_omega)

/-! ## A most common key -/

wram_def lcArgMax (cntP, s1) {
  best := 0
  bc := 0
  for i in 0 .. s1 {
    c := mem[cntP + i + 1]
    mem[cntP + i + 1] := 0
    if bc < c {
      best := i + 1
      bc := c
    }
  }
  return best
}

/-- `lcArgMax` returns a key `d ≤ s1` with the largest count among `1, …, s1`, and clears the
counts. Count `0` must be zero. -/
@[expose] def lcArgMaxSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (cs, s1) args => ⨆ (cntP : ℕ),
    ⌜args = [cntP, s1] ∧ cs.length = s1 + 1 ∧ cs.getD 0 0 = 0 ∧ s1 + 1 < 2 ^ w ∧
      cntP + (s1 + 1) < 2 ^ w⌝ * Assn.list cntP cs
  post := fun (cs, s1) args r => ⨆ (cntP : ℕ),
    ⌜args = [cntP, s1] ∧ r ≤ s1 ∧
      ∀ d, 1 ≤ d → d ≤ s1 → cs.getD d 0 ≤ cs.getD r 0⌝ *
    Assn.list cntP (List.replicate (s1 + 1) 0)

theorem lcArgMax_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lcArgMax) :
    Meets w p f ((lcArgMaxSpec w).withCost fun x _ => 40 * x.2 + 30) := by
  sep_enter ⟨cs, s1⟩ with hlen h0 hw hcnt
  obtain ⟨cs', rfl⟩ : ∃ cs', cs = 0 :: cs' := by
    cases cs with
    | nil => simp at hlen
    | cons a l => exact ⟨l, by simp at h0; rw [h0]⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
  sep_step; sep_step
  have h0' : 0 :: cs' = 0 :: (List.replicate 0 0 ++ cs'.drop 0) := by simp
  rw [h0']
  sep_for (fun i (st : ℕ × ℕ × ℕ) => ⟨[cntP, s1, st.1, st.2.1, i, st.2.2],
      i ≤ s1 ∧ st.1 ≤ i ∧ st.2.1 = (0 :: cs').getD st.1 0 ∧
        ∀ d, 1 ≤ d → d ≤ i → (0 :: cs').getD d 0 ≤ st.2.1,
      30 * (s1 - i) + 10,
      [Assn.list cntP (0 :: (List.replicate i 0 ++ cs'.drop i))]⟩) with ⟨best0, bc0, c0⟩
  · have hi := hinv
    have hmax := hinv_3
    have hget : (0 :: (List.replicate i 0 ++ cs'.drop i))[i + 1]'(by simp; wr_omega) = cs'[i] := by
      simp [List.getElem_append_right, List.getElem_drop]
    have hgi : (0 :: cs').getD (i + 1) 0 = cs'[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < cs'.length by wr_omega)]
    have hset : (0 :: (List.replicate i 0 ++ cs'.drop i)).set (i + 1) 0 =
        0 :: (List.replicate (i + 1) 0 ++ cs'.drop (i + 1)) := by
      rw [List.set_cons_succ, List.set_append_right _ _ (by simp),
        List.length_replicate, Nat.sub_self, List.drop_eq_getElem_cons (by wr_omega),
        List.set_cons_zero, List.replicate_succ', List.append_assoc]
      rfl
    sep_step; rw [hget] at hc; subst hc
    sep_step
    rw [hset]
    sep_step
    · have hnew : ∀ d, 1 ≤ d → d ≤ i + 1 → (0 :: cs').getD d 0 ≤ cs'[i] := by
        intro d hd1 hd2
        rcases Nat.lt_or_ge d (i + 1) with h | h
        · have := hmax d hd1 (by wr_omega); wr_omega
        · rw [show d = i + 1 by wr_omega, hgi]
      sep_run
    · have hnew : ∀ d, 1 ≤ d → d ≤ i + 1 → (0 :: cs').getD d 0 ≤ bc0 := by
        intro d hd1 hd2
        rcases Nat.lt_or_ge d (i + 1) with h | h
        · exact hmax d hd1 (by wr_omega)
        · rw [show d = i + 1 by wr_omega, hgi]; wr_omega
      sep_run
  · have hi := hinv
    have hmax := hinv_3
    have hfin : 0 :: (List.replicate s1 0 ++ cs'.drop s1) = List.replicate (s1 + 1) 0 := by
      rw [List.drop_of_length_le (by wr_omega), List.append_nil, List.replicate_succ]
    rw [hfin]
    sep_run

/-! ## Keeping one key -/

wram_def lcFilter (nextP : ℕ) (descP, cP, cLen, t, s1, d) {
  j := 0
  for i in 0 .. cLen {
    e := mem[cP + i]
    k := nextP(descP, e, t, s1)
    if k == d {
      mem[cP + j] := e
      j := j + 1
    }
  }
  return j
}

/-- `lcFilter` keeps, at the start of the array at `cP`, the hyperedges of `C` with key `d`, in
order, and returns their number. The cells after them keep their old values. -/
@[expose] def lcFilterSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (L, S, vm, C, rest, t, s1, d) args => ⨆ (cP : ℕ),
    ⌜args = [L.descP, cP, C.length, t, s1, d] ∧ S.Valid ∧ vm.length = S.capV ∧
      (∀ e ∈ C, e ∈ S.toHGraph.edges) ∧ C.length + 1 < 2 ^ w ∧
      L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
      L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
      L.eiNextP + S.capI < 2 ^ w⌝ *
    hgAssn L { S with vMark := vm } * Assn.list cP (C ++ rest)
  post := fun (L, S, vm, C, rest, t, s1, d) args r => ⨆ (cP : ℕ),
    ⌜args = [L.descP, cP, C.length, t, s1, d] ∧
      r = (C.filter fun e => lcKey S vm t s1 e = d).length⌝ *
    hgAssn L { S with vMark := vm } *
    Assn.list cP ((C.filter fun e => lcKey S vm t s1 e = d) ++ (C ++ rest).drop r)

theorem lcFilter_meets {w : ℕ} {p : Program} {f nextP : ℕ}
    (hp : p.procs[f]? = some (lcFilter nextP))
    (hnext : Meets w p nextP ((lcNextSpec w).withCost fun x _ =>
      60 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 80)) :
    Meets w p f ((lcFilterSpec w).withCost fun x _ =>
      lcWork x.2.1.toHGraph x.2.2.2.1 120 + 30) := by
  sep_enter ⟨L, S, vm, C, rest, t, s1, d⟩ with hV hlenM hC hw hdesc hvM heH hiV heiN
  sep_step
  have hz : C ++ rest =
      (C.take 0).filter (fun e => lcKey S vm t s1 e = d) ++ (C ++ rest).drop 0 := by
    simp
  rw [hz]
  sep_for (fun i (st : ℕ × ℕ × ℕ) => ⟨[L.descP, cP, C.length, t, s1, d, st.1, i, st.2.1,
      st.2.2],
      i ≤ C.length ∧ st.1 = ((C.take i).filter fun e => lcKey S vm t s1 e = d).length,
      lcWork S.toHGraph (C.drop i) 110 + 10,
      [hgAssn L { S with vMark := vm },
        Assn.list cP (((C.take i).filter fun e => lcKey S vm t s1 e = d) ++
          (C ++ rest).drop st.1)]⟩) with ⟨j, e0, k0⟩
  · have hi := hinv
    have hj := hinv_1
    have hmem : C[i] ∈ C := List.getElem_mem hhi
    have hdrop : C.drop i = C[i] :: C.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have hcost : lcWork S.toHGraph (C.drop i) 110 =
        60 * (S.toHGraph.inc C[i]).card + 110 + lcWork S.toHGraph (C.drop (i + 1)) 110 := by
      rw [hdrop, lcWork_cons]
    have hCi := hC _ hmem
    have htake : C.take (i + 1) = C.take i ++ [C[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
    have hjle : j ≤ i := by
      rw [hj]; exact (List.length_filter_le _ _).trans (by simp only [List.length_take]; wr_omega)
    wr_set F := (C.take i).filter fun e => lcKey S vm t s1 e = d with hF
    have hFl : F.length = j := hj.symm
    have hget : (F ++ (C ++ rest).drop j)[i]'(by simp; wr_omega) = C[i] := by
      have h1 : (F ++ (C ++ rest).drop j)[i]? = (C ++ rest)[i]? := by
        rw [List.getElem?_append_right (by wr_omega), List.getElem?_drop, hFl,
          show j + (i - j) = i by wr_omega]
      have h2 : (C ++ rest)[i]? = some C[i] := by
        rw [List.getElem?_append_left hhi, List.getElem?_eq_getElem hhi]
      have h3 := List.getElem?_eq_getElem (l := F ++ (C ++ rest).drop j) (i := i)
        (by simp; wr_omega)
      rw [h1, h2] at h3
      exact (Option.some_inj.mp h3).symm
    sep_step; rw [hget] at he; subst he
    sep_step from (L, S, vm, C[i], t, s1)
    have hk' : k = lcKey S vm t s1 C[i] := hk
    subst hk'
    sep_step
    · have hset : (F ++ (C ++ rest).drop j).set j C[i] =
          (F ++ [C[i]]) ++ (C ++ rest).drop (j + 1) := by
        rw [List.set_append_right _ _ (by wr_omega), hFl, Nat.sub_self,
          List.drop_eq_getElem_cons (by simp; wr_omega), List.set_cons_zero, List.append_assoc]
        rfl
      have hFn : (C.take (i + 1)).filter (fun e => lcKey S vm t s1 e = d) = F ++ [C[i]] := by
        rw [htake, List.filter_append, List.filter_singleton, decide_eq_true hcond,
          Bool.cond_true]
      sep_step
      rw [hset]
      sep_step
      all_goals (try rw [hFn])
      all_goals first | wr_omega | simp [hFl]
    · have hFn : (C.take (i + 1)).filter (fun e => lcKey S vm t s1 e = d) = F := by
        rw [htake, List.filter_append, List.filter_singleton, decide_eq_false hcond,
          Bool.cond_false, List.append_nil]
      sep_run
      all_goals (try rw [hFn])
      all_goals wr_omega
  · have hi := hinv
    have hj := hinv_1
    rw [List.take_of_length_le (by wr_omega)] at hj ⊢
    subst hj
    sep_run
  all_goals first
    | (simp; done)
    | (have h2 := lcWork_add S.toHGraph C 110 10
       simp only [List.drop_zero, show (120 : ℕ) = 110 + 10 from rfl, h2]
       wr_omega)

end MinorDecomp
