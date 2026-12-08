module

public import MinorDecomp.Folio.CliqueGroupAlgo
public import MinorDecomp.Folio.FewerNamesAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Clique-Model Branch Grouping (`CliqueGroupBranchesAlgo`)

Completes the Word-RAM clique-grouping module for Lemma 14.1 (`CliqueGroupAlgo.lean` provided
`dedupVertsStep`, `dedupGroupModel`, and `groupCliqueEdgesProg`):

1. `dedupOneListProg` / `dedupOneList_meets`: deduplicates one encoded branch list `encList vs`
   into `brVertsOut` using a 0/1 `seen` array of length `n`.
2. `groupCliqueOneGroupProg` / `groupCliqueOneGroup_meets`: groups `a` consecutive branches from
   `encLists M.branch` into one deduplicated branch of `dedupGroupModel jN h a g M`.
3. `groupCliqueBranchesProg` / `groupCliqueBranches_meets`: builds `offsets g` and `targets g`
   of `(dedupGroupModel jN h a g M).branch` in `O(jN + (encLists M.branch).length + g)` steps
   and returns `ePtr = mPtr + (encLists M.branch).length`.
4. `groupCliqueProg` / `groupClique_meets`: composes `groupCliqueBranchesProg` and
   `groupCliqueEdgesProg` to produce `minorModelAssn brOffOut brVertsOut clEdgesOut g M'` for
   `M' = dedupGroupModel jN h a g M`.
5. `cliqueGroupMod` / `cliqueGroupMod_noRand`: deterministic linkable `Module String`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure `seenOnes` and `dedupVertsStep` helpers -/

/-- Number of nonzero entries in `seen`. -/
def seenOnes (seen : List ℕ) : ℕ :=
  seen.countP (· != 0)

private lemma seenOnes_le_length (seen : List ℕ) : seenOnes seen ≤ seen.length :=
  List.countP_le_length

private lemma seenOnes_replicate_zero (n : ℕ) : seenOnes (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n _ => simp [seenOnes, List.replicate_succ]

private lemma seenOnes_set_zero_to_one {seen : List ℕ} {v : ℕ} (hv : v < seen.length)
    (h0 : seen.getD v 1 = 0) :
    seenOnes (seen.set v 1) = seenOnes seen + 1 ∧ seenOnes seen < seen.length := by
  induction seen generalizing v with
  | nil => simp at hv
  | cons x xs ih =>
    cases v with
    | zero =>
      simp only [List.getD_cons_zero] at h0
      subst h0
      have hle := seenOnes_le_length xs
      simp only [seenOnes, List.set_cons_zero, List.countP_cons, List.length_cons,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
        one_ne_zero, not_false_eq_true]
      unfold seenOnes at hle
      exact ⟨trivial, by wr_omega⟩
    | succ v =>
      simp only [List.length_cons] at hv
      simp only [List.getD_cons_succ] at h0
      obtain ⟨h1, h2⟩ := ih (v := v) (by wr_omega) h0
      simp only [seenOnes, List.set_cons_succ, List.countP_cons, List.length_cons] at h1 h2 ⊢
      split_ifs <;> wr_omega

lemma dedupVertsStep_seenOnes {seen vs : List ℕ} (hvs : ∀ v ∈ vs, v < seen.length) :
    seenOnes (dedupVertsStep seen vs).1 = seenOnes seen + (dedupVertsStep seen vs).2.length := by
  induction vs generalizing seen with
  | nil => simp [dedupVertsStep]
  | cons v vs ih =>
    have hv : v < seen.length := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ u ∈ vs, u < seen.length := fun u hu => hvs u (List.mem_cons_of_mem v hu)
    unfold dedupVertsStep
    split_ifs with h0
    · obtain ⟨hset, _⟩ := seenOnes_set_zero_to_one hv h0
      have hih := ih (seen := seen.set v 1) (fun u hu => by rw [List.length_set]; exact hvs' u hu)
      simp only [List.length_cons]; rw [hih, hset]; wr_omega
    · exact ih hvs'

lemma dedupVertsStep_eq_of_eq_on {seen₁ seen₂ vs : List ℕ}
    (hlen : seen₁.length = seen₂.length)
    (heq : ∀ v ∈ vs, seen₁.getD v 1 = seen₂.getD v 1) :
    (dedupVertsStep seen₁ vs).2 = (dedupVertsStep seen₂ vs).2 := by
  induction vs generalizing seen₁ seen₂ with
  | nil => rfl
  | cons v vs ih =>
    have hv := heq v (List.mem_cons_self ..)
    unfold dedupVertsStep
    rw [hv]
    split_ifs with h0
    · dsimp only; congr 1
      apply ih (by simp [hlen])
      intro u hu
      by_cases huv : u = v
      · subst huv
        by_cases hlt : u < seen₁.length
        · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getD_eq_getElem _ _ (by simp [← hlen, hlt]),
            List.getElem_set_self, List.getElem_set_self]
        · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by simp [← hlen]; wr_omega)]
      · by_cases hlt : u < seen₁.length
        · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getD_eq_getElem _ _ (by simp [← hlen, hlt]),
            List.getElem_set_ne (Ne.symm huv), List.getElem_set_ne (Ne.symm huv),
            ← List.getD_eq_getElem _ 1 hlt, ← List.getD_eq_getElem _ 1 (by wr_omega)]
          exact heq u (List.mem_cons_of_mem v hu)
        · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by simp [← hlen]; wr_omega)]
    · exact ih hlen (fun u hu => heq u (List.mem_cons_of_mem v hu))

/-! ## Section 2: `dedupOneListProg` -/

/-- Deduplicates `encList vs` at `bPtr` against `seenBuf[0..n-1]`, appending unseen vertices to
`brVertsOut` starting at `outPos` and returning the updated `outPos`. -/
wram_def dedupOneListProg (bPtr, brVertsOut, outPos, seenBuf) {
  len := mem[bPtr]
  t := 0
  while t < len {
    v := mem[bPtr + 1 + t]
    s := mem[seenBuf + v]
    if s == 0 {
      mem[seenBuf + v] := 1
      mem[brVertsOut + outPos] := v
      outPos := outPos + 1
    } else {
      skip
    }
    t := t + 1
  }
  return outPos
}

def dedupOneListSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (vs, seen, pref) args => ⨆ (bPtr : ℕ) (brVertsOut : ℕ) (seenBuf : ℕ),
    ⌜args = [bPtr, brVertsOut, pref.length, seenBuf] ∧
      (∀ v ∈ vs, v < seen.length) ∧
      seenOnes seen = pref.length ∧
      bPtr + (encList vs).length < 2 ^ w ∧
      brVertsOut + seen.length < 2 ^ w ∧
      seenBuf + seen.length < 2 ^ w ∧
      vs.length + 2 < 2 ^ w ∧ seen.length + 2 < 2 ^ w⌝ *
    Assn.list bPtr (encList vs) *
    Assn.list brVertsOut pref *
    Assn.block (brVertsOut + pref.length) (seen.length - pref.length) *
    Assn.list seenBuf seen
  post := fun (vs, seen, pref) args outEnd => ⨆ (bPtr : ℕ) (brVertsOut : ℕ) (seenBuf : ℕ),
    let res := dedupVertsStep seen vs
    ⌜args = [bPtr, brVertsOut, pref.length, seenBuf] ∧
      outEnd = pref.length + res.2.length⌝ *
    Assn.list bPtr (encList vs) *
    Assn.list brVertsOut (pref ++ res.2) *
    Assn.block (brVertsOut + (pref ++ res.2).length) (seen.length - (pref ++ res.2).length) *
    Assn.list seenBuf res.1

def dedupOneListCost (len : ℕ) : ℕ := 65 * len + 45

theorem dedupOneList_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dedupOneListProg) :
    Meets w prog f ((dedupOneListSpec w).withCost fun x _ => dedupOneListCost x.1.length) := by
  sep_enter ⟨vs, seen, pref⟩ with hvs hones hbW hbvW hsW hlenW hnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList vs).length = 1 + vs.length := by simp [encList]; wr_omega
  sep_step -- len := mem[bPtr]
  have hlen_eq : len = vs.length := by rw [‹len = _›]; rfl
  subst hlen_eq
  sep_step -- t := 0
  refine se_unpack_block
    (pre := [Assn.list bPtr (encList vs), Assn.list brVertsOut pref])
    (post := [Assn.list seenBuf seen]) fun rem0 hrem0 => ?_
  -- initial remaining buffer length at `t = 0`
  have hrem0_init : rem0.length = seen.length - (pref.length + (dedupVertsStep seen (List.take 0 vs)).2.length) := by
    simpa [dedupVertsStep] using hrem0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List ℕ) =>
      let t := st.1; let v_ := st.2.1; let s_ := st.2.2.1; let rem := st.2.2.2
      let r := dedupVertsStep seen (vs.take t)
      ⟨[bPtr, brVertsOut, pref.length + r.2.length, seenBuf, vs.length, t, v_, s_],
       t ≤ vs.length ∧ rem.length = seen.length - (pref.length + r.2.length),
       60 * (vs.length - t) + 20,
       [Assn.list bPtr (encList vs),
        Assn.list brVertsOut (pref ++ r.2),
        Assn.list (brVertsOut + (pref.length + r.2.length)) rem,
        Assn.list seenBuf r.1]⟩)
    (fun st => vs.length - st.1)
    from (0, 0, 0, rem0)
    with ⟨t, v_, s_, rem⟩
  · have ht : t < vs.length := by wr_omega
    wr_set r := dedupVertsStep seen (vs.take t)
    have htake_lt : ∀ x ∈ vs.take t, x < seen.length := fun x hx => hvs x (List.mem_of_mem_take hx)
    have hr1_len : r.1.length = seen.length := dedupVertsStep_length seen (vs.take t)
    have hr_ones : seenOnes r.1 = pref.length + r.2.length := by
      rw [dedupVertsStep_seenOnes htake_lt, hones]
    have hv_val : (encList vs)[t + 1]'(by wr_omega) = vs[t]'ht := by
      simp [encList]
    have hv_lt : vs[t]'ht < seen.length := hvs _ (List.getElem_mem ht)
    have hstep_eq : dedupVertsStep seen (vs.take (t + 1)) =
        let r2 := dedupVertsStep r.1 [vs[t]'ht]
        (r2.1, r.2 ++ r2.2) := by
      rw [List.take_succ_eq_append_getElem ht, dedupVertsStep_append]
    sep_step -- v := mem[bPtr + 1 + t]
    have hv_eq : v = vs[t]'ht := by rw [‹v = _›]; exact hv_val
    subst hv_eq
    sep_step -- s := mem[seenBuf + v]
    have hs_eq : s = r.1.getD (vs[t]'ht) 1 := by
      rw [‹s = _›, List.getD_eq_getElem _ _ (by wr_omega)]
    sep_step -- if s == 0
    · have h0 : r.1.getD (vs[t]'ht) 1 = 0 := by wr_omega
      obtain ⟨hset_ones, hones_lt⟩ := seenOnes_set_zero_to_one (by wr_omega : vs[t]'ht < r.1.length) h0
      rcases rem with _ | ⟨x0, rem'⟩
      · simp at hinv_1; wr_omega
      have hrem'_len : rem'.length = seen.length - (pref.length + r.2.length + 1) := by
        simp only [List.length_cons] at hinv_1; wr_omega
      sep_step -- seq_assoc
      sep_step -- mem[seenBuf + v] := 1
      sep_step -- seq_assoc
      sep_step -- mem[brVertsOut + outPos] := v
      sep_step -- outPos := outPos + 1
      have hnext : dedupVertsStep seen (vs.take (t + 1)) = (r.1.set (vs[t]'ht) 1, r.2 ++ [vs[t]'ht]) := by
        have h1 : dedupVertsStep r.1 [vs[t]'ht] = (r.1.set (vs[t]'ht) 1, [vs[t]'ht]) := by
          unfold dedupVertsStep; simp only [h0, ↓reduceIte]; rfl
        rw [hstep_eq, h1]
      sep_apply (show Assn.list brVertsOut (pref ++ r.2) *
          Assn.list (brVertsOut + (pref.length + r.2.length)) ((x0 :: rem').set 0 (vs[t]'ht)) =
          Assn.list brVertsOut (pref ++ (dedupVertsStep seen (vs.take (t + 1))).2) *
          Assn.list (brVertsOut + (pref.length + (dedupVertsStep seen (vs.take (t + 1))).2.length)) rem' by
        simp only [List.set_cons_zero, Assn.list_cons, hnext, List.length_append, List.length_singleton]
        rw [← List.append_assoc, Assn.list_append (l₁ := pref ++ r.2) (l₂ := [vs[t]'ht]),
          Assn.list_singleton, List.length_append, mul_assoc]
        congr 2)
      sep_apply (show Assn.list seenBuf (r.1.set (vs[t]'ht) 1) =
          Assn.list seenBuf (dedupVertsStep seen (vs.take (t + 1))).1 by rw [hnext])
      have hlen_next : pref.length + r.2.length + 1 = pref.length + (dedupVertsStep seen (vs.take (t + 1))).2.length := by
        rw [hnext]; simp; wr_omega
      sep_step -- t := t + 1
      all_goals try wr_omega
    · have hne0 : r.1.getD (vs[t]'ht) 1 ≠ 0 := by wr_omega
      have h1 : dedupVertsStep r.1 [vs[t]'ht] = (r.1, []) := by
        unfold dedupVertsStep; simp only [hne0, ↓reduceIte]; rfl
      have hnext : dedupVertsStep seen (vs.take (t + 1)) = r := by
        rw [hstep_eq, h1]; dsimp only; rw [List.append_nil]
      sep_step -- skip
      sep_apply (show Assn.list brVertsOut (pref ++ r.2) =
          Assn.list brVertsOut (pref ++ (dedupVertsStep seen (vs.take (t + 1))).2) by rw [hnext])
      sep_apply (show Assn.list (brVertsOut + (pref.length + r.2.length)) rem =
          Assn.list (brVertsOut + (pref.length + (dedupVertsStep seen (vs.take (t + 1))).2.length)) rem by rw [hnext])
      sep_apply (show Assn.list seenBuf r.1 =
          Assn.list seenBuf (dedupVertsStep seen (vs.take (t + 1))).1 by rw [hnext])
      have hlen_next : pref.length + r.2.length = pref.length + (dedupVertsStep seen (vs.take (t + 1))).2.length := by
        rw [hnext]
      sep_step -- t := t + 1
      all_goals try wr_omega
  · have hteq : t = vs.length := by wr_omega
    subst hteq
    simp only [List.take_length]
    sep_apply (show Assn.list (brVertsOut + (pref.length + (dedupVertsStep seen vs).2.length)) rem ≤
        Assn.block (brVertsOut + (pref ++ (dedupVertsStep seen vs).2).length)
          (seen.length - (pref ++ (dedupVertsStep seen vs).2).length) by
      rw [List.length_append]; exact Assn.list_le_block (by simp [List.take_length] at hinv_1; exact hinv_1))
    sep_step -- return outPos
  · simp [dedupVertsStep]
  · simp only [List.take_zero, dedupVertsStep, List.length_nil, Nat.add_zero]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by clear hlen; unfold dedupOneListCost; push_cast; wr_omega))

/-! ## Section 3: `groupCliqueOneGroupProg` and `groupCliqueBranchesProg` -/

/-- Processes `a` consecutive branch lists from `encLists M.branch` starting at `mem[posCell]`,
appending their deduplicated vertices to `brVertsOut` from `outPos`, updating `mem[posCell]`, and
returning the new `outPos`. -/
wram_def groupCliqueOneGroupProg (dedupP : ℕ) (a, posCell, brVertsOut, outPos, seenBuf) {
  pos := mem[posCell]
  r := 0
  while r < a {
    outPos := dedupP(pos, brVertsOut, outPos, seenBuf)
    len := mem[pos]
    pos := pos + 1 + len
    r := r + 1
  }
  mem[posCell] := pos
  return outPos
}

def groupCliqueOneGroupSpec (w : ℕ) : Spec (List (List ℕ) × ℕ × List ℕ × List ℕ) where
  pre := fun (ls, basePos, seen, pref) args => ⨆ (posCell : ℕ) (brVertsOut : ℕ) (seenBuf : ℕ),
    ⌜args = [ls.length, posCell, brVertsOut, pref.length, seenBuf] ∧
      (∀ l ∈ ls, ∀ v ∈ l, v < seen.length) ∧
      seenOnes seen = pref.length ∧
      posCell + 1 < 2 ^ w ∧
      basePos + (ls.flatMap encList).length < 2 ^ w ∧
      brVertsOut + seen.length < 2 ^ w ∧
      seenBuf + seen.length < 2 ^ w ∧
      ls.length + 2 < 2 ^ w ∧
      (ls.flatMap encList).length + 2 < 2 ^ w ∧
      seen.length + 2 < 2 ^ w⌝ *
    (posCell ↦ basePos) *
    Assn.list basePos (ls.flatMap encList) *
    Assn.list brVertsOut pref *
    Assn.block (brVertsOut + pref.length) (seen.length - pref.length) *
    Assn.list seenBuf seen
  post := fun (ls, basePos, seen, pref) args outEnd => ⨆ (posCell : ℕ) (brVertsOut : ℕ) (seenBuf : ℕ),
    let res := dedupVertsStep seen ls.flatten
    ⌜args = [ls.length, posCell, brVertsOut, pref.length, seenBuf] ∧
      outEnd = pref.length + res.2.length⌝ *
    (posCell ↦ (basePos + (ls.flatMap encList).length)) *
    Assn.list basePos (ls.flatMap encList) *
    Assn.list brVertsOut (pref ++ res.2) *
    Assn.block (brVertsOut + (pref ++ res.2).length) (seen.length - (pref ++ res.2).length) *
    Assn.list seenBuf res.1

def groupCliqueOneGroupCost (ls : List (List ℕ)) : ℕ :=
  (ls.map fun l => dedupOneListCost l.length + 50).sum + 80

theorem groupCliqueOneGroup_meets {w : ℕ} {prog : Program} {f dedupP : ℕ}
    (hp : prog.procs[f]? = some (groupCliqueOneGroupProg dedupP))
    (hdedup : Meets w prog dedupP ((dedupOneListSpec w).withCost fun x _ => dedupOneListCost x.1.length)) :
    Meets w prog f ((groupCliqueOneGroupSpec w).withCost fun x _ => groupCliqueOneGroupCost x.1) := by
  sep_enter ⟨ls, basePos, seen, pref⟩ with hvs hones hpcW hbpW hbvW hsW hlsW hfmW hnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- pos := mem[posCell]
  sep_step -- r := 0
  sep_while
    (fun (st : ℕ × ℕ) =>
      let r := st.1; let len_ := st.2
      let res := dedupVertsStep seen (ls.take r).flatten
      ⟨[ls.length, posCell, brVertsOut, pref.length + res.2.length, seenBuf,
        basePos + ((ls.take r).flatMap encList).length, r, len_],
       r ≤ ls.length,
       ((ls.drop r).map fun l => dedupOneListCost l.length + 50).sum + 30,
       [posCell ↦ basePos,
        Assn.list basePos (ls.flatMap encList),
        Assn.list brVertsOut (pref ++ res.2),
        Assn.block (brVertsOut + (pref ++ res.2).length) (seen.length - (pref ++ res.2).length),
        Assn.list seenBuf res.1]⟩)
    (fun st => ls.length - st.1)
    from (0, 0)
    with ⟨r, len_⟩
  · have hr : r < ls.length := by wr_omega
    wr_set cur := ls[r]'hr
    wr_set res := dedupVertsStep seen (ls.take r).flatten
    have hsplit_ls : ls = ls.take r ++ [cur] ++ ls.drop (r + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hr, List.take_append_drop]
    wr_set fmPre := (ls.take r).flatMap encList
    wr_set fmSuf := (ls.drop (r + 1)).flatMap encList
    have hfm_eq : ls.flatMap encList = fmPre ++ encList cur ++ fmSuf := by
      conv_lhs => rw [hsplit_ls, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    have hfm_split : Assn.list basePos (ls.flatMap encList) =
        Assn.list basePos fmPre *
        Assn.list (basePos + fmPre.length) (encList cur) *
        Assn.list (basePos + fmPre.length + (encList cur).length) fmSuf := by
      rw [hfm_eq, Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]
    have hfm_len : (ls.flatMap encList).length = fmPre.length + (encList cur).length + fmSuf.length := by
      rw [hfm_eq, List.length_append, List.length_append]
    have htake_lt : ∀ x ∈ (ls.take r).flatten, x < seen.length := fun x hx => by
      obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
      exact hvs l (List.mem_of_mem_take hl) x hxl
    have hres_len : res.1.length = seen.length := dedupVertsStep_length seen (ls.take r).flatten
    have hres_ones : seenOnes res.1 = (pref ++ res.2).length := by
      rw [dedupVertsStep_seenOnes htake_lt, hones, List.length_append]
    have hcur_lt : ∀ v ∈ cur, v < res.1.length := fun v hv => by
      rw [hres_len]; exact hvs cur (List.getElem_mem hr) v hv
    have hcur_enc_len : (encList cur).length = 1 + cur.length := by simp [encList]; wr_omega
    sep_apply hfm_split
    sep_step from (cur, res.1, pref ++ res.2) -- outPos := dedupP(...)
    sep_step -- len := mem[pos]
    have hlen_eq : len = cur.length := by rw [‹len = _›]; rfl
    subst hlen_eq
    sep_step -- pos := pos + 1 + len
    sep_apply hfm_split.symm
    have hnext_fm : ((ls.take (r + 1)).flatMap encList).length = fmPre.length + (encList cur).length := by
      rw [List.take_succ_eq_append_getElem hr, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have hnext_res : dedupVertsStep seen (ls.take (r + 1)).flatten =
        ((dedupVertsStep res.1 cur).1, res.2 ++ (dedupVertsStep res.1 cur).2) := by
      rw [List.take_succ_eq_append_getElem hr, List.flatten_append, List.flatten_singleton, dedupVertsStep_append]
    sep_apply (show Assn.list brVertsOut ((pref ++ res.2) ++ (dedupVertsStep res.1 cur).2) =
        Assn.list brVertsOut (pref ++ (dedupVertsStep seen (ls.take (r + 1)).flatten).2) by
      rw [hnext_res, List.append_assoc])
    sep_apply (show Assn.block (brVertsOut + ((pref ++ res.2) ++ (dedupVertsStep res.1 cur).2).length)
          (res.1.length - ((pref ++ res.2) ++ (dedupVertsStep res.1 cur).2).length) =
        Assn.block (brVertsOut + (pref ++ (dedupVertsStep seen (ls.take (r + 1)).flatten).2).length)
          (seen.length - (pref ++ (dedupVertsStep seen (ls.take (r + 1)).flatten).2).length) by
      rw [hnext_res, hres_len, List.append_assoc])
    sep_apply (show Assn.list seenBuf (dedupVertsStep res.1 cur).1 =
        Assn.list seenBuf (dedupVertsStep seen (ls.take (r + 1)).flatten).1 by rw [hnext_res])
    have hout_eq_next : pref.length + res.2.length + (dedupVertsStep res.1 cur).2.length =
        pref.length + (dedupVertsStep seen (ls.take (r + 1)).flatten).2.length := by
      rw [hnext_res]; simp; wr_omega
    sep_step -- r := r + 1
    · have hd : ((ls.drop r).map fun l => dedupOneListCost l.length + 50).sum =
          dedupOneListCost cur.length + 50 + ((ls.drop (r + 1)).map fun l => dedupOneListCost l.length + 50).sum := by
        rw [List.drop_eq_getElem_cons hr, List.map_cons, List.sum_cons]
      have hdZ : (((ls.drop r).map fun l => dedupOneListCost l.length + 50).sum : ℤ) =
          (dedupOneListCost cur.length : ℤ) + 50 +
          (((ls.drop (r + 1)).map fun l => dedupOneListCost l.length + 50).sum : ℤ) := by exact_mod_cast hd
      push_cast at hdZ ⊢; wr_linarith
  · have hreq : r = ls.length := by wr_omega
    subst hreq
    simp only [List.take_length]
    sep_step -- mem[posCell] := pos
    sep_step -- return outPos
  · simp only [List.take_zero, List.flatten_nil, dedupVertsStep, List.append_nil]
  · simp only [List.drop_zero, groupCliqueOneGroupCost, List.take_zero, List.flatten_nil,
      dedupVertsStep, List.append_nil]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by push_cast; wr_linarith))

/-- Groups `g` blocks of `a` branches of `M.branch` (`encLists M.branch` at `mPtr`) into
`brOffOut[0..g]` and `brVertsOut` for `dedupGroupModel jN h a g M`, returning
`mPtr + (encLists M.branch).length`. -/
wram_def groupCliqueBranchesProg (fillP oneGroupP : ℕ)
    (h, a, g, jN, mPtr, brOffOut, brVertsOut, seenBuf, posCell) {
  x := fillP(seenBuf, jN, 0)
  mem[posCell] := mPtr + 1
  out := 0
  q := 0
  while q < g {
    mem[brOffOut + q] := out
    out := oneGroupP(a, posCell, brVertsOut, out, seenBuf)
    q := q + 1
  }
  mem[brOffOut + g] := out
  pos := mem[posCell]
  idx := g * a
  while idx < h {
    len := mem[pos]
    pos := pos + 1 + len
    idx := idx + 1
  }
  return pos
}

def groupCliqueBranchesSpec (w : ℕ) : Spec (Graph × ℕ × ℕ × ℕ × MinorModel) where
  pre := fun (J, h, a, g, M) args => ⨆ (mPtr : ℕ) (brOffOut : ℕ) (brVertsOut : ℕ)
      (seenBuf : ℕ) (posCell : ℕ),
    ⌜args = [h, a, g, J.n, mPtr, brOffOut, brVertsOut, seenBuf, posCell] ∧
      1 ≤ a ∧ g * a ≤ h ∧ M.IsModel (completeGraph h) J ∧
      mPtr + (encLists M.branch).length < 2 ^ w ∧
      brOffOut + (g + 1) < 2 ^ w ∧
      brVertsOut + J.n < 2 ^ w ∧
      seenBuf + J.n < 2 ^ w ∧
      posCell + 1 < 2 ^ w ∧
      (encLists M.branch).length + 2 < 2 ^ w ∧
      h + 2 < 2 ^ w ∧ J.n + 2 < 2 ^ w⌝ *
    Assn.list mPtr (encLists M.branch) *
    Assn.block brOffOut (g + 1) *
    Assn.block brVertsOut J.n *
    Assn.block seenBuf J.n *
    Assn.block posCell 1
  post := fun (J, h, a, g, M) args ePtr => ⨆ (mPtr : ℕ) (brOffOut : ℕ) (brVertsOut : ℕ)
      (seenBuf : ℕ) (posCell : ℕ),
    let M' := dedupGroupModel J.n h a g M
    ⌜args = [h, a, g, J.n, mPtr, brOffOut, brVertsOut, seenBuf, posCell] ∧
      ePtr = mPtr + (encLists M.branch).length ∧
      start (fun i => M'.branch.getD i []) g ≤ J.n⌝ *
    Assn.list mPtr (encLists M.branch) *
    Assn.list brOffOut (offsets g fun i => M'.branch.getD i []) *
    Assn.list brVertsOut (targets g fun i => M'.branch.getD i []) *
    Assn.block (brVertsOut + start (fun i => M'.branch.getD i []) g)
      (J.n - start (fun i => M'.branch.getD i []) g) *
    Assn.block seenBuf J.n *
    Assn.block posCell 1

def groupCliqueBranchesCost (jN h brEncLen : ℕ) : ℕ :=
  20 * jN + 120 * brEncLen + 220 * h + 200

private lemma branch_slice_eq {M : MinorModel} {h a g q : ℕ}
    (hga : g * a ≤ h) (hMlen : M.branch.length = h) (hq : q < g) :
    (M.branch.drop (q * a)).take a = (List.range a).map fun r => M.branch.getD (q * a + r) [] := by
  have hqa : (q + 1) * a ≤ h := by
    have := Nat.mul_le_mul_right a (show q + 1 ≤ g by wr_omega); wr_omega
  have hqa' : q * a + a ≤ M.branch.length := by rw [hMlen]; rw [Nat.add_mul, Nat.one_mul] at hqa; wr_omega
  apply List.ext_getElem (by simp; wr_omega)
  intro r hr _
  have hr' : r < a := by simp at hr; wr_omega
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by wr_omega)]

private lemma encLists_take_flatMap_eq (ls : List (List ℕ)) (k : ℕ) :
    1 + ((ls.take k).flatMap encList).length = encListsPrefixLen ls k := by
  simp [encListsPrefixLen, encList]

private lemma sum_dedupOneListCost_le (ls : List (List ℕ)) :
    (ls.map fun l => dedupOneListCost l.length + 50).sum ≤
      100 * (ls.flatMap encList).length := by
  induction ls with
  | nil => simp
  | cons l t ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, encList,
      List.length_cons, Nat.mul_add]
    have h1 : dedupOneListCost l.length + 50 ≤ 100 * (l.length + 1) := by unfold dedupOneListCost; wr_omega
    wr_omega

theorem groupCliqueBranches_meets {w : ℕ} {prog : Program} {f fillP oneGroupP : ℕ}
    (hp : prog.procs[f]? = some (groupCliqueBranchesProg fillP oneGroupP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hone : Meets w prog oneGroupP ((groupCliqueOneGroupSpec w).withCost fun x _ => groupCliqueOneGroupCost x.1)) :
    Meets w prog f ((groupCliqueBranchesSpec w).withCost fun x _ =>
      groupCliqueBranchesCost x.1.n x.2.1 (encLists x.2.2.2.2.branch).length) := by
  sep_enter ⟨J, h, a, g, M⟩ with ha1 hga hM hmW hboW hbvW hsW hpcW hmLenW hhW hjNW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hmPtr1W : mPtr + 1 < 2 ^ w := by
    have : 1 ≤ (encLists M.branch).length := by simp [encLists]
    wr_omega
  have hMlen : M.branch.length = h := hM.1
  have hga_le_w : g * a < 2 ^ w := by wr_omega
  have hg_le_h : g ≤ h := by
    have := Nat.mul_le_mul_left g ha1; wr_omega
  wr_set M' := dedupGroupModel J.n h a g M
  wr_set brFn : ℕ → List ℕ := fun i => M'.branch.getD i []
  have hbr_lt : ∀ i < h, ∀ v ∈ M.branch.getD i [], v < J.n := fun i hi v hv => hM.2.2.1 i hi v hv
  have hbr_disj : ∀ i < h, ∀ j < h, i ≠ j → ∀ v ∈ M.branch.getD i [], v ∉ M.branch.getD j [] := by
    intro i hi j hj hij v hvi hvj
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 i hi j hj hij) hvi hvj
  refine se_unpack_block
    (pre := [Assn.list mPtr (encLists M.branch), Assn.block brOffOut (g + 1), Assn.block brVertsOut J.n])
    (post := [Assn.block posCell 1]) fun seen0 hseen0 => ?_
  sep_step from (seen0, 0) -- x := fillP(seenBuf, jN, 0)
  rw [hseen0]
  refine se_unpack_block
    (pre := [Assn.list mPtr (encLists M.branch), Assn.block brOffOut (g + 1), Assn.block brVertsOut J.n])
    (post := [Assn.list seenBuf (List.replicate J.n 0)]) fun pc0 hpc0 => ?_
  rcases pc0 with _ | ⟨xpc, _ | _⟩ <;> simp at hpc0
  simp only [Assn.list_singleton]
  sep_step -- mem[posCell] := mPtr + 1
  sep_step -- out := 0
  sep_step -- q := 0
  refine se_unpack_block
    (pre := [Assn.list mPtr (encLists M.branch)])
    (post := [Assn.block brVertsOut J.n, posCell ↦ mPtr + 1, Assn.list seenBuf (List.replicate J.n 0)]) fun off0 hoff0 => ?_
  have hbr_start_init : Assn.block brVertsOut J.n =
      Assn.list brVertsOut (targets 0 brFn) * Assn.block (brVertsOut + start brFn 0) (J.n - start brFn 0) := by
    simp [targets, start, Assn.list_nil]
  sep_apply hbr_start_init
  sep_apply (show (posCell ↦ (mPtr + 1)) = (posCell ↦ (mPtr + encListsPrefixLen M.branch (0 * a))) by
    simp [encListsPrefixLen])
  sep_while
    (fun (st : ℕ × List ℕ) =>
      let q := st.1; let offL := st.2
      let seenQ := (dedupVertsStep (List.replicate J.n 0) (M.branch.take (q * a)).flatten).1
      ⟨[h, a, g, J.n, mPtr, brOffOut, brVertsOut, seenBuf, posCell,
        0, start brFn q, q, 0, 0, 0],
       q ≤ g ∧ offL.length = g + 1 ∧ offL.take q = (offsets g brFn).take q ∧
         seenOnes seenQ = start brFn q ∧ start brFn q ≤ J.n,
       100 * ((M.branch.drop (q * a)).flatMap encList).length + 95 * (h - q * a) + 95 * (g - q) + 80,
       [Assn.list mPtr (encLists M.branch),
        Assn.list brOffOut offL,
        Assn.list brVertsOut (targets q brFn),
        Assn.block (brVertsOut + start brFn q) (J.n - start brFn q),
        Assn.list seenBuf seenQ,
        posCell ↦ (mPtr + encListsPrefixLen M.branch (q * a))]⟩)
    (fun st => g - st.1)
    from (0, off0)
    with ⟨q, offL⟩
  · have hq : q < g := by wr_omega
    have hqa_le : (q + 1) * a ≤ h := by
      have := Nat.mul_le_mul_right a (show q + 1 ≤ g by wr_omega); wr_omega
    have hqa_add : (q + 1) * a = q * a + a := by ring
    wr_set grp := (M.branch.drop (q * a)).take a
    wr_set seenQ := (dedupVertsStep (List.replicate J.n 0) (M.branch.take (q * a)).flatten).1
    have hgrp_len : grp.length = a := by simp [grp, hMlen]; wr_omega
    have hgrp_eq := branch_slice_eq hga hMlen hq
    have hgrp_lt : ∀ l ∈ grp, ∀ v ∈ l, v < seenQ.length := fun l hl v hv => by
      rw [dedupVertsStep_length, List.length_replicate]
      dsimp only [grp] at hl; rw [hgrp_eq, List.mem_map] at hl
      obtain ⟨r, hr, rfl⟩ := hl
      exact hbr_lt (q * a + r) (by have := List.mem_range.mp hr; wr_omega) v hv
    have hseenQ_len : seenQ.length = J.n := by rw [dedupVertsStep_length, List.length_replicate]
    have htake_lt : ∀ v ∈ (M.branch.take (q * a)).flatten, v < J.n := fun v hv => by
      obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hi' : i < q * a := by rw [List.length_take_of_le (by wr_omega)] at hi; exact hi
      have hge : (M.branch.take (q * a))[i]'hi = M.branch.getD i [] := by
        rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      rw [hge] at hvl; exact hbr_lt i (by wr_omega) v hvl
    have hseenQ_zero : ∀ v ∈ grp.flatten, seenQ.getD v 1 = (List.replicate J.n 0).getD v 1 := fun v hv => by
      have hv_lt : v < J.n := by
        obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hv
        have := hgrp_lt l hl v hvl; wr_omega
      have hrep0 : (List.replicate J.n 0).getD v 1 = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hv_lt]), List.getElem_replicate]
      rw [hrep0]
      have hspec := (dedupVertsStep_seen_and_mem (n := J.n) (seen := List.replicate J.n 0) List.length_replicate htake_lt).2.1 v hv_lt
      rw [hspec]; refine ⟨hrep0, fun hmem => ?_⟩
      obtain ⟨l1, hl1, hvl1⟩ := List.mem_flatten.mp hv
      dsimp only [grp] at hl1; rw [hgrp_eq, List.mem_map] at hl1
      obtain ⟨r, hr, rfl⟩ := hl1
      obtain ⟨l2, hl2, hvl2⟩ := List.mem_flatten.mp hmem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl2
      have hj' : j < q * a := by rw [List.length_take_of_le (by wr_omega)] at hj; exact hj
      have hge : (M.branch.take (q * a))[j]'hj = M.branch.getD j [] := by
        rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      rw [hge] at hvl2
      exact hbr_disj (q * a + r) (by have := List.mem_range.mp hr; wr_omega) j (by wr_omega) (by wr_omega) v hvl1 hvl2
    have hstep_grp : (dedupVertsStep seenQ grp.flatten).2 = brFn q := by
      rw [dedupVertsStep_eq_of_eq_on (by rw [hseenQ_len, List.length_replicate]) hseenQ_zero]
      dsimp only [grp]; rw [hgrp_eq]
      simp only [brFn, M', dedupGroupModel]
      rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
    have htake_next : M.branch.take ((q + 1) * a) = M.branch.take (q * a) ++ grp := by
      rw [hqa_add, List.take_add]
    have hseen_next : (dedupVertsStep seenQ grp.flatten).1 =
        (dedupVertsStep (List.replicate J.n 0) (M.branch.take ((q + 1) * a)).flatten).1 := by
      rw [htake_next, List.flatten_append, dedupVertsStep_append]
    have hm_split_list : encLists M.branch =
        (M.branch.length :: (M.branch.take (q * a)).flatMap encList) ++
        (grp.flatMap encList) ++
        ((M.branch.drop ((q + 1) * a)).flatMap encList) := by
      have h3 : M.branch = M.branch.take (q * a) ++ grp ++ M.branch.drop ((q + 1) * a) := by
        rw [← htake_next, List.take_append_drop]
      unfold encLists
      rw [List.cons_append, List.cons_append]
      congr 1
      conv_lhs => rw [h3, List.flatMap_append, List.flatMap_append]
    wr_set mPre := M.branch.length :: (M.branch.take (q * a)).flatMap encList
    wr_set mSuf := (M.branch.drop ((q + 1) * a)).flatMap encList
    have hmPre_len : mPre.length = encListsPrefixLen M.branch (q * a) := by
      simp [mPre, encListsPrefixLen, encList]; wr_omega
    have hm_split : Assn.list mPtr (encLists M.branch) =
        Assn.list mPtr mPre *
        Assn.list (mPtr + encListsPrefixLen M.branch (q * a)) (grp.flatMap encList) *
        Assn.list (mPtr + encListsPrefixLen M.branch (q * a) + (grp.flatMap encList).length) mSuf := by
      rw [hm_split_list, Assn.list_append, Assn.list_append, List.length_append, hmPre_len, Nat.add_assoc]
    have hm_len_eq : (encLists M.branch).length =
        encListsPrefixLen M.branch (q * a) + (grp.flatMap encList).length + mSuf.length := by
      rw [hm_split_list, List.length_append, List.length_append, hmPre_len]
    have hdrop_split : ((M.branch.drop (q * a)).flatMap encList).length =
        (grp.flatMap encList).length + ((M.branch.drop ((q + 1) * a)).flatMap encList).length := by
      have h1 : M.branch.drop (q * a) = grp ++ M.branch.drop ((q + 1) * a) := by
        have := List.take_append_drop a (M.branch.drop (q * a))
        rw [List.drop_drop, ← hqa_add] at this; exact this.symm
      rw [h1, List.flatMap_append, List.length_append]
    sep_step -- mem[brOffOut + q] := out
    sep_apply hm_split
    sep_apply (show Assn.block (brVertsOut + start brFn q) (J.n - start brFn q) =
        Assn.block (brVertsOut + (targets q brFn).length) (seenQ.length - (targets q brFn).length) by
      rw [length_targets, hseenQ_len])
    have hpre_ones : seenOnes seenQ = (targets q brFn).length := by rw [length_targets]; exact hinv_3
    sep_step from (grp, mPtr + encListsPrefixLen M.branch (q * a), seenQ, targets q brFn) -- out := oneGroupP(...)
    sep_apply hm_split.symm
    have htgt_next : targets q brFn ++ (dedupVertsStep seenQ grp.flatten).2 = targets (q + 1) brFn := by
      rw [hstep_grp, targets_succ]
    have hst_next : start brFn q + (dedupVertsStep seenQ grp.flatten).2.length = start brFn (q + 1) := by
      rw [hstep_grp, start_succ]
    have hpref_next : encListsPrefixLen M.branch (q * a) + (grp.flatMap encList).length =
        encListsPrefixLen M.branch ((q + 1) * a) := by
      rw [← encLists_take_flatMap_eq, ← encLists_take_flatMap_eq, htake_next, List.flatMap_append,
        List.length_append]; wr_omega
    sep_apply (show Assn.list brVertsOut (targets q brFn ++ (dedupVertsStep seenQ grp.flatten).2) =
        Assn.list brVertsOut (targets (q + 1) brFn) by rw [htgt_next])
    sep_apply (show Assn.block (brVertsOut + (targets q brFn ++ (dedupVertsStep seenQ grp.flatten).2).length)
          (seenQ.length - (targets q brFn ++ (dedupVertsStep seenQ grp.flatten).2).length) =
        Assn.block (brVertsOut + start brFn (q + 1)) (J.n - start brFn (q + 1)) by
      rw [htgt_next, length_targets, hseenQ_len])
    sep_apply (show Assn.list seenBuf (dedupVertsStep seenQ grp.flatten).1 =
        Assn.list seenBuf (dedupVertsStep (List.replicate J.n 0) (M.branch.take ((q + 1) * a)).flatten).1 by
      rw [hseen_next])
    sep_apply (show (posCell ↦ (mPtr + encListsPrefixLen M.branch (q * a) + (grp.flatMap encList).length)) =
        (posCell ↦ (mPtr + encListsPrefixLen M.branch ((q + 1) * a))) by
      rw [← hpref_next]; congr 1; wr_omega)
    have hseen_next_ones : seenOnes (dedupVertsStep (List.replicate J.n 0) (M.branch.take ((q + 1) * a)).flatten).1 =
        start brFn (q + 1) := by
      rw [← hseen_next, dedupVertsStep_seenOnes (fun v hv => by
        obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hv; exact hgrp_lt l hl v hvl), hinv_3, hstep_grp, start_succ]
    have hst_le_n : start brFn (q + 1) ≤ J.n := by
      rw [← hseen_next_ones]
      have h1 := seenOnes_le_length (dedupVertsStep (List.replicate J.n 0) (M.branch.take ((q + 1) * a)).flatten).1
      rwa [dedupVertsStep_length, List.length_replicate] at h1
    have hout_eq_st : out = start brFn (q + 1) := by rw [‹out = _›, length_targets]; exact hst_next
    have hoff_take : (offL.set q (start brFn q)).take (q + 1) = (offsets g brFn).take (q + 1) := by
      rw [List.take_succ_eq_append_getElem (by simp [hinv_1]; wr_omega),
        List.take_succ_eq_append_getElem (by rw [length_offsets]; wr_omega),
        List.take_set_of_le (le_refl q), hinv_2, List.getElem_set_self]
      congr 1; congr 1; rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega), offsets_getD brFn (by wr_omega)]
    sep_step -- q := q + 1
    · have hcost := sum_dedupOneListCost_le grp
      have hstep : groupCliqueOneGroupCost grp + 40 ≤ 100 * (grp.flatMap encList).length + 95 * a + 95 := by
        unfold groupCliqueOneGroupCost; wr_omega
      have hstepZ : (groupCliqueOneGroupCost grp : ℤ) + 40 ≤ 100 * (grp.flatMap encList).length + 95 * a + 95 := by
        exact_mod_cast hstep
      have h100Z : 100 * (((M.branch.drop (q * a)).flatMap encList).length : ℤ) =
          100 * (grp.flatMap encList).length + 100 * (((M.branch.drop ((q + 1) * a)).flatMap encList).length : ℤ) := by
        exact_mod_cast (show 100 * ((M.branch.drop (q * a)).flatMap encList).length =
          100 * (grp.flatMap encList).length + 100 * ((M.branch.drop ((q + 1) * a)).flatMap encList).length by
            rw [hdrop_split, Nat.mul_add])
      have hqaZ : ((q + 1 : ℕ) : ℤ) * (a : ℤ) = (q : ℤ) * (a : ℤ) + (a : ℤ) := by push_cast; ring
      have h95a : 95 * ((h : ℤ) - (q : ℤ) * (a : ℤ)) = 95 * ((h : ℤ) - ((q + 1 : ℕ) : ℤ) * (a : ℤ)) + 95 * (a : ℤ) := by
        rw [hqaZ]; ring
      have h95g : 95 * ((g : ℤ) - (q : ℤ)) = 95 * ((g : ℤ) - ((q + 1 : ℕ) : ℤ)) + 95 := by push_cast; ring
      wr_linarith
  · have hqeq : q = g := by wr_omega
    subst q
    sep_step -- mem[brOffOut + g] := out
    have hoff_eq : offL.set g (start brFn g) = offsets g brFn := by
      apply List.ext_getElem (by rw [List.length_set, length_offsets]; exact hinv_1)
      intro i hi _
      by_cases hig : i = g
      · subst hig
        rw [List.getElem_set_self, ← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega),
          offsets_getD brFn le_rfl]
      · have hilt : i < g := by rw [List.length_set] at hi; wr_omega
        rw [List.getElem_set_ne (Ne.symm hig)]
        have h1 := congrArg (fun l => l[i]?) hinv_2
        have hi_off : i < offL.length := by wr_omega
        have hi_ofs : i < (offsets g brFn).length := by rw [length_offsets]; wr_omega
        rw [List.getElem?_take_of_lt hilt, List.getElem?_take_of_lt hilt,
          List.getElem?_eq_getElem hi_off, List.getElem?_eq_getElem hi_ofs] at h1
        exact Option.some.inj h1
    sep_apply (congrArg (Assn.list brOffOut) hoff_eq)
    sep_step -- pos := mem[posCell]
    sep_step -- idx := g * a
    sep_while
      (fun (st : ℕ × ℕ) =>
        let idx := st.1; let len_ := st.2
        ⟨[h, a, g, J.n, mPtr, brOffOut, brVertsOut, seenBuf, posCell,
          0, start brFn g, g, mPtr + encListsPrefixLen M.branch idx, idx, len_],
         idx ≤ h,
         35 * (h - idx) + 25,
         [Assn.list mPtr (encLists M.branch),
          Assn.list brOffOut (offsets g brFn),
          Assn.list brVertsOut (targets g brFn),
          Assn.block (brVertsOut + start brFn g) (J.n - start brFn g),
          Assn.list seenBuf (dedupVertsStep (List.replicate J.n 0) (M.branch.take (g * a)).flatten).1,
          posCell ↦ (mPtr + encListsPrefixLen M.branch (g * a))]⟩)
      (fun st => h - st.1)
      from (g * a, 0)
      with ⟨idx, len_⟩
    · have hidx : idx < M.branch.length := by wr_omega
      have hget := encLists_getElem_len M.branch hidx
      have hsucc := encListsPrefixLen_succ M.branch hidx
      have hle : encListsPrefixLen M.branch (idx + 1) ≤ (encLists M.branch).length := by
        rw [← encListsPrefixLen_full M.branch, ← encLists_take_flatMap_eq, ← encLists_take_flatMap_eq]
        have ht := (List.take_append_drop (idx + 1) M.branch).symm
        conv_rhs => rw [List.take_length, ht, List.flatMap_append, List.length_append]
        wr_omega
      sep_step -- len := mem[pos]
      sep_step -- pos := pos + 1 + len
      sep_step -- idx := idx + 1
    · have hidxeq : idx = h := by wr_omega
      subst idx
      have hfull : encListsPrefixLen M.branch h = (encLists M.branch).length := by
        rw [← hMlen, encListsPrefixLen_full]
      rw [hfull]
      sep_apply (Assn.list_le_block (a := seenBuf) (n := J.n) (by rw [dedupVertsStep_length, List.length_replicate]))
      sep_apply (show (posCell ↦ (mPtr + encListsPrefixLen M.branch (g * a))) ≤ Assn.block posCell 1 by
        simpa using (Assn.list_le_block (a := posCell) (l := [mPtr + encListsPrefixLen M.branch (g * a)]) rfl))
      sep_step -- return pos
  · simp [dedupVertsStep]
  · unfold groupCliqueBranchesCost
    simp only [Nat.zero_mul, List.drop_zero]
    have hfm_le : (M.branch.flatMap encList).length ≤ (encLists M.branch).length := by
      simp [encLists]
    have hfm_eq : (M.branch.flatMap encList).length = (M.branch.map fun a => (encList a).length).sum := by
      simp [List.length_flatMap]
    have hfmZ : ((M.branch.map (Nat.cast ∘ fun a => (encList a).length)).sum : ℤ) ≤ (encLists M.branch).length := by
      have : ((M.branch.map fun a => (encList a).length).sum : ℤ) ≤ (encLists M.branch).length := by
        exact_mod_cast (hfm_eq ▸ hfm_le)
      simpa using this
    have hghZ : (g : ℤ) ≤ (h : ℤ) := by exact_mod_cast hg_le_h
    push_cast; wr_omega
  · simp [seenOnes_replicate_zero, dedupVertsStep, start]
  · simp [start]

/-! ## Section 4: `groupCliqueProg` and `cliqueGroupMod` -/

/-- Composes `groupCliqueBranchesProg` and `groupCliqueEdgesProg` to lay out `M' = dedupGroupModel J.n h a g M`
into `minorModelAssn brOffOut brVertsOut clEdgesOut g M'`. -/
wram_def groupCliqueProg (brP edgesP : ℕ)
    (h, a, g, jN, mPtr, brOffOut, brVertsOut, clEdgesOut, seenBuf, posCell) {
  ePtr := brP(h, a, g, jN, mPtr, brOffOut, brVertsOut, seenBuf, posCell)
  mG := edgesP(h, a, g, ePtr, clEdgesOut)
  return mG
}

def groupCliqueSpec (w : ℕ) : Spec (Graph × ℕ × ℕ × ℕ × MinorModel) where
  pre := fun (J, h, a, g, M) args => ⨆ (mPtr : ℕ) (brOffOut : ℕ) (brVertsOut : ℕ)
      (clEdgesOut : ℕ) (seenBuf : ℕ) (posCell : ℕ),
    ⌜args = [h, a, g, J.n, mPtr, brOffOut, brVertsOut, clEdgesOut, seenBuf, posCell] ∧
      1 ≤ a ∧ g * a ≤ h ∧ M.IsModel (completeGraph h) J ∧
      mPtr + M.encode.length < 2 ^ w ∧
      brOffOut + (g + 1) < 2 ^ w ∧
      brVertsOut + J.n < 2 ^ w ∧
      clEdgesOut + (completeGraph g).m < 2 ^ w ∧
      seenBuf + J.n < 2 ^ w ∧
      posCell + 1 < 2 ^ w ∧
      M.encode.length + 2 < 2 ^ w ∧
      h * h + 4 < 2 ^ w ∧ J.n + 2 < 2 ^ w⌝ *
    Assn.list mPtr M.encode *
    Assn.block brOffOut (g + 1) *
    Assn.block brVertsOut J.n *
    Assn.block clEdgesOut (completeGraph g).m *
    Assn.block seenBuf J.n *
    Assn.block posCell 1
  post := fun (J, h, a, g, M) args res => ⨆ (mPtr : ℕ) (brOffOut : ℕ) (brVertsOut : ℕ)
      (clEdgesOut : ℕ) (seenBuf : ℕ) (posCell : ℕ),
    let M' := dedupGroupModel J.n h a g M
    ⌜args = [h, a, g, J.n, mPtr, brOffOut, brVertsOut, clEdgesOut, seenBuf, posCell] ∧
      res = (completeGraph g).m ∧
      start (fun i => M'.branch.getD i []) g ≤ J.n⌝ *
    Assn.list mPtr M.encode *
    minorModelAssn brOffOut brVertsOut clEdgesOut g M' *
    Assn.block (brVertsOut + start (fun i => M'.branch.getD i []) g)
      (J.n - start (fun i => M'.branch.getD i []) g) *
    Assn.block seenBuf J.n *
    Assn.block posCell 1

def groupCliqueCost (jN h g mEncLen : ℕ) : ℕ :=
  groupCliqueBranchesCost jN h mEncLen + groupCliqueEdgesCost h g + 80

theorem groupClique_meets {w : ℕ} {prog : Program} {f brP edgesP : ℕ}
    (hp : prog.procs[f]? = some (groupCliqueProg brP edgesP))
    (hbr : Meets w prog brP ((groupCliqueBranchesSpec w).withCost fun x _ =>
      groupCliqueBranchesCost x.1.n x.2.1 (encLists x.2.2.2.2.branch).length))
    (hedges : Meets w prog edgesP ((groupCliqueEdgesSpec w).withCost fun x _ =>
      groupCliqueEdgesCost x.1 x.2.2.1)) :
    Meets w prog f ((groupCliqueSpec w).withCost fun x _ =>
      groupCliqueCost x.1.n x.2.1 x.2.2.2.1 x.2.2.2.2.encode.length) := by
  sep_enter ⟨J, h, a, g, M⟩ with ha1 hga hM hmW hboW hbvW hceW hsW hpcW hmLenW hh2W hjNW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hM_enc : M.encode = encLists M.branch ++ encList M.edge := rfl
  have hM_len : M.encode.length = (encLists M.branch).length + (encList M.edge).length := by
    rw [hM_enc, List.length_append]
  have hMe_len : M.edge.length = (completeGraph h).m := hM.2.1
  have hsplit : Assn.list mPtr M.encode =
      Assn.list mPtr (encLists M.branch) *
      Assn.list (mPtr + (encLists M.branch).length) (encList M.edge) := by
    rw [hM_enc, Assn.list_append]
  have hh_le_sq : h ≤ h * h := Nat.le_mul_self h
  sep_apply hsplit
  sep_step from (J, h, a, g, M) -- ePtr := brP(...)
  sep_step from (h, a, g, M) -- mG := edgesP(...)
  sep_apply hsplit.symm
  sep_apply (show Assn.list brOffOut (offsets g fun i => (dedupGroupModel J.n h a g M).branch.getD i []) *
      Assn.list brVertsOut (targets g fun i => (dedupGroupModel J.n h a g M).branch.getD i []) *
      Assn.list clEdgesOut (groupCliqueModel h a g M).edge =
      minorModelAssn brOffOut brVertsOut clEdgesOut g (dedupGroupModel J.n h a g M) from rfl)
  unfold groupCliqueCost groupCliqueBranchesCost
  sep_step -- return mG

/-- Deterministic linkable module bundling all clique-grouping procedures. -/
def cliqueGroupMod : Module String := ⟨[
  ("rm_dedupOneList", fun _ => dedupOneListProg),
  ("rm_groupCliqueOneGroup", fun idx => groupCliqueOneGroupProg (idx "rm_dedupOneList")),
  ("rm_groupCliqueBranches", fun idx => groupCliqueBranchesProg (idx "fill") (idx "rm_groupCliqueOneGroup")),
  ("rm_groupCliqueEdges", fun _ => groupCliqueEdgesProg),
  ("rm_groupClique", fun idx => groupCliqueProg (idx "rm_groupCliqueBranches") (idx "rm_groupCliqueEdges"))
]⟩

theorem cliqueGroupMod_noRand : cliqueGroupMod.NoRand := by
  unfold cliqueGroupMod; wram_no_rand

end MinorDecomp
