module

public import MinorDecomp.Lean.LocalChipLists
public import MinorDecomp.Lean.HGraphOpsBase
import MinorDecomp.Wram.FastArithHook

/-!
# The hyperedges at a vertex (for Korhonen's Lemma 7.3)

The second kind of recursive call of Lemma 7.3 adds the hyperedges `inc(v)` at a vertex `v` to
the set `I`. It first reads `|inc(v)|` (`lcDeg`). If
`|inc(v)| > p (s + 1)^{rank}`, it takes the first `p (s + 1)^{rank} + 1` hyperedges of `inc(v)`
(`lcIncPrefix`) for the violator search. Otherwise it appends `inc(v) \ I` to the list of `I`
(`lcAppendInc`), using a mark array of the hyperedges (`lcMarkList`). Each program takes time
linear in the number of hyperedges it reads.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Marks -/

/-- The array `em` after `em[e] := val` for each `e` of `as`, in order. -/
@[expose] def lcMarks (em as : List ℕ) (val : ℕ) : List ℕ :=
  as.foldl (fun l e => l.set e val) em

lemma length_lcMarks (em as : List ℕ) (val : ℕ) : (lcMarks em as val).length = em.length := by
  induction as generalizing em with
  | nil => rfl
  | cons a as ih => simp only [lcMarks, List.foldl_cons] at ih ⊢; rw [ih, List.length_set]

lemma getD_lcMarks {em as : List ℕ} {val : ℕ} (has : ∀ e ∈ as, e < em.length) (e : ℕ) :
    (lcMarks em as val).getD e 0 = if e ∈ as then val else em.getD e 0 := by
  induction as generalizing em with
  | nil => simp [lcMarks]
  | cons a as ih =>
    simp only [lcMarks, List.foldl_cons] at ih ⊢
    have ha : a < em.length := has a (List.mem_cons_self ..)
    rw [ih (fun x hx => by rw [List.length_set]; exact has x (List.mem_cons_of_mem a hx))]
    by_cases hea : e = a
    · subst hea; rw [hg_getD_set_self ha]; simp
    · rw [hg_getD_set_ne (Ne.symm hea)]; simp [hea]

private lemma lcMarks_take_succ {em as : List ℕ} {i : ℕ} (hi : i < as.length) (val : ℕ) :
    lcMarks em (as.take (i + 1)) val = (lcMarks em (as.take i) val).set as[i] val := by
  unfold lcMarks
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

/-- A list whose entries are all `0` is a list of zeros. -/
lemma eq_replicate_of_getD {l : List ℕ} {n : ℕ} (hl : l.length = n) (h : ∀ i, l.getD i 0 = 0) :
    l = List.replicate n 0 := by
  subst hl
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  have := h i
  rw [List.getD_eq_getElem _ _ h1] at this
  simp [this]

wram_def lcMarkList (emP, aP, n, val) {
  for i in 0 .. n {
    e := mem[aP + i]
    mem[emP + e] := val
  }
  return 0
}

/-- `lcMarkList` sets `em[e] := val` for the first `n` entries `e` of `as`. -/
@[expose] def lcMarkListSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (em, as, n, val) args => ⨆ (emP : ℕ) (aP : ℕ),
    ⌜args = [emP, aP, n, val] ∧ n ≤ as.length ∧ (∀ e ∈ as.take n, e < em.length) ∧ 1 < 2 ^ w⌝ *
    Assn.list emP em * Assn.list aP as
  post := fun (em, as, n, val) args v => ⨆ (emP : ℕ) (aP : ℕ),
    ⌜args = [emP, aP, n, val] ∧ v = 0⌝ *
    Assn.list emP (lcMarks em (as.take n) val) * Assn.list aP as

theorem lcMarkList_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lcMarkList) :
    Meets w p f ((lcMarkListSpec w).withCost fun x _ => 22 * x.2.2.1 + 15) := by
  sep_enter ⟨em, as, n, val⟩ with hn has hw
  sep_for (fun i (t : ℕ) => ⟨[emP, aP, n, val, i, t], i ≤ n, 12 * (n - i) + 2,
      [Assn.list emP (lcMarks em (as.take i) val), Assn.list aP as]⟩) with t
  · have hai : as[i] ∈ as.take n := List.mem_iff_getElem.mpr ⟨i, by simp; wr_omega,
      by rw [List.getElem_take]⟩
    have hlt : as[i] < (lcMarks em (as.take i) val).length := by
      rw [length_lcMarks]; exact has _ hai
    sep_step
    sep_step
    rw [← lcMarks_take_succ (by wr_omega)]
  · sep_run

/-! ## The degree and the first hyperedges at a vertex -/

wram_def lcDeg (descP, v) {
  vDegP := mem[descP + 1]
  d := mem[vDegP + v]
  return d
}

/-- `lcDeg` returns the number of hyperedges at `v`. -/
@[expose] def lcDegSpec (w : ℕ) : Spec (HGLayout × HGState × ℕ) where
  pre := fun (L, S, v) args =>
    ⌜args = [L.descP, v] ∧ S.Valid ∧ v < S.capV ∧ L.descP + 13 < 2 ^ w ∧
      L.vDegP + S.capV < 2 ^ w⌝ * hgAssn L S
  post := fun (L, S, v) args r =>
    ⌜args = [L.descP, v] ∧ r = (S.vEdges v).length⌝ * hgAssn L S

theorem lcDeg_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lcDeg) :
    Meets w p f ((lcDegSpec w).withCost fun _ _ => 20) := by
  sep_enter ⟨L, S, v⟩ with hV hv hdesc hvD
  have hlen := hV.len_vDeg
  have hdeg : S.vDeg[v]'(by wr_omega) = (S.vEdges v).length := by
    rw [HGState.vEdges, List.length_map, (hV.vDLL v hv).2.1, List.getD_eq_getElem _ _ (by wr_omega)]
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen]
  sep_step
  sep_step
  rw [hdeg] at hd; subst hd
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L S).symm
  sep_run

wram_def lcIncPrefix (descP, v, n, qP) {
  vIncHeadP := mem[descP + 2]
  incEP := mem[descP + 9]
  viNextP := mem[descP + 11]
  cur := mem[vIncHeadP + v]
  for i in 0 .. n {
    e := mem[incEP + cur]
    mem[qP + i] := e
    cur := mem[viNextP + cur]
  }
  return 0
}

/-- `lcIncPrefix` writes the first `n` hyperedges at `v` over the `n` words at `qP`. -/
@[expose] def lcIncPrefixSpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × List ℕ) where
  pre := fun (L, S, v, qb) args => ⨆ (qP : ℕ),
    ⌜args = [L.descP, v, qb.length, qP] ∧ S.Valid ∧ v < S.capV ∧
      qb.length ≤ (S.vEdges v).length ∧ L.descP + 13 < 2 ^ w ∧
      L.vIncHeadP + S.capV < 2 ^ w ∧ L.incEP + S.capI < 2 ^ w ∧
      L.viNextP + S.capI < 2 ^ w⌝ * hgAssn L S * Assn.list qP qb
  post := fun (L, S, v, qb) args r => ⨆ (qP : ℕ),
    ⌜args = [L.descP, v, qb.length, qP] ∧ r = 0⌝ *
    hgAssn L S * Assn.list qP ((S.vEdges v).take qb.length)

theorem lcIncPrefix_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lcIncPrefix) :
    Meets w p f ((lcIncPrefixSpec w).withCost fun x _ => 30 * x.2.2.2.length + 40) := by
  sep_enter ⟨L, S, v, qb⟩ with hV hv hn hdesc hvH hiE hviN
  have ⟨hdll, hlenS, hprops⟩ := hV.vDLL v hv
  have hsll := hdll.toValidSLL
  have hlen_vH := hV.len_vIncHead
  have hlen_iE := hV.len_incE
  have hlen_viN := hV.len_viNext
  have hnS : qb.length ≤ (S.vSlots v).length := by
    rw [HGState.vEdges, List.length_map] at hn; exact hn
  have hvH_g : S.vIncHead[v]'(by wr_omega) = S.vIncHead.getD v 0 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
  -- The slots from place `i` on form a list of their own.
  have hdrop : ∀ i ≤ (S.vSlots v).length, ValidSLL (((S.vSlots v).drop i).headD 0) S.viNext
      S.incNext ((S.vSlots v).drop i) := by
    intro i hi
    induction i with
    | zero => simp only [List.drop_zero]; rw [← hsll.head_eq]; exact hsll
    | succ i ih =>
      have ih' := ih (by wr_omega)
      rw [List.drop_eq_getElem_cons (by wr_omega)] at ih'
      have ht := ih'.tail
      rw [← ht.head_eq]; exact ht
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen]
  sep_step; sep_step; sep_step; sep_step
  rw [hvH_g, hsll.head_eq] at hcur; subst hcur
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  wr_set P := (S.vEdges v).take qb.length with hP
  have hPl : P.length = qb.length := by simp [hP]; wr_omega
  sep_apply (show Assn.list qP qb = Assn.list qP (P.take 0 ++ qb.drop 0) by simp)
  sep_for (fun i (t : ℕ) => ⟨[L.descP, v, qb.length, qP, L.vIncHeadP, L.incEP, L.viNextP,
      ((S.vSlots v).drop i).headD 0, i, t],
      i ≤ qb.length, 18 * (qb.length - i) + 2,
      [Assn.list L.descP [L.hdrP, L.vDegP, L.vIncHeadP, L.vMarkP, L.eActiveP, L.eSizeP,
          L.eIncHeadP, L.eMarkP, L.incVP, L.incEP, L.viPrevP, L.viNextP, L.eiNextP],
        Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc],
        Assn.list L.vDegP S.vDeg, Assn.list L.vIncHeadP S.vIncHead, Assn.list L.vMarkP S.vMark,
        Assn.list L.eActiveP S.eActive, Assn.list L.eSizeP S.eSize,
        Assn.list L.eIncHeadP S.eIncHead, Assn.list L.eMarkP S.eMark,
        Assn.list L.incVP S.incV, Assn.list L.incEP S.incE, Assn.list L.viPrevP S.viPrev,
        Assn.list L.viNextP S.viNext, Assn.list L.eiNextP S.eiNext,
        Assn.list qP (P.take i ++ qb.drop i)]⟩) with t
  · have hiS : i < (S.vSlots v).length := by wr_omega
    have hcons := List.drop_eq_getElem_cons hiS
    have hb := hsll.bounds _ (List.getElem_mem hiS)
    have hs_lt : (S.vSlots v)[i] < S.capI := lt_of_lt_of_le hb.2 hV.incNext_le
    have hhd : ((S.vSlots v).drop i).headD 0 = (S.vSlots v)[i] := by rw [hcons]; rfl
    have hiE_g : S.incE[(S.vSlots v)[i]]'(by wr_omega) = (S.vEdges v).getD i 0 := by
      rw [HGState.vEdges, List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by wr_omega)]
    have hnx : S.viNext[(S.vSlots v)[i]]'(by wr_omega) = ((S.vSlots v).drop (i + 1)).headD 0 := by
      have ht := hdrop i (by wr_omega)
      rw [hcons] at ht
      rw [← ht.tail.head_eq, List.getD_eq_getElem _ _ (by wr_omega)]
    have hPi : P.getD i 0 = (S.vEdges v).getD i 0 := by
      rw [hP, List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take,
        List.getD_eq_getElem _ _ (by simp [HGState.vEdges]; wr_omega)]
    have hset : (P.take i ++ qb.drop i).set i ((S.vEdges v).getD i 0) =
        P.take (i + 1) ++ qb.drop (i + 1) := by
      rw [← hPi]; exact lcEmit_step (by wr_omega) (by wr_omega)
    rw [hhd]
    sep_step
    rw [hiE_g] at he; subst he
    sep_step
    rw [hset]
    sep_step
  · have hfin : P.take qb.length ++ qb.drop qb.length = (S.vEdges v).take qb.length := by
      rw [← hPl, List.take_length, hPl, List.drop_length, List.append_nil]
    rw [hfin]
    sep_apply (hgOps_assn_unfold L S).symm
    sep_run

end MinorDecomp
