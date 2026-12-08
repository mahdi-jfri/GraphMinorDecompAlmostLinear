module

public import MinorDecomp.Lean.LocalChipAppend
import MinorDecomp.Wram.FastArithHook

/-!
# A bounded walk over the hyperedges at a vertex (for Korhonen's Lemma 7.4)

The proof of Lemma 7.4 collects `inc(X) \ A` for a guessed set `X`
of vertices, and it must not spend more than `|A| · p · s^{O(rank(G))}` steps on one vertex
`v ∈ X`, although `|inc(v)|` can be large. The program `kwWalk` walks at most `cap` slots of the
incidence list of `v`. It appends each hyperedge that is not marked to the list of `I`. The
marks are those of a list `M` (in Lemma 7.4, `M` lists `A` and `I`). So it appends
`kwNew S v cap M`, the hyperedges among the first `cap` hyperedges at `v` that are not in `M`.
It takes `O(cap)` steps (`60 cap + 60`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The hyperedges among the first `cap` hyperedges at `v` that are not in the list `M`. -/
@[expose] def kwNew (S : HGState) (v cap : ℕ) (M : List ℕ) : List ℕ :=
  ((S.vEdges v).take cap).filter fun e => e ∉ M

lemma length_kwNew_le (S : HGState) (v cap : ℕ) (M : List ℕ) : (kwNew S v cap M).length ≤ cap :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

wram_def kwWalk (descP, v, emP, iP, len, cap) {
  vIncHeadP := mem[descP + 2]
  incEP := mem[descP + 9]
  viNextP := mem[descP + 11]
  cur := mem[vIncHeadP + v]
  st := 0
  while 0 < cur {
    e := mem[incEP + cur]
    if mem[emP + e] == 0 {
      mem[iP + len] := e
      len := len + 1
    }
    st := st + 1
    if st == cap {
      cur := 0
    } else {
      cur := mem[viNextP + cur]
    }
  }
  return len
}

/-- `kwWalk` appends `kwNew S v cap M` to the list of `I`. The mark array holds the marks of `M`
and does not change. -/
@[expose] def kwWalkSpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (L, S, v, M, I, rest, cap) args => ⨆ (emP : ℕ) (iP : ℕ),
    ⌜args = [L.descP, v, emP, iP, I.length, cap] ∧ S.Valid ∧ v < S.capV ∧
      (∀ e ∈ M, e < S.capE) ∧ 1 ≤ cap ∧ cap ≤ rest.length ∧
      I.length + rest.length + 1 < 2 ^ w ∧ L.descP + 13 < 2 ^ w ∧
      L.vIncHeadP + S.capV < 2 ^ w ∧ L.incEP + S.capI < 2 ^ w ∧
      L.viNextP + S.capI < 2 ^ w ∧ iP + (I.length + rest.length) < 2 ^ w⌝ *
    hgAssn L S * Assn.list emP (lcMarks (List.replicate S.capE 0) M 1) *
    Assn.list iP (I ++ rest)
  post := fun (L, S, v, M, I, rest, cap) args r => ⨆ (emP : ℕ) (iP : ℕ),
    ⌜args = [L.descP, v, emP, iP, I.length, cap] ∧ r = I.length + (kwNew S v cap M).length⌝ *
    hgAssn L S * Assn.list emP (lcMarks (List.replicate S.capE 0) M 1) *
    Assn.list iP (I ++ kwNew S v cap M ++ rest.drop (kwNew S v cap M).length)

/-- The state of the walk: the slots `rem` are left, `st` slots are done, and the list of `I`
has its first `len` entries of `P = I ++ kwNew S v cap M` written. -/
structure KwWalkInv (S : HGState) (v cap : ℕ) (M I P rem : List ℕ) (len st : ℕ) : Prop where
  sll : ValidSLL (rem.headD 0) S.viNext S.incNext rem
  sub : ∀ s ∈ rem, s ∈ S.vSlots v
  drop : P.drop len =
    ((rem.take (cap - st)).map fun s => S.incE.getD s 0).filter fun e => e ∉ M
  lo : I.length ≤ len
  hi : len ≤ P.length
  stc : st ≤ cap
  run : rem ≠ [] → st < cap

set_option maxHeartbeats 1000000 in
theorem kwWalk_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some kwWalk) :
    Meets w p f ((kwWalkSpec w).withCost fun x _ => 60 * x.2.2.2.2.2.2 + 60) := by
  sep_enter ⟨L, S, v, M, I, rest, cap⟩ with hV hv hME hcap hcr hw hdesc hvH hiE hviN hiP
  have ⟨hdll, hlenS, hprops⟩ := hV.vDLL v hv
  have hsll := hdll.toValidSLL
  have hlen_vH := hV.len_vIncHead
  have hlen_iE := hV.len_incE
  have hlen_viN := hV.len_viNext
  obtain ⟨N, hN⟩ : ∃ N, N = kwNew S v cap M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = I ++ N := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = I ++ rest := ⟨_, rfl⟩
  have hNl : N.length ≤ cap := by rw [hN]; exact length_kwNew_le S v cap M
  have hPlen : P.length = I.length + N.length := by rw [hP, List.length_append]
  have hYlen : Y.length = I.length + rest.length := by rw [hY, List.length_append]
  have hPY : P.length ≤ Y.length := by wr_omega
  obtain ⟨em1, hem1⟩ : ∃ em1, em1 = lcMarks (List.replicate S.capE 0) M 1 := ⟨_, rfl⟩
  have hem1l : em1.length = S.capE := by rw [hem1, length_lcMarks, List.length_replicate]
  have hem1g : ∀ e, em1.getD e 0 = if e ∈ M then 1 else 0 := by
    intro e
    rw [hem1, getD_lcMarks (fun x hx => by simpa using hME x hx)]
    split_ifs
    · rfl
    · simp
  rw [← hem1]
  have hvH_g : S.vIncHead[v]'(by wr_omega) = S.vIncHead.getD v 0 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen]
  sep_step; sep_step; sep_step; sep_step
  rw [hvH_g, hsll.head_eq] at hcur; subst hcur
  sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L S).symm
  sep_apply (show Assn.list iP (I ++ rest) = Assn.list iP (P.take I.length ++ Y.drop I.length) by
    rw [hP, hY, List.take_left' rfl, List.drop_left' rfl])
  have hinit : KwWalkInv S v cap M I P (S.vSlots v) I.length 0 :=
    ⟨hsll.head_eq ▸ hsll, fun s hs => hs, by
      rw [hP, List.drop_left' rfl, hN, Nat.sub_zero]
      simp only [kwNew, HGState.vEdges, List.map_take], le_rfl,
      by wr_omega, Nat.zero_le _, fun _ => by wr_omega⟩
  -- Registers: [descP, v, emP, iP, len, cap, vIncHeadP, incEP, viNextP, cur, st, e]
  sep_while (fun (q : List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, v, emP, iP, q.2.1, cap, L.vIncHeadP, L.incEP, L.viNextP,
       q.1.headD 0, q.2.2.1, q.2.2.2],
      KwWalkInv S v cap M I P q.1 q.2.1 q.2.2.1,
      50 * (cap - q.2.2.1) + 30,
      [hgAssn L S, Assn.list emP em1, Assn.list iP (P.take q.2.1 ++ Y.drop q.2.1)]⟩ : SInv))
    (fun q => cap - q.2.2.1)
    from (S.vSlots v, I.length, 0, 0)
    with ⟨rem, len, st, e_r⟩
  · obtain ⟨hsl, hsub, hdrop, hlo, hhi, hstc, hrun⟩ := hinv
    cases rem with
    | nil => simp at hcond
    | cons s rest' =>
      dsimp only [List.headD] at *
      have hst : st < cap := hrun (List.cons_ne_nil _ _)
      have hs_b := hsl.bounds s (List.mem_cons_self ..)
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hsS : s ∈ S.vSlots v := hsub s (List.mem_cons_self ..)
      have he_lt : S.incE.getD s 0 < S.capE :=
        lt_of_lt_of_le (hV.eActive_lt_edgeNext (hprops s hsS).2) hV.edgeNext_le
      have hiE_g : S.incE[s]'(by wr_omega) = S.incE.getD s 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have hem_g : em1[S.incE.getD s 0]'(by wr_omega) = if S.incE.getD s 0 ∈ M then 1 else 0 := by
        have h := hem1g (S.incE.getD s 0)
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at h
        exact h
      have hviN_g : S.viNext[s]'(by wr_omega) = S.viNext.getD s 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have htail : ValidSLL (S.viNext.getD s 0) S.viNext S.incNext rest' := hsl.tail
      have hsl' : ValidSLL (rest'.headD 0) S.viNext S.incNext rest' := by
        have h := htail; rw [htail.head_eq] at h; exact h
      have hsub' : ∀ x ∈ rest', x ∈ S.vSlots v := fun x hx => hsub x (List.mem_cons_of_mem s hx)
      have htk : (s :: rest').take (cap - st) = s :: rest'.take (cap - (st + 1)) := by
        rw [show cap - st = (cap - (st + 1)) + 1 by wr_omega, List.take_succ_cons]
      rw [htk, List.map_cons, List.filter_cons] at hdrop
      sep_apply (hgOps_assn_unfold L S)
      sep_step; rw [hiE_g] at he; subst he
      sep_step
      · rw [hem_g] at hcond_1
        have heM : S.incE.getD s 0 ∉ M := by
          intro h; rw [ite_eq_left h] at hcond_1; exact absurd hcond_1 (by decide)
        rw [ite_eq_left (by simpa using heM)] at hdrop
        obtain ⟨hlt, hget, hdrop'⟩ := lcDrop_cons hdrop
        have hset : (P.take len ++ Y.drop len).set len (S.incE.getD s 0) =
            P.take (len + 1) ++ Y.drop (len + 1) := by
          rw [← hget]; exact lcEmit_step hlt hPY
        have hlenA : (P.take len ++ Y.drop len).length = Y.length := by
          simp only [List.length_append, List.length_take, List.length_drop]; wr_omega
        sep_step
        sep_step
        rw [hset]
        sep_step
        sep_step
        sep_step
        · sep_step
          have hI0 : KwWalkInv S v cap M I P [] (len + 1) (st + 1) := by
            refine ⟨ValidSLL.nil _ _, fun _ h => (List.not_mem_nil h).elim, ?_, by wr_omega,
              by wr_omega, by wr_omega, fun h => (h rfl).elim⟩
            rw [hdrop', show cap - (st + 1) = 0 by wr_omega]; simp
          sep_exists ([], len + 1, st + 1, S.incE.getD s 0)
          rw [hgOps_assn_unfold]
          sep_entail
        · sep_step
          have hI1 : KwWalkInv S v cap M I P rest' (len + 1) (st + 1) :=
            ⟨hsl', hsub', hdrop', by wr_omega, by wr_omega, by wr_omega,
              fun _ => Nat.lt_of_le_of_ne hst hcond_2⟩
          sep_exists (rest', len + 1, st + 1, S.incE.getD s 0)
          rw [hgOps_assn_unfold]
          sep_entail
          all_goals (rw [hviN_g, htail.head_eq]; try rfl)
      · rw [hem_g] at hcond_1
        have heM : S.incE.getD s 0 ∈ M := by
          by_contra h; rw [ite_eq_right h] at hcond_1; exact hcond_1 rfl
        rw [ite_eq_right (by simpa using heM)] at hdrop
        sep_step
        sep_step
        sep_step
        · sep_step
          have hI0 : KwWalkInv S v cap M I P [] len (st + 1) := by
            refine ⟨ValidSLL.nil _ _, fun _ h => (List.not_mem_nil h).elim, ?_, hlo, hhi,
              by wr_omega, fun h => (h rfl).elim⟩
            rw [hdrop, show cap - (st + 1) = 0 by wr_omega]; simp
          sep_exists ([], len, st + 1, S.incE.getD s 0)
          rw [hgOps_assn_unfold]
          sep_entail
        · sep_step
          have hI1 : KwWalkInv S v cap M I P rest' len (st + 1) :=
            ⟨hsl', hsub', hdrop, hlo, hhi, by wr_omega, fun _ => Nat.lt_of_le_of_ne hst hcond_2⟩
          sep_exists (rest', len, st + 1, S.incE.getD s 0)
          rw [hgOps_assn_unfold]
          sep_entail
          all_goals (rw [hviN_g, htail.head_eq]; try rfl)
  · obtain ⟨hsl, _, hdrop, hlo, hhi, _, _⟩ := hinv
    have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hsl.bounds s (List.mem_cons_self ..)).1
        simp at hcond; wr_omega
    subst hnil
    have hlen : len = P.length := by
      have h1 : P.length ≤ len := List.drop_eq_nil_iff.mp (by simpa using hdrop)
      wr_omega
    subst hlen
    have harr : P.take P.length ++ Y.drop P.length = P ++ rest.drop N.length := by
      rw [List.take_length, hY, hPlen, List.drop_append, List.drop_eq_nil_of_le (by wr_omega),
        List.nil_append, show I.length + N.length - I.length = N.length by wr_omega]
    rw [harr]
    subst hP hN hem1
    sep_run

end MinorDecomp
