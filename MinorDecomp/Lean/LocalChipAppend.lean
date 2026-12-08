module

public import MinorDecomp.Lean.LocalChipInc
import MinorDecomp.Lean.HGraphOpsBase
import MinorDecomp.Wram.FastArithHook

/-!
# Adding the hyperedges at a vertex to `I` (for Korhonen's Lemma 7.3)

The second kind of recursive call of Lemma 7.3 recurses on `I ∪ inc(v)`. The program `lcAppendInc`
marks the hyperedges of `I` in a mark array, walks the incidence list of `v`, appends each unmarked
hyperedge to the list of `I`, and clears the marks again. The new list is `I ++ lcNew S v I`, where
`lcNew S v I` lists the hyperedges at `v` that are not in `I`. It takes `O(|I| + |inc(v)| + 1)`
steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The hyperedges at `v` that are not in the list `I`, in the order of the incidence list. -/
@[expose] def lcNew (S : HGState) (v : ℕ) (I : List ℕ) : List ℕ :=
  (S.vEdges v).filter fun e => e ∉ I

lemma lcDrop_cons {P t : List ℕ} {n a : ℕ} (h : P.drop n = a :: t) :
    n < P.length ∧ P.getD n 0 = a ∧ P.drop (n + 1) = t := by
  have h1 : n < P.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by wr_omega)] at h
    exact List.cons_ne_nil _ _ h.symm
  rw [List.drop_eq_getElem_cons h1] at h
  obtain ⟨ha, ht⟩ := List.cons.inj h
  exact ⟨h1, by rw [List.getD_eq_getElem _ _ h1, ha], ht⟩

/-- The hyperedges at a vertex are hyperedges of the store, so they are below `capE`. -/
lemma HGState.Valid.vEdges_lt {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) {e : ℕ}
    (he : e ∈ S.vEdges v) : e < S.capE := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
  exact lt_of_lt_of_le (hV.eActive_lt_edgeNext ((hV.vDLL v hv).2.2 s hs).2) hV.edgeNext_le

wram_def lcAppendInc (markP : ℕ) (descP, v, emP, iP, iLen) {
  x := markP(emP, iP, iLen, 1)
  vIncHeadP := mem[descP + 2]
  incEP := mem[descP + 9]
  viNextP := mem[descP + 11]
  cur := mem[vIncHeadP + v]
  len := iLen
  while 0 < cur {
    e := mem[incEP + cur]
    if mem[emP + e] == 0 {
      mem[iP + len] := e
      len := len + 1
    }
    cur := mem[viNextP + cur]
  }
  x := markP(emP, iP, len, 0)
  return len
}

/-- `lcAppendInc` appends the hyperedges at `v` that are not in `I` to the list of `I`. The mark
array of the hyperedges is all zero before and after. -/
@[expose] def lcAppendIncSpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × List ℕ × List ℕ) where
  pre := fun (L, S, v, I, rest) args => ⨆ (emP : ℕ) (iP : ℕ),
    ⌜args = [L.descP, v, emP, iP, I.length] ∧ S.Valid ∧ v < S.capV ∧
      (∀ e ∈ I, e < S.capE) ∧ (S.vEdges v).length ≤ rest.length ∧
      I.length + rest.length + 1 < 2 ^ w ∧ L.descP + 13 < 2 ^ w ∧
      L.vIncHeadP + S.capV < 2 ^ w ∧ L.incEP + S.capI < 2 ^ w ∧
      L.viNextP + S.capI < 2 ^ w⌝ *
    hgAssn L S * Assn.list emP (List.replicate S.capE 0) * Assn.list iP (I ++ rest)
  post := fun (L, S, v, I, rest) args r => ⨆ (emP : ℕ) (iP : ℕ),
    ⌜args = [L.descP, v, emP, iP, I.length] ∧ r = I.length + (lcNew S v I).length⌝ *
    hgAssn L S * Assn.list emP (List.replicate S.capE 0) *
    Assn.list iP (I ++ lcNew S v I ++ rest.drop (lcNew S v I).length)

/-- The state of the walk: the slots `rem` are left, and the list of `I` has its first `len`
entries of `P = I ++ lcNew S v I` written. -/
structure LcWalkInv (S : HGState) (v : ℕ) (I P rem : List ℕ) (len : ℕ) : Prop where
  sll : ValidSLL (rem.headD 0) S.viNext S.incNext rem
  sub : ∀ s ∈ rem, s ∈ S.vSlots v
  drop : P.drop len = (rem.map fun s => S.incE.getD s 0).filter fun e => e ∉ I
  lo : I.length ≤ len
  hi : len ≤ P.length

theorem lcAppendInc_meets {w : ℕ} {p : Program} {f markP : ℕ}
    (hp : p.procs[f]? = some (lcAppendInc markP))
    (hmark : Meets w p markP ((lcMarkListSpec w).withCost fun x _ => 22 * x.2.2.1 + 15)) :
    Meets w p f ((lcAppendIncSpec w).withCost fun x _ =>
      50 * x.2.2.2.1.length + 70 * (x.2.1.vEdges x.2.2.1).length + 100) := by
  sep_enter ⟨L, S, v, I, rest⟩ with hV hv hIE hdeg hw hdesc hvH hiE hviN
  have ⟨hdll, hlenS, hprops⟩ := hV.vDLL v hv
  have hsll := hdll.toValidSLL
  have hlen_vH := hV.len_vIncHead
  have hlen_iE := hV.len_incE
  have hlen_viN := hV.len_viNext
  obtain ⟨N, hN⟩ : ∃ N, N = lcNew S v I := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = I ++ N := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = I ++ rest := ⟨_, rfl⟩
  have hNl : N.length ≤ (S.vEdges v).length := by rw [hN]; exact List.length_filter_le _ _
  have hslen : (S.vSlots v).length = (S.vEdges v).length := by simp [HGState.vEdges]
  have hPlen : P.length = I.length + N.length := by rw [hP, List.length_append]
  have hYlen : Y.length = I.length + rest.length := by rw [hY, List.length_append]
  have hPY : P.length ≤ Y.length := by wr_omega
  have hNlt : ∀ e ∈ N, e < S.capE := fun e he => by
    rw [hN] at he; exact hV.vEdges_lt hv (List.mem_filter.mp he).1
  have hPlt : ∀ e ∈ P, e < S.capE := fun e he => by
    rw [hP] at he
    rcases List.mem_append.mp he with h | h
    · exact hIE e h
    · exact hNlt e h
  have htI : (I ++ rest).take I.length = I := List.take_left' rfl
  wr_set em1 := lcMarks (List.replicate S.capE 0) I 1 with hem1
  have hem1l : em1.length = S.capE := by rw [hem1, length_lcMarks, List.length_replicate]
  have hem1g : ∀ e, em1.getD e 0 = if e ∈ I then 1 else 0 := by
    intro e
    rw [hem1, getD_lcMarks (fun x hx => by simpa using hIE x hx)]
    split_ifs
    · rfl
    · simp
  sep_step from (List.replicate S.capE 0, I ++ rest, I.length, 1)
  rotate_left
  · intro e he; rw [htI] at he; simpa using hIE e he
  try rw [htI]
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
  have hinit : LcWalkInv S v I P (S.vSlots v) I.length :=
    ⟨hsll.head_eq ▸ hsll, fun s hs => hs, by rw [hP, List.drop_left' rfl, hN]; rfl, le_rfl,
      by wr_omega⟩
  -- Registers: [descP, v, emP, iP, iLen, x, vIncHeadP, incEP, viNextP, cur, len, e]
  sep_while (fun (q : List ℕ × ℕ × ℕ) =>
    (⟨[L.descP, v, emP, iP, I.length, 0, L.vIncHeadP, L.incEP, L.viNextP,
       q.1.headD 0, q.2.1, q.2.2],
      LcWalkInv S v I P q.1 q.2.1,
      40 * q.1.length + 22 * P.length + 30,
      [hgAssn L S, Assn.list emP em1, Assn.list iP (P.take q.2.1 ++ Y.drop q.2.1)]⟩ : SInv))
    (fun q => q.1.length)
    from (S.vSlots v, I.length, 0)
    with ⟨rem, len, e_r⟩
  · obtain ⟨hsl, hsub, hdrop, hlo, hhi⟩ := hinv
    cases rem with
    | nil => simp at hcond
    | cons s rest' =>
      dsimp only [List.headD] at *
      have hs_b := hsl.bounds s (List.mem_cons_self ..)
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hsS : s ∈ S.vSlots v := hsub s (List.mem_cons_self ..)
      have he_lt : S.incE.getD s 0 < S.capE :=
        lt_of_lt_of_le (hV.eActive_lt_edgeNext (hprops s hsS).2) hV.edgeNext_le
      have hiE_g : S.incE[s]'(by wr_omega) = S.incE.getD s 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have hem_g : em1[S.incE.getD s 0]'(by wr_omega) = if S.incE.getD s 0 ∈ I then 1 else 0 := by
        have h := hem1g (S.incE.getD s 0)
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at h
        exact h
      have hviN_g : S.viNext[s]'(by wr_omega) = S.viNext.getD s 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have htail : ValidSLL (S.viNext.getD s 0) S.viNext S.incNext rest' := hsl.tail
      have hsub' : ∀ x ∈ rest', x ∈ S.vSlots v := fun x hx => hsub x (List.mem_cons_of_mem s hx)
      rw [List.map_cons, List.filter_cons] at hdrop
      sep_apply (hgOps_assn_unfold L S)
      sep_step; rw [hiE_g] at he; subst he
      sep_step
      · rw [hem_g] at hcond_1
        have heI : S.incE.getD s 0 ∉ I := by
          intro h; rw [ite_eq_left h] at hcond_1; exact absurd hcond_1 (by decide)
        rw [ite_eq_left (by simpa using heI)] at hdrop
        obtain ⟨hlt, hget, hdrop'⟩ := lcDrop_cons hdrop
        have hset : (P.take len ++ Y.drop len).set len (S.incE.getD s 0) =
            P.take (len + 1) ++ Y.drop (len + 1) := by
          rw [← hget]; exact lcEmit_step hlt hPY
        have hlenA : (P.take len ++ Y.drop len).length = Y.length := by
          simp only [List.length_append, List.length_take, List.length_drop]; wr_omega
        sep_step
        sep_step
        rw [hset]
        sep_step; sep_step
        sep_exists (rest', len + 1, S.incE.getD s 0)
        rw [hgOps_assn_unfold]
        sep_entail
        · rw [hviN_g, htail.head_eq]; rfl
        · exact ⟨htail.head_eq ▸ htail, hsub', hdrop', by wr_omega, by wr_omega⟩
      · sep_step; sep_step
        rw [hem_g] at hcond_1
        have heI : S.incE.getD s 0 ∈ I := by
          by_contra h; rw [ite_eq_right h] at hcond_1; exact hcond_1 rfl
        rw [ite_eq_right (by simpa using heI)] at hdrop
        sep_exists (rest', len, S.incE.getD s 0)
        rw [hgOps_assn_unfold]
        sep_entail
        · rw [hviN_g, htail.head_eq]; rfl
        · exact ⟨htail.head_eq ▸ htail, hsub', hdrop, hlo, hhi⟩
  · obtain ⟨hsl, _, hdrop, hlo, hhi⟩ := hinv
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
    sep_apply (show Assn.list iP (P.take P.length ++ Y.drop P.length) =
      Assn.list iP (P ++ rest.drop N.length) by rw [harr])
    have htP : (P ++ rest.drop N.length).take P.length = P := List.take_left' rfl
    sep_step from (em1, P ++ rest.drop N.length, P.length, 0)
    rotate_left
    · intro e he; rw [hem1l]; exact hPlt e (by simpa [htP] using he)
    have hclr : lcMarks em1 ((P ++ rest.drop N.length).take P.length) 0 =
        List.replicate S.capE 0 := by
      rw [htP]
      refine eq_replicate_of_getD (by rw [length_lcMarks, hem1l]) fun e => ?_
      rw [getD_lcMarks (fun x hx => by rw [hem1l]; exact hPlt x hx), hem1g]
      by_cases heP : e ∈ P
      · rw [ite_eq_left heP]
      · have heI : e ∉ I := fun h => heP (hP ▸ List.mem_append_left _ h)
        rw [ite_eq_right heP, ite_eq_right heI]
    rw [hclr]
    subst hP hN
    sep_run

end MinorDecomp
