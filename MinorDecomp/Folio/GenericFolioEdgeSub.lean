module

public import MinorDecomp.Folio.GenericFolioSubTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime canonical row-table generator for `[KPS, Lemma 8.1]`

This file builds on `MinorDecomp.Folio.GenericFolioSubTable` to implement and verify
`gfEmitEdgeSubsets`, `gfGenRowTable`, and the deterministic linkable module `gfTablesMod`
generating both `subTable k δ` and `rowTable k δ` at run time from `(k, δ)`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Emits all `2 ^ E` edge subsets for one `(rN, assign)` with pre-encoded `constBuf[0..constLen-1]`
into `tbl[pos..]`, updating `outMeta[0..1] := [pos', numRows']`. -/
wram_def gfEmitEdgeSubsets (copySliceP fillP odomP : ℕ)
    (E, pairsU, pairsV, eBits, constBuf, constLen, tbl, pos, numRows, outMeta) {
  x := fillP(eBits, E, 0)
  done := 0
  while done == 0 {
    x := copySliceP(constBuf, 0, tbl, pos, constLen)
    pos := pos + constLen
    ec := 0
    for i in 0 .. E {
      if mem[eBits + i] == 1 {
        ec := ec + 1
      }
    }
    mem[tbl + pos] := ec
    pos := pos + 1
    for i in 0 .. E {
      if mem[eBits + i] == 1 {
        mem[tbl + pos] := mem[pairsU + i]
        mem[tbl + pos + 1] := mem[pairsV + i]
        pos := pos + 2
      }
    }
    numRows := numRows + 1
    has := odomP(E, 2, eBits)
    if has == 0 {
      done := 1
    }
  }
  mem[outMeta] := pos
  mem[outMeta + 1] := numRows
  return 0
}

/-- Flat encoding emitted by `gfEmitEdgeSubsets` for a given `constWords` and list of pairs `ps`. -/
def emitEdgeSubsetsWords (constWords : List ℕ) (ps : List (ℕ × ℕ)) : List ℕ :=
  (allSublists ps).flatMap fun es =>
    constWords ++ es.length :: es.flatMap (fun e => [e.1, e.2])

def gfEmitEdgeSubsetsSpec (w : ℕ) :
    Spec (List (ℕ × ℕ) × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (ps, constWords, tbl0, pos0, numRows0) args =>
    ⨆ (pU : ℕ) (pV : ℕ) (eBitsA : ℕ) (cbA : ℕ) (tblA : ℕ) (omA : ℕ),
    let emitted := emitEdgeSubsetsWords constWords ps
    ⌜args = [ps.length, pU, pV, eBitsA, cbA, constWords.length, tblA, pos0, numRows0, omA] ∧
      pos0 + emitted.length ≤ tbl0.length ∧
      tblA + tbl0.length < 2 ^ w ∧
      pU + ps.length < 2 ^ w ∧ pV + ps.length < 2 ^ w ∧
      eBitsA + ps.length < 2 ^ w ∧ cbA + constWords.length < 2 ^ w ∧
      omA + 2 < 2 ^ w ∧ numRows0 + (allSublists ps).length + 1 < 2 ^ w ∧
      ps.length + 4 < 2 ^ w ∧ (∀ p ∈ ps, p.1 < 2 ^ w ∧ p.2 < 2 ^ w)⌝ *
    Assn.list pU (ps.map Prod.fst) *
    Assn.list pV (ps.map Prod.snd) *
    Assn.block eBitsA ps.length *
    Assn.list cbA constWords *
    Assn.list tblA tbl0 *
    Assn.block omA 2
  post := fun (ps, constWords, tbl0, pos0, numRows0) args res =>
    ⨆ (pU : ℕ) (pV : ℕ) (eBitsA : ℕ) (cbA : ℕ) (tblA : ℕ) (omA : ℕ),
    let emitted := emitEdgeSubsetsWords constWords ps
    ⌜args = [ps.length, pU, pV, eBitsA, cbA, constWords.length, tblA, pos0, numRows0, omA] ∧
      res = 0⌝ *
    Assn.list pU (ps.map Prod.fst) *
    Assn.list pV (ps.map Prod.snd) *
    Assn.block eBitsA ps.length *
    Assn.list cbA constWords *
    Assn.list tblA (tbl0.take pos0 ++ emitted ++ tbl0.drop (pos0 + emitted.length)) *
    Assn.list omA [pos0 + emitted.length, numRows0 + (allSublists ps).length]

def gfEmitEdgeSubsetsCost (E constLen : ℕ) : ℕ :=
  2 ^ E * (30 * constLen + 210 * E + 240) + 30 * E + 120

private lemma flatMap_pair_length (l : List (ℕ × ℕ)) :
    (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; wr_omega

private lemma selectByBits_take {α : Type*} (l : List α) (bs : List ℕ) (hbl : bs.length = l.length)
    (i : ℕ) (hi : i < l.length) :
    selectByBits (l.take (i + 1)) (bs.take (i + 1)) =
      selectByBits (l.take i) (bs.take i) ++ if bs[i]'(by wr_omega) = 1 then [l[i]'hi] else [] := by
  induction i generalizing l bs with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons a t =>
      cases bs with
      | nil => simp at hbl
      | cons b bs' =>
        simp only [List.take_succ_cons, List.take_zero, selectByBits, List.getElem_cons_zero, List.nil_append]
        by_cases hb : b = 1 <;> simp [hb]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a t =>
      cases bs with
      | nil => simp at hbl
      | cons b bs' =>
        simp only [List.take_succ_cons, selectByBits, List.getElem_cons_succ]
        rw [ih t bs' (by simpa using hbl) (by simpa using hi)]
        by_cases hb : b = 1 <;> simp [hb]

private lemma selectByBits_length_le {α : Type*} (l : List α) (bs : List ℕ) :
    (selectByBits l bs).length ≤ l.length := by
  induction l generalizing bs with
  | nil => simp [selectByBits]
  | cons a t ih =>
    cases bs with
    | nil => simp [selectByBits]
    | cons b bs' =>
      simp only [selectByBits, List.length_cons]
      split_ifs
      · simp only [List.length_cons]; have := ih bs'; wr_omega
      · have := ih bs'; wr_omega

set_option maxHeartbeats 1400000 in
theorem gfEmitEdgeSubsets_meets {w : ℕ} {prog : Program} {f copySliceP fillP odomP : ℕ}
    (hp : prog.procs[f]? = some (gfEmitEdgeSubsets copySliceP fillP odomP))
    (hcopy : Meets w prog copySliceP ((copySliceSpec w).withCost fun x _ => 25 * x.2.2.2.2 + 20))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hodom : Meets w prog odomP ((gfOdomNextSpec w).withCost fun x _ => gfOdomNextCost x.1)) :
    Meets w prog f ((gfEmitEdgeSubsetsSpec w).withCost fun x _ =>
      gfEmitEdgeSubsetsCost x.1.length x.2.1.length) := by
  sep_enter ⟨ps, constWords, tbl0, pos0, numRows0⟩ with hposFit htblW hpUW hpVW hebW hcbW homW hnrW hpsW hps_lt
  wr_set E := ps.length
  wr_set allBs := allLists 2 E
  have hallBs_len : allBs.length = 2 ^ E := allLists_length 2 E
  have hallSub_len : (allSublists ps).length = 2 ^ E := allSublists_length ps
  have h1w : 1 < 2 ^ w := by wr_omega
  have h2w : 2 < 2 ^ w := by wr_omega
  let rowEnc (bs : List ℕ) : List ℕ :=
    let es := selectByBits ps bs
    constWords ++ es.length :: es.flatMap (fun e => [e.1, e.2])
  have hem_eq : emitEdgeSubsetsWords constWords ps = allBs.flatMap rowEnc := by
    unfold emitEdgeSubsetsWords
    rw [allSublists_eq_map_selectByBits, List.flatMap_map]
  refine se_unpack_block (pre := [Assn.list pU (ps.map Prod.fst), Assn.list pV (ps.map Prod.snd)])
    (post := [Assn.list cbA constWords, Assn.list tblA tbl0, Assn.block omA 2]) fun eb0 heb0L => ?_
  sep_step from (eb0, 0) -- fillP(eBits, E, 0)
  rw [heb0L]
  have hhead_bs : allBs[0]'(by rw [hallBs_len]; exact Nat.pos_of_ne_zero (by positivity)) = List.replicate E 0 := by
    have hh := allLists_head (base := 2) (len := E) (by wr_omega)
    rw [head?_eq_getElem?_zero, List.getElem?_eq_getElem (by rw [allLists_length]; exact Nat.pos_of_ne_zero (by positivity))] at hh
    exact Option.some.inj hh
  sep_step -- done := 0
  have htbl0_eq : tbl0 = tbl0.take pos0 ++ (allBs.take 0).flatMap rowEnc ++ tbl0.drop (pos0 + ((allBs.take 0).flatMap rowEnc).length) := by
    simp
  sep_apply (congrArg (Assn.list tblA) htbl0_eq)
  sep_while
    (fun (st : ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ) =>
      let idx := st.1; let done := st.2.1; let bs := st.2.2.1; let ec_ := st.2.2.2.1
      let i_ := st.2.2.2.2.1; let has_ := st.2.2.2.2.2
      let pref := (allBs.take idx).flatMap rowEnc
      ⟨[E, pU, pV, eBitsA, cbA, constWords.length, tblA, pos0 + pref.length, numRows0 + idx, omA, 0, done, ec_, i_, has_],
       idx ≤ allBs.length ∧
         (done = 0 → ∃ hi : idx < allBs.length, bs = allBs[idx]'hi) ∧
         (done ≠ 0 → idx = allBs.length ∧ bs.length = E),
       (allBs.length - idx) * (30 * constWords.length + 210 * E + 240) + 40,
       [Assn.list pU (ps.map Prod.fst),
        Assn.list pV (ps.map Prod.snd),
        Assn.list eBitsA bs,
        Assn.list cbA constWords,
        Assn.list tblA (tbl0.take pos0 ++ pref ++ tbl0.drop (pos0 + pref.length)),
        Assn.block omA 2]⟩)
    (fun st => if st.2.1 = 0 then allBs.length - st.1 + 1 else 0)
    from (0, 0, List.replicate E 0, 0, 0, 0)
    with ⟨idx, done, bs, ec_, i_, has_⟩
  · obtain ⟨hidx_lt, hbs_eq⟩ := hinv_1 (by wr_omega)
    have hbs_mem : bs ∈ allLists 2 E := hbs_eq ▸ List.getElem_mem hidx_lt
    have hbs_info : bs.length = E ∧ ∀ b ∈ bs, b < 2 := by
      have hgo : ∀ l len, l ∈ allLists 2 len → l.length = len ∧ ∀ b ∈ l, b < 2 := by
        intro l len; induction len generalizing l with
        | zero => simp [allLists]; rintro rfl; simp
        | succ len ihl =>
          simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map]
          rintro ⟨a, ha, t, ht, rfl⟩
          obtain ⟨hl, hlt⟩ := ihl t ht
          exact ⟨by simp [hl], fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [ha, hlt x hx]⟩
      exact hgo bs E hbs_mem
    wr_set pref := (allBs.take idx).flatMap rowEnc
    wr_set curRow := rowEnc bs
    have hpref_add_le : pref.length + curRow.length ≤ (emitEdgeSubsetsWords constWords ps).length := by
      rw [hem_eq]
      have htk : (allBs.take (idx + 1)).flatMap rowEnc = pref ++ curRow := by
        rw [List.take_succ_eq_append_getElem hidx_lt, List.flatMap_append, List.flatMap_singleton, ← hbs_eq]
      rw [← List.length_append, ← htk]
      have hsub := List.take_sublist (idx + 1) allBs
      exact (hsub.flatMap rowEnc).length_le
    have htbl_cur_len : (tbl0.take pos0 ++ pref ++ tbl0.drop (pos0 + pref.length)).length = tbl0.length := by
      simp only [List.length_append, List.length_take, List.length_drop]; wr_omega
    have hcopy_fit : pos0 + pref.length + constWords.length ≤ (tbl0.take pos0 ++ pref ++ tbl0.drop (pos0 + pref.length)).length := by
      have : constWords.length ≤ curRow.length := by simp [curRow, rowEnc]
      wr_omega
    sep_step from (constWords, tbl0.take pos0 ++ pref ++ tbl0.drop (pos0 + pref.length), 0, pos0 + pref.length, constWords.length)
    have htbl_after_cb :
        (tbl0.take pos0 ++ pref ++ tbl0.drop (pos0 + pref.length)).take (pos0 + pref.length) ++
        (constWords.drop 0).take constWords.length ++
        (tbl0.take pos0 ++ pref ++ tbl0.drop (pos0 + pref.length)).drop (pos0 + pref.length + constWords.length) =
        tbl0.take pos0 ++ (pref ++ constWords) ++ tbl0.drop (pos0 + pref.length + constWords.length) := by
      have h1len : (tbl0.take pos0 ++ pref).length = pos0 + pref.length := by simp; wr_omega
      rw [List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega),
        List.drop_zero, List.take_of_length_le le_rfl,
        List.drop_append, h1len, List.drop_eq_nil_of_le (by wr_omega), List.nil_append, List.drop_drop,
        show pos0 + pref.length + (pos0 + pref.length + constWords.length - (pos0 + pref.length)) =
          pos0 + pref.length + constWords.length by wr_omega]
      simp [List.append_assoc]
    sep_apply (congrArg (Assn.list tblA) htbl_after_cb)
    have hpos_cb_w : pos0 + pref.length + constWords.length < 2 ^ w := by
      have : constWords.length ≤ curRow.length := by simp [curRow, rowEnc]
      wr_omega
    sep_step -- pos := pos + constLen
    sep_step -- ec := 0
    -- Loop 1: count `ec = (selectByBits ps bs).length`
    sep_for fun i =>
      let sel := selectByBits (ps.take i) (bs.take i)
      ⟨[E, pU, pV, eBitsA, cbA, constWords.length, tblA, pos0 + pref.length + constWords.length,
        numRows0 + idx, omA, 0, 0, sel.length, i, has_],
       True,
       30 * (E - i) + (allBs.length - (idx + 1)) * (30 * constWords.length + 210 * E + 240) + 155 * E + 170,
       [Assn.list pU (ps.map Prod.fst),
        Assn.list pV (ps.map Prod.snd),
        Assn.list eBitsA bs,
        Assn.list cbA constWords,
        Assn.list tblA (tbl0.take pos0 ++ (pref ++ constWords) ++ tbl0.drop (pos0 + pref.length + constWords.length)),
        Assn.block omA 2]⟩
    · have hsel_le : (selectByBits (ps.take i) (bs.take i)).length ≤ i := by
        calc _ ≤ (ps.take i).length := selectByBits_length_le ..
          _ ≤ i := List.length_take_le ..
      sep_step -- if mem[eBits + i] == 1
      · sep_step -- ec := ec + 1
        · rw [selectByBits_take ps bs hbs_info.1 i hhi]; simp [hcond_1]
      · sep_step -- skip
        · rw [selectByBits_take ps bs hbs_info.1 i hhi]; simp [hcond_1]
    have hsel_full : selectByBits (ps.take E) (bs.take E) = selectByBits ps bs := by
      rw [List.take_of_length_le le_rfl, List.take_of_length_le (by wr_omega)]
    rw [hsel_full]
    wr_set es := selectByBits ps bs
    have hes_le : es.length ≤ E := selectByBits_length_le ps bs
    have hcur_len_eq : curRow.length = constWords.length + 1 + 2 * es.length := by
      have hf := flatMap_pair_length es
      dsimp only [curRow, rowEnc]
      simp only [List.length_append, List.length_cons]
      change constWords.length + ((es.flatMap fun e => [e.1, e.2]).length + 1) = _
      wr_omega
    have hlen_tbl2 : (tbl0.take pos0 ++ (pref ++ constWords) ++ tbl0.drop (pos0 + pref.length + constWords.length)).length = tbl0.length := by
      simp only [List.length_append, List.length_take, List.length_drop]; wr_omega
    sep_step -- mem[tbl + pos] := ec
    have hset_ec :
        (tbl0.take pos0 ++ (pref ++ constWords) ++ tbl0.drop (pos0 + pref.length + constWords.length)).set
          (pos0 + pref.length + constWords.length) es.length =
        tbl0.take pos0 ++ (pref ++ constWords ++ [es.length]) ++ tbl0.drop (pos0 + pref.length + constWords.length + 1) := by
      have h1len : (tbl0.take pos0 ++ (pref ++ constWords)).length = pos0 + pref.length + constWords.length := by
        simp; wr_omega
      rw [list_set_append_right_eq _ _ (by wr_omega), h1len, Nat.sub_self,
        List.drop_eq_getElem_cons (by wr_omega), List.set_cons_zero, List.append_assoc, List.append_assoc]
      simp
    sep_apply (congrArg (Assn.list tblA) hset_ec)
    sep_step -- pos := pos + 1
    have htbl_loop2 :
        tbl0.take pos0 ++ (pref ++ constWords ++ [es.length]) ++ tbl0.drop (pos0 + pref.length + constWords.length + 1) =
        tbl0.take pos0 ++ (pref ++ constWords ++ es.length :: (selectByBits (ps.take 0) (bs.take 0)).flatMap (fun e => [e.1, e.2])) ++
          tbl0.drop (pos0 + (pref ++ constWords ++ es.length :: (selectByBits (ps.take 0) (bs.take 0)).flatMap (fun e => [e.1, e.2])).length) := by
      simp [selectByBits, Nat.add_assoc]
    sep_apply (congrArg (Assn.list tblA) htbl_loop2)
    -- Loop 2: emit selected edges `(u, v)`
    sep_for fun i =>
      let sel := selectByBits (ps.take i) (bs.take i)
      let eW := sel.flatMap fun e => [e.1, e.2]
      let curW := pref ++ constWords ++ es.length :: eW
      ⟨[E, pU, pV, eBitsA, cbA, constWords.length, tblA, pos0 + curW.length,
        numRows0 + idx, omA, 0, 0, es.length, i, has_],
       True,
       50 * (E - i) + (allBs.length - (idx + 1)) * (30 * constWords.length + 210 * E + 240) + 85 * E + 130,
       [Assn.list pU (ps.map Prod.fst),
        Assn.list pV (ps.map Prod.snd),
        Assn.list eBitsA bs,
        Assn.list cbA constWords,
        Assn.list tblA (tbl0.take pos0 ++ curW ++ tbl0.drop (pos0 + curW.length)),
        Assn.block omA 2]⟩
    · wr_set sel := selectByBits (ps.take i) (bs.take i)
      wr_set eW := sel.flatMap fun e => [e.1, e.2]
      wr_set curW := pref ++ constWords ++ es.length :: eW
      have hsel_sub : sel.Sublist es := by
        have hgo : ∀ (l : List (ℕ × ℕ)) (b : List ℕ) (m : ℕ), (selectByBits (l.take m) (b.take m)).Sublist (selectByBits l b) := by
          intro l b m; induction m generalizing l b with
          | zero => simp [selectByBits]
          | succ m ihm =>
            cases l with
            | nil => simp [selectByBits]
            | cons a t =>
              cases b with
              | nil => simp [selectByBits]
              | cons b0 bs0 =>
                simp only [List.take_succ_cons, selectByBits]
                split_ifs
                · exact (ihm t bs0).cons_cons a
                · exact ihm t bs0
        exact hgo ps bs i
      have heW_len : eW.length = 2 * sel.length := flatMap_pair_length sel
      have hcurW_len : curW.length = pref.length + constWords.length + 1 + 2 * sel.length := by
        simp [curW, heW_len]; wr_omega
      sep_step -- if mem[eBits + i] == 1
      · have hsel1 : selectByBits (ps.take (i + 1)) (bs.take (i + 1)) = sel ++ [ps[i]'hhi] := by
          rw [selectByBits_take ps bs hbs_info.1 i hhi]; simp [hcond_1, sel]
        have hsel1_le : sel.length + 1 ≤ es.length := by
          have hsub1 : (selectByBits (ps.take (i + 1)) (bs.take (i + 1))).Sublist es := by
            have hgo : ∀ (l : List (ℕ × ℕ)) (b : List ℕ) (m : ℕ), (selectByBits (l.take m) (b.take m)).Sublist (selectByBits l b) := by
              intro l b m; induction m generalizing l b with
              | zero => simp [selectByBits]
              | succ m ihm =>
                cases l with
                | nil => simp [selectByBits]
                | cons a t =>
                  cases b with
                  | nil => simp [selectByBits]
                  | cons b0 bs0 =>
                    simp only [List.take_succ_cons, selectByBits]
                    split_ifs
                    · exact (ihm t bs0).cons_cons a
                    · exact ihm t bs0
            exact hgo ps bs (i + 1)
          have := hsub1.length_le
          rw [hsel1, List.length_append, List.length_singleton] at this; exact this
        have hlen_t : (tbl0.take pos0 ++ curW ++ tbl0.drop (pos0 + curW.length)).length = tbl0.length := by
          simp only [List.length_append, List.length_take, List.length_drop]; wr_omega
        have hpu_get : (ps.map Prod.fst)[i]'(by simp; exact hhi) = (ps[i]'hhi).1 := List.getElem_map ..
        have hpv_get : (ps.map Prod.snd)[i]'(by simp; exact hhi) = (ps[i]'hhi).2 := List.getElem_map ..
        have hpu_lt := (hps_lt _ (List.getElem_mem hhi)).1
        have hpv_lt := (hps_lt _ (List.getElem_mem hhi)).2
        sep_step -- mem[tbl + pos] := mem[pairsU + i]
        sep_step -- mem[tbl + pos + 1] := mem[pairsV + i]
        have hset2 :
            ((tbl0.take pos0 ++ curW ++ tbl0.drop (pos0 + curW.length)).set (pos0 + curW.length) (ps[i]'hhi).1).set
              (pos0 + curW.length + 1) (ps[i]'hhi).2 =
            tbl0.take pos0 ++ (pref ++ constWords ++ es.length :: (eW ++ [(ps[i]'hhi).1, (ps[i]'hhi).2])) ++
              tbl0.drop (pos0 + (pref ++ constWords ++ es.length :: (eW ++ [(ps[i]'hhi).1, (ps[i]'hhi).2])).length) := by
          have h1len : (tbl0.take pos0 ++ curW).length = pos0 + curW.length := by simp; wr_omega
          have hd1 : tbl0.drop (pos0 + curW.length) =
              tbl0[pos0 + curW.length]'(by wr_omega) :: tbl0[pos0 + curW.length + 1]'(by wr_omega) ::
                tbl0.drop (pos0 + curW.length + 2) := by
            rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons (by wr_omega)]
          rw [list_set_append_right_eq _ _ (by wr_omega), h1len, Nat.sub_self, hd1, List.set_cons_zero,
            list_set_append_right_eq _ _ (by wr_omega), h1len,
            show pos0 + curW.length + 1 - (pos0 + curW.length) = 1 by wr_omega,
            List.set_cons_succ, List.set_cons_zero]
          simp [curW, List.append_assoc, Nat.add_assoc]
        have hset2' :
            ((tbl0.take pos0 ++ curW ++ tbl0.drop (pos0 + curW.length)).set (pos0 + curW.length) (ps[i]'hhi).1).set
              (pos0 + curW.length + 1) (ps[i]'hhi).2 =
            tbl0.take pos0 ++ (pref ++ constWords ++ es.length :: (selectByBits (ps.take (i + 1)) (bs.take (i + 1))).flatMap (fun e => [e.1, e.2])) ++
              tbl0.drop (pos0 + (pref ++ constWords ++ es.length :: (selectByBits (ps.take (i + 1)) (bs.take (i + 1))).flatMap (fun e => [e.1, e.2])).length) := by
          rw [hsel1, List.flatMap_append, List.flatMap_singleton]; exact hset2
        sep_apply (congrArg (Assn.list tblA) hset2')
        sep_step -- pos := pos + 2
        · rw [hsel1, List.flatMap_append, List.flatMap_singleton]; simp [curW]; wr_omega
      · have hsel1 : selectByBits (ps.take (i + 1)) (bs.take (i + 1)) = sel := by
          rw [selectByBits_take ps bs hbs_info.1 i hhi]; simp [hcond_1, sel]
        sep_step -- skip
        · rw [hsel1]
        · rw [hsel1]
    -- End of edge emission for row `idx`
    have hpref1 : pref ++ constWords ++ es.length :: (selectByBits (ps.take E) (bs.take E)).flatMap (fun e => [e.1, e.2]) =
        (allBs.take (idx + 1)).flatMap rowEnc := by
      rw [hsel_full, List.take_succ_eq_append_getElem hidx_lt, List.flatMap_append,
        List.flatMap_singleton, ← hbs_eq, List.append_assoc]
    sep_apply (congrArg (fun l => Assn.list tblA (tbl0.take pos0 ++ l ++ tbl0.drop (pos0 + l.length))) hpref1)
    sep_step -- numRows := numRows + 1
    sep_step from (E, 2, bs) -- has := odomP(E, 2, eBits)
    have hod_step : odomNext 2 E bs = allBs[idx + 1]? := by
      rw [hbs_eq]; exact odomNext_allLists (by wr_omega) idx hidx_lt
    sep_step -- if has == 0
    · have hnone : odomNext 2 E bs = none := by
        rcases (by assumption : (has = 1 ∧ _) ∨ (has = 0 ∧ _)) with ⟨h1, _⟩ | ⟨_, h2⟩
        · wr_omega
        · exact h2
      have hge : allBs.length ≤ idx + 1 := by
        rw [hod_step] at hnone; exact List.getElem?_eq_none_iff.mp hnone
      have hbs_same : (odomNext 2 E bs).getD bs = bs := by rw [hnone]; rfl
      sep_apply (congrArg (Assn.list eBitsA) hbs_same)
      sep_step -- done := 1
      · unfold gfOdomNextCost; push_cast; wr_linarith
      · rw [hpref1]
      · simp [hcond]
    · obtain ⟨nxt, hsome⟩ : ∃ nxt, odomNext 2 E bs = some nxt := by
        rcases (by assumption : (has = 1 ∧ _) ∨ (has = 0 ∧ _)) with ⟨_, h1⟩ | ⟨h0, _⟩
        · exact h1
        · wr_omega
      have hlt1 : idx + 1 < allBs.length := by
        by_contra hc
        have hnone : allBs[idx + 1]? = none := List.getElem?_eq_none (by wr_omega)
        rw [hod_step, hnone] at hsome; cases hsome
      have hnxt_eq : nxt = allBs[idx + 1]'hlt1 := by
        rw [hod_step, List.getElem?_eq_getElem hlt1] at hsome
        exact (Option.some.inj hsome).symm
      have hbs_nxt : (odomNext 2 E bs).getD bs = allBs[idx + 1]'hlt1 := by
        rw [hsome, Option.getD_some, hnxt_eq]
      sep_apply (congrArg (Assn.list eBitsA) hbs_nxt)
      sep_step -- skip
      · unfold gfOdomNextCost; push_cast; wr_linarith
      · rw [hpref1]
      · simp [hcond]; wr_omega
      · exact fun _ => ⟨hlt1, rfl⟩
    · simp [hpos, selectByBits]; wr_omega
  -- Loop exit: `idx = allBs.length`
  obtain ⟨hidx_eq, hbs_len⟩ := hinv_2 (by wr_omega)
  subst idx
  have htake_all : (allBs.take allBs.length).flatMap rowEnc = emitEdgeSubsetsWords constWords ps := by
    rw [List.take_of_length_le le_rfl, hem_eq]
  sep_apply (congrArg (fun l => Assn.list tblA (tbl0.take pos0 ++ l ++ tbl0.drop (pos0 + l.length))) htake_all)
  sep_apply (Assn.list_le_block (a := eBitsA) hbs_len)
  refine se_unpack_block (pre := [Assn.list pU (ps.map Prod.fst), Assn.list pV (ps.map Prod.snd),
    Assn.block eBitsA E, Assn.list cbA constWords,
    Assn.list tblA (tbl0.take pos0 ++ emitEdgeSubsetsWords constWords ps ++ tbl0.drop (pos0 + (emitEdgeSubsetsWords constWords ps).length))])
    (post := []) fun om0 hom0 => ?_
  rcases om0 with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> simp at hom0
  sep_step -- mem[outMeta] := pos
  sep_step -- mem[outMeta + 1] := numRows
  sep_step -- return 0
  · rw [htake_all, hallBs_len, hallSub_len]; rfl
  · unfold gfEmitEdgeSubsetsCost; rw [hallBs_len]; push_cast; wr_linarith
  · exact fun _ => ⟨by rw [hallBs_len]; exact Nat.pos_of_ne_zero (by positivity), hhead_bs.symm⟩

end

end MinorDecomp
