module

public import MinorDecomp.Folio.LiftLocalPartsAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Verified `extractLocalRow` Part 2b (`emitOnePartLabel`, `emitLocalLabels`, `extractLocalRowDecomp`)

Completes the verified decomposition of `extractLocalRow` (Lemma 14.2, Section 14)
started in `LiftLocalProofAlgo.lean` and `LiftLocalPartsAlgo.lean`, proving
`extractLocalRowDecomp_meets` with the exact `extractLocalRowSpec` from `LiftLocalAlgo.lean`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `emitOnePartLabelProg` and `emitLocalLabelsProg` -/

wram_def emitOnePartLabelProg (a_i, idx, partOfOut, outPtr) {
  out := outPtr + 1
  cnt := 0
  p := 0
  while p < a_i {
    pp := mem[partOfOut + p]
    if pp == idx {
      mem[out] := p
      out := out + 1
      cnt := cnt + 1
    } else {
      skip
    }
    p := p + 1
  }
  mem[outPtr] := cnt
  return out
}

def emitOnePartLabelSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (a_i, n_i, idx, partOf, cap) args => ⨆ (partOfOut : ℕ) (outPtr : ℕ),
    let curFull := (List.range a_i).filter fun p => partOf.getD p n_i == idx
    ⌜args = [a_i, idx, partOfOut, outPtr] ∧
      a_i ≤ n_i ∧ partOf.length = n_i ∧
      1 + curFull.length ≤ cap ∧
      partOfOut + n_i < 2 ^ w ∧ outPtr + cap < 2 ^ w ∧
      n_i * 2 + a_i + 4 < 2 ^ w ∧ idx < 2 ^ w⌝ *
    Assn.list partOfOut partOf *
    Assn.block outPtr cap
  post := fun (a_i, n_i, idx, partOf, cap) args outEnd => ⨆ (partOfOut : ℕ) (outPtr : ℕ),
    let curFull := (List.range a_i).filter fun p => partOf.getD p n_i == idx
    let enc := encList curFull
    ⌜args = [a_i, idx, partOfOut, outPtr] ∧
      outEnd = outPtr + enc.length ∧ enc.length ≤ cap⌝ *
    Assn.list partOfOut partOf *
    Assn.list outPtr enc *
    Assn.block (outPtr + enc.length) (cap - enc.length)

def emitOnePartLabelCost (a_i : ℕ) : ℕ := 55 * a_i + 45

set_option maxHeartbeats 600000 in
theorem emitOnePartLabel_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some emitOnePartLabelProg) :
    Meets w prog f ((emitOnePartLabelSpec w).withCost fun x _ => emitOnePartLabelCost x.1) := by
  sep_enter ⟨a_i, n_i, idx, partOf, cap⟩ with ha_le hpo_len hcap_ge hpoW houtW hnW hidxW
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set curFull := (List.range a_i).filter fun p => partOf.getD p n_i == idx
  have hcurFull_le : curFull.length ≤ a_i := by
    simpa [curFull] using List.length_filter_le (fun p => partOf.getD p n_i == idx) (List.range a_i)
  sep_apply (show Assn.block outPtr cap =
      Assn.block outPtr 1 *
      Assn.list (outPtr + 1) ((List.range 0).filter fun q => partOf.getD q n_i == idx) *
      Assn.block (outPtr + 1 + ((List.range 0).filter fun q => partOf.getD q n_i == idx).length)
        (cap - 1 - ((List.range 0).filter fun q => partOf.getD q n_i == idx).length) by
    simp only [List.range_zero, List.filter_nil, List.length_nil, Assn.list_nil, mul_one, Nat.add_zero, Nat.sub_zero]
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_step -- out := outPtr + 1
  sep_step -- cnt := 0
  sep_step -- p := 0
  sep_while
    (fun (st : ℕ × ℕ) =>
      let p := st.1; let pp_ := st.2
      let cur := (List.range p).filter fun q => partOf.getD q n_i == idx
      ⟨[a_i, idx, partOfOut, outPtr, outPtr + 1 + cur.length, cur.length, p, pp_],
       p ≤ a_i,
       55 * (a_i - p) + 20,
       [Assn.list partOfOut partOf, Assn.block outPtr 1, Assn.list (outPtr + 1) cur,
        Assn.block (outPtr + 1 + cur.length) (cap - 1 - cur.length)]⟩)
    (fun st => a_i - st.1)
    from (0, 0)
    with ⟨p, pp_⟩
  · have hp_lt : p < a_i := by wr_omega
    wr_set cur := (List.range p).filter fun q => partOf.getD q n_i == idx
    have hpp_eq : partOf.getD p n_i = partOf[p]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    sep_step -- pp := mem[partOfOut + p]
    sep_step -- if pp == idx
    · have hcur_succ : ((List.range (p + 1)).filter fun q => partOf.getD q n_i == idx) = cur ++ [p] := by
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hpp_eq]
        simp [cur, hcond_1]
      have hcur_lt_full : cur.length < curFull.length := by
        have hsp : List.range a_i = List.range (p + 1) ++ (List.range (a_i - (p + 1))).map ((p + 1) + ·) := by
          apply List.ext_getElem (by simp; wr_omega); intro i hi _
          by_cases h1 : i < p + 1
          · rw [List.getElem_append_left (by simp; wr_omega)]; simp
          · rw [List.getElem_append_right (by simp; wr_omega)]; simp; wr_omega
        have : curFull = (cur ++ [p]) ++ ((List.range (a_i - (p + 1))).map ((p + 1) + ·)).filter (fun q => partOf.getD q n_i == idx) := by
          simp [curFull, ← hcur_succ, hsp, List.filter_append]
        rw [this, List.length_append, List.length_append, List.length_singleton]; wr_omega
      sep_apply (show Assn.block (outPtr + 1 + cur.length) (cap - 1 - cur.length) =
          Assn.block (outPtr + 1 + cur.length) 1 *
          Assn.block (outPtr + 1 + cur.length + 1) (cap - 1 - cur.length - 1) by
        rw [← Assn.block_add]; congr 1; wr_omega)
      refine se_unpack_block (pre := [Assn.list partOfOut partOf, Assn.block outPtr 1, Assn.list (outPtr + 1) cur])
        (post := [Assn.block (outPtr + 1 + cur.length + 1) (cap - 1 - cur.length - 1)])
        fun cell0 hcell0 => ?_
      sep_step; sep_step -- mem[out] := p
      sep_apply (show Assn.list (outPtr + 1) cur *
          Assn.list (outPtr + 1 + cur.length) (cell0.set 0 p) =
          Assn.list (outPtr + 1) ((List.range (p + 1)).filter fun q => partOf.getD q n_i == idx) by
        have hc : cell0.set 0 p = [p] := by
          cases cell0 with | nil => simp at hcell0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hcell0
        rw [hc, ← Assn.list_append, ← hcur_succ])
      sep_apply (show Assn.block (outPtr + 1 + cur.length + 1) (cap - 1 - cur.length - 1) =
          Assn.block (outPtr + 1 + ((List.range (p + 1)).filter fun q => partOf.getD q n_i == idx).length)
            (cap - 1 - ((List.range (p + 1)).filter fun q => partOf.getD q n_i == idx).length) by
        rw [hcur_succ, List.length_append, List.length_singleton]; congr 1)
      sep_step; sep_step -- out := out + 1
      sep_step -- cnt := cnt + 1
      sep_step -- p := p + 1
      · rw [hcur_succ, List.length_append, List.length_singleton]; wr_omega
      · rw [hcur_succ, List.length_append, List.length_singleton]; exact hcnt
    · have hcur_succ : ((List.range (p + 1)).filter fun q => partOf.getD q n_i == idx) = cur := by
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hpp_eq]
        simp [cur, hcond_1]
      sep_apply (show Assn.list (outPtr + 1) cur =
          Assn.list (outPtr + 1) ((List.range (p + 1)).filter fun q => partOf.getD q n_i == idx) by rw [hcur_succ])
      sep_apply (show Assn.block (outPtr + 1 + cur.length) (cap - 1 - cur.length) =
          Assn.block (outPtr + 1 + ((List.range (p + 1)).filter fun q => partOf.getD q n_i == idx).length)
            (cap - 1 - ((List.range (p + 1)).filter fun q => partOf.getD q n_i == idx).length) by rw [hcur_succ])
      sep_step -- skip
      sep_step -- p := p + 1
      · rw [hcur_succ]
      · rw [hcur_succ]
  · have hpeq : p = a_i := by wr_omega
    subst p
    refine se_unpack_block (pre := [Assn.list partOfOut partOf])
      (post := [Assn.list (outPtr + 1) curFull,
        Assn.block (outPtr + 1 + curFull.length) (cap - 1 - curFull.length)])
      fun cntCell hcntCell => ?_
    sep_step -- mem[outPtr] := cnt
    sep_apply (show Assn.list outPtr (cntCell.set 0 curFull.length) *
        Assn.list (outPtr + 1) curFull = Assn.list outPtr (encList curFull) by
      have hc : cntCell.set 0 curFull.length = [curFull.length] := by
        cases cntCell with | nil => simp at hcntCell | cons _ t => cases t with | nil => simp | cons _ _ => simp at hcntCell
      rw [hc]
      unfold encList
      rw [show curFull.length :: curFull = [curFull.length] ++ curFull from rfl, Assn.list_append]
      simp)
    sep_apply (show Assn.block (outPtr + 1 + curFull.length) (cap - 1 - curFull.length) =
        Assn.block (outPtr + (encList curFull).length) (cap - (encList curFull).length) by
      simp only [encList, List.length_cons]; congr 1 <;> wr_omega)
    sep_step -- return out
    · dsimp only [curFull] at hcap_ge ⊢; simp only [encList, List.length_cons]; wr_omega
    · dsimp only [curFull] at hcap_ge ⊢; simp only [encList, List.length_cons]; wr_omega
  · unfold emitOnePartLabelCost; push_cast; wr_omega

wram_def emitLocalLabelsProg (onePartP : ℕ) (a_i, numParts, padLen, partOfOut, padOut, ePos) {
  rN := numParts + padLen
  mem[ePos] := rN
  out := ePos + 1
  idx := 0
  while idx < numParts {
    out := onePartP(a_i, idx, partOfOut, out)
    idx := idx + 1
  }
  t := 0
  while t < padLen {
    pt := mem[padOut + t]
    mem[out] := 1
    mem[out + 1] := pt
    out := out + 2
    t := t + 1
  }
  return out
}

/-- Canonical label lists produced by `emitLocalLabelsProg`. -/
def localLabelsOf (a_i n_i numParts : ℕ) (partOf padPorts : List ℕ) : List (List ℕ) :=
  ((List.range numParts).map fun idx => (List.range a_i).filter fun p => partOf.getD p n_i == idx) ++
  padPorts.map fun p => [p]

theorem localLabelsOf_length (a_i n_i numParts : ℕ) (partOf padPorts : List ℕ) :
    (localLabelsOf a_i n_i numParts partOf padPorts).length = numParts + padPorts.length := by
  simp [localLabelsOf]

theorem encLists_localLabelsOf_length_le {a_i n_i numParts : ℕ} {partOf padPorts : List ℕ}
    (ha_le : a_i ≤ n_i) (hnp_le : numParts ≤ n_i)
    (hpad_eq : padPorts = (List.range a_i).filter fun p => partOf.getD p n_i == n_i) :
    (encLists (localLabelsOf a_i n_i numParts partOf padPorts)).length ≤ 1 + 2 * n_i + a_i := by
  have hpad_le : padPorts.length ≤ a_i := by
    rw [hpad_eq]; simpa using List.length_filter_le (fun p => partOf.getD p n_i == n_i) (List.range a_i)
  have hdisj_both : ∀ k,
      ((List.range k).filter fun p => partOf.getD p n_i == n_i).length +
      ((List.range numParts).map fun idx =>
        ((List.range k).filter fun p => partOf.getD p n_i == idx).length).sum ≤ k := by
    intro k; induction k with
    | zero =>
      simp
    | succ k ih =>
      wr_set pk := partOf.getD k n_i
      have hstep : ((List.range numParts).map fun idx =>
          ((List.range (k + 1)).filter fun p => partOf.getD p n_i == idx).length).sum =
          ((List.range numParts).map fun idx =>
            ((List.range k).filter fun p => partOf.getD p n_i == idx).length).sum +
          ((List.range numParts).map fun idx => if pk = idx then 1 else 0).sum := by
        have hadd : ∀ (l : List ℕ) (f g : ℕ → ℕ), (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with | nil => simp | cons _ _ ih' => simp [ih']; wr_omega
        rw [← hadd]; congr 1; apply List.map_congr_left; intro idx _
        rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        change _ + (if (pk == idx) = true then [k] else []).length = _
        by_cases he : pk = idx <;> simp [he]
      have hpad_step : ((List.range (k + 1)).filter fun p => partOf.getD p n_i == n_i).length =
          ((List.range k).filter fun p => partOf.getD p n_i == n_i).length +
          (if pk = n_i then 1 else 0) := by
        rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        change _ + (if (pk == n_i) = true then [k] else []).length = _
        by_cases he : pk = n_i <;> simp [he]
      rw [hstep, hpad_step]
      by_cases hkn : pk = n_i
      · have hz : ((List.range numParts).map fun idx => if pk = idx then 1 else 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]; intro x hx; simp at hx; obtain ⟨i, hi, rfl⟩ := hx
          have hne : pk ≠ i := by wr_omega
          simp [hne]
        rw [hz]; simp only [hkn, ↓reduceIte]; wr_omega
      · have hle1 : ((List.range numParts).map fun idx => if pk = idx then 1 else 0).sum ≤ 1 := by
          have : ∀ m, ((List.range m).map fun idx => if pk = idx then 1 else 0).sum ≤ 1 := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
              by_cases hm : pk = m
              · have hz : ((List.range m).map fun idx => if pk = idx then 1 else 0).sum = 0 := by
                  rw [List.sum_eq_zero_iff]; intro x hx; simp at hx; obtain ⟨i, hi, rfl⟩ := hx
                  have hne : pk ≠ i := by wr_omega
                  simp [hne]
                rw [hz]; simp only [hm, ↓reduceIte]; wr_omega
              · simp only [hm, ↓reduceIte]; wr_omega
          exact this numParts
        simp only [hkn, ↓reduceIte]; wr_omega
  have hflat : ∀ (ls : List (List ℕ)), (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons l t ih => simp [encList, ih]; wr_omega
  unfold encLists
  rw [List.length_cons, hflat, localLabelsOf, List.length_append, List.map_append, List.sum_append,
    List.length_map, List.length_range, List.length_map, List.map_map, List.map_map]
  have hpad_sum : ∀ (l : List ℕ), (l.map (List.length ∘ fun p => [p])).sum = l.length := by
    intro l; induction l with
    | nil => simp
    | cons _ t ih => simp only [List.map_cons, Function.comp_apply, List.length_cons, List.length_nil, List.sum_cons]; wr_omega
  have hboth := hdisj_both a_i
  rw [← hpad_eq] at hboth
  rw [hpad_sum padPorts]
  simp only [Function.comp_def] at hboth ⊢
  wr_omega

def emitLocalLabelsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (a_i, n_i, numParts, partOf, padPorts, cap) args =>
    ⨆ (partOfOut : ℕ) (padOut : ℕ) (ePos : ℕ),
    ⌜args = [a_i, numParts, padPorts.length, partOfOut, padOut, ePos] ∧
      a_i ≤ n_i ∧ numParts ≤ n_i ∧ partOf.length = n_i ∧
      padPorts = (List.range a_i).filter (fun p => partOf.getD p n_i == n_i) ∧
      1 + 2 * n_i + a_i ≤ cap ∧
      partOfOut + n_i < 2 ^ w ∧ padOut + padPorts.length < 2 ^ w ∧
      ePos + cap < 2 ^ w ∧ n_i * 2 + a_i + 4 < 2 ^ w⌝ *
    Assn.list partOfOut partOf *
    Assn.list padOut padPorts *
    Assn.block ePos cap
  post := fun (a_i, n_i, numParts, partOf, padPorts, cap) args outEnd =>
    ⨆ (partOfOut : ℕ) (padOut : ℕ) (ePos : ℕ),
    let enc := encLists (localLabelsOf a_i n_i numParts partOf padPorts)
    ⌜args = [a_i, numParts, padPorts.length, partOfOut, padOut, ePos] ∧
      outEnd = ePos + enc.length ∧ enc.length ≤ cap⌝ *
    Assn.list partOfOut partOf *
    Assn.list padOut padPorts *
    Assn.list ePos enc *
    Assn.block (ePos + enc.length) (cap - enc.length)

def emitLocalLabelsCost (a_i numParts padLen : ℕ) : ℕ :=
  numParts * (55 * a_i + 60) + 45 * padLen + 80

set_option maxHeartbeats 600000 in
theorem emitLocalLabels_meets {w : ℕ} {prog : Program} {f onePartP : ℕ}
    (hp : prog.procs[f]? = some (emitLocalLabelsProg onePartP))
    (hone : Meets w prog onePartP ((emitOnePartLabelSpec w).withCost fun x _ => emitOnePartLabelCost x.1)) :
    Meets w prog f ((emitLocalLabelsSpec w).withCost fun x _ =>
      emitLocalLabelsCost x.1 x.2.2.1 x.2.2.2.2.1.length) := by
  sep_enter ⟨a_i, n_i, numParts, partOf, padPorts, cap⟩ with ha_le hnp_le hpo_len hpad_eq hcap_ge hpoW hpadW hePosW hnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hpad_le : padPorts.length ≤ a_i := by
    rw [hpad_eq]; simpa using List.length_filter_le (fun p => partOf.getD p n_i == n_i) (List.range a_i)
  have henc_le : (encLists (localLabelsOf a_i n_i numParts partOf padPorts)).length ≤ 1 + 2 * n_i + a_i :=
    encLists_localLabelsOf_length_le ha_le hnp_le hpad_eq
  have hpad_flat_len : ∀ (l : List ℕ), ((l.map fun p => [p]).flatMap encList).length = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons _ t ih => simp only [List.map_cons, List.flatMap_cons, List.length_append, encList, List.length_cons, List.length_nil]; wr_omega
  have hpartEnc_len : ∀ k ≤ numParts,
      (((List.range k).map fun idx => (List.range a_i).filter fun p => partOf.getD p n_i == idx).flatMap encList).length +
      2 * padPorts.length ≤ 2 * n_i + a_i := by
    intro k hk
    have hfull := henc_le
    unfold encLists localLabelsOf at hfull
    rw [List.length_cons, List.flatMap_append, List.length_append, hpad_flat_len] at hfull
    have hmono : (((List.range k).map fun idx => (List.range a_i).filter fun p => partOf.getD p n_i == idx).flatMap encList).length ≤
        (((List.range numParts).map fun idx => (List.range a_i).filter fun p => partOf.getD p n_i == idx).flatMap encList).length := by
      have hsp : List.range numParts = List.range k ++ (List.range (numParts - k)).map (k + ·) := by
        apply List.ext_getElem (by simp; wr_omega); intro i hi _
        by_cases h1 : i < k
        · rw [List.getElem_append_left (by simp; wr_omega)]; simp
        · rw [List.getElem_append_right (by simp; wr_omega)]; simp; wr_omega
      rw [hsp, List.map_append, List.flatMap_append, List.length_append]; wr_omega
    wr_omega
  sep_apply (show Assn.block ePos cap = Assn.block ePos 1 * Assn.block (ePos + 1) (cap - 1) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  refine se_unpack_block (pre := [Assn.list partOfOut partOf, Assn.list padOut padPorts])
    (post := [Assn.block (ePos + 1) (cap - 1)]) fun hdr0 hhdr0 => ?_
  sep_step -- rN := numParts + padLen
  sep_step -- mem[ePos] := rN
  sep_apply (show Assn.list ePos (hdr0.set 0 (numParts + padPorts.length)) =
      Assn.list ePos [numParts + padPorts.length] by
    cases hdr0 with | nil => simp at hhdr0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hhdr0)
  sep_step -- out := ePos + 1
  sep_step -- idx := 0
  sep_apply (show Assn.block (ePos + 1) (cap - 1) =
      Assn.list (ePos + 1) (((List.range 0).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList) *
      Assn.block (ePos + 1 + (((List.range 0).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList).length)
        (cap - 1 - (((List.range 0).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList).length) by
    simp [Assn.list_nil])
  sep_while
    (fun (idx : ℕ) =>
      let emitted := ((List.range idx).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList
      ⟨[a_i, numParts, padPorts.length, partOfOut, padOut, ePos, numParts + padPorts.length,
        ePos + 1 + emitted.length, idx, 0, 0],
       idx ≤ numParts,
       (numParts - idx) * (55 * a_i + 60) + 45 * padPorts.length + 45,
       [Assn.list partOfOut partOf, Assn.list padOut padPorts,
        Assn.list ePos [numParts + padPorts.length],
        Assn.list (ePos + 1) emitted,
        Assn.block (ePos + 1 + emitted.length) (cap - 1 - emitted.length)]⟩)
    (fun idx => numParts - idx)
    from 0
    with idx
  · have hidx_lt : idx < numParts := by wr_omega
    wr_set emitted := ((List.range idx).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList
    wr_set curFull := (List.range a_i).filter fun p => partOf.getD p n_i == idx
    have hstep_enc : (((List.range (idx + 1)).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList) =
        emitted ++ encList curFull := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton]
    have hnext_le : emitted.length + (1 + curFull.length) + 2 * padPorts.length ≤ 2 * n_i + a_i := by
      have h := hpartEnc_len (idx + 1) (by wr_omega)
      rw [hstep_enc, List.length_append] at h
      unfold encList at h; simp only [List.length_cons] at h; wr_omega
    have hcap_one : 1 + curFull.length ≤ cap - 1 - emitted.length := by wr_omega
    sep_step from (a_i, n_i, idx, partOf, cap - 1 - emitted.length) -- out := onePartP(...)
    sep_apply (show Assn.list (ePos + 1) emitted * Assn.list (ePos + 1 + emitted.length) (encList curFull) =
        Assn.list (ePos + 1) (((List.range (idx + 1)).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList) by
      rw [← Assn.list_append, ← hstep_enc])
    sep_apply (show Assn.block (ePos + 1 + emitted.length + (encList curFull).length)
          (cap - 1 - emitted.length - (encList curFull).length) =
        Assn.block (ePos + 1 + (((List.range (idx + 1)).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList).length)
          (cap - 1 - (((List.range (idx + 1)).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList).length) by
      rw [hstep_enc, List.length_append]; congr 1 <;> wr_omega)
    sep_step -- idx := idx + 1
    · have hsubZ : ((numParts : ℤ) - ↑idx) * (55 * ↑a_i + 60) =
          ((numParts : ℤ) - (↑idx + 1)) * (55 * ↑a_i + 60) + (55 * ↑a_i + 60) := by ring
      unfold emitOnePartLabelCost; push_cast; rw [hsubZ]; wr_omega
    · rw [hstep_enc, List.length_append]; dsimp only [curFull]; wr_omega
  · have hidxeq : idx = numParts := by wr_omega
    subst idx
    wr_set partEmitted := ((List.range numParts).map fun k => (List.range a_i).filter fun p => partOf.getD p n_i == k).flatMap encList
    have hpe_le : partEmitted.length + 2 * padPorts.length ≤ 2 * n_i + a_i := hpartEnc_len numParts le_rfl
    sep_step -- t := 0
    sep_apply (show Assn.block (ePos + 1 + partEmitted.length) (cap - 1 - partEmitted.length) =
        Assn.list (ePos + 1 + partEmitted.length) (((padPorts.take 0).map fun p => [p]).flatMap encList) *
        Assn.block (ePos + 1 + partEmitted.length + (((padPorts.take 0).map fun p => [p]).flatMap encList).length)
          (cap - 1 - partEmitted.length - (((padPorts.take 0).map fun p => [p]).flatMap encList).length) by
      simp [Assn.list_nil])
    sep_while
      (fun (st3 : ℕ × ℕ) =>
        let t := st3.1; let pt_ := st3.2
        let padEmitted := ((padPorts.take t).map fun p => [p]).flatMap encList
        ⟨[a_i, numParts, padPorts.length, partOfOut, padOut, ePos, numParts + padPorts.length,
          ePos + 1 + partEmitted.length + padEmitted.length, numParts, t, pt_],
         t ≤ padPorts.length,
         45 * (padPorts.length - t) + 25,
         [Assn.list partOfOut partOf, Assn.list padOut padPorts,
          Assn.list ePos [numParts + padPorts.length],
          Assn.list (ePos + 1) partEmitted,
          Assn.list (ePos + 1 + partEmitted.length) padEmitted,
          Assn.block (ePos + 1 + partEmitted.length + padEmitted.length) (cap - 1 - partEmitted.length - padEmitted.length)]⟩)
      (fun st3 => padPorts.length - st3.1)
      from (0, 0)
      with ⟨t, pt_⟩
    · have ht_lt : t < padPorts.length := by wr_omega
      wr_set padEmitted := ((padPorts.take t).map fun p => [p]).flatMap encList
      have hpadEm_len : padEmitted.length = 2 * t := by
        rw [hpad_flat_len, List.length_take_of_le (by wr_omega)]
      have hpt_lt_a : padPorts[t]'ht_lt < a_i := by
        have hm : padPorts[t]'ht_lt ∈ (List.range a_i).filter fun p => partOf.getD p n_i == n_i := by
          rw [← hpad_eq]; exact List.getElem_mem ht_lt
        exact List.mem_range.mp (List.mem_filter.mp hm).1
      sep_step -- pt := mem[padOut + t]
      sep_apply (show Assn.block (ePos + 1 + partEmitted.length + padEmitted.length)
            (cap - 1 - partEmitted.length - padEmitted.length) =
          Assn.block (ePos + 1 + partEmitted.length + padEmitted.length) 2 *
          Assn.block (ePos + 1 + partEmitted.length + padEmitted.length + 2)
            (cap - 1 - partEmitted.length - padEmitted.length - 2) by
        rw [← Assn.block_add]; congr 1; wr_omega)
      refine se_unpack_block (pre := [Assn.list partOfOut partOf, Assn.list padOut padPorts,
          Assn.list ePos [numParts + padPorts.length], Assn.list (ePos + 1) partEmitted,
          Assn.list (ePos + 1 + partEmitted.length) padEmitted])
        (post := [Assn.block (ePos + 1 + partEmitted.length + padEmitted.length + 2)
          (cap - 1 - partEmitted.length - padEmitted.length - 2)])
        fun two0 htwo0 => ?_
      sep_step -- mem[out] := 1
      sep_step -- mem[out + 1] := pt
      have hpad_succ : (((padPorts.take (t + 1)).map fun p => [p]).flatMap encList) =
          padEmitted ++ [1, padPorts[t]'ht_lt] := by
        rw [List.take_succ_eq_append_getElem ht_lt, List.map_append, List.map_singleton,
          List.flatMap_append, List.flatMap_singleton]; rfl
      sep_apply (show Assn.list (ePos + 1 + partEmitted.length) padEmitted *
          Assn.list (ePos + 1 + partEmitted.length + padEmitted.length) ((two0.set 0 1).set 1 (padPorts[t]'ht_lt)) =
          Assn.list (ePos + 1 + partEmitted.length) (((padPorts.take (t + 1)).map fun p => [p]).flatMap encList) by
        have hc : (two0.set 0 1).set 1 (padPorts[t]'ht_lt) = [1, padPorts[t]'ht_lt] := by
          cases two0 with
          | nil => simp at htwo0
          | cons _ t1 => cases t1 with
            | nil => simp at htwo0
            | cons _ t2 => cases t2 with
              | nil => simp
              | cons _ _ => simp at htwo0
        rw [hc, ← Assn.list_append, ← hpad_succ])
      sep_apply (show Assn.block (ePos + 1 + partEmitted.length + padEmitted.length + 2)
            (cap - 1 - partEmitted.length - padEmitted.length - 2) =
          Assn.block (ePos + 1 + partEmitted.length + (((padPorts.take (t + 1)).map fun p => [p]).flatMap encList).length)
            (cap - 1 - partEmitted.length - (((padPorts.take (t + 1)).map fun p => [p]).flatMap encList).length) by
        rw [hpad_succ, List.length_append]; simp only [List.length_cons, List.length_nil]; congr 1)
      sep_step -- out := out + 2
      sep_step -- t := t + 1
      rw [hpad_succ, List.length_append]; simp; wr_omega
    · have hteq : t = padPorts.length := by wr_omega
      subst t
      wr_set enc := encLists (localLabelsOf a_i n_i numParts partOf padPorts)
      have henc_eq : [numParts + padPorts.length] ++ (partEmitted ++ ((padPorts.map fun p => [p]).flatMap encList)) = enc := by
        simp [enc, encLists, localLabelsOf, partEmitted, List.flatMap_append]
      sep_apply (show Assn.list ePos [numParts + padPorts.length] *
          Assn.list (ePos + 1) partEmitted *
          Assn.list (ePos + 1 + partEmitted.length) (((padPorts.take padPorts.length).map fun p => [p]).flatMap encList) =
          Assn.list ePos enc by
        rw [List.take_length, mul_assoc,
          show Assn.list (ePos + 1) partEmitted * Assn.list (ePos + 1 + partEmitted.length) ((padPorts.map fun p => [p]).flatMap encList) =
            Assn.list (ePos + 1) (partEmitted ++ (padPorts.map fun p => [p]).flatMap encList) by rw [Assn.list_append]]
        rw [show ePos + 1 = ePos + [numParts + padPorts.length].length from rfl, ← Assn.list_append, henc_eq])
      have hlen_enc : enc.length = 1 + partEmitted.length + ((padPorts.map fun p => [p]).flatMap encList).length := by
        rw [← henc_eq, List.length_append, List.length_append]; simp; wr_omega
      sep_apply (show Assn.block (ePos + 1 + partEmitted.length + (((padPorts.take padPorts.length).map fun p => [p]).flatMap encList).length)
            (cap - 1 - partEmitted.length - (((padPorts.take padPorts.length).map fun p => [p]).flatMap encList).length) =
          Assn.block (ePos + enc.length) (cap - enc.length) by
        rw [List.take_length]; congr 1 <;> wr_omega)
      sep_step -- return out
      rw [List.take_length]; dsimp only [enc] at hlen_enc henc_le ⊢; wr_omega
  · unfold emitLocalLabelsCost; push_cast
    have h0 : ((numParts : ℤ) - 0) * (55 * ↑a_i + 60) = ↑numParts * (55 * ↑a_i + 60) := by ring
    rw [h0]; wr_omega

end MinorDecomp
