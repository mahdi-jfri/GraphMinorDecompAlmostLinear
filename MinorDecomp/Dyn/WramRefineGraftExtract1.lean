module

public import MinorDecomp.Dyn.WramRefineGraftMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1a of Refinement Grafting: Prefix BFS, Dense Vertex IDs, Edge Collection & Blockage Edges (`WramRefineGraftExtract1`)

Implements and verifies the first half of Phase 1 of `refGraftComponents`:
* `refGraftBfsPrefix`: BFS on `F` from `root` using `pInF` producing top-down order `expOrd[0..nExp)` (`O(nExp + 1)`).
* `refGraftAssignBagIds` / `refGraftAssignIds`: assigns dense IDs `0..numV-1` to `D.bags F \ X` via `pMapV[v] := id + 1` and `pVertOfId[id] := v` (`O(nExp · B + 1)`).
* `refGraftCollectBagEdgeRow` / `refGraftCollectBagEdges` / `refGraftCollectGEdges`: collects all undirected `G`-edges `s(u, v) ∈ ⋃_{t ∈ F} D.edges t` (`u < v`) into `(pEdgeU, pEdgeV)` (`O(nExp · B² + 1)`).
* `refGraftEmitHxFromEdges`: emits directed `H - X` edges `(id(u), id(v)), (id(v), id(u))` for all collected edges with both endpoints outside `X` (`O(nEdges + 1)`).
* `refGraftSortedInter`: two-pointer intersection of two strictly increasing lists (`O(la + lb + 1)`).
* `refGraftEmitBlkAdh` / `refGraftAddBlkEdges`: tags `pInBlk[blk[bIdx]] := bIdx + 1`, intersects `bag[b]` with `bag[par[b]]`, and emits undirected `H - X` edges between `numV + bIdx` and `D.adhesion b \ X` (`O(nBlk · B + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Prefix Top-Down BFS (`refGraftBfsPrefix`) -/

section RefGraftBfsPrefix

/-- One step of `refGraftBfsPrefix`: pops `u = qL.getD head 0`, enqueues any child `c < cap`
with `inFL.getD c 0 = 1`. Returns `(head + 1, tail', qL')`. -/
def refGraftBfsPrefixStep (cap : ℕ) (leftL rightL inFL : List ℕ)
    (head tail : ℕ) (qL : List ℕ) : ℕ × ℕ × List ℕ :=
  let u := qL.getD head 0
  let lc := leftL.getD u cap
  let rc := rightL.getD u cap
  let t1 := if lc < cap ∧ inFL.getD lc 0 = 1 then tail + 1 else tail
  let q1 := if lc < cap ∧ inFL.getD lc 0 = 1 then qL.set tail lc else qL
  let t2 := if rc < cap ∧ inFL.getD rc 0 = 1 then t1 + 1 else t1
  let q2 := if rc < cap ∧ inFL.getD rc 0 = 1 then q1.set t1 rc else q1
  (head + 1, t2, q2)

/-- Iterated `refGraftBfsPrefixStep` for `steps` iterations. -/
def refGraftBfsPrefixIter (cap : ℕ) (leftL rightL inFL : List ℕ) :
    ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ × List ℕ
  | 0, head, tail, qL => (head, tail, qL)
  | k + 1, head, tail, qL =>
    let r := refGraftBfsPrefixIter cap leftL rightL inFL k head tail qL
    refGraftBfsPrefixStep cap leftL rightL inFL r.1 r.2.1 r.2.2

lemma refGraftBfsPrefixIter_head (cap : ℕ) (leftL rightL inFL : List ℕ)
    (k head tail : ℕ) (qL : List ℕ) :
    (refGraftBfsPrefixIter cap leftL rightL inFL k head tail qL).1 = head + k := by
  induction k with
  | zero => simp [refGraftBfsPrefixIter]
  | succ k ih =>
    simp only [refGraftBfsPrefixIter, refGraftBfsPrefixStep, ih]; wr_omega

lemma refGraftBfsPrefixIter_length (cap : ℕ) (leftL rightL inFL : List ℕ)
    (k head tail : ℕ) (qL : List ℕ) :
    (refGraftBfsPrefixIter cap leftL rightL inFL k head tail qL).2.2.length = qL.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [refGraftBfsPrefixIter, refGraftBfsPrefixStep]
    split_ifs <;> simp [ih]

/-- BFS on prefix `F` from `root` using `pLeft`, `pRight`, `pInF`, writing top-down order into `pQ`. -/
wram_def refGraftBfsPrefix (pLeft, pRight, pInF, cap, root, pQ) {
  mem[pQ + 0] := root
  head := 0
  tail := 1
  while head < tail {
    u := mem[pQ + head]
    lc := mem[pLeft + u]
    if lc < cap {
      fl := mem[pInF + lc]
      if fl == 1 {
        mem[pQ + tail] := lc
        tail := tail + 1
      }
    }
    rc := mem[pRight + u]
    if rc < cap {
      fr := mem[pInF + rc]
      if fr == 1 {
        mem[pQ + tail] := rc
        tail := tail + 1
      }
    }
    head := head + 1
  }
  return tail
}

structure RefGraftBfsPrefixIn where
  cap : ℕ
  root : ℕ
  nExp : ℕ
  leftL : List ℕ
  rightL : List ℕ
  inFL : List ℕ
  qInit : List ℕ

def refGraftBfsPrefixSpec (ws : ℕ) : Spec RefGraftBfsPrefixIn where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pInF : ℕ) (pQ : ℕ),
      let q0 := d.qInit.set 0 d.root
      ⌜args = [pLeft, pRight, pInF, d.cap, d.root, pQ] ∧
        1 ≤ d.nExp ∧ d.root < d.cap ∧
        d.leftL.length = d.cap ∧ d.rightL.length = d.cap ∧ d.inFL.length = d.cap ∧
        d.nExp ≤ d.qInit.length ∧
        (∀ k < d.nExp,
          let r := refGraftBfsPrefixIter d.cap d.leftL d.rightL d.inFL k 0 1 q0
          k < r.2.1 ∧ r.2.1 ≤ d.nExp ∧ r.2.2.getD k 0 < d.cap ∧
          (refGraftBfsPrefixStep d.cap d.leftL d.rightL d.inFL r.1 r.2.1 r.2.2).2.1 ≤ d.nExp) ∧
        (refGraftBfsPrefixIter d.cap d.leftL d.rightL d.inFL d.nExp 0 1 q0).2.1 = d.nExp ∧
        d.cap + d.qInit.length + 32 < 2 ^ ws⌝ *
      Assn.list pLeft d.leftL * Assn.list pRight d.rightL *
      Assn.list pInF d.inFL * Assn.list pQ d.qInit
  post := fun d args outTail =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pInF : ℕ) (pQ : ℕ),
      let q0 := d.qInit.set 0 d.root
      let rf := refGraftBfsPrefixIter d.cap d.leftL d.rightL d.inFL d.nExp 0 1 q0
      ⌜args = [pLeft, pRight, pInF, d.cap, d.root, pQ] ∧ outTail = d.nExp⌝ *
      Assn.list pLeft d.leftL * Assn.list pRight d.rightL *
      Assn.list pInF d.inFL * Assn.list pQ rf.2.2

private irreducible_def RefGraftBfsPrefixInv (d : RefGraftBfsPrefixIn)
    (k tail : ℕ) (qCur : List ℕ) : Prop :=
  let r := refGraftBfsPrefixIter d.cap d.leftL d.rightL d.inFL k 0 1 (d.qInit.set 0 d.root)
  k ≤ d.nExp ∧ tail = r.2.1 ∧ qCur = r.2.2

set_option maxHeartbeats 600000 in
theorem refGraftBfsPrefix_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftBfsPrefix) :
    Meets ws prog f ((refGraftBfsPrefixSpec ws).withCost fun d _ => 110 * d.nExp + 40) := by
  sep_enter d with hnExp hroot hll hrl hfl hql hsteps hfinal hws
  sep_words
  have hpL_end : pLeft + d.cap ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpR_end : pRight + d.cap ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpF_end : pInF + d.cap ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpQ_end : pQ + d.qInit.length ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- mem[pQ + 0] := root
  sep_step -- head := 0
  sep_step -- tail := 1
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pLeft, pRight, pInF, d.cap, d.root, pQ, st.1, st.2.1,
       st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
      RefGraftBfsPrefixInv d st.1 st.2.1 st.2.2.1,
      110 * (d.nExp - st.1) + 12,
      [Assn.list pLeft d.leftL, Assn.list pRight d.rightL,
       Assn.list pInF d.inFL, Assn.list pQ st.2.2.1]⟩ : SInv))
    (fun st => d.nExp - st.1)
    from (0, 1, d.qInit.set 0 d.root, 0, 0, 0, 0, 0) with ⟨k, tail, qCur, u0, lc0, fl0, rc0, fr0⟩
  · rw [RefGraftBfsPrefixInv_def] at hinv
    rcases hinv with ⟨hk_le, htail, hqCur⟩
    have hk_lt : k < d.nExp := by
      by_contra hge
      have hkeq : k = d.nExp := by wr_omega
      subst hkeq; rw [htail, hfinal] at hcond; wr_omega
    obtain ⟨_, htail_le, hu_cap, hstep_le⟩ := hsteps k hk_lt
    have hqlen : qCur.length = d.qInit.length := by
      rw [hqCur, refGraftBfsPrefixIter_length, List.length_set]
    have hhead_eq : (refGraftBfsPrefixIter d.cap d.leftL d.rightL d.inFL k 0 1 (d.qInit.set 0 d.root)).1 = k := by
      rw [refGraftBfsPrefixIter_head]; wr_omega
    have hu_get : qCur[k]'(by wr_omega) = qCur.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    wr_set uVal := qCur[k]'(by wr_omega)
    have hu_lt : uVal < d.cap := by rw [hu_get, hqCur]; exact hu_cap
    wr_set lcVal := d.leftL[uVal]'(by wr_omega)
    wr_set rcVal := d.rightL[uVal]'(by wr_omega)
    have hlc_get : d.leftL.getD uVal d.cap = lcVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hrc_get : d.rightL.getD uVal d.cap = rcVal := List.getD_eq_getElem _ _ (by wr_omega)
    wr_set t1 := if lcVal < d.cap ∧ d.inFL.getD lcVal 0 = 1 then tail + 1 else tail
    wr_set q1 := if lcVal < d.cap ∧ d.inFL.getD lcVal 0 = 1 then qCur.set tail lcVal else qCur
    wr_set t2 := if rcVal < d.cap ∧ d.inFL.getD rcVal 0 = 1 then t1 + 1 else t1
    wr_set q2 := if rcVal < d.cap ∧ d.inFL.getD rcVal 0 = 1 then q1.set t1 rcVal else q1
    have hstep_eq : refGraftBfsPrefixIter d.cap d.leftL d.rightL d.inFL (k + 1) 0 1 (d.qInit.set 0 d.root) =
        (k + 1, t2, q2) := by
      dsimp only [refGraftBfsPrefixIter, refGraftBfsPrefixStep]
      rw [hhead_eq, ← htail, ← hqCur, ← hu_get, hlc_get, hrc_get]
    have ht1_le : t1 ≤ t2 := by dsimp only [t2]; split_ifs <;> wr_omega
    have ht2_le : t2 ≤ d.nExp := by
      have : (refGraftBfsPrefixIter d.cap d.leftL d.rightL d.inFL (k + 1) 0 1 (d.qInit.set 0 d.root)).2.1 ≤ d.nExp :=
        hstep_le
      rw [hstep_eq] at this; exact this
    have hq1_len : q1.length = d.qInit.length := by dsimp only [q1]; split_ifs <;> simp [hqlen]
    sep_step -- u := mem[pQ + head]
    sep_step -- lc := mem[pLeft + u]
    try (have hlc1 : lc = lcVal := hlc; subst hlc1)
    sep_step -- if lc < cap
    · have hlc_lt : lcVal < d.cap := by wr_omega
      have hfl_get : d.inFL[lcVal]'(by wr_omega) = d.inFL.getD lcVal 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step -- seq_assoc
      sep_step -- fl := mem[pInF + lc]
      try subst fl
      sep_step -- if fl == 1
      · have hfl1 : d.inFL.getD lcVal 0 = 1 := by rw [← hfl_get]; wr_omega
        have ht1_eq : t1 = tail + 1 := by simp only [t1, hlc_lt, hfl1, and_self, ↓reduceIte]
        have hq1_eq : q1 = qCur.set tail lcVal := by simp only [q1, hlc_lt, hfl1, and_self, ↓reduceIte]
        sep_step -- seq_assoc
        sep_step -- mem[pQ + tail] := lc
        sep_step -- tail := tail + 1
        sep_step -- rc := mem[pRight + u]
        try (have hrc1 : rc = rcVal := hrc; subst hrc1)
        sep_step -- if rc < cap
        · have hrc_lt : rcVal < d.cap := by wr_omega
          have hfr_get : d.inFL[rcVal]'(by wr_omega) = d.inFL.getD rcVal 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
          sep_step -- seq_assoc
          sep_step -- fr := mem[pInF + rc]
          try subst fr
          sep_step -- if fr == 1
          · have hfr1 : d.inFL.getD rcVal 0 = 1 := by rw [← hfr_get]; wr_omega
            have ht2_eq : t2 = t1 + 1 := by simp only [t2, hrc_lt, hfr1, and_self, ↓reduceIte]
            have hq2_eq : q2 = q1.set t1 rcVal := by simp only [q2, hrc_lt, hfr1, and_self, ↓reduceIte]
            sep_step -- seq_assoc
            sep_step -- mem[pQ + tail] := rc
            sep_step -- tail := tail + 1
            have hinv' : RefGraftBfsPrefixInv d (k + 1) (tail + 1 + 1)
                ((qCur.set tail lcVal).set (tail + 1) rcVal) := by
              rw [RefGraftBfsPrefixInv_def, hstep_eq]; dsimp only
              exact ⟨by wr_omega, by wr_omega, by rw [hq2_eq, hq1_eq, ht1_eq]⟩
            sep_step -- head := head + 1
          · have hfr0 : d.inFL.getD rcVal 0 ≠ 1 := by rw [← hfr_get]; wr_omega
            have ht2_eq : t2 = t1 := by simp only [t2, hrc_lt, hfr0, and_false, ↓reduceIte]
            have hq2_eq : q2 = q1 := by simp only [q2, hrc_lt, hfr0, and_false, ↓reduceIte]
            sep_step -- skip
            have hinv' : RefGraftBfsPrefixInv d (k + 1) (tail + 1) (qCur.set tail lcVal) := by
              rw [RefGraftBfsPrefixInv_def, hstep_eq]; dsimp only
              exact ⟨by wr_omega, by wr_omega, by rw [hq2_eq, hq1_eq]⟩
            sep_step -- head := head + 1
        · have hrc_ge : ¬ rcVal < d.cap := by wr_omega
          have ht2_eq : t2 = t1 := by simp only [t2, hrc_ge, false_and, ↓reduceIte]
          have hq2_eq : q2 = q1 := by simp only [q2, hrc_ge, false_and, ↓reduceIte]
          sep_step -- skip
          have hinv' : RefGraftBfsPrefixInv d (k + 1) (tail + 1) (qCur.set tail lcVal) := by
            rw [RefGraftBfsPrefixInv_def, hstep_eq]; dsimp only
            exact ⟨by wr_omega, by wr_omega, by rw [hq2_eq, hq1_eq]⟩
          sep_step -- head := head + 1
      · have hfl0 : d.inFL.getD lcVal 0 ≠ 1 := by rw [← hfl_get]; wr_omega
        have ht1_eq : t1 = tail := by simp only [t1, hlc_lt, hfl0, and_false, ↓reduceIte]
        have hq1_eq : q1 = qCur := by simp only [q1, hlc_lt, hfl0, and_false, ↓reduceIte]
        sep_step -- skip
        sep_step -- rc := mem[pRight + u]
        try (have hrc1 : rc = rcVal := hrc; subst hrc1)
        sep_step -- if rc < cap
        · have hrc_lt : rcVal < d.cap := by wr_omega
          have hfr_get : d.inFL[rcVal]'(by wr_omega) = d.inFL.getD rcVal 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
          sep_step -- seq_assoc
          sep_step -- fr := mem[pInF + rc]
          try subst fr
          sep_step -- if fr == 1
          · have hfr1 : d.inFL.getD rcVal 0 = 1 := by rw [← hfr_get]; wr_omega
            have ht2_eq : t2 = t1 + 1 := by simp only [t2, hrc_lt, hfr1, and_self, ↓reduceIte]
            have hq2_eq : q2 = q1.set t1 rcVal := by simp only [q2, hrc_lt, hfr1, and_self, ↓reduceIte]
            sep_step -- seq_assoc
            sep_step -- mem[pQ + tail] := rc
            sep_step -- tail := tail + 1
            have hinv' : RefGraftBfsPrefixInv d (k + 1) (tail + 1) (qCur.set tail rcVal) := by
              rw [RefGraftBfsPrefixInv_def, hstep_eq]; dsimp only
              exact ⟨by wr_omega, by wr_omega, by rw [hq2_eq, hq1_eq, ht1_eq]⟩
            sep_step -- head := head + 1
          · have hfr0 : d.inFL.getD rcVal 0 ≠ 1 := by rw [← hfr_get]; wr_omega
            have ht2_eq : t2 = t1 := by simp only [t2, hrc_lt, hfr0, and_false, ↓reduceIte]
            have hq2_eq : q2 = q1 := by simp only [q2, hrc_lt, hfr0, and_false, ↓reduceIte]
            sep_step -- skip
            have hinv' : RefGraftBfsPrefixInv d (k + 1) tail qCur := by
              rw [RefGraftBfsPrefixInv_def, hstep_eq]; dsimp only
              exact ⟨by wr_omega, by wr_omega, by rw [hq2_eq, hq1_eq]⟩
            sep_step -- head := head + 1
        · have hrc_ge : ¬ rcVal < d.cap := by wr_omega
          have ht2_eq : t2 = t1 := by simp only [t2, hrc_ge, false_and, ↓reduceIte]
          have hq2_eq : q2 = q1 := by simp only [q2, hrc_ge, false_and, ↓reduceIte]
          sep_step -- skip
          have hinv' : RefGraftBfsPrefixInv d (k + 1) tail qCur := by
            rw [RefGraftBfsPrefixInv_def, hstep_eq]; dsimp only
            exact ⟨by wr_omega, by wr_omega, by rw [hq2_eq, hq1_eq]⟩
          sep_step -- head := head + 1
    · have hlc_ge : ¬ lcVal < d.cap := by wr_omega
      have ht1_eq : t1 = tail := by simp only [t1, hlc_ge, false_and, ↓reduceIte]
      have hq1_eq : q1 = qCur := by simp only [q1, hlc_ge, false_and, ↓reduceIte]
      sep_step -- skip
      sep_step -- rc := mem[pRight + u]
      try (have hrc1 : rc = rcVal := hrc; subst hrc1)
      sep_step -- if rc < cap
      · have hrc_lt : rcVal < d.cap := by wr_omega
        have hfr_get : d.inFL[rcVal]'(by wr_omega) = d.inFL.getD rcVal 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
        sep_step -- seq_assoc
        sep_step -- fr := mem[pInF + rc]
        try subst fr
        sep_step -- if fr == 1
        · have hfr1 : d.inFL.getD rcVal 0 = 1 := by rw [← hfr_get]; wr_omega
          have ht2_eq : t2 = t1 + 1 := by simp only [t2, hrc_lt, hfr1, and_self, ↓reduceIte]
          have hq2_eq : q2 = q1.set t1 rcVal := by simp only [q2, hrc_lt, hfr1, and_self, ↓reduceIte]
          sep_step -- seq_assoc
          sep_step -- mem[pQ + tail] := rc
          sep_step -- tail := tail + 1
          have hinv' : RefGraftBfsPrefixInv d (k + 1) (tail + 1) (qCur.set tail rcVal) := by
            rw [RefGraftBfsPrefixInv_def, hstep_eq]; dsimp only
            exact ⟨by wr_omega, by wr_omega, by rw [hq2_eq, hq1_eq, ht1_eq]⟩
          sep_step -- head := head + 1
        · have hfr0 : d.inFL.getD rcVal 0 ≠ 1 := by rw [← hfr_get]; wr_omega
          have ht2_eq : t2 = t1 := by simp only [t2, hrc_lt, hfr0, and_false, ↓reduceIte]
          have hq2_eq : q2 = q1 := by simp only [q2, hrc_lt, hfr0, and_false, ↓reduceIte]
          sep_step -- skip
          have hinv' : RefGraftBfsPrefixInv d (k + 1) tail qCur := by
            rw [RefGraftBfsPrefixInv_def, hstep_eq]; dsimp only
            exact ⟨by wr_omega, by wr_omega, by rw [hq2_eq, hq1_eq]⟩
          sep_step -- head := head + 1
      · have hrc_ge : ¬ rcVal < d.cap := by wr_omega
        have ht2_eq : t2 = t1 := by simp only [t2, hrc_ge, false_and, ↓reduceIte]
        have hq2_eq : q2 = q1 := by simp only [q2, hrc_ge, false_and, ↓reduceIte]
        sep_step -- skip
        have hinv' : RefGraftBfsPrefixInv d (k + 1) tail qCur := by
          rw [RefGraftBfsPrefixInv_def, hstep_eq]; dsimp only
          exact ⟨by wr_omega, by wr_omega, by rw [hq2_eq, hq1_eq]⟩
        sep_step -- head := head + 1
  · rw [RefGraftBfsPrefixInv_def] at hinv
    rcases hinv with ⟨hk_le, htail, hqCur⟩
    have hk_eq : k = d.nExp := by
      by_contra hne
      have := (hsteps k (by wr_omega)).1; wr_omega
    subst hk_eq; subst hqCur
    have htail_eq : tail = d.nExp := by rw [htail, hfinal]
    sep_step -- return tail
  · rw [RefGraftBfsPrefixInv_def]; exact ⟨by wr_omega, rfl, rfl⟩

end RefGraftBfsPrefix

/-! ## Section 2: Dense Vertex ID Assignment (`refGraftAssignBagIds`, `refGraftAssignIds`) -/

section RefGraftAssignIds

/-- Assigns dense IDs to vertices of one bag `bagRow[0..bl)` not in `X` and not yet assigned. -/
def refGraftAssignBagModel (bagRow inXL : List ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, numV, mapV, vOf => (numV, mapV, vOf)
  | j + 1, numV, mapV, vOf =>
    let r := refGraftAssignBagModel bagRow inXL j numV mapV vOf
    let v := bagRow.getD j 0
    if inXL.getD v 0 = 0 ∧ r.2.1.getD v 0 = 0 then
      (r.1 + 1, r.2.1.set v (r.1 + 1), r.2.2.set r.1 v)
    else r

lemma refGraftAssignBagModel_props (bagRow inXL : List ℕ) (j numV : ℕ) (mapV vOf : List ℕ) :
    let r := refGraftAssignBagModel bagRow inXL j numV mapV vOf
    r.1 ≤ numV + j ∧ numV ≤ r.1 ∧ r.2.1.length = mapV.length ∧ r.2.2.length = vOf.length := by
  induction j with
  | zero => exact ⟨le_rfl, le_rfl, rfl, rfl⟩
  | succ j ih =>
    simp only [refGraftAssignBagModel]
    split_ifs <;> (try simp only [List.length_set]) <;> wr_omega

lemma refGraftAssignBagModel_succ (bagRow inXL : List ℕ) (j numV : ℕ) (mapV vOf : List ℕ) :
    refGraftAssignBagModel bagRow inXL (j + 1) numV mapV vOf =
      let r := refGraftAssignBagModel bagRow inXL j numV mapV vOf
      let v := bagRow.getD j 0
      if inXL.getD v 0 = 0 ∧ r.2.1.getD v 0 = 0 then
        (r.1 + 1, r.2.1.set v (r.1 + 1), r.2.2.set r.1 v)
      else r := rfl

wram_def refGraftAssignBagIds (pBagRow, bl, pInX, pMapV, pVertOfId, numV0) {
  numV := numV0
  j := 0
  while j < bl {
    v := mem[pBagRow + j]
    ix := mem[pInX + v]
    if ix == 0 {
      mv := mem[pMapV + v]
      if mv == 0 {
        mem[pMapV + v] := numV + 1
        mem[pVertOfId + numV] := v
        numV := numV + 1
      }
    }
    j := j + 1
  }
  return numV
}

structure RefGraftAssignBagIn where
  n : ℕ
  bl : ℕ
  numV0 : ℕ
  bagRow : List ℕ
  inXL : List ℕ
  mapV : List ℕ
  vertOfId : List ℕ

def refGraftAssignBagIdsSpec (ws : ℕ) : Spec RefGraftAssignBagIn where
  pre := fun d args =>
    ⨆ (pBagRow : ℕ) (pInX : ℕ) (pMapV : ℕ) (pVertOfId : ℕ),
      ⌜args = [pBagRow, d.bl, pInX, pMapV, pVertOfId, d.numV0] ∧
        d.bl ≤ d.bagRow.length ∧
        d.inXL.length = d.n ∧ d.mapV.length = d.n ∧
        d.numV0 + d.bl ≤ d.vertOfId.length ∧
        (∀ j < d.bl, d.bagRow.getD j 0 < d.n) ∧
        d.n + d.vertOfId.length + d.bagRow.length + 32 < 2 ^ ws⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pInX d.inXL *
      Assn.list pMapV d.mapV * Assn.list pVertOfId d.vertOfId
  post := fun d args outNumV =>
    ⨆ (pBagRow : ℕ) (pInX : ℕ) (pMapV : ℕ) (pVertOfId : ℕ),
      let r := refGraftAssignBagModel d.bagRow d.inXL d.bl d.numV0 d.mapV d.vertOfId
      ⌜args = [pBagRow, d.bl, pInX, pMapV, pVertOfId, d.numV0] ∧ outNumV = r.1⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pInX d.inXL *
      Assn.list pMapV r.2.1 * Assn.list pVertOfId r.2.2

private irreducible_def RefGraftAssignBagInv (d : RefGraftAssignBagIn)
    (j numV : ℕ) (mapCur vOfCur : List ℕ) : Prop :=
  let r := refGraftAssignBagModel d.bagRow d.inXL j d.numV0 d.mapV d.vertOfId
  j ≤ d.bl ∧ numV = r.1 ∧ mapCur = r.2.1 ∧ vOfCur = r.2.2

set_option maxHeartbeats 500000 in
theorem refGraftAssignBagIds_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftAssignBagIds) :
    Meets ws prog f ((refGraftAssignBagIdsSpec ws).withCost fun d _ => 75 * d.bl + 30) := by
  sep_enter d with hbl_len hinL hmapL hvofL hverts hws
  sep_words
  have hpBag_end : 0 < d.bagRow.length → pBagRow + d.bagRow.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpInX_end : 0 < d.n → pInX + d.n ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpMap_end : 0 < d.n → pMapV + d.n ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpVof_end : 0 < d.vertOfId.length → pVertOfId + d.vertOfId.length ≤ 2 ^ ws := fun h => by
    have := hwords_4 (List.ne_nil_of_length_pos h); wr_omega
  sep_step -- numV := numV0
  sep_step -- j := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[pBagRow, d.bl, pInX, pMapV, pVertOfId, d.numV0, st.2.1, st.1,
       st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      RefGraftAssignBagInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      75 * (d.bl - st.1) + 12,
      [Assn.list pBagRow d.bagRow, Assn.list pInX d.inXL,
       Assn.list pMapV st.2.2.1, Assn.list pVertOfId st.2.2.2.1]⟩ : SInv))
    (fun st => d.bl - st.1)
    from (0, d.numV0, d.mapV, d.vertOfId, 0, 0, 0) with ⟨j, numV, mapCur, vOfCur, v0, ix0, mv0⟩
  · rw [RefGraftAssignBagInv_def] at hinv
    rcases hinv with ⟨hj_le, hnumV, hmapCur, hvOfCur⟩
    have hj_lt : j < d.bl := by wr_omega
    have hprops := refGraftAssignBagModel_props d.bagRow d.inXL j d.numV0 d.mapV d.vertOfId
    have hmap_len : mapCur.length = d.n := by rw [hmapCur, hprops.2.2.1, hmapL]
    have hvof_len : vOfCur.length = d.vertOfId.length := by rw [hvOfCur, hprops.2.2.2]
    have hnumV_le : numV ≤ d.numV0 + j := by rw [hnumV]; exact hprops.1
    wr_set vVal := d.bagRow[j]'(by wr_omega)
    have hv_get : d.bagRow.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_lt : vVal < d.n := by rw [← hv_get]; exact hverts j hj_lt
    have hix_get : d.inXL[vVal]'(by wr_omega) = d.inXL.getD vVal 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hmv_get : mapCur[vVal]'(by wr_omega) = mapCur.getD vVal 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hpBag_j : pBagRow + j < 2 ^ ws := by have := hpBag_end (by wr_omega); wr_omega
    have hpInX_v : pInX + vVal < 2 ^ ws := by have := hpInX_end (by wr_omega); wr_omega
    have hpMap_v : pMapV + vVal < 2 ^ ws := by have := hpMap_end (by wr_omega); wr_omega
    have hpVof_n : pVertOfId + numV < 2 ^ ws := by have := hpVof_end (by wr_omega); wr_omega
    sep_step -- v := mem[pBagRow + j]
    have hv1 : v = vVal := hv; subst hv1
    sep_step -- ix := mem[pInX + v]
    subst ix
    sep_step -- if ix == 0
    · have hix0 : d.inXL.getD vVal 0 = 0 := by rw [← hix_get]; exact hcond_1
      sep_step -- seq_assoc
      sep_step -- mv := mem[pMapV + v]
      sep_step -- if mv == 0
      · have hmv0 : mapCur.getD vVal 0 = 0 := by rw [← hmv_get]; exact hcond_2
        sep_step -- seq_assoc
        sep_step -- mem[pMapV + v] := numV + 1
        sep_step -- mem[pVertOfId + numV] := v
        sep_step -- numV := numV + 1
        have hinv' : RefGraftAssignBagInv d (j + 1) (numV + 1) (mapCur.set vVal (numV + 1)) (vOfCur.set numV vVal) := by
          rw [RefGraftAssignBagInv_def, refGraftAssignBagModel_succ]
          dsimp only; rw [hv_get, ← hmapCur, ← hnumV, ← hvOfCur]
          rw [ite_eq_left_iff.mpr fun h => absurd ⟨hix0, hmv0⟩ h]; exact ⟨by wr_omega, rfl, rfl, rfl⟩
        sep_step -- j := j + 1
        sep_step -- close loop step
      · have hmvne : mapCur.getD vVal 0 ≠ 0 := by rw [← hmv_get]; exact hcond_2
        sep_step -- skip
        have hinv' : RefGraftAssignBagInv d (j + 1) numV mapCur vOfCur := by
          rw [RefGraftAssignBagInv_def, refGraftAssignBagModel_succ]
          dsimp only; rw [hv_get, ← hmapCur, hix0]
          simp only [hmvne, and_false, ↓reduceIte]; exact ⟨by wr_omega, hnumV, hmapCur, hvOfCur⟩
        sep_step -- j := j + 1
    · have hixne : d.inXL.getD vVal 0 ≠ 0 := by rw [← hix_get]; exact hcond_1
      sep_step -- skip
      have hinv' : RefGraftAssignBagInv d (j + 1) numV mapCur vOfCur := by
        rw [RefGraftAssignBagInv_def, refGraftAssignBagModel_succ]
        dsimp only; rw [hv_get, ← hmapCur]
        simp only [hixne, false_and, ↓reduceIte]; exact ⟨by wr_omega, hnumV, hmapCur, hvOfCur⟩
      sep_step -- j := j + 1
  · rw [RefGraftAssignBagInv_def] at hinv
    rcases hinv with ⟨hj_le, hnumV, hmapCur, hvOfCur⟩
    have hj_eq : j = d.bl := by wr_omega
    subst hj_eq; subst hnumV; subst hmapCur; subst hvOfCur
    sep_step -- return numV
  · rw [RefGraftAssignBagInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩

/-- Outer model: assigns dense IDs across `expOrd[0..k)`. -/
def refGraftAssignIdsModel (B : ℕ) (expOrd blL bagFlat inXL : List ℕ) :
    ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | 0, mapV, vOf => (0, mapV, vOf)
  | i + 1, mapV, vOf =>
    let r := refGraftAssignIdsModel B expOrd blL bagFlat inXL i mapV vOf
    let t := expOrd.getD i 0
    refGraftAssignBagModel (flatRow bagFlat B t) inXL (blL.getD t 0) r.1 r.2.1 r.2.2

lemma refGraftAssignIdsModel_props (B : ℕ) (expOrd blL bagFlat inXL : List ℕ)
    (hbl : ∀ i < expOrd.length, blL.getD (expOrd.getD i 0) 0 ≤ B)
    (i : ℕ) (hi : i ≤ expOrd.length) (mapV vOf : List ℕ) :
    let r := refGraftAssignIdsModel B expOrd blL bagFlat inXL i mapV vOf
    r.1 ≤ i * B ∧ r.2.1.length = mapV.length ∧ r.2.2.length = vOf.length := by
  induction i with
  | zero => simp [refGraftAssignIdsModel]
  | succ i ih =>
    have ih' := ih (by wr_omega)
    simp only [refGraftAssignIdsModel]
    wr_set r := refGraftAssignIdsModel B expOrd blL bagFlat inXL i mapV vOf
    have hp := refGraftAssignBagModel_props (flatRow bagFlat B (expOrd.getD i 0)) inXL
      (blL.getD (expOrd.getD i 0) 0) r.1 r.2.1 r.2.2
    have hb := hbl i (by wr_omega)
    refine ⟨?_, by rw [hp.2.2.1, ih'.2.1], by rw [hp.2.2.2, ih'.2.2]⟩
    calc (refGraftAssignBagModel _ _ _ _ _ _).1 ≤ r.1 + blL.getD (expOrd.getD i 0) 0 := hp.1
      _ ≤ i * B + B := Nat.add_le_add ih'.1 hb
      _ = (i + 1) * B := by ring

wram_def refGraftAssignIds (bagIdsP : ℕ) (pExpOrd, nExp, pBagLen, pBag, pInX, pMapV, pVertOfId, B) {
  numV := 0
  i := 0
  while i < nExp {
    t := mem[pExpOrd + i]
    bl := mem[pBagLen + t]
    numV := bagIdsP(pBag + t * B, bl, pInX, pMapV, pVertOfId, numV)
    i := i + 1
  }
  return numV
}

structure RefGraftAssignIdsIn where
  cap : ℕ
  n : ℕ
  B : ℕ
  expOrd : List ℕ
  blL : List ℕ
  bagFlat : List ℕ
  inXL : List ℕ
  mapV : List ℕ
  vertOfId : List ℕ

def refGraftAssignIdsSpec (ws : ℕ) : Spec RefGraftAssignIdsIn where
  pre := fun d args =>
    ⨆ (pExpOrd : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pMapV : ℕ) (pVertOfId : ℕ),
      ⌜args = [pExpOrd, d.expOrd.length, pBagLen, pBag, pInX, pMapV, pVertOfId, d.B] ∧
        1 ≤ d.B ∧ d.blL.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        d.inXL.length = d.n ∧ d.mapV.length = d.n ∧
        d.expOrd.length * d.B ≤ d.vertOfId.length ∧
        (∀ i < d.expOrd.length,
          let t := d.expOrd.getD i 0
          t < d.cap ∧ d.blL.getD t 0 ≤ d.B ∧
          ∀ j < d.blL.getD t 0, (flatRow d.bagFlat d.B t).getD j 0 < d.n) ∧
        d.cap * d.B + d.n + d.vertOfId.length + d.expOrd.length + 32 < 2 ^ ws⌝ *
      Assn.list pExpOrd d.expOrd * Assn.list pBagLen d.blL * Assn.list pBag d.bagFlat *
      Assn.list pInX d.inXL * Assn.list pMapV d.mapV * Assn.list pVertOfId d.vertOfId
  post := fun d args outNumV =>
    ⨆ (pExpOrd : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pMapV : ℕ) (pVertOfId : ℕ),
      let r := refGraftAssignIdsModel d.B d.expOrd d.blL d.bagFlat d.inXL d.expOrd.length d.mapV d.vertOfId
      ⌜args = [pExpOrd, d.expOrd.length, pBagLen, pBag, pInX, pMapV, pVertOfId, d.B] ∧ outNumV = r.1⌝ *
      Assn.list pExpOrd d.expOrd * Assn.list pBagLen d.blL * Assn.list pBag d.bagFlat *
      Assn.list pInX d.inXL * Assn.list pMapV r.2.1 * Assn.list pVertOfId r.2.2

private irreducible_def RefGraftAssignIdsInv (d : RefGraftAssignIdsIn)
    (i numV : ℕ) (mapCur vOfCur : List ℕ) : Prop :=
  let r := refGraftAssignIdsModel d.B d.expOrd d.blL d.bagFlat d.inXL i d.mapV d.vertOfId
  i ≤ d.expOrd.length ∧ numV = r.1 ∧ mapCur = r.2.1 ∧ vOfCur = r.2.2

set_option maxHeartbeats 600000 in
theorem refGraftAssignIds_meets {ws : ℕ} {prog : Program} {f bagIdsP : ℕ}
    (hp : prog.procs[f]? = some (refGraftAssignIds bagIdsP))
    (hbag : Meets ws prog bagIdsP ((refGraftAssignBagIdsSpec ws).withCost fun d _ => 75 * d.bl + 30)) :
    Meets ws prog f ((refGraftAssignIdsSpec ws).withCost fun d _ =>
      d.expOrd.length * (75 * d.B + 75) + 30) := by
  sep_enter d with hB hblL hbagL hinL hmapL hvofL hexp hws
  sep_words
  wr_set nExp := d.expOrd.length
  wr_set stepC := 75 * d.B + 75 with hstepC_def
  have hpExp_end : 0 < nExp → pExpOrd + nExp ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpBL_end : 0 < d.cap → pBagLen + d.cap ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_end : 0 < d.cap * d.B → pBag + d.cap * d.B ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- numV := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pExpOrd, nExp, pBagLen, pBag, pInX, pMapV, pVertOfId, d.B,
       st.2.1, st.1, st.2.2.2.2.1, st.2.2.2.2.2],
      RefGraftAssignIdsInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      (nExp - st.1) * stepC + 12,
      [Assn.list pExpOrd d.expOrd, Assn.list pBagLen d.blL, Assn.list pBag d.bagFlat,
       Assn.list pInX d.inXL, Assn.list pMapV st.2.2.1, Assn.list pVertOfId st.2.2.2.1]⟩ : SInv))
    (fun st => nExp - st.1)
    from (0, 0, d.mapV, d.vertOfId, 0, 0) with ⟨i, numV, mapCur, vOfCur, t0, bl0⟩
  · rw [RefGraftAssignIdsInv_def] at hinv
    rcases hinv with ⟨hi_le, hnumV, hmapCur, hvOfCur⟩
    have hi_lt : i < nExp := by wr_omega
    obtain ⟨ht_cap, hbl_le, hverts_t⟩ := hexp i hi_lt
    have hprops := refGraftAssignIdsModel_props d.B d.expOrd d.blL d.bagFlat d.inXL
      (fun j hj => (hexp j hj).2.1) i (by wr_omega) d.mapV d.vertOfId
    wr_set tVal := d.expOrd[i]'hi_lt
    have ht_get : d.expOrd.getD i 0 = tVal := List.getD_eq_getElem _ _ hi_lt
    have ht_lt : tVal < d.cap := by rw [← ht_get]; exact ht_cap
    wr_set blVal := d.blL[tVal]'(by wr_omega)
    have hbl_get : d.blL.getD tVal 0 = blVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hbl_B : blVal ≤ d.B := by rw [← hbl_get, ← ht_get]; exact hbl_le
    have hnumV_le : numV ≤ i * d.B := by rw [hnumV]; exact hprops.1
    have hnumV_bl_le : numV + blVal ≤ vOfCur.length := by
      rw [hvOfCur, hprops.2.2]
      have h1 : (i + 1) * d.B ≤ nExp * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have h2 : i * d.B + d.B = (i + 1) * d.B := by ring
      wr_omega
    have htB_lt : tVal * d.B + d.B ≤ d.cap * d.B := by
      have : (tVal + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      wr_linarith
    have htB_ws : tVal * d.B < 2 ^ ws := by wr_omega
    have hpExp_i : pExpOrd + i < 2 ^ ws := by have := hpExp_end (by wr_omega); wr_omega
    have hpBL_t : pBagLen + tVal < 2 ^ ws := by have := hpBL_end (by wr_omega); wr_omega
    have hpBag_t : pBag + tVal * d.B < 2 ^ ws := by
      have := hpBag_end (Nat.mul_pos (by wr_omega) (by wr_omega)); wr_omega
    sep_step -- t := mem[pExpOrd + i]
    have ht1 : t = tVal := ht; subst ht1
    sep_step -- bl := mem[pBagLen + t]
    have hbl1 : bl = blVal := hbl; subst hbl1
    sep_apply (assn_flat_split_row pBag hbagL ht_lt)
    have hrow_len : (flatRow d.bagFlat d.B tVal).length = d.B := flatRow_length hbagL ht_lt
    have hverts_row : ∀ j < blVal, (flatRow d.bagFlat d.B tVal).getD j 0 < d.n := fun j hj => by
      rw [ht_get, hbl_get] at hverts_t; exact hverts_t j hj
    have hcost_step : 75 * blVal + 30 + ((nExp - (i + 1)) * stepC + 12) + 45 ≤ (nExp - i) * stepC + 12 := by
      have hsub : nExp - i = (nExp - (i + 1)) + 1 := by wr_omega
      rw [hsub, Nat.add_mul, one_mul, hstepC_def]
      have : 75 * blVal ≤ 75 * d.B := Nat.mul_le_mul_left 75 hbl_B
      wr_omega
    sep_step from (RefGraftAssignBagIn.mk d.n blVal numV (flatRow d.bagFlat d.B tVal) d.inXL mapCur vOfCur)
    sep_apply (assn_flat_split_row pBag hbagL ht_lt).symm
    have hinv' : RefGraftAssignIdsInv d (i + 1)
        (refGraftAssignBagModel (flatRow d.bagFlat d.B tVal) d.inXL blVal numV mapCur vOfCur).1
        (refGraftAssignBagModel (flatRow d.bagFlat d.B tVal) d.inXL blVal numV mapCur vOfCur).2.1
        (refGraftAssignBagModel (flatRow d.bagFlat d.B tVal) d.inXL blVal numV mapCur vOfCur).2.2 := by
      rw [RefGraftAssignIdsInv_def]
      dsimp only [refGraftAssignIdsModel]
      rw [ht_get, hbl_get, ← hnumV, ← hmapCur, ← hvOfCur]
      exact ⟨by wr_omega, rfl, rfl, rfl⟩
    sep_step -- i := i + 1
  · rw [RefGraftAssignIdsInv_def] at hinv
    rcases hinv with ⟨hi_le, hnumV, hmapCur, hvOfCur⟩
    have hi_eq : i = nExp := by wr_omega
    subst hi_eq; subst hnumV; subst hmapCur; subst hvOfCur
    sep_step -- return numV
  · rw [RefGraftAssignIdsInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩

end RefGraftAssignIds

end MinorDecomp.Dyn
