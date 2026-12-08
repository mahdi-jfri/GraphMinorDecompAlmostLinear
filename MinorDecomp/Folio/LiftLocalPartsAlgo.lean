module

public import MinorDecomp.Folio.LiftLocalProofAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Verified `extractLocalRow` Part 2a (`findLocalParts`, `collectPadPorts`, `emitLocalEdges`)

Middle procedures for the verified decomposition of `extractLocalRow` (Lemma 14.2, Section 14).
Combined with `LiftLocalEmitAlgo.lean`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `findLocalPartsProg` -/

wram_def findLocalPartsProg (fillP bfsP : ℕ) (n_i, rN_J, brOfLocPtr, trMat, partOfOut, partBrOut, que) {
  x := fillP(partOfOut, n_i, n_i)
  numParts := 0
  w := 0
  while w < n_i {
    bw := mem[brOfLocPtr + w]
    pw := mem[partOfOut + w]
    if bw < rN_J {
      if pw == n_i {
        mem[partBrOut + numParts] := bw
        x := bfsP(n_i, trMat, w, numParts, partOfOut, que)
        numParts := numParts + 1
      } else {
        skip
      }
    } else {
      skip
    }
    w := w + 1
  }
  return numParts
}

def findLocalPartsSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List ℕ) where
  pre := fun (n_i, rN_J, brOfLoc, trEdges, mat) args =>
    ⨆ (brOfLocPtr : ℕ) (trMat : ℕ) (partOfOut : ℕ) (partBrOut : ℕ) (que : ℕ),
    ⌜args = [n_i, rN_J, brOfLocPtr, trMat, partOfOut, partBrOut, que] ∧
      IsLocalPairMat n_i trEdges mat ∧
      brOfLoc.length = n_i ∧
      (∀ u < n_i, brOfLoc.getD u rN_J ≤ rN_J) ∧
      (∀ e ∈ trEdges, e.1 < n_i ∧ e.2 < n_i ∧
        brOfLoc.getD e.1 rN_J < rN_J ∧ brOfLoc.getD e.1 rN_J = brOfLoc.getD e.2 rN_J) ∧
      brOfLocPtr + n_i < 2 ^ w ∧ trMat + n_i * n_i < 2 ^ w ∧
      partOfOut + n_i < 2 ^ w ∧ partBrOut + n_i < 2 ^ w ∧ que + n_i < 2 ^ w ∧
      n_i * n_i + 4 < 2 ^ w ∧ rN_J + 2 < 2 ^ w⌝ *
    Assn.list brOfLocPtr brOfLoc *
    Assn.list trMat mat *
    Assn.block partOfOut n_i *
    Assn.block partBrOut n_i *
    Assn.block que n_i
  post := fun (n_i, rN_J, brOfLoc, trEdges, mat) args numParts =>
    ⨆ (brOfLocPtr : ℕ) (trMat : ℕ) (partOfOut : ℕ) (partBrOut : ℕ) (que : ℕ)
      (partOf : List ℕ) (partBranch : List ℕ),
    ⌜args = [n_i, rN_J, brOfLocPtr, trMat, partOfOut, partBrOut, que] ∧
      numParts ≤ n_i ∧
      partOf.length = n_i ∧ partBranch.length = numParts ∧
      (∀ idx < numParts, partBranch.getD idx 0 < rN_J) ∧
      (∀ u < n_i, (partOf.getD u n_i < numParts ↔ brOfLoc.getD u rN_J < rN_J) ∧
        (partOf.getD u n_i < numParts ∨ partOf.getD u n_i = n_i)) ∧
      (∀ u < n_i, partOf.getD u n_i < numParts → partBranch.getD (partOf.getD u n_i) 0 = brOfLoc.getD u rN_J) ∧
      (∀ idx < numParts, ∃ u < n_i, partOf.getD u n_i = idx) ∧
      (∀ idx < numParts, ((localPairGraph n_i trEdges).induce {u : ℕ | u < n_i ∧ partOf.getD u n_i = idx}).Connected) ∧
      (∀ u₁ < n_i, ∀ u₂ < n_i, (localPairGraph n_i trEdges).Adj u₁ u₂ →
        partOf.getD u₁ n_i < numParts → partOf.getD u₂ n_i = partOf.getD u₁ n_i)⌝ *
    Assn.list brOfLocPtr brOfLoc *
    Assn.list trMat mat *
    Assn.list partOfOut partOf *
    Assn.list partBrOut partBranch *
    Assn.block (partBrOut + numParts) (n_i - numParts) *
    Assn.block que n_i

def findLocalPartsCost (n_i : ℕ) : ℕ :=
  n_i * (bfsMarkPartCost n_i + 60) + 20 * n_i + 60

private lemma nat_mul_add_inj' {n a b c d : ℕ} (hb : b < n) (hd : d < n)
    (h : a * n + b = c * n + d) : a = c ∧ b = d := by
  have hac : a = c := by wr_nlinarith
  exact ⟨hac, by wr_nlinarith⟩

private lemma reachable_preserves_brOfLoc {n_i rN_J : ℕ} {brOfLoc : List ℕ} {trEdges : List (ℕ × ℕ)}
    (htr_br : ∀ e ∈ trEdges, e.1 < n_i ∧ e.2 < n_i ∧
      brOfLoc.getD e.1 rN_J < rN_J ∧ brOfLoc.getD e.1 rN_J = brOfLoc.getD e.2 rN_J)
    {S : Set ℕ} {a b : S}
    (hr : ((localPairGraph n_i trEdges).induce S).Reachable a b) :
    brOfLoc.getD a.1 rN_J = brOfLoc.getD b.1 rN_J := by
  obtain ⟨wk⟩ := hr
  induction wk with
  | nil => rfl
  | cons hadj _ ih =>
    obtain ⟨_, _, _, e, he, hcases⟩ := hadj
    have heq := (htr_br e he).2.2.2
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only [Function.Embedding.subtype_apply] at h1 h2
      rw [← h1, heq, h2]; exact ih
    · dsimp only [Function.Embedding.subtype_apply] at h1 h2
      rw [← h2, ← heq, h1]; exact ih

set_option maxHeartbeats 1200000 in
theorem findLocalParts_meets {w : ℕ} {prog : Program} {f fillP bfsP : ℕ}
    (hp : prog.procs[f]? = some (findLocalPartsProg fillP bfsP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hbfs : Meets w prog bfsP ((bfsMarkPartSpec w).withCost fun x _ => bfsMarkPartCost x.1)) :
    Meets w prog f ((findLocalPartsSpec w).withCost fun x _ => findLocalPartsCost x.1) := by
  sep_enter ⟨n_i, rN_J, brOfLoc, trEdges, mat⟩ with hmat hbr_len hbr_le htr_br hbrW htrW hpoW hpbW hqueW hnnW hrNW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hni_w : n_i + 2 < 2 ^ w := by wr_nlinarith
  refine se_unpack_block (pre := [Assn.list brOfLocPtr brOfLoc, Assn.list trMat mat])
    (post := [Assn.block partBrOut n_i, Assn.block que n_i]) fun po0 hpo0 => ?_
  refine se_unpack_block (pre := [Assn.list brOfLocPtr brOfLoc, Assn.list trMat mat, Assn.list partOfOut po0])
    (post := [Assn.block que n_i]) fun pb0 hpb0 => ?_
  sep_step from (po0, n_i) -- fillP(partOfOut, n_i, n_i)
  sep_step -- numParts := 0
  sep_step -- w := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      let u := st.1; let np := st.2.1; let bw_ := st.2.2.1; let pw_ := st.2.2.2.1
      let poL := st.2.2.2.2.1; let pbL := st.2.2.2.2.2
      ⟨[n_i, rN_J, brOfLocPtr, trMat, partOfOut, partBrOut, que, 0, np, u, bw_, pw_],
       u ≤ n_i ∧ np ≤ u ∧ poL.length = n_i ∧ pbL.length = n_i ∧
         (∀ idx < np, pbL.getD idx 0 < rN_J) ∧
         (∀ x < n_i, poL.getD x n_i < np ∨ poL.getD x n_i = n_i) ∧
         (∀ x < u, brOfLoc.getD x rN_J < rN_J → poL.getD x n_i < np) ∧
         (∀ x < n_i, poL.getD x n_i < np → brOfLoc.getD x rN_J < rN_J ∧
           pbL.getD (poL.getD x n_i) 0 = brOfLoc.getD x rN_J) ∧
         (∀ idx < np, ∃ x < n_i, poL.getD x n_i = idx) ∧
         (∀ idx < np, ((localPairGraph n_i trEdges).induce {x : ℕ | x < n_i ∧ poL.getD x n_i = idx}).Connected) ∧
         (∀ x₁ < n_i, ∀ x₂ < n_i, (localPairGraph n_i trEdges).Adj x₁ x₂ →
           poL.getD x₁ n_i < np → poL.getD x₂ n_i = poL.getD x₁ n_i),
       (n_i - u) * (bfsMarkPartCost n_i + 60) + 30,
       [Assn.list brOfLocPtr brOfLoc, Assn.list trMat mat, Assn.list partOfOut poL,
        Assn.list partBrOut pbL, Assn.block que n_i]⟩)
    (fun st => n_i - st.1)
    from (0, 0, 0, 0, List.replicate po0.length n_i, pb0)
    with ⟨u, np, bw_, pw_, poL, pbL⟩
  · have hu_lt : u < n_i := by wr_omega
    have hbw_get : brOfLoc[u]'(by wr_omega) = brOfLoc.getD u rN_J := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hpw_get : poL[u]'(by wr_omega) = poL.getD u n_i := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- bw := mem[brOfLocPtr + u]
    sep_step -- pw := mem[partOfOut + u]
    sep_step -- if bw < rN_J
    · sep_step -- if pw == n_i
      · sep_step; sep_step -- mem[partBrOut + numParts] := bw
        sep_step; sep_step from (n_i, trEdges, mat, u, np, poL) -- bfsP(n_i, trMat, u, np, partOfOut, que)
        sep_step -- numParts := numParts + 1
        sep_step -- w := w + 1
        · intro idx hidx
          rw [List.getD_eq_getElem (pbL.set np _) 0 (by simp [hinv_3]; wr_omega)]
          by_cases he : idx = np
          · subst idx; rw [List.getElem_set_self (by simp [hinv_3]; wr_omega), hbw_get]; wr_omega
          · rw [List.getElem_set_ne (by wr_omega)]
            have := hinv_4 idx (by wr_omega); rwa [List.getD_eq_getElem pbL 0 (by wr_omega)] at this
        · intro x hx hbrx
          by_cases hxu : x = u
          · subst x; wr_omega
          · have hlt := hinv_6 x (by wr_omega) hbrx
            have := ‹∀ x < n_i, poL.getD x n_i < np → partOf1.getD x n_i = poL.getD x n_i› x (by wr_omega) hlt
            wr_omega
        · intro x hx hp1x
          by_cases he : partOf1.getD x n_i = np
          · have hreach := ‹∀ x < n_i, ∀ hps : partOf1.getD u n_i = np, ∀ hpu : partOf1.getD x n_i = np,
              ∀ hs : u < n_i, ∀ hx' : x < n_i,
              ((localPairGraph n_i trEdges).induce {y : ℕ | y < n_i ∧ partOf1.getD y n_i = np}).Reachable
                ⟨u, hs, hps⟩ ⟨x, hx', hpu⟩› x hx ‹partOf1.getD u n_i = np› he hu_lt hx
            have hbreq : brOfLoc.getD u rN_J = brOfLoc.getD x rN_J := reachable_preserves_brOfLoc htr_br hreach
            rw [he, List.getD_eq_getElem (pbL.set np _) 0 (by simp [hinv_3]; wr_omega),
              List.getElem_set_self (by simp [hinv_3]; wr_omega), hbw_get]
            exact ⟨by wr_omega, hbreq⟩
          · have hlt : partOf1.getD x n_i < np := by wr_omega
            have hold := ‹∀ x < n_i, partOf1.getD x n_i < np → poL.getD x n_i = partOf1.getD x n_i› x hx hlt
            rw [List.getD_eq_getElem (pbL.set np _) 0 (by simp only [List.length_set, hinv_3]; wr_omega),
              List.getElem_set_ne (by wr_omega)]
            have h := hinv_7 x hx (by rw [hold]; exact hlt)
            refine ⟨h.1, ?_⟩
            have h2 := h.2
            rw [hold, List.getD_eq_getElem pbL 0 (by wr_omega)] at h2
            exact h2
        · intro idx hidx
          by_cases he : idx = np
          · subst idx; exact ⟨u, hu_lt, ‹partOf1.getD u n_i = np›⟩
          · obtain ⟨x, hx, hpx⟩ := hinv_8 idx (by wr_omega)
            have := ‹∀ x < n_i, poL.getD x n_i < np → partOf1.getD x n_i = poL.getD x n_i› x hx (by wr_omega)
            exact ⟨x, hx, by wr_omega⟩
        · intro idx hidx
          by_cases he : idx = np
          · subst idx
            have hstart_mem : u ∈ {x : ℕ | x < n_i ∧ partOf1.getD x n_i = np} :=
              ⟨hu_lt, ‹partOf1.getD u n_i = np›⟩
            have : Nonempty {x : ℕ | x < n_i ∧ partOf1.getD x n_i = np} := ⟨⟨u, hstart_mem⟩⟩
            refine SimpleGraph.Connected.mk fun a b => ?_
            have hra := ‹∀ x < n_i, ∀ hps : partOf1.getD u n_i = np, ∀ hpu : partOf1.getD x n_i = np,
              ∀ hs : u < n_i, ∀ hx' : x < n_i,
              ((localPairGraph n_i trEdges).induce {y : ℕ | y < n_i ∧ partOf1.getD y n_i = np}).Reachable
                ⟨u, hs, hps⟩ ⟨x, hx', hpu⟩› a.1 a.2.1 ‹partOf1.getD u n_i = np› a.2.2 hu_lt a.2.1
            have hrb := ‹∀ x < n_i, ∀ hps : partOf1.getD u n_i = np, ∀ hpu : partOf1.getD x n_i = np,
              ∀ hs : u < n_i, ∀ hx' : x < n_i,
              ((localPairGraph n_i trEdges).induce {y : ℕ | y < n_i ∧ partOf1.getD y n_i = np}).Reachable
                ⟨u, hs, hps⟩ ⟨x, hx', hpu⟩› b.1 b.2.1 ‹partOf1.getD u n_i = np› b.2.2 hu_lt b.2.1
            exact hra.symm.trans hrb
          · have hset_eq : {x : ℕ | x < n_i ∧ partOf1.getD x n_i = idx} =
                {x : ℕ | x < n_i ∧ poL.getD x n_i = idx} := by
              ext x; simp only [Set.mem_ofPred_eq]
              constructor
              · rintro ⟨hx, h1⟩
                have hold := ‹∀ x < n_i, partOf1.getD x n_i < np → poL.getD x n_i = partOf1.getD x n_i› x hx (by wr_omega)
                exact ⟨hx, by wr_omega⟩
              · rintro ⟨hx, h0⟩
                have hnew := ‹∀ x < n_i, poL.getD x n_i < np → partOf1.getD x n_i = poL.getD x n_i› x hx (by wr_omega)
                exact ⟨hx, by wr_omega⟩
            rw [hset_eq]; exact hinv_9 idx (by wr_omega)
      · sep_step -- skip
        sep_step -- w := w + 1
        intro x hx hbrx
        by_cases hxu : x = u
        · subst x; rcases hinv_5 u hu_lt with hlt | heq; exact hlt; wr_omega
        · exact hinv_6 x (by wr_omega) hbrx
    · sep_step -- skip
      sep_step -- w := w + 1
      intro x hx hbrx
      by_cases hxu : x = u
      · subst x; wr_omega
      · exact hinv_6 x (by wr_omega) hbrx
  · have hueq : u = n_i := by wr_omega
    subst u
    wr_set pb := pbL.take np
    have hpb_len : pb.length = np := List.length_take_of_le (by wr_omega)
    sep_apply (show Assn.list partBrOut pbL ≤ Assn.list partBrOut pb * Assn.block (partBrOut + np) (n_i - np) by
      have hsp : pbL = pb ++ pbL.drop np := (List.take_append_drop np pbL).symm
      rw [hsp, Assn.list_append, hpb_len]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hinv_3])))
    sep_step -- return numParts
    · intro idx hidx
      rw [List.getD_eq_getElem pb 0 (by rw [hpb_len]; exact hidx)]; simp only [pb, List.getElem_take]
      have := hinv_4 idx hidx; rwa [List.getD_eq_getElem pbL 0 (by wr_omega)] at this
    · intro x hx
      exact ⟨⟨fun h => (hinv_7 x hx h).1, hinv_6 x hx⟩, hinv_5 x hx⟩
    · intro x hx hlt
      rw [List.getD_eq_getElem pb 0 (by rw [hpb_len]; exact hlt)]; simp only [pb, List.getElem_take]
      have := (hinv_7 x hx hlt).2; rwa [List.getD_eq_getElem pbL 0 (by wr_omega)] at this
  · unfold findLocalPartsCost; rw [hpo0]; push_cast
    have h0 : ((n_i : ℤ) - 0) * (↑(bfsMarkPartCost n_i) + 60) = ↑n_i * (↑(bfsMarkPartCost n_i) + 60) := by ring
    rw [h0]; wr_omega
  · intro x hx; right; rw [List.getD_eq_getElem _ _ (by simp [hpo0]; wr_omega), List.getElem_replicate]

/-! ## Section 2: `collectPadPortsProg` -/

wram_def collectPadPortsProg (a_i, n_i, partOfOut, padOut) {
  padLen := 0
  p := 0
  while p < a_i {
    pp := mem[partOfOut + p]
    if pp == n_i {
      mem[padOut + padLen] := p
      padLen := padLen + 1
    } else {
      skip
    }
    p := p + 1
  }
  return padLen
}

def collectPadPortsSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (a_i, n_i, partOf) args => ⨆ (partOfOut : ℕ) (padOut : ℕ),
    ⌜args = [a_i, n_i, partOfOut, padOut] ∧
      a_i ≤ n_i ∧ partOf.length = n_i ∧
      partOfOut + n_i < 2 ^ w ∧ padOut + a_i < 2 ^ w ∧
      n_i + 2 < 2 ^ w⌝ *
    Assn.list partOfOut partOf *
    Assn.block padOut a_i
  post := fun (a_i, n_i, partOf) args padLen => ⨆ (partOfOut : ℕ) (padOut : ℕ) (padPorts : List ℕ),
    ⌜args = [a_i, n_i, partOfOut, padOut] ∧ padLen = padPorts.length ∧ padPorts.length ≤ a_i ∧
      padPorts = (List.range a_i).filter fun p => partOf.getD p n_i == n_i⌝ *
    Assn.list partOfOut partOf *
    Assn.list padOut padPorts *
    Assn.block (padOut + padPorts.length) (a_i - padPorts.length)

def collectPadPortsCost (a_i : ℕ) : ℕ := 45 * a_i + 35

set_option maxHeartbeats 600000 in
theorem collectPadPorts_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some collectPadPortsProg) :
    Meets w prog f ((collectPadPortsSpec w).withCost fun x _ => collectPadPortsCost x.1) := by
  sep_enter ⟨a_i, n_i, partOf⟩ with ha_le hpo_len hpoW hpadW hnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  refine se_unpack_block (pre := [Assn.list partOfOut partOf]) (post := []) fun pad0 hpad0 => ?_
  sep_step -- padLen := 0
  sep_step -- p := 0
  sep_while
    (fun (st : ℕ × ℕ × List ℕ) =>
      let p := st.1; let pp_ := st.2.1; let padL := st.2.2
      let pref := (List.range p).filter fun q => partOf.getD q n_i == n_i
      ⟨[a_i, n_i, partOfOut, padOut, pref.length, p, pp_],
       p ≤ a_i ∧ padL.length = a_i ∧ padL.take pref.length = pref,
       45 * (a_i - p) + 20,
       [Assn.list partOfOut partOf, Assn.list padOut padL]⟩)
    (fun st => a_i - st.1)
    from (0, 0, pad0)
    with ⟨p, pp_, padL⟩
  · have hp_lt : p < a_i := by wr_omega
    wr_set pref := (List.range p).filter fun q => partOf.getD q n_i == n_i
    have hpref_le : pref.length ≤ p := by
      have := List.length_filter_le (fun q => partOf.getD q n_i == n_i) (List.range p)
      simpa [pref] using this
    have hpp_get : partOf.getD p n_i = partOf[p]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    sep_step -- pp := mem[partOfOut + p]
    sep_step -- if pp == n_i
    · have hnext : ((List.range (p + 1)).filter fun q => partOf.getD q n_i == n_i) = pref ++ [p] := by
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hpp_get]
        simp [pref, hcond_1]
      have hpl_lt : pref.length < padL.length := by wr_omega
      sep_step; sep_step -- mem[padOut + padLen] := p
      sep_step -- padLen := padLen + 1
      sep_step -- p := p + 1
      · rw [hnext, List.length_append, List.length_singleton]; exact hpadLen
      · rw [hnext, List.length_append, List.length_singleton]
        apply List.ext_getElem (by simp; wr_omega)
        intro i hi _
        simp only [List.getElem_take]
        by_cases h1 : i < pref.length
        · rw [List.getElem_append_left h1, List.getElem_set_ne (by wr_omega)]
          have := congrArg (fun l => l[i]?) hinv_2
          rw [List.getElem?_take_of_lt h1, List.getElem?_eq_getElem (by wr_omega),
            List.getElem?_eq_getElem h1, Option.some.injEq] at this
          exact this
        · have hi_eq : i = pref.length := by simp at hi; wr_omega
          subst hi_eq
          rw [List.getElem_append_right le_rfl, List.getElem_set_self (by simp [hpl_lt])]
          simp
    · have hnext : ((List.range (p + 1)).filter fun q => partOf.getD q n_i == n_i) = pref := by
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hpp_get]
        simp [pref, hcond_1]
      sep_step -- skip
      sep_step -- p := p + 1
      · rw [hnext]
      · rw [hnext]; exact hinv_2
  · have hpeq : p = a_i := by wr_omega
    subst p
    wr_set padPorts := (List.range a_i).filter fun q => partOf.getD q n_i == n_i
    have hpp_le : padPorts.length ≤ a_i := by
      have := List.length_filter_le (fun q => partOf.getD q n_i == n_i) (List.range a_i)
      simpa [padPorts] using this
    sep_apply (show Assn.list padOut padL ≤ Assn.list padOut padPorts * Assn.block (padOut + padPorts.length) (a_i - padPorts.length) by
      have hsp : padL = padPorts ++ padL.drop padPorts.length := by
        conv_lhs => rw [← List.take_append_drop padPorts.length padL, hinv_2]
      rw [hsp, Assn.list_append]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hinv_1])))
    sep_step -- return padLen
  · unfold collectPadPortsCost; push_cast; wr_omega

/-! ## Section 3: `emitLocalEdgesProg` -/

wram_def emitLocalEdgesProg (fillP : ℕ) (n_i, numParts, jnLen, jnPtr, partOfOut, partMat, rOut) {
  nn := n_i * n_i
  x := fillP(partMat, nn, 0)
  rM := 0
  ePos := rOut + 2
  j := 0
  while j < jnLen {
    w1 := mem[jnPtr + j + j]
    w2 := mem[jnPtr + j + j + 1]
    p1 := mem[partOfOut + w1]
    p2 := mem[partOfOut + w2]
    if p1 < numParts {
      if p2 < numParts {
        if p1 == p2 {
          skip
        } else {
          ex := mem[partMat + p1 * n_i + p2]
          if ex == 0 {
            mem[partMat + p1 * n_i + p2] := 1
            mem[partMat + p2 * n_i + p1] := 1
            mem[ePos] := p1
            mem[ePos + 1] := p2
            ePos := ePos + 2
            rM := rM + 1
          } else {
            skip
          }
        }
      } else {
        skip
      }
    } else {
      skip
    }
    j := j + 1
  }
  return rM
}

def emitLocalEdgesSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List (ℕ × ℕ)) where
  pre := fun (n_i, numParts, partOf, jnEdges) args =>
    ⨆ (jnPtr : ℕ) (partOfOut : ℕ) (partMat : ℕ) (rOut : ℕ),
    let jnFlat := jnEdges.flatMap fun e => [e.1, e.2]
    ⌜args = [n_i, numParts, jnEdges.length, jnPtr, partOfOut, partMat, rOut] ∧
      numParts ≤ n_i ∧ partOf.length = n_i ∧
      (∀ e ∈ jnEdges, e.1 < n_i ∧ e.2 < n_i) ∧
      jnPtr + jnFlat.length < 2 ^ w ∧ partOfOut + n_i < 2 ^ w ∧
      partMat + n_i * n_i < 2 ^ w ∧ rOut + (2 + 2 * n_i * n_i) < 2 ^ w ∧
      n_i * n_i + 4 < 2 ^ w ∧ 2 * jnEdges.length + 4 < 2 ^ w⌝ *
    Assn.list jnPtr jnFlat *
    Assn.list partOfOut partOf *
    Assn.block partMat (n_i * n_i) *
    Assn.block (rOut + 2) (2 * n_i * n_i)
  post := fun (n_i, numParts, partOf, jnEdges) args rM =>
    ⨆ (jnPtr : ℕ) (partOfOut : ℕ) (partMat : ℕ) (rOut : ℕ) (edges : List (ℕ × ℕ)),
    let jnFlat := jnEdges.flatMap fun e => [e.1, e.2]
    let eFlat := edges.flatMap fun e => [e.1, e.2]
    ⌜args = [n_i, numParts, jnEdges.length, jnPtr, partOfOut, partMat, rOut] ∧
      rM = edges.length ∧ edges.length ≤ n_i * n_i ∧
      (∀ e ∈ edges, e.1 < numParts ∧ e.2 < numParts ∧ e.1 ≠ e.2 ∧
        ∃ je ∈ jnEdges, (partOf.getD je.1 n_i = e.1 ∧ partOf.getD je.2 n_i = e.2) ∨
          (partOf.getD je.1 n_i = e.2 ∧ partOf.getD je.2 n_i = e.1)) ∧
      (∀ i₁ (h₁ : i₁ < edges.length), ∀ i₂ (h₂ : i₂ < edges.length), i₁ ≠ i₂ →
        let e₁ := edges[i₁]'h₁; let e₂ := edges[i₂]'h₂
        ¬ ((e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1))) ∧
      (∀ je ∈ jnEdges,
        let p₁ := partOf.getD je.1 n_i; let p₂ := partOf.getD je.2 n_i
        p₁ < numParts → p₂ < numParts → p₁ ≠ p₂ →
        ∃ e ∈ edges, (e.1 = p₁ ∧ e.2 = p₂) ∨ (e.1 = p₂ ∧ e.2 = p₁))⌝ *
    Assn.list jnPtr jnFlat *
    Assn.list partOfOut partOf *
    Assn.block partMat (n_i * n_i) *
    Assn.list (rOut + 2) eFlat *
    Assn.block (rOut + 2 + eFlat.length) (2 * n_i * n_i - eFlat.length)

def emitLocalEdgesCost (n_i jnLen : ℕ) : ℕ :=
  16 * (n_i * n_i) + 115 * jnLen + 70

/-- Bundled invariant for `emitLocalEdgesProg`. -/
private structure EmitLocalEdgesInv (n_i numParts : ℕ) (partOf : List ℕ) (jnEdges : List (ℕ × ℕ))
    (j : ℕ) (pmL : List ℕ) (edges : List (ℕ × ℕ)) (eBuf : List ℕ) : Prop where
  j_le : j ≤ jnEdges.length
  pm_len : pmL.length = n_i * n_i
  buf_len : eBuf.length = 2 * n_i * n_i
  buf_pref : eBuf.take (edges.flatMap fun e => [e.1, e.2]).length = edges.flatMap fun e => [e.1, e.2]
  pm_iff : ∀ u < numParts, ∀ v < numParts,
    (pmL.getD (u * n_i + v) 0 = 1 ↔ ∃ e ∈ edges, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)) ∧
    (pmL.getD (u * n_i + v) 0 = 0 ∨ pmL.getD (u * n_i + v) 0 = 1)
  edges_sound : ∀ e ∈ edges, e.1 < numParts ∧ e.2 < numParts ∧ e.1 ≠ e.2 ∧
    ∃ je ∈ jnEdges.take j, (partOf.getD je.1 n_i = e.1 ∧ partOf.getD je.2 n_i = e.2) ∨
      (partOf.getD je.1 n_i = e.2 ∧ partOf.getD je.2 n_i = e.1)
  edges_nodup : ∀ i₁ (h₁ : i₁ < edges.length), ∀ i₂ (h₂ : i₂ < edges.length), i₁ ≠ i₂ →
    let e₁ := edges[i₁]'h₁; let e₂ := edges[i₂]'h₂
    ¬ ((e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1))
  edges_comp : ∀ je ∈ jnEdges.take j,
    let p₁ := partOf.getD je.1 n_i; let p₂ := partOf.getD je.2 n_i
    p₁ < numParts → p₂ < numParts → p₁ ≠ p₂ →
    ∃ e ∈ edges, (e.1 = p₁ ∧ e.2 = p₂) ∨ (e.1 = p₂ ∧ e.2 = p₁)

private lemma EmitLocalEdgesInv.edges_le_nn {n_i numParts : ℕ} {partOf : List ℕ} {jnEdges : List (ℕ × ℕ)}
    {j : ℕ} {pmL : List ℕ} {edges : List (ℕ × ℕ)} {eBuf : List ℕ}
    (hnp : numParts ≤ n_i) (hinv : EmitLocalEdgesInv n_i numParts partOf jnEdges j pmL edges eBuf) :
    edges.length ≤ n_i * n_i := by
  have hnd : (edges.map fun e => e.1 * n_i + e.2).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ heq
    simp only [List.getElem_map] at heq
    by_contra hne
    have hi1 : i₁ < edges.length := by simpa using h₁
    have hi2 : i₂ < edges.length := by simpa using h₂
    have he1 := hinv.edges_sound (edges[i₁]'hi1) (List.getElem_mem hi1)
    have he2 := hinv.edges_sound (edges[i₂]'hi2) (List.getElem_mem hi2)
    obtain ⟨h1', h2'⟩ := nat_mul_add_inj' (by wr_omega) (by wr_omega) heq
    exact hinv.edges_nodup i₁ hi1 i₂ hi2 (fun h => hne (Fin.ext h)) (Or.inl ⟨h1', h2'⟩)
  have hsub : (edges.map fun e => e.1 * n_i + e.2).toFinset ⊆ Finset.range (n_i * n_i) := by
    intro x hx; simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx; have := hinv.edges_sound e he; exact Finset.mem_range.mpr (by wr_nlinarith)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at hcard
  exact hcard

private lemma EmitLocalEdgesInv.edges_lt_nn_of_not_mem {n_i numParts : ℕ} {partOf : List ℕ}
    {jnEdges : List (ℕ × ℕ)} {j p1 p2 : ℕ} {pmL : List ℕ} {edges : List (ℕ × ℕ)} {eBuf : List ℕ}
    (hnp : numParts ≤ n_i) (hp1 : p1 < numParts) (hp2 : p2 < numParts)
    (hinv : EmitLocalEdgesInv n_i numParts partOf jnEdges j pmL edges eBuf)
    (hnot : ∀ e ∈ edges, ¬ ((e.1 = p1 ∧ e.2 = p2) ∨ (e.1 = p2 ∧ e.2 = p1))) :
    edges.length < n_i * n_i := by
  have hidx1 : p1 * n_i + p2 < n_i * n_i := by wr_nlinarith
  have hnd : (edges.map fun e => e.1 * n_i + e.2).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ heq
    simp only [List.getElem_map] at heq
    by_contra hne
    have hi1 : i₁ < edges.length := by simpa using h₁
    have hi2 : i₂ < edges.length := by simpa using h₂
    have he1 := hinv.edges_sound (edges[i₁]'hi1) (List.getElem_mem hi1)
    have he2 := hinv.edges_sound (edges[i₂]'hi2) (List.getElem_mem hi2)
    obtain ⟨h1', h2'⟩ := nat_mul_add_inj' (by wr_omega) (by wr_omega) heq
    exact hinv.edges_nodup i₁ hi1 i₂ hi2 (fun h => hne (Fin.ext h)) (Or.inl ⟨h1', h2'⟩)
  have hsub : (edges.map fun e => e.1 * n_i + e.2).toFinset ⊂ Finset.range (n_i * n_i) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx; have := hinv.edges_sound e he; exact Finset.mem_range.mpr (by wr_nlinarith)
    · intro heq
      have hmem : p1 * n_i + p2 ∈ (edges.map fun e => e.1 * n_i + e.2).toFinset := by
        rw [heq]; exact Finset.mem_range.mpr hidx1
      simp only [List.mem_toFinset, List.mem_map] at hmem
      obtain ⟨e, he, hmul⟩ := hmem
      have he' := hinv.edges_sound e he
      obtain ⟨h1', h2'⟩ := nat_mul_add_inj' (by wr_omega) (by wr_omega) hmul
      exact hnot e he (Or.inl ⟨h1', h2'⟩)
  have hcard := Finset.card_lt_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at hcard
  exact hcard

private lemma EmitLocalEdgesInv.skip_step {n_i numParts : ℕ} {partOf : List ℕ} {jnEdges : List (ℕ × ℕ)}
    {j : ℕ} {pmL : List ℕ} {edges : List (ℕ × ℕ)} {eBuf : List ℕ}
    (hj_lt : j < jnEdges.length)
    (hinv : EmitLocalEdgesInv n_i numParts partOf jnEdges j pmL edges eBuf)
    (hcur : let ej := jnEdges[j]'hj_lt
      let p₁ := partOf.getD ej.1 n_i; let p₂ := partOf.getD ej.2 n_i
      p₁ < numParts → p₂ < numParts → p₁ ≠ p₂ →
      ∃ e ∈ edges, (e.1 = p₁ ∧ e.2 = p₂) ∨ (e.1 = p₂ ∧ e.2 = p₁)) :
    EmitLocalEdgesInv n_i numParts partOf jnEdges (j + 1) pmL edges eBuf := by
  have htake : ∀ e, e ∈ jnEdges.take (j + 1) ↔ e ∈ jnEdges.take j ∨ e = jnEdges[j]'hj_lt := fun e => by
    rw [List.take_succ_eq_append_getElem hj_lt, List.mem_append, List.mem_singleton]
  exact
    { j_le := by wr_omega
      pm_len := hinv.pm_len
      buf_len := hinv.buf_len
      buf_pref := hinv.buf_pref
      pm_iff := hinv.pm_iff
      edges_sound := fun e he => by
        obtain ⟨h1, h2, h3, je, hje, hm⟩ := hinv.edges_sound e he
        exact ⟨h1, h2, h3, je, (htake je).mpr (Or.inl hje), hm⟩
      edges_nodup := hinv.edges_nodup
      edges_comp := fun je hje h1 h2 hne => by
        rcases (htake je).mp hje with hold | rfl
        · exact hinv.edges_comp je hold h1 h2 hne
        · exact hcur h1 h2 hne }

private lemma EmitLocalEdgesInv.push_step {n_i numParts : ℕ} {partOf : List ℕ} {jnEdges : List (ℕ × ℕ)}
    {j p1 p2 : ℕ} {pmL : List ℕ} {edges : List (ℕ × ℕ)} {eBuf : List ℕ}
    (hnp : numParts ≤ n_i) (hj_lt : j < jnEdges.length)
    (hp1_eq : p1 = partOf.getD (jnEdges[j]'hj_lt).1 n_i)
    (hp2_eq : p2 = partOf.getD (jnEdges[j]'hj_lt).2 n_i)
    (hp1 : p1 < numParts) (hp2 : p2 < numParts) (hne : p1 ≠ p2)
    (hinv : EmitLocalEdgesInv n_i numParts partOf jnEdges j pmL edges eBuf)
    (hnot : ∀ e ∈ edges, ¬ ((e.1 = p1 ∧ e.2 = p2) ∨ (e.1 = p2 ∧ e.2 = p1))) :
    EmitLocalEdgesInv n_i numParts partOf jnEdges (j + 1)
      ((pmL.set (p1 * n_i + p2) 1).set (p2 * n_i + p1) 1)
      (edges ++ [(p1, p2)])
      ((eBuf.set (2 * edges.length) p1).set (2 * edges.length + 1) p2) := by
  have heFlat_len : (edges.flatMap fun e => [e.1, e.2]).length = 2 * edges.length := pairFlat_length edges
  have hedges_lt : edges.length < n_i * n_i := hinv.edges_lt_nn_of_not_mem hnp hp1 hp2 hnot
  have h2nn : 2 * n_i * n_i = 2 * (n_i * n_i) := by ring
  have hbuf_len : eBuf.length = 2 * (n_i * n_i) := hinv.buf_len.trans h2nn
  have htake : ∀ e, e ∈ jnEdges.take (j + 1) ↔ e ∈ jnEdges.take j ∨ e = jnEdges[j]'hj_lt := fun e => by
    rw [List.take_succ_eq_append_getElem hj_lt, List.mem_append, List.mem_singleton]
  refine
    { j_le := by wr_omega
      pm_len := by simp [hinv.pm_len]
      buf_len := by simp [hinv.buf_len]
      buf_pref := ?_
      pm_iff := ?_
      edges_sound := ?_
      edges_nodup := ?_
      edges_comp := ?_ }
  · rw [List.flatMap_append, List.flatMap_singleton, List.length_append, heFlat_len]
    apply List.ext_getElem (by simp [hbuf_len]; wr_omega)
    intro i hi _
    simp only [List.getElem_take]
    by_cases h1 : i < 2 * edges.length
    · rw [List.getElem_append_left (by wr_omega), List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega)]
      have := congrArg (fun l => l[i]?) hinv.buf_pref
      rw [List.getElem?_take_of_lt (by wr_omega), List.getElem?_eq_getElem (by wr_omega),
        List.getElem?_eq_getElem (by wr_omega), Option.some.injEq] at this
      exact this
    · by_cases h2 : i = 2 * edges.length
      · subst h2
        rw [List.getElem_append_right (by wr_omega), List.getElem_set_ne (by wr_omega),
          List.getElem_set_self (by simp [hbuf_len]; wr_omega)]
        simp [heFlat_len]
      · have h3 : i = 2 * edges.length + 1 := by simp at hi; wr_omega
        subst h3
        rw [List.getElem_append_right (by wr_omega), List.getElem_set_self (by simp [hbuf_len]; wr_omega)]
        simp [heFlat_len, show 2 * edges.length + 1 - 2 * edges.length = 1 by wr_omega]
  · intro u hu v hv
    have hidx_uv : u * n_i + v < n_i * n_i := by wr_nlinarith
    rw [List.getD_eq_getElem _ _ (by simp [hinv.pm_len]; exact hidx_uv)]
    by_cases h2 : u * n_i + v = p2 * n_i + p1
    · obtain ⟨hu_eq, hv_eq⟩ := nat_mul_add_inj' (by wr_omega) (by wr_omega) h2
      subst u v
      rw [List.getElem_set_self (by simp [hinv.pm_len]; exact hidx_uv)]
      exact ⟨⟨fun _ => ⟨(p1, p2), List.mem_append_right _ (List.mem_singleton_self _), Or.inr ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, Or.inr rfl⟩
    · rw [List.getElem_set_ne (by wr_omega)]
      by_cases h1 : u * n_i + v = p1 * n_i + p2
      · obtain ⟨hu_eq, hv_eq⟩ := nat_mul_add_inj' (by wr_omega) (by wr_omega) h1
        subst u v
        rw [List.getElem_set_self (by simp [hinv.pm_len]; exact hidx_uv)]
        exact ⟨⟨fun _ => ⟨(p1, p2), List.mem_append_right _ (List.mem_singleton_self _), Or.inl ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, Or.inr rfl⟩
      · rw [List.getElem_set_ne (by wr_omega)]
        have hold := hinv.pm_iff u hu v hv
        rw [List.getD_eq_getElem pmL 0 (by rw [hinv.pm_len]; exact hidx_uv)] at hold
        refine ⟨?_, hold.2⟩
        rw [hold.1]
        constructor
        · rintro ⟨e, he, hm⟩; exact ⟨e, List.mem_append_left _ he, hm⟩
        · rintro ⟨e, he, hm⟩
          rw [List.mem_append, List.mem_singleton] at he
          rcases he with hold' | rfl
          · exact ⟨e, hold', hm⟩
          · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd rfl h1
            · exact absurd rfl h2
  · intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with hold | rfl
    · obtain ⟨h1, h2, h3, je, hje, hm⟩ := hinv.edges_sound e hold
      exact ⟨h1, h2, h3, je, (htake je).mpr (Or.inl hje), hm⟩
    · exact ⟨hp1, hp2, hne, jnEdges[j]'hj_lt, (htake _).mpr (Or.inr rfl), Or.inl ⟨hp1_eq.symm, hp2_eq.symm⟩⟩
  · intro i₁ h₁ i₂ h₂ hne_i
    simp only [List.length_append, List.length_singleton] at h₁ h₂
    by_cases hi1 : i₁ < edges.length
    · by_cases hi2 : i₂ < edges.length
      · rw [List.getElem_append_left hi1, List.getElem_append_left hi2]; exact hinv.edges_nodup i₁ hi1 i₂ hi2 hne_i
      · have h2eq : i₂ = edges.length := by wr_omega
        subst h2eq; rw [List.getElem_append_left hi1, List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        exact hnot (edges[i₁]'hi1) (List.getElem_mem hi1)
    · have h1eq : i₁ = edges.length := by wr_omega
      subst h1eq
      have hi2 : i₂ < edges.length := by wr_omega
      rw [List.getElem_append_right le_rfl, List.getElem_append_left hi2]
      simp only [Nat.sub_self, List.getElem_singleton]
      intro hm
      exact hnot (edges[i₂]'hi2) (List.getElem_mem hi2)
        (by rcases hm with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inl ⟨a.symm, b.symm⟩; exact Or.inr ⟨b.symm, a.symm⟩)
  · intro je hje; dsimp only; intro h1 h2 hne'
    rcases (htake je).mp hje with hold | rfl
    · obtain ⟨e, he, hm⟩ := hinv.edges_comp je hold h1 h2 hne'
      exact ⟨e, List.mem_append_left _ he, hm⟩
    · exact ⟨(p1, p2), List.mem_append_right _ (List.mem_singleton_self _), Or.inl ⟨hp1_eq, hp2_eq⟩⟩

set_option maxHeartbeats 1200000 in
theorem emitLocalEdges_meets {w : ℕ} {prog : Program} {f fillP : ℕ}
    (hp : prog.procs[f]? = some (emitLocalEdgesProg fillP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w prog f ((emitLocalEdgesSpec w).withCost fun x _ => emitLocalEdgesCost x.1 x.2.2.2.length) := by
  sep_enter ⟨n_i, numParts, partOf, jnEdges⟩ with hnp_le hpo_len hjn_lt hjnW hpoW hpmW hrW hnnW h2jnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hflat_len : (jnEdges.flatMap fun e => [e.1, e.2]).length = 2 * jnEdges.length := pairFlat_length jnEdges
  refine se_unpack_block (pre := [Assn.list jnPtr (jnEdges.flatMap fun e => [e.1, e.2]), Assn.list partOfOut partOf])
    (post := [Assn.block (rOut + 2) (2 * n_i * n_i)]) fun pm0 hpm0 => ?_
  refine se_unpack_block (pre := [Assn.list jnPtr (jnEdges.flatMap fun e => [e.1, e.2]),
    Assn.list partOfOut partOf, Assn.list partMat pm0])
    (post := []) fun eBuf0 heBuf0 => ?_
  sep_step -- nn := n_i * n_i
  sep_step from (pm0, 0) -- fillP(partMat, nn, 0)
  sep_step -- rM := 0
  sep_step -- ePos := rOut + 2
  sep_step -- j := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List ℕ) =>
      let j := st.1; let w1_ := st.2.1; let w2_ := st.2.2.1; let p1_ := st.2.2.2.1
      let p2_ := st.2.2.2.2.1; let ex_ := st.2.2.2.2.2.1
      let pmL := st.2.2.2.2.2.2.1; let edges := st.2.2.2.2.2.2.2.1; let eBuf := st.2.2.2.2.2.2.2.2
      ⟨[n_i, numParts, jnEdges.length, jnPtr, partOfOut, partMat, rOut, n_i * n_i, 0,
        edges.length, rOut + 2 + 2 * edges.length, j, w1_, w2_, p1_, p2_, ex_],
       EmitLocalEdgesInv n_i numParts partOf jnEdges j pmL edges eBuf,
       115 * (jnEdges.length - j) + 25,
       [Assn.list jnPtr (jnEdges.flatMap fun e => [e.1, e.2]), Assn.list partOfOut partOf,
        Assn.list partMat pmL, Assn.list (rOut + 2) eBuf]⟩)
    (fun st => jnEdges.length - st.1)
    from (0, 0, 0, 0, 0, 0, List.replicate pm0.length 0, [], eBuf0)
    with ⟨j, w1_, w2_, p1_, p2_, ex_, pmL, edges, eBuf⟩
  · have hj_lt : j < jnEdges.length := by wr_omega
    have hpm_len := hinv.pm_len
    have hbuf_len := hinv.buf_len
    have hedges_le := hinv.edges_le_nn hnp_le
    wr_set ej := jnEdges[j]'hj_lt
    have hej_lt := hjn_lt ej (List.getElem_mem hj_lt)
    have hp1_f := pairFlat_getElem_1 jnEdges hj_lt
    have hp2_f := pairFlat_getElem_2 jnEdges hj_lt
    sep_step -- w1
    have hw1_eq : w1 = ej.1 := by rw [hw1_1]; convert hp1_f using 2
    subst hw1_eq
    sep_step -- w2
    have hw2_eq : w2 = ej.2 := by rw [hw2]; convert hp2_f using 2
    subst hw2_eq
    sep_step -- p1
    have hp1_get : p1 = partOf.getD (jnEdges[j]'hj_lt).1 n_i := by
      rw [hp1, List.getD_eq_getElem _ _ (by wr_omega)]
    sep_step -- p2
    have hp2_get : p2 = partOf.getD (jnEdges[j]'hj_lt).2 n_i := by
      rw [hp2, List.getD_eq_getElem _ _ (by wr_omega)]
    sep_step -- if p1 < numParts
    · sep_step -- if p2 < numParts
      · sep_step -- if p1 == p2
        · sep_step -- skip
          sep_step -- j := j + 1
          exact hinv.skip_step hj_lt (fun _ _ hne => absurd (by wr_omega) hne)
        · have hne_p : p1 ≠ p2 := by wr_omega
          have hidx1 : p1 * n_i + p2 < n_i * n_i := by wr_nlinarith
          have hidx2 : p2 * n_i + p1 < n_i * n_i := by wr_nlinarith
          have hidx1_pm : p1 * n_i + p2 < pmL.length := by wr_omega
          have hidx2_pm : p2 * n_i + p1 < pmL.length := by wr_omega
          sep_step; sep_step -- ex := mem[partMat + p1 * n_i + p2]
          sep_step -- if ex == 0
          · have hnot_mem : ∀ e ∈ edges, ¬ ((e.1 = p1 ∧ e.2 = p2) ∨ (e.1 = p2 ∧ e.2 = p1)) := by
              intro e he hmatch
              have := (hinv.pm_iff p1 (by wr_omega) p2 (by wr_omega)).1.mpr ⟨e, he, hmatch⟩
              rw [List.getD_eq_getElem pmL 0 hidx1_pm] at this; wr_omega
            have hedges_lt_nn : edges.length < n_i * n_i :=
              hinv.edges_lt_nn_of_not_mem hnp_le (by wr_omega) (by wr_omega) hnot_mem
            have h2nn : 2 * n_i * n_i = 2 * (n_i * n_i) := by ring
            have h2e_lt : 2 * edges.length < eBuf.length := by wr_omega
            have h2e1_lt : 2 * edges.length + 1 < eBuf.length := by wr_omega
            sep_step; sep_step -- mem[partMat + p1 * n_i + p2] := 1
            sep_step; sep_step -- mem[partMat + p2 * n_i + p1] := 1
            sep_step; sep_step -- mem[ePos] := p1
            sep_step; sep_step -- mem[ePos + 1] := p2
            sep_step; sep_step -- ePos := ePos + 2
            sep_step -- rM := rM + 1
            sep_step -- j := j + 1
            refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _
              (j + 1, ej.1, ej.2, p1, p2, ex,
                (pmL.set (p1 * n_i + p2) 1).set (p2 * n_i + p1) 1,
                edges ++ [(p1, p2)],
                (eBuf.set (2 * edges.length) p1).set (2 * edges.length + 1) p2)) le_rfl)
            dsimp only
            have hinv_next := hinv.push_step hnp_le hj_lt hp1_get hp2_get (by wr_omega) (by wr_omega) hne_p hnot_mem
            have hreg_eq : [n_i, numParts, jnEdges.length, jnPtr, partOfOut, partMat, rOut, n_i * n_i, 0,
                rM, ePos, j + 1, ej.1, ej.2, p1, p2, ex] =
                [n_i, numParts, jnEdges.length, jnPtr, partOfOut, partMat, rOut, n_i * n_i, 0,
                (edges ++ [(p1, p2)]).length, rOut + 2 + 2 * (edges ++ [(p1, p2)]).length,
                j + 1, ej.1, ej.2, p1, p2, ex] := by
              simp only [List.length_append, List.length_singleton, hrM, hePos, List.cons.injEq, and_true, true_and]
              wr_omega
            have hmeas : jnEdges.length - (j + 1) < jnEdges.length - j := by wr_omega
            have hcred : 0 ≤ (115 * ((jnEdges.length : ℤ) - ↑j) + 25 - 110) -
                (115 * ((jnEdges.length : ℤ) - ↑(j + 1)) + 25) := by
              push_cast; wr_omega
            rw [Assn.credits_sub _ (115 * ((jnEdges.length : ℤ) - ↑(j + 1)) + 25), mul_right_comm]
            exact Assn.mul_le_mul_of_le
              (Assn.le_pure_mul hmeas (by rw [mul_assoc]; exact Assn.le_pure_mul ⟨congrArg argRegs hreg_eq, hinv_next⟩ le_rfl))
              (Assn.credits_le_gc hcred)
          · sep_step -- skip
            sep_step -- j := j + 1
            refine hinv.skip_step hj_lt (fun _ _ _ => ?_)
            have h1' : pmL.getD (p1 * n_i + p2) 0 = 1 := by
              rw [List.getD_eq_getElem pmL 0 hidx1_pm]
              rcases (hinv.pm_iff p1 (by wr_omega) p2 (by wr_omega)).2 with h0 | h1
              · rw [List.getD_eq_getElem pmL 0 hidx1_pm] at h0; wr_omega
              · rwa [List.getD_eq_getElem pmL 0 hidx1_pm] at h1
            obtain ⟨e, he, hm⟩ := (hinv.pm_iff p1 (by wr_omega) p2 (by wr_omega)).1.mp h1'
            exact ⟨e, he, by rwa [← hp1_get, ← hp2_get]⟩
      · sep_step -- skip
        sep_step -- j := j + 1
        exact hinv.skip_step hj_lt (fun _ h2 _ => absurd h2 (by wr_omega))
    · sep_step -- skip
      sep_step -- j := j + 1
      exact hinv.skip_step hj_lt (fun h1 _ _ => absurd h1 (by wr_omega))
  · have hjeq : j = jnEdges.length := by have := hinv.j_le; wr_omega
    subst j
    have heFlat_len : (edges.flatMap fun e => [e.1, e.2]).length = 2 * edges.length := pairFlat_length edges
    have hedges_le_nn : edges.length ≤ n_i * n_i := hinv.edges_le_nn hnp_le
    sep_apply (Assn.list_le_block hinv.pm_len)
    sep_apply (show Assn.list (rOut + 2) eBuf ≤ Assn.list (rOut + 2) (edges.flatMap fun e => [e.1, e.2]) *
        Assn.block (rOut + 2 + (edges.flatMap fun e => [e.1, e.2]).length) (2 * n_i * n_i - (edges.flatMap fun e => [e.1, e.2]).length) by
      have hsp : eBuf = (edges.flatMap fun e => [e.1, e.2]) ++ eBuf.drop (edges.flatMap fun e => [e.1, e.2]).length := by
        conv_lhs => rw [← List.take_append_drop (edges.flatMap fun e => [e.1, e.2]).length eBuf, hinv.buf_pref]
      rw [hsp, Assn.list_append]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hinv.buf_len])))
    sep_step -- return rM
    · simpa [List.take_length] using hinv.edges_sound
    · exact hinv.edges_nodup
    · simpa [List.take_length] using hinv.edges_comp
  · unfold emitLocalEdgesCost; rw [hpm0]; push_cast; wr_omega
  · refine ⟨Nat.zero_le _, by simp [hpm0], heBuf0, by simp, ?_, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
    intro u hu v hv
    have hidx : u * n_i + v < n_i * n_i := by wr_nlinarith
    rw [List.getD_eq_getElem _ _ (by simp [hpm0]; exact hidx), List.getElem_replicate]
    exact ⟨⟨by wr_omega, fun ⟨_, h, _⟩ => by simp at h⟩, Or.inl rfl⟩

end MinorDecomp
