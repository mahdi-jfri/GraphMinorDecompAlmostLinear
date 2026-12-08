module

public import MinorDecomp.Mso.WramAutomataDP
import MinorDecomp.Wram.FastArithHook

/-!
# Top-down witness recovery for Word-RAM tree-automaton evaluation (`recoverNode`, `recoverTopDown`)
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Mso

/-! ## 5. Top-down witness recovery (`recoverNode` and `recoverTopDown`) -/

/-- Find a valid triple `(v, ql, qr)` witnessing transition to `tgt` at node `u`, writing `val[u] := v`
and (for present children) `target[l] := ql`, `target[r] := qr`. -/
wram_def recoverNode (total, Q, a, l, r, u, nT, tgt, deltaTbl, dpS, target, val) {
  baseD := a * total
  baseL := l * Q
  baseR := r * Q
  found := 0
  for idx in 0 .. total {
    if found == 0 {
      qr := idx % Q
      t := idx / Q
      ql := t % Q
      dl := mem[dpS + (baseL + ql)]
      if 0 < dl {
        dr := mem[dpS + (baseR + qr)]
        if 0 < dr {
          q := mem[deltaTbl + (baseD + idx)]
          if q == tgt {
            v := t / Q
            mem[val + u] := v
            if l < nT {
              mem[target + l] := ql
            }
            if r < nT {
              mem[target + r] := qr
            }
            found := 1
          }
        }
      }
    }
  }
  return 0
}

structure RecoverNodeInput where
  a : ℕ
  l : ℕ
  r : ℕ
  u : ℕ
  nT : ℕ
  tgt : ℕ
  deltaTbl : List ℕ
  dpS : List ℕ
  target : List ℕ
  val : List ℕ

def recoverNodeSpec (w total Q : ℕ) : Spec RecoverNodeInput where
  pre := fun x args =>
    ⨆ dtAddr : ℕ, ⨆ dpAddr : ℕ, ⨆ tgtAddr : ℕ, ⨆ valAddr : ℕ,
      ⌜args = [total, Q, x.a, x.l, x.r, x.u, x.nT, x.tgt, dtAddr, dpAddr, tgtAddr, valAddr] ∧
        0 < Q ∧
        total < 2 ^ w ∧
        Q < 2 ^ w ∧
        x.u < x.nT ∧
        x.l ≤ x.nT ∧
        x.r ≤ x.nT ∧
        (x.l < x.nT → x.r < x.nT → x.l ≠ x.r) ∧
        x.target.length = x.nT ∧
        x.val.length = x.nT ∧
        x.a * total + total ≤ x.deltaTbl.length ∧
        x.l * Q + Q ≤ x.dpS.length ∧
        x.r * Q + Q ≤ x.dpS.length ∧
        (∃ idx < total, 0 < x.dpS.getD (x.l * Q + (idx / Q) % Q) 0 ∧
          0 < x.dpS.getD (x.r * Q + idx % Q) 0 ∧
          x.deltaTbl.getD (x.a * total + idx) 0 = x.tgt)⌝ *
      Assn.list dtAddr x.deltaTbl *
      Assn.list dpAddr x.dpS *
      Assn.list tgtAddr x.target *
      Assn.list valAddr x.val
  post := fun x args v =>
    ⨆ dtAddr : ℕ, ⨆ dpAddr : ℕ, ⨆ tgtAddr : ℕ, ⨆ valAddr : ℕ,
    ⨆ idx : ℕ,
      let qr := idx % Q
      let ql := (idx / Q) % Q
      let vMask := (idx / Q) / Q
      let target1 := if x.l < x.nT then x.target.set x.l ql else x.target
      let target2 := if x.r < x.nT then target1.set x.r qr else target1
      ⌜args = [total, Q, x.a, x.l, x.r, x.u, x.nT, x.tgt, dtAddr, dpAddr, tgtAddr, valAddr] ∧
        v = 0 ∧ idx < total ∧
        0 < x.dpS.getD (x.l * Q + ql) 0 ∧
        0 < x.dpS.getD (x.r * Q + qr) 0 ∧
        x.deltaTbl.getD (x.a * total + idx) 0 = x.tgt⌝ *
      Assn.list dtAddr x.deltaTbl *
      Assn.list dpAddr x.dpS *
      Assn.list tgtAddr target2 *
      Assn.list valAddr (x.val.set x.u vMask)

private def RecNodeInv (total Q : ℕ) (x : RecoverNodeInput) (idx found : ℕ)
    (curTgt curVal : List ℕ) : Prop :=
  found ≤ 1 ∧
  (found = 0 → curTgt = x.target ∧ curVal = x.val ∧
    ∀ j < idx, ¬ (0 < x.dpS.getD (x.l * Q + (j / Q) % Q) 0 ∧
      0 < x.dpS.getD (x.r * Q + j % Q) 0 ∧
      x.deltaTbl.getD (x.a * total + j) 0 = x.tgt)) ∧
  (found = 1 → ∃ witIdx < idx,
    0 < x.dpS.getD (x.l * Q + (witIdx / Q) % Q) 0 ∧
    0 < x.dpS.getD (x.r * Q + witIdx % Q) 0 ∧
    x.deltaTbl.getD (x.a * total + witIdx) 0 = x.tgt ∧
    curTgt = (if x.r < x.nT then
      (if x.l < x.nT then x.target.set x.l ((witIdx / Q) % Q) else x.target).set x.r (witIdx % Q)
      else (if x.l < x.nT then x.target.set x.l ((witIdx / Q) % Q) else x.target)) ∧
    curVal = x.val.set x.u ((witIdx / Q) / Q))

set_option maxHeartbeats 800000 in
theorem recoverNode_meets {w total Q : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w) (hp : p.procs[f]? = some recoverNode) :
    Meets w p f ((recoverNodeSpec w total Q).withCost fun _ _ => 130 * total + 60) := by
  sep_enter x with hQ htot_w hQ_w hu_lt hl_le hr_le hlr_ne htgt_len hval_len hdt_le hl_le_dp hr_le_dp hex_wit
  sep_words
  have hdt_w : dtAddr + x.deltaTbl.length ≤ 2 ^ w := by
    by_cases hne : x.deltaTbl = []
    · simp [hne] at *; try wr_omega
    · exact (by assumption : x.deltaTbl ≠ [] → _) hne
  have hdp_w : dpAddr + x.dpS.length ≤ 2 ^ w := by
    by_cases hne : x.dpS = []
    · simp [hne] at *; try wr_omega
    · exact (by assumption : x.dpS ≠ [] → _) hne
  have htgt_w : tgtAddr + x.target.length ≤ 2 ^ w := by
    by_cases hne : x.target = []
    · simp [hne] at *; try wr_omega
    · exact (by assumption : x.target ≠ [] → _) hne
  have hval_w : valAddr + x.val.length ≤ 2 ^ w := by
    by_cases hne : x.val = []
    · simp [hne] at *; try wr_omega
    · exact (by assumption : x.val ≠ [] → _) hne
  sep_step -- baseD
  subst baseD
  sep_step -- baseL
  subst baseL
  sep_step -- baseR
  subst baseR
  sep_step -- found := 0
  have hrec0 : RecNodeInv total Q x 0 0 x.target x.val :=
    ⟨by wr_omega, fun _ => ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun h => absurd h (by wr_omega)⟩
  sep_for (fun idx (st : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[total, Q, x.a, x.l, x.r, x.u, x.nT, x.tgt, dtAddr, dpAddr, tgtAddr, valAddr,
      x.a * total, x.l * Q, x.r * Q, st.1, idx,
      st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
      idx ≤ total ∧ RecNodeInv total Q x idx st.1 st.2.1 st.2.2.1,
      110 * (total - idx) + 15,
      [Assn.list dtAddr x.deltaTbl, Assn.list dpAddr x.dpS,
       Assn.list tgtAddr st.2.1, Assn.list valAddr st.2.2.1]⟩)
    with ⟨found, curTgt, curVal, qr0, t0, ql0, dl0, dr0, q0, v0⟩
  · obtain ⟨hfound_le, hf0, hf1⟩ := hinv_1
    have hqr_lt : idx % Q < Q := Nat.mod_lt _ hQ
    have hql_lt : (idx / Q) % Q < Q := Nat.mod_lt _ hQ
    have ht_lt : idx / Q < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) (by wr_omega)
    have hv_lt : (idx / Q) / Q < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) ht_lt
    have hdl_eq : x.dpS[x.l * Q + (idx / Q) % Q]'(by wr_omega) =
        x.dpS.getD (x.l * Q + (idx / Q) % Q) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hdr_eq : x.dpS[x.r * Q + idx % Q]'(by wr_omega) =
        x.dpS.getD (x.r * Q + idx % Q) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hq_eq : x.deltaTbl[x.a * total + idx]'(by wr_omega) =
        x.deltaTbl.getD (x.a * total + idx) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- if found == 0
    · obtain ⟨hct_eq, hcv_eq, hnone⟩ := hf0 (by wr_omega)
      subst hct_eq hcv_eq
      sep_step -- qr
      sep_step -- t
      sep_step -- ql
      subst ql
      sep_step -- dl
      rw [hdl_eq] at *; try subst dl
      sep_step -- if 0 < dl
      · sep_step -- dr
        rw [hdr_eq] at *; try subst dr
        sep_step -- if 0 < dr
        · sep_step -- q
          rw [hq_eq] at *; try subst q
          sep_step -- if q == tgt
          · sep_step -- v := t / Q
            subst v
            sep_step -- mem[val + u] := v
            sep_step -- if l < nT
            · sep_step -- mem[target + l] := ql
              sep_step -- if r < nT
              · sep_step -- mem[target + r] := qr
                sep_step -- found := 1
                sep_run
                refine ⟨by wr_omega, fun h => by wr_omega, fun _ =>
                  ⟨idx, by wr_omega, by wr_omega, by wr_omega, by wr_omega, ?_, rfl⟩⟩
                simp [show x.l < x.nT by wr_omega, show x.r < x.nT by wr_omega]
              · sep_step -- Stmt.nop
                sep_step -- found := 1
                sep_run
                refine ⟨by wr_omega, fun h => by wr_omega, fun _ =>
                  ⟨idx, by wr_omega, by wr_omega, by wr_omega, by wr_omega, ?_, rfl⟩⟩
                simp [show x.l < x.nT by wr_omega, show ¬ x.r < x.nT by wr_omega]
            · sep_step -- Stmt.nop
              sep_step -- if r < nT
              · sep_step -- mem[target + r] := qr
                sep_step -- found := 1
                sep_run
                refine ⟨by wr_omega, fun h => by wr_omega, fun _ =>
                  ⟨idx, by wr_omega, by wr_omega, by wr_omega, by wr_omega, ?_, rfl⟩⟩
                simp [show ¬ x.l < x.nT by wr_omega, show x.r < x.nT by wr_omega]
              · sep_step -- Stmt.nop
                sep_step -- found := 1
                sep_run
                refine ⟨by wr_omega, fun h => by wr_omega, fun _ =>
                  ⟨idx, by wr_omega, by wr_omega, by wr_omega, by wr_omega, ?_, rfl⟩⟩
                simp [show ¬ x.l < x.nT by wr_omega, show ¬ x.r < x.nT by wr_omega]
          · sep_run
            refine ⟨by wr_omega, fun _ => ⟨rfl, rfl, fun j hj => ?_⟩, fun h => by wr_omega⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact hnone j hlt
            · wr_omega
        · sep_run
          refine ⟨by wr_omega, fun _ => ⟨rfl, rfl, fun j hj => ?_⟩, fun h => by wr_omega⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hnone j hlt
          · wr_omega
      · sep_run
        refine ⟨by wr_omega, fun _ => ⟨rfl, rfl, fun j hj => ?_⟩, fun h => by wr_omega⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hnone j hlt
        · wr_omega
    · obtain ⟨witIdx, hw_lt, hw_l, hw_r, hw_tr, hct_eq, hcv_eq⟩ := hf1 (by wr_omega)
      sep_run
      exact ⟨by wr_omega, fun h => by wr_omega, fun _ =>
        ⟨witIdx, by wr_omega, hw_l, hw_r, hw_tr, hct_eq, hcv_eq⟩⟩
  · obtain ⟨hfound_le, hf0, hf1⟩ := hinv_1
    have hfound1 : found = 1 := by
      by_cases h0 : found = 0
      · exfalso
        obtain ⟨j, hj, h1, h2, h3⟩ := hex_wit
        exact (hf0 h0).2.2 j hj ⟨h1, h2, h3⟩
      · wr_omega
    obtain ⟨witIdx, hw_lt, hw_l, hw_r, hw_tr, hct_eq, hcv_eq⟩ := hf1 hfound1
    rw [hct_eq, hcv_eq]
    sep_run

/-- Walk `tOrder` forward from the root to recover a bitmask assignment `val[0 .. nT)` achieving
the accepting root state `qAcc`. -/
wram_def recoverTopDown (recNodeP : ℕ) (total, Q, nT, qAcc, tLabel, tLeft, tRight, tOrder, deltaTbl, dpS, target, val) {
  mem[target + 0] := qAcc
  for step in 0 .. nT {
    u := mem[tOrder + step]
    a := mem[tLabel + u]
    l := mem[tLeft + u]
    r := mem[tRight + u]
    tgt := mem[target + u]
    tmp := recNodeP(total, Q, a, l, r, u, nT, tgt, deltaTbl, dpS, target, val)
    tmp := 0
  }
  return 0
}

structure RecoverTopDownInput {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool))) where
  nT : ℕ
  qAcc : ℕ
  tLabel : List ℕ
  tLeft : List ℕ
  tRight : List ℕ
  tOrder : List ℕ
  dpS : List ℕ
  T : BTree (Fin σ)
  AT : IsArrayTreeOf σ nT tLabel tLeft tRight T

def recoverTopDownSpec {σ nv : ℕ} (w : ℕ) (A : DTA (Fin σ × (Fin nv → Bool))) :
    Spec (RecoverTopDownInput A) where
  pre := fun x args =>
    ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ rAddr : ℕ, ⨆ ordAddr : ℕ, ⨆ dtAddr : ℕ,
    ⨆ dpAddr : ℕ, ⨆ tgtAddr : ℕ, ⨆ valAddr : ℕ,
      ⌜args = [2 ^ nv * A.numStates * A.numStates, A.numStates,
               x.nT, x.qAcc, tlAddr, lAddr, rAddr, ordAddr, dtAddr, dpAddr, tgtAddr, valAddr] ∧
        IsTopOrder x.nT x.tLeft x.tRight x.tOrder ∧
        DpTableValid A x.AT x.dpS ∧
        x.qAcc < A.numStates ∧
        0 < x.dpS.getD x.qAcc 0 ∧
        σ * (2 ^ nv * A.numStates * A.numStates) < 2 ^ w ∧
        (x.nT + 1) * A.numStates < 2 ^ w⌝ *
      Assn.list tlAddr x.tLabel *
      Assn.list lAddr x.tLeft *
      Assn.list rAddr x.tRight *
      Assn.list ordAddr x.tOrder *
      Assn.list dtAddr (deltaTableList A) *
      Assn.list dpAddr x.dpS *
      Assn.free tgtAddr x.nT *
      Assn.free valAddr x.nT
  post := fun x args v =>
    ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ rAddr : ℕ, ⨆ ordAddr : ℕ, ⨆ dtAddr : ℕ,
    ⨆ dpAddr : ℕ, ⨆ tgtAddr : ℕ, ⨆ valAddr : ℕ,
    ⨆ target : List ℕ, ⨆ val : List ℕ,
      ⌜args = [2 ^ nv * A.numStates * A.numStates, A.numStates,
               x.nT, x.qAcc, tlAddr, lAddr, rAddr, ordAddr, dtAddr, dpAddr, tgtAddr, valAddr] ∧
        v = 0 ∧
        target.length = x.nT ∧ val.length = x.nT ∧
        (∀ u < x.nT, val.getD u 0 < 2 ^ nv) ∧
        (∃ hq : x.qAcc < A.numStates,
          A.run (x.T.tag (fun i p =>
            if hp : x.T.ValidPos p then
              (val.getD ((x.AT.pos_surj p hp).choose.1) 0).testBit i.1
            else false)) = ⟨x.qAcc, hq⟩)⌝ *
      Assn.list tlAddr x.tLabel *
      Assn.list lAddr x.tLeft *
      Assn.list rAddr x.tRight *
      Assn.list ordAddr x.tOrder *
      Assn.list dtAddr (deltaTableList A) *
      Assn.list dpAddr x.dpS *
      Assn.list tgtAddr target *
      Assn.list valAddr val

private theorem no_child_eq_zero {σ nT : ℕ} {tLabel tLeft tRight : List ℕ} {T : BTree (Fin σ)}
    (AT : IsArrayTreeOf σ nT tLabel tLeft tRight T) (u : Fin nT) :
    tLeft[u.1]'(AT.len_left ▸ u.2) ≠ 0 ∧ tRight[u.1]'(AT.len_right ▸ u.2) ≠ 0 := by
  constructor
  · intro h0
    have hl : tLeft[u.1]'(AT.len_left ▸ u.2) < nT := by rw [h0]; exact AT.pos_N
    have hp := AT.left_pos u hl
    have heq : (⟨tLeft[u.1]'(AT.len_left ▸ u.2), hl⟩ : Fin nT) = ⟨0, AT.pos_N⟩ := Fin.ext h0
    rw [heq, AT.pos_root] at hp
    have := congrArg List.length hp; simp at this
  · intro h0
    have hr : tRight[u.1]'(AT.len_right ▸ u.2) < nT := by rw [h0]; exact AT.pos_N
    have hp := AT.right_pos u hr
    have heq : (⟨tRight[u.1]'(AT.len_right ▸ u.2), hr⟩ : Fin nT) = ⟨0, AT.pos_N⟩ := Fin.ext h0
    rw [heq, AT.pos_root] at hp
    have := congrArg List.length hp; simp at this

private theorem exists_parent_of_ne_zero {σ nT : ℕ} {tLabel tLeft tRight : List ℕ} {T : BTree (Fin σ)}
    (AT : IsArrayTreeOf σ nT tLabel tLeft tRight T) {u : Fin nT} (hu0 : u.1 ≠ 0) :
    ∃ p : Fin nT, tLeft.getD p.1 nT = u.1 ∨ tRight.getD p.1 nT = u.1 := by
  have hne_nil : AT.pos u ≠ [] := fun hnil => by
    have := AT.pos_inj (hnil.trans AT.pos_root.symm)
    exact hu0 (congrArg Fin.val this)
  let q' := (AT.pos u).dropLast
  let b := (AT.pos u).getLast hne_nil
  have hqb : AT.pos u = q' ++ [b] := (List.dropLast_append_getLast hne_nil).symm
  have hvalid_q' : T.ValidPos q' := by
    have hvalid := AT.pos_valid u
    rw [hqb] at hvalid
    have hdrop : ∀ (t : BTree (Fin σ)) (p : Pos), t.ValidPos (p ++ [b]) → t.ValidPos p := by
      intro t; induction t with
      | empty => intro p h; exact absurd h (BTree.validPos_empty _)
      | node a l r ihl ihr =>
        intro p h
        cases p with
        | nil => exact BTree.validPos_node_nil a l r
        | cons c p =>
          cases c
          · exact (BTree.validPos_node_false ..).mpr (ihl p ((BTree.validPos_node_false ..).mp h))
          · exact (BTree.validPos_node_true ..).mpr (ihr p ((BTree.validPos_node_true ..).mp h))
    exact hdrop T q' hvalid
  obtain ⟨p, hp⟩ := AT.pos_surj q' hvalid_q'
  refine ⟨p, ?_⟩
  cases hb : b
  · rw [hb] at hqb
    left
    have hlt := (AT.left_iff p).mpr (by rw [hp, ← hqb]; exact AT.pos_valid u)
    have hlp := AT.left_pos p hlt
    have heq : (⟨tLeft[p.1]'(AT.len_left ▸ p.2), hlt⟩ : Fin nT) = u :=
      AT.pos_inj (hlp.trans (by rw [hp, ← hqb]))
    rw [List.getD_eq_getElem _ _ (AT.len_left ▸ p.2)]
    exact congrArg Fin.val heq
  · rw [hb] at hqb
    right
    have hlt := (AT.right_iff p).mpr (by rw [hp, ← hqb]; exact AT.pos_valid u)
    have hrp := AT.right_pos p hlt
    have heq : (⟨tRight[p.1]'(AT.len_right ▸ p.2), hlt⟩ : Fin nT) = u :=
      AT.pos_inj (hrp.trans (by rw [hp, ← hqb]))
    rw [List.getD_eq_getElem _ _ (AT.len_right ▸ p.2)]
    exact congrArg Fin.val heq

private def RecoverDone {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool)))
    (x : RecoverTopDownInput A) (htop : IsTopOrder x.nT x.tLeft x.tRight x.tOrder)
    (step : ℕ) (curTgt curVal : List ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < x.nT), j < step →
    let u := x.tOrder[j]'(htop.1 ▸ hj)
    ∃ (hu : u < x.nT) (ha : x.tLabel[u]'(x.AT.len_label ▸ hu) < σ)
      (ht : curTgt.getD u 0 < A.numStates) (hv : curVal.getD u 0 < 2 ^ nv),
      (∀ hl : x.tLeft[u]'(x.AT.len_left ▸ hu) < x.nT,
        curTgt.getD (x.tLeft[u]'(x.AT.len_left ▸ hu)) 0 < A.numStates ∧
        0 < x.dpS.getD ((x.tLeft[u]'(x.AT.len_left ▸ hu)) * A.numStates +
          curTgt.getD (x.tLeft[u]'(x.AT.len_left ▸ hu)) 0) 0) ∧
      (∀ hr : x.tRight[u]'(x.AT.len_right ▸ hu) < x.nT,
        curTgt.getD (x.tRight[u]'(x.AT.len_right ▸ hu)) 0 < A.numStates ∧
        0 < x.dpS.getD ((x.tRight[u]'(x.AT.len_right ▸ hu)) * A.numStates +
          curTgt.getD (x.tRight[u]'(x.AT.len_right ▸ hu)) 0) 0) ∧
      (∀ (hql : (if x.tLeft[u]'(x.AT.len_left ▸ hu) < x.nT then
            curTgt.getD (x.tLeft[u]'(x.AT.len_left ▸ hu)) 0 else A.init.1) < A.numStates)
         (hqr : (if x.tRight[u]'(x.AT.len_right ▸ hu) < x.nT then
            curTgt.getD (x.tRight[u]'(x.AT.len_right ▸ hu)) 0 else A.init.1) < A.numStates),
        A.delta (⟨x.tLabel[u]'(x.AT.len_label ▸ hu), ha⟩, decodeBits nv ⟨curVal.getD u 0, hv⟩)
          ⟨_, hql⟩ ⟨_, hqr⟩ = ⟨curTgt.getD u 0, ht⟩)

private theorem recoverTopDown_step {σ nv : ℕ} {A : DTA (Fin σ × (Fin nv → Bool))}
    {x : RecoverTopDownInput A}
    (htop : IsTopOrder x.nT x.tLeft x.tRight x.tOrder)
    (hdp_val : DpTableValid A x.AT x.dpS)
    {step idx : ℕ} (hhi : step < x.nT)
    {curTgt curVal : List ℕ}
    (hct_len : curTgt.length = x.nT) (hcv_len : curVal.length = x.nT)
    (hct0 : curTgt.getD 0 0 = x.qAcc)
    (hdone : RecoverDone A x htop step curTgt curVal)
    (hu_lt : x.tOrder[step]'(htop.1 ▸ hhi) < x.nT)
    (ha_lt : x.tLabel[x.tOrder[step]'(htop.1 ▸ hhi)]'(by rw [x.AT.len_label]; exact hu_lt) < σ)
    (htgt_u_ok : curTgt.getD (x.tOrder[step]'(htop.1 ▸ hhi)) 0 < A.numStates ∧
      0 < x.dpS.getD ((x.tOrder[step]'(htop.1 ▸ hhi)) * A.numStates +
        curTgt.getD (x.tOrder[step]'(htop.1 ▸ hhi)) 0) 0)
    (hidx_lt : idx < 2 ^ nv * A.numStates * A.numStates)
    (hidx_l : 0 < x.dpS.getD ((x.tLeft[x.tOrder[step]'(htop.1 ▸ hhi)]'(by rw [x.AT.len_left]; exact hu_lt)) * A.numStates +
      (idx / A.numStates) % A.numStates) 0)
    (hidx_r : 0 < x.dpS.getD ((x.tRight[x.tOrder[step]'(htop.1 ▸ hhi)]'(by rw [x.AT.len_right]; exact hu_lt)) * A.numStates +
      idx % A.numStates) 0)
    (hidx_tr : (deltaTableList A).getD
      ((x.tLabel[x.tOrder[step]'(htop.1 ▸ hhi)]'(by rw [x.AT.len_label]; exact hu_lt)) *
        (2 ^ nv * A.numStates * A.numStates) + idx) 0 =
      curTgt.getD (x.tOrder[step]'(htop.1 ▸ hhi)) 0) :
    let u := x.tOrder[step]'(htop.1 ▸ hhi)
    let l := x.tLeft[u]'(x.AT.len_left ▸ hu_lt)
    let r := x.tRight[u]'(x.AT.len_right ▸ hu_lt)
    let tgt1 := if l < x.nT then curTgt.set l ((idx / A.numStates) % A.numStates) else curTgt
    let tgt2 := if r < x.nT then tgt1.set r (idx % A.numStates) else tgt1
    let val1 := curVal.set u ((idx / A.numStates) / A.numStates)
    tgt2.length = x.nT ∧ val1.length = x.nT ∧ tgt2.getD 0 0 = x.qAcc ∧
      RecoverDone A x htop (step + 1) tgt2 val1 := by
  dsimp only
  have hQ_pos : 0 < A.numStates := Fin.pos A.init
  have hord_len : x.tOrder.length = x.nT := htop.1
  have htl_len : x.tLabel.length = x.nT := x.AT.len_label
  have hl_len : x.tLeft.length = x.nT := x.AT.len_left
  have hr_len : x.tRight.length = x.nT := x.AT.len_right
  let u := x.tOrder[step]'(htop.1 ▸ hhi)
  let a := x.tLabel[u]'(x.AT.len_label ▸ hu_lt)
  let l := x.tLeft[u]'(x.AT.len_left ▸ hu_lt)
  let r := x.tRight[u]'(x.AT.len_right ▸ hu_lt)
  let tgt_u := curTgt.getD u 0
  let qr := idx % A.numStates
  let ql := (idx / A.numStates) % A.numStates
  let vMask := (idx / A.numStates) / A.numStates
  let tgt1 := if l < x.nT then curTgt.set l ql else curTgt
  let tgt2 := if r < x.nT then tgt1.set r qr else tgt1
  let val1 := curVal.set u vMask
  have hl_le : l ≤ x.nT := x.AT.left_le ⟨u, hu_lt⟩
  have hr_le : r ≤ x.nT := x.AT.right_le ⟨u, hu_lt⟩
  have hlr_ne : l < x.nT → r < x.nT → l ≠ r := fun hl hr heq => by
    have hp1 := x.AT.left_pos ⟨u, hu_lt⟩ hl
    have hp2 := x.AT.right_pos ⟨u, hu_lt⟩ hr
    have hf : (⟨l, hl⟩ : Fin x.nT) = ⟨r, hr⟩ := Fin.ext heq
    rw [hf] at hp1
    have := hp1.symm.trans hp2; simp at this
  have hqr_lt : qr < A.numStates := Nat.mod_lt _ hQ_pos
  have hql_lt : ql < A.numStates := Nat.mod_lt _ hQ_pos
  have hv_lt : vMask < 2 ^ nv := by
    change (idx / A.numStates) / A.numStates < 2 ^ nv
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.mul_assoc])
  have htgt1_len : tgt1.length = x.nT := by dsimp only [tgt1]; split_ifs <;> simp [hct_len]
  have htgt2_len : tgt2.length = x.nT := by dsimp only [tgt2]; split_ifs <;> simp [htgt1_len]
  have hval1_len : val1.length = x.nT := by simp [val1, hcv_len]
  have htgt2_ne : ∀ w' : ℕ, w' ≠ l → w' ≠ r → tgt2.getD w' 0 = curTgt.getD w' 0 := by
    intro w' hwl hwr
    have h1 : tgt1.getD w' 0 = curTgt.getD w' 0 := by
      dsimp only [tgt1]; split_ifs
      · by_cases hw' : w' < x.nT
        · rw [List.getD_eq_getElem _ _ (by simp [hct_len, hw']), List.getElem_set_ne hwl.symm,
            ← List.getD_eq_getElem _ _ (by wr_omega)]
        · rw [List.getD_eq_default _ _ (by simp [hct_len]; wr_omega),
            List.getD_eq_default _ _ (by wr_omega)]
      · rfl
    have h2 : tgt2.getD w' 0 = tgt1.getD w' 0 := by
      dsimp only [tgt2]; split_ifs
      · by_cases hw' : w' < x.nT
        · rw [List.getD_eq_getElem _ _ (by simp [htgt1_len, hw']), List.getElem_set_ne hwr.symm,
            ← List.getD_eq_getElem _ _ (by wr_omega)]
        · rw [List.getD_eq_default _ _ (by simp [htgt1_len]; wr_omega),
            List.getD_eq_default _ _ (by wr_omega)]
      · rfl
    exact h2.trans h1
  have hno0 := no_child_eq_zero x.AT ⟨u, hu_lt⟩
  have htgt2_0 : tgt2.getD 0 0 = x.qAcc := by
    rw [htgt2_ne 0 hno0.1.symm hno0.2.symm, hct0]
  have hl_after_step : ∀ j < step + 1, ∀ (hj : j < x.nT), x.tOrder[j]'(hord_len ▸ hj) ≠ l := by
    intro j hjlt hj heq
    by_cases hl : l < x.nT
    · have hgt : step < j := htop.2.2.2.2 step j (hord_len ▸ hhi) (hord_len ▸ hj)
        (Or.inl (by rw [List.getD_eq_getElem _ _ (by rw [hl_len]; exact hu_lt)]; exact heq.symm))
      wr_omega
    · have := htop.2.2.1 _ (List.getElem_mem (hord_len ▸ hj)); wr_omega
  have hr_after_step : ∀ j < step + 1, ∀ (hj : j < x.nT), x.tOrder[j]'(hord_len ▸ hj) ≠ r := by
    intro j hjlt hj heq
    by_cases hr : r < x.nT
    · have hgt : step < j := htop.2.2.2.2 step j (hord_len ▸ hhi) (hord_len ▸ hj)
        (Or.inr (by rw [List.getD_eq_getElem _ _ (by rw [hr_len]; exact hu_lt)]; exact heq.symm))
      wr_omega
    · have := htop.2.2.1 _ (List.getElem_mem (hord_len ▸ hj)); wr_omega
  have hchild_ne : ∀ (j : ℕ) (hj : j < x.nT), j < step →
      let w' := x.tOrder[j]'(hord_len ▸ hj)
      ∀ (hw' : w' < x.nT),
        (x.tLeft[w']'(hl_len ▸ hw') < x.nT → x.tLeft[w']'(hl_len ▸ hw') ≠ l ∧ x.tLeft[w']'(hl_len ▸ hw') ≠ r) ∧
        (x.tRight[w']'(hr_len ▸ hw') < x.nT → x.tRight[w']'(hr_len ▸ hw') ≠ l ∧ x.tRight[w']'(hr_len ▸ hw') ≠ r) := by
    intro j hj hjl w' hw'
    have hwu : w' ≠ u := fun heq => by
      have := (List.Nodup.getElem_inj_iff htop.2.1).mp heq; wr_omega
    constructor
    · intro hwl
      constructor
      · intro heq
        have hl : l < x.nT := by wr_omega
        have hp1 := x.AT.left_pos ⟨w', hw'⟩ hwl
        have hp2 := x.AT.left_pos ⟨u, hu_lt⟩ hl
        have hf : (⟨x.tLeft[w']'(hl_len ▸ hw'), hwl⟩ : Fin x.nT) = ⟨l, hl⟩ := Fin.ext heq
        rw [hf] at hp1
        have hinit := List.append_inj_left' (hp1.symm.trans hp2) rfl
        exact hwu (congrArg Fin.val (x.AT.pos_inj hinit))
      · intro heq
        have hr : r < x.nT := by wr_omega
        have hp1 := x.AT.left_pos ⟨w', hw'⟩ hwl
        have hp2 := x.AT.right_pos ⟨u, hu_lt⟩ hr
        have hf : (⟨x.tLeft[w']'(hl_len ▸ hw'), hwl⟩ : Fin x.nT) = ⟨r, hr⟩ := Fin.ext heq
        rw [hf] at hp1
        have := hp1.symm.trans hp2
        have := List.append_inj_right' this rfl; simp at this
    · intro hwr
      constructor
      · intro heq
        have hl : l < x.nT := by wr_omega
        have hp1 := x.AT.right_pos ⟨w', hw'⟩ hwr
        have hp2 := x.AT.left_pos ⟨u, hu_lt⟩ hl
        have hf : (⟨x.tRight[w']'(hr_len ▸ hw'), hwr⟩ : Fin x.nT) = ⟨l, hl⟩ := Fin.ext heq
        rw [hf] at hp1
        have := hp1.symm.trans hp2
        have := List.append_inj_right' this rfl; simp at this
      · intro heq
        have hr : r < x.nT := by wr_omega
        have hp1 := x.AT.right_pos ⟨w', hw'⟩ hwr
        have hp2 := x.AT.right_pos ⟨u, hu_lt⟩ hr
        have hf : (⟨x.tRight[w']'(hr_len ▸ hw'), hwr⟩ : Fin x.nT) = ⟨r, hr⟩ := Fin.ext heq
        rw [hf] at hp1
        have hinit := List.append_inj_left' (hp1.symm.trans hp2) rfl
        exact hwu (congrArg Fin.val (x.AT.pos_inj hinit))
  refine ⟨htgt2_len, hval1_len, htgt2_0, fun j hj hjl => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjl) with hlt | hjeq
  · obtain ⟨hw', ha', ht', hv', hpl, hpr, hdel⟩ := hdone j hj hlt
    let w' := x.tOrder[j]'(hord_len ▸ hj)
    have hwu : w' ≠ u := fun heq => by
      have := (List.Nodup.getElem_inj_iff htop.2.1).mp heq; wr_omega
    have htgt_w' : tgt2.getD w' 0 = curTgt.getD w' 0 :=
      htgt2_ne w' (hl_after_step j (by wr_omega) hj) (hr_after_step j (by wr_omega) hj)
    have hval_w' : val1.getD w' 0 = curVal.getD w' 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_ne hwu.symm,
        ← List.getD_eq_getElem _ _ (by wr_omega)]
    have hcne := hchild_ne j hj hlt hw'
    have htgt_wl : x.tLeft[w']'(hl_len ▸ hw') < x.nT →
        tgt2.getD (x.tLeft[w']'(hl_len ▸ hw')) 0 = curTgt.getD (x.tLeft[w']'(hl_len ▸ hw')) 0 :=
      fun hwl => htgt2_ne _ (hcne.1 hwl).1 (hcne.1 hwl).2
    have htgt_wr : x.tRight[w']'(hr_len ▸ hw') < x.nT →
        tgt2.getD (x.tRight[w']'(hr_len ▸ hw')) 0 = curTgt.getD (x.tRight[w']'(hr_len ▸ hw')) 0 :=
      fun hwr => htgt2_ne _ (hcne.2 hwr).1 (hcne.2 hwr).2
    refine ⟨hw', ha', by rw [htgt_w']; exact ht', by rw [hval_w']; exact hv',
      fun hwl => by rw [htgt_wl hwl]; exact hpl hwl,
      fun hwr => by rw [htgt_wr hwr]; exact hpr hwr, fun hql' hqr' => ?_⟩
    have heq_l : (if x.tLeft[w']'(hl_len ▸ hw') < x.nT then tgt2.getD (x.tLeft[w']'(hl_len ▸ hw')) 0 else A.init.1) =
        (if x.tLeft[w']'(hl_len ▸ hw') < x.nT then curTgt.getD (x.tLeft[w']'(hl_len ▸ hw')) 0 else A.init.1) := by
      split_ifs with hwl; exact htgt_wl hwl; rfl
    have heq_r : (if x.tRight[w']'(hr_len ▸ hw') < x.nT then tgt2.getD (x.tRight[w']'(hr_len ▸ hw')) 0 else A.init.1) =
        (if x.tRight[w']'(hr_len ▸ hw') < x.nT then curTgt.getD (x.tRight[w']'(hr_len ▸ hw')) 0 else A.init.1) := by
      split_ifs with hwr; exact htgt_wr hwr; rfl
    have h1 := hdel (heq_l ▸ hql') (heq_r ▸ hqr')
    refine Fin.ext ?_
    calc (A.delta _ _ _).1 = (A.delta (⟨x.tLabel[w']'(htl_len ▸ hw'), ha'⟩,
          decodeBits nv ⟨curVal.getD w' 0, hv'⟩) ⟨_, heq_l ▸ hql'⟩ ⟨_, heq_r ▸ hqr'⟩).1 := by
          congr 1
          · congr 1
            · congr 2; exact Fin.ext hval_w'
            · exact Fin.ext heq_l
            · exact Fin.ext heq_r
      _ = curTgt.getD w' 0 := congrArg Fin.val h1
      _ = tgt2.getD w' 0 := htgt_w'.symm
  · subst j
    have htgt_u : tgt2.getD u 0 = tgt_u :=
      htgt2_ne u (hl_after_step step (by wr_omega) hj) (hr_after_step step (by wr_omega) hj)
    have hval_u : val1.getD u 0 = vMask := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [val1]
    have htgt_l : ∀ hl : l < x.nT, tgt2.getD l 0 = ql := fun hl => by
      have h1 : tgt1.getD l 0 = ql := by
        dsimp only [tgt1]; rw [if_pos hl, List.getD_eq_getElem _ _ (by simp [hct_len, hl]),
          List.getElem_set_self]
      dsimp only [tgt2]; split_ifs with hr
      · rw [List.getD_eq_getElem _ _ (by simp [htgt1_len, hl]),
          List.getElem_set_ne (hlr_ne hl hr).symm, ← List.getD_eq_getElem _ _ (by wr_omega), h1]
      · exact h1
    have htgt_r : ∀ hr : r < x.nT, tgt2.getD r 0 = qr := fun hr => by
      dsimp only [tgt2]; rw [if_pos hr, List.getD_eq_getElem _ _ (by simp [htgt1_len, hr]),
        List.getElem_set_self]
    refine ⟨hu_lt, ha_lt, by rw [htgt_u]; exact htgt_u_ok.1, by rw [hval_u]; exact hv_lt,
      fun hl => by rw [htgt_l hl]; exact ⟨hql_lt, hidx_l⟩,
      fun hr => by rw [htgt_r hr]; exact ⟨hqr_lt, hidx_r⟩, fun hql' hqr' => ?_⟩
    have hql_eq : (if l < x.nT then tgt2.getD l 0 else A.init.1) = ql := by
      split_ifs with hl
      · exact htgt_l hl
      · have hl_nT : l = x.nT := by wr_omega
        have hidx_l' : 0 < x.dpS.getD (l * A.numStates + ql) 0 := hidx_l
        rw [hl_nT] at hidx_l'
        exact ((hdp_val.2.1 ql hql_lt).mp hidx_l').symm
    have hqr_eq : (if r < x.nT then tgt2.getD r 0 else A.init.1) = qr := by
      split_ifs with hr
      · exact htgt_r hr
      · have hr_nT : r = x.nT := by wr_omega
        have hidx_r' : 0 < x.dpS.getD (r * A.numStates + qr) 0 := hidx_r
        rw [hr_nT] at hidx_r'
        exact ((hdp_val.2.1 qr hqr_lt).mp hidx_r').symm
    have ha_lt' : a < σ := ha_lt
    have hdt_fit_idx : a * (2 ^ nv * A.numStates * A.numStates) + idx < (deltaTableList A).length := by
      rw [length_deltaTableList]
      have := Nat.mul_le_mul_right (2 ^ nv * A.numStates * A.numStates) (show a + 1 ≤ σ by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    rw [List.getD_eq_getElem _ _ hdt_fit_idx] at hidx_tr
    have hget := getElem_deltaTableList_flat A ⟨a, ha_lt⟩ hidx_lt
    refine Fin.ext ?_
    calc (A.delta _ _ _).1
        = (A.delta (⟨a, ha_lt⟩, decodeBits nv ⟨vMask, hv_lt⟩) ⟨ql, hql_lt⟩ ⟨qr, hqr_lt⟩).1 := by
          congr 1
          · congr 1
            · congr 2; exact Fin.ext hval_u
            · exact Fin.ext hql_eq
            · exact Fin.ext hqr_eq
      _ = (deltaTableList A)[a * (2 ^ nv * A.numStates * A.numStates) + idx]'hdt_fit_idx := hget.symm
      _ = tgt_u := hidx_tr
      _ = tgt2.getD u 0 := htgt_u.symm

set_option maxHeartbeats 800000 in
theorem recoverTopDown_meets {σ nv w : ℕ} {A : DTA (Fin σ × (Fin nv → Bool))}
    {p : Program} {f recNodeP : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (recoverTopDown recNodeP))
    (hrec : Meets w p recNodeP ((recoverNodeSpec w (2 ^ nv * A.numStates * A.numStates) A.numStates).withCost
      fun _ _ => 130 * (2 ^ nv * A.numStates * A.numStates) + 60)) :
    Meets w p f ((recoverTopDownSpec w A).withCost fun x _ =>
      (130 * (2 ^ nv * A.numStates * A.numStates) + 150) * x.nT + 60) := by
  sep_enter x with htop hdp_val hqAcc_lt hqAcc_reach hdt_w_lt hdp_w_lt
  wr_set Q := A.numStates
  wr_set V := 2 ^ nv
  wr_set total := V * Q * Q
  have hQ_pos : 0 < Q := Fin.pos A.init
  have hV_pos : 0 < V := Nat.two_pow_pos nv
  have hnT_pos : 0 < x.nT := x.AT.pos_N
  have hσ_pos : 0 < σ := by obtain ⟨ha, _⟩ := x.AT.label_eq ⟨0, hnT_pos⟩; wr_omega
  have htot_w : total < 2 ^ w := by
    have : total ≤ σ * total := Nat.le_mul_of_pos_left total hσ_pos; wr_omega
  have hQ_w : Q < 2 ^ w := by
    have : Q ≤ (x.nT + 1) * Q := Nat.le_mul_of_pos_left Q (by wr_omega); wr_omega
  have hord_len : x.tOrder.length = x.nT := htop.1
  have htl_len : x.tLabel.length = x.nT := x.AT.len_label
  have hl_len : x.tLeft.length = x.nT := x.AT.len_left
  have hr_len : x.tRight.length = x.nT := x.AT.len_right
  sep_words
  have htgt_w : tgtAddr + x.nT ≤ 2 ^ w := (by assumption : 0 < x.nT → _) hnT_pos
  sep_step -- mem[target + 0] := qAcc
  wr_set tgt0 := (List.replicate x.nT 0).set 0 x.qAcc
  wr_set val0 := List.replicate x.nT 0
  sep_apply (show Assn.free valAddr x.nT ≤ Assn.list valAddr val0 * Assn.gc from Assn.le_mul_gc _)
  have htgt0_len : tgt0.length = x.nT := by simp [tgt0]
  have hval0_len : val0.length = x.nT := by simp [val0]
  have htgt0_zero : tgt0.getD 0 0 = x.qAcc := by
    rw [List.getD_eq_getElem _ _ (by simp [tgt0]; wr_omega)]; simp [tgt0]
  have hcost_step : ∀ (step : ℕ), step < x.nT →
      ((130 * total + 130) * (x.nT - step) + 25 : ℤ) -
      ((130 * total + 130) * (x.nT - (step + 1)) + 25 : ℤ) =
      (130 * total + 130 : ℕ) := by
    intro step hs
    have hnat : (130 * total + 130) * (x.nT - step) =
        (130 * total + 130) * (x.nT - (step + 1)) + (130 * total + 130) := by
      rw [show x.nT - step = (x.nT - (step + 1)) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    have h1 : (((130 * total + 130) * (x.nT - step) : ℕ) : ℤ) =
        (((130 * total + 130) * (x.nT - (step + 1)) : ℕ) : ℤ) + ((130 * total + 130 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at h1 ⊢; wr_linarith
  have hdone0 : RecoverDone A x htop 0 ((List.replicate x.nT 0).set 0 x.qAcc) (List.replicate x.nT 0) :=
    fun _ _ h => absurd h (Nat.not_lt_zero _)
  sep_for (fun step (st : List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[total, Q, x.nT, x.qAcc, tlAddr, lAddr, rAddr, ordAddr, dtAddr, dpAddr, tgtAddr, valAddr,
      step, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
      step ≤ x.nT ∧ st.1.length = x.nT ∧ st.2.1.length = x.nT ∧
      st.1.getD 0 0 = x.qAcc ∧
      RecoverDone A x htop step st.1 st.2.1,
      (130 * total + 130) * (x.nT - step) + 25,
      [Assn.list tlAddr x.tLabel, Assn.list lAddr x.tLeft, Assn.list rAddr x.tRight,
       Assn.list ordAddr x.tOrder, Assn.list dtAddr (deltaTableList A),
       Assn.list dpAddr x.dpS, Assn.list tgtAddr st.1, Assn.list valAddr st.2.1]⟩)
    with ⟨curTgt, curVal, u0, a0, l0, r0, tgt_v0, tmp0⟩
  · have hstep_le := hinv
    have hct_len := hinv_1
    have hcv_len := hinv_2
    have hct0 := hinv_3
    have hdone := hinv_4
    have hcs := hcost_step step hhi
    have hu_lt : x.tOrder[step]'(hord_len ▸ hhi) < x.nT := htop.2.2.1 _ (List.getElem_mem _)
    wr_set u := x.tOrder[step]'(hord_len ▸ hhi)
    obtain ⟨ha_lt, hnode_eq⟩ := subtreeAt_arrayTree_node x.AT ⟨u, hu_lt⟩
    wr_set a := x.tLabel[u]'(htl_len ▸ hu_lt)
    wr_set l := x.tLeft[u]'(hl_len ▸ hu_lt)
    wr_set r := x.tRight[u]'(hr_len ▸ hu_lt)
    wr_set tgt_u := curTgt.getD u 0
    have hl_le : l ≤ x.nT := x.AT.left_le ⟨u, hu_lt⟩
    have hr_le : r ≤ x.nT := x.AT.right_le ⟨u, hu_lt⟩
    have hlr_ne : l < x.nT → r < x.nT → l ≠ r := fun hl hr heq => by
      have hp1 := x.AT.left_pos ⟨u, hu_lt⟩ hl
      have hp2 := x.AT.right_pos ⟨u, hu_lt⟩ hr
      have hf : (⟨l, hl⟩ : Fin x.nT) = ⟨r, hr⟩ := Fin.ext heq
      rw [hf] at hp1
      have := hp1.symm.trans hp2; simp at this
    -- Prove `tgt_u < Q ∧ 0 < x.dpS.getD (u * Q + tgt_u) 0` (either `u = 0` or from its parent `< step`!)
    have htgt_u_ok : tgt_u < Q ∧ 0 < x.dpS.getD (u * Q + tgt_u) 0 := by
      by_cases hu0 : u = 0
      · have h1 : tgt_u = x.qAcc := by simp only [tgt_u, hu0, hct0]
        rw [h1, hu0, Nat.zero_mul, Nat.zero_add]
        exact ⟨hqAcc_lt, hqAcc_reach⟩
      · obtain ⟨par, hpar⟩ := exists_parent_of_ne_zero x.AT (u := ⟨u, hu_lt⟩) hu0
        obtain ⟨jp, hjp, hjp_eq⟩ := List.getElem_of_mem (htop.2.2.2.1 par.1 par.2)
        have hjp_lt : jp < step := htop.2.2.2.2 jp step hjp (hord_len ▸ hhi) (by simpa [hjp_eq] using hpar)
        obtain ⟨hp_lt, _, _, _, hpl, hpr, _⟩ := hdone jp (hord_len ▸ hjp) hjp_lt
        rcases hpar with hpar_l | hpar_r
        · rw [List.getD_eq_getElem _ _ (by rw [hl_len]; exact par.2)] at hpar_l
          have h1 := hpl (by simp only [hjp_eq]; rw [hpar_l]; exact hu_lt)
          simpa [hjp_eq, hpar_l, tgt_u] using h1
        · rw [List.getD_eq_getElem _ _ (by rw [hr_len]; exact par.2)] at hpar_r
          have h1 := hpr (by simp only [hjp_eq]; rw [hpar_r]; exact hu_lt)
          simpa [hjp_eq, hpar_r, tgt_u] using h1
    -- Prove existence of a valid transition witness `idx < total` from `DpTableValid`!
    have hex_wit : ∃ idx < total, 0 < x.dpS.getD (l * Q + (idx / Q) % Q) 0 ∧
        0 < x.dpS.getD (r * Q + idx % Q) 0 ∧
        (deltaTableList A).getD (a * total + idx) 0 = tgt_u := by
      have hreach := (hdp_val.2.2 ⟨u, hu_lt⟩ ⟨tgt_u, htgt_u_ok.1⟩).mp htgt_u_ok.2
      rw [hnode_eq] at hreach
      simp only [DTA.dpReach, anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hreach
      obtain ⟨v, ql, qr, ⟨hql_r, hqr_r⟩, htr⟩ := hreach
      let idx := (v.1 * Q + ql.1) * Q + qr.1
      have hqr2 : qr.1 < Q := qr.2
      have hql2 : ql.1 < Q := ql.2
      have hidx : idx < total := by
        have hv1 : v.1 * Q + ql.1 + 1 ≤ V * Q := by
          have := Nat.mul_le_mul_right Q (show v.1 + 1 ≤ V by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        have hv2 := Nat.mul_le_mul_right Q hv1
        rw [Nat.add_mul, Nat.one_mul] at hv2; wr_omega
      have hmod : idx % Q = qr.1 := by
        dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqr2]
      have hdiv : idx / Q = v.1 * Q + ql.1 := by
        dsimp only [idx]; rw [Nat.mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hqr2, Nat.add_zero]
      have hql_eq : (idx / Q) % Q = ql.1 := by
        rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hql2]
      refine ⟨idx, hidx, ?_, ?_, ?_⟩
      · rw [hql_eq]
        split_ifs at hql_r with hl
        · exact (hdp_val.2.2 ⟨l, hl⟩ ql).mpr hql_r
        · have hl_nT : l = x.nT := by wr_omega
          rw [hl_nT, hdp_val.2.1 ql.1 ql.2]
          simp only [DTA.dpReach, decide_eq_true_eq] at hql_r
          exact congrArg Fin.val hql_r
      · rw [hmod]
        split_ifs at hqr_r with hr
        · exact (hdp_val.2.2 ⟨r, hr⟩ qr).mpr hqr_r
        · have hr_nT : r = x.nT := by wr_omega
          rw [hr_nT, hdp_val.2.1 qr.1 qr.2]
          simp only [DTA.dpReach, decide_eq_true_eq] at hqr_r
          exact congrArg Fin.val hqr_r
      · have hdt_len : (deltaTableList A).length = σ * total := length_deltaTableList A
        have hdt_fit : a * total + idx < (deltaTableList A).length := by
          rw [hdt_len]
          have := Nat.mul_le_mul_right total (show a + 1 ≤ σ by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        rw [List.getD_eq_getElem _ _ hdt_fit]
        have hget := getElem_deltaTableList A ⟨a, ha_lt⟩ v ql qr
        exact hget.trans (congrArg Fin.val htr)
    have hdt_fit : a * total + total ≤ (deltaTableList A).length := by
      rw [length_deltaTableList]
      have := Nat.mul_le_mul_right total (show a + 1 ≤ σ by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hlQ_fit : l * Q + Q ≤ x.dpS.length := by
      rw [hdp_val.1]
      have := Nat.mul_le_mul_right Q (show l + 1 ≤ x.nT + 1 by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hrQ_fit : r * Q + Q ≤ x.dpS.length := by
      rw [hdp_val.1]
      have := Nat.mul_le_mul_right Q (show r + 1 ≤ x.nT + 1 by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have htgt_get : curTgt[u]'(by wr_omega) = tgt_u := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- u := mem[tOrder + step]
    try subst u_1
    sep_step -- a := mem[tLabel + u]
    try subst a_1
    sep_step -- l := mem[tLeft + u]
    try subst l_1
    sep_step -- r := mem[tRight + u]
    try subst r_1
    sep_step -- tgt := mem[target + u]
    rw [htgt_get] at *; try subst tgt
    sep_step from (⟨a, l, r, u, x.nT, tgt_u, deltaTableList A, x.dpS, curTgt, curVal⟩ : RecoverNodeInput) -- recNodeP
    have hidx_lt : idx < total := by assumption
    have hidx_l : 0 < x.dpS.getD (l * Q + (idx / Q) % Q) 0 := by assumption
    have hidx_r : 0 < x.dpS.getD (r * Q + idx % Q) 0 := by assumption
    have hidx_tr : (deltaTableList A).getD (a * total + idx) 0 = tgt_u := by assumption
    obtain ⟨htgt2_len, hval1_len, htgt2_0, hnext_done⟩ :=
      recoverTopDown_step htop hdp_val hhi hct_len hcv_len hct0 hdone hu_lt ha_lt
        htgt_u_ok hidx_lt hidx_l hidx_r hidx_tr
    sep_run
  · have hct_len := hinv_1
    have hcv_len := hinv_2
    have hct0 := hinv_3
    have hdone := hinv_4
    -- Apply `DTA.topDown_sound`!
    have hall_u : ∀ u : Fin x.nT,
        ∃ (ha : x.tLabel[u.1]'(by rw [htl_len]; exact u.2) < σ) (ht : curTgt.getD u.1 0 < Q) (hv : curVal.getD u.1 0 < V),
          ∀ (hql : (if x.tLeft[u.1]'(by rw [hl_len]; exact u.2) < x.nT then curTgt.getD (x.tLeft[u.1]'(by rw [hl_len]; exact u.2)) 0 else A.init.1) < Q)
            (hqr : (if x.tRight[u.1]'(by rw [hr_len]; exact u.2) < x.nT then curTgt.getD (x.tRight[u.1]'(by rw [hr_len]; exact u.2)) 0 else A.init.1) < Q),
            A.delta (⟨x.tLabel[u.1]'(by rw [htl_len]; exact u.2), ha⟩, decodeBits nv ⟨curVal.getD u.1 0, hv⟩)
              ⟨_, hql⟩ ⟨_, hqr⟩ = ⟨curTgt.getD u.1 0, ht⟩ := by
      intro u
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (htop.2.2.2.1 u.1 u.2)
      obtain ⟨_, ha, ht, hv, _, _, hdel⟩ := hdone j (hord_len ▸ hj) (hord_len ▸ hj)
      refine ⟨by simpa [hjeq] using ha, by simpa [hjeq] using ht, by simpa [hjeq] using hv, fun hql hqr => ?_⟩
      simpa [hjeq] using hdel (by simpa [hjeq] using hql) (by simpa [hjeq] using hqr)
    have hval_lt_all : ∀ u < x.nT, curVal.getD u 0 < V := fun u hu => (hall_u ⟨u, hu⟩).2.2.1
    let tgtFn : Pos → Fin Q := fun pos =>
      if hp : x.T.ValidPos pos then
        let u := (x.AT.pos_surj pos hp).choose
        ⟨curTgt.getD u.1 0, (hall_u u).2.1⟩
      else A.init
    let valFn : Pos → Fin V := fun pos =>
      if hp : x.T.ValidPos pos then
        let u := (x.AT.pos_surj pos hp).choose
        ⟨curVal.getD u.1 0, (hall_u u).2.2.1⟩
      else ⟨0, hV_pos⟩
    have hchoose_eq : ∀ (u : Fin x.nT) (hp : x.T.ValidPos (x.AT.pos u)),
        (x.AT.pos_surj (x.AT.pos u) hp).choose = u := fun u hp =>
      x.AT.pos_inj (x.AT.pos_surj (x.AT.pos u) hp).choose_spec
    have htd := DTA.topDown_sound A x.T tgtFn valFn (fun pos a hlab => by
      have hp : x.T.ValidPos pos := BTree.validPos_of_labelAt?_eq_some hlab
      wr_set u := (x.AT.pos_surj pos hp).choose
      have hu_pos : x.AT.pos u = pos := (x.AT.pos_surj pos hp).choose_spec
      obtain ⟨ha, ht, hv, hdel⟩ := hall_u u
      obtain ⟨ha', hlab_u⟩ := x.AT.label_eq u
      rw [hu_pos] at hlab_u
      have ha_eq : a = ⟨x.tLabel[u.1]'(by rw [htl_len]; exact u.2), ha⟩ := by
        rw [hlab] at hlab_u; simp only [Option.some.injEq] at hlab_u; exact Fin.ext (congrArg Fin.val hlab_u)
      have hval_eq : valFn pos = ⟨curVal.getD u.1 0, hv⟩ := by simp [valFn, hp, u]
      have htgt_eq : tgtFn pos = ⟨curTgt.getD u.1 0, ht⟩ := by simp [tgtFn, hp, u]
      have hl_eq : (if x.T.ValidPos (pos ++ [false]) then tgtFn (pos ++ [false]) else A.init).1 =
          (if x.tLeft[u.1]'(by rw [hl_len]; exact u.2) < x.nT then curTgt.getD (x.tLeft[u.1]'(by rw [hl_len]; exact u.2)) 0 else A.init.1) := by
        by_cases hp' : x.T.ValidPos (pos ++ [false]) <;> by_cases hl : x.tLeft[u.1]'(by rw [hl_len]; exact u.2) < x.nT
        · simp only [hp', hl, ↓reduceIte, tgtFn, ↓reduceDIte]
          have hpos_l : x.AT.pos ⟨x.tLeft[u.1]'(by rw [hl_len]; exact u.2), hl⟩ = pos ++ [false] := by
            rw [← hu_pos]; exact x.AT.left_pos u hl
          have hch : (x.AT.pos_surj (pos ++ [false]) hp').choose = ⟨x.tLeft[u.1]'(by rw [hl_len]; exact u.2), hl⟩ :=
            x.AT.pos_inj ((x.AT.pos_surj (pos ++ [false]) hp').choose_spec.trans hpos_l.symm)
          rw [hch]
        · exfalso; exact hl ((x.AT.left_iff u).mpr (hu_pos ▸ hp'))
        · exfalso; exact hp' (hu_pos ▸ (x.AT.left_iff u).mp hl)
        · simp [hp', hl]
      have hr_eq : (if x.T.ValidPos (pos ++ [true]) then tgtFn (pos ++ [true]) else A.init).1 =
          (if x.tRight[u.1]'(by rw [hr_len]; exact u.2) < x.nT then curTgt.getD (x.tRight[u.1]'(by rw [hr_len]; exact u.2)) 0 else A.init.1) := by
        by_cases hp' : x.T.ValidPos (pos ++ [true]) <;> by_cases hr : x.tRight[u.1]'(by rw [hr_len]; exact u.2) < x.nT
        · simp only [hp', hr, ↓reduceIte, tgtFn, ↓reduceDIte]
          have hpos_r : x.AT.pos ⟨x.tRight[u.1]'(by rw [hr_len]; exact u.2), hr⟩ = pos ++ [true] := by
            rw [← hu_pos]; exact x.AT.right_pos u hr
          have hch : (x.AT.pos_surj (pos ++ [true]) hp').choose = ⟨x.tRight[u.1]'(by rw [hr_len]; exact u.2), hr⟩ :=
            x.AT.pos_inj ((x.AT.pos_surj (pos ++ [true]) hp').choose_spec.trans hpos_r.symm)
          rw [hch]
        · exfalso; exact hr ((x.AT.right_iff u).mpr (hu_pos ▸ hp'))
        · exfalso; exact hp' (hu_pos ▸ (x.AT.right_iff u).mp hr)
        · simp [hp', hr]
      have hql_lt : (if x.tLeft[u.1]'(by rw [hl_len]; exact u.2) < x.nT then curTgt.getD (x.tLeft[u.1]'(by rw [hl_len]; exact u.2)) 0 else A.init.1) < Q := by
        rw [← hl_eq]; exact (if x.T.ValidPos (pos ++ [false]) then tgtFn (pos ++ [false]) else A.init).2
      have hqr_lt : (if x.tRight[u.1]'(by rw [hr_len]; exact u.2) < x.nT then curTgt.getD (x.tRight[u.1]'(by rw [hr_len]; exact u.2)) 0 else A.init.1) < Q := by
        rw [← hr_eq]; exact (if x.T.ValidPos (pos ++ [true]) then tgtFn (pos ++ [true]) else A.init).2
      rw [ha_eq, hval_eq, htgt_eq]
      have h1 := hdel hql_lt hqr_lt
      convert h1 using 1
      congr 1
      · exact Fin.ext hl_eq
      · exact Fin.ext hr_eq)
    have hroot_valid : x.T.ValidPos [] := by rw [← x.AT.pos_root]; exact x.AT.pos_valid ⟨0, hnT_pos⟩
    have hroot_ch : (x.AT.pos_surj [] hroot_valid).choose = ⟨0, hnT_pos⟩ :=
      x.AT.pos_inj ((x.AT.pos_surj [] hroot_valid).choose_spec.trans x.AT.pos_root.symm)
    have htgt_root : tgtFn [] = ⟨x.qAcc, hqAcc_lt⟩ := by
      simp only [tgtFn, hroot_valid, ↓reduceDIte, hroot_ch]
      exact Fin.ext hct0
    have hfun_eq : (fun (i : Fin nv) (pos : Pos) => (valFn pos).1.testBit i.1) =
        (fun (i : Fin nv) (pos : Pos) =>
          if hp : x.T.ValidPos pos then
            (curVal.getD (x.AT.pos_surj pos hp).choose.1 0).testBit i.1
          else false) := by
      funext i pos
      by_cases hp : x.T.ValidPos pos
      · simp [valFn, hp]
      · simp [valFn, hp]
    rw [hfun_eq, if_pos hroot_valid, htgt_root] at htd
    sep_run
    exact ⟨hqAcc_lt, htd⟩


end MinorDecomp.Mso

end
