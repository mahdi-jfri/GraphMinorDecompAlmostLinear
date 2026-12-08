module

public import MinorDecomp.Dyn.WramBKProjBuild
public import MinorDecomp.Dyn.WramBKChecks
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Word-RAM State-Set Operations and Odometer Helpers for `bkAutomatonDet`

This file provides the verified Word-RAM state-set and odometer primitives used to build the
deterministic Bodlaender–Kloks automaton (`[Dyn2023, Lemma A.3]`, `WramBKTrans.lean`):

* Flat state-set encoding `encodeBKStateList tw W qs`, with upper bound
  `bkStateSetRep_length_le : qs.length ≤ bkMaxStates tw W` from `bkState_card_le`.
* `bkSetRel` / `bkSetHasIso` / `bkSetHasLe`: scan a state-set buffer for a `BKCharIso` or
  `BKCharLe` witness.
* `bkSetInsert`: deduplicating insert maintaining `qs.Pairwise (fun a b => ¬ BKCharIso a b)`.
* `bkAccept`: acceptance test bridging to `(bkAutomatonDet tw W).accept S` via
  `bkStateSetRep_accept_iff`.
* `bkFillNodeBounds`, `bkFillOdoBounds`, `bkFillSeqNodeBounds`, `bkFillSeqOdoBounds`,
  `bkLoadSeqs`: odometer bound tables and in-place sequence loading for enumerating valid
  `BKState tw W` candidates and same-trunk join pairs.
* Composed deterministic module `bkSetMod` (`bkSetMod_noRand`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Flat State-Set Encoding and Mathematical Lemmas -/

section BKStateSetMath

/-- Explicit computable upper bound on `Fintype.card (BKState tw W)` from `bkState_card_le`. -/
def bkMaxStates (tw W : ℕ) : ℕ :=
  let M := bkMaxNodes W
  (M + 1) * ((M + 1) * 2 ^ (W + 1) * 2 ^ (2 * tw + 4)) ^ M

lemma bkMaxStates_pos (tw W : ℕ) : 0 < bkMaxStates tw W := by
  unfold bkMaxStates
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by positivity))

/-- Flat concatenation of `encodeBKState tw W` over a list of `BKState tw W`. -/
noncomputable def encodeBKStateList (tw W : ℕ) (qs : List (BKState tw W)) : List ℕ :=
  qs.flatMap (encodeBKState tw W)

lemma encodeBKStateList_append (tw W : ℕ) (qs₁ qs₂ : List (BKState tw W)) :
    encodeBKStateList tw W (qs₁ ++ qs₂) =
      encodeBKStateList tw W qs₁ ++ encodeBKStateList tw W qs₂ := by
  simp [encodeBKStateList]

lemma encodeBKStateList_singleton (tw W : ℕ) (q : BKState tw W) :
    encodeBKStateList tw W [q] = encodeBKState tw W q := by
  simp [encodeBKStateList]

lemma encodeBKStateList_length (tw W : ℕ) (qs : List (BKState tw W)) :
    (encodeBKStateList tw W qs).length = qs.length * bkStateWords tw W := by
  induction qs with
  | nil => simp [encodeBKStateList]
  | cons q rest ih =>
    simp only [encodeBKStateList, List.flatMap_cons, List.length_append, encodeBKState_length,
      List.length_cons] at ih ⊢
    rw [ih]; ring

/-- Splitting `Assn.list pS (encodeBKStateList tw W qs)` at slot `i < qs.length`. -/
lemma assn_bkStateList_split (pS tw W : ℕ) (qs : List (BKState tw W)) {i : ℕ}
    (hi : i < qs.length) :
    Assn.list pS (encodeBKStateList tw W qs) =
      Assn.list pS (encodeBKStateList tw W (qs.take i)) *
      Assn.list (pS + i * bkStateWords tw W) (encodeBKState tw W (qs[i]'hi)) *
      Assn.list (pS + (i + 1) * bkStateWords tw W) (encodeBKStateList tw W (qs.drop (i + 1))) := by
  have hq : qs = qs.take i ++ ([qs[i]'hi] ++ qs.drop (i + 1)) := by
    rw [List.cons_append, List.nil_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlen1 : (encodeBKStateList tw W (qs.take i)).length = i * bkStateWords tw W := by
    rw [encodeBKStateList_length, List.length_take_of_le (by wr_omega)]
  have hlen2 : (encodeBKState tw W (qs[i]'hi)).length = bkStateWords tw W := encodeBKState_length tw W _
  conv_lhs => rw [hq, encodeBKStateList_append, encodeBKStateList_append, encodeBKStateList_singleton]
  rw [Assn.list_append, Assn.list_append, hlen1, hlen2, mul_assoc]
  congr 1; congr 1; congr 1; ring

lemma pairwise_not_iso_nodup {tw W : ℕ} {qs : List (BKState tw W)}
    (hp : qs.Pairwise (fun a b => ¬ BKCharIso a b)) : qs.Nodup :=
  List.Pairwise.imp (fun {a b} (h : ¬ BKCharIso a b) (heq : a = b) => h (heq ▸ bkCharIso_refl a)) hp

/-- Any pairwise non-isomorphic list of `BKState tw W` has length at most `bkMaxStates tw W`. -/
theorem pairwise_not_iso_length_le {tw W : ℕ} {qs : List (BKState tw W)}
    (hp : qs.Pairwise (fun a b => ¬ BKCharIso a b)) :
    qs.length ≤ bkMaxStates tw W := by
  have hnd : qs.Nodup := pairwise_not_iso_nodup hp
  have h1 : qs.length = qs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : qs.toFinset.card ≤ Fintype.card (BKState tw W) := Finset.card_le_univ _
  exact h1 ▸ le_trans h2 (bkState_card_le tw W)

theorem bkStateSetRep_length_le {tw W : ℕ} {qs : List (BKState tw W)} {S : Finset (BKState tw W)}
    (hrep : BKStateSetRep qs S) : qs.length ≤ bkMaxStates tw W :=
  pairwise_not_iso_length_le hrep.2.2

theorem bkStateSetRep_empty {tw W : ℕ} : BKStateSetRep ([] : List (BKState tw W)) ∅ :=
  ⟨by simp, by simp, List.Pairwise.nil⟩

theorem bkStateSetRep_insert_hit {tw W : ℕ} {qs : List (BKState tw W)} {S : Finset (BKState tw W)}
    {qCand : BKState tw W} (hrep : BKStateSetRep qs S)
    (hhit : ∃ q ∈ qs, BKCharIso q qCand) :
    BKStateSetRep qs (insert qCand S) := by
  refine ⟨fun q hq => ?_, fun q' hq' => ?_, hrep.2.2⟩
  · obtain ⟨q', hq'S, hiso⟩ := hrep.1 q hq
    exact ⟨q', Finset.mem_insert_of_mem hq'S, hiso⟩
  · rcases Finset.mem_insert.mp hq' with rfl | hq'S
    · exact hhit
    · exact hrep.2.1 q' hq'S

theorem bkStateSetRep_insert_miss {tw W : ℕ} {qs : List (BKState tw W)} {S : Finset (BKState tw W)}
    {qCand : BKState tw W} (hrep : BKStateSetRep qs S)
    (hmiss : ¬ ∃ q ∈ qs, BKCharIso q qCand) :
    BKStateSetRep (qs ++ [qCand]) (insert qCand S) := by
  refine ⟨fun q hq => ?_, fun q' hq' => ?_, ?_⟩
  · rcases List.mem_append.mp hq with hq_qs | hq_c
    · obtain ⟨q', hq'S, hiso⟩ := hrep.1 q hq_qs
      exact ⟨q', Finset.mem_insert_of_mem hq'S, hiso⟩
    · rw [List.mem_singleton.mp hq_c]
      exact ⟨qCand, Finset.mem_insert_self _ _, bkCharIso_refl _⟩
  · rcases Finset.mem_insert.mp hq' with hq'c | hq'S
    · rw [hq'c]
      exact ⟨qCand, List.mem_append_right _ (List.mem_singleton.mpr rfl), bkCharIso_refl _⟩
    · obtain ⟨q, hq_qs, hiso⟩ := hrep.2.1 q' hq'S
      exact ⟨q, List.mem_append_left _ hq_qs, hiso⟩
  · rw [List.pairwise_append]
    exact ⟨hrep.2.2, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]
      intro hiso; exact hmiss ⟨a, ha, hiso⟩⟩

theorem bkStateSetRep_le_iff {tw W : ℕ} {qs : List (BKState tw W)} {S : Finset (BKState tw W)}
    {qT : BKState tw W} (hrep : BKStateSetRep qs S) :
    (∃ q ∈ qs, BKCharLe q qT) ↔ (∃ q' ∈ S, BKCharLe q' qT) := by
  constructor
  · rintro ⟨q, hq, hle⟩
    obtain ⟨q', hq'S, hiso⟩ := hrep.1 q hq
    exact ⟨q', hq'S, (bkCharIso_bkCharLe_iff hiso (bkCharIso_refl qT)).mp hle⟩
  · rintro ⟨q', hq'S, hle⟩
    obtain ⟨q, hq, hiso⟩ := hrep.2.1 q' hq'S
    exact ⟨q, hq, (bkCharIso_bkCharLe_iff (bkCharIso_symm hiso) (bkCharIso_refl qT)).mp hle⟩

lemma encodeBKState_getD_zero (tw W : ℕ) (q : BKState tw W) :
    (encodeBKState tw W q).getD 0 0 = q.1.1 := by
  rw [List.getD_eq_getElem _ _ (by rw [encodeBKState_length]; unfold bkStateWords; wr_omega)]
  exact encodeBKState_getElem_zero tw W q

lemma encodeBKState_zeroTail (tw W : ℕ) (q : BKState tw W) :
    BufZeroTail (encodeBKState tw W q) tw W := by
  refine ⟨encodeBKState_length tw W q, fun i hiM him r hr => ?_⟩
  rw [encodeBKState_getD_zero] at him
  have hend := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
  have hlt : 1 + i * bkNodeWords tw W + r < (encodeBKState tw W q).length := by
    rw [encodeBKState_length]; wr_omega
  rw [List.getD_eq_getElem _ _ hlt]
  wr_set f : ℕ → List ℕ := fun u =>
    if hu : u < q.1.1 then
      encodeBKNode tw W ((q.2.parent ⟨u, hu⟩).map Fin.val) (q.2.alpha ⟨u, hu⟩) (q.2.seq ⟨u, hu⟩).1
    else zeroBKNode tw W
  have hf_len : ∀ u : ℕ, (f u).length = bkNodeWords tw W := fun u => by
    dsimp only [f]; split_ifs
    · exact encodeBKNode_length _ _ _ _ _
    · simp [zeroBKNode]
  have hget_fm : ∀ (n : ℕ) (hin : i < n),
      ((List.range n).flatMap f)[i * bkNodeWords tw W + r]'(by
        have hlen_n : ((List.range n).flatMap f).length = n * bkNodeWords tw W := by
          clear hin
          induction n with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.flatMap_append, List.length_append, ih,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, hf_len]; ring
        rw [hlen_n]
        have : (i + 1) * bkNodeWords tw W ≤ n * bkNodeWords tw W := Nat.mul_le_mul_right _ (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
      (f i)[r]'(by rw [hf_len]; exact hr) := by
    intro n; induction n with
    | zero => intro h0; wr_omega
    | succ k ih =>
      intro hik
      have hlen_k : ((List.range k).flatMap f).length = k * bkNodeWords tw W := by
        clear ih hik
        induction k with
        | zero => simp
        | succ t iht =>
          rw [List.range_succ, List.flatMap_append, List.length_append, iht,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, hf_len]; ring
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hlt' : i < k
      · rw [List.getElem_append_left (by
          rw [hlen_k]
          have : (i + 1) * bkNodeWords tw W ≤ k * bkNodeWords tw W := Nat.mul_le_mul_right _ (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega)]
        exact ih hlt'
      · have heq : i = k := by wr_omega
        subst heq
        rw [List.getElem_append_right (by rw [hlen_k]; wr_omega)]
        simp [hlen_k]
  have hlt' : 1 + i * bkNodeWords tw W + r < ([q.1.1] ++ (List.range (bkMaxNodes W)).flatMap f).length := hlt
  have h1 : (encodeBKState tw W q)[1 + i * bkNodeWords tw W + r]'hlt =
      ([q.1.1] ++ (List.range (bkMaxNodes W)).flatMap f)[1 + i * bkNodeWords tw W + r]'hlt' := rfl
  refine Eq.trans h1 ?_
  rw [List.getElem_append_right (by simp; wr_omega)]
  simp only [List.length_singleton, show 1 + i * bkNodeWords tw W + r - 1 = i * bkNodeWords tw W + r by wr_omega]
  rw [hget_fm (bkMaxNodes W) hiM]
  have hfi : f i = zeroBKNode tw W := by dsimp only [f]; exact dite_eq_right (by wr_omega)
  simp [hfi, zeroBKNode]

lemma encodeBKState_seqLen_le (tw W : ℕ) (q : BKState tw W) {i : ℕ} (hi : i < q.1.1) :
    (encodeBKState tw W q).getD (1 + i * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 := by
  have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
  rw [List.getD_eq_getElem _ _ (by
    rw [encodeBKState_length]
    have := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
    unfold bkNodeWords at this ⊢; wr_omega),
    encodeBKState_getElem_seqLen tw W q hi]
  exact (mem_bkTypicalSeq_iff.mp (q.2.seq ⟨i, hi⟩).2).2.1

end BKStateSetMath

/-! ## Section 2: Verified State-Set Operations (`bkSetRel`, `bkSetInsert`, `bkAccept`) -/

section WramBKSetOps

/-- Scratch-space size (in words) required by `bkCharIso`, `bkCharLe`, `bkSetRel`, `bkSetInsert`. -/
def bkCharScrWords (tw W : ℕ) : ℕ :=
  let M := bkMaxNodes W
  let S := 2 * tw + 3
  3 * M + 2 * S + S * S

/-- 1-loop scan over a flat state-set buffer calling `relP` (`bkCharIso` or `bkCharLe`) against
`pqCand`. Returns `1` iff some entry matches. -/
wram_def bkSetRel (relP : ℕ) (pS, len, pqCand, tw, W, pscr) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stW := 1 + M * (W + 2 * tw + 6)
  S := 2 * tw + 3
  pperm := pscr
  pbounds := pperm + M
  pseen := pbounds + M
  pseq1 := pseen + M
  pseq2 := pseq1 + S
  pdp := pseq2 + S
  for i in 0 .. len {
    ok := relP(pS + i * stW, pqCand, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp)
    if ok == 1 { return 1 }
  }
  return 0
}

noncomputable def bkSetRelSpec (ws mode : ℕ) :
    Spec (Σ tw W : ℕ, List (BKState tw W) × BKState tw W) where
  pre := fun ⟨tw, W, qs, qCand⟩ args =>
    ⨆ (pS : ℕ) (pqCand : ℕ) (pscr : ℕ),
      ⌜args = [pS, qs.length, pqCand, tw, W, pscr] ∧
        bkStateWords tw W + bkCharScrWords tw W + 32 < 2 ^ ws⌝ *
        Assn.list pS (encodeBKStateList tw W qs) *
        Assn.list pqCand (encodeBKState tw W qCand) *
        Assn.block pscr (bkCharScrWords tw W)
  post := fun ⟨tw, W, qs, qCand⟩ args r =>
    ⨆ (pS : ℕ) (pqCand : ℕ) (pscr : ℕ),
      ⌜args = [pS, qs.length, pqCand, tw, W, pscr] ∧
        r = if ∃ q ∈ qs, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qCand) tw W mode
            then 1 else 0⌝ *
        Assn.list pS (encodeBKStateList tw W qs) *
        Assn.list pqCand (encodeBKState tw W qCand) *
        Assn.block pscr (bkCharScrWords tw W)

private lemma bkCharScr_split (pscr tw W m : ℕ) (hm : m ≤ bkMaxNodes W) :
    Assn.block pscr (bkCharScrWords tw W) =
      Assn.block pscr m * Assn.block (pscr + m) (bkMaxNodes W - m) *
      Assn.block (pscr + bkMaxNodes W) m * Assn.block (pscr + bkMaxNodes W + m) (bkMaxNodes W - m) *
      Assn.block (pscr + bkMaxNodes W + bkMaxNodes W) m *
        Assn.block (pscr + bkMaxNodes W + bkMaxNodes W + m) (bkMaxNodes W - m) *
      Assn.block (pscr + bkMaxNodes W + bkMaxNodes W + bkMaxNodes W) (2 * tw + 3) *
      Assn.block (pscr + bkMaxNodes W + bkMaxNodes W + bkMaxNodes W + (2 * tw + 3)) (2 * tw + 3) *
      Assn.block (pscr + bkMaxNodes W + bkMaxNodes W + bkMaxNodes W + (2 * tw + 3) + (2 * tw + 3))
        ((2 * tw + 3) * (2 * tw + 3)) := by
  wr_set M := bkMaxNodes W
  wr_set S := 2 * tw + 3
  have htot : bkCharScrWords tw W = M + (M + (M + (S + (S + S * S)))) := by
    unfold bkCharScrWords; dsimp only [M, S]; ring
  rw [htot]
  repeat rw [Assn.block_add]
  have hsp : ∀ p : ℕ, Assn.block p M = Assn.block p m * Assn.block (p + m) (M - m) := fun p => by
    conv_lhs => rw [show M = m + (M - m) by wr_omega, Assn.block_add]
  rw [hsp, hsp, hsp]
  ac_rfl

theorem bkSetRel_meets {ws mode : ℕ} {prog : Program} {f relP : ℕ}
    {Trel : ℕ → ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkSetRel relP))
    (hrel : Meets ws prog relP ((bkCharModeSpec ws mode).withCost fun x _ =>
      Trel (x.1.getD 0 0) x.2.2.1 x.2.2.2))
    (hrel_mono : ∀ m1 m2 tw W, m1 ≤ m2 → Trel m1 tw W ≤ Trel m2 tw W) :
    Meets ws prog f ((bkSetRelSpec ws mode).withCost fun ⟨tw, W, qs, _⟩ _ =>
      qs.length * (Trel (bkMaxNodes W) tw W + 44) + 120) := by
  sep_enter ⟨tw, W, qs, qCand⟩ with hws
  sep_apply (show Assn.block pscr (bkCharScrWords tw W) =
    ⨆ initS : List ℕ, ⌜initS.length = bkCharScrWords tw W⌝ * Assn.list pscr initS from rfl)
  sep_words
  have hscr_end : pscr + bkCharScrWords tw W ≤ 2 ^ ws := by
    have hpos : 0 < initS.length := by
      rw [h]; unfold bkCharScrWords; dsimp only; unfold bkMaxNodes; wr_omega
    have := hwords_3 (List.ne_nil_of_length_pos hpos)
    wr_omega
  sep_apply (Assn.list_le_block (a := pscr) h)
  generalize hM0_def : bkMaxNodes W = M0
  generalize hstW_def : bkStateWords tw W = stW0
  generalize hS0_def : 2 * tw + 3 = S0
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by
    rw [← hM0_def]; unfold bkMaxNodes; ring
  have hstW_eq : 1 + M0 * (W + 2 * tw + 6) = stW0 := by
    rw [← hM0_def, ← hstW_def]; unfold bkStateWords bkNodeWords; wr_omega
  have hM_le_stW : M0 ≤ stW0 := by rw [← hM0_def, ← hstW_def]; exact bkMaxNodes_le_stateWords tw W
  have hscr_eq : bkCharScrWords tw W = 3 * M0 + 2 * S0 + S0 * S0 := by
    unfold bkCharScrWords; dsimp only; rw [hM0_def, hS0_def]
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_nlinarith
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hnw_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hMstride_lt : M0 * (W + 2 * tw + 6) < 2 ^ ws := by wr_omega
  have hstW_lt : stW0 < 2 ^ ws := by wr_omega
  have hS0_lt : S0 < 2 ^ ws := by wr_omega
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstW_eq] at hstW; subst stW
  sep_step; rw [hS0_def] at hS; subst S
  sep_step -- pperm := pscr
  sep_step -- pbounds := pscr + M0
  sep_step -- pseen := pbounds + M0
  sep_step -- pseq1 := pseen + M0
  sep_step -- pseq2 := pseq1 + S0
  have hS02_pos : 1 ≤ S0 * S0 := by rw [← hS0_def]; wr_nlinarith
  sep_step -- pdp := pseq2 + S0
  have hpS_end : 0 < qs.length → pS + qs.length * stW0 ≤ 2 ^ ws := fun hpos => by
    have hlen : (encodeBKStateList tw W qs).length = qs.length * stW0 := by
      rw [encodeBKStateList_length, hstW_def]
    have hst_pos : 0 < stW0 := by rw [← hstW_def]; unfold bkStateWords; wr_omega
    have hne : encodeBKStateList tw W qs ≠ [] :=
      List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos hpos hst_pos)
    have h1 := hwords hne; rw [hlen] at h1; wr_omega
  sep_for (fun i (ok0 : ℕ) =>
    ⟨[pS, qs.length, pqCand, tw, W, pscr, M0, stW0, S0, pscr, pscr + M0, pseen, pseen + M0, pseq2, pseq2 + S0, i, ok0],
     i ≤ qs.length ∧ ∀ j < i, ∀ hj : j < qs.length,
       ¬ BufCharRel (encodeBKState tw W (qs[j]'hj)) (encodeBKState tw W qCand) tw W mode,
     (qs.length - i) * (Trel M0 tw W + 34) + 12,
     [Assn.list pS (encodeBKStateList tw W qs),
      Assn.list pqCand (encodeBKState tw W qCand),
      Assn.block pscr (bkCharScrWords tw W)]⟩) with ok0
  · wr_set qi := qs[i]'hhi
    wr_set mi := qi.1.1
    have hmiM : mi ≤ M0 := by rw [← hM0_def]; exact Nat.lt_succ_iff.mp qi.1.2
    have hqi_len : (encodeBKState tw W qi).length = bkStateWords tw W := encodeBKState_length tw W qi
    have hqc_len : (encodeBKState tw W qCand).length = bkStateWords tw W := encodeBKState_length tw W qCand
    have hqi_0 : (encodeBKState tw W qi).getD 0 0 = mi := encodeBKState_getD_zero tw W qi
    have hqc_0 : (encodeBKState tw W qCand).getD 0 0 = qCand.1.1 := encodeBKState_getD_zero tw W qCand
    have hqi_M : (encodeBKState tw W qi).getD 0 0 ≤ bkMaxNodes W := by rw [hqi_0]; exact Nat.lt_succ_iff.mp qi.1.2
    have hqc_M : (encodeBKState tw W qCand).getD 0 0 ≤ bkMaxNodes W := by rw [hqc_0]; exact Nat.lt_succ_iff.mp qCand.1.2
    have hqi_seq : ∀ k < (encodeBKState tw W qi).getD 0 0,
        (encodeBKState tw W qi).getD (1 + k * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 := fun k hk =>
      encodeBKState_seqLen_le tw W qi (by rw [hqi_0] at hk; exact hk)
    have hqc_seq : ∀ k < (encodeBKState tw W qCand).getD 0 0,
        (encodeBKState tw W qCand).getD (1 + k * bkNodeWords tw W + W + 2) 0 ≤ 2 * tw + 3 := fun k hk =>
      encodeBKState_seqLen_le tw W qCand (by rw [hqc_0] at hk; exact hk)
    have hws_rel : bkStateWords tw W + (2 * tw + 3) * (2 * tw + 3) + 16 < 2 ^ ws := by
      unfold bkCharScrWords at hws; dsimp only at hws; wr_omega
    have hi_stW_lt : i * stW0 < 2 ^ ws := by
      have h1 := hpS_end (by wr_omega)
      have h2 : (i + 1) * stW0 ≤ qs.length * stW0 := Nat.mul_le_mul_right stW0 (by wr_omega)
      have hst_pos : 0 < stW0 := by rw [← hstW_def]; unfold bkStateWords; wr_omega
      rw [Nat.add_mul, Nat.one_mul] at h2; wr_omega
    have hpSi_lt : pS + i * stW0 < 2 ^ ws := by
      have h1 := hpS_end (by wr_omega)
      have h2 : (i + 1) * stW0 ≤ qs.length * stW0 := Nat.mul_le_mul_right stW0 (by wr_omega)
      have hst_pos : 0 < stW0 := by rw [← hstW_def]; unfold bkStateWords; wr_omega
      rw [Nat.add_mul, Nat.one_mul] at h2; wr_omega
    have hsplit_S : Assn.list pS (encodeBKStateList tw W qs) =
        Assn.list pS (encodeBKStateList tw W (qs.take i)) *
        Assn.list (pS + i * stW0) (encodeBKState tw W qi) *
        Assn.list (pS + (i + 1) * stW0) (encodeBKStateList tw W (qs.drop (i + 1))) := by
      rw [← hstW_def]; exact assn_bkStateList_split pS tw W qs hhi
    have hsplit_scr : Assn.block pscr (bkCharScrWords tw W) =
        Assn.block pscr mi * Assn.block (pscr + mi) (M0 - mi) *
        Assn.block (pscr + M0) mi * Assn.block (pscr + M0 + mi) (M0 - mi) *
        Assn.block pseen mi * Assn.block (pseen + mi) (M0 - mi) *
        Assn.block (pseen + M0) (2 * tw + 3) *
        Assn.block pseq2 (2 * tw + 3) *
        Assn.block (pseq2 + S0) ((2 * tw + 3) * (2 * tw + 3)) := by
      have h := bkCharScr_split pscr tw W mi (by rw [hM0_def]; exact hmiM)
      rw [hM0_def] at h
      rw [hpseq2, hpseen, ← hS0_def]
      exact h
    have hmi_eq : (encodeBKState tw W qi).getD 0 0 = mi := hqi_0
    have hrel_le : Trel mi tw W ≤ Trel M0 tw W := hrel_mono mi M0 tw W hmiM
    sep_apply hsplit_S
    sep_apply hsplit_scr
    sep_step -- ok := relP(...)
    sep_apply hsplit_S.symm
    sep_apply hsplit_scr.symm
    sep_step -- if ok == 1
    · have hrel_yes : BufCharRel (encodeBKState tw W qi) (encodeBKState tw W qCand) tw W mode := by
        by_contra hno; rw [ite_eq_right hno] at hok; wr_omega
      have hex : ∃ q ∈ qs, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qCand) tw W mode :=
        ⟨qi, List.getElem_mem hhi, hrel_yes⟩
      sep_run
      rw [hqi_0]
      have h1 : (1 : ℤ) ≤ (qs.length : ℤ) - (i : ℤ) := by wr_omega
      have h2 : (0 : ℤ) ≤ (Trel M0 tw W : ℤ) + 34 := by positivity
      have hmul := Int.mul_le_mul_of_nonneg_right h1 h2
      zify at hrel_le; wr_linarith
    · have hrel_no : ¬ BufCharRel (encodeBKState tw W qi) (encodeBKState tw W qCand) tw W mode := by
        intro hyes; rw [ite_eq_left hyes] at hok; exact hcond hok
      sep_run
      · rw [hqi_0]; zify at hrel_le; push_cast; wr_linarith
      · intro j hj hj_len
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hinv_1 j hlt hj_len
        · exact hrel_no
  · have hnone : ¬ ∃ q ∈ qs, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qCand) tw W mode := by
      rintro ⟨q, hq_mem, hrel_q⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_mem
      exact hinv_1 j hj hj hrel_q
    sep_run

/-- Deduplicating insert into a flat state-set buffer: appends `qCand` iff no isomorphic
representative is already present in `qs`, returning the new length. -/
wram_def bkSetInsert (hasIsoP copySliceP : ℕ) (pS, len, pqCand, tw, W, pscr) {
  found := hasIsoP(pS, len, pqCand, tw, W, pscr)
  if found == 1 { return len }
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stW := 1 + M * (W + 2 * tw + 6)
  _r := copySliceP(pqCand, 0, pS + len * stW, 0, stW)
  return len + 1
}

noncomputable def bkSetInsertSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, List (BKState tw W) × BKState tw W × ℕ) where
  pre := fun ⟨tw, W, qs, qCand, cap⟩ args =>
    ⨆ (pS : ℕ) (pqCand : ℕ) (pscr : ℕ),
      ⌜args = [pS, qs.length, pqCand, tw, W, pscr] ∧
        qs.Pairwise (fun a b => ¬ BKCharIso a b) ∧
        bkMaxStates tw W ≤ cap ∧
        cap * bkStateWords tw W + bkCharScrWords tw W + 32 < 2 ^ ws⌝ *
        Assn.list pS (encodeBKStateList tw W qs) *
        Assn.block (pS + qs.length * bkStateWords tw W) ((cap - qs.length) * bkStateWords tw W) *
        Assn.list pqCand (encodeBKState tw W qCand) *
        Assn.block pscr (bkCharScrWords tw W)
  post := fun ⟨tw, W, qs, qCand, cap⟩ args newLen =>
    let qs' := if ∃ q ∈ qs, BKCharIso q qCand then qs else qs ++ [qCand]
    ⨆ (pS : ℕ) (pqCand : ℕ) (pscr : ℕ),
      ⌜args = [pS, qs.length, pqCand, tw, W, pscr] ∧ newLen = qs'.length ∧
        qs'.Pairwise (fun a b => ¬ BKCharIso a b)⌝ *
        Assn.list pS (encodeBKStateList tw W qs') *
        Assn.block (pS + qs'.length * bkStateWords tw W) ((cap - qs'.length) * bkStateWords tw W) *
        Assn.list pqCand (encodeBKState tw W qCand) *
        Assn.block pscr (bkCharScrWords tw W)

theorem bkSetInsert_meets {ws : ℕ} {prog : Program} {f hasIsoP copySliceP : ℕ}
    {Tiso : ℕ → ℕ → ℕ → ℕ} {Tcs : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkSetInsert hasIsoP copySliceP))
    (hiso : Meets ws prog hasIsoP ((bkSetRelSpec ws 0).withCost fun ⟨tw, W, qs, _⟩ _ =>
      Tiso tw W qs.length))
    (hcs : Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => Tcs x.2.2.2.2)) :
    Meets ws prog f ((bkSetInsertSpec ws).withCost fun ⟨tw, W, qs, _, _⟩ _ =>
      Tiso tw W qs.length + Tcs (bkStateWords tw W) + 80) := by
  sep_enter ⟨tw, W, qs, qCand, cap⟩ with hpw hcap hws
  have hqs_le_cap : qs.length ≤ cap := le_trans (pairwise_not_iso_length_le hpw) hcap
  have hst_pos : 0 < bkStateWords tw W := by unfold bkStateWords; wr_omega
  have hcap_pos : 1 ≤ cap := le_trans (bkMaxStates_pos tw W) hcap
  have hst_le_capst : bkStateWords tw W ≤ cap * bkStateWords tw W := Nat.le_mul_of_pos_left _ hcap_pos
  have hws_iso : bkStateWords tw W + bkCharScrWords tw W + 32 < 2 ^ ws := by wr_omega
  sep_step from ⟨tw, W, qs, qCand⟩ -- found := hasIsoP(...)
  have hiff : (∃ q ∈ qs, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qCand) tw W 0) ↔
      (∃ q ∈ qs, BKCharIso q qCand) := by
    constructor
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (bufCharRel_encodeBKState_iso_iff q qCand).mp h⟩
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (bufCharRel_encodeBKState_iso_iff q qCand).mpr h⟩
  sep_step -- if found == 1
  · have hhit : ∃ q ∈ qs, BKCharIso q qCand := by
      by_contra hno
      have hno' : ¬ ∃ q ∈ qs, BufCharRel (encodeBKState tw W q) (encodeBKState tw W qCand) tw W 0 :=
        fun h => hno (hiff.mp h)
      rw [ite_eq_right hno'] at hfound; wr_omega
    have hqs'_eq : (if ∃ q ∈ qs, BKCharIso q qCand then qs else qs ++ [qCand]) = qs :=
      ite_eq_left hhit
    sep_apply (show Assn.list pS (encodeBKStateList tw W qs) =
        Assn.list pS (encodeBKStateList tw W (if ∃ q ∈ qs, BKCharIso q qCand then qs else qs ++ [qCand])) from by
      rw [hqs'_eq])
    sep_apply (show Assn.block (pS + qs.length * bkStateWords tw W) ((cap - qs.length) * bkStateWords tw W) =
        Assn.block (pS + (if ∃ q ∈ qs, BKCharIso q qCand then qs else qs ++ [qCand]).length * bkStateWords tw W)
          ((cap - (if ∃ q ∈ qs, BKCharIso q qCand then qs else qs ++ [qCand]).length) * bkStateWords tw W) from by
      rw [hqs'_eq])
    sep_run
    simp only [hqs'_eq]; exact hpw
  · have hmiss : ¬ ∃ q ∈ qs, BKCharIso q qCand := by
      intro hhit
      have hhit' := hiff.mpr hhit
      rw [ite_eq_left hhit'] at hfound; exact hcond hfound
    have hpw' : (qs ++ [qCand]).Pairwise (fun a b => ¬ BKCharIso a b) := by
      rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; intro h; exact hmiss ⟨a, ha, h⟩⟩
    have hlen_succ_le : qs.length + 1 ≤ cap := by
      have := pairwise_not_iso_length_le hpw'
      simp only [List.length_append, List.length_singleton] at this
      wr_omega
    have hqs'_eq : (if ∃ q ∈ qs, BKCharIso q qCand then qs else qs ++ [qCand]) = qs ++ [qCand] :=
      ite_eq_right hmiss
    -- Extract `pS + qs.length * stW + stW ≤ 2 ^ ws` from the remaining block!
    have hsplit_blk : Assn.block (pS + qs.length * bkStateWords tw W) ((cap - qs.length) * bkStateWords tw W) =
        Assn.block (pS + qs.length * bkStateWords tw W) (bkStateWords tw W) *
        Assn.block (pS + (qs.length + 1) * bkStateWords tw W) ((cap - (qs.length + 1)) * bkStateWords tw W) := by
      have h1 : (cap - qs.length) * bkStateWords tw W =
          bkStateWords tw W + (cap - (qs.length + 1)) * bkStateWords tw W := by
        rw [show cap - qs.length = 1 + (cap - (qs.length + 1)) by wr_omega, Nat.add_mul, Nat.one_mul]
      rw [h1, Assn.block_add]; congr 2; rw [Nat.add_mul, Nat.one_mul]; wr_omega
    sep_apply hsplit_blk
    sep_apply (show Assn.block (pS + qs.length * bkStateWords tw W) (bkStateWords tw W) =
      ⨆ initD : List ℕ, ⌜initD.length = bkStateWords tw W⌝ *
        Assn.list (pS + qs.length * bkStateWords tw W) initD from rfl)
    sep_words
    have hpS_slot_lt : pS + qs.length * bkStateWords tw W < 2 ^ ws := by
      have hpos : 0 < initD.length := by rw [h]; exact hst_pos
      have := hwords (List.ne_nil_of_length_pos hpos)
      wr_omega
    have hqs_stW_lt : qs.length * bkStateWords tw W < 2 ^ ws := by wr_omega
    have hqs_succ_lt : qs.length + 1 < 2 ^ ws := by
      have : qs.length + 1 ≤ (qs.length + 1) * bkStateWords tw W := Nat.le_mul_of_pos_right _ hst_pos
      have : (qs.length + 1) * bkStateWords tw W ≤ cap * bkStateWords tw W :=
        Nat.mul_le_mul_right _ hlen_succ_le
      wr_omega
    generalize hM0_def : bkMaxNodes W = M0
    generalize hstW_def : bkStateWords tw W = stW0
    have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by
      rw [← hM0_def]; unfold bkMaxNodes; ring
    have hstW_eq : 1 + M0 * (W + 2 * tw + 6) = stW0 := by
      rw [← hM0_def, ← hstW_def]; unfold bkStateWords bkNodeWords; wr_omega
    have hM_le_stW : M0 ≤ stW0 := by rw [← hM0_def, ← hstW_def]; exact bkMaxNodes_le_stateWords tw W
    have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
    have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_nlinarith
    have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
    have hnw_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
    have hMstride_lt : M0 * (W + 2 * tw + 6) < 2 ^ ws := by wr_omega
    sep_step -- skip
    sep_step; rw [hM_eq] at hM; subst M
    sep_step; rw [hstW_eq] at hstW; subst stW
    have hqc_len : (encodeBKState tw W qCand).length = stW0 := by
      rw [← hstW_def]; exact encodeBKState_length tw W qCand
    have hinitD_len : initD.length = stW0 := by rw [h, hstW_def]
    sep_step -- copySliceP(...)
    have hcopied : initD.take 0 ++ (((encodeBKState tw W qCand).drop 0).take stW0 ++ initD.drop (0 + stW0)) =
        encodeBKState tw W qCand := by
      simp [List.take_of_length_le (le_of_eq hqc_len), List.drop_eq_nil_of_le (le_of_eq hinitD_len)]
    have hmerge : Assn.list pS (encodeBKStateList tw W qs) *
        Assn.list (pS + qs.length * stW0) (initD.take 0 ++ (((encodeBKState tw W qCand).drop 0).take stW0 ++ initD.drop (0 + stW0))) =
        Assn.list pS (encodeBKStateList tw W (qs ++ [qCand])) := by
      rw [hcopied, encodeBKStateList_append, encodeBKStateList_singleton, Assn.list_append,
        encodeBKStateList_length, hstW_def]
    sep_apply hmerge
    sep_apply (show Assn.list pS (encodeBKStateList tw W (qs ++ [qCand])) =
        Assn.list pS (encodeBKStateList tw W (if ∃ q ∈ qs, BKCharIso q qCand then qs else qs ++ [qCand])) from by
      rw [hqs'_eq])
    sep_apply (show Assn.block (pS + (qs.length + 1) * stW0) ((cap - (qs.length + 1)) * stW0) =
        Assn.block (pS + (if ∃ q ∈ qs, BKCharIso q qCand then qs else qs ++ [qCand]).length * bkStateWords tw W)
          ((cap - (if ∃ q ∈ qs, BKCharIso q qCand then qs else qs ++ [qCand]).length) * bkStateWords tw W) from by
      rw [hqs'_eq, hstW_def]; simp)
    rw [← hstW_def]
    sep_run
    simp only [hqs'_eq]; exact hpw'

/-- Deterministic acceptance test for `bkAutomatonDet tw W`: returns `1` iff some entry in the
state-set buffer has `m = 0` (`emptyBKState tw W`). -/
wram_def bkAccept (pS, len, tw, W) {
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stW := 1 + M * (W + 2 * tw + 6)
  for i in 0 .. len {
    if mem[pS + i * stW] == 0 { return 1 }
  }
  return 0
}

noncomputable def bkAcceptSpec (ws : ℕ) :
    Spec (Σ tw W : ℕ, List (BKState tw W) × Finset (BKState tw W)) where
  pre := fun ⟨tw, W, qs, S⟩ args =>
    ⨆ pS : ℕ,
      ⌜args = [pS, qs.length, tw, W] ∧ BKStateSetRep qs S ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pS (encodeBKStateList tw W qs)
  post := fun ⟨tw, W, qs, S⟩ args r =>
    ⨆ pS : ℕ,
      ⌜args = [pS, qs.length, tw, W] ∧
        r = if (bkAutomatonDet tw W).accept S then 1 else 0⌝ *
        Assn.list pS (encodeBKStateList tw W qs)

theorem bkAccept_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkAccept) :
    Meets ws prog f ((bkAcceptSpec ws).withCost fun ⟨_, _, qs, _⟩ _ => 30 * qs.length + 50) := by
  sep_enter ⟨tw, W, qs, S⟩ with hrep hws
  sep_words
  generalize hM0_def : bkMaxNodes W = M0
  generalize hstW_def : bkStateWords tw W = stW0
  have hM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = M0 := by
    rw [← hM0_def]; unfold bkMaxNodes; ring
  have hstW_eq : 1 + M0 * (W + 2 * tw + 6) = stW0 := by
    rw [← hM0_def, ← hstW_def]; unfold bkStateWords bkNodeWords; wr_omega
  have hM_le_stW : M0 ≤ stW0 := by rw [← hM0_def, ← hstW_def]; exact bkMaxNodes_le_stateWords tw W
  have h2W2_lt : 2 * (W + 1) * (W + 1) < 2 ^ ws := by wr_omega
  have h2W_lt : 2 * (W + 1) < 2 ^ ws := by wr_nlinarith
  have h7W_lt : 7 * (W + 1) < 2 ^ ws := by wr_omega
  have hnw_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hMstride_lt : M0 * (W + 2 * tw + 6) < 2 ^ ws := by wr_omega
  have hstW_pos : 0 < stW0 := by rw [← hstW_def]; unfold bkStateWords; wr_omega
  have hlen_flat : (encodeBKStateList tw W qs).length = qs.length * stW0 := by
    rw [encodeBKStateList_length, hstW_def]
  sep_step; rw [hM_eq] at hM; subst M
  sep_step; rw [hstW_eq] at hstW; subst stW
  sep_for (fun i =>
    ⟨[pS, qs.length, tw, W, M0, stW0, i],
     i ≤ qs.length ∧ ∀ j < i, ∀ hj : j < qs.length, (qs[j]'hj).1.1 ≠ 0,
     18 * (qs.length - i) + 6,
     [Assn.list pS (encodeBKStateList tw W qs)]⟩)
  · have hidx_lt : i * stW0 < (encodeBKStateList tw W qs).length := by
      rw [hlen_flat]
      have h1 : (i + 1) * stW0 ≤ qs.length * stW0 := Nat.mul_le_mul_right stW0 (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hget_eq : (encodeBKStateList tw W qs)[i * stW0]'hidx_lt = (qs[i]'hhi).1.1 := by
      have hq : qs = qs.take i ++ [qs[i]'hhi] ++ qs.drop (i + 1) := by
        rw [List.append_assoc, List.cons_append, List.nil_append, ← List.drop_eq_getElem_cons hhi,
          List.take_append_drop]
      have hlen1 : (encodeBKStateList tw W (qs.take i)).length = i * stW0 := by
        rw [encodeBKStateList_length, List.length_take_of_le (by wr_omega), hstW_def]
      have hlen2 : 0 < (encodeBKState tw W (qs[i]'hhi)).length := by
        rw [encodeBKState_length, hstW_def]; exact hstW_pos
      have hflat_eq : encodeBKStateList tw W qs =
          encodeBKStateList tw W (qs.take i) ++ encodeBKState tw W (qs[i]'hhi) ++
          encodeBKStateList tw W (qs.drop (i + 1)) := by
        conv_lhs => rw [hq]
        rw [encodeBKStateList_append, encodeBKStateList_append, encodeBKStateList_singleton]
      have h1 : (encodeBKStateList tw W qs)[i * stW0]'hidx_lt =
          (encodeBKStateList tw W (qs.take i) ++ encodeBKState tw W (qs[i]'hhi) ++
            encodeBKStateList tw W (qs.drop (i + 1)))[i * stW0]'(hflat_eq ▸ hidx_lt) := by
        congr 1
      rw [h1, List.getElem_append_left (by simp [hlen1]; wr_omega),
        List.getElem_append_right (by rw [hlen1])]
      simp only [hlen1, Nat.sub_self]
      exact encodeBKState_getElem_zero tw W (qs[i]'hhi)
    sep_step -- if mem[pS + i * stW] == 0
    · have hacc : (bkAutomatonDet tw W).accept S :=
        (bkStateSetRep_accept_iff hrep).mpr ⟨qs[i]'hhi, List.getElem_mem hhi, hget_eq ▸ hcond⟩
      sep_run
    · have hne0 : (qs[i]'hhi).1.1 ≠ 0 := by rw [← hget_eq]; exact hcond
      sep_run
      intro j hj hj_len
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hinv_1 j hlt hj_len
      · exact hne0
  · have hno : ¬ (bkAutomatonDet tw W).accept S := by
      rw [bkStateSetRep_accept_iff hrep]
      rintro ⟨q, hq_mem, h0⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_mem
      exact hinv_1 j hj hj h0
    sep_run

end WramBKSetOps

/-! ## Section 3: Odometer Bound Tables and In-Place Sequence Loading -/

section WramBKOdo

/-- Per-node odometer radix list of length `bkNodeWords tw W` for size `m` and boundary size `b`:
`[m + 1]` for `parent`, `2` for `alpha[k]` (`k < b`) and `1` for `k ≥ b`, `2 * tw + 4` for
`seqLen`, and `tw + 2` for each of the `2 * tw + 3` sequence words. -/
def bkNodeOdoBounds (tw W b m : ℕ) : List ℕ :=
  (List.range (bkNodeWords tw W)).map fun off =>
    if off = 0 then m + 1
    else if off ≤ W + 1 then (if off - 1 < b then 2 else 1)
    else if off = W + 2 then 2 * tw + 4
    else tw + 2

/-- Full odometer radix list of length `m * bkNodeWords tw W` for enumerating all candidate
`BKState tw W` of size `m`. -/
def bkOdoBounds (tw W b m : ℕ) : List ℕ :=
  (List.range m).flatMap fun _ => bkNodeOdoBounds tw W b m

lemma bkNodeOdoBounds_length (tw W b m : ℕ) :
    (bkNodeOdoBounds tw W b m).length = bkNodeWords tw W := by
  simp [bkNodeOdoBounds]

lemma bkOdoBounds_length (tw W b m : ℕ) :
    (bkOdoBounds tw W b m).length = m * bkNodeWords tw W := by
  unfold bkOdoBounds
  rw [List.length_flatMap]
  have : ∀ k : ℕ, ((List.range k).map fun _ => (bkNodeOdoBounds tw W b m).length).sum =
      k * bkNodeWords tw W := by
    intro k; induction k with
    | zero => simp
    | succ k' ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [bkNodeOdoBounds_length]; ring
  exact this m

lemma bkNodeOdoBounds_pos (tw W b m : ℕ) : ∀ x ∈ bkNodeOdoBounds tw W b m, 0 < x := by
  intro x hx; simp only [bkNodeOdoBounds, List.mem_map] at hx
  rcases hx with ⟨off, _, rfl⟩; split_ifs <;> wr_omega

lemma bkOdoBounds_pos (tw W b m : ℕ) : ∀ x ∈ bkOdoBounds tw W b m, 0 < x := by
  intro x hx; simp only [bkOdoBounds, List.mem_flatMap] at hx
  rcases hx with ⟨_, _, hx'⟩; exact bkNodeOdoBounds_pos tw W b m x hx'

lemma bkNodeOdoBounds_prod_le (tw W b m : ℕ) :
    (bkNodeOdoBounds tw W b m).prod ≤
      (m + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3) := by
  unfold bkNodeOdoBounds bkNodeWords
  wr_set f : ℕ → ℕ := fun off =>
    if off = 0 then m + 1
    else if off ≤ W + 1 then (if off - 1 < b then 2 else 1)
    else if off = W + 2 then 2 * tw + 4
    else tw + 2
  have hsplit : List.range (W + 2 * tw + 6) =
      [0] ++ (List.range (W + 1)).map (· + 1) ++ [W + 2] ++
        (List.range (2 * tw + 3)).map (· + (W + 3)) := by
    apply List.ext_getElem
    · simp; wr_omega
    · intro k hk1 hk2
      rw [List.getElem_range]
      by_cases h0 : k = 0
      · subst h0; simp
      · by_cases h1 : k ≤ W + 1
        · rw [List.getElem_append_left (by simp [List.length_append]; wr_omega),
            List.getElem_append_left (by simp [List.length_append]; wr_omega),
            List.getElem_append_right (by simp; wr_omega)]
          simp; wr_omega
        · by_cases h2 : k = W + 2
          · subst h2
            rw [List.getElem_append_left (by simp [List.length_append]),
              List.getElem_append_right (by simp [List.length_append])]
            simp
          · rw [List.getElem_append_right (by simp [List.length_append]; wr_omega)]
            simp; wr_omega
  change ((List.range (W + 2 * tw + 6)).map f).prod ≤ _
  rw [hsplit]
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.map_map]
  have hf0 : f 0 = m + 1 := by simp [f]
  have hfW2 : f (W + 2) = 2 * tw + 4 := by
    have h1 : ¬ W + 2 = 0 := by wr_omega
    have h2 : ¬ W + 2 ≤ W + 1 := by wr_omega
    simp [f, h1, h2]
  have hA : ((List.range (W + 1)).map (f ∘ (· + 1))).prod ≤ 2 ^ (W + 1) := by
    have hle : ∀ n : ℕ, n ≤ W + 1 → ((List.range n).map (f ∘ (· + 1))).prod ≤ 2 ^ n := by
      intro n hn; induction n with
      | zero => simp
      | succ n' ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, pow_succ]
        have h1 : (f ∘ (· + 1)) n' ≤ 2 := by
          have ha : ¬ n' + 1 = 0 := by wr_omega
          have hb : n' + 1 ≤ W + 1 := by wr_omega
          simp only [Function.comp_apply, f, ha, hb, ↓reduceIte]; split_ifs <;> wr_omega
        exact Nat.mul_le_mul (ih (by wr_omega)) h1
    exact hle (W + 1) le_rfl
  have hC : ((List.range (2 * tw + 3)).map (f ∘ (· + (W + 3)))).prod = (tw + 2) ^ (2 * tw + 3) := by
    have hconst : ∀ n : ℕ, ((List.range n).map (f ∘ (· + (W + 3)))).prod = (tw + 2) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n' ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ih, pow_succ]
        congr 1
        have ha : ¬ n' + (W + 3) = 0 := by wr_omega
        have hb : ¬ n' + (W + 3) ≤ W + 1 := by wr_omega
        have hc : ¬ n' + (W + 3) = W + 2 := by wr_omega
        simp only [Function.comp_apply, f, ha, hb, hc, ↓reduceIte]
    exact hconst (2 * tw + 3)
  rw [hf0, hfW2, hC]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA))

lemma bkOdoBounds_prod_le (tw W b m : ℕ) :
    (bkOdoBounds tw W b m).prod ≤
      ((m + 1) * 2 ^ (W + 1) * (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ m := by
  unfold bkOdoBounds
  have h : ∀ k : ℕ, ((List.range k).flatMap fun _ => bkNodeOdoBounds tw W b m).prod =
      (bkNodeOdoBounds tw W b m).prod ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k' ih =>
      rw [List.range_succ, List.flatMap_append, List.prod_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, pow_succ]
  rw [h]
  exact Nat.pow_le_pow_left (bkNodeOdoBounds_prod_le tw W b m) m

/-- Active node-word prefix of `encodeBKState tw W q`: the first `q.1.1 * bkNodeWords tw W` words
after the leading size word. -/
noncomputable def bkActiveSlice (tw W : ℕ) (q : BKState tw W) : List ℕ :=
  ((encodeBKState tw W q).drop 1).take (q.1.1 * bkNodeWords tw W)

/-- Reassemble a full `bkStateWords tw W`-word buffer from size `m`, active slice `xs` of length
`m * bkNodeWords tw W`, and zero tail. -/
def bkBufOfActive (tw W m : ℕ) (xs : List ℕ) : List ℕ :=
  [m] ++ xs ++ List.replicate ((bkMaxNodes W - m) * bkNodeWords tw W) 0

lemma bkBufOfActive_length (tw W m : ℕ) {xs : List ℕ}
    (hm : m ≤ bkMaxNodes W) (hxs : xs.length = m * bkNodeWords tw W) :
    (bkBufOfActive tw W m xs).length = bkStateWords tw W := by
  unfold bkBufOfActive bkStateWords
  simp only [List.length_append, List.length_singleton, List.length_replicate, hxs]
  rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hm]

lemma bkBufOfActive_getD_zero (tw W m : ℕ) (xs : List ℕ) :
    (bkBufOfActive tw W m xs).getD 0 0 = m := by
  simp [bkBufOfActive]

/-- Every valid `q : BKState tw W` with `q.1.1 = m` has its active slice `OdoValid` under
`bkOdoBounds tw W b m` and reconstructs `encodeBKState tw W q` via `bkBufOfActive`. -/
theorem encodeBKState_active_odoValid {tw W b : ℕ} {q : BKState tw W} (hq : q.IsValid b) :
    OdoValid (bkActiveSlice tw W q) (bkOdoBounds tw W b q.1.1) ∧
    bkBufOfActive tw W q.1.1 (bkActiveSlice tw W q) = encodeBKState tw W q := by
  have hmM : q.1.1 ≤ bkMaxNodes W := Nat.lt_succ_iff.mp q.1.2
  have hlen_st : (encodeBKState tw W q).length = 1 + bkMaxNodes W * bkNodeWords tw W :=
    encodeBKState_length tw W q
  have hlen_act : (bkActiveSlice tw W q).length = q.1.1 * bkNodeWords tw W := by
    unfold bkActiveSlice
    rw [List.length_take, List.length_drop, hlen_st]
    have := Nat.mul_le_mul_right (bkNodeWords tw W) hmM
    wr_omega
  have hrecon : bkBufOfActive tw W q.1.1 (bkActiveSlice tw W q) = encodeBKState tw W q := by
    apply List.ext_getElem (by rw [bkBufOfActive_length tw W q.1.1 hmM hlen_act, encodeBKState_length])
    intro idx h1 h2
    by_cases h0 : idx = 0
    · subst h0
      simp only [bkBufOfActive, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_zero]
      exact (encodeBKState_getElem_zero tw W q).symm
    · have hnw_pos : 0 < bkNodeWords tw W := by unfold bkNodeWords; wr_omega
      by_cases hlt : idx < 1 + q.1.1 * bkNodeWords tw W
      · have h1' : idx < (([q.1.1] ++ bkActiveSlice tw W q) ++ List.replicate ((bkMaxNodes W - q.1.1) * bkNodeWords tw W) 0).length := h1
        have hstep : (bkBufOfActive tw W q.1.1 (bkActiveSlice tw W q))[idx]'h1 =
            (([q.1.1] ++ bkActiveSlice tw W q) ++ List.replicate ((bkMaxNodes W - q.1.1) * bkNodeWords tw W) 0)[idx]'h1' := rfl
        refine Eq.trans hstep ?_
        rw [List.getElem_append_left (by simp [hlen_act]; wr_omega),
          List.getElem_append_right (by simp; wr_omega)]
        simp only [List.length_singleton, bkActiveSlice, List.getElem_take, List.getElem_drop]
        congr 1; wr_omega
      · have hiM : (idx - 1) / bkNodeWords tw W < bkMaxNodes W := by
          rw [encodeBKState_length] at h2; unfold bkStateWords at h2
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; wr_omega)
        have him : q.1.1 ≤ (idx - 1) / bkNodeWords tw W := by
          have hdm := Nat.div_add_mod (idx - 1) (bkNodeWords tw W)
          have hmod := Nat.mod_lt (idx - 1) hnw_pos
          by_contra hlt'; push Not at hlt'
          have hmul : ((idx - 1) / bkNodeWords tw W + 1) * bkNodeWords tw W ≤ q.1.1 * bkNodeWords tw W :=
            Nat.mul_le_mul_right _ (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          rw [Nat.mul_comm] at hdm; wr_omega
        have hidx_eq : idx = 1 + ((idx - 1) / bkNodeWords tw W) * bkNodeWords tw W + (idx - 1) % bkNodeWords tw W := by
          have := Nat.div_add_mod (idx - 1) (bkNodeWords tw W)
          rw [Nat.mul_comm] at this; wr_omega
        have h1' : idx < (([q.1.1] ++ bkActiveSlice tw W q) ++ List.replicate ((bkMaxNodes W - q.1.1) * bkNodeWords tw W) 0).length := h1
        have hstep : (bkBufOfActive tw W q.1.1 (bkActiveSlice tw W q))[idx]'h1 =
            (([q.1.1] ++ bkActiveSlice tw W q) ++ List.replicate ((bkMaxNodes W - q.1.1) * bkNodeWords tw W) 0)[idx]'h1' := rfl
        refine Eq.trans hstep ?_
        rw [List.getElem_append_right (by simp [hlen_act]; wr_omega), List.getElem_replicate]
        have hzero : (encodeBKState tw W q)[idx]'h2 = 0 := by
          have hzt := encodeBKState_zeroTail tw W q
          rw [← List.getD_eq_getElem _ _ h2, hidx_eq]
          have := hzt.2 ((idx - 1) / bkNodeWords tw W) hiM (by rw [encodeBKState_getD_zero]; exact him)
            ((idx - 1) % bkNodeWords tw W) (Nat.mod_lt _ hnw_pos)
          exact this
        exact hzero.symm
  refine ⟨⟨by rw [hlen_act, bkOdoBounds_length], fun k hk => ?_⟩, hrecon⟩
  rw [hlen_act] at hk
  have hnw_pos : 0 < bkNodeWords tw W := by unfold bkNodeWords; wr_omega
  generalize hi_def : k / bkNodeWords tw W = i
  generalize hoff_def : k % bkNodeWords tw W = off
  have hi : i < q.1.1 := by rw [← hi_def]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
  have hoff : off < bkNodeWords tw W := by rw [← hoff_def]; exact Nat.mod_lt k hnw_pos
  have hk_eq : k = i * bkNodeWords tw W + off := by
    have := Nat.div_add_mod k (bkNodeWords tw W); rw [hi_def, hoff_def, Nat.mul_comm] at this; wr_omega
  have hiM : i < bkMaxNodes W := lt_of_lt_of_le hi hmM
  have hend_i := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
  have hval : (bkActiveSlice tw W q)[k]'(by rw [hlen_act]; exact hk) =
      (encodeBKState tw W q)[1 + i * bkNodeWords tw W + off]'(by
        rw [encodeBKState_length]; wr_omega) := by
    unfold bkActiveSlice; rw [List.getElem_take, List.getElem_drop]; congr 1; wr_omega
  have hbnd : (bkOdoBounds tw W b q.1.1)[k]'(by rw [bkOdoBounds_length]; exact hk) =
      (bkNodeOdoBounds tw W b q.1.1)[off]'(by rw [bkNodeOdoBounds_length]; exact hoff) := by
    unfold bkOdoBounds
    have hfm : ∀ (n : ℕ) (hin : i < n),
        ((List.range n).flatMap fun _ => bkNodeOdoBounds tw W b q.1.1)[i * bkNodeWords tw W + off]'(by
          have hlen_n : ((List.range n).flatMap fun _ => bkNodeOdoBounds tw W b q.1.1).length = n * bkNodeWords tw W := by
            clear hin
            induction n with
            | zero => simp
            | succ n' ih' =>
              rw [List.range_succ, List.flatMap_append, List.length_append, ih',
                List.flatMap_cons, List.flatMap_nil, List.append_nil, bkNodeOdoBounds_length]; ring
          rw [hlen_n]
          have : (i + 1) * bkNodeWords tw W ≤ n * bkNodeWords tw W := Nat.mul_le_mul_right _ (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
        (bkNodeOdoBounds tw W b q.1.1)[off]'(by rw [bkNodeOdoBounds_length]; exact hoff) := by
      intro n; induction n with
      | zero => intro h0; wr_omega
      | succ n' ih' =>
        intro hin
        have hlen_n' : ((List.range n').flatMap fun _ => bkNodeOdoBounds tw W b q.1.1).length = n' * bkNodeWords tw W := by
          clear ih' hin
          induction n' with
          | zero => simp
          | succ r ihr =>
            rw [List.range_succ, List.flatMap_append, List.length_append, ihr,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, bkNodeOdoBounds_length]; ring
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases hlt : i < n'
        · rw [List.getElem_append_left (by
            rw [hlen_n']
            have : (i + 1) * bkNodeWords tw W ≤ n' * bkNodeWords tw W := Nat.mul_le_mul_right _ (by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at this; wr_omega)]
          exact ih' hlt
        · have heq : i = n' := by wr_omega
          subst heq
          rw [List.getElem_append_right (by rw [hlen_n']; wr_omega)]
          simp [hlen_n']
    have h := hfm q.1.1 hi
    convert h using 2
  rw [hval, hbnd]
  simp only [bkNodeOdoBounds, List.getElem_map, List.getElem_range]
  have hb0 : b ≠ 0 := by
    intro hb0'; have h2 := hq.2; simp only [hb0', ↓reduceDIte] at h2; wr_omega
  have hq2 := hq.2; simp only [hb0, ↓reduceDIte] at hq2
  have hq_node := hq2.choose_spec.choose_spec.1 ⟨i, hi⟩
  by_cases h0 : off = 0
  · subst h0; simp only [Nat.add_zero, ↓reduceIte]
    rw [encodeBKState_getElem_par tw W q hi]
    cases q.2.parent ⟨i, hi⟩ with
    | none => simp
    | some p => simp
  · simp only [h0, ↓reduceIte]
    by_cases h1 : off ≤ W + 1
    · simp only [h1, ↓reduceIte]
      have hk_W : off - 1 < W + 1 := by wr_omega
      have ha_eq : (encodeBKState tw W q)[1 + i * bkNodeWords tw W + off]'(by rw [encodeBKState_length]; wr_omega) =
          if ⟨off - 1, hk_W⟩ ∈ q.2.alpha ⟨i, hi⟩ then 1 else 0 := by
        have := encodeBKState_getElem_alpha tw W q hi hk_W
        convert this using 2; wr_omega
      rw [ha_eq]
      split_ifs with hmem hltb hltb
      · wr_omega
      · exfalso; have hlt_b := hq_node.1 ⟨off - 1, hk_W⟩ hmem; dsimp only at hlt_b; wr_omega
      · wr_omega
      · wr_omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : off = W + 2
      · subst h2; simp only [↓reduceIte]
        have hl_eq : (encodeBKState tw W q)[1 + i * bkNodeWords tw W + (W + 2)]'(by rw [encodeBKState_length]; wr_omega) =
            (q.2.seq ⟨i, hi⟩).1.length := by
          have := encodeBKState_getElem_seqLen tw W q hi
          convert this using 2
        rw [hl_eq]
        have := (mem_bkTypicalSeq_iff.mp (q.2.seq ⟨i, hi⟩).2).2.1; wr_omega
      · simp only [h2, ↓reduceIte]
        have hj : off - (W + 3) < 2 * tw + 3 := by unfold bkNodeWords at hoff; wr_omega
        have hs_eq : (encodeBKState tw W q)[1 + i * bkNodeWords tw W + off]'(by rw [encodeBKState_length]; wr_omega) =
            (q.2.seq ⟨i, hi⟩).1.getD (off - (W + 3)) 0 := by
          have := encodeBKState_getElem_seq tw W q hi hj
          convert this using 2; wr_omega
        rw [hs_eq]
        by_cases hjlen : off - (W + 3) < (q.2.seq ⟨i, hi⟩).1.length
        · rw [List.getD_eq_getElem _ _ hjlen]
          have := hq_node.2.2 _ (List.getElem_mem hjlen); wr_omega
        · rw [List.getD_eq_default _ _ (by wr_omega)]; wr_omega

/-- 1-loop writer filling one node's odometer radices `bkNodeOdoBounds tw W b m` at `pnode`. -/
wram_def bkFillNodeBounds (pnode, tw, W, b, m) {
  stride := W + 2 * tw + 6
  for off in 0 .. stride {
    v := tw + 2
    if off == 0 {
      v := m + 1
    } else {
      if off < W + 2 {
        if off < b + 1 {
          v := 2
        } else {
          v := 1
        }
      } else {
        if off == W + 2 {
          v := 2 * tw + 4
        }
      }
    }
    mem[pnode + off] := v
    v := 0
  }
  return 0
}

def bkFillNodeBoundsSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (tw, W, b, m) args =>
    ⨆ pnode : ℕ,
      ⌜args = [pnode, tw, W, b, m] ∧ m ≤ bkMaxNodes W ∧ b ≤ W + 1 ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.block pnode (bkNodeWords tw W)
  post := fun (tw, W, b, m) args r =>
    ⨆ pnode : ℕ,
      ⌜args = [pnode, tw, W, b, m] ∧ r = 0⌝ *
        Assn.list pnode (bkNodeOdoBounds tw W b m)

theorem bkFillNodeBounds_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkFillNodeBounds) :
    Meets ws prog f ((bkFillNodeBoundsSpec ws).withCost fun (tw, W, _, _) _ =>
      60 * bkNodeWords tw W + 40) := by
  sep_enter ⟨tw, W, b, m⟩ with hmM hbW hws
  sep_apply (show Assn.block pnode (bkNodeWords tw W) =
    ⨆ init : List ℕ, ⌜init.length = bkNodeWords tw W⌝ * Assn.list pnode init from rfl)
  sep_words
  have hnw_lt : bkNodeWords tw W < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hm_lt : m + 1 < 2 ^ ws := by have := bkMaxNodes_le_stateWords tw W; wr_omega
  have hW2_lt : W + 2 < 2 ^ ws := by unfold bkNodeWords at hnw_lt; wr_omega
  have hb1_lt : b + 1 < 2 ^ ws := by wr_omega
  have h2tw4_lt : 2 * tw + 4 < 2 ^ ws := by unfold bkNodeWords at hnw_lt; wr_omega
  have htw2_lt : tw + 2 < 2 ^ ws := by wr_omega
  generalize hNW_def : bkNodeWords tw W = NW
  have hNW_eq : W + 2 * tw + 6 = NW := by rw [← hNW_def]; unfold bkNodeWords; wr_omega
  sep_step; rw [hNW_eq] at hstride; subst stride
  sep_apply (show Assn.list pnode init =
    Assn.list pnode ((bkNodeOdoBounds tw W b m).take 0) * Assn.list (pnode + 0) (init.drop 0) from by simp)
  sep_for (fun off (v0 : ℕ) =>
    ⟨[pnode, tw, W, b, m, NW, off, v0],
     off ≤ NW,
     48 * (NW - off) + 6,
     [Assn.list pnode ((bkNodeOdoBounds tw W b m).take off),
      Assn.list (pnode + off) (init.drop off)]⟩) with v0
  · have hoff_lt : off < init.length := by wr_omega
    have hdrop : init.drop off = init[off]'hoff_lt :: init.drop (off + 1) :=
      List.drop_eq_getElem_cons hoff_lt
    have htake_eq : ∀ val : ℕ,
        val = (if off = 0 then m + 1
          else if off ≤ W + 1 then (if off - 1 < b then 2 else 1)
          else if off = W + 2 then 2 * tw + 4 else tw + 2) →
        Assn.list pnode ((bkNodeOdoBounds tw W b m).take off) * ((pnode + off) ↦ val) =
          Assn.list pnode ((bkNodeOdoBounds tw W b m).take (off + 1)) := fun val hval => by
      have hlen_t : ((bkNodeOdoBounds tw W b m).take off).length = off :=
        List.length_take_of_le (by rw [bkNodeOdoBounds_length, hNW_def]; wr_omega)
      rw [← Assn.list_singleton, show pnode + off = pnode + ((bkNodeOdoBounds tw W b m).take off).length by rw [hlen_t],
        ← Assn.list_append]
      congr 1
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [bkNodeOdoBounds_length, hNW_def]; exact hhi)]
      simp only [Option.toList_some, bkNodeOdoBounds, List.getElem_map, List.getElem_range, hval]
    sep_apply (show Assn.list (pnode + off) (init.drop off) =
      ((pnode + off) ↦ (init[off]'hoff_lt)) * Assn.list (pnode + (off + 1)) (init.drop (off + 1)) from by
        rw [hdrop, Assn.list_cons, Nat.add_assoc])
    sep_step -- v := tw + 2
    sep_step -- if off == 0
    · sep_step; sep_step; sep_apply (htake_eq (m + 1) (by simp [hcond])); sep_run
    · sep_step -- if off < W + 2
      · sep_step -- if off < b + 1
        · sep_step; sep_step; sep_apply (htake_eq 2 (by split_ifs <;> wr_omega)); sep_run
        · sep_step; sep_step; sep_apply (htake_eq 1 (by split_ifs <;> wr_omega)); sep_run
      · sep_step -- if off == W + 2
        · sep_step; sep_step; sep_apply (htake_eq (2 * tw + 4) (by split_ifs <;> wr_omega)); sep_run
        · sep_step; sep_step; sep_apply (htake_eq (tw + 2) (by split_ifs <;> wr_omega)); sep_run
  · sep_apply (show Assn.list pnode ((bkNodeOdoBounds tw W b m).take NW) *
      Assn.list (pnode + NW) (init.drop NW) = Assn.list pnode (bkNodeOdoBounds tw W b m) from by
        rw [List.take_of_length_le (by rw [bkNodeOdoBounds_length, hNW_def]),
          List.drop_eq_nil_of_le (by wr_omega), Assn.list_nil, mul_one])
    sep_run

/-- 1-loop writer filling `bkOdoBounds tw W b m` (length `m * bkNodeWords tw W`) into `pbounds`. -/
wram_def bkFillOdoBounds (nodeBP : ℕ) (pbounds, tw, W, b, m) {
  stride := W + 2 * tw + 6
  for i in 0 .. m {
    _r := nodeBP(pbounds + i * stride, tw, W, b, m)
    _r := 0
  }
  return 0
}

def bkFillOdoBoundsSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (tw, W, b, m) args =>
    ⨆ pbounds : ℕ,
      ⌜args = [pbounds, tw, W, b, m] ∧ m ≤ bkMaxNodes W ∧ b ≤ W + 1 ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.block pbounds (m * bkNodeWords tw W)
  post := fun (tw, W, b, m) args r =>
    ⨆ pbounds : ℕ,
      ⌜args = [pbounds, tw, W, b, m] ∧ r = 0⌝ *
        Assn.list pbounds (bkOdoBounds tw W b m)

theorem bkFillOdoBounds_meets {ws : ℕ} {prog : Program} {f nodeBP : ℕ} {Tnb : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkFillOdoBounds nodeBP))
    (hnb : Meets ws prog nodeBP ((bkFillNodeBoundsSpec ws).withCost fun (tw, W, _, _) _ => Tnb tw W)) :
    Meets ws prog f ((bkFillOdoBoundsSpec ws).withCost fun (tw, W, _, m) _ =>
      m * (Tnb tw W + 32) + 40) := by
  sep_enter ⟨tw, W, b, m⟩ with hmM hbW hws
  sep_apply (show Assn.block pbounds (m * bkNodeWords tw W) =
    ⨆ init : List ℕ, ⌜init.length = m * bkNodeWords tw W⌝ * Assn.list pbounds init from rfl)
  sep_words
  have hpb_end : 0 < m → pbounds + m * bkNodeWords tw W ≤ 2 ^ ws := fun hpos => by
    have hnw_pos : 0 < bkNodeWords tw W := by unfold bkNodeWords; wr_omega
    have := hwords (List.ne_nil_of_length_pos (by rw [h]; exact Nat.mul_pos hpos hnw_pos))
    wr_omega
  sep_apply (Assn.list_le_block (a := pbounds) h)
  generalize hNW_def : bkNodeWords tw W = NW
  have hNW_eq : W + 2 * tw + 6 = NW := by rw [← hNW_def]; unfold bkNodeWords; wr_omega
  have hnw_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  sep_step; rw [hNW_eq] at hstride; subst stride
  sep_for (fun i (r0 : ℕ) =>
    ⟨[pbounds, tw, W, b, m, NW, i, r0],
     i ≤ m,
     (m - i) * (Tnb tw W + 20) + 6,
     [Assn.list pbounds ((List.range i).flatMap fun _ => bkNodeOdoBounds tw W b m),
      Assn.block (pbounds + i * NW) ((m - i) * NW)]⟩) with r0
  · have hsplit : Assn.block (pbounds + i * NW) ((m - i) * NW) =
        Assn.block (pbounds + i * NW) (bkNodeWords tw W) *
        Assn.block (pbounds + (i + 1) * NW) ((m - (i + 1)) * NW) := by
      rw [show (m - i) * NW = NW + (m - (i + 1)) * NW by
        rw [show m - i = 1 + (m - (i + 1)) by wr_omega, Nat.add_mul, Nat.one_mul],
        Assn.block_add, hNW_def]
      congr 2; rw [Nat.add_mul, Nat.one_mul]; wr_omega
    have hpbi_lt : pbounds + i * NW < 2 ^ ws := by
      have h1 := hpb_end (by wr_omega)
      have h2 : (i + 1) * NW ≤ m * NW := Nat.mul_le_mul_right NW (by wr_omega)
      have hnw_pos : 0 < NW := by rw [← hNW_def]; unfold bkNodeWords; wr_omega
      rw [Nat.add_mul, Nat.one_mul] at h2; rw [hNW_def] at h1; wr_omega
    have hiNW_lt : i * NW < 2 ^ ws := by wr_omega
    sep_apply hsplit
    sep_step -- nodeBP(...)
    have hmerge : Assn.list pbounds ((List.range i).flatMap fun _ => bkNodeOdoBounds tw W b m) *
        Assn.list (pbounds + i * NW) (bkNodeOdoBounds tw W b m) =
        Assn.list pbounds ((List.range (i + 1)).flatMap fun _ => bkNodeOdoBounds tw W b m) := by
      have hlen_all : ∀ k : ℕ, ((List.range k).flatMap fun _ => bkNodeOdoBounds tw W b m).length = k * NW := by
        intro k; rw [← hNW_def]
        induction k with
        | zero => simp
        | succ k' ihk =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ihk,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, bkNodeOdoBounds_length]; ring
      rw [← hlen_all i, ← Assn.list_append]
      congr 1; rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    sep_apply hmerge
    sep_run -- _r := 0
  · sep_apply (show Assn.block (pbounds + m * NW) ((m - m) * NW) = 1 from by
      simp [Assn.block_zero])
    sep_run
  · simp only [List.range_zero, List.flatMap_nil, Assn.list_nil, Nat.zero_mul, Nat.add_zero,
      Nat.sub_zero, one_mul]
    rw [mul_comm (Assn.block pbounds (m * NW))]
    refine Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl
    push_cast; wr_linarith

/-- Per-node sequence-only odometer radices of length `2 * tw + 4`: `[2 * tw + 4]` followed by
`2 * tw + 3` copies of `tw + 2`. -/
def bkSeqNodeOdoBounds (tw : ℕ) : List ℕ :=
  (List.range (2 * tw + 4)).map fun off => if off = 0 then 2 * tw + 4 else tw + 2

/-- Sequence-only odometer radices of length `m * (2 * tw + 4)` for same-trunk join search. -/
def bkSeqOdoBounds (tw m : ℕ) : List ℕ :=
  (List.range m).flatMap fun _ => bkSeqNodeOdoBounds tw

lemma bkSeqNodeOdoBounds_length (tw : ℕ) : (bkSeqNodeOdoBounds tw).length = 2 * tw + 4 := by
  simp [bkSeqNodeOdoBounds]

lemma bkSeqOdoBounds_length (tw m : ℕ) : (bkSeqOdoBounds tw m).length = m * (2 * tw + 4) := by
  unfold bkSeqOdoBounds
  induction m with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [bkSeqNodeOdoBounds_length]; ring

lemma bkSeqOdoBounds_pos (tw m : ℕ) : ∀ x ∈ bkSeqOdoBounds tw m, 0 < x := by
  intro x hx; simp only [bkSeqOdoBounds, bkSeqNodeOdoBounds, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨_, _, _, _, rfl⟩; split_ifs <;> wr_omega

lemma bkSeqNodeOdoBounds_prod (tw : ℕ) :
    (bkSeqNodeOdoBounds tw).prod = (2 * tw + 4) * (tw + 2) ^ (2 * tw + 3) := by
  unfold bkSeqNodeOdoBounds
  have hr : List.range (2 * tw + 4) = 0 :: (List.range (2 * tw + 3)).map (· + 1) := by
    apply List.ext_getElem (by simp)
    intro k hk1 _; cases k with
    | zero => simp
    | succ k' => simp
  rw [hr, List.map_cons, List.prod_cons, if_pos rfl, List.map_map]
  congr 1
  have hconst : ∀ n : ℕ, ((List.range n).map fun j => if j + 1 = 0 then 2 * tw + 4 else tw + 2).prod =
      (tw + 2) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n' ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ih, pow_succ]
      simp
  exact hconst (2 * tw + 3)

lemma bkSeqOdoBounds_prod (tw m : ℕ) :
    (bkSeqOdoBounds tw m).prod = ((2 * tw + 4) * (tw + 2) ^ (2 * tw + 3)) ^ m := by
  unfold bkSeqOdoBounds
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.prod_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ih, bkSeqNodeOdoBounds_prod]; ring

/-- 1-loop writer filling `bkSeqNodeOdoBounds tw` (length `2 * tw + 4`) into `pnode`. -/
wram_def bkFillSeqNodeBounds (pnode, tw) {
  for off in 0 .. 2 * tw + 4 {
    v := tw + 2
    if off == 0 {
      v := 2 * tw + 4
    }
    mem[pnode + off] := v
    v := 0
  }
  return 0
}

def bkFillSeqNodeBoundsSpec (ws : ℕ) : Spec ℕ where
  pre := fun tw args =>
    ⨆ pnode : ℕ, ⌜args = [pnode, tw] ∧ 2 * tw + 16 < 2 ^ ws⌝ * Assn.block pnode (2 * tw + 4)
  post := fun tw args r =>
    ⨆ pnode : ℕ, ⌜args = [pnode, tw] ∧ r = 0⌝ * Assn.list pnode (bkSeqNodeOdoBounds tw)

theorem bkFillSeqNodeBounds_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bkFillSeqNodeBounds) :
    Meets ws prog f ((bkFillSeqNodeBoundsSpec ws).withCost fun tw _ => 50 * (2 * tw + 4) + 36) := by
  sep_enter tw with hws
  sep_apply (show Assn.block pnode (2 * tw + 4) =
    ⨆ init : List ℕ, ⌜init.length = 2 * tw + 4⌝ * Assn.list pnode init from rfl)
  sep_words
  sep_apply (show Assn.list pnode init =
    Assn.list pnode ((bkSeqNodeOdoBounds tw).take 0) * Assn.list (pnode + 0) (init.drop 0) from by simp)
  sep_for (fun off (v0 : ℕ) =>
    ⟨[pnode, tw, off, v0],
     off ≤ 2 * tw + 4,
     36 * (2 * tw + 4 - off) + 6,
     [Assn.list pnode ((bkSeqNodeOdoBounds tw).take off),
      Assn.list (pnode + off) (init.drop off)]⟩) with v0
  · have hoff_lt : off < init.length := by wr_omega
    have hdrop : init.drop off = init[off]'hoff_lt :: init.drop (off + 1) :=
      List.drop_eq_getElem_cons hoff_lt
    have htake_eq : ∀ val : ℕ, val = (if off = 0 then 2 * tw + 4 else tw + 2) →
        Assn.list pnode ((bkSeqNodeOdoBounds tw).take off) * ((pnode + off) ↦ val) =
          Assn.list pnode ((bkSeqNodeOdoBounds tw).take (off + 1)) := fun val hval => by
      have hlen_t : ((bkSeqNodeOdoBounds tw).take off).length = off :=
        List.length_take_of_le (by rw [bkSeqNodeOdoBounds_length]; wr_omega)
      rw [← Assn.list_singleton, show pnode + off = pnode + ((bkSeqNodeOdoBounds tw).take off).length by rw [hlen_t],
        ← Assn.list_append]
      congr 1
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [bkSeqNodeOdoBounds_length]; exact hhi)]
      simp only [Option.toList_some, bkSeqNodeOdoBounds, List.getElem_map, List.getElem_range, hval]
    sep_apply (show Assn.list (pnode + off) (init.drop off) =
      ((pnode + off) ↦ (init[off]'hoff_lt)) * Assn.list (pnode + (off + 1)) (init.drop (off + 1)) from by
        rw [hdrop, Assn.list_cons, Nat.add_assoc])
    sep_step -- v := tw + 2
    sep_step -- if off == 0
    · sep_step; sep_step; sep_apply (htake_eq (2 * tw + 4) (by simp [hcond])); sep_run
    · sep_step; sep_step; sep_apply (htake_eq (tw + 2) (by simp [hcond])); sep_run
  · sep_apply (show Assn.list pnode ((bkSeqNodeOdoBounds tw).take (2 * tw + 4)) *
      Assn.list (pnode + (2 * tw + 4)) (init.drop (2 * tw + 4)) =
      Assn.list pnode (bkSeqNodeOdoBounds tw) from by
        rw [List.take_of_length_le (by rw [bkSeqNodeOdoBounds_length]),
          List.drop_eq_nil_of_le (by wr_omega), Assn.list_nil, mul_one])
    sep_run

/-- 1-loop writer filling `bkSeqOdoBounds tw m` (length `m * (2 * tw + 4)`) into `pbounds`. -/
wram_def bkFillSeqOdoBounds (seqNodeBP : ℕ) (pbounds, tw, m) {
  slen := 2 * tw + 4
  for i in 0 .. m {
    _r := seqNodeBP(pbounds + i * slen, tw)
    _r := 0
  }
  return 0
}

def bkFillSeqOdoBoundsSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (tw, m) args =>
    ⨆ pbounds : ℕ,
      ⌜args = [pbounds, tw, m] ∧ m * (2 * tw + 4) + 2 * tw + 16 < 2 ^ ws⌝ *
        Assn.block pbounds (m * (2 * tw + 4))
  post := fun (tw, m) args r =>
    ⨆ pbounds : ℕ,
      ⌜args = [pbounds, tw, m] ∧ r = 0⌝ *
        Assn.list pbounds (bkSeqOdoBounds tw m)

theorem bkFillSeqOdoBounds_meets {ws : ℕ} {prog : Program} {f seqNodeBP : ℕ} {Tsn : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkFillSeqOdoBounds seqNodeBP))
    (hsn : Meets ws prog seqNodeBP ((bkFillSeqNodeBoundsSpec ws).withCost fun tw _ => Tsn tw)) :
    Meets ws prog f ((bkFillSeqOdoBoundsSpec ws).withCost fun (tw, m) _ =>
      m * (Tsn tw + 30) + 36) := by
  sep_enter ⟨tw, m⟩ with hws
  sep_apply (show Assn.block pbounds (m * (2 * tw + 4)) =
    ⨆ init : List ℕ, ⌜init.length = m * (2 * tw + 4)⌝ * Assn.list pbounds init from rfl)
  sep_words
  have hpb_end : 0 < m → pbounds + m * (2 * tw + 4) ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by rw [h]; exact Nat.mul_pos hpos (by wr_omega)))
    wr_omega
  sep_apply (Assn.list_le_block (a := pbounds) h)
  generalize hSL_def : 2 * tw + 4 = SL
  sep_step; rw [hSL_def] at hslen; subst slen
  sep_for (fun i (r0 : ℕ) =>
    ⟨[pbounds, tw, m, SL, i, r0],
     i ≤ m,
     (m - i) * (Tsn tw + 18) + 6,
     [Assn.list pbounds ((List.range i).flatMap fun _ => bkSeqNodeOdoBounds tw),
      Assn.block (pbounds + i * SL) ((m - i) * SL)]⟩) with r0
  · have hsplit : Assn.block (pbounds + i * SL) ((m - i) * SL) =
        Assn.block (pbounds + i * SL) (2 * tw + 4) *
        Assn.block (pbounds + (i + 1) * SL) ((m - (i + 1)) * SL) := by
      rw [show (m - i) * SL = SL + (m - (i + 1)) * SL by
        rw [show m - i = 1 + (m - (i + 1)) by wr_omega, Nat.add_mul, Nat.one_mul],
        Assn.block_add, hSL_def]
      congr 2; rw [Nat.add_mul, Nat.one_mul]; wr_omega
    have hpbi_lt : pbounds + i * SL < 2 ^ ws := by
      have h1 := hpb_end (by wr_omega)
      have h2 : (i + 1) * SL ≤ m * SL := Nat.mul_le_mul_right SL (by wr_omega)
      have hsl_pos : 0 < SL := by rw [← hSL_def]; wr_omega
      rw [Nat.add_mul, Nat.one_mul] at h2; rw [hSL_def] at h1; wr_omega
    have hiSL_lt : i * SL < 2 ^ ws := by wr_omega
    sep_apply hsplit
    sep_step -- seqNodeBP(...)
    have hmerge : Assn.list pbounds ((List.range i).flatMap fun _ => bkSeqNodeOdoBounds tw) *
        Assn.list (pbounds + i * SL) (bkSeqNodeOdoBounds tw) =
        Assn.list pbounds ((List.range (i + 1)).flatMap fun _ => bkSeqNodeOdoBounds tw) := by
      have hlen_all : ∀ k : ℕ, ((List.range k).flatMap fun _ => bkSeqNodeOdoBounds tw).length = k * SL := by
        intro k; rw [← hSL_def]
        induction k with
        | zero => simp
        | succ k' ihk =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ihk,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, bkSeqNodeOdoBounds_length]; ring
      rw [← hlen_all i, ← Assn.list_append]
      congr 1; rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    sep_apply hmerge
    sep_run -- _r := 0
  · sep_apply (show Assn.block (pbounds + m * SL) ((m - m) * SL) = 1 from by simp [Assn.block_zero])
    sep_run
  · simp only [List.range_zero, List.flatMap_nil, Assn.list_nil, Nat.zero_mul, Nat.add_zero,
      Nat.sub_zero, one_mul]
    rw [mul_comm (Assn.block pbounds (m * SL))]
    refine Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl
    push_cast; wr_linarith

/-- Pure model of overwriting the first `k` nodes' sequence fields (`seqLen` and `2*tw+3` entries)
in a state buffer `buf` from a flat sequence odometer array `seqs` (length `m * (2 * tw + 4)`). -/
def bkLoadSeqsStep (buf seqs : List ℕ) (tw W i : ℕ) : List ℕ :=
  let off := 1 + i * bkNodeWords tw W + W + 2
  let slen := 2 * tw + 4
  buf.take off ++ (((seqs.drop (i * slen)).take slen) ++ buf.drop (off + slen))

def bkLoadSeqsLoop (buf seqs : List ℕ) (tw W : ℕ) : ℕ → List ℕ
  | 0 => buf
  | k + 1 => bkLoadSeqsStep (bkLoadSeqsLoop buf seqs tw W k) seqs tw W k

lemma bkLoadSeqsStep_length {buf seqs : List ℕ} {tw W i : ℕ}
    (hlen : buf.length = bkStateWords tw W) (hiM : i < bkMaxNodes W)
    (hs : (i + 1) * (2 * tw + 4) ≤ seqs.length) :
    (bkLoadSeqsStep buf seqs tw W i).length = bkStateWords tw W := by
  unfold bkLoadSeqsStep
  have hend := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
  have hoff : 1 + i * bkNodeWords tw W + W + 2 + (2 * tw + 4) ≤ buf.length := by
    rw [hlen]; unfold bkNodeWords at hend ⊢; wr_omega
  have hsl : i * (2 * tw + 4) + (2 * tw + 4) ≤ seqs.length := by
    rw [Nat.add_mul, Nat.one_mul] at hs; wr_omega
  simp only [List.length_append, List.length_take, List.length_drop]
  wr_omega

lemma bkLoadSeqsLoop_length {buf seqs : List ℕ} {tw W m : ℕ}
    (hlen : buf.length = bkStateWords tw W) (hmM : m ≤ bkMaxNodes W)
    (hs : seqs.length = m * (2 * tw + 4)) :
    ∀ k ≤ m, (bkLoadSeqsLoop buf seqs tw W k).length = bkStateWords tw W := by
  intro k hk; induction k with
  | zero => exact hlen
  | succ k' ih =>
    exact bkLoadSeqsStep_length (ih (by wr_omega)) (by wr_omega)
      (by rw [hs]; exact Nat.mul_le_mul_right _ hk)

private lemma bkLoadSeqsStep_getElem_of_lt {buf seqs : List ℕ} {tw W i idx : ℕ}
    (hidx : idx < 1 + i * bkNodeWords tw W + W + 2)
    (h1 : idx < (bkLoadSeqsStep buf seqs tw W i).length) (h2 : idx < buf.length) :
    (bkLoadSeqsStep buf seqs tw W i)[idx]'h1 = buf[idx]'h2 := by
  dsimp only [bkLoadSeqsStep] at h1 ⊢
  rw [List.getElem_append_left (by rw [List.length_take]; wr_omega), List.getElem_take]

private lemma bkLoadSeqsStep_getElem_of_ge {buf seqs : List ℕ} {tw W i idx : ℕ}
    (hlen : buf.length = bkStateWords tw W) (hiM : i < bkMaxNodes W)
    (hs : (i + 1) * (2 * tw + 4) ≤ seqs.length)
    (hidx : 1 + i * bkNodeWords tw W + W + 2 + (2 * tw + 4) ≤ idx)
    (h1 : idx < (bkLoadSeqsStep buf seqs tw W i).length) (h2 : idx < buf.length) :
    (bkLoadSeqsStep buf seqs tw W i)[idx]'h1 = buf[idx]'h2 := by
  have hend := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
  have hoff : 1 + i * bkNodeWords tw W + W + 2 + (2 * tw + 4) ≤ buf.length := by
    rw [hlen]; unfold bkNodeWords at hend ⊢; wr_omega
  have ht1 : (buf.take (1 + i * bkNodeWords tw W + W + 2)).length = 1 + i * bkNodeWords tw W + W + 2 :=
    List.length_take_of_le (by wr_omega)
  have ht2 : ((seqs.drop (i * (2 * tw + 4))).take (2 * tw + 4)).length = 2 * tw + 4 := by
    rw [List.length_take, List.length_drop]; rw [Nat.add_mul, Nat.one_mul] at hs; wr_omega
  dsimp only [bkLoadSeqsStep] at h1 ⊢
  rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega), List.getElem_drop]
  congr 1; wr_omega

private lemma bkLoadSeqsStep_getElem_in {buf seqs : List ℕ} {tw W i r : ℕ}
    (hlen : buf.length = bkStateWords tw W) (hiM : i < bkMaxNodes W)
    (hs : (i + 1) * (2 * tw + 4) ≤ seqs.length) (hr : r < 2 * tw + 4)
    (h1 : 1 + i * bkNodeWords tw W + W + 2 + r < (bkLoadSeqsStep buf seqs tw W i).length)
    (h2 : i * (2 * tw + 4) + r < seqs.length) :
    (bkLoadSeqsStep buf seqs tw W i)[1 + i * bkNodeWords tw W + W + 2 + r]'h1 = seqs[i * (2 * tw + 4) + r]'h2 := by
  have hend := bkNode_end_le_stateWords (tw := tw) (W := W) hiM
  have hoff : 1 + i * bkNodeWords tw W + W + 2 + (2 * tw + 4) ≤ buf.length := by
    rw [hlen]; unfold bkNodeWords at hend ⊢; wr_omega
  have ht1 : (buf.take (1 + i * bkNodeWords tw W + W + 2)).length = 1 + i * bkNodeWords tw W + W + 2 :=
    List.length_take_of_le (by wr_omega)
  have ht2 : ((seqs.drop (i * (2 * tw + 4))).take (2 * tw + 4)).length = 2 * tw + 4 := by
    rw [List.length_take, List.length_drop]; rw [Nat.add_mul, Nat.one_mul] at hs; wr_omega
  dsimp only [bkLoadSeqsStep] at h1 ⊢
  rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by wr_omega),
    List.getElem_take, List.getElem_drop]
  congr 1; wr_omega

/-- Loading sequences into a zero-tailed buffer of size `m` preserves `BufZeroTail` and preserves
the leading size `m` and all `(parent, alpha)` words. -/
theorem bkLoadSeqsLoop_zeroTail {buf seqs : List ℕ} {tw W m : ℕ}
    (hzt : BufZeroTail buf tw W) (h0 : buf.getD 0 0 = m) (hmM : m ≤ bkMaxNodes W)
    (hs : seqs.length = m * (2 * tw + 4)) :
    BufZeroTail (bkLoadSeqsLoop buf seqs tw W m) tw W ∧
    (bkLoadSeqsLoop buf seqs tw W m).getD 0 0 = m := by
  have hpres : ∀ k ≤ m, ∀ idx (h1 : idx < (bkLoadSeqsLoop buf seqs tw W k).length) (h2 : idx < buf.length),
      (idx = 0 ∨ 1 + k * bkNodeWords tw W ≤ idx) →
      (bkLoadSeqsLoop buf seqs tw W k)[idx]'h1 = buf[idx]'h2 := by
    intro k hk; induction k with
    | zero => intro idx _ _ _; rfl
    | succ k' ih =>
      intro idx h1 h2 hcond
      have hlen' := bkLoadSeqsLoop_length hzt.1 hmM hs k' (by wr_omega)
      have hhs' : (k' + 1) * (2 * tw + 4) ≤ seqs.length := by
        rw [hs]; exact Nat.mul_le_mul_right _ hk
      rcases hcond with rfl | hge
      · simp only [bkLoadSeqsLoop] at h1 ⊢
        rw [bkLoadSeqsStep_getElem_of_lt (by wr_omega) h1 (by rw [hlen', ← hzt.1]; exact h2)]
        exact ih (by wr_omega) 0 (by rw [hlen', ← hzt.1]; exact h2) h2 (Or.inl rfl)
      · have hge' : 1 + k' * bkNodeWords tw W + W + 2 + (2 * tw + 4) ≤ idx := by
          unfold bkNodeWords at hge ⊢; rw [Nat.add_mul, Nat.one_mul] at hge; wr_omega
        simp only [bkLoadSeqsLoop] at h1 ⊢
        rw [bkLoadSeqsStep_getElem_of_ge hlen' (by wr_omega) hhs' hge' h1 (by rw [hlen', ← hzt.1]; exact h2)]
        exact ih (by wr_omega) idx (by rw [hlen', ← hzt.1]; exact h2) h2
          (Or.inr (by unfold bkNodeWords at hge' ⊢; wr_omega))
  have hlen_m := bkLoadSeqsLoop_length hzt.1 hmM hs m le_rfl
  have h0_m : (bkLoadSeqsLoop buf seqs tw W m).getD 0 0 = m := by
    have hpos : 0 < (bkLoadSeqsLoop buf seqs tw W m).length := by rw [hlen_m]; unfold bkStateWords; wr_omega
    have hpos' : 0 < buf.length := by rw [hzt.1]; unfold bkStateWords; wr_omega
    rw [List.getD_eq_getElem _ _ hpos, hpres m le_rfl 0 hpos hpos' (Or.inl rfl),
      ← List.getD_eq_getElem _ _ hpos', h0]
  refine ⟨⟨hlen_m, fun i hiM him r hr => ?_⟩, h0_m⟩
  rw [h0_m] at him
  have hidx_lt : 1 + i * bkNodeWords tw W + r < (bkLoadSeqsLoop buf seqs tw W m).length := by
    rw [hlen_m]
    have hend := bkNode_end_le_stateWords (tw := tw) (W := W) hiM; wr_omega
  have hidx_lt' : 1 + i * bkNodeWords tw W + r < buf.length := by rw [hzt.1, ← hlen_m]; exact hidx_lt
  have hge : 1 + m * bkNodeWords tw W ≤ 1 + i * bkNodeWords tw W + r := by
    have := Nat.mul_le_mul_right (bkNodeWords tw W) him; wr_omega
  rw [List.getD_eq_getElem _ _ hidx_lt, hpres m le_rfl _ hidx_lt hidx_lt' (Or.inr hge),
    ← List.getD_eq_getElem _ _ hidx_lt']
  exact hzt.2 i hiM (by rw [h0]; exact him) r hr

/-- Exact encoding lemma for same-trunk sequence replacement: for any `qB` of size `m` and any
`seqC : Fin m → BKTypicalSeq tw` yielding a valid `qC = ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqC⟩⟩`,
the flat sequence list `bkFlatSeqs tw seqC` is `OdoValid` under `bkSeqOdoBounds tw m` and
`bkLoadSeqsLoop (encodeBKState tw W qB) (bkFlatSeqs tw seqC) tw W m = encodeBKState tw W qC`. -/
def bkFlatSeqs {tw m : ℕ} (seqC : Fin m → BKTypicalSeq tw) : List ℕ :=
  (List.finRange m).flatMap fun i =>
    [(seqC i).1.length] ++ (List.range (2 * tw + 3)).map fun j => (seqC i).1.getD j 0

lemma bkFlatSeqs_length {tw m : ℕ} (seqC : Fin m → BKTypicalSeq tw) :
    (bkFlatSeqs seqC).length = m * (2 * tw + 4) := by
  unfold bkFlatSeqs
  rw [List.length_flatMap]
  have hconst : ((List.finRange m).map fun i =>
      ([(seqC i).1.length] ++ (List.range (2 * tw + 3)).map fun j => (seqC i).1.getD j 0).length) =
      List.replicate m (2 * tw + 4) := by
    apply List.ext_getElem (by simp)
    intro k hk1 _; simp
  rw [hconst, List.sum_replicate, smul_eq_mul]

lemma bkFlatSeqs_getElem {tw m : ℕ} (seqC : Fin m → BKTypicalSeq tw) {i r : ℕ}
    (hi : i < m) (hr : r < 2 * tw + 4) :
    (bkFlatSeqs seqC)[i * (2 * tw + 4) + r]'(by
      rw [bkFlatSeqs_length]
      have : (i + 1) * (2 * tw + 4) ≤ m * (2 * tw + 4) := Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
    if r = 0 then (seqC ⟨i, hi⟩).1.length else (seqC ⟨i, hi⟩).1.getD (r - 1) 0 := by
  unfold bkFlatSeqs
  wr_set f : Fin m → List ℕ := fun u => [(seqC u).1.length] ++ (List.range (2 * tw + 3)).map fun j => (seqC u).1.getD j 0
  have hf_len : ∀ u : Fin m, (f u).length = 2 * tw + 4 := fun u => by simp [f]
  have hfr : List.finRange m = (List.finRange m).take i ++ [⟨i, hi⟩] ++ (List.finRange m).drop (i + 1) := by
    have h1 : (List.finRange m)[i]'(by simp; exact hi) = ⟨i, hi⟩ := by simp
    rw [List.append_assoc, List.cons_append, List.nil_append, ← h1,
      ← List.drop_eq_getElem_cons (by simp; exact hi), List.take_append_drop]
  have hlen1 : (((List.finRange m).take i).flatMap f).length = i * (2 * tw + 4) := by
    rw [List.length_flatMap]
    have hc : (((List.finRange m).take i).map fun u => (f u).length) = List.replicate i (2 * tw + 4) := by
      apply List.ext_getElem (by simp; wr_omega)
      intro k hk1 _; simp [hf_len]
    rw [hc, List.sum_replicate, smul_eq_mul]
  have hflat : (List.finRange m).flatMap f =
      ((List.finRange m).take i).flatMap f ++ f ⟨i, hi⟩ ++ ((List.finRange m).drop (i + 1)).flatMap f := by
    conv_lhs => rw [hfr]
    simp [List.flatMap_append]
  have hget : ((List.finRange m).flatMap f)[i * (2 * tw + 4) + r]'(by
      rw [hflat]; simp [List.length_append, hlen1, hf_len]; wr_omega) =
      (f ⟨i, hi⟩)[r]'(by rw [hf_len]; exact hr) := by
    have h1 : ((List.finRange m).flatMap f)[i * (2 * tw + 4) + r]'(by
        rw [hflat]; simp [List.length_append, hlen1, hf_len]; wr_omega) =
        (((List.finRange m).take i).flatMap f ++ f ⟨i, hi⟩ ++ ((List.finRange m).drop (i + 1)).flatMap f)[i * (2 * tw + 4) + r]'(by
          simp [List.length_append, hlen1, hf_len]; wr_omega) := by congr 1
    rw [h1, List.getElem_append_left (by simp [List.length_append, hlen1, hf_len]; wr_omega),
      List.getElem_append_right (by rw [hlen1]; wr_omega)]
    simp [hlen1]
  refine Eq.trans hget ?_
  cases r with
  | zero => simp [f]
  | succ r' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, f]
    rw [List.getElem_append_right (by simp)]
    simp

theorem bkFlatSeqs_odoValid_and_load {tw W b : ℕ} (qB : BKState tw W)
    (seqC : Fin qB.1.1 → BKTypicalSeq tw)
    (hqC : BKState.IsValid (⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqC⟩⟩ : BKState tw W) b) :
    OdoValid (bkFlatSeqs seqC) (bkSeqOdoBounds tw qB.1.1) ∧
    bkLoadSeqsLoop (encodeBKState tw W qB) (bkFlatSeqs seqC) tw W qB.1.1 =
      encodeBKState tw W ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqC⟩⟩ := by
  let qC : BKState tw W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqC⟩⟩
  have hmM : qB.1.1 ≤ bkMaxNodes W := Nat.lt_succ_iff.mp qB.1.2
  have hodo : OdoValid (bkFlatSeqs seqC) (bkSeqOdoBounds tw qB.1.1) := by
    refine ⟨by rw [bkFlatSeqs_length, bkSeqOdoBounds_length], fun k hk => ?_⟩
    rw [bkFlatSeqs_length] at hk
    generalize hi_def : k / (2 * tw + 4) = i
    generalize hr_def : k % (2 * tw + 4) = r
    have hi : i < qB.1.1 := by rw [← hi_def]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
    have hr : r < 2 * tw + 4 := by rw [← hr_def]; exact Nat.mod_lt k (by wr_omega)
    have hk_eq : k = i * (2 * tw + 4) + r := by
      have := Nat.div_add_mod k (2 * tw + 4); rw [hi_def, hr_def, Nat.mul_comm] at this; wr_omega
    have hval : (bkFlatSeqs seqC)[k]'(by rw [bkFlatSeqs_length]; exact hk) =
        if r = 0 then (seqC ⟨i, hi⟩).1.length else (seqC ⟨i, hi⟩).1.getD (r - 1) 0 := by
      have h := bkFlatSeqs_getElem seqC hi hr
      convert h using 2
    have hbnd : (bkSeqOdoBounds tw qB.1.1)[k]'(by rw [bkSeqOdoBounds_length]; exact hk) =
        if r = 0 then 2 * tw + 4 else tw + 2 := by
      unfold bkSeqOdoBounds
      have hfm : ∀ (n : ℕ) (hin : i < n),
          ((List.range n).flatMap fun _ => bkSeqNodeOdoBounds tw)[i * (2 * tw + 4) + r]'(by
            have hlen : ((List.range n).flatMap fun _ => bkSeqNodeOdoBounds tw).length = n * (2 * tw + 4) :=
              bkSeqOdoBounds_length tw n
            rw [hlen]
            have : (i + 1) * (2 * tw + 4) ≤ n * (2 * tw + 4) := Nat.mul_le_mul_right _ (by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
          (bkSeqNodeOdoBounds tw)[r]'(by rw [bkSeqNodeOdoBounds_length]; exact hr) := by
        intro n; induction n with
        | zero => intro h0; wr_omega
        | succ n' ih' =>
          intro hin
          have hlen_n' : ((List.range n').flatMap fun _ => bkSeqNodeOdoBounds tw).length = n' * (2 * tw + 4) :=
            bkSeqOdoBounds_length tw n'
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          by_cases hlt : i < n'
          · rw [List.getElem_append_left (by
              rw [hlen_n']
              have : (i + 1) * (2 * tw + 4) ≤ n' * (2 * tw + 4) := Nat.mul_le_mul_right _ (by wr_omega)
              rw [Nat.add_mul, Nat.one_mul] at this; wr_omega)]
            exact ih' hlt
          · have heq : i = n' := by wr_omega
            subst heq
            rw [List.getElem_append_right (by rw [hlen_n']; wr_omega)]
            simp [hlen_n']
      have h := hfm qB.1.1 hi
      simp only [bkSeqNodeOdoBounds, List.getElem_map, List.getElem_range] at h
      convert h using 2
      rfl
    rw [hval, hbnd]
    split_ifs with hr0
    · have := (mem_bkTypicalSeq_iff.mp (seqC ⟨i, hi⟩).2).2.1; wr_omega
    · have hb0 : b ≠ 0 := by intro hb0'; have h2 := hqC.2; simp only [hb0', ↓reduceDIte] at h2; wr_omega
      have hq2 := hqC.2; simp only [hb0, ↓reduceDIte] at hq2
      have hnode := hq2.choose_spec.choose_spec.1 ⟨i, hi⟩
      by_cases hlt : r - 1 < (seqC ⟨i, hi⟩).1.length
      · rw [List.getD_eq_getElem _ _ hlt]
        have := hnode.2.2 _ (List.getElem_mem hlt); wr_omega
      · rw [List.getD_eq_default _ _ (by wr_omega)]; wr_omega
  refine ⟨hodo, ?_⟩
  have hlen_L := bkLoadSeqsLoop_length (encodeBKState_length tw W qB) hmM (bkFlatSeqs_length seqC) qB.1.1 le_rfl
  apply List.ext_getElem (by rw [hlen_L, encodeBKState_length])
  intro idx h1 h2
  have hstep : ∀ k ≤ qB.1.1, ∀ idx (h1 : idx < (bkLoadSeqsLoop (encodeBKState tw W qB) (bkFlatSeqs seqC) tw W k).length)
      (h2 : idx < (encodeBKState tw W qC).length),
      (bkLoadSeqsLoop (encodeBKState tw W qB) (bkFlatSeqs seqC) tw W k)[idx]'h1 =
        if idx < 1 + k * bkNodeWords tw W then (encodeBKState tw W qC)[idx]'h2
        else (encodeBKState tw W qB)[idx]'(by rw [encodeBKState_length] at h2 ⊢; exact h2) := by
    intro k hk; induction k with
    | zero =>
      intro idx h1 h2
      by_cases h0 : idx = 0
      · subst h0
        have hlt1 : 0 < 1 + 0 * bkNodeWords tw W := by wr_omega
        rw [ite_eq_left hlt1]
        simp only [bkLoadSeqsLoop, encodeBKState_getElem_zero]; rfl
      · rw [ite_eq_right (by wr_omega)]; rfl
    | succ k' ih =>
      intro idx h1 h2
      have hlen' := bkLoadSeqsLoop_length (encodeBKState_length tw W qB) hmM (bkFlatSeqs_length seqC) k' (by wr_omega)
      have h1' : idx < (bkLoadSeqsLoop (encodeBKState tw W qB) (bkFlatSeqs seqC) tw W k').length := by
        rw [hlen', ← encodeBKState_length tw W qC]; exact h2
      have hhs' : (k' + 1) * (2 * tw + 4) ≤ (bkFlatSeqs seqC).length := by
        rw [bkFlatSeqs_length]; exact Nat.mul_le_mul_right _ hk
      have hk'm : k' < qB.1.1 := by wr_omega
      have hk'M : k' < bkMaxNodes W := lt_of_lt_of_le hk'm hmM
      by_cases hlt1 : idx < 1 + k' * bkNodeWords tw W
      · simp only [bkLoadSeqsLoop] at h1 ⊢
        rw [bkLoadSeqsStep_getElem_of_lt (by wr_omega) h1 h1', ih (by wr_omega) idx h1' h2,
          ite_eq_left hlt1, ite_eq_left (by unfold bkNodeWords at hlt1 ⊢; rw [Nat.add_mul, Nat.one_mul]; wr_omega)]
      · by_cases hlt2 : idx < 1 + k' * bkNodeWords tw W + W + 2
        · simp only [bkLoadSeqsLoop] at h1 ⊢
          rw [bkLoadSeqsStep_getElem_of_lt hlt2 h1 h1', ih (by wr_omega) idx h1' h2,
            ite_eq_right hlt1, ite_eq_left (by unfold bkNodeWords at hlt2 ⊢; rw [Nat.add_mul, Nat.one_mul]; wr_omega)]
          by_cases heq0 : idx = 1 + k' * bkNodeWords tw W
          · subst heq0
            rw [encodeBKState_getElem_par tw W qB hk'm, encodeBKState_getElem_par tw W qC hk'm]
            dsimp only [qC]; cases qB.2.parent ⟨k', hk'm⟩ <;> rfl
          · have hko : idx - (1 + k' * bkNodeWords tw W + 1) < W + 1 := by wr_omega
            have hidx_a : idx = 1 + k' * bkNodeWords tw W + 1 + (idx - (1 + k' * bkNodeWords tw W + 1)) := by wr_omega
            have haB := encodeBKState_getElem_alpha tw W qB hk'm hko
            have haC := encodeBKState_getElem_alpha tw W qC hk'm hko
            have h1B : (encodeBKState tw W qB)[idx]'(by rw [encodeBKState_length] at h2 ⊢; exact h2) =
                if ⟨idx - (1 + k' * bkNodeWords tw W + 1), hko⟩ ∈ qB.2.alpha ⟨k', hk'm⟩ then 1 else 0 := by
              convert haB using 2
            have h1C : (encodeBKState tw W qC)[idx]'h2 =
                if ⟨idx - (1 + k' * bkNodeWords tw W + 1), hko⟩ ∈ qC.2.alpha ⟨k', hk'm⟩ then 1 else 0 := by
              convert haC using 2
            rw [h1B, h1C]
        · by_cases hlt3 : idx < 1 + (k' + 1) * bkNodeWords tw W
          · rw [ite_eq_left hlt3]
            generalize hr_def : idx - (1 + k' * bkNodeWords tw W + W + 2) = r
            have hr : r < 2 * tw + 4 := by
              have hlt3' := hlt3
              rw [Nat.add_mul, Nat.one_mul] at hlt3'
              have hnw : bkNodeWords tw W = W + 2 * tw + 6 := rfl
              wr_omega
            have hidx_r : idx = 1 + k' * bkNodeWords tw W + W + 2 + r := by wr_omega
            have h1r : 1 + k' * bkNodeWords tw W + W + 2 + r <
                (bkLoadSeqsStep (bkLoadSeqsLoop (encodeBKState tw W qB) (bkFlatSeqs seqC) tw W k')
                  (bkFlatSeqs seqC) tw W k').length := by rw [← hidx_r]; exact h1
            have hsr : k' * (2 * tw + 4) + r < (bkFlatSeqs seqC).length := by
              rw [bkFlatSeqs_length]
              have : (k' + 1) * (2 * tw + 4) ≤ qB.1.1 * (2 * tw + 4) := Nat.mul_le_mul_right _ hk
              rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
            have hL : (bkLoadSeqsLoop (encodeBKState tw W qB) (bkFlatSeqs seqC) tw W (k' + 1))[idx]'h1 =
                (bkFlatSeqs seqC)[k' * (2 * tw + 4) + r]'hsr := by
              have hstep_in := bkLoadSeqsStep_getElem_in hlen' hk'M hhs' hr h1r hsr
              convert hstep_in using 2
              exact rfl
            rw [hL, bkFlatSeqs_getElem seqC hk'm hr]
            cases r with
            | zero =>
              simp only [↓reduceIte]
              have hidx0 : idx = 1 + k' * bkNodeWords tw W + W + 2 := by wr_omega
              have hs := encodeBKState_getElem_seqLen tw W qC hk'm
              symm; convert hs using 2
            | succ r' =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              have hidxj : idx = 1 + k' * bkNodeWords tw W + W + 3 + r' := by wr_omega
              have hs := encodeBKState_getElem_seq tw W qC hk'm (by wr_omega : r' < 2 * tw + 3)
              symm; convert hs using 2
          · rw [ite_eq_right hlt3]
            simp only [bkLoadSeqsLoop] at h1 ⊢
            have hge3 : 1 + k' * bkNodeWords tw W + W + 2 + (2 * tw + 4) ≤ idx := by
              unfold bkNodeWords at hlt3 ⊢; rw [Nat.add_mul, Nat.one_mul] at hlt3; wr_omega
            rw [bkLoadSeqsStep_getElem_of_ge hlen' hk'M hhs' hge3 h1 h1', ih (by wr_omega) idx h1' h2,
              ite_eq_right (by unfold bkNodeWords at hlt3 ⊢; rw [Nat.add_mul, Nat.one_mul] at hlt3; wr_omega)]
  rw [hstep qB.1.1 le_rfl idx h1 h2]
  split_ifs with hlt
  · rfl
  · have hnw_pos : 0 < bkNodeWords tw W := by unfold bkNodeWords; wr_omega
    have hidx0 : idx ≠ 0 := by wr_omega
    have hiM : (idx - 1) / bkNodeWords tw W < bkMaxNodes W := by
      rw [encodeBKState_length] at h2; unfold bkStateWords at h2
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; wr_omega)
    have him : qB.1.1 ≤ (idx - 1) / bkNodeWords tw W := by
      have hdm := Nat.div_add_mod (idx - 1) (bkNodeWords tw W)
      have hmod := Nat.mod_lt (idx - 1) hnw_pos
      by_contra hlt'; push Not at hlt'
      have hmul : ((idx - 1) / bkNodeWords tw W + 1) * bkNodeWords tw W ≤ qB.1.1 * bkNodeWords tw W :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rw [Nat.mul_comm] at hdm; wr_omega
    have hidx_eq : idx = 1 + ((idx - 1) / bkNodeWords tw W) * bkNodeWords tw W + (idx - 1) % bkNodeWords tw W := by
      have := Nat.div_add_mod (idx - 1) (bkNodeWords tw W); rw [Nat.mul_comm] at this; wr_omega
    have hzB : (encodeBKState tw W qB)[idx]'(by rw [encodeBKState_length] at h2 ⊢; exact h2) = 0 := by
      rw [← List.getD_eq_getElem _ _ (by rw [encodeBKState_length] at h2 ⊢; exact h2), hidx_eq]
      exact (encodeBKState_zeroTail tw W qB).2 _ hiM (by rw [encodeBKState_getD_zero]; exact him) _ (Nat.mod_lt _ hnw_pos)
    have hzC : (encodeBKState tw W qC)[idx]'h2 = 0 := by
      rw [← List.getD_eq_getElem _ _ h2, hidx_eq]
      exact (encodeBKState_zeroTail tw W qC).2 _ hiM (by rw [encodeBKState_getD_zero]; exact him) _ (Nat.mod_lt _ hnw_pos)
    rw [hzB, hzC]

/-- 1-loop procedure overwriting the sequence fields of nodes `0 .. m` in `pq` from a flat
sequence odometer buffer `pseqOdo` of length `m * (2 * tw + 4)`. -/
wram_def bkLoadSeqs (copySliceP : ℕ) (pq, pseqOdo, tw, W, m) {
  stride := W + 2 * tw + 6
  slen := 2 * tw + 4
  for i in 0 .. m {
    _r := copySliceP(pseqOdo, i * slen, pq, 1 + i * stride + W + 2, slen)
    _r := 0
  }
  return 0
}

def bkLoadSeqsSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, seqs, tw, W, m) args =>
    ⨆ (pq : ℕ) (pseqOdo : ℕ),
      ⌜args = [pq, pseqOdo, tw, W, m] ∧ buf.length = bkStateWords tw W ∧
        m ≤ bkMaxNodes W ∧ seqs.length = m * (2 * tw + 4) ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list pseqOdo seqs
  post := fun (buf, seqs, tw, W, m) args r =>
    ⨆ (pq : ℕ) (pseqOdo : ℕ),
      ⌜args = [pq, pseqOdo, tw, W, m] ∧ r = 0⌝ *
        Assn.list pq (bkLoadSeqsLoop buf seqs tw W m) * Assn.list pseqOdo seqs

theorem bkLoadSeqs_meets {ws : ℕ} {prog : Program} {f copySliceP : ℕ} {Tcs : ℕ → ℕ}
    (hp : prog.procs[f]? = some (bkLoadSeqs copySliceP))
    (hcs : Meets ws prog copySliceP ((copySliceSpec ws).withCost fun x _ => Tcs x.2.2.2.2)) :
    Meets ws prog f ((bkLoadSeqsSpec ws).withCost fun (_, _, tw, _, m) _ =>
      m * (Tcs (2 * tw + 4) + 40) + 50) := by
  sep_enter ⟨buf, seqs, tw, W, m⟩ with hbuf hmM hseqs hws
  sep_words
  generalize hNW_def : bkNodeWords tw W = NW
  generalize hSL_def : 2 * tw + 4 = SL
  have hNW_eq : W + 2 * tw + 6 = NW := by rw [← hNW_def]; unfold bkNodeWords; wr_omega
  have hnw_lt : W + 2 * tw + 6 < 2 ^ ws := bkNodeWords_lt_of_stateWords (by wr_omega)
  have hsl_lt : SL < 2 ^ ws := by rw [← hSL_def]; unfold bkNodeWords at hnw_lt; wr_omega
  sep_step; rw [hNW_eq] at hstride; subst stride
  sep_step; rw [hSL_def] at hslen; subst slen
  sep_for (fun i (r0 : ℕ) =>
    ⟨[pq, pseqOdo, tw, W, m, NW, SL, i, r0],
     i ≤ m,
     (m - i) * (Tcs SL + 28) + 6,
     [Assn.list pq (bkLoadSeqsLoop buf seqs tw W i), Assn.list pseqOdo seqs]⟩) with r0
  · have hlen_i := bkLoadSeqsLoop_length hbuf hmM hseqs i (by wr_omega)
    have hend := bkNode_end_le_stateWords (tw := tw) (W := W) (i := i) (by wr_omega)
    have hsrc : i * SL + SL ≤ seqs.length := by
      rw [hseqs, hSL_def]; have := Nat.mul_le_mul_right SL (show i + 1 ≤ m by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hdst : 1 + i * NW + W + 2 + SL ≤ (bkLoadSeqsLoop buf seqs tw W i).length := by
      rw [hlen_i, ← hNW_def, ← hSL_def]; unfold bkNodeWords at hend ⊢; wr_omega
    have h1iNW_lt : 1 + i * NW + W + 2 < 2 ^ ws := by wr_omega
    have hiNW_lt : i * NW < 2 ^ ws := by wr_omega
    have hiSL_lt : i * SL < 2 ^ ws := by
      have : i * SL ≤ m * NW := by
        have h1 : SL ≤ NW := by rw [← hSL_def, ← hNW_def]; unfold bkNodeWords; wr_omega
        exact Nat.mul_le_mul (by wr_omega) h1
      have : m * NW ≤ bkStateWords tw W := by
        unfold bkStateWords; rw [hNW_def]; have := Nat.mul_le_mul_right NW hmM; wr_omega
      wr_omega
    sep_step -- copySliceP(...)
    have hstep_eq : (bkLoadSeqsLoop buf seqs tw W i).take (1 + i * NW + W + 2) ++
        (((seqs.drop (i * SL)).take SL) ++ (bkLoadSeqsLoop buf seqs tw W i).drop (1 + i * NW + W + 2 + SL)) =
        bkLoadSeqsLoop buf seqs tw W (i + 1) := by
      rw [← hNW_def, ← hSL_def]; rfl
    sep_apply (show Assn.list pq ((bkLoadSeqsLoop buf seqs tw W i).take (1 + i * NW + W + 2) ++
        (((seqs.drop (i * SL)).take SL) ++ (bkLoadSeqsLoop buf seqs tw W i).drop (1 + i * NW + W + 2 + SL))) =
        Assn.list pq (bkLoadSeqsLoop buf seqs tw W (i + 1)) from by rw [hstep_eq])
    sep_run -- _r := 0
  · sep_run

end WramBKOdo

/-! ## Section 4: Composed Deterministic Module `bkSetMod` -/

section BKSetModule

/-- Composed deterministic Word-RAM module providing `bkSetHasIso`, `bkSetHasLe`, `bkSetInsert`,
`bkAccept`, `bkFillOdoBounds`, `bkFillSeqOdoBounds`, and `bkLoadSeqs`, linking with `arrayMod`,
`typSeqMod`, `bkCoreMod`, and `bkChecksMod`. -/
def bkSetMod : Module String :=
  ⟨[
    ("bkSetHasIso", fun i => bkSetRel (i "bkCharIso")),
    ("bkSetHasLe", fun i => bkSetRel (i "bkCharLe")),
    ("bkSetInsert", fun i => bkSetInsert (i "bkSetHasIso") (i "copySlice")),
    ("bkAccept", fun _ => bkAccept),
    ("bkFillNodeBounds", fun _ => bkFillNodeBounds),
    ("bkFillOdoBounds", fun i => bkFillOdoBounds (i "bkFillNodeBounds")),
    ("bkFillSeqNodeBounds", fun _ => bkFillSeqNodeBounds),
    ("bkFillSeqOdoBounds", fun i => bkFillSeqOdoBounds (i "bkFillSeqNodeBounds")),
    ("bkLoadSeqs", fun i => bkLoadSeqs (i "copySlice"))
  ]⟩

theorem bkSetMod_noRand : bkSetMod.NoRand := by
  wram_no_rand

end BKSetModule

end MinorDecomp.Dyn
