module

public import MinorDecomp.Wram.PartrecEval
public import MinorDecomp.Folio.Contract
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime `rootedBoundSpec` and `thresholdFitsSpec2` builders via `PartrecEval`

Thin adapters replacing the standalone `CodeEval*` stack with the shared universal Word-RAM
evaluator `MinorDecomp/Wram/PartrecEval.lean`:

* `cePairNumProg` / `cePairNumSpec` / `cePairNum_meets`: Cantor pairing `Nat.pair x y`.
* `codeEval_boundEntry`: `rootedBoundSpec w m T_m` directly from `partrecEval1_of_computable`.
* `codeEval_fitsEntry2`: `thresholdFitsSpec2 w θ 5 T_f` with `T_f (a, d) N ≤ fitsSpace2 dT a d N`
  using `partrecCoreMod`, `shrPow2Proc`, and `partrecEmitConstProc`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std
open Nat.Partrec

/-! ## Pairing helper (`cePairNumProg`) -/

/-- Computes `Nat.pair x y = if x < y then y * y + x else x * x + x + y`. -/
wram_def cePairNumProg (x, y) {
  if x < y {
    return y * y + x
  } else {
    return x * x + x + y
  }
}

def cePairNumSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (x, y) args =>
    ⌜args = [x, y] ∧ (max x y + 1) * (max x y + 1) + 4 < 2 ^ w⌝
  post := fun (x, y) args r =>
    ⌜args = [x, y] ∧ r = Nat.pair x y⌝

theorem cePairNum_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some cePairNumProg) :
    Meets w prog f ((cePairNumSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨x, y⟩ with hW
  have hxy : Nat.pair x y < 2 ^ w := by
    unfold Nat.pair; split_ifs <;> wr_nlinarith [le_max_left x y, le_max_right x y]
  sep_step -- if x < y
  · have : y * y + x = Nat.pair x y := by unfold Nat.pair; simp [show x < y by wr_omega]
    sep_step
  · have : x * x + x + y = Nat.pair x y := by unfold Nat.pair; simp [show ¬ x < y by wr_omega]
    sep_step

/-! ## Unconditional `rootedBoundSpec` builder (`codeEval_boundEntry`) -/

/-- **Unconditional `rootedBoundSpec` builder:** for ANY computable `m : ℕ → ℕ`, there exist a
computable evaluation budget `T_m : ℕ → ℕ` and a deterministic linkable `Module String` with entry
`boundEntry` meeting `rootedBoundSpec w m T_m` at every word size `w`. -/
theorem codeEval_boundEntry {m : ℕ → ℕ} (hm : Computable m) :
    ∃ (T_m : ℕ → ℕ), Computable T_m ∧
      ∃ (mod : Module String) (boundEntry : String),
        mod.NoRand ∧ mod.names.Nodup ∧ boundEntry ∈ mod.names ∧
        ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
          Meets w prog (idx boundEntry) (rootedBoundSpec w m T_m) := by
  obtain ⟨T_m, mod, ent, hTm, hnr, hnd, hmem, hmeets⟩ := partrecEval1_of_computable hm
  refine ⟨T_m, hTm, mod, ent, hnr, hnd, hmem, fun w prog idx hpl => ?_⟩
  exact (hmeets w prog idx hpl).conseq (fun ⟨a, r⟩ args =>
    (iSup_le fun hp => le_iSup_of_le hp
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (fun _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1.1, h1.2.2⟩, h2, h3⟩) le_rfl) le_rfl)).trans
      (Assn.le_mul_gc _))
    (fun _ _ _ => Assn.le_mul_gc _)

/-! ## Unconditional `thresholdFitsSpec2` builder (`codeEval_fitsEntry2`) -/

private lemma list_le_foldr_max (xs : List ℕ) : ∀ x ∈ xs, x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih x hx) (le_max_right _ _)

private lemma free_split_1_3_2 (hp n : ℕ) :
    Assn.free hp (6 + n) =
      (hp ↦ 0) * Assn.list (hp + 1) [0, 0, 0] * Assn.list (hp + 4) [0, 0] *
      Assn.free (hp + 6) n := by
  rw [show 6 + n = (5 + n) + 1 by wr_omega, Assn.free_succ,
      show 5 + n = (4 + n) + 1 by wr_omega, Assn.free_succ,
      show 4 + n = (3 + n) + 1 by wr_omega, Assn.free_succ,
      show 3 + n = (2 + n) + 1 by wr_omega, Assn.free_succ,
      show 2 + n = (1 + n) + 1 by wr_omega, Assn.free_succ,
      show 1 + n = n + 1 by wr_omega, Assn.free_succ]
  simp only [Assn.list_cons, Assn.list_nil, mul_one, show hp + 1 + 1 = hp + 2 by wr_omega,
    show hp + 2 + 1 = hp + 3 by wr_omega, show hp + 3 + 1 = hp + 4 by wr_omega,
    show hp + 4 + 1 = hp + 5 by wr_omega, show hp + 5 + 1 = hp + 6 by wr_omega]
  ac_rfl



/-! ## Shared Cantor pairing, capped list encoding, doubling list emission, and fits check -/

/-- Exact Cantor pairing `Nat.pair a b` in `O(1)` time without intermediate overflow. -/
wram_def wramPair (a, b) {
  if a < b {
    return b * b + a
  } else {
    return a * a + a + b
  }
}

def wramPairSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, b) args =>
    ⌜args = [a, b] ∧ Nat.pair a b < 2 ^ w ∧ 2 < 2 ^ w⌝ * $ (40 : ℤ)
  post := fun (a, b) args v =>
    ⌜args = [a, b] ∧ v = Nat.pair a b⌝

theorem wramPair_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some wramPair) :
    Meets w prog f (wramPairSpec w) := by
  sep_enter ⟨a, b⟩ with hpair hw2
  have ha_lt : a < 2 ^ w := (Nat.left_le_pair a b).trans_lt hpair
  have hb_lt : b < 2 ^ w := (Nat.right_le_pair a b).trans_lt hpair
  sep_step
  · have hp_eq : Nat.pair a b = b * b + a := by unfold Nat.pair; simp [hcond]
    sep_run
  · have hp_eq : Nat.pair a b = a * a + a + b := by
      unfold Nat.pair; simp [show ¬ a < b by wr_omega]
    sep_run

theorem le_codeCap_of_runCode_some {c : Code} {cap x v : ℕ}
    (h : runCode (compileCode c) cap x = some v) : x ≤ cap ∧ v ≤ cap := by
  have hx : x ≤ cap ∧ 1 ≤ cap := by
    by_contra hnot
    unfold runCode initEvalState at h
    rw [ite_eq_right hnot, iterate_stepEval_fail] at h
    simp [failState] at h
  have hinit : StateBounded (compileCode c) cap (initEvalState cap x) := by
    unfold initEvalState StateBounded FrameBounded
    rw [ite_eq_left hx]
    dsimp only
    refine ⟨by wr_omega, by wr_omega, by simp [hx.2], by simp, fun f hf => ?_⟩
    simp only [List.mem_singleton] at hf; subst hf
    exact ⟨(codeAt_compileCode c).lt_length, hx.1, by dsimp only; wr_omega⟩
  have hfin := iterate_stepEval_bounded (tableValid_compileCode c) hinit cap
  unfold runCode at h
  dsimp only at h
  split_ifs at h with h2
  simp only [Option.some.injEq] at h
  exact ⟨hx.1, h ▸ hfin.2.1⟩

theorem le_codeCap_input (c : Code) {f : ℕ → ℕ}
    (hcf : ∀ x, c.eval x = Part.some (f x)) (x : ℕ) :
    x ≤ codeCap c (fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩) x :=
  (le_codeCap_of_runCode_some (runCode_codeCap_eq hcf x)).1

theorem le_codeCap_output (c : Code) {f : ℕ → ℕ}
    (hcf : ∀ x, c.eval x = Part.some (f x)) (x : ℕ) :
    f x ≤ codeCap c (fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩) x :=
  (le_codeCap_of_runCode_some (runCode_codeCap_eq hcf x)).2

theorem prRunCappedCost_mono' {a b : ℕ} (h : a ≤ b) : prRunCappedCost a ≤ prRunCappedCost b := by
  unfold prRunCappedCost prStepCost prUnpairCost prSqrtCost prPairCapCost
  have hlog : Nat.log 2 (a + 2) ≤ Nat.log 2 (b + 2) := Nat.log_mono_right (by wr_omega)
  have hmul : (a + 1) * (60 * (Nat.log 2 (a + 2) + 1) + 60 + 60 + 2 * 80 + 350 + 80) ≤
      (b + 1) * (60 * (Nat.log 2 (b + 2) + 1) + 60 + 60 + 2 * 80 + 350 + 80) :=
    Nat.mul_le_mul (by wr_omega) (by wr_omega)
  wr_omega

theorem prDoublingSpace_mono {a b : ℕ} (h : a ≤ b) : prDoublingSpace a ≤ prDoublingSpace b := by
  unfold prDoublingSpace; wr_omega

theorem prDoublingCost_mono {a b : ℕ} (h : a ≤ b) : prDoublingCost a ≤ prDoublingCost b := by
  unfold prDoublingCost
  have hlog : Nat.log 2 (2 * a + 2) ≤ Nat.log 2 (2 * b + 2) := Nat.log_mono_right (by wr_omega)
  have hc := prRunCappedCost_mono' (show 2 * a ≤ 2 * b by wr_omega)
  have hmul := Nat.mul_le_mul (show Nat.log 2 (2 * a + 2) + 2 ≤ Nat.log 2 (2 * b + 2) + 2 by wr_omega)
    (show prRunCappedCost (2 * a) + 60 ≤ prRunCappedCost (2 * b) + 60 by wr_omega)
  wr_omega

theorem computable_prDoublingCost {g : ℕ → ℕ} (hg : Computable g) :
    Computable (fun x => prDoublingCost (g x)) := by
  have hlog2 : Computable (fun n : ℕ => Nat.log 2 n) := by
    have hlt_pr : Primrec (fun p : ℕ × ℕ => decide (p.1 < 2 ^ (p.2 + 1))) := by
      have h1 : Primrec (fun p : ℕ × ℕ => p.1 + 1 - 2 ^ (p.2 + 1)) :=
        Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
          ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
            (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      exact (Primrec.ite (Primrec.eq.comp h1 (Primrec.const 0))
        (Primrec.const true) (Primrec.const false)).of_eq fun p => by
        by_cases h : p.1 < 2 ^ (p.2 + 1)
        · simp [h, show p.1 + 1 - 2 ^ (p.2 + 1) = 0 by wr_omega]
        · simp [h, show p.1 + 1 - 2 ^ (p.2 + 1) ≠ 0 by wr_omega]
    have hrf : Partrec (fun n : ℕ => Nat.rfind fun k => Part.some (decide (n < 2 ^ (k + 1)))) :=
      Partrec.rfind hlt_pr.to_comp
    refine hrf.of_eq fun n => ?_
    show Nat.rfind (fun k => Part.some (decide (n < 2 ^ (k + 1)))) = Part.some (Nat.log 2 n)
    rw [Part.eq_some_iff]
    refine (@Nat.mem_rfind (fun k => Part.some (decide (n < 2 ^ (k + 1)))) (Nat.log 2 n)).mpr
      ⟨Part.mem_some_iff.mpr (decide_eq_true (Nat.lt_pow_succ_log_self (by wr_omega) n)).symm,
        fun {m} hm => Part.mem_some_iff.mpr (decide_eq_false (by
          have h1 : 2 ^ (m + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
          have h2 : 2 ^ Nat.log 2 n ≤ n := by
            by_cases hn0 : n = 0
            · subst hn0; simp at hm
            · exact Nat.pow_log_le_self 2 hn0
          wr_omega)).symm⟩
  have hadd {g1 g2 : ℕ → ℕ} (h1 : Computable g1) (h2 : Computable g2) :
      Computable (fun x => g1 x + g2 x) := Primrec.nat_add.to_comp.comp h1 h2
  have hmul {g1 g2 : ℕ → ℕ} (h1 : Computable g1) (h2 : Computable g2) :
      Computable (fun x => g1 x * g2 x) := Primrec.nat_mul.to_comp.comp h1 h2
  have h2g : Computable (fun x => 2 * g x) := hmul (Computable.const 2) hg
  have hlog2g : Computable (fun x => Nat.log 2 (2 * g x + 2)) := hlog2.comp (hadd h2g (Computable.const 2))
  unfold prDoublingCost prRunCappedCost prStepCost prUnpairCost prSqrtCost prPairCapCost
  exact hadd (hmul (hadd hlog2g (Computable.const 2))
    (hadd (hadd (hmul (hadd h2g (Computable.const 1))
      (hadd (hadd (hadd (hadd (hadd (hmul (Computable.const 60) (hadd hlog2g (Computable.const 1)))
        (Computable.const 60)) (Computable.const 60)) (Computable.const (2 * 80)))
        (Computable.const 350)) (Computable.const 80))) (Computable.const 120))
      (Computable.const 60))) (Computable.const 120)

/-- Encode a `List ℕ` at `[a, a + len)` into `Encodable.encode l`, capped at `cap`
(returning `cap + 1` on overflow), using `prPairCap`. -/
wram_def prEncodeListCap (pairCapP : ℕ) (a, len, cap) {
  acc := 0
  ok := 1
  for k in 0 .. len {
    if ok == 1 {
      idx := len - 1 - k
      v := mem[a + idx]
      if cap < v {
        ok := 0
      } else {
        p := pairCapP(v, acc, cap)
        if p < cap {
          acc := p + 1
        } else {
          ok := 0
        }
      }
    }
  }
  if ok == 1 {
    return acc
  } else {
    return cap + 1
  }
}

def prEncodeListCapCost (len : ℕ) : ℕ :=
  160 * len + 80

def prEncodeListCapSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (l, cap) args => ⨆ a : ℕ,
    ⌜args = [a, l.length, cap] ∧ a + l.length < 2 ^ w ∧ 3 * cap + 2 < 2 ^ w⌝ *
    Assn.list a l * $ (prEncodeListCapCost l.length : ℤ)
  post := fun (l, cap) args v => ⨆ a : ℕ,
    ⌜args = [a, l.length, cap] ∧
      v = if Encodable.encode l ≤ cap then Encodable.encode l else cap + 1⌝ *
    Assn.list a l

private lemma drop_sub_succ_eq' {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l.drop (l.length - (k + 1)) = l[l.length - 1 - k]'(by wr_omega) :: l.drop (l.length - k) := by
  have h1 : l.length - (k + 1) < l.length := by wr_omega
  have h2 : l.length - (k + 1) + 1 = l.length - k := by wr_omega
  have h3 : l.length - (k + 1) = l.length - 1 - k := by wr_omega
  rw [← h2, List.drop_eq_getElem_cons h1]; simp only [h3]

theorem prEncodeListCap_meets {w : ℕ} {prog : Program} {f pairCapP : ℕ}
    (hp : prog.procs[f]? = some (prEncodeListCap pairCapP))
    (hPair : Meets w prog pairCapP ((prPairCapSpec w).withCost fun _ _ => prPairCapCost)) :
    Meets w prog f (prEncodeListCapSpec w) := by
  sep_enter ⟨l, cap⟩ with ha_fit hcap_fit
  have hlen_fit : l.length < 2 ^ w := by wr_omega
  have hcost_def : prEncodeListCapCost l.length = 160 * l.length + 80 := rfl
  sep_step
  sep_step
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let acc := st.1; let ok := st.2.1; let idx := st.2.2.1; let v := st.2.2.2.1; let p := st.2.2.2.2
    let suf := l.drop (l.length - k)
    ⟨[a, l.length, cap, acc, ok, k, idx, v, p],
      k ≤ l.length ∧ acc ≤ cap ∧
      (Encodable.encode suf ≤ cap → ok = 1 ∧ acc = Encodable.encode suf) ∧
      (¬ Encodable.encode suf ≤ cap → ok = 0),
      150 * (l.length - k) + 40,
      [Assn.list a l]⟩) with ⟨acc, ok, idx_t, v_t, p_t⟩
  · have hstep_drop := drop_sub_succ_eq' (l := l) (k := k) (by wr_omega)
    wr_set v0 := l[l.length - 1 - k]'(by wr_omega)
    wr_set s0 := l.drop (l.length - k)
    wr_set s1 := l.drop (l.length - (k + 1))
    have henc1 : Encodable.encode s1 = Nat.pair v0 (Encodable.encode s0) + 1 := by
      rw [hstep_drop, Encodable.encode_list_cons]; rfl
    have hv0_lt : v0 < Encodable.encode s1 := by
      rw [henc1]; exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
    have hs0_lt : Encodable.encode s0 < Encodable.encode s1 := by
      rw [henc1]; exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)
    sep_step
    · sep_step
      subst hidx
      sep_step
      subst hv
      sep_step
      · have hnot1 : ¬ Encodable.encode s1 ≤ cap := by wr_omega
        sep_run
      · have hv_le : v0 ≤ cap := by wr_omega
        sep_step from (v0, acc, cap)
        subst p
        sep_step with hplt
        · have hp_le : Nat.pair v0 acc ≤ cap := by split_ifs at hplt <;> wr_omega
          have hp_eq : (if Nat.pair v0 acc ≤ cap then Nat.pair v0 acc else cap + 1) = Nat.pair v0 acc :=
            ite_eq_left hp_le
          rw [hp_eq] at hplt ⊢
          have hok_yes : Encodable.encode s1 ≤ cap → 1 = 1 ∧ Nat.pair v0 acc + 1 = Encodable.encode s1 :=
            fun hle => ⟨rfl, by rw [(hinv_2 (by wr_omega)).2, henc1]⟩
          have hok_no : ¬ Encodable.encode s1 ≤ cap → 1 = 0 := fun hgt => by
            exfalso
            by_cases hs0_le : Encodable.encode s0 ≤ cap
            · rw [(hinv_2 hs0_le).2] at hplt; wr_omega
            · have := hinv_3 hs0_le; wr_omega
          sep_run
          · unfold prPairCapCost; push_cast; wr_omega
        · have hnot1 : ¬ Encodable.encode s1 ≤ cap := fun hle => by
            have hacc_eq : acc = Encodable.encode s0 := (hinv_2 (by wr_omega)).2
            have hp_le : Nat.pair v0 acc ≤ cap := by rw [hacc_eq]; wr_omega
            rw [ite_eq_left hp_le, hacc_eq] at hplt; wr_omega
          sep_run
          · unfold prPairCapCost; push_cast; wr_omega
    · have hnot1 : ¬ Encodable.encode s1 ≤ cap := fun hle => by
        have := (hinv_2 (by wr_omega)).1; wr_omega
      sep_run
  · have hdrop0 : l.drop (l.length - l.length) = l := by simp
    rw [hdrop0] at hinv_2 hinv_3
    sep_step
    · have hle : Encodable.encode l ≤ cap := by
        by_contra hgt; have := hinv_3 hgt; wr_omega
      have hacc_eq : acc = Encodable.encode l := (hinv_2 hle).2
      sep_run
    · have hgt : ¬ Encodable.encode l ≤ cap := fun hle => by
        have := (hinv_2 hle).1; wr_omega
      sep_run
  · simp [List.drop_length]

private lemma foldl_max_le_iff' (l : List ℕ) (a m : ℕ) :
    l.foldl max a ≤ m ↔ a ≤ m ∧ ∀ x ∈ l, x ≤ m := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, max_le_iff]
    tauto

/-- Minimal cap dominating the length evaluation, the length, and all word evaluations of `fList x`. -/
noncomputable def prListCap
    (cLen cWord : Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (x : ℕ) : ℕ :=
  let L := (fList x).length
  let htotL : ∀ y, ∃ v, v ∈ cLen.eval y := fun y => ⟨(fList y).length, by rw [hLen]; exact Part.mem_some _⟩
  let htotW : ∀ z, ∃ v, v ∈ cWord.eval z := fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩
  max (max (codeCap cLen htotL x) L)
    (((List.range L).map fun i => max (Nat.pair x i) (codeCap cWord htotW (Nat.pair x i))).foldl max 0)

theorem computable_prListCap
    (cLen cWord : Code) {fList : ℕ → List ℕ}
    (hf : Computable fList)
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0)) :
    Computable (prListCap cLen cWord hLen hWord) := by
  have hmax : Computable₂ (max : ℕ → ℕ → ℕ) := by
    have heq : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
      funext ⟨a, b⟩; exact max_def a b
    rw [Computable₂, heq]
    exact (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to_comp
  have hL : Computable (fun x => (fList x).length) := Primrec.list_length.to_comp.comp hf
  have hml := computable_codeCap cLen (fun y => ⟨(fList y).length, by rw [hLen]; exact Part.mem_some _⟩)
  have hmw := computable_codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩)
  have hpair : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
  have hg : Computable₂ (fun x i => max (Nat.pair x i)
      (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i))) :=
    hmax.comp hpair (hmw.comp hpair)
  have hrec : Computable (fun x =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => max ih (max (Nat.pair x i)
        (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i))))
        (fList x).length) :=
    Computable.nat_rec hL (Computable.const 0)
      (hmax.comp (Computable.snd.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  have hfold : Computable (fun x => ((List.range (fList x).length).map fun i =>
      max (Nat.pair x i)
        (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i))).foldl max 0) := by
    refine hrec.of_eq fun x => ?_
    suffices ∀ k, Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => max ih (max (Nat.pair x i)
        (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i)))) k =
        ((List.range k).map fun i => max (Nat.pair x i)
          (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i))).foldl max 0 from
      this (fList x).length
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.range_succ, ih]
  unfold prListCap
  exact hmax.comp (hmax.comp hml hL) hfold

/-- Doubling list emitter built directly on `prRunDoubling` and `wramPair`. -/
wram_def prEmitListDoubling (pairP dblP : ℕ) (lenPtr, wordPtr, x, h) {
  v0 := dblP(lenPtr, x, h + 2)
  L := mem[h + 2]
  outBuf := v0
  hp := outBuf + L
  i := 0
  while i < L {
    xi := pairP(x, i)
    v1 := dblP(wordPtr, xi, hp)
    mem[outBuf + i] := mem[hp]
    hp := v1
    i := i + 1
  }
  mem[h] := outBuf
  mem[h + 1] := L
  return hp
}

noncomputable def prEmitListDoublingSpace
    (cLen cWord : Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (x : ℕ) : ℕ :=
  let L := (fList x).length
  let mcap := prListCap cLen cWord hLen hWord x
  2 + L + (L + 1) * prDoublingSpace mcap

noncomputable def prEmitListDoublingCost
    (cLen cWord : Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (x : ℕ) : ℕ :=
  let L := (fList x).length
  let mcap := prListCap cLen cWord hLen hWord x
  (L + 1) * (prDoublingCost mcap + 120) + 120

noncomputable def prEmitListDoublingSpec (w : ℕ)
    (cLen cWord : Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0)) :
    Spec (ℕ × ℕ) where
  pre := fun (x, r) args => ⨆ (lenPtr : ℕ) (wordPtr : ℕ) (h : ℕ),
    let sp := prEmitListDoublingSpace cLen cWord hLen hWord x
    let mcap := prListCap cLen cWord hLen hWord x
    ⌜args = [lenPtr, wordPtr, x, h] ∧
      lenPtr + (compileCode cLen).length < 2 ^ w ∧
      wordPtr + (compileCode cWord).length < 2 ^ w ∧
      h + sp + r < 2 ^ w ∧
      6 * mcap + 10 < 2 ^ w⌝ *
    Assn.list lenPtr (compileCode cLen) *
    Assn.list wordPtr (compileCode cWord) *
    Assn.free h (sp + r) *
    $ (prEmitListDoublingCost cLen cWord hLen hWord x : ℤ)
  post := fun (x, r) args ret => ⨆ (lenPtr : ℕ) (wordPtr : ℕ) (h : ℕ) (outBuf : ℕ),
    let sp := prEmitListDoublingSpace cLen cWord hLen hWord x
    let L := (fList x).length
    ⌜args = [lenPtr, wordPtr, x, h] ∧
      h + 2 ≤ outBuf ∧ outBuf + L ≤ ret ∧ ret ≤ h + sp⌝ *
    Assn.list lenPtr (compileCode cLen) *
    Assn.list wordPtr (compileCode cWord) *
    (h ↦ outBuf) * (h + 1 ↦ L) *
    Assn.block (h + 2) (outBuf - (h + 2)) *
    Assn.list outBuf (fList x) *
    Assn.block (outBuf + L) (ret - (outBuf + L)) *
    Assn.free ret r

set_option maxHeartbeats 1200000 in
theorem prEmitListDoubling_meets {w : ℕ} {prog : Program} {f pairP dblP : ℕ}
    (cLen cWord : Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (hproc : prog.procs[f]? = some (prEmitListDoubling pairP dblP))
    (hPair : Meets w prog pairP (wramPairSpec w))
    (hDblLen : Meets w prog dblP ((prRunDoublingSpec w cLen hLen).withCost fun x _ =>
      prDoublingCost (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x.1)))
    (hDblWord : Meets w prog dblP ((prRunDoublingSpec w cWord hWord).withCost fun x _ =>
      prDoublingCost (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) x.1))) :
    Meets w prog f (prEmitListDoublingSpec w cLen cWord hLen hWord) := by
  sep_enter ⟨x, r⟩ with hlenP hwordP hhP hmcapW
  wr_set L := (fList x).length
  wr_set mcap := prListCap cLen cWord hLen hWord x
  wr_set sp := prDoublingSpace mcap
  wr_set totSp := prEmitListDoublingSpace cLen cWord hLen hWord x
  have htotSp_eq : totSp = 2 + L + (L + 1) * sp := rfl
  have hcost_eq : prEmitListDoublingCost cLen cWord hLen hWord x =
      (L + 1) * (prDoublingCost mcap + 120) + 120 := rfl
  have hmcap_len : codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x ≤ mcap :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hmcap_L : L ≤ mcap := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmcap_word : ∀ i < L, Nat.pair x i ≤ mcap ∧
      codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i) ≤ mcap := by
    intro i hi
    have hfold : ((List.range L).map fun j => max (Nat.pair x j)
        (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x j))).foldl max 0 ≤ mcap :=
      le_max_right _ _
    have h1 := ((foldl_max_le_iff' _ _ _).mp hfold).2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1⟩
  have hsp_len : prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) ≤ sp :=
    prDoublingSpace_mono hmcap_len
  have hct_len : prDoublingCost (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) ≤
      prDoublingCost mcap := prDoublingCost_mono hmcap_len
  have hsp_le_tot : 2 + prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) ≤ totSp := by
    have : sp ≤ (L + 1) * sp := Nat.le_mul_of_pos_left sp (by wr_omega)
    wr_omega
  have hsp_split0 : Assn.free h (totSp + r) =
      (h ↦ 0) * (h + 1 ↦ 0) *
      Assn.free (h + 2) (prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) +
        ((totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x)) + r)) := by
    rw [show totSp + r = ((prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) +
          ((totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x)) + r)) + 1) + 1 by wr_omega,
      Assn.free_succ, Assn.free_succ, show h + 1 + 1 = h + 2 by wr_omega, mul_assoc]
  sep_apply hsp_split0
  have hDblWordBox : Unit → Meets w prog dblP ((prRunDoublingSpec w cWord hWord).withCost fun x _ =>
      prDoublingCost (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) x.1)) :=
    fun () => hDblWord
  clear hDblWord
  sep_step from (x, (totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x)) + r)
  clear hDblLen
  have hDblWord := hDblWordBox ()
  sep_step
  subst hL_1
  sep_step
  have hv0_le : v0 ≤ h + 2 + sp := by wr_omega
  have hblk0 : (h + 2 ↦ L) * Assn.block (h + 2 + 1) (v0 - (h + 2 + 1)) ≤ Assn.block (h + 2) (v0 - (h + 2)) := by
    have h1 : (h + 2 ↦ L) ≤ Assn.block (h + 2) 1 := by
      simpa [Assn.list] using Assn.list_le_block (a := h + 2) (l := [L]) rfl
    calc (h + 2 ↦ L) * Assn.block (h + 2 + 1) (v0 - (h + 2 + 1))
        ≤ Assn.block (h + 2) 1 * Assn.block (h + 2 + 1) (v0 - (h + 2 + 1)) := Assn.mul_le_mul_of_le h1 le_rfl
      _ = Assn.block (h + 2) (v0 - (h + 2)) := by rw [← Assn.block_add]; congr 1; wr_omega
  sep_apply hblk0
  have hrem0_ge : L + L * sp ≤ totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) := by
    have : (L + 1) * sp = L * sp + sp := by ring
    wr_omega
  have hfree0 : Assn.free v0 ((totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x)) + r) =
      Assn.free v0 L * Assn.free (v0 + L) (L * sp + ((totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) - L - L * sp) + r)) := by
    rw [show (totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x)) + r =
      L + (L * sp + ((totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) - L - L * sp) + r)) by wr_omega,
      Assn.free_add']
  sep_apply hfree0
  wr_set tailR := (totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) - L - L * sp) + r
  sep_step
  subst hhp
  sep_step
  sep_apply (show Assn.free v0 L ≤ Assn.list v0 ((fList x).take 0) * Assn.free (v0 + 0) (L - 0) *
      Assn.block (v0 + L) (v0 + L - (v0 + L)) by simp)
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    let hp_ := st.1; let i_ := st.2.1; let xi_ := st.2.2.1; let v1_ := st.2.2.2
    ⟨[lenPtr, wordPtr, x, h, v0, L, v0, hp_, i_, xi_, v1_],
      i_ ≤ L ∧ v0 + L ≤ hp_ ∧ hp_ ≤ v0 + L + i_ * sp,
      (L - i_) * (prDoublingCost mcap + 120) + 60,
      [Assn.list lenPtr (compileCode cLen),
       Assn.list wordPtr (compileCode cWord),
       h ↦ 0, h + 1 ↦ 0,
       Assn.block (h + 2) (v0 - (h + 2)),
       Assn.list v0 ((fList x).take i_),
       Assn.free (v0 + i_) (L - i_),
       Assn.block (v0 + L) (hp_ - (v0 + L)),
       Assn.free hp_ ((L - i_) * sp + tailR)]⟩)
    (fun st => L - st.2.1) from (v0 + L, 0, 0, 0) with ⟨hp_, i_, xi_, v1_⟩
  · have hi_lt : i_ < L := by wr_omega
    obtain ⟨hpair_le, hwc_le⟩ := hmcap_word i_ hi_lt
    have hsp_w : prDoublingSpace (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i_)) ≤ sp :=
      prDoublingSpace_mono hwc_le
    have hct_w : prDoublingCost (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i_)) ≤ prDoublingCost mcap :=
      prDoublingCost_mono hwc_le
    have hpair_fit : Nat.pair x i_ < 2 ^ w := by wr_omega
    have hlen_take : ((fList x).take i_).length = i_ := List.length_take_of_le (by wr_omega)
    have hhp_bound : hp_ + (L - i_) * sp + tailR ≤ h + totSp + r := by
      have : i_ * sp + (L - i_) * sp = L * sp := by rw [← Nat.add_mul, Nat.add_sub_of_le (by wr_omega)]
      dsimp only [tailR]; wr_omega
    sep_step from (x, i_)
    have hrem_i : (L - i_) * sp + tailR =
        prDoublingSpace (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i_)) +
        ((L - (i_ + 1)) * sp + ((sp - prDoublingSpace (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i_))) + tailR)) := by
      have : (L - i_) * sp = sp + (L - (i_ + 1)) * sp := by
        rw [show L - i_ = 1 + (L - (i_ + 1)) by wr_omega, Nat.add_mul, Nat.one_mul]
      wr_omega
    rw [hrem_i]
    sep_step from (Nat.pair x i_, (L - (i_ + 1)) * sp + ((sp - prDoublingSpace (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i_))) + tailR))
    have hval_eq : (fList (Nat.pair x i_).unpair.1).getD (Nat.pair x i_).unpair.2 0 = (fList x).getD i_ 0 := by
      rw [Nat.unpair_pair]
    rw [hval_eq]
    have hval_le_w : (fList x).getD i_ 0 < 2 ^ w := by
      have h1 := le_codeCap_output cWord hWord (Nat.pair x i_)
      rw [Nat.unpair_pair] at h1; dsimp only at h1; wr_omega
    have hfree_head : Assn.free (v0 + i_) (L - i_) = (v0 + i_ ↦ 0) * Assn.free (v0 + (i_ + 1)) (L - (i_ + 1)) := by
      rw [show L - i_ = (L - (i_ + 1)) + 1 by wr_omega, Assn.free_succ,
        show v0 + i_ + 1 = v0 + (i_ + 1) by wr_omega]
    sep_apply hfree_head
    sep_step
    have hcomb_out : Assn.list v0 ((fList x).take i_) * (v0 + i_ ↦ (fList x).getD i_ 0) =
        Assn.list v0 ((fList x).take (i_ + 1)) := by
      rw [List.take_succ_eq_append_getElem hi_lt, List.getD_eq_getElem _ 0 hi_lt,
        Assn.list_append, hlen_take, Assn.list_singleton]
    have hcomb_blk : Assn.block (v0 + L) (hp_ - (v0 + L)) * (hp_ ↦ (fList x).getD i_ 0) *
        Assn.block (hp_ + 1) (v1 - (hp_ + 1)) ≤ Assn.block (v0 + L) (v1 - (v0 + L)) := by
      have h1 : (hp_ ↦ (fList x).getD i_ 0) ≤ Assn.block hp_ 1 := by
        simpa [Assn.list] using Assn.list_le_block (a := hp_) (l := [(fList x).getD i_ 0]) rfl
      have hb1 : Assn.block (v0 + L) (hp_ - (v0 + L)) * Assn.block hp_ 1 =
          Assn.block (v0 + L) (hp_ + 1 - (v0 + L)) := by
        have h := Assn.block_add (v0 + L) (hp_ - (v0 + L)) 1
        rw [Nat.add_sub_of_le (by wr_omega)] at h
        rw [← h]; congr 1; wr_omega
      have hb2 : Assn.block (v0 + L) (hp_ + 1 - (v0 + L)) * Assn.block (hp_ + 1) (v1 - (hp_ + 1)) =
          Assn.block (v0 + L) (v1 - (v0 + L)) := by
        have h := Assn.block_add (v0 + L) (hp_ + 1 - (v0 + L)) (v1 - (hp_ + 1))
        rw [Nat.add_sub_of_le (by wr_omega)] at h
        rw [← h]; congr 1; wr_omega
      calc Assn.block (v0 + L) (hp_ - (v0 + L)) * (hp_ ↦ (fList x).getD i_ 0) * Assn.block (hp_ + 1) (v1 - (hp_ + 1))
          ≤ Assn.block (v0 + L) (hp_ - (v0 + L)) * Assn.block hp_ 1 * Assn.block (hp_ + 1) (v1 - (hp_ + 1)) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) le_rfl
        _ = Assn.block (v0 + L) (v1 - (v0 + L)) := by rw [hb1, hb2]
    have hdrop_extra : Assn.free v1 ((L - (i_ + 1)) * sp + ((sp - prDoublingSpace (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i_))) + tailR)) ≤
        Assn.free v1 ((L - (i_ + 1)) * sp + tailR) * Assn.gc := by
      rw [show (L - (i_ + 1)) * sp + ((sp - prDoublingSpace (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i_))) + tailR) =
            ((L - (i_ + 1)) * sp + tailR) + (sp - prDoublingSpace (codeCap cWord (fun z => ⟨(fList z.unpair.1).getD z.unpair.2 0, by rw [hWord]; exact Part.mem_some _⟩) (Nat.pair x i_))) by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    sep_apply hcomb_out.le
    sep_apply hcomb_blk
    sep_apply hdrop_extra
    sep_step
    have hsp_inc : (i_ + 1) * sp = i_ * sp + sp := by ring
    have hcost_dec : (L - i_) * (prDoublingCost mcap + 120) =
        (L - (i_ + 1)) * (prDoublingCost mcap + 120) + (prDoublingCost mcap + 120) := by
      rw [show L - i_ = (L - (i_ + 1)) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step
  · have hi_eq : i_ = L := by wr_omega
    subst hi_eq
    simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add, Assn.free_zero]
    rw [List.take_length]
    have hdrop_fin : Assn.free hp_ tailR ≤ Assn.free hp_ r * Assn.gc := by
      dsimp only [tailR]
      rw [show (totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) - L - L * sp) + r =
            r + (totSp - 2 - prDoublingSpace (codeCap cLen (fun n => ⟨(fList n).length, by rw [hLen]; exact Part.mem_some _⟩) x) - L - L * sp) by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    sep_apply hdrop_fin
    sep_step
    sep_step
    have : (L + 1) * sp = L * sp + sp := by ring
    sep_step
  · simp only [Nat.sub_zero]
    rw [mul_comm]
    refine Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc ?_)
    have hmul_cost : (L + 1) * (prDoublingCost mcap + 120) =
        L * (prDoublingCost mcap + 120) + (prDoublingCost mcap + 120) := by ring
    have hcost_eq' : (prEmitListDoublingCost cLen cWord hLen hWord x : ℤ) =
        ((L + 1) * (prDoublingCost mcap + 120) + 120 : ℕ) := rfl
    rw [hcost_eq', hmul_cost]; push_cast; simp only [sub_zero]; wr_omega

/-- Shared post-encoding capped threshold check built directly on `partrecEmitConstProc` and `prRunCapped`. -/
wram_def prFitsAfterEnc (emitTblP cappedP tblLen : ℕ) (x, N, hp) {
  tblPtr := hp + 6
  z := emitTblP(tblPtr)
  ok := cappedP(tblPtr, N, x, tblPtr + tblLen, hp + 1)
  if ok == 0 {
    mem[hp] := 0
    return tblPtr + tblLen + 4 * N
  }
  v := mem[hp + 2]
  if N < v {
    mem[hp] := 0
  } else {
    mem[hp] := 1
  }
  return tblPtr + tblLen + 4 * N
}

def prFitsAfterEncSpec (w : ℕ) (c : Code) {f : ℕ → ℕ}
    (hcf : ∀ x, c.eval x = Part.some (f x)) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (x, N, r) args => ⨆ hp : ℕ,
    let tbl := compileCode c
    ⌜args = [x, N, hp] ∧
      10 ≤ N ∧ x ≤ N ∧ tbl.length ≤ N ∧ (∀ y ∈ tbl, y < 2 ^ w) ∧
      hp + 6 + tbl.length + 4 * N + r < 2 ^ w ∧ 3 * N + 10 < 2 ^ w⌝ *
    Assn.free hp (6 + tbl.length + 4 * N + r) *
    $ ((prRunCappedCost N + 6 * tbl.length + 120 : ℕ) : ℤ)
  post := fun (x, N, r) args ret => ⨆ hp : ℕ,
    let tbl := compileCode c
    let htot : ∀ n, ∃ v, v ∈ c.eval n := fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩
    ⌜args = [x, N, hp] ∧ ret = hp + 6 + tbl.length + 4 * N⌝ *
    (hp ↦ (if f x ≤ N ∧ codeCap c htot x ≤ N then 1 else 0)) *
    Assn.block (hp + 1) (ret - (hp + 1)) *
    Assn.free ret r

theorem prFitsAfterEnc_meets {w : ℕ} {prog : Program} {pF emitTblP cappedP : ℕ}
    (c : Code) {f : ℕ → ℕ} (hcf : ∀ x, c.eval x = Part.some (f x))
    (hp : prog.procs[pF]? = some (prFitsAfterEnc emitTblP cappedP (compileCode c).length))
    (hEmit : Meets w prog emitTblP ((partrecEmitConstSpec w (compileCode c)).withCost fun _ _ => 6 * (compileCode c).length + 10))
    (hCap : Meets w prog cappedP ((prRunCappedSpec w).withCost fun x _ => prRunCappedCost x.2.1)) :
    Meets w prog pF (prFitsAfterEncSpec w c hcf) := by
  sep_enter ⟨x, N, r⟩ with hN10 hxN htblN htblW hhpW h3N
  wr_set tbl := compileCode c
  wr_set htot : ∀ n, ∃ v, v ∈ c.eval n := fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩
  have hsplit : Assn.free hp_1 (6 + tbl.length + 4 * N + r) =
      (hp_1 ↦ 0) * Assn.list (hp_1 + 1) [0, 0, 0] * Assn.list (hp_1 + 4) [0, 0] *
      Assn.free (hp_1 + 6) tbl.length *
      Assn.list (hp_1 + 6 + tbl.length) (List.replicate (4 * N) 0) *
      Assn.free (hp_1 + 6 + tbl.length + 4 * N) r := by
    rw [show 6 + tbl.length + 4 * N + r = 6 + (tbl.length + (4 * N + r)) by wr_omega,
      free_split_1_3_2, Assn.free_add', Assn.free_add]
    ac_rfl
  sep_apply hsplit
  sep_step
  sep_step from ()
  have htv : TableValid tbl := tableValid_compileCode c
  have hgt2 : 2 < tbl.length := (codeAt_compileCode c).lt_length
  sep_step from (tbl, N, x, List.replicate (4 * N) 0, 0, 0, 0, 0, 0)
  have hmerge : ∀ (S' : List ℕ) (_hSl : S'.length = 4 * N) (m0' v0 m2' u0' u1' : ℕ),
      Assn.list (hp_1 + 6) tbl * Assn.list (hp_1 + 6 + tbl.length) S' *
      Assn.list (hp_1 + 1) [m0', v0, m2'] * Assn.list (hp_1 + 4) [u0', u1'] ≤
      Assn.block (hp_1 + 1) (hp_1 + 6 + tbl.length + 4 * N - (hp_1 + 1)) := by
    intro S' hSl m0' v0 m2' u0' u1'
    have hre : Assn.list (hp_1 + 6) tbl * Assn.list (hp_1 + 6 + tbl.length) S' *
        Assn.list (hp_1 + 1) [m0', v0, m2'] * Assn.list (hp_1 + 4) [u0', u1'] =
        (Assn.list (hp_1 + 1) [m0', v0, m2'] * Assn.list (hp_1 + 4) [u0', u1']) *
        (Assn.list (hp_1 + 6) tbl * Assn.list (hp_1 + 6 + tbl.length) S') := by ac_rfl
    rw [hre]
    calc _ ≤ (Assn.block (hp_1 + 1) 3 * Assn.block (hp_1 + 4) 2) *
          (Assn.block (hp_1 + 6) tbl.length * Assn.block (hp_1 + 6 + tbl.length) (4 * N)) :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl))
            (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block hSl))
      _ = Assn.block (hp_1 + 1) (hp_1 + 6 + tbl.length + 4 * N - (hp_1 + 1)) := by
          rw [show hp_1 + 4 = (hp_1 + 1) + 3 by wr_omega, ← Assn.block_add,
            ← Assn.block_add, show hp_1 + 6 = (hp_1 + 1) + (3 + 2) by wr_omega, ← Assn.block_add]
          congr 1; wr_omega
  sep_step with hok0
  · have hnone : runCode tbl N x = Option.none := by
      rcases (by assumption : (ok = 1 ∧ _) ∨ (ok = 0 ∧ _)) with ⟨h1, _⟩ | ⟨_, h⟩
      · wr_omega
      · exact h
    have hgt : ¬ (f x ≤ N ∧ codeCap c htot x ≤ N) := fun ⟨_, hle⟩ => by
      have := runCode_of_ge_codeCap hcf hle
      rw [this] at hnone; simp at hnone
    sep_step
    sep_step
    sep_apply (hmerge S' (by assumption) m0' v m2' u0' u1')
    have h0 : (hp_1 ↦ 0) = (hp_1 ↦ (if f x ≤ N ∧ codeCap c htot x ≤ N then 1 else 0)) := by rw [ite_eq_right hgt]
    sep_apply h0
    sep_step
  sep_step
  have hsome : runCode tbl N x = some v := by
    rcases (by assumption : (ok = 1 ∧ _) ∨ (ok = 0 ∧ _)) with ⟨_, h⟩ | ⟨h0, _⟩
    · exact h
    · wr_omega
  have hv_eq : v = f x := by
    have hsnd := runCode_sound hsome; rw [hcf] at hsnd; exact Part.mem_some_iff.mp hsnd
  have hcap_le : codeCap c htot x ≤ N := by
    by_contra hlt
    have := runCode_of_lt_codeCap htot (show N < codeCap c htot x by wr_omega)
    rw [this] at hsome; simp at hsome
  sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at *
  sep_step with hNv
  · have hgt : ¬ (f x ≤ N ∧ codeCap c htot x ≤ N) := fun ⟨h1, _⟩ => by wr_omega
    sep_step
    sep_apply (hmerge S' (by assumption) m0' v m2' u0' u1')
    have h0 : (hp_1 ↦ 0) = (hp_1 ↦ (if f x ≤ N ∧ codeCap c htot x ≤ N then 1 else 0)) := by rw [ite_eq_right hgt]
    sep_apply h0
    sep_step
  · have hok_both : f x ≤ N ∧ codeCap c htot x ≤ N := ⟨by wr_omega, hcap_le⟩
    sep_step
    sep_apply (hmerge S' (by assumption) m0' v m2' u0' u1')
    have h1 : (hp_1 ↦ 1) = (hp_1 ↦ (if f x ≤ N ∧ codeCap c htot x ≤ N then 1 else 0)) := by rw [ite_eq_left hok_both]
    sep_apply h1
    sep_step

wram_def prFits2Body (shrP pairP afterEncP : ℕ) (a, d, N, hp) {
  q := shrP(N)
  if q == 0 {
    mem[hp] := 0
    return hp + 1
  }
  if N < a {
    mem[hp] := 0
    return hp + 1
  }
  if N < d {
    mem[hp] := 0
    return hp + 1
  }
  x := pairP(a, d, N)
  if N < x {
    mem[hp] := 0
    return hp + 1
  }
  res := afterEncP(x, N, hp)
  return res
}

set_option maxHeartbeats 1200000 in
/-- **Unconditional `thresholdFitsSpec2` builder:** for ANY computable `θ_raw : ℕ × ℕ → ℕ`, there
exist a computable `θ ≥ θ_raw`, an `AlmostLinear` `T_f` bounded by `fitsSpace2 dT`, and a
deterministic linkable `Module String` with entry `fitsEntry` meeting `thresholdFitsSpec2 w θ 5 T_f`
at every word size `w`. -/
theorem codeEval_fitsEntry2 {θ_raw : ℕ × ℕ → ℕ} (hθ : Computable θ_raw) :
    ∃ (θ : ℕ × ℕ → ℕ) (dT : ℕ) (T_f : ℕ × ℕ → ℕ → ℕ),
      Computable θ ∧ AlmostLinear T_f ∧ (∀ a d N, T_f (a, d) N ≤ fitsSpace2 dT a d N) ∧
      (∀ p, θ_raw p ≤ θ p) ∧
      ∃ (mod : Module String) (fitsEntry : String),
        mod.NoRand ∧ mod.names.Nodup ∧ fitsEntry ∈ mod.names ∧
        ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
          Meets w prog (idx fitsEntry) (thresholdFitsSpec2 w θ 5 T_f) := by
  have hf_comp : Computable (fun x : ℕ => θ_raw x.unpair) := hθ.comp Primrec.unpair.to_comp
  obtain ⟨c, hcf⟩ := exists_code_of_computable hf_comp
  let tbl := compileCode c
  let kRaw := max 10 (max tbl.length (tbl.foldr max 0 + 1))
  let kBits := Nat.log 2 kRaw + 1
  let kPow := 2 ^ kBits
  have hkRaw_lt : kRaw < kPow := Nat.lt_pow_succ_log_self (by wr_omega) kRaw
  have hkPow_ge : 10 < kPow := lt_of_le_of_lt (le_max_left _ _) hkRaw_lt
  have htbl_len_lt : tbl.length < kPow :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hkRaw_lt
  have htbl_vals_lt : ∀ y ∈ tbl, y < kPow := fun y hy =>
    lt_of_le_of_lt (le_trans (Nat.le_succ_of_le (list_le_foldr_max tbl y hy))
      (le_trans (le_max_right _ _) (le_max_right _ _))) hkRaw_lt
  let htot : ∀ x, ∃ v, v ∈ c.eval x := fun x => ⟨θ_raw x.unpair, by rw [hcf]; exact Part.mem_some _⟩
  let θ : ℕ × ℕ → ℕ := fun t =>
    max kPow (max t.1 (max t.2 (max (Nat.pair t.1 t.2)
      (max (θ_raw t) (codeCap c htot (Nat.pair t.1 t.2))))))
  have hθ_comp : Computable θ := by
    have hmax {g1 g2 : ℕ × ℕ → ℕ} (hg1 : Computable g1) (hg2 : Computable g2) :
        Computable (fun t => max (g1 t) (g2 t)) := by
      have heq : (fun t => max (g1 t) (g2 t)) = fun t => g1 t + (g2 t - g1 t) := by funext t; wr_omega
      rw [heq]; exact Primrec.nat_add.to_comp.comp hg1 (Primrec.nat_sub.to_comp.comp hg2 hg1)
    exact hmax (Computable.const kPow)
      (hmax Computable.fst
        (hmax Computable.snd
          (hmax Primrec₂.natPair.to_comp
            (hmax hθ ((computable_codeCap c htot).comp Primrec₂.natPair.to_comp)))))
  let C0 : ℕ := 5 * kBits + 6 * tbl.length + 1400
  let T_f : ℕ × ℕ → ℕ → ℕ := fun _ N =>
    prRunCappedCost N + 5 * kBits + 6 * tbl.length + prPairCapCost + 600
  have hTf_le_linlog : ∀ (q : ℕ × ℕ) (N : ℕ),
      T_f q N ≤ 1400 * (N + 1) * (Nat.log 2 (N + 2) + 1) + C0 := by
    intro _ N
    unfold T_f C0 prRunCappedCost prStepCost prUnpairCost prSqrtCost prPairCapCost
    have h1 : 1 ≤ Nat.log 2 (N + 2) + 1 := by wr_omega
    have h2 : (N + 1) * (60 * (Nat.log 2 (N + 2) + 1) + 60 + 60 + 2 * 80 + 350 + 80) ≤
        700 * (N + 1) * (Nat.log 2 (N + 2) + 1) + 700 * (N + 1) := by wr_nlinarith
    have h3 : 700 * (N + 1) ≤ 700 * (N + 1) * (Nat.log 2 (N + 2) + 1) := by wr_nlinarith
    wr_nlinarith
  have hTf_al : AlmostLinear T_f :=
    AlmostLinear.of_le hTf_le_linlog (AlmostLinear.linear_log 1400 C0)
  let dT : ℕ := Nat.log 2 (1400 + C0) + 2
  have hTf_poly : ∀ a d N, T_f (a, d) N ≤ fitsSpace2 dT a d N := by
    intro a d N
    have hlog : Nat.log 2 (N + 2) + 1 ≤ N + 2 := by
      have h1 := Nat.log_lt_of_lt_pow (by wr_omega : N + 2 ≠ 0) (Nat.lt_two_pow_self (n := N + 2))
      wr_omega
    have hsq : 1400 * (N + 1) * (Nat.log 2 (N + 2) + 1) + C0 ≤ (1400 + C0) * ((N + 2) ^ 2) := by
      have h1 : (N + 1) * (Nat.log 2 (N + 2) + 1) ≤ (N + 2) * (N + 2) :=
        Nat.mul_le_mul (by wr_omega) hlog
      have h2 : 1 ≤ (N + 2) ^ 2 := by rw [sq]; wr_nlinarith
      rw [sq] at h2 ⊢; wr_nlinarith
    have hC_pow : 1400 + C0 ≤ (a + d + N + 2) ^ (Nat.log 2 (1400 + C0) + 1) :=
      le_trans (le_of_lt (Nat.lt_pow_succ_log_self (by decide) (1400 + C0)))
        (Nat.pow_le_pow_left (by wr_omega) _)
    have hN2 : (N + 2) ^ 2 ≤ (a + d + N + 2) ^ 2 := Nat.pow_le_pow_left (by wr_omega) 2
    calc T_f (a, d) N ≤ 1400 * (N + 1) * (Nat.log 2 (N + 2) + 1) + C0 := hTf_le_linlog (a, d) N
      _ ≤ (1400 + C0) * ((N + 2) ^ 2) := hsq
      _ ≤ (a + d + N + 2) ^ (Nat.log 2 (1400 + C0) + 1) * (a + d + N + 2) ^ 2 := Nat.mul_le_mul hC_pow hN2
      _ = fitsSpace2 dT a d N := by rw [← pow_add]; rfl
  let fitsMod : Module String :=
    ⟨partrecCoreMod.procs ++
      [("prFits2Shr", fun _ => shrPow2Proc kBits),
       ("prFits2Tbl", fun _ => partrecEmitConstProc tbl),
       ("prFits2After", fun idx => prFitsAfterEnc (idx "prFits2Tbl") (idx "prRunCapped") tbl.length),
       ("prFits2", fun idx => prFits2Body (idx "prFits2Shr") (idx "prPairCap") (idx "prFits2After"))]⟩
  refine ⟨θ, dT, T_f, hθ_comp, hTf_al, hTf_poly,
    fun p => le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))),
    fitsMod, "prFits2", ?_, ?_, ?_, ?_⟩
  · intro q hq idx
    simp only [fitsMod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | rfl | rfl | rfl
    · exact partrecCoreMod_noRand q hq idx
    · exact shrPow2Proc_noRand _
    · exact partrecEmitConstProc_noRand _
    · unfold prFitsAfterEnc; wram_no_rand
    · unfold prFits2Body; wram_no_rand
  · simp only [fitsMod, Module.names, partrecCoreMod, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    exact nodup_of_check (by decide)
  · simp [fitsMod, Module.names, partrecCoreMod]
  · intro w prog idx hpl
    have hcore := partrecCoreMod_meets (w := w) (fun n b hq => hpl n b (by first | mem_step | simp [fitsMod, hq]))
    have hpair := hcore.2.1
    have hcap := hcore.2.2.2.2.2.1
    have hshr := shrPow2Proc_meets (w := w) kBits (hp := hpl "prFits2Shr" (fun _ => shrPow2Proc kBits) (by first | mem_step | simp [fitsMod]))
    have hemit := partrecEmitConstProc_meets (w := w) (hp := hpl "prFits2Tbl" (fun _ => partrecEmitConstProc tbl) (by first | mem_step | simp [fitsMod]))
    have hafter := prFitsAfterEnc_meets (w := w) c hcf
      (hp := hpl "prFits2After" (fun i => prFitsAfterEnc (i "prFits2Tbl") (i "prRunCapped") tbl.length) (by first | mem_step | simp [fitsMod]))
      hemit hcap
    have hproc := hpl "prFits2" (fun i => prFits2Body (i "prFits2Shr") (i "prPairCap") (i "prFits2After")) (by first | mem_step | simp [fitsMod])
    sep_enter ⟨a, d, N, r⟩ with hspW
    have hsp_ge3 : (a + d + N + 2) ^ 3 ≤ fitsSpace2 5 a d N := by
      unfold fitsSpace2; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have hsp_ge8 : 8 ≤ fitsSpace2 5 a d N := by
      have : 2 ^ 3 ≤ (a + d + N + 2) ^ 3 := Nat.pow_le_pow_left (by wr_omega) 3
      wr_omega
    have hN_lt_sp : N < fitsSpace2 5 a d N := by
      have h1 : (N + 2) ^ 1 ≤ (a + d + N + 2) ^ 3 :=
        le_trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)) (Nat.pow_le_pow_left (by wr_omega) 3)
      rw [pow_one] at h1; wr_omega
    have hhp1_split : Assn.free hp (fitsSpace2 5 a d N + r) =
        (hp ↦ 0) * Assn.free (hp + 1) (fitsSpace2 5 a d N - 1 + r) := by
      rw [show fitsSpace2 5 a d N + r = (fitsSpace2 5 a d N - 1 + r) + 1 by wr_omega, Assn.free_succ]
    have hret0_assn : ∀ (hgt : ¬ θ (a, d) ≤ N),
        (hp ↦ 0) * Assn.free (hp + 1) (fitsSpace2 5 a d N - 1 + r) ≤
          (hp ↦ (if θ (a, d) ≤ N then 1 else 0)) * Assn.block (hp + 1) (hp + 1 - (hp + 1)) *
          Assn.free (hp + 1) r * Assn.gc := by
      intro hgt
      rw [ite_eq_right hgt, Nat.sub_self, Assn.block_zero, mul_one,
        show fitsSpace2 5 a d N - 1 + r = r + (fitsSpace2 5 a d N - 1) by wr_omega, Assn.free_add']
      calc (hp ↦ 0) * (Assn.free (hp + 1) r * Assn.free (hp + 1 + r) (fitsSpace2 5 a d N - 1))
          = (hp ↦ 0) * Assn.free (hp + 1) r * Assn.free (hp + 1 + r) (fitsSpace2 5 a d N - 1) := by ac_rfl
        _ ≤ (hp ↦ 0) * Assn.free (hp + 1) r * Assn.gc :=
            Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    sep_step from N -- q := shrP(N)
    subst q
    sep_step with hq0 -- if q == 0
    · have hN_lt_kPow : N < kPow := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos kBits)).mp hq0
      have hgt : ¬ θ (a, d) ≤ N := by have : kPow ≤ θ (a, d) := le_max_left _ _; wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0_assn hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    have hkPow_le_N : kPow ≤ N := by
      by_contra hlt; exact hq0 ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos kBits)).mpr (by wr_omega))
    have hsp_big : 6 + tbl.length + 4 * N < fitsSpace2 5 a d N := by
      have h3 : (N + 2) ^ 3 ≤ (a + d + N + 2) ^ 3 := Nat.pow_le_pow_left (by wr_omega) 3
      have hN11 : 11 ≤ N := by wr_omega
      have hcub_eq : (N + 2) ^ 3 = (N + 2) * (N + 2) * (N + 2) := by ring
      have hcub : 6 + N + 4 * N < (N + 2) ^ 3 := by rw [hcub_eq]; wr_nlinarith
      wr_omega
    sep_step with hNa
    · have hgt : ¬ θ (a, d) ≤ N := by
        have : a ≤ θ (a, d) := le_trans (le_max_left _ _) (le_max_right _ _); wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0_assn hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    sep_step with hNd
    · have hgt : ¬ θ (a, d) ≤ N := by
        have : d ≤ θ (a, d) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)); wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0_assn hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    sep_step from (a, d, N) -- x := pairP(a, d, N)
    subst x
    sep_step with hNx
    · have hx_gt : ¬ Nat.pair a d ≤ N := by split_ifs at hNx <;> wr_omega
      have hgt : ¬ θ (a, d) ≤ N := by
        have h2 : Nat.pair a d ≤ θ (a, d) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
        wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0_assn hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    have hx_le : Nat.pair a d ≤ N := by split_ifs at hNx <;> wr_omega
    have hx_eq : (if Nat.pair a d ≤ N then Nat.pair a d else N + 1) = Nat.pair a d := ite_eq_left hx_le
    have h3N : 3 * N + 10 < 2 ^ w := by wr_omega
    have htbl_vals_w : ∀ y ∈ tbl, y < 2 ^ w := fun y hy => lt_of_lt_of_le (htbl_vals_lt y hy) (by wr_omega)
    have hfr_eq : Assn.free hp (fitsSpace2 5 a d N + r) =
        Assn.free hp (6 + tbl.length + 4 * N + (fitsSpace2 5 a d N - (6 + tbl.length + 4 * N) + r)) := by
      congr 1; wr_omega
    have htbl_len : (compileCode c).length = tbl.length := rfl
    sep_apply hfr_eq
    sep_step from (Nat.pair a d, N, fitsSpace2 5 a d N - (6 + tbl.length + 4 * N) + r)
    have hcond_iff : (θ_raw (Nat.pair a d).unpair ≤ N ∧ codeCap c htot (Nat.pair a d) ≤ N) ↔ θ (a, d) ≤ N := by
      rw [Nat.unpair_pair]; dsimp only [θ]; wr_omega
    have hpt_eq : (hp ↦ (if θ_raw (Nat.pair a d).unpair ≤ N ∧ codeCap c htot (Nat.pair a d) ≤ N then 1 else 0)) =
        (hp ↦ (if θ (a, d) ≤ N then 1 else 0)) := by rw [if_congr hcond_iff rfl rfl]
    have hdrop_end : Assn.free res (fitsSpace2 5 a d N - (6 + tbl.length + 4 * N) + r) ≤
        Assn.free res r * Assn.gc := by
      rw [show fitsSpace2 5 a d N - (6 + tbl.length + 4 * N) + r =
            r + (fitsSpace2 5 a d N - (6 + tbl.length + 4 * N)) by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    sep_apply hpt_eq
    sep_apply hdrop_end
    sep_step
    · dsimp only [T_f, tbl]; push_cast; wr_omega

end MinorDecomp
