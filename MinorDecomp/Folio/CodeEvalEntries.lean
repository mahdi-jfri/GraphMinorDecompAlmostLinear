module

public import MinorDecomp.Folio.CodeEvalAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional `rootedBoundSpec` and `thresholdFitsSpec2` builders from `CodeEvalAlgo`
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep
open Nat.Partrec (Code)

/-! ## Section 4: `codeEval_boundEntry` (`rootedBoundSpec`) and `codeEval_fitsEntry2` (`thresholdFitsSpec2`) -/

/-- Doubling-fuel evaluator for `rootedBoundSpec w m T_m`. -/
wram_def ceBoundMainProg (evalP : ℕ) (a, hp) {
  st := hp + 1
  F := 1
  done := 0
  while done == 0 {
    mem[st + 2] := F
    ok := evalP(F + 1, a, st)
    if ok == 1 {
      v := mem[st + 1]
      mem[hp] := v
      done := 1
    } else {
      F := F + F
    }
  }
  return hp + 6
}

/-- Minimal `F ≥ 1` such that `beval F (F + 1) c a` succeeds. -/
noncomputable def minFuelBound (c : Code) (hTotal : ∀ a, ∃ y, y ∈ c.eval a) (a : ℕ) : ℕ :=
  Nat.find (show ∃ F, 1 ≤ F ∧ (beval F (F + 1) c a).1.isSome from by
    obtain ⟨y, hy⟩ := hTotal a
    obtain ⟨F0, hF0⟩ := beval_complete c hy
    refine ⟨max F0 1, le_max_right _ _, ?_⟩
    rw [hF0 (max F0 1) (le_max_left _ _) (max F0 1 + 1) (by wr_omega)]; rfl)

private lemma ceAdd {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  (Primrec₂.to_comp Primrec.nat_add).comp hf hg

private lemma ceSub {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x - g x) :=
  (Primrec₂.to_comp Primrec.nat_sub).comp hf hg

private lemma ceMul {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  (Primrec₂.to_comp Primrec.nat_mul).comp hf hg

theorem computable_minFuelBound (c : Code) (hTotal : ∀ a, ∃ y, y ∈ c.eval a) :
    Computable (minFuelBound c hTotal) := by
  have hpred := compAnd (compLe (Computable.const 1) Computable.snd)
    (compLt (Computable.const 0)
      (Computable.fst.comp ((computable_encodeOptFuel_beval c).comp
        (Computable.pair
          (Computable.pair Computable.snd (ceAdd Computable.snd (Computable.const 1)))
          Computable.fst))))
  have hfind : Partrec (fun a => Nat.rfind fun F =>
      Part.some (decide (1 ≤ F ∧ 0 < (encodeOptFuel (beval F (F + 1) c a)).1))) :=
    Partrec.rfind hpred.partrec
  have hdom : ∀ a, (Nat.rfind fun F => Part.some (decide (1 ≤ F ∧ 0 < (encodeOptFuel (beval F (F + 1) c a)).1))).Dom := by
    intro a
    refine Nat.rfind_dom.mpr ?_
    obtain ⟨y, hy⟩ := hTotal a
    obtain ⟨F0, hF0⟩ := beval_complete c hy
    refine ⟨max F0 1, ?_, fun {_} _ => trivial⟩
    simp only [Part.mem_some_iff, eq_comm (a := true), decide_eq_true_eq]
    refine ⟨le_max_right _ _, ?_⟩
    rw [encodeOptFuel_eq_fst, hF0 (max F0 1) (le_max_left _ _) (max F0 1 + 1) (by wr_omega)]
    exact Nat.succ_pos _
  refine (Computable.of_eq (f := fun a => (Nat.rfind fun F =>
      Part.some (decide (1 ≤ F ∧ 0 < (encodeOptFuel (beval F (F + 1) c a)).1))).get (hdom a)) ?_ ?_)
  · exact hfind.of_eq fun a => Part.eq_some_iff.mpr (Part.get_mem (hdom a))
  · intro a
    have hmem := Nat.mem_rfind.mp (Part.get_mem (hdom a))
    simp only [Part.mem_some_iff, eq_comm (a := true), eq_comm (a := false),
      decide_eq_true_eq, decide_eq_false_iff_not] at hmem
    unfold minFuelBound
    symm
    apply le_antisymm
    · apply Nat.find_min'
      refine ⟨hmem.1.1, ?_⟩
      cases h : (beval _ _ c a).1 with
      | none => rw [encodeOptFuel_eq_fst, h] at hmem; dsimp only at hmem; wr_omega
      | some y => rfl
    · by_contra hlt
      have hspec := Nat.find_spec (show ∃ F, 1 ≤ F ∧ (beval F (F + 1) c a).1.isSome from by
        obtain ⟨y, hy⟩ := hTotal a; obtain ⟨F0, hF0⟩ := beval_complete c hy
        refine ⟨max F0 1, le_max_right _ _, ?_⟩
        rw [hF0 (max F0 1) (le_max_left _ _) (max F0 1 + 1) (by wr_omega)]; rfl)
      have hbad := @hmem.2 (minFuelBound c hTotal a) (by unfold minFuelBound; wr_omega)
      cases h : (beval (minFuelBound c hTotal a) (minFuelBound c hTotal a + 1) c a).1 with
      | none => unfold minFuelBound at h; rw [h] at hspec; simp at hspec
      | some y => exact hbad ⟨hspec.1, by rw [encodeOptFuel_eq_fst, h]; exact Nat.succ_pos _⟩

/-- Evaluation budget `T_m` for `ceBoundMainProg`: covers `(2 * F_min + 4)^2` (for word width)
plus `O_c(F_min)` steps. -/
noncomputable def boundEvalBudget (c : Code) (hTotal : ∀ a, ∃ y, y ∈ c.eval a) (a : ℕ) : ℕ :=
  let F := minFuelBound c hTotal a
  (2 * F + 6) * (2 * F + 6) + (codeCost c + 200) * (4 * F + 4) + 300

theorem computable_boundEvalBudget (c : Code) (hTotal : ∀ a, ∃ y, y ∈ c.eval a) :
    Computable (boundEvalBudget c hTotal) := by
  have hF := computable_minFuelBound c hTotal
  have h2F6 : Computable (fun a => 2 * minFuelBound c hTotal a + 6) :=
    ceAdd (ceMul (Computable.const 2) hF) (Computable.const 6)
  have h4F4 : Computable (fun a => 4 * minFuelBound c hTotal a + 4) :=
    ceAdd (ceMul (Computable.const 4) hF) (Computable.const 4)
  exact ceAdd
    (ceAdd (ceMul h2F6 h2F6) (ceMul (Computable.const (codeCost c + 200)) h4F4))
    (Computable.const 300)

private lemma ce_free_add (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

set_option maxHeartbeats 1200000 in
theorem ceBoundMain_meets {w : ℕ} {prog : Program} {f evalP : ℕ} {m : ℕ → ℕ} {c : Code}
    (hEval : ∀ a, c.eval a = Part.some (m a))
    (hproc : prog.procs[f]? = some (ceBoundMainProg evalP))
    (heval : Meets w prog evalP ((codeEvalSpec w c).withCost fun x _ => codeEvalCost c x.1 x.2.1 x.2.2.2.2.1)) :
    Meets w prog f (rootedBoundSpec w m (boundEvalBudget c (fun a => ⟨m a, by rw [hEval a]; exact Part.mem_some _⟩))) := by
  have hTotal : ∀ a, ∃ y, y ∈ c.eval a := fun a => ⟨m a, by rw [hEval a]; exact Part.mem_some _⟩
  sep_enter ⟨a, r⟩ with hmW hhpW
  wr_set Fmin := minFuelBound c hTotal a
  wr_set bud := boundEvalBudget c hTotal a
  have hFmin_spec : 1 ≤ Fmin ∧ (beval Fmin (Fmin + 1) c a).1.isSome :=
    Nat.find_spec (show ∃ F, 1 ≤ F ∧ (beval F (F + 1) c a).1.isSome from by
      obtain ⟨y, hy⟩ := hTotal a; obtain ⟨F0, hF0⟩ := beval_complete c hy
      refine ⟨max F0 1, le_max_right _ _, ?_⟩
      rw [hF0 (max F0 1) (le_max_left _ _) (max F0 1 + 1) (by wr_omega)]; rfl)
  have hFmin_val : (beval Fmin (Fmin + 1) c a).1 = some (m a) := by
    cases h : (beval Fmin (Fmin + 1) c a).1 with
    | none => rw [h] at hFmin_spec; simp at hFmin_spec
    | some y =>
      have hs := beval_sound c Fmin (Fmin + 1) a y h
      rw [hEval a, Part.mem_some_iff] at hs; subst hs; rfl
  have hbud_ge : 6 ≤ bud := by unfold bud boundEvalBudget; dsimp only; wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have ha_lt_Fmin : a < Fmin + 1 := by
    cases hF : Fmin with
    | zero => wr_omega
    | succ fk =>
      have h1 := hFmin_val; rw [hF] at h1
      unfold beval at h1
      by_cases hlt : a < fk + 1 + 1
      · exact hlt
      · simp [hlt] at h1
  -- Split `Assn.free hp (bud + r)` into `(hp ↦ 0) * Assn.list (hp+1) [0,0,0,0,0] * Assn.free (hp+6) r * Assn.free (hp+6+r) (bud-6)`
  have hfree_split : Assn.free hp (bud + r) =
      (hp ↦ 0) * Assn.list (hp + 1) [0, 0, 0, 0, 0] *
      Assn.free (hp + 6) r * Assn.free (hp + 6 + r) (bud - 6) := by
    rw [show bud + r = 1 + (5 + (r + (bud - 6))) by wr_omega,
      ce_free_add, ce_free_add, ce_free_add]
    have h1 : Assn.free hp 1 = (hp ↦ 0) := by simp [Assn.free, Assn.list]
    have h5 : Assn.free (hp + 1) 5 = Assn.list (hp + 1) [0, 0, 0, 0, 0] := by simp [Assn.free]
    rw [h1, h5, show hp + 1 + 5 = hp + 6 by wr_omega]; ac_rfl
  sep_apply hfree_split
  sep_step -- st := hp + 1
  sep_step -- F := 1
  sep_step -- done := 0
  sep_while
    (fun (stL : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let F := stL.1; let done := stL.2.1; let ok_ := stL.2.2.1; let v_ := stL.2.2.2.1
      let hpVal := stL.2.2.2.2.1; let okS := stL.2.2.2.2.2.1; let valS := stL.2.2.2.2.2.2.1
      let fS := stL.2.2.2.2.2.2.2.1; let aS := stL.2.2.2.2.2.2.2.2.1; let bS := stL.2.2.2.2.2.2.2.2.2
      ⟨[a, hp, hp + 1, F, done, ok_, v_],
       1 ≤ F ∧ (done = 0 ∨ done = 1) ∧
         (done = 0 → F < 2 * Fmin) ∧
         (done = 1 → hpVal = m a) ∧
         okS < 2 ^ w ∧ valS < 2 ^ w ∧ fS < 2 ^ w ∧ aS < 2 ^ w ∧ bS < 2 ^ w,
       (if done = 0 then (codeCost c + 200) * (4 * Fmin - F + 2) else 0) + 40,
       [hp ↦ hpVal, Assn.list (hp + 1) [okS, valS, fS, aS, bS],
        Assn.free (hp + 6) r, Assn.free (hp + 6 + r) (bud - 6)]⟩)
    (fun stL => if stL.2.1 = 0 then 2 * Fmin - stL.1 else 0)
    from (1, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨F, done, ok_, v_, hpVal, okS, valS, fS, aS, bS⟩
  · have hdone0 : done = 0 := by wr_omega
    have hF_lt : F < 2 * Fmin := ‹done = 0 → F < 2 * Fmin› hdone0
    have hcap_sq : (F + 1 + 2) * (F + 1 + 2) + 16 < 2 ^ w := by
      unfold bud boundEvalBudget at hhpW; wr_nlinarith
    have hF_w : F + 16 < 2 ^ w := by unfold bud boundEvalBudget at hhpW; wr_nlinarith
    have ha_w : a < 2 ^ w := by
      unfold bud boundEvalBudget at hhpW; dsimp only [Fmin] at hhpW ha_lt_Fmin ⊢
      have : 2 * minFuelBound c hTotal a + 6 ≤
          (2 * minFuelBound c hTotal a + 6) * (2 * minFuelBound c hTotal a + 6) := Nat.le_mul_self _
      wr_omega
    have hst_w : hp + 1 + 5 < 2 ^ w := by wr_omega
    sep_step -- mem[st + 2] := F
    sep_step from (F + 1, a, okS, valS, F, aS, bS) -- evalP(F + 1, a, st)
    sep_step -- if ok == 1
    · rcases ‹((beval _ _ _ _).1 = none ∧ _ = 0) ∨ ((beval _ _ _ _).1 = some _ ∧ _ = 1)› with ⟨_, h0⟩ | ⟨hsome, _⟩
      · wr_omega
      · have hval_eq : val' = m a := by
          have hs := beval_sound c F (F + 1) a val' hsome
          rw [hEval a, Part.mem_some_iff] at hs; exact hs
        sep_step -- v := mem[st + 1]
        sep_step -- mem[hp] := v
        sep_step -- done := 1
        · have hle := beval_fuel_le c F (F + 1) a
          simp only [hdone0, Nat.one_ne_zero, ↓reduceIte, codeEvalCost]
          have hmul : codeCost c * (F - (beval F (F + 1) c a).2) + 200 ≤
              (codeCost c + 200) * (4 * Fmin - F + 2) := by
            have h1 : F - (beval F (F + 1) c a).2 ≤ 4 * Fmin - F + 2 := by
              dsimp only [Fmin] at hF_lt ⊢; wr_omega
            have h2 : codeCost c * (F - (beval F (F + 1) c a).2) ≤ codeCost c * (4 * Fmin - F + 2) :=
              Nat.mul_le_mul_left _ h1
            have h3 : 1 ≤ 4 * Fmin - F + 2 := by dsimp only [Fmin] at hF_lt ⊢; wr_omega
            have h4 : 200 ≤ 200 * (4 * Fmin - F + 2) := by
              have := Nat.mul_le_mul_left 200 h3; wr_omega
            rw [Nat.add_mul]; wr_omega
          have hmulZ : (↑(codeCost c * (F - (beval F (F + 1) c a).2)) : ℤ) + 200 ≤
              ↑((codeCost c + 200) * (4 * Fmin - F + 2)) := by exact_mod_cast hmul
          simp only [Nat.cast_mul] at hmulZ ⊢; wr_omega
        · simp only [hdone0, Nat.one_ne_zero, ↓reduceIte]; wr_omega
        · have := beval_fuel_le c F (F + 1) a; wr_omega
    · rcases ‹((beval _ _ _ _).1 = none ∧ _ = 0) ∨ ((beval _ _ _ _).1 = some _ ∧ _ = 1)› with ⟨hnone, _⟩ | ⟨_, h1⟩
      · have hF_lt_min : F < Fmin := by
          by_contra hge
          cases h1 : beval Fmin (Fmin + 1) c a with
          | mk o r1 =>
            rw [h1] at hFmin_val; dsimp only at hFmin_val; subst hFmin_val
            have hm := beval_mono c h1 (by wr_omega : Fmin ≤ F) (by wr_omega : Fmin + 1 ≤ F + 1)
            rw [hm] at hnone; simp at hnone
        have h2F_lt : F + F < 2 * Fmin := by wr_omega
        have h2F_w : F + F < 2 ^ w := by unfold bud boundEvalBudget at hhpW; dsimp only at hhpW; wr_nlinarith
        sep_step -- F := F + F
        · have hle := beval_fuel_le c F (F + 1) a
          simp only [hdone0, ↓reduceIte, codeEvalCost]
          have hstep : (codeCost c + 200) * (4 * Fmin - F + 2) =
              (codeCost c + 200) * (4 * Fmin - (F + F) + 2) + (codeCost c + 200) * F := by
            rw [← Nat.mul_add]; congr 1; wr_omega
          have h1 : codeCost c * (F - (beval F (F + 1) c a).2) + 200 ≤ (codeCost c + 200) * F := by
            have ha1 : codeCost c * (F - (beval F (F + 1) c a).2) ≤ codeCost c * F :=
              Nat.mul_le_mul_left _ (by wr_omega)
            have ha2 : 200 ≤ 200 * F := by
              have : 1 ≤ F := by wr_omega
              have := Nat.mul_le_mul_left 200 this; wr_omega
            rw [Nat.add_mul]; wr_omega
          have hstepZ : (↑((codeCost c + 200) * (4 * Fmin - F + 2)) : ℤ) =
              ↑((codeCost c + 200) * (4 * Fmin - (F + F) + 2)) + ↑((codeCost c + 200) * F) := by
            exact_mod_cast hstep
          have h1Z : (↑(codeCost c * (F - (beval F (F + 1) c a).2)) : ℤ) + 200 ≤
              ↑((codeCost c + 200) * F) := by exact_mod_cast h1
          simp only [Nat.cast_mul] at hstepZ h1Z ⊢; wr_omega
        · simp only [hdone0, ↓reduceIte]; wr_omega
        · exact ‹∀ x ∈ [ok, val', (beval F (F + 1) c a).2, a', b'], x < 2 ^ w› val' (by simp)
        · have := beval_fuel_le c F (F + 1) a; wr_omega
      · wr_omega
  · have hdone1 : done = 1 := by rcases ‹done = 0 ∨ done = 1› with h | h <;> wr_omega
    have hhp_eq : hpVal = m a := ‹done = 1 → hpVal = m a› hdone1
    subst hhp_eq
    have hrepack : Assn.list (hp + 1) [okS, valS, fS, aS, bS] ≤ Assn.block (hp + 1) 5 :=
      Assn.list_le_block rfl
    sep_apply hrepack
    sep_step -- return hp + 6
    all_goals wr_omega
  · simp only [show (0 : ℕ) = 0 from rfl, ↓reduceIte]
    unfold bud boundEvalBudget; dsimp only
    have hle1 : (codeCost c + 200) * (4 * Fmin - 1 + 2) ≤ (codeCost c + 200) * (4 * Fmin + 4) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have hleZ : (↑((codeCost c + 200) * (4 * Fmin - 1 + 2)) : ℤ) ≤
        ↑((codeCost c + 200) * (4 * Fmin + 4)) := by exact_mod_cast hle1
    have : (0 : ℤ) ≤ ↑((2 * Fmin + 6) * (2 * Fmin + 6)) := Nat.cast_nonneg _
    dsimp only [Fmin] at hleZ this ⊢; push_cast at hleZ this ⊢; wr_omega

/-- **Unconditional `rootedBoundSpec` builder:** for ANY computable `m : ℕ → ℕ`, there exist a
computable evaluation budget `T_m : ℕ → ℕ` and a deterministic linkable `Module String` with entry
`boundEntry` meeting `rootedBoundSpec w m T_m` at every word size `w`. -/
theorem codeEval_boundEntry {m : ℕ → ℕ} (hm : Computable m) :
    ∃ (T_m : ℕ → ℕ), Computable T_m ∧
      ∃ (mod : Module String) (boundEntry : String),
        mod.NoRand ∧ mod.names.Nodup ∧ boundEntry ∈ mod.names ∧
        ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
          Meets w prog (idx boundEntry) (rootedBoundSpec w m T_m) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hm.partrec
  have hEval : ∀ a, c.eval a = Part.some (m a) := fun a => by
    have h := congrFun hc a
    simpa using h
  have hTotal : ∀ a, ∃ y, y ∈ c.eval a := fun a => ⟨m a, by rw [hEval a]; exact Part.mem_some _⟩
  refine ⟨boundEvalBudget c hTotal, computable_boundEvalBudget c hTotal, ?_⟩
  let mCode : Module String := ⟨compileCodeProcs "ceb_" c⟩
  let mAll : Module String := ⟨
    [("ce_pairNum", fun _ => cePairNumProg),
     ("ce_unpair", fun _ => ceUnpairProg),
     ("ce_boundMain", fun idx => ceBoundMainProg (idx "ceb_"))] ++ mCode.procs⟩
  have hNoRand : mAll.NoRand := by
    intro q hq idx
    simp only [mAll, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | hq
    · wram_no_rand
    · wram_no_rand
    · wram_no_rand
    · exact compileCodeProcs_noRand "ceb_" c q hq idx
  have hNodup : mAll.names.Nodup := by
    have h1 : (["ce_pairNum", "ce_unpair", "ce_boundMain"] : List String).Nodup := by decide
    have h2 : mCode.names.Nodup := compileCodeProcs_nodup "ceb_" c
    have hnames : mAll.names = ["ce_pairNum", "ce_unpair", "ce_boundMain"] ++ mCode.names := by
      simp [mAll, Module.names]
    rw [hnames, List.nodup_append]
    refine ⟨h1, h2, fun s₁ hs₁ s₂ hs₂ heq => ?_⟩
    subst heq
    have hpfx := compileCodeProcs_prefix "ceb_" c s₁ hs₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₁
    rcases hs₁ with rfl | rfl | rfl <;>
      exact absurd hpfx (by decide)
  refine ⟨mAll, "ce_boundMain", hNoRand, hNodup, by simp [mAll, Module.names], fun w prog idx hP => ?_⟩
  have hpair := cePairNum_meets (w := w) (hP.get (n := "ce_pairNum") (b := fun _ => cePairNumProg) (by simp [mAll]))
  have hunp := ceUnpair_meets (w := w) (hP.get (n := "ce_unpair") (b := fun _ => ceUnpairProg) (by simp [mAll]))
  have hPcode : mCode.Placed prog idx := fun n b hq => hP n b (by simp [mAll, hq])
  have heval := compileCode_meets "ceb_" c hPcode hpair hunp
  exact ceBoundMain_meets hEval (hP.get (n := "ce_boundMain") (b := fun idx => ceBoundMainProg (idx "ceb_")) (by simp [mAll])) heval

/-- Capped-evaluation 2-parameter threshold tester for `thresholdFitsSpec2 w θ 5 T_f`. -/
wram_def ceFits2MainProg (pairP evalP : ℕ) (a, d, N, hp) {
  if N < a {
    mem[hp] := 0
    return hp + 1
  } else {
    if N < d {
      mem[hp] := 0
      return hp + 1
    } else {
      st := hp + 1
      p := pairP(a, d)
      mem[st + 2] := N
      ok := evalP(N + 1, p, st)
      if ok == 1 {
        v := mem[st + 1]
        if v < N + 1 {
          mem[hp] := 1
          return hp + 6
        } else {
          mem[hp] := 0
          return hp + 6
        }
      } else {
        mem[hp] := 0
        return hp + 6
      }
    }
  }
}

/-- Effective threshold `θ_eff (a, d)` tested by `ceFits2MainProg`:
the least `M ≥ max a d` such that `beval M (M + 1) c (Nat.pair a d)` returns `some y` with `y ≤ M`. -/
noncomputable def effThresh2 (c : Code) (θ_raw : ℕ × ℕ → ℕ)
    (hEval : ∀ a d, c.eval (Nat.pair a d) = Part.some (θ_raw (a, d))) (p : ℕ × ℕ) : ℕ :=
  Nat.find (show ∃ M, max p.1 p.2 ≤ M ∧ ∃ y, (beval M (M + 1) c (Nat.pair p.1 p.2)).1 = some y ∧ y ≤ M from by
    obtain ⟨F0, hF0⟩ := beval_complete c (show θ_raw p ∈ c.eval (Nat.pair p.1 p.2) by
      rw [hEval p.1 p.2]; exact Part.mem_some _)
    wr_set M := max (max p.1 p.2) (max F0 (θ_raw p))
    exact ⟨M, le_max_left _ _, θ_raw p,
      hF0 M (le_trans (le_max_left _ _) (le_max_right _ _)) (M + 1) (by wr_omega),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩)

theorem le_effThresh2 (c : Code) (θ_raw : ℕ × ℕ → ℕ)
    (hEval : ∀ a d, c.eval (Nat.pair a d) = Part.some (θ_raw (a, d))) (p : ℕ × ℕ) :
    θ_raw p ≤ effThresh2 c θ_raw hEval p := by
  have hspec := Nat.find_spec (show ∃ M, max p.1 p.2 ≤ M ∧ ∃ y, (beval M (M + 1) c (Nat.pair p.1 p.2)).1 = some y ∧ y ≤ M from by
    obtain ⟨F0, hF0⟩ := beval_complete c (show θ_raw p ∈ c.eval (Nat.pair p.1 p.2) by
      rw [hEval p.1 p.2]; exact Part.mem_some _)
    wr_set M := max (max p.1 p.2) (max F0 (θ_raw p))
    exact ⟨M, le_max_left _ _, θ_raw p,
      hF0 M (le_trans (le_max_left _ _) (le_max_right _ _)) (M + 1) (by wr_omega),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩)
  obtain ⟨_, y, hy, hyle⟩ := hspec
  have hs := beval_sound c _ _ (Nat.pair p.1 p.2) y hy
  rw [hEval p.1 p.2, Part.mem_some_iff] at hs
  subst hs; exact hyle

theorem effThresh2_le_iff (c : Code) (θ_raw : ℕ × ℕ → ℕ)
    (hEval : ∀ a d, c.eval (Nat.pair a d) = Part.some (θ_raw (a, d))) (a d N : ℕ) :
    effThresh2 c θ_raw hEval (a, d) ≤ N ↔
      a ≤ N ∧ d ≤ N ∧ ∃ y, (beval N (N + 1) c (Nat.pair a d)).1 = some y ∧ y ≤ N := by
  constructor
  · intro hle
    have hspec := Nat.find_spec (show ∃ M, max a d ≤ M ∧ ∃ y, (beval M (M + 1) c (Nat.pair a d)).1 = some y ∧ y ≤ M from by
      obtain ⟨F0, hF0⟩ := beval_complete c (show θ_raw (a, d) ∈ c.eval (Nat.pair a d) by
        rw [hEval a d]; exact Part.mem_some _)
      wr_set M := max (max a d) (max F0 (θ_raw (a, d)))
      exact ⟨M, le_max_left _ _, θ_raw (a, d),
        hF0 M (le_trans (le_max_left _ _) (le_max_right _ _)) (M + 1) (by wr_omega),
        le_trans (le_max_right _ _) (le_max_right _ _)⟩)
    obtain ⟨hmax, y, hy, hyle⟩ := hspec
    refine ⟨le_trans (le_max_left a d) (le_trans hmax hle),
      le_trans (le_max_right a d) (le_trans hmax hle), y, ?_, le_trans hyle hle⟩
    cases h1 : beval (effThresh2 c θ_raw hEval (a, d)) (effThresh2 c θ_raw hEval (a, d) + 1) c (Nat.pair a d) with
    | mk o r =>
      change (beval (effThresh2 c θ_raw hEval (a, d)) (effThresh2 c θ_raw hEval (a, d) + 1) c (Nat.pair a d)).1 = some y at hy
      rw [h1] at hy; dsimp only at hy; subst hy
      rw [beval_mono c h1 hle (Nat.add_le_add_right hle 1)]
  · rintro ⟨ha, hd, y, hy, hyle⟩
    exact Nat.find_min' _ ⟨max_le ha hd, y, hy, hyle⟩

private def effThresh2Beval (c : Code) (q : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  encodeOptFuel (beval q.2 (q.2 + 1) c (Nat.pair q.1.1 q.1.2))

private lemma cePair {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => Nat.pair (f x) (g x)) :=
  (Computable.cond (compLt hf hg)
    (ceAdd (ceMul hg hg) hf)
    (ceAdd (ceAdd (ceMul hf hf) hf) hg)).of_eq fun x => by
    unfold Nat.pair; split_ifs <;> simp [*]

private theorem computable_effThresh2Beval (c : Code) : Computable (effThresh2Beval c) :=
  ((computable_encodeOptFuel_beval c).comp (Computable.pair
    (Computable.pair Computable.snd (ceAdd Computable.snd (Computable.const 1)))
    (cePair (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)))).of_eq
    fun ⟨⟨_, _⟩, _⟩ => rfl

theorem computable_effThresh2 (c : Code) (θ_raw : ℕ × ℕ → ℕ)
    (hEval : ∀ a d, c.eval (Nat.pair a d) = Part.some (θ_raw (a, d))) :
    Computable (effThresh2 c θ_raw hEval) := by
  have hbe : Computable (effThresh2Beval c) := computable_effThresh2Beval c
  have hpred := compAnd
    (compAnd (compLe (Computable.fst.comp Computable.fst) Computable.snd)
      (compLe (Computable.snd.comp Computable.fst) Computable.snd))
    (compAnd (compLt (Computable.const 0) (Computable.fst.comp hbe))
      (compLe (ceSub (Computable.fst.comp hbe) (Computable.const 1)) Computable.snd))
  have hfind : Partrec (fun p : ℕ × ℕ => Nat.rfind fun M => Part.some (decide (
      (p.1 ≤ M ∧ p.2 ≤ M) ∧
      (0 < (effThresh2Beval c (p, M)).1 ∧
       (effThresh2Beval c (p, M)).1 - 1 ≤ M)))) :=
    Partrec.rfind hpred.partrec
  have hdom : ∀ p : ℕ × ℕ, (Nat.rfind fun M => Part.some (decide (
      (p.1 ≤ M ∧ p.2 ≤ M) ∧
      (0 < (encodeOptFuel (beval M (M + 1) c (Nat.pair p.1 p.2))).1 ∧
       (encodeOptFuel (beval M (M + 1) c (Nat.pair p.1 p.2))).1 - 1 ≤ M)))).Dom := by
    intro p
    refine Nat.rfind_dom.mpr ?_
    obtain ⟨F0, hF0⟩ := beval_complete c (show θ_raw p ∈ c.eval (Nat.pair p.1 p.2) by
      rw [hEval p.1 p.2]; exact Part.mem_some _)
    wr_set M := max (max p.1 p.2) (max F0 (θ_raw p))
    refine ⟨M, ?_, fun {_} _ => trivial⟩
    simp only [Part.mem_some_iff, eq_comm (a := true), decide_eq_true_eq]
    have hval := hF0 M (le_trans (le_max_left _ _) (le_max_right _ _)) (M + 1) (by wr_omega)
    rw [encodeOptFuel_eq_fst, hval]; dsimp only
    refine ⟨⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _)⟩,
      Nat.succ_pos _, by rw [Nat.add_sub_cancel]; exact le_trans (le_max_right _ _) (le_max_right _ _)⟩
  refine Computable.of_eq (f := fun p : ℕ × ℕ => (Nat.rfind fun M => Part.some (decide (
      (p.1 ≤ M ∧ p.2 ≤ M) ∧
      (0 < (encodeOptFuel (beval M (M + 1) c (Nat.pair p.1 p.2))).1 ∧
       (encodeOptFuel (beval M (M + 1) c (Nat.pair p.1 p.2))).1 - 1 ≤ M)))).get (hdom p)) ?_ ?_
  · exact hfind.of_eq fun p => Part.eq_some_iff.mpr (Part.get_mem (hdom p))
  · intro ⟨a, d⟩
    have hmem := Nat.mem_rfind.mp (Part.get_mem (hdom (a, d)))
    simp only [Part.mem_some_iff, eq_comm (a := true), eq_comm (a := false),
      decide_eq_true_eq, decide_eq_false_iff_not] at hmem
    dsimp only at hmem ⊢
    symm; apply le_antisymm
    · rw [effThresh2_le_iff]
      cases h : (beval _ _ c (Nat.pair a d)).1 with
      | none => rw [encodeOptFuel_eq_fst, h] at hmem; dsimp only at hmem; wr_omega
      | some y =>
        rw [encodeOptFuel_eq_fst, h] at hmem; dsimp only at hmem
        exact ⟨hmem.1.1.1, hmem.1.1.2, y, rfl, by simpa [Nat.add_sub_cancel] using hmem.1.2.2⟩
    · by_contra hlt
      have hbad := @hmem.2 (effThresh2 c θ_raw hEval (a, d)) (by wr_omega)
      obtain ⟨ha, hd, y, hy, hyle⟩ := (effThresh2_le_iff c θ_raw hEval a d _).mp le_rfl
      rw [encodeOptFuel_eq_fst, hy] at hbad; dsimp only at hbad
      exact hbad ⟨⟨ha, hd⟩, Nat.succ_pos _, by simpa [Nat.add_sub_cancel] using hyle⟩

/-- Linear (hence `AlmostLinear`) time cost of `ceFits2MainProg`. -/
def ceFits2Cost (c : Code) (_p : ℕ × ℕ) (N : ℕ) : ℕ :=
  (codeCost c + 40) * N + 250

theorem almostLinear_ceFits2Cost (c : Code) : AlmostLinear (ceFits2Cost c) :=
  AlmostLinear.linear (Computable.const (codeCost c + 40)) (Computable.const 250)

/-- Polynomial upper bound on `ceFits2Cost c`: absorbs `codeCost c` into a fixed exponent `dT`. -/
theorem ceFits2Cost_le_fitsSpace2 (c : Code) :
    ∃ dT : ℕ, ∀ a d N, ceFits2Cost c (a, d) N ≤ fitsSpace2 dT a d N := by
  let K : ℕ := codeCost c + 290
  refine ⟨K, fun a d N => ?_⟩
  unfold ceFits2Cost fitsSpace2
  wr_set X := a + d + N + 2
  have hX2 : 2 ≤ X := by dsimp only [X]; wr_omega
  have hK : K ≤ X ^ K :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX2 K)
  have hsum : (codeCost c + 40) * N + 250 ≤ K * X := by
    have h1 : (codeCost c + 40) * N ≤ (codeCost c + 40) * X :=
      Nat.mul_le_mul_left _ (by dsimp only [X]; wr_omega)
    have h2 : 250 ≤ 250 * X := Nat.le_mul_of_pos_right 250 (by wr_omega)
    have h3 : (codeCost c + 40) * X + 250 * X = K * X := by dsimp only [K]; ring
    wr_omega
  calc (codeCost c + 40) * N + 250
      ≤ K * X := hsum
    _ ≤ X ^ K * X := Nat.mul_le_mul_right X hK
    _ = X ^ (K + 1) := (pow_succ X K).symm

set_option maxHeartbeats 1000000 in
theorem ceFits2Main_meets {w : ℕ} {prog : Program} {f pairP evalP : ℕ}
    {θ_raw : ℕ × ℕ → ℕ} {c : Code}
    (hEval : ∀ a d, c.eval (Nat.pair a d) = Part.some (θ_raw (a, d)))
    (hproc : prog.procs[f]? = some (ceFits2MainProg pairP evalP))
    (hpair : Meets w prog pairP ((cePairNumSpec w).withCost fun _ _ => 30))
    (heval : Meets w prog evalP ((codeEvalSpec w c).withCost fun x _ => codeEvalCost c x.1 x.2.1 x.2.2.2.2.1)) :
    Meets w prog f (thresholdFitsSpec2 w (effThresh2 c θ_raw hEval) 5 (ceFits2Cost c)) := by
  sep_enter ⟨a, d, N, r⟩ with hspW
  wr_set fSp := fitsSpace2 5 a d N
  have hfSp_ge : (a + d + N + 3) * (a + d + N + 3) + 50 ≤ fSp := by
    unfold fSp fitsSpace2
    wr_set x := a + d + N + 2
    have h2 : 2 ≤ x := by wr_omega
    have hx2 : 4 ≤ x * x := Nat.mul_le_mul h2 h2
    have hx4 : 16 ≤ x ^ 4 := by
      have : x ^ 4 = (x * x) * (x * x) := by ring
      rw [this]; exact Nat.mul_le_mul hx2 hx2
    have hx6 : x ^ 6 = (x * x) * x ^ 4 := by ring
    have hle1 : (x + 1) * (x + 1) + 50 ≤ 16 * (x * x) := by
      have : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by ring
      have h2x : 2 * x ≤ x * x := by have := Nat.mul_le_mul_right x h2; wr_omega
      wr_omega
    have hle2 : 16 * (x * x) ≤ x ^ 6 := by
      rw [hx6, Nat.mul_comm 16]; exact Nat.mul_le_mul_left _ hx4
    change (x + 1) * (x + 1) + 50 ≤ x ^ 6
    wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hiff := effThresh2_le_iff c θ_raw hEval a d N
  have hfree1 : Assn.free hp (fSp + r) =
      (hp ↦ 0) * Assn.block (hp + 1) 0 * Assn.free (hp + 1) r * Assn.free (hp + 1 + r) (fSp - 1) := by
    rw [show fSp + r = 1 + (r + (fSp - 1)) by wr_omega, ce_free_add, ce_free_add]
    have h1 : Assn.free hp 1 = (hp ↦ 0) := by simp [Assn.free, Assn.list]
    have h0 : Assn.block (hp + 1) 0 = 1 := by
      apply le_antisymm
      · exact iSup_le fun l => by
          cases l with
          | nil => simp [Assn.list]
          | cons _ _ => intro h c hsat; simp [Assn.mul_apply, Assn.pure_apply] at hsat
      · exact le_trans (by simp [Assn.list])
          (le_iSup (fun l : List ℕ => ⌜l.length = 0⌝ * Assn.list (hp + 1) l) [])
    rw [h1, h0, mul_one]; ac_rfl
  sep_step -- if N < a
  · have hnot : ¬ effThresh2 c θ_raw hEval (a, d) ≤ N := fun h => by have := (hiff.mp h).1; wr_omega
    sep_apply hfree1
    sep_step -- mem[hp] := 0
    sep_apply (show (hp ↦ 0) = (hp ↦ if effThresh2 c θ_raw hEval (a, d) ≤ N then 1 else 0) by simp [hnot])
    sep_step -- return hp + 1
    all_goals (first | (unfold ceFits2Cost; have : (0 : ℤ) ≤ ↑((codeCost c + 40) * N) := Nat.cast_nonneg _; push_cast at this ⊢; wr_omega) | wr_omega)
  · sep_step -- if N < d
    · have hnot : ¬ effThresh2 c θ_raw hEval (a, d) ≤ N := fun h => by have := (hiff.mp h).2.1; wr_omega
      sep_apply hfree1
      sep_step -- mem[hp] := 0
      sep_apply (show (hp ↦ 0) = (hp ↦ if effThresh2 c θ_raw hEval (a, d) ≤ N then 1 else 0) by simp [hnot])
      sep_step -- return hp + 1
      all_goals (first | (unfold ceFits2Cost; have : (0 : ℤ) ≤ ↑((codeCost c + 40) * N) := Nat.cast_nonneg _; push_cast at this ⊢; wr_omega) | wr_omega)
    · have haN : a ≤ N := by wr_omega
      have hdN : d ≤ N := by wr_omega
      have hfree6 : Assn.free hp (fSp + r) =
          (hp ↦ 0) * Assn.list (hp + 1) [0, 0, 0, 0, 0] * Assn.free (hp + 6) r *
          Assn.free (hp + 6 + r) (fSp - 6) := by
        rw [show fSp + r = 1 + (5 + (r + (fSp - 6))) by wr_omega,
          ce_free_add, ce_free_add, ce_free_add]
        have h1 : Assn.free hp 1 = (hp ↦ 0) := by simp [Assn.free, Assn.list]
        have h5 : Assn.free (hp + 1) 5 = Assn.list (hp + 1) [0, 0, 0, 0, 0] := by simp [Assn.free]
        rw [h1, h5, show hp + 1 + 5 = hp + 6 by wr_omega]; ac_rfl
      have hmax_sq : (max a d + 1) * (max a d + 1) + 4 < 2 ^ w := by
        have hm : max a d + 1 ≤ a + d + N + 3 := by have := max_le haN hdN; wr_omega
        have := Nat.mul_le_mul hm hm; wr_omega
      have hp_lt_w : Nat.pair a d < 2 ^ w := by
        have hm : max a d ≤ N := max_le haN hdN
        have hlt : Nat.pair a d < (max a d + 1) * (max a d + 1) := by
          unfold Nat.pair; split_ifs <;> wr_nlinarith [le_max_left a d, le_max_right a d]
        wr_omega
      have hcap_sq : (N + 1 + 2) * (N + 1 + 2) + 16 < 2 ^ w := by
        have hm : N + 1 + 2 ≤ a + d + N + 3 := by wr_omega
        have := Nat.mul_le_mul hm hm; wr_omega
      have hN1_w : N + 1 < 2 ^ w := by
        have : N + 1 ≤ (N + 1 + 2) * (N + 1 + 2) := le_trans (by wr_omega) (Nat.le_mul_self _)
        wr_omega
      have hN16_w : N + 16 < 2 ^ w := by
        have : N ≤ (N + 1 + 2) * (N + 1 + 2) := le_trans (by wr_omega) (Nat.le_mul_self _)
        wr_omega
      sep_apply hfree6
      sep_step -- st := hp + 1
      sep_step from (a, d) -- p := pairP(a, d)
      sep_step -- mem[st + 2] := N
      sep_step from (N + 1, Nat.pair a d, 0, 0, N, 0, 0) -- evalP(N + 1, p, st)
      sep_step -- if ok == 1
      · rcases ‹((beval _ _ _ _).1 = none ∧ _ = 0) ∨ ((beval _ _ _ _).1 = some _ ∧ _ = 1)› with ⟨_, h0⟩ | ⟨hsome, _⟩
        · wr_omega
        · sep_step -- v := mem[st + 1]
          have hv_eq : v = val' := hv
          subst v
          sep_step -- if v < N + 1
          · have hle : effThresh2 c θ_raw hEval (a, d) ≤ N :=
              hiff.mpr ⟨haN, hdN, val', hsome, by wr_omega⟩
            sep_step -- mem[hp] := 1
            sep_apply (show (hp ↦ 1) = (hp ↦ if effThresh2 c θ_raw hEval (a, d) ≤ N then 1 else 0) by simp [hle])
            sep_apply (Assn.list_le_block (show ([1, val', (beval N (N + 1) c (Nat.pair a d)).2, a', b'] : List ℕ).length = 5 from rfl))
            sep_step -- return hp + 6
            all_goals (first
              | (unfold codeEvalCost ceFits2Cost
                 have h1 : codeCost c * (N - (beval N (N + 1) c (Nat.pair a d)).2) ≤ (codeCost c + 40) * N :=
                   le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ (by wr_omega))
                 have h1Z : (↑(codeCost c * (N - (beval N (N + 1) c (Nat.pair a d)).2)) : ℤ) ≤ ↑((codeCost c + 40) * N) := by exact_mod_cast h1
                 push_cast at h1Z ⊢; wr_omega)
              | wr_omega)
          · have hnot : ¬ effThresh2 c θ_raw hEval (a, d) ≤ N := fun h => by
              obtain ⟨_, _, y, hy, hyle⟩ := hiff.mp h
              rw [hsome] at hy; injection hy with hy; wr_omega
            sep_step -- mem[hp] := 0
            sep_apply (show (hp ↦ 0) = (hp ↦ if effThresh2 c θ_raw hEval (a, d) ≤ N then 1 else 0) by simp [hnot])
            sep_apply (Assn.list_le_block (show ([1, val', (beval N (N + 1) c (Nat.pair a d)).2, a', b'] : List ℕ).length = 5 from rfl))
            sep_step -- return hp + 6
            all_goals (first
              | (unfold codeEvalCost ceFits2Cost
                 have h1 : codeCost c * (N - (beval N (N + 1) c (Nat.pair a d)).2) ≤ (codeCost c + 40) * N :=
                   le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ (by wr_omega))
                 have h1Z : (↑(codeCost c * (N - (beval N (N + 1) c (Nat.pair a d)).2)) : ℤ) ≤ ↑((codeCost c + 40) * N) := by exact_mod_cast h1
                 push_cast at h1Z ⊢; wr_omega)
              | wr_omega)
      · rcases ‹((beval _ _ _ _).1 = none ∧ _ = 0) ∨ ((beval _ _ _ _).1 = some _ ∧ _ = 1)› with ⟨hnone, _⟩ | ⟨_, h1⟩
        · have hnot : ¬ effThresh2 c θ_raw hEval (a, d) ≤ N := fun h => by
            obtain ⟨_, _, y, hy, _⟩ := hiff.mp h; rw [hnone] at hy; simp at hy
          sep_step -- mem[hp] := 0
          sep_apply (show (hp ↦ 0) = (hp ↦ if effThresh2 c θ_raw hEval (a, d) ≤ N then 1 else 0) by simp [hnot])
          sep_apply (Assn.list_le_block (show ([0, val', (beval N (N + 1) c (Nat.pair a d)).2, a', b'] : List ℕ).length = 5 from rfl))
          sep_step -- return hp + 6
          all_goals (first
            | (unfold codeEvalCost ceFits2Cost
               have h1 : codeCost c * (N - (beval N (N + 1) c (Nat.pair a d)).2) ≤ (codeCost c + 40) * N :=
                 le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ (by wr_omega))
               have h1Z : (↑(codeCost c * (N - (beval N (N + 1) c (Nat.pair a d)).2)) : ℤ) ≤ ↑((codeCost c + 40) * N) := by exact_mod_cast h1
               push_cast at h1Z ⊢; wr_omega)
            | wr_omega)
        · wr_omega

/-- **Unconditional `thresholdFitsSpec2` builder:** for ANY computable `θ_raw : ℕ × ℕ → ℕ`, there
exist a computable `θ ≥ θ_raw`, an `AlmostLinear` `T_f`, and a deterministic linkable
`Module String` with entry `fitsEntry` meeting `thresholdFitsSpec2 w θ 5 T_f` at every `w`. -/
theorem codeEval_fitsEntry2 {θ_raw : ℕ × ℕ → ℕ} (hθ : Computable θ_raw) :
    ∃ (θ : ℕ × ℕ → ℕ) (dT : ℕ) (T_f : ℕ × ℕ → ℕ → ℕ),
      Computable θ ∧ AlmostLinear T_f ∧ (∀ a d N, T_f (a, d) N ≤ fitsSpace2 dT a d N) ∧
      (∀ p, θ_raw p ≤ θ p) ∧
      ∃ (mod : Module String) (fitsEntry : String),
        mod.NoRand ∧ mod.names.Nodup ∧ fitsEntry ∈ mod.names ∧
        ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
          Meets w prog (idx fitsEntry) (thresholdFitsSpec2 w θ 5 T_f) := by
  have hunp_comp : Computable (fun n : ℕ => θ_raw n.unpair) := hθ.comp Computable.unpair
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hunp_comp.partrec
  have hEval : ∀ a d, c.eval (Nat.pair a d) = Part.some (θ_raw (a, d)) := fun a d => by
    have := congrFun hc (Nat.pair a d)
    simpa [Nat.unpair_pair] using this
  obtain ⟨dT, hdT⟩ := ceFits2Cost_le_fitsSpace2 c
  refine ⟨effThresh2 c θ_raw hEval, dT, ceFits2Cost c,
    computable_effThresh2 c θ_raw hEval, almostLinear_ceFits2Cost c, hdT,
    le_effThresh2 c θ_raw hEval, ?_⟩
  let mCode : Module String := ⟨compileCodeProcs "cef_" c⟩
  let mAll : Module String := ⟨
    [("ce_pairNum", fun _ => cePairNumProg),
     ("ce_unpair", fun _ => ceUnpairProg),
     ("ce_fits2Main", fun idx => ceFits2MainProg (idx "ce_pairNum") (idx "cef_"))] ++ mCode.procs⟩
  have hNoRand : mAll.NoRand := by
    intro q hq idx
    simp only [mAll, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | hq
    · wram_no_rand
    · wram_no_rand
    · wram_no_rand
    · exact compileCodeProcs_noRand "cef_" c q hq idx
  have hNodup : mAll.names.Nodup := by
    have h1 : (["ce_pairNum", "ce_unpair", "ce_fits2Main"] : List String).Nodup := by decide
    have h2 : mCode.names.Nodup := compileCodeProcs_nodup "cef_" c
    have hnames : mAll.names = ["ce_pairNum", "ce_unpair", "ce_fits2Main"] ++ mCode.names := by
      simp [mAll, Module.names]
    rw [hnames, List.nodup_append]
    refine ⟨h1, h2, fun s₁ hs₁ s₂ hs₂ heq => ?_⟩
    subst heq
    have hpfx := compileCodeProcs_prefix "cef_" c s₁ hs₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₁
    rcases hs₁ with rfl | rfl | rfl <;> exact absurd hpfx (by decide)
  refine ⟨mAll, "ce_fits2Main", hNoRand, hNodup, by simp [mAll, Module.names], fun w prog idx hP => ?_⟩
  have hpair := cePairNum_meets (w := w) (hP.get (n := "ce_pairNum") (b := fun _ => cePairNumProg) (by simp [mAll]))
  have hunp := ceUnpair_meets (w := w) (hP.get (n := "ce_unpair") (b := fun _ => ceUnpairProg) (by simp [mAll]))
  have hPcode : mCode.Placed prog idx := fun n b hq => hP n b (by simp [mAll, hq])
  have heval := compileCode_meets "cef_" c hPcode hpair hunp
  exact ceFits2Main_meets hEval (hP.get (n := "ce_fits2Main") (b := fun idx => ceFits2MainProg (idx "ce_pairNum") (idx "cef_")) (by simp [mAll])) hpair heval

end MinorDecomp



