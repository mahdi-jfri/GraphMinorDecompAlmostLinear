module

public import MinorDecomp.Wall.Lemma131ModuleHeight
public import MinorDecomp.Wall.Claim13AAlgo
public import MinorDecomp.Wall.Lemma131ReadProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The six numbers that the top of Lemma 13.1 takes

The top of the program of Lemma 13.1 (`l131TopSpec`) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) takes six numbers that
depend only on `p` and `σ`: the height `Q(p, σ) = wallStateHeight p σ`, the numbers `t`, `step` and
`j₀` of Claim 13.A for `h = 6σ + 21`, and the bounds `k` and `l`. The entry of Lemma 13.1 gets only
`p` and `σ`, so it must compute them.

They are computable but may grow very fast, so the program does not compute them by formulas.
As for the height alone (`Lemma131ModuleHeight.lean`), it uses the evaluator of computable
functions of `exists_bandConst_of_computable`. One evaluator serves all six: it evaluates
`c1eConstOf (Nat.pair (Nat.pair p σ) i)`, which is number `i` of the six for `i < 6`. The
procedure `c1eConsts` calls it six times and writes the six numbers at `hp`
(`c1eConsts_meets`).

The time `c1eConstCost T_D p σ` also counts the pairs and the six numbers themselves. So when
it fits in the words, the six numbers are words too.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep GraphMinor

@[expose] public section

/-- `1` when `i = j`, and `0` otherwise. -/
def c1eSel (j i : ℕ) : ℕ := 1 - ((i - j) + (j - i))

/-- The six numbers of `p` and `σ` that the top takes, as one function: at
`Nat.pair (Nat.pair p σ) i` it is number `i` of the six (`c1eConstVals`). -/
def c1eConstOf (n : ℕ) : ℕ :=
  c1eSel 0 n.unpair.2 * wallStateHeight n.unpair.1.unpair.1 n.unpair.1.unpair.2 +
  c1eSel 1 n.unpair.2 * claim13AT n.unpair.1.unpair.1 +
  c1eSel 2 n.unpair.2 * claim13AStep n.unpair.1.unpair.1 (6 * n.unpair.1.unpair.2 + 21) +
  c1eSel 3 n.unpair.2 * claim13AJ0 n.unpair.1.unpair.1 (6 * n.unpair.1.unpair.2 + 21) +
  c1eSel 4 n.unpair.2 * GM13.theorem_9_3_boundK n.unpair.1.unpair.1 +
  c1eSel 5 n.unpair.2 * GM13.theorem_7_7_boundL n.unpair.1.unpair.1

/-- The six numbers that the top takes, in the order of its arguments. -/
def c1eConstVals (p σ : ℕ) : List ℕ :=
  [wallStateHeight p σ, claim13AT p, claim13AStep p (6 * σ + 21), claim13AJ0 p (6 * σ + 21),
    GM13.theorem_9_3_boundK p, GM13.theorem_7_7_boundL p]

/-- The part of the time of `c1eConsts` for number `i`: the evaluator, the pair and the
number. -/
def c1eTerm (T_D : ℕ → ℕ) (p σ i : ℕ) : ℕ :=
  T_D (Nat.pair (Nat.pair p σ) i) + Nat.pair (Nat.pair p σ) i +
    c1eConstOf (Nat.pair (Nat.pair p σ) i)

/-- The time and memory of `c1eConsts`. -/
def c1eConstCost (T_D : ℕ → ℕ) (p σ : ℕ) : ℕ :=
  c1eTerm T_D p σ 0 + c1eTerm T_D p σ 1 + c1eTerm T_D p σ 2 + c1eTerm T_D p σ 3 +
    c1eTerm T_D p σ 4 + c1eTerm T_D p σ 5 + 500

/-- Pair `p` and `σ`, then evaluate `c1eConstOf` at `Nat.pair (Nat.pair p σ) i` for `i < 6`,
each time in the memory that the last evaluation left, and write the six numbers at `hp`. -/
wram_def c1eConsts (pairP evalP : ℕ) (p, σ, hp) {
  a := pairP(p, σ)
  b0 := hp + 6
  i := 0
  n := pairP(a, i)
  b1 := evalP(n, b0)
  t := mem[b0]
  mem[hp] := t
  i := 1
  n := pairP(a, i)
  b2 := evalP(n, b1)
  t := mem[b1]
  mem[hp + 1] := t
  i := 2
  n := pairP(a, i)
  b3 := evalP(n, b2)
  t := mem[b2]
  mem[hp + 2] := t
  i := 3
  n := pairP(a, i)
  b4 := evalP(n, b3)
  t := mem[b3]
  mem[hp + 3] := t
  i := 4
  n := pairP(a, i)
  b5 := evalP(n, b4)
  t := mem[b4]
  mem[hp + 4] := t
  i := 5
  n := pairP(a, i)
  b6 := evalP(n, b5)
  t := mem[b5]
  mem[hp + 5] := t
  return b6
}

/-- Word-RAM specification of `c1eConsts`, for the time `T_D` of the evaluator.

* **Arguments:** `[p, σ, hp]`, with `p ≥ 5`.
* **Postcondition:** the six numbers `c1eConstVals p σ` are at `hp`, and the returned pointer is
  at most `hp + c1eConstCost T_D p σ`. -/
def c1eConstSpec (w : ℕ) (T_D : ℕ → ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (p, σ, rem) args => ⨆ hp : ℕ,
    ⌜args = [p, σ, hp] ∧ 5 ≤ p ∧ hp + c1eConstCost T_D p σ + rem < 2 ^ w⌝ *
    Assn.free hp (c1eConstCost T_D p σ + rem) * $ (c1eConstCost T_D p σ : ℤ)
  post := fun (p, σ, rem) args v => ⨆ hp : ℕ,
    ⌜args = [p, σ, hp] ∧ hp + 6 ≤ v ∧ v ≤ hp + c1eConstCost T_D p σ⌝ *
    Assn.list hp (c1eConstVals p σ) * Assn.free v rem

end

/-! ## The function and its values -/

public theorem c1eConstOf_computable : Computable c1eConstOf := by
  have hadd : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hsub : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n - g n :=
    fun hf hg => Primrec.nat_sub.to_comp.comp hf hg
  have hP : Computable fun n : ℕ => n.unpair.1.unpair.1 :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have hS : Computable fun n : ℕ => n.unpair.1.unpair.2 :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have hI : Computable fun n : ℕ => n.unpair.2 := (Primrec.snd.comp Primrec.unpair).to_comp
  have hsel : ∀ j, Computable fun n : ℕ => c1eSel j n.unpair.2 := fun j =>
    hsub (Computable.const 1) (hadd (hsub hI (Computable.const j)) (hsub (Computable.const j) hI))
  have h6 : Computable fun n : ℕ => 6 * n.unpair.1.unpair.2 + 21 :=
    hadd (hmul (Computable.const 6) hS) (Computable.const 21)
  have hQ : Computable fun n : ℕ => wallStateHeight n.unpair.1.unpair.1 n.unpair.1.unpair.2 :=
    wallStateHeight_computable.comp (Computable.pair hP hS)
  have hT : Computable fun n : ℕ => claim13AT n.unpair.1.unpair.1 := claim13AT_computable.comp hP
  have hSt : Computable fun n : ℕ =>
      claim13AStep n.unpair.1.unpair.1 (6 * n.unpair.1.unpair.2 + 21) :=
    (claim13AStep_computable.comp (Computable.pair hP h6)).of_eq fun n => by simp
  have hJ : Computable fun n : ℕ =>
      claim13AJ0 n.unpair.1.unpair.1 (6 * n.unpair.1.unpair.2 + 21) :=
    (claim13AJ0_computable.comp (Computable.pair hP h6)).of_eq fun n => by simp
  have hK : Computable fun n : ℕ => GM13.theorem_9_3_boundK n.unpair.1.unpair.1 :=
    GM13.theorem_9_3_boundK_computable.comp hP
  have hL : Computable fun n : ℕ => GM13.theorem_7_7_boundL n.unpair.1.unpair.1 :=
    GM13.theorem_7_7_boundL_computable.comp hP
  unfold c1eConstOf
  exact hadd (hadd (hadd (hadd (hadd (hmul (hsel 0) hQ) (hmul (hsel 1) hT)) (hmul (hsel 2) hSt))
    (hmul (hsel 3) hJ)) (hmul (hsel 4) hK)) (hmul (hsel 5) hL)

/-- The values of `c1eConstOf` at the six pairs are the six numbers. -/
public theorem c1eConstOf_vals (p σ : ℕ) :
    [c1eConstOf (Nat.pair (Nat.pair p σ) 0), c1eConstOf (Nat.pair (Nat.pair p σ) 1),
      c1eConstOf (Nat.pair (Nat.pair p σ) 2), c1eConstOf (Nat.pair (Nat.pair p σ) 3),
      c1eConstOf (Nat.pair (Nat.pair p σ) 4), c1eConstOf (Nat.pair (Nat.pair p σ) 5)] =
      c1eConstVals p σ := by
  simp [c1eConstOf, c1eSel, c1eConstVals, Nat.unpair_pair]

/-- The time of `c1eConsts` is computable when the time of the evaluator is. -/
public theorem c1eConstCost_computable {T_D : ℕ → ℕ} (hT : Computable T_D) :
    Computable fun x : ℕ × ℕ => c1eConstCost T_D x.1 x.2 := by
  have hadd : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g →
      Computable fun x => f x + g x :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hpair : ∀ i, Computable fun x : ℕ × ℕ => Nat.pair (Nat.pair x.1 x.2) i := fun i =>
    Primrec₂.natPair.to_comp.comp (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)
      (Computable.const i)
  have hterm : ∀ i, Computable fun x : ℕ × ℕ => c1eTerm T_D x.1 x.2 i := fun i =>
    hadd (hadd (hT.comp (hpair i)) (hpair i)) (c1eConstOf_computable.comp (hpair i))
  exact hadd (hadd (hadd (hadd (hadd (hadd (hterm 0) (hterm 1)) (hterm 2)) (hterm 3)) (hterm 4))
    (hterm 5)) (Computable.const 500)

/-! ## The procedure -/

/-- A block holds no debt. -/
public theorem c1e_noDebt_block (a n : ℕ) : Assn.NoDebt (Assn.block a n) :=
  Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)

/-- Prove that a product of lists, cells, blocks and nonnegative credits holds no debt. -/
syntax "c1e_nodebt" : tactic
macro_rules
  | `(tactic| c1e_nodebt) => `(tactic| first
      | exact Assn.noDebt_list _ _
      | exact Assn.noDebt_free _ _
      | exact Assn.noDebt_pointsTo _ _
      | exact c1e_noDebt_block _ _
      | exact Assn.noDebt_gc
      | exact Assn.noDebt_credits (by wr_omega)
      | (refine Assn.NoDebt.mul ?_ ?_ <;> c1e_nodebt))

private lemma c1e_free_split (hp T0 T1 T2 T3 T4 T5 rem X : ℕ) :
    Assn.free hp (6 + (T0 + (T1 + (T2 + (T3 + (T4 + (T5 + rem)))))) + X) =
      Assn.list hp (List.replicate 6 0) *
        Assn.free (hp + 6) (T0 + (T1 + (T2 + (T3 + (T4 + (T5 + rem)))))) *
        Assn.free (hp + 6 + (T0 + (T1 + (T2 + (T3 + (T4 + (T5 + rem))))))) X := by
  rw [c1r_free_add, c1r_free_add, c1r_free_eq]
  simp only [Nat.add_assoc]

set_option maxHeartbeats 1600000 in
/-- `c1eConsts` meets `c1eConstSpec`, given the pairing and the evaluator of `c1eConstOf`. -/
public theorem c1eConsts_meets {w : ℕ} {p : Program} {f pairP evalP : ℕ} {T_D : ℕ → ℕ}
    (hproc : p.procs[f]? = some (c1eConsts pairP evalP))
    (hPair : Meets w p pairP (wramPairSpec w))
    (hEval : Meets w p evalP (bandConstSpec w c1eConstOf T_D)) :
    Meets w p f (c1eConstSpec w T_D) := by
  sep_enter ⟨q, σ, rem⟩ with h5 hfit
  have hle : ∀ i, Nat.pair q σ ≤ Nat.pair (Nat.pair q σ) i := fun i => Nat.left_le_pair _ _
  have hq : q ≤ Nat.pair q σ := Nat.left_le_pair q σ
  have hc := c1eConstOf_vals q σ
  dsimp only [c1eConstCost, c1eTerm] at hfit ⊢
  rw [show T_D (Nat.pair (Nat.pair q σ) 0) + Nat.pair (Nat.pair q σ) 0 +
      c1eConstOf (Nat.pair (Nat.pair q σ) 0) +
    (T_D (Nat.pair (Nat.pair q σ) 1) + Nat.pair (Nat.pair q σ) 1 +
      c1eConstOf (Nat.pair (Nat.pair q σ) 1)) +
    (T_D (Nat.pair (Nat.pair q σ) 2) + Nat.pair (Nat.pair q σ) 2 +
      c1eConstOf (Nat.pair (Nat.pair q σ) 2)) +
    (T_D (Nat.pair (Nat.pair q σ) 3) + Nat.pair (Nat.pair q σ) 3 +
      c1eConstOf (Nat.pair (Nat.pair q σ) 3)) +
    (T_D (Nat.pair (Nat.pair q σ) 4) + Nat.pair (Nat.pair q σ) 4 +
      c1eConstOf (Nat.pair (Nat.pair q σ) 4)) +
    (T_D (Nat.pair (Nat.pair q σ) 5) + Nat.pair (Nat.pair q σ) 5 +
      c1eConstOf (Nat.pair (Nat.pair q σ) 5)) + 500 + rem =
    6 + (T_D (Nat.pair (Nat.pair q σ) 0) + (T_D (Nat.pair (Nat.pair q σ) 1) +
      (T_D (Nat.pair (Nat.pair q σ) 2) + (T_D (Nat.pair (Nat.pair q σ) 3) +
      (T_D (Nat.pair (Nat.pair q σ) 4) + (T_D (Nat.pair (Nat.pair q σ) 5) + rem)))))) +
    (Nat.pair (Nat.pair q σ) 0 + c1eConstOf (Nat.pair (Nat.pair q σ) 0) +
      Nat.pair (Nat.pair q σ) 1 + c1eConstOf (Nat.pair (Nat.pair q σ) 1) +
      Nat.pair (Nat.pair q σ) 2 + c1eConstOf (Nat.pair (Nat.pair q σ) 2) +
      Nat.pair (Nat.pair q σ) 3 + c1eConstOf (Nat.pair (Nat.pair q σ) 3) +
      Nat.pair (Nat.pair q σ) 4 + c1eConstOf (Nat.pair (Nat.pair q σ) 4) +
      Nat.pair (Nat.pair q σ) 5 + c1eConstOf (Nat.pair (Nat.pair q σ) 5) + 494) by wr_omega,
    c1e_free_split]
  sep_step from (q, σ)
  sep_step
  sep_step
  sep_step from (Nat.pair q σ, 0)
  sep_step from (Nat.pair (Nat.pair q σ) 0, T_D (Nat.pair (Nat.pair q σ) 1) +
      (T_D (Nat.pair (Nat.pair q σ) 2) + (T_D (Nat.pair (Nat.pair q σ) 3) +
      (T_D (Nat.pair (Nat.pair q σ) 4) + (T_D (Nat.pair (Nat.pair q σ) 5) + rem)))))
  sep_step
  sep_step
  sep_step
  sep_step from (Nat.pair q σ, 1)
  sep_step from (Nat.pair (Nat.pair q σ) 1, T_D (Nat.pair (Nat.pair q σ) 2) +
      (T_D (Nat.pair (Nat.pair q σ) 3) + (T_D (Nat.pair (Nat.pair q σ) 4) +
      (T_D (Nat.pair (Nat.pair q σ) 5) + rem))))
  sep_step
  sep_step
  sep_step
  sep_step from (Nat.pair q σ, 2)
  sep_step from (Nat.pair (Nat.pair q σ) 2, T_D (Nat.pair (Nat.pair q σ) 3) +
      (T_D (Nat.pair (Nat.pair q σ) 4) + (T_D (Nat.pair (Nat.pair q σ) 5) + rem)))
  sep_step
  sep_step
  sep_step
  sep_step from (Nat.pair q σ, 3)
  sep_step from (Nat.pair (Nat.pair q σ) 3, T_D (Nat.pair (Nat.pair q σ) 4) +
      (T_D (Nat.pair (Nat.pair q σ) 5) + rem))
  sep_step
  sep_step
  sep_step
  sep_step from (Nat.pair q σ, 4)
  sep_step from (Nat.pair (Nat.pair q σ) 4, T_D (Nat.pair (Nat.pair q σ) 5) + rem)
  sep_step
  sep_step
  sep_step
  sep_step from (Nat.pair q σ, 5)
  sep_step from (Nat.pair (Nat.pair q σ) 5, rem)
  sep_step
  sep_step
  sep_run
  all_goals have := hle 0; have := hle 1; have := hle 2; have := hle 3; have := hle 4
  all_goals have := hle 5
  · exact Assn.NoDebt.le_gc (by c1e_nodebt)
  · unfold c1eConstCost c1eTerm; wr_omega
  all_goals wr_omega

end MinorDecomp.Wall
