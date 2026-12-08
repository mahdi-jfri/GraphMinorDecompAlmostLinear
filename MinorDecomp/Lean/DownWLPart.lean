module

public import MinorDecomp.Lean.DownWLPartTest
import MinorDecomp.Wram.FastArithHook

/-!
# The program of Lemma 9.6

**Korhonen, Lemma 9.6** (`lem:partitionintowlsets`): given a hypergraph `G` and a
non-empty set `A ⊆ E(G)`, in time `2^{O(λ(A))} · rank(G)² · ‖G‖` return a partition of `A` into
at least one and at most `2^{λ(A)}` non-empty parts, each well-linked and of order at most `λ(A)`.

The program `pwPart` follows the proof, with Lemma 7.2 run for a number `kk`. It starts with the
one part `A` and runs tests (`pwTest`, `DownWLPartTest.lean`) while some part is left to test:
Lemma 7.2 either finds the first such part `kk`-well-linked, or splits it into two parts of
smaller order. So the parts are `kk`-well-linked, and they are well-linked when `λ(A) ≤ kk`,
which gives Lemma 9.6. The proof of Lemma 10.1 runs the same process for `kk = k` on sets of
order up to `2k`; for it the spec also records that the complement of each part is linked into
the complement of `A` and that at most one part has order at least `kk`. The invariant `PwInv`
keeps `∑ 2^{λ(C)} ≤ 2^{λ(A)}`, so at most `2^{λ(A)+1}` tests run (`pwMeasure`), and each test
costs at most `pwTestCost`, which is `2^{O(λ(A))} · r² · |A|` when the hyperedges of `A` have at
most `r` vertices. At the end the array at `aP` lists the parts one after the other, and the
output array lists their ends.

Each test takes a fresh work area for Lemma 7.2 from a tank of `NB ≥ 2^{λ(A)+1}` areas of
`pwBlk sI sQ` cells, where `sI` and `sQ` bound `∑_{e ∈ A} |V(e)|` and `∑_{e ∈ A} |V(e)|²`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

namespace DownWL

variable {G : HGraph ℕ ℕ}

/-- The input of Lemma 9.6: the store, the set `A`, a bound `r` on the ranks of its hyperedges,
and the number `NB` of work areas in the tank. -/
structure PwPartIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  r : ℕ
  NB : ℕ

/-- The cost of `pwPart`: at most `2^{λ(A)+1}` tests. -/
@[expose] def pwPartCost (β r n : ℕ) : ℕ := 2 * 2 ^ β * (pwTestCost β r n + 30) + 60

/-- Lemma 9.6: split `A` into `kk`-well-linked parts. It returns the number of parts. -/
wram_def pwPart (testP : ℕ) (descP, aP, n, kk, fP, tP, stP, outP, hP, sI, sQ, blkP) {
  mem[stP] := n
  mem[hP] := 1
  mem[hP + 1] := 0
  mem[hP + 2] := 0
  mem[hP + 3] := blkP
  sp := 1
  while 0 < sp {
    sp := testP(descP, aP, n, kk, fP, tP, stP, outP, hP, sI, sQ)
  }
  h := mem[hP + 2]
  return h
}

/-- `pwPart` makes no random choice. -/
theorem pwPart_noRand (testP : ℕ) :
    (pwPart testP).NoRand := by
  wram_no_rand

/-- The spec of `pwPart`. The pre asks for the facts `PwCtx`, a non-empty `A`, arrays of `|A|`
words for the flags, a buffer, the stack and the output, four state words, and a tank of
`NB ≥ 2^{λ(A)+1}` work areas. The post gives the parts `D`: they list `A` (`D.flatten` is `A`
reordered, and it is the new array at `aP`), they are non-empty and `kk`-well-linked, of order at
most `λ(A)`, and there are at most `2^{λ(A)}` of them. Their weight `∑ 2^{λ(C)}` is at most
`2^{λ(A)}`, the complement of each part is linked into the complement of `A`, and at most one
part has order at least `kk`. The output array lists the ends of their segments, and the result
is their number. -/
@[expose] def pwPartSpec (w : ℕ) : Spec PwPartIn where
  pre := fun x args =>
    ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ) (sI : ℕ) (sQ : ℕ) (kk : ℕ)
      (blkP : ℕ) (F : List ℕ) (T : List ℕ) (stk : List ℕ) (o : List ℕ)
      (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ),
      ⌜args = [x.L.descP, aP, x.A.length, kk, fP, tP, stP, outP, hP, sI, sQ, blkP] ∧
        PwCtx w x.L x.S x.A x.r sI sQ ∧ x.A ≠ [] ∧
        2 * 2 ^ x.S.toHGraph.lam x.A.toFinset ≤ x.NB ∧
        F.length = x.A.length ∧ T.length = x.A.length ∧ stk.length = x.A.length ∧
        o.length = x.A.length ∧
        aP + x.A.length < 2 ^ w ∧ fP + x.A.length < 2 ^ w ∧ tP + x.A.length < 2 ^ w ∧
        stP + x.A.length < 2 ^ w ∧ outP + x.A.length < 2 ^ w ∧ hP + 3 < 2 ^ w ∧
        blkP + x.NB * pwBlk sI sQ < 2 ^ w⌝ *
      hgAssn x.L x.S * Assn.list aP x.A * Assn.list fP F * Assn.list tP T *
      Assn.list stP stk * Assn.list outP o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.tank blkP (x.NB * pwBlk sI sQ)
  post := fun x args v =>
    ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ) (sI : ℕ) (sQ : ℕ) (kk : ℕ)
      (blkP : ℕ) (D : List (List ℕ)) (F : List ℕ) (T : List ℕ) (stk : List ℕ) (o : List ℕ)
      (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ),
      ⌜args = [x.L.descP, aP, x.A.length, kk, fP, tP, stP, outP, hP, sI, sQ, blkP] ∧
        v = D.length ∧ D.flatten.Perm x.A ∧ (∀ C ∈ D, C ≠ []) ∧
        (∀ C ∈ D, x.S.toHGraph.IsKWellLinked kk C.toFinset) ∧
        (∀ C ∈ D, x.S.toHGraph.lam C.toFinset ≤ x.S.toHGraph.lam x.A.toFinset) ∧
        D.length ≤ 2 ^ x.S.toHGraph.lam x.A.toFinset ∧
        o.take D.length = pwEnds 0 D ∧
        F.length = x.A.length ∧ T.length = x.A.length ∧ stk.length = x.A.length ∧
        o.length = x.A.length ∧
        pwWeight x.S.toHGraph D ≤ 2 ^ x.S.toHGraph.lam x.A.toFinset ∧
        (∀ C ∈ D, x.S.toHGraph.IsLinkedInto (x.S.toHGraph.compl C.toFinset)
          (x.S.toHGraph.compl x.A.toFinset)) ∧
        pwBig x.S.toHGraph kk D ≤ 1⌝ *
      hgAssn x.L x.S * Assn.list aP D.flatten * Assn.list fP F * Assn.list tP T *
      Assn.list stP stk * Assn.list outP o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3)

private lemma pw_init_stack {stk : List ℕ} {A : List ℕ} (h : stk.length = A.length)
    (hA : A ≠ []) :
    (stk.set 0 A.length).take ([A] : List (List ℕ)).length =
      (pwEnds ([] : List (List ℕ)).flatten.length [A]).reverse := by
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, stk = x :: xs := by
    cases stk with
    | nil => exact absurd (List.length_eq_zero_iff.mp h.symm) hA
    | cons x xs => exact ⟨x, xs, rfl⟩
  simp

private lemma pw_credits_step {μ μ' T : ℕ} (h : μ' < μ) : μ' * T + T ≤ μ * T := by
  have : (μ' + 1) * T ≤ μ * T := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  exact this

set_option maxHeartbeats 1000000 in
/-- **Korhonen, Lemma 9.6 (`lem:partitionintowlsets`)**, the program: `pwPart` splits `A` into
at most `2^{λ(A)}` non-empty `kk`-well-linked parts of order at most `λ(A)`, in at most
`2 · 2^{λ(A)} · (pwTestCost + 30) + 60` steps, which is `2^{O(λ(A))} · r² · |A|`. -/
theorem pwPart_meets {w : ℕ} {p : Program} {f testP : ℕ}
    (hp : p.procs[f]? = some (pwPart testP))
    (htest : Meets w p testP ((pwTestSpec w).withCost fun x _ =>
      pwTestCost (x.S.toHGraph.lam x.A.toFinset) x.r x.A.length)) :
    Meets w p f ((pwPartSpec w).withCost fun x _ =>
      pwPartCost (x.S.toHGraph.lam x.A.toFinset) x.r x.A.length) := by
  sep_enter ⟨L, S, A, rk, NB⟩ with hC hA hNB hF hT hstk ho haP hfP htP hstP houtP hhP hb
  have hinit := PwInv.init (G := S.toHGraph) (kk := kk) hA
  have hμ := pwMeasure_init (G := S.toHGraph) A
  have hAl : 0 < A.length := List.length_pos_iff.mpr hA
  have hst0 := pw_init_stack hstk hA
  have hμNB : pwMeasure S.toHGraph A [] [A] ≤ NB := by wr_omega
  have hc0 : pwMeasure S.toHGraph A [] [A] * (pwTestCost (S.toHGraph.lam A.toFinset) rk A.length +
      30) + 60 ≤ pwPartCost (S.toHGraph.lam A.toFinset) rk A.length := by
    have : pwMeasure S.toHGraph A [] [A] * (pwTestCost (S.toHGraph.lam A.toFinset) rk A.length +
        30) ≤ 2 * 2 ^ S.toHGraph.lam A.toFinset *
          (pwTestCost (S.toHGraph.lam A.toFinset) rk A.length + 30) :=
      Nat.mul_le_mul_right _ hμ.le
    unfold pwPartCost; wr_omega
  have e1 : ([A] : List (List ℕ)).length = 1 := rfl
  have e2 : ([] : List (List ℕ)).flatten.length = 0 := rfl
  have e3 : ([] : List (List ℕ)).length = 0 := rfl
  sep_apply (show Assn.list aP A = Assn.list aP (([] : List (List ℕ)) ++ [A]).flatten by simp)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_while (fun (a : List (List ℕ) × List (List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ ×
      ℕ × ℕ) =>
    (⟨[L.descP, aP, A.length, kk, fP, tP, stP, outP, hP, sI, sQ, blkP, a.2.1.length, 0],
      PwInv S.toHGraph kk A a.1 a.2.1 ∧ a.2.2.1.length = A.length ∧ a.2.2.2.1.length = A.length ∧
        a.2.2.2.2.1.length = A.length ∧ a.2.2.2.2.2.1.length = A.length ∧
        a.2.2.2.2.1.take a.2.1.length = (pwEnds a.1.flatten.length a.2.1).reverse ∧
        a.2.2.2.2.2.1.take a.1.length = pwEnds 0 a.1 ∧
        pwMeasure S.toHGraph A a.1 a.2.1 ≤ a.2.2.2.2.2.2.1 ∧
        a.2.2.2.2.2.2.2 + a.2.2.2.2.2.2.1 * pwBlk sI sQ = blkP + NB * pwBlk sI sQ,
      pwMeasure S.toHGraph A a.1 a.2.1 *
        (pwTestCost (S.toHGraph.lam A.toFinset) rk A.length + 30) + 20,
      [hgAssn L S, Assn.list aP (a.1 ++ a.2.1).flatten, Assn.list fP a.2.2.1,
        Assn.list tP a.2.2.2.1, Assn.list stP a.2.2.2.2.1, Assn.list outP a.2.2.2.2.2.1,
        hP ↦ a.2.1.length, hP + 1 ↦ a.1.flatten.length, hP + 2 ↦ a.1.length,
        hP + 3 ↦ a.2.2.2.2.2.2.2, Assn.tank a.2.2.2.2.2.2.2 (a.2.2.2.2.2.2.1 * pwBlk sI sQ)]⟩ :
      SInv))
    (fun a => pwMeasure S.toHGraph A a.1 a.2.1)
    from ([], [A], F, T, stk.set 0 A.length, o, NB, blkP)
    with ⟨D, P, F, T, stk, o, m, b⟩
  · rcases P with _ | ⟨C, P⟩
    · simp at hcond
    have hpos := hinv.measure_pos
    have hm1 : m * pwBlk sI sQ = pwBlk sI sQ + (m - 1) * pwBlk sI sQ := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by wr_omega⟩
      simp [Nat.succ_mul, Nat.add_comm]
    sep_step from (PwTestIn.mk L S A D C P rk m b)
    have hcs := pw_credits_step
      (T := pwTestCost (S.toHGraph.lam A.toFinset) rk A.length + 30)
      ‹pwMeasure S.toHGraph A _ _ < pwMeasure S.toHGraph A D (C :: P)›
    have h' : ((pwMeasure S.toHGraph A D' P' *
        (pwTestCost (S.toHGraph.lam A.toFinset) rk A.length + 30) : ℕ) : ℤ) +
        ((pwTestCost (S.toHGraph.lam A.toFinset) rk A.length + 30 : ℕ) : ℤ) ≤
        ((pwMeasure S.toHGraph A D (C :: P) *
          (pwTestCost (S.toHGraph.lam A.toFinset) rk A.length + 30) : ℕ) : ℤ) := by
      exact_mod_cast hcs
    push_cast at h'
    wr_linarith
  · have hP0 : P = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
    subst hP0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv.output
    sep_run
    all_goals (simp only [List.append_nil]; assumption)
  · have h' : ((pwMeasure S.toHGraph A [] [A] *
        (pwTestCost (S.toHGraph.lam A.toFinset) rk A.length + 30) : ℕ) : ℤ) + 60 ≤
        (pwPartCost (S.toHGraph.lam A.toFinset) rk A.length : ℤ) := by exact_mod_cast hc0
    push_cast at h'
    wr_linarith

end DownWL

end MinorDecomp
