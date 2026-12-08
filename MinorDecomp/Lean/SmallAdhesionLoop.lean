module

public import MinorDecomp.Lean.SmallAdhesionStepProg
import MinorDecomp.Wram.FastArithHook

/-!
# The contraction loop of Main Lemma 4.6

`saLoop` runs the turn `saStep` for the places `1, …, n - 1` of a top-down order `q` of the
nodes. Before place `i` the invariant `SAInv` holds (`SAInv.init` at place `1`), and each turn
keeps it (`saStep_meets`). At place `n` the invariant gives the output of Main Lemma 4.6
(`SAInv.final`).

The loop costs `O(∑ (‖torso(t)‖ + 1))` over the nodes `t`, with the torsos taken at the start.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The contraction loop: the turn of `q[i]` for `i = 1, …, n - 1`. -/
wram_def saLoop (stepP : ℕ) (descP, qP, n, k, tcP, o2P) {
  i := 1
  while i < n {
    z := stepP(descP, qP, i, k, tcP, o2P)
    i := i + 1
  }
  return 0
}

/-- `saLoop` makes no random choice. -/
theorem saLoop_noRand (stepP : ℕ) :
    (saLoop stepP).NoRand := by
  wram_no_rand

namespace SBDState

/-- The input of `saLoop`: the start `S0` with its order `q` of `n` nodes, and the touched
buffer `tc`. -/
structure SALoopIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  M : ℕ
  S0 : SBDState
  q : List ℕ
  n : ℕ
  tcLen : ℕ
  tc : List ℕ

/-- **The contraction loop.** From a good store `S0`, `saLoop` reaches a store with the
invariant at place `n`. -/
@[expose] def saLoopSpec (w : ℕ) : Spec SALoopIn where
  pre := fun x args => ⨆ (qP : ℕ) (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, qP, x.n, x.k, tcP, o2P] ∧
      SACtx x.G w x.M x.S0 x.q x.n x.tcLen ∧ SAGood x.G x.k x.S0 ∧ x.L.AddrsOk x.S0 w ∧
      x.tc.length = x.tcLen ∧
      qP + x.q.length < 2 ^ w ∧ tcP + x.tcLen < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S0 * Assn.list qP x.q * Assn.list tcP x.tc * (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun x args r => ⨆ (qP : ℕ) (tcP : ℕ) (o2P : ℕ) (S' : SBDState) (tc' : List ℕ)
      (b0 : ℕ) (b1 : ℕ),
    ⌜args = [x.L.descP, qP, x.n, x.k, tcP, o2P] ∧ r = 0 ∧
      SAInv x.G x.L w x.k x.S0 x.q x.n x.tcLen x.n S' tc'⌝ *
    sbdAssn x.L S' * Assn.list qP x.q * Assn.list tcP tc' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

theorem saLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (saLoop stepP))
    (hstep : Meets w p stepP ((saStepSpec w).withCost fun x _ =>
      700 * saF x.S0 (x.q.getD x.i 0) + 1300)) :
    Meets w p f ((saLoopSpec w).withCost fun x _ => 700 * saW x.S0 x.q x.n + 1400 * x.n + 30) := by
  sep_enter ⟨G, L, k, M, S0, q, n, tcLen, tc⟩ with hC hgood hA htc hqP htcP ho2P
  have hn := hC.n_le
  have hn1 := hC.n_pos
  have hinit := SAInv.init (L := L) (k := k) hC hgood hA htc
  sep_step
  sep_while (fun (a : ℕ × SBDState × List ℕ × ℕ × ℕ) =>
    (⟨[L.descP, qP, n, k, tcP, o2P, a.1, 0],
      SAInv G L w k S0 q n tcLen a.1 a.2.1 a.2.2.1,
      700 * (saW S0 q n - saW S0 q a.1) + 1400 * (n - a.1) + 20,
      [sbdAssn L a.2.1, Assn.list qP q, Assn.list tcP a.2.2.1, o2P ↦ a.2.2.2.1,
        o2P + 1 ↦ a.2.2.2.2]⟩ : SInv))
    (fun a => n - a.1)
    from (1, S0, tc, a0, a1)
    with ⟨i, S, tcc, c0, c1⟩
  · have hsucc := saW_succ S0 q hinv.i_pos
    have hmono := saW_mono S0 q (show i + 1 ≤ n by wr_omega)
    sep_step from (SAStepIn.mk G L k M S0 q n tcLen i S tcc)
    sep_step
  · have hin : i = n := by have := hinv.i_le; wr_omega
    subst hin
    sep_run

end SBDState

end MinorDecomp
