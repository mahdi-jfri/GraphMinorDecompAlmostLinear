module

public import MinorDecomp.Lean.DownWLStep
import MinorDecomp.Wram.FastArithHook

/-!
# The loop of Lemma 9.9

The loop takes the nodes in the reverse of a top-down order `q`, so that every child comes before
its parent. Each turn is `dwStep`. Before the turn `i - 1` the invariant holds at `i`, and after
the last turn (the root `q[0]`) the decomposition is downwards well-linked (`DwOut`) or downwards
semi-internally connected (`ScOut`).

`dwLoop_meets_gen` unifies Lemma 9.9 (`dwLoop_meets`) and Lemma 9.2 (`scLoop_meets`), keeping the
scratch work areas folded in the single opaque atom `DwScr.assn`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

/-- **The loop of Lemma 9.9**, over the nodes `q[n - 1], …, q[0]`. -/
wram_def dwLoop (stepP : ℕ)
    (sbdDescP, qP, n, psP, bufP, kk, nb, hpP, aP, fP, tP, stP, outP, hP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  i := n
  z := 0
  while 0 < i {
    i := i - 1
    z := stepP(sbdDescP, qP, i, psP, bufP, kk, nb, hpP, aP, fP, tP, stP, outP, hP,
      nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
  }
  return 0
}

namespace SBDState

/-- The input of `dwLoop`: the start `S₀` with its top-down order `q`, the tank at `b` of `R`
words, and the scratch work areas `dw` (with size parameter `dw.M`). -/
structure DwLoopIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S0 : SBDState
  q : List ℕ
  b : ℕ
  R : ℕ
  dw : DwScr

/-- Generic loop specification shared by Lemma 9.9 (`dwLoopSpec`) and Lemma 9.2 (`scLoopSpec`). -/
def dwLoopSpecGen (w : ℕ)
    (Pre : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → Prop)
    (Out : HGraph ℕ ℕ → ℕ → SBDState → Prop) : Spec DwLoopIn where
  pre := fun x args =>
    ⨆ (qP : ℕ) (psP : ℕ) (hpP : ℕ),
      ⌜args = [x.L.descP, qP, x.q.length, psP, x.dw.bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP,
          x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP, x.dw.nodeOutP, x.dw.vOutP,
          x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        Pre x.G x.k x.S0 x.q ∧ DwCtx w x.k x.S0 x.q x.dw.M ∧ x.L.AddrsOk x.S0 w ∧
        dwSum x.S0 x.k x.q ≤ x.R ∧ x.b + x.R < 2 ^ w ∧
        qP + x.q.length < 2 ^ w ∧ psP + x.S0.capN < 2 ^ w ∧ hpP < 2 ^ w ∧ x.dw.Ok w⌝ *
      sbdAssn x.L x.S0 * Assn.list qP x.q * Assn.list psP (List.replicate x.S0.capN 0) *
      (hpP ↦ x.b) * Assn.tank x.b x.R * x.dw.assn
  post := fun x args r =>
    ⨆ (qP : ℕ) (psP : ℕ) (hpP : ℕ) (S' : SBDState) (ps' : List ℕ) (b' : ℕ) (R' : ℕ),
      ⌜args = [x.L.descP, qP, x.q.length, psP, x.dw.bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP,
          x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP, x.dw.nodeOutP, x.dw.vOutP,
          x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        r = 0 ∧ Out x.G x.k S' ∧ DwRes x.L w x.S0 (dwSum x.S0 x.k x.q) S' ∧ b' + R' < 2 ^ w ∧
        ps'.length = x.S0.capN⌝ *
      sbdAssn x.L S' * Assn.list qP x.q * Assn.list psP ps' *
      (hpP ↦ b') * Assn.tank b' R' * x.dw.assn

/-- **Lemma 9.9 as a loop.** -/
abbrev dwLoopSpec (w : ℕ) : Spec DwLoopIn :=
  dwLoopSpecGen w DwPre DwOut

/-- The loop state before turn `i - 1`: index `i`, store `S`, flags `ps`, and tank `(b, R)`. -/
abbrev DwLoopSt : Type := ℕ × SBDState × List ℕ × ℕ × ℕ

/-- The loop invariant before turn `i - 1`, parameterized by `Inv` and `Out`. -/
structure DwLoopInvGen (w : ℕ)
    (Inv : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → ℕ → SBDState → List ℕ → Prop)
    (Out : HGraph ℕ ℕ → ℕ → SBDState → Prop) (x : DwLoopIn) (a : DwLoopSt) : Prop where
  i_le : a.1 ≤ x.q.length
  inv : 0 < a.1 → Inv x.G x.k x.S0 x.q a.1 a.2.1 a.2.2.1
  out : a.1 = 0 → Out x.G x.k a.2.1
  res : DwRes x.L w x.S0 (dwSum x.S0 x.k (x.q.drop a.1)) a.2.1
  tank : dwSum x.S0 x.k (x.q.take a.1) ≤ a.2.2.2.2
  tank_w : a.2.2.2.1 + a.2.2.2.2 < 2 ^ w
  ps_len : a.2.2.1.length = x.S0.capN

theorem dwLoop_meets_gen {w : ℕ} {p : Program} {f stepP : ℕ}
    {Pre : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → Prop}
    {Inv : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → ℕ → SBDState → List ℕ → Prop}
    {Out : HGraph ℕ ℕ → ℕ → SBDState → Prop}
    (hp : p.procs[f]? = some (dwLoop stepP))
    (hstep : Meets w p stepP ((dwStepSpecGen w Pre Inv Out).withCost fun x _ =>
      dwStepCost x.k (saF x.S0 (x.q.getD x.i 0))))
    (hPre_pos : ∀ {G k S0 q}, Pre G k S0 q → 0 < q.length)
    (hInv_init : ∀ {G k S0 q}, Pre G k S0 q →
      Inv G k S0 q q.length S0 (List.replicate S0.capN 0)) :
    Meets w p f ((dwLoopSpecGen w Pre Out).withCost fun x _ =>
      dwSum x.S0 x.k x.q + 100 * x.q.length + 30) := by
  sep_enter ⟨G, L, k, S0, q, b, R, dw⟩ with hPre hC hAd hRq hbR hqP hpsP hhpP hdwOk
  have hI0 := hInv_init hPre
  have hlen : q.length < 2 ^ w := by wr_omega
  have hpos := hPre_pos hPre
  have hd0 : dwSum S0 k (q.drop q.length) = 0 := by rw [List.drop_length]; rfl
  have ht0 : dwSum S0 k (q.take q.length) = dwSum S0 k q := by rw [List.take_length]
  have hinit : DwLoopInvGen w Inv Out ⟨G, L, k, S0, q, b, R, dw⟩
      (q.length, S0, List.replicate S0.capN 0, b, R) :=
    { i_le := le_rfl
      inv := fun _ => hI0
      out := fun h => absurd h (by wr_omega)
      res := by show DwRes L w S0 (dwSum S0 k (q.drop q.length)) S0; rw [hd0]; exact DwRes.init hAd
      tank := by show dwSum S0 k (q.take q.length) ≤ R; rw [ht0]; exact hRq
      tank_w := hbR
      ps_len := List.length_replicate }
  sep_step
  sep_step
  sep_while (fun (a : DwLoopSt) =>
    (⟨[L.descP, qP, q.length, psP, dw.bufP, 2 * k, 2 * 2 ^ (2 * k), hpP,
        dw.aP, dw.fP, dw.tP, dw.stP, dw.outP, dw.hP, dw.nodeOutP, dw.vOutP, dw.bdOutP,
        dw.gBdOutP, dw.tcP, dw.moP, dw.ohP, dw.o2P, dw.om2P, a.1, 0],
      DwLoopInvGen w Inv Out ⟨G, L, k, S0, q, b, R, dw⟩ a,
      dwSum S0 k (q.take a.1) + 100 * a.1 + 20,
      [sbdAssn L a.2.1, Assn.list qP q, Assn.list psP a.2.2.1, hpP ↦ a.2.2.2.1,
        Assn.tank a.2.2.2.1 a.2.2.2.2, dw.assn]⟩ : SInv))
    (fun a => a.1)
    from ((q.length, S0, List.replicate S0.capN 0, b, R) : DwLoopSt)
    with ⟨i, S, ps, bb, RR⟩
  · -- One turn.
    obtain ⟨hi_le, hIi, -, hRs, hTk, hbw, hpsl⟩ := hinv
    dsimp only at hi_le hIi hRs hTk hbw hpsl
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by wr_omega⟩
    have hj : j < q.length := by wr_omega
    have hIj := hIi (by wr_omega)
    have hTk1 := dwSum_take S0 k hj
    sep_step
    sep_step from (⟨G, L, k, S0, q, j, S, ps, bb, RR, dw⟩ : DwStepIn)
    subst h
    all_goals first
      | wr_omega
      | exact ⟨by dsimp only; wr_omega, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, by dsimp only; wr_omega⟩
  · -- The end: the invariant at `0`.
    have hin : i = 0 := by wr_omega
    subst hin
    obtain ⟨-, -, hout, hRs, -, htw, hpsl⟩ := hinv
    dsimp only at hout hRs htw hpsl
    have hout' := hout rfl
    rw [List.drop_zero] at hRs
    sep_run

theorem dwLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (dwLoop stepP))
    (hstep : Meets w p stepP ((dwStepSpec w).withCost fun x _ =>
      dwStepCost x.k (saF x.S0 (x.q.getD x.i 0)))) :
    Meets w p f ((dwLoopSpec w).withCost fun x _ =>
      dwSum x.S0 x.k x.q + 100 * x.q.length + 30) :=
  dwLoop_meets_gen hp hstep (fun h => h.top.pos) (fun h => DwInv.init h)

end SBDState

end MinorDecomp
