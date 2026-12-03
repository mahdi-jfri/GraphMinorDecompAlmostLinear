module

public import MinorDecomp.Lean.DownWLStep

/-!
# The loop of Lemma 9.9

The loop takes the nodes in the reverse of a top-down order `q`, so that every child comes before
its parent. Each turn is `dwStep`. Before the turn `i - 1` the invariant `DwInv` holds at `i`, and
after the last turn (the root `q[0]`) the decomposition is downwards well-linked (`DwOut`).

The cost is the sum of the budgets of the turns, `dwSum S₀ k q`, which is the potential `Φ` of the
paper in this order, plus `O(|q|)`.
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

/-- The input of `dwLoop`: the start `S₀` with its top-down order `q`, the bound `M` on the
budget, the tank at `b` of `R` words, and the work areas. -/
structure DwLoopIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S0 : SBDState
  q : List ℕ
  M : ℕ
  b : ℕ
  R : ℕ
  B : List ℕ
  A0 : List ℕ
  F : List ℕ
  T : List ℕ
  stk : List ℕ
  o : List ℕ
  nodeOut : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  tc : List ℕ
  mapOut : List ℕ

/-- **Lemma 9.9 as a loop.** From a store that satisfies the hypotheses of Lemma 9.9 (`DwPre`)
and has room for the budget (`DwCtx`), `dwLoop` reaches a downwards well-linked store whose
torsos are `(2^{O(k)}, k)`-unbreakable and whose adhesions have size at most `2k`. -/
@[expose] def dwLoopSpec (w : ℕ) : Spec DwLoopIn where
  pre := fun x args =>
    ⨆ (qP : ℕ) (psP : ℕ) (bufP : ℕ) (hpP : ℕ) (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ)
      (hP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ)
      (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜args = [x.L.descP, qP, x.q.length, psP, bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP, aP, fP,
          tP, stP, outP, hP, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        DwPre x.G x.k x.S0 x.q ∧ DwCtx w x.k x.S0 x.q x.M ∧ x.L.AddrsOk x.S0 w ∧
        dwSum x.S0 x.k x.q ≤ x.R ∧ x.b + x.R < 2 ^ w ∧
        DwAreas w x.M x.q x.S0.capN x.B x.A0 x.F x.T x.stk x.o x.nodeOut x.vOut x.bdOut
          x.gBdOut x.tc x.mapOut qP psP bufP hpP aP fP tP stP outP hP nodeOutP vOutP bdOutP
          gBdOutP tcP moP ohP o2P om2P⌝ *
      sbdAssn x.L x.S0 * Assn.list qP x.q * Assn.list psP (List.replicate x.S0.capN 0) *
      Assn.list bufP x.B * (hpP ↦ x.b) * Assn.tank x.b x.R *
      Assn.list aP x.A0 * Assn.list fP x.F * Assn.list tP x.T *
      Assn.list stP x.stk * (outP ↦ o0) * Assn.list (outP + 1) x.o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP x.nodeOut * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
      Assn.list gBdOutP x.gBdOut * Assn.list tcP x.tc * Assn.list moP x.mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x args r =>
    ⨆ (qP : ℕ) (psP : ℕ) (bufP : ℕ) (hpP : ℕ) (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ)
      (hP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (S' : SBDState) (ps' : List ℕ) (b' : ℕ) (R' : ℕ)
      (B : List ℕ) (A : List ℕ) (F : List ℕ) (T : List ℕ) (stk : List ℕ) (o : List ℕ)
      (nodeOut : List ℕ) (vOut : List ℕ) (bdOut : List ℕ) (gBdOut : List ℕ) (tc : List ℕ)
      (mapOut : List ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ)
      (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜args = [x.L.descP, qP, x.q.length, psP, bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP, aP, fP,
          tP, stP, outP, hP, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        r = 0 ∧ DwOut x.G x.k S' ∧ DwRes x.L w x.S0 (dwSum x.S0 x.k x.q) S' ∧ b' + R' < 2 ^ w ∧
        ps'.length = x.S0.capN ∧ B.length = x.B.length ∧ A.length = x.A0.length ∧
        F.length = x.F.length ∧ T.length = x.T.length ∧ stk.length = x.stk.length ∧
        o.length = x.o.length ∧ nodeOut.length = x.nodeOut.length ∧
        vOut.length = x.vOut.length ∧ bdOut.length = x.bdOut.length ∧
        gBdOut.length = x.gBdOut.length ∧ tc.length = x.tc.length ∧
        mapOut.length = x.mapOut.length⌝ *
      sbdAssn x.L S' * Assn.list qP x.q * Assn.list psP ps' * Assn.list bufP B *
      (hpP ↦ b') * Assn.tank b' R' *
      Assn.list aP A * Assn.list fP F * Assn.list tP T *
      Assn.list stP stk * (outP ↦ o0) * Assn.list (outP + 1) o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP nodeOut * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      Assn.list gBdOutP gBdOut * Assn.list tcP tc * Assn.list moP mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)

/-- The state of the loop before the turn `i - 1`: the index `i`, the store, the flags, the tank,
the work areas and the cells of the work areas. It is a tuple so that the loop tactic can find
its parts. -/
abbrev DwLoopSt : Type := ℕ × SBDState × List ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The part `i` of the state. -/
@[reducible] def DwLoopSt.i (a : DwLoopSt) : ℕ := a.1

/-- The part `S` of the state. -/
@[reducible] def DwLoopSt.S (a : DwLoopSt) : SBDState := a.2.1

/-- The part `ps` of the state. -/
@[reducible] def DwLoopSt.ps (a : DwLoopSt) : List ℕ := a.2.2.1

/-- The part `b` of the state. -/
@[reducible] def DwLoopSt.b (a : DwLoopSt) : ℕ := a.2.2.2.1

/-- The part `R` of the state. -/
@[reducible] def DwLoopSt.R (a : DwLoopSt) : ℕ := a.2.2.2.2.1

/-- The part `B` of the state. -/
@[reducible] def DwLoopSt.B (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.1

/-- The part `A` of the state. -/
@[reducible] def DwLoopSt.A (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.1

/-- The part `F` of the state. -/
@[reducible] def DwLoopSt.F (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.1

/-- The part `T` of the state. -/
@[reducible] def DwLoopSt.T (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.2.1

/-- The part `stk` of the state. -/
@[reducible] def DwLoopSt.stk (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.2.2.1

/-- The part `o` of the state. -/
@[reducible] def DwLoopSt.o (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.2.2.2.1

/-- The part `nodeOut` of the state. -/
@[reducible] def DwLoopSt.nodeOut (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `vOut` of the state. -/
@[reducible] def DwLoopSt.vOut (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `bdOut` of the state. -/
@[reducible] def DwLoopSt.bdOut (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `gBdOut` of the state. -/
@[reducible] def DwLoopSt.gBdOut (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `tc` of the state. -/
@[reducible] def DwLoopSt.tc (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `mapOut` of the state. -/
@[reducible] def DwLoopSt.mapOut (a : DwLoopSt) : List ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `o0` of the state. -/
@[reducible] def DwLoopSt.o0 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `s0` of the state. -/
@[reducible] def DwLoopSt.s0 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `s1` of the state. -/
@[reducible] def DwLoopSt.s1 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `s2` of the state. -/
@[reducible] def DwLoopSt.s2 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `s3` of the state. -/
@[reducible] def DwLoopSt.s3 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `a0` of the state. -/
@[reducible] def DwLoopSt.a0 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `a1` of the state. -/
@[reducible] def DwLoopSt.a1 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `b0` of the state. -/
@[reducible] def DwLoopSt.b0 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `b1` of the state. -/
@[reducible] def DwLoopSt.b1 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `c0` of the state. -/
@[reducible] def DwLoopSt.c0 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The part `c1` of the state. -/
@[reducible] def DwLoopSt.c1 (a : DwLoopSt) : ℕ := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The invariant of the loop before the turn `i - 1`, for the input `x`. -/
structure DwLoopInv (w : ℕ) (x : DwLoopIn) (a : DwLoopSt) : Prop where
  i_le : a.i ≤ x.q.length
  inv : 0 < a.i → DwInv x.G x.k x.S0 x.q a.i a.S a.ps
  out : a.i = 0 → DwOut x.G x.k a.S
  res : DwRes x.L w x.S0 (dwSum x.S0 x.k (x.q.drop a.i)) a.S
  tank : dwSum x.S0 x.k (x.q.take a.i) ≤ a.R
  tank_w : a.b + a.R < 2 ^ w
  ps_len : a.ps.length = x.S0.capN
  lens : a.B.length = x.B.length ∧ a.A.length = x.A0.length ∧ a.F.length = x.F.length ∧
    a.T.length = x.T.length ∧ a.stk.length = x.stk.length ∧ a.o.length = x.o.length ∧
    a.nodeOut.length = x.nodeOut.length ∧ a.vOut.length = x.vOut.length ∧
    a.bdOut.length = x.bdOut.length ∧ a.gBdOut.length = x.gBdOut.length ∧
    a.tc.length = x.tc.length ∧ a.mapOut.length = x.mapOut.length

/-- The invariant of the loop for a state given by its parts. -/
lemma dwLoopInv_of {w : ℕ} {x : DwLoopIn} {i : ℕ} {S : SBDState} {ps : List ℕ} {b R : ℕ}
    {B A F T stk o nodeOut vOut bdOut gBdOut tc mapOut : List ℕ}
    {o0 s0 s1 s2 s3 a0 a1 b0 b1 c0 c1 : ℕ}
    (h1 : i ≤ x.q.length) (h2 : 0 < i → DwInv x.G x.k x.S0 x.q i S ps)
    (h3 : i = 0 → DwOut x.G x.k S) (h4 : DwRes x.L w x.S0 (dwSum x.S0 x.k (x.q.drop i)) S)
    (h5 : dwSum x.S0 x.k (x.q.take i) ≤ R) (h6 : b + R < 2 ^ w) (h7 : ps.length = x.S0.capN)
    (h8 : B.length = x.B.length ∧ A.length = x.A0.length ∧ F.length = x.F.length ∧
      T.length = x.T.length ∧ stk.length = x.stk.length ∧ o.length = x.o.length ∧
      nodeOut.length = x.nodeOut.length ∧ vOut.length = x.vOut.length ∧
      bdOut.length = x.bdOut.length ∧ gBdOut.length = x.gBdOut.length ∧
      tc.length = x.tc.length ∧ mapOut.length = x.mapOut.length) :
    DwLoopInv w x (i, S, ps, b, R, B, A, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut, tc, mapOut,
      o0, s0, s1, s2, s3, a0, a1, b0, b1, c0, c1) :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The work areas keep their room when their lengths stay. -/
lemma DwAreas.of_len {w M : ℕ} {q : List ℕ} {capN : ℕ}
    {B A0 F T stk o nodeOut vOut bdOut gBdOut tc mapOut : List ℕ}
    {B' A' F' T' stk' o' nodeOut' vOut' bdOut' gBdOut' tc' mapOut' : List ℕ}
    {qP psP bufP hpP aP fP tP stP outP hP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ}
    (h : DwAreas w M q capN B A0 F T stk o nodeOut vOut bdOut gBdOut tc mapOut qP psP bufP hpP
      aP fP tP stP outP hP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P)
    (hl : B'.length = B.length ∧ A'.length = A0.length ∧ F'.length = F.length ∧
      T'.length = T.length ∧ stk'.length = stk.length ∧ o'.length = o.length ∧
      nodeOut'.length = nodeOut.length ∧ vOut'.length = vOut.length ∧
      bdOut'.length = bdOut.length ∧ gBdOut'.length = gBdOut.length ∧
      tc'.length = tc.length ∧ mapOut'.length = mapOut.length) :
    DwAreas w M q capN B' A' F' T' stk' o' nodeOut' vOut' bdOut' gBdOut' tc' mapOut' qP psP bufP
      hpP aP fP tP stP outP hP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := hl
  unfold DwAreas at h ⊢
  rw [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12]
  exact h

/-- Unfolds the parts of the loop states in all hypotheses and the goal. -/
local macro "dw_parts" : tactic => `(tactic| try dsimp only [
    DwLoopSt.i, DwLoopSt.S, DwLoopSt.ps, DwLoopSt.b, DwLoopSt.R, DwLoopSt.B, DwLoopSt.A,
    DwLoopSt.F, DwLoopSt.T, DwLoopSt.stk, DwLoopSt.o, DwLoopSt.nodeOut, DwLoopSt.vOut,
    DwLoopSt.bdOut, DwLoopSt.gBdOut, DwLoopSt.tc, DwLoopSt.mapOut, DwLoopSt.o0, DwLoopSt.s0,
    DwLoopSt.s1, DwLoopSt.s2, DwLoopSt.s3, DwLoopSt.a0, DwLoopSt.a1, DwLoopSt.b0, DwLoopSt.b1,
    DwLoopSt.c0, DwLoopSt.c1] at *)

set_option maxHeartbeats 4000000 in
theorem dwLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (dwLoop stepP))
    (hstep : Meets w p stepP ((dwStepSpec w).withCost fun x _ =>
      dwStepCost x.k (saF x.S0 (x.q.getD x.i 0)))) :
    Meets w p f ((dwLoopSpec w).withCost fun x _ =>
      dwSum x.S0 x.k x.q + 100 * x.q.length + 30) := by
  sep_enter ⟨G, L, k, S0, q, M, b, R, B, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut, tc,
    mapOut⟩ with hPre hC hAd hRq hbR hAr
  have hAr0 := hAr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hqP, -⟩ := hAr0
  have hI0 := DwInv.init hPre
  have hlen : q.length < 2 ^ w := by wr_omega
  have hpos := hPre.top.pos
  have hd0 : dwSum S0 k (q.drop q.length) = 0 := by rw [List.drop_length]; rfl
  have ht0 : dwSum S0 k (q.take q.length) = dwSum S0 k q := by rw [List.take_length]
  have hinit : DwLoopInv w ⟨G, L, k, S0, q, M, b, R, B, A0, F, T, stk, o, nodeOut, vOut, bdOut,
      gBdOut, tc, mapOut⟩ (q.length, S0, List.replicate S0.capN 0, b, R, B, A0, F, T, stk, o,
      nodeOut, vOut, bdOut, gBdOut, tc, mapOut, o0, s0, s1, s2, s3, a0, a1, b0, b1, c0, c1) :=
    { i_le := le_rfl
      inv := fun _ => hI0
      out := fun h => absurd (show q.length = 0 from h) (by wr_omega)
      res := by show DwRes L w S0 (dwSum S0 k (q.drop q.length)) S0; rw [hd0]; exact DwRes.init hAd
      tank := by show dwSum S0 k (q.take q.length) ≤ R; rw [ht0]; exact hRq
      tank_w := hbR
      ps_len := List.length_replicate
      lens := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
  sep_step
  sep_step
  sep_while (fun (a : DwLoopSt) =>
    (⟨[L.descP, qP, q.length, psP, bufP, 2 * k, 2 * 2 ^ (2 * k), hpP, aP, fP, tP, stP, outP, hP,
        nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, a.i, 0],
      DwLoopInv w ⟨G, L, k, S0, q, M, b, R, B, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut,
        tc, mapOut⟩ a,
      dwSum S0 k (q.take a.i) + 100 * a.i + 20,
      [sbdAssn L a.S, Assn.list qP q, Assn.list psP a.ps, Assn.list bufP a.B, hpP ↦ a.b,
        Assn.tank a.b a.R, Assn.list aP a.A, Assn.list fP a.F, Assn.list tP a.T,
        Assn.list stP a.stk, outP ↦ a.o0, Assn.list (outP + 1) a.o, hP ↦ a.s0, hP + 1 ↦ a.s1,
        hP + 2 ↦ a.s2, hP + 3 ↦ a.s3, Assn.list nodeOutP a.nodeOut, Assn.list vOutP a.vOut,
        Assn.list bdOutP a.bdOut, Assn.list gBdOutP a.gBdOut, Assn.list tcP a.tc,
        Assn.list moP a.mapOut, ohP ↦ a.a0, ohP + 1 ↦ a.a1, o2P ↦ a.b0, o2P + 1 ↦ a.b1,
        om2P ↦ a.c0, om2P + 1 ↦ a.c1]⟩ : SInv))
    (fun a => a.i)
    from ((q.length, S0, List.replicate S0.capN 0, b, R, B, A0, F, T, stk, o, nodeOut, vOut,
      bdOut, gBdOut, tc, mapOut, o0, s0, s1, s2, s3, a0, a1, b0, b1, c0, c1) : DwLoopSt)
    with ⟨i, S, ps, bb, RR, B1, A1, F1, T1, stk1, o1, nodeOut1, vOut1, bdOut1, gBdOut1, tc1,
      mapOut1, o01, s01, s11, s21, s31, a01, a11, b01, b11, c01, c11⟩
  all_goals dw_parts
  · -- One turn.
    obtain ⟨hi_le, hIi, -, hRs, hTk, hbw, hpsl, hl⟩ := hinv
    dw_parts
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by wr_omega⟩
    have hj : j < q.length := by wr_omega
    have hIj := hIi (by wr_omega)
    have hAr1 := hAr.of_len hl
    have hTk1 := dwSum_take S0 k hj
    sep_step
    sep_step from (⟨G, L, k, S0, q, M, j, S, ps, bb, RR, B1, A1, F1, T1, stk1, o1, nodeOut1,
      vOut1, bdOut1, gBdOut1, tc1, mapOut1⟩ : DwStepIn)
    subst h
    all_goals first
      | wr_omega
      | exact dwLoopInv_of (by dsimp only; wr_omega) ‹_› ‹_› ‹_› ‹_› ‹_› (by dsimp only; wr_omega)
          (by dsimp only; wr_omega)
  · -- The end: the invariant at `0`.
    have hin : i = 0 := by wr_omega
    subst hin
    obtain ⟨-, -, hout, hRs, -, htw, hpsl, hl⟩ := hinv
    dw_parts
    have hout' := hout rfl
    rw [List.drop_zero] at hRs
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := hl
    sep_run
  wr_omega

end SBDState

end MinorDecomp
