module

public import MinorDecomp.Lean.TDToSBDLoopStep
import MinorDecomp.Wram.FastArithHook

/-!
# The split loop of Main Lemma 4.2

`tdsLoop` runs `tdsStep` at the places `j = k - 1, …, 0` of `ord`. Its specification takes the
invariant `LoopInv … k` at the star to `LoopInv … 0`, which gives the postcondition of Main
Lemma 4.2 by `loopInv_final`. The loop costs `O(∑ (wB b + |children of b|) + k)` over the split
nodes `b`, which is `O(N + k a)` when every adhesion of `T` has at most `a` vertices
(`remW_wB_le`, `remW_kids_le`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def tdsLoop (stepP : ℕ)
    (descP, ordP, brP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
      nn, c, k) {
  j := k
  while 0 < j {
    j := j - 1
    x := stepP(descP, ordP, brP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P,
      om2P, nn, c, j)
  }
  return 0
}

/-- `tdsLoop` makes no random choice. -/
theorem tdsLoop_noRand (stepP : ℕ) :
    (tdsLoop stepP).NoRand := by
  wram_no_rand

/-- Input of `tdsLoop`. -/
structure LoopIn where
  G : Graph
  X : LeafCtx
  z : Fin X.D.k
  c : Fin X.D.k
  L : SBDLayout
  S0 : SBDState
  S : SBDState
  ar : List ℕ
  cb : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ
  M : ℕ

/-- **The split loop.** `tdsLoop` takes the invariant of the split loop at the star (before
place `k`) to the invariant after place `0`. -/
@[expose] def tdsLoopSpec (w : ℕ) : Spec LoopIn where
  pre := fun x args => ⨆ (ordP : ℕ) (brP : ℕ) (hdP : ℕ) (nxP : ℕ) (arP : ℕ) (cP : ℕ)
      (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
    ⌜args = [x.L.descP, ordP, brP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP,
        o2P, om2P, x.X.N, x.c.1, x.X.D.k] ∧
      x.X.IsCenter x.z x.c ∧ x.X.N = x.G.n + x.G.m ∧ LeafCtx.LoopCaps x.G x.X x.c w x.M x.S0 ∧
      LeafCtx.LoopInv x.G x.X x.z x.c x.S0 x.X.D.k x.S x.ar ∧ x.L.AddrsOk x.S w ∧
      x.M ≤ x.cb.length ∧ x.M ≤ x.vOut.length ∧ x.M ≤ x.bdOut.length ∧
      x.M ≤ x.gBdOut.length ∧ 2 * x.M ≤ x.touched.length ∧ x.M ≤ x.mapOut.length ∧
      ordP + x.X.D.k < 2 ^ w ∧ brP + x.X.D.k < 2 ^ w ∧ arP + (x.X.N + x.X.D.k) < 2 ^ w ∧
      cP + x.cb.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ gBdOutP + x.gBdOut.length < 2 ^ w ∧
      tcP + x.touched.length < 2 ^ w ∧ moP + x.mapOut.length < 2 ^ w ∧
      ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list ordP x.X.ord * Assn.list brP x.X.brL *
    Assn.list hdP x.X.bk.1 * Assn.list nxP x.X.bk.2 * Assn.list arP x.ar *
    Assn.list cP x.cb * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
    Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched * Assn.list moP x.mapOut *
    (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x args r => ⨆ (ordP : ℕ) (brP : ℕ) (hdP : ℕ) (nxP : ℕ) (arP : ℕ) (cP : ℕ)
      (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (S' : SBDState) (ar' : List ℕ) (cb' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ),
    ⌜args = [x.L.descP, ordP, brP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP,
        o2P, om2P, x.X.N, x.c.1, x.X.D.k] ∧ r = 0 ∧
      LeafCtx.LoopInv x.G x.X x.z x.c x.S0 0 S' ar' ∧ x.L.AddrsOk S' w ∧
      cb'.length = x.cb.length ∧ vOut'.length = x.vOut.length ∧
      bdOut'.length = x.bdOut.length ∧ gBdOut'.length = x.gBdOut.length ∧
      touched'.length = x.touched.length ∧ mapOut'.length = x.mapOut.length⌝ *
    sbdAssn x.L S' * Assn.list ordP x.X.ord * Assn.list brP x.X.brL *
    Assn.list hdP x.X.bk.1 * Assn.list nxP x.X.bk.2 * Assn.list arP ar' *
    Assn.list cP cb' * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
    Assn.list gBdOutP gBdOut' * Assn.list tcP touched' * Assn.list moP mapOut' *
    (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') * (om2P ↦ c0') * (om2P + 1 ↦ c1')

theorem tdsLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (tdsLoop stepP))
    (hstep : Meets w p stepP ((tdsStepSpec w).withCost fun x _ => x.cost)) :
    Meets w p f ((tdsLoopSpec w).withCost fun x _ =>
      1740 * x.X.remW x.c (fun b => x.X.wB x.G b + (x.X.kidsI b).card) x.X.D.k +
        4200 * x.X.D.k + 30) := by
  sep_enter ⟨G, X, z, c, L, S0, S, ar, cb, vOut, bdOut, gBdOut, touched, mapOut, M⟩
    with hC hN hcap hI hL hcb hvO hbO hgO htO hmO w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
  sep_step
  sep_while (fun (q : ℕ × SBDState × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, ordP, brP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
        X.N, c.1, X.D.k, q.1, 0],
      q.1 ≤ X.D.k ∧ LeafCtx.LoopInv G X z c S0 q.1 q.2.1 q.2.2.1 ∧ L.AddrsOk q.2.1 w ∧
        q.2.2.2.1.length = cb.length ∧ q.2.2.2.2.1.length = vOut.length ∧
        q.2.2.2.2.2.1.length = bdOut.length ∧ q.2.2.2.2.2.2.1.length = gBdOut.length ∧
        q.2.2.2.2.2.2.2.1.length = touched.length ∧ q.2.2.2.2.2.2.2.2.1.length = mapOut.length,
      1740 * X.remW c (fun b => X.wB G b + (X.kidsI b).card) q.1 + 4200 * q.1 + 20,
      [sbdAssn L q.2.1, Assn.list ordP X.ord, Assn.list brP X.brL, Assn.list hdP X.bk.1,
        Assn.list nxP X.bk.2, Assn.list arP q.2.2.1, Assn.list cP q.2.2.2.1,
        Assn.list vOutP q.2.2.2.2.1, Assn.list bdOutP q.2.2.2.2.2.1,
        Assn.list gBdOutP q.2.2.2.2.2.2.1, Assn.list tcP q.2.2.2.2.2.2.2.1,
        Assn.list moP q.2.2.2.2.2.2.2.2.1, ohP ↦ q.2.2.2.2.2.2.2.2.2.1,
        ohP + 1 ↦ q.2.2.2.2.2.2.2.2.2.2.1, o2P ↦ q.2.2.2.2.2.2.2.2.2.2.2.1,
        o2P + 1 ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.1, om2P ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        om2P + 1 ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩ : SInv))
    (fun q => q.1)
    from (X.D.k, S, ar, cb, vOut, bdOut, gBdOut, touched, mapOut, a0, a1, b0, b1, c0, c1)
    with ⟨j, Sc, arc, cbc, vOc, bOc, gOc, tOc, mOc, e0, e1, f0, f1, g0, g1⟩
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by wr_omega⟩
    have hrs := X.remW_succ (c := c) (fun b => X.wB G b + (X.kidsI b).card) j
    have hsc : (StepIn.mk G X z c L S0 Sc arc cbc vOc bOc gOc tOc mOc M j).cost =
        1740 * X.splitW c (fun b => X.wB G b + (X.kidsI b).card) j + 4100 := rfl
    sep_step
    sep_step from (StepIn.mk G X z c L S0 Sc arc cbc vOc bOc gOc tOc mOc M j)
  · obtain rfl : j = 0 := by wr_omega
    sep_run

end MinorDecomp
