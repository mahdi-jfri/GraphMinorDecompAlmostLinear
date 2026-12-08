module

public import MinorDecomp.Lean.UnbrLeanLoop
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Lemma 15.12 as a program

Lemma 15.12 (`lem:leanalglarge`): given an `(s, k)`-unbreakable graph `G`
with at least `(2s)^{k+2}` vertices, with `1 ≤ k ≤ s`, there is an algorithm that computes, in
time `s^{O(k)} ‖G‖`, a big-star-`k`-lean tree decomposition of `G`.

The program `lpMain` first fills the root bag with all the vertices and the stack with the
vertices of degree `< s` (`lpInit`), and then runs the loop `lpLoop` of `UnbrLeanLoop.lean`. Its
cost is `lpIterCost s k · (n + s n) + 40 n + 100`, which is `s^{O(k)} n`, since
`lpIterCost s k = 1000 · 4^k (s + 1)^{6k + 2} + 4000 (2s + 1)^3 + 100 s + 400`.

The module `lpMod` holds the procedures, and `lpMod_meets` is the module theorem.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Lemma 15.12: fill the root bag and the stack, then run the loop. -/
wram_def lpMain (init loop : ℕ)
    (o, nb, s, k, xm, zA, zB, dP, obP, vl, so, st, ofs, rm, qs, h, n) {
  qn := init(o, s, n, xm, qs)
  T := loop(o, nb, s, k, xm, zA, zB, dP, obP, vl, so, st, ofs, rm, qs, qn, h)
  return T
}

/-- The input of `lpMain`. -/
structure LpMainArg where
  /-- The graph. -/
  G : Graph
  /-- Its adjacency lists. -/
  N : ℕ → List ℕ
  /-- The bound on the size of the leaves. -/
  s : ℕ
  /-- The bound on the adhesion. -/
  k : ℕ
  /-- The stack array. -/
  qa : List ℕ
  /-- The scratch array of `wsFind`. -/
  buf : List ℕ
  /-- The output array of `wsFind`. -/
  ob : List ℕ
  /-- The scratch array of `alCut`. -/
  vb : List ℕ
  /-- The array of the separator. -/
  sb : List ℕ
  /-- The store of the leaves. -/
  st0 : List ℕ
  /-- The size of the tank. -/
  Tk : ℕ

/-- The spec of `lpMain`. Pre: `G` is `(s, k)`-unbreakable with at least `(2s)^{k+2}` vertices,
`1 ≤ k ≤ s`, the arrays have room, and the tank has `n · alW s s` cells. Post: the root bag `R`
(as marks), the leaves `Xs` (in the store, with their offsets), and the array `rem` describe the
star decomposition `starTD (lpRoot n R) (lpLeaves Xs rem)`, which is big-star-`k`-lean. -/
def lpMainSpec (w : ℕ) : Spec LpMainArg where
  pre x args := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (zA : ℕ) (zB : ℕ) (dP : ℕ) (obP : ℕ) (vl : ℕ)
      (so : ℕ) (st : ℕ) (ofs : ℕ) (rm : ℕ) (qs : ℕ) (h : ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, zA, zB, dP, obP, vl, so, st, ofs, rm, qs, h, x.G.n] ∧
      x.G.IsValid ∧ x.G.IsAdjList x.N ∧ x.G.IsUnbreakable x.s x.k ∧
      (2 * x.s) ^ (x.k + 2) ≤ x.G.n ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧ x.G.n + x.s * x.G.n ≤ x.qa.length ∧
      x.s * x.G.n + x.s ≤ x.st0.length ∧ x.buf.length = x.s ∧ x.ob.length = x.s ∧
      x.vb.length = 2 * x.s ∧ x.sb.length = x.s ∧ x.G.n * lpW x.s ≤ x.Tk ∧
      h + x.Tk < 2 ^ w ∧ x.s + 2 < 2 ^ w ∧ 2 * x.s < 2 ^ w ∧ x.qa.length < 2 ^ w ∧
      x.st0.length < 2 ^ w ∧ x.G.n + 1 < 2 ^ w ∧ lpW x.s < 2 ^ w ∧
      qs + x.qa.length < 2 ^ w ∧ st + x.st0.length < 2 ^ w ∧ ofs + x.G.n + 1 < 2 ^ w⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n ∅) *
      Assn.list zA (wsMarks x.G.n ∅) * Assn.list zB (wsMarks x.G.n ∅) * Assn.list dP x.buf *
      Assn.list obP x.ob * Assn.list vl x.vb * Assn.list so x.sb * Assn.list st x.st0 *
      Assn.list ofs (List.replicate (x.G.n + 1) 0) * Assn.list rm (List.replicate x.G.n 0) *
      Assn.list qs x.qa * Assn.tank h x.Tk
  post x args v := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (zA : ℕ) (zB : ℕ) (dP : ℕ) (obP : ℕ) (vl : ℕ)
      (so : ℕ) (st : ℕ) (ofs : ℕ) (rm : ℕ) (qs : ℕ) (h : ℕ) (R : Finset ℕ)
      (Xs : List (List ℕ)) (rem : List ℕ) (buf : List ℕ) (ob : List ℕ) (vb : List ℕ)
      (sb : List ℕ) (qa : List ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, zA, zB, dP, obP, vl, so, st, ofs, rm, qs, h, x.G.n] ∧
      v = Xs.length ∧
      (starTD (lpRoot x.G.n R) (lpLeaves Xs rem)).IsBigStarLean x.G x.s x.k
        (starTD.root (lpRoot x.G.n R) (lpLeaves Xs rem)) ∧
      R ⊆ Finset.range x.G.n ∧ (∀ i < Xs.length, ∀ u ∈ Xs.getD i [], u < x.G.n) ∧
      (∀ i < Xs.length, (Xs.getD i []).Nodup) ∧
      (∀ i < Xs.length, (Xs.getD i []).length < x.s) ∧ rem.length = x.G.n ∧ Xs.length ≤ x.G.n ∧
      buf.length = x.s ∧ ob.length = x.s ∧ vb.length = 2 * x.s ∧ sb.length = x.s ∧
      qa.length = x.qa.length⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n R) *
      Assn.list zA (wsMarks x.G.n ∅) * Assn.list zB (wsMarks x.G.n ∅) * Assn.list dP buf *
      Assn.list obP ob * Assn.list vl vb * Assn.list so sb *
      Assn.list st (Xs.flatten ++ x.st0.drop Xs.flatten.length) *
      Assn.list ofs (lpOfs Xs ++ (List.replicate (x.G.n + 1) 0).drop (Xs.length + 1)) *
      Assn.list rm rem * Assn.list qs qa * Assn.block h (Xs.length * lpW x.s) *
      Assn.tank (h + Xs.length * lpW x.s) (x.Tk - Xs.length * lpW x.s)

/-- The cost of `lpMain`, which is `s^{O(k)} n`. -/
def lpMainCost (x : LpMainArg) (_ : List ℕ) : ℕ :=
  lpIterCost x.s x.k * (x.G.n + x.s * x.G.n) + 40 * x.G.n + 100

theorem lpMain_meets {w : ℕ} {p : Program} {f init loop : ℕ}
    (hp : p.procs[f]? = some (lpMain init loop))
    (hinit : Meets w p init ((lpInitSpec w).withCost fun x _ => 40 * x.1 + 20))
    (hloop : Meets w p loop ((lpLoopSpec w).withCost lpLoopCost)) :
    Meets w p f ((lpMainSpec w).withCost lpMainCost) := by
  sep_enter ⟨G, N, s, k, qa, buf, ob, vb, sb, st0, Tk⟩ with hG hN hunbr hbig hk hks hqa hst0
    hbuf hob hvb hsb hTk hhw hsw hs2w hqw hstw hnw hWw hqsw hstw' hofw
  have hw : 1 < 2 ^ w := by wr_omega
  sep_step from (G.n, N, s, qa, nb)
  wr_set F := (List.range G.n).filter (lpLow N s) with hF
  have hFl : F.length ≤ G.n := by
    have := List.length_filter_le (lpLow N s) (List.range G.n)
    simpa using this
  have hQ : ∀ v, v ∈ F.reverse ↔ v ∈ G.lowDeg s := fun v => by
    rw [List.mem_reverse, (hN.mem_lowDeg hG), hF, List.mem_filter, List.mem_range]
    simp [lpLow]
  sep_apply (show Assn.list qs (F ++ qa.drop F.length) =
    Assn.list qs (F.reverse.reverse ++ qa.drop F.length) by rw [List.reverse_reverse])
  have hFr : F.length = F.reverse.length := (List.length_reverse).symm
  sep_step from (LpArg.mk G N s k F.reverse (qa.drop F.length) buf ob vb sb st0 Tk)
  · sep_run
    clear h_9 h_10 h_11 h_12 h_13
    have hlc : lpIterCost s k * F.length ≤ lpIterCost s k * G.n := Nat.mul_le_mul_left _ hFl
    simp only [lpLoopCost, lpMainCost, List.length_reverse]
    push_cast
    have hlc' : ((lpIterCost s k : ℕ) : ℤ) * (F.length : ℤ) ≤ (lpIterCost s k : ℤ) * (G.n : ℤ) := by
      exact_mod_cast hlc
    wr_linarith

/-! ## The module -/

/-- The procedures of Lemma 15.12. A program that places this module must also place
`wsFindMod`, `alCutMod`, `arrayMod`, `stackMod`, `Wram.incMod` and `Flow.flowMod`. -/
def lpMod : WordRAM.Module String :=
  ⟨[("lpInit", fun _ => lpInit),
    ("lpMarkS", fun _ => lpMarkS),
    ("lpApplyX", fun _ => lpApplyX),
    ("lpLoop", fun idx => lpLoop (idx "wsFind") (idx "alCut") (idx "lpMarkS") (idx "lpApplyX")),
    ("lpMain", fun idx => lpMain (idx "lpInit") (idx "lpLoop"))]⟩

theorem lpMod_noRand : lpMod.NoRand := by
  unfold lpMod
  wram_no_rand

/-- **Korhonen, Lemma 15.12**, in every program that places `lpMod` with `wsFindMod`, `alCutMod`,
`arrayMod`, `stackMod`, `Wram.incMod` and `Flow.flowMod`. -/
theorem lpMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : Wram.incMod.Placed p idx) (hfl : Flow.flowMod.Placed p idx)
    (hws : wsFindMod.Placed p idx) (hal : alCutMod.Placed p idx) (hp : lpMod.Placed p idx) :
    Meets w p (idx "lpMain") ((lpMainSpec w).withCost lpMainCost) := by
  have hfind := wsFindMod_meets (w := w) hws
  have hcut := alCutMod_meets hw harr hstk hinc hfl hal
  have hinit := lpInit_meets (w := w)
    (hp.get (n := "lpInit") (b := fun _ => lpInit) (by first | mem_step | simp [lpMod]))
  have hmarks := lpMarkS_meets (w := w)
    (hp.get (n := "lpMarkS") (b := fun _ => lpMarkS) (by first | mem_step | simp [lpMod]))
  have happly := lpApplyX_meets (w := w)
    (hp.get (n := "lpApplyX") (b := fun _ => lpApplyX) (by first | mem_step | simp [lpMod]))
  have hloop := lpLoop_meets
    (hp.get (n := "lpLoop") (b := fun idx => lpLoop (idx "wsFind") (idx "alCut") (idx "lpMarkS")
      (idx "lpApplyX")) (by first | mem_step | simp [lpMod])) hfind hcut hmarks happly
  exact lpMain_meets
    (hp.get (n := "lpMain") (b := fun idx => lpMain (idx "lpInit") (idx "lpLoop"))
      (by first | mem_step | simp [lpMod])) hinit hloop

end MinorDecomp
