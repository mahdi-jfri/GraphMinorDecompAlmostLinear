module

public import MinorDecomp.Lean.UnbrLeanEnumTwo
import MinorDecomp.Wram.FastArithHook

/-!
# The branching of the second type (for Korhonen, Lemma 15.17)

When no vertex of `D' \ R'` has a neighbour in `L \ D'`, the proof of Lemma 15.17
(`lem:compwelstrucleanwit`) outputs `(D', R')` and then branches on each
vertex `w ∈ N(D') ∩ L`: into `(D' + w, R' + w)`, and also into `(D' + w, R')` when `G[D' \ R']`
has fewer than `k` components. The programs of this file make these branches.

* `wsBranchU` branches on each neighbour `w ∉ D'` of degree `< s` of one vertex `u ∈ D'`, by
  `wsTwo` with the parts `P ++ [{w}]` for the child `(D' + w, R')`.
* `wsBranch` does this for each `u ∈ D'`.

Each returns as soon as a call finds a witness. A vertex `w` adjacent to several vertices of
`D'` is branched on once for each of them, so there are at most `s²` branches.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The credits of one neighbour in `wsBranchU`: the branch `wsTwo` and `80` steps. -/
def wsBrTurn (s k a b c : ℕ) : ℕ :=
  wsRecCost s k (a + 1) (b + 1) c + wsRecCost s k (a + 1) b (c + 1) + 160

/-- The facts that `wsBranchU` and `wsBranch` need at a state `x` with no edge from `D \ R` to
`L \ D`: those of `WsInv`, `|D| < s`, `|R| < k`, and the measure of the children below `M`. -/
def WsBrPre (w M : ℕ) (x : WsArg) : Prop :=
  WsInv w x ∧ x.Dl.length < x.s ∧ x.R.card < x.k ∧
    (∀ a ∈ x.Dl.toFinset \ x.R, ∀ b ∈ x.G.lowDeg x.s \ x.Dl.toFinset, ¬ x.G.adj.Adj a b) ∧
    x.s - (x.Dl.length + 1) < M

/-- No pair that extends a child of the branch on `y` passes the test: neither
`(D + y, R + y)`, nor `(D + y, R)` when `|P| < k`. -/
def WsNoneBr (x : WsArg) (y : ℕ) : Prop :=
  WsNone x.G x.s x.k x.v x.X (insert y x.Dl.toFinset) (insert y x.R) ∧
    (x.P.length < x.k → WsNone x.G x.s x.k x.v x.X (insert y x.Dl.toFinset) x.R)

/-- Branch on each neighbour `w` of `u` of state `0` and degree `< s`, and return the first
nonzero result. -/
wram_def wsBranchU (two : ℕ) (o, nb, s, k, xm, st, dP, nm, ob, a, b, c, u) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  r := 0
  for j in lo .. hi {
    y := mem[nb + j]
    if mem[st + y] == 0 {
      if mem[o + y + 1] - mem[o + y] < s {
        r := two(o, nb, s, k, xm, st, dP, nm, ob, a, b, c, y, c + 1)
        if r == 0 { skip } else { return r }
      }
    }
  }
  return 0
}

/-- `wsBranchU` at the state `x` for `u ∈ D`: it returns `r ≠ 0` with `WsFound`, or `0` when
no pair that extends a child of a branch on a neighbour `y ∉ D` of `u` of degree `< s` passes
the test. -/
def wsBranchUSpec (w M : ℕ) : Spec (WsArg × ℕ) where
  pre := fun (x, u) args => ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.Dl.length, x.R.card, x.P.length, u] ∧
      WsBrPre w M x ∧ u ∈ x.Dl⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X) *
      Assn.list st (wsSt x.G.n x.Dl.toFinset x.R) * Assn.list dP x.buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP x.ob
  post := fun (x, u) args r =>
    ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ) (buf' : List ℕ)
      (ob' : List ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.Dl.length, x.R.card, x.P.length, u] ∧
      x.Dl <+: buf' ∧ buf'.length = x.s ∧ ob'.length = x.s ∧
      (r ≠ 0 → WsFound x.G x.s x.k x.v x.X r ob') ∧
      (r = 0 → ∀ y ∈ x.N u, y ∉ x.Dl → (x.N y).length < x.s → WsNoneBr x y)⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X) *
      Assn.list st (wsSt x.G.n x.Dl.toFinset x.R) * Assn.list dP buf' *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob'

/-- The cost of `wsBranchU`. -/
def wsBranchUCost (x : WsArg × ℕ) (_ : List ℕ) : ℕ :=
  (x.1.N x.2).length * wsBrTurn x.1.s x.1.k x.1.Dl.length x.1.R.card x.1.P.length + 30

theorem wsBranchU_meets {w : ℕ} {p : Program} {f two M : ℕ}
    (hp : p.procs[f]? = some (wsBranchU two))
    (htwo : Meets w p two ((wsTwoSpec w M).withCost wsTwoCost)) :
    Meets w p f ((wsBranchUSpec w M).withCost wsBranchUCost) := by
  sep_enter ⟨⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩, u⟩ with hpre hu
  obtain ⟨⟨hG, hN, hS, hnd, hbuf, hbl, hob, hks, hw⟩, hDs, hRk, hcl0, hμ⟩ := hpre
  dsimp only at *
  simp only [wsBranchUCost]
  have hRD : R ⊆ Dl.toFinset := hS.1
  have huD : u ∈ Dl.toFinset := List.mem_toFinset.mpr hu
  obtain ⟨hun, hus⟩ := (hN.mem_lowDeg hG).mp (hS.2.1 huD)
  have hNn : ∀ x < G.n, ∀ y ∈ N x, y < G.n := fun x hx y hy =>
    (hG.adj_lt (((hN x hx).2 y).mp hy)).2
  sep_apply (adj_eq o nb G.n N).symm
  have hlo := length_offsets G.n N
  have hO0 : (offsets G.n N)[u]'(by wr_omega) = start N u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega)]
  have hO1 : (offsets G.n N)[u + 1]'(by wr_omega) = start N u + (N u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  sep_step
  have h0 : ∀ y ∈ (N u).take (start N u - start N u), y ∉ Dl → (N y).length < s →
      WsNoneBr ⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩ y := by simp
  have hPk : P.length ≤ k := hS.2.2.2.2.2
  have hc1w : P.length + 1 < 2 ^ w := by wr_omega
  have hUT : wsBrTurn s k Dl.length R.card P.length =
      (wsRecCost s k (Dl.length + 1) (R.card + 1) P.length +
        wsRecCost s k (Dl.length + 1) R.card (P.length + 1) + 150) + 10 := by
    unfold wsBrTurn; wr_omega
  rw [hUT]
  generalize hU : wsRecCost s k (Dl.length + 1) (R.card + 1) P.length +
      wsRecCost s k (Dl.length + 1) R.card (P.length + 1) + 150 = T
  sep_for (fun j (t : List ℕ × List ℕ × ℕ) => ⟨[o, nb, s, k, xm, st, dP, nm, obP, Dl.length,
      R.card, P.length, u, start N u, start N u + (N u).length, 0, j, t.2.2],
      start N u ≤ j ∧ Dl <+: t.1 ∧ t.1.length = s ∧ t.2.1.length = s ∧
        ∀ y ∈ (N u).take (j - start N u), y ∉ Dl → (N y).length < s →
          WsNoneBr ⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩ y,
      T * (start N u + (N u).length - j) + 5,
      [Assn.list o (offsets G.n N), Assn.list nb (targets G.n N), Assn.list xm (wsMarks G.n X),
        Assn.list st (wsSt G.n Dl.toFinset R), Assn.list dP t.1, Assn.list nm (wsMarks G.n ∅),
        Assn.list obP t.2.1]⟩) with ⟨buf₀, ob₀, y₀⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start N u + r := ⟨j - start N u, by wr_omega⟩
    have hr : r < (N u).length := by wr_omega
    rw [Nat.add_sub_cancel_left] at hinv_4
    rw [show start N u + r + 1 - start N u = r + 1 by wr_omega]
    have htk : (N u).take (r + 1) = (N u).take r ++ [(N u)[r]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some]
    have hlt := length_targets G.n N
    have hsu := start_succ N u
    have hsn := start_mono N (show u + 1 ≤ G.n by wr_omega)
    have hTg : (targets G.n N)[start N u + r]'(by wr_omega) = (N u)[r] := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hun hr, List.getD_eq_getElem _ _ hr]
    have hy : (N u)[r] < G.n := hNn u hun _ (List.getElem_mem hr)
    have hY0 : (offsets G.n N)[(N u)[r]]'(by wr_omega) = start N (N u)[r] := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega)]
    have hY1 : (offsets G.n N)[(N u)[r] + 1]'(by wr_omega) =
        start N (N u)[r] + (N (N u)[r]).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), start_succ]
    have hcr : T * ((start N u + (N u).length : ℕ) - (start N u + r : ℕ) : ℤ) =
        T * ((start N u + (N u).length : ℕ) - (start N u + r + 1 : ℕ) : ℤ) + T := by
      push_cast; ring
    have hTj : (T : ℤ) ≤ T * ((start N u : ℤ) + (N u).length - (start N u + r : ℕ)) := by
      have h1 : (1 : ℤ) ≤ (start N u : ℤ) + (N u).length - (start N u + r : ℕ) := by
        push_cast; wr_omega
      exact le_mul_of_one_le_right (by positivity) h1
    sep_step
    rw [hTg] at hy_1
    subst hy_1
    sep_step
    · rw [getElem_wsSt] at hcond
      have hyD : (N u)[r] ∉ Dl.toFinset := (wsSt_eq_zero_iff hRD).mp hcond
      sep_step
      · rw [hY0, hY1] at hcond_1
        have hys : (N (N u)[r]).length < s := by wr_omega
        have hyL : (N u)[r] ∈ G.lowDeg s \ Dl.toFinset :=
          Finset.mem_sdiff.mpr ⟨(hN.mem_lowDeg hG).mpr ⟨hy, hys⟩, hyD⟩
        have hadj : G.adj.Adj u (N u)[r] := ((hN u hun).2 _).mp (List.getElem_mem hr)
        have hpre2 : WsTwoPre w M ⟨G, N, s, k, v, X, Dl, R, P, buf₀, ob₀⟩ (N u)[r]
            (P ++ [{(N u)[r]}]) :=
          ⟨hG, hN, hnd, hinv_1, hinv_2, hinv_3, hks, hw, hy, fun h => hyD (List.mem_toFinset.mpr h),
            hDs, hRD, hRk, hS.addRes huD hyL hadj,
            fun h => hS.addFree hcl0 huD hyL hadj (by simp at h; wr_omega), hμ⟩
        have htc : ∀ l, (wsTwoCost (⟨G, N, s, k, v, X, Dl, R, P, buf₀, ob₀⟩, (N u)[r],
            P ++ [{(N u)[r]}]) l : ℤ) = T - 70 := by
          intro l
          rw [← hU]
          simp only [wsTwoCost, List.length_append, List.length_singleton]
          push_cast; ring
        sep_apply (adj_eq o nb G.n N)
        sep_step from (⟨G, N, s, k, v, X, Dl, R, P, buf₀, ob₀⟩, (N u)[r], P ++ [{(N u)[r]}])
        rw [htc]
        clear h_13
        rename' h => hb1, h_1 => hbl1, h_2 => hob1, h_3 => hf1, h_4 => hn1
        sep_step
        · sep_apply (adj_eq o nb G.n N).symm
          sep_run
          intro y' hy' hyD' hys'
          rw [htk] at hy'
          rcases List.mem_append.mp hy' with h | h
          · exact hinv_4 y' h hyD' hys'
          · rw [List.mem_singleton.mp h]
            obtain ⟨n1, n2⟩ := hn1 hcond_2
            exact ⟨n1, fun h' => n2 (by simp; wr_omega)⟩
        · sep_run
      · sep_run
        intro y' hy' hyD' hys'
        rw [htk] at hy'
        rcases List.mem_append.mp hy' with h | h
        · exact hinv_4 y' h hyD' hys'
        · rw [List.mem_singleton.mp h] at hys'; wr_omega
    · sep_run
      intro y' hy' hyD' hys'
      rw [htk] at hy'
      rcases List.mem_append.mp hy' with h | h
      · exact hinv_4 y' h hyD' hys'
      · rw [List.mem_singleton.mp h] at hyD'
        rw [getElem_wsSt] at hcond
        exact (hcond ((wsSt_eq_zero_iff hRD).mpr fun hh => hyD' (List.mem_toFinset.mp hh))).elim
  · sep_apply (adj_eq o nb G.n N)
    sep_run
    intro _ y hy hyD hys
    rw [show start N u + (N u).length - start N u = (N u).length by wr_omega,
      List.take_length] at hinv_4
    exact hinv_4 y hy hyD hys

/-- Branch on the neighbours of each of the first `a` vertices at `dP`, and return the first
nonzero result. -/
wram_def wsBranch (br1 : ℕ) (o, nb, s, k, xm, st, dP, nm, ob, a, b, c) {
  r := 0
  for i in 0 .. a {
    r := br1(o, nb, s, k, xm, st, dP, nm, ob, a, b, c, mem[dP + i])
    if r == 0 { skip } else { return r }
  }
  return 0
}

/-- `wsBranch` at the state `x`: it returns `r ≠ 0` with `WsFound`, or `0` when no pair that
extends a child of a branch on a vertex `y ∉ D` of degree `< s` adjacent to `D` passes the
test. -/
def wsBranchSpec (w M : ℕ) : Spec WsArg where
  pre x args := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.Dl.length, x.R.card, x.P.length] ∧
      WsBrPre w M x⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X) *
      Assn.list st (wsSt x.G.n x.Dl.toFinset x.R) * Assn.list dP x.buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP x.ob
  post x args r :=
    ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ) (buf' : List ℕ)
      (ob' : List ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.Dl.length, x.R.card, x.P.length] ∧
      x.Dl <+: buf' ∧ buf'.length = x.s ∧ ob'.length = x.s ∧
      (r ≠ 0 → WsFound x.G x.s x.k x.v x.X r ob') ∧
      (r = 0 → ∀ u ∈ x.Dl, ∀ y ∈ x.N u, y ∉ x.Dl → (x.N y).length < x.s → WsNoneBr x y)⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X) *
      Assn.list st (wsSt x.G.n x.Dl.toFinset x.R) * Assn.list dP buf' *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob'

/-- The cost of `wsBranch`: at most `s` neighbours of each vertex of `D`. -/
def wsBranchCost (x : WsArg) (_ : List ℕ) : ℕ :=
  x.Dl.length * (x.s * wsBrTurn x.s x.k x.Dl.length x.R.card x.P.length + 70) + 20

theorem wsBranch_meets {w : ℕ} {p : Program} {f br1 M : ℕ}
    (hp : p.procs[f]? = some (wsBranch br1))
    (hbr1 : Meets w p br1 ((wsBranchUSpec w M).withCost wsBranchUCost)) :
    Meets w p f ((wsBranchSpec w M).withCost wsBranchCost) := by
  sep_enter ⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩ with hpre
  have hpre' := hpre
  obtain ⟨⟨hG, hN, hS, hnd, hbuf, hbl, hob, hks, hw⟩, hDs, hRk, hcl0, hμ⟩ := hpre
  dsimp only at *
  simp only [wsBranchCost]
  generalize hT : wsBrTurn s k Dl.length R.card P.length = T
  have h0 : ∀ u ∈ Dl.take 0, ∀ y ∈ N u, y ∉ Dl → (N y).length < s →
      WsNoneBr ⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩ y := by simp
  sep_step
  sep_for (fun i (t : List ℕ × List ℕ) => ⟨[o, nb, s, k, xm, st, dP, nm, obP, Dl.length,
      R.card, P.length, 0, i],
      i ≤ Dl.length ∧ Dl <+: t.1 ∧ t.1.length = s ∧ t.2.length = s ∧
        ∀ u ∈ Dl.take i, ∀ y ∈ N u, y ∉ Dl → (N y).length < s →
          WsNoneBr ⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩ y,
      (s * T + 60) * (Dl.length - i) + 5,
      [Assn.adj o nb G.n N, Assn.list xm (wsMarks G.n X),
        Assn.list st (wsSt G.n Dl.toFinset R), Assn.list dP t.1, Assn.list nm (wsMarks G.n ∅),
        Assn.list obP t.2]⟩) with ⟨buf₀, ob₀⟩
  · have hb : buf₀[i]'(by wr_omega) = Dl[i] := (hinv_1.getElem hhi).symm
    have hu : Dl[i] ∈ Dl := List.getElem_mem hhi
    have hus : (N Dl[i]).length < s :=
      ((hN.mem_lowDeg hG).mp (hS.2.1 (List.mem_toFinset.mpr hu))).2
    have htk : Dl.take (i + 1) = Dl.take i ++ [Dl[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    have hpre2 : WsBrPre w M ⟨G, N, s, k, v, X, Dl, R, P, buf₀, ob₀⟩ :=
      ⟨⟨hG, hN, hS, hnd, hinv_1, hinv_2, hinv_3, hks, hw⟩, hDs, hRk, hcl0, hμ⟩
    have hdeg : ((N Dl[i]).length * T : ℤ) ≤ s * T := by
      have : (N Dl[i]).length * T ≤ s * T := Nat.mul_le_mul_right _ hus.le
      exact_mod_cast this
    have hcr : ((s : ℤ) * T + 60) * ((Dl.length : ℤ) - i) =
        ((s : ℤ) * T + 60) * ((Dl.length : ℤ) - ((i + 1 : ℕ) : ℤ)) + ((s : ℤ) * T + 60) := by
      push_cast; ring
    have hcr1 : ((s : ℤ) * T + 60) ≤ ((s : ℤ) * T + 60) * ((Dl.length : ℤ) - i) := by
      have h1 : (1 : ℤ) ≤ (Dl.length : ℤ) - i := by wr_omega
      exact le_mul_of_one_le_right (by positivity) h1
    have hbc : ∀ l, (wsBranchUCost (⟨G, N, s, k, v, X, Dl, R, P, buf₀, ob₀⟩, Dl[i]) l : ℤ) =
        (N Dl[i]).length * T + 30 := by
      intro l; simp only [wsBranchUCost, ← hT]; push_cast; ring
    sep_step from (⟨G, N, s, k, v, X, Dl, R, P, buf₀, ob₀⟩, Dl[i])
    clear h_12
    rename' h => hb1, h_1 => hbl1, h_2 => hob1, h_3 => hf1, h_4 => hn1
    rw [hbc]
    sep_step
    · sep_run
      intro u hu y hy hyD hys
      rw [htk] at hu
      rcases List.mem_append.mp hu with h | h
      · exact hinv_4 u h y hy hyD hys
      · rw [List.mem_singleton.mp h] at hy
        exact hn1 hcond y hy hyD hys
    · sep_run
  · sep_run
    intro _ u hu y hy hyD hys
    rw [List.take_length] at hinv_4
    exact hinv_4 u hu y hy hyD hys

end MinorDecomp
