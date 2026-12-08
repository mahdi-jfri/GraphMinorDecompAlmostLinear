module

public import MinorDecomp.Lean.UnbrLeanEnumBranch
import MinorDecomp.Wram.FastArithHook

/-!
# The recursion of Korhonen, Lemma 15.17

This file proves the recursive program `wsRec` of the proof of Lemma 15.17
(`lem:compwelstrucleanwit`). A call `(D', R')` does the following.

* If `|D'| ≥ s` or `|R'| ≥ k`, no pair extends `(D', R')`, so it returns `0`.
* If a vertex `u ∈ D' \ R'` has a neighbour `w ∈ L \ D'` (found by `wsScan`), every pair that
  extends `(D', R')` contains `w`. The call branches into `(D' + w, R' + w)` and
  `(D' + w, R')` by `wsTwo`. This is the branching of the first type.
* Otherwise `(D', R')` itself satisfies conditions 1–6, and `wsTest` tests it. If it fails, the
  call branches on each vertex `w ∈ N(D') ∩ L` by `wsBranch`. This is the branching of the
  second type.

The cost of a call is `wsRecCost s k |D'| |R'| |P|`. The bounds `wsTree_forced` and
`wsTree_free` of `MinorDecomp/Lean/UnbrLeanEnumMath.lean` show that the cost of the children
and the work `wsW s` of the call fit in it.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The costs -/

lemma wsW_bound {s a : ℕ} (ha : a < s) : 320 * (a * s) + 370 * a + 440 ≤ wsW s := by
  unfold wsW
  have h1 : a * s ≤ s * s := Nat.mul_le_mul_right s ha.le
  wr_nlinarith

/-- A call with a branching of the second type: the scan, the test, the branches and `200`
steps fit in the cost of the call. -/
lemma wsRecCost_free {s k a b c : ℕ} (ha : a < s) (hb : b < k) (hc : c ≤ k) :
    a * (45 * s + 60) + 20 + (a * (115 * s + 240) + 200) +
        (a * (s * wsBrTurn s k a b c + 70) + 20) + 200 ≤ wsRecCost s k a b c := by
  unfold wsBrTurn wsRecCost
  rw [show 2 * k - (b + 1) - c = 2 * k - b - c - 1 by wr_omega,
    show 2 * k - b - (c + 1) = 2 * k - b - c - 1 by wr_omega]
  have hf := wsTree_free (s := s) (d := s - (a + 1)) (β := 2 * k - b - c) (q := 2 * (a * s))
    (by wr_omega) (by wr_nlinarith [Nat.mul_le_mul_right s ha.le])
  rw [show s - (a + 1) + 1 = s - a by wr_omega] at hf
  generalize wsTree s (s - (a + 1)) (2 * k - b - c - 1) = X at *
  generalize wsTree s (s - a) (2 * k - b - c) = Y at *
  have hW := wsW_bound ha
  generalize wsW s = W at *
  have hY := Nat.mul_le_mul_left W hf
  have e : a * (s * (W * X + W * X + 160) + 70) = 2 * (a * s) * (W * X) + 160 * (a * s) + 70 * a := by
    ring
  have e2 : W * (1 + 2 * (a * s) * X) = W + 2 * (a * s) * (W * X) := by ring
  rw [e]
  rw [e2] at hY
  wr_nlinarith

/-- A call with a branching of the first type: the scan, the two children and `200` steps fit in
the cost of the call. -/
lemma wsRecCost_forced {s k a b c : ℕ} (ha : a < s) (hb : b < k) (hc : c ≤ k) :
    a * (45 * s + 60) + 20 +
        (wsRecCost s k (a + 1) (b + 1) c + wsRecCost s k (a + 1) b c + 80) + 200 ≤
      wsRecCost s k a b c := by
  unfold wsRecCost
  rw [show 2 * k - (b + 1) - c = 2 * k - b - c - 1 by wr_omega]
  have hf := wsTree_forced s (s - (a + 1)) (β := 2 * k - b - c) (by wr_omega)
  rw [show s - (a + 1) + 1 = s - a by wr_omega] at hf
  generalize wsTree s (s - (a + 1)) (2 * k - b - c - 1) = X at *
  generalize wsTree s (s - (a + 1)) (2 * k - b - c) = X' at *
  generalize wsTree s (s - a) (2 * k - b - c) = Y at *
  have hW := wsW_bound ha
  generalize wsW s = W at *
  have hY := Nat.mul_le_mul_left W hf
  have e2 : W * (1 + X' + X) = W + W * X' + W * X := by ring
  rw [e2] at hY
  have : a * (45 * s + 60) ≤ 320 * (a * s) + 370 * a := by wr_nlinarith
  wr_omega

lemma wsRecCost_ge (s k a b c : ℕ) : 400 ≤ wsRecCost s k a b c := by
  unfold wsRecCost wsW
  have h1 := one_le_wsTree s (s - a) (2 * k - b - c)
  have h2 : 400 ≤ 400 * (s + 1) * (s + 1) := by wr_nlinarith
  calc 400 ≤ 400 * (s + 1) * (s + 1) := h2
    _ ≤ 400 * (s + 1) * (s + 1) * wsTree s (s - a) (2 * k - b - c) := Nat.le_mul_of_pos_right _ h1

/-! ## The recursive call -/

/-- A recursive call of the proof of Lemma 15.17 for the pair `(D', R')` with `a = |D'|`,
`b = |R'|` and `c` parts. -/
wram_def wsRec (scan test two br : ℕ) (o, nb, s, k, xm, st, dP, nm, ob, a, b, c) {
  if a < s {
    if b < k {
      y := scan(o, nb, s, st, dP, a)
      if y == 0 {
        r := test(o, nb, s, k, xm, st, dP, nm, ob, a, b)
        if r == 0 {
          r := br(o, nb, s, k, xm, st, dP, nm, ob, a, b, c)
        }
        return r
      }
      r := two(o, nb, s, k, xm, st, dP, nm, ob, a, b, c, y - 1, c)
      return r
    }
  }
  return 0
}

theorem wsRec_meets {w : ℕ} {p : Program} {f scan test two br br1 : ℕ}
    (hp : p.procs[f]? = some (wsRec scan test two br))
    (hpt : p.procs[two]? = some (wsTwo f))
    (hpb : p.procs[br]? = some (wsBranch br1))
    (hpb1 : p.procs[br1]? = some (wsBranchU two))
    (hscan : Meets w p scan ((wsScanSpec w).withCost fun x _ =>
      x.2.2.2.1.length * (45 * x.2.2.1 + 60) + 20))
    (htest : Meets w p test ((wsTestSpec w).withCost fun x _ =>
      x.2.2.2.2.2.1.length * (115 * x.2.2.1 + 240) + 200)) :
    Meets w p f ((wsRecSpec w).withCost wsRecCostOf) := by
  refine meets_of_below wsMeasure hp fun M hM => ?_
  have htwo := wsTwo_meets hpt hM
  have hbr := wsBranch_meets hpb (wsBranchU_meets hpb1 htwo)
  sep_enter ⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩ with hμ hinv
  obtain ⟨hG, hN, hS, hnd, hbuf, hbl, hob, hks, hw⟩ := hinv
  simp only [wsMeasure] at hμ
  simp only [wsRecCostOf]
  dsimp only at *
  have hRD : R ⊆ Dl.toFinset := hS.1
  have hDc : Dl.toFinset.card = Dl.length := List.toFinset_card_of_nodup hnd
  have hPk : P.length ≤ k := hS.2.2.2.2.2
  have hcg := wsRecCost_ge s k Dl.length R.card P.length
  have hprune : (s ≤ Dl.length ∨ k ≤ R.card) → WsNone G s k v X Dl.toFinset R := by
    intro h D₂ R₂ hp₂ he
    have := wsExt_card hp₂ he
    wr_omega
  have hDL : ∀ u ∈ Dl, u < G.n ∧ (N u).length < s := fun u hu =>
    (hN.mem_lowDeg hG).mp (hS.2.1 (List.mem_toFinset.mpr hu))
  have hNn : ∀ x < G.n, ∀ y ∈ N x, y < G.n := fun x hx y hy =>
    (hG.adj_lt (((hN x hx).2 y).mp hy)).2
  sep_step
  · sep_step
    · have hDs : Dl.length < s := hcond
      have hRk : R.card < k := hcond_1
      have hμ' : s - (Dl.length + 1) < M := by wr_omega
      sep_step
      sep_step from (G.n, N, s, Dl, buf, R)
      rename' h => hs0, h_1 => hs1
      sep_step
      sep_step
      · -- no vertex of `D \ R` has a neighbour in `L \ D`
        have hcl0 : ∀ a ∈ Dl.toFinset \ R, ∀ b ∈ G.lowDeg s \ Dl.toFinset, ¬ G.adj.Adj a b := by
          intro a ha b hb hab
          have haD := (Finset.mem_sdiff.mp ha).1
          have han := (hDL a (List.mem_toFinset.mp haD)).1
          have hbN : b ∈ N a := ((hN a han).2 b).mpr hab
          have hbs := ((hN.mem_lowDeg hG).mp (Finset.mem_sdiff.mp hb).1).2
          have := hs0 hcond_2 a ha b hbN (Finset.mem_sdiff.mp hb).2
          wr_omega
        have hpair : IsWSPair G s k v Dl.toFinset R := hS.isWSPair (by wr_omega) hRk hcl0
        sep_step
        sep_step from (G.n, N, s, k, X, Dl, buf, R, ob)
        rename' h => hobl, h_1 => ht1, h_2 => ht0
        have hob' : ob'.length = s := by wr_omega
        have hDn : Dl.toFinset ⊆ Finset.range G.n := fun u hu =>
          Finset.mem_range.mpr (hDL u (List.mem_toFinset.mp hu)).1
        have hfc := wsRecCost_free hDs hRk hPk
        sep_step
        sep_step
        · have hna : ¬ WSAccept G s k X Dl.toFinset R := fun h =>
            ht0 hcond_3 ((wsAcceptL_iff hN hG hDn hRD).mpr h)
          have hpre2 : WsBrPre w M ⟨G, N, s, k, v, X, Dl, R, P, buf, ob'⟩ :=
            ⟨⟨hG, hN, hS, hnd, hbuf, hbl, hob', hks, hw⟩, hDs, hRk, hcl0, hμ'⟩
          have hbc : ∀ l, (wsBranchCost ⟨G, N, s, k, v, X, Dl, R, P, buf, ob'⟩ l : ℤ) =
              ((Dl.length * (s * wsBrTurn s k Dl.length R.card P.length + 70) + 20 : ℕ) : ℤ) := by
            intro l; rfl
          sep_step from ⟨G, N, s, k, v, X, Dl, R, P, buf, ob'⟩
          rw [hbc]
          rename' h => hb1, h_1 => hbl1, h_2 => hob1, h_3 => hf1, h_4 => hn1
          sep_run
          intro h0 D₂ R₂ hp₂ he
          by_cases hD : D₂ = Dl.toFinset
          · rw [hD, wsExt_eq hp₂ he hD]
            exact hna
          obtain ⟨u, hu, w', hw'D₂, hw'D, huw⟩ := wsExt_exists_adj hp₂ he hD hS.2.2.1
          have hun := (hDL u (List.mem_toFinset.mp hu)).1
          have hw'N : w' ∈ N u := ((hN u hun).2 w').mpr huw
          have hw's := ((hN.mem_lowDeg hG).mp (hp₂.2.1 hw'D₂)).2
          obtain ⟨n1, n2⟩ := hn1 h0 u (List.mem_toFinset.mp hu) w' hw'N
            (fun h => hw'D (List.mem_toFinset.mpr h)) hw's
          obtain ⟨e1, e2⟩ := wsExt_insert he hw'D₂
          by_cases hwR : w' ∈ R₂
          · exact n1 D₂ R₂ hp₂ (e1 hwR)
          · exact n2 (hS.lt_of_ext_free hcl0 hp₂ he hw'D₂ hw'D hwR) D₂ R₂ hp₂ (e2 hwR)
        · sep_run
          intro h
          obtain ⟨hacc, hrc, htk⟩ := ht1 h
          refine ⟨Dl.toFinset, R, hpair, (wsAcceptL_iff hN hG hDn hRD).mp hacc, ?_, ?_, ?_⟩
          · rw [htk]; exact hnd.filter _
          · rw [htk]; ext x; simp
          · rw [htk, length_filter_notMem hnd, hrc]
      · obtain ⟨u, hu, hyN, hyD, hys⟩ := hs1 hcond_2
        have huD := (Finset.mem_sdiff.mp hu).1
        have hun := (hDL u (List.mem_toFinset.mp huD)).1
        have hy : y - 1 < G.n := hNn u hun _ hyN
        have hadj : G.adj.Adj u (y - 1) := ((hN u hun).2 _).mp hyN
        have hyL : y - 1 ∈ G.lowDeg s \ Dl.toFinset :=
          Finset.mem_sdiff.mpr ⟨(hN.mem_lowDeg hG).mpr ⟨hy, hys⟩, hyD⟩
        have hpre2 : WsTwoPre w M ⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩ (y - 1)
            (P.set (P.length - 1) (insert (y - 1) (P.getD (P.length - 1) ∅))) :=
          ⟨hG, hN, hnd, hbuf, hbl, hob, hks, hw, hy, fun h => hyD (List.mem_toFinset.mpr h), hDs,
            hRD, hRk, hS.addRes huD hyL hadj, fun _ => hS.forced hu hyL hadj, hμ'⟩
        have htc : ∀ l, (wsTwoCost (⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩, y - 1,
            P.set (P.length - 1) (insert (y - 1) (P.getD (P.length - 1) ∅))) l : ℤ) =
            ((wsRecCost s k (Dl.length + 1) (R.card + 1) P.length +
              wsRecCost s k (Dl.length + 1) R.card P.length + 80 : ℕ) : ℤ) := by
          intro l; simp only [wsTwoCost, List.length_set]
        have hfc := wsRecCost_forced hDs hRk hPk
        sep_step
        sep_step
        sep_step from (⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩, y - 1,
          P.set (P.length - 1) (insert (y - 1) (P.getD (P.length - 1) ∅)))
        rw [htc]
        clear h_13
        rename' h => hb1, h_1 => hbl1, h_2 => hob1, h_3 => hf1, h_4 => hn1
        sep_run
        intro h0 D₂ R₂ hp₂ he
        obtain ⟨n1, n2⟩ := hn1 h0
        have hyD₂ := wsExt_forced hp₂ he hu (Finset.mem_sdiff.mp hyL).1 hadj
        obtain ⟨e1, e2⟩ := wsExt_insert he hyD₂
        by_cases hyR : y - 1 ∈ R₂
        · exact n1 D₂ R₂ hp₂ (e1 hyR)
        · exact n2 (by simp; wr_omega) D₂ R₂ hp₂ (e2 hyR)
    · sep_run
  · sep_run

end MinorDecomp
