module

public import MinorDecomp.Lean.UnbrLeanEnumAccept
public import MinorDecomp.Lean.UnbrLeanEnumScan
import MinorDecomp.Wram.FastArithHook

/-!
# The two children of a branch (for Korhonen, Lemma 15.17)

The recursion of Lemma 15.17 (`lem:compwelstrucleanwit`) runs at a call
`(D', R')` with the state `WSState` (`MinorDecomp/Lean/UnbrLeanEnumMath.lean`). A branch on a
vertex `w ∈ L \ D'` has two children: `(D' + w, R' + w)` and `(D' + w, R')`. This file states
what a recursive call does (`wsRecSpec`) and proves the program `wsTwo` that makes the two
calls of a branch, from the specification of the recursive calls of smaller measure.

* `WsArg` holds the values that a call names: the graph `G` with its adjacency lists `N`, the
  numbers `s`, `k`, the seed `v`, the set `X = bag(t)`, the list `Dl` of `D'`, the set `R'`,
  the parts `P` of `G[D' \ R']`, and the contents `buf`, `ob` of the array of `D'` and of the
  output array.
* `WsFound` says that the first `r` cells of the output array list `C = D \ R` for a pair
  `(D, R)` that satisfies conditions 1–6 and passes the test. `WsNone` says that no pair that
  extends `(D', R')` passes the test.
* `wsRecCost s k a b c = wsW s · wsTree s (s - a) (2k - b - c)` is the cost of a call with
  `|D'| = a`, `|R'| = b` and `|P| = c`, where `wsW s = 400 (s + 1)²` pays for the work at one
  call.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The values that a call of the recursion of Lemma 15.17 names. -/
structure WsArg where
  /-- The graph. -/
  G : Graph
  /-- Its adjacency lists. -/
  N : ℕ → List ℕ
  /-- The bound on `|A|` and on the degrees in `L`. -/
  s : ℕ
  /-- The bound on the order of the separation. -/
  k : ℕ
  /-- The seed. -/
  v : ℕ
  /-- The bag `bag(t)`. -/
  X : Finset ℕ
  /-- The list of the vertices of `D'`. -/
  Dl : List ℕ
  /-- The set `R'`. -/
  R : Finset ℕ
  /-- The parts of `G[D' \ R']`. -/
  P : List (Finset ℕ)
  /-- The array that holds `Dl` in its first cells. -/
  buf : List ℕ
  /-- The output array. -/
  ob : List ℕ

/-- The facts at a call: the adjacency lists are those of `G`, the state invariant `WSState`
holds, `Dl` has no repeats and fills the first cells of `buf`, both arrays have `s` cells,
`k ≤ s`, and `s + 2` is a word. -/
def WsInv (w : ℕ) (x : WsArg) : Prop :=
  x.G.IsValid ∧ x.G.IsAdjList x.N ∧ WSState x.G x.s x.k x.v x.Dl.toFinset x.R x.P ∧
    x.Dl.Nodup ∧ x.Dl <+: x.buf ∧ x.buf.length = x.s ∧ x.ob.length = x.s ∧ x.k ≤ x.s ∧
    x.s + 2 < 2 ^ w

/-- The first `r` cells of `ob` list `D \ R` for a pair `(D, R)` that satisfies conditions 1–6
and passes the test against `X`. -/
def WsFound (G : Graph) (s k v : ℕ) (X : Finset ℕ) (r : ℕ) (ob : List ℕ) : Prop :=
  ∃ D R, IsWSPair G s k v D R ∧ WSAccept G s k X D R ∧ (ob.take r).Nodup ∧
    (ob.take r).toFinset = D \ R ∧ (ob.take r).length = r

/-- No pair that extends `(D, R)` and satisfies conditions 1–6 passes the test against `X`. -/
def WsNone (G : Graph) (s k v : ℕ) (X D R : Finset ℕ) : Prop :=
  ∀ D₂ R₂, IsWSPair G s k v D₂ R₂ → WSExt D R D₂ R₂ → ¬ WSAccept G s k X D₂ R₂

/-- The work at one call. -/
def wsW (s : ℕ) : ℕ := 400 * (s + 1) * (s + 1)

/-- The cost of a call with `|D'| = a`, `|R'| = b` and `c` parts. -/
def wsRecCost (s k a b c : ℕ) : ℕ := wsW s * wsTree s (s - a) (2 * k - b - c)

/-- **A recursive call of Lemma 15.17.** For a state that satisfies `WsInv`, the call returns
`r ≠ 0` with `WsFound` for the output array, or `0` when no pair that extends `(D', R')`
passes the test (`WsNone`). It keeps the states and the marks, keeps `Dl` in the first cells
of `buf`, and may change the other cells of `buf` and of the output array. -/
def wsRecSpec (w : ℕ) : Spec WsArg where
  pre x args := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.Dl.length, x.R.card, x.P.length] ∧
      WsInv w x⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X) *
      Assn.list st (wsSt x.G.n x.Dl.toFinset x.R) * Assn.list dP x.buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP x.ob
  post x args r := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ)
      (buf' : List ℕ) (ob' : List ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.Dl.length, x.R.card, x.P.length] ∧
      x.Dl <+: buf' ∧ buf'.length = x.s ∧ ob'.length = x.s ∧
      (r ≠ 0 → WsFound x.G x.s x.k x.v x.X r ob') ∧
      (r = 0 → WsNone x.G x.s x.k x.v x.X x.Dl.toFinset x.R)⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X) *
      Assn.list st (wsSt x.G.n x.Dl.toFinset x.R) * Assn.list dP buf' *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob'

/-- The measure of the recursion: the number of vertices that `D'` may still get. -/
def wsMeasure (x : WsArg) (_ : List ℕ) : ℕ := x.s - x.Dl.length

/-- The cost of a call. -/
def wsRecCostOf (x : WsArg) (_ : List ℕ) : ℕ :=
  wsRecCost x.s x.k x.Dl.length x.R.card x.P.length

/-! ## The state array after a change of one vertex -/

lemma wsSt_set_two {n : ℕ} {Dl : List ℕ} {R : Finset ℕ} {y : ℕ} :
    (wsSt n Dl.toFinset R).set y 2 = wsSt n (Dl ++ [y]).toFinset (insert y R) := by
  apply List.ext_getElem (by simp [length_wsSt])
  intro i h1 h2
  simp only [List.getElem_set, wsSt, List.getElem_map, List.getElem_range, Finset.mem_insert,
    List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
  split_ifs <;> simp_all

lemma wsSt_set_one {n : ℕ} {Dl : List ℕ} {R : Finset ℕ} {y : ℕ} (hyR : y ∉ R) :
    (wsSt n Dl.toFinset R).set y 1 = wsSt n (Dl ++ [y]).toFinset R := by
  apply List.ext_getElem (by simp [length_wsSt])
  intro i h1 h2
  simp only [List.getElem_set, wsSt, List.getElem_map, List.getElem_range,
    List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
  split_ifs <;> simp_all

lemma wsSt_set_zero_res {n : ℕ} {Dl : List ℕ} {R : Finset ℕ} {y : ℕ} (hyD : y ∉ Dl)
    (hyR : y ∉ R) : (wsSt n (Dl ++ [y]).toFinset (insert y R)).set y 0 = wsSt n Dl.toFinset R := by
  apply List.ext_getElem (by simp [length_wsSt])
  intro i h1 h2
  simp only [List.getElem_set, wsSt, List.getElem_map, List.getElem_range, Finset.mem_insert,
    List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
  split_ifs <;> simp_all

lemma wsSt_set_zero_free {n : ℕ} {Dl : List ℕ} {R : Finset ℕ} {y : ℕ} (hyD : y ∉ Dl)
    (hyR : y ∉ R) : (wsSt n (Dl ++ [y]).toFinset R).set y 0 = wsSt n Dl.toFinset R := by
  apply List.ext_getElem (by simp [length_wsSt])
  intro i h1 h2
  simp only [List.getElem_set, wsSt, List.getElem_map, List.getElem_range,
    List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
  split_ifs <;> simp_all

lemma prefix_set_length {Dl buf : List ℕ} (h : Dl <+: buf) (hl : Dl.length < buf.length) (y : ℕ) :
    Dl ++ [y] <+: buf.set Dl.length y := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨z, t', rfl⟩ : ∃ z t', t = z :: t' := by
    cases t with
    | nil => simp at hl
    | cons z t' => exact ⟨z, t', rfl⟩
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
  exact ⟨t', by simp⟩

lemma toFinset_append_singleton (Dl : List ℕ) (y : ℕ) :
    (Dl ++ [y]).toFinset = insert y Dl.toFinset := by
  ext x; simp

/-! ## The two children -/

/-- Put `w` into `D` (at cell `a` of the array of `D`): first into `R` too, for the call
`(a + 1, b + 1, c)`, and then, if that finds nothing and `c₂ ≤ k`, not into `R`, for the call
`(a + 1, b, c₂)`. -/
wram_def wsTwo (rec : ℕ) (o, nb, s, k, xm, st, dP, nm, ob, a, b, c, y, c2) {
  mem[dP + a] := y
  mem[st + y] := 2
  r := rec(o, nb, s, k, xm, st, dP, nm, ob, a + 1, b + 1, c)
  mem[st + y] := 0
  if r == 0 {
    if k < c2 {
      skip
    } else {
      mem[st + y] := 1
      r := rec(o, nb, s, k, xm, st, dP, nm, ob, a + 1, b, c2)
      mem[st + y] := 0
    }
  }
  return r
}

/-- The facts that `wsTwo` needs for a branch on `y` from the state `x`, with the parts `x.P`
for the child `(D + y, R + y)` and `P₂` for the child `(D + y, R)`. The measure of the children
is below `M`. -/
def WsTwoPre (w M : ℕ) (x : WsArg) (y : ℕ) (P₂ : List (Finset ℕ)) : Prop :=
  x.G.IsValid ∧ x.G.IsAdjList x.N ∧ x.Dl.Nodup ∧ x.Dl <+: x.buf ∧ x.buf.length = x.s ∧
    x.ob.length = x.s ∧ x.k ≤ x.s ∧ x.s + 2 < 2 ^ w ∧ y < x.G.n ∧ y ∉ x.Dl ∧
    x.Dl.length < x.s ∧ x.R ⊆ x.Dl.toFinset ∧ x.R.card < x.k ∧
    WSState x.G x.s x.k x.v (insert y x.Dl.toFinset) (insert y x.R) x.P ∧
    (P₂.length ≤ x.k → WSState x.G x.s x.k x.v (insert y x.Dl.toFinset) x.R P₂) ∧
    x.s - (x.Dl.length + 1) < M

/-- `wsTwo` on the branch of `y` from `x`: it returns `r ≠ 0` with `WsFound`, or `0` when no
pair that extends `(D + y, R + y)` passes the test and, if `|P₂| ≤ k`, none that extends
`(D + y, R)` does. -/
def wsTwoSpec (w M : ℕ) : Spec (WsArg × ℕ × List (Finset ℕ)) where
  pre := fun (x, y, P₂) args => ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.Dl.length, x.R.card, x.P.length, y,
        P₂.length] ∧ WsTwoPre w M x y P₂⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X) *
      Assn.list st (wsSt x.G.n x.Dl.toFinset x.R) * Assn.list dP x.buf *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP x.ob
  post := fun (x, y, P₂) args r =>
    ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ) (buf' : List ℕ)
      (ob' : List ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.Dl.length, x.R.card, x.P.length, y,
        P₂.length] ∧
      x.Dl <+: buf' ∧ buf'.length = x.s ∧ ob'.length = x.s ∧
      (r ≠ 0 → WsFound x.G x.s x.k x.v x.X r ob') ∧
      (r = 0 → WsNone x.G x.s x.k x.v x.X (insert y x.Dl.toFinset) (insert y x.R) ∧
        (P₂.length ≤ x.k → WsNone x.G x.s x.k x.v x.X (insert y x.Dl.toFinset) x.R))⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X) *
      Assn.list st (wsSt x.G.n x.Dl.toFinset x.R) * Assn.list dP buf' *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list obP ob'

/-- The cost of `wsTwo`: the two calls and `80` steps. -/
def wsTwoCost (x : WsArg × ℕ × List (Finset ℕ)) (_ : List ℕ) : ℕ :=
  wsRecCost x.1.s x.1.k (x.1.Dl.length + 1) (x.1.R.card + 1) x.1.P.length +
    wsRecCost x.1.s x.1.k (x.1.Dl.length + 1) x.1.R.card x.2.2.length + 80

theorem wsTwo_meets {w : ℕ} {p : Program} {f rec M : ℕ} (hp : p.procs[f]? = some (wsTwo rec))
    (hrec : Meets w p rec (((wsRecSpec w).withCost wsRecCostOf).below wsMeasure M)) :
    Meets w p f ((wsTwoSpec w M).withCost wsTwoCost) := by
  sep_enter ⟨⟨G, N, s, k, v, X, Dl, R, P, buf, ob⟩, y, P₂⟩ with hpre
  obtain ⟨hG, hN, hnd, hbuf, hbl, hob, hks, hw, hy, hyD, hDs, hRD, hRk, hS1, hS2, hμ⟩ := hpre
  dsimp only at *
  have hyR : y ∉ R := fun h => hyD (List.mem_toFinset.mp (hRD h))
  have hnd' : (Dl ++ [y]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton y,
    fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact fun h => hyD (h ▸ ha)⟩
  have hbuf' := prefix_set_length hbuf (by wr_omega) y
  have hcR : (insert y R).card = R.card + 1 := Finset.card_insert_of_notMem hyR
  have hlD : (Dl ++ [y]).length = Dl.length + 1 := by simp
  have hinv1 : WsInv w ⟨G, N, s, k, v, X, Dl ++ [y], insert y R, P, buf.set Dl.length y, ob⟩ := by
    refine ⟨hG, hN, ?_, hnd', hbuf', by simp [hbl], hob, hks, hw⟩
    dsimp only
    rw [toFinset_append_singleton]; exact hS1
  have hm1 : wsMeasure ⟨G, N, s, k, v, X, Dl ++ [y], insert y R, P, buf.set Dl.length y, ob⟩
      [o, nb, s, k, xm, st, dP, nm, obP, Dl.length + 1, R.card + 1, P.length] < M := by
    simp only [wsMeasure, hlD]; wr_omega
  have hc1 : wsRecCostOf ⟨G, N, s, k, v, X, Dl ++ [y], insert y R, P, buf.set Dl.length y, ob⟩
      [o, nb, s, k, xm, st, dP, nm, obP, Dl.length + 1, R.card + 1, P.length] =
      wsRecCost s k (Dl.length + 1) (R.card + 1) P.length := by
    simp only [wsRecCostOf, hlD, hcR]
  simp only [wsTwoCost]
  sep_step
  sep_step
  rw [wsSt_set_two]
  sep_step from ⟨G, N, s, k, v, X, Dl ++ [y], insert y R, P, buf.set Dl.length y, ob⟩
  clear h_9 h_10
  rename' h => hb1, h_1 => hbl1, h_2 => hob1, h_3 => hf1, h_4 => hn1
  rw [hc1]
  have hb1' : Dl <+: buf' := (List.prefix_append Dl [y]).trans hb1
  rw [toFinset_append_singleton] at hn1
  sep_step
  rw [wsSt_set_zero_res hyD hyR]
  sep_step
  · sep_step
    · sep_run
      exact fun h => ⟨hn1 h, fun h' => absurd h' (by wr_omega)⟩
    · have hS2' := hS2 (by wr_omega)
      have hinv2 : WsInv w ⟨G, N, s, k, v, X, Dl ++ [y], R, P₂, buf', ob'⟩ := by
        refine ⟨hG, hN, ?_, hnd', hb1, hbl1, hob1, hks, hw⟩
        dsimp only
        rw [toFinset_append_singleton]; exact hS2'
      have hm2 : wsMeasure ⟨G, N, s, k, v, X, Dl ++ [y], R, P₂, buf', ob'⟩
          [o, nb, s, k, xm, st, dP, nm, obP, Dl.length + 1, R.card, P₂.length] < M := by
        simp only [wsMeasure, hlD]; wr_omega
      have hc2 : wsRecCostOf ⟨G, N, s, k, v, X, Dl ++ [y], R, P₂, buf', ob'⟩
          [o, nb, s, k, xm, st, dP, nm, obP, Dl.length + 1, R.card, P₂.length] =
          wsRecCost s k (Dl.length + 1) R.card P₂.length := by
        simp only [wsRecCostOf, hlD]
      sep_step
      sep_step
      rw [wsSt_set_one hyR]
      sep_step
      sep_step from ⟨G, N, s, k, v, X, Dl ++ [y], R, P₂, buf', ob'⟩
      rw [hc2]
      clear h_9
      rename' h => hb2, h_1 => hbl2, h_2 => hob2, h_3 => hf2, h_4 => hn2
      rw [toFinset_append_singleton] at hn2
      have hb2' : Dl <+: buf'_1 := (List.prefix_append Dl [y]).trans hb2
      sep_step
      rw [wsSt_set_zero_free hyD hyR]
      sep_run
  · sep_run

end MinorDecomp
