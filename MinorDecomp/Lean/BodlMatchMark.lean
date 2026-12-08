module

public import MinorDecomp.Lean.BodlMatchStar
public import MinorDecomp.Lean.BodlMatchCount
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.8: the marking pass as a program

The marking pass of the second case of Lemma 5.8 is `mkRun` (in `BodlMatchCount.lean`). Here it
is a program on the incidence arrays of `G★` and `G★★`.

* `mkSetP` writes the value `x` into `A[v]` for each neighbour `v` of `u` (this is `mkSet`).
* `mkIncs` runs over the incidences `(v, j)` of `u` and marks free vertices (this is `mkInc`).
* `mkRowP` does one row: set `A` to `1` on the neighbours of `u` in `G★★`, run the incidences
  of `u` in `G★`, and set `A` back to `0` (this is `mkRow`).
* `mkPass` runs the rows `0, …, K - 1` (this is `mkRun`).

The time is `O(K + |E(G★)| + |E(G★★)|)` (`mkPassCost`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The neighbours of `u` in a list of incidences. -/
def mkIncF (Inc : ℕ → List (ℕ × ℕ)) (u : ℕ) : List ℕ := (Inc u).map Prod.fst

/-- The edge numbers of `u` in a list of incidences. -/
def mkIncE (Inc : ℕ → List (ℕ × ℕ)) (u : ℕ) : List ℕ := (Inc u).map Prod.snd

lemma start_mkIncE (Inc : ℕ → List (ℕ × ℕ)) (u : ℕ) :
    start (mkIncE Inc) u = start (mkIncF Inc) u := by
  simp [start, mkIncE, mkIncF]

lemma length_mkInc (T k : ℕ) (W : List ℕ) (st : List ℕ × List ℕ) (vj : ℕ × ℕ) :
    (mkInc T k W st vj).1.length = st.1.length ∧ (mkInc T k W st vj).2.length = st.2.length := by
  unfold mkInc; split_ifs <;> simp

lemma length_foldl_mkInc (T k : ℕ) (W : List ℕ) (l : List (ℕ × ℕ)) (st : List ℕ × List ℕ) :
    (l.foldl (mkInc T k W) st).1.length = st.1.length ∧
      (l.foldl (mkInc T k W) st).2.length = st.2.length := by
  induction l generalizing st with
  | nil => simp
  | cons vj l ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (mkInc T k W st vj)
    obtain ⟨h3, h4⟩ := length_mkInc T k W st vj
    exact ⟨h1.trans h3, h2.trans h4⟩

lemma foldl_take_succ {α β : Type} (f : α → β → α) (a : α) (l : List β) {r : ℕ}
    (hr : r < l.length) : (l.take (r + 1)).foldl f a = f ((l.take r).foldl f a) l[r] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.foldl_append]
  rfl

lemma mkInc_skip {T k : ℕ} {W : List ℕ} {st : List ℕ × List ℕ} {v j : ℕ}
    (h : ¬ (j < T ∧ st.1.getD v 0 ≠ 0 ∧ st.1.getD v 0 ≤ k ∧ st.2.getD (W.getD j 0) 0 = 0)) :
    mkInc T k W st (v, j) = st := by
  unfold mkInc; exact ite_eq_right h

lemma mkInc_mark {T k : ℕ} {W : List ℕ} {st : List ℕ × List ℕ} {v j : ℕ}
    (h : j < T ∧ st.1.getD v 0 ≠ 0 ∧ st.1.getD v 0 ≤ k ∧ st.2.getD (W.getD j 0) 0 = 0) :
    mkInc T k W st (v, j) = (st.1.set v (st.1.getD v 0 + 1), st.2.set (W.getD j 0) 1) := by
  unfold mkInc; exact ite_eq_left h

lemma length_mkRow (Ns : ℕ → List ℕ) (Inc : ℕ → List (ℕ × ℕ)) (T k : ℕ) (W : List ℕ)
    (st : List ℕ × List ℕ) (u : ℕ) :
    (mkRow Ns Inc T k W st u).1.length = st.1.length ∧
      (mkRow Ns Inc T k W st u).2.length = st.2.length := by
  obtain ⟨h1, h2⟩ := length_foldl_mkInc T k W (Inc u) (mkSet 1 st.1 (Ns u), st.2)
  refine ⟨?_, h2⟩
  simp only [mkRow, mkRowMid, length_mkSet]
  rw [h1, length_mkSet]

lemma mkRun_succ (Ns : ℕ → List ℕ) (Inc : ℕ → List (ℕ × ℕ)) (T k : ℕ) (W : List ℕ) (K n u : ℕ) :
    mkRun Ns Inc T k W K n (u + 1) = mkRow Ns Inc T k W (mkRun Ns Inc T k W K n u) u := by
  rw [mkRun, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

lemma length_mkRun (Ns : ℕ → List ℕ) (Inc : ℕ → List (ℕ × ℕ)) (T k : ℕ) (W : List ℕ)
    (K n u : ℕ) :
    (mkRun Ns Inc T k W K n u).1.length = K ∧ (mkRun Ns Inc T k W K n u).2.length = n := by
  induction u with
  | zero => simp [mkRun]
  | succ u ih =>
    rw [mkRun_succ]
    obtain ⟨h1, h2⟩ := length_mkRow Ns Inc T k W (mkRun Ns Inc T k W K n u) u
    exact ⟨h1.trans ih.1, h2.trans ih.2⟩

/-- The marking pass does not depend on the free vertices of the edges that are not triples. -/
lemma mkRun_congr {Ns : ℕ → List ℕ} {Inc : ℕ → List (ℕ × ℕ)} {T k : ℕ} {W W' : List ℕ}
    (h : ∀ j < T, W.getD j 0 = W'.getD j 0) (K n u : ℕ) :
    mkRun Ns Inc T k W K n u = mkRun Ns Inc T k W' K n u := by
  have hI : mkInc T k W = mkInc T k W' := by
    funext st vj
    unfold mkInc
    by_cases hj : vj.2 < T
    · rw [h _ hj]
    · simp [hj]
  have hR : mkRow Ns Inc T k W = mkRow Ns Inc T k W' := by
    funext st u
    simp only [mkRow, mkRowMid, hI]
  simp only [mkRun, hR]

/-! ## Setting `A` on the neighbours of `u` -/

/-- The argument of `mkSetP`. -/
structure MkSetArg where
  Ns : ℕ → List ℕ
  K : ℕ
  A : List ℕ
  u : ℕ
  x : ℕ

/-- Write `x` into `A[v]` for each neighbour `v` of `u`. -/
wram_def mkSetP (o, nb, a, u, x) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for i in lo .. hi {
    v := mem[nb + i]
    mem[a + v] := x
    v := 0
  }
  return 0
}

/-- The spec of `mkSetP`. -/
def mkSetSpec (w : ℕ) : Spec MkSetArg where
  pre := fun x args => ⨆ (o : ℕ) (nb : ℕ) (a : ℕ),
    ⌜args = [o, nb, a, x.u, x.x] ∧ x.u < x.K ∧ (∀ v ∈ x.Ns x.u, v < x.A.length) ∧
      x.x < 2 ^ w⌝ *
    Assn.adj o nb x.K x.Ns * Assn.list a x.A
  post := fun x args r => ⨆ (o : ℕ) (nb : ℕ) (a : ℕ),
    ⌜args = [o, nb, a, x.u, x.x] ∧ r = 0⌝ *
    Assn.adj o nb x.K x.Ns * Assn.list a (mkSet x.x x.A (x.Ns x.u))

set_option maxHeartbeats 4000000 in
theorem mkSetP_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mkSetP) :
    Meets w p f ((mkSetSpec w).withCost fun x _ => 25 * (x.Ns x.u).length + 30) := by
  sep_enter x with hu hNs hx
  sep_apply (adj_eq o nb x.K x.Ns).symm
  have hlo := length_offsets x.K x.Ns
  have hO0 : (offsets x.K x.Ns)[x.u]'(by wr_omega) = start x.Ns x.u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD x.Ns (by wr_omega)]
  have hO1 : (offsets x.K x.Ns)[x.u + 1]'(by wr_omega) = start x.Ns x.u + (x.Ns x.u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD x.Ns (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hlt := length_targets x.K x.Ns
  have hsu := start_succ x.Ns x.u
  have hsn := start_mono x.Ns (show x.u + 1 ≤ x.K by wr_omega)
  wr_set s := start x.Ns x.u
  wr_set l := x.Ns x.u
  sep_for fun i => ⟨[o, nb, a, x.u, x.x, s, s + l.length, i, 0], s ≤ i,
    15 * (s + l.length - i) + 5,
    [Assn.list o (offsets x.K x.Ns), Assn.list nb (targets x.K x.Ns),
      Assn.list a (mkSet x.x x.A (l.take (i - s)))]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, i = s + r := ⟨i - s, by wr_omega⟩
    have hr : r < l.length := by wr_omega
    rw [Nat.add_sub_cancel_left, show s + r + 1 - s = r + 1 by wr_omega, mkSet_take_succ _ _ _ hr]
    have hT : (targets x.K x.Ns)[s + r]'(by wr_omega) = l.getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hr]
    have hvmem : l.getD r 0 ∈ l := by
      rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hvA := hNs _ hvmem
    have hAl := length_mkSet x.x x.A (l.take r)
    sep_step
    rw [hT] at hv
    subst v
    sep_step
    sep_run
  · rw [show s + l.length - s = l.length by wr_omega, List.take_length]
    sep_run
    rw [← adj_eq]
    sep_entail
  all_goals first | wr_omega | (simp [mkSet])

/-! ## The incidences of one row -/

/-- The argument of `mkIncs`: the incidences `Inc`, the number `K` of vertices, the number `T`
of triple edges, `k`, the free vertex `W[j]` of each triple edge `j`, the state `st = (A, marks)`
and the row `u`. -/
structure MkIncArg where
  Inc : ℕ → List (ℕ × ℕ)
  K : ℕ
  T : ℕ
  k : ℕ
  W : List ℕ
  A : List ℕ
  M : List ℕ
  u : ℕ

/-- Run the incidences `(v, j)` of `u`: when `j < T`, `1 ≤ A[v] ≤ k` and `W[j]` has no mark,
mark `W[j]` and add one to `A[v]`. -/
wram_def mkIncs (o, nb, eb, a, mk, wf, t, k, u) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for i in lo .. hi {
    v := mem[nb + i]
    j := mem[eb + i]
    if j < t {
      c := mem[a + v]
      if c == 0 {
        skip
      } else {
        if c < k + 1 {
          y := mem[wf + j]
          if mem[mk + y] == 0 {
            mem[a + v] := c + 1
            mem[mk + y] := 1
          }
        }
      }
    }
    v := 0
    j := 0
    c := 0
    y := 0
  }
  return 0
}

/-- The spec of `mkIncs`. -/
def mkIncSpec (w : ℕ) : Spec MkIncArg where
  pre := fun x args => ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (a : ℕ) (mk : ℕ) (wf : ℕ),
    ⌜args = [o, nb, eb, a, mk, wf, x.T, x.k, x.u] ∧ x.u < x.K ∧
      (∀ vj ∈ x.Inc x.u, vj.1 < x.A.length) ∧
      (∀ j < x.T, j < x.W.length ∧ x.W.getD j 0 < x.M.length) ∧ x.k + 1 < 2 ^ w⌝ *
    Assn.adj o nb x.K (mkIncF x.Inc) * Assn.list eb (targets x.K (mkIncE x.Inc)) *
      Assn.list a x.A * Assn.list mk x.M * Assn.list wf x.W
  post := fun x args r => ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (a : ℕ) (mk : ℕ) (wf : ℕ),
    ⌜args = [o, nb, eb, a, mk, wf, x.T, x.k, x.u] ∧ r = 0⌝ *
    Assn.adj o nb x.K (mkIncF x.Inc) * Assn.list eb (targets x.K (mkIncE x.Inc)) *
      Assn.list a ((x.Inc x.u).foldl (mkInc x.T x.k x.W) (x.A, x.M)).1 *
      Assn.list mk ((x.Inc x.u).foldl (mkInc x.T x.k x.W) (x.A, x.M)).2 * Assn.list wf x.W

set_option maxHeartbeats 8000000 in
theorem mkIncs_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mkIncs) :
    Meets w p f ((mkIncSpec w).withCost fun x _ => 100 * (x.Inc x.u).length + 40) := by
  sep_enter x with hu hInc hW hk
  sep_apply (adj_eq o nb x.K (mkIncF x.Inc)).symm
  have hlo := length_offsets x.K (mkIncF x.Inc)
  have hlen : (mkIncF x.Inc x.u).length = (x.Inc x.u).length := by simp [mkIncF]
  have hO0 : (offsets x.K (mkIncF x.Inc))[x.u]'(by wr_omega) = start (mkIncF x.Inc) x.u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets x.K (mkIncF x.Inc))[x.u + 1]'(by wr_omega) =
      start (mkIncF x.Inc) x.u + (x.Inc x.u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ, hlen]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hlt := length_targets x.K (mkIncF x.Inc)
  have hlt' := length_targets x.K (mkIncE x.Inc)
  rw [start_mkIncE] at hlt'
  have hsu := start_succ (mkIncF x.Inc) x.u
  rw [hlen] at hsu
  have hsn := start_mono (mkIncF x.Inc) (show x.u + 1 ≤ x.K by wr_omega)
  have hsE := start_mkIncE x.Inc x.u
  wr_set s := start (mkIncF x.Inc) x.u
  wr_set L := x.Inc x.u with hL
  sep_for fun i => ⟨[o, nb, eb, a, mk, wf, x.T, x.k, x.u, s, s + L.length, i, 0, 0, 0, 0],
    s ≤ i, 80 * (s + L.length - i) + 5,
    [Assn.list o (offsets x.K (mkIncF x.Inc)), Assn.list nb (targets x.K (mkIncF x.Inc)),
      Assn.list eb (targets x.K (mkIncE x.Inc)),
      Assn.list a ((L.take (i - s)).foldl (mkInc x.T x.k x.W) (x.A, x.M)).1,
      Assn.list mk ((L.take (i - s)).foldl (mkInc x.T x.k x.W) (x.A, x.M)).2, Assn.list wf x.W]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, i = s + r := ⟨i - s, by wr_omega⟩
    have hr : r < L.length := by wr_omega
    rw [Nat.add_sub_cancel_left, show s + r + 1 - s = r + 1 by wr_omega,
      foldl_take_succ _ _ _ hr]
    have hT1 : (targets x.K (mkIncF x.Inc))[s + r]'(by wr_omega) = L[r].1 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu (by wr_omega)]
      simp [mkIncF, ← hL, hr]
    have hT2 : (targets x.K (mkIncE x.Inc))[s + r]'(by wr_omega) = L[r].2 := by
      rw [← List.getD_eq_getElem _ 0, ← hsE, targets_getD hu (by simp [mkIncE]; wr_omega)]
      simp [mkIncE, ← hL, hr]
    have hm : L[r] ∈ L := List.getElem_mem hr
    obtain ⟨hl1, hl2⟩ := length_foldl_mkInc x.T x.k x.W (L.take r) (x.A, x.M)
    generalize (L.take r).foldl (mkInc x.T x.k x.W) (x.A, x.M) = St at hl1 hl2 ⊢
    generalize L[r] = q at hT1 hT2 hm ⊢
    obtain ⟨v0, j0⟩ := q
    have hv0 : v0 < St.1.length := hl1 ▸ hInc _ hm
    simp only at hT1 hT2
    sep_step
    rw [hT1] at hv
    subst v
    sep_step
    rw [hT2] at hj
    subst j
    sep_step
    · obtain ⟨hjW, hWn⟩ := hW _ hcond
      rw [← hl2] at hWn
      sep_step
      sep_step
      subst c
      sep_step
      · rw [mkInc_skip (fun h => h.2.1 (by rw [List.getD_eq_getElem _ _ hv0]; exact hcond_1))]
        sep_run
      · sep_step
        · rw [List.getD_eq_getElem _ _ hjW] at hWn
          sep_step
          sep_step
          subst y
          sep_step
          · rw [mkInc_mark ⟨hcond, by rw [List.getD_eq_getElem _ _ hv0]; exact hcond_1,
              by rw [List.getD_eq_getElem _ _ hv0]; wr_omega,
              by rw [List.getD_eq_getElem _ _ hjW, List.getD_eq_getElem _ _ hWn]; exact hcond_3⟩,
              List.getD_eq_getElem _ _ hv0, List.getD_eq_getElem _ _ hjW]
            sep_step
            sep_step
            sep_run
          · rw [mkInc_skip (fun h => hcond_3 (by
              rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0 hjW]; exact h.2.2.2))]
            sep_run
        · rw [mkInc_skip (fun h => absurd h.2.2.1 (by rw [List.getD_eq_getElem _ _ hv0]; wr_omega))]
          sep_run
    · rw [mkInc_skip (fun h => absurd h.1 (by wr_omega))]
      sep_run
  · rw [show s + L.length - s = L.length by wr_omega, List.take_length]
    sep_run
    rw [← adj_eq]
    sep_entail
  all_goals first | wr_omega | (simp)

/-! ## One row and the whole pass -/

/-- The argument of `mkRowP`. -/
structure MkRowArg where
  Ns : ℕ → List ℕ
  Inc : ℕ → List (ℕ × ℕ)
  K : ℕ
  T : ℕ
  k : ℕ
  W : List ℕ
  A : List ℕ
  M : List ℕ
  u : ℕ

/-- One row: set `A` to `1` on the neighbours of `u` in `G★★`, run the incidences of `u` in
`G★`, and set `A` back to `0`. -/
wram_def mkRowP (setp incs : ℕ) (o, nb, o2, nb2, eb2, a, mk, wf, t, k, u) {
  z := setp(o, nb, a, u, 1)
  z := incs(o2, nb2, eb2, a, mk, wf, t, k, u)
  z := setp(o, nb, a, u, 0)
  return 0
}

/-- The spec of `mkRowP`. -/
def bmMkRowSpec (w : ℕ) : Spec MkRowArg where
  pre := fun x args => ⨆ (o : ℕ) (nb : ℕ) (o2 : ℕ) (nb2 : ℕ) (eb2 : ℕ) (a : ℕ) (mk : ℕ) (wf : ℕ),
    ⌜args = [o, nb, o2, nb2, eb2, a, mk, wf, x.T, x.k, x.u] ∧ x.u < x.K ∧
      (∀ v ∈ x.Ns x.u, v < x.A.length) ∧ (∀ vj ∈ x.Inc x.u, vj.1 < x.A.length) ∧
      (∀ j < x.T, j < x.W.length ∧ x.W.getD j 0 < x.M.length) ∧ x.k + 1 < 2 ^ w⌝ *
    Assn.adj o nb x.K x.Ns * Assn.adj o2 nb2 x.K (mkIncF x.Inc) *
      Assn.list eb2 (targets x.K (mkIncE x.Inc)) * Assn.list a x.A * Assn.list mk x.M *
      Assn.list wf x.W
  post := fun x args r => ⨆ (o : ℕ) (nb : ℕ) (o2 : ℕ) (nb2 : ℕ) (eb2 : ℕ) (a : ℕ) (mk : ℕ) (wf : ℕ),
    ⌜args = [o, nb, o2, nb2, eb2, a, mk, wf, x.T, x.k, x.u] ∧ r = 0⌝ *
    Assn.adj o nb x.K x.Ns * Assn.adj o2 nb2 x.K (mkIncF x.Inc) *
      Assn.list eb2 (targets x.K (mkIncE x.Inc)) *
      Assn.list a (mkRow x.Ns x.Inc x.T x.k x.W (x.A, x.M) x.u).1 *
      Assn.list mk (mkRow x.Ns x.Inc x.T x.k x.W (x.A, x.M) x.u).2 * Assn.list wf x.W

/-- The cost of one row. -/
def mkRowCost (ns ni : ℕ) : ℕ := 50 * ns + 100 * ni + 150

set_option maxHeartbeats 4000000 in
theorem mkRowP_meets {w : ℕ} {p : Program} {f setp incs : ℕ}
    (hp : p.procs[f]? = some (mkRowP setp incs))
    (hset : Meets w p setp ((mkSetSpec w).withCost fun x _ => 25 * (x.Ns x.u).length + 30))
    (hincs : Meets w p incs ((mkIncSpec w).withCost fun x _ => 100 * (x.Inc x.u).length + 40)) :
    Meets w p f ((bmMkRowSpec w).withCost fun x _ =>
      mkRowCost (x.Ns x.u).length (x.Inc x.u).length) := by
  sep_enter x with hu hNs hInc hW hk
  have hl1 := length_mkSet 1 x.A (x.Ns x.u)
  obtain ⟨hf1, hf2⟩ := length_foldl_mkInc x.T x.k x.W (x.Inc x.u) (mkSet 1 x.A (x.Ns x.u), x.M)
  sep_step from (⟨x.Ns, x.K, x.A, x.u, 1⟩ : MkSetArg)
  all_goals try wr_omega
  sep_step from (⟨x.Inc, x.K, x.T, x.k, x.W, mkSet 1 x.A (x.Ns x.u), x.M, x.u⟩ : MkIncArg)
  all_goals try (exact fun vj hvj => hl1 ▸ hInc vj hvj)
  sep_step from (⟨x.Ns, x.K,
    ((x.Inc x.u).foldl (mkInc x.T x.k x.W) (mkSet 1 x.A (x.Ns x.u), x.M)).1, x.u, 0⟩ : MkSetArg)
  all_goals try (exact fun v hv => by rw [hf1]; simp only; rw [hl1]; exact hNs v hv)
  all_goals try wr_omega
  all_goals try (simp only [mkRow, mkRowMid])
  all_goals try sep_run
  all_goals first | (simp only [mkRowCost]; wr_omega) | skip

/-- The argument of `mkPass`. -/
structure MkPassArg where
  Ns : ℕ → List ℕ
  Inc : ℕ → List (ℕ × ℕ)
  K : ℕ
  T : ℕ
  k : ℕ
  W : List ℕ
  n : ℕ

/-- The marking pass: the rows `0, …, K - 1`. -/
wram_def mkPass (row : ℕ) (o, nb, o2, nb2, eb2, a, mk, wf, t, k, n) {
  for u in 0 .. n {
    z := row(o, nb, o2, nb2, eb2, a, mk, wf, t, k, u)
    z := 0
  }
  return 0
}

/-- The spec of `mkPass`. -/
def mkPassSpec (w : ℕ) : Spec MkPassArg where
  pre := fun x args => ⨆ (o : ℕ) (nb : ℕ) (o2 : ℕ) (nb2 : ℕ) (eb2 : ℕ) (a : ℕ) (mk : ℕ) (wf : ℕ),
    ⌜args = [o, nb, o2, nb2, eb2, a, mk, wf, x.T, x.k, x.K] ∧
      (∀ u < x.K, ∀ v ∈ x.Ns u, v < x.K) ∧ (∀ u < x.K, ∀ vj ∈ x.Inc u, vj.1 < x.K) ∧
      (∀ j < x.T, j < x.W.length ∧ x.W.getD j 0 < x.n) ∧ x.k + 1 < 2 ^ w⌝ *
    Assn.adj o nb x.K x.Ns * Assn.adj o2 nb2 x.K (mkIncF x.Inc) *
      Assn.list eb2 (targets x.K (mkIncE x.Inc)) * Assn.list a (List.replicate x.K 0) *
      Assn.list mk (List.replicate x.n 0) * Assn.list wf x.W
  post := fun x args r => ⨆ (o : ℕ) (nb : ℕ) (o2 : ℕ) (nb2 : ℕ) (eb2 : ℕ) (a : ℕ) (mk : ℕ) (wf : ℕ),
    ⌜args = [o, nb, o2, nb2, eb2, a, mk, wf, x.T, x.k, x.K] ∧ r = 0⌝ *
    Assn.adj o nb x.K x.Ns * Assn.adj o2 nb2 x.K (mkIncF x.Inc) *
      Assn.list eb2 (targets x.K (mkIncE x.Inc)) *
      Assn.list a (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n x.K).1 *
      Assn.list mk (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n x.K).2 * Assn.list wf x.W

/-- The cost of the marking pass. -/
def mkPassCost (Ns : ℕ → List ℕ) (Inc : ℕ → List (ℕ × ℕ)) (K : ℕ) : ℕ :=
  50 * start Ns K + 100 * start (mkIncF Inc) K + 190 * K + 20

set_option maxHeartbeats 4000000 in
theorem mkPass_meets {w : ℕ} {p : Program} {f row : ℕ} (hp : p.procs[f]? = some (mkPass row))
    (hrow : Meets w p row ((bmMkRowSpec w).withCost fun x _ =>
      mkRowCost (x.Ns x.u).length (x.Inc x.u).length)) :
    Meets w p f ((mkPassSpec w).withCost fun x _ => mkPassCost x.Ns x.Inc x.K) := by
  sep_enter x with hNs hInc hW hk
  sep_apply (show Assn.list a (List.replicate x.K 0) =
    Assn.list a (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n 0).1 from rfl)
  sep_apply (show Assn.list mk (List.replicate x.n 0) =
    Assn.list mk (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n 0).2 from rfl)
  sep_for fun u => ⟨[o, nb, o2, nb2, eb2, a, mk, wf, x.T, x.k, x.K, u, 0], u ≤ x.K,
    50 * (start x.Ns x.K - start x.Ns u) +
      100 * (start (mkIncF x.Inc) x.K - start (mkIncF x.Inc) u) + 170 * (x.K - u) + 5,
    [Assn.adj o nb x.K x.Ns, Assn.adj o2 nb2 x.K (mkIncF x.Inc),
      Assn.list eb2 (targets x.K (mkIncE x.Inc)),
      Assn.list a (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n u).1,
      Assn.list mk (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n u).2, Assn.list wf x.W]⟩
  · have hS := start_succ x.Ns u
    have hSm := start_mono x.Ns (show u + 1 ≤ x.K by wr_omega)
    have hI := start_succ (mkIncF x.Inc) u
    have hIm := start_mono (mkIncF x.Inc) (show u + 1 ≤ x.K by wr_omega)
    have hlen : (mkIncF x.Inc u).length = (x.Inc u).length := by simp [mkIncF]
    obtain ⟨hA, hM⟩ := length_mkRun x.Ns x.Inc x.T x.k x.W x.K x.n u
    have hNs_u : ∀ v ∈ x.Ns u, v < (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n u).1.length := by
      rw [hA]; exact hNs u (by wr_omega)
    have hInc_u : ∀ vj ∈ x.Inc u, vj.1 < (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n u).1.length := by
      rw [hA]; exact hInc u (by wr_omega)
    rw [show mkRun x.Ns x.Inc x.T x.k x.W x.K x.n (u + 1) = mkRow x.Ns x.Inc x.T x.k x.W
      ((mkRun x.Ns x.Inc x.T x.k x.W x.K x.n u).1, (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n u).2) u
      by rw [mkRun_succ]]
    sep_step from (⟨x.Ns, x.Inc, x.K, x.T, x.k, x.W, (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n u).1,
      (mkRun x.Ns x.Inc x.T x.k x.W x.K x.n u).2, u⟩ : MkRowArg)
    all_goals try (exact fun j hj => ⟨(hW j hj).1, by rw [hM]; exact (hW j hj).2⟩)
    sep_run
    all_goals first | (simp only [mkRowCost]; wr_omega) | skip
  · sep_run
  all_goals first | wr_omega | (simp [mkPassCost]; wr_omega) | skip

end MinorDecomp
