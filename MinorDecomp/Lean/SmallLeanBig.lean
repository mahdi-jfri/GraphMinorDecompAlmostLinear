module

public import MinorDecomp.Lean.SmallLeanNbr
public import MinorDecomp.Lean.SmallLeanSmall
public import MinorDecomp.Lean.UnbrLeanEnum
import MinorDecomp.Wram.FastArithHook

/-!
# The test of the big bag (Lemma 15.22)

Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`): "When `t₁ = t₂ = t`
and `|bag(t)| ≥ 2s`, we can use Lemma 15.17 to in time `s^{O(k)} · ‖G‖^{O(1)}` find a
non-`k`-lean-witness of form `(A, B, t, t)`." Lemma 15.17 (`wsFind`) needs a seed vertex `v` of
degree `< s`, so `slBig` tries every such `v`. On the first hit, with the set `O` that `wsFind`
returns, the witness is `(O ∪ N(O), V(G) \ O, t, t)`; `slBig` marks `R = O ∪ N(O)` and `S = N(O)`
(`slNbrMarks`), so that the witness is `(R, (V(G) \ R) ∪ S, t, t)` as for the small bags. If no
seed gives a hit, no well-structured witness `(A, B, t, t)` exists, and so no witness of this form
(`not_isNonLeanWitness_big`).

* `slCopyBag` marks `bag(t)` from the bag marks of the stored decomposition.
* `slBig` runs the search.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The marks of one bag -/

/-- `slCopyBag` marks the vertices `v < n` of `bag(t)` at `xm`. -/
wram_def slCopyBag (bm, n, t, xm) {
  for v in 0 .. n {
    if mem[bm + t * n + v] == 1 {
      mem[xm + v] := 1
    }
  }
  return 0
}

/-- The spec of `slCopyBag` on `(D, n, t)`. -/
def slCopyBagSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ) where
  pre := fun (D, n, t) args => ⨆ (bm : ℕ) (xm : ℕ),
    ⌜args = [bm, n, t, xm] ∧ t < D.k ∧ D.k * n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bm (D.slBM n) * Assn.list xm (wsMarks n ∅)
  post := fun (D, n, t) args _ => ⨆ (bm : ℕ) (xm : ℕ),
    ⌜args = [bm, n, t, xm]⌝ *
      Assn.list bm (D.slBM n) * Assn.list xm (wsMarks n (D.bag t ∩ Finset.range n))

lemma bag_inter_range_succ (D : TreeDecomp) (t v : ℕ) :
    D.bag t ∩ Finset.range (v + 1) =
      if v ∈ D.bag t then insert v (D.bag t ∩ Finset.range v) else D.bag t ∩ Finset.range v := by
  ext u
  simp only [Finset.mem_inter, Finset.mem_range]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_range]
    constructor
    · rintro ⟨hu, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
      · exact Or.inr ⟨hu, h'⟩
      · exact Or.inl h'
    · rintro (rfl | ⟨hu, hlt⟩)
      · exact ⟨h, by wr_omega⟩
      · exact ⟨hu, by wr_omega⟩
  · simp only [Finset.mem_inter, Finset.mem_range]
    constructor
    · rintro ⟨hu, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | rfl
      · exact ⟨hu, h'⟩
      · exact absurd hu h
    · rintro ⟨hu, hlt⟩
      exact ⟨hu, by wr_omega⟩

theorem slCopyBag_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slCopyBag) :
    Meets w p f ((slCopyBagSpec w).withCost fun x _ => 40 * x.2.1 + 20) := by
  sep_enter ⟨D, n, t⟩ with ht hw hw1
  sep_apply (show Assn.list xm (wsMarks n ∅) =
    Assn.list xm (wsMarks n (D.bag t ∩ Finset.range 0)) by simp)
  sep_for fun v => ⟨[bm, n, t, xm, v], v ≤ n, 30 * (n - v) + 5,
    [Assn.list bm (D.slBM n), Assn.list xm (wsMarks n (D.bag t ∩ Finset.range v))]⟩
  · have hl1 : t * n + v < (D.slBM n).length := by rw [TreeDecomp.length_slBM]; wr_nlinarith
    have e1 := D.getElem_slBM n ht hhi hl1
    have hxl : v < (wsMarks n (D.bag t ∩ Finset.range v)).length := by
      rw [length_wsMarks]; exact hhi
    rw [bag_inter_range_succ]
    sep_step
    · rw [e1] at hcond
      have hvt : v ∈ D.bag t := by
        by_contra h; rw [ite_eq_right h] at hcond; exact absurd hcond (by norm_num)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hvt)]
      sep_step
      rw [wsMarks_set_one]
    · rw [e1] at hcond
      have hvt : v ∉ D.bag t := by
        intro h; rw [ite_eq_left h] at hcond; exact hcond rfl
      rw [ite_eq_right hvt]
      sep_run
  · sep_run

/-! ## The witness of a hit -/

/-- The witness `(O ∪ N(O), V(G) \ O)` of Lemma 15.17 has the form `(R, (V(G) \ R) ∪ S)` with
`R = O ∪ N(O)` and `S = N(O)`, because `N(O)` is disjoint from `O` and lies in `V(G)`. -/
lemma range_sdiff_nbr {G : Graph} (hG : G.IsValid) (O : Finset ℕ) :
    (Finset.range G.n \ (O ∪ G.setNbr O)) ∪ G.setNbr O = Finset.range G.n \ O := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, not_or]
  constructor
  · rintro (⟨hx, hxO, -⟩ | hx)
    · exact ⟨hx, hxO⟩
    · obtain ⟨hxO, u, -, hux⟩ := (Graph.mem_setNbr hG).mp hx
      exact ⟨Finset.mem_range.mpr (adj_snd_lt hG hux), hxO⟩
  · rintro ⟨hx, hxO⟩
    by_cases hN : x ∈ G.setNbr O
    · exact Or.inr hN
    · exact Or.inl ⟨hx, hxO, hN⟩

/-- The set `O` of a well-structured witness `(O ∪ N(O), V(G) \ O, t, t)` lies in `V(G)`: a
vertex of `O` outside `V(G)` would lie in `A \ B ⊆ L ⊆ V(G)`. -/
lemma subset_range_of_ws {G : Graph} {s k : ℕ} {D : TreeDecomp} {t : Fin D.k} {O : Finset ℕ}
    (h : D.IsWellStructured G s k t (O ∪ G.setNbr O) (Finset.range G.n \ O)) :
    O ⊆ Finset.range G.n := by
  intro u hu
  by_contra hun
  have hAB : u ∈ (O ∪ G.setNbr O) \ (Finset.range G.n \ O) := by
    simp only [Finset.mem_sdiff, Finset.mem_union, not_and, not_not]
    exact ⟨Or.inl hu, fun h => absurd h hun⟩
  exact hun (Finset.mem_range.mpr (Graph.mem_lowDeg.mp (h.2.2.1 hAB)).1)

/-! ## The search -/

/-- The test of the big bag `t`: mark `bag(t)`, call `wsFind` for each vertex of degree `< s`, and
on the first hit mark `R = O ∪ N(O)` and `S = N(O)`. -/
wram_def slBig (cp wf nmk fi : ℕ) (bm, n, t, o, nb, s, k, xm, st, dP, nm, obP, vl, mR, mS) {
  x := cp(bm, n, t, xm)
  r := 0
  for v in 0 .. n {
    if mem[o + v + 1] - mem[o + v] < s {
      r := wf(o, nb, s, k, xm, st, dP, nm, obP, v)
      if 0 < r {
        x := nmk(o, nb, nm, obP, r, vl, mR, mS)
        x := fi(xm, n, 0)
        return 1
      }
    }
  }
  x := fi(xm, n, 0)
  return 0
}

/-- The argument of `slBig`: the graph with its adjacency lists, `s`, `k`, the stored
decomposition with the node `t`, and the contents of the scratch arrays. -/
structure SlBigArg where
  G : Graph
  N : ℕ → List ℕ
  s : ℕ
  k : ℕ
  D : TreeDecomp
  t : Fin D.k
  buf : List ℕ
  ob : List ℕ
  vb : List ℕ

/-- The outcome of the test of the big bag `t`: `1` when `(R, (V(G) \ R) ∪ S, t, t)` is a
well-structured non-`k`-lean-witness, or `0` (with `R = S = ∅`) when no vertex of degree `< s`
lies in the first side of a well-structured witness `(A, B, t, t)`. -/
def SlBigOut (G : Graph) (s k : ℕ) (D : TreeDecomp) (t : Fin D.k) (R S : Finset ℕ) (r : ℕ) :
    Prop :=
  (r = 1 ∧ D.IsWellStructured G s k t R ((Finset.range G.n \ R) ∪ S)) ∨
    (r = 0 ∧ R = ∅ ∧ S = ∅ ∧
      ∀ v ∈ G.lowDeg s, ∀ A B, D.IsWellStructured G s k t A B → v ∉ A)

/-- The spec of `slBig`. -/
def slBigSpec (w : ℕ) : Spec SlBigArg where
  pre x args := ⨆ (bm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ)
      (vl : ℕ) (mR : ℕ) (mS : ℕ),
    ⌜args = [bm, x.G.n, x.t, o, nb, x.s, x.k, xm, st, dP, nm, obP, vl, mR, mS] ∧
      x.G.IsValid ∧ x.G.IsAdjList x.N ∧ x.D.IsTreeDecomposition x.G ∧
      x.s ≤ (x.D.bag x.t).card ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧ x.buf.length = x.s ∧
      x.ob.length = x.s ∧ x.G.n ≤ x.vb.length ∧ x.vb.length < 2 ^ w ∧
      x.D.k * x.G.n < 2 ^ w ∧ x.s + 2 < 2 ^ w⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n ∅) *
      Assn.list st (wsMarks x.G.n ∅) * Assn.list dP x.buf * Assn.list nm (wsMarks x.G.n ∅) *
      Assn.list obP x.ob * Assn.list vl x.vb * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅)
  post x args r := ⨆ (bm : ℕ) (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ)
      (vl : ℕ) (mR : ℕ) (mS : ℕ) (buf' : List ℕ) (ob' : List ℕ) (vb' : List ℕ) (R : Finset ℕ)
      (S : Finset ℕ),
    ⌜args = [bm, x.G.n, x.t, o, nb, x.s, x.k, xm, st, dP, nm, obP, vl, mR, mS] ∧
      buf'.length = x.s ∧ ob'.length = x.s ∧ vb'.length = x.vb.length ∧
      SlBigOut x.G x.s x.k x.D x.t R S r⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n ∅) *
      Assn.list st (wsMarks x.G.n ∅) * Assn.list dP buf' * Assn.list nm (wsMarks x.G.n ∅) *
      Assn.list obP ob' * Assn.list vl vb' * Assn.list mR (wsMarks x.G.n R) *
      Assn.list mS (wsMarks x.G.n S)

/-- The cost of one turn of the search: the degree test and Lemma 15.17. -/
def slBigTurn (s k : ℕ) : ℕ := 1000 * 4 ^ k * (s + 1) ^ (6 * k + 2) + 60

/-- The cost of `slBig`: `n` turns, then the marks of `N[O]`; this is `s^{O(k)} · n`. -/
def slBigCost (s k n : ℕ) : ℕ := n * slBigTurn s k + 50 * (s * s) + 100 * s + 150 * n + 400

/-- The degrees in `O ⊆ L` are below `s`, so `alNum` on `O` costs `O(s²)`. -/
lemma alNumCost_le {N : ℕ → List ℕ} {Cl : List ℕ} {s : ℕ} (hs : Cl.length ≤ s)
    (hd : ∀ c ∈ Cl, (N c).length < s) : alNumCost N Cl ≤ 50 * (s * s) + 100 * s + 40 := by
  have hdeg : alDeg N Cl ≤ Cl.length * s := by
    unfold alDeg
    have := List.sum_le_length_nsmul (Cl.map fun c => (N c).length) s (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact (hd c hc).le)
    simpa using this
  unfold alNumCost
  have : Cl.length * s ≤ s * s := Nat.mul_le_mul_right s hs
  wr_omega

theorem slBig_meets {w : ℕ} {p : Program} {f cp wf nmk fi : ℕ}
    (hp : p.procs[f]? = some (slBig cp wf nmk fi))
    (hcp : Meets w p cp ((slCopyBagSpec w).withCost fun x _ => 40 * x.2.1 + 20))
    (hwf : Meets w p wf ((wsFindSpec w).withCost wsFindCost))
    (hnmk : Meets w p nmk ((slNbrMarksSpec w).withCost fun x _ => slNbrMarksCost x))
    (hfi : Meets w p fi ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((slBigSpec w).withCost fun x _ => slBigCost x.s x.k x.G.n) := by
  sep_enter ⟨G, N, s, k, D, t, buf, ob, vb⟩ with hG hN hD hst hk hks hbuf hob hvn hvw hKn hs2
  have hw1 : 1 < 2 ^ w := by wr_omega
  have ht : (t : ℕ) < D.k := t.2
  have hbt : D.bag t ∩ Finset.range G.n = D.bag t :=
    Finset.inter_eq_left.mpr (TreeDecomp.bag_subset_range hD t)
  have hnw : G.n < 2 ^ w := by
    have : G.n ≤ D.k * G.n := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  sep_step from (D, G.n, (t : ℕ))
  rw [hbt]
  sep_step
  obtain ⟨W, hW⟩ : ∃ W, slBigTurn s k = W := ⟨_, rfl⟩
  have hW60 : 60 ≤ W := by rw [← hW]; unfold slBigTurn; wr_omega
  unfold slBigCost
  rw [hW]
  sep_for (fun v (q : List ℕ × List ℕ) => ⟨[bm, G.n, t, o, nb, s, k, xm, st, dP, nm, obP, vl,
      mR, mS, x, 0, v],
      v ≤ G.n ∧ q.1.length = s ∧ q.2.length = s ∧
        ∀ u < v, u ∈ G.lowDeg s → ∀ A B, D.IsWellStructured G s k t A B → u ∉ A,
      (G.n - v) * W + (50 * (s * s) + 100 * s + 80 * G.n + 300),
      [Assn.list bm (D.slBM G.n), Assn.adj o nb G.n N, Assn.list xm (wsMarks G.n (D.bag t)),
        Assn.list st (wsMarks G.n ∅), Assn.list dP q.1, Assn.list nm (wsMarks G.n ∅),
        Assn.list obP q.2, Assn.list vl vb, Assn.list mR (wsMarks G.n ∅),
        Assn.list mS (wsMarks G.n ∅)]⟩) with ⟨b0, o0⟩
  · have hv : v < G.n := hhi
    have hd := lp_deg N hv
    have hol : v + 1 < (offsets G.n N).length := by rw [length_offsets]; wr_omega
    have hWv : (W : ℤ) ≤ (↑G.n - ↑v) * ↑W := by
      have : (1 : ℤ) ≤ ↑G.n - ↑v := by wr_omega
      wr_nlinarith
    sep_apply (adj_eq o nb G.n N).symm
    sep_step
    · rw [hd] at hcond
      have hvL : v ∈ G.lowDeg s := (hN.mem_lowDeg hG).mpr ⟨hv, hcond⟩
      sep_apply (adj_eq o nb G.n N)
      sep_step from (⟨G, N, s, k, v, D, t, b0, o0⟩ : WsFindArg)
      have hWc : (wsFindCost ⟨G, N, s, k, v, D, t, b0, o0⟩ [o, nb, s, k, xm, st, dP, nm, obP, v] :
          ℤ) + 60 = W := by rw [← hW]; unfold slBigTurn wsFindCost; push_cast; ring
      sep_step
      · obtain ⟨hrs, hnd, -, hws⟩ := h_2 (by wr_omega)
        have hOn := subset_range_of_ws hws
        have hCn : ∀ c ∈ ob'.take r, c < G.n := fun c hc =>
          Finset.mem_range.mp (hOn (List.mem_toFinset.mpr hc))
        have hCs : ∀ c ∈ ob'.take r, (N c).length < s := fun c hc => by
          have hcA : c ∈ ((ob'.take r).toFinset ∪ G.setNbr (ob'.take r).toFinset) \
              (Finset.range G.n \ (ob'.take r).toFinset) := by
            simp only [Finset.mem_sdiff, Finset.mem_union, not_and, not_not]
            exact ⟨Or.inl (List.mem_toFinset.mpr hc), fun _ => List.mem_toFinset.mpr hc⟩
          exact ((hN.mem_lowDeg hG).mp (hws.2.2.1 hcA)).2
        have hlen : (ob'.take r).length = r := by simp; wr_omega
        have hnc := alNumCost_le (N := N) (Cl := ob'.take r) (s := s) (by wr_omega) hCs
        sep_apply (show Assn.list obP ob' = Assn.list obP (ob'.take r ++ ob'.drop r) by
          rw [List.take_append_drop])
        sep_step from (⟨G, N, ob'.take r, ob'.drop r, vb⟩ : SlNbrArg)
        sep_apply (show Assn.list obP (ob'.take r ++ ob'.drop r) = Assn.list obP ob' by
          rw [List.take_append_drop])
        have e : List.replicate (wsMarks G.n (D.bag t)).length 0 = wsMarks G.n ∅ := by
          simp [wsMarks_empty, length_wsMarks]
        sep_step from (wsMarks G.n (D.bag t), 0)
        rw [e]
        have hnc' : (alNumCost N (ob'.take r) : ℤ) ≤ 50 * (↑s * ↑s) + 100 * ↑s + 40 := by
          exact_mod_cast hnc
        sep_run
        all_goals first
          | exact Or.inl ⟨rfl, by rw [range_sdiff_nbr hG]; exact hws⟩
          | (simp only [slNbrMarksCost, length_wsMarks]; push_cast; wr_linarith)
      · have hr0 : r = 0 := by wr_omega
        have step : ∀ u < v + 1, u ∈ G.lowDeg s → ∀ A B, D.IsWellStructured G s k t A B →
            u ∉ A := fun u hu huL A B hws => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h' | rfl
          · exact hinv_3 u h' huL A B hws
          · exact h_3 hr0 A B hws
        subst hr0
        sep_run
    · sep_apply (adj_eq o nb G.n N)
      have step : ∀ u < v + 1, u ∈ G.lowDeg s → ∀ A B, D.IsWellStructured G s k t A B →
          u ∉ A := fun u hu huL A B hws => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h' | rfl
        · exact hinv_3 u h' huL A B hws
        · rw [hd] at hcond
          exact absurd ((hN.mem_lowDeg hG).mp huL).2 (by wr_omega)
      sep_run
  · have e : List.replicate (wsMarks G.n (D.bag t)).length 0 = wsMarks G.n ∅ := by
      simp [wsMarks_empty, length_wsMarks]
    sep_step from (wsMarks G.n (D.bag t), 0)
    rw [e]
    sep_run
    exact Or.inr ⟨rfl, rfl, rfl, fun u hu A B hws =>
      hinv_3 u (Graph.mem_lowDeg.mp hu).1 hu A B hws⟩

end MinorDecomp
