module

public import MinorDecomp.Lean.UnbrLeanEnumRec
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen, Lemma 15.17: finding a well-structured witness from a seed

Lemma 15.17 (`lem:compwelstrucleanwit`) of Korhonen, arXiv:2411.02658v1:
given a tree decomposition `T`, a node `t` with `|bag(t)| ≥ s`, and a vertex `v` of degree
`< s`, there is an `s^{O(k)}` time algorithm that returns a well-structured
non-`k`-lean-witness `(A, B, t, t)` with `v ∈ A`, given by the set `C = A \ B`, or concludes
that there is none.

The program `wsFind` starts the recursion `wsRec` from the two pairs `({v}, ∅)` and
`({v}, {v})`. Every pair `(A ∩ L, A ∩ B ∩ L)` of a well-structured witness with `v ∈ A`
extends one of them, so if both calls return `0` there is no such witness. The theorem
`wsFind_meets` states this, and `wsFindMod_meets` states it for every program that places the
module `wsFindMod` of all the procedures.

The input is the adjacency array of `G`, an array of the marks of `bag(t)`, two zero arrays of
`|V(G)|` cells, and two scratch arrays of `s` cells. The output is the list `C` in the first
`|C|` cells of the second scratch array. The zero arrays are zero again at the end, so the
caller can call `wsFind` for many seeds with the same arrays. The cost is
`1000 · 4^k (s + 1)^{6k + 2}`, which is `s^{O(k)}`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The values that `wsFind` names: the graph `G` with its adjacency lists `N`, the numbers `s`
and `k`, the seed `v`, the tree decomposition `T` with its node `t`, and the contents of the two
scratch arrays. -/
structure WsFindArg where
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
  /-- The tree decomposition. -/
  T : TreeDecomp
  /-- The node of the witness. -/
  t : Fin T.k
  /-- The scratch array for the list of `D'`. -/
  buf : List ℕ
  /-- The output array. -/
  ob : List ℕ

/-- Start the recursion from `({v}, ∅)` with the parts `[{v}]`, and then, if that finds
nothing, from `({v}, {v})` with no parts. -/
wram_def wsFind (rec : ℕ) (o, nb, s, k, xm, st, dP, nm, ob, v) {
  mem[dP] := v
  mem[st + v] := 1
  r := rec(o, nb, s, k, xm, st, dP, nm, ob, 1, 0, 1)
  mem[st + v] := 0
  if r == 0 {
    mem[st + v] := 2
    r := rec(o, nb, s, k, xm, st, dP, nm, ob, 1, 1, 0)
    mem[st + v] := 0
  }
  return r
}

/-- **Korhonen, Lemma 15.17 (`lem:compwelstrucleanwit`).** Let `T` be a tree decomposition of
`G`, `t` a node with `|bag(t)| ≥ s`, and `v` a vertex of degree `< s`, with `1 ≤ k ≤ s`. The
marks of `bag(t)` are at `xm`. If `wsFind` returns `r ≠ 0`, the first `r` cells of the output
array list a set `C` without repeats such that `v ∈ N[C]` and `(N[C], V(G) \ C, t, t)` is a
well-structured non-`k`-lean-witness. If it returns `0`, no well-structured witness
`(A, B, t, t)` has `v ∈ A`. -/
def wsFindSpec (w : ℕ) : Spec WsFindArg where
  pre x args := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.v] ∧ x.G.IsValid ∧ x.G.IsAdjList x.N ∧
      x.T.IsTreeDecomposition x.G ∧ x.s ≤ (x.T.bag x.t).card ∧ x.v ∈ x.G.lowDeg x.s ∧
      1 ≤ x.k ∧ x.k ≤ x.s ∧ x.buf.length = x.s ∧ x.ob.length = x.s ∧ x.s + 2 < 2 ^ w⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n (x.T.bag x.t)) *
      Assn.list st (wsMarks x.G.n ∅) * Assn.list dP x.buf * Assn.list nm (wsMarks x.G.n ∅) *
      Assn.list obP x.ob
  post x args r := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ)
      (buf' : List ℕ) (ob' : List ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, st, dP, nm, obP, x.v] ∧ buf'.length = x.s ∧
      ob'.length = x.s ∧
      (r ≠ 0 → r ≤ x.s ∧ (ob'.take r).Nodup ∧
        x.v ∈ (ob'.take r).toFinset ∪ x.G.setNbr (ob'.take r).toFinset ∧
        x.T.IsWellStructured x.G x.s x.k x.t
          ((ob'.take r).toFinset ∪ x.G.setNbr (ob'.take r).toFinset)
          (Finset.range x.G.n \ (ob'.take r).toFinset)) ∧
      (r = 0 → ∀ A B, x.T.IsWellStructured x.G x.s x.k x.t A B → x.v ∉ A)⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n (x.T.bag x.t)) *
      Assn.list st (wsMarks x.G.n ∅) * Assn.list dP buf' * Assn.list nm (wsMarks x.G.n ∅) *
      Assn.list obP ob'

/-- The cost of `wsFind`, which is `s^{O(k)}`. -/
def wsFindCost (x : WsFindArg) (_ : List ℕ) : ℕ :=
  1000 * 4 ^ x.k * (x.s + 1) ^ (6 * x.k + 2)

lemma wsFind_cost_le {s k : ℕ} (hk : 1 ≤ k) :
    2 * wsRecCost s k 1 0 1 + 100 ≤ 1000 * 4 ^ k * (s + 1) ^ (6 * k + 2) := by
  unfold wsRecCost wsW
  rw [show 2 * k - 0 - 1 = 2 * k - 1 by wr_omega]
  have h1 := wsTree_root_le (s := s) hk
  have e : 1000 * 4 ^ k * (s + 1) ^ (6 * k + 2) =
      1000 * ((s + 1) * (s + 1)) * (4 ^ k * (s + 1) ^ (6 * k)) := by ring
  rw [e]
  have hY : 1 ≤ 4 ^ k * (s + 1) ^ (6 * k) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize wsTree s (s - 1) (2 * k - 1) = X at *
  generalize 4 ^ k * (s + 1) ^ (6 * k) = Y at *
  have e3 : 400 * (s + 1) * (s + 1) * X = 400 * ((s + 1) * (s + 1)) * X := by ring
  rw [e3]
  generalize hS : (s + 1) * (s + 1) = S
  have hS1 : 1 ≤ S := by rw [← hS]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : S * X ≤ S * Y := Nat.mul_le_mul_left S h1
  have h5 : 1 ≤ S * Y := Nat.one_le_iff_ne_zero.mpr (by positivity)
  wr_nlinarith

lemma wsMarks_empty_set_one {n v : ℕ} : (wsMarks n ∅).set v 1 = wsSt n [v].toFinset ∅ := by
  apply List.ext_getElem (by simp [length_wsSt, length_wsMarks])
  intro i h1 h2
  simp only [List.getElem_set, wsMarks, wsSt, List.getElem_map, List.getElem_range]
  by_cases h : v = i
  · simp [h]
  · simp [h, Ne.symm h]

lemma wsMarks_empty_set_two {n v : ℕ} : (wsMarks n ∅).set v 2 = wsSt n [v].toFinset {v} := by
  apply List.ext_getElem (by simp [length_wsSt, length_wsMarks])
  intro i h1 h2
  simp only [List.getElem_set, wsMarks, wsSt, List.getElem_map, List.getElem_range]
  by_cases h : v = i
  · simp [h]
  · simp [h, Ne.symm h]

lemma wsSt_single_set_zero {n v : ℕ} {R : Finset ℕ} (hR : R ⊆ {v}) :
    (wsSt n [v].toFinset R).set v 0 = wsMarks n ∅ := by
  apply List.ext_getElem (by simp [length_wsSt, length_wsMarks])
  intro i h1 h2
  simp only [List.getElem_set, wsMarks, wsSt, List.getElem_map, List.getElem_range]
  by_cases h : v = i
  · simp [h]
  · have hiR : i ∉ R := fun hi => h (Finset.mem_singleton.mp (hR hi)).symm
    simp [h, hiR, Ne.symm h]

/-- What a nonzero result of the recursion gives: the well-structured witness of
`isWellStructured_of_wsAccept`. -/
lemma wsFound_witness {G : Graph} {s k v r : ℕ} {T : TreeDecomp} {t : Fin T.k} {ob : List ℕ}
    (hT : T.IsTreeDecomposition G) (ht : s ≤ (T.bag t).card)
    (hf : WsFound G s k v (T.bag t) r ob) (hob : ob.length = s) :
    r ≤ s ∧ (ob.take r).Nodup ∧
      v ∈ (ob.take r).toFinset ∪ G.setNbr (ob.take r).toFinset ∧
      T.IsWellStructured G s k t ((ob.take r).toFinset ∪ G.setNbr (ob.take r).toFinset)
        (Finset.range G.n \ (ob.take r).toFinset) := by
  obtain ⟨D, R, hp, hacc, hnd, hC, hl⟩ := hf
  have hr : r ≤ s := by
    rw [List.length_take] at hl
    wr_omega
  rw [hC]
  exact ⟨hr, hnd, isWellStructured_of_wsAccept hT ht hp hacc⟩

/-- When both calls return `0`, no well-structured witness `(A, B, t, t)` has `v ∈ A`: its pair
`(A ∩ L, A ∩ B ∩ L)` extends `({v}, {v})` if `v ∈ B` and `({v}, ∅)` otherwise. -/
lemma wsNone_noWitness {G : Graph} {s k v : ℕ} {T : TreeDecomp} {t : Fin T.k}
    (hG : G.IsValid) (hvL : v ∈ G.lowDeg s)
    (hn1 : WsNone G s k v (T.bag t) [v].toFinset ∅)
    (hn2 : WsNone G s k v (T.bag t) [v].toFinset {v}) :
    ∀ A B, T.IsWellStructured G s k t A B → v ∉ A := by
  intro A B hw hvA
  have e : [v].toFinset = {v} := by simp
  rw [e] at hn1 hn2
  have hp := isWSPair_of_isWellStructured hG hw hvA hvL
  have hacc := wsAccept_of_isWellStructured hw
  have hsub : ({v} : Finset ℕ) ⊆ A ∩ G.lowDeg s :=
    Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hvA, hvL⟩)
  by_cases hvB : v ∈ B
  · refine hn2 _ _ hp ⟨hsub, ?_⟩ hacc
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨⟨⟨hvA, hvB⟩, hvL⟩, rfl⟩
  · refine hn1 _ _ hp ⟨hsub, ?_⟩ hacc
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨⟨⟨_, hxB⟩, _⟩, rfl⟩
    exact hvB hxB

theorem wsFind_meets {w : ℕ} {p : Program} {f rec : ℕ} (hp : p.procs[f]? = some (wsFind rec))
    (hrec : Meets w p rec ((wsRecSpec w).withCost wsRecCostOf)) :
    Meets w p f ((wsFindSpec w).withCost wsFindCost) := by
  sep_enter ⟨G, N, s, k, v, T, t, buf, ob⟩ with hG hN hT ht hvL hk hks hbl hob hw
  obtain ⟨hvn, hvs⟩ := (hN.mem_lowDeg hG).mp hvL
  have hs1 : 1 ≤ s := by wr_omega
  have hbuf1 := prefix_set_length (List.nil_prefix (l := buf)) (by simp; wr_omega) v
  simp only [List.nil_append, List.length_nil] at hbuf1
  have hS1 : WSState G s k v [v].toFinset ∅ [{v}] := by
    simpa using wsState_init_free hvL hk
  have hS2 : WSState G s k v [v].toFinset {v} [] := by
    simpa using wsState_init_res hvL
  simp only [wsFindCost]
  have hcost := wsFind_cost_le (s := s) hk
  generalize 1000 * 4 ^ k * (s + 1) ^ (6 * k + 2) = Cb at hcost ⊢
  have hc1 : ∀ l, wsRecCostOf ⟨G, N, s, k, v, T.bag t, [v], ∅, [{v}], buf.set 0 v, ob⟩ l =
      wsRecCost s k 1 0 1 := fun _ => by simp [wsRecCostOf]
  sep_step
  sep_step
  rw [wsMarks_empty_set_one]
  have hinv1 : WsInv w ⟨G, N, s, k, v, T.bag t, [v], ∅, [{v}], buf.set 0 v, ob⟩ :=
    ⟨hG, hN, hS1, List.nodup_singleton v, hbuf1, by simp [hbl], hob, hks, hw⟩
  sep_step from ⟨G, N, s, k, v, T.bag t, [v], ∅, [{v}], buf.set 0 v, ob⟩
  clear h_9 h_10 h_11
  rename' h => hb1, h_1 => hbl1, h_2 => hob1, h_3 => hf1, h_4 => hn1
  rw [hc1]
  sep_step
  rw [wsSt_single_set_zero (Finset.empty_subset _)]
  sep_step
  · sep_step
    sep_step
    rw [wsMarks_empty_set_two]
    sep_step
    have hinv2 : WsInv w ⟨G, N, s, k, v, T.bag t, [v], {v}, [], buf', ob'⟩ :=
      ⟨hG, hN, hS2, List.nodup_singleton v, hb1, hbl1, hob1, hks, hw⟩
    have hc2 : ∀ l, wsRecCostOf ⟨G, N, s, k, v, T.bag t, [v], {v}, [], buf', ob'⟩ l =
        wsRecCost s k 1 0 1 := fun _ => by simp [wsRecCostOf, wsRecCost]
    sep_step from ⟨G, N, s, k, v, T.bag t, [v], {v}, [], buf', ob'⟩
    clear h_9 h_10 h_11
    rename' h => hb2, h_1 => hbl2, h_2 => hob2, h_3 => hf2, h_4 => hn2
    rw [hc2]
    sep_step
    rw [wsSt_single_set_zero (Finset.Subset.refl _)]
    sep_run
    · exact fun h => wsNone_noWitness hG hvL (hn1 hcond) (hn2 h)
    · exact fun h => wsFound_witness hT ht (hf2 h) hob2
  · sep_run
    exact fun h => wsFound_witness hT ht (hf1 h) hob1

/-! ## Determinism and the module -/

/-- The module of `wsFind` and all its procedures. -/
def wsFindMod : WordRAM.Module String :=
  ⟨[("wsNbrMark", fun _ => wsNbrMark),
    ("wsMarkAll", fun idx => wsMarkAll (idx "wsNbrMark")),
    ("wsNbrClear", fun _ => wsNbrClear),
    ("wsClearAll", fun idx => wsClearAll (idx "wsNbrClear")),
    ("wsCx", fun _ => wsCx),
    ("wsHasC", fun _ => wsHasC),
    ("wsRchk", fun idx => wsRchk (idx "wsHasC")),
    ("wsWrite", fun _ => wsWrite),
    ("wsTest", fun idx => wsTest (idx "wsMarkAll") (idx "wsClearAll") (idx "wsRchk") (idx "wsCx")
      (idx "wsWrite")),
    ("wsFindU", fun _ => wsFindU),
    ("wsScan", fun idx => wsScan (idx "wsFindU")),
    ("wsTwo", fun idx => wsTwo (idx "wsRec")),
    ("wsBranchU", fun idx => wsBranchU (idx "wsTwo")),
    ("wsBranch", fun idx => wsBranch (idx "wsBranchU")),
    ("wsRec", fun idx => wsRec (idx "wsScan") (idx "wsTest") (idx "wsTwo") (idx "wsBranch")),
    ("wsFind", fun idx => wsFind (idx "wsRec"))]⟩

/-- **Korhonen, Lemma 15.17**, in every program that places `wsFindMod`. -/
theorem wsFindMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hp : wsFindMod.Placed p idx) :
    Meets w p (idx "wsFind") ((wsFindSpec w).withCost wsFindCost) := by
  have hmk := wsNbrMark_meets (w := w)
    (hp.get (n := "wsNbrMark") (b := fun _ => wsNbrMark) (by first | mem_step | simp [wsFindMod]))
  have hma := wsMarkAll_meets
    (hp.get (n := "wsMarkAll") (b := fun idx => wsMarkAll (idx "wsNbrMark"))
      (by first | mem_step | simp [wsFindMod])) hmk
  have hcl := wsNbrClear_meets (w := w)
    (hp.get (n := "wsNbrClear") (b := fun _ => wsNbrClear) (by first | mem_step | simp [wsFindMod]))
  have hca := wsClearAll_meets
    (hp.get (n := "wsClearAll") (b := fun idx => wsClearAll (idx "wsNbrClear"))
      (by first | mem_step | simp [wsFindMod])) hcl
  have hcx := wsCx_meets (w := w) (hp.get (n := "wsCx") (b := fun _ => wsCx) (by first | mem_step | simp [wsFindMod]))
  have hhc := wsHasC_meets (w := w)
    (hp.get (n := "wsHasC") (b := fun _ => wsHasC) (by first | mem_step | simp [wsFindMod]))
  have hrc := wsRchk_meets
    (hp.get (n := "wsRchk") (b := fun idx => wsRchk (idx "wsHasC")) (by first | mem_step | simp [wsFindMod])) hhc
  have hwr := wsWrite_meets (w := w)
    (hp.get (n := "wsWrite") (b := fun _ => wsWrite) (by first | mem_step | simp [wsFindMod]))
  have hte := wsTest_meets
    (hp.get (n := "wsTest") (b := fun idx => wsTest (idx "wsMarkAll") (idx "wsClearAll")
      (idx "wsRchk") (idx "wsCx") (idx "wsWrite")) (by first | mem_step | simp [wsFindMod])) hma hca hrc hcx hwr
  have hfu := wsFindU_meets (w := w)
    (hp.get (n := "wsFindU") (b := fun _ => wsFindU) (by first | mem_step | simp [wsFindMod]))
  have hsc := wsScan_meets
    (hp.get (n := "wsScan") (b := fun idx => wsScan (idx "wsFindU")) (by first | mem_step | simp [wsFindMod])) hfu
  have hrec := wsRec_meets
    (hp.get (n := "wsRec") (b := fun idx => wsRec (idx "wsScan") (idx "wsTest") (idx "wsTwo")
      (idx "wsBranch")) (by first | mem_step | simp [wsFindMod]))
    (hp.get (n := "wsTwo") (b := fun idx => wsTwo (idx "wsRec")) (by first | mem_step | simp [wsFindMod]))
    (hp.get (n := "wsBranch") (b := fun idx => wsBranch (idx "wsBranchU")) (by first | mem_step | simp [wsFindMod]))
    (hp.get (n := "wsBranchU") (b := fun idx => wsBranchU (idx "wsTwo")) (by first | mem_step | simp [wsFindMod]))
    hsc hte
  exact wsFind_meets
    (hp.get (n := "wsFind") (b := fun idx => wsFind (idx "wsRec")) (by first | mem_step | simp [wsFindMod])) hrec

end MinorDecomp
