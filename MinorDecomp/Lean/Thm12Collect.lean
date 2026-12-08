module

public import MinorDecomp.Lean.DownWLCollect
import MinorDecomp.Wram.FastArithHook

/-!
# The hyperedges of a torso (for Theorem 1.2)

In the proof of Theorem 1.2, Korhonen computes the primal graph of each
torso `torso(t)` of the decomposition. The store keeps the hyperedges of `torso(t)` in the arena:
the half-edge `h` of `t` carries the arena hyperedge `hTorsoE[h]`. The program `thCollect` walks
the half-edges of `t` once and writes `hTorsoE[h]` into a buffer for each of them. It costs
`O(deg(t))`. It is `dwCollect` without the test for the parent edge.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Walk the half-edges of `t`, and write the arena hyperedge of each one into the buffer at `aP`.
Returns the number of hyperedges written. -/
wram_def thCollect (nHeadP, hNextP, hTorsoEP, t, aP) {
  h := mem[nHeadP + t]
  n := 0
  while 0 < h {
    e := mem[hTorsoEP + h]
    mem[aP + n] := e
    n := n + 1
    h := mem[hNextP + h]
  }
  return n
}

namespace SBDState

/-- The arena hyperedges of the half-edges in `hs`. -/
@[expose] def arenaOf (S : SBDState) (hs : List ℕ) : List ℕ := hs.map fun h => S.hTorsoE.getD h 0

/-- The arena hyperedges of `torso(t)`, one for each half-edge of `t`. -/
@[expose] def torsoArena (S : SBDState) (t : ℕ) : List ℕ := S.arenaOf (S.nodeHalfEdges t)

lemma length_torsoArena (S : SBDState) (t : ℕ) :
    (S.torsoArena t).length = (S.nodeHalfEdges t).length := by
  unfold torsoArena arenaOf; rw [List.length_map]

/-- The arrays of `S` that `thCollect` reads. -/
@[expose] def thCollectAssn (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.nEdgeHeadP S.nEdgeHead * Assn.list L.hNextP S.hNext *
    Assn.list L.hTorsoEP S.hTorsoE

lemma thCollectAssn_unfold (L : SBDLayout) (S : SBDState) :
    thCollectAssn L S =
      Assn.list L.nEdgeHeadP S.nEdgeHead * Assn.list L.hNextP S.hNext *
        Assn.list L.hTorsoEP S.hTorsoE := rfl

end SBDState

/-- The input of `thCollect`: the store `S`, the node `t`, and the buffer `A0`. -/
structure ThCollectIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  t : ℕ
  A0 : List ℕ

/-- **The hyperedges of a torso.** `thCollect` writes `torsoArena S t` at the start of the buffer
and returns its length. -/
@[expose] def thCollectSpec (w : ℕ) : Spec ThCollectIn where
  pre := fun x args => ⨆ (aP : ℕ),
    ⌜args = [x.L.nEdgeHeadP, x.L.hNextP, x.L.hTorsoEP, x.t, aP] ∧
      x.S.Valid x.G ∧ x.t < x.S.capN ∧ x.S.nActive.getD x.t 0 = 1 ∧
      (x.S.nodeHalfEdges x.t).length ≤ x.A0.length ∧ x.L.AddrsOk x.S w ∧
      aP + x.A0.length < 2 ^ w⌝ *
    Assn.list aP x.A0 * SBDState.thCollectAssn x.L x.S
  post := fun x args r => ⨆ (aP : ℕ) (A : List ℕ),
    ⌜args = [x.L.nEdgeHeadP, x.L.hNextP, x.L.hTorsoEP, x.t, aP] ∧
      r = (x.S.torsoArena x.t).length ∧ A.take r = x.S.torsoArena x.t ∧
      A.length = x.A0.length⌝ *
    Assn.list aP A * SBDState.thCollectAssn x.L x.S

private lemma take_set_succ'' {q : List ℕ} {n e : ℕ} (h : n < q.length) :
    (q.set n e).take (n + 1) = q.take n ++ [e] := by
  rw [List.take_add_one, List.getElem?_set_self h, Option.toList_some,
    List.take_set_of_le (le_refl n)]

set_option maxHeartbeats 1000000 in
theorem thCollect_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some thCollect) :
    Meets w p f ((thCollectSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.t).length + 30) := by
  sep_enter ⟨G, L, S, y, A0⟩ with hV hyc hya hlenA hAd haP
  have hdll := hV.node_dll y hyc hya
  have hy_nh : y < S.nEdgeHead.length := by rw [hV.len_nEdgeHead]; exact hyc
  have hnh_g : S.nEdgeHead[y]'hy_nh = (S.nodeHalfEdges y).headD 0 := by
    rw [← List.getD_eq_getElem, hdll.1.head_eq]
  have hA_nh : L.nEdgeHeadP + S.nEdgeHead.length < 2 ^ w := by
    rw [hV.len_nEdgeHead]; exact hAd.nEdgeHeadP
  have hte_le := hV.teNext_le
  sep_apply (SBDState.thCollectAssn_unfold L S)
  sep_step; rw [hnh_g] at *
  sep_apply (SBDState.thCollectAssn_unfold L S).symm
  sep_step -- n := 0
  sep_while (fun (r : List ℕ × List ℕ × List ℕ × ℕ) =>
    (⟨[L.nEdgeHeadP, L.hNextP, L.hTorsoEP, y, aP,
        r.2.1.headD 0, (S.arenaOf r.1).length, r.2.2.2],
      r.1 ++ r.2.1 = S.nodeHalfEdges y ∧ ValidSLL (r.2.1.headD 0) S.hNext (2 * S.teNext) r.2.1 ∧
        r.2.2.1.take (S.arenaOf r.1).length = S.arenaOf r.1 ∧ r.2.2.1.length = A0.length,
      50 * r.2.1.length + 10,
      [Assn.list aP r.2.2.1, SBDState.thCollectAssn L S]⟩ : SInv))
    (fun r => r.2.1.length)
    from ([], S.nodeHalfEdges y, A0, 0)
    with ⟨done, rem, A, oe⟩
  · -- The body: the half-edge `h`.
    cases rem with
    | nil => simp at hcond
    | cons h rest =>
      have hsplit := hinv
      have hsll := hinv_1
      have hsel := hinv_2
      have hlenA' := hinv_3
      have hh_b := hsll.bounds h (List.mem_cons_self ..)
      have hh_cap : h < 2 * S.capTE := by wr_omega
      have hnx : S.hNext.getD h 0 = rest.headD 0 := hsll.tail.head_eq
      have hsll' : ValidSLL (rest.headD 0) S.hNext (2 * S.teNext) rest := by
        have := hsll.tail; rwa [hnx] at this
      have ht_g : S.hTorsoE[h]'(by rw [hV.len_hTorsoE]; exact hh_cap) = S.hTorsoE.getD h 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have hn_g : S.hNext[h]'(by rw [hV.len_hNext]; exact hh_cap) = rest.headD 0 := by
        rw [← hnx]; exact (List.getD_eq_getElem _ _ _).symm
      have hA_hX : L.hNextP + S.hNext.length < 2 ^ w := by
        rw [hV.len_hNext]; exact hAd.hNextP
      have hA_hT : L.hTorsoEP + S.hTorsoE.length < 2 ^ w := by
        rw [hV.len_hTorsoE]; exact hAd.hTorsoEP
      have hh_x : h < S.hNext.length := by rw [hV.len_hNext]; exact hh_cap
      have hh_t : (h :: rest).headD 0 < S.hTorsoE.length := by
        simp only [List.headD_cons]; rw [hV.len_hTorsoE]; exact hh_cap
      have hdone_len : done.length + (rest.length + 1) = (S.nodeHalfEdges y).length := by
        rw [← hsplit]; simp
      have hsel_le : (S.arenaOf done).length ≤ done.length := by
        unfold SBDState.arenaOf; rw [List.length_map]
      have hn_lt : (S.arenaOf done).length < A.length := by wr_omega
      have hsplit' : (done ++ [h]) ++ rest = S.nodeHalfEdges y := by rw [← hsplit]; simp
      have htake : S.arenaOf (done ++ [h]) = S.arenaOf done ++ [S.hTorsoE.getD h 0] := by
        unfold SBDState.arenaOf; rw [List.map_append]; rfl
      have hA_aP : aP + A.length < 2 ^ w := by rw [hlenA']; exact haP
      have hn_W : (S.arenaOf done).length + 1 < 2 ^ w := by wr_omega
      have hset : (A.set (S.arenaOf done).length (S.hTorsoE.getD h 0)).take
          (S.arenaOf done).length.succ = S.arenaOf (done ++ [h]) := by
        rw [Nat.succ_eq_add_one, take_set_succ'' hn_lt, hsel, htake]
      have hlen_sel : (S.arenaOf (done ++ [h])).length = (S.arenaOf done).length + 1 := by
        rw [htake, List.length_append, List.length_singleton]
      sep_apply (SBDState.thCollectAssn_unfold L S)
      sep_step; simp only [List.headD_cons] at *; rw [ht_g] at *
      sep_step -- mem[aP + n] := e
      sep_step -- n := n + 1
      sep_step; rw [hn_g] at *
      sep_apply (SBDState.thCollectAssn_unfold L S).symm
      sep_exists (done ++ [h], rest,
        A.set (S.arenaOf done).length (S.hTorsoE.getD h 0), S.hTorsoE.getD h 0)
      rw [hlen_sel]; exact hset
  · -- The exit.
    cases rem with
    | cons h rest =>
      have hpos := (hinv_1.bounds h (List.mem_cons_self ..)).1
      simp only [List.headD_cons] at hcond; wr_omega
    | nil =>
      have hdone : done = S.nodeHalfEdges y := by simpa using hinv
      subst hdone
      sep_step -- return n
  all_goals first
    | wr_omega
    | (simp; done)
    | (have h1 := hdll.1.toValidSLL; rwa [hdll.1.head_eq] at h1)

theorem thCollect_noRand : thCollect.NoRand := by
  simp [thCollect, Stmt.NoRand]

end MinorDecomp
