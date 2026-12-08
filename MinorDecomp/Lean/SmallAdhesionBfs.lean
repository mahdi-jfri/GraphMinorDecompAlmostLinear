module

public import MinorDecomp.Lean.SmallAdhesionBfsMath
public import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# The search from the root (Main Lemma 4.6)

`saBfs` lists the nodes of a stored superbranch decomposition `S` from the root down, by
breadth-first search, in the buffer at `qP`. It returns the number `n` of nodes, and
`q[0], …, q[n - 1]` is a top-down order of the nodes (`IsTopOrder`).

The children of a node `x` are the other ends of the half-edges of `x` other than the parent
edge of `x`, so the search needs no marks. It reads each half-edge once, and costs
`O(∑ (deg(t) + 1))` over the nodes `t` (`bfsWork`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std Finset

namespace MinorDecomp

/-- Breadth-first search from `root` along the half-edges. The queue is the buffer at `qP`, and
the program returns its length. -/
wram_def saBfs (nParP, nHeadP, hNodeP, hOppP, hEdgeP, hNextP, root, qP) {
  mem[qP] := root
  qHead := 0
  qTail := 1
  while qHead < qTail {
    x := mem[qP + qHead]
    qHead := qHead + 1
    px := mem[nParP + x]
    h := mem[nHeadP + x]
    while 0 < h {
      te := mem[hEdgeP + h]
      if te == px {
      } else {
        ho := mem[hOppP + h]
        y := mem[hNodeP + ho]
        mem[qP + qTail] := y
        qTail := qTail + 1
      }
      h := mem[hNextP + h]
    }
  }
  return qTail
}

/-- `saBfs` makes no random choice. -/
theorem saBfs_noRand : saBfs.NoRand := by
  wram_no_rand

namespace SBDState

/-- The arrays of `S` that `saBfs` reads. -/
@[expose] def bfsAssn (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead *
  Assn.list L.hNodeP S.hNode * Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge *
  Assn.list L.hNextP S.hNext

lemma bfsAssn_unfold (L : SBDLayout) (S : SBDState) :
    bfsAssn L S =
      Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead *
      Assn.list L.hNodeP S.hNode * Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge *
      Assn.list L.hNextP S.hNext := rfl

/-- The work of the search on the nodes that are not in `popped`: `deg(t) + 1` for each. -/
@[expose] def bfsWork (S : SBDState) (popped : List ℕ) : ℕ :=
  ∑ t ∈ (range S.capN).filter (fun t => S.nActive.getD t 0 = 1 ∧ t ∉ popped),
    (S.nDeg.getD t 0 + 1)

private lemma bfsWork_pop {S : SBDState} {popped : List ℕ} {x : ℕ} (hx : x < S.capN)
    (hxa : S.nActive.getD x 0 = 1) (hnot : x ∉ popped) :
    bfsWork S popped = bfsWork S (popped ++ [x]) + (S.nDeg.getD x 0 + 1) := by
  unfold bfsWork
  have hmem : x ∈ (range S.capN).filter (fun t => S.nActive.getD t 0 = 1 ∧ t ∉ popped) := by
    simp only [mem_filter, mem_range]; exact ⟨hx, hxa, hnot⟩
  have heq : (range S.capN).filter (fun t => S.nActive.getD t 0 = 1 ∧ t ∉ popped ++ [x]) =
      ((range S.capN).filter (fun t => S.nActive.getD t 0 = 1 ∧ t ∉ popped)).erase x := by
    ext z
    simp only [mem_filter, mem_erase, List.mem_append, List.mem_singleton, not_or]
    tauto
  rw [heq, sum_erase_add _ _ hmem]

private lemma Valid.opp_lt {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) {x h : ℕ}
    (hx : x < S.capN) (hxa : S.nActive.getD x 0 = 1) (hh : h ∈ S.nodeHalfEdges x) :
    S.hOpp.getD h 0 < 2 * S.teNext := by
  obtain ⟨⟨hte, hor⟩, -⟩ := ((hV.node_dll x hx hxa).2.2.1 h).mp hh
  have hv := hV.te_valid _ hte
  have := hte.2.1
  rcases hor with he | he
  · rw [he, hv.2.2.2.2.2.1]; wr_omega
  · rw [he, hv.2.2.2.2.2.2.1]; wr_omega

/-- **The search from the root.** `saBfs` returns the number `n` of nodes, and the first `n`
places of the buffer list the nodes from the root down. -/
@[expose] def saBfsSpec (w : ℕ) : Spec (HGraph ℕ ℕ × SBDLayout × SBDState × List ℕ) where
  pre := fun (G, L, S, q0) args => ⨆ (qP : ℕ),
    ⌜args = [L.nParEdgeP, L.nEdgeHeadP, L.hNodeP, L.hOppP, L.hEdgeP, L.hNextP, S.root, qP] ∧
      S.Valid G ∧ q0.length = S.capN ∧ L.AddrsOk S w ∧ qP + S.capN < 2 ^ w⌝ *
    Assn.list qP q0 * bfsAssn L S
  post := fun (_, L, S, _) args r => ⨆ (qP : ℕ) (q : List ℕ),
    ⌜args = [L.nParEdgeP, L.nEdgeHeadP, L.hNodeP, L.hOppP, L.hEdgeP, L.hNextP, S.root, qP] ∧
      q.length = S.capN ∧ r ≤ S.capN ∧ S.IsTopOrder (q.take r)⌝ *
    Assn.list qP q * bfsAssn L S

set_option maxHeartbeats 1000000 in
theorem saBfs_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some saBfs) :
    Meets w p f ((saBfsSpec w).withCost fun x _ => 100 * bfsWork x.2.2.1 [] + 60) := by
  sep_enter ⟨G, L, S, q0⟩ with hV hq0 hAd hqP
  have hcapN : 0 < S.capN := by have := hV.root_lt; have := hV.nodeNext_le; wr_omega
  have hr_W : S.root < 2 ^ w := by
    have := hV.root_lt; have := hV.nodeNext_le; have := hAd.nParEdgeP; wr_omega
  sep_step -- mem[qP] := root
  sep_step -- qHead := 0
  sep_step -- qTail := 1
  sep_while (fun (a : ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.nParEdgeP, L.nEdgeHeadP, L.hNodeP, L.hOppP, L.hEdgeP, L.hNextP, S.root, qP,
        a.1, a.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2],
      BfsInv S a.2.2.1 a.1 a.2.1,
      100 * bfsWork S (a.2.2.1.take a.1) + 20,
      [Assn.list qP a.2.2.1, bfsAssn L S]⟩ : SInv))
    (fun a => bfsWork S (a.2.2.1.take a.1))
    from (0, 1, q0.set 0 S.root, 0, 0, 0, 0, 0, 0)
    with ⟨qHead, qTail, q, ox, opx, oh, ote, oho, oy⟩
  · -- The body of the outer loop: take `x = q[qHead]`.
    have hlenq := hinv.len
    have htl := hinv.tl_le
    have hhd := hinv.hd_le
    have hx_mem := getD_mem_take hcond (by rw [hlenq]; exact hinv.tl_le)
    obtain ⟨hxc, hxa⟩ := hinv.act _ hx_mem
    have hx_not : q.getD qHead 0 ∉ q.take qHead := fun hm => by
      obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hm
      have hm' : m < qHead := by rw [List.length_take] at hm; wr_omega
      have hq : q.getD m 0 = q.getD qHead 0 := by
        rw [← hmeq, List.getD_eq_getElem _ _ (by wr_omega)]; simp
      have := eq_of_getD_eq hinv.nodup (by wr_omega) hcond (by wr_omega) hq
      wr_omega
    have hpop : q.take (qHead + 1) = q.take qHead ++ [q.getD qHead 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
        List.getD_eq_getElem _ _ (by wr_omega)]
    have hwork : bfsWork S (q.take qHead) =
        bfsWork S (q.take (qHead + 1)) + (S.nDeg.getD (q.getD qHead 0) 0 + 1) := by
      rw [hpop]; exact bfsWork_pop hxc hxa hx_not
    have hdll := hV.node_dll _ hxc hxa
    have hq_g : q[qHead]'(by wr_omega) = q.getD qHead 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hx_par : q.getD qHead 0 < S.nParEdge.length := by rw [hV.len_nParEdge]; exact hxc
    have hx_nh : q.getD qHead 0 < S.nEdgeHead.length := by rw [hV.len_nEdgeHead]; exact hxc
    have hpx_g : S.nParEdge[q.getD qHead 0]'hx_par = S.nParEdge.getD (q.getD qHead 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hnh_g : S.nEdgeHead[q.getD qHead 0]'hx_nh =
        (S.nodeHalfEdges (q.getD qHead 0)).headD 0 := by
      rw [← List.getD_eq_getElem, hdll.1.head_eq]
    have hA_q : qP + q.length < 2 ^ w := by rw [hlenq]; exact hqP
    have hqH_W : qHead + 1 < 2 ^ w := by wr_omega
    have hA_par : L.nParEdgeP + S.nParEdge.length < 2 ^ w := by
      rw [hV.len_nParEdge]; exact hAd.nParEdgeP
    have hA_nh : L.nEdgeHeadP + S.nEdgeHead.length < 2 ^ w := by
      rw [hV.len_nEdgeHead]; exact hAd.nEdgeHeadP
    sep_step; rw [hq_g] at *
    sep_step -- qHead := qHead + 1
    sep_apply (bfsAssn_unfold L S)
    sep_step; rw [hpx_g] at *
    sep_step; rw [hnh_g] at *
    sep_apply (bfsAssn_unfold L S).symm
    sep_while (fun (r : List ℕ × List ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ) =>
      (⟨[L.nParEdgeP, L.nEdgeHeadP, L.hNodeP, L.hOppP, L.hEdgeP, L.hNextP, S.root, qP,
          qHead + 1, r.2.2.1, q.getD qHead 0, S.nParEdge.getD (q.getD qHead 0) 0,
          r.2.1.headD 0, r.2.2.2.2.1,
          r.2.2.2.2.2.1, r.2.2.2.2.2.2],
        BfsInnerInv S r.2.2.2.1 qHead r.2.2.1 (r.2.1.headD 0) r.1 r.2.1 ∧
          r.2.2.2.1.take (qHead + 1) = q.take (qHead + 1),
        90 * r.2.1.length + 100 * bfsWork S (q.take (qHead + 1)) + 30,
        [Assn.list qP r.2.2.2.1, bfsAssn L S]⟩ : SInv))
      (fun r => r.2.1.length)
      from ([], S.nodeHalfEdges (q.getD qHead 0), qTail, q, ote, oho, oy)
      with ⟨done, rem, rTail, rq, rte, rho, ry⟩
    · -- The body of the inner loop: the half-edge `h`.
      cases rem with
      | nil => simp at hcond_1
      | cons h rest =>
        have hI := hinv_1
        have htk := hinv_1_1
        have hxq : rq.getD qHead 0 = q.getD qHead 0 := by
          have h1 : (rq.take (qHead + 1)).getD qHead 0 = (q.take (qHead + 1)).getD qHead 0 := by
            rw [htk]
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_succ_self,
            ↓reduceIte] using h1
        have hsplit := hI.split
        rw [hxq] at hsplit
        have hh_in : h ∈ S.nodeHalfEdges (q.getD qHead 0) := by rw [← hsplit]; simp
        have hh_b := hI.sll.bounds h (List.mem_cons_self ..)
        have hte_le := hV.teNext_le
        have hh_cap : h < 2 * S.capTE := by wr_omega
        have hopp := hV.opp_lt hxc hxa hh_in
        have hnx : S.hNext.getD h 0 = rest.headD 0 := hI.sll.tail.head_eq
        have he_g : S.hEdge[h]'(by rw [hV.len_hEdge]; exact hh_cap) = S.hEdge.getD h 0 :=
          (List.getD_eq_getElem _ _ _).symm
        have ho_g : S.hOpp[h]'(by rw [hV.len_hOpp]; exact hh_cap) = S.hOpp.getD h 0 :=
          (List.getD_eq_getElem _ _ _).symm
        have hy_g : S.hNode[S.hOpp.getD h 0]'(by rw [hV.len_hNode]; wr_omega) =
            S.hNode.getD (S.hOpp.getD h 0) 0 := (List.getD_eq_getElem _ _ _).symm
        have hn_g : S.hNext[h]'(by rw [hV.len_hNext]; exact hh_cap) = rest.headD 0 := by
          rw [← hnx]; exact (List.getD_eq_getElem _ _ _).symm
        have hA_hN : L.hNodeP + S.hNode.length < 2 ^ w := by
          rw [hV.len_hNode]; exact hAd.hNodeP
        have hA_hO : L.hOppP + S.hOpp.length < 2 ^ w := by rw [hV.len_hOpp]; exact hAd.hOppP
        have hA_hE : L.hEdgeP + S.hEdge.length < 2 ^ w := by
          rw [hV.len_hEdge]; exact hAd.hEdgeP
        have hA_hX : L.hNextP + S.hNext.length < 2 ^ w := by
          rw [hV.len_hNext]; exact hAd.hNextP
        have hA_rq : qP + rq.length < 2 ^ w := by rw [hI.len]; exact hqP
        have hh_e : (h :: rest).headD 0 < S.hEdge.length := by
          simp only [List.headD_cons]; rw [hV.len_hEdge]; exact hh_cap
        have hh_x : h < S.hNext.length := by rw [hV.len_hNext]; exact hh_cap
        have hh_o : h < S.hOpp.length := by rw [hV.len_hOpp]; exact hh_cap
        have hho_n : S.hOpp.getD h 0 < S.hNode.length := by rw [hV.len_hNode]; wr_omega
        sep_apply (bfsAssn_unfold L S)
        sep_step; simp only [List.headD_cons] at *; rw [he_g] at *
        sep_step -- if te == px
        · -- The parent edge of `x = q[qHead]`: nothing is added.
          subst hte
          have hI' := bfsInner_skip hI (by rwa [hxq])
          rw [hnx] at hI'
          sep_step; sep_step; rw [hn_g] at *
          sep_apply (bfsAssn_unfold L S).symm
          sep_exists (done ++ [h], rest, rTail, rq, S.hEdge.getD h 0, rho, ry)
        · -- A child `y` of `x`: it is added at the end of the queue.
          subst hte
          have hne : S.hEdge.getD h 0 ≠ S.nParEdge.getD (q.getD qHead 0) 0 := by assumption
          obtain ⟨htl, hyc, hI'⟩ := bfsInner_push hV hI (by rw [hxq]; exact hne)
          rw [hnx] at hI'
          have hy_W : S.hNode.getD (S.hOpp.getD h 0) 0 < 2 ^ w := by
            have := hAd.nParEdgeP; wr_omega
          have htl_W : rTail + 1 < 2 ^ w := by wr_omega
          have htl_q : rTail < rq.length := by rw [hI.len]; exact htl
          have htk' : (rq.set rTail (S.hNode.getD (S.hOpp.getD h 0) 0)).take (qHead + 1) =
              q.take (qHead + 1) := by
            rw [← htk, List.take_set_of_le (by have := hI.hd_lt; wr_omega)]
          sep_step -- seq assoc
          sep_step; rw [ho_g] at *; try subst ho
          sep_step -- seq assoc
          sep_step; rw [hy_g] at *; try subst y
          sep_step; sep_step -- mem[qP + qTail] := y
          sep_step -- qTail := qTail + 1
          sep_step; rw [hn_g] at *
          sep_apply (bfsAssn_unfold L S).symm
          sep_exists (done ++ [h], rest, rTail + 1,
            rq.set rTail (S.hNode.getD (S.hOpp.getD h 0) 0), S.hEdge.getD h 0,
            S.hOpp.getD h 0, S.hNode.getD (S.hOpp.getD h 0) 0)
    · -- The entry of the inner loop.
      have h0 := bfsInner_init hV hinv hcond
      rw [hdll.1.head_eq] at h0
      exact h0
    · -- The credits at the exit of the inner loop.
      simp only [Expr.size]; rw [hinv_1_1]; wr_omega
    · -- The exit of the inner loop: the measure of the outer loop decreases.
      rw [hinv_1_1, hwork]; wr_omega
    · -- The exit of the inner loop gives the invariant of the outer loop.
      cases rem with
      | cons h rest =>
        have hpos := (hinv_1.sll.bounds h (List.mem_cons_self ..)).1
        simp only [List.headD_cons] at hcond_1; wr_omega
      | nil =>
        exact bfsInner_exit hV hinv_1
  · -- The exit of the outer loop.
    have hEq : qHead = qTail := by have := hinv.hd_le; wr_omega
    subst hEq
    sep_step -- return qTail
    all_goals first | exact hinv.tl_le | exact bfsInv_final hV hinv | exact hinv.len
  · -- The credits at the entry of the outer loop.
    simp only [List.take_zero]; wr_omega
  · -- The entry of the outer loop.
    exact bfsInv_init hV hq0

end SBDState

end MinorDecomp
