module

public import MinorDecomp.Lean.UpWLStepMath
public import MinorDecomp.Lean.UpWLLemma101
public import MinorDecomp.Lean.LocalChipLeaf
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of Main Lemma 4.4 from the output of Lemma 10.1

In Case 2 of the loop the node `t` has its parent `p` in `P`, and `p` has
a large torso. The loop calls Lemma 10.1 on `torso(p)` with `A = {e_t}`, where `e_t` is the
hyperedge of `torso(p)` toward `t`. This file turns the output of Lemma 10.1 into a step of the
loop (`UpStepOk`), in each of its three cases.

* `parHalf`: the half-edge of the parent edge of `t` at the parent. Its hyperedge in the arena is
  `e_t` (`Valid.parHalf_edge`).
* Case 2.1, no parts (`UpLoopInv.kp_insert_ok`): the last class `E(torso(p)) \ {e_t}` is
  `k`-well-linked, so `t` joins `P`.
* Case 2.2, some parts (`UpLoopInv.kp_parts_ok`): the parts and the hyperedge `e_t` go to the
  implicit split of Lemma 8.4, with the ends `0, 1, pwEnds 1 Es` of the parts `[e_t], Es`. The
  facts that its pre asks about the parts are in `Valid.kp_part_pre`.
* Case 2.3, a violator: `UpLoopInv.chip_ok` of `UpWLStepMath.lean`.
-/

public section

namespace MinorDecomp

namespace SBDState

open Finset DownWL

variable {G : HGraph ℕ ℕ} {S S' S0 : SBDState} {k s : ℕ} {q : List ℕ} {i : ℕ} {ps : List ℕ}

/-- The half-edge of the parent edge `te` of `t` at the other end: `2 te + 1` when `t` is at
`2 te`, and `2 te` otherwise. -/
@[expose] def parHalf (S : SBDState) (t : ℕ) : ℕ :=
  if S.hNode.getD (2 * S.nParEdge.getD t 0) 0 = t then 2 * S.nParEdge.getD t 0 + 1
  else 2 * S.nParEdge.getD t 0

/-- The half-edge `parHalf t` is an active half-edge at the parent of `t`, and its opposite
half-edge is at `t`. -/
theorem Valid.parHalf_spec (hV : S.Valid G) (tN : S.ActiveNode) (htr : tN.1 ≠ S.root) :
    S.hNode.getD (S.parHalf tN.1) 0 = S.parNode tN.1 ∧
      S.hNode.getD (S.hOpp.getD (S.parHalf tN.1) 0) 0 = tN.1 ∧ S.isActiveH (S.parHalf tN.1) := by
  obtain ⟨p, -, -, -, hte, hends⟩ := hV.parNode_spec tN htr
  wr_set te := S.nParEdge.getD tN.1 0 with hte_def
  obtain ⟨-, -, -, -, hne, ho0, ho1, he0, he1⟩ := hV.te_valid te hte
  unfold parHalf SBDState.parNode SBDState.otherEnd
  rw [← hte_def]
  rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [ite_eq_left h0, ite_eq_left h0, ho1, h0]
    exact ⟨rfl, rfl, by unfold isActiveH; rw [he1]; exact ⟨hte, Or.inr rfl⟩⟩
  · have hn : S.hNode.getD (2 * te) 0 ≠ tN.1 := by
      rw [h0]; intro h; rw [← h] at h1; exact hne (h0.trans h1.symm)
    rw [ite_eq_right hn, ite_eq_right hn, ho0, h1]
    exact ⟨rfl, rfl, by unfold isActiveH; rw [he0]; exact ⟨hte, Or.inl rfl⟩⟩

/-- **The hyperedge `e_t`.** The hyperedge of the arena at the half-edge `parHalf t` is a
hyperedge of `torso(p)` for the parent `p` of `t`, and its neighbor is `t`. -/
theorem Valid.parHalf_edge (hV : S.Valid G) (tN pN : S.ActiveNode) (htr : tN.1 ≠ S.root)
    (hpar : S.parNode tN.1 = pN.1) (hpd : 2 ≤ S.activeTree.degree pN) :
    S.parHalf tN.1 ∈ S.nodeHalfEdges pN.1 ∧
      S.hTorsoE.getD (S.parHalf tN.1) 0 ∈ S.torsoEdgeSet pN.1 ∧
      arenaEdgeNbr hV pN hpd (S.hTorsoE.getD (S.parHalf tN.1) 0) = tN := by
  obtain ⟨hn, ho, ha⟩ := hV.parHalf_spec tN htr
  have hmem : S.parHalf tN.1 ∈ S.nodeHalfEdges pN.1 :=
    ((hV.node_dll pN.1 pN.2.1 pN.2.2).2.2.1 _).mpr ⟨ha, hn.trans hpar⟩
  have hT : S.hTorsoE.getD (S.parHalf tN.1) 0 ∈ S.torsoEdgeSet pN.1 := by
    unfold torsoEdgeSet
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  refine ⟨hmem, hT, Subtype.ext ?_⟩
  rw [arenaEdgeNbr_val hV hpd hT, (hV.arena_edge_of_half pN hpd _ hmem).2.1, ho]

/-- The size of the torso of an internal node is at most `3 (a + 1) |E(G)|`, when the adhesions
have size at most `a`. -/
lemma ValidAdh.nSize_le (hVA : S.ValidAdh G) {x : ℕ} (hx : x < S.capN)
    (hxa : S.nActive.getD x 0 = 1) (hx0 : S.nIsLeaf.getD x 0 = 0) {a : ℕ}
    (ha : hVA.1.toSBD.adhSize ≤ a) : S.nSize.getD x 0 ≤ 3 * (a + 1) * G.edges.card := by
  have h : saF S x = S.nSize.getD x 0 := by unfold saF; simp only [hx0, ↓reduceIte]
  have h1 : saF S x ≤ ∑ u ∈ S.activeSet, saF S u :=
    single_le_sum (f := saF S) (fun _ _ => Nat.zero_le _) (mem_activeSet.mpr ⟨hx, hxa⟩)
  have h2 := hVA.sum_saF_le
  have h3 : 3 * (hVA.1.toSBD.adhSize + 1) * G.edges.card ≤ 3 * (a + 1) * G.edges.card := by
    gcongr
  wr_omega

/-! ## Case 2.1 -/

/-- **Case 2.1 from Lemma 10.1.** When Lemma 10.1 finds no parts, its last class
`E(torso(p)) \ {e_t}` is `k`-well-linked in the arena, and `t` joins `P`. -/
theorem UpLoopInv.kp_insert_ok (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1)
    (hkwl : S.hg.toHGraph.IsKWellLinked k
      (kpLast S.hg.toHGraph (kpR S.eToH S.hNode pN.1) [S.hTorsoE.getD (S.parHalf tN.1) 0] [])) :
    UpStepOk G k s S0 q i S ps S (ps.set tN.1 1) 0 := by
  have hV := hJ.va.1
  have hp : pN.1 ∈ upP S0 S ps := hpar ▸ hJ.par_mem hq htq ht htP
  have hpd := hJ.inv.int pN hp
  have htr : tN.1 ≠ S.root := fun h => htP (h ▸ hJ.inv.root)
  obtain ⟨-, hT, hN⟩ := hV.parHalf_edge tN pN htr hpar hpd
  have hpt : S.activeTree.Adj pN tN := hN ▸ arenaEdgeNbr_adj hV hpd hT
  have hk : S.hg.toHGraph.IsKWellLinked k
      (S.torsoEdgeSet pN.1 \ {S.hTorsoE.getD (S.parHalf tN.1) 0}) := by
    have he : kpLast S.hg.toHGraph (kpR S.eToH S.hNode pN.1)
        [S.hTorsoE.getD (S.parHalf tN.1) 0] [] =
        S.torsoEdgeSet pN.1 \ {S.hTorsoE.getD (S.parHalf tN.1) 0} := by
      unfold kpLast
      rw [hV.edgesIn_kpR_eq pN hpd]
      congr 1
    rw [← he]; exact hkwl
  exact hJ.insert_ok hq htq ht htP hpar (hJ.inv.kwl_side_of_arena hp hpd hpt hT hN hk)

/-! ## Case 2.2 -/

/-- The ends of the parts `[e_t], Es` in the form of the pre of Lemma 8.4. -/
lemma pwEnds_et (e : ℕ) (Es : List (List ℕ)) :
    0 :: pwEnds 0 ([e] :: Es) = 0 :: 1 :: pwEnds 1 Es := by
  simp

/-- **The pre of Lemma 8.4 from Lemma 10.1.** For the parts `Es` of Lemma 10.1 on `torso(p)` with
`A = {e_t}`, the hyperedges `e_t :: Es.flatten` with the ends `0, 1, pwEnds 1 Es` are a valid
partition into `|Es| + 1` non-empty parts of distinct hyperedges of `torso(p)`, and they miss a
hyperedge of `torso(p)` (the last class is not empty). -/
theorem Valid.kp_part_pre (hV : S.Valid G) (pN : S.ActiveNode) (hpd : 2 ≤ S.activeTree.degree pN)
    {e : ℕ} (he : e ∈ S.torsoEdgeSet pN.1) {s' M' : ℕ} {Es : List (List ℕ)}
    (hK : KpInv S.hg.toHGraph (kpR S.eToH S.hNode pN.1) s' k M' [e] Es) :
    ValidCSROff (0 :: 1 :: pwEnds 1 Es) (e :: Es.flatten) (Es.length + 1) ∧
      (e :: Es.flatten).Nodup ∧ (∀ x ∈ e :: Es.flatten, x ∈ S.torsoEdgeSet pN.1) ∧
      (∀ j < Es.length + 1,
        1 ≤ (csrSlice (0 :: 1 :: pwEnds 1 Es) (e :: Es.flatten) j).length) ∧
      (e :: Es.flatten).length < S.nDeg.getD pN.1 0 := by
  classical
  have hR := hV.edgesIn_kpR_eq pN hpd
  have hD : ([e] :: Es).flatten = e :: Es.flatten := rfl
  have hnd : (e :: Es.flatten).Nodup := hK.nodup
  have hsub : ∀ x ∈ e :: Es.flatten, x ∈ S.torsoEdgeSet pN.1 := by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact he
    · rw [← hR]; exact hK.sub x h
  refine ⟨?_, hnd, hsub, ?_, ?_⟩
  · have := validCSROff_pwEnds ([e] :: Es)
    rwa [pwEnds_et, hD, List.length_cons] at this
  · intro j hj
    have := csrSlice_pwEnds ([e] :: Es) (i := j) (by simpa using hj)
    rw [pwEnds_et, hD] at this
    rw [this]
    rcases j with _ | j
    · simp
    · have hj' : j < Es.length := by wr_omega
      simp only [List.getD_cons_succ, List.getD_eq_getElem _ _ hj']
      have hne := hK.ne _ (List.getElem_mem hj')
      exact List.length_pos_iff.mpr hne
  · obtain ⟨x, hx⟩ := hK.last_ne
    unfold kpLast at hx
    rw [hR, Finset.mem_sdiff] at hx
    have hss : (e :: Es.flatten).toFinset ⊂ S.torsoEdgeSet pN.1 := by
      refine Finset.ssubset_iff_of_subset (fun y hy => hsub y (List.mem_toFinset.mp hy)) |>.mpr
        ⟨x, hx.1, ?_⟩
      have := hx.2
      simpa using this
    have h1 := Finset.card_lt_card hss
    rw [List.toFinset_card_of_nodup hnd] at h1
    have h2 : (S.torsoEdgeSet pN.1).card ≤ S.nDeg.getD pN.1 0 := by
      unfold torsoEdgeSet
      rw [← (hV.node_dll pN.1 pN.2.1 pN.2.2).2.1]
      exact (List.toFinset_card_le _).trans (List.length_map _).le
    wr_omega

/-- **Case 2.2 from Lemma 10.1.** For the parts `Es` of Lemma 10.1 on `torso(p)` with `A = {e_t}`
(at least one part, and fewer than `nDeg[p] - 2` of them), the result of the implicit split of
Lemma 8.4 on the hyperedges `e_t :: Es.flatten` with the ends `0, 1, pwEnds 1 Es` is a step. -/
theorem UpLoopInv.kp_parts_ok (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1) {e : ℕ}
    (he : e = S.hTorsoE.getD (S.parHalf tN.1) 0) {s' M' : ℕ} {Es : List (List ℕ)}
    (hK : KpInv S.hg.toHGraph (kpR S.eToH S.hNode pN.1) s' k M' [e] Es)
    (hEs : ∀ E ∈ Es, S.hg.toHGraph.IsKWellLinked k E.toFinset)
    (hL : S.hg.toHGraph.IsKWellLinked k (kpLast S.hg.toHGraph (kpR S.eToH S.hNode pN.1) [e] Es))
    (hdeg : Es.length + 3 ≤ S.nDeg.getD pN.1 0)
    (hst : (S.nDeg.getD pN.1 0 - (e :: Es.flatten).length = 1 ∧
        SplitChain G S pN.1 (csrBigParts (0 :: 1 :: pwEnds 1 Es) (e :: Es.flatten)
          (Es.length + 1)) S') ∨
      ∃ (S1 : SBDState) (mapOut1 : List ℕ),
        IsSplitState S S1 pN.1 (e :: Es.flatten) mapOut1 ∧ S1.ValidAdh G ∧
        (e :: Es.flatten).length ≤ mapOut1.length ∧
        SplitChain G S1 S.nodeNext
          (csrBigParts (0 :: 1 :: pwEnds 1 Es) (mapOut1.take (e :: Es.flatten).length)
            (Es.length + 1)) S')
    (hVA' : S'.ValidAdh G) : UpStepOk G k s S0 q i S ps S' ps 0 := by
  classical
  have hV := hJ.va.1
  have hp : pN.1 ∈ upP S0 S ps := hpar ▸ hJ.par_mem hq htq ht htP
  have hpd := hJ.inv.int pN hp
  have htr : tN.1 ≠ S.root := fun h => htP (h ▸ hJ.inv.root)
  obtain ⟨-, hT, hN⟩ := hV.parHalf_edge tN pN htr hpar hpd
  rw [← he] at hT hN
  have hQ := kpParts_of_kpInv hV pN hpd hK hEs hL (Finset.nodup_toList _)
    (Finset.toList_toFinset _)
  have hcsr : csrBigParts (0 :: 1 :: pwEnds 1 Es) (e :: Es.flatten) (Es.length + 1) =
      Es.filter fun C => 2 ≤ C.length := by
    have := csrBigParts_pwEnds ([e] :: Es)
    rw [pwEnds_et] at this
    rw [show e :: Es.flatten = ([e] :: Es).flatten from rfl,
      show Es.length + 1 = ([e] :: Es).length from rfl, this, List.filter_cons]
    simp
  have hne1 : S.nDeg.getD pN.1 0 - (e :: Es.flatten).length = 1 →
      Es.filter (fun C => 2 ≤ C.length) ≠ [] := by
    intro h1
    apply filter_two_le_ne_nil
    simp only [List.length_cons] at h1
    wr_omega
  exact hJ.case22_ok hq htq ht htP hpar hpd hT hN hQ hcsr hne1 hst hVA'

end SBDState

end MinorDecomp
