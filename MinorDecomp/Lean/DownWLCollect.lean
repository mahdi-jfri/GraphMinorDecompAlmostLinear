module

public import MinorDecomp.Lean.SmallAdhesionBfsMath
public import MinorDecomp.Lean.SBDContractHelpers
public import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# The hyperedges of a torso below its parent (Lemma 9.9)

In Case 3 of Lemma 9.9, the node `y` splits the hyperedges of `torso(y)` other than the one of
its parent edge. The store keeps these hyperedges in the arena: the half-edge `h` of `y` carries
the arena hyperedge `hTorsoE[h]`. The program `dwCollect` walks the half-edges of `y` once, and
writes `hTorsoE[h]` into a buffer for each half-edge `h` other than the parent edge of `y`. It
costs `O(deg(y))`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Walk the half-edges of `y`, and write the arena hyperedge of each one other than the parent
edge of `y` into the buffer at `aP`. Returns the number of hyperedges written. -/
wram_def dwCollect (nParP, nHeadP, hEdgeP, hNextP, hTorsoEP, y, aP) {
  pe := mem[nParP + y]
  h := mem[nHeadP + y]
  n := 0
  while 0 < h {
    te := mem[hEdgeP + h]
    if te == pe {
    } else {
      e := mem[hTorsoEP + h]
      mem[aP + n] := e
      n := n + 1
    }
    h := mem[hNextP + h]
  }
  return n
}

namespace SBDState

/-- The arena hyperedges of the half-edges in `hs` other than the parent edge of `y`. -/
@[expose] def dwSel (S : SBDState) (y : ℕ) (hs : List ℕ) : List ℕ :=
  (hs.filter fun h => S.hEdge.getD h 0 != S.nParEdge.getD y 0).map fun h => S.hTorsoE.getD h 0

/-- The arena hyperedges of `torso(y)` other than the one of the parent edge of `y`. -/
@[expose] def childArena (S : SBDState) (y : ℕ) : List ℕ := S.dwSel y (S.nodeHalfEdges y)

lemma dwSel_append_skip (S : SBDState) (y : ℕ) (hs : List ℕ) {h : ℕ}
    (hh : S.hEdge.getD h 0 = S.nParEdge.getD y 0) : S.dwSel y (hs ++ [h]) = S.dwSel y hs := by
  unfold dwSel
  rw [List.filter_append]
  simp only [List.filter_cons, List.filter_nil, hh, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, List.append_nil]

lemma dwSel_append_take (S : SBDState) (y : ℕ) (hs : List ℕ) {h : ℕ}
    (hh : S.hEdge.getD h 0 ≠ S.nParEdge.getD y 0) :
    S.dwSel y (hs ++ [h]) = S.dwSel y hs ++ [S.hTorsoE.getD h 0] := by
  unfold dwSel
  have hb : (S.hEdge.getD h 0 != S.nParEdge.getD y 0) = true := bne_iff_ne.mpr hh
  rw [List.filter_append, List.map_append]
  simp only [List.filter_cons, List.filter_nil, hb, ↓reduceIte, List.map_cons, List.map_nil]

lemma length_dwSel_le (S : SBDState) (y : ℕ) (hs : List ℕ) : (S.dwSel y hs).length ≤ hs.length := by
  unfold dwSel; rw [List.length_map]; exact List.length_filter_le _ _

/-- The arrays of `S` that `dwCollect` reads. -/
@[expose] def collectAssn (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead *
  Assn.list L.hEdgeP S.hEdge * Assn.list L.hNextP S.hNext * Assn.list L.hTorsoEP S.hTorsoE

lemma collectAssn_unfold (L : SBDLayout) (S : SBDState) :
    collectAssn L S =
      Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead *
      Assn.list L.hEdgeP S.hEdge * Assn.list L.hNextP S.hNext *
      Assn.list L.hTorsoEP S.hTorsoE := rfl

/-- The input of `dwCollect`: the store `S`, the node `y`, and the buffer `A0`. -/
structure DwCollectIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  y : ℕ
  A0 : List ℕ

/-- **The hyperedges below the parent.** `dwCollect` writes `childArena S y` at the start of the
buffer and returns its length. -/
@[expose] def dwCollectSpec (w : ℕ) : Spec DwCollectIn where
  pre := fun x args => ⨆ (aP : ℕ),
    ⌜args = [x.L.nParEdgeP, x.L.nEdgeHeadP, x.L.hEdgeP, x.L.hNextP, x.L.hTorsoEP, x.y, aP] ∧
      x.S.Valid x.G ∧ x.y < x.S.capN ∧ x.S.nActive.getD x.y 0 = 1 ∧
      (x.S.nodeHalfEdges x.y).length ≤ x.A0.length ∧ x.L.AddrsOk x.S w ∧
      aP + x.A0.length < 2 ^ w⌝ *
    Assn.list aP x.A0 * collectAssn x.L x.S
  post := fun x args r => ⨆ (aP : ℕ) (A : List ℕ),
    ⌜args = [x.L.nParEdgeP, x.L.nEdgeHeadP, x.L.hEdgeP, x.L.hNextP, x.L.hTorsoEP, x.y, aP] ∧
      r = (x.S.childArena x.y).length ∧ A.take r = x.S.childArena x.y ∧
      A.length = x.A0.length⌝ *
    Assn.list aP A * collectAssn x.L x.S

private lemma take_set_succ' {q : List ℕ} {n e : ℕ} (h : n < q.length) :
    (q.set n e).take (n + 1) = q.take n ++ [e] := by
  rw [List.take_add_one, List.getElem?_set_self h, Option.toList_some,
    List.take_set_of_le (le_refl n)]

set_option maxHeartbeats 1000000 in
theorem dwCollect_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some dwCollect) :
    Meets w p f ((dwCollectSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.y).length + 30) := by
  sep_enter ⟨G, L, S, y, A0⟩ with hV hyc hya hlenA hAd haP
  have hdll := hV.node_dll y hyc hya
  have hy_par : y < S.nParEdge.length := by rw [hV.len_nParEdge]; exact hyc
  have hy_nh : y < S.nEdgeHead.length := by rw [hV.len_nEdgeHead]; exact hyc
  have hpe_g : S.nParEdge[y]'hy_par = S.nParEdge.getD y 0 := (List.getD_eq_getElem _ _ _).symm
  have hnh_g : S.nEdgeHead[y]'hy_nh = (S.nodeHalfEdges y).headD 0 := by
    rw [← List.getD_eq_getElem, hdll.1.head_eq]
  have hA_par : L.nParEdgeP + S.nParEdge.length < 2 ^ w := by
    rw [hV.len_nParEdge]; exact hAd.nParEdgeP
  have hA_nh : L.nEdgeHeadP + S.nEdgeHead.length < 2 ^ w := by
    rw [hV.len_nEdgeHead]; exact hAd.nEdgeHeadP
  have hte_le := hV.teNext_le
  sep_apply (collectAssn_unfold L S)
  sep_step; rw [hpe_g] at *
  sep_step; rw [hnh_g] at *
  sep_apply (collectAssn_unfold L S).symm
  sep_step -- n := 0
  sep_while (fun (r : List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[L.nParEdgeP, L.nEdgeHeadP, L.hEdgeP, L.hNextP, L.hTorsoEP, y, aP,
        S.nParEdge.getD y 0, r.2.1.headD 0, (S.dwSel y r.1).length, r.2.2.2.1, r.2.2.2.2],
      r.1 ++ r.2.1 = S.nodeHalfEdges y ∧ ValidSLL (r.2.1.headD 0) S.hNext (2 * S.teNext) r.2.1 ∧
        r.2.2.1.take (S.dwSel y r.1).length = S.dwSel y r.1 ∧ r.2.2.1.length = A0.length,
      50 * r.2.1.length + 10,
      [Assn.list aP r.2.2.1, collectAssn L S]⟩ : SInv))
    (fun r => r.2.1.length)
    from ([], S.nodeHalfEdges y, A0, 0, 0)
    with ⟨done, rem, A, ote, oe⟩
  · -- The body: the half-edge `h`.
    cases rem with
    | nil => simp at hcond
    | cons h rest =>
      have hsplit := hinv
      have hsll := hinv_1
      have hsel := hinv_2
      have hlenA' := hinv_3
      have hh_in : h ∈ S.nodeHalfEdges y := by rw [← hsplit]; simp
      have hh_b := hsll.bounds h (List.mem_cons_self ..)
      have hh_cap : h < 2 * S.capTE := by wr_omega
      have hnx : S.hNext.getD h 0 = rest.headD 0 := hsll.tail.head_eq
      have hsll' : ValidSLL (rest.headD 0) S.hNext (2 * S.teNext) rest := by
        have := hsll.tail; rwa [hnx] at this
      have he_g : S.hEdge[h]'(by rw [hV.len_hEdge]; exact hh_cap) = S.hEdge.getD h 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have ht_g : S.hTorsoE[h]'(by rw [hV.len_hTorsoE]; exact hh_cap) = S.hTorsoE.getD h 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have hn_g : S.hNext[h]'(by rw [hV.len_hNext]; exact hh_cap) = rest.headD 0 := by
        rw [← hnx]; exact (List.getD_eq_getElem _ _ _).symm
      have hA_hE : L.hEdgeP + S.hEdge.length < 2 ^ w := by
        rw [hV.len_hEdge]; exact hAd.hEdgeP
      have hA_hX : L.hNextP + S.hNext.length < 2 ^ w := by
        rw [hV.len_hNext]; exact hAd.hNextP
      have hA_hT : L.hTorsoEP + S.hTorsoE.length < 2 ^ w := by
        rw [hV.len_hTorsoE]; exact hAd.hTorsoEP
      have hh_e : (h :: rest).headD 0 < S.hEdge.length := by
        simp only [List.headD_cons]; rw [hV.len_hEdge]; exact hh_cap
      have hh_x : h < S.hNext.length := by rw [hV.len_hNext]; exact hh_cap
      have hh_t : h < S.hTorsoE.length := by rw [hV.len_hTorsoE]; exact hh_cap
      have hdone_len : done.length + (rest.length + 1) = (S.nodeHalfEdges y).length := by
        rw [← hsplit]; simp
      have hsel_le := S.length_dwSel_le y done
      have hn_lt : (S.dwSel y done).length < A.length := by wr_omega
      have hsplit' : (done ++ [h]) ++ rest = S.nodeHalfEdges y := by rw [← hsplit]; simp
      sep_apply (collectAssn_unfold L S)
      sep_step; simp only [List.headD_cons] at *; rw [he_g] at *
      sep_step -- if te == pe
      · -- The parent edge of `y`: nothing is written.
        subst hte
        have hskip := S.dwSel_append_skip y done (by assumption)
        sep_step; sep_step; rw [hn_g] at *
        sep_apply (collectAssn_unfold L S).symm
        sep_exists (done ++ [h], rest, A, S.hEdge.getD h 0, oe)
        all_goals first
          | rw [hskip]
          | exact hsplit'
          | exact hsll'
          | (rw [hskip]; exact hsel)
          | exact hlenA'
          | wr_omega
      · -- Another half-edge: its arena hyperedge is written.
        subst hte
        have hne : S.hEdge.getD h 0 ≠ S.nParEdge.getD y 0 := by assumption
        have htake := S.dwSel_append_take y done hne
        have hA_aP : aP + A.length < 2 ^ w := by rw [hlenA']; exact haP
        have hn_W : (S.dwSel y done).length + 1 < 2 ^ w := by wr_omega
        have hset : (A.set (S.dwSel y done).length (S.hTorsoE.getD h 0)).take
            (S.dwSel y done).length.succ = S.dwSel y (done ++ [h]) := by
          rw [Nat.succ_eq_add_one, take_set_succ' hn_lt, hsel, htake]
        have hlen_sel : (S.dwSel y (done ++ [h])).length = (S.dwSel y done).length + 1 := by
          rw [htake, List.length_append, List.length_singleton]
        sep_step; sep_step; rw [ht_g] at *; try subst e
        sep_step
        sep_step -- mem[aP + n] := e
        sep_step -- n := n + 1
        sep_step; rw [hn_g] at *
        sep_apply (collectAssn_unfold L S).symm
        sep_exists (done ++ [h], rest,
          A.set (S.dwSel y done).length (S.hTorsoE.getD h 0), S.hEdge.getD h 0,
          S.hTorsoE.getD h 0)
        all_goals first
          | exact hsplit'
          | exact hsll'
          | (rw [hlen_sel]; exact hset)
          | (rw [List.length_set]; exact hlenA')
          | wr_omega
  · -- The exit.
    cases rem with
    | cons h rest =>
      have hpos := (hinv_1.bounds h (List.mem_cons_self ..)).1
      simp only [List.headD_cons] at hcond; wr_omega
    | nil =>
      have hdone : done = S.nodeHalfEdges y := by simpa using hinv
      subst hdone
      sep_step -- return n
      all_goals first | rfl | exact hinv_2 | exact hinv_3 | wr_omega
  all_goals first
    | wr_omega
    | rfl
    | (simp [dwSel]; done)
    | (have h1 := hdll.1.toValidSLL; rwa [hdll.1.head_eq] at h1)

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- **The hyperedges below the parent.** For an internal node `y` other than the root, the list
`childArena S y` has no repeats, and its hyperedges are those of `torso(y)` other than the
hyperedge `hTorsoE[hp]` of the parent half-edge `hp` of `y`. That hyperedge stands for the
parent of `y`, and the list has one hyperedge fewer than `y` has half-edges. -/
theorem Valid.childArena_facts (hV : S.Valid G) (y : S.ActiveNode) (hy : y.1 ≠ S.root)
    (ht : 2 ≤ S.activeTree.degree y) :
    ∃ hp ∈ S.nodeHalfEdges y.1, S.hEdge.getD hp 0 = S.nParEdge.getD y.1 0 ∧
      (S.childArena y.1).Nodup ∧
      (S.childArena y.1).toFinset = S.torsoEdgeSet y.1 \ {S.hTorsoE.getD hp 0} ∧
      S.hTorsoE.getD hp 0 ∈ S.torsoEdgeSet y.1 ∧
      (arenaEdgeNbr hV y ht (S.hTorsoE.getD hp 0)).1 = S.parNode y.1 ∧
      (S.childArena y.1).length + 1 = (S.nodeHalfEdges y.1).length := by
  classical
  obtain ⟨p, hp_eq, -, -, hte, hends⟩ := hV.parNode_spec y hy
  wr_set te := S.nParEdge.getD y.1 0
  have hv := hV.te_valid te hte
  have hmem := (hV.node_dll y.1 y.2.1 y.2.2).2.2.1
  have hdll := (hV.node_dll y.1 y.2.1 y.2.2).1
  -- The parent half-edge `hp` of `y` and its opposite half-edge, at `p`.
  obtain ⟨hpv, hpo, hp_y, hpo_p, hopp, hpo_eq⟩ : ∃ hp ho : ℕ, S.hNode.getD hp 0 = y.1 ∧
      S.hNode.getD ho 0 = p.1 ∧ S.hOpp.getD hp 0 = ho ∧
      (hp = 2 * te ∨ hp = 2 * te + 1) := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨2 * te, 2 * te + 1, h0, h1, hv.2.2.2.2.2.1, Or.inl rfl⟩
    · exact ⟨2 * te + 1, 2 * te, h1, h0, hv.2.2.2.2.2.2.1, Or.inr rfl⟩
  have hp_edge : S.hEdge.getD hpv 0 = te := by
    rcases hpo_eq with rfl | rfl
    exacts [hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2]
  have hp_in : hpv ∈ S.nodeHalfEdges y.1 :=
    (hmem hpv).mpr ⟨⟨by rw [hp_edge]; exact hte, by rw [hp_edge]; exact hpo_eq⟩, hp_y⟩
  -- `hp` is the only half-edge of `y` on the edge `te`.
  have huniq : ∀ h ∈ S.nodeHalfEdges y.1, S.hEdge.getD h 0 = te → h = hpv := by
    intro h hh he
    obtain ⟨⟨-, hor⟩, hy'⟩ := (hmem h).mp hh
    rw [he] at hor
    have hne := hv.2.2.2.2.1
    rcases hor with rfl | rfl <;> rcases hpo_eq with rfl | rfl
    · rfl
    · exact absurd (hy'.trans hp_y.symm) hne
    · exact absurd (hp_y.trans hy'.symm) hne
    · rfl
  have hnd := hdll.nodup
  have hfilter : (S.nodeHalfEdges y.1).filter (fun h => S.hEdge.getD h 0 != te) =
      (S.nodeHalfEdges y.1).erase hpv := by
    rw [List.Nodup.erase_eq_filter hnd]
    apply List.filter_congr
    intro h hh
    by_cases he : S.hEdge.getD h 0 = te
    · have := huniq h hh he
      subst this
      simp only [he, bne_self_eq_false]
    · have hne : h ≠ hpv := fun e => he (e ▸ hp_edge)
      rw [bne_iff_ne.mpr he, bne_iff_ne.mpr hne]
  have hca : S.childArena y.1 = ((S.nodeHalfEdges y.1).erase hpv).map
      (fun h => S.hTorsoE.getD h 0) := by
    unfold childArena dwSel; rw [hfilter]
  have hinj : ∀ h₁ ∈ S.nodeHalfEdges y.1, ∀ h₂ ∈ S.nodeHalfEdges y.1,
      S.hTorsoE.getD h₁ 0 = S.hTorsoE.getD h₂ 0 → h₁ = h₂ := by
    intro h₁ hh₁ h₂ hh₂ heq
    have e₁ := (hV.arena_edge_of_half y ht h₁ hh₁).2.1
    have e₂ := (hV.arena_edge_of_half y ht h₂ hh₂).2.1
    rw [← e₁, ← e₂, heq]
  have hmapnd : ((S.nodeHalfEdges y.1).map (fun h => S.hTorsoE.getD h 0)).Nodup :=
    (List.nodup_map_iff_inj_on hnd).mpr hinj
  refine ⟨hpv, hp_in, hp_edge, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hca]
    exact (List.nodup_map_iff_inj_on (hnd.erase hpv)).mpr fun h₁ hh₁ h₂ hh₂ =>
      hinj h₁ (List.mem_of_mem_erase hh₁) h₂ (List.mem_of_mem_erase hh₂)
  · rw [hca]
    ext e
    simp only [List.mem_toFinset, List.mem_map, torsoEdgeSet, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hhy := List.mem_of_mem_erase hh
      refine ⟨⟨h, hhy, rfl⟩, fun heq => ?_⟩
      have := hinj h hhy hpv hp_in heq
      subst this
      exact (List.Nodup.not_mem_erase hnd) hh
    · rintro ⟨⟨h, hh, rfl⟩, hne⟩
      have hne' : h ≠ hpv := fun e => hne (e ▸ rfl)
      exact ⟨h, (List.mem_erase_of_ne hne').mpr hh, rfl⟩
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨hpv, hp_in, rfl⟩)
  · have hmemT : S.hTorsoE.getD hpv 0 ∈ S.torsoEdgeSet y.1 :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨hpv, hp_in, rfl⟩)
    rw [arenaEdgeNbr_val hV ht hmemT, (hV.arena_edge_of_half y ht hpv hp_in).2.1, hopp,
      hpo_p, hp_eq]
  · rw [hca, List.length_map, List.length_erase_of_mem hp_in]
    have := List.length_pos_of_mem hp_in
    wr_omega


end SBDState

end MinorDecomp
