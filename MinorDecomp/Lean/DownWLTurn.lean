module

public import MinorDecomp.Lean.DownWLSplitOut
public import MinorDecomp.Lean.DownWLKidsInv
public import MinorDecomp.Lean.SmallAdhesionLoopInv
import MinorDecomp.Lean.DownWLSplitMath
import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Lean.SmallAdhesionCost
import MinorDecomp.Lean.SBDReplaceMath
import MinorDecomp.Wram.FastArithHook

/-!
# The budget of one turn of the loop of Lemma 9.9

The loop of Lemma 9.9 takes the nodes in the reverse of a top-down order. When the turn of a
node `y` comes, its torso is as at the start, and its children in `P_s` have at most
`2^{2k} + 1` hyperedges each, of at most `2k` vertices. So all sizes in the turn are at most
`dwE k s`, with `s` the size of the torso of `y` at the start (`dwE`), and the turn costs at
most `dwStepCost k s`. This is the potential `Φ` of the paper in this order: a node not reached
yet has weight `dwStepCost k s`, which is `2^{O(k)} (s + 1)`.

The same budget bounds the growth of the arrays of the store in the turn (`DwRes`), so one
bound `M` on the budget of all turns gives the room that the loop needs (`DwCtx`).
-/

public section

namespace MinorDecomp

open DownWL

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-! ## The budget -/

/-- A bound on the sizes in the turn of a node whose torso has size `s` at the start: the size of
the torso after Case 2, its number of hyperedges, and the total size of the torsos contracted in
Case 2. -/
@[expose] def dwE (k s : ℕ) : ℕ := s * ((2 * k + 1) * (2 ^ (2 * k) + 1) + 1)

/-- **The budget of a turn**, for a node whose torso has size `s` at the start. It pays for
Cases 2 and 3 of Lemma 9.9, and for the work areas of Lemma 9.6. -/
@[expose] def dwStepCost (k s : ℕ) : ℕ :=
  dwSplitCost (2 * k) (2 * k) (dwE k s) (dwE k s) +
    2 * 2 ^ (2 * k) * pwBlk (2 * k * dwE k s) (2 * k * dwE k s * (2 * k)) + 2200 * dwE k s + 400

/-- The budget of the turns of the nodes in `l`. -/
@[expose] def dwSum (S0 : SBDState) (k : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun y => dwStepCost k (saF S0 y)).sum

lemma le_dwE (k s : ℕ) : s ≤ dwE k s := by
  unfold dwE; exact Nat.le_mul_of_pos_right _ (by wr_omega)

lemma dwSplitCost_mono {β β' r r' n n' e e' : ℕ} (hb : β ≤ β') (hr : r ≤ r') (hn : n ≤ n')
    (he : e ≤ e') : dwSplitCost β r n e ≤ dwSplitCost β' r' n' e' := by
  unfold dwSplitCost pwPartCost pwTestCost pwWlBound
  gcongr <;> wr_omega

/-- The sizes of the work areas of Lemma 9.6 in a turn fit in the budget. -/
lemma tank_le_dwStepCost (k s : ℕ) :
    2 * 2 ^ (2 * k) * pwBlk (2 * k * dwE k s) (2 * k * dwE k s * (2 * k)) ≤ dwStepCost k s := by
  unfold dwStepCost; wr_omega

lemma dwE_le_dwStepCost (k s : ℕ) : 2200 * dwE k s + 400 ≤ dwStepCost k s := by
  unfold dwStepCost; wr_omega

lemma dwSum_cons (S0 : SBDState) (k y : ℕ) (l : List ℕ) :
    dwSum S0 k (y :: l) = dwStepCost k (saF S0 y) + dwSum S0 k l := by
  simp [dwSum]

lemma dwSum_drop (S0 : SBDState) (k : ℕ) {q : List ℕ} {i : ℕ} (hi : i < q.length) :
    dwSum S0 k (q.drop i) = dwStepCost k (saF S0 (q.getD i 0)) + dwSum S0 k (q.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi, dwSum_cons]

lemma dwSum_take (S0 : SBDState) (k : ℕ) {q : List ℕ} {i : ℕ} (hi : i < q.length) :
    dwSum S0 k (q.take (i + 1)) = dwSum S0 k (q.take i) + dwStepCost k (saF S0 (q.getD i 0)) := by
  unfold dwSum
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

lemma dwSum_take_add_drop (S0 : SBDState) (k : ℕ) (q : List ℕ) (i : ℕ) :
    dwSum S0 k (q.take i) + dwSum S0 k (q.drop i) = dwSum S0 k q := by
  unfold dwSum
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

/-! ## Sizes in a turn -/

/-- The torso of an internal node of a superbranch decomposition has size at most
`(adhsize + 1)` times its degree. -/
lemma _root_.MinorDecomp.SuperbranchDecomp.torso_size_le_deg {H : HGraph ℕ ℕ}
    (𝒯 : SuperbranchDecomp H) (t : 𝒯.ι) :
    (𝒯.torso t).size ≤ (𝒯.adhSize + 1) * 𝒯.tree.degree t := by
  unfold HGraph.size SuperbranchDecomp.torso
  dsimp only
  have hcard : (𝒯.tree.neighborFinset t).card = 𝒯.tree.degree t :=
    SimpleGraph.card_neighborFinset_eq_degree (G := 𝒯.tree) (v := t)
  have hsum : (𝒯.tree.neighborFinset t).sum (fun s => (𝒯.adh s t).card) ≤
      (𝒯.tree.neighborFinset t).sum (fun _ => 𝒯.adhSize) :=
    Finset.sum_le_sum fun s hs => 𝒯.card_adh_le_adhSize (𝒯.mem_nbr.mp hs).symm
  rw [Finset.sum_const, smul_eq_mul, hcard] at hsum
  rw [hcard]
  calc 𝒯.tree.degree t + (𝒯.tree.neighborFinset t).sum (fun s => (𝒯.adh s t).card)
      ≤ 𝒯.tree.degree t + 𝒯.tree.degree t * 𝒯.adhSize := Nat.add_le_add_left hsum _
    _ = (𝒯.adhSize + 1) * 𝒯.tree.degree t := by ring

/-- The torso of an internal node has size at most `(a + 1)` times its degree, when the
adhesions have size at most `a`. -/
lemma nSize_le_deg (hVA : S.ValidAdh G) (x : S.ActiveNode) (hx : S.nIsLeaf.getD x.1 0 = 0)
    {a : ℕ} (ha : hVA.1.toSBD.adhSize ≤ a) :
    S.nSize.getD x.1 0 ≤ (a + 1) * S.nDeg.getD x.1 0 := by
  have hV := hVA.1
  have h2 : 2 ≤ S.activeTree.degree x := hV.two_le_degree' x hx
  rw [hVA.nSize_eq_torso_size h2, sbd_node_deg_eq hV x]
  exact (hV.toSBD.torso_size_le_deg x).trans (Nat.mul_le_mul_right _ (by wr_omega))

/-- The degree of an internal node is at most the size of its torso. -/
lemma nDeg_le_nSize (hV : S.Valid G) (x : S.ActiveNode) (hx : S.nIsLeaf.getD x.1 0 = 0) :
    S.nDeg.getD x.1 0 ≤ S.nSize.getD x.1 0 := by
  rw [hV.node_size_eq x (hV.two_le_degree' x hx)]; wr_omega

/-- The hyperedges of the torso of `y` below its parent have at most `‖torso(y)‖` incidences. -/
lemma lsSumInc_childArena_le (hV : S.Valid G) (y : S.ActiveNode) (hy : S.nIsLeaf.getD y.1 0 = 0) :
    lsSumInc S.hg.toHGraph (S.childArena y.1) ≤ S.nSize.getD y.1 0 := by
  have h2 := hV.two_le_degree' y hy
  rw [hV.node_size_eq y h2]
  unfold childArena dwSel lsSumInc
  rw [List.map_map]
  have hcongr : ∀ h ∈ (S.nodeHalfEdges y.1).filter
      (fun h => S.hEdge.getD h 0 != S.nParEdge.getD y.1 0),
      ((fun e => (S.hg.toHGraph.inc e).card) ∘ fun h => S.hTorsoE.getD h 0) h =
        S.teAdhLen.getD (S.hEdge.getD h 0) 0 := fun h hh =>
    arena_inc_card_eq_adhLen hV h2 (List.mem_of_mem_filter hh)
  rw [List.map_congr_left hcongr]
  have := List.Sublist.sum_le_sum ((List.filter_sublist (l := S.nodeHalfEdges y.1)
    (p := fun h => S.hEdge.getD h 0 != S.nParEdge.getD y.1 0)).map
    (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)) (fun _ _ => Nat.zero_le _)
  wr_omega

/-- The degree of an internal node `y ≠ root`, less one, is the number of hyperedges of its
torso below the parent. -/
lemma childArena_length (hV : S.Valid G) (y : S.ActiveNode) (hyr : y.1 ≠ S.root)
    (hy : S.nIsLeaf.getD y.1 0 = 0) :
    (S.childArena y.1).length + 1 = S.nDeg.getD y.1 0 := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := hV.childArena_facts y hyr (hV.two_le_degree' y hy)
  rw [h]; exact (hV.node_dll y.1 y.2.1 y.2.2).2.1

lemma kSize_le_mul {hs : List ℕ} {b : ℕ} (h : ∀ x ∈ hs, S.nSize.getD (S.kidOf x) 0 ≤ b) :
    S.kSize hs ≤ hs.length * b := by
  unfold kSize
  induction hs with
  | nil => simp
  | cons x hs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    wr_nlinarith

lemma kDeg_le_mul {hs : List ℕ} {b : ℕ} (h : ∀ x ∈ hs, S.nDeg.getD (S.kidOf x) 0 ≤ b) :
    S.kDeg hs ≤ hs.length * b := by
  unfold kDeg
  induction hs with
  | nil => simp
  | cons x hs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    wr_nlinarith

lemma psKids_length_le (hV : S.Valid G) {y : ℕ} (hy : y < S.capN) (hya : S.nActive.getD y 0 = 1)
    (ps : List ℕ) : (S.psKids y ps).length ≤ S.nDeg.getD y 0 := by
  rw [← (hV.node_dll y hy hya).2.1]
  exact List.length_filter_le _ _

/-- A chain of contractions keeps the pools of nodes, tree edges and adhesions. -/
lemma ContractChain.pools {S S' : SBDState} {y : ℕ} {hs : List ℕ}
    (hc : ContractChain G S y hs S') :
    S'.capN = S.capN ∧ S'.capTE = S.capTE ∧ S'.capA = S.capA ∧ S'.nodeNext = S.nodeNext ∧
      S'.teNext = S.teNext ∧ S'.adhNext = S.adhNext := by
  induction hc with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons hC _ _ ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih
    exact ⟨a1.trans hC.capN_eq, a2.trans hC.capTE_eq, a3.trans hC.capA_eq,
      a4.trans hC.nodeNext_eq, a5.trans hC.teNext_eq, a6.trans hC.adhNext_eq⟩

/-- The sums of a family split by the parts `D` are at most the sizes of `D`. -/
lemma csr_pwEnds_le (H : HGraph ℕ ℕ) (D : List (List ℕ)) :
    csrCntGe2 (0 :: pwEnds 0 D) D.flatten D.length ≤ D.length ∧
      csrSumLenGe2 (0 :: pwEnds 0 D) D.flatten D.length ≤ D.flatten.length ∧
      csrSumIncGe2 H (0 :: pwEnds 0 D) D.flatten D.length ≤ lsSumInc H D.flatten := by
  have hv := validCSROff_pwEnds D
  refine ⟨csrCntGe2_le_i _ _ _, ?_, ?_⟩
  · have := csrSumLenGe2_le_off hv D.length le_rfl
    rw [hv.2.2.1] at this; exact this
  · have := csrSumIncGe2_le_take H hv D.length le_rfl
    rw [hv.2.2.1, List.take_length] at this; exact this

lemma lsSumInc_perm (H : HGraph ℕ ℕ) {A B : List ℕ} (h : A.Perm B) :
    lsSumInc H A = lsSumInc H B := by
  unfold lsSumInc; exact (h.map _).sum_eq

/-! ## The room of the loop -/

/-- **The room that the loop of Lemma 9.9 needs**, with `M` a bound on the budget of all turns:
the arrays of the store have room for `M` more entries, and the numbers stay words. -/
structure DwCtx (w k : ℕ) (S0 : SBDState) (q : List ℕ) (M : ℕ) : Prop where
  sum_le : dwSum S0 k q ≤ M
  nCap : S0.nodeNext + M ≤ S0.capN
  teCap : S0.teNext + M ≤ S0.capTE
  aCap : S0.adhNext + M ≤ S0.capA
  vCap : S0.vNext + M ≤ S0.hg.capV
  eCap : S0.hg.edgeNext + M ≤ S0.hg.capE
  iCap : S0.hg.incNext + M ≤ S0.hg.capI
  wN : S0.capN + 1 < 2 ^ w
  wTE : 2 * S0.capTE + 1 < 2 ^ w
  wA : S0.capA + 1 < 2 ^ w
  wV : S0.hg.capV + 1 < 2 ^ w
  wNum : S0.hg.numEdges + M + 4 < 2 ^ w
  wTot : S0.hg.totalInc + M < 2 ^ w
  wI : S0.hg.capI + 3 * M + 3 < 2 ^ w
  wM : 3 * M + 30 < 2 ^ w

/-- **The resources used by the loop** up to the store `S`: the capacities are as in `S₀`, and
the arrays grew by at most `U`. -/
structure DwRes (L : SBDLayout) (w : ℕ) (S0 : SBDState) (U : ℕ) (S : SBDState) : Prop where
  addrs : L.AddrsOk S w
  capTE : S.capTE = S0.capTE
  capA : S.capA = S0.capA
  capV : S.hg.capV = S0.hg.capV
  capE : S.hg.capE = S0.hg.capE
  capI : S.hg.capI = S0.hg.capI
  nodeNext : S.nodeNext ≤ S0.nodeNext + U
  teNext : S.teNext ≤ S0.teNext + U
  adhNext : S.adhNext ≤ S0.adhNext + U
  vNext : S.vNext ≤ S0.vNext + U
  edgeNext : S.hg.edgeNext ≤ S0.hg.edgeNext + U
  incNext : S.hg.incNext ≤ S0.hg.incNext + U
  numEdges : S.hg.numEdges ≤ S0.hg.numEdges + U
  totalInc : S.hg.totalInc ≤ S0.hg.totalInc + U
  capN : S.capN = S0.capN

lemma DwRes.init {L : SBDLayout} {w : ℕ} {S0 : SBDState} (hA : L.AddrsOk S0 w) :
    DwRes L w S0 0 S0 :=
  ⟨hA, rfl, rfl, rfl, rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, rfl⟩

lemma DwRes.mono {L : SBDLayout} {w : ℕ} {S0 : SBDState} {U U' : ℕ} (h : DwRes L w S0 U S)
    (hU : U ≤ U') : DwRes L w S0 U' S :=
  ⟨h.addrs, h.capTE, h.capA, h.capV, h.capE, h.capI, by have := h.nodeNext; wr_omega,
    by have := h.teNext; wr_omega, by have := h.adhNext; wr_omega, by have := h.vNext; wr_omega,
    by have := h.edgeNext; wr_omega, by have := h.incNext; wr_omega, by have := h.numEdges; wr_omega,
    by have := h.totalInc; wr_omega, h.capN⟩

/-- The resources after the contractions of Case 2, from the invariant of `dwKids`. -/
lemma DwRes.kids {L : SBDLayout} {w : ℕ} {S0 S1 : SBDState} {U : ℕ} {y : ℕ} {hs : List ℕ}
    {tcLen : ℕ} {tc : List ℕ} (h : DwRes L w S0 U S)
    (hK : KidsInv G L w S y hs tcLen hs.length S1 tc) (hc : ContractChain G S y hs S1) :
    DwRes L w S0 (U + S.kSize hs + S.kDeg hs) S1 := by
  have hp := hc.pools
  have hv := hK.vNext; have he := hK.edgeNext; have hi := hK.incNext
  rw [List.take_length] at hv he hi
  exact ⟨hK.addrs, hp.2.1.trans h.capTE, hp.2.2.1.trans h.capA, hK.capV.trans h.capV,
    hK.capE.trans h.capE, hK.capI.trans h.capI, by have := h.nodeNext; wr_omega,
    by have := h.teNext; wr_omega, by have := h.adhNext; wr_omega, by have := h.vNext; wr_omega,
    by have := h.edgeNext; wr_omega, by have := h.incNext; wr_omega,
    by have := h.numEdges; have := hK.numEdges; wr_omega,
    by have := h.totalInc; have := hK.totalInc; wr_omega, hp.1.trans h.capN⟩

/-- The resources after the split of Case 3 by the parts `D`. -/
lemma DwRes.split {L : SBDLayout} {w : ℕ} {S0 : SBDState} {U : ℕ} {x : DwSplitIn}
    {D : List (List ℕ)} {S' : SBDState} {nodeOut' : List ℕ} (h : DwRes L w S0 U x.S)
    (hpost : SplitFamilyPost (dwFam x D) S' nodeOut') (hA : L.AddrsOk S' w) {n sumE : ℕ}
    (hn : D.flatten.length ≤ n) (hsE : lsSumInc x.S.hg.toHGraph D.flatten ≤ sumE)
    (hne : ∀ C ∈ D, C ≠ []) :
    DwRes L w S0 (U + 3 * n + 3 * sumE) S' := by
  obtain ⟨c1, c2, c3⟩ := csr_pwEnds_le x.S.hg.toHGraph D
  have hD : D.length ≤ D.flatten.length := by
    clear hpost h c1 c2 c3 hn hsE
    induction D with
    | nil => simp
    | cons C D ih =>
      have h1 := List.length_pos_of_ne_nil (hne C (List.mem_cons_self ..))
      have h2 := ih fun C' h => hne C' (List.mem_cons_of_mem _ h)
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      wr_omega
  obtain ⟨e1, e2, e3, -, e5, e6, e7⟩ := hpost.caps_eq
  have p1 := hpost.nodeNext_eq; have p2 := hpost.teNext_eq; have p3 := hpost.adhNext_le
  have p4 := hpost.vNext_le; have p5 := hpost.eNext_eq; have p6 := hpost.iNext_le
  have p7 := hpost.numE_eq; have p8 := hpost.totInc_le
  simp only [dwFam] at p1 p2 p3 p4 p5 p6 p7 p8 e1 e2 e3 e5 e6 e7
  exact ⟨hA, e2.trans h.capTE, e3.trans h.capA, e5.trans h.capV, e6.trans h.capE,
    e7.trans h.capI, by have := h.nodeNext; wr_omega, by have := h.teNext; wr_omega,
    by have := h.adhNext; wr_omega, by have := h.vNext; wr_omega, by have := h.edgeNext; wr_omega,
    by have := h.incNext; wr_omega, by have := h.numEdges; wr_omega, by have := h.totalInc; wr_omega,
    e1.trans h.capN⟩

end SBDState

end MinorDecomp
