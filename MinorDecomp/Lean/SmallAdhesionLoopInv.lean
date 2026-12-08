module

public import MinorDecomp.Lean.Tangle
public import MinorDecomp.Lean.SmallAdhesionBfsMath
public import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Lean.SmallAdhesionStep
import MinorDecomp.Lean.SBDContractValid
import MinorDecomp.Wram.FastArithHook

/-!
# The invariant of the contraction loop (Main Lemma 4.6)

The program of Main Lemma 4.6 takes the nodes `q[1], …, q[n - 1]` of a top-down order `q` of
the stored decomposition `S₀` one at a time (`IsTopOrder`). At the turn of `y = q[i]` it looks at
the parent edge `te` of `y` and its other end `c`. If both ends are internal and `|adh(te)| ≥ k`,
it moves `y` into `c` with Lemma 8.1 (`sbdContractInto`).

This file states the invariant `SAInv` of this loop and proves its steps. The main points are:

* the nodes `q[j]` with `j ≥ i` are not touched before their turn. So at its turn, `y` has its
  size from `S₀`, and moving it costs `O(‖torso(y)‖)` in `S₀`;
* every merged node lies in `q[0], …, q[i - 1]`, so the other end `c` of the parent edge of `y`
  is among them (`SAInv.cur`);
* every tree edge that is still there either waits for its turn, or has a leaf end, or has an
  adhesion of size `< k` (`SAInv.pending`). At the end, no edge waits (`SAInv.final`);
* the two properties of Main Lemma 4.6 hold after each contraction (`SAGood`), by the step
  `SuperbranchDecomp.IsContractedOf.preserves`.

The fixed facts of the loop are in `SACtx`. The bound `M` stands for the sum of the torso sizes
of the internal nodes of `S₀`. It bounds the growth of the arena (`SAInv.pre`).
-/

public section

open Finset

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ}

/-- The decomposition stored in `S` has the two properties of Main Lemma 4.6 that the
contractions keep: every internal separation is mixed-`k`-well-linked, and every torso is
`k`-tangle-unbreakable. -/
@[expose] def SAGood (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj x y → 2 ≤ hVA.1.toSBD.tree.degree x →
      2 ≤ hVA.1.toSBD.tree.degree y → G.IsMixedKWellLinked k (hVA.1.toSBD.edgeSide x y)) ∧
    (∀ t : hVA.1.toSBD.ι, 2 ≤ hVA.1.toSBD.tree.degree t →
      (hVA.1.toSBD.torso t).IsTangleUnbreakable k)

/-- The output of Main Lemma 4.6: every internal separation has order `< k` and is
mixed-`k`-well-linked, and every torso is `k`-tangle-unbreakable. -/
@[expose] def SAOut (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj x y → 2 ≤ hVA.1.toSBD.tree.degree x →
      2 ≤ hVA.1.toSBD.tree.degree y →
        (hVA.1.toSBD.adh x y).card < k ∧ G.IsMixedKWellLinked k (hVA.1.toSBD.edgeSide x y)) ∧
    (∀ t : hVA.1.toSBD.ι, 2 ≤ hVA.1.toSBD.tree.degree t →
      (hVA.1.toSBD.torso t).IsTangleUnbreakable k)

/-- The cost of the turn of node `y`: the size of its torso in `S₀` when `y` is internal. -/
@[expose] def saF (S0 : SBDState) (y : ℕ) : ℕ :=
  if S0.nIsLeaf.getD y 0 = 0 then S0.nSize.getD y 0 else 0

/-- The cost of the turns `1, …, i - 1` of the loop. -/
@[expose] def saW (S0 : SBDState) (q : List ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Ico 1 i, saF S0 (q.getD j 0)

lemma saW_one (S0 : SBDState) (q : List ℕ) : saW S0 q 1 = 0 := by simp [saW]

lemma saW_succ (S0 : SBDState) (q : List ℕ) {i : ℕ} (hi : 1 ≤ i) :
    saW S0 q (i + 1) = saW S0 q i + saF S0 (q.getD i 0) := by
  unfold saW; rw [sum_Ico_succ_top hi]

lemma saW_mono (S0 : SBDState) (q : List ℕ) {i j : ℕ} (h : i ≤ j) : saW S0 q i ≤ saW S0 q j := by
  unfold saW; exact sum_le_sum_of_subset (Ico_subset_Ico_right h)

/-- The facts about the start of the contraction loop that stay fixed: `q` lists the nodes of
`S₀` from the root down, `M` bounds the torso sizes of `S₀` and their sum, and the arena of `S₀`
has room for `M` more vertices, edges and incidences. -/
structure SACtx (G : HGraph ℕ ℕ) (w M : ℕ) (S0 : SBDState) (q : List ℕ) (n tcLen : ℕ) :
    Prop where
  valid : S0.Valid G
  top : S0.IsTopOrder (q.take n)
  n_le : n ≤ q.length
  size_le : ∀ t < S0.capN, S0.nActive.getD t 0 = 1 → S0.nIsLeaf.getD t 0 = 0 →
    S0.nSize.getD t 0 ≤ M
  work_le : saW S0 q n ≤ M
  capV : S0.vNext + M ≤ S0.hg.capV
  capE : S0.hg.edgeNext + M ≤ S0.hg.capE
  capI : S0.hg.incNext + M ≤ S0.hg.capI
  tc : M ≤ tcLen
  wV : S0.hg.capV + 1 < 2 ^ w
  wE : S0.hg.numEdges + 2 < 2 ^ w
  wT : S0.hg.totalInc + M < 2 ^ w
  wI : S0.hg.capI + M < 2 ^ w
  wM : 3 * M + 1 < 2 ^ w

/-- **The invariant of the contraction loop**, before the turn of `q[i]`, for the store `S`
and the touched buffer `tc`. -/
structure SAInv (G : HGraph ℕ ℕ) (L : SBDLayout) (w k : ℕ) (S0 : SBDState) (q : List ℕ)
    (n tcLen i : ℕ) (S : SBDState) (tc : List ℕ) : Prop where
  i_pos : 1 ≤ i
  i_le : i ≤ n
  good : SAGood G k S
  addrs : L.AddrsOk S w
  tc_len : tc.length = tcLen
  capN : S.capN = S0.capN
  capV : S.hg.capV = S0.hg.capV
  capE : S.hg.capE = S0.hg.capE
  capI : S.hg.capI = S0.hg.capI
  vNext : S.vNext ≤ S0.vNext + saW S0 q i
  edgeNext : S.hg.edgeNext ≤ S0.hg.edgeNext + saW S0 q i
  incNext : S.hg.incNext ≤ S0.hg.incNext + saW S0 q i
  numEdges : S.hg.numEdges ≤ S0.hg.numEdges
  totalInc : S.hg.totalInc ≤ S0.hg.totalInc
  root : S.root = S0.root
  /-- The nodes after place `i` are as in `S₀`, with their parent edges. -/
  later : ∀ j, i ≤ j → j < n →
    S.nActive.getD (q.getD j 0) 0 = 1 ∧
    S.nIsLeaf.getD (q.getD j 0) 0 = S0.nIsLeaf.getD (q.getD j 0) 0 ∧
    S.nSize.getD (q.getD j 0) 0 = S0.nSize.getD (q.getD j 0) 0 ∧
    S.nDeg.getD (q.getD j 0) 0 = S0.nDeg.getD (q.getD j 0) 0 ∧
    S.nParEdge.getD (q.getD j 0) 0 = S0.nParEdge.getD (q.getD j 0) 0 ∧
    S.isActiveTE (S0.nParEdge.getD (q.getD j 0) 0) ∧
    S.teAdhLen.getD (S0.nParEdge.getD (q.getD j 0) 0) 0 =
      S0.teAdhLen.getD (S0.nParEdge.getD (q.getD j 0) 0) 0
  /-- Only the ends in `q[0], …, q[i - 1]` have moved, and they stay there. -/
  hnode : ∀ te, S.isActiveTE te → ∀ h, (h = 2 * te ∨ h = 2 * te + 1) →
    (S0.hNode.getD h 0 ∈ q.take i → S.hNode.getD h 0 ∈ q.take i) ∧
    (S0.hNode.getD h 0 ∉ q.take i → S.hNode.getD h 0 = S0.hNode.getD h 0)
  node_act : ∀ t < S.capN, S.nActive.getD t 0 = 1 →
    S0.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = S0.nIsLeaf.getD t 0
  size : ∀ t < S.capN, S.nActive.getD t 0 = 1 → S.nIsLeaf.getD t 0 = 0 →
    S.nSize.getD t 0 ≤ S0.nSize.getD t 0 + saW S0 q i
  /-- Each tree edge waits for its turn, or has a leaf end, or a small adhesion. -/
  pending : ∀ te, S.isActiveTE te →
    (∃ j, i ≤ j ∧ j < n ∧ te = S0.nParEdge.getD (q.getD j 0) 0) ∨
    S.nIsLeaf.getD (S.hNode.getD (2 * te) 0) 0 ≠ 0 ∨
    S.nIsLeaf.getD (S.hNode.getD (2 * te + 1) 0) 0 ≠ 0 ∨ S.teAdhLen.getD te 0 < k
  /-- A contraction makes no new node, tree edge or adhesion slot, and keeps their arrays. -/
  capTE : S.capTE = S0.capTE
  capA : S.capA = S0.capA
  nodeNext : S.nodeNext = S0.nodeNext
  teNext : S.teNext = S0.teNext
  adhNext : S.adhNext = S0.adhNext

/-! ## Facts about the stored decomposition -/

section Store

variable {S : SBDState}

private lemma length_le_of_sll {head cap : ℕ} {nxt slots : List ℕ}
    (h : ValidSLL head nxt cap slots) : slots.length ≤ cap := by
  classical
  rw [← List.toFinset_card_of_nodup h.nodup]
  calc slots.toFinset.card ≤ (range cap).card :=
        card_le_card fun s hs => mem_range.mpr (h.bounds s (List.mem_toFinset.mp hs)).2
    _ = cap := card_range cap

private lemma vDeg_le_capI {H : HGState} (hV : H.Valid) {v : ℕ} (hv : v < H.capV) :
    H.vDeg.getD v 0 ≤ H.capI := by
  obtain ⟨hdll, hlen, -⟩ := hV.vDLL v hv
  rw [← hlen]
  exact (length_le_of_sll hdll.toValidSLL).trans hV.incNext_le

private lemma Valid.two_le_degree (hV : S.Valid G) (x : S.ActiveNode)
    (h0 : S.nIsLeaf.getD x.1 0 = 0) : 2 ≤ S.activeTree.degree x := by
  by_contra hlt
  have h1 := (hV.leaf_flag x).1.mpr (by wr_omega)
  wr_omega

private lemma Valid.isLeaf_zero (hV : S.Valid G) (x : S.ActiveNode)
    (h2 : 2 ≤ S.activeTree.degree x) : S.nIsLeaf.getD x.1 0 = 0 := by
  rcases (hV.leaf_flag x).2 with h | h
  · exact h
  · have := (hV.leaf_flag x).1.mp h; wr_omega

private lemma Valid.nDeg_le_nSize (hV : S.Valid G) (x : S.ActiveNode)
    (h0 : S.nIsLeaf.getD x.1 0 = 0) : S.nDeg.getD x.1 0 ≤ S.nSize.getD x.1 0 := by
  rw [hV.node_size_eq x (hV.two_le_degree x h0)]
  wr_omega

/-- The stored adhesion of a tree edge has the size of the adhesion of the decomposition. -/
lemma ValidAdh.card_adh (hVA : S.ValidAdh G) {te : ℕ} (hte : S.isActiveTE te)
    (x y : S.ActiveNode)
    (hxy : (S.hNode.getD (2 * te) 0 = x.1 ∧ S.hNode.getD (2 * te + 1) 0 = y.1) ∨
      (S.hNode.getD (2 * te) 0 = y.1 ∧ S.hNode.getD (2 * te + 1) 0 = x.1)) :
    (hVA.1.toSBD.adh x y).card = S.teAdhLen.getD te 0 := by
  obtain ⟨hV, hadh⟩ := hVA
  have ⟨_, hlen, hnd, _⟩ := hV.adh_sll te hte
  have hcard : (((S.teAdhSlots te).map (fun a => S.aVert.getD a 0)).toFinset).card =
      S.teAdhLen.getD te 0 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  show (hV.toSBD.adh x y).card = _
  rw [← hcard]
  congr 1
  obtain ⟨xv, hx1, hx2⟩ := x
  obtain ⟨yv, hy1, hy2⟩ := y
  have h := hadh te hte
  dsimp only at h hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.symm
  · have hadj : hV.toSBD.tree.Adj ⟨_, hy1, hy2⟩ ⟨_, hx1, hx2⟩ :=
      hV.pair_adj hte (Or.inr ⟨rfl, rfl⟩) rfl rfl
    exact (hV.toSBD.adh_symm hadj).trans h.symm

end Store

/-! ## Facts about the order `q` -/

namespace SACtx

variable {w M n tcLen : ℕ} {S0 : SBDState} {q : List ℕ}

private lemma getD_take (hC : SACtx G w M S0 q n tcLen) {j : ℕ} (hj : j < n) :
    (q.take n).getD j 0 = q.getD j 0 := by
  have := hC.n_le
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]

lemma active (hC : SACtx G w M S0 q n tcLen) {j : ℕ} (hj : j < n) :
    q.getD j 0 < S0.capN ∧ S0.nActive.getD (q.getD j 0) 0 = 1 :=
  (hC.top.mem_iff _).mp (getD_mem_take hj hC.n_le)

lemma n_pos (hC : SACtx G w M S0 q n tcLen) : 0 < n := by
  have := hC.top.pos; rw [List.length_take] at this; wr_omega

lemma head (hC : SACtx G w M S0 q n tcLen) : q.getD 0 0 = S0.root := by
  rw [← hC.getD_take hC.n_pos]; exact hC.top.head

lemma inj (hC : SACtx G w M S0 q n tcLen) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : q.getD i 0 = q.getD j 0) : i = j :=
  eq_of_getD_eq hC.top.nodup hi hj hC.n_le h

private lemma mem_take_iff (hC : SACtx G w M S0 q n tcLen) {i j : ℕ} (hi : i ≤ n) (hj : j < n) :
    q.getD j 0 ∈ q.take i ↔ j < i := by
  refine ⟨fun hm => ?_, fun hji => getD_mem_take hji (by have := hC.n_le; wr_omega)⟩
  obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hm
  have hm' : m < i := by rw [List.length_take] at hm; wr_omega
  have hq : q.getD m 0 = q.getD j 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take] at hm; wr_omega), ← hmeq]; simp
  rw [← hC.inj (by wr_omega) hj hq]; exact hm'

private lemma mem_take_lt (hC : SACtx G w M S0 q n tcLen) {i : ℕ} (hi : i ≤ n) {x : ℕ}
    (hx : x ∈ q.take i) : ∃ j < i, q.getD j 0 = x := by
  obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hx
  have hm' : m < i := by rw [List.length_take] at hm; wr_omega
  refine ⟨m, hm', ?_⟩
  rw [List.getD_eq_getElem _ _ (by have := hC.n_le; wr_omega), ← hmeq]; simp

private lemma mem_take_succ (hC : SACtx G w M S0 q n tcLen) {i : ℕ} (hi : i < n) {x : ℕ} :
    x ∈ q.take (i + 1) ↔ x ∈ q.take i ∨ x = q.getD i 0 := by
  have := hC.n_le
  rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
    List.mem_append, List.mem_singleton, List.getD_eq_getElem _ _ (by wr_omega)]

private lemma take_mono (_hC : SACtx G w M S0 q n tcLen) {i : ℕ} {x : ℕ} (hx : x ∈ q.take i) :
    x ∈ q.take (i + 1) :=
  (List.take_prefix_take_left (by wr_omega)).subset hx

private lemma ne_root (hC : SACtx G w M S0 q n tcLen) {j : ℕ} (hj0 : 0 < j) (hj : j < n) :
    q.getD j 0 ≠ S0.root := fun h => by
  have := hC.inj hj hC.n_pos (h.trans hC.head.symm); wr_omega

lemma par_mem (hC : SACtx G w M S0 q n tcLen) {j : ℕ} (hj0 : 0 < j) (hj : j < n) :
    S0.parNode (q.getD j 0) ∈ q.take j := by
  have h := hC.top.par j hj0 (by rw [List.length_take]; have := hC.n_le; wr_omega)
  rwa [hC.getD_take hj, List.take_take, Nat.min_eq_left (by wr_omega)] at h

private lemma exists_idx (hC : SACtx G w M S0 q n tcLen) {t : ℕ} (ht : t < S0.capN)
    (hta : S0.nActive.getD t 0 = 1) : ∃ j < n, q.getD j 0 = t :=
  hC.mem_take_lt le_rfl ((hC.top.mem_iff t).mpr ⟨ht, hta⟩)

end SACtx

/-! ## The steps of the invariant -/

namespace SAInv

variable {L : SBDLayout} {w k M n tcLen i : ℕ} {S0 S : SBDState} {q tc : List ℕ}

/-- **The start.** -/
lemma init (hC : SACtx G w M S0 q n tcLen) (hgood : SAGood G k S0) (hA : L.AddrsOk S0 w)
    (htc : tc.length = tcLen) : SAInv G L w k S0 q n tcLen 1 S0 tc := by
  have hV := hC.valid
  refine ⟨le_rfl, hC.n_pos, hgood, hA, htc, rfl, rfl, rfl, rfl, by wr_omega, by wr_omega, by wr_omega,
    le_rfl, le_rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hjn
    have hne := hC.ne_root (by wr_omega) hjn
    exact ⟨(hC.active hjn).2, rfl, rfl, rfl, rfl,
      (hV.par_nonroot (⟨_, (hC.active hjn).1, (hC.active hjn).2⟩) hne).1, rfl⟩
  · intro te _ h _
    exact ⟨id, fun _ => rfl⟩
  · intro t _ hta; exact ⟨hta, rfl⟩
  · intro t _ _ _; rw [saW_one]; wr_omega
  · intro te hte
    left
    obtain ⟨y, hyr, hye⟩ := hV.exists_parEdge_eq hte
    obtain ⟨j, hj, hjy⟩ := hC.exists_idx y.2.1 y.2.2
    have hj0 : j ≠ 0 := fun h => by subst h; exact hyr (hjy.symm.trans hC.head)
    exact ⟨j, by wr_omega, hj, by rw [hjy, hye]⟩
  all_goals rfl

/-- **The turn of `y = q[i]`.** The parent edge `te` of `y` is still there, one of its ends is
`y`, and its other end `c` is among `q[0], …, q[i - 1]`. -/
lemma cur (hC : SACtx G w M S0 q n tcLen) (hI : SAInv G L w k S0 q n tcLen i S tc)
    (hi : i < n) {y te : ℕ} (hy : q.getD i 0 = y) (hte : S.nParEdge.getD y 0 = te) :
    y < S.capN ∧ S.nActive.getD y 0 = 1 ∧ y ≠ S.root ∧ y ∉ q.take i ∧
      te = S0.nParEdge.getD y 0 ∧ S.isActiveTE te ∧ S.otherEnd te y ∈ q.take i ∧
      ((S.hNode.getD (2 * te) 0 = y ∧ S.hNode.getD (2 * te + 1) 0 = S.otherEnd te y) ∨
        (S.hNode.getD (2 * te) 0 = S.otherEnd te y ∧ S.hNode.getD (2 * te + 1) 0 = y)) := by
  subst hy
  have hV := hC.valid
  have hi0 : 0 < i := hI.i_pos
  obtain ⟨hya, -, -, -, hpe, hteS, -⟩ := hI.later i le_rfl hi
  have hyr := hC.ne_root hi0 hi
  have hyq : q.getD i 0 ∉ q.take i := fun h => by
    have := (hC.mem_take_iff (Nat.le_of_lt hi) hi).mp h; wr_omega
  have hte0 : te = S0.nParEdge.getD (q.getD i 0) 0 := hte.symm.trans hpe
  subst hte0
  obtain ⟨p, hp, -, -, -, hends⟩ := hV.parNode_spec (⟨_, (hC.active hi).1, (hC.active hi).2⟩) hyr
  have hp' : p.1 = S0.parNode (q.getD i 0) := hp
  have hpq : p.1 ∈ q.take i := hp' ▸ hC.par_mem hi0 hi
  refine ⟨hI.capN ▸ (hC.active hi).1, hya, hI.root ▸ hyr, hyq, rfl, hteS, ?_⟩
  wr_set te := S0.nParEdge.getD (q.getD i 0) 0
  have h0 := hI.hnode te hteS (2 * te) (Or.inl rfl)
  have h1 := hI.hnode te hteS (2 * te + 1) (Or.inr rfl)
  rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · have s0 : S.hNode.getD (2 * te) 0 = q.getD i 0 := by
      rw [h0.2 (by rw [e0]; exact hyq), e0]
    have s1 : S.hNode.getD (2 * te + 1) 0 ∈ q.take i := h1.1 (by rw [e1]; exact hpq)
    have hc : S.otherEnd te (q.getD i 0) = S.hNode.getD (2 * te + 1) 0 := by
      simp only [otherEnd, s0, ↓reduceIte]
    rw [hc]
    exact ⟨s1, Or.inl ⟨s0, rfl⟩⟩
  · have s1 : S.hNode.getD (2 * te + 1) 0 = q.getD i 0 := by
      rw [h1.2 (by rw [e1]; exact hyq), e1]
    have s0 : S.hNode.getD (2 * te) 0 ∈ q.take i := h0.1 (by rw [e0]; exact hpq)
    have hne : S.hNode.getD (2 * te) 0 ≠ q.getD i 0 := fun h => hyq (h ▸ s0)
    have hc : S.otherEnd te (q.getD i 0) = S.hNode.getD (2 * te) 0 := by
      simp only [otherEnd, hne, ↓reduceIte]
    rw [hc]
    exact ⟨s0, Or.inr ⟨rfl, s1⟩⟩

/-- At the turn of an internal node `y`, the store has room for the contraction of Lemma 8.1,
and all numbers that it computes are words. -/
lemma pre (hC : SACtx G w M S0 q n tcLen) (hI : SAInv G L w k S0 q n tcLen i S tc)
    (hi : i < n) {y c : ℕ} (hy : q.getD i 0 = y) (hy0 : S.nIsLeaf.getD y 0 = 0)
    (hcc : c < S.capN) (hca : S.nActive.getD c 0 = 1) (hc0 : S.nIsLeaf.getD c 0 = 0) :
    S.vNext + S.nSize.getD y 0 ≤ S.hg.capV ∧
    S.hg.edgeNext + S.nDeg.getD y 0 ≤ S.hg.capE ∧
    S.hg.incNext + S.nSize.getD y 0 ≤ S.hg.capI ∧
    S.nSize.getD y 0 ≤ tc.length ∧
    S.vNext + S.nSize.getD y 0 + 1 < 2 ^ w ∧
    S.hg.numEdges + 2 < 2 ^ w ∧
    S.hg.totalInc + S.nSize.getD y 0 < 2 ^ w ∧
    (∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + S.nDeg.getD y 0 < 2 ^ w) ∧
    S.nSize.getD y 0 + S.nSize.getD c 0 < 2 ^ w ∧
    S.nSize.getD y 0 + 1 < 2 ^ w := by
  subst hy
  have hV := hC.valid
  obtain ⟨-, hleaf, hsize, hdeg, -⟩ := hI.later i le_rfl hi
  have hy00 : S0.nIsLeaf.getD (q.getD i 0) 0 = 0 := hleaf ▸ hy0
  have hsM : S0.nSize.getD (q.getD i 0) 0 ≤ M :=
    hC.size_le _ (hC.active hi).1 (hC.active hi).2 hy00
  have hdS : S0.nDeg.getD (q.getD i 0) 0 ≤ S0.nSize.getD (q.getD i 0) 0 :=
    hV.nDeg_le_nSize (⟨_, (hC.active hi).1, (hC.active hi).2⟩) hy00
  have hW : saW S0 q (i + 1) = saW S0 q i + S0.nSize.getD (q.getD i 0) 0 := by
    rw [saW_succ _ _ hI.i_pos]; unfold saF; simp only [hy00, ↓reduceIte]
  have hWn : saW S0 q (i + 1) ≤ M := (saW_mono _ _ (by wr_omega)).trans hC.work_le
  obtain ⟨hca0, hcl⟩ := hI.node_act c hcc hca
  have hc00 : S0.nIsLeaf.getD c 0 = 0 := hcl ▸ hc0
  have hcM : S0.nSize.getD c 0 ≤ M := hC.size_le c (hI.capN ▸ hcc) hca0 hc00
  have hcS := hI.size c hcc hca hc0
  have hWi : saW S0 q i ≤ M := (saW_mono _ _ (by wr_omega)).trans hC.work_le
  have hvd : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 ≤ S0.hg.capI := fun lv hlv =>
    hI.capI ▸ vDeg_le_capI hI.good.1.1.hg_valid hlv
  have := hI.vNext; have := hI.edgeNext; have := hI.incNext; have := hI.numEdges
  have := hI.totalInc; have := hI.capV; have := hI.capE; have := hI.capI; have := hI.tc_len
  have := hC.capV; have := hC.capE; have := hC.capI; have := hC.tc; have := hC.wV
  have := hC.wE; have := hC.wT; have := hC.wI; have := hC.wM
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    fun lv hlv => by have := hvd lv hlv; wr_omega, by wr_omega, by wr_omega⟩

/-- The ends of the tree edges move up the order: an end in `q[0], …, q[i]` stays there, and
an end that is not there does not move. Here `y = q[i]` is the only node that moves. -/
private lemma hnode_step (hC : SACtx G w M S0 q n tcLen) (hi : i < n) {S S' : SBDState}
    {h y : ℕ} (hy : q.getD i 0 = y)
    (hold : (S0.hNode.getD h 0 ∈ q.take i → S.hNode.getD h 0 ∈ q.take i) ∧
      (S0.hNode.getD h 0 ∉ q.take i → S.hNode.getD h 0 = S0.hNode.getD h 0))
    (hne : S.hNode.getD h 0 ≠ y → S'.hNode.getD h 0 = S.hNode.getD h 0)
    (heq : S.hNode.getD h 0 = y → S'.hNode.getD h 0 ∈ q.take (i + 1)) :
    (S0.hNode.getD h 0 ∈ q.take (i + 1) → S'.hNode.getD h 0 ∈ q.take (i + 1)) ∧
    (S0.hNode.getD h 0 ∉ q.take (i + 1) → S'.hNode.getD h 0 = S0.hNode.getD h 0) := by
  have hyq : y ∉ q.take i := fun h => by
    rw [← hy] at h; have := (hC.mem_take_iff (by wr_omega) hi).mp h; wr_omega
  constructor
  · intro hm
    rcases (hC.mem_take_succ hi).mp hm with hm | hm
    · have hs := hold.1 hm
      rw [hne (fun he => hyq (he ▸ hs))]; exact hC.take_mono hs
    · exact heq (by rw [hold.2 (by rw [hm, hy]; exact hyq), hm, hy])
  · intro hm
    have hm1 : S0.hNode.getD h 0 ∉ q.take i := fun h' => hm (hC.take_mono h')
    have hs := hold.2 hm1
    have hn : S.hNode.getD h 0 ≠ y := fun he => hm ((hC.mem_take_succ hi).mpr
      (Or.inr (by rw [← hs, he, hy])))
    rw [hne hn, hs]

/-- **A turn with no contraction.** -/
lemma step_skip (hC : SACtx G w M S0 q n tcLen) (hI : SAInv G L w k S0 q n tcLen i S tc)
    (hi : i < n) {y te : ℕ} (hy : q.getD i 0 = y) (hte : S.nParEdge.getD y 0 = te)
    (hskip : ¬ (S.nIsLeaf.getD y 0 = 0 ∧ S.nIsLeaf.getD (S.otherEnd te y) 0 = 0 ∧
      k ≤ S.teAdhLen.getD te 0)) :
    SAInv G L w k S0 q n tcLen (i + 1) S tc := by
  obtain ⟨-, -, -, -, hte0, -, -, hends⟩ := hI.cur hC hi hy hte
  have hW := saW_mono S0 q (Nat.le_add_right i 1)
  refine ⟨by wr_omega, hi, hI.good, hI.addrs, hI.tc_len, hI.capN, hI.capV, hI.capE, hI.capI,
    by have := hI.vNext; wr_omega, by have := hI.edgeNext; wr_omega, by have := hI.incNext; wr_omega,
    hI.numEdges, hI.totalInc, hI.root, fun j hj hjn => hI.later j (by wr_omega) hjn, ?_,
    hI.node_act, fun t ht hta ht0 => by have := hI.size t ht hta ht0; wr_omega, ?_, hI.capTE,
    hI.capA, hI.nodeNext, hI.teNext, hI.adhNext⟩
  · intro te' hte' h hh
    exact hnode_step hC hi hy (hI.hnode te' hte' h hh) (fun _ => rfl)
      (fun he => by rw [he, ← hy]; exact getD_mem_take (by wr_omega) (by have := hC.n_le; wr_omega))
  · intro te' hte'
    rcases hI.pending te' hte' with ⟨j, hij, hjn, hj⟩ | h | h | h
    · rcases Nat.lt_or_ge i j with hlt | hge
      · exact Or.inl ⟨j, hlt, hjn, hj⟩
      · have htt : te' = te := by rw [hj, show j = i by wr_omega, hy, hte0]
        rw [htt]
        right
        by_cases hy0 : S.nIsLeaf.getD y 0 = 0
        · by_cases hc0 : S.nIsLeaf.getD (S.otherEnd te y) 0 = 0
          · right; right; exact Nat.lt_of_not_le fun hk => hskip ⟨hy0, hc0, hk⟩
          · rcases hends with ⟨-, e1⟩ | ⟨e0, -⟩
            · right; left; rw [e1]; exact hc0
            · left; rw [e0]; exact hc0
        · rcases hends with ⟨e0, -⟩ | ⟨-, e1⟩
          · left; rw [e0]; exact hy0
          · right; left; rw [e1]; exact hy0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- **A turn with a contraction**: `y = q[i]` is moved into the other end `c` of its parent
edge `te` with Lemma 8.1. -/
lemma step_contract (hC : SACtx G w M S0 q n tcLen) (hI : SAInv G L w k S0 q n tcLen i S tc)
    (hi : i < n) {y te c : ℕ} (hy : q.getD i 0 = y) (hte : S.nParEdge.getD y 0 = te)
    (hc : S.otherEnd te y = c) (hy0 : S.nIsLeaf.getD y 0 = 0) (hc0 : S.nIsLeaf.getD c 0 = 0)
    (hk : k ≤ S.teAdhLen.getD te 0) {S' : SBDState} {tc' : List ℕ}
    (hCS : IsContractedState S S' te y c) (htc : tc'.length = tc.length)
    (hcapV : S'.hg.capV = S.hg.capV) (hcapE : S'.hg.capE = S.hg.capE)
    (hcapI : S'.hg.capI = S.hg.capI) (hvN : S'.vNext ≤ S.vNext + S.nSize.getD y 0)
    (heN : S'.hg.edgeNext ≤ S.hg.edgeNext + S.nDeg.getD y 0)
    (hiN : S'.hg.incNext ≤ S.hg.incNext + S.nSize.getD y 0)
    (hnE : S'.hg.numEdges ≤ S.hg.numEdges) (htI : S'.hg.totalInc ≤ S.hg.totalInc)
    (hA : L.AddrsOk S' w) :
    SAInv G L w k S0 q n tcLen (i + 1) S' tc' := by
  have hV := hC.valid
  obtain ⟨hyc, hya, hyr, hyq, hte0, hteS, hcq, hends⟩ := hI.cur hC hi hy hte
  rw [hc] at hcq hends
  obtain ⟨hVA, hmix, hunb⟩ := hI.good
  have hVS := hVA.1
  obtain ⟨-, hleaf, hsize, hdeg, -⟩ := hI.later i le_rfl hi
  rw [hy] at hleaf hsize hdeg
  have hy00 : S0.nIsLeaf.getD y 0 = 0 := hleaf ▸ hy0
  have hW : saW S0 q (i + 1) = saW S0 q i + S0.nSize.getD y 0 := by
    rw [saW_succ _ _ hI.i_pos, hy]; unfold saF; simp only [hy00, ↓reduceIte]
  have hdS : S0.nDeg.getD y 0 ≤ S0.nSize.getD y 0 := by
    have : S0.nDeg.getD (q.getD i 0) 0 ≤ S0.nSize.getD (q.getD i 0) 0 :=
      hV.nDeg_le_nSize ⟨_, (hC.active hi).1, (hC.active hi).2⟩
        (show S0.nIsLeaf.getD (q.getD i 0) 0 = 0 by rw [hy]; exact hy00)
    rwa [hy] at this
  have hcact : c < S.capN ∧ S.nActive.getD c 0 = 1 := by
    rcases hends with ⟨-, e1⟩ | ⟨e0, -⟩
    · rw [← e1]; exact hVS.end_active hteS (Or.inr rfl)
    · rw [← e0]; exact hVS.end_active hteS (Or.inl rfl)
  have hcy : c ≠ y := fun h => hyq (h ▸ hcq)
  have hte_ne : ∀ te', S'.isActiveTE te' → te' ≠ te := fun te' h' he => by
    have := h'.2.2; rw [he, hCS.teActive_te] at this; exact absurd this (by norm_num)
  have hte_S : ∀ te', S'.isActiveTE te' → S.isActiveTE te' := fun te' h' =>
    ⟨h'.1, hCS.teNext_eq ▸ h'.2.1, by rw [← hCS.teActive_other _ (hte_ne te' h')]; exact h'.2.2⟩
  have hWi := saW_mono S0 q (Nat.le_add_right i 1)
  refine ⟨by wr_omega, hi, ?_, hA, htc.trans hI.tc_len, hCS.capN_eq.trans hI.capN,
    hcapV.trans hI.capV, hcapE.trans hI.capE, hcapI.trans hI.capI,
    by have := hI.vNext; wr_omega, by have := hI.edgeNext; wr_omega, by have := hI.incNext; wr_omega,
    hnE.trans hI.numEdges, htI.trans hI.totalInc, ?_, ?_, ?_, ?_, ?_, ?_,
    hCS.capTE_eq.trans hI.capTE, hCS.capA_eq.trans hI.capA, hCS.nodeNext_eq.trans hI.nodeNext,
    hCS.teNext_eq.trans hI.teNext, hCS.adhNext_eq.trans hI.adhNext⟩
  · -- The two properties of Main Lemma 4.6 hold after the contraction.
    obtain ⟨hV', vN', π, -, -, hVA', hIC⟩ := isContractedState_valid hVA hCS hy0 hc0
    have hk' := le_of_le_of_eq hk
      (ValidAdh.card_adh hVA hteS ⟨y, hyc, hya⟩ ⟨c, hcact.1, hcact.2⟩ hends).symm
    have hp := hIC.preserves hmix hunb hk'
    exact ⟨hVA', hp.1, hp.2⟩
  · rw [hCS.root_eq]; simp only [Ne.symm hyr, ↓reduceIte]; exact hI.root
  · intro j hj hjn
    have hzy : q.getD j 0 ≠ y := fun h => by
      have := hC.inj hjn hi (h.trans hy.symm); wr_omega
    have hzc : q.getD j 0 ≠ c := fun h => by
      have := (hC.mem_take_iff (by wr_omega) hjn).mp (h ▸ hcq); wr_omega
    obtain ⟨za, zl, zs, zd, zp, zte, zlen⟩ := hI.later j (by wr_omega) hjn
    have hne : S0.nParEdge.getD (q.getD j 0) 0 ≠ te := fun he => by
      have := hV.parEdge_inj (⟨_, (hC.active hjn).1, (hC.active hjn).2⟩)
        (⟨_, (hC.active hi).1, (hC.active hi).2⟩) (hC.ne_root (by wr_omega) hjn)
        (hC.ne_root hI.i_pos hi)
        (show S0.nParEdge.getD (q.getD j 0) 0 = S0.nParEdge.getD (q.getD i 0) 0 by
          rw [he, hte0, hy])
      exact hzy ((congrArg Subtype.val this).trans hy)
    refine ⟨by rw [hCS.nActive_other _ hzy]; exact za, by rw [hCS.nIsLeaf_eq _ hzy]; exact zl,
      by rw [hCS.nSize_other _ hzy hzc]; exact zs, by rw [hCS.nDeg_other _ hzy hzc]; exact zd,
      by rw [hCS.par_other _ hzy hzc]; exact zp,
      ⟨zte.1, hCS.teNext_eq ▸ zte.2.1, by rw [hCS.teActive_other _ hne]; exact zte.2.2⟩,
      by rw [(hCS.adh_eq _ hne).2]; exact zlen⟩
  · intro te' hte' h hh
    have hmem : h ∈ [2 * te', 2 * te' + 1] := by rcases hh with rfl | rfl <;> simp
    refine hnode_step hC hi hy (hI.hnode te' (hte_S te' hte') h hh) (fun hn => ?_) (fun he => ?_)
    · rw [hCS.hNode_eq te' hte' h hmem]; simp only [hn, ↓reduceIte]
    · rw [hCS.hNode_eq te' hte' h hmem]; simp only [he, ↓reduceIte]; exact hC.take_mono hcq
  · intro t ht hta
    have hty : t ≠ y := fun h => by rw [h, hCS.nActive_u] at hta; exact absurd hta (by norm_num)
    have htaS : S.nActive.getD t 0 = 1 := by rw [← hCS.nActive_other _ hty]; exact hta
    obtain ⟨h1, h2⟩ := hI.node_act t (hCS.capN_eq ▸ ht) htaS
    exact ⟨h1, by rw [hCS.nIsLeaf_eq _ hty]; exact h2⟩
  · intro t ht hta ht0
    have hty : t ≠ y := fun h => by rw [h, hCS.nActive_u] at hta; exact absurd hta (by norm_num)
    have htaS : S.nActive.getD t 0 = 1 := by rw [← hCS.nActive_other _ hty]; exact hta
    have ht0S : S.nIsLeaf.getD t 0 = 0 := by rw [← hCS.nIsLeaf_eq _ hty]; exact ht0
    by_cases htc : t = c
    · rw [htc, hCS.nSize_v]
      have := hI.size c hcact.1 hcact.2 hc0
      wr_omega
    · rw [hCS.nSize_other _ hty htc]
      have := hI.size t (hCS.capN_eq ▸ ht) htaS ht0S
      wr_omega
  · intro te' hte'
    have hne := hte_ne te' hte'
    have hmem0 : 2 * te' ∈ [2 * te', 2 * te' + 1] := by simp
    have hmem1 : 2 * te' + 1 ∈ [2 * te', 2 * te' + 1] := by simp
    rcases hI.pending te' (hte_S te' hte') with ⟨j, hij, hjn, hj⟩ | h | h | h
    · refine Or.inl ⟨j, ?_, hjn, hj⟩
      by_contra hlt
      exact hne (by rw [hj, show j = i by wr_omega, hy, hte0])
    · have hl : S.hNode.getD (2 * te') 0 ≠ y := fun he => h (by rw [he]; exact hy0)
      refine Or.inr (Or.inl ?_)
      rw [hCS.hNode_eq te' hte' _ hmem0]; simp only [hl, ↓reduceIte]
      rw [hCS.nIsLeaf_eq _ hl]; exact h
    · have hl : S.hNode.getD (2 * te' + 1) 0 ≠ y := fun he => h (by rw [he]; exact hy0)
      refine Or.inr (Or.inr (Or.inl ?_))
      rw [hCS.hNode_eq te' hte' _ hmem1]; simp only [hl, ↓reduceIte]
      rw [hCS.nIsLeaf_eq _ hl]; exact h
    · exact Or.inr (Or.inr (Or.inr (by rw [(hCS.adh_eq _ hne).2]; exact h)))

/-- **The end.** After the last turn, no tree edge waits, so every edge between two internal
nodes has an adhesion of size `< k`. -/
lemma final (hI : SAInv G L w k S0 q n tcLen n S tc) : SAOut G k S := by
  obtain ⟨hVA, hmix, hunb⟩ := hI.good
  refine ⟨hVA, fun x y hxy hx hy => ⟨?_, hmix x y hxy hx hy⟩, hunb⟩
  have hxy' : S.activeAdj x y := hxy
  obtain ⟨-, te, hte, hends⟩ := hxy'
  have hx0 := hVA.1.isLeaf_zero x hx
  have hy0 := hVA.1.isLeaf_zero y hy
  rw [ValidAdh.card_adh hVA hte x y hends]
  rcases hI.pending te hte with ⟨j, hj, hjn, -⟩ | h | h | h
  · wr_omega
  · exfalso
    rcases hends with ⟨e0, -⟩ | ⟨e0, -⟩
    · rw [e0] at h; exact h hx0
    · rw [e0] at h; exact h hy0
  · exfalso
    rcases hends with ⟨-, e1⟩ | ⟨-, e1⟩
    · rw [e1] at h; exact h hy0
    · rw [e1] at h; exact h hx0
  · exact h

end SAInv

end SBDState

end MinorDecomp
