module

public import MinorDecomp.Lean.CombineAlgoMath
public import MinorDecomp.Lean.CliqTD
public import MinorDecomp.Lean.SBDStore
import MinorDecomp.Wram.FastArithHook

/-!
# Data layouts, pure model, and correctness bridge for Main Lemma 4.8

This file defines the Word-RAM input structures, memory assertions, pure output model
`combineOutTD`, and mathematical bridge to `CombineSpec` (`CombineAlgoMath.lean`) for
**Korhonen, Main Lemma 4.8** (`the:highlevel:leanimplication`).

* Each active internal node `t` of the stored superbranch decomposition `S` has a
  `TorsoTDData` record holding its local primal graph `Pt`, its `k`-lean tree decomposition `Dt`
  (stored as CSR tree adjacency, CSR bags, and flat `edgeCells`), and its local-to-global vertex
  map `vMap`.
* `combineOutTD S tds attHalf` is the exact `TreeDecomp` emitted by the four-phase stitching
  algorithm.
* `combineOutTD_isLean` instantiates `CombineSpec` to prove `(combineOutTD S tds attHalf).IsLean PG k`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Per-torso tree decomposition layout and memory assertion -/

/-- Memory layout of one torso's stored tree decomposition and vertex map. -/
structure TorsoTDLayout where
  descP : ℕ
  toP : ℕ
  tbP : ℕ
  boP : ℕ
  bbP : ℕ
  teP : ℕ
  vMapP : ℕ

/-- The 9-word descriptor of a torso tree decomposition:
`[n, k, toP, tbP, boP, bbP, teP, teLen, vMapP]`. -/
def TorsoTDLayout.descList (L : TorsoTDLayout) (n k teLen : ℕ) : List ℕ :=
  [n, k, L.toP, L.tbP, L.boP, L.bbP, L.teP, teLen, L.vMapP]

/-- Concrete data for one internal node's local primal graph and `k`-lean tree decomposition. -/
structure TorsoTDData where
  layout : TorsoTDLayout
  Pt : Graph
  Dt : TreeDecomp
  Tadj : ℕ → List ℕ
  vMap : List ℕ

/-- Combined size parameter `‖T_t‖` of one torso decomposition (vertex count + bag count +
total bag words + tree-edge count). -/
def TorsoTDData.tdSize (T : TorsoTDData) : ℕ :=
  T.Pt.n + T.Dt.k + start (cliqBags T.Dt) T.Dt.k + T.Dt.treeEdges.length

/-- Tank words consumed by `cliqInit` on `T`. -/
def TorsoTDData.cliqNeed (T : TorsoTDData) : ℕ :=
  T.Dt.k + T.Dt.k + T.Pt.n

/-- Address bounds for one torso decomposition's descriptor and arrays. -/
structure TorsoTDData.AddrsOk (T : TorsoTDData) (w : ℕ) : Prop where
  descP : T.layout.descP + 9 < 2 ^ w
  toP : T.layout.toP + T.Dt.k + 1 < 2 ^ w
  tbP : T.layout.tbP + start T.Tadj T.Dt.k < 2 ^ w
  boP : T.layout.boP + T.Dt.k + 1 < 2 ^ w
  bbP : T.layout.bbP + start (cliqBags T.Dt) T.Dt.k < 2 ^ w
  teP : T.layout.teP + 2 * T.Dt.treeEdges.length < 2 ^ w
  vMapP : T.layout.vMapP + T.vMap.length < 2 ^ w

/-- Heap assertion owning one torso decomposition's 9-word descriptor and read-only arrays. -/
def torsoTDAssn (T : TorsoTDData) : Assn :=
  Assn.list T.layout.descP (T.layout.descList T.Pt.n T.Dt.k T.Dt.treeEdges.length) *
  Assn.adj T.layout.toP T.layout.tbP T.Dt.k T.Tadj *
  Assn.adj T.layout.boP T.layout.bbP T.Dt.k (cliqBags T.Dt) *
  Assn.list T.layout.teP (edgeCells T.Dt.treeEdges) *
  Assn.list T.layout.vMapP T.vMap

lemma torsoTDAssn_unfold (T : TorsoTDData) :
    torsoTDAssn T =
      Assn.list T.layout.descP (T.layout.descList T.Pt.n T.Dt.k T.Dt.treeEdges.length) *
      Assn.adj T.layout.toP T.layout.tbP T.Dt.k T.Tadj *
      Assn.adj T.layout.boP T.layout.bbP T.Dt.k (cliqBags T.Dt) *
      Assn.list T.layout.teP (edgeCells T.Dt.treeEdges) *
      Assn.list T.layout.vMapP T.vMap := rfl

lemma torsoTD_descList_eq (L : TorsoTDLayout) (n k teLen : ℕ) :
    Assn.list L.descP (L.descList n k teLen) =
      (L.descP ↦ n) * (L.descP + 1 ↦ k) * (L.descP + 2 ↦ L.toP) *
      (L.descP + 3 ↦ L.tbP) * (L.descP + 4 ↦ L.boP) * (L.descP + 5 ↦ L.bbP) *
      (L.descP + 6 ↦ L.teP) * (L.descP + 7 ↦ teLen) * (L.descP + 8 ↦ L.vMapP) := by
  simp only [TorsoTDLayout.descList, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

/-! ## Canonical internal-node and internal-edge enumerations on `SBDState` -/

/-- Decidable predicate: node `t` is an active internal node of `S`. -/
def combineIsInt (S : SBDState) (t : ℕ) : Bool :=
  decide (S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0)

/-- Decidable predicate: tree edge `te` is an active internal tree edge of `S`. -/
def combineIsIntTE (S : SBDState) (te : ℕ) : Bool :=
  decide (1 ≤ te ∧ S.teActive.getD te 0 = 1 ∧
    S.nIsLeaf.getD (S.hNode.getD (2 * te) 0) 0 = 0 ∧
    S.nIsLeaf.getD (S.hNode.getD (2 * te + 1) 0) 0 = 0)

lemma combineIsInt_eq_true (S : SBDState) (t : ℕ) :
    combineIsInt S t = true ↔ S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 := by
  simp [combineIsInt]

lemma combineIsIntTE_eq_true (S : SBDState) (te : ℕ) :
    combineIsIntTE S te = true ↔
      1 ≤ te ∧ S.teActive.getD te 0 = 1 ∧
      S.nIsLeaf.getD (S.hNode.getD (2 * te) 0) 0 = 0 ∧
      S.nIsLeaf.getD (S.hNode.getD (2 * te + 1) 0) 0 = 0 := by
  simp [combineIsIntTE]

/-- Heap assertion owning `torsoTDAssn (tds t)` for every active internal node `t < m`. -/
def torsoTDPrefixAssn (S : SBDState) (tds : ℕ → TorsoTDData) : ℕ → Assn
  | 0 => 1
  | m + 1 =>
    torsoTDPrefixAssn S tds m *
    (if combineIsInt S m = true then torsoTDAssn (tds m) else 1)

/-- Pull out `torsoTDAssn (tds t)` from `torsoTDPrefixAssn S tds m` for any active internal `t < m`. -/
def torsoTDPrefixExcept (S : SBDState) (tds : ℕ → TorsoTDData) (t : ℕ) : ℕ → Assn
  | 0 => 1
  | m + 1 =>
    torsoTDPrefixExcept S tds t m *
    (if m ≠ t ∧ combineIsInt S m = true then torsoTDAssn (tds m) else 1)

lemma torsoTDPrefixAssn_split (S : SBDState) (tds : ℕ → TorsoTDData) {t m : ℕ}
    (htm : t < m) (hint : combineIsInt S t = true) :
    torsoTDPrefixAssn S tds m = torsoTDAssn (tds t) * torsoTDPrefixExcept S tds t m := by
  induction m with
  | zero => wr_omega
  | succ m ih =>
    simp only [torsoTDPrefixAssn, torsoTDPrefixExcept]
    rcases Nat.lt_succ_iff_lt_or_eq.mp htm with hlt | rfl
    · have hne : m ≠ t := by wr_omega
      rw [ih hlt]
      by_cases hm : combineIsInt S m = true
      · rw [ite_eq_left hm, ite_eq_left ⟨hne, hm⟩]; ac_rfl
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.2), mul_one, mul_one]
    · have heq : ∀ k ≤ t, torsoTDPrefixAssn S tds k = torsoTDPrefixExcept S tds t k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [torsoTDPrefixAssn, torsoTDPrefixExcept, ihk (by wr_omega)]
          have hne : k ≠ t := by wr_omega
          by_cases hk' : combineIsInt S k = true
          · rw [ite_eq_left hk', ite_eq_left ⟨hne, hk'⟩]
          · rw [ite_eq_right hk', ite_eq_right (fun h => hk' h.2)]
      rw [heq t le_rfl, ite_eq_left hint, ite_eq_right (fun h => h.1 rfl), mul_one]
      ac_rfl

/-- Active internal node numbers `< m` in ascending order. -/
def combineIntNums (S : SBDState) (m : ℕ) : List ℕ :=
  (List.range m).filter (combineIsInt S)

/-- Active internal tree-edge numbers `< m` in ascending order. -/
def combineIntTENums (S : SBDState) (m : ℕ) : List ℕ :=
  (List.range m).filter (combineIsIntTE S)

lemma combineIntNums_succ (S : SBDState) (m : ℕ) :
    combineIntNums S (m + 1) =
      combineIntNums S m ++ (if combineIsInt S m = true then [m] else []) := by
  simp only [combineIntNums, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]

lemma combineIntTENums_succ (S : SBDState) (m : ℕ) :
    combineIntTENums S (m + 1) =
      combineIntTENums S m ++ (if combineIsIntTE S m = true then [m] else []) := by
  simp only [combineIntTENums, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]

lemma combineIntNums_nodup (S : SBDState) (m : ℕ) : (combineIntNums S m).Nodup :=
  List.nodup_range.filter _

lemma combineIntTENums_nodup (S : SBDState) (m : ℕ) : (combineIntTENums S m).Nodup :=
  List.nodup_range.filter _

lemma mem_combineIntNums (S : SBDState) {m t : ℕ} :
    t ∈ combineIntNums S m ↔ t < m ∧ S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 := by
  simp [combineIntNums, combineIsInt]

lemma mem_combineIntTENums (S : SBDState) {m te : ℕ} :
    te ∈ combineIntTENums S m ↔
      te < m ∧ 1 ≤ te ∧ S.teActive.getD te 0 = 1 ∧
      S.nIsLeaf.getD (S.hNode.getD (2 * te) 0) 0 = 0 ∧
      S.nIsLeaf.getD (S.hNode.getD (2 * te + 1) 0) 0 = 0 := by
  simp [combineIntTENums, combineIsIntTE]

/-- Node offset in `D'` before processing node `m`: sum of `(tds t).Dt.k` over active internal
`t < m`. -/
def combineOffAt (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) : ℕ :=
  ((combineIntNums S m).map fun t => (tds t).Dt.k).sum

lemma combineOffAt_succ (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) :
    combineOffAt S tds (m + 1) =
      combineOffAt S tds m + (if combineIsInt S m = true then (tds m).Dt.k else 0) := by
  unfold combineOffAt
  rw [combineIntNums_succ, List.map_append, List.sum_append]
  split_ifs <;> simp

/-- Prefix sum of `f t` over active internal nodes `t < m`. -/
def combineIntSum (S : SBDState) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((combineIntNums S m).map f).sum

lemma combineIntSum_zero (S : SBDState) (f : ℕ → ℕ) : combineIntSum S f 0 = 0 := rfl

lemma combineIntSum_succ (S : SBDState) (f : ℕ → ℕ) (m : ℕ) :
    combineIntSum S f (m + 1) =
      combineIntSum S f m + (if combineIsInt S m = true then f m else 0) := by
  unfold combineIntSum
  rw [combineIntNums_succ, List.map_append, List.sum_append]
  split_ifs <;> simp

lemma combineIntSum_mono (S : SBDState) (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    combineIntSum S f a ≤ combineIntSum S f b := by
  induction b with
  | zero =>
    have : a = 0 := by wr_omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp hab with rfl | hle
    · exact le_rfl
    · rw [combineIntSum_succ]; have := ih hle; wr_omega

/-- Prefix sum of `f te` over active internal tree edges `te < m`. -/
def combineEdgeSum (S : SBDState) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((combineIntTENums S m).map f).sum

lemma combineEdgeSum_succ (S : SBDState) (f : ℕ → ℕ) (m : ℕ) :
    combineEdgeSum S f (m + 1) =
      combineEdgeSum S f m + (if combineIsIntTE S m = true then f m else 0) := by
  unfold combineEdgeSum
  rw [combineIntTENums_succ, List.map_append, List.sum_append]
  split_ifs <;> simp

lemma combineEdgeSum_mono (S : SBDState) (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    combineEdgeSum S f a ≤ combineEdgeSum S f b := by
  induction b with
  | zero =>
    have : a = 0 := by wr_omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp hab with rfl | hle
    · exact le_rfl
    · rw [combineEdgeSum_succ]; have := ih hle; wr_omega

/-- Total bag words of torso decompositions for active internal nodes `< m`. -/
def combineTorsoBagWords (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) : ℕ :=
  combineIntSum S (fun t => start (cliqBags (tds t).Dt) (tds t).Dt.k) m

/-- Total tree edges of torso decompositions for active internal nodes `< m`. -/
def combineTorsoEdgeCount (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) : ℕ :=
  combineIntSum S (fun t => (tds t).Dt.treeEdges.length) m

/-- Total `cliqInit` tank words for active internal nodes `< m`. -/
def combineCliqTankNeed (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) : ℕ :=
  combineIntSum S (fun t => (tds t).cliqNeed) m

/-- Total adhesion vertices over active internal tree edges `< m`. -/
def combineAdhBagWords (S : SBDState) (m : ℕ) : ℕ :=
  combineEdgeSum S (fun te => S.teAdhLen.getD te 0) m

/-- Total nodes `K'` of the stitched tree decomposition. -/
def combineOutNodes (S : SBDState) (tds : ℕ → TorsoTDData) : ℕ :=
  combineOffAt S tds S.nodeNext + (combineIntTENums S S.teNext).length

/-- Total bag words of the stitched tree decomposition. -/
def combineOutBagWords (S : SBDState) (tds : ℕ → TorsoTDData) : ℕ :=
  combineTorsoBagWords S tds S.nodeNext + combineAdhBagWords S S.teNext

/-- Total tree edges of the stitched tree decomposition. -/
def combineOutEdgeCount (S : SBDState) (tds : ℕ → TorsoTDData) : ℕ :=
  combineTorsoEdgeCount S tds S.nodeNext + 2 * (combineIntTENums S S.teNext).length

/-- The descriptor pointer table `[ (tds 0).layout.descP, ..., (tds (nodeNext-1)).layout.descP ]`. -/
def combineTDDescList (S : SBDState) (tds : ℕ → TorsoTDData) : List ℕ :=
  (List.range S.nodeNext).map fun t => (tds t).layout.descP

/-! ## Pure model of the stitched tree decomposition `combineOutTD` -/

/-- Relabelled bags of one torso decomposition `T`. -/
def relabelBags (T : TorsoTDData) : List (List ℕ) :=
  (List.range T.Dt.k).map fun u => (cliqBags T.Dt u).map fun v => T.vMap.getD v 0

/-- Shifted tree edges of one torso decomposition `T` at base node offset `base`. -/
def shiftTreeEdges (T : TorsoTDData) (base : ℕ) : List (ℕ × ℕ) :=
  T.Dt.treeEdges.map fun e => (base + e.1, base + e.2)

/-- Bags emitted by Phase 3 for active internal nodes `< m`. -/
def combineTorsoBagsPre (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) : List (List ℕ) :=
  (combineIntNums S m).flatMap fun t => relabelBags (tds t)

/-- Bags emitted by Phase 4 for active internal tree edges `< m`. -/
def combineAdhBagsPre (S : SBDState) (m : ℕ) : List (List ℕ) :=
  (combineIntTENums S m).map fun te => (S.teAdhSlots te).map fun s => S.aVert.getD s 0

/-- Tree edges emitted by Phase 3 for active internal nodes `< m`. -/
def combineTorsoEdgesPre (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) : List (ℕ × ℕ) :=
  (combineIntNums S m).flatMap fun t => shiftTreeEdges (tds t) (combineOffAt S tds t)

/-- Tree edges emitted by Phase 4 for active internal tree edges `< m`. -/
def combineAdhEdgesPre (S : SBDState) (tds : ℕ → TorsoTDData) (attHalf : List ℕ) (m : ℕ) :
    List (ℕ × ℕ) :=
  let base := combineOffAt S tds S.nodeNext
  ((combineIntTENums S m).zipIdx).flatMap fun p =>
    [(base + p.2, attHalf.getD (2 * p.1) 0), (base + p.2, attHalf.getD (2 * p.1 + 1) 0)]

/-- The exact `TreeDecomp` constructed by the four phases of Main Lemma 4.8. -/
def combineOutTD (S : SBDState) (tds : ℕ → TorsoTDData) (attHalf : List ℕ) : TreeDecomp where
  bags := combineTorsoBagsPre S tds S.nodeNext ++ combineAdhBagsPre S S.teNext
  treeEdges := combineTorsoEdgesPre S tds S.nodeNext ++ combineAdhEdgesPre S tds attHalf S.teNext

/-! ## Attachment validity predicate and Main Lemma 4.8 input preconditions -/

/-- For every active internal half-edge `h` belonging to internal node `t` on internal edge `te`,
`attHalf[h] = combineOffAt S tds t + c` for some `c < (tds t).Dt.k` whose mapped bag contains
every vertex of the stored adhesion `te`. -/
def CombineAttOk (S : SBDState) (tds : ℕ → TorsoTDData) (attHalf : List ℕ) : Prop :=
  ∀ te ∈ combineIntTENums S S.teNext,
    let x := S.hNode.getD (2 * te) 0
    let y := S.hNode.getD (2 * te + 1) 0
    (∃ c₁ < (tds x).Dt.k,
      attHalf.getD (2 * te) 0 = combineOffAt S tds x + c₁ ∧
      ∀ s ∈ S.teAdhSlots te,
        S.aVert.getD s 0 ∈ ((tds x).Dt.bag c₁).image (fun u => (tds x).vMap.getD u 0)) ∧
    (∃ c₂ < (tds y).Dt.k,
      attHalf.getD (2 * te + 1) 0 = combineOffAt S tds y + c₂ ∧
      ∀ s ∈ S.teAdhSlots te,
        S.aVert.getD s 0 ∈ ((tds y).Dt.bag c₂).image (fun u => (tds y).vMap.getD u 0))

/-- Full mathematical precondition of **Korhonen, Main Lemma 4.8** (`the:highlevel:leanimplication`)
on the stored superbranch decomposition `S` and per-torso decompositions `tds`. -/
structure CombineMainPre (G : HGraph ℕ ℕ) (PG : Graph) (k : ℕ) (S : SBDState)
    (tds : ℕ → TorsoTDData) : Prop where
  hVA : S.ValidAdh G
  hG_norm : G.IsNormal
  hPG_valid : PG.IsValid
  hPG_verts : Finset.range PG.n = G.verts
  hPG_adj : PG.adj = G.primalSimple
  hPG_pos : 0 < PG.n
  hk : 1 ≤ k
  hcapVG : PG.n ≤ S.capVG
  hInt_ne : 0 < (combineIntNums S S.nodeNext).length
  hInt_adh : ∀ x y : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj x y →
    2 ≤ hVA.1.toSBD.tree.degree x → 2 ≤ hVA.1.toSBD.tree.degree y →
    (hVA.1.toSBD.adh x y).card < k
  hInt_dwl : ∀ x y : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj x y →
    2 ≤ hVA.1.toSBD.tree.degree x → 2 ≤ hVA.1.toSBD.tree.degree y →
    G.IsDoublyWellLinked (hVA.1.toSBD.edgeSide x y)
  hTorso : ∀ t ∈ combineIntNums S S.nodeNext,
    let T := tds t
    ∃ (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1),
      let tN : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
      T.Pt.IsValid ∧
      T.vMap.length = T.Pt.n ∧
      (Finset.range T.Pt.n).image (fun u => T.vMap.getD u 0) = (hVA.1.toSBD.torso tN).verts ∧
      Set.InjOn (fun u => T.vMap.getD u 0) (Finset.range T.Pt.n) ∧
      (∀ u < T.Pt.n, ∀ v < T.Pt.n,
        T.Pt.adj.Adj u v ↔ (hVA.1.toSBD.torso tN).primalSimple.Adj (T.vMap.getD u 0) (T.vMap.getD v 0)) ∧
      T.Dt.IsLean T.Pt k ∧
      TreeAdj T.Dt T.Tadj

/-! ## Bridge from `CombineMainPre` + `CombineAttOk` to `CombineSpec` -/

lemma relabelBags_length (T : TorsoTDData) : (relabelBags T).length = T.Dt.k := by
  simp [relabelBags]

lemma combineTorsoBagsPre_length (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) :
    (combineTorsoBagsPre S tds m).length = combineOffAt S tds m := by
  unfold combineTorsoBagsPre combineOffAt
  rw [List.length_flatMap]
  congr 1
  exact List.map_congr_left fun t _ => relabelBags_length (tds t)

lemma combineAdhBagsPre_length (S : SBDState) (m : ℕ) :
    (combineAdhBagsPre S m).length = (combineIntTENums S m).length := by
  simp [combineAdhBagsPre]

lemma combineOutTD_k (S : SBDState) (tds : ℕ → TorsoTDData) (attHalf : List ℕ) :
    (combineOutTD S tds attHalf).k = combineOutNodes S tds := by
  simp [combineOutTD, TreeDecomp.k, combineOutNodes, combineTorsoBagsPre_length, combineAdhBagsPre_length]

lemma combineTorsoEdgesPre_length (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) :
    (combineTorsoEdgesPre S tds m).length = combineTorsoEdgeCount S tds m := by
  unfold combineTorsoEdgesPre combineTorsoEdgeCount combineIntSum
  rw [List.length_flatMap]
  congr 1
  exact List.map_congr_left fun t _ => by simp [shiftTreeEdges]

lemma combineAdhEdgesPre_length (S : SBDState) (tds : ℕ → TorsoTDData) (attHalf : List ℕ) (m : ℕ) :
    (combineAdhEdgesPre S tds attHalf m).length = 2 * (combineIntTENums S m).length := by
  unfold combineAdhEdgesPre
  rw [List.length_flatMap]
  have hmap : (((combineIntTENums S m).zipIdx).map fun _ => 2) =
      List.replicate (combineIntTENums S m).length 2 := by
    rw [List.map_const', List.length_zipIdx]
  change ((((combineIntTENums S m).zipIdx).map fun _ => 2)).sum = _
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

lemma combineOutTD_edges_length (S : SBDState) (tds : ℕ → TorsoTDData) (attHalf : List ℕ) :
    (combineOutTD S tds attHalf).treeEdges.length = combineOutEdgeCount S tds := by
  simp [combineOutTD, combineOutEdgeCount, combineTorsoEdgesPre_length, combineAdhEdgesPre_length]

/-- Exact sum of bag lengths in `combineTorsoBagsPre`. -/
lemma combineTorsoBagsPre_sum_len (S : SBDState) (tds : ℕ → TorsoTDData) (m : ℕ) :
    ((combineTorsoBagsPre S tds m).map List.length).sum = combineTorsoBagWords S tds m := by
  unfold combineTorsoBagsPre combineTorsoBagWords combineIntSum
  induction (combineIntNums S m) with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    have h1 : (relabelBags (tds t)).map List.length =
        (List.range (tds t).Dt.k).map (fun u => (cliqBags (tds t).Dt u).length) := by
      simp [relabelBags]
    rw [h1]; rfl

/-- Exact sum of bag lengths in `combineAdhBagsPre` (when `S.Valid G`). -/
lemma combineAdhBagsPre_sum_len {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) (m : ℕ)
    (hm : m ≤ S.teNext) :
    ((combineAdhBagsPre S m).map List.length).sum = combineAdhBagWords S m := by
  unfold combineAdhBagsPre combineAdhBagWords combineEdgeSum
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun te hte => ?_
  rw [mem_combineIntTENums] at hte
  have hact : S.isActiveTE te := ⟨hte.2.1, lt_of_lt_of_le hte.1 hm, hte.2.2.1⟩
  simp only [Function.comp_def, List.length_map, (hV.adh_sll te hact).2.1]

/-- For an index `i < (combineIntNums S m).length`, the prefix offset of `combineIntNums[i]` equals
`combineOffAt S tds (combineIntNums[i])`. -/
lemma combineOffAt_eq_take_sum (S : SBDState) (tds : ℕ → TorsoTDData) {m i : ℕ}
    (hi : i < (combineIntNums S m).length) :
    combineOffAt S tds ((combineIntNums S m)[i]'hi) =
      (((combineIntNums S m).take i).map fun t => (tds t).Dt.k).sum := by
  have htake : combineIntNums S ((combineIntNums S m)[i]'hi) = (combineIntNums S m).take i := by
    -- `combineIntNums S m` is strictly increasing!
    have hsorted : (combineIntNums S m).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    have hmem_t := (mem_combineIntNums S).mp (List.getElem_mem hi)
    have hlt_m : (combineIntNums S m)[i]'hi ≤ m := le_of_lt hmem_t.1
    -- Any element `< combineIntNums[i]` in `combineIntNums S m` occurs before index `i`, and vice versa.
    wr_set t := (combineIntNums S m)[i]'hi
    have hlt_m' : t ≤ m := hlt_m
    have hsub : combineIntNums S m =
        combineIntNums S t ++ ((List.range' t (m - t)).filter (combineIsInt S)) := by
      unfold combineIntNums
      rw [← List.filter_append]
      congr 1
      apply List.ext_getElem
      · simp; wr_omega
      · intro j hj1 hj2
        simp only [List.getElem_range]
        by_cases hjt : j < t
        · rw [List.getElem_append_left (by simp; exact hjt), List.getElem_range]
        · rw [List.getElem_append_right (by simp; wr_omega)]
          simp only [List.length_range, List.getElem_range']; wr_omega
    wr_set L₁ := combineIntNums S t
    wr_set L₂ := (List.range' t (m - t)).filter (combineIsInt S)
    have hL₁_lt : ∀ x ∈ L₁, x < t := fun x hx => ((mem_combineIntNums S).mp hx).1
    have hL₂_ge : ∀ x ∈ L₂, t ≤ x := fun x hx => by
      have hm' := (List.mem_filter.mp hx).1
      rw [List.mem_range'] at hm'; wr_omega
    have hlen : L₁.length = i := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 0 < L₂.length := by rw [hsub, List.length_append] at hi; wr_omega
        have h0_lt : (combineIntNums S m)[L₁.length]'(by rw [hsub, List.length_append]; wr_omega) < t :=
          List.pairwise_iff_getElem.mp hsorted L₁.length i (by rw [hsub, List.length_append]; wr_omega) hi hlt
        have h0_eq : (combineIntNums S m)[L₁.length]'(by rw [hsub, List.length_append]; wr_omega) = L₂[0]'hpos := by
          conv_lhs => simp only [hsub]
          rw [List.getElem_append_right le_rfl]; simp
        have h0_ge := hL₂_ge _ (List.getElem_mem hpos)
        wr_omega
      · have hteq : t = L₁[i]'hgt := by
          change (combineIntNums S m)[i]'hi = L₁[i]'hgt
          conv_lhs => simp only [hsub]
          exact List.getElem_append_left hgt
        have hmem : t ∈ L₁ := hteq ▸ List.getElem_mem hgt
        exact Nat.lt_irrefl t (hL₁_lt t hmem)
    rw [hsub, List.take_left' hlen]
  unfold combineOffAt
  rw [htake]

/-- Looking up a torso bag inside `combineTorsoBagsPre`. -/
lemma combineTorsoBagsPre_getElem (S : SBDState) (tds : ℕ → TorsoTDData) {m i u : ℕ}
    (hi : i < (combineIntNums S m).length)
    (hu : u < (tds ((combineIntNums S m)[i]'hi)).Dt.k)
    (hidx : combineOffAt S tds ((combineIntNums S m)[i]'hi) + u < (combineTorsoBagsPre S tds m).length) :
    (combineTorsoBagsPre S tds m)[combineOffAt S tds ((combineIntNums S m)[i]'hi) + u]'hidx =
      (cliqBags (tds ((combineIntNums S m)[i]'hi)).Dt u).map
        fun v => (tds ((combineIntNums S m)[i]'hi)).vMap.getD v 0 := by
  have hdecomp : combineIntNums S m =
      (combineIntNums S m).take i ++ (combineIntNums S m)[i]'hi :: (combineIntNums S m).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i (combineIntNums S m)]
    rw [List.drop_eq_getElem_cons hi]
  have hpre_len : (((combineIntNums S m).take i).flatMap fun t => relabelBags (tds t)).length =
      combineOffAt S tds ((combineIntNums S m)[i]'hi) := by
    rw [List.length_flatMap, combineOffAt_eq_take_sum S tds hi]
    congr 1
    exact List.map_congr_left fun t _ => relabelBags_length (tds t)
  have hflat : combineTorsoBagsPre S tds m =
      (((combineIntNums S m).take i).flatMap fun t => relabelBags (tds t)) ++
      relabelBags (tds ((combineIntNums S m)[i]'hi)) ++
      (((combineIntNums S m).drop (i + 1)).flatMap fun t => relabelBags (tds t)) := by
    unfold combineTorsoBagsPre
    conv_lhs => rw [hdecomp]
    rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hlen_mid : (relabelBags (tds ((combineIntNums S m)[i]'hi))).length =
      (tds ((combineIntNums S m)[i]'hi)).Dt.k := relabelBags_length _
  have h1 : combineOffAt S tds ((combineIntNums S m)[i]'hi) + u <
      ((((combineIntNums S m).take i).flatMap fun t => relabelBags (tds t)) ++
        relabelBags (tds ((combineIntNums S m)[i]'hi))).length := by
    rw [List.length_append, hpre_len, hlen_mid]; wr_omega
  have hget1 : (combineTorsoBagsPre S tds m)[combineOffAt S tds ((combineIntNums S m)[i]'hi) + u]'hidx =
      ((((combineIntNums S m).take i).flatMap fun t => relabelBags (tds t)) ++
        relabelBags (tds ((combineIntNums S m)[i]'hi)) ++
        (((combineIntNums S m).drop (i + 1)).flatMap fun t => relabelBags (tds t)))[
        combineOffAt S tds ((combineIntNums S m)[i]'hi) + u]'(hflat ▸ hidx) := by
    simp only [hflat]
  rw [hget1, List.getElem_append_left h1, List.getElem_append_right (by rw [hpre_len]; wr_omega)]
  have hsub0 : combineOffAt S tds ((combineIntNums S m)[i]'hi) + u -
      (((combineIntNums S m).take i).flatMap fun t => relabelBags (tds t)).length = u := by
    rw [hpre_len]; wr_omega
  rw [show (relabelBags (tds ((combineIntNums S m)[i]'hi)))[
      combineOffAt S tds ((combineIntNums S m)[i]'hi) + u -
      (((combineIntNums S m).take i).flatMap fun t => relabelBags (tds t)).length]'_ =
      (relabelBags (tds ((combineIntNums S m)[i]'hi)))[u]'(by rw [hlen_mid]; exact hu) by
    congr 1]
  simp only [relabelBags, List.getElem_map, List.getElem_range]

/-- **Correctness of `combineOutTD`**: instantiating `CombineSpec` proves that
`combineOutTD S tds attHalf` is a `k`-lean tree decomposition of `PG`! -/
theorem combineOutTD_isLean {G : HGraph ℕ ℕ} {PG : Graph} {k : ℕ} {S : SBDState}
    {tds : ℕ → TorsoTDData} {attHalf : List ℕ}
    (hPre : CombineMainPre G PG k S tds)
    (hAtt : CombineAttOk S tds attHalf) :
    (combineOutTD S tds attHalf).IsLean PG k := by
  classical
  have hVA := hPre.hVA
  have hV := hVA.1
  let 𝒯 := hV.toSBD
  -- Map `combineIntNums S S.nodeNext` to `List 𝒯.ι`.
  have hInt_act : ∀ t ∈ combineIntNums S S.nodeNext, t < S.capN ∧ S.nActive.getD t 0 = 1 := by
    intro t ht
    rw [mem_combineIntNums] at ht
    exact ⟨lt_of_lt_of_le ht.1 hV.nodeNext_le, ht.2.1⟩
  have hdeg_ge2 : ∀ x : 𝒯.ι, S.nIsLeaf.getD x.1 0 = 0 → 2 ≤ 𝒯.tree.degree x := by
    intro x h0
    have hnot : ¬ S.activeTree.degree x ≤ 1 := fun hle => by
      have := (hV.leaf_flag x).1.mpr hle; wr_omega
    change 2 ≤ S.activeTree.degree x; wr_omega
  have hleaf_zero : ∀ x : 𝒯.ι, 2 ≤ 𝒯.tree.degree x → S.nIsLeaf.getD x.1 0 = 0 := by
    intro x hdeg
    have hdeg' : ¬ S.activeTree.degree x ≤ 1 := by
      have : 2 ≤ S.activeTree.degree x := hdeg
      wr_omega
    have hne1 : S.nIsLeaf.getD x.1 0 ≠ 1 := fun h => hdeg' ((hV.leaf_flag x).1.mp h)
    rcases (hV.leaf_flag x).2 with h | h <;> wr_omega
  let intNodes : List 𝒯.ι :=
    (combineIntNums S S.nodeNext).attach.map fun ⟨t, ht⟩ => ⟨t, (hInt_act t ht).1, (hInt_act t ht).2⟩
  have hintNodes_len : intNodes.length = (combineIntNums S S.nodeNext).length := by
    change ((combineIntNums S S.nodeNext).attach.map _).length = _
    rw [List.length_map, List.length_attach]
  have hintNodes_get : ∀ i (hi : i < intNodes.length),
      (intNodes[i]'hi).1 = (combineIntNums S S.nodeNext)[i]'(hintNodes_len ▸ hi) := by
    intro i hi
    change (((combineIntNums S S.nodeNext).attach.map _)[i]'hi).1 = _
    rw [List.getElem_map, List.getElem_attach]
  have hInt_nodup : intNodes.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have hv := congrArg Subtype.val hab
    rw [hintNodes_get a.1 a.2, hintNodes_get b.1 b.2] at hv
    have hinj := List.nodup_iff_injective_getElem.mp (combineIntNums_nodup S S.nodeNext)
    have hfeq : (⟨a.1, hintNodes_len ▸ a.2⟩ : Fin (combineIntNums S S.nodeNext).length) =
        ⟨b.1, hintNodes_len ▸ b.2⟩ := hinj hv
    exact Fin.ext (Fin.mk.inj hfeq)
  have hInt_mem : ∀ t : 𝒯.ι, t ∈ intNodes ↔ 2 ≤ 𝒯.tree.degree t := by
    intro t
    constructor
    · intro hm
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hm
      rw [mem_combineIntNums] at hx
      exact hdeg_ge2 _ hx.2.2
    · intro hdeg
      have ht_lt : t.1 < S.nodeNext := hV.active_lt t.1 t.2.1 t.2.2
      have ht_nl : S.nIsLeaf.getD t.1 0 = 0 := hleaf_zero t hdeg
      have hmem : t.1 ∈ combineIntNums S S.nodeNext := (mem_combineIntNums S).mpr ⟨ht_lt, t.2.2, ht_nl⟩
      exact List.mem_map.mpr ⟨⟨t.1, hmem⟩, List.mem_attach _ _, Subtype.ext rfl⟩
  -- Map `combineIntTENums S S.teNext` to `List (𝒯.ι × 𝒯.ι)`.
  have hTE_act : ∀ te ∈ combineIntTENums S S.teNext, S.isActiveTE te := by
    intro te hte
    rw [mem_combineIntTENums] at hte
    exact ⟨hte.2.1, hte.1, hte.2.2.1⟩
  let intEdges : List (𝒯.ι × 𝒯.ι) :=
    (combineIntTENums S S.teNext).attach.map fun ⟨te, hte⟩ =>
      have hv := hV.te_valid te (hTE_act te hte)
      (⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hv.1 hV.nodeNext_le, hv.2.1⟩,
       ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv.2.2.1 hV.nodeNext_le, hv.2.2.2.1⟩)
  have hintEdges_len : intEdges.length = (combineIntTENums S S.teNext).length := by
    simp only [intEdges, List.length_map, List.length_attach]
  have hintEdges_get : ∀ j (hj : j < intEdges.length),
      let te := (combineIntTENums S S.teNext)[j]'(hintEdges_len ▸ hj)
      (intEdges[j]'hj).1.1 = S.hNode.getD (2 * te) 0 ∧
      (intEdges[j]'hj).2.1 = S.hNode.getD (2 * te + 1) 0 := by
    intro j hj
    simp only [intEdges, List.getElem_map, List.getElem_attach, and_self]
  have hEdge_int : ∀ e ∈ intEdges, 𝒯.tree.Adj e.1 e.2 ∧ 2 ≤ 𝒯.tree.degree e.1 ∧ 2 ≤ 𝒯.tree.degree e.2 := by
    intro e he
    obtain ⟨⟨te, hte⟩, _, rfl⟩ := List.mem_map.mp he
    have hact := hTE_act te hte
    have hv := hV.te_valid te hact
    have hte' := (mem_combineIntTENums S).mp hte
    refine ⟨⟨fun h => hv.2.2.2.2.1 (congrArg Subtype.val h), te, hact, Or.inl ⟨rfl, rfl⟩⟩,
      hdeg_ge2 _ hte'.2.2.2.1, hdeg_ge2 _ hte'.2.2.2.2⟩
  have hEdge_nodup : (intEdges.map fun e => s(e.1, e.2)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.1 < intEdges.length := by simpa using a.2
    have hb : b.1 < intEdges.length := by simpa using b.2
    have hsym : s((intEdges[a.1]'ha).1, (intEdges[a.1]'ha).2) =
        s((intEdges[b.1]'hb).1, (intEdges[b.1]'hb).2) := by simpa using hab
    let te1 := (combineIntTENums S S.teNext)[a.1]'(hintEdges_len ▸ ha)
    let te2 := (combineIntTENums S S.teNext)[b.1]'(hintEdges_len ▸ hb)
    have hte1_act : S.isActiveTE te1 := hTE_act te1 (List.getElem_mem _)
    have hte2_act : S.isActiveTE te2 := hTE_act te2 (List.getElem_mem _)
    obtain ⟨hu1_lt, hu1_act, hv1_lt, hv1_act, _, hopp10, hopp11, hedge10, hedge11⟩ := hV.te_valid te1 hte1_act
    obtain ⟨hu2_lt, hu2_act, hv2_lt, hv2_act, _, hopp20, hopp21, hedge20, hedge21⟩ := hV.te_valid te2 hte2_act
    have hg1 := hintEdges_get a.1 ha
    have hg2 := hintEdges_get b.1 hb
    have hte_eq : te1 = te2 := by
      have hu1_cap : S.hNode.getD (2 * te1) 0 < S.capN := lt_of_lt_of_le hu1_lt hV.nodeNext_le
      have hdll := hV.node_dll _ hu1_cap hu1_act
      have hh1_mem : 2 * te1 ∈ S.nodeHalfEdges (S.hNode.getD (2 * te1) 0) :=
        (hdll.2.2.1 _).mpr ⟨⟨hedge10.symm ▸ hte1_act, Or.inl (by rw [hedge10])⟩, rfl⟩
      rcases Sym2.eq_iff.mp hsym with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · have hp1 : S.hNode.getD (2 * te1) 0 = S.hNode.getD (2 * te2) 0 := by
          rw [← hg1.1, ← hg2.1]; exact congrArg Subtype.val p1
        have hp2 : S.hNode.getD (2 * te1 + 1) 0 = S.hNode.getD (2 * te2 + 1) 0 := by
          rw [← hg1.2, ← hg2.2]; exact congrArg Subtype.val p2
        have hh2_mem : 2 * te2 ∈ S.nodeHalfEdges (S.hNode.getD (2 * te1) 0) :=
          (hdll.2.2.1 _).mpr ⟨⟨hedge20.symm ▸ hte2_act, Or.inl (by rw [hedge20])⟩, hp1.symm⟩
        have hheq := hdll.2.2.2 (2 * te1) hh1_mem (2 * te2) hh2_mem
          (by rw [hopp10, hopp20]; exact hp2)
        wr_omega
      · have hp1 : S.hNode.getD (2 * te1) 0 = S.hNode.getD (2 * te2 + 1) 0 := by
          rw [← hg1.1, ← hg2.2]; exact congrArg Subtype.val p1
        have hp2 : S.hNode.getD (2 * te1 + 1) 0 = S.hNode.getD (2 * te2) 0 := by
          rw [← hg1.2, ← hg2.1]; exact congrArg Subtype.val p2
        have hh2_mem : 2 * te2 + 1 ∈ S.nodeHalfEdges (S.hNode.getD (2 * te1) 0) :=
          (hdll.2.2.1 _).mpr ⟨⟨hedge21.symm ▸ hte2_act, Or.inr (by rw [hedge21])⟩, hp1.symm⟩
        have hheq := hdll.2.2.2 (2 * te1) hh1_mem (2 * te2 + 1) hh2_mem
          (by rw [hopp10, hopp21]; exact hp2)
        wr_omega
    have hinj := List.nodup_iff_injective_getElem.mp (combineIntTENums_nodup S S.teNext)
    have hfeq : (⟨a.1, hintEdges_len ▸ ha⟩ : Fin (combineIntTENums S S.teNext).length) =
        ⟨b.1, hintEdges_len ▸ hb⟩ := hinj hte_eq
    exact Fin.ext (Fin.mk.inj hfeq)
  have hEdge_cover : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
      ∃ e ∈ intEdges, s(e.1, e.2) = s(x, y) := by
    intro x y ⟨_, te, hte, hor⟩ hx hy
    have hx_nl : S.nIsLeaf.getD x.1 0 = 0 := hleaf_zero x hx
    have hy_nl : S.nIsLeaf.getD y.1 0 = 0 := hleaf_zero y hy
    have hte_mem : te ∈ combineIntTENums S S.teNext := by
      rw [mem_combineIntTENums]
      rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨hte.2.1, hte.1, hte.2.2, h0.symm ▸ hx_nl, h1.symm ▸ hy_nl⟩
      · exact ⟨hte.2.1, hte.1, hte.2.2, h0.symm ▸ hy_nl, h1.symm ▸ hx_nl⟩
    refine ⟨_, List.mem_map.mpr ⟨⟨te, hte_mem⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h0, Subtype.ext h1⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h0, Subtype.ext h1⟩)
  -- Extract `att1`, `att2` from `hAtt`.
  let att1 : ℕ → ℕ := fun j =>
    if hj : j < (combineIntTENums S S.teNext).length then
      (hAtt _ (List.getElem_mem hj)).1.choose
    else 0
  let att2 : ℕ → ℕ := fun j =>
    if hj : j < (combineIntTENums S S.teNext).length then
      (hAtt _ (List.getElem_mem hj)).2.choose
    else 0
  let off : ℕ → ℕ := fun i => (((combineIntNums S S.nodeNext).take i).map fun t => (tds t).Dt.k).sum
  have hoff_eq : ∀ i (hi : i < intNodes.length),
      off i = combineOffAt S tds (intNodes[i]'hi).1 := by
    intro i hi
    rw [hintNodes_get i hi, combineOffAt_eq_take_sum S tds (hintNodes_len ▸ hi)]
  have hoff_full : off intNodes.length = combineOffAt S tds S.nodeNext := by
    simp only [off, hintNodes_len, List.take_length, combineOffAt]
  have hOff_mono : ∀ {a b}, a ≤ b → b ≤ intNodes.length → off a ≤ off b := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by wr_omega
      subst this; exact le_rfl
    | succ b ih =>
      rcases Nat.le_succ_iff_eq_or_le.mp hab with rfl | hle
      · exact le_rfl
      · have hb_lt : b < (combineIntNums S S.nodeNext).length := by wr_omega
        have hstep : off (b + 1) = off b + (tds ((combineIntNums S S.nodeNext)[b]'hb_lt)).Dt.k := by
          simp only [off, List.take_add_one, List.getElem?_eq_getElem hb_lt, Option.toList_some,
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have := ih hle (by wr_omega)
        wr_omega
  have hoff_lt_full : ∀ i (hi : i < intNodes.length) (u : ℕ),
      u < (tds (intNodes[i]'hi).1).Dt.k → off i + u < off intNodes.length := by
    intro i hi u hu
    have hi' : i < (combineIntNums S S.nodeNext).length := hintNodes_len ▸ hi
    have hstep : off (i + 1) = off i + (tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.k := by
      simp only [off, List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h1 : off i + u < off (i + 1) := by rw [hstep, ← hintNodes_get i hi]; wr_omega
    exact lt_of_lt_of_le h1 (hOff_mono (by wr_omega) le_rfl)
  -- Membership characterization of `combineOutTD.treeEdges`.
  have hmem_te : ∀ e : ℕ × ℕ, e ∈ (combineOutTD S tds attHalf).treeEdges ↔
      (∃ (i : ℕ) (hi : i < intNodes.length) (e₀ : ℕ × ℕ),
        e₀ ∈ (tds (intNodes[i]'hi).1).Dt.treeEdges ∧
        e = (off i + e₀.1, off i + e₀.2)) ∨
      (∃ (j : ℕ) (hj : j < intEdges.length) (i₁ : ℕ) (hi₁ : i₁ < intNodes.length),
        intNodes[i₁]'hi₁ = (intEdges[j]'hj).1 ∧
        e = (off intNodes.length + j, off i₁ + att1 j)) ∨
      (∃ (j : ℕ) (hj : j < intEdges.length) (i₂ : ℕ) (hi₂ : i₂ < intNodes.length),
        intNodes[i₂]'hi₂ = (intEdges[j]'hj).2 ∧
        e = (off intNodes.length + j, off i₂ + att2 j)) := by
    intro e
    simp only [combineOutTD, List.mem_append, combineTorsoEdgesPre, combineAdhEdgesPre,
      List.mem_flatMap, shiftTreeEdges, List.mem_map]
    constructor
    · rintro (⟨t, ht_mem, e₀, he₀, rfl⟩ | ⟨⟨te, j⟩, hzj, hpair⟩)
      · left
        obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp ht_mem
        have hi : i < intNodes.length := hintNodes_len.symm ▸ hi'
        refine ⟨i, hi, e₀, by rw [hintNodes_get i hi]; exact he₀, ?_⟩
        rw [hoff_eq i hi, hintNodes_get i hi]
      · right
        rw [List.mem_zipIdx_iff_getElem?] at hzj
        have hj' : j < (combineIntTENums S S.teNext).length := by
          by_contra hge
          have hnone : (combineIntTENums S S.teNext)[j]? = none := List.getElem?_eq_none (by wr_omega)
          rw [hnone] at hzj; cases hzj
        have hte_eq : (combineIntTENums S S.teNext)[j]'hj' = te := by
          have := hzj; rw [List.getElem?_eq_getElem hj'] at this; exact Option.some.inj this
        have hj : j < intEdges.length := hintEdges_len.symm ▸ hj'
        have hte_spec := hAtt te (hte_eq ▸ List.getElem_mem hj')
        have he_int := hEdge_int _ (List.getElem_mem hj)
        have hg := hintEdges_get j hj
        rw [List.mem_cons, List.mem_singleton] at hpair
        rcases hpair with rfl | rfl
        · left
          have hmem1 : (intEdges[j]'hj).1 ∈ intNodes := (hInt_mem _).mpr he_int.2.1
          obtain ⟨i₁, hi₁, h1eq⟩ := List.mem_iff_getElem.mp hmem1
          refine ⟨j, hj, i₁, hi₁, h1eq, ?_⟩
          have h1val : (intNodes[i₁]'hi₁).1 = S.hNode.getD (2 * te) 0 := by
            rw [h1eq, hg.1, hte_eq]
          have hatt1_eq : attHalf.getD (2 * te) 0 = off i₁ + att1 j := by
            rw [hoff_eq i₁ hi₁, h1val]
            have hc := (hAtt _ (List.getElem_mem hj')).1.choose_spec.2.1
            simp only [att1, dite_eq_left hj']
            rw [← hte_eq]; exact hc
          rw [hoff_full, hatt1_eq]
        · right
          have hmem2 : (intEdges[j]'hj).2 ∈ intNodes := (hInt_mem _).mpr he_int.2.2
          obtain ⟨i₂, hi₂, h2eq⟩ := List.mem_iff_getElem.mp hmem2
          refine ⟨j, hj, i₂, hi₂, h2eq, ?_⟩
          have h2val : (intNodes[i₂]'hi₂).1 = S.hNode.getD (2 * te + 1) 0 := by
            rw [h2eq, hg.2, hte_eq]
          have hatt2_eq : attHalf.getD (2 * te + 1) 0 = off i₂ + att2 j := by
            rw [hoff_eq i₂ hi₂, h2val]
            have hc := (hAtt _ (List.getElem_mem hj')).2.choose_spec.2.1
            simp only [att2, dite_eq_left hj']
            rw [← hte_eq]; exact hc
          rw [hoff_full, hatt2_eq]
    · rintro (⟨i, hi, e₀, he₀, rfl⟩ | ⟨j, hj, i₁, hi₁, h1eq, rfl⟩ | ⟨j, hj, i₂, hi₂, h2eq, rfl⟩)
      · left
        have hi' : i < (combineIntNums S S.nodeNext).length := hintNodes_len ▸ hi
        refine ⟨(combineIntNums S S.nodeNext)[i]'hi', List.getElem_mem hi', e₀,
          by rwa [← hintNodes_get i hi], ?_⟩
        rw [hoff_eq i hi, hintNodes_get i hi]
      · right
        have hj' : j < (combineIntTENums S S.teNext).length := hintEdges_len ▸ hj
        let te := (combineIntTENums S S.teNext)[j]'hj'
        refine ⟨(te, j), ?_, ?_⟩
        · rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hj']
        · have hg := hintEdges_get j hj
          have h1val : (intNodes[i₁]'hi₁).1 = S.hNode.getD (2 * te) 0 := by rw [h1eq, hg.1]
          have hatt1_eq : attHalf.getD (2 * te) 0 = off i₁ + att1 j := by
            rw [hoff_eq i₁ hi₁, h1val]
            have hc := (hAtt _ (List.getElem_mem hj')).1.choose_spec.2.1
            simp only [att1, dite_eq_left hj']; exact hc
          rw [hoff_full, ← hatt1_eq]
          exact List.mem_cons_self
      · right
        have hj' : j < (combineIntTENums S S.teNext).length := hintEdges_len ▸ hj
        let te := (combineIntTENums S S.teNext)[j]'hj'
        refine ⟨(te, j), ?_, ?_⟩
        · rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hj']
        · have hg := hintEdges_get j hj
          have h2val : (intNodes[i₂]'hi₂).1 = S.hNode.getD (2 * te + 1) 0 := by rw [h2eq, hg.2]
          have hatt2_eq : attHalf.getD (2 * te + 1) 0 = off i₂ + att2 j := by
            rw [hoff_eq i₂ hi₂, h2val]
            have hc := (hAtt _ (List.getElem_mem hj')).2.choose_spec.2.1
            simp only [att2, dite_eq_left hj']; exact hc
          rw [hoff_full, ← hatt2_eq]
          exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  -- Extract per-torso hypotheses cleanly on `intNodes`.
  have hTorso_int : ∀ t : 𝒯.ι, t ∈ intNodes →
      let T := tds t.1
      T.Pt.IsValid ∧
      T.vMap.length = T.Pt.n ∧
      (Finset.range T.Pt.n).image (fun u => T.vMap.getD u 0) = (𝒯.torso t).verts ∧
      Set.InjOn (fun u => T.vMap.getD u 0) (Finset.range T.Pt.n) ∧
      (∀ u < T.Pt.n, ∀ v < T.Pt.n,
        T.Pt.adj.Adj u v ↔ (𝒯.torso t).primalSimple.Adj (T.vMap.getD u 0) (T.vMap.getD v 0)) ∧
      T.Dt.IsLean T.Pt k ∧
      TreeAdj T.Dt T.Tadj := by
    intro t ht
    have ht_num : t.1 ∈ combineIntNums S S.nodeNext := by
      obtain ⟨⟨x, hx⟩, _, hxt⟩ := List.mem_map.mp ht
      have : x = t.1 := congrArg Subtype.val hxt
      rwa [← this]
    obtain ⟨ht_cap, ht_act, hrest⟩ := hPre.hTorso t.1 ht_num
    have hteq : (⟨t.1, ht_cap, ht_act⟩ : S.ActiveNode) = t := Subtype.ext rfl
    rw [hteq] at hrest
    exact hrest
  -- Helper: stored adhesion of `intEdges[j]` equals `𝒯.adh (intEdges[j]).1 (intEdges[j]).2`.
  have hAdh_eq : ∀ j (hj : j < intEdges.length),
      ((S.teAdhSlots ((combineIntTENums S S.teNext)[j]'(hintEdges_len ▸ hj))).map
        (fun a => S.aVert.getD a 0)).toFinset =
      𝒯.adh (intEdges[j]'hj).1 (intEdges[j]'hj).2 := by
    intro j hj
    wr_set te := (combineIntTENums S S.teNext)[j]'(hintEdges_len ▸ hj)
    have hact : S.isActiveTE te := hTE_act te (List.getElem_mem _)
    have hadh := hVA.2 te hact
    have hg := hintEdges_get j hj
    have h1 : (⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV.te_valid te hact).1 hV.nodeNext_le,
        (hV.te_valid te hact).2.1⟩ : S.ActiveNode) = (intEdges[j]'hj).1 :=
      Subtype.ext hg.1.symm
    have h2 : (⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le (hV.te_valid te hact).2.2.1 hV.nodeNext_le,
        (hV.te_valid te hact).2.2.2.1⟩ : S.ActiveNode) = (intEdges[j]'hj).2 :=
      Subtype.ext hg.2.symm
    rw [h1, h2] at hadh
    exact hadh
  -- Attachment node properties.
  have hAtt1_lt : ∀ j (hj : j < intEdges.length), att1 j < (tds (intEdges[j]'hj).1.1).Dt.k := by
    intro j hj
    have hj' : j < (combineIntTENums S S.teNext).length := hintEdges_len ▸ hj
    have hg := hintEdges_get j hj
    simp only [att1, dite_eq_left hj', hg.1]
    exact (hAtt _ (List.getElem_mem hj')).1.choose_spec.1
  have hAtt2_lt : ∀ j (hj : j < intEdges.length), att2 j < (tds (intEdges[j]'hj).2.1).Dt.k := by
    intro j hj
    have hj' : j < (combineIntTENums S S.teNext).length := hintEdges_len ▸ hj
    have hg := hintEdges_get j hj
    simp only [att2, dite_eq_left hj', hg.2]
    exact (hAtt _ (List.getElem_mem hj')).2.choose_spec.1
  have hAtt1_sub : ∀ j (hj : j < intEdges.length),
      𝒯.adh (intEdges[j]'hj).1 (intEdges[j]'hj).2 ⊆
        ((tds (intEdges[j]'hj).1.1).Dt.bag (att1 j)).image (fun u => (tds (intEdges[j]'hj).1.1).vMap.getD u 0) := by
    intro j hj v hv
    rw [← hAdh_eq j hj, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    have hj' : j < (combineIntTENums S S.teNext).length := hintEdges_len ▸ hj
    have hg := hintEdges_get j hj
    simp only [att1, dite_eq_left hj', hg.1]
    exact (hAtt _ (List.getElem_mem hj')).1.choose_spec.2.2 s hs
  have hAtt2_sub : ∀ j (hj : j < intEdges.length),
      𝒯.adh (intEdges[j]'hj).1 (intEdges[j]'hj).2 ⊆
        ((tds (intEdges[j]'hj).2.1).Dt.bag (att2 j)).image (fun u => (tds (intEdges[j]'hj).2.1).vMap.getD u 0) := by
    intro j hj v hv
    rw [← hAdh_eq j hj, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    have hj' : j < (combineIntTENums S S.teNext).length := hintEdges_len ▸ hj
    have hg := hintEdges_get j hj
    simp only [att2, dite_eq_left hj', hg.2]
    exact (hAtt _ (List.getElem_mem hj')).2.choose_spec.2.2 s hs
  -- Offset recurrence.
  have hoff_succ : ∀ i (hi : i < intNodes.length),
      off (i + 1) = off i + (tds (intNodes[i]'hi).1).Dt.k := by
    intro i hi
    have hi' : i < (combineIntNums S S.nodeNext).length := hintNodes_len ▸ hi
    simp only [off, List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hintNodes_get i hi]
  -- Helper: `off` injectivity for torso nodes.
  have hoff_inj : ∀ {i₁ i₂ u₁ u₂}, (hi₁ : i₁ < intNodes.length) → (hi₂ : i₂ < intNodes.length) →
      u₁ < (tds (intNodes[i₁]'hi₁).1).Dt.k → u₂ < (tds (intNodes[i₂]'hi₂).1).Dt.k →
      off i₁ + u₁ = off i₂ + u₂ → i₁ = i₂ ∧ u₁ = u₂ := by
    intro i₁ i₂ u₁ u₂ hi₁ hi₂ hu₁ hu₂ heq
    by_cases hlt : i₁ < i₂
    · have h1 : off i₁ + u₁ < off (i₁ + 1) := by rw [hoff_succ i₁ hi₁]; wr_omega
      have h2 : off (i₁ + 1) ≤ off i₂ := hOff_mono (by wr_omega) (by wr_omega)
      wr_omega
    · by_cases hgt : i₂ < i₁
      · have h1 : off i₂ + u₂ < off (i₂ + 1) := by rw [hoff_succ i₂ hi₂]; wr_omega
        have h2 : off (i₂ + 1) ≤ off i₁ := hOff_mono (by wr_omega) (by wr_omega)
        wr_omega
      · have hi : i₁ = i₂ := by wr_omega
        subst hi; exact ⟨rfl, by wr_omega⟩
  -- `D'.k`
  have hD'_k : (combineOutTD S tds attHalf).k = off intNodes.length + intEdges.length := by
    rw [combineOutTD_k, combineOutNodes, hoff_full, hintEdges_len]
  -- `D'.bag` on torso nodes and adhesion nodes.
  have hD'_bag_torso : ∀ i (hi : i < intNodes.length), ∀ u < (tds (intNodes[i]'hi).1).Dt.k,
      (combineOutTD S tds attHalf).bag (off i + u) =
        ((tds (intNodes[i]'hi).1).Dt.bag u).image (fun v => (tds (intNodes[i]'hi).1).vMap.getD v 0) := by
    intro i hi u hu
    have hi' : i < (combineIntNums S S.nodeNext).length := hintNodes_len ▸ hi
    have hlt_pre : off i + u < (combineTorsoBagsPre S tds S.nodeNext).length := by
      rw [combineTorsoBagsPre_length, ← hoff_full]; exact hoff_lt_full i hi u hu
    have hlt_tot : off i + u < (combineOutTD S tds attHalf).bags.length := by
      simp only [combineOutTD, List.length_append]; wr_omega
    unfold TreeDecomp.bag
    rw [List.getD_eq_getElem _ [] hlt_tot]
    have hget : (combineOutTD S tds attHalf).bags[off i + u]'hlt_tot =
        (combineTorsoBagsPre S tds S.nodeNext)[off i + u]'hlt_pre := by
      simp only [combineOutTD]
      exact List.getElem_append_left hlt_pre
    rw [hget]
    have hoff_i := hoff_eq i hi
    have hidx : combineOffAt S tds ((combineIntNums S S.nodeNext)[i]'hi') + u <
        (combineTorsoBagsPre S tds S.nodeNext).length := by
      rw [← hintNodes_get i hi, ← hoff_i]; exact hlt_pre
    have hpre_eq : (combineTorsoBagsPre S tds S.nodeNext)[off i + u]'hlt_pre =
        (combineTorsoBagsPre S tds S.nodeNext)[combineOffAt S tds ((combineIntNums S S.nodeNext)[i]'hi') + u]'hidx := by
      congr 1; rw [hoff_i, hintNodes_get i hi]
    rw [hpre_eq, combineTorsoBagsPre_getElem S tds hi' (by rwa [← hintNodes_get i hi]) hidx]
    rw [← hintNodes_get i hi]
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, cliqBags]
  have hD'_bag_adh : ∀ j (hj : j < intEdges.length),
      (combineOutTD S tds attHalf).bag (off intNodes.length + j) =
        𝒯.adh (intEdges[j]'hj).1 (intEdges[j]'hj).2 := by
    intro j hj
    have hj' : j < (combineIntTENums S S.teNext).length := hintEdges_len ▸ hj
    have hlen_pre : (combineTorsoBagsPre S tds S.nodeNext).length = off intNodes.length := by
      rw [combineTorsoBagsPre_length, hoff_full]
    have hlt_tot : off intNodes.length + j < (combineOutTD S tds attHalf).bags.length := by
      simp only [combineOutTD, List.length_append, hlen_pre, combineAdhBagsPre_length]; wr_omega
    unfold TreeDecomp.bag
    rw [List.getD_eq_getElem _ [] hlt_tot]
    have hget : (combineOutTD S tds attHalf).bags[off intNodes.length + j]'hlt_tot =
        (combineAdhBagsPre S S.teNext)[j]'(by rw [combineAdhBagsPre_length]; exact hj') := by
      simp only [combineOutTD]
      rw [List.getElem_append_right (by rw [hlen_pre]; wr_omega)]
      congr 1; wr_omega
    rw [hget]
    simp only [combineAdhBagsPre, List.getElem_map]
    exact hAdh_eq j hj
  -- Edge validity
  have hD'_edges_valid : ∀ e ∈ (combineOutTD S tds attHalf).treeEdges,
      e.1 < (combineOutTD S tds attHalf).k ∧ e.2 < (combineOutTD S tds attHalf).k ∧ e.1 ≠ e.2 := by
    intro e he
    rw [hmem_te] at he
    rw [hD'_k]
    rcases he with ⟨i, hi, e₀, he₀, rfl⟩ | ⟨j, hj, i₁, hi₁, h1eq, rfl⟩ | ⟨j, hj, i₂, hi₂, h2eq, rfl⟩
    · have hDt := (hTorso_int _ (List.getElem_mem hi)).2.2.2.2.2.1.1
      have hv := hDt.1 e₀ he₀
      have h1 := hoff_lt_full i hi e₀.1 hv.1
      have h2 := hoff_lt_full i hi e₀.2 hv.2.1
      exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
    · have h1 := hoff_lt_full i₁ hi₁ (att1 j) (h1eq ▸ hAtt1_lt j hj)
      exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
    · have h2 := hoff_lt_full i₂ hi₂ (att2 j) (h2eq ▸ hAtt2_lt j hj)
      exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
  -- Edge nodup (as unordered pairs `s(e.1, e.2)`).
  have hD'_edges_nodup : ((combineOutTD S tds attHalf).treeEdges.map fun e => s(e.1, e.2)).Nodup := by
    simp only [combineOutTD, List.map_append]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · have hmap_eq : ((combineTorsoEdgesPre S tds S.nodeNext).map fun e => s(e.1, e.2)) =
          (combineIntNums S S.nodeNext).flatMap fun t =>
            (tds t).Dt.treeEdges.map fun e => s(combineOffAt S tds t + e.1, combineOffAt S tds t + e.2) := by
        simp [combineTorsoEdgesPre, shiftTreeEdges, List.map_flatMap, List.map_map, Function.comp_def]
      rw [hmap_eq, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t ht
        obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp ht
        have hi : i < intNodes.length := hintNodes_len.symm ▸ hi'
        have hDt := (hTorso_int _ (List.getElem_mem hi)).2.2.2.2.2.1.1
        have hnd := hDt.2.1
        rw [hintNodes_get i hi] at hnd
        rw [List.nodup_iff_injective_getElem] at hnd ⊢
        intro a b hab
        have ha : a.1 < (tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges.length := by simpa using a.2
        have hb : b.1 < (tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges.length := by simpa using b.2
        have hsym : s(combineOffAt S tds ((combineIntNums S S.nodeNext)[i]'hi') +
              ((tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges[a.1]'ha).1,
            combineOffAt S tds ((combineIntNums S S.nodeNext)[i]'hi') +
              ((tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges[a.1]'ha).2) =
          s(combineOffAt S tds ((combineIntNums S S.nodeNext)[i]'hi') +
              ((tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges[b.1]'hb).1,
            combineOffAt S tds ((combineIntNums S S.nodeNext)[i]'hi') +
              ((tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges[b.1]'hb).2) := by
          simpa using hab
        have hsym0 : s(((tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges[a.1]'ha).1,
            ((tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges[a.1]'ha).2) =
          s(((tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges[b.1]'hb).1,
            ((tds ((combineIntNums S S.nodeNext)[i]'hi')).Dt.treeEdges[b.1]'hb).2) := by
          rw [Sym2.eq_iff] at hsym ⊢
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by wr_omega, by wr_omega⟩
          · exact Or.inr ⟨by wr_omega, by wr_omega⟩
        have hfeq := hnd (a₁ := ⟨a.1, by simpa using ha⟩) (a₂ := ⟨b.1, by simpa using hb⟩) (by simpa using hsym0)
        exact Fin.ext (Fin.mk.inj hfeq)
      · rw [List.pairwise_iff_getElem]
        intro i₁ i₂ hi₁' hi₂' hlt_i
        have hi₁ : i₁ < intNodes.length := hintNodes_len.symm ▸ hi₁'
        have hi₂ : i₂ < intNodes.length := hintNodes_len.symm ▸ hi₂'
        change List.Disjoint _ _
        rw [List.disjoint_iff_ne]
        intro x hx y hy hxy
        rw [List.mem_map] at hx hy
        obtain ⟨e₁, he₁, rfl⟩ := hx
        obtain ⟨e₂, he₂, rfl⟩ := hy
        have hDt1 := (hTorso_int _ (List.getElem_mem hi₁)).2.2.2.2.2.1.1
        have hDt2 := (hTorso_int _ (List.getElem_mem hi₂)).2.2.2.2.2.1.1
        have hv1 := hDt1.1 e₁ (by rwa [hintNodes_get i₁ hi₁])
        have hv2 := hDt2.1 e₂ (by rwa [hintNodes_get i₂ hi₂])
        have ho1 := hoff_eq i₁ hi₁
        have ho2 := hoff_eq i₂ hi₂
        rw [hintNodes_get i₁ hi₁] at ho1
        rw [hintNodes_get i₂ hi₂] at ho2
        rw [← ho1, ← ho2, Sym2.eq_iff] at hxy
        rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := (hoff_inj hi₁ hi₂ hv1.1 hv2.1 h1).1; wr_omega
        · have := (hoff_inj hi₁ hi₂ hv1.1 hv2.2.1 h1).1; wr_omega
    · have hmap_eq : ((combineAdhEdgesPre S tds attHalf S.teNext).map fun e => s(e.1, e.2)) =
          ((combineIntTENums S S.teNext).zipIdx).flatMap fun p =>
            [s(off intNodes.length + p.2, attHalf.getD (2 * p.1) 0),
             s(off intNodes.length + p.2, attHalf.getD (2 * p.1 + 1) 0)] := by
        simp [combineAdhEdgesPre, hoff_full, List.map_flatMap]
      rw [hmap_eq, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro ⟨te, j⟩ hzj
        rw [List.mem_zipIdx_iff_getElem?] at hzj
        have hj' : j < (combineIntTENums S S.teNext).length := by
          by_contra hge; rw [List.getElem?_eq_none (by wr_omega)] at hzj; cases hzj
        have hte_eq : (combineIntTENums S S.teNext)[j]'hj' = te := by
          rw [List.getElem?_eq_getElem hj'] at hzj; exact Option.some.inj hzj
        have hj : j < intEdges.length := hintEdges_len.symm ▸ hj'
        have he_int := hEdge_int _ (List.getElem_mem hj)
        have hg := hintEdges_get j hj
        obtain ⟨i₁, hi₁, h1eq⟩ := List.mem_iff_getElem.mp ((hInt_mem _).mpr he_int.2.1)
        obtain ⟨i₂, hi₂, h2eq⟩ := List.mem_iff_getElem.mp ((hInt_mem _).mpr he_int.2.2)
        have h1val : (intNodes[i₁]'hi₁).1 = S.hNode.getD (2 * te) 0 := by rw [h1eq, hg.1, hte_eq]
        have h2val : (intNodes[i₂]'hi₂).1 = S.hNode.getD (2 * te + 1) 0 := by rw [h2eq, hg.2, hte_eq]
        have hatt1_eq : attHalf.getD (2 * te) 0 = off i₁ + att1 j := by
          rw [hoff_eq i₁ hi₁, h1val]
          have hc := (hAtt _ (List.getElem_mem hj')).1.choose_spec.2.1
          simp only [att1, dite_eq_left hj']; rw [← hte_eq]; exact hc
        have hatt2_eq : attHalf.getD (2 * te + 1) 0 = off i₂ + att2 j := by
          rw [hoff_eq i₂ hi₂, h2val]
          have hc := (hAtt _ (List.getElem_mem hj')).2.choose_spec.2.1
          simp only [att2, dite_eq_left hj']; rw [← hte_eq]; exact hc
        rw [List.nodup_cons, List.mem_singleton]
        refine ⟨?_, List.nodup_singleton _⟩
        intro hsym
        rw [hatt1_eq, hatt2_eq, Sym2.eq_iff] at hsym
        have hlt1 := hoff_lt_full i₁ hi₁ (att1 j) (h1eq ▸ hAtt1_lt j hj)
        have hlt2 := hoff_lt_full i₂ hi₂ (att2 j) (h2eq ▸ hAtt2_lt j hj)
        rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hi_eq := (hoff_inj hi₁ hi₂ (h1eq ▸ hAtt1_lt j hj) (h2eq ▸ hAtt2_lt j hj) h2).1
          subst hi_eq
          exact he_int.1.ne (h1eq.symm.trans h2eq)
        · wr_omega
      · rw [List.pairwise_iff_getElem]
        intro j₁ j₂ hj₁ hj₂ hlt_j
        have hj₁_len : j₁ < (combineIntTENums S S.teNext).length := by simpa using hj₁
        have hj₂_len : j₂ < (combineIntTENums S S.teNext).length := by simpa using hj₂
        change List.Disjoint _ _
        simp only [List.getElem_zipIdx, Nat.zero_add]
        rw [List.disjoint_iff_ne]
        intro x hx y hy hxy
        have hpair_lt : ∀ j (hj' : j < (combineIntTENums S S.teNext).length) (b : ℕ),
            b = attHalf.getD (2 * (combineIntTENums S S.teNext)[j]'hj') 0 ∨
            b = attHalf.getD (2 * (combineIntTENums S S.teNext)[j]'hj' + 1) 0 →
            b < off intNodes.length := by
          intro j hj' b hb
          have hj : j < intEdges.length := hintEdges_len.symm ▸ hj'
          have he_int := hEdge_int _ (List.getElem_mem hj)
          have hg := hintEdges_get j hj
          rcases hb with rfl | rfl
          · obtain ⟨i₁, hi₁, h1eq⟩ := List.mem_iff_getElem.mp ((hInt_mem _).mpr he_int.2.1)
            obtain ⟨c₁, hc₁_lt, hc₁_eq, _⟩ := (hAtt _ (List.getElem_mem hj')).1
            have h1val : (intNodes[i₁]'hi₁).1 = S.hNode.getD (2 * (combineIntTENums S S.teNext)[j]'hj') 0 := by
              rw [h1eq, hg.1]
            have hlt_k : c₁ < (tds (intNodes[i₁]'hi₁).1).Dt.k := by rw [h1val]; exact hc₁_lt
            rw [hc₁_eq, ← h1val, ← hoff_eq i₁ hi₁]
            exact hoff_lt_full i₁ hi₁ c₁ hlt_k
          · obtain ⟨i₂, hi₂, h2eq⟩ := List.mem_iff_getElem.mp ((hInt_mem _).mpr he_int.2.2)
            obtain ⟨c₂, hc₂_lt, hc₂_eq, _⟩ := (hAtt _ (List.getElem_mem hj')).2
            have h2val : (intNodes[i₂]'hi₂).1 = S.hNode.getD (2 * (combineIntTENums S S.teNext)[j]'hj' + 1) 0 := by
              rw [h2eq, hg.2]
            have hlt_k : c₂ < (tds (intNodes[i₂]'hi₂).1).Dt.k := by rw [h2val]; exact hc₂_lt
            rw [hc₂_eq, ← h2val, ← hoff_eq i₂ hi₂]
            exact hoff_lt_full i₂ hi₂ c₂ hlt_k
        have hb10 := hpair_lt j₁ hj₁_len (attHalf.getD (2 * (combineIntTENums S S.teNext)[j₁]'hj₁_len) 0) (Or.inl rfl)
        have hb11 := hpair_lt j₁ hj₁_len (attHalf.getD (2 * (combineIntTENums S S.teNext)[j₁]'hj₁_len + 1) 0) (Or.inr rfl)
        have hb20 := hpair_lt j₂ hj₂_len (attHalf.getD (2 * (combineIntTENums S S.teNext)[j₂]'hj₂_len) 0) (Or.inl rfl)
        have hb21 := hpair_lt j₂ hj₂_len (attHalf.getD (2 * (combineIntTENums S S.teNext)[j₂]'hj₂_len + 1) 0) (Or.inr rfl)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        · rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> wr_omega
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      obtain ⟨e₁, he₁, rfl⟩ := hx
      obtain ⟨e₂, he₂, rfl⟩ := hy
      have he₁' : e₁.1 < off intNodes.length ∧ e₁.2 < off intNodes.length := by
        simp only [combineTorsoEdgesPre, List.mem_flatMap, shiftTreeEdges, List.mem_map] at he₁
        obtain ⟨t, ht, e₀, he₀, rfl⟩ := he₁
        obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp ht
        have hi : i < intNodes.length := hintNodes_len.symm ▸ hi'
        have hDt := (hTorso_int _ (List.getElem_mem hi)).2.2.2.2.2.1.1
        have hv := hDt.1 e₀ (by rwa [hintNodes_get i hi])
        have ho := hoff_eq i hi
        rw [hintNodes_get i hi] at ho
        rw [← ho]
        exact ⟨hoff_lt_full i hi e₀.1 hv.1, hoff_lt_full i hi e₀.2 hv.2.1⟩
      have he₂' : off intNodes.length ≤ e₂.1 := by
        simp only [combineAdhEdgesPre, List.mem_flatMap, List.mem_cons] at he₂
        obtain ⟨⟨te, j⟩, _, hcase⟩ := he₂
        rcases hcase with heq | heq
        · rw [heq, hoff_full]; wr_omega
        · simp only [List.not_mem_nil, or_false] at heq
          rw [heq, hoff_full]; wr_omega
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
  -- Edge count formula.
  have hD'_edges_len : (combineOutTD S tds attHalf).treeEdges.length =
      ((List.range intNodes.length).map fun i =>
        (tds (intNodes.getD i (intNodes[0]'(hintNodes_len.symm ▸ hPre.hInt_ne))).1).Dt.treeEdges.length).sum +
      2 * intEdges.length := by
    rw [combineOutTD_edges_length, combineOutEdgeCount, hintEdges_len]
    congr 1
    unfold combineTorsoEdgeCount combineIntSum
    have hmap : (combineIntNums S S.nodeNext).map (fun t => (tds t).Dt.treeEdges.length) =
        (List.range intNodes.length).map fun i =>
          (tds (intNodes.getD i (intNodes[0]'(hintNodes_len.symm ▸ hPre.hInt_ne))).1).Dt.treeEdges.length := by
      apply List.ext_getElem
      · simp [hintNodes_len]
      · intro i hi1 hi2
        have hi : i < intNodes.length := by simpa using hi2
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem intNodes _ hi, hintNodes_get i hi]
    exact congrArg List.sum hmap
  -- Adjacency equivalence `D'.tree.Adj`.
  have hD'_adj_iff : ∀ a b : Fin (combineOutTD S tds attHalf).k,
      (combineOutTD S tds attHalf).tree.Adj a b ↔
      (∃ (i : ℕ) (hi : i < intNodes.length) (u v : Fin (tds (intNodes[i]'hi).1).Dt.k),
        (tds (intNodes[i]'hi).1).Dt.tree.Adj u v ∧ a.1 = off i + u.1 ∧ b.1 = off i + v.1) ∨
      (∃ (j : ℕ) (hj : j < intEdges.length) (i₁ : ℕ) (hi₁ : i₁ < intNodes.length),
        intNodes[i₁]'hi₁ = (intEdges[j]'hj).1 ∧
        ((a.1 = off intNodes.length + j ∧ b.1 = off i₁ + att1 j) ∨
         (b.1 = off intNodes.length + j ∧ a.1 = off i₁ + att1 j))) ∨
      (∃ (j : ℕ) (hj : j < intEdges.length) (i₂ : ℕ) (hi₂ : i₂ < intNodes.length),
        intNodes[i₂]'hi₂ = (intEdges[j]'hj).2 ∧
        ((a.1 = off intNodes.length + j ∧ b.1 = off i₂ + att2 j) ∨
         (b.1 = off intNodes.length + j ∧ a.1 = off i₂ + att2 j))) := by
    intro a b
    unfold TreeDecomp.tree
    dsimp only
    constructor
    · rintro ⟨hne, e, he, hjoins⟩
      rw [hmem_te] at he
      rcases he with ⟨i, hi, e₀, he₀, rfl⟩ | ⟨j, hj, i₁, hi₁, h1eq, rfl⟩ | ⟨j, hj, i₂, hi₂, h2eq, rfl⟩
      · left
        have hDt := (hTorso_int _ (List.getElem_mem hi)).2.2.2.2.2.1.1
        have hv := hDt.1 e₀ he₀
        rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨i, hi, ⟨e₀.1, hv.1⟩, ⟨e₀.2, hv.2.1⟩,
            ⟨fun he => hv.2.2 (congrArg Fin.val he), e₀, he₀, Or.inl ⟨rfl, rfl⟩⟩, h1.symm, h2.symm⟩
        · refine ⟨i, hi, ⟨e₀.2, hv.2.1⟩, ⟨e₀.1, hv.1⟩,
            ⟨fun he => hv.2.2 (congrArg Fin.val he).symm, e₀, he₀, Or.inr ⟨rfl, rfl⟩⟩, h2.symm, h1.symm⟩
      · right; left
        rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨j, hj, i₁, hi₁, h1eq, Or.inl ⟨h1.symm, h2.symm⟩⟩
        · exact ⟨j, hj, i₁, hi₁, h1eq, Or.inr ⟨h1.symm, h2.symm⟩⟩
      · right; right
        rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨j, hj, i₂, hi₂, h2eq, Or.inl ⟨h1.symm, h2.symm⟩⟩
        · exact ⟨j, hj, i₂, hi₂, h2eq, Or.inr ⟨h1.symm, h2.symm⟩⟩
    · rintro (⟨i, hi, u, v, hadj, ha, hb⟩ | ⟨j, hj, i₁, hi₁, h1eq, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ |
              ⟨j, hj, i₂, hi₂, h2eq, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩)
      · obtain ⟨huv, e₀, he₀, hjoins⟩ := hadj
        refine ⟨fun he => huv (Fin.ext (by have := congrArg Fin.val he; wr_omega)),
          (off i + e₀.1, off i + e₀.2), (hmem_te _).mpr (Or.inl ⟨i, hi, e₀, he₀, rfl⟩), ?_⟩
        rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by wr_omega, by wr_omega⟩
        · exact Or.inr ⟨by wr_omega, by wr_omega⟩
      · have hlt := hoff_lt_full i₁ hi₁ (att1 j) (h1eq ▸ hAtt1_lt j hj)
        refine ⟨fun he => by have := congrArg Fin.val he; wr_omega,
          (off intNodes.length + j, off i₁ + att1 j),
          (hmem_te _).mpr (Or.inr (Or.inl ⟨j, hj, i₁, hi₁, h1eq, rfl⟩)),
          Or.inl ⟨ha.symm, hb.symm⟩⟩
      · have hlt := hoff_lt_full i₁ hi₁ (att1 j) (h1eq ▸ hAtt1_lt j hj)
        refine ⟨fun he => by have := congrArg Fin.val he; wr_omega,
          (off intNodes.length + j, off i₁ + att1 j),
          (hmem_te _).mpr (Or.inr (Or.inl ⟨j, hj, i₁, hi₁, h1eq, rfl⟩)),
          Or.inr ⟨hb.symm, ha.symm⟩⟩
      · have hlt := hoff_lt_full i₂ hi₂ (att2 j) (h2eq ▸ hAtt2_lt j hj)
        refine ⟨fun he => by have := congrArg Fin.val he; wr_omega,
          (off intNodes.length + j, off i₂ + att2 j),
          (hmem_te _).mpr (Or.inr (Or.inr ⟨j, hj, i₂, hi₂, h2eq, rfl⟩)),
          Or.inl ⟨ha.symm, hb.symm⟩⟩
      · have hlt := hoff_lt_full i₂ hi₂ (att2 j) (h2eq ▸ hAtt2_lt j hj)
        refine ⟨fun he => by have := congrArg Fin.val he; wr_omega,
          (off intNodes.length + j, off i₂ + att2 j),
          (hmem_te _).mpr (Or.inr (Or.inr ⟨j, hj, i₂, hi₂, h2eq, rfl⟩)),
          Or.inr ⟨hb.symm, ha.symm⟩⟩
  -- Instantiate `CombineSpec` and invoke `CombineSpec.isLean`!
  let C : CombineSpec :=
    { G := G
      PG := PG
      k := k
      𝒯 := 𝒯
      intNodes := intNodes
      intEdges := intEdges
      Pt := fun t => (tds t.1).Pt
      Dt := fun t => (tds t.1).Dt
      vMap := fun t u => (tds t.1).vMap.getD u 0
      att1 := att1
      att2 := att2
      D' := combineOutTD S tds attHalf
      hG_norm := hPre.hG_norm
      hPG_valid := hPre.hPG_valid
      hPG_verts := hPre.hPG_verts
      hPG_adj := hPre.hPG_adj
      hPG_pos := hPre.hPG_pos
      hk := hPre.hk
      hInt_nodup := hInt_nodup
      hInt_mem := hInt_mem
      hInt_ne := hintNodes_len.symm ▸ hPre.hInt_ne
      hEdge_int := hEdge_int
      hEdge_nodup := hEdge_nodup
      hEdge_cover := hEdge_cover
      hInt_adh := hPre.hInt_adh
      hInt_dwl := hPre.hInt_dwl
      hPt_valid := fun t ht => (hTorso_int t ht).1
      hPt_verts := fun t ht => (hTorso_int t ht).2.2.1
      hPt_inj := fun t ht => (hTorso_int t ht).2.2.2.1
      hPt_adj := fun t ht => (hTorso_int t ht).2.2.2.2.1
      hDt_lean := fun t ht => (hTorso_int t ht).2.2.2.2.2.1
      hAtt1_lt := hAtt1_lt
      hAtt2_lt := hAtt2_lt
      hAtt1_sub := hAtt1_sub
      hAtt2_sub := hAtt2_sub
      off := off
      hoff_zero := rfl
      hoff_succ := hoff_succ
      hD'_k := hD'_k
      hD'_bag_torso := hD'_bag_torso
      hD'_bag_adh := hD'_bag_adh
      hD'_edges_valid := hD'_edges_valid
      hD'_edges_nodup := hD'_edges_nodup
      hD'_edges_len := hD'_edges_len
      hD'_adj_iff := hD'_adj_iff }
  exact C.isLean

end MinorDecomp
