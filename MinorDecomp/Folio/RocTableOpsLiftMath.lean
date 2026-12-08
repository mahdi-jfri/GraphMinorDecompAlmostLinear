module

public import MinorDecomp.Folio.RocTableOps
public import MinorDecomp.Folio.LiftAlgoMath
public import MinorDecomp.Folio.TableQueryAlgo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Bridge for Entry 2 (`liftBagStepSpec`, Lemma 14.2)

Connects the concrete bag assembly `V : BagAssemblyView G d' eMax` and `extractLocalRowDecompProg`'s
postcondition (`LocalRowExtraction`) to `ConcreteGlue` (`LiftMath.lean`) and `IsBagLiftStep`
(`RocTableOps.lean`):

1. **Exact vertex/edge ownership of `V.J`:** `rocBagChEdgeOff`, `rocBagVOwner`, `rocBagVLocal`,
   `rocBagESup`, `rocBagELocU`, `rocBagELocV`, `rocBagEOrigId`, and their list encodings matching
   the arrays built in Phase 1.
2. **`ConcreteGlue` construction:** `rocBagConcreteGlue` turns `(V, subV, subE)` into a
   `ConcreteGlue G V.B V.chSeps.length` (with a dummy `rocBagConcreteGlue0` needing no `subV/subE`).
3. **Spanning-tree extraction:** `exists_spanning_tree_edges` extracts a spanning tree `T ⊆ E`
   inside any connected edge-ID set `E` on a finite vertex set `B`, allowing `IsBranchSpanning`
   child realizations to be pulled back to `RowWitness.IsValid` and glued via `LiftMath.lean`'s
   `gluedBranch_properties` and `LiftAlgoMath.lean`'s `gluedBranch_eq_used_only`.
4. **Main soundness theorem (`rocBagLift_isBagLiftStep`):** proves every clause of
   `IsBagLiftStep V req numBr numJn out`, plus `rocBag_tableLookup_hit` and
   `rocBag_unique_parent_join`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Exact vertex and edge ownership of `BagAssemblyView` -/

section BagOwnership

variable {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)

/-- Private vertex count `H_i.n - |sc_i|` of child `i`. -/
def rocBagChPriv (i : ℕ) : ℕ :=
  (V.chGraphs.getD i ⟨0, []⟩).n - (V.chSeps.getD i []).length

/-- Cumulative private-vertex offset of child `i` inside `V.J`. -/
def rocBagBaseAt (i : ℕ) : ℕ :=
  V.B.length + ((List.range i).map (rocBagChPriv V)).sum

/-- Cumulative edge offset of child `i` inside `V.J.edges`. -/
def rocBagChEdgeOff (i : ℕ) : ℕ :=
  V.ownedE.length + ((List.range i).map fun j => (V.chGraphs.getD j ⟨0, []⟩).m).sum

theorem rocBagBaseAt_zero : rocBagBaseAt V 0 = V.B.length := by simp [rocBagBaseAt]

theorem rocBagBaseAt_succ (i : ℕ) :
    rocBagBaseAt V (i + 1) = rocBagBaseAt V i + rocBagChPriv V i := by
  unfold rocBagBaseAt
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  wr_omega

theorem rocBagBaseAt_mono {a b : ℕ} (hab : a ≤ b) :
    rocBagBaseAt V a ≤ rocBagBaseAt V b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => rw [rocBagBaseAt_succ]; wr_omega

theorem rocBagBaseAt_eq_chBases {i : ℕ} (hi : i < V.chGraphs.length) :
    V.chBases.getD i 0 = rocBagBaseAt V i :=
  V.hchBases i hi

theorem rocBagBaseAt_full : rocBagBaseAt V V.chGraphs.length = V.J.n :=
  V.hJ_n_eq.symm

theorem rocBagChEdgeOff_zero : rocBagChEdgeOff V 0 = V.ownedE.length := by simp [rocBagChEdgeOff]

theorem rocBagChEdgeOff_succ (i : ℕ) :
    rocBagChEdgeOff V (i + 1) = rocBagChEdgeOff V i + (V.chGraphs.getD i ⟨0, []⟩).m := by
  unfold rocBagChEdgeOff
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  wr_omega

theorem rocBagChEdgeOff_mono {a b : ℕ} (hab : a ≤ b) :
    rocBagChEdgeOff V a ≤ rocBagChEdgeOff V b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => rw [rocBagChEdgeOff_succ]; wr_omega

/-- Local-to-`J` vertex embedding of child `i`. -/
def rocBagRepEmb (i : Fin V.chSeps.length) (w : ℕ) : ℕ :=
  let sc := V.chSeps.getD i.1 []
  if w < sc.length then V.B.idxOf (sc.getD w 0) else V.chBases.getD i.1 0 + (w - sc.length)

theorem rocBag_J_m_eq : V.J.m = rocBagChEdgeOff V V.chGraphs.length := by
  unfold Graph.m
  rw [V.hJ_edges, List.length_append, List.length_map]
  have hfm : ∀ n, ((List.range n).flatMap fun i =>
      let sc := V.chSeps.getD i []
      let H := V.chGraphs.getD i ⟨0, []⟩
      let base := V.chBases.getD i 0
      let φ (v : ℕ) := if v < sc.length then V.B.idxOf (sc.getD v 0) else base + (v - sc.length)
      H.edges.map fun e => (φ e.1, φ e.2)).length =
      ((List.range n).map fun j => (V.chGraphs.getD j ⟨0, []⟩).m).sum := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.length_map, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
      rfl
  rw [hfm, rocBagChEdgeOff]

theorem rocBag_J_edge_ctx {eid : ℕ} (heid : eid < V.ownedE.length) :
    V.J.edges.getD eid (0, 0) =
      let e := G.edges.getD (V.ownedE.getD eid 0) (0, 0)
      (V.B.idxOf e.1, V.B.idxOf e.2) := by
  rw [V.hJ_edges, List.getD_append _ _ _ _ (by simp [heid])]
  rw [List.getD_eq_getElem _ _ (by simp [heid]), List.getElem_map, List.getD_eq_getElem _ _ heid]

theorem rocBag_J_edge_piece {i : ℕ} (hi : i < V.chGraphs.length) {t : ℕ}
    (ht : t < (V.chGraphs.getD i ⟨0, []⟩).m) :
    V.J.edges.getD (rocBagChEdgeOff V i + t) (0, 0) =
      let e := (V.chGraphs.getD i ⟨0, []⟩).edges.getD t (0, 0)
      (rocBagRepEmb V ⟨i, V.hchLen ▸ hi⟩ e.1, rocBagRepEmb V ⟨i, V.hchLen ▸ hi⟩ e.2) := by
  let f : ℕ → List (ℕ × ℕ) := fun j =>
    let sc := V.chSeps.getD j []
    let H := V.chGraphs.getD j ⟨0, []⟩
    let base := V.chBases.getD j 0
    let φ (v : ℕ) := if v < sc.length then V.B.idxOf (sc.getD v 0) else base + (v - sc.length)
    H.edges.map fun e => (φ e.1, φ e.2)
  have hpre_len : ∀ n, ((List.range n).flatMap f).length =
      ((List.range n).map fun j => (V.chGraphs.getD j ⟨0, []⟩).m).sum := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
      simp [f, Graph.m]
  have hrange : List.range V.chGraphs.length =
      List.range i ++ i :: (List.range V.chGraphs.length).drop (i + 1) := by
    have h1 : (List.range V.chGraphs.length).take i = List.range i := by
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hi)]
    have h2 : (List.range V.chGraphs.length).drop i = i :: (List.range V.chGraphs.length).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hi]), List.getElem_range]
    rw [← h1, ← h2, List.take_append_drop]
  have hctx_le : V.ownedE.length ≤ rocBagChEdgeOff V i + t := by unfold rocBagChEdgeOff; wr_omega
  rw [V.hJ_edges, List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  have hsub : rocBagChEdgeOff V i + t -
      (V.ownedE.map fun eid =>
        let e := G.edges.getD eid (0, 0)
        (V.B.idxOf e.1, V.B.idxOf e.2)).length =
      ((List.range i).map fun j => (V.chGraphs.getD j ⟨0, []⟩).m).sum + t := by
    rw [List.length_map]; unfold rocBagChEdgeOff; wr_omega
  rw [hsub]
  change ((List.range V.chGraphs.length).flatMap f).getD
      (((List.range i).map fun j => (V.chGraphs.getD j ⟨0, []⟩).m).sum + t) (0, 0) = _
  conv_lhs => rw [hrange]
  rw [List.flatMap_append, List.flatMap_cons,
    List.getD_append_right _ _ _ _ (by rw [hpre_len]; wr_omega),
    hpre_len, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by simp [f, Graph.m] at ht ⊢; exact ht)]
  simp only [f]
  have ht' : t < (V.chGraphs.getD i ⟨0, []⟩).edges.length := ht
  rw [List.getD_eq_getElem _ _ (by simp; exact ht'), List.getElem_map,
    ← List.getD_eq_getElem _ (0, 0) ht']
  rfl

/-- Vertex owner of `v` in `V.J`: `0` on `[0, |B|)`, `i + 1` on `[base_i, base_{i+1})`. -/
def rocBagVOwner (v : ℕ) : ℕ :=
  match (List.range V.chGraphs.length).find? (fun i =>
      decide (rocBagBaseAt V i ≤ v ∧ v < rocBagBaseAt V (i + 1))) with
  | some i => i + 1
  | none => 0

/-- Local vertex index in `H_i` for private vertices `v` of `V.J`. -/
def rocBagVLocal (v : ℕ) : ℕ :=
  match (List.range V.chGraphs.length).find? (fun i =>
      decide (rocBagBaseAt V i ≤ v ∧ v < rocBagBaseAt V (i + 1))) with
  | some i => (V.chSeps.getD i []).length + (v - rocBagBaseAt V i)
  | none => 0

/-- Edge supplier of `eid` in `V.J`: `0` for `eid < |ownedE|`, `i + 1` for child `i`. -/
def rocBagESup (eid : ℕ) : ℕ :=
  match (List.range V.chGraphs.length).find? (fun i =>
      decide (rocBagChEdgeOff V i ≤ eid ∧ eid < rocBagChEdgeOff V (i + 1))) with
  | some i => i + 1
  | none => 0

/-- Local first endpoint in `H_i` for piece-supplied edge `eid` (or `0` for context edges). -/
def rocBagELocU (eid : ℕ) : ℕ :=
  match (List.range V.chGraphs.length).find? (fun i =>
      decide (rocBagChEdgeOff V i ≤ eid ∧ eid < rocBagChEdgeOff V (i + 1))) with
  | some i => ((V.chGraphs.getD i ⟨0, []⟩).edges.getD (eid - rocBagChEdgeOff V i) (0, 0)).1
  | none => 0

/-- Local second endpoint in `H_i` for piece-supplied edge `eid` (or `0` for context edges). -/
def rocBagELocV (eid : ℕ) : ℕ :=
  match (List.range V.chGraphs.length).find? (fun i =>
      decide (rocBagChEdgeOff V i ≤ eid ∧ eid < rocBagChEdgeOff V (i + 1))) with
  | some i => ((V.chGraphs.getD i ⟨0, []⟩).edges.getD (eid - rocBagChEdgeOff V i) (0, 0)).2
  | none => 0

/-- Original edge ID in `G` for context edges `eid < |ownedE|`. -/
def rocBagEOrigId (eid : ℕ) : ℕ := V.ownedE.getD eid 0

/-- List views of the metadata arrays built by Phase 1. -/
def rocBagVOwnerList : List ℕ := (List.range V.J.n).map (rocBagVOwner V)
def rocBagESupList : List ℕ := (List.range V.J.m).map (rocBagESup V)
def rocBagELocUList : List ℕ := (List.range V.J.m).map (rocBagELocU V)
def rocBagELocVList : List ℕ := (List.range V.J.m).map (rocBagELocV V)

theorem rocBagVOwner_ctx {v : ℕ} (hv : v < V.B.length) : rocBagVOwner V v = 0 := by
  unfold rocBagVOwner
  have hnone : (List.range V.chGraphs.length).find? (fun i =>
      decide (rocBagBaseAt V i ≤ v ∧ v < rocBagBaseAt V (i + 1))) = none := by
    rw [List.find?_eq_none]; intro i _
    have : V.B.length ≤ rocBagBaseAt V i := by unfold rocBagBaseAt; wr_omega
    simp; wr_omega
  rw [hnone]

theorem rocBagVOwner_priv {i : ℕ} (hi : i < V.chGraphs.length) {v : ℕ}
    (hv1 : rocBagBaseAt V i ≤ v) (hv2 : v < rocBagBaseAt V (i + 1)) :
    rocBagVOwner V v = i + 1 ∧
    rocBagVLocal V v = (V.chSeps.getD i []).length + (v - rocBagBaseAt V i) := by
  unfold rocBagVOwner rocBagVLocal
  cases hf : (List.range V.chGraphs.length).find? (fun k =>
      decide (rocBagBaseAt V k ≤ v ∧ v < rocBagBaseAt V (k + 1))) with
  | none =>
    exfalso
    have h := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
    simp [hv1, hv2] at h
  | some k =>
    have hk_p : rocBagBaseAt V k ≤ v ∧ v < rocBagBaseAt V (k + 1) :=
      of_decide_eq_true (by simpa using List.find?_some hf)
    have hki : k = i := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := rocBagBaseAt_mono V (show k + 1 ≤ i by wr_omega); wr_omega
      · have := rocBagBaseAt_mono V (show i + 1 ≤ k by wr_omega); wr_omega
    subst hki
    exact ⟨rfl, rfl⟩

theorem rocBag_exists_priv_interval {v : ℕ} (hv1 : V.B.length ≤ v) (hv2 : v < V.J.n) :
    ∃ i < V.chGraphs.length, rocBagBaseAt V i ≤ v ∧ v < rocBagBaseAt V (i + 1) := by
  rw [← rocBagBaseAt_full V] at hv2
  suffices ∀ n, v < rocBagBaseAt V n → ∃ i < n, rocBagBaseAt V i ≤ v ∧ v < rocBagBaseAt V (i + 1) from
    this V.chGraphs.length hv2
  intro n; induction n with
  | zero => intro h; rw [rocBagBaseAt_zero] at h; wr_omega
  | succ k ih =>
    intro hlt
    by_cases h : v < rocBagBaseAt V k
    · obtain ⟨i, hi, h1, h2⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    · exact ⟨k, Nat.lt_succ_self k, by wr_omega, hlt⟩

theorem rocBagESup_ctx {eid : ℕ} (heid : eid < V.ownedE.length) : rocBagESup V eid = 0 := by
  unfold rocBagESup
  have hnone : (List.range V.chGraphs.length).find? (fun i =>
      decide (rocBagChEdgeOff V i ≤ eid ∧ eid < rocBagChEdgeOff V (i + 1))) = none := by
    rw [List.find?_eq_none]; intro i _
    have : V.ownedE.length ≤ rocBagChEdgeOff V i := by unfold rocBagChEdgeOff; wr_omega
    simp; wr_omega
  rw [hnone]

theorem rocBagESup_piece {i : ℕ} (hi : i < V.chGraphs.length) {eid : ℕ}
    (h1 : rocBagChEdgeOff V i ≤ eid) (h2 : eid < rocBagChEdgeOff V (i + 1)) :
    rocBagESup V eid = i + 1 ∧
    rocBagELocU V eid = ((V.chGraphs.getD i ⟨0, []⟩).edges.getD (eid - rocBagChEdgeOff V i) (0, 0)).1 ∧
    rocBagELocV V eid = ((V.chGraphs.getD i ⟨0, []⟩).edges.getD (eid - rocBagChEdgeOff V i) (0, 0)).2 := by
  unfold rocBagESup rocBagELocU rocBagELocV
  cases hf : (List.range V.chGraphs.length).find? (fun k =>
      decide (rocBagChEdgeOff V k ≤ eid ∧ eid < rocBagChEdgeOff V (k + 1))) with
  | none =>
    exfalso
    have h := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
    simp [h1, h2] at h
  | some k =>
    have hk_p : rocBagChEdgeOff V k ≤ eid ∧ eid < rocBagChEdgeOff V (k + 1) :=
      of_decide_eq_true (by simpa using List.find?_some hf)
    have hki : k = i := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := rocBagChEdgeOff_mono V (show k + 1 ≤ i by wr_omega); wr_omega
      · have := rocBagChEdgeOff_mono V (show i + 1 ≤ k by wr_omega); wr_omega
    subst hki
    exact ⟨rfl, rfl, rfl⟩

theorem rocBag_exists_edge_interval {eid : ℕ} (h1 : V.ownedE.length ≤ eid) (h2 : eid < V.J.m) :
    ∃ i < V.chGraphs.length, rocBagChEdgeOff V i ≤ eid ∧ eid < rocBagChEdgeOff V (i + 1) := by
  rw [rocBag_J_m_eq V] at h2
  suffices ∀ n, eid < rocBagChEdgeOff V n →
      ∃ i < n, rocBagChEdgeOff V i ≤ eid ∧ eid < rocBagChEdgeOff V (i + 1) from
    this V.chGraphs.length h2
  intro n; induction n with
  | zero => intro h; rw [rocBagChEdgeOff_zero] at h; wr_omega
  | succ k ih =>
    intro hlt
    by_cases h : eid < rocBagChEdgeOff V k
    · obtain ⟨i, hi, ha, hb⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, ha, hb⟩
    · exact ⟨k, Nat.lt_succ_self k, by wr_omega, hlt⟩

theorem rocBagESup_eq_zero_iff {eid : ℕ} (heid : eid < V.J.m) :
    rocBagESup V eid = 0 ↔ eid < V.ownedE.length := by
  constructor
  · intro h0
    by_contra hge
    obtain ⟨i, hi, h1, h2⟩ := rocBag_exists_edge_interval V (by wr_omega) heid
    have hs := (rocBagESup_piece V hi h1 h2).1
    wr_omega
  · exact rocBagESup_ctx V

theorem rocBagVOwner_eq_zero_iff {v : ℕ} (hv : v < V.J.n) :
    rocBagVOwner V v = 0 ↔ v < V.B.length := by
  constructor
  · intro h0
    by_contra hge
    obtain ⟨i, hi, h1, h2⟩ := rocBag_exists_priv_interval V (by wr_omega) hv
    have hs := (rocBagVOwner_priv V hi h1 h2).1
    wr_omega
  · exact rocBagVOwner_ctx V

end BagOwnership

/-! ## Section 2: `ConcreteGlue` from `BagAssemblyView` + `(subV, subE)` -/

section BagConcreteGlue

variable {G : Graph} {d' eMax : ℕ}

/-- Original vertex list for child `i`: `sc_i` followed by `(subV i \ sc_i).toList`. -/
noncomputable def rocBagOrigVertList (V : BagAssemblyView G d' eMax)
    (subV : ℕ → Finset ℕ) (i : Fin V.chSeps.length) : List ℕ :=
  let sc := V.chSeps.getD i.1 []
  sc ++ (subV i.1 \ sc.toFinset).toList

/-- Original edge list for child `i`: edges in `subE i` with both endpoints in `subV i`. -/
noncomputable def rocBagOrigEdgeList (V : BagAssemblyView G d' eMax)
    (subV subE : ℕ → Finset ℕ) (i : Fin V.chSeps.length) : List ℕ :=
  letI := Classical.propDecidable
  (subE i.1).toList.filter fun eid =>
    eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ subV i.1 ∧ (G.edges.getD eid (0, 0)).2 ∈ subV i.1

private lemma rocBagOrigVertList_nodup (V : BagAssemblyView G d' eMax)
    (subV : ℕ → Finset ℕ) (i : Fin V.chSeps.length) :
    (rocBagOrigVertList V subV i).Nodup := by
  unfold rocBagOrigVertList
  have hsc_mem : V.chSeps.getD i.1 [] ∈ V.chSeps := by
    rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2
  rw [List.nodup_append]
  refine ⟨(V.hchSeps _ hsc_mem).1, Finset.nodup_toList _, fun a ha b hb hEq => ?_⟩
  subst hEq
  have hb' := Finset.mem_toList.mp hb
  exact (Finset.mem_sdiff.mp hb').2 (List.mem_toFinset.mpr ha)

private lemma mem_rocBagOrigVertList_iff (V : BagAssemblyView G d' eMax)
    (subV : ℕ → Finset ℕ) (i : Fin V.chSeps.length)
    (hsub : (V.chSeps.getD i.1 []).toFinset ⊆ subV i.1) (v : ℕ) :
    v ∈ rocBagOrigVertList V subV i ↔ v ∈ subV i.1 := by
  simp only [rocBagOrigVertList, List.mem_append, Finset.mem_toList, Finset.mem_sdiff,
    List.mem_toFinset]
  constructor
  · rintro (h1 | ⟨h2, _⟩)
    · exact hsub (List.mem_toFinset.mpr h1)
    · exact h2
  · intro hv
    by_cases h : v ∈ V.chSeps.getD i.1 []
    · exact Or.inl h
    · exact Or.inr ⟨hv, h⟩

/-- Construct `ConcreteGlue G V.B V.chSeps.length` from a `BagAssemblyView` and disjoint subtree
vertex/edge sets `(subV, subE)`. -/
noncomputable def rocBagConcreteGlue (hG : G.IsValid) (V : BagAssemblyView G d' eMax)
    (subV subE : ℕ → Finset ℕ)
    (hSub : ∀ i < V.chSeps.length, subV i ⊆ Finset.range G.n ∧ subE i ⊆ Finset.range G.m ∧
      (V.chSeps.getD i []).toFinset ⊆ subV i ∧
      subV i ∩ V.B.toFinset = (V.chSeps.getD i []).toFinset ∧
      Disjoint (subE i) V.ownedE.toFinset)
    (hDisj : ∀ i < V.chSeps.length, ∀ j < V.chSeps.length, i ≠ j →
      subV i ∩ subV j ⊆ V.B.toFinset ∧ Disjoint (subE i) (subE j)) :
    ConcreteGlue G V.B V.chSeps.length where
  hG := hG
  hu_nd := V.hB_nd
  hu_lt := V.hB_lt
  ports := fun i => (V.chSeps.getD i.1 []).map V.B.idxOf
  ports_nd := fun i => by
    have hsc_mem : V.chSeps.getD i.1 [] ∈ V.chSeps := by
      rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2
    have ⟨hnd, hsub⟩ := V.hchSeps _ hsc_mem
    refine hnd.map_on fun a ha b hb hEq =>
      injOn_idxOf_toFinset V.hB_nd (List.mem_toFinset.mpr (hsub a ha))
        (List.mem_toFinset.mpr (hsub b hb)) hEq
  ports_lt := fun i p hp => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hsc_mem : V.chSeps.getD i.1 [] ∈ V.chSeps := by
      rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2
    exact List.idxOf_lt_length_of_mem ((V.hchSeps _ hsc_mem).2 v hv)
  origPiece := fun i =>
    let ov := rocBagOrigVertList V subV i
    let oe := rocBagOrigEdgeList V subV subE i
    ⟨ov.length, oe.map fun eid => (ov.idxOf (G.edges.getD eid (0, 0)).1, ov.idxOf (G.edges.getD eid (0, 0)).2)⟩
  origPiece_valid := fun i e he => by
    simp only [List.mem_map] at he
    obtain ⟨eid, heid, rfl⟩ := he
    simp only [rocBagOrigEdgeList, List.mem_filter, decide_eq_true_eq] at heid
    have h1 := (mem_rocBagOrigVertList_iff V subV i (hSub i.1 i.2).2.2.1 _).mpr heid.2.2.1
    have h2 := (mem_rocBagOrigVertList_iff V subV i (hSub i.1 i.2).2.2.1 _).mpr heid.2.2.2
    exact ⟨List.idxOf_lt_length_of_mem h1, List.idxOf_lt_length_of_mem h2⟩
  origPiece_ge := fun i => by simp [rocBagOrigVertList]
  origVert := fun i w => (rocBagOrigVertList V subV i).getD w 0
  origVert_lt := fun i w hw => by
    have hmem : (rocBagOrigVertList V subV i).getD w 0 ∈ rocBagOrigVertList V subV i := by
      rw [List.getD_eq_getElem _ _ hw]; exact List.getElem_mem hw
    exact Finset.mem_range.mp ((hSub i.1 i.2).1 ((mem_rocBagOrigVertList_iff V subV i (hSub i.1 i.2).2.2.1 _).mp hmem))
  origVert_inj := fun i w₁ hw₁ w₂ hw₂ hEq => by
    exact injOn_getD_of_nodup (rocBagOrigVertList_nodup V subV i)
      (Finset.mem_range.mpr hw₁) (Finset.mem_range.mpr hw₂) hEq
  origVert_port := fun i p hp => by
    have hp' : p < (V.chSeps.getD i.1 []).length := by simpa using hp
    have hp'' : p < ((V.chSeps.getD i.1 []).map V.B.idxOf).length := by rw [List.length_map]; exact hp'
    have hsc_mem : V.chSeps.getD i.1 [] ∈ V.chSeps := by
      rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2
    have hv_in : (V.chSeps.getD i.1 []).getD p 0 ∈ V.B :=
      (V.hchSeps _ hsc_mem).2 _ (by rw [List.getD_eq_getElem _ _ hp']; exact List.getElem_mem hp')
    simp only [rocBagOrigVertList]
    rw [List.getD_append _ _ _ _ hp',
      List.getD_eq_getElem _ _ hp'', List.getElem_map,
      ← List.getD_eq_getElem _ 0 hp', getD_idxOf_of_mem hv_in]
  origVert_priv := fun i w hw hge => by
    have hge' : (V.chSeps.getD i.1 []).length ≤ w := by simpa using hge
    simp only [rocBagOrigVertList] at hw ⊢
    rw [List.getD_append_right _ _ _ _ hge']
    have hlt : w - (V.chSeps.getD i.1 []).length < (subV i.1 \ (V.chSeps.getD i.1 []).toFinset).toList.length := by
      rw [List.length_append] at hw; wr_omega
    have hmem_l : (subV i.1 \ (V.chSeps.getD i.1 []).toFinset).toList.getD
        (w - (V.chSeps.getD i.1 []).length) 0 ∈
        (subV i.1 \ (V.chSeps.getD i.1 []).toFinset).toList := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have hmem := Finset.mem_toList.mp hmem_l
    obtain ⟨hsub_v, hnsc⟩ := Finset.mem_sdiff.mp hmem
    intro hvB
    have hinter : (subV i.1 \ (V.chSeps.getD i.1 []).toFinset).toList.getD (w - (V.chSeps.getD i.1 []).length) 0 ∈
        subV i.1 ∩ V.B.toFinset := Finset.mem_inter.mpr ⟨hsub_v, List.mem_toFinset.mpr hvB⟩
    rw [(hSub i.1 i.2).2.2.2.1] at hinter
    exact hnsc hinter
  origVert_priv_disj := fun i j hij w₁ hw₁ hge₁ w₂ hw₂ hge₂ hEq => by
    have hge₁' : (V.chSeps.getD i.1 []).length ≤ w₁ := by simpa using hge₁
    have hge₂' : (V.chSeps.getD j.1 []).length ≤ w₂ := by simpa using hge₂
    have hm1 : (rocBagOrigVertList V subV i).getD w₁ 0 ∈ subV i.1 :=
      (mem_rocBagOrigVertList_iff V subV i (hSub i.1 i.2).2.2.1 _).mp
        (by rw [List.getD_eq_getElem _ _ hw₁]; exact List.getElem_mem hw₁)
    have hm2 : (rocBagOrigVertList V subV j).getD w₂ 0 ∈ subV j.1 :=
      (mem_rocBagOrigVertList_iff V subV j (hSub j.1 j.2).2.2.1 _).mp
        (by rw [List.getD_eq_getElem _ _ hw₂]; exact List.getElem_mem hw₂)
    have hnotin : (rocBagOrigVertList V subV i).getD w₁ 0 ∉ V.B := by
      simp only [rocBagOrigVertList] at hw₁ ⊢
      rw [List.getD_append_right _ _ _ _ hge₁']
      have hlt : w₁ - (V.chSeps.getD i.1 []).length < (subV i.1 \ (V.chSeps.getD i.1 []).toFinset).toList.length := by
        rw [List.length_append] at hw₁; wr_omega
      have hmem_l : (subV i.1 \ (V.chSeps.getD i.1 []).toFinset).toList.getD
          (w₁ - (V.chSeps.getD i.1 []).length) 0 ∈
          (subV i.1 \ (V.chSeps.getD i.1 []).toFinset).toList := by
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      have hmem := Finset.mem_toList.mp hmem_l
      intro hvB
      have hinter := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, List.mem_toFinset.mpr hvB⟩
      rw [(hSub i.1 i.2).2.2.2.1] at hinter
      exact (Finset.mem_sdiff.mp hmem).2 hinter
    have hinB := (hDisj i.1 i.2 j.1 j.2 (Fin.val_ne_of_ne hij)).1
      (Finset.mem_inter.mpr ⟨hm1, hEq ▸ hm2⟩)
    exact hnotin (List.mem_toFinset.mp hinB)
  origEdge := fun i e => (rocBagOrigEdgeList V subV subE i).getD e 0
  origEdge_spec := fun i e he => by
    have he' : e < (rocBagOrigEdgeList V subV subE i).length := by simpa [Graph.m] using he
    have he'' : e < ((rocBagOrigEdgeList V subV subE i).map fun eid =>
        ((rocBagOrigVertList V subV i).idxOf (G.edges.getD eid (0, 0)).1,
         (rocBagOrigVertList V subV i).idxOf (G.edges.getD eid (0, 0)).2)).length := by
      rw [List.length_map]; exact he'
    have hmem : (rocBagOrigEdgeList V subV subE i).getD e 0 ∈ rocBagOrigEdgeList V subV subE i := by
      rw [List.getD_eq_getElem _ _ he']; exact List.getElem_mem he'
    simp only [rocBagOrigEdgeList, List.mem_filter, decide_eq_true_eq] at hmem
    refine ⟨hmem.2.1, ?_⟩
    have h1 : (G.edges.getD ((rocBagOrigEdgeList V subV subE i).getD e 0) (0, 0)).1 ∈ rocBagOrigVertList V subV i :=
      (mem_rocBagOrigVertList_iff V subV i (hSub i.1 i.2).2.2.1 _).mpr hmem.2.2.1
    have h2 : (G.edges.getD ((rocBagOrigEdgeList V subV subE i).getD e 0) (0, 0)).2 ∈ rocBagOrigVertList V subV i :=
      (mem_rocBagOrigVertList_iff V subV i (hSub i.1 i.2).2.2.1 _).mpr hmem.2.2.2
    have he_get : (rocBagOrigEdgeList V subV subE i)[e]'he' = (rocBagOrigEdgeList V subV subE i).getD e 0 :=
      (List.getD_eq_getElem _ 0 he').symm
    have hget_pair : ((rocBagOrigEdgeList V subV subE i).map fun eid =>
        ((rocBagOrigVertList V subV i).idxOf (G.edges.getD eid (0, 0)).1,
         (rocBagOrigVertList V subV i).idxOf (G.edges.getD eid (0, 0)).2)).getD e (0, 0) =
        ((rocBagOrigVertList V subV i).idxOf (G.edges.getD ((rocBagOrigEdgeList V subV subE i).getD e 0) (0, 0)).1,
         (rocBagOrigVertList V subV i).idxOf (G.edges.getD ((rocBagOrigEdgeList V subV subE i).getD e 0) (0, 0)).2) := by
      rw [List.getD_eq_getElem _ _ he'', List.getElem_map, he_get]
    rw [hget_pair]
    dsimp only
    rw [getD_idxOf_of_mem h1, getD_idxOf_of_mem h2]
    exact Or.inl ⟨rfl, rfl⟩
  repPiece := fun i => V.chGraphs.getD i.1 ⟨0, []⟩
  repPiece_valid := fun i => by
    have hi : i.1 < V.chGraphs.length := V.hchLen.symm ▸ i.2
    rw [List.getD_eq_getElem _ _ hi]; exact (V.hchGraphs i.1 hi).1.1
  repPiece_ge := fun i => by
    have hi : i.1 < V.chGraphs.length := V.hchLen.symm ▸ i.2
    simp only [List.length_map]; rw [List.getD_eq_getElem _ _ hi]; exact (V.hchGraphs i.1 hi).2.1
  J := V.J
  J_valid := V.hJ_val
  u_le_Jn := V.hJ_n
  repEmb := rocBagRepEmb V
  repEmb_lt := fun i w hw => by
    unfold rocBagRepEmb; dsimp only
    have hi : i.1 < V.chGraphs.length := V.hchLen.symm ▸ i.2
    have hsc_mem : V.chSeps.getD i.1 [] ∈ V.chSeps := by
      rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2
    split_ifs with hlt
    · have hv_sc : (V.chSeps.getD i.1 []).getD w 0 ∈ V.chSeps.getD i.1 [] := by
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      have hvB := (V.hchSeps _ hsc_mem).2 _ hv_sc
      exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem hvB) V.hJ_n
    · rw [rocBagBaseAt_eq_chBases V hi]
      have hsucc : rocBagBaseAt V (i.1 + 1) ≤ V.J.n := by
        rw [← rocBagBaseAt_full V]; exact rocBagBaseAt_mono V (by wr_omega)
      rw [rocBagBaseAt_succ, rocBagChPriv] at hsucc
      wr_omega
  repEmb_inj := fun i w₁ hw₁ w₂ hw₂ hEq => by
    have hi : i.1 < V.chGraphs.length := V.hchLen.symm ▸ i.2
    have hsc_mem : V.chSeps.getD i.1 [] ∈ V.chSeps := by
      rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2
    have hbase_ge : V.B.length ≤ V.chBases.getD i.1 0 := by
      rw [rocBagBaseAt_eq_chBases V hi]; unfold rocBagBaseAt; wr_omega
    unfold rocBagRepEmb at hEq; dsimp only at hEq
    split_ifs at hEq with h1 h2 h2
    · have hv1_sc : (V.chSeps.getD i.1 []).getD w₁ 0 ∈ V.chSeps.getD i.1 [] := by
        rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
      have hv2_sc : (V.chSeps.getD i.1 []).getD w₂ 0 ∈ V.chSeps.getD i.1 [] := by
        rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem h2
      have hv1 := (V.hchSeps _ hsc_mem).2 _ hv1_sc
      have hv2 := (V.hchSeps _ hsc_mem).2 _ hv2_sc
      have hveq := injOn_idxOf_toFinset V.hB_nd (List.mem_toFinset.mpr hv1) (List.mem_toFinset.mpr hv2) hEq
      exact injOn_getD_of_nodup (V.hchSeps _ hsc_mem).1 (Finset.mem_range.mpr h1) (Finset.mem_range.mpr h2) hveq
    · have hv1_sc : (V.chSeps.getD i.1 []).getD w₁ 0 ∈ V.chSeps.getD i.1 [] := by
        rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
      have hv1 := (V.hchSeps _ hsc_mem).2 _ hv1_sc
      have := List.idxOf_lt_length_of_mem hv1; wr_omega
    · have hv2_sc : (V.chSeps.getD i.1 []).getD w₂ 0 ∈ V.chSeps.getD i.1 [] := by
        rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem h2
      have hv2 := (V.hchSeps _ hsc_mem).2 _ hv2_sc
      have := List.idxOf_lt_length_of_mem hv2; wr_omega
    · wr_omega
  repEmb_port := fun i p hp => by
    have hp' : p < (V.chSeps.getD i.1 []).length := by simpa using hp
    have hp'' : p < ((V.chSeps.getD i.1 []).map V.B.idxOf).length := by rw [List.length_map]; exact hp'
    unfold rocBagRepEmb; dsimp only
    simp only [hp', ↓reduceIte]
    rw [List.getD_eq_getElem _ _ hp'', List.getElem_map, List.getD_eq_getElem _ _ hp']
  repEmb_priv := fun i w _ hge => by
    have hge' : (V.chSeps.getD i.1 []).length ≤ w := by simpa using hge
    have hi : i.1 < V.chGraphs.length := V.hchLen.symm ▸ i.2
    unfold rocBagRepEmb; dsimp only
    simp only [show ¬w < (V.chSeps.getD i.1 []).length by wr_omega, ↓reduceIte]
    rw [rocBagBaseAt_eq_chBases V hi]
    unfold rocBagBaseAt; wr_omega
  repEmb_priv_disj := fun i j hij w₁ hw₁ hge₁ w₂ hw₂ hge₂ hEq => by
    have hi : i.1 < V.chGraphs.length := V.hchLen.symm ▸ i.2
    have hj : j.1 < V.chGraphs.length := V.hchLen.symm ▸ j.2
    have hge₁' : (V.chSeps.getD i.1 []).length ≤ w₁ := by simpa using hge₁
    have hge₂' : (V.chSeps.getD j.1 []).length ≤ w₂ := by simpa using hge₂
    unfold rocBagRepEmb at hEq; dsimp only at hEq
    simp only [show ¬w₁ < (V.chSeps.getD i.1 []).length by wr_omega,
      show ¬w₂ < (V.chSeps.getD j.1 []).length by wr_omega, ↓reduceIte] at hEq
    rw [rocBagBaseAt_eq_chBases V hi, rocBagBaseAt_eq_chBases V hj] at hEq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 := rocBagBaseAt_mono V (show i.1 + 1 ≤ j.1 by wr_omega)
      rw [rocBagBaseAt_succ, rocBagChPriv] at h1; wr_omega
    · have h1 := rocBagBaseAt_mono V (show j.1 + 1 ≤ i.1 by wr_omega)
      rw [rocBagBaseAt_succ, rocBagChPriv] at h1; wr_omega
  vOwner := rocBagVOwner V
  vLocal := rocBagVLocal V
  vOwner_ctx := fun _ hv => rocBagVOwner_eq_zero_iff V hv
  vOwner_priv := fun v hv hge => by
    obtain ⟨i, hi, h1, h2⟩ := rocBag_exists_priv_interval V hge hv
    have ⟨ho, hl⟩ := rocBagVOwner_priv V hi h1 h2
    have hi_sc : i < V.chSeps.length := V.hchLen ▸ hi
    have hsub_eq : rocBagVOwner V v - 1 = i := by wr_omega
    refine ⟨by wr_omega, by wr_omega, ?_, ?_, ?_⟩
    · simp only [List.length_map, hsub_eq, hl]; wr_omega
    · have hsucc := rocBagBaseAt_succ V i
      rw [rocBagChPriv] at hsucc
      simp only [hsub_eq, hl]; wr_omega
    · simp only [hsub_eq, hl, rocBagRepEmb]
      simp only [show ¬((V.chSeps.getD i []).length + (v - rocBagBaseAt V i) < (V.chSeps.getD i []).length) by wr_omega, ↓reduceIte]
      rw [rocBagBaseAt_eq_chBases V hi]
      wr_omega
  eSup := rocBagESup V
  eOrigId := rocBagEOrigId V
  eSup_ctx := fun eid heid h0 => by
    have hlt := (rocBagESup_eq_zero_iff V heid).mp h0
    have hmem : V.ownedE.getD eid 0 ∈ V.ownedE := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have ⟨hoe_lt, huB, hvB⟩ := V.hOE_lt _ hmem
    rw [rocBag_J_edge_ctx V hlt]
    refine ⟨List.idxOf_lt_length_of_mem huB, List.idxOf_lt_length_of_mem hvB, hoe_lt, ?_⟩
    dsimp only [rocBagEOrigId]
    rw [getD_idxOf_of_mem huB, getD_idxOf_of_mem hvB]
    exact Or.inl ⟨rfl, rfl⟩
  eSup_piece := fun eid heid hne => by
    have hge : V.ownedE.length ≤ eid := by
      by_contra hlt; exact hne (rocBagESup_ctx V (by wr_omega))
    obtain ⟨i, hi, h1, h2⟩ := rocBag_exists_edge_interval V hge heid
    have ⟨hs, hu, hv⟩ := rocBagESup_piece V hi h1 h2
    have hsub_eq : rocBagESup V eid - 1 = i := by wr_omega
    have hi_sc : i < V.chSeps.length := V.hchLen ▸ hi
    have ht : eid - rocBagChEdgeOff V i < (V.chGraphs.getD i ⟨0, []⟩).m := by
      rw [rocBagChEdgeOff_succ] at h2; wr_omega
    have hH_simp : (V.chGraphs.getD i ⟨0, []⟩).IsSimple := by
      rw [List.getD_eq_getElem _ _ hi]; exact (V.hchGraphs i hi).1
    have he_mem : (V.chGraphs.getD i ⟨0, []⟩).edges.getD (eid - rocBagChEdgeOff V i) (0, 0) ∈
        (V.chGraphs.getD i ⟨0, []⟩).edges := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hlt_ends := hH_simp.1 _ he_mem
    have hne_ends := hH_simp.2.1 _ he_mem
    have hedge_eq := rocBag_J_edge_piece V hi ht
    rw [Nat.add_sub_cancel' h1] at hedge_eq
    refine ⟨by wr_omega, by wr_omega,
      ((V.chGraphs.getD i ⟨0, []⟩).edges.getD (eid - rocBagChEdgeOff V i) (0, 0)).1,
      by simp only [hsub_eq]; exact hlt_ends.1,
      ((V.chGraphs.getD i ⟨0, []⟩).edges.getD (eid - rocBagChEdgeOff V i) (0, 0)).2,
      by simp only [hsub_eq]; exact hlt_ends.2, ?_, ?_, ?_⟩
    · simp only [hsub_eq]; rw [hedge_eq]
    · simp only [hsub_eq]; rw [hedge_eq]
    · simp only [hsub_eq]
      exact ⟨hne_ends, _, he_mem, Or.inl ⟨rfl, rfl⟩⟩

/-- Dummy `ConcreteGlue` needing no external `(subV, subE)` (used to invoke `IsLocalPieceRow`
theorems for `R_i.IsValid`, `R_i.detail ≤ d'`, and `R_i.HasModel H_i`). -/
noncomputable def rocBagConcreteGlue0 (hG : G.IsValid) (V : BagAssemblyView G d' eMax) :
    ConcreteGlue G V.B V.chSeps.length :=
  rocBagConcreteGlue hG V (fun i => (V.chSeps.getD i []).toFinset) (fun _ => ∅)
    (fun i hi => by
      have hsc_mem : V.chSeps.getD i [] ∈ V.chSeps := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      have hsc_sub := (V.hchSeps _ hsc_mem).2
      refine ⟨fun v hv => Finset.mem_range.mpr (V.hB_lt v (hsc_sub v (List.mem_toFinset.mp hv))),
        Finset.empty_subset _, Finset.Subset.refl _, ?_, Finset.disjoint_empty_left _⟩
      ext v; simp only [Finset.mem_inter, List.mem_toFinset]
      exact ⟨fun h => h.1, fun h => ⟨h, hsc_sub v h⟩⟩)
    (fun i hi _ _ _ => by
      have hsc_mem : V.chSeps.getD i [] ∈ V.chSeps := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact ⟨fun v hv => List.mem_toFinset.mpr ((V.hchSeps _ hsc_mem).2 v (List.mem_toFinset.mp (Finset.mem_inter.mp hv).1)),
        Finset.disjoint_empty_left _⟩)

end BagConcreteGlue

/-! ## Section 3: Spanning tree extraction and child `IsBranchSpanning` pullback -/

/-- Any finite edge-ID set `E` whose induced graph on `V` is connected contains a subset `T ⊆ E`
whose induced graph on `V` is a tree (`IsTree`). -/
theorem exists_spanning_tree_edges {H : Graph} {V E : Finset ℕ}
    (hE_ends : ∀ eid ∈ E, eid < H.m ∧ (H.edges.getD eid (0, 0)).1 ∈ V ∧ (H.edges.getD eid (0, 0)).2 ∈ V)
    (hconn : ((branchTreeGraph H E.toList).induce (V : Set ℕ)).Connected) :
    ∃ T : Finset ℕ, T ⊆ E ∧ ((branchTreeGraph H T.toList).induce (V : Set ℕ)).IsTree := by
  classical
  -- Strong induction on `E.card`
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | ind k ih =>
    by_cases hred : ∃ eid ∈ E, ((branchTreeGraph H (E.erase eid).toList).induce (V : Set ℕ)).Connected
    · obtain ⟨eid, heid, hc'⟩ := hred
      have hcard : (E.erase eid).card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem heid
      obtain ⟨T, hTsub, hTtree⟩ := ih (E.erase eid).card hcard
        (fun e he => hE_ends e (Finset.mem_of_mem_erase he)) hc' rfl
      exact ⟨T, hTsub.trans (Finset.erase_subset _ _), hTtree⟩
    · push Not at hred
      refine ⟨E, Finset.Subset.refl _, hconn, fun a p hp => ?_⟩
      -- `p` is a cycle in `(branchTreeGraph H E.toList).induce V`; deleting an edge of `p` keeps connectivity!
      cases p with
      | nil => exact hp.ne_nil rfl
      | cons hadj p' =>
        rename_i v
        have hadj' : (branchTreeGraph H E.toList).Adj a.1 v.1 := hadj
        obtain ⟨hne_uv, eid, heid_mem, hlt_eid, hj_eid⟩ := hadj'
        have heid_E : eid ∈ E := Finset.mem_toList.mp heid_mem
        have hnot_conn := hred eid heid_E
        -- Show every edge of `E` is still reachable in `E.erase eid`!
        have huv_reach : ((branchTreeGraph H (E.erase eid).toList).induce (V : Set ℕ)).Reachable v a := by
          -- Every edge in `p'` is distinct from `s(a, v)` since `p` is a cycle (`edges_nodup`)!
          have hnd : (SimpleGraph.Walk.cons hadj p').edges.Nodup := hp.edges_nodup
          have hnot_mem : s(a, v) ∉ p'.edges := (List.nodup_cons.mp hnd).1
          -- Build a walk from `v` to `a` in `E.erase eid` along `p'`
          suffices ∀ {x y : (V : Set ℕ)} (q : ((branchTreeGraph H E.toList).induce (V : Set ℕ)).Walk x y),
              s(a, v) ∉ q.edges →
              ((branchTreeGraph H (E.erase eid).toList).induce (V : Set ℕ)).Reachable x y from
            this p' hnot_mem
          intro x y q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons b c d hbc q' ihq =>
            intro hnm
            have hne_s : s(b, c) ≠ s(a, v) := fun hEq => hnm (by rw [SimpleGraph.Walk.edges_cons, hEq]; simp)
            have hnm' : s(a, v) ∉ q'.edges := fun hm => hnm (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hm)
            obtain ⟨hne_bc, eid', heid'_mem, hlt', hj'⟩ := hbc
            have heid'_E : eid' ∈ E := Finset.mem_toList.mp heid'_mem
            have heid'_ne : eid' ≠ eid := by
              intro hEq
              have hedge_eq : H.edges.getD eid' (0, 0) = H.edges.getD eid (0, 0) := congrArg (fun k => H.edges.getD k (0, 0)) hEq
              rw [hedge_eq] at hj'
              have hsame : s(b.1, c.1) = s(a.1, v.1) := by
                rw [Sym2.eq_iff]
                rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj_eid with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
                · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
                · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
                · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩
              have hsame' : s(b, c) = s(a, v) := by
                rw [Sym2.eq_iff] at hsame ⊢
                rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
                · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
              exact hne_s hsame'
            have hadj_er : ((branchTreeGraph H (E.erase eid).toList).induce (V : Set ℕ)).Adj b c :=
              ⟨hne_bc, eid', Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨heid'_ne, heid'_E⟩), hlt', hj'⟩
            exact (SimpleGraph.Adj.reachable hadj_er).trans (ihq hnm')
        -- Now prove `E.erase eid` is still connected!
        apply hnot_conn
        have : Nonempty (V : Set ℕ) := ⟨a⟩
        refine SimpleGraph.Connected.mk fun x y => ?_
        obtain ⟨q⟩ := hconn.preconnected x y
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons b c d hbc q' ihq =>
          obtain ⟨hne_bc, eid', heid'_mem, hlt', hj'⟩ := hbc
          have heid'_E : eid' ∈ E := Finset.mem_toList.mp heid'_mem
          by_cases hEq : eid' = eid
          · have hedge_eq : H.edges.getD eid' (0, 0) = H.edges.getD eid (0, 0) := congrArg (fun k => H.edges.getD k (0, 0)) hEq
            rw [hedge_eq] at hj'
            have hreach_bc : ((branchTreeGraph H (E.erase eid).toList).induce (V : Set ℕ)).Reachable b c := by
              rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj_eid with ⟨h3, h4⟩ | ⟨h3, h4⟩
              · have hb : b = a := Subtype.ext (h1.symm.trans h3)
                have hc : c = v := Subtype.ext (h2.symm.trans h4)
                rw [hb, hc]; exact huv_reach.symm
              · have hb : b = v := Subtype.ext (h1.symm.trans h3)
                have hc : c = a := Subtype.ext (h2.symm.trans h4)
                rw [hb, hc]; exact huv_reach
              · have hb : b = v := Subtype.ext (h2.symm.trans h4)
                have hc : c = a := Subtype.ext (h1.symm.trans h3)
                rw [hb, hc]; exact huv_reach
              · have hb : b = a := Subtype.ext (h2.symm.trans h4)
                have hc : c = v := Subtype.ext (h1.symm.trans h3)
                rw [hb, hc]; exact huv_reach.symm
            exact hreach_bc.trans ihq
          · have hadj_er : ((branchTreeGraph H (E.erase eid).toList).induce (V : Set ℕ)).Adj b c :=
              ⟨hne_bc, eid', Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hEq, heid'_E⟩), hlt', hj'⟩
            exact (SimpleGraph.Adj.reachable hadj_er).trans ihq

/-- Pull back a child `IsBranchSpanning` realization on `(subV i, subE i)` into a valid `RowWitness`
in `(CG.origPiece i, List.range (CG.ports i).length)` whose vertex sets map via `CG.origVert i` to
`vSet`, branch-tree edges map via `CG.origEdge i` into `eSet`, and join edges map to `jEdge`. -/
theorem exists_child_witness_of_branchSpanning {G : Graph} {d' eMax : ℕ}
    (hG : G.IsValid) (V : BagAssemblyView G d' eMax)
    (subV subE : ℕ → Finset ℕ)
    (hSub : ∀ i < V.chSeps.length, subV i ⊆ Finset.range G.n ∧ subE i ⊆ Finset.range G.m ∧
      (V.chSeps.getD i []).toFinset ⊆ subV i ∧
      subV i ∩ V.B.toFinset = (V.chSeps.getD i []).toFinset ∧
      Disjoint (subE i) V.ownedE.toFinset)
    (hDisj : ∀ i < V.chSeps.length, ∀ j < V.chSeps.length, i ≠ j →
      subV i ∩ subV j ⊆ V.B.toFinset ∧ Disjoint (subE i) (subE j))
    (i : Fin V.chSeps.length) {req_i : LiftReq} {numBr numJn : ℕ}
    {vChild eChild jChild : List (ℕ × ℕ)} {hnd : (V.chSeps.getD i.1 []).Nodup}
    (hBS : IsBranchSpanning G (subV i.1) (subE i.1) (V.chSeps.getD i.1 []) hnd req_i numBr numJn
      vChild eChild jChild) :
    let CG := rocBagConcreteGlue hG V subV subE hSub hDisj
    ∃ (hR : req_i.row.IsValid (V.chSeps.getD i.1 []).length)
      (vSet : Fin req_i.row.graph.n → Finset ℕ)
      (eSet : Fin req_i.row.graph.n → Finset ℕ)
      (jEdge : Fin req_i.row.graph.m → ℕ)
      (W_i : RowWitness),
      W_i.IsValid (CG.origPiece i) (List.range (CG.ports i).length) req_i.row ∧
      (∀ x : Fin req_i.row.graph.n,
        ((W_i.branches.getD x.1 []).toFinset.image (CG.origVert i)) = vSet x) ∧
      (∀ x : Fin req_i.row.graph.n,
        ((W_i.branchTrees.getD x.1 []).toFinset.image (CG.origEdge i)) ⊆ eSet x) ∧
      (∀ e : Fin req_i.row.graph.m, CG.origEdge i (W_i.joinEdges.getD e.1 0) = jEdge e) ∧
      (∀ x, vSet x ⊆ subV i.1) ∧
      (∀ x, ∀ eid ∈ eSet x, eid ∈ subE i.1 ∧ eid < G.m ∧
        (G.edges.getD eid (0, 0)).1 ∈ vSet x ∧ (G.edges.getD eid (0, 0)).2 ∈ vSet x) ∧
      (∀ e : Fin req_i.row.graph.m, jEdge e ∈ subE i.1 ∧ jEdge e < G.m ∧
        ∃ a ∈ vSet ⟨(req_i.row.graph.edge e).1, (hR.1.1 _ (List.getElem_mem e.2)).1⟩,
        ∃ b ∈ vSet ⟨(req_i.row.graph.edge e).2, (hR.1.1 _ (List.getElem_mem e.2)).2⟩,
          Joins (G.edges.getD (jEdge e) (0, 0)) a b) ∧
      (∀ p ∈ vChild, p.1 < numBr) ∧
      (∀ g < numBr, ∀ v, (g, v) ∈ vChild ↔
        ∃ x : Fin req_i.row.graph.n, req_i.brIds.getD x.1 numBr = g ∧ v ∈ vSet x) ∧
      (∀ p ∈ eChild, p.1 < numBr) ∧
      (∀ g < numBr, ∀ eid, (g, eid) ∈ eChild ↔
        ∃ x : Fin req_i.row.graph.n, req_i.brIds.getD x.1 numBr = g ∧ eid ∈ eSet x) ∧
      (∀ e : Fin req_i.row.graph.m, req_i.jnIds.getD e.1 numJn < numJn →
        (req_i.jnIds.getD e.1 numJn, jEdge e) ∈ jChild) ∧
      (∀ p ∈ jChild, p.1 < numJn ∧
        ∃ e : Fin req_i.row.graph.m, req_i.jnIds.getD e.1 numJn = p.1 ∧
          p.2 ∈ subE i.1 ∧ p.2 < G.m ∧
          ∃ a ∈ vSet ⟨(req_i.row.graph.edge e).1, (hR.1.1 _ (List.getElem_mem e.2)).1⟩,
          ∃ b ∈ vSet ⟨(req_i.row.graph.edge e).2, (hR.1.1 _ (List.getElem_mem e.2)).2⟩,
            Joins (G.edges.getD p.2 (0, 0)) a b) := by
  classical
  obtain ⟨hR, vSet, eSet, jEdge, hv_sub, hv_inter, hv_disj, he_spec, he_conn, hj_spec,
    hvP1, hvP2, heP1, heP2, hjP1, hjP2⟩ := hBS
  let CG := rocBagConcreteGlue hG V subV subE hSub hDisj
  wr_set ov := rocBagOrigVertList V subV i
  wr_set oe := rocBagOrigEdgeList V subV subE i
  have hov_nd : ov.Nodup := rocBagOrigVertList_nodup V subV i
  have hoe_nd : oe.Nodup := (Finset.nodup_toList _).filter _
  have hmem_ov : ∀ v, v ∈ ov ↔ v ∈ subV i.1 := mem_rocBagOrigVertList_iff V subV i (hSub i.1 i.2).2.2.1
  have hmem_oe : ∀ eid, eid ∈ oe ↔
      eid ∈ subE i.1 ∧ eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ subV i.1 ∧ (G.edges.getD eid (0, 0)).2 ∈ subV i.1 := by
    intro eid; simp [oe, rocBagOrigEdgeList]
  -- Extract a spanning tree `tSet x ⊆ eSet x` for each local branch `x`
  have hex_tree : ∀ x : Fin req_i.row.graph.n,
      ∃ T : Finset ℕ, T ⊆ eSet x ∧ ((branchTreeGraph G T.toList).induce (vSet x : Set ℕ)).IsTree := fun x =>
    exists_spanning_tree_edges
      (fun eid heid => let h := he_spec x eid heid; ⟨h.2.1, h.2.2.1, h.2.2.2⟩) (he_conn x)
  let tSet : Fin req_i.row.graph.n → Finset ℕ := fun x => (hex_tree x).choose
  have htSet_sub : ∀ x, tSet x ⊆ eSet x := fun x => (hex_tree x).choose_spec.1
  have htSet_tree : ∀ x, ((branchTreeGraph G (tSet x).toList).induce (vSet x : Set ℕ)).IsTree :=
    fun x => (hex_tree x).choose_spec.2
  let W_i : RowWitness :=
    { branches := (List.finRange req_i.row.graph.n).map fun x => ((vSet x).image ov.idxOf).toList
      branchTrees := (List.finRange req_i.row.graph.n).map fun x => ((tSet x).image oe.idxOf).toList
      joinEdges := (List.finRange req_i.row.graph.m).map fun e => oe.idxOf (jEdge e) }
  have hW_br_get : ∀ x : Fin req_i.row.graph.n,
      W_i.branches.getD x.1 [] = ((vSet x).image ov.idxOf).toList := fun x => by
    rw [List.getD_eq_getElem _ _ (by simp [W_i, x.2])]; simp [W_i]
  have hW_tr_get : ∀ x : Fin req_i.row.graph.n,
      W_i.branchTrees.getD x.1 [] = ((tSet x).image oe.idxOf).toList := fun x => by
    rw [List.getD_eq_getElem _ _ (by simp [W_i, x.2])]; simp [W_i]
  have hW_jn_get : ∀ e : Fin req_i.row.graph.m,
      W_i.joinEdges.getD e.1 0 = oe.idxOf (jEdge e) := fun e => by
    rw [List.getD_eq_getElem _ _ (by simp [W_i, e.2])]; simp [W_i]
  have hbr_img : ∀ x : Fin req_i.row.graph.n,
      ((W_i.branches.getD x.1 []).toFinset.image (CG.origVert i)) = vSet x := fun x => by
    rw [hW_br_get x]; ext v
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_toList]
    constructor
    · rintro ⟨w, ⟨v', hv', rfl⟩, hEq⟩
      have hv'_ov : v' ∈ ov := (hmem_ov v').mpr (hv_sub x hv')
      have hget : CG.origVert i (ov.idxOf v') = v' := getD_idxOf_of_mem hv'_ov
      rw [hget] at hEq; exact hEq ▸ hv'
    · intro hv
      have hv_ov : v ∈ ov := (hmem_ov v).mpr (hv_sub x hv)
      exact ⟨ov.idxOf v, ⟨v, hv, rfl⟩, getD_idxOf_of_mem hv_ov⟩
  have htr_img : ∀ x : Fin req_i.row.graph.n,
      ((W_i.branchTrees.getD x.1 []).toFinset.image (CG.origEdge i)) = tSet x := fun x => by
    rw [hW_tr_get x]; ext eid
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_toList]
    constructor
    · rintro ⟨e, ⟨eid', heid', rfl⟩, hEq⟩
      have hsp := he_spec x eid' (htSet_sub x heid')
      have hoe_m : eid' ∈ oe := (hmem_oe eid').mpr ⟨hsp.1, hsp.2.1, hv_sub x hsp.2.2.1, hv_sub x hsp.2.2.2⟩
      have hget : CG.origEdge i (oe.idxOf eid') = eid' := getD_idxOf_of_mem hoe_m
      rw [hget] at hEq; exact hEq ▸ heid'
    · intro heid
      have hsp := he_spec x eid (htSet_sub x heid)
      have hoe_m : eid ∈ oe := (hmem_oe eid).mpr ⟨hsp.1, hsp.2.1, hv_sub x hsp.2.2.1, hv_sub x hsp.2.2.2⟩
      exact ⟨oe.idxOf eid, ⟨eid, heid, rfl⟩, getD_idxOf_of_mem hoe_m⟩
  have hjn_img : ∀ e : Fin req_i.row.graph.m, CG.origEdge i (W_i.joinEdges.getD e.1 0) = jEdge e := fun e => by
    rw [hW_jn_get e]
    obtain ⟨h1, h2, a, ha, b, hb, hj⟩ := hj_spec e
    have hha : a ∈ subV i.1 := hv_sub _ ha
    have hhb : b ∈ subV i.1 := hv_sub _ hb
    have hends : (G.edges.getD (jEdge e) (0, 0)).1 ∈ subV i.1 ∧ (G.edges.getD (jEdge e) (0, 0)).2 ∈ subV i.1 := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hha, hhb⟩
      · exact ⟨hhb, hha⟩
    exact getD_idxOf_of_mem ((hmem_oe _).mpr ⟨h1, h2, hends.1, hends.2⟩)
  -- Helper: `(CG.origPiece i).edges.getD (oe.idxOf eid) (0, 0)`
  have hCG_edge_get : ∀ eid, eid ∈ oe →
      (CG.origPiece i).edges.getD (oe.idxOf eid) (0, 0) =
        (ov.idxOf (G.edges.getD eid (0, 0)).1, ov.idxOf (G.edges.getD eid (0, 0)).2) := fun eid hoe_m => by
    have hlt_oe : oe.idxOf eid < oe.length := List.idxOf_lt_length_of_mem hoe_m
    have hlt_map : oe.idxOf eid < ((rocBagOrigEdgeList V subV subE i).map fun eid =>
        ((rocBagOrigVertList V subV i).idxOf (G.edges.getD eid (0, 0)).1,
         (rocBagOrigVertList V subV i).idxOf (G.edges.getD eid (0, 0)).2)).length := by
      rw [List.length_map]; exact hlt_oe
    change ((rocBagOrigEdgeList V subV subE i).map fun eid =>
        ((rocBagOrigVertList V subV i).idxOf (G.edges.getD eid (0, 0)).1,
         (rocBagOrigVertList V subV i).idxOf (G.edges.getD eid (0, 0)).2)).getD (oe.idxOf eid) (0, 0) = _
    rw [List.getD_eq_getElem _ _ hlt_map, List.getElem_map,
      ← List.getD_eq_getElem _ 0 hlt_oe, getD_idxOf_of_mem hoe_m]
  -- Prove `W_i.IsValid (CG.origPiece i) (List.range (CG.ports i).length) req_i.row`
  have hWi_val : W_i.IsValid (CG.origPiece i) (List.range (CG.ports i).length) req_i.row := by
    refine ⟨by simp [W_i], by simp [W_i], by simp [W_i], ?_, ?_, ?_⟩
    · intro u hu
      wr_set x : Fin req_i.row.graph.n := ⟨u, hu⟩
      rw [hW_br_get x, hW_tr_get x]
      have htoFin : (((vSet x).image ov.idxOf).toList).toFinset = (vSet x).image ov.idxOf := by
        ext w; simp
      refine ⟨Finset.nodup_toList _, ?_, ?_, Finset.nodup_toList _, ?_, ?_⟩
      · intro w hw
        rw [htoFin, Finset.mem_image] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact List.idxOf_lt_length_of_mem ((hmem_ov v).mpr (hv_sub x hv))
      · ext p
        simp only [htoFin, Finset.mem_inter, Finset.mem_image, List.mem_toFinset, List.mem_range]
        have hports_len : (CG.ports i).length = (V.chSeps.getD i.1 []).length := by
          simp [CG, rocBagConcreteGlue]
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hp_lt⟩
          have hp_sc : ov.idxOf v < (V.chSeps.getD i.1 []).length := by
            simpa [hports_len] using hp_lt
          have hv_ov : v ∈ ov := (hmem_ov v).mpr (hv_sub x hv)
          have hv_sc : v = (V.chSeps.getD i.1 []).getD (ov.idxOf v) 0 := by
            have h1 := getD_idxOf_of_mem hv_ov
            conv_lhs => rw [← h1]
            have hlt_ov : ov.idxOf v < (V.chSeps.getD i.1 [] ++ (subV i.1 \ (V.chSeps.getD i.1 []).toFinset).toList).length :=
              List.idxOf_lt_length_of_mem hv_ov
            change (V.chSeps.getD i.1 [] ++ (subV i.1 \ (V.chSeps.getD i.1 []).toFinset).toList).getD (ov.idxOf v) 0 = _
            rw [List.getD_eq_getElem _ _ hlt_ov, List.getElem_append_left hp_sc, List.getD_eq_getElem _ _ hp_sc]
          have hv_in_sc : v ∈ (V.chSeps.getD i.1 []).toFinset := by
            rw [hv_sc, List.mem_toFinset, List.getD_eq_getElem _ _ hp_sc]; exact List.getElem_mem hp_sc
          have hv_inter' : v ∈ vSet x ∩ (V.chSeps.getD i.1 []).toFinset := Finset.mem_inter.mpr ⟨hv, hv_in_sc⟩
          rw [hv_inter x, List.mem_toFinset, List.mem_map] at hv_inter'
          obtain ⟨k, hk, hkv⟩ := hv_inter'
          have hk_lt : k < (V.chSeps.getD i.1 []).length := (hR.2.2.1 x.1 x.2).2 k hk
          have hk_eq : k = ov.idxOf v := injOn_getD_of_nodup hnd
            (Finset.mem_range.mpr hk_lt) (Finset.mem_range.mpr hp_sc) (hkv.trans hv_sc)
          rw [List.mem_map]
          refine ⟨k, hk, ?_⟩
          have hk_rl : k < (List.range (CG.ports i).length).length := by rw [List.length_range, hports_len]; exact hk_lt
          rw [List.getD_eq_getElem _ _ hk_rl, List.getElem_range, hk_eq]
        · rw [List.mem_map]
          rintro ⟨k, hk, rfl⟩
          have hk_lt : k < (V.chSeps.getD i.1 []).length := (hR.2.2.1 x.1 x.2).2 k hk
          have hk_rl : k < (List.range (CG.ports i).length).length := by rw [List.length_range, hports_len]; exact hk_lt
          rw [List.getD_eq_getElem _ _ hk_rl, List.getElem_range]
          have hv_mem : (V.chSeps.getD i.1 []).getD k 0 ∈ vSet x := by
            have h1 : (V.chSeps.getD i.1 []).getD k 0 ∈ vSet x ∩ (V.chSeps.getD i.1 []).toFinset := by
              rw [hv_inter x, List.mem_toFinset, List.mem_map]; exact ⟨k, hk, rfl⟩
            exact (Finset.mem_inter.mp h1).1
          have hk_ov : k < ov.length := by
            dsimp only [ov, rocBagOrigVertList]; rw [List.length_append]; wr_omega
          have hidx_k : ov.idxOf ((V.chSeps.getD i.1 []).getD k 0) = k := by
            have hget : ov[k]'hk_ov = (V.chSeps.getD i.1 []).getD k 0 := by
              simp only [ov, rocBagOrigVertList]
              rw [List.getElem_append_left hk_lt, List.getD_eq_getElem _ _ hk_lt]
            rw [← hget]; exact List.Nodup.idxOf_getElem hov_nd k hk_ov
          exact ⟨⟨(V.chSeps.getD i.1 []).getD k 0, hv_mem, hidx_k⟩, hports_len.symm ▸ hk_lt⟩
      · intro e he
        rw [Finset.mem_toList, Finset.mem_image] at he
        obtain ⟨eid, heid, rfl⟩ := he
        have hsp := he_spec x eid (htSet_sub x heid)
        have hoe_m : eid ∈ oe := (hmem_oe eid).mpr ⟨hsp.1, hsp.2.1, hv_sub x hsp.2.2.1, hv_sub x hsp.2.2.2⟩
        have hlt_oe : oe.idxOf eid < oe.length := List.idxOf_lt_length_of_mem hoe_m
        refine ⟨by simp [CG, rocBagConcreteGlue, Graph.m, oe]; exact hlt_oe, ?_, ?_⟩
        · rw [htoFin, Finset.mem_image, hCG_edge_get eid hoe_m]
          exact ⟨_, hsp.2.2.1, rfl⟩
        · rw [htoFin, Finset.mem_image, hCG_edge_get eid hoe_m]
          exact ⟨_, hsp.2.2.2, rfl⟩
      · -- Graph isomorphism between `(branchTreeGraph (CG.origPiece i) ((tSet x).image oe.idxOf).toList).induce ((vSet x).image ov.idxOf)`
        -- and `(branchTreeGraph G (tSet x).toList).induce (vSet x)` via `ov.getD · 0` / `ov.idxOf`!
        rw [htoFin]
        have hiso : ((branchTreeGraph (CG.origPiece i) ((tSet x).image oe.idxOf).toList).induce
              (((vSet x).image ov.idxOf : Finset ℕ) : Set ℕ)) ≃g
            ((branchTreeGraph G (tSet x).toList).induce (vSet x : Set ℕ)) :=
          { toFun := fun a => ⟨ov.getD a.1 0, by
              obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp a.2
              rw [← hEq, getD_idxOf_of_mem ((hmem_ov v).mpr (hv_sub x hv))]; exact hv⟩
            invFun := fun b => ⟨ov.idxOf b.1, Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩⟩
            left_inv := fun a => by
              obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp a.2
              apply Subtype.ext; dsimp only
              rw [← hEq, getD_idxOf_of_mem ((hmem_ov v).mpr (hv_sub x hv))]
            right_inv := fun b => by
              apply Subtype.ext; dsimp only
              exact getD_idxOf_of_mem ((hmem_ov b.1).mpr (hv_sub x b.2))
            map_rel_iff' := fun {a b} => by
              obtain ⟨va, hva, ha_eq⟩ := Finset.mem_image.mp a.2
              obtain ⟨vb, hvb, hb_eq⟩ := Finset.mem_image.mp b.2
              have hva_ov : va ∈ ov := (hmem_ov va).mpr (hv_sub x hva)
              have hvb_ov : vb ∈ ov := (hmem_ov vb).mpr (hv_sub x hvb)
              have hga : ov.getD a.1 0 = va := by rw [← ha_eq, getD_idxOf_of_mem hva_ov]
              have hgb : ov.getD b.1 0 = vb := by rw [← hb_eq, getD_idxOf_of_mem hvb_ov]
              change (branchTreeGraph G (tSet x).toList).Adj (ov.getD a.1 0) (ov.getD b.1 0) ↔
                (branchTreeGraph (CG.origPiece i) ((tSet x).image oe.idxOf).toList).Adj a.1 b.1
              rw [hga, hgb]
              constructor
              · rintro ⟨hne, eid, heid_l, hlt_eid, hj⟩
                have heid : eid ∈ tSet x := Finset.mem_toList.mp heid_l
                have hsp := he_spec x eid (htSet_sub x heid)
                have hoe_m : eid ∈ oe := (hmem_oe eid).mpr ⟨hsp.1, hsp.2.1, hv_sub x hsp.2.2.1, hv_sub x hsp.2.2.2⟩
                have hlt_oe : oe.idxOf eid < oe.length := List.idxOf_lt_length_of_mem hoe_m
                refine ⟨fun hEq => hne (by rw [← hga, ← hgb, hEq]), oe.idxOf eid,
                  Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨eid, heid, rfl⟩),
                  by simp [CG, rocBagConcreteGlue, Graph.m, oe]; exact hlt_oe, ?_⟩
                rw [hCG_edge_get eid hoe_m]
                rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by rw [h1, ha_eq], by rw [h2, hb_eq]⟩
                · exact Or.inr ⟨by rw [h1, hb_eq], by rw [h2, ha_eq]⟩
              · rintro ⟨hne, e, he_l, hlt_e, hj⟩
                obtain ⟨eid, heid, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp he_l)
                have hsp := he_spec x eid (htSet_sub x heid)
                have hoe_m : eid ∈ oe := (hmem_oe eid).mpr ⟨hsp.1, hsp.2.1, hv_sub x hsp.2.2.1, hv_sub x hsp.2.2.2⟩
                rw [hCG_edge_get eid hoe_m] at hj
                refine ⟨fun hEq => hne (by rw [← ha_eq, ← hb_eq, hEq]), eid,
                  Finset.mem_toList.mpr heid, hsp.2.1, ?_⟩
                have he1_ov : (G.edges.getD eid (0, 0)).1 ∈ ov := (hmem_ov _).mpr (hv_sub x hsp.2.2.1)
                have he2_ov : (G.edges.getD eid (0, 0)).2 ∈ ov := (hmem_ov _).mpr (hv_sub x hsp.2.2.2)
                rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨injOn_idxOf_toFinset hov_nd (List.mem_toFinset.mpr he1_ov)
                      (List.mem_toFinset.mpr hva_ov) (h1.trans ha_eq.symm),
                    injOn_idxOf_toFinset hov_nd (List.mem_toFinset.mpr he2_ov)
                      (List.mem_toFinset.mpr hvb_ov) (h2.trans hb_eq.symm)⟩
                · exact Or.inr ⟨injOn_idxOf_toFinset hov_nd (List.mem_toFinset.mpr he1_ov)
                      (List.mem_toFinset.mpr hvb_ov) (h1.trans hb_eq.symm),
                    injOn_idxOf_toFinset hov_nd (List.mem_toFinset.mpr he2_ov)
                      (List.mem_toFinset.mpr hva_ov) (h2.trans ha_eq.symm)⟩ }
        exact ⟨hiso.connected_iff.mpr (htSet_tree x).1, hiso.isAcyclic_iff.mpr (htSet_tree x).2⟩
    · intro u hu v hv huv
      rw [hW_br_get ⟨u, hu⟩, hW_br_get ⟨v, hv⟩, Finset.disjoint_left]
      intro w hw1 hw2
      simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_image] at hw1 hw2
      obtain ⟨v1, hv1, rfl⟩ := hw1
      obtain ⟨v2, hv2, hEq⟩ := hw2
      have hv_eq := injOn_idxOf_toFinset hov_nd
        (List.mem_toFinset.mpr ((hmem_ov v2).mpr (hv_sub ⟨v, hv⟩ hv2)))
        (List.mem_toFinset.mpr ((hmem_ov v1).mpr (hv_sub ⟨u, hu⟩ hv1))) hEq
      exact Finset.disjoint_left.mp (hv_disj ⟨u, hu⟩ ⟨v, hv⟩ (by intro h; exact huv (congrArg Fin.val h)))
        hv1 (hv_eq ▸ hv2)
    · intro e
      rw [hW_jn_get e]
      obtain ⟨h1, h2, a, ha, b, hb, hj⟩ := hj_spec e
      have hha : a ∈ subV i.1 := hv_sub _ ha
      have hhb : b ∈ subV i.1 := hv_sub _ hb
      have hends : (G.edges.getD (jEdge e) (0, 0)).1 ∈ subV i.1 ∧ (G.edges.getD (jEdge e) (0, 0)).2 ∈ subV i.1 := by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hha, hhb⟩
        · exact ⟨hhb, hha⟩
      have hoe_m : jEdge e ∈ oe := (hmem_oe _).mpr ⟨h1, h2, hends.1, hends.2⟩
      have hlt_oe : oe.idxOf (jEdge e) < (CG.origPiece i).m := by
        simp [CG, rocBagConcreteGlue, Graph.m, oe]; exact List.idxOf_lt_length_of_mem hoe_m
      have he1_lt : (req_i.row.graph.edge e).1 < req_i.row.graph.n := (hR.1.1 _ (List.getElem_mem e.2)).1
      have he2_lt : (req_i.row.graph.edge e).2 < req_i.row.graph.n := (hR.1.1 _ (List.getElem_mem e.2)).2
      refine ⟨hlt_oe, ov.idxOf a, ?_, ov.idxOf b, ?_, ?_⟩
      · rw [hW_br_get ⟨_, he1_lt⟩]; simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_image]
        exact ⟨a, ha, rfl⟩
      · rw [hW_br_get ⟨_, he2_lt⟩]; simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_image]
        exact ⟨b, hb, rfl⟩
      · have hget : (CG.origPiece i).edge ⟨oe.idxOf (jEdge e), hlt_oe⟩ =
            (ov.idxOf (G.edges.getD (jEdge e) (0, 0)).1, ov.idxOf (G.edges.getD (jEdge e) (0, 0)).2) := by
          simp only [Graph.edge, CG, rocBagConcreteGlue, List.getElem_map]
          have hlt' : oe.idxOf (jEdge e) < oe.length := List.idxOf_lt_length_of_mem hoe_m
          rw [← List.getD_eq_getElem _ 0 hlt', getD_idxOf_of_mem hoe_m]
        rw [hget]
        rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨by rw [h3], by rw [h4]⟩
        · exact Or.inr ⟨by rw [h3], by rw [h4]⟩
  exact ⟨hR, vSet, eSet, jEdge, W_i, hWi_val, hbr_img, fun x => (htr_img x).symm ▸ htSet_sub x, hjn_img,
    hv_sub, he_spec, hj_spec, hvP1, hvP2, heP1, heP2, hjP1, hjP2⟩

/-! ## Section 4: Table lookup hit, unique parent join, and `rocBagLift_isBagLiftStep` -/

/-- When `(req.row.toRow (S.map B.idxOf) ...).HasModel V.J`, any `TableLookupResult` against
`V.tbl` must be `some W_J` with `W_J.IsValid V.J (V.S.map V.B.idxOf) req.row`. -/
theorem rocBag_tableLookup_hit {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    {R : ConcreteRow} (hR : R.IsValid V.S.length) (hdet : R.detail ≤ d')
    (hmod : (R.toRow (V.S.map V.B.idxOf) V.hS_ren_nd (by simpa using hR)).HasModel V.J)
    {res : Option RowWitness} (hlook : TableLookupResult V.S.length R V.tbl res) :
    ∃ W_J : RowWitness, res = some W_J ∧ W_J.IsValid V.J (V.S.map V.B.idxOf) R := by
  have hlen : (V.S.map V.B.idxOf).length = V.S.length := List.length_map _
  have hR' : R.IsValid (V.S.map V.B.idxOf).length := hlen ▸ hR
  have hmem_fol : (⟦R.toRow (V.S.map V.B.idxOf) V.hS_ren_nd hR'⟧ :
      RowClass (V.S.map V.B.idxOf).toFinset) ∈ folio V.J (V.S.map V.B.idxOf).toFinset d' :=
    ⟨by change (R.toRow (V.S.map V.B.idxOf) V.hS_ren_nd hR').detail ≤ d'; rw [ConcreteRow.toRow_detail]; exact hdet, hmod⟩
  obtain ⟨e, he_mem, he_val, he_eq⟩ := V.htbl.2.2 _ hmem_fol
  cases res with
  | none =>
    exfalso
    have hfalse := hlook e he_mem
    have htrue : rowIsoCheck V.S.length R e.1 = true := by
      rw [← hlen, rowIsoCheck_eq_true_iff V.hS_ren_nd hR' he_val]
      exact Quotient.exact he_eq.symm
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  | some W_J =>
    obtain ⟨e', he'_mem, perm, hiso, hpull⟩ := hlook
    have he'_val := V.htbl.1 e' he'_mem
    refine ⟨W_J, rfl, ?_⟩
    rw [hpull]
    have hiso' : isRowIsoPerm (V.S.map V.B.idxOf).length R e'.1 perm = true := by simpa using hiso
    exact RowWitness.pullback_isValid V.hS_ren_nd hR' he'_val.1 hiso' he'_val.2.2

/-- Bundled post-scan data of `W_J` on bag view `V`, produced by Phase 1 and consumed by Phase 2. -/
structure RocBagScannedData {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    (req : LiftReq) (numBr numJn : ℕ) (W_J : RowWitness)
    (gBrOf : List ℕ) (usedList : List ℕ)
    (trFn jnFn : ℕ → List ℕ)
    (ctxV ctxE ctxJ : List (ℕ × ℕ)) : Prop where
  gBrOf_len : gBrOf.length = V.J.n
  gBrOf_spec : ∀ v < V.J.n,
    (∀ u < req.row.graph.n, gBrOf.getD v req.row.graph.n = u ↔ v ∈ (W_J.branches.getD u []).toFinset) ∧
    gBrOf.getD v req.row.graph.n ≤ req.row.graph.n
  used_nd : usedList.Nodup
  used_lt : ∀ i ∈ usedList, i < V.chSeps.length
  unused_ok : ∀ i : Fin V.chSeps.length, i.1 ∉ usedList →
    (∀ w, (V.chSeps.getD i.1 []).length ≤ w → w < (V.chGraphs.getD i.1 ⟨0, []⟩).n →
      ∀ u < req.row.graph.n, rocBagRepEmb V i w ∉ (W_J.branches.getD u []).toFinset) ∧
    (∀ u < req.row.graph.n, ∀ eid ∈ W_J.branchTrees.getD u [], rocBagESup V eid ≠ i.1 + 1) ∧
    (∀ e : Fin req.row.graph.m, rocBagESup V (W_J.joinEdges.getD e.1 0) ≠ i.1 + 1)
  trFn_spec : ∀ i < V.chSeps.length, ∀ eid,
    eid ∈ trFn i ↔
      rocBagESup V eid = i + 1 ∧ ∃ u < req.row.graph.n, eid ∈ W_J.branchTrees.getD u []
  jnFn_spec : ∀ i < V.chSeps.length, ∀ e,
    e ∈ jnFn i ↔
      e < req.row.graph.m ∧ rocBagESup V (W_J.joinEdges.getD e 0) = i + 1
  ctxV_sub : ∀ p ∈ ctxV, p.1 < numBr ∧ p.2 ∈ V.B
  ctxV_len : ctxV.length ≤ V.B.length
  ctxV_iff : ∀ g < numBr, ∀ v, (g, v) ∈ ctxV ↔
    ∃ x : Fin req.row.graph.n, req.brIds.getD x.1 numBr = g ∧
      ∃ k < V.B.length, k ∈ W_J.branches.getD x.1 [] ∧ V.B.getD k 0 = v
  ctxE_sub : ∀ p ∈ ctxE, p.1 < numBr ∧ p.2 ∈ V.ownedE
  ctxE_len : ctxE.length ≤ V.ownedE.length
  ctxE_iff : ∀ g < numBr, ∀ origE, (g, origE) ∈ ctxE ↔
    ∃ x : Fin req.row.graph.n, req.brIds.getD x.1 numBr = g ∧
      ∃ eid ∈ W_J.branchTrees.getD x.1 [], eid < V.ownedE.length ∧ V.ownedE.getD eid 0 = origE
  ctxJ_sub : ∀ p ∈ ctxJ, p.1 < numJn ∧ p.2 ∈ V.ownedE
  ctxJ_len : ctxJ.length ≤ V.ownedE.length
  ctxJ_fwd : ∀ e : Fin req.row.graph.m,
    W_J.joinEdges.getD e.1 0 < V.ownedE.length →
    req.jnIds.getD e.1 numJn < numJn →
    (req.jnIds.getD e.1 numJn, V.ownedE.getD (W_J.joinEdges.getD e.1 0) 0) ∈ ctxJ
  ctxJ_bwd : ∀ p ∈ ctxJ, p.1 < numJn ∧
    ∃ e : Fin req.row.graph.m, req.jnIds.getD e.1 numJn = p.1 ∧
      W_J.joinEdges.getD e.1 0 < V.ownedE.length ∧
      V.ownedE.getD (W_J.joinEdges.getD e.1 0) 0 = p.2

/-- Per-used-child extracted `LiftReq` specification (produced by Phase 2 for each `i ∈ usedList`). -/
structure RocBagChildTaskSpec {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    (req : LiftReq) (numBr numJn : ℕ) (W_J : RowWitness)
    (gBrOf : List ℕ) (trFn jnFn : ℕ → List ℕ)
    (i : ℕ) (req_i : LiftReq) where
  hi : i < V.chSeps.length
  numParts : ℕ
  partOf : List ℕ
  partBranch : List ℕ
  padPorts : List ℕ
  hEx :
    let sc := V.chSeps.getD i []
    let H := V.chGraphs.getD i ⟨0, []⟩
    let brOfLoc := (List.range H.n).map fun w => gBrOf.getD (rocBagRepEmb V ⟨i, hi⟩ w) req.row.graph.n
    let trPairs := (trFn i).map fun eid => (rocBagELocU V eid, rocBagELocV V eid)
    let jnPairs := (jnFn i).map fun e =>
      let eid := W_J.joinEdges.getD e 0
      (rocBagELocU V eid, rocBagELocV V eid)
    LocalRowExtraction sc.length H.n req.row.graph.n brOfLoc trPairs jnPairs
      numParts partOf partBranch padPorts req_i.row
  hbrIds_len : req_i.brIds.length = req_i.row.graph.n
  hbrIds_part : ∀ idx < numParts,
    req_i.brIds.getD idx numBr = req.brIds.getD (partBranch.getD idx 0) numBr
  hbrIds_pad : ∀ t < padPorts.length,
    req_i.brIds.getD (numParts + t) numBr = numBr
  hjnIds_len : req_i.jnIds.length = req_i.row.graph.m
  hjnIds_spec : ∀ e_i : Fin req_i.row.graph.m,
    let H := V.chGraphs.getD i ⟨0, []⟩
    let p₁ := (req_i.row.graph.edge e_i).1
    let p₂ := (req_i.row.graph.edge e_i).2
    ∃ e ∈ jnFn i,
      let eid := W_J.joinEdges.getD e 0
      let q₁ := partOf.getD (rocBagELocU V eid) H.n
      let q₂ := partOf.getD (rocBagELocV V eid) H.n
      ((q₁ = p₁ ∧ q₂ = p₂) ∨ (q₁ = p₂ ∧ q₂ = p₁)) ∧
      req_i.jnIds.getD e_i.1 numJn = req.jnIds.getD e numJn

/-- Helper: given any `ConcreteGlue CG` matching `V`'s `J`/`repPiece`/`repEmb`/`eSup`,
a `RocBagChildTaskSpec` yields `CG.IsLocalPieceRow`! -/
private theorem rocBag_childTask_isLocalPieceRow {G : Graph} {d' eMax : ℕ}
    (hG : G.IsValid) (V : BagAssemblyView G d' eMax)
    (subV subE : ℕ → Finset ℕ)
    (hSub : ∀ i < V.chSeps.length, subV i ⊆ Finset.range G.n ∧ subE i ⊆ Finset.range G.m ∧
      (V.chSeps.getD i []).toFinset ⊆ subV i ∧
      subV i ∩ V.B.toFinset = (V.chSeps.getD i []).toFinset ∧
      Disjoint (subE i) V.ownedE.toFinset)
    (hDisj : ∀ i < V.chSeps.length, ∀ j < V.chSeps.length, i ≠ j →
      subV i ∩ subV j ⊆ V.B.toFinset ∧ Disjoint (subE i) (subE j))
    {req : LiftReq} {numBr numJn : ℕ} {W_J : RowWitness}
    {gBrOf usedList : List ℕ} {trFn jnFn : ℕ → List ℕ} {ctxV ctxE ctxJ : List (ℕ × ℕ)}
    (hR : req.row.IsValid V.S.length)
    (hWJ : W_J.IsValid V.J (V.S.map V.B.idxOf) req.row)
    (hSc : RocBagScannedData V req numBr numJn W_J gBrOf usedList trFn jnFn ctxV ctxE ctxJ)
    {i : Fin V.chSeps.length} {req_i : LiftReq}
    (hT : RocBagChildTaskSpec V req numBr numJn W_J gBrOf trFn jnFn i.1 req_i) :
    let CG := rocBagConcreteGlue hG V subV subE hSub hDisj
    let H := V.chGraphs.getD i.1 ⟨0, []⟩
    CG.IsLocalPieceRow (V.S.map V.B.idxOf) req.row W_J i
      (partsOfPartOf H.n hT.numParts hT.partOf) hT.partBranch hT.padPorts req_i.row := by
  intro CG H
  have hCG_J : CG.J = V.J := rfl
  have hCG_rep : CG.repPiece i = H := rfl
  have hCG_emb : CG.repEmb i = rocBagRepEmb V i := rfl
  have hCG_eSup : CG.eSup = rocBagESup V := rfl
  have hWJ_CG : W_J.IsValid CG.J (V.S.map V.B.idxOf) req.row := hWJ
  have hi_cg : i.1 < V.chGraphs.length := V.hchLen.symm ▸ i.2
  have hH_simp : H.IsSimple := by
    dsimp only [H]; rw [List.getD_eq_getElem _ _ hi_cg]; exact (V.hchGraphs i.1 hi_cg).1
  wr_set brOfLoc := (List.range H.n).map fun w => gBrOf.getD (rocBagRepEmb V i w) req.row.graph.n
  wr_set trPairs := (trFn i.1).map fun eid => (rocBagELocU V eid, rocBagELocV V eid)
  wr_set jnPairs := (jnFn i.1).map fun e =>
    let eid := W_J.joinEdges.getD e 0
    (rocBagELocU V eid, rocBagELocV V eid)
  have hbr_get : ∀ w < H.n, brOfLoc.getD w req.row.graph.n = gBrOf.getD (rocBagRepEmb V i w) req.row.graph.n := fun w hw => by
    rw [List.getD_eq_getElem _ _ (by simp [brOfLoc, hw])]; simp [brOfLoc]
  have hbr_spec : ∀ w < (CG.repPiece i).n,
      (∀ u < req.row.graph.n, brOfLoc.getD w req.row.graph.n = u ↔ CG.repEmb i w ∈ (W_J.branches.getD u []).toFinset) ∧
      brOfLoc.getD w req.row.graph.n ≤ req.row.graph.n := fun w hw => by
    have hw' : w < H.n := hw
    rw [hbr_get w hw']
    exact hSc.gBrOf_spec (CG.repEmb i w) (CG.repEmb_lt i w hw)
  have heid_ends : ∀ eid, eid < V.J.m → rocBagESup V eid = i.1 + 1 →
      rocBagELocU V eid < H.n ∧ rocBagELocV V eid < H.n ∧
      H.adj.Adj (rocBagELocU V eid) (rocBagELocV V eid) ∧
      V.J.edges.getD eid (0, 0) = (rocBagRepEmb V i (rocBagELocU V eid), rocBagRepEmb V i (rocBagELocV V eid)) := by
    intro eid heid hsup
    have hge : V.ownedE.length ≤ eid := by
      by_contra hlt
      have hlt' : eid < V.ownedE.length := by wr_omega
      have h0 := rocBagESup_ctx V hlt'
      wr_omega
    obtain ⟨j, hj, h1, h2⟩ := rocBag_exists_edge_interval V hge heid
    have ⟨hs, hu, hv⟩ := rocBagESup_piece V hj h1 h2
    have hji : j = i.1 := by wr_omega
    have hj_i : i.1 < V.chGraphs.length := hji ▸ hj
    have h1' : rocBagChEdgeOff V i.1 ≤ eid := hji ▸ h1
    have h2' : eid < rocBagChEdgeOff V (i.1 + 1) := hji ▸ h2
    have hu' : rocBagELocU V eid = (H.edges.getD (eid - rocBagChEdgeOff V i.1) (0, 0)).1 := by
      dsimp only [H]; rw [← hji]; exact hu
    have hv' : rocBagELocV V eid = (H.edges.getD (eid - rocBagChEdgeOff V i.1) (0, 0)).2 := by
      dsimp only [H]; rw [← hji]; exact hv
    have ht : eid - rocBagChEdgeOff V i.1 < H.m := by
      rw [rocBagChEdgeOff_succ] at h2'; dsimp only [H]; wr_omega
    have he_mem : H.edges.getD (eid - rocBagChEdgeOff V i.1) (0, 0) ∈ H.edges := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hlt_e := hH_simp.1 _ he_mem
    have hne_e := hH_simp.2.1 _ he_mem
    have hj_eq := rocBag_J_edge_piece V hj_i ht
    rw [Nat.add_sub_cancel' h1'] at hj_eq
    refine ⟨hu' ▸ hlt_e.1, hv' ▸ hlt_e.2, ?_, ?_⟩
    · rw [hu', hv']; exact ⟨hne_e, _, he_mem, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hu', hv']; exact hj_eq
  have htr_iff : ∀ w₁ w₂, (localPairGraph (CG.repPiece i).n trPairs).Adj w₁ w₂ ↔
      ∃ u < req.row.graph.n, brOfLoc.getD w₁ req.row.graph.n = u ∧ brOfLoc.getD w₂ req.row.graph.n = u ∧
        (CG.localBranchAdj W_J i u).Adj w₁ w₂ := by
    intro w₁ w₂; constructor
    · rintro ⟨hne, h1, h2, p, hp, hj⟩
      obtain ⟨eid, heid_tr, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hsup, u, hu, heid_bt⟩ := (hSc.trFn_spec i.1 i.2 eid).mp heid_tr
      have htree := (hWJ.2.2.2.1 u hu).2.2.2.2.1 eid heid_bt
      have ⟨hu_lt, hv_lt, _, hedge_eq⟩ := heid_ends eid htree.1 hsup
      have hj_J : Joins (CG.J.edges.getD eid (0, 0)) (CG.repEmb i w₁) (CG.repEmb i w₂) := by
        rw [hCG_J, hCG_emb, hedge_eq]
        rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨congrArg (rocBagRepEmb V i) h3, congrArg (rocBagRepEmb V i) h4⟩
        · exact Or.inr ⟨congrArg (rocBagRepEmb V i) h3, congrArg (rocBagRepEmb V i) h4⟩
      have hj_V : Joins (V.J.edges.getD eid (0, 0)) (rocBagRepEmb V i w₁) (rocBagRepEmb V i w₂) := hj_J
      have hw1_br : CG.repEmb i w₁ ∈ (W_J.branches.getD u []).toFinset := by
        rw [hCG_emb]
        rcases hj_V with ⟨h3, _⟩ | ⟨_, h4⟩
        · rw [← h3]; exact htree.2.1
        · rw [← h4]; exact htree.2.2
      have hw2_br : CG.repEmb i w₂ ∈ (W_J.branches.getD u []).toFinset := by
        rw [hCG_emb]
        rcases hj_V with ⟨_, h4⟩ | ⟨h3, _⟩
        · rw [← h4]; exact htree.2.2
        · rw [← h3]; exact htree.2.1
      exact ⟨u, hu, ((hbr_spec w₁ h1).1 u hu).mpr hw1_br, ((hbr_spec w₂ h2).1 u hu).mpr hw2_br,
        ⟨hne, h1, h2, eid, heid_bt, htree.1, hsup, hj_J⟩⟩
    · rintro ⟨u, hu, _, _, ⟨hne, h1, h2, eid, heid_bt, hlt_eid, hsup, hj_J⟩⟩
      have hsup' : rocBagESup V eid = i.1 + 1 := hsup
      have hlt_eid' : eid < V.J.m := hlt_eid
      have heid_tr : eid ∈ trFn i.1 := (hSc.trFn_spec i.1 i.2 eid).mpr ⟨hsup', u, hu, heid_bt⟩
      have ⟨hu_lt, hv_lt, _, hedge_eq⟩ := heid_ends eid hlt_eid' hsup'
      rw [hCG_J, hCG_emb, hedge_eq] at hj_J
      refine ⟨hne, h1, h2, (rocBagELocU V eid, rocBagELocV V eid),
        List.mem_map.mpr ⟨eid, heid_tr, rfl⟩, ?_⟩
      rcases hj_J with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨CG.repEmb_inj i hu_lt h1 h3, CG.repEmb_inj i hv_lt h2 h4⟩
      · exact Or.inr ⟨CG.repEmb_inj i hu_lt h2 h3, CG.repEmb_inj i hv_lt h1 h4⟩
  have hjn_sound : ∀ je ∈ jnPairs, je.1 < (CG.repPiece i).n ∧ je.2 < (CG.repPiece i).n ∧
      (CG.repPiece i).adj.Adj je.1 je.2 := by
    intro je hje
    obtain ⟨e, he_jn, rfl⟩ := List.mem_map.mp hje
    obtain ⟨he_lt, hsup⟩ := (hSc.jnFn_spec i.1 i.2 e).mp he_jn
    have hlt_eid := (hWJ.2.2.2.2.2 ⟨e, he_lt⟩).1
    have ⟨h1, h2, h3, _⟩ := heid_ends _ hlt_eid hsup
    exact ⟨h1, h2, h3⟩
  have hjn_comp : ∀ j : Fin req.row.graph.m, CG.eSup (W_J.joinEdges.getD j.1 0) = i.1 + 1 →
      ∀ w₁ < (CG.repPiece i).n, ∀ w₂ < (CG.repPiece i).n,
        Joins (CG.J.edges.getD (W_J.joinEdges.getD j.1 0) (0, 0)) (CG.repEmb i w₁) (CG.repEmb i w₂) →
        brOfLoc.getD w₁ req.row.graph.n = (req.row.graph.edge j).1 →
        brOfLoc.getD w₂ req.row.graph.n = (req.row.graph.edge j).2 →
        ∃ je ∈ jnPairs, (je.1 = w₁ ∧ je.2 = w₂) ∨ (je.1 = w₂ ∧ je.2 = w₁) := by
    intro j hsup w₁ hw₁ w₂ hw₂ hj_J _ _
    have hsup' : rocBagESup V (W_J.joinEdges.getD j.1 0) = i.1 + 1 := hsup
    have he_jn : j.1 ∈ jnFn i.1 := (hSc.jnFn_spec i.1 i.2 j.1).mpr ⟨j.2, hsup'⟩
    have hlt_eid := (hWJ.2.2.2.2.2 j).1
    have ⟨hu_lt, hv_lt, _, hedge_eq⟩ := heid_ends _ hlt_eid hsup'
    rw [hCG_J, hCG_emb, hedge_eq] at hj_J
    refine ⟨(rocBagELocU V (W_J.joinEdges.getD j.1 0), rocBagELocV V (W_J.joinEdges.getD j.1 0)),
      List.mem_map.mpr ⟨j.1, he_jn, rfl⟩, ?_⟩
    rcases hj_J with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨CG.repEmb_inj i hu_lt hw₁ h3, CG.repEmb_inj i hv_lt hw₂ h4⟩
    · exact Or.inr ⟨CG.repEmb_inj i hu_lt hw₂ h3, CG.repEmb_inj i hv_lt hw₁ h4⟩
  have hEx' : LocalRowExtraction (CG.ports i).length (CG.repPiece i).n req.row.graph.n
      brOfLoc trPairs jnPairs hT.numParts hT.partOf hT.partBranch hT.padPorts req_i.row := by
    simpa [CG, rocBagConcreteGlue, H, brOfLoc, trPairs, jnPairs] using hT.hEx
  exact extractLocalRow_isLocalPieceRow CG (by simpa using hR) hWJ_CG i
    (by simp [brOfLoc, hCG_rep]) hbr_spec htr_iff hjn_sound hjn_comp hEx'

/-- Bundled child realization data for a single used child `i`, eliminating deeply nested
`Classical.choose` chains inside `rocBagLift_isBagLiftStep`. -/
private structure RocBagChildBundle {G : Graph} {d' eMax : ℕ}
    (hG : G.IsValid) (V : BagAssemblyView G d' eMax)
    (subV subE : ℕ → Finset ℕ)
    (hSub : ∀ i < V.chSeps.length, subV i ⊆ Finset.range G.n ∧ subE i ⊆ Finset.range G.m ∧
      (V.chSeps.getD i []).toFinset ⊆ subV i ∧
      subV i ∩ V.B.toFinset = (V.chSeps.getD i []).toFinset ∧
      Disjoint (subE i) V.ownedE.toFinset)
    (hDisj : ∀ i < V.chSeps.length, ∀ j < V.chSeps.length, i ≠ j →
      subV i ∩ subV j ⊆ V.B.toFinset ∧ Disjoint (subE i) (subE j))
    (vChild eChild jChild : ℕ → List (ℕ × ℕ))
    (req : LiftReq) (numBr numJn : ℕ) (W_J : RowWitness)
    (gBrOf : List ℕ) (trFn jnFn : ℕ → List ℕ)
    (childTasks : List (ℕ × LiftReq)) (i : Fin V.chSeps.length) where
  req_i : LiftReq
  hmem : (i.1, req_i) ∈ childTasks
  hT : RocBagChildTaskSpec V req numBr numJn W_J gBrOf trFn jnFn i.1 req_i
  hRi : req_i.row.IsValid (V.chSeps.getD i.1 []).length
  vSet : Fin req_i.row.graph.n → Finset ℕ
  eSet : Fin req_i.row.graph.n → Finset ℕ
  jEdge : Fin req_i.row.graph.m → ℕ
  W_i : RowWitness
  hWi_val : W_i.IsValid ((rocBagConcreteGlue hG V subV subE hSub hDisj).origPiece i)
    (List.range ((rocBagConcreteGlue hG V subV subE hSub hDisj).ports i).length) req_i.row
  hbr_img : ∀ x : Fin req_i.row.graph.n,
    ((W_i.branches.getD x.1 []).toFinset.image ((rocBagConcreteGlue hG V subV subE hSub hDisj).origVert i)) = vSet x
  htr_img : ∀ x : Fin req_i.row.graph.n,
    ((W_i.branchTrees.getD x.1 []).toFinset.image ((rocBagConcreteGlue hG V subV subE hSub hDisj).origEdge i)) ⊆ eSet x
  hjn_img : ∀ e : Fin req_i.row.graph.m,
    (rocBagConcreteGlue hG V subV subE hSub hDisj).origEdge i (W_i.joinEdges.getD e.1 0) = jEdge e
  hv_sub : ∀ x, vSet x ⊆ subV i.1
  he_spec : ∀ x, ∀ eid ∈ eSet x, eid ∈ subE i.1 ∧ eid < G.m ∧
    (G.edges.getD eid (0, 0)).1 ∈ vSet x ∧ (G.edges.getD eid (0, 0)).2 ∈ vSet x
  hj_spec : ∀ e : Fin req_i.row.graph.m, jEdge e ∈ subE i.1 ∧ jEdge e < G.m ∧
    ∃ a ∈ vSet ⟨(req_i.row.graph.edge e).1, (hRi.1.1 _ (List.getElem_mem e.2)).1⟩,
    ∃ b ∈ vSet ⟨(req_i.row.graph.edge e).2, (hRi.1.1 _ (List.getElem_mem e.2)).2⟩,
      Joins (G.edges.getD (jEdge e) (0, 0)) a b
  hvP1 : ∀ p ∈ vChild i.1, p.1 < numBr
  hvP2 : ∀ g < numBr, ∀ v, (g, v) ∈ vChild i.1 ↔
    ∃ x : Fin req_i.row.graph.n, req_i.brIds.getD x.1 numBr = g ∧ v ∈ vSet x
  heP1 : ∀ p ∈ eChild i.1, p.1 < numBr
  heP2 : ∀ g < numBr, ∀ eid, (g, eid) ∈ eChild i.1 ↔
    ∃ x : Fin req_i.row.graph.n, req_i.brIds.getD x.1 numBr = g ∧ eid ∈ eSet x
  hjP1 : ∀ e : Fin req_i.row.graph.m, req_i.jnIds.getD e.1 numJn < numJn →
    (req_i.jnIds.getD e.1 numJn, jEdge e) ∈ jChild i.1
  hjP2 : ∀ p ∈ jChild i.1, p.1 < numJn ∧
    ∃ e : Fin req_i.row.graph.m, req_i.jnIds.getD e.1 numJn = p.1 ∧
      p.2 ∈ subE i.1 ∧ p.2 < G.m ∧
      ∃ a ∈ vSet ⟨(req_i.row.graph.edge e).1, (hRi.1.1 _ (List.getElem_mem e.2)).1⟩,
      ∃ b ∈ vSet ⟨(req_i.row.graph.edge e).2, (hRi.1.1 _ (List.getElem_mem e.2)).2⟩,
        Joins (G.edges.getD p.2 (0, 0)) a b

/-- Helper: given `e : Fin req.row.graph.m` with `rocBagESup V (W_J.joinEdges[e]) = i + 1`,
extract the local endpoints `(w₁, w₂)` in `H_i` and their parent branch IDs `(gBrOf (repEmb i w₁), gBrOf (repEmb i w₂))`. -/
private theorem rocBag_piece_join_endpoints {G : Graph} {d' eMax : ℕ}
    (V : BagAssemblyView G d' eMax)
    {req : LiftReq} {numBr numJn : ℕ} {W_J : RowWitness}
    {gBrOf usedList : List ℕ} {trFn jnFn : ℕ → List ℕ} {ctxV ctxE ctxJ : List (ℕ × ℕ)}
    (hR : req.row.IsValid V.S.length)
    (hWJ : W_J.IsValid V.J (V.S.map V.B.idxOf) req.row)
    (hSc : RocBagScannedData V req numBr numJn W_J gBrOf usedList trFn jnFn ctxV ctxE ctxJ)
    (i : Fin V.chSeps.length) (e : Fin req.row.graph.m)
    (hsup : rocBagESup V (W_J.joinEdges.getD e.1 0) = i.1 + 1) :
    let H := V.chGraphs.getD i.1 ⟨0, []⟩
    let eidJ := W_J.joinEdges.getD e.1 0
    let w₁ := rocBagELocU V eidJ
    let w₂ := rocBagELocV V eidJ
    w₁ < H.n ∧ w₂ < H.n ∧
    ((gBrOf.getD (rocBagRepEmb V i w₁) req.row.graph.n = (req.row.graph.edge e).1 ∧
      gBrOf.getD (rocBagRepEmb V i w₂) req.row.graph.n = (req.row.graph.edge e).2) ∨
     (gBrOf.getD (rocBagRepEmb V i w₁) req.row.graph.n = (req.row.graph.edge e).2 ∧
      gBrOf.getD (rocBagRepEmb V i w₂) req.row.graph.n = (req.row.graph.edge e).1)) := by
  intro H eidJ w₁ w₂
  have hi_cg : i.1 < V.chGraphs.length := V.hchLen.symm ▸ i.2
  have hH_simp : H.IsSimple := by
    dsimp only [H]; rw [List.getD_eq_getElem _ _ hi_cg]; exact (V.hchGraphs i.1 hi_cg).1
  have heidJ_lt : eidJ < V.J.m := (hWJ.2.2.2.2.2 e).1
  have hge : V.ownedE.length ≤ eidJ := by
    by_contra hlt
    have hlt' : eidJ < V.ownedE.length := by wr_omega
    have h0 := rocBagESup_ctx V hlt'
    dsimp only [eidJ] at h0; wr_omega
  obtain ⟨j0, hj0, h1, h2⟩ := rocBag_exists_edge_interval V hge heidJ_lt
  have ⟨hs, hu, hv⟩ := rocBagESup_piece V hj0 h1 h2
  have hji : j0 = i.1 := by dsimp only [eidJ] at hs; wr_omega
  have h1' : rocBagChEdgeOff V i.1 ≤ eidJ := hji ▸ h1
  have h2' : eidJ < rocBagChEdgeOff V (i.1 + 1) := hji ▸ h2
  have hu' : w₁ = (H.edges.getD (eidJ - rocBagChEdgeOff V i.1) (0, 0)).1 := by
    dsimp only [w₁, H]; rw [← hji]; exact hu
  have hv' : w₂ = (H.edges.getD (eidJ - rocBagChEdgeOff V i.1) (0, 0)).2 := by
    dsimp only [w₂, H]; rw [← hji]; exact hv
  have ht : eidJ - rocBagChEdgeOff V i.1 < H.m := by
    rw [rocBagChEdgeOff_succ] at h2'; dsimp only [H]; wr_omega
  have he_mem : H.edges.getD (eidJ - rocBagChEdgeOff V i.1) (0, 0) ∈ H.edges := by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  have hlt_ends := hH_simp.1 _ he_mem
  have hw₁_lt : w₁ < H.n := hu' ▸ hlt_ends.1
  have hw₂_lt : w₂ < H.n := hv' ▸ hlt_ends.2
  have hedge_J := rocBag_J_edge_piece V hi_cg ht
  rw [Nat.add_sub_cancel' h1'] at hedge_J
  have hrep_lt : ∀ w < H.n, rocBagRepEmb V i w < V.J.n := fun w hw => by
    unfold rocBagRepEmb; dsimp only
    have hsc_mem : V.chSeps.getD i.1 [] ∈ V.chSeps := by
      rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2
    split_ifs with hlt
    · have hv_sc : (V.chSeps.getD i.1 []).getD w 0 ∈ V.chSeps.getD i.1 [] := by
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem ((V.hchSeps _ hsc_mem).2 _ hv_sc)) V.hJ_n
    · rw [rocBagBaseAt_eq_chBases V hi_cg]
      have hsucc : rocBagBaseAt V (i.1 + 1) ≤ V.J.n := by
        rw [← rocBagBaseAt_full V]; exact rocBagBaseAt_mono V (by wr_omega)
      rw [rocBagBaseAt_succ, rocBagChPriv] at hsucc
      dsimp only [H] at hw; wr_omega
  obtain ⟨_, aJ, haJ, bJ, hbJ, hjJ⟩ := hWJ.2.2.2.2.2 e
  have hgetJ : V.J.edges.getD eidJ (0, 0) = V.J.edge ⟨eidJ, heidJ_lt⟩ := List.getD_eq_getElem _ _ heidJ_lt
  have hedge_J' : V.J.edges.getD eidJ (0, 0) = (rocBagRepEmb V i w₁, rocBagRepEmb V i w₂) := by
    rw [hedge_J]; dsimp only
    dsimp only [H] at hu' hv'; rw [← hu', ← hv']
  rw [← hgetJ, hedge_J'] at hjJ
  dsimp only [Joins] at hjJ
  have he1_lt := (hR.1.1 _ (List.getElem_mem e.2)).1
  have he2_lt := (hR.1.1 _ (List.getElem_mem e.2)).2
  refine ⟨hw₁_lt, hw₂_lt, ?_⟩
  rcases hjJ with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    exact ⟨((hSc.gBrOf_spec _ (hrep_lt w₁ hw₁_lt)).1 _ he1_lt).mpr (by rw [h3]; exact haJ),
      ((hSc.gBrOf_spec _ (hrep_lt w₂ hw₂_lt)).1 _ he2_lt).mpr (by rw [h4]; exact hbJ)⟩
  · right
    exact ⟨((hSc.gBrOf_spec _ (hrep_lt w₁ hw₁_lt)).1 _ he2_lt).mpr (by rw [h3]; exact hbJ),
      ((hSc.gBrOf_spec _ (hrep_lt w₂ hw₂_lt)).1 _ he1_lt).mpr (by rw [h4]; exact haJ)⟩

/-- **Main Soundness Theorem for Entry 2 (`rocBagLift_isBagLiftStep`):**
if `W_J` is a valid witness of `req.row` in `(V.J, S.map B.idxOf)`, Phase 1 produced valid scanned
data `(gBrOf, usedList, trFn, jnFn, ctxV, ctxE, ctxJ)`, and Phase 2 emitted one child task per
`i ∈ usedList` satisfying `RocBagChildTaskSpec`, then `out` satisfies `IsBagLiftStep`. -/
theorem rocBagLift_isBagLiftStep {G : Graph} {d' eMax : ℕ}
    (hG : G.IsValid) (V : BagAssemblyView G d' eMax)
    {req : LiftReq} {numBr numJn : ℕ} (hreq : req.IsValid V.S.length d' numBr numJn)
    {W_J : RowWitness} (hWJ : W_J.IsValid V.J (V.S.map V.B.idxOf) req.row)
    {gBrOf usedList : List ℕ} {trFn jnFn : ℕ → List ℕ}
    {out : BagLiftOut}
    (hSc : RocBagScannedData V req numBr numJn W_J gBrOf usedList trFn jnFn out.ctxV out.ctxE out.ctxJ)
    (hTasks_fst : out.childTasks.map Prod.fst = usedList)
    (hTasks_spec : ∀ p ∈ out.childTasks, Nonempty (RocBagChildTaskSpec V req numBr numJn W_J gBrOf trFn jnFn p.1 p.2)) :
    IsBagLiftStep V req numBr numJn out := by
  classical
  have hR := hreq.1
  have hdet := hreq.2.1
  have hS_ren_lt : ∀ v ∈ V.S.map V.B.idxOf, v < V.B.length := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact List.idxOf_lt_length_of_mem (V.hS_sub u hu)
  have hTasks_nd : (out.childTasks.map Prod.fst).Nodup := hTasks_fst ▸ hSc.used_nd
  have hTasks_val : ∀ p ∈ out.childTasks,
      p.1 < V.chSeps.length ∧
      let sc := V.chSeps.getD p.1 []
      let H := V.chGraphs.getD p.1 ⟨0, []⟩
      p.2.IsValid sc.length d' numBr numJn ∧
      ∃ (hnd : sc.Nodup) (hR_i : p.2.row.IsValid sc.length),
        ((p.2.row.toRow sc hnd hR_i).map (fun v => sc.idxOf v) (injOn_idxOf_toFinset hnd)).HasModel H := by
    intro p hp
    obtain ⟨hT⟩ := hTasks_spec p hp
    wr_set i : Fin V.chSeps.length := ⟨p.1, hT.hi⟩
    wr_set sc := V.chSeps.getD p.1 []
    wr_set H := V.chGraphs.getD p.1 ⟨0, []⟩
    have hsc_mem : sc ∈ V.chSeps := by
      dsimp only [sc]; rw [List.getD_eq_getElem _ _ hT.hi]; exact List.getElem_mem hT.hi
    have hsc_nd : sc.Nodup := (V.hchSeps sc hsc_mem).1
    let CG0 := rocBagConcreteGlue0 hG V
    have hports_len : (CG0.ports i).length = sc.length := List.length_map _
    have hLoc : CG0.IsLocalPieceRow (V.S.map V.B.idxOf) req.row W_J i
        (partsOfPartOf H.n hT.numParts hT.partOf) hT.partBranch hT.padPorts p.2.row :=
      rocBag_childTask_isLocalPieceRow hG V (fun j => (V.chSeps.getD j []).toFinset)
        (fun _ => ∅)
        (fun j hj => by
          have hm : V.chSeps.getD j [] ∈ V.chSeps := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          have hs := (V.hchSeps _ hm).2
          refine ⟨fun v hv => Finset.mem_range.mpr (V.hB_lt v (hs v (List.mem_toFinset.mp hv))),
            Finset.empty_subset _, Finset.Subset.refl _, ?_, Finset.disjoint_empty_left _⟩
          ext v; simp only [Finset.mem_inter, List.mem_toFinset]; exact ⟨fun h => h.1, fun h => ⟨h, hs v h⟩⟩)
        (fun j hj _ _ _ => by
          have hm : V.chSeps.getD j [] ∈ V.chSeps := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          exact ⟨fun v hv => List.mem_toFinset.mpr ((V.hchSeps _ hm).2 v (List.mem_toFinset.mp (Finset.mem_inter.mp hv).1)),
            Finset.disjoint_empty_left _⟩)
        hR hWJ hSc (i := i) hT
    have hRi_val : p.2.row.IsValid sc.length := hports_len ▸ hLoc.isValid
    have hRi_det : p.2.row.detail ≤ d' :=
      le_trans (ConcreteGlue.IsLocalPieceRow.detail_le CG0 hS_ren_lt hWJ hLoc) hdet
    have hbr_le : ∀ x ∈ p.2.brIds, x ≤ numBr := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [← List.getD_eq_getElem _ numBr hk]
      by_cases hkn : k < hT.numParts
      · rw [hT.hbrIds_part k hkn]
        have hpb := hT.hEx.partBranch_lt k hkn
        have hlen := hreq.2.2.1
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        exact hreq.2.2.2.2.1 _ (List.getElem_mem (by wr_omega))
      · have hRn := hT.hEx.row_n
        have hkl := hT.hbrIds_len
        have ht : k - hT.numParts < hT.padPorts.length := by wr_omega
        have hk_eq : k = hT.numParts + (k - hT.numParts) := by wr_omega
        rw [hk_eq, hT.hbrIds_pad _ ht]
    have hjn_le : ∀ x ∈ p.2.jnIds, x ≤ numJn := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [← List.getD_eq_getElem _ numJn hk]
      have hk_m : k < p.2.row.graph.m := hT.hjnIds_len ▸ hk
      obtain ⟨e, he_jn, _, heq⟩ := hT.hjnIds_spec ⟨k, hk_m⟩
      rw [heq]
      have he_lt := (hSc.jnFn_spec p.1 hT.hi e).mp he_jn |>.1
      have hlen := hreq.2.2.2.1
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact hreq.2.2.2.2.2 _ (List.getElem_mem (by wr_omega))
    have hRi_mod_range : (p.2.row.toRow (List.range sc.length) List.nodup_range (by simpa using hRi_val)).HasModel H := by
      have h := ConcreteGlue.IsLocalPieceRow.hasModel CG0 hLoc
      have hrep : CG0.repPiece i = H := rfl
      rw [hrep] at h
      have hcast : ∀ (n₁ n₂ : ℕ) (h12 : n₁ = n₂)
          (hv1 : p.2.row.IsValid (List.range n₁).length) (hv2 : p.2.row.IsValid (List.range n₂).length),
          (p.2.row.toRow (List.range n₁) List.nodup_range hv1).HasModel H →
          (p.2.row.toRow (List.range n₂) List.nodup_range hv2).HasModel H := by
        rintro n _ rfl _ _ hm; exact hm
      exact hcast _ _ hports_len _ _ h
    have hRi_mod_map : ((p.2.row.toRow sc hsc_nd hRi_val).map (fun v => sc.idxOf v) (injOn_idxOf_toFinset hsc_nd)).HasModel H :=
      (concreteRow_hasModel_range_iff_map_idxOf hsc_nd hRi_val).mp hRi_mod_range
    exact ⟨hT.hi, ⟨hRi_val, hRi_det, hT.hbrIds_len, hT.hjnIds_len, hbr_le, hjn_le⟩,
      hsc_nd, hRi_val, hRi_mod_map⟩
  -- Now prove the full `IsBagLiftStep`
  refine ⟨hTasks_nd, hTasks_val, hSc.ctxV_sub, hSc.ctxV_len, hSc.ctxE_sub, hSc.ctxE_len,
    hSc.ctxJ_sub, hSc.ctxJ_len, ?_⟩
  -- Compositional gluing!
  intro subV subE vChild eChild jChild hSub hDisj hBS_ch
  dsimp only
  let CG := rocBagConcreteGlue hG V subV subE hSub hDisj
  have hWJ_CG : W_J.IsValid CG.J (V.S.map V.B.idxOf) req.row := hWJ
  have hX_eq : (V.S.map V.B.idxOf).map (fun v => V.B.getD v 0) = V.S := by
    apply List.ext_getElem (by simp)
    intro k hk _
    have hk' : k < V.S.length := by simpa using hk
    simp only [List.getElem_map]
    exact getD_idxOf_of_mem (V.hS_sub _ (List.getElem_mem hk'))
  have htask_of_used : ∀ i : Fin V.chSeps.length, i.1 ∈ usedList →
      ∃ req_i, (i.1, req_i) ∈ out.childTasks := fun i hi => by
    rw [← hTasks_fst, List.mem_map] at hi
    obtain ⟨⟨j, req_i⟩, hmem, rfl⟩ := hi
    exact ⟨req_i, hmem⟩
  let usedFin : Finset (Fin V.chSeps.length) := Finset.univ.filter fun i => i.1 ∈ usedList
  -- Single-level bundle for each used child `i`
  have hBundle_ex : ∀ i : Fin V.chSeps.length, i.1 ∈ usedList →
      Nonempty (RocBagChildBundle hG V subV subE hSub hDisj vChild eChild jChild
        req numBr numJn W_J gBrOf trFn jnFn out.childTasks i) := fun i hi => by
    obtain ⟨req_i, hmem⟩ := htask_of_used i hi
    obtain ⟨hT⟩ := hTasks_spec _ hmem
    have hsc_mem : V.chSeps.getD i.1 [] ∈ V.chSeps := by
      rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2
    have hsc_nd : (V.chSeps.getD i.1 []).Nodup := (V.hchSeps _ hsc_mem).1
    have hBS := hBS_ch _ hmem hsc_nd
    obtain ⟨hRi, vSet_i, eSet_i, jEdge_i, W_i, hWi_val, hbr_img, htr_img, hjn_img,
      hv_sub, he_spec, hj_spec, hvP1, hvP2, heP1, heP2, hjP1, hjP2⟩ :=
      exists_child_witness_of_branchSpanning hG V subV subE hSub hDisj i hBS
    exact ⟨⟨req_i, hmem, hT, hRi, vSet_i, eSet_i, jEdge_i, W_i,
      hWi_val, hbr_img, htr_img, hjn_img, hv_sub, he_spec, hj_spec,
      hvP1, hvP2, heP1, heP2, hjP1, hjP2⟩⟩
  let Bnd (i : Fin V.chSeps.length) (hi : i.1 ∈ usedList) :
      RocBagChildBundle hG V subV subE hSub hDisj vChild eChild jChild
        req numBr numJn W_J gBrOf trFn jnFn out.childTasks i :=
    Classical.choice (hBundle_ex i hi)
  -- Define `parts`, `partBranch`, `padPorts`, `R_i`, `W_i` across ALL `i : Fin V.chSeps.length`
  let parts : Fin V.chSeps.length → List (List ℕ) := fun i =>
    if hi : i.1 ∈ usedList then
      partsOfPartOf (V.chGraphs.getD i.1 ⟨0, []⟩).n (Bnd i hi).hT.numParts (Bnd i hi).hT.partOf
    else trivParts CG req.row W_J i
  let partBranch : Fin V.chSeps.length → List ℕ := fun i =>
    if hi : i.1 ∈ usedList then (Bnd i hi).hT.partBranch
    else trivPartBranch CG req.row W_J i
  let padPorts : Fin V.chSeps.length → List ℕ := fun i =>
    if hi : i.1 ∈ usedList then (Bnd i hi).hT.padPorts
    else trivPadPorts CG req.row W_J i
  let R_i : Fin V.chSeps.length → ConcreteRow := fun i =>
    if hi : i.1 ∈ usedList then (Bnd i hi).req_i.row
    else trivLocalRow CG req.row W_J i
  let W_i : Fin V.chSeps.length → RowWitness := fun i =>
    if hi : i.1 ∈ usedList then (Bnd i hi).W_i
    else trivLocalWitness CG req.row W_J i
  have hunused_CG : ∀ i : Fin V.chSeps.length, i.1 ∉ usedList →
      (∀ w, (CG.ports i).length ≤ w → w < (CG.repPiece i).n →
        ∀ u < req.row.graph.n, CG.repEmb i w ∉ (W_J.branches.getD u []).toFinset) ∧
      (∀ u < req.row.graph.n, ∀ eid ∈ W_J.branchTrees.getD u [], CG.eSup eid ≠ i.1 + 1) ∧
      (∀ e : Fin req.row.graph.m, CG.eSup (W_J.joinEdges.getD e.1 0) ≠ i.1 + 1) := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hSc.unused_ok i hi
    refine ⟨fun w hge hw u hu => h1 w (by simpa [CG, rocBagConcreteGlue] using hge) hw u hu, h2, h3⟩
  have hL_all : ∀ i : Fin V.chSeps.length,
      CG.IsLocalPieceRow (V.S.map V.B.idxOf) req.row W_J i (parts i) (partBranch i) (padPorts i) (R_i i) := by
    intro i
    by_cases hi : i.1 ∈ usedList
    · simp only [parts, partBranch, padPorts, R_i, hi, ↓reduceDIte]
      exact rocBag_childTask_isLocalPieceRow hG V subV subE hSub hDisj hR hWJ hSc (Bnd i hi).hT
    · simp only [parts, partBranch, padPorts, R_i, hi, ↓reduceDIte]
      exact triv_isLocalPieceRow CG hWJ_CG (hunused_CG i hi)
  have hWi_all : ∀ i : Fin V.chSeps.length,
      (W_i i).IsValid (CG.origPiece i) (List.range (CG.ports i).length) (R_i i) := by
    intro i
    by_cases hi : i.1 ∈ usedList
    · simp only [W_i, R_i, hi, ↓reduceDIte]; exact (Bnd i hi).hWi_val
    · simp only [W_i, R_i, hi, ↓reduceDIte]; exact triv_witness_isValid CG i
  -- Apply `CG.gluedBranch_properties` and `gluedBranch_eq_used_only`!
  have hGlued := CG.gluedBranch_properties hS_ren_lt (by simpa using hR) hWJ_CG hL_all hWi_all
  have hUsedOnly : ∀ u < req.row.graph.n,
      CG.gluedBranchVerts W_J parts partBranch W_i u =
        (((W_J.branches.getD u []).filter fun v => v < V.B.length).map fun v => V.B.getD v 0).toFinset ∪
        usedFin.biUnion (fun i =>
          ((Finset.range (parts i).length).filter fun idx => (partBranch i).getD idx 0 = u).biUnion fun idx =>
            ((W_i i).branches.getD idx []).toFinset.image (CG.origVert i)) ∧
      CG.gluedBranchEdges W_J parts partBranch W_i u =
        (((W_J.branchTrees.getD u []).filter fun eid => CG.eSup eid == 0).map CG.eOrigId).toFinset ∪
        usedFin.biUnion (fun i =>
          ((Finset.range (parts i).length).filter fun idx => (partBranch i).getD idx 0 = u).biUnion fun idx =>
            ((W_i i).branchTrees.getD idx []).toFinset.image (CG.origEdge i)) := by
    intro u hu
    refine gluedBranch_eq_used_only CG hWJ_CG usedFin
      (fun i hi => hunused_CG i (fun hm => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)))
      parts partBranch W_i
      (fun i hi => by
        have hni : i.1 ∉ usedList := fun hm => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        simp only [parts, hni, ↓reduceDIte])
      (fun i hi => by
        have hni : i.1 ∉ usedList := fun hm => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        simp only [partBranch, hni, ↓reduceDIte])
      (fun i hi => by
        have hni : i.1 ∉ usedList := fun hm => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        simp only [W_i, hni, ↓reduceDIte]) hu
  -- Define `(vSet, eSet)` and helper `hvSet_sub`
  let vSet : Fin req.row.graph.n → Finset ℕ := fun x =>
    CG.gluedBranchVerts W_J parts partBranch W_i x.1
  let eSet : Fin req.row.graph.n → Finset ℕ := fun x =>
    (((W_J.branchTrees.getD x.1 []).filter fun eid => eid < V.ownedE.length).map fun eid => V.ownedE.getD eid 0).toFinset ∪
    usedFin.biUnion fun i =>
      if hi : i.1 ∈ usedList then
        ((Finset.range (Bnd i hi).hT.numParts).filter fun idx => (Bnd i hi).hT.partBranch.getD idx 0 = x.1).biUnion fun idx =>
          if hidx : idx < (Bnd i hi).req_i.row.graph.n then (Bnd i hi).eSet ⟨idx, hidx⟩ else ∅
      else ∅
  have hvSet_sub : ∀ (i : Fin V.chSeps.length) (hi : i.1 ∈ usedList) (idx : ℕ) (hidx : idx < (Bnd i hi).hT.numParts),
      (Bnd i hi).vSet ⟨idx, by have := (Bnd i hi).hT.hEx.row_n; wr_omega⟩ ⊆
        vSet ⟨(Bnd i hi).hT.partBranch.getD idx 0, (Bnd i hi).hT.hEx.partBranch_lt idx hidx⟩ := by
    intro i hi idx hidx v hv
    rw [← (Bnd i hi).hbr_img ⟨idx, by have := (Bnd i hi).hT.hEx.row_n; wr_omega⟩] at hv
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by simp only [parts, hi, ↓reduceDIte, partsOfPartOf, List.length_map, List.length_range]; exact hidx),
         by simp only [partBranch, hi, ↓reduceDIte]⟩,
        by simpa only [W_i, hi, ↓reduceDIte] using hv⟩⟩)
  -- For each parent edge `e : Fin req.row.graph.m`, choose `jEdge e`
  have hjEdge_ex : ∀ e : Fin req.row.graph.m,
      ∃ eid : ℕ, eid ∈ V.ownedE.toFinset ∪ (Finset.range V.chSeps.length).biUnion subE ∧ eid < G.m ∧
        (∃ a ∈ vSet ⟨(req.row.graph.edge e).1, (hR.1.1 _ (List.getElem_mem e.2)).1⟩,
         ∃ b ∈ vSet ⟨(req.row.graph.edge e).2, (hR.1.1 _ (List.getElem_mem e.2)).2⟩,
           Joins (G.edges.getD eid (0, 0)) a b) ∧
        (req.jnIds.getD e.1 numJn < numJn →
          (req.jnIds.getD e.1 numJn, eid) ∈ out.ctxJ ++ out.childTasks.flatMap fun p => jChild p.1) := by
    intro e
    wr_set eidJ := W_J.joinEdges.getD e.1 0
    have heidJ_lt : eidJ < V.J.m := (hWJ.2.2.2.2.2 e).1
    by_cases hctx : eidJ < V.ownedE.length
    · refine ⟨V.ownedE.getD eidJ 0, Finset.mem_union_left _ (List.mem_toFinset.mpr
        (by rw [List.getD_eq_getElem _ _ hctx]; exact List.getElem_mem hctx)),
        (V.hOE_lt _ (by rw [List.getD_eq_getElem _ _ hctx]; exact List.getElem_mem hctx)).1, ?_, ?_⟩
      · obtain ⟨_, a, ha, b, hb, hj⟩ := hWJ.2.2.2.2.2 e
        have hc := CG.eSup_ctx eidJ heidJ_lt (rocBagESup_ctx V hctx)
        have hget : V.J.edges.getD eidJ (0, 0) = V.J.edge ⟨eidJ, heidJ_lt⟩ := List.getD_eq_getElem _ _ heidJ_lt
        rw [← hget] at hj
        have ha_lt : a < V.B.length := by
          rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1 ▸ hc.1
          · exact h2 ▸ hc.2.1
        have hb_lt : b < V.B.length := by
          rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ hc.2.1
          · exact h1 ▸ hc.1
        refine ⟨V.B.getD a 0, ?_, V.B.getD b 0, ?_, ?_⟩
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨a, List.mem_filter.mpr ⟨List.mem_toFinset.mp ha, decide_eq_true ha_lt⟩, rfl⟩))
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨b, List.mem_filter.mpr ⟨List.mem_toFinset.mp hb, decide_eq_true hb_lt⟩, rfl⟩))
        · have hj' : Joins (G.edges.getD (V.ownedE.getD eidJ 0) (0, 0))
              (V.B.getD (V.J.edges.getD eidJ (0, 0)).1 0)
              (V.B.getD (V.J.edges.getD eidJ (0, 0)).2 0) := hc.2.2.2
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2] at hj'; exact hj'
          · rw [h1, h2] at hj'; exact hj'.symm
      · intro hjn; exact List.mem_append_left _ (hSc.ctxJ_fwd e hctx hjn)
    · obtain ⟨i0, hi0, h1, h2⟩ := rocBag_exists_edge_interval V (by wr_omega) heidJ_lt
      have hsup : rocBagESup V eidJ = i0 + 1 := (rocBagESup_piece V hi0 h1 h2).1
      wr_set i : Fin V.chSeps.length := ⟨i0, V.hchLen ▸ hi0⟩
      have hi_used : i.1 ∈ usedList := by
        by_contra hni; exact (hSc.unused_ok i hni).2.2 e hsup
      wr_set B := Bnd i hi_used
      wr_set H := V.chGraphs.getD i.1 ⟨0, []⟩
      have he_jn : e.1 ∈ jnFn i.1 := (hSc.jnFn_spec i.1 i.2 e.1).mpr ⟨e.2, hsup⟩
      obtain ⟨hw₁_lt, hw₂_lt, hbr_w1_w2⟩ := rocBag_piece_join_endpoints V hR hWJ hSc i e hsup
      have he1_lt := (hR.1.1 _ (List.getElem_mem e.2)).1
      have he2_lt := (hR.1.1 _ (List.getElem_mem e.2)).2
      have he12_ne := hR.1.2.1 _ (List.getElem_mem e.2)
      wr_set w₁ := rocBagELocU V eidJ
      wr_set w₂ := rocBagELocV V eidJ
      have hbr_get_i : ∀ w < H.n,
          ((List.range H.n).map fun w => gBrOf.getD (rocBagRepEmb V ⟨i.1, B.hT.hi⟩ w) req.row.graph.n).getD w req.row.graph.n =
            gBrOf.getD (rocBagRepEmb V i w) req.row.graph.n := fun w hw => by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hw),
          List.getElem_map, List.getElem_range]
      have hp1_lt : B.hT.partOf.getD w₁ H.n < B.hT.numParts := by
        have hbr1 : ((List.range H.n).map fun w => gBrOf.getD (rocBagRepEmb V ⟨i.1, B.hT.hi⟩ w) req.row.graph.n).getD w₁ req.row.graph.n <
            req.row.graph.n := by
          rw [hbr_get_i w₁ hw₁_lt]
          dsimp only [w₁, eidJ]
          rcases hbr_w1_w2 with ⟨h3, _⟩ | ⟨h3, _⟩
          · rw [h3]; exact he1_lt
          · rw [h3]; exact he2_lt
        exact (B.hT.hEx.partOf_lt_iff w₁ hw₁_lt).1.mpr hbr1
      have hp2_lt : B.hT.partOf.getD w₂ H.n < B.hT.numParts := by
        have hbr2 : ((List.range H.n).map fun w => gBrOf.getD (rocBagRepEmb V ⟨i.1, B.hT.hi⟩ w) req.row.graph.n).getD w₂ req.row.graph.n <
            req.row.graph.n := by
          rw [hbr_get_i w₂ hw₂_lt]
          dsimp only [w₂, eidJ]
          rcases hbr_w1_w2 with ⟨_, h4⟩ | ⟨_, h4⟩
          · rw [h4]; exact he2_lt
          · rw [h4]; exact he1_lt
        exact (B.hT.hEx.partOf_lt_iff w₂ hw₂_lt).1.mpr hbr2
      have hpb1 : B.hT.partBranch.getD (B.hT.partOf.getD w₁ H.n) 0 = gBrOf.getD (rocBagRepEmb V i w₁) req.row.graph.n :=
        (B.hT.hEx.partOf_branch w₁ hw₁_lt hp1_lt).trans (hbr_get_i w₁ hw₁_lt)
      have hpb2 : B.hT.partBranch.getD (B.hT.partOf.getD w₂ H.n) 0 = gBrOf.getD (rocBagRepEmb V i w₂) req.row.graph.n :=
        (B.hT.hEx.partOf_branch w₂ hw₂_lt hp2_lt).trans (hbr_get_i w₂ hw₂_lt)
      have hp12_ne : B.hT.partOf.getD w₁ H.n ≠ B.hT.partOf.getD w₂ H.n := by
        intro hEq
        have h12 := hpb1.symm.trans ((congrArg (fun k => B.hT.partBranch.getD k 0) hEq).trans hpb2)
        dsimp only [w₁, w₂, eidJ] at h12
        rcases hbr_w1_w2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [h3, h4] at h12; exact he12_ne h12
        · rw [h3, h4] at h12; exact he12_ne h12.symm
      have hadj_Ri : B.req_i.row.graph.adj.Adj (B.hT.partOf.getD w₁ H.n) (B.hT.partOf.getD w₂ H.n) :=
        B.hT.hEx.row_edge_complete (w₁, w₂) (List.mem_map.mpr ⟨e.1, he_jn, rfl⟩) hp1_lt hp2_lt hp12_ne
      obtain ⟨_, ei_pair, hei_mem, hei_joins⟩ := hadj_Ri
      obtain ⟨k_i, hk_i, hget_ki⟩ := List.getElem_of_mem hei_mem
      wr_set e_i : Fin B.req_i.row.graph.m := ⟨k_i, hk_i⟩
      obtain ⟨hje_sub, hje_lt, a_i, ha_i, b_i, hb_i, hje_joins⟩ := B.hj_spec e_i
      have hp_e1 : (B.req_i.row.graph.edge e_i).1 < B.hT.numParts := (B.hT.hEx.row_edge_sound _ (List.getElem_mem e_i.2)).1
      have hp_e2 : (B.req_i.row.graph.edge e_i).2 < B.hT.numParts := (B.hT.hEx.row_edge_sound _ (List.getElem_mem e_i.2)).2.1
      have hei_eq : B.req_i.row.graph.edge e_i = ei_pair := hget_ki
      have hpb_ends_e :
          (B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).1 0 = (req.row.graph.edge e).1 ∧
           B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).2 0 = (req.row.graph.edge e).2) ∨
          (B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).1 0 = (req.row.graph.edge e).2 ∧
           B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).2 0 = (req.row.graph.edge e).1) := by
        rw [hei_eq]
        dsimp only [w₁, w₂, eidJ] at hpb1 hpb2 hei_joins
        rcases hei_joins with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rcases hbr_w1_w2 with ⟨hE, hF⟩ | ⟨hE, hF⟩
        · left; rw [hA, hB, hpb1, hpb2, hE, hF]; exact ⟨rfl, rfl⟩
        · right; rw [hA, hB, hpb1, hpb2, hE, hF]; exact ⟨rfl, rfl⟩
        · right; rw [hA, hB, hpb2, hpb1, hE, hF]; exact ⟨rfl, rfl⟩
        · left; rw [hA, hB, hpb2, hpb1, hE, hF]; exact ⟨rfl, rfl⟩
      -- Show `B.req_i.jnIds[e_i] = req.jnIds[e]` (uniqueness of parent join edge between two branches!)
      have hjn_eq : B.req_i.jnIds.getD e_i.1 numJn = req.jnIds.getD e.1 numJn := by
        obtain ⟨e', he'_jn, hmatch', hjn_e'⟩ := B.hT.hjnIds_spec e_i
        obtain ⟨he'_lt, hsup'⟩ := (hSc.jnFn_spec i.1 i.2 e').mp he'_jn
        have he'_eq : e' = e.1 := by
          obtain ⟨hw1'_lt, hw2'_lt, hbr'⟩ := rocBag_piece_join_endpoints V hR hWJ hSc i ⟨e', he'_lt⟩ hsup'
          wr_set eid' := W_J.joinEdges.getD e' 0
          have hq1_lt : B.hT.partOf.getD (rocBagELocU V eid') H.n < B.hT.numParts := by
            dsimp only [H, eid'] at *; rcases hmatch' with ⟨h3, _⟩ | ⟨h3, _⟩ <;> wr_omega
          have hq2_lt : B.hT.partOf.getD (rocBagELocV V eid') H.n < B.hT.numParts := by
            dsimp only [H, eid'] at *; rcases hmatch' with ⟨_, h4⟩ | ⟨_, h4⟩ <;> wr_omega
          have hpb_q1 : B.hT.partBranch.getD (B.hT.partOf.getD (rocBagELocU V eid') H.n) 0 =
              gBrOf.getD (rocBagRepEmb V i (rocBagELocU V eid')) req.row.graph.n :=
            (B.hT.hEx.partOf_branch _ hw1'_lt hq1_lt).trans (hbr_get_i _ hw1'_lt)
          have hpb_q2 : B.hT.partBranch.getD (B.hT.partOf.getD (rocBagELocV V eid') H.n) 0 =
              gBrOf.getD (rocBagRepEmb V i (rocBagELocV V eid')) req.row.graph.n :=
            (B.hT.hEx.partOf_branch _ hw2'_lt hq2_lt).trans (hbr_get_i _ hw2'_lt)
          have hpb_ends_e' :
              (B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).1 0 = (req.row.graph.edge ⟨e', he'_lt⟩).1 ∧
               B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).2 0 = (req.row.graph.edge ⟨e', he'_lt⟩).2) ∨
              (B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).1 0 = (req.row.graph.edge ⟨e', he'_lt⟩).2 ∧
               B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).2 0 = (req.row.graph.edge ⟨e', he'_lt⟩).1) := by
            dsimp only [H, eid'] at hpb_q1 hpb_q2 hmatch'
            rcases hmatch' with ⟨hC, hD⟩ | ⟨hC, hD⟩ <;> rcases hbr' with ⟨hG', hH'⟩ | ⟨hG', hH'⟩
            · left; rw [← hC, ← hD, hpb_q1, hpb_q2, hG', hH']; exact ⟨rfl, rfl⟩
            · right; rw [← hC, ← hD, hpb_q1, hpb_q2, hG', hH']; exact ⟨rfl, rfl⟩
            · right; rw [← hC, ← hD, hpb_q2, hpb_q1, hG', hH']; exact ⟨rfl, rfl⟩
            · left; rw [← hC, ← hD, hpb_q2, hpb_q1, hG', hH']; exact ⟨rfl, rfl⟩
          have hsame_ends :
              ((req.row.graph.edge ⟨e', he'_lt⟩).1 = (req.row.graph.edge e).1 ∧
               (req.row.graph.edge ⟨e', he'_lt⟩).2 = (req.row.graph.edge e).2) ∨
              ((req.row.graph.edge ⟨e', he'_lt⟩).1 = (req.row.graph.edge e).2 ∧
               (req.row.graph.edge ⟨e', he'_lt⟩).2 = (req.row.graph.edge e).1) := by
            rcases hpb_ends_e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpb_ends_e' with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
            · exact Or.inr ⟨h4.symm.trans h2, h3.symm.trans h1⟩
            · exact Or.inr ⟨h3.symm.trans h1, h4.symm.trans h2⟩
            · exact Or.inl ⟨h4.symm.trans h2, h3.symm.trans h1⟩
          have hsym_eq : s((req.row.graph.edges[e']'he'_lt).1, (req.row.graph.edges[e']'he'_lt).2) =
              s((req.row.graph.edges[e.1]'e.2).1, (req.row.graph.edges[e.1]'e.2).2) :=
            Sym2.eq_iff.mpr hsame_ends
          have hget_map : (req.row.graph.edges.map fun p => s(p.1, p.2))[e']'(by rw [List.length_map]; exact he'_lt) =
              (req.row.graph.edges.map fun p => s(p.1, p.2))[e.1]'(by rw [List.length_map]; exact e.2) := by
            simp only [List.getElem_map]; exact hsym_eq
          exact (List.Nodup.getElem_inj_iff hR.1.2.2).mp hget_map
        rw [hjn_e', he'_eq]
      have ha_v := hvSet_sub i hi_used _ hp_e1 ha_i
      have hb_v := hvSet_sub i hi_used _ hp_e2 hb_i
      refine ⟨B.jEdge e_i, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr i.2, hje_sub⟩),
        hje_lt, ?_, ?_⟩
      · rcases hpb_ends_e with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact ⟨a_i, by convert ha_v using 2; exact Fin.ext hA.symm,
            b_i, by convert hb_v using 2; exact Fin.ext hB.symm, hje_joins⟩
        · exact ⟨b_i, by convert hb_v using 2; exact Fin.ext hB.symm,
            a_i, by convert ha_v using 2; exact Fin.ext hA.symm, hje_joins.symm⟩
      · intro hjn
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i.1, B.req_i), B.hmem, ?_⟩)
        rw [← hjn_eq] at hjn ⊢
        exact B.hjP1 e_i hjn
  let jEdge : Fin req.row.graph.m → ℕ := fun e => (hjEdge_ex e).choose
  -- Assemble all 12 conjuncts of `IsBranchSpanning`!
  refine ⟨hR, vSet, eSet, jEdge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `vSet x ⊆ allV`
    intro x v hv
    dsimp only [vSet] at hv
    rw [(hUsedOnly x.1 x.2).1] at hv
    rcases Finset.mem_union.mp hv with hctx | hch
    · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hctx
      obtain ⟨k, ⟨_, hk_lt⟩, rfl⟩ := hctx
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem hk_lt))
    · obtain ⟨i, hi_u, h1⟩ := Finset.mem_biUnion.mp hch
      obtain ⟨idx, hidx_f, h2⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
      have hi_mem : i.1 ∈ usedList := (Finset.mem_filter.mp hi_u).2
      have hidx_lt : idx < (Bnd i hi_mem).req_i.row.graph.n := by
        have h1' := (Finset.mem_filter.mp hidx_f).1
        simp only [parts, hi_mem, ↓reduceDIte, partsOfPartOf, List.length_map, List.length_range, Finset.mem_range] at h1'
        have h2' := (Bnd i hi_mem).hT.hEx.row_n; wr_omega
      have hv_in : CG.origVert i w ∈ (Bnd i hi_mem).vSet ⟨idx, hidx_lt⟩ := by
        rw [← (Bnd i hi_mem).hbr_img ⟨idx, hidx_lt⟩]
        exact Finset.mem_image.mpr ⟨w, by simpa only [W_i, hi_mem, ↓reduceDIte] using hw, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr i.2, (Bnd i hi_mem).hv_sub _ hv_in⟩)
  · -- 2. `vSet x ∩ V.S = labels`
    intro x
    have h := (hGlued.1 x.1 x.2).2.1
    simpa only [hX_eq] using h
  · -- 3. pairwise disjointness of `vSet`
    intro x y hxy
    exact hGlued.2.1 x.1 x.2 y.1 y.2 (Fin.val_ne_of_ne hxy)
  · -- 4. `eSet x` validity
    intro x eid heid
    rcases Finset.mem_union.mp heid with hctx | hch
    · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hctx
      obtain ⟨eidJ, ⟨heidJ_bt, heidJ_lt⟩, rfl⟩ := hctx
      have htree := (hWJ.2.2.2.1 x.1 x.2).2.2.2.2.1 eidJ heidJ_bt
      have hc := CG.eSup_ctx eidJ htree.1 (rocBagESup_ctx V heidJ_lt)
      have hmem_oe : V.ownedE.getD eidJ 0 ∈ V.ownedE := by
        rw [List.getD_eq_getElem _ _ heidJ_lt]; exact List.getElem_mem heidJ_lt
      have h1 : V.B.getD (V.J.edges.getD eidJ (0, 0)).1 0 ∈ vSet x :=
        Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨_, List.mem_filter.mpr ⟨List.mem_toFinset.mp htree.2.1, decide_eq_true hc.1⟩, rfl⟩))
      have h2 : V.B.getD (V.J.edges.getD eidJ (0, 0)).2 0 ∈ vSet x :=
        Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨_, List.mem_filter.mpr ⟨List.mem_toFinset.mp htree.2.2, decide_eq_true hc.2.1⟩, rfl⟩))
      refine ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr hmem_oe), hc.2.2.1, ?_⟩
      rcases hc.2.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨ha.symm ▸ h1, hb.symm ▸ h2⟩
      · exact ⟨ha.symm ▸ h2, hb.symm ▸ h1⟩
    · obtain ⟨i, hi_u, he_i⟩ := Finset.mem_biUnion.mp hch
      have hi_mem : i.1 ∈ usedList := (Finset.mem_filter.mp hi_u).2
      simp only [hi_mem, ↓reduceDIte] at he_i
      obtain ⟨idx, hidx_f, he_idx⟩ := Finset.mem_biUnion.mp he_i
      obtain ⟨hidx_lt_p, hpb_eq⟩ := Finset.mem_filter.mp hidx_f
      have hidx_lt_p' : idx < (Bnd i hi_mem).hT.numParts := Finset.mem_range.mp hidx_lt_p
      have hidx_lt : idx < (Bnd i hi_mem).req_i.row.graph.n := by have := (Bnd i hi_mem).hT.hEx.row_n; wr_omega
      simp only [hidx_lt, ↓reduceDIte] at he_idx
      have hsp := (Bnd i hi_mem).he_spec ⟨idx, hidx_lt⟩ eid he_idx
      have hv_in : ∀ v ∈ (Bnd i hi_mem).vSet ⟨idx, hidx_lt⟩, v ∈ vSet x := fun v hv => by
        have hsub := hvSet_sub i hi_mem idx hidx_lt_p' hv
        convert hsub using 2; exact Fin.ext hpb_eq.symm
      exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr i.2, hsp.1⟩),
        hsp.2.1, hv_in _ hsp.2.2.1, hv_in _ hsp.2.2.2⟩
  · -- 5. connectivity of `(vSet x, eSet x)` via monotonicity from `CG.gluedBranchEdges ⊆ eSet x`!
    intro x
    have hsub_e : CG.gluedBranchEdges W_J parts partBranch W_i x.1 ⊆ eSet x := by
      intro eid heid
      rw [(hUsedOnly x.1 x.2).2] at heid
      rcases Finset.mem_union.mp heid with hctx | hch
      · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hctx
        obtain ⟨eidJ, ⟨heidJ_bt, h0⟩, rfl⟩ := hctx
        have hlt_J := (hWJ.2.2.2.1 x.1 x.2).2.2.2.2.1 eidJ heidJ_bt |>.1
        have hlt_oe := (rocBagESup_eq_zero_iff V hlt_J).mp h0
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨eidJ, List.mem_filter.mpr ⟨heidJ_bt, decide_eq_true hlt_oe⟩, rfl⟩))
      · obtain ⟨i, hi_u, h1⟩ := Finset.mem_biUnion.mp hch
        obtain ⟨idx, hidx_f, h2⟩ := Finset.mem_biUnion.mp h1
        have hi_mem : i.1 ∈ usedList := (Finset.mem_filter.mp hi_u).2
        obtain ⟨hidx_r, hpb_eq⟩ := Finset.mem_filter.mp hidx_f
        have hidx_p : idx < (Bnd i hi_mem).hT.numParts := by
          simpa only [parts, hi_mem, ↓reduceDIte, partsOfPartOf, List.length_map, List.length_range] using Finset.mem_range.mp hidx_r
        have hidx_n : idx < (Bnd i hi_mem).req_i.row.graph.n := by have := (Bnd i hi_mem).hT.hEx.row_n; wr_omega
        have hpb_eq' : (Bnd i hi_mem).hT.partBranch.getD idx 0 = x.1 := by
          simpa only [partBranch, hi_mem, ↓reduceDIte] using hpb_eq
        have hmem_ch : eid ∈ (Bnd i hi_mem).eSet ⟨idx, hidx_n⟩ :=
          (Bnd i hi_mem).htr_img ⟨idx, hidx_n⟩ (by simpa only [W_i, hi_mem, ↓reduceDIte] using h2)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_u, ?_⟩)
        simp only [hi_mem, ↓reduceDIte]
        refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_p, hpb_eq'⟩, ?_⟩
        simp only [hidx_n, ↓reduceDIte]; exact hmem_ch
    have hconn0 := (hGlued.1 x.1 x.2).2.2.2
    have hle : (branchTreeGraph G (CG.gluedBranchEdges W_J parts partBranch W_i x.1).toList).induce (vSet x : Set ℕ) ≤
        (branchTreeGraph G (eSet x).toList).induce (vSet x : Set ℕ) := by
      intro a b ⟨hne, eid, hm, hlt, hj⟩
      exact ⟨hne, eid, Finset.mem_toList.mpr (hsub_e (Finset.mem_toList.mp hm)), hlt, hj⟩
    exact { nonempty := hconn0.nonempty, preconnected := fun a b => SimpleGraph.Reachable.mono hle (hconn0.preconnected a b) }
  · -- 6. `jEdge` validity
    intro e
    have h := (hjEdge_ex e).choose_spec
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · -- 7. `vPairs` active `< numBr`
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact (hSc.ctxV_sub p h1).1
    · obtain ⟨t, ht, hp'⟩ := List.mem_flatMap.mp h2
      obtain ⟨hT0⟩ := hTasks_spec t ht
      have hi_u : t.1 ∈ usedList := by rw [← hTasks_fst]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
      exact (Bnd ⟨t.1, hT0.hi⟩ hi_u).hvP1 p hp'
  · -- 8. `vPairs` iff
    intro g hg v
    simp only [List.mem_append, List.mem_flatMap]
    constructor
    · rintro (hctx | ⟨t, ht, hch⟩)
      · obtain ⟨x, hgx, k, hk_lt, hk_br, rfl⟩ := (hSc.ctxV_iff g hg v).mp hctx
        exact ⟨x, hgx, Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨k, List.mem_filter.mpr ⟨hk_br, decide_eq_true hk_lt⟩, rfl⟩))⟩
      · obtain ⟨hT0⟩ := hTasks_spec t ht
        wr_set i : Fin V.chSeps.length := ⟨t.1, hT0.hi⟩
        have hi_u : i.1 ∈ usedList := by rw [← hTasks_fst]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
        wr_set B := Bnd i hi_u
        obtain ⟨x_i, hgx_i, hv_xi⟩ := (B.hvP2 g hg v).mp hch
        have hx_part : x_i.1 < B.hT.numParts := by
          by_contra hge
          have hRn := B.hT.hEx.row_n
          have hpad_idx : x_i.1 - B.hT.numParts < B.hT.padPorts.length := by have := x_i.2; wr_omega
          have hEq : x_i.1 = B.hT.numParts + (x_i.1 - B.hT.numParts) := by wr_omega
          rw [hEq, B.hT.hbrIds_pad _ hpad_idx] at hgx_i; wr_omega
        exact ⟨⟨B.hT.partBranch.getD x_i.1 0, B.hT.hEx.partBranch_lt x_i.1 hx_part⟩,
          (B.hT.hbrIds_part x_i.1 hx_part).symm.trans hgx_i, hvSet_sub i hi_u x_i.1 hx_part hv_xi⟩
    · rintro ⟨x, hgx, hv⟩
      dsimp only [vSet] at hv
      rw [(hUsedOnly x.1 x.2).1] at hv
      rcases Finset.mem_union.mp hv with hctx | hch
      · left
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hctx
        obtain ⟨k, ⟨hk_br, hk_lt⟩, rfl⟩ := hctx
        exact (hSc.ctxV_iff g hg _).mpr ⟨x, hgx, k, hk_lt, hk_br, rfl⟩
      · right
        obtain ⟨i, hi_f, h1⟩ := Finset.mem_biUnion.mp hch
        obtain ⟨idx, hidx_f, hv_img⟩ := Finset.mem_biUnion.mp h1
        have hi_u : i.1 ∈ usedList := (Finset.mem_filter.mp hi_f).2
        wr_set B := Bnd i hi_u
        obtain ⟨hidx_r, hpb_eq⟩ := Finset.mem_filter.mp hidx_f
        have hidx_p : idx < B.hT.numParts := by
          simpa only [parts, hi_u, ↓reduceDIte, partsOfPartOf, List.length_map, List.length_range] using Finset.mem_range.mp hidx_r
        have hidx_n : idx < B.req_i.row.graph.n := by have := B.hT.hEx.row_n; wr_omega
        have hpb_eq' : B.hT.partBranch.getD idx 0 = x.1 := by simpa only [partBranch, hi_u, ↓reduceDIte] using hpb_eq
        have hv_in : v ∈ B.vSet ⟨idx, hidx_n⟩ := by
          rw [← B.hbr_img ⟨idx, hidx_n⟩]; simpa only [W_i, hi_u, ↓reduceDIte] using hv_img
        refine ⟨(i.1, B.req_i), B.hmem, (B.hvP2 g hg v).mpr ⟨⟨idx, hidx_n⟩, ?_, hv_in⟩⟩
        rw [B.hT.hbrIds_part idx hidx_p, hpb_eq']; exact hgx
  · -- 9. `ePairs` active `< numBr`
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact (hSc.ctxE_sub p h1).1
    · obtain ⟨t, ht, hp'⟩ := List.mem_flatMap.mp h2
      obtain ⟨hT0⟩ := hTasks_spec t ht
      have hi_u : t.1 ∈ usedList := by rw [← hTasks_fst]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
      exact (Bnd ⟨t.1, hT0.hi⟩ hi_u).heP1 p hp'
  · -- 10. `ePairs` iff
    intro g hg eid
    simp only [List.mem_append, List.mem_flatMap]
    constructor
    · rintro (hctx | ⟨t, ht, hch⟩)
      · obtain ⟨x, hgx, eidJ, heidJ_bt, heidJ_lt, rfl⟩ := (hSc.ctxE_iff g hg eid).mp hctx
        exact ⟨x, hgx, Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨eidJ, List.mem_filter.mpr ⟨heidJ_bt, decide_eq_true heidJ_lt⟩, rfl⟩))⟩
      · obtain ⟨hT0⟩ := hTasks_spec t ht
        wr_set i : Fin V.chSeps.length := ⟨t.1, hT0.hi⟩
        have hi_u : i.1 ∈ usedList := by rw [← hTasks_fst]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
        wr_set B := Bnd i hi_u
        obtain ⟨x_i, hgx_i, he_xi⟩ := (B.heP2 g hg eid).mp hch
        have hx_part : x_i.1 < B.hT.numParts := by
          by_contra hge
          have hRn := B.hT.hEx.row_n
          have hpad_idx : x_i.1 - B.hT.numParts < B.hT.padPorts.length := by have := x_i.2; wr_omega
          have hEq : x_i.1 = B.hT.numParts + (x_i.1 - B.hT.numParts) := by wr_omega
          rw [hEq, B.hT.hbrIds_pad _ hpad_idx] at hgx_i; wr_omega
        refine ⟨⟨B.hT.partBranch.getD x_i.1 0, B.hT.hEx.partBranch_lt x_i.1 hx_part⟩,
          (B.hT.hbrIds_part x_i.1 hx_part).symm.trans hgx_i, ?_⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_u⟩, ?_⟩)
        simp only [hi_u, ↓reduceDIte]
        refine Finset.mem_biUnion.mpr ⟨x_i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_part, rfl⟩, ?_⟩
        have hx_lt : x_i.1 < (Bnd i hi_u).req_i.row.graph.n := x_i.2
        simp only [hx_lt, ↓reduceDIte]; exact he_xi
    · rintro ⟨x, hgx, heid⟩
      rcases Finset.mem_union.mp heid with hctx | hch
      · left
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hctx
        obtain ⟨eidJ, ⟨heidJ_bt, heidJ_lt⟩, rfl⟩ := hctx
        exact (hSc.ctxE_iff g hg _).mpr ⟨x, hgx, eidJ, heidJ_bt, heidJ_lt, rfl⟩
      · right
        obtain ⟨i, hi_f, he_i⟩ := Finset.mem_biUnion.mp hch
        have hi_u : i.1 ∈ usedList := (Finset.mem_filter.mp hi_f).2
        simp only [hi_u, ↓reduceDIte] at he_i
        obtain ⟨idx, hidx_f, he_idx⟩ := Finset.mem_biUnion.mp he_i
        obtain ⟨hidx_r, hpb_eq⟩ := Finset.mem_filter.mp hidx_f
        wr_set B := Bnd i hi_u
        have hidx_p : idx < B.hT.numParts := Finset.mem_range.mp hidx_r
        have hidx_n : idx < B.req_i.row.graph.n := by have := B.hT.hEx.row_n; wr_omega
        simp only [hidx_n, ↓reduceDIte] at he_idx
        refine ⟨(i.1, B.req_i), B.hmem, (B.heP2 g hg eid).mpr ⟨⟨idx, hidx_n⟩, ?_, he_idx⟩⟩
        rw [B.hT.hbrIds_part idx hidx_p, hpb_eq]; exact hgx
  · -- 11. `jPairs` forward
    intro e hlt
    exact (hjEdge_ex e).choose_spec.2.2.2 hlt
  · -- 12. `jPairs` backward
    intro p hp
    rcases List.mem_append.mp hp with hctx | hch
    · obtain ⟨hp1, e, he_jn, heidJ_lt, hp2⟩ := hSc.ctxJ_bwd p hctx
      wr_set eidJ := W_J.joinEdges.getD e.1 0
      obtain ⟨heidJ_m, a, ha, b, hb, hj⟩ := hWJ.2.2.2.2.2 e
      have hc := CG.eSup_ctx eidJ heidJ_m (rocBagESup_ctx V heidJ_lt)
      have hget : V.J.edges.getD eidJ (0, 0) = V.J.edge ⟨eidJ, heidJ_m⟩ := List.getD_eq_getElem _ _ heidJ_m
      rw [← hget] at hj
      have ha_lt : a < V.B.length := by
        rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ hc.1
        · exact h2 ▸ hc.2.1
      have hb_lt : b < V.B.length := by
        rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ hc.2.1
        · exact h1 ▸ hc.1
      have hmem_oe : V.ownedE.getD eidJ 0 ∈ V.ownedE := by
        rw [List.getD_eq_getElem _ _ heidJ_lt]; exact List.getElem_mem heidJ_lt
      rw [← hp2]
      refine ⟨hp1, e, he_jn, Finset.mem_union_left _ (List.mem_toFinset.mpr hmem_oe), hc.2.2.1,
        V.B.getD a 0, Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨a, List.mem_filter.mpr ⟨List.mem_toFinset.mp ha, decide_eq_true ha_lt⟩, rfl⟩)),
        V.B.getD b 0, Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨b, List.mem_filter.mpr ⟨List.mem_toFinset.mp hb, decide_eq_true hb_lt⟩, rfl⟩)), ?_⟩
      have hj' : Joins (G.edges.getD (V.ownedE.getD eidJ 0) (0, 0))
          (V.B.getD (V.J.edges.getD eidJ (0, 0)).1 0)
          (V.B.getD (V.J.edges.getD eidJ (0, 0)).2 0) := hc.2.2.2
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hj'; exact hj'
      · rw [h1, h2] at hj'; exact hj'.symm
    · obtain ⟨t, ht, hp_ch⟩ := List.mem_flatMap.mp hch
      obtain ⟨hT0⟩ := hTasks_spec t ht
      wr_set i : Fin V.chSeps.length := ⟨t.1, hT0.hi⟩
      have hi_u : i.1 ∈ usedList := by rw [← hTasks_fst]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
      wr_set B := Bnd i hi_u
      wr_set H := V.chGraphs.getD i.1 ⟨0, []⟩
      obtain ⟨hp1, e_i, hjn_ei, hp2_sub, hp2_lt, a_i, ha_i, b_i, hb_i, hje_joins⟩ := B.hjP2 p hp_ch
      obtain ⟨e, he_jn, hmatch, hjn_eq⟩ := B.hT.hjnIds_spec e_i
      obtain ⟨he_lt, hsup⟩ := (hSc.jnFn_spec i.1 i.2 e).mp he_jn
      obtain ⟨hw1_lt, hw2_lt, hbr_e⟩ := rocBag_piece_join_endpoints V hR hWJ hSc i ⟨e, he_lt⟩ hsup
      wr_set eidJ := W_J.joinEdges.getD e 0
      have hp_e1 : (B.req_i.row.graph.edge e_i).1 < B.hT.numParts := (B.hT.hEx.row_edge_sound _ (List.getElem_mem e_i.2)).1
      have hp_e2 : (B.req_i.row.graph.edge e_i).2 < B.hT.numParts := (B.hT.hEx.row_edge_sound _ (List.getElem_mem e_i.2)).2.1
      have hq1_lt : B.hT.partOf.getD (rocBagELocU V eidJ) H.n < B.hT.numParts := by
        dsimp only [H, eidJ] at *; rcases hmatch with ⟨h3, _⟩ | ⟨h3, _⟩ <;> wr_omega
      have hq2_lt : B.hT.partOf.getD (rocBagELocV V eidJ) H.n < B.hT.numParts := by
        dsimp only [H, eidJ] at *; rcases hmatch with ⟨_, h4⟩ | ⟨_, h4⟩ <;> wr_omega
      have hbr_get_i : ∀ w < H.n,
          ((List.range H.n).map fun w => gBrOf.getD (rocBagRepEmb V ⟨i.1, B.hT.hi⟩ w) req.row.graph.n).getD w req.row.graph.n =
            gBrOf.getD (rocBagRepEmb V i w) req.row.graph.n := fun w hw => by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hw),
          List.getElem_map, List.getElem_range]
      have hpb_q1 : B.hT.partBranch.getD (B.hT.partOf.getD (rocBagELocU V eidJ) H.n) 0 =
          gBrOf.getD (rocBagRepEmb V i (rocBagELocU V eidJ)) req.row.graph.n :=
        (B.hT.hEx.partOf_branch _ hw1_lt hq1_lt).trans (hbr_get_i _ hw1_lt)
      have hpb_q2 : B.hT.partBranch.getD (B.hT.partOf.getD (rocBagELocV V eidJ) H.n) 0 =
          gBrOf.getD (rocBagRepEmb V i (rocBagELocV V eidJ)) req.row.graph.n :=
        (B.hT.hEx.partOf_branch _ hw2_lt hq2_lt).trans (hbr_get_i _ hw2_lt)
      have ha_v := hvSet_sub i hi_u _ hp_e1 ha_i
      have hb_v := hvSet_sub i hi_u _ hp_e2 hb_i
      refine ⟨hp1, ⟨e, he_lt⟩, hjn_eq.symm.trans hjn_ei,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr i.2, hp2_sub⟩),
        hp2_lt, ?_⟩
      have hpb_ends :
          (B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).1 0 = (req.row.graph.edge ⟨e, he_lt⟩).1 ∧
           B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).2 0 = (req.row.graph.edge ⟨e, he_lt⟩).2) ∨
          (B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).1 0 = (req.row.graph.edge ⟨e, he_lt⟩).2 ∧
           B.hT.partBranch.getD (B.req_i.row.graph.edge e_i).2 0 = (req.row.graph.edge ⟨e, he_lt⟩).1) := by
        rcases hmatch with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rcases hbr_e with ⟨hE, hF⟩ | ⟨hE, hF⟩
        · left; rw [← hA, ← hB, hpb_q1, hpb_q2, hE, hF]; exact ⟨rfl, rfl⟩
        · right; rw [← hA, ← hB, hpb_q1, hpb_q2, hE, hF]; exact ⟨rfl, rfl⟩
        · right; rw [← hA, ← hB, hpb_q2, hpb_q1, hE, hF]; exact ⟨rfl, rfl⟩
        · left; rw [← hA, ← hB, hpb_q2, hpb_q1, hE, hF]; exact ⟨rfl, rfl⟩
      rcases hpb_ends with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact ⟨a_i, by convert ha_v using 2; exact Fin.ext hA.symm,
          b_i, by convert hb_v using 2; exact Fin.ext hB.symm, hje_joins⟩
      · exact ⟨b_i, by convert hb_v using 2; exact Fin.ext hB.symm,
          a_i, by convert ha_v using 2; exact Fin.ext hA.symm, hje_joins.symm⟩

/-- `W_J.joinEdges` is injective on `Fin R.graph.m` whenever `R.IsValid` and `W_J.IsValid`
(because `R.graph` is simple and the branch sets `W_J.branches` are pairwise disjoint).
This directly bounds `ctxJ.length ≤ V.ownedE.length` without runtime deduplication! -/
theorem rocBag_joinEdges_injective {J : Graph} {X : List ℕ} {R : ConcreteRow} {W : RowWitness}
    (hR : R.IsValid X.length) (hW : W.IsValid J X R) :
    ∀ e₁ e₂ : Fin R.graph.m, W.joinEdges.getD e₁.1 0 = W.joinEdges.getD e₂.1 0 → e₁ = e₂ := by
  intro e₁ e₂ hEq
  obtain ⟨h1_m, a₁, ha₁, b₁, hb₁, hj₁⟩ := hW.2.2.2.2.2 e₁
  obtain ⟨h2_m, a₂, ha₂, b₂, hb₂, hj₂⟩ := hW.2.2.2.2.2 e₂
  have hget1 : J.edges.getD (W.joinEdges.getD e₁.1 0) (0, 0) = J.edge ⟨W.joinEdges.getD e₁.1 0, h1_m⟩ :=
    List.getD_eq_getElem _ _ h1_m
  have hget2 : J.edges.getD (W.joinEdges.getD e₂.1 0) (0, 0) = J.edge ⟨W.joinEdges.getD e₂.1 0, h2_m⟩ :=
    List.getD_eq_getElem _ _ h2_m
  rw [← hget1] at hj₁; rw [← hget2, ← hEq] at hj₂
  have hu1 := (hR.1.1 _ (List.getElem_mem e₁.2)).1
  have hv1 := (hR.1.1 _ (List.getElem_mem e₁.2)).2
  have hu2 := (hR.1.1 _ (List.getElem_mem e₂.2)).1
  have hv2 := (hR.1.1 _ (List.getElem_mem e₂.2)).2
  have hbr_eq : ∀ {x y : ℕ}, x < R.graph.n → y < R.graph.n →
      ∀ v, v ∈ (W.branches.getD x []).toFinset → v ∈ (W.branches.getD y []).toFinset → x = y := by
    intro x y hx hy v hvx hvy
    by_contra hne
    exact Finset.disjoint_left.mp (hW.2.2.2.2.1 x hx y hy hne) hvx hvy
  have hsame : ((R.graph.edge e₁).1 = (R.graph.edge e₂).1 ∧ (R.graph.edge e₁).2 = (R.graph.edge e₂).2) ∨
      ((R.graph.edge e₁).1 = (R.graph.edge e₂).2 ∧ (R.graph.edge e₁).2 = (R.graph.edge e₂).1) := by
    rcases hj₁ with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rcases hj₂ with ⟨hC, hD⟩ | ⟨hC, hD⟩
    · left; exact ⟨hbr_eq hu1 hu2 a₁ ha₁ ((hA.symm.trans hC) ▸ ha₂), hbr_eq hv1 hv2 b₁ hb₁ ((hB.symm.trans hD) ▸ hb₂)⟩
    · right; exact ⟨hbr_eq hu1 hv2 a₁ ha₁ ((hA.symm.trans hC) ▸ hb₂), hbr_eq hv1 hu2 b₁ hb₁ ((hB.symm.trans hD) ▸ ha₂)⟩
    · right; exact ⟨hbr_eq hu1 hv2 a₁ ha₁ ((hB.symm.trans hD) ▸ hb₂), hbr_eq hv1 hu2 b₁ hb₁ ((hA.symm.trans hC) ▸ ha₂)⟩
    · left; exact ⟨hbr_eq hu1 hu2 a₁ ha₁ ((hB.symm.trans hD) ▸ ha₂), hbr_eq hv1 hv2 b₁ hb₁ ((hA.symm.trans hC) ▸ hb₂)⟩
  have hsym : s((R.graph.edges[e₁.1]'e₁.2).1, (R.graph.edges[e₁.1]'e₁.2).2) =
      s((R.graph.edges[e₂.1]'e₂.2).1, (R.graph.edges[e₂.1]'e₂.2).2) :=
    Sym2.eq_iff.mpr hsame
  have hget_map : (R.graph.edges.map fun p => s(p.1, p.2))[e₁.1]'(by rw [List.length_map]; exact e₁.2) =
      (R.graph.edges.map fun p => s(p.1, p.2))[e₂.1]'(by rw [List.length_map]; exact e₂.2) := by
    simp only [List.getElem_map]; exact hsym
  exact Fin.ext ((List.Nodup.getElem_inj_iff hR.1.2.2).mp hget_map)

/-- Every edge `(p₁, p₂)` of `R_i.graph` from `LocalRowExtraction` has a matching parent join edge
`e ∈ jnFn i` whose mapped local endpoints are `{p₁, p₂}`. (Used by Phase 2's join-ID scan.) -/
theorem rocBag_findParentJoin_exists {scLen hN rN numParts : ℕ}
    {brOfLoc partOf partBranch padPorts : List ℕ} {trPairs : List (ℕ × ℕ)}
    {jnFn : List ℕ} {wJoin : List ℕ} {eLocU eLocV : ℕ → ℕ} {R_i : ConcreteRow}
    (hEx : LocalRowExtraction scLen hN rN brOfLoc trPairs
      (jnFn.map fun e => (eLocU (wJoin.getD e 0), eLocV (wJoin.getD e 0)))
      numParts partOf partBranch padPorts R_i)
    (e_i : Fin R_i.graph.m) :
    ∃ e ∈ jnFn,
      let eid := wJoin.getD e 0
      let q₁ := partOf.getD (eLocU eid) hN
      let q₂ := partOf.getD (eLocV eid) hN
      (q₁ = (R_i.graph.edge e_i).1 ∧ q₂ = (R_i.graph.edge e_i).2) ∨
      (q₁ = (R_i.graph.edge e_i).2 ∧ q₂ = (R_i.graph.edge e_i).1) := by
  have hs := hEx.row_edge_sound _ (List.getElem_mem e_i.2)
  rcases hs.2.2 with ⟨⟨a, b⟩, hje_mem, hmatch⟩
  obtain ⟨e, he_jn, hje_eq⟩ := List.mem_map.mp hje_mem
  cases hje_eq
  exact ⟨e, he_jn, hmatch⟩

end MinorDecomp
