module

public import MinorDecomp.Flow.Defs
import MinorDecomp.Wram.FastArithHook

/-!
# Augmentation and separators on the split-vertex network

This file develops the mathematics of finding vertex-disjoint `A–B` paths by augmentation on the
graph with split vertices (`SplitNode.inNode v` and `SplitNode.outNode v`, joined by a unit-capacity
vertex arc):

* `FlowState` and `IsUnitFlow G V A B f`: a unit vertex flow in the split-vertex network.
* `extractPaths`: reads off `flowVal n A f` pairwise vertex-disjoint `A–B` paths in `G[V]` from
  any valid unit flow (`extractPaths_isDisjointABPaths`, `length_extractPaths`).
* `ResStep`, `AugPath`, `augment`: the residual graph of `f`, a simple augmenting path, and the
  two-pass augmentation update (`applyRemoveStep` then `applyAddStep`). We prove `augment_isUnitFlow`
  and `augment_flowVal` (`flowVal` increases by `1`).
* `ResReach` and `cutOfClosed`: for any set `R` of split nodes containing `{inNode v | v ∈ V ∩ A}`,
  closed under `ResStep`, and avoiding `{outNode b | b ∈ V ∩ B}`, the vertex set
  `{v ∈ V | inNode v ∈ R ∧ outNode v ∉ R}` is an `A–B` separator in `G[V]` (`cutOfClosed_isABSeparator`)
  of size exactly `flowVal n A f` (`cutList_length`).
-/

@[expose] public section

namespace MinorDecomp.Flow

/-! ## Split nodes -/

/-- A node of the split-vertex network: the in-copy `inNode v` or the out-copy `outNode v` of a
vertex `v`. -/
inductive SplitNode where
  | inNode (v : ℕ)
  | outNode (v : ℕ)
  deriving DecidableEq

namespace SplitNode

/-- Integer encoding of a split node for `n` vertices: `inNode v ↦ v`, `outNode v ↦ v + n`. -/
def toNat (n : ℕ) : SplitNode → ℕ
  | inNode v => v
  | outNode v => v + n

/-- Decoding an integer `< 2 * n` back into a split node. -/
def ofNat (n x : ℕ) : SplitNode :=
  if x < n then inNode x else outNode (x - n)

/-- Underlying vertex of a split node. -/
def vertex : SplitNode → ℕ
  | inNode v => v
  | outNode v => v

theorem toNat_lt {n : ℕ} {x : SplitNode} (hx : x.vertex < n) : x.toNat n < n + n := by
  cases x <;> simp [toNat, vertex] at hx ⊢ <;> omega

theorem ofNat_toNat {n : ℕ} {x : SplitNode} (hx : x.vertex < n) : ofNat n (x.toNat n) = x := by
  cases x with
  | inNode v => simp [toNat, ofNat, vertex] at hx ⊢; simp [hx]
  | outNode v => simp [toNat, ofNat, show ¬ (v + n < n) by omega]

theorem toNat_ofNat {n x : ℕ} : (ofNat n x).toNat n = x := by
  unfold ofNat
  split_ifs with h
  · rfl
  · simp [toNat]; omega

end SplitNode

/-! ## Unit vertex flow -/

/-- Raw state of a unit vertex flow: `used v` records whether vertex `v` carries flow; `nextV v`
and `nextE v` record the outgoing flow arc from `outNode v` and its graph edge number; `prevV v`
records the incoming flow arc into `inNode v`. -/
structure FlowState where
  used : ℕ → Bool
  nextV : ℕ → Option ℕ
  nextE : ℕ → ℕ
  prevV : ℕ → Option ℕ

/-- The zero flow. -/
def FlowState.empty : FlowState where
  used := fun _ => false
  nextV := fun _ => none
  nextE := fun _ => 0
  prevV := fun _ => none

/-- `f` is a valid unit vertex flow on the split-vertex network for `(G, V, A, B)`.
No flow arc enters `A` or leaves `B`, and every vertex in `V` has in-degree and out-degree equal
to its `used` bit (counting implicit source arcs into `A` and sink arcs out of `B`). -/
structure IsUnitFlow (G : Graph) (V A B : Set ℕ) (f : FlowState) : Prop where
  used_mem_V : ∀ v, f.used v = true → v ∈ V
  nextV_some_iff : ∀ v, (f.nextV v).isSome ↔ f.used v = true ∧ v ∉ B
  prevV_some_iff : ∀ v, (f.prevV v).isSome ↔ f.used v = true ∧ v ∉ A
  nextV_prevV : ∀ u v, f.nextV u = some v ↔ f.prevV v = some u
  nextV_ne : ∀ u v, f.nextV u = some v → u ≠ v
  nextE_valid : ∀ u v, f.nextV u = some v →
    ∃ h : f.nextE u < G.m, Joins (G.edge ⟨f.nextE u, h⟩) u v

theorem isUnitFlow_empty (G : Graph) (V A B : Set ℕ) : IsUnitFlow G V A B FlowState.empty where
  used_mem_V _ h := by simp [FlowState.empty] at h
  nextV_some_iff _ := by simp [FlowState.empty]
  prevV_some_iff _ := by simp [FlowState.empty]
  nextV_prevV _ _ := by simp [FlowState.empty]
  nextV_ne _ _ h := by simp [FlowState.empty] at h
  nextE_valid _ _ h := by simp [FlowState.empty] at h

namespace IsUnitFlow

variable {G : Graph} {V A B : Set ℕ} {f : FlowState}

theorem used_of_nextV (hf : IsUnitFlow G V A B f) {u v : ℕ} (h : f.nextV u = some v) :
    f.used u = true ∧ f.used v = true := by
  have hu : (f.nextV u).isSome := by simp [h]
  have hv : (f.prevV v).isSome := by simp [(hf.nextV_prevV u v).mp h]
  exact ⟨((hf.nextV_some_iff u).mp hu).1, ((hf.prevV_some_iff v).mp hv).1⟩

theorem not_mem_B_of_nextV (hf : IsUnitFlow G V A B f) {u v : ℕ} (h : f.nextV u = some v) :
    u ∉ B :=
  ((hf.nextV_some_iff u).mp (by simp [h])).2

theorem not_mem_A_of_prevV (hf : IsUnitFlow G V A B f) {u v : ℕ} (h : f.prevV v = some u) :
    v ∉ A :=
  ((hf.prevV_some_iff v).mp (by simp [h])).2

theorem nextV_eq_none_of_mem_B (hf : IsUnitFlow G V A B f) {u : ℕ} (hB : u ∈ B) :
    f.nextV u = none := by
  cases h : f.nextV u with
  | none => rfl
  | some v => exact absurd hB (hf.not_mem_B_of_nextV h)

theorem prevV_eq_none_of_mem_A (hf : IsUnitFlow G V A B f) {v : ℕ} (hA : v ∈ A) :
    f.prevV v = none := by
  cases h : f.prevV v with
  | none => rfl
  | some u => exact absurd hA (hf.not_mem_A_of_prevV h)

theorem prevV_eq_none_of_not_used (hf : IsUnitFlow G V A B f) {v : ℕ} (hv : f.used v = false) :
    f.prevV v = none := by
  cases h : f.prevV v with
  | none => rfl
  | some u => have := (hf.used_of_nextV ((hf.nextV_prevV u v).mpr h)).2; simp [hv] at this

theorem nextV_inj (hf : IsUnitFlow G V A B f) {u₁ u₂ v : ℕ}
    (h1 : f.nextV u₁ = some v) (h2 : f.nextV u₂ = some v) : u₁ = u₂ := by
  have p1 := (hf.nextV_prevV u₁ v).mp h1
  have p2 := (hf.nextV_prevV u₂ v).mp h2
  rw [p1] at p2
  exact Option.some.inj p2

end IsUnitFlow

/-! ## Extracting vertex-disjoint `A–B` paths from a unit flow -/

/-- Follow `f.nextV` for at most `k` steps starting at `v`. -/
def iterNext (f : FlowState) : ℕ → ℕ → Option ℕ
  | 0, v => some v
  | k + 1, v => (iterNext f k v).bind f.nextV

/-- Follow `f.prevV` for at most `k` steps starting at `v`. -/
def iterPrev (f : FlowState) : ℕ → ℕ → Option ℕ
  | 0, v => some v
  | k + 1, v => (iterPrev f k v).bind f.prevV

/-- Vertices visited by following `f.nextV` from `v`, with step bound `fuel`. -/
def traceVerts (f : FlowState) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, v =>
    match f.nextV v with
    | none => [v]
    | some w => v :: traceVerts f fuel w

/-- Edge numbers along `traceVerts`. -/
def traceEdges (f : FlowState) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, v =>
    match f.nextV v with
    | none => []
    | some w => f.nextE v :: traceEdges f fuel w

/-- The path traced from `a` with fuel `n`. -/
def tracePath (n : ℕ) (f : FlowState) (a : ℕ) : Path :=
  ⟨traceVerts f n a, traceEdges f n a⟩

open Classical in
/-- The active starting vertices in `A` below `n`, in increasing order. -/
noncomputable def flowStarts (n : ℕ) (A : Set ℕ) (f : FlowState) : List ℕ :=
  (List.range n).filter fun v => f.used v && decide (v ∈ A)

open Classical in
/-- The value of the unit flow `f`: the number of active vertices in `A` below `n`. -/
noncomputable def flowVal (n : ℕ) (A : Set ℕ) (f : FlowState) : ℕ :=
  (flowStarts n A f).length

open Classical in
/-- The list of `A–B` paths extracted from the active starting vertices in `A`. -/
noncomputable def extractPaths (n : ℕ) (A : Set ℕ) (f : FlowState) : List Path :=
  (flowStarts n A f).map (tracePath n f)

theorem flowStarts_nodup (n : ℕ) (A : Set ℕ) (f : FlowState) : (flowStarts n A f).Nodup :=
  List.nodup_range.filter _

theorem mem_flowStarts {n : ℕ} {A : Set ℕ} {f : FlowState} {v : ℕ} :
    v ∈ flowStarts n A f ↔ v < n ∧ f.used v = true ∧ v ∈ A := by
  simp [flowStarts]

theorem flowVal_empty (n : ℕ) (A : Set ℕ) : flowVal n A FlowState.empty = 0 := by
  simp [flowVal, flowStarts, FlowState.empty]

private theorem iterNext_succ_eq (f : FlowState) (k v : ℕ) :
    iterNext f (k + 1) v = match f.nextV v with | none => none | some w => iterNext f k w := by
  induction k generalizing v with
  | zero => cases h : f.nextV v <;> simp [iterNext, h]
  | succ k ih =>
    change (iterNext f (k + 1) v).bind f.nextV = _
    rw [ih v]
    cases f.nextV v <;> rfl

private theorem iterNext_used {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) {a k u : ℕ} (ha : f.used a = true)
    (h : iterNext f k a = some u) : f.used u = true := by
  induction k generalizing u with
  | zero => simp [iterNext] at h; exact h ▸ ha
  | succ k ih =>
    simp only [iterNext, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, hwu⟩ := h
    exact (hf.used_of_nextV hwu).2

private theorem iterNext_ne_of_start {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) {a₁ a₂ k₁ k₂ u : ℕ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (h1 : iterNext f k₁ a₁ = some u) (h2 : iterNext f k₂ a₂ = some u) :
    a₁ = a₂ ∧ k₁ = k₂ := by
  induction k₁ generalizing k₂ u with
  | zero =>
    simp only [iterNext, Option.some.injEq] at h1; subst h1
    cases k₂ with
    | zero => simp only [iterNext, Option.some.injEq] at h2; exact ⟨h2.symm, rfl⟩
    | succ k₂ =>
      simp only [iterNext, Option.bind_eq_some_iff] at h2
      obtain ⟨w, -, hw⟩ := h2
      have := (hf.nextV_prevV w a₁).mp hw
      exact absurd (hf.not_mem_A_of_prevV this) (not_not.mpr ha₁)
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      simp only [iterNext, Option.some.injEq] at h2; subst h2
      simp only [iterNext, Option.bind_eq_some_iff] at h1
      obtain ⟨w, -, hw⟩ := h1
      have := (hf.nextV_prevV w a₂).mp hw
      exact absurd (hf.not_mem_A_of_prevV this) (not_not.mpr ha₂)
    | succ k₂ =>
      simp only [iterNext, Option.bind_eq_some_iff] at h1 h2
      obtain ⟨w₁, hw₁, he₁⟩ := h1
      obtain ⟨w₂, hw₂, he₂⟩ := h2
      have hweq : w₁ = w₂ := hf.nextV_inj he₁ he₂
      subst hweq
      obtain ⟨rfl, rfl⟩ := ih hw₁ hw₂
      exact ⟨rfl, rfl⟩

private theorem iterNext_none_at_n {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) {n a : ℕ} (hV : ∀ v ∈ V, v < n)
    (haU : f.used a = true) (haA : a ∈ A) :
    iterNext f n a = none := by
  by_contra hne
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
  -- All `n + 1` vertices `iterNext f 0 a, ..., iterNext f n a` exist, are `< n`, and are distinct.
  have hex : ∀ j ≤ n, ∃ x < n, iterNext f j a = some x := by
    intro j hj
    induction hstep : n - j generalizing j with
    | zero =>
      have : j = n := by omega
      subst this
      exact ⟨u, hV u (hf.used_mem_V u (iterNext_used hf haU hu)), hu⟩
    | succ d ih =>
      obtain ⟨y, -, hy⟩ := ih (j + 1) (by omega) (by omega)
      simp only [iterNext, Option.bind_eq_some_iff] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨x, hV x (hf.used_mem_V x (hf.used_of_nextV hxy).1), hx⟩
  let g : Fin (n + 1) → Fin n := fun j =>
    ⟨(hex j.1 (by omega)).choose, (hex j.1 (by omega)).choose_spec.1⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hval : (hex i.1 (by omega)).choose = (hex j.1 (by omega)).choose := congrArg Fin.val hij
    have hi := (hex i.1 (by omega)).choose_spec.2
    have hj := (hex j.1 (by omega)).choose_spec.2
    rw [hval] at hi
    exact Fin.ext (iterNext_ne_of_start hf haA haA hi hj).2
  have hcard := Fintype.card_le_of_injective g hginj
  simp at hcard

private theorem getElem_cons_last (v : ℕ) {l : List ℕ} (hl : l ≠ []) :
    (v :: l)[(v :: l).length - 1]'(by simp) =
      l[l.length - 1]'(by have := List.length_pos_of_ne_nil hl; omega) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y ys => simp

private theorem traceVerts_spec {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) :
    ∀ (fuel v : ℕ), f.used v = true → iterNext f fuel v = none →
      let vs := traceVerts f fuel v
      let es := traceEdges f fuel v
      ∃ (hne : vs ≠ []) (hlen : es.length + 1 = vs.length),
      (∀ i (hi : i < vs.length), iterNext f i v = some (vs[i]'hi)) ∧
      (∀ i (hi : i < es.length),
        f.nextV (vs[i]'(by omega)) = some (vs[i + 1]'(by omega)) ∧
        es[i]'hi = f.nextE (vs[i]'(by omega))) ∧
      f.nextV (vs[vs.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro v _ hnone
    simp [iterNext] at hnone
  | succ fuel ih =>
    intro v hv hnone
    rw [iterNext_succ_eq] at hnone
    cases hnv : f.nextV v with
    | none =>
      simp only [traceVerts, traceEdges, hnv]
      refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
      · intro i hi
        have : i = 0 := by simp at hi; omega
        subst this; rfl
      · intro i hi; simp at hi
      · simpa using hnv
    | some w =>
      rw [hnv] at hnone
      have hw : f.used w = true := (hf.used_of_nextV hnv).2
      obtain ⟨hne', hlen', hget', hstep', hlast'⟩ := ih w hw hnone
      simp only [traceVerts, traceEdges, hnv]
      refine ⟨List.cons_ne_nil _ _, by simp [hlen'], ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => rfl
        | succ i =>
          change iterNext f (i + 1) v = some ((v :: traceVerts f fuel w)[i + 1]'hi)
          rw [List.getElem_cons_succ, iterNext_succ_eq, hnv]
          exact hget' i (by simpa using hi)
      · intro i hi
        cases i with
        | zero =>
          have h0 : 0 < (traceVerts f fuel w).length := List.length_pos_of_ne_nil hne'
          have hw0 : (traceVerts f fuel w)[0]'h0 = w := by
            have := hget' 0 h0
            simp only [iterNext, Option.some.injEq] at this
            exact this.symm
          exact ⟨by simpa [hw0] using hnv, rfl⟩
        | succ i =>
          exact hstep' i (by simpa using hi)
      · rw [getElem_cons_last v hne']
        exact hlast'

/-- Each path traced from an active starting vertex `a ∈ A` is an `A–B` path in `G[V]`, starting
at `a`, with every vertex reachable via `iterNext f i a`. -/
theorem tracePath_isABPath {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) {n a : ℕ} (hV : ∀ v ∈ V, v < n)
    (haU : f.used a = true) (haA : a ∈ A) :
    IsABPath G V A B (tracePath n f a) ∧
    (tracePath n f a).first = a ∧
    (∀ v ∈ (tracePath n f a).verts, ∃ i, iterNext f i a = some v) := by
  have hnone := iterNext_none_at_n hf hV haU haA
  obtain ⟨hne, hlen, hget, hstep, hlast⟩ := traceVerts_spec hf n a haU hnone
  set P := tracePath n f a
  have hPv : P.verts = traceVerts f n a := rfl
  have hPe : P.edges = traceEdges f n a := rfl
  have hne' : P.verts ≠ [] := hne
  have hlen' : P.edges.length + 1 = P.verts.length := hlen
  have hfirst : P.first = a := by
    rw [path_first_eq_getElem hne']
    have := hget 0 (List.length_pos_of_ne_nil hne')
    simp only [iterNext, Option.some.injEq] at this
    exact this.symm
  have hreach : ∀ v ∈ P.verts, ∃ i, iterNext f i a = some v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨i, hget i hi⟩
  have hused : ∀ v ∈ P.verts, f.used v = true := by
    intro v hv
    obtain ⟨i, hi⟩ := hreach v hv
    exact iterNext_used hf haU hi
  have hnd : P.verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi := hget i.1 i.2
    have hj := hget j.1 j.2
    have hij' : (traceVerts f n a)[i.1]'i.2 = (traceVerts f n a)[j.1]'j.2 := hij
    rw [hij'] at hi
    exact Fin.ext (iterNext_ne_of_start hf haA haA hi hj).2
  have hlastB : P.last ∈ B := by
    rw [path_last_eq_getElem hne']
    have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hne'
    have hlu : f.used (P.verts[P.verts.length - 1]'(by omega)) = true :=
      hused _ (List.getElem_mem _)
    by_contra hnotB
    have hs : (f.nextV (P.verts[P.verts.length - 1]'(by omega))).isSome :=
      (hf.nextV_some_iff _).mpr ⟨hlu, hnotB⟩
    rw [show f.nextV (P.verts[P.verts.length - 1]'(by omega)) = none from hlast] at hs
    simp at hs
  refine ⟨⟨⟨hne', hnd, hlen', fun v hv => hf.used_mem_V v (hused v hv), ?_⟩,
      hfirst ▸ haA, hlastB, ?_, ?_⟩, hfirst, hreach⟩
  · intro ⟨i, hi⟩
    obtain ⟨hnv, hed⟩ := hstep i hi
    obtain ⟨hm, hjoin⟩ := hf.nextE_valid _ _ hnv
    simp only [Fin.getElem_fin]
    have hgv0 : P.verts.getD i 0 = P.verts[i]'(by omega) := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i < P.verts.length), Option.getD_some]
    have hgv1 : P.verts.getD (i + 1) 0 = P.verts[i + 1]'(by omega) := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i + 1 < P.verts.length), Option.getD_some]
    refine ⟨hed.symm ▸ hm, hed.symm ▸ hm, ?_⟩
    rw [hgv0, hgv1]
    have hfin : (⟨P.edges[i]'hi, hed.symm ▸ hm⟩ : Fin G.m) = ⟨f.nextE (P.verts[i]'(by omega)), hm⟩ :=
      Fin.ext hed
    rw [hfin]
    exact hjoin
  · intro v hv hvA
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hit := hget i hi
    cases i with
    | zero =>
      simp only [iterNext, Option.some.injEq] at hit
      rw [hfirst]; exact hit.symm
    | succ i =>
      simp only [iterNext, Option.bind_eq_some_iff] at hit
      obtain ⟨w, -, hnv⟩ := hit
      exact absurd hvA (hf.not_mem_A_of_prevV ((hf.nextV_prevV w _).mp hnv))
  · intro v hv hvB
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    by_cases hlast_i : i = P.verts.length - 1
    · rw [path_last_eq_getElem hne']; congr 1
    · have hi' : i < P.edges.length := by omega
      obtain ⟨hnv, -⟩ := hstep i hi'
      exact absurd hvB (hf.not_mem_B_of_nextV hnv)

/-- `extractPaths n A f` is a family of `flowVal n A f` pairwise vertex-disjoint `A–B` paths in
`G[V]`. -/
theorem extractPaths_isDisjointABPaths {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) {n : ℕ} (hV : ∀ v ∈ V, v < n) :
    IsDisjointABPaths G V A B (extractPaths n A f) := by
  refine ⟨?_, ?_⟩
  · intro P hP
    simp only [extractPaths, List.mem_map] at hP
    obtain ⟨a, ha, rfl⟩ := hP
    obtain ⟨_, haU, haA⟩ := mem_flowStarts.mp ha
    exact (tracePath_isABPath hf hV haU haA).1
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
    have hi_lt : i < (flowStarts n A f).length := by simpa [extractPaths] using hi
    have hj_lt : j < (flowStarts n A f).length := by simpa [extractPaths] using hj
    have hi_mem : (flowStarts n A f)[i]'hi_lt ∈ flowStarts n A f := List.getElem_mem _
    have hj_mem : (flowStarts n A f)[j]'hj_lt ∈ flowStarts n A f := List.getElem_mem _
    obtain ⟨_, hiU, hiA⟩ := mem_flowStarts.mp hi_mem
    obtain ⟨_, hjU, hjA⟩ := mem_flowStarts.mp hj_mem
    have hvi' : v ∈ (tracePath n f ((flowStarts n A f)[i]'hi_lt)).verts := by
      simpa [extractPaths] using hvi
    have hvj' : v ∈ (tracePath n f ((flowStarts n A f)[j]'hj_lt)).verts := by
      simpa [extractPaths] using hvj
    obtain ⟨k₁, hk₁⟩ := (tracePath_isABPath hf hV hiU hiA).2.2 v hvi'
    obtain ⟨k₂, hk₂⟩ := (tracePath_isABPath hf hV hjU hjA).2.2 v hvj'
    have heq := (iterNext_ne_of_start hf hiA hjA hk₁ hk₂).1
    have hfin : (⟨i, hi_lt⟩ : Fin (flowStarts n A f).length) = ⟨j, hj_lt⟩ :=
      (List.nodup_iff_injective_getElem.mp (flowStarts_nodup n A f)) heq
    exact hij (Fin.ext (Fin.mk.inj hfin))

theorem length_extractPaths (n : ℕ) (A : Set ℕ) (f : FlowState) :
    (extractPaths n A f).length = flowVal n A f := by
  simp [extractPaths, flowVal]

/-- The encoded output of any family of pairwise vertex-disjoint `A–B` paths in `G[V]` (with
`V ⊆ {0, ..., n - 1}`) has length at most `3 * n + 2`. -/
theorem length_encode_disjointABPaths_le {G : Graph} {V A B : Set ℕ} {ps : List Path} {n : ℕ}
    (hV : ∀ v ∈ V, v < n) (hps : IsDisjointABPaths G V A B ps) :
    (0 :: ps.length :: ps.flatMap Path.encode).length ≤ 3 * n + 2 := by
  have hsum_verts : (ps.map fun P => P.verts.length).sum ≤ n := by
    have hnd_all : (ps.flatMap Path.verts).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun P hP => (hps.1 P hP).1.2.1, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij v hvi hvj
      exact hps.2 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => by simp at h; omega) v hvi hvj
    have hlt_all : ∀ v ∈ ps.flatMap Path.verts, v < n := by
      intro v hv
      obtain ⟨P, hP, hvP⟩ := List.mem_flatMap.mp hv
      exact hV v ((hps.1 P hP).1.2.2.2.1 v hvP)
    rw [← List.length_flatMap]
    rw [← List.toFinset_card_of_nodup hnd_all]
    calc (ps.flatMap Path.verts).toFinset.card
        ≤ (Finset.range n).card :=
          Finset.card_le_card fun v hv => Finset.mem_range.mpr (hlt_all v (List.mem_toFinset.mp hv))
      _ = n := Finset.card_range n
  have henc : (ps.flatMap Path.encode).length ≤ 3 * (ps.map fun P => P.verts.length).sum := by
    rw [List.length_flatMap]
    have hle : ∀ P ∈ ps, (Path.encode P).length ≤ 3 * P.verts.length := by
      intro P hP
      have hne := (hps.1 P hP).1.1
      have hlen := (hps.1 P hP).1.2.2.1
      have hpos : 1 ≤ P.verts.length := List.length_pos_of_ne_nil hne
      simp only [Path.encode, encList, List.length_append, List.length_cons]
      omega
    induction ps with
    | nil => simp
    | cons P rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hle P (List.mem_cons_self ..)
      have h2 := ih ⟨fun Q hQ => hps.1 Q (List.mem_cons_of_mem _ hQ),
        fun i j hij => hps.2 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          (fun h => hij (Fin.ext (by simp at h; omega)))⟩
        (by simp at hsum_verts; omega)
        (fun Q hQ => hle Q (List.mem_cons_of_mem _ hQ))
      omega
  simp only [List.length_cons]
  omega

/-! ## Residual graph and augmenting paths -/

/-- A directed arc `x → y` in the residual graph of the split-vertex network for `f`,
with optional graph edge number `e?` (`some e` for forward edge arcs, `none` otherwise). -/
inductive ResStep (G : Graph) (V A B : Set ℕ) (f : FlowState) :
    SplitNode → SplitNode → Option ℕ → Prop
  | fwdVert {v : ℕ} (hV : v ∈ V) (hu : f.used v = false) :
      ResStep G V A B f (.inNode v) (.outNode v) none
  | bwdEdge {u v : ℕ} (hprev : f.prevV v = some u) :
      ResStep G V A B f (.inNode v) (.outNode u) none
  | bwdVert {u : ℕ} (hu : f.used u = true) :
      ResStep G V A B f (.outNode u) (.inNode u) none
  | fwdEdge {u v e : ℕ} (huV : u ∈ V) (hvV : v ∈ V) (huB : u ∉ B) (hvA : v ∉ A) (hne : u ≠ v)
      (he : e < G.m) (hjoin : Joins (G.edge ⟨e, he⟩) u v) :
      ResStep G V A B f (.outNode u) (.inNode v) (some e)

/-- Every split node appearing in a residual arc has its vertex in `V`. -/
theorem ResStep.vertices_mem_V {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) {x y : SplitNode} {e? : Option ℕ}
    (h : ResStep G V A B f x y e?) : x.vertex ∈ V ∧ y.vertex ∈ V := by
  cases h with
  | fwdVert hV _ => exact ⟨hV, hV⟩
  | bwdEdge hprev =>
    have ⟨hu, hv⟩ := hf.used_of_nextV ((hf.nextV_prevV _ _).mpr hprev)
    exact ⟨hf.used_mem_V _ hv, hf.used_mem_V _ hu⟩
  | bwdVert hu => exact ⟨hf.used_mem_V _ hu, hf.used_mem_V _ hu⟩
  | fwdEdge huV hvV _ _ _ _ _ => exact ⟨huV, hvV⟩

/-- A simple augmenting path in the residual graph of `f`, starting at `inNode a` (`a ∈ V ∩ A`)
and ending at `outNode b` (`b ∈ V ∩ B`). -/
structure AugPath (G : Graph) (V A B : Set ℕ) (f : FlowState) where
  nodes : List SplitNode
  edgeIds : List (Option ℕ)
  nodup : nodes.Nodup
  len_eq : edgeIds.length + 1 = nodes.length
  start_in : ∃ a, a ∈ V ∧ a ∈ A ∧ nodes.head? = some (.inNode a)
  end_out : ∃ b, b ∈ V ∧ b ∈ B ∧ nodes.getLast? = some (.outNode b)
  steps : ∀ i : Fin edgeIds.length,
    ResStep G V A B f (nodes[i.1]'(by omega)) (nodes[i.1 + 1]'(by omega)) (edgeIds[i.1]'i.2)

/-- The list of directed arcs `(x_i, x_{i+1}, e_i)` along an augmenting path `P`. -/
def AugPath.arcs {G : Graph} {V A B : Set ℕ} {f : FlowState} (P : AugPath G V A B f) :
    List (SplitNode × SplitNode × Option ℕ) :=
  (List.finRange P.edgeIds.length).map fun i =>
    (P.nodes[i.1]'(by have := P.len_eq; omega),
     P.nodes[i.1 + 1]'(by have := P.len_eq; omega),
     P.edgeIds[i.1]'i.2)

theorem AugPath.mem_arcs_iff {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (P : AugPath G V A B f) {x y : SplitNode} {e? : Option ℕ} :
    (x, y, e?) ∈ P.arcs ↔
      ∃ i : Fin P.edgeIds.length,
        P.nodes[i.1]'(by have := P.len_eq; omega) = x ∧
        P.nodes[i.1 + 1]'(by have := P.len_eq; omega) = y ∧
        P.edgeIds[i.1]'i.2 = e? := by
  simp only [AugPath.arcs, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]

theorem AugPath.step_of_mem_arcs {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (P : AugPath G V A B f) {x y : SplitNode} {e? : Option ℕ}
    (h : (x, y, e?) ∈ P.arcs) : ResStep G V A B f x y e? := by
  obtain ⟨i, rfl, rfl, rfl⟩ := P.mem_arcs_iff.mp h
  exact P.steps i

/-- Because `P.nodes` has no duplicates, every split node has at most one outgoing arc in `P`. -/
theorem AugPath.out_unique {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (P : AugPath G V A B f) {x y₁ y₂ : SplitNode} {e₁ e₂ : Option ℕ}
    (h1 : (x, y₁, e₁) ∈ P.arcs) (h2 : (x, y₂, e₂) ∈ P.arcs) : y₁ = y₂ ∧ e₁ = e₂ := by
  obtain ⟨i, hi1, rfl, rfl⟩ := P.mem_arcs_iff.mp h1
  obtain ⟨j, hj1, rfl, rfl⟩ := P.mem_arcs_iff.mp h2
  have hij : i.1 = j.1 := by
    have hnd := List.nodup_iff_injective_getElem.mp P.nodup
    have hfin : (⟨i.1, by have := P.len_eq; omega⟩ : Fin P.nodes.length) =
        ⟨j.1, by have := P.len_eq; omega⟩ :=
      hnd (hi1.trans hj1.symm)
    exact Fin.mk.inj hfin
  have : i = j := Fin.ext hij
  subst this
  exact ⟨rfl, rfl⟩

/-- Because `P.nodes` has no duplicates, every split node has at most one incoming arc in `P`. -/
theorem AugPath.in_unique {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (P : AugPath G V A B f) {x₁ x₂ y : SplitNode} {e₁ e₂ : Option ℕ}
    (h1 : (x₁, y, e₁) ∈ P.arcs) (h2 : (x₂, y, e₂) ∈ P.arcs) : x₁ = x₂ ∧ e₁ = e₂ := by
  obtain ⟨i, rfl, hi2, rfl⟩ := P.mem_arcs_iff.mp h1
  obtain ⟨j, rfl, hj2, rfl⟩ := P.mem_arcs_iff.mp h2
  have hij : i.1 + 1 = j.1 + 1 := by
    have hnd := List.nodup_iff_injective_getElem.mp P.nodup
    have := hnd (a₁ := ⟨i.1 + 1, by have := P.len_eq; omega⟩)
      (a₂ := ⟨j.1 + 1, by have := P.len_eq; omega⟩) (hi2.trans hj2.symm)
    exact congrArg Fin.val this
  have : i = j := Fin.ext (by omega)
  subst this
  exact ⟨rfl, rfl⟩

/-! ## Two-pass augmentation -/

/-- Pass 1 step: remove backward vertex arcs (`outNode u → inNode u`) and backward edge arcs
(`inNode v → outNode u` with `u ≠ v`). -/
def applyRemoveStep (f : FlowState) : SplitNode × SplitNode × Option ℕ → FlowState
  | (.outNode u, .inNode v, _) =>
    if u = v then { f with used := Function.update f.used u false } else f
  | (.inNode v, .outNode u, _) =>
    if u ≠ v then
      { f with nextV := Function.update f.nextV u none, prevV := Function.update f.prevV v none }
    else f
  | _ => f

/-- Pass 2 step: add forward vertex arcs (`inNode u → outNode u`) and forward edge arcs
(`outNode u → inNode v` with `u ≠ v` and edge `e`). -/
def applyAddStep (f : FlowState) : SplitNode × SplitNode × Option ℕ → FlowState
  | (.inNode u, .outNode v, _) =>
    if u = v then { f with used := Function.update f.used u true } else f
  | (.outNode u, .inNode v, some e) =>
    if u ≠ v then
      { f with
        nextV := Function.update f.nextV u (some v),
        nextE := Function.update f.nextE u e,
        prevV := Function.update f.prevV v (some u) }
    else f
  | _ => f

/-- Pass 1 of augmentation over a list of arcs. -/
def removeBackward (f : FlowState) (arcs : List (SplitNode × SplitNode × Option ℕ)) : FlowState :=
  arcs.foldl applyRemoveStep f

/-- Pass 2 of augmentation over a list of arcs. -/
def addForward (f : FlowState) (arcs : List (SplitNode × SplitNode × Option ℕ)) : FlowState :=
  arcs.foldl applyAddStep f

/-- Augment `f` along the augmenting path `P` (Pass 1 removes backward arcs; Pass 2 adds forward
arcs). -/
def augment {G : Graph} {V A B : Set ℕ} {f : FlowState} (P : AugPath G V A B f) : FlowState :=
  addForward (removeBackward f P.arcs) P.arcs

/-! ### Characterization of `removeBackward` and `addForward` -/

open Classical in
private theorem removeBackward_used (f : FlowState)
    (arcs : List (SplitNode × SplitNode × Option ℕ)) (v : ℕ) :
    (removeBackward f arcs).used v =
      if ∃ e?, (.outNode v, .inNode v, e?) ∈ arcs then false else f.used v := by
  induction arcs generalizing f with
  | nil => simp [removeBackward]
  | cons a as ih =>
    simp only [removeBackward, List.foldl_cons] at ih ⊢
    rw [ih]
    rcases a with ⟨x, y, e?⟩
    have hmem : (∃ e, (.outNode v, .inNode v, e) ∈ (x, y, e?) :: as) ↔
        (x = .outNode v ∧ y = .inNode v) ∨ (∃ e, (.outNode v, .inNode v, e) ∈ as) := by
      constructor
      · rintro ⟨e, hm⟩
        rcases List.mem_cons.mp hm with h | h
        · simp only [Prod.mk.injEq] at h; exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
        · exact Or.inr ⟨e, h⟩
      · rintro (⟨rfl, rfl⟩ | ⟨e, hm⟩)
        · exact ⟨e?, List.mem_cons_self ..⟩
        · exact ⟨e, List.mem_cons_of_mem _ hm⟩
    by_cases has : ∃ e, (.outNode v, .inNode v, e) ∈ as
    · have h1 : ∃ e, (.outNode v, .inNode v, e) ∈ (x, y, e?) :: as := hmem.mpr (Or.inr has)
      simp only [has, h1, ↓reduceIte]
    · simp only [has, ↓reduceIte]
      have hiff : (∃ e, (.outNode v, .inNode v, e) ∈ (x, y, e?) :: as) ↔
          (x = .outNode v ∧ y = .inNode v) := by rw [hmem]; simp [has]
      simp only [hiff]
      cases x <;> cases y <;> simp [applyRemoveStep]
      · split_ifs <;> simp
      · rename_i u w
        by_cases huw : u = w
        · subst huw; simp only [↓reduceIte, Function.update]
          by_cases hvu : v = u
          · subst hvu; simp
          · simp [hvu, Ne.symm hvu]
        · by_cases h1 : u = v <;> by_cases h2 : w = v <;> simp_all

open Classical in
private theorem removeBackward_nextV (f : FlowState)
    (arcs : List (SplitNode × SplitNode × Option ℕ)) (u : ℕ) :
    (removeBackward f arcs).nextV u =
      if ∃ v e?, v ≠ u ∧ (.inNode v, .outNode u, e?) ∈ arcs then none else f.nextV u := by
  induction arcs generalizing f with
  | nil => simp [removeBackward]
  | cons a as ih =>
    simp only [removeBackward, List.foldl_cons] at ih ⊢
    rw [ih]
    rcases a with ⟨x, y, e?⟩
    have hmem : (∃ v e, v ≠ u ∧ (.inNode v, .outNode u, e) ∈ (x, y, e?) :: as) ↔
        (∃ v, v ≠ u ∧ x = .inNode v ∧ y = .outNode u) ∨
          (∃ v e, v ≠ u ∧ (.inNode v, .outNode u, e) ∈ as) := by
      constructor
      · rintro ⟨v, e, hne, hm⟩
        rcases List.mem_cons.mp hm with h | h
        · simp only [Prod.mk.injEq] at h; exact Or.inl ⟨v, hne, h.1.symm, h.2.1.symm⟩
        · exact Or.inr ⟨v, e, hne, h⟩
      · rintro (⟨v, hne, rfl, rfl⟩ | ⟨v, e, hne, h⟩)
        · exact ⟨v, e?, hne, List.mem_cons_self ..⟩
        · exact ⟨v, e, hne, List.mem_cons_of_mem _ h⟩
    by_cases has : ∃ v e, v ≠ u ∧ (.inNode v, .outNode u, e) ∈ as
    · have h1 : ∃ v e, v ≠ u ∧ (.inNode v, .outNode u, e) ∈ (x, y, e?) :: as := hmem.mpr (Or.inr has)
      simp only [has, h1, ↓reduceIte]
    · simp only [has, ↓reduceIte]
      have hiff : (∃ v e, v ≠ u ∧ (.inNode v, .outNode u, e) ∈ (x, y, e?) :: as) ↔
          (∃ v, v ≠ u ∧ x = .inNode v ∧ y = .outNode u) := by rw [hmem]; simp only [has, or_false]
      simp only [hiff]
      cases x <;> cases y <;> simp [applyRemoveStep]
      · rename_i v w
        by_cases hwv : w ≠ v
        · simp only [hwv, ↓reduceIte, Function.update]
          by_cases huw : u = w
          · subst huw; simp [Ne.symm hwv]
          · simp [huw, Ne.symm huw]
        · have heq : w = v := not_ne_iff.mp hwv
          subst heq
          have hfalse : ¬ (w ≠ u ∧ w = u) := fun ⟨h1, h2⟩ => h1 h2
          simp [hfalse]
      · split_ifs <;> simp

open Classical in
private theorem removeBackward_prevV (f : FlowState)
    (arcs : List (SplitNode × SplitNode × Option ℕ)) (v : ℕ) :
    (removeBackward f arcs).prevV v =
      if ∃ u e?, u ≠ v ∧ (.inNode v, .outNode u, e?) ∈ arcs then none else f.prevV v := by
  induction arcs generalizing f with
  | nil => simp [removeBackward]
  | cons a as ih =>
    simp only [removeBackward, List.foldl_cons] at ih ⊢
    rw [ih]
    rcases a with ⟨x, y, e?⟩
    have hmem : (∃ u e, u ≠ v ∧ (.inNode v, .outNode u, e) ∈ (x, y, e?) :: as) ↔
        (∃ u, u ≠ v ∧ x = .inNode v ∧ y = .outNode u) ∨
          (∃ u e, u ≠ v ∧ (.inNode v, .outNode u, e) ∈ as) := by
      constructor
      · rintro ⟨u, e, hne, hm⟩
        rcases List.mem_cons.mp hm with h | h
        · simp only [Prod.mk.injEq] at h; exact Or.inl ⟨u, hne, h.1.symm, h.2.1.symm⟩
        · exact Or.inr ⟨u, e, hne, h⟩
      · rintro (⟨u, hne, rfl, rfl⟩ | ⟨u, e, hne, h⟩)
        · exact ⟨u, e?, hne, List.mem_cons_self ..⟩
        · exact ⟨u, e, hne, List.mem_cons_of_mem _ h⟩
    by_cases has : ∃ u e, u ≠ v ∧ (.inNode v, .outNode u, e) ∈ as
    · have h1 : ∃ u e, u ≠ v ∧ (.inNode v, .outNode u, e) ∈ (x, y, e?) :: as := hmem.mpr (Or.inr has)
      simp only [has, h1, ↓reduceIte]
    · simp only [has, ↓reduceIte]
      have hiff : (∃ u e, u ≠ v ∧ (.inNode v, .outNode u, e) ∈ (x, y, e?) :: as) ↔
          (∃ u, u ≠ v ∧ x = .inNode v ∧ y = .outNode u) := by rw [hmem]; simp only [has, or_false]
      simp only [hiff]
      cases x <;> cases y <;> simp [applyRemoveStep]
      · rename_i w u
        by_cases huw : u ≠ w
        · simp only [huw, ↓reduceIte, Function.update]
          by_cases hvw : v = w
          · subst hvw; simp [huw]
          · simp [hvw, Ne.symm hvw]
        · have heq : u = w := not_ne_iff.mp huw
          subst heq
          have hfalse : ¬ (u ≠ v ∧ u = v) := fun ⟨h1, h2⟩ => h1 h2
          simp [hfalse]
      · split_ifs <;> simp

private theorem removeBackward_nextE (f : FlowState)
    (arcs : List (SplitNode × SplitNode × Option ℕ)) (u : ℕ) :
    (removeBackward f arcs).nextE u = f.nextE u := by
  induction arcs generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [removeBackward, List.foldl_cons] at ih ⊢
    rw [ih]
    rcases a with ⟨x, y, e?⟩
    cases x <;> cases y <;> simp [applyRemoveStep] <;> split_ifs <;> rfl

open Classical in
private theorem addForward_used (f : FlowState)
    (arcs : List (SplitNode × SplitNode × Option ℕ)) (v : ℕ) :
    (addForward f arcs).used v =
      if ∃ e?, (.inNode v, .outNode v, e?) ∈ arcs then true else f.used v := by
  induction arcs generalizing f with
  | nil => simp [addForward]
  | cons a as ih =>
    simp only [addForward, List.foldl_cons] at ih ⊢
    rw [ih]
    rcases a with ⟨x, y, e?⟩
    have hmem : (∃ e, (.inNode v, .outNode v, e) ∈ (x, y, e?) :: as) ↔
        (x = .inNode v ∧ y = .outNode v) ∨ (∃ e, (.inNode v, .outNode v, e) ∈ as) := by
      constructor
      · rintro ⟨e, hm⟩
        rcases List.mem_cons.mp hm with h | h
        · simp only [Prod.mk.injEq] at h; exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
        · exact Or.inr ⟨e, h⟩
      · rintro (⟨rfl, rfl⟩ | ⟨e, hm⟩)
        · exact ⟨e?, List.mem_cons_self ..⟩
        · exact ⟨e, List.mem_cons_of_mem _ hm⟩
    by_cases has : ∃ e, (.inNode v, .outNode v, e) ∈ as
    · have h1 : ∃ e, (.inNode v, .outNode v, e) ∈ (x, y, e?) :: as := hmem.mpr (Or.inr has)
      simp only [has, h1, ↓reduceIte]
    · simp only [has, ↓reduceIte]
      have hiff : (∃ e, (.inNode v, .outNode v, e) ∈ (x, y, e?) :: as) ↔
          (x = .inNode v ∧ y = .outNode v) := by rw [hmem]; simp [has]
      simp only [hiff]
      cases x <;> cases y <;> simp [applyAddStep]
      · rename_i u w
        by_cases huw : u = w
        · subst huw; simp only [↓reduceIte, Function.update]
          by_cases hvu : v = u
          · subst hvu; simp
          · simp [hvu, Ne.symm hvu]
        · by_cases h1 : u = v <;> by_cases h2 : w = v <;> simp_all
      · cases e? <;> simp
        split_ifs <;> simp

private theorem addForward_nextV_of_unique (f : FlowState)
    (arcs : List (SplitNode × SplitNode × Option ℕ))
    (huniq : ∀ u v₁ v₂ e₁ e₂, (.outNode u, .inNode v₁, some e₁) ∈ arcs →
      (.outNode u, .inNode v₂, some e₂) ∈ arcs → v₁ = v₂ ∧ e₁ = e₂) (u : ℕ) :
    (∀ v e, u ≠ v → (.outNode u, .inNode v, some e) ∈ arcs →
      (addForward f arcs).nextV u = some v ∧ (addForward f arcs).nextE u = e) ∧
    ((∀ v e, u ≠ v → (.outNode u, .inNode v, some e) ∉ arcs) →
      (addForward f arcs).nextV u = f.nextV u ∧ (addForward f arcs).nextE u = f.nextE u) := by
  induction arcs generalizing f with
  | nil => simp [addForward]
  | cons a as ih =>
    rcases a with ⟨x, y, e?⟩
    have huniq' : ∀ u' v₁ v₂ e₁ e₂, (.outNode u', .inNode v₁, some e₁) ∈ as →
        (.outNode u', .inNode v₂, some e₂) ∈ as → v₁ = v₂ ∧ e₁ = e₂ :=
      fun u' v₁ v₂ e₁ e₂ h1 h2 => huniq u' v₁ v₂ e₁ e₂ (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
    have hstep := ih (applyAddStep f (x, y, e?)) huniq'
    simp only [addForward, List.foldl_cons] at hstep ⊢
    constructor
    · intro v e hne hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · simp only [Prod.mk.injEq] at hhead
        rcases hhead with ⟨rfl, rfl, rfl⟩
        by_cases hother : ∃ v' e', u ≠ v' ∧ (.outNode u, .inNode v', some e') ∈ as
        · obtain ⟨v', e', hne', hm'⟩ := hother
          obtain ⟨rfl, rfl⟩ := huniq u v v' e e' (List.mem_cons_self ..) (List.mem_cons_of_mem _ hm')
          exact hstep.1 v e hne hm'
        · push Not at hother
          rw [(hstep.2 hother).1, (hstep.2 hother).2]
          simp [applyAddStep, hne]
      · exact hstep.1 v e hne htail
    · intro hnone
      have hnone' : ∀ v e, u ≠ v → (.outNode u, .inNode v, some e) ∉ as :=
        fun v e hne hm => hnone v e hne (List.mem_cons_of_mem _ hm)
      rw [(hstep.2 hnone').1, (hstep.2 hnone').2]
      cases x <;> cases y <;> simp [applyAddStep]
      · split_ifs <;> simp
      · cases e? with
        | none => simp
        | some e =>
          rename_i u' v'
          by_cases hne' : u' ≠ v'
          · simp only [hne', ↓reduceIte, Function.update]
            have hu : u ≠ u' := fun h => hnone v' e (h ▸ hne') (by subst h; exact List.mem_cons_self ..)
            simp [hu]
          · have heq : u' = v' := not_ne_iff.mp hne'; simp [heq]

private theorem addForward_prevV_of_unique (f : FlowState)
    (arcs : List (SplitNode × SplitNode × Option ℕ))
    (huniq : ∀ u₁ u₂ v e₁ e₂, (.outNode u₁, .inNode v, some e₁) ∈ arcs →
      (.outNode u₂, .inNode v, some e₂) ∈ arcs → u₁ = u₂ ∧ e₁ = e₂) (v : ℕ) :
    (∀ u e, u ≠ v → (.outNode u, .inNode v, some e) ∈ arcs →
      (addForward f arcs).prevV v = some u) ∧
    ((∀ u e, u ≠ v → (.outNode u, .inNode v, some e) ∉ arcs) →
      (addForward f arcs).prevV v = f.prevV v) := by
  induction arcs generalizing f with
  | nil => simp [addForward]
  | cons a as ih =>
    rcases a with ⟨x, y, e?⟩
    have huniq' : ∀ u₁ u₂ v' e₁ e₂, (.outNode u₁, .inNode v', some e₁) ∈ as →
        (.outNode u₂, .inNode v', some e₂) ∈ as → u₁ = u₂ ∧ e₁ = e₂ :=
      fun u₁ u₂ v' e₁ e₂ h1 h2 => huniq u₁ u₂ v' e₁ e₂ (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
    have hstep := ih (applyAddStep f (x, y, e?)) huniq'
    simp only [addForward, List.foldl_cons] at hstep ⊢
    constructor
    · intro u e hne hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · simp only [Prod.mk.injEq] at hhead
        rcases hhead with ⟨rfl, rfl, rfl⟩
        by_cases hother : ∃ u' e', u' ≠ v ∧ (.outNode u', .inNode v, some e') ∈ as
        · obtain ⟨u', e', hne', hm'⟩ := hother
          obtain ⟨rfl, rfl⟩ := huniq u u' v e e' (List.mem_cons_self ..) (List.mem_cons_of_mem _ hm')
          exact hstep.1 u e hne hm'
        · push Not at hother
          rw [hstep.2 hother]
          simp [applyAddStep, hne]
      · exact hstep.1 u e hne htail
    · intro hnone
      have hnone' : ∀ u e, u ≠ v → (.outNode u, .inNode v, some e) ∉ as :=
        fun u e hne hm => hnone u e hne (List.mem_cons_of_mem _ hm)
      rw [hstep.2 hnone']
      cases x <;> cases y <;> simp [applyAddStep]
      · split_ifs <;> simp
      · cases e? with
        | none => simp
        | some e =>
          rename_i u' v'
          by_cases hne' : u' ≠ v'
          · simp only [hne', ↓reduceIte, Function.update]
            have hv : v ≠ v' := fun h => hnone u' e (h ▸ hne') (by subst h; exact List.mem_cons_self ..)
            simp [hv]
          · have heq : u' = v' := not_ne_iff.mp hne'; simp [heq]

/-- `removeBackward` gives the same result when run in reverse order. -/
theorem removeBackward_reverse (f : FlowState)
    (arcs : List (SplitNode × SplitNode × Option ℕ)) :
    removeBackward f arcs.reverse = removeBackward f arcs := by
  cases h1 : removeBackward f arcs.reverse
  cases h2 : removeBackward f arcs
  have hu : ∀ v, (removeBackward f arcs.reverse).used v = (removeBackward f arcs).used v := by
    intro v; rw [removeBackward_used, removeBackward_used]
    have hiff : (∃ e?, (.outNode v, .inNode v, e?) ∈ arcs.reverse) ↔
        (∃ e?, (.outNode v, .inNode v, e?) ∈ arcs) :=
      exists_congr fun _ => List.mem_reverse
    by_cases h : ∃ e?, (.outNode v, .inNode v, e?) ∈ arcs <;> simp only [hiff, h, ↓reduceIte]
  have hn : ∀ u, (removeBackward f arcs.reverse).nextV u = (removeBackward f arcs).nextV u := by
    intro u; rw [removeBackward_nextV, removeBackward_nextV]
    have hiff : (∃ v e?, v ≠ u ∧ (.inNode v, .outNode u, e?) ∈ arcs.reverse) ↔
        (∃ v e?, v ≠ u ∧ (.inNode v, .outNode u, e?) ∈ arcs) :=
      exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => List.mem_reverse
    by_cases h : ∃ v e?, v ≠ u ∧ (.inNode v, .outNode u, e?) ∈ arcs <;> simp only [hiff, h, ↓reduceIte]
  have he : ∀ u, (removeBackward f arcs.reverse).nextE u = (removeBackward f arcs).nextE u := by
    intro u; simp only [removeBackward_nextE]
  have hp : ∀ v, (removeBackward f arcs.reverse).prevV v = (removeBackward f arcs).prevV v := by
    intro v; rw [removeBackward_prevV, removeBackward_prevV]
    have hiff : (∃ u e?, u ≠ v ∧ (.inNode v, .outNode u, e?) ∈ arcs.reverse) ↔
        (∃ u e?, u ≠ v ∧ (.inNode v, .outNode u, e?) ∈ arcs) :=
      exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => List.mem_reverse
    by_cases h : ∃ u e?, u ≠ v ∧ (.inNode v, .outNode u, e?) ∈ arcs <;> simp only [hiff, h, ↓reduceIte]
  rw [h1, h2] at hu hn he hp
  congr 1 <;> funext x <;> [exact hu x; exact hn x; exact he x; exact hp x]

/-- `addForward` gives the same result when run in reverse order along any `AugPath`. -/
theorem addForward_reverse {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (P : AugPath G V A B f) (g : FlowState) :
    addForward g P.arcs.reverse = addForward g P.arcs := by
  have huniqOut : ∀ u v₁ v₂ e₁ e₂, (.outNode u, .inNode v₁, some e₁) ∈ P.arcs →
      (.outNode u, .inNode v₂, some e₂) ∈ P.arcs → v₁ = v₂ ∧ e₁ = e₂ := by
    intro u v₁ v₂ e₁ e₂ h1 h2
    obtain ⟨hv, he⟩ := P.out_unique h1 h2
    exact ⟨SplitNode.inNode.inj hv, Option.some.inj he⟩
  have huniqIn : ∀ u₁ u₂ v e₁ e₂, (.outNode u₁, .inNode v, some e₁) ∈ P.arcs →
      (.outNode u₂, .inNode v, some e₂) ∈ P.arcs → u₁ = u₂ ∧ e₁ = e₂ := by
    intro u₁ u₂ v e₁ e₂ h1 h2
    obtain ⟨hu, he⟩ := P.in_unique h1 h2
    exact ⟨SplitNode.outNode.inj hu, Option.some.inj he⟩
  have huniqOutR : ∀ u v₁ v₂ e₁ e₂, (.outNode u, .inNode v₁, some e₁) ∈ P.arcs.reverse →
      (.outNode u, .inNode v₂, some e₂) ∈ P.arcs.reverse → v₁ = v₂ ∧ e₁ = e₂ :=
    fun u v₁ v₂ e₁ e₂ h1 h2 => huniqOut u v₁ v₂ e₁ e₂ (List.mem_reverse.mp h1) (List.mem_reverse.mp h2)
  have huniqInR : ∀ u₁ u₂ v e₁ e₂, (.outNode u₁, .inNode v, some e₁) ∈ P.arcs.reverse →
      (.outNode u₂, .inNode v, some e₂) ∈ P.arcs.reverse → u₁ = u₂ ∧ e₁ = e₂ :=
    fun u₁ u₂ v e₁ e₂ h1 h2 => huniqIn u₁ u₂ v e₁ e₂ (List.mem_reverse.mp h1) (List.mem_reverse.mp h2)
  have hu : ∀ v, (addForward g P.arcs.reverse).used v = (addForward g P.arcs).used v := by
    intro v; rw [addForward_used, addForward_used]
    have hiff : (∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs.reverse) ↔
        (∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs) :=
      exists_congr fun _ => List.mem_reverse
    by_cases h : ∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs <;> simp only [hiff, h, ↓reduceIte]
  have hn : ∀ u, (addForward g P.arcs.reverse).nextV u = (addForward g P.arcs).nextV u ∧
      (addForward g P.arcs.reverse).nextE u = (addForward g P.arcs).nextE u := by
    intro u
    by_cases hex : ∃ v e, u ≠ v ∧ (.outNode u, .inNode v, some e) ∈ P.arcs
    · obtain ⟨v, e, hne, hm⟩ := hex
      have h1 := (addForward_nextV_of_unique g P.arcs.reverse huniqOutR u).1 v e hne (List.mem_reverse.mpr hm)
      have h2 := (addForward_nextV_of_unique g P.arcs huniqOut u).1 v e hne hm
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · push Not at hex
      have h1 := (addForward_nextV_of_unique g P.arcs.reverse huniqOutR u).2
        (fun v e hne hm => hex v e hne (List.mem_reverse.mp hm))
      have h2 := (addForward_nextV_of_unique g P.arcs huniqOut u).2 hex
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  have hp : ∀ v, (addForward g P.arcs.reverse).prevV v = (addForward g P.arcs).prevV v := by
    intro v
    by_cases hex : ∃ u e, u ≠ v ∧ (.outNode u, .inNode v, some e) ∈ P.arcs
    · obtain ⟨u, e, hne, hm⟩ := hex
      have h1 := (addForward_prevV_of_unique g P.arcs.reverse huniqInR v).1 u e hne (List.mem_reverse.mpr hm)
      have h2 := (addForward_prevV_of_unique g P.arcs huniqIn v).1 u e hne hm
      exact h1.trans h2.symm
    · push Not at hex
      have h1 := (addForward_prevV_of_unique g P.arcs.reverse huniqInR v).2
        (fun u e hne hm => hex u e hne (List.mem_reverse.mp hm))
      have h2 := (addForward_prevV_of_unique g P.arcs huniqIn v).2 hex
      exact h1.trans h2.symm
  cases h1 : addForward g P.arcs.reverse
  cases h2 : addForward g P.arcs
  rw [h1, h2] at hu hn hp
  congr 1 <;> funext x <;> [exact hu x; exact (hn x).1; exact (hn x).2; exact hp x]

/-! ### Correctness of augmentation -/

private theorem augPath_len_pos {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (P : AugPath G V A B f) : 0 < P.edgeIds.length := by
  by_contra h
  have h0 : P.edgeIds.length = 0 := by omega
  have h1 : P.nodes.length = 1 := by have := P.len_eq; omega
  obtain ⟨a, _, _, ha⟩ := P.start_in
  obtain ⟨b, _, _, hb⟩ := P.end_out
  cases hns : P.nodes with
  | nil => simp [hns] at h1
  | cons x xs =>
    rw [hns] at h1 ha hb
    cases xs with
    | nil =>
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha hb
      rw [ha] at hb; cases hb
    | cons _ _ => simp at h1

/-- Auxiliary: every node at index `i > 0` has an incoming arc in `P.arcs`, and every node at
index `i < P.edgeIds.length` has an outgoing arc in `P.arcs`. -/
private theorem augPath_in_out {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (P : AugPath G V A B f) {i : ℕ} (hi : i < P.nodes.length) :
    (0 < i → ∃ x e?, (x, P.nodes[i]'hi, e?) ∈ P.arcs) ∧
    (i < P.edgeIds.length → ∃ y e?, (P.nodes[i]'hi, y, e?) ∈ P.arcs) := by
  have hlen := P.len_eq
  refine ⟨fun hpos => ?_, fun hlt => ?_⟩
  · refine ⟨P.nodes[i - 1]'(by omega), P.edgeIds[i - 1]'(by omega), ?_⟩
    rw [P.mem_arcs_iff]
    refine ⟨⟨i - 1, by omega⟩, rfl, ?_, rfl⟩
    congr 1; simp; omega
  · refine ⟨P.nodes[i + 1]'(by omega), P.edgeIds[i]'hlt, ?_⟩
    rw [P.mem_arcs_iff]
    exact ⟨⟨i, hlt⟩, rfl, rfl, rfl⟩

/-- **Augmentation preserves validity**: augmenting a unit vertex flow `f` along a simple
augmenting path `P` produces a valid unit vertex flow. -/
theorem augment_isUnitFlow {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) (P : AugPath G V A B f) :
    IsUnitFlow G V A B (augment P) := by
  classical
  have hlen := P.len_eq
  have hpos := augPath_len_pos P
  have huniqOut : ∀ u v₁ v₂ e₁ e₂, (.outNode u, .inNode v₁, some e₁) ∈ P.arcs →
      (.outNode u, .inNode v₂, some e₂) ∈ P.arcs → v₁ = v₂ ∧ e₁ = e₂ := by
    intro u v₁ v₂ e₁ e₂ h1 h2
    obtain ⟨hv, he⟩ := P.out_unique h1 h2
    exact ⟨SplitNode.inNode.inj hv, Option.some.inj he⟩
  have huniqIn : ∀ u₁ u₂ v e₁ e₂, (.outNode u₁, .inNode v, some e₁) ∈ P.arcs →
      (.outNode u₂, .inNode v, some e₂) ∈ P.arcs → u₁ = u₂ ∧ e₁ = e₂ := by
    intro u₁ u₂ v e₁ e₂ h1 h2
    obtain ⟨hu, he⟩ := P.in_unique h1 h2
    exact ⟨SplitNode.outNode.inj hu, Option.some.inj he⟩
  -- Key helpers for `augment P` fields:
  have hused : ∀ v, (augment P).used v =
      if ∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs then true
      else if ∃ e?, (.outNode v, .inNode v, e?) ∈ P.arcs then false
      else f.used v := fun v => by
    simp only [augment, addForward_used, removeBackward_used]
  have hfwd_ne_bwd_vert : ∀ v e₁ e₂,
      (.inNode v, .outNode v, e₁) ∈ P.arcs → (.outNode v, .inNode v, e₂) ∈ P.arcs → False := by
    intro v e₁ e₂ h1 h2
    have s1 := P.step_of_mem_arcs h1
    have s2 := P.step_of_mem_arcs h2
    cases s1 with
    | fwdVert _ hu1 =>
      cases s2 with
      | bwdVert hu2 => simp [hu1] at hu2
      | fwdEdge _ _ _ _ hne _ _ => exact hne rfl
    | bwdEdge hprev => exact hf.nextV_ne _ _ ((hf.nextV_prevV _ _).mpr hprev) rfl
  -- Helper: what incoming / outgoing arcs can `outNode u` have?
  have hout_in : ∀ {x u e?}, (x, .outNode u, e?) ∈ P.arcs →
      (x = .inNode u ∧ e? = none ∧ f.used u = false ∧ u ∈ V) ∨
      (∃ w, x = .inNode w ∧ e? = none ∧ w ≠ u ∧ f.nextV u = some w ∧ f.used u = true) := by
    intro x u e? hm
    have hs := P.step_of_mem_arcs hm
    cases hs with
    | fwdVert hV hu => exact Or.inl ⟨rfl, rfl, hu, hV⟩
    | bwdEdge hprev =>
      have hnv := (hf.nextV_prevV _ _).mpr hprev
      exact Or.inr ⟨_, rfl, rfl, (hf.nextV_ne _ _ hnv).symm, hnv, (hf.used_of_nextV hnv).1⟩
  have hout_out : ∀ {u y e?}, (.outNode u, y, e?) ∈ P.arcs →
      (y = .inNode u ∧ e? = none ∧ f.used u = true) ∨
      (∃ v e, y = .inNode v ∧ e? = some e ∧ u ≠ v ∧ u ∈ V ∧ v ∈ V ∧ u ∉ B ∧ v ∉ A ∧
        ∃ he : e < G.m, Joins (G.edge ⟨e, he⟩) u v) := by
    intro u y e? hm
    have hs := P.step_of_mem_arcs hm
    cases hs with
    | bwdVert hu => exact Or.inl ⟨rfl, rfl, hu⟩
    | fwdEdge huV hvV huB hvA hne he hj =>
      exact Or.inr ⟨_, _, rfl, rfl, hne, huV, hvV, huB, hvA, he, hj⟩
  -- Helper: what incoming / outgoing arcs can `inNode v` have?
  have hin_in : ∀ {x v e?}, (x, .inNode v, e?) ∈ P.arcs →
      (x = .outNode v ∧ e? = none ∧ f.used v = true) ∨
      (∃ u e, x = .outNode u ∧ e? = some e ∧ u ≠ v ∧ u ∈ V ∧ v ∈ V ∧ u ∉ B ∧ v ∉ A ∧
        ∃ he : e < G.m, Joins (G.edge ⟨e, he⟩) u v) := by
    intro x v e? hm
    have hs := P.step_of_mem_arcs hm
    cases hs with
    | bwdVert hu => exact Or.inl ⟨rfl, rfl, hu⟩
    | fwdEdge huV hvV huB hvA hne he hj =>
      exact Or.inr ⟨_, _, rfl, rfl, hne, huV, hvV, huB, hvA, he, hj⟩
  have hin_out : ∀ {v y e?}, (.inNode v, y, e?) ∈ P.arcs →
      (y = .outNode v ∧ e? = none ∧ f.used v = false ∧ v ∈ V) ∨
      (∃ u, y = .outNode u ∧ e? = none ∧ u ≠ v ∧ f.prevV v = some u ∧ f.used v = true) := by
    intro v y e? hm
    have hs := P.step_of_mem_arcs hm
    cases hs with
    | fwdVert hV hu => exact Or.inl ⟨rfl, rfl, hu, hV⟩
    | bwdEdge hprev =>
      have hnv := (hf.nextV_prevV _ _).mpr hprev
      exact Or.inr ⟨_, rfl, rfl, hf.nextV_ne _ _ hnv, hprev, (hf.used_of_nextV hnv).2⟩
  -- `outNode u` is never `P.nodes[0]` (which is an `inNode`), and `inNode v` is never `P.nodes[L]`.
  have hhead : ∃ a, a ∈ V ∧ a ∈ A ∧ P.nodes[0]'(by omega) = .inNode a := by
    obtain ⟨a, haV, haA, ha⟩ := P.start_in
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    exact ⟨a, haV, haA, Option.some.inj ha⟩
  have hlast : ∃ b, b ∈ V ∧ b ∈ B ∧ P.nodes[P.edgeIds.length]'(by omega) = .outNode b := by
    obtain ⟨b, hbV, hbB, hb⟩ := P.end_out
    rw [List.getLast?_eq_getElem?, show P.nodes.length - 1 = P.edgeIds.length by omega,
      List.getElem?_eq_getElem (by omega)] at hb
    exact ⟨b, hbV, hbB, Option.some.inj hb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. `used_mem_V`
  · intro v hv
    rw [hused] at hv
    by_cases h1 : ∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs
    · obtain ⟨e?, hm⟩ := h1
      exact (P.step_of_mem_arcs hm).vertices_mem_V hf |>.1
    · by_cases h2 : ∃ e?, (.outNode v, .inNode v, e?) ∈ P.arcs
      · simp [h1, h2] at hv
      · simp only [h1, h2, ↓reduceIte] at hv
        exact hf.used_mem_V v hv
  -- 2. `nextV_some_iff`
  · intro u
    have hadd := addForward_nextV_of_unique (removeBackward f P.arcs) P.arcs huniqOut u
    by_cases hmem : SplitNode.outNode u ∈ P.nodes
    · obtain ⟨i, hi, hui⟩ := List.getElem_of_mem hmem
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with rfl | h; · obtain ⟨a, _, _, ha⟩ := hhead; rw [ha] at hui; cases hui
        · exact h
      obtain ⟨x, e_in, hxin⟩ := (augPath_in_out P hi).1 hi0
      rw [hui] at hxin
      by_cases hil : i = P.edgeIds.length
      · -- `outNode u` is the last node, so `u ∈ B`
        obtain ⟨b, _, hbB, hb⟩ := hlast
        have hub : u = b := SplitNode.outNode.inj (hui.symm.trans (hil ▸ hb))
        subst hub
        -- No outgoing arc from `outNode u` in `P.arcs`
        have hnoOut : ∀ y e?, (.outNode u, y, e?) ∉ P.arcs := by
          intro y e? hm
          obtain ⟨j, hj1, -, -⟩ := P.mem_arcs_iff.mp hm
          have hnd := List.nodup_iff_injective_getElem.mp P.nodup
          have heq : j.1 = i :=
            congrArg Fin.val (hnd (a₁ := ⟨j.1, by omega⟩) (a₂ := ⟨i, hi⟩) (hj1.trans hui.symm))
          have hj2 := j.2
          omega
        have hnone : ∀ v e, u ≠ v → (.outNode u, .inNode v, some e) ∉ P.arcs :=
          fun v e _ hm => hnoOut _ _ hm
        have h1 := (hadd.2 hnone).1
        rw [removeBackward_nextV] at h1
        have hfnext : f.nextV u = none := hf.nextV_eq_none_of_mem_B hbB
        simp [augment, h1, hfnext, hbB]
      · -- `outNode u` is interior (`0 < i < P.edgeIds.length`), so it has both incoming and outgoing arcs.
        obtain ⟨y, e_out, hyout⟩ := (augPath_in_out P hi).2 (by omega)
        rw [hui] at hyout
        rcases hout_in hxin with ⟨rfl, rfl, hfu, huV⟩ | ⟨w, rfl, rfl, hwu, hfn, hfu⟩
        · -- incoming is `fwdVert` (`f.used u = false`)
          rcases hout_out hyout with ⟨rfl, rfl, hfu2⟩ | ⟨v, e, rfl, rfl, huv, _, _, huB, _, _, _⟩
          · simp [hfu] at hfu2
          · have h1 : (augment P).nextV u = some v := (hadd.1 v e huv hyout).1
            have hu' : (augment P).used u = true := by
              have hex : ∃ e?, (.inNode u, .outNode u, e?) ∈ P.arcs := ⟨none, hxin⟩
              rw [hused]; simp [hex]
            rw [h1, hu']; simp [huB]
        · -- incoming is `bwdEdge` (`f.used u = true`)
          rcases hout_out hyout with ⟨rfl, rfl, _⟩ | ⟨v, e, rfl, rfl, huv, _, _, huB, _, _, _⟩
          · -- outgoing is `bwdVert`: both `nextV` and `used` cleared
            have hnone : ∀ v e, u ≠ v → (.outNode u, .inNode v, some e) ∉ P.arcs := by
              intro v e hne hm
              have := (P.out_unique hyout hm).1
              cases this; exact hne rfl
            have h1 : (augment P).nextV u = (removeBackward f P.arcs).nextV u := (hadd.2 hnone).1
            have hex1 : ∃ v e?, v ≠ u ∧ (.inNode v, .outNode u, e?) ∈ P.arcs := ⟨w, none, hwu, hxin⟩
            rw [removeBackward_nextV] at h1
            simp only [hex1, ↓reduceIte] at h1
            have hnofwd : ¬ ∃ e?, (.inNode u, .outNode u, e?) ∈ P.arcs := by
              rintro ⟨e?, hm⟩; exact hfwd_ne_bwd_vert u e? none hm hyout
            have hexbwd : ∃ e?, (.outNode u, .inNode u, e?) ∈ P.arcs := ⟨none, hyout⟩
            have hu' : (augment P).used u = false := by
              rw [hused]; simp [hnofwd, hexbwd]
            rw [h1, hu']; simp
          · -- outgoing is `fwdEdge`: `nextV` set to `some v`, `used` stays `true`
            have h1 : (augment P).nextV u = some v := (hadd.1 v e huv hyout).1
            have hnobwd : ¬ ∃ e?, (.outNode u, .inNode u, e?) ∈ P.arcs := by
              rintro ⟨e?, hm⟩
              have := (P.out_unique hyout hm).1
              exact huv (SplitNode.inNode.inj this).symm
            have hu' : (augment P).used u = true := by
              rw [hused]
              by_cases h1' : ∃ e?, (.inNode u, .outNode u, e?) ∈ P.arcs
              · simp [h1']
              · simp [h1', hnobwd, hfu]
            rw [h1, hu']; simp [huB]
    · -- `outNode u ∉ P.nodes`: no arc in `P.arcs` mentions `outNode u`.
      have hnoIn : ∀ x e?, (x, .outNode u, e?) ∉ P.arcs := by
        intro x e? hm
        obtain ⟨j, -, hj2, -⟩ := P.mem_arcs_iff.mp hm
        exact hmem (hj2 ▸ List.getElem_mem _)
      have hnoOut : ∀ y e?, (.outNode u, y, e?) ∉ P.arcs := by
        intro y e? hm
        obtain ⟨j, hj1, -, -⟩ := P.mem_arcs_iff.mp hm
        exact hmem (hj1 ▸ List.getElem_mem _)
      have h1 := (hadd.2 (fun v e _ hm => hnoOut _ _ hm)).1
      have hnb : ¬ ∃ v e?, v ≠ u ∧ (.inNode v, .outNode u, e?) ∈ P.arcs := by
        rintro ⟨v, e?, _, hm⟩; exact hnoIn _ _ hm
      rw [removeBackward_nextV] at h1; simp only [hnb, ↓reduceIte] at h1
      have hu' : (augment P).used u = f.used u := by
        have h1' : ¬ ∃ e?, (.inNode u, .outNode u, e?) ∈ P.arcs := by rintro ⟨e?, hm⟩; exact hnoIn _ _ hm
        have h2' : ¬ ∃ e?, (.outNode u, .inNode u, e?) ∈ P.arcs := by rintro ⟨e?, hm⟩; exact hnoOut _ _ hm
        rw [hused]; simp [h1', h2']
      rw [show (augment P).nextV u = f.nextV u from h1, hu']
      exact hf.nextV_some_iff u
  -- 3. `prevV_some_iff`
  · intro v
    have hadd := addForward_prevV_of_unique (removeBackward f P.arcs) P.arcs huniqIn v
    by_cases hmem : SplitNode.inNode v ∈ P.nodes
    · obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hmem
      have hil : i < P.edgeIds.length := by
        by_contra h
        have hieq : i = P.edgeIds.length := by omega
        obtain ⟨b, _, _, hb⟩ := hlast
        have hget_eq : P.nodes[i]'hi = P.nodes[P.edgeIds.length]'(by omega) := by congr 1
        rw [hget_eq, hb] at hvi; cases hvi
      obtain ⟨y, e_out, hyout⟩ := (augPath_in_out P hi).2 hil
      rw [hvi] at hyout
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · -- `inNode v` is `P.nodes[0]`, so `v ∈ A`
        obtain ⟨a, _, haA, ha⟩ := hhead
        have hva : v = a := SplitNode.inNode.inj (hvi.symm.trans ha)
        subst hva
        have hnoIn : ∀ x e?, (x, .inNode v, e?) ∉ P.arcs := by
          intro x e? hm
          obtain ⟨j, -, hj2, -⟩ := P.mem_arcs_iff.mp hm
          have hnd := List.nodup_iff_injective_getElem.mp P.nodup
          have heq : j.1 + 1 = 0 :=
            congrArg Fin.val (hnd (a₁ := ⟨j.1 + 1, by omega⟩) (a₂ := ⟨0, hi⟩) (hj2.trans hvi.symm))
          omega
        have h1 := hadd.2 (fun u e _ hm => hnoIn _ _ hm)
        rw [removeBackward_prevV] at h1
        have hfprev : f.prevV v = none := hf.prevV_eq_none_of_mem_A haA
        simp [augment, h1, hfprev, haA]
      · -- `inNode v` is interior (`0 < i < P.edgeIds.length`)
        obtain ⟨x, e_in, hxin⟩ := (augPath_in_out P hi).1 hi0
        rw [hvi] at hxin
        rcases hin_in hxin with ⟨rfl, rfl, hfu⟩ | ⟨u, e, rfl, rfl, huv, _, _, _, hvA, _, _⟩
        · -- incoming is `bwdVert` (`f.used v = true`)
          rcases hin_out hyout with ⟨rfl, rfl, hfu2, _⟩ | ⟨u, rfl, rfl, huv, hfp, _⟩
          · simp [hfu] at hfu2
          · have hnone : ∀ u' e', u' ≠ v → (.outNode u', .inNode v, some e') ∉ P.arcs := by
              intro u' e' hne hm
              have := (P.in_unique hxin hm).1
              exact hne (SplitNode.outNode.inj this).symm
            have h1 : (augment P).prevV v = (removeBackward f P.arcs).prevV v := hadd.2 hnone
            have hex1 : ∃ u' e?, u' ≠ v ∧ (.inNode v, .outNode u', e?) ∈ P.arcs := ⟨u, none, huv, hyout⟩
            rw [removeBackward_prevV] at h1; simp only [hex1, ↓reduceIte] at h1
            have hnofwd : ¬ ∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs := by
              rintro ⟨e?, hm⟩; exact hfwd_ne_bwd_vert v e? none hm hxin
            have hexbwd : ∃ e?, (.outNode v, .inNode v, e?) ∈ P.arcs := ⟨none, hxin⟩
            have hv' : (augment P).used v = false := by
              rw [hused]; simp [hnofwd, hexbwd]
            rw [h1, hv']; simp
        · -- incoming is `fwdEdge` (`v ∉ A`)
          rcases hin_out hyout with ⟨rfl, rfl, hfu, _⟩ | ⟨w, rfl, rfl, hwv, hfp, hfu⟩
          · have h1 : (augment P).prevV v = some u := hadd.1 u e huv hxin
            have hexfwd : ∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs := ⟨none, hyout⟩
            have hv' : (augment P).used v = true := by
              rw [hused]; simp [hexfwd]
            rw [h1, hv']; simp [hvA]
          · have h1 : (augment P).prevV v = some u := hadd.1 u e huv hxin
            have hnobwd : ¬ ∃ e?, (.outNode v, .inNode v, e?) ∈ P.arcs := by
              rintro ⟨e?, hm⟩
              have := (P.in_unique hxin hm).1
              exact huv (SplitNode.outNode.inj this)
            have hv' : (augment P).used v = true := by
              rw [hused]
              by_cases h1' : ∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs
              · simp [h1']
              · simp [h1', hnobwd, hfu]
            rw [h1, hv']; simp [hvA]
    · -- `inNode v ∉ P.nodes`
      have hnoIn : ∀ x e?, (x, .inNode v, e?) ∉ P.arcs := by
        intro x e? hm
        obtain ⟨j, -, hj2, -⟩ := P.mem_arcs_iff.mp hm
        exact hmem (hj2 ▸ List.getElem_mem _)
      have hnoOut : ∀ y e?, (.inNode v, y, e?) ∉ P.arcs := by
        intro y e? hm
        obtain ⟨j, hj1, -, -⟩ := P.mem_arcs_iff.mp hm
        exact hmem (hj1 ▸ List.getElem_mem _)
      have h1 := hadd.2 (fun u e _ hm => hnoIn _ _ hm)
      have hnb : ¬ ∃ u e?, u ≠ v ∧ (.inNode v, .outNode u, e?) ∈ P.arcs := by
        rintro ⟨u, e?, _, hm⟩; exact hnoOut _ _ hm
      rw [removeBackward_prevV] at h1; simp only [hnb, ↓reduceIte] at h1
      have hv' : (augment P).used v = f.used v := by
        have h1' : ¬ ∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs := by rintro ⟨e?, hm⟩; exact hnoOut _ _ hm
        have h2' : ¬ ∃ e?, (.outNode v, .inNode v, e?) ∈ P.arcs := by rintro ⟨e?, hm⟩; exact hnoIn _ _ hm
        rw [hused]; simp [h1', h2']
      rw [show (augment P).prevV v = f.prevV v from h1, hv']
      exact hf.prevV_some_iff v
  -- 4. `nextV_prevV`
  · intro u v
    have haddN := addForward_nextV_of_unique (removeBackward f P.arcs) P.arcs huniqOut u
    have haddP := addForward_prevV_of_unique (removeBackward f P.arcs) P.arcs huniqIn v
    constructor
    · intro hn
      by_cases hfwd : ∃ w e, u ≠ w ∧ (.outNode u, .inNode w, some e) ∈ P.arcs
      · obtain ⟨w, e, huw, hm⟩ := hfwd
        have hwv : w = v := Option.some.inj ((haddN.1 w e huw hm).1.symm.trans hn)
        subst hwv
        exact haddP.1 u e huw hm
      · push Not at hfwd
        have h1 : (augment P).nextV u = (removeBackward f P.arcs).nextV u := (haddN.2 hfwd).1
        rw [removeBackward_nextV] at h1
        split_ifs at h1 with hbwd
        · rw [h1] at hn; cases hn
        · rw [h1] at hn
          have hfp : f.prevV v = some u := (hf.nextV_prevV u v).mp hn
          have hfu : f.used v = true := (hf.used_of_nextV hn).2
          -- Could `inNode v` have any outgoing backward edge arc? Only `inNode v → outNode u`!
          have hnoBwdV : ¬ ∃ u' e?, u' ≠ v ∧ (.inNode v, .outNode u', e?) ∈ P.arcs := by
            rintro ⟨u', e?, hne, hm⟩
            rcases hin_out hm with ⟨h1, _, _, _⟩ | ⟨u'', h1, _, _, hfp', _⟩
            · exact hne (SplitNode.outNode.inj h1)
            · have hu1 : u' = u'' := SplitNode.outNode.inj h1
              have hu2 : u'' = u := Option.some.inj (hfp'.symm.trans hfp)
              subst hu1; subst hu2
              exact hbwd ⟨v, e?, hne.symm, hm⟩
          -- Could `inNode v` have any incoming forward edge arc?
          -- If so, `inNode v` is interior (not last since `inNode`), so it has an outgoing arc,
          -- which must be `bwdEdge` (since `f.used v = true`), contradicting `hnoBwdV`!
          have hnoFwdV : ∀ u' e', u' ≠ v → (.outNode u', .inNode v, some e') ∉ P.arcs := by
            intro u' e' _ hm
            obtain ⟨j, -, hj2, -⟩ := P.mem_arcs_iff.mp hm
            have hjlt : j.1 + 1 < P.edgeIds.length := by
              by_contra hge
              have hjeq : j.1 + 1 = P.edgeIds.length := by omega
              obtain ⟨b, _, _, hb⟩ := hlast
              have hget_eq : P.nodes[j.1 + 1]'(by omega) = P.nodes[P.edgeIds.length]'(by omega) := by congr 1
              rw [hget_eq, hb] at hj2; cases hj2
            obtain ⟨y, e_out, hyout⟩ := (augPath_in_out P (by omega : j.1 + 1 < P.nodes.length)).2 hjlt
            rw [hj2] at hyout
            rcases hin_out hyout with ⟨_, _, hfu2, _⟩ | ⟨u'', rfl, rfl, hne', _, _⟩
            · simp [hfu] at hfu2
            · exact hnoBwdV ⟨u'', none, hne', hyout⟩
          rw [show (augment P).prevV v = (removeBackward f P.arcs).prevV v from haddP.2 hnoFwdV,
            removeBackward_prevV]
          simp only [hnoBwdV, ↓reduceIte, hfp]
    · intro hp
      by_cases hfwd : ∃ w e, w ≠ v ∧ (.outNode w, .inNode v, some e) ∈ P.arcs
      · obtain ⟨w, e, hwv, hm⟩ := hfwd
        have hwu : w = u := Option.some.inj ((haddP.1 w e hwv hm).symm.trans hp)
        subst hwu
        exact (haddN.1 v e hwv hm).1
      · push Not at hfwd
        have h1 : (augment P).prevV v = (removeBackward f P.arcs).prevV v := haddP.2 hfwd
        rw [removeBackward_prevV] at h1
        split_ifs at h1 with hbwd
        · rw [h1] at hp; cases hp
        · rw [h1] at hp
          have hfn : f.nextV u = some v := (hf.nextV_prevV u v).mpr hp
          have hfu : f.used u = true := (hf.used_of_nextV hfn).1
          have hnoBwdU : ¬ ∃ v' e?, v' ≠ u ∧ (.inNode v', .outNode u, e?) ∈ P.arcs := by
            rintro ⟨v', e?, hne, hm⟩
            rcases hout_in hm with ⟨h1, _, _, _⟩ | ⟨v'', h1, _, _, hfn', _⟩
            · exact hne (SplitNode.inNode.inj h1)
            · have hv1 : v' = v'' := SplitNode.inNode.inj h1
              have hv2 : v'' = v := Option.some.inj (hfn'.symm.trans hfn)
              subst hv1; subst hv2
              exact hbwd ⟨u, e?, hne.symm, hm⟩
          have hnoFwdU : ∀ v' e', u ≠ v' → (.outNode u, .inNode v', some e') ∉ P.arcs := by
            intro v' e' _ hm
            obtain ⟨j, hj1, -, -⟩ := P.mem_arcs_iff.mp hm
            have hj0 : 0 < j.1 := by
              rcases Nat.eq_zero_or_pos j.1 with hjz | h
              · obtain ⟨a, _, _, ha⟩ := hhead
                have hget_eq : P.nodes[j.1]'(by omega) = P.nodes[0]'(by omega) := by congr 1
                rw [hget_eq, ha] at hj1; cases hj1
              · exact h
            obtain ⟨x, e_in, hxin⟩ := (augPath_in_out P (by omega : j.1 < P.nodes.length)).1 hj0
            rw [hj1] at hxin
            rcases hout_in hxin with ⟨_, _, hfu2, _⟩ | ⟨v'', rfl, rfl, hne', _, _⟩
            · simp [hfu] at hfu2
            · exact hnoBwdU ⟨v'', none, hne', hxin⟩
          rw [show (augment P).nextV u = (removeBackward f P.arcs).nextV u from (haddN.2 hnoFwdU).1,
            removeBackward_nextV]
          simp only [hnoBwdU, ↓reduceIte, hfn]
  -- 5. `nextV_ne`
  · intro u v hn
    have haddN := addForward_nextV_of_unique (removeBackward f P.arcs) P.arcs huniqOut u
    by_cases hfwd : ∃ w e, u ≠ w ∧ (.outNode u, .inNode w, some e) ∈ P.arcs
    · obtain ⟨w, e, huw, hm⟩ := hfwd
      have hwv : w = v := Option.some.inj ((haddN.1 w e huw hm).1.symm.trans hn)
      exact hwv ▸ huw
    · push Not at hfwd
      have h1 : (augment P).nextV u = (removeBackward f P.arcs).nextV u := (haddN.2 hfwd).1
      rw [removeBackward_nextV] at h1
      split_ifs at h1 with hbwd
      · rw [h1] at hn; cases hn
      · rw [h1] at hn; exact hf.nextV_ne u v hn
  -- 6. `nextE_valid`
  · intro u v hn
    have haddN := addForward_nextV_of_unique (removeBackward f P.arcs) P.arcs huniqOut u
    by_cases hfwd : ∃ w e, u ≠ w ∧ (.outNode u, .inNode w, some e) ∈ P.arcs
    · obtain ⟨w, e, huw, hm⟩ := hfwd
      obtain ⟨hn', he'⟩ := haddN.1 w e huw hm
      have hwv : w = v := Option.some.inj (hn'.symm.trans hn)
      subst hwv
      rw [show (augment P).nextE u = e from he']
      rcases hout_out hm with ⟨_, hcontra, _⟩ | ⟨v', e', hv', heq, _, _, _, _, _, he, hj⟩
      · cases hcontra
      · have := SplitNode.inNode.inj hv'; subst this
        have := Option.some.inj heq; subst this
        exact ⟨he, hj⟩
    · push Not at hfwd
      obtain ⟨h1, h2⟩ := haddN.2 hfwd
      change (augment P).nextV u = (removeBackward f P.arcs).nextV u at h1
      rw [removeBackward_nextV] at h1
      rw [removeBackward_nextE] at h2
      split_ifs at h1 with hbwd
      · rw [h1] at hn; cases hn
      · rw [h1] at hn
        rw [show (augment P).nextE u = f.nextE u from h2]
        exact hf.nextE_valid u v hn

/-- **Augmentation increases the flow value by one**: for any valid unit flow `f` and augmenting
path `P`, `flowVal n A (augment P) = flowVal n A f + 1`. -/
theorem augment_flowVal {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) {n : ℕ} (hV : ∀ v ∈ V, v < n) (P : AugPath G V A B f) :
    flowVal n A (augment P) = flowVal n A f + 1 := by
  classical
  have hlen := P.len_eq
  have hpos := augPath_len_pos P
  obtain ⟨a, haV, haA, ha⟩ := P.start_in
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
  have ha0 : P.nodes[0]'(by omega) = .inNode a := Option.some.inj ha
  obtain ⟨b, _, _, hb⟩ := P.end_out
  rw [List.getLast?_eq_getElem?, show P.nodes.length - 1 = P.edgeIds.length by omega,
    List.getElem?_eq_getElem (by omega)] at hb
  have hbL : P.nodes[P.edgeIds.length]'(by omega) = .outNode b := Option.some.inj hb
  -- First arc leaves `inNode a`; since `a ∈ A`, it must be `fwdVert: inNode a → outNode a`.
  have hstep0 : ResStep G V A B f (.inNode a) (P.nodes[1]'(by omega)) (P.edgeIds[0]'hpos) :=
    ha0 ▸ P.steps ⟨0, hpos⟩
  have hfa : f.used a = false ∧ P.nodes[1]'(by omega) = .outNode a ∧ P.edgeIds[0]'hpos = none := by
    generalize hy : P.nodes[1]'(by omega) = y at hstep0 ⊢
    generalize he : P.edgeIds[0]'hpos = e? at hstep0 ⊢
    cases hstep0 with
    | fwdVert _ hu => exact ⟨hu, rfl, rfl⟩
    | bwdEdge hprev => exact absurd haA (hf.not_mem_A_of_prevV hprev)
  have harc0 : (.inNode a, .outNode a, none) ∈ P.arcs := by
    rw [P.mem_arcs_iff]
    exact ⟨⟨0, hpos⟩, ha0, hfa.2.1, hfa.2.2⟩
  -- For any `v ∈ A`, `inNode v` can only be `P.nodes[0]` (i.e., `v = a`).
  have hnoInA : ∀ v ∈ A, ∀ i (hi : i < P.nodes.length), P.nodes[i]'hi = .inNode v → i = 0 := by
    intro v hvA i hi hvi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rfl
    · have hil : i < P.edgeIds.length := by
        by_contra hge
        have hieq : i = P.edgeIds.length := by omega
        have hget_eq : P.nodes[i]'hi = P.nodes[P.edgeIds.length]'(by omega) := by congr 1
        rw [hget_eq, hbL] at hvi; cases hvi
      obtain ⟨x, e_in, hxin⟩ := (augPath_in_out P hi).1 hi0
      rw [hvi] at hxin
      have hfu : f.used v = true := by
        cases P.step_of_mem_arcs hxin with
        | bwdVert hu => exact hu
        | fwdEdge _ _ _ hnotA _ _ _ => exact absurd hvA hnotA
      obtain ⟨y, e_out, hyout⟩ := (augPath_in_out P hi).2 hil
      rw [hvi] at hyout
      cases P.step_of_mem_arcs hyout with
      | fwdVert _ hfu2 => simp [hfu] at hfu2
      | bwdEdge hprev => exact absurd hvA (hf.not_mem_A_of_prevV hprev)
  -- Therefore, for every `v ∈ A`, `(augment P).used v = true ↔ v = a ∨ f.used v = true`.
  have husedA : ∀ v ∈ A, (augment P).used v = true ↔ v = a ∨ f.used v = true := by
    intro v hvA
    simp only [augment, addForward_used, removeBackward_used]
    by_cases hva : v = a
    · subst hva
      have hex : ∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs := ⟨none, harc0⟩
      simp [hex]
    · have hnoFwd : ¬ ∃ e?, (.inNode v, .outNode v, e?) ∈ P.arcs := by
        rintro ⟨e?, hm⟩
        obtain ⟨j, hj1, -, -⟩ := P.mem_arcs_iff.mp hm
        have hj0 := hnoInA v hvA j.1 (by omega) hj1
        have hget_eq : P.nodes[j.1]'(by omega) = P.nodes[0]'(by omega) := by congr 1
        rw [hget_eq, ha0] at hj1
        exact hva (SplitNode.inNode.inj hj1.symm)
      have hnoBwd : ¬ ∃ e?, (.outNode v, .inNode v, e?) ∈ P.arcs := by
        rintro ⟨e?, hm⟩
        obtain ⟨j, -, hj2, -⟩ := P.mem_arcs_iff.mp hm
        have hj0 := hnoInA v hvA (j.1 + 1) (by omega) hj2
        omega
      simp [hnoFwd, hnoBwd, hva]
  -- Now compare cardinalities via `toFinset`!
  have hcard1 : flowVal n A (augment P) = (flowStarts n A (augment P)).toFinset.card :=
    (List.toFinset_card_of_nodup (flowStarts_nodup n A (augment P))).symm
  have hcard2 : flowVal n A f = (flowStarts n A f).toFinset.card :=
    (List.toFinset_card_of_nodup (flowStarts_nodup n A f)).symm
  have hset : (flowStarts n A (augment P)).toFinset = insert a (flowStarts n A f).toFinset := by
    ext v
    simp only [List.mem_toFinset, mem_flowStarts, Finset.mem_insert]
    constructor
    · rintro ⟨hv, hu, hvA⟩
      rcases (husedA v hvA).mp hu with rfl | hfu
      · exact Or.inl rfl
      · exact Or.inr ⟨hv, hfu, hvA⟩
    · rintro (hva | ⟨hv, hfu, hvA⟩)
      · subst hva; exact ⟨hV v haV, (husedA v haA).mpr (Or.inl rfl), haA⟩
      · exact ⟨hv, (husedA v hvA).mpr (Or.inr hfu), hvA⟩
  have hanot : a ∉ (flowStarts n A f).toFinset := by
    simp only [List.mem_toFinset, mem_flowStarts, not_and]
    intro _ hu; simp [hfa.1] at hu
  rw [hcard1, hcard2, hset, Finset.card_insert_of_notMem hanot]

/-! ## Residual reachability and the minimum separator -/

/-- Reachability in the residual graph of `f` from `{inNode v | v ∈ V ∩ A}`. -/
inductive ResReach (G : Graph) (V A B : Set ℕ) (f : FlowState) : SplitNode → Prop
  | start {v : ℕ} (hV : v ∈ V) (hA : v ∈ A) : ResReach G V A B f (.inNode v)
  | step {x y : SplitNode} {e? : Option ℕ} :
      ResReach G V A B f x → ResStep G V A B f x y e? → ResReach G V A B f y

/-- A predicate `R` on split nodes is residual-closed with no sink reachable when it contains
`{inNode v | v ∈ V ∩ A}`, is closed under `ResStep`, and avoids `{outNode b | b ∈ V ∩ B}`. -/
structure IsClosedNoSink (G : Graph) (V A B : Set ℕ) (f : FlowState) (R : SplitNode → Prop) : Prop where
  start : ∀ v, v ∈ V → v ∈ A → R (.inNode v)
  closed : ∀ x y e?, R x → ResStep G V A B f x y e? → R y
  noSink : ∀ b, b ∈ V → b ∈ B → ¬ R (.outNode b)

/-- The vertex cut associated with a residual-closed set `R`: vertices `v ∈ V` whose in-copy is in
`R` and whose out-copy is not in `R`. -/
def cutOfClosed (V : Set ℕ) (R : SplitNode → Prop) : Set ℕ :=
  {v | v ∈ V ∧ R (.inNode v) ∧ ¬ R (.outNode v)}

/-- **Every closed no-sink set yields an `A–B` separator in `G[V]`.** -/
theorem cutOfClosed_isABSeparator {G : Graph} {V A B : Set ℕ} {f : FlowState} {R : SplitNode → Prop}
    (hR : IsClosedNoSink G V A B f R) :
    IsABSeparator G V A B (cutOfClosed V R) := by
  refine ⟨fun _ hv => hv.1, fun P hP => ?_⟩
  rcases hP with ⟨⟨hne, hnd, hlen, hPV, hPE⟩, hA, hB, honlyA, honlyB⟩
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hne
  -- Suppose for contradiction that no vertex of `P` lies in `cutOfClosed V R`.
  by_contra hnone
  push Not at hnone
  -- Prove by induction on `i < P.verts.length` that `R (.outNode P.verts[i])`.
  have hall : ∀ i (hi : i < P.verts.length), R (.outNode (P.verts[i]'hi)) := by
    intro i hi
    induction i with
    | zero =>
      have h0A : P.verts[0]'hi ∈ A := by rwa [← path_first_eq_getElem hne]
      have h0V : P.verts[0]'hi ∈ V := hPV _ (List.getElem_mem hi)
      have hin : R (.inNode (P.verts[0]'hi)) := hR.start _ h0V h0A
      by_contra hout
      exact hnone _ (List.getElem_mem hi) ⟨h0V, hin, hout⟩
    | succ i ih =>
      have hout_prev : R (.outNode (P.verts[i]'(by omega))) := ih (by omega)
      have hiE : i < P.edges.length := by omega
      obtain ⟨hm, _, hjoin⟩ := hPE ⟨i, hiE⟩
      have huV : P.verts[i]'(by omega) ∈ V := hPV _ (List.getElem_mem _)
      have hvV : P.verts[i + 1]'hi ∈ V := hPV _ (List.getElem_mem _)
      have hne_uv : P.verts[i]'(by omega) ≠ P.verts[i + 1]'hi := fun h => by
        have := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) h
        simp at this
      have huB : P.verts[i]'(by omega) ∉ B := fun h => by
        have hlast := honlyB _ (List.getElem_mem _) h
        rw [path_last_eq_getElem hne] at hlast
        have := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨P.verts.length - 1, by omega⟩) hlast
        simp at this; omega
      have hvA : P.verts[i + 1]'hi ∉ A := fun h => by
        have hfirst := honlyA _ (List.getElem_mem _) h
        rw [path_first_eq_getElem hne] at hfirst
        have := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨0, hpos⟩) hfirst
        simp at this
      have hgv0 : P.verts.getD i 0 = P.verts[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < P.verts.length)]
      have hgv1 : P.verts.getD (i + 1) 0 = P.verts[i + 1]'hi := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hgv0, hgv1] at hjoin
      have hstep : ResStep G V A B f (.outNode (P.verts[i]'(by omega)))
          (.inNode (P.verts[i + 1]'hi)) (some (P.edges[i]'hiE)) :=
        ResStep.fwdEdge huV hvV huB hvA hne_uv hm hjoin
      have hin : R (.inNode (P.verts[i + 1]'hi)) := hR.closed _ _ _ hout_prev hstep
      by_contra hout
      exact hnone _ (List.getElem_mem hi) ⟨hvV, hin, hout⟩
  have hlast_out := hall (P.verts.length - 1) (by omega)
  have hlastV : P.verts[P.verts.length - 1]'(by omega) ∈ V := hPV _ (List.getElem_mem _)
  have hlastB : P.verts[P.verts.length - 1]'(by omega) ∈ B := by
    rwa [← path_last_eq_getElem hne]
  exact hR.noSink _ hlastV hlastB hlast_out

/-! ### Exact size of `cutOfClosed` -/

private theorem closed_bwd_step {G : Graph} {V A B : Set ℕ} {f : FlowState} {R : SplitNode → Prop}
    (hf : IsUnitFlow G V A B f) (hR : IsClosedNoSink G V A B f R)
    {u v : ℕ} (h : f.prevV v = some u) (hv : R (.inNode v)) :
    R (.outNode u) ∧ R (.inNode u) := by
  have hout : R (.outNode u) := hR.closed _ _ _ hv (ResStep.bwdEdge h)
  have hu : f.used u = true := (hf.used_of_nextV ((hf.nextV_prevV u v).mpr h)).1
  exact ⟨hout, hR.closed _ _ _ hout (ResStep.bwdVert hu)⟩

private theorem closed_iterPrev {G : Graph} {V A B : Set ℕ} {f : FlowState} {R : SplitNode → Prop}
    (hf : IsUnitFlow G V A B f) (hR : IsClosedNoSink G V A B f R)
    {v u : ℕ} (hv : R (.inNode v)) :
    ∀ k, 0 < k → iterPrev f k v = some u → R (.outNode u) ∧ R (.inNode u) := by
  intro k hk
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    intro h
    simp only [iterPrev, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, hwu⟩ := h
    cases k with
    | zero =>
      simp only [iterPrev, Option.some.injEq] at hw; subst hw
      exact closed_bwd_step hf hR hwu hv
    | succ k =>
      have hwR := (ih (by omega) hw).2
      exact closed_bwd_step hf hR hwu hwR

private theorem iterPrev_to_iterNext {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) :
    ∀ k v u, iterPrev f k v = some u ↔ iterNext f k u = some v := by
  intro k
  induction k with
  | zero => intro v u; simp [iterPrev, iterNext, eq_comm]
  | succ k ih =>
    intro v u
    rw [iterNext_succ_eq]
    simp only [iterPrev, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨w, hw, hwu⟩
      have hnw : f.nextV u = some w := (hf.nextV_prevV u w).mpr hwu
      rw [hnw]
      exact (ih v w).mp hw
    · intro h
      cases hnu : f.nextV u with
      | none => rw [hnu] at h; cases h
      | some w =>
        rw [hnu] at h
        exact ⟨w, (ih v w).mpr h, (hf.nextV_prevV u w).mp hnu⟩

private theorem mem_cut_on_path {G : Graph} {V A B : Set ℕ} {f : FlowState} {R : SplitNode → Prop}
    (hf : IsUnitFlow G V A B f) (hR : IsClosedNoSink G V A B f R) {n : ℕ}
    (hV : ∀ v ∈ V, v < n) {v : ℕ} (hv : v ∈ cutOfClosed V R) :
    ∃ a ∈ flowStarts n A f, v ∈ (tracePath n f a).verts := by
  -- First, `v` must be used (otherwise `fwdVert` gives `R (.outNode v)`).
  have hvu : f.used v = true := by
    cases h : f.used v with
    | true => rfl
    | false => exact absurd (hR.closed _ _ _ hv.2.1 (ResStep.fwdVert hv.1 h)) hv.2.2
  -- Walk backwards via `iterPrev`: can never hit `v` again for `k > 0` (else `R (.outNode v)`).
  -- More generally, all `iterPrev f i v` that exist must be pairwise distinct!
  have hdist : ∀ i j x, iterPrev f i v = some x → iterPrev f j v = some x → i = j := by
    intro i j x hi hj
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi (Ne.symm hne) (by omega)
    -- Walk forward `i` steps from `x` gives `v`, and walking `j - i` steps backwards from `v` gives `v`!
    have h1 := (iterPrev_to_iterNext hf i v x).mp hi
    have h2 := (iterPrev_to_iterNext hf j v x).mp hj
    -- Show `iterPrev f (j - i) v = some v` by induction on `i`!
    have hloop : ∀ d a b, iterNext f d a = some b → ∀ m, iterNext f (d + m) a = some b →
        iterPrev f m b = some b := by
      intro d
      induction d with
      | zero =>
        intro a b h1 m h2
        simp only [iterNext, Option.some.injEq] at h1; subst h1
        rw [Nat.zero_add] at h2
        exact (iterPrev_to_iterNext hf m a a).mpr h2
      | succ d ih =>
        intro a b h1 m h2
        rw [iterNext_succ_eq] at h1
        rw [Nat.succ_add, iterNext_succ_eq] at h2
        cases hna : f.nextV a with
        | none => rw [hna] at h1; cases h1
        | some w => rw [hna] at h1 h2; exact ih w b h1 m h2
    have h2' : iterNext f (i + (j - i)) x = some v := by rwa [Nat.add_sub_cancel' (by omega)]
    have hvv : iterPrev f (j - i) v = some v := hloop i x v h1 (j - i) h2'
    exact hv.2.2 (closed_iterPrev hf hR hv.2.1 (j - i) (by omega) hvv).1
  -- Therefore `iterPrev f n v = none` (otherwise `n + 1` distinct vertices `< n`!).
  have hprev_none : iterPrev f n v = none := by
    by_contra hne
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
    have hex : ∀ j ≤ n, ∃ x < n, iterPrev f j v = some x := by
      intro j hj
      induction hstep : n - j generalizing j with
      | zero =>
        have hjn : j = n := by omega
        subst hjn
        have hxu : f.used u = true := by
          cases hjeq : j with
          | zero => rw [hjeq] at hu; simp [iterPrev] at hu; exact hu ▸ hvu
          | succ m =>
            rw [hjeq] at hu
            simp only [iterPrev, Option.bind_eq_some_iff] at hu
            obtain ⟨w, -, hwu⟩ := hu
            exact (hf.used_of_nextV ((hf.nextV_prevV u w).mpr hwu)).1
        exact ⟨u, hV u (hf.used_mem_V u hxu), hu⟩
      | succ d ih =>
        obtain ⟨y, -, hy⟩ := ih (j + 1) (by omega) (by omega)
        simp only [iterPrev, Option.bind_eq_some_iff] at hy
        obtain ⟨x, hx, hxy⟩ := hy
        have hxu : f.used x = true := (hf.used_of_nextV ((hf.nextV_prevV y x).mpr hxy)).2
        exact ⟨x, hV x (hf.used_mem_V x hxu), hx⟩
    let g : Fin (n + 1) → Fin n := fun j =>
      ⟨(hex j.1 (by omega)).choose, (hex j.1 (by omega)).choose_spec.1⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have hval : (hex i.1 (by omega)).choose = (hex j.1 (by omega)).choose := congrArg Fin.val hij
      have hi := (hex i.1 (by omega)).choose_spec.2
      have hj := (hex j.1 (by omega)).choose_spec.2
      rw [hval] at hi
      exact Fin.ext (hdist i.1 j.1 _ hi hj)
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard
  -- Let `k` be the smallest index with `iterPrev f (k + 1) v = none`.
  have hex_none : ∃ k, iterPrev f (k + 1) v = none := ⟨n, by simp [iterPrev, hprev_none]⟩
  classical
  let k := Nat.find hex_none
  have hk_none : iterPrev f (k + 1) v = none := Nat.find_spec hex_none
  have hk_some : ∃ a, iterPrev f k v = some a := by
    cases hk : k with
    | zero => exact ⟨v, rfl⟩
    | succ m =>
      have hne : iterPrev f (m + 1) v ≠ none := Nat.find_min hex_none (by omega)
      exact Option.ne_none_iff_exists'.mp hne
  obtain ⟨a, ha⟩ := hk_some
  have ha_prev_none : f.prevV a = none := by
    simp only [iterPrev, ha, Option.bind_some] at hk_none
    exact hk_none
  have haU : f.used a = true := by
    cases hk : k with
    | zero => rw [hk] at ha; simp only [iterPrev, Option.some.injEq] at ha; exact ha ▸ hvu
    | succ m =>
      rw [hk] at ha; simp only [iterPrev, Option.bind_eq_some_iff] at ha
      obtain ⟨w, -, hwa⟩ := ha
      exact (hf.used_of_nextV ((hf.nextV_prevV a w).mpr hwa)).1
  have haA : a ∈ A := by
    by_contra hnotA
    have hs : (f.prevV a).isSome := (hf.prevV_some_iff a).mpr ⟨haU, hnotA⟩
    rw [ha_prev_none] at hs; simp at hs
  refine ⟨a, mem_flowStarts.mpr ⟨hV a (hf.used_mem_V a haU), haU, haA⟩, ?_⟩
  have hnext : iterNext f k a = some v := (iterPrev_to_iterNext hf k v a).mp ha
  have hnone := iterNext_none_at_n hf hV haU haA
  obtain ⟨hne, _, hget, _, _⟩ := traceVerts_spec hf n a haU hnone
  -- Since `iterNext f k a = some v` and `iterNext f n a = none`, `k < (traceVerts f n a).length`.
  have hlt : k < (traceVerts f n a).length := by
    by_contra hge
    have hlen_le : (traceVerts f n a).length ≤ k := by omega
    have hlast_none : f.nextV ((traceVerts f n a)[(traceVerts f n a).length - 1]'(by
        have := List.length_pos_of_ne_nil hne; omega)) = none :=
      (traceVerts_spec hf n a haU hnone).2.2.2.2
    have hlast_eq := hget ((traceVerts f n a).length - 1) (by
      have := List.length_pos_of_ne_nil hne; omega)
    have hnext_none : iterNext f (traceVerts f n a).length a = none := by
      rw [show (traceVerts f n a).length = ((traceVerts f n a).length - 1) + 1 by
        have := List.length_pos_of_ne_nil hne; omega, iterNext, hlast_eq, Option.bind_some, hlast_none]
    have hmono : ∀ m, iterNext f ((traceVerts f n a).length + m) a = none := by
      intro m; induction m with
      | zero => simpa using hnext_none
      | succ m ihm => rw [Nat.add_succ, iterNext, ihm]; rfl
    have := hmono (k - (traceVerts f n a).length)
    rw [Nat.add_sub_cancel' hlen_le, hnext] at this
    cases this
  have hgetk := hget k hlt
  rw [hnext, Option.some.injEq] at hgetk
  rw [tracePath, hgetk]
  exact List.getElem_mem hlt

/-- At most one vertex on any traced path from `a ∈ flowStarts` lies in `cutOfClosed V R`. -/
private theorem cut_unique_on_path {G : Graph} {V A B : Set ℕ} {f : FlowState} {R : SplitNode → Prop}
    (hf : IsUnitFlow G V A B f) (hR : IsClosedNoSink G V A B f R) {n a : ℕ}
    (hV : ∀ v ∈ V, v < n) (haU : f.used a = true) (haA : a ∈ A)
    {v₁ v₂ : ℕ} (h1 : v₁ ∈ (tracePath n f a).verts) (h2 : v₂ ∈ (tracePath n f a).verts)
    (hc1 : v₁ ∈ cutOfClosed V R) (hc2 : v₂ ∈ cutOfClosed V R) : v₁ = v₂ := by
  have hnone := iterNext_none_at_n hf hV haU haA
  obtain ⟨_, _, hget, _, _⟩ := traceVerts_spec hf n a haU hnone
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
  by_contra hne
  have hij : i ≠ j := fun h => hne (by congr 1)
  have hlt_or : i < j ∨ j < i := by omega
  have hcontra : ∀ {i j : ℕ} (hi : i < (tracePath n f a).verts.length)
      (hj : j < (tracePath n f a).verts.length),
      (tracePath n f a).verts[i]'hi ∈ cutOfClosed V R →
      (tracePath n f a).verts[j]'hj ∈ cutOfClosed V R →
      i < j → False := by
    intro i j hi hj hc1 hc2 hlt
    have hi_eq := hget i hi
    have hj_eq := hget j hj
    have hstep : ∀ d k x y z, iterNext f d x = some y → iterNext f (d + k) x = some z →
        iterNext f k y = some z := by
      intro d
      induction d with
      | zero =>
        intro k x y z h1 h2
        simp only [iterNext, Option.some.injEq] at h1; subst h1
        simpa using h2
      | succ d ih =>
        intro k x y z h1 h2
        rw [iterNext_succ_eq] at h1
        rw [Nat.succ_add, iterNext_succ_eq] at h2
        cases hnx : f.nextV x with
        | none => rw [hnx] at h1; cases h1
        | some w => rw [hnx] at h1 h2; exact ih k w y z h1 h2
    have hsub : iterNext f (j - i) _ = some _ :=
      hstep i (j - i) a _ _ hi_eq (by rwa [Nat.add_sub_cancel' (by omega)])
    have hprev : iterPrev f (j - i) _ = some _ := (iterPrev_to_iterNext hf _ _ _).mpr hsub
    exact hc1.2.2 (closed_iterPrev hf hR hc2.2.1 (j - i) (by omega) hprev).1
  rcases hlt_or with hlt | hlt
  · exact hcontra hi hj hc1 hc2 hlt
  · exact hcontra hj hi hc2 hc1 hlt

open Classical in
/-- The cut list `(List.range n).filter (· ∈ cutOfClosed V R)`. -/
noncomputable def cutList (n : ℕ) (V : Set ℕ) (R : SplitNode → Prop) : List ℕ :=
  (List.range n).filter fun v => decide (v ∈ cutOfClosed V R)

theorem cutList_nodup (n : ℕ) (V : Set ℕ) (R : SplitNode → Prop) : (cutList n V R).Nodup :=
  List.nodup_range.filter _

theorem mem_cutList {n : ℕ} {V : Set ℕ} {R : SplitNode → Prop} (hV : ∀ v ∈ V, v < n) {v : ℕ} :
    v ∈ cutList n V R ↔ v ∈ cutOfClosed V R := by
  simp only [cutList, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun hv => hV v hv.1

/-- The reachable side `{v ∈ V | R (inNode v)}` induced by a residual-closed predicate `R`. -/
def reachOfClosed (V : Set ℕ) (R : SplitNode → Prop) : Set ℕ :=
  {v | v ∈ V ∧ R (.inNode v)}

/-- For any residual-closed predicate `R` avoiding sinks, `reachOfClosed V R` is a reachable side
separating `V ∩ A` from `V ∩ B` across `cutOfClosed V R` (`IsReachableSide`). -/
theorem isReachableSide_reachOfClosed {G : Graph} {V A B : Set ℕ} {f : FlowState}
    {R : SplitNode → Prop} (hR : IsClosedNoSink G V A B f R) :
    IsReachableSide G V A B (cutOfClosed V R) (reachOfClosed V R) := by
  refine ⟨fun v hv => ⟨hv.1, hv.2.1⟩, fun v hv => hv.1,
    fun v hv => ⟨hv.1, hR.start v hv.1 hv.2⟩,
    fun v hvV hvB hvA => ⟨hvV, hvA.2, hR.noSink v hvV hvB⟩, ?_⟩
  intro u hu v hv hadj
  rcases hu with ⟨⟨huV, huIn⟩, huNotCut⟩
  rcases hv with ⟨hvV, hvNotIn⟩
  have huOut : R (.outNode u) := by
    by_contra hnot
    exact huNotCut ⟨huV, huIn, hnot⟩
  have huNotB : u ∉ B := fun huB => hR.noSink u huV huB huOut
  have hvNotA : v ∉ A := fun hvA => hvNotIn ⟨hvV, hR.start v hvV hvA⟩
  rcases hadj with ⟨hne, e, he, hjoin⟩
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  have hstep : ResStep G V A B f (.outNode u) (.inNode v) (some j) :=
    ResStep.fwdEdge huV hvV huNotB hvNotA hne hj (by change Joins G.edges[j] u v; rw [hje]; exact hjoin)
  exact hvNotIn ⟨hvV, hR.closed _ _ _ huOut hstep⟩

open Classical in
/-- The reachable-side list `(List.range n).filter (· ∈ reachOfClosed V R)`. -/
noncomputable def reachList (n : ℕ) (V : Set ℕ) (R : SplitNode → Prop) : List ℕ :=
  (List.range n).filter fun v => decide (v ∈ reachOfClosed V R)

theorem reachList_nodup (n : ℕ) (V : Set ℕ) (R : SplitNode → Prop) : (reachList n V R).Nodup :=
  List.nodup_range.filter _

theorem mem_reachList {n : ℕ} {V : Set ℕ} {R : SplitNode → Prop} (hV : ∀ v ∈ V, v < n) {v : ℕ} :
    v ∈ reachList n V R ↔ v ∈ reachOfClosed V R := by
  simp only [reachList, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun hv => hV v hv.1

/-- **Exact size of the separator**: for any residual-closed set `R` avoiding sinks, `cutList n V R`
has length equal to `flowVal n A f`. -/
theorem cutList_length {G : Graph} {V A B : Set ℕ} {f : FlowState} {R : SplitNode → Prop}
    (hf : IsUnitFlow G V A B f) (hR : IsClosedNoSink G V A B f R)
    {n : ℕ} (hV : ∀ v ∈ V, v < n) :
    (cutList n V R).length = flowVal n A f := by
  classical
  have hsep := cutOfClosed_isABSeparator hR
  -- Establish a bijection between `(cutList n V R).toFinset` and `(flowStarts n A f).toFinset`.
  have hcard1 : (cutList n V R).length = (cutList n V R).toFinset.card :=
    (List.toFinset_card_of_nodup (cutList_nodup n V R)).symm
  have hcard2 : flowVal n A f = (flowStarts n A f).toFinset.card :=
    (List.toFinset_card_of_nodup (flowStarts_nodup n A f)).symm
  rw [hcard1, hcard2]
  -- Define map `φ : (cutList n V R).toFinset → (flowStarts n A f).toFinset`
  refine Finset.card_bij
    (fun v hv => (mem_cut_on_path hf hR hV ((mem_cutList hV).mp (List.mem_toFinset.mp hv))).choose)
    ?_ ?_ ?_
  · intro v hv
    exact List.mem_toFinset.mpr
      (mem_cut_on_path hf hR hV ((mem_cutList hV).mp (List.mem_toFinset.mp hv))).choose_spec.1
  · intro v₁ hv₁ v₂ hv₂ heq
    have hc1 := (mem_cutList hV).mp (List.mem_toFinset.mp hv₁)
    have hc2 := (mem_cutList hV).mp (List.mem_toFinset.mp hv₂)
    set a := (mem_cut_on_path hf hR hV hc1).choose
    have ha1 := (mem_cut_on_path hf hR hV hc1).choose_spec
    have ha2 := (mem_cut_on_path hf hR hV hc2).choose_spec
    rw [← heq] at ha2
    obtain ⟨_, haU, haA⟩ := mem_flowStarts.mp ha1.1
    exact cut_unique_on_path hf hR hV haU haA ha1.2 ha2.2 hc1 hc2
  · intro a ha
    have ha' := List.mem_toFinset.mp ha
    obtain ⟨_, haU, haA⟩ := mem_flowStarts.mp ha'
    have hP := (tracePath_isABPath hf hV haU haA).1
    obtain ⟨v, hvP, hvS⟩ := hsep.2 _ hP
    have hvmem : v ∈ (cutList n V R).toFinset := List.mem_toFinset.mpr ((mem_cutList hV).mpr hvS)
    refine ⟨v, hvmem, ?_⟩
    set a' := (mem_cut_on_path hf hR hV hvS).choose
    have ha'spec := (mem_cut_on_path hf hR hV hvS).choose_spec
    obtain ⟨_, ha'U, ha'A⟩ := mem_flowStarts.mp ha'spec.1
    obtain ⟨k₁, hk₁⟩ := (tracePath_isABPath hf hV ha'U ha'A).2.2 v ha'spec.2
    obtain ⟨k₂, hk₂⟩ := (tracePath_isABPath hf hV haU haA).2.2 v hvP
    exact (iterNext_ne_of_start hf ha'A haA hk₁ hk₂).1

end MinorDecomp.Flow
