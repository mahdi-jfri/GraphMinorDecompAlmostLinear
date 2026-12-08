module

public import MinorDecomp.Statement.Graph
public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the input and building incidence arrays

This file implements and verifies the linear-time construction of incidence arrays from the input
encoding `Graph.encode G` (`MinorDecomp/Statement/Graph.lean`). Loops and parallel edges are
allowed (`Graph.IsValid`).

Each edge `j` with ends `(u, v)` gives two directed incidences `(u, v, j)` and `(v, u, j)` in
`dirIncidences G`. For each vertex `u`, `incidences G u : List (ℕ × ℕ)` lists its incidences
`(neighbour, edge number)` in input order. In memory, `incAssn o nb eb G` stores:

* the offsets `offsets G.n (incNbrList G)` at `o` (`G.n + 1` words);
* the neighbours `targets G.n (incNbrList G)` at `nb` (`2 * G.m` words);
* the edge numbers `targets G.n (incEidList G)` at `eb` (`2 * G.m` words).

Thus `o` and `nb` form `Assn.adj o nb G.n (incNbrList G)` directly, while `eb` holds the parallel
array of edge identifiers.

`incBuild` reads `n` and `m` from `G.encode`, counts degrees with `incCount`, takes prefix sums
with `WordRAM.Std.prefixSums`, and fills `nb` and `eb` backwards with `incFill`, in `O(n + m + 1)`
steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Wram

/-! ### Directed incidences and incidence lists -/

/-- The `2 * G.m` directed incidences `(tail, head, edgeId)` of `G`, in input order: edge `j` with
ends `(u, v)` contributes `(u, v, j)` then `(v, u, j)`. -/
def dirIncidences (G : Graph) : List (ℕ × ℕ × ℕ) :=
  (List.range G.m).flatMap fun j =>
    let e := G.edges.getD j (0, 0)
    [(e.1, e.2, j), (e.2, e.1, j)]

/-- The incidences `(neighbour, edge number)` of vertex `u` in input order. -/
def incidences (G : Graph) (u : ℕ) : List (ℕ × ℕ) :=
  ((dirIncidences G).filter fun t => t.1 = u).map fun t => (t.2.1, t.2.2)

/-- The neighbours of vertex `u` in input order (with multiplicity). -/
def incNbrList (G : Graph) (u : ℕ) : List ℕ :=
  (incidences G u).map Prod.fst

/-- The edge numbers incident with vertex `u` in input order (aligned with `incNbrList G u`). -/
def incEidList (G : Graph) (u : ℕ) : List ℕ :=
  (incidences G u).map Prod.snd

theorem length_incNbrList (G : Graph) (u : ℕ) :
    (incNbrList G u).length = (incidences G u).length := by
  simp [incNbrList]

theorem length_incEidList (G : Graph) (u : ℕ) :
    (incEidList G u).length = (incidences G u).length := by
  simp [incEidList]

theorem start_incEidList_eq (G : Graph) (u : ℕ) :
    start (incEidList G) u = start (incNbrList G) u := by
  simp [start, length_incEidList, length_incNbrList]

theorem length_dirIncidences (G : Graph) :
    (dirIncidences G).length = G.m + G.m := by
  unfold dirIncidences
  have h : ∀ k, ((List.range k).flatMap fun j =>
      let e := G.edges.getD j (0, 0)
      [(e.1, e.2, j), (e.2, e.1, j)]).length = k + k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp; wr_omega
  exact h G.m

theorem dirIncidences_getD_even (G : Graph) {j : ℕ} (hj : j < G.m) :
    (dirIncidences G).getD (j + j) (0, 0, 0) =
      ((G.edges.getD j (0, 0)).1, (G.edges.getD j (0, 0)).2, j) := by
  unfold dirIncidences
  have h : ∀ k, j < k →
      ((List.range k).flatMap fun i =>
        let e := G.edges.getD i (0, 0)
        [(e.1, e.2, i), (e.2, e.1, i)]).getD (j + j) (0, 0, 0) =
        ((G.edges.getD j (0, 0)).1, (G.edges.getD j (0, 0)).2, j) := by
    intro k hk
    induction k with
    | zero => wr_omega
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append]
      have hlen : ((List.range k).flatMap fun i =>
          let e := G.edges.getD i (0, 0)
          [(e.1, e.2, i), (e.2, e.1, i)]).length = k + k := by
        clear ih hk
        induction k with
        | zero => rfl
        | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; wr_omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
      · rw [List.getD_append _ _ _ _ (by wr_omega)]
        exact ih hlt
      · rw [List.getD_append_right _ _ _ _ (by wr_omega), hlen, Nat.sub_self]
        simp
  exact h G.m hj

theorem dirIncidences_getD_odd (G : Graph) {j : ℕ} (hj : j < G.m) :
    (dirIncidences G).getD (j + j + 1) (0, 0, 0) =
      ((G.edges.getD j (0, 0)).2, (G.edges.getD j (0, 0)).1, j) := by
  unfold dirIncidences
  have h : ∀ k, j < k →
      ((List.range k).flatMap fun i =>
        let e := G.edges.getD i (0, 0)
        [(e.1, e.2, i), (e.2, e.1, i)]).getD (j + j + 1) (0, 0, 0) =
        ((G.edges.getD j (0, 0)).2, (G.edges.getD j (0, 0)).1, j) := by
    intro k hk
    induction k with
    | zero => wr_omega
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append]
      have hlen : ((List.range k).flatMap fun i =>
          let e := G.edges.getD i (0, 0)
          [(e.1, e.2, i), (e.2, e.1, i)]).length = k + k := by
        clear ih hk
        induction k with
        | zero => rfl
        | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; wr_omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
      · rw [List.getD_append _ _ _ _ (by wr_omega)]
        exact ih hlt
      · rw [List.getD_append_right _ _ _ _ (by wr_omega), hlen, Nat.add_sub_cancel_left]
        simp
  exact h G.m hj

theorem mem_dirIncidences_iff {G : Graph} {t : ℕ × ℕ × ℕ} :
    t ∈ dirIncidences G ↔
      t.2.2 < G.m ∧
        ((G.edges.getD t.2.2 (0, 0) = (t.1, t.2.1)) ∨
         (G.edges.getD t.2.2 (0, 0) = (t.2.1, t.1))) := by
  simp only [dirIncidences, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · cases h; exact ⟨hj, Or.inl (Prod.eta _).symm⟩
    · cases h; exact ⟨hj, Or.inr (Prod.eta _).symm⟩
  · rintro ⟨hj, h | h⟩
    · exact ⟨t.2.2, hj, Or.inl (by rw [h])⟩
    · exact ⟨t.2.2, hj, Or.inr (by rw [h])⟩

/-- `(v, j)` is an incidence of `u` in `G` iff `j < G.m` and edge `j` joins `u` and `v`. -/
theorem mem_incidences_iff {G : Graph} {u v j : ℕ} :
    (v, j) ∈ incidences G u ↔ j < G.m ∧ Joins (G.edges.getD j (0, 0)) u v := by
  simp only [incidences, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_dirIncidences_iff,
    Joins]
  constructor
  · rintro ⟨⟨a, b, k⟩, ⟨⟨hk, h | h⟩, rfl⟩, hpair⟩
    · cases hpair
      simp only at hk h
      rw [h]; exact ⟨hk, Or.inl ⟨rfl, rfl⟩⟩
    · cases hpair
      simp only at hk h
      rw [h]; exact ⟨hk, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨(u, v, j), ⟨⟨hj, Or.inl (Prod.ext h1 h2)⟩, rfl⟩, rfl⟩
    · exact ⟨(u, v, j), ⟨⟨hj, Or.inr (Prod.ext h1 h2)⟩, rfl⟩, rfl⟩

/-- `v` is in `incNbrList G u` iff some edge of `G` joins `u` and `v`. -/
theorem mem_incNbrList_iff {G : Graph} {u v : ℕ} :
    v ∈ incNbrList G u ↔ ∃ e ∈ G.edges, Joins e u v := by
  constructor
  · intro hv
    simp only [incNbrList, List.mem_map, Prod.exists, mem_incidences_iff] at hv
    obtain ⟨a, j, ⟨hj, hjoin⟩, rfl⟩ := hv
    refine ⟨G.edges.getD j (0, 0), ?_, hjoin⟩
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  · rintro ⟨e, he, hjoin⟩
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
    simp only [incNbrList, List.mem_map, Prod.exists, mem_incidences_iff]
    exact ⟨v, j, ⟨hj, by rw [List.getD_eq_getElem _ _ hj, hje]; exact hjoin⟩, rfl⟩

/-- `G.adj.Adj u v` holds iff `u ≠ v` and `v` is in `incNbrList G u`. -/
theorem adj_iff_mem_incNbrList {G : Graph} {u v : ℕ} :
    G.adj.Adj u v ↔ u ≠ v ∧ v ∈ incNbrList G u := by
  simp [Graph.adj, mem_incNbrList_iff]

theorem incNbrList_lt {G : Graph} (hG : G.IsValid) {u v : ℕ} (hv : v ∈ incNbrList G u) :
    v < G.n := by
  obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mem_incNbrList_iff.1 hv
  · exact (hG e he).2
  · exact (hG e he).1

theorem dirIncidences_tail_lt {G : Graph} (hG : G.IsValid) :
    ∀ t ∈ dirIncidences G, t.1 < G.n := by
  intro t ht
  obtain ⟨hj, h | h⟩ := mem_dirIncidences_iff.1 ht
  · have hmem : G.edges.getD t.2.2 (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have := (hG _ hmem).1; rw [h] at this; exact this
  · have hmem : G.edges.getD t.2.2 (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have := (hG _ hmem).2; rw [h] at this; exact this

/-! ### Generic triple-list counting and filling helpers -/

/-- The number of directed incidences among the first `k` whose tail is `u`. -/
def cnt3 (T : List (ℕ × ℕ × ℕ)) (k u : ℕ) : ℕ :=
  ((T.take k).filter fun t => t.1 = u).length

/-- Project a list of triples `(tail, head, eid)` to `(tail, head)`. -/
def projNbr (T : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  T.map fun t => (t.1, t.2.1)

/-- Project a list of triples `(tail, head, eid)` to `(tail, eid)`. -/
def projEid (T : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  T.map fun t => (t.1, t.2.2)

theorem incNbrList_eq_adjOf (G : Graph) (u : ℕ) :
    incNbrList G u = adjOf (projNbr (dirIncidences G)) u := by
  simp [incNbrList, incidences, adjOf, projNbr, List.filter_map, List.map_map]
  rfl

theorem incEidList_eq_adjOf (G : Graph) (u : ℕ) :
    incEidList G u = adjOf (projEid (dirIncidences G)) u := by
  simp [incEidList, incidences, adjOf, projEid, List.filter_map, List.map_map]
  rfl

theorem cnt3_eq_cnt_projNbr (T : List (ℕ × ℕ × ℕ)) (k u : ℕ) :
    cnt3 T k u = cnt (projNbr T) k u := by
  simp only [cnt3, cnt, projNbr, ← List.map_take, List.filter_map]
  rw [List.length_map]
  rfl

theorem cnt3_eq_cnt_projEid (T : List (ℕ × ℕ × ℕ)) (k u : ℕ) :
    cnt3 T k u = cnt (projEid T) k u := by
  simp only [cnt3, cnt, projEid, ← List.map_take, List.filter_map]
  rw [List.length_map]
  rfl

theorem start_incNbrList_eq {G : Graph} (hG : G.IsValid) :
    start (incNbrList G) G.n = G.m + G.m := by
  have heq : incNbrList G = adjOf (projNbr (dirIncidences G)) := funext (incNbrList_eq_adjOf G)
  rw [heq, start_adjOf_eq]
  · simp [projNbr, length_dirIncidences]
  · intro x hx
    simp only [projNbr, List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact dirIncidences_tail_lt hG t ht

theorem length_targets_incNbrList {G : Graph} (hG : G.IsValid) :
    (targets G.n (incNbrList G)).length = G.m + G.m := by
  rw [length_targets, start_incNbrList_eq hG]

theorem length_targets_incEidList {G : Graph} (hG : G.IsValid) :
    (targets G.n (incEidList G)).length = G.m + G.m := by
  rw [length_targets, start_incEidList_eq, start_incNbrList_eq hG]

/-! ### Memory assertion for incidence arrays -/

/-- The incidence arrays of `G` at `o` (offsets), `nb` (neighbours) and `eb` (edge numbers). -/
def incAssn (o nb eb : ℕ) (G : Graph) : Assn :=
  Assn.adj o nb G.n (incNbrList G) * Assn.list eb (targets G.n (incEidList G))

theorem incAssn_eq (o nb eb : ℕ) (G : Graph) :
    incAssn o nb eb G =
      Assn.adj o nb G.n (incNbrList G) * Assn.list eb (targets G.n (incEidList G)) := rfl

theorem incAssn_eq_lists (o nb eb : ℕ) (G : Graph) :
    incAssn o nb eb G =
      Assn.list o (offsets G.n (incNbrList G)) *
        Assn.list nb (targets G.n (incNbrList G)) *
        Assn.list eb (targets G.n (incEidList G)) := rfl

theorem noDebt_incAssn (o nb eb : ℕ) (G : Graph) : Assn.NoDebt (incAssn o nb eb G) :=
  ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

instance Affine.incAssn {o nb eb : ℕ} {G : Graph} : Affine (incAssn o nb eb G) :=
  ⟨noDebt_incAssn o nb eb G⟩

theorem encode_eq_cons (G : Graph) :
    G.encode = G.n :: G.m :: edgeCells G.edges := rfl

theorem list_encode_eq (g : ℕ) (G : Graph) :
    Assn.list g G.encode =
      (g ↦ G.n) * (g + 1 ↦ G.m) * Assn.list (g + 1 + 1) (edgeCells G.edges) := by
  rw [encode_eq_cons, Assn.list_cons, Assn.list_cons, mul_assoc]

/-! ### Counting degrees -/

/-- Count both ends of each of the `m` edges at `e` into the `n + 1` zero cells at `h`. -/
wram_def incCount (e, m, h) {
  for i in 0 .. m {
    mem[h + mem[e + i + i]] := mem[h + mem[e + i + i]] + 1
    mem[h + mem[e + i + i + 1]] := mem[h + mem[e + i + i + 1]] + 1
  }
  return 0
}

/-- Specification of `incCount`: counts the directed incidences of `G` into `h`. -/
def incCountSpec (w : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (e : ℕ) (h : ℕ),
    ⌜args = [e, G.m, h] ∧ G.IsValid ∧ G.m + G.m < 2 ^ w⌝ *
      Assn.list e (edgeCells G.edges) * Assn.list h (List.replicate (G.n + 1) 0)
  post := fun G args v => ⨆ (e : ℕ) (h : ℕ),
    ⌜args = [e, G.m, h] ∧ v = 0⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list h (countList (projNbr (dirIncidences G)) G.n (G.m + G.m))

theorem projNbr_length (G : Graph) :
    (projNbr (dirIncidences G)).length = G.m + G.m := by
  simp [projNbr, length_dirIncidences]

theorem projEid_length (G : Graph) :
    (projEid (dirIncidences G)).length = G.m + G.m := by
  simp [projEid, length_dirIncidences]

theorem projNbr_getD_even (G : Graph) {i : ℕ} (hi : i < G.m) :
    (projNbr (dirIncidences G)).getD (i + i) (0, 0) =
      ((G.edges.getD i (0, 0)).1, (G.edges.getD i (0, 0)).2) := by
  have hlen : i + i < (dirIncidences G).length := by rw [length_dirIncidences]; wr_omega
  rw [projNbr, List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map,
    ← List.getD_eq_getElem _ (0, 0, 0) hlen, dirIncidences_getD_even G hi]

theorem projNbr_getD_odd (G : Graph) {i : ℕ} (hi : i < G.m) :
    (projNbr (dirIncidences G)).getD (i + i + 1) (0, 0) =
      ((G.edges.getD i (0, 0)).2, (G.edges.getD i (0, 0)).1) := by
  have hlen : i + i + 1 < (dirIncidences G).length := by rw [length_dirIncidences]; wr_omega
  rw [projNbr, List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map,
    ← List.getD_eq_getElem _ (0, 0, 0) hlen, dirIncidences_getD_odd G hi]

theorem projEid_getD_even (G : Graph) {i : ℕ} (hi : i < G.m) :
    (projEid (dirIncidences G)).getD (i + i) (0, 0) = ((G.edges.getD i (0, 0)).1, i) := by
  have hlen : i + i < (dirIncidences G).length := by rw [length_dirIncidences]; wr_omega
  rw [projEid, List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map,
    ← List.getD_eq_getElem _ (0, 0, 0) hlen, dirIncidences_getD_even G hi]

theorem projEid_getD_odd (G : Graph) {i : ℕ} (hi : i < G.m) :
    (projEid (dirIncidences G)).getD (i + i + 1) (0, 0) = ((G.edges.getD i (0, 0)).2, i) := by
  have hlen : i + i + 1 < (dirIncidences G).length := by rw [length_dirIncidences]; wr_omega
  rw [projEid, List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map,
    ← List.getD_eq_getElem _ (0, 0, 0) hlen, dirIncidences_getD_odd G hi]

theorem projNbr_tail_lt {G : Graph} (hG : G.IsValid) :
    ∀ x ∈ projNbr (dirIncidences G), x.1 < G.n := by
  intro x hx
  simp only [projNbr, List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact dirIncidences_tail_lt hG t ht

theorem projEid_tail_lt {G : Graph} (hG : G.IsValid) :
    ∀ x ∈ projEid (dirIncidences G), x.1 < G.n := by
  intro x hx
  simp only [projEid, List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact dirIncidences_tail_lt hG t ht

theorem incCount_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some incCount) :
    Meets w p f ((incCountSpec w).withCost fun G _ => 66 * G.m + 13) := by
  sep_enter G with hvalid hm2
  wr_set E := projNbr (dirIncidences G)
  have hElen : E.length = G.m + G.m := projNbr_length G
  sep_apply (congrArg (Assn.list h) (countList_zero E G.n)).symm
  sep_for fun i => ⟨[e, G.m, h, i], i ≤ G.m, 57 * (G.m - i) + 5,
    [Assn.list e (edgeCells G.edges), Assn.list h (countList E G.n (i + i))]⟩
  · have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hc := length_countList E G.n (i + i)
    have hmem : G.edges.getD i (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have hu : (G.edges.getD i (0, 0)).1 < G.n := (hvalid _ hmem).1
    have hv : (G.edges.getD i (0, 0)).2 < G.n := (hvalid _ hmem).2
    have hU : (edgeCells G.edges)[i + i]'(by wr_omega) =
        (G.edges.getD i (0, 0)).1 := edgeCells_getElem_fst hhi _
    have hV : (edgeCells G.edges)[i + i + 1]'(by wr_omega) =
        (G.edges.getD i (0, 0)).2 := edgeCells_getElem_snd hhi _
    have hU' : (edgeCells G.edges)[i + i]'(by wr_omega) < G.n := hU ▸ hu
    have hV' : (edgeCells G.edges)[i + i + 1]'(by wr_omega) < G.n :=
      hV ▸ hv
    have hpe := projNbr_getD_even G hhi
    have hpo := projNbr_getD_odd G hhi
    have hstep1 : (countList E G.n (i + i)).set (G.edges.getD i (0, 0)).1
        (cnt E (i + i) (G.edges.getD i (0, 0)).1 + 1) = countList E G.n (i + i + 1) := by
      have := countList_succ (E := E) (n := G.n) (i := i + i) (by wr_omega)
      simpa only [E, hpe] using this
    have hstep2 : (countList E G.n (i + i + 1)).set (G.edges.getD i (0, 0)).2
        (cnt E (i + i + 1) (G.edges.getD i (0, 0)).2 + 1) = countList E G.n (i + i + 1 + 1) := by
      have := countList_succ (E := E) (n := G.n) (i := i + i + 1) (by wr_omega)
      simpa only [E, hpo] using this
    have hcnt1 : cnt E (i + i) (G.edges.getD i (0, 0)).1 ≤ i + i := cnt_le E _ _
    have hcnt2 : cnt E (i + i + 1) (G.edges.getD i (0, 0)).2 ≤ i + i + 1 := cnt_le E _ _
    have hbd1 : (countList E G.n (i + i))[(edgeCells G.edges)[i + i]'(by wr_omega)]'(by wr_omega) + 1 <
        2 ^ w := by
      rw [countList_getElem, hU]; wr_omega
    sep_step
    rw [countList_getElem, hU, hstep1]
    have hc1 := length_countList E G.n (i + i + 1)
    have hbd2 : (countList E G.n (i + i + 1))[(edgeCells G.edges)[i + i + 1]'(by wr_omega)]'(by wr_omega) +
        1 < 2 ^ w := by
      rw [countList_getElem, hV]; wr_omega
    sep_run
    rw [countList_getElem, hV, hstep2, show i + i + 1 + 1 = i + 1 + (i + 1) by wr_omega]
  · sep_run

/-! ### Filling neighbour and edge-id arrays -/

/-- Fill both half-edges of each edge `j = m - 1, …, 0` into `nb` and `eb`, decrementing the
offset array `h`. -/
wram_def incFill (e, m, h, nb, eb) {
  j := m
  while j {
    j := j - 1
    u := mem[e + j + j]
    v := mem[e + j + j + 1]
    q := mem[h + v] - 1
    mem[h + v] := q
    mem[nb + q] := u
    mem[eb + q] := j
    q := mem[h + u] - 1
    mem[h + u] := q
    mem[nb + q] := v
    mem[eb + q] := j
  }
  return 0
}

/-- Specification of `incFill`: places all `2 * G.m` incidences of `G` into `nb` and `eb`. -/
def incFillSpec : Spec Graph where
  pre := fun G args => ⨆ (e : ℕ) (h : ℕ) (nb : ℕ) (eb : ℕ),
    ⌜args = [e, G.m, h, nb, eb] ∧ G.IsValid⌝ *
      Assn.list e (edgeCells G.edges) *
      Assn.list h (offList (projNbr (dirIncidences G)) G.n (G.m + G.m)) *
      Assn.list nb (List.replicate (G.m + G.m) 0) *
      Assn.list eb (List.replicate (G.m + G.m) 0)
  post := fun G args v => ⨆ (e : ℕ) (h : ℕ) (nb : ℕ) (eb : ℕ),
    ⌜args = [e, G.m, h, nb, eb] ∧ v = 0⌝ *
      Assn.list e (edgeCells G.edges) *
      incAssn h nb eb G

theorem start_adjOf_projEid_eq (G : Graph) (u : ℕ) :
    start (adjOf (projEid (dirIncidences G))) u =
      start (adjOf (projNbr (dirIncidences G))) u := by
  have h1 : incNbrList G = adjOf (projNbr (dirIncidences G)) := funext (incNbrList_eq_adjOf G)
  have h2 : incEidList G = adjOf (projEid (dirIncidences G)) := funext (incEidList_eq_adjOf G)
  rw [← h1, ← h2, start_incEidList_eq]

theorem cnt_projEid_eq (G : Graph) (k u : ℕ) :
    cnt (projEid (dirIncidences G)) k u = cnt (projNbr (dirIncidences G)) k u := by
  rw [← cnt3_eq_cnt_projEid, ← cnt3_eq_cnt_projNbr]

theorem incFill_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some incFill) :
    Meets w p f (incFillSpec.withCost fun G _ => 115 * G.m + 20) := by
  sep_enter G with hvalid
  wr_set EN := projNbr (dirIncidences G)
  wr_set EE := projEid (dirIncidences G)
  have hENlen : EN.length = G.m + G.m := projNbr_length G
  have hEElen : EE.length = G.m + G.m := projEid_length G
  have hENlt : ∀ x ∈ EN, x.1 < G.n := projNbr_tail_lt hvalid
  have hEElt : ∀ x ∈ EE, x.1 < G.n := projEid_tail_lt hvalid
  have hnb0 : nbrList EN G.n (G.m + G.m) = List.replicate (G.m + G.m) 0 := by
    rw [← hENlen]; exact nbrList_self EN G.n
  have heb0 : nbrList EE G.n (G.m + G.m) = List.replicate (G.m + G.m) 0 := by
    rw [← hEElen]; exact nbrList_self EE G.n
  sep_apply (congrArg (Assn.list nb) hnb0).symm
  sep_apply (congrArg (Assn.list eb) heb0).symm
  have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
  sep_run
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ) => (⟨[e, G.m, h, nb, eb, st.1, st.2.1, st.2.2.1, st.2.2.2],
      st.1 ≤ G.m, 105 * st.1 + 10,
      [Assn.list e (edgeCells G.edges),
       Assn.list h (offList EN G.n (st.1 + st.1)),
       Assn.list nb (nbrList EN G.n (st.1 + st.1)),
       Assn.list eb (nbrList EE G.n (st.1 + st.1))]⟩ : SInv))
    (fun st => st.1) from (G.m, 0, 0, 0) with ⟨j, u, v, q⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by wr_omega⟩
    have hi : i < G.m := by wr_omega
    have hmem : G.edges.getD i (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hu : (G.edges.getD i (0, 0)).1 < G.n := (hvalid _ hmem).1
    have hv : (G.edges.getD i (0, 0)).2 < G.n := (hvalid _ hmem).2
    have hU : (edgeCells G.edges)[i + i]'(by simp only [Graph.m] at hi ⊢; wr_omega) =
        (G.edges.getD i (0, 0)).1 := edgeCells_getElem_fst hi _
    have hV : (edgeCells G.edges)[i + i + 1]'(by simp only [Graph.m] at hi ⊢; wr_omega) =
        (G.edges.getD i (0, 0)).2 := edgeCells_getElem_snd hi _
    have hoddN : EN.getD (i + i + 1) (0, 0) =
        ((G.edges.getD i (0, 0)).2, (G.edges.getD i (0, 0)).1) := projNbr_getD_odd G hi
    have hevenN : EN.getD (i + i) (0, 0) =
        ((G.edges.getD i (0, 0)).1, (G.edges.getD i (0, 0)).2) := projNbr_getD_even G hi
    have hoddE : EE.getD (i + i + 1) (0, 0) = ((G.edges.getD i (0, 0)).2, i) :=
      projEid_getD_odd G hi
    have hevenE : EE.getD (i + i) (0, 0) = ((G.edges.getD i (0, 0)).1, i) :=
      projEid_getD_even G hi
    -- Lengths
    have hlo2 : (offList EN G.n (i + 1 + (i + 1))).length = G.n + 1 := length_offList EN G.n _
    have hln2 : (nbrList EN G.n (i + 1 + (i + 1))).length = G.m + G.m := by
      rw [length_nbrList, hENlen]
    have hle2 : (nbrList EE G.n (i + 1 + (i + 1))).length = G.m + G.m := by
      rw [length_nbrList, hEElen]
    -- Value at h + v before placing odd half-edge (index i + i + 1)
    have hOv : (offList EN G.n (i + 1 + (i + 1)))[(G.edges.getD i (0, 0)).2]'(by wr_omega) =
        start (adjOf EN) (G.edges.getD i (0, 0)).2 + cnt EN (i + i + 1) (G.edges.getD i (0, 0)).2 +
          1 := by
      rw [offList_getElem hv, show i + 1 + (i + 1) = (i + i + 1) + 1 by wr_omega,
        cnt_succ (by wr_omega), hoddN, ite_pos' rfl]
      wr_omega
    have hQv : start (adjOf EN) (G.edges.getD i (0, 0)).2 +
        cnt EN (i + i + 1) (G.edges.getD i (0, 0)).2 < G.m + G.m := by
      have h1 := (adjOf_getD_cnt (E := EN) (i := i + i + 1) (by wr_omega)).1
      rw [hoddN] at h1; dsimp only at h1
      have h2 := start_mono (adjOf EN) (show (G.edges.getD i (0, 0)).2 + 1 ≤ G.n by wr_omega)
      rw [start_succ, start_adjOf_eq hENlt, hENlen] at h2
      wr_omega
    -- Step 1 (odd half-edge) update equations
    have hoff1 : (offList EN G.n (i + 1 + (i + 1))).set (G.edges.getD i (0, 0)).2
        (start (adjOf EN) (G.edges.getD i (0, 0)).2 + cnt EN (i + i + 1) (G.edges.getD i (0, 0)).2) =
        offList EN G.n (i + i + 1) := by
      rw [show i + 1 + (i + 1) = (i + i + 1) + 1 by wr_omega]
      simpa only [hoddN] using offList_set (E := EN) hENlt (i := i + i + 1) (by wr_omega)
    have hnb1 : (nbrList EN G.n (i + 1 + (i + 1))).set
        (start (adjOf EN) (G.edges.getD i (0, 0)).2 + cnt EN (i + i + 1) (G.edges.getD i (0, 0)).2)
        (G.edges.getD i (0, 0)).1 = nbrList EN G.n (i + i + 1) := by
      rw [show i + 1 + (i + 1) = (i + i + 1) + 1 by wr_omega]
      simpa only [hoddN] using nbrList_set (E := EN) hENlt (i := i + i + 1) (by wr_omega)
    have heb1 : (nbrList EE G.n (i + 1 + (i + 1))).set
        (start (adjOf EN) (G.edges.getD i (0, 0)).2 + cnt EN (i + i + 1) (G.edges.getD i (0, 0)).2)
        i = nbrList EE G.n (i + i + 1) := by
      rw [show i + 1 + (i + 1) = (i + i + 1) + 1 by wr_omega,
        ← start_adjOf_projEid_eq G, ← cnt_projEid_eq G]
      simpa only [hoddE] using nbrList_set (E := EE) hEElt (i := i + i + 1) (by wr_omega)
    -- Value at h + u after step 1, before placing even half-edge (index i + i)
    have hOu : (offList EN G.n (i + i + 1))[(G.edges.getD i (0, 0)).1]'(by rw [length_offList]; wr_omega) =
        start (adjOf EN) (G.edges.getD i (0, 0)).1 + cnt EN (i + i) (G.edges.getD i (0, 0)).1 +
          1 := by
      rw [offList_getElem hu, cnt_succ (by wr_omega), hevenN, ite_pos' rfl]
      wr_omega
    have hQu : start (adjOf EN) (G.edges.getD i (0, 0)).1 +
        cnt EN (i + i) (G.edges.getD i (0, 0)).1 < G.m + G.m := by
      have h1 := (adjOf_getD_cnt (E := EN) (i := i + i) (by wr_omega)).1
      rw [hevenN] at h1; dsimp only at h1
      have h2 := start_mono (adjOf EN) (show (G.edges.getD i (0, 0)).1 + 1 ≤ G.n by wr_omega)
      rw [start_succ, start_adjOf_eq hENlt, hENlen] at h2
      wr_omega
    -- Step 2 (even half-edge) update equations
    have hoff2 : (offList EN G.n (i + i + 1)).set (G.edges.getD i (0, 0)).1
        (start (adjOf EN) (G.edges.getD i (0, 0)).1 + cnt EN (i + i) (G.edges.getD i (0, 0)).1) =
        offList EN G.n (i + i) := by
      simpa only [hevenN] using offList_set (E := EN) hENlt (i := i + i) (by wr_omega)
    have hnb2 : (nbrList EN G.n (i + i + 1)).set
        (start (adjOf EN) (G.edges.getD i (0, 0)).1 + cnt EN (i + i) (G.edges.getD i (0, 0)).1)
        (G.edges.getD i (0, 0)).2 = nbrList EN G.n (i + i) := by
      simpa only [hevenN] using nbrList_set (E := EN) hENlt (i := i + i) (by wr_omega)
    have heb2 : (nbrList EE G.n (i + i + 1)).set
        (start (adjOf EN) (G.edges.getD i (0, 0)).1 + cnt EN (i + i) (G.edges.getD i (0, 0)).1)
        i = nbrList EE G.n (i + i) := by
      rw [← start_adjOf_projEid_eq G, ← cnt_projEid_eq G]
      simpa only [hevenE] using nbrList_set (E := EE) hEElt (i := i + i) (by wr_omega)
    sep_step -- j := j - 1
    sep_step -- u := mem[e + j + j]
    rw [hU] at hu_1; subst hu_1
    sep_step -- v := mem[e + j + j + 1]
    rw [hV] at hv_1; subst hv_1
    sep_step -- q := mem[h + v] - 1
    rw [hOv, Nat.add_sub_cancel] at hq_1; subst hq_1
    sep_step -- mem[h + v] := q
    rw [hoff1]
    sep_step -- mem[nb + q] := u
    rw [hnb1]
    sep_step -- mem[eb + q] := j
    rw [heb1]
    have hlo1 := length_offList EN G.n (i + i + 1)
    have hln1 : (nbrList EN G.n (i + i + 1)).length = G.m + G.m := by rw [length_nbrList, hENlen]
    have hle1 : (nbrList EE G.n (i + i + 1)).length = G.m + G.m := by rw [length_nbrList, hEElen]
    sep_step -- q := mem[h + u] - 1
    rw [hOu, Nat.add_sub_cancel] at hq_1; subst hq_1
    sep_step -- mem[h + u] := q
    rw [hoff2]
    sep_step -- mem[nb + q] := v
    rw [hnb2]
    sep_step -- mem[eb + q] := j
  · sep_run
    rw [incAssn_eq_lists]
    have h1 : incNbrList G = adjOf EN := funext (incNbrList_eq_adjOf G)
    have h2 : incEidList G = adjOf EE := funext (incEidList_eq_adjOf G)
    rw [offList_zero hENlt, nbrList_zero hENlt, nbrList_zero hEElt, ← h1, ← h2]
    sep_entail

/-! ### Building the incidence arrays from `Graph.encode G` -/

/-- Build the incidence arrays of the graph encoded at `g`, allocating `n + 1 + 4 * m` cells from
the tank at `h` and returning the new heap pointer. -/
wram_def incBuild (cntP preP fillP : ℕ) (g, h) {
  n := mem[g]
  m := mem[g + 1]
  e := g + 1 + 1
  m2 := m + m
  x := cntP(e, m, h)
  x := preP(h, n + 1)
  x := fillP(e, m, h, h + n + 1, h + n + 1 + m2)
  return h + n + 1 + m2 + m2
}

/-- Specification of `incBuild`: from `G.encode` at `g` and `n + 1 + 4 * m + r` tank cells at `h`,
builds `incAssn h (h + n + 1) (h + n + 1 + 2 * m) G` and returns `h + n + 1 + 4 * m`. -/
def incBuildSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, r) args => ⨆ (g : ℕ) (h : ℕ),
    ⌜args = [g, h] ∧ G.IsValid ∧ g + 1 + 1 < 2 ^ w ∧
      h + G.n + 1 + (G.m + G.m) + (G.m + G.m) < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.tank h (G.n + 1 + (G.m + G.m) + (G.m + G.m) + r)
  post := fun (G, r) args v => ⨆ (g : ℕ) (h : ℕ),
    ⌜args = [g, h] ∧ v = h + G.n + 1 + (G.m + G.m) + (G.m + G.m)⌝ *
      Assn.list g G.encode *
      incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G *
      Assn.tank (h + (G.n + 1 + (G.m + G.m) + (G.m + G.m))) r

/-- The explicit step bound of `incBuild`. -/
def incBuildCost (n m : ℕ) : ℕ := 181 * m + 30 * n + 140

theorem incBuild_meets {w : ℕ} {p : Program} {f cntP preP fillP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (incBuild cntP preP fillP))
    (hc : Meets w p cntP ((incCountSpec w).withCost fun G _ => 66 * G.m + 13))
    (hpre : Meets w p preP ((prefixSumsSpec w).withCost fun xs _ => 22 * xs.length + 15))
    (hfill : Meets w p fillP (incFillSpec.withCost fun G _ => 115 * G.m + 20)) :
    Meets w p f ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m) := by
  sep_enter ⟨G, r⟩ with hvalid hgfit hfit
  sep_apply list_encode_eq g G
  sep_apply Assn.tank_take h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) r
  sep_apply list_replicate_split h (G.n + 1 + (G.m + G.m)) (G.m + G.m)
  sep_apply list_replicate_split h (G.n + 1) (G.m + G.m)
  have hENlen : (projNbr (dirIncidences G)).length = G.m + G.m := projNbr_length G
  have hENlt : ∀ x ∈ projNbr (dirIncidences G), x.1 < G.n := projNbr_tail_lt hvalid
  have hcl : (countList (projNbr (dirIncidences G)) G.n (G.m + G.m)).length = G.n + 1 :=
    length_countList (projNbr (dirIncidences G)) G.n _
  have hsum : (countList (projNbr (dirIncidences G)) G.n (G.m + G.m)).sum = G.m + G.m := by
    rw [← hENlen]; exact sum_countList hENlt
  have hpref : prefixSumList (countList (projNbr (dirIncidences G)) G.n (G.m + G.m)) =
      offList (projNbr (dirIncidences G)) G.n (G.m + G.m) := by
    rw [← hENlen]; exact prefixSumList_countList hENlt
  sep_step -- n := mem[g]
  sep_step -- m := mem[g + 1]
  sep_step -- e := g + 1 + 1
  sep_step -- m2 := m + m
  sep_step -- cntP
  sep_step -- preP
  rw [hpref]
  sep_step -- fillP
  sep_run
  rw [he, list_encode_eq g G]
  sep_entail
  rw [hcl]; simp only [incBuildCost]; push_cast; wr_omega

/-! ### The module -/

/-- The incidence-array module. `incBuild` calls `incCount`, `incFill`, and `prefixSums` from
`WordRAM.Std.arrayMod`. -/
def incMod : Module String :=
  ⟨[("incCount", fun _ => incCount),
    ("incFill", fun _ => incFill),
    ("incBuild", fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))]⟩

theorem incMod_noRand : incMod.NoRand := by
  unfold incMod; wram_no_rand

end MinorDecomp.Wram
