module

public import MinorDecomp.Lean.Bodlaender
public import MinorDecomp.Wram.Incidence
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.8: the greedy matching and the graph `G★`

The program of Lemma 5.8 (`lem:matchorsimpl`) first takes a maximal matching greedily, then
builds the graph `G★` of the paper. This file holds the mathematics of these two steps.

* The greedy matching (`mmRun`) takes each edge in input order when both of its ends are still
  free. We keep the matched vertices as one list `mmVerts M`, two by two. A matched vertex `v`
  gets the number `idx v`, its place in this list, so the vertices of `G★` are `0, …, 2|M| - 1`.
  Every edge has a matched end (`mmFold_spec`), so a free vertex has only matched neighbours.
* `G★` (`gsGraph`): one edge for each triple, then the edges of `G` with both ends matched. A
  triple is a free vertex `w` of degree at most `4k` with an ordered pair of entries of its list
  of neighbours (`gsPairs`), and its edge joins the numbers of the two neighbours.
* Claim 5.A of the paper (`gs_highflow`): if `uv` is an edge of `G★` but neither an edge of a
  `4k²`-sparsifier `G★★` of `G★` nor an edge of `G`, then `flow*_G(u, v) ≥ k`.
-/

@[expose] public section

open MinorDecomp.Wram

namespace MinorDecomp

/-! ## The greedy matching -/

/-- The vertices of the matching `M`, two by two. -/
def mmVerts (M : List (ℕ × ℕ)) : List ℕ := M.flatMap fun e => [e.1, e.2]

/-- One step of the greedy matching: take `e` when both of its ends are free. -/
def mmStep (M : List (ℕ × ℕ)) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  if e.1 ∉ mmVerts M ∧ e.2 ∉ mmVerts M then M ++ [e] else M

/-- The greedy matching of the list of edges `E`. -/
def mmRun (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E.foldl mmStep []

lemma mmVerts_append (M M' : List (ℕ × ℕ)) :
    mmVerts (M ++ M') = mmVerts M ++ mmVerts M' := by
  simp [mmVerts]

lemma mmVerts_single (e : ℕ × ℕ) : mmVerts [e] = [e.1, e.2] := by simp [mmVerts]

lemma length_mmVerts (M : List (ℕ × ℕ)) : (mmVerts M).length = M.length + M.length := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    rw [show e :: M = [e] ++ M from rfl, mmVerts_append, List.length_append, ih, mmVerts_single]
    simp only [List.length_cons, List.length_nil, List.length_append]
    wr_omega

/-- **The greedy matching.** Started from `M` with no repeated vertex, the fold over `E` adds
only edges of `E`, keeps the vertices without repeats, and leaves every edge of `E` with a matched
end. An edge `e` is taken only when both ends are free, and then both become matched; otherwise
one end is already matched. Matched vertices stay matched, since the fold only appends. -/
lemma mmFold_spec (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 ≠ e.2) (M : List (ℕ × ℕ))
    (hM : (mmVerts M).Nodup) :
    (∃ M', E.foldl mmStep M = M ++ M' ∧ ∀ e ∈ M', e ∈ E) ∧
    (mmVerts (E.foldl mmStep M)).Nodup ∧
    ∀ e ∈ E, e.1 ∈ mmVerts (E.foldl mmStep M) ∨ e.2 ∈ mmVerts (E.foldl mmStep M) := by
  induction E generalizing M with
  | nil => exact ⟨⟨[], by simp, by simp⟩, hM, by simp⟩
  | cons e E ih =>
    have hE' : ∀ e ∈ E, e.1 ≠ e.2 := fun e' he' => hE e' (List.mem_cons_of_mem _ he')
    have hstep : (mmVerts (mmStep M e)).Nodup ∧
        (∃ M', mmStep M e = M ++ M' ∧ ∀ e' ∈ M', e' = e) ∧
        (e.1 ∈ mmVerts (mmStep M e) ∨ e.2 ∈ mmVerts (mmStep M e)) := by
      unfold mmStep
      split_ifs with h
      · refine ⟨?_, ⟨[e], rfl, by simp⟩, Or.inl ?_⟩
        · rw [mmVerts_append, mmVerts_single, List.nodup_append]
          refine ⟨hM, ?_, ?_⟩
          · simpa using hE e (List.mem_cons_self)
          · intro a ha b hb hab
            subst hab
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact h.1 ha
            · exact h.2 ha
        · rw [mmVerts_append, mmVerts_single]; simp
      · refine ⟨hM, ⟨[], by simp, by simp⟩, ?_⟩
        by_contra hc
        push Not at hc
        exact h ⟨hc.1, hc.2⟩
    obtain ⟨hn1, ⟨M1, hM1, hM1e⟩, hcov⟩ := hstep
    obtain ⟨⟨M2, hM2, hM2E⟩, hnd, hall⟩ := ih hE' (mmStep M e) hn1
    have hmono : ∀ v ∈ mmVerts (mmStep M e), v ∈ mmVerts (E.foldl mmStep (mmStep M e)) := by
      intro v hv
      rw [hM2, mmVerts_append]
      exact List.mem_append_left _ hv
    refine ⟨⟨M1 ++ M2, ?_, ?_⟩, ?_, ?_⟩
    · simp only [List.foldl_cons]; rw [hM2, hM1, List.append_assoc]
    · intro e' he'
      rcases List.mem_append.mp he' with h1 | h2
      · rw [hM1e e' h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hM2E e' h2)
    · simpa only [List.foldl_cons] using hnd
    · intro e' he'
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp he' with rfl | he''
      · rcases hcov with h | h
        · exact Or.inl (hmono _ h)
        · exact Or.inr (hmono _ h)
      · exact hall e' he''

/-- The greedy matching of a loop-free list of edges: its edges come from `E`, its vertices have
no repeats, and every edge of `E` has a matched end (`mmFold_spec` from the empty matching). -/
lemma mmRun_spec {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    (∀ e ∈ mmRun E, e ∈ E) ∧ (mmVerts (mmRun E)).Nodup ∧
    ∀ e ∈ E, e.1 ∈ mmVerts (mmRun E) ∨ e.2 ∈ mmVerts (mmRun E) := by
  obtain ⟨⟨M', hM', hM'E⟩, hnd, hcov⟩ := mmFold_spec E hE [] (by simp [mmVerts])
  refine ⟨fun e he => hM'E e ?_, hnd, hcov⟩
  rw [mmRun, hM'] at he
  simpa using he

/-- A list of edges whose vertices have no repeats is a matching of `G`, if its edges are edges
of `G` and none is a loop. Two different edges sit at different places of the list, and the
vertex lists of different places are disjoint. -/
lemma isMatching_of_mmVerts {G : Graph} {M : List (ℕ × ℕ)} (hMG : ∀ e ∈ M, e ∈ G.edges)
    (hloop : ∀ e ∈ M, e.1 ≠ e.2) (hnd : (mmVerts M).Nodup) :
    G.IsMatching M.toFinset := by
  have hpw := (List.nodup_flatMap.mp hnd).2
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
  · have he' := List.mem_toFinset.mp he
    exact ⟨hloop e he', e, hMG e he', Or.inl ⟨rfl, rfl⟩⟩
  · have hsym : Std.Symm (Function.onFun List.Disjoint fun e : ℕ × ℕ => [e.1, e.2]) :=
      ⟨fun _ _ h => h.symm⟩
    have h := hpw.forall (List.mem_toFinset.mp he₁) (List.mem_toFinset.mp he₂) hne
    simp only [Function.onFun] at h
    exact ⟨fun h' => h (a := e₁.1) (by simp) (by simp [h']),
      fun h' => h (a := e₁.1) (by simp) (by simp [h']),
      fun h' => h (a := e₁.2) (by simp) (by simp [h']),
      fun h' => h (a := e₁.2) (by simp) (by simp [h'])⟩

/-- The list of matched vertices of the greedy matching, with no repeats, has no more entries
than there are vertices. -/
lemma mmVerts_lt {G : Graph} (hG : G.IsValid) {M : List (ℕ × ℕ)} (hMG : ∀ e ∈ M, e ∈ G.edges) :
    ∀ v ∈ mmVerts M, v < G.n := by
  intro v hv
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (hG e (hMG e he)).1
  · exact (hG e (hMG e he)).2

/-! ## Numbers of matched vertices -/

lemma bm_idxOf_getD_of_nodup {vl : List ℕ} (hnd : vl.Nodup) {c : ℕ} (hc : c < vl.length) :
    vl.idxOf (vl.getD c 0) = c := by
  rw [List.getD_eq_getElem _ _ hc]
  exact hnd.idxOf_getElem c hc

lemma bm_getD_idxOf_of_mem {vl : List ℕ} {a : ℕ} (ha : a ∈ vl) : vl.getD (vl.idxOf a) 0 = a := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr ha)]
  exact List.getElem_idxOf _

lemma getD_mem_of_lt {vl : List ℕ} {c : ℕ} (hc : c < vl.length) : vl.getD c 0 ∈ vl := by
  rw [List.getD_eq_getElem _ _ hc]
  exact List.getElem_mem hc

/-- A free vertex has only matched neighbours, when every edge has a matched end. -/
lemma gs_nbr_mem {G : Graph} {vl : List ℕ} (hcov : ∀ e ∈ G.edges, e.1 ∈ vl ∨ e.2 ∈ vl) {w a : ℕ}
    (hw : w ∉ vl) (ha : a ∈ incNbrList G w) : a ∈ vl := by
  obtain ⟨e, he, hj⟩ := mem_incNbrList_iff.mp ha
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hcov e he with h | h
    · rw [h1] at h; exact absurd h hw
    · rwa [h2] at h
  · rcases hcov e he with h | h
    · rwa [h1] at h
    · rw [h2] at h; exact absurd h hw

/-! ## The graph `G★` -/

/-- All ordered pairs of entries of a list, in the order of two nested loops. The pairs `(a, a)`
give loops of `G★`, and each other pair comes in both orders; neither changes the paper's
argument, and the loops are simpler to run. -/
def gsPairs (l : List ℕ) : List (ℕ × ℕ) := l.flatMap fun a => l.map fun b => (a, b)

/-- The ends of a pair are entries of the list. -/
lemma mem_of_mem_gsPairs {l : List ℕ} {p : ℕ × ℕ} (hp : p ∈ gsPairs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  exact ⟨ha, hb⟩

/-- Two entries `u, v` of a list form a pair. -/
lemma mem_gsPairs_of_ne {l : List ℕ} {u v : ℕ} (hu : u ∈ l) (hv : v ∈ l) (_huv : u ≠ v) :
    (u, v) ∈ gsPairs l ∨ (v, u) ∈ gsPairs l :=
  Or.inl (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩)

/-- The degree test of `X'`: a free vertex with at most `4k` neighbour entries. -/
def gsLow (G : Graph) (vl : List ℕ) (k w : ℕ) : Prop :=
  w ∉ vl ∧ (incNbrList G w).length ≤ 4 * k

instance (G : Graph) (vl : List ℕ) (k w : ℕ) : Decidable (gsLow G vl k w) := by
  unfold gsLow; infer_instance

/-- The triples of the free vertex `w`: the numbers of two neighbours, and `w`. -/
def gsTriW (G : Graph) (vl : List ℕ) (k w : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  if gsLow G vl k w then
    (gsPairs (incNbrList G w)).map fun p => ((vl.idxOf p.1, vl.idxOf p.2), w)
  else []

/-- All triples, by the free vertex `w` in increasing order. -/
def gsTri (G : Graph) (vl : List ℕ) (k : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range G.n).flatMap (gsTriW G vl k)

/-- The edges of `G` with both ends matched, renamed by their numbers. -/
def gsOld (G : Graph) (vl : List ℕ) : List (ℕ × ℕ) :=
  (G.edges.filter fun e => e.1 ∈ vl ∧ e.2 ∈ vl).map fun e => (vl.idxOf e.1, vl.idxOf e.2)

/-- The graph `G★` on the numbers of the matched vertices: the edges of the triples first, then
the edges of `G` with both ends matched. Parallel edges are allowed. -/
def gsGraph (G : Graph) (vl : List ℕ) (k : ℕ) : Graph :=
  ⟨vl.length, (gsTri G vl k).map Prod.fst ++ gsOld G vl⟩

/-- A triple comes from a free vertex `w < n` of degree at most `4k` and two of its neighbours. -/
lemma mem_gsTri {G : Graph} {vl : List ℕ} {k : ℕ} {t : (ℕ × ℕ) × ℕ} (ht : t ∈ gsTri G vl k) :
    t.2 < G.n ∧ gsLow G vl k t.2 ∧ ∃ a b, a ∈ incNbrList G t.2 ∧ b ∈ incNbrList G t.2 ∧
      t.1 = (vl.idxOf a, vl.idxOf b) := by
  obtain ⟨w, hw, ht⟩ := List.mem_flatMap.mp ht
  unfold gsTriW at ht
  split_ifs at ht with hlow
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact ⟨List.mem_range.mp hw, hlow, p.1, p.2, (mem_of_mem_gsPairs hp).1,
      (mem_of_mem_gsPairs hp).2, rfl⟩
  · simp at ht

/-- Each free vertex `w` of degree at most `4k` with two different neighbours `u, v` gives a
triple (`mem_gsPairs_of_ne`). -/
lemma exists_gsTri {G : Graph} (hG : G.IsValid) {vl : List ℕ} {k w u v : ℕ}
    (hlow : gsLow G vl k w) (hu : G.adj.Adj w u) (hv : G.adj.Adj w v) (huv : u ≠ v) :
    ((vl.idxOf u, vl.idxOf v), w) ∈ gsTri G vl k ∨ ((vl.idxOf v, vl.idxOf u), w) ∈ gsTri G vl k := by
  have hwn : w < G.n := (hG.adj_lt hu).1
  have hu' : u ∈ incNbrList G w := mem_incNbrList_iff.mpr hu.2
  have hv' : v ∈ incNbrList G w := mem_incNbrList_iff.mpr hv.2
  have hin : ∀ p ∈ gsPairs (incNbrList G w), ((vl.idxOf p.1, vl.idxOf p.2), w) ∈ gsTri G vl k := by
    intro p hp
    refine List.mem_flatMap.mpr ⟨w, List.mem_range.mpr hwn, ?_⟩
    rw [gsTriW, ite_eq_left hlow]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  rcases mem_gsPairs_of_ne hu' hv' huv with h | h
  · exact Or.inl (hin _ h)
  · exact Or.inr (hin _ h)

/-- `G★` is a graph: its edge ends are numbers of matched vertices, since the neighbours of a free
vertex are matched (`gs_nbr_mem`). -/
lemma gsGraph_valid {G : Graph} {vl : List ℕ} {k : ℕ}
    (hcov : ∀ e ∈ G.edges, e.1 ∈ vl ∨ e.2 ∈ vl) : (gsGraph G vl k).IsValid := by
  intro e he
  simp only [gsGraph, gsOld, List.mem_append, List.mem_map] at he
  rcases he with ⟨t, ht, rfl⟩ | ⟨e', he', rfl⟩
  · obtain ⟨_, hlow, a, b, ha, hb, h1⟩ := mem_gsTri ht
    rw [h1]
    exact ⟨List.idxOf_lt_length_iff.mpr (gs_nbr_mem hcov hlow.1 ha),
      List.idxOf_lt_length_iff.mpr (gs_nbr_mem hcov hlow.1 hb)⟩
  · have := (List.mem_filter.mp he').2
    simp only [decide_eq_true_eq] at this
    exact ⟨List.idxOf_lt_length_iff.mpr this.1, List.idxOf_lt_length_iff.mpr this.2⟩

/-- **The edges of `G★`.** Two adjacent numbers `c, d` of `G★` are numbers of matched vertices,
and the vertices `vl[c]`, `vl[d]` are adjacent in `G` or have a common neighbour in `X'`. -/
lemma gsGraph_adj {G : Graph} (hG : G.IsValid) {vl : List ℕ} {k : ℕ} (hnd : vl.Nodup)
    (hcov : ∀ e ∈ G.edges, e.1 ∈ vl ∨ e.2 ∈ vl) {c d : ℕ} (h : (gsGraph G vl k).adj.Adj c d) :
    c < vl.length ∧ d < vl.length ∧
      (G.adj.Adj (vl.getD c 0) (vl.getD d 0) ∨
        ∃ w, w < G.n ∧ gsLow G vl k w ∧ G.adj.Adj w (vl.getD c 0) ∧
          G.adj.Adj w (vl.getD d 0)) := by
  obtain ⟨hne, e, he, hj⟩ := h
  have hlt := (gsGraph_valid (k := k) hcov) e he
  have hcd : c < vl.length ∧ d < vl.length := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlt
    · exact ⟨hlt.2, hlt.1⟩
  refine ⟨hcd.1, hcd.2, ?_⟩
  have hcd_ne : vl.getD c 0 ≠ vl.getD d 0 := by
    intro h
    have := congrArg vl.idxOf h
    rw [bm_idxOf_getD_of_nodup hnd hcd.1, bm_idxOf_getD_of_nodup hnd hcd.2] at this
    exact hne this
  -- For two matched vertices `a, b` with `{idx a, idx b} = {c, d}`, the vertices of `c, d` are
  -- `a, b` in some order.
  have hname : ∀ a b, a ∈ vl → b ∈ vl → Joins (vl.idxOf a, vl.idxOf b) c d →
      (vl.getD c 0 = a ∧ vl.getD d 0 = b) ∨ (vl.getD c 0 = b ∧ vl.getD d 0 = a) := by
    intro a b ha hb hj'
    rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      simp only at h1 h2
      rw [← h1, ← h2, bm_getD_idxOf_of_mem ha, bm_getD_idxOf_of_mem hb]
      exact ⟨rfl, rfl⟩
    · right
      simp only at h1 h2
      rw [← h1, ← h2, bm_getD_idxOf_of_mem ha, bm_getD_idxOf_of_mem hb]
      exact ⟨rfl, rfl⟩
  simp only [gsGraph, gsOld, List.mem_append, List.mem_map] at he
  rcases he with ⟨t, ht, rfl⟩ | ⟨e', he', rfl⟩
  · right
    obtain ⟨hwn, hlow, a, b, ha, hb, h1⟩ := mem_gsTri ht
    have ha' := gs_nbr_mem hcov hlow.1 ha
    have hb' := gs_nbr_mem hcov hlow.1 hb
    have hwa : G.adj.Adj t.2 a :=
      ⟨fun h => hlow.1 (h ▸ ha'), mem_incNbrList_iff.mp ha⟩
    have hwb : G.adj.Adj t.2 b :=
      ⟨fun h => hlow.1 (h ▸ hb'), mem_incNbrList_iff.mp hb⟩
    rw [h1] at hj
    refine ⟨t.2, hwn, hlow, ?_⟩
    rcases hname a b ha' hb' hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨hwa, hwb⟩
    · rw [h1, h2]; exact ⟨hwb, hwa⟩
  · left
    have hin := (List.mem_filter.mp he').2
    simp only [decide_eq_true_eq] at hin
    have hjoin : Joins e' (vl.getD c 0) (vl.getD d 0) := by
      rcases hname e'.1 e'.2 hin.1 hin.2 hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    exact ⟨hcd_ne, e', (List.mem_filter.mp he').1, hjoin⟩

/-- The triple edges are edges of `G★`. -/
lemma gsGraph_adj_of_tri {G : Graph} {vl : List ℕ} {k : ℕ} {t : (ℕ × ℕ) × ℕ}
    (ht : t ∈ gsTri G vl k) (hne : t.1.1 ≠ t.1.2) :
    (gsGraph G vl k).adj.Adj t.1.1 t.1.2 :=
  ⟨hne, t.1, List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩

/-! ## Claim 5.A -/

/-- The neighbours of `w` are entries of its incidence list. -/
lemma nbrFinset_subset_toFinset {G : Graph} (hG : G.IsValid) (w : ℕ) :
    G.nbrFinset w ⊆ (incNbrList G w).toFinset := by
  intro u hu
  rw [List.mem_toFinset, mem_incNbrList_iff]
  exact ((Graph.mem_nbrFinset hG).mp hu).2

/-- The degree of `w` is at most the length of its incidence list. -/
lemma card_nbrFinset_le {G : Graph} (hG : G.IsValid) (w : ℕ) :
    (G.nbrFinset w).card ≤ (incNbrList G w).length :=
  (Finset.card_le_card (nbrFinset_subset_toFinset hG w)).trans (List.toFinset_card_le _)

/-- **Claim 5.A** (`lem:matchorsimpl:claim:highflow`). Let `G★★` be a `4k²`-sparsifier of `G★`.
If two matched vertices `a, b` have adjacent numbers in `G★`, but not in `G★★`, and are not
adjacent in `G`, then `flow*_G(a, b) ≥ k`.

Suppose that `S` is a proper `(a, b)`-separator of `G` with `|S| < k`. Let `S★` be the numbers of
the matched vertices of `S` and of the neighbours other than `a, b` of the vertices of `S ∩ X'`.
Then `|S★| < 4k²`, since each vertex of `X'` has at most `4k` neighbours. A walk of `G★★` from the
number of `a` to the number of `b` that avoids `S★` lifts to a walk of `G` from `a` to `b` that
avoids `S`: each step is an edge of `G`, or a step through a common neighbour `w ∈ X'`. Here
`w ∉ S`, since otherwise both ends of the step are `a` and `b`, and `G★★` has no such edge. So
`S★` is a proper separator of `G★★` of size `< 4k²`, which Lemma 3.8
(`IsSparsifier.properConnGe_of_adj_not_adj`) rules out. -/
theorem gs_highflow {G : Graph} (hG : G.IsValid) {vl : List ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hnd : vl.Nodup) (hvl : ∀ v ∈ vl, v < G.n) (hcov : ∀ e ∈ G.edges, e.1 ∈ vl ∨ e.2 ∈ vl)
    {Gss : Graph} (hss : (gsGraph G vl k).IsSparsifier (4 * k ^ 2) Gss) {a b : ℕ} (ha : a ∈ vl)
    (hb : b ∈ vl) (hst : (gsGraph G vl k).adj.Adj (vl.idxOf a) (vl.idxOf b))
    (hnss : ¬ Gss.adj.Adj (vl.idxOf a) (vl.idxOf b)) : G.ProperConnGe k a b := by
  classical
  have hab : a ≠ b := fun h => hst.ne (by rw [h])
  refine ⟨hvl a ha, hvl b hb, hab, fun S ⟨haS, hbS, hsep⟩ => ?_⟩
  by_contra hlt
  push Not at hlt
  wr_set Sx := S.filter (gsLow G vl k) with hSx
  wr_set SV := (S ∪ Sx.biUnion fun w => G.nbrFinset w \ {a, b}).filter (· ∈ vl) with hSV
  wr_set Ss := SV.image vl.idxOf with hSs
  -- The size of `S★`.
  have hcard : Ss.card < 4 * k ^ 2 := by
    have h1 : SV.card ≤ (S.filter (· ∈ vl)).card + (Sx.biUnion fun w => G.nbrFinset w \ {a, b}).card := by
      rw [hSV, Finset.filter_union]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_filter_le _ _) _)
    have h2 : (S.filter (· ∈ vl)).card ≤ (S.filter fun w => ¬ gsLow G vl k w).card := by
      refine Finset.card_le_card fun x hx => ?_
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, fun h => h.1 hx.2⟩
    have h3 : (Sx.biUnion fun w => G.nbrFinset w \ {a, b}).card ≤ Sx.card * (4 * k) := by
      refine Finset.card_biUnion_le_card_mul _ _ _ fun w hw => ?_
      have hw' := (Finset.mem_filter.mp hw).2
      exact (Finset.card_le_card Finset.sdiff_subset).trans
        ((card_nbrFinset_le hG w).trans hw'.2)
    have h4 := Finset.card_filter_add_card_filter_not (s := S) (gsLow G vl k)
    have h5 : Ss.card ≤ SV.card := Finset.card_image_le
    have h6 : S.card * (4 * k) < 4 * k ^ 2 := by
      have : S.card * (4 * k) < k * (4 * k) := Nat.mul_lt_mul_of_pos_right hlt (by wr_omega)
      calc S.card * (4 * k) < k * (4 * k) := this
        _ = 4 * k ^ 2 := by ring
    have h7 : (S.filter fun w => ¬ gsLow G vl k w).card ≤
        (S.filter fun w => ¬ gsLow G vl k w).card * (4 * k) := Nat.le_mul_of_pos_right _ (by wr_omega)
    have h8 : S.card * (4 * k) = (Sx.card + (S.filter fun w => ¬ gsLow G vl k w).card) * (4 * k) := by
      rw [h4]
    rw [Nat.add_mul] at h8
    wr_omega
  -- A number whose vertex lies in `S` or is a neighbour of `S ∩ X'` other than `a, b` is in `S★`.
  have hmem : ∀ y < vl.length, vl.getD y 0 ∈ S ∪ Sx.biUnion (fun w => G.nbrFinset w \ {a, b}) →
      y ∈ Ss := by
    intro y hy h
    exact Finset.mem_image.mpr ⟨vl.getD y 0, Finset.mem_filter.mpr ⟨h, getD_mem_of_lt hy⟩,
      bm_idxOf_getD_of_nodup hnd hy⟩
  -- The numbers of `a` and `b` are not in `S★`.
  have hnot : ∀ x, x ∈ vl → x ∉ S → (x = a ∨ x = b) → vl.idxOf x ∉ Ss := by
    intro x hx hxS hxab hin
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hin
    have hy' := Finset.mem_filter.mp hy
    have hyx' : y = x := (List.idxOf_inj hy'.2).mp hyx
    subst hyx'
    rcases Finset.mem_union.mp hy'.1 with h | h
    · exact hxS h
    · obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp h
      have := (Finset.mem_sdiff.mp hw).2
      rcases hxab with rfl | rfl <;> simp at this
  have haNot := hnot a ha haS (Or.inl rfl)
  have hbNot := hnot b hb hbS (Or.inr rfl)
  have hGsV : (gsGraph G vl k).IsValid := gsGraph_valid hcov
  have hn : Gss.n = vl.length := hss.1.1
  -- Lifting walks of `G★★` that avoid `S★` to walks of `G` that avoid `S`.
  have hlift : ∀ {c d : ℕ} (q : Gss.adj.Walk c d), c < vl.length → (∀ z ∈ q.support, z ∉ Ss) →
      d < vl.length ∧ ∃ p : G.adj.Walk (vl.getD c 0) (vl.getD d 0), ∀ z ∈ p.support, z ∉ S := by
    intro c d q
    induction q with
    | nil =>
      intro hc hns
      refine ⟨hc, SimpleGraph.Walk.nil, fun z hz hzS => ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact hns _ (SimpleGraph.Walk.start_mem_support _) (hmem _ hc (Finset.mem_union_left _ hzS))
    | @cons u v d' huv q' ih =>
      intro hu hns
      obtain ⟨_, hv, hcase⟩ := gsGraph_adj hG hnd hcov (hss.1.2.2 u v huv)
      obtain ⟨hd, p', hp'⟩ := ih hv (fun r hr => hns r (List.mem_cons_of_mem _ hr))
      have huS : vl.getD u 0 ∉ S := fun h =>
        hns u List.mem_cons_self (hmem u hu (Finset.mem_union_left _ h))
      have hvSs : v ∉ Ss := hns v (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      rcases hcase with hG' | ⟨w, _, hlow, hwu, hwv⟩
      · refine ⟨hd, SimpleGraph.Walk.cons hG' p', fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact huS
        · exact hp' r hr'
      · by_cases hwS : w ∈ S
        · exfalso
          have hwx : w ∈ Sx := Finset.mem_filter.mpr ⟨hwS, hlow⟩
          have hab' : ∀ y < vl.length, y ∉ Ss → G.adj.Adj w (vl.getD y 0) →
              vl.getD y 0 = a ∨ vl.getD y 0 = b := by
            intro y hy hyS hwy
            by_contra hc
            push Not at hc
            refine hyS (hmem y hy (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨w, hwx, Finset.mem_sdiff.mpr ⟨(Graph.mem_nbrFinset hG).mpr hwy, ?_⟩⟩)))
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact hc
          have hne : vl.getD u 0 ≠ vl.getD v 0 := by
            intro h
            have := congrArg vl.idxOf h
            rw [bm_idxOf_getD_of_nodup hnd hu, bm_idxOf_getD_of_nodup hnd hv] at this
            exact huv.ne this
          have hu' := bm_idxOf_getD_of_nodup hnd hu
          have hv' := bm_idxOf_getD_of_nodup hnd hv
          rcases hab' u hu (hns u List.mem_cons_self) hwu with h1 | h1 <;>
            rcases hab' v hv hvSs hwv with h2 | h2
          · exact hne (h1.trans h2.symm)
          · rw [h1] at hu'; rw [h2] at hv'
            exact hnss (hu' ▸ hv' ▸ huv)
          · rw [h1] at hu'; rw [h2] at hv'
            exact hnss (hu' ▸ hv' ▸ huv.symm)
          · exact hne (h1.trans h2.symm)
        · refine ⟨hd, SimpleGraph.Walk.cons hwu.symm (SimpleGraph.Walk.cons hwv p'), fun r hr => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hr1
          · exact huS
          · rcases List.mem_cons.mp hr1 with rfl | hr2
            · exact hwS
            · exact hp' r hr2
  have hsep_ss : Gss.IsProperSeparator (vl.idxOf a) (vl.idxOf b) Ss := by
    refine ⟨haNot, hbNot, ?_⟩
    rw [Graph.isSeparator_iff_walk]
    refine ⟨fun y hy => ?_, fun x hx y hy p => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range, hn]
      exact List.idxOf_lt_length_iff.mpr (Finset.mem_filter.mp hz).2
    · rw [Finset.mem_singleton] at hx hy
      subst hx hy
      by_contra hnone
      push Not at hnone
      obtain ⟨_, p0, hp0⟩ := hlift p (List.idxOf_lt_length_iff.mpr ha) hnone
      have hw := (Graph.isSeparator_iff_walk.mp hsep).2 a (Finset.mem_singleton_self a) b
        (Finset.mem_singleton_self b) (p0.copy (bm_getD_idxOf_of_mem ha) (bm_getD_idxOf_of_mem hb))
      obtain ⟨z, hz, hzS⟩ := hw
      rw [SimpleGraph.Walk.support_copy] at hz
      exact hp0 z hz hzS
  have hflow := hss.properConnGe_of_adj_not_adj hGsV hst hnss
  have := hflow.2.2.2 Ss hsep_ss
  wr_omega

end MinorDecomp
