module

public import MinorDecomp.Flow.ProgramDefs
public import MinorDecomp.Nest.DiskSplitPrep
import MinorDecomp.Wram.FastArithHook

/-!
# The side found by `disjointPaths` is the side closest to the sources

When `disjointPaths` finds no augmenting path, it writes the cut `S` and the side `A_side` of the
last search: the vertices whose in-copy the search reached in the residual graph. This file shows
that this side is the one closest to the sources. Take any `A–B` separator `S'` with at most
`|S|` vertices. Then every vertex of `A_side` off `S` is joined to a source by a walk in `G[V]`
that misses `S'` (`l108_closest_of_bfs`). The growth of the fan cut in the program of Lemma 10.8
(`splitEntry`) uses this: it makes each round of the growth raise the order of the cut by one.

The proof is the usual one. The flow has `|S| ≥ |S'|` disjoint paths, and each meets `S'`. So
each meets `S'` exactly once, and every vertex of `S'` is on one of them (`l108_hits`). Let `X` be
the set of vertices joined to a source off `S'`. The split nodes `in v`, `out v` for `v ∈ X` and
`in s` for `s ∈ S'` form a set closed under residual steps (`l108_resReach_C`). So it holds every
node that the search reaches. A vertex of `A_side` off `S` has its out-copy reached, so it is in
`X`.
-/

@[expose] public section

namespace MinorDecomp.Flow

/-- `v` is joined in `G[V]` to a source in `A` by a walk that misses `S'`. -/
inductive L108Off (G : Graph) (V A S' : Set ℕ) : ℕ → Prop
  | start {a : ℕ} (hV : a ∈ V) (hA : a ∈ A) (hS : a ∉ S') : L108Off G V A S' a
  | step {u v : ℕ} (hu : L108Off G V A S' u) (hV : v ∈ V) (hS : v ∉ S') (h : G.adj.Adj u v) :
      L108Off G V A S' v

/-- The side is closest to the sources: for every `A–B` separator `S'` with at most `|S|`
vertices, every vertex of `A_side` off `S` is joined to a source by a walk that misses `S'`. -/
def L108Closest (G : Graph) (V A B : Set ℕ) (S A_side : List ℕ) : Prop :=
  ∀ S' : Finset ℕ, IsABSeparator G V A B (S' : Set ℕ) → S'.card ≤ S.length →
    ∀ v ∈ A_side, v ∉ S → L108Off G V A (S' : Set ℕ) v

variable {G : Graph} {V A B S' : Set ℕ}

theorem L108Off.walk {v : ℕ} (h : L108Off G V A S' v) :
    ∃ a, a ∈ A ∧ ∃ w : G.adj.Walk a v, ∀ y ∈ w.support, y ∈ V ∧ y ∉ S' := by
  induction h with
  | @start a hV hA hS =>
    exact ⟨a, hA, .nil, fun y hy => by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
      exact hy ▸ ⟨hV, hS⟩⟩
  | @step u v _ hV hS hadj ih =>
    obtain ⟨a, hA, w, hw⟩ := ih
    refine ⟨a, hA, w.concat hadj, fun y hy => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hw y hy
    · exact ⟨hV, hS⟩

/-- A separator leaves no sink joined to a source off it. -/
theorem l108_off_not_sink (hS : IsABSeparator G V A B S') {b : ℕ} (h : L108Off G V A S' b)
    (hb : b ∈ B) : False := by
  classical
  obtain ⟨a, hA, w, hw⟩ := h.walk
  have hsub := w.support_bypass_subset_support
  obtain ⟨P, hP, hverts, hfirst, hlast⟩ :=
    walk_to_path w.bypass w.bypass_isPath (V := V) (fun y hy => (hw y (hsub hy)).1)
  obtain ⟨y, hyP, hyS⟩ := hS.meets_path hP (hfirst ▸ hA) (hlast ▸ hb)
  rw [hverts] at hyP
  exact (hw y (hsub hyP)).2 hyS

/-- Two vertices that follow each other on a path are adjacent. -/
theorem l108_path_adj {P : Path} {E : Set ℕ} (hP : P.IsPathIn G V E) {t : ℕ}
    (ht : t + 1 < P.verts.length) :
    G.adj.Adj (P.verts.getD t 0) (P.verts.getD (t + 1) 0) := by
  obtain ⟨_, hnd, hlen, _, hstep⟩ := hP
  have hte : t < P.edges.length := by wr_omega
  obtain ⟨hm, _, hj⟩ := hstep ⟨t, hte⟩
  refine ⟨fun h => ?_, _, List.getElem_mem hm, hj⟩
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ ht] at h
  have := (List.Nodup.getElem_inj_iff hnd).mp h
  wr_omega

/-- A walk along a path that misses `S'` keeps the vertices joined to a source off `S'`. -/
theorem l108_off_along {P : Path} {E : Set ℕ} (hP : P.IsPathIn G V E) {i : ℕ} :
    ∀ d, i + d < P.verts.length → L108Off G V A S' (P.verts.getD i 0) →
      (∀ t, i ≤ t → t ≤ i + d → P.verts.getD t 0 ∉ S') →
      L108Off G V A S' (P.verts.getD (i + d) 0) := by
  intro d
  induction d with
  | zero => intro _ h _; exact h
  | succ d ih =>
    intro hd h hmiss
    have h' := ih (by wr_omega) h fun t h1 h2 => hmiss t h1 (by wr_omega)
    have hlt : i + (d + 1) < P.verts.length := hd
    refine L108Off.step h' (hP.2.2.2.1 _ ?_) (hmiss _ (by wr_omega) le_rfl) (l108_path_adj hP hd)
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt

/-! ## The traced paths of a flow -/

theorem l108_traceVerts_head (f : FlowState) (fuel a : ℕ) :
    (traceVerts f (fuel + 1) a).getD 0 0 = a := by
  simp only [traceVerts]
  cases f.nextV a <;> rfl

/-- Two vertices that follow each other on a traced path follow each other in the flow. -/
theorem l108_trace_next (f : FlowState) :
    ∀ (fuel a i : ℕ), i + 1 < (traceVerts f fuel a).length →
      f.nextV ((traceVerts f fuel a).getD i 0) = some ((traceVerts f fuel a).getD (i + 1) 0) := by
  intro fuel
  induction fuel with
  | zero => intro a i h; simp [traceVerts] at h
  | succ fuel ih =>
    intro a i h
    simp only [traceVerts] at h ⊢
    cases hn : f.nextV a with
    | none => rw [hn] at h; simp at h
    | some w =>
      rw [hn] at h
      simp only [List.length_cons] at h
      cases i with
      | zero =>
        cases fuel with
        | zero => simp [traceVerts] at h
        | succ fuel' =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [hn, l108_traceVerts_head]
      | succ i =>
        simp only [List.getD_cons_succ]
        exact ih w i (by wr_omega)

theorem l108_iterNext_used {f : FlowState} (hf : IsUnitFlow G V A B f) {a : ℕ}
    (ha : f.used a = true) : ∀ i v, iterNext f i a = some v → f.used v = true := by
  intro i
  induction i with
  | zero => intro v h; simp [iterNext] at h; exact h ▸ ha
  | succ i ih =>
    intro v h
    simp only [iterNext] at h
    cases hi : iterNext f i a with
    | none => rw [hi] at h; simp at h
    | some u =>
      rw [hi] at h
      exact (hf.used_of_nextV h).2

/-- **Each flow path meets a small separator exactly once, and the separator lies on the
paths.** The separator has at most as many vertices as there are disjoint paths. -/
theorem l108_hits {ps : List Path} (hps : IsDisjointABPaths G V A B ps) {S'' : Finset ℕ}
    (hS : IsABSeparator G V A B (S'' : Set ℕ)) (hcard : S''.card ≤ ps.length) :
    (∀ P ∈ ps, ∀ u ∈ P.verts, ∀ v ∈ P.verts, u ∈ S'' → v ∈ S'' → u = v) ∧
      (∀ s ∈ S'', ∃ P ∈ ps, s ∈ P.verts) := by
  classical
  let H : Fin ps.length → Finset ℕ := fun i => S''.filter (· ∈ ps[i].verts)
  have hne : ∀ i, 1 ≤ (H i).card := by
    intro i
    obtain ⟨v, hv, hvS⟩ := hS.2 ps[i] (hps.1 _ (List.getElem_mem i.2))
    exact Finset.one_le_card.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hv⟩⟩
  have hdisj : (Set.univ : Set (Fin ps.length)).PairwiseDisjoint H := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun v hvi hvj => ?_
    exact hps.2 i j hij v (Finset.mem_filter.mp hvi).2 (Finset.mem_filter.mp hvj).2
  have hU : Finset.univ.biUnion H ⊆ S'' := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hvi).1
  have hsum : ∑ i, (H i).card = (Finset.univ.biUnion H).card :=
    (Finset.card_biUnion fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij).symm
  have hge : ps.length ≤ ∑ i, (H i).card := by
    calc ps.length = ∑ _i : Fin ps.length, 1 := by simp
      _ ≤ ∑ i, (H i).card := Finset.sum_le_sum fun i _ => hne i
  have hle := Finset.card_le_card hU
  have hone : ∀ i, (H i).card = 1 := by
    intro i
    by_contra hi
    have h2 : 2 ≤ (H i).card := by have := hne i; wr_omega
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (H j).card) (Finset.mem_univ i)
    have h3 : (Finset.univ.erase i).card ≤ ∑ j ∈ Finset.univ.erase i, (H j).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun j _ => hne j
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h3
    have : 0 < ps.length := Fin.pos i
    wr_omega
  have hEq : Finset.univ.biUnion H = S'' :=
    Finset.eq_of_subset_of_card_le hU (by wr_omega)
  refine ⟨fun P hP u hu v hv huS hvS => ?_, fun s hs => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
    have h1 : u ∈ H ⟨i, hi⟩ := Finset.mem_filter.mpr ⟨huS, hu⟩
    have h2 : v ∈ H ⟨i, hi⟩ := Finset.mem_filter.mpr ⟨hvS, hv⟩
    exact Finset.card_le_one.mp (hone ⟨i, hi⟩).le u h1 v h2
  · rw [← hEq] at hs
    obtain ⟨i, _, hsi⟩ := Finset.mem_biUnion.mp hs
    exact ⟨ps[i], List.getElem_mem i.2, (Finset.mem_filter.mp hsi).2⟩

/-! ## The closed set -/

/-- The split nodes `in v`, `out v` for `v` joined to a source off `S'`, and `in s` for
`s ∈ S'`. -/
def l108C (G : Graph) (V A : Set ℕ) (S'' : Finset ℕ) : SplitNode → Prop
  | .inNode v => L108Off G V A (S'' : Set ℕ) v ∨ v ∈ S''
  | .outNode v => L108Off G V A (S'' : Set ℕ) v

theorem l108_tracePath_next (f : FlowState) (n a i : ℕ)
    (h : i + 1 < (tracePath n f a).verts.length) :
    f.nextV ((tracePath n f a).verts.getD i 0) =
      some ((tracePath n f a).verts.getD (i + 1) 0) :=
  l108_trace_next f n a i h

/-- A vertex of a small separator lies on an extracted path, at some place. -/
theorem l108_on_path {f : FlowState} (hf : IsUnitFlow G V A B f) {n : ℕ} (hV : ∀ v ∈ V, v < n)
    {S'' : Finset ℕ} (hS : IsABSeparator G V A B (S'' : Set ℕ))
    (hcard : S''.card ≤ flowVal n A f) {s : ℕ} (hs : s ∈ S'') :
    ∃ a, a < n ∧ f.used a = true ∧ a ∈ A ∧ ∃ i, i < (tracePath n f a).verts.length ∧
      (tracePath n f a).verts.getD i 0 = s := by
  have hps := extractPaths_isDisjointABPaths hf hV
  obtain ⟨_, hcov⟩ := l108_hits hps hS (by rw [length_extractPaths]; exact hcard)
  obtain ⟨P, hP, hsP⟩ := hcov s hs
  simp only [extractPaths, List.mem_map] at hP
  obtain ⟨a, ha, rfl⟩ := hP
  obtain ⟨ha1, ha2, ha3⟩ := mem_flowStarts.mp ha
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hsP
  exact ⟨a, ha1, ha2, ha3, i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact e⟩

/-- The vertices of a small separator carry flow. -/
theorem l108_sep_used {f : FlowState} (hf : IsUnitFlow G V A B f) {n : ℕ} (hV : ∀ v ∈ V, v < n)
    {S'' : Finset ℕ} (hS : IsABSeparator G V A B (S'' : Set ℕ))
    (hcard : S''.card ≤ flowVal n A f) {s : ℕ} (hs : s ∈ S'') : f.used s = true := by
  obtain ⟨a, _, haU, haA, i, hi, e⟩ := l108_on_path hf hV hS hcard hs
  obtain ⟨_, _, hit⟩ := tracePath_isABPath hf hV haU haA
  obtain ⟨j, hj⟩ := hit s (by
    show s ∈ traceVerts f n a
    rw [← e, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi)
  exact l108_iterNext_used hf haU j s hj

/-- On the path of the flow from `a`, two places in a small separator are one place. -/
theorem l108_trace_uniq {f : FlowState} (hf : IsUnitFlow G V A B f) {n : ℕ} (hV : ∀ v ∈ V, v < n)
    {S'' : Finset ℕ} (hS : IsABSeparator G V A B (S'' : Set ℕ))
    (hcard : S''.card ≤ flowVal n A f) {a : ℕ} (ha : a < n) (haU : f.used a = true)
    (haA : a ∈ A) {t i : ℕ} (ht : t < (tracePath n f a).verts.length)
    (hi : i < (tracePath n f a).verts.length) (htS : (tracePath n f a).verts.getD t 0 ∈ S'')
    (hiS : (tracePath n f a).verts.getD i 0 ∈ S'') : t = i := by
  have hps := extractPaths_isDisjointABPaths hf hV
  obtain ⟨huniq, _⟩ := l108_hits hps hS (by rw [length_extractPaths]; exact hcard)
  have hP : tracePath n f a ∈ extractPaths n A f :=
    List.mem_map.mpr ⟨a, mem_flowStarts.mpr ⟨ha, haU, haA⟩, rfl⟩
  have hnd : (tracePath n f a).verts.Nodup := (tracePath_isABPath hf hV haU haA).1.1.2.1
  rw [List.getD_eq_getElem _ _ ht] at htS
  rw [List.getD_eq_getElem _ _ hi] at hiS
  have e := huniq _ hP _ (List.getElem_mem ht) _ (List.getElem_mem hi) htS hiS
  exact (List.Nodup.getElem_inj_iff hnd).mp e

/-- **The split nodes joined to a source off a small separator are closed under residual
steps**, so they hold every node reached in the residual graph. -/
theorem l108_resReach_C {f : FlowState} (hf : IsUnitFlow G V A B f) {n : ℕ}
    (hV : ∀ v ∈ V, v < n) {S'' : Finset ℕ} (hS : IsABSeparator G V A B (S'' : Set ℕ))
    (hcard : S''.card ≤ flowVal n A f) {z : SplitNode} (hz : ResReach G V A B f z) :
    l108C G V A S'' z := by
  induction hz with
  | @start v hv hA =>
    by_cases hvS : v ∈ S''
    · exact Or.inr hvS
    · exact Or.inl (L108Off.start hv hA hvS)
  | @step x y e? _ hs ih =>
    cases hs with
    | @fwdVert v hv hu =>
      rcases ih with h | h
      · exact h
      · have := l108_sep_used hf hV hS hcard h
        rw [hu] at this
        exact absurd this Bool.false_ne_true
    | @bwdEdge u v hprev =>
      have hnext : f.nextV u = some v := (hf.nextV_prevV u v).mpr hprev
      have huV : u ∈ V := hf.used_mem_V u (hf.used_of_nextV hnext).1
      obtain ⟨hlt, hj⟩ := hf.nextE_valid u v hnext
      have hadj : G.adj.Adj u v := ⟨hf.nextV_ne u v hnext, _, List.getElem_mem hlt, hj⟩
      rcases ih with hv | hvS
      · by_cases huS : u ∈ S''
        · exfalso
          obtain ⟨a, ha, haU, haA, i, hi, e⟩ := l108_on_path hf hV hS hcard huS
          obtain ⟨hAB, -, -⟩ := tracePath_isABPath hf hV haU haA
          have hne : (tracePath n f a).verts ≠ [] := hAB.1.1
          have hlast : (tracePath n f a).verts.getD ((tracePath n f a).verts.length - 1) 0 ∈ B := by
            have := hAB.2.2.1
            rw [path_last_eq_getElem hne] at this
            rw [List.getD_eq_getElem _ _ (by wr_omega)]
            exact this
          have hi1 : i + 1 < (tracePath n f a).verts.length := by
            by_contra hc
            have : i = (tracePath n f a).verts.length - 1 := by wr_omega
            rw [← this, e] at hlast
            exact hf.not_mem_B_of_nextV hnext hlast
          have hn := l108_tracePath_next f n a i hi1
          rw [e, hnext, Option.some_inj] at hn
          have hoff := l108_off_along (A := A) (S' := (S'' : Set ℕ)) (i := i + 1) hAB.1
            ((tracePath n f a).verts.length - 1 - (i + 1)) (by wr_omega) (hn ▸ hv)
            (fun t h1 h2 htS => by
              have := l108_trace_uniq hf hV hS hcard ha haU haA (t := t) (i := i) (by wr_omega) hi
                htS (e ▸ huS)
              wr_omega)
          rw [show i + 1 + ((tracePath n f a).verts.length - 1 - (i + 1)) =
            (tracePath n f a).verts.length - 1 by wr_omega] at hoff
          exact l108_off_not_sink hS hoff hlast
        · exact L108Off.step hv huV huS hadj.symm
      · obtain ⟨a, ha, haU, haA, i, hi, e⟩ := l108_on_path hf hV hS hcard hvS
        obtain ⟨hAB, hfirst, -⟩ := tracePath_isABPath hf hV haU haA
        have hne : (tracePath n f a).verts ≠ [] := hAB.1.1
        have h0 : (tracePath n f a).verts.getD 0 0 = a := by
          rw [List.getD_eq_getElem _ _ (List.length_pos_of_ne_nil hne),
            ← path_first_eq_getElem hne]
          exact hfirst
        have hi0 : i ≠ 0 := by
          rintro rfl
          rw [h0] at e
          exact hf.not_mem_A_of_prevV hprev (e ▸ haA)
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by wr_omega⟩
        have hn := l108_tracePath_next f n a i' hi
        rw [e] at hn
        have hu : (tracePath n f a).verts.getD i' 0 = u := by
          have := (hf.nextV_prevV _ v).mp hn
          rw [hprev, Option.some_inj] at this
          exact this.symm
        have hmiss : ∀ t, 0 ≤ t → t ≤ 0 + i' →
            (tracePath n f a).verts.getD t 0 ∉ (S'' : Set ℕ) := by
          intro t _ h2 htS
          have := l108_trace_uniq hf hV hS hcard ha haU haA (t := t) (i := i' + 1) (by wr_omega) hi
            htS (e ▸ hvS)
          wr_omega
        have hstart : L108Off G V A (S'' : Set ℕ) ((tracePath n f a).verts.getD 0 0) := by
          refine L108Off.start ?_ ?_ (hmiss 0 le_rfl (Nat.zero_le _))
          · rw [h0]; exact hf.used_mem_V a haU
          · rw [h0]; exact haA
        have hoff := l108_off_along (A := A) (S' := (S'' : Set ℕ)) (i := 0) hAB.1 i' (by wr_omega)
          hstart hmiss
        rw [Nat.zero_add, hu] at hoff
        exact hoff
    | @bwdVert u hu => exact Or.inl ih
    | @fwdEdge u v e huV hvV huB hvA hne he hjoin =>
      by_cases hvS : v ∈ S''
      · exact Or.inr hvS
      · exact Or.inl (L108Off.step ih hvV hvS ⟨hne, _, List.getElem_mem he, hjoin⟩)

/-- Every node found by a residual search is reached in the residual graph. -/
theorem l108_bfs_resReach {f : FlowState} {n hd : ℕ} {Qs vis par parE : List ℕ} {found : ℕ}
    (hinv : FlowBfsInv G V A B f n hd Qs vis par parE found) (hV : ∀ v ∈ V, v < n) :
    ∀ i (hi : i < Qs.length), ResReach G V A B f (SplitNode.ofNat n (Qs[i]'hi)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases (hinv.parent_ok i hi).2 with ⟨_, a, haV, haA, hx⟩ | ⟨j, hji, _, hstep⟩
    · rw [hx]
      have : SplitNode.ofNat n a = .inNode a := by
        simp [SplitNode.ofNat, hV a haV]
      rw [this]
      exact ResReach.start haV haA
    · exact ResReach.step (ih j hji (by wr_omega)) hstep

/-- **The side of a search that finds no sink is closest to the sources** (`L108Closest`). -/
theorem l108_closest_of_bfs {f : FlowState} (hf : IsUnitFlow G V A B f) {n : ℕ}
    (hV : ∀ v ∈ V, v < n) {Qs vis par parE : List ℕ}
    (hinv : FlowBfsInv G V A B f n Qs.length Qs vis par parE (n + n))
    (hval : (cutList n V (visPred n vis)).length = flowVal n A f) :
    L108Closest G V A B (cutList n V (visPred n vis)) (reachList n V (visPred n vis)) := by
  intro S'' hS hcard v hvA hvS
  rw [mem_reachList hV] at hvA
  rw [mem_cutList hV] at hvS
  obtain ⟨hvV, hvin⟩ := hvA
  have hout : visPred n vis (.outNode v) := by
    by_contra h
    exact hvS ⟨hvV, hvin, h⟩
  have hvn := hV v hvV
  obtain ⟨-, hvis⟩ := hout
  have hmem : v + n ∈ Qs := (hinv.vis_iff (v + n) (by wr_omega)).mpr hvis
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hmem
  have hr := l108_bfs_resReach hinv hV i hi
  rw [e, show SplitNode.ofNat n (v + n) = .outNode v by
    simp [SplitNode.ofNat, show ¬ v + n < n by wr_omega]] at hr
  exact l108_resReach_C hf hV hS (hval ▸ hcard) hr

end MinorDecomp.Flow
