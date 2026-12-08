module

public import MinorDecomp.Flow.L108Closest
public import MinorDecomp.Flow.Corollaries
import MinorDecomp.Wram.FastArithHook

/-!
# The growth of the fan cut, in graph terms (a step of `splitEntry`)

The witness step of Lemma 10.8 grows a connected set `P ∋ z` in a connected
graph `G[V_H]` until the minimum cut between `P` and the targets `T` has `k` vertices. The program
`l108MinSide` does it with `disjointPaths` from `T` to `P` (`l108DisjointPaths_meetsX`). This file
proves what each round needs.

* One round (`L108Round`): the answer of `disjointPaths` from `T` to `P`: a cut `S` with `|S|`
  disjoint paths, its side `W` (the part on the side of `T`), closest to `T`. The source side is
  `l108F V_H S W`: the vertices of `V_H` off `W`, and `S`.
* The output (`L108MinSideOut`, the conclusion of `largestMinSourceSide`), when `|S| = k`
  (`l108_round_out`).
* The next round, when `|S| < k` (`l108_round_next`): a vertex `w` of `W` off `S` next to the source
  side. With `P' = l108F V_H S W ∪ {w}`, the cut has at most `|S| + 1` vertices, and at least
  `|S| + 1`, since `W` is closest to `T` (`L108Closest`). So there are at most `k` rounds.
-/

@[expose] public section

namespace MinorDecomp

open Flow

/-- **The output of the fan cut**: the conclusion of `largestMinSourceSide` (`DiskSplitPrep.lean`)
for the set `A` and the cut `S`. -/
def L108MinSideOut (G : Graph) (V_H T : Finset ℕ) (z k : ℕ) (A S : Finset ℕ) : Prop :=
  z ∈ A ∧ S ⊆ A ∧ A ⊆ V_H ∧ S.card = k ∧ (G.adj.induce (A : Set ℕ)).Connected ∧
    (∀ t ∈ T, t ∈ A → t ∈ S) ∧ (∀ u ∈ A \ S, ∀ v ∈ V_H \ A, ¬ G.adj.Adj u v) ∧
    G.HasDisjointPathsIn ((V_H \ A) ∪ S) S T k

theorem l108_sep_swap {G : Graph} {V X Y S : Finset ℕ} (h : G.IsSeparatorIn V X Y S) :
    G.IsSeparatorIn V Y X S := by
  rw [Graph.isSeparatorIn_iff_walk] at h ⊢
  refine ⟨h.1, fun u hu v hv p hp => ?_⟩
  have hp' : ∀ y ∈ p.reverse.support, y ∈ V := fun y hy => by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
    exact hp y hy
  obtain ⟨x, hx, hxS⟩ := h.2 v hv u hu p.reverse hp'
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
  exact ⟨x, hx, hxS⟩

/-- **The source side is connected**. The proof is that of
`maxSourceSide_connected` (`DiskSplitPrep.lean`) for any side `A` with the five properties of a
source side: a part of `A` away from `P` would meet `S`, and dropping that part of `S` would give a
smaller separator. -/
theorem l108_side_connected {G : Graph} {V_H P T S A : Finset ℕ}
    (hP_sub : P ⊆ V_H) (hV_conn : (G.adj.induce (V_H : Set ℕ)).Connected)
    (hP_conn : (G.adj.induce (P : Set ℕ)).Connected)
    (hS_min : G.IsMinSeparatorIn V_H P T S) (hPA : P ⊆ A) (hAV : A ⊆ V_H)
    (hTA : ∀ t ∈ T, t ∈ A → t ∈ S) (hnoEdge : ∀ u ∈ A \ S, ∀ v ∈ V_H \ A, ¬ G.adj.Adj u v) :
    (G.adj.induce (A : Set ℕ)).Connected := by
  classical
  obtain ⟨⟨p0, hp0⟩⟩ := hP_conn.nonempty
  let C_P : Finset ℕ := A.filter fun v =>
    ∃ hv : v ∈ A, (G.adj.induce (A : Set ℕ)).Reachable ⟨p0, hPA hp0⟩ ⟨v, hv⟩
  have hCP_sub_A : C_P ⊆ A := Finset.filter_subset _ _
  have hP_sub_CP : P ⊆ C_P := fun u hu => Finset.mem_filter.mpr ⟨hPA hu, hPA hu, by
    obtain ⟨w⟩ := hP_conn.preconnected ⟨p0, hp0⟩ ⟨u, hu⟩
    let hom : G.adj.induce (P : Set ℕ) →g G.adj.induce (A : Set ℕ) :=
      ⟨fun x => ⟨x.1, hPA x.2⟩, fun h => h⟩
    exact ⟨w.map hom⟩⟩
  -- A walk in `G[V_H]` from `a ∈ X` to `b ∉ X` has an edge `(u, v)` with `u ∈ X`, `v ∈ V_H \ X`.
  have hexit : ∀ {X : Finset ℕ} {a b : ℕ} (w : G.adj.Walk a b),
      (∀ t ∈ w.support, t ∈ V_H) → a ∈ X → b ∉ X →
      ∃ u ∈ w.support, ∃ v ∈ w.support, u ∈ X ∧ v ∈ V_H \ X ∧ G.adj.Adj u v := by
    intro X a b w
    induction w with
    | nil => intro _ ha hb; exact (hb ha).elim
    | @cons x0 x1 y0 h01 rest ihw =>
      intro hwV hx0 hy0
      by_cases hx1 : x1 ∈ X
      · obtain ⟨u, hu, v, hv, huX, hvX, huv⟩ :=
          ihw (fun t ht => hwV t (List.mem_cons_of_mem _ ht)) hx1 hy0
        exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, huX, hvX, huv⟩
      · exact ⟨x0, List.mem_cons_self .., x1, List.mem_cons_of_mem _ rest.start_mem_support,
          hx0, Finset.mem_sdiff.mpr ⟨hwV x1 (List.mem_cons_of_mem _ rest.start_mem_support), hx1⟩,
          h01⟩
  -- `A ⊆ C_P`: otherwise `S' := S ∩ C_P` is a smaller `(P, T)`-separator.
  have hA_sub_CP : A ⊆ C_P := by
    by_contra hnot
    obtain ⟨y, hyA, hy_notCP⟩ := Finset.not_subset.mp hnot
    let S' : Finset ℕ := S ∩ C_P
    -- Step 1: `S'` is a `(P, T)`-separator in `G[V_H]`.
    have hS'_sep : G.IsSeparatorIn V_H P T S' := by
      rw [Graph.isSeparatorIn_iff_walk]
      refine ⟨(Finset.inter_subset_left).trans hS_min.1.1, fun a ha b hb w hwV => ?_⟩
      by_cases hbCP : b ∈ C_P
      · exact ⟨b, w.end_mem_support, Finset.mem_inter.mpr ⟨hTA b hb (hCP_sub_A hbCP), hbCP⟩⟩
      · obtain ⟨u, hu_supp, v, _, huCP, hv_sdiff, huv⟩ := hexit w hwV (hP_sub_CP ha) hbCP
        obtain ⟨hvV, hv_notCP⟩ := Finset.mem_sdiff.mp hv_sdiff
        have hv_notA : v ∉ A := fun hvA => by
          obtain ⟨_, huA, hreach⟩ := Finset.mem_filter.mp huCP
          exact hv_notCP (Finset.mem_filter.mpr
            ⟨hvA, hvA, hreach.trans (SimpleGraph.Adj.reachable huv)⟩)
        have huS : u ∈ S := by
          by_contra hu_notS
          exact hnoEdge u (Finset.mem_sdiff.mpr ⟨hCP_sub_A huCP, hu_notS⟩) v
            (Finset.mem_sdiff.mpr ⟨hvV, hv_notA⟩) huv
        exact ⟨u, hu_supp, Finset.mem_inter.mpr ⟨huS, huCP⟩⟩
    -- Step 2: `S'.card < S.card`. A walk from `y ∈ A \ C_P` to `p0 ∈ C_P` in `G[V_H]` leaves
    -- `A \ C_P` through `S \ C_P`.
    obtain ⟨q_ind⟩ := hV_conn.preconnected ⟨y, hAV hyA⟩ ⟨p0, hP_sub hp0⟩
    let hom : G.adj.induce (V_H : Set ℕ) →g G.adj := ⟨Subtype.val, fun h => h⟩
    let q := q_ind.map hom
    have hqV : ∀ t ∈ q.support, t ∈ V_H := fun t ht => by
      rw [SimpleGraph.Walk.support_map, List.mem_map] at ht; obtain ⟨x, _, rfl⟩ := ht; exact x.2
    obtain ⟨u, _, v, _, hu_sdiff, hv_sdiff, huv⟩ :=
      hexit q hqV (Finset.mem_sdiff.mpr ⟨hyA, hy_notCP⟩)
        (fun h => (Finset.mem_sdiff.mp h).2 (hP_sub_CP hp0))
    obtain ⟨huA, hu_notCP⟩ := Finset.mem_sdiff.mp hu_sdiff
    obtain ⟨hvV, hv_notAC⟩ := Finset.mem_sdiff.mp hv_sdiff
    have hv_notA : v ∉ A := fun hvA => by
      have hvCP : v ∈ C_P := by by_contra h; exact hv_notAC (Finset.mem_sdiff.mpr ⟨hvA, h⟩)
      obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp hvCP
      exact hu_notCP (Finset.mem_filter.mpr
        ⟨huA, huA, hreach.trans (SimpleGraph.Adj.reachable huv.symm)⟩)
    have huS : u ∈ S := by
      by_contra hu_notS
      exact hnoEdge u (Finset.mem_sdiff.mpr ⟨huA, hu_notS⟩) v
        (Finset.mem_sdiff.mpr ⟨hvV, hv_notA⟩) huv
    have hlt : S'.card < S.card := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset Finset.inter_subset_left |>.mpr
        ⟨u, huS, fun h => hu_notCP (Finset.mem_inter.mp h).2⟩)
    have hle := hS_min.2 S' hS'_sep
    wr_omega
  have : Nonempty (A : Set ℕ) := ⟨⟨p0, hPA hp0⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  have hrx := (Finset.mem_filter.mp (hA_sub_CP hx)).2.2
  have hry := (Finset.mem_filter.mp (hA_sub_CP hy)).2.2
  exact hrx.symm.trans hry

/-- **The cut has `k` disjoint paths to the targets on the far side**. The
proof is that of `largestMinSourceSide` (`DiskSplitPrep.lean`): a separator of `S` from `T` on the
far side also separates `P` from `T`, since a walk from `P` leaves `A` through `S`. -/
theorem l108_side_paths {G : Graph} {V_H P T S A : Finset ℕ} {k : ℕ} (hS_card : S.card = k)
    (hS_min : G.IsMinSeparatorIn V_H P T S) (hPA : P ⊆ A)
    (hTA : ∀ t ∈ T, t ∈ A → t ∈ S) (hnoEdge : ∀ u ∈ A \ S, ∀ v ∈ V_H \ A, ¬ G.adj.Adj u v) :
    G.HasDisjointPathsIn ((V_H \ A) ∪ S) S T k := by
  classical
  rw [Graph.menger_in]
  intro S' hS'
  -- `S'` is also a `(P, T)`-separator in `G[V_H]`.
  have hS'_sub : S' ⊆ V_H := hS'.1.trans (Finset.union_subset Finset.sdiff_subset hS_min.1.1)
  have hS'_P : G.IsSeparatorIn V_H P T S' := by
    rw [Graph.isSeparatorIn_iff_walk]
    refine ⟨hS'_sub, fun a ha b hb w hwV => ?_⟩
    -- Walk along `w` to its last vertex in `A`. Every vertex after it is in `V_H \ A`, so that
    -- last vertex is in `S`.
    have hex_suf : ∀ n, ∀ {x y : ℕ} (q : G.adj.Walk x y), q.length = n →
        (∀ t ∈ q.support, t ∈ V_H) →
        x ∈ A → y ∈ T → ∃ s ∈ S, ∃ r : G.adj.Walk s y,
          (∀ t ∈ r.support, t ∈ q.support) ∧ ∀ t ∈ r.support, t ∈ (V_H \ A) ∪ S := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        intro x y q hlen hqV hx hy
        cases q with
        | nil =>
          have hxS := hTA x hy hx
          exact ⟨x, hxS, .nil, fun _ h => h, fun t ht => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
            subst ht
            exact Finset.mem_union_right _ hxS⟩
        | @cons _ x1 _ h01 rest =>
          by_cases hx1A : x1 ∈ A
          · obtain ⟨s, hsS, r, hr_sub, hr_in⟩ := ihn rest.length (by simp [← hlen]) rest rfl
              (fun t ht => hqV t (List.mem_cons_of_mem _ ht)) hx1A hy
            exact ⟨s, hsS, r, fun t ht => List.mem_cons_of_mem _ (hr_sub t ht), hr_in⟩
          · have hxS : x ∈ S := by
              by_contra hnot
              exact hnoEdge x (Finset.mem_sdiff.mpr ⟨hx, hnot⟩) x1
                (Finset.mem_sdiff.mpr
                  ⟨hqV x1 (List.mem_cons_of_mem _ rest.start_mem_support), hx1A⟩) h01
            by_cases hre : ∃ u ∈ rest.support, u ∈ A
            · obtain ⟨u, hu_supp, huA⟩ := hre
              let rest' := rest.dropUntil u hu_supp
              have hlen_lt : rest'.length < n := by
                have hle : rest'.length ≤ rest.length := by
                  have hspec := congrArg SimpleGraph.Walk.length (rest.take_spec hu_supp)
                  rw [SimpleGraph.Walk.length_append] at hspec; dsimp only [rest']; wr_omega
                simp only [SimpleGraph.Walk.length_cons] at hlen; wr_omega
              obtain ⟨s, hsS, r, hr_sub, hr_in⟩ := ihn rest'.length hlen_lt rest' rfl
                (fun t ht => hqV t (List.mem_cons_of_mem _
                  (rest.support_dropUntil_subset_support hu_supp ht))) huA hy
              exact ⟨s, hsS, r, fun t ht => List.mem_cons_of_mem _
                (rest.support_dropUntil_subset_support hu_supp (hr_sub t ht)), hr_in⟩
            · push Not at hre
              refine ⟨x, hxS, .cons h01 rest, fun _ h => h, fun t ht => ?_⟩
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact Finset.mem_union_right _ hxS
              · exact Finset.mem_union_left _
                  (Finset.mem_sdiff.mpr ⟨hqV t (List.mem_cons_of_mem _ ht'), hre t ht'⟩)
    obtain ⟨s, hsS, r, hr_sub, hr_in⟩ := hex_suf w.length w rfl hwV (hPA ha) hb
    obtain ⟨x, hx_supp, hxS'⟩ := (Graph.isSeparatorIn_iff_walk.mp hS').2 s hsS b hb r hr_in
    exact ⟨x, hr_sub x hx_supp, hxS'⟩
  have := hS_min.2 S' hS'_P
  wr_omega

/-- A walk in `G[V_H]` from inside `X` to outside `X` has an edge from `X` to `V_H \ X`. -/
theorem l108_walk_exit {G : Graph} {V_H X : Finset ℕ} {a b : ℕ} (w : G.adj.Walk a b)
    (hw : ∀ t ∈ w.support, t ∈ V_H) (ha : a ∈ X) (hb : b ∉ X) :
    ∃ u ∈ X, ∃ v ∈ V_H \ X, G.adj.Adj u v := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons x0 x1 y0 h01 rest ih =>
    by_cases hx1 : x1 ∈ X
    · exact ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) hx1 hb
    · exact ⟨x0, ha, x1, Finset.mem_sdiff.mpr
        ⟨hw x1 (List.mem_cons_of_mem _ rest.start_mem_support), hx1⟩, h01⟩

/-- A walk of `G[V_H]` between two vertices of a connected `G[V_H]`. -/
theorem l108_conn_walk {G : Graph} {V_H : Finset ℕ} (hconn : (G.adj.induce (V_H : Set ℕ)).Connected)
    {a b : ℕ} (ha : a ∈ V_H) (hb : b ∈ V_H) :
    ∃ w : G.adj.Walk a b, ∀ t ∈ w.support, t ∈ V_H := by
  obtain ⟨q⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let hom : G.adj.induce (V_H : Set ℕ) →g G.adj := ⟨Subtype.val, fun h => h⟩
  refine ⟨q.map hom, fun t ht => ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at ht
  obtain ⟨x, _, rfl⟩ := ht
  exact x.2

/-! ## One round -/

/-- **One round of the growth**: the answer of `disjointPaths` from the targets `T` to `P` in
`G[V_H]` (`l108DisjointPaths_meetsX`). It gives the cut `S`, `|S|` disjoint paths, and the side `W`
of `S` on the side of `T`, closest to `T`. -/
structure L108Round (G : Graph) (V_H T P S W : Finset ℕ) : Prop where
  sep : IsABSeparator G (V_H : Set ℕ) (T : Set ℕ) (P : Set ℕ) (S : Set ℕ)
  paths : ∃ ps : List Path,
    IsDisjointABPaths G (V_H : Set ℕ) (T : Set ℕ) (P : Set ℕ) ps ∧ ps.length = S.card
  side : IsReachableSide G (V_H : Set ℕ) (T : Set ℕ) (P : Set ℕ) (S : Set ℕ) (W : Set ℕ)
  closest : ∀ S'' : Finset ℕ, IsABSeparator G (V_H : Set ℕ) (T : Set ℕ) (P : Set ℕ) (S'' : Set ℕ) →
    S''.card ≤ S.card → ∀ v ∈ W, v ∉ S → L108Off G (V_H : Set ℕ) (T : Set ℕ) (S'' : Set ℕ) v

/-- The source side of a round: the vertices of `V_H` off `W`, and the cut `S`. -/
def l108F (V_H S W : Finset ℕ) : Finset ℕ := V_H.filter fun v => v ∉ W ∨ v ∈ S

theorem mem_l108F {V_H S W : Finset ℕ} {v : ℕ} :
    v ∈ l108F V_H S W ↔ v ∈ V_H ∧ (v ∉ W ∨ v ∈ S) :=
  Finset.mem_filter

namespace L108Round

variable {G : Graph} {V_H T P S W : Finset ℕ} (hr : L108Round G V_H T P S W)
include hr

/-- The cut of a round is a minimum separator of `P` from `T`. -/
theorem min : G.IsMinSeparatorIn V_H P T S := by
  obtain ⟨ps, hps, hlen⟩ := hr.paths
  have hsep : G.IsSeparatorIn V_H T P S := isABSeparator_to_isSeparatorIn hr.sep
  have hdp := isDisjointABPaths_to_hasDisjointPathsIn hps
  refine ⟨l108_sep_swap hsep, fun S' hS' => ?_⟩
  have := Graph.card_le_of_disjointPathsIn_and_separatorIn hdp (l108_sep_swap hS')
  wr_omega

/-- The five properties of the source side `l108F V_H S W`. -/
theorem props (hPV : P ⊆ V_H) :
    P ⊆ l108F V_H S W ∧ S ⊆ l108F V_H S W ∧ l108F V_H S W ⊆ V_H ∧
      (∀ t ∈ T, t ∈ l108F V_H S W → t ∈ S) ∧
      (∀ u ∈ l108F V_H S W \ S, ∀ v ∈ V_H \ l108F V_H S W, ¬ G.adj.Adj u v) := by
  obtain ⟨hSW, hWV, hTW, hPW, hno⟩ := hr.side
  refine ⟨fun v hv => mem_l108F.mpr ⟨hPV hv, ?_⟩, fun v hv => mem_l108F.mpr ⟨hWV (hSW hv),
    Or.inr hv⟩, Finset.filter_subset _ _, fun t ht htF => ?_, fun u hu v hv huv => ?_⟩
  · by_cases hvW : v ∈ W
    · exact Or.inr (hPW v (hPV hv) hv hvW)
    · exact Or.inl hvW
  · obtain ⟨htV, h⟩ := mem_l108F.mp htF
    rcases h with h | h
    · exact absurd (hTW ⟨htV, ht⟩) h
    · exact h
  · obtain ⟨huF, huS⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvV, hvF⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨huV, hu'⟩ := mem_l108F.mp huF
    have huW : u ∉ W := by
      rcases hu' with h | h
      · exact h
      · exact absurd h huS
    have hvW : v ∈ W := by
      by_contra h
      exact hvF (mem_l108F.mpr ⟨hvV, Or.inl h⟩)
    have hvS : v ∉ S := fun h => hvF (mem_l108F.mpr ⟨hvV, Or.inr h⟩)
    exact hno v ⟨hvW, hvS⟩ u ⟨huV, huW⟩ huv.symm

/-- **The output when the cut has `k` vertices**. -/
theorem out (hPV : P ⊆ V_H) (hconn : (G.adj.induce (V_H : Set ℕ)).Connected)
    (hPc : (G.adj.induce (P : Set ℕ)).Connected) {z k : ℕ} (hz : z ∈ P) (hk : S.card = k) :
    L108MinSideOut G V_H T z k (l108F V_H S W) S := by
  obtain ⟨hPF, hSF, hFV, hTF, hno⟩ := hr.props hPV
  exact ⟨hPF hz, hSF, hFV, hk, l108_side_connected hPV hconn hPc hr.min hPF hFV hTF hno, hTF,
    hno, l108_side_paths hk hr.min hPF hTF hno⟩

/-- **A vertex next to the source side** when the cut has fewer vertices than `T`. -/
theorem exists_edge (hPV : P ⊆ V_H) (hTV : T ⊆ V_H)
    (hconn : (G.adj.induce (V_H : Set ℕ)).Connected) {z : ℕ} (hz : z ∈ P)
    (hlt : S.card < T.card) :
    ∃ u ∈ l108F V_H S W, ∃ w ∈ V_H \ l108F V_H S W, G.adj.Adj u w := by
  obtain ⟨hPF, -, -, -, -⟩ := hr.props hPV
  obtain ⟨t, htT, htS⟩ : ∃ t ∈ T, t ∉ S := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun t ht => h t ht)
    wr_omega
  have htW : t ∈ W := hr.side.2.2.1 ⟨hTV htT, htT⟩
  have htF : t ∉ l108F V_H S W := by
    intro h
    rcases (mem_l108F.mp h).2 with h' | h'
    · exact h' htW
    · exact htS h'
  obtain ⟨w, hw⟩ := l108_conn_walk hconn (hPV hz) (hTV htT)
  exact l108_walk_exit w hw (hPF hz) htF

/-- **The next round**: add a vertex `w` of `V_H` next to the source side. The
cut of the new set has `|S| + 1` vertices: `S ∪ {w}` is a separator, and a separator with at most
`|S|` vertices would leave `w` joined to `T`, since `W` is closest to `T`. -/
theorem next (hPV : P ⊆ V_H) (hconn : (G.adj.induce (V_H : Set ℕ)).Connected)
    (hPc : (G.adj.induce (P : Set ℕ)).Connected) {z : ℕ} (hz : z ∈ P) {u w : ℕ}
    (hu : u ∈ l108F V_H S W) (hw : w ∈ V_H \ l108F V_H S W) (hadj : G.adj.Adj u w) :
    z ∈ insert w (l108F V_H S W) ∧ insert w (l108F V_H S W) ⊆ V_H ∧
      (G.adj.induce ((insert w (l108F V_H S W) : Finset ℕ) : Set ℕ)).Connected ∧
      IsABSeparator G (V_H : Set ℕ) (T : Set ℕ) ((insert w (l108F V_H S W) : Finset ℕ) : Set ℕ)
        ((insert w S : Finset ℕ) : Set ℕ) ∧
      (insert w S).card = S.card + 1 ∧
      ∀ S'' : Finset ℕ, IsABSeparator G (V_H : Set ℕ) (T : Set ℕ)
        ((insert w (l108F V_H S W) : Finset ℕ) : Set ℕ) (S'' : Set ℕ) →
        S.card + 1 ≤ S''.card := by
  classical
  obtain ⟨hPF, hSF, hFV, hTF, hno⟩ := hr.props hPV
  obtain ⟨hSW, hWV, hTW, hPW, hnoW⟩ := hr.side
  wr_set F := l108F V_H S W with hFdef
  obtain ⟨hwV, hwF⟩ := Finset.mem_sdiff.mp hw
  have hwW : w ∈ W := by
    by_contra h
    exact hwF (mem_l108F.mpr ⟨hwV, Or.inl h⟩)
  have hwS : w ∉ S := fun h => hwF (hSF h)
  have hFc := l108_side_connected hPV hconn hPc hr.min hPF hFV hTF hno
  refine ⟨Finset.mem_insert_of_mem (hPF hz), Finset.insert_subset hwV hFV, ?_, ?_,
    Finset.card_insert_of_notMem hwS, ?_⟩
  · -- connected: `w` is next to `u ∈ F`
    have hsub : F ⊆ insert w F := Finset.subset_insert w F
    have : Nonempty ((insert w F : Finset ℕ) : Set ℕ) := ⟨⟨u, by simp [hu]⟩⟩
    have hreach : ∀ x : ((insert w F : Finset ℕ) : Set ℕ),
        (G.adj.induce ((insert w F : Finset ℕ) : Set ℕ)).Reachable ⟨u, by simp [hu]⟩ x := by
      rintro ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact SimpleGraph.Adj.reachable hadj
      · obtain ⟨q⟩ := hFc.preconnected ⟨u, hu⟩ ⟨x, hxF⟩
        let hom : G.adj.induce (F : Set ℕ) →g G.adj.induce ((insert w F : Finset ℕ) : Set ℕ) :=
          ⟨fun y => ⟨y.1, hsub y.2⟩, fun h => h⟩
        exact ⟨q.map hom⟩
    exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩
  · -- `S ∪ {w}` separates
    refine ⟨fun v hv => ?_, fun Q hQ => ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact hwV
      · exact hWV (hSW hvS)
    obtain ⟨hQp, hQf, hQl, -, -⟩ := hQ
    have hne := hQp.1
    have hlpos := List.length_pos_of_ne_nil hne
    have hlast : Q.verts.getD (Q.verts.length - 1) 0 = Q.last := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), path_last_eq_getElem hne]
    have hlastmem : Q.last ∈ Q.verts := path_last_mem hne
    rcases Finset.mem_insert.mp hQl with hlw | hlF
    · exact ⟨w, hlw ▸ hlastmem, Finset.mem_insert_self w S⟩
    by_cases hlS : Q.last ∈ S
    · exact ⟨Q.last, hlastmem, Finset.mem_insert_of_mem hlS⟩
    have hlW : Q.last ∉ W := by
      rcases (mem_l108F.mp hlF).2 with h | h
      · exact h
      · exact absurd h hlS
    have hfirstW : Q.verts.getD 0 0 ∈ W := by
      have h0 : Q.verts.getD 0 0 = Q.first := by
        rw [List.getD_eq_getElem _ _ hlpos, path_first_eq_getElem hne]
      rw [h0]
      exact hTW ⟨hQp.2.2.2.1 _ (path_first_mem hne), hQf⟩
    have hex : ∃ j, j < Q.verts.length ∧ Q.verts.getD j 0 ∉ W :=
      ⟨Q.verts.length - 1, by wr_omega, hlast ▸ hlW⟩
    let j := Nat.find hex
    obtain ⟨hj, hjW⟩ := Nat.find_spec hex
    have hj0 : j ≠ 0 := fun h => by
      have : Q.verts.getD j 0 ∉ W := hjW
      rw [h] at this
      exact this hfirstW
    have hprev : Q.verts.getD (j - 1) 0 ∈ W := by
      by_contra h
      exact Nat.find_min hex (show j - 1 < j by wr_omega) ⟨by wr_omega, h⟩
    have hadj' := l108_path_adj hQp (t := j - 1) (by wr_omega)
    rw [show j - 1 + 1 = j by wr_omega] at hadj'
    have hprevS : Q.verts.getD (j - 1) 0 ∈ S := by
      by_contra h
      have hjV : Q.verts.getD j 0 ∈ V_H := by
        have := hQp.2.2.2.1 (Q.verts.getD j 0) (by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
        exact this
      exact hnoW _ ⟨hprev, h⟩ _ ⟨hjV, hjW⟩ hadj'
    refine ⟨_, ?_, Finset.mem_insert_of_mem hprevS⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.getElem_mem _
  · -- at least `|S| + 1`: `W` is closest to `T`
    intro S'' hS''
    by_contra hlt
    push Not at hlt
    have hP : IsABSeparator G (V_H : Set ℕ) (T : Set ℕ) (P : Set ℕ) (S'' : Set ℕ) := by
      refine ⟨hS''.1, fun Q hQ => ?_⟩
      have hQl : Q.last ∈ ((insert w F : Finset ℕ) : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hPF hQ.2.2.1))
      obtain ⟨Q', hQ', hsub⟩ := exists_isABPath_of_path hQ.1 hQ.2.1 hQl
      obtain ⟨v, hv, hvS⟩ := hS''.2 Q' hQ'
      exact ⟨v, hsub v hv, hvS⟩
    have hoff := hr.closest S'' hP (by wr_omega) w hwW hwS
    exact l108_off_not_sink hS'' hoff (by simp)

end L108Round

/-- **The first round** starts from `P = {z}`. -/
theorem l108_round_first {G : Graph} {V_H T : Finset ℕ} {z : ℕ} (hz : z ∈ V_H) :
    ({z} : Finset ℕ) ⊆ V_H ∧ (G.adj.induce (({z} : Finset ℕ) : Set ℕ)).Connected ∧
      IsABSeparator G (V_H : Set ℕ) (T : Set ℕ) (({z} : Finset ℕ) : Set ℕ)
        (({z} : Finset ℕ) : Set ℕ) := by
  refine ⟨Finset.singleton_subset_iff.mpr hz, ?_, ⟨fun v hv => ?_, fun Q hQ => ?_⟩⟩
  · have : Nonempty ((({z} : Finset ℕ) : Set ℕ)) := ⟨⟨z, by simp⟩⟩
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      subst ha; subst hb; exact .refl _⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hv
    exact hv ▸ hz
  · exact ⟨Q.last, path_last_mem hQ.1.1, hQ.2.2.1⟩

end MinorDecomp
