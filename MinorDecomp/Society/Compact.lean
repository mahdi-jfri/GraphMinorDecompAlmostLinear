module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.Exchange
public import MinorDecomp.Society.LinkedBag
public import MinorDecomp.Wram.ComponentsOff
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.4 (Replacing components by bounded graphs) — mathematical part

This file formalizes and proves the mathematical part of **Lemma 8.4 (Replacing components by
bounded graphs)** from Section 8 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

> **Lemma 8.4 (Replacing components by bounded graphs).** Let `(G, Ω)` be a society and let `k` be
> an integer of at least four. Use `s` for the input size `‖G‖ + 2`. In `O_k(s^{1+o(1)})` time,
> compute a graph `J` by replacing each component off a vertex set `R` containing `Ω`. For each
> component, let `S` be its attachment set in `R`. The replacement uses these same attachment
> vertices, and `|S| < k` by the linked-bag construction in Lemma 8.2. The replacement has
> computably bounded order `m(k)` and preserves all disjoint terminal partitions on `S`. It is a
> clique on the attachment set or a connected graph with an interior component adjacent to every
> attachment vertex. Any at most `k` vertices of `R` link disjointly to `Ω` in `J`.

Following the paper's proof step by step:
1. Take a linked bag `R ⊇ Ω` from Lemma 8.2 (`lemma_8_2_a`), so every component `C` of `G - R` has
   terminal set `S = N_G(C) ⊆ R` of size `|S| < k` and any at most `k` society vertices of `R` link
   disjointly to `Ω` in `G`.
2. For each component `C` of `G - R`, form its piece `P_C` on `C ∪ S` keeping all edges of `G` with
   at least one end in `C`.
3. If `|S| ≤ 3`, replace `P_C` by a terminal clique `portCliqueGraph |S|`: every terminal partition
   on `S` has at most one nonsingleton block, which can be joined through `C` avoiding all other
   terminals (`small_port_piece_terminalFolio_eq_clique`).
4. If `4 ≤ |S| < k`, choose one private neighbour `x_v ∈ C` for each terminal `v ∈ S` (identifying
   repeated names), name `X_C = S ∪ {x_v | v ∈ S}` (`|X_C| ≤ 2|S| < 2k`), and invoke the graph
   request guarantee of `RootedMinor` (from `RootedMinorContract`) on
   `(P_C, X_C)` to obtain a simple graph `H₀` of order at most `m(|X_C|)` preserving named
   adjacencies and terminal partitions on `X_C`.
   - With all terminals blocked, the protected private neighbours `{x_v | v ∈ S}` are joined by `C`
     in one tree, so they lie in a single private component `D₀` of `H₀ - S`, adjacent to every
     terminal `v ∈ S` via the preserved named edges `v x_v`.
   - Discard every private component of `H₀ - S` with no terminal neighbour
     (`trimNoPortComps H₀ |S|`, keeping precisely the vertices reachable from some terminal in `H₀`)
     and forget the extra names. This preserves all terminal partitions on `S` and leaves a
     connected graph of order at most `m(|X_C|)` with a private component adjacent to every terminal
     (`trimNoPortComps_spec`).
5. Assemble `J` from `G[R]` (renumbered on `0, …, |R| - 1`) and the replacement pieces. By Lemma
   14.2 (`lemma_14_2_terminalPartitions`), replacing pieces with identical terminal partitions
   preserves every terminal partition on global names inside `R`, and hence preserves `k`-linkages
   from any `S ⊆ R` (`|S| ≤ k`) to `Ω` (`hasDisjointPaths_of_compaction`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Computable replacement order bound -/

/-- Monotone computable order bound `max 3 (sup_{a < 2k} m a)` for Lemma 8.4 from the replacement
order bound `m` of `RootedMinorContract`. -/
def compactOrderBound (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  max 3 ((Finset.range (2 * k)).sup m)

theorem three_le_compactOrderBound (m : ℕ → ℕ) (k : ℕ) : 3 ≤ compactOrderBound m k :=
  le_max_left _ _

theorem le_compactOrderBound {m : ℕ → ℕ} {k a : ℕ} (ha : a < 2 * k) :
    m a ≤ compactOrderBound m k :=
  le_trans (Finset.le_sup (f := m) (Finset.mem_range.mpr ha)) (le_max_right _ _)

private def supRange (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (supRange m n) (m n)

private lemma supRange_eq_finset_sup (m : ℕ → ℕ) (n : ℕ) :
    supRange m n = (Finset.range n).sup m := by
  induction n with
  | zero => simp [supRange]
  | succ n ih =>
    rw [supRange, Finset.range_add_one, Finset.sup_insert, ← ih, max_comm]

private lemma computable_max_fn {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun n => max (f n) (g n)) := by
  have hmax : ∀ a b : ℕ, max a b = a + (b - a) := fun a b => by wr_omega
  have heq : (fun n => max (f n) (g n)) = fun n => f n + (g n - f n) := by
    funext n; exact hmax (f n) (g n)
  rw [heq]
  exact Primrec.nat_add.to_comp.comp hf (Primrec.nat_sub.to_comp.comp hg hf)

private lemma computable_supRange {m : ℕ → ℕ} (hm : Computable m) :
    Computable (supRange m) := by
  have hstep : Computable (fun p : ℕ × ℕ => max p.2 (m p.1)) := by
    have hmax : ∀ a b : ℕ, max a b = a + (b - a) := fun a b => by wr_omega
    have heq : (fun p : ℕ × ℕ => max p.2 (m p.1)) = fun p => p.2 + (m p.1 - p.2) := by
      funext p; exact hmax p.2 (m p.1)
    rw [heq]
    exact Primrec.nat_add.to_comp.comp Computable.snd
      (Primrec.nat_sub.to_comp.comp (hm.comp Computable.fst) Computable.snd)
  have hrec : Computable (fun k : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => max ih (m n)) k) :=
    Computable.nat_rec Computable.id (Computable.const 0)
      ((hstep.comp Computable.snd).to₂)
  have heq : supRange m = fun k => Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => max ih (m n)) k := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih => simp [supRange, ih]
  rw [heq]
  exact hrec

/-- If `m` is computable, then `compactOrderBound m` is computable. -/
theorem computable_compactOrderBound {m : ℕ → ℕ} (hm : Computable m) :
    Computable (compactOrderBound m) := by
  have heq : compactOrderBound m = fun k => max 3 (supRange m (2 * k)) := by
    funext k; simp [compactOrderBound, supRange_eq_finset_sup]
  rw [heq]
  exact computable_max_fn (Computable.const 3)
    ((computable_supRange hm).comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))

/-! ## Replacement piece shapes (terminal clique or full-private-component connected graph) -/

/-- `H` is a terminal clique on `s` terminals `{0, …, s - 1}`: simple, order `s`, and every pair of
distinct terminals is adjacent. -/
def IsPortClique (H : Graph) (s : ℕ) : Prop :=
  H.IsSimple ∧ H.n = s ∧ ∀ u < s, ∀ v < s, u ≠ v → H.adj.Adj u v

/-- `H` is a connected simple graph with terminals `{0, …, s - 1}` and a private connected component
`D` of `H - {0, …, s - 1}` adjacent to every terminal `p < s`. -/
def HasFullPrivateComp (H : Graph) (s : ℕ) : Prop :=
  H.IsSimple ∧ s ≤ H.n ∧
  H.IsConnectedSet (Finset.range H.n : Set ℕ) ∧
  ∃ D : Finset ℕ, D.Nonempty ∧ D ⊆ Finset.range H.n \ Finset.range s ∧
    H.IsConnectedSet (D : Set ℕ) ∧
    (∀ u ∈ D, ∀ v < H.n, s ≤ v → H.adj.Adj u v → v ∈ D) ∧
    (∀ p < s, ∃ u ∈ D, H.adj.Adj u p)

/-- The concrete terminal clique graph on `s` vertices `{0, …, s - 1}`. -/
def portCliqueGraph (s : ℕ) : Graph where
  n := s
  edges := cliqueEdges 0 s

theorem portCliqueGraph_isSimple (s : ℕ) : (portCliqueGraph s).IsSimple := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [portCliqueGraph, mem_cliqueEdges_iff] at he
    obtain ⟨i, j, hij, hj, rfl⟩ := he
    simp only [Nat.zero_add]; exact ⟨lt_trans hij hj, hj⟩
  · intro e he
    rw [portCliqueGraph, mem_cliqueEdges_iff] at he
    obtain ⟨i, j, hij, _, rfl⟩ := he
    simp only [Nat.zero_add]; wr_omega
  · -- No duplicate undirected edges in `cliqueEdges 0 s`.
    unfold portCliqueGraph cliqueEdges
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.map_map]
      refine ((List.nodup_range (n := s)).sublist (List.drop_sublist (i + 1) _)).map ?_
      intro a b hab
      simp only [Function.comp_apply, Nat.zero_add, Sym2.eq_iff] at hab
      rcases hab with ⟨_, rfl⟩ | ⟨h1, h2⟩
      · rfl
      · exact h2.trans h1
    · refine List.nodup_range.pairwise_of_forall_ne (fun i _ j _ hij => ?_)
      intro x hxi hxj
      rw [List.mem_map] at hxi hxj
      obtain ⟨e₁, he₁, rfl⟩ := hxi
      obtain ⟨e₂, he₂, hEq⟩ := hxj
      rw [List.mem_map] at he₁ he₂
      obtain ⟨k₁, hk₁, rfl⟩ := he₁
      obtain ⟨k₂, hk₂, rfl⟩ := he₂
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hk₁
      obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hk₂
      simp only [Nat.zero_add] at hEq
      have hi1 : i < ((List.range s).drop (i + 1))[a]'ha := by
        have hlt : i + 1 + a < s := by simp at ha; wr_omega
        rw [List.getElem_drop, List.getElem_range]; wr_omega
      have hj2 : j < ((List.range s).drop (j + 1))[b]'hb := by
        have hlt : j + 1 + b < s := by simp at hb; wr_omega
        rw [List.getElem_drop, List.getElem_range]; wr_omega
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hA, _⟩ | ⟨hA, hB⟩
      · exact hij hA.symm
      · wr_omega

theorem portCliqueGraph_adj_iff {s u v : ℕ} :
    (portCliqueGraph s).adj.Adj u v ↔ u < s ∧ v < s ∧ u ≠ v := by
  constructor
  · rintro ⟨hne, e, he, hj⟩
    rw [portCliqueGraph, mem_cliqueEdges_iff] at he
    obtain ⟨i, j, hij, hjlt, rfl⟩ := he
    simp only [Nat.zero_add] at hj
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨lt_trans hij hjlt, hjlt, hne⟩
    · exact ⟨hjlt, lt_trans hij hjlt, hne⟩
  · rintro ⟨hu, hv, hne⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(u, v), (mem_cliqueEdges_iff (base := 0)).mpr ⟨u, v, hlt, hv, by simp⟩,
        Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), (mem_cliqueEdges_iff (base := 0)).mpr ⟨v, u, hgt, hu, by simp⟩,
        Or.inr ⟨rfl, rfl⟩⟩

theorem portCliqueGraph_isPortClique (s : ℕ) : IsPortClique (portCliqueGraph s) s :=
  ⟨portCliqueGraph_isSimple s, rfl, fun _ hu _ hv hne => portCliqueGraph_adj_iff.mpr ⟨hu, hv, hne⟩⟩

/-! ## Small-terminal (`|S| ≤ 3`) preservation of terminal partitions -/

/-- A terminal clique on `s` vertices realizes every terminal partition on `Finset.range s`. -/
theorem portCliqueGraph_realizes_all (s : ℕ) (T : TerminalPartition (Finset.range s)) :
    T.Realizes (portCliqueGraph s) := by
  refine ⟨id, fun b hb v hv => Finset.mem_range.mp (T.subset b hb hv), fun b hb => ?_,
    fun b₁ hb₁ b₂ hb₂ hne => T.pairwiseDisjoint hb₁ hb₂ hne,
    fun b hb => Finset.inter_eq_left.mpr (T.subset b hb)⟩
  obtain ⟨v₀, hv₀⟩ := T.nonempty b hb
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hx : x.1 < s := Finset.mem_range.mp (T.subset b hb x.2)
    have hy : y.1 < s := Finset.mem_range.mp (T.subset b hb y.2)
    have hadj : ((portCliqueGraph s).adj.induce (b : Set ℕ)).Adj x y :=
      portCliqueGraph_adj_iff.mpr ⟨hx, hy, hne⟩
    exact hadj.reachable

/-- In a valid graph `P` with `s ≤ 3` terminals `{0, …, s - 1}` and a connected private set `C`
disjoint from `{0, …, s - 1}` adjacent to every terminal `i < s`, every terminal partition on
`Finset.range s` is realized (proof of Lemma 8.4: "For `|S| ≤ 3` use one
separately owned terminal clique: every partition has at most one nonsingleton block, which can be
joined through the component avoiding all other terminals"). -/
theorem small_port_piece_realizes_all {P : Graph} {s : ℕ} (hs : s ≤ 3) (hsn : s ≤ P.n)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.range P.n \ Finset.range s)
    (hC_conn : P.IsConnectedSet (C : Set ℕ))
    (hC_adj : ∀ i < s, ∃ u ∈ C, P.adj.Adj u i)
    (T : TerminalPartition (Finset.range s)) :
    T.Realizes P := by
  classical
  -- At most one block of `T` has cardinality ≥ 2 (since pairwise disjoint subsets of size ≥ 2
  -- inside a set of size ≤ 3 would have total cardinality ≥ 4 > 3).
  have huniq_big : ∀ b₁ ∈ T.blocks, ∀ b₂ ∈ T.blocks, 2 ≤ b₁.card → 2 ≤ b₂.card → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ h1 h2
    by_contra hne
    have hdisj : Disjoint b₁ b₂ := T.pairwiseDisjoint hb₁ hb₂ hne
    have hunion_sub : b₁ ∪ b₂ ⊆ Finset.range s := Finset.union_subset (T.subset b₁ hb₁) (T.subset b₂ hb₂)
    have hcard := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hcard
    wr_omega
  have hC_disj_ports : Disjoint C (Finset.range s) :=
    Finset.disjoint_left.mpr fun v hvC hvS => (Finset.mem_sdiff.mp (hC_sub hvC)).2 hvS
  let B (b : Finset ℕ) : Finset ℕ := if 2 ≤ b.card then C ∪ b else b
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro b hb v hv
    simp only [B] at hv
    split_ifs at hv with hbig
    · rcases Finset.mem_union.mp hv with hvC | hvb
      · exact Finset.mem_range.mp (Finset.mem_sdiff.mp (hC_sub hvC)).1
      · exact lt_of_lt_of_le (Finset.mem_range.mp (T.subset b hb hvb)) hsn
    · exact lt_of_lt_of_le (Finset.mem_range.mp (T.subset b hb hv)) hsn
  · intro b hb
    simp only [B]
    split_ifs with hbig
    · -- `C ∪ b` is connected because `C` is connected and every `i ∈ b` has a neighbour in `C`.
      obtain ⟨⟨c₀, hc₀⟩⟩ := hC_conn.nonempty
      have hc₀U : c₀ ∈ (C ∪ b : Finset ℕ) := Finset.mem_union_left b hc₀
      have hreach_c₀ : ∀ x : ((C ∪ b : Finset ℕ) : Set ℕ),
          (P.adj.induce ((C ∪ b : Finset ℕ) : Set ℕ)).Reachable x ⟨c₀, hc₀U⟩ := by
        intro x
        have hC_walk : ∀ {a c : (C : Set ℕ)}, (P.adj.induce (C : Set ℕ)).Walk a c →
            (P.adj.induce ((C ∪ b : Finset ℕ) : Set ℕ)).Reachable
              ⟨a.1, Finset.mem_union_left b a.2⟩ ⟨c.1, Finset.mem_union_left b c.2⟩ := by
          intro a c w
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u v d huv _ ih =>
            have hstep : (P.adj.induce ((C ∪ b : Finset ℕ) : Set ℕ)).Adj
                ⟨u.1, Finset.mem_union_left b u.2⟩ ⟨v.1, Finset.mem_union_left b v.2⟩ := huv
            exact hstep.reachable.trans ih
        have hC_in : ∀ u : (C : Set ℕ),
            (P.adj.induce ((C ∪ b : Finset ℕ) : Set ℕ)).Reachable
              ⟨u.1, Finset.mem_union_left b u.2⟩ ⟨c₀, hc₀U⟩ := fun u =>
          let ⟨w⟩ := hC_conn.preconnected u ⟨c₀, hc₀⟩; hC_walk w
        rcases Finset.mem_union.mp x.2 with hxC | hxb
        · exact hC_in ⟨x.1, hxC⟩
        · have hxlt : x.1 < s := Finset.mem_range.mp (T.subset b hb hxb)
          obtain ⟨u, huC, huadj⟩ := hC_adj x.1 hxlt
          have hstep : (P.adj.induce ((C ∪ b : Finset ℕ) : Set ℕ)).Adj
              x ⟨u, Finset.mem_union_left b huC⟩ := P.adj.adj_symm huadj
          exact hstep.reachable.trans (hC_in ⟨u, huC⟩)
      exact { preconnected := fun x y => (hreach_c₀ x).trans (hreach_c₀ y).symm,
              nonempty := ⟨⟨c₀, hc₀U⟩⟩ }
    · -- `b` is a singleton `{x₀}`, hence trivially connected.
      obtain ⟨x₀, hx₀⟩ := T.nonempty b hb
      have hcard1 : b.card = 1 := by
        have := Finset.one_le_card.mpr ⟨x₀, hx₀⟩; wr_omega
      obtain ⟨y₀, rfl⟩ := Finset.card_eq_one.mp hcard1
      refine { preconnected := fun x y => ?_, nonempty := ⟨⟨y₀, Finset.mem_singleton_self y₀⟩⟩ }
      have hx : x.1 = y₀ := Finset.mem_singleton.mp x.2
      have hy : y.1 = y₀ := Finset.mem_singleton.mp y.2
      have heq : x = y := Subtype.ext (hx.trans hy.symm)
      subst heq; exact SimpleGraph.Reachable.refl _
  · intro b₁ hb₁ b₂ hb₂ hne
    simp only [B]
    have hdisj := T.pairwiseDisjoint hb₁ hb₂ hne
    split_ifs with h1 h2
    · exact absurd (huniq_big b₁ hb₁ b₂ hb₂ h1 h2) hne
    · rw [Finset.disjoint_union_left]
      exact ⟨hC_disj_ports.mono_right (T.subset b₂ hb₂), hdisj⟩
    · rw [Finset.disjoint_union_right]
      exact ⟨hC_disj_ports.symm.mono_left (T.subset b₁ hb₁), hdisj⟩
    · exact hdisj
  · intro b hb
    simp only [B]
    split_ifs with hbig
    · rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hC_disj_ports,
        Finset.empty_union, Finset.inter_eq_left.mpr (T.subset b hb)]
    · exact Finset.inter_eq_left.mpr (T.subset b hb)

/-- For `s ≤ 3`, a component piece `P` (with connected private component `C` adjacent to every
terminal) has the exact same `terminalFolio` on `Finset.range s` as `portCliqueGraph s`. -/
theorem small_port_piece_terminalFolio_eq_clique {P : Graph} {s : ℕ} (hs : s ≤ 3) (hsn : s ≤ P.n)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.range P.n \ Finset.range s)
    (hC_conn : P.IsConnectedSet (C : Set ℕ))
    (hC_adj : ∀ i < s, ∃ u ∈ C, P.adj.Adj u i) :
    terminalFolio P (Finset.range s) = terminalFolio (portCliqueGraph s) (Finset.range s) := by
  rw [← terminalPartitions_eq_iff_terminalFolio_eq]
  ext T
  simp only [terminalPartitions, Set.mem_ofPred_eq]
  exact ⟨fun _ => portCliqueGraph_realizes_all s T,
    fun _ => small_port_piece_realizes_all hs hsn hC_sub hC_conn hC_adj T⟩

/-! ## Discarding private components with no terminal neighbour (`trimNoPortComps`) -/

/-- Decidable predicate selecting the vertices of `H` that survive discarding private components
with no neighbour in the terminal set `{0, …, s - 1}`: a vertex survives iff it can reach some
terminal `p < s` in `H`. -/
noncomputable def keptPortPred (H : Graph) (s : ℕ) (v : ℕ) : Bool :=
  letI := Classical.propDecidable
  decide (v < H.n ∧ ∃ p < s, H.adj.Reachable v p)

/-- The simple graph obtained from `H` (with terminals `{0, …, s - 1}`) by discarding every private
component of `H - {0, …, s - 1}` that has no neighbour in `{0, …, s - 1}`, keeping terminals at
indices `{0, …, s - 1}` via `Wram.subGraph` (order-preserving vertex compression). -/
noncomputable def trimNoPortComps (H : Graph) (s : ℕ) : Graph :=
  Wram.subGraph H (keptPortPred H s)
    (fun e => keptPortPred H s e.1 && keptPortPred H s e.2)

theorem keptPortPred_eq_true_iff {H : Graph} {s v : ℕ} :
    keptPortPred H s v = true ↔ v < H.n ∧ ∃ p < s, H.adj.Reachable v p := by
  classical
  simp [keptPortPred]

theorem keptPortPred_port {H : Graph} {s i : ℕ} (hsn : s ≤ H.n) (hi : i < s) :
    keptPortPred H s i = true :=
  keptPortPred_eq_true_iff.mpr ⟨lt_of_lt_of_le hi hsn, i, hi, SimpleGraph.Reachable.refl _⟩

/-- Every terminal `i < s` keeps its exact vertex index `i` in `trimNoPortComps H s`. -/
theorem trimNoPortComps_newId_port {H : Graph} {s i : ℕ} (hsn : s ≤ H.n) (hi : i < s) :
    Wram.subNewId (keptPortPred H s) i = i := by
  unfold Wram.subNewId
  have hfilt : (List.range i).filter (keptPortPred H s) = List.range i := by
    rw [List.filter_eq_self]
    intro j hj
    exact keptPortPred_port hsn (lt_trans (List.mem_range.mp hj) hi)
  rw [hfilt, List.length_range]

theorem trimNoPortComps_origV_port {H : Graph} {s i : ℕ} (hsn : s ≤ H.n) (hi : i < s) :
    (Wram.subOrigV H.n (keptPortPred H s)).getD i 0 = i := by
  have h := Wram.subOrigV_getD_subNewId (n := H.n) (P := keptPortPred H s)
    (lt_of_lt_of_le hi hsn) (keptPortPred_port hsn hi)
  rwa [trimNoPortComps_newId_port hsn hi] at h

theorem trimNoPortComps_n_bounds {H : Graph} {s : ℕ} (hsn : s ≤ H.n) :
    s ≤ (trimNoPortComps H s).n ∧ (trimNoPortComps H s).n ≤ H.n := by
  constructor
  · by_cases hs0 : s = 0
    · wr_omega
    · have hlt := Wram.subNewId_lt (n := H.n) (P := keptPortPred H s)
        (by wr_omega) (keptPortPred_port hsn (by wr_omega : s - 1 < s))
      rw [trimNoPortComps_newId_port hsn (by wr_omega)] at hlt
      change s ≤ (Wram.subOrigV H.n (keptPortPred H s)).length
      wr_omega
  · exact Wram.subOrigV_length_le H.n (keptPortPred H s)

theorem trimNoPortComps_isSimple {H : Graph} (hH : H.IsSimple) (s : ℕ) :
    (trimNoPortComps H s).IsSimple := by
  have hQP : ∀ e : ℕ × ℕ, (keptPortPred H s e.1 && keptPortPred H s e.2) = true →
      keptPortPred H s e.1 = true ∧ keptPortPred H s e.2 = true := by
    intro e he; simpa [Bool.and_eq_true] using he
  refine ⟨Wram.subGraph_isValid hH.1 hQP, ?_, ?_⟩
  · intro e he
    simp only [trimNoPortComps, Wram.subGraph, Wram.subEdges, List.mem_map,
      Wram.mem_subOrigE_iff] at he
    obtain ⟨j, ⟨hj, hQ⟩, rfl⟩ := he
    obtain ⟨hP1, hP2⟩ := hQP _ hQ
    have hmem : H.edges.getD j (0, 0) ∈ H.edges := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hne := hH.2.1 _ hmem
    have hlt := hH.1 _ hmem
    intro heq
    dsimp only at heq
    have h1 := Wram.subOrigV_getD_subNewId (n := H.n) hlt.1 hP1
    have h2 := Wram.subOrigV_getD_subNewId (n := H.n) hlt.2 hP2
    rw [heq] at h1
    exact hne (h1.symm.trans h2)
  · -- Deduplicated undirected edges follow from `H.IsSimple` and injectivity of `subNewId`.
    unfold trimNoPortComps Wram.subGraph Wram.subEdges
    rw [List.map_map, List.nodup_iff_injective_getElem]
    let eList := Wram.subOrigE H (fun e => keptPortPred H s e.1 && keptPortPred H s e.2)
    intro a b hab
    have ha_len : a.1 < eList.length := by simpa [eList] using a.2
    have hb_len : b.1 < eList.length := by simpa [eList] using b.2
    simp only [List.getElem_map, Function.comp_apply] at hab
    have hja := Wram.mem_subOrigE_iff.mp (List.getElem_mem ha_len)
    have hjb := Wram.mem_subOrigE_iff.mp (List.getElem_mem hb_len)
    obtain ⟨hPa1, hPa2⟩ := hQP _ hja.2
    obtain ⟨hPb1, hPb2⟩ := hQP _ hjb.2
    have hma : H.edges.getD (eList[a.1]'ha_len) (0, 0) ∈ H.edges := by
      rw [List.getD_eq_getElem _ _ hja.1]; exact List.getElem_mem hja.1
    have hmb : H.edges.getD (eList[b.1]'hb_len) (0, 0) ∈ H.edges := by
      rw [List.getD_eq_getElem _ _ hjb.1]; exact List.getElem_mem hjb.1
    have hlta := hH.1 _ hma
    have hltb := hH.1 _ hmb
    have hsym : s((H.edges.getD (eList[a.1]'ha_len) (0, 0)).1,
                  (H.edges.getD (eList[a.1]'ha_len) (0, 0)).2) =
                s((H.edges.getD (eList[b.1]'hb_len) (0, 0)).1,
                  (H.edges.getD (eList[b.1]'hb_len) (0, 0)).2) := by
      rw [Sym2.eq_iff] at hab ⊢
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have k1 := Wram.subOrigV_getD_subNewId (n := H.n) hlta.1 hPa1
        have k2 := Wram.subOrigV_getD_subNewId (n := H.n) hltb.1 hPb1
        have k3 := Wram.subOrigV_getD_subNewId (n := H.n) hlta.2 hPa2
        have k4 := Wram.subOrigV_getD_subNewId (n := H.n) hltb.2 hPb2
        exact ⟨k1.symm.trans (by rw [h1]; exact k2), k3.symm.trans (by rw [h2]; exact k4)⟩
      · right
        have k1 := Wram.subOrigV_getD_subNewId (n := H.n) hlta.1 hPa1
        have k2 := Wram.subOrigV_getD_subNewId (n := H.n) hltb.2 hPb2
        have k3 := Wram.subOrigV_getD_subNewId (n := H.n) hlta.2 hPa2
        have k4 := Wram.subOrigV_getD_subNewId (n := H.n) hltb.1 hPb1
        exact ⟨k1.symm.trans (by rw [h1]; exact k2), k3.symm.trans (by rw [h2]; exact k4)⟩
    have hj_eq : eList[a.1]'ha_len = eList[b.1]'hb_len := by
      have hnd := (List.nodup_iff_injective_getElem.mp hH.2.2)
      have hmap_eq : (H.edges.map fun e => s(e.1, e.2))[eList[a.1]'ha_len]'(by simp only [List.length_map]; exact hja.1) =
          (H.edges.map fun e => s(e.1, e.2))[eList[b.1]'hb_len]'(by simp only [List.length_map]; exact hjb.1) := by
        simp only [List.getElem_map]
        rw [List.getD_eq_getElem _ _ hja.1, List.getD_eq_getElem _ _ hjb.1] at hsym
        exact hsym
      exact congrArg Fin.val (hnd
        (a₁ := ⟨eList[a.1]'ha_len, by simp only [List.length_map]; exact hja.1⟩)
        (a₂ := ⟨eList[b.1]'hb_len, by simp only [List.length_map]; exact hjb.1⟩)
        hmap_eq)
    have hab_val : a.1 = b.1 :=
      (List.Nodup.getElem_inj_iff (Wram.subOrigE_nodup H _)).mp hj_eq
    exact Fin.ext hab_val

/-- Adjacency characterization of `trimNoPortComps H s`: it is the induced subgraph of `H` on
`keptPortPred H s`, compressed via `subOrigV` / `subNewId`. -/
theorem trimNoPortComps_adj_iff {H : Graph} (hH : H.IsValid) {s u v : ℕ}
    (hu : u < (trimNoPortComps H s).n) (hv : v < (trimNoPortComps H s).n) :
    (trimNoPortComps H s).adj.Adj u v ↔
      H.adj.Adj ((Wram.subOrigV H.n (keptPortPred H s)).getD u 0)
                ((Wram.subOrigV H.n (keptPortPred H s)).getD v 0) := by
  have hQP : ∀ e : ℕ × ℕ, (keptPortPred H s e.1 && keptPortPred H s e.2) = true →
      keptPortPred H s e.1 = true ∧ keptPortPred H s e.2 = true := by
    intro e he; simpa [Bool.and_eq_true] using he
  have hou := Wram.subOrigV_getD_lt_and_pred hu
  have hov := Wram.subOrigV_getD_lt_and_pred hv
  constructor
  · rintro ⟨hne, e, he, hj⟩
    simp only [trimNoPortComps, Wram.subGraph, Wram.subEdges, List.mem_map,
      Wram.mem_subOrigE_iff] at he
    obtain ⟨j, ⟨hjlt, hQ⟩, rfl⟩ := he
    obtain ⟨hP1, hP2⟩ := hQP _ hQ
    have hmem : H.edges.getD j (0, 0) ∈ H.edges := by
      rw [List.getD_eq_getElem _ _ hjlt]; exact List.getElem_mem hjlt
    have he_lt := hH _ hmem
    have hne' : (Wram.subOrigV H.n (keptPortPred H s)).getD u 0 ≠
        (Wram.subOrigV H.n (keptPortPred H s)).getD v 0 := by
      intro heq
      have h1 := Wram.subNewId_subOrigV_getD hu
      have h2 := Wram.subNewId_subOrigV_getD hv
      rw [heq] at h1; exact hne (h1.symm.trans h2)
    refine ⟨hne', H.edges.getD j (0, 0), hmem, ?_⟩
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      left
      exact ⟨(Wram.subOrigV_getD_subNewId he_lt.1 hP1).symm.trans
              (congrArg (fun x => (Wram.subOrigV H.n (keptPortPred H s)).getD x 0) h1),
             (Wram.subOrigV_getD_subNewId he_lt.2 hP2).symm.trans
              (congrArg (fun x => (Wram.subOrigV H.n (keptPortPred H s)).getD x 0) h2)⟩
    · dsimp only at h1 h2
      right
      exact ⟨(Wram.subOrigV_getD_subNewId he_lt.1 hP1).symm.trans
              (congrArg (fun x => (Wram.subOrigV H.n (keptPortPred H s)).getD x 0) h1),
             (Wram.subOrigV_getD_subNewId he_lt.2 hP2).symm.trans
              (congrArg (fun x => (Wram.subOrigV H.n (keptPortPred H s)).getD x 0) h2)⟩
  · rintro ⟨hne', e, he, hj⟩
    obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp he
    have hne : u ≠ v := fun heq => hne' (by rw [heq])
    have hQ : (keptPortPred H s (H.edges.getD j (0, 0)).1 &&
               keptPortPred H s (H.edges.getD j (0, 0)).2) = true := by
      rw [List.getD_eq_getElem _ _ hjlt]
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hou.2, hov.2]; rfl
      · rw [h1, h2, hov.2, hou.2]; rfl
    refine ⟨hne, (Wram.subNewId (keptPortPred H s) (H.edges.getD j (0, 0)).1,
                  Wram.subNewId (keptPortPred H s) (H.edges.getD j (0, 0)).2), ?_, ?_⟩
    · simp only [trimNoPortComps, Wram.subGraph, Wram.subEdges, List.mem_map,
        Wram.mem_subOrigE_iff]
      exact ⟨j, ⟨hjlt, hQ⟩, rfl⟩
    · rw [List.getD_eq_getElem _ _ hjlt]
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2, Wram.subNewId_subOrigV_getD hu, Wram.subNewId_subOrigV_getD hv]; exact ⟨rfl, rfl⟩
      · right; rw [h1, h2, Wram.subNewId_subOrigV_getD hv, Wram.subNewId_subOrigV_getD hu]; exact ⟨rfl, rfl⟩

/-- Discarding private components with no terminal neighbour preserves `terminalFolio` on
`Finset.range s` (proof of Lemma 8.4: "Discard any other private component with no
terminal neighbour ... All terminal partitions are preserved, since such components serve no block
meeting a terminal"). -/
theorem trimNoPortComps_terminalFolio {H : Graph} (hH : H.IsValid) {s : ℕ} (hsn : s ≤ H.n) :
    terminalFolio (trimNoPortComps H s) (Finset.range s) = terminalFolio H (Finset.range s) := by
  rw [← terminalPartitions_eq_iff_terminalFolio_eq]
  ext T
  simp only [terminalPartitions, Set.mem_ofPred_eq]
  let f := fun u => (Wram.subOrigV H.n (keptPortPred H s)).getD u 0
  let g := Wram.subNewId (keptPortPred H s)
  constructor
  · rintro ⟨B, hB_sub, hB_conn, hB_disj, hB_inter⟩
    refine ⟨fun b => (B b).image f, ?_, ?_, ?_, ?_⟩
    · intro b hb w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact (Wram.subOrigV_getD_lt_and_pred (hB_sub b hb u hu)).1
    · intro b hb
      obtain ⟨⟨u₀, hu₀⟩⟩ := (hB_conn b hb).nonempty
      refine { preconnected := fun x y => ?_,
               nonempty := ⟨⟨f u₀, Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩⟩⟩ }
      obtain ⟨ux, hux, hfx⟩ := Finset.mem_image.mp x.2
      obtain ⟨uy, huy, hfy⟩ := Finset.mem_image.mp y.2
      obtain ⟨p⟩ := (hB_conn b hb).preconnected ⟨ux, hux⟩ ⟨uy, huy⟩
      have hmap : ∀ {a c : (B b : Set ℕ)} (q : ((trimNoPortComps H s).adj.induce (B b : Set ℕ)).Walk a c),
          (H.adj.induce (((B b).image f : Finset ℕ) : Set ℕ)).Reachable
            ⟨f a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩
            ⟨f c.1, Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩⟩ := by
        intro a c q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u v d huv _ ih =>
          have hstep : (H.adj.induce (((B b).image f : Finset ℕ) : Set ℕ)).Adj
              ⟨f u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
              ⟨f v.1, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩ :=
            (trimNoPortComps_adj_iff hH (hB_sub b hb u.1 u.2) (hB_sub b hb v.1 v.2)).mp huv
          exact hstep.reachable.trans ih
      have hr := hmap p
      have hx' : (⟨f ux, Finset.mem_image.mpr ⟨ux, hux, rfl⟩⟩ : (((B b).image f : Finset ℕ) : Set ℕ)) = x :=
        Subtype.ext hfx
      have hy' : (⟨f uy, Finset.mem_image.mpr ⟨uy, huy, rfl⟩⟩ : (((B b).image f : Finset ℕ) : Set ℕ)) = y :=
        Subtype.ext hfy
      rwa [hx', hy'] at hr
    · intro b₁ hb₁ b₂ hb₂ hne
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp hw₂
      have hu_eq : u₁ = u₂ := by
        dsimp only [f] at hEq
        have h1 := Wram.subNewId_subOrigV_getD (hB_sub b₁ hb₁ u₁ hu₁)
        have h2 := Wram.subNewId_subOrigV_getD (hB_sub b₂ hb₂ u₂ hu₂)
        rw [hEq] at h2; exact h1.symm.trans h2
      subst hu_eq
      exact Finset.disjoint_left.mp (hB_disj b₁ hb₁ b₂ hb₂ hne) hu₁ hu₂
    · intro b hb
      ext p
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨u, hu, hfu⟩, hp⟩
        have hup : u = p := by
          dsimp only [f] at hfu
          have h1 := Wram.subNewId_subOrigV_getD (hB_sub b hb u hu)
          have h2 := trimNoPortComps_newId_port hsn hp
          rw [hfu] at h1; exact h1.symm.trans h2
        subst hup
        rw [← hB_inter b hb]
        exact Finset.mem_inter.mpr ⟨hu, Finset.mem_range.mpr hp⟩
      · intro hpb
        have hp : p < s := Finset.mem_range.mp (T.subset b hb hpb)
        have hpB : p ∈ B b := by
          have := hB_inter b hb
          rw [← this] at hpb
          exact (Finset.mem_inter.mp hpb).1
        exact ⟨⟨p, hpB, trimNoPortComps_origV_port hsn hp⟩, hp⟩
  · rintro ⟨B, hB_sub, hB_conn, hB_disj, hB_inter⟩
    -- Every vertex in `B b` reaches some terminal `p ∈ b` inside `H[B b]`, so
    -- `keptPortPred H s v = true`.
    have hB_kept : ∀ b ∈ T.blocks, ∀ v ∈ B b, keptPortPred H s v = true := by
      intro b hb v hv
      obtain ⟨p, hpb⟩ := T.nonempty b hb
      have hp_lt : p < s := Finset.mem_range.mp (T.subset b hb hpb)
      have hpB : p ∈ B b := (Finset.mem_inter.mp (hB_inter b hb ▸ hpb)).1
      obtain ⟨q⟩ := (hB_conn b hb).preconnected ⟨v, hv⟩ ⟨p, hpB⟩
      have hreach : H.adj.Reachable v p := ⟨q.map (SimpleGraph.Embedding.induce _).toHom⟩
      exact keptPortPred_eq_true_iff.mpr ⟨hB_sub b hb v hv, p, hp_lt, hreach⟩
    refine ⟨fun b => (B b).image g, ?_, ?_, ?_, ?_⟩
    · intro b hb u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact Wram.subNewId_lt (hB_sub b hb v hv) (hB_kept b hb v hv)
    · intro b hb
      obtain ⟨⟨v₀, hv₀⟩⟩ := (hB_conn b hb).nonempty
      refine { preconnected := fun x y => ?_,
               nonempty := ⟨⟨g v₀, Finset.mem_image.mpr ⟨v₀, hv₀, rfl⟩⟩⟩ }
      obtain ⟨vx, hvx, hgx⟩ := Finset.mem_image.mp x.2
      obtain ⟨vy, hvy, hgy⟩ := Finset.mem_image.mp y.2
      obtain ⟨p⟩ := (hB_conn b hb).preconnected ⟨vx, hvx⟩ ⟨vy, hvy⟩
      have hmap : ∀ {a c : (B b : Set ℕ)} (q : (H.adj.induce (B b : Set ℕ)).Walk a c),
          ((trimNoPortComps H s).adj.induce (((B b).image g : Finset ℕ) : Set ℕ)).Reachable
            ⟨g a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩
            ⟨g c.1, Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩⟩ := by
        intro a c q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u v d huv _ ih =>
          have hgu := Wram.subNewId_lt (hB_sub b hb u.1 u.2) (hB_kept b hb u.1 u.2)
          have hgv := Wram.subNewId_lt (hB_sub b hb v.1 v.2) (hB_kept b hb v.1 v.2)
          have hstep : ((trimNoPortComps H s).adj.induce (((B b).image g : Finset ℕ) : Set ℕ)).Adj
              ⟨g u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
              ⟨g v.1, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩ := by
            rw [SimpleGraph.induce_adj, trimNoPortComps_adj_iff hH hgu hgv,
              Wram.subOrigV_getD_subNewId (hB_sub b hb u.1 u.2) (hB_kept b hb u.1 u.2),
              Wram.subOrigV_getD_subNewId (hB_sub b hb v.1 v.2) (hB_kept b hb v.1 v.2)]
            exact huv
          exact hstep.reachable.trans ih
      have hr := hmap p
      have hx' : (⟨g vx, Finset.mem_image.mpr ⟨vx, hvx, rfl⟩⟩ : (((B b).image g : Finset ℕ) : Set ℕ)) = x :=
        Subtype.ext hgx
      have hy' : (⟨g vy, Finset.mem_image.mpr ⟨vy, hvy, rfl⟩⟩ : (((B b).image g : Finset ℕ) : Set ℕ)) = y :=
        Subtype.ext hgy
      rwa [hx', hy'] at hr
    · intro b₁ hb₁ b₂ hb₂ hne
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hu₂
      have hv_eq : v₁ = v₂ := by
        dsimp only [g] at hEq
        have h1 := Wram.subOrigV_getD_subNewId (hB_sub b₁ hb₁ v₁ hv₁) (hB_kept b₁ hb₁ v₁ hv₁)
        have h2 := Wram.subOrigV_getD_subNewId (hB_sub b₂ hb₂ v₂ hv₂) (hB_kept b₂ hb₂ v₂ hv₂)
        rw [hEq] at h2; exact h1.symm.trans h2
      subst hv_eq
      exact Finset.disjoint_left.mp (hB_disj b₁ hb₁ b₂ hb₂ hne) hv₁ hv₂
    · intro b hb
      ext p
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨v, hv, hgv⟩, hp⟩
        have hvp : v = p := by
          dsimp only [g] at hgv
          have h1 := Wram.subOrigV_getD_subNewId (hB_sub b hb v hv) (hB_kept b hb v hv)
          rw [hgv, trimNoPortComps_origV_port hsn hp] at h1
          exact h1.symm
        subst hvp
        rw [← hB_inter b hb]
        exact Finset.mem_inter.mpr ⟨hv, Finset.mem_range.mpr hp⟩
      · intro hpb
        have hp : p < s := Finset.mem_range.mp (T.subset b hb hpb)
        have hpB : p ∈ B b := (Finset.mem_inter.mp (hB_inter b hb ▸ hpb)).1
        exact ⟨⟨p, hpB, trimNoPortComps_newId_port hsn hp⟩, hp⟩

/-! ## Large-terminal (`4 ≤ |S| < k`) protected-neighbour replacement -/

/-- **Core step of Lemma 8.4 for `|S| ≥ 4`**:
given a component piece `P` with terminals `{0, …, s - 1}` (`s ≥ 1`) and a connected private
component `C` disjoint from `{0, …, s - 1}` adjacent to every terminal `i < s`, let `X` be a nodup
vertex list of `P` starting with `[0, …, s - 1]` followed by protected private neighbours
`{x_i | i < s} ⊆ C`. If `H₀` is a bounded replacement of `(P, X)`
(`IsBoundedReplacement m P X hnd H₀`), then `H := trimNoPortComps H₀ s` satisfies:
1. `H.n ≤ m X.length`,
2. `HasFullPrivateComp H s` (simple, connected, with a private component adjacent to every
   terminal),
3. `terminalFolio H (Finset.range s) = terminalFolio P (Finset.range s)`. -/
theorem trimNoPortComps_spec {m : ℕ → ℕ} {P : Graph} {s : ℕ} (hs : 1 ≤ s)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.range P.n \ Finset.range s)
    (hC_conn : P.IsConnectedSet (C : Set ℕ))
    {X : List ℕ} (hnd : X.Nodup) (hX_len : s ≤ X.length)
    (hX_ports : ∀ i < s, X.getD i 0 = i)
    (hX_priv_sub : ∀ i, s ≤ i → i < X.length → X.getD i 0 ∈ C)
    (hX_prot : ∀ p < s, ∃ j, s ≤ j ∧ j < X.length ∧ P.adj.Adj p (X.getD j 0))
    {H₀ : Graph} (hH₀ : IsBoundedReplacement m P X hnd H₀) :
    let H := trimNoPortComps H₀ s
    H.n ≤ m X.length ∧
    HasFullPrivateComp H s ∧
    terminalFolio H (Finset.range s) = terminalFolio P (Finset.range s) := by
  classical
  have hH₀_simple : H₀.IsSimple := hH₀.1
  have hH₀_valid : H₀.IsValid := hH₀_simple.1
  have hsH₀ : s ≤ H₀.n := le_trans hX_len hH₀.2.1
  have hbounds := trimNoPortComps_n_bounds hsH₀
  -- 1. Order bound: `H.n ≤ H₀.n ≤ m X.length`.
  have hn_le : (trimNoPortComps H₀ s).n ≤ m X.length := le_trans hbounds.2 hH₀.2.2.1
  -- 2. Preserved terminal partitions on `Finset.range s`.
  have htf_sub : terminalFolio (trimNoPortComps H₀ s) (Finset.range s) =
      terminalFolio P (Finset.range s) := by
    rw [trimNoPortComps_terminalFolio hH₀_valid hsH₀]
    rw [terminalFolio_eq_iff]
    intro R hR
    have hsub_range : Finset.range s ⊆ Finset.range X.length := Finset.range_mono hX_len
    have hsub_X : Finset.range s ⊆ X.toFinset := by
      intro i hi
      have hilt : i < s := Finset.mem_range.mp hi
      have hlt : i < X.length := lt_of_lt_of_le hilt hX_len
      rw [List.mem_toFinset, ← hX_ports i hilt, List.getD_eq_getElem X 0 hlt]
      exact List.getElem_mem hlt
    have htf' := hH₀.terminalFolio_range
    rw [← terminalFolioVia_id H₀ (Finset.range X.length), terminalFolioVia_eq_iff] at htf'
    have himgX : (Finset.range X.length).image (fun i => X.getD i 0) = X.toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, (List.getD_eq_getElem X 0 hi).symm.trans h⟩,
        fun ⟨i, hi, h⟩ => ⟨i, hi, (List.getD_eq_getElem X 0 hi).trans h⟩⟩
    have hX_priv_not_port : ∀ i, s ≤ i → i < X.length → X.getD i 0 ∉ Finset.range s :=
      fun i hge hlt => (Finset.mem_sdiff.mp (hC_sub (hX_priv_sub i hge hlt))).2
    constructor
    · rintro ⟨M⟩
      let R_ext : Row (Finset.range X.length) :=
        { n := R.n
          graph := R.graph
          label := fun u => M.branch u ∩ Finset.range X.length
          label_subset := fun _ => Finset.inter_subset_right
          label_disjoint := fun u v huv =>
            (M.branch_disjoint u v huv).mono Finset.inter_subset_left Finset.inter_subset_left }
      have hR_ext_tp : R_ext.IsTerminalPartition := by
        refine ⟨hR.1, ?_⟩
        have hdet : R_ext.detail ≤ R.detail := by
          unfold Row.detail
          refine Finset.card_le_card fun u hu => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          have hsub : R.label u ⊆ R_ext.label u := by
            rw [← M.branch_inter_names u]
            exact Finset.inter_subset_inter_left hsub_range
          exact Finset.subset_empty.mp (hu ▸ hsub)
        have h0 := hR.2; wr_omega
      have hM_id : (R_ext.map id (Set.injOn_id _)).HasModel H₀ :=
        ⟨{ branch := M.branch, branch_subset := M.branch_subset,
           branch_connected := M.branch_connected, branch_disjoint := M.branch_disjoint,
           branch_inter_names := fun u => by
             change M.branch u ∩ Finset.image id (Finset.range X.length) =
               Finset.image id (M.branch u ∩ Finset.range X.length)
             simp only [Finset.image_id],
           has_join := M.has_join }⟩
      obtain ⟨MP⟩ := (htf' R_ext hR_ext_tp).mpr hM_id
      refine ⟨{
        branch := MP.branch, branch_subset := MP.branch_subset,
        branch_connected := MP.branch_connected, branch_disjoint := MP.branch_disjoint,
        branch_inter_names := fun u => by
          have h := MP.branch_inter_names u
          change MP.branch u ∩ Finset.image (fun i => X.getD i 0) (Finset.range X.length) =
            Finset.image (fun i => X.getD i 0) (M.branch u ∩ Finset.range X.length) at h
          have hX_eq : MP.branch u ∩ X.toFinset =
              Finset.image (fun i => X.getD i 0) (M.branch u ∩ Finset.range X.length) :=
            (congrArg (MP.branch u ∩ ·) himgX.symm).trans h
          ext p
          constructor
          · intro hp
            have ⟨hpB, hpS⟩ := Finset.mem_inter.mp hp
            have hpX : p ∈ MP.branch u ∩ X.toFinset := Finset.mem_inter.mpr ⟨hpB, hsub_X hpS⟩
            rw [hX_eq] at hpX
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpX
            have ⟨hiM, hiX⟩ := Finset.mem_inter.mp hi
            have hi_lt : i < s := by
              by_contra hge
              exact hX_priv_not_port i (by wr_omega) (Finset.mem_range.mp hiX) hpS
            rw [hX_ports i hi_lt]
            rw [← M.branch_inter_names u]
            exact Finset.mem_inter.mpr ⟨hiM, Finset.mem_range.mpr hi_lt⟩
          · intro hp
            have hpS : p ∈ Finset.range s := R.label_subset u hp
            have hp_lt : p < s := Finset.mem_range.mp hpS
            have hpM : p ∈ M.branch u := (Finset.mem_inter.mp (M.branch_inter_names u ▸ hp)).1
            have hp_img : p ∈ Finset.image (fun i => X.getD i 0) (M.branch u ∩ Finset.range X.length) :=
              Finset.mem_image.mpr ⟨p, Finset.mem_inter.mpr ⟨hpM, hsub_range hpS⟩, hX_ports p hp_lt⟩
            rw [← hX_eq] at hp_img
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp_img).1, hpS⟩,
        has_join := MP.has_join }⟩
    · rintro ⟨MP⟩
      let R_ext : Row (Finset.range X.length) :=
        { n := R.n
          graph := R.graph
          label := fun u => (MP.branch u ∩ X.toFinset).image fun v => X.idxOf v
          label_subset := fun u i hi => by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (Finset.mem_inter.mp hv).2))
          label_disjoint := fun u v huv => by
            rw [Finset.disjoint_left]
            intro i hiu hiv
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hiu
            obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hiv
            have hab : b = a := injOn_idxOf_toFinset hnd
              (Finset.mem_inter.mp hb).2 (Finset.mem_inter.mp ha).2 hEq
            subst hab
            exact Finset.disjoint_left.mp (MP.branch_disjoint u v huv)
              (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 }
      have hR_ext_tp : R_ext.IsTerminalPartition := by
        refine ⟨hR.1, ?_⟩
        have hdet : R_ext.detail ≤ R.detail := by
          unfold Row.detail
          refine Finset.card_le_card fun u hu => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
          have hpS : p ∈ Finset.range s := R.label_subset u hp
          have hpM : p ∈ MP.branch u := (Finset.mem_inter.mp (MP.branch_inter_names u ▸ hp)).1
          have hmem : X.idxOf p ∈ R_ext.label u :=
            Finset.mem_image.mpr ⟨p, Finset.mem_inter.mpr ⟨hpM, hsub_X hpS⟩, rfl⟩
          rw [hu] at hmem; exact Finset.notMem_empty _ hmem
        have h0 := hR.2; wr_omega
      have hMP_map : (R_ext.map (fun i => X.getD i 0) (injOn_getD_of_nodup hnd)).HasModel P :=
        ⟨{ branch := MP.branch, branch_subset := MP.branch_subset,
           branch_connected := MP.branch_connected, branch_disjoint := MP.branch_disjoint,
           branch_inter_names := fun u => by
             change MP.branch u ∩ Finset.image (fun i => X.getD i 0) (Finset.range X.length) =
               Finset.image (fun i => X.getD i 0) ((MP.branch u ∩ X.toFinset).image fun v => X.idxOf v)
             rw [himgX]
             ext v
             simp only [Finset.mem_image]
             constructor
             · intro hv
               exact ⟨X.idxOf v, ⟨v, hv, rfl⟩,
                 getD_idxOf_of_mem (List.mem_toFinset.mp (Finset.mem_inter.mp hv).2)⟩
             · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
               rwa [getD_idxOf_of_mem (List.mem_toFinset.mp (Finset.mem_inter.mp ha).2)],
           has_join := MP.has_join }⟩
      obtain ⟨MH⟩ := (htf' R_ext hR_ext_tp).mp hMP_map
      refine ⟨{
        branch := MH.branch, branch_subset := MH.branch_subset,
        branch_connected := MH.branch_connected, branch_disjoint := MH.branch_disjoint,
        branch_inter_names := fun u => by
          have h := MH.branch_inter_names u
          change MH.branch u ∩ Finset.image id (Finset.range X.length) =
            Finset.image id (R_ext.label u) at h
          simp only [Finset.image_id] at h
          ext p
          constructor
          · intro hp
            have ⟨hpB, hpS⟩ := Finset.mem_inter.mp hp
            have hp_lt : p < s := Finset.mem_range.mp hpS
            have hpX : p ∈ MH.branch u ∩ Finset.range X.length := Finset.mem_inter.mpr ⟨hpB, hsub_range hpS⟩
            rw [h] at hpX
            obtain ⟨v, hv, hidx⟩ := Finset.mem_image.mp hpX
            have hv_eq : v = p := by
              have hgd := getD_idxOf_of_mem (List.mem_toFinset.mp (Finset.mem_inter.mp hv).2)
              rw [hidx, hX_ports p hp_lt] at hgd; exact hgd.symm
            subst hv_eq
            rw [← MP.branch_inter_names u]
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hpS⟩
          · intro hp
            have hpS : p ∈ Finset.range s := R.label_subset u hp
            have hp_lt : p < s := Finset.mem_range.mp hpS
            have hpM : p ∈ MP.branch u := (Finset.mem_inter.mp (MP.branch_inter_names u ▸ hp)).1
            have hp_idx : X.idxOf p = p := by
              have hpX : p < X.length := lt_of_lt_of_le hp_lt hX_len
              have h1 := idxOf_getD_of_nodup hnd hpX
              rwa [hX_ports p hp_lt] at h1
            have hp_ext : p ∈ R_ext.label u :=
              Finset.mem_image.mpr ⟨p, Finset.mem_inter.mpr ⟨hpM, hsub_X hpS⟩, hp_idx⟩
            rw [← h] at hp_ext
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp_ext).1, hpS⟩,
        has_join := MH.has_join }⟩
  -- 3. `HasFullPrivateComp (trimNoPortComps H₀ s) s`.
  have hfull : HasFullPrivateComp (trimNoPortComps H₀ s) s := by
    obtain ⟨j₀, hj₀_ge, hj₀_lt, hj₀_adj⟩ := hX_prot 0 (by wr_omega)
    let bPriv : Finset ℕ := Finset.Ico s X.length
    have hj₀_mem : j₀ ∈ bPriv := Finset.mem_Ico.mpr ⟨hj₀_ge, hj₀_lt⟩
    let Tpriv : TerminalPartition (Finset.range X.length) :=
      { blocks := {bPriv}
        subset := fun b hb => by
          rw [Finset.mem_singleton.mp hb]
          intro i hi; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
        nonempty := fun b hb => by rw [Finset.mem_singleton.mp hb]; exact ⟨j₀, hj₀_mem⟩
        pairwiseDisjoint := by simp }
    -- Show `Tpriv.toRow` mapped by `i ↦ X.getD i 0` has a model in `P` (using branch `C`).
    have himgX : (Finset.range X.length).image (fun i => X.getD i 0) = X.toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, (List.getD_eq_getElem X 0 hi).symm.trans h⟩,
        fun ⟨i, hi, h⟩ => ⟨i, hi, (List.getD_eq_getElem X 0 hi).trans h⟩⟩
    have hC_inter_X : C ∩ X.toFinset = bPriv.image (fun i => X.getD i 0) := by
      ext v
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_image, bPriv, Finset.mem_Ico]
      constructor
      · rintro ⟨hvC, hvX⟩
        refine ⟨X.idxOf v, ⟨?_, List.idxOf_lt_length_of_mem hvX⟩, getD_idxOf_of_mem hvX⟩
        by_contra hlt; push Not at hlt
        have hEq := getD_idxOf_of_mem hvX
        rw [hX_ports (X.idxOf v) hlt] at hEq
        exact (Finset.mem_sdiff.mp (hC_sub hvC)).2 (Finset.mem_range.mpr (hEq ▸ hlt))
      · rintro ⟨i, ⟨hi_ge, hi_lt⟩, rfl⟩
        refine ⟨hX_priv_sub i hi_ge hi_lt, ?_⟩
        rw [List.getD_eq_getElem X 0 hi_lt]; exact List.getElem_mem hi_lt
    -- Use `htf_range` to get a connected branch `B₀` in `H₀` with `B₀ ∩ range X.length = bPriv`.
    let Rpriv : Row (Finset.range X.length) :=
      { n := 1
        graph := ⊥
        label := fun _ => bPriv
        label_subset := fun _ i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
        label_disjoint := fun u v huv => absurd (Fin.ext (by wr_omega)) huv }
    have hRpriv_tp : Rpriv.IsTerminalPartition := by
      refine ⟨rfl, ?_⟩
      unfold Row.detail
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _
      exact Finset.nonempty_iff_ne_empty.mp ⟨j₀, hj₀_mem⟩
    have hRpriv_P : (Rpriv.map (fun i => X.getD i 0) (injOn_getD_of_nodup hnd)).HasModel P := by
      refine ⟨{
        branch := fun _ => C
        branch_subset := fun _ v hv => Finset.mem_range.mp (Finset.mem_sdiff.mp (hC_sub hv)).1
        branch_connected := fun _ => hC_conn
        branch_disjoint := fun u v huv => by
          have hu : u.1 < 1 := u.2; have hv : v.1 < 1 := v.2
          exact absurd (Fin.ext (by wr_omega)) huv
        branch_inter_names := fun _ => by
          change C ∩ Finset.image (fun i => X.getD i 0) (Finset.range X.length) =
            Finset.image (fun i => X.getD i 0) bPriv
          rw [himgX]; exact hC_inter_X
        has_join := fun _ _ h => False.elim h }⟩
    have htf' := hH₀.terminalFolio_range
    rw [← terminalFolioVia_id H₀ (Finset.range X.length), terminalFolioVia_eq_iff] at htf'
    obtain ⟨MH₀⟩ := (htf' Rpriv hRpriv_tp).mp hRpriv_P
    let u0 : Fin (Rpriv.map id (Set.injOn_id _)).n := ⟨0, Nat.zero_lt_one⟩
    let B₀ : Finset ℕ := MH₀.branch u0
    have hB₀_sub : ∀ v ∈ B₀, v < H₀.n := MH₀.branch_subset u0
    have hB₀_conn : H₀.IsConnectedSet (B₀ : Set ℕ) := MH₀.branch_connected u0
    have hB₀_inter : B₀ ∩ Finset.range X.length = bPriv := by
      have h := MH₀.branch_inter_names u0
      change B₀ ∩ Finset.image id (Finset.range X.length) = Finset.image id bPriv at h
      simpa only [Finset.image_id] using h
    have hB₀_disj_s : ∀ v ∈ B₀, s ≤ v := by
      intro v hv
      by_contra hlt; push Not at hlt
      have hv_in : v ∈ B₀ ∩ Finset.range X.length :=
        Finset.mem_inter.mpr ⟨hv, Finset.mem_range.mpr (lt_of_lt_of_le hlt hX_len)⟩
      rw [hB₀_inter] at hv_in
      have := (Finset.mem_Ico.mp hv_in).1
      wr_omega
    have hj₀_B₀ : j₀ ∈ B₀ := (Finset.mem_inter.mp (hB₀_inter.symm ▸ hj₀_mem)).1
    have hj₀_hw : j₀ < H₀.n ∧ j₀ ∉ Finset.range s :=
      ⟨hB₀_sub j₀ hj₀_B₀, by simp; wr_omega⟩
    let D₀ : Finset ℕ := H₀.compOff (Finset.range s) j₀ hj₀_hw
    have hB₀_sub_D₀ : B₀ ⊆ D₀ := by
      intro w hw
      rw [Graph.mem_compOff_iff]
      have hw_hw : w < H₀.n ∧ w ∉ Finset.range s :=
        ⟨hB₀_sub w hw, by simp; exact hB₀_disj_s w hw⟩
      refine ⟨hw_hw, ?_⟩
      obtain ⟨q⟩ := hB₀_conn.preconnected ⟨j₀, hj₀_B₀⟩ ⟨w, hw⟩
      have hwalk : ∀ {a b : (B₀ : Set ℕ)} (p : (H₀.adj.induce (B₀ : Set ℕ)).Walk a b),
          (H₀.adj.induce {v : ℕ | v < H₀.n ∧ v ∉ Finset.range s}).Reachable
            ⟨a.1, hB₀_sub a.1 a.2, by simp; exact hB₀_disj_s a.1 a.2⟩
            ⟨b.1, hB₀_sub b.1 b.2, by simp; exact hB₀_disj_s b.1 b.2⟩ := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hstep : (H₀.adj.induce {v : ℕ | v < H₀.n ∧ v ∉ Finset.range s}).Adj
              ⟨x.1, hB₀_sub x.1 x.2, by simp; exact hB₀_disj_s x.1 x.2⟩
              ⟨y.1, hB₀_sub y.1 y.2, by simp; exact hB₀_disj_s y.1 y.2⟩ := hxy
          exact hstep.reachable.trans ih
      exact hwalk q
    -- Preserved edge `0 ~ j₀` in `H₀`.
    have hj₀_adj_H₀ : H₀.adj.Adj 0 j₀ := by
      have h0 : (0 : ℕ) < X.length := lt_of_lt_of_le (by wr_omega) hX_len
      have := (hH₀.2.2.2.1 0 h0 j₀ hj₀_lt).mpr
      rw [hX_ports 0 (by wr_omega)] at this
      exact this hj₀_adj
    -- Every vertex of `D₀` reaches `0 < s` in `H₀`, hence survives `keptPortPred H₀ s`.
    have hD₀_kept : ∀ w ∈ D₀, keptPortPred H₀ s w = true := by
      intro w hw
      obtain ⟨hw_lt, hr⟩ := Graph.mem_compOff_iff.mp hw
      obtain ⟨q⟩ := hr
      have hreach_j₀ : H₀.adj.Reachable w j₀ := ⟨(q.map (SimpleGraph.Embedding.induce _).toHom).reverse⟩
      exact keptPortPred_eq_true_iff.mpr ⟨hw_lt.1, 0, by wr_omega, hreach_j₀.trans (H₀.adj.adj_symm hj₀_adj_H₀).reachable⟩
    let g := Wram.subNewId (keptPortPred H₀ s)
    let f := fun u => (Wram.subOrigV H₀.n (keptPortPred H₀ s)).getD u 0
    let D : Finset ℕ := D₀.image g
    have hD_sub : D ⊆ Finset.range (trimNoPortComps H₀ s).n \ Finset.range s := by
      intro u hu
      obtain ⟨w, hwD₀, rfl⟩ := Finset.mem_image.mp hu
      have hw_lt := Graph.compOff_mem_lt_and_notMem hwD₀
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Wram.subNewId_lt hw_lt.1 (hD₀_kept w hwD₀)), ?_⟩
      intro hlt
      have h1 := Wram.subOrigV_getD_subNewId hw_lt.1 (hD₀_kept w hwD₀)
      rw [trimNoPortComps_origV_port hsH₀ (Finset.mem_range.mp hlt)] at h1
      exact hw_lt.2 (h1 ▸ hlt)
    have hD_conn : (trimNoPortComps H₀ s).IsConnectedSet (D : Set ℕ) := by
      have hj₀D : g j₀ ∈ D := Finset.mem_image.mpr ⟨j₀, Graph.self_mem_compOff hj₀_hw, rfl⟩
      have hto_j₀ : ∀ x : (D : Set ℕ),
          ((trimNoPortComps H₀ s).adj.induce (D : Set ℕ)).Reachable x ⟨g j₀, hj₀D⟩ := by
        intro x
        obtain ⟨w, hwD₀, hgw⟩ := Finset.mem_image.mp x.2
        obtain ⟨hw_hw, hr⟩ := Graph.mem_compOff_iff.mp hwD₀
        obtain ⟨q⟩ := hr.symm
        have hmap : ∀ {a b : {v : ℕ // v < H₀.n ∧ v ∉ Finset.range s}}
            (p : (H₀.adj.induce {v : ℕ | v < H₀.n ∧ v ∉ Finset.range s}).Walk a b)
            (haD : a.1 ∈ D₀),
            ∃ hbD : b.1 ∈ D₀,
              ((trimNoPortComps H₀ s).adj.induce (D : Set ℕ)).Reachable
                ⟨g a.1, Finset.mem_image.mpr ⟨a.1, haD, rfl⟩⟩
                ⟨g b.1, Finset.mem_image.mpr ⟨b.1, hbD, rfl⟩⟩ := by
          intro a b p haD
          induction p with
          | nil => exact ⟨haD, SimpleGraph.Reachable.refl _⟩
          | @cons y z d hyz _ ih =>
            have hzD : z.1 ∈ D₀ := by
              obtain ⟨_, hry⟩ := Graph.mem_compOff_iff.mp haD
              exact Graph.mem_compOff_iff.mpr ⟨z.2, hry.trans hyz.reachable⟩
            obtain ⟨hdD, hrest⟩ := ih hzD
            have hgy := Wram.subNewId_lt y.2.1 (hD₀_kept y.1 haD)
            have hgz := Wram.subNewId_lt z.2.1 (hD₀_kept z.1 hzD)
            have hstep : ((trimNoPortComps H₀ s).adj.induce (D : Set ℕ)).Adj
                ⟨g y.1, Finset.mem_image.mpr ⟨y.1, haD, rfl⟩⟩
                ⟨g z.1, Finset.mem_image.mpr ⟨z.1, hzD, rfl⟩⟩ := by
              rw [SimpleGraph.induce_adj, trimNoPortComps_adj_iff hH₀_valid hgy hgz,
                Wram.subOrigV_getD_subNewId y.2.1 (hD₀_kept y.1 haD),
                Wram.subOrigV_getD_subNewId z.2.1 (hD₀_kept z.1 hzD)]
              exact hyz
            exact ⟨hdD, hstep.reachable.trans hrest⟩
        obtain ⟨_, hr_D⟩ := hmap q hwD₀
        have hx' : (⟨g w, Finset.mem_image.mpr ⟨w, hwD₀, rfl⟩⟩ : (D : Set ℕ)) = x := Subtype.ext hgw
        rwa [hx'] at hr_D
      exact { preconnected := fun x y => (hto_j₀ x).trans (hto_j₀ y).symm,
              nonempty := ⟨⟨g j₀, hj₀D⟩⟩ }
    have hD_closed : ∀ u ∈ D, ∀ v < (trimNoPortComps H₀ s).n, s ≤ v →
        (trimNoPortComps H₀ s).adj.Adj u v → v ∈ D := by
      intro u huD v hv hvs huv
      obtain ⟨w, hwD₀, rfl⟩ := Finset.mem_image.mp huD
      have hw_hw := Graph.compOff_mem_lt_and_notMem hwD₀
      have hgu := Wram.subNewId_lt hw_hw.1 (hD₀_kept w hwD₀)
      have hfv_spec := Wram.subOrigV_getD_lt_and_pred hv
      have hadj_H₀ : H₀.adj.Adj w (f v) := by
        have := (trimNoPortComps_adj_iff hH₀_valid hgu hv).mp huv
        rwa [Wram.subOrigV_getD_subNewId hw_hw.1 (hD₀_kept w hwD₀)] at this
      have hfv_not_s : f v ∉ Finset.range s := by
        intro hlt
        have := trimNoPortComps_newId_port hsH₀ (Finset.mem_range.mp hlt)
        rw [Wram.subNewId_subOrigV_getD hv] at this
        have := Finset.mem_range.mp hlt; wr_omega
      have hfv_D₀ : f v ∈ D₀ := by
        obtain ⟨_, hrw⟩ := Graph.mem_compOff_iff.mp hwD₀
        have hstep : (H₀.adj.induce {x : ℕ | x < H₀.n ∧ x ∉ Finset.range s}).Adj
            ⟨w, hw_hw⟩ ⟨f v, hfv_spec.1, hfv_not_s⟩ := hadj_H₀
        exact Graph.mem_compOff_iff.mpr ⟨⟨hfv_spec.1, hfv_not_s⟩, hrw.trans hstep.reachable⟩
      exact Finset.mem_image.mpr ⟨f v, hfv_D₀, Wram.subNewId_subOrigV_getD hv⟩
    have hD_adj_ports : ∀ p < s, ∃ u ∈ D, (trimNoPortComps H₀ s).adj.Adj u p := by
      intro p hp
      obtain ⟨j, hj_ge, hj_lt, hadj_P⟩ := hX_prot p hp
      have hj_bPriv : j ∈ bPriv := Finset.mem_Ico.mpr ⟨hj_ge, hj_lt⟩
      have hj_B₀ : j ∈ B₀ := (Finset.mem_inter.mp (hB₀_inter.symm ▸ hj_bPriv)).1
      have hj_D₀ : j ∈ D₀ := hB₀_sub_D₀ hj_B₀
      have hp_X : p < X.length := lt_of_lt_of_le hp hX_len
      have hadj_H₀ : H₀.adj.Adj j p := by
        have := (hH₀.2.2.2.1 p hp_X j hj_lt).mpr
        rw [hX_ports p hp] at this
        exact H₀.adj.adj_symm (this hadj_P)
      have hgj := Wram.subNewId_lt (hB₀_sub j hj_B₀) (hD₀_kept j hj_D₀)
      have hgp : p < (trimNoPortComps H₀ s).n := lt_of_lt_of_le hp hbounds.1
      refine ⟨g j, Finset.mem_image.mpr ⟨j, hj_D₀, rfl⟩, ?_⟩
      rw [trimNoPortComps_adj_iff hH₀_valid hgj hgp,
        Wram.subOrigV_getD_subNewId (hB₀_sub j hj_B₀) (hD₀_kept j hj_D₀),
        trimNoPortComps_origV_port hsH₀ hp]
      exact hadj_H₀
    -- Show `trimNoPortComps H₀ s` is connected on `Finset.range (trimNoPortComps H₀ s).n`.
    have hH_conn : (trimNoPortComps H₀ s).IsConnectedSet
        (Finset.range (trimNoPortComps H₀ s).n : Set ℕ) := by
      have hj₀D : g j₀ ∈ D := Finset.mem_image.mpr ⟨j₀, Graph.self_mem_compOff hj₀_hw, rfl⟩
      have hj₀_rng : g j₀ ∈ (Finset.range (trimNoPortComps H₀ s).n : Set ℕ) :=
        Finset.mem_range.mpr (Finset.mem_range.mp (Finset.mem_sdiff.mp (hD_sub hj₀D)).1)
      have hD_walk : ∀ {a c : (D : Set ℕ)}, ((trimNoPortComps H₀ s).adj.induce (D : Set ℕ)).Walk a c →
          ((trimNoPortComps H₀ s).adj.induce (Finset.range (trimNoPortComps H₀ s).n : Set ℕ)).Reachable
            ⟨a.1, (Finset.mem_sdiff.mp (hD_sub a.2)).1⟩
            ⟨c.1, (Finset.mem_sdiff.mp (hD_sub c.2)).1⟩ := by
        intro a c q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u v d huv _ ih =>
          have hstep : ((trimNoPortComps H₀ s).adj.induce
              (Finset.range (trimNoPortComps H₀ s).n : Set ℕ)).Adj
              ⟨u.1, (Finset.mem_sdiff.mp (hD_sub u.2)).1⟩
              ⟨v.1, (Finset.mem_sdiff.mp (hD_sub v.2)).1⟩ := huv
          exact hstep.reachable.trans ih
      have hD_to_j₀ : ∀ u (hu : u ∈ D),
          ((trimNoPortComps H₀ s).adj.induce (Finset.range (trimNoPortComps H₀ s).n : Set ℕ)).Reachable
            ⟨u, (Finset.mem_sdiff.mp (hD_sub hu)).1⟩ ⟨g j₀, hj₀_rng⟩ := fun u hu =>
        let ⟨q⟩ := hD_conn.preconnected ⟨u, hu⟩ ⟨g j₀, hj₀D⟩; hD_walk q
      have hto_j₀ : ∀ x : (Finset.range (trimNoPortComps H₀ s).n : Set ℕ),
          ((trimNoPortComps H₀ s).adj.induce (Finset.range (trimNoPortComps H₀ s).n : Set ℕ)).Reachable
            x ⟨g j₀, hj₀_rng⟩ := by
        intro x
        have hx_lt : x.1 < (trimNoPortComps H₀ s).n := Finset.mem_range.mp x.2
        have hfx := Wram.subOrigV_getD_lt_and_pred hx_lt
        obtain ⟨_, p, hp, hr_H₀⟩ := keptPortPred_eq_true_iff.mp hfx.2
        obtain ⟨q⟩ := hr_H₀
        have hwalk_H : ∀ {a b : ℕ} (w : H₀.adj.Walk a b) (ha_lt : a < H₀.n)
            (hkept : keptPortPred H₀ s a = true), b = p →
            ((trimNoPortComps H₀ s).adj.induce (Finset.range (trimNoPortComps H₀ s).n : Set ℕ)).Reachable
              ⟨g a, Finset.mem_range.mpr (Wram.subNewId_lt ha_lt hkept)⟩
              ⟨p, Finset.mem_range.mpr (lt_of_lt_of_le hp hbounds.1)⟩ := by
          intro a b w ha_lt hkept hbp
          induction w with
          | @nil a =>
            have hga_eq : g a = p := by rw [hbp]; exact trimNoPortComps_newId_port hsH₀ hp
            have hsub : (⟨g a, Finset.mem_range.mpr (Wram.subNewId_lt ha_lt hkept)⟩ :
                (Finset.range (trimNoPortComps H₀ s).n : Set ℕ)) =
                ⟨p, Finset.mem_range.mpr (lt_of_lt_of_le hp hbounds.1)⟩ := Subtype.ext hga_eq
            rw [hsub]
          | @cons y z d hyz rest ih =>
            have hz_lt : z < H₀.n := (hH₀_valid.adj_lt hyz).2
            have hz_kept : keptPortPred H₀ s z = true :=
              keptPortPred_eq_true_iff.mpr ⟨hz_lt, p, hp,
                rest.reachable.trans (hbp ▸ SimpleGraph.Reachable.refl _)⟩
            have hgy := Wram.subNewId_lt ha_lt hkept
            have hgz := Wram.subNewId_lt hz_lt hz_kept
            have hstep : ((trimNoPortComps H₀ s).adj.induce
                (Finset.range (trimNoPortComps H₀ s).n : Set ℕ)).Adj
                ⟨g y, Finset.mem_range.mpr hgy⟩ ⟨g z, Finset.mem_range.mpr hgz⟩ := by
              rw [SimpleGraph.induce_adj, trimNoPortComps_adj_iff hH₀_valid hgy hgz,
                Wram.subOrigV_getD_subNewId ha_lt hkept,
                Wram.subOrigV_getD_subNewId hz_lt hz_kept]
              exact hyz
            exact hstep.reachable.trans (ih hz_lt hz_kept hbp)
        have hxp := hwalk_H q hfx.1 hfx.2 rfl
        have hgx_eq : g (f x.1) = x.1 := Wram.subNewId_subOrigV_getD hx_lt
        have hx_sub : (⟨g (f x.1), Finset.mem_range.mpr (Wram.subNewId_lt hfx.1 hfx.2)⟩ :
            (Finset.range (trimNoPortComps H₀ s).n : Set ℕ)) = x := Subtype.ext hgx_eq
        rw [hx_sub] at hxp
        obtain ⟨u, huD, hup⟩ := hD_adj_ports p hp
        have hpu : ((trimNoPortComps H₀ s).adj.induce
            (Finset.range (trimNoPortComps H₀ s).n : Set ℕ)).Adj
            ⟨p, Finset.mem_range.mpr (lt_of_lt_of_le hp hbounds.1)⟩
            ⟨u, (Finset.mem_sdiff.mp (hD_sub huD)).1⟩ := (trimNoPortComps H₀ s).adj.adj_symm hup
        exact hxp.trans (hpu.reachable.trans (hD_to_j₀ u huD))
      exact { preconnected := fun x y => (hto_j₀ x).trans (hto_j₀ y).symm,
              nonempty := ⟨⟨g j₀, hj₀_rng⟩⟩ }
    exact ⟨trimNoPortComps_isSimple hH₀_simple s, hbounds.1, hH_conn,
      D, ⟨g j₀, Finset.mem_image.mpr ⟨j₀, Graph.self_mem_compOff hj₀_hw, rfl⟩⟩,
      hD_sub, hD_conn, hD_closed, hD_adj_ports⟩
  exact ⟨hn_le, hfull, htf_sub⟩

/-! ## Induced context and Lemma 14.2 linkage preservation -/

/-- The context on a subset `R ⊆ V(G)` whose adjacencies are the edges of `G[R]`. -/
def inducedContext (G : Graph) (R : Finset ℕ) : Context where
  verts := R
  adj :=
    { Adj := fun u v => u ∈ R ∧ v ∈ R ∧ G.adj.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, G.adj.adj_symm h⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => G.adj.loopless.irrefl _ h⟩ }
  adj_verts _ _ h := ⟨h.1, h.2.1⟩

/-- Helper: build a piece on `ports' = (ports c).image embR` from a piece on `ports c` by
precomposing `portVert` with the inverse `origV`. -/
def reindexPiece {ports : Finset ℕ} {embR origV : ℕ → ℕ}
    (horig : ∀ v ∈ ports, origV (embR v) = v)
    (P : Piece ports) : Piece (ports.image embR) where
  graph := P.graph
  portVert := fun q => P.portVert (origV q)
  valid := P.valid
  portVert_lt := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [horig p hp]; exact P.portVert_lt p hp
  portVert_inj := fun q₁ hq₁ q₂ hq₂ hEq => by
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hq₂
    dsimp only at hEq
    rw [horig p₁ hp₁, horig p₂ hp₂] at hEq
    exact congrArg embR (P.portVert_inj hp₁ hp₂ hEq)

/-- **Linkage preservation via Lemma 14.2** (proof of Lemma 8.4: "Exchange at the
terminals (Lemma 14.2) preserves the links from `R` to `Ω`"):
given an assembly of `G` over `inducedContext G R` with pieces `P_orig` and an assembly of `J` over
`Context.ofGraph C_R` (where `C_R ≅ G[R]` via `embR / origV`) with replacement pieces `P_new`
having the same terminal folios on every terminal set, any `k`-linkage from `R` to `Ω` in `G` lifts
to a `k`-linkage from `Finset.range C_R.n` to `Ω.image embR` in `J`. -/
theorem hasDisjointPaths_of_compaction {G J C_R : Graph} (hG : G.IsValid) (hCR : C_R.IsValid)
    {R Ω : Finset ℕ} (hΩR : Ω ⊆ R) (hR : R ⊆ Finset.range G.n)
    {embR origV : ℕ → ℕ}
    (hemb_lt : ∀ v ∈ R, embR v < C_R.n)
    (horig_mem : ∀ i < C_R.n, origV i ∈ R)
    (hemb_orig : ∀ i < C_R.n, embR (origV i) = i)
    (horig_emb : ∀ v ∈ R, origV (embR v) = v)
    (hCR_adj : ∀ u < C_R.n, ∀ v < C_R.n, C_R.adj.Adj u v ↔ G.adj.Adj (origV u) (origV v))
    {numC : ℕ} {ports : Fin numC → Finset ℕ}
    (hports_sub : ∀ c, ports c ⊆ R)
    {P_orig : ∀ c : Fin numC, Piece (ports c)}
    {P_new : ∀ c : Fin numC, Piece ((ports c).image embR)}
    (A_orig : Assembly G (inducedContext G R) ports P_orig)
    (A_new : Assembly J (Context.ofGraph C_R hCR) (fun c => (ports c).image embR) P_new)
    (hterm : ∀ c : Fin numC,
      (P_new c).terminalFolio = (reindexPiece (fun v hv => horig_emb v (hports_sub c hv)) (P_orig c)).terminalFolio)
    {S' : Finset ℕ} (hS' : S' ⊆ Finset.range C_R.n)
    (hlink : G.HasDisjointPaths (S'.image origV) Ω (S'.image origV).card) :
    J.HasDisjointPaths S' (Ω.image embR) S'.card := by
  classical
  -- Step 1: Build the relabelled assembly `G' := assemble C_R ports' P_orig'` isomorphic to `G`.
  let ports' : Fin numC → Finset ℕ := fun c => (ports c).image embR
  let P_orig' : ∀ c : Fin numC, Piece (ports' c) := fun c =>
    reindexPiece (fun v hv => horig_emb v (hports_sub c hv)) (P_orig c)
  have hports'_sub : ∀ c, ports' c ⊆ Finset.range C_R.n := by
    intro c q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr (hemb_lt p (hports_sub c hp))
  let G' : Graph := assemble C_R ports' P_orig'
  have A_G' : Assembly G' (Context.ofGraph C_R hCR) ports' P_orig' :=
    assemble_assembly hCR ports' P_orig' hports'_sub
  have hG'_valid : G'.IsValid := assemble_isValid hCR ports' P_orig' hports'_sub
  -- Construct the vertex map `φ : V(G) → V(G')` sending `v ∈ R` to `embR v` and private vertices
  -- of `P_orig c` to the corresponding private vertices of `P_orig' c` in `G'`.
  have hpriv_ex : ∀ w : ℕ, w < G.n → w ∉ R →
      ∃ (c : Fin numC) (v : ℕ), v < (P_orig c).graph.n ∧ A_orig.emb c v = w := by
    intro w hw hwR
    rcases A_orig.vert_cover w hw with hR' | ⟨c, v, hv, heq⟩
    · exact absurd hR' hwR
    · exact ⟨c, v, hv, heq⟩
  let φ (w : ℕ) : ℕ :=
    if w ∈ R then embR w
    else if h : w < G.n ∧ w ∉ R then
      let c := (hpriv_ex w h.1 h.2).choose
      let v := (hpriv_ex w h.1 h.2).choose_spec.choose
      A_G'.emb c v
    else 0
  have hφ_R : ∀ w ∈ R, φ w = embR w := fun w hw => by simp [φ, hw]
  have hφ_emb : ∀ (c : Fin numC) (v : ℕ), v < (P_orig c).graph.n →
      φ (A_orig.emb c v) = A_G'.emb c v := by
    intro c v hv
    by_cases hR' : A_orig.emb c v ∈ R
    · rw [hφ_R _ hR']
      obtain ⟨p, hp, rfl⟩ := (A_orig.emb_mem_ctx c v hv).mp hR'
      rw [A_orig.emb_port c p hp]
      have hp' : embR p ∈ ports' c := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hport_eq : (P_orig' c).portVert (embR p) = (P_orig c).portVert p := by
        simp [P_orig', reindexPiece, horig_emb p (hports_sub c hp)]
      rw [← hport_eq, A_G'.emb_port c (embR p) hp']
    · have hw_lt : A_orig.emb c v < G.n := A_orig.emb_lt c v hv
      simp only [φ, hR', ↓reduceIte, hw_lt, not_false_eq_true, and_self, ↓reduceDIte]
      have huniq : ∀ (c₁ : Fin numC) (v₁ : ℕ), v₁ < (P_orig c₁).graph.n →
          A_orig.emb c₁ v₁ = A_orig.emb c v → A_G'.emb c₁ v₁ = A_G'.emb c v := by
        intro c₁ v₁ hv₁ heq₁
        have hc_eq : c = c₁ := A_orig.private_unique hv hv₁ hR' heq₁.symm
        subst hc_eq
        have hv_eq : v = v₁ := A_orig.emb_inj c hv hv₁ heq₁.symm
        subst hv_eq; rfl
      have hspec := (hpriv_ex (A_orig.emb c v) hw_lt hR').choose_spec.choose_spec
      exact huniq _ _ hspec.1 hspec.2
  have hφ_lt : ∀ w < G.n, φ w < G'.n := by
    intro w hw
    rcases A_orig.vert_cover w hw with hR' | ⟨c, v, hv, rfl⟩
    · rw [hφ_R w hR']; exact A_G'.ctx_lt (embR w) (Finset.mem_range.mpr (hemb_lt w hR'))
    · rw [hφ_emb c v hv]; exact A_G'.emb_lt c v hv
  have hφ_inj : Set.InjOn φ (Finset.range G.n : Set ℕ) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hw₁' : w₁ < G.n := Finset.mem_range.mp hw₁
    have hw₂' : w₂ < G.n := Finset.mem_range.mp hw₂
    by_cases h1 : w₁ ∈ R <;> by_cases h2 : w₂ ∈ R
    · rw [hφ_R w₁ h1, hφ_R w₂ h2] at hEq
      have := congrArg origV hEq
      rwa [horig_emb w₁ h1, horig_emb w₂ h2] at this
    · obtain ⟨c₂, v₂, hv₂, rfl⟩ := hpriv_ex w₂ hw₂' h2
      rw [hφ_R w₁ h1, hφ_emb c₂ v₂ hv₂] at hEq
      have hctx : A_G'.emb c₂ v₂ ∈ (Context.ofGraph C_R hCR).verts := by
        rw [← hEq]; exact Finset.mem_range.mpr (hemb_lt w₁ h1)
      obtain ⟨q, hq, hv₂_eq⟩ := (A_G'.emb_mem_ctx c₂ v₂ hv₂).mp hctx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hv₂_eq' : (P_orig c₂).portVert p = v₂ := by
        simpa [P_orig', reindexPiece, horig_emb p (hports_sub c₂ hp)] using hv₂_eq
      rw [← hv₂_eq', A_orig.emb_port c₂ p hp] at h2
      exact absurd (hports_sub c₂ hp) h2
    · obtain ⟨c₁, v₁, hv₁, rfl⟩ := hpriv_ex w₁ hw₁' h1
      rw [hφ_emb c₁ v₁ hv₁, hφ_R w₂ h2] at hEq
      have hctx : A_G'.emb c₁ v₁ ∈ (Context.ofGraph C_R hCR).verts := by
        rw [hEq]; exact Finset.mem_range.mpr (hemb_lt w₂ h2)
      obtain ⟨q, hq, hv₁_eq⟩ := (A_G'.emb_mem_ctx c₁ v₁ hv₁).mp hctx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hv₁_eq' : (P_orig c₁).portVert p = v₁ := by
        simpa [P_orig', reindexPiece, horig_emb p (hports_sub c₁ hp)] using hv₁_eq
      rw [← hv₁_eq', A_orig.emb_port c₁ p hp] at h1
      exact absurd (hports_sub c₁ hp) h1
    · obtain ⟨c₁, v₁, hv₁, rfl⟩ := hpriv_ex w₁ hw₁' h1
      obtain ⟨c₂, v₂, hv₂, rfl⟩ := hpriv_ex w₂ hw₂' h2
      rw [hφ_emb c₁ v₁ hv₁, hφ_emb c₂ v₂ hv₂] at hEq
      have hpriv₁ : A_G'.emb c₁ v₁ ∉ (Context.ofGraph C_R hCR).verts := by
        intro hctx
        obtain ⟨q, hq, hv₁_eq⟩ := (A_G'.emb_mem_ctx c₁ v₁ hv₁).mp hctx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hv₁_eq' : (P_orig c₁).portVert p = v₁ := by
          simpa [P_orig', reindexPiece, horig_emb p (hports_sub c₁ hp)] using hv₁_eq
        rw [← hv₁_eq', A_orig.emb_port c₁ p hp] at h1
        exact h1 (hports_sub c₁ hp)
      have hc_eq : c₁ = c₂ := A_G'.private_unique hv₁ hv₂ hpriv₁ hEq
      subst hc_eq
      have hv_eq : v₁ = v₂ := A_G'.emb_inj c₁ hv₁ hv₂ hEq
      subst hv_eq; rfl
  have hφ_adj : ∀ u < G.n, ∀ v < G.n, G.adj.Adj u v → G'.adj.Adj (φ u) (φ v) := by
    intro u hu v hv hadj
    rcases (A_orig.adj_iff u v).mp hadj with ⟨huR, hvR, hGuv⟩ | ⟨c, a, ha, b, hb, hab, rfl, rfl⟩
    · rw [hφ_R u huR, hφ_R v hvR]
      apply A_G'.adj_of_ctx
      change C_R.adj.Adj (embR u) (embR v)
      rw [hCR_adj _ (hemb_lt u huR) _ (hemb_lt v hvR), horig_emb u huR, horig_emb v hvR]
      exact hGuv
    · rw [hφ_emb c a ha, hφ_emb c b hb]
      exact A_G'.adj_of_piece c ha hb hab
  -- Step 2: Convert `hlink` in `G` into a terminal partition realized in `G'`.
  have hS_card : (S'.image origV).card = S'.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hEq => ?_
    have := congrArg embR hEq
    rwa [hemb_orig x (Finset.mem_range.mp (hS' hx)),
         hemb_orig y (Finset.mem_range.mp (hS' hy))] at this
  rw [hS_card] at hlink
  obtain ⟨P, hP_disj⟩ := hlink
  -- Map endpoints to `Finset.range C_R.n`.
  let sPt (i : Fin S'.card) : ℕ := embR (P i).start
  let tPt (i : Fin S'.card) : ℕ := embR (P i).finish
  have hsPt_mem : ∀ i, sPt i ∈ S' := by
    intro i
    obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (P i).start_mem
    simp only [sPt, ← hEq, hemb_orig x (Finset.mem_range.mp (hS' hx))]
    exact hx
  have htPt_mem : ∀ i, tPt i ∈ Ω.image embR := fun i =>
    Finset.mem_image.mpr ⟨(P i).finish, (P i).finish_mem, rfl⟩
  let blk (i : Fin S'.card) : Finset ℕ := {sPt i, tPt i}
  let X' : Finset ℕ := Finset.univ.biUnion blk
  have hX'_sub : X' ⊆ Finset.range C_R.n := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hvi
    rcases hvi with rfl | rfl
    · exact hS' (hsPt_mem i)
    · exact Finset.mem_range.mpr (hemb_lt (P i).finish (hΩR (P i).finish_mem))
  have hblk_disj : ∀ i j : Fin S'.card, i ≠ j → Disjoint (blk i) (blk j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hvi hvj
    have hstartR : ∀ l, (P l).start ∈ R := fun l => by
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (P l).start_mem
      rw [← hEq]; exact horig_mem x (Finset.mem_range.mp (hS' hx))
    have hfinR : ∀ l, (P l).finish ∈ R := fun l => hΩR (P l).finish_mem
    have hinjR : ∀ a ∈ R, ∀ b ∈ R, embR a = embR b → a = b := fun a ha b hb h => by
      have := congrArg origV h; rwa [horig_emb a ha, horig_emb b hb] at this
    rcases hvi with rfl | rfl <;> rcases hvj with hEq | hEq
    · have hst := hinjR _ (hstartR i) _ (hstartR j) hEq
      have hmem : (P i).start ∈ (P j).walk.support := by rw [hst]; exact (P j).walk.start_mem_support
      exact hP_disj i j hij (P i).start (P i).walk.start_mem_support hmem
    · have hst := hinjR _ (hstartR i) _ (hfinR j) hEq
      have hmem : (P i).start ∈ (P j).walk.support := by rw [hst]; exact (P j).walk.end_mem_support
      exact hP_disj i j hij (P i).start (P i).walk.start_mem_support hmem
    · have hst := hinjR _ (hfinR i) _ (hstartR j) hEq
      have hmem : (P i).finish ∈ (P j).walk.support := by rw [hst]; exact (P j).walk.start_mem_support
      exact hP_disj i j hij (P i).finish (P i).walk.end_mem_support hmem
    · have hst := hinjR _ (hfinR i) _ (hfinR j) hEq
      have hmem : (P i).finish ∈ (P j).walk.support := by rw [hst]; exact (P j).walk.end_mem_support
      exact hP_disj i j hij (P i).finish (P i).walk.end_mem_support hmem
  have hblk_inj : Function.Injective blk := by
    intro i j hEq
    by_contra hne
    have := hblk_disj i j hne
    rw [hEq, disjoint_self, Finset.bot_eq_empty] at this
    exact Finset.insert_ne_empty (sPt j) {tPt j} this
  let Tlink : TerminalPartition X' :=
    { blocks := Finset.univ.image blk
      subset := fun b hb => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        exact Finset.subset_biUnion_of_mem blk (Finset.mem_univ i)
      nonempty := fun b hb => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨sPt i, Finset.mem_insert_self _ _⟩
      pairwiseDisjoint := by
        intro b₁ hb₁ b₂ hb₂ hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb₂
        exact hblk_disj i j (fun h => hne (congrArg blk h)) }
  -- Helper: vertices on each walk `(P i).walk` are `< G.n`.
  have hwalk_lt : ∀ i : Fin S'.card, ∀ w ∈ (P i).walk.support, w < G.n := by
    intro i w hw
    have hstart_lt : (P i).start < G.n := by
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (P i).start_mem
      rw [← hEq]; exact Finset.mem_range.mp (hR (horig_mem x (Finset.mem_range.mp (hS' hx))))
    have haux : ∀ {a b : ℕ} (q : G.adj.Walk a b), a < G.n → ∀ z ∈ q.support, z < G.n := by
      intro a b q ha z hz
      induction q with
      | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
      | @cons x y c hxy _ ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact ih (hG.adj_lt hxy).2 hz
    exact haux (P i).walk hstart_lt w hw
  -- Show `Tlink.Realizes G'` using `B(blk i) := (P i).walk.support.toFinset.image φ`.
  have hTlink_G' : Tlink.Realizes G' := by
    let B (b : Finset ℕ) : Finset ℕ :=
      if h : ∃ i : Fin S'.card, blk i = b then
        (P h.choose).walk.support.toFinset.image φ
      else ∅
    have hB_blk : ∀ i : Fin S'.card, B (blk i) = (P i).walk.support.toFinset.image φ := by
      intro i
      have hex : ∃ j : Fin S'.card, blk j = blk i := ⟨i, rfl⟩
      simp only [B, hex, ↓reduceDIte]
      have : hex.choose = i := hblk_inj hex.choose_spec
      rw [this]
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro b hb v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      rw [hB_blk i] at hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact hφ_lt w (hwalk_lt i w (List.mem_toFinset.mp hw))
    · intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      rw [hB_blk i]
      let A := (P i).walk.support.toFinset
      have hstartA : (P i).start ∈ A := List.mem_toFinset.mpr (P i).walk.start_mem_support
      have hreach_start : ∀ {a c : ℕ} (q : G.adj.Walk a c)
          (hq : ∀ z ∈ q.support, z ∈ A) (z : ℕ) (hz : z ∈ q.support),
          (G'.adj.induce ((A.image φ : Finset ℕ) : Set ℕ)).Reachable
            ⟨φ a, Finset.mem_image.mpr ⟨a, hq a q.start_mem_support, rfl⟩⟩
            ⟨φ z, Finset.mem_image.mpr ⟨z, hq z hz, rfl⟩⟩ := by
        intro a c q hq z hz
        induction q with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz; exact SimpleGraph.Reachable.refl _
        | @cons x y d hxy q' ih =>
          have hq' : ∀ w ∈ q'.support, w ∈ A := fun w hw => hq w (by simp [hw])
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact SimpleGraph.Reachable.refl _
          · have hx_lt : x < G.n := hwalk_lt i x (List.mem_toFinset.mp (hq x (by simp)))
            have hy_lt : y < G.n := hwalk_lt i y (List.mem_toFinset.mp (hq y (by simp)))
            have hstep : (G'.adj.induce ((A.image φ : Finset ℕ) : Set ℕ)).Adj
                ⟨φ x, Finset.mem_image.mpr ⟨x, hq x (by simp), rfl⟩⟩
                ⟨φ y, Finset.mem_image.mpr ⟨y, hq y (by simp), rfl⟩⟩ := hφ_adj x hx_lt y hy_lt hxy
            exact hstep.reachable.trans (ih hq' hz)
      refine { preconnected := fun u v => ?_,
               nonempty := ⟨⟨φ (P i).start, Finset.mem_image.mpr ⟨(P i).start, hstartA, rfl⟩⟩⟩ }
      obtain ⟨wu, hwu, hφu⟩ := Finset.mem_image.mp u.2
      obtain ⟨wv, hwv, hφv⟩ := Finset.mem_image.mp v.2
      have hq : ∀ z ∈ (P i).walk.support, z ∈ A := fun z hz => List.mem_toFinset.mpr hz
      have hru := hreach_start (P i).walk hq wu (List.mem_toFinset.mp hwu)
      have hrv := hreach_start (P i).walk hq wv (List.mem_toFinset.mp hwv)
      have hu' : (⟨φ wu, Finset.mem_image.mpr ⟨wu, hwu, rfl⟩⟩ : ((A.image φ : Finset ℕ) : Set ℕ)) = u :=
        Subtype.ext hφu
      have hv' : (⟨φ wv, Finset.mem_image.mpr ⟨wv, hwv, rfl⟩⟩ : ((A.image φ : Finset ℕ) : Set ℕ)) = v :=
        Subtype.ext hφv
      rw [hu'] at hru; rw [hv'] at hrv
      exact hru.symm.trans hrv
    · intro b₁ hb₁ b₂ hb₂ hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb₂
      have hij : i ≠ j := fun h => hne (congrArg blk h)
      rw [hB_blk i, hB_blk j, Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hvi
      obtain ⟨w₂, hw₂, hEq⟩ := Finset.mem_image.mp hvj
      have hw_eq : w₁ = w₂ := hφ_inj
        (Finset.mem_range.mpr (hwalk_lt i w₁ (List.mem_toFinset.mp hw₁)))
        (Finset.mem_range.mpr (hwalk_lt j w₂ (List.mem_toFinset.mp hw₂))) hEq.symm
      subst hw_eq
      exact hP_disj i j hij w₁ (List.mem_toFinset.mp hw₁) (List.mem_toFinset.mp hw₂)
    · intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      rw [hB_blk i]
      ext v
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hvX'⟩
        obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvX'
        have hij : i = j := by
          by_contra hne
          have hstartR : (P j).start ∈ R := by
            obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (P j).start_mem
            rw [← hEq]; exact horig_mem x (Finset.mem_range.mp (hS' hx))
          have hfinR : (P j).finish ∈ R := hΩR (P j).finish_mem
          simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hvj
          rcases hvj with hEq | hEq
          · have hEq' : φ w = φ (P j).start := by rwa [hφ_R _ hstartR]
            have hwj : w = (P j).start := hφ_inj
              (Finset.mem_range.mpr (hwalk_lt i w (List.mem_toFinset.mp hw)))
              (Finset.mem_range.mpr (hwalk_lt j _ (P j).walk.start_mem_support)) hEq'
            exact hP_disj i j hne w (List.mem_toFinset.mp hw) (hwj ▸ (P j).walk.start_mem_support)
          · have hEq' : φ w = φ (P j).finish := by rwa [hφ_R _ hfinR]
            have hwj : w = (P j).finish := hφ_inj
              (Finset.mem_range.mpr (hwalk_lt i w (List.mem_toFinset.mp hw)))
              (Finset.mem_range.mpr (hwalk_lt j _ (P j).walk.end_mem_support)) hEq'
            exact hP_disj i j hne w (List.mem_toFinset.mp hw) (hwj ▸ (P j).walk.end_mem_support)
        subst hij; exact hvj
      · intro hvi
        refine ⟨?_, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩⟩
        simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hvi
        have hstartR : (P i).start ∈ R := by
          obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (P i).start_mem
          rw [← hEq]; exact horig_mem x (Finset.mem_range.mp (hS' hx))
        have hfinR : (P i).finish ∈ R := hΩR (P i).finish_mem
        rcases hvi with rfl | rfl
        · exact ⟨(P i).start, List.mem_toFinset.mpr (P i).walk.start_mem_support, hφ_R _ hstartR⟩
        · exact ⟨(P i).finish, List.mem_toFinset.mpr (P i).walk.end_mem_support, hφ_R _ hfinR⟩
  -- Step 3: Apply **Lemma 14.2 (`lemma_14_2_terminalPartitions`)** to transport `Tlink` from `G'`
  -- to
  -- `J`!
  have htp_eq := lemma_14_2_terminalPartitions A_G' A_new hX'_sub (fun c => (hterm c).symm)
  have hTlink_J : Tlink.Realizes J := by
    have : Tlink ∈ terminalPartitions G' X' := hTlink_G'
    rw [htp_eq] at this
    exact this
  -- Step 4: Extract `S'.card` pairwise vertex-disjoint `S'–(Ω.image embR)` paths in `J`.
  obtain ⟨BJ, hBJ_sub, hBJ_conn, hBJ_disj, hBJ_inter⟩ := hTlink_J
  have hpath_ex : ∀ i : Fin S'.card,
      ∃ w : J.adj.Walk (sPt i) (tPt i), w.IsPath ∧ ∀ v ∈ w.support, v ∈ BJ (blk i) := by
    intro i
    have hbi : blk i ∈ Tlink.blocks := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hbi_eq : BJ (blk i) ∩ X' = blk i := hBJ_inter (blk i) hbi
    have hsB : sPt i ∈ BJ (blk i) := by
      have hs_blk : sPt i ∈ blk i := Finset.mem_insert_self (sPt i) {tPt i}
      rw [← hbi_eq] at hs_blk
      exact (Finset.mem_inter.mp hs_blk).1
    have htB : tPt i ∈ BJ (blk i) := by
      have ht_blk : tPt i ∈ blk i := Finset.mem_insert_of_mem (Finset.mem_singleton_self (tPt i))
      rw [← hbi_eq] at ht_blk
      exact (Finset.mem_inter.mp ht_blk).1
    obtain ⟨q⟩ := (hBJ_conn _ hbi).preconnected ⟨sPt i, hsB⟩ ⟨tPt i, htB⟩
    let p := (q.map (SimpleGraph.Embedding.induce _).toHom).toPath
    refine ⟨p.1, p.2, fun v hv => ?_⟩
    have hv' := SimpleGraph.Walk.support_toPath_subset_support _ hv
    have hmem_ind : ∀ {a b : (BJ (blk i) : Set ℕ)} (r : (J.adj.induce (BJ (blk i) : Set ℕ)).Walk a b)
        {z : ℕ}, z ∈ (r.map (SimpleGraph.Embedding.induce _).toHom).support → z ∈ BJ (blk i) := by
      intro a b r z hz
      induction r with
      | @nil a => simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ Finset.mem_coe.mp a.2
      | @cons x y d _ r' ih =>
        simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact Finset.mem_coe.mp x.2
        · exact ih hz'
    exact hmem_ind q hv'
  choose W hW_path hW_sub using hpath_ex
  refine ⟨fun i => ⟨sPt i, tPt i, hsPt_mem i, htPt_mem i, W i, hW_path i⟩, fun i j hij v hvi hvj => ?_⟩
  have hbi : blk i ∈ Tlink.blocks := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hbj : blk j ∈ Tlink.blocks := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  exact Finset.disjoint_left.mp (hBJ_disj _ hbi _ hbj (fun h => hij (hblk_inj h)))
    (hW_sub i v hvi) (hW_sub j v hvj)

/-! ## Replacement witness of **Lemma 8.4** -/

/-- Structural witness of **Lemma 8.4 (Replacing components by bounded graphs)** (Section 8):
`J` is built from `(G, Ω)` by replacing every component off a linked bag `R ⊇ Ω` (`IsLinkedBag G Ω R k`)
at its same terminals `ports c ⊆ R` (`|ports c| < k`) by a simple replacement piece of order at most
`M` that preserves all disjoint terminal partitions on `ports c` and is either a terminal clique or
a connected graph with a private component adjacent to every terminal, and any at most `k` society
vertices of `R` (mapped into `J` via `embR`) link disjointly to `Ω` (mapped via `embR`) in `J`. -/
structure CompactionWitness (G : Graph) (Ω : Finset ℕ) (k M : ℕ) (J : Graph) where
  /-- The linked bag `R ⊇ Ω` from Lemma 8.2. -/
  R : Finset ℕ
  /-- `R` is `k`-linked to `Ω` in `G` and every component of `G - R` has `< k` terminals. -/
  hLinked : IsLinkedBag G Ω R k
  /-- `J` is a valid graph. -/
  J_valid : J.IsValid
  /-- The induced subgraph `C_R ≅ G[R]` renumbered on `0, …, C_R.n - 1`. -/
  C_R : Graph
  C_R_valid : C_R.IsValid
  /-- Bijection `(embR, origV)` between `R` and `Finset.range C_R.n`. -/
  embR : ℕ → ℕ
  origV : ℕ → ℕ
  embR_lt : ∀ v ∈ R, embR v < C_R.n
  origV_mem : ∀ i < C_R.n, origV i ∈ R
  embR_origV : ∀ i < C_R.n, embR (origV i) = i
  origV_embR : ∀ v ∈ R, origV (embR v) = v
  C_R_adj_iff : ∀ u < C_R.n, ∀ v < C_R.n, C_R.adj.Adj u v ↔ G.adj.Adj (origV u) (origV v)
  /-- Number of omitted components of `G - R`. -/
  numC : ℕ
  /-- Terminal set `S_c = N_G(C_c) ⊆ R` of each component `c < numC`. -/
  ports : Fin numC → Finset ℕ
  ports_sub : ∀ c, ports c ⊆ R
  ports_card_lt : ∀ c, (ports c).card < k
  /-- Original component pieces (edges with a private end) forming an assembly of `G`. -/
  P_orig : ∀ c : Fin numC, Piece (ports c)
  A_orig : Assembly G (inducedContext G R) ports P_orig
  /-- Bounded replacement pieces forming an assembly of `J` over `C_R` at the same terminals. -/
  P_new : ∀ c : Fin numC, Piece ((ports c).image embR)
  A_new : Assembly J (Context.ofGraph C_R C_R_valid) (fun c => (ports c).image embR) P_new
  /-- Each replacement piece is simple of order `≤ M`, preserves all terminal partitions on its
  terminals, and is either a terminal clique or a connected graph with a full private component. -/
  rep_simple : ∀ c, (P_new c).graph.IsSimple
  rep_order_le : ∀ c, (P_new c).graph.n ≤ M
  rep_portVert_range : ∀ c, ((ports c).image embR).image (P_new c).portVert =
    Finset.range (ports c).card
  rep_term_eq : ∀ c,
    (P_new c).terminalFolio =
      (reindexPiece (fun v hv => origV_embR v (ports_sub c hv)) (P_orig c)).terminalFolio
  rep_shape : ∀ c,
    IsPortClique (P_new c).graph (ports c).card ∨
      HasFullPrivateComp (P_new c).graph (ports c).card
  /-- Any at most `k` society vertices of `R` (mapped into `J` by `embR`) link disjointly to `Ω` in
  `J`. -/
  hLinks : ∀ S : Finset ℕ, S ⊆ Finset.range C_R.n → S.card ≤ k →
    J.HasDisjointPaths S (Ω.image embR) S.card

/-- Helper: build the canonical terminal-first component piece `compPiece G C S_list` on `S ∪ C`
(where terminals `S_list` are vertices `0, …, s - 1` and private vertices `C_list` are
`s, …, s + |C| - 1`), keeping all edges of `G` with at least one end in `C`. -/
def compPieceGraph (G : Graph) (S_list C_list : List ℕ) : Graph :=
  let verts := S_list ++ C_list
  let toId (v : ℕ) : ℕ := verts.idxOf v
  { n := verts.length
    edges := (G.edges.filter fun e => decide ((e.1 ∈ C_list ∧ e.2 ∈ verts) ∨ (e.2 ∈ C_list ∧ e.1 ∈ verts))).map
      fun e => (toId e.1, toId e.2) }

theorem compPieceGraph_isValid {G : Graph} {S_list C_list : List ℕ} :
    (compPieceGraph G S_list C_list).IsValid := by
  intro e he
  simp only [compPieceGraph, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨e₀, ⟨_, h1 | h2⟩, rfl⟩ := he
  · exact ⟨List.idxOf_lt_length_of_mem (List.mem_append_right S_list h1.1),
      List.idxOf_lt_length_of_mem h1.2⟩
  · exact ⟨List.idxOf_lt_length_of_mem h2.2,
      List.idxOf_lt_length_of_mem (List.mem_append_right S_list h2.1)⟩

theorem compPieceGraph_adj_iff {G : Graph} {S_list C_list : List ℕ}
    (hnd : (S_list ++ C_list).Nodup) {a b : ℕ}
    (ha : a < (S_list ++ C_list).length) (hb : b < (S_list ++ C_list).length) :
    (compPieceGraph G S_list C_list).adj.Adj a b ↔
      ((S_list ++ C_list)[a]'ha ∈ C_list ∨ (S_list ++ C_list)[b]'hb ∈ C_list) ∧
      G.adj.Adj ((S_list ++ C_list)[a]'ha) ((S_list ++ C_list)[b]'hb) := by
  wr_set verts := S_list ++ C_list
  have hmemA : verts[a]'ha ∈ verts := List.getElem_mem ha
  have hmemB : verts[b]'hb ∈ verts := List.getElem_mem hb
  have hidxA : verts.idxOf (verts[a]'ha) = a := List.Nodup.idxOf_getElem hnd a ha
  have hidxB : verts.idxOf (verts[b]'hb) = b := List.Nodup.idxOf_getElem hnd b hb
  constructor
  · rintro ⟨hne, e, he, hj⟩
    simp only [compPieceGraph, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨e₀, ⟨he₀, hpriv⟩, rfl⟩ := he
    have hne' : verts[a]'ha ≠ verts[b]'hb := fun h => hne ((List.Nodup.getElem_inj_iff hnd).mp h)
    have he1_v : e₀.1 ∈ verts := by rcases hpriv with ⟨h1, _⟩ | ⟨_, h2⟩; exact List.mem_append_right _ h1; exact h2
    have he2_v : e₀.2 ∈ verts := by rcases hpriv with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2; exact List.mem_append_right _ h1
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      have he1 : e₀.1 = verts[a]'ha := by
        have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem he1_v)
        rw [← hg]; congr 1
      have he2 : e₀.2 = verts[b]'hb := by
        have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem he2_v)
        rw [← hg]; congr 1
      refine ⟨?_, hne', e₀, he₀, Or.inl ⟨he1, he2⟩⟩
      rcases hpriv with ⟨hc, _⟩ | ⟨hc, _⟩
      · exact Or.inl (he1 ▸ hc)
      · exact Or.inr (he2 ▸ hc)
    · dsimp only at h1 h2
      have he1 : e₀.1 = verts[b]'hb := by
        have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem he1_v)
        rw [← hg]; congr 1
      have he2 : e₀.2 = verts[a]'ha := by
        have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem he2_v)
        rw [← hg]; congr 1
      refine ⟨?_, hne', e₀, he₀, Or.inr ⟨he1, he2⟩⟩
      rcases hpriv with ⟨hc, _⟩ | ⟨hc, _⟩
      · exact Or.inr (he1 ▸ hc)
      · exact Or.inl (he2 ▸ hc)
  · rintro ⟨hpriv, hne', e₀, he₀, hj⟩
    have hne : a ≠ b := fun h => hne' (by subst h; rfl)
    refine ⟨hne, (verts.idxOf e₀.1, verts.idxOf e₀.2), ?_, ?_⟩
    · simp only [compPieceGraph, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hpriv with hA | hB
        · exact Or.inl ⟨h1.symm ▸ hA, h2.symm ▸ hmemB⟩
        · exact Or.inr ⟨h2.symm ▸ hB, h1.symm ▸ hmemA⟩
      · rcases hpriv with hA | hB
        · exact Or.inr ⟨h2.symm ▸ hA, h1.symm ▸ hmemB⟩
        · exact Or.inl ⟨h1.symm ▸ hB, h2.symm ▸ hmemA⟩
    · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm ▸ hidxA, h2.symm ▸ hidxB⟩
      · exact Or.inr ⟨h1.symm ▸ hidxB, h2.symm ▸ hidxA⟩

end MinorDecomp
