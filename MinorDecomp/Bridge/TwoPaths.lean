module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Lean.Defs
public import MinorDecomp.Crooked.CyclicOrder
import MinorDecomp.Bridge.Society
import MinorDecomp.Bridge.BoundaryCycle
import MinorDecomp.Bridge.SphereRotation
import MinorDecomp.Bridge.RuralSphere
import MinorDecomp.Plane.NonAlternating
import MinorDecomp.Maps.BaseOps
import GraphMinor.GM09.Results
import GraphMinor.GM09.RuralClean
import GraphMinor.GM19.Section6Tri

/-!
# The Two Paths Theorem for societies (Claim 8.B / `[KTW, Theorem 2.1, v2]`)

This file formalizes and proves the disk criterion ("The disk criterion", Claim 8.B) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026), which cites Kawarabayashi, Thomas, and Wollan, *Quickly Excluding a Non-Planar
Graph*, `arXiv:2010.12397v2`, Theorem 2.1 (p. 7):

> **Theorem 2.1 (`[KTW, Theorem 2.1, v2]`, p. 7).** An internally 4-connected society `(G, Ω)` has
> no cross if and only if `G` can be drawn in a disk with the vertices of `V(Ω)` drawn on the
> boundary of the disk in the order given by `Ω`.

In `[KTW]` (Section 2, pp. 6–7):
* A *cross* in `(G, Ω)` is a pair of vertex-disjoint `Ω`-paths (paths with distinct ends in `V(Ω)`
  and no internal vertex in `V(Ω)`, i.e. *proper* paths — matching Lemma 8.3's "no proper cross")
  whose endpoints alternate in the cyclic order `Ω`.
* A society `(G, Ω)` is *internally 4-connected* if `|V(Ω)| ≥ 4` and there is no separation
  `(A, D)` of `G` of order `t = |A ∩ D| ≤ 3` with `V(Ω) ⊆ A`, `D \ A ≠ ∅`, and, when `t = 3`,
  at least four edges in the induced subgraph `G[D]`.

Our paper states this in Section 8 ("The disk criterion"):
> The Two Paths Theorem `[KTW, Theorem 2.1, v2]` says an internally four-connected society is
> cross-free exactly when it embeds in a disk in its specified order. It requires at least four
> boundary vertices. Its connectivity hypothesis excludes a separation `(A, D)` of order at most
> three in which `A` contains the society, `D` has a vertex outside `A`, and, if the separation has
> order three, the subgraph induced by `D` has at least four edges.

## Main results
* `Society.IsInternallyFourConnected`, `Society.HasCross` (allowing inner society vertices),
  `Society.HasProperCross` (proper paths), `Society.EmbedsInDisk`, and `TwoPathsStatement`.
* `Society.hasProperCross_iff_hasCross`: for any valid society, existence of a proper cross and
  existence of a general (possibly improper) cross coincide — two crossing paths passing through
  society vertices can be cut to proper ones.
* `Society.EmbedsInDisk.not_hasCross` (easy direction): proved from
  `NodeMap.no_alternating_contacts_crosses` (`MinorDecomp/Plane/NonAlternating.lean`).
* `twoPaths : TwoPathsStatement` (hard direction and full equivalence): reduces to the simple
  shadow `S'`, verifies `S'.toGMSociety` is 3-connected, cross-free, and tripod-free (using
  `GraphMinor.GM09.theorem_2_3` to turn any tripod into an internal 3-separation with ≥ 6 induced
  edges), invokes `GraphMinor.GM09.theorem_2_4` to obtain a rural presentation, converts it via
  `BoundaryCycle` and `SphereRotation` into a sphere `NodeMap` with `S.sites` around `f_out`, and
  restores parallel copies and loops via `BaseMap.addEdge` and `BaseMap.addLoop`.
-/

namespace MinorDecomp

open Set Topology

/-! ## Definitions and target statement -/

public section

/-- Number of edges of `G` with both endpoints in `D` (the edge count of the induced subgraph
`G[D]`, counting parallel edges and loops with multiplicity). -/
@[expose] def Graph.inducedEdgeCount (G : Graph) (D : Finset ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin G.m => (G.edge j).1 ∈ D ∧ (G.edge j).2 ∈ D).card

/-- A society `S = (G, Ω)` is *internally four-connected* in the sense of Claim 8.B and
`[KTW, Theorem 2.1, v2]` (`arXiv:2010.12397v2`, p. 7): `|Ω| ≥ 4`, and there is no separation
`(A, D)` of `G` of order `t = |A ∩ D| ≤ 3` with `Ω ⊆ A`, `D \ A ≠ ∅`, and, when `t = 3`, at least
four edges in the graph induced on `D`. -/
@[expose] def Society.IsInternallyFourConnected (S : Society) : Prop :=
  4 ≤ S.sites.length ∧
  ∀ A D : Finset ℕ, S.graph.IsSeparation A D →
    (∀ v ∈ S.sites, v ∈ A) →
    (D \ A).Nonempty →
    (A ∩ D).card ≤ 3 →
    (A ∩ D).card = 3 ∧ S.graph.inducedEdgeCount D < 4

/-- A *cross* in a society `S = (G, Ω)` (general form, allowing internal visits to `Ω`, matching
`GraphMinor.GM09.Society.IsCross`): two vertex-disjoint paths in `G` with distinct endpoints in
`S.sites` that alternate in the cyclic order `S.sites`. -/
@[expose] def Society.HasCross (S : Society) : Prop :=
  ∃ P₁ P₂ : Path,
    P₁.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
    P₂.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
    (∀ v, v ∈ P₁.verts → v ∉ P₂.verts) ∧
    P₁.first ≠ P₁.last ∧ P₂.first ≠ P₂.last ∧
    P₁.first ∈ S.sites ∧ P₁.last ∈ S.sites ∧
    P₂.first ∈ S.sites ∧ P₂.last ∈ S.sites ∧
    Crosses S.sites P₁.first P₁.last P₂.first P₂.last

/-- A *proper cross* in a society `S = (G, Ω)` (`[KTW, Section 2]` and Lemma 8.3):
a cross whose two paths have no internal vertices in `S.sites`. -/
@[expose] def Society.HasProperCross (S : Society) : Prop :=
  ∃ P₁ P₂ : Path,
    (P₁.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
      ∀ v ∈ P₁.inner, v ∉ S.sites) ∧
    (P₂.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
      ∀ v ∈ P₂.inner, v ∉ S.sites) ∧
    (∀ v, v ∈ P₁.verts → v ∉ P₂.verts) ∧
    P₁.first ≠ P₁.last ∧ P₂.first ≠ P₂.last ∧
    P₁.first ∈ S.sites ∧ P₁.last ∈ S.sites ∧
    P₂.first ∈ S.sites ∧ P₂.last ∈ S.sites ∧
    Crosses S.sites P₁.first P₁.last P₂.first P₂.last

/-- A society `S = (G, Ω)` *embeds in a disk in its specified order*: there is a valid sphere
`NodeMap` `M` (`M.IsValid`, `M.eulerChar = 2`) in which `S.graph` is drawn (as in `Graph.EmbedsIn`:
distinct vertices `< S.graph.n` go to distinct vertices of `M` labeled with themselves, distinct
edges `j : Fin S.graph.m` go to distinct edges of `M` joining their endpoints), and a face `f` of
`M` around which `S.sites` appear in their cyclic order (`M.AppearsAround f S.sites`). -/
@[expose] def Society.EmbedsInDisk (S : Society) : Prop :=
  ∃ (M : NodeMap) (f : Fin M.F),
    M.IsValid ∧ M.eulerChar = 2 ∧
    M.AppearsAround f S.sites ∧
    ∃ (φ : ℕ → Fin M.F) (ψ : Fin S.graph.m → Fin M.F),
      (∀ u < S.graph.n, M.lab (φ u) = some u) ∧
      (∀ u < S.graph.n, ∀ v < S.graph.n, M.SameVertex (φ u) (φ v) → u = v) ∧
      (∀ i j, M.SameEdge (ψ i) (ψ j) → i = j) ∧
      ∀ j, M.SameVertex (ψ j) (φ (S.graph.edge j).1) ∧
        M.SameVertex (M.t0 (ψ j)) (φ (S.graph.edge j).2)

/-- **Claim 8.B ("The disk criterion"; `[KTW, Theorem 2.1, v2]`):**
an internally four-connected valid society is cross-free (equivalently has no proper cross) if and
only if it embeds in a disk in its specified order. -/
@[expose] def TwoPathsStatement : Prop :=
  ∀ S : Society, S.IsValid → S.IsInternallyFourConnected →
    (¬ S.HasProperCross ↔ S.EmbedsInDisk)

end

/-! ## Equivalence of proper crosses and general crosses -/

private theorem path_first_mem {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons a l => simp [Path.first, hv]

private theorem getLastD_eq_getLast (l : List ℕ) (d : ℕ) (hne : l ≠ []) :
    l.getLastD d = l.getLast hne := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => exact ih (List.cons_ne_nil b t')

private theorem path_last_mem {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  unfold Path.last
  rw [getLastD_eq_getLast _ _ hne]
  exact List.getLast_mem hne

private theorem path_getElem_zero {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  rcases P with ⟨vs, es⟩
  cases vs with
  | nil => exact (hne rfl).elim
  | cons a l => rfl

private theorem path_getElem_last {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) =
      P.last := by
  unfold Path.last
  rw [getLastD_eq_getLast _ _ hne, List.getLast_eq_getElem]

private theorem mem_inner_iff_exists_idx {P : Path} {w : ℕ} :
    w ∈ P.inner ↔ ∃ k : ℕ, 0 < k ∧ ∃ hk : k + 1 < P.verts.length, P.verts[k]'(by wr_omega) = w := by
  unfold Path.inner
  have hlen_tail : P.verts.tail.length = P.verts.length - 1 := List.length_tail
  have hlen_in : P.verts.tail.dropLast.length = P.verts.length - 2 := by
    rw [List.length_dropLast, hlen_tail]; wr_omega
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < P.verts.length - 2 := hlen_in ▸ hi
    refine ⟨i + 1, by wr_omega, by wr_omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
  · rintro ⟨k, hk0, hk1, rfl⟩
    refine ⟨k - 1, by rw [hlen_in]; wr_omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
    congr 1; wr_omega

private theorem path_split_left {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < P.verts.length) :
    let Q : Path := ⟨P.verts.take (k + 1), P.edges.take k⟩
    Q.IsPathIn G V E ∧ Q.verts.length < P.verts.length ∧
      (∀ v ∈ Q.verts, v ∈ P.verts) ∧
      Q.first = P.first ∧ Q.last = P.verts[k]'(by wr_omega) := by
  intro Q
  have hlenV : Q.verts.length = k + 1 := by simp [Q]; wr_omega
  have hlenE : Q.edges.length = k := by simp [Q]; have := hP.2.2.1; wr_omega
  have hneQ : Q.verts ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  refine ⟨⟨hneQ, hP.2.1.take, by wr_omega, fun v hv => hP.2.2.2.1 v (List.mem_of_mem_take hv), ?_⟩,
    by wr_omega, fun v hv => List.mem_of_mem_take hv, ?_, ?_⟩
  · intro ⟨i, hi⟩
    have hi' : i < k := hlenE ▸ hi
    have hiP : i < P.edges.length := by have := hP.2.2.1; wr_omega
    obtain ⟨hm, hE, hjoin⟩ := hP.2.2.2.2 ⟨i, hiP⟩
    have heq_e : Q.edges[i]'hi = P.edges[i]'hiP := List.getElem_take
    have hv1 : Q.verts.getD i 0 = P.verts.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_take
    have hv2 : Q.verts.getD (i + 1) 0 = P.verts.getD (i + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_take
    refine ⟨heq_e ▸ hm, heq_e ▸ hE, ?_⟩
    have hedge_eq : G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩ = G.edge ⟨P.edges[i]'hiP, hm⟩ := by
      congr 1; exact Fin.ext heq_e
    change Joins (G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩) (Q.verts.getD i 0) (Q.verts.getD (i + 1) 0)
    rw [hv1, hv2, hedge_eq]
    exact hjoin
  · rw [← path_getElem_zero hneQ, ← path_getElem_zero hP.1]
    exact List.getElem_take
  · rw [← path_getElem_last hneQ]
    simp only [Q, hlenV, Nat.add_sub_cancel]
    exact List.getElem_take

private theorem path_split_right {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < P.verts.length) :
    let Q : Path := ⟨P.verts.drop k, P.edges.drop k⟩
    Q.IsPathIn G V E ∧ Q.verts.length < P.verts.length ∧
      (∀ v ∈ Q.verts, v ∈ P.verts) ∧
      Q.first = P.verts[k]'(by wr_omega) ∧ Q.last = P.last := by
  intro Q
  have hlenV : Q.verts.length = P.verts.length - k := by simp [Q]
  have hlenE : Q.edges.length = P.edges.length - k := by simp [Q]
  have hneQ : Q.verts ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  refine ⟨⟨hneQ, hP.2.1.drop, by have := hP.2.2.1; wr_omega,
      fun v hv => hP.2.2.2.1 v (List.mem_of_mem_drop hv), ?_⟩,
    by wr_omega, fun v hv => List.mem_of_mem_drop hv, ?_, ?_⟩
  · intro ⟨i, hi⟩
    have hi' : i < P.edges.length - k := hlenE ▸ hi
    have hiP : k + i < P.edges.length := by have := hP.2.2.1; wr_omega
    obtain ⟨hm, hE, hjoin⟩ := hP.2.2.2.2 ⟨k + i, hiP⟩
    have heq_e : Q.edges[i]'hi = P.edges[k + i]'hiP := List.getElem_drop
    have hv1 : Q.verts.getD i 0 = P.verts.getD (k + i) 0 := by
      have hiV : i < Q.verts.length := by have := hP.2.2.1; wr_omega
      rw [List.getD_eq_getElem _ _ hiV, List.getD_eq_getElem _ _ (by have := hP.2.2.1; wr_omega)]
      exact List.getElem_drop
    have hv2 : Q.verts.getD (i + 1) 0 = P.verts.getD (k + i + 1) 0 := by
      have hiV : i + 1 < Q.verts.length := by have := hP.2.2.1; wr_omega
      rw [List.getD_eq_getElem _ _ hiV, List.getD_eq_getElem _ _ (by have := hP.2.2.1; wr_omega)]
      simp only [Q, List.getElem_drop, Nat.add_assoc]
    refine ⟨heq_e ▸ hm, heq_e ▸ hE, ?_⟩
    have hedge_eq : G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩ = G.edge ⟨P.edges[k + i]'hiP, hm⟩ := by
      congr 1; exact Fin.ext heq_e
    change Joins (G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩) (Q.verts.getD i 0) (Q.verts.getD (i + 1) 0)
    rw [hv1, hv2, hedge_eq]
    exact hjoin
  · rw [← path_getElem_zero hneQ]
    simp [Q]
  · rw [← path_getElem_last hneQ, ← path_getElem_last hP.1]
    simp only [Q, List.getElem_drop, List.length_drop]
    congr 1; wr_omega

private theorem crosses_symm_pair {Ω : List ℕ} {x₁ y₁ x₂ y₂ : ℕ}
    (hx1 : x₁ ∈ Ω) (hy1 : y₁ ∈ Ω) (h1 : x₁ ≠ y₁)
    (hx2 : x₂ ∈ Ω) (hy2 : y₂ ∈ Ω) (h2 : x₂ ≠ y₂)
    (h : Crosses Ω x₁ y₁ x₂ y₂) : Crosses Ω x₂ y₂ x₁ y₁ := by
  have hi1 : Ω.idxOf x₁ ≠ Ω.idxOf y₁ := fun heq => h1 (by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx1),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy1)]
    congr 1)
  have hi2 : Ω.idxOf x₂ ≠ Ω.idxOf y₂ := fun heq => h2 (by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx2),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy2)]
    congr 1)
  unfold Crosses CyclicBetween at h ⊢
  split_ifs at h ⊢ <;> wr_omega

/-- Cut a single path `P` (possibly passing through `S.sites`) to a proper subpath `Q` whose
vertices lie in `P.verts` and whose endpoints still cross `(a, b)` in `S.sites`. -/
private theorem shorten_crossing_path {S : Society} {a b : ℕ}
    (ha : a ∈ S.sites) (hb : b ∈ S.sites) (hab : a ≠ b) :
    ∀ (n : ℕ) (P : Path), P.verts.length ≤ n →
      P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} →
      a ∉ P.verts → b ∉ P.verts →
      P.first ∈ S.sites → P.last ∈ S.sites → P.first ≠ P.last →
      Crosses S.sites P.first P.last a b →
      ∃ Q : Path,
        (Q.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
          ∀ v ∈ Q.inner, v ∉ S.sites) ∧
        (∀ v ∈ Q.verts, v ∈ P.verts) ∧
        Q.first ∈ S.sites ∧ Q.last ∈ S.sites ∧ Q.first ≠ Q.last ∧
        Crosses S.sites Q.first Q.last a b := by
  intro n
  induction n with
  | zero =>
    intro P hlen hP
    exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)) hP.1
  | succ n ih =>
    intro P hlen hP haP hbP hf hl hfl hcr
    by_cases hprop : ∀ v ∈ P.inner, v ∉ S.sites
    · exact ⟨P, ⟨hP, hprop⟩, fun _ h => h, hf, hl, hfl, hcr⟩
    · push Not at hprop
      obtain ⟨w, hwin, hwΩ⟩ := hprop
      obtain ⟨k, hk0, hk1, hwk⟩ := mem_inner_iff_exists_idx.mp hwin
      have hwP : w ∈ P.verts := hwk ▸ List.getElem_mem (by wr_omega)
      have hwa : w ≠ a := fun h => haP (h ▸ hwP)
      have hwb : w ≠ b := fun h => hbP (h ▸ hwP)
      have hfw : P.first ≠ w := by
        rw [← path_getElem_zero hP.1, ← hwk]
        intro h; have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; wr_omega
      have hwl : w ≠ P.last := by
        rw [← path_getElem_last hP.1, ← hwk]
        intro h; have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; wr_omega
      have hia : S.sites.idxOf a < S.sites.length := List.idxOf_lt_length_iff.mpr ha
      have hib : S.sites.idxOf b < S.sites.length := List.idxOf_lt_length_iff.mpr hb
      have hiw : S.sites.idxOf w < S.sites.length := List.idxOf_lt_length_iff.mpr hwΩ
      have hab_idx : S.sites.idxOf a ≠ S.sites.idxOf b := fun h =>
        hab (by rw [← List.getElem_idxOf hia, ← List.getElem_idxOf hib]; congr 1)
      have hwa_idx : S.sites.idxOf w ≠ S.sites.idxOf a := fun h =>
        hwa (by rw [← List.getElem_idxOf hiw, ← List.getElem_idxOf hia]; congr 1)
      have hwb_idx : S.sites.idxOf w ≠ S.sites.idxOf b := fun h =>
        hwb (by rw [← List.getElem_idxOf hiw, ← List.getElem_idxOf hib]; congr 1)
      -- Flip `Crosses` so `(a, b)` is on the left
      have hcr_ab : Crosses S.sites a b P.first P.last :=
        crosses_symm_pair hf hl hfl ha hb hab hcr
      -- `w` lies in one of the two open arcs between `a` and `b`
      have hw_arc : CyclicBetween (S.sites.idxOf a) (S.sites.idxOf b) (S.sites.idxOf w) ∨
          CyclicBetween (S.sites.idxOf b) (S.sites.idxOf a) (S.sites.idxOf w) := by
        by_cases h : CyclicBetween (S.sites.idxOf a) (S.sites.idxOf b) (S.sites.idxOf w)
        · exact Or.inl h
        · exact Or.inr ((cyclicBetween_not_symm hab_idx.symm hwb_idx hwa_idx).mpr h)
      obtain ⟨hPL, hlenL, hsubL, hfL, hlL⟩ := path_split_left hP hk0 hk1
      obtain ⟨hPR, hlenR, hsubR, hfR, hlR⟩ := path_split_right hP hk0 hk1
      rcases hcr_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- `P.first` in `(a, b)`, `P.last` in `(b, a)`
        rcases hw_arc with hw1 | hw2
        · -- `w` in `(a, b)`: take `P_right` (from `w` to `P.last`)
          have hcrR : Crosses S.sites (⟨P.verts.drop k, P.edges.drop k⟩ : Path).first
              (⟨P.verts.drop k, P.edges.drop k⟩ : Path).last a b := by
            rw [hfR, hlR, hwk]
            exact crosses_symm_pair ha hb hab hwΩ hl hwl (Or.inl ⟨hw1, h2⟩)
          obtain ⟨Q, hQ, hsubQ, hfQ, hlQ, hflQ, hcrQ⟩ := ih ⟨P.verts.drop k, P.edges.drop k⟩
            (by wr_omega) hPR (fun h => haP (hsubR _ h)) (fun h => hbP (hsubR _ h))
            (by rw [hfR, hwk]; exact hwΩ) (by rw [hlR]; exact hl)
            (by rw [hfR, hlR, hwk]; exact hwl) hcrR
          exact ⟨Q, hQ, fun v hv => hsubR v (hsubQ v hv), hfQ, hlQ, hflQ, hcrQ⟩
        · -- `w` in `(b, a)`: take `P_left` (from `P.first` to `w`)
          have hcrL : Crosses S.sites (⟨P.verts.take (k + 1), P.edges.take k⟩ : Path).first
              (⟨P.verts.take (k + 1), P.edges.take k⟩ : Path).last a b := by
            rw [hfL, hlL, hwk]
            exact crosses_symm_pair ha hb hab hf hwΩ hfw (Or.inl ⟨h1, hw2⟩)
          obtain ⟨Q, hQ, hsubQ, hfQ, hlQ, hflQ, hcrQ⟩ := ih ⟨P.verts.take (k + 1), P.edges.take k⟩
            (by wr_omega) hPL (fun h => haP (hsubL _ h)) (fun h => hbP (hsubL _ h))
            (by rw [hfL]; exact hf) (by rw [hlL, hwk]; exact hwΩ)
            (by rw [hfL, hlL, hwk]; exact hfw) hcrL
          exact ⟨Q, hQ, fun v hv => hsubL v (hsubQ v hv), hfQ, hlQ, hflQ, hcrQ⟩
      · -- `P.last` in `(a, b)`, `P.first` in `(b, a)`
        rcases hw_arc with hw1 | hw2
        · -- `w` in `(a, b)`: take `P_left` (from `P.first` to `w`)
          have hcrL : Crosses S.sites (⟨P.verts.take (k + 1), P.edges.take k⟩ : Path).first
              (⟨P.verts.take (k + 1), P.edges.take k⟩ : Path).last a b := by
            rw [hfL, hlL, hwk]
            exact crosses_symm_pair ha hb hab hf hwΩ hfw (Or.inr ⟨hw1, h2⟩)
          obtain ⟨Q, hQ, hsubQ, hfQ, hlQ, hflQ, hcrQ⟩ := ih ⟨P.verts.take (k + 1), P.edges.take k⟩
            (by wr_omega) hPL (fun h => haP (hsubL _ h)) (fun h => hbP (hsubL _ h))
            (by rw [hfL]; exact hf) (by rw [hlL, hwk]; exact hwΩ)
            (by rw [hfL, hlL, hwk]; exact hfw) hcrL
          exact ⟨Q, hQ, fun v hv => hsubL v (hsubQ v hv), hfQ, hlQ, hflQ, hcrQ⟩
        · -- `w` in `(b, a)`: take `P_right` (from `w` to `P.last`)
          have hcrR : Crosses S.sites (⟨P.verts.drop k, P.edges.drop k⟩ : Path).first
              (⟨P.verts.drop k, P.edges.drop k⟩ : Path).last a b := by
            rw [hfR, hlR, hwk]
            exact crosses_symm_pair ha hb hab hwΩ hl hwl (Or.inr ⟨h1, hw2⟩)
          obtain ⟨Q, hQ, hsubQ, hfQ, hlQ, hflQ, hcrQ⟩ := ih ⟨P.verts.drop k, P.edges.drop k⟩
            (by wr_omega) hPR (fun h => haP (hsubR _ h)) (fun h => hbP (hsubR _ h))
            (by rw [hfR, hwk]; exact hwΩ) (by rw [hlR]; exact hl)
            (by rw [hfR, hlR, hwk]; exact hwl) hcrR
          exact ⟨Q, hQ, fun v hv => hsubR v (hsubQ v hv), hfQ, hlQ, hflQ, hcrQ⟩

public section

/-- Every proper cross is in particular a general cross. -/
theorem Society.HasProperCross.toHasCross {S : Society} (h : S.HasProperCross) : S.HasCross := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcr⟩ := h
  exact ⟨P₁, P₂, hP₁.1, hP₂.1, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcr⟩

/-- For any valid society, existence of a proper cross (no internal visits to `Ω`) and existence of
a general cross (allowing internal visits to `Ω`) are equivalent. -/
theorem Society.hasProperCross_iff_hasCross {S : Society} (hS : S.IsValid) :
    S.HasProperCross ↔ S.HasCross := by
  have _ := hS
  constructor
  · exact Society.HasProperCross.toHasCross
  · rintro ⟨P₁, P₂, hP₁, hP₂, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcr⟩
    have hf2_n1 : P₂.first ∉ P₁.verts := fun h => hdisj _ h (path_first_mem hP₂.1)
    have hl2_n1 : P₂.last ∉ P₁.verts := fun h => hdisj _ h (path_last_mem hP₂.1)
    obtain ⟨Q₁, hQ₁, hsub1, hqf1, hql1, hqne1, hcr1⟩ :=
      shorten_crossing_path hf2 hl2 hne2 P₁.verts.length P₁ le_rfl hP₁
        hf2_n1 hl2_n1 hf1 hl1 hne1 hcr
    have hdisj1 : ∀ v, v ∈ Q₁.verts → v ∉ P₂.verts := fun v hv => hdisj v (hsub1 v hv)
    have hqf1_n2 : Q₁.first ∉ P₂.verts := hdisj1 _ (path_first_mem hQ₁.1.1)
    have hql1_n2 : Q₁.last ∉ P₂.verts := hdisj1 _ (path_last_mem hQ₁.1.1)
    obtain ⟨Q₂, hQ₂, hsub2, hqf2, hql2, hqne2, hcr2⟩ :=
      shorten_crossing_path hqf1 hql1 hqne1 P₂.verts.length P₂ le_rfl hP₂
        hqf1_n2 hql1_n2 hf2 hl2 hne2 (crosses_symm_pair hqf1 hql1 hqne1 hf2 hl2 hne2 hcr1)
    exact ⟨Q₁, Q₂, hQ₁, hQ₂, fun v hv1 hv2 => hdisj1 v hv1 (hsub2 v hv2),
      hqne1, hqne2, hqf1, hql1, hqf2, hql2, crosses_symm_pair hqf2 hql2 hqne2 hqf1 hql1 hqne1 hcr2⟩

end

/-! ## Easy direction: `Society.EmbedsInDisk → ¬ Society.HasCross` -/

/-- Lift a valid path `P` in `S.graph` to connectivity of its image vertices in `M.toMap.graph`. -/
private theorem path_connected_in_map {S : Society} {M : NodeMap}
    {φ : ℕ → Fin M.F} {ψ : Fin S.graph.m → Fin M.F}
    (hψ : ∀ j, M.SameVertex (ψ j) (φ (S.graph.edge j).1) ∧
      M.SameVertex (M.t0 (ψ j)) (φ (S.graph.edge j).2))
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m}) :
    let K : Set (Quot M.vStep) := {q | ∃ v ∈ P.verts, q = Quot.mk M.vStep (φ v)}
    ∀ u ∈ K, ∀ v ∈ K, ∃ w : M.toMap.graph.Walk u v, ∀ z ∈ w.support, z ∈ K := by
  intro K
  -- First show every index `i < P.verts.length` reaches index `0` inside `K`
  have hreach0 : ∀ (i : ℕ) (hi : i < P.verts.length),
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep (φ (P.verts[0]'(by wr_omega))))
        (Quot.mk M.vStep (φ (P.verts[i]'hi))), ∀ z ∈ w.support, z ∈ K := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact ⟨SimpleGraph.Walk.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact ⟨P.verts[0]'hi, List.getElem_mem hi, hz⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨w, hw⟩ := ih (by wr_omega)
      have hiE : i < P.edges.length := by have := hP.2.2.1; wr_omega
      obtain ⟨hjm, -, hjoin⟩ := hP.2.2.2.2 ⟨i, hiE⟩
      have hv1 : P.verts.getD i 0 = P.verts[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have hv2 : P.verts.getD (i + 1) 0 = P.verts[i + 1]'hi := List.getD_eq_getElem _ _ hi
      rw [hv1, hv2] at hjoin
      have hq₂K : Quot.mk M.vStep (φ (P.verts[i + 1]'hi)) ∈ K :=
        ⟨P.verts[i + 1]'hi, List.getElem_mem hi, rfl⟩
      by_cases hqq : Quot.mk M.vStep (φ (P.verts[i]'(by wr_omega))) =
          Quot.mk M.vStep (φ (P.verts[i + 1]'hi))
      · refine ⟨hqq ▸ w, ?_⟩
        have htr : ∀ (q : Quot M.vStep) (hq : Quot.mk M.vStep (φ (P.verts[i]'(by wr_omega))) = q),
            ∀ z ∈ (hq ▸ w).support, z ∈ K := by
          rintro _ rfl; exact hw
        exact htr _ hqq
      · have hadj : M.toMap.graph.Adj (Quot.mk M.vStep (φ (P.verts[i]'(by wr_omega))))
            (Quot.mk M.vStep (φ (P.verts[i + 1]'hi))) := by
          refine ⟨hqq, ψ ⟨P.edges[i]'hiE, hjm⟩, ?_⟩
          have h1 := (hψ ⟨P.edges[i]'hiE, hjm⟩).1
          have h2 := (hψ ⟨P.edges[i]'hiE, hjm⟩).2
          rcases hjoin with ⟨he1, he2⟩ | ⟨he1, he2⟩
          · change (S.graph.edge ⟨P.edges[i]'hiE, hjm⟩).1 = _ at he1
            change (S.graph.edge ⟨P.edges[i]'hiE, hjm⟩).2 = _ at he2
            rw [he1] at h1; rw [he2] at h2; exact Or.inl ⟨h1, h2⟩
          · change (S.graph.edge ⟨P.edges[i]'hiE, hjm⟩).1 = _ at he1
            change (S.graph.edge ⟨P.edges[i]'hiE, hjm⟩).2 = _ at he2
            rw [he1] at h1; rw [he2] at h2; exact Or.inr ⟨h1, h2⟩
        refine ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_append] at hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact hw z hz1
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.tail_cons, List.mem_singleton] at hz2
          exact hz2 ▸ hq₂K
  rintro _ ⟨u, huP, rfl⟩ _ ⟨v, hvP, rfl⟩
  obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp huP
  obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hvP
  obtain ⟨wu, hwu⟩ := hreach0 iu hiu
  obtain ⟨wv, hwv⟩ := hreach0 iv hiv
  refine ⟨wu.reverse.append wv, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_append] at hz
  rcases List.mem_append.mp hz with hz1 | hz2
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
    exact hwu z hz1
  · exact hwv z (List.mem_of_mem_tail hz2)

public section

/-- **Easy direction of Claim 8.B (`TwoPathsStatement`):** any society that embeds in a disk
in its specified order has no cross (general or proper), via `NodeMap.no_alternating_contacts_crosses`. -/
theorem Society.EmbedsInDisk.not_hasCross {S : Society}
    (hemb : S.EmbedsInDisk) : ¬ S.HasCross := by
  rintro ⟨P₁, P₂, hP₁, hP₂, hdisj, hne1, -, hf1, hl1, hf2, hl2, hcr⟩
  obtain ⟨M, f, hM_valid, hM_euler, happ, φ, ψ, hlab, hφ_inj, -, hψ⟩ := hemb
  let K₁ : Set (Quot M.vStep) := {q | ∃ v ∈ P₁.verts, q = Quot.mk M.vStep (φ v)}
  let K₂ : Set (Quot M.vStep) := {q | ∃ v ∈ P₂.verts, q = Quot.mk M.vStep (φ v)}
  have hK_disj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨v₁, hv1, rfl⟩ ⟨v₂, hv2, heq⟩
    have hv_eq : v₁ = v₂ := hφ_inj v₁ (hP₁.2.2.2.1 v₁ hv1) v₂ (hP₂.2.2.2.1 v₂ hv2) heq
    exact hdisj v₁ hv1 (hv_eq ▸ hv2)
  have hK_contact : ∀ {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m})
      {a : ℕ} (haP : a ∈ P.verts) (z : Fin M.F),
      M.lab z = some a → Quot.mk M.vStep z ∈ {q | ∃ v ∈ P.verts, q = Quot.mk M.vStep (φ v)} := by
    intro P hP a haP z hz
    have hlt : a < S.graph.n := hP.2.2.2.1 a haP
    exact ⟨a, haP, hM_valid.2.2 z (φ a) a hz (hlab a hlt)⟩
  exact NodeMap.no_alternating_contacts_crosses hM_valid hM_euler happ hK_disj
    (path_connected_in_map hψ hP₁) (path_connected_in_map hψ hP₂)
    hf1 hl1 hf2 hl2 hne1
    (hK_contact hP₁ (path_first_mem hP₁.1))
    (hK_contact hP₁ (path_last_mem hP₁.1))
    (hK_contact hP₂ (path_first_mem hP₂.1))
    (hK_contact hP₂ (path_last_mem hP₂.1))
    hcr

/-- Corollary: a society that embeds in a disk has no proper cross. -/
theorem Society.EmbedsInDisk.not_hasProperCross {S : Society}
    (hemb : S.EmbedsInDisk) : ¬ S.HasProperCross :=
  fun h => hemb.not_hasCross h.toHasCross

end

/-! ## Hard direction: simple shadow, `GM09.theorem_2_3` + `GM09.theorem_2_4`, and sphere map -/

section HardDirection

open GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11
open GraphMinor.GM19 (isPathConnected_edge arcComp_eq_of_mem)
open scoped _root_.Graph

/-- Pure simple shadow of `G`: same vertices `0, …, G.n - 1`, one canonical edge `(u, v)` with
`u < v` per adjacent pair in `G.adj`. -/
private noncomputable def pureSimpleShadow (G : Graph) : Graph where
  n := G.n
  edges := by
    classical
    exact ((Finset.range G.n ×ˢ Finset.range G.n).filter fun p => p.1 < p.2 ∧ G.adj.Adj p.1 p.2).toList

private theorem pureSimpleShadow_isSimple (G : Graph) : (pureSimpleShadow G).IsSimple := by
  classical
  have hmem : ∀ p, p ∈ (pureSimpleShadow G).edges ↔
      p.1 < G.n ∧ p.2 < G.n ∧ p.1 < p.2 ∧ G.adj.Adj p.1 p.2 := by
    intro p
    simp [pureSimpleShadow, Finset.mem_toList, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, and_assoc]
  refine ⟨fun e he => ⟨((hmem e).mp he).1, ((hmem e).mp he).2.1⟩,
    fun e he => ne_of_lt ((hmem e).mp he).2.2.1, ?_⟩
  have hnd : (pureSimpleShadow G).edges.Nodup := Finset.nodup_toList _
  rw [List.nodup_map_iff_inj_on hnd]
  intro p₁ hp₁ p₂ hp₂ heq
  have h1 := ((hmem p₁).mp hp₁).2.2.1
  have h2 := ((hmem p₂).mp hp₂).2.2.1
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact Prod.ext h1' h2'
  · wr_omega

private theorem pureSimpleShadow_adj_iff (G : Graph) (hG : G.IsValid) (u v : ℕ) :
    (pureSimpleShadow G).adj.Adj u v ↔ G.adj.Adj u v := by
  classical
  have hmem : ∀ p, p ∈ (pureSimpleShadow G).edges ↔
      p.1 < G.n ∧ p.2 < G.n ∧ p.1 < p.2 ∧ G.adj.Adj p.1 p.2 := by
    intro p
    simp [pureSimpleShadow, Finset.mem_toList, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, and_assoc]
  constructor
  · rintro ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ((hmem e).mp he).2.2.2
    · exact G.adj.adj_symm ((hmem e).mp he).2.2.2
  · intro hadj
    have ⟨hne, e, he, hjoin⟩ := hadj
    have hlt := hG e he
    have huv_lt : u < G.n ∧ v < G.n := by
      rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlt
      · exact ⟨hlt.2, hlt.1⟩
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact ⟨hne, (u, v), (hmem (u, v)).mpr ⟨huv_lt.1, huv_lt.2, hlt', hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), (hmem (v, u)).mpr ⟨huv_lt.2, huv_lt.1, hgt', G.adj.adj_symm hadj⟩,
        Or.inr ⟨rfl, rfl⟩⟩

private theorem pureSimpleShadow_inducedEdgeCount_le (G : Graph) (D : Finset ℕ) :
    (pureSimpleShadow G).inducedEdgeCount D ≤ G.inducedEdgeCount D := by
  classical
  have hmem : ∀ p, p ∈ (pureSimpleShadow G).edges ↔
      p.1 < G.n ∧ p.2 < G.n ∧ p.1 < p.2 ∧ G.adj.Adj p.1 p.2 := by
    intro p
    simp [pureSimpleShadow, Finset.mem_toList, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, and_assoc]
  have hex : ∀ j : Fin (pureSimpleShadow G).m,
      ∃ k : Fin G.m, Joins (G.edge k) ((pureSimpleShadow G).edge j).1
        ((pureSimpleShadow G).edge j).2 := by
    intro j
    have hadj := ((hmem _).mp (List.getElem_mem j.2)).2.2.2
    obtain ⟨_, e, he, hjoin⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    exact ⟨⟨k, hk⟩, hjoin⟩
  choose lift hlift using hex
  refine Finset.card_le_card_of_injOn lift (fun j hj => ?_) (fun j₁ _ j₂ _ hEq => ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hlift j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hj.1, h2 ▸ hj.2⟩
    · exact ⟨h1 ▸ hj.2, h2 ▸ hj.1⟩
  · have h1 := hlift j₁
    have h2 := hlift j₂
    rw [hEq] at h1
    have hnd : (pureSimpleShadow G).edges.Nodup := Finset.nodup_toList _
    have hj₁ : ((pureSimpleShadow G).edge j₁).1 < ((pureSimpleShadow G).edge j₁).2 :=
      ((hmem _).mp (List.getElem_mem j₁.2)).2.2.1
    have hj₂ : ((pureSimpleShadow G).edge j₂).1 < ((pureSimpleShadow G).edge j₂).2 :=
      ((hmem _).mp (List.getElem_mem j₂.2)).2.2.1
    have hpair : (pureSimpleShadow G).edge j₁ = (pureSimpleShadow G).edge j₂ := by
      rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Prod.ext (a1.symm.trans b1) (a2.symm.trans b2)
      · exfalso; wr_omega
      · exfalso; wr_omega
      · exact Prod.ext (a2.symm.trans b2) (a1.symm.trans b1)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hpair)

private theorem pureSimpleShadow_lift_path {G : Graph} {P : Path}
    (hP : P.IsPathIn (pureSimpleShadow G) {v | v < G.n} {j | j < (pureSimpleShadow G).m}) :
    ∃ Q : Path, Q.verts = P.verts ∧ Q.IsPathIn G {v | v < G.n} {j | j < G.m} := by
  classical
  have hmem : ∀ p, p ∈ (pureSimpleShadow G).edges ↔
      p.1 < G.n ∧ p.2 < G.n ∧ p.1 < p.2 ∧ G.adj.Adj p.1 p.2 := by
    intro p
    simp [pureSimpleShadow, Finset.mem_toList, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, and_assoc]
  have hex : ∀ j : Fin (pureSimpleShadow G).m,
      ∃ k : Fin G.m, Joins (G.edge k) ((pureSimpleShadow G).edge j).1
        ((pureSimpleShadow G).edge j).2 := by
    intro j
    obtain ⟨_, e, he, hjoin⟩ := ((hmem _).mp (List.getElem_mem j.2)).2.2.2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    exact ⟨⟨k, hk⟩, hjoin⟩
  choose lift hlift using hex
  let liftE : ℕ → ℕ := fun j => if h : j < (pureSimpleShadow G).m then (lift ⟨j, h⟩).1 else 0
  refine ⟨⟨P.verts, P.edges.map liftE⟩, rfl, hP.1, hP.2.1, by simpa using hP.2.2.1, hP.2.2.2.1, ?_⟩
  intro ⟨i, hi⟩
  have hi' : i < P.edges.length := by simpa using hi
  obtain ⟨hj, -, hjoin⟩ := hP.2.2.2.2 ⟨i, hi'⟩
  have hget : (P.edges.map liftE)[i]'hi = (lift ⟨P.edges[i]'hi', hj⟩).1 := by
    rw [List.getElem_map]
    dsimp only [liftE]
    split_ifs with h'
    · rfl
    · exact (h' hj).elim
  have hkm : (P.edges.map liftE)[i]'hi < G.m := hget ▸ (lift ⟨P.edges[i]'hi', hj⟩).2
  refine ⟨hkm, hkm, ?_⟩
  have hlj := hlift ⟨P.edges[i]'hi', hj⟩
  have hedge_eq : G.edge ⟨(P.edges.map liftE)[i]'hi, hkm⟩ = G.edge (lift ⟨P.edges[i]'hi', hj⟩) := by
    congr 1; exact Fin.ext hget
  change Joins (G.edge ⟨(P.edges.map liftE)[i]'hi, hkm⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
  rw [hedge_eq]
  rcases hlj with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hjoin with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact Or.inl ⟨a1.trans b1, a2.trans b2⟩
  · exact Or.inr ⟨a1.trans b1, a2.trans b2⟩
  · exact Or.inr ⟨a1.trans b2, a2.trans b1⟩
  · exact Or.inl ⟨a1.trans b2, a2.trans b1⟩

/-- Helper: every internal vertex of a simple `GraphWalk` has two distinct incident edges in the walk. -/
private theorem exists_two_edges_of_internal_vertex {G : _root_.Graph ℕ ℕ} {u v s : ℕ}
    (W : GraphWalk G u v) (hsimp : W.IsSimple) (hs : s ∈ W.support) (hsu : s ≠ u) (hsv : s ≠ v) :
    ∃ e₁ e₂ : ℕ, e₁ ≠ e₂ ∧ e₁ ∈ W.edges ∧ e₂ ∈ W.edges ∧
      (∃ x, G.IsLink e₁ s x) ∧ (∃ y, G.IsLink e₂ s y) := by
  induction W with
  | nil _ =>
    simp only [GraphWalk.support_nil, List.mem_singleton] at hs
    exact (hsu hs).elim
  | @cons a b c e hlink rest ih =>
    simp only [GraphWalk.support_cons, List.mem_cons] at hs
    rcases hs with rfl | hs_rest
    · exact (hsu rfl).elim
    · have hrest_simp : rest.IsSimple := hsimp.of_cons
      by_cases hsb : s = b
      · subst hsb
        -- `s = b ≠ c`, so `rest` is a `cons` starting at `s` with a fresh edge `e'`!
        cases rest with
        | nil _ => exact (hsv rfl).elim
        | @cons _ d _ e' hlink' rest' =>
          have hne_ee' : e ≠ e' := by
            intro h
            subst h
            have ha_not_rest : a ∉ (GraphWalk.cons hlink' rest').support :=
              (List.nodup_cons.mp hsimp).1
            have hab : a ≠ s := fun h => ha_not_rest (by
              rw [h]; exact GraphWalk.start_mem_support (GraphWalk.cons hlink' rest'))
            have had : a = d := by
              rcases G.eq_or_eq_of_isLink_of_isLink hlink hlink' with h1 | h1
              · exact (hab h1).elim
              · exact h1
            have hdm : d ∈ (GraphWalk.cons hlink' rest').support := by
              simp only [GraphWalk.support_cons, List.mem_cons]
              exact Or.inr (GraphWalk.start_mem_support rest')
            have ham : a ∈ (GraphWalk.cons hlink' rest').support := by
              rw [had]; exact hdm
            exact ha_not_rest ham
          exact ⟨e, e', hne_ee', by simp [GraphWalk.edges_cons],
            by simp [GraphWalk.edges_cons], ⟨a, hlink.symm⟩, ⟨d, hlink'⟩⟩
      · obtain ⟨e₁, e₂, hne, he1, he2, h1, h2⟩ := ih hrest_simp hs_rest hsb hsv
        exact ⟨e₁, e₂, hne, List.mem_cons_of_mem _ he1, List.mem_cons_of_mem _ he2, h1, h2⟩

/-- Convert a `GM09.Society.IsSocietySeparation` into our `Graph.IsSeparation` on `Finset ℕ`. -/
private theorem isSeparation_of_gm_sep {S : Society} (hS : S.IsValid)
    {G₁ G₂ : _root_.Graph ℕ ℕ} (hsep : (S.toGMSociety hS).IsSocietySeparation G₁ G₂) :
    ∃ A D : Finset ℕ, S.graph.IsSeparation A D ∧
      (∀ v, v ∈ A ↔ v ∈ V(G₂)) ∧ (∀ v, v ∈ D ↔ v ∈ V(G₁)) ∧
      (∀ v ∈ S.sites, v ∈ A) ∧ (A ∩ D).card = (V(G₁) ∩ V(G₂)).ncard := by
  obtain ⟨⟨hG₁, hG₂, hV_un, hE_un, _⟩, hΩ_sub⟩ := hsep
  have hfin1 : V(G₁).Finite := (S.toGMSociety hS).finite_V.subset hG₁.vertexSet_mono
  have hfin2 : V(G₂).Finite := (S.toGMSociety hS).finite_V.subset hG₂.vertexSet_mono
  let A : Finset ℕ := hfin2.toFinset
  let D : Finset ℕ := hfin1.toFinset
  have hA : ∀ v, v ∈ A ↔ v ∈ V(G₂) := fun v => hfin2.mem_toFinset
  have hD : ∀ v, v ∈ D ↔ v ∈ V(G₁) := fun v => hfin1.mem_toFinset
  refine ⟨A, D, ⟨?_, ?_⟩, hA, hD, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_union, Finset.mem_range, hA, hD]
    change v ∈ V(G₂) ∨ v ∈ V(G₁) ↔ v ∈ V((S.toGMSociety hS).G)
    rw [← hV_un]; exact or_comm
  · intro u hu v hv hadj
    simp only [Finset.mem_sdiff, hA, hD] at hu hv
    obtain ⟨j, hlink⟩ := S.graph.toGMGraph_adj_of_adj hS.1 hadj
    have hj : j ∈ E(G₁) ∪ E(G₂) := hE_un.symm ▸ hlink.edge_mem
    rcases hj with hj1 | hj2
    · exact hu.2 ((_root_.Graph.IsSubgraph.isLink_iff hG₁ hj1).mpr hlink).left_mem
    · exact hv.2 ((_root_.Graph.IsSubgraph.isLink_iff hG₂ hj2).mpr hlink).right_mem
  · intro v hv
    exact (hA v).mpr (hΩ_sub hv)
  · have hset : (↑(A ∩ D) : Set ℕ) = V(G₁) ∩ V(G₂) := by
      ext v; simp only [Finset.coe_inter, mem_inter_iff, Finset.mem_coe, hA, hD, and_comm]
    rw [← Set.ncard_coe_finset, hset]

/-- `GM09.CyclicPerm.Crosses` on `sitesToCyclicPerm` agrees with our `Crosses`. -/
private theorem crosses_of_gm_crosses {Ω : List ℕ} (hΩ : Ω.Nodup) {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : s₁ ∈ Ω) (ht₁ : t₁ ∈ Ω) (h1 : s₁ ≠ t₁)
    (hcr : (sitesToCyclicPerm Ω hΩ).Crosses s₁ t₁ s₂ t₂) :
    Crosses Ω s₁ t₁ s₂ t₂ := by
  rw [(sitesToCyclicPerm Ω hΩ).crosses_iff_interval] at hcr
  rcases hcr with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact Or.inl ⟨((sitesToCyclicPerm_mem_interval_iff hΩ hs₁ ht₁ h1).mp h1').2,
      ((sitesToCyclicPerm_mem_interval_iff hΩ ht₁ hs₁ h1.symm).mp h2').2⟩
  · exact Or.inr ⟨((sitesToCyclicPerm_mem_interval_iff hΩ hs₁ ht₁ h1).mp h1').2,
      ((sitesToCyclicPerm_mem_interval_iff hΩ ht₁ hs₁ h1.symm).mp h2').2⟩

/-- **Core combinatorial step:** for any valid society `S` satisfying `IsInternallyFourConnected`
and `¬ HasCross`, `S.toGMSociety hS` satisfies all three hypotheses of `GraphMinor.GM09.theorem_2_4`
(3-connected, no cross, no tripod), hence is a rural society. -/
private theorem isRuralSociety_of_internallyFourConnected {S : Society} (hS : S.IsValid)
    (h4c : S.IsInternallyFourConnected) (hnocross : ¬ S.HasCross) :
    (S.toGMSociety hS).IsRuralSociety := by
  let Sgm := S.toGMSociety hS
  have hconn : Sgm.IsKConnected 3 := by
    intro k' hk' G₁ G₂ ⟨hsep, hord, hneV⟩
    obtain ⟨A, D, hAD, hA, hD, hΩA, hcard⟩ := isSeparation_of_gm_sep hS hsep
    have hDA_ne : (D \ A).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hneV
      refine Subset.antisymm hsep.1.2.1.vertexSet_mono fun v hv => ?_
      have hvU : v ∈ V(G₁) ∪ V(G₂) := hsep.1.2.2.1.symm ▸ hv
      rcases hvU with hv1 | hv2
      · by_contra hv2
        have : v ∈ D \ A := Finset.mem_sdiff.mpr ⟨(hD v).mpr hv1, fun h => hv2 ((hA v).mp h)⟩
        rw [hemp] at this; exact Finset.notMem_empty v this
      · exact hv2
    have hle3 : (A ∩ D).card ≤ 3 := by wr_omega
    have hres := h4c.2 A D hAD hΩA hDA_ne hle3
    wr_omega
  have hnocross_gm : ¬ ∃ Q₁ Q₂ : _root_.Graph ℕ ℕ, Sgm.IsCross Q₁ Q₂ := by
    rintro ⟨Q₁, Q₂, hdisj, s₁, t₁, s₂, t₂, hQ₁, hQ₂, hcr⟩
    obtain ⟨⟨hQ₁_le, W₁, hW₁_simp, hV1, _⟩, hne1, hs1, ht1⟩ := hQ₁
    obtain ⟨⟨hQ₂_le, W₂, hW₂_simp, hV2, _⟩, hne2, hs2, ht2⟩ := hQ₂
    let P₁ := Path.ofGMWalk W₁
    let P₂ := Path.ofGMWalk W₂
    have hP₁ : P₁.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} :=
      Path.ofGMWalk_isPathIn hS.1 hQ₁_le W₁ hW₁_simp
    have hP₂ : P₂.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} :=
      Path.ofGMWalk_isPathIn hS.1 hQ₂_le W₂ hW₂_simp
    have hP₁_verts : P₁.verts = W₁.support := rfl
    have hP₂_verts : P₂.verts = W₂.support := rfl
    have hwalk_first : ∀ {H : _root_.Graph ℕ ℕ} {a b : ℕ} (W : GraphWalk H a b),
        (Path.ofGMWalk W).first = a := fun W => by cases W <;> rfl
    have hwalk_last : ∀ {H : _root_.Graph ℕ ℕ} {a b : ℕ} (W : GraphWalk H a b),
        (Path.ofGMWalk W).last = b := by
      intro H a b W
      induction W with
      | nil _ => rfl
      | cons _ rest ih =>
        cases rest with
        | nil _ => rfl
        | cons _ _ => exact ih
    have hf1 : P₁.first = s₁ := hwalk_first W₁
    have hl1 : P₁.last = t₁ := hwalk_last W₁
    have hf2 : P₂.first = s₂ := hwalk_first W₂
    have hl2 : P₂.last = t₂ := hwalk_last W₂
    apply hnocross
    refine ⟨P₁, P₂, hP₁, hP₂, fun v hv1 hv2 => ?_,
      by rw [hf1, hl1]; exact hne1, by rw [hf2, hl2]; exact hne2,
      by rw [hf1]; exact hs1, by rw [hl1]; exact ht1,
      by rw [hf2]; exact hs2, by rw [hl2]; exact ht2, ?_⟩
    · rw [hP₁_verts] at hv1; rw [hP₂_verts] at hv2
      exact Set.disjoint_left.mp hdisj (by rwa [hV1]) (by rwa [hV2])
    · rw [hf1, hl1, hf2, hl2]
      exact crosses_of_gm_crosses hS.2.1 hs1 ht1 hne1 hcr
  have hnotripod : ¬ ∃ T₁ T₂ T₃ : _root_.Graph ℕ ℕ, Sgm.IsTripod T₁ T₂ T₃ := by
    rintro ⟨T₁, T₂, T₃, htrip⟩
    rcases GraphMinor.GM09.theorem_2_3 Sgm htrip with hcr | ⟨G₁, G₂, ⟨⟨hsep, hord, hneV⟩, _⟩, hsub⟩
    · exact hnocross_gm hcr
    · -- `T₁, T₂, T₃ ≤ G₁` yield 6 pairwise distinct edges in `S.graph[D]`, contradicting `< 4`!
      obtain ⟨A, D, hAD, hA, hD, hΩA, hcard⟩ := isSeparation_of_gm_sep hS hsep
      have hDA_ne : (D \ A).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hneV
        refine Subset.antisymm hsep.1.2.1.vertexSet_mono fun v hv => ?_
        have hvU : v ∈ V(G₁) ∪ V(G₂) := hsep.1.2.2.1.symm ▸ hv
        rcases hvU with hv1 | hv2
        · by_contra hv2
          have : v ∈ D \ A := Finset.mem_sdiff.mpr ⟨(hD v).mpr hv1, fun h => hv2 ((hA v).mp h)⟩
          rw [hemp] at this; exact Finset.notMem_empty v this
        · exact hv2
      have hlt4 : S.graph.inducedEdgeCount D < 4 := (h4c.2 A D hAD hΩA hDA_ne (by wr_omega)).2
      obtain ⟨u, v, huv, hT₁, hT₂, hT₃, h12, h13, h23, s₁, hs₁, s₂, hs₂, s₃, hs₃, _⟩ := htrip
      have hT₁_le : T₁ ≤ G₁ := by
        have h1 : T₁ ≤ subgraphUnion Sgm.G T₁ T₂ :=
          ⟨fun _ hv => Or.inl hv, fun _ _ _ hl =>
            ⟨Or.inl hl.edge_mem, hT₁.1.isLink_mono hl, Or.inl hl.left_mem, Or.inl hl.right_mem⟩⟩
        have h2 : subgraphUnion Sgm.G T₁ T₂ ≤ subgraphUnion Sgm.G (subgraphUnion Sgm.G T₁ T₂) T₃ :=
          ⟨fun _ hv => Or.inl hv, fun _ _ _ hl =>
            ⟨Or.inl hl.edge_mem, hl.2.1, Or.inl hl.left_mem, Or.inl hl.right_mem⟩⟩
        exact (h1.trans h2).trans hsub
      have hT₂_le : T₂ ≤ G₁ := by
        have h1 : T₂ ≤ subgraphUnion Sgm.G T₁ T₂ :=
          ⟨fun _ hv => Or.inr hv, fun _ _ _ hl =>
            ⟨Or.inr hl.edge_mem, hT₂.1.isLink_mono hl, Or.inr hl.left_mem, Or.inr hl.right_mem⟩⟩
        have h2 : subgraphUnion Sgm.G T₁ T₂ ≤ subgraphUnion Sgm.G (subgraphUnion Sgm.G T₁ T₂) T₃ :=
          ⟨fun _ hv => Or.inl hv, fun _ _ _ hl =>
            ⟨Or.inl hl.edge_mem, hl.2.1, Or.inl hl.left_mem, Or.inl hl.right_mem⟩⟩
        exact (h1.trans h2).trans hsub
      have hT₃_le : T₃ ≤ G₁ := by
        have h2 : T₃ ≤ subgraphUnion Sgm.G (subgraphUnion Sgm.G T₁ T₂) T₃ :=
          ⟨fun _ hv => Or.inr hv, fun _ _ _ hl =>
            ⟨Or.inr hl.edge_mem, hT₃.1.isLink_mono hl, Or.inr hl.left_mem, Or.inr hl.right_mem⟩⟩
        exact h2.trans hsub
      -- Extract 2 distinct edges incident to `sᵢ` in each `Tᵢ`
      have h2e : ∀ (T : _root_.Graph ℕ ℕ) (hT : IsGraphPathWithEnds Sgm.G T u v)
          (s : ℕ) (hs : s ∈ V(T) \ {u, v}),
          ∃ e₁ e₂ : ℕ, e₁ ≠ e₂ ∧ e₁ ∈ E(T) ∧ e₂ ∈ E(T) ∧
            (∃ x, T.IsLink e₁ s x) ∧ (∃ y, T.IsLink e₂ s y) := by
        intro T ⟨_, W, hWs, hVW, hEW⟩ s ⟨hsT, hsuv⟩
        have hsu : s ≠ u := fun h => hsuv (h ▸ mem_insert u {v})
        have hsv : s ≠ v := fun h => hsuv (h ▸ mem_insert_of_mem u rfl)
        have hsW : s ∈ W.support := by rwa [hVW] at hsT
        obtain ⟨e₁, e₂, hne, he1, he2, h1, h2⟩ :=
          exists_two_edges_of_internal_vertex W hWs hsW hsu hsv
        exact ⟨e₁, e₂, hne, hEW.symm ▸ he1, hEW.symm ▸ he2, h1, h2⟩
      obtain ⟨e1a, e1b, hne1, he1a, he1b, ⟨x1a, hl1a⟩, ⟨x1b, hl1b⟩⟩ := h2e T₁ hT₁ s₁ hs₁
      obtain ⟨e2a, e2b, hne2, he2a, he2b, ⟨x2a, hl2a⟩, ⟨x2b, hl2b⟩⟩ := h2e T₂ hT₂ s₂ hs₂
      obtain ⟨e3a, e3b, hne3, he3a, he3b, ⟨x3a, hl3a⟩, ⟨x3b, hl3b⟩⟩ := h2e T₃ hT₃ s₃ hs₃
      -- Helper: any edge of `Tᵢ` incident to `sᵢ` cannot belong to `E(Tⱼ)` (`i ≠ j`)
      have hdisj_e : ∀ {Ta Tb : _root_.Graph ℕ ℕ} (hTa : Ta ≤ Sgm.G) (hTb : Tb ≤ Sgm.G)
          (hab : V(Ta) ∩ V(Tb) = {u, v}) {s x e : ℕ} (hs : s ∈ V(Ta) \ {u, v})
          (hl : Ta.IsLink e s x), e ∉ E(Tb) := by
        intro Ta Tb hTa hTb hab s x e hs hl heTb
        have hlG : Sgm.G.IsLink e s x := hTa.isLink_mono hl
        have hlTb : Tb.IsLink e s x := (_root_.Graph.IsSubgraph.isLink_iff hTb heTb).mpr hlG
        exact hs.2 (hab ▸ ⟨hs.1, hlTb.left_mem⟩)
      -- Helper: any edge in `E(Tᵢ)` gives an index in the filtered Finset of `inducedEdgeCount D`
      have hmemD : ∀ {T : _root_.Graph ℕ ℕ} (hT : T ≤ G₁) {e : ℕ} (he : e ∈ E(T)),
          ∃ hm : e < S.graph.m,
            (⟨e, hm⟩ : Fin S.graph.m) ∈
              Finset.univ.filter fun j : Fin S.graph.m => (S.graph.edge j).1 ∈ D ∧ (S.graph.edge j).2 ∈ D := by
        intro T hT e he
        obtain ⟨a, b, hlT⟩ := (T.edge_mem_iff_exists_isLink e).mp he
        have hlG₁ : G₁.IsLink e a b := hT.isLink_mono hlT
        have hlS : Sgm.G.IsLink e a b := hsep.1.1.isLink_mono hlG₁
        obtain ⟨hm, hjoin⟩ := hlS
        refine ⟨hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have haD : a ∈ D := (hD a).mpr hlG₁.left_mem
        have hbD : b ∈ D := (hD b).mpr hlG₁.right_mem
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ haD, h2 ▸ hbD⟩
        · exact ⟨h1 ▸ hbD, h2 ▸ haD⟩
      obtain ⟨hm1a, hf1a⟩ := hmemD hT₁_le he1a
      obtain ⟨hm1b, hf1b⟩ := hmemD hT₁_le he1b
      obtain ⟨hm2a, hf2a⟩ := hmemD hT₂_le he2a
      obtain ⟨hm2b, hf2b⟩ := hmemD hT₂_le he2b
      -- Four distinct edges `e1a, e1b, e2a, e2b` already contradict `inducedEdgeCount D < 4`!
      have h1a2a : e1a ≠ e2a := fun h => hdisj_e hT₁.1 hT₂.1 h12 hs₁ hl1a (h ▸ he2a)
      have h1a2b : e1a ≠ e2b := fun h => hdisj_e hT₁.1 hT₂.1 h12 hs₁ hl1a (h ▸ he2b)
      have h1b2a : e1b ≠ e2a := fun h => hdisj_e hT₁.1 hT₂.1 h12 hs₁ hl1b (h ▸ he2a)
      have h1b2b : e1b ≠ e2b := fun h => hdisj_e hT₁.1 hT₂.1 h12 hs₁ hl1b (h ▸ he2b)
      let F4 : Finset (Fin S.graph.m) :=
        {⟨e1a, hm1a⟩, ⟨e1b, hm1b⟩, ⟨e2a, hm2a⟩, ⟨e2b, hm2b⟩}
      have hF4_sub : F4 ⊆ Finset.univ.filter fun j : Fin S.graph.m =>
          (S.graph.edge j).1 ∈ D ∧ (S.graph.edge j).2 ∈ D := by
        intro j hj
        simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> assumption
      have hF4_card : F4.card = 4 := by
        have hne : ∀ {a b : ℕ} {ha hb}, a ≠ b → (⟨a, ha⟩ : Fin S.graph.m) ≠ ⟨b, hb⟩ :=
          fun h heq => h (congrArg Fin.val heq)
        simp [F4, hne hne1, hne h1a2a, hne h1a2b, hne h1b2a, hne h1b2b, hne hne2]
      have hle := Finset.card_le_card hF4_sub
      rw [hF4_card] at hle
      change 4 ≤ S.graph.inducedEdgeCount D at hle
      wr_omega
  exact GraphMinor.GM09.theorem_2_4 Sgm hconn hnocross_gm hnotripod

/-- Untouched-face invariance under `Map.addEdge`: if `¬ M.SameFace x f₀`, then `oldFlag z` shares
a face with `oldFlag f₀` in `M.addEdge x y` iff `z` shares a face with `f₀` in `M`. -/
private theorem sameFace_addEdge_untouched {M : Map} (hM : M.IsClosed) {x y f₀ z : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) (hf : ¬ M.SameFace x f₀) :
    (M.addEdge x y).SameFace (M.oldFlag f₀) (M.oldFlag z) ↔ M.SameFace f₀ z := by
  have hM' : (M.addEdge x y).IsClosed := Map.addEdge_isClosed hM hxy hne
  have hiter : ∀ (u : Fin M.F), ¬ M.SameFace x u → ∀ n : ℕ,
      (M.addEdge x y).faceStep^[n] (M.oldFlag u) = M.oldFlag (M.faceStep^[n] u) := by
    intro u hu n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addEdge_faceStep_untouched hM hxy
        (fun h => hu (h.trans (M.sameFace_faceStep_iterate u n).symm))
  have hft0 : ¬ M.SameFace x (M.t0 f₀) := fun h => hf (h.trans (M.sameFace_t0 f₀).symm)
  rw [hM'.sameFace_iff_orbits, hM.sameFace_iff_orbits]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · rw [hiter f₀ hf n] at hn
      exact Or.inl ⟨n, M.oldFlag_injective hn⟩
    · rw [show (M.addEdge x y).t0 (M.oldFlag f₀) = M.oldFlag (M.t0 f₀) from M.extT0_old f₀,
        hiter (M.t0 f₀) hft0 n] at hn
      exact Or.inr ⟨n, M.oldFlag_injective hn⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact Or.inl ⟨n, hiter f₀ hf n⟩
    · exact Or.inr ⟨n, by
        rw [show (M.addEdge x y).t0 (M.oldFlag f₀) = M.oldFlag (M.t0 f₀) from M.extT0_old f₀]
        exact hiter (M.t0 f₀) hft0 n⟩

/-- Untouched-face invariance under `Map.addLoop`. -/
private theorem sameFace_addLoop_untouched {M : Map} (hM : M.IsClosed) {x f₀ z : Fin M.F}
    (hf : ¬ M.SameFace x f₀) :
    (M.addLoop x).SameFace (M.oldFlag f₀) (M.oldFlag z) ↔ M.SameFace f₀ z := by
  have hM' : (M.addLoop x).IsClosed := Map.addLoop_isClosed hM x
  have hiter : ∀ (u : Fin M.F), ¬ M.SameFace x u → ∀ n : ℕ,
      (M.addLoop x).faceStep^[n] (M.oldFlag u) = M.oldFlag (M.faceStep^[n] u) := by
    intro u hu n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addLoop_faceStep_untouched M x
        (fun h => hu (h.trans (M.sameFace_faceStep_iterate u n).symm))
  have hft0 : ¬ M.SameFace x (M.t0 f₀) := fun h => hf (h.trans (M.sameFace_t0 f₀).symm)
  rw [hM'.sameFace_iff_orbits, hM.sameFace_iff_orbits]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · rw [hiter f₀ hf n] at hn
      exact Or.inl ⟨n, M.oldFlag_injective hn⟩
    · rw [show (M.addLoop x).t0 (M.oldFlag f₀) = M.oldFlag (M.t0 f₀) from M.extT0_old f₀,
        hiter (M.t0 f₀) hft0 n] at hn
      exact Or.inr ⟨n, M.oldFlag_injective hn⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact Or.inl ⟨n, hiter f₀ hf n⟩
    · exact Or.inr ⟨n, by
        rw [show (M.addLoop x).t0 (M.oldFlag f₀) = M.oldFlag (M.t0 f₀) from M.extT0_old f₀]
        exact hiter (M.t0 f₀) hft0 n⟩

/-- `newFlag0` is never on the same edge as any `oldFlag z` under `extT0`/`extT2`. -/
private theorem not_sameEdge_ext_new0_old {M : Map} {t1' : Fin (M.F + 4) → Fin (M.F + 4)}
    (z : Fin M.F) :
    ¬ (Map.mk (M.F + 4) M.extT0 t1' M.extT2).SameEdge M.newFlag0 (M.oldFlag z) := by
  let M' : Map := ⟨M.F + 4, M.extT0, t1', M.extT2⟩
  let isOld : Fin (M.F + 4) → Bool := fun w => decide (w.1 < M.F)
  intro h
  rw [Map.sameEdge_iff_eqvGen] at h
  have heq : isOld M.newFlag0 = isOld (M.oldFlag z) :=
    eqvGen_cls_eq isOld (fun a b hab => by
      rcases hab with rfl | rfl
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change isOld (M.oldFlag w) = isOld (M.extT0 (M.oldFlag w))
          rw [Map.extT0_old]; simp [isOld, Map.oldFlag, w.2, (M.t0 w).2]
        · change isOld M.newFlag0 = isOld (M.extT0 M.newFlag0)
          rw [Map.extT0_new0]; simp [isOld, Map.newFlag0, Map.newFlag1]
        · change isOld M.newFlag1 = isOld (M.extT0 M.newFlag1)
          rw [Map.extT0_new1]; simp [isOld, Map.newFlag0, Map.newFlag1]
        · change isOld M.newFlag2 = isOld (M.extT0 M.newFlag2)
          rw [Map.extT0_new2]; simp [isOld, Map.newFlag2, Map.newFlag3]
        · change isOld M.newFlag3 = isOld (M.extT0 M.newFlag3)
          rw [Map.extT0_new3]; simp [isOld, Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change isOld (M.oldFlag w) = isOld (M.extT2 (M.oldFlag w))
          rw [Map.extT2_old]; simp [isOld, Map.oldFlag, w.2, (M.t2 w).2]
        · change isOld M.newFlag0 = isOld (M.extT2 M.newFlag0)
          rw [Map.extT2_new0]; simp [isOld, Map.newFlag0, Map.newFlag2]
        · change isOld M.newFlag1 = isOld (M.extT2 M.newFlag1)
          rw [Map.extT2_new1]; simp [isOld, Map.newFlag1, Map.newFlag3]
        · change isOld M.newFlag2 = isOld (M.extT2 M.newFlag2)
          rw [Map.extT2_new2]; simp [isOld, Map.newFlag0, Map.newFlag2]
        · change isOld M.newFlag3 = isOld (M.extT2 M.newFlag3)
          rw [Map.extT2_new3]; simp [isOld, Map.newFlag1, Map.newFlag3]) h
  simp [isOld, Map.newFlag0, Map.oldFlag, z.2] at heq

/-- `SameEdge` on `oldFlag`s is preserved by `extT0`/`extT2`. -/
private theorem sameEdge_ext_old_iff {M : Map} {t1' : Fin (M.F + 4) → Fin (M.F + 4)}
    {u v : Fin M.F} :
    (Map.mk (M.F + 4) M.extT0 t1' M.extT2).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  let M' : Map := ⟨M.F + 4, M.extT0, t1', M.extT2⟩
  let cls : Fin (M.F + 4) → Option (Quot M.eStep) := fun z =>
    if h : z.1 < M.F then some (Quot.mk M.eStep ⟨z.1, h⟩) else none
  constructor
  · intro h
    rw [Map.sameEdge_iff_eqvGen] at h
    have heq : cls (M.oldFlag u) = cls (M.oldFlag v) :=
      eqvGen_cls_eq cls (fun a b hab => by
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT0 (M.oldFlag w))
            rw [Map.extT0_old]
            simp only [cls, Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
            exact congrArg some (M.sameEdge_t0 w)
          · change cls M.newFlag0 = cls (M.extT0 M.newFlag0)
            rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls M.newFlag1 = cls (M.extT0 M.newFlag1)
            rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls M.newFlag2 = cls (M.extT0 M.newFlag2)
            rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
          · change cls M.newFlag3 = cls (M.extT0 M.newFlag3)
            rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
            rw [Map.extT2_old]
            simp only [cls, Map.oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
            exact congrArg some (M.sameEdge_t2 w)
          · change cls M.newFlag0 = cls (M.extT2 M.newFlag0)
            rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.newFlag1 = cls (M.extT2 M.newFlag1)
            rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
          · change cls M.newFlag2 = cls (M.extT2 M.newFlag2)
            rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.newFlag3 = cls (M.extT2 M.newFlag3)
            rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]) h
    simp only [cls, Map.oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    rw [Map.sameEdge_iff_eqvGen] at h ⊢
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (M.extT0_old a).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (M.extT2_old a).symm)

/-- Convert a rural simple society `S'` (`|S'.sites| ≥ 4`, `S'.toGMSociety` 3-connected and rural)
into a valid sphere `BaseMap` with `S'.sites` around `f_out`, an interior corner `φ u` (`¬ SameFace f_out`)
at every vertex `u < S'.graph.n`, and an interior flag `ψ' j` (`¬ SameFace f_out`) for every edge
`j : Fin S'.graph.m`. -/
private theorem simple_rural_to_sphere_baseMap {S' : Society} (hS' : S'.IsValid)
    (hsimp : S'.graph.IsSimple)
    (hconn3 : (S'.toGMSociety hS').IsKConnected 3)
    (hrural : (S'.toGMSociety hS').IsRuralSociety) :
    ∃ (M : BaseMap) (f_out : Fin M.F),
      M.IsValid ∧ M.eulerChar = 2 ∧ M.AppearsAround f_out S'.sites ∧
      ∃ (φ : ℕ → Fin M.F) (ψ' : Fin S'.graph.m → Fin M.F),
        (∀ u < S'.graph.n, M.lab (φ u) = some u ∧ ¬ M.SameFace f_out (φ u)) ∧
        (∀ j : Fin S'.graph.m,
          M.SameVertex (ψ' j) (φ (S'.graph.edge j).1) ∧
          M.SameVertex (M.t0 (ψ' j)) (φ (S'.graph.edge j).2) ∧
          ¬ M.SameFace f_out (ψ' j)) := by
  classical
  obtain ⟨Ω₀, h₀, hΩ₀_emp, hN_rural⟩ := hrural
  let N : Neighborhood ℕ ℕ :=
    ⟨(S'.toGMSociety hS').G, (S'.toGMSociety hS').Ω, Ω₀,
     (S'.toGMSociety hS').finite_V, (S'.toGMSociety hS').finite_E,
     (S'.toGMSociety hS').bar_subset, h₀⟩
  obtain ⟨P, hU_out, -, -⟩ := hN_rural.exists_clean
  obtain ⟨φ_o, -, hag⟩ := P.agrees_Δ
  have hNΩ_bar : {w | w ∈ S'.sites} = N.Ω.bar := rfl
  have hag_pt_out : ∀ v₁ v₂ v₃ : ℕ, N.Ω.IsClockwise3 v₁ v₂ v₃ →
      ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
        (φ_o (Circle.exp t₁)).1 = vertexPt P.Γ v₁ ∧
        (φ_o (Circle.exp t₂)).1 = vertexPt P.Γ v₂ ∧
        (φ_o (Circle.exp t₃)).1 = vertexPt P.Γ v₃ := by
    intro v₁ v₂ v₃ hcw
    obtain ⟨t₁, t₂, t₃, h12, h23, h31, hp₁, hp₂, hp₃⟩ := hag.2 v₁ v₂ v₃ hcw
    have hc := CyclicPerm.isClockwise3_iff.mp hcw
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hc.2.2.2.1)] at hp₁
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hc.2.2.2.2.1)] at hp₂
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hc.2.2.2.2.2.1)] at hp₃
    exact ⟨t₁, t₂, t₃, h12, h23, h31, hp₁, hp₂, hp₃⟩
  obtain ⟨B_out⟩ := exists_boundaryCycleData φ_o hS'.2.1 hNΩ_bar
    (fun i j l hi hj hl hij hjl => sitesToCyclicPerm_isClockwise3_of_lt hS'.2.1 hi hj hl hij hjl)
    ((vertexPt_injOn P.Γ).mono N.bar_subset)
    (fun w hw => by
      have h1 := hag.1 w hw
      rwa [vertexSet_eq_vertexPt P.Γ (N.bar_subset hw), singleton_subset_iff] at h1)
    hag_pt_out
  have hU_out_pts : ∀ x ∈ P.Γ.drawing.U ∩ subBd P.Δ,
      ∃ v ∈ N.Ω.bar, x = vertexPt P.Γ v := by
    intro x hx
    rw [hU_out, mem_iUnion₂] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hv)] at hxv
    exact ⟨v, hv, hxv⟩
  have hΩ_in_Bout : ∀ v ∈ N.Ω.bar, vertexPt P.Γ v ∈ range B_out.v := by
    intro v hv
    have hvS : v ∈ S'.sites := hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvS
    exact ⟨B_out.idx ⟨j, hj⟩, B_out.hpt ⟨j, hj⟩⟩
  have hPt_mem_V : ∀ v ∈ V(N.G), vertexPt P.Γ v ∈ P.Γ.drawing.V := by
    intro v hv
    rw [← vertexEquiv_eq_vertexPt P.Γ ⟨v, hv⟩]
    exact (P.Γ.iso.vertexEquiv ⟨v, hv⟩).2
  -- Every edge of `P.Γ.drawing.E` is non-loop (since `S'.graph.IsSimple`) and `closure c \ V = c`
  have hEP_edge : ∀ c ∈ P.Γ.drawing.E, ∃ u v : EuclideanPlane, u ≠ v ∧
      closure c ∩ P.Γ.drawing.V = {u, v} ∧ IsLineWithEnds (closure c) u v ∧
      closure c \ P.Γ.drawing.V = c := by
    intro c hc
    have hcond := P.Γ.drawing.edge_cond c hc
    have hnot_loop : ∀ x ∈ P.Γ.drawing.V, closure c ∩ P.Γ.drawing.V ≠ {x} := by
      intro x _ hcap
      let j_sub := P.Γ.iso.edgeEquiv.symm ⟨c, hc⟩
      have hjm : j_sub.1 < S'.graph.m := j_sub.2
      let e_pair := S'.graph.edge ⟨j_sub.1, hjm⟩
      have hne_pair : e_pair.1 ≠ e_pair.2 := hsimp.2.1 e_pair (List.getElem_mem hjm)
      have hlinkN : N.G.IsLink j_sub.1 e_pair.1 e_pair.2 := ⟨hjm, Or.inl ⟨rfl, rfl⟩⟩
      have hlinkD : P.Γ.drawing.toGraph.IsLink c
          (P.Γ.iso.vertexEquiv ⟨e_pair.1, hlinkN.left_mem⟩).1
          (P.Γ.iso.vertexEquiv ⟨e_pair.2, hlinkN.right_mem⟩).1 := by
        have h1 := (P.Γ.iso.isLink_iff j_sub ⟨e_pair.1, hlinkN.left_mem⟩
          ⟨e_pair.2, hlinkN.right_mem⟩).mp hlinkN
        simpa [j_sub] using h1
      have hcap2 := hlinkD.2.2.2
      have h1x : (P.Γ.iso.vertexEquiv ⟨e_pair.1, hlinkN.left_mem⟩).1 = x := by
        have : (P.Γ.iso.vertexEquiv ⟨e_pair.1, hlinkN.left_mem⟩).1 ∈ ({x} : Set _) := by
          rw [← hcap, hcap2]; exact mem_insert _ _
        exact this
      have h2x : (P.Γ.iso.vertexEquiv ⟨e_pair.2, hlinkN.right_mem⟩).1 = x := by
        have : (P.Γ.iso.vertexEquiv ⟨e_pair.2, hlinkN.right_mem⟩).1 ∈ ({x} : Set _) := by
          rw [← hcap, hcap2]; exact mem_insert_of_mem _ rfl
        exact this
      exact hne_pair (congrArg Subtype.val (P.Γ.iso.vertexEquiv.injective (Subtype.ext (h1x.trans h2x.symm))))
    rcases hcond with ⟨u, v, huv, hcap, hline⟩ | ⟨x, hcap, _⟩
    · refine ⟨u, v, huv, hcap, hline, ?_⟩
      have hsub_c : c ⊆ closure c \ P.Γ.drawing.V := fun y hy => ⟨subset_closure hy, (hc.2.1 hy).2⟩
      have hdiff_eq : closure c \ P.Γ.drawing.V = closure c \ {u, v} := by
        ext y; constructor
        · rintro ⟨hy1, hy2⟩; exact ⟨hy1, fun h => hy2 (hcap ▸ h : y ∈ closure c ∩ P.Γ.drawing.V).2⟩
        · rintro ⟨hy1, hy2⟩; exact ⟨hy1, fun h => hy2 (hcap ▸ ⟨hy1, h⟩)⟩
      have hsub_UV : closure c \ P.Γ.drawing.V ⊆ P.Γ.drawing.U \ P.Γ.drawing.V :=
        fun y hy => ⟨closure_minimal (hc.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hy.1, hy.2⟩
      have hpc : IsPathConnected (closure c \ P.Γ.drawing.V) := by
        rw [hdiff_eq]
        exact isPathConnected_edge hline huv (hdiff_eq ▸ hc.1.mono hsub_c)
      exact hc.2.2.2 (closure c \ P.Γ.drawing.V) hsub_UV hpc hsub_c
    · exact (hnot_loop x (hcap ▸ mem_singleton x : x ∈ closure c ∩ P.Γ.drawing.V).2 hcap).elim
  -- Assemble `IsGraph V_pl E_pl` (`P.Γ ∪ C_out`)
  let V_pl : Set EuclideanPlane := P.Γ.drawing.V ∪ range B_out.v
  let E_pl : Set (Set EuclideanPlane) := (closure '' P.Γ.drawing.E) ∪ range B_out.e
  have hcl_sub_U : ∀ c ∈ P.Γ.drawing.E, closure c ⊆ P.Γ.drawing.U := fun c hc =>
    closure_minimal (hc.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U
  have hBout_ne : ∀ i : Fin B_out.k,
      B_out.v i ≠ B_out.v ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩ := by
    intro i h
    have hval := congrArg Fin.val (B_out.hv_inj h)
    dsimp only at hval
    have hk := B_out.hk; have hi := i.2
    by_cases h1 : i.1 + 1 < B_out.k
    · rw [Nat.mod_eq_of_lt h1] at hval; wr_omega
    · rw [show i.1 + 1 = B_out.k by wr_omega, Nat.mod_self] at hval; wr_omega
  have hG_pl : IsGraph V_pl E_pl := by
    refine ⟨P.Γ.drawing.finite_V.union (finite_range B_out.v),
      (P.Γ.drawing.finite_edges.image closure).union (finite_range B_out.e), ?_, ?_⟩
    · rintro e (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨u, v, huv, hcap, hline, _⟩ := hEP_edge c hc
        refine ⟨u, v, huv, hline, ?_⟩
        ext x; constructor
        · rintro ⟨hxcl, hxV | ⟨i, rfl⟩⟩
          · exact hcap ▸ ⟨hxcl, hxV⟩
          · obtain ⟨w, hw, hEq⟩ := hU_out_pts _ ⟨hcl_sub_U c hc hxcl, B_out.hv_mem i⟩
            exact hcap ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar_subset hw)⟩
        · intro hx; have h' : x ∈ closure c ∩ P.Γ.drawing.V := hcap.symm ▸ hx
          exact ⟨h'.1, Or.inl h'.2⟩
      · refine ⟨B_out.v i, B_out.v ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩,
          hBout_ne i, B_out.he_line i, ?_⟩
        ext x; constructor
        · rintro ⟨hxe, hxV | hxBout⟩
          · obtain ⟨w, hw, rfl⟩ := hU_out_pts x ⟨P.Γ.drawing.V_subset_U hxV, B_out.he_sub i hxe⟩
            exact B_out.he_inter_V i ▸ ⟨hxe, hΩ_in_Bout w hw⟩
          · exact B_out.he_inter_V i ▸ ⟨hxe, hxBout⟩
        · intro hx; have h' := (B_out.he_inter_V i).symm ▸ hx
          exact ⟨h'.1, Or.inr h'.2⟩
    · rintro e₁ (⟨c₁, hc₁, rfl⟩ | ⟨i₁, rfl⟩) e₂ (⟨c₂, hc₂, rfl⟩ | ⟨i₂, rfl⟩) hne x ⟨hx1, hx2⟩
      · by_contra hxV
        have hxV' : x ∉ P.Γ.drawing.V := fun h => hxV (Or.inl h)
        obtain ⟨-, -, -, -, -, hdiff1⟩ := hEP_edge c₁ hc₁
        obtain ⟨-, -, -, -, -, hdiff2⟩ := hEP_edge c₂ hc₂
        have hx1' : x ∈ c₁ := hdiff1 ▸ (⟨hx1, hxV'⟩ : x ∈ closure c₁ \ P.Γ.drawing.V)
        have hx2' : x ∈ c₂ := hdiff2 ▸ (⟨hx2, hxV'⟩ : x ∈ closure c₂ \ P.Γ.drawing.V)
        exact hne (congrArg closure (arcComp_eq_of_mem hc₁ hc₂ hx1' hx2'))
      · obtain ⟨w, hw, rfl⟩ := hU_out_pts x ⟨hcl_sub_U c₁ hc₁ hx1, B_out.he_sub i₂ hx2⟩
        exact Or.inl (hPt_mem_V w (N.bar_subset hw))
      · obtain ⟨w, hw, rfl⟩ := hU_out_pts x ⟨hcl_sub_U c₂ hc₂ hx2, B_out.he_sub i₁ hx1⟩
        exact Or.inl (hPt_mem_V w (N.bar_subset hw))
      · exact Or.inr (B_out.he_disj i₁ i₂ (fun h => hne (by rw [h])) ⟨hx1, hx2⟩)
  let V_sph : Set (OnePoint EuclideanPlane) := toSph '' V_pl
  let E_sph : Set (Set (OnePoint EuclideanPlane)) := (fun e => toSph '' e) '' E_pl
  have hG_sph : IsGraph V_sph E_sph := isGraph_toSph hG_pl
  let Γ₁ : Drawing (OnePoint EuclideanPlane) := hG_sph.toDrawing
  have hinf_Γ₁ : (OnePoint.infty : OnePoint EuclideanPlane) ∉ Γ₁.U := by
    rintro (⟨x, -, hx⟩ | ⟨_, ⟨e, -, rfl⟩, ⟨x, -, hx⟩⟩) <;> exact toSph_ne_infty x hx
  -- Every vertex on `C_out` reaches `v_out0`
  let v_out0 : OnePoint EuclideanPlane := toSph (B_out.v ⟨0, by have := B_out.hk; wr_omega⟩)
  have hBout_cap : ∀ i : Fin B_out.k, B_out.e i ∩ V_pl =
      {B_out.v i, B_out.v ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩} := by
    intro i; ext x; constructor
    · rintro ⟨hxe, hxV | hxBout⟩
      · obtain ⟨w, hw, rfl⟩ := hU_out_pts x ⟨P.Γ.drawing.V_subset_U hxV, B_out.he_sub i hxe⟩
        exact B_out.he_inter_V i ▸ ⟨hxe, hΩ_in_Bout w hw⟩
      · exact B_out.he_inter_V i ▸ ⟨hxe, hxBout⟩
    · intro hx; have h' := (B_out.he_inter_V i).symm ▸ hx; exact ⟨h'.1, Or.inr h'.2⟩
  have hBout_walk : ∀ i : Fin B_out.k,
      Nonempty (GraphWalk Γ₁.toGraph v_out0 (toSph (B_out.v i))) := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact ⟨GraphWalk.nil ⟨B_out.v ⟨0, hi⟩, Or.inr ⟨_, rfl⟩, rfl⟩⟩
    | succ i ih =>
      obtain ⟨W⟩ := ih (by wr_omega)
      have he_mem : toSph '' B_out.e ⟨i, by wr_omega⟩ ∈ E_sph :=
        ⟨B_out.e ⟨i, by wr_omega⟩, Or.inr ⟨_, rfl⟩, rfl⟩
      have hi_next : (⟨(i + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩ : Fin B_out.k) =
          ⟨i + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      have hl : Γ₁.toGraph.IsLink ((toSph '' B_out.e ⟨i, by wr_omega⟩) \ V_sph)
          (toSph (B_out.v ⟨i, by wr_omega⟩)) (toSph (B_out.v ⟨i + 1, hi⟩)) := by
        have hc : (toSph '' B_out.e ⟨i, by wr_omega⟩) \ V_sph ∈ Γ₁.E := by
          change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
          rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
          exact ⟨_, he_mem, rfl⟩
        refine ⟨hc, ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩, ?_⟩
        change closure ((toSph '' B_out.e ⟨i, by wr_omega⟩) \ V_sph) ∩ V_sph = _
        rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_mem, ← image_inter toSph_injective,
          hBout_cap ⟨i, by wr_omega⟩, hi_next, image_pair]
      exact ⟨W.append (GraphWalk.cons hl (GraphWalk.nil ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩))⟩
  -- Every edge of `N.G` gives a link in `Γ₁.toGraph`
  have hN_link_Γ₁ : ∀ {j u v : ℕ}, N.G.IsLink j u v →
      ∃ c ∈ E_sph, Γ₁.toGraph.IsLink (c \ V_sph) (toSph (vertexPt P.Γ u)) (toSph (vertexPt P.Γ v)) := by
    intro j u v hlink
    have hjN : j ∈ E(N.G) := hlink.edge_mem
    let e_c := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).1
    have he_c : e_c ∈ P.Γ.drawing.E := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).2
    have hlinkD := (P.Γ.iso.isLink_iff ⟨j, hjN⟩ ⟨u, hlink.left_mem⟩ ⟨v, hlink.right_mem⟩).mp hlink
    have hcapD : closure e_c ∩ P.Γ.drawing.V = {vertexPt P.Γ u, vertexPt P.Γ v} := by
      simpa [e_c, vertexEquiv_eq_vertexPt] using hlinkD.2.2.2
    have he_sph : toSph '' closure e_c ∈ E_sph := ⟨closure e_c, Or.inl ⟨e_c, he_c, rfl⟩, rfl⟩
    have hc_E : (toSph '' closure e_c) \ V_sph ∈ Γ₁.E := by
      change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
      exact ⟨_, he_sph, rfl⟩
    have hcap_pl : closure e_c ∩ V_pl = {vertexPt P.Γ u, vertexPt P.Γ v} := by
      ext x; constructor
      · rintro ⟨hxcl, hxV | ⟨i, rfl⟩⟩
        · exact hcapD ▸ ⟨hxcl, hxV⟩
        · obtain ⟨w, hw, hEq⟩ := hU_out_pts _ ⟨hcl_sub_U e_c he_c hxcl, B_out.hv_mem i⟩
          exact hcapD ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar_subset hw)⟩
      · intro hx; have h' := hcapD.symm ▸ hx; exact ⟨h'.1, Or.inl h'.2⟩
    refine ⟨toSph '' closure e_c, he_sph, hc_E,
      ⟨_, Or.inl (hPt_mem_V u hlink.left_mem), rfl⟩,
      ⟨_, Or.inl (hPt_mem_V v hlink.right_mem), rfl⟩, ?_⟩
    change closure ((toSph '' closure e_c) \ V_sph) ∩ V_sph = _
    rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_sph, ← image_inter toSph_injective,
      hcap_pl, image_pair]
  -- By `hconn3` (no 0-separation off `Ω`), EVERY vertex of `V_sph` reaches `v_out0` and has an incident edge!
  have hV_reach : ∀ x ∈ V_sph,
      Nonempty (GraphWalk Γ₁.toGraph v_out0 x) ∧ (∃ e ∈ E_sph, x ∈ e) := by
    let U_bad : Set ℕ := {v ∈ V(N.G) |
      ¬ (Nonempty (GraphWalk Γ₁.toGraph v_out0 (toSph (vertexPt P.Γ v))) ∧
         ∃ e ∈ E_sph, toSph (vertexPt P.Γ v) ∈ e)}
    have hU_empty : U_bad = ∅ := by
      by_contra hne
      -- Every vertex in `U_bad` is outside `N.Ω.bar` and has NO edge to `V(N.G) \ U_bad` → 0-separation!
      have hU_off_Ω : Disjoint U_bad N.Ω.bar := by
        rw [Set.disjoint_left]
        intro u ⟨_, huBad⟩ huΩ
        obtain ⟨i, hi⟩ := hΩ_in_Bout u huΩ
        apply huBad
        refine ⟨hi ▸ hBout_walk i, ⟨toSph '' B_out.e i, ⟨B_out.e i, Or.inr ⟨i, rfl⟩, rfl⟩,
          ⟨B_out.v i, (B_out.he_line i).left_mem, by rw [hi]⟩⟩⟩
      have hno_edge : ∀ j u w, N.G.IsLink j u w → (u ∈ U_bad ↔ w ∈ U_bad) := by
        have hdir : ∀ j u w, N.G.IsLink j u w → u ∈ U_bad → w ∈ U_bad := by
          intro j u w hlink hu
          refine ⟨hlink.right_mem, fun hw_good => hu.2 ?_⟩
          obtain ⟨c, hcE, hlinkΓ⟩ := hN_link_Γ₁ hlink
          have hu_inc : toSph (vertexPt P.Γ u) ∈ c := by
            have h1 := hlinkΓ.2.2.2
            change closure (c \ V_sph) ∩ V_sph = _ at h1
            rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph hcE] at h1
            exact (h1 ▸ mem_insert _ _ : toSph (vertexPt P.Γ u) ∈ c ∩ V_sph).1
          obtain ⟨W⟩ := hw_good.1
          exact ⟨⟨W.append (GraphWalk.cons hlinkΓ.symm (GraphWalk.nil hlinkΓ.2.1))⟩, ⟨c, hcE, hu_inc⟩⟩
        intro j u w hlink
        exact ⟨hdir j u w hlink, hdir j w u hlink.symm⟩
      let G₁ := N.G.induce U_bad
      let G₂ := N.G.induce (V(N.G) \ U_bad)
      have hsep0 : (S'.toGMSociety hS').IsKSeparation 0 G₁ G₂ := by
        refine ⟨⟨⟨N.G.induce_le (sep_subset _ _), N.G.induce_le sdiff_subset, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
        · change U_bad ∪ (V(N.G) \ U_bad) = V(N.G)
          exact Set.union_sdiff_cancel (sep_subset _ _)
        · ext j
          simp only [mem_union]
          constructor
          · rintro (hj | hj)
            · obtain ⟨a, b, hl⟩ := (G₁.edge_mem_iff_exists_isLink j).mp hj
              exact hl.1.edge_mem
            · obtain ⟨a, b, hl⟩ := (G₂.edge_mem_iff_exists_isLink j).mp hj
              exact hl.1.edge_mem
          · intro hj
            obtain ⟨a, b, hl⟩ := (N.G.edge_mem_iff_exists_isLink j).mp hj
            by_cases ha : a ∈ U_bad
            · left
              exact (G₁.edge_mem_iff_exists_isLink j).mpr
                ⟨a, b, hl, ha, (hno_edge j a b hl).mp ha⟩
            · right
              exact (G₂.edge_mem_iff_exists_isLink j).mpr
                ⟨a, b, hl, ⟨hl.left_mem, ha⟩, ⟨hl.right_mem, fun hb => ha ((hno_edge j a b hl).mpr hb)⟩⟩
        · rw [Set.disjoint_left]
          intro j hj1 hj2
          obtain ⟨a, b, hl1, ha, _⟩ := (G₁.edge_mem_iff_exists_isLink j).mp hj1
          obtain ⟨a', b', hl2, ha', hb'⟩ := (G₂.edge_mem_iff_exists_isLink j).mp hj2
          rcases N.G.eq_or_eq_of_isLink_of_isLink hl1 hl2 with h1 | h1
          · exact ha'.2 (h1 ▸ ha)
          · exact hb'.2 (h1 ▸ ha)
        · intro v hv
          exact ⟨N.bar_subset hv, fun h => Set.disjoint_left.mp hU_off_Ω h hv⟩
        · have hinter : V(G₁) ∩ V(G₂) = ∅ := by
            change U_bad ∩ (V(N.G) \ U_bad) = ∅; exact inter_sdiff_self _ _
          rw [hinter, ncard_empty]
        · intro heq
          obtain ⟨u₀, hu₀⟩ := nonempty_iff_ne_empty.mpr hne
          have hmem : u₀ ∈ V(G₂) := heq.symm ▸ hu₀.1
          exact hmem.2 hu₀
      exact hconn3 0 (by wr_omega) G₁ G₂ hsep0
    rintro _ ⟨x, hxV | ⟨i, rfl⟩, rfl⟩
    · let v_sub := P.Γ.iso.vertexEquiv.symm ⟨x, hxV⟩
      have hx_eq : x = vertexPt P.Γ v_sub.1 := by
        rw [← vertexEquiv_eq_vertexPt P.Γ v_sub]
        exact (congrArg Subtype.val (P.Γ.iso.vertexEquiv.apply_symm_apply ⟨x, hxV⟩)).symm
      rw [hx_eq]
      by_contra hbad
      have : v_sub.1 ∈ U_bad := ⟨v_sub.2, hbad⟩
      rw [hU_empty] at this; exact this
    · exact ⟨hBout_walk i, ⟨toSph '' B_out.e i, ⟨B_out.e i, Or.inr ⟨i, rfl⟩, rfl⟩,
        ⟨B_out.v i, (B_out.he_line i).left_mem, rfl⟩⟩⟩
  have hΓ₁_conn : IsGraphConnected Γ₁.toGraph := by
    refine ⟨⟨v_out0, ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩⟩, fun a ha b hb => ?_⟩
    obtain ⟨Wa⟩ := (hV_reach a ha).1
    obtain ⟨Wb⟩ := (hV_reach b hb).1
    exact ⟨Wa.reverse.append Wb⟩
  have hΓ₁_ne : Γ₁.E.Nonempty := by
    refine ⟨(toSph '' B_out.e ⟨0, by have := B_out.hk; wr_omega⟩) \ V_sph, ?_⟩
    change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
    rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
    exact ⟨_, ⟨B_out.e ⟨0, by have := B_out.hk; wr_omega⟩, Or.inr ⟨_, rfl⟩, rfl⟩, rfl⟩
  have hΓ₁_deg : ∀ v ∈ Γ₁.V, ∃ e ∈ Γ₁.E, v ∈ closure e := by
    intro v hv
    obtain ⟨e, he, hve⟩ := (hV_reach v hv).2
    refine ⟨e \ V_sph, ?_, ?_⟩
    · change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
      exact ⟨e, he, rfl⟩
    · rwa [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he]
  -- Extract `SphereRotationData` on `Γ₁`!
  obtain ⟨D⟩ := exists_sphereRotationData Γ₁ hinf_Γ₁ hΓ₁_ne hΓ₁_conn hΓ₁_deg
  let r_out : Set (OnePoint EuclideanPlane) := (toSph '' P.Δ)ᶜ
  obtain ⟨hro_open, hro_ne, hro_pre, hro_fr, hro_sub_cl, hro_disj_int⟩ :=
    sphere_outer_region_props P.isClosedDisc_Δ
  have hsubBd_sub : subBd P.Δ ⊆ P.Δ :=
    (subBd_eq_discBd_plane P.isClosedDisc_Δ) ▸ GraphMinor.Surface.discBd_subset P.Δ
  have hΓ₁_U_sub : Γ₁.U ⊆ toSph '' (P.Γ.drawing.U ∪ subBd P.Δ) := by
    rintro y (⟨x, hxV | ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨e, (⟨c, hc, rfl⟩ | ⟨i, rfl⟩), rfl⟩, ⟨x, hxe, rfl⟩⟩)
    · exact ⟨x, Or.inl (P.Γ.drawing.V_subset_U hxV), rfl⟩
    · exact ⟨_, Or.inr (B_out.hv_mem i), rfl⟩
    · exact ⟨x, Or.inl (hcl_sub_U c hc hxe), rfl⟩
    · exact ⟨x, Or.inr (B_out.he_sub i hxe), rfl⟩
  have hro_disj_U : Disjoint r_out Γ₁.U := by
    rw [Set.disjoint_left]
    intro y hyo hyU
    obtain ⟨x, hx, rfl⟩ := hΓ₁_U_sub hyU
    apply hyo
    refine ⟨x, ?_, rfl⟩
    rcases hx with hxU | hxout
    · exact (P.U_subset hxU).1
    · exact hsubBd_sub hxout
  have hro_R : r_out ∈ Γ₁.R := mem_R_of_open_preconnected_frontier hro_open hro_ne hro_pre
    hro_disj_U (by
      have hsub : frontier r_out ⊆ ⋃ i : Fin B_out.k, toSph '' B_out.e i := by
        rw [hro_fr, ← image_iUnion]; exact image_mono B_out.hcover.symm.subset
      exact hsub.trans (iUnion_subset fun i _ hx =>
        Or.inr ⟨toSph '' B_out.e i, ⟨B_out.e i, Or.inr ⟨i, rfl⟩, rfl⟩, hx⟩))
  -- Exact edge-closure characterization for `r_out`
  let v_out : Fin B_out.k → Γ₁.V := fun i => ⟨toSph (B_out.v i), ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩⟩
  let e_out : Fin B_out.k → Γ₁.E := fun i =>
    ⟨(toSph '' B_out.e i) \ V_sph, by
      change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
      exact ⟨_, ⟨B_out.e i, Or.inr ⟨i, rfl⟩, rfl⟩, rfl⟩⟩
  have hro_edges : ∀ e' : Γ₁.E, e'.1 ⊆ closure r_out ↔ ∃ i : Fin B_out.k, e_out i = e' := by
    rintro ⟨c, hc⟩
    have hc' : c ∈ arcComponentsIn (gr V_sph E_sph \ V_sph) := hc
    rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph] at hc'
    obtain ⟨_, ⟨e_p, he_p, rfl⟩, rfl⟩ := hc'
    constructor
    · intro hsub
      rcases he_p with ⟨c_p, hc_p, rfl⟩ | ⟨i, rfl⟩
      · exfalso
        have he_s : toSph '' closure c_p ∈ E_sph := ⟨closure c_p, Or.inl ⟨c_p, hc_p, rfl⟩, rfl⟩
        obtain ⟨_, ⟨y, hy_cl, rfl⟩, hy_notV⟩ := GraphMinor.GM19.IsGraphD.inner_nonempty hG_sph he_s
        have hy_notV_P : y ∉ P.Γ.drawing.V := fun hyV => hy_notV ⟨y, Or.inl hyV, rfl⟩
        have hyU : y ∈ P.Γ.drawing.U := hcl_sub_U c_p hc_p hy_cl
        have hy_int : y ∈ interior P.Δ := by
          rw [interior_eq_discInt_plane P.isClosedDisc_Δ]
          refine ⟨(P.U_subset hyU).1, fun hybd => ?_⟩
          rw [← subBd_eq_discBd_plane P.isClosedDisc_Δ] at hybd
          obtain ⟨w, hw, rfl⟩ := hU_out_pts y ⟨hyU, hybd⟩
          exact hy_notV_P (hPt_mem_V w (N.bar_subset hw))
        exact Set.disjoint_left.mp hro_disj_int ⟨y, hy_int, rfl⟩ (hsub ⟨⟨y, hy_cl, rfl⟩, hy_notV⟩)
      · exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      have hi' : (toSph '' B_out.e i) \ V_sph = (toSph '' e_p) \ V_sph := congrArg Subtype.val hi
      change (toSph '' e_p) \ V_sph ⊆ closure r_out
      rw [← hi']
      exact sdiff_subset.trans ((image_mono (B_out.he_sub i)).trans hro_sub_cl)
  -- Vertex labelling `lab : Fin D.SR.n → Option ℕ`
  let lab : Fin D.SR.n → Option ℕ := fun u =>
    if h : ∃ v ∈ V(N.G), (D.vEquiv u).1 = toSph (vertexPt P.Γ v) then some h.choose else none
  have hlab_eq : ∀ u v, v ∈ V(N.G) → (D.vEquiv u).1 = toSph (vertexPt P.Γ v) → lab u = some v := by
    intro u v hv hu
    have hex : ∃ w ∈ V(N.G), (D.vEquiv u).1 = toSph (vertexPt P.Γ w) := ⟨v, hv, hu⟩
    simp only [lab, hex, ↓reduceDIte]; congr 1
    exact vertexPt_injOn P.Γ hex.choose_spec.1 hv (toSph_injective (hex.choose_spec.2.symm.trans hu))
  have hlab_some : ∀ u v, lab u = some v → v ∈ V(N.G) ∧ (D.vEquiv u).1 = toSph (vertexPt P.Γ v) := by
    intro u v h; dsimp only [lab] at h; split_ifs at h with hex
    cases h; exact hex.choose_spec
  have hlab_inj : ∀ u₁ u₂ v, lab u₁ = some v → lab u₂ = some v → u₁ = u₂ := fun u₁ u₂ v h1 h2 =>
    D.vEquiv.injective (Subtype.ext ((hlab_some u₁ v h1).2.trans (hlab_some u₂ v h2).2.symm))
  -- Build `BaseMap` `M` on `D.SR.toNodeMap lab` with `real := fun _ => false`
  let M : BaseMap := ⟨D.SR.toNodeMap lab, fun _ => false⟩
  have hM_valid : M.IsValid := by
    refine ⟨D.SR.toNodeMap_isValid D.isValid D.isConnected hlab_inj,
      (fun _ => ⟨rfl, rfl⟩), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  -- Outer face `f_out` and simple-cycle trace
  have he_out_ends : ∀ i : Fin B_out.k, closure (e_out i).1 ∩ Γ₁.V =
      {(v_out i).1, (v_out ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩).1} := by
    intro i
    have he_s : toSph '' B_out.e i ∈ E_sph := ⟨B_out.e i, Or.inr ⟨i, rfl⟩, rfl⟩
    change closure ((toSph '' B_out.e i) \ V_sph) ∩ V_sph = _
    rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_s, ← image_inter toSph_injective,
      hBout_cap i, image_pair]
  obtain ⟨f_out, hf_out, hfl_out, htrace_out⟩ := D.face_traces_simple_cycle hro_R B_out.hk v_out
    (fun i j h => B_out.hv_inj (toSph_injective (congrArg Subtype.val h))) e_out he_out_ends hro_edges
  have hout : M.AppearsAround f_out S'.sites :=
    D.appearsAround_of_cycle_region hro_R B_out.hk v_out
      (fun i j h => B_out.hv_inj (toSph_injective (congrArg Subtype.val h))) e_out he_out_ends
      hro_edges lab hlab_inj S'.sites B_out.idx B_out.hmono
      (fun j => by
        apply hlab_eq _ _ (N.bar_subset (List.getElem_mem j.2))
        rw [Equiv.apply_symm_apply]
        change toSph (B_out.v (B_out.idx j)) = toSph (vertexPt P.Γ S'.sites[j])
        rw [B_out.hpt j])
      hf_out
  have hnot_sf_of_dart : ∀ d : Fin D.SR.m × Bool,
      Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (d, false)) ≠ D.fEquiv.symm ⟨r_out, hro_R⟩ →
      ¬ M.SameFace f_out (D.SR.toMapEquiv.symm (d, false)) := by
    intro d hne hsf
    exact hne (hsf.symm.trans hf_out)
  -- For any `v_out i`, `e_out i` and `e_out iPrev` give two distinct darts at `v_out i`, and one is off `f_out`!
  have hex_phi : ∀ u : ℕ, u < S'.graph.n →
      ∃ z : Fin M.F, M.lab z = some u ∧ ¬ M.SameFace f_out z := by
    intro u hu
    let v_idx : Fin D.SR.n := D.vEquiv.symm ⟨toSph (vertexPt P.Γ u), ⟨_, Or.inl (hPt_mem_V u hu), rfl⟩⟩
    have hv_lab : lab v_idx = some u := hlab_eq v_idx u hu (by simp [v_idx])
    by_cases hu_on : ∃ i : Fin B_out.k, (v_out i).1 = toSph (vertexPt P.Γ u)
    · obtain ⟨i, hi⟩ := hu_on
      -- Look at `eFin i` and `eFin iPrev`
      let eFin : Fin B_out.k → Fin D.SR.m := fun t => D.eEquiv.symm (e_out t)
      let iPrev : Fin B_out.k := ⟨(i.1 + B_out.k - 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩
      have hi_ne_prev : i ≠ iPrev := by
        intro h
        have hval := congrArg Fin.val h
        dsimp only [iPrev] at hval
        have hk := B_out.hk; have hi2 := i.2
        by_cases h0 : i.1 = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)] at hval; wr_omega
        · have : i.1 + B_out.k - 1 = (i.1 - 1) + B_out.k := by wr_omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hval; wr_omega
      have hiPrev_next : (⟨(iPrev.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩ : Fin B_out.k) = i := by
        apply Fin.ext; dsimp only [iPrev]
        have hk := B_out.hk; have hi2 := i.2
        by_cases h0 : i.1 = 0
        · have h1 : (i.1 + B_out.k - 1) % B_out.k = B_out.k - 1 := by
            rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by wr_omega)
          rw [h1, show B_out.k - 1 + 1 = B_out.k by wr_omega, Nat.mod_self, h0]
        · have h1 : (i.1 + B_out.k - 1) % B_out.k = i.1 - 1 := by
            rw [show i.1 + B_out.k - 1 = (i.1 - 1) + B_out.k by wr_omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by wr_omega)
          rw [h1, show i.1 - 1 + 1 = i.1 by wr_omega, Nat.mod_eq_of_lt hi2]
      have heFin_ne : eFin i ≠ eFin iPrev := by
        intro h
        have heq := D.eEquiv.symm.injective h
        have hcap := congrArg (fun c : Γ₁.E => closure c.1 ∩ Γ₁.V) heq
        rw [he_out_ends i, he_out_ends iPrev, hiPrev_next] at hcap
        have hmem : (v_out iPrev).1 ∈ ({(v_out i).1,
            (v_out ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩).1} : Set _) :=
          hcap.symm ▸ mem_insert _ _
        rcases hmem with h1 | h2
        · exact hi_ne_prev (B_out.hv_inj (toSph_injective h1)).symm
        · have hidx := congrArg Fin.val (B_out.hv_inj (toSph_injective h2))
          dsimp only [iPrev] at hidx
          have hk := B_out.hk; have hi2 := i.2
          by_cases h0 : i.1 = 0
          · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)] at hidx; wr_omega
          · have : i.1 + B_out.k - 1 = (i.1 - 1) + B_out.k := by wr_omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hidx
            by_cases h1' : i.1 + 1 < B_out.k
            · rw [Nat.mod_eq_of_lt h1'] at hidx; wr_omega
            · rw [show i.1 + 1 = B_out.k by wr_omega, Nat.mod_self] at hidx; wr_omega
      -- Find a dart `d₁` of `eFin i` at `v_idx` and a dart `d₂` of `eFin iPrev` at `v_idx`
      have hex_dart_at : ∀ t : Fin B_out.k, (v_out i).1 ∈ closure (e_out t).1 ∩ Γ₁.V →
          ∃ b : Bool, D.SR.vert (eFin t, b) = v_idx := by
        intro t ht
        have hends := D.edge_ends (eFin t)
        simp only [eFin, Equiv.apply_symm_apply] at hends
        rw [hends] at ht
        rcases ht with h0 | h1
        · exact ⟨false, D.vEquiv.injective (Subtype.ext (h0.symm.trans (by simp [v_idx, hi])))⟩
        · exact ⟨true, D.vEquiv.injective (Subtype.ext (h1.symm.trans (by simp [v_idx, hi])))⟩
      obtain ⟨b1, hb1⟩ := hex_dart_at i (by rw [he_out_ends i]; exact mem_insert _ _)
      obtain ⟨b2, hb2⟩ := hex_dart_at iPrev (by rw [he_out_ends iPrev, hiPrev_next]; exact mem_insert_of_mem _ rfl)
      let z1 : Fin M.F := D.SR.toMapEquiv.symm ((eFin i, b1), false)
      let z2 : Fin M.F := D.SR.toMapEquiv.symm ((eFin iPrev, b2), false)
      have hz1_lab : M.lab z1 = some u := by
        change lab (D.SR.vert (D.SR.toMapEquiv z1).1) = some u
        simp [z1, hb1, hv_lab]
      have hz2_lab : M.lab z2 = some u := by
        change lab (D.SR.vert (D.SR.toMapEquiv z2).1) = some u
        simp [z2, hb2, hv_lab]
      -- Can BOTH `z1` and `z2` be in `f_out`? NO! Because `f_out` visits `v_out i` only once!
      by_cases h1 : M.SameFace f_out z1
      · refine ⟨z2, hz2_lab, fun h2 => ?_⟩
        -- Both `z1` and `z2` are `(·, false)` flags in `f_out`, which forces `z1 = z2`.
        have hM_cl : D.SR.toMap.IsClosed := SignedRotation.toMap_isClosed D.isValid D.isConnected
        have hsnd_step : ∀ w : Fin D.SR.toMap.F,
            (D.SR.toMapEquiv (D.SR.toMap.faceStep w)).2 = (D.SR.toMapEquiv w).2 := by
          intro w; unfold Map.faceStep
          rw [SignedRotation.toMapEquiv_t1, SignedRotation.toMapEquiv_t0]; simp [D.allPos]
        have hsnd_iter : ∀ n w,
            (D.SR.toMapEquiv (D.SR.toMap.faceStep^[n] w)).2 = (D.SR.toMapEquiv w).2 := by
          intro n w; induction n with
          | zero => rfl
          | succ n ih => rw [Function.iterate_succ_apply', hsnd_step, ih]
        have hsnd_t0 : ∀ w : Fin D.SR.toMap.F,
            (D.SR.toMapEquiv (D.SR.toMap.t0 w)).2 = !(D.SR.toMapEquiv w).2 := by
          intro w; rw [SignedRotation.toMapEquiv_t0]; simp [D.allPos]
        have hper : ∀ w : Fin D.SR.toMap.F, D.SR.toMap.faceLength w = B_out.k →
            ∀ n, D.SR.toMap.faceStep^[n] w = D.SR.toMap.faceStep^[n % B_out.k] w := by
          intro w hlw n
          have hp : D.SR.toMap.faceStep^[B_out.k] w = w := by
            rw [← hlw]; exact Map.faceStep_iterate_faceLength D.SR.toMap w
          have hmul : ∀ q, D.SR.toMap.faceStep^[B_out.k * q] w = w := by
            intro q; induction q with
            | zero => rfl
            | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hp]
          conv_lhs => rw [← Nat.div_add_mod n B_out.k, add_comm]
          rw [Function.iterate_add_apply, hmul]
        -- Since `z1` and `z2` BOTH have `.2 = false`, they lie in the SAME `SameFaceOrbit`!
        have hz12 : M.SameFace z1 z2 := h1.symm.trans h2
        have horb12 : D.SR.toMap.SameFaceOrbit z1 z2 := by
          rcases (hM_cl.sameFace_iff_orbits (x := z1) (y := z2)).mp hz12 with h | ⟨n, hn⟩
          · exact h
          · exfalso
            have h' := congrArg (fun w => (D.SR.toMapEquiv w).2) hn
            rw [hsnd_iter, hsnd_t0] at h'
            simp [z2] at h'
        -- `f_out`'s orbit visits `B_out.k` distinct vertices (`v_out 0, …, v_out (k-1)`).
        have hv_inj_trace : ∀ t₁ t₂ : Fin B_out.k,
            D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.faceStep^[t₁.1] f_out)).1 =
            D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.faceStep^[t₂.1] f_out)).1 → t₁ = t₂ := by
          intro t₁ t₂ heq
          have h1' := congrArg D.vEquiv heq
          rcases htrace_out with hfwd | hbwd
          · rw [hfwd t₁, hfwd t₂] at h1'
            exact B_out.hv_inj (toSph_injective (congrArg Subtype.val h1'))
          · rw [hbwd t₁, hbwd t₂] at h1'
            have h2' := congrArg Fin.val (B_out.hv_inj (toSph_injective (congrArg Subtype.val h1')))
            dsimp only at h2'; have := t₁.2; have := t₂.2
            exact Fin.ext (by wr_omega)
        rcases (hM_cl.sameFace_iff_orbits (x := f_out) (y := z1)).mp h1 with ⟨n1, hn1⟩ | ⟨n1, hn1⟩
        · obtain ⟨n2, hn2⟩ := D.SR.toMap.sameFaceOrbit_trans ⟨n1, hn1⟩ horb12
          let t1 : Fin B_out.k := ⟨n1 % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩
          let t2 : Fin B_out.k := ⟨n2 % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩
          have ht1 : D.SR.toMap.faceStep^[t1.1] f_out = z1 := (hper f_out hfl_out n1).symm.trans hn1
          have ht2 : D.SR.toMap.faceStep^[t2.1] f_out = z2 := (hper f_out hfl_out n2).symm.trans hn2
          have ht12 : t1 = t2 := hv_inj_trace t1 t2 (by rw [ht1, ht2]; simp [z1, z2, hb1, hb2])
          have hz_eq : z1 = z2 := by rw [← ht1, ← ht2, ht12]
          have heq_e := congrArg (fun w => (D.SR.toMapEquiv w).1.1) hz_eq
          simp [z1, z2] at heq_e
          exact heFin_ne heq_e
        · -- `z1` and `z2` are in `SameFaceOrbit (t0 f_out)`
          have ht1_conj : ∀ m : ℕ, ∀ w : Fin D.SR.toMap.F,
              D.SR.toMap.faceStep^[m] (D.SR.toMap.t1 (D.SR.toMap.faceStep^[m] (D.SR.toMap.t0 w))) =
                D.SR.toMap.t1 (D.SR.toMap.t0 w) := by
            intro m
            induction m with
            | zero => intro w; rfl
            | succ m ih =>
              intro w
              have hswap : ∀ u : Fin D.SR.toMap.F,
                  D.SR.toMap.faceStep (D.SR.toMap.t1 (D.SR.toMap.faceStep u)) = D.SR.toMap.t1 u := by
                intro u; unfold Map.faceStep
                rw [(hM_cl.2.1 _).2.1, (hM_cl.2.1 _).1]
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hswap, ih w]
          obtain ⟨n2, hn2⟩ := D.SR.toMap.sameFaceOrbit_trans ⟨n1, hn1⟩ horb12
          -- From `ht1_conj`: `t1 (faceStep^[m] (t0 f_out)) = faceStep^[(B_out.k + 1 - m % B_out.k) % B_out.k] f_out`.
          have ht1_eq : ∀ m : ℕ, D.SR.toMap.t1 (D.SR.toMap.faceStep^[m] (D.SR.toMap.t0 f_out)) =
              D.SR.toMap.faceStep^[(B_out.k + 1 - m % B_out.k) % B_out.k] f_out := by
            intro m
            let r := m % B_out.k
            have hr_lt : r < B_out.k := Nat.mod_lt _ (by have := B_out.hk; wr_omega)
            have hfl0 : D.SR.toMap.faceLength (D.SR.toMap.t0 f_out) = B_out.k := by
              have h := hM_cl.faceLength_eq_of_sameFace (D.SR.toMap.sameFace_t0 f_out)
              wr_omega
            have hm_eq : D.SR.toMap.faceStep^[m] (D.SR.toMap.t0 f_out) =
                D.SR.toMap.faceStep^[r] (D.SR.toMap.t0 f_out) := hper _ hfl0 m
            rw [hm_eq]
            have hc := ht1_conj r f_out
            have hstep_inj : Function.Injective D.SR.toMap.faceStep := by
              intro a b h; unfold Map.faceStep at h
              have h1' := congrArg D.SR.toMap.t1 h
              rw [(hM_cl.2.1 _).2.1, (hM_cl.2.1 _).2.1] at h1'
              have h2' := congrArg D.SR.toMap.t0 h1'
              rwa [(hM_cl.2.1 _).1, (hM_cl.2.1 _).1] at h2'
            apply hstep_inj.iterate r
            rw [hc, ← Function.iterate_add_apply, hper f_out hfl_out]
            have hmod : (r + (B_out.k + 1 - r) % B_out.k) % B_out.k = 1 := by
              rw [Nat.add_mod_mod]
              have hsum : r + (B_out.k + 1 - r) = 1 + B_out.k := by wr_omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := B_out.hk; wr_omega)]
            rw [hmod]; rfl
          let t1 : Fin B_out.k := ⟨(B_out.k + 1 - n1 % B_out.k) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩
          let t2 : Fin B_out.k := ⟨(B_out.k + 1 - n2 % B_out.k) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩
          have ht1 : D.SR.toMap.faceStep^[t1.1] f_out = D.SR.toMap.t1 z1 := by
            rw [← hn1]; exact (ht1_eq n1).symm
          have ht2 : D.SR.toMap.faceStep^[t2.1] f_out = D.SR.toMap.t1 z2 := by
            rw [← hn2]; exact (ht1_eq n2).symm
          have hv_t1 : ∀ w : Fin D.SR.toMap.F,
              D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.t1 w)).1 = D.SR.vert (D.SR.toMapEquiv w).1 := by
            intro w; rw [SignedRotation.toMapEquiv_t1]; dsimp only
            split_ifs
            · exact D.isValid.1 _
            · have h := D.isValid.1 (D.SR.rot.symm (D.SR.toMapEquiv w).1)
              rw [Equiv.apply_symm_apply] at h; exact h.symm
          have ht12 : t1 = t2 := hv_inj_trace t1 t2 (by
            rw [ht1, ht2, hv_t1, hv_t1]; simp [hb1, hb2])
          have hz_eq : D.SR.toMap.t1 z1 = D.SR.toMap.t1 z2 := by rw [← ht1, ← ht2, ht12]
          have hz_eq' : z1 = z2 := by
            have := congrArg D.SR.toMap.t1 hz_eq
            rwa [(hM_cl.2.1 _).2.1, (hM_cl.2.1 _).2.1] at this
          have heq_e := congrArg (fun w => (D.SR.toMapEquiv w).1.1) hz_eq'
          simp [z1, z2] at heq_e
          exact heFin_ne heq_e
      · exact ⟨z1, hz1_lab, h1⟩
    · -- `u` is NOT on `C_out`: EVERY flag at `v_idx` is off `f_out`!
      obtain ⟨d, hd⟩ := D.isValid.2.1 v_idx
      let z : Fin M.F := D.SR.toMapEquiv.symm (d, false)
      refine ⟨z, by change lab (D.SR.vert (D.SR.toMapEquiv z).1) = some u; simp [z, hd, hv_lab], ?_⟩
      intro hsf
      -- Since `z` is in `f_out`, its edge `d.1` lies in `closure r_out`, hence is `e_out i` for some `i`, so `v_idx` is on `C_out`!
      have hcl_r : (D.eEquiv d.1).1 ⊆ closure r_out := by
        have h1 := (D.edge_subset_closure_iff (D.fEquiv.symm ⟨r_out, hro_R⟩) d.1).mpr
        have h2 : (D.eEquiv d.1).1 ⊆ closure (D.fEquiv (D.fEquiv.symm ⟨r_out, hro_R⟩)).1 := by
          apply h1
          cases hd2 : d.2
          · left
            have : (d.1, false) = d := Prod.ext rfl hd2.symm
            rw [this]; exact hsf.symm.trans hf_out
          · right
            have : (d.1, true) = d := Prod.ext rfl hd2.symm
            rw [this]; exact hsf.symm.trans hf_out
        simpa using h2
      obtain ⟨i, hi⟩ := (hro_edges (D.eEquiv d.1)).mp hcl_r
      have hends := D.edge_ends d.1
      rw [← hi, he_out_ends i] at hends
      have hmem : (D.vEquiv v_idx).1 ∈ ({(v_out i).1,
          (v_out ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩).1} : Set _) := by
        rw [hends, ← hd]
        rcases d with ⟨ed, b⟩
        cases b
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ rfl
      have hveq : (D.vEquiv v_idx).1 = toSph (vertexPt P.Γ u) := by simp [v_idx]
      rw [hveq] at hmem
      rcases hmem with h1 | h2
      · exact hu_on ⟨i, h1.symm⟩
      · exact hu_on ⟨_, h2.symm⟩
  choose φ hφ_lab hφ_off using fun u : Fin S'.graph.n => hex_phi u.1 u.2
  let φ' : ℕ → Fin M.F := fun u => if h : u < S'.graph.n then φ ⟨u, h⟩ else f_out
  -- For each edge `j : Fin S'.graph.m`, build `ψ' j` from the `P.Γ` edge in `Γ₁` (off `f_out`!)
  have hex_psi : ∀ j : Fin S'.graph.m, ∃ z : Fin M.F,
      M.SameVertex z (φ' (S'.graph.edge j).1) ∧
      M.SameVertex (M.t0 z) (φ' (S'.graph.edge j).2) ∧
      ¬ M.SameFace f_out z := by
    intro j
    have hjN : j.1 ∈ E(N.G) := j.2
    let e_c := (P.Γ.iso.edgeEquiv ⟨j.1, hjN⟩).1
    have he_c : e_c ∈ P.Γ.drawing.E := (P.Γ.iso.edgeEquiv ⟨j.1, hjN⟩).2
    let e_s : Set (OnePoint EuclideanPlane) := toSph '' closure e_c
    have he_s : e_s ∈ E_sph := ⟨closure e_c, Or.inl ⟨e_c, he_c, rfl⟩, rfl⟩
    let e_Γ : Γ₁.E := ⟨e_s \ V_sph, by
      change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
      exact ⟨e_s, he_s, rfl⟩⟩
    let ed : Fin D.SR.m := D.eEquiv.symm e_Γ
    have hlinkN : N.G.IsLink j.1 (S'.graph.edge j).1 (S'.graph.edge j).2 := ⟨j.2, Or.inl ⟨rfl, rfl⟩⟩
    have hlinkD := (P.Γ.iso.isLink_iff ⟨j.1, hjN⟩ ⟨_, hlinkN.left_mem⟩ ⟨_, hlinkN.right_mem⟩).mp hlinkN
    have hcapD : closure e_c ∩ P.Γ.drawing.V =
        {vertexPt P.Γ (S'.graph.edge j).1, vertexPt P.Γ (S'.graph.edge j).2} := by
      simpa [e_c, vertexEquiv_eq_vertexPt] using hlinkD.2.2.2
    have hcap_pl : closure e_c ∩ V_pl =
        {vertexPt P.Γ (S'.graph.edge j).1, vertexPt P.Γ (S'.graph.edge j).2} := by
      ext x; constructor
      · rintro ⟨hxcl, hxV | ⟨i, rfl⟩⟩
        · exact hcapD ▸ ⟨hxcl, hxV⟩
        · obtain ⟨w, hw, hEq⟩ := hU_out_pts _ ⟨hcl_sub_U e_c he_c hxcl, B_out.hv_mem i⟩
          exact hcapD ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar_subset hw)⟩
      · intro hx; have h' := hcapD.symm ▸ hx; exact ⟨h'.1, Or.inl h'.2⟩
    have hends := D.edge_ends ed
    simp only [ed, Equiv.apply_symm_apply, e_Γ] at hends
    have hcap_s : closure (e_s \ V_sph) ∩ Γ₁.V =
        {toSph (vertexPt P.Γ (S'.graph.edge j).1), toSph (vertexPt P.Γ (S'.graph.edge j).2)} := by
      change closure (e_s \ V_sph) ∩ V_sph = _
      rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_s, ← image_inter toSph_injective,
        hcap_pl, image_pair]
    have hset := hends.symm.trans hcap_s
    have hne_pair : (S'.graph.edge j).1 ≠ (S'.graph.edge j).2 :=
      hsimp.2.1 (S'.graph.edge j) (List.getElem_mem j.2)
    have hpt_ne : toSph (vertexPt P.Γ (S'.graph.edge j).1) ≠
        toSph (vertexPt P.Γ (S'.graph.edge j).2) := fun h =>
      hne_pair (vertexPt_injOn P.Γ hlinkN.left_mem hlinkN.right_mem (toSph_injective h))
    -- Pick `b : Bool` so `(ed, b)` starts at `(S'.graph.edge j).1` and `(ed, !b)` starts at `(S'.graph.edge j).2`
    have hb_ex : ∃ b : Bool,
        (D.vEquiv (D.SR.vert (ed, b))).1 = toSph (vertexPt P.Γ (S'.graph.edge j).1) ∧
        (D.vEquiv (D.SR.vert (ed, !b))).1 = toSph (vertexPt P.Γ (S'.graph.edge j).2) := by
      have h0 : (D.vEquiv (D.SR.vert (ed, false))).1 ∈
          ({toSph (vertexPt P.Γ (S'.graph.edge j).1), toSph (vertexPt P.Γ (S'.graph.edge j).2)} : Set _) :=
        hset ▸ mem_insert _ _
      have h1 : (D.vEquiv (D.SR.vert (ed, true))).1 ∈
          ({toSph (vertexPt P.Γ (S'.graph.edge j).1), toSph (vertexPt P.Γ (S'.graph.edge j).2)} : Set _) :=
        hset ▸ mem_insert_of_mem _ rfl
      have hp1 : toSph (vertexPt P.Γ (S'.graph.edge j).1) ∈
          ({(D.vEquiv (D.SR.vert (ed, false))).1, (D.vEquiv (D.SR.vert (ed, true))).1} : Set _) :=
        hset.symm ▸ mem_insert _ _
      have hp2 : toSph (vertexPt P.Γ (S'.graph.edge j).2) ∈
          ({(D.vEquiv (D.SR.vert (ed, false))).1, (D.vEquiv (D.SR.vert (ed, true))).1} : Set _) :=
        hset.symm ▸ mem_insert_of_mem _ rfl
      rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b
      · exfalso; rcases hp2 with h | h
        · exact hpt_ne (h.trans h0a).symm
        · exact hpt_ne (h.trans h1a).symm
      · exact ⟨false, h0a, h1b⟩
      · exact ⟨true, h1a, h0b⟩
      · exfalso; rcases hp1 with h | h
        · exact hpt_ne (h.trans h0b)
        · exact hpt_ne (h.trans h1b)
    obtain ⟨b, hb0, hb1⟩ := hb_ex
    let z : Fin M.F := D.SR.toMapEquiv.symm ((ed, b), false)
    have hlt1 : (S'.graph.edge j).1 < S'.graph.n := (hS'.1 _ (List.getElem_mem j.2)).1
    have hlt2 : (S'.graph.edge j).2 < S'.graph.n := (hS'.1 _ (List.getElem_mem j.2)).2
    have hz_lab : M.lab z = some (S'.graph.edge j).1 := by
      change lab (D.SR.vert (D.SR.toMapEquiv z).1) = some (S'.graph.edge j).1
      simp only [z, Equiv.apply_symm_apply]
      exact hlab_eq _ _ hlinkN.left_mem hb0
    have htz_lab : M.lab (M.t0 z) = some (S'.graph.edge j).2 := by
      change lab (D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.t0 z)).1) = some (S'.graph.edge j).2
      rw [SignedRotation.toMapEquiv_t0]
      simp only [Equiv.apply_symm_apply]
      exact hlab_eq _ _ hlinkN.right_mem hb1
    have hz_off : ¬ M.SameFace f_out z := by
      intro hsf
      have hcl_r : e_Γ.1 ⊆ closure r_out := by
        have h1 := (D.edge_subset_closure_iff (D.fEquiv.symm ⟨r_out, hro_R⟩) ed).mpr
        have h2 : (D.eEquiv ed).1 ⊆ closure (D.fEquiv (D.fEquiv.symm ⟨r_out, hro_R⟩)).1 := by
          apply h1
          cases b
          · exact Or.inl (hsf.symm.trans hf_out)
          · exact Or.inr (hsf.symm.trans hf_out)
        simpa [ed] using h2
      obtain ⟨i, hi⟩ := (hro_edges e_Γ).mp hcl_r
      -- `e_out i = e_Γ` implies `B_out.e i = closure e_c`, impossible since `B_out.e i ⊆ subBd P.Δ` while `e_c ∩ subBd P.Δ = ∅`!
      have heq_cl : toSph '' B_out.e i = e_s := by
        have h1 := GraphMinor.GM19.IsGraphD.closure_diff hG_sph ⟨B_out.e i, Or.inr ⟨i, rfl⟩, rfl⟩
        have h2 := GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_s
        dsimp only at h1 h2
        rw [← h1, ← h2]
        exact congrArg closure (congrArg Subtype.val hi)
      have heq_pl : B_out.e i = closure e_c := toSph_injective.image_injective heq_cl
      obtain ⟨y, hy⟩ := he_c.1
      have hy_cl : y ∈ closure e_c := subset_closure hy
      have hy_bd : y ∈ subBd P.Δ := B_out.he_sub i (heq_pl.symm ▸ hy_cl)
      have hy_U : y ∈ P.Γ.drawing.U := (he_c.2.1 hy).1
      obtain ⟨w, hw, rfl⟩ := hU_out_pts y ⟨hy_U, hy_bd⟩
      exact (he_c.2.1 hy).2 (hPt_mem_V w (N.bar_subset hw))
    refine ⟨z, hM_valid.1.2.2 z (φ' (S'.graph.edge j).1) (S'.graph.edge j).1 hz_lab
        (by simp [φ', hlt1, hφ_lab]),
      hM_valid.1.2.2 (M.t0 z) (φ' (S'.graph.edge j).2) (S'.graph.edge j).2 htz_lab
        (by simp [φ', hlt2, hφ_lab]),
      hz_off⟩
  choose ψ' hψ'_1 hψ'_2 hψ'_off using hex_psi
  refine ⟨M, f_out, hM_valid, D.eulerChar, hout, φ', ψ',
    fun u hu => by simp only [φ', hu, ↓reduceDIte]; exact ⟨hφ_lab ⟨u, hu⟩, hφ_off ⟨u, hu⟩⟩,
    fun j => ⟨hψ'_1 j, hψ'_2 j, hψ'_off j⟩⟩

/-- **Hard direction of Claim 8.B (`TwoPathsStatement`):** every valid internally four-connected
society with no proper cross embeds in a disk in its specified order. -/
private theorem embedsInDisk_of_no_proper_cross {S : Society} (hS : S.IsValid)
    (h4c : S.IsInternallyFourConnected) (hnocross : ¬ S.HasProperCross) :
    S.EmbedsInDisk := by
  classical
  have hnocross' : ¬ S.HasCross := fun h => hnocross ((S.hasProperCross_iff_hasCross hS).mpr h)
  -- Step 1: Pass to the pure simple shadow `S'`
  let S' : Society := ⟨pureSimpleShadow S.graph, S.sites⟩
  have hS'_simp : S'.graph.IsSimple := pureSimpleShadow_isSimple S.graph
  have hS'_valid : S'.IsValid := ⟨hS'_simp.1, hS.2.1, hS.2.2⟩
  have hS'_4c : S'.IsInternallyFourConnected := by
    refine ⟨h4c.1, fun A D hAD hΩA hDA hord => ?_⟩
    have hAD_S : S.graph.IsSeparation A D :=
      ⟨hAD.1, fun u hu v hv hadj => hAD.2 u hu v hv ((pureSimpleShadow_adj_iff S.graph hS.1 u v).mpr hadj)⟩
    have hres := h4c.2 A D hAD_S hΩA hDA hord
    exact ⟨hres.1, lt_of_le_of_lt (pureSimpleShadow_inducedEdgeCount_le S.graph D) hres.2⟩
  have hS'_nocross : ¬ S'.HasCross := by
    rintro ⟨P₁, P₂, hP₁, hP₂, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcr⟩
    obtain ⟨Q₁, hQ₁v, hQ₁⟩ := pureSimpleShadow_lift_path hP₁
    obtain ⟨Q₂, hQ₂v, hQ₂⟩ := pureSimpleShadow_lift_path hP₂
    have hQ₁f : Q₁.first = P₁.first := by simp [Path.first, hQ₁v]
    have hQ₁l : Q₁.last = P₁.last := by simp [Path.last, hQ₁v]
    have hQ₂f : Q₂.first = P₂.first := by simp [Path.first, hQ₂v]
    have hQ₂l : Q₂.last = P₂.last := by simp [Path.last, hQ₂v]
    exact hnocross' ⟨Q₁, Q₂, hQ₁, hQ₂, fun v hv1 hv2 => hdisj v (hQ₁v ▸ hv1) (hQ₂v ▸ hv2),
      hQ₁f ▸ hQ₁l ▸ hne1, hQ₂f ▸ hQ₂l ▸ hne2,
      hQ₁f ▸ hf1, hQ₁l ▸ hl1, hQ₂f ▸ hf2, hQ₂l ▸ hl2,
      hQ₁f ▸ hQ₁l ▸ hQ₂f ▸ hQ₂l ▸ hcr⟩
  -- Step 2: Obtain a rural society via `GM09.theorem_2_4` and build the initial sphere `BaseMap`
  have hS'_rural : (S'.toGMSociety hS'_valid).IsRuralSociety :=
    isRuralSociety_of_internallyFourConnected hS'_valid hS'_4c hS'_nocross
  have hS'_conn3 : (S'.toGMSociety hS'_valid).IsKConnected 3 := by
    intro k' hk' G₁ G₂ ⟨hsep, hord, hneV⟩
    obtain ⟨A, D, hAD, hA, hD, hΩA, hcard⟩ := isSeparation_of_gm_sep hS'_valid hsep
    have hDA_ne : (D \ A).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hneV
      refine Subset.antisymm hsep.1.2.1.vertexSet_mono fun v hv => ?_
      rcases (hsep.1.2.2.1.symm ▸ hv : v ∈ V(G₁) ∪ V(G₂)) with hv1 | hv2
      · by_contra hv2
        have : v ∈ D \ A := Finset.mem_sdiff.mpr ⟨(hD v).mpr hv1, fun h => hv2 ((hA v).mp h)⟩
        rw [hemp] at this; exact Finset.notMem_empty v this
      · exact hv2
    have hres := hS'_4c.2 A D hAD hΩA hDA_ne (by wr_omega)
    wr_omega
  obtain ⟨M₀, f₀, hM₀_valid, hM₀_euler, hM₀_app, φ₀, ψ₀, hφ₀, hψ₀⟩ :=
    simple_rural_to_sphere_baseMap hS'_valid hS'_simp hS'_conn3 hS'_rural
  -- Step 3: Inductively add all `k ≤ S.graph.m` original edges of `S.graph` (loops via `addLoop`,
  -- non-loops via `addEdge` alongside their shadow edge in `ψ₀`), keeping `f_out` untouched!
  have hind : ∀ (k : ℕ) (_hk : k ≤ S.graph.m),
      ∃ (M : BaseMap) (f_out : Fin M.F),
        M.IsValid ∧ M.eulerChar = 2 ∧ M.AppearsAround f_out S.sites ∧
        ∃ (φ : ℕ → Fin M.F) (ψ_s : Fin S'.graph.m → Fin M.F) (ψ : Fin k → Fin M.F),
          (∀ u < S.graph.n, M.lab (φ u) = some u ∧ ¬ M.SameFace f_out (φ u)) ∧
          (∀ e : Fin S'.graph.m,
            M.SameVertex (ψ_s e) (φ (S'.graph.edge e).1) ∧
            M.SameVertex (M.t0 (ψ_s e)) (φ (S'.graph.edge e).2) ∧
            ¬ M.SameFace f_out (ψ_s e)) ∧
          (∀ i j : Fin k, M.SameEdge (ψ i) (ψ j) → i = j) ∧
          (∀ i : Fin k,
            M.SameVertex (ψ i) (φ (S.graph.edge ⟨i.1, by wr_omega⟩).1) ∧
            M.SameVertex (M.t0 (ψ i)) (φ (S.graph.edge ⟨i.1, by wr_omega⟩).2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨M₀, f₀, hM₀_valid, hM₀_euler, hM₀_app, φ₀, ψ₀, Fin.elim0,
        hφ₀, hψ₀, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨M, f_out, hMv, hMe, happ, φ, ψ_s, ψ, hφ, hψs, hψ_inj, hψ_ends⟩ := ih (by wr_omega)
      let e_cur := S.graph.edge ⟨k, hk⟩
      have hlt1 : e_cur.1 < S.graph.n := (hS.1 e_cur (List.getElem_mem hk)).1
      have hlt2 : e_cur.2 < S.graph.n := (hS.1 e_cur (List.getElem_mem hk)).2
      by_cases hloop : e_cur.1 = e_cur.2
      · -- Add loop at `φ e_cur.1` (which is off `f_out`)!
        let x := φ e_cur.1
        have hx_off : ¬ M.SameFace x f_out := fun h => (hφ e_cur.1 hlt1).2 h.symm
        let M' := M.addLoop x
        have hM'v : M'.IsValid := BaseMap.addLoop_isValid hMv
        have hM'e : M'.eulerChar = 2 := by
          change (M.toMap.addLoop x).eulerChar = 2
          rw [Map.eulerChar_addLoop hMv.isClosed x, hMe]
        have hM'app : M'.AppearsAround (M.toMap.oldFlag f_out) S.sites :=
          BaseMap.addLoop_appearsAround_untouched hMv.isClosed hx_off happ
        let φ' : ℕ → Fin M'.F := fun u => M.toMap.oldFlag (φ u)
        let ψ_s' : Fin S'.graph.m → Fin M'.F := fun e => M.toMap.oldFlag (ψ_s e)
        let ψ' : Fin (k + 1) → Fin M'.F := fun i =>
          if h : i.1 < k then M.toMap.oldFlag (ψ ⟨i.1, h⟩) else M.toMap.newFlag0
        refine ⟨M', M.toMap.oldFlag f_out, hM'v, hM'e, hM'app, φ', ψ_s', ψ', ?_, ?_, ?_, ?_⟩
        · intro u hu
          refine ⟨by simp [M', φ', Map.oldFlag, (φ u).2, (hφ u hu).1], ?_⟩
          change ¬ (M.toMap.addLoop x).SameFace (M.toMap.oldFlag f_out) (M.toMap.oldFlag (φ u))
          rw [sameFace_addLoop_untouched hMv.isClosed hx_off]
          exact (hφ u hu).2
        · intro e
          refine ⟨(Map.sameVertex_addLoop_old_iff hMv.isClosed x).mpr (hψs e).1, ?_, ?_⟩
          · change (M.toMap.addLoop x).SameVertex (M.toMap.extT0 (M.toMap.oldFlag (ψ_s e))) _
            rw [Map.extT0_old]
            exact (Map.sameVertex_addLoop_old_iff hMv.isClosed x).mpr (hψs e).2.1
          · change ¬ (M.toMap.addLoop x).SameFace (M.toMap.oldFlag f_out) (M.toMap.oldFlag (ψ_s e))
            rw [sameFace_addLoop_untouched hMv.isClosed hx_off]
            exact (hψs e).2.2
        · intro i j hse
          dsimp only [ψ'] at hse
          split_ifs at hse with hi hj hj
          · have h1 := sameEdge_ext_old_iff.mp hse
            have hval : i.1 = j.1 := congrArg (Fin.val : Fin k → ℕ) (hψ_inj ⟨i.1, hi⟩ ⟨j.1, hj⟩ h1)
            exact Fin.ext hval
          · exact (not_sameEdge_ext_new0_old (ψ ⟨i.1, hi⟩) hse.symm).elim
          · exact (not_sameEdge_ext_new0_old (ψ ⟨j.1, hj⟩) hse).elim
          · exact Fin.ext (by wr_omega)
        · intro i
          dsimp only [ψ']
          split_ifs with hi
          · refine ⟨(Map.sameVertex_addLoop_old_iff hMv.isClosed x).mpr (hψ_ends ⟨i.1, hi⟩).1, ?_⟩
            change (M.toMap.addLoop x).SameVertex (M.toMap.extT0 (M.toMap.oldFlag (ψ ⟨i.1, hi⟩))) _
            rw [Map.extT0_old]
            exact (Map.sameVertex_addLoop_old_iff hMv.isClosed x).mpr (hψ_ends ⟨i.1, hi⟩).2
          · have hik : i.1 = k := by wr_omega
            have he_eq : S.graph.edge ⟨i.1, by wr_omega⟩ = e_cur := by
              congr 1; exact Fin.ext hik
            rw [he_eq]
            have hnew0_v : M'.SameVertex M.toMap.newFlag0 (M.toMap.oldFlag x) := by
              have ht1 : M'.t1 M.toMap.newFlag0 = M.toMap.oldFlag x := by
                simp [M', BaseMap.addLoop, Map.addLoop, Map.newFlag0, Map.oldFlag]
              rw [← ht1]; exact M'.toMap.sameVertex_t1 M.toMap.newFlag0
            have hnew1_v : M'.SameVertex (M'.t0 M.toMap.newFlag0) (M.toMap.oldFlag x) := by
              have ht0 : M'.t0 M.toMap.newFlag0 = M.toMap.newFlag1 := M.toMap.extT0_new0
              have ht1 : M'.t1 M.toMap.newFlag1 = M.toMap.oldFlag (M.t1 x) := by
                simp [M', BaseMap.addLoop, Map.addLoop, Map.newFlag1, Map.oldFlag]
              rw [ht0]
              exact (M'.toMap.sameVertex_t1 M.toMap.newFlag1).trans
                (ht1 ▸ (Map.sameVertex_addLoop_old_iff hMv.isClosed x).mpr (M.toMap.sameVertex_t1 x).symm)
            exact ⟨hnew0_v, by rw [← hloop]; exact hnew1_v⟩
      · -- Non-loop edge `e_cur`: locate its shadow edge `e_sh` in `S'` and call `BaseMap.addEdge`!
        have hadj : S.graph.adj.Adj e_cur.1 e_cur.2 :=
          ⟨hloop, e_cur, List.getElem_mem hk, Or.inl ⟨rfl, rfl⟩⟩
        have hadj' : S'.graph.adj.Adj e_cur.1 e_cur.2 :=
          (pureSimpleShadow_adj_iff S.graph hS.1 _ _).mpr hadj
        obtain ⟨_, e_p, he_p, hjoin_p⟩ := hadj'
        obtain ⟨idx_sh, hidx_sh, he_p_eq⟩ := List.getElem_of_mem he_p
        let e_sh : Fin S'.graph.m := ⟨idx_sh, hidx_sh⟩
        have hjoin_sh : Joins (S'.graph.edge e_sh) e_cur.1 e_cur.2 := by
          change Joins (S'.graph.edges[idx_sh]'hidx_sh) e_cur.1 e_cur.2
          rwa [he_p_eq]
        -- Orient the shadow flag `z` so `z` is at `e_cur.1` and `M.t0 z` is at `e_cur.2`!
        have hz_ex : ∃ z : Fin M.F,
            M.SameVertex z (φ e_cur.1) ∧ M.SameVertex (M.t0 z) (φ e_cur.2) ∧
            ¬ M.SameFace f_out z := by
          rcases hjoin_sh with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨ψ_s e_sh, h1 ▸ (hψs e_sh).1, h2 ▸ (hψs e_sh).2.1, (hψs e_sh).2.2⟩
          · refine ⟨M.t0 (ψ_s e_sh), h2 ▸ (hψs e_sh).2.1, ?_,
              fun h => (hψs e_sh).2.2 (h.trans (M.toMap.sameFace_t0 _).symm)⟩
            rw [(hMv.isClosed.2.1 _).1]
            exact h1 ▸ (hψs e_sh).1
        obtain ⟨z, hz1, hz2, hz_off⟩ := hz_ex
        -- Set `x := z` (at `e_cur.1`) and `y := M.faceStep z = M.t1 (M.t0 z)` (at `e_cur.2`)!
        let x : Fin M.F := z
        let y : Fin M.F := M.faceStep z
        have hxy : M.SameFaceOrbit x y := ⟨1, rfl⟩
        have hne_xy : x ≠ y := by
          intro h
          have hsv1 : M.SameVertex x (φ e_cur.1) := hz1
          have hsv2 : M.SameVertex y (φ e_cur.2) := (M.toMap.sameVertex_t1 (M.t0 z)).symm.trans hz2
          have hl1 := hMv.lab_eq_of_sameVertex hsv1
          have hl2 := hMv.lab_eq_of_sameVertex (h ▸ hsv2)
          rw [(hφ e_cur.1 hlt1).1] at hl1
          rw [(hφ e_cur.2 hlt2).1] at hl2
          exact hloop (Option.some.inj (hl1.symm.trans hl2))
        have hx_off : ¬ M.SameFace x f_out := fun h => hz_off h.symm
        let M' := M.addEdge x y
        have hM'v : M'.IsValid := BaseMap.addEdge_isValid hMv hxy hne_xy
        have hM'e : M'.eulerChar = 2 := by
          change (M.toMap.addEdge x y).eulerChar = 2
          rw [Map.eulerChar_addEdge hMv.isClosed hxy hne_xy, hMe]
        have hM'app : M'.AppearsAround (M.toMap.oldFlag f_out) S.sites :=
          BaseMap.addEdge_appearsAround_untouched hMv.isClosed hxy hx_off happ
        let φ' : ℕ → Fin M'.F := fun u => M.toMap.oldFlag (φ u)
        let ψ_s' : Fin S'.graph.m → Fin M'.F := fun e => M.toMap.oldFlag (ψ_s e)
        let ψ' : Fin (k + 1) → Fin M'.F := fun i =>
          if h : i.1 < k then M.toMap.oldFlag (ψ ⟨i.1, h⟩) else M.toMap.newFlag0
        refine ⟨M', M.toMap.oldFlag f_out, hM'v, hM'e, hM'app, φ', ψ_s', ψ', ?_, ?_, ?_, ?_⟩
        · intro u hu
          refine ⟨by simp [M', φ', Map.oldFlag, (φ u).2, (hφ u hu).1], ?_⟩
          change ¬ (M.toMap.addEdge x y).SameFace (M.toMap.oldFlag f_out) (M.toMap.oldFlag (φ u))
          rw [sameFace_addEdge_untouched hMv.isClosed hxy hne_xy hx_off]
          exact (hφ u hu).2
        · intro e
          refine ⟨(Map.sameVertex_addEdge_old_iff hMv.isClosed hxy hne_xy).mpr (hψs e).1, ?_, ?_⟩
          · change (M.toMap.addEdge x y).SameVertex (M.toMap.extT0 (M.toMap.oldFlag (ψ_s e))) _
            rw [Map.extT0_old]
            exact (Map.sameVertex_addEdge_old_iff hMv.isClosed hxy hne_xy).mpr (hψs e).2.1
          · change ¬ (M.toMap.addEdge x y).SameFace (M.toMap.oldFlag f_out) (M.toMap.oldFlag (ψ_s e))
            rw [sameFace_addEdge_untouched hMv.isClosed hxy hne_xy hx_off]
            exact (hψs e).2.2
        · intro i j hse
          dsimp only [ψ'] at hse
          split_ifs at hse with hi hj hj
          · have h1 := sameEdge_ext_old_iff.mp hse
            have hval : i.1 = j.1 := congrArg (Fin.val : Fin k → ℕ) (hψ_inj ⟨i.1, hi⟩ ⟨j.1, hj⟩ h1)
            exact Fin.ext hval
          · exact (not_sameEdge_ext_new0_old (ψ ⟨i.1, hi⟩) hse.symm).elim
          · exact (not_sameEdge_ext_new0_old (ψ ⟨j.1, hj⟩) hse).elim
          · exact Fin.ext (by wr_omega)
        · intro i
          dsimp only [ψ']
          split_ifs with hi
          · refine ⟨(Map.sameVertex_addEdge_old_iff hMv.isClosed hxy hne_xy).mpr (hψ_ends ⟨i.1, hi⟩).1, ?_⟩
            change (M.toMap.addEdge x y).SameVertex (M.toMap.extT0 (M.toMap.oldFlag (ψ ⟨i.1, hi⟩))) _
            rw [Map.extT0_old]
            exact (Map.sameVertex_addEdge_old_iff hMv.isClosed hxy hne_xy).mpr (hψ_ends ⟨i.1, hi⟩).2
          · have hik : i.1 = k := by wr_omega
            have he_eq : S.graph.edge ⟨i.1, by wr_omega⟩ = e_cur := by congr 1; exact Fin.ext hik
            rw [he_eq]
            have hnew0_v : M'.SameVertex M.toMap.newFlag0 (M.toMap.oldFlag x) := by
              have ht1 : M'.t1 M.toMap.newFlag0 = M.toMap.oldFlag x :=
                Map.addEdge_t1_new0 M.toMap x y
              rw [← ht1]; exact M'.toMap.sameVertex_t1 M.toMap.newFlag0
            have hnew1_v : M'.SameVertex (M'.t0 M.toMap.newFlag0) (M.toMap.oldFlag (M.t1 y)) := by
              have ht0 : M'.t0 M.toMap.newFlag0 = M.toMap.newFlag1 := M.toMap.extT0_new0
              have ht1 : M'.t1 M.toMap.newFlag1 = M.toMap.oldFlag (M.t1 y) :=
                Map.addEdge_t1_new1 M.toMap x y
              rw [ht0, ← ht1]; exact M'.toMap.sameVertex_t1 M.toMap.newFlag1
            have hy_v : M.SameVertex (M.t1 y) (φ e_cur.2) := by
              have hty : M.t1 y = M.t0 z := by
                dsimp only [y, Map.faceStep]; exact (hMv.isClosed.2.1 _).2.1
              rw [hty]; exact hz2
            exact ⟨hnew0_v.trans ((Map.sameVertex_addEdge_old_iff hMv.isClosed hxy hne_xy).mpr hz1),
              hnew1_v.trans ((Map.sameVertex_addEdge_old_iff hMv.isClosed hxy hne_xy).mpr hy_v)⟩
  obtain ⟨M, f_out, hMv, hMe, happ, φ, -, ψ, hφ, -, hψ_inj, hψ_ends⟩ := hind S.graph.m le_rfl
  refine ⟨M.toNodeMap, f_out, hMv.1, hMe, happ, φ, ψ, fun u hu => (hφ u hu).1,
    fun u hu v hv hsv => ?_, hψ_inj, hψ_ends⟩
  have h1 := hMv.lab_eq_of_sameVertex hsv
  rw [(hφ u hu).1, (hφ v hv).1] at h1
  exact Option.some.inj h1

end HardDirection

/-! ## Main Theorem and satisfiability witnesses -/

public section

/-- **Claim 8.B ("The disk criterion"; `[KTW, Theorem 2.1, v2]`):**
an internally four-connected valid society has no proper cross if and only if it embeds in a disk
in its specified order. -/
theorem twoPaths : TwoPathsStatement := by
  intro S hS h4c
  exact ⟨embedsInDisk_of_no_proper_cross hS h4c, fun hemb => hemb.not_hasProperCross⟩

end

end MinorDecomp
