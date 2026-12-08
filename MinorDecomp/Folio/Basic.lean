module

public import MinorDecomp.Folio.Defs
import MinorDecomp.Wram.FastArithHook

/-!
# Basic properties of rows, folios and terminal partitions

This file proves the basic facts from Section 14 ("Rooted minor models") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

* **Size bound** (`Row.card_le`, `Row.card_le_of_detail_le`):
  "A row of detail at most `d` has at most `|X| + d` vertices."
* **Joining edges and adjacency** (`RowModel.has_join_iff_adj`, `RowModel.mk_of_adj`):
  in a row model, a joining edge copy between disjoint branches exists if and only if some edge
  joins them in `G.adj`.
* **Folio and isomorphism characterizations** (`RowEquiv.hasModel_iff`, `folio_eq_iff`,
  `terminalFolio_eq_iff`, `folioVia_eq_iff`, `terminalFolioVia_eq_iff`, `folioVia_id`,
  `terminalFolioVia_id`, monotonicity).
* **Equivalence of terminal partitions and edgeless detail-zero rows** (`TerminalPartition.toRow`,
  `TerminalPartition.realizes_iff_hasModel`, `terminalPartitions_eq_iff_terminalFolio_eq`).
-/

public section

namespace MinorDecomp

/-! ## Vertex count bound -/

/-- Section 14: "A row of detail at most `d` has at most `|X| + d` vertices."
Specifically, every row `R` on names `X` satisfies `R.n ≤ X.card + R.detail`. -/
theorem Row.card_le {X : Finset ℕ} (R : Row X) : R.n ≤ X.card + R.detail := by
  let empty := Finset.univ.filter fun v : Fin R.n => R.label v = ∅
  let nonempty := Finset.univ.filter fun v : Fin R.n => R.label v ≠ ∅
  have hpart : nonempty.card + empty.card = R.n := by
    have hdisj : Disjoint nonempty empty := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [nonempty, empty, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 h2
    have hunion : nonempty ∪ empty = Finset.univ := by
      ext v
      simp only [nonempty, empty, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em' (R.label v = ∅)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hnonempty : nonempty.card ≤ X.card := by
    have h1 : nonempty.card ≤ ∑ v ∈ nonempty, (R.label v).card := by
      calc nonempty.card = ∑ _v ∈ nonempty, 1 := by simp
        _ ≤ ∑ v ∈ nonempty, (R.label v).card := by
          refine Finset.sum_le_sum fun v hv => ?_
          simp only [nonempty, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.one_le_card.2 (Finset.nonempty_iff_ne_empty.2 hv)
    have h2 : ∑ v ∈ nonempty, (R.label v).card = (nonempty.biUnion R.label).card := by
      symm
      exact Finset.card_biUnion fun u _ v _ huv => R.label_disjoint u v huv
    have h3 : (nonempty.biUnion R.label).card ≤ X.card := by
      refine Finset.card_le_card ?_
      intro x hx
      rcases Finset.mem_biUnion.1 hx with ⟨v, _, hxv⟩
      exact R.label_subset v hxv
    omega
  change R.n ≤ X.card + empty.card
  omega

/-- Section 14: a row of detail at most `d` on names `X` has at most `|X| + d`
vertices. -/
theorem Row.card_le_of_detail_le {X : Finset ℕ} (R : Row X) {d : ℕ} (hd : R.detail ≤ d) :
    R.n ≤ X.card + d :=
  le_trans R.card_le (Nat.add_le_add_left hd X.card)

/-! ## Joining edges, branches and isomorphism invariance -/

/-- Every branch of a row model is nonempty. -/
theorem RowModel.branch_nonempty {G : Graph} {X : Finset ℕ} {R : Row X}
    (M : RowModel G R) (u : Fin R.n) : (M.branch u).Nonempty := by
  rcases (M.branch_connected u).nonempty with ⟨⟨v, hv⟩⟩
  exact ⟨v, hv⟩

/-- In a row model, an edge of `R` has a joining edge copy in `G` iff there are adjacent vertices
in `G.adj` between the two branches. -/
theorem RowModel.exists_adj_join {G : Graph} {X : Finset ℕ} {R : Row X}
    (M : RowModel G R) {u v : Fin R.n} (huv : R.graph.Adj u v) :
    ∃ a ∈ M.branch u, ∃ b ∈ M.branch v, G.adj.Adj a b := by
  rcases M.has_join u v huv with ⟨j, a, ha, b, hb, hj⟩
  have hne : a ≠ b := fun h => by
    subst h
    exact Finset.disjoint_left.1 (M.branch_disjoint u v huv.ne) ha hb
  exact ⟨a, ha, b, hb, hne, G.edge j, List.getElem_mem j.2, hj⟩

/-- Construct a `RowModel` when joins are witnessed by `G.adj`. -/
def RowModel.mkOfAdj {G : Graph} {X : Finset ℕ} {R : Row X}
    (branch : Fin R.n → Finset ℕ)
    (branch_subset : ∀ u, ∀ v ∈ branch u, v < G.n)
    (branch_connected : ∀ u, G.IsConnectedSet (branch u))
    (branch_disjoint : ∀ u v, u ≠ v → Disjoint (branch u) (branch v))
    (branch_inter_names : ∀ u, branch u ∩ X = R.label u)
    (has_adj : ∀ u v, R.graph.Adj u v → ∃ a ∈ branch u, ∃ b ∈ branch v, G.adj.Adj a b) :
    RowModel G R where
  branch := branch
  branch_subset := branch_subset
  branch_connected := branch_connected
  branch_disjoint := branch_disjoint
  branch_inter_names := branch_inter_names
  has_join u v huv := by
    rcases has_adj u v huv with ⟨a, ha, b, hb, _, e, he, hj⟩
    rcases List.mem_iff_getElem.1 he with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, a, ha, b, hb, hj⟩

/-- Having a model in `G` is invariant under equivalence (isomorphism fixing names). -/
theorem RowEquiv.hasModel_iff {G : Graph} {X : Finset ℕ} {R₁ R₂ : Row X} (h : RowEquiv R₁ R₂) :
    R₁.HasModel G ↔ R₂.HasModel G :=
  let ⟨e⟩ := h; e.hasModel_iff

/-! ## Folio characterizations -/

theorem folio_eq_iff {G₁ G₂ : Graph} {X : Finset ℕ} {d : ℕ} :
    folio G₁ X d = folio G₂ X d ↔
      ∀ R : Row X, R.detail ≤ d → (R.HasModel G₁ ↔ R.HasModel G₂) := by
  constructor
  · intro h R hdet
    have hc : (⟦R⟧ : RowClass X) ∈ folio G₁ X d ↔ (⟦R⟧ : RowClass X) ∈ folio G₂ X d := by
      rw [h]
    simpa [folio, RowClass.detail, RowClass.HasModel, hdet] using hc
  · intro h
    ext c
    refine Quotient.inductionOn c fun R => ?_
    change (R.detail ≤ d ∧ R.HasModel G₁) ↔ (R.detail ≤ d ∧ R.HasModel G₂)
    exact and_congr_right fun hdet => h R hdet

theorem terminalFolio_eq_iff {G₁ G₂ : Graph} {X : Finset ℕ} :
    terminalFolio G₁ X = terminalFolio G₂ X ↔
      ∀ R : Row X, R.IsTerminalPartition → (R.HasModel G₁ ↔ R.HasModel G₂) := by
  constructor
  · intro h R htp
    have hc : (⟦R⟧ : RowClass X) ∈ terminalFolio G₁ X ↔
        (⟦R⟧ : RowClass X) ∈ terminalFolio G₂ X := by
      rw [h]
    simpa [terminalFolio, RowClass.IsTerminalPartition, RowClass.HasModel, htp] using hc
  · intro h
    ext c
    refine Quotient.inductionOn c fun R => ?_
    change (R.IsTerminalPartition ∧ R.HasModel G₁) ↔ (R.IsTerminalPartition ∧ R.HasModel G₂)
    exact and_congr_right fun htp => h R htp

/-! ## Renaming along terminal maps -/

theorem Row.map_detail {S : Finset ℕ} (R : Row S) (φ : ℕ → ℕ) (hφ : Set.InjOn φ S) :
    (R.map φ hφ).detail = R.detail := by
  unfold Row.detail Row.map
  simp only [Finset.image_eq_empty]

theorem folioVia_eq_iff {G₁ G₂ : Graph} {S : Finset ℕ}
    {φ₁ φ₂ : ℕ → ℕ} {hφ₁ : Set.InjOn φ₁ S} {hφ₂ : Set.InjOn φ₂ S} {d : ℕ} :
    folioVia G₁ S φ₁ hφ₁ d = folioVia G₂ S φ₂ hφ₂ d ↔
      ∀ R : Row S, R.detail ≤ d → ((R.map φ₁ hφ₁).HasModel G₁ ↔ (R.map φ₂ hφ₂).HasModel G₂) := by
  constructor
  · intro h R hdet
    have hc : (⟦R⟧ : RowClass S) ∈ folioVia G₁ S φ₁ hφ₁ d ↔
        (⟦R⟧ : RowClass S) ∈ folioVia G₂ S φ₂ hφ₂ d := by
      rw [h]
    simpa [folioVia, RowClass.detail, RowClass.map, RowClass.HasModel, hdet] using hc
  · intro h
    ext c
    refine Quotient.inductionOn c fun R => ?_
    change (R.detail ≤ d ∧ (R.map φ₁ hφ₁).HasModel G₁) ↔
      (R.detail ≤ d ∧ (R.map φ₂ hφ₂).HasModel G₂)
    exact and_congr_right fun hdet => h R hdet

theorem terminalFolioVia_eq_iff {G₁ G₂ : Graph} {S : Finset ℕ}
    {φ₁ φ₂ : ℕ → ℕ} {hφ₁ : Set.InjOn φ₁ S} {hφ₂ : Set.InjOn φ₂ S} :
    terminalFolioVia G₁ S φ₁ hφ₁ = terminalFolioVia G₂ S φ₂ hφ₂ ↔
      ∀ R : Row S, R.IsTerminalPartition →
        ((R.map φ₁ hφ₁).HasModel G₁ ↔ (R.map φ₂ hφ₂).HasModel G₂) := by
  constructor
  · intro h R htp
    have hc : (⟦R⟧ : RowClass S) ∈ terminalFolioVia G₁ S φ₁ hφ₁ ↔
        (⟦R⟧ : RowClass S) ∈ terminalFolioVia G₂ S φ₂ hφ₂ := by
      rw [h]
    simpa [terminalFolioVia, RowClass.IsTerminalPartition, RowClass.map, RowClass.HasModel,
      htp] using hc
  · intro h
    ext c
    refine Quotient.inductionOn c fun R => ?_
    change (R.IsTerminalPartition ∧ (R.map φ₁ hφ₁).HasModel G₁) ↔
      (R.IsTerminalPartition ∧ (R.map φ₂ hφ₂).HasModel G₂)
    exact and_congr_right fun htp => h R htp

theorem Row.map_id_hasModel_iff {G : Graph} {S : Finset ℕ} (R : Row S) :
    (R.map id (Set.injOn_id _)).HasModel G ↔ R.HasModel G := by
  constructor
  · rintro ⟨M⟩
    refine ⟨⟨M.branch, M.branch_subset, M.branch_connected, M.branch_disjoint, ?_, M.has_join⟩⟩
    intro u
    have h := M.branch_inter_names u
    simpa [Row.map] using h
  · rintro ⟨M⟩
    refine ⟨⟨M.branch, M.branch_subset, M.branch_connected, M.branch_disjoint, ?_, M.has_join⟩⟩
    intro u
    have h := M.branch_inter_names u
    simpa [Row.map] using h

theorem folioVia_id (G : Graph) (S : Finset ℕ) (d : ℕ) :
    folioVia G S id (Set.injOn_id _) d = folio G S d := by
  ext c
  refine Quotient.inductionOn c fun R => ?_
  change (R.detail ≤ d ∧ (R.map id (Set.injOn_id _)).HasModel G) ↔ (R.detail ≤ d ∧ R.HasModel G)
  exact and_congr_right fun _ => Row.map_id_hasModel_iff R

theorem terminalFolioVia_id (G : Graph) (S : Finset ℕ) :
    terminalFolioVia G S id (Set.injOn_id _) = terminalFolio G S := by
  ext c
  refine Quotient.inductionOn c fun R => ?_
  change (R.IsTerminalPartition ∧ (R.map id (Set.injOn_id _)).HasModel G) ↔
    (R.IsTerminalPartition ∧ R.HasModel G)
  exact and_congr_right fun _ => Row.map_id_hasModel_iff R

/-! ## Equivalence of `TerminalPartition` and edgeless detail-zero rows -/

/-- Convert a `TerminalPartition X` to an edgeless detail-zero `Row X` with one vertex per block
(Section 14, proof of Lemma 14.1). -/
noncomputable def TerminalPartition.toRow {X : Finset ℕ} (P : TerminalPartition X) : Row X :=
  let e : P.blocks ≃ Fin P.blocks.card := P.blocks.equivFin
  { n := P.blocks.card
    graph := ⊥
    label := fun i => (e.symm i).1
    label_subset := fun i => P.subset _ (e.symm i).2
    label_disjoint := fun i j hij =>
      P.pairwiseDisjoint (e.symm i).2 (e.symm j).2
        (fun h => hij (e.symm.injective (Subtype.ext h))) }

theorem TerminalPartition.toRow_isTerminalPartition {X : Finset ℕ} (P : TerminalPartition X) :
    P.toRow.IsTerminalPartition := by
  refine ⟨rfl, ?_⟩
  unfold Row.detail TerminalPartition.toRow
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact (P.nonempty _ (P.blocks.equivFin.symm i).2).ne_empty

theorem TerminalPartition.realizes_iff_hasModel {G : Graph} {X : Finset ℕ}
    (P : TerminalPartition X) : P.Realizes G ↔ P.toRow.HasModel G := by
  classical
  let e : P.blocks ≃ Fin P.blocks.card := P.blocks.equivFin
  constructor
  · rintro ⟨B, hsub, hconn, hdisj, hinter⟩
    refine ⟨⟨fun i => B (e.symm i).1, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i v hv; exact hsub _ (e.symm i).2 v hv
    · intro i; exact hconn _ (e.symm i).2
    · intro i j hij
      exact hdisj _ (e.symm i).2 _ (e.symm j).2
        (fun h => hij (e.symm.injective (Subtype.ext h)))
    · intro i; exact hinter _ (e.symm i).2
    · intro u v huv; exact huv.elim
  · rintro ⟨M⟩
    refine ⟨fun b => if hb : b ∈ P.blocks then M.branch (e ⟨b, hb⟩) else ∅, ?_, ?_, ?_, ?_⟩
    · intro b hb v hv
      simp only [hb, ↓reduceDIte] at hv
      exact M.branch_subset _ v hv
    · intro b hb
      simp only [hb, ↓reduceDIte]
      exact M.branch_connected _
    · intro b₁ hb₁ b₂ hb₂ hne
      simp only [hb₁, hb₂, ↓reduceDIte]
      exact M.branch_disjoint _ _ fun h => hne (congrArg Subtype.val (e.injective h))
    · intro b hb
      simp only [hb, ↓reduceDIte]
      have h := M.branch_inter_names (e ⟨b, hb⟩)
      simpa [TerminalPartition.toRow, e] using h

/-- Convert an edgeless detail-zero row on `X` to a `TerminalPartition X`. -/
def Row.toTerminalPartition {X : Finset ℕ} (R : Row X) (hR : R.IsTerminalPartition) :
    TerminalPartition X where
  blocks := Finset.univ.image R.label
  subset b hb := by
    rcases Finset.mem_image.1 hb with ⟨v, _, rfl⟩
    exact R.label_subset v
  nonempty b hb := by
    rcases Finset.mem_image.1 hb with ⟨v, _, rfl⟩
    have h0 := hR.2
    unfold Row.detail at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact Finset.nonempty_iff_ne_empty.2 (h0 (Finset.mem_univ v))
  pairwiseDisjoint := by
    intro b₁ hb₁ b₂ hb₂ hne
    rcases Finset.mem_image.1 hb₁ with ⟨u, _, rfl⟩
    rcases Finset.mem_image.1 hb₂ with ⟨v, _, rfl⟩
    exact R.label_disjoint u v fun huv => hne (by rw [huv])

theorem Row.hasModel_iff_realizes {G : Graph} {X : Finset ℕ} (R : Row X)
    (hR : R.IsTerminalPartition) : R.HasModel G ↔ (R.toTerminalPartition hR).Realizes G := by
  classical
  have hinj : Function.Injective R.label := by
    intro u v huv
    by_contra hne
    have hd := R.label_disjoint u v hne
    rw [huv, disjoint_self, Finset.bot_eq_empty] at hd
    have h0 := hR.2
    unfold Row.detail at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ v) hd
  constructor
  · rintro ⟨M⟩
    refine ⟨fun b => if h : ∃ u, R.label u = b then M.branch h.choose else ∅, ?_, ?_, ?_, ?_⟩
    · intro b hb v hv
      rcases Finset.mem_image.1 hb with ⟨u, _, rfl⟩
      have hex : ∃ w, R.label w = R.label u := ⟨u, rfl⟩
      simp only [hex, ↓reduceDIte] at hv
      exact M.branch_subset _ v hv
    · intro b hb
      rcases Finset.mem_image.1 hb with ⟨u, _, rfl⟩
      have hex : ∃ w, R.label w = R.label u := ⟨u, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact M.branch_connected _
    · intro b₁ hb₁ b₂ hb₂ hne
      rcases Finset.mem_image.1 hb₁ with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.1 hb₂ with ⟨u₂, _, rfl⟩
      have hex₁ : ∃ w, R.label w = R.label u₁ := ⟨u₁, rfl⟩
      have hex₂ : ∃ w, R.label w = R.label u₂ := ⟨u₂, rfl⟩
      simp only [hex₁, hex₂, ↓reduceDIte]
      refine M.branch_disjoint _ _ fun heq => hne ?_
      rw [← hex₁.choose_spec, ← hex₂.choose_spec, heq]
    · intro b hb
      rcases Finset.mem_image.1 hb with ⟨u, _, rfl⟩
      have hex : ∃ w, R.label w = R.label u := ⟨u, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [M.branch_inter_names, hex.choose_spec]
  · rintro ⟨B, hsub, hconn, hdisj, hinter⟩
    refine ⟨⟨fun u => B (R.label u), ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro u v hv
      exact hsub _ (Finset.mem_image_of_mem R.label (Finset.mem_univ u)) v hv
    · intro u
      exact hconn _ (Finset.mem_image_of_mem R.label (Finset.mem_univ u))
    · intro u v huv
      exact hdisj _ (Finset.mem_image_of_mem R.label (Finset.mem_univ u))
        _ (Finset.mem_image_of_mem R.label (Finset.mem_univ v))
        (fun h => huv (hinj h))
    · intro u
      exact hinter _ (Finset.mem_image_of_mem R.label (Finset.mem_univ u))
    · intro u v huv
      rw [hR.1] at huv
      exact huv.elim

/-- Two graphs realize the same `TerminalPartition`s on `X` if and only if they have the same
`terminalFolio` on `X`. -/
theorem terminalPartitions_eq_iff_terminalFolio_eq {G₁ G₂ : Graph} {X : Finset ℕ} :
    terminalPartitions G₁ X = terminalPartitions G₂ X ↔
      terminalFolio G₁ X = terminalFolio G₂ X := by
  rw [terminalFolio_eq_iff]
  constructor
  · intro h R hR
    rw [Row.hasModel_iff_realizes R hR, Row.hasModel_iff_realizes R hR]
    change R.toTerminalPartition hR ∈ terminalPartitions G₁ X ↔
      R.toTerminalPartition hR ∈ terminalPartitions G₂ X
    rw [h]
  · intro h
    ext P
    change P.Realizes G₁ ↔ P.Realizes G₂
    rw [P.realizes_iff_hasModel, P.realizes_iff_hasModel]
    exact h P.toRow P.toRow_isTerminalPartition

end MinorDecomp
