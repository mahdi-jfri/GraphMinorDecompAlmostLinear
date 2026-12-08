module

public import MinorDecomp.Dyn.Automata
public import Mathlib.Data.Finset.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Closure Automaton `R_{c,ℓ}` (`[Dyn2023, Appendix A.2, Lemma A.4, Claim A.5]`)

This file formalizes the closure automaton `R_{c,ℓ}` of Korhonen, Majewski, Nadara, Pilipczuk,
and Sokołowski, *Dynamic Treewidth* (`arXiv:2304.01744v1`, Appendix A.2):

* Concrete finite simple graphs on `ℕ` (`FinGraph`, `torsoFinGraph`) and boundary-fixing
  isomorphisms (`FixBndIso`).
* Torso equivalence (`TorsoEquiv`, `TorsoEquivC`, `~_{c, G}`), the boundaried depth function
  `bDepthFun` / `bDepthSum` (`d_T`), the lexicographic tie-breaking total order `bSubsetLe`
  (`≼_T`), and the `c`-small torso representatives `reps c BG BT hBT` (`reps^c(G, (T, bag, edges))`),
  with cardinality bound `(reps c BG BT hBT).card ≤ (c + 1) * 2 ^ ((c + BG.bnd.card) ^ 2)`.
* **Claim A.5** (`claim_A_5`, `cl:prt-torso`): for any node `x` with children `y, z` (and the
  1-child analogue `claim_A_5_one`),
  `torso[G_x]{X ∪ Y ∪ Z ∪ adh(x)} = torso[G_x(Y, Z)]{X ∪ Y ∪ Z ∪ adh(x)}`.
* **Lemma A.4** (`closureAutomaton`, `closureAutomaton_isSymmetric`, `lemma_A_4`,
  `lem:closure-automaton`): the deterministic tree decomposition automaton `R_{c,ℓ}` whose run on
  any binary boundaried/annotated tree decomposition `BT` of width at most `ℓ` satisfies
  `run_{R_{c,ℓ}}(x) = reps^c(G_x, (T_x, bag_x, edges_x))` for every node `x`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Concrete finite graphs and boundary-fixing isomorphism -/

/-- A concrete finite simple graph on `ℕ`, used as the graph component of states in the closure
automaton (`[Dyn2023, App. A.2]`). -/
@[ext]
structure FinGraph where
  verts : Finset ℕ
  edges : Finset (Sym2 ℕ)
  deriving DecidableEq

/-- Underlying `SimpleGraph ℕ` of a `FinGraph` (restricting edges to distinct vertices in `verts`). -/
def FinGraph.toSimpleGraph (H : FinGraph) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ u ∈ H.verts ∧ v ∈ H.verts ∧ s(u, v) ∈ H.edges
  symm := ⟨fun _ _ ⟨hne, hu, hv, he⟩ => ⟨hne.symm, hv, hu, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- A `FinGraph` is canonical if every edge is non-diagonal and has both endpoints in `verts`. -/
def FinGraph.IsCanonical (H : FinGraph) : Prop :=
  ∀ e ∈ H.edges, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ H.verts

lemma finGraph_eq_of_isCanonical {H₁ H₂ : FinGraph}
    (hc₁ : H₁.IsCanonical) (hc₂ : H₂.IsCanonical)
    (hv : H₁.verts = H₂.verts) (ha : H₁.toSimpleGraph = H₂.toSimpleGraph) : H₁ = H₂ := by
  ext
  · simp [hv]
  · rename_i e
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · intro he
        have ⟨hnd, hend⟩ := hc₁ s(u, v) he
        have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hu : u ∈ H₁.verts := hend u (by simp)
        have hv' : v ∈ H₁.verts := hend v (by simp)
        have hadj : H₁.toSimpleGraph.Adj u v := ⟨hne, hu, hv', he⟩
        rw [ha] at hadj
        exact hadj.2.2.2
      · intro he
        have ⟨hnd, hend⟩ := hc₂ s(u, v) he
        have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hu : u ∈ H₂.verts := hend u (by simp)
        have hv' : v ∈ H₂.verts := hend v (by simp)
        have hadj : H₂.toSimpleGraph.Adj u v := ⟨hne, hu, hv', he⟩
        rw [← ha] at hadj
        exact hadj.2.2.2

/-- The concrete `FinGraph` representing `torso G VG A`. -/
noncomputable def torsoFinGraph (G : SimpleGraph ℕ) (VG A : Finset ℕ) : FinGraph where
  verts := A
  edges := by
    classical
    exact ((A ×ˢ A).image fun p => s(p.1, p.2)).filter fun e =>
      e.lift ⟨fun u v => (torso G VG A).Adj u v, fun u v => propext ((torso G VG A).adj_comm u v)⟩

lemma mem_edges_torsoFinGraph_iff {G : SimpleGraph ℕ} {VG A : Finset ℕ} {u v : ℕ} :
    s(u, v) ∈ (torsoFinGraph G VG A).edges ↔ (torso G VG A).Adj u v := by
  classical
  simp only [torsoFinGraph, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Sym2.lift_mk]
  constructor
  · exact fun h => h.2
  · intro hadj
    exact ⟨⟨(u, v), ⟨hadj.2.1, hadj.2.2.1⟩, rfl⟩, hadj⟩

lemma torsoFinGraph_isCanonical (G : SimpleGraph ℕ) (VG A : Finset ℕ) :
    (torsoFinGraph G VG A).IsCanonical := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj := (mem_edges_torsoFinGraph_iff).mp he
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using hadj.1, fun w hw => ?_⟩
    simp only [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact hadj.2.1
    · exact hadj.2.2.1

lemma torsoFinGraph_toSimpleGraph (G : SimpleGraph ℕ) (VG A : Finset ℕ) :
    (torsoFinGraph G VG A).toSimpleGraph = torso G VG A := by
  ext u v
  simp only [FinGraph.toSimpleGraph, mem_edges_torsoFinGraph_iff]
  constructor
  · exact fun h => h.2.2.2
  · intro h; exact ⟨h.1, h.2.1, h.2.2.1, h⟩

lemma torsoFinGraph_eq_of_torso_eq {G₁ G₂ : SimpleGraph ℕ} {VG₁ VG₂ A : Finset ℕ}
    (h : torso G₁ VG₁ A = torso G₂ VG₂ A) :
    torsoFinGraph G₁ VG₁ A = torsoFinGraph G₂ VG₂ A :=
  finGraph_eq_of_isCanonical (torsoFinGraph_isCanonical _ _ _) (torsoFinGraph_isCanonical _ _ _)
    rfl (by rw [torsoFinGraph_toSimpleGraph, torsoFinGraph_toSimpleGraph, h])

/-- Boundary-fixing graph isomorphism between two concrete graphs `H₁, H₂` with respect to a
boundary `bnd` (`[Dyn2023, App. A.2]`): `bnd ⊆ H₁.verts`, `bnd ⊆ H₂.verts`,
and there is a bijection `e : H₁.verts ≃ H₂.verts` fixing every vertex of `bnd` and preserving
adjacency. -/
def FixBndIso (bnd : Finset ℕ) (H₁ H₂ : FinGraph) : Prop :=
  bnd ⊆ H₁.verts ∧ bnd ⊆ H₂.verts ∧
  ∃ e : H₁.verts ≃ H₂.verts,
    (∀ v (hv : v ∈ bnd) (h1 : v ∈ H₁.verts), (e ⟨v, h1⟩).1 = v) ∧
    (∀ a b : H₁.verts, H₁.toSimpleGraph.Adj a.1 b.1 ↔ H₂.toSimpleGraph.Adj (e a).1 (e b).1)

lemma fixBndIso_refl {bnd : Finset ℕ} {H : FinGraph} (hb : bnd ⊆ H.verts) :
    FixBndIso bnd H H :=
  ⟨hb, hb, Equiv.refl _, fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩

lemma fixBndIso_symm {bnd : Finset ℕ} {H₁ H₂ : FinGraph} (h : FixBndIso bnd H₁ H₂) :
    FixBndIso bnd H₂ H₁ := by
  obtain ⟨hb1, hb2, e, hfix, hadj⟩ := h
  refine ⟨hb2, hb1, e.symm, ?_, ?_⟩
  · intro v hv h2
    have h1 : v ∈ H₁.verts := hb1 hv
    have hev : e ⟨v, h1⟩ = ⟨v, h2⟩ := Subtype.ext (hfix v hv h1)
    exact congrArg Subtype.val ((e.symm_apply_eq).mpr hev.symm)
  · intro a b
    have := hadj (e.symm a) (e.symm b)
    simpa using this.symm

lemma fixBndIso_trans {bnd : Finset ℕ} {H₁ H₂ H₃ : FinGraph}
    (h12 : FixBndIso bnd H₁ H₂) (h23 : FixBndIso bnd H₂ H₃) :
    FixBndIso bnd H₁ H₃ := by
  obtain ⟨hb1, hb2, e1, hfix1, hadj1⟩ := h12
  obtain ⟨_, hb3, e2, hfix2, hadj2⟩ := h23
  refine ⟨hb1, hb3, e1.trans e2, ?_, ?_⟩
  · intro v hv h1
    have h2 : v ∈ H₂.verts := hb2 hv
    have he1 : e1 ⟨v, h1⟩ = ⟨v, h2⟩ := Subtype.ext (hfix1 v hv h1)
    change (e2 (e1 ⟨v, h1⟩)).1 = v
    rw [he1]
    exact hfix2 v hv h2
  · intro a b
    exact (hadj1 a b).trans (hadj2 (e1 a) (e1 b))

lemma fixBndIso_card_verts {bnd : Finset ℕ} {H₁ H₂ : FinGraph} (h : FixBndIso bnd H₁ H₂) :
    H₁.verts.card = H₂.verts.card := by
  obtain ⟨_, _, e, _, _⟩ := h
  simpa using Fintype.card_congr e

lemma fixBndIso_card_sdiff {bnd : Finset ℕ} {H₁ H₂ : FinGraph} (h : FixBndIso bnd H₁ H₂) :
    (H₁.verts \ bnd).card = (H₂.verts \ bnd).card := by
  have hc := fixBndIso_card_verts h
  rw [Finset.card_sdiff_of_subset h.1, Finset.card_sdiff_of_subset h.2.1, hc]

/-- **Torso equivalence** (`[Dyn2023, App. A.2]`): two subsets
`Y, Z ⊆ V(G) \ bnd(G)` are torso-equivalent if `torso[G]{Y ∪ bnd}` and `torso[G]{Z ∪ bnd}` are
isomorphic fixing `bnd`. -/
def TorsoEquiv (BG : BoundariedGraph) (Y Z : Finset ℕ) : Prop :=
  Y ⊆ BG.verts \ BG.bnd ∧ Z ⊆ BG.verts \ BG.bnd ∧
  FixBndIso BG.bnd (torsoFinGraph BG.G BG.verts (Y ∪ BG.bnd))
    (torsoFinGraph BG.G BG.verts (Z ∪ BG.bnd))

/-- **Bounded-size torso equivalence `~_{c, G}`** (`[Dyn2023, App. A.2]`): restriction
of `TorsoEquiv` to subsets of cardinality at most `c`. -/
def TorsoEquivC (c : ℕ) (BG : BoundariedGraph) (Y Z : Finset ℕ) : Prop :=
  Y.card ≤ c ∧ Z.card ≤ c ∧ TorsoEquiv BG Y Z

lemma torsoEquivC_refl {c : ℕ} {BG : BoundariedGraph} {Y : Finset ℕ}
    (hY : Y ⊆ BG.verts \ BG.bnd) (hc : Y.card ≤ c) : TorsoEquivC c BG Y Y :=
  ⟨hc, hc, hY, hY, fixBndIso_refl Finset.subset_union_right⟩

lemma torsoEquivC_symm {c : ℕ} {BG : BoundariedGraph} {Y Z : Finset ℕ}
    (h : TorsoEquivC c BG Y Z) : TorsoEquivC c BG Z Y :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fixBndIso_symm h.2.2.2.2⟩

lemma torsoEquivC_trans {c : ℕ} {BG : BoundariedGraph} {X Y Z : Finset ℕ}
    (h1 : TorsoEquivC c BG X Y) (h2 : TorsoEquivC c BG Y Z) : TorsoEquivC c BG X Z :=
  ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2.1, fixBndIso_trans h1.2.2.2.2 h2.2.2.2.2⟩

lemma torsoEquiv_card_eq {BG : BoundariedGraph} {Y Z : Finset ℕ}
    (h : TorsoEquiv BG Y Z) : Y.card = Z.card := by
  have h1 := fixBndIso_card_sdiff h.2.2
  have hY : (Y ∪ BG.bnd) \ BG.bnd = Y :=
    Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (h.1 hu)).2)
  have hZ : (Z ∪ BG.bnd) \ BG.bnd = Z :=
    Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (h.2.1 hu)).2)
  simpa [torsoFinGraph, hY, hZ] using h1

/-! ## Lexicographic order on equal-size subsets of `ℕ` -/

/-- Strict lexicographic order on finite sets of `ℕ`, comparing their sorted lists. -/
def finsetLexLt (A B : Finset ℕ) : Prop :=
  List.Lex (· < ·) (A.sort (· ≤ ·)) (B.sort (· ≤ ·))

/-- Reflexive lexicographic order on `Finset ℕ`. -/
def finsetLexLe (A B : Finset ℕ) : Prop :=
  A = B ∨ finsetLexLt A B

lemma finsetLexLt_irrefl (A : Finset ℕ) : ¬ finsetLexLt A A := by
  unfold finsetLexLt
  have h : ∀ l : List ℕ, ¬ List.Lex (· < ·) l l := by
    intro l; induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h; cases h with
      | rel hlt => exact lt_irrefl x hlt
      | cons h' => exact ih h'
  exact h _

lemma finsetLexLt_trans {A B C : Finset ℕ}
    (h1 : finsetLexLt A B) (h2 : finsetLexLt B C) : finsetLexLt A C := by
  unfold finsetLexLt at *
  have h : ∀ l₁ l₂ l₃ : List ℕ, List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ →
      List.Lex (· < ·) l₁ l₃ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ l₃ h12 h23
      cases h12
      cases h23 <;> exact .nil
    | cons a as ih =>
      intro l₂ l₃ h12 h23
      cases h12 with
      | rel hab =>
        cases h23 with
        | rel hbc => exact .rel (lt_trans hab hbc)
        | cons _ => exact .rel hab
      | cons h12' =>
        cases h23 with
        | rel hbc => exact .rel hbc
        | cons h23' => exact .cons (ih _ _ h12' h23')
  exact h _ _ _ h1 h2

lemma finsetLexLt_trichotomy (A B : Finset ℕ) :
    finsetLexLt A B ∨ A = B ∨ finsetLexLt B A := by
  have h : ∀ l₁ l₂ : List ℕ, List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂
      cases l₂ with
      | nil => exact Or.inr (Or.inl rfl)
      | cons _ _ => exact Or.inl .nil
    | cons a as ih =>
      intro l₂
      cases l₂ with
      | nil => exact Or.inr (Or.inr .nil)
      | cons b bs =>
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact Or.inl (.rel hab)
        · rcases ih bs with h1 | rfl | h2
          · exact Or.inl (.cons h1)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (.cons h2))
        · exact Or.inr (Or.inr (.rel hba))
  rcases h (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) with h1 | heq | h2
  · exact Or.inl h1
  · right; left
    ext x
    rw [← Finset.mem_sort (· ≤ ·), heq, Finset.mem_sort (· ≤ ·)]
  · exact Or.inr (Or.inr h2)

lemma finsetLexLe_refl (A : Finset ℕ) : finsetLexLe A A := Or.inl rfl

lemma finsetLexLe_trans {A B C : Finset ℕ}
    (h1 : finsetLexLe A B) (h2 : finsetLexLe B C) : finsetLexLe A C := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (finsetLexLt_trans h1 h2)

lemma finsetLexLe_antisymm {A B : Finset ℕ}
    (h1 : finsetLexLe A B) (h2 : finsetLexLe B A) : A = B := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact absurd (finsetLexLt_trans h1 h2) (finsetLexLt_irrefl A)

lemma finsetLexLe_total (A B : Finset ℕ) : finsetLexLe A B ∨ finsetLexLe B A := by
  rcases finsetLexLt_trichotomy A B with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

/-- **Characterisation of `finsetLexLt` on equal-size sets:** for `|A| = |B|`,
`A <_{lex} B` iff the minimum element of the symmetric difference `(A \ B) ∪ (B \ A)` belongs to `A`. -/
lemma finsetLexLt_iff_min_symmDiff {A B : Finset ℕ} (hcard : A.card = B.card) :
    finsetLexLt A B ↔ ∃ m ∈ A \ B, ∀ x ∈ (A \ B) ∪ (B \ A), m ≤ x := by
  -- Helper on strictly increasing lists of equal length!
  have hlist : ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      l₁.length = l₂.length →
      (List.Lex (· < ·) l₁ l₂ ↔
        ∃ m, m ∈ l₁ ∧ m ∉ l₂ ∧ ∀ x, (x ∈ l₁ ∧ x ∉ l₂) ∨ (x ∈ l₂ ∧ x ∉ l₁) → m ≤ x) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hlen
      have h2 : l₂ = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst h2
      constructor
      · intro h; cases h
      · rintro ⟨_, hm, _⟩; cases hm
    | cons a as ih =>
      intro l₂ hp1 hp2 hlen
      cases l₂ with
      | nil => simp at hlen
      | cons b bs =>
        have ⟨ha_lt, has⟩ := List.pairwise_cons.mp hp1
        have ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp hp2
        have hlen' : as.length = bs.length := by simpa using hlen
        rcases lt_trichotomy a b with hab | rfl | hba
        · -- `a < b`: LHS is true, and `m = a` witnesses RHS!
          constructor
          · intro _
            have ha_not_l2 : a ∉ b :: bs := by
              intro hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact lt_irrefl a hab
              · exact absurd (hb_lt a hmem') (not_lt.mpr (le_of_lt hab))
            refine ⟨a, List.mem_cons_self, ha_not_l2, fun x hx => ?_⟩
            rcases hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
            · rcases List.mem_cons.mp hx1 with rfl | hx1'
              · exact le_rfl
              · exact le_of_lt (ha_lt x hx1')
            · rcases List.mem_cons.mp hx2 with rfl | hx2'
              · exact le_of_lt hab
              · exact le_of_lt (lt_trans hab (hb_lt x hx2'))
          · intro _; exact .rel hab
        · -- `a = b`: both sides reduce to `as` vs `bs`!
          have ha_not_as : a ∉ as := fun h => lt_irrefl a (ha_lt a h)
          have ha_not_bs : a ∉ bs := fun h => lt_irrefl a (hb_lt a h)
          constructor
          · intro hlex
            cases hlex with
            | rel hlt => exact absurd hlt (lt_irrefl a)
            | cons h' =>
              obtain ⟨m, hm1, hm2, hmin⟩ := (ih bs has hbs hlen').mp h'
              refine ⟨m, List.mem_cons_of_mem _ hm1, fun h => ?_, fun x hx => ?_⟩
              · rcases List.mem_cons.mp h with rfl | h'
                · exact ha_not_as hm1
                · exact hm2 h'
              · apply hmin x
                rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
                · left
                  rcases List.mem_cons.mp hx1 with rfl | hx1'
                  · exact absurd List.mem_cons_self hx2
                  · exact ⟨hx1', fun h => hx2 (List.mem_cons_of_mem _ h)⟩
                · right
                  rcases List.mem_cons.mp hx1 with rfl | hx1'
                  · exact absurd List.mem_cons_self hx2
                  · exact ⟨hx1', fun h => hx2 (List.mem_cons_of_mem _ h)⟩
          · rintro ⟨m, hm1, hm2, hmin⟩
            apply List.Lex.cons
            rw [ih bs has hbs hlen']
            have hm1' : m ∈ as := by
              rcases List.mem_cons.mp hm1 with rfl | h
              · exact absurd List.mem_cons_self hm2
              · exact h
            have hm2' : m ∉ bs := fun h => hm2 (List.mem_cons_of_mem _ h)
            refine ⟨m, hm1', hm2', fun x hx => hmin x ?_⟩
            rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
            · left
              refine ⟨List.mem_cons_of_mem _ hx1, fun h => ?_⟩
              rcases List.mem_cons.mp h with rfl | h'
              · exact ha_not_as hx1
              · exact hx2 h'
            · right
              refine ⟨List.mem_cons_of_mem _ hx1, fun h => ?_⟩
              rcases List.mem_cons.mp h with rfl | h'
              · exact ha_not_bs hx1
              · exact hx2 h'
        · -- `b < a`: LHS is false, and RHS is false (since `b ∈ l₂ \ l₁` is `< m` for every `m ∈ l₁`)!
          constructor
          · intro hlex
            cases hlex with
            | rel hlt => exact absurd (lt_trans hba hlt) (lt_irrefl b)
            | cons _ => exact absurd hba (lt_irrefl _)
          · rintro ⟨m, hm1, _, hmin⟩
            have hb_not_l1 : b ∉ a :: as := by
              intro hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact lt_irrefl b hba
              · exact absurd (ha_lt b hmem') (not_lt.mpr (le_of_lt hba))
            have hmb : m ≤ b := hmin b (Or.inr ⟨List.mem_cons_self, hb_not_l1⟩)
            rcases List.mem_cons.mp hm1 with rfl | hm1'
            · omega
            · have := ha_lt m hm1'; omega
  -- Cleanly get `Pairwise (· < ·)` from `pairwise_sort` + `sort_nodup`!
  have hp_lt : ∀ S : Finset ℕ, (S.sort (· ≤ ·)).Pairwise (· < ·) := fun S => by
    have h1 := S.pairwise_sort (· ≤ ·)
    have h2 := S.sort_nodup (· ≤ ·)
    exact (List.pairwise_and_iff.mpr ⟨h1, h2⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  have hlen : (A.sort (· ≤ ·)).length = (B.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.length_sort, hcard]
  rw [finsetLexLt, hlist _ _ (hp_lt A) (hp_lt B) hlen]
  simp only [Finset.mem_sort, Finset.mem_sdiff, Finset.mem_union, and_assoc]

/-- **Equal-size disjoint-union monotonicity of `finsetLexLt`** (used in the exchange argument
of `[Dyn2023, Lemma A.4]`): if `|A| = |B|` and `D` is disjoint from
both `A` and `B`, then `A <_{lex} B ↔ A ∪ D <_{lex} B ∪ D`. -/
lemma finsetLexLt_union_right_iff {A B D : Finset ℕ}
    (hcard : A.card = B.card) (hAD : Disjoint A D) (hBD : Disjoint B D) :
    finsetLexLt A B ↔ finsetLexLt (A ∪ D) (B ∪ D) := by
  have hcard' : (A ∪ D).card = (B ∪ D).card := by
    rw [Finset.card_union_of_disjoint hAD, Finset.card_union_of_disjoint hBD, hcard]
  rw [finsetLexLt_iff_min_symmDiff hcard, finsetLexLt_iff_min_symmDiff hcard']
  have hs1 : (A ∪ D) \ (B ∪ D) = A \ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxD, hnot⟩
      · exact ⟨hxA, fun h => hnot (Or.inl h)⟩
      · exact absurd (Or.inr hxD) hnot
    · rintro ⟨hxA, hnotB⟩
      exact ⟨Or.inl hxA, fun h => h.elim hnotB (Finset.disjoint_left.mp hAD hxA)⟩
  have hs2 : (B ∪ D) \ (A ∪ D) = B \ A := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxB | hxD, hnot⟩
      · exact ⟨hxB, fun h => hnot (Or.inl h)⟩
      · exact absurd (Or.inr hxD) hnot
    · rintro ⟨hxB, hnotA⟩
      exact ⟨Or.inl hxB, fun h => h.elim hnotA (Finset.disjoint_left.mp hBD hxB)⟩
  rw [hs1, hs2]

/-! ## Boundaried depth function, `≼_T`, and `c`-small torso representatives `reps^c` -/

section Reps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Boundaried depth function `d_T(u)` (`[Dyn2023, App. A.2]`):
depth of the top-most node of `T` whose bag contains `u` (0 if `u ∉ BG.verts`). -/
noncomputable def bDepthFun {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (u : ℕ) : ℕ :=
  if hu : u ∈ BG.verts then BT.tree.depth (BT.toRootedTD.topNode hBT.1.1 hu) else 0

/-- Total depth `d_T(Y) = ∑_{u ∈ Y} d_T(u)` (`[Dyn2023, App. A.2]`). -/
noncomputable def bDepthSum {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (Y : Finset ℕ) : ℕ :=
  ∑ u ∈ Y, bDepthFun BT hBT u

/-- Total order `Y ≼_T Y'` on subsets of `V(G) \ bnd(G)` (`[Dyn2023, App. A.2]`):
compare `d_T(Y)` first, then break ties lexicographically via `finsetLexLe`. -/
def bSubsetLe {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (Y Y' : Finset ℕ) : Prop :=
  bDepthSum BT hBT Y < bDepthSum BT hBT Y' ∨
  (bDepthSum BT hBT Y = bDepthSum BT hBT Y' ∧ finsetLexLe Y Y')

lemma bSubsetLe_refl {BG : BoundariedGraph} (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG)
    (Y : Finset ℕ) : bSubsetLe BT hBT Y Y :=
  Or.inr ⟨rfl, finsetLexLe_refl Y⟩

lemma bSubsetLe_trans {BG : BoundariedGraph} (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG)
    {X Y Z : Finset ℕ} (h1 : bSubsetLe BT hBT X Y) (h2 : bSubsetLe BT hBT Y Z) :
    bSubsetLe BT hBT X Z := by
  rcases h1 with h1 | ⟨heq1, hl1⟩ <;> rcases h2 with h2 | ⟨heq2, hl2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1.symm ▸ h2)
  · exact Or.inr ⟨heq1.trans heq2, finsetLexLe_trans hl1 hl2⟩

lemma bSubsetLe_antisymm {BG : BoundariedGraph} (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG)
    {Y Y' : Finset ℕ} (h1 : bSubsetLe BT hBT Y Y') (h2 : bSubsetLe BT hBT Y' Y) : Y = Y' := by
  rcases h1 with h1 | ⟨heq1, hl1⟩
  · rcases h2 with h2 | ⟨heq2, _⟩ <;> omega
  · rcases h2 with h2 | ⟨_, hl2⟩
    · omega
    · exact finsetLexLe_antisymm hl1 hl2

lemma bSubsetLe_total {BG : BoundariedGraph} (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG)
    (Y Y' : Finset ℕ) : bSubsetLe BT hBT Y Y' ∨ bSubsetLe BT hBT Y' Y := by
  rcases lt_trichotomy (bDepthSum BT hBT Y) (bDepthSum BT hBT Y') with h | heq | h
  · exact Or.inl (Or.inl h)
  · rcases finsetLexLe_total Y Y' with h | h
    · exact Or.inl (Or.inr ⟨heq, h⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, h⟩)
  · exact Or.inr (Or.inl h)

/-- Every nonempty finite set of subsets of `ℕ` has a unique `bSubsetLe`-minimum element. -/
lemma exists_bSubsetLe_min {BG : BoundariedGraph} (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG)
    {S : Finset (Finset ℕ)} (hne : S.Nonempty) :
    ∃ Y ∈ S, ∀ Y' ∈ S, bSubsetLe BT hBT Y Y' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert A S' hA ih =>
    by_cases hS' : S'.Nonempty
    · obtain ⟨Y, hY, hmin⟩ := ih hS'
      rcases bSubsetLe_total BT hBT A Y with hAY | hYA
      · refine ⟨A, Finset.mem_insert_self A S', fun Z hZ => ?_⟩
        rcases Finset.mem_insert.mp hZ with rfl | hZ'
        · exact bSubsetLe_refl BT hBT Z
        · exact bSubsetLe_trans BT hBT hAY (hmin Z hZ')
      · refine ⟨Y, Finset.mem_insert_of_mem hY, fun Z hZ => ?_⟩
        rcases Finset.mem_insert.mp hZ with rfl | hZ'
        · exact hYA
        · exact hmin Z hZ'
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      subst hS'
      exact ⟨A, Finset.mem_singleton_self A, fun Z hZ => by
        rw [Finset.mem_singleton.mp hZ]; exact bSubsetLe_refl BT hBT A⟩

/-- A subset `Y ⊆ BG.verts \ BG.bnd` of cardinality `≤ c` is a **canonical `c`-small torso
representative** if it is `bSubsetLe`-minimal in its `~_{c, G}` equivalence class
(`[Dyn2023, App. A.2]`). -/
def IsCanonicalRep (c : ℕ) (BG : BoundariedGraph) (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (Y : Finset ℕ) : Prop :=
  Y ⊆ BG.verts \ BG.bnd ∧ Y.card ≤ c ∧
  ∀ Y', TorsoEquivC c BG Y Y' → bSubsetLe BT hBT Y Y'

/-- **The `c`-small torso representatives `reps^c(G, (T, bag, edges))`**
(`[Dyn2023, App. A.2]`):
the finite set of pairs `(d_T(Y), torso[G]{Y ∪ bnd(G)})` over all canonical representatives `Y`
of the equivalence classes of `~_{c, G}`. -/
noncomputable def reps (c : ℕ) (BG : BoundariedGraph) (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) : Finset (ℕ × FinGraph) := by
  classical
  exact ((BG.verts \ BG.bnd).powerset.filter fun Y => IsCanonicalRep c BG BT hBT Y).image fun Y =>
    (bDepthSum BT hBT Y, torsoFinGraph BG.G BG.verts (Y ∪ BG.bnd))

lemma mem_reps_iff {c : ℕ} {BG : BoundariedGraph} {BT : BoundariedTD V}
    {hBT : BT.IsBoundariedTD BG} {p : ℕ} {H : FinGraph} :
    (p, H) ∈ reps c BG BT hBT ↔
      ∃ Y, IsCanonicalRep c BG BT hBT Y ∧
        p = bDepthSum BT hBT Y ∧ H = torsoFinGraph BG.G BG.verts (Y ∪ BG.bnd) := by
  classical
  simp only [reps, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, Prod.mk.injEq]
  constructor
  · rintro ⟨Y, ⟨_, hcan⟩, rfl, rfl⟩
    exact ⟨Y, hcan, rfl, rfl⟩
  · rintro ⟨Y, hcan, rfl, rfl⟩
    exact ⟨Y, ⟨hcan.1, hcan⟩, rfl, rfl⟩

/-- Every valid `c`-small subset `Y` has a unique canonical representative `Y₀` in its `~_{c, G}`
equivalence class, yielding a member of `reps c BG BT hBT`. -/
lemma exists_canonicalRep {c : ℕ} {BG : BoundariedGraph} {BT : BoundariedTD V}
    (hBT : BT.IsBoundariedTD BG) {Y : Finset ℕ} (hY : Y ⊆ BG.verts \ BG.bnd) (hc : Y.card ≤ c) :
    ∃ Y₀, IsCanonicalRep c BG BT hBT Y₀ ∧ TorsoEquivC c BG Y Y₀ := by
  classical
  let cls : Finset (Finset ℕ) :=
    (BG.verts \ BG.bnd).powerset.filter fun Z => TorsoEquivC c BG Y Z
  have hY_mem : Y ∈ cls :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY, torsoEquivC_refl hY hc⟩
  obtain ⟨Y₀, hY₀_mem, hY₀_min⟩ := exists_bSubsetLe_min BT hBT ⟨Y, hY_mem⟩
  have hY₀_eq : TorsoEquivC c BG Y Y₀ := (Finset.mem_filter.mp hY₀_mem).2
  refine ⟨Y₀, ⟨hY₀_eq.2.2.2.1, hY₀_eq.2.1, fun Z hZ => ?_⟩, hY₀_eq⟩
  have hYZ : TorsoEquivC c BG Y Z := torsoEquivC_trans hY₀_eq hZ
  exact hY₀_min Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYZ.2.2.2.1, hYZ⟩)

/-! ## Depth shift and Claim A.5 (`[Dyn2023, App. A.2, cl:prt-torso]`) -/

/-- Helper: if `v ∈ bag(a)` and `v ∈ bag(c)` with `a ≤ b ≤ c` along tree ancestors, then `v ∈ bag(b)`. -/
private lemma mem_bag_of_anc_between {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} {a b c : V}
    (hab : D.tree.Ancestor a b) (hbc : D.tree.Ancestor b c)
    (ha : v ∈ D.bag a) (hc : v ∈ D.bag c) : v ∈ D.bag b :=
  D.mem_bag_of_ancestor_of_mem_bag hD (hD.1 a ha)
    (D.tree.ancestor_trans (D.topNode_ancestor_of_mem_bag hD (hD.1 a ha) ha) hab) hbc hc

/-- Helper: depth in `subtreeRootedTree T x` equals `T.depth y - T.depth x`. -/
lemma subtreeRootedTree_depth (T : RootedTree V) (x : V) (y : {u : V // u ∈ T.subtree x}) :
    (BoundariedTD.subtreeRootedTree T x).depth y + T.depth x = T.depth y.1 := by
  suffices h : ∀ d : ℕ, ∀ z : {u : V // u ∈ T.subtree x},
      (BoundariedTD.subtreeRootedTree T x).depth z = d → d + T.depth x = T.depth z.1 from
    h _ y rfl
  intro d
  induction d with
  | zero =>
    intro z hz
    have hzr : z = (BoundariedTD.subtreeRootedTree T x).root :=
      (BoundariedTD.subtreeRootedTree T x).depth_eq_zero_iff.mp hz
    have hzx : z.1 = x := congrArg Subtype.val hzr
    rw [hzx]; omega
  | succ d ih =>
    intro z hz
    have hne : z ≠ (BoundariedTD.subtreeRootedTree T x).root := by
      intro h; rw [h, (BoundariedTD.subtreeRootedTree T x).depth_root] at hz; omega
    have hne_val : z.1 ≠ x := fun h => hne (Subtype.ext h)
    cases hp : T.parent z.1 with
    | none =>
      have hzr : z.1 = T.root := T.parent_eq_none_iff.mp hp
      have hxz : T.Ancestor x z.1 := (T.mem_subtree_iff).mp z.2
      exact absurd (T.ancestor_antisymm hxz (hzr ▸ T.root_ancestor x)).symm hne_val
    | some p =>
      have hp_sub : p ∈ T.subtree x := (T.mem_subtree_iff).mpr
        (T.ancestor_parent_of_ne ((T.mem_subtree_iff).mp z.2) (Ne.symm hne_val) hp)
      have hpar_sub : (BoundariedTD.subtreeRootedTree T x).parent z = some ⟨p, hp_sub⟩ := by
        dsimp only [BoundariedTD.subtreeRootedTree]
        simp only [hne_val, ↓reduceDIte]
        generalize_proofs hpf
        revert hpf
        rw [hp]
        intro _
        rfl
      have hd_sub := (BoundariedTD.subtreeRootedTree T x).depth_eq_succ_of_parent hpar_sub
      have hd_T := T.depth_eq_succ_of_parent hp
      have ih_p := ih ⟨p, hp_sub⟩ (by omega)
      rw [hd_T, ← ih_p]; omega

/-- **Depth shift across a child `y` of `x`:**
* For `u ∈ bag(x) \ bAdhesion(x)`, `d_{T_x}(u) = 0`.
* For `u ∈ bComponent(y)`, `d_{T_x}(u) = d_{T_y}(u) + 1`. -/
lemma bDepthFun_inducedSubTD_bag {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (x : V) {u : ℕ} (hu : u ∈ BT.bag x) :
    bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u = 0 := by
  have hu_verts : u ∈ (BT.inducedBG hBT x).verts :=
    (BT.mem_bags_iff).mpr ⟨x, BT.tree.self_mem_subtree x, hu⟩
  simp only [bDepthFun, hu_verts, ↓reduceDIte]
  have hanc := (BT.inducedSubTD x).toRootedTD.topNode_ancestor_of_mem_bag
    (BT.inducedSubTD_isBoundariedTD hBT x).1.1 hu_verts (t := ⟨x, BT.tree.self_mem_subtree x⟩) hu
  have hroot : (BT.inducedSubTD x).toRootedTD.topNode
      (BT.inducedSubTD_isBoundariedTD hBT x).1.1 hu_verts = ⟨x, BT.tree.self_mem_subtree x⟩ :=
    (BoundariedTD.subtreeRootedTree BT.tree x).ancestor_antisymm hanc
      ((BoundariedTD.subtreeRootedTree BT.tree x).root_ancestor _)
  rw [hroot]
  exact (BoundariedTD.subtreeRootedTree BT.tree x).depth_root

lemma bDepthFun_inducedSubTD_child {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) {x y : V} (hy : y ∈ BT.tree.children x)
    {u : ℕ} (hu : u ∈ BT.bComponent y) :
    bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u =
      bDepthFun (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) u + 1 := by
  have hpar : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy
  have hsub_yx : BT.tree.subtree y ⊆ BT.tree.subtree x := fun w hw =>
    (BT.tree.mem_subtree_iff).mpr (BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpar)
      ((BT.tree.mem_subtree_iff).mp hw))
  have hu_y : u ∈ (BT.inducedBG hBT y).verts := (Finset.mem_sdiff.mp hu).1
  have hu_not_adh : u ∉ BT.bAdhesion y := (Finset.mem_sdiff.mp hu).2
  have hu_not_bagx : u ∉ BT.bag x := by
    intro hux
    have huy : u ∈ BT.bag y := by
      obtain ⟨w, hw_sub, huw⟩ := (BT.mem_bags_iff).mp hu_y
      exact mem_bag_of_anc_between hBT.1.1
        (BT.tree.ancestor_of_parent hpar) ((BT.tree.mem_subtree_iff).mp hw_sub) hux huw
    apply hu_not_adh
    unfold BoundariedTD.bAdhesion
    rw [hpar]
    exact Finset.mem_inter.mpr ⟨huy, hux⟩
  have hu_x : u ∈ (BT.inducedBG hBT x).verts := by
    obtain ⟨w, hw, huw⟩ := (BT.mem_bags_iff).mp hu_y
    exact (BT.mem_bags_iff).mpr ⟨w, hsub_yx hw, huw⟩
  simp only [bDepthFun, hu_x, hu_y, ↓reduceDIte]
  set tx := (BT.inducedSubTD x).toRootedTD.topNode (BT.inducedSubTD_isBoundariedTD hBT x).1.1 hu_x
  set ty := (BT.inducedSubTD y).toRootedTD.topNode (BT.inducedSubTD_isBoundariedTD hBT y).1.1 hu_y
  have htx_bag : u ∈ BT.bag tx.1 :=
    (BT.inducedSubTD x).toRootedTD.topNode_mem_bag (BT.inducedSubTD_isBoundariedTD hBT x).1.1 hu_x
  have hty_bag : u ∈ BT.bag ty.1 :=
    (BT.inducedSubTD y).toRootedTD.topNode_mem_bag (BT.inducedSubTD_isBoundariedTD hBT y).1.1 hu_y
  have htx_anc_ty : BT.tree.Ancestor tx.1 ty.1 :=
    (BoundariedTD.subtreeRootedTree_ancestor_iff BT.tree x).mp
      ((BT.inducedSubTD x).toRootedTD.topNode_ancestor_of_mem_bag
        (BT.inducedSubTD_isBoundariedTD hBT x).1.1 hu_x (t := ⟨ty.1, hsub_yx ty.2⟩) hty_bag)
  have htx_ne_x : tx.1 ≠ x := fun h => hu_not_bagx (h ▸ htx_bag)
  have htx_in_y : tx.1 ∈ BT.tree.subtree y := by
    have hanc_x_tx : BT.tree.Ancestor x tx.1 := (BT.tree.mem_subtree_iff).mp tx.2
    have hanc_y_ty : BT.tree.Ancestor y ty.1 := (BT.tree.mem_subtree_iff).mp ty.2
    have hcomp := BT.tree.ancestor_total htx_anc_ty hanc_y_ty
    rcases hcomp with h1 | h2
    · have hd1 := BT.tree.depth_le_of_ancestor hanc_x_tx
      have hd2 := BT.tree.depth_le_of_ancestor h1
      have hdy := BT.tree.depth_eq_succ_of_parent hpar
      by_cases heq : BT.tree.depth tx.1 = BT.tree.depth x
      · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hanc_x_tx heq.symm).symm htx_ne_x
      · have heq2 : BT.tree.depth tx.1 = BT.tree.depth y := by omega
        rw [BT.tree.eq_of_ancestor_of_depth_eq h1 heq2]
        exact BT.tree.self_mem_subtree y
    · exact (BT.tree.mem_subtree_iff).mpr h2
  have hty_anc_tx : BT.tree.Ancestor ty.1 tx.1 :=
    (BoundariedTD.subtreeRootedTree_ancestor_iff BT.tree y).mp
      ((BT.inducedSubTD y).toRootedTD.topNode_ancestor_of_mem_bag
        (BT.inducedSubTD_isBoundariedTD hBT y).1.1 hu_y (t := ⟨tx.1, htx_in_y⟩) htx_bag)
  have htx_eq_ty : tx.1 = ty.1 := BT.tree.ancestor_antisymm htx_anc_ty hty_anc_tx
  have hdx := subtreeRootedTree_depth BT.tree x tx
  have hdy := subtreeRootedTree_depth BT.tree y ty
  have hpar_d := BT.tree.depth_eq_succ_of_parent hpar
  rw [htx_eq_ty] at hdx
  change (BoundariedTD.subtreeRootedTree BT.tree x).depth tx =
    (BoundariedTD.subtreeRootedTree BT.tree y).depth ty + 1
  omega

/-- Combined graph `G_x(Y, Z)` (`[Dyn2023, App. A.2]`):
edges are the union of `H_y`, `H_z`, and `(B, J)`. -/
def combinedSimpleGraph (H_y H_z : FinGraph) (B : Finset ℕ) (J : Finset (Sym2 ℕ)) :
    SimpleGraph ℕ where
  Adj u v :=
    H_y.toSimpleGraph.Adj u v ∨
    H_z.toSimpleGraph.Adj u v ∨
    (u ≠ v ∧ u ∈ B ∧ v ∈ B ∧ s(u, v) ∈ J)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | ⟨hne, hu, hv, he⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨hne.symm, hv, hu, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h | ⟨hne, _⟩
    · exact H_y.toSimpleGraph.loopless.irrefl _ h
    · exact H_z.toSimpleGraph.loopless.irrefl _ h
    · exact hne rfl⟩

/-- Helper: every edge of `G_x` whose endpoints are not both in `bag(x)` lies in `G_y` for some
child `y` of `x`; and every edge of `G_x` lies in `edges(x)` or in `G_y` for some child `y` of `x`. -/
private lemma inducedBG_adj_cases {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) {x : V} {u v : ℕ}
    (hadj : (BT.inducedBG hBT x).G.Adj u v) :
    (u ≠ v ∧ u ∈ BT.bag x ∧ v ∈ BT.bag x ∧ s(u, v) ∈ BT.edges x) ∨
    ∃ y ∈ BT.tree.children x, (BT.inducedBG hBT y).G.Adj u v := by
  obtain ⟨hne, w, hw, he⟩ := hadj
  by_cases hwx : w = x
  · subst hwx
    obtain ⟨a, _, b, _, ha, hb, hadj_ab, hsym, htop⟩ := (hBT.1.2 w s(u, v)).mp he
    have hspec := BT.toRootedTD.topEdgeNode_spec hBT.1.1 ha hb hadj_ab
    rw [htop] at hspec
    have ⟨hu, hv⟩ : u ∈ BT.bag w ∧ v ∈ BT.bag w := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hspec.1
      · exact ⟨hspec.1.2, hspec.1.1⟩
    exact Or.inl ⟨hne, hu, hv, he⟩
  · -- `w ∈ subtree x \ {x}`, so `w ∈ subtree y` for a unique child `y` of `x`!
    obtain ⟨y, hy_ch, hw_y⟩ : ∃ y ∈ BT.tree.children x, w ∈ BT.tree.subtree y := by
      have hxw : BT.tree.Ancestor x w := (BT.tree.mem_subtree_iff).mp hw
      -- Walk up from `w` until parent is `x`!
      suffices h : ∀ d : ℕ, ∀ z : V, BT.tree.depth z - BT.tree.depth x = d →
          BT.tree.Ancestor x z → z ≠ x → ∃ y ∈ BT.tree.children x, BT.tree.Ancestor y z by
        obtain ⟨y, hy, hyw⟩ := h (BT.tree.depth w - BT.tree.depth x) w rfl hxw hwx
        exact ⟨y, hy, (BT.tree.mem_subtree_iff).mpr hyw⟩
      intro d
      induction d with
      | zero =>
        intro z hd hxz hne'
        have hle := BT.tree.depth_le_of_ancestor hxz
        exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxz (by omega)).symm hne'
      | succ d ih =>
        intro z hd hxz hne'
        cases hp : BT.tree.parent z with
        | none =>
          have hzr := BT.tree.parent_eq_none_iff.mp hp
          have hle := BT.tree.depth_le_of_ancestor hxz
          have hz0 : BT.tree.depth z = 0 := hzr ▸ BT.tree.depth_root
          omega
        | some p =>
          by_cases hpx : p = x
          · subst hpx
            exact ⟨z, (BT.tree.mem_children_iff).mpr hp, BT.tree.ancestor_refl z⟩
          · have hxp := BT.tree.ancestor_parent_of_ne hxz (Ne.symm hne') hp
            have hle := BT.tree.depth_le_of_ancestor hxp
            have hdp := BT.tree.depth_eq_succ_of_parent hp
            obtain ⟨y, hy, hyp⟩ := ih p (by omega) hxp hpx
            exact ⟨y, hy, BT.tree.ancestor_trans hyp (BT.tree.ancestor_of_parent hp)⟩
    exact Or.inr ⟨y, hy_ch, hne, w, hw_y, he⟩

/-- Helper: if `u ∈ bComponent(y)` and `(BT.inducedBG hBT x).G.Adj u v`, then `v ∈ (BT.inducedBG hBT y).verts`
and `(BT.inducedBG hBT y).G.Adj u v`. -/
private lemma inducedBG_adj_from_bComponent {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) {x y : V} (hy : y ∈ BT.tree.children x)
    {u v : ℕ} (hu : u ∈ BT.bComponent y) (hadj : (BT.inducedBG hBT x).G.Adj u v) :
    (BT.inducedBG hBT y).G.Adj u v := by
  have hpar : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy
  have hu_not_bagx : u ∉ BT.bag x := by
    intro hux
    have hu_y := (Finset.mem_sdiff.mp hu).1
    obtain ⟨w, hw, huw⟩ := (BT.mem_bags_iff).mp hu_y
    have huy : u ∈ BT.bag y := mem_bag_of_anc_between hBT.1.1
      (BT.tree.ancestor_of_parent hpar) ((BT.tree.mem_subtree_iff).mp hw) hux huw
    apply (Finset.mem_sdiff.mp hu).2
    unfold BoundariedTD.bAdhesion; rw [hpar]; exact Finset.mem_inter.mpr ⟨huy, hux⟩
  rcases inducedBG_adj_cases BT hBT hadj with ⟨_, hux, _, _⟩ | ⟨z, hz_ch, hz_adj⟩
  · exact absurd hux hu_not_bagx
  · by_cases hzy : z = y
    · exact hzy ▸ hz_adj
    · exfalso
      obtain ⟨_, w, hw, he⟩ := hz_adj
      obtain ⟨a, _, b, _, ha, hb, hadj_ab, hsym, htop⟩ := (hBT.1.2 w s(u, v)).mp he
      have hspec := BT.toRootedTD.topEdgeNode_spec hBT.1.1 ha hb hadj_ab
      rw [htop] at hspec
      have huw : u ∈ BT.bag w := by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hspec.1.1
        · exact hspec.1.2
      obtain ⟨w', hw', huw'⟩ := (BT.mem_bags_iff).mp (Finset.mem_sdiff.mp hu).1
      have htop_bag := BT.toRootedTD.topNode_mem_bag hBT.1.1 (hBT.1.1.1 w huw)
      have ht_w := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 (hBT.1.1.1 w huw) huw
      have ht_w' := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 (hBT.1.1.1 w huw) huw'
      have hx_w : BT.tree.Ancestor x w :=
        BT.tree.ancestor_trans (BT.tree.ancestor_of_parent ((BT.tree.mem_children_iff).mp hz_ch))
          ((BT.tree.mem_subtree_iff).mp hw)
      rcases BT.tree.ancestor_total ht_w hx_w with htx | hxt
      · exact hu_not_bagx (mem_bag_of_anc_between hBT.1.1 htx hx_w htop_bag huw)
      · by_cases hEq : BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w huw) = x
        · exact hu_not_bagx (hEq ▸ htop_bag)
        · -- Both `y` and `topNode u` are ancestors of `w'`, and `x` is strict ancestor of `topNode u`, so `y` is ancestor of `topNode u`!
          have hy_w' : BT.tree.Ancestor y w' := (BT.tree.mem_subtree_iff).mp hw'
          have hz_w : BT.tree.Ancestor z w := (BT.tree.mem_subtree_iff).mp hw
          have hy_top : BT.tree.Ancestor y (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w huw)) := by
            rcases BT.tree.ancestor_total hy_w' ht_w' with h1 | h2
            · exact h1
            · have hdy := BT.tree.depth_eq_succ_of_parent hpar
              have hd1 := BT.tree.depth_le_of_ancestor hxt
              have hd2 := BT.tree.depth_le_of_ancestor h2
              by_cases hdEq : BT.tree.depth (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w huw)) = BT.tree.depth x
              · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxt hdEq.symm).symm hEq
              · rw [BT.tree.eq_of_ancestor_of_depth_eq h2 (by omega)]; exact BT.tree.ancestor_refl _
          have hz_top : BT.tree.Ancestor z (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w huw)) := by
            rcases BT.tree.ancestor_total hz_w ht_w with h1 | h2
            · exact h1
            · have hdz := BT.tree.depth_eq_succ_of_parent ((BT.tree.mem_children_iff).mp hz_ch)
              have hd1 := BT.tree.depth_le_of_ancestor hxt
              have hd2 := BT.tree.depth_le_of_ancestor h2
              by_cases hdEq : BT.tree.depth (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w huw)) = BT.tree.depth x
              · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxt hdEq.symm).symm hEq
              · rw [BT.tree.eq_of_ancestor_of_depth_eq h2 (by omega)]; exact BT.tree.ancestor_refl _
          exact Finset.disjoint_left.mp (BT.tree.children_subtree_disjoint hy hz_ch (Ne.symm hzy))
            ((BT.tree.mem_subtree_iff).mpr hy_top) ((BT.tree.mem_subtree_iff).mpr hz_top)

/-- **Claim A.5 (2-child case)** (`[Dyn2023, App. A.2]`, `cl:prt-torso`): if `x` has two distinct
children `y, z`, `X ⊆ bag(x) \ bAdhesion(x)`, `Y ⊆ bComponent(y)`, and `Z ⊆ bComponent(z)`, then
`torso[G_x]{X ∪ Y ∪ Z ∪ bAdhesion(x)} = torso[G_x(Y, Z)]{X ∪ Y ∪ Z ∪ bAdhesion(x)}`. -/
theorem claim_A_5 {BG : BoundariedGraph} (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG)
    {x y z : V} (hne : y ≠ z) (hch : BT.tree.children x = {y, z})
    {X Y Z : Finset ℕ}
    (hX : X ⊆ BT.bag x \ BT.bAdhesion x)
    (hY : Y ⊆ BT.bComponent y)
    (hZ : Z ⊆ BT.bComponent z) :
    let Gx := BT.inducedBG hBT x
    let Gy := BT.inducedBG hBT y
    let Gz := BT.inducedBG hBT z
    let Hy := torsoFinGraph Gy.G Gy.verts (Y ∪ BT.bAdhesion y)
    let Hz := torsoFinGraph Gz.G Gz.verts (Z ∪ BT.bAdhesion z)
    let Gxyz := combinedSimpleGraph Hy Hz (BT.bag x) (BT.edges x)
    let A := X ∪ Y ∪ Z ∪ BT.bAdhesion x
    torso Gx.G Gx.verts A = torso Gxyz (Y ∪ Z ∪ BT.bag x) A := by
  intro Gx Gy Gz Hy Hz Gxyz A
  have hy_ch : y ∈ BT.tree.children x := by rw [hch]; simp
  have hz_ch : z ∈ BT.tree.children x := by rw [hch]; simp
  have hpar_y : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy_ch
  have hpar_z : BT.tree.parent z = some x := (BT.tree.mem_children_iff).mp hz_ch
  have hsub_yx : BT.tree.subtree y ⊆ BT.tree.subtree x := fun w hw =>
    (BT.tree.mem_subtree_iff).mpr (BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpar_y)
      ((BT.tree.mem_subtree_iff).mp hw))
  have hsub_zx : BT.tree.subtree z ⊆ BT.tree.subtree x := fun w hw =>
    (BT.tree.mem_subtree_iff).mpr (BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpar_z)
      ((BT.tree.mem_subtree_iff).mp hw))
  have hGy_sub_Gx : Gy.verts ⊆ Gx.verts := fun w hw => by
    obtain ⟨t, ht, hwt⟩ := (BT.mem_bags_iff).mp hw
    exact (BT.mem_bags_iff).mpr ⟨t, hsub_yx ht, hwt⟩
  have hGz_sub_Gx : Gz.verts ⊆ Gx.verts := fun w hw => by
    obtain ⟨t, ht, hwt⟩ := (BT.mem_bags_iff).mp hw
    exact (BT.mem_bags_iff).mpr ⟨t, hsub_zx ht, hwt⟩
  have hAdh_y_sub : BT.bAdhesion y ⊆ BT.bag x := by
    unfold BoundariedTD.bAdhesion; rw [hpar_y]; exact Finset.inter_subset_right
  have hAdh_z_sub : BT.bAdhesion z ⊆ BT.bag x := by
    unfold BoundariedTD.bAdhesion; rw [hpar_z]; exact Finset.inter_subset_right
  have hbag_x_sub : BT.bag x ⊆ Gx.verts := fun w hw =>
    (BT.mem_bags_iff).mpr ⟨x, BT.tree.self_mem_subtree x, hw⟩
  -- `bComponent(y)` is disjoint from `bag(x)` and from `Gy.verts`? No, `bComponent(y) ⊆ Gy.verts`,
  -- and `bComponent(y) ∩ bag(x) = ∅`, `bComponent(z) ∩ bag(x) = ∅`, `bComponent(y) ∩ bComponent(z) = ∅`.
  have hcmp_disj_bag : ∀ {c : V}, c ∈ BT.tree.children x → Disjoint (BT.bComponent c) (BT.bag x) := by
    intro c hc
    rw [Finset.disjoint_left]
    intro u huc hux
    have hpc := (BT.tree.mem_children_iff).mp hc
    obtain ⟨w, hw, huw⟩ := (BT.mem_bags_iff).mp (Finset.mem_sdiff.mp huc).1
    have huc_bag : u ∈ BT.bag c := mem_bag_of_anc_between hBT.1.1
      (BT.tree.ancestor_of_parent hpc) ((BT.tree.mem_subtree_iff).mp hw) hux huw
    apply (Finset.mem_sdiff.mp huc).2
    unfold BoundariedTD.bAdhesion; rw [hpc]; exact Finset.mem_inter.mpr ⟨huc_bag, hux⟩
  have hcmpy_disj_bag := hcmp_disj_bag hy_ch
  have hcmpz_disj_bag := hcmp_disj_bag hz_ch
  have hcmpy_disj_Gz : Disjoint (BT.bComponent y) Gz.verts := by
    rw [Finset.disjoint_left]
    intro u huy huz
    obtain ⟨w1, hw1, hu1⟩ := (BT.mem_bags_iff).mp (Finset.mem_sdiff.mp huy).1
    obtain ⟨w2, hw2, hu2⟩ := (BT.mem_bags_iff).mp huz
    have htop_bag := BT.toRootedTD.topNode_mem_bag hBT.1.1 (hBT.1.1.1 w1 hu1)
    have ht1 := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 (hBT.1.1.1 w1 hu1) hu1
    have ht2 := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 (hBT.1.1.1 w1 hu1) hu2
    have hx1 := BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpar_y) ((BT.tree.mem_subtree_iff).mp hw1)
    have hux : u ∈ BT.bag x := by
      rcases BT.tree.ancestor_total ht1 hx1 with htx | hxt
      · exact mem_bag_of_anc_between hBT.1.1 htx hx1 htop_bag hu1
      · by_cases hEq : BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1) = x
        · exact hEq ▸ htop_bag
        · exfalso
          have hy_top : BT.tree.Ancestor y (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) := by
            rcases BT.tree.ancestor_total ((BT.tree.mem_subtree_iff).mp hw1) ht1 with h1 | h2
            · exact h1
            · have hdy := BT.tree.depth_eq_succ_of_parent hpar_y
              have hd1 := BT.tree.depth_le_of_ancestor hxt
              have hd2 := BT.tree.depth_le_of_ancestor h2
              by_cases hdEq : BT.tree.depth (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) = BT.tree.depth x
              · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxt hdEq.symm).symm hEq
              · rw [BT.tree.eq_of_ancestor_of_depth_eq h2 (by omega)]; exact BT.tree.ancestor_refl _
          have hz_top : BT.tree.Ancestor z (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) := by
            rcases BT.tree.ancestor_total ((BT.tree.mem_subtree_iff).mp hw2) ht2 with h1 | h2
            · exact h1
            · have hdz := BT.tree.depth_eq_succ_of_parent hpar_z
              have hd1 := BT.tree.depth_le_of_ancestor hxt
              have hd2 := BT.tree.depth_le_of_ancestor h2
              by_cases hdEq : BT.tree.depth (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) = BT.tree.depth x
              · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxt hdEq.symm).symm hEq
              · rw [BT.tree.eq_of_ancestor_of_depth_eq h2 (by omega)]; exact BT.tree.ancestor_refl _
          exact Finset.disjoint_left.mp (BT.tree.children_subtree_disjoint hy_ch hz_ch hne)
            ((BT.tree.mem_subtree_iff).mpr hy_top) ((BT.tree.mem_subtree_iff).mpr hz_top)
    exact Finset.disjoint_left.mp hcmpy_disj_bag huy hux
  have hcmpz_disj_Gy : Disjoint (BT.bComponent z) Gy.verts := by
    rw [Finset.disjoint_left]
    intro u huz huy
    obtain ⟨w1, hw1, hu1⟩ := (BT.mem_bags_iff).mp (Finset.mem_sdiff.mp huz).1
    obtain ⟨w2, hw2, hu2⟩ := (BT.mem_bags_iff).mp huy
    have htop_bag := BT.toRootedTD.topNode_mem_bag hBT.1.1 (hBT.1.1.1 w1 hu1)
    have ht1 := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 (hBT.1.1.1 w1 hu1) hu1
    have ht2 := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 (hBT.1.1.1 w1 hu1) hu2
    have hx1 := BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpar_z) ((BT.tree.mem_subtree_iff).mp hw1)
    have hux : u ∈ BT.bag x := by
      rcases BT.tree.ancestor_total ht1 hx1 with htx | hxt
      · exact mem_bag_of_anc_between hBT.1.1 htx hx1 htop_bag hu1
      · by_cases hEq : BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1) = x
        · exact hEq ▸ htop_bag
        · exfalso
          have hz_top : BT.tree.Ancestor z (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) := by
            rcases BT.tree.ancestor_total ((BT.tree.mem_subtree_iff).mp hw1) ht1 with h1 | h2
            · exact h1
            · have hdz := BT.tree.depth_eq_succ_of_parent hpar_z
              have hd1 := BT.tree.depth_le_of_ancestor hxt
              have hd2 := BT.tree.depth_le_of_ancestor h2
              by_cases hdEq : BT.tree.depth (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) = BT.tree.depth x
              · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxt hdEq.symm).symm hEq
              · rw [BT.tree.eq_of_ancestor_of_depth_eq h2 (by omega)]; exact BT.tree.ancestor_refl _
          have hy_top : BT.tree.Ancestor y (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) := by
            rcases BT.tree.ancestor_total ((BT.tree.mem_subtree_iff).mp hw2) ht2 with h1 | h2
            · exact h1
            · have hdy := BT.tree.depth_eq_succ_of_parent hpar_y
              have hd1 := BT.tree.depth_le_of_ancestor hxt
              have hd2 := BT.tree.depth_le_of_ancestor h2
              by_cases hdEq : BT.tree.depth (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) = BT.tree.depth x
              · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxt hdEq.symm).symm hEq
              · rw [BT.tree.eq_of_ancestor_of_depth_eq h2 (by omega)]; exact BT.tree.ancestor_refl _
          exact Finset.disjoint_left.mp (BT.tree.children_subtree_disjoint hy_ch hz_ch hne)
            ((BT.tree.mem_subtree_iff).mpr hy_top) ((BT.tree.mem_subtree_iff).mpr hz_top)
    exact Finset.disjoint_left.mp hcmpz_disj_bag huz hux
  -- Every vertex of `Gx.verts` belongs to `bag(x) ∪ bComponent(y) ∪ bComponent(z)`.
  have hGx_verts : ∀ w ∈ Gx.verts, w ∈ BT.bag x ∨ w ∈ BT.bComponent y ∨ w ∈ BT.bComponent z := by
    intro w hw
    by_cases hwx : w ∈ BT.bag x
    · exact Or.inl hwx
    · obtain ⟨t, ht, hwt⟩ := (BT.mem_bags_iff).mp hw
      have htx : t ≠ x := fun h => hwx (h ▸ hwt)
      have hxt : BT.tree.Ancestor x t := (BT.tree.mem_subtree_iff).mp ht
      -- `t` is in `subtree y` or `subtree z`!
      have ht_ch : t ∈ BT.tree.subtree y ∨ t ∈ BT.tree.subtree z := by
        suffices h : ∀ d : ℕ, ∀ s : V, BT.tree.depth s - BT.tree.depth x = d →
            BT.tree.Ancestor x s → s ≠ x → s ∈ BT.tree.subtree y ∨ s ∈ BT.tree.subtree z from
          h (BT.tree.depth t - BT.tree.depth x) t rfl hxt htx
        intro d; induction d with
        | zero =>
          intro s hd hxs hne'
          have := BT.tree.depth_le_of_ancestor hxs
          exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxs (by omega)).symm hne'
        | succ d ih =>
          intro s hd hxs hne'
          cases hp : BT.tree.parent s with
          | none =>
            have hsr := BT.tree.parent_eq_none_iff.mp hp
            have hle := BT.tree.depth_le_of_ancestor hxs
            have hs0 : BT.tree.depth s = 0 := hsr ▸ BT.tree.depth_root
            omega
          | some p =>
            by_cases hpx : p = x
            · have hs_ch : s ∈ BT.tree.children x := (BT.tree.mem_children_iff).mpr (hpx ▸ hp)
              rw [hch] at hs_ch
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs_ch
              rcases hs_ch with hsy | hsz
              · exact Or.inl (hsy ▸ BT.tree.self_mem_subtree y)
              · exact Or.inr (hsz ▸ BT.tree.self_mem_subtree z)
            · have hxp := BT.tree.ancestor_parent_of_ne hxs (Ne.symm hne') hp
              have hle := BT.tree.depth_le_of_ancestor hxp
              have hdp := BT.tree.depth_eq_succ_of_parent hp
              rcases ih p (by omega) hxp hpx with hp' | hp'
              · exact Or.inl ((BT.tree.mem_subtree_iff).mpr (BT.tree.ancestor_trans ((BT.tree.mem_subtree_iff).mp hp') (BT.tree.ancestor_of_parent hp)))
              · exact Or.inr ((BT.tree.mem_subtree_iff).mpr (BT.tree.ancestor_trans ((BT.tree.mem_subtree_iff).mp hp') (BT.tree.ancestor_of_parent hp)))
      rcases ht_ch with hty | htz
      · right; left
        exact Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨t, hty, hwt⟩, fun ha => hwx (hAdh_y_sub ha)⟩
      · right; right
        exact Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨t, htz, hwt⟩, fun ha => hwx (hAdh_z_sub ha)⟩
  -- Helper: split any walk starting outside `U` and ending in `U` at its FIRST visit to `U`.
  have hfirst_hit : ∀ {s t : ℕ} (U : Finset ℕ) (w : Gx.G.Walk s t), s ∉ U → t ∈ U →
      ∃ (d : ℕ) (w₁ : Gx.G.Walk s d) (w₂ : Gx.G.Walk d t),
        d ∈ U ∧
        w₁.length + w₂.length = w.length ∧
        (∀ v ∈ w₁.support, v ∈ w.support) ∧
        (∀ v ∈ w₂.support, v ∈ w.support) ∧
        (∀ v ∈ w₁.support, v ∈ U → v = d) := by
    intro s t U w
    induction w with
    | nil => intro hs ht; exact absurd ht hs
    | @cons a b c hab w' ih =>
      intro ha hc
      by_cases hb : b ∈ U
      · refine ⟨b, .cons hab .nil, w', hb, by simp; omega, ?_, ?_, ?_⟩
        · intro v hv
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (SimpleGraph.Walk.start_mem_support w')
        · intro v hv; exact List.mem_cons_of_mem _ hv
        · intro v hv hvU
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact absurd hvU ha
          · rfl
      · obtain ⟨d, w₁, w₂, hdU, hlen, hs1, hs2, hhit⟩ := ih hb hc
        refine ⟨d, .cons hab w₁, w₂, hdU, by simp; omega, ?_, ?_, ?_⟩
        · intro v hv
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
          rcases hv with rfl | hv'
          · exact Or.inl rfl
          · exact Or.inr (hs1 v hv')
        · intro v hv; exact List.mem_cons_of_mem _ (hs2 v hv)
        · intro v hv hvU
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact absurd hvU ha
          · exact hhit v hv' hvU
  -- Helper: any vertex in `Gy.verts ∩ (Y ∪ Z ∪ bag x)` belongs to `Y ∪ bAdhesion y`.
  have hmem_Ya : ∀ w, w ∈ Gy.verts → w ∈ Y ∪ Z ∪ BT.bag x → w ∈ Y ∪ BT.bAdhesion y := by
    intro w hw_Gy hw_U
    simp only [Finset.mem_union] at hw_U ⊢
    rcases hw_U with (hwY | hwZ) | hwB
    · exact Or.inl hwY
    · exact absurd hw_Gy (Finset.disjoint_left.mp hcmpz_disj_Gy (hZ hwZ))
    · right
      obtain ⟨t, ht, hwt⟩ := (BT.mem_bags_iff).mp hw_Gy
      have hwy := mem_bag_of_anc_between hBT.1.1
        (BT.tree.ancestor_of_parent hpar_y)
        ((BT.tree.mem_subtree_iff).mp ht) hwB hwt
      unfold BoundariedTD.bAdhesion; rw [hpar_y]; exact Finset.mem_inter.mpr ⟨hwy, hwB⟩
  have hmem_Za : ∀ w, w ∈ Gz.verts → w ∈ Y ∪ Z ∪ BT.bag x → w ∈ Z ∪ BT.bAdhesion z := by
    intro w hw_Gz hw_U
    simp only [Finset.mem_union] at hw_U ⊢
    rcases hw_U with (hwY | hwZ) | hwB
    · exact absurd hw_Gz (Finset.disjoint_left.mp hcmpy_disj_Gz (hY hwY))
    · exact Or.inl hwZ
    · right
      obtain ⟨t, ht, hwt⟩ := (BT.mem_bags_iff).mp hw_Gz
      have hwz := mem_bag_of_anc_between hBT.1.1
        (BT.tree.ancestor_of_parent hpar_z)
        ((BT.tree.mem_subtree_iff).mp ht) hwB hwt
      unfold BoundariedTD.bAdhesion; rw [hpar_z]; exact Finset.mem_inter.mpr ⟨hwz, hwB⟩
  -- Helper: endpoints of any `Gy.G.Adj` (resp. `Gz.G.Adj`) lie in `Gy.verts` (resp. `Gz.verts`).
  have hGy_adj_verts : ∀ {a b}, Gy.G.Adj a b → a ∈ Gy.verts ∧ b ∈ Gy.verts := by
    intro a b ⟨_, w, hw, he⟩
    obtain ⟨u', _, v', _, hu', hv', hadj', hsym, htop⟩ := (hBT.1.2 w s(a, b)).mp he
    have hsp := BT.toRootedTD.topEdgeNode_spec hBT.1.1 hu' hv' hadj'
    rw [htop] at hsp
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩⟩
    · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩⟩
  have hGz_adj_verts : ∀ {a b}, Gz.G.Adj a b → a ∈ Gz.verts ∧ b ∈ Gz.verts := by
    intro a b ⟨_, w, hw, he⟩
    obtain ⟨u', _, v', _, hu', hv', hadj', hsym, htop⟩ := (hBT.1.2 w s(a, b)).mp he
    have hsp := BT.toRootedTD.topEdgeNode_spec hBT.1.1 hu' hv' hadj'
    rw [htop] at hsp
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩⟩
    · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩⟩
  -- Prove `torso Gx.G Gx.verts A = torso Gxyz (Y ∪ Z ∪ BT.bag x) A` by showing both directions!
  ext u v
  simp only [torso]
  constructor
  · -- Forward: compress a walk in `Gx` internally disjoint from `A` into a walk in `Gxyz` on `Y ∪ Z ∪ bag x`!
    rintro ⟨hne, huA, hvA, p, hp_V, hp_int⟩
    refine ⟨hne, huA, hvA, ?_⟩
    -- Stronger induction on walk length for any walk `q : Gx.G.Walk a b` with `a, b ∈ Y ∪ Z ∪ bag x`,
    -- avoiding `A` strictly internally (`∀ w ∈ q.support, w ∈ A → w = a ∨ w = b`), and assuming
    -- `a ∉ q.tail.support`? Even cleaner: avoid `A` on ALL vertices except `a` and `b`, and when
    -- `a ∈ qrest.support`, immediately shorten to `qrest.dropUntil a` (strictly shorter length)!
    have hcomp : ∀ n : ℕ, ∀ {a b : ℕ} (q : Gx.G.Walk a b), q.length ≤ n →
        a ∈ Y ∪ Z ∪ BT.bag x → b ∈ Y ∪ Z ∪ BT.bag x →
        (∀ w ∈ q.support, w ∈ Gx.verts) →
        (∀ w ∈ q.support, w ∈ A → w = a ∨ w = b) →
        ∃ q' : Gxyz.Walk a b, (∀ w ∈ q'.support, w ∈ Y ∪ Z ∪ BT.bag x) ∧
          (∀ w ∈ q'.support, w ∈ A → w = a ∨ w = b) := by
      intro n
      induction n with
      | zero =>
        intro a b q hlen ha _ _ _
        cases q with
        | nil =>
          exact ⟨.nil, fun w hw => by simp at hw; exact hw ▸ ha, fun w hw _ => by simp at hw; left; exact hw⟩
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro a b q hlen ha hb hqV hqA
        cases q with
        | nil =>
          exact ⟨.nil, fun w hw => by simp at hw; exact hw ▸ ha, fun w hw _ => by simp at hw; left; exact hw⟩
        | @cons _ c _ hadj_ac qrest =>
          -- If `a ∈ qrest.support`, jump directly to the subwalk `qrest.dropUntil a` (strictly shorter)!
          by_cases ha_revisit : a ∈ qrest.support
          · have hdrop_len : (qrest.dropUntil a ha_revisit).length ≤ qrest.length :=
              SimpleGraph.Walk.length_dropUntil_le_length qrest ha_revisit
            exact ih (qrest.dropUntil a ha_revisit) (by simp at hlen; omega) ha hb
              (fun w hw => hqV w (List.mem_cons_of_mem _ (SimpleGraph.Walk.support_dropUntil_subset_support qrest ha_revisit hw)))
              (fun w hw hwA => hqA w (List.mem_cons_of_mem _ (SimpleGraph.Walk.support_dropUntil_subset_support qrest ha_revisit hw)) hwA)
          -- Now `a ∉ qrest.support`, so EVERY `w ∈ qrest.support ∩ A` MUST equal `b`!
          · have hqrest_A : ∀ w ∈ qrest.support, w ∈ A → w = b := fun w hw hwA => by
              rcases hqA w (List.mem_cons_of_mem _ hw) hwA with rfl | rfl
              · exact absurd hw ha_revisit
              · rfl
            by_cases hc : c ∈ Y ∪ Z ∪ BT.bag x
            · -- Case 1: `c ∈ Y ∪ Z ∪ BT.bag x` -> `(a, c)` is a single edge of `Gxyz`!
              have hadj_Gxyz : Gxyz.Adj a c := by
                rcases inducedBG_adj_cases BT hBT hadj_ac with ⟨hne', haB, hcB, he⟩ | ⟨ch, hch_mem, hch_adj⟩
                · exact Or.inr (Or.inr ⟨hne', haB, hcB, he⟩)
                · rw [hch] at hch_mem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hch_mem
                  rcases hch_mem with rfl | rfl
                  · have ⟨ha_Gy, hc_Gy⟩ := hGy_adj_verts hch_adj
                    left; rw [torsoFinGraph_toSimpleGraph]
                    exact adj_torso_of_adj
                      (Finset.union_subset (fun w hw => (Finset.mem_sdiff.mp (hY hw)).1) Gy.bnd_sub)
                      (hmem_Ya a ha_Gy ha) (hmem_Ya c hc_Gy hc) hch_adj
                  · have ⟨ha_Gz, hc_Gz⟩ := hGz_adj_verts hch_adj
                    right; left; rw [torsoFinGraph_toSimpleGraph]
                    exact adj_torso_of_adj
                      (Finset.union_subset (fun w hw => (Finset.mem_sdiff.mp (hZ hw)).1) Gz.bnd_sub)
                      (hmem_Za a ha_Gz ha) (hmem_Za c hc_Gz hc) hch_adj
              obtain ⟨q', hq'V, hq'A⟩ := ih qrest (by simp at hlen; omega) hc hb
                (fun w hw => hqV w (List.mem_cons_of_mem _ hw))
                (fun w hw hwA => Or.inr (hqrest_A w hw hwA))
              refine ⟨.cons hadj_Gxyz q',
                fun w hw => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                  rcases hw with rfl | hw'
                  · exact ha
                  · exact hq'V w hw',
                fun w hw hwA => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                  rcases hw with rfl | hw'
                  · exact Or.inl rfl
                  · rcases hq'A w hw' hwA with hwc | rfl
                    · exact Or.inr (hwc.trans (hqrest_A c (SimpleGraph.Walk.start_mem_support qrest) (hwc ▸ hwA)))
                    · exact Or.inr rfl⟩
            · -- Case 2: `c ∉ Y ∪ Z ∪ BT.bag x`! Follow `qrest` to its FIRST hit `d ∈ Y ∪ Z ∪ BT.bag x`.
              obtain ⟨d, w₁, w₂, hdU, hlen_w, hs1, hs2, hhit⟩ := hfirst_hit (Y ∪ Z ∪ BT.bag x) qrest hc hb
              -- `d ≠ a` since `d ∈ qrest.support` and `a ∉ qrest.support`.
              have hda : a ≠ d := fun heq => ha_revisit (heq ▸ hs1 d (SimpleGraph.Walk.end_mem_support w₁))
              -- Every vertex of `w₁` strictly before `d` is outside `Y ∪ Z ∪ bag x`!
              have hc_Gx : c ∈ Gx.verts := hqV c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support qrest))
              have hc_cmp : c ∈ BT.bComponent y ∨ c ∈ BT.bComponent z := by
                rcases hGx_verts c hc_Gx with hB | hcy | hcz
                · exact absurd (Finset.mem_union_right _ hB) hc
                · exact Or.inl hcy
                · exact Or.inr hcz
              -- Lift `cons hadj_ac w₁` into `Gy` (if `c ∈ bComponent y`) or `Gz` (if `c ∈ bComponent z`)!
              have hadj_ad : Gxyz.Adj a d := by
                rcases hc_cmp with hcy | hcz
                · -- Every non-`d` vertex of `w₁` stays in `bComponent y`, so `cons hadj_ac w₁` lives in `Gy`!
                  have hstay_y : ∀ {s t : ℕ} (w : Gx.G.Walk s t),
                      s ∈ BT.bComponent y →
                      (∀ v ∈ w.support, v ∈ Gx.verts) →
                      (∀ v ∈ w.support, v ∈ Y ∪ Z ∪ BT.bag x → v = t) →
                      ∃ wy : Gy.G.Walk s t, (∀ v ∈ wy.support, v ∈ w.support) := by
                    intro s t w
                    induction w with
                    | nil => intro _ _ _; exact ⟨.nil, fun _ hv => hv⟩
                    | @cons s₁ s₂ t' h12 w' ihw =>
                      intro hs₁ hwV hwh
                      have h12_y : Gy.G.Adj s₁ s₂ := inducedBG_adj_from_bComponent BT hBT hy_ch hs₁ h12
                      by_cases hs₂U : s₂ ∈ Y ∪ Z ∪ BT.bag x
                      · have hs₂_eq : s₂ = t' := hwh s₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w')) hs₂U
                        subst hs₂_eq
                        refine ⟨.cons h12_y .nil, fun v hv => ?_⟩
                        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                          List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
                        rcases hv with rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr (SimpleGraph.Walk.start_mem_support w')
                      · have hs₂_Gy : s₂ ∈ Gy.verts := (hGy_adj_verts h12_y).2
                        have hs₂_cmpy : s₂ ∈ BT.bComponent y :=
                          Finset.mem_sdiff.mpr ⟨hs₂_Gy, fun hadh => hs₂U (Finset.mem_union_right _ (hAdh_y_sub hadh))⟩
                        obtain ⟨wy', hwy'⟩ := ihw hs₂_cmpy
                          (fun v hv => hwV v (List.mem_cons_of_mem _ hv))
                          (fun v hv hvU => hwh v (List.mem_cons_of_mem _ hv) hvU)
                        refine ⟨.cons h12_y wy', fun v hv => ?_⟩
                        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
                        rcases hv with rfl | hv'
                        · exact Or.inl rfl
                        · exact Or.inr (hwy' v hv')
                  have hac_y : Gy.G.Adj a c := (inducedBG_adj_from_bComponent BT hBT hy_ch hcy hadj_ac.symm).symm
                  obtain ⟨wy₁, hwy₁_sub⟩ := hstay_y w₁ hcy
                    (fun v hv => hqV v (List.mem_cons_of_mem _ (hs1 v hv))) hhit
                  let wy : Gy.G.Walk a d := .cons hac_y wy₁
                  have ha_Gy : a ∈ Gy.verts := (hGy_adj_verts hac_y).1
                  have hd_Gy : d ∈ Gy.verts := by
                    cases wy₁ with
                    | nil => exact (hGy_adj_verts hac_y).2
                    | cons h' w' =>
                      have hlast : ∀ {s t : ℕ} (w : Gy.G.Walk s t), s ∈ Gy.verts → t ∈ Gy.verts := by
                        intro s t w; induction w with
                        | nil => intro hs; exact hs
                        | cons h _ ihw => intro _; exact ihw (hGy_adj_verts h).2
                      exact hlast (.cons h' w') (hGy_adj_verts h').1
                  left; rw [torsoFinGraph_toSimpleGraph]
                  refine ⟨hda, hmem_Ya a ha_Gy ha, hmem_Ya d hd_Gy hdU, wy, ?_, ?_⟩
                  · intro v hv
                    simp only [wy, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                    rcases hv with rfl | hv'
                    · exact ha_Gy
                    · have hsub_s : ∀ {s t : ℕ} (w : Gy.G.Walk s t), s ∈ Gy.verts → ∀ x ∈ w.support, x ∈ Gy.verts := by
                        intro s t w; induction w with
                        | nil => intro hs x hx; simp at hx; exact hx ▸ hs
                        | cons h _ ihw =>
                          intro hs x hx; simp at hx
                          rcases hx with rfl | hx'
                          · exact hs
                          · exact ihw (hGy_adj_verts h).2 x hx'
                      exact hsub_s wy₁ (hGy_adj_verts hac_y).2 v hv'
                  · intro v hv hvYa
                    simp only [wy, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                    rcases hv with rfl | hv'
                    · exact Or.inl rfl
                    · right
                      have hvU : v ∈ Y ∪ Z ∪ BT.bag x := by
                        simp only [Finset.mem_union] at hvYa ⊢
                        rcases hvYa with hvY | hvAdh
                        · exact Or.inl (Or.inl hvY)
                        · exact Or.inr (hAdh_y_sub hvAdh)
                      exact hhit v (hwy₁_sub v hv') hvU
                · -- Symmetric: `c ∈ bComponent z`, lift into `Gz`!
                  have hstay_z : ∀ {s t : ℕ} (w : Gx.G.Walk s t),
                      s ∈ BT.bComponent z →
                      (∀ v ∈ w.support, v ∈ Gx.verts) →
                      (∀ v ∈ w.support, v ∈ Y ∪ Z ∪ BT.bag x → v = t) →
                      ∃ wz : Gz.G.Walk s t, (∀ v ∈ wz.support, v ∈ w.support) := by
                    intro s t w
                    induction w with
                    | nil => intro _ _ _; exact ⟨.nil, fun _ hv => hv⟩
                    | @cons s₁ s₂ t' h12 w' ihw =>
                      intro hs₁ hwV hwh
                      have h12_z : Gz.G.Adj s₁ s₂ := inducedBG_adj_from_bComponent BT hBT hz_ch hs₁ h12
                      by_cases hs₂U : s₂ ∈ Y ∪ Z ∪ BT.bag x
                      · have hs₂_eq : s₂ = t' := hwh s₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w')) hs₂U
                        subst hs₂_eq
                        refine ⟨.cons h12_z .nil, fun v hv => ?_⟩
                        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                          List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
                        rcases hv with rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr (SimpleGraph.Walk.start_mem_support w')
                      · have hs₂_Gz : s₂ ∈ Gz.verts := (hGz_adj_verts h12_z).2
                        have hs₂_cmpz : s₂ ∈ BT.bComponent z :=
                          Finset.mem_sdiff.mpr ⟨hs₂_Gz, fun hadh => hs₂U (Finset.mem_union_right _ (hAdh_z_sub hadh))⟩
                        obtain ⟨wz', hwz'⟩ := ihw hs₂_cmpz
                          (fun v hv => hwV v (List.mem_cons_of_mem _ hv))
                          (fun v hv hvU => hwh v (List.mem_cons_of_mem _ hv) hvU)
                        refine ⟨.cons h12_z wz', fun v hv => ?_⟩
                        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
                        rcases hv with rfl | hv'
                        · exact Or.inl rfl
                        · exact Or.inr (hwz' v hv')
                  have hac_z : Gz.G.Adj a c := (inducedBG_adj_from_bComponent BT hBT hz_ch hcz hadj_ac.symm).symm
                  obtain ⟨wz₁, hwz₁_sub⟩ := hstay_z w₁ hcz
                    (fun v hv => hqV v (List.mem_cons_of_mem _ (hs1 v hv))) hhit
                  let wz : Gz.G.Walk a d := .cons hac_z wz₁
                  have ha_Gz : a ∈ Gz.verts := (hGz_adj_verts hac_z).1
                  have hd_Gz : d ∈ Gz.verts := by
                    have hlast : ∀ {s t : ℕ} (w : Gz.G.Walk s t), s ∈ Gz.verts → t ∈ Gz.verts := by
                      intro s t w; induction w with
                      | nil => intro hs; exact hs
                      | cons h _ ihw => intro _; exact ihw (hGz_adj_verts h).2
                    exact hlast wz₁ (hGz_adj_verts hac_z).2
                  right; left; rw [torsoFinGraph_toSimpleGraph]
                  refine ⟨hda, hmem_Za a ha_Gz ha, hmem_Za d hd_Gz hdU, wz, ?_, ?_⟩
                  · intro v hv
                    simp only [wz, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                    rcases hv with rfl | hv'
                    · exact ha_Gz
                    · have hsub_s : ∀ {s t : ℕ} (w : Gz.G.Walk s t), s ∈ Gz.verts → ∀ x ∈ w.support, x ∈ Gz.verts := by
                        intro s t w; induction w with
                        | nil => intro hs x hx; simp at hx; exact hx ▸ hs
                        | cons h _ ihw =>
                          intro hs x hx; simp at hx
                          rcases hx with rfl | hx'
                          · exact hs
                          · exact ihw (hGz_adj_verts h).2 x hx'
                      exact hsub_s wz₁ (hGz_adj_verts hac_z).2 v hv'
                  · intro v hv hvZa
                    simp only [wz, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                    rcases hv with rfl | hv'
                    · exact Or.inl rfl
                    · right
                      have hvU : v ∈ Y ∪ Z ∪ BT.bag x := by
                        simp only [Finset.mem_union] at hvZa ⊢
                        rcases hvZa with hvZ | hvAdh
                        · exact Or.inl (Or.inr hvZ)
                        · exact Or.inr (hAdh_z_sub hvAdh)
                      exact hhit v (hwz₁_sub v hv') hvU
              -- Now recurse on `w₂ : Gx.G.Walk d b` (`w₂.length ≤ qrest.length ≤ n`)!
              obtain ⟨q', hq'V, hq'A⟩ := ih w₂ (by simp at hlen; omega) hdU hb
                (fun w hw => hqV w (List.mem_cons_of_mem _ (hs2 w hw)))
                (fun w hw hwA => Or.inr (hqrest_A w (hs2 w hw) hwA))
              refine ⟨.cons hadj_ad q',
                fun w hw => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                  rcases hw with rfl | hw'
                  · exact ha
                  · exact hq'V w hw',
                fun w hw hwA => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                  rcases hw with rfl | hw'
                  · exact Or.inl rfl
                  · rcases hq'A w hw' hwA with hwd | rfl
                    · exact Or.inr (hqrest_A w (hwd ▸ hs2 d (SimpleGraph.Walk.start_mem_support w₂)) hwA)
                    · exact Or.inr rfl⟩
    have haU : u ∈ Y ∪ Z ∪ BT.bag x := by
      simp only [A, Finset.mem_union] at huA
      simp only [Finset.mem_union]
      rcases huA with ((h | h) | h) | h
      · exact Or.inr (Finset.mem_sdiff.mp (hX h)).1
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (BT.bAdhesion_subset_bag hBT x h)
    have hbU : v ∈ Y ∪ Z ∪ BT.bag x := by
      simp only [A, Finset.mem_union] at hvA
      simp only [Finset.mem_union]
      rcases hvA with ((h | h) | h) | h
      · exact Or.inr (Finset.mem_sdiff.mp (hX h)).1
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (BT.bAdhesion_subset_bag hBT x h)
    exact hcomp p.length p le_rfl haU hbU hp_V hp_int
  · -- Backward: expand each edge of `Gxyz` back to a walk in `Gx` internally disjoint from `A`!
    rintro ⟨hne, huA, hvA, p, hp_V, hp_int⟩
    refine ⟨hne, huA, hvA, ?_⟩
    have hexpand_edge : ∀ {a b : ℕ}, Gxyz.Adj a b →
        ∃ q : Gx.G.Walk a b, (∀ w ∈ q.support, w ∈ Gx.verts) ∧
          (∀ w ∈ q.support, w ∈ A → w = a ∨ w = b) := by
      intro a b hadj
      rcases hadj with hy_adj | hz_adj | ⟨hne', haB, hbB, he⟩
      · rw [torsoFinGraph_toSimpleGraph] at hy_adj
        obtain ⟨_, _, _, qy, hqy_V, hqy_int⟩ := hy_adj
        let fy : Gy.G →g Gx.G := ⟨id, fun {s t} ⟨h1, w, hw, he⟩ => ⟨h1, w, hsub_yx hw, he⟩⟩
        let qx : Gx.G.Walk a b := qy.map fy
        refine ⟨qx, fun w hw => hGy_sub_Gx (hqy_V w (by simpa [qx, fy] using hw)), fun w hw hwA => ?_⟩
        have hw' : w ∈ qy.support := by simpa [qx, fy] using hw
        have hw_Ya : w ∈ Y ∪ BT.bAdhesion y := by
          have hw_Gy := hqy_V w hw'
          simp only [A, Finset.mem_union] at hwA
          have hwU : w ∈ Y ∪ Z ∪ BT.bag x := by
            simp only [Finset.mem_union]
            rcases hwA with ((hwX | hwY) | hwZ) | hwAdh
            · exact Or.inr (Finset.mem_sdiff.mp (hX hwX)).1
            · exact Or.inl (Or.inl hwY)
            · exact Or.inl (Or.inr hwZ)
            · exact Or.inr (BT.bAdhesion_subset_bag hBT x hwAdh)
          exact hmem_Ya w hw_Gy hwU
        exact hqy_int w hw' hw_Ya
      · rw [torsoFinGraph_toSimpleGraph] at hz_adj
        obtain ⟨_, _, _, qz, hqz_V, hqz_int⟩ := hz_adj
        let fz : Gz.G →g Gx.G := ⟨id, fun {s t} ⟨h1, w, hw, he⟩ => ⟨h1, w, hsub_zx hw, he⟩⟩
        let qx : Gx.G.Walk a b := qz.map fz
        refine ⟨qx, fun w hw => hGz_sub_Gx (hqz_V w (by simpa [qx, fz] using hw)), fun w hw hwA => ?_⟩
        have hw' : w ∈ qz.support := by simpa [qx, fz] using hw
        have hw_Za : w ∈ Z ∪ BT.bAdhesion z := by
          have hw_Gz := hqz_V w hw'
          simp only [A, Finset.mem_union] at hwA
          have hwU : w ∈ Y ∪ Z ∪ BT.bag x := by
            simp only [Finset.mem_union]
            rcases hwA with ((hwX | hwY) | hwZ) | hwAdh
            · exact Or.inr (Finset.mem_sdiff.mp (hX hwX)).1
            · exact Or.inl (Or.inl hwY)
            · exact Or.inl (Or.inr hwZ)
            · exact Or.inr (BT.bAdhesion_subset_bag hBT x hwAdh)
          exact hmem_Za w hw_Gz hwU
        exact hqz_int w hw' hw_Za
      · refine ⟨.cons ⟨hne', x, BT.tree.self_mem_subtree x, he⟩ .nil, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hbag_x_sub haB
          · rcases List.mem_cons.mp hw' with rfl | hw''
            · exact hbag_x_sub hbB
            · cases hw''
        · intro w hw _
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hw' with rfl | hw''
            · exact Or.inr rfl
            · cases hw''
    -- Generalize walk expansion with fixed endpoints `u, v`:
    have hexpand_walk : ∀ {a b : ℕ} (w : Gxyz.Walk a b),
        (∀ z ∈ w.support, z ∈ Y ∪ Z ∪ BT.bag x) →
        (∀ z ∈ w.support, z ∈ A → z = u ∨ z = v) →
        ∃ q : Gx.G.Walk a b, (∀ z ∈ q.support, z ∈ Gx.verts) ∧
          (∀ z ∈ q.support, z ∈ A → z = u ∨ z = v) := by
      intro a b w
      induction w with
      | @nil a =>
        intro hwV hwA
        have ha_Gx : a ∈ Gx.verts := by
          have haU := hwV a (by simp)
          simp only [Finset.mem_union] at haU
          rcases haU with (haY | haZ) | haB
          · exact hGy_sub_Gx (Finset.mem_sdiff.mp (hY haY)).1
          · exact hGz_sub_Gx (Finset.mem_sdiff.mp (hZ haZ)).1
          · exact hbag_x_sub haB
        exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ ha_Gx,
          fun z hz hzA => by simp at hz; exact hwA z (by simp [hz]) hzA⟩
      | @cons a c b hadj_ac wrest ih =>
        intro hwV hwA
        obtain ⟨q1, hq1V, hq1A⟩ := hexpand_edge hadj_ac
        obtain ⟨q2, hq2V, hq2A⟩ := ih
          (fun z hz => hwV z (List.mem_cons_of_mem _ hz))
          (fun z hz hzA => hwA z (List.mem_cons_of_mem _ hz) hzA)
        refine ⟨q1.append q2, fun z hz => ?_, fun z hz hzA => ?_⟩
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
          rcases hz with hz | hz
          · exact hq1V z hz
          · exact hq2V z (List.mem_of_mem_tail hz)
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
          rcases hz with hz | hz
          · rcases hq1A z hz hzA with rfl | rfl
            · exact hwA z (by simp) hzA
            · exact hwA z (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support wrest)) hzA
          · exact hq2A z (List.mem_of_mem_tail hz) hzA
    exact hexpand_walk p hp_V hp_int

/-- **Claim A.5 (1-child case)** (`[Dyn2023, App. A.2]`):
the exact analogue of `claim_A_5` when `x` has a single child `y` (taking empty dummy second child). -/
theorem claim_A_5_one {BG : BoundariedGraph} (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG)
    {x y : V} (hch : BT.tree.children x = {y})
    {X Y : Finset ℕ}
    (hX : X ⊆ BT.bag x \ BT.bAdhesion x)
    (hY : Y ⊆ BT.bComponent y) :
    let Gx := BT.inducedBG hBT x
    let Gy := BT.inducedBG hBT y
    let Hy := torsoFinGraph Gy.G Gy.verts (Y ∪ BT.bAdhesion y)
    let Hz : FinGraph := ⟨∅, ∅⟩
    let Gxy := combinedSimpleGraph Hy Hz (BT.bag x) (BT.edges x)
    let A := X ∪ Y ∪ BT.bAdhesion x
    torso Gx.G Gx.verts A = torso Gxy (Y ∪ BT.bag x) A := by
  intro Gx Gy Hy Hz Gxy A
  have hy_ch : y ∈ BT.tree.children x := by rw [hch]; simp
  have hpar_y : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy_ch
  have hsub_yx : BT.tree.subtree y ⊆ BT.tree.subtree x := fun w hw =>
    (BT.tree.mem_subtree_iff).mpr (BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpar_y)
      ((BT.tree.mem_subtree_iff).mp hw))
  have hGy_sub_Gx : Gy.verts ⊆ Gx.verts := fun w hw => by
    obtain ⟨t, ht, hwt⟩ := (BT.mem_bags_iff).mp hw
    exact (BT.mem_bags_iff).mpr ⟨t, hsub_yx ht, hwt⟩
  have hAdh_y_sub : BT.bAdhesion y ⊆ BT.bag x := by
    unfold BoundariedTD.bAdhesion; rw [hpar_y]; exact Finset.inter_subset_right
  have hbag_x_sub : BT.bag x ⊆ Gx.verts := fun w hw =>
    (BT.mem_bags_iff).mpr ⟨x, BT.tree.self_mem_subtree x, hw⟩
  have hGx_verts : ∀ w ∈ Gx.verts, w ∈ BT.bag x ∨ w ∈ BT.bComponent y := by
    intro w hw
    by_cases hwx : w ∈ BT.bag x
    · exact Or.inl hwx
    · obtain ⟨t, ht, hwt⟩ := (BT.mem_bags_iff).mp hw
      have htx : t ≠ x := fun h => hwx (h ▸ hwt)
      have hxt : BT.tree.Ancestor x t := (BT.tree.mem_subtree_iff).mp ht
      have hty : t ∈ BT.tree.subtree y := by
        suffices h : ∀ d : ℕ, ∀ s : V, BT.tree.depth s - BT.tree.depth x = d →
            BT.tree.Ancestor x s → s ≠ x → s ∈ BT.tree.subtree y from
          h (BT.tree.depth t - BT.tree.depth x) t rfl hxt htx
        intro d; induction d with
        | zero =>
          intro s hd hxs hne'
          have := BT.tree.depth_le_of_ancestor hxs
          exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxs (by omega)).symm hne'
        | succ d ih =>
          intro s hd hxs hne'
          cases hp : BT.tree.parent s with
          | none =>
            have hsr := BT.tree.parent_eq_none_iff.mp hp
            have hle := BT.tree.depth_le_of_ancestor hxs
            have hs0 : BT.tree.depth s = 0 := hsr ▸ BT.tree.depth_root
            omega
          | some p =>
            by_cases hpx : p = x
            · have hs_ch : s ∈ BT.tree.children x := (BT.tree.mem_children_iff).mpr (hpx ▸ hp)
              rw [hch, Finset.mem_singleton] at hs_ch
              rw [hs_ch]; exact BT.tree.self_mem_subtree y
            · have hxp := BT.tree.ancestor_parent_of_ne hxs (Ne.symm hne') hp
              have hle := BT.tree.depth_le_of_ancestor hxp
              have hdp := BT.tree.depth_eq_succ_of_parent hp
              exact (BT.tree.mem_subtree_iff).mpr
                (BT.tree.ancestor_trans ((BT.tree.mem_subtree_iff).mp (ih p (by omega) hxp hpx))
                  (BT.tree.ancestor_of_parent hp))
      exact Or.inr (Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨t, hty, hwt⟩, fun ha => hwx (hAdh_y_sub ha)⟩)
  have hmem_Ya : ∀ w, w ∈ Gy.verts → w ∈ Y ∪ BT.bag x → w ∈ Y ∪ BT.bAdhesion y := by
    intro w hw_Gy hw_U
    simp only [Finset.mem_union] at hw_U ⊢
    rcases hw_U with hwY | hwB
    · exact Or.inl hwY
    · right
      obtain ⟨t, ht, hwt⟩ := (BT.mem_bags_iff).mp hw_Gy
      have hwy := mem_bag_of_anc_between hBT.1.1
        (BT.tree.ancestor_of_parent hpar_y)
        ((BT.tree.mem_subtree_iff).mp ht) hwB hwt
      unfold BoundariedTD.bAdhesion; rw [hpar_y]; exact Finset.mem_inter.mpr ⟨hwy, hwB⟩
  have hGy_adj_verts : ∀ {a b}, Gy.G.Adj a b → a ∈ Gy.verts ∧ b ∈ Gy.verts := by
    intro a b ⟨_, w, hw, he⟩
    obtain ⟨u', _, v', _, hu', hv', hadj', hsym, htop⟩ := (hBT.1.2 w s(a, b)).mp he
    have hsp := BT.toRootedTD.topEdgeNode_spec hBT.1.1 hu' hv' hadj'
    rw [htop] at hsp
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩⟩
    · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩⟩
  have hfirst_hit : ∀ {s t : ℕ} (U : Finset ℕ) (w : Gx.G.Walk s t), s ∉ U → t ∈ U →
      ∃ (d : ℕ) (w₁ : Gx.G.Walk s d) (w₂ : Gx.G.Walk d t),
        d ∈ U ∧
        w₁.length + w₂.length = w.length ∧
        (∀ v ∈ w₁.support, v ∈ w.support) ∧
        (∀ v ∈ w₂.support, v ∈ w.support) ∧
        (∀ v ∈ w₁.support, v ∈ U → v = d) := by
    intro s t U w
    induction w with
    | nil => intro hs ht; exact absurd ht hs
    | @cons a b c hab w' ih =>
      intro ha hc
      by_cases hb : b ∈ U
      · refine ⟨b, .cons hab .nil, w', hb, by simp; omega, ?_, ?_, ?_⟩
        · intro v hv
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (SimpleGraph.Walk.start_mem_support w')
        · intro v hv; exact List.mem_cons_of_mem _ hv
        · intro v hv hvU
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact absurd hvU ha
          · rfl
      · obtain ⟨d, w₁, w₂, hdU, hlen, hs1, hs2, hhit⟩ := ih hb hc
        refine ⟨d, .cons hab w₁, w₂, hdU, by simp; omega, ?_, ?_, ?_⟩
        · intro v hv
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
          rcases hv with rfl | hv'
          · exact Or.inl rfl
          · exact Or.inr (hs1 v hv')
        · intro v hv; exact List.mem_cons_of_mem _ (hs2 v hv)
        · intro v hv hvU
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact absurd hvU ha
          · exact hhit v hv' hvU
  ext u v
  simp only [torso]
  constructor
  · rintro ⟨hne, huA, hvA, p, hp_V, hp_int⟩
    refine ⟨hne, huA, hvA, ?_⟩
    have hcomp : ∀ n : ℕ, ∀ {a b : ℕ} (q : Gx.G.Walk a b), q.length ≤ n →
        a ∈ Y ∪ BT.bag x → b ∈ Y ∪ BT.bag x →
        (∀ w ∈ q.support, w ∈ Gx.verts) →
        (∀ w ∈ q.support, w ∈ A → w = a ∨ w = b) →
        ∃ q' : Gxy.Walk a b, (∀ w ∈ q'.support, w ∈ Y ∪ BT.bag x) ∧
          (∀ w ∈ q'.support, w ∈ A → w = a ∨ w = b) := by
      intro n; induction n with
      | zero =>
        intro a b q hlen ha _ _ _
        cases q with
        | nil =>
          exact ⟨.nil, fun w hw => by simp at hw; exact hw ▸ ha, fun w hw _ => by simp at hw; left; exact hw⟩
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro a b q hlen ha hb hqV hqA
        cases q with
        | nil =>
          exact ⟨.nil, fun w hw => by simp at hw; exact hw ▸ ha, fun w hw _ => by simp at hw; left; exact hw⟩
        | @cons _ c _ hadj_ac qrest =>
          by_cases ha_revisit : a ∈ qrest.support
          · have hdrop_len := SimpleGraph.Walk.length_dropUntil_le_length qrest ha_revisit
            exact ih (qrest.dropUntil a ha_revisit) (by simp at hlen; omega) ha hb
              (fun w hw => hqV w (List.mem_cons_of_mem _ (SimpleGraph.Walk.support_dropUntil_subset_support qrest ha_revisit hw)))
              (fun w hw hwA => hqA w (List.mem_cons_of_mem _ (SimpleGraph.Walk.support_dropUntil_subset_support qrest ha_revisit hw)) hwA)
          · have hqrest_A : ∀ w ∈ qrest.support, w ∈ A → w = b := fun w hw hwA => by
              rcases hqA w (List.mem_cons_of_mem _ hw) hwA with rfl | rfl
              · exact absurd hw ha_revisit
              · rfl
            by_cases hc : c ∈ Y ∪ BT.bag x
            · have hadj_Gxy : Gxy.Adj a c := by
                rcases inducedBG_adj_cases BT hBT hadj_ac with ⟨hne', haB, hcB, he⟩ | ⟨ch, hch_mem, hch_adj⟩
                · exact Or.inr (Or.inr ⟨hne', haB, hcB, he⟩)
                · rw [hch, Finset.mem_singleton] at hch_mem; subst hch_mem
                  have ⟨ha_Gy, hc_Gy⟩ := hGy_adj_verts hch_adj
                  left; rw [torsoFinGraph_toSimpleGraph]
                  exact adj_torso_of_adj
                    (Finset.union_subset (fun w hw => (Finset.mem_sdiff.mp (hY hw)).1) Gy.bnd_sub)
                    (hmem_Ya a ha_Gy ha) (hmem_Ya c hc_Gy hc) hch_adj
              obtain ⟨q', hq'V, hq'A⟩ := ih qrest (by simp at hlen; omega) hc hb
                (fun w hw => hqV w (List.mem_cons_of_mem _ hw))
                (fun w hw hwA => Or.inr (hqrest_A w hw hwA))
              refine ⟨.cons hadj_Gxy q',
                fun w hw => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                  rcases hw with rfl | hw'
                  · exact ha
                  · exact hq'V w hw',
                fun w hw hwA => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                  rcases hw with rfl | hw'
                  · exact Or.inl rfl
                  · rcases hq'A w hw' hwA with hwc | rfl
                    · exact Or.inr (hwc.trans (hqrest_A c (SimpleGraph.Walk.start_mem_support qrest) (hwc ▸ hwA)))
                    · exact Or.inr rfl⟩
            · obtain ⟨d, w₁, w₂, hdU, hlen_w, hs1, hs2, hhit⟩ := hfirst_hit (Y ∪ BT.bag x) qrest hc hb
              have hda : a ≠ d := fun heq => ha_revisit (heq ▸ hs1 d (SimpleGraph.Walk.end_mem_support w₁))
              have hc_Gx : c ∈ Gx.verts := hqV c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support qrest))
              have hcy : c ∈ BT.bComponent y := by
                rcases hGx_verts c hc_Gx with hB | hcy
                · exact absurd (Finset.mem_union_right _ hB) hc
                · exact hcy
              have hstay_y : ∀ {s t : ℕ} (w : Gx.G.Walk s t),
                  s ∈ BT.bComponent y →
                  (∀ v ∈ w.support, v ∈ Gx.verts) →
                  (∀ v ∈ w.support, v ∈ Y ∪ BT.bag x → v = t) →
                  ∃ wy : Gy.G.Walk s t, (∀ v ∈ wy.support, v ∈ w.support) := by
                intro s t w; induction w with
                | nil => intro _ _ _; exact ⟨.nil, fun _ hv => hv⟩
                | @cons s₁ s₂ t' h12 w' ihw =>
                  intro hs₁ hwV hwh
                  have h12_y : Gy.G.Adj s₁ s₂ := inducedBG_adj_from_bComponent BT hBT hy_ch hs₁ h12
                  by_cases hs₂U : s₂ ∈ Y ∪ BT.bag x
                  · have hs₂_eq := hwh s₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w')) hs₂U
                    subst hs₂_eq
                    refine ⟨.cons h12_y .nil, fun v hv => ?_⟩
                    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                      List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
                    rcases hv with rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr (SimpleGraph.Walk.start_mem_support w')
                  · have hs₂_Gy : s₂ ∈ Gy.verts := (hGy_adj_verts h12_y).2
                    have hs₂_cmpy : s₂ ∈ BT.bComponent y :=
                      Finset.mem_sdiff.mpr ⟨hs₂_Gy, fun hadh => hs₂U (Finset.mem_union_right _ (hAdh_y_sub hadh))⟩
                    obtain ⟨wy', hwy'⟩ := ihw hs₂_cmpy
                      (fun v hv => hwV v (List.mem_cons_of_mem _ hv))
                      (fun v hv hvU => hwh v (List.mem_cons_of_mem _ hv) hvU)
                    refine ⟨.cons h12_y wy', fun v hv => ?_⟩
                    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
                    rcases hv with rfl | hv'
                    · exact Or.inl rfl
                    · exact Or.inr (hwy' v hv')
              have hac_y : Gy.G.Adj a c := (inducedBG_adj_from_bComponent BT hBT hy_ch hcy hadj_ac.symm).symm
              obtain ⟨wy₁, hwy₁_sub⟩ := hstay_y w₁ hcy
                (fun v hv => hqV v (List.mem_cons_of_mem _ (hs1 v hv))) hhit
              let wy : Gy.G.Walk a d := .cons hac_y wy₁
              have ha_Gy : a ∈ Gy.verts := (hGy_adj_verts hac_y).1
              have hd_Gy : d ∈ Gy.verts := by
                have hlast : ∀ {s t : ℕ} (w : Gy.G.Walk s t), s ∈ Gy.verts → t ∈ Gy.verts := by
                  intro s t w; induction w with
                  | nil => intro hs; exact hs
                  | cons h _ ihw => intro _; exact ihw (hGy_adj_verts h).2
                exact hlast wy₁ (hGy_adj_verts hac_y).2
              have hadj_ad : Gxy.Adj a d := by
                left; rw [torsoFinGraph_toSimpleGraph]
                refine ⟨hda, hmem_Ya a ha_Gy ha, hmem_Ya d hd_Gy hdU, wy, ?_, ?_⟩
                · intro v hv
                  simp only [wy, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                  rcases hv with rfl | hv'
                  · exact ha_Gy
                  · have hsub_s : ∀ {s t : ℕ} (w : Gy.G.Walk s t), s ∈ Gy.verts → ∀ x ∈ w.support, x ∈ Gy.verts := by
                      intro s t w; induction w with
                      | nil => intro hs x hx; simp at hx; exact hx ▸ hs
                      | cons h _ ihw =>
                        intro hs x hx; simp at hx
                        rcases hx with rfl | hx'
                        · exact hs
                        · exact ihw (hGy_adj_verts h).2 x hx'
                    exact hsub_s wy₁ (hGy_adj_verts hac_y).2 v hv'
                · intro v hv hvYa
                  simp only [wy, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
                  rcases hv with rfl | hv'
                  · exact Or.inl rfl
                  · right
                    have hvU : v ∈ Y ∪ BT.bag x := by
                      simp only [Finset.mem_union] at hvYa ⊢
                      rcases hvYa with hvY | hvAdh
                      · exact Or.inl hvY
                      · exact Or.inr (hAdh_y_sub hvAdh)
                    exact hhit v (hwy₁_sub v hv') hvU
              obtain ⟨q', hq'V, hq'A⟩ := ih w₂ (by simp at hlen; omega) hdU hb
                (fun w hw => hqV w (List.mem_cons_of_mem _ (hs2 w hw)))
                (fun w hw hwA => Or.inr (hqrest_A w (hs2 w hw) hwA))
              refine ⟨.cons hadj_ad q',
                fun w hw => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                  rcases hw with rfl | hw'
                  · exact ha
                  · exact hq'V w hw',
                fun w hw hwA => by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                  rcases hw with rfl | hw'
                  · exact Or.inl rfl
                  · rcases hq'A w hw' hwA with hwd | rfl
                    · exact Or.inr (hqrest_A w (hwd ▸ hs2 d (SimpleGraph.Walk.start_mem_support w₂)) hwA)
                    · exact Or.inr rfl⟩
    have haU : u ∈ Y ∪ BT.bag x := by
      simp only [A, Finset.mem_union] at huA
      simp only [Finset.mem_union]
      rcases huA with (h | h) | h
      · exact Or.inr (Finset.mem_sdiff.mp (hX h)).1
      · exact Or.inl h
      · exact Or.inr (BT.bAdhesion_subset_bag hBT x h)
    have hbU : v ∈ Y ∪ BT.bag x := by
      simp only [A, Finset.mem_union] at hvA
      simp only [Finset.mem_union]
      rcases hvA with (h | h) | h
      · exact Or.inr (Finset.mem_sdiff.mp (hX h)).1
      · exact Or.inl h
      · exact Or.inr (BT.bAdhesion_subset_bag hBT x h)
    exact hcomp p.length p le_rfl haU hbU hp_V hp_int
  · rintro ⟨hne, huA, hvA, p, hp_V, hp_int⟩
    refine ⟨hne, huA, hvA, ?_⟩
    have hexpand_edge : ∀ {a b : ℕ}, Gxy.Adj a b →
        ∃ q : Gx.G.Walk a b, (∀ w ∈ q.support, w ∈ Gx.verts) ∧
          (∀ w ∈ q.support, w ∈ A → w = a ∨ w = b) := by
      intro a b hadj
      rcases hadj with hy_adj | hz_adj | ⟨hne', haB, hbB, he⟩
      · rw [torsoFinGraph_toSimpleGraph] at hy_adj
        obtain ⟨_, _, _, qy, hqy_V, hqy_int⟩ := hy_adj
        let fy : Gy.G →g Gx.G := ⟨id, fun {s t} ⟨h1, w, hw, he⟩ => ⟨h1, w, hsub_yx hw, he⟩⟩
        let qx : Gx.G.Walk a b := qy.map fy
        refine ⟨qx, fun w hw => hGy_sub_Gx (hqy_V w (by simpa [qx, fy] using hw)), fun w hw hwA => ?_⟩
        have hw' : w ∈ qy.support := by simpa [qx, fy] using hw
        have hw_Ya : w ∈ Y ∪ BT.bAdhesion y := by
          have hw_Gy := hqy_V w hw'
          simp only [A, Finset.mem_union] at hwA
          have hwU : w ∈ Y ∪ BT.bag x := by
            simp only [Finset.mem_union]
            rcases hwA with (hwX | hwY) | hwAdh
            · exact Or.inr (Finset.mem_sdiff.mp (hX hwX)).1
            · exact Or.inl hwY
            · exact Or.inr (BT.bAdhesion_subset_bag hBT x hwAdh)
          exact hmem_Ya w hw_Gy hwU
        exact hqy_int w hw' hw_Ya
      · exact absurd hz_adj.2.1 (Finset.notMem_empty _)
      · refine ⟨.cons ⟨hne', x, BT.tree.self_mem_subtree x, he⟩ .nil, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hbag_x_sub haB
          · rcases List.mem_cons.mp hw' with rfl | hw''
            · exact hbag_x_sub hbB
            · cases hw''
        · intro w hw _
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hw' with rfl | hw''
            · exact Or.inr rfl
            · cases hw''
    have hexpand_walk : ∀ {a b : ℕ} (w : Gxy.Walk a b),
        (∀ z ∈ w.support, z ∈ Y ∪ BT.bag x) →
        (∀ z ∈ w.support, z ∈ A → z = u ∨ z = v) →
        ∃ q : Gx.G.Walk a b, (∀ z ∈ q.support, z ∈ Gx.verts) ∧
          (∀ z ∈ q.support, z ∈ A → z = u ∨ z = v) := by
      intro a b w
      induction w with
      | @nil a =>
        intro hwV hwA
        have ha_Gx : a ∈ Gx.verts := by
          rcases Finset.mem_union.mp (hwV a (by simp)) with haY | haB
          · exact hGy_sub_Gx (Finset.mem_sdiff.mp (hY haY)).1
          · exact hbag_x_sub haB
        exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ ha_Gx,
          fun z hz hzA => by simp at hz; exact hwA z (by simp [hz]) hzA⟩
      | @cons a c b hadj_ac wrest ih =>
        intro hwV hwA
        obtain ⟨q1, hq1V, hq1A⟩ := hexpand_edge hadj_ac
        obtain ⟨q2, hq2V, hq2A⟩ := ih
          (fun z hz => hwV z (List.mem_cons_of_mem _ hz))
          (fun z hz hzA => hwA z (List.mem_cons_of_mem _ hz) hzA)
        refine ⟨q1.append q2, fun z hz => ?_, fun z hz hzA => ?_⟩
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
          rcases hz with hz | hz
          · exact hq1V z hz
          · exact hq2V z (List.mem_of_mem_tail hz)
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
          rcases hz with hz | hz
          · rcases hq1A z hz hzA with rfl | rfl
            · exact hwA z (by simp) hzA
            · exact hwA z (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support wrest)) hzA
          · exact hq2A z (List.mem_of_mem_tail hz) hzA
    exact hexpand_walk p hp_V hp_int

/-! ## Closure Automaton `R_{c,ℓ}` and Lemma A.4 (`[Dyn2023, App. A.2, lem:closure-automaton]`) -/

/-- State space of the closure automaton `R_{c,ℓ}` (`[Dyn2023, App. A.2]`):
finite sets of pairs `(p, H)` where `p ∈ ℕ` is a depth sum and `H` is a concrete torso graph. -/
abbrev ClosureState := Finset (ℕ × FinGraph)

/-- Total order on candidate pairs `(p, H)` with respect to boundary `X`:
compare `p` first, then compare `H.verts \ X` lexicographically. -/
def candLe (X : Finset ℕ) (q₁ q₂ : ℕ × FinGraph) : Prop :=
  q₁.1 < q₂.1 ∨ (q₁.1 = q₂.1 ∧ finsetLexLe (q₁.2.verts \ X) (q₂.2.verts \ X))

/-- Filter a finite candidate set `C` to keep only the `candLe X`-minimal element in each
`FixBndIso X` equivalence class. -/
noncomputable def filterCandidates (X : Finset ℕ) (C : ClosureState) : ClosureState := by
  classical
  exact C.filter fun q => ∀ q' ∈ C, FixBndIso X q.2 q'.2 → candLe X q q'

/-- Candidate set produced at a node with bag `B`, adhesion `X`, child adhesions `Y_adh, Z_adh`,
edges `J`, and child states `R_y, R_z`. -/
noncomputable def closureCandidates (c : ℕ) (B X Y_adh Z_adh : Finset ℕ) (J : Finset (Sym2 ℕ))
    (R_y R_z : ClosureState) : ClosureState := by
  classical
  exact (((R_y ×ˢ R_z) ×ˢ (B \ X).powerset).filter fun t =>
    let Y := t.1.1.2.verts \ Y_adh
    let Z := t.1.2.2.verts \ Z_adh
    let Xset := t.2
    (Xset ∪ Y ∪ Z).card ≤ c).image fun t =>
      let p_y := t.1.1.1
      let H_y := t.1.1.2
      let p_z := t.1.2.1
      let H_z := t.1.2.2
      let Xset := t.2
      let Y := H_y.verts \ Y_adh
      let Z := H_z.verts \ Z_adh
      let Gxyz := combinedSimpleGraph H_y H_z B J
      (p_y + p_z + Y.card + Z.card, torsoFinGraph Gxyz (Y ∪ Z ∪ B) (Xset ∪ Y ∪ Z ∪ X))

/-- **The closure automaton `R_{c,ℓ}`** (`[Dyn2023, App. A.2, Lemma A.4]`). -/
noncomputable def closureAutomaton (c ℓ : ℕ) : DetTDAutomaton ℓ ClosureState where
  accept _ := False
  init H := by
    classical
    -- On a single-node boundaried graph `H`, every vertex has depth `0`, so `bSubsetLe` is just `finsetLexLe`!
    exact ((H.verts \ H.bnd).powerset.filter fun Y =>
      Y.card ≤ c ∧ ∀ Y', TorsoEquivC c H Y Y' → finsetLexLe Y Y').image fun Y =>
        (0, torsoFinGraph H.G H.verts (Y ∪ H.bnd))
  trans B X Y_adh Z_adh J R_y R_z_opt :=
    let R_z : ClosureState := match R_z_opt with
      | none => {(0, ⟨∅, ∅⟩)}
      | some R => R
    let Z_adh' : Finset ℕ := match R_z_opt with
      | none => ∅
      | some _ => Z_adh
    filterCandidates X (closureCandidates c B X Y_adh Z_adh' J R_y R_z)

lemma combinedSimpleGraph_comm (H_y H_z : FinGraph) (B : Finset ℕ) (J : Finset (Sym2 ℕ)) :
    combinedSimpleGraph H_y H_z B J = combinedSimpleGraph H_z H_y B J := by
  ext u v
  simp only [combinedSimpleGraph]
  tauto

/-- Symmetry of `closureAutomaton c ℓ` (`[Dyn2023, App. A.1]`). -/
theorem closureAutomaton_isSymmetric (c ℓ : ℕ) : (closureAutomaton c ℓ).IsSymmetric := by
  intro B X Y_adh Z_adh J R_y R_z
  classical
  dsimp only [closureAutomaton]
  congr 1
  -- Show `closureCandidates c B X Y_adh Z_adh J R_y R_z = closureCandidates c B X Z_adh Y_adh J R_z R_y`!
  ext q
  simp only [closureCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨⟨qy, qz⟩, Xset⟩, ⟨⟨⟨hqy, hqz⟩, hX⟩, hcard⟩, rfl⟩
    refine ⟨⟨⟨qz, qy⟩, Xset⟩, ⟨⟨⟨hqz, hqy⟩, hX⟩, ?_⟩, ?_⟩
    · have hU : Xset ∪ (qz.2.verts \ Z_adh) ∪ (qy.2.verts \ Y_adh) =
          Xset ∪ (qy.2.verts \ Y_adh) ∪ (qz.2.verts \ Z_adh) := by
        ext w; simp only [Finset.mem_union]; tauto
      rwa [hU]
    · refine Prod.ext (by dsimp only; omega) ?_
      dsimp only
      have hU1 : Xset ∪ (qz.2.verts \ Z_adh) ∪ (qy.2.verts \ Y_adh) ∪ X =
          Xset ∪ (qy.2.verts \ Y_adh) ∪ (qz.2.verts \ Z_adh) ∪ X := by
        ext w; simp only [Finset.mem_union]; tauto
      have hU2 : (qz.2.verts \ Z_adh) ∪ (qy.2.verts \ Y_adh) ∪ B =
          (qy.2.verts \ Y_adh) ∪ (qz.2.verts \ Z_adh) ∪ B := by
        ext w; simp only [Finset.mem_union]; tauto
      rw [hU1, hU2, combinedSimpleGraph_comm]
  · rintro ⟨⟨⟨qz, qy⟩, Xset⟩, ⟨⟨⟨hqz, hqy⟩, hX⟩, hcard⟩, rfl⟩
    refine ⟨⟨⟨qy, qz⟩, Xset⟩, ⟨⟨⟨hqy, hqz⟩, hX⟩, ?_⟩, ?_⟩
    · have hU : Xset ∪ (qy.2.verts \ Y_adh) ∪ (qz.2.verts \ Z_adh) =
          Xset ∪ (qz.2.verts \ Z_adh) ∪ (qy.2.verts \ Y_adh) := by
        ext w; simp only [Finset.mem_union]; tauto
      rwa [hU]
    · refine Prod.ext (by dsimp only; omega) ?_
      dsimp only
      have hU1 : Xset ∪ (qy.2.verts \ Y_adh) ∪ (qz.2.verts \ Z_adh) ∪ X =
          Xset ∪ (qz.2.verts \ Z_adh) ∪ (qy.2.verts \ Y_adh) ∪ X := by
        ext w; simp only [Finset.mem_union]; tauto
      have hU2 : (qy.2.verts \ Y_adh) ∪ (qz.2.verts \ Z_adh) ∪ B =
          (qz.2.verts \ Z_adh) ∪ (qy.2.verts \ Y_adh) ∪ B := by
        ext w; simp only [Finset.mem_union]; tauto
      rw [hU1, hU2, combinedSimpleGraph_comm]

/-- Helper: boundary-fixing isomorphism of child torsos `H_y ≃ H_y'` and `H_z ≃ H_z'` lifts to a
boundary-fixing isomorphism of `torso[G_x(Y, Z)]{X ∪ Y ∪ Z ∪ adh(x)}` and
`torso[G_x(Y', Z')]{X ∪ Y' ∪ Z' ∪ adh(x)}` (the congruence step in the exchange argument of
`[Dyn2023, Lemma A.4]`). -/
private lemma combined_torso_fixBndIso_congr
    {B X Y_adh Z_adh : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {Xset Y Y' Z Z' : Finset ℕ}
    {H_y H_y' H_z H_z' : FinGraph}
    (hX_sub : Xset ⊆ B \ X)
    (hX_adh : X ⊆ B)
    (hY_adh : Y_adh ⊆ B)
    (hZ_adh : Z_adh ⊆ B)
    (hHy_v : H_y.verts = Y ∪ Y_adh) (hHy'_v : H_y'.verts = Y' ∪ Y_adh)
    (hHz_v : H_z.verts = Z ∪ Z_adh) (hHz'_v : H_z'.verts = Z' ∪ Z_adh)
    (hYB : Disjoint Y B) (hY'B : Disjoint Y' B)
    (hZB : Disjoint Z B) (hZ'B : Disjoint Z' B)
    (hYZ : Disjoint Y Z) (hY'Z' : Disjoint Y' Z')
    (hiso_y : FixBndIso Y_adh H_y H_y')
    (hiso_z : FixBndIso Z_adh H_z H_z') :
    FixBndIso X
      (torsoFinGraph (combinedSimpleGraph H_y H_z B J) (Y ∪ Z ∪ B) (Xset ∪ Y ∪ Z ∪ X))
      (torsoFinGraph (combinedSimpleGraph H_y' H_z' B J) (Y' ∪ Z' ∪ B) (Xset ∪ Y' ∪ Z' ∪ X)) := by
  classical
  obtain ⟨_, _, ey, hfix_y, hadj_y⟩ := hiso_y
  obtain ⟨_, _, ez, hfix_z, hadj_z⟩ := hiso_z
  -- Build a bijection `f : (Y ∪ Z ∪ B) ≃ (Y' ∪ Z' ∪ B)` fixing `B`, acting as `ey` on `Y`, `ez` on `Z`!
  have hey_Y : ∀ u (hu : u ∈ Y), (ey ⟨u, hHy_v ▸ Finset.mem_union_left _ hu⟩).1 ∈ Y' := by
    intro u hu
    have hmem : (ey ⟨u, hHy_v ▸ Finset.mem_union_left _ hu⟩).1 ∈ Y' ∪ Y_adh :=
      hHy'_v ▸ (ey ⟨u, hHy_v ▸ Finset.mem_union_left _ hu⟩).2
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact h1
    · exfalso
      set w := (ey ⟨u, hHy_v ▸ Finset.mem_union_left _ hu⟩).1
      have hw_adh : w ∈ Y_adh := h2
      have h1 : ey ⟨w, hHy_v ▸ Finset.mem_union_right _ hw_adh⟩ =
          ⟨w, hHy'_v ▸ Finset.mem_union_right _ hw_adh⟩ :=
        Subtype.ext (hfix_y w hw_adh _)
      have heq := ey.injective (h1.trans (Subtype.ext rfl))
      have huw : w = u := congrArg Subtype.val heq
      exact Finset.disjoint_left.mp hYB hu (hY_adh (huw ▸ hw_adh))
  have hez_Z : ∀ u (hu : u ∈ Z), (ez ⟨u, hHz_v ▸ Finset.mem_union_left _ hu⟩).1 ∈ Z' := by
    intro u hu
    have hmem : (ez ⟨u, hHz_v ▸ Finset.mem_union_left _ hu⟩).1 ∈ Z' ∪ Z_adh :=
      hHz'_v ▸ (ez ⟨u, hHz_v ▸ Finset.mem_union_left _ hu⟩).2
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact h1
    · exfalso
      set w := (ez ⟨u, hHz_v ▸ Finset.mem_union_left _ hu⟩).1
      have hw_adh : w ∈ Z_adh := h2
      have h1 : ez ⟨w, hHz_v ▸ Finset.mem_union_right _ hw_adh⟩ =
          ⟨w, hHz'_v ▸ Finset.mem_union_right _ hw_adh⟩ :=
        Subtype.ext (hfix_z w hw_adh _)
      have heq := ez.injective (h1.trans (Subtype.ext rfl))
      have huw : w = u := congrArg Subtype.val heq
      exact Finset.disjoint_left.mp hZB hu (hZ_adh (huw ▸ hw_adh))
  have hey_symm_Y' : ∀ u (hu : u ∈ Y'), (ey.symm ⟨u, hHy'_v ▸ Finset.mem_union_left _ hu⟩).1 ∈ Y := by
    intro u hu
    have hmem : (ey.symm ⟨u, hHy'_v ▸ Finset.mem_union_left _ hu⟩).1 ∈ Y ∪ Y_adh :=
      hHy_v ▸ (ey.symm ⟨u, hHy'_v ▸ Finset.mem_union_left _ hu⟩).2
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact h1
    · exfalso
      set w := (ey.symm ⟨u, hHy'_v ▸ Finset.mem_union_left _ hu⟩).1
      have hw_eq : (ey ⟨w, hHy_v ▸ Finset.mem_union_right _ h2⟩).1 = w := hfix_y w h2 _
      have h2' : ey (ey.symm ⟨u, hHy'_v ▸ Finset.mem_union_left _ hu⟩) = ⟨u, hHy'_v ▸ Finset.mem_union_left _ hu⟩ :=
        ey.apply_symm_apply _
      have hwu : w = u := by
        have hsub : (⟨w, hHy_v ▸ Finset.mem_union_right _ h2⟩ : H_y.verts) =
            ey.symm ⟨u, hHy'_v ▸ Finset.mem_union_left _ hu⟩ := Subtype.ext rfl
        rw [hsub, h2'] at hw_eq
        exact hw_eq.symm
      exact Finset.disjoint_left.mp hY'B hu (hY_adh (hwu ▸ h2))
  have hez_symm_Z' : ∀ u (hu : u ∈ Z'), (ez.symm ⟨u, hHz'_v ▸ Finset.mem_union_left _ hu⟩).1 ∈ Z := by
    intro u hu
    have hmem : (ez.symm ⟨u, hHz'_v ▸ Finset.mem_union_left _ hu⟩).1 ∈ Z ∪ Z_adh :=
      hHz_v ▸ (ez.symm ⟨u, hHz'_v ▸ Finset.mem_union_left _ hu⟩).2
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact h1
    · exfalso
      set w := (ez.symm ⟨u, hHz'_v ▸ Finset.mem_union_left _ hu⟩).1
      have hw_eq : (ez ⟨w, hHz_v ▸ Finset.mem_union_right _ h2⟩).1 = w := hfix_z w h2 _
      have h2' : ez (ez.symm ⟨u, hHz'_v ▸ Finset.mem_union_left _ hu⟩) = ⟨u, hHz'_v ▸ Finset.mem_union_left _ hu⟩ :=
        ez.apply_symm_apply _
      have hwu : w = u := by
        have hsub : (⟨w, hHz_v ▸ Finset.mem_union_right _ h2⟩ : H_z.verts) =
            ez.symm ⟨u, hHz'_v ▸ Finset.mem_union_left _ hu⟩ := Subtype.ext rfl
        rw [hsub, h2'] at hw_eq
        exact hw_eq.symm
      exact Finset.disjoint_left.mp hZ'B hu (hZ_adh (hwu ▸ h2))
  let f : ℕ → ℕ := fun u =>
    if hu : u ∈ Y then (ey ⟨u, hHy_v ▸ Finset.mem_union_left _ hu⟩).1
    else if hz : u ∈ Z then (ez ⟨u, hHz_v ▸ Finset.mem_union_left _ hz⟩).1
    else u
  let g : ℕ → ℕ := fun u =>
    if hu : u ∈ Y' then (ey.symm ⟨u, hHy'_v ▸ Finset.mem_union_left _ hu⟩).1
    else if hz : u ∈ Z' then (ez.symm ⟨u, hHz'_v ▸ Finset.mem_union_left _ hz⟩).1
    else u
  have hf_on_B : ∀ u ∈ B, f u = u := fun u hu => by
    have h1 : u ∉ Y := Finset.disjoint_right.mp hYB hu
    have h2 : u ∉ Z := Finset.disjoint_right.mp hZB hu
    simp [f, h1, h2]
  have hf_on_Hy : ∀ u (hu : u ∈ H_y.verts), f u = (ey ⟨u, hu⟩).1 := fun u hu => by
    by_cases h1 : u ∈ Y
    · simp [f, h1]
    · have h2 : u ∈ Y_adh := by
        rcases Finset.mem_union.mp (hHy_v ▸ hu) with h | h
        · exact absurd h h1
        · exact h
      rw [hf_on_B u (hY_adh h2), hfix_y u h2 hu]
  have hf_on_Hz : ∀ u (hu : u ∈ H_z.verts), f u = (ez ⟨u, hu⟩).1 := fun u hu => by
    by_cases h1 : u ∈ Z
    · have hny : u ∉ Y := Finset.disjoint_right.mp hYZ h1
      simp [f, hny, h1]
    · have h2 : u ∈ Z_adh := by
        rcases Finset.mem_union.mp (hHz_v ▸ hu) with h | h
        · exact absurd h h1
        · exact h
      rw [hf_on_B u (hZ_adh h2), hfix_z u h2 hu]
  have hf_mem : ∀ u ∈ Y ∪ Z ∪ B, f u ∈ Y' ∪ Z' ∪ B := fun u hu => by
    simp only [Finset.mem_union] at hu ⊢
    rcases hu with (h1 | h2) | h3
    · simp only [f, h1, ↓reduceDIte]; exact Or.inl (Or.inl (hey_Y u h1))
    · have hny : u ∉ Y := Finset.disjoint_right.mp hYZ h2
      simp only [f, hny, h2, ↓reduceDIte]; exact Or.inl (Or.inr (hez_Z u h2))
    · rw [hf_on_B u h3]; exact Or.inr h3
  have hg_mem : ∀ u ∈ Y' ∪ Z' ∪ B, g u ∈ Y ∪ Z ∪ B := fun u hu => by
    simp only [Finset.mem_union] at hu ⊢
    rcases hu with (h1 | h2) | h3
    · simp only [g, h1, ↓reduceDIte]; exact Or.inl (Or.inl (hey_symm_Y' u h1))
    · have hny : u ∉ Y' := Finset.disjoint_right.mp hY'Z' h2
      simp only [g, hny, h2, ↓reduceDIte]; exact Or.inl (Or.inr (hez_symm_Z' u h2))
    · have h1 : u ∉ Y' := Finset.disjoint_right.mp hY'B h3
      have h2 : u ∉ Z' := Finset.disjoint_right.mp hZ'B h3
      simp only [g, h1, h2, ↓reduceDIte]; exact Or.inr h3
  have hgf : ∀ u ∈ Y ∪ Z ∪ B, g (f u) = u := fun u hu => by
    simp only [Finset.mem_union] at hu
    rcases hu with (h1 | h2) | h3
    · have hfy : f u ∈ Y' := by simp only [f, h1, ↓reduceDIte]; exact hey_Y u h1
      simp only [f, h1, ↓reduceDIte] at hfy ⊢
      simp only [g, hfy, ↓reduceDIte]
      have := congrArg Subtype.val (ey.symm_apply_apply ⟨u, hHy_v ▸ Finset.mem_union_left _ h1⟩)
      exact this
    · have hny : u ∉ Y := Finset.disjoint_right.mp hYZ h2
      have hfz : f u ∈ Z' := by simp only [f, hny, h2, ↓reduceDIte]; exact hez_Z u h2
      have hfny : f u ∉ Y' := Finset.disjoint_right.mp hY'Z' hfz
      simp only [f, hny, h2, ↓reduceDIte] at hfz hfny ⊢
      simp only [g, hfny, hfz, ↓reduceDIte]
      exact congrArg Subtype.val (ez.symm_apply_apply ⟨u, hHz_v ▸ Finset.mem_union_left _ h2⟩)
    · rw [hf_on_B u h3]
      have h1 : u ∉ Y' := Finset.disjoint_right.mp hY'B h3
      have h2 : u ∉ Z' := Finset.disjoint_right.mp hZ'B h3
      simp [g, h1, h2]
  have hfg : ∀ u ∈ Y' ∪ Z' ∪ B, f (g u) = u := fun u hu => by
    simp only [Finset.mem_union] at hu
    rcases hu with (h1 | h2) | h3
    · have hgy : g u ∈ Y := by simp only [g, h1, ↓reduceDIte]; exact hey_symm_Y' u h1
      simp only [g, h1, ↓reduceDIte] at hgy ⊢
      simp only [f, hgy, ↓reduceDIte]
      exact congrArg Subtype.val (ey.apply_symm_apply ⟨u, hHy'_v ▸ Finset.mem_union_left _ h1⟩)
    · have hny : u ∉ Y' := Finset.disjoint_right.mp hY'Z' h2
      have hgz : g u ∈ Z := by simp only [g, hny, h2, ↓reduceDIte]; exact hez_symm_Z' u h2
      have hgny : g u ∉ Y := Finset.disjoint_right.mp hYZ hgz
      simp only [g, hny, h2, ↓reduceDIte] at hgz hgny ⊢
      simp only [f, hgny, hgz, ↓reduceDIte]
      exact congrArg Subtype.val (ez.apply_symm_apply ⟨u, hHz'_v ▸ Finset.mem_union_left _ h2⟩)
    · have h1 : u ∉ Y' := Finset.disjoint_right.mp hY'B h3
      have h2 : u ∉ Z' := Finset.disjoint_right.mp hZ'B h3
      simp only [g, h1, h2, ↓reduceDIte]
      exact hf_on_B u h3
  have hf_A : ∀ u ∈ Y ∪ Z ∪ B, (u ∈ Xset ∪ Y ∪ Z ∪ X ↔ f u ∈ Xset ∪ Y' ∪ Z' ∪ X) := fun u hu => by
    simp only [Finset.mem_union]
    by_cases h1 : u ∈ Y
    · have hfy : f u ∈ Y' := by simp only [f, h1, ↓reduceDIte]; exact hey_Y u h1
      tauto
    · by_cases h2 : u ∈ Z
      · have hfz : f u ∈ Z' := by simp only [f, h1, h2, ↓reduceDIte]; exact hez_Z u h2
        tauto
      · have huB : u ∈ B := by
          simp only [Finset.mem_union] at hu; tauto
        rw [hf_on_B u huB]
        have h1' : u ∉ Y' := Finset.disjoint_right.mp hY'B huB
        have h2' : u ∉ Z' := Finset.disjoint_right.mp hZ'B huB
        tauto
  -- `f` preserves adjacency of `combinedSimpleGraph` on `Y ∪ Z ∪ B`!
  have hf_adj : ∀ u ∈ Y ∪ Z ∪ B, ∀ v ∈ Y ∪ Z ∪ B,
      (combinedSimpleGraph H_y H_z B J).Adj u v ↔
        (combinedSimpleGraph H_y' H_z' B J).Adj (f u) (f v) := by
    intro u hu v hv
    simp only [combinedSimpleGraph]
    constructor
    · rintro (hy | hz | ⟨hne, huB, hvB, he⟩)
      · left
        rw [hf_on_Hy u hy.2.1, hf_on_Hy v hy.2.2.1]
        exact (hadj_y ⟨u, hy.2.1⟩ ⟨v, hy.2.2.1⟩).mp hy
      · right; left
        rw [hf_on_Hz u hz.2.1, hf_on_Hz v hz.2.2.1]
        exact (hadj_z ⟨u, hz.2.1⟩ ⟨v, hz.2.2.1⟩).mp hz
      · right; right
        rw [hf_on_B u huB, hf_on_B v hvB]
        exact ⟨hne, huB, hvB, he⟩
    · rintro (hy' | hz' | ⟨hne, hfuB, hfvB, he⟩)
      · left
        have hu_Hy : u ∈ H_y.verts := by
          have := hy'.2.1; rw [hHy'_v] at this
          rcases Finset.mem_union.mp this with hY' | hYa
          · have hgu : g (f u) ∈ Y := by simp only [g, hY', ↓reduceDIte]; exact hey_symm_Y' _ hY'
            rw [hgf u hu] at hgu; exact hHy_v ▸ Finset.mem_union_left _ hgu
          · have hgu : g (f u) = f u := by
              have h1 : f u ∉ Y' := Finset.disjoint_right.mp hY'B (hY_adh hYa)
              have h2 : f u ∉ Z' := Finset.disjoint_right.mp hZ'B (hY_adh hYa)
              simp [g, h1, h2]
            rw [hgf u hu] at hgu; exact hHy_v ▸ Finset.mem_union_right _ (hgu ▸ hYa)
        have hv_Hy : v ∈ H_y.verts := by
          have := hy'.2.2.1; rw [hHy'_v] at this
          rcases Finset.mem_union.mp this with hY' | hYa
          · have hgv : g (f v) ∈ Y := by simp only [g, hY', ↓reduceDIte]; exact hey_symm_Y' _ hY'
            rw [hgf v hv] at hgv; exact hHy_v ▸ Finset.mem_union_left _ hgv
          · have hgv : g (f v) = f v := by
              have h1 : f v ∉ Y' := Finset.disjoint_right.mp hY'B (hY_adh hYa)
              have h2 : f v ∉ Z' := Finset.disjoint_right.mp hZ'B (hY_adh hYa)
              simp [g, h1, h2]
            rw [hgf v hv] at hgv; exact hHy_v ▸ Finset.mem_union_right _ (hgv ▸ hYa)
        rw [hf_on_Hy u hu_Hy, hf_on_Hy v hv_Hy] at hy'
        exact (hadj_y ⟨u, hu_Hy⟩ ⟨v, hv_Hy⟩).mpr hy'
      · right; left
        have hu_Hz : u ∈ H_z.verts := by
          have := hz'.2.1; rw [hHz'_v] at this
          rcases Finset.mem_union.mp this with hZ' | hZa
          · have hny : f u ∉ Y' := Finset.disjoint_right.mp hY'Z' hZ'
            have hgu : g (f u) ∈ Z := by simp only [g, hny, hZ', ↓reduceDIte]; exact hez_symm_Z' _ hZ'
            rw [hgf u hu] at hgu; exact hHz_v ▸ Finset.mem_union_left _ hgu
          · have hgu : g (f u) = f u := by
              have h1 : f u ∉ Y' := Finset.disjoint_right.mp hY'B (hZ_adh hZa)
              have h2 : f u ∉ Z' := Finset.disjoint_right.mp hZ'B (hZ_adh hZa)
              simp [g, h1, h2]
            rw [hgf u hu] at hgu; exact hHz_v ▸ Finset.mem_union_right _ (hgu ▸ hZa)
        have hv_Hz : v ∈ H_z.verts := by
          have := hz'.2.2.1; rw [hHz'_v] at this
          rcases Finset.mem_union.mp this with hZ' | hZa
          · have hny : f v ∉ Y' := Finset.disjoint_right.mp hY'Z' hZ'
            have hgv : g (f v) ∈ Z := by simp only [g, hny, hZ', ↓reduceDIte]; exact hez_symm_Z' _ hZ'
            rw [hgf v hv] at hgv; exact hHz_v ▸ Finset.mem_union_left _ hgv
          · have hgv : g (f v) = f v := by
              have h1 : f v ∉ Y' := Finset.disjoint_right.mp hY'B (hZ_adh hZa)
              have h2 : f v ∉ Z' := Finset.disjoint_right.mp hZ'B (hZ_adh hZa)
              simp [g, h1, h2]
            rw [hgf v hv] at hgv; exact hHz_v ▸ Finset.mem_union_right _ (hgv ▸ hZa)
        rw [hf_on_Hz u hu_Hz, hf_on_Hz v hv_Hz] at hz'
        exact (hadj_z ⟨u, hu_Hz⟩ ⟨v, hv_Hz⟩).mpr hz'
      · right; right
        have hu_eq : f u = u := by
          have h1 : f u ∉ Y' := Finset.disjoint_right.mp hY'B hfuB
          have h2 : f u ∉ Z' := Finset.disjoint_right.mp hZ'B hfuB
          have : g (f u) = f u := by simp [g, h1, h2]
          rw [hgf u hu] at this; exact this.symm
        have hv_eq : f v = v := by
          have h1 : f v ∉ Y' := Finset.disjoint_right.mp hY'B hfvB
          have h2 : f v ∉ Z' := Finset.disjoint_right.mp hZ'B hfvB
          have : g (f v) = f v := by simp [g, h1, h2]
          rw [hgf v hv] at this; exact this.symm
        rw [hu_eq] at hne hfuB he
        rw [hv_eq] at hne hfvB he
        exact ⟨hne, hfuB, hfvB, he⟩
  -- Restrict `f` and `g` to `A = Xset ∪ Y ∪ Z ∪ X` and `A' = Xset ∪ Y' ∪ Z' ∪ X`!
  have hA_sub : Xset ∪ Y ∪ Z ∪ X ⊆ Y ∪ Z ∪ B := by
    intro w hw; simp only [Finset.mem_union] at hw ⊢
    rcases hw with ((h | h) | h) | h
    · exact Or.inr (Finset.mem_sdiff.mp (hX_sub h)).1
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hX_adh h)
  have hA'_sub : Xset ∪ Y' ∪ Z' ∪ X ⊆ Y' ∪ Z' ∪ B := by
    intro w hw; simp only [Finset.mem_union] at hw ⊢
    rcases hw with ((h | h) | h) | h
    · exact Or.inr (Finset.mem_sdiff.mp (hX_sub h)).1
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hX_adh h)
  let eA : (torsoFinGraph (combinedSimpleGraph H_y H_z B J) (Y ∪ Z ∪ B) (Xset ∪ Y ∪ Z ∪ X)).verts ≃
      (torsoFinGraph (combinedSimpleGraph H_y' H_z' B J) (Y' ∪ Z' ∪ B) (Xset ∪ Y' ∪ Z' ∪ X)).verts :=
    { toFun := fun u => ⟨f u.1, (hf_A u.1 (hA_sub u.2)).mp u.2⟩
      invFun := fun u => ⟨g u.1, by
        have hgu := hg_mem u.1 (hA'_sub u.2)
        exact (hf_A (g u.1) hgu).mpr (by rw [hfg u.1 (hA'_sub u.2)]; exact u.2)⟩
      left_inv := fun u => Subtype.ext (hgf u.1 (hA_sub u.2))
      right_inv := fun u => Subtype.ext (hfg u.1 (hA'_sub u.2)) }
  refine ⟨Finset.subset_union_right, Finset.subset_union_right, eA, ?_, ?_⟩
  · intro v hv _; exact hf_on_B v (hX_adh hv)
  · intro a b
    rw [torsoFinGraph_toSimpleGraph, torsoFinGraph_toSimpleGraph]
    simp only [torso, eA, Equiv.coe_fn_mk]
    have hmap_walk : ∀ {s t : ℕ} (p : (combinedSimpleGraph H_y H_z B J).Walk s t),
        (∀ w ∈ p.support, w ∈ Y ∪ Z ∪ B) →
        (∀ w ∈ p.support, w ∈ Xset ∪ Y ∪ Z ∪ X → w = s ∨ w = t) →
        ∃ p' : (combinedSimpleGraph H_y' H_z' B J).Walk (f s) (f t),
          (∀ w ∈ p'.support, w ∈ Y' ∪ Z' ∪ B) ∧
          (∀ w ∈ p'.support, w ∈ Xset ∪ Y' ∪ Z' ∪ X → w = f s ∨ w = f t) := by
      intro s t p
      induction p with
      | @nil s =>
        intro hpV _
        exact ⟨.nil, fun w hw => by simp at hw; exact hw ▸ hf_mem s (hpV s (by simp)),
          fun w hw _ => by simp at hw; left; exact hw⟩
      | @cons s c t hsc prest ih =>
        intro hpV hpA
        have hsU := hpV s (by simp)
        have hcU := hpV c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support prest))
        have hsc' := (hf_adj s hsU c hcU).mp hsc
        by_cases hcA : c ∈ Xset ∪ Y ∪ Z ∪ X
        · rcases hpA c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support prest)) hcA with rfl | rfl
          · exact ih (fun w hw => hpV w (List.mem_cons_of_mem _ hw))
              (fun w hw hwA => hpA w (List.mem_cons_of_mem _ hw) hwA)
          · refine ⟨.cons hsc' .nil, ?_, ?_⟩
            · intro w hw; simp at hw; rcases hw with rfl | rfl <;> exact hf_mem _ ‹_›
            · intro w hw _; simp at hw; exact hw
        · -- Map any walk `p` in `Y ∪ Z ∪ B` to a walk with support `p'.support = p.support.map f`.
          have hwalk_f : ∀ {x₁ x₂ : ℕ} (w : (combinedSimpleGraph H_y H_z B J).Walk x₁ x₂),
              (∀ z ∈ w.support, z ∈ Y ∪ Z ∪ B) →
              ∃ w' : (combinedSimpleGraph H_y' H_z' B J).Walk (f x₁) (f x₂),
                w'.support = w.support.map f := by
            intro x₁ x₂ w; induction w with
            | nil => intro _; exact ⟨.nil, rfl⟩
            | @cons x₁ x₂ x₃ h12 wr ihw =>
              intro hwV
              obtain ⟨wr', hwr'⟩ := ihw (fun z hz => hwV z (List.mem_cons_of_mem _ hz))
              exact ⟨.cons ((hf_adj x₁ (hwV x₁ (by simp)) x₂
                (hwV x₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support wr)))).mp h12) wr',
                by simp [hwr']⟩
          obtain ⟨p', hp'_sup⟩ := hwalk_f (.cons hsc prest) hpV
          refine ⟨p', fun w hw => ?_, fun w hw hwA => ?_⟩
          · rw [hp'_sup, List.mem_map] at hw
            rcases hw with ⟨z, hz, rfl⟩
            exact hf_mem z (hpV z hz)
          · rw [hp'_sup, List.mem_map] at hw
            rcases hw with ⟨z, hz, rfl⟩
            rcases hpA z hz ((hf_A z (hpV z hz)).mpr hwA) with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
    have hmap_walk_back : ∀ {s t : ℕ} (p' : (combinedSimpleGraph H_y' H_z' B J).Walk s t),
        (∀ w ∈ p'.support, w ∈ Y' ∪ Z' ∪ B) →
        ∃ p : (combinedSimpleGraph H_y H_z B J).Walk (g s) (g t),
          p.support = p'.support.map g := by
      intro s t p'; induction p' with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons x₁ x₂ x₃ h12 wr ihw =>
        intro hwV
        have h1 := hwV x₁ (by simp)
        have h2 := hwV x₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support wr))
        have h12_back : (combinedSimpleGraph H_y H_z B J).Adj (g x₁) (g x₂) := by
          rw [hf_adj (g x₁) (hg_mem x₁ h1) (g x₂) (hg_mem x₂ h2), hfg x₁ h1, hfg x₂ h2]
          exact h12
        obtain ⟨wr', hwr'⟩ := ihw (fun z hz => hwV z (List.mem_cons_of_mem _ hz))
        exact ⟨.cons h12_back wr', by simp [hwr']⟩
    constructor
    · rintro ⟨hne, _, _, p, hpV, hpA⟩
      obtain ⟨p', hp'V, hp'A⟩ := hmap_walk p hpV hpA
      refine ⟨fun heq => hne (by
          have := congrArg g heq
          rwa [hgf a.1 (hA_sub a.2), hgf b.1 (hA_sub b.2)] at this),
        (hf_A a.1 (hA_sub a.2)).mp a.2, (hf_A b.1 (hA_sub b.2)).mp b.2, p', hp'V, hp'A⟩
    · rintro ⟨hne', _, _, p', hp'V, hp'A⟩
      obtain ⟨p, hp_sup⟩ := hmap_walk_back p' hp'V
      have hga : g (f a.1) = a.1 := hgf a.1 (hA_sub a.2)
      have hgb : g (f b.1) = b.1 := hgf b.1 (hA_sub b.2)
      have hcast_sup : ∀ {s₁ s₂ t₁ t₂ : ℕ} (hs : s₁ = s₂) (ht : t₁ = t₂)
          (q : (combinedSimpleGraph H_y H_z B J).Walk s₁ t₁),
          (hs ▸ ht ▸ q).support = q.support := by rintro _ _ _ _ rfl rfl _; rfl
      refine ⟨fun heq => hne' (congrArg f heq), a.2, b.2, hga ▸ hgb ▸ p, ?_, ?_⟩
      · intro w hw
        have hw' : w ∈ p.support := by rwa [hcast_sup hga hgb p] at hw
        rw [hp_sup, List.mem_map] at hw'
        rcases hw' with ⟨z, hz, rfl⟩
        exact hg_mem z (hp'V z hz)
      · intro w hw hwA
        have hw' : w ∈ p.support := by rwa [hcast_sup hga hgb p] at hw
        rw [hp_sup, List.mem_map] at hw'
        rcases hw' with ⟨z, hz, rfl⟩
        have hzA' : z ∈ Xset ∪ Y' ∪ Z' ∪ X := by
          have := (hf_A (g z) (hg_mem z (hp'V z hz))).mp hwA
          rwa [hfg z (hp'V z hz)] at this
        rcases hp'A z hz hzA' with rfl | rfl
        · exact Or.inl hga
        · exact Or.inr hgb

/-- **Lemma A.4** (`[Dyn2023, App. A.2]`, `lem:closure-automaton`):
for any `c, ℓ : ℕ`, any boundaried graph `BG`, and any binary boundaried tree decomposition `BT`
of `BG`, the unique run `ρ` of `closureAutomaton c ℓ` on `BT` satisfies
`ρ x = reps^c(G_x, (T_x, bag_x, edges_x))` for every node `x`. -/
theorem lemma_A_4 (c ℓ : ℕ) {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary) :
    ∀ x : V, (closureAutomaton c ℓ).run (closureAutomaton_isSymmetric c ℓ) BT hBT hbin x =
      reps c (BT.inducedBG hBT x) (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) := by
  classical
  -- Prove by uniqueness of runs (`DetTDAutomaton.eq_run_of_isRun`): show `ρ_target` is a valid run!
  let ρ : V → ClosureState := fun x =>
    reps c (BT.inducedBG hBT x) (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x)
  suffices hrun : (closureAutomaton c ℓ).IsRun BT hBT ρ by
    intro x
    exact congrFun (DetTDAutomaton.eq_run_of_isRun _ (closureAutomaton_isSymmetric c ℓ) BT hBT hbin hrun).symm x
  refine ⟨?_, ?_, ?_⟩
  · -- Leaf case: `children l = ∅` -> `T_l` has 1 node (`l`), so `bDepthFun = 0` everywhere!
    intro l hleaf
    dsimp only [ρ, closureAutomaton]
    have hsub_eq : BT.tree.subtree l = {l} := by
      ext u
      simp only [Finset.mem_singleton]
      constructor
      · intro hu
        by_contra hne
        -- Any strict descendant of `l` gives a child of `l`, contradicting `hleaf`!
        have hlu : BT.tree.Ancestor l u := (BT.tree.mem_subtree_iff).mp hu
        have hex : ∀ d : ℕ, ∀ w : V, BT.tree.depth w - BT.tree.depth l = d →
            BT.tree.Ancestor l w → w ≠ l → ∃ y ∈ BT.tree.children l, True := by
          intro d; induction d with
          | zero =>
            intro w hd hlw hne'
            have := BT.tree.depth_le_of_ancestor hlw
            exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hlw (by omega)).symm hne'
          | succ d ih =>
            intro w hd hlw hne'
            cases hp : BT.tree.parent w with
            | none =>
              have hwr := BT.tree.parent_eq_none_iff.mp hp
              have hle := BT.tree.depth_le_of_ancestor hlw
              have hd0 : BT.tree.depth w = 0 := hwr ▸ BT.tree.depth_root
              omega
            | some p =>
              by_cases hpl : p = l
              · exact ⟨w, (BT.tree.mem_children_iff).mpr (hpl ▸ hp), trivial⟩
              · have hlp := BT.tree.ancestor_parent_of_ne hlw (Ne.symm hne') hp
                have hle := BT.tree.depth_le_of_ancestor hlp
                have hdp := BT.tree.depth_eq_succ_of_parent hp
                exact ih p (by omega) hlp hpl
        obtain ⟨y, hy, _⟩ := hex (BT.tree.depth u - BT.tree.depth l) u rfl hlu hne
        rw [hleaf] at hy; exact Finset.notMem_empty y hy
      · intro hu; rw [hu]; exact BT.tree.self_mem_subtree l
    have hverts_eq : (BT.inducedBG hBT l).verts = BT.bag l := by
      ext u; simp [BoundariedTD.inducedBG, RootedTD.mem_bags_iff, hsub_eq]
    have hdepth0 : ∀ Y : Finset ℕ, Y ⊆ (BT.inducedBG hBT l).verts \ (BT.inducedBG hBT l).bnd →
        bDepthSum (BT.inducedSubTD l) (BT.inducedSubTD_isBoundariedTD hBT l) Y = 0 := by
      intro Y hY
      unfold bDepthSum
      apply Finset.sum_eq_zero
      intro u hu
      exact bDepthFun_inducedSubTD_bag BT hBT l (hverts_eq ▸ (Finset.mem_sdiff.mp (hY hu)).1)
    ext ⟨p, H⟩
    rw [mem_reps_iff]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, Prod.mk.injEq]
    constructor
    · rintro ⟨Y, ⟨hY, hYc, hmin⟩, rfl, rfl⟩
      refine ⟨Y, ⟨hY, hYc, fun Y' hEq => ?_⟩, (hdepth0 Y hY).symm, rfl⟩
      have hle := hmin Y' hEq
      unfold bSubsetLe at hle
      rw [hdepth0 Y hY, hdepth0 Y' hEq.2.2.2.1] at hle
      rcases hle with h | ⟨_, hl⟩
      · omega
      · exact hl
    · rintro ⟨Y, ⟨hY, hYc, hmin⟩, rfl, rfl⟩
      refine ⟨Y, ⟨hY, hYc, fun Y' hEq => ?_⟩, (hdepth0 Y hY).symm, rfl⟩
      unfold bSubsetLe
      rw [hdepth0 Y hY, hdepth0 Y' hEq.2.2.2.1]
      exact Or.inr ⟨rfl, hmin Y' hEq⟩
  · -- 1-child case: `BT.tree.children x = {y}`.
    intro x y hch
    dsimp only [ρ, closureAutomaton]
    have hy_ch : y ∈ BT.tree.children x := by rw [hch]; simp
    have hpar_y : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy_ch
    have hAdh_y_sub : BT.bAdhesion y ⊆ BT.bag x := by
      unfold BoundariedTD.bAdhesion; rw [hpar_y]; exact Finset.inter_subset_right
    have hcmpy_disj_bag : Disjoint (BT.bComponent y) (BT.bag x) := by
      rw [Finset.disjoint_left]; intro u huy hux
      obtain ⟨w, hw, huw⟩ := (BT.mem_bags_iff).mp (Finset.mem_sdiff.mp huy).1
      have hwy := mem_bag_of_anc_between hBT.1.1
        (BT.tree.ancestor_of_parent hpar_y)
        ((BT.tree.mem_subtree_iff).mp hw) hux huw
      apply (Finset.mem_sdiff.mp huy).2
      unfold BoundariedTD.bAdhesion; rw [hpar_y]; exact Finset.mem_inter.mpr ⟨hwy, hux⟩
    have hcmp_x : BT.bComponent x = (BT.bag x \ BT.bAdhesion x) ∪ BT.bComponent y := by
      have := BT.bComponent_eq_margin_union_children hBT x
      rw [hch, Finset.singleton_biUnion] at this
      exact this
    have hdepth_split : ∀ {Xset Y : Finset ℕ},
        Xset ⊆ BT.bag x \ BT.bAdhesion x → Y ⊆ BT.bComponent y →
        bDepthSum (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) (Xset ∪ Y) =
          bDepthSum (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) Y + Y.card := by
      intro Xset Y hX hY
      have hdisj : Disjoint Xset Y := Finset.disjoint_left.mpr fun u huX huY =>
        Finset.disjoint_left.mp hcmpy_disj_bag (hY huY) (Finset.mem_sdiff.mp (hX huX)).1
      unfold bDepthSum
      rw [Finset.sum_union hdisj]
      have hX0 : ∑ u ∈ Xset, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u = 0 :=
        Finset.sum_eq_zero fun u hu => bDepthFun_inducedSubTD_bag BT hBT x (Finset.mem_sdiff.mp (hX hu)).1
      have hY1 : ∑ u ∈ Y, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u =
          ∑ u ∈ Y, (bDepthFun (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) u + 1) :=
        Finset.sum_congr rfl fun u hu => bDepthFun_inducedSubTD_child BT hBT hy_ch (hY hu)
      rw [hX0, zero_add, hY1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    -- Characterize the candidate set `C`:
    set C := closureCandidates c (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) ∅ (BT.edges x)
      (reps c (BT.inducedBG hBT y) (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y))
      {(0, ⟨∅, ∅⟩)}
    have hC_mem : ∀ q, q ∈ C ↔ ∃ Xset Y, Xset ⊆ BT.bag x \ BT.bAdhesion x ∧
        IsCanonicalRep c (BT.inducedBG hBT y) (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) Y ∧
        (Xset ∪ Y).card ≤ c ∧
        q = (bDepthSum (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) (Xset ∪ Y),
          torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (Xset ∪ Y ∪ BT.bAdhesion x)) := by
      intro q
      simp only [C, closureCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨⟨⟨py, Hy⟩, ⟨pz, Hz⟩⟩, Xset⟩, ⟨⟨⟨hpy_mem, hqz⟩, hX⟩, hcard⟩, rfl⟩
        rcases Prod.mk.inj hqz with ⟨rfl, rfl⟩
        obtain ⟨Y, hcanY, rfl, rfl⟩ := mem_reps_iff.mp hpy_mem
        have hY_sdiff : (torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts
            (Y ∪ (BT.inducedBG hBT y).bnd)).verts \ BT.bAdhesion y = Y := by
          simp only [torsoFinGraph, BoundariedTD.inducedBG]
          exact Finset.union_sdiff_cancel_right
            (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanY.1 hu)).2)
        have hZ_empty : (∅ : Finset ℕ) \ ∅ = ∅ := by simp
        simp only [hY_sdiff, hZ_empty, Finset.union_empty, Finset.card_empty, add_zero] at hcard ⊢
        refine ⟨Xset, Y, hX, hcanY, hcard, ?_⟩
        refine Prod.ext (hdepth_split hX hcanY.1).symm
          (torsoFinGraph_eq_of_torso_eq (claim_A_5_one BT hBT hch hX hcanY.1)).symm
      · rintro ⟨Xset, Y, hX, hcanY, hcard, rfl⟩
        refine ⟨⟨⟨(bDepthSum (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) Y,
          torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts (Y ∪ BT.bAdhesion y)),
          (0, ⟨∅, ∅⟩)⟩, Xset⟩, ⟨⟨⟨mem_reps_iff.mpr ⟨Y, hcanY, rfl, rfl⟩, rfl⟩, hX⟩, ?_⟩, ?_⟩
        · have hY_sdiff : (torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts
              (Y ∪ BT.bAdhesion y)).verts \ BT.bAdhesion y = Y := by
            simp only [torsoFinGraph]
            exact Finset.union_sdiff_cancel_right
              (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanY.1 hu)).2)
          simpa [hY_sdiff] using hcard
        · have hY_sdiff : (torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts
              (Y ∪ BT.bAdhesion y)).verts \ BT.bAdhesion y = Y := by
            simp only [torsoFinGraph]
            exact Finset.union_sdiff_cancel_right
              (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanY.1 hu)).2)
          simp only [hY_sdiff, Finset.sdiff_empty, Finset.union_empty, Finset.card_empty, add_zero]
          refine Prod.ext (hdepth_split hX hcanY.1).symm
            (torsoFinGraph_eq_of_torso_eq (claim_A_5_one BT hBT hch hX hcanY.1)).symm
    -- Now prove `reps_x = filterCandidates (BT.bAdhesion x) C` by the exchange argument!
    ext ⟨p, H⟩
    simp only [filterCandidates, Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨W, hcanW, rfl, rfl⟩ := mem_reps_iff.mp hq
      -- Split `W = Xset ∪ Y` with `Xset ⊆ bag x \ adh x` and `Y ⊆ bComponent y`!
      let Xset := W ∩ (BT.bag x \ BT.bAdhesion x)
      let Y := W ∩ BT.bComponent y
      have hX_sub : Xset ⊆ BT.bag x \ BT.bAdhesion x := Finset.inter_subset_right
      have hY_sub : Y ⊆ BT.bComponent y := Finset.inter_subset_right
      have hW_eq : W = Xset ∪ Y := by
        ext u; simp only [Xset, Y, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hu
          have hu_cmp : u ∈ BT.bComponent x := hcanW.1 hu
          rw [hcmp_x, Finset.mem_union] at hu_cmp
          rcases hu_cmp with h | h <;> [exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩]
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hdisj_XY : Disjoint Xset Y := Finset.disjoint_left.mpr fun u huX huY =>
        Finset.disjoint_left.mp hcmpy_disj_bag (hY_sub huY) (Finset.mem_sdiff.mp (hX_sub huX)).1
      -- Show `Y` MUST be `IsCanonicalRep` at `y` (exchange argument)!
      have hcanY : IsCanonicalRep c (BT.inducedBG hBT y) (BT.inducedSubTD y)
          (BT.inducedSubTD_isBoundariedTD hBT y) Y := by
        have hYc : Y.card ≤ c := le_trans (Finset.card_le_card Finset.inter_subset_left) hcanW.2.1
        refine ⟨hY_sub, hYc, fun Y' hEqY => ?_⟩
        -- Build `W' = Xset ∪ Y'`: torso-equivalent to `W` at `x` with `|W'| = |W| ≤ c`!
        have hY'sub : Y' ⊆ BT.bComponent y := hEqY.2.2.2.1
        have hcardY : Y.card = Y'.card := torsoEquiv_card_eq hEqY.2.2
        have hdisj_XY' : Disjoint Xset Y' := Finset.disjoint_left.mpr fun u huX huY' =>
          Finset.disjoint_left.mp hcmpy_disj_bag (hY'sub huY') (Finset.mem_sdiff.mp (hX_sub huX)).1
        have hW'_sub : Xset ∪ Y' ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
          change Xset ∪ Y' ⊆ BT.bComponent x
          rw [hcmp_x]; exact Finset.union_subset_union hX_sub hY'sub
        have hW'_card : (Xset ∪ Y').card ≤ c := by
          rw [Finset.card_union_of_disjoint hdisj_XY', ← hcardY, ← Finset.card_union_of_disjoint hdisj_XY, ← hW_eq]
          exact hcanW.2.1
        have hiso_W : FixBndIso (BT.bAdhesion x)
            (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (W ∪ BT.bAdhesion x))
            (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts ((Xset ∪ Y') ∪ BT.bAdhesion x)) := by
          rw [hW_eq, torsoFinGraph_eq_of_torso_eq (claim_A_5_one BT hBT hch hX_sub hY_sub),
            torsoFinGraph_eq_of_torso_eq (claim_A_5_one BT hBT hch hX_sub hY'sub)]
          have h1 := combined_torso_fixBndIso_congr (J := BT.edges x) (Z := ∅) (Z' := ∅) (Z_adh := ∅)
            (H_z := ⟨∅, ∅⟩) (H_z' := ⟨∅, ∅⟩)
            hX_sub (BT.bAdhesion_subset_bag hBT x) hAdh_y_sub (Finset.empty_subset _)
            rfl rfl (by simp) (by simp)
            (Disjoint.mono_left hY_sub hcmpy_disj_bag)
            (Disjoint.mono_left hY'sub hcmpy_disj_bag)
            (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
            (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
            hEqY.2.2.2.2 (fixBndIso_refl (Finset.empty_subset _))
          simp only [Finset.union_empty] at h1
          rwa [show (BT.inducedBG hBT y).bnd = BT.bAdhesion y from rfl] at h1
        have hleW := hcanW.2.2 (Xset ∪ Y') ⟨hcanW.2.1, hW'_card, hcanW.1, hW'_sub, hiso_W⟩
        unfold bSubsetLe at hleW ⊢
        rw [hW_eq, hdepth_split hX_sub hY_sub, hdepth_split hX_sub hY'sub, hcardY] at hleW
        rcases hleW with hlt | ⟨heq, hlex⟩
        · exact Or.inl (by omega)
        · right
          refine ⟨by omega, ?_⟩
          rcases hlex with heqS | hltS
          · left
            -- `Xset ∪ Y = Xset ∪ Y'` with both disjoint from `Xset` implies `Y = Y'`!
            have := congrArg (· \ Xset) heqS
            rwa [Finset.union_sdiff_cancel_left hdisj_XY, Finset.union_sdiff_cancel_left hdisj_XY'] at this
          · right
            rw [Finset.union_comm Xset Y, Finset.union_comm Xset Y'] at hltS
            exact (finsetLexLt_union_right_iff hcardY hdisj_XY.symm hdisj_XY'.symm).mpr hltS
      refine ⟨(hC_mem _).mpr ⟨Xset, Y, hX_sub, hcanY, hW_eq ▸ hcanW.2.1, by rw [hW_eq]; rfl⟩, ?_⟩
      intro q' hq' hiso
      obtain ⟨Xset', Y', hX', hcanY', hcard', rfl⟩ := (hC_mem q').mp hq'
      have hW'_sub : Xset' ∪ Y' ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
        change Xset' ∪ Y' ⊆ BT.bComponent x
        rw [hcmp_x]; exact Finset.union_subset_union hX' hcanY'.1
      have hleW := hcanW.2.2 (Xset' ∪ Y') ⟨hcanW.2.1, hcard', hcanW.1, hW'_sub, hiso⟩
      have hs1 : (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts
          (W ∪ (BT.inducedBG hBT x).bnd)).verts \ BT.bAdhesion x = W := by
        simp only [torsoFinGraph, BoundariedTD.inducedBG]
        exact Finset.union_sdiff_cancel_right
          (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanW.1 hu)).2)
      have hs2 : (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts
          (Xset' ∪ Y' ∪ BT.bAdhesion x)).verts \ BT.bAdhesion x = Xset' ∪ Y' := by
        simp only [torsoFinGraph]
        exact Finset.union_sdiff_cancel_right
          (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hW'_sub hu)).2)
      unfold candLe
      dsimp only
      rw [hs1, hs2]
      exact hleW
    · rintro ⟨hqC, hminC⟩
      obtain ⟨Xset, Y, hX, hcanY, hcard, hq_eq⟩ := (hC_mem (p, H)).mp hqC
      rcases Prod.mk.inj hq_eq with ⟨rfl, rfl⟩
      have hW_sub : Xset ∪ Y ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
        change Xset ∪ Y ⊆ BT.bComponent x
        rw [hcmp_x]; exact Finset.union_subset_union hX hcanY.1
      -- Let `W₀` be the canonical representative of `Xset ∪ Y` at `x`: by forward direction, `W₀`'s pair is in `C`!
      obtain ⟨W₀, hcanW₀, hEq₀⟩ := exists_canonicalRep (BT.inducedSubTD_isBoundariedTD hBT x) hW_sub hcard
      have hW₀_in_C : (bDepthSum (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) W₀,
          torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (W₀ ∪ BT.bAdhesion x)) ∈ C := by
        -- Split `W₀ = X₀ ∪ Y₀`, and by the same exchange argument `Y₀` is canonical at `y`!
        let X₀ := W₀ ∩ (BT.bag x \ BT.bAdhesion x)
        let Y₀ := W₀ ∩ BT.bComponent y
        have hX₀ : X₀ ⊆ BT.bag x \ BT.bAdhesion x := Finset.inter_subset_right
        have hY₀ : Y₀ ⊆ BT.bComponent y := Finset.inter_subset_right
        have hW₀_eq : W₀ = X₀ ∪ Y₀ := by
          ext u; simp only [X₀, Y₀, Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hu; have hc' : u ∈ BT.bComponent x := hcanW₀.1 hu; rw [hcmp_x, Finset.mem_union] at hc'
            rcases hc' with h | h <;> [exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩]
          · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        have hdisj₀ : Disjoint X₀ Y₀ := Finset.disjoint_left.mpr fun u huX huY =>
          Finset.disjoint_left.mp hcmpy_disj_bag (hY₀ huY) (Finset.mem_sdiff.mp (hX₀ huX)).1
        have hcanY₀ : IsCanonicalRep c (BT.inducedBG hBT y) (BT.inducedSubTD y)
            (BT.inducedSubTD_isBoundariedTD hBT y) Y₀ := by
          refine ⟨hY₀, le_trans (Finset.card_le_card Finset.inter_subset_left) hcanW₀.2.1, fun Y' hEqY => ?_⟩
          have hY'sub : Y' ⊆ BT.bComponent y := hEqY.2.2.2.1
          have hcardY : Y₀.card = Y'.card := torsoEquiv_card_eq hEqY.2.2
          have hdisj' : Disjoint X₀ Y' := Finset.disjoint_left.mpr fun u huX huY' =>
            Finset.disjoint_left.mp hcmpy_disj_bag (hY'sub huY') (Finset.mem_sdiff.mp (hX₀ huX)).1
          have hW'_sub : X₀ ∪ Y' ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
            change X₀ ∪ Y' ⊆ BT.bComponent x; rw [hcmp_x]; exact Finset.union_subset_union hX₀ hY'sub
          have hW'_card : (X₀ ∪ Y').card ≤ c := by
            rw [Finset.card_union_of_disjoint hdisj', ← hcardY, ← Finset.card_union_of_disjoint hdisj₀, ← hW₀_eq]
            exact hcanW₀.2.1
          have hiso_W : FixBndIso (BT.bAdhesion x)
              (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (W₀ ∪ BT.bAdhesion x))
              (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts ((X₀ ∪ Y') ∪ BT.bAdhesion x)) := by
            rw [hW₀_eq, torsoFinGraph_eq_of_torso_eq (claim_A_5_one BT hBT hch hX₀ hY₀),
              torsoFinGraph_eq_of_torso_eq (claim_A_5_one BT hBT hch hX₀ hY'sub)]
            have h1 := combined_torso_fixBndIso_congr (J := BT.edges x) (Z := ∅) (Z' := ∅) (Z_adh := ∅)
              (H_z := ⟨∅, ∅⟩) (H_z' := ⟨∅, ∅⟩)
              hX₀ (BT.bAdhesion_subset_bag hBT x) hAdh_y_sub (Finset.empty_subset _)
              rfl rfl (by simp) (by simp)
              (Disjoint.mono_left hY₀ hcmpy_disj_bag)
              (Disjoint.mono_left hY'sub hcmpy_disj_bag)
              (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
              (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
              hEqY.2.2.2.2 (fixBndIso_refl (Finset.empty_subset _))
            simp only [Finset.union_empty] at h1
            rwa [show (BT.inducedBG hBT y).bnd = BT.bAdhesion y from rfl] at h1
          have hleW := hcanW₀.2.2 (X₀ ∪ Y') ⟨hcanW₀.2.1, hW'_card, hcanW₀.1, hW'_sub, hiso_W⟩
          unfold bSubsetLe at hleW ⊢
          rw [hW₀_eq, hdepth_split hX₀ hY₀, hdepth_split hX₀ hY'sub, hcardY] at hleW
          rcases hleW with hlt | ⟨heq, hlex⟩
          · exact Or.inl (by omega)
          · right; refine ⟨by omega, ?_⟩
            rcases hlex with heqS | hltS
            · left; have := congrArg (· \ X₀) heqS
              rwa [Finset.union_sdiff_cancel_left hdisj₀, Finset.union_sdiff_cancel_left hdisj'] at this
            · right; rw [Finset.union_comm X₀ Y₀, Finset.union_comm X₀ Y'] at hltS
              exact (finsetLexLt_union_right_iff hcardY hdisj₀.symm hdisj'.symm).mpr hltS
        exact (hC_mem _).mpr ⟨X₀, Y₀, hX₀, hcanY₀, hW₀_eq ▸ hcanW₀.2.1, by rw [hW₀_eq]⟩
      have hle1 : bSubsetLe (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) (Xset ∪ Y) W₀ := by
        have h1 := hminC _ hW₀_in_C hEq₀.2.2.2.2
        have hs1 : (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts
            (Xset ∪ Y ∪ BT.bAdhesion x)).verts \ BT.bAdhesion x = Xset ∪ Y := by
          simp only [torsoFinGraph]
          exact Finset.union_sdiff_cancel_right
            (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hW_sub hu)).2)
        have hs2 : (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts
            (W₀ ∪ BT.bAdhesion x)).verts \ BT.bAdhesion x = W₀ := by
          simp only [torsoFinGraph]
          exact Finset.union_sdiff_cancel_right
            (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanW₀.1 hu)).2)
        unfold candLe at h1; dsimp only at h1; rw [hs1, hs2] at h1; exact h1
      have hle2 := hcanW₀.2.2 (Xset ∪ Y) (torsoEquivC_symm hEq₀)
      have heq_W : Xset ∪ Y = W₀ :=
        bSubsetLe_antisymm (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) hle1 hle2
      exact mem_reps_iff.mpr ⟨W₀, hcanW₀, by rw [heq_W], by rw [heq_W]; rfl⟩
  · -- 2-child case: `BT.tree.children x = {y, z}` (`y ≠ z`).
    intro x y z hne hch
    left
    dsimp only [ρ, closureAutomaton]
    have hy_ch : y ∈ BT.tree.children x := by rw [hch]; simp
    have hz_ch : z ∈ BT.tree.children x := by rw [hch]; simp
    have hpar_y : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy_ch
    have hpar_z : BT.tree.parent z = some x := (BT.tree.mem_children_iff).mp hz_ch
    have hAdh_y_sub : BT.bAdhesion y ⊆ BT.bag x := by
      unfold BoundariedTD.bAdhesion; rw [hpar_y]; exact Finset.inter_subset_right
    have hAdh_z_sub : BT.bAdhesion z ⊆ BT.bag x := by
      unfold BoundariedTD.bAdhesion; rw [hpar_z]; exact Finset.inter_subset_right
    have hcmp_disj_bag : ∀ {ch : V}, ch ∈ BT.tree.children x → Disjoint (BT.bComponent ch) (BT.bag x) := by
      intro ch hch'
      rw [Finset.disjoint_left]; intro u huc hux
      have hpc := (BT.tree.mem_children_iff).mp hch'
      obtain ⟨w, hw, huw⟩ := (BT.mem_bags_iff).mp (Finset.mem_sdiff.mp huc).1
      have hwc := mem_bag_of_anc_between hBT.1.1
        (BT.tree.ancestor_of_parent hpc)
        ((BT.tree.mem_subtree_iff).mp hw) hux huw
      apply (Finset.mem_sdiff.mp huc).2
      unfold BoundariedTD.bAdhesion; rw [hpc]; exact Finset.mem_inter.mpr ⟨hwc, hux⟩
    have hcmpy_disj_bag := hcmp_disj_bag hy_ch
    have hcmpz_disj_bag := hcmp_disj_bag hz_ch
    have hcmpy_disj_cmpz : Disjoint (BT.bComponent y) (BT.bComponent z) := by
      rw [Finset.disjoint_left]; intro u huy huz
      obtain ⟨w1, hw1, hu1⟩ := (BT.mem_bags_iff).mp (Finset.mem_sdiff.mp huy).1
      obtain ⟨w2, hw2, hu2⟩ := (BT.mem_bags_iff).mp (Finset.mem_sdiff.mp huz).1
      have htop_mem := BT.toRootedTD.topNode_mem_bag hBT.1.1 (hBT.1.1.1 w1 hu1)
      have ht1 := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 (hBT.1.1.1 w1 hu1) hu1
      have ht2 := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 (hBT.1.1.1 w1 hu1) hu2
      have hx1 := BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpar_y) ((BT.tree.mem_subtree_iff).mp hw1)
      have hux : u ∈ BT.bag x := by
        rcases BT.tree.ancestor_total ht1 hx1 with htx | hxt
        · exact mem_bag_of_anc_between hBT.1.1 htx hx1 htop_mem hu1
        · by_cases hEq : BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1) = x
          · exact hEq ▸ htop_mem
          · exfalso
            have hy_top : BT.tree.Ancestor y (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) := by
              rcases BT.tree.ancestor_total ((BT.tree.mem_subtree_iff).mp hw1) ht1 with h1 | h2
              · exact h1
              · have hdy := BT.tree.depth_eq_succ_of_parent hpar_y
                have hd1 := BT.tree.depth_le_of_ancestor hxt
                have hd2 := BT.tree.depth_le_of_ancestor h2
                by_cases hdEq : BT.tree.depth (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) = BT.tree.depth x
                · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxt hdEq.symm).symm hEq
                · rw [BT.tree.eq_of_ancestor_of_depth_eq h2 (by omega)]; exact BT.tree.ancestor_refl _
            have hz_top : BT.tree.Ancestor z (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) := by
              rcases BT.tree.ancestor_total ((BT.tree.mem_subtree_iff).mp hw2) ht2 with h1 | h2
              · exact h1
              · have hdz := BT.tree.depth_eq_succ_of_parent hpar_z
                have hd1 := BT.tree.depth_le_of_ancestor hxt
                have hd2 := BT.tree.depth_le_of_ancestor h2
                by_cases hdEq : BT.tree.depth (BT.toRootedTD.topNode hBT.1.1 (hBT.1.1.1 w1 hu1)) = BT.tree.depth x
                · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq hxt hdEq.symm).symm hEq
                · rw [BT.tree.eq_of_ancestor_of_depth_eq h2 (by omega)]; exact BT.tree.ancestor_refl _
            exact Finset.disjoint_left.mp (BT.tree.children_subtree_disjoint hy_ch hz_ch hne)
              ((BT.tree.mem_subtree_iff).mpr hy_top) ((BT.tree.mem_subtree_iff).mpr hz_top)
      exact Finset.disjoint_left.mp hcmpy_disj_bag huy hux
    have hcmp_x : BT.bComponent x = (BT.bag x \ BT.bAdhesion x) ∪ BT.bComponent y ∪ BT.bComponent z := by
      have h1 := BT.bComponent_eq_margin_union_children hBT x
      rw [hch, Finset.biUnion_insert, Finset.singleton_biUnion] at h1
      rw [h1, Finset.union_assoc]
    have hdepth_split : ∀ {Xset Y Z : Finset ℕ},
        Xset ⊆ BT.bag x \ BT.bAdhesion x → Y ⊆ BT.bComponent y → Z ⊆ BT.bComponent z →
        bDepthSum (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) (Xset ∪ Y ∪ Z) =
          bDepthSum (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) Y +
          bDepthSum (BT.inducedSubTD z) (BT.inducedSubTD_isBoundariedTD hBT z) Z + Y.card + Z.card := by
      intro Xset Y Z hX hY hZ
      have hdXY : Disjoint Xset Y := Finset.disjoint_left.mpr fun u huX huY =>
        Finset.disjoint_left.mp hcmpy_disj_bag (hY huY) (Finset.mem_sdiff.mp (hX huX)).1
      have hdXZ : Disjoint Xset Z := Finset.disjoint_left.mpr fun u huX huZ =>
        Finset.disjoint_left.mp hcmpz_disj_bag (hZ huZ) (Finset.mem_sdiff.mp (hX huX)).1
      have hdYZ : Disjoint Y Z := Disjoint.mono hY hZ hcmpy_disj_cmpz
      unfold bDepthSum
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩), Finset.sum_union hdXY]
      have hX0 : ∑ u ∈ Xset, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u = 0 :=
        Finset.sum_eq_zero fun u hu => bDepthFun_inducedSubTD_bag BT hBT x (Finset.mem_sdiff.mp (hX hu)).1
      have hY1 : ∑ u ∈ Y, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u =
          ∑ u ∈ Y, (bDepthFun (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) u + 1) :=
        Finset.sum_congr rfl fun u hu => bDepthFun_inducedSubTD_child BT hBT hy_ch (hY hu)
      have hZ1 : ∑ u ∈ Z, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u =
          ∑ u ∈ Z, (bDepthFun (BT.inducedSubTD z) (BT.inducedSubTD_isBoundariedTD hBT z) u + 1) :=
        Finset.sum_congr rfl fun u hu => bDepthFun_inducedSubTD_child BT hBT hz_ch (hZ hu)
      rw [hX0, zero_add, hY1, hZ1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      omega
    set C := closureCandidates c (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) (BT.bAdhesion z) (BT.edges x)
      (reps c (BT.inducedBG hBT y) (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y))
      (reps c (BT.inducedBG hBT z) (BT.inducedSubTD z) (BT.inducedSubTD_isBoundariedTD hBT z))
    have hC_mem : ∀ q, q ∈ C ↔ ∃ Xset Y Z, Xset ⊆ BT.bag x \ BT.bAdhesion x ∧
        IsCanonicalRep c (BT.inducedBG hBT y) (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) Y ∧
        IsCanonicalRep c (BT.inducedBG hBT z) (BT.inducedSubTD z) (BT.inducedSubTD_isBoundariedTD hBT z) Z ∧
        (Xset ∪ Y ∪ Z).card ≤ c ∧
        q = (bDepthSum (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) (Xset ∪ Y ∪ Z),
          torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (Xset ∪ Y ∪ Z ∪ BT.bAdhesion x)) := by
      intro q
      simp only [C, closureCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powerset]
      constructor
      · rintro ⟨⟨⟨⟨py, Hy⟩, ⟨pz, Hz⟩⟩, Xset⟩, ⟨⟨⟨hpy_mem, hpz_mem⟩, hX⟩, hcard⟩, rfl⟩
        obtain ⟨Y, hcanY, rfl, rfl⟩ := mem_reps_iff.mp hpy_mem
        obtain ⟨Z, hcanZ, rfl, rfl⟩ := mem_reps_iff.mp hpz_mem
        have hY_sdiff : (torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts
            (Y ∪ (BT.inducedBG hBT y).bnd)).verts \ BT.bAdhesion y = Y := by
          simp only [torsoFinGraph, BoundariedTD.inducedBG]
          exact Finset.union_sdiff_cancel_right
            (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanY.1 hu)).2)
        have hZ_sdiff : (torsoFinGraph (BT.inducedBG hBT z).G (BT.inducedBG hBT z).verts
            (Z ∪ (BT.inducedBG hBT z).bnd)).verts \ BT.bAdhesion z = Z := by
          simp only [torsoFinGraph, BoundariedTD.inducedBG]
          exact Finset.union_sdiff_cancel_right
            (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanZ.1 hu)).2)
        simp only [hY_sdiff, hZ_sdiff] at hcard ⊢
        refine ⟨Xset, Y, Z, hX, hcanY, hcanZ, hcard, ?_⟩
        refine Prod.ext (hdepth_split hX hcanY.1 hcanZ.1).symm
          (torsoFinGraph_eq_of_torso_eq (claim_A_5 BT hBT hne hch hX hcanY.1 hcanZ.1)).symm
      · rintro ⟨Xset, Y, Z, hX, hcanY, hcanZ, hcard, rfl⟩
        refine ⟨⟨⟨(bDepthSum (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) Y,
          torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts (Y ∪ BT.bAdhesion y)),
          (bDepthSum (BT.inducedSubTD z) (BT.inducedSubTD_isBoundariedTD hBT z) Z,
          torsoFinGraph (BT.inducedBG hBT z).G (BT.inducedBG hBT z).verts (Z ∪ BT.bAdhesion z))⟩,
          Xset⟩, ⟨⟨⟨mem_reps_iff.mpr ⟨Y, hcanY, rfl, rfl⟩, mem_reps_iff.mpr ⟨Z, hcanZ, rfl, rfl⟩⟩, hX⟩, ?_⟩, ?_⟩
        · have hY_sdiff : (torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts
              (Y ∪ BT.bAdhesion y)).verts \ BT.bAdhesion y = Y := by
            simp only [torsoFinGraph]
            exact Finset.union_sdiff_cancel_right
              (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanY.1 hu)).2)
          have hZ_sdiff : (torsoFinGraph (BT.inducedBG hBT z).G (BT.inducedBG hBT z).verts
              (Z ∪ BT.bAdhesion z)).verts \ BT.bAdhesion z = Z := by
            simp only [torsoFinGraph]
            exact Finset.union_sdiff_cancel_right
              (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanZ.1 hu)).2)
          simpa [hY_sdiff, hZ_sdiff] using hcard
        · have hY_sdiff : (torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts
              (Y ∪ BT.bAdhesion y)).verts \ BT.bAdhesion y = Y := by
            simp only [torsoFinGraph]
            exact Finset.union_sdiff_cancel_right
              (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanY.1 hu)).2)
          have hZ_sdiff : (torsoFinGraph (BT.inducedBG hBT z).G (BT.inducedBG hBT z).verts
              (Z ∪ BT.bAdhesion z)).verts \ BT.bAdhesion z = Z := by
            simp only [torsoFinGraph]
            exact Finset.union_sdiff_cancel_right
              (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanZ.1 hu)).2)
          simp only [hY_sdiff, hZ_sdiff]
          refine Prod.ext (hdepth_split hX hcanY.1 hcanZ.1).symm
            (torsoFinGraph_eq_of_torso_eq (claim_A_5 BT hBT hne hch hX hcanY.1 hcanZ.1)).symm
    -- Helper: any canonical `W` at `x` has canonical projections `Y = W ∩ bComponent y`, `Z = W ∩ bComponent z`,
    -- hence its pair lies in `C`!
    have hcan_in_C : ∀ {W : Finset ℕ},
        IsCanonicalRep c (BT.inducedBG hBT x) (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) W →
        (bDepthSum (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) W,
          torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (W ∪ BT.bAdhesion x)) ∈ C := by
      intro W hcanW
      let Xset := W ∩ (BT.bag x \ BT.bAdhesion x)
      let Y := W ∩ BT.bComponent y
      let Z := W ∩ BT.bComponent z
      have hX_sub : Xset ⊆ BT.bag x \ BT.bAdhesion x := Finset.inter_subset_right
      have hY_sub : Y ⊆ BT.bComponent y := Finset.inter_subset_right
      have hZ_sub : Z ⊆ BT.bComponent z := Finset.inter_subset_right
      have hW_eq : W = Xset ∪ Y ∪ Z := by
        ext u; simp only [Xset, Y, Z, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hu; have hc' : u ∈ BT.bComponent x := hcanW.1 hu; rw [hcmp_x, Finset.mem_union, Finset.mem_union] at hc'
          rcases hc' with (h | h) | h
          · exact Or.inl (Or.inl ⟨hu, h⟩)
          · exact Or.inl (Or.inr ⟨hu, h⟩)
          · exact Or.inr ⟨hu, h⟩
        · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
      have hdXY : Disjoint Xset Y := Finset.disjoint_left.mpr fun u huX huY =>
        Finset.disjoint_left.mp hcmpy_disj_bag (hY_sub huY) (Finset.mem_sdiff.mp (hX_sub huX)).1
      have hdXZ : Disjoint Xset Z := Finset.disjoint_left.mpr fun u huX huZ =>
        Finset.disjoint_left.mp hcmpz_disj_bag (hZ_sub huZ) (Finset.mem_sdiff.mp (hX_sub huX)).1
      have hdYZ : Disjoint Y Z := Disjoint.mono hY_sub hZ_sub hcmpy_disj_cmpz
      have hcanY : IsCanonicalRep c (BT.inducedBG hBT y) (BT.inducedSubTD y)
          (BT.inducedSubTD_isBoundariedTD hBT y) Y := by
        refine ⟨hY_sub, le_trans (Finset.card_le_card Finset.inter_subset_left) hcanW.2.1, fun Y' hEqY => ?_⟩
        have hY'sub : Y' ⊆ BT.bComponent y := hEqY.2.2.2.1
        have hcardY : Y.card = Y'.card := torsoEquiv_card_eq hEqY.2.2
        have hdXY' : Disjoint Xset Y' := Finset.disjoint_left.mpr fun u huX huY' =>
          Finset.disjoint_left.mp hcmpy_disj_bag (hY'sub huY') (Finset.mem_sdiff.mp (hX_sub huX)).1
        have hdY'Z : Disjoint Y' Z := Disjoint.mono hY'sub hZ_sub hcmpy_disj_cmpz
        have hW'_sub : Xset ∪ Y' ∪ Z ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
          change Xset ∪ Y' ∪ Z ⊆ BT.bComponent x
          rw [hcmp_x]; exact Finset.union_subset_union (Finset.union_subset_union hX_sub hY'sub) hZ_sub
        have hW'_card : (Xset ∪ Y' ∪ Z).card ≤ c := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdXZ, hdY'Z⟩),
            Finset.card_union_of_disjoint hdXY', ← hcardY,
            ← Finset.card_union_of_disjoint hdXY,
            ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩), ← hW_eq]
          exact hcanW.2.1
        have hiso_W : FixBndIso (BT.bAdhesion x)
            (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (W ∪ BT.bAdhesion x))
            (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts ((Xset ∪ Y' ∪ Z) ∪ BT.bAdhesion x)) := by
          rw [hW_eq, torsoFinGraph_eq_of_torso_eq (claim_A_5 BT hBT hne hch hX_sub hY_sub hZ_sub),
            torsoFinGraph_eq_of_torso_eq (claim_A_5 BT hBT hne hch hX_sub hY'sub hZ_sub)]
          exact combined_torso_fixBndIso_congr hX_sub (BT.bAdhesion_subset_bag hBT x)
            hAdh_y_sub hAdh_z_sub rfl rfl rfl rfl
            (Disjoint.mono_left hY_sub hcmpy_disj_bag)
            (Disjoint.mono_left hY'sub hcmpy_disj_bag)
            (Disjoint.mono_left hZ_sub hcmpz_disj_bag)
            (Disjoint.mono_left hZ_sub hcmpz_disj_bag)
            hdYZ hdY'Z hEqY.2.2.2.2 (fixBndIso_refl Finset.subset_union_right)
        have hleW := hcanW.2.2 (Xset ∪ Y' ∪ Z) ⟨hcanW.2.1, hW'_card, hcanW.1, hW'_sub, hiso_W⟩
        unfold bSubsetLe at hleW ⊢
        rw [hW_eq, hdepth_split hX_sub hY_sub hZ_sub, hdepth_split hX_sub hY'sub hZ_sub, hcardY] at hleW
        rcases hleW with hlt | ⟨heq, hlex⟩
        · exact Or.inl (by omega)
        · right; refine ⟨by omega, ?_⟩
          have hd_D : Disjoint Y (Xset ∪ Z) := Finset.disjoint_union_right.mpr ⟨hdXY.symm, hdYZ⟩
          have hd_D' : Disjoint Y' (Xset ∪ Z) := Finset.disjoint_union_right.mpr ⟨hdXY'.symm, hdY'Z⟩
          have hrew1 : Xset ∪ Y ∪ Z = Y ∪ (Xset ∪ Z) := by ext w; simp only [Finset.mem_union]; tauto
          have hrew2 : Xset ∪ Y' ∪ Z = Y' ∪ (Xset ∪ Z) := by ext w; simp only [Finset.mem_union]; tauto
          rw [hrew1, hrew2] at hlex
          rcases hlex with heqS | hltS
          · left; have := congrArg (· \ (Xset ∪ Z)) heqS
            rwa [Finset.union_sdiff_cancel_right hd_D, Finset.union_sdiff_cancel_right hd_D'] at this
          · right; exact (finsetLexLt_union_right_iff hcardY hd_D hd_D').mpr hltS
      have hcanZ : IsCanonicalRep c (BT.inducedBG hBT z) (BT.inducedSubTD z)
          (BT.inducedSubTD_isBoundariedTD hBT z) Z := by
        refine ⟨hZ_sub, le_trans (Finset.card_le_card Finset.inter_subset_left) hcanW.2.1, fun Z' hEqZ => ?_⟩
        have hZ'sub : Z' ⊆ BT.bComponent z := hEqZ.2.2.2.1
        have hcardZ : Z.card = Z'.card := torsoEquiv_card_eq hEqZ.2.2
        have hdXZ' : Disjoint Xset Z' := Finset.disjoint_left.mpr fun u huX huZ' =>
          Finset.disjoint_left.mp hcmpz_disj_bag (hZ'sub huZ') (Finset.mem_sdiff.mp (hX_sub huX)).1
        have hdYZ' : Disjoint Y Z' := Disjoint.mono hY_sub hZ'sub hcmpy_disj_cmpz
        have hW'_sub : Xset ∪ Y ∪ Z' ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
          change Xset ∪ Y ∪ Z' ⊆ BT.bComponent x
          rw [hcmp_x]; exact Finset.union_subset_union (Finset.union_subset_union hX_sub hY_sub) hZ'sub
        have hW'_card : (Xset ∪ Y ∪ Z').card ≤ c := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdXZ', hdYZ'⟩), ← hcardZ,
            ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩), ← hW_eq]
          exact hcanW.2.1
        have hiso_W : FixBndIso (BT.bAdhesion x)
            (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (W ∪ BT.bAdhesion x))
            (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts ((Xset ∪ Y ∪ Z') ∪ BT.bAdhesion x)) := by
          rw [hW_eq, torsoFinGraph_eq_of_torso_eq (claim_A_5 BT hBT hne hch hX_sub hY_sub hZ_sub),
            torsoFinGraph_eq_of_torso_eq (claim_A_5 BT hBT hne hch hX_sub hY_sub hZ'sub)]
          exact combined_torso_fixBndIso_congr hX_sub (BT.bAdhesion_subset_bag hBT x)
            hAdh_y_sub hAdh_z_sub rfl rfl rfl rfl
            (Disjoint.mono_left hY_sub hcmpy_disj_bag)
            (Disjoint.mono_left hY_sub hcmpy_disj_bag)
            (Disjoint.mono_left hZ_sub hcmpz_disj_bag)
            (Disjoint.mono_left hZ'sub hcmpz_disj_bag)
            hdYZ hdYZ' (fixBndIso_refl Finset.subset_union_right) hEqZ.2.2.2.2
        have hleW := hcanW.2.2 (Xset ∪ Y ∪ Z') ⟨hcanW.2.1, hW'_card, hcanW.1, hW'_sub, hiso_W⟩
        unfold bSubsetLe at hleW ⊢
        rw [hW_eq, hdepth_split hX_sub hY_sub hZ_sub, hdepth_split hX_sub hY_sub hZ'sub, hcardZ] at hleW
        rcases hleW with hlt | ⟨heq, hlex⟩
        · exact Or.inl (by omega)
        · right; refine ⟨by omega, ?_⟩
          have hd_D : Disjoint Z (Xset ∪ Y) := Finset.disjoint_union_right.mpr ⟨hdXZ.symm, hdYZ.symm⟩
          have hd_D' : Disjoint Z' (Xset ∪ Y) := Finset.disjoint_union_right.mpr ⟨hdXZ'.symm, hdYZ'.symm⟩
          rw [Finset.union_comm (Xset ∪ Y) Z, Finset.union_comm (Xset ∪ Y) Z'] at hlex
          rcases hlex with heqS | hltS
          · left; have := congrArg (· \ (Xset ∪ Y)) heqS
            rwa [Finset.union_sdiff_cancel_right hd_D, Finset.union_sdiff_cancel_right hd_D'] at this
          · right; exact (finsetLexLt_union_right_iff hcardZ hd_D hd_D').mpr hltS
      exact (hC_mem _).mpr ⟨Xset, Y, Z, hX_sub, hcanY, hcanZ, hW_eq ▸ hcanW.2.1, by rw [hW_eq]⟩
    ext ⟨p, H⟩
    simp only [filterCandidates, Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨W, hcanW, rfl, rfl⟩ := mem_reps_iff.mp hq
      refine ⟨hcan_in_C hcanW, fun q' hq' hiso => ?_⟩
      obtain ⟨Xset', Y', Z', hX', hcanY', hcanZ', hcard', rfl⟩ := (hC_mem q').mp hq'
      have hW'_sub : Xset' ∪ Y' ∪ Z' ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
        change Xset' ∪ Y' ∪ Z' ⊆ BT.bComponent x
        rw [hcmp_x]; exact Finset.union_subset_union (Finset.union_subset_union hX' hcanY'.1) hcanZ'.1
      have hleW := hcanW.2.2 (Xset' ∪ Y' ∪ Z') ⟨hcanW.2.1, hcard', hcanW.1, hW'_sub, hiso⟩
      have hs1 : (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts
          (W ∪ (BT.inducedBG hBT x).bnd)).verts \ BT.bAdhesion x = W := by
        simp only [torsoFinGraph, BoundariedTD.inducedBG]
        exact Finset.union_sdiff_cancel_right
          (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanW.1 hu)).2)
      have hs2 : (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts
          (Xset' ∪ Y' ∪ Z' ∪ BT.bAdhesion x)).verts \ BT.bAdhesion x = Xset' ∪ Y' ∪ Z' := by
        simp only [torsoFinGraph]
        exact Finset.union_sdiff_cancel_right
          (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hW'_sub hu)).2)
      unfold candLe; dsimp only; rw [hs1, hs2]; exact hleW
    · rintro ⟨hqC, hminC⟩
      obtain ⟨Xset, Y, Z, hX, hcanY, hcanZ, hcard, hq_eq⟩ := (hC_mem (p, H)).mp hqC
      rcases Prod.mk.inj hq_eq with ⟨rfl, rfl⟩
      have hW_sub : Xset ∪ Y ∪ Z ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
        change Xset ∪ Y ∪ Z ⊆ BT.bComponent x
        rw [hcmp_x]; exact Finset.union_subset_union (Finset.union_subset_union hX hcanY.1) hcanZ.1
      obtain ⟨W₀, hcanW₀, hEq₀⟩ := exists_canonicalRep (BT.inducedSubTD_isBoundariedTD hBT x) hW_sub hcard
      have hle1 : bSubsetLe (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) (Xset ∪ Y ∪ Z) W₀ := by
        have h1 := hminC _ (hcan_in_C hcanW₀) hEq₀.2.2.2.2
        have hs1 : (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts
            (Xset ∪ Y ∪ Z ∪ BT.bAdhesion x)).verts \ BT.bAdhesion x = Xset ∪ Y ∪ Z := by
          simp only [torsoFinGraph]
          exact Finset.union_sdiff_cancel_right
            (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hW_sub hu)).2)
        have hs2 : (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts
            (W₀ ∪ BT.bAdhesion x)).verts \ BT.bAdhesion x = W₀ := by
          simp only [torsoFinGraph]
          exact Finset.union_sdiff_cancel_right
            (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcanW₀.1 hu)).2)
        unfold candLe at h1; dsimp only at h1; rw [hs1, hs2] at h1; exact h1
      have hle2 := hcanW₀.2.2 (Xset ∪ Y ∪ Z) (torsoEquivC_symm hEq₀)
      have heq_W : Xset ∪ Y ∪ Z = W₀ :=
        bSubsetLe_antisymm (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) hle1 hle2
      exact mem_reps_iff.mpr ⟨W₀, hcanW₀, by rw [heq_W], by rw [heq_W]; rfl⟩

end Reps

end MinorDecomp.Dyn
