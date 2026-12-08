module

public import MinorDecomp.Lean.SBDStore
public import MinorDecomp.Lean.SBDTreeMath
import MinorDecomp.Wram.FastArithHook

/-!
# Helper mathematics and Word-RAM primitives for node replacement (Korhonen, Lemma 8.5)

This file provides:
1. Pure tree-replacement mathematics (`IsReplacedGraph`, `isTree_of_replace`, branch-side
   correspondence lemmas `mem_treeBranch_of_replace_ext` / `_rewire` / `_int`, and
   `torso_bd_singleton_eq_inc`) showing that replacing an internal node `t` of a tree `T` by a
   superbranch decomposition `𝒯_t` of `torso(t)` yields a valid superbranch decomposition with
   adhesions preserved from `𝒯` and `𝒯_t`.
2. Four small, linear-time deterministic Word-RAM primitives used by `sbdReplaceNode`
   (`MinorDecomp/Lean/SBDReplace.lean`):
   * `sbdCopyVertsOffset`: copy `St.vGlob[0..vCount-1]` composed with `S.vGlob` into
     `S.vGlob[vOff..vOff+vCount-1]` in `O(vCount + 1)`.
   * `sbdCopyEdgeShifted`: create a fresh arena edge in `S.hg` and copy the incidence SLL of
     `heSrc` from `St.hg` with vertex shift `+ vOff` in `O(|inc(heSrc)| + 1)`.
   * `sbdCopyAdhMapped`: copy an adhesion SLL from `St` into `S`, mapping each local vertex
     through `S.vGlob` in `O(|adh| + 1)`.
   * `sbdCopyIntNodes`: copy all active internal nodes of `St` into fresh nodes of `S`,
     filling `nodeMap` in `O(St.nodeNext + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure tree-replacement mathematics -/

/-- Graph-level relation witnessing that `T'` is obtained from a tree `T` by replacing an
internal node `t` (with `deg_T(t) ≥ 2`) with a tree `T_t` whose leaves `L_t` biject onto the
neighbors `N_T(t)` via `φ`, gluing each `u ∈ N_T(t)` directly to the unique internal neighbor
`leafNbr (φ⁻¹ u)` of `φ⁻¹ u` in `T_t`. -/
structure IsReplacedGraph {V Vt V' : Type*} [Fintype V] [Fintype Vt] [Fintype V']
    [DecidableEq V] [DecidableEq Vt] [DecidableEq V']
    (T : SimpleGraph V) (Tt : SimpleGraph Vt) (T' : SimpleGraph V')
    [DecidableRel T.Adj] [DecidableRel Tt.Adj] [DecidableRel T'.Adj]
    (t : V) (inl : {u : V // u ≠ t} → V') (inr : {x : Vt // 2 ≤ Tt.degree x} → V')
    (φ : {ℓ : Vt // Tt.degree ℓ ≤ 1} ≃ {u : V // T.Adj t u}) : Prop where
  /-- `T` has degree ≥ 3 at `t` (hence `T_t` has ≥ 3 leaves and at least one internal node). -/
  deg_t : 3 ≤ T.degree t
  /-- Every leaf of `T_t` has degree 1 and its unique neighbor is internal (degree ≥ 2). -/
  leaf_nbr_int : ∀ (ℓ : Vt), Tt.degree ℓ ≤ 1 →
    ∃ v : Vt, Tt.Adj ℓ v ∧ 2 ≤ Tt.degree v
  /-- `inl` and `inr` partition `V'` disjointly. -/
  inl_inj : Function.Injective inl
  inr_inj : Function.Injective inr
  disj : ∀ u x, inl u ≠ inr x
  cover : ∀ z : V', (∃ u, inl u = z) ∨ (∃ x, inr x = z)
  /-- Adjacency between two external nodes `u₁, u₂ ≠ t` is unchanged from `T`. -/
  adj_ext : ∀ u₁ u₂ : {u : V // u ≠ t}, T'.Adj (inl u₁) (inl u₂) ↔ T.Adj u₁.1 u₂.1
  /-- Adjacency between two internal nodes of `T_t` is unchanged from `T_t`. -/
  adj_int : ∀ x₁ x₂ : {x : Vt // 2 ≤ Tt.degree x}, T'.Adj (inr x₁) (inr x₂) ↔ Tt.Adj x₁.1 x₂.1
  /-- Adjacency between an external node `u ≠ t` and an internal node `x` of `T_t` holds iff
  `T.Adj t u` and `Tt.Adj (φ.symm ⟨u, _⟩) x`. -/
  adj_cross : ∀ (u : {u : V // u ≠ t}) (x : {x : Vt // 2 ≤ Tt.degree x}),
    T'.Adj (inl u) (inr x) ↔
      ∃ hu : T.Adj t u.1, Tt.Adj (φ.symm ⟨u.1, hu⟩).1 x.1

namespace IsReplacedGraph

variable {V Vt V' : Type*} [Fintype V] [Fintype Vt] [Fintype V']
  [DecidableEq V] [DecidableEq Vt] [DecidableEq V']
  {T : SimpleGraph V} {Tt : SimpleGraph Vt} {T' : SimpleGraph V'}
  [DecidableRel T.Adj] [DecidableRel Tt.Adj] [DecidableRel T'.Adj]
  {t : V} {inl : {u : V // u ≠ t} → V'} {inr : {x : Vt // 2 ≤ Tt.degree x} → V'}
  {φ : {ℓ : Vt // Tt.degree ℓ ≤ 1} ≃ {u : V // T.Adj t u}}

/-- Any simple path in `T_t` between two internal nodes stays inside the internal nodes. -/
lemma path_int_in_int (h : IsReplacedGraph T Tt T' t inl inr φ)
    {x y : Vt} (hx : 2 ≤ Tt.degree x) (hy : 2 ≤ Tt.degree y)
    (p : Tt.Walk x y) (hp : p.IsPath) :
    T'.Reachable (inr ⟨x, hx⟩) (inr ⟨y, hy⟩) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab p' ih =>
    have hp' : p'.IsPath := hp.of_cons
    cases p' with
    | nil =>
      exact SimpleGraph.Adj.reachable ((h.adj_int ⟨a, hx⟩ ⟨b, hy⟩).mpr hab)
    | @cons _ d _ hbd p'' =>
      have hne_ad : a ≠ d := by
        intro heq; subst heq
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support p''))
      have hbd_ne : b ≠ d := hbd.ne
      have hab_ne : b ≠ a := hab.ne.symm
      have hb_deg : 2 ≤ Tt.degree b := by
        have hsub : ({a, d} : Finset Vt) ⊆ Tt.neighborFinset b := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hab.symm
          · rw [Finset.mem_singleton.mp hz']; exact hbd
        have hcard : ({a, d} : Finset Vt).card = 2 := Finset.card_pair hne_ad
        have hle := Finset.card_le_card hsub
        rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
        exact hle
      exact (SimpleGraph.Adj.reachable ((h.adj_int ⟨a, hx⟩ ⟨b, hb_deg⟩).mpr hab)).trans
        (ih hb_deg hy hp')

/-- Any walk in `T` avoiding `t` lifts directly to a walk in `T'` on `inl`. -/
lemma walk_ext_lift (h : IsReplacedGraph T Tt T' t inl inr φ)
    {a b : V} (ha : a ≠ t) (hb : b ≠ t) (p : T.Walk a b) (hnot : t ∉ p.support) :
    T'.Reachable (inl ⟨a, ha⟩) (inl ⟨b, hb⟩) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy p' ih =>
    have hy : y ≠ t := fun heq => hnot (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (heq ▸ SimpleGraph.Walk.start_mem_support p'))
    have hnot' : t ∉ p'.support := fun hm => hnot (List.mem_cons_of_mem _ hm)
    exact (SimpleGraph.Adj.reachable ((h.adj_ext ⟨x, ha⟩ ⟨y, hy⟩).mpr hxy)).trans
      (ih hy hb hnot')

/-- Replacing internal node `t` of tree `T` by tree `T_t` yields a tree `T'`. -/
theorem isTree_of_replace (hT : T.IsTree) (hTt : Tt.IsTree)
    (h : IsReplacedGraph T Tt T' t inl inr φ) : T'.IsTree := by
  classical
  -- First pick a neighbor `u0` of `t` in `T`, its leaf `ℓ0 = φ.symm u0`, and an internal anchor `x0`.
  have hnbr_nonempty : (T.neighborFinset t).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; have := h.deg_t; wr_omega
  obtain ⟨u0, hu0_mem⟩ := hnbr_nonempty
  have hu0 : T.Adj t u0 := (SimpleGraph.mem_neighborFinset ..).mp hu0_mem
  let ℓ0 := φ.symm ⟨u0, hu0⟩
  obtain ⟨x0_val, hℓ0_x0, hx0_deg⟩ := h.leaf_nbr_int ℓ0.1 ℓ0.2
  let x0 : {x : Vt // 2 ≤ Tt.degree x} := ⟨x0_val, hx0_deg⟩
  have : Nonempty V' := ⟨inr x0⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · -- Connectedness: show every `z : V'` is reachable from `inr x0`.
    have hreach_x0 : ∀ z : V', T'.Reachable (inr x0) z := by
      intro z
      rcases h.cover z with ⟨⟨u, hu⟩, rfl⟩ | ⟨x, rfl⟩
      · -- Path in `T` from `t` to `u`: first step is `t ~ s`, rest avoids `t`.
        obtain ⟨p, hp, _⟩ := hT.existsUnique_path t u
        cases p with
        | nil => exact (hu rfl).elim
        | @cons _ s _ hts p' =>
          have hnot_t : t ∉ p'.support := by
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hs_ne : s ≠ t := hts.ne.symm
          let ℓs := φ.symm ⟨s, hts⟩
          obtain ⟨xs_val, hℓs_xs, hxs_deg⟩ := h.leaf_nbr_int ℓs.1 ℓs.2
          let xs : {x : Vt // 2 ≤ Tt.degree x} := ⟨xs_val, hxs_deg⟩
          obtain ⟨q, hq, _⟩ := hTt.existsUnique_path x0.1 xs.1
          have h1 : T'.Reachable (inr x0) (inr xs) := h.path_int_in_int x0.2 xs.2 q hq
          have h2 : T'.Adj (inl ⟨s, hs_ne⟩) (inr xs) :=
            (h.adj_cross ⟨s, hs_ne⟩ xs).mpr ⟨hts, hℓs_xs⟩
          have h3 : T'.Reachable (inl ⟨s, hs_ne⟩) (inl ⟨u, hu⟩) :=
            h.walk_ext_lift hs_ne hu p' hnot_t
          exact (h1.trans h2.symm.reachable).trans h3
      · obtain ⟨q, hq, _⟩ := hTt.existsUnique_path x0.1 x.1
        exact h.path_int_in_int x0.2 x.2 q hq
    exact ⟨fun a b => (hreach_x0 a).symm.trans (hreach_x0 b)⟩
  · -- Edge count: `|E(T')| + 1 = |V'|`.
    -- Vertex count: `|V'| = (|V| - 1) + |V_int(T_t)|`, where `|V_int(T_t)| + |L_t| = |Vt|`.
    have hV_sum : Fintype.card V' =
        Fintype.card {u : V // u ≠ t} + Fintype.card {x : Vt // 2 ≤ Tt.degree x} := by
      let eV : ({u : V // u ≠ t} ⊕ {x : Vt // 2 ≤ Tt.degree x}) → V' :=
        Sum.elim inl inr
      have hbij : Function.Bijective eV := by
        constructor
        · rintro (u₁ | x₁) (u₂ | x₂) heq
          · exact congrArg Sum.inl (h.inl_inj (by exact heq))
          · exact (h.disj u₁ x₂ (by exact heq)).elim
          · exact (h.disj u₂ x₁ (by exact heq.symm)).elim
          · exact congrArg Sum.inr (h.inr_inj (by exact heq))
        · intro z
          rcases h.cover z with ⟨u, rfl⟩ | ⟨x, rfl⟩
          · exact ⟨Sum.inl u, rfl⟩
          · exact ⟨Sum.inr x, rfl⟩
      rw [← Fintype.card_of_bijective hbij, Fintype.card_sum]
    have hV_ext : Fintype.card {u : V // u ≠ t} + 1 = Fintype.card V := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
      wr_omega
    have hVt_split : Fintype.card {ℓ : Vt // Tt.degree ℓ ≤ 1} +
        Fintype.card {x : Vt // 2 ≤ Tt.degree x} = Fintype.card Vt := by
      have hcomp : Fintype.card {x : Vt // 2 ≤ Tt.degree x} =
          Fintype.card {ℓ : Vt // ¬ (Tt.degree ℓ ≤ 1)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by wr_omega)
      rw [hcomp, Nat.add_comm, Fintype.card_subtype_compl]
      exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
    have hL_eq_deg : Fintype.card {ℓ : Vt // Tt.degree ℓ ≤ 1} = T.degree t := by
      rw [Fintype.card_congr φ]
      have : Fintype.card {u : V // T.Adj t u} = (T.neighborFinset t).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => (SimpleGraph.mem_neighborFinset ..).symm)
      rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    have hleaf_no_adj : ∀ a b : Vt, Tt.Adj a b → Tt.degree a ≤ 1 → 2 ≤ Tt.degree b := by
      intro a b hab ha
      obtain ⟨v, hav, hv⟩ := h.leaf_nbr_int a ha
      have hba : b = v := by
        by_contra hne
        have hsub : ({b, v} : Finset Vt) ⊆ Tt.neighborFinset a := by
          intro z hz; rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hab
          · rw [Finset.mem_singleton.mp hz']; exact hav
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hle; wr_omega
      exact hba ▸ hv
    let mapT : Sym2 V → Sym2 V' := fun e =>
      e.map fun u => if hu : u ≠ t then inl ⟨u, hu⟩ else inr x0
    let mapTt : Sym2 Vt → Sym2 V' := fun e =>
      e.map fun x => if hx : 2 ≤ Tt.degree x then inr ⟨x, hx⟩
        else inl ⟨(φ ⟨x, by wr_omega⟩).1, (φ ⟨x, by wr_omega⟩).2.ne.symm⟩
    have hE_bij :
        Fintype.card {e : Sym2 V // e ∈ T.edgeFinset ∧ t ∉ e} +
        Fintype.card {e : Sym2 Vt // e ∈ Tt.edgeFinset} =
        Fintype.card {e' : Sym2 V' // e' ∈ T'.edgeFinset} := by
      let f : ({e : Sym2 V // e ∈ T.edgeFinset ∧ t ∉ e} ⊕ {e : Sym2 Vt // e ∈ Tt.edgeFinset}) →
          {e' : Sym2 V' // e' ∈ T'.edgeFinset} :=
        Sum.elim
          (fun ⟨e, he, hnt⟩ => ⟨mapT e, by
            induction e using Sym2.ind with
            | _ a b =>
              have ha : a ≠ t := fun h0 => hnt (h0 ▸ Sym2.mem_mk_left a b)
              have hb : b ≠ t := fun h0 => hnt (h0 ▸ Sym2.mem_mk_right a b)
              have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
              change s(if hu : a ≠ t then inl ⟨a, hu⟩ else inr x0,
                       if hu : b ≠ t then inl ⟨b, hu⟩ else inr x0) ∈ T'.edgeFinset
              rw [dite_eq_left ha, dite_eq_left hb, SimpleGraph.mem_edgeFinset]
              exact (h.adj_ext ⟨a, ha⟩ ⟨b, hb⟩).mpr hab⟩)
          (fun ⟨e, he⟩ => ⟨mapTt e, by
            induction e using Sym2.ind with
            | _ a b =>
              have hab : Tt.Adj a b := SimpleGraph.mem_edgeFinset.mp he
              change s(if hx : 2 ≤ Tt.degree a then inr ⟨a, hx⟩ else inl ⟨(φ ⟨a, by wr_omega⟩).1, (φ ⟨a, by wr_omega⟩).2.ne.symm⟩,
                       if hx : 2 ≤ Tt.degree b then inr ⟨b, hx⟩ else inl ⟨(φ ⟨b, by wr_omega⟩).1, (φ ⟨b, by wr_omega⟩).2.ne.symm⟩) ∈ T'.edgeFinset
              rw [SimpleGraph.mem_edgeFinset]
              by_cases ha : 2 ≤ Tt.degree a <;> by_cases hb : 2 ≤ Tt.degree b
              · rw [dite_eq_left ha, dite_eq_left hb]; exact (h.adj_int ⟨a, ha⟩ ⟨b, hb⟩).mpr hab
              · have hbl : Tt.degree b ≤ 1 := by wr_omega
                rw [dite_eq_left ha, dite_eq_right hb]
                refine ((h.adj_cross ⟨(φ ⟨b, hbl⟩).1, (φ ⟨b, hbl⟩).2.ne.symm⟩ ⟨a, ha⟩).mpr
                  ⟨(φ ⟨b, hbl⟩).2, ?_⟩).symm
                have heq : φ.symm ⟨(φ ⟨b, hbl⟩).1, (φ ⟨b, hbl⟩).2⟩ = ⟨b, hbl⟩ := φ.symm_apply_apply _
                rw [heq]; exact hab.symm
              · have hal : Tt.degree a ≤ 1 := by wr_omega
                rw [dite_eq_right ha, dite_eq_left hb]
                refine (h.adj_cross ⟨(φ ⟨a, hal⟩).1, (φ ⟨a, hal⟩).2.ne.symm⟩ ⟨b, hb⟩).mpr
                  ⟨(φ ⟨a, hal⟩).2, ?_⟩
                have heq : φ.symm ⟨(φ ⟨a, hal⟩).1, (φ ⟨a, hal⟩).2⟩ = ⟨a, hal⟩ := φ.symm_apply_apply _
                rw [heq]; exact hab
              · exact (hb (hleaf_no_adj a b hab (by wr_omega))).elim⟩)
      have hf_bij : Function.Bijective f := by
        constructor
        · rintro (⟨e₁, he₁, hnt₁⟩ | ⟨e₁, he₁⟩) (⟨e₂, he₂, hnt₂⟩ | ⟨e₂, he₂⟩) heq
          · apply congrArg Sum.inl; apply Subtype.ext
            have hval : mapT e₁ = mapT e₂ := congrArg Subtype.val heq
            induction e₁ using Sym2.ind with
            | _ a₁ b₁ =>
              induction e₂ using Sym2.ind with
              | _ a₂ b₂ =>
                have ha₁ : a₁ ≠ t := fun h0 => hnt₁ (h0 ▸ Sym2.mem_mk_left _ _)
                have hb₁ : b₁ ≠ t := fun h0 => hnt₁ (h0 ▸ Sym2.mem_mk_right _ _)
                have ha₂ : a₂ ≠ t := fun h0 => hnt₂ (h0 ▸ Sym2.mem_mk_left _ _)
                have hb₂ : b₂ ≠ t := fun h0 => hnt₂ (h0 ▸ Sym2.mem_mk_right _ _)
                change s(if hu : a₁ ≠ t then inl ⟨a₁, hu⟩ else inr x0,
                         if hu : b₁ ≠ t then inl ⟨b₁, hu⟩ else inr x0) =
                       s(if hu : a₂ ≠ t then inl ⟨a₂, hu⟩ else inr x0,
                         if hu : b₂ ≠ t then inl ⟨b₂, hu⟩ else inr x0) at hval
                rw [dite_eq_left ha₁, dite_eq_left hb₁, dite_eq_left ha₂, dite_eq_left hb₂, Sym2.eq_iff] at hval
                rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · change s(a₁, b₁) = s(a₂, b₂)
                  have h1' : a₁ = a₂ := congrArg Subtype.val (h.inl_inj h1)
                  have h2' : b₁ = b₂ := congrArg Subtype.val (h.inl_inj h2)
                  rw [h1', h2']
                · change s(a₁, b₁) = s(a₂, b₂)
                  have h1' : a₁ = b₂ := congrArg Subtype.val (h.inl_inj h1)
                  have h2' : b₁ = a₂ := congrArg Subtype.val (h.inl_inj h2)
                  rw [h1', h2', Sym2.eq_swap]
          · exfalso
            have hval : mapT e₁ = mapTt e₂ := congrArg Subtype.val heq
            induction e₁ using Sym2.ind with
            | _ a₁ b₁ =>
              induction e₂ using Sym2.ind with
              | _ a₂ b₂ =>
                have ha₁ : a₁ ≠ t := fun h0 => hnt₁ (h0 ▸ Sym2.mem_mk_left _ _)
                have hb₁ : b₁ ≠ t := fun h0 => hnt₁ (h0 ▸ Sym2.mem_mk_right _ _)
                have hab₂ : Tt.Adj a₂ b₂ := SimpleGraph.mem_edgeFinset.mp he₂
                change s(if hu : a₁ ≠ t then inl ⟨a₁, hu⟩ else inr x0,
                         if hu : b₁ ≠ t then inl ⟨b₁, hu⟩ else inr x0) =
                       s(if hx : 2 ≤ Tt.degree a₂ then inr ⟨a₂, hx⟩ else inl ⟨(φ ⟨a₂, by wr_omega⟩).1, (φ ⟨a₂, by wr_omega⟩).2.ne.symm⟩,
                         if hx : 2 ≤ Tt.degree b₂ then inr ⟨b₂, hx⟩ else inl ⟨(φ ⟨b₂, by wr_omega⟩).1, (φ ⟨b₂, by wr_omega⟩).2.ne.symm⟩) at hval
                rw [dite_eq_left ha₁, dite_eq_left hb₁] at hval
                by_cases ha₂ : 2 ≤ Tt.degree a₂
                · rw [dite_eq_left ha₂] at hval
                  have hm : inr ⟨a₂, ha₂⟩ ∈ s(inl ⟨a₁, ha₁⟩, inl ⟨b₁, hb₁⟩) := by
                    rw [hval]; exact Sym2.mem_mk_left _ _
                  rcases Sym2.mem_iff.mp hm with h1 | h1
                  · exact h.disj _ _ h1.symm
                  · exact h.disj _ _ h1.symm
                · have hb₂ : 2 ≤ Tt.degree b₂ := hleaf_no_adj a₂ b₂ hab₂ (by wr_omega)
                  rw [dite_eq_right ha₂, dite_eq_left hb₂] at hval
                  have hm : inr ⟨b₂, hb₂⟩ ∈ s(inl ⟨a₁, ha₁⟩, inl ⟨b₁, hb₁⟩) := by
                    rw [hval]; exact Sym2.mem_mk_right _ _
                  rcases Sym2.mem_iff.mp hm with h1 | h1
                  · exact h.disj _ _ h1.symm
                  · exact h.disj _ _ h1.symm
          · exfalso
            have hval : mapT e₂ = mapTt e₁ := (congrArg Subtype.val heq).symm
            induction e₂ using Sym2.ind with
            | _ a₁ b₁ =>
              induction e₁ using Sym2.ind with
              | _ a₂ b₂ =>
                have ha₁ : a₁ ≠ t := fun h0 => hnt₂ (h0 ▸ Sym2.mem_mk_left _ _)
                have hb₁ : b₁ ≠ t := fun h0 => hnt₂ (h0 ▸ Sym2.mem_mk_right _ _)
                have hab₂ : Tt.Adj a₂ b₂ := SimpleGraph.mem_edgeFinset.mp he₁
                change s(if hu : a₁ ≠ t then inl ⟨a₁, hu⟩ else inr x0,
                         if hu : b₁ ≠ t then inl ⟨b₁, hu⟩ else inr x0) =
                       s(if hx : 2 ≤ Tt.degree a₂ then inr ⟨a₂, hx⟩ else inl ⟨(φ ⟨a₂, by wr_omega⟩).1, (φ ⟨a₂, by wr_omega⟩).2.ne.symm⟩,
                         if hx : 2 ≤ Tt.degree b₂ then inr ⟨b₂, hx⟩ else inl ⟨(φ ⟨b₂, by wr_omega⟩).1, (φ ⟨b₂, by wr_omega⟩).2.ne.symm⟩) at hval
                rw [dite_eq_left ha₁, dite_eq_left hb₁] at hval
                by_cases ha₂ : 2 ≤ Tt.degree a₂
                · rw [dite_eq_left ha₂] at hval
                  have hm : inr ⟨a₂, ha₂⟩ ∈ s(inl ⟨a₁, ha₁⟩, inl ⟨b₁, hb₁⟩) := by
                    rw [hval]; exact Sym2.mem_mk_left _ _
                  rcases Sym2.mem_iff.mp hm with h1 | h1
                  · exact h.disj _ _ h1.symm
                  · exact h.disj _ _ h1.symm
                · have hb₂ : 2 ≤ Tt.degree b₂ := hleaf_no_adj a₂ b₂ hab₂ (by wr_omega)
                  rw [dite_eq_right ha₂, dite_eq_left hb₂] at hval
                  have hm : inr ⟨b₂, hb₂⟩ ∈ s(inl ⟨a₁, ha₁⟩, inl ⟨b₁, hb₁⟩) := by
                    rw [hval]; exact Sym2.mem_mk_right _ _
                  rcases Sym2.mem_iff.mp hm with h1 | h1
                  · exact h.disj _ _ h1.symm
                  · exact h.disj _ _ h1.symm
          · apply congrArg Sum.inr; apply Subtype.ext
            have hval : mapTt e₁ = mapTt e₂ := congrArg Subtype.val heq
            have hmap_inj : Function.Injective (fun x : Vt =>
                if hx : 2 ≤ Tt.degree x then inr ⟨x, hx⟩
                else inl ⟨(φ ⟨x, by wr_omega⟩).1, (φ ⟨x, by wr_omega⟩).2.ne.symm⟩) := by
              intro x₁ x₂ hx
              dsimp only at hx
              by_cases h1 : 2 ≤ Tt.degree x₁ <;> by_cases h2 : 2 ≤ Tt.degree x₂
              · rw [dite_eq_left h1, dite_eq_left h2] at hx; exact congrArg Subtype.val (h.inr_inj hx)
              · rw [dite_eq_left h1, dite_eq_right h2] at hx; exact (h.disj _ _ hx.symm).elim
              · rw [dite_eq_right h1, dite_eq_left h2] at hx; exact (h.disj _ _ hx).elim
              · rw [dite_eq_right h1, dite_eq_right h2] at hx
                have hu := congrArg Subtype.val (h.inl_inj hx)
                have hφ : φ ⟨x₁, by wr_omega⟩ = φ ⟨x₂, by wr_omega⟩ := Subtype.ext hu
                exact congrArg Subtype.val (φ.injective hφ)
            exact Sym2.map.injective hmap_inj hval
        · rintro ⟨e', he'⟩
          induction e' using Sym2.ind with
          | _ z₁ z₂ =>
            have hz12 : T'.Adj z₁ z₂ := SimpleGraph.mem_edgeFinset.mp he'
            rcases h.cover z₁ with ⟨u₁, rfl⟩ | ⟨x₁, rfl⟩ <;>
            rcases h.cover z₂ with ⟨u₂, rfl⟩ | ⟨x₂, rfl⟩
            · have hu12 : T.Adj u₁.1 u₂.1 := (h.adj_ext u₁ u₂).mp hz12
              refine ⟨Sum.inl ⟨s(u₁.1, u₂.1), SimpleGraph.mem_edgeFinset.mpr hu12, fun hm => ?_⟩, ?_⟩
              · rcases Sym2.mem_iff.mp hm with h1 | h1
                · exact u₁.2 h1.symm
                · exact u₂.2 h1.symm
              · apply Subtype.ext
                change s(if hu : u₁.1 ≠ t then inl ⟨u₁.1, hu⟩ else inr x0,
                         if hu : u₂.1 ≠ t then inl ⟨u₂.1, hu⟩ else inr x0) = _
                rw [dite_eq_left u₁.2, dite_eq_left u₂.2]
            · obtain ⟨hu₁, hadj⟩ := (h.adj_cross u₁ x₂).mp hz12
              let ℓ₁ := φ.symm ⟨u₁.1, hu₁⟩
              have hnot1 : ¬ 2 ≤ Tt.degree ℓ₁.1 := by have := ℓ₁.2; wr_omega
              refine ⟨Sum.inr ⟨s(ℓ₁.1, x₂.1), SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
              apply Subtype.ext
              change s(if hx : 2 ≤ Tt.degree ℓ₁.1 then inr ⟨ℓ₁.1, hx⟩ else inl ⟨(φ ⟨ℓ₁.1, by wr_omega⟩).1, (φ ⟨ℓ₁.1, by wr_omega⟩).2.ne.symm⟩,
                       if hx : 2 ≤ Tt.degree x₂.1 then inr ⟨x₂.1, hx⟩ else inl ⟨(φ ⟨x₂.1, by wr_omega⟩).1, (φ ⟨x₂.1, by wr_omega⟩).2.ne.symm⟩) = _
              rw [dite_eq_right hnot1, dite_eq_left x₂.2]
              have hφ1 : (φ ⟨ℓ₁.1, by wr_omega⟩).1 = u₁.1 :=
                congrArg Subtype.val (φ.apply_symm_apply ⟨u₁.1, hu₁⟩)
              congr 1; exact congrArg inl (Subtype.ext hφ1)
            · obtain ⟨hu₂, hadj⟩ := (h.adj_cross u₂ x₁).mp hz12.symm
              let ℓ₂ := φ.symm ⟨u₂.1, hu₂⟩
              have hnot2 : ¬ 2 ≤ Tt.degree ℓ₂.1 := by have := ℓ₂.2; wr_omega
              refine ⟨Sum.inr ⟨s(x₁.1, ℓ₂.1), SimpleGraph.mem_edgeFinset.mpr hadj.symm⟩, ?_⟩
              apply Subtype.ext
              change s(if hx : 2 ≤ Tt.degree x₁.1 then inr ⟨x₁.1, hx⟩ else inl ⟨(φ ⟨x₁.1, by wr_omega⟩).1, (φ ⟨x₁.1, by wr_omega⟩).2.ne.symm⟩,
                       if hx : 2 ≤ Tt.degree ℓ₂.1 then inr ⟨ℓ₂.1, hx⟩ else inl ⟨(φ ⟨ℓ₂.1, by wr_omega⟩).1, (φ ⟨ℓ₂.1, by wr_omega⟩).2.ne.symm⟩) = _
              rw [dite_eq_left x₁.2, dite_eq_right hnot2]
              have hφ2 : (φ ⟨ℓ₂.1, by wr_omega⟩).1 = u₂.1 :=
                congrArg Subtype.val (φ.apply_symm_apply ⟨u₂.1, hu₂⟩)
              congr 1; exact congrArg inl (Subtype.ext hφ2)
            · have hx12 : Tt.Adj x₁.1 x₂.1 := (h.adj_int x₁ x₂).mp hz12
              refine ⟨Sum.inr ⟨s(x₁.1, x₂.1), SimpleGraph.mem_edgeFinset.mpr hx12⟩, ?_⟩
              apply Subtype.ext
              change s(if hx : 2 ≤ Tt.degree x₁.1 then inr ⟨x₁.1, hx⟩ else inl ⟨(φ ⟨x₁.1, by wr_omega⟩).1, (φ ⟨x₁.1, by wr_omega⟩).2.ne.symm⟩,
                       if hx : 2 ≤ Tt.degree x₂.1 then inr ⟨x₂.1, hx⟩ else inl ⟨(φ ⟨x₂.1, by wr_omega⟩).1, (φ ⟨x₂.1, by wr_omega⟩).2.ne.symm⟩) = _
              rw [dite_eq_left x₁.2, dite_eq_left x₂.2]
      rw [← Fintype.card_of_bijective hf_bij, Fintype.card_sum]
    have hE_T_split : Fintype.card {e : Sym2 V // e ∈ T.edgeFinset ∧ t ∉ e} + T.degree t =
        T.edgeFinset.card := by
      have h1 : Fintype.card {e : Sym2 V // e ∈ T.edgeFinset ∧ t ∉ e} =
          (T.edgeFinset.filter fun e => t ∉ e).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp [Finset.mem_filter])
      have h2 : (T.edgeFinset.filter fun e => t ∈ e).card = T.degree t := by
        have heq : T.edgeFinset.filter (fun e => t ∈ e) = T.incidenceFinset t := by
          ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset, SimpleGraph.incidenceSet]
        rw [heq, SimpleGraph.card_incidenceFinset_eq_degree]
      rw [h1, ← h2]
      have hpart := Finset.card_filter_add_card_filter_not (s := T.edgeFinset) (p := fun e => t ∈ e)
      wr_omega
    have hcard_T := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    have hcard_Tt := (SimpleGraph.isTree_iff_connected_and_card.mp hTt).2
    have hCT : T.edgeFinset.card + 1 = Fintype.card V := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hcard_T
    have hCTt : Tt.edgeFinset.card + 1 = Fintype.card Vt := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hcard_Tt
    have hE_Tt : Fintype.card {e : Sym2 Vt // e ∈ Tt.edgeFinset} = Tt.edgeFinset.card :=
      Fintype.card_coe _
    have hE_T' : Fintype.card {e' : Sym2 V' // e' ∈ T'.edgeFinset} = T'.edgeFinset.card :=
      Fintype.card_coe _
    rw [hE_Tt, hE_T'] at hE_bij
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    change T'.edgeFinset.card + 1 = Fintype.card V'
    wr_omega

/-- Lifting a walk in `T'` avoiding an edge to a walk in `T` (projecting all `inr x` to `t`). -/
noncomputable def projT (_h : IsReplacedGraph T Tt T' t inl inr φ) : V' → V :=
  fun z => if hu : ∃ u, inl u = z then hu.choose.1 else t

lemma projT_inl (h : IsReplacedGraph T Tt T' t inl inr φ) (u : {u : V // u ≠ t}) :
    h.projT (inl u) = u.1 := by
  classical
  have hex : ∃ u', inl u' = inl u := ⟨u, rfl⟩
  dsimp only [projT]; rw [dite_eq_left hex]
  exact congrArg Subtype.val (h.inl_inj hex.choose_spec)

lemma projT_inr (h : IsReplacedGraph T Tt T' t inl inr φ) (x : {x : Vt // 2 ≤ Tt.degree x}) :
    h.projT (inr x) = t := by
  classical
  have hno : ¬ ∃ u, inl u = inr x := by rintro ⟨u, hu⟩; exact h.disj u x hu
  dsimp only [projT]; rw [dite_eq_right hno]

lemma projT_adj (h : IsReplacedGraph T Tt T' t inl inr φ) {z₁ z₂ : V'} (hz : T'.Adj z₁ z₂) :
    h.projT z₁ = h.projT z₂ ∨ T.Adj (h.projT z₁) (h.projT z₂) := by
  rcases h.cover z₁ with ⟨u₁, rfl⟩ | ⟨x₁, rfl⟩ <;>
  rcases h.cover z₂ with ⟨u₂, rfl⟩ | ⟨x₂, rfl⟩
  · rw [h.projT_inl, h.projT_inl]; exact Or.inr ((h.adj_ext u₁ u₂).mp hz)
  · rw [h.projT_inl, h.projT_inr]; exact Or.inr ((h.adj_cross u₁ x₂).mp hz).1.symm
  · rw [h.projT_inr, h.projT_inl]; exact Or.inr ((h.adj_cross u₂ x₁).mp hz.symm).1
  · rw [h.projT_inr, h.projT_inr]; exact Or.inl rfl

lemma walk_projT_avoid (h : IsReplacedGraph T Tt T' t inl inr φ) {a b : V} (ha : a ≠ t) (hb : b ≠ t)
    {z₁ z₂ : V'} (p : T'.Walk z₁ z₂)
    (havoid : ∀ e ∈ p.edges, e ≠ s(inl ⟨a, ha⟩, inl ⟨b, hb⟩)) :
    ∃ q : T.Walk (h.projT z₁) (h.projT z₂), ∀ e ∈ q.edges, e ≠ s(a, b) := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, fun _ hm => (List.not_mem_nil hm).elim⟩
  | @cons z₁ z₂ z₃ hz12 p' ih =>
    obtain ⟨q', hq'⟩ := ih (fun e he => havoid e (List.mem_cons_of_mem _ he))
    have hne_e : s(z₁, z₂) ≠ s(inl ⟨a, ha⟩, inl ⟨b, hb⟩) := havoid _ (List.mem_cons_self ..)
    rcases h.projT_adj hz12 with heq | hadj
    · exact ⟨q'.copy heq.symm rfl, fun e he => hq' e (by rwa [SimpleGraph.Walk.edges_copy] at he)⟩
    · refine ⟨SimpleGraph.Walk.cons hadj q', fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · intro hEq
        have hpair : (h.projT z₁ = a ∧ h.projT z₂ = b) ∨ (h.projT z₁ = b ∧ h.projT z₂ = a) :=
          Sym2.eq_iff.mp hEq
        have hlift : ∀ z (u : {u : V // u ≠ t}), h.projT z = u.1 → z = inl u := by
          intro z u hpu
          rcases h.cover z with ⟨u', rfl⟩ | ⟨x, rfl⟩
          · rw [h.projT_inl] at hpu; exact congrArg inl (Subtype.ext hpu)
          · rw [h.projT_inr] at hpu; exact (u.2 hpu.symm).elim
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_e (by rw [hlift z₁ ⟨a, ha⟩ h1, hlift z₂ ⟨b, hb⟩ h2])
        · exact hne_e (by rw [hlift z₁ ⟨b, hb⟩ h1, hlift z₂ ⟨a, ha⟩ h2, Sym2.eq_swap])
      · exact hq' e he'

/-- External-edge branch preservation: for any edge `a ~ b` of `T` with `a ≠ t, b ≠ t`, an
external node `u ≠ t` lies in `treeBranch T' (inl a) (inl b)` iff `u ∈ treeBranch T a b`. -/
theorem mem_treeBranch_ext (hT : T.IsTree) (hT' : T'.IsTree)
    (h : IsReplacedGraph T Tt T' t inl inr φ)
    {a b : {u : V // u ≠ t}} (hab : T.Adj a.1 b.1) (u : {u : V // u ≠ t}) :
    inl u ∈ treeBranch T' (inl a) (inl b) ↔ u.1 ∈ treeBranch T a.1 b.1 := by
  have hab' : T'.Adj (inl a) (inl b) := (h.adj_ext a b).mpr hab
  have hfwd : ∀ (a₀ b₀ : {u : V // u ≠ t}) (h0 : T.Adj a₀.1 b₀.1),
      inl u ∈ treeBranch T' (inl a₀) (inl b₀) → u.1 ∈ treeBranch T a₀.1 b₀.1 := by
    intro a₀ b₀ h0 hmem
    obtain ⟨p, hp⟩ := exists_walk_avoid_of_mem_treeBranch hT' ((h.adj_ext a₀ b₀).mpr h0) hmem
    obtain ⟨q, hq⟩ := h.walk_projT_avoid a₀.2 b₀.2 p hp
    exact mem_treeBranch_of_walk_avoid hT h0 (q.copy (h.projT_inl b₀) (h.projT_inl u))
      (adj_mem_treeBranch hT h0) (fun e he => hq e (by rwa [SimpleGraph.Walk.edges_copy] at he))
  constructor
  · exact hfwd a b hab
  · intro hmem
    by_contra hnot
    have hother : inl u ∈ treeBranch T' (inl b) (inl a) :=
      (mem_treeBranch_or_symm hT' hab' (inl u)).resolve_left hnot
    exact notMem_treeBranch_symm hmem (hfwd b a hab.symm hother)

/-- Rewired-edge branch preservation: for a neighbor `u` of `t` in `T` and the unique internal
neighbor `v` of `φ.symm ⟨u, hu⟩` in `T_t`, an external node `w ≠ t` lies in
`treeBranch T' (inr v) (inl u)` iff `w ∈ treeBranch T t u`. -/
theorem mem_treeBranch_rewire (hT : T.IsTree) (hT' : T'.IsTree)
    (h : IsReplacedGraph T Tt T' t inl inr φ)
    {u : {u : V // u ≠ t}} (hu : T.Adj t u.1)
    {v : {x : Vt // 2 ≤ Tt.degree x}} (huv : Tt.Adj (φ.symm ⟨u.1, hu⟩).1 v.1)
    (w : {w : V // w ≠ t}) :
    inl w ∈ treeBranch T' (inr v) (inl u) ↔ w.1 ∈ treeBranch T t u.1 := by
  have hadj' : T'.Adj (inr v) (inl u) := ((h.adj_cross u v).mpr ⟨hu, huv⟩).symm
  have hproj_avoid : ∀ {z₁ z₂ : V'} (p : T'.Walk z₁ z₂),
      (∀ e ∈ p.edges, e ≠ s(inr v, inl u)) →
      ∃ q : T.Walk (h.projT z₁) (h.projT z₂), ∀ e ∈ q.edges, e ≠ s(t, u.1) := by
    intro z₁ z₂ p hp
    induction p with
    | nil => exact ⟨SimpleGraph.Walk.nil, fun _ hm => (List.not_mem_nil hm).elim⟩
    | @cons z₁ z₂ z₃ hz12 p' ih =>
      obtain ⟨q', hq'⟩ := ih (fun e he => hp e (List.mem_cons_of_mem _ he))
      have hne_e : s(z₁, z₂) ≠ s(inr v, inl u) := hp _ (List.mem_cons_self ..)
      rcases h.projT_adj hz12 with heq | hadj
      · exact ⟨q'.copy heq.symm rfl, fun e he => hq' e (by rwa [SimpleGraph.Walk.edges_copy] at he)⟩
      · refine ⟨SimpleGraph.Walk.cons hadj q', fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · intro hEq
          have hlift_u : ∀ z, h.projT z = u.1 → z = inl u := by
            intro z hpz
            rcases h.cover z with ⟨u', rfl⟩ | ⟨x, rfl⟩
            · rw [h.projT_inl] at hpz; exact congrArg inl (Subtype.ext hpz)
            · rw [h.projT_inr] at hpz; exact (u.2 hpz.symm).elim
          have hlift_t : ∀ z, h.projT z = t → ∃ x, z = inr x := by
            intro z hpz
            rcases h.cover z with ⟨u', rfl⟩ | ⟨x, rfl⟩
            · rw [h.projT_inl] at hpz; exact (u'.2 hpz).elim
            · exact ⟨x, rfl⟩
          have hv_uniq : ∀ x : {x : Vt // 2 ≤ Tt.degree x}, T'.Adj (inl u) (inr x) → x = v := by
            intro x hux
            obtain ⟨hu', hadj_x⟩ := (h.adj_cross u x).mp hux
            have hdeg1 := (φ.symm ⟨u.1, hu⟩).2
            apply Subtype.ext
            by_contra hne
            have hsub : ({x.1, v.1} : Finset Vt) ⊆ Tt.neighborFinset (φ.symm ⟨u.1, hu⟩).1 := by
              intro y hy; rw [SimpleGraph.mem_neighborFinset]
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hadj_x
              · rw [Finset.mem_singleton.mp hy']; exact huv
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hle; wr_omega
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain ⟨x, rfl⟩ := hlift_t z₁ h1
            have hz2 := hlift_u z₂ h2; subst hz2
            have hxv := hv_uniq x hz12.symm; subst hxv
            exact hne_e rfl
          · obtain ⟨x, rfl⟩ := hlift_t z₂ h2
            have hz1 := hlift_u z₁ h1; subst hz1
            have hxv := hv_uniq x hz12; subst hxv
            exact hne_e Sym2.eq_swap
        · exact hq' e he'
  constructor
  · intro hmem
    obtain ⟨p, hp⟩ := exists_walk_avoid_of_mem_treeBranch hT' hadj' hmem
    obtain ⟨q, hq⟩ := hproj_avoid p hp
    exact mem_treeBranch_of_walk_avoid hT hu (q.copy (h.projT_inl u) (h.projT_inl w))
      (adj_mem_treeBranch hT hu) (fun e he => hq e (by rwa [SimpleGraph.Walk.edges_copy] at he))
  · intro hmem
    by_contra hnot
    have hother : inl w ∈ treeBranch T' (inl u) (inr v) :=
      (mem_treeBranch_or_symm hT' hadj' (inl w)).resolve_left hnot
    obtain ⟨p, hp⟩ := exists_walk_avoid_of_mem_treeBranch hT' hadj'.symm hother
    obtain ⟨q, hq⟩ := hproj_avoid p (fun e he => by
      have h1 := hp e he; intro h2; exact h1 (h2.trans Sym2.eq_swap))
    exact notMem_treeBranch_symm hmem (mem_treeBranch_of_walk_avoid hT hu.symm
      (q.copy (h.projT_inr v) (h.projT_inl w)) (adj_mem_treeBranch hT hu.symm)
      (fun e he => by
        have h1 := hq e (by rwa [SimpleGraph.Walk.edges_copy] at he)
        intro h2; exact h1 (h2.trans Sym2.eq_swap)))

/-- Internal-edge branch correspondence: for an internal edge `x ~ y` of `T_t`, an external node
`w ≠ t` lies in `treeBranch T' (inr x) (inr y)` iff the unique neighbor `u ∈ N_T(t)` separating `w`
from `t` in `T` has `φ.symm ⟨u, hu⟩ ∈ treeBranch Tt x y`. -/
theorem mem_treeBranch_int (hT : T.IsTree) (hTt : Tt.IsTree) (hT' : T'.IsTree)
    (h : IsReplacedGraph T Tt T' t inl inr φ)
    {x y : {x : Vt // 2 ≤ Tt.degree x}} (hxy : Tt.Adj x.1 y.1)
    {u : {u : V // u ≠ t}} (hu : T.Adj t u.1)
    {w : {w : V // w ≠ t}} (hw : w.1 ∈ treeBranch T t u.1) :
    inl w ∈ treeBranch T' (inr x) (inr y) ↔ (φ.symm ⟨u.1, hu⟩).1 ∈ treeBranch Tt x.1 y.1 := by
  have hxy' : T'.Adj (inr x) (inr y) := (h.adj_int x y).mpr hxy
  -- First reduce `inl w` to `inl u`: `w ∈ treeBranch T t u` means the path `u ↝ w` in `T` avoids `t`,
  -- so its `inl`-lift in `T'` uses only `inl`-nodes and never crosses `(inr x, inr y)`!
  have hwu_same : inl w ∈ treeBranch T' (inr x) (inr y) ↔ inl u ∈ treeBranch T' (inr x) (inr y) := by
    obtain ⟨p, hp⟩ := exists_walk_avoid_of_mem_treeBranch hT hu hw
    -- `p` is a walk `u ↝ w` avoiding `(t, u)`, hence avoiding `t` (since `T` is a tree and `u ~ t`)!
    have hnot_t : t ∉ p.support := by
      intro hm
      have ht_in : t ∈ treeBranch T t u.1 := by
        let htake := p.takeUntil t hm
        have htake_av : ∀ e ∈ htake.edges, e ≠ s(t, u.1) := fun e he =>
          hp e (SimpleGraph.Walk.edges_takeUntil_subset_edges p hm he)
        exact mem_treeBranch_of_walk_avoid hT hu htake (adj_mem_treeBranch hT hu) htake_av
      exact notMem_treeBranch_symm ht_in (adj_mem_treeBranch hT hu.symm)
    have hwalk : ∀ {a b : V} (ha : a ≠ t) (hb : b ≠ t) (r : T.Walk a b),
        t ∉ r.support → ∃ q : T'.Walk (inl ⟨a, ha⟩) (inl ⟨b, hb⟩), ∀ e ∈ q.edges, e ≠ s(inr x, inr y) := by
      intro a b ha hb r hr
      induction r with
      | nil => exact ⟨SimpleGraph.Walk.nil, fun _ hm => (List.not_mem_nil hm).elim⟩
      | @cons a1 a2 a3 h12 r' ih =>
        have ha2 : a2 ≠ t := fun h0 => hr (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (h0 ▸ SimpleGraph.Walk.start_mem_support r'))
        have hr' : t ∉ r'.support := fun hm => hr (List.mem_cons_of_mem _ hm)
        obtain ⟨q', hq'⟩ := ih ha2 hb hr'
        refine ⟨SimpleGraph.Walk.cons ((h.adj_ext ⟨a1, ha⟩ ⟨a2, ha2⟩).mpr h12) q', fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h.disj _ _ h1
          · exact h.disj _ _ h1
        · exact hq' e he'
    obtain ⟨q, hq⟩ := hwalk u.2 w.2 p hnot_t
    constructor
    · intro h1
      obtain ⟨r, hr⟩ := exists_walk_avoid_of_mem_treeBranch hT' hxy' h1
      refine mem_treeBranch_of_walk_avoid hT' hxy' (r.append q.reverse) (adj_mem_treeBranch hT' hxy') fun e he => ?_
      rcases List.mem_append.mp (SimpleGraph.Walk.edges_append r q.reverse ▸ he) with he1 | he2
      · exact hr e he1
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he2; exact hq e he2
    · intro h1
      obtain ⟨r, hr⟩ := exists_walk_avoid_of_mem_treeBranch hT' hxy' h1
      refine mem_treeBranch_of_walk_avoid hT' hxy' (r.append q) (adj_mem_treeBranch hT' hxy') fun e he => ?_
      rcases List.mem_append.mp (SimpleGraph.Walk.edges_append r q ▸ he) with he1 | he2
      · exact hr e he1
      · exact hq e he2
  rw [hwu_same]
  let ℓ := φ.symm ⟨u.1, hu⟩
  obtain ⟨v_val, hℓv, hv_deg⟩ := h.leaf_nbr_int ℓ.1 ℓ.2
  let v : {z : Vt // 2 ≤ Tt.degree z} := ⟨v_val, hv_deg⟩
  have huv' : T'.Adj (inl u) (inr v) := (h.adj_cross u v).mpr ⟨hu, hℓv⟩
  have huv_ne : s(inl u, inr v) ≠ s(inr x, inr y) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h.disj _ _ h1
    · exact h.disj _ _ h1
  have hℓv_ne : s(ℓ.1, v.1) ≠ s(x.1, y.1) := by
    intro hEq
    have hℓ_deg := ℓ.2
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := x.2; rw [← h1] at this; wr_omega
    · have := y.2; rw [← h1] at this; wr_omega
  have hu_iff_v' : inl u ∈ treeBranch T' (inr x) (inr y) ↔ inr v ∈ treeBranch T' (inr x) (inr y) := by
    constructor
    · intro h1
      obtain ⟨r, hr⟩ := exists_walk_avoid_of_mem_treeBranch hT' hxy' h1
      refine mem_treeBranch_of_walk_avoid hT' hxy' (r.append (SimpleGraph.Walk.cons huv' .nil))
        (adj_mem_treeBranch hT' hxy') fun e he => ?_
      rcases List.mem_append.mp (SimpleGraph.Walk.edges_append .. ▸ he) with he1 | he2
      · exact hr e he1
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he2
        exact he2 ▸ huv_ne
    · intro h1
      obtain ⟨r, hr⟩ := exists_walk_avoid_of_mem_treeBranch hT' hxy' h1
      refine mem_treeBranch_of_walk_avoid hT' hxy' (r.append (SimpleGraph.Walk.cons huv'.symm .nil))
        (adj_mem_treeBranch hT' hxy') fun e he => ?_
      rcases List.mem_append.mp (SimpleGraph.Walk.edges_append .. ▸ he) with he1 | he2
      · exact hr e he1
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he2
        rw [he2, Sym2.eq_swap]; exact huv_ne
  have hℓ_iff_v : ℓ.1 ∈ treeBranch Tt x.1 y.1 ↔ v.1 ∈ treeBranch Tt x.1 y.1 := by
    constructor
    · intro h1
      obtain ⟨r, hr⟩ := exists_walk_avoid_of_mem_treeBranch hTt hxy h1
      refine mem_treeBranch_of_walk_avoid hTt hxy (r.append (SimpleGraph.Walk.cons hℓv .nil))
        (adj_mem_treeBranch hTt hxy) fun e he => ?_
      rcases List.mem_append.mp (SimpleGraph.Walk.edges_append .. ▸ he) with he1 | he2
      · exact hr e he1
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he2
        exact he2 ▸ hℓv_ne
    · intro h1
      obtain ⟨r, hr⟩ := exists_walk_avoid_of_mem_treeBranch hTt hxy h1
      refine mem_treeBranch_of_walk_avoid hTt hxy (r.append (SimpleGraph.Walk.cons hℓv.symm .nil))
        (adj_mem_treeBranch hTt hxy) fun e he => ?_
      rcases List.mem_append.mp (SimpleGraph.Walk.edges_append .. ▸ he) with he1 | he2
      · exact hr e he1
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he2
        rw [he2, Sym2.eq_swap]; exact hℓv_ne
  rw [hu_iff_v', hℓ_iff_v]
  have hback : ∀ (a b : {z : Vt // 2 ≤ Tt.degree z}) (hab : Tt.Adj a.1 b.1),
      v.1 ∈ treeBranch Tt a.1 b.1 → inr v ∈ treeBranch T' (inr a) (inr b) := by
    intro a b hab hv_in
    obtain ⟨p, hp⟩ := exists_walk_avoid_of_mem_treeBranch hTt hab hv_in
    have hp_path := p.toPath.2
    have hp_av : ∀ e ∈ p.toPath.1.edges, e ≠ s(a.1, b.1) := fun e he =>
      hp e (SimpleGraph.Walk.edges_toPath_subset_edges p he)
    suffices ∀ {c d : Vt} (hc : 2 ≤ Tt.degree c) (hd : 2 ≤ Tt.degree d) (r : Tt.Walk c d),
        r.IsPath → (∀ e ∈ r.edges, e ≠ s(a.1, b.1)) →
        ∃ q : T'.Walk (inr ⟨c, hc⟩) (inr ⟨d, hd⟩), ∀ e ∈ q.edges, e ≠ s(inr a, inr b) by
      obtain ⟨q, hq⟩ := this b.2 v.2 p.toPath.1 hp_path hp_av
      have hab' := (h.adj_int a b).mpr hab
      exact mem_treeBranch_of_walk_avoid hT' hab' q (adj_mem_treeBranch hT' hab') hq
    intro c d hc hd r hr hr_av
    induction r with
    | nil => exact ⟨SimpleGraph.Walk.nil, fun _ hm => (List.not_mem_nil hm).elim⟩
    | @cons p1 p2 p3 hp12 r' ih =>
      have hne_e : s(p1, p2) ≠ s(a.1, b.1) := hr_av _ (List.mem_cons_self ..)
      cases r' with
      | nil =>
        refine ⟨SimpleGraph.Walk.cons ((h.adj_int ⟨p1, hc⟩ ⟨p2, hd⟩).mpr hp12) .nil, fun e he => ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
        subst he; intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_e (by
            have h1' : p1 = a.1 := congrArg Subtype.val (h.inr_inj h1)
            have h2' : p2 = b.1 := congrArg Subtype.val (h.inr_inj h2)
            rw [h1', h2'])
        · exact hne_e (by
            have h1' : p1 = b.1 := congrArg Subtype.val (h.inr_inj h1)
            have h2' : p2 = a.1 := congrArg Subtype.val (h.inr_inj h2)
            rw [h1', h2', Sym2.eq_swap])
      | @cons _ p4 _ hp24 r'' =>
        have hne14 : p1 ≠ p4 := by
          intro heq; subst heq
          have hnd := hr.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support r''))
        have hp2_deg : 2 ≤ Tt.degree p2 := by
          have hsub : ({p1, p4} : Finset Vt) ⊆ Tt.neighborFinset p2 := by
            intro z hz; rw [SimpleGraph.mem_neighborFinset]
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hp12.symm
            · rw [Finset.mem_singleton.mp hz']; exact hp24
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hne14, SimpleGraph.card_neighborFinset_eq_degree] at hle; exact hle
        obtain ⟨q', hq'⟩ := ih hp2_deg hd hr.of_cons (fun e he => hr_av e (List.mem_cons_of_mem _ he))
        refine ⟨SimpleGraph.Walk.cons ((h.adj_int ⟨p1, hc⟩ ⟨p2, hp2_deg⟩).mpr hp12) q', fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne_e (by
              have h1' : p1 = a.1 := congrArg Subtype.val (h.inr_inj h1)
              have h2' : p2 = b.1 := congrArg Subtype.val (h.inr_inj h2)
              rw [h1', h2'])
          · exact hne_e (by
              have h1' : p1 = b.1 := congrArg Subtype.val (h.inr_inj h1)
              have h2' : p2 = a.1 := congrArg Subtype.val (h.inr_inj h2)
              rw [h1', h2', Sym2.eq_swap])
        · exact hq' e he'
  constructor
  · intro h1
    by_contra hnot
    have hother : v.1 ∈ treeBranch Tt y.1 x.1 := (mem_treeBranch_or_symm hTt hxy v.1).resolve_left hnot
    exact notMem_treeBranch_symm h1 (hback y x hxy.symm hother)
  · exact hback x y hxy

end IsReplacedGraph

/-- In any torso `𝒯.torso t` of an internal node `t` (`deg(t) ≥ 2`), every vertex of a torso
hyperedge `u ∈ E(torso(t))` also lies in another torso hyperedge `u' ≠ u`, hence
`bd_{torso(t)}({u}) = inc_{torso(t)}(u) = adh_𝒯(t, u)`. -/
theorem torso_bd_singleton_eq_inc {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} (𝒯 : SuperbranchDecomp G) {t u : 𝒯.ι}
    (ht : 2 ≤ 𝒯.tree.degree t) (hu : 𝒯.tree.Adj t u) :
    (𝒯.torso t).bd {u} = (𝒯.torso t).inc u := by
  have hu_mem : u ∈ (𝒯.torso t).edges := 𝒯.mem_nbr.mpr hu
  have hsub : ({u} : Finset 𝒯.ι) ⊆ (𝒯.torso t).edges := Finset.singleton_subset_iff.mpr hu_mem
  rw [𝒯.bd_torso ht hsub]
  have hexp : 𝒯.expandTorso t {u} = 𝒯.edgeSide u t := by
    ext e
    simp only [SuperbranchDecomp.expandTorso, Finset.mem_biUnion, Finset.mem_inter,
      Finset.mem_singleton]
    constructor
    · rintro ⟨s, ⟨rfl, _⟩, he⟩; exact he
    · intro he; exact ⟨u, ⟨rfl, hu_mem⟩, he⟩
  rw [hexp]
  rfl

/-! ## Concrete arena torso hypergraph `SBDState.torsoHGraph` -/

/-- The concrete arena hypergraph of internal node `t`'s torso in `S`: edges are
`S.torsoEdgeSet t` and incidences are inherited from `S.hg.toHGraph`. -/
def SBDState.torsoHGraph (S : SBDState) (t : ℕ) : HGraph ℕ ℕ where
  edges := S.torsoEdgeSet t
  inc := fun e => if e ∈ S.torsoEdgeSet t then S.hg.toHGraph.inc e else ∅

lemma SBDState.torsoHGraph_inc_of_mem {S : SBDState} {t e : ℕ} (he : e ∈ S.torsoEdgeSet t) :
    (S.torsoHGraph t).inc e = S.hg.toHGraph.inc e := by
  simp [SBDState.torsoHGraph, he]

lemma SBDState.torsoHGraph_verts (S : SBDState) (t : ℕ) :
    (S.torsoHGraph t).verts = S.torsoVertSet t := by
  ext v
  simp only [HGraph.mem_verts, SBDState.torsoVertSet, HGraph.mem_edgeVerts, SBDState.torsoHGraph]
  constructor
  · rintro ⟨e, he, hv⟩; rw [ite_eq_left he] at hv; exact ⟨e, he, hv⟩
  · rintro ⟨e, he, hv⟩; exact ⟨e, he, by rw [ite_eq_left he]; exact hv⟩

/-! ## Word-RAM Helper 1: `sbdCopyVertsOffset` (`O(vCount + 1)`) -/

/-- Copy `vGlobSrc[0..vCount-1]` mapped through `vGlobDst` into `vGlobDst[vOff..vOff+vCount-1]`. -/
wram_def sbdCopyVertsOffset (vGlobDstP, vGlobSrcP, vOff, vCount) {
  i := 0
  while i < vCount {
    oldLv := mem[vGlobSrcP + i]
    g := mem[vGlobDstP + oldLv]
    mem[vGlobDstP + vOff + i] := g
    i := i + 1
  }
  return 0
}

def sbdCopyVertsOffsetSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (vgDst, vgSrc, vOff, vCount) args =>
    ⨆ (dP : ℕ) (sP : ℕ),
      ⌜args = [dP, sP, vOff, vCount] ∧
        vOff + vCount ≤ vgDst.length ∧ vCount ≤ vgSrc.length ∧
        (∀ i < vCount, vgSrc.getD i 0 < vOff) ∧
        1 < 2 ^ w ∧
        dP + vgDst.length < 2 ^ w ∧ sP + vgSrc.length < 2 ^ w⌝ *
      Assn.list dP vgDst * Assn.list sP vgSrc
  post := fun (vgDst, vgSrc, vOff, vCount) args r =>
    ⨆ (dP : ℕ) (sP : ℕ) (vgDst' : List ℕ),
      ⌜args = [dP, sP, vOff, vCount] ∧ r = 0 ∧
        vgDst'.length = vgDst.length ∧
        (∀ lv < vOff, vgDst'.getD lv 0 = vgDst.getD lv 0) ∧
        (∀ i < vCount, vgDst'.getD (vOff + i) 0 = vgDst.getD (vgSrc.getD i 0) 0)⌝ *
      Assn.list dP vgDst' * Assn.list sP vgSrc

private structure CopyVertsInv (vgDst vgSrc : List ℕ) (vOff vCount i : ℕ) (cur : List ℕ) : Prop where
  hi : i ≤ vCount
  len : cur.length = vgDst.length
  pres : ∀ lv < vOff, cur.getD lv 0 = vgDst.getD lv 0
  copied : ∀ j < i, cur.getD (vOff + j) 0 = vgDst.getD (vgSrc.getD j 0) 0

theorem sbdCopyVertsOffset_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdCopyVertsOffset) :
    Meets w p f ((sbdCopyVertsOffsetSpec w).withCost fun x _ => 50 * x.2.2.2 + 30) := by
  sep_enter ⟨vgDst, vgSrc, vOff, vCount⟩ with hcap hsrc hlt h1W hdP hsP
  sep_step -- i := 0
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[dP, sP, vOff, vCount, q.1, q.2.2.1, q.2.2.2],
      CopyVertsInv vgDst vgSrc vOff vCount q.1 q.2.1,
      50 * (vCount - q.1) + 15,
      [Assn.list dP q.2.1, Assn.list sP vgSrc]⟩ : SInv))
    (fun q => vCount - q.1)
    from (0, vgDst, 0, 0)
    with ⟨i, cur, oldLv_r, g_r⟩
  · have hi_src : i < vgSrc.length := by wr_omega
    have hlv_g : vgSrc[i]'hi_src = vgSrc.getD i 0 := (List.getD_eq_getElem vgSrc 0 hi_src).symm
    have hold_lt : vgSrc.getD i 0 < vOff := hlt i hcond
    have hold_cur : vgSrc.getD i 0 < cur.length := by rw [hinv.len]; wr_omega
    have hg_g : cur[vgSrc.getD i 0]'hold_cur = vgDst.getD (vgSrc.getD i 0) 0 := by
      rw [← hinv.pres _ hold_lt]; exact (List.getD_eq_getElem cur 0 hold_cur).symm
    have hdst_lt : vOff + i < cur.length := by rw [hinv.len]; wr_omega
    sep_step; rw [hlv_g]
    sep_step; rw [hg_g] at *; subst g
    have hinv' : CopyVertsInv vgDst vgSrc vOff vCount (i + 1)
        (cur.set (vOff + i) (vgDst.getD (vgSrc.getD i 0) 0)) := by
      refine ⟨by wr_omega, by simp [hinv.len], ?_, ?_⟩
      · intro lv hlv
        rw [hg_getD_set_ne (by wr_omega : vOff + i ≠ lv)]
        exact hinv.pres lv hlv
      · intro j hj
        by_cases hje : j = i
        · subst hje; exact hg_getD_set_self hdst_lt
        · rw [hg_getD_set_ne (by wr_omega : vOff + i ≠ vOff + j)]
          exact hinv.copied j (by wr_omega)
    sep_step; sep_step
  · have hieq : i = vCount := by have := hinv.hi; wr_omega
    subst hieq
    sep_run
    · exact hinv.len
    · exact hinv.pres
    · exact hinv.copied
  · exact ⟨Nat.zero_le _, rfl, fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

/-! ## Word-RAM Helper 2: `sbdCopyEdgeShifted` (`O(|inc(heSrc)| + 1)`) -/

/-- Create a fresh hyperedge in `hgDst` via `addEdgeP` and copy every vertex `lv` from the
incidence SLL of `heSrc` in `hgSrc` into `hgDst` as `vOff + lv` via `addIncP`. Returns `heDst`. -/
wram_def sbdCopyEdgeShifted (addEdgeP addIncP : ℕ)
    (hgDstDescP, eIncHeadSrcP, incVSrcP, eiNextSrcP, heSrc, vOff) {
  heDst := addEdgeP(hgDstDescP)
  cur := mem[eIncHeadSrcP + heSrc]
  while 0 < cur {
    lv := mem[incVSrcP + cur]
    s := addIncP(hgDstDescP, heDst, vOff + lv)
    cur := mem[eiNextSrcP + cur]
  }
  return heDst
}

def sbdCopyEdgeShiftedSpec (w : ℕ) :
    Spec (HGLayout × HGState × HGState × ℕ × ℕ) where
  pre := fun (Ldst, Sdst, Ssrc, heSrc, vOff) args =>
    ⨆ (ehSP : ℕ) (ivSP : ℕ) (enSP : ℕ),
      let k := (Ssrc.toHGraph.inc heSrc).card
      ⌜args = [Ldst.descP, ehSP, ivSP, enSP, heSrc, vOff] ∧
        Sdst.Valid ∧ Ssrc.Valid ∧ heSrc ∈ Ssrc.toHGraph.edges ∧
        (∀ lv ∈ Ssrc.toHGraph.inc heSrc, vOff + lv < Sdst.capV) ∧
        Sdst.edgeNext < Sdst.capE ∧
        Sdst.incNext + k ≤ Sdst.capI ∧
        Sdst.numEdges + 1 < 2 ^ w ∧
        Sdst.totalInc + k < 2 ^ w ∧
        (∀ lv ∈ Ssrc.toHGraph.inc heSrc, Sdst.vDeg.getD (vOff + lv) 0 + 1 < 2 ^ w) ∧
        k + 1 < 2 ^ w ∧
        Ldst.descP + 13 < 2 ^ w ∧ Ldst.hdrP + 4 < 2 ^ w ∧
        Ldst.vDegP + Sdst.capV < 2 ^ w ∧ Ldst.vIncHeadP + Sdst.capV < 2 ^ w ∧
        Ldst.eActiveP + Sdst.capE < 2 ^ w ∧ Ldst.eSizeP + Sdst.capE < 2 ^ w ∧
        Ldst.eIncHeadP + Sdst.capE < 2 ^ w ∧
        Ldst.incVP + Sdst.capI < 2 ^ w ∧ Ldst.incEP + Sdst.capI < 2 ^ w ∧
        Ldst.viPrevP + Sdst.capI < 2 ^ w ∧ Ldst.viNextP + Sdst.capI < 2 ^ w ∧
        Ldst.eiNextP + Sdst.capI < 2 ^ w ∧
        ehSP + Ssrc.capE < 2 ^ w ∧ ivSP + Ssrc.capI < 2 ^ w ∧ enSP + Ssrc.capI < 2 ^ w⌝ *
      hgAssn Ldst Sdst *
      Assn.list ehSP Ssrc.eIncHead * Assn.list ivSP Ssrc.incV * Assn.list enSP Ssrc.eiNext
  post := fun (Ldst, Sdst, Ssrc, heSrc, vOff) args r =>
    ⨆ (ehSP : ℕ) (ivSP : ℕ) (enSP : ℕ) (Sdst' : HGState),
      let k := (Ssrc.toHGraph.inc heSrc).card
      ⌜args = [Ldst.descP, ehSP, ivSP, enSP, heSrc, vOff] ∧
        r = Sdst.edgeNext ∧ Sdst'.Valid ∧
        Sdst'.capV = Sdst.capV ∧ Sdst'.capE = Sdst.capE ∧ Sdst'.capI = Sdst.capI ∧
        Sdst'.edgeNext = Sdst.edgeNext + 1 ∧
        Sdst'.incNext = Sdst.incNext + k ∧
        Sdst'.numEdges = Sdst.numEdges + 1 ∧
        Sdst'.totalInc = Sdst.totalInc + k ∧
        (∀ v < Sdst.capV, Sdst'.vDeg.getD v 0 ≤ Sdst.vDeg.getD v 0 +
          if v ∈ (Ssrc.toHGraph.inc heSrc).image (· + vOff) then 1 else 0) ∧
        Sdst'.toHGraph.edges = insert Sdst.edgeNext Sdst.toHGraph.edges ∧
        Sdst'.toHGraph.inc Sdst.edgeNext = (Ssrc.toHGraph.inc heSrc).image (· + vOff) ∧
        (∀ e' ≠ Sdst.edgeNext, Sdst'.toHGraph.inc e' = Sdst.toHGraph.inc e')⌝ *
      hgAssn Ldst Sdst' *
      Assn.list ehSP Ssrc.eIncHead * Assn.list ivSP Ssrc.incV * Assn.list enSP Ssrc.eiNext

private structure CopyEdgeInv (Sdst Ssrc : HGState) (heSrc vOff : ℕ)
    (curState : HGState) (done rem : List ℕ) : Prop where
  split : Ssrc.eSlots heSrc = done ++ rem
  sll : ValidSLL (rem.headD 0) Ssrc.eiNext Ssrc.incNext rem
  valid : curState.Valid
  caps : curState.capV = Sdst.capV ∧ curState.capE = Sdst.capE ∧ curState.capI = Sdst.capI
  edgeNext : curState.edgeNext = Sdst.edgeNext + 1
  incNext : curState.incNext = Sdst.incNext + done.length
  numEdges : curState.numEdges = Sdst.numEdges + 1
  totalInc : curState.totalInc = Sdst.totalInc + done.length
  vDeg_le : ∀ v < Sdst.capV, curState.vDeg.getD v 0 ≤ Sdst.vDeg.getD v 0 +
    if v ∈ (done.map fun s => vOff + Ssrc.incV.getD s 0) then 1 else 0
  edges : curState.toHGraph.edges = insert Sdst.edgeNext Sdst.toHGraph.edges
  inc_new : curState.toHGraph.inc Sdst.edgeNext =
    (done.map fun s => vOff + Ssrc.incV.getD s 0).toFinset
  inc_other : ∀ e' ≠ Sdst.edgeNext, curState.toHGraph.inc e' = Sdst.toHGraph.inc e'

theorem sbdCopyEdgeShifted_meets {w : ℕ} {p : Program} {f addEdgeP addIncP : ℕ}
    (hp : p.procs[f]? = some (sbdCopyEdgeShifted addEdgeP addIncP))
    (hAddE : Meets w p addEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (hAddI : Meets w p addIncP ((hgAddIncSpec w).withCost fun _ _ => 180)) :
    Meets w p f ((sbdCopyEdgeShiftedSpec w).withCost fun x _ =>
      250 * (x.2.2.1.toHGraph.inc x.2.2.2.1).card + 130) := by
  sep_enter ⟨Ldst, Sdst, Ssrc, heSrc, vOff⟩ with hVd hVs hhe hvLt heCap hiCap hnumW htotW
    hvDegW hkW hdP hhP hvDP hvHP heAP heSP heHP hiVP hiEP hviPP hviNP heiNP hehSP hivSP henSP
  have ⟨hhe_lt, hhe_act⟩ := hVs.mem_edges_iff.mp hhe
  have hhe_cap : heSrc < Ssrc.capE := lt_of_lt_of_le hhe_lt hVs.edgeNext_le
  have ⟨hsll0, hlen0, hnd0, _⟩ := (hVs.eSLL heSrc hhe_cap).1 hhe_act
  have hcard_eq : (Ssrc.toHGraph.inc heSrc).card = (Ssrc.eSlots heSrc).length := by
    rw [← hVs.eSize_eq_card_inc hhe, hlen0]
  have hlen_ehS := hVs.len_eIncHead
  have hlen_ivS := hVs.len_incV
  have hlen_enS := hVs.len_eiNext
  have hhe_ehS : heSrc < Ssrc.eIncHead.length := by wr_omega
  have heh_g : Ssrc.eIncHead[heSrc]'hhe_ehS = (Ssrc.eSlots heSrc).headD 0 := by
    rw [← hsll0.head_eq]; exact (List.getD_eq_getElem Ssrc.eIncHead 0 hhe_ehS).symm
  -- Step 1: `heDst := addEdgeP(hgDstDescP)`
  sep_step from (Ldst, Sdst)
  wr_set S1 := Sdst.addEdge
  have hV1 : S1.Valid := by assumption
  have hE1 : S1.toHGraph.edges = insert Sdst.edgeNext Sdst.toHGraph.edges := by assumption
  have hI1 : S1.toHGraph.inc Sdst.edgeNext = ∅ := by assumption
  have hO1 : ∀ e' ≠ Sdst.edgeNext, S1.toHGraph.inc e' = Sdst.toHGraph.inc e' := by assumption
  have h1_fields : S1.capV = Sdst.capV ∧ S1.capE = Sdst.capE ∧ S1.capI = Sdst.capI ∧
      S1.edgeNext = Sdst.edgeNext + 1 ∧ S1.incNext = Sdst.incNext ∧
      S1.numEdges = Sdst.numEdges + 1 ∧ S1.totalInc = Sdst.totalInc ∧ S1.vDeg = Sdst.vDeg :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Step 2: `cur := mem[eIncHeadSrcP + heSrc]`
  sep_step; rw [heh_g] at hcur; subst hcur
  -- Step 3: while `0 < cur`
  -- Registers: [hgDstDescP, eIncHeadSrcP, incVSrcP, eiNextSrcP, heSrc, vOff, heDst, cur, lv, s]
  sep_while (fun (q : HGState × List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[Ldst.descP, ehSP, ivSP, enSP, heSrc, vOff, Sdst.edgeNext, q.2.2.1.headD 0, q.2.2.2.1, q.2.2.2.2],
      CopyEdgeInv Sdst Ssrc heSrc vOff q.1 q.2.1 q.2.2.1,
      250 * q.2.2.1.length + 15,
      [hgAssn Ldst q.1, Assn.list ehSP Ssrc.eIncHead, Assn.list ivSP Ssrc.incV, Assn.list enSP Ssrc.eiNext]⟩ : SInv))
    (fun q => q.2.2.1.length)
    from (S1, [], Ssrc.eSlots heSrc, 0, 0)
    with ⟨curS, done, rem, lv_r, s_r⟩
  · cases rem with
    | nil => simp at hcond
    | cons sl rest =>
      have hsl_in : sl ∈ Ssrc.eSlots heSrc := by rw [hinv.split]; simp
      have hsl_b := hsll0.bounds sl hsl_in
      have hsl_cap : sl < Ssrc.capI := lt_of_lt_of_le hsl_b.2 hVs.incNext_le
      have hsl_iv : sl < Ssrc.incV.length := by wr_omega
      have hsl_en : sl < Ssrc.eiNext.length := by wr_omega
      have hlv_g : Ssrc.incV[sl]'hsl_iv = Ssrc.incV.getD sl 0 := (List.getD_eq_getElem Ssrc.incV 0 hsl_iv).symm
      have hen_g : Ssrc.eiNext[sl]'hsl_en = rest.headD 0 := by
        rw [(List.getD_eq_getElem Ssrc.eiNext 0 hsl_en).symm]
        cases rest with
        | nil => exact hinv.sll.last_zero (List.cons_ne_nil sl [])
        | cons sl2 rest2 => exact hinv.sll.step 0 (by simp)
      have hlv_mem : Ssrc.incV.getD sl 0 ∈ Ssrc.toHGraph.inc heSrc := by
        simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map]
        exact ⟨sl, hsl_in, rfl⟩
      have hv_lt : vOff + Ssrc.incV.getD sl 0 < curS.capV := by rw [hinv.caps.1]; exact hvLt _ hlv_mem
      have hv_not_done : vOff + Ssrc.incV.getD sl 0 ∉ done.map (fun s => vOff + Ssrc.incV.getD s 0) := by
        intro hm
        obtain ⟨sl', hsl', heq⟩ := List.mem_map.mp hm
        have hlv_eq : Ssrc.incV.getD sl' 0 = Ssrc.incV.getD sl 0 := by wr_omega
        have hnd1 := hnd0
        rw [hinv.split, List.map_append, List.nodup_append] at hnd1
        exact hnd1.2.2 _ (List.mem_map.mpr ⟨sl', hsl', rfl⟩) _
          (List.mem_map.mpr ⟨sl, List.mem_cons_self .., rfl⟩) hlv_eq
      have hv_not_inc : vOff + Ssrc.incV.getD sl 0 ∉ curS.toHGraph.inc Sdst.edgeNext := by
        rw [hinv.inc_new, List.mem_toFinset]; exact hv_not_done
      have hhe_in : Sdst.edgeNext ∈ curS.toHGraph.edges := by rw [hinv.edges]; exact Finset.mem_insert_self ..
      have hlen_sum : done.length + (rest.length + 1) = (Ssrc.toHGraph.inc heSrc).card := by
        rw [hcard_eq, hinv.split, List.length_append, List.length_cons]
      have hinc_lt : curS.incNext < curS.capI := by rw [hinv.incNext, hinv.caps.2.2]; wr_omega
      have htot_lt : curS.totalInc + 1 < 2 ^ w := by rw [hinv.totalInc]; wr_omega
      have hvd_lt : curS.vDeg.getD (vOff + Ssrc.incV.getD sl 0) 0 + 1 < 2 ^ w := by
        have h1 := hinv.vDeg_le (vOff + Ssrc.incV.getD sl 0) (hvLt _ hlv_mem)
        rw [ite_eq_right hv_not_done, Nat.add_zero] at h1
        have h2 := hvDegW _ hlv_mem; wr_omega
      have hesz_lt : curS.eSize.getD Sdst.edgeNext 0 + 1 < 2 ^ w := by
        rw [hinv.valid.eSize_eq_card_inc hhe_in, hinv.inc_new]
        have hle := List.toFinset_card_le (done.map fun s => vOff + Ssrc.incV.getD s 0)
        rw [List.length_map] at hle; wr_omega
      have hVcur := hinv.valid
      have hA_vD : Ldst.vDegP + curS.capV < 2 ^ w := by rw [hinv.caps.1]; exact hvDP
      have hA_vH : Ldst.vIncHeadP + curS.capV < 2 ^ w := by rw [hinv.caps.1]; exact hvHP
      have hA_eS : Ldst.eSizeP + curS.capE < 2 ^ w := by rw [hinv.caps.2.1]; exact heSP
      have hA_eH : Ldst.eIncHeadP + curS.capE < 2 ^ w := by rw [hinv.caps.2.1]; exact heHP
      have hA_iV : Ldst.incVP + curS.capI < 2 ^ w := by rw [hinv.caps.2.2]; exact hiVP
      have hA_iE : Ldst.incEP + curS.capI < 2 ^ w := by rw [hinv.caps.2.2]; exact hiEP
      have hA_viP : Ldst.viPrevP + curS.capI < 2 ^ w := by rw [hinv.caps.2.2]; exact hviPP
      have hA_viN : Ldst.viNextP + curS.capI < 2 ^ w := by rw [hinv.caps.2.2]; exact hviNP
      have hA_eiN : Ldst.eiNextP + curS.capI < 2 ^ w := by rw [hinv.caps.2.2]; exact heiNP
      sep_step; simp only [List.headD_cons] at hlv; rw [hlv_g] at hlv; subst hlv
      sep_step from (Ldst, curS, Sdst.edgeNext, vOff + Ssrc.incV.getD sl 0)
      clear hA_vD hA_vH hA_eS hA_eH hA_iV hA_iE hA_viP hA_viN hA_eiN
      sep_step; simp only [List.headD_cons] at *; rw [hen_g] at *
      have hVnext : (curS.addInc Sdst.edgeNext (vOff + Ssrc.incV.getD sl 0)).Valid := by assumption
      have hEnext : (curS.addInc Sdst.edgeNext (vOff + Ssrc.incV.getD sl 0)).toHGraph.edges =
          curS.toHGraph.edges := by assumption
      have hInext : (curS.addInc Sdst.edgeNext (vOff + Ssrc.incV.getD sl 0)).toHGraph.inc Sdst.edgeNext =
          insert (vOff + Ssrc.incV.getD sl 0) (curS.toHGraph.inc Sdst.edgeNext) := by assumption
      have hOnext : ∀ e' ≠ Sdst.edgeNext,
          (curS.addInc Sdst.edgeNext (vOff + Ssrc.incV.getD sl 0)).toHGraph.inc e' =
            curS.toHGraph.inc e' := by assumption
      have hinv' : CopyEdgeInv Sdst Ssrc heSrc vOff
          (curS.addInc Sdst.edgeNext (vOff + Ssrc.incV.getD sl 0)) (done ++ [sl]) rest := by
        have hsll_tail : ValidSLL (rest.headD 0) Ssrc.eiNext Ssrc.incNext rest := by
          have h1 := hinv.sll.tail; rw [h1.head_eq] at h1; exact h1
        refine ⟨by rw [List.append_assoc, List.singleton_append]; exact hinv.split,
          hsll_tail, hVnext, hinv.caps, hinv.edgeNext,
          by change curS.incNext + 1 = _; rw [hinv.incNext]; simp; wr_omega,
          hinv.numEdges,
          by change curS.totalInc + 1 = _; rw [hinv.totalInc]; simp; wr_omega,
          ?_, hEnext.trans hinv.edges, ?_, fun e' hne => (hOnext e' hne).trans (hinv.inc_other e' hne)⟩
        · intro v hv
          have hv1 := hinv.vDeg_le v hv
          change (curS.vDeg.set (vOff + Ssrc.incV.getD sl 0)
            (curS.vDeg.getD (vOff + Ssrc.incV.getD sl 0) 0 + 1)).getD v 0 ≤ _
          by_cases hveq : v = vOff + Ssrc.incV.getD sl 0
          · subst hveq
            rw [ite_eq_right hv_not_done, Nat.add_zero] at hv1
            rw [hg_getD_set_self (by rw [hVcur.len_vDeg]; exact hv_lt),
              ite_eq_left (by rw [List.map_append]; simp)]
            wr_omega
          · rw [hg_getD_set_ne (Ne.symm hveq)]
            by_cases hmd : v ∈ done.map (fun s => vOff + Ssrc.incV.getD s 0)
            · rw [ite_eq_left hmd] at hv1
              rw [ite_eq_left (by rw [List.map_append]; exact List.mem_append_left _ hmd)]; exact hv1
            · rw [ite_eq_right hmd] at hv1
              have hnot_app : v ∉ (done ++ [sl]).map (fun s => vOff + Ssrc.incV.getD s 0) := by
                rw [List.map_append, List.mem_append]
                rintro (h1 | h2)
                · exact hmd h1
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2; exact hveq h2
              rw [ite_eq_right hnot_app]; exact hv1
        · rw [hInext, hinv.inc_new, List.map_append, List.toFinset_append]
          simp [Finset.union_comm]
      sep_exists (curS.addInc Sdst.edgeNext (vOff + Ssrc.incV.getD sl 0), done ++ [sl], rest,
        Ssrc.incV.getD sl 0, curS.incNext)
  · -- Loop exit: `rem = []`
    cases rem with
    | cons sl rest =>
      have hpos := (hinv.sll.bounds sl (List.mem_cons_self ..)).1
      simp only [List.headD_cons] at hcond; wr_omega
    | nil =>
      have hdone_eq : done = Ssrc.eSlots heSrc := by have := hinv.split; simp at this; exact this.symm
      have hmap_eq : (done.map fun s => vOff + Ssrc.incV.getD s 0).toFinset =
          (Ssrc.toHGraph.inc heSrc).image (· + vOff) := by
        rw [hdone_eq]; ext v
        simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨s, hs, rfl⟩; exact ⟨Ssrc.incV.getD s 0, ⟨s, hs, rfl⟩, Nat.add_comm _ _⟩
        · rintro ⟨lv, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, Nat.add_comm _ _⟩
      have hdone_len : done.length = (Ssrc.toHGraph.inc heSrc).card := by rw [hdone_eq, hcard_eq]
      sep_run
      · exact hinv.valid
      · exact hinv.caps.1
      · exact hinv.caps.2.1
      · exact hinv.caps.2.2
      · exact hinv.edgeNext
      · rw [hinv.incNext, hdone_len]
      · exact hinv.numEdges
      · rw [hinv.totalInc, hdone_len]
      · intro v hv
        have hv1 := hinv.vDeg_le v hv
        have hiff : v ∈ done.map (fun s => vOff + Ssrc.incV.getD s 0) ↔
            v ∈ (Ssrc.toHGraph.inc heSrc).image (· + vOff) := by
          rw [← hmap_eq, List.mem_toFinset]
        by_cases hm : v ∈ (Ssrc.toHGraph.inc heSrc).image (· + vOff)
        · rw [ite_eq_left (hiff.mpr hm)] at hv1; rw [ite_eq_left hm]; exact hv1
        · rw [ite_eq_right (mt hiff.mp hm)] at hv1; rw [ite_eq_right hm]; exact hv1
      · exact hinv.edges
      · rw [hinv.inc_new, hmap_eq]
      · exact hinv.inc_other
  · refine ⟨rfl, hsll0.head_eq ▸ hsll0, hV1, ⟨rfl, rfl, rfl⟩, rfl, by simp [h1_fields.2.2.2.2.1],
      rfl, by simp [h1_fields.2.2.2.2.2.2.1], fun v _ => by simp [h1_fields.2.2.2.2.2.2.2],
      hE1, by simp [hI1], hO1⟩

/-! ## Word-RAM Helper 3: `sbdCopyAdhMapped` (`O(|adh| + 1)`) -/

/-- Copy an adhesion SLL starting at `headSrc` in `(aVertSrc, aNextSrc)` into `(aVertDst, aNextDst)`
starting at `adhNext`, mapping every vertex `lv` through `vGlobDst[lv]`, storing the new head and
length at `teAdhHead[teDst]` and `teAdhLen[teDst]`, and returning the new `adhNext`. -/
wram_def sbdCopyAdhMapped
    (teAdhHeadP, teAdhLenP, aVertDstP, aNextDstP, vGlobDstP,
     aVertSrcP, aNextSrcP, adhNext, teDst, headSrc) {
  head := 0
  cur := adhNext
  len := 0
  s := headSrc
  while 0 < s {
    lv := mem[aVertSrcP + s]
    g := mem[vGlobDstP + lv]
    mem[aVertDstP + cur] := g
    mem[aNextDstP + cur] := head
    head := cur
    cur := cur + 1
    len := len + 1
    s := mem[aNextSrcP + s]
  }
  mem[teAdhHeadP + teDst] := head
  mem[teAdhLenP + teDst] := len
  return cur
}

def sbdCopyAdhMappedSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (teAH, teAL, aVD, aND, vgD, aVS, aNS, adhNext, teDst, srcSlots) args =>
    ⨆ (ahP : ℕ) (alP : ℕ) (avDP : ℕ) (anDP : ℕ) (vgDP : ℕ) (avSP : ℕ) (anSP : ℕ),
      ⌜args = [ahP, alP, avDP, anDP, vgDP, avSP, anSP, adhNext, teDst, srcSlots.headD 0] ∧
        ValidSLL (srcSlots.headD 0) aNS aNS.length srcSlots ∧
        aVS.length = aNS.length ∧
        (∀ s ∈ srcSlots, aVS.getD s 0 < vgD.length) ∧
        1 ≤ adhNext ∧ adhNext + srcSlots.length ≤ aVD.length ∧ aND.length = aVD.length ∧
        teDst < teAH.length ∧ teAL.length = teAH.length ∧
        srcSlots.length < 2 ^ w ∧
        ahP + teAH.length < 2 ^ w ∧ alP + teAL.length < 2 ^ w ∧
        avDP + aVD.length < 2 ^ w ∧ anDP + aND.length < 2 ^ w ∧
        vgDP + vgD.length < 2 ^ w ∧ avSP + aVS.length < 2 ^ w ∧ anSP + aNS.length < 2 ^ w⌝ *
      Assn.list ahP teAH * Assn.list alP teAL *
      Assn.list avDP aVD * Assn.list anDP aND * Assn.list vgDP vgD *
      Assn.list avSP aVS * Assn.list anSP aNS
  post := fun (teAH, teAL, aVD, aND, vgD, aVS, aNS, adhNext, teDst, srcSlots) args r =>
    ⨆ (ahP : ℕ) (alP : ℕ) (avDP : ℕ) (anDP : ℕ) (vgDP : ℕ) (avSP : ℕ) (anSP : ℕ)
      (aVD' : List ℕ) (aND' : List ℕ) (dstSlots : List ℕ),
      let head' := dstSlots.headD 0
      ⌜args = [ahP, alP, avDP, anDP, vgDP, avSP, anSP, adhNext, teDst, srcSlots.headD 0] ∧
        r = adhNext + srcSlots.length ∧
        aVD'.length = aVD.length ∧ aND'.length = aND.length ∧
        ValidSLL head' aND' (adhNext + srcSlots.length) dstSlots ∧
        dstSlots.length = srcSlots.length ∧
        (∀ s ∈ dstSlots, adhNext ≤ s ∧ s < adhNext + srcSlots.length) ∧
        dstSlots.map (fun s => aVD'.getD s 0) =
          (srcSlots.map fun s => vgD.getD (aVS.getD s 0) 0).reverse ∧
        (∀ s < adhNext, aVD'.getD s 0 = aVD.getD s 0 ∧ aND'.getD s 0 = aND.getD s 0)⌝ *
      Assn.list ahP (teAH.set teDst head') * Assn.list alP (teAL.set teDst srcSlots.length) *
      Assn.list avDP aVD' * Assn.list anDP aND' * Assn.list vgDP vgD *
      Assn.list avSP aVS * Assn.list anSP aNS

private structure CopyAdhInv (aVD aND vgD aVS aNS srcSlots : List ℕ) (adhNext : ℕ)
    (aV aN done rem dstSlots : List ℕ) : Prop where
  split : srcSlots = done ++ rem
  sllSrc : ValidSLL (rem.headD 0) aNS aNS.length rem
  lenV : aV.length = aVD.length
  lenN : aN.length = aND.length
  sllDst : ValidSLL (dstSlots.headD 0) aN (adhNext + done.length) dstSlots
  dlen : dstSlots.length = done.length
  drange : ∀ s ∈ dstSlots, adhNext ≤ s ∧ s < adhNext + done.length
  dmap : dstSlots.map (fun s => aV.getD s 0) =
    (done.map fun s => vgD.getD (aVS.getD s 0) 0).reverse
  pres : ∀ s < adhNext, aV.getD s 0 = aVD.getD s 0 ∧ aN.getD s 0 = aND.getD s 0

theorem sbdCopyAdhMapped_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdCopyAdhMapped) :
    Meets w p f ((sbdCopyAdhMappedSpec w).withCost fun x _ => 70 * x.2.2.2.2.2.2.2.2.2.length + 55) := by
  sep_enter ⟨teAH, teAL, aVD, aND, vgD, aVS, aNS, adhNext, teDst, srcSlots⟩
    with hsll0 havsL hlvLt hadh1 hcap hanL hteL htalL hlenW hah hal havD hanD hvgD havS hanS
  sep_step; sep_step; sep_step; sep_step
  -- Registers: [ahP, alP, avDP, anDP, vgDP, avSP, anSP, adhNext, teDst, headSrc, head, cur, len, s, lv, g]
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[ahP, alP, avDP, anDP, vgDP, avSP, anSP, adhNext, teDst, srcSlots.headD 0,
       q.2.2.2.2.1.headD 0, adhNext + q.2.2.1.length, q.2.2.1.length, q.2.2.2.1.headD 0,
       q.2.2.2.2.2.1, q.2.2.2.2.2.2],
      CopyAdhInv aVD aND vgD aVS aNS srcSlots adhNext q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      70 * q.2.2.2.1.length + 25,
      [Assn.list ahP teAH, Assn.list alP teAL, Assn.list avDP q.1, Assn.list anDP q.2.1,
       Assn.list vgDP vgD, Assn.list avSP aVS, Assn.list anSP aNS]⟩ : SInv))
    (fun q => q.2.2.2.1.length)
    from (aVD, aND, [], srcSlots, [], 0, 0)
    with ⟨aV, aN, done, rem, dstSlots, lv_r, g_r⟩
  · cases rem with
    | nil => simp at hcond
    | cons sl rest =>
      have hsl_in : sl ∈ srcSlots := by rw [hinv.split]; simp
      have hsl_b := hsll0.bounds sl hsl_in
      have hsl_av : sl < aVS.length := by wr_omega
      have hsl_an : sl < aNS.length := hsl_b.2
      have hlv_lt : aVS.getD sl 0 < vgD.length := hlvLt sl hsl_in
      have hlv_g : aVS[sl]'hsl_av = aVS.getD sl 0 := (List.getD_eq_getElem aVS 0 hsl_av).symm
      have hg_g : vgD[aVS.getD sl 0]'hlv_lt = vgD.getD (aVS.getD sl 0) 0 :=
        (List.getD_eq_getElem vgD 0 hlv_lt).symm
      have han_g : aNS[sl]'hsl_an = rest.headD 0 := by
        rw [(List.getD_eq_getElem aNS 0 hsl_an).symm]
        cases rest with
        | nil => exact hinv.sllSrc.last_zero (List.cons_ne_nil sl [])
        | cons sl2 rest2 => exact hinv.sllSrc.step 0 (by simp)
      have hlen_tot : done.length + (rest.length + 1) = srcSlots.length := by
        rw [hinv.split, List.length_append, List.length_cons]
      have hcur_v : adhNext + done.length < aV.length := by rw [hinv.lenV]; wr_omega
      have hcur_n : adhNext + done.length < aN.length := by rw [hinv.lenN]; wr_omega
      sep_step; simp only [List.headD_cons] at hlv; rw [hlv_g] at hlv; subst hlv
      sep_step; rw [hg_g] at hg; subst hg
      sep_step; sep_step; sep_step; sep_step; sep_step
      sep_step; simp only [List.headD_cons] at *; rw [han_g] at *
      wr_set sNew := adhNext + done.length
      wr_set aV' := aV.set sNew (vgD.getD (aVS.getD sl 0) 0)
      wr_set aN' := aN.set sNew (dstSlots.headD 0)
      have hinv' : CopyAdhInv aVD aND vgD aVS aNS srcSlots adhNext aV' aN' (done ++ [sl]) rest (sNew :: dstSlots) := by
        have hs_not : sNew ∉ dstSlots := fun hm => by have := (hinv.drange sNew hm).2; wr_omega
        have hsll_tail : ValidSLL (rest.headD 0) aNS aNS.length rest := by
          have h1 := hinv.sllSrc.tail; rw [h1.head_eq] at h1; exact h1
        refine ⟨by rw [List.append_assoc, List.singleton_append]; exact hinv.split,
          hsll_tail, by simp [aV', hinv.lenV], by simp [aN', hinv.lenN], ?_,
          by simp [hinv.dlen], ?_, ?_, ?_⟩
        · have hbound_eq : adhNext + (done ++ [sl]).length = sNew + 1 := by simp [sNew]; wr_omega
          rw [hbound_eq]
          refine ⟨List.nodup_cons.mpr ⟨hs_not, hinv.sllDst.nodup⟩, ?_, rfl, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · wr_omega
            · have := hinv.sllDst.bounds x hx; wr_omega
          · intro j hj
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, aN']
              rw [hg_getD_set_self hcur_n]
              cases dstSlots with
              | nil => simp at hj
              | cons _ _ => rfl
            | succ j =>
              have hj' : j + 1 < dstSlots.length := by simp at hj; wr_omega
              have hne : sNew ≠ dstSlots[j] := fun heq => hs_not (heq ▸ List.getElem_mem (by wr_omega))
              simp only [List.getElem_cons_succ, aN']
              rw [hg_getD_set_ne hne]; exact hinv.sllDst.step j hj'
          · intro _
            cases dstSlots with
            | nil =>
              simp only [List.getLast_singleton, aN']
              rw [hg_getD_set_self hcur_n]; rfl
            | cons d restD =>
              have hne_d : d :: restD ≠ [] := List.cons_ne_nil _ _
              rw [List.getLast_cons hne_d]
              have hne_dl : sNew ≠ (d :: restD).getLast hne_d :=
                fun heq => hs_not (heq ▸ List.getLast_mem hne_d)
              dsimp only [aN']; rw [hg_getD_set_ne hne_dl]
              exact hinv.sllDst.last_zero hne_d
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp [sNew]
          · have := hinv.drange x hx; simp; wr_omega
        · have hmap_old : dstSlots.map (fun s => aV'.getD s 0) = dstSlots.map (fun s => aV.getD s 0) :=
            List.map_congr_left fun s hs => hg_getD_set_ne (by have := (hinv.drange s hs).2; wr_omega)
          rw [List.map_cons, hg_getD_set_self hcur_v, hmap_old, hinv.dmap,
            List.map_append, List.reverse_append]; rfl
        · intro x hx
          have hne : sNew ≠ x := by wr_omega
          exact ⟨by rw [hg_getD_set_ne hne]; exact (hinv.pres x hx).1,
                 by rw [hg_getD_set_ne hne]; exact (hinv.pres x hx).2⟩
      sep_exists (aV', aN', done ++ [sl], rest, sNew :: dstSlots,
        aVS.getD sl 0, vgD.getD (aVS.getD sl 0) 0)
  · cases rem with
    | cons sl rest =>
      have hpos := (hinv.sllSrc.bounds sl (List.mem_cons_self ..)).1
      simp only [List.headD_cons] at hcond; wr_omega
    | nil =>
      have hdone_eq : done = srcSlots := by have := hinv.split; simp at this; exact this.symm
      subst hdone_eq
      sep_step; sep_step; sep_step
      · exact hinv.lenV
      · exact hinv.lenN
      · exact hinv.sllDst
      · exact hinv.dlen
      · exact hinv.drange
      · exact hinv.dmap
      · exact hinv.pres
  · exact ⟨rfl, hsll0, rfl, rfl, ValidSLL.nil _ _, rfl, fun _ h => (List.not_mem_nil h).elim,
      by simp, fun _ _ => ⟨rfl, rfl⟩⟩

/-! ## Word-RAM Helper 4: `sbdCopyIntNodes` (`O(stNodeNext + 1)`) -/

/-- Pure prefix count of active internal nodes `< k` in `St`. -/
def countIntNodes (St : SBDState) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countIntNodes St k + if St.nActive.getD k 0 = 1 ∧ St.nIsLeaf.getD k 0 = 0 then 1 else 0

lemma countIntNodes_le (St : SBDState) : ∀ k, countIntNodes St k ≤ k
  | 0 => le_rfl
  | k + 1 => by simp only [countIntNodes]; split_ifs <;> have := countIntNodes_le St k <;> wr_omega

lemma countIntNodes_mono (St : SBDState) {a b : ℕ} (hab : a ≤ b) :
    countIntNodes St a ≤ countIntNodes St b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => simp only [countIntNodes]; split_ifs <;> wr_omega

lemma countIntNodes_lt_of_int (St : SBDState) {a b : ℕ} (hab : a < b)
    (ha : St.nActive.getD a 0 = 1 ∧ St.nIsLeaf.getD a 0 = 0) :
    countIntNodes St a < countIntNodes St b := by
  have h1 : countIntNodes St (a + 1) = countIntNodes St a + 1 := by
    rw [countIntNodes, ite_eq_left ha]
  have h2 := countIntNodes_mono St (show a + 1 ≤ b by wr_omega)
  wr_omega

/-- Scan `x = 0 .. stNodeNext - 1`, copying every active internal node of `St` into fresh nodes
`nodeNext .. nodeNext' - 1` of `S`, recording `nodeMap[x] := x'`, and returning `nodeNext'`. -/
wram_def sbdCopyIntNodes
    (nActDP, nLeafDP, nDegDP, nSizeDP, nParDP, nHeadDP,
     nActSP, nLeafSP, nDegSP, nSizeSP,
     nodeMapP, nodeNext0, stNodeNext) {
  cur := nodeNext0
  x := 0
  while x < stNodeNext {
    act := mem[nActSP + x]
    if act == 1 {
      lf := mem[nLeafSP + x]
      if lf == 0 {
        mem[nodeMapP + x] := cur
        mem[nActDP + cur] := 1
        mem[nLeafDP + cur] := 0
        d := mem[nDegSP + x]
        mem[nDegDP + cur] := d
        sz := mem[nSizeSP + x]
        mem[nSizeDP + cur] := sz
        mem[nParDP + cur] := 0
        mem[nHeadDP + cur] := 0
        cur := cur + 1
      }
    }
    x := x + 1
  }
  return cur
}

/-- Packed destination node-array assertion for `sbdCopyIntNodesSpec`. -/
def copyIntDstAssn (nActDP nLeafDP nDegDP nSizeDP nParDP nHeadDP nodeMapP : ℕ)
    (nAct nLeaf nDeg nSize nPar nHead nodeMap : List ℕ) : Assn :=
  Assn.list nActDP nAct * Assn.list nLeafDP nLeaf * Assn.list nDegDP nDeg *
  Assn.list nSizeDP nSize * Assn.list nParDP nPar * Assn.list nHeadDP nHead *
  Assn.list nodeMapP nodeMap

/-- Packed source node-array assertion for `sbdCopyIntNodesSpec`. -/
def copyIntSrcAssn (nActSP nLeafSP nDegSP nSizeSP : ℕ) (St : SBDState) : Assn :=
  Assn.list nActSP St.nActive * Assn.list nLeafSP St.nIsLeaf *
  Assn.list nDegSP St.nDeg * Assn.list nSizeSP St.nSize

/-- Post-state bundle for `sbdCopyIntNodes`. -/
structure CopyIntOut where
  nAct : List ℕ
  nLeaf : List ℕ
  nDeg : List ℕ
  nSize : List ℕ
  nPar : List ℕ
  nHead : List ℕ
  nodeMap : List ℕ

/-- Pure post-state relation for `sbdCopyIntNodes`. -/
structure CopyIntRel (S St : SBDState) (nodeMap0 : List ℕ) (k : ℕ) (U : CopyIntOut) : Prop where
  lens : U.nAct.length = S.capN ∧ U.nLeaf.length = S.capN ∧ U.nDeg.length = S.capN ∧
    U.nSize.length = S.capN ∧ U.nPar.length = S.capN ∧ U.nHead.length = S.capN ∧
    U.nodeMap.length = nodeMap0.length
  pres_old : ∀ y < S.nodeNext,
    U.nAct.getD y 0 = S.nActive.getD y 0 ∧ U.nLeaf.getD y 0 = S.nIsLeaf.getD y 0 ∧
    U.nDeg.getD y 0 = S.nDeg.getD y 0 ∧ U.nSize.getD y 0 = S.nSize.getD y 0 ∧
    U.nPar.getD y 0 = S.nParEdge.getD y 0 ∧ U.nHead.getD y 0 = S.nEdgeHead.getD y 0
  pres_hi : ∀ y, S.nodeNext + countIntNodes St k ≤ y → y < S.capN →
    U.nAct.getD y 0 = S.nActive.getD y 0
  copied : ∀ x < k, St.nActive.getD x 0 = 1 → St.nIsLeaf.getD x 0 = 0 →
    let x' := S.nodeNext + countIntNodes St x
    U.nodeMap.getD x 0 = x' ∧
    U.nAct.getD x' 0 = 1 ∧ U.nLeaf.getD x' 0 = 0 ∧
    U.nDeg.getD x' 0 = St.nDeg.getD x 0 ∧ U.nSize.getD x' 0 = St.nSize.getD x 0 ∧
    U.nPar.getD x' 0 = 0 ∧ U.nHead.getD x' 0 = 0

def sbdCopyIntNodesSpec (w : ℕ) : Spec (SBDState × SBDState × List ℕ) where
  pre := fun (S, St, nodeMap0) args =>
    ⨆ (nActDP : ℕ) (nLeafDP : ℕ) (nDegDP : ℕ) (nSizeDP : ℕ) (nParDP : ℕ) (nHeadDP : ℕ)
      (nActSP : ℕ) (nLeafSP : ℕ) (nDegSP : ℕ) (nSizeSP : ℕ) (nmP : ℕ),
      ⌜args = [nActDP, nLeafDP, nDegDP, nSizeDP, nParDP, nHeadDP,
          nActSP, nLeafSP, nDegSP, nSizeSP, nmP, S.nodeNext, St.nodeNext] ∧
        S.StructValid ∧ St.StructValid ∧
        S.nodeNext + countIntNodes St St.nodeNext ≤ S.capN ∧
        St.nodeNext ≤ nodeMap0.length ∧
        1 < 2 ^ w ∧
        nActDP + S.capN < 2 ^ w ∧ nLeafDP + S.capN < 2 ^ w ∧
        nDegDP + S.capN < 2 ^ w ∧ nSizeDP + S.capN < 2 ^ w ∧
        nParDP + S.capN < 2 ^ w ∧ nHeadDP + S.capN < 2 ^ w ∧
        nActSP + St.capN < 2 ^ w ∧ nLeafSP + St.capN < 2 ^ w ∧
        nDegSP + St.capN < 2 ^ w ∧ nSizeSP + St.capN < 2 ^ w ∧
        nmP + nodeMap0.length < 2 ^ w⌝ *
      copyIntDstAssn nActDP nLeafDP nDegDP nSizeDP nParDP nHeadDP nmP
        S.nActive S.nIsLeaf S.nDeg S.nSize S.nParEdge S.nEdgeHead nodeMap0 *
      copyIntSrcAssn nActSP nLeafSP nDegSP nSizeSP St
  post := fun (S, St, nodeMap0) args r =>
    ⨆ (nActDP : ℕ) (nLeafDP : ℕ) (nDegDP : ℕ) (nSizeDP : ℕ) (nParDP : ℕ) (nHeadDP : ℕ)
      (nActSP : ℕ) (nLeafSP : ℕ) (nDegSP : ℕ) (nSizeSP : ℕ) (nmP : ℕ) (U : CopyIntOut),
      ⌜args = [nActDP, nLeafDP, nDegDP, nSizeDP, nParDP, nHeadDP,
          nActSP, nLeafSP, nDegSP, nSizeSP, nmP, S.nodeNext, St.nodeNext] ∧
        r = S.nodeNext + countIntNodes St St.nodeNext ∧
        CopyIntRel S St nodeMap0 St.nodeNext U⌝ *
      copyIntDstAssn nActDP nLeafDP nDegDP nSizeDP nParDP nHeadDP nmP
        U.nAct U.nLeaf U.nDeg U.nSize U.nPar U.nHead U.nodeMap *
      copyIntSrcAssn nActSP nLeafSP nDegSP nSizeSP St

private lemma copyIntDstAssn_unfold (a b c d e f g : ℕ) (l1 l2 l3 l4 l5 l6 l7 : List ℕ) :
    copyIntDstAssn a b c d e f g l1 l2 l3 l4 l5 l6 l7 =
      Assn.list a l1 * Assn.list b l2 * Assn.list c l3 * Assn.list d l4 *
      Assn.list e l5 * Assn.list f l6 * Assn.list g l7 := rfl

private lemma copyIntSrcAssn_unfold (a b c d : ℕ) (St : SBDState) :
    copyIntSrcAssn a b c d St =
      Assn.list a St.nActive * Assn.list b St.nIsLeaf *
      Assn.list c St.nDeg * Assn.list d St.nSize := rfl

private lemma copyIntRel_step_int {S St : SBDState} {nodeMap0 : List ℕ} {x : ℕ} {U : CopyIntOut}
    (hRel : CopyIntRel S St nodeMap0 x U)
    (hact : St.nActive.getD x 0 = 1) (hlf : St.nIsLeaf.getD x 0 = 0)
    (hx_nm : x < nodeMap0.length) (hcur_lt : S.nodeNext + countIntNodes St x < S.capN) :
    let cur := S.nodeNext + countIntNodes St x
    CopyIntRel S St nodeMap0 (x + 1)
      ⟨U.nAct.set cur 1, U.nLeaf.set cur 0, U.nDeg.set cur (St.nDeg.getD x 0),
       U.nSize.set cur (St.nSize.getD x 0), U.nPar.set cur 0, U.nHead.set cur 0,
       U.nodeMap.set x cur⟩ := by
  intro cur
  have hcnt : countIntNodes St (x + 1) = countIntNodes St x + 1 := by
    rw [countIntNodes, ite_eq_left ⟨hact, hlf⟩]
  refine ⟨⟨by simp [hRel.lens.1], by simp [hRel.lens.2.1], by simp [hRel.lens.2.2.1],
    by simp [hRel.lens.2.2.2.1], by simp [hRel.lens.2.2.2.2.1], by simp [hRel.lens.2.2.2.2.2.1],
    by simp [hRel.lens.2.2.2.2.2.2]⟩, ?_, ?_, ?_⟩
  · intro y hy
    have hne : cur ≠ y := by wr_omega
    have ho := hRel.pres_old y hy
    exact ⟨by rw [hg_getD_set_ne hne]; exact ho.1, by rw [hg_getD_set_ne hne]; exact ho.2.1,
      by rw [hg_getD_set_ne hne]; exact ho.2.2.1, by rw [hg_getD_set_ne hne]; exact ho.2.2.2.1,
      by rw [hg_getD_set_ne hne]; exact ho.2.2.2.2.1, by rw [hg_getD_set_ne hne]; exact ho.2.2.2.2.2⟩
  · intro y hy1 hy2
    rw [hcnt] at hy1
    rw [hg_getD_set_ne (by wr_omega : cur ≠ y)]
    exact hRel.pres_hi y (by wr_omega) hy2
  · intro z hz hzA hzL
    by_cases hzx : z = x
    · subst hzx
      refine ⟨hg_getD_set_self (by rw [hRel.lens.2.2.2.2.2.2]; exact hx_nm),
        hg_getD_set_self (by rw [hRel.lens.1]; exact hcur_lt),
        hg_getD_set_self (by rw [hRel.lens.2.1]; exact hcur_lt),
        hg_getD_set_self (by rw [hRel.lens.2.2.1]; exact hcur_lt),
        hg_getD_set_self (by rw [hRel.lens.2.2.2.1]; exact hcur_lt),
        hg_getD_set_self (by rw [hRel.lens.2.2.2.2.1]; exact hcur_lt),
        hg_getD_set_self (by rw [hRel.lens.2.2.2.2.2.1]; exact hcur_lt)⟩
    · have hz_lt : z < x := by wr_omega
      have hcnt_lt : countIntNodes St z < countIntNodes St x :=
        countIntNodes_lt_of_int St hz_lt ⟨hzA, hzL⟩
      have hne_c : cur ≠ S.nodeNext + countIntNodes St z := by wr_omega
      have hne_x : x ≠ z := by wr_omega
      have hc := hRel.copied z hz_lt hzA hzL
      exact ⟨by rw [hg_getD_set_ne hne_x]; exact hc.1,
        by rw [hg_getD_set_ne hne_c]; exact hc.2.1,
        by rw [hg_getD_set_ne hne_c]; exact hc.2.2.1,
        by rw [hg_getD_set_ne hne_c]; exact hc.2.2.2.1,
        by rw [hg_getD_set_ne hne_c]; exact hc.2.2.2.2.1,
        by rw [hg_getD_set_ne hne_c]; exact hc.2.2.2.2.2.1,
        by rw [hg_getD_set_ne hne_c]; exact hc.2.2.2.2.2.2⟩

private lemma copyIntRel_step_skip {S St : SBDState} {nodeMap0 : List ℕ} {x : ℕ} {U : CopyIntOut}
    (hRel : CopyIntRel S St nodeMap0 x U)
    (hskip : ¬ (St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0)) :
    CopyIntRel S St nodeMap0 (x + 1) U := by
  have hcnt : countIntNodes St (x + 1) = countIntNodes St x := by
    rw [countIntNodes, ite_eq_right hskip, Nat.add_zero]
  refine ⟨hRel.lens, hRel.pres_old, fun y hy1 hy2 => hRel.pres_hi y (hcnt ▸ hy1) hy2, ?_⟩
  intro z hz hzA hzL
  have hne : z ≠ x := fun h => hskip (h ▸ ⟨hzA, hzL⟩)
  exact hRel.copied z (by wr_omega) hzA hzL

theorem sbdCopyIntNodes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdCopyIntNodes) :
    Meets w p f ((sbdCopyIntNodesSpec w).withCost fun x _ => 110 * x.2.1.nodeNext + 35) := by
  sep_enter ⟨S, St, nodeMap0⟩ with hS hSt hcap hnmL h1W haD hlD hdD hsD hpD hhD haS hlS hdS hsS hnmP
  sep_step; sep_step
  -- Registers: [nActDP, nLeafDP, nDegDP, nSizeDP, nParDP, nHeadDP,
  --             nActSP, nLeafSP, nDegSP, nSizeSP, nodeMapP, nodeNext0, stNodeNext,
  --             cur, x, act, lf, d, sz]
  sep_while (fun (q : ℕ × CopyIntOut × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[nActDP, nLeafDP, nDegDP, nSizeDP, nParDP, nHeadDP,
       nActSP, nLeafSP, nDegSP, nSizeSP, nmP, S.nodeNext, St.nodeNext,
       S.nodeNext + countIntNodes St q.1, q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      q.1 ≤ St.nodeNext ∧ CopyIntRel S St nodeMap0 q.1 q.2.1,
      110 * (St.nodeNext - q.1) + 15,
      [copyIntDstAssn nActDP nLeafDP nDegDP nSizeDP nParDP nHeadDP nmP
         q.2.1.nAct q.2.1.nLeaf q.2.1.nDeg q.2.1.nSize q.2.1.nPar q.2.1.nHead q.2.1.nodeMap,
       copyIntSrcAssn nActSP nLeafSP nDegSP nSizeSP St]⟩ : SInv))
    (fun q => St.nodeNext - q.1)
    from (0, ⟨S.nActive, S.nIsLeaf, S.nDeg, S.nSize, S.nParEdge, S.nEdgeHead, nodeMap0⟩, 0, 0, 0, 0)
    with ⟨x, U, act_r, lf_r, d_r, sz_r⟩
  · sep_apply (copyIntDstAssn_unfold nActDP nLeafDP nDegDP nSizeDP nParDP nHeadDP nmP
      U.nAct U.nLeaf U.nDeg U.nSize U.nPar U.nHead U.nodeMap)
    sep_apply (copyIntSrcAssn_unfold nActSP nLeafSP nDegSP nSizeSP St)
    have hRel := hinv_1
    have hx_st : x < St.capN := lt_of_lt_of_le hcond hSt.nodeNext_le
    have hx_aS : x < St.nActive.length := by rw [hSt.len_nActive]; exact hx_st
    have hx_lS : x < St.nIsLeaf.length := by rw [hSt.len_nIsLeaf]; exact hx_st
    have hx_dS : x < St.nDeg.length := by rw [hSt.len_nDeg]; exact hx_st
    have hx_sS : x < St.nSize.length := by rw [hSt.len_nSize]; exact hx_st
    have ha_g : St.nActive[x]'hx_aS = St.nActive.getD x 0 := (List.getD_eq_getElem St.nActive 0 hx_aS).symm
    have hl_g : St.nIsLeaf[x]'hx_lS = St.nIsLeaf.getD x 0 := (List.getD_eq_getElem St.nIsLeaf 0 hx_lS).symm
    have hd_g : St.nDeg[x]'hx_dS = St.nDeg.getD x 0 := (List.getD_eq_getElem St.nDeg 0 hx_dS).symm
    have hs_g : St.nSize[x]'hx_sS = St.nSize.getD x 0 := (List.getD_eq_getElem St.nSize 0 hx_sS).symm
    have hA_aS : nActSP + St.nActive.length < 2 ^ w := by rw [hSt.len_nActive]; exact haS
    have hA_lS : nLeafSP + St.nIsLeaf.length < 2 ^ w := by rw [hSt.len_nIsLeaf]; exact hlS
    have hA_dS : nDegSP + St.nDeg.length < 2 ^ w := by rw [hSt.len_nDeg]; exact hdS
    have hA_sS : nSizeSP + St.nSize.length < 2 ^ w := by rw [hSt.len_nSize]; exact hsS
    sep_step; rw [ha_g] at *; subst act
    sep_step -- if act == 1
    · have hact1 : St.nActive.getD x 0 = 1 := by assumption
      sep_step -- associate `Stmt.seq`
      sep_step; rw [hl_g] at *; subst lf
      sep_step -- if lf == 0
      · have hlf0 : St.nIsLeaf.getD x 0 = 0 := by assumption
        have hcnt_step : countIntNodes St (x + 1) = countIntNodes St x + 1 := by
          rw [countIntNodes, ite_eq_left ⟨hact1, hlf0⟩]
        have hcur_lt : S.nodeNext + countIntNodes St x < S.capN := by
          have hm := countIntNodes_mono St (show x + 1 ≤ St.nodeNext by wr_omega); wr_omega
        have hx_nm : x < U.nodeMap.length := by rw [hRel.lens.2.2.2.2.2.2]; wr_omega
        have hcur_a : S.nodeNext + countIntNodes St x < U.nAct.length := by rw [hRel.lens.1]; exact hcur_lt
        have hcur_l : S.nodeNext + countIntNodes St x < U.nLeaf.length := by rw [hRel.lens.2.1]; exact hcur_lt
        have hcur_d : S.nodeNext + countIntNodes St x < U.nDeg.length := by rw [hRel.lens.2.2.1]; exact hcur_lt
        have hcur_s : S.nodeNext + countIntNodes St x < U.nSize.length := by rw [hRel.lens.2.2.2.1]; exact hcur_lt
        have hcur_p : S.nodeNext + countIntNodes St x < U.nPar.length := by rw [hRel.lens.2.2.2.2.1]; exact hcur_lt
        have hcur_h : S.nodeNext + countIntNodes St x < U.nHead.length := by rw [hRel.lens.2.2.2.2.2.1]; exact hcur_lt
        have hA_aD : nActDP + U.nAct.length < 2 ^ w := by rw [hRel.lens.1]; exact haD
        have hA_lD : nLeafDP + U.nLeaf.length < 2 ^ w := by rw [hRel.lens.2.1]; exact hlD
        have hA_dD : nDegDP + U.nDeg.length < 2 ^ w := by rw [hRel.lens.2.2.1]; exact hdD
        have hA_sD : nSizeDP + U.nSize.length < 2 ^ w := by rw [hRel.lens.2.2.2.1]; exact hsD
        have hA_pD : nParDP + U.nPar.length < 2 ^ w := by rw [hRel.lens.2.2.2.2.1]; exact hpD
        have hA_hD : nHeadDP + U.nHead.length < 2 ^ w := by rw [hRel.lens.2.2.2.2.2.1]; exact hhD
        have hA_nm : nmP + U.nodeMap.length < 2 ^ w := by rw [hRel.lens.2.2.2.2.2.2]; exact hnmP
        sep_step; sep_step -- assoc + mem[nodeMapP + x] := cur
        sep_step; sep_step -- assoc + mem[nActDP + cur] := 1
        sep_step; sep_step -- assoc + mem[nLeafDP + cur] := 0
        sep_step; sep_step; rw [hd_g] at *; try subst d -- assoc + d := mem[nDegSP + x]
        sep_step; sep_step -- assoc + mem[nDegDP + cur] := d
        sep_step; sep_step; rw [hs_g] at *; try subst sz -- assoc + sz := mem[nSizeSP + x]
        sep_step; sep_step -- assoc + mem[nSizeDP + cur] := sz
        sep_step; sep_step -- assoc + mem[nParDP + cur] := 0
        sep_step; sep_step -- assoc + mem[nHeadDP + cur] := 0
        sep_step -- cur := cur + 1
        sep_step -- x := x + 1
        wr_set U' : CopyIntOut :=
          ⟨U.nAct.set (S.nodeNext + countIntNodes St x) 1,
           U.nLeaf.set (S.nodeNext + countIntNodes St x) 0,
           U.nDeg.set (S.nodeNext + countIntNodes St x) (St.nDeg.getD x 0),
           U.nSize.set (S.nodeNext + countIntNodes St x) (St.nSize.getD x 0),
           U.nPar.set (S.nodeNext + countIntNodes St x) 0,
           U.nHead.set (S.nodeNext + countIntNodes St x) 0,
           U.nodeMap.set x (S.nodeNext + countIntNodes St x)⟩
        have hRel' : CopyIntRel S St nodeMap0 (x + 1) U' :=
          copyIntRel_step_int hRel hact1 hlf0 (by wr_omega) hcur_lt
        sep_apply (copyIntDstAssn_unfold nActDP nLeafDP nDegDP nSizeDP nParDP nHeadDP nmP
          U'.nAct U'.nLeaf U'.nDeg U'.nSize U'.nPar U'.nHead U'.nodeMap).symm
        sep_apply (copyIntSrcAssn_unfold nActSP nLeafSP nDegSP nSizeSP St).symm
        sep_exists (x + 1, U', 1, 0, St.nDeg.getD x 0, St.nSize.getD x 0)
      · -- `lf ≠ 0`
        have hskip : ¬ (St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0) := fun h => by wr_omega
        have hcnt_step : countIntNodes St (x + 1) = countIntNodes St x := by
          rw [countIntNodes, ite_eq_right hskip, Nat.add_zero]
        have hRel' : CopyIntRel S St nodeMap0 (x + 1) U := copyIntRel_step_skip hRel hskip
        sep_step; sep_step
        sep_apply (copyIntDstAssn_unfold nActDP nLeafDP nDegDP nSizeDP nParDP nHeadDP nmP
          U.nAct U.nLeaf U.nDeg U.nSize U.nPar U.nHead U.nodeMap).symm
        sep_apply (copyIntSrcAssn_unfold nActSP nLeafSP nDegSP nSizeSP St).symm
        sep_exists (x + 1, U, 1, St.nIsLeaf.getD x 0, d_r, sz_r)
    · -- `act ≠ 1`
      have hskip : ¬ (St.nActive.getD x 0 = 1 ∧ St.nIsLeaf.getD x 0 = 0) := fun h => by wr_omega
      have hcnt_step : countIntNodes St (x + 1) = countIntNodes St x := by
        rw [countIntNodes, ite_eq_right hskip, Nat.add_zero]
      have hRel' : CopyIntRel S St nodeMap0 (x + 1) U := copyIntRel_step_skip hRel hskip
      sep_step; sep_step
      sep_apply (copyIntDstAssn_unfold nActDP nLeafDP nDegDP nSizeDP nParDP nHeadDP nmP
        U.nAct U.nLeaf U.nDeg U.nSize U.nPar U.nHead U.nodeMap).symm
      sep_apply (copyIntSrcAssn_unfold nActSP nLeafSP nDegSP nSizeSP St).symm
      sep_exists (x + 1, U, St.nActive.getD x 0, lf_r, d_r, sz_r)
  · have hxeq : x = St.nodeNext := by wr_omega
    subst hxeq
    sep_run
  · exact ⟨⟨hS.len_nActive, hS.len_nIsLeaf, hS.len_nDeg, hS.len_nSize,
      hS.len_nParEdge, hS.len_nEdgeHead, rfl⟩,
      fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩

end MinorDecomp
