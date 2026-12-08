module

public import MinorDecomp.Planarity.SolverStackProg
public import MinorDecomp.Planarity.LowptProg
public import MinorDecomp.Planarity.SolverCorrect
public import WordRAM.Std.Array
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time Brandes constraint solver on the word RAM

This file implements and verifies the top-level Brandes conflict-pair constraint solver on top of
the `O(n + m)` stack primitives in `SolverStackProg.lean` and the mathematical correctness proofs
in `SolverCorrect.lean`:

* `solveEdgeProc`: recursive DFS traversal over `outSorted D` computing `Solver.solveEdge` with
  stack-potential accounting so that every edge is charged `O(1)` amortized work.
* `solveVertexProc`: solves one DFS tree rooted at `r`, computing `Solver.solveVertex`.
* `resolveSideProc`: evaluates the acyclic signed reference forest `(ref, flip)` to `side` in
  `O(m + 1)` time via an explicit stack with path memoization.
* `solveAllProc`: runs `solveVertexProc` across all DFS roots and resolves `side` on success,
  matching `Solver.solveAll` in `O(n + m + 1)` time.
* `solverMod`: `WordRAM.Module String` collecting all solver procedures.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Planarity

open Solver

/-! ## 1. Pure helpers for `outSorted`, work bounds, and stack potential -/

/-- `outSorted D` satisfies `Solver.OutSorted G D`. -/
theorem outSorted_isOutSorted {G : Graph} (hG : G.IsSimple) (D : DfsForest G) :
    OutSorted G D (outSorted D) where
  nodup u _ := (outSorted_spec hG D u).1
  mem_iff u _ e := (outSorted_spec hG D u).2.1 e
  sorted u _ := (outSorted_spec hG D u).2.2

theorem length_outSortedOffsets {G : Graph} (D : DfsForest G) :
    (outSortedOffsets D).length = G.n + 1 :=
  length_offsets G.n (outSorted D)

theorem length_outSortedEdges {G : Graph} (hG : G.IsSimple) (D : DfsForest G) :
    (outSortedEdges D).length = G.m := by
  have hK1 : ∀ x ∈ List.range G.m, (nestingDepthList D).getD x 0 < 2 * G.n := by
    intro x hx
    have hx_lt : x < G.m := List.mem_range.mp hx
    rw [List.getD_eq_getElem _ _ (by rw [length_nestingDepthList]; exact hx_lt)]
    simp [nestingDepthList, D.nestingDepth_lt hG hx_lt]
  have hperm1 : (edgesByDepth D).Perm (List.range G.m) := btargets_perm hK1
  have hK2 : ∀ x ∈ edgesByDepth D, (edgeSrcList D).getD x 0 < G.n := by
    intro x hx
    have hx_lt : x < G.m := List.mem_range.mp (hperm1.mem_iff.mp hx)
    rw [List.getD_eq_getElem _ _ (by rw [length_edgeSrcList]; exact hx_lt)]
    simp [edgeSrcList, (D.edge_lt hG hx_lt).1]
  have hperm2 : (outSortedEdges D).Perm (edgesByDepth D) := btargets_perm hK2
  rw [hperm2.length_eq, hperm1.length_eq, List.length_range]

attribute [sep_len] length_outSortedOffsets

theorem start_outSorted_n {G : Graph} (hG : G.IsSimple) (D : DfsForest G) :
    start (outSorted D) G.n = G.m := by
  rw [← length_targets G.n (outSorted D)]
  exact length_outSortedEdges hG D

theorem start_outSorted_le {G : Graph} (hG : G.IsSimple) (D : DfsForest G) {u : ℕ} (hu : u ≤ G.n) :
    start (outSorted D) u ≤ G.m := by
  rw [← start_outSorted_n hG D]
  exact start_mono (outSorted D) hu

theorem outSortedOffsets_getElem {G : Graph} (D : DfsForest G) {u : ℕ} (hu : u ≤ G.n) :
    (outSortedOffsets D)[u]'(by rw [length_outSortedOffsets]; wr_omega) = start (outSorted D) u := by
  rw [← List.getD_eq_getElem _ 0 (by rw [length_outSortedOffsets]; wr_omega)]
  exact offsets_getD (outSorted D) hu

theorem outSortedEdges_getElem {G : Graph} (hG : G.IsSimple) (D : DfsForest G) {u i : ℕ}
    (hu : u < G.n) (hi : i < (outSorted D u).length) :
    (outSortedEdges D)[start (outSorted D) u + i]'(by
      rw [length_outSortedEdges hG D]
      have h1 := start_outSorted_le hG D (show u + 1 ≤ G.n by wr_omega)
      rw [start_succ] at h1; wr_omega) = (outSorted D u)[i]'hi := by
  have hlt : start (outSorted D) u + i < (outSortedEdges D).length := by
    rw [length_outSortedEdges hG D]
    have h1 := start_outSorted_le hG D (show u + 1 ≤ G.n by wr_omega)
    rw [start_succ] at h1; wr_omega
  rw [← List.getD_eq_getElem _ 0 hlt, ← List.getD_eq_getElem _ 0 hi]
  exact targets_getD hu hi

/-- `mergeOutList` extended by one edge at the end. -/
theorem mergeOutList_append_singleton {G : Graph} (D : DfsForest G)
    (solveE : SignForest → ℕ → Option (SignForest × List MPair))
    (F : SignForest) (pref : List ℕ) (e : ℕ) :
    mergeOutList D solveE F (pref ++ [e]) =
      match pref with
      | [] => solveE F e
      | e₁ :: _ =>
        match mergeOutList D solveE F pref with
        | none => none
        | some (Fcur, Scur) =>
          match solveE Fcur e with
          | none => none
          | some (Fe, Se) => mergeSibling D (D.lowpt e₁) (D.lowpt e) Fe Scur Se := by
  cases pref with
  | nil =>
    simp only [List.nil_append, mergeOutList]
    cases solveE F e <;> rfl
  | cons e₁ rest =>
    simp only [List.cons_append, mergeOutList]
    cases solveE F e₁ with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨F₁, S₁⟩
      dsimp only
      rw [List.foldlM_append]
      cases hfold : rest.foldlM (fun x e' =>
          match solveE x.1 e' with
          | none => none
          | some (Fe, Se) => mergeSibling D (D.lowpt e₁) (D.lowpt e') Fe x.2 Se) (F₁, S₁) with
      | none => rfl
      | some pcur =>
        simp only [bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
        cases solveE pcur.1 e with
        | none => rfl
        | some pe =>
          rcases pe with ⟨Fe, Se⟩
          dsimp only
          cases mergeSibling D (D.lowpt e₁) (D.lowpt e) Fe pcur.2 Se <;> rfl

/-- `solveEdge` does not depend on fuel once fuel exceeds `G.n - D.height (D.edgeSrc e)`. -/
theorem solveEdge_fuel_indep {G : Graph} (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) :
    ∀ (k : ℕ) (d₁ d₂ : ℕ) (F : SignForest) (e : ℕ),
      e < G.m →
      G.n - D.height (D.edgeSrc e) ≤ k →
      k < d₁ → k < d₂ →
      solveEdge D out F d₁ e = solveEdge D out F d₂ e := by
  intro k
  induction k with
  | zero =>
    intro d₁ d₂ F e he hk _ _
    have hu := (D.edge_lt hG he).1
    have := D.height_lt_n hG hu
    wr_omega
  | succ k ih =>
    intro d₁ d₂ F e he hk hd1 hd2
    cases d₁ with
    | zero => wr_omega
    | succ d₁ =>
      cases d₂ with
      | zero => wr_omega
      | succ d₂ =>
        simp only [solveEdge]
        cases htree : D.isTree e with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          have hv_lt : D.edgeDst e < G.n := (D.edge_lt hG he).2.1
          have hh_succ : D.height (D.edgeDst e) = D.height (D.edgeSrc e) + 1 :=
            D.tree_height_succ hG he htree
          have heq_mo :
              ∀ (es : List ℕ) (F0 : SignForest),
                (∀ e' ∈ es, e' < G.m ∧ D.edgeSrc e' = D.edgeDst e) →
                mergeOutList D (fun F' e' => solveEdge D out F' d₁ e') F0 es =
                mergeOutList D (fun F' e' => solveEdge D out F' d₂ e') F0 es := by
            intro es F0 hes
            cases es with
            | nil => rfl
            | cons e₁ rest =>
              have h1 := hes e₁ (List.mem_cons_self ..)
              have hse1 : solveEdge D out F0 d₁ e₁ = solveEdge D out F0 d₂ e₁ :=
                ih d₁ d₂ F0 e₁ h1.1 (by rw [h1.2, hh_succ]; wr_omega) (by wr_omega) (by wr_omega)
              simp only [mergeOutList, hse1]
              cases solveEdge D out F0 d₂ e₁ with
              | none => rfl
              | some p1 =>
                have hfold : ∀ (l : List ℕ) (acc : SignForest × List MPair),
                    (∀ e' ∈ l, e' < G.m ∧ D.edgeSrc e' = D.edgeDst e) →
                    l.foldlM (fun x e' =>
                      match solveEdge D out x.1 d₁ e' with
                      | none => none
                      | some (Fe, Se) => mergeSibling D (D.lowpt e₁) (D.lowpt e') Fe x.2 Se) acc =
                    l.foldlM (fun x e' =>
                      match solveEdge D out x.1 d₂ e' with
                      | none => none
                      | some (Fe, Se) => mergeSibling D (D.lowpt e₁) (D.lowpt e') Fe x.2 Se) acc := by
                  intro l
                  induction l with
                  | nil => intro _ _; rfl
                  | cons hd tl ihl =>
                    intro acc hl
                    have hhd := hl hd (List.mem_cons_self ..)
                    have hse_hd : solveEdge D out acc.1 d₁ hd = solveEdge D out acc.1 d₂ hd :=
                      ih d₁ d₂ acc.1 hd hhd.1 (by rw [hhd.2, hh_succ]; wr_omega) (by wr_omega) (by wr_omega)
                    simp only [List.foldlM_cons, hse_hd]
                    cases solveEdge D out acc.1 d₂ hd with
                    | none => rfl
                    | some pe =>
                      rcases pe with ⟨Fe, Se⟩
                      dsimp only
                      cases mergeSibling D (D.lowpt e₁) (D.lowpt hd) Fe acc.2 Se with
                      | none => rfl
                      | some pnext =>
                        exact ihl pnext (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                exact hfold rest p1 (fun x hx => hes x (List.mem_cons_of_mem _ hx))
          rw [heq_mo (out (D.edgeDst e)) F (fun e' he' => (hout.mem_iff _ hv_lt e').mp he')]

/-- Unfolding `solveEdge` at fuel `G.n + 1` on a tree edge keeps fuel `G.n + 1` on children. -/
theorem solveEdge_unfold_tree {G : Graph} (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) (F : SignForest) {e : ℕ} (he : e < G.m) (ht : D.isTree e = true) :
    solveEdge D out F (G.n + 1) e =
      match mergeOutList D (fun F' e' => solveEdge D out F' (G.n + 1) e') F (out (D.edgeDst e)) with
      | none => none
      | some (F₁, S₁) => some (trimStack D (D.height (D.edgeSrc e)) F₁ S₁) := by
  have hv_lt : D.edgeDst e < G.n := (D.edge_lt hG he).2.1
  have hh_succ : D.height (D.edgeDst e) = D.height (D.edgeSrc e) + 1 :=
    D.tree_height_succ hG he ht
  have heq_child : ∀ F' e', e' ∈ out (D.edgeDst e) →
      solveEdge D out F' G.n e' = solveEdge D out F' (G.n + 1) e' := by
    intro F' e' he'
    obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
    exact solveEdge_fuel_indep hG hout (G.n - D.height (D.edgeSrc e')) G.n (G.n + 1) F' e'
      he'_lt le_rfl (by rw [he'_src, hh_succ]; wr_omega) (by wr_omega)
  have hmo : mergeOutList D (fun F' e' => solveEdge D out F' G.n e') F (out (D.edgeDst e)) =
      mergeOutList D (fun F' e' => solveEdge D out F' (G.n + 1) e') F (out (D.edgeDst e)) := by
    generalize hls : out (D.edgeDst e) = es
    have hsub : ∀ e' ∈ es, e' ∈ out (D.edgeDst e) := fun e' he' => hls ▸ he'
    clear hls
    cases es with
    | nil => rfl
    | cons e₁ rest =>
      simp only [mergeOutList, heq_child F e₁ (hsub e₁ (List.mem_cons_self ..))]
      cases solveEdge D out F (G.n + 1) e₁ with
      | none => rfl
      | some p1 =>
        have hfold : ∀ (l : List ℕ) (acc : SignForest × List MPair),
            (∀ e' ∈ l, e' ∈ out (D.edgeDst e)) →
            l.foldlM (fun x e' =>
              match solveEdge D out x.1 G.n e' with
              | none => none
              | some (Fe, Se) => mergeSibling D (D.lowpt e₁) (D.lowpt e') Fe x.2 Se) acc =
            l.foldlM (fun x e' =>
              match solveEdge D out x.1 (G.n + 1) e' with
              | none => none
              | some (Fe, Se) => mergeSibling D (D.lowpt e₁) (D.lowpt e') Fe x.2 Se) acc := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons hd tl ihl =>
            intro acc hl
            simp only [List.foldlM_cons, heq_child acc.1 hd (hl hd (List.mem_cons_self ..))]
            cases solveEdge D out acc.1 (G.n + 1) hd with
            | none => rfl
            | some pe =>
              rcases pe with ⟨Fe, Se⟩
              dsimp only
              cases mergeSibling D (D.lowpt e₁) (D.lowpt hd) Fe acc.2 Se with
              | none => rfl
              | some pnext => exact ihl pnext (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        exact hfold rest p1 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
  conv_lhs => rw [solveEdge]
  simp only [ht, ↓reduceIte, hmo]
  rfl

/-! ### Subtree work counts and linear sum bound -/

/-- Fuel-bounded work count of an edge: `1` for a back edge, `1 + ∑ child work` for a tree edge. -/
def edgeWorkAux {G : Graph} (D : DfsForest G) (out : ℕ → List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, e =>
    if D.isTree e then
      1 + ((out (D.edgeDst e)).map (edgeWorkAux D out d)).sum
    else 1

/-- Subtree work of edge `e`. -/
noncomputable def edgeWork {G : Graph} (D : DfsForest G) (out : ℕ → List ℕ) (e : ℕ) : ℕ :=
  edgeWorkAux D out (G.n + 1) e

/-- Subtree work of vertex `u`. -/
noncomputable def vertexWork {G : Graph} (D : DfsForest G) (out : ℕ → List ℕ) (u : ℕ) : ℕ :=
  1 + ((out u).map (edgeWork D out)).sum

theorem edgeWorkAux_pos {G : Graph} (D : DfsForest G) (out : ℕ → List ℕ) (d e : ℕ) :
    1 ≤ edgeWorkAux D out d e := by
  cases d with
  | zero => simp [edgeWorkAux]
  | succ d => simp only [edgeWorkAux]; split_ifs <;> wr_omega

theorem edgeWork_pos {G : Graph} (D : DfsForest G) (out : ℕ → List ℕ) (e : ℕ) :
    1 ≤ edgeWork D out e :=
  edgeWorkAux_pos D out (G.n + 1) e

theorem edgeWork_back {G : Graph} (D : DfsForest G) (out : ℕ → List ℕ) {e : ℕ}
    (hb : D.isTree e = false) : edgeWork D out e = 1 := by
  simp [edgeWork, edgeWorkAux, hb]

theorem edgeWorkAux_fuel_indep {G : Graph} (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) :
    ∀ (k d₁ d₂ e : ℕ), e < G.m → G.n - D.height (D.edgeSrc e) ≤ k → k < d₁ → k < d₂ →
      edgeWorkAux D out d₁ e = edgeWorkAux D out d₂ e := by
  intro k
  induction k with
  | zero =>
    intro _ _ e he hk _ _
    have := D.height_lt_n hG (D.edge_lt hG he).1
    wr_omega
  | succ k ih =>
    intro d₁ d₂ e he hk hd1 hd2
    cases d₁ with
    | zero => wr_omega
    | succ d₁ =>
      cases d₂ with
      | zero => wr_omega
      | succ d₂ =>
        simp only [edgeWorkAux]
        cases htree : D.isTree e with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          congr 1
          congr 1
          apply List.map_congr_left
          intro e' he'
          have hv_lt := (D.edge_lt hG he).2.1
          obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
          have hh := D.tree_height_succ hG he htree
          exact ih d₁ d₂ e' he'_lt (by rw [he'_src, hh]; wr_omega) (by wr_omega) (by wr_omega)

theorem edgeWork_tree {G : Graph} (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {e : ℕ} (he : e < G.m) (ht : D.isTree e = true) :
    edgeWork D out e = 1 + ((out (D.edgeDst e)).map (edgeWork D out)).sum := by
  simp only [edgeWork, edgeWorkAux, ht, ↓reduceIte]
  congr 1; congr 1
  apply List.map_congr_left
  intro e' he'
  have hv_lt := (D.edge_lt hG he).2.1
  obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
  have hh := D.tree_height_succ hG he ht
  exact edgeWorkAux_fuel_indep hG hout (G.n - D.height (D.edgeSrc e')) G.n (G.n + 1) e'
    he'_lt le_rfl (by rw [he'_src, hh]; wr_omega) (by wr_omega)

/-- Exact finset characterization of `edgeWork`: number of edges `e'` in the DFS subtree of `e`
(including `e` itself). -/
private noncomputable def subtreeEdgeSet {G : Graph} (D : DfsForest G) (e : ℕ) : Finset ℕ :=
  letI := Classical.decPred fun e' => e' = e ∨ (D.isTree e = true ∧ D.Anc (D.edgeDst e) (D.edgeSrc e'))
  (Finset.range G.m).filter fun e' => e' = e ∨ (D.isTree e = true ∧ D.Anc (D.edgeDst e) (D.edgeSrc e'))

private noncomputable def vertEdgeSet {G : Graph} (D : DfsForest G) (u : ℕ) : Finset ℕ :=
  letI := Classical.decPred fun e' => D.Anc u (D.edgeSrc e')
  (Finset.range G.m).filter fun e' => D.Anc u (D.edgeSrc e')

private theorem edgeWork_eq_card {G : Graph} (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) :
    ∀ (k e : ℕ), e < G.m → G.n - D.height (D.edgeSrc e) ≤ k →
      edgeWork D out e = (subtreeEdgeSet D e).card := by
  intro k
  induction k with
  | zero =>
    intro e he hk
    have := D.height_lt_n hG (D.edge_lt hG he).1; wr_omega
  | succ k ih =>
    intro e he hk
    cases htree : D.isTree e with
    | false =>
      rw [edgeWork_back D out htree]
      have hset : subtreeEdgeSet D e = {e} := by
        ext x
        simp only [subtreeEdgeSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, htree,
          Bool.false_eq_true, false_and, or_false]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ he, h⟩⟩
      rw [hset, Finset.card_singleton]
    | true =>
      rw [edgeWork_tree hG hout he htree]
      have hv_lt : D.edgeDst e < G.n := (D.edge_lt hG he).2.1
      have hh : D.height (D.edgeDst e) = D.height (D.edgeSrc e) + 1 := D.tree_height_succ hG he htree
      have hsub_eq : subtreeEdgeSet D e = insert e ((out (D.edgeDst e)).toFinset.biUnion (subtreeEdgeSet D)) := by
        ext x
        simp only [subtreeEdgeSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_biUnion, List.mem_toFinset, htree, true_and]
        constructor
        · rintro ⟨hx_lt, rfl | hanc⟩
          · exact Or.inl rfl
          · right
            have hxs_lt : D.edgeSrc x < G.n := (D.edge_lt hG hx_lt).1
            by_cases hsrc : D.edgeDst e = D.edgeSrc x
            · exact ⟨x, (hout.mem_iff _ hv_lt x).mpr ⟨hx_lt, hsrc.symm⟩, hx_lt, Or.inl rfl⟩
            · obtain ⟨e', he'_lt, ht', hsrc', hanc'⟩ := D.exists_child_anc hG hxs_lt hanc hsrc
              exact ⟨e', (hout.mem_iff _ hv_lt e').mpr ⟨he'_lt, hsrc'⟩, hx_lt, Or.inr ⟨ht', hanc'⟩⟩
        · rintro (rfl | ⟨e', he', hx_lt, heq | ⟨ht', hanc'⟩⟩)
          · exact ⟨he, Or.inl rfl⟩
          · obtain ⟨_, hsrc'⟩ := (hout.mem_iff _ hv_lt e').mp he'
            subst heq
            exact ⟨hx_lt, Or.inr (hsrc' ▸ Relation.ReflTransGen.refl)⟩
          · obtain ⟨he'_lt, hsrc'⟩ := (hout.mem_iff _ hv_lt e').mp he'
            have hstep : IsParent D.parentEdge D.edgeSrc (D.edgeDst e) (D.edgeDst e') :=
              ⟨e', D.tree_parent e' he'_lt ht', hsrc'⟩
            exact ⟨hx_lt, Or.inr (Relation.ReflTransGen.head hstep hanc')⟩
      have he_not_in : e ∉ (out (D.edgeDst e)).toFinset.biUnion (subtreeEdgeSet D) := by
        simp only [Finset.mem_biUnion, List.mem_toFinset, subtreeEdgeSet, Finset.mem_filter, Finset.mem_range]
        rintro ⟨e', he', _, heq | ⟨ht', hanc'⟩⟩
        · obtain ⟨_, hsrc'⟩ := (hout.mem_iff _ hv_lt e').mp he'
          subst heq
          have := D.tree_height_succ hG he htree
          rw [hsrc'] at this; wr_omega
        · obtain ⟨he'_lt, hsrc'⟩ := (hout.mem_iff _ hv_lt e').mp he'
          have h1 := D.anc_height_le hG (D.edge_lt hG he).1 hanc'
          have h2 := D.tree_height_succ hG he'_lt ht'
          rw [hsrc'] at h2; wr_omega
      have hdisj : Set.PairwiseDisjoint (↑(out (D.edgeDst e)).toFinset : Set ℕ) (subtreeEdgeSet D) := by
        intro e₁ he₁ e₂ he₂ hne
        rw [Finset.mem_coe, List.mem_toFinset] at he₁ he₂
        obtain ⟨he1_lt, he1_src⟩ := (hout.mem_iff _ hv_lt e₁).mp he₁
        obtain ⟨he2_lt, he2_src⟩ := (hout.mem_iff _ hv_lt e₂).mp he₂
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [subtreeEdgeSet, Finset.mem_filter, Finset.mem_range] at hx1 hx2
        rcases hx1.2 with rfl | ⟨ht1, hanc1⟩ <;> rcases hx2.2 with rfl | ⟨ht2, hanc2⟩
        · exact hne rfl
        · have h1 := D.anc_height_le hG (D.edge_lt hG he1_lt).1 hanc2
          have h2 := D.tree_height_succ hG he2_lt ht2
          rw [he1_src] at h1; rw [he2_src] at h2; wr_omega
        · have h1 := D.anc_height_le hG (D.edge_lt hG he2_lt).1 hanc1
          have h2 := D.tree_height_succ hG he1_lt ht1
          rw [he2_src] at h1; rw [he1_src] at h2; wr_omega
        · have hxs_lt := (D.edge_lt hG hx1.1).1
          have htot := D.anc_total_of_common_desc hG hxs_lt hanc1 hanc2
          have hh1 := D.tree_height_succ hG he1_lt ht1
          have hh2 := D.tree_height_succ hG he2_lt ht2
          rw [he1_src] at hh1; rw [he2_src] at hh2
          have hdst_eq : D.edgeDst e₁ = D.edgeDst e₂ := by
            rcases htot with h12 | h21
            · by_contra hne_d
              have := D.anc_height_lt hG (D.edge_lt hG he2_lt).2.1 h12 hne_d
              wr_omega
            · by_contra hne_d
              have := D.anc_height_lt hG (D.edge_lt hG he1_lt).2.1 h21 (Ne.symm hne_d)
              wr_omega
          have hp1 := D.tree_parent e₁ he1_lt ht1
          have hp2 := D.tree_parent e₂ he2_lt ht2
          rw [hdst_eq] at hp1
          rw [hp1] at hp2; exact hne (Option.some.inj hp2)
      rw [hsub_eq, Finset.card_insert_of_notMem he_not_in, Finset.card_biUnion hdisj]
      rw [show ((out (D.edgeDst e)).map (edgeWork D out)).sum =
          ∑ e' ∈ (out (D.edgeDst e)).toFinset, (subtreeEdgeSet D e').card by
        rw [← List.sum_toFinset _ (hout.nodup _ hv_lt)]
        apply Finset.sum_congr rfl
        intro e' he'
        obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp (List.mem_toFinset.mp he')
        exact ih e' he'_lt (by rw [he'_src, hh]; wr_omega)]
      wr_omega

private theorem vertexWork_eq_card {G : Graph} (hG : G.IsSimple) {D : DfsForest G}
    {out : ℕ → List ℕ} (hout : OutSorted G D out) {u : ℕ} (hu : u < G.n) :
    vertexWork D out u = 1 + (vertEdgeSet D u).card := by
  unfold vertexWork
  congr 1
  have hset_eq : vertEdgeSet D u = (out u).toFinset.biUnion (subtreeEdgeSet D) := by
    ext x
    simp only [vertEdgeSet, subtreeEdgeSet, Finset.mem_filter, Finset.mem_range,
      Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨hx_lt, hanc⟩
      have hxs_lt := (D.edge_lt hG hx_lt).1
      by_cases hsrc : u = D.edgeSrc x
      · exact ⟨x, (hout.mem_iff u hu x).mpr ⟨hx_lt, hsrc.symm⟩, hx_lt, Or.inl rfl⟩
      · obtain ⟨e', he'_lt, ht', hsrc', hanc'⟩ := D.exists_child_anc hG hxs_lt hanc hsrc
        exact ⟨e', (hout.mem_iff u hu e').mpr ⟨he'_lt, hsrc'⟩, hx_lt, Or.inr ⟨ht', hanc'⟩⟩
    · rintro ⟨e', he', hx_lt, heq | ⟨ht', hanc'⟩⟩
      · obtain ⟨_, hsrc'⟩ := (hout.mem_iff u hu e').mp he'
        subst heq
        exact ⟨hx_lt, hsrc' ▸ Relation.ReflTransGen.refl⟩
      · obtain ⟨he'_lt, hsrc'⟩ := (hout.mem_iff u hu e').mp he'
        have hstep : IsParent D.parentEdge D.edgeSrc u (D.edgeDst e') :=
          ⟨e', D.tree_parent e' he'_lt ht', hsrc'⟩
        exact ⟨hx_lt, Relation.ReflTransGen.head hstep hanc'⟩
  have hdisj : Set.PairwiseDisjoint (↑(out u).toFinset : Set ℕ) (subtreeEdgeSet D) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_coe, List.mem_toFinset] at he₁ he₂
    obtain ⟨he1_lt, he1_src⟩ := (hout.mem_iff u hu e₁).mp he₁
    obtain ⟨he2_lt, he2_src⟩ := (hout.mem_iff u hu e₂).mp he₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [subtreeEdgeSet, Finset.mem_filter, Finset.mem_range] at hx1 hx2
    rcases hx1.2 with rfl | ⟨ht1, hanc1⟩ <;> rcases hx2.2 with rfl | ⟨ht2, hanc2⟩
    · exact hne rfl
    · have h1 := D.anc_height_le hG (D.edge_lt hG he1_lt).1 hanc2
      have h2 := D.tree_height_succ hG he2_lt ht2
      rw [he1_src] at h1; rw [he2_src] at h2; wr_omega
    · have h1 := D.anc_height_le hG (D.edge_lt hG he2_lt).1 hanc1
      have h2 := D.tree_height_succ hG he1_lt ht1
      rw [he2_src] at h1; rw [he1_src] at h2; wr_omega
    · have hxs_lt := (D.edge_lt hG hx1.1).1
      have htot := D.anc_total_of_common_desc hG hxs_lt hanc1 hanc2
      have hh1 := D.tree_height_succ hG he1_lt ht1
      have hh2 := D.tree_height_succ hG he2_lt ht2
      rw [he1_src] at hh1; rw [he2_src] at hh2
      have hdst_eq : D.edgeDst e₁ = D.edgeDst e₂ := by
        rcases htot with h12 | h21
        · by_contra hne_d
          have := D.anc_height_lt hG (D.edge_lt hG he2_lt).2.1 h12 hne_d
          wr_omega
        · by_contra hne_d
          have := D.anc_height_lt hG (D.edge_lt hG he1_lt).2.1 h21 (Ne.symm hne_d)
          wr_omega
      have hp1 := D.tree_parent e₁ he1_lt ht1
      have hp2 := D.tree_parent e₂ he2_lt ht2
      rw [hdst_eq] at hp1; rw [hp1] at hp2; exact hne (Option.some.inj hp2)
  rw [hset_eq, Finset.card_biUnion hdisj, ← List.sum_toFinset _ (hout.nodup u hu)]
  apply Finset.sum_congr rfl
  intro e' he'
  obtain ⟨he'_lt, _⟩ := (hout.mem_iff u hu e').mp (List.mem_toFinset.mp he')
  exact edgeWork_eq_card hG hout G.n e' he'_lt (by wr_omega)

/-- Total work summed over all DFS roots is at most `G.n + G.m`. -/
theorem sum_vertexWork_roots_le {G : Graph} (hG : G.IsSimple) (D : DfsForest G)
    {out : ℕ → List ℕ} (hout : OutSorted G D out) :
    ((List.range G.n).map fun r =>
      if (D.parentEdge r).isNone then vertexWork D out r else 0).sum ≤ G.n + G.m := by
  wr_set roots : Finset ℕ := (Finset.range G.n).filter fun r => (D.parentEdge r).isNone = true
  have hsum_eq :
      ((List.range G.n).map fun r =>
        if (D.parentEdge r).isNone then vertexWork D out r else 0).sum =
      ∑ r ∈ roots, vertexWork D out r := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_filter]
  rw [hsum_eq]
  have hdisj : Set.PairwiseDisjoint (↑roots : Set ℕ) (vertEdgeSet D) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have hpe1 : D.parentEdge r₁ = none := Option.isNone_iff_eq_none.mp hr₁.2
    have hpe2 : D.parentEdge r₂ = none := Option.isNone_iff_eq_none.mp hr₂.2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [vertEdgeSet, Finset.mem_filter, Finset.mem_range] at he1 he2
    have hse := (D.edge_lt hG he1.1).1
    have h1 := D.root_eq_of_anc hG hse he1.2
    have h2 := D.root_eq_of_anc hG hse he2.2
    have hroot_self : ∀ r < G.n, D.parentEdge r = none → D.root r = r := fun r hr hpe => by
      obtain ⟨hrr_lt, _, hanc_rr⟩ := D.root_spec hG hr
      exact D.anc_antisymm hG hrr_lt hr hanc_rr (by
        cases Relation.ReflTransGen.cases_tail hanc_rr with
        | inl heq => rw [← heq]; exact Relation.ReflTransGen.refl
        | inr h => obtain ⟨_, _, ⟨_, hpe', _⟩⟩ := h; rw [hpe] at hpe'; cases hpe')
    rw [hroot_self r₁ hr₁.1 hpe1] at h1
    rw [hroot_self r₂ hr₂.1 hpe2] at h2
    exact hne (h1.trans h2.symm)
  have hrew : ∑ r ∈ roots, vertexWork D out r =
      roots.card + (roots.biUnion (vertEdgeSet D)).card := by
    rw [Finset.card_biUnion hdisj]
    have hcongr : ∑ r ∈ roots, vertexWork D out r = ∑ r ∈ roots, (1 + (vertEdgeSet D r).card) :=
      Finset.sum_congr rfl fun r hr =>
        vertexWork_eq_card hG hout (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hrew]
  have h1 : roots.card ≤ G.n := by
    calc roots.card ≤ (Finset.range G.n).card := Finset.card_filter_le _ _
    _ = G.n := Finset.card_range G.n
  have h2 : (roots.biUnion (vertEdgeSet D)).card ≤ G.m := by
    calc (roots.biUnion (vertEdgeSet D)).card ≤ (Finset.range G.m).card :=
          Finset.card_le_card fun e he => by
            obtain ⟨_, _, he'⟩ := Finset.mem_biUnion.mp he
            simp only [vertEdgeSet, Finset.mem_filter] at he'
            exact he'.1
    _ = G.m := Finset.card_range G.m
  wr_omega

/-! ### Stack potential and amortized cost inequalities -/

/-- Amortized potential stored per conflict-pair stack `S`. -/
def stackPot (S : List MPair) : ℕ :=
  700 * S.length + 100 * (stackEdges S).length

theorem trimStackCost_pot {G : Graph} (D : DfsForest G) (F : SignForest) (S : List MPair) (h : ℕ) :
    trimStackCost D F S h + stackPot (trimStack D h F S).2 ≤ stackPot S + 600 := by
  have ⟨h1, h2⟩ := trimStack_lengths_le D h F S
  simp only [trimStackCost, stackPot]
  wr_omega

private theorem collapseChild_length_le {G : Graph} (D : DfsForest G) (lowpt1 : ℕ)
    (lowptRep : Option ℕ) :
    ∀ {F : SignForest} {Se : List MPair} {rAcc F' rAcc' : _},
      collapseChild D lowpt1 lowptRep F Se rAcc = some (F', rAcc') →
      rAcc'.length ≤ (stackEdges Se).length + rAcc.length
  | _, [], _, _, _, h => by
    simp only [collapseChild, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; simp [stackEdges]
  | F, Q :: rest, rAcc, F', rAcc', h => by
    simp only [collapseChild] at h
    by_cases h1 : (!Q.L.isEmpty && !Q.R.isEmpty) = true
    · simp only [h1, ↓reduceIte] at h; cases h
    · simp only [h1] at h
      by_cases h2 : intervalHasAbove D (Q.L ++ Q.R) lowpt1 = true
      · simp only [h2, ↓reduceIte, linkIntervals_snd] at h
        have hrec := collapseChild_length_le D lowpt1 lowptRep h
        simp only [stackEdges, List.flatMap_cons, MPair.edges, List.length_append] at hrec ⊢
        wr_omega
      · simp only [h2] at h
        have hrec := collapseChild_length_le D lowpt1 lowptRep h
        simp only [stackEdges, List.flatMap_cons, List.length_append] at hrec ⊢
        wr_omega

private theorem mergeOntoStack_edges_le {G : Graph} (D : DfsForest G) (lowptE : ℕ) :
    ∀ {F : SignForest} {Sprev : List MPair} {P : MPair} {F' : SignForest} {Snew : List MPair},
      mergeOntoStack D lowptE F Sprev P = some (F', Snew) →
      (stackEdges Snew).length ≤ (stackEdges Sprev).length + P.edges.length
  | _, [], P, _, Snew, h => by
    simp only [mergeOntoStack] at h
    split_ifs at h <;> injection h with hp <;> injection hp with _ hS <;> rw [← hS] <;>
      simp [stackEdges]
  | F, Q :: rest, P, F', Snew, h => by
    simp only [mergeOntoStack] at h
    by_cases h1 : (!Q.hasAbove D lowptE) = true
    · simp only [h1, ↓reduceIte] at h
      split_ifs at h <;> injection h with hp <;> injection hp with _ hS <;> rw [← hS]
      · wr_omega
      · simp [stackEdges, List.length_append]; wr_omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      wr_set Q' := if intervalHasAbove D Q.R lowptE = true then Q.swap else Q
      have hQ'len : Q'.L.length + Q'.R.length = Q.L.length + Q.R.length := by
        dsimp only [Q']; split_ifs <;> simp [MPair.swap] <;> try wr_omega
      by_cases h2 : intervalHasAbove D Q'.R lowptE = true
      · simp only [h2, ↓reduceIte] at h; cases h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, linkIntervals_snd] at h
        have hrec := mergeOntoStack_edges_le D lowptE h
        simp only [stackEdges, List.flatMap_cons, MPair.edges, List.length_append] at hrec ⊢
        wr_omega

theorem mergeSibling_lengths_le {G : Graph} (D : DfsForest G) (lowpt1 lowptE : ℕ)
    {F : SignForest} {Sprev Se : List MPair} {F' : SignForest} {Snew : List MPair}
    (h : mergeSibling D lowpt1 lowptE F Sprev Se = some (F', Snew)) :
    Snew.length ≤ Sprev.length + 1 ∧
    (stackEdges Snew).length ≤ (stackEdges Sprev).length + (stackEdges Se).length := by
  simp only [mergeSibling] at h
  cases hcc : collapseChild D lowpt1 (Sprev.getLast?.bind fun Q => Q.edges.head?) F Se [] with
  | none => rw [hcc] at h; cases h
  | some p1 =>
    rw [hcc] at h
    have h1 := mergeOntoStack_length_le D lowptE p1.1 Sprev ⟨[], p1.2⟩ F' Snew h
    have h2 := mergeOntoStack_edges_le D lowptE h
    have h3 := collapseChild_length_le D lowpt1 _ hcc
    simp only [MPair.edges, List.nil_append, List.length_nil, Nat.add_zero] at h2 h3
    wr_omega

theorem mergeSiblingCost_pot_some {G : Graph} (D : DfsForest G) (lowpt1 lowptE : ℕ)
    {F : SignForest} {Sprev Se : List MPair} {F' : SignForest} {Snew : List MPair}
    (h : mergeSibling D lowpt1 lowptE F Sprev Se = some (F', Snew)) :
    mergeSiblingCost D lowpt1 lowptE F Sprev Se + stackPot Snew ≤
      stackPot Sprev + stackPot Se + 1300 := by
  obtain ⟨h1, h2⟩ := mergeSibling_lengths_le D lowpt1 lowptE h
  simp only [mergeSiblingCost, h, stackPot]
  wr_omega

theorem mergeSiblingCost_pot_none {G : Graph} (D : DfsForest G) (lowpt1 lowptE : ℕ)
    {F : SignForest} {Sprev Se : List MPair}
    (h : mergeSibling D lowpt1 lowptE F Sprev Se = none) :
    mergeSiblingCost D lowpt1 lowptE F Sprev Se ≤ stackPot Sprev + stackPot Se + 590 := by
  simp only [mergeSiblingCost, h, stackPot]
  wr_omega

/-! ## 2. `solveEdgeProc` (recursive DFS edge solver) -/

wram_def solveEdgeProc (self msP tsP : ℕ)
    (ht, edst, ekind, lp1, outOff, outE, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, base, e, n, m) {
  k := mem[ekind + e]
  if k == 2 {
    mem[sLLo + base] := m
    mem[sLHi + base] := m
    mem[sRLo + base] := e
    mem[sRHi + base] := e
    return base + 1
  } else {
    v := mem[edst + e]
    lo := mem[outOff + v]
    hi := mem[outOff + v + 1]
    sp := base
    ok := 1
    lp1e := 0
    for i in lo .. hi {
      if ok == 1 {
        ec := mem[outE + i]
        sp2 := self(ht, edst, ekind, lp1, outOff, outE, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, sp, ec, n, m)
        if sp2 == m + 1 {
          ok := 0
          skip
        } else {
          if i == lo {
            lp1e := mem[lp1 + ec]
            sp := sp2
            skip
          } else {
            lpc := mem[lp1 + ec]
            sp := msP(ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, base, sp, sp2, lp1e, lpc, m)
            if sp == m + 1 {
              ok := 0
              skip
            } else {
              skip
            }
          }
        }
      } else {
        skip
      }
    }
    if ok == 0 {
      return m + 1
    } else {
      htv := mem[ht + v]
      sp := tsP(ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, base, sp, htv - 1, m)
      return sp
    }
  }
}

/-- Specification of `solveEdgeProc`: executes `Solver.solveEdge D (outSorted D) F (G.n + 1) e`
above ancestor stack `Sanc` and returns `$ (stackPot S' : ℤ)` on success. -/
def solveEdgeSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × SignForest × List MPair × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun ⟨G, D, F, Sanc, lLo, lHi, rLo, rHi, buf0, e⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (outOff : ℕ) (outE : ℕ)
      (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ),
      ⌜args = [ht, edst, ekind, lp1, outOff, outE, ref, flip,
                sLLo, sLHi, sRLo, sRHi, buf, Sanc.length, e, G.n, G.m] ∧
        G.IsSimple ∧ e < G.m ∧ ForestInv G F ∧
        (∀ b, subEdges D e b → F.ref b = none) ∧
        StackRep G.m Sanc lLo lHi rLo rHi ∧
        AncStackOk G.m Sanc ∧
        (∀ b, subEdges D e b → b ∉ stackEdges Sanc) ∧
        buf0.length = 2 ∧
        G.n + 1 < 2 ^ w ∧ G.m + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
      Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
      Assn.list buf buf0
  post := fun ⟨G, D, F, Sanc, _, _, _, _, _, e⟩ args res =>
    ⨆ (ht : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (outOff : ℕ) (outE : ℕ)
      (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ)
      (bf : List ℕ),
      ⌜args = [ht, edst, ekind, lp1, outOff, outE, ref, flip,
                sLLo, sLHi, sRLo, sRHi, buf, Sanc.length, e, G.n, G.m] ∧
        bf.length = 2⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list buf bf *
      match solveEdge D (outSorted D) F (G.n + 1) e with
      | none =>
        ⨆ (rf : List ℕ) (fl : List ℕ) (a1 : List ℕ) (a2 : List ℕ) (a3 : List ℕ) (a4 : List ℕ),
          ⌜res = G.m + 1 ∧ rf.length = G.m ∧ fl.length = G.m ∧
            a1.length = G.m ∧ a2.length = G.m ∧ a3.length = G.m ∧ a4.length = G.m⌝ *
          Assn.list ref rf * Assn.list flip fl *
          Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4
      | some (F', S') =>
        ⨆ (a1 : List ℕ) (a2 : List ℕ) (a3 : List ℕ) (a4 : List ℕ),
          ⌜res = Sanc.length + S'.length ∧ StackRep G.m (S' ++ Sanc) a1 a2 a3 a4⌝ *
          Assn.list ref (refList G.m F') * Assn.list flip (flipList G.m F') *
          Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4 *
          $ (stackPot S' : ℤ)

/-- Shared loop state for the outgoing-edge `for` loops in `solveEdgeProc` and `solveVertexProc`. -/
structure SolveLoopState where
  Fc : SignForest
  Sc : List MPair
  rf : List ℕ
  fl : List ℕ
  a1 : List ℕ
  a2 : List ℕ
  a3 : List ℕ
  a4 : List ℕ
  bf : List ℕ
  sp : ℕ
  ok : ℕ
  lp1e : ℕ
  ec : ℕ
  sp2 : ℕ
  lpc : ℕ

/-- Owned memory atom for the outgoing-edge `for` loops. -/
def solveLoopMem {G : Graph} (ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf : ℕ)
    (D : DfsForest G) (st : SolveLoopState) : Assn :=
  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
  Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
  Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
  Assn.list ref st.rf * Assn.list flip st.fl *
  Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
  Assn.list buf st.bf

/-- Loop invariant for the outgoing-edge `for` loop at vertex `v` over `outSorted D v`. -/
structure SolveLoopInv {G : Graph} (D : DfsForest G) (v : ℕ) (F0 : SignForest)
    (Sanc : List MPair) (i : ℕ) (st : SolveLoopState) : Prop where
  lo_le : start (outSorted D) v ≤ i
  i_le : i ≤ start (outSorted D) (v + 1)
  rf_len : st.rf.length = G.m
  fl_len : st.fl.length = G.m
  a1_len : st.a1.length = G.m
  a2_len : st.a2.length = G.m
  a3_len : st.a3.length = G.m
  a4_len : st.a4.length = G.m
  bf_len : st.bf.length = 2
  ok_bin : st.ok = 0 ∨ st.ok = 1
  ok1 : st.ok = 1 →
    st.rf = refList G.m st.Fc ∧ st.fl = flipList G.m st.Fc ∧
    st.sp = Sanc.length + st.Sc.length ∧
    StackRep G.m (st.Sc ++ Sanc) st.a1 st.a2 st.a3 st.a4 ∧
    mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
      ((outSorted D v).take (i - start (outSorted D) v)) = some (st.Fc, st.Sc) ∧
    (∀ hpos : 0 < i - start (outSorted D) v,
      st.lp1e = D.lowpt ((outSorted D v)[0]'(by rw [start_succ] at i_le; wr_omega)))
  ok0 : st.ok = 0 →
    mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
      ((outSorted D v).take (i - start (outSorted D) v)) = none

/-- Non-dependent helper for remaining work credits in the outgoing-edge loop. -/
private noncomputable def solveLoopCred {G : Graph} (D : DfsForest G) (v i : ℕ)
    (st : SolveLoopState) : ℕ :=
  (((outSorted D v).drop (i - start (outSorted D) v)).map
    fun ec => 3200 * edgeWork D (outSorted D) ec - 10).sum +
  (if st.ok = 1 then stackPot st.Sc else 0) + 1000

private theorem sum_work_minus_ten {G : Graph} (D : DfsForest G) (l : List ℕ) :
    (l.map fun ec => 3200 * edgeWork D (outSorted D) ec - 10).sum + 10 * l.length =
      3200 * (l.map (edgeWork D (outSorted D))).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hp := edgeWork_pos D (outSorted D) a
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    wr_omega

private theorem drop_outSorted_cred_step {G : Graph} (D : DfsForest G) {v i : ℕ}
    (hlo : start (outSorted D) v ≤ i) (hhi : i < start (outSorted D) (v + 1)) :
    (((outSorted D v).drop (i - start (outSorted D) v)).map
      fun ec => 3200 * edgeWork D (outSorted D) ec - 10).sum =
      (3200 * edgeWork D (outSorted D)
        ((outSorted D v)[i - start (outSorted D) v]'(by rw [start_succ] at hhi; wr_omega)) - 10) +
      (((outSorted D v).drop (i + 1 - start (outSorted D) v)).map
        fun ec => 3200 * edgeWork D (outSorted D) ec - 10).sum := by
  have hk_lt : i - start (outSorted D) v < (outSorted D v).length := by rw [start_succ] at hhi; wr_omega
  rw [List.drop_eq_getElem_cons hk_lt, List.map_cons, List.sum_cons,
    show i - start (outSorted D) v + 1 = i + 1 - start (outSorted D) v by wr_omega]

/-- Helper: properties of a prefix `pref` of `outSorted D v` when `mergeOutList` succeeds. -/
private theorem mergeOutList_prefix_props {G : Graph} (hG : G.IsSimple) (D : DfsForest G)
    {v k : ℕ} {F0 Fcur : SignForest} {Scur : List MPair}
    (hv : v < G.n) (hF0 : ForestInv G F0)
    (hfresh_v : ∀ e' ∈ outSorted D v, ∀ b, subEdges D e' b → F0.ref b = none)
    (hmo : mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
      ((outSorted D v).take k) = some (Fcur, Scur)) :
    F0.Extends Fcur ∧
    (∀ b, (∀ e' ∈ (outSorted D v).take k, ¬ subEdges D e' b) →
      Fcur.ref b = F0.ref b ∧ Fcur.flip b = F0.flip b) ∧
    StackInv D (outSorted D) ((outSorted D v).take k) Fcur Scur := by
  have hout := outSorted_isOutSorted hG D
  have hsub := List.take_sublist k (outSorted D v)
  have hspec := mergeOutList_spec hG (D := D) (out := outSorted D)
    (solveE := fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e')
    (u := v) (es := (outSorted D v).take k) hF0
    ((hout.nodup v hv).sublist hsub)
    (fun e' he' => ((hout.mem_iff v hv e').mp (hsub.subset he')).1)
    (fun e' he' => ((hout.mem_iff v hv e').mp (hsub.subset he')).2)
    ((hout.sorted v hv).sublist hsub)
    (fun e' he' b hb => hfresh_v e' (hsub.subset he') b hb)
    (fun F' e' he' hF' hfr' =>
      solveEdge_spec hG hout (G.n + 1) F' e'
        ((hout.mem_iff v hv e').mp (hsub.subset he')).1 (by wr_omega) hF' hfr')
  simpa [hmo] using hspec

/-- Helper: `take` of `outSorted D v` appends one element on step `i → i + 1`. -/
private theorem take_outSorted_step {G : Graph} (D : DfsForest G) {v i : ℕ}
    (hlo : start (outSorted D) v ≤ i) (hhi : i < start (outSorted D) (v + 1)) :
    (outSorted D v).take (i + 1 - start (outSorted D) v) =
      (outSorted D v).take (i - start (outSorted D) v) ++
      [(outSorted D v)[i - start (outSorted D) v]'(by rw [start_succ] at hhi; wr_omega)] := by
  have hk_lt : i - start (outSorted D) v < (outSorted D v).length := by rw [start_succ] at hhi; wr_omega
  rw [show i + 1 - start (outSorted D) v = (i - start (outSorted D) v) + 1 by wr_omega,
    List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]

/-- Helper: if `mergeOutList` is `none` on a prefix, it stays `none` on any longer prefix. -/
private theorem mergeOutList_none_append_singleton {G : Graph} (D : DfsForest G)
    (solveE : SignForest → ℕ → Option (SignForest × List MPair))
    (F : SignForest) (pref : List ℕ) (e : ℕ)
    (h : mergeOutList D solveE F pref = none) :
    mergeOutList D solveE F (pref ++ [e]) = none := by
  rw [mergeOutList_append_singleton]
  cases pref with
  | nil => simp [mergeOutList] at h
  | cons _ _ => simp [h]

set_option maxHeartbeats 1200000 in
theorem solveEdgeProc_meets {w : ℕ} {p : Program} {f msP tsP : ℕ}
    (hp : p.procs[f]? = some (solveEdgeProc f msP tsP))
    (hms : Meets w p msP ((mergeSiblingSpec w).withCost fun x _ =>
      mergeSiblingCost x.2.1 x.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2
        x.2.2.1 x.2.2.2.1 x.2.2.2.2.1))
    (hts : Meets w p tsP ((trimStackSpec w).withCost fun x _ =>
      trimStackCost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.2.2.2)) :
    Meets w p f ((solveEdgeSpec w).withCost fun x _ =>
      3200 * edgeWork x.2.1 (outSorted x.2.1) x.2.2.2.2.2.2.2.2.2 - 1800) := by
  refine meets_of_below (fun x _ => x.1.n - x.2.1.height (x.2.1.edgeSrc x.2.2.2.2.2.2.2.2.2)) hp
    fun N hN => ?_
  sep_enter ⟨G, D, F0, Sanc, lLo0, lHi0, rLo0, rHi0, buf0, e⟩
    with hmeas hG he_lt hF0 hfresh0 hrep0 hanc0 hdisj_anc0 hbuf0 hnfit hmfit hw
  have hout := outSorted_isOutSorted hG D
  have hl1 : lLo0.length = G.m := hrep0.1
  have hl2 : lHi0.length = G.m := hrep0.2.1
  have hl3 : rLo0.length = G.m := hrep0.2.2.1
  have hl4 : rHi0.length = G.m := hrep0.2.2.2.1
  have hkind_e : (edgeKindList D)[e]'(by simp [edgeKindList]; exact he_lt) =
      if D.isTree e then 1 else 2 := by simp [edgeKindList]
  have hW_pos : 1 ≤ edgeWork D (outSorted D) e := edgeWork_pos D (outSorted D) e
  sep_step -- k := mem[ekind + e]
  sep_step -- if k == 2
  · -- Back edge branch: `D.isTree e = false`
    have hback : D.isTree e = false := by
      rw [hkind_e] at hk; rw [hk] at hcond
      cases ht' : D.isTree e
      · rfl
      · rw [ht'] at hcond; simp at hcond
    have he_not_anc : e ∉ stackEdges Sanc := hdisj_anc0 e ⟨he_lt, hback, Or.inl rfl⟩
    have hbase_lt : Sanc.length < G.m := by
      have hne' : ∀ Q ∈ (⟨[], [e]⟩ : MPair) :: Sanc, Q.L ≠ [] ∨ Q.R ≠ [] := fun Q hQ => by
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact Or.inr (by simp)
        · exact hanc0.1 Q hQ'
      have hnd' : (stackEdges ((⟨[], [e]⟩ : MPair) :: Sanc)).Nodup := by
        simp only [stackEdges, List.flatMap_cons, MPair.edges, List.nil_append, List.singleton_append]
        exact List.nodup_cons.mpr ⟨he_not_anc, hanc0.2.1⟩
      have hlt' : ∀ x ∈ stackEdges ((⟨[], [e]⟩ : MPair) :: Sanc), x < G.m := fun x hx => by
        simp only [stackEdges, List.flatMap_cons, MPair.edges, List.nil_append, List.singleton_append,
          List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact he_lt
        · exact hanc0.2.2 x hx'
      have hle := stack_length_le_of_nodup hne' hnd' hlt'
      simp only [List.length_cons] at hle; wr_omega
    sep_run
    have hse_eq : solveEdge D (outSorted D) F0 (G.n + 1) e = some (F0, [⟨[], [e]⟩]) := by
      simp [solveEdge, hback]
    rw [hse_eq]
    sep_entail
    · rw [edgeWork_back D (outSorted D) hback]
      simp [stackPot, stackEdges, MPair.edges]
    · have hp := hrep0.push (P := ⟨[], [e]⟩) hbase_lt
      simpa [intLo, intHi] using hp
  · -- Tree edge branch: `D.isTree e = true`
    have htree : D.isTree e = true := by
      rw [hkind_e] at hk; rw [hk] at hcond
      cases ht' : D.isTree e
      · rw [ht'] at hcond; exact absurd rfl hcond
      · rfl
    have hv_lt : D.edgeDst e < G.n := (D.edge_lt hG he_lt).2.1
    have hu_lt : D.edgeSrc e < G.n := (D.edge_lt hG he_lt).1
    have hh_succ : D.height (D.edgeDst e) = D.height (D.edgeSrc e) + 1 :=
      D.tree_height_succ hG he_lt htree
    have hhu_lt : D.height (D.edgeSrc e) < G.n := D.height_lt_n hG hu_lt
    have houtE_len : (outSortedEdges D).length = G.m := length_outSortedEdges hG D
    have hlo_le_hi : start (outSorted D) (D.edgeDst e) ≤ start (outSorted D) (D.edgeDst e + 1) := by
      rw [start_succ]; wr_omega
    have hfresh_v : ∀ e' ∈ outSorted D (D.edgeDst e), ∀ b, subEdges D e' b → F0.ref b = none := by
      intro e' he' b hb
      obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
      exact hfresh0 b (subEdges_mono_tree he'_lt htree he'_src hb)
    have hdisj_v : ∀ e' ∈ outSorted D (D.edgeDst e), ∀ b, subEdges D e' b → b ∉ stackEdges Sanc := by
      intro e' he' b hb
      obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
      exact hdisj_anc0 b (subEdges_mono_tree he'_lt htree he'_src hb)
    sep_step -- v := mem[edst + e]
    have hv_eq : v = D.edgeDst e := by simpa [edgeDstList] using hv
    sep_step -- lo := mem[outOff + v]
    sep_step -- hi := mem[outOff + v + 1]
    have hlo_eq : lo = start (outSorted D) (D.edgeDst e) := by
      rw [hlo]; simp only [hv_eq]; exact outSortedOffsets_getElem D (by wr_omega)
    have hhi_eq : hi = start (outSorted D) (D.edgeDst e + 1) := by
      rw [hhi]; simp only [hv_eq]; exact outSortedOffsets_getElem D (by wr_omega)
    sep_step -- sp := base
    sep_step -- ok := 1
    sep_step -- lp1e := 0
    wr_set st0 : SolveLoopState :=
      ⟨F0, [], refList G.m F0, flipList G.m F0, lLo0, lHi0, rLo0, rHi0, buf0,
        Sanc.length, 1, 0, 0, 0, 0⟩
    have hfold0 :
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
        Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
        Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
        Assn.list ref (refList G.m F0) * Assn.list flip (flipList G.m F0) *
        Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
        Assn.list buf buf0 =
        solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st0 := rfl
    sep_apply hfold0
    rw [hv_eq, hlo_eq, hhi_eq]
    sep_for
      (fun i (st : SolveLoopState) =>
        ⟨[ht, edst, ekind, lp1, outOff, outE, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
            Sanc.length, e, G.n, G.m, k, D.edgeDst e,
            start (outSorted D) (D.edgeDst e), start (outSorted D) (D.edgeDst e + 1),
            st.sp, st.ok, st.lp1e, i, st.ec, st.sp2, st.lpc, 0],
          SolveLoopInv D (D.edgeDst e) F0 Sanc i st,
          solveLoopCred D (D.edgeDst e) i st,
          [solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st]⟩)
      with st
    · -- Loop body: `lo ≤ i < hi`
      have hdrop_step := drop_outSorted_cred_step D hinv.lo_le hhi_1
      have htake_step := take_outSorted_step D hinv.lo_le hhi_1
      wr_set idx := i - start (outSorted D) (D.edgeDst e)
      have hidx_lt : idx < (outSorted D (D.edgeDst e)).length := by rw [start_succ] at hhi_1; wr_omega
      wr_set ec_v := (outSorted D (D.edgeDst e))[idx]'hidx_lt
      have hec_mem : ec_v ∈ outSorted D (D.edgeDst e) := List.getElem_mem hidx_lt
      obtain ⟨hec_lt, hec_src⟩ := (hout.mem_iff _ hv_lt ec_v).mp hec_mem
      have hW_ec_pos : 1 ≤ edgeWork D (outSorted D) ec_v := edgeWork_pos D (outSorted D) ec_v
      have hunf : solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st =
          Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
          Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
          Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
          Assn.list ref st.rf * Assn.list flip st.fl *
          Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
          Assn.list buf st.bf := rfl
      sep_apply hunf
      sep_step -- if ok == 1
      · obtain ⟨hrf_eq, hfl_eq, hsp_eq, hrep_cur, hmo_cur, hlp1_cur⟩ := hinv.ok1 hcond_1
        have ⟨hext_cur, hfr_cur, hinv_cur⟩ := mergeOutList_prefix_props hG D hv_lt hF0 hfresh_v hmo_cur
        have hec_not_pref : ec_v ∉ (outSorted D (D.edgeDst e)).take idx := by
          intro hm
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
          have hj_lt : j < idx := by rw [List.length_take, Nat.min_eq_left (le_of_lt hidx_lt)] at hj; exact hj
          rw [List.getElem_take] at hget
          have := (List.nodup_iff_injective_getElem.mp (hout.nodup _ hv_lt))
            (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨idx, hidx_lt⟩) hget
          simp at this; wr_omega
        have hdisj_Scur_anc : ∀ x ∈ stackEdges st.Sc, x ∉ stackEdges Sanc := fun x hx => by
          obtain ⟨e', he', hsub⟩ := hinv_cur.edge_subEdges hG hx
          exact hdisj_v e' (List.mem_of_mem_take he') x hsub
        have hdisj_ec_Scur : ∀ b, subEdges D ec_v b → b ∉ stackEdges st.Sc := fun b hb hm => by
          obtain ⟨e', he', hsub⟩ := hinv_cur.edge_subEdges hG hm
          obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp (List.mem_of_mem_take he')
          exact subEdges_disjoint hG he'_lt hec_lt (he'_src.trans hec_src.symm)
            (fun heq => hec_not_pref (heq ▸ he')) hsub hb
        have hfresh_ec : ∀ b, subEdges D ec_v b → st.Fc.ref b = none := fun b hb => by
          have hnot_pref : ∀ e' ∈ (outSorted D (D.edgeDst e)).take idx, ¬ subEdges D e' b :=
            fun e' he' hb' => by
              obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp (List.mem_of_mem_take he')
              exact subEdges_disjoint hG he'_lt hec_lt (he'_src.trans hec_src.symm)
                (fun heq => hec_not_pref (heq ▸ he')) hb' hb
          exact (hfr_cur b hnot_pref).1.trans (hfresh_v ec_v hec_mem b hb)
        have hanc_cur : AncStackOk G.m (st.Sc ++ Sanc) := by
          refine ⟨fun Q hQ => ?_, ?_, fun x hx => ?_⟩
          · rcases List.mem_append.mp hQ with h1 | h2
            · exact hinv_cur.nonempty Q h1
            · exact hanc0.1 Q h2
          · simp only [stackEdges, List.flatMap_append]
            exact List.nodup_append.mpr ⟨hinv_cur.nodup, hanc0.2.1,
              fun x hx y hy heq => hdisj_Scur_anc x hx (heq ▸ hy)⟩
          · simp only [stackEdges, List.flatMap_append, List.mem_append] at hx
            rcases hx with h1 | h2
            · exact hinv_cur.edge_lt hG h1
            · exact hanc0.2.2 x h2
        have hdisj_ec_all : ∀ b, subEdges D ec_v b → b ∉ stackEdges (st.Sc ++ Sanc) := fun b hb hm => by
          simp only [stackEdges, List.flatMap_append, List.mem_append] at hm
          rcases hm with h1 | h2
          · exact hdisj_ec_Scur b hb h1
          · exact hdisj_v ec_v hec_mem b hb h2
        have hi_lt_m : i < G.m := by
          have h1 := start_outSorted_le hG D (show D.edgeDst e + 1 ≤ G.n by wr_omega)
          wr_omega
        sep_step -- ec := mem[outE + i]
        have hec_eq : ec = ec_v := by
          rw [hec]; simp only [show i = start (outSorted D) (D.edgeDst e) + idx by wr_omega]
          exact outSortedEdges_getElem hG D hv_lt hidx_lt
        have hmeas_lt : G.n - D.height (D.edgeSrc ec_v) < N := by rw [hec_src, hh_succ]; wr_omega
        have hFc_inv : ForestInv G st.Fc := hinv_cur.forest
        have hbf_l : st.bf.length = 2 := hinv.bf_len
        have hsp_len_eq : st.sp = (st.Sc ++ Sanc).length := by simp [hsp_eq]; wr_omega
        rw [hrf_eq, hfl_eq, hsp_len_eq, hec_eq]
        sep_step from ⟨G, D, st.Fc, st.Sc ++ Sanc, st.a1, st.a2, st.a3, st.a4, st.bf, ec_v⟩
        cases hse : solveEdge D (outSorted D) st.Fc (G.n + 1) ec_v with
        | none =>
          simp only [hse]
          sep_step -- if sp2 == m + 1 (true)
          sep_step -- ok := 0
          have hmo_next :
              mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
                ((outSorted D (D.edgeDst e)).take (i + 1 - start (outSorted D) (D.edgeDst e))) = none := by
            rw [htake_step, mergeOutList_append_singleton]
            cases htk : (outSorted D (D.edgeDst e)).take idx with
            | nil =>
              have hF0_eq : st.Fc = F0 := by
                change mergeOutList D _ F0 ((outSorted D (D.edgeDst e)).take idx) = some (st.Fc, st.Sc) at hmo_cur
                rw [htk] at hmo_cur; simp [mergeOutList] at hmo_cur; exact hmo_cur.1.symm
              rw [← hF0_eq]; exact hse
            | cons _ _ =>
              change mergeOutList D _ F0 ((outSorted D (D.edgeDst e)).take idx) = some (st.Fc, st.Sc) at hmo_cur
              rw [htk] at hmo_cur; simp [hmo_cur, hse]
          wr_set st' : SolveLoopState :=
            ⟨st.Fc, st.Sc, rf, fl, a1, a2, a3, a4, bf, (st.Sc ++ Sanc).length, 0, st.lp1e,
              ec_v, G.m + 1, st.lpc⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
              Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
              Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
              Assn.list ref rf * Assn.list flip fl *
              Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4 *
              Assn.list buf bf =
              solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
          sep_apply hfold'
          sep_step -- skip
          · simp only [solveLoopCred, st', hcond_1, ↓reduceIte, Nat.zero_ne_one]
            rw [hdrop_step]; push_cast; wr_omega
          · exact ⟨by wr_omega, by wr_omega, by assumption, by assumption, by assumption, by assumption,
              by assumption, by assumption, by assumption, Or.inl rfl,
              (fun h0 => by simp [st'] at h0), fun _ => hmo_next⟩
        | some pe =>
          rcases pe with ⟨Fe, Se⟩
          simp only [hse]
          have hse_spec := solveEdge_spec hG hout (G.n + 1) st.Fc ec_v hec_lt (by wr_omega)
            hinv_cur.forest hfresh_ec
          rw [hse] at hse_spec
          obtain ⟨hext_e, hfr_e, hinv_e⟩ := hse_spec
          have hdisj_Se_all : ∀ x ∈ stackEdges Se, x ∉ stackEdges (st.Sc ++ Sanc) := fun x hx => by
            obtain ⟨e0, he0, hsub⟩ := hinv_e.edge_subEdges hG hx
            rw [List.mem_singleton.mp he0] at hsub
            exact hdisj_ec_all x hsub
          have hsp2_le_m : (st.Sc ++ Sanc).length + Se.length ≤ G.m := by
            have hne' : ∀ Q ∈ Se ++ (st.Sc ++ Sanc), Q.L ≠ [] ∨ Q.R ≠ [] := fun Q hQ => by
              rcases List.mem_append.mp hQ with h1 | h2
              · exact hinv_e.nonempty Q h1
              · exact hanc_cur.1 Q h2
            have hnd' : (stackEdges (Se ++ (st.Sc ++ Sanc))).Nodup := by
              unfold stackEdges; rw [List.flatMap_append]
              exact List.nodup_append.mpr ⟨hinv_e.nodup, hanc_cur.2.1,
                fun x hx y hy heq => hdisj_Se_all x hx (heq ▸ hy)⟩
            have hlt' : ∀ x ∈ stackEdges (Se ++ (st.Sc ++ Sanc)), x < G.m := fun x hx => by
              unfold stackEdges at hx; rw [List.flatMap_append, List.mem_append] at hx
              rcases hx with h1 | h2
              · exact hinv_e.edge_lt hG h1
              · exact hanc_cur.2.2 x h2
            have hle := stack_length_le_of_nodup hne' hnd' hlt'
            simp only [List.length_append] at hle ⊢; wr_omega
          sep_step -- if sp2 == m + 1 (false since ≤ m)
          sep_step -- if i == lo
          · -- First child (`i = lo`)
            have hidx0 : idx = 0 := by wr_omega
            have hmo_idx : mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
                ((outSorted D (D.edgeDst e)).take idx) = some (st.Fc, st.Sc) := hmo_cur
            have hSc_nil : st.Sc = [] := by
              rw [hidx0, List.take_zero] at hmo_idx
              simp [mergeOutList] at hmo_idx; exact hmo_idx.2
            have hF0_eq : st.Fc = F0 := by
              rw [hidx0, List.take_zero] at hmo_idx
              simp [mergeOutList] at hmo_idx; exact hmo_idx.1.symm
            have hmo_next :
                mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
                  ((outSorted D (D.edgeDst e)).take (i + 1 - start (outSorted D) (D.edgeDst e))) =
                some (Fe, Se) := by
              rw [htake_step, show i - start (outSorted D) (D.edgeDst e) = 0 from hidx0,
                List.take_zero, List.nil_append, ← hF0_eq]
              simp only [mergeOutList, hse, List.foldlM_nil]
              rfl
            sep_step -- lp1e := mem[lp1 + ec]
            sep_step -- sp := sp2
            have hlp1_val : lp1e = D.lowpt ec_v := by simpa [lowptList] using hlp1e
            have hrep_next : StackRep G.m (Se ++ Sanc) a1 a2 a3 a4 := by
              simpa [hSc_nil] using ‹StackRep G.m (Se ++ (st.Sc ++ Sanc)) a1 a2 a3 a4›
            wr_set st' : SolveLoopState :=
              ⟨Fe, Se, refList G.m Fe, flipList G.m Fe, a1, a2, a3, a4, bf,
                Sanc.length + Se.length, 1, D.lowpt ec_v, ec_v,
                Sanc.length + Se.length, st.lpc⟩
            have hfold' :
                Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
                Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
                Assn.list ref (refList G.m Fe) * Assn.list flip (flipList G.m Fe) *
                Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4 *
                Assn.list buf bf =
                solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
            sep_apply hfold'
            rw [hlp1_val, h_1, show (st.Sc ++ Sanc).length + Se.length = Sanc.length + Se.length by simp [hSc_nil]]
            sep_step -- skip
            · simp only [solveLoopCred, st', hcond_1, ↓reduceIte, hSc_nil, stackPot, stackEdges,
                List.flatMap_nil, List.length_nil]
              rw [hdrop_step]; push_cast; wr_omega
            · refine ⟨by wr_omega, by wr_omega, length_refList _ _, length_flipList _ _,
                hrep_next.1, hrep_next.2.1, hrep_next.2.2.1, hrep_next.2.2.2.1, by assumption,
                Or.inr rfl, fun _ => ⟨rfl, rfl, rfl, hrep_next, hmo_next, fun _ => ?_⟩,
                (fun h0 => by simp [st'] at h0)⟩
              simp only [st', ec_v, hidx0]
          · -- Subsequent child (`i > lo`): merge via `msP`
            have hidx_pos : 0 < idx := by wr_omega
            have hlp1e_eq : st.lp1e = D.lowpt ((outSorted D (D.edgeDst e))[0]'(by wr_omega)) :=
              hlp1_cur hidx_pos
            have hpref_cons : ∃ rest, (outSorted D (D.edgeDst e)).take idx =
                (outSorted D (D.edgeDst e))[0]'(by wr_omega) :: rest := by
              cases htk : (outSorted D (D.edgeDst e)).take idx with
              | nil =>
                have := congrArg List.length htk
                rw [List.length_take, Nat.min_eq_left (le_of_lt hidx_lt), List.length_nil] at this; wr_omega
              | cons a rest =>
                have ha : a = (outSorted D (D.edgeDst e))[0]'(by wr_omega) := by
                  have := congrArg (fun l => l[0]?) htk
                  simp [List.getElem?_take_of_lt hidx_pos, List.getElem?_eq_getElem (by wr_omega : 0 < (outSorted D (D.edgeDst e)).length)] at this
                  exact this.symm
                exact ⟨rest, by rw [← ha]⟩
            have hdisj_ep : ∀ x ∈ stackEdges Se, x ∉ stackEdges st.Sc := fun x hx hm =>
              hdisj_Se_all x hx (by unfold stackEdges; rw [List.flatMap_append, List.mem_append]; exact Or.inl hm)
            have hdisj_ea : ∀ x ∈ stackEdges Se, x ∉ stackEdges Sanc := fun x hx hm =>
              hdisj_Se_all x hx (by unfold stackEdges; rw [List.flatMap_append, List.mem_append]; exact Or.inr hm)
            sep_step -- lpc := mem[lp1 + ec]
            have hlpc_eq : lpc = D.lowpt ec_v := by simpa [lowptList] using hlpc
            have hrep_ms : StackRep G.m (Se ++ st.Sc ++ Sanc) a1 a2 a3 a4 := by
              simpa [List.append_assoc] using ‹StackRep G.m (Se ++ (st.Sc ++ Sanc)) a1 a2 a3 a4›
            have hSc_ne := hinv_cur.nonempty
            have hSc_so := hinv_cur.sorted
            have hSc_nd := hinv_cur.nodup
            have hSc_lt : ∀ x ∈ stackEdges st.Sc, x < G.m := fun x hx => hinv_cur.edge_lt hG hx
            have hSe_ne := hinv_e.nonempty
            have hSe_so := hinv_e.sorted
            have hSe_nd := hinv_e.nodup
            have hSe_lt : ∀ x ∈ stackEdges Se, x < G.m := fun x hx => hinv_e.edge_lt hG hx
            have hmid_eq : (st.Sc ++ Sanc).length = Sanc.length + st.Sc.length := by simp; wr_omega
            rw [hmid_eq, hlpc_eq]
            sep_step from ⟨G, D, Fe, st.Sc, Se, Sanc, a1, a2, a3, a4, bf, st.lp1e, D.lowpt ec_v⟩
            cases hms_res : mergeSibling D st.lp1e (D.lowpt ec_v) Fe st.Sc Se with
            | none =>
              simp only [hms_res]
              have hms_cost := mergeSiblingCost_pot_none D st.lp1e (D.lowpt ec_v) hms_res
              have hmo_next :
                  mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
                    ((outSorted D (D.edgeDst e)).take (i + 1 - start (outSorted D) (D.edgeDst e))) = none := by
                rw [htake_step, mergeOutList_append_singleton]
                obtain ⟨rest, htk⟩ := hpref_cons
                change mergeOutList D _ F0 ((outSorted D (D.edgeDst e)).take idx) = some (st.Fc, st.Sc) at hmo_cur
                rw [htk] at hmo_cur
                rw [show (outSorted D (D.edgeDst e)).take (i - start (outSorted D) (D.edgeDst e)) = _ from htk]
                simp only [hmo_cur, hse, ← hlp1e_eq, hms_res]
              sep_step -- if sp == m + 1 (true)
              sep_step -- ok := 0
              wr_set st' : SolveLoopState :=
                ⟨Fe, st.Sc, rf, fl, a1_1, a2_1, a3_1, a4_1, bf_1, G.m + 1, 0, st.lp1e,
                  ec_v, Sanc.length + st.Sc.length + Se.length, D.lowpt ec_v⟩
              have hfold' :
                  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                  Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
                  Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
                  Assn.list ref rf * Assn.list flip fl *
                  Assn.list sLLo a1_1 * Assn.list sLHi a2_1 * Assn.list sRLo a3_1 * Assn.list sRHi a4_1 *
                  Assn.list buf bf_1 =
                  solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
              sep_apply hfold'
              sep_step -- skip
              · simp only [solveLoopCred, st', hcond_1, ↓reduceIte, Nat.zero_ne_one]
                rw [hdrop_step]; push_cast; wr_omega
              · exact ⟨by wr_omega, by wr_omega, by assumption, by assumption, by assumption, by assumption,
                  by assumption, by assumption, by assumption, Or.inl rfl,
                  (fun h0 => by simp [st'] at h0), fun _ => hmo_next⟩
            | some pm =>
              rcases pm with ⟨Fnext, Snext⟩
              simp only [hms_res]
              have hms_cost := mergeSiblingCost_pot_some D st.lp1e (D.lowpt ec_v) hms_res
              have hmo_next :
                  mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
                    ((outSorted D (D.edgeDst e)).take (i + 1 - start (outSorted D) (D.edgeDst e))) =
                  some (Fnext, Snext) := by
                rw [htake_step, mergeOutList_append_singleton]
                obtain ⟨rest, htk⟩ := hpref_cons
                change mergeOutList D _ F0 ((outSorted D (D.edgeDst e)).take idx) = some (st.Fc, st.Sc) at hmo_cur
                rw [htk] at hmo_cur
                rw [show (outSorted D (D.edgeDst e)).take (i - start (outSorted D) (D.edgeDst e)) = _ from htk]
                simp only [hmo_cur, hse, ← hlp1e_eq, hms_res]
              have ⟨_, _, hinv_next⟩ := mergeOutList_prefix_props hG D hv_lt hF0 hfresh_v hmo_next
              have hdisj_Snext_anc : ∀ x ∈ stackEdges Snext, x ∉ stackEdges Sanc := fun x hx => by
                obtain ⟨e', he', hsub⟩ := hinv_next.edge_subEdges hG hx
                exact hdisj_v e' (List.mem_of_mem_take he') x hsub
              have hsp_next_le : Sanc.length + Snext.length ≤ G.m := by
                have hne' : ∀ Q ∈ Snext ++ Sanc, Q.L ≠ [] ∨ Q.R ≠ [] := fun Q hQ => by
                  rcases List.mem_append.mp hQ with h1 | h2
                  · exact hinv_next.nonempty Q h1
                  · exact hanc0.1 Q h2
                have hnd' : (stackEdges (Snext ++ Sanc)).Nodup := by
                  unfold stackEdges; rw [List.flatMap_append]
                  exact List.nodup_append.mpr ⟨hinv_next.nodup, hanc0.2.1,
                    fun x hx y hy heq => hdisj_Snext_anc x hx (heq ▸ hy)⟩
                have hlt' : ∀ x ∈ stackEdges (Snext ++ Sanc), x < G.m := fun x hx => by
                  unfold stackEdges at hx; rw [List.flatMap_append, List.mem_append] at hx
                  rcases hx with h1 | h2
                  · exact hinv_next.edge_lt hG h1
                  · exact hanc0.2.2 x h2
                have hle := stack_length_le_of_nodup hne' hnd' hlt'
                simp only [List.length_append] at hle; wr_omega
              sep_step -- if sp == m + 1 (false since ≤ m)
              have hrep_next : StackRep G.m (Snext ++ Sanc) a1_1 a2_1 a3_1 a4_1 := by assumption
              wr_set st' : SolveLoopState :=
                ⟨Fnext, Snext, refList G.m Fnext, flipList G.m Fnext, a1_1, a2_1, a3_1, a4_1, bf_1,
                  Sanc.length + Snext.length, 1, st.lp1e, ec_v,
                  Sanc.length + st.Sc.length + Se.length, D.lowpt ec_v⟩
              have hfold' :
                  Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                  Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
                  Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
                  Assn.list ref (refList G.m Fnext) * Assn.list flip (flipList G.m Fnext) *
                  Assn.list sLLo a1_1 * Assn.list sLHi a2_1 * Assn.list sRLo a3_1 * Assn.list sRHi a4_1 *
                  Assn.list buf bf_1 =
                  solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
              sep_apply hfold'
              sep_step -- skip
              · simp only [solveLoopCred, st', hcond_1, ↓reduceIte]
                rw [hdrop_step]; push_cast; wr_omega
              · exact ⟨by wr_omega, by wr_omega, length_refList _ _, length_flipList _ _,
                  hrep_next.1, hrep_next.2.1, hrep_next.2.2.1, hrep_next.2.2.2.1, by assumption,
                  Or.inr rfl, fun _ => ⟨rfl, rfl, rfl, hrep_next, hmo_next, fun _ => hlp1e_eq⟩,
                  (fun h0 => by simp [st'] at h0)⟩
      · -- Skipped iteration (`ok = 0`)
        have hok0 : st.ok = 0 := by have := hinv.ok_bin; wr_omega
        have hmo_next :
            mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
              ((outSorted D (D.edgeDst e)).take (i + 1 - start (outSorted D) (D.edgeDst e))) = none := by
          rw [htake_step]
          exact mergeOutList_none_append_singleton D _ F0 _ _ (hinv.ok0 hok0)
        wr_set st' : SolveLoopState := st
        have hfold' :
            Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
            Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
            Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
            Assn.list ref st.rf * Assn.list flip st.fl *
            Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
            Assn.list buf st.bf =
            solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
        sep_apply hfold'
        sep_step -- skip
        · simp only [solveLoopCred, st', hok0, Nat.zero_ne_one, ↓reduceIte]
          rw [hdrop_step]; push_cast; wr_omega
        · exact ⟨by wr_omega, by wr_omega, hinv.rf_len, hinv.fl_len, hinv.a1_len, hinv.a2_len,
            hinv.a3_len, hinv.a4_len, hinv.bf_len, Or.inl hok0,
            (fun h1 => absurd (hok0.symm.trans h1) (by decide)), fun _ => hmo_next⟩
    · -- Post-loop: `i = hi = start (outSorted D) (D.edgeDst e + 1)`
      have hunf : solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st =
          Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
          Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
          Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
          Assn.list ref st.rf * Assn.list flip st.fl *
          Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
          Assn.list buf st.bf := rfl
      sep_apply hunf
      have htake_all : (outSorted D (D.edgeDst e)).take
          (start (outSorted D) (D.edgeDst e + 1) - start (outSorted D) (D.edgeDst e)) =
          outSorted D (D.edgeDst e) := by
        rw [start_succ, Nat.add_sub_cancel_left, List.take_length]
      have hdrop_nil : (outSorted D (D.edgeDst e)).drop
          (start (outSorted D) (D.edgeDst e + 1) - start (outSorted D) (D.edgeDst e)) = [] := by
        rw [start_succ, Nat.add_sub_cancel_left, List.drop_length]
      sep_step -- if ok == 0
      · have hmo_none := hinv.ok0 hcond_1
        rw [htake_all] at hmo_none
        have hse_eq : solveEdge D (outSorted D) F0 (G.n + 1) e = none := by
          rw [solveEdge_unfold_tree hG hout F0 he_lt htree, hmo_none]
        sep_run
        rw [hse_eq]
        sep_entail
        all_goals first
          | (simp only [solveLoopCred]; wr_omega)
          | exact hinv.bf_len | exact hinv.rf_len | exact hinv.fl_len
          | exact hinv.a1_len | exact hinv.a2_len | exact hinv.a3_len | exact hinv.a4_len
      · have hok1 : st.ok = 1 := by have := hinv.ok_bin; wr_omega
        obtain ⟨hrf_eq, hfl_eq, hsp_eq, hrep_cur, hmo_cur, _⟩ := hinv.ok1 hok1
        have ⟨_, _, hinv_cur⟩ := mergeOutList_prefix_props hG D hv_lt hF0 hfresh_v hmo_cur
        have hts_sort := hinv_cur.sorted
        have hts_ch := hinv_cur.chains
        have hts_nd := hinv_cur.nodup
        have hts_lt : ∀ x ∈ stackEdges st.Sc, x < G.m := fun x hx => hinv_cur.edge_lt hG hx
        rw [htake_all] at hmo_cur
        obtain ⟨F2, S2, hts_eq⟩ : ∃ F2 S2, trimStack D (D.height (D.edgeSrc e)) st.Fc st.Sc = (F2, S2) :=
          ⟨_, _, rfl⟩
        have hse_eq : solveEdge D (outSorted D) F0 (G.n + 1) e = some (F2, S2) := by
          rw [solveEdge_unfold_tree hG hout F0 he_lt htree, hmo_cur]; dsimp only; rw [hts_eq]
        sep_step -- htv := mem[ht + v]
        have hhtv_eq : htv = D.height (D.edgeSrc e) + 1 := by
          simpa [heightList, hh_succ] using hhtv
        rw [hrf_eq, hfl_eq, hsp_eq, hhtv_eq]
        sep_step from ⟨G, D, st.Fc, st.Sc, Sanc, st.a1, st.a2, st.a3, st.a4, D.height (D.edgeSrc e)⟩
        have hrep_out : StackRep G.m (S2 ++ Sanc) lLo' lHi' rLo' rHi' := by
          simpa [hts_eq] using ‹StackRep G.m ((trimStack D (D.height (D.edgeSrc e)) st.Fc st.Sc).2 ++ Sanc) lLo' lHi' rLo' rHi'›
        sep_run
        rw [hse_eq, hts_eq]; dsimp only
        sep_entail
        all_goals first
          | exact hinv.bf_len
          | exact hrep_out
          | (have htc := trimStackCost_pot D st.Fc st.Sc (D.height (D.edgeSrc e))
             rw [hts_eq] at htc; dsimp only at htc
             simp only [solveLoopCred, hdrop_nil, List.map_nil, List.sum_nil, hok1, ↓reduceIte]
             wr_omega)
    · -- Initial credits at `i = lo`
      have hsum_w := sum_work_minus_ten D (outSorted D (D.edgeDst e))
      have hspan : start (outSorted D) (D.edgeDst e + 1) - start (outSorted D) (D.edgeDst e) =
          (outSorted D (D.edgeDst e)).length := by rw [start_succ, Nat.add_sub_cancel_left]
      simp only [solveLoopCred, st0, Nat.sub_self, List.drop_zero, ↓reduceIte,
        stackPot, stackEdges, List.flatMap_nil, List.length_nil]
      rw [hspan, edgeWork_tree hG hout he_lt htree]
      wr_omega
    · -- Initial loop invariant at `i = lo`
      exact ⟨le_rfl, hlo_le_hi, length_refList _ _, length_flipList _ _, hl1, hl2, hl3, hl4, hbuf0,
        Or.inr rfl, fun _ => ⟨rfl, rfl, by simp [st0], by simpa [st0] using hrep0,
          by simp [st0, mergeOutList], fun h0 => by wr_omega⟩,
        fun h0 => by simp [st0] at h0⟩

/-! ## 3. `solveVertexProc` (DFS root solver) -/

wram_def solveVertexProc (seP msP tsP : ℕ)
    (ht, edst, ekind, lp1, outOff, outE, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, r, n, m) {
  lo := mem[outOff + r]
  hi := mem[outOff + r + 1]
  sp := 0
  ok := 1
  lp1e := 0
  for i in lo .. hi {
    if ok == 1 {
      ec := mem[outE + i]
      sp2 := seP(ht, edst, ekind, lp1, outOff, outE, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, sp, ec, n, m)
      if sp2 == m + 1 {
        ok := 0
        skip
      } else {
        if i == lo {
          lp1e := mem[lp1 + ec]
          sp := sp2
          skip
        } else {
          lpc := mem[lp1 + ec]
          sp := msP(ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, 0, sp, sp2, lp1e, lpc, m)
          if sp == m + 1 {
            ok := 0
            skip
          } else {
            skip
          }
        }
      }
    } else {
      skip
    }
  }
  if ok == 0 {
    return 0
  } else {
    sp := tsP(ht, edst, ref, flip, sLLo, sLHi, sRLo, sRHi, 0, sp, 0, m)
    return 1
  }
}

/-- Specification of `solveVertexProc`: executes `Solver.solveVertex D (outSorted D) F r` for a
DFS root `r`, returning `1` on `some F'` and `0` on `none`. -/
def solveVertexSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × SignForest × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun ⟨G, D, F, lLo, lHi, rLo, rHi, buf0, r⟩ args =>
    ⨆ (ht : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (outOff : ℕ) (outE : ℕ)
      (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ),
      ⌜args = [ht, edst, ekind, lp1, outOff, outE, ref, flip,
                sLLo, sLHi, sRLo, sRHi, buf, r, G.n, G.m] ∧
        G.IsSimple ∧ r < G.n ∧ D.parentEdge r = none ∧ ForestInv G F ∧
        (∀ b < G.m, D.isTree b = false → D.Anc r (D.edgeSrc b) → F.ref b = none) ∧
        lLo.length = G.m ∧ lHi.length = G.m ∧ rLo.length = G.m ∧ rHi.length = G.m ∧
        buf0.length = 2 ∧
        G.n + 1 < 2 ^ w ∧ G.m + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
      Assn.list sLLo lLo * Assn.list sLHi lHi * Assn.list sRLo rLo * Assn.list sRHi rHi *
      Assn.list buf buf0
  post := fun ⟨G, D, F, _, _, _, _, _, r⟩ args res =>
    ⨆ (ht : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (outOff : ℕ) (outE : ℕ)
      (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ)
      (a1 : List ℕ) (a2 : List ℕ) (a3 : List ℕ) (a4 : List ℕ) (bf : List ℕ),
      ⌜args = [ht, edst, ekind, lp1, outOff, outE, ref, flip,
                sLLo, sLHi, sRLo, sRHi, buf, r, G.n, G.m] ∧
        a1.length = G.m ∧ a2.length = G.m ∧ a3.length = G.m ∧ a4.length = G.m ∧
        bf.length = 2⌝ *
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4 *
      Assn.list buf bf *
      match solveVertex D (outSorted D) F r with
      | none =>
        ⨆ (rf : List ℕ) (fl : List ℕ),
          ⌜res = 0 ∧ rf.length = G.m ∧ fl.length = G.m⌝ *
          Assn.list ref rf * Assn.list flip fl
      | some F' =>
        ⌜res = 1⌝ * Assn.list ref (refList G.m F') * Assn.list flip (flipList G.m F')

set_option maxHeartbeats 1200000 in
theorem solveVertexProc_meets {w : ℕ} {p : Program} {f seP msP tsP : ℕ}
    (hp : p.procs[f]? = some (solveVertexProc seP msP tsP))
    (hse : Meets w p seP ((solveEdgeSpec w).withCost fun x _ =>
      3200 * edgeWork x.2.1 (outSorted x.2.1) x.2.2.2.2.2.2.2.2.2 - 1800))
    (hms : Meets w p msP ((mergeSiblingSpec w).withCost fun x _ =>
      mergeSiblingCost x.2.1 x.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2
        x.2.2.1 x.2.2.2.1 x.2.2.2.2.1))
    (hts : Meets w p tsP ((trimStackSpec w).withCost fun x _ =>
      trimStackCost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.2.2.2)) :
    Meets w p f ((solveVertexSpec w).withCost fun x _ =>
      3200 * vertexWork x.2.1 (outSorted x.2.1) x.2.2.2.2.2.2.2.2) := by
  sep_enter ⟨G, D, F0, lLo0, lHi0, rLo0, rHi0, buf0, r⟩
    with hG hr_lt hroot hF0 hfresh_r hl1 hl2 hl3 hl4 hbuf0 hnfit hmfit hw
  have hout := outSorted_isOutSorted hG D
  have houtE_len : (outSortedEdges D).length = G.m := length_outSortedEdges hG D
  have hlo_le_hi : start (outSorted D) r ≤ start (outSorted D) (r + 1) := by rw [start_succ]; wr_omega
  have hfresh_v : ∀ e' ∈ outSorted D r, ∀ b, subEdges D e' b → F0.ref b = none := by
    intro e' he' b hb
    obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff r hr_lt e').mp he'
    obtain ⟨hb_lt, hb_back, rfl | ⟨ht', hanc'⟩⟩ := hb
    · exact hfresh_r b hb_lt hb_back (he'_src ▸ Relation.ReflTransGen.refl)
    · have hstep : IsParent D.parentEdge D.edgeSrc r (D.edgeDst e') :=
        ⟨e', D.tree_parent e' he'_lt ht', he'_src⟩
      exact hfresh_r b hb_lt hb_back (Relation.ReflTransGen.head hstep hanc')
  have hrep_nil : StackRep G.m [] lLo0 lHi0 rLo0 rHi0 :=
    ⟨hl1, hl2, hl3, hl4, by simp, fun i hi => by simp at hi⟩
  have hanc_nil : AncStackOk G.m [] := ⟨fun _ h => by simp at h, by simp [stackEdges], fun _ h => by simp [stackEdges] at h⟩
  sep_step -- lo := mem[outOff + r]
  sep_step -- hi := mem[outOff + r + 1]
  have hlo_eq : lo = start (outSorted D) r := by rw [hlo]; exact outSortedOffsets_getElem D (by wr_omega)
  have hhi_eq : hi = start (outSorted D) (r + 1) := by rw [hhi]; exact outSortedOffsets_getElem D (by wr_omega)
  sep_step -- sp := 0
  sep_step -- ok := 1
  sep_step -- lp1e := 0
  wr_set st0 : SolveLoopState :=
    ⟨F0, [], refList G.m F0, flipList G.m F0, lLo0, lHi0, rLo0, rHi0, buf0, 0, 1, 0, 0, 0, 0⟩
  have hfold0 :
      Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list ref (refList G.m F0) * Assn.list flip (flipList G.m F0) *
      Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
      Assn.list buf buf0 =
      solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st0 := rfl
  sep_apply hfold0
  rw [hlo_eq, hhi_eq]
  sep_for
    (fun i (st : SolveLoopState) =>
      ⟨[ht, edst, ekind, lp1, outOff, outE, ref, flip, sLLo, sLHi, sRLo, sRHi, buf,
          r, G.n, G.m, start (outSorted D) r, start (outSorted D) (r + 1),
          st.sp, st.ok, st.lp1e, i, st.ec, st.sp2, st.lpc],
        SolveLoopInv D r F0 [] i st,
        solveLoopCred D r i st,
        [solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st]⟩)
    with st
  · have hdrop_step := drop_outSorted_cred_step D hinv.lo_le hhi_1
    have htake_step := take_outSorted_step D hinv.lo_le hhi_1
    wr_set idx := i - start (outSorted D) r
    have hidx_lt : idx < (outSorted D r).length := by rw [start_succ] at hhi_1; wr_omega
    wr_set ec_v := (outSorted D r)[idx]'hidx_lt
    have hec_mem : ec_v ∈ outSorted D r := List.getElem_mem hidx_lt
    obtain ⟨hec_lt, hec_src⟩ := (hout.mem_iff r hr_lt ec_v).mp hec_mem
    have hW_ec_pos : 1 ≤ edgeWork D (outSorted D) ec_v := edgeWork_pos D (outSorted D) ec_v
    have hunf : solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
        Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
        Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
        Assn.list ref st.rf * Assn.list flip st.fl *
        Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
        Assn.list buf st.bf := rfl
    sep_apply hunf
    sep_step -- if ok == 1
    · obtain ⟨hrf_eq, hfl_eq, hsp_eq, hrep_cur, hmo_cur, hlp1_cur⟩ := hinv.ok1 hcond
      have ⟨hext_cur, hfr_cur, hinv_cur⟩ := mergeOutList_prefix_props hG D hr_lt hF0 hfresh_v hmo_cur
      have hec_not_pref : ec_v ∉ (outSorted D r).take idx := by
        intro hm
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
        have hj_lt : j < idx := by rw [List.length_take, Nat.min_eq_left (le_of_lt hidx_lt)] at hj; exact hj
        rw [List.getElem_take] at hget
        have := (List.nodup_iff_injective_getElem.mp (hout.nodup r hr_lt))
          (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨idx, hidx_lt⟩) hget
        simp at this; wr_omega
      have hdisj_ec_Scur : ∀ b, subEdges D ec_v b → b ∉ stackEdges st.Sc := fun b hb hm => by
        obtain ⟨e', he', hsub⟩ := hinv_cur.edge_subEdges hG hm
        obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff r hr_lt e').mp (List.mem_of_mem_take he')
        exact subEdges_disjoint hG he'_lt hec_lt (he'_src.trans hec_src.symm)
          (fun heq => hec_not_pref (heq ▸ he')) hsub hb
      have hfresh_ec : ∀ b, subEdges D ec_v b → st.Fc.ref b = none := fun b hb => by
        have hnot_pref : ∀ e' ∈ (outSorted D r).take idx, ¬ subEdges D e' b :=
          fun e' he' hb' => by
            obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff r hr_lt e').mp (List.mem_of_mem_take he')
            exact subEdges_disjoint hG he'_lt hec_lt (he'_src.trans hec_src.symm)
              (fun heq => hec_not_pref (heq ▸ he')) hb' hb
        exact (hfr_cur b hnot_pref).1.trans (hfresh_v ec_v hec_mem b hb)
      have hanc_cur : AncStackOk G.m st.Sc :=
        ⟨hinv_cur.nonempty, hinv_cur.nodup, fun x hx => hinv_cur.edge_lt hG hx⟩
      have hi_lt_m : i < G.m := by
        have h1 := start_outSorted_le hG D (show r + 1 ≤ G.n by wr_omega); wr_omega
      sep_step -- ec := mem[outE + i]
      have hec_eq : ec = ec_v := by
        rw [hec]; simp only [show i = start (outSorted D) r + idx by wr_omega]
        exact outSortedEdges_getElem hG D hr_lt hidx_lt
      have hsp_len_eq : st.sp = st.Sc.length := by simpa using hsp_eq
      have hrep_cur' : StackRep G.m st.Sc st.a1 st.a2 st.a3 st.a4 := by simpa using hrep_cur
      have hFc_inv : ForestInv G st.Fc := hinv_cur.forest
      have hbf_l : st.bf.length = 2 := hinv.bf_len
      rw [hrf_eq, hfl_eq, hsp_len_eq, hec_eq]
      sep_step from ⟨G, D, st.Fc, st.Sc, st.a1, st.a2, st.a3, st.a4, st.bf, ec_v⟩
      cases hse_res : solveEdge D (outSorted D) st.Fc (G.n + 1) ec_v with
      | none =>
        simp only [hse_res]
        sep_step -- if sp2 == m + 1 (true)
        sep_step -- ok := 0
        have hmo_next :
            mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
              ((outSorted D r).take (i + 1 - start (outSorted D) r)) = none := by
          rw [htake_step, mergeOutList_append_singleton]
          cases htk : (outSorted D r).take idx with
          | nil =>
            have hF0_eq : st.Fc = F0 := by
              change mergeOutList D _ F0 ((outSorted D r).take idx) = some (st.Fc, st.Sc) at hmo_cur
              rw [htk] at hmo_cur; simp [mergeOutList] at hmo_cur; exact hmo_cur.1.symm
            rw [← hF0_eq]; exact hse_res
          | cons _ _ =>
            change mergeOutList D _ F0 ((outSorted D r).take idx) = some (st.Fc, st.Sc) at hmo_cur
            rw [htk] at hmo_cur; simp [hmo_cur, hse_res]
        wr_set st' : SolveLoopState :=
          ⟨st.Fc, st.Sc, rf, fl, a1, a2, a3, a4, bf, st.Sc.length, 0, st.lp1e,
            ec_v, G.m + 1, st.lpc⟩
        have hfold' :
            Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
            Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
            Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
            Assn.list ref rf * Assn.list flip fl *
            Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4 *
            Assn.list buf bf =
            solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
        sep_apply hfold'
        sep_step -- skip
        · simp only [solveLoopCred, st', hcond, ↓reduceIte, Nat.zero_ne_one]
          rw [hdrop_step]; push_cast; wr_omega
        · exact ⟨by wr_omega, by wr_omega, by assumption, by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, Or.inl rfl,
            (fun h0 => by simp [st'] at h0), fun _ => hmo_next⟩
      | some pe =>
        rcases pe with ⟨Fe, Se⟩
        simp only [hse_res]
        have hse_spec := solveEdge_spec hG hout (G.n + 1) st.Fc ec_v hec_lt (by wr_omega)
          hinv_cur.forest hfresh_ec
        rw [hse_res] at hse_spec
        obtain ⟨hext_e, hfr_e, hinv_e⟩ := hse_spec
        have hdisj_Se_cur : ∀ x ∈ stackEdges Se, x ∉ stackEdges st.Sc := fun x hx => by
          obtain ⟨e0, he0, hsub⟩ := hinv_e.edge_subEdges hG hx
          rw [List.mem_singleton.mp he0] at hsub
          exact hdisj_ec_Scur x hsub
        have hsp2_le_m : st.Sc.length + Se.length ≤ G.m := by
          have hne' : ∀ Q ∈ Se ++ st.Sc, Q.L ≠ [] ∨ Q.R ≠ [] := fun Q hQ => by
            rcases List.mem_append.mp hQ with h1 | h2
            · exact hinv_e.nonempty Q h1
            · exact hinv_cur.nonempty Q h2
          have hnd' : (stackEdges (Se ++ st.Sc)).Nodup := by
            unfold stackEdges; rw [List.flatMap_append]
            exact List.nodup_append.mpr ⟨hinv_e.nodup, hinv_cur.nodup,
              fun x hx y hy heq => hdisj_Se_cur x hx (heq ▸ hy)⟩
          have hlt' : ∀ x ∈ stackEdges (Se ++ st.Sc), x < G.m := fun x hx => by
            unfold stackEdges at hx; rw [List.flatMap_append, List.mem_append] at hx
            rcases hx with h1 | h2
            · exact hinv_e.edge_lt hG h1
            · exact hinv_cur.edge_lt hG h2
          have hle := stack_length_le_of_nodup hne' hnd' hlt'
          simp only [List.length_append] at hle; wr_omega
        sep_step -- if sp2 == m + 1 (false)
        sep_step -- if i == lo
        · have hidx0 : idx = 0 := by wr_omega
          have hmo_idx : mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
              ((outSorted D r).take idx) = some (st.Fc, st.Sc) := hmo_cur
          have hSc_nil : st.Sc = [] := by
            rw [hidx0, List.take_zero] at hmo_idx
            simp [mergeOutList] at hmo_idx; exact hmo_idx.2
          have hF0_eq : st.Fc = F0 := by
            rw [hidx0, List.take_zero] at hmo_idx
            simp [mergeOutList] at hmo_idx; exact hmo_idx.1.symm
          have hmo_next :
              mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
                ((outSorted D r).take (i + 1 - start (outSorted D) r)) = some (Fe, Se) := by
            rw [htake_step, show i - start (outSorted D) r = 0 from hidx0,
              List.take_zero, List.nil_append, ← hF0_eq]
            simp only [mergeOutList, hse_res, List.foldlM_nil]
            rfl
          sep_step -- lp1e := mem[lp1 + ec]
          sep_step -- sp := sp2
          have hrep_next : StackRep G.m (Se ++ []) a1 a2 a3 a4 := by
            simpa [hSc_nil] using ‹StackRep G.m (Se ++ st.Sc) a1 a2 a3 a4›
          have hlp1_val : lp1e = D.lowpt ec_v := by simpa [lowptList] using hlp1e
          wr_set st' : SolveLoopState :=
            ⟨Fe, Se, refList G.m Fe, flipList G.m Fe, a1, a2, a3, a4, bf,
              Se.length, 1, D.lowpt ec_v, ec_v, Se.length, st.lpc⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
              Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
              Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
              Assn.list ref (refList G.m Fe) * Assn.list flip (flipList G.m Fe) *
              Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4 *
              Assn.list buf bf =
              solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
          sep_apply hfold'
          rw [hlp1_val, h_1, show st.Sc.length + Se.length = Se.length by simp [hSc_nil]]
          sep_step -- skip
          · simp only [solveLoopCred, st', hcond, ↓reduceIte, hSc_nil, stackPot, stackEdges,
              List.flatMap_nil, List.length_nil]
            rw [hdrop_step]; push_cast; wr_omega
          · refine ⟨by wr_omega, by wr_omega, length_refList _ _, length_flipList _ _,
              hrep_next.1, hrep_next.2.1, hrep_next.2.2.1, hrep_next.2.2.2.1, by assumption,
              Or.inr rfl, fun _ => ⟨rfl, rfl, by simp [st'], hrep_next, hmo_next, fun _ => ?_⟩,
              (fun h0 => by simp [st'] at h0)⟩
            simp only [st', ec_v, hidx0]
        · have hidx_pos : 0 < idx := by wr_omega
          have hlp1e_eq : st.lp1e = D.lowpt ((outSorted D r)[0]'(by wr_omega)) := hlp1_cur hidx_pos
          have hpref_cons : ∃ rest, (outSorted D r).take idx =
              (outSorted D r)[0]'(by wr_omega) :: rest := by
            cases htk : (outSorted D r).take idx with
            | nil =>
              have := congrArg List.length htk
              rw [List.length_take, Nat.min_eq_left (le_of_lt hidx_lt), List.length_nil] at this; wr_omega
            | cons a rest =>
              have ha : a = (outSorted D r)[0]'(by wr_omega) := by
                have := congrArg (fun l => l[0]?) htk
                simp [List.getElem?_take_of_lt hidx_pos,
                  List.getElem?_eq_getElem (by wr_omega : 0 < (outSorted D r).length)] at this
                exact this.symm
              exact ⟨rest, by rw [← ha]⟩
          sep_step -- lpc := mem[lp1 + ec]
          have hlpc_eq : lpc = D.lowpt ec_v := by simpa [lowptList] using hlpc
          have hSc_ne := hinv_cur.nonempty
          have hSc_so := hinv_cur.sorted
          have hSc_nd := hinv_cur.nodup
          have hSc_lt : ∀ x ∈ stackEdges st.Sc, x < G.m := fun x hx => hinv_cur.edge_lt hG hx
          have hSe_ne := hinv_e.nonempty
          have hSe_so := hinv_e.sorted
          have hSe_nd := hinv_e.nodup
          have hSe_lt : ∀ x ∈ stackEdges Se, x < G.m := fun x hx => hinv_e.edge_lt hG hx
          have hdisj_ca : ∀ x ∈ stackEdges st.Sc, x ∉ stackEdges [] := fun _ _ h => by simp [stackEdges] at h
          have hdisj_ea : ∀ x ∈ stackEdges Se, x ∉ stackEdges [] := fun _ _ h => by simp [stackEdges] at h
          have hrep_ms : StackRep G.m (Se ++ st.Sc ++ []) a1 a2 a3 a4 := by
            simpa using ‹StackRep G.m (Se ++ st.Sc) a1 a2 a3 a4›
          rw [hlpc_eq]
          sep_step from ⟨G, D, Fe, st.Sc, Se, [], a1, a2, a3, a4, bf, st.lp1e, D.lowpt ec_v⟩
          cases hms_res : mergeSibling D st.lp1e (D.lowpt ec_v) Fe st.Sc Se with
          | none =>
            simp only [hms_res]
            have hms_cost := mergeSiblingCost_pot_none D st.lp1e (D.lowpt ec_v) hms_res
            have hmo_next :
                mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
                  ((outSorted D r).take (i + 1 - start (outSorted D) r)) = none := by
              rw [htake_step, mergeOutList_append_singleton]
              obtain ⟨rest, htk⟩ := hpref_cons
              change mergeOutList D _ F0 ((outSorted D r).take idx) = some (st.Fc, st.Sc) at hmo_cur
              rw [htk] at hmo_cur
              rw [show (outSorted D r).take (i - start (outSorted D) r) = _ from htk]
              simp only [hmo_cur, hse_res, ← hlp1e_eq, hms_res]
            sep_step -- if sp == m + 1 (true)
            sep_step -- ok := 0
            wr_set st' : SolveLoopState :=
              ⟨Fe, st.Sc, rf, fl, a1_1, a2_1, a3_1, a4_1, bf_1, G.m + 1, 0, st.lp1e,
                ec_v, st.Sc.length + Se.length, D.lowpt ec_v⟩
            have hfold' :
                Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
                Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
                Assn.list ref rf * Assn.list flip fl *
                Assn.list sLLo a1_1 * Assn.list sLHi a2_1 * Assn.list sRLo a3_1 * Assn.list sRHi a4_1 *
                Assn.list buf bf_1 =
                solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
            sep_apply hfold'
            sep_step -- skip
            · simp only [solveLoopCred, st', hcond, ↓reduceIte, Nat.zero_ne_one]
              rw [hdrop_step]; push_cast; wr_omega
            · exact ⟨by wr_omega, by wr_omega, by assumption, by assumption, by assumption, by assumption,
                by assumption, by assumption, by assumption, Or.inl rfl,
                (fun h0 => by simp [st'] at h0), fun _ => hmo_next⟩
          | some pm =>
            rcases pm with ⟨Fnext, Snext⟩
            simp only [hms_res]
            have hms_cost := mergeSiblingCost_pot_some D st.lp1e (D.lowpt ec_v) hms_res
            have hmo_next :
                mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
                  ((outSorted D r).take (i + 1 - start (outSorted D) r)) = some (Fnext, Snext) := by
              rw [htake_step, mergeOutList_append_singleton]
              obtain ⟨rest, htk⟩ := hpref_cons
              change mergeOutList D _ F0 ((outSorted D r).take idx) = some (st.Fc, st.Sc) at hmo_cur
              rw [htk] at hmo_cur
              rw [show (outSorted D r).take (i - start (outSorted D) r) = _ from htk]
              simp only [hmo_cur, hse_res, ← hlp1e_eq, hms_res]
            have ⟨_, _, hinv_next⟩ := mergeOutList_prefix_props hG D hr_lt hF0 hfresh_v hmo_next
            have hsp_next_le : Snext.length ≤ G.m := by
              have := stack_length_le_of_nodup hinv_next.nonempty hinv_next.nodup
                (fun x hx => hinv_next.edge_lt hG hx)
              wr_omega
            sep_step -- if sp == m + 1 (false)
            have hrep_next : StackRep G.m (Snext ++ []) a1_1 a2_1 a3_1 a4_1 := by assumption
            wr_set st' : SolveLoopState :=
              ⟨Fnext, Snext, refList G.m Fnext, flipList G.m Fnext, a1_1, a2_1, a3_1, a4_1, bf_1,
                [].length + Snext.length, 1, st.lp1e, ec_v, st.Sc.length + Se.length, D.lowpt ec_v⟩
            have hfold' :
                Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
                Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
                Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
                Assn.list ref (refList G.m Fnext) * Assn.list flip (flipList G.m Fnext) *
                Assn.list sLLo a1_1 * Assn.list sLHi a2_1 * Assn.list sRLo a3_1 * Assn.list sRHi a4_1 *
                Assn.list buf bf_1 =
                solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
            sep_apply hfold'
            sep_step -- skip
            · simp only [solveLoopCred, st', hcond, ↓reduceIte]
              rw [hdrop_step]; push_cast; wr_omega
            · exact ⟨by wr_omega, by wr_omega, length_refList _ _, length_flipList _ _,
                hrep_next.1, hrep_next.2.1, hrep_next.2.2.1, hrep_next.2.2.2.1, by assumption,
                Or.inr rfl, fun _ => ⟨rfl, rfl, by simp [st'], hrep_next, hmo_next, fun _ => hlp1e_eq⟩,
                (fun h0 => by simp [st'] at h0)⟩
    · have hok0 : st.ok = 0 := by have := hinv.ok_bin; wr_omega
      have hmo_next :
          mergeOutList D (fun F' e' => solveEdge D (outSorted D) F' (G.n + 1) e') F0
            ((outSorted D r).take (i + 1 - start (outSorted D) r)) = none := by
        rw [htake_step]
        exact mergeOutList_none_append_singleton D _ F0 _ _ (hinv.ok0 hok0)
      wr_set st' : SolveLoopState := st
      have hfold' :
          Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
          Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
          Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
          Assn.list ref st.rf * Assn.list flip st.fl *
          Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
          Assn.list buf st.bf =
          solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st' := rfl
      sep_apply hfold'
      sep_step -- skip
      · simp only [solveLoopCred, st', hok0, Nat.zero_ne_one, ↓reduceIte]
        rw [hdrop_step]; push_cast; wr_omega
      · exact ⟨by wr_omega, by wr_omega, hinv.rf_len, hinv.fl_len, hinv.a1_len, hinv.a2_len,
          hinv.a3_len, hinv.a4_len, hinv.bf_len, Or.inl hok0,
          (fun h1 => absurd (hok0.symm.trans h1) (by decide)), fun _ => hmo_next⟩
  · have hunf : solveLoopMem ht edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf D st =
        Assn.list ht (heightList D) * Assn.list edst (edgeDstList D) *
        Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
        Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
        Assn.list ref st.rf * Assn.list flip st.fl *
        Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
        Assn.list buf st.bf := rfl
    sep_apply hunf
    have htake_all : (outSorted D r).take (start (outSorted D) (r + 1) - start (outSorted D) r) =
        outSorted D r := by rw [start_succ, Nat.add_sub_cancel_left, List.take_length]
    have hdrop_nil : (outSorted D r).drop (start (outSorted D) (r + 1) - start (outSorted D) r) = [] := by
      rw [start_succ, Nat.add_sub_cancel_left, List.drop_length]
    sep_step -- if ok == 0
    · have hmo_none := hinv.ok0 hcond
      rw [htake_all] at hmo_none
      have hsv_eq : solveVertex D (outSorted D) F0 r = none := by
        simp [solveVertex, hmo_none]
      sep_run
      rw [hsv_eq]
      sep_entail
      all_goals first
        | (simp only [solveLoopCred]; wr_omega)
        | exact hinv.a1_len | exact hinv.a2_len | exact hinv.a3_len | exact hinv.a4_len
        | exact hinv.bf_len | exact hinv.rf_len | exact hinv.fl_len
    · have hok1 : st.ok = 1 := by have := hinv.ok_bin; wr_omega
      obtain ⟨hrf_eq, hfl_eq, hsp_eq, hrep_cur, hmo_cur, _⟩ := hinv.ok1 hok1
      have ⟨_, _, hinv_cur⟩ := mergeOutList_prefix_props hG D hr_lt hF0 hfresh_v hmo_cur
      have hts_sort := hinv_cur.sorted
      have hts_ch := hinv_cur.chains
      have hts_nd := hinv_cur.nodup
      have hts_lt : ∀ x ∈ stackEdges st.Sc, x < G.m := fun x hx => hinv_cur.edge_lt hG hx
      rw [htake_all] at hmo_cur
      obtain ⟨F2, S2, hts_eq⟩ : ∃ F2 S2, trimStack D 0 st.Fc st.Sc = (F2, S2) := ⟨_, _, rfl⟩
      have hsv_eq : solveVertex D (outSorted D) F0 r = some F2 := by
        simp [solveVertex, hmo_cur, hts_eq]
      rw [hrf_eq, hfl_eq, hsp_eq]
      sep_step from ⟨G, D, st.Fc, st.Sc, [], st.a1, st.a2, st.a3, st.a4, 0⟩
      sep_run
      rw [hsv_eq, hts_eq]
      sep_entail
      all_goals first
        | exact ‹StackRep G.m _ lLo' lHi' rLo' rHi'›.1
        | exact ‹StackRep G.m _ lLo' lHi' rLo' rHi'›.2.1
        | exact ‹StackRep G.m _ lLo' lHi' rLo' rHi'›.2.2.1
        | exact ‹StackRep G.m _ lLo' lHi' rLo' rHi'›.2.2.2.1
        | exact hinv.bf_len
        | (have htc := trimStackCost_pot D st.Fc st.Sc 0
           rw [hts_eq] at htc; dsimp only at htc
           simp only [solveLoopCred, hdrop_nil, List.map_nil, List.sum_nil, hok1, ↓reduceIte]
           wr_omega)
  · have hsum_w := sum_work_minus_ten D (outSorted D r)
    have hspan : start (outSorted D) (r + 1) - start (outSorted D) r = (outSorted D r).length := by
      rw [start_succ, Nat.add_sub_cancel_left]
    simp only [solveLoopCred, st0, Nat.sub_self, List.drop_zero, ↓reduceIte,
      stackPot, stackEdges, List.flatMap_nil, List.length_nil, vertexWork]
    rw [hspan]; wr_omega
  · exact ⟨le_rfl, hlo_le_hi, length_refList _ _, length_flipList _ _, hl1, hl2, hl3, hl4, hbuf0,
      Or.inr rfl, fun _ => ⟨rfl, rfl, by simp [st0], by simpa [st0] using hrep_nil,
        by simp [st0, mergeOutList], fun h0 => by wr_omega⟩,
      fun h0 => by simp [st0] at h0⟩

/-! ## 4. `resolveSideProc` (linear-time sign-forest evaluation) -/

/-- Distance from `x` to its root in `F` (bounded by fuel `k`). -/
def distToRootAux (F : SignForest) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x =>
    match F.ref x with
    | none => 0
    | some p => 1 + distToRootAux F k p

/-- Distance from `x` to its root in `F`. -/
def distToRoot (m : ℕ) (F : SignForest) (x : ℕ) : ℕ :=
  distToRootAux F (m + 1) x

theorem distToRootAux_eq_of_reaches {F : SignForest} {r : ℕ} :
    ∀ {k₁ k₂ x}, F.ReachesRootTo r k₁ x → k₁ ≤ k₂ →
      distToRootAux F k₁ x = distToRootAux F k₂ x
  | 0, _, _, h, _ => False.elim h
  | _ + 1, 0, _, _, hle => by wr_omega
  | k₁ + 1, k₂ + 1, x, h, hle => by
    simp only [SignForest.ReachesRootTo] at h
    simp only [distToRootAux]
    cases href : F.ref x with
    | none => rfl
    | some p =>
      rw [href] at h
      dsimp only
      congr 1
      exact distToRootAux_eq_of_reaches (k₁ := k₁) (k₂ := k₂) h (by wr_omega)

theorem distToRoot_lt_of_ref {G : Graph} {F : SignForest} (hF : ForestInv G F) {x p : ℕ}
    (hxp : F.ref x = some p) : distToRoot G.m F p < distToRoot G.m F x := by
  have hx_lt := (hF.ref_lt x p hxp).1
  obtain ⟨r, _, hreach⟩ := hF.reaches x hx_lt
  simp only [SignForest.ReachesRootTo, hxp] at hreach
  unfold distToRoot
  conv_rhs => simp only [distToRootAux, hxp]
  rw [distToRootAux_eq_of_reaches hreach (Nat.le_succ G.m)]
  rw [Nat.succ_eq_add_one]
  wr_omega

/-- Partial resolution invariant: every entry of `sd` is either unresolved (`2`) or equals the
exact resolved side `(F.Eval (m + 1) i).toNat`. -/
def SidePartial (m : ℕ) (F : SignForest) (sd : List ℕ) : Prop :=
  sd.length = m ∧ ∀ i < m, sd.getD i 0 = 2 ∨ sd.getD i 0 = (F.Eval (m + 1) i).toNat

/-- Number of unresolved entries (`= 2`) in `sd`. -/
def unresCnt (sd : List ℕ) : ℕ :=
  (sd.filter fun v => v == 2).length

theorem unresCnt_replicate_two (m : ℕ) : unresCnt (List.replicate m 2) = m := by
  induction m with
  | zero => rfl
  | succ m _ => simp [unresCnt, List.replicate_succ]

theorem unresCnt_le_length (sd : List ℕ) : unresCnt sd ≤ sd.length :=
  List.length_filter_le _ _

/-- Setting an entry that was `2` to a value `≠ 2` decreases `unresCnt` by exactly `1`. -/
theorem unresCnt_set_resolve {sd : List ℕ} {x v : ℕ} (hx : x < sd.length)
    (hwas : sd[x]'hx = 2) (hv : v ≠ 2) :
    unresCnt (sd.set x v) + 1 = unresCnt sd := by
  induction sd generalizing x with
  | nil => simp at hx
  | cons a as ih =>
    cases x with
    | zero =>
      simp only [List.getElem_cons_zero] at hwas
      rw [hwas]; simp [unresCnt, beq_false_of_ne hv]
    | succ x =>
      simp only [List.getElem_cons_succ] at hwas
      have hrec := ih (by simpa using hx) hwas
      unfold unresCnt at hrec ⊢
      simp only [List.set_cons_succ, List.filter_cons]
      by_cases ha : (a == 2) = true
      · simp only [ha, ↓reduceIte, List.length_cons]; wr_omega
      · simp only [if_neg ha]; wr_omega

/-- If `path` is duplicate-free and every `x ∈ path` has `x < sd.length` and `sd[x] = 2`, then
`path.length ≤ unresCnt sd`. -/
theorem nodup_le_unresCnt {sd path : List ℕ} (hnd : path.Nodup)
    (hmem : ∀ x ∈ path, x < sd.length ∧ sd.getD x 0 = 2) :
    path.length ≤ unresCnt sd := by
  have hcard1 : path.toFinset.card = path.length := List.toFinset_card_of_nodup hnd
  have hsub : path.toFinset ⊆ (Finset.range sd.length).filter (fun i => sd.getD i 0 = 2) := by
    intro x hx
    have ⟨hlt, h2⟩ := hmem x (List.mem_toFinset.mp hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h2⟩
  have hcard2 : ((Finset.range sd.length).filter (fun i => sd.getD i 0 = 2)).card = unresCnt sd := by
    clear hnd hmem hcard1 hsub path
    induction sd with
    | nil => simp [unresCnt]
    | cons a as ih =>
      have h0_not : (0 : ℕ) ∉ (Finset.range as.length).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        simp
      have hmap : ((Finset.range as.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          (fun i => (a :: as).getD i 0 = 2) =
          ((Finset.range as.length).filter fun i => as.getD i 0 = 2).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, h2⟩; exact ⟨j, ⟨hj, h2⟩, rfl⟩
        · rintro ⟨j, ⟨hj, h2⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, h2⟩
      have hstep : ((Finset.range (as.length + 1)).filter fun i => (a :: as).getD i 0 = 2).card =
          (if a = 2 then 1 else 0) + ((Finset.range as.length).filter fun i => as.getD i 0 = 2).card := by
        rw [Finset.range_add_one', Finset.filter_insert]
        simp only [List.getD_cons_zero]
        by_cases ha : a = 2
        · simp only [ha, ↓reduceIte]
          rw [ha] at hmap
          rw [Finset.card_insert_of_notMem (fun hm => h0_not (Finset.mem_filter.mp hm).1),
            hmap, Finset.card_map]; wr_omega
        · simp only [ha, ↓reduceIte]
          rw [hmap, Finset.card_map]; wr_omega
      rw [List.length_cons, hstep, ih]
      by_cases ha : a = 2
      · simp [unresCnt, ha]; wr_omega
      · simp [unresCnt, ha, beq_false_of_ne ha]
  rw [← hcard1, ← hcard2]
  exact Finset.card_le_card hsub

/-- Chain property of the walk path `path` built by the first `while` loop of `resolveSideProc`. -/
def WalkPath (m : ℕ) (F : SignForest) (sd : List ℕ) (b cur : ℕ) (path : List ℕ) : Prop :=
  (∀ x ∈ path, x < m ∧ sd.getD x 0 = 2) ∧
  (∀ j (hj : j + 1 < path.length), F.ref path[j] = some path[j + 1]) ∧
  (path = [] → cur = b) ∧
  (∀ hne : path ≠ [], path[0]'(List.length_pos_of_ne_nil hne) = b ∧
    match F.ref (path.getLast hne) with
    | none => cur = m
    | some p => cur = p)

theorem walkPath_nodup_and_gt {G : Graph} {F : SignForest} (hF : ForestInv G F)
    {sd : List ℕ} {b cur : ℕ} {path : List ℕ} (hw : WalkPath G.m F sd b cur path) :
    path.Nodup ∧ (cur < G.m → ∀ x ∈ path, distToRoot G.m F cur < distToRoot G.m F x) := by
  have hstep : ∀ j (hj : j + 1 < path.length),
      distToRoot G.m F path[j + 1] < distToRoot G.m F path[j] := fun j hj =>
    distToRoot_lt_of_ref hF (hw.2.1 j hj)
  have hdec : ∀ i j (hi : i < path.length) (hj : j < path.length), i < j →
      distToRoot G.m F path[j] < distToRoot G.m F path[i] := by
    intro i j hi hj hij
    induction j with
    | zero => wr_omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact lt_trans (hstep j hj) (ih (by wr_omega) hlt)
      · exact hstep i hj
  refine ⟨List.nodup_iff_injective_getElem.mpr fun i j hij => ?_, fun hcur x hx => ?_⟩
  · dsimp only at hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := hdec i.1 j.1 i.2 j.2 hlt; rw [hij] at this; wr_omega
    · have := hdec j.1 i.1 j.2 i.2 hgt; rw [hij] at this; wr_omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hne : path ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    have hlast := (hw.2.2.2 hne).2
    have hcur_lt_last : distToRoot G.m F cur < distToRoot G.m F (path.getLast hne) := by
      cases href : F.ref (path.getLast hne) with
      | none => rw [href] at hlast; wr_omega
      | some p => rw [href] at hlast; subst hlast; exact distToRoot_lt_of_ref hF href
    rw [List.getLast_eq_getElem] at hcur_lt_last
    rcases Nat.lt_or_eq_of_le (show j ≤ path.length - 1 by wr_omega) with hlt | heq
    · exact lt_trans hcur_lt_last (hdec j (path.length - 1) hj (by wr_omega) hlt)
    · simp only [heq]; exact hcur_lt_last

wram_def resolveSideProc (fillP : ℕ) (ref, flip, side, stk, m) {
  r := fillP(side, m, 2)
  for b in 0 .. m {
    top := 0
    cur := b
    go := 1
    while go {
      if cur < m {
        s := mem[side + cur]
        if s == 2 {
          mem[stk + top] := cur
          top := top + 1
          cur := mem[ref + cur]
          skip
        } else {
          val := s
          go := 0
          skip
        }
      } else {
        val := 0
        go := 0
        skip
      }
    }
    while top {
      top := top - 1
      x := mem[stk + top]
      p := mem[ref + x]
      if p < m {
        fl := mem[flip + x]
        if fl == 1 {
          val := 1 - val
        } else {
          skip
        }
      } else {
        val := 0
      }
      mem[side + x] := val
      skip
    }
    skip
  }
  return 0
}

/-- Specification of `resolveSideProc`: computes `sideList G.m (F.Eval (G.m + 1))` in `O(m + 1)` time. -/
def resolveSideSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => SignForest × List ℕ × List ℕ) where
  pre := fun ⟨G, F, sd0, stk0⟩ args =>
    ⨆ (ref : ℕ) (flip : ℕ) (side : ℕ) (stk : ℕ),
      ⌜args = [ref, flip, side, stk, G.m] ∧ ForestInv G F ∧
        sd0.length = G.m ∧ stk0.length = G.m ∧ G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
      Assn.list side sd0 * Assn.list stk stk0
  post := fun ⟨G, F, _, _⟩ args res =>
    ⨆ (ref : ℕ) (flip : ℕ) (side : ℕ) (stk : ℕ) (stk1 : List ℕ),
      ⌜args = [ref, flip, side, stk, G.m] ∧ res = 0 ∧ stk1.length = G.m⌝ *
      Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
      Assn.list side (sideList G.m (F.Eval (G.m + 1))) * Assn.list stk stk1

/-- State for the first `while go` loop in `resolveSideProc`. -/
structure WalkState where
  cur : ℕ
  go : ℕ
  path : List ℕ
  stka : List ℕ
  s : ℕ
  val : ℕ

/-- Invariant for the first `while go` loop in `resolveSideProc`. -/
structure WalkInv {G : Graph} (F : SignForest) (sd : List ℕ) (b : ℕ) (st : WalkState) : Prop where
  stk_len : st.stka.length = G.m
  stk_take : st.stka.take st.path.length = st.path
  walk : WalkPath G.m F sd b st.cur st.path
  cur_le : st.cur ≤ G.m
  go_bin : st.go = 0 ∨ st.go = 1
  done : st.go = 0 → st.cur = G.m ∨ (st.cur < G.m ∧ sd.getD st.cur 0 ≠ 2)
  val_done : st.go = 0 → if st.cur < G.m then st.val = sd.getD st.cur 0 else st.val = 0

/-- State for the second `while top` loop in `resolveSideProc`. -/
structure PopState where
  top : ℕ
  val : ℕ
  sd : List ℕ
  x : ℕ
  p : ℕ
  fl : ℕ

/-- Invariant for the second `while top` loop in `resolveSideProc`. -/
structure PopInv {G : Graph} (F : SignForest) (sd0 : List ℕ) (path : List ℕ) (cur : ℕ)
    (st : PopState) : Prop where
  top_le : st.top ≤ path.length
  partial_ok : SidePartial G.m F st.sd
  unres_eq : unresCnt st.sd + (path.length - st.top) = unresCnt sd0
  preserved : ∀ i < G.m, sd0.getD i 0 ≠ 2 → st.sd.getD i 0 = sd0.getD i 0
  unvisited : ∀ j (_hj : j < st.top), st.sd.getD (path[j]'(by wr_omega)) 0 = 2
  resolved : ∀ j (_hj : st.top ≤ j) (hj2 : j < path.length),
    st.sd.getD (path[j]'hj2) 0 = (F.Eval (G.m + 1) (path[j]'hj2)).toNat
  val_ok : ∀ hpos : 0 < st.top,
    match F.ref (path[st.top - 1]'(by wr_omega)) with
    | none => True
    | some q => st.val = (F.Eval (G.m + 1) q).toNat

/-- Outer loop invariant for `resolveSideProc`. -/
structure ResolveInv (G : Graph) (F : SignForest) (b : ℕ) (sd stka : List ℕ) : Prop where
  b_le : b ≤ G.m
  part : SidePartial G.m F sd
  prev_ok : ∀ i < b, sd.getD i 0 = (F.Eval (G.m + 1) i).toNat
  stk_len : stka.length = G.m

/-- Owned memory atom for the first `while go` loop of `resolveSideProc`. -/
def walkMem (ref flip side stk m : ℕ) (F : SignForest) (sd : List ℕ) (wst : WalkState) : Assn :=
  Assn.list ref (refList m F) * Assn.list flip (flipList m F) *
  Assn.list side sd * Assn.list stk wst.stka

/-- Owned memory atom for the second `while top` loop of `resolveSideProc`. -/
def popMem (ref flip side stk m : ℕ) (F : SignForest) (stka : List ℕ) (pst : PopState) : Assn :=
  Assn.list ref (refList m F) * Assn.list flip (flipList m F) *
  Assn.list side pst.sd * Assn.list stk stka

set_option maxHeartbeats 1200000 in
theorem resolveSideProc_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (resolveSideProc fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((resolveSideSpec w).withCost fun x _ => 550 * x.1.m + 200) := by
  sep_enter ⟨G, F, sd0, stk0⟩ with hF hsd0 hstk0 hmfit hw
  sep_step -- fillP(side, m, 2)
  sep_for
    (fun b (t : List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[ref, flip, side, stk, G.m, 0, b, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1,
          t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1,
          t.2.2.2.2.2.2.2.2.2],
        ResolveInv G F b t.1 t.2.1,
        250 * (G.m - b) + 250 * unresCnt t.1 + 100,
        [Assn.list ref (refList G.m F), Assn.list flip (flipList G.m F),
          Assn.list side t.1, Assn.list stk t.2.1]⟩)
    with ⟨sd, stka, top0, cur0, go0, s0, val0, x0, p0, fl0⟩
  · -- Body of `for b in 0 .. m`
    have hb_le := hinv.b_le; have hpart := hinv.part
    have hprev_ok := hinv.prev_ok; have hstka_len := hinv.stk_len
    have hsd_len : sd.length = G.m := hpart.1
    sep_step -- top := 0
    sep_step -- cur := b
    sep_step -- go := 1
    wr_set wst0 : WalkState := ⟨b, 1, [], stka, s0, val0⟩
    have hwinv0 : WalkInv F sd b wst0 :=
      ⟨hstka_len, by simp [wst0],
       ⟨fun _ h => by simp [wst0] at h, fun _ h => by simp [wst0] at h,
        fun _ => rfl, fun h => absurd rfl h⟩,
       by wr_omega, Or.inr rfl, fun h0 => by simp [wst0] at h0, fun h0 => by simp [wst0] at h0⟩
    have hfold_w0 :
        Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
        Assn.list side sd * Assn.list stk stka =
        walkMem ref flip side stk G.m F sd wst0 := rfl
    sep_apply hfold_w0
    sep_while
      (fun (wst : WalkState) =>
        ⟨[ref, flip, side, stk, G.m, 0, b, wst.path.length, wst.cur, wst.go, wst.s, wst.val, x0, p0, fl0],
          WalkInv F sd b wst,
          (250 * (G.m - b) + 250 * unresCnt sd + (if wst.go = 1 then 60 else 0) + 10 : ℤ) - 60 * wst.path.length,
          [walkMem ref flip side stk G.m F sd wst]⟩)
      (fun wst => if wst.go = 1 then (if wst.cur < G.m then distToRoot G.m F wst.cur + 2 else 1) else 0)
      from wst0 with wst
    · have hgo1 : wst.go = 1 := by have := hinv_1.go_bin; wr_omega
      have ⟨hnd_p, hgt_p⟩ := walkPath_nodup_and_gt hF hinv_1.walk
      have hlen_le_u : wst.path.length ≤ unresCnt sd :=
        nodup_le_unresCnt hnd_p fun x hx =>
          let ⟨hlt, h2⟩ := hinv_1.walk.1 x hx; ⟨by wr_omega, h2⟩
      have hstk_l : wst.stka.length = G.m := hinv_1.stk_len
      have hunf_w : walkMem ref flip side stk G.m F sd wst =
          Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
          Assn.list side sd * Assn.list stk wst.stka := rfl
      sep_apply hunf_w
      sep_step -- if cur < m
      · sep_step -- s := mem[side + cur]
        have hs_eq : s = sd.getD wst.cur 0 := by rw [hs, List.getD_eq_getElem _ _ (by wr_omega)]
        sep_step -- if s == 2
        · have hcur2 : sd.getD wst.cur 0 = 2 := by rw [← hs_eq]; exact hcond_2
          have hcur_not : wst.cur ∉ wst.path := fun hm => by
            have := hgt_p hcond_1 wst.cur hm; wr_omega
          have hpath'_nd : (wst.path ++ [wst.cur]).Nodup :=
            List.nodup_append.mpr ⟨hnd_p, List.nodup_singleton _, fun x hx y hy heq => by
              rw [List.mem_singleton.mp hy] at heq; subst heq; exact hcur_not hx⟩
          have hlen_lt_u : wst.path.length + 1 ≤ unresCnt sd := by
            have := nodup_le_unresCnt (sd := sd) hpath'_nd fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · have ⟨hlt, h2'⟩ := hinv_1.walk.1 x h1; exact ⟨by wr_omega, h2'⟩
              · rw [List.mem_singleton.mp h2]; exact ⟨by wr_omega, hcur2⟩
            simpa using this
          have htop_lt_m : wst.path.length < G.m := by
            have := unresCnt_le_length sd; wr_omega
          sep_step -- mem[stk + top] := cur
          sep_step -- top := top + 1
          sep_step -- cur := mem[ref + cur]
          have hnxt_eq : cur = (F.ref wst.cur).getD G.m := by
            simpa [refList] using hcur
          have hnxt_le : cur ≤ G.m := by
            rw [hnxt_eq]
            cases href : F.ref wst.cur with
            | none => simp
            | some p => have := (hF.ref_lt wst.cur p href).2; simp; wr_omega
          have hstk_take' : (wst.stka.set wst.path.length wst.cur).take (wst.path.length + 1) =
              wst.path ++ [wst.cur] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega), List.getElem_set_self,
              Option.toList_some, List.take_set_of_le (le_rfl), hinv_1.stk_take]
          have hwalk' : WalkPath G.m F sd b cur (wst.path ++ [wst.cur]) := by
            refine ⟨fun x hx => ?_, fun j hj => ?_, fun h0 => by simp at h0, fun hne => ⟨?_, ?_⟩⟩
            · rcases List.mem_append.mp hx with h1 | h2
              · exact hinv_1.walk.1 x h1
              · rw [List.mem_singleton.mp h2]; exact ⟨hcond_1, hcur2⟩
            · simp only [List.length_append, List.length_singleton] at hj
              by_cases hjm : j + 1 < wst.path.length
              · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left hjm]
                exact hinv_1.walk.2.1 j hjm
              · have hj_eq : j = wst.path.length - 1 := by wr_omega
                have hne0 : wst.path ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
                rw [List.getElem_append_left (by wr_omega),
                  List.getElem_append_right (by wr_omega)]
                simp only [show j + 1 - wst.path.length = 0 by wr_omega, List.getElem_singleton]
                have hlast := (hinv_1.walk.2.2.2 hne0).2
                rw [List.getLast_eq_getElem] at hlast
                simp only [hj_eq]
                cases href : F.ref (wst.path[wst.path.length - 1]'(by wr_omega)) with
                | none => rw [href] at hlast; wr_omega
                | some p => rw [href] at hlast; rw [hlast]
            · by_cases hpl : wst.path = []
              · simp [hpl, hinv_1.walk.2.2.1 hpl]
              · rw [List.getElem_append_left (List.length_pos_of_ne_nil hpl)]
                exact (hinv_1.walk.2.2.2 hpl).1
            · rw [List.getLast_append_singleton, hnxt_eq]
              cases F.ref wst.cur <;> rfl
          wr_set wst' : WalkState := ⟨cur, 1, wst.path ++ [wst.cur],
            wst.stka.set wst.path.length wst.cur, s, wst.val⟩
          have hfold_w' :
              Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
              Assn.list side sd * Assn.list stk (wst.stka.set wst.path.length wst.cur) =
              walkMem ref flip side stk G.m F sd wst' := rfl
          sep_apply hfold_w'
          rw [htop, show wst.path.length + 1 = wst'.path.length by simp [wst']]
          sep_step -- skip
          · simp only [wst', hgo1, ↓reduceIte, List.length_append, List.length_singleton]
            wr_omega
          · simp only [wst', hgo1, ↓reduceIte, hcond_1]
            cases href : F.ref wst.cur with
            | none =>
              have : cur = G.m := by rw [hnxt_eq, href]; rfl
              simp [this]
            | some p =>
              have hp_lt := (hF.ref_lt wst.cur p href).2
              have : cur = p := by rw [hnxt_eq, href]; rfl
              simp only [this, hp_lt, ↓reduceIte]
              have := distToRoot_lt_of_ref hF href; wr_omega
          · exact ⟨by simp [wst', hstk_l], by simpa [wst'] using hstk_take', hwalk', hnxt_le,
              Or.inr rfl, fun h0 => by simp [wst'] at h0, fun h0 => by simp [wst'] at h0⟩
        · sep_step -- val := s
          sep_step -- go := 0
          wr_set wst' : WalkState := ⟨wst.cur, 0, wst.path, wst.stka, s, s⟩
          have hfold_w' :
              Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
              Assn.list side sd * Assn.list stk wst.stka =
              walkMem ref flip side stk G.m F sd wst' := rfl
          sep_apply hfold_w'
          sep_step -- skip
          · simp only [wst', hgo1, ↓reduceIte, Nat.zero_ne_one]; wr_omega
          · simp only [wst', hgo1, ↓reduceIte, Nat.zero_ne_one, hcond_1]; wr_omega
          · exact ⟨hinv_1.stk_len, hinv_1.stk_take, hinv_1.walk, hinv_1.cur_le,
              Or.inl rfl, fun _ => Or.inr ⟨hcond_1, by rw [← hs_eq]; exact hcond_2⟩,
              fun _ => by simp only [wst', hcond_1, ↓reduceIte, hs_eq]⟩
      · have hcur_eq_m : wst.cur = G.m := by have := hinv_1.cur_le; wr_omega
        sep_step -- val := 0
        sep_step -- go := 0
        wr_set wst' : WalkState := ⟨wst.cur, 0, wst.path, wst.stka, wst.s, 0⟩
        have hfold_w' :
            Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
            Assn.list side sd * Assn.list stk wst.stka =
            walkMem ref flip side stk G.m F sd wst' := rfl
        sep_apply hfold_w'
        sep_step -- skip
        · simp only [wst', hgo1, ↓reduceIte, Nat.zero_ne_one]; wr_omega
        · simp only [wst', hgo1, ↓reduceIte, Nat.zero_ne_one, hcur_eq_m, lt_irrefl]; wr_omega
        · exact ⟨hinv_1.stk_len, hinv_1.stk_take, hinv_1.walk, hinv_1.cur_le,
            Or.inl rfl, fun _ => Or.inl hcur_eq_m,
            fun _ => by simp only [wst', hcur_eq_m, lt_irrefl, ↓reduceIte]⟩
    · -- Post first `while`: `val` is already initialized; run second `while top` directly!
      have hunf_w : walkMem ref flip side stk G.m F sd wst =
          Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
          Assn.list side sd * Assn.list stk wst.stka := rfl
      sep_apply hunf_w
      have hdone := hinv_1.done hcond
      have hvi := hinv_1.val_done hcond
      have ⟨hnd_p, _⟩ := walkPath_nodup_and_gt hF hinv_1.walk
      have hlen_le_u : wst.path.length ≤ unresCnt sd :=
        nodup_le_unresCnt hnd_p fun x hx =>
          let ⟨hlt, h2⟩ := hinv_1.walk.1 x hx; ⟨by wr_omega, h2⟩
      wr_set pst0 : PopState := ⟨wst.path.length, wst.val, sd, x0, p0, fl0⟩
      have hpinv0 : PopInv (G := G) F sd wst.path wst.cur pst0 := by
        refine ⟨le_rfl, hpart, by simp [pst0], fun _ _ _ => rfl,
          fun j hj => (hinv_1.walk.1 _ (List.getElem_mem hj)).2,
          fun j hj1 hj2 => by dsimp only [pst0] at hj1; wr_omega, fun hpos => ?_⟩
        dsimp only [pst0] at hpos ⊢
        have hne : wst.path ≠ [] := List.ne_nil_of_length_pos hpos
        have hlast := (hinv_1.walk.2.2.2 hne).2
        rw [List.getLast_eq_getElem] at hlast
        cases href : F.ref (wst.path[wst.path.length - 1]'(by wr_omega)) with
        | none => trivial
        | some q =>
          rw [href] at hlast
          have hq_lt := (hF.ref_lt _ q href).2
          rw [hlast] at hvi hdone
          simp only [hq_lt, ↓reduceIte] at hvi
          rcases hdone with h1 | ⟨_, hne2⟩
          · wr_omega
          · rw [hvi]
            exact (hpart.2 q hq_lt).resolve_left hne2
      have hfold_p0 :
          Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
          Assn.list side sd * Assn.list stk wst.stka =
          popMem ref flip side stk G.m F wst.stka pst0 := rfl
      sep_apply hfold_p0
      sep_while
        (fun (pst : PopState) =>
          ⟨[ref, flip, side, stk, G.m, 0, b, pst.top, wst.cur, 0, wst.s, pst.val, pst.x, pst.p, pst.fl],
            PopInv (G := G) F sd wst.path wst.cur pst,
            (250 * (G.m - (b + 1)) + 250 * unresCnt pst.sd + 115 : ℤ) - 60 * pst.top,
            [popMem ref flip side stk G.m F wst.stka pst]⟩)
        (fun pst => pst.top)
        from pst0 with pst
      · have htop_pos : 0 < pst.top := by wr_omega
        have htop1_lt : pst.top - 1 < wst.path.length := by have := hinv_2.top_le; wr_omega
        have htop1_m : pst.top - 1 < G.m := by have := unresCnt_le_length sd; wr_omega
        have hx_val : wst.stka[pst.top - 1]'(by rw [hinv_1.stk_len]; exact htop1_m) =
            wst.path[pst.top - 1]'htop1_lt := by
          have h1 := congrArg (fun l => l[pst.top - 1]?) hinv_1.stk_take
          simp [List.getElem?_take_of_lt htop1_lt,
            List.getElem?_eq_getElem (by rw [hinv_1.stk_len]; exact htop1_m),
            List.getElem?_eq_getElem htop1_lt] at h1
          exact h1
        wr_set xv := wst.path[pst.top - 1]'htop1_lt
        have hxv_lt : xv < G.m := (hinv_1.walk.1 xv (List.getElem_mem htop1_lt)).1
        have hxv_was2 : pst.sd[xv]'(by rw [hinv_2.partial_ok.1]; exact hxv_lt) = 2 := by
          rw [← List.getD_eq_getElem _ 0 (by rw [hinv_2.partial_ok.1]; exact hxv_lt)]
          exact hinv_2.unvisited (pst.top - 1) (by wr_omega)
        have hval_ok := hinv_2.val_ok htop_pos
        have hsd_l : pst.sd.length = G.m := hinv_2.partial_ok.1
        have hstk_l : wst.stka.length = G.m := hinv_1.stk_len
        have hunf_p : popMem ref flip side stk G.m F wst.stka pst =
            Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
            Assn.list side pst.sd * Assn.list stk wst.stka := rfl
        sep_apply hunf_p
        have hclose : ∀ (nv fl' : ℕ), nv = (F.Eval (G.m + 1) xv).toNat →
            PopInv (G := G) F sd wst.path wst.cur ⟨pst.top - 1, nv, pst.sd.set xv nv, xv, (F.ref xv).getD G.m, fl'⟩ ∧
            unresCnt (pst.sd.set xv nv) + 1 = unresCnt pst.sd := by
          intro nv fl' hnv
          have hnv_ne2 : nv ≠ 2 := by rw [hnv]; cases F.Eval (G.m + 1) xv <;> decide
          have hunr := unresCnt_set_resolve (by wr_omega) hxv_was2 hnv_ne2
          refine ⟨⟨by dsimp only; have := hinv_2.top_le; wr_omega,
            ⟨by simp [hsd_l], fun i hi => by
              dsimp only
              rw [List.getD_eq_getElem _ _ (by simp [hsd_l]; exact hi)]
              by_cases hix : i = xv
              · subst hix; rw [List.getElem_set_self]; exact Or.inr hnv
              · rw [List.getElem_set_ne (Ne.symm hix), ← List.getD_eq_getElem _ 0 (by wr_omega)]
                exact hinv_2.partial_ok.2 i hi⟩,
            by dsimp only; have := hinv_2.unres_eq; have := hinv_2.top_le; wr_omega,
            fun i hi hne2 => by
              dsimp only
              have hix : i ≠ xv := fun h => by
                subst h; exact hne2 (hinv_1.walk.1 xv (List.getElem_mem htop1_lt)).2
              rw [List.getD_eq_getElem _ _ (by simp [hsd_l]; exact hi),
                List.getElem_set_ne (Ne.symm hix), ← List.getD_eq_getElem _ 0 (by wr_omega)]
              exact hinv_2.preserved i hi hne2,
            fun j hj => by
              dsimp only at hj ⊢
              have hne_j : wst.path[j]'(by wr_omega) ≠ xv := fun heq => by
                have := (List.nodup_iff_injective_getElem.mp hnd_p)
                  (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨pst.top - 1, htop1_lt⟩) heq
                simp at this; wr_omega
              rw [List.getD_eq_getElem _ _ (by simp [hsd_l]; exact (hinv_1.walk.1 _ (List.getElem_mem _)).1),
                List.getElem_set_ne (Ne.symm hne_j), ← List.getD_eq_getElem _ 0 (by rw [hsd_l]; exact (hinv_1.walk.1 _ (List.getElem_mem _)).1)]
              exact hinv_2.unvisited j (by wr_omega),
            fun j hj1 hj2 => by
              dsimp only at hj1 ⊢
              rw [List.getD_eq_getElem _ _ (by simp [hsd_l]; exact (hinv_1.walk.1 _ (List.getElem_mem hj2)).1)]
              by_cases hj_eq : j = pst.top - 1
              · subst hj_eq; rw [List.getElem_set_self]; exact hnv
              · have hne_j : wst.path[j]'hj2 ≠ xv := fun heq => by
                  have := (List.nodup_iff_injective_getElem.mp hnd_p)
                    (a₁ := ⟨j, hj2⟩) (a₂ := ⟨pst.top - 1, htop1_lt⟩) heq
                  simp at this; wr_omega
                rw [List.getElem_set_ne (Ne.symm hne_j),
                  ← List.getD_eq_getElem _ 0 (by rw [hsd_l]; exact (hinv_1.walk.1 _ (List.getElem_mem hj2)).1)]
                exact hinv_2.resolved j (by wr_omega) hj2,
            fun hpos' => by
              dsimp only at hpos' ⊢
              have hlink := hinv_1.walk.2.1 (pst.top - 2) (by have := hinv_2.top_le; wr_omega)
              have hlink' : F.ref (wst.path[pst.top - 2]'(by wr_omega)) = some xv := by
                simpa [xv, show pst.top - 2 + 1 = pst.top - 1 by wr_omega] using hlink
              have hlink'' : F.ref (wst.path[pst.top - 1 - 1]'(by wr_omega)) = some xv := by
                simpa [show pst.top - 1 - 1 = pst.top - 2 by wr_omega] using hlink'
              rw [hlink'']
              exact hnv⟩, hunr⟩
        sep_step -- top := top - 1
        sep_step -- x := mem[stk + top]
        simp only [htop, hx_val] at hx
        subst hx
        sep_step -- p := mem[ref + x]
        have hp_eq : p_1 = (F.ref xv).getD G.m := by
          simp only [hp_1, refList, List.getElem_map, List.getElem_range]
        sep_step -- if p < m
        · cases href : F.ref xv with
          | none => rw [href] at hp_eq; simp at hp_eq; wr_omega
          | some q =>
            rw [href] at hval_ok hp_eq
            have hresp := hF.eval_respects xv q href
            sep_step -- seq_assoc
            sep_step -- fl := mem[flip + x]
            have hfl_eq : fl = (F.flip xv).toNat := by
              simp only [hfl, flipList, List.getElem_map, List.getElem_range]
            sep_step -- if fl == 1
            · have hfl_t : F.flip xv = true := by
                rw [hfl_eq] at hcond_3; cases h : F.flip xv <;> simp [h] at hcond_3 ⊢
              have hnv_eq : 1 - pst.val = (F.Eval (G.m + 1) xv).toNat := by
                rw [hresp, hfl_t, hval_ok]; cases F.Eval (G.m + 1) q <;> decide
              have hval_le1 : pst.val ≤ 1 := by rw [hval_ok]; cases F.Eval (G.m + 1) q <;> decide
              have ⟨hpinv', hunr'⟩ := hclose (1 - pst.val) fl hnv_eq
              sep_step -- val := 1 - val
              sep_step -- mem[side + x] := val
              wr_set pst' : PopState := ⟨pst.top - 1, 1 - pst.val, pst.sd.set xv (1 - pst.val), xv, (F.ref xv).getD G.m, fl⟩
              have hfold_p' :
                  Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
                  Assn.list side (pst.sd.set xv (1 - pst.val)) * Assn.list stk wst.stka =
                  popMem ref flip side stk G.m F wst.stka pst' := rfl
              rw [hp_eq, ← href, htop, hval]
              sep_apply hfold_p'
              sep_step -- skip
              · simp only [pst']; wr_omega
              · simp only [pst']; wr_omega
            · have hfl_f : F.flip xv = false := by
                rw [hfl_eq] at hcond_3; cases h : F.flip xv <;> simp [h] at hcond_3 ⊢
              have hnv_eq : pst.val = (F.Eval (G.m + 1) xv).toNat := by
                rw [hresp, hfl_f, hval_ok]; simp
              have ⟨hpinv', hunr'⟩ := hclose pst.val fl hnv_eq
              sep_step -- skip
              sep_step -- mem[side + x] := val
              wr_set pst' : PopState := ⟨pst.top - 1, pst.val, pst.sd.set xv pst.val, xv, (F.ref xv).getD G.m, fl⟩
              have hfold_p' :
                  Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
                  Assn.list side (pst.sd.set xv pst.val) * Assn.list stk wst.stka =
                  popMem ref flip side stk G.m F wst.stka pst' := rfl
              rw [hp_eq, ← href, htop]
              sep_apply hfold_p'
              sep_step -- skip
              · simp only [pst']; wr_omega
              · simp only [pst']; wr_omega
        · cases href : F.ref xv with
          | some q =>
            have := (hF.ref_lt xv q href).2
            rw [href] at hp_eq; simp at hp_eq; wr_omega
          | none =>
            have hnv_eq : 0 = (F.Eval (G.m + 1) xv).toNat := by
              simp [SignForest.Eval, href]
            have ⟨hpinv', hunr'⟩ := hclose 0 pst.fl hnv_eq
            sep_step -- val := 0
            sep_step -- mem[side + x] := val
            wr_set pst' : PopState := ⟨pst.top - 1, 0, pst.sd.set xv 0, xv, (F.ref xv).getD G.m, pst.fl⟩
            have hfold_p' :
                Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
                Assn.list side (pst.sd.set xv 0) * Assn.list stk wst.stka =
                popMem ref flip side stk G.m F wst.stka pst' := rfl
            rw [hp_eq, htop]
            sep_apply hfold_p'
            sep_step -- skip
            · simp only [pst']; wr_omega
            · simp only [pst']; wr_omega
      · -- Post second `while`: `pst.top = 0`
        have hunf_p : popMem ref flip side stk G.m F wst.stka pst =
            Assn.list ref (refList G.m F) * Assn.list flip (flipList G.m F) *
            Assn.list side pst.sd * Assn.list stk wst.stka := rfl
        have hres_next : ResolveInv G F (b + 1) pst.sd wst.stka := by
          refine ⟨by wr_omega, hinv_2.partial_ok, fun i hi => ?_, hinv_1.stk_len⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · have hprev := hprev_ok i hlt
            have hne2 : sd.getD i 0 ≠ 2 := by rw [hprev]; cases F.Eval (G.m + 1) i <;> decide
            exact (hinv_2.preserved i (by wr_omega) hne2).trans hprev
          · subst heq
            cases hpl : wst.path with
            | nil =>
              have hcur_b := hinv_1.walk.2.2.1 hpl
              rw [hcur_b] at hdone
              rcases hdone with hm | ⟨_, hne2⟩
              · wr_omega
              · exact (hinv_2.preserved i hhi hne2).trans ((hpart.2 i hhi).resolve_left hne2)
            | cons a as =>
              have hne : wst.path ≠ [] := by simp [hpl]
              have ha_b : wst.path[0]'(by simp [hpl]) = i := (hinv_1.walk.2.2.2 hne).1
              have hres := hinv_2.resolved 0 (by wr_omega) (by simp [hpl])
              rwa [ha_b] at hres
        sep_apply hunf_p
        sep_step -- skip
      · -- Initial credits for second `while`
        try simp only [hcond]
        simp only [Nat.zero_ne_one, ↓reduceIte, pst0]; wr_omega
    · simp only [wst0]; wr_omega
  · -- Post `for b`: every `i < G.m` has `sd[i] = (F.Eval (G.m + 1) i).toNat`
    have hpart := hinv.part; have hall := hinv.prev_ok; have hstka_len := hinv.stk_len
    have hsd_eq : sd = sideList G.m (F.Eval (G.m + 1)) := by
      apply List.ext_getElem (by rw [hpart.1, length_sideList])
      intro i hi _
      rw [hpart.1] at hi
      have h1 := hall i hi
      rw [List.getD_eq_getElem _ _ (by rw [hpart.1]; exact hi)] at h1
      simpa [sideList] using h1
    sep_run
  · rw [unresCnt_replicate_two, hsd0]
    push_cast; wr_omega
  · exact ⟨Nat.zero_le _, ⟨by rw [List.length_replicate, hsd0], fun i hi => Or.inl (by simp [hsd0, hi])⟩,
      fun _ h => by wr_omega, hstk0⟩

/-! ## 5. `solveAllProc` and `solverMod` -/

wram_def solveAllProc (fillP svP resP : ℕ)
    (ht, pe, edst, ekind, lp1, outOff, outE, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, side, n, m) {
  r := fillP(ref, m, m)
  r := fillP(flip, m, 0)
  ok := 1
  for v in 0 .. n {
    if ok == 1 {
      pv := mem[pe + v]
      if pv == m {
        ok := svP(ht, edst, ekind, lp1, outOff, outE, ref, flip, sLLo, sLHi, sRLo, sRHi, buf, v, n, m)
        skip
        skip
      } else {
        skip
      }
    } else {
      skip
    }
  }
  if ok == 0 {
    return 0
  } else {
    r := resP(ref, flip, side, sLLo, m)
    return 1
  }
}

/-- Specification of `solveAllProc`: runs Brandes' solver across all DFS trees and resolves the
side assignment in `O(n + m + 1)` time. Returns `1` with `sideList G.m (F.Eval (G.m + 1))` when
`solveAll D (outSorted D) = some F`, and `0` when `solveAll D (outSorted D) = none`. -/
def solveAllSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨G, D, rf0, fl0, lLo0, lHi0, rLo0, rHi0, buf0, sd0⟩ args =>
    ⨆ (ht : ℕ) (pe : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (outOff : ℕ) (outE : ℕ)
      (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ) (side : ℕ),
      ⌜args = [ht, pe, edst, ekind, lp1, outOff, outE, ref, flip,
                sLLo, sLHi, sRLo, sRHi, buf, side, G.n, G.m] ∧
        G.IsSimple ∧
        rf0.length = G.m ∧ fl0.length = G.m ∧
        lLo0.length = G.m ∧ lHi0.length = G.m ∧ rLo0.length = G.m ∧ rHi0.length = G.m ∧
        buf0.length = 2 ∧ sd0.length = G.m ∧
        G.n + 1 < 2 ^ w ∧ G.m + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
      Assn.list outE (outSortedEdges D) *
      Assn.list ref rf0 * Assn.list flip fl0 *
      Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
      Assn.list buf buf0 * Assn.list side sd0
  post := fun ⟨G, D, _, _, _, _, _, _, _, _⟩ args res =>
    ⨆ (ht : ℕ) (pe : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (outOff : ℕ) (outE : ℕ)
      (ref : ℕ) (flip : ℕ) (sLLo : ℕ) (sLHi : ℕ) (sRLo : ℕ) (sRHi : ℕ) (buf : ℕ) (side : ℕ)
      (rf : List ℕ) (fl : List ℕ) (a1 : List ℕ) (a2 : List ℕ) (a3 : List ℕ) (a4 : List ℕ) (bf : List ℕ),
      ⌜args = [ht, pe, edst, ekind, lp1, outOff, outE, ref, flip,
                sLLo, sLHi, sRLo, sRHi, buf, side, G.n, G.m] ∧
        rf.length = G.m ∧ fl.length = G.m ∧
        a1.length = G.m ∧ a2.length = G.m ∧ a3.length = G.m ∧ a4.length = G.m ∧
        bf.length = 2⌝ *
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
      Assn.list outE (outSortedEdges D) *
      Assn.list ref rf * Assn.list flip fl *
      Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4 *
      Assn.list buf bf *
      match solveAll D (outSorted D) with
      | none =>
        ⨆ (sd : List ℕ), ⌜res = 0 ∧ sd.length = G.m⌝ * Assn.list side sd
      | some F =>
        ⌜res = 1⌝ * Assn.list side (sideList G.m (F.Eval (G.m + 1)))

/-- Partial root fold in `solveAll` up to `k`. -/
noncomputable def solveAllPrefix {G : Graph} (D : DfsForest G) (k : ℕ) : Option SignForest :=
  (List.range k).foldlM (fun F v =>
    match D.parentEdge v with
    | none => solveVertex D (outSorted D) F v
    | some _ => some F) SignForest.empty

private theorem solveAllPrefix_props {G : Graph} (hG : G.IsSimple) (D : DfsForest G) :
    ∀ (k : ℕ), k ≤ G.n →
      match solveAllPrefix D k with
      | none => True
      | some F =>
        ForestInv G F ∧
        (∀ b < G.m, D.isTree b = false →
          (∀ r < k, D.parentEdge r = none → ¬ D.Anc r (D.edgeSrc b)) → F.ref b = none) := by
  have hout := outSorted_isOutSorted hG D
  intro k
  induction k with
  | zero =>
    intro _; simp only [solveAllPrefix, List.range_zero, List.foldlM_nil]
    exact ⟨ForestInv.empty G, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    intro hk
    have hprev := ih (by wr_omega)
    unfold solveAllPrefix
    rw [List.range_succ, List.foldlM_append]
    change match (solveAllPrefix D k) >>= fun F =>
        [k].foldlM (fun F v =>
          match D.parentEdge v with
          | none => solveVertex D (outSorted D) F v
          | some _ => some F) F with
      | none => True
      | some F =>
        ForestInv G F ∧
        (∀ b < G.m, D.isTree b = false →
          (∀ r < k + 1, D.parentEdge r = none → ¬ D.Anc r (D.edgeSrc b)) → F.ref b = none)
    cases hf : solveAllPrefix D k with
    | none => trivial
    | some F0 =>
      rw [hf] at hprev
      obtain ⟨hF0, hfresh0⟩ := hprev
      simp only [bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
      cases hpe : D.parentEdge k with
      | some _ =>
        simp only [hpe, Option.bind_some]
        exact ⟨hF0, fun b hb hbt hnot => hfresh0 b hb hbt fun r hr hroot => hnot r (by wr_omega) hroot⟩
      | none =>
        have hk_lt : k < G.n := by wr_omega
        have hfresh_k : ∀ b < G.m, D.isTree b = false → D.Anc k (D.edgeSrc b) → F0.ref b = none := by
          intro b hb hbt hanc_k
          refine hfresh0 b hb hbt fun r hr hroot hanc_r => ?_
          have hsb : D.edgeSrc b < G.n := (D.edge_lt hG hb).1
          have hr1 := D.root_eq_of_anc hG hsb hanc_k
          have hr2 := D.root_eq_of_anc hG hsb hanc_r
          have hself : ∀ u < G.n, D.parentEdge u = none → D.root u = u := fun u hu hpeu => by
            obtain ⟨hu_lt, _, hanc_uu⟩ := D.root_spec hG hu
            exact D.anc_antisymm hG hu_lt hu hanc_uu (by
              cases Relation.ReflTransGen.cases_tail hanc_uu with
              | inl heq => rw [← heq]; exact Relation.ReflTransGen.refl
              | inr h => obtain ⟨_, _, ⟨_, hpe', _⟩⟩ := h; rw [hpeu] at hpe'; cases hpe')
          rw [hself k hk_lt hpe] at hr1; rw [hself r (by wr_omega) hroot] at hr2; wr_omega
        have hsv := solveVertex_spec hG hout hk_lt hpe hF0 hfresh_k
        cases hsv_eq : solveVertex D (outSorted D) F0 k with
        | none =>
          simp only [hpe, hsv_eq, Option.bind_none]
        | some F1 =>
          rw [hsv_eq] at hsv
          obtain ⟨hF1, _, hunc1, _⟩ := hsv
          simp only [hpe, hsv_eq, Option.bind_some]
          refine ⟨hF1, fun b hb hbt hnot => ?_⟩
          have h1 := hunc1 b fun w _ hanc_k hsrc_eq =>
            hnot k (Nat.lt_succ_self k) hpe (hsrc_eq ▸ hanc_k)
          exact h1.1.trans (hfresh0 b hb hbt fun r hr hroot => hnot r (by wr_omega) hroot)

/-- State for the root `for v in 0 .. n` loop of `solveAllProc`. -/
structure SolveAllState where
  Fc : SignForest
  rf : List ℕ
  fl : List ℕ
  a1 : List ℕ
  a2 : List ℕ
  a3 : List ℕ
  a4 : List ℕ
  bf : List ℕ
  ok : ℕ
  pv : ℕ

/-- Owned memory atom for `solveAllProc`'s root loop. -/
def solveAllMem {G : Graph} (ht pe edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf side : ℕ)
    (D : DfsForest G) (sd0 : List ℕ) (st : SolveAllState) : Assn :=
  Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
  Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
  Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
  Assn.list outE (outSortedEdges D) *
  Assn.list ref st.rf * Assn.list flip st.fl *
  Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
  Assn.list buf st.bf * Assn.list side sd0

/-- Invariant for `solveAllProc`'s root loop at vertex index `v`. -/
structure SolveAllInv {G : Graph} (D : DfsForest G) (v : ℕ) (st : SolveAllState) : Prop where
  v_le : v ≤ G.n
  rf_len : st.rf.length = G.m
  fl_len : st.fl.length = G.m
  a1_len : st.a1.length = G.m
  a2_len : st.a2.length = G.m
  a3_len : st.a3.length = G.m
  a4_len : st.a4.length = G.m
  bf_len : st.bf.length = 2
  ok_bin : st.ok = 0 ∨ st.ok = 1
  ok1 : st.ok = 1 →
    st.rf = refList G.m st.Fc ∧ st.fl = flipList G.m st.Fc ∧ solveAllPrefix D v = some st.Fc
  ok0 : st.ok = 0 → solveAllPrefix D v = none

/-- Remaining work credits at vertex `v` in `solveAllProc`. -/
private noncomputable def solveAllRemWork {G : Graph} (D : DfsForest G) (v : ℕ) : ℕ :=
  (((List.range G.n).drop v).map fun r =>
    if (D.parentEdge r).isNone then vertexWork D (outSorted D) r else 0).sum

private theorem solveAllRemWork_step {G : Graph} (D : DfsForest G) {v : ℕ} (hv : v < G.n) :
    solveAllRemWork D v =
      (if (D.parentEdge v).isNone then vertexWork D (outSorted D) v else 0) +
      solveAllRemWork D (v + 1) := by
  unfold solveAllRemWork
  rw [List.drop_eq_getElem_cons (by simp; exact hv), List.getElem_range, List.map_cons, List.sum_cons]

/-- Explicit linear cost of `solveAllProc`. -/
def solveAllCost (n m : ℕ) : ℕ := 3400 * n + 3900 * m + 600

set_option maxHeartbeats 800000 in
theorem solveAllProc_meets {w : ℕ} {p : Program} {f fillP svP resP : ℕ}
    (hp : p.procs[f]? = some (solveAllProc fillP svP resP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hsv : Meets w p svP ((solveVertexSpec w).withCost fun x _ =>
      3200 * vertexWork x.2.1 (outSorted x.2.1) x.2.2.2.2.2.2.2.2))
    (hres : Meets w p resP ((resolveSideSpec w).withCost fun x _ => 550 * x.1.m + 200)) :
    Meets w p f ((solveAllSpec w).withCost fun x _ => solveAllCost x.1.n x.1.m) := by
  sep_enter ⟨G, D, rf0, fl0, lLo0, lHi0, rLo0, rHi0, buf0, sd0⟩
    with hG hrf0 hfl0 hl1 hl2 hl3 hl4 hbuf0 hsd0 hnfit hmfit hw
  have hout := outSorted_isOutSorted hG D
  have hsum_le := sum_vertexWork_roots_le hG D hout
  sep_step -- fillP(ref, m, m)
  sep_step -- fillP(flip, m, 0)
  sep_step -- ok := 1
  have href_empty : List.replicate G.m G.m = refList G.m SignForest.empty := by
    apply List.ext_getElem (by simp [refList])
    intro i hi _; simp [refList, SignForest.empty]
  have hflip_empty : List.replicate G.m 0 = flipList G.m SignForest.empty := by
    apply List.ext_getElem (by simp [flipList])
    intro i hi _; simp [flipList, SignForest.empty]
  wr_set st0 : SolveAllState :=
    ⟨SignForest.empty, List.replicate G.m G.m, List.replicate G.m 0,
      lLo0, lHi0, rLo0, rHi0, buf0, 1, 0⟩
  have hfold0 :
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
      Assn.list outE (outSortedEdges D) *
      Assn.list ref (List.replicate rf0.length G.m) * Assn.list flip (List.replicate fl0.length 0) *
      Assn.list sLLo lLo0 * Assn.list sLHi lHi0 * Assn.list sRLo rLo0 * Assn.list sRHi rHi0 *
      Assn.list buf buf0 * Assn.list side sd0 =
      solveAllMem ht pe edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf side D sd0 st0 := by
    simp only [solveAllMem, st0, hrf0, hfl0]
  sep_apply hfold0
  sep_for
    (fun v (st : SolveAllState) =>
      ⟨[ht, pe, edst, ekind, lp1, outOff, outE, ref, flip,
          sLLo, sLHi, sRLo, sRHi, buf, side, G.n, G.m, 0, st.ok, v, st.pv],
        SolveAllInv D v st,
        3200 * solveAllRemWork D v + 100 * (G.n - v) + 550 * G.m + 300,
        [solveAllMem ht pe edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf side D sd0 st]⟩)
    with st
  · have hrem_step := solveAllRemWork_step D hhi
    have hpref_step : solveAllPrefix D (v + 1) =
        (solveAllPrefix D v) >>= fun F =>
          match D.parentEdge v with
          | none => solveVertex D (outSorted D) F v
          | some _ => some F := by
      unfold solveAllPrefix
      rw [List.range_succ, List.foldlM_append]
      cases (List.range v).foldlM (fun F u =>
        match D.parentEdge u with
        | none => solveVertex D (outSorted D) F u
        | some _ => some F) SignForest.empty with
      | none => rfl
      | some F =>
        simp only [bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
        cases D.parentEdge v with
        | none => cases solveVertex D (outSorted D) F v <;> rfl
        | some _ => rfl
    have hunf : solveAllMem ht pe edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf side D sd0 st =
        Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
        Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
        Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
        Assn.list outE (outSortedEdges D) *
        Assn.list ref st.rf * Assn.list flip st.fl *
        Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
        Assn.list buf st.bf * Assn.list side sd0 := rfl
    sep_apply hunf
    sep_step -- if ok == 1
    · obtain ⟨hrf_eq, hfl_eq, hpref_eq⟩ := hinv.ok1 hcond
      have hprops := solveAllPrefix_props hG D v (by wr_omega)
      rw [hpref_eq] at hprops
      obtain ⟨hFc, hfresh_v⟩ := hprops
      sep_step -- pv := mem[pe + v]
      have hpv_eq : pv = (D.parentEdge v).getD G.m := by simpa [parentEdgeList] using hpv
      sep_step -- if pv == m
      · have hpe_none : D.parentEdge v = none := by
          cases hpe' : D.parentEdge v with
          | none => rfl
          | some e =>
            have hspec := D.parentEdge_spec v hhi
            rw [hpe'] at hspec hpv_eq; simp at hpv_eq; wr_omega
        have hfresh_root : ∀ b < G.m, D.isTree b = false → D.Anc v (D.edgeSrc b) → st.Fc.ref b = none := by
          intro b hb hbt hanc_v
          refine hfresh_v b hb hbt fun r hr hroot hanc_r => ?_
          have hsb := (D.edge_lt hG hb).1
          have hr1 := D.root_eq_of_anc hG hsb hanc_v
          have hr2 := D.root_eq_of_anc hG hsb hanc_r
          have hself : ∀ u < G.n, D.parentEdge u = none → D.root u = u := fun u hu hpeu => by
            obtain ⟨hu_lt, _, hanc_uu⟩ := D.root_spec hG hu
            exact D.anc_antisymm hG hu_lt hu hanc_uu (by
              cases Relation.ReflTransGen.cases_tail hanc_uu with
              | inl heq => rw [← heq]; exact Relation.ReflTransGen.refl
              | inr h => obtain ⟨_, _, ⟨_, hpe', _⟩⟩ := h; rw [hpeu] at hpe'; cases hpe')
          rw [hself v hhi hpe_none] at hr1; rw [hself r (by wr_omega) hroot] at hr2; wr_omega
        have ha1_l : st.a1.length = G.m := hinv.a1_len
        have ha2_l : st.a2.length = G.m := hinv.a2_len
        have ha3_l : st.a3.length = G.m := hinv.a3_len
        have ha4_l : st.a4.length = G.m := hinv.a4_len
        have hbf_l : st.bf.length = 2 := hinv.bf_len
        rw [hrf_eq, hfl_eq]
        sep_step from ⟨G, D, st.Fc, st.a1, st.a2, st.a3, st.a4, st.bf, v⟩
        cases hsv_res : solveVertex D (outSorted D) st.Fc v with
        | none =>
          sep_step -- skip (unpacks rf, fl, ok = 0)
          have hpref_next : solveAllPrefix D (v + 1) = none := by
            rw [hpref_step, hpref_eq]; simp [hpe_none, hsv_res]
          wr_set st' : SolveAllState := ⟨st.Fc, rf, fl, a1, a2, a3, a4, bf, 0, pv⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
              Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
              Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
              Assn.list outE (outSortedEdges D) *
              Assn.list ref rf * Assn.list flip fl *
              Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4 *
              Assn.list buf bf * Assn.list side sd0 =
              solveAllMem ht pe edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf side D sd0 st' := rfl
          sep_apply hfold'
          sep_step -- skip
          · rw [hrem_step]; simp only [hpe_none, Option.isNone_none, ↓reduceIte]; push_cast; wr_omega
          · exact ⟨by wr_omega, by assumption, by assumption, by assumption, by assumption,
              by assumption, by assumption, by assumption, Or.inl rfl,
              (fun h0 => by simp [st'] at h0), fun _ => hpref_next⟩
        | some F1 =>
          sep_step -- skip (unpacks ok = 1)
          have hpref_next : solveAllPrefix D (v + 1) = some F1 := by
            rw [hpref_step, hpref_eq]; simp [hpe_none, hsv_res]
          wr_set st' : SolveAllState :=
            ⟨F1, refList G.m F1, flipList G.m F1, a1, a2, a3, a4, bf, 1, pv⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
              Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
              Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
              Assn.list outE (outSortedEdges D) *
              Assn.list ref (refList G.m F1) * Assn.list flip (flipList G.m F1) *
              Assn.list sLLo a1 * Assn.list sLHi a2 * Assn.list sRLo a3 * Assn.list sRHi a4 *
              Assn.list buf bf * Assn.list side sd0 =
              solveAllMem ht pe edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf side D sd0 st' := rfl
          sep_apply hfold'
          sep_step -- skip
          · rw [hrem_step]; simp only [hpe_none, Option.isNone_none, ↓reduceIte]; push_cast; wr_omega
          · exact ⟨by wr_omega, length_refList _ _, length_flipList _ _, by assumption, by assumption,
              by assumption, by assumption, by assumption, Or.inr rfl,
              fun _ => ⟨rfl, rfl, hpref_next⟩, (fun h0 => by simp [st'] at h0)⟩
      · -- Non-root vertex: `D.parentEdge v = some _`
        have hpe_some : ∃ e, D.parentEdge v = some e := by
          cases hpe' : D.parentEdge v with
          | none => rw [hpe'] at hpv_eq; simp at hpv_eq; exact absurd hpv_eq hcond_1
          | some e => exact ⟨e, rfl⟩
        obtain ⟨e, hpe_eq⟩ := hpe_some
        have hpref_next : solveAllPrefix D (v + 1) = some st.Fc := by
          rw [hpref_step, hpref_eq]; simp [hpe_eq]
        wr_set st' : SolveAllState := ⟨st.Fc, st.rf, st.fl, st.a1, st.a2, st.a3, st.a4, st.bf, 1, pv⟩
        have hfold' :
            Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
            Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
            Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
            Assn.list outE (outSortedEdges D) *
            Assn.list ref st.rf * Assn.list flip st.fl *
            Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
            Assn.list buf st.bf * Assn.list side sd0 =
            solveAllMem ht pe edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf side D sd0 st' := rfl
        sep_apply hfold'
        sep_step -- skip
        exact ⟨by wr_omega, hinv.rf_len, hinv.fl_len, hinv.a1_len, hinv.a2_len,
          hinv.a3_len, hinv.a4_len, hinv.bf_len, Or.inr rfl,
          fun _ => ⟨hrf_eq, hfl_eq, hpref_next⟩, (fun h0 => by simp [st'] at h0)⟩
    · -- Skipped vertex (`ok = 0`)
      have hok0 : st.ok = 0 := by have := hinv.ok_bin; wr_omega
      have hpref_next : solveAllPrefix D (v + 1) = none := by
        rw [hpref_step, hinv.ok0 hok0]; rfl
      wr_set st' : SolveAllState := st
      have hfold' :
          Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
          Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
          Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
          Assn.list outE (outSortedEdges D) *
          Assn.list ref st.rf * Assn.list flip st.fl *
          Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
          Assn.list buf st.bf * Assn.list side sd0 =
          solveAllMem ht pe edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf side D sd0 st' := rfl
      sep_apply hfold'
      sep_step -- skip
      exact ⟨by wr_omega, hinv.rf_len, hinv.fl_len, hinv.a1_len, hinv.a2_len,
        hinv.a3_len, hinv.a4_len, hinv.bf_len, Or.inl hok0,
        (fun h1 => absurd (hok0.symm.trans h1) (by decide)), fun _ => hpref_next⟩
  · -- Post root loop (`v = G.n`): `solveAllPrefix D G.n = solveAll D (outSorted D)`
    have hunf : solveAllMem ht pe edst ekind lp1 outOff outE ref flip sLLo sLHi sRLo sRHi buf side D sd0 st =
        Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
        Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
        Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
        Assn.list outE (outSortedEdges D) *
        Assn.list ref st.rf * Assn.list flip st.fl *
        Assn.list sLLo st.a1 * Assn.list sLHi st.a2 * Assn.list sRLo st.a3 * Assn.list sRHi st.a4 *
        Assn.list buf st.bf * Assn.list side sd0 := rfl
    sep_apply hunf
    sep_step -- if ok == 0
    · have hsa_none : solveAll D (outSorted D) = none := hinv.ok0 hcond
      sep_run
      rw [hsa_none]
      sep_entail
      all_goals first
        | exact hinv.rf_len | exact hinv.fl_len | exact hinv.a1_len | exact hinv.a2_len
        | exact hinv.a3_len | exact hinv.a4_len | exact hinv.bf_len | exact hsd0
    · have hok1 : st.ok = 1 := by have := hinv.ok_bin; wr_omega
      obtain ⟨hrf_eq, hfl_eq, hsa_some⟩ := hinv.ok1 hok1
      have hprops := solveAllPrefix_props hG D G.n le_rfl
      rw [hsa_some] at hprops
      have hFc : ForestInv G st.Fc := hprops.1
      have hsa_eq : solveAll D (outSorted D) = some st.Fc := hsa_some
      have ha1_l : st.a1.length = G.m := hinv.a1_len
      rw [hrf_eq, hfl_eq]
      sep_step from ⟨G, st.Fc, sd0, st.a1⟩ -- resP(ref, flip, side, sLLo, m)
      sep_run
      rw [hsa_eq]
      sep_entail
      all_goals first
        | exact length_refList _ _ | exact length_flipList _ _
        | exact hinv.a2_len | exact hinv.a3_len | exact hinv.a4_len | exact hinv.bf_len
        | assumption
  · simp only [solveAllRemWork, List.drop_zero, solveAllCost, hrf0, hfl0]
    wr_omega
  · exact ⟨Nat.zero_le _, by simp [st0], by simp [st0], hl1, hl2, hl3, hl4, hbuf0, Or.inr rfl,
      fun _ => ⟨href_empty, hflip_empty, rfl⟩, fun h0 => by simp [st0] at h0⟩

/-- Module containing all Brandes constraint-solver procedures (stack primitives + top-level solver). -/
def solverMod : Module String :=
  ⟨solverStackMod.procs ++
    [("solveEdge", fun idx => solveEdgeProc (idx "solveEdge") (idx "mergeSibling") (idx "trimStack")),
     ("solveVertex", fun idx => solveVertexProc (idx "solveEdge") (idx "mergeSibling") (idx "trimStack")),
     ("resolveSide", fun idx => resolveSideProc (idx "fill")),
     ("solveAll", fun idx => solveAllProc (idx "fill") (idx "solveVertex") (idx "resolveSide"))]⟩

end MinorDecomp.Planarity
