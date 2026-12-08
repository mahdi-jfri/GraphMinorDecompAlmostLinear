/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.Album
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Section 13.2 (Part 1) of `[FLPSZ]`: Zoom, Miniatures, Observation 13.2, and Lemma 13.3 (Patch Existence)

This file formalizes Definitions 13.4–13.6, Observation 13.2, Observation 13.3, and **Lemma 13.3**
(`lem:patchExists`) of `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi,
*Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`):

* **Part 1 (Zoom, Miniature, Observation 13.2, `f`-Empty Patch)**:
  - `FlpszInstance.restrictPartial`: canonical `(ℓ, η)`-partial solution extracted from an
    `(ℓ, η)`-untangled witness via Lemma 12.1.
  - `FlpszInstance.IsMiniature` (**Definition 13.5**).
  - `FlpszInstance.observation_13_2` (**Observation 13.2**).
  - `FlpszInstance.IsFEmptyPatch` (**Definition 13.6**).
* **Part 2 (Two-Stage Manhattan Grid Router — Observation 13.3)**:
  - `monotone_grid_router`: explicit vertex-disjoint grid paths in a rectangle `[L, R]` with
    turn columns in `[R - p, R - 1]` (only `p` columns needed; all 4 up/down pairs disjoint by `omega`).
  - `grid_patch_cells_le` (`a ≤ b` case: Stage 1 bottom wraps + Stage 2 right/left routers) and
    `grid_patch_cells` (general `a, b` via horizontal mirror + index reversal).
* **Part 3 (Lifting to `I.D.plane` and `I.G`, and Lemma 13.3)**:
  - `FlpszInstance.lift_cell_list_to_plane_path`: lifts a `CellGridAdj` cell list to a simple
    `I.D.plane`-path staying in the union of its cells.
  - `FlpszInstance.lemma_13_3_patch_exists` (**Lemma 13.3**): builds a
    `(lam - 2 * η)`-empty physical patch in `I.G` with exact flap-port and plane-path tracking
    for Lemma 13.4 sewing.
-/

namespace MinorDecomp

/-! ## Part 1: Zoom, Miniatures, Observation 13.2, and Patch Definition -/

@[expose] public section

namespace FlpszInstance

/-- Canonical `(ℓ, η)`-partial solution extracted from an `(ℓ, η)`-untangled witness `M`
via Lemma 12.1 (`lemma_12_1_restrict_is_partial`). -/
noncomputable def restrictPartial (I : FlpszInstance) {q ℓ η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {H : RootedGraph} (hH : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.δ_star)
    (M : RootedTopoMinor H I.G) (hunt : I.IsWitnessUntangled W ℓ η M) :
    I.PartialSolution W ℓ η :=
  (I.lemma_12_1_restrict_is_partial W hℓ1 hℓq hH M hunt).choose

/-- `P_min` is an `(ℓ, s)`-miniature of an `(ℓ, η)`-partial solution `P`
(`[FLPSZ, Definition 13.5]`) if `P_min` is an `(s * lam - 1, η)`-partial
solution with the same canonical snapshot as `P`. -/
def IsMiniature (I : FlpszInstance) {q lam η s ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (P : I.PartialSolution W ℓ η)
    (P_min : I.PartialSolution W (s * lam - 1) η) : Prop :=
  I.camera W (s * lam - 1) η P_min = I.camera W ℓ η P

/-- An `f`-empty physical patch (`[FLPSZ, Definition 13.6]`) between
an `(s * lam - 1, η)`-partial solution `P_min` and an `(ℓ, η)`-partial solution `P` with
`P_min.cList.length = P.cList.length`: a family of pairwise vertex-disjoint simple `I.G`-paths
`YG k` from `P_min.M_phys.phi (P_min.cList[k])` to `P.M_phys.phi (P.cList[k])`, each backed by a
simple `I.D.plane`-path `Y k` whose vertices lie in `W.cell N_k ∪ W.cell M_k ∪ ⋃_{ℓ* < t < ℓ} Frame[t]`,
avoiding `I.A`, and avoiding every up-noose cell of `Frame[t]` for `t ∈ {lam * s - 1, …, lam * s + f - 2}`. -/
structure PatchData (I : FlpszInstance) {q lam η s ℓ f : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (P_min : I.PartialSolution W (s * lam - 1) η)
    (P : I.PartialSolution W ℓ η)
    (hlen : P_min.cList.length = P.cList.length) where
  Ncell : Fin P.cList.length → Fin (2 * q) × Fin (2 * q)
  Mcell : Fin P.cList.length → Fin (2 * q) × Fin (2 * q)
  Y : ∀ k : Fin P.cList.length,
    I.D.plane.adj.Walk
      (P_min.M_phys.phi (P_min.cList[k.1]'(hlen.symm ▸ k.2)))
      (P.M_phys.phi (P.cList[k.1]'k.2))
  YG : ∀ k : Fin P.cList.length,
    I.G.graph.adj.Walk
      (P_min.M_phys.phi (P_min.cList[k.1]'(hlen.symm ▸ k.2)))
      (P.M_phys.phi (P.cList[k.1]'k.2))
  hN_spec : ∀ k : Fin P.cList.length,
    P_min.cellOfOpt (P_min.cList[k.1]'(hlen.symm ▸ k.2)) = some (Ncell k) ∧
    Workspace.inFrame q (s * lam - 1) (Ncell k).1 (Ncell k).2 ∧
    P_min.M_phys.phi (P_min.cList[k.1]'(hlen.symm ▸ k.2)) ∈ W.cell (Ncell k).1 (Ncell k).2
  hM_spec : ∀ k : Fin P.cList.length,
    P.cellOfOpt (P.cList[k.1]'k.2) = some (Mcell k) ∧
    Workspace.inFrame q ℓ (Mcell k).1 (Mcell k).2 ∧
    P.M_phys.phi (P.cList[k.1]'k.2) ∈ W.cell (Mcell k).1 (Mcell k).2
  hY_path : ∀ k, (Y k).IsPath
  hY_cells : ∀ k, ∀ x ∈ (Y k).support,
    x ∈ W.cell (Ncell k).1 (Ncell k).2 ∨
    x ∈ W.cell (Mcell k).1 (Mcell k).2 ∨
    ∃ t, s * lam - 1 < t ∧ t < ℓ ∧ x ∈ W.frameVerts t
  hY_disj : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ x, x ∈ (Y k₁).support → x ∈ (Y k₂).support → False
  hYG_path : ∀ k, (YG k).IsPath
  hYG_supp : ∀ k, ∀ x ∈ (YG k).support,
    x ∈ (Y k).support ∨
    ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
      ∃ a b : ℕ, a ≠ b ∧ a ∈ (Y k).support ∧ b ∈ (Y k).support ∧
        a ∈ I.D.ports F ∧ b ∈ I.D.ports F
  hYG_noA : ∀ k, ∀ x ∈ (YG k).support, x ∉ I.A
  hYG_disj : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ x, x ∈ (YG k₁).support → x ∈ (YG k₂).support → False
  hYG_fEmpty : ∀ k, ∀ x ∈ (YG k).support,
    ∀ t, lam * s - 1 ≤ t → t + 1 < lam * s + f →
      ∀ (r c : Fin (2 * q)), Workspace.inFrame q t r c →
        Workspace.frameSide q t r c = .up → x ∉ W.cell r c

end FlpszInstance

end

namespace FlpszInstance

public theorem restrictPartial_spec (I : FlpszInstance) {q ℓ η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {H : RootedGraph} (hH : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.δ_star)
    (M : RootedTopoMinor H I.G) (hunt : I.IsWitnessUntangled W ℓ η M) :
    let P := I.restrictPartial W hℓ1 hℓq hH M hunt
    P.H = I.apexGraph M ∧
    P.H' = I.restrictGraph W ℓ M hunt.1 ∧
    P.out = I.restrictOut M ∧
    (∀ v ∈ P.H'.graph.verts, P.M_phys.phi v = (I.extendWitness W M hunt.1).phi v) :=
  (I.lemma_12_1_restrict_is_partial W hℓ1 hℓq hH M hunt).choose_spec

/-- **Observation 13.2** (`[FLPSZ, Observation 13.2]`):
an `(ℓ, s)`-miniature `P_min` of `P` admits an explicit isomorphism `τ : V(P.H') ≃ V(P_min.H')`
preserving `T_set`, `C_set`, `tList`/`cList` order, roots, labels, `out`, and adjacency. -/
public theorem observation_13_2 (I : FlpszInstance) {q lam η s ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (P : I.PartialSolution W ℓ η)
    (P_min : I.PartialSolution W (s * lam - 1) η)
    (hmin : I.IsMiniature W P P_min) :
    P.tList.length = P_min.tList.length ∧
    P.cList.length = P_min.cList.length ∧
    ∃ (τ τ_inv : ℕ → ℕ),
      (∀ (i : ℕ) (h1 : i < P.tList.length) (h2 : i < P_min.tList.length),
        τ (P.tList[i]'h1) = P_min.tList[i]'h2 ∧ τ_inv (P_min.tList[i]'h2) = P.tList[i]'h1) ∧
      (∀ (k : ℕ) (h1 : k < P.cList.length) (h2 : k < P_min.cList.length),
        τ (P.cList[k]'h1) = P_min.cList[k]'h2 ∧ τ_inv (P_min.cList[k]'h2) = P.cList[k]'h1) ∧
      (∀ v ∈ P.H'.graph.verts, τ v ∈ P_min.H'.graph.verts ∧ τ_inv (τ v) = v) ∧
      (∀ v ∈ P_min.H'.graph.verts, τ_inv v ∈ P.H'.graph.verts ∧ τ (τ_inv v) = v) ∧
      (∀ v ∈ P.T_set, τ v ∈ P_min.T_set) ∧
      (∀ v ∈ P.C_set, τ v ∈ P_min.C_set) ∧
      (∀ u ∈ P.H'.graph.verts, ∀ v ∈ P.H'.graph.verts,
        P.H'.graph.adj.Adj u v ↔ P_min.H'.graph.adj.Adj (τ u) (τ v)) ∧
      (∀ v ∈ P.T_set, (v ∈ P.H'.roots ↔ τ v ∈ P_min.H'.roots) ∧
        (v ∈ P.H'.roots → P.M_phys.phi v = P_min.M_phys.phi (τ v) ∧
          P.H'.label v = P_min.H'.label (τ v))) ∧
      (∀ v ∈ P.T_set \ P.H'.roots, ∀ a ∈ I.A, a ∈ P.out v ↔ a ∈ P_min.out (τ v)) :=
  I.camera_eq_iso P P_min hmin.symm

end FlpszInstance

/-! ## Part 2: Two-Stage Manhattan Grid Router (Observation 13.3) -/

namespace PatchGrid

/-- A cell path in the `2q × 2q` workspace grid from `p` to `p'`: a nonempty list of cells
starting at `p`, ending at `p'`, with consecutive cells `CellGridAdj`. -/
private structure CellPath (q : ℕ) (start finish : Fin (2 * q) × Fin (2 * q)) where
  cells : List (Fin (2 * q) × Fin (2 * q))
  hne : cells ≠ []
  hhead : cells.head hne = start
  hlast : cells.getLast hne = finish
  hstep : ∀ (i : ℕ) (hi : i + 1 < cells.length), CellGridAdj (cells[i]'(by omega)) (cells[i + 1]'hi)

/-- Concatenate two `CellPath`s sharing their midpoint (`finish₁ = start₂`). -/
private def CellPath.append {q : ℕ} {a b c : Fin (2 * q) × Fin (2 * q)}
    (P : CellPath q a b) (Q : CellPath q b c) : CellPath q a c where
  cells := P.cells ++ Q.cells.tail
  hne := List.append_ne_nil_of_left_ne_nil P.hne _
  hhead := by rw [List.head_append_of_ne_nil P.hne]; exact P.hhead
  hlast := by
    cases hQ : Q.cells with
    | nil => exact absurd hQ Q.hne
    | cons q0 qt =>
      cases qt with
      | nil =>
        simp only [List.tail_cons, List.append_nil]
        have hq0_a : q0 = b := by have := Q.hhead; simp [hQ] at this; exact this
        have hq0_c : q0 = c := by have := Q.hlast; simp [hQ] at this; exact this
        exact P.hlast.trans (hq0_a.symm.trans hq0_c)
      | cons q1 qt' =>
        simp only [List.tail_cons]
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        have := Q.hlast; simp [hQ] at this; exact this
  hstep := by
    intro i hi
    rw [List.length_append] at hi
    by_cases h1 : i + 1 < P.cells.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact P.hstep i h1
    · by_cases h2 : i + 1 = P.cells.length
      · have hPlast : P.cells[i]'(by omega) = b := by
          have : i = P.cells.length - 1 := by omega
          subst this
          rw [← List.getLast_eq_getElem P.hne]
          exact P.hlast
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        rw [hPlast]
        have hidx0 : i + 1 - P.cells.length = 0 := by omega
        have hQlen : 1 < Q.cells.length := by
          have : 0 < Q.cells.tail.length := by omega
          rw [List.length_tail] at this; omega
        have hQhead : Q.cells[0]'(by omega) = b := by
          rw [← List.head_eq_getElem_zero Q.hne]; exact Q.hhead
        have hstep0 := Q.hstep 0 hQlen
        rw [hQhead] at hstep0
        have hget : Q.cells.tail[i + 1 - P.cells.length]'(by omega) = Q.cells[1]'hQlen := by
          rw [List.getElem_tail]; congr 1; omega
        rwa [hget]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hQlen : i + 1 - P.cells.length + 1 < Q.cells.length := by
          have : i + 1 - P.cells.length < Q.cells.tail.length := by omega
          rw [List.length_tail] at this; omega
        rw [List.getElem_tail, List.getElem_tail]
        have hidx_eq : i + 1 - P.cells.length + 1 = (i - P.cells.length + 1) + 1 := by omega
        have := Q.hstep (i - P.cells.length + 1) (by omega)
        convert this using 2

private theorem CellPath.mem_append {q : ℕ} {a b c : Fin (2 * q) × Fin (2 * q)}
    (P : CellPath q a b) (Q : CellPath q b c) {x : Fin (2 * q) × Fin (2 * q)} :
    x ∈ (P.append Q).cells → x ∈ P.cells ∨ x ∈ Q.cells := by
  intro hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_of_mem_tail h2)

/-- Horizontal cell path at row `r` from column `c₁` to column `c₂` (`c₁ ≤ c₂`). -/
private def hSegRight {q : ℕ} (r c₁ c₂ : Fin (2 * q)) (hle : c₁.1 ≤ c₂.1) :
    CellPath q (r, c₁) (r, c₂) where
  cells := (List.range (c₂.1 - c₁.1 + 1)).attach.map fun d =>
    (r, ⟨c₁.1 + d.1, by have := List.mem_range.mp d.2; have := c₂.2; omega⟩)
  hne := by simp
  hhead := by
    rw [List.head_eq_getElem_zero]
    simp only [List.getElem_map, List.getElem_attach, List.getElem_range]
    exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  hlast := by
    have hlen : (List.range (c₂.1 - c₁.1 + 1)).attach.length = c₂.1 - c₁.1 + 1 := by simp
    rw [List.getLast_eq_getElem]
    simp only [List.getElem_map, List.length_map, hlen, List.getElem_attach, List.getElem_range]
    exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  hstep := by
    intro i hi
    simp only [List.length_map, List.length_attach, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_attach, List.getElem_range, CellGridAdj]
    omega

private theorem hSegRight_mem {q : ℕ} (r c₁ c₂ : Fin (2 * q)) (hle : c₁.1 ≤ c₂.1)
    {x : Fin (2 * q) × Fin (2 * q)} :
    x ∈ (hSegRight r c₁ c₂ hle).cells → x.1 = r ∧ c₁.1 ≤ x.2.1 ∧ x.2.1 ≤ c₂.1 := by
  intro hx
  simp only [hSegRight, List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_range] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩

/-- Reverse a `CellPath`. -/
private def CellPath.reverse {q : ℕ} {a b : Fin (2 * q) × Fin (2 * q)}
    (P : CellPath q a b) : CellPath q b a where
  cells := P.cells.reverse
  hne := by simp [P.hne]
  hhead := by rw [List.head_reverse]; exact P.hlast
  hlast := by rw [List.getLast_reverse]; exact P.hhead
  hstep := by
    intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : P.cells.length - 1 - i = (P.cells.length - 1 - (i + 1)) + 1 := by omega
    have hs := P.hstep (P.cells.length - 1 - (i + 1)) (by omega)
    have hsym : ∀ u v : Fin (2 * q) × Fin (2 * q), CellGridAdj u v → CellGridAdj v u := by
      intro u v huv; unfold CellGridAdj at huv ⊢; omega
    apply hsym
    convert hs using 2

private theorem CellPath.mem_reverse {q : ℕ} {a b : Fin (2 * q) × Fin (2 * q)}
    (P : CellPath q a b) {x : Fin (2 * q) × Fin (2 * q)} :
    x ∈ P.reverse.cells ↔ x ∈ P.cells := by
  simp [CellPath.reverse]

/-- Horizontal cell path at row `r` from column `c₁` to column `c₂` (either direction). -/
private def hSeg {q : ℕ} (r c₁ c₂ : Fin (2 * q)) : CellPath q (r, c₁) (r, c₂) :=
  if h : c₁.1 ≤ c₂.1 then hSegRight r c₁ c₂ h
  else (hSegRight r c₂ c₁ (by omega)).reverse

private theorem hSeg_mem {q : ℕ} (r c₁ c₂ : Fin (2 * q)) {x : Fin (2 * q) × Fin (2 * q)} :
    x ∈ (hSeg r c₁ c₂).cells → x.1 = r ∧ min c₁.1 c₂.1 ≤ x.2.1 ∧ x.2.1 ≤ max c₁.1 c₂.1 := by
  unfold hSeg
  split_ifs with h
  · intro hx; obtain ⟨hr, h1, h2⟩ := hSegRight_mem r c₁ c₂ h hx; exact ⟨hr, by omega, by omega⟩
  · intro hx
    rw [CellPath.mem_reverse] at hx
    obtain ⟨hr, h1, h2⟩ := hSegRight_mem r c₂ c₁ (by omega) hx
    exact ⟨hr, by omega, by omega⟩

/-- Vertical cell path at column `c` from row `r₁` to row `r₂` (`r₁ ≤ r₂`). -/
private def vSegDown {q : ℕ} (r₁ r₂ c : Fin (2 * q)) (hle : r₁.1 ≤ r₂.1) :
    CellPath q (r₁, c) (r₂, c) where
  cells := (List.range (r₂.1 - r₁.1 + 1)).attach.map fun d =>
    (⟨r₁.1 + d.1, by have := List.mem_range.mp d.2; have := r₂.2; omega⟩, c)
  hne := by simp
  hhead := by
    rw [List.head_eq_getElem_zero]
    simp only [List.getElem_map, List.getElem_attach, List.getElem_range]
    exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  hlast := by
    have hlen : (List.range (r₂.1 - r₁.1 + 1)).attach.length = r₂.1 - r₁.1 + 1 := by simp
    rw [List.getLast_eq_getElem]
    simp only [List.getElem_map, List.length_map, hlen, List.getElem_attach, List.getElem_range]
    exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  hstep := by
    intro i hi
    simp only [List.length_map, List.length_attach, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_attach, List.getElem_range, CellGridAdj]
    omega

private theorem vSegDown_mem {q : ℕ} (r₁ r₂ c : Fin (2 * q)) (hle : r₁.1 ≤ r₂.1)
    {x : Fin (2 * q) × Fin (2 * q)} :
    x ∈ (vSegDown r₁ r₂ c hle).cells → x.2 = c ∧ r₁.1 ≤ x.1.1 ∧ x.1.1 ≤ r₂.1 := by
  intro hx
  simp only [vSegDown, List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_range] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩

/-- Vertical cell path at column `c` from row `r₁` to row `r₂` (either direction). -/
private def vSeg {q : ℕ} (r₁ r₂ c : Fin (2 * q)) : CellPath q (r₁, c) (r₂, c) :=
  if h : r₁.1 ≤ r₂.1 then vSegDown r₁ r₂ c h
  else (vSegDown r₂ r₁ c (by omega)).reverse

private theorem vSeg_mem {q : ℕ} (r₁ r₂ c : Fin (2 * q)) {x : Fin (2 * q) × Fin (2 * q)} :
    x ∈ (vSeg r₁ r₂ c).cells → x.2 = c ∧ min r₁.1 r₂.1 ≤ x.1.1 ∧ x.1.1 ≤ max r₁.1 r₂.1 := by
  unfold vSeg
  split_ifs with h
  · intro hx; obtain ⟨hc, h1, h2⟩ := vSegDown_mem r₁ r₂ c h hx; exact ⟨hc, by omega, by omega⟩
  · intro hx
    rw [CellPath.mem_reverse] at hx
    obtain ⟨hc, h1, h2⟩ := vSegDown_mem r₂ r₁ c (by omega) hx
    exact ⟨hc, by omega, by omega⟩

/-- Horizontal reflection `(r, c) ↦ (r, 2*q - 1 - c)` on cells of a `2q × 2q` workspace. -/
private def mirrorCell {q : ℕ} (p : Fin (2 * q) × Fin (2 * q)) : Fin (2 * q) × Fin (2 * q) :=
  (p.1, ⟨2 * q - 1 - p.2.1, by have := p.2.2; omega⟩)

private theorem mirrorCell_invol {q : ℕ} (p : Fin (2 * q) × Fin (2 * q)) :
    mirrorCell (mirrorCell p) = p := by
  ext <;> simp [mirrorCell]
  have := p.2.2; omega

private theorem mirrorCell_gridAdj {q : ℕ} {p₁ p₂ : Fin (2 * q) × Fin (2 * q)}
    (h : CellGridAdj p₁ p₂) : CellGridAdj (mirrorCell p₁) (mirrorCell p₂) := by
  dsimp only [CellGridAdj, mirrorCell] at h ⊢
  have := p₁.2.2; have := p₂.2.2; omega

private def CellPath.mirror {q : ℕ} {a b : Fin (2 * q) × Fin (2 * q)}
    (P : CellPath q a b) : CellPath q (mirrorCell a) (mirrorCell b) where
  cells := P.cells.map mirrorCell
  hne := by simp [P.hne]
  hhead := by rw [List.head_map]; exact congrArg mirrorCell P.hhead
  hlast := by rw [List.getLast_map]; exact congrArg mirrorCell P.hlast
  hstep := by
    intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map, List.getElem_map]
    exact mirrorCell_gridAdj (P.hstep i hi)

/-- **Monotone Rectangle Router**:
Given `p` strictly increasing source rows `s₀ < … < s_{p-1}` in column `L` and `p` strictly
increasing target rows `t₀ < … < t_{p-1}` in column `R` with `L + p < R`, produces `p` pairwise
vertex-disjoint `CellPath`s from `(s_k, L)` to `(t_k, R)` whose cells all lie in columns `[L, R]`,
whose rows all lie in `[min (s_k) (t_k), max (s_k) (t_k)]`, and every cell with column `< R - p`
lies on row `s_k`. -/
private theorem monotone_grid_router {q p : ℕ} (L R : Fin (2 * q)) (hLR : L.1 + p < R.1)
    (src tgt : Fin p → Fin (2 * q))
    (hsrc : ∀ k₁ k₂ : Fin p, k₁.1 < k₂.1 → (src k₁).1 < (src k₂).1)
    (htgt : ∀ k₁ k₂ : Fin p, k₁.1 < k₂.1 → (tgt k₁).1 < (tgt k₂).1) :
    ∃ P : ∀ k : Fin p, CellPath q (src k, L) (tgt k, R),
      (∀ k, ∀ x ∈ (P k).cells,
        L.1 ≤ x.2.1 ∧ x.2.1 ≤ R.1 ∧
        min (src k).1 (tgt k).1 ≤ x.1.1 ∧ x.1.1 ≤ max (src k).1 (tgt k).1 ∧
        (x.2.1 < R.1 - p → x.1 = src k) ∧
        (x.2.1 = L.1 → x.1 = src k) ∧
        (x.2.1 = R.1 → x.1 = tgt k)) ∧
      (∀ k₁ k₂ : Fin p, k₁ ≠ k₂ → ∀ x, x ∈ (P k₁).cells → x ∈ (P k₂).cells → False) := by
  let turnCol (k : Fin p) : Fin (2 * q) :=
    if (tgt k).1 < (src k).1 then ⟨R.1 - p + k.1, by have := R.2; have := k.2; omega⟩
    else ⟨R.1 - 1 - k.1, by have := R.2; have := k.2; omega⟩
  have hturn_range : ∀ k : Fin p, R.1 - p ≤ (turnCol k).1 ∧ (turnCol k).1 < R.1 := fun k => by
    have := k.2; have := R.2
    dsimp only [turnCol]; split_ifs <;> dsimp only <;> omega
  let P : ∀ k : Fin p, CellPath q (src k, L) (tgt k, R) := fun k =>
    ((hSeg (src k) L (turnCol k)).append (vSeg (src k) (tgt k) (turnCol k))).append (hSeg (tgt k) (turnCol k) R)
  have hP_mem : ∀ k x, x ∈ (P k).cells →
      (x.1.1 = (src k).1 ∧ L.1 ≤ x.2.1 ∧ x.2.1 ≤ (turnCol k).1) ∨
      (x.2.1 = (turnCol k).1 ∧ min (src k).1 (tgt k).1 ≤ x.1.1 ∧ x.1.1 ≤ max (src k).1 (tgt k).1) ∨
      (x.1.1 = (tgt k).1 ∧ (turnCol k).1 ≤ x.2.1 ∧ x.2.1 ≤ R.1) := by
    intro k x hx
    have htr := hturn_range k
    rcases CellPath.mem_append _ _ hx with h12 | h3
    · rcases CellPath.mem_append _ _ h12 with h1 | h2
      · obtain ⟨hr, c1, c2⟩ := hSeg_mem _ _ _ h1
        exact Or.inl ⟨congrArg Fin.val hr, by omega, by omega⟩
      · obtain ⟨hc, r1, r2⟩ := vSeg_mem _ _ _ h2
        exact Or.inr (Or.inl ⟨congrArg Fin.val hc, r1, r2⟩)
    · obtain ⟨hr, c1, c2⟩ := hSeg_mem _ _ _ h3
      exact Or.inr (Or.inr ⟨congrArg Fin.val hr, by omega, by omega⟩)
  refine ⟨P, ?_, ?_⟩
  · intro k x hx
    have htr := hturn_range k
    rcases hP_mem k x hx with ⟨hr, c1, c2⟩ | ⟨hc, r1, r2⟩ | ⟨hr, c1, c2⟩
    · refine ⟨by omega, by omega, by omega, by omega,
        fun _ => Fin.ext hr, fun _ => Fin.ext hr, fun hR => by omega⟩
    · refine ⟨by omega, by omega, r1, r2,
        fun hlt => by omega, fun hL => by omega, fun hR => by omega⟩
    · refine ⟨by omega, by omega, by omega, by omega,
        fun hlt => by omega, fun hL => by omega, fun _ => Fin.ext hr⟩
  · have hdisj_lt : ∀ k₁ k₂ : Fin p, k₁.1 < k₂.1 → ∀ x, x ∈ (P k₁).cells → x ∈ (P k₂).cells → False := by
      intro k₁ k₂ hlt x hx1 hx2
      have hs := hsrc k₁ k₂ hlt
      have ht := htgt k₁ k₂ hlt
      have ht1 := hturn_range k₁; have ht2 := hturn_range k₂
      by_cases hu1 : (tgt k₁).1 < (src k₁).1 <;> by_cases hu2 : (tgt k₂).1 < (src k₂).1
      · have hc_lt : (turnCol k₁).1 < (turnCol k₂).1 := by
          dsimp only [turnCol]; simp only [hu1, hu2, ↓reduceIte]; omega
        rcases hP_mem k₁ x hx1 with ⟨hr1, c1a, c1b⟩ | ⟨hc1, r1a, r1b⟩ | ⟨hr1, c1a, c1b⟩ <;>
          rcases hP_mem k₂ x hx2 with ⟨hr2, c2a, c2b⟩ | ⟨hc2, r2a, r2b⟩ | ⟨hr2, c2a, c2b⟩ <;> omega
      · rcases hP_mem k₁ x hx1 with ⟨hr1, _, _⟩ | ⟨_, _, r1b⟩ | ⟨hr1, _, _⟩ <;>
          rcases hP_mem k₂ x hx2 with ⟨hr2, _, _⟩ | ⟨_, r2a, _⟩ | ⟨hr2, _, _⟩ <;> omega
      · rcases hP_mem k₁ x hx1 with ⟨hr1, _, _⟩ | ⟨_, _, r1b⟩ | ⟨hr1, _, _⟩ <;>
          rcases hP_mem k₂ x hx2 with ⟨hr2, _, _⟩ | ⟨_, r2a, _⟩ | ⟨hr2, _, _⟩ <;> omega
      · have hc_gt : (turnCol k₂).1 < (turnCol k₁).1 := by
          dsimp only [turnCol]; simp only [hu1, hu2, ↓reduceIte]; omega
        rcases hP_mem k₁ x hx1 with ⟨hr1, c1a, c1b⟩ | ⟨hc1, r1a, r1b⟩ | ⟨hr1, c1a, c1b⟩ <;>
          rcases hP_mem k₂ x hx2 with ⟨hr2, c2a, c2b⟩ | ⟨hc2, r2a, r2b⟩ | ⟨hr2, c2a, c2b⟩ <;> omega
    intro k₁ k₂ hne x hx1 hx2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hdisj_lt k₁ k₂ hlt x hx1 hx2
    · exact hdisj_lt k₂ k₁ hgt x hx2 hx1

/-- Left-moving monotone router (horizontal mirror of `monotone_grid_router`):
from `(src k, R)` to `(tgt k, L)` with `L + p < R`, `src` and `tgt` strictly DECREASING,
and every cell with column `> L + p` lying on row `src k`. -/
private theorem monotone_grid_router_left {q p : ℕ} (L R : Fin (2 * q)) (hLR : L.1 + p < R.1)
    (src tgt : Fin p → Fin (2 * q))
    (hsrc : ∀ k₁ k₂ : Fin p, k₁.1 < k₂.1 → (src k₂).1 < (src k₁).1)
    (htgt : ∀ k₁ k₂ : Fin p, k₁.1 < k₂.1 → (tgt k₂).1 < (tgt k₁).1) :
    ∃ P : ∀ k : Fin p, CellPath q (src k, R) (tgt k, L),
      (∀ k, ∀ x ∈ (P k).cells,
        L.1 ≤ x.2.1 ∧ x.2.1 ≤ R.1 ∧
        min (src k).1 (tgt k).1 ≤ x.1.1 ∧ x.1.1 ≤ max (src k).1 (tgt k).1 ∧
        (L.1 + p < x.2.1 → x.1 = src k) ∧
        (x.2.1 = R.1 → x.1 = src k) ∧
        (x.2.1 = L.1 → x.1 = tgt k)) ∧
      (∀ k₁ k₂ : Fin p, k₁ ≠ k₂ → ∀ x, x ∈ (P k₁).cells → x ∈ (P k₂).cells → False) := by
  let L' : Fin (2 * q) := ⟨2 * q - 1 - R.1, by have := R.2; omega⟩
  let R' : Fin (2 * q) := ⟨2 * q - 1 - L.1, by have := L.2; omega⟩
  have hLR' : L'.1 + p < R'.1 := by dsimp [L', R']; have := L.2; have := R.2; omega
  let src' : Fin p → Fin (2 * q) := fun j => src ⟨p - 1 - j.1, by omega⟩
  let tgt' : Fin p → Fin (2 * q) := fun j => tgt ⟨p - 1 - j.1, by omega⟩
  obtain ⟨P', hP'_mem, hP'_disj⟩ := monotone_grid_router L' R' hLR' src' tgt'
    (fun k₁ k₂ h => hsrc ⟨p - 1 - k₂.1, by omega⟩ ⟨p - 1 - k₁.1, by omega⟩ (by dsimp only; omega))
    (fun k₁ k₂ h => htgt ⟨p - 1 - k₂.1, by omega⟩ ⟨p - 1 - k₁.1, by omega⟩ (by dsimp only; omega))
  let revIdx (k : Fin p) : Fin p := ⟨p - 1 - k.1, by omega⟩
  have hrev_invol : ∀ k : Fin p, revIdx (revIdx k) = k := fun k => Fin.ext (by dsimp [revIdx]; omega)
  have hsrc_rev : ∀ k : Fin p, src' (revIdx k) = src k := fun k => by
    dsimp only [src', revIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
  have htgt_rev : ∀ k : Fin p, tgt' (revIdx k) = tgt k := fun k => by
    dsimp only [tgt', revIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
  -- Build mirrored paths directly with explicit endpoint casts:
  have hex : ∀ k : Fin p,
      ∃ Q : CellPath q (src k, R) (tgt k, L),
        Q.cells = (P' (revIdx k)).cells.map mirrorCell := by
    intro k
    have hs : mirrorCell (src' (revIdx k), L') = (src k, R) :=
      Prod.ext (hsrc_rev k) (Fin.ext (by dsimp [mirrorCell, L']; have := R.2; omega))
    have ht : mirrorCell (tgt' (revIdx k), R') = (tgt k, L) :=
      Prod.ext (htgt_rev k) (Fin.ext (by dsimp [mirrorCell, R']; have := L.2; omega))
    let M := (P' (revIdx k)).mirror
    exact ⟨⟨M.cells, M.hne, M.hhead.trans hs, M.hlast.trans ht, M.hstep⟩, rfl⟩
  let P : ∀ k : Fin p, CellPath q (src k, R) (tgt k, L) := fun k => (hex k).choose
  have hP_eq : ∀ k, (P k).cells = (P' (revIdx k)).cells.map mirrorCell := fun k => (hex k).choose_spec
  refine ⟨P, ?_, ?_⟩
  · intro k x hx
    rw [hP_eq k, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hsp := hP'_mem (revIdx k) y hy
    rw [hsrc_rev k, htgt_rev k] at hsp
    have hL2 := L.2; have hR2 := R.2; have hy2 := y.2.2
    refine ⟨by dsimp [mirrorCell, R'] at *; omega,
            by dsimp [mirrorCell, L'] at *; omega,
            hsp.2.2.1, hsp.2.2.2.1,
            fun hgt => hsp.2.2.2.2.1 (by dsimp [mirrorCell, R'] at hgt ⊢; omega),
            fun hEq => hsp.2.2.2.2.2.1 (by dsimp [mirrorCell, L'] at hEq ⊢; omega),
            fun hEq => hsp.2.2.2.2.2.2 (by dsimp [mirrorCell, R'] at hEq ⊢; omega)⟩
  · intro k₁ k₂ hne x hx1 hx2
    rw [hP_eq k₁, List.mem_map] at hx1
    rw [hP_eq k₂, List.mem_map] at hx2
    obtain ⟨y₁, hy1, h1⟩ := hx1
    obtain ⟨y₂, hy2, h2⟩ := hx2
    have hy_eq : y₁ = y₂ := by
      have := congrArg mirrorCell (h1.trans h2.symm)
      rwa [mirrorCell_invol, mirrorCell_invol] at this
    subst hy_eq
    have hne' : revIdx k₁ ≠ revIdx k₂ := fun h => hne (by have := congrArg revIdx h; rwa [hrev_invol, hrev_invol] at this)
    exact hP'_disj (revIdx k₁) (revIdx k₂) hne' y₁ hy1 hy2

/-- Coordinate characterization of left/right cells in `Frame[t]`. -/
private theorem lr_coord {q t : ℕ} {p : Fin (2 * q) × Fin (2 * q)}
    (hfr : Workspace.inFrame q t p.1 p.2)
    (hlr : Workspace.frameSide q t p.1 p.2 = .left ∨ Workspace.frameSide q t p.1 p.2 = .right) :
    q - 1 - t < p.1.1 ∧ p.1.1 < q + t ∧
    (Workspace.frameSide q t p.1 p.2 = .right → p.2.1 = q + t) ∧
    (Workspace.frameSide q t p.1 p.2 = .left → p.2.1 = q - 1 - t) := by
  have htq := hfr.1
  have hrm : q - 1 - t ≤ p.1.1 ∧ p.1.1 ≤ q + t := by
    rcases hfr.2 with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, b, c⟩ | ⟨_, b, c⟩ <;> omega
  have hr_ne1 : p.1.1 ≠ q - 1 - t := fun heq => by
    unfold Workspace.frameSide at hlr; simp [heq] at hlr
  have hr_ne2 : p.1.1 ≠ q + t := fun heq => by
    unfold Workspace.frameSide at hlr
    have hne : q + t ≠ q - 1 - t := by omega
    simp [heq, hne] at hlr
  refine ⟨by omega, by omega, fun hR => ?_, fun hL => ?_⟩
  · rcases hfr.2 with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩
    · omega
    · omega
    · exfalso; unfold Workspace.frameSide at hR
      have : p.2.1 ≠ q + t := by omega
      simp [hr_ne1, hr_ne2, this] at hR
    · exact hc
  · rcases hfr.2 with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩
    · omega
    · omega
    · exact hc
    · exfalso; unfold Workspace.frameSide at hL
      simp [hr_ne1, hr_ne2, hc] at hL

/-- Helper: `frameLt`-increasing left/right cells split cleanly at a threshold `a`:
indices `< a` are `.right` with strictly increasing rows, and indices `≥ a` are `.left`
with strictly decreasing rows. -/
private theorem lr_split {q t m : ℕ} (C : Fin m → Fin (2 * q) × Fin (2 * q))
    (_hfr : ∀ k, Workspace.inFrame q t (C k).1 (C k).2)
    (hlr : ∀ k, Workspace.frameSide q t (C k).1 (C k).2 = .left ∨
      Workspace.frameSide q t (C k).1 (C k).2 = .right)
    (hord : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → Workspace.frameLt q t (C k₁) (C k₂)) :
    ∃ a ≤ m,
      (∀ k : Fin m, k.1 < a → Workspace.frameSide q t (C k).1 (C k).2 = .right) ∧
      (∀ k : Fin m, a ≤ k.1 → Workspace.frameSide q t (C k).1 (C k).2 = .left) ∧
      (∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → k₂.1 < a → (C k₁).1.1 < (C k₂).1.1) ∧
      (∀ k₁ k₂ : Fin m, a ≤ k₁.1 → k₁.1 < k₂.1 → (C k₂).1.1 < (C k₁).1.1) := by
  classical
  -- `a` = number of `.right` cells (or first index of a `.left` cell).
  have hmono : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 →
      Workspace.frameSide q t (C k₁).1 (C k₁).2 = .left →
      Workspace.frameSide q t (C k₂).1 (C k₂).2 = .left := by
    intro k₁ k₂ hlt h1L
    rcases hlr k₂ with h2L | h2R
    · exact h2L
    · exfalso
      have hrank := Workspace.frameRank_lt_iff.mp (hord k₁ k₂ hlt)
      unfold Workspace.frameRank at hrank
      rw [h1L, h2R] at hrank; dsimp only at hrank
      have h1 := (C k₁).1.2; have h2 := (C k₂).1.2; omega
  let S_left := (Finset.univ : Finset (Fin m)).filter fun k => Workspace.frameSide q t (C k).1 (C k).2 = .left
  by_cases hne : S_left.Nonempty
  · let k0 := S_left.min' hne
    have hk0_L : Workspace.frameSide q t (C k0).1 (C k0).2 = .left := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    refine ⟨k0.1, le_of_lt k0.2, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases hlr k with hL | hR
      · exfalso
        have hle := Finset.min'_le S_left k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
        change k0.1 ≤ k.1 at hle; omega
      · exact hR
    · intro k hk
      rcases eq_or_lt_of_le hk with heq | hlt
      · have : k = k0 := Fin.ext heq.symm; rw [this]; exact hk0_L
      · exact hmono k0 k hlt hk0_L
    · intro k₁ k₂ h12 h2a
      have h1R : Workspace.frameSide q t (C k₁).1 (C k₁).2 = .right := by
        rcases hlr k₁ with hL | hR
        · have hle := Finset.min'_le S_left k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
          change k0.1 ≤ k₁.1 at hle; omega
        · exact hR
      have h2R : Workspace.frameSide q t (C k₂).1 (C k₂).2 = .right := by
        rcases hlr k₂ with hL | hR
        · have hle := Finset.min'_le S_left k₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
          change k0.1 ≤ k₂.1 at hle; omega
        · exact hR
      have hrank := Workspace.frameRank_lt_iff.mp (hord k₁ k₂ h12)
      unfold Workspace.frameRank at hrank; rw [h1R, h2R] at hrank; dsimp only at hrank
      have h1 := (C k₁).1.2; have h2 := (C k₂).1.2; omega
    · intro k₁ k₂ h1a h12
      have h1L : Workspace.frameSide q t (C k₁).1 (C k₁).2 = .left := by
        rcases eq_or_lt_of_le h1a with heq | hlt
        · have : k₁ = k0 := Fin.ext heq.symm; rw [this]; exact hk0_L
        · exact hmono k0 k₁ hlt hk0_L
      have h2L : Workspace.frameSide q t (C k₂).1 (C k₂).2 = .left := hmono k₁ k₂ h12 h1L
      have hrank := Workspace.frameRank_lt_iff.mp (hord k₁ k₂ h12)
      unfold Workspace.frameRank at hrank; rw [h1L, h2L] at hrank; dsimp only at hrank
      have h1 := (C k₁).1.2; have h2 := (C k₂).1.2; omega
  · -- All cells are `.right`.
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hallR : ∀ k : Fin m, Workspace.frameSide q t (C k).1 (C k).2 = .right := fun k => by
      rcases hlr k with hL | hR
      · exfalso
        have : k ∈ S_left := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
        rw [hne] at this; simp at this
      · exact hR
    refine ⟨m, le_rfl, fun k _ => hallR k, fun k hk => absurd hk (not_le_of_gt k.2), ?_, fun k₁ _ h1a => absurd h1a (not_le_of_gt k₁.2)⟩
    intro k₁ k₂ h12 _
    have hrank := Workspace.frameRank_lt_iff.mp (hord k₁ k₂ h12)
    unfold Workspace.frameRank at hrank; rw [hallR k₁, hallR k₂] at hrank; dsimp only at hrank
    have h1 := (C k₁).1.2; have h2 := (C k₂).1.2; omega

set_option maxHeartbeats 1000000 in
/-- **Grid Patch Router (`a ≤ b` case)**:
Routes `m ≤ η` ordered left/right cells `N` in `Frame[ℓ*]` to `M` in `Frame[ℓ]`
(`ℓ* + 2 * η + 2 ≤ ℓ < q`, `a ≤ b`) via vertex-disjoint `CellPath`s whose internal cells all have
`ℓ* < cellFrame < ℓ` and none of whose cells lie in an up-noose of `Frame[t]` for any `t` with
`ℓ* ≤ t < ℓ - η`. -/
private theorem grid_patch_cells_le {q ℓstar ℓ η m a b : ℕ}
    (hgap : ℓstar + 2 * η + 2 ≤ ℓ) (hℓq : ℓ < q) (hmη : m ≤ η) (hab : a ≤ b)
    (N M : Fin m → Fin (2 * q) × Fin (2 * q))
    (hNfr : ∀ k, Workspace.inFrame q ℓstar (N k).1 (N k).2)
    (hNlr : ∀ k, Workspace.frameSide q ℓstar (N k).1 (N k).2 = .left ∨
      Workspace.frameSide q ℓstar (N k).1 (N k).2 = .right)
    (hMfr : ∀ k, Workspace.inFrame q ℓ (M k).1 (M k).2)
    (hMlr : ∀ k, Workspace.frameSide q ℓ (M k).1 (M k).2 = .left ∨
      Workspace.frameSide q ℓ (M k).1 (M k).2 = .right)
    (ha_le : a ≤ m) (hb_le : b ≤ m)
    (hNR : ∀ k : Fin m, k.1 < a → Workspace.frameSide q ℓstar (N k).1 (N k).2 = .right)
    (hNL : ∀ k : Fin m, a ≤ k.1 → Workspace.frameSide q ℓstar (N k).1 (N k).2 = .left)
    (hN_inc : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → k₂.1 < a → (N k₁).1.1 < (N k₂).1.1)
    (hN_dec : ∀ k₁ k₂ : Fin m, a ≤ k₁.1 → k₁.1 < k₂.1 → (N k₂).1.1 < (N k₁).1.1)
    (hMR : ∀ k : Fin m, k.1 < b → Workspace.frameSide q ℓ (M k).1 (M k).2 = .right)
    (hML : ∀ k : Fin m, b ≤ k.1 → Workspace.frameSide q ℓ (M k).1 (M k).2 = .left)
    (hM_inc : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → k₂.1 < b → (M k₁).1.1 < (M k₂).1.1)
    (hM_dec : ∀ k₁ k₂ : Fin m, b ≤ k₁.1 → k₁.1 < k₂.1 → (M k₂).1.1 < (M k₁).1.1) :
    ∃ P : ∀ k : Fin m, CellPath q (N k) (M k),
      (∀ k, ∀ x ∈ (P k).cells,
        x = N k ∨ x = M k ∨ (ℓstar < Workspace.cellFrame x.1 x.2 ∧ Workspace.cellFrame x.1 x.2 < ℓ)) ∧
      (∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ x, x ∈ (P k₁).cells → x ∈ (P k₂).cells → False) ∧
      (∀ k, ∀ x ∈ (P k).cells, ∀ t, ℓstar ≤ t → t < ℓ - η →
        Workspace.inFrame q t x.1 x.2 → Workspace.frameSide q t x.1 x.2 ≠ .up) := by
  -- Columns for Stage 1 -> Stage 2 handoff:
  let w := b - a
  let cR0 : Fin (2 * q) := ⟨q + ℓstar + 1, by omega⟩
  let cR1 : Fin (2 * q) := ⟨q + ℓ, by omega⟩
  let cL0 : Fin (2 * q) := ⟨q - 1 - ℓstar - (w + 1), by omega⟩
  let cL1 : Fin (2 * q) := ⟨q - 1 - ℓ, by omega⟩
  -- Right stage-2 source/target rows (`Fin b`):
  let srcR : Fin b → Fin (2 * q) := fun j =>
    if h : j.1 < a then (N ⟨j.1, by omega⟩).1
    else ⟨q + ℓstar + (j.1 - a + 1), by omega⟩
  let tgtR : Fin b → Fin (2 * q) := fun j => (M ⟨j.1, by omega⟩).1
  have hsrcR_inc : ∀ j₁ j₂ : Fin b, j₁.1 < j₂.1 → (srcR j₁).1 < (srcR j₂).1 := by
    intro j₁ j₂ hlt
    dsimp only [srcR]
    by_cases h1 : j₁.1 < a <;> by_cases h2 : j₂.1 < a
    · simp only [h1, h2, ↓reduceDIte]
      exact hN_inc ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩ hlt h2
    · simp only [h1, h2, ↓reduceDIte]
      have hcoord := lr_coord (hNfr ⟨j₁.1, by omega⟩) (hNlr ⟨j₁.1, by omega⟩)
      omega
    · omega
    · simp only [h1, h2, ↓reduceDIte]; omega
  have htgtR_inc : ∀ j₁ j₂ : Fin b, j₁.1 < j₂.1 → (tgtR j₁).1 < (tgtR j₂).1 := fun j₁ j₂ hlt =>
    hM_inc ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩ hlt j₂.2
  obtain ⟨PR, hPR_mem, hPR_disj⟩ := monotone_grid_router cR0 cR1 (by dsimp [cR0, cR1]; omega) srcR tgtR hsrcR_inc htgtR_inc
  -- Left stage-2 source/target rows (`Fin (m - b)`):
  let mL := m - b
  let srcL : Fin mL → Fin (2 * q) := fun j => (N ⟨b + j.1, by omega⟩).1
  let tgtL : Fin mL → Fin (2 * q) := fun j => (M ⟨b + j.1, by omega⟩).1
  have hsrcL_dec : ∀ j₁ j₂ : Fin mL, j₁.1 < j₂.1 → (srcL j₂).1 < (srcL j₁).1 := fun j₁ j₂ hlt =>
    hN_dec ⟨b + j₁.1, by omega⟩ ⟨b + j₂.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have htgtL_dec : ∀ j₁ j₂ : Fin mL, j₁.1 < j₂.1 → (tgtL j₂).1 < (tgtL j₁).1 := fun j₁ j₂ hlt =>
    hM_dec ⟨b + j₁.1, by omega⟩ ⟨b + j₂.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨PL, hPL_mem, hPL_disj⟩ := monotone_grid_router_left cL1 cL0 (by dsimp [cL1, cL0, w, mL]; omega) srcL tgtL hsrcL_dec htgtL_dec
  -- Build Stage-1 + Stage-2 path for each `k : Fin m` in a clean existential form.
  have hbuild : ∀ k : Fin m,
      ∃ Q : CellPath q (N k) (M k),
        (k.1 < a → ∀ x ∈ Q.cells,
          x = N k ∨
          ∃ hk : k.1 < b, x ∈ (PR ⟨k.1, hk⟩).cells) ∧
        (a ≤ k.1 ∧ k.1 < b → ∀ x ∈ Q.cells,
          let d := k.1 - a + 1
          (x.1 = (N k).1 ∧ q - 1 - ℓstar - d ≤ x.2.1 ∧ x.2.1 ≤ q - 1 - ℓstar) ∨
          (x.2.1 = q - 1 - ℓstar - d ∧ (N k).1.1 ≤ x.1.1 ∧ x.1.1 ≤ q + ℓstar + d) ∨
          (x.1.1 = q + ℓstar + d ∧ q - 1 - ℓstar - d ≤ x.2.1 ∧ x.2.1 ≤ q + ℓstar + 1) ∨
          ∃ hk : k.1 < b, x ∈ (PR ⟨k.1, hk⟩).cells) ∧
        (b ≤ k.1 → ∀ x ∈ Q.cells,
          (x.1 = (N k).1 ∧ q - 1 - ℓstar - (w + 1) ≤ x.2.1 ∧ x.2.1 ≤ q - 1 - ℓstar) ∨
          ∃ hk : k.1 - b < mL, x ∈ (PL ⟨k.1 - b, hk⟩).cells) := by
    intro k
    have hNc := lr_coord (hNfr k) (hNlr k)
    have hMc := lr_coord (hMfr k) (hMlr k)
    by_cases hka : k.1 < a
    · have hkb : k.1 < b := by omega
      have hNcol : (N k).2 = ⟨q + ℓstar, by omega⟩ := Fin.ext (hNc.2.2.1 (hNR k hka))
      have hMcol : (M k).2 = cR1 := Fin.ext (hMc.2.2.1 (hMR k hkb))
      have hN_eq : ((N k).1, (⟨q + ℓstar, by omega⟩ : Fin (2 * q))) = N k := Prod.ext rfl hNcol.symm
      have hM_eq : (tgtR ⟨k.1, hkb⟩, cR1) = M k := Prod.ext rfl hMcol.symm
      have hS_eq : (srcR ⟨k.1, hkb⟩, cR0) = ((N k).1, cR0) := by
        ext
        · dsimp [srcR]; simp [hka]
        · rfl
      let s1 : CellPath q ((N k).1, ⟨q + ℓstar, by omega⟩) ((N k).1, cR0) :=
        hSeg (N k).1 ⟨q + ℓstar, by omega⟩ cR0
      let s2 : CellPath q ((N k).1, cR0) (M k) :=
        ⟨(PR ⟨k.1, hkb⟩).cells, (PR ⟨k.1, hkb⟩).hne, (PR ⟨k.1, hkb⟩).hhead.trans hS_eq,
          (PR ⟨k.1, hkb⟩).hlast.trans hM_eq, (PR ⟨k.1, hkb⟩).hstep⟩
      let raw := s1.append s2
      let Q : CellPath q (N k) (M k) := ⟨raw.cells, raw.hne, raw.hhead.trans hN_eq, raw.hlast, raw.hstep⟩
      refine ⟨Q, fun _ x hx => ?_, fun h => by omega, fun h => by omega⟩
      rcases CellPath.mem_append s1 s2 hx with h1 | h2
      · obtain ⟨hr, c1, c2⟩ := hSeg_mem _ _ _ h1
        have hcases : x.2.1 = q + ℓstar ∨ x.2.1 = q + ℓstar + 1 := by dsimp [cR0] at c1 c2; omega
        rcases hcases with h0 | h1'
        · left; exact Prod.ext hr (Fin.ext (by rw [h0, hNcol]))
        · right; refine ⟨hkb, ?_⟩
          have hx_eq : x = (srcR ⟨k.1, hkb⟩, cR0) := by
            refine Prod.ext (hr.trans (by dsimp [srcR]; simp [hka])) (Fin.ext (by dsimp [cR0]; exact h1'))
          rw [hx_eq]
          have hmem := List.head_mem (PR ⟨k.1, hkb⟩).hne
          rwa [(PR ⟨k.1, hkb⟩).hhead] at hmem
      · exact Or.inr ⟨hkb, h2⟩
    · by_cases hkb : k.1 < b
      · -- Bottom-wrap `a ≤ k < b`:
        let d := k.1 - a + 1
        have hNcol : (N k).2 = ⟨q - 1 - ℓstar, by omega⟩ := Fin.ext (hNc.2.2.2 (hNL k (by omega)))
        have hMcol : (M k).2 = cR1 := Fin.ext (hMc.2.2.1 (hMR k hkb))
        let cD : Fin (2 * q) := ⟨q - 1 - ℓstar - d, by omega⟩
        let rD : Fin (2 * q) := ⟨q + ℓstar + d, by omega⟩
        let seg1a := hSeg (N k).1 ⟨q - 1 - ℓstar, by omega⟩ cD
        let seg1b := vSeg (N k).1 rD cD
        let seg1c := hSeg rD cD cR0
        have hN_eq : ((N k).1, (⟨q - 1 - ℓstar, by omega⟩ : Fin (2 * q))) = N k := Prod.ext rfl hNcol.symm
        have hM_eq : (tgtR ⟨k.1, hkb⟩, cR1) = M k := Prod.ext rfl hMcol.symm
        have hS_eq : (srcR ⟨k.1, hkb⟩, cR0) = (rD, cR0) := by
          ext
          · dsimp [srcR, rD, d]; simp [hka]
          · rfl
        let s2 : CellPath q (rD, cR0) (M k) :=
          ⟨(PR ⟨k.1, hkb⟩).cells, (PR ⟨k.1, hkb⟩).hne, (PR ⟨k.1, hkb⟩).hhead.trans hS_eq,
            (PR ⟨k.1, hkb⟩).hlast.trans hM_eq, (PR ⟨k.1, hkb⟩).hstep⟩
        let raw := ((seg1a.append seg1b).append seg1c).append s2
        let Q : CellPath q (N k) (M k) := ⟨raw.cells, raw.hne, raw.hhead.trans hN_eq, raw.hlast, raw.hstep⟩
        refine ⟨Q, fun h => by omega, fun _ x hx => ?_, fun h => by omega⟩
        rcases CellPath.mem_append _ s2 hx with h123 | h4
        · rcases CellPath.mem_append _ seg1c h123 with h12 | h3
          · rcases CellPath.mem_append seg1a seg1b h12 with h1 | h2
            · obtain ⟨hr, c1, c2⟩ := hSeg_mem _ _ _ h1
              left; exact ⟨hr, by dsimp [cD, d] at c1 ⊢; omega, by dsimp [cD, d] at c2 ⊢; omega⟩
            · obtain ⟨hc, r1, r2⟩ := vSeg_mem _ _ _ h2
              right; left
              exact ⟨by rw [hc], by dsimp [rD, d] at r1 ⊢; omega, by dsimp [rD, d] at r2 ⊢; omega⟩
          · obtain ⟨hr, c1, c2⟩ := hSeg_mem _ _ _ h3
            right; right; left
            exact ⟨by rw [hr], by dsimp [cD, cR0, d] at c1 ⊢; omega, by dsimp [cD, cR0, d] at c2 ⊢; omega⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hkb, h4⟩))
      · -- Left-staying `b ≤ k < m`:
        have hkL : k.1 - b < mL := by dsimp [mL]; omega
        have hNcol : (N k).2 = ⟨q - 1 - ℓstar, by omega⟩ := Fin.ext (hNc.2.2.2 (hNL k (by omega)))
        have hMcol : (M k).2 = cL1 := Fin.ext (hMc.2.2.2 (hML k (by omega)))
        have hN_eq : ((N k).1, (⟨q - 1 - ℓstar, by omega⟩ : Fin (2 * q))) = N k := Prod.ext rfl hNcol.symm
        have hkb_eq : (⟨b + (k.1 - b), by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
        have hS_eq : (srcL ⟨k.1 - b, hkL⟩, cL0) = ((N k).1, cL0) := by
          dsimp [srcL]; rw [hkb_eq]
        have hM_eq : (tgtL ⟨k.1 - b, hkL⟩, cL1) = M k := by
          refine Prod.ext ?_ hMcol.symm
          dsimp [tgtL]; rw [hkb_eq]
        let s1 := hSeg (N k).1 ⟨q - 1 - ℓstar, by omega⟩ cL0
        let s2 : CellPath q ((N k).1, cL0) (M k) :=
          ⟨(PL ⟨k.1 - b, hkL⟩).cells, (PL ⟨k.1 - b, hkL⟩).hne, (PL ⟨k.1 - b, hkL⟩).hhead.trans hS_eq,
            (PL ⟨k.1 - b, hkL⟩).hlast.trans hM_eq, (PL ⟨k.1 - b, hkL⟩).hstep⟩
        let raw := s1.append s2
        let Q : CellPath q (N k) (M k) := ⟨raw.cells, raw.hne, raw.hhead.trans hN_eq, raw.hlast, raw.hstep⟩
        refine ⟨Q, fun h => by omega, fun h => by omega, fun _ x hx => ?_⟩
        rcases CellPath.mem_append s1 s2 hx with h1 | h2
        · obtain ⟨hr, c1, c2⟩ := hSeg_mem _ _ _ h1
          left; exact ⟨hr, by dsimp [cL0, w] at c1 ⊢; omega, by dsimp [cL0, w] at c2 ⊢; omega⟩
        · exact Or.inr ⟨hkL, h2⟩
  choose P hP_spec using hbuild
  -- Helper: `cellFrame` bounds from row/column bounds.
  have hcf_bounds : ∀ (x : Fin (2 * q) × Fin (2 * q)),
      (x.1.1 < q - 1 - ℓstar ∨ q + ℓstar < x.1.1 ∨ x.2.1 < q - 1 - ℓstar ∨ q + ℓstar < x.2.1) →
      ℓstar < Workspace.cellFrame x.1 x.2 := by
    intro x hx; unfold Workspace.cellFrame; split_ifs <;> omega
  have hcf_lt : ∀ (x : Fin (2 * q) × Fin (2 * q)),
      q - 1 - ℓ < x.1.1 → x.1.1 < q + ℓ → q - 1 - ℓ < x.2.1 → x.2.1 < q + ℓ →
      Workspace.cellFrame x.1 x.2 < ℓ := by
    intro x h1 h2 h3 h4; unfold Workspace.cellFrame; split_ifs <;> omega
  refine ⟨P, ?_, ?_, ?_⟩
  · -- (1) Internal cells strictly in `Frame[ℓ* + 1 .. ℓ - 1]`:
    intro k x hx
    have hNc := lr_coord (hNfr k) (hNlr k)
    have hMc := lr_coord (hMfr k) (hMlr k)
    by_cases hka : k.1 < a
    · rcases (hP_spec k).1 hka x hx with rfl | ⟨hkb, hxR⟩
      · exact Or.inl rfl
      · have hsp := hPR_mem ⟨k.1, hkb⟩ x hxR
        by_cases hR : x.2.1 = q + ℓ
        · right; left
          have hxr := hsp.2.2.2.2.2.2 (by dsimp [cR1]; exact hR)
          exact Prod.ext hxr (Fin.ext (hR.trans (hMc.2.2.1 (hMR k hkb)).symm))
        · right; right
          have hsr : q - 1 - ℓ < (srcR ⟨k.1, hkb⟩).1 ∧ (srcR ⟨k.1, hkb⟩).1 < q + ℓ := by
            dsimp [srcR]; simp only [hka, ↓reduceDIte]; omega
          refine ⟨hcf_bounds x (Or.inr (Or.inr (Or.inr (by dsimp [cR0] at hsp; omega)))),
            hcf_lt x (by dsimp [tgtR] at hsp; omega) (by dsimp [tgtR] at hsp; omega)
              (by dsimp [cR0] at hsp; omega) (by dsimp [cR1] at hsp; omega)⟩
    · by_cases hkb : k.1 < b
      · rcases (hP_spec k).2.1 ⟨by omega, hkb⟩ x hx with ⟨hr, c1, c2⟩ | ⟨hc, r1, r2⟩ | ⟨hr, c1, c2⟩ | ⟨hkb', hxR⟩
        · by_cases hc0 : x.2.1 = q - 1 - ℓstar
          · left; exact Prod.ext hr (Fin.ext (hc0.trans (hNc.2.2.2 (hNL k (by omega))).symm))
          · right; right
            exact ⟨hcf_bounds x (Or.inr (Or.inr (Or.inl (by omega)))),
              hcf_lt x (by rw [hr]; omega) (by rw [hr]; omega) (by omega) (by omega)⟩
        · right; right
          exact ⟨hcf_bounds x (Or.inr (Or.inr (Or.inl (by omega)))),
            hcf_lt x (by omega) (by omega) (by omega) (by omega)⟩
        · right; right
          exact ⟨hcf_bounds x (Or.inr (Or.inl (by omega))),
            hcf_lt x (by omega) (by omega) (by omega) (by omega)⟩
        · have hsp := hPR_mem ⟨k.1, hkb'⟩ x hxR
          by_cases hR : x.2.1 = q + ℓ
          · right; left
            have hxr := hsp.2.2.2.2.2.2 (by dsimp [cR1]; exact hR)
            exact Prod.ext hxr (Fin.ext (hR.trans (hMc.2.2.1 (hMR k hkb)).symm))
          · right; right
            have hsr : q - 1 - ℓ < (srcR ⟨k.1, hkb'⟩).1 ∧ (srcR ⟨k.1, hkb'⟩).1 < q + ℓ := by
              dsimp [srcR]; simp only [hka, ↓reduceDIte]; omega
            refine ⟨hcf_bounds x (Or.inr (Or.inr (Or.inr (by dsimp [cR0] at hsp; omega)))),
              hcf_lt x (by dsimp [tgtR] at hsp; omega) (by dsimp [tgtR] at hsp; omega)
                (by dsimp [cR0] at hsp; omega) (by dsimp [cR1] at hsp; omega)⟩
      · rcases (hP_spec k).2.2 (by omega) x hx with ⟨hr, c1, c2⟩ | ⟨hkL, hxL⟩
        · by_cases hc0 : x.2.1 = q - 1 - ℓstar
          · left; exact Prod.ext hr (Fin.ext (hc0.trans (hNc.2.2.2 (hNL k (by omega))).symm))
          · right; right
            exact ⟨hcf_bounds x (Or.inr (Or.inr (Or.inl (by omega)))),
              hcf_lt x (by rw [hr]; omega) (by rw [hr]; omega) (by dsimp [w] at c1; omega) (by omega)⟩
        · have hsp := hPL_mem ⟨k.1 - b, hkL⟩ x hxL
          have hkb_eq : (⟨b + (k.1 - b), by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
          by_cases hL : x.2.1 = q - 1 - ℓ
          · right; left
            have hxr := hsp.2.2.2.2.2.2 (by dsimp [cL1]; exact hL)
            dsimp [tgtL] at hxr; rw [hkb_eq] at hxr
            exact Prod.ext hxr (Fin.ext (hL.trans (hMc.2.2.2 (hML k (by omega))).symm))
          · right; right
            dsimp only [srcL, tgtL] at hsp; rw [hkb_eq] at hsp
            refine ⟨hcf_bounds x (Or.inr (Or.inr (Or.inl (by dsimp [cL0, w] at hsp; omega)))),
              hcf_lt x (by omega) (by omega) (by dsimp [cL1] at hsp; omega) (by dsimp [cL0, w] at hsp; omega)⟩
  · -- (2) Pairwise disjointness across all pairs `k₁ < k₂`:
    have hdisj_lt : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → ∀ x, x ∈ (P k₁).cells → x ∈ (P k₂).cells → False := by
      intro k₁ k₂ hlt x hx1 hx2
      have hN1 := lr_coord (hNfr k₁) (hNlr k₁)
      have hN2 := lr_coord (hNfr k₂) (hNlr k₂)
      by_cases h1a : k₁.1 < a <;> by_cases h2a : k₂.1 < a
      · -- Both `< a` (right-staying):
        have h1b : k₁.1 < b := by omega
        have h2b : k₂.1 < b := by omega
        have h1col := hN1.2.2.1 (hNR k₁ h1a)
        have h2col := hN2.2.2.1 (hNR k₂ h2a)
        have hrow_lt := hN_inc k₁ k₂ hlt h2a
        rcases (hP_spec k₁).1 h1a x hx1 with h1N | ⟨_, h1R⟩ <;>
          rcases (hP_spec k₂).1 h2a x hx2 with h2N | ⟨_, h2R⟩
        · have := congrArg (fun p => p.1.1) (h1N.symm.trans h2N); omega
        · rw [h1N] at h2R; have hsp := hPR_mem ⟨k₂.1, h2b⟩ _ h2R; dsimp [cR0] at hsp; omega
        · rw [h2N] at h1R; have hsp := hPR_mem ⟨k₁.1, h1b⟩ _ h1R; dsimp [cR0] at hsp; omega
        · exact hPR_disj ⟨k₁.1, h1b⟩ ⟨k₂.1, h2b⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) x h1R h2R
      · by_cases h2b : k₂.1 < b
        · -- `k₁ < a`, `a ≤ k₂ < b`:
          have h1b : k₁.1 < b := by omega
          have h1col := hN1.2.2.1 (hNR k₁ h1a)
          rcases (hP_spec k₁).1 h1a x hx1 with rfl | ⟨_, h1R⟩
          · rcases (hP_spec k₂).2.1 ⟨by omega, h2b⟩ _ hx2 with ⟨_, _, c2⟩ | ⟨hc, _, _⟩ | ⟨hr, _, _⟩ | ⟨_, h2R⟩
            · omega
            · omega
            · omega
            · have hsp := hPR_mem ⟨k₂.1, h2b⟩ _ h2R; dsimp [cR0] at hsp; omega
          · have hsp1 := hPR_mem ⟨k₁.1, h1b⟩ x h1R
            rcases (hP_spec k₂).2.1 ⟨by omega, h2b⟩ x hx2 with ⟨_, _, c2⟩ | ⟨hc, _, _⟩ | ⟨hr, c1, c2⟩ | ⟨_, h2R⟩
            · dsimp [cR0] at hsp1; omega
            · dsimp [cR0] at hsp1; omega
            · have hc0 : x.2.1 = cR0.1 := by dsimp [cR0] at hsp1 ⊢; omega
              have hxr := hsp1.2.2.2.2.2.1 hc0
              dsimp [srcR] at hxr; simp only [h1a, ↓reduceDIte] at hxr
              rw [hxr] at hr; omega
            · exact hPR_disj ⟨k₁.1, h1b⟩ ⟨k₂.1, h2b⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) x h1R h2R
        · -- `k₁ < a`, `b ≤ k₂`: `k₁` has col `≥ q + ℓ*`, `k₂` has col `≤ q - 1 - ℓ*`!
          have h1b : k₁.1 < b := by omega
          have h1col := hN1.2.2.1 (hNR k₁ h1a)
          have h1c : q + ℓstar ≤ x.2.1 := by
            rcases (hP_spec k₁).1 h1a x hx1 with rfl | ⟨_, h1R⟩
            · omega
            · have hsp := hPR_mem ⟨k₁.1, h1b⟩ x h1R; dsimp [cR0] at hsp; omega
          have h2c : x.2.1 ≤ q - 1 - ℓstar := by
            rcases (hP_spec k₂).2.2 (by omega) x hx2 with ⟨_, _, c2⟩ | ⟨hkL, h2L⟩
            · exact c2
            · have hsp := hPL_mem ⟨k₂.1 - b, hkL⟩ x h2L; dsimp [cL0, w] at hsp; omega
          omega
      · omega
      · by_cases h1b : k₁.1 < b <;> by_cases h2b : k₂.1 < b
        · -- Both bottom-wrap `a ≤ k₁ < k₂ < b`: `r₁ > r₂` and `d₁ < d₂`!
          have hr_gt := hN_dec k₁ k₂ (by omega) hlt
          rcases (hP_spec k₁).2.1 ⟨by omega, h1b⟩ x hx1 with ⟨hr1, c1a, c1b⟩ | ⟨hc1, r1a, r1b⟩ | ⟨hr1, c1a, c1b⟩ | ⟨_, h1R⟩ <;>
            rcases (hP_spec k₂).2.1 ⟨by omega, h2b⟩ x hx2 with ⟨hr2, c2a, c2b⟩ | ⟨hc2, r2a, r2b⟩ | ⟨hr2, c2a, c2b⟩ | ⟨_, h2R⟩
          · rw [hr1] at hr2; omega
          · omega
          · rw [hr1] at hr2; omega
          · have hsp := hPR_mem ⟨k₂.1, h2b⟩ x h2R; dsimp [cR0] at hsp; omega
          · rw [hr2] at r1a; omega
          · omega
          · omega
          · have hsp := hPR_mem ⟨k₂.1, h2b⟩ x h2R; dsimp [cR0] at hsp; omega
          · rw [hr2] at hr1; omega
          · omega
          · omega
          · have hsp := hPR_mem ⟨k₂.1, h2b⟩ x h2R
            have hc0 : x.2.1 = cR0.1 := by dsimp [cR0] at hsp ⊢; omega
            have hxr := hsp.2.2.2.2.2.1 hc0
            dsimp [srcR] at hxr; simp only [h2a, ↓reduceDIte] at hxr
            rw [hxr] at hr1; dsimp at hr1; omega
          · have hsp := hPR_mem ⟨k₁.1, h1b⟩ x h1R; dsimp [cR0] at hsp; omega
          · have hsp := hPR_mem ⟨k₁.1, h1b⟩ x h1R; dsimp [cR0] at hsp; omega
          · have hsp := hPR_mem ⟨k₁.1, h1b⟩ x h1R
            have hc0 : x.2.1 = cR0.1 := by dsimp [cR0] at hsp ⊢; omega
            have hxr := hsp.2.2.2.2.2.1 hc0
            dsimp [srcR] at hxr; simp only [h1a, ↓reduceDIte] at hxr
            rw [hxr] at hr2; dsimp at hr2; omega
          · exact hPR_disj ⟨k₁.1, h1b⟩ ⟨k₂.1, h2b⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) x h1R h2R
        · -- `a ≤ k₁ < b ≤ k₂`: `r₂ < r₁` and `PL` has col `≤ cL0 = q - 1 - ℓ* - (w + 1) < q - 1 - ℓ* - d₁`!
          have hr_gt := hN_dec k₁ k₂ (by omega) hlt
          rcases (hP_spec k₁).2.1 ⟨by omega, h1b⟩ x hx1 with ⟨hr1, c1a, c1b⟩ | ⟨hc1, r1a, r1b⟩ | ⟨hr1, c1a, c1b⟩ | ⟨_, h1R⟩ <;>
            rcases (hP_spec k₂).2.2 (by omega) x hx2 with ⟨hr2, c2a, c2b⟩ | ⟨hkL, h2L⟩
          · rw [hr1] at hr2; omega
          · have hsp := hPL_mem ⟨k₂.1 - b, hkL⟩ x h2L; dsimp [cL0, w] at hsp; omega
          · rw [hr2] at r1a; omega
          · have hsp := hPL_mem ⟨k₂.1 - b, hkL⟩ x h2L; dsimp [cL0, w] at hsp; omega
          · rw [hr2] at hr1; omega
          · have hsp := hPL_mem ⟨k₂.1 - b, hkL⟩ x h2L; dsimp [cL0, w] at hsp; omega
          · have hsp := hPR_mem ⟨k₁.1, h1b⟩ x h1R; dsimp [cR0] at hsp; omega
          · have hsp1 := hPR_mem ⟨k₁.1, h1b⟩ x h1R
            have hsp2 := hPL_mem ⟨k₂.1 - b, hkL⟩ x h2L
            dsimp [cR0, cL0, w] at hsp1 hsp2; omega
        · omega
        · -- Both left-staying `b ≤ k₁ < k₂`:
          have hr_gt := hN_dec k₁ k₂ (by omega) hlt
          have h1L : k₁.1 - b < mL := by dsimp [mL]; omega
          have h2L : k₂.1 - b < mL := by dsimp [mL]; omega
          have hk1_eq : (⟨b + (k₁.1 - b), by omega⟩ : Fin m) = k₁ := Fin.ext (by dsimp only; omega)
          have hk2_eq : (⟨b + (k₂.1 - b), by omega⟩ : Fin m) = k₂ := Fin.ext (by dsimp only; omega)
          rcases (hP_spec k₁).2.2 (by omega) x hx1 with ⟨hr1, c1a, c1b⟩ | ⟨_, h1L'⟩ <;>
            rcases (hP_spec k₂).2.2 (by omega) x hx2 with ⟨hr2, c2a, c2b⟩ | ⟨_, h2L'⟩
          · rw [hr1] at hr2; omega
          · have hsp := hPL_mem ⟨k₂.1 - b, h2L⟩ x h2L'
            have hc0 : x.2.1 = cL0.1 := by dsimp [cL0, w] at hsp ⊢; omega
            have hxr := hsp.2.2.2.2.2.1 hc0
            dsimp [srcL] at hxr; rw [hk2_eq] at hxr; rw [hr1] at hxr; omega
          · have hsp := hPL_mem ⟨k₁.1 - b, h1L⟩ x h1L'
            have hc0 : x.2.1 = cL0.1 := by dsimp [cL0, w] at hsp ⊢; omega
            have hxr := hsp.2.2.2.2.2.1 hc0
            dsimp [srcL] at hxr; rw [hk1_eq] at hxr; rw [hr2] at hxr; omega
          · exact hPL_disj ⟨k₁.1 - b, h1L⟩ ⟨k₂.1 - b, h2L⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) x h1L' h2L'
    intro k₁ k₂ hne x hx1 hx2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hdisj_lt k₁ k₂ hlt x hx1 hx2
    · exact hdisj_lt k₂ k₁ hgt x hx2 hx1
  · -- (3) Avoids ALL up-nooses of `Frame[t]` for every `ℓ* ≤ t < ℓ - η`:
    intro k x hx t ht1 ht2 hfrt hup
    have hx_row : x.1.1 = q - 1 - t := by
      by_contra h1
      unfold Workspace.frameSide at hup
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1)] at hup
      split_ifs at hup
    have hNc := lr_coord (hNfr k) (hNlr k)
    have hx_col_bounds : q - 1 - t ≤ x.2.1 ∧ x.2.1 ≤ q + t := by
      rcases hfrt.2 with ⟨_, c1, c2⟩ | ⟨_, c1, c2⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩ <;> omega
    have hcR1_val : cR1.1 = q + ℓ := rfl
    have hcL1_val : cL1.1 = q - 1 - ℓ := rfl
    have hmL_val : mL = m - b := rfl
    by_cases hka : k.1 < a
    · rcases (hP_spec k).1 hka x hx with rfl | ⟨hkb, hxR⟩
      · omega
      · have hsp := hPR_mem ⟨k.1, hkb⟩ x hxR
        have hlt_turn : x.2.1 < cR1.1 - b := by omega
        have hxr : x.1.1 = (N k).1.1 := by
          have := hsp.2.2.2.2.1 hlt_turn
          dsimp only [srcR] at this
          rw [dite_eq_left_of_eq_true (eq_true hka)] at this
          exact congrArg Fin.val this
        omega
    · by_cases hkb : k.1 < b
      · rcases (hP_spec k).2.1 ⟨by omega, hkb⟩ x hx with ⟨hr, _, _⟩ | ⟨_, r1, _⟩ | ⟨hr, _, _⟩ | ⟨hkb', hxR⟩
        · rw [hr] at hx_row; omega
        · omega
        · omega
        · have hsp := hPR_mem ⟨k.1, hkb'⟩ x hxR
          have hlt_turn : x.2.1 < cR1.1 - b := by omega
          have hxr : x.1.1 = q + ℓstar + (k.1 - a + 1) := by
            have := hsp.2.2.2.2.1 hlt_turn
            dsimp only [srcR] at this
            rw [dite_eq_right_of_eq_false (eq_false hka)] at this
            exact congrArg Fin.val this
          omega
      · rcases (hP_spec k).2.2 (by omega) x hx with ⟨hr, _, _⟩ | ⟨hkL, hxL⟩
        · rw [hr] at hx_row; omega
        · have hsp := hPL_mem ⟨k.1 - b, hkL⟩ x hxL
          have hgt_turn : cL1.1 + mL < x.2.1 := by omega
          have hxr := hsp.2.2.2.2.1 hgt_turn
          have hkb_eq : (⟨b + (k.1 - b), by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
          dsimp only [srcL] at hxr; rw [hkb_eq] at hxr
          rw [hxr] at hx_row; omega

/-- **General Grid Patch Router (`a ≤ b` and `b < a`)**:
Routes `m ≤ η` `frameLt`-increasing left/right cells `N` in `Frame[ℓ*]` to `M` in `Frame[ℓ]`
(`ℓ* + 2 * η + 2 ≤ ℓ < q`). Reduces `b < a` to `a ≤ b` via horizontal reflection + index reversal. -/
private theorem grid_patch_cells {q ℓstar ℓ η m : ℕ}
    (hgap : ℓstar + 2 * η + 2 ≤ ℓ) (hℓq : ℓ < q) (hmη : m ≤ η)
    (N M : Fin m → Fin (2 * q) × Fin (2 * q))
    (hNfr : ∀ k, Workspace.inFrame q ℓstar (N k).1 (N k).2)
    (hNlr : ∀ k, Workspace.frameSide q ℓstar (N k).1 (N k).2 = .left ∨
      Workspace.frameSide q ℓstar (N k).1 (N k).2 = .right)
    (hNord : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → Workspace.frameLt q ℓstar (N k₁) (N k₂))
    (hMfr : ∀ k, Workspace.inFrame q ℓ (M k).1 (M k).2)
    (hMlr : ∀ k, Workspace.frameSide q ℓ (M k).1 (M k).2 = .left ∨
      Workspace.frameSide q ℓ (M k).1 (M k).2 = .right)
    (hMord : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → Workspace.frameLt q ℓ (M k₁) (M k₂)) :
    ∃ P : ∀ k : Fin m, CellPath q (N k) (M k),
      (∀ k, ∀ x ∈ (P k).cells,
        x = N k ∨ x = M k ∨ (ℓstar < Workspace.cellFrame x.1 x.2 ∧ Workspace.cellFrame x.1 x.2 < ℓ)) ∧
      (∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ x, x ∈ (P k₁).cells → x ∈ (P k₂).cells → False) ∧
      (∀ k, ∀ x ∈ (P k).cells, ∀ t, ℓstar ≤ t → t < ℓ - η →
        Workspace.inFrame q t x.1 x.2 → Workspace.frameSide q t x.1 x.2 ≠ .up) := by
  obtain ⟨a, ha_le, hNR, hNL, hN_inc, hN_dec⟩ := lr_split N hNfr hNlr hNord
  obtain ⟨b, hb_le, hMR, hML, hM_inc, hM_dec⟩ := lr_split M hMfr hMlr hMord
  by_cases hab : a ≤ b
  · exact grid_patch_cells_le hgap hℓq hmη hab N M hNfr hNlr hMfr hMlr ha_le hb_le
      hNR hNL hN_inc hN_dec hMR hML hM_inc hM_dec
  · -- Case `b < a`: apply horizontal mirror `mirrorCell` and reverse index `k ↦ m - 1 - k`!
    have hmir_inFrame : ∀ {t : ℕ} {p : Fin (2 * q) × Fin (2 * q)},
        Workspace.inFrame q t p.1 p.2 → Workspace.inFrame q t (mirrorCell p).1 (mirrorCell p).2 := by
      intro t p hp
      refine ⟨hp.1, ?_⟩
      have hp2 := p.2.2; have htq := hp.1
      rcases hp.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; exact ⟨h1, by dsimp [mirrorCell]; omega, by dsimp [mirrorCell]; omega⟩
      · right; left; exact ⟨h1, by dsimp [mirrorCell]; omega, by dsimp [mirrorCell]; omega⟩
      · right; right; right; exact ⟨by dsimp [mirrorCell]; omega, h2, h3⟩
      · right; right; left; exact ⟨by dsimp [mirrorCell]; omega, h2, h3⟩
    have hmir_side : ∀ {t : ℕ} {p : Fin (2 * q) × Fin (2 * q)},
        Workspace.inFrame q t p.1 p.2 →
        (Workspace.frameSide q t p.1 p.2 = .right → Workspace.frameSide q t (mirrorCell p).1 (mirrorCell p).2 = .left) ∧
        (Workspace.frameSide q t p.1 p.2 = .left → Workspace.frameSide q t (mirrorCell p).1 (mirrorCell p).2 = .right) ∧
        (Workspace.frameSide q t p.1 p.2 = .up ↔ Workspace.frameSide q t (mirrorCell p).1 (mirrorCell p).2 = .up) := by
      intro t p hp
      have hp2 := p.2.2; have htq := hp.1
      refine ⟨fun hR => ?_, fun hL => ?_, ?_⟩
      · have hc := lr_coord hp (Or.inr hR)
        unfold Workspace.frameSide mirrorCell
        have h1 : p.1.1 ≠ q - 1 - t := by omega
        have h2 : p.1.1 ≠ q + t := by omega
        have h3 : 2 * q - 1 - p.2.1 ≠ q + t := by have := hc.2.2.1 hR; omega
        simp [h1, h2, h3]
      · have hc := lr_coord hp (Or.inl hL)
        unfold Workspace.frameSide mirrorCell
        have h1 : p.1.1 ≠ q - 1 - t := by omega
        have h2 : p.1.1 ≠ q + t := by omega
        have h3 : 2 * q - 1 - p.2.1 = q + t := by have := hc.2.2.2 hL; omega
        simp [h1, h2, h3]
      · unfold Workspace.frameSide mirrorCell
        by_cases h1 : p.1.1 = q - 1 - t
        · simp [h1]
        · by_cases h2 : p.1.1 = q + t
          · simp [h2]
          · simp [h1, h2]; split_ifs <;> simp
    have hmir_cf : ∀ p : Fin (2 * q) × Fin (2 * q),
        Workspace.cellFrame (mirrorCell p).1 (mirrorCell p).2 = Workspace.cellFrame p.1 p.2 := by
      intro p
      have h1 := Workspace.inFrame_cellFrame p.1 p.2
      exact Workspace.cellFrame_eq_of_inFrame (hmir_inFrame h1)
    let rev (k : Fin m) : Fin m := ⟨m - 1 - k.1, by omega⟩
    have hrev_invol : ∀ k : Fin m, rev (rev k) = k := fun k => Fin.ext (by dsimp [rev]; omega)
    let N' : Fin m → Fin (2 * q) × Fin (2 * q) := fun k => mirrorCell (N (rev k))
    let M' : Fin m → Fin (2 * q) × Fin (2 * q) := fun k => mirrorCell (M (rev k))
    obtain ⟨P', hP'_fr, hP'_disj, hP'_up⟩ :=
      grid_patch_cells_le (a := m - a) (b := m - b) hgap hℓq hmη (by omega) N' M'
        (fun k => hmir_inFrame (hNfr (rev k)))
        (fun k => by rcases hNlr (rev k) with hL | hR
                     · exact Or.inr ((hmir_side (hNfr (rev k))).2.1 hL)
                     · exact Or.inl ((hmir_side (hNfr (rev k))).1 hR))
        (fun k => hmir_inFrame (hMfr (rev k)))
        (fun k => by rcases hMlr (rev k) with hL | hR
                     · exact Or.inr ((hmir_side (hMfr (rev k))).2.1 hL)
                     · exact Or.inl ((hmir_side (hMfr (rev k))).1 hR))
        (by omega) (by omega)
        (fun k hk => (hmir_side (hNfr (rev k))).2.1 (hNL (rev k) (by dsimp [rev]; omega)))
        (fun k hk => (hmir_side (hNfr (rev k))).1 (hNR (rev k) (by dsimp [rev]; omega)))
        (fun k₁ k₂ h12 h2a => hN_dec (rev k₂) (rev k₁) (by dsimp [rev]; omega) (by dsimp [rev]; omega))
        (fun k₁ k₂ h1a h12 => hN_inc (rev k₂) (rev k₁) (by dsimp [rev]; omega) (by dsimp [rev]; omega))
        (fun k hk => (hmir_side (hMfr (rev k))).2.1 (hML (rev k) (by dsimp [rev]; omega)))
        (fun k hk => (hmir_side (hMfr (rev k))).1 (hMR (rev k) (by dsimp [rev]; omega)))
        (fun k₁ k₂ h12 h2b => hM_dec (rev k₂) (rev k₁) (by dsimp [rev]; omega) (by dsimp [rev]; omega))
        (fun k₁ k₂ h1b h12 => hM_inc (rev k₂) (rev k₁) (by dsimp [rev]; omega) (by dsimp [rev]; omega))
    have hex : ∀ k : Fin m, ∃ Q : CellPath q (N k) (M k), Q.cells = (P' (rev k)).cells.map mirrorCell := by
      intro k
      let Q0 := (P' (rev k)).mirror
      have hs : mirrorCell (N' (rev k)) = N k := by dsimp [N']; rw [hrev_invol, mirrorCell_invol]
      have ht : mirrorCell (M' (rev k)) = M k := by dsimp [M']; rw [hrev_invol, mirrorCell_invol]
      exact ⟨⟨Q0.cells, Q0.hne, Q0.hhead.trans hs, Q0.hlast.trans ht, Q0.hstep⟩, rfl⟩
    let P : ∀ k : Fin m, CellPath q (N k) (M k) := fun k => (hex k).choose
    have hP_eq : ∀ k, (P k).cells = (P' (rev k)).cells.map mirrorCell := fun k => (hex k).choose_spec
    refine ⟨P, ?_, ?_, ?_⟩
    · intro k x hx
      rw [hP_eq k, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rcases hP'_fr (rev k) y hy with h1 | h2 | h3
      · left; rw [h1]; dsimp [N']; rw [hrev_invol, mirrorCell_invol]
      · right; left; rw [h2]; dsimp [M']; rw [hrev_invol, mirrorCell_invol]
      · right; right; rwa [hmir_cf y]
    · intro k₁ k₂ hne x hx1 hx2
      rw [hP_eq k₁, List.mem_map] at hx1
      rw [hP_eq k₂, List.mem_map] at hx2
      obtain ⟨y₁, hy1, h1⟩ := hx1
      obtain ⟨y₂, hy2, h2⟩ := hx2
      have hy : y₁ = y₂ := by
        have := congrArg mirrorCell (h1.trans h2.symm)
        rwa [mirrorCell_invol, mirrorCell_invol] at this
      subst hy
      have hne' : rev k₁ ≠ rev k₂ := fun h => hne (by have := congrArg rev h; rwa [hrev_invol, hrev_invol] at this)
      exact hP'_disj (rev k₁) (rev k₂) hne' y₁ hy1 hy2
    · intro k x hx t ht1 ht2 hfrt hup
      rw [hP_eq k, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hy_fr : Workspace.inFrame q t y.1 y.2 := by
        have := hmir_inFrame hfrt; rwa [mirrorCell_invol] at this
      have hy_up : Workspace.frameSide q t y.1 y.2 = .up := (hmir_side hy_fr).2.2.mpr hup
      exact hP'_up (rev k) y hy t ht1 ht2 hy_fr hy_up

end PatchGrid

/-! ## Part 3: Lifting Cell Paths to `I.D.plane` and `I.G`, and Lemma 13.3 -/

namespace FlpszInstance

/-- Lift any `PatchGrid.CellPath` from `p` to `p'` and vertices `u ∈ W.cell p`, `w ∈ W.cell p'`
to a simple `I.D.plane`-path `Y` from `u` to `w` whose vertices all lie in `⋃_{c ∈ P.cells} W.cell c`. -/
private theorem lift_cellPath_to_plane_path (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {p p' : Fin (2 * q) × Fin (2 * q)}
    (C : PatchGrid.CellPath q p p') {u w : ℕ}
    (hu : u ∈ W.cell p.1 p.2) (hw : w ∈ W.cell p'.1 p'.2) :
    ∃ Y : I.D.plane.adj.Walk u w,
      Y.IsPath ∧ ∀ x ∈ Y.support, ∃ c ∈ C.cells, x ∈ W.cell c.1 c.2 := by
  -- Induction on the cell list `L` (generalized over nonempty lists with consecutive `CellGridAdj`).
  have hwalk : ∀ (L : List (Fin (2 * q) × Fin (2 * q))) (hne : L ≠ [])
      (hstep : ∀ (i : ℕ) (hi : i + 1 < L.length), CellGridAdj (L[i]'(by omega)) (L[i + 1]'hi))
      {a b : ℕ}, a ∈ W.cell (L.head hne).1 (L.head hne).2 →
      b ∈ W.cell (L.getLast hne).1 (L.getLast hne).2 →
      ∃ raw : I.D.plane.adj.Walk a b, ∀ x ∈ raw.support, ∃ c ∈ L, x ∈ W.cell c.1 c.2 := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons c0 rest ih =>
      intro _ hstep a b ha hb
      cases rest with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at ha hb
        obtain ⟨raw, hraw⟩ := W.cell_conn c0.1 c0.2 ha hb
        exact ⟨raw, fun x hx => ⟨c0, List.mem_cons_self, hraw x hx⟩⟩
      | cons c1 rest' =>
        simp only [List.head_cons] at ha
        have hstep0 : CellGridAdj c0 c1 := hstep 0 (by simp)
        obtain ⟨u0, hu0, v1, hv1, hadj0⟩ := W.cell_adj hstep0
        obtain ⟨w0, hw0⟩ := W.cell_conn c0.1 c0.2 ha hu0
        have hstep' : ∀ (i : ℕ) (hi : i + 1 < (c1 :: rest').length),
            CellGridAdj ((c1 :: rest')[i]'(by omega)) ((c1 :: rest')[i + 1]'hi) := fun i hi =>
          hstep (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        have hb' : b ∈ W.cell ((c1 :: rest').getLast (List.cons_ne_nil _ _)).1
            ((c1 :: rest').getLast (List.cons_ne_nil _ _)).2 := by
          simpa using hb
        obtain ⟨wrest, hwrest⟩ := ih (List.cons_ne_nil _ _) hstep' hv1 hb'
        refine ⟨w0.append (.cons hadj0 wrest), fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact ⟨c0, List.mem_cons_self, hw0 x h1⟩
        · simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at h2
          obtain ⟨c, hc, hxc⟩ := hwrest x h2
          exact ⟨c, List.mem_cons_of_mem _ hc, hxc⟩
  obtain ⟨raw, hraw⟩ := hwalk C.cells C.hne C.hstep (C.hhead.symm ▸ hu) (C.hlast.symm ▸ hw)
  exact ⟨raw.toPath.1, raw.toPath.2, fun x hx => hraw x (SimpleGraph.Walk.support_toPath_subset_support raw hx)⟩

/-- **Lemma 13.3** (`[FLPSZ, Lemma 13.3]`):
Given `1 ≤ s`, `2 * η + 1 ≤ lam`, `(s + 1) * lam ≤ ℓ < q`, an `(ℓ, η)`-partial solution `P`,
and an `(ℓ, s)`-miniature `P_min` of `P`, there exists a `(lam - 2 * η)`-empty physical patch
`PatchData I W P_min P hlen` in `I.G`! -/
public theorem lemma_13_3_patch_exists (I : FlpszInstance) {q lam η s ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (hs1 : 1 ≤ s) (hlam : 2 * η + 1 ≤ lam)
    (hℓ_lo : (s + 1) * lam ≤ ℓ) (hℓ_hi : ℓ < q)
    (P : I.PartialSolution W ℓ η)
    (P_min : I.PartialSolution W (s * lam - 1) η)
    (hmin : I.IsMiniature W P P_min) :
    ∃ hlen : P_min.cList.length = P.cList.length,
      Nonempty (I.PatchData (lam := lam) (η := η) (s := s) (ℓ := ℓ) (f := lam - 2 * η) W P_min P hlen) := by
  classical
  have hobs := I.observation_13_2 W P P_min hmin
  have hlen : P_min.cList.length = P.cList.length := hobs.2.1.symm
  let m := P.cList.length
  have hmη : m ≤ η := P.cList_length_le
  have hgap : (s * lam - 1) + 2 * η + 2 ≤ ℓ := by
    have h1 : 1 ≤ s * lam := by
      have : 1 * 1 ≤ s * lam := Nat.mul_le_mul hs1 (by omega)
      omega
    have h2 : (s + 1) * lam = s * lam + lam := by ring
    omega
  -- Extract ordered left/right cells `Ncell k` in `Frame[s * lam - 1]` and `Mcell k` in `Frame[ℓ]`.
  have hN_ex : ∀ k : Fin m,
      ∃ p, P_min.cellOfOpt (P_min.cList[k.1]'(hlen.symm ▸ k.2)) = some p ∧
        Workspace.inFrame q (s * lam - 1) p.1 p.2 ∧
        (Workspace.frameSide q (s * lam - 1) p.1 p.2 = .left ∨
         Workspace.frameSide q (s * lam - 1) p.1 p.2 = .right) ∧
        P_min.M_phys.phi (P_min.cList[k.1]'(hlen.symm ▸ k.2)) ∈ W.cell p.1 p.2 :=
    fun k => P_min.cellOfOpt_spec (P_min.mem_cList.mp (List.getElem_mem (hlen.symm ▸ k.2)))
  have hM_ex : ∀ k : Fin m,
      ∃ p, P.cellOfOpt (P.cList[k.1]'k.2) = some p ∧
        Workspace.inFrame q ℓ p.1 p.2 ∧
        (Workspace.frameSide q ℓ p.1 p.2 = .left ∨
         Workspace.frameSide q ℓ p.1 p.2 = .right) ∧
        P.M_phys.phi (P.cList[k.1]'k.2) ∈ W.cell p.1 p.2 :=
    fun k => P.cellOfOpt_spec (P.mem_cList.mp (List.getElem_mem k.2))
  let Ncell : Fin m → Fin (2 * q) × Fin (2 * q) := fun k => (hN_ex k).choose
  let Mcell : Fin m → Fin (2 * q) × Fin (2 * q) := fun k => (hM_ex k).choose
  have hN_sp : ∀ k, P_min.cellOfOpt (P_min.cList[k.1]'(hlen.symm ▸ k.2)) = some (Ncell k) ∧
      Workspace.inFrame q (s * lam - 1) (Ncell k).1 (Ncell k).2 ∧
      (Workspace.frameSide q (s * lam - 1) (Ncell k).1 (Ncell k).2 = .left ∨
       Workspace.frameSide q (s * lam - 1) (Ncell k).1 (Ncell k).2 = .right) ∧
      P_min.M_phys.phi (P_min.cList[k.1]'(hlen.symm ▸ k.2)) ∈ W.cell (Ncell k).1 (Ncell k).2 :=
    fun k => (hN_ex k).choose_spec
  have hM_sp : ∀ k, P.cellOfOpt (P.cList[k.1]'k.2) = some (Mcell k) ∧
      Workspace.inFrame q ℓ (Mcell k).1 (Mcell k).2 ∧
      (Workspace.frameSide q ℓ (Mcell k).1 (Mcell k).2 = .left ∨
       Workspace.frameSide q ℓ (Mcell k).1 (Mcell k).2 = .right) ∧
      P.M_phys.phi (P.cList[k.1]'k.2) ∈ W.cell (Mcell k).1 (Mcell k).2 :=
    fun k => (hM_ex k).choose_spec
  have hNord : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → Workspace.frameLt q (s * lam - 1) (Ncell k₁) (Ncell k₂) :=
    fun k₁ k₂ hlt => (P_min.cList_frameLt (hlen.symm ▸ k₁.2) (hlen.symm ▸ k₂.2) (hN_sp k₁).1 (hN_sp k₂).1).mp hlt
  have hMord : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → Workspace.frameLt q ℓ (Mcell k₁) (Mcell k₂) :=
    fun k₁ k₂ hlt => (P.cList_frameLt k₁.2 k₂.2 (hM_sp k₁).1 (hM_sp k₂).1).mp hlt
  -- Route grid cell paths!
  obtain ⟨Cpath, hC_fr, hC_disj, hC_up⟩ :=
    PatchGrid.grid_patch_cells hgap hℓ_hi hmη Ncell Mcell
      (fun k => (hN_sp k).2.1) (fun k => (hN_sp k).2.2.1) hNord
      (fun k => (hM_sp k).2.1) (fun k => (hM_sp k).2.2.1) hMord
  -- Lift each cell path to a simple `I.D.plane`-path `Y k`, then expand to `I.G`-path `YG k`.
  have hY_ex : ∀ k : Fin m,
      ∃ Y : I.D.plane.adj.Walk
          (P_min.M_phys.phi (P_min.cList[k.1]'(hlen.symm ▸ k.2)))
          (P.M_phys.phi (P.cList[k.1]'k.2)),
        Y.IsPath ∧ ∀ x ∈ Y.support, ∃ c ∈ (Cpath k).cells, x ∈ W.cell c.1 c.2 :=
    fun k => I.lift_cellPath_to_plane_path W (Cpath k) (hN_sp k).2.2.2 (hM_sp k).2.2.2
  let Y : ∀ k : Fin m, I.D.plane.adj.Walk
      (P_min.M_phys.phi (P_min.cList[k.1]'(hlen.symm ▸ k.2)))
      (P.M_phys.phi (P.cList[k.1]'k.2)) := fun k => (hY_ex k).choose
  have hY_path : ∀ k, (Y k).IsPath := fun k => (hY_ex k).choose_spec.1
  have hY_cell : ∀ k, ∀ x ∈ (Y k).support, ∃ c ∈ (Cpath k).cells, x ∈ W.cell c.1 c.2 :=
    fun k => (hY_ex k).choose_spec.2
  have hY_W : ∀ k, ∀ x ∈ (Y k).support, x ∈ W.verts := fun k x hx => by
    obtain ⟨c, _, hxc⟩ := hY_cell k x hx
    exact W.cell_sub_verts _ _ hxc
  have hY_disj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ x, x ∈ (Y k₁).support → x ∈ (Y k₂).support → False := by
    intro k₁ k₂ hne x hx1 hx2
    obtain ⟨c₁, hc1, hxc1⟩ := hY_cell k₁ x hx1
    obtain ⟨c₂, hc2, hxc2⟩ := hY_cell k₂ x hx2
    have hc_ne : c₁ ≠ c₂ := fun heq => hC_disj k₁ k₂ hne c₁ hc1 (heq ▸ hc2)
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hc_ne) hxc1 hxc2
  have hYG_ex : ∀ k : Fin m,
      ∃ YG : I.G.graph.adj.Walk
          (P_min.M_phys.phi (P_min.cList[k.1]'(hlen.symm ▸ k.2)))
          (P.M_phys.phi (P.cList[k.1]'k.2)),
        YG.IsPath ∧
        (∀ x ∈ YG.support, x ∈ (Y k).support ∨
          ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
            ∃ a b : ℕ, a ≠ b ∧ a ∈ (Y k).support ∧ b ∈ (Y k).support ∧
              a ∈ I.D.ports F ∧ b ∈ I.D.ports F) ∧
        (∀ x ∈ YG.support, x ∉ I.A) := fun k => by
    obtain ⟨YG, h1, h2, h3, _, _⟩ := I.expand_plane_path_to_G_sublist W (Y k) (hY_path k) (hY_W k)
    exact ⟨YG, h1, h2, h3⟩
  let YG : ∀ k : Fin m, I.G.graph.adj.Walk
      (P_min.M_phys.phi (P_min.cList[k.1]'(hlen.symm ▸ k.2)))
      (P.M_phys.phi (P.cList[k.1]'k.2)) := fun k => (hYG_ex k).choose
  have hYG_path : ∀ k, (YG k).IsPath := fun k => (hYG_ex k).choose_spec.1
  have hYG_supp : ∀ k, ∀ x ∈ (YG k).support,
      x ∈ (Y k).support ∨
      ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
        ∃ a b : ℕ, a ≠ b ∧ a ∈ (Y k).support ∧ b ∈ (Y k).support ∧
          a ∈ I.D.ports F ∧ b ∈ I.D.ports F := fun k => (hYG_ex k).choose_spec.2.1
  have hYG_noA : ∀ k, ∀ x ∈ (YG k).support, x ∉ I.A := fun k => (hYG_ex k).choose_spec.2.2
  have hYG_disj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ x, x ∈ (YG k₁).support → x ∈ (YG k₂).support → False := by
    intro k₁ k₂ hne x hx1 hx2
    rcases hYG_supp k₁ x hx1 with hxY1 | ⟨F₁, hF₁, hxI₁, a₁, b₁, hab₁, ha1, hb1, haP1, hbP1⟩
    · rcases hYG_supp k₂ x hx2 with hxY2 | ⟨F₂, _, hxI₂, _⟩
      · exact hY_disj k₁ k₂ hne x hxY1 hxY2
      · exact (Finset.mem_sdiff.mp hxI₂).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (hY_W k₁ x hxY1))
    · rcases hYG_supp k₂ x hx2 with hxY2 | ⟨F₂, hF₂, hxI₂, a₂, b₂, hab₂, ha2, hb2, haP2, hbP2⟩
      · exact (Finset.mem_sdiff.mp hxI₁).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (hY_W k₂ x hxY2))
      · have hFeq : F₁ = F₂ := by
          obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp hF₁
          obtain ⟨j₂, hj₂, hF₂_eq⟩ := List.mem_iff_getElem.mp hF₂
          by_cases hij : (⟨j₁, hj₁⟩ : Fin I.D.flaps.length) = ⟨j₂, hj₂⟩
          · cases hij; exact hF₂_eq
          · exfalso
            exact (Finset.mem_sdiff.mp hxI₁).2 (I.D.flaps_inter_G0 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hij
              (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxI₁).1, hF₂_eq ▸ (Finset.mem_sdiff.mp hxI₂).1⟩))
        subst hFeq
        exact I.flap_ports_four_false hF₁ hab₁ hab₂ haP1 hbP1 haP2 hbP2
          (fun h => hY_disj k₁ k₂ hne a₁ ha1 (h ▸ ha2))
          (fun h => hY_disj k₁ k₂ hne a₁ ha1 (h ▸ hb2))
          (fun h => hY_disj k₁ k₂ hne b₁ hb1 (h ▸ ha2))
          (fun h => hY_disj k₁ k₂ hne b₁ hb1 (h ▸ hb2))
  refine ⟨hlen, ⟨{
    Ncell := Ncell
    Mcell := Mcell
    Y := Y
    YG := YG
    hN_spec := fun k => ⟨(hN_sp k).1, (hN_sp k).2.1, (hN_sp k).2.2.2⟩
    hM_spec := fun k => ⟨(hM_sp k).1, (hM_sp k).2.1, (hM_sp k).2.2.2⟩
    hY_path := hY_path
    hY_cells := fun k x hx => by
      obtain ⟨c, hc, hxc⟩ := hY_cell k x hx
      rcases hC_fr k c hc with rfl | rfl | ⟨hgt, hlt⟩
      · exact Or.inl hxc
      · exact Or.inr (Or.inl hxc)
      · exact Or.inr (Or.inr ⟨Workspace.cellFrame c.1 c.2, hgt, hlt,
          (W.mem_frameVerts_iff _ x).mpr ⟨c.1, c.2, Workspace.inFrame_cellFrame c.1 c.2, hxc⟩⟩)
    hY_disj := hY_disj
    hYG_path := hYG_path
    hYG_supp := hYG_supp
    hYG_noA := hYG_noA
    hYG_disj := hYG_disj
    hYG_fEmpty := fun k x hx t ht1 ht2 r c hfrt hup hxc => by
      rcases hYG_supp k x hx with hxY | ⟨F, _, hxI, _⟩
      · obtain ⟨c', hc', hxc'⟩ := hY_cell k x hxY
        have hceq : c' = (r, c) := by
          by_contra hne
          exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hxc' hxc
        subst hceq
        have ht_lo : s * lam - 1 ≤ t := by
          have : lam * s = s * lam := Nat.mul_comm lam s
          omega
        have ht_hi : t < ℓ - η := by
          have hmul : (s + 1) * lam = lam * s + lam := by ring
          omega
        exact hC_up k (r, c) hc' t ht_lo ht_hi hfrt hup
      · exact (Finset.mem_sdiff.mp hxI).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hxc))
  }⟩⟩

end FlpszInstance

end MinorDecomp
