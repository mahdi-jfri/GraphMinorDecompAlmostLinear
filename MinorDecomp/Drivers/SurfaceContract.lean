module

public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Rendition.Surface
public import MinorDecomp.Wall.Lemma131Math
public import MinorDecomp.Grid.WallBuild
public import MinorDecomp.Rim.PlanarOps
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Contract for the surface rendition module (`Surface`)

This file states the Word-RAM module contract of `Surface` (Lemma 10.1, `lem:r5g-local`) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

> For a fixed nonplanar simple graph `H`, compute positive integers `σ` and `Q` with `σ ≥ 10`,
> `Q ≥ 3σ + 5`. The first bound leaves enough cycles for the local constructions, and the second
> reserves more wall rows than the final exceptional sets can occupy; the choices in the proof
> satisfy both conditions. Given an `H`-minor-free graph `G` and a labelled height-`Q` wall `W`,
> construct in `O_H((‖G‖ + 2)^{1 + o(1)})` time an apex set `A` and a surface rendition of `G - A`.
> Its breadth, depth, Euler genus, and `|A|` are each at most `σ`. Its closed vortex disks are
> pairwise disjoint and its surface excludes `H`. More than `3σ + 3` full rows of the supplied wall
> meet nodes of retained non-vortex cells. All bounds are computable.

## Main definitions

* `elemWallEdgePairs Q`: canonical ordered list of unordered edges `(u, v)` (`u < v`) of the
  elementary `Q × Q`-wall in `grid Q (2 * Q)` vertex numbering.
* `LabelledWall`, `LabelledWall.encode`, `LabelledWall.IsWall`, `LabelledWall.rowVerts`:
  concrete Word-RAM representation of a labelled height-`Q` wall in a graph `J`, with bridges
  `LabelledWall.toSubdivision` and `LabelledWall.toWall` to `Wall J Q Q`, and size bound
  `LabelledWall.encode_length_le`.
* `SurfaceRendition.encode`, `surfaceWords`: Word-RAM encoding of `(A, R)` (apices and surface
  rendition).
* `SurfaceResult`: mathematical postcondition of Lemma 10.1.
* `surfaceSpec`, `surfaceFitsSpec`, `surfaceBoundSpec`, `SurfaceContract`: the Word-RAM module
  contract of `Surface` (with one deterministic module for all targets `H`, threshold tester,
  and runtime evaluator of `(σ, Q)`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Concrete Word-RAM representation of a labelled wall -/

/-- Canonical list of edges `(u, v)` (`u < v`, in `grid Q (2 * Q)` vertex numbering) of the
elementary `Q × Q`-wall: horizontal edges row by row, then vertical edges row by row. -/
def elemWallEdgePairs (Q : ℕ) : List (ℕ × ℕ) :=
  (List.range Q).flatMap (fun i =>
    (List.range (2 * Q - 1)).filterMap (fun j =>
      if !isElemWallCorner Q Q i j && !isElemWallCorner Q Q i (j + 1) then
        some (gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1))
      else none)) ++
  (List.range (Q - 1)).flatMap (fun i =>
    (List.range (2 * Q)).filterMap (fun j =>
      if i % 2 == j % 2 && !isElemWallCorner Q Q i j && !isElemWallCorner Q Q (i + 1) j then
        some (gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)
      else none))

/-- Concrete Word-RAM data of a labelled height-`Q` wall in a graph:
- `Q`: wall height and width;
- `vertMap`: array of length `2 * Q * Q` mapping each non-corner elementary wall vertex
  `gridVertex (2 * Q) i j` to its branch vertex in `J` (unused at trimmed corners);
- `edgePaths`: one `Path` per entry of `elemWallEdgePairs Q`, in the same order. -/
structure LabelledWall where
  /-- Height (and width) of the wall. -/
  Q : ℕ
  /-- Branch-vertex table indexed by `gridVertex (2 * Q) i j`. -/
  vertMap : List ℕ
  /-- Subdivision paths in canonical order `elemWallEdgePairs Q`. -/
  edgePaths : List Path

namespace LabelledWall

/-- Word-RAM encoding of a labelled wall: `Q`, then `encList vertMap`, then the count and
concatenated `Path.encode` of `edgePaths`. -/
def encode (W : LabelledWall) : List ℕ :=
  W.Q :: encList W.vertMap ++ W.edgePaths.length :: W.edgePaths.flatMap Path.encode

/-- Whether `W` is a valid labelled height-`Q` wall (subdivision of the elementary `Q × Q`-wall)
inside the graph `G`. -/
def IsWall (W : LabelledWall) (G : Graph) (Q : ℕ) : Prop :=
  W.Q = Q ∧ 2 ≤ Q ∧
  W.vertMap.length = 2 * Q * Q ∧
  W.edgePaths.length = (elemWallEdgePairs Q).length ∧
  (∀ u ∈ elemWallVerts Q Q, W.vertMap.getD u 0 < G.n) ∧
  (∀ u ∈ elemWallVerts Q Q, ∀ v ∈ elemWallVerts Q Q,
    W.vertMap.getD u 0 = W.vertMap.getD v 0 → u = v) ∧
  (∀ k : Fin (elemWallEdgePairs Q).length,
    let uv := (elemWallEdgePairs Q)[k]
    let P := W.edgePaths.getD k.1 ⟨[], []⟩
    P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
      ((P.first = W.vertMap.getD uv.1 0 ∧ P.last = W.vertMap.getD uv.2 0) ∨
       (P.first = W.vertMap.getD uv.2 0 ∧ P.last = W.vertMap.getD uv.1 0))) ∧
  (∀ k₁ k₂ : Fin (elemWallEdgePairs Q).length, k₁ ≠ k₂ →
    ∀ x ∈ (W.edgePaths.getD k₁.1 ⟨[], []⟩).inner,
      x ∉ (W.edgePaths.getD k₂.1 ⟨[], []⟩).verts) ∧
  (∀ k : Fin (elemWallEdgePairs Q).length, ∀ w ∈ elemWallVerts Q Q,
    W.vertMap.getD w 0 ∉ (W.edgePaths.getD k.1 ⟨[], []⟩).inner)

/-- The set of vertices of `G` lying on row `i` (`i < W.Q`) of the labelled wall `W`: branch
vertices of row `i` together with all vertices on horizontal edge paths in row `i`. -/
def rowVerts (W : LabelledWall) (i : ℕ) : Set ℕ :=
  {x | (∃ u ∈ elemWallRow W.Q W.Q i, x = W.vertMap.getD u 0) ∨
    ∃ k : Fin (elemWallEdgePairs W.Q).length,
      (elemWallEdgePairs W.Q)[k].1 ∈ elemWallRow W.Q W.Q i ∧
      (elemWallEdgePairs W.Q)[k].2 ∈ elemWallRow W.Q W.Q i ∧
      x ∈ (W.edgePaths.getD k.1 ⟨[], []⟩).verts}

end LabelledWall

/-! ## Surface rendition encoding and Lemma 10.1 specification -/

/-- Encoded output of `Surface`: apices `A` followed by the surface rendition `R`. -/
def surfaceWords (A : List ℕ) (R : SurfaceRendition) : List ℕ :=
  encList A ++ R.encode

/-- Mathematical postcondition of `Surface` (Lemma 10.1, and module table):
`A` is a duplicate-free apex list in `J`, `R` is a surface rendition of `J - A` with `|A|`, depth,
breadth, and Euler genus `2 - χ` each at most `σ`, pairwise disjoint closed vortex disks, a surface
excluding `H`, and more than `3σ + 3` full rows of `W` meeting terminals of non-vortex cells of `R`.
-/
def SurfaceResult (H J : Graph) (W : LabelledWall) (σ : ℕ)
    (A : List ℕ) (R : SurfaceRendition) : Prop :=
  A.Nodup ∧ A.toFinset ⊆ Finset.range J.n ∧ A.toFinset.card ≤ σ ∧
  R.IsRenditionOff J A.toFinset ∧ R.DepthAtMost J σ ∧ R.breadth ≤ σ ∧
  2 - R.map.eulerChar ≤ (σ : ℤ) ∧ R.DisjointVortexDisks ∧
  ¬ H.EmbedsIn R.map.eulerChar R.map.IsOrientable ∧
  ∃ S : Finset ℕ, S ⊆ Finset.range W.Q ∧ 3 * σ + 3 < S.card ∧
    ∀ i ∈ S, ∃ c ∈ R.ordinaryCells, ∃ v ∈ c.ports, v ∈ W.rowVerts i

/-- Word-RAM specification for `Surface` (Lemma 10.1). -/
def surfaceSpec (w : ℕ) (Q σ : List ℕ → ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × LabelledWall × ℕ) where
  pre := fun (H, J, W, r) args =>
    ⨆ (a : ℕ) (j : ℕ) (wp : ℕ) (h : ℕ),
      ⌜args = [a, H.encode.length, j, J.encode.length, wp, W.encode.length, h] ∧
        H.IsSimple ∧ ¬ H.EmbedsIn 2 True ∧ J.IsSimple ∧ ¬ H.HasMinor J ∧
        W.IsWall J (Q H.encode) ∧
        a + H.encode.length < 2 ^ w ∧ j + J.encode.length < 2 ^ w ∧
        wp + W.encode.length < 2 ^ w ∧ h + T H.encode J.size + r < 2 ^ w⌝ *
      Assn.list a H.encode * Assn.list j J.encode * Assn.list wp W.encode *
      Assn.free h (T H.encode J.size + r) * $ (T H.encode J.size : ℤ)
  post := fun (H, J, W, r) args v =>
    ⨆ (a : ℕ) (j : ℕ) (wp : ℕ) (h : ℕ) (p : ℕ) (A : List ℕ) (R : SurfaceRendition),
      let out := surfaceWords A R
      ⌜args = [a, H.encode.length, j, J.encode.length, wp, W.encode.length, h] ∧
        h + 2 ≤ p ∧ p + out.length ≤ v ∧ v ≤ h + T H.encode J.size ∧
        SurfaceResult H J W (σ H.encode) A R⌝ *
      Assn.list a H.encode * Assn.list j J.encode * Assn.list wp W.encode *
      (h ↦ p) * (h + 1 ↦ out.length) * Assn.block (h + 2) (p - (h + 2)) *
      Assn.list p out * Assn.block (p + out.length) (v - (p + out.length)) * Assn.free v r

/-- Capped threshold tester for `Surface`, matching `splitFitsSpec`. -/
def surfaceFitsSpec (w : ℕ) (θ : List ℕ → ℕ) (d : ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × ℕ × ℕ) where
  pre := fun (H, N, r) args => ⨆ (a : ℕ) (h : ℕ),
    let budget := fitsSpace d H.encode.length N
    ⌜args = [a, H.encode.length, N, h] ∧ H.IsSimple ∧ a + H.encode.length < 2 ^ w ∧
      h + budget + r < 2 ^ w⌝ *
    Assn.list a H.encode * Assn.free h (budget + r) * $ (T H.encode N : ℤ)
  post := fun (H, N, r) args v => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, H.encode.length, N, h] ∧ h + 1 ≤ v ∧
      v ≤ h + fitsSpace d H.encode.length N⌝ *
    Assn.list a H.encode * (h ↦ (if θ H.encode ≤ N then 1 else 0)) *
    Assn.block (h + 1) (v - (h + 1)) * Assn.free v r

/-- Runtime evaluator of the bounds `(σ, Q)` of `Surface` (Lemma 10.1). -/
def surfaceBoundSpec (w : ℕ) (σ Q : List ℕ → ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × ℕ × ℕ) where
  pre := fun (H, N, r) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, H.encode.length, N, h] ∧ H.IsSimple ∧ a + H.encode.length < 2 ^ w ∧
      σ H.encode < 2 ^ w ∧ Q H.encode < 2 ^ w ∧ h + T H.encode N + r < 2 ^ w⌝ *
    Assn.list a H.encode * Assn.free h (T H.encode N + r) * $ (T H.encode N : ℤ)
  post := fun (H, N, r) args v => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, H.encode.length, N, h] ∧ h + 2 ≤ v ∧ v ≤ h + T H.encode N⌝ *
    Assn.list a H.encode * (h ↦ σ H.encode) * (h + 1 ↦ Q H.encode) *
    Assn.block (h + 2) (v - (h + 2)) * Assn.free v r

/-- Module contract of `Surface` (Section 2 module table, and Lemma 10.1).
One deterministic module handles every target `H` and supplies its own threshold tester (running in
time at most `fitsSpace dT target.length N` for all targets and sizes) and runtime evaluator for
`σ ≥ 10` and `Q ≥ 3σ + 5`. -/
def SurfaceContract : Prop :=
  ∃ (σ Q θ : List ℕ → ℕ) (d dFits dT : ℕ) (T T_f T_b : List ℕ → ℕ → ℕ),
    Computable σ ∧ Computable Q ∧ Computable θ ∧
    AlmostLinear T ∧ AlmostLinear T_f ∧ AlmostLinear T_b ∧
    (∀ target N, T_f target N ≤ fitsSpace dT target.length N) ∧
    (∀ target, 10 ≤ σ target) ∧
    (∀ target, 3 * σ target + 5 ≤ Q target) ∧
    (∀ target N, θ target ≤ N →
      σ target ≤ (N + 2) ^ d ∧ Q target ≤ (N + 2) ^ d ∧
      (∀ n ≤ N, T target n ≤ (N + 2) ^ d) ∧ (∀ n ≤ N, T_b target n ≤ (N + 2) ^ d)) ∧
    ∃ (m : Module String) (entry fitsEntry boundEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ fitsEntry ∈ m.names ∧
      boundEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (surfaceSpec w Q σ T) ∧
        Meets w p (idx fitsEntry) (surfaceFitsSpec w θ dFits T_f) ∧
        Meets w p (idx boundEntry) (surfaceBoundSpec w σ Q T_b)

/-! ## Bridges, size bounds, and non-vacuity examples -/

/-- Membership characterization for `elemWallEdgePairs Q`. -/
theorem mem_elemWallEdgePairs_iff {Q : ℕ} {p : ℕ × ℕ} :
    p ∈ elemWallEdgePairs Q ↔
      (∃ i < Q, ∃ j, j + 1 < 2 * Q ∧
        isElemWallCorner Q Q i j = false ∧ isElemWallCorner Q Q i (j + 1) = false ∧
        p = (gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1))) ∨
      (∃ i, i + 1 < Q ∧ ∃ j < 2 * Q, i % 2 = j % 2 ∧
        isElemWallCorner Q Q i j = false ∧ isElemWallCorner Q Q (i + 1) j = false ∧
        p = (gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)) := by
  simp only [elemWallEdgePairs, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_range]
  constructor
  · rintro (⟨i, hi, j, hj, hopt⟩ | ⟨i, hi, j, hj, hopt⟩)
    · split_ifs at hopt with hc
      simp only [Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true'] at hopt hc
      exact Or.inl ⟨i, hi, j, by wr_omega, hc.1, hc.2, hopt.symm⟩
    · split_ifs at hopt with hc
      simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hopt hc
      exact Or.inr ⟨i, by wr_omega, j, hj, hc.1.1, hc.1.2, hc.2, hopt.symm⟩
  · rintro (⟨i, hi, j, hj, hc1, hc2, rfl⟩ | ⟨i, hi, j, hj, hpar, hc1, hc2, rfl⟩)
    · left
      refine ⟨i, hi, j, by wr_omega, ?_⟩
      simp [hc1, hc2]
    · right
      refine ⟨i, by wr_omega, j, hj, ?_⟩
      simp [hpar, hc1, hc2]

/-- Every entry `(u, v)` of `elemWallEdgePairs Q` satisfies `u < v`. -/
theorem elemWallEdgePairs_lt {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ elemWallEdgePairs Q) : p.1 < p.2 := by
  rcases mem_elemWallEdgePairs_iff.mp hp with ⟨i, _, j, _, _, _, rfl⟩ | ⟨i, _, j, hj, _, _, _, rfl⟩
  · unfold gridVertex; wr_omega
  · unfold gridVertex
    have hQ : 0 < 2 * Q := by wr_omega
    have hstep : (i + 1) * (2 * Q) = i * (2 * Q) + 2 * Q := Nat.succ_mul i (2 * Q)
    wr_omega

/-- `elemWallEdgePairs Q` has at most `4 * Q * Q` edges. -/
theorem elemWallEdgePairs_length_le (Q : ℕ) : (elemWallEdgePairs Q).length ≤ 4 * Q * Q := by
  unfold elemWallEdgePairs
  rw [List.length_append]
  have h1 : ∀ {α β : Type} (l : List α) (f : α → Option β), (l.filterMap f).length ≤ l.length := by
    intro α β l f
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filterMap_cons, List.length_cons]
      cases f a <;> simp <;> wr_omega
  have hfm : ∀ {α β : Type} (l : List α) (f : α → List β) (B : ℕ),
      (∀ a ∈ l, (f a).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α β l f B hB
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := hB a (List.mem_cons_self ..)
      have ht := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      wr_omega
  have h2 : Q * (2 * Q - 1) ≤ 2 * Q * Q := by
    calc Q * (2 * Q - 1) ≤ Q * (2 * Q) := Nat.mul_le_mul_left Q (Nat.sub_le _ _)
    _ = 2 * Q * Q := by ring
  have h3 : (Q - 1) * (2 * Q) ≤ 2 * Q * Q := by
    calc (Q - 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 2 * Q * Q := by ring
  have h4 : 2 * Q * Q + 2 * Q * Q = 4 * Q * Q := by ring
  exact (Nat.add_le_add
    (hfm (List.range Q) _ (2 * Q - 1) (fun i _ => (h1 _ _).trans (by rw [List.length_range])))
    (hfm (List.range (Q - 1)) _ (2 * Q) (fun i _ => (h1 _ _).trans (by rw [List.length_range])))).trans
    (by rw [List.length_range, List.length_range]; wr_omega)

/-- Distinct indices in `elemWallEdgePairs Q` give distinct unordered edges. -/
theorem elemWallEdgePairs_sym2_nodup (Q : ℕ) :
    ((elemWallEdgePairs Q).map fun e => s(e.1, e.2)).Nodup := by
  have hnodup_fm : ∀ {α β : Type} {l : List α} {f : α → Option β},
      l.Nodup → (∀ a₁ ∈ l, ∀ a₂ ∈ l, ∀ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) →
      (l.filterMap f).Nodup := by
    intro α β l f hnd hinj
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.filterMap_cons]
      cases hfa : f a with
      | none => exact ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      | some b =>
        rw [List.nodup_cons]
        refine ⟨fun hb => ?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
        rw [List.mem_filterMap] at hb
        obtain ⟨a', ha', hfa'⟩ := hb
        exact hnd.1 (hinj a (List.mem_cons_self ..) a' (List.mem_cons_of_mem _ ha') b hfa hfa' ▸ ha')
  have hnd : (elemWallEdgePairs Q).Nodup := by
    unfold elemWallEdgePairs
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => hnodup_fm List.nodup_range (fun j₁ hj₁ j₂ hj₂ e h1 h2 => ?_), ?_⟩
      · rw [List.mem_range] at hj₁ hj₂
        split_ifs at h1; split_ifs at h2
        simp only [Option.some.injEq] at h1 h2
        exact (gridVertex_inj (by wr_omega) (by wr_omega) (Prod.mk.inj (h1.trans h2.symm)).1).2
      · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ => ?_) List.nodup_range
        rw [List.mem_filterMap] at he₁ he₂
        obtain ⟨j₁, hj₁, h1⟩ := he₁; obtain ⟨j₂, hj₂, h2⟩ := he₂
        rw [List.mem_range] at hj₁ hj₂
        split_ifs at h1; split_ifs at h2
        simp only [Option.some.injEq] at h1 h2
        exact hne (gridVertex_inj (by wr_omega) (by wr_omega) (Prod.mk.inj (h1.trans h2.symm)).1).1
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => hnodup_fm List.nodup_range (fun j₁ hj₁ j₂ hj₂ e h1 h2 => ?_), ?_⟩
      · rw [List.mem_range] at hj₁ hj₂
        split_ifs at h1; split_ifs at h2
        simp only [Option.some.injEq] at h1 h2
        exact (gridVertex_inj hj₁ hj₂ (Prod.mk.inj (h1.trans h2.symm)).1).2
      · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ => ?_) List.nodup_range
        rw [List.mem_filterMap] at he₁ he₂
        obtain ⟨j₁, hj₁, h1⟩ := he₁; obtain ⟨j₂, hj₂, h2⟩ := he₂
        rw [List.mem_range] at hj₁ hj₂
        split_ifs at h1; split_ifs at h2
        simp only [Option.some.injEq] at h1 h2
        exact hne (gridVertex_inj hj₁ hj₂ (Prod.mk.inj (h1.trans h2.symm)).1).1
    · intro e₁ he₁ e₂ he₂ heq
      subst heq
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at he₁ he₂
      obtain ⟨i₁, _, j₁, hj₁, h1⟩ := he₁; obtain ⟨i₂, _, j₂, hj₂, h2⟩ := he₂
      split_ifs at h1
      split_ifs at h2
      simp only [Option.some.injEq] at h1 h2
      have heq := h1.trans h2.symm
      have hfst := gridVertex_inj (by wr_omega) hj₂ (Prod.mk.inj heq).1
      have hsnd := gridVertex_inj (by wr_omega) hj₂ (Prod.mk.inj heq).2
      wr_omega
  rw [List.nodup_map_iff_inj_on hnd]
  intro e₁ he₁ e₂ he₂ hs
  have h1 := elemWallEdgePairs_lt he₁
  have h2 := elemWallEdgePairs_lt he₂
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext ha hb
  · wr_omega

/-- Every edge of `elemWallAdj Q Q` appears in `elemWallEdgePairs Q` (in ascending order). -/
theorem elemWallAdj_iff_mem_elemWallEdgePairs {Q u v : ℕ} :
    (elemWallAdj Q Q).Adj u v ↔
      (u, v) ∈ elemWallEdgePairs Q ∨ (v, u) ∈ elemWallEdgePairs Q := by
  constructor
  · rintro ⟨i₁, j₁, i₂, j₂, rfl, rfl, h1, h2, h3, h4, hc1, hc2, hdir⟩
    rcases hdir with ⟨rfl, rfl | rfl⟩ | ⟨rfl, ⟨rfl, hpar⟩ | ⟨rfl, hpar⟩⟩
    · exact Or.inl (mem_elemWallEdgePairs_iff.mpr (Or.inl ⟨i₁, h1, j₁, h4, hc1, hc2, rfl⟩))
    · exact Or.inr (mem_elemWallEdgePairs_iff.mpr (Or.inl ⟨i₁, h1, j₂, h2, hc2, hc1, rfl⟩))
    · exact Or.inl (mem_elemWallEdgePairs_iff.mpr (Or.inr ⟨i₁, h3, j₁, h2, hpar, hc1, hc2, rfl⟩))
    · exact Or.inr (mem_elemWallEdgePairs_iff.mpr (Or.inr ⟨i₂, h1, j₁, h2, hpar, hc2, hc1, rfl⟩))
  · rintro (h | h)
    · rcases mem_elemWallEdgePairs_iff.mp h with
        ⟨i, hi, j, hj, hc1, hc2, heq⟩ | ⟨i, hi, j, hj, hpar, hc1, hc2, heq⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨i, j, i, j + 1, rfl, rfl, hi, by wr_omega, hi, hj, hc1, hc2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨i, j, i + 1, j, rfl, rfl, by wr_omega, hj, hi, hj, hc1, hc2, Or.inr ⟨rfl, Or.inl ⟨rfl, hpar⟩⟩⟩
    · rcases mem_elemWallEdgePairs_iff.mp h with
        ⟨i, hi, j, hj, hc1, hc2, heq⟩ | ⟨i, hi, j, hj, hpar, hc1, hc2, heq⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨i, j + 1, i, j, rfl, rfl, hi, hj, hi, by wr_omega, hc2, hc1, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨i + 1, j, i, j, rfl, rfl, hi, hj, by wr_omega, hj, hc2, hc1, Or.inr ⟨rfl, Or.inr ⟨rfl, hpar⟩⟩⟩

namespace LabelledWall

/-- Convert a valid `LabelledWall` in `G` to a `Subdivision` of `elemWallAdj Q Q`. -/
noncomputable def toSubdivision {W : LabelledWall} {G : Graph} {Q : ℕ}
    (hW : W.IsWall G Q) : Subdivision (elemWallAdj Q Q) (elemWallVerts Q Q) G := by
  classical
  let lookup (e : Sym2 ℕ) : Path :=
    if h : ∃ k : Fin (elemWallEdgePairs Q).length,
        s((elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2) = e then
      W.edgePaths.getD h.choose.1 ⟨[], []⟩
    else ⟨[], []⟩
  have hlookup_eq : ∀ k : Fin (elemWallEdgePairs Q).length,
      lookup s((elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2) =
        W.edgePaths.getD k.1 ⟨[], []⟩ := by
    intro k
    have hex : ∃ k' : Fin (elemWallEdgePairs Q).length,
        s((elemWallEdgePairs Q)[k'].1, (elemWallEdgePairs Q)[k'].2) =
        s((elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2) := ⟨k, rfl⟩
    simp only [lookup, hex, ↓reduceDIte]
    have hnd := elemWallEdgePairs_sym2_nodup Q
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hkeq : hex.choose = k := by
      have h1 : ((elemWallEdgePairs Q).map fun e => s(e.1, e.2))[hex.choose.1]'(by simp) =
          ((elemWallEdgePairs Q).map fun e => s(e.1, e.2))[k.1]'(by simp) := by
        simpa using hex.choose_spec
      have hfin : (⟨hex.choose.1, by simp⟩ : Fin ((elemWallEdgePairs Q).map fun e => s(e.1, e.2)).length) =
          ⟨k.1, by simp⟩ := hinj h1
      exact Fin.ext (Fin.mk.inj hfin)
    rw [hkeq]
  have hfind : ∀ u v, (elemWallAdj Q Q).Adj u v →
      ∃ k : Fin (elemWallEdgePairs Q).length,
        ((elemWallEdgePairs Q)[k] = (u, v) ∨ (elemWallEdgePairs Q)[k] = (v, u)) := by
    intro u v hadj
    rcases elemWallAdj_iff_mem_elemWallEdgePairs.mp hadj with h | h
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨k, hk⟩, Or.inl hget⟩
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨k, hk⟩, Or.inr hget⟩
  refine
    { vertMap := fun u => W.vertMap.getD u 0
      edgePath := lookup
      vertMap_lt := hW.2.2.2.2.1
      vertMap_inj := hW.2.2.2.2.2.1
      edgePath_valid := fun u _ v _ hadj => by
        obtain ⟨k, hk⟩ := hfind u v hadj
        rcases hk with hk | hk
        · have hsym : s(u, v) = s((elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2) := by
            rw [hk]
          rw [hsym, hlookup_eq k]
          have hv := hW.2.2.2.2.2.2.1 k
          simpa [hk] using hv
        · have hsym : s(u, v) = s((elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2) := by
            rw [hk, Sym2.eq_swap]
          rw [hsym, hlookup_eq k]
          have hv := hW.2.2.2.2.2.2.1 k
          exact ⟨hv.1, by simpa [hk] using hv.2.symm⟩
      edgePath_disjoint := fun u₁ _ v₁ _ hadj₁ u₂ _ v₂ _ hadj₂ hne => by
        obtain ⟨k₁, hk₁⟩ := hfind u₁ v₁ hadj₁
        obtain ⟨k₂, hk₂⟩ := hfind u₂ v₂ hadj₂
        have hs1 : s(u₁, v₁) = s((elemWallEdgePairs Q)[k₁].1, (elemWallEdgePairs Q)[k₁].2) := by
          rcases hk₁ with h | h <;> simp [h, Sym2.eq_swap]
        have hs2 : s(u₂, v₂) = s((elemWallEdgePairs Q)[k₂].1, (elemWallEdgePairs Q)[k₂].2) := by
          rcases hk₂ with h | h <;> simp [h, Sym2.eq_swap]
        have hkne : k₁ ≠ k₂ := fun h => hne (by rw [hs1, hs2, h])
        rw [hs1, hs2, hlookup_eq k₁, hlookup_eq k₂]
        exact hW.2.2.2.2.2.2.2.1 k₁ k₂ hkne
      inner_disjoint_verts := fun u _ v _ hadj w hw => by
        obtain ⟨k, hk⟩ := hfind u v hadj
        have hs : s(u, v) = s((elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2) := by
          rcases hk with h | h <;> simp [h, Sym2.eq_swap]
        rw [hs, hlookup_eq k]
        exact hW.2.2.2.2.2.2.2.2 k w hw }

/-- Convert a valid `LabelledWall` in `G` to a `Wall G Q Q`. -/
noncomputable def toWall {W : LabelledWall} {G : Graph} {Q : ℕ}
    (hW : W.IsWall G Q) : Wall G Q Q :=
  Wall.ofSubdivision hW.2.1 hW.2.1 (W.toSubdivision hW)

/-- The encoded length of any valid height-`Q` wall in `G` is linear in `Q^2 + G.n`. -/
theorem encode_length_le {W : LabelledWall} {G : Graph} {Q : ℕ}
    (hW : W.IsWall G Q) : W.encode.length ≤ 22 * Q * Q + 2 * G.n + 3 := by
  have hQ : W.Q = Q := hW.1
  have hvm : W.vertMap.length = 2 * Q * Q := hW.2.2.1
  have hep : W.edgePaths.length = (elemWallEdgePairs Q).length := hW.2.2.2.1
  have hpe : ∀ k : Fin (elemWallEdgePairs Q).length,
      let P := W.edgePaths.getD k.1 ⟨[], []⟩
      P.encode.length = 2 * P.inner.length + 5 := by
    intro k
    have hP := (hW.2.2.2.2.2.2.1 k).1
    wr_set P := W.edgePaths.getD k.1 ⟨[], []⟩
    have hlen : P.edges.length + 1 = P.verts.length := hP.2.2.1
    have hv2 : 2 ≤ P.verts.length := by
      have hne : P.verts ≠ [] := hP.1
      have hends := (hW.2.2.2.2.2.2.1 k).2
      have hu_lt := hW.2.2.2.2.1
      have hpair := List.getElem_mem k.2
      have hlt_pair := elemWallEdgePairs_lt hpair
      have hne_uv : (elemWallEdgePairs Q)[k].1 ≠ (elemWallEdgePairs Q)[k].2 := ne_of_lt hlt_pair
      have hmem_uv : (elemWallEdgePairs Q)[k].1 ∈ elemWallVerts Q Q ∧
          (elemWallEdgePairs Q)[k].2 ∈ elemWallVerts Q Q := by
        simp only [Fin.getElem_fin]
        rcases mem_elemWallEdgePairs_iff.mp hpair with
          ⟨i, hi, j, hj, hc1, hc2, heq⟩ | ⟨i, hi, j, hj, _, hc1, hc2, heq⟩
        · rw [heq]; simp only [elemWallVerts, List.mem_toFinset, List.mem_map]
          exact ⟨⟨(i, j), mem_elemWallCoords_iff.mpr ⟨hi, by wr_omega, hc1⟩, rfl⟩,
            ⟨(i, j + 1), mem_elemWallCoords_iff.mpr ⟨hi, hj, hc2⟩, rfl⟩⟩
        · rw [heq]; simp only [elemWallVerts, List.mem_toFinset, List.mem_map]
          exact ⟨⟨(i, j), mem_elemWallCoords_iff.mpr ⟨by wr_omega, hj, hc1⟩, rfl⟩,
            ⟨(i + 1, j), mem_elemWallCoords_iff.mpr ⟨hi, hj, hc2⟩, rfl⟩⟩
      have hne_img : W.vertMap.getD (elemWallEdgePairs Q)[k].1 0 ≠
          W.vertMap.getD (elemWallEdgePairs Q)[k].2 0 := fun heq =>
        hne_uv (hW.2.2.2.2.2.1 _ hmem_uv.1 _ hmem_uv.2 heq)
      have hfl_ne : P.first ≠ P.last := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hne_img
        · rw [h1, h2]; exact hne_img.symm
      by_contra hlt2
      have h1 : P.verts.length = 1 := by
        have := List.length_pos_of_ne_nil hne; wr_omega
      cases hvs : P.verts with
      | nil => exact hne hvs
      | cons a t =>
        rw [hvs] at h1
        cases t with
        | nil =>
          apply hfl_ne
          simp [Path.first, Path.last, hvs]
        | cons _ _ => simp at h1
    have hinner_len : P.inner.length = P.verts.length - 2 := by
      unfold Path.inner; rw [List.length_dropLast, List.length_tail]; wr_omega
    unfold Path.encode encList
    simp only [List.length_append, List.length_cons]
    wr_omega
  -- Sum of `P.inner.length` over all `k` is at most `G.n`, since their inner lists are Nodup
  -- and pairwise disjoint inside `Finset.range G.n`.
  have hinner_sum : (W.edgePaths.flatMap fun P => P.inner).length ≤ G.n := by
    have hnd_all : (W.edgePaths.flatMap fun P => P.inner).Nodup := by
      have hidx_eq : W.edgePaths = (List.finRange (elemWallEdgePairs Q).length).map
          fun k => W.edgePaths.getD k.1 ⟨[], []⟩ := by
        refine List.ext_getElem (by simp [hep]) (fun i h1 h2 => ?_)
        simp only [List.getElem_map, List.getElem_finRange]
        exact (List.getD_eq_getElem _ _ h1).symm
      rw [hidx_eq, List.flatMap_map, List.nodup_flatMap]
      refine ⟨fun k _ => ?_, ?_⟩
      · have hnd := (hW.2.2.2.2.2.2.1 k).1.2.1
        exact (hnd.tail).sublist (List.dropLast_sublist _)
      · refine List.Pairwise.imp_of_mem (fun {k₁ k₂} _ _ hne x hx₁ hx₂ => ?_) (List.nodup_finRange _)
        exact hW.2.2.2.2.2.2.2.1 k₁ k₂ hne x hx₁ (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx₂))
    have hsub : (W.edgePaths.flatMap fun P => P.inner).toFinset ⊆ Finset.range G.n := by
      intro x hx
      rw [List.mem_toFinset, List.mem_flatMap] at hx
      obtain ⟨P, hPmem, hxP⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hPmem
      have hi' : i < (elemWallEdgePairs Q).length := by wr_omega
      have hPi : W.edgePaths[i]'hi = W.edgePaths.getD i ⟨[], []⟩ := (List.getD_eq_getElem _ _ hi).symm
      rw [hPi] at hxP
      exact Finset.mem_range.mpr ((hW.2.2.2.2.2.2.1 ⟨i, hi'⟩).1.2.2.2.1 x
        (List.mem_of_mem_tail (List.mem_of_mem_dropLast hxP)))
    calc (W.edgePaths.flatMap fun P => P.inner).length
        = (W.edgePaths.flatMap fun P => P.inner).toFinset.card := (List.toFinset_card_of_nodup hnd_all).symm
      _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
      _ = G.n := Finset.card_range G.n
  have hflat_len : (W.edgePaths.flatMap Path.encode).length =
      2 * (W.edgePaths.flatMap fun P => P.inner).length + 5 * W.edgePaths.length := by
    have haux : ∀ (n : ℕ) (hn : n ≤ (elemWallEdgePairs Q).length),
        ((W.edgePaths.take n).flatMap Path.encode).length =
        2 * ((W.edgePaths.take n).flatMap fun P => P.inner).length + 5 * n := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        have hm : m < W.edgePaths.length := by wr_omega
        rw [List.take_succ_eq_append_getElem hm, List.flatMap_append, List.flatMap_append,
          List.length_append, List.length_append, List.flatMap_singleton, List.flatMap_singleton,
          ih (by wr_omega)]
        have hget : W.edgePaths[m]'hm = W.edgePaths.getD m ⟨[], []⟩ := (List.getD_eq_getElem _ _ hm).symm
        rw [hget]
        have hpm := hpe ⟨m, by wr_omega⟩
        dsimp only at hpm
        wr_omega
    have h1 := haux (elemWallEdgePairs Q).length le_rfl
    rw [← hep, List.take_length] at h1
    exact h1
  have hel := elemWallEdgePairs_length_le Q
  have h22 : 2 * Q * Q + 5 * (4 * Q * Q) = 22 * Q * Q := by ring
  unfold encode encList
  simp only [List.length_cons, List.length_append, hvm, hflat_len, hep]
  wr_omega

end LabelledWall

end MinorDecomp
