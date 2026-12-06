module

public import MinorDecomp.Statement.Main

/-!
# Checks of the statement on small examples

These examples test the definitions of `MinorDecomp/Statement/` on small inputs, showing that each
definition can hold and behaves as the paper states:

1. Closed maps of the sphere, projective plane, torus and Klein bottle (`Map`, `Map.IsClosed`,
   `Map.eulerChar`, `Map.IsOrientable`).
2. Graph embeddings in surfaces (`Graph.EmbedsIn`).
3. Tree decompositions, adhesions and torsos (`TreeDecomp.IsTreeDecomposition`, `AdhesionAtMost`,
   `torso`).
4. Minor models (`MinorModel.IsModel`, `Graph.HasMinor`).
5. Almost embeddings (`AlmostEmbedding.IsAlmostEmbedding`, `BoundedBy`).
6. Answers of the decomposition algorithm (`IsDecompositionAnswer`).
7. Societies and crooked transactions (`Transaction.IsTransaction`, `Transaction.IsCrooked`).
8. Cylindrical renditions, depth bounds and answers of the society algorithm
   (`Rendition.IsRendition`, `IsCylindrical`, `DepthAtMost`, `IsSocietyAnswer`).
-/

namespace MinorDecomp

/-! ## Private helper lemmas -/

/-- If `cls : Fin F → Fin k` is surjective, constant along `r`, and any two elements with the same
class are joined by `r`-steps, then `Quot r` has cardinality `k`. -/
private lemma card_quot_eq_of_cls {F k : ℕ} {r : Fin F → Fin F → Prop}
    (cls : Fin F → Fin k)
    (hsurj : Function.Surjective cls)
    (hconst : ∀ x y, r x y → cls x = cls y)
    (hjoin : ∀ x y, cls x = cls y → Relation.EqvGen r x y) :
    Nat.card (Quot r) = k := by
  let f : Quot r → Fin k := Quot.lift cls hconst
  have hinj : Function.Injective f := by
    intro a b hab
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y => exact Quot.eqvGen_sound (hjoin x y hab)
  have hf_surj : Function.Surjective f := fun c => by
    obtain ⟨x, hx⟩ := hsurj c
    exact ⟨Quot.mk r x, hx⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hf_surj⟩), Nat.card_fin]

/-- Under the same hypotheses as `card_quot_eq_of_cls`, two flags have the same quotient class iff
they have the same `cls` value. -/
private lemma quot_mk_eq_iff_cls {F k : ℕ} {r : Fin F → Fin F → Prop}
    (cls : Fin F → Fin k)
    (hconst : ∀ x y, r x y → cls x = cls y)
    (hjoin : ∀ x y, cls x = cls y → Relation.EqvGen r x y)
    (x y : Fin F) :
    Quot.mk r x = Quot.mk r y ↔ cls x = cls y :=
  ⟨fun h => congrArg (Quot.lift cls hconst) h, fun h => Quot.eqvGen_sound (hjoin x y h)⟩

/-- Joining every element to the representative of its class via a parent map with decreasing
distance. -/
private lemma eqvGen_of_parent {F k : ℕ} {r : Fin F → Fin F → Prop}
    (cls : Fin F → Fin k) (rep : Fin k → Fin F)
    (parent : Fin F → Fin F) (dist : Fin F → ℕ)
    (hconst : ∀ x y, r x y → cls x = cls y)
    (htree : ∀ x, x = rep (cls x) ∨ (r x (parent x) ∧ dist (parent x) < dist x)) :
    ∀ x, Relation.EqvGen r x (rep (cls x)) := by
  intro x
  generalize hn : dist x = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases htree x with hrep | ⟨hstep, hlt⟩
    · exact hrep ▸ Relation.EqvGen.refl _
    · have hcls : cls x = cls (parent x) := hconst _ _ hstep
      rw [hcls]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
        (ih (dist (parent x)) (hn ▸ hlt) (parent x) rfl)

/-- Any two elements with the same class are joined by `r`-steps if each joins its representative. -/
private lemma eqvGen_of_cls_eq {F k : ℕ} {r : Fin F → Fin F → Prop}
    (cls : Fin F → Fin k) (rep : Fin k → Fin F)
    (hrep : ∀ x, Relation.EqvGen r x (rep (cls x))) :
    ∀ x y, cls x = cls y → Relation.EqvGen r x y := by
  intro x y hxy
  have hx := hrep x
  have hy := hrep y
  rw [hxy] at hx
  exact Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.symm _ _ hy)

/-- `card_quot_eq_of_cls` specialized to a parent tree for a binary-generator relation
`r x y ↔ y = f x ∨ y = g x`. -/
private lemma card_quot_of_tree {F k : ℕ} {f g : Fin F → Fin F}
    (cls : Fin F → Fin k) (rep : Fin k → Fin F)
    (parent : Fin F → Fin F) (dist : Fin F → ℕ)
    (hrep : ∀ c, cls (rep c) = c)
    (hfg : ∀ x, cls (f x) = cls x ∧ cls (g x) = cls x)
    (htree : ∀ x, x = rep (cls x) ∨
      ((parent x = f x ∨ parent x = g x) ∧ dist (parent x) < dist x)) :
    Nat.card (Quot fun x y => y = f x ∨ y = g x) = k := by
  have hconst : ∀ x y, (y = f x ∨ y = g x) → cls x = cls y := by
    rintro x _ (rfl | rfl)
    · exact (hfg x).1.symm
    · exact (hfg x).2.symm
  refine card_quot_eq_of_cls cls (fun c => ⟨rep c, hrep c⟩) hconst ?_
  exact eqvGen_of_cls_eq cls rep (eqvGen_of_parent cls rep parent dist hconst htree)

/-- Proving `Map.IsClosed` from the local involution/commutation axioms and a spanning parent tree
rooted at flag `0`. -/
private lemma isClosed_of_tree {F : ℕ} (t0 t1 t2 : Fin F → Fin F) (hF : 0 < F)
    (hinv : ∀ x, t0 (t0 x) = x ∧ t1 (t1 x) = x ∧ t2 (t2 x) = x)
    (hfp : ∀ x, t0 x ≠ x ∧ t1 x ≠ x ∧ t2 x ≠ x)
    (hcomm : ∀ x, t0 (t2 x) = t2 (t0 x) ∧ t0 x ≠ t2 x)
    (parent : Fin F → Fin F) (dist : Fin F → ℕ)
    (htree : ∀ x : Fin F, x = ⟨0, hF⟩ ∨
      ((parent x = t0 x ∨ parent x = t1 x ∨ parent x = t2 x) ∧ dist (parent x) < dist x)) :
    (⟨F, t0, t1, t2⟩ : Map).IsClosed := by
  refine ⟨hF, hinv, hfp, hcomm, ?_⟩
  have hjoin := eqvGen_of_parent (r := (⟨F, t0, t1, t2⟩ : Map).step) (fun _ => (0 : Fin 1))
    (fun _ => ⟨0, hF⟩) parent dist (fun _ _ _ => rfl) htree
  exact fun x y => eqvGen_of_cls_eq (fun _ => (0 : Fin 1)) (fun _ => ⟨0, hF⟩) hjoin x y rfl

/-- Computing `Function.minimalPeriod f x = n` from `f^[n] x = x` and non-periodicity for smaller
positive iterates. -/
private lemma minimalPeriod_eq_of {α : Type*} (f : α → α) (x : α) (n : ℕ)
    (hn : 0 < n) (hper : f^[n] x = x) (hmin : ∀ k : Fin n, 0 < k.1 → f^[k.1] x ≠ x) :
    Function.minimalPeriod f x = n := by
  have hle : Function.minimalPeriod f x ≤ n :=
    Function.IsPeriodicPt.minimalPeriod_le hn hper
  have hpos : 0 < Function.minimalPeriod f x :=
    Function.IsPeriodicPt.minimalPeriod_pos hn hper
  by_contra hne
  have hlt : Function.minimalPeriod f x < n := lt_of_le_of_ne hle hne
  exact hmin ⟨Function.minimalPeriod f x, hlt⟩ hpos Function.iterate_minimalPeriod

/-! ## Graphs -/

/-- The triangle on the vertices `0, 1, 2`. -/
def triangle : Graph := ⟨3, [(0, 1), (1, 2), (2, 0)]⟩

/-- The triangle is a valid simple graph. -/
example : triangle.IsSimple := by
  unfold Graph.IsSimple Graph.IsValid
  decide

/-- The encoding of the triangle matches `n, m` followed by its three edges. -/
example : triangle.encode = [3, 3, 0, 1, 1, 2, 2, 0] := rfl

/-- Two edges with the same ends, in either order, are parallel: the graph is not simple. -/
example : ¬ (⟨2, [(0, 1), (1, 0)]⟩ : Graph).IsSimple := by
  unfold Graph.IsSimple Graph.IsValid
  decide

/-- A loop is not allowed in a simple graph. -/
example : ¬ (⟨1, [(0, 0)]⟩ : Graph).IsSimple := by
  unfold Graph.IsSimple Graph.IsValid
  decide

/-! ## 1. Maps of closed surfaces -/

/-- The sphere with one edge and two vertices (4 flags): `τ₀` swaps `0↔2, 1↔3` and `τ₁ = τ₂` swaps
`0↔1, 2↔3`. -/
def sphereOneEdge : Map :=
  ⟨4, ![2, 3, 0, 1], ![1, 0, 3, 2], ![1, 0, 3, 2]⟩

/-- The 4-flag sphere map is closed. -/
example : sphereOneEdge.IsClosed :=
  isClosed_of_tree (![2, 3, 0, 1] : Fin 4 → Fin 4) ![1, 0, 3, 2] ![1, 0, 3, 2]
    (by decide) (by decide) (by decide) (by decide)
    ![0, 0, 0, 1] ![0, 1, 1, 2] (by decide)

/-- The 4-flag sphere map has Euler characteristic `2` (2 vertices, 1 edge, 1 face). -/
example : sphereOneEdge.eulerChar = 2 := by
  have hv : Nat.card (Quot sphereOneEdge.vStep) = 2 :=
    card_quot_of_tree (F := 4) (k := 2) ![0, 0, 1, 1] ![0, 2] ![0, 0, 2, 2] ![0, 1, 0, 1]
      (by decide) (by dsimp [sphereOneEdge]; decide) (by dsimp [sphereOneEdge]; decide)
  have he : Nat.card (Quot sphereOneEdge.eStep) = 1 :=
    card_quot_of_tree (F := 4) (k := 1) ![0, 0, 0, 0] ![0] ![0, 0, 0, 1] ![0, 1, 1, 2]
      (by decide) (by dsimp [sphereOneEdge]; decide) (by dsimp [sphereOneEdge]; decide)
  have hf : Nat.card (Quot sphereOneEdge.fStep) = 1 :=
    card_quot_of_tree (F := 4) (k := 1) ![0, 0, 0, 0] ![0] ![0, 0, 0, 1] ![0, 1, 1, 2]
      (by decide) (by dsimp [sphereOneEdge]; decide) (by dsimp [sphereOneEdge]; decide)
  unfold Map.eulerChar
  rw [hv, he, hf]
  norm_num

/-- The 4-flag sphere map is orientable. -/
example : sphereOneEdge.IsOrientable :=
  ⟨(![false, true, true, false] : Fin 4 → Bool), by dsimp [sphereOneEdge]; decide⟩

/-- The projective plane with one vertex, one one-sided loop and one face (4 flags): `τ₀` swaps
`0↔2, 1↔3`, `τ₁` swaps `0↔3, 1↔2`, and `τ₂` swaps `0↔1, 2↔3`. -/
def projectivePlane : Map :=
  ⟨4, ![2, 3, 0, 1], ![3, 2, 1, 0], ![1, 0, 3, 2]⟩

/-- The 4-flag projective plane map is closed. -/
private lemma projectivePlane_isClosed : projectivePlane.IsClosed :=
  isClosed_of_tree (![2, 3, 0, 1] : Fin 4 → Fin 4) ![3, 2, 1, 0] ![1, 0, 3, 2]
    (by decide) (by decide) (by decide) (by decide)
    ![0, 0, 0, 1] ![0, 1, 1, 2] (by decide)

/-- The projective plane map is closed. -/
example : projectivePlane.IsClosed := projectivePlane_isClosed

/-- The projective plane map has Euler characteristic `1` (1 vertex, 1 edge, 1 face). -/
private lemma projectivePlane_eulerChar : projectivePlane.eulerChar = 1 := by
  have hv : Nat.card (Quot projectivePlane.vStep) = 1 :=
    card_quot_of_tree (F := 4) (k := 1) ![0, 0, 0, 0] ![0] ![0, 0, 1, 0] ![0, 1, 2, 1]
      (by decide) (by dsimp [projectivePlane]; decide) (by dsimp [projectivePlane]; decide)
  have he : Nat.card (Quot projectivePlane.eStep) = 1 :=
    card_quot_of_tree (F := 4) (k := 1) ![0, 0, 0, 0] ![0] ![0, 0, 0, 1] ![0, 1, 1, 2]
      (by decide) (by dsimp [projectivePlane]; decide) (by dsimp [projectivePlane]; decide)
  have hf : Nat.card (Quot projectivePlane.fStep) = 1 :=
    card_quot_of_tree (F := 4) (k := 1) ![0, 0, 0, 0] ![0] ![0, 2, 0, 0] ![0, 2, 1, 1]
      (by decide) (by dsimp [projectivePlane]; decide) (by dsimp [projectivePlane]; decide)
  unfold Map.eulerChar
  rw [hv, he, hf]
  norm_num

/-- The projective plane map has Euler characteristic `1`. -/
example : projectivePlane.eulerChar = 1 := projectivePlane_eulerChar

/-- The projective plane map is not orientable: `0 →τ₀ 2 →τ₂ 3 →τ₁ 0` is an odd cycle. -/
private lemma projectivePlane_not_orientable : ¬ projectivePlane.IsOrientable := by
  rintro ⟨c, hc⟩
  have h02 : c (2 : Fin 4) ≠ c (0 : Fin 4) := (hc (0 : Fin 4)).1
  have h23 : c (3 : Fin 4) ≠ c (2 : Fin 4) := (hc (2 : Fin 4)).2.2
  have h03 : c (3 : Fin 4) ≠ c (0 : Fin 4) := (hc (0 : Fin 4)).2.1
  cases h0 : c (0 : Fin 4) <;> cases h2 : c (2 : Fin 4) <;> cases h3 : c (3 : Fin 4) <;> simp_all

/-- The projective plane map is not orientable. -/
example : ¬ projectivePlane.IsOrientable := projectivePlane_not_orientable

/-- The torus with one vertex, two edges and one face (8 flags, the standard square with opposite
sides identified in matching orientations). -/
def torusMap : Map :=
  ⟨8, ![2, 3, 0, 1, 6, 7, 4, 5], ![6, 4, 7, 5, 1, 3, 0, 2], ![1, 0, 3, 2, 5, 4, 7, 6]⟩

/-- The 8-flag torus map is closed. -/
example : torusMap.IsClosed :=
  isClosed_of_tree (![2, 3, 0, 1, 6, 7, 4, 5] : Fin 8 → Fin 8)
    ![6, 4, 7, 5, 1, 3, 0, 2] ![1, 0, 3, 2, 5, 4, 7, 6]
    (by decide) (by decide) (by decide) (by decide)
    ![0, 0, 0, 1, 1, 4, 0, 6] ![0, 1, 1, 2, 2, 3, 1, 2] (by decide)

/-- The 8-flag torus map has Euler characteristic `0` (1 vertex, 2 edges, 1 face). -/
example : torusMap.eulerChar = 0 := by
  have hv : Nat.card (Quot torusMap.vStep) = 1 :=
    card_quot_of_tree (F := 8) (k := 1) ![0, 0, 0, 0, 0, 0, 0, 0] ![0]
      ![0, 0, 7, 5, 1, 4, 0, 6] ![0, 1, 3, 4, 2, 3, 1, 2]
      (by decide) (by dsimp [torusMap]; decide) (by dsimp [torusMap]; decide)
  have he : Nat.card (Quot torusMap.eStep) = 2 :=
    card_quot_of_tree (F := 8) (k := 2) ![0, 0, 0, 0, 1, 1, 1, 1] ![0, 4]
      ![0, 0, 0, 1, 4, 4, 4, 5] ![0, 1, 1, 2, 0, 1, 1, 2]
      (by decide) (by dsimp [torusMap]; decide) (by dsimp [torusMap]; decide)
  have hf : Nat.card (Quot torusMap.fStep) = 1 :=
    card_quot_of_tree (F := 8) (k := 1) ![0, 0, 0, 0, 0, 0, 0, 0] ![0]
      ![0, 4, 0, 1, 6, 7, 0, 2] ![0, 3, 1, 4, 2, 3, 1, 2]
      (by decide) (by dsimp [torusMap]; decide) (by dsimp [torusMap]; decide)
  unfold Map.eulerChar
  rw [hv, he, hf]
  norm_num

/-- The 8-flag torus map is orientable. -/
example : torusMap.IsOrientable :=
  ⟨(![false, true, true, false, false, true, true, false] : Fin 8 → Bool),
    by dsimp [torusMap]; decide⟩

/-- The Klein bottle with one vertex, two edges and one face (8 flags, obtained from `torusMap` by
reversing the attachment of one end of the second edge). -/
def kleinBottleMap : Map :=
  ⟨8, ![2, 3, 0, 1, 6, 7, 4, 5], ![7, 4, 6, 5, 1, 3, 2, 0], ![1, 0, 3, 2, 5, 4, 7, 6]⟩

/-- The 8-flag Klein bottle map is closed. -/
example : kleinBottleMap.IsClosed :=
  isClosed_of_tree (![2, 3, 0, 1, 6, 7, 4, 5] : Fin 8 → Fin 8)
    ![7, 4, 6, 5, 1, 3, 2, 0] ![1, 0, 3, 2, 5, 4, 7, 6]
    (by decide) (by decide) (by decide) (by decide)
    ![0, 0, 0, 1, 1, 4, 2, 0] ![0, 1, 1, 2, 2, 3, 2, 1] (by decide)

/-- The 8-flag Klein bottle map has Euler characteristic `0` (1 vertex, 2 edges, 1 face). -/
example : kleinBottleMap.eulerChar = 0 := by
  have hv : Nat.card (Quot kleinBottleMap.vStep) = 1 :=
    card_quot_of_tree (F := 8) (k := 1) ![0, 0, 0, 0, 0, 0, 0, 0] ![0]
      ![0, 0, 6, 5, 1, 4, 7, 0] ![0, 1, 3, 4, 2, 3, 2, 1]
      (by decide) (by dsimp [kleinBottleMap]; decide) (by dsimp [kleinBottleMap]; decide)
  have he : Nat.card (Quot kleinBottleMap.eStep) = 2 :=
    card_quot_of_tree (F := 8) (k := 2) ![0, 0, 0, 0, 1, 1, 1, 1] ![0, 4]
      ![0, 0, 0, 1, 4, 4, 4, 5] ![0, 1, 1, 2, 0, 1, 1, 2]
      (by decide) (by dsimp [kleinBottleMap]; decide) (by dsimp [kleinBottleMap]; decide)
  have hf : Nat.card (Quot kleinBottleMap.fStep) = 1 :=
    card_quot_of_tree (F := 8) (k := 1) ![0, 0, 0, 0, 0, 0, 0, 0] ![0]
      ![0, 4, 0, 1, 6, 7, 2, 0] ![0, 4, 1, 5, 3, 2, 2, 1]
      (by decide) (by dsimp [kleinBottleMap]; decide) (by dsimp [kleinBottleMap]; decide)
  unfold Map.eulerChar
  rw [hv, he, hf]
  norm_num

/-- The 8-flag Klein bottle map is not orientable: `0 →τ₀ 2 →τ₁ 6 →τ₀ 4 →τ₁ 1 →τ₂ 0` is a 5-cycle
along which any 2-coloring would have to flip 5 times. -/
example : ¬ kleinBottleMap.IsOrientable := by
  rintro ⟨c, hc⟩
  have h02 : c (2 : Fin 8) ≠ c (0 : Fin 8) := (hc (0 : Fin 8)).1
  have h26 : c (6 : Fin 8) ≠ c (2 : Fin 8) := (hc (2 : Fin 8)).2.1
  have h64 : c (4 : Fin 8) ≠ c (6 : Fin 8) := (hc (6 : Fin 8)).1
  have h41 : c (1 : Fin 8) ≠ c (4 : Fin 8) := (hc (4 : Fin 8)).2.1
  have h01 : c (1 : Fin 8) ≠ c (0 : Fin 8) := (hc (0 : Fin 8)).2.2
  cases h0 : c (0 : Fin 8) <;> cases h1 : c (1 : Fin 8) <;> cases h2 : c (2 : Fin 8) <;>
    cases h4 : c (4 : Fin 8) <;> cases h6 : c (6 : Fin 8) <;> simp_all

/-! ## Sphere maps of cycles (used for embeddings, almost embeddings and renditions) -/

/-- The sphere map of an `n`-cycle (`n ≥ 1`): `4n` flags, `n` vertices, `n` edges and `2` faces
(face `0` on even flags and face `1` on odd flags). Edge `k` has flags `4k, 4k+1` at vertex `k`
and `4k+2, 4k+3` at vertex `(k + 1) % n`. -/
def cycleMap (n : ℕ) : Map where
  F := 4 * n
  t0 x := ⟨4 * (x.1 / 4) + (x.1 % 4 + 2) % 4, by have := x.2; omega⟩
  t1 x :=
    if h : x.1 % 4 < 2 then
      ⟨4 * ((x.1 / 4 + n - 1) % n) + (x.1 % 4 + 2), by
        have hx := x.2
        have hlt : (x.1 / 4 + n - 1) % n < n := Nat.mod_lt _ (by omega)
        omega⟩
    else
      ⟨4 * ((x.1 / 4 + 1) % n) + (x.1 % 4 - 2), by
        have hx := x.2
        have hlt : (x.1 / 4 + 1) % n < n := Nat.mod_lt _ (by omega)
        omega⟩
  t2 x := ⟨4 * (x.1 / 4) + if x.1 % 2 = 0 then x.1 % 4 + 1 else x.1 % 4 - 1, by
    have := x.2; split_ifs <;> omega⟩

private def cycleVCls (n : ℕ) (hn : 0 < n) (x : Fin (4 * n)) : Fin n :=
  ⟨(x.1 / 4 + if x.1 % 4 < 2 then 0 else 1) % n, Nat.mod_lt _ hn⟩

private def cycleECls (n : ℕ) (x : Fin (4 * n)) : Fin n :=
  ⟨x.1 / 4, by have := x.2; omega⟩

private def cycleFCls (n : ℕ) (x : Fin (4 * n)) : Fin 2 :=
  ⟨x.1 % 2, Nat.mod_lt _ (by omega)⟩

private lemma cycleMap_t0_val (n : ℕ) (x : Fin (4 * n)) :
    ((cycleMap n).t0 x).1 = 4 * (x.1 / 4) + (x.1 % 4 + 2) % 4 := rfl

private lemma cycleMap_t2_val (n : ℕ) (x : Fin (4 * n)) :
    ((cycleMap n).t2 x).1 =
      4 * (x.1 / 4) + if x.1 % 2 = 0 then x.1 % 4 + 1 else x.1 % 4 - 1 := rfl

private lemma cycleMap_t1_lt (n : ℕ) (x : Fin (4 * n)) (h : x.1 % 4 < 2) :
    ((cycleMap n).t1 x).1 = 4 * ((x.1 / 4 + n - 1) % n) + (x.1 % 4 + 2) := by
  simp [cycleMap, h]

private lemma cycleMap_t1_ge (n : ℕ) (x : Fin (4 * n)) (h : ¬ x.1 % 4 < 2) :
    ((cycleMap n).t1 x).1 = 4 * ((x.1 / 4 + 1) % n) + (x.1 % 4 - 2) := by
  simp [cycleMap, h]

private lemma mod_sub_add_cancel {n k : ℕ} (hk : k < n) :
    ((k + n - 1) % n + 1) % n = k := by
  have h1 : (k + n - 1) + 1 = k + n := by omega
  rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private lemma mod_add_sub_cancel {n k : ℕ} (hk : k < n) :
    ((k + 1) % n + n - 1) % n = k := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h | h
  · have h1 : (k + 1) % n = 0 := by rw [show k + 1 = n from h, Nat.mod_self]
    rw [h1]
    have : (0 + n - 1) = k := by omega
    rw [this, Nat.mod_eq_of_lt hk]
  · rw [Nat.mod_eq_of_lt h]
    have : k + 1 + n - 1 = k + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private lemma cycleVCls_inv (n : ℕ) (hn : 0 < n) (x : Fin (4 * n)) :
    cycleVCls n hn ((cycleMap n).t1 x) = cycleVCls n hn x ∧
    cycleVCls n hn ((cycleMap n).t2 x) = cycleVCls n hn x := by
  constructor
  · apply Fin.ext
    by_cases h : x.1 % 4 < 2
    · have ht1 := cycleMap_t1_lt n x h
      have hq : ((cycleMap n).t1 x).1 / 4 = (x.1 / 4 + n - 1) % n := by omega
      have hr : ((cycleMap n).t1 x).1 % 4 = x.1 % 4 + 2 := by omega
      have hge' : ¬ x.1 % 4 + 2 < 2 := by omega
      simp only [cycleVCls, hq, hr, h, hge', ↓reduceIte, add_zero]
      have hk : x.1 / 4 < n := by have := x.2; omega
      rw [mod_sub_add_cancel hk, Nat.mod_eq_of_lt hk]
    · have ht1 := cycleMap_t1_ge n x h
      have hq : ((cycleMap n).t1 x).1 / 4 = (x.1 / 4 + 1) % n := by omega
      have hr : ((cycleMap n).t1 x).1 % 4 = x.1 % 4 - 2 := by omega
      have hlt' : x.1 % 4 - 2 < 2 := by omega
      simp only [cycleVCls, hq, hr, h, hlt', ↓reduceIte, add_zero, Nat.mod_mod]
  · apply Fin.ext
    have ht2 := cycleMap_t2_val n x
    have hq : ((cycleMap n).t2 x).1 / 4 = x.1 / 4 := by split_ifs at ht2 <;> omega
    have hlt : (((cycleMap n).t2 x).1 % 4 < 2) ↔ (x.1 % 4 < 2) := by split_ifs at ht2 <;> omega
    simp only [cycleVCls, hq, hlt]

private lemma cycleVCls_join (n : ℕ) (hn : 0 < n) :
    ∀ x : Fin (4 * n),
      Relation.EqvGen (cycleMap n).vStep x
        ⟨4 * (cycleVCls n hn x).1, by have := (cycleVCls n hn x).2; dsimp [cycleMap]; omega⟩ := by
  intro x
  have hx2 := x.2
  have hcv := (cycleVCls n hn x).2
  by_cases h0 : x.1 % 4 = 0
  · have hx : (x : Fin (cycleMap n).F) = ⟨4 * (cycleVCls n hn x).1, by omega⟩ := by
      apply Fin.ext
      have hk : x.1 / 4 < n := by omega
      simp [cycleVCls, h0, Nat.mod_eq_of_lt hk]
      omega
    exact Eq.subst (motive := fun y => Relation.EqvGen (cycleMap n).vStep x y) hx
      (Relation.EqvGen.refl x)
  · by_cases h1 : x.1 % 4 = 1
    · have ht2 : (cycleMap n).t2 x = ⟨4 * (cycleVCls n hn x).1, by dsimp [cycleMap]; omega⟩ := by
        apply Fin.ext
        have hk : x.1 / 4 < n := by omega
        have ht := cycleMap_t2_val n x
        simp only [cycleVCls, h1, show (1 : ℕ) < 2 by omega, ↓reduceIte, add_zero,
          Nat.mod_eq_of_lt hk]
        split_ifs at ht <;> omega
      rw [← ht2]
      exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · by_cases h2 : x.1 % 4 = 2
      · have ht1 : (cycleMap n).t1 x = ⟨4 * (cycleVCls n hn x).1, by dsimp [cycleMap]; omega⟩ := by
          apply Fin.ext
          have hge : ¬ x.1 % 4 < 2 := by omega
          have ht := cycleMap_t1_ge n x hge
          simp only [cycleVCls, h2, show ¬ (2 : ℕ) < 2 by omega, ↓reduceIte]
          omega
        rw [← ht1]
        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · have h3 : x.1 % 4 = 3 := by omega
        have hstep1 : (cycleMap n).vStep x ((cycleMap n).t2 x) := Or.inr rfl
        have ht2_val : ((cycleMap n).t2 x).1 = 4 * (x.1 / 4) + 2 := by
          have ht := cycleMap_t2_val n x; split_ifs at ht <;> omega
        have ht1t2 : (cycleMap n).t1 ((cycleMap n).t2 x) =
            ⟨4 * (cycleVCls n hn x).1, by dsimp [cycleMap]; omega⟩ := by
          apply Fin.ext
          have hge : ¬ ((cycleMap n).t2 x).1 % 4 < 2 := by omega
          have ht := cycleMap_t1_ge n ((cycleMap n).t2 x) hge
          have hq : ((cycleMap n).t2 x).1 / 4 = x.1 / 4 := by omega
          have hr : ((cycleMap n).t2 x).1 % 4 = 2 := by omega
          rw [hq, hr] at ht
          simp only [cycleVCls, h3, show ¬ (3 : ℕ) < 2 by omega, ↓reduceIte]
          omega
        rw [← ht1t2]
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ hstep1)
          (Relation.EqvGen.rel _ _ (Or.inl rfl))

private lemma cycleMap_sameVertex_iff (n : ℕ) (hn : 0 < n) (x y : Fin (4 * n)) :
    (cycleMap n).SameVertex x y ↔ cycleVCls n hn x = cycleVCls n hn y := by
  have hconst : ∀ a b, (cycleMap n).vStep a b → cycleVCls n hn a = cycleVCls n hn b := by
    rintro a _ (rfl | rfl)
    · exact (cycleVCls_inv n hn a).1.symm
    · exact (cycleVCls_inv n hn a).2.symm
  exact quot_mk_eq_iff_cls (cycleVCls n hn) hconst
    (eqvGen_of_cls_eq (cycleVCls n hn)
      (fun c => ⟨4 * c.1, by have := c.2; omega⟩) (cycleVCls_join n hn)) x y

private lemma cycleMap_card_v (n : ℕ) (hn : 0 < n) :
    Nat.card (Quot (cycleMap n).vStep) = n := by
  have hconst : ∀ a b, (cycleMap n).vStep a b → cycleVCls n hn a = cycleVCls n hn b := by
    rintro a _ (rfl | rfl)
    · exact (cycleVCls_inv n hn a).1.symm
    · exact (cycleVCls_inv n hn a).2.symm
  refine card_quot_eq_of_cls (cycleVCls n hn) ?_ hconst
    (eqvGen_of_cls_eq (cycleVCls n hn)
      (fun c => ⟨4 * c.1, by have := c.2; omega⟩) (cycleVCls_join n hn))
  intro c
  refine ⟨⟨4 * c.1, by have := c.2; dsimp [cycleMap]; omega⟩, ?_⟩
  apply Fin.ext
  simp [cycleVCls, Nat.mod_eq_of_lt c.2]

private lemma cycleECls_inv (n : ℕ) (x : Fin (4 * n)) :
    cycleECls n ((cycleMap n).t0 x) = cycleECls n x ∧
    cycleECls n ((cycleMap n).t2 x) = cycleECls n x := by
  constructor <;> apply Fin.ext
  · have ht := cycleMap_t0_val n x; simp only [cycleECls]; omega
  · have ht := cycleMap_t2_val n x; simp only [cycleECls]; split_ifs at ht <;> omega

private lemma cycleECls_join (n : ℕ) :
    ∀ x : Fin (4 * n),
      Relation.EqvGen (cycleMap n).eStep x
        ⟨4 * (cycleECls n x).1, by have := (cycleECls n x).2; dsimp [cycleMap]; omega⟩ := by
  intro x
  have hce := (cycleECls n x).2
  by_cases h0 : x.1 % 4 = 0
  · have hx : (x : Fin (cycleMap n).F) = ⟨4 * (cycleECls n x).1, by omega⟩ := by
      apply Fin.ext; simp only [cycleECls]; omega
    exact Eq.subst (motive := fun y => Relation.EqvGen (cycleMap n).eStep x y) hx
      (Relation.EqvGen.refl x)
  · by_cases h1 : x.1 % 4 = 1
    · have ht2 : (cycleMap n).t2 x = ⟨4 * (cycleECls n x).1, by dsimp [cycleMap]; omega⟩ := by
        apply Fin.ext; have ht := cycleMap_t2_val n x; simp only [cycleECls]; split_ifs at ht <;> omega
      rw [← ht2]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · by_cases h2 : x.1 % 4 = 2
      · have ht0 : (cycleMap n).t0 x = ⟨4 * (cycleECls n x).1, by dsimp [cycleMap]; omega⟩ := by
          apply Fin.ext; have ht := cycleMap_t0_val n x; simp only [cycleECls]; omega
        rw [← ht0]; exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · have h3 : x.1 % 4 = 3 := by omega
        have ht0t2 : (cycleMap n).t0 ((cycleMap n).t2 x) =
            ⟨4 * (cycleECls n x).1, by dsimp [cycleMap]; omega⟩ := by
          apply Fin.ext
          have ht2 := cycleMap_t2_val n x
          have ht0 := cycleMap_t0_val n ((cycleMap n).t2 x)
          simp only [cycleECls]; split_ifs at ht2 <;> omega
        rw [← ht0t2]
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl))

private lemma cycleMap_sameEdge_iff (n : ℕ) (x y : Fin (4 * n)) :
    (cycleMap n).SameEdge x y ↔ cycleECls n x = cycleECls n y := by
  have hconst : ∀ a b, (cycleMap n).eStep a b → cycleECls n a = cycleECls n b := by
    rintro a _ (rfl | rfl)
    · exact (cycleECls_inv n a).1.symm
    · exact (cycleECls_inv n a).2.symm
  exact quot_mk_eq_iff_cls (cycleECls n) hconst
    (eqvGen_of_cls_eq (cycleECls n)
      (fun c => ⟨4 * c.1, by have := c.2; omega⟩) (cycleECls_join n)) x y

private lemma cycleMap_card_e (n : ℕ) :
    Nat.card (Quot (cycleMap n).eStep) = n := by
  have hconst : ∀ a b, (cycleMap n).eStep a b → cycleECls n a = cycleECls n b := by
    rintro a _ (rfl | rfl)
    · exact (cycleECls_inv n a).1.symm
    · exact (cycleECls_inv n a).2.symm
  refine card_quot_eq_of_cls (cycleECls n) ?_ hconst
    (eqvGen_of_cls_eq (cycleECls n)
      (fun c => ⟨4 * c.1, by have := c.2; omega⟩) (cycleECls_join n))
  intro c
  exact ⟨⟨4 * c.1, by have := c.2; dsimp [cycleMap]; omega⟩, by apply Fin.ext; simp [cycleECls]⟩

private lemma cycleFCls_inv (n : ℕ) (x : Fin (4 * n)) :
    cycleFCls n ((cycleMap n).t0 x) = cycleFCls n x ∧
    cycleFCls n ((cycleMap n).t1 x) = cycleFCls n x := by
  constructor <;> apply Fin.ext
  · have := cycleMap_t0_val n x; simp only [cycleFCls]; omega
  · by_cases h : x.1 % 4 < 2
    · have := cycleMap_t1_lt n x h; simp only [cycleFCls]; omega
    · have := cycleMap_t1_ge n x h; simp only [cycleFCls]; omega

private lemma cycleFCls_join (n : ℕ) (hn : 0 < n) :
    ∀ x : Fin (4 * n),
      Relation.EqvGen (cycleMap n).fStep x
        ⟨(cycleFCls n x).1, by have := (cycleFCls n x).2; dsimp [cycleMap]; omega⟩ := by
  intro x
  have hx2 := x.2
  have hlow : ∀ k (hk : k < n) (b : ℕ) (hb : b < 2),
      Relation.EqvGen (cycleMap n).fStep
        ⟨4 * k + b, by dsimp [cycleMap]; omega⟩
        ⟨b, by dsimp [cycleMap]; omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ b hb
      simpa using Relation.EqvGen.refl (r := (cycleMap n).fStep) ⟨b, by dsimp [cycleMap]; omega⟩
    | succ k ih =>
      intro hk b hb
      let a : Fin (4 * n) := ⟨4 * (k + 1) + b, by omega⟩
      have ha_lt : a.1 % 4 < 2 := by simp [a]; omega
      have ht1a : ((cycleMap n).t1 a).1 = 4 * k + (b + 2) := by
        rw [cycleMap_t1_lt n a ha_lt]
        have hq : a.1 / 4 = k + 1 := by simp [a]; omega
        have hr : a.1 % 4 = b := by simp [a]; omega
        rw [hq, hr]
        have hmod : (k + 1 + n - 1) % n = k := by
          have : k + 1 + n - 1 = k + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      have ht0t1a : (cycleMap n).t0 ((cycleMap n).t1 a) = ⟨4 * k + b, by dsimp [cycleMap]; omega⟩ := by
        apply Fin.ext
        have ht0 := cycleMap_t0_val n ((cycleMap n).t1 a)
        rw [ht1a] at ht0
        dsimp
        omega
      have hstep : Relation.EqvGen (cycleMap n).fStep a ⟨4 * k + b, by dsimp [cycleMap]; omega⟩ := by
        rw [← ht0t1a]
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
      exact Relation.EqvGen.trans _ _ _ hstep (ih (by omega) b hb)
  by_cases hlt : x.1 % 4 < 2
  · have hx : (⟨4 * (x.1 / 4) + x.1 % 2, by dsimp [cycleMap]; omega⟩ : Fin (cycleMap n).F) = x := by
      apply Fin.ext; dsimp; omega
    exact Eq.subst (motive := fun y => Relation.EqvGen (cycleMap n).fStep y
        ⟨(cycleFCls n x).1, by have := (cycleFCls n x).2; dsimp [cycleMap]; omega⟩) hx
      (hlow (x.1 / 4) (by omega) (x.1 % 2) (by omega))
  · have ht0 : (cycleMap n).t0 x = ⟨4 * (x.1 / 4) + x.1 % 2, by dsimp [cycleMap]; omega⟩ := by
      apply Fin.ext; have h := cycleMap_t0_val n x; dsimp; omega
    have hstep : (cycleMap n).fStep x ⟨4 * (x.1 / 4) + x.1 % 2, by dsimp [cycleMap]; omega⟩ :=
      Or.inl ht0.symm
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ hstep)
      (hlow (x.1 / 4) (by omega) (x.1 % 2) (by omega))

private lemma cycleMap_sameFace_iff (n : ℕ) (hn : 0 < n) (x y : Fin (4 * n)) :
    (cycleMap n).SameFace x y ↔ cycleFCls n x = cycleFCls n y := by
  have hconst : ∀ a b, (cycleMap n).fStep a b → cycleFCls n a = cycleFCls n b := by
    rintro a _ (rfl | rfl)
    · exact (cycleFCls_inv n a).1.symm
    · exact (cycleFCls_inv n a).2.symm
  exact quot_mk_eq_iff_cls (cycleFCls n) hconst
    (eqvGen_of_cls_eq (cycleFCls n)
      (fun c => ⟨c.1, by have := c.2; omega⟩) (cycleFCls_join n hn)) x y

private lemma cycleMap_card_f (n : ℕ) (hn : 0 < n) :
    Nat.card (Quot (cycleMap n).fStep) = 2 := by
  have hconst : ∀ a b, (cycleMap n).fStep a b → cycleFCls n a = cycleFCls n b := by
    rintro a _ (rfl | rfl)
    · exact (cycleFCls_inv n a).1.symm
    · exact (cycleFCls_inv n a).2.symm
  refine card_quot_eq_of_cls (cycleFCls n) ?_ hconst
    (eqvGen_of_cls_eq (cycleFCls n)
      (fun c => ⟨c.1, by have := c.2; omega⟩) (cycleFCls_join n hn))
  intro c
  exact ⟨⟨c.1, by have := c.2; dsimp [cycleMap]; omega⟩,
    by apply Fin.ext; simp [cycleFCls, Nat.mod_eq_of_lt c.2]⟩

private lemma cycleMap_isClosed (n : ℕ) (hn : 0 < n) : (cycleMap n).IsClosed := by
  refine ⟨by dsimp [cycleMap]; omega, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx2 : x.1 < 4 * n := x.2
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
    · have h1 := cycleMap_t0_val n ((cycleMap n).t0 x)
      have h2 := cycleMap_t0_val n x
      omega
    · by_cases h : x.1 % 4 < 2
      · have h1 := cycleMap_t1_lt n x h
        have hge : ¬ ((cycleMap n).t1 x).1 % 4 < 2 := by omega
        have h2 := cycleMap_t1_ge n ((cycleMap n).t1 x) hge
        have hq : ((cycleMap n).t1 x).1 / 4 = (x.1 / 4 + n - 1) % n := by omega
        have hr : ((cycleMap n).t1 x).1 % 4 = x.1 % 4 + 2 := by omega
        rw [h2, hq, hr, mod_sub_add_cancel (by omega)]; omega
      · have h1 := cycleMap_t1_ge n x h
        have hlt : ((cycleMap n).t1 x).1 % 4 < 2 := by omega
        have h2 := cycleMap_t1_lt n ((cycleMap n).t1 x) hlt
        have hq : ((cycleMap n).t1 x).1 / 4 = (x.1 / 4 + 1) % n := by omega
        have hr : ((cycleMap n).t1 x).1 % 4 = x.1 % 4 - 2 := by omega
        rw [h2, hq, hr, mod_add_sub_cancel (by omega)]; omega
    · have h1 := cycleMap_t2_val n ((cycleMap n).t2 x)
      have h2 := cycleMap_t2_val n x
      split_ifs at h1 h2 <;> omega
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · intro h; have hv := congrArg Fin.val h; have ht := cycleMap_t0_val n x; omega
    · intro h; have hv := congrArg Fin.val h
      by_cases hlt : x.1 % 4 < 2
      · have ht := cycleMap_t1_lt n x hlt; omega
      · have ht := cycleMap_t1_ge n x hlt; omega
    · intro h; have hv := congrArg Fin.val h; have ht := cycleMap_t2_val n x
      split_ifs at ht <;> omega
  · intro x
    refine ⟨Fin.ext ?_, ?_⟩
    · have h1 := cycleMap_t0_val n ((cycleMap n).t2 x)
      have h2 := cycleMap_t2_val n x
      have h3 := cycleMap_t2_val n ((cycleMap n).t0 x)
      have h4 := cycleMap_t0_val n x
      split_ifs at h2 h3 <;> omega
    · intro h; have hv := congrArg Fin.val h
      have h1 := cycleMap_t0_val n x
      have h2 := cycleMap_t2_val n x
      split_ifs at h2 <;> omega
  · have hf_to_step : ∀ {a b : Fin (4 * n)},
        Relation.EqvGen (cycleMap n).fStep a b → Relation.EqvGen (cycleMap n).step a b := by
      intro a b h
      induction h with
      | rel _ _ hstep =>
        rcases hstep with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hstep0 : ∀ x : Fin (4 * n),
        Relation.EqvGen (cycleMap n).step x ⟨0, by dsimp [cycleMap]; omega⟩ := by
      intro x
      have hf' := hf_to_step (cycleFCls_join n hn x)
      have h2 : (cycleFCls n x).1 = 0 ∨ (cycleFCls n x).1 = 1 := by
        have := (cycleFCls n x).2; omega
      rcases h2 with h0 | h1
      · simpa [h0] using hf'
      · have h10 : (cycleMap n).step ⟨1, by dsimp [cycleMap]; omega⟩
            ⟨0, by dsimp [cycleMap]; omega⟩ := by
          right; right
          apply Fin.ext
          change (0 : ℕ) = ((cycleMap n).t2 (⟨1, by omega⟩ : Fin (4 * n))).1
          rw [cycleMap_t2_val]; simp
        exact Relation.EqvGen.trans _ _ _ (by simpa [h1] using hf')
          (Relation.EqvGen.rel _ _ h10)
    intro x y
    exact Relation.EqvGen.trans _ _ _ (hstep0 x) (Relation.EqvGen.symm _ _ (hstep0 y))

private lemma cycleMap_eulerChar (n : ℕ) (hn : 0 < n) : (cycleMap n).eulerChar = 2 := by
  unfold Map.eulerChar
  rw [cycleMap_card_v n hn, cycleMap_card_e n, cycleMap_card_f n hn]
  omega

private lemma cycleMap_isOrientable (n : ℕ) : (cycleMap n).IsOrientable := by
  refine ⟨fun x => x.1 % 4 == 1 || x.1 % 4 == 2, fun x => ⟨?_, ?_, ?_⟩⟩
  · have ht := cycleMap_t0_val n x
    have hr : x.1 % 4 = 0 ∨ x.1 % 4 = 1 ∨ x.1 % 4 = 2 ∨ x.1 % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;>
    · have ht4 : ((cycleMap n).t0 x).1 % 4 = (x.1 % 4 + 2) % 4 := by omega
      simp [ht4, hr]
  · by_cases h : x.1 % 4 < 2
    · have ht := cycleMap_t1_lt n x h
      have hr : x.1 % 4 = 0 ∨ x.1 % 4 = 1 := by omega
      rcases hr with hr | hr <;>
      · have ht4 : ((cycleMap n).t1 x).1 % 4 = x.1 % 4 + 2 := by omega
        simp [ht4, hr]
    · have ht := cycleMap_t1_ge n x h
      have hr : x.1 % 4 = 2 ∨ x.1 % 4 = 3 := by omega
      rcases hr with hr | hr <;>
      · have ht4 : ((cycleMap n).t1 x).1 % 4 = x.1 % 4 - 2 := by omega
        simp [ht4, hr]
  · have ht := cycleMap_t2_val n x
    have hr : x.1 % 4 = 0 ∨ x.1 % 4 = 1 ∨ x.1 % 4 = 2 ∨ x.1 % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;>
    · have ht4 : ((cycleMap n).t2 x).1 % 4 =
          if x.1 % 4 % 2 = 0 then x.1 % 4 + 1 else x.1 % 4 - 1 := by
        split_ifs at ht ⊢ <;> omega
      simp [ht4, hr]

private lemma cycleMap_faceStep_iterate (n : ℕ) (hn : 0 < n) (b : ℕ) (hb : b < 2) :
    ∀ j : ℕ, (cycleMap n).faceStep^[j] ⟨b, by dsimp [cycleMap]; omega⟩ =
      ⟨4 * (j % n) + b, by have : j % n < n := Nat.mod_lt _ hn; dsimp [cycleMap]; omega⟩ := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Fin.ext
    simp only [Map.faceStep]
    have ht0 : ((cycleMap n).t0 ⟨4 * (j % n) + b, by
        have := Nat.mod_lt j hn; dsimp [cycleMap]; omega⟩).1 = 4 * (j % n) + (b + 2) := by
      change ((cycleMap n).t0 (⟨4 * (j % n) + b, by have := Nat.mod_lt j hn; omega⟩ : Fin (4 * n))).1 = _
      rw [cycleMap_t0_val]; dsimp; omega
    have hge : ¬ ((cycleMap n).t0 ⟨4 * (j % n) + b, by
        have := Nat.mod_lt j hn; dsimp [cycleMap]; omega⟩).1 % 4 < 2 := by omega
    have ht1 := cycleMap_t1_ge n _ hge
    rw [ht1, ht0]
    have hq : (4 * (j % n) + (b + 2)) / 4 = j % n := by omega
    have hr : (4 * (j % n) + (b + 2)) % 4 = b + 2 := by omega
    rw [hq, hr, Nat.mod_add_mod]
    omega

private lemma cycleMap_faceLength (n : ℕ) (hn : 0 < n) (b : ℕ) (hb : b < 2) :
    (cycleMap n).faceLength ⟨b, by dsimp [cycleMap]; omega⟩ = n := by
  refine minimalPeriod_eq_of _ _ n hn ?_ ?_
  · apply Fin.ext
    have h := congrArg Fin.val (cycleMap_faceStep_iterate n hn b hb n)
    simpa [Nat.mod_self] using h
  · intro k hk hper
    have h := congrArg Fin.val ((cycleMap_faceStep_iterate n hn b hb k.1).symm.trans hper)
    dsimp at h
    rw [Nat.mod_eq_of_lt k.2] at h
    omega

/-! ## 2. Embedding a graph -/

/-- The triangle embeds in the sphere (`χ = 2`, orientable), using `cycleMap 3`. -/
example : triangle.EmbedsIn 2 True := by
  refine ⟨cycleMap 3, cycleMap_isClosed 3 (by omega), cycleMap_eulerChar 3 (by omega),
    ⟨fun _ => trivial, fun _ => cycleMap_isOrientable 3⟩, ?_⟩
  let φ : ℕ → Fin (4 * 3) := fun u => ⟨4 * (u % 3), by omega⟩
  let ψ : Fin triangle.m → Fin (4 * 3) :=
    fun j => ⟨4 * j.1, by have := j.2; simp [triangle, Graph.m] at this; omega⟩
  refine ⟨φ, ψ, ?_, ?_, ?_⟩
  · intro u hu v hv hsame
    have hsame' := (cycleMap_sameVertex_iff 3 (by omega) (φ u) (φ v)).mp hsame
    have hval := congrArg Fin.val hsame'
    simp only [cycleVCls, φ] at hval
    have hu3 : u < 3 := hu
    have hv3 : v < 3 := hv
    interval_cases u <;> interval_cases v <;> simp_all
  · intro i j hsame
    have hsame' := (cycleMap_sameEdge_iff 3 (ψ i) (ψ j)).mp hsame
    have hval := congrArg Fin.val hsame'
    simp only [cycleECls, ψ] at hval
    apply Fin.ext
    omega
  · intro ⟨j, hj⟩
    have hj3 : j < 3 := by simpa [triangle, Graph.m] using hj
    interval_cases j <;>
    · constructor
      · exact (cycleMap_sameVertex_iff 3 (by omega) _ _).mpr
          (Fin.ext (by simp [cycleVCls, φ, ψ, triangle, Graph.edge]))
      · exact (cycleMap_sameVertex_iff 3 (by omega) _ _).mpr
          (Fin.ext (by simp [cycleVCls, φ, ψ, triangle, Graph.edge, cycleMap_t0_val]))

/-- The graph with no vertices embeds in the projective plane (`χ = 1`, non-orientable). -/
example : (⟨0, []⟩ : Graph).EmbedsIn 1 False := by
  refine ⟨projectivePlane, projectivePlane_isClosed, projectivePlane_eulerChar,
    ⟨projectivePlane_not_orientable, False.elim⟩,
    fun _ => (0 : Fin 4), fun j => Fin.elim0 j, ?_, ?_, ?_⟩
  · intro u hu; simp at hu
  · intro i; exact Fin.elim0 i
  · intro j; exact Fin.elim0 j

/-! ## 3. Tree decompositions -/

/-- Any simple graph on at most `2` vertices is acyclic. -/
private lemma isAcyclic_of_card_le_two {V : Type*} [Fintype V] (hcard : Fintype.card V ≤ 2)
    (G : SimpleGraph V) : G.IsAcyclic := by
  intro v c hc
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hle : c.support.tail.length ≤ Fintype.card V := hnodup.length_le_card
  have hlen : c.support.tail.length = c.length := by
    simp [SimpleGraph.Walk.length_support]
  omega

/-- The empty graph (no vertices, no edges). -/
def emptyGraph : Graph := ⟨0, []⟩

/-- The tree decomposition with a single empty bag and no tree edges. -/
def oneBagTD : TreeDecomp := ⟨[[]], []⟩

/-- The single-empty-bag decomposition is a valid tree decomposition of the empty graph. -/
private lemma oneBagTD_isTreeDecomposition : oneBagTD.IsTreeDecomposition emptyGraph := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [oneBagTD]
  · simp [oneBagTD]
  · have : Nonempty (Fin oneBagTD.k) := ⟨⟨0, by decide⟩⟩
    refine ⟨⟨fun u v => ?_⟩, isAcyclic_of_card_le_two (by decide) _⟩
    have huv : u = v := Fin.ext (by have := u.2; have := v.2; simp [oneBagTD, TreeDecomp.k] at *; omega)
    rw [huv]
  · intro _; rfl
  · intro t v hv
    fin_cases t
    simp [oneBagTD, TreeDecomp.bag] at hv
  · intro v hv; simp [emptyGraph] at hv
  · intro e he; simp [emptyGraph] at he
  · intro v hv; simp [emptyGraph] at hv

/-- The empty graph has the tree decomposition with one empty bag. -/
example : oneBagTD.IsTreeDecomposition emptyGraph := oneBagTD_isTreeDecomposition

/-- The empty graph has no tree decomposition with two bags. -/
example (D : TreeDecomp) (hk : D.k = 2) : ¬ D.IsTreeDecomposition emptyGraph := by
  intro h
  have h1 : D.k = 1 := h.2.2.2.1 rfl
  omega

/-- The path on three vertices `0 - 1 - 2`. -/
def path3 : Graph := ⟨3, [(0, 1), (1, 2)]⟩

/-- A tree decomposition of `path3` with two bags `{0, 1}` and `{1, 2}` joined by one edge. -/
def path3TD : TreeDecomp := ⟨[[0, 1], [1, 2]], [(0, 1)]⟩

/-- `path3TD` is a valid tree decomposition of the 3-vertex path `path3`. -/
example : path3TD.IsTreeDecomposition path3 := by
  have h01 : path3TD.tree.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    refine ⟨by decide, (0, 1), by simp [path3TD], Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨by decide, by decide, ?_, by simp [path3], ?_, ?_, ?_, ?_⟩
  · have : Nonempty (Fin path3TD.k) := ⟨⟨0, by decide⟩⟩
    refine ⟨⟨fun u v => ?_⟩, isAcyclic_of_card_le_two (by decide) _⟩
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  · intro t v hv
    fin_cases t <;> simp [path3TD, TreeDecomp.bag] at hv <;> rcases hv with rfl | rfl <;> decide
  · intro v hv
    simp only [path3] at hv
    interval_cases v
    · exact ⟨⟨0, by decide⟩, by simp [path3TD, TreeDecomp.bag]⟩
    · exact ⟨⟨0, by decide⟩, by simp [path3TD, TreeDecomp.bag]⟩
    · exact ⟨⟨1, by decide⟩, by simp [path3TD, TreeDecomp.bag]⟩
  · intro e he
    simp only [path3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨⟨0, by decide⟩, by simp [path3TD, TreeDecomp.bag]⟩
    · exact ⟨⟨1, by decide⟩, by simp [path3TD, TreeDecomp.bag]⟩
  · intro v hv
    simp only [path3] at hv
    interval_cases v
    · have : Nonempty {t : Fin path3TD.k | 0 ∈ path3TD.bag t} :=
        ⟨⟨⟨0, by decide⟩, by decide⟩⟩
      refine ⟨fun a b => ?_⟩
      have h0 : ∀ x : {t : Fin path3TD.k | 0 ∈ path3TD.bag t}, x.1.1 = 0 := fun ⟨⟨t, ht⟩, hmem⟩ => by
        have ht2 : t < 2 := ht
        interval_cases t
        · rfl
        · change 0 ∈ path3TD.bag 1 at hmem
          simp [path3TD, TreeDecomp.bag] at hmem
      rw [Subtype.ext (Fin.ext ((h0 a).trans (h0 b).symm))]
    · have : Nonempty {t : Fin path3TD.k | 1 ∈ path3TD.bag t} :=
        ⟨⟨⟨0, by decide⟩, by decide⟩⟩
      refine ⟨fun a b => ?_⟩
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      fin_cases a <;> fin_cases b
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h01
      · exact SimpleGraph.Adj.reachable h01.symm
      · exact SimpleGraph.Reachable.refl _
    · have : Nonempty {t : Fin path3TD.k | 2 ∈ path3TD.bag t} :=
        ⟨⟨⟨1, by decide⟩, by decide⟩⟩
      refine ⟨fun a b => ?_⟩
      have h1 : ∀ x : {t : Fin path3TD.k | 2 ∈ path3TD.bag t}, x.1.1 = 1 := fun ⟨⟨t, ht⟩, hmem⟩ => by
        have ht2 : t < 2 := ht
        interval_cases t
        · change 2 ∈ path3TD.bag 0 at hmem
          simp [path3TD, TreeDecomp.bag] at hmem
        · rfl
      rw [Subtype.ext (Fin.ext ((h1 a).trans (h1 b).symm))]

/-- `path3TD` has adhesion at most `1` (the single adhesion set is `{1}`). -/
example : path3TD.AdhesionAtMost 1 := by
  intro s t hadj
  fin_cases s <;> fin_cases t
  · exact absurd rfl hadj.1
  · decide
  · decide
  · exact absurd rfl hadj.1

/-- In the torso of bag `0` (`{0, 1}`) of `path3TD`, vertices `0` and `1` are adjacent. -/
example : (path3TD.torso path3 ⟨0, by decide⟩).Adj 0 1 := by
  refine ⟨by decide, by simp [path3TD, TreeDecomp.bag], by simp [path3TD, TreeDecomp.bag],
    Or.inl ⟨by decide, (0, 1), by simp [path3], Or.inl ⟨rfl, rfl⟩⟩⟩

/-- In the torso of bag `0` (`{0, 1}`) of `path3TD`, vertices `0` and `2` are not adjacent. -/
example : ¬ (path3TD.torso path3 ⟨0, by decide⟩).Adj 0 2 := by
  intro h
  have h2 : 2 ∈ path3TD.bag 0 := h.2.2.1
  simp [path3TD, TreeDecomp.bag] at h2

/-! ## 4. Minor models -/

/-- A singleton set `{a}` is connected in any graph `G`. -/
private lemma isConnectedSet_singleton (G : Graph) (a : ℕ) :
    G.IsConnectedSet {v | v ∈ [a]} := by
  have : Nonempty {v : ℕ | v ∈ [a]} := ⟨⟨a, by simp⟩⟩
  refine ⟨fun u v => ?_⟩
  have hu : u.1 = a := by simpa using u.2
  have hv : v.1 = a := by simpa using v.2
  rw [Subtype.ext (hu.trans hv.symm)]

/-- A pair `{a, b}` joined by an edge of `G` is connected in `G`. -/
private lemma isConnectedSet_pair (G : Graph) (a b : ℕ) (hab : G.adj.Adj a b) :
    G.IsConnectedSet {v | v ∈ [a, b]} := by
  have : Nonempty {v : ℕ | v ∈ [a, b]} := ⟨⟨a, by simp⟩⟩
  refine ⟨fun u v => ?_⟩
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable hab
  · exact SimpleGraph.Adj.reachable hab.symm
  · exact SimpleGraph.Reachable.refl _

/-- The 4-cycle on `0, 1, 2, 3`. -/
def cycle4 : Graph := ⟨4, [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

/-- A triangle minor model in the 4-cycle obtained by contracting the edge `(2, 3)`. -/
def triangleInCycle4 : MinorModel := ⟨[[0], [1], [2, 3]], [0, 1, 3]⟩

/-- `triangleInCycle4` is a valid triangle minor model in `cycle4`. -/
private lemma triangleInCycle4_isModel : triangleInCycle4.IsModel triangle cycle4 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    simp only [triangle] at hx
    interval_cases x <;> simp [triangleInCycle4, MinorModel.branchSet, cycle4] at hv ⊢ <;> omega
  · intro x hx
    simp only [triangle] at hx
    interval_cases x
    · exact isConnectedSet_singleton cycle4 0
    · exact isConnectedSet_singleton cycle4 1
    · exact isConnectedSet_pair cycle4 2 3 ⟨by decide, (2, 3), by simp [cycle4], Or.inl ⟨rfl, rfl⟩⟩
  · intro x hx y hy hxy
    simp only [triangle] at hx hy
    rw [Set.disjoint_left]
    intro v hvx hvy
    interval_cases x <;> interval_cases y <;>
      simp [triangleInCycle4, MinorModel.branchSet] at hvx hvy hxy <;> omega
  · intro ⟨j, hj⟩
    have hj3 : j < 3 := by simpa [triangle, Graph.m] using hj
    interval_cases j
    · exact ⟨by simp [triangleInCycle4, cycle4, Graph.m],
        0, by simp [triangle, Graph.edge, triangleInCycle4, MinorModel.branchSet],
        1, by simp [triangle, Graph.edge, triangleInCycle4, MinorModel.branchSet],
        Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by simp [triangleInCycle4, cycle4, Graph.m],
        1, by simp [triangle, Graph.edge, triangleInCycle4, MinorModel.branchSet],
        2, by simp [triangle, Graph.edge, triangleInCycle4, MinorModel.branchSet],
        Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by simp [triangleInCycle4, cycle4, Graph.m],
        3, by simp [triangle, Graph.edge, triangleInCycle4, MinorModel.branchSet],
        0, by simp [triangle, Graph.edge, triangleInCycle4, MinorModel.branchSet],
        Or.inl ⟨rfl, rfl⟩⟩

/-- `triangleInCycle4` is a valid triangle minor model in `cycle4`. -/
example : triangleInCycle4.IsModel triangle cycle4 := triangleInCycle4_isModel

/-- The triangle is a minor of the 4-cycle (by contracting one edge). -/
example : triangle.HasMinor cycle4 := ⟨triangleInCycle4, triangleInCycle4_isModel⟩

/-- The triangle is not a minor of the 3-vertex path `path3`: the three disjoint nonempty branch
sets must be singletons `{0}`, `{1}`, `{2}`, forcing an edge between `0` and `2`. -/
example : ¬ triangle.HasMinor path3 := by
  rintro ⟨M, _, _, hbound, hconn, hdisj, hedges⟩
  have hne0 : (M.branchSet 0).Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := (hconn 0 (by decide)).nonempty; exact ⟨v, hv⟩
  have hne1 : (M.branchSet 1).Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := (hconn 1 (by decide)).nonempty; exact ⟨v, hv⟩
  have hne2 : (M.branchSet 2).Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := (hconn 2 (by decide)).nonempty; exact ⟨v, hv⟩
  obtain ⟨a0, ha0⟩ := hne0
  obtain ⟨a1, ha1⟩ := hne1
  obtain ⟨a2, ha2⟩ := hne2
  have hb0 : a0 < 3 := hbound 0 (by decide) a0 ha0
  have hb1 : a1 < 3 := hbound 1 (by decide) a1 ha1
  have hb2 : a2 < 3 := hbound 2 (by decide) a2 ha2
  have h01 : a0 ≠ a1 := fun h => Set.disjoint_left.mp (hdisj 0 (by decide) 1 (by decide) (by decide)) ha0 (h ▸ ha1)
  have h02 : a0 ≠ a2 := fun h => Set.disjoint_left.mp (hdisj 0 (by decide) 2 (by decide) (by decide)) ha0 (h ▸ ha2)
  have h12 : a1 ≠ a2 := fun h => Set.disjoint_left.mp (hdisj 1 (by decide) 2 (by decide) (by decide)) ha1 (h ▸ ha2)
  have hsing0 : ∀ v ∈ M.branchSet 0, v = a0 := fun v hv => by
    have hv3 : v < 3 := hbound 0 (by decide) v hv
    have hv1 : v ≠ a1 := fun h => Set.disjoint_left.mp (hdisj 0 (by decide) 1 (by decide) (by decide)) hv (h ▸ ha1)
    have hv2 : v ≠ a2 := fun h => Set.disjoint_left.mp (hdisj 0 (by decide) 2 (by decide) (by decide)) hv (h ▸ ha2)
    omega
  have hsing1 : ∀ v ∈ M.branchSet 1, v = a1 := fun v hv => by
    have hv3 : v < 3 := hbound 1 (by decide) v hv
    have hv0 : v ≠ a0 := fun h => Set.disjoint_left.mp (hdisj 1 (by decide) 0 (by decide) (by decide)) hv (h ▸ ha0)
    have hv2 : v ≠ a2 := fun h => Set.disjoint_left.mp (hdisj 1 (by decide) 2 (by decide) (by decide)) hv (h ▸ ha2)
    omega
  have hsing2 : ∀ v ∈ M.branchSet 2, v = a2 := fun v hv => by
    have hv3 : v < 3 := hbound 2 (by decide) v hv
    have hv0 : v ≠ a0 := fun h => Set.disjoint_left.mp (hdisj 2 (by decide) 0 (by decide) (by decide)) hv (h ▸ ha0)
    have hv1 : v ≠ a1 := fun h => Set.disjoint_left.mp (hdisj 2 (by decide) 1 (by decide) (by decide)) hv (h ▸ ha1)
    omega
  have hadj : ∀ (j : Fin triangle.m), ∃ e ∈ path3.edges,
      Joins e (match (triangle.edge j).1 with | 0 => a0 | 1 => a1 | _ => a2)
              (match (triangle.edge j).2 with | 0 => a0 | 1 => a1 | _ => a2) := by
    intro j
    obtain ⟨hj, u, hu, v, hv, hjoin⟩ := hedges j
    refine ⟨path3.edge ⟨M.edge.getD j 0, hj⟩, List.getElem_mem hj, ?_⟩
    fin_cases j
    · simp only [triangle, Graph.edge] at hu hv ⊢
      rw [hsing0 u hu, hsing1 v hv] at hjoin; exact hjoin
    · simp only [triangle, Graph.edge] at hu hv ⊢
      rw [hsing1 u hu, hsing2 v hv] at hjoin; exact hjoin
    · simp only [triangle, Graph.edge] at hu hv ⊢
      rw [hsing2 u hu, hsing0 v hv] at hjoin; exact hjoin
  have he01 : ∃ e ∈ path3.edges, Joins e a0 a1 := by simpa [triangle, Graph.edge] using hadj ⟨0, by decide⟩
  have he12 : ∃ e ∈ path3.edges, Joins e a1 a2 := by simpa [triangle, Graph.edge] using hadj ⟨1, by decide⟩
  have he20 : ∃ e ∈ path3.edges, Joins e a2 a0 := by simpa [triangle, Graph.edge] using hadj ⟨2, by decide⟩
  have hno02 : ¬ ∃ e ∈ path3.edges, Joins e 0 2 := by unfold path3 Joins; decide
  have hpair : (a0 = 0 ∧ a1 = 2) ∨ (a0 = 2 ∧ a1 = 0) ∨
      (a1 = 0 ∧ a2 = 2) ∨ (a1 = 2 ∧ a2 = 0) ∨
      (a2 = 0 ∧ a0 = 2) ∨ (a2 = 2 ∧ a0 = 0) := by omega
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hno02 he01
  · exact hno02 (let ⟨e, he, hj⟩ := he01; ⟨e, he, hj.symm⟩)
  · exact hno02 he12
  · exact hno02 (let ⟨e, he, hj⟩ := he12; ⟨e, he, hj.symm⟩)
  · exact hno02 he20
  · exact hno02 (let ⟨e, he, hj⟩ := he20; ⟨e, he, hj.symm⟩)

/-! ## 5. Almost embeddings -/

/-- The complete graph `K_4` on vertices `0, 1, 2, 3`. -/
def k4Graph : Graph := ⟨4, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]⟩

/-- A sphere base map (`cycleMap 2`, 8 flags) whose two vertices carry labels `0` and `1` and whose
first edge (flags `0, 1, 2, 3`) is real while its second edge (flags `4, 5, 6, 7`) is not. -/
def aeBaseMap : BaseMap where
  toMap := cycleMap 2
  lab x := some (cycleVCls 2 (by omega) x).1
  real x := decide (x.1 < 4)

/-- A vortex with two society vertices `[0, 1]`, internal vertex `2`, edges `(0, 2)` and `(1, 2)`,
and path decomposition bags `[0, 2]` and `[1, 2]`, placed in face `0` of `aeBaseMap`. -/
def aeVortex : Vortex where
  sites := [0, 1]
  verts := [0, 1, 2]
  edges := [(0, 2), (1, 2)]
  bags := [[0, 2], [1, 2]]
  face := 0

/-- An almost embedding of `K_4`: apex set `{3}`, base edge `(0, 1)` drawn on the sphere, and one
vortex `aeVortex` with two society vertices `[0, 1]` whose disk lies in face `0`. -/
def aeExample : AlmostEmbedding where
  apex := [3]
  map := aeBaseMap
  vortices := [aeVortex]

private lemma aeBaseMap_isNode_iff (v : ℕ) : aeBaseMap.IsNode v ↔ v = 0 ∨ v = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    simp only [aeBaseMap, Option.some.injEq] at hx
    have hlt := (cycleVCls 2 (by omega) x).2
    omega
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by decide⟩, by simp [aeBaseMap, cycleVCls]⟩
    · exact ⟨⟨4, by decide⟩, by simp [aeBaseMap, cycleVCls]⟩

private lemma aeBaseMap_baseAdj_iff (u v : ℕ) :
    aeBaseMap.BaseAdj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  constructor
  · rintro ⟨⟨x, hx⟩, hreal, hu, hv⟩
    have hx4 : x < 4 := by simpa [aeBaseMap] using hreal
    interval_cases x <;>
      simp [aeBaseMap, cycleVCls, cycleMap] at hu hv <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨0, by decide⟩, by simp [aeBaseMap],
        by simp [aeBaseMap, cycleVCls], by simp [aeBaseMap, cycleVCls, cycleMap]⟩
    · exact ⟨⟨2, by decide⟩, by simp [aeBaseMap],
        by simp [aeBaseMap, cycleVCls], by simp [aeBaseMap, cycleVCls, cycleMap]⟩

/-- `aeExample` is a valid almost embedding of `K_4` with one apex, a sphere base and one vortex
with two society vertices whose disk lies in its own face. -/
example : aeExample.IsAlmostEmbedding k4Graph.adj {0, 1, 2, 3} := by
  have hk4 : ∀ u v : ℕ, u < 4 → v < 4 → u ≠ v → k4Graph.adj.Adj u v := by
    intro u v hu hv hne
    refine ⟨hne, ?_⟩
    interval_cases u <;> interval_cases v <;>
      first | exact absurd rfl hne | (unfold k4Graph Joins; decide)
  dsimp only [AlmostEmbedding.IsAlmostEmbedding, aeExample]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `aeBaseMap.IsValid`
    refine ⟨⟨cycleMap_isClosed 2 (by omega), ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x
      have h := cycleVCls_inv 2 (by omega) x
      exact ⟨by simp [aeBaseMap, h.1], by simp [aeBaseMap, h.2]⟩
    · intro x y v hx hy
      simp only [aeBaseMap, Option.some.injEq] at hx hy
      exact (cycleMap_sameVertex_iff 2 (by omega) x y).mpr (Fin.ext (hx.trans hy.symm))
    · intro x
      have h0 := congrArg Fin.val (cycleECls_inv 2 x).1
      have h2 := congrArg Fin.val (cycleECls_inv 2 x).2
      simp only [cycleECls] at h0 h2
      simp only [aeBaseMap, decide_eq_decide]
      omega
    · intro ⟨x, hx⟩ hreal
      have hx4 : x < 4 := by simpa [aeBaseMap] using hreal
      interval_cases x <;> simp [aeBaseMap, cycleVCls, cycleMap]
    · intro x y hx hy _
      have hx4 : x.1 < 4 := by simpa [aeBaseMap] using hx
      have hy4 : y.1 < 4 := by simpa [aeBaseMap] using hy
      exact (cycleMap_sameEdge_iff 2 x y).mpr (Fin.ext (by simp [cycleECls]; omega))
  · -- `∀ a ∈ apex, a ∈ V`
    intro a ha; simp at ha; subst ha; simp
  · -- `∀ v, IsNode v → v ∈ V ∧ v ∉ apex`
    intro v hv
    rw [aeBaseMap_isNode_iff] at hv
    rcases hv with rfl | rfl <;> simp
  · -- `BaseAdj u v → J.Adj u v`
    intro u v huv
    rw [aeBaseMap_baseAdj_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hk4 0 1 (by omega) (by omega) (by omega)
    · exact hk4 1 0 (by omega) (by omega) (by omega)
  · -- Vortex subgraph conditions
    intro W hW
    simp only [List.mem_singleton] at hW; subst hW
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [aeVortex, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> simp
    · intro e he
      simp only [aeVortex, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by simp [aeVortex], by simp [aeVortex], hk4 0 2 (by omega) (by omega) (by omega)⟩
      · exact ⟨by simp [aeVortex], by simp [aeVortex], hk4 1 2 (by omega) (by omega) (by omega)⟩
  · -- Vertex coverage of `J - A`
    intro v hv hapex
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [List.mem_singleton] at hapex
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl ((aeBaseMap_isNode_iff 0).mpr (Or.inl rfl))
    · exact Or.inl ((aeBaseMap_isNode_iff 1).mpr (Or.inr rfl))
    · exact Or.inr ⟨aeVortex, by simp, by simp [aeVortex]⟩
    · exact absurd rfl hapex
  · -- Edge coverage of `J - A`
    intro u v huv hu hv
    rcases huv with ⟨hne, e, he, hjoin⟩
    simp only [List.mem_singleton] at hu hv
    simp only [k4Graph, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ((aeBaseMap_baseAdj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl ((aeBaseMap_baseAdj_iff 1 0).mpr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr ⟨aeVortex, by simp, (0, 2), by simp [aeVortex], Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨aeVortex, by simp, (0, 2), by simp [aeVortex], Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨aeVortex, by simp, (1, 2), by simp [aeVortex], Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨aeVortex, by simp, (1, 2), by simp [aeVortex], Or.inr ⟨rfl, rfl⟩⟩
    all_goals contradiction
  · -- Pairwise disjoint vortices (vacuous: only one vortex)
    intro i j hij
    exact absurd (Fin.ext (by have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2; omega)) hij
  · -- Vortex vertices are distinct and equal `V(J_0) ∩ V(J_i)`
    intro W hW
    simp only [List.mem_singleton] at hW; subst hW
    refine ⟨by decide, fun v => ?_⟩
    rw [aeBaseMap_isNode_iff]
    simp only [aeVortex, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · -- Path decomposition of the vortex
    intro W hW
    simp only [List.mem_singleton] at hW; subst hW
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨j, hj⟩
      have hj2 : j < 2 := by simpa [aeVortex] using hj
      interval_cases j <;> simp [aeVortex]
    · intro b hb v hv
      simp only [aeVortex, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
        rcases hv with rfl | rfl <;> simp [aeVortex]
    · intro v hv
      simp only [aeVortex, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨[0, 2], by simp [aeVortex], by simp⟩
      · exact ⟨[1, 2], by simp [aeVortex], by simp⟩
      · exact ⟨[0, 2], by simp [aeVortex], by simp⟩
    · intro e he
      simp only [aeVortex, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨[0, 2], by simp [aeVortex], by simp, by simp⟩
      · exact ⟨[1, 2], by simp [aeVortex], by simp, by simp⟩
    · intro v i j l hij hjl hvi hvl
      have hl : l < 2 := by
        by_contra hge
        have hlen : ([[0, 2], [1, 2]] : List (List ℕ)).length ≤ l := by simp; omega
        simp only [aeVortex, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen,
          Option.getD_none, List.not_mem_nil] at hvl
      have : j = i ∨ j = l := by omega
      rcases this with rfl | rfl <;> assumption
  · -- Vortex vertices appear around its face `0`
    intro W hW
    simp only [List.mem_singleton] at hW; subst hW
    refine ⟨by decide, ⟨0, by decide⟩, rfl, fun i => i.1, fun _ _ h => h, ?_, ?_⟩
    · intro i
      have hlen : aeBaseMap.toMap.faceLength ⟨0, by decide⟩ = 2 :=
        cycleMap_faceLength 2 (by omega) 0 (by omega)
      rw [hlen]
      simpa [aeVortex] using i.2
    · intro ⟨i, hi⟩
      have hi2 : i < 2 := by simpa [aeVortex] using hi
      have hiter := cycleMap_faceStep_iterate 2 (by omega) 0 (by omega) i
      change aeBaseMap.lab ((cycleMap 2).faceStep^[i] ⟨0, by decide⟩) = some aeVortex.sites[i]
      rw [hiter]
      interval_cases i <;> simp [aeBaseMap, aeVortex, cycleVCls]
  · -- Distinct vortices use distinct faces (vacuous: only one vortex)
    intro i j hij
    exact absurd (Fin.ext (by have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2; omega)) hij

/-- `aeExample` satisfies `BoundedBy 2` (1 apex, Euler genus 0, 1 vortex, bag size 2). -/
example : aeExample.BoundedBy 2 := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · have hχ : aeBaseMap.toMap.eulerChar = 2 := cycleMap_eulerChar 2 (by omega)
    change 2 - aeBaseMap.toMap.eulerChar ≤ (2 : ℕ)
    rw [hχ]; norm_num
  · intro W hW b hb
    simp only [aeExample, List.mem_singleton] at hW; subst hW
    simp only [aeVortex, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide

/-! ## 6. Answers of the decomposition -/

/-- The graph with a single vertex `0` and no edges (`K_1`). -/
def singleVertex : Graph := ⟨1, []⟩

/-- The decomposition of the empty graph with one empty bag and no almost embedding. -/
def oneBagDecomp : Decomposition := ⟨oneBagTD, [none]⟩

/-- The empty graph has no `K_1`-minor: a branch set must be nonempty and contained in `∅`. -/
private lemma not_hasMinor_singleVertex_emptyGraph : ¬ singleVertex.HasMinor emptyGraph := by
  rintro ⟨M, _, _, hbound, hconn, _, _⟩
  obtain ⟨⟨v, hv⟩⟩ := (hconn 0 (by decide)).nonempty
  have hlt := hbound 0 (by decide) v hv
  simp [emptyGraph] at hlt

/-- For `H = K_1` and `G` the empty graph, `1 :: oneBagDecomp.encode` is a valid decomposition
answer (exercising the second branch of `IsDecompositionAnswer`). -/
example : IsDecompositionAnswer singleVertex emptyGraph 0 (1 :: oneBagDecomp.encode) := by
  refine Or.inr ⟨not_hasMinor_singleVertex_emptyGraph, oneBagDecomp, ?_, rfl⟩
  refine ⟨oneBagTD_isTreeDecomposition, ?_, rfl, ?_⟩
  · intro s t hadj
    exfalso
    rcases hadj with ⟨_, e, he, _⟩
    simp [oneBagDecomp, oneBagTD] at he
  · intro t
    have ht : t.1 = 0 := by have := t.2; simp [oneBagDecomp, oneBagTD, TreeDecomp.k] at this; omega
    simp [oneBagDecomp, oneBagTD, TreeDecomp.bag, ht]

/-- The graph with a single edge `(0, 1)` on two vertices (`K_2`). -/
def singleEdge : Graph := ⟨2, [(0, 1)]⟩

/-- A `K_2`-minor model in the triangle using vertices `{0}` and `{1}` and edge `0`. -/
def edgeInTriangle : MinorModel := ⟨[[0], [1]], [0]⟩

/-- For `H = K_2` and `G` the triangle, `0 :: edgeInTriangle.encode` is a valid minor-model answer
(exercising the first branch of `IsDecompositionAnswer`). -/
example : IsDecompositionAnswer singleEdge triangle 0 (0 :: edgeInTriangle.encode) := by
  refine Or.inl ⟨edgeInTriangle, ?_, rfl⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    simp only [singleEdge] at hx
    interval_cases x <;> simp [edgeInTriangle, MinorModel.branchSet, triangle] at hv ⊢ <;> omega
  · intro x hx
    simp only [singleEdge] at hx
    interval_cases x
    · exact isConnectedSet_singleton triangle 0
    · exact isConnectedSet_singleton triangle 1
  · intro x hx y hy hxy
    simp only [singleEdge] at hx hy
    rw [Set.disjoint_left]
    intro v hvx hvy
    interval_cases x <;> interval_cases y <;>
      simp [edgeInTriangle, MinorModel.branchSet] at hvx hvy hxy <;> omega
  · intro ⟨j, hj⟩
    have hj1 : j < 1 := by simpa [singleEdge, Graph.m] using hj
    interval_cases j
    exact ⟨by simp [edgeInTriangle, triangle, Graph.m],
      0, by simp [singleEdge, Graph.edge, edgeInTriangle, MinorModel.branchSet],
      1, by simp [singleEdge, Graph.edge, edgeInTriangle, MinorModel.branchSet], Or.inl ⟨rfl, rfl⟩⟩

/-! ## 7. Societies and crooked transactions

On the society vertices `0, 1, 2, 3` in this cyclic order, the paths `0 - 2` and `1 - 3` cross, and
the transaction they form is crooked. The paths `0 - 3` and `1 - 2` do not cross, and their
transaction is not crooked: the ends `3` and `0` are consecutive around the order. -/

/-- The paths `0 - 2` (edge 0) and `1 - 3` (edge 1). -/
def crossing : Transaction := ⟨[⟨[0, 2], [0]⟩, ⟨[1, 3], [1]⟩]⟩

/-- The paths `0 - 3` (edge 0) and `1 - 2` (edge 1). -/
def nested : Transaction := ⟨[⟨[0, 3], [0]⟩, ⟨[1, 2], [1]⟩]⟩

/-- The crossing paths `0 - 2` and `1 - 3` form a crooked transaction on `[0, 1, 2, 3]`. -/
private lemma crossing_isCrooked : crossing.IsCrooked [0, 1, 2, 3] := by
  unfold Transaction.IsCrooked ConsecutiveIn CyclicBetween
  decide

/-- The crossing paths `0 - 2` and `1 - 3` form a crooked transaction on `[0, 1, 2, 3]`. -/
example : crossing.IsCrooked [0, 1, 2, 3] := crossing_isCrooked

/-- The nested paths `0 - 3` and `1 - 2` do not form a crooked transaction on `[0, 1, 2, 3]`. -/
example : ¬ nested.IsCrooked [0, 1, 2, 3] := by
  unfold Transaction.IsCrooked ConsecutiveIn CyclicBetween
  decide

/-- A cyclic segment of `Ω` starting at index `i` of length `len`. -/
private def seg (Ω : List ℕ) (i len : ℕ) : Set ℕ :=
  {v | ∃ j < len, Ω.getD ((i + j) % Ω.length) 0 = v}

/-- The society on the four vertices `[0, 1, 2, 3]` with two crossing edges `(0, 2)` and
`(1, 3)`. -/
def crossingSociety : Society := ⟨⟨4, [(0, 2), (1, 3)]⟩, [0, 1, 2, 3]⟩

/-- `crossingSociety` is a valid society. -/
example : crossingSociety.IsValid := by
  unfold Society.IsValid Graph.IsValid
  decide

/-- `crossing` is a crooked transaction of order `2` in `crossingSociety`, with the two segments
`{0, 1}` and `{2, 3}`. -/
example : crossing.IsTransaction crossingSociety ∧ crossing.IsCrooked crossingSociety.sites ∧
    crossing.paths.length = 2 := by
  refine ⟨⟨?_, ?_, seg [0, 1, 2, 3] 0 2, seg [0, 1, 2, 3] 2 2,
      ⟨0, 2, by decide, rfl⟩, ⟨2, 2, by decide, rfl⟩, ?_, ?_⟩,
    crossing_isCrooked, rfl⟩
  · intro P hP
    simp only [crossing, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · refine ⟨⟨by decide, by decide, rfl, ?_, ?_⟩, by simp [Path.inner]⟩
      · intro v hv; simp at hv; rcases hv with rfl | rfl <;> decide
      · intro ⟨i, hi⟩
        have hi1 : i < 1 := by simpa using hi
        interval_cases i
        exact ⟨by simp [crossingSociety, Graph.m], by simp [crossingSociety, Graph.m],
          Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨⟨by decide, by decide, rfl, ?_, ?_⟩, by simp [Path.inner]⟩
      · intro v hv; simp at hv; rcases hv with rfl | rfl <;> decide
      · intro ⟨i, hi⟩
        have hi1 : i < 1 := by simpa using hi
        interval_cases i
        exact ⟨by simp [crossingSociety, Graph.m], by simp [crossingSociety, Graph.m],
          Or.inl ⟨rfl, rfl⟩⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
    have hi2 : i < 2 := by simpa [crossing] using hi
    have hj2 : j < 2 := by simpa [crossing] using hj
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    interval_cases i <;> interval_cases j <;> simp [crossing] at hne hvi hvj <;> omega
  · rw [Set.disjoint_left]
    rintro v ⟨j1, hj1, rfl⟩ ⟨j2, hj2, h2⟩
    interval_cases j1 <;> interval_cases j2 <;> simp at h2
  · intro P hP
    simp only [crossing, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact Or.inl ⟨⟨0, by decide, rfl⟩, ⟨0, by decide, rfl⟩⟩
    · exact Or.inl ⟨⟨1, by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩

/-- A society on the eight vertices `[0, 1, 2, 3, 4, 5, 6, 7]` with four pairwise crossing
antipodal edges `(0, 4), (1, 5), (2, 6), (3, 7)`. -/
def crooked4Society : Society :=
  ⟨⟨8, [(0, 4), (1, 5), (2, 6), (3, 7)]⟩, [0, 1, 2, 3, 4, 5, 6, 7]⟩

/-- The four antipodal single-edge paths in `crooked4Society`. -/
def crooked4 : Transaction :=
  ⟨[⟨[0, 4], [0]⟩, ⟨[1, 5], [1]⟩, ⟨[2, 6], [2]⟩, ⟨[3, 7], [3]⟩]⟩

/-- `crooked4Society` is a valid society. -/
example : crooked4Society.IsValid := by
  unfold Society.IsValid Graph.IsValid
  decide

/-- `crooked4` is a valid transaction in `crooked4Society` between the segments `{0, 1, 2, 3}` and
`{4, 5, 6, 7}`. -/
private lemma crooked4_isTransaction : crooked4.IsTransaction crooked4Society := by
  refine ⟨?_, ?_, seg [0, 1, 2, 3, 4, 5, 6, 7] 0 4, seg [0, 1, 2, 3, 4, 5, 6, 7] 4 4,
    ⟨0, 4, by decide, rfl⟩, ⟨4, 4, by decide, rfl⟩, ?_, ?_⟩
  · intro P hP
    simp only [crooked4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl <;>
    · refine ⟨⟨by decide, by decide, rfl, ?_, ?_⟩, by simp [Path.inner]⟩
      · intro v hv; simp at hv; rcases hv with rfl | rfl <;> decide
      · intro ⟨i, hi⟩
        have hi1 : i < 1 := by simpa using hi
        interval_cases i
        exact ⟨by simp [crooked4Society, Graph.m], by simp [crooked4Society, Graph.m],
          Or.inl ⟨rfl, rfl⟩⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
    have hi4 : i < 4 := by simpa [crooked4] using hi
    have hj4 : j < 4 := by simpa [crooked4] using hj
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    interval_cases i <;> interval_cases j <;> simp [crooked4] at hne hvi hvj <;> omega
  · rw [Set.disjoint_left]
    rintro v ⟨j1, hj1, rfl⟩ ⟨j2, hj2, h2⟩
    interval_cases j1 <;> interval_cases j2 <;> simp at h2
  · intro P hP
    simp only [crooked4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨⟨0, by decide, rfl⟩, ⟨0, by decide, rfl⟩⟩
    · exact Or.inl ⟨⟨1, by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩
    · exact Or.inl ⟨⟨2, by decide, rfl⟩, ⟨2, by decide, rfl⟩⟩
    · exact Or.inl ⟨⟨3, by decide, rfl⟩, ⟨3, by decide, rfl⟩⟩

/-- `crooked4` is crooked on `[0, 1, 2, 3, 4, 5, 6, 7]`. -/
private lemma crooked4_isCrooked : crooked4.IsCrooked crooked4Society.sites := by
  unfold Transaction.IsCrooked ConsecutiveIn CyclicBetween
  decide

/-- `crooked4` is a crooked transaction of order `4` in `crooked4Society`. -/
example : crooked4.IsTransaction crooked4Society ∧ crooked4.IsCrooked crooked4Society.sites ∧
    crooked4.paths.length = 4 :=
  ⟨crooked4_isTransaction, crooked4_isCrooked, rfl⟩

/-- `0 :: crooked4.encode` is a valid answer of the society algorithm at `q = 4` (exercising the
first branch of `IsSocietyAnswer`). -/
example : IsSocietyAnswer 4 crooked4Society (0 :: crooked4.encode) :=
  Or.inl ⟨crooked4, crooked4_isTransaction, crooked4_isCrooked, rfl, rfl⟩

/-! ## 8. Renditions -/

/-- The last vertex of a nonempty list belongs to the list. -/
private lemma getLastD_mem_of_ne_nil {α : Type*} {l : List α} (hne : l ≠ []) (d : α) :
    l.getLastD d ∈ l := by
  induction l with
  | nil => contradiction
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      have hmem := ih (List.cons_ne_nil b tl')
      simp only [List.getLastD_cons] at hmem ⊢
      exact List.mem_cons_of_mem a hmem

/-- Every transaction of a society on `Ω` has at most `Ω.length / 2` paths: its `2 · |T|` endpoints
are pairwise distinct vertices of `Ω`. -/
private lemma transaction_paths_length_le_half {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    {T : Transaction} (hT : T.IsTransactionIn G V E Ω) :
    T.paths.length ≤ Ω.length / 2 := by
  rcases hT with ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩
  have hmem_seg : ∀ {S : Set ℕ}, IsSegment Ω S → ∀ v ∈ S, v ∈ Ω := by
    rintro S ⟨i, len, hlen, rfl⟩ v ⟨j, hj, rfl⟩
    have hpos : 0 < Ω.length := by omega
    have hmod : (i + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod, Option.getD_some]
    exact List.getElem_mem hmod
  have hends_mem : ∀ v ∈ T.ends, v ∈ Ω := by
    intro v hv
    simp only [Transaction.ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨P, hP, rfl | rfl⟩
    · rcases hends P hP with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hmem_seg hA _ h1
      · exact hmem_seg hB _ h1
    · rcases hends P hP with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hmem_seg hB _ h2
      · exact hmem_seg hA _ h2
  have hfirst_mem : ∀ P ∈ T.paths, P.first ∈ P.verts := fun P hP => by
    have hne := (hpaths P hP).1.1
    cases h : P.verts with
    | nil => exact absurd h hne
    | cons a tl => simp [Path.first, h]
  have hlast_mem : ∀ P ∈ T.paths, P.last ∈ P.verts := fun P hP =>
    getLastD_mem_of_ne_nil (hpaths P hP).1.1 0
  have hne_ends : ∀ P ∈ T.paths, P.first ≠ P.last := fun P hP heq => by
    rcases hends P hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.disjoint_left.mp hAB h1 (heq ▸ h2)
    · exact Set.disjoint_left.mp hAB h2 (heq.symm ▸ h1)
  have hnodup : T.ends.Nodup := by
    unfold Transaction.ends
    rw [List.nodup_flatMap]
    refine ⟨fun P hP => ?_, ?_⟩
    · simp [hne_ends P hP]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij v hvi hvj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
      have hPi : T.paths[i] ∈ T.paths := List.getElem_mem hi
      have hPj : T.paths[j] ∈ T.paths := List.getElem_mem hj
      have hvi' : v ∈ T.paths[i].verts := by
        rcases hvi with rfl | rfl
        · exact hfirst_mem _ hPi
        · exact hlast_mem _ hPi
      have hvj' : v ∈ T.paths[j].verts := by
        rcases hvj with rfl | rfl
        · exact hfirst_mem _ hPj
        · exact hlast_mem _ hPj
      exact hdisj ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hij (congrArg Fin.val h)) v hvi' hvj'
  have hlen_ends : T.ends.length = 2 * T.paths.length := by
    simp [Transaction.ends, List.length_flatMap, Nat.mul_comm]
  have hcard_le : T.ends.length ≤ Ω.length := by
    calc T.ends.length = T.ends.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ Ω.toFinset.card := Finset.card_le_card (fun v hv => by
          rw [List.mem_toFinset] at hv ⊢; exact hends_mem v hv)
      _ ≤ Ω.length := List.toFinset_card_le Ω
  omega

/-- The sphere map `cycleMap 4` with its four vertices labeled `0, 1, 2, 3`. Face `0` is the outer
face and face `1` holds the single center cell. -/
def crossingRendMap : NodeMap where
  toMap := cycleMap 4
  lab x := some (cycleVCls 4 (by omega) x).1

/-- A cylindrical rendition of `crossingSociety` on `crossingRendMap` with one cell (the center,
in face `1`) holding all four vertices and both crossing edges. -/
def crossingRend : Rendition where
  map := crossingRendMap
  outer := 0
  cells := [⟨[0, 1, 2, 3], [0, 1, 2, 3], [0, 1], 1⟩]
  center := 0

/-- `crossingRend` is a valid rendition of `crossingSociety` on the sphere. -/
private lemma crossingRend_isRendition : crossingRend.IsRendition crossingSociety := by
  dsimp only [Rendition.IsRendition, crossingRend]
  refine ⟨?_, cycleMap_eulerChar 4 (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `crossingRendMap.IsValid`
    refine ⟨cycleMap_isClosed 4 (by omega), ?_, ?_⟩
    · intro x
      have h := cycleVCls_inv 4 (by omega) x
      exact ⟨by simp [crossingRendMap, h.1], by simp [crossingRendMap, h.2]⟩
    · intro x y v hx hy
      simp only [crossingRendMap, Option.some.injEq] at hx hy
      exact (cycleMap_sameVertex_iff 4 (by omega) x y).mpr (Fin.ext (hx.trans hy.symm))
  · -- Node labels are `< 4`
    rintro v ⟨x, hx⟩
    simp only [crossingRendMap, Option.some.injEq] at hx
    have hlt := (cycleVCls 4 (by omega) x).2
    simp only [crossingSociety]; omega
  · -- Society vertices `[0, 1, 2, 3]` appear around the outer face `0`
    refine ⟨by decide, ⟨0, by decide⟩, rfl, fun i => i.1, fun _ _ h => h, ?_, ?_⟩
    · intro i
      have hlen : crossingRendMap.toMap.faceLength ⟨0, by decide⟩ = 4 :=
        cycleMap_faceLength 4 (by omega) 0 (by omega)
      rw [hlen]
      simpa [crossingSociety] using i.2
    · intro ⟨i, hi⟩
      have hi4 : i < 4 := by simpa [crossingSociety] using hi
      have hiter := cycleMap_faceStep_iterate 4 (by omega) 0 (by omega) i
      change crossingRendMap.lab ((cycleMap 4).faceStep^[i] ⟨0, by decide⟩) =
        some crossingSociety.sites[i]
      rw [hiter]
      interval_cases i <;> simp [crossingRendMap, crossingSociety, cycleVCls]
  · -- Cell conditions: terminals nodup, subset of verts, `< 4`, appear around face `1`
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc
    refine ⟨by decide, fun v hv => hv, ?_, by decide, ⟨1, by decide⟩, rfl,
      fun i => i.1, fun _ _ h => h, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide
    · intro i
      have hlen : crossingRendMap.toMap.faceLength ⟨1, by decide⟩ = 4 :=
        cycleMap_faceLength 4 (by omega) 1 (by omega)
      rw [hlen]
      exact i.2
    · intro ⟨i, hi⟩
      have hi4 : i < 4 := by simpa using hi
      have hiter := cycleMap_faceStep_iterate 4 (by omega) 1 (by omega) i
      change crossingRendMap.lab ((cycleMap 4).faceStep^[i] ⟨1, by decide⟩) =
        some ([0, 1, 2, 3] : List ℕ)[i]
      rw [hiter]
      interval_cases i <;> simp [crossingRendMap, cycleVCls]
  · -- Cell face `1` differs from outer face `0`
    intro c hc h1 h0 hsame
    simp only [List.mem_singleton] at hc; subst hc
    have heq := (cycleMap_sameFace_iff 4 (by omega) ⟨1, h1⟩ ⟨0, h0⟩).mp hsame
    have := congrArg Fin.val heq
    simp [cycleFCls] at this
  · -- Distinct cells have distinct faces (vacuous: only one cell)
    intro i j hij
    exact absurd (Fin.ext (by have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2; omega)) hij
  · -- Cell edges have both ends in cell verts
    intro c hc j hj
    simp only [List.mem_singleton] at hc; subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨by decide, by simp [crossingSociety, Graph.edge], by simp [crossingSociety, Graph.edge]⟩
    · exact ⟨by decide, by simp [crossingSociety, Graph.edge], by simp [crossingSociety, Graph.edge]⟩
  · -- Every edge of `crossingSociety` is in a unique cell
    intro j hj
    have hj2 : j < 2 := by simpa [crossingSociety, Graph.m] using hj
    refine ⟨⟨0, by decide⟩, ?_, fun i' _ => Fin.ext (by have hi' : i'.1 < 1 := i'.2; dsimp; omega)⟩
    interval_cases j <;> simp
  · -- Every vertex `< 4` is a node or in a cell
    intro v hv
    have hv4 : v < 4 := by simpa [crossingSociety] using hv
    right
    refine ⟨⟨[0, 1, 2, 3], [0, 1, 2, 3], [0, 1], 1⟩, by simp, ?_⟩
    interval_cases v <;> simp
  · -- Every node in a cell is a terminal of it
    intro c hc v hv _
    simp only [List.mem_singleton] at hc; subst hc
    exact hv
  · -- Distinct cells meet only at nodes (vacuous: only one cell)
    intro i j hij
    exact absurd (Fin.ext (by have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2; omega)) hij

/-- `crossingRend` is cylindrical (its single cell is the center). -/
private lemma crossingRend_isCylindrical : crossingRend.IsCylindrical := by
  refine ⟨by decide, fun i hi => ?_⟩
  have := i.2; simp [crossingRend] at this hi; omega

/-- `crossingRend` has depth at most `2`, using `transaction_paths_length_le_half` on the 4-terminal
center cell. -/
private lemma crossingRend_depthAtMost : crossingRend.DepthAtMost crossingSociety 2 := by
  intro c hc _ T hT
  simp only [crossingRend, List.mem_singleton] at hc; subst hc
  exact transaction_paths_length_le_half hT

/-- `crossingRend` is a cylindrical rendition of `crossingSociety` of depth at most `2`. -/
example : crossingRend.IsRendition crossingSociety ∧ crossingRend.IsCylindrical ∧
    crossingRend.DepthAtMost crossingSociety 2 :=
  ⟨crossingRend_isRendition, crossingRend_isCylindrical, crossingRend_depthAtMost⟩

/-- `1 :: crossingRend.encode` is a valid answer of the society algorithm for `crossingSociety` at
`q = 4` (exercising the second branch of `IsSocietyAnswer`). -/
example : IsSocietyAnswer 4 crossingSociety (1 :: crossingRend.encode) :=
  Or.inr ⟨crossingRend, crossingRend_isRendition, crossingRend_isCylindrical,
    fun c hc h4 T hT => le_trans (crossingRend_depthAtMost c hc h4 T hT) (by decide), rfl⟩

/-- The empty society (no vertices, no edges, no society vertices). -/
def emptySociety : Society := ⟨emptyGraph, []⟩

/-- The empty society is valid. -/
example : emptySociety.IsValid := by
  unfold Society.IsValid Graph.IsValid
  decide

/-- The sphere map `cycleMap 1` (4 flags, 1 vertex, 1 edge, 2 faces) with no labeled vertices. -/
def emptyRendMap : NodeMap where
  toMap := cycleMap 1
  lab _ := none

/-- A cylindrical rendition of the empty society on `emptyRendMap` with one empty cell in face `1`
and outer face `0`. -/
def emptyRend : Rendition where
  map := emptyRendMap
  outer := 0
  cells := [⟨[], [], [], 1⟩]
  center := 0

/-- `emptyRend` is a valid rendition of the empty society. -/
private lemma emptyRend_isRendition : emptyRend.IsRendition emptySociety := by
  dsimp only [Rendition.IsRendition, emptyRend]
  refine ⟨?_, cycleMap_eulerChar 1 (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨cycleMap_isClosed 1 (by omega), fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro _ _ _ hx; simp [emptyRendMap] at hx
  · rintro v ⟨_, hx⟩; simp [emptyRendMap] at hx
  · refine ⟨by decide, ⟨0, by decide⟩, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · intro c hc
    simp only [List.mem_singleton] at hc; subst hc
    refine ⟨by decide, fun _ h => h, fun _ h => by simp at h, by decide, ⟨1, by decide⟩, rfl,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · intro c hc h1 h0 hsame
    simp only [List.mem_singleton] at hc; subst hc
    have heq := (cycleMap_sameFace_iff 1 (by omega) ⟨1, h1⟩ ⟨0, h0⟩).mp hsame
    have := congrArg Fin.val heq
    simp [cycleFCls] at this
  · intro i j hij
    exact absurd (Fin.ext (by have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2; omega)) hij
  · intro c hc j hj
    simp only [List.mem_singleton] at hc; subst hc
    simp at hj
  · intro j hj; simp [emptySociety, emptyGraph, Graph.m] at hj
  · intro v hv; simp [emptySociety, emptyGraph] at hv
  · intro c hc v hv
    simp only [List.mem_singleton] at hc; subst hc
    simp at hv
  · intro i j hij
    exact absurd (Fin.ext (by have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2; omega)) hij

/-- `emptyRend` is a cylindrical rendition of the empty society with one empty cell, of depth `0`. -/
example : emptyRend.IsRendition emptySociety ∧ emptyRend.IsCylindrical ∧
    emptyRend.DepthAtMost emptySociety 0 := by
  refine ⟨emptyRend_isRendition, ⟨by decide, fun i hi => ?_⟩, ?_⟩
  · have := i.2; simp [emptyRend] at this hi; omega
  · intro c hc h4
    simp only [emptyRend, List.mem_singleton] at hc; subst hc
    simp at h4

/-- `1 :: emptyRend.encode` is a valid answer of the society algorithm on the empty society at
`q = 4`. -/
example : IsSocietyAnswer 4 emptySociety (1 :: emptyRend.encode) := by
  refine Or.inr ⟨emptyRend, emptyRend_isRendition, ⟨by decide, fun i hi => ?_⟩, ?_, rfl⟩
  · have := i.2; simp [emptyRend] at this hi; omega
  · intro c hc h4
    simp only [emptyRend, List.mem_singleton] at hc; subst hc
    simp at h4

end MinorDecomp
