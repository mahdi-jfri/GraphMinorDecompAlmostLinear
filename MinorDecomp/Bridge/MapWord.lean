module

public import MinorDecomp.Maps.Faces
public import GraphMinor.Surface.WordSurface
import MinorDecomp.Maps.Surfaces
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Complex.Convex
import MinorDecomp.Wram.FastArithHook

/-!
# Polygonal quotient surface `WordSpace W` of an orientable closed map

Given a closed orientable combinatorial map `M : Map` (in particular, any sphere map with
`M.eulerChar = 2` via `Map.isOrientable_of_eulerChar_eq_two`), this file constructs a paired
family of face words `W : ℕ → List Letter` with no free sides (`MapWordData.W`), and establishes
the topological and combinatorial correspondences on the polygonal quotient `WordSpace W`
(`GraphMinor.Surface.WordSpace`):

* Every face `i < numF` of `M` has a unique `faceStep`-orbit of positively-colored flags (`col = true`),
  giving a round polygon with `faceLength` sides. Each edge `k < numE` has two positive darts
  `x` and `rev x = τ₀ (τ₂ x)` with opposite signs `(k, true)` and `(k, false)`.
* `W` satisfies `FinW W`, `IsPaired W`, and `freePts W = ∅`, so `surface_of_presents` immediately
  gives `IsClosedSurface (WordSpace W)` and `bd (WordSpace W) = ∅`. Connectedness of `M` gives
  `ConnectedSpace (WordSpace W)`.
* Corner equivalence matches vertices exactly: `PRel W (corner x) (corner y) ↔ M.SameVertex x y`,
  giving an injection `vPt : Quot M.vStep → WordSpace W`.
* Every flag `x` parameterizes a continuous edge arc `edgePt x : [0, 1] → WordSpace W` from
  `vPt (v x)` to `vPt (v (τ₀ x))`, invariant under `τ₂`, reversed by `τ₀`, disjoint in `(0, 1)`
  from vertices, disc interiors, and other edges, and forming a topological line (`IsLineWithEnds`)
  whenever `¬ M.SameVertex x (M.t0 x)`.
-/

namespace MinorDecomp

open Set Topology Metric GraphMinor.Surface

@[expose] public section

/-- Orientable closed-map data needed to build its polygonal word family `W : ℕ → List Letter`
and quotient surface `WordSpace W`. -/
structure MapWordData (M : Map) where
  /-- `M` is a closed connected combinatorial map. -/
  hM : M.IsClosed
  /-- An orientation 2-coloring of flags flipped by `τ₀, τ₁, τ₂`. -/
  col : Fin M.F → Bool
  /-- Each of `τ₀, τ₁, τ₂` flips `col`. -/
  hcol : ∀ x, col (M.t0 x) ≠ col x ∧ col (M.t1 x) ≠ col x ∧ col (M.t2 x) ≠ col x
  /-- Number of faces of `M`. -/
  numF : ℕ
  /-- Enumeration of faces of `M`. -/
  fEquiv : Fin numF ≃ Quot M.fStep
  /-- A positively colored base flag in each face. -/
  fBase : Fin numF → Fin M.F
  hfBase_quot : ∀ i, Quot.mk M.fStep (fBase i) = fEquiv i
  hfBase_col : ∀ i, col (fBase i) = true
  /-- Number of edges of `M`. -/
  numE : ℕ
  /-- Enumeration of edges of `M`. -/
  eEquiv : Fin numE ≃ Quot M.eStep
  /-- A positively colored base flag on each edge. -/
  eBase : Fin numE → Fin M.F
  heBase_quot : ∀ k, Quot.mk M.eStep (eBase k) = eEquiv k
  heBase_col : ∀ k, col (eBase k) = true

namespace MapWordData

section Core

variable {M : Map} (D : MapWordData M)

/-- The opposite positively-colored dart of the same edge: `τ₀ (τ₂ x)`. -/
def rev (_D : MapWordData M) (x : Fin M.F) : Fin M.F := M.t0 (M.t2 x)

/-- The positively-colored flag at the same corner (same vertex and same face) as `x`. -/
def posFlag (x : Fin M.F) : Fin M.F := if D.col x then x else M.t1 x

/-- The positively-colored dart at the same vertex and same edge as `x`. -/
def edgeDart (x : Fin M.F) : Fin M.F := if D.col x then x else M.t2 x

/-- Face index of a flag `x`. -/
noncomputable def fIdx (x : Fin M.F) : Fin D.numF := D.fEquiv.symm (Quot.mk M.fStep x)

/-- Number of sides (corners) of face `i`. -/
noncomputable def fLen (i : Fin D.numF) : ℕ := M.faceLength (D.fBase i)

/-- The `p`-th positively-colored dart along face `i`. -/
noncomputable def dart (i : Fin D.numF) (p : ℕ) : Fin M.F := M.faceStep^[p] (D.fBase i)

/-- Edge index of a flag `x`. -/
noncomputable def eIdx (x : Fin M.F) : Fin D.numE := D.eEquiv.symm (Quot.mk M.eStep x)

/-- Orientation sign of a positively-colored dart on its edge. -/
noncomputable def eSign (x : Fin M.F) : Bool :=
  open Classical in decide (x = D.eBase (D.eIdx x))

theorem col_t0 (x : Fin M.F) : D.col (M.t0 x) = !D.col x := by
  have h := (D.hcol x).1
  cases hx : D.col x <;> cases h0 : D.col (M.t0 x) <;> simp_all

theorem col_t1 (x : Fin M.F) : D.col (M.t1 x) = !D.col x := by
  have h := (D.hcol x).2.1
  cases hx : D.col x <;> cases h1 : D.col (M.t1 x) <;> simp_all

theorem col_t2 (x : Fin M.F) : D.col (M.t2 x) = !D.col x := by
  have h := (D.hcol x).2.2
  cases hx : D.col x <;> cases h2 : D.col (M.t2 x) <;> simp_all

theorem col_rev (x : Fin M.F) : D.col (D.rev x) = D.col x := by
  simp [rev, col_t0, col_t2]

theorem rev_rev (x : Fin M.F) : D.rev (D.rev x) = x := by
  simp only [rev]
  rw [← D.hM.t0_t2 (M.t2 x), D.hM.t2_t2, D.hM.t0_t0]

theorem rev_ne (x : Fin M.F) : D.rev x ≠ x := D.hM.t0_t2_ne x

theorem sameEdge_rev (x : Fin M.F) : M.SameEdge x (D.rev x) :=
  (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)

theorem col_faceStep (x : Fin M.F) : D.col (M.faceStep x) = D.col x := by
  simp [Map.faceStep, col_t0, col_t1]

theorem col_faceStep_iterate (k : ℕ) (x : Fin M.F) : D.col (M.faceStep^[k] x) = D.col x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', col_faceStep, ih]

theorem col_faceStepInv (x : Fin M.F) : D.col (M.faceStepInv x) = D.col x := by
  simp [Map.faceStepInv, col_t0, col_t1]

theorem col_vertexStep (x : Fin M.F) : D.col (M.vertexStep x) = D.col x := by
  simp [Map.vertexStep, col_t1, col_t2]

theorem col_vertexStep_iterate (k : ℕ) (x : Fin M.F) : D.col (M.vertexStep^[k] x) = D.col x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', col_vertexStep, ih]

theorem col_posFlag (x : Fin M.F) : D.col (D.posFlag x) = true := by
  unfold posFlag
  cases hx : D.col x <;> simp [col_t1, hx]

theorem posFlag_of_col {x : Fin M.F} (hx : D.col x = true) : D.posFlag x = x := by
  simp [posFlag, hx]

theorem sameVertex_posFlag (x : Fin M.F) : M.SameVertex x (D.posFlag x) := by
  unfold posFlag
  split_ifs
  · exact M.sameVertex_refl x
  · exact M.sameVertex_t1 x

theorem sameFace_posFlag (x : Fin M.F) : M.SameFace x (D.posFlag x) := by
  unfold posFlag
  split_ifs
  · exact M.sameFace_refl x
  · exact M.sameFace_t1 x

theorem col_edgeDart (x : Fin M.F) : D.col (D.edgeDart x) = true := by
  unfold edgeDart
  cases hx : D.col x <;> simp [col_t2, hx]

theorem edgeDart_of_col {x : Fin M.F} (hx : D.col x = true) : D.edgeDart x = x := by
  simp [edgeDart, hx]

theorem sameVertex_edgeDart (x : Fin M.F) : M.SameVertex x (D.edgeDart x) := by
  unfold edgeDart
  split_ifs
  · exact M.sameVertex_refl x
  · exact M.sameVertex_t2 x

theorem sameEdge_edgeDart (x : Fin M.F) : M.SameEdge x (D.edgeDart x) := by
  unfold edgeDart
  split_ifs
  · exact M.sameEdge_refl x
  · exact M.sameEdge_t2 x

theorem sameVertex_t0_edgeDart (x : Fin M.F) : M.SameVertex (M.t0 x) (M.t0 (D.edgeDart x)) := by
  unfold edgeDart
  split_ifs
  · exact M.sameVertex_refl _
  · rw [D.hM.t0_t2]; exact M.sameVertex_t2 _

theorem edgeDart_t2 (x : Fin M.F) : D.edgeDart (M.t2 x) = D.edgeDart x := by
  unfold edgeDart
  cases hx : D.col x <;> simp [col_t2, hx, D.hM.t2_t2]

theorem edgeDart_t0 (x : Fin M.F) : D.edgeDart (M.t0 x) = D.rev (D.edgeDart x) := by
  unfold edgeDart rev
  cases hx : D.col x
  · simp [col_t0, hx, D.hM.t2_t2]
  · simp [col_t0, hx, D.hM.t0_t2]

theorem sameFaceOrbit_of_col {x y : Fin M.F} (hf : M.SameFace x y) (hc : D.col x = D.col y) :
    M.SameFaceOrbit x y := by
  rcases D.hM.sameFace_iff_orbits.mp hf with h | ⟨k, rfl⟩
  · exact h
  · exfalso
    rw [D.col_faceStep_iterate, D.col_t0] at hc
    cases hcx : D.col x <;> simp_all

theorem sameVertexOrbit_of_col {x y : Fin M.F} (hv : M.SameVertex x y) (hc : D.col x = D.col y) :
    M.SameVertexOrbit x y := by
  rcases D.hM.sameVertex_iff_orbits.mp hv with h | ⟨k, rfl⟩
  · exact h
  · exfalso
    rw [D.col_vertexStep_iterate, D.col_t1] at hc
    cases hcx : D.col x <;> simp_all

theorem eq_or_rev_of_sameEdge {x y : Fin M.F} (he : M.SameEdge x y) (hc : D.col x = D.col y) :
    y = x ∨ y = D.rev x := by
  rcases (M.sameEdge_iff D.hM).mp he with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; rw [D.col_t0] at hc; cases hcx : D.col x <;> simp_all
  · exfalso; rw [D.col_t2] at hc; cases hcx : D.col x <;> simp_all
  · exact Or.inr rfl

theorem fLen_pos (i : Fin D.numF) : 0 < D.fLen i := D.hM.faceLength_pos (D.fBase i)

theorem col_dart (i : Fin D.numF) (p : ℕ) : D.col (D.dart i p) = true := by
  rw [dart, D.col_faceStep_iterate, D.hfBase_col]

theorem sameFace_fBase_dart (i : Fin D.numF) (p : ℕ) : M.SameFace (D.fBase i) (D.dart i p) :=
  M.sameFace_faceStep_iterate (D.fBase i) p

theorem fIdx_dart (i : Fin D.numF) (p : ℕ) : D.fIdx (D.dart i p) = i := by
  unfold fIdx
  rw [← D.sameFace_fBase_dart i p, D.hfBase_quot, Equiv.symm_apply_apply]

theorem fIdx_eq_iff (x y : Fin M.F) : D.fIdx x = D.fIdx y ↔ M.SameFace x y := by
  simp [fIdx, Map.SameFace]

theorem eIdx_eq_iff (x y : Fin M.F) : D.eIdx x = D.eIdx y ↔ M.SameEdge x y := by
  simp [eIdx, Map.SameEdge]

theorem sameFace_fBase_fIdx (x : Fin M.F) : M.SameFace (D.fBase (D.fIdx x)) x := by
  change Quot.mk M.fStep (D.fBase (D.fIdx x)) = Quot.mk M.fStep x
  rw [D.hfBase_quot, fIdx, Equiv.apply_symm_apply]

theorem sameEdge_eBase_eIdx (x : Fin M.F) : M.SameEdge (D.eBase (D.eIdx x)) x := by
  change Quot.mk M.eStep (D.eBase (D.eIdx x)) = Quot.mk M.eStep x
  rw [D.heBase_quot, eIdx, Equiv.apply_symm_apply]

theorem eIdx_rev (x : Fin M.F) : D.eIdx (D.rev x) = D.eIdx x :=
  (D.eIdx_eq_iff _ _).mpr (D.sameEdge_rev x).symm

theorem eSign_rev {x : Fin M.F} (hx : D.col x = true) : D.eSign (D.rev x) = !D.eSign x := by
  unfold eSign
  rw [D.eIdx_rev]
  have hse := D.sameEdge_eBase_eIdx x
  have hcb := D.heBase_col (D.eIdx x)
  generalize D.eBase (D.eIdx x) = b at hse hcb ⊢
  rcases D.eq_or_rev_of_sameEdge hse (by rw [hcb, hx]) with rfl | rfl
  · simp [D.rev_ne]
  · rw [D.rev_rev]; simp [D.rev_ne]

theorem dart_mod (i : Fin D.numF) (p : ℕ) : D.dart i (p % D.fLen i) = D.dart i p :=
  M.faceStep_iterate_mod_faceLength (D.fBase i) p

theorem dart_succ (i : Fin D.numF) (p : ℕ) : D.dart i (p + 1) = M.faceStep (D.dart i p) :=
  Function.iterate_succ_apply' M.faceStep p (D.fBase i)

theorem dart_injOn (i : Fin D.numF) {p q : ℕ} (hp : p < D.fLen i) (hq : q < D.fLen i)
    (heq : D.dart i p = D.dart i q) : p = q :=
  (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hp hq).mp heq

theorem exists_fPos (x : Fin M.F) :
    ∃ p < D.fLen (D.fIdx x), D.dart (D.fIdx x) p = D.posFlag x := by
  have hsf : M.SameFace (D.fBase (D.fIdx x)) (D.posFlag x) :=
    (D.sameFace_fBase_fIdx x).trans (D.sameFace_posFlag x)
  have horb := D.sameFaceOrbit_of_col hsf (by rw [D.hfBase_col, D.col_posFlag])
  exact D.hM.exists_lt_faceLength_of_sameFaceOrbit horb

/-- Position of `posFlag x` along its face `fIdx x`. -/
noncomputable def fPos (x : Fin M.F) : ℕ := (D.exists_fPos x).choose

theorem fPos_lt (x : Fin M.F) : D.fPos x < D.fLen (D.fIdx x) :=
  (D.exists_fPos x).choose_spec.1

theorem dart_fPos (x : Fin M.F) : D.dart (D.fIdx x) (D.fPos x) = D.posFlag x :=
  (D.exists_fPos x).choose_spec.2

theorem dart_fPos_of_col {x : Fin M.F} (hx : D.col x = true) : D.dart (D.fIdx x) (D.fPos x) = x := by
  rw [D.dart_fPos, D.posFlag_of_col hx]

theorem fPos_dart (i : Fin D.numF) {p : ℕ} (hp : p < D.fLen i) :
    D.fPos (D.dart i p) = p := by
  have h1 : D.dart (D.fIdx (D.dart i p)) (D.fPos (D.dart i p)) = D.dart i p :=
    D.dart_fPos_of_col (D.col_dart i p)
  have hi : D.fIdx (D.dart i p) = i := D.fIdx_dart i p
  have hlt := D.fPos_lt (D.dart i p)
  rw [hi] at h1 hlt
  exact D.dart_injOn i hlt hp h1

theorem numF_pos : 0 < D.numF := by
  have hx : Fin M.F := ⟨0, D.hM.F_pos⟩
  exact Fin.pos (D.fIdx hx)

/-! ## The word family `W : ℕ → List Letter` -/

/-- The face-word family of `M`: word `i < numF` records the edge labels and signs along face `i`,
and `W i = []` for `i ≥ numF`. -/
noncomputable def W (i : ℕ) : List Letter :=
  if hi : i < D.numF then
    List.ofFn fun p : Fin (D.fLen ⟨i, hi⟩) =>
      let d := D.dart ⟨i, hi⟩ p.1
      ((D.eIdx d).1, D.eSign d)
  else []

theorem W_length (i : Fin D.numF) : (D.W i.1).length = D.fLen i := by
  simp [W, i.2]

theorem W_eq_nil {i : ℕ} (hi : D.numF ≤ i) : D.W i = [] := by
  have h : ¬ i < D.numF := by omega
  simp [W, h]

theorem W_ne_nil_iff (i : ℕ) : D.W i ≠ [] ↔ i < D.numF := by
  constructor
  · intro h
    by_contra hge
    exact h (D.W_eq_nil (by omega))
  · intro hi
    rw [← List.length_pos_iff]
    have := D.W_length ⟨i, hi⟩
    rw [this]
    exact D.fLen_pos ⟨i, hi⟩

theorem W_getElem?_eq (i : Fin D.numF) {p : ℕ} (hp : p < D.fLen i) :
    (D.W i.1)[p]? = some ((D.eIdx (D.dart i p)).1, D.eSign (D.dart i p)) := by
  simp [W, i.2, hp]

theorem W_getElem?_iff {i p k : ℕ} {e : Bool} :
    (D.W i)[p]? = some (k, e) ↔
      ∃ (hi : i < D.numF), p < D.fLen ⟨i, hi⟩ ∧
        (D.eIdx (D.dart ⟨i, hi⟩ p)).1 = k ∧ D.eSign (D.dart ⟨i, hi⟩ p) = e := by
  by_cases hi : i < D.numF
  · constructor
    · intro h
      have hp : p < D.fLen ⟨i, hi⟩ := by
        have h1 := (List.getElem?_eq_some_iff.mp h).1
        rwa [D.W_length ⟨i, hi⟩] at h1
      rw [D.W_getElem?_eq ⟨i, hi⟩ hp] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hi, hp, rfl, rfl⟩
    · rintro ⟨_, hp, rfl, rfl⟩
      exact D.W_getElem?_eq ⟨i, hi⟩ hp
  · constructor
    · intro h
      rw [D.W_eq_nil (by omega)] at h
      simp at h
    · rintro ⟨hi', -⟩; exact absurd hi' hi

theorem dart_eq_of_eq_pair {i j : Fin D.numF} {p q : ℕ} (hp : p < D.fLen i) (hq : q < D.fLen j)
    (heq : D.dart i p = D.dart j q) : i = j ∧ p = q := by
  have hi : i = j := by
    have := congrArg D.fIdx heq
    rwa [D.fIdx_dart, D.fIdx_dart] at this
  subst hi
  exact ⟨rfl, D.dart_injOn i hp hq heq⟩

theorem partner_of_same_label {i j p q k : ℕ} {e e' : Bool}
    (h1 : (D.W i)[p]? = some (k, e)) (h2 : (D.W j)[q]? = some (k, e')) (hne : (i, p) ≠ (j, q)) :
    ∃ (hi : i < D.numF), p < D.fLen ⟨i, hi⟩ ∧ ∃ (hj : j < D.numF), q < D.fLen ⟨j, hj⟩ ∧
      D.dart ⟨j, hj⟩ q = D.rev (D.dart ⟨i, hi⟩ p) ∧ e' = !e := by
  obtain ⟨hi, hp, hk1, he1⟩ := D.W_getElem?_iff.mp h1
  obtain ⟨hj, hq, hk2, he2⟩ := D.W_getElem?_iff.mp h2
  have heidx : D.eIdx (D.dart ⟨i, hi⟩ p) = D.eIdx (D.dart ⟨j, hj⟩ q) := Fin.ext (hk1.trans hk2.symm)
  have hse : M.SameEdge (D.dart ⟨i, hi⟩ p) (D.dart ⟨j, hj⟩ q) := (D.eIdx_eq_iff _ _).mp heidx
  have hcol : D.col (D.dart ⟨i, hi⟩ p) = D.col (D.dart ⟨j, hj⟩ q) := by
    rw [D.col_dart, D.col_dart]
  rcases D.eq_or_rev_of_sameEdge hse hcol with hEq | hRev
  · exfalso
    obtain ⟨hij, hpq⟩ := D.dart_eq_of_eq_pair hq hp hEq
    exact hne (Prod.ext (congrArg Fin.val hij.symm) hpq.symm)
  · refine ⟨hi, hp, hj, hq, hRev, ?_⟩
    rw [← he2, hRev, D.eSign_rev (D.col_dart ⟨i, hi⟩ p), he1]

theorem finW : FinW D.W := by
  unfold FinW
  have heq : {i | D.W i ≠ []} = {i | i < D.numF} := by
    ext i; exact D.W_ne_nil_iff i
  rw [heq]
  exact Set.finite_lt_nat D.numF

theorem isPaired : IsPaired D.W := by
  intro k
  by_cases hk : k < D.numE
  · let x₁ := D.eBase ⟨k, hk⟩
    let x₂ := D.rev x₁
    have hsub : {s : ℕ × ℕ | ∃ e, (D.W s.1)[s.2]? = some (k, e)} ⊆
        {((D.fIdx x₁).1, D.fPos x₁), ((D.fIdx x₂).1, D.fPos x₂)} := by
      rintro ⟨i, p⟩ ⟨e, h⟩
      obtain ⟨hi, hp, hk1, -⟩ := D.W_getElem?_iff.mp h
      have heidx : D.eIdx (D.dart ⟨i, hi⟩ p) = ⟨k, hk⟩ := Fin.ext hk1
      have hse : M.SameEdge x₁ (D.dart ⟨i, hi⟩ p) := by
        have h1 : Quot.mk M.eStep x₁ = D.eEquiv ⟨k, hk⟩ := D.heBase_quot ⟨k, hk⟩
        have h2 : Quot.mk M.eStep (D.dart ⟨i, hi⟩ p) = D.eEquiv ⟨k, hk⟩ := by
          rw [← heidx, eIdx, Equiv.apply_symm_apply]
        exact h1.trans h2.symm
      have hcol : D.col x₁ = D.col (D.dart ⟨i, hi⟩ p) := by rw [D.heBase_col, D.col_dart]
      rcases D.eq_or_rev_of_sameEdge hse hcol with hEq | hRev
      · left
        have hi' : D.fIdx x₁ = ⟨i, hi⟩ := by rw [← hEq, D.fIdx_dart]
        have hp' : D.fPos x₁ = p := by rw [← hEq, D.fPos_dart ⟨i, hi⟩ hp]
        exact Prod.ext (congrArg Fin.val hi'.symm) hp'.symm
      · right
        have hi' : D.fIdx x₂ = ⟨i, hi⟩ := by dsimp only [x₂]; rw [← hRev, D.fIdx_dart]
        have hp' : D.fPos x₂ = p := by dsimp only [x₂]; rw [← hRev, D.fPos_dart ⟨i, hi⟩ hp]
        exact Prod.ext (congrArg Fin.val hi'.symm) hp'.symm
    exact (Set.encard_le_encard hsub).trans
      ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))
  · have hempty : {s : ℕ × ℕ | ∃ e, (D.W s.1)[s.2]? = some (k, e)} = ∅ := by
      ext ⟨i, p⟩
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro e h
      obtain ⟨hi, hp, hk1, -⟩ := D.W_getElem?_iff.mp h
      exact hk (hk1 ▸ (D.eIdx (D.dart ⟨i, hi⟩ p)).2)
    rw [hempty, Set.encard_empty]
    simp

theorem not_freeSide {i p : ℕ} (hp : p < (D.W i).length) : ¬ FreeSide D.W i p := by
  have hi : i < D.numF := (D.W_ne_nil_iff i).mp (List.length_pos_iff.mp (by omega))
  have hp' : p < D.fLen ⟨i, hi⟩ := by rwa [D.W_length ⟨i, hi⟩] at hp
  let d := D.dart ⟨i, hi⟩ p
  let d' := D.rev d
  have h1 : (D.W i)[p]? = some ((D.eIdx d).1, D.eSign d) := D.W_getElem?_eq ⟨i, hi⟩ hp'
  have h2 : (D.W (D.fIdx d').1)[D.fPos d']? = some ((D.eIdx d).1, !D.eSign d) := by
    have hlt := D.fPos_lt d'
    rw [D.W_getElem?_eq (D.fIdx d') hlt, D.dart_fPos_of_col (by rw [D.col_rev]; exact D.col_dart _ _),
        D.eIdx_rev, D.eSign_rev (D.col_dart _ _)]
  intro hfree
  have heq := hfree (D.fIdx d').1 (D.fPos d') (D.eIdx d).1 (D.eSign d) (!D.eSign d) h1 h2
  obtain ⟨hi_eq, hp_eq⟩ := Prod.mk.inj heq
  have hdart : d = d' := by
    have hfin : (⟨i, hi⟩ : Fin D.numF) = D.fIdx d' := Fin.ext hi_eq
    calc d = D.dart ⟨i, hi⟩ p := rfl
      _ = D.dart (D.fIdx d') (D.fPos d') := by rw [hfin, hp_eq]
      _ = d' := D.dart_fPos_of_col (by rw [D.col_rev]; exact D.col_dart _ _)
  exact D.rev_ne d hdart.symm

theorem freePts_eq_empty : freePts D.W = ∅ := by
  ext x
  simp only [freePts, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨i, p, u, hp, hfree, -⟩
  exact D.not_freeSide hp hfree

theorem dsk_nonempty : (Dsk D.W).Nonempty :=
  ⟨(0, 0), (D.W_ne_nil_iff 0).mpr D.numF_pos, by simp⟩

/-! ## The closed connected surface `WordSpace D.W` -/

/-- The quotient surface of `M`. -/
abbrev Space : Type := WordSpace D.W

/-- The quotient map `ℕ × ℂ → D.Space`. -/
noncomputable def toSpace : ℕ × ℂ → D.Space := wordMap D.dsk_nonempty

theorem presents : Presents D.W D.toSpace := presents_wordMap D.dsk_nonempty

theorem t2Space : T2Space D.Space := t2Space_wordSpace D.finW D.isPaired

theorem isSurface : IsSurface D.Space := by
  let _ : T2Space D.Space := D.t2Space
  exact (surface_of_presents D.finW D.isPaired D.presents).1

theorem bd_eq_empty : bd D.Space = ∅ := by
  let _ : T2Space D.Space := D.t2Space
  rw [(surface_of_presents D.finW D.isPaired D.presents).2, D.freePts_eq_empty, image_empty]

theorem isClosedSurface : IsClosedSurface D.Space := by
  have hS := D.isSurface
  refine ⟨hS.1, hS.2.1, fun x => ?_⟩
  by_contra hx
  have hmem : x ∈ bd D.Space := hx
  rw [D.bd_eq_empty] at hmem
  exact hmem

theorem mem_dsk_iff (i : ℕ) (z : ℂ) : (i, z) ∈ Dsk D.W ↔ i < D.numF ∧ ‖z‖ ≤ 1 := by
  simp [Dsk, D.W_ne_nil_iff]

theorem connectedSpace : ConnectedSpace D.Space := by
  refine { isPreconnected_univ := ?_, toNonempty := ⟨D.toSpace (0, 0)⟩ }
  have hdisc_conn : ∀ i : Fin D.numF,
      IsConnected ((fun z : ℂ => D.toSpace (i.1, z)) '' closedBall 0 1) := by
    intro i
    have hc : ContinuousOn (fun z : ℂ => D.toSpace (i.1, z)) (closedBall 0 1) :=
      D.presents.1.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z hz => (D.mem_dsk_iff i.1 z).mpr ⟨i.2, by simpa using hz⟩
    exact ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.mpr zero_le_one)).image _ hc
  let x₀ : Fin M.F := D.fBase ⟨0, D.numF_pos⟩
  let p₀ : D.Space := D.toSpace (0, 0)
  have hmem_comp : ∀ x : Fin M.F,
      D.toSpace ((D.fIdx x).1, 0) ∈ connectedComponent p₀ := by
    have hstep : ∀ a b : Fin M.F, M.step a b →
        connectedComponent (D.toSpace ((D.fIdx a).1, 0)) =
          connectedComponent (D.toSpace ((D.fIdx b).1, 0)) := by
      intro a b hab
      rcases hab with rfl | rfl | rfl
      · have hsf : D.fIdx (M.t0 a) = D.fIdx a := (D.fIdx_eq_iff _ _).mpr (M.sameFace_t0 a).symm
        rw [hsf]
      · have hsf : D.fIdx (M.t1 a) = D.fIdx a := (D.fIdx_eq_iff _ _).mpr (M.sameFace_t1 a).symm
        rw [hsf]
      · -- Across `τ₂`, the two face discs meet at the midpoint of the shared edge.
        let e : Fin M.F := if D.col a then a else M.t0 a
        have hcol_e : D.col e = true := by
          dsimp only [e]; cases hx : D.col a <;> simp [D.col_t0, hx]
        have hfe : D.fIdx e = D.fIdx a := (D.fIdx_eq_iff _ _).mpr (by
          dsimp only [e]; split_ifs
          · exact M.sameFace_refl a
          · exact (M.sameFace_t0 a).symm)
        have hfrev : D.fIdx (D.rev e) = D.fIdx (M.t2 a) := (D.fIdx_eq_iff _ _).mpr (by
          dsimp only [e, rev]; split_ifs
          · exact (M.sameFace_t0 (M.t2 a)).symm
          · rw [D.hM.t0_t2, D.hM.t0_t0]; exact M.sameFace_refl _)
        let m : D.Space := D.toSpace (spt D.W (D.fIdx e).1 (D.fPos e) (1 / 2))
        have hstp : Stp D.W (spt D.W (D.fIdx e).1 (D.fPos e) (1 / 2))
            (spt D.W (D.fIdx (D.rev e)).1 (D.fPos (D.rev e)) (1 / 2)) := by
          have hp1 := D.fPos_lt e
          have hp2 := D.fPos_lt (D.rev e)
          have h1 : (D.W (D.fIdx e).1)[D.fPos e]? = some ((D.eIdx e).1, D.eSign e) := by
            rw [D.W_getElem?_eq _ hp1, D.dart_fPos_of_col hcol_e]
          have h2 : (D.W (D.fIdx (D.rev e)).1)[D.fPos (D.rev e)]? =
              some ((D.eIdx e).1, !D.eSign e) := by
            rw [D.W_getElem?_eq _ hp2, D.dart_fPos_of_col (by rw [D.col_rev, hcol_e]),
                D.eIdx_rev, D.eSign_rev hcol_e]
          have hne_pair : ((D.fIdx e).1, D.fPos e) ≠ ((D.fIdx (D.rev e)).1, D.fPos (D.rev e)) := by
            intro heq
            obtain ⟨hi_eq, hp_eq⟩ := Prod.mk.inj heq
            have hfin : D.fIdx e = D.fIdx (D.rev e) := Fin.ext hi_eq
            have hd : e = D.rev e := by
              calc e = D.dart (D.fIdx e) (D.fPos e) := (D.dart_fPos_of_col hcol_e).symm
                _ = D.dart (D.fIdx (D.rev e)) (D.fPos (D.rev e)) := by rw [hfin, hp_eq]
                _ = D.rev e := D.dart_fPos_of_col (by rw [D.col_rev, hcol_e])
            exact D.rev_ne e hd.symm
          have hflp : flp (D.eSign e) (!D.eSign e) (1 / 2 : ℝ) = 1 / 2 := by
            cases D.eSign e <;> simp [flp] <;> norm_num
          exact stp_iff.mpr ⟨_, _, _, _, _, _, _, 1 / 2, h1, h2, hne_pair, by norm_num, rfl,
            by rw [hflp]⟩
        have hm_eq : m = D.toSpace (spt D.W (D.fIdx (D.rev e)).1 (D.fPos (D.rev e)) (1 / 2)) :=
          presents_eq_of_stp D.presents hstp
        have h1 : connectedComponent (D.toSpace ((D.fIdx a).1, 0)) = connectedComponent m := by
          rw [← hfe]
          exact connectedComponent_eq (by
            have hsub := (hdisc_conn (D.fIdx e)).2.subset_connectedComponent
              (x := D.toSpace ((D.fIdx e).1, 0)) ⟨0, by simp, rfl⟩
            exact hsub ⟨per (D.W (D.fIdx e).1).length (D.fPos e + 1 / 2),
              by simp [norm_per], rfl⟩)
        have h2 : connectedComponent (D.toSpace ((D.fIdx (M.t2 a)).1, 0)) = connectedComponent m := by
          rw [← hfrev, hm_eq]
          exact connectedComponent_eq (by
            have hsub := (hdisc_conn (D.fIdx (D.rev e))).2.subset_connectedComponent
              (x := D.toSpace ((D.fIdx (D.rev e)).1, 0)) ⟨0, by simp, rfl⟩
            exact hsub ⟨per (D.W (D.fIdx (D.rev e)).1).length (D.fPos (D.rev e) + 1 / 2),
              by simp [norm_per], rfl⟩)
        exact h1.trans h2.symm
    intro x
    have heq := eqvGen_cls_eq (fun z => connectedComponent (D.toSpace ((D.fIdx z).1, 0))) hstep
      (D.hM.connected x₀ x)
    have hx0 : D.fIdx x₀ = ⟨0, D.numF_pos⟩ := by
      dsimp only [x₀]
      simp [fIdx, D.hfBase_quot]
    rw [hx0] at heq
    change D.toSpace ((D.fIdx x).1, 0) ∈ connectedComponent (D.toSpace (0, 0))
    rw [heq]
    exact mem_connectedComponent
  have hall : (univ : Set D.Space) ⊆ connectedComponent p₀ := by
    intro y _
    obtain ⟨⟨i, z⟩, ha, rfl⟩ := D.presents.2.1.ge (mem_univ y)
    obtain ⟨hi, hz⟩ := (D.mem_dsk_iff i z).mp ha
    have hfi : D.fIdx (D.fBase ⟨i, hi⟩) = ⟨i, hi⟩ := by simp [fIdx, D.hfBase_quot]
    have hcenter : D.toSpace (i, 0) ∈ connectedComponent p₀ := by
      simpa [hfi] using hmem_comp (D.fBase ⟨i, hi⟩)
    have hcc : connectedComponent (D.toSpace (i, 0)) = connectedComponent p₀ :=
      (connectedComponent_eq hcenter).symm
    rw [← hcc]
    exact (hdisc_conn ⟨i, hi⟩).2.subset_connectedComponent ⟨0, by simp, rfl⟩
      ⟨z, by simpa using hz, rfl⟩
  rw [← Subset.antisymm (subset_univ _) hall]
  exact isPreconnected_connectedComponent

/-! ## Corners, vertices, and exact 1-skeleton correspondences -/

/-- The polygonal corner corresponding to flag `x` (via `posFlag x`). -/
noncomputable def corner (x : Fin M.F) : ℕ × ℂ :=
  spt D.W (D.fIdx x).1 (D.fPos x) 0

theorem corner_mem_dsk (x : Fin M.F) : D.corner x ∈ Dsk D.W :=
  (D.mem_dsk_iff _ _).mpr ⟨(D.fIdx x).2, (norm_per _ _).le⟩

theorem corner_posFlag (x : Fin M.F) : D.corner (D.posFlag x) = D.corner x := by
  have hf : D.fIdx (D.posFlag x) = D.fIdx x :=
    (D.fIdx_eq_iff _ _).mpr (D.sameFace_posFlag x).symm
  have hp : D.fPos (D.posFlag x) = D.fPos x := by
    have h1 := D.dart_fPos_of_col (D.col_posFlag x)
    rw [hf] at h1
    have h2 := D.dart_fPos x
    exact D.dart_injOn (D.fIdx x) (hf ▸ D.fPos_lt (D.posFlag x)) (D.fPos_lt x) (h1.trans h2.symm)
  simp [corner, hf, hp]

theorem corner_eq_iff_posFlag (x y : Fin M.F) :
    D.corner x = D.corner y ↔ D.posFlag x = D.posFlag y := by
  constructor
  · intro heq
    have hi : D.fIdx x = D.fIdx y := Fin.ext (congrArg Prod.fst heq)
    have hper : per (D.W (D.fIdx x).1).length ((D.fPos x : ℝ) + 0) =
        per (D.W (D.fIdx y).1).length ((D.fPos y : ℝ) + 0) := congrArg Prod.snd heq
    rw [← hi, D.W_length, add_zero, add_zero] at hper
    have hpx : (D.fPos x : ℝ) ∈ Ico (0 : ℝ) (D.fLen (D.fIdx x)) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast D.fPos_lt x⟩
    have hpy : (D.fPos y : ℝ) ∈ Ico (0 : ℝ) (D.fLen (D.fIdx x)) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast (hi ▸ D.fPos_lt y)⟩
    have hp_real : (D.fPos x : ℝ) = D.fPos y := per_injOn (D.fLen_pos _) hpx hpy hper
    have hp : D.fPos x = D.fPos y := by exact_mod_cast hp_real
    rw [← D.dart_fPos x, ← D.dart_fPos y, hi, hp]
  · intro h
    rw [← D.corner_posFlag x, ← D.corner_posFlag y, h]

theorem spt_one_eq_corner_faceStep (i : Fin D.numF) {p : ℕ} (hp : p < D.fLen i) :
    spt D.W i.1 p 1 = D.corner (M.faceStep (D.dart i p)) := by
  have hcol : D.col (M.faceStep (D.dart i p)) = true := by
    rw [D.col_faceStep, D.col_dart]
  have hd : M.faceStep (D.dart i p) = D.dart i ((p + 1) % D.fLen i) := by
    rw [← D.dart_succ, D.dart_mod]
  have hmod : (p + 1) % D.fLen i < D.fLen i := Nat.mod_lt _ (D.fLen_pos i)
  have hfi : D.fIdx (M.faceStep (D.dart i p)) = i := by rw [hd, D.fIdx_dart]
  have hfp : D.fPos (M.faceStep (D.dart i p)) = (p + 1) % D.fLen i := by
    rw [hd, D.fPos_dart i hmod]
  simp only [corner, hfi, hfp, spt, D.W_length, add_zero]
  congr 1
  by_cases hlt : p + 1 < D.fLen i
  · rw [Nat.mod_eq_of_lt hlt]; push_cast; rfl
  · have heq : p + 1 = D.fLen i := by omega
    rw [heq, Nat.mod_self, Nat.cast_zero]
    have h1 : (p : ℝ) + 1 = (0 : ℝ) + D.fLen i := by rw [zero_add]; exact_mod_cast heq
    rw [h1, per_add_self (D.fLen_pos i).ne']

theorem spt_zero_eq_corner_dart (i : Fin D.numF) {p : ℕ} (hp : p < D.fLen i) :
    spt D.W i.1 p 0 = D.corner (D.dart i p) := by
  simp [corner, D.fIdx_dart, D.fPos_dart i hp]

theorem stp_corner_vertexStep {x : Fin M.F} (hx : D.col x = true) :
    Stp D.W (D.corner x) (D.corner (M.vertexStep x)) := by
  let d := M.faceStepInv x
  have hcol_d : D.col d = true := by rw [D.col_faceStepInv, hx]
  have hfs_d : M.faceStep d = x := D.hM.faceStep_faceStepInv x
  have hrev_d : D.rev d = M.vertexStep x := by
    simp only [rev, d, Map.faceStepInv, Map.vertexStep]
    rw [D.hM.t0_t2, D.hM.t0_t0]
  have hp1 := D.fPos_lt d
  have hp2 := D.fPos_lt (D.rev d)
  have h1 : (D.W (D.fIdx d).1)[D.fPos d]? = some ((D.eIdx d).1, D.eSign d) := by
    rw [D.W_getElem?_eq _ hp1, D.dart_fPos_of_col hcol_d]
  have h2 : (D.W (D.fIdx (D.rev d)).1)[D.fPos (D.rev d)]? = some ((D.eIdx d).1, !D.eSign d) := by
    rw [D.W_getElem?_eq _ hp2, D.dart_fPos_of_col (by rw [D.col_rev, hcol_d]),
        D.eIdx_rev, D.eSign_rev hcol_d]
  have hne_pair : ((D.fIdx d).1, D.fPos d) ≠ ((D.fIdx (D.rev d)).1, D.fPos (D.rev d)) := by
    intro heq
    obtain ⟨hi_eq, hp_eq⟩ := Prod.mk.inj heq
    have hfin : D.fIdx d = D.fIdx (D.rev d) := Fin.ext hi_eq
    have hd_eq : d = D.rev d := by
      calc d = D.dart (D.fIdx d) (D.fPos d) := (D.dart_fPos_of_col hcol_d).symm
        _ = D.dart (D.fIdx (D.rev d)) (D.fPos (D.rev d)) := by rw [hfin, hp_eq]
        _ = D.rev d := D.dart_fPos_of_col (by rw [D.col_rev, hcol_d])
    exact D.rev_ne d hd_eq.symm
  have hflp : flp (D.eSign d) (!D.eSign d) 1 = 0 := by cases D.eSign d <;> simp [flp]
  refine stp_iff.mpr ⟨_, _, _, _, _, _, _, 1, h1, h2, hne_pair, by norm_num, ?_, ?_⟩
  · rw [D.spt_one_eq_corner_faceStep (D.fIdx d) hp1, D.dart_fPos_of_col hcol_d, hfs_d]
  · rw [hflp, ← hrev_d]; rfl

theorem corner_eq_spt_iff {x : Fin M.F} {i : Fin D.numF} {p : ℕ} (hp : p < D.fLen i)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.corner x = spt D.W i.1 p u →
      (u = 0 ∧ D.posFlag x = D.dart i p) ∨ (u = 1 ∧ D.posFlag x = M.faceStep (D.dart i p)) := by
  intro heq
  have hi : D.fIdx x = i := Fin.ext (congrArg Prod.fst heq)
  have hper : per (D.W (D.fIdx x).1).length ((D.fPos x : ℝ) + 0) =
      per (D.W i.1).length ((p : ℝ) + u) := congrArg Prod.snd heq
  rw [hi, D.W_length] at hper
  have hpx_lt : D.fPos x < D.fLen i := hi ▸ D.fPos_lt x
  by_cases hu0 : u = 0
  · subst hu0
    left
    refine ⟨rfl, ?_⟩
    rw [← D.posFlag_of_col (D.col_dart i p), ← D.corner_eq_iff_posFlag,
        ← D.spt_zero_eq_corner_dart i hp]
    exact heq
  · by_cases hu1 : u = 1
    · subst hu1
      right
      refine ⟨rfl, ?_⟩
      have hcol : D.col (M.faceStep (D.dart i p)) = true := by rw [D.col_faceStep, D.col_dart]
      rw [← D.posFlag_of_col hcol, ← D.corner_eq_iff_posFlag,
          ← D.spt_one_eq_corner_faceStep i hp]
      exact heq
    · exfalso
      have hu_oo : u ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
      have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have ⟨_, hu_eq⟩ := side_unique hp hpx_lt hu_oo h0_cc hper.symm
      exact hu0 hu_eq

theorem prel_corner_iff (x y : Fin M.F) :
    PRel D.W (D.corner x) (D.corner y) ↔ M.SameVertex x y := by
  constructor
  · intro hrel
    let P : Quot M.vStep → ℕ × ℂ → Prop := fun v a =>
      ∃ z : Fin M.F, D.col z = true ∧ a = D.corner z ∧ Quot.mk M.vStep z = v
    have hstp_inv : ∀ v a b, Stp D.W a b → P v a → P v b := by
      rintro v a b hstp ⟨z, hcz, rfl, hzv⟩
      obtain ⟨i, j, p, q, k, e, e', u, h1, h2, hne, hu, ha, rfl⟩ := stp_iff.mp hstp
      obtain ⟨hi, hp, hj, hq, hrev, he'⟩ := D.partner_of_same_label h1 h2 hne
      have hflp : flp e e' u = 1 - u := by rw [he']; cases e <;> simp [flp]
      rw [hflp]
      rcases D.corner_eq_spt_iff hp hu ha with ⟨rfl, hz⟩ | ⟨rfl, hz⟩
      · rw [D.posFlag_of_col hcz] at hz
        have h10 : (1 : ℝ) - 0 = 1 := by ring
        rw [h10, D.spt_one_eq_corner_faceStep ⟨j, hj⟩ hq]
        refine ⟨M.faceStep (D.dart ⟨j, hj⟩ q), by rw [D.col_faceStep, D.col_dart], rfl, ?_⟩
        rw [hrev, ← hz]
        have hstep_v : M.SameVertex (M.faceStep (D.rev z)) z := by
          simp only [Map.faceStep, rev, D.hM.t0_t0]
          exact (M.sameVertex_t1 (M.t2 z)).symm.trans (M.sameVertex_t2 z).symm
        exact hstep_v.trans hzv
      · rw [D.posFlag_of_col hcz] at hz
        have h11 : (1 : ℝ) - 1 = 0 := by ring
        rw [h11, D.spt_zero_eq_corner_dart ⟨j, hj⟩ hq]
        refine ⟨D.dart ⟨j, hj⟩ q, D.col_dart _ _, rfl, ?_⟩
        rw [hrev]
        have hstep_v : M.SameVertex (D.rev (D.dart ⟨i, hi⟩ p)) (M.faceStep (D.dart ⟨i, hi⟩ p)) := by
          simp only [rev, Map.faceStep]
          rw [D.hM.t0_t2]
          exact (M.sameVertex_t2 _).symm.trans (M.sameVertex_t1 _)
        exact hstep_v.trans (hz ▸ hzv)
    have hprel_inv : ∀ v a b, PRel D.W a b → (P v a ↔ P v b) := by
      intro v a b h
      induction h with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel _ _ hs => exact ⟨hstp_inv v _ _ hs, hstp_inv v _ _ hs.symm⟩
    have hxP : P (Quot.mk M.vStep (D.posFlag x)) (D.corner x) :=
      ⟨D.posFlag x, D.col_posFlag x, (D.corner_posFlag x).symm, rfl⟩
    obtain ⟨z, hcz, hyz, hzv⟩ := (hprel_inv _ _ _ hrel).mp hxP
    have hpy : D.posFlag y = z := by
      rw [← D.posFlag_of_col hcz]
      exact (D.corner_eq_iff_posFlag y z).mp hyz
    exact (D.sameVertex_posFlag x).trans (hzv.symm.trans (hpy ▸ (D.sameVertex_posFlag y).symm))
  · intro hsv
    have hsv' : M.SameVertex (D.posFlag x) (D.posFlag y) :=
      (D.sameVertex_posFlag x).symm.trans (hsv.trans (D.sameVertex_posFlag y))
    obtain ⟨k, hk⟩ := D.sameVertexOrbit_of_col hsv' (by rw [D.col_posFlag, D.col_posFlag])
    rw [← D.corner_posFlag x, ← D.corner_posFlag y, ← hk]
    clear hk hsv hsv' y
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact .trans _ _ _ ih (.rel _ _ (D.stp_corner_vertexStep (by
        rw [D.col_vertexStep_iterate, D.col_posFlag])))

/-- Vertex point in `D.Space`. -/
noncomputable def vPt : Quot M.vStep → D.Space :=
  Quot.lift (fun x => D.toSpace (D.corner x)) fun a b hab => by
    have hsv : M.SameVertex a b := Quot.sound hab
    exact (D.presents.2.2 _ (D.corner_mem_dsk a) _ (D.corner_mem_dsk b)).mpr
      ((D.prel_corner_iff a b).mpr hsv)

theorem vPt_mk (x : Fin M.F) : D.vPt (Quot.mk M.vStep x) = D.toSpace (D.corner x) := rfl

theorem vPt_injective : Function.Injective D.vPt := by
  intro v₁ v₂ h
  obtain ⟨x, rfl⟩ := Quot.exists_rep v₁
  obtain ⟨y, rfl⟩ := Quot.exists_rep v₂
  exact (D.prel_corner_iff x y).mp
    ((D.presents.2.2 _ (D.corner_mem_dsk x) _ (D.corner_mem_dsk y)).mp h)

/-- Center of a face disc in `D.Space`. -/
noncomputable def fCenter (f : Quot M.fStep) : D.Space :=
  D.toSpace ((D.fEquiv.symm f).1, 0)

theorem fCenter_mk (x : Fin M.F) : D.fCenter (Quot.mk M.fStep x) = D.toSpace ((D.fIdx x).1, 0) := rfl

/-! ## Edge parameterizations and `IsLineWithEnds` -/

/-- Parameterization of the directed edge from `x` to `τ₀ x` on `[0, 1]`. -/
noncomputable def edgePt (x : Fin M.F) (t : ℝ) : D.Space :=
  let d := D.edgeDart x
  D.toSpace (spt D.W (D.fIdx d).1 (D.fPos d) t)

theorem edgePt_t2 (x : Fin M.F) (t : ℝ) : D.edgePt (M.t2 x) t = D.edgePt x t := by
  simp [edgePt, D.edgeDart_t2]

theorem edgePt_zero (x : Fin M.F) : D.edgePt x 0 = D.vPt (Quot.mk M.vStep x) := by
  have h1 : D.vPt (Quot.mk M.vStep x) = D.vPt (Quot.mk M.vStep (D.edgeDart x)) :=
    congrArg D.vPt (D.sameVertex_edgeDart x)
  rw [h1, D.vPt_mk]
  rfl

theorem edgePt_one (x : Fin M.F) : D.edgePt x 1 = D.vPt (Quot.mk M.vStep (M.t0 x)) := by
  let d := D.edgeDart x
  have h1 : spt D.W (D.fIdx d).1 (D.fPos d) 1 = D.corner (M.faceStep d) := by
    have := D.spt_one_eq_corner_faceStep (D.fIdx d) (D.fPos_lt d)
    rwa [D.dart_fPos_of_col (D.col_edgeDart x)] at this
  have hsv : M.SameVertex (M.faceStep d) (M.t0 x) :=
    (M.sameVertex_t1 (M.t0 d)).symm.trans (D.sameVertex_t0_edgeDart x).symm
  show D.toSpace (spt D.W (D.fIdx d).1 (D.fPos d) 1) = D.vPt (Quot.mk M.vStep (M.t0 x))
  rw [h1, ← D.vPt_mk, hsv]

theorem edgePt_t0 (x : Fin M.F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D.edgePt (M.t0 x) t = D.edgePt x (1 - t) := by
  let d := D.edgeDart x
  have hcol_d : D.col d = true := D.col_edgeDart x
  have hd0 : D.edgeDart (M.t0 x) = D.rev d := D.edgeDart_t0 x
  have hp1 := D.fPos_lt d
  have hp2 := D.fPos_lt (D.rev d)
  have h1 : (D.W (D.fIdx d).1)[D.fPos d]? = some ((D.eIdx d).1, D.eSign d) := by
    rw [D.W_getElem?_eq _ hp1, D.dart_fPos_of_col hcol_d]
  have h2 : (D.W (D.fIdx (D.rev d)).1)[D.fPos (D.rev d)]? = some ((D.eIdx d).1, !D.eSign d) := by
    rw [D.W_getElem?_eq _ hp2, D.dart_fPos_of_col (by rw [D.col_rev, hcol_d]),
        D.eIdx_rev, D.eSign_rev hcol_d]
  have hne_pair : ((D.fIdx d).1, D.fPos d) ≠ ((D.fIdx (D.rev d)).1, D.fPos (D.rev d)) := by
    intro heq
    obtain ⟨hi_eq, hp_eq⟩ := Prod.mk.inj heq
    have hfin : D.fIdx d = D.fIdx (D.rev d) := Fin.ext hi_eq
    have hd_eq : d = D.rev d := by
      calc d = D.dart (D.fIdx d) (D.fPos d) := (D.dart_fPos_of_col hcol_d).symm
        _ = D.dart (D.fIdx (D.rev d)) (D.fPos (D.rev d)) := by rw [hfin, hp_eq]
        _ = D.rev d := D.dart_fPos_of_col (by rw [D.col_rev, hcol_d])
    exact D.rev_ne d hd_eq.symm
  have hflp : flp (D.eSign d) (!D.eSign d) (1 - t) = t := by
    cases D.eSign d <;> simp [flp]
  have hstp : Stp D.W (spt D.W (D.fIdx d).1 (D.fPos d) (1 - t))
      (spt D.W (D.fIdx (D.rev d)).1 (D.fPos (D.rev d)) t) :=
    stp_iff.mpr ⟨_, _, _, _, _, _, _, 1 - t, h1, h2, hne_pair,
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl, by rw [hflp]⟩
  show D.toSpace (spt D.W (D.fIdx (D.edgeDart (M.t0 x))).1 (D.fPos (D.edgeDart (M.t0 x))) t) =
    D.toSpace (spt D.W (D.fIdx d).1 (D.fPos d) (1 - t))
  rw [hd0]
  exact (presents_eq_of_stp D.presents hstp).symm

theorem continuous_edgePt (x : Fin M.F) : Continuous (D.edgePt x) := by
  let d := D.edgeDart x
  have hcont : Continuous fun t : ℝ => spt D.W (D.fIdx d).1 (D.fPos d) t := by
    unfold spt
    have := continuous_per (D.W (D.fIdx d).1).length
    fun_prop
  exact D.presents.1.comp_continuous hcont fun t =>
    (D.mem_dsk_iff _ _).mpr ⟨(D.fIdx d).2, (norm_per _ _).le⟩

theorem edgePt_ne_vPt (x : Fin M.F) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : Quot M.vStep) :
    D.edgePt x t ≠ D.vPt v := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep v
  intro heq
  let d := D.edgeDart x
  have hd_mem : spt D.W (D.fIdx d).1 (D.fPos d) t ∈ Dsk D.W :=
    (D.mem_dsk_iff _ _).mpr ⟨(D.fIdx d).2, (norm_per _ _).le⟩
  have hrel : PRel D.W (spt D.W (D.fIdx d).1 (D.fPos d) t) (D.corner y) :=
    (D.presents.2.2 _ hd_mem _ (D.corner_mem_dsk y)).mp heq
  have hp := D.fPos_lt d
  have h1 : (D.W (D.fIdx d).1)[D.fPos d]? = some ((D.eIdx d).1, D.eSign d) := by
    rw [D.W_getElem?_eq _ hp, D.dart_fPos_of_col (D.col_edgeDart x)]
  rcases PRel.eq_or_stp D.isPaired h1 ht hrel with hEq | hStp
  · rcases D.corner_eq_spt_iff hp ⟨ht.1.le, ht.2.le⟩ hEq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact lt_irrefl 0 ht.1
    · exact lt_irrefl 1 ht.2
  · obtain ⟨j, q, e', h2, hne, hEq⟩ := stp_of_side D.isPaired h1 ht hStp
    obtain ⟨_, _, hj, hq, -, -⟩ := D.partner_of_same_label h1 h2 hne
    have hflp_oo := flp_mem' (e := D.eSign d) (e' := e') ht
    rcases D.corner_eq_spt_iff hq ⟨hflp_oo.1.le, hflp_oo.2.le⟩ hEq with ⟨h0, -⟩ | ⟨h1', -⟩
    · exact (h0 ▸ hflp_oo.1).false
    · exact (h1' ▸ hflp_oo.2).false

theorem edgePt_eq_iff_of_Ioo (x y : Fin M.F) {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    D.edgePt x t = D.edgePt y s ↔
      M.SameEdge x y ∧ ((D.edgeDart x = D.edgeDart y ∧ t = s) ∨
        (D.edgeDart y = D.rev (D.edgeDart x) ∧ t = 1 - s)) := by
  let dx := D.edgeDart x
  let dy := D.edgeDart y
  have hcol_x : D.col dx = true := D.col_edgeDart x
  have hcol_y : D.col dy = true := D.col_edgeDart y
  have hx_mem : spt D.W (D.fIdx dx).1 (D.fPos dx) t ∈ Dsk D.W :=
    (D.mem_dsk_iff _ _).mpr ⟨(D.fIdx dx).2, (norm_per _ _).le⟩
  have hy_mem : spt D.W (D.fIdx dy).1 (D.fPos dy) s ∈ Dsk D.W :=
    (D.mem_dsk_iff _ _).mpr ⟨(D.fIdx dy).2, (norm_per _ _).le⟩
  constructor
  · intro heq
    have hrel := (D.presents.2.2 _ hx_mem _ hy_mem).mp heq
    have hpx := D.fPos_lt dx
    have hpy := D.fPos_lt dy
    have h1 : (D.W (D.fIdx dx).1)[D.fPos dx]? = some ((D.eIdx dx).1, D.eSign dx) := by
      rw [D.W_getElem?_eq _ hpx, D.dart_fPos_of_col hcol_x]
    rcases PRel.eq_or_stp D.isPaired h1 ht hrel with hEq | hStp
    · have hi : D.fIdx dy = D.fIdx dx := Fin.ext (congrArg Prod.fst hEq)
      have hper : per (D.W (D.fIdx dy).1).length ((D.fPos dy : ℝ) + s) =
          per (D.W (D.fIdx dx).1).length ((D.fPos dx : ℝ) + t) := congrArg Prod.snd hEq
      rw [hi, D.W_length] at hper
      obtain ⟨hp_eq, hts⟩ := side_unique (hi ▸ hpy) hpx hs ⟨ht.1.le, ht.2.le⟩ hper
      have hd_eq : dx = dy := by
        calc dx = D.dart (D.fIdx dx) (D.fPos dx) := (D.dart_fPos_of_col hcol_x).symm
          _ = D.dart (D.fIdx dy) (D.fPos dy) := by rw [hi, hp_eq]
          _ = dy := D.dart_fPos_of_col hcol_y
      have hse : M.SameEdge x y :=
        (D.sameEdge_edgeDart x).trans (by rw [show D.edgeDart x = dy from hd_eq]; exact (D.sameEdge_edgeDart y).symm)
      exact ⟨hse, Or.inl ⟨hd_eq, hts.symm⟩⟩
    · obtain ⟨j, q, e', h2, hne, hEq⟩ := stp_of_side D.isPaired h1 ht hStp
      obtain ⟨_, _, hj, hq, hrev, he'⟩ := D.partner_of_same_label h1 h2 hne
      have hflp : flp (D.eSign dx) e' t = 1 - t := by rw [he']; cases D.eSign dx <;> simp [flp]
      rw [hflp] at hEq
      have hi : D.fIdx dy = ⟨j, hj⟩ := Fin.ext (congrArg Prod.fst hEq)
      have hper : per (D.W (D.fIdx dy).1).length ((D.fPos dy : ℝ) + s) =
          per (D.W j).length ((q : ℝ) + (1 - t)) := congrArg Prod.snd hEq
      rw [hi, D.W_length ⟨j, hj⟩] at hper
      obtain ⟨hp_eq, hts⟩ := side_unique (hi ▸ hpy) hq hs ⟨by linarith [ht.2], by linarith [ht.1]⟩ hper
      have hd_eq : dy = D.rev dx := by
        calc dy = D.dart (D.fIdx dy) (D.fPos dy) := (D.dart_fPos_of_col hcol_y).symm
          _ = D.dart ⟨j, hj⟩ q := by rw [hi, hp_eq]
          _ = D.rev (D.dart (D.fIdx dx) (D.fPos dx)) := hrev
          _ = D.rev dx := by rw [D.dart_fPos_of_col hcol_x]
      have hse : M.SameEdge x y :=
        (D.sameEdge_edgeDart x).trans ((D.sameEdge_rev dx).trans (by
          rw [show D.rev dx = dy from hd_eq.symm]; exact (D.sameEdge_edgeDart y).symm))
      exact ⟨hse, Or.inr ⟨hd_eq, by linarith⟩⟩
  · rintro ⟨_, ⟨hd_eq, rfl⟩ | ⟨hd_eq, rfl⟩⟩
    · show D.toSpace (spt D.W (D.fIdx (D.edgeDart x)).1 (D.fPos (D.edgeDart x)) t) =
        D.toSpace (spt D.W (D.fIdx (D.edgeDart y)).1 (D.fPos (D.edgeDart y)) t)
      rw [hd_eq]
    · have h0 := D.edgePt_t0 x (t := s) ⟨hs.1.le, hs.2.le⟩
      rw [← h0]
      show D.toSpace (spt D.W (D.fIdx (D.edgeDart (M.t0 x))).1 (D.fPos (D.edgeDart (M.t0 x))) s) =
        D.toSpace (spt D.W (D.fIdx dy).1 (D.fPos dy) s)
      rw [D.edgeDart_t0, ← hd_eq]

theorem edgePt_image_eq_of_sameEdge {x y : Fin M.F} (hse : M.SameEdge x y) :
    D.edgePt x '' Icc 0 1 = D.edgePt y '' Icc 0 1 := by
  rcases (M.sameEdge_iff D.hM).mp hse with rfl | rfl | rfl | rfl
  · rfl
  · ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by rw [D.edgePt_t0 x ⟨by linarith [ht.2], by linarith [ht.1]⟩]; ring_nf⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (D.edgePt_t0 x ht).symm⟩
  · simp only [D.edgePt_t2]
  · ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [D.edgePt_t0 (M.t2 x) ⟨by linarith [ht.2], by linarith [ht.1]⟩, D.edgePt_t2]; ring_nf
    · rintro ⟨t, ht, rfl⟩
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [D.edgePt_t0 (M.t2 x) ht, D.edgePt_t2]

theorem edgePt_injOn_Icc {x : Fin M.F} (hnl : ¬ M.SameVertex x (M.t0 x)) :
    InjOn (D.edgePt x) (Icc 0 1) := by
  intro t ht s hs heq
  by_cases ht0 : t = 0
  · subst ht0
    rw [D.edgePt_zero] at heq
    by_cases hs0 : s = 0
    · exact hs0.symm
    · by_cases hs1 : s = 1
      · subst hs1
        rw [D.edgePt_one] at heq
        exact absurd (D.vPt_injective heq) hnl
      · exact absurd heq.symm
          (D.edgePt_ne_vPt x ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ _)
  · by_cases ht1 : t = 1
    · subst ht1
      rw [D.edgePt_one] at heq
      by_cases hs0 : s = 0
      · subst hs0
        rw [D.edgePt_zero] at heq
        exact absurd (D.vPt_injective heq).symm hnl
      · by_cases hs1 : s = 1
        · exact hs1.symm
        · exact absurd heq.symm
            (D.edgePt_ne_vPt x ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ _)
    · have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      by_cases hs0 : s = 0
      · subst hs0; rw [D.edgePt_zero] at heq
        exact absurd heq (D.edgePt_ne_vPt x ht_oo _)
      · by_cases hs1 : s = 1
        · subst hs1; rw [D.edgePt_one] at heq
          exact absurd heq (D.edgePt_ne_vPt x ht_oo _)
        · have hs_oo : s ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
          rcases ((D.edgePt_eq_iff_of_Ioo x x ht_oo hs_oo).mp heq).2 with ⟨_, hts⟩ | ⟨hrev, _⟩
          · exact hts
          · exact absurd hrev.symm (D.rev_ne _)

theorem isLineWithEnds_edgeArc {x : Fin M.F} (hnl : ¬ M.SameVertex x (M.t0 x)) :
    IsLineWithEnds (D.edgePt x '' Icc 0 1) (D.vPt (Quot.mk M.vStep x))
      (D.vPt (Quot.mk M.vStep (M.t0 x))) := by
  let _ : T2Space D.Space := D.t2Space
  let f : unitInterval → D.edgePt x '' Icc 0 1 := fun t => ⟨D.edgePt x t.1, t.1, t.2, rfl⟩
  have hfc : Continuous f :=
    ((D.continuous_edgePt x).comp continuous_subtype_val).subtype_mk _
  have hfbij : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (D.edgePt_injOn_Icc hnl a.2 b.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨p, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  let e : unitInterval ≃ₜ D.edgePt x '' Icc 0 1 :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfbij)
  exact ⟨e, D.edgePt_zero x, D.edgePt_one x⟩

theorem edgeArc_inter_vPt_eq {x : Fin M.F} :
    (D.edgePt x '' Icc 0 1) ∩ range D.vPt =
      {D.vPt (Quot.mk M.vStep x), D.vPt (Quot.mk M.vStep (M.t0 x))} := by
  ext p
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, v, hv⟩
    by_cases ht0 : t = 0
    · left; rw [ht0, D.edgePt_zero]
    · by_cases ht1 : t = 1
      · right; rw [ht1, D.edgePt_one]; rfl
      · exact absurd hv.symm
          (D.edgePt_ne_vPt x ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩ v)
  · rintro (rfl | rfl)
    · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, D.edgePt_zero x⟩, _, rfl⟩
    · exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, D.edgePt_one x⟩, _, rfl⟩

theorem edgeArc_inter_subset_vPt {x y : Fin M.F} (hne : ¬ M.SameEdge x y) :
    (D.edgePt x '' Icc 0 1) ∩ (D.edgePt y '' Icc 0 1) ⊆ range D.vPt := by
  rintro p ⟨⟨t, ht, rfl⟩, ⟨s, hs, hEq⟩⟩
  by_cases ht0 : t = 0
  · exact ⟨_, (ht0 ▸ D.edgePt_zero x).symm⟩
  · by_cases ht1 : t = 1
    · exact ⟨_, (ht1 ▸ D.edgePt_one x).symm⟩
    · by_cases hs0 : s = 0
      · exact ⟨_, by rw [← hEq, hs0, D.edgePt_zero]⟩
      · by_cases hs1 : s = 1
        · exact ⟨_, by rw [← hEq, hs1, D.edgePt_one]⟩
        · have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          have hs_oo : s ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
          exact absurd ((D.edgePt_eq_iff_of_Ioo x y ht_oo hs_oo).mp hEq.symm).1 hne

theorem toSpace_lt_not_mem_edgeArc {i : ℕ} {z : ℂ} (hi : i < D.numF) (hz : ‖z‖ < 1)
    (x : Fin M.F) : D.toSpace (i, z) ∉ D.edgePt x '' Icc 0 1 := by
  rintro ⟨t, -, heq⟩
  let d := D.edgeDart x
  have h1 : (i, z) ∈ Dsk D.W := (D.mem_dsk_iff i z).mpr ⟨hi, hz.le⟩
  have h2 : spt D.W (D.fIdx d).1 (D.fPos d) t ∈ Dsk D.W :=
    (D.mem_dsk_iff _ _).mpr ⟨(D.fIdx d).2, (norm_per _ _).le⟩
  have hrel := (D.presents.2.2 _ h1 _ h2).mp heq.symm
  have hEq := PRel.eq_of_lt hrel hz
  have hn : ‖(spt D.W (D.fIdx d).1 (D.fPos d) t).2‖ = 1 := norm_per _ _
  rw [hEq] at hn
  exact hz.ne hn

end Core

end MapWordData

end

public section

namespace MapWordData

/-- Build `MapWordData M` from any closed orientable map `M`. -/
noncomputable def ofOrientable {M : Map} (hM : M.IsClosed) (hO : M.IsOrientable) : MapWordData M := by
  classical
  let col := hO.choose
  have hcol : ∀ x, col (M.t0 x) ≠ col x ∧ col (M.t1 x) ≠ col x ∧ col (M.t2 x) ≠ col x :=
    hO.choose_spec
  let fEquiv : Fin (Nat.card (Quot M.fStep)) ≃ Quot M.fStep := (Finite.equivFinOfCardEq rfl).symm
  have hf_ex : ∀ i, ∃ x : Fin M.F, Quot.mk M.fStep x = fEquiv i ∧ col x = true := by
    intro i
    obtain ⟨x, hx⟩ := Quot.exists_rep (fEquiv i)
    cases hcx : col x with
    | true => exact ⟨x, hx, hcx⟩
    | false =>
      refine ⟨M.t0 x, (M.sameFace_t0 x).symm.trans hx, ?_⟩
      have hne := (hcol x).1
      rw [hcx] at hne
      cases h0 : col (M.t0 x) <;> simp_all
  let eEquiv : Fin (Nat.card (Quot M.eStep)) ≃ Quot M.eStep := (Finite.equivFinOfCardEq rfl).symm
  have he_ex : ∀ k, ∃ x : Fin M.F, Quot.mk M.eStep x = eEquiv k ∧ col x = true := by
    intro k
    obtain ⟨x, hx⟩ := Quot.exists_rep (eEquiv k)
    cases hcx : col x with
    | true => exact ⟨x, hx, hcx⟩
    | false =>
      refine ⟨M.t0 x, (M.sameEdge_t0 x).symm.trans hx, ?_⟩
      have hne := (hcol x).1
      rw [hcx] at hne
      cases h0 : col (M.t0 x) <;> simp_all
  exact
    { hM := hM
      col := col
      hcol := hcol
      numF := Nat.card (Quot M.fStep)
      fEquiv := fEquiv
      fBase := fun i => (hf_ex i).choose
      hfBase_quot := fun i => (hf_ex i).choose_spec.1
      hfBase_col := fun i => (hf_ex i).choose_spec.2
      numE := Nat.card (Quot M.eStep)
      eEquiv := eEquiv
      eBase := fun k => (he_ex k).choose
      heBase_quot := fun k => (he_ex k).choose_spec.1
      heBase_col := fun k => (he_ex k).choose_spec.2 }

/-- Build `MapWordData M` from any closed sphere map `M` (`eulerChar = 2`). -/
noncomputable def ofSphere {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2) : MapWordData M :=
  ofOrientable hM (Map.isOrientable_of_eulerChar_eq_two hM hχ)

end MapWordData

end

end MinorDecomp
