module

public import MinorDecomp.Statement.Surface
public import MinorDecomp.Maps.KeepSurface
public import MinorDecomp.Plane.CycleSides
import MinorDecomp.Maps.BaseOps
import MinorDecomp.Maps.Faces
import MinorDecomp.Plane.EdgeOps
import MinorDecomp.Plane.NonAlternating
import MinorDecomp.Torso.AddChords
import MinorDecomp.Wram.FastArithHook

/-!
# Sphere map primitives for Claim 8.A and Lemma 8.3

This file provides reusable combinatorial map operations on `NodeMap`s (all preserving the surface,
in particular `eulerChar = 2`) used by Claim 8.A ("Drawing small pieces as stars",
`MinorDecomp/Society/Stars.lean`) and Lemma 8.3 (`MinorDecomp/Society/Disk.lean`):

* `NodeMap.addEdge`, `NodeMap.addLeaf`, `NodeMap.addLoop`, `NodeMap.relabel`: `NodeMap`-level
  wrappers around the surface-preserving operations of `MinorDecomp/Maps/KeepSurface.lean` and
  `BaseOps.lean`.
* `NodeMap.addLoop_appearsAround_all` and `NodeMap.addLoop_monogon_appearsAround_singleton`:
  inserting a loop at a corner creates a brand-new monogon face while preserving `AppearsAround` on
  every old face (including the face containing the corner).
* `NodeMap.addEdge_bigon_and_shrunk`: adding a parallel chord across a single step `(x, faceStep x)`
  splits off a fresh bigon face `[u, v]` while keeping a shrunk copy of the original face with the
  exact same cyclic sequence of vertex labels and a fresh boundary flag on the shrunk face.
* `NodeMap.addStarInFace`: given a simple face of length `r ≥ 2`, adds a fresh unlabeled hub vertex
  and `r` spokes inside the face, splitting it into `r` triangular wheel/star faces while leaving
  all other faces untouched.
* `NodeMap.addRimCycle`: given `M.AppearsAround f₀ ω` (`4 ≤ ω.length`, `ω.Nodup`), adds `ω.length`
  chords inside `f₀` to carve a shrunk simple face `f'` of exact length `ω.length` bounded solely
  by brand-new boundary cycle edges.
* `NodeMap.peelToConnectedSubgraph`: peels away all edges outside a nonempty connected kept edge
  set in a sphere `NodeMap` (via non-bridge and pendant `Map.deleteEdge`), leaving a sphere
  `NodeMap` whose flags are in bijection with the kept flags and whose kept faces are untouched.
-/

namespace MinorDecomp

private theorem peel_eqvGen_cls_eq {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hstep : ∀ a b, r a b → cls a = cls b) {a b : α} (h : Relation.EqvGen r a b) :
    cls a = cls b := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ hr => exact hstep _ _ hr

private theorem eqvGen_map_rel {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hstep : ∀ a b, r a b → s (f a) (f b)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (hstep _ _ hr)

private theorem faceStep_iterate_mod {M : Map} {f : Fin M.F} (n : ℕ) :
    M.faceStep^[n] f = M.faceStep^[n % M.faceLength f] f := by
  have hmul : ∀ q, M.faceStep^[M.faceLength f * q] f = f := by
    intro q; induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
      exact M.faceStep_iterate_faceLength f
  conv_lhs => rw [← Nat.div_add_mod n (M.faceLength f), add_comm]
  rw [Function.iterate_add_apply, hmul]

private theorem sameEdge_ext_old_iff {A : Map} {t1' : Fin (A.F + 4) → Fin (A.F + 4)} {a b : Fin A.F} :
    (Map.mk (A.F + 4) A.extT0 t1' A.extT2).SameEdge (A.oldFlag a) (A.oldFlag b) ↔
      A.SameEdge a b := by
  let B : Map := ⟨A.F + 4, A.extT0, t1', A.extT2⟩
  let cls : Fin (A.F + 4) → Option (Quot A.eStep) := fun z =>
    if h : z.1 < A.F then some (Quot.mk A.eStep ⟨z.1, h⟩) else none
  constructor
  · intro h
    have heq : cls (A.oldFlag a) = cls (A.oldFlag b) :=
      peel_eqvGen_cls_eq cls (fun u v huv => by
        rcases huv with rfl | rfl
        · rcases A.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (A.oldFlag w) = cls (A.extT0 (A.oldFlag w)); rw [Map.extT0_old]
            simp [cls, Map.oldFlag, w.2, (A.t0 w).2]; exact A.sameEdge_t0 w
          · change cls A.newFlag0 = cls (A.extT0 A.newFlag0); rw [Map.extT0_new0]
            simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls A.newFlag1 = cls (A.extT0 A.newFlag1); rw [Map.extT0_new1]
            simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls A.newFlag2 = cls (A.extT0 A.newFlag2); rw [Map.extT0_new2]
            simp [cls, Map.newFlag2, Map.newFlag3]
          · change cls A.newFlag3 = cls (A.extT0 A.newFlag3); rw [Map.extT0_new3]
            simp [cls, Map.newFlag2, Map.newFlag3]
        · rcases A.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (A.oldFlag w) = cls (A.extT2 (A.oldFlag w)); rw [Map.extT2_old]
            simp [cls, Map.oldFlag, w.2, (A.t2 w).2]; exact A.sameEdge_t2 w
          · change cls A.newFlag0 = cls (A.extT2 A.newFlag0); rw [Map.extT2_new0]
            simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls A.newFlag1 = cls (A.extT2 A.newFlag1); rw [Map.extT2_new1]
            simp [cls, Map.newFlag1, Map.newFlag3]
          · change cls A.newFlag2 = cls (A.extT2 A.newFlag2); rw [Map.extT2_new2]
            simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls A.newFlag3 = cls (A.extT2 A.newFlag3); rw [Map.extT2_new3]
            simp [cls, Map.newFlag1, Map.newFlag3]) (Map.sameEdge_iff_eqvGen.mp h)
    simp [cls, Map.oldFlag, a.2, b.2] at heq; exact heq
  · intro h
    exact Map.sameEdge_iff_eqvGen.mpr (eqvGen_map_rel A.oldFlag (fun u v huv => by
      rcases huv with rfl | rfl
      · exact Or.inl (Map.extT0_old A u).symm
      · exact Or.inr (Map.extT2_old A u).symm) (Map.sameEdge_iff_eqvGen.mp h))

private theorem not_sameEdge_ext_new_old {A : Map} {t1' : Fin (A.F + 4) → Fin (A.F + 4)}
    (w : Fin (A.F + 4)) (hw : A.F ≤ w.1) (z : Fin A.F) :
    ¬ (Map.mk (A.F + 4) A.extT0 t1' A.extT2).SameEdge w (A.oldFlag z) := by
  let B : Map := ⟨A.F + 4, A.extT0, t1', A.extT2⟩
  let cls : Fin (A.F + 4) → Bool := fun u => decide (u.1 < A.F)
  intro h
  have heq : cls w = cls (A.oldFlag z) :=
    peel_eqvGen_cls_eq cls (fun u v huv => by
      rcases huv with rfl | rfl
      · rcases A.cases_add4 u with ⟨q, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (A.oldFlag q) = cls (A.extT0 (A.oldFlag q)); rw [Map.extT0_old]
          simp [cls, Map.oldFlag, q.2, (A.t0 q).2]
        · change cls A.newFlag0 = cls (A.extT0 A.newFlag0); rw [Map.extT0_new0]
          simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls A.newFlag1 = cls (A.extT0 A.newFlag1); rw [Map.extT0_new1]
          simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls A.newFlag2 = cls (A.extT0 A.newFlag2); rw [Map.extT0_new2]
          simp [cls, Map.newFlag2, Map.newFlag3]
        · change cls A.newFlag3 = cls (A.extT0 A.newFlag3); rw [Map.extT0_new3]
          simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases A.cases_add4 u with ⟨q, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (A.oldFlag q) = cls (A.extT2 (A.oldFlag q)); rw [Map.extT2_old]
          simp [cls, Map.oldFlag, q.2, (A.t2 q).2]
        · change cls A.newFlag0 = cls (A.extT2 A.newFlag0); rw [Map.extT2_new0]
          simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls A.newFlag1 = cls (A.extT2 A.newFlag1); rw [Map.extT2_new1]
          simp [cls, Map.newFlag1, Map.newFlag3]
        · change cls A.newFlag2 = cls (A.extT2 A.newFlag2); rw [Map.extT2_new2]
          simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls A.newFlag3 = cls (A.extT2 A.newFlag3); rw [Map.extT2_new3]
          simp [cls, Map.newFlag1, Map.newFlag3]) (Map.sameEdge_iff_eqvGen.mp h)
  simp [cls, Map.oldFlag, z.2, show ¬ w.1 < A.F by omega] at heq

private theorem sameEdge_ext_new1_new {A : Map} {t1' : Fin (A.F + 4) → Fin (A.F + 4)}
    (w : Fin (A.F + 4)) (hw : A.F ≤ w.1) :
    (Map.mk (A.F + 4) A.extT0 t1' A.extT2).SameEdge A.newFlag1 w := by
  let B : Map := ⟨A.F + 4, A.extT0, t1', A.extT2⟩
  rcases A.cases_add4 w with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
  · exfalso; have := z.2; simp [Map.oldFlag] at hw; omega
  · exact (B.sameEdge_t0 A.newFlag1).trans (by rw [show B.t0 A.newFlag1 = A.newFlag0 from A.extT0_new1])
  · exact B.sameEdge_refl _
  · exact ((B.sameEdge_t0 A.newFlag1).trans
      (by rw [show B.t0 A.newFlag1 = A.newFlag0 from A.extT0_new1])).trans
      ((B.sameEdge_t2 A.newFlag0).trans
        (by rw [show B.t2 A.newFlag0 = A.newFlag2 from A.extT2_new0]))
  · exact (B.sameEdge_t2 A.newFlag1).trans (by rw [show B.t2 A.newFlag1 = A.newFlag3 from A.extT2_new1])

/-! ## Basic `NodeMap` wrappers for `addEdge`, `addLeaf`, `addLoop`, `relabel` -/

@[expose] public section

/-- Add an edge inside a face of `M` between corners `x` and `y` (`NodeMap` version). -/
abbrev NodeMap.addEdge (M : NodeMap) (x y : Fin M.F) : NodeMap where
  toMap := M.toMap.addEdge x y
  lab z :=
    if h : z.1 < M.F then M.lab ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
    else M.lab y

/-- Add a fresh unlabeled leaf vertex inside the face of `x`, joined to corner `x`. -/
abbrev NodeMap.addLeaf (M : NodeMap) (x : Fin M.F) : NodeMap where
  toMap := M.toMap.addLeaf x
  lab z :=
    if h : z.1 < M.F then M.lab ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
    else none

/-- Add an untwisted loop at corner `x` inside its face. -/
abbrev NodeMap.addLoop (M : NodeMap) (x : Fin M.F) : NodeMap where
  toMap := M.toMap.addLoop x
  lab z := if h : z.1 < M.F then M.lab ⟨z.1, h⟩ else M.lab x

/-- Relabel all node labels of `M` via a function `f : ℕ → ℕ`. -/
abbrev NodeMap.relabel (M : NodeMap) (f : ℕ → ℕ) : NodeMap where
  toMap := M.toMap
  lab z := (M.lab z).map f

end

private abbrev NodeMap.toDummyBase (M : NodeMap) : BaseMap := ⟨M, fun _ => false⟩

private theorem NodeMap.toDummyBase_isValid {M : NodeMap} (hM : M.IsValid) :
    M.toDummyBase.IsValid :=
  ⟨hM, (fun _ => ⟨rfl, rfl⟩), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

public section

theorem NodeMap.addEdge_isValid {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) : (M.addEdge x y).IsValid :=
  (BaseMap.addEdge_isValid (M := M.toDummyBase) (M.toDummyBase_isValid hM) hxy hne).1

theorem NodeMap.addEdge_eulerChar {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) : (M.addEdge x y).eulerChar = M.eulerChar :=
  Map.eulerChar_addEdge hM.1 hxy hne

theorem NodeMap.addEdge_isNode_iff (M : NodeMap) (x y : Fin M.F) (v : ℕ) :
    (M.addEdge x y).IsNode v ↔ M.IsNode v :=
  BaseMap.addEdge_isNode_iff M.toDummyBase x y v

theorem NodeMap.addEdge_appearsAround_untouched {M : NodeMap} (hM : M.IsClosed) {x y f₀ : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hf : ¬ M.SameFace x f₀) {ω : List ℕ}
    (h : M.AppearsAround f₀ ω) : (M.addEdge x y).AppearsAround (M.oldFlag f₀) ω :=
  BaseMap.addEdge_appearsAround_untouched (M := M.toDummyBase) hM hxy hf h

theorem NodeMap.addLeaf_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) :
    (M.addLeaf x).IsValid :=
  (BaseMap.addLeaf_isValid (M := M.toDummyBase) (x := x) (M.toDummyBase_isValid hM)).1

theorem NodeMap.addLeaf_eulerChar {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) :
    (M.addLeaf x).eulerChar = M.eulerChar :=
  Map.eulerChar_addLeaf hM.1 x

theorem NodeMap.addLeaf_isNode_iff (M : NodeMap) (x : Fin M.F) (v : ℕ) :
    (M.addLeaf x).IsNode v ↔ M.IsNode v :=
  BaseMap.addLeaf_isNode_iff M.toDummyBase x v

theorem NodeMap.addLeaf_appearsAround_untouched {M : NodeMap} (hM : M.IsClosed) {x f₀ : Fin M.F}
    (hf : ¬ M.SameFace x f₀) {ω : List ℕ} (h : M.AppearsAround f₀ ω) :
    (M.addLeaf x).AppearsAround (M.oldFlag f₀) ω :=
  BaseMap.addLeaf_appearsAround_untouched (M := M.toDummyBase) hM hf h

theorem NodeMap.addLoop_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) :
    (M.addLoop x).IsValid :=
  (BaseMap.addLoop_isValid (M := M.toDummyBase) (x := x) (M.toDummyBase_isValid hM)).1

theorem NodeMap.addLoop_eulerChar {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) :
    (M.addLoop x).eulerChar = M.eulerChar :=
  Map.eulerChar_addLoop hM.1 x

theorem NodeMap.addLoop_isNode_iff (M : NodeMap) (x : Fin M.F) (v : ℕ) :
    (M.addLoop x).IsNode v ↔ M.IsNode v :=
  BaseMap.addLoop_isNode_iff M.toDummyBase x v

theorem NodeMap.addLoop_appearsAround_untouched {M : NodeMap} (hM : M.IsClosed) {x f₀ : Fin M.F}
    (hf : ¬ M.SameFace x f₀) {ω : List ℕ} (h : M.AppearsAround f₀ ω) :
    (M.addLoop x).AppearsAround (M.oldFlag f₀) ω :=
  BaseMap.addLoop_appearsAround_untouched (M := M.toDummyBase) hM hf h

theorem NodeMap.relabel_isValid {M : NodeMap} (hM : M.IsValid) {f : ℕ → ℕ}
    (hf : Function.Injective f) : (M.relabel f).IsValid := by
  refine ⟨hM.1, fun z => ⟨congrArg (Option.map f) (hM.2.1 z).1,
    congrArg (Option.map f) (hM.2.1 z).2⟩, ?_⟩
  intro a b v ha hb
  dsimp only [relabel] at ha hb
  cases hla : M.lab a with
  | none => simp [hla] at ha
  | some u₁ =>
    cases hlb : M.lab b with
    | none => simp [hlb] at hb
    | some u₂ =>
      simp only [hla, hlb, Option.map_some, Option.some.injEq] at ha hb
      have hu : u₁ = u₂ := hf (ha.trans hb.symm)
      exact hM.2.2 a b u₁ hla (hu ▸ hlb)

theorem NodeMap.relabel_isNode_iff (M : NodeMap) (f : ℕ → ℕ) (v : ℕ) :
    (M.relabel f).IsNode v ↔ ∃ u, M.IsNode u ∧ f u = v := by
  constructor
  · rintro ⟨z, hz⟩
    dsimp only [relabel] at hz
    cases hl : M.lab z with
    | none => simp [hl] at hz
    | some u =>
      simp only [hl, Option.map_some, Option.some.injEq] at hz
      exact ⟨u, ⟨z, hl⟩, hz⟩
  · rintro ⟨u, ⟨z, hz⟩, rfl⟩
    exact ⟨z, by simp [hz]⟩

theorem NodeMap.relabel_appearsAround {M : NodeMap} {f₀ : Fin M.F} {ω : List ℕ}
    (h : M.AppearsAround f₀ ω) (f : ℕ → ℕ) :
    (M.relabel f).AppearsAround f₀ (ω.map f) := by
  obtain ⟨r, hsf, pos, hsm, hlt, hlab⟩ := h
  refine ⟨r, hsf, fun i => pos ⟨i.1, by simpa using i.2⟩,
    fun i j hij => hsm (Fin.mk_lt_mk.mpr hij),
    fun i => hlt ⟨i.1, by simpa using i.2⟩, fun i => ?_⟩
  change (M.lab (M.faceStep^[pos ⟨i.1, _⟩] r)).map f = some (ω.map f)[i]
  rw [hlab ⟨i.1, by simpa using i.2⟩]
  simp

end

/-! ## `addLoop`: monogon face and `AppearsAround` on all old faces -/

public section

/-- The new monogon face `M.newFlag2` created by `M.addLoop x` is distinct from every old face. -/
theorem Map.addLoop_not_sameFace_new2_old {M : Map} (hM : M.IsClosed) (x u : Fin M.F) :
    ¬ (M.addLoop x).SameFace M.newFlag2 (M.oldFlag u) := by
  let cls : Fin (M.addLoop x).F → Bool := fun z => decide (z.1 = M.F + 2 ∨ z.1 = M.F + 3)
  intro h
  have heq : cls M.newFlag2 = cls (M.oldFlag u) :=
    peel_eqvGen_cls_eq cls (fun a b hab => by
      rcases hab with rfl | rfl
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (M.oldFlag w) = cls (M.extT0 (M.oldFlag w)); rw [Map.extT0_old]
          have h1 : w.1 < M.F := w.2; have h2 : (M.t0 w).1 < M.F := (M.t0 w).2
          simp [cls, Map.oldFlag, show w.1 ≠ M.F + 2 by omega, show w.1 ≠ M.F + 3 by omega,
            show (M.t0 w).1 ≠ M.F + 2 by omega, show (M.t0 w).1 ≠ M.F + 3 by omega]
        · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [Map.extT0_new0]
          simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [Map.extT0_new1]
          simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [Map.extT0_new2]
          simp [cls, Map.newFlag2, Map.newFlag3]
        · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [Map.extT0_new3]
          simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · have hlo : cls (M.oldFlag w) = false := by
            have := w.2; simp [cls, Map.oldFlag]; omega
          rw [hlo]
          by_cases h1 : w = x
          · have ht1 : (M.addLoop x).t1 (M.oldFlag w) = M.newFlag0 := by
              rw [h1]; simp [Map.addLoop, Map.oldFlag, Map.newFlag0, x.2]
            rw [ht1]; simp [cls, Map.newFlag0]
          · by_cases h2 : w = M.t1 x
            · have hne : M.t1 x ≠ x := hM.t1_ne x
              have ht1 : (M.addLoop x).t1 (M.oldFlag w) = M.newFlag1 := by
                rw [h2]; simp [Map.addLoop, Map.oldFlag, Map.newFlag1, (M.t1 x).2, hne]
              rw [ht1]; simp [cls, Map.newFlag1]
            · have ht1 : (M.addLoop x).t1 (M.oldFlag w) = M.oldFlag (M.t1 w) := by
                simp [Map.addLoop, Map.oldFlag, w.2, h1, h2]
              rw [ht1]; have := (M.t1 w).2; simp [cls, Map.oldFlag]; omega
        · have : (M.addLoop x).t1 M.newFlag0 = M.oldFlag x := by
            simp [Map.addLoop, Map.newFlag0, Map.oldFlag]
          rw [this]; have := x.2; simp [cls, Map.newFlag0, Map.oldFlag]; omega
        · have : (M.addLoop x).t1 M.newFlag1 = M.oldFlag (M.t1 x) := by
            simp [Map.addLoop, Map.newFlag1, Map.oldFlag]
          rw [this]; have := (M.t1 x).2; simp [cls, Map.newFlag1, Map.oldFlag]; omega
        · have : (M.addLoop x).t1 M.newFlag2 = M.newFlag3 := by
            simp [Map.addLoop, Map.newFlag2, Map.newFlag3]
          rw [this]; simp [cls, Map.newFlag2, Map.newFlag3]
        · have : (M.addLoop x).t1 M.newFlag3 = M.newFlag2 := by
            simp [Map.addLoop, Map.newFlag2, Map.newFlag3]
          rw [this]; simp [cls, Map.newFlag2, Map.newFlag3]) (Map.sameFace_iff_eqvGen.mp h)
  have hu := u.2
  simp [cls, Map.newFlag2, Map.oldFlag] at heq
  omega

/-- Adding a loop at `w` gives a monogon face `M.newFlag2` around which `[u]` (when `M.lab w = some u`)
and `[]` both appear. -/
theorem NodeMap.addLoop_monogon_appearsAround_singleton {M : NodeMap} (w : Fin M.F) {u : ℕ}
    (hw : M.lab w = some u) : (M.addLoop w).AppearsAround M.newFlag2 [u] := by
  refine ⟨M.newFlag2, (M.addLoop w).sameFace_refl _, fun _ => 0,
    fun i j hij => by
      exfalso
      have hi : i.1 < 1 := i.2
      have hj : j.1 < 1 := j.2
      exact absurd (Fin.ext (by omega)) (ne_of_lt hij),
    fun _ => by
      change 0 < (M.toMap.addLoop w).faceLength M.newFlag2
      rw [Map.faceLength_addLoop_monogon]; omega,
    fun i => by
      have hi : i.1 < 1 := i.2
      have hi0 : i.1 = 0 := by omega
      simp only [Fin.getElem_fin, hi0]
      simp [Map.newFlag2, hw]⟩

theorem NodeMap.addLoop_monogon_appearsAround_nil (M : NodeMap) (w : Fin M.F) :
    (M.addLoop w).AppearsAround M.newFlag2 [] :=
  ⟨M.newFlag2, (M.addLoop w).sameFace_refl _, Fin.elim0,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Adding a loop at any corner `w` preserves `AppearsAround` on EVERY old face `f`, including
when `M.SameFace w f`. -/
theorem NodeMap.addLoop_appearsAround_all {M : NodeMap} (hM : M.IsValid) (w f : Fin M.F)
    {ω : List ℕ} (h : M.AppearsAround f ω) :
    (M.addLoop w).AppearsAround (M.oldFlag f) ω := by
  by_cases hwf : M.SameFace w f
  · -- Extract witness `(r, pos)` for `M.AppearsAround f ω`.
    obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := h
    have hM' : (M.addLoop w).IsValid := M.addLoop_isValid hM w
    have hwr : M.SameFace w r := hwf.trans hfr
    let L := M.faceLength r
    have hLpos : 0 < L := hM.1.faceLength_pos r
    have hL_eq : M.faceLength w = L := (hM.1.faceLength_eq_of_sameFace hwr).symm
    have hL'_eq : (M.addLoop w).faceLength (M.oldFlag r) = L + 1 := by
      have hsf' : (M.addLoop w).SameFace (M.oldFlag w) (M.oldFlag r) :=
        (Map.sameFace_addLoop_old_iff hM.1 w).mpr hwr
      rw [hM'.1.faceLength_eq_of_sameFace hsf', Map.faceLength_addLoop hM.1 w, hL_eq]
    -- Helper: at any `u` with `M.t0 u ≠ w ∧ M.t0 u ≠ M.t1 w`, `(M.addLoop w).faceStep (oldFlag u) = oldFlag (M.faceStep u)`.
    have hstep_other : ∀ u : Fin M.F, M.t0 u ≠ w → M.t0 u ≠ M.t1 w →
        (M.addLoop w).faceStep (M.oldFlag u) = M.oldFlag (M.faceStep u) := by
      intro u h1 h2
      change (M.addLoop w).t1 (M.extT0 (M.oldFlag u)) = M.oldFlag (M.t1 (M.t0 u))
      rw [Map.extT0_old]
      simp [NodeMap.addLoop, Map.addLoop, Map.oldFlag, (M.t0 u).2, h1, h2]
    -- Split by whether `w` or `M.t0 w` is in `r`'s `faceStep`-orbit!
    have hex_split : ∃ s < L,
        (∀ j ≤ s, (M.addLoop w).faceStep^[j] (M.oldFlag r) = M.oldFlag (M.faceStep^[j] r)) ∧
        (∀ j, s < j → j < L →
          (M.addLoop w).faceStep^[j + 1] (M.oldFlag r) = M.oldFlag (M.faceStep^[j] r)) := by
      rcases (hM.1.sameFace_iff_orbits (x := r) (y := w)).mp hwr.symm with ⟨d0, hd0⟩ | ⟨d0, hd0⟩
      · -- `M.faceStep^[d] r = w` for `d := d0 % L < L`; insertion occurs after `s := (d + L - 1) % L`!
        let d := d0 % L
        have hd_lt : d < L := Nat.mod_lt d0 hLpos
        have hd_eq : M.faceStep^[d] r = w := by rw [← faceStep_iterate_mod d0]; exact hd0
        let s := (d + L - 1) % L
        have hs_lt : s < L := Nat.mod_lt _ hLpos
        have hts : M.t0 (M.faceStep^[s] r) = M.t1 w := by
          have hs1 : M.faceStep^[s + 1] r = w := by
            rw [faceStep_iterate_mod (s + 1), show M.faceLength r = L from rfl]
            have hmod : (s + 1) % L = d := by
              dsimp only [s]
              by_cases hd0' : d = 0
              · rw [hd0', Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
                  show L - 1 + 1 = L by omega, Nat.mod_self]
              · have hsub : d + L - 1 = (d - 1) + L := by omega
                rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : d - 1 < L),
                  show d - 1 + 1 = d by omega, Nat.mod_eq_of_lt hd_lt]
            rw [hmod]; exact hd_eq
          rw [Function.iterate_succ_apply'] at hs1
          exact hM.1.t1_injective (by rw [hM.1.t1_t1]; exact hs1)
        have hother : ∀ j < L, j ≠ s → M.t0 (M.faceStep^[j] r) ≠ w ∧ M.t0 (M.faceStep^[j] r) ≠ M.t1 w := by
          intro j hj hjs
          refine ⟨fun h => ?_, fun h => hjs ?_⟩
          · have h1 : M.SameFaceOrbit r (M.t0 w) :=
              ⟨j, hM.1.t0_injective (by rw [h, hM.1.t0_t0])⟩
            have h2 : M.SameFaceOrbit (M.t0 w) (M.t0 r) :=
              hM.1.sameFaceOrbit_t0_iff.mpr (by rw [hM.1.t0_t0]; exact hM.1.sameFaceOrbit_symm ⟨d, hd_eq⟩)
            exact hM.1.not_sameFaceOrbit_t0 r (Map.sameFaceOrbit_trans h1 h2)
          have h1 : M.faceStep^[j] r = M.faceStep^[s] r := hM.1.t0_injective (h.trans hts.symm)
          exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hj hs_lt).mp h1
        have hpref : ∀ j ≤ s, (M.addLoop w).faceStep^[j] (M.oldFlag r) = M.oldFlag (M.faceStep^[j] r) := by
          intro j hj
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [Function.iterate_succ_apply', ih (by omega),
              hstep_other _ (hother j (by omega) (by omega)).1 (hother j (by omega) (by omega)).2,
              Function.iterate_succ_apply']
        refine ⟨s, hs_lt, hpref, fun j hjs hjL => ?_⟩
        -- At `j = s + 1`, step twice: `oldFlag (faceStep^[s] r) → newFlag1 → oldFlag w = oldFlag (faceStep^[s + 1] r)`!
        have hs1 : (M.addLoop w).faceStep^[s + 2] (M.oldFlag r) = M.oldFlag (M.faceStep^[s + 1] r) := by
          have hA : (M.addLoop w).faceStep^[s + 1] (M.oldFlag r) = M.newFlag1 := by
            rw [Function.iterate_succ_apply', hpref s le_rfl]
            change (M.addLoop w).t1 (M.extT0 (M.oldFlag (M.faceStep^[s] r))) = M.newFlag1
            rw [Map.extT0_old, hts]
            have hne := hM.1.t1_ne w
            simp [NodeMap.addLoop, Map.addLoop, Map.oldFlag, Map.newFlag1, (M.t1 w).2, hne]
          rw [Function.iterate_succ_apply', hA]
          have hB : (M.addLoop w).faceStep M.newFlag1 = M.oldFlag w := by
            change (M.addLoop w).t1 (M.extT0 M.newFlag1) = M.oldFlag w
            rw [Map.extT0_new1]; simp [NodeMap.addLoop, Map.addLoop, Map.newFlag0, Map.oldFlag]
          rw [hB, Function.iterate_succ_apply']
          change M.oldFlag w = M.oldFlag (M.t1 (M.t0 (M.faceStep^[s] r)))
          rw [hts, hM.1.t1_t1]
        have hind : ∀ t, s + 1 + t < L →
            (M.addLoop w).faceStep^[s + 2 + t] (M.oldFlag r) = M.oldFlag (M.faceStep^[s + 1 + t] r) := by
          intro t; induction t with
          | zero => intro _; exact hs1
          | succ t iht =>
            intro ht
            rw [show s + 2 + (t + 1) = (s + 2 + t) + 1 by omega, Function.iterate_succ_apply',
              iht (by omega),
              hstep_other _ (hother (s + 1 + t) (by omega) (by omega)).1
                (hother (s + 1 + t) (by omega) (by omega)).2]
            rw [show s + 1 + (t + 1) = (s + 1 + t) + 1 by omega, Function.iterate_succ_apply']
        have := hind (j - (s + 1)) (by omega)
        rwa [show s + 2 + (j - (s + 1)) = j + 1 by omega, show s + 1 + (j - (s + 1)) = j by omega] at this
      · -- `M.faceStep^[s] r = M.t0 w` for `s := d0 % L < L`; insertion occurs right after `s`!
        obtain ⟨d0', hd0'⟩ := hM.1.sameFaceOrbit_t0_iff.mp ⟨d0, hd0⟩
        let s := d0' % L
        have hs_lt : s < L := Nat.mod_lt d0' hLpos
        have hs_eq : M.faceStep^[s] r = M.t0 w := by rw [← faceStep_iterate_mod d0']; exact hd0'
        have hts : M.t0 (M.faceStep^[s] r) = w := by rw [hs_eq, hM.1.t0_t0]
        have hother : ∀ j < L, j ≠ s → M.t0 (M.faceStep^[j] r) ≠ w ∧ M.t0 (M.faceStep^[j] r) ≠ M.t1 w := by
          intro j hj hjs
          refine ⟨fun h => hjs ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hj hs_lt).mp
              (hM.1.t0_injective (h.trans hts.symm))),
            fun h => hM.1.not_sameFaceOrbit_t0 r ?_⟩
          have h1 : M.faceStep^[j + 1] r = w := by
            rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = w; rw [h, hM.1.t1_t1]
          exact Map.sameFaceOrbit_trans ⟨j + 1, h1⟩ (hM.1.sameFaceOrbit_t0_iff.mp (hM.1.sameFaceOrbit_symm ⟨s, hs_eq⟩))
        have hpref : ∀ j ≤ s, (M.addLoop w).faceStep^[j] (M.oldFlag r) = M.oldFlag (M.faceStep^[j] r) := by
          intro j hj
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [Function.iterate_succ_apply', ih (by omega),
              hstep_other _ (hother j (by omega) (by omega)).1 (hother j (by omega) (by omega)).2,
              Function.iterate_succ_apply']
        refine ⟨s, hs_lt, hpref, fun j hjs hjL => ?_⟩
        have hs1 : (M.addLoop w).faceStep^[s + 2] (M.oldFlag r) = M.oldFlag (M.faceStep^[s + 1] r) := by
          have hA : (M.addLoop w).faceStep^[s + 1] (M.oldFlag r) = M.newFlag0 := by
            rw [Function.iterate_succ_apply', hpref s le_rfl]
            change (M.addLoop w).t1 (M.extT0 (M.oldFlag (M.faceStep^[s] r))) = M.newFlag0
            rw [Map.extT0_old, hts]
            simp [NodeMap.addLoop, Map.addLoop, Map.oldFlag, Map.newFlag0, w.2]
          rw [Function.iterate_succ_apply', hA]
          have hB : (M.addLoop w).faceStep M.newFlag0 = M.oldFlag (M.t1 w) := by
            change (M.addLoop w).t1 (M.extT0 M.newFlag0) = M.oldFlag (M.t1 w)
            rw [Map.extT0_new0]; simp [NodeMap.addLoop, Map.addLoop, Map.newFlag1, Map.oldFlag]
          rw [hB, Function.iterate_succ_apply']
          change M.oldFlag (M.t1 w) = M.oldFlag (M.t1 (M.t0 (M.faceStep^[s] r)))
          rw [hts]
        have hind : ∀ t, s + 1 + t < L →
            (M.addLoop w).faceStep^[s + 2 + t] (M.oldFlag r) = M.oldFlag (M.faceStep^[s + 1 + t] r) := by
          intro t; induction t with
          | zero => intro _; exact hs1
          | succ t iht =>
            intro ht
            rw [show s + 2 + (t + 1) = (s + 2 + t) + 1 by omega, Function.iterate_succ_apply',
              iht (by omega),
              hstep_other _ (hother (s + 1 + t) (by omega) (by omega)).1
                (hother (s + 1 + t) (by omega) (by omega)).2]
            rw [show s + 1 + (t + 1) = (s + 1 + t) + 1 by omega, Function.iterate_succ_apply']
        have := hind (j - (s + 1)) (by omega)
        rwa [show s + 2 + (j - (s + 1)) = j + 1 by omega, show s + 1 + (j - (s + 1)) = j by omega] at this
    obtain ⟨s, hs_lt, hpref, hsuf⟩ := hex_split
    refine ⟨M.oldFlag r, (Map.sameFace_addLoop_old_iff hM.1 w).mpr hfr,
      fun i => if pos i ≤ s then pos i else pos i + 1, ?_, ?_, ?_⟩
    · intro i j hij
      have hlt_ij : pos i < pos j := hsm hij
      dsimp only; split_ifs <;> omega
    · intro i; rw [hL'_eq]; have := hlt i; dsimp only; split_ifs <;> omega
    · intro i; dsimp only
      by_cases hi : pos i ≤ s
      · simp only [hi, ↓reduceIte]
        exact (congrArg (M.addLoop w).lab (hpref (pos i) hi)).trans
          (by simp [Map.oldFlag, (M.faceStep^[pos i] r).2, hlab i])
      · simp only [hi, ↓reduceIte]
        exact (congrArg (M.addLoop w).lab (hsuf (pos i) (by omega) (hlt i))).trans
          (by simp [Map.oldFlag, (M.faceStep^[pos i] r).2, hlab i])
  · exact M.addLoop_appearsAround_untouched hM.1 hwf h

end

/-! ## `addEdge`: splitting a face and peeling bigons -/

public section

/-- In `M.addEdge x y` (`M.SameFaceOrbit x y`, `x ≠ y`), the two newly split faces at `M.oldFlag x`
and `M.oldFlag y` are distinct faces, and `M.newFlag2` lies on the `M.oldFlag y` face. -/
theorem Map.addEdge_not_sameFace_left_right {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    ¬ (M.addEdge x y).SameFace (M.oldFlag x) (M.oldFlag y) ∧
    (M.addEdge x y).SameFace (M.oldFlag y) M.newFlag2 := by
  have ⟨k0, hk0⟩ := hxy
  let L := M.faceLength x
  have hLpos : 0 < L := hM.faceLength_pos x
  let k := k0 % L
  have hk_lt : k < L := Nat.mod_lt k0 hLpos
  have hky : M.faceStep^[k] x = y := by rw [← faceStep_iterate_mod k0]; exact hk0
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h => hne (by simpa [h] using hky)
  obtain ⟨hprefL, hLk, hLk1, _, hRL, _⟩ := Map.addEdge_faceStep_prefix hM hxy hne hk_lt hky
  have hM' := Map.addEdge_isClosed hM hxy hne
  have hsf_new2 : (M.addEdge x y).SameFace (M.oldFlag y) M.newFlag2 := by
    rw [← hRL]; exact (M.addEdge x y).sameFace_faceStep_iterate _ _
  refine ⟨?_, hsf_new2⟩
  intro hsf
  have hperL : ∀ n, (M.addEdge x y).faceStep^[n] (M.oldFlag x) =
      (M.addEdge x y).faceStep^[n % (k + 1)] (M.oldFlag x) := by
    intro n
    have hmul : ∀ q, (M.addEdge x y).faceStep^[(k + 1) * q] (M.oldFlag x) = M.oldFlag x := by
      intro q; induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hLk1]
    conv_lhs => rw [← Nat.div_add_mod n (k + 1), add_comm]
    rw [Function.iterate_add_apply, hmul]
  rcases (hM'.sameFace_iff_orbits (x := M.oldFlag x) (y := M.oldFlag y)).mp hsf with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [hperL n] at hn
    let r := n % (k + 1)
    have hr : r < k + 1 := Nat.mod_lt n (by omega)
    by_cases hrk : r = k
    · change (M.addEdge x y).faceStep^[r] (M.oldFlag x) = M.oldFlag y at hn
      rw [hrk, hLk] at hn
      exact M.oldFlag_ne_newFlag1 y hn.symm
    · change (M.addEdge x y).faceStep^[r] (M.oldFlag x) = M.oldFlag y at hn
      rw [hprefL r (by omega)] at hn
      have hEq : M.faceStep^[r] x = M.faceStep^[k] x := (M.oldFlag_injective hn).trans hky.symm
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : r < L) hk_lt).mp hEq
      omega
  · obtain ⟨m, hm⟩ := hM'.sameFaceOrbit_t0_iff.mp ⟨n, hn⟩
    rw [hperL m] at hm
    change (M.addEdge x y).faceStep^[m % (k + 1)] (M.oldFlag x) = M.extT0 (M.oldFlag y) at hm
    rw [Map.extT0_old] at hm
    let r := m % (k + 1)
    have hr : r < k + 1 := Nat.mod_lt m (by omega)
    by_cases hrk : r = k
    · change (M.addEdge x y).faceStep^[r] (M.oldFlag x) = M.oldFlag (M.t0 y) at hm
      rw [hrk, hLk] at hm
      exact M.oldFlag_ne_newFlag1 (M.t0 y) hm.symm
    · change (M.addEdge x y).faceStep^[r] (M.oldFlag x) = M.oldFlag (M.t0 y) at hm
      rw [hprefL r (by omega)] at hm
      have hEq : M.faceStep^[r] x = M.t0 y := M.oldFlag_injective hm
      have : M.SameFaceOrbit x (M.t0 x) :=
        Map.sameFaceOrbit_trans ⟨r, hEq⟩
          (hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact hM.sameFaceOrbit_symm hxy))
      exact hM.not_sameFaceOrbit_t0 x this

/-- Peeling a thin bigon along a single face step `(x, y)` (`y = M.faceStep x`, `M.lab x = some u`,
`M.lab y = some v`, `u ≠ v`). -/
theorem NodeMap.addEdge_bigon_and_shrunk {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    {u v : ℕ} (hu : M.lab x = some u) (hv : M.lab (M.faceStep x) = some v) (huv : u ≠ v) :
    let y := M.faceStep x
    let M' := M.addEdge x y
    M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ a, M'.IsNode a ↔ M.IsNode a) ∧
    M'.AppearsAround (M.oldFlag x) [u, v] ∧
    ¬ M'.SameFace (M.oldFlag x) (M.oldFlag y) ∧
    M'.SameFace (M.oldFlag y) M.newFlag2 ∧
    M'.faceStep M.newFlag2 = M.oldFlag y ∧
    M'.lab M.newFlag2 = some u ∧
    M'.lab (M'.t0 M.newFlag2) = some v ∧
    (∀ ω : List ℕ, M.AppearsAround x ω → M'.AppearsAround (M.oldFlag y) ω) ∧
    (∀ f : Fin M.F, ¬ M.SameFace x f →
      ¬ M'.SameFace (M.oldFlag x) (M.oldFlag f) ∧
      ¬ M'.SameFace (M.oldFlag y) (M.oldFlag f) ∧
      ∀ ω, M.AppearsAround f ω → M'.AppearsAround (M.oldFlag f) ω) := by
  intro y M'
  have hxy : M.SameFaceOrbit x y := ⟨1, rfl⟩
  have hne : x ≠ y := fun h => huv (Option.some.inj (hu.symm.trans ((congrArg M.lab h).trans hv)))
  have hLgt1 : 1 < M.faceLength x := by
    have hpos := hM.1.faceLength_pos x
    by_contra hle
    have h1 : M.faceLength x = 1 := by omega
    have hfix : M.faceStep x = x := by
      have := M.faceStep_iterate_faceLength x
      rwa [h1, Function.iterate_one] at this
    exact hne hfix.symm
  obtain ⟨_, hL1, _, hprefR, hRL, hRL1⟩ :=
    Map.addEdge_faceStep_prefix hM.1 hxy hne hLgt1 rfl
  obtain ⟨hflL, hflR⟩ := Map.faceLength_addEdge hM.1 hxy hne hLgt1 rfl
  obtain ⟨hneq_lr, hsf_y2⟩ := Map.addEdge_not_sameFace_left_right hM.1 hxy hne
  have hM'v : M'.IsValid := M.addEdge_isValid hM hxy hne
  have hstep_new2 : M'.faceStep M.newFlag2 = M.oldFlag y := by
    have h1 : M'.faceStep^[M.faceLength x - 1 + 1] (M.oldFlag y) = M.oldFlag y := hRL1
    rw [Function.iterate_succ_apply', hRL] at h1
    exact h1
  -- Show that `M'.faceStep^[j] M.newFlag2` has the EXACT SAME label as `M.faceStep^[j] x` for all `j`!
  let L := M.faceLength x
  have hfl_new2 : M'.faceLength M.newFlag2 = L := by
    have := hM'v.1.faceLength_eq_of_sameFace hsf_y2
    rw [this, hflR]; dsimp only [L]; omega
  have hiter_new2 : ∀ j < L, M'.lab (M'.faceStep^[j] M.newFlag2) = M.lab (M.faceStep^[j] x) := by
    intro j hj
    cases j with
    | zero => simp [M', Map.newFlag2]
    | succ j =>
      rw [Function.iterate_succ_apply, hstep_new2, hprefR j (by omega)]
      simp only [M', Map.oldFlag, (M.faceStep^[1 + j] x).2, ↓reduceDIte]
      rw [show 1 + j = j + 1 by omega]
  have hiter_new2_all : ∀ j : ℕ, M'.lab (M'.faceStep^[j] M.newFlag2) = M.lab (M.faceStep^[j] x) := by
    intro j
    rw [faceStep_iterate_mod (M := M'.toMap) j, faceStep_iterate_mod (M := M.toMap) j, hfl_new2]
    exact hiter_new2 (j % L) (Nat.mod_lt j (by omega))
  -- Helper: forward-orbit `AppearsAround` transfers directly!
  have happ_fwd : ∀ (ω : List ℕ) (r : Fin M.F), M.SameFaceOrbit x r →
      (∃ pos : Fin ω.length → ℕ, StrictMono pos ∧ (∀ i, pos i < M.faceLength r) ∧
        ∀ i, M.lab (M.faceStep^[pos i] r) = some ω[i]) →
      M'.AppearsAround (M.oldFlag y) ω := by
    rintro ω r ⟨d, rfl⟩ ⟨pos, hsm, hlt, hlab⟩
    have hflr : M.faceLength (M.faceStep^[d] x) = L :=
      hM.1.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate x d)
    let r' := M'.faceStep^[d] M.newFlag2
    have hsfr' : M'.SameFace (M.oldFlag y) r' := hsf_y2.trans (M'.sameFace_faceStep_iterate M.newFlag2 d)
    have hflr' : M'.faceLength r' = L :=
      (hM'v.1.faceLength_eq_of_sameFace hsfr').trans (by rw [hflR]; dsimp only [L]; omega)
    refine ⟨r', hsfr', pos, hsm, fun i => by rw [hflr', ← hflr]; exact hlt i, fun i => ?_⟩
    dsimp only [r']
    rw [← Function.iterate_add_apply, hiter_new2_all, Function.iterate_add_apply]
    exact hlab i
  refine ⟨hM'v, M.addEdge_eulerChar hM hxy hne, M.addEdge_isNode_iff x y, ?_,
    hneq_lr, hsf_y2, hstep_new2,
    by simp [M', Map.newFlag2, hu],
    by change M'.lab (M.extT0 M.newFlag2) = some v; rw [Map.extT0_new2]; simp [M', Map.newFlag3]; exact hv,
    ?_, ?_⟩
  · -- Bigon `[u, v]` around `M.oldFlag x`
    refine ⟨M.oldFlag x, M'.sameFace_refl _, fun i => i.1,
      fun i j hij => hij, fun i => by rw [hflL]; have hi : i.1 < 2 := i.2; omega, fun i => ?_⟩
    rcases i with ⟨i, hi⟩
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · simp [M', Map.oldFlag, x.2, hu]
    · simp only [Function.iterate_one]; rw [show M'.faceStep (M.oldFlag x) = M.newFlag1 from hL1]
      simp [M', Map.newFlag1]; exact hv
  · -- Shrunk face `M.oldFlag y` preserves `AppearsAround x ω` (handling both orientations!)
    intro ω hω
    obtain ⟨r, hxr, pos, hsm, hlt, hlab⟩ := hω
    rcases (hM.1.sameFace_iff_orbits (x := x) (y := r)).mp hxr with horb | horb
    · exact happ_fwd ω r horb ⟨pos, hsm, hlt, hlab⟩
    · let Lr := M.faceLength r
      have hLr_pos : 0 < Lr := hM.1.faceLength_pos r
      let r1 := M.t1 (M.faceStep^[Lr - 1] r)
      have horb1 : M.SameFaceOrbit x r1 := by
        have h1 : M.SameFaceOrbit (M.t0 x) (M.faceStep^[Lr - 1] r) :=
          Map.sameFaceOrbit_trans horb ⟨Lr - 1, rfl⟩
        have h2 : M.SameFaceOrbit x (M.t0 (M.faceStep^[Lr - 1] r)) :=
          hM.1.sameFaceOrbit_t0_iff.mp h1
        have h4 : M.SameFaceOrbit (M.t0 (M.faceStep^[Lr - 1] r)) r1 :=
          hM.1.sameFaceOrbit_t0_t1 (M.faceStep^[Lr - 1] r)
        exact Map.sameFaceOrbit_trans h2 h4
      have hLr1 : M.faceLength r1 = Lr :=
        hM.1.faceLength_eq_of_sameFace ((M.sameFace_faceStep_iterate r (Lr - 1)).trans (M.sameFace_t1 _))
      have hrev_y : M'.AppearsAround (M.oldFlag y) ω.reverse := by
        refine happ_fwd ω.reverse r1 horb1 ⟨fun i => Lr - 1 - pos ⟨ω.length - 1 - i.1, by
            have hi : i.1 < ω.length := Nat.lt_of_lt_of_eq i.2 List.length_reverse
            omega⟩, ?_, ?_, ?_⟩
        · intro i j hij
          have hi : i.1 < ω.length := Nat.lt_of_lt_of_eq i.2 List.length_reverse
          have hj : j.1 < ω.length := Nat.lt_of_lt_of_eq j.2 List.length_reverse
          have hlt_ji : pos ⟨ω.length - 1 - j.1, by omega⟩ < pos ⟨ω.length - 1 - i.1, by omega⟩ :=
            hsm (Fin.mk_lt_mk.mpr (by omega))
          have hle_i : pos ⟨ω.length - 1 - i.1, by omega⟩ ≤ Lr - 1 := by
            have := hlt ⟨ω.length - 1 - i.1, by omega⟩; omega
          dsimp only; omega
        · intro i; dsimp only; rw [hLr1]; omega
        · intro i
          have hi : i.1 < ω.length := Nat.lt_of_lt_of_eq i.2 List.length_reverse
          let idx : Fin ω.length := ⟨ω.length - 1 - i.1, by omega⟩
          have hle : pos idx ≤ Lr - 1 := by have := hlt idx; omega
          have hstep : M.faceStep^[Lr - 1 - pos idx] r1 = M.t1 (M.faceStep^[pos idx] r) := by
            dsimp only [r1]
            rw [hM.1.faceStep_iterate_t1]
            congr 1
            have h2 : M.faceStep^[Lr - 1] r = M.faceStep^[Lr - 1 - pos idx] (M.faceStep^[pos idx] r) := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
            rw [h2, hM.1.faceStepInv_iterate_faceStep]
          rw [hstep, (hM.2.1 _).1, hlab idx]
          simp [idx, List.getElem_reverse]
      exact hM'v.appearsAround_reverse_iff.mp hrev_y
  · intro f hxf
    obtain ⟨h1, h2⟩ := Map.addEdge_not_sameFace_split_untouched hM.1 hxy hne hxf
    exact ⟨h1, h2, fun ω hω => M.addEdge_appearsAround_untouched hM.1 hxy hxf hω⟩

end

/-! ## Adding a hub-and-spokes star inside a simple face (`addStarInFace`) -/

public section

/-- Given a valid `NodeMap` `M` and a face `f₀` of exact length `r ≥ 2` whose `r` corners
`M.faceStep^[i] f₀` lie on pairwise distinct vertices, adds one fresh unlabeled hub vertex `hub`
and `r` spokes inside `f₀`, splitting `f₀` into `r` triangular wheel faces while leaving every
face outside `f₀` completely untouched. -/
theorem NodeMap.addStarInFace {M : NodeMap} (hM : M.IsValid) {f₀ : Fin M.F} {r : ℕ}
    (hr : 2 ≤ r) (hfl : M.faceLength f₀ = r)
    (_hdist : ∀ i j : Fin r, i ≠ j → ¬ M.SameVertex (M.faceStep^[i.1] f₀) (M.faceStep^[j.1] f₀)) :
    ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F) (hub : Fin M'.F) (spoke : Fin r → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      (∀ z, M'.lab (emb z) = M.lab z) ∧
      (∀ z, M'.t0 (emb z) = emb (M.t0 z)) ∧
      (∀ z, M'.t2 (emb z) = emb (M.t2 z)) ∧
      (∀ a b, M'.SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
      (∀ a b, M'.SameEdge (emb a) (emb b) ↔ M.SameEdge a b) ∧
      (∀ z, ¬ M.SameFace f₀ z →
        M'.faceStep (emb z) = emb (M.faceStep z) ∧
        M'.faceLength (emb z) = M.faceLength z ∧
        (∀ w, M'.SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
        (∀ ω, M.AppearsAround z ω → M'.AppearsAround (emb z) ω)) ∧
      M'.lab hub = none ∧
      (∀ z, ¬ M'.SameVertex hub (emb z)) ∧
      (∀ i : Fin r, M'.SameVertex (spoke i) hub ∧
        M'.SameVertex (M'.t0 (spoke i)) (emb (M.faceStep^[i.1] f₀))) ∧
      (∀ i j : Fin r, i ≠ j → ¬ M'.SameEdge (spoke i) (spoke j)) ∧
      (∀ i : Fin r, ∀ z : Fin M.F, ¬ M'.SameEdge (spoke i) (emb z)) ∧
      (∀ z' : Fin M'.F, (∃ z, emb z = z') ∨ ∃ i : Fin r, M'.SameEdge (spoke i) z') ∧
      (∀ i : Fin r, ∃ s : Fin M'.F, M'.SameVertex s hub ∧ M'.SameFace s (emb (M.faceStep^[i.1] f₀))) ∧
      (∀ z' : Fin M'.F, (∀ s : Fin M'.F, M'.SameVertex s hub → ¬ M'.SameFace s z') →
        ∃ z : Fin M.F, ¬ M.SameFace f₀ z ∧ M'.SameFace z' (emb z)) := by
  let M₁ := M.addLeaf f₀
  have hM₁ : M₁.IsValid := M.addLeaf_isValid hM f₀
  have hM₁_step0 : M₁.faceStep M.newFlag1 = M.oldFlag f₀ := by
    change M₁.t1 (M.extT0 M.newFlag1) = M.oldFlag f₀
    rw [Map.extT0_new1]; simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.newFlag0, Map.oldFlag]
  have hM₁_sf0 : M₁.SameFace M.newFlag1 (M.oldFlag f₀) :=
    hM₁_step0 ▸ M₁.sameFace_faceStep M.newFlag1
  have hM₁_fl : M₁.faceLength M.newFlag1 = r + 2 := by
    have := hM₁.1.faceLength_eq_of_sameFace hM₁_sf0
    rw [← this, Map.faceLength_addLeaf hM.1 f₀, hfl]
  have hM₁_pref : ∀ j < r, M₁.faceStep^[j + 1] M.newFlag1 = M.oldFlag (M.faceStep^[j] f₀) := by
    intro j hj
    induction j with
    | zero => exact hM₁_step0
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      change M₁.t1 (M.extT0 (M.oldFlag (M.faceStep^[j] f₀))) = M.oldFlag (M.faceStep^[j + 1] f₀)
      rw [Map.extT0_old]
      have hne1 : M.t0 (M.faceStep^[j] f₀) ≠ f₀ := fun h =>
        hM.1.not_sameFaceOrbit_t0 f₀ ⟨j, hM.1.t0_injective (by rw [h, hM.1.t0_t0])⟩
      have hne2 : M.t0 (M.faceStep^[j] f₀) ≠ M.t1 f₀ := by
        intro h
        have h1 : M.faceStep^[j + 1] f₀ = f₀ := by
          rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = f₀; rw [h, hM.1.t1_t1]
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < M.faceLength f₀)
          (hM.1.faceLength_pos f₀)).mp h1
        omega
      have ht1 : M₁.t1 (M.oldFlag (M.t0 (M.faceStep^[j] f₀))) =
          M.oldFlag (M.t1 (M.t0 (M.faceStep^[j] f₀))) := by
        simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.oldFlag, (M.t0 (M.faceStep^[j] f₀)).2, hne1, hne2]
      rw [ht1, Function.iterate_succ_apply']; rfl
  have hM₁_last : M₁.faceStep^[r + 1] M.newFlag1 = M.newFlag2 := by
    have hr1 : r = (r - 1) + 1 := by omega
    rw [Function.iterate_succ_apply', hr1, hM₁_pref (r - 1) (by omega)]
    change M₁.t1 (M.extT0 (M.oldFlag (M.faceStep^[r - 1] f₀))) = M.newFlag2
    rw [Map.extT0_old]
    have ht0 : M.t0 (M.faceStep^[r - 1] f₀) = M.t1 f₀ := by
      have hper : M.faceStep^[r - 1 + 1] f₀ = f₀ := by
        rw [← hr1, ← hfl]; exact M.faceStep_iterate_faceLength f₀
      rw [Function.iterate_succ_apply'] at hper
      exact hM.1.t1_injective (by rw [hM.1.t1_t1]; exact hper)
    rw [ht0]
    have hne : M.t1 f₀ ≠ f₀ := hM.1.t1_ne f₀
    simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.oldFlag, Map.newFlag2, (M.t1 f₀).2, hne]
  have hM₁_hub_fresh : ∀ z : Fin M.F, ¬ M₁.SameVertex M.newFlag1 (M.oldFlag z) := by
    let cls : Fin M₁.F → Bool := fun w => decide (w.1 = M.F + 1 ∨ w.1 = M.F + 3)
    intro z h
    have hcls : cls M.newFlag1 = cls (M.oldFlag z) :=
      peel_eqvGen_cls_eq cls (fun a b hab => by
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · have hlo : cls (M.oldFlag w) = false := by
              have := w.2; simp [cls, Map.oldFlag]; omega
            rw [hlo]
            by_cases h1 : w = f₀
            · have ht1 : M₁.t1 (M.oldFlag w) = M.newFlag0 := by
                rw [h1]; simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.oldFlag, Map.newFlag0, f₀.2]
              rw [ht1]; simp [cls, Map.newFlag0]
            · by_cases h2 : w = M.t1 f₀
              · have hne := hM.1.t1_ne f₀
                have ht1 : M₁.t1 (M.oldFlag w) = M.newFlag2 := by
                  rw [h2]; simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.oldFlag, Map.newFlag2, (M.t1 f₀).2, hne]
                rw [ht1]; simp [cls, Map.newFlag2]
              · have ht1 : M₁.t1 (M.oldFlag w) = M.oldFlag (M.t1 w) := by
                  simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.oldFlag, w.2, h1, h2]
                rw [ht1]; have := (M.t1 w).2; simp [cls, Map.oldFlag]; omega
          · have : M₁.t1 M.newFlag0 = M.oldFlag f₀ := by
              simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.newFlag0, Map.oldFlag]
            rw [this]; have := f₀.2; simp [cls, Map.newFlag0, Map.oldFlag]; omega
          · have : M₁.t1 M.newFlag1 = M.newFlag3 := by
              simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.newFlag1, Map.newFlag3]
            rw [this]; simp [cls, Map.newFlag1, Map.newFlag3]
          · have : M₁.t1 M.newFlag2 = M.oldFlag (M.t1 f₀) := by
              simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.newFlag2, Map.oldFlag]
            rw [this]; have := (M.t1 f₀).2; simp [cls, Map.newFlag2, Map.oldFlag]; omega
          · have : M₁.t1 M.newFlag3 = M.newFlag1 := by
              simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.newFlag1, Map.newFlag3]
            rw [this]; simp [cls, Map.newFlag1, Map.newFlag3]
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w)); rw [Map.extT2_old]
            have h1 := w.2; have h2 := (M.t2 w).2
            simp [cls, Map.oldFlag, show w.1 ≠ M.F + 1 by omega, show w.1 ≠ M.F + 3 by omega,
              show (M.t2 w).1 ≠ M.F + 1 by omega, show (M.t2 w).1 ≠ M.F + 3 by omega]
          · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [Map.extT2_new0]
            simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [Map.extT2_new1]
            simp [cls, Map.newFlag1, Map.newFlag3]
          · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [Map.extT2_new2]
            simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [Map.extT2_new3]
            simp [cls, Map.newFlag1, Map.newFlag3]) (Map.sameVertex_iff_eqvGen.mp h)
    have hz := z.2
    simp [cls, Map.newFlag1, Map.oldFlag] at hcls
    omega
  have hind : ∀ k : ℕ, k ≤ r - 1 →
      ∃ (Mk : NodeMap) (emb : Fin M.F ↪ Fin Mk.F) (h_cur : Fin Mk.F)
        (spoke : Fin (k + 1) → Fin Mk.F),
        Mk.IsValid ∧ Mk.eulerChar = M.eulerChar ∧ (∀ v, Mk.IsNode v ↔ M.IsNode v) ∧
        (∀ z, Mk.lab (emb z) = M.lab z) ∧
        (∀ z, Mk.t0 (emb z) = emb (M.t0 z)) ∧
        (∀ z, Mk.t2 (emb z) = emb (M.t2 z)) ∧
        (∀ a b, Mk.SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
        (∀ a b, Mk.SameEdge (emb a) (emb b) ↔ M.SameEdge a b) ∧
        (∀ z, ¬ M.SameFace f₀ z →
          Mk.faceStep (emb z) = emb (M.faceStep z) ∧
          Mk.faceLength (emb z) = M.faceLength z ∧
          (∀ w, Mk.SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
          (∀ ω, M.AppearsAround z ω → Mk.AppearsAround (emb z) ω)) ∧
        Mk.lab h_cur = none ∧
        (∀ z, ¬ Mk.SameVertex h_cur (emb z)) ∧
        Mk.faceLength h_cur = r - k + 2 ∧
        (∀ j : ℕ, j < r - k → Mk.faceStep^[j + 1] h_cur = emb (M.faceStep^[k + j] f₀)) ∧
        (∀ i : Fin (k + 1), Mk.SameVertex (spoke i) h_cur ∧
          Mk.SameVertex (Mk.t0 (spoke i)) (emb (M.faceStep^[i.1] f₀))) ∧
        (∀ i j : Fin (k + 1), i ≠ j → ¬ Mk.SameEdge (spoke i) (spoke j)) ∧
        (∀ i : Fin (k + 1), ∀ z : Fin M.F, ¬ Mk.SameEdge (spoke i) (emb z)) ∧
        (∀ z' : Fin Mk.F, (∃ z, emb z = z') ∨ ∃ i : Fin (k + 1), Mk.SameEdge (spoke i) z') ∧
        (∀ i : Fin r, i.1 < k → ∃ s : Fin Mk.F, Mk.SameVertex s h_cur ∧ Mk.SameFace s (emb (M.faceStep^[i.1] f₀))) ∧
        (∀ z' : Fin Mk.F, (∀ s : Fin Mk.F, Mk.SameVertex s h_cur → ¬ Mk.SameFace s z') →
          ∃ z : Fin M.F, ¬ M.SameFace f₀ z ∧ Mk.SameFace z' (emb z)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨M₁, ⟨M.oldFlag, M.oldFlag_injective⟩, M.newFlag1, fun _ => M.newFlag1,
        hM₁, M.addLeaf_eulerChar hM f₀, M.addLeaf_isNode_iff f₀,
        fun z => by simp [M₁, NodeMap.addLeaf, Map.oldFlag, z.2],
        fun z => Map.extT0_old M.toMap z,
        fun z => Map.extT2_old M.toMap z,
        fun a b => Map.sameVertex_addLeaf_old_iff hM.1 f₀,
        fun a b => sameEdge_ext_old_iff,
        fun z hz => ⟨Map.addLeaf_faceStep_untouched M.toMap f₀ hz,
          Map.addLeaf_faceLength_untouched M.toMap f₀ hz,
          fun w => Map.sameFace_addLeaf_old_iff hM.1 f₀,
          fun ω hω => M.addLeaf_appearsAround_untouched hM.1 hz hω⟩,
        by simp [M₁, Map.newFlag1],
        hM₁_hub_fresh,
        by simpa using hM₁_fl,
        fun j hj => by simpa using hM₁_pref j hj,
        fun i => ⟨M₁.sameVertex_refl _, ?_⟩,
        fun i j hij => (hij (Fin.ext (by omega))).elim,
        fun _ z => not_sameEdge_ext_new_old M.newFlag1 (by simp [Map.newFlag1]) z,
        fun z' => ?_,
        fun i hi => by omega,
        fun z' hz' => ?_⟩
      · have hi0 : i.1 = 0 := by omega
        rw [hi0, Function.iterate_zero_apply]
        change M₁.SameVertex (M.extT0 M.newFlag1) (M.oldFlag f₀)
        rw [Map.extT0_new1]
        have : M₁.t1 M.newFlag0 = M.oldFlag f₀ := by
          simp [M₁, NodeMap.addLeaf, Map.addLeaf, Map.newFlag0, Map.oldFlag]
        rw [← this]; exact M₁.sameVertex_t1 M.newFlag0
      · rcases M.cases_add4 z' with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨z, rfl⟩
        · exact Or.inr ⟨⟨0, by omega⟩, sameEdge_ext_new1_new M.newFlag0 (by simp [Map.newFlag0])⟩
        · exact Or.inr ⟨⟨0, by omega⟩, sameEdge_ext_new1_new M.newFlag1 (by simp [Map.newFlag1])⟩
        · exact Or.inr ⟨⟨0, by omega⟩, sameEdge_ext_new1_new M.newFlag2 (by simp [Map.newFlag2])⟩
        · exact Or.inr ⟨⟨0, by omega⟩, sameEdge_ext_new1_new M.newFlag3 (by simp [Map.newFlag3])⟩
      · rcases M.cases_add4 z' with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
        · refine ⟨z, fun h => hz' M.newFlag1 (M₁.sameVertex_refl _)
            (hM₁_sf0.trans ((Map.sameFace_addLeaf_old_iff hM.1 f₀).mpr h)), M₁.sameFace_refl _⟩
        · exfalso
          have h10 : M₁.SameFace M.newFlag1 M.newFlag0 := by
            have := M₁.sameFace_t0 M.newFlag1
            rwa [show M₁.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1] at this
          exact hz' M.newFlag1 (M₁.sameVertex_refl _) h10
        · exfalso; exact hz' M.newFlag1 (M₁.sameVertex_refl _) (M₁.sameFace_refl _)
        · exfalso; exact hz' M.newFlag1 (M₁.sameVertex_refl _)
            (hM₁_last ▸ M₁.sameFace_faceStep_iterate M.newFlag1 (r + 1))
        · exfalso
          have h23 : M₁.SameFace M.newFlag2 M.newFlag3 := by
            have := M₁.sameFace_t0 M.newFlag2
            rwa [show M₁.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2] at this
          exact hz' M.newFlag1 (M₁.sameVertex_refl _)
            ((hM₁_last ▸ M₁.sameFace_faceStep_iterate M.newFlag1 (r + 1)).trans h23)
    | succ k ih =>
      intro hk
      obtain ⟨Mk, emb, h_cur, spoke, hMkv, hMke, hMkN, hlab, ht0, ht2, hsv, hse, hunt,
        hhub_lab, hhub_fresh, hfl_cur, hpref_cur, hspoke_v, hspoke_inj, hspoke_old,
        hcov, htri_prev, hoff_hub⟩ := ih (by omega)
      let y := Mk.faceStep^[2] h_cur
      have hy_eq : y = emb (M.faceStep^[k + 1] f₀) := by
        have := hpref_cur 1 (by omega)
        simpa [y, Nat.add_comm] using this
      have hxy : Mk.SameFaceOrbit h_cur y := ⟨2, rfl⟩
      have hne_xy : h_cur ≠ y := fun h =>
        hhub_fresh (M.faceStep^[k + 1] f₀) (by rw [← hy_eq, ← h]; exact Mk.sameVertex_refl _)
      have h2_lt : 2 < Mk.faceLength h_cur := by omega
      let Mk' := Mk.addEdge h_cur y
      have hMk'v : Mk'.IsValid := Mk.addEdge_isValid hMkv hxy hne_xy
      let emb' : Fin M.F ↪ Fin Mk'.F := emb.trans ⟨Mk.oldFlag, Mk.oldFlag_injective⟩
      let h_cur' : Fin Mk'.F := Mk.newFlag2
      have hh_cur'_sv : Mk'.SameVertex h_cur' (Mk.oldFlag h_cur) := by
        have ht1 : Mk'.t1 Mk.newFlag2 = Mk.oldFlag (Mk.t1 h_cur) := Map.addEdge_t1_new2 Mk.toMap h_cur y
        exact (Mk'.sameVertex_t1 Mk.newFlag2).trans (ht1 ▸
          (Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).mpr (Mk.sameVertex_t1 h_cur).symm)
      obtain ⟨hprefL, hL2, _, hprefR, hRL, hRL1⟩ :=
        Map.addEdge_faceStep_prefix hMkv.1 hxy hne_xy h2_lt rfl
      obtain ⟨_, hflR⟩ := Map.faceLength_addEdge hMkv.1 hxy hne_xy h2_lt rfl
      have hstep_h' : Mk'.faceStep h_cur' = Mk.oldFlag y := by
        have h1 : Mk'.faceStep^[Mk.faceLength h_cur - 2 + 1] (Mk.oldFlag y) = Mk.oldFlag y := hRL1
        rw [Function.iterate_succ_apply', hRL] at h1
        exact h1
      have hsf_h'y : Mk'.SameFace h_cur' (Mk.oldFlag y) := hstep_h' ▸ Mk'.sameFace_faceStep h_cur'
      have hfl_h' : Mk'.faceLength h_cur' = r - (k + 1) + 2 := by
        rw [← hMk'v.1.faceLength_eq_of_sameFace hsf_h'y, hflR, hfl_cur]; omega
      have hpref_h' : ∀ j < r - (k + 1), Mk'.faceStep^[j + 1] h_cur' = emb' (M.faceStep^[k + 1 + j] f₀) := by
        intro j hj
        rw [Function.iterate_succ_apply, hstep_h', hprefR j (by omega)]
        change Mk.oldFlag (Mk.faceStep^[2 + j] h_cur) = Mk.oldFlag (emb (M.faceStep^[k + 1 + j] f₀))
        congr 1
        have := hpref_cur (j + 1) (by omega)
        rw [show (j + 1) + 1 = 2 + j by omega, show k + (j + 1) = k + 1 + j by omega] at this
        exact this
      let spoke' : Fin (k + 2) → Fin Mk'.F := fun i =>
        if h : i.1 < k + 1 then Mk.oldFlag (spoke ⟨i.1, h⟩) else Mk.newFlag0
      have hnot_hcur_old : ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ Mk.SameFace h_cur (emb z) := by
        intro z hz hsf
        have hstep1 : Mk.faceStep h_cur = emb (M.faceStep^[k] f₀) := by
          simpa using hpref_cur 0 (by omega)
        have hsf_em : Mk.SameFace (emb (M.faceStep^[k] f₀)) (emb z) :=
          (hstep1 ▸ (Mk.sameFace_faceStep h_cur).symm).trans hsf
        have hsf_z := ((hunt z hz).2.2.1 (M.faceStep^[k] f₀)).mp hsf_em.symm
        exact hz ((M.sameFace_faceStep_iterate f₀ k).trans hsf_z.symm)
      -- Helper: any flag `w : Fin Mk.F` in `h_cur`'s face lands in either `Mk.oldFlag h_cur` or `h_cur'` in `Mk'`!
      have hsplit_old : ∀ w : Fin Mk.F, Mk.SameFace h_cur w →
          Mk'.SameFace (Mk.oldFlag h_cur) (Mk.oldFlag w) ∨ Mk'.SameFace h_cur' (Mk.oldFlag w) := by
        intro w hsf
        rcases (hMkv.1.sameFace_iff_orbits (x := h_cur) (y := w)).mp hsf with ⟨n, hn⟩ | ⟨n, hn⟩
        · rw [faceStep_iterate_mod n] at hn
          let m := n % Mk.faceLength h_cur
          have hm : m < Mk.faceLength h_cur := Nat.mod_lt n (hMkv.1.faceLength_pos h_cur)
          by_cases hm2 : m < 2
          · left
            have h1 : Mk'.faceStep^[m] (Mk.oldFlag h_cur) = Mk.oldFlag w := by rw [hprefL m (by omega), hn]
            exact h1 ▸ Mk'.sameFace_faceStep_iterate _ m
          · right
            have h1 : Mk'.faceStep^[m - 2] (Mk.oldFlag y) = Mk.oldFlag w := by
              rw [hprefR (m - 2) (by omega), show 2 + (m - 2) = m by omega, hn]
            exact hsf_h'y.trans (h1 ▸ Mk'.sameFace_faceStep_iterate _ (m - 2))
        · obtain ⟨m0, hm0⟩ := hMkv.1.sameFaceOrbit_t0_iff.mp ⟨n, hn⟩
          rw [faceStep_iterate_mod m0] at hm0
          let m := m0 % Mk.faceLength h_cur
          have hm : m < Mk.faceLength h_cur := Nat.mod_lt m0 (hMkv.1.faceLength_pos h_cur)
          by_cases hm2 : m < 2
          · left
            have h1 : Mk'.faceStep^[m] (Mk.oldFlag h_cur) = Mk'.t0 (Mk.oldFlag w) := by
              rw [hprefL m (by omega), hm0]; exact (Map.extT0_old Mk.toMap _).symm
            exact (h1 ▸ Mk'.sameFace_faceStep_iterate _ m).trans (Mk'.sameFace_t0 _).symm
          · right
            have h1 : Mk'.faceStep^[m - 2] (Mk.oldFlag y) = Mk'.t0 (Mk.oldFlag w) := by
              rw [hprefR (m - 2) (by omega), show 2 + (m - 2) = m by omega, hm0]
              exact (Map.extT0_old Mk.toMap _).symm
            exact (hsf_h'y.trans (h1 ▸ Mk'.sameFace_faceStep_iterate _ (m - 2))).trans (Mk'.sameFace_t0 _).symm
      refine ⟨Mk', emb', h_cur', spoke',
        hMk'v, (Mk.addEdge_eulerChar hMkv hxy hne_xy).trans hMke,
        fun v => (Mk.addEdge_isNode_iff h_cur y v).trans (hMkN v),
        fun z => by simp [emb', Mk', NodeMap.addEdge, Map.oldFlag, (emb z).2, hlab z],
        fun z => by change Mk.extT0 (Mk.oldFlag (emb z)) = Mk.oldFlag (emb (M.t0 z)); rw [Map.extT0_old, ht0],
        fun z => by change Mk.extT2 (Mk.oldFlag (emb z)) = Mk.oldFlag (emb (M.t2 z)); rw [Map.extT2_old, ht2],
        fun a b => (Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).trans (hsv a b),
        fun a b => sameEdge_ext_old_iff.trans (hse a b),
        fun z hz => ?_,
        by simp [h_cur', Mk', Map.newFlag2, hhub_lab],
        fun z h => hhub_fresh z ((Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).mp (hh_cur'_sv.symm.trans h)),
        hfl_h', hpref_h',
        fun i => ?_, fun i j hij => ?_, fun i z => ?_, fun z' => ?_, fun i hi => ?_, fun z' hz' => ?_⟩
      · have hnc := hnot_hcur_old z hz
        refine ⟨Map.addEdge_faceStep_untouched hMkv.1 hxy hnc ▸ (congrArg Mk.oldFlag (hunt z hz).1),
          (Map.addEdge_faceLength_untouched hMkv.1 hxy hnc).trans (hunt z hz).2.1,
          fun w => (Map.addEdge_sameFace_untouched_iff hMkv.1 hxy hne_xy hnc (emb w)).trans ((hunt z hz).2.2.1 w),
          fun ω hω => Mk.addEdge_appearsAround_untouched hMkv.1 hxy hnc ((hunt z hz).2.2.2 ω hω)⟩
      · dsimp only [spoke']
        split_ifs with hi
        · refine ⟨((Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).mpr (hspoke_v ⟨i.1, hi⟩).1).trans hh_cur'_sv.symm, ?_⟩
          change Mk'.SameVertex (Mk.extT0 (Mk.oldFlag (spoke ⟨i.1, hi⟩))) (Mk.oldFlag (emb (M.faceStep^[i.1] f₀)))
          rw [Map.extT0_old]
          exact (Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).mpr (hspoke_v ⟨i.1, hi⟩).2
        · have hik : i.1 = k + 1 := by omega
          refine ⟨(Mk'.sameVertex_t1 Mk.newFlag0).trans
            ((Map.addEdge_t1_new0 Mk.toMap h_cur y).symm ▸ hh_cur'_sv.symm), ?_⟩
          rw [hik]
          change Mk'.SameVertex (Mk.extT0 Mk.newFlag0) (Mk.oldFlag (emb (M.faceStep^[k + 1] f₀)))
          rw [Map.extT0_new0, ← hy_eq]
          exact (Mk'.sameVertex_t1 Mk.newFlag1).trans
            ((Map.addEdge_t1_new1 Mk.toMap h_cur y).symm ▸
              (Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).mpr (Mk.sameVertex_t1 y).symm)
      · dsimp only [spoke']
        split_ifs with hi hj hj
        · intro h
          exact hspoke_inj ⟨i.1, hi⟩ ⟨j.1, hj⟩
            (fun heq => hij (Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) heq)))
            (sameEdge_ext_old_iff.mp h)
        · intro h; exact not_sameEdge_ext_new_old Mk.newFlag0 (by simp [Map.newFlag0]) (spoke ⟨i.1, hi⟩) h.symm
        · intro h; exact not_sameEdge_ext_new_old Mk.newFlag0 (by simp [Map.newFlag0]) (spoke ⟨j.1, hj⟩) h
        · exact (hij (Fin.ext (by omega))).elim
      · dsimp only [spoke']
        split_ifs with hi
        · intro h; exact hspoke_old ⟨i.1, hi⟩ z (sameEdge_ext_old_iff.mp h)
        · exact not_sameEdge_ext_new_old Mk.newFlag0 (by simp [Map.newFlag0]) (emb z)
      · rcases Mk.cases_add4 z' with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rcases hcov w with ⟨z, rfl⟩ | ⟨i, hi⟩
          · exact Or.inl ⟨z, rfl⟩
          · refine Or.inr ⟨⟨i.1, by omega⟩, ?_⟩
            simp only [spoke', i.2, ↓reduceDIte]
            exact sameEdge_ext_old_iff.mpr hi
        · refine Or.inr ⟨⟨k + 1, by omega⟩, ?_⟩
          simp only [spoke', lt_irrefl, ↓reduceDIte]; exact Mk'.sameEdge_refl _
        · refine Or.inr ⟨⟨k + 1, by omega⟩, ?_⟩
          simp only [spoke', lt_irrefl, ↓reduceDIte]
          exact (Mk'.sameEdge_t0 Mk.newFlag0).trans (by rw [show Mk'.t0 Mk.newFlag0 = Mk.newFlag1 from Mk.extT0_new0])
        · refine Or.inr ⟨⟨k + 1, by omega⟩, ?_⟩
          simp only [spoke', lt_irrefl, ↓reduceDIte]
          exact (Mk'.sameEdge_t2 Mk.newFlag0).trans (by rw [show Mk'.t2 Mk.newFlag0 = Mk.newFlag2 from Mk.extT2_new0])
        · refine Or.inr ⟨⟨k + 1, by omega⟩, ?_⟩
          simp only [spoke', lt_irrefl, ↓reduceDIte]
          exact ((Mk'.sameEdge_t0 Mk.newFlag0).trans (by rw [show Mk'.t0 Mk.newFlag0 = Mk.newFlag1 from Mk.extT0_new0])).trans
            ((Mk'.sameEdge_t2 Mk.newFlag1).trans (by rw [show Mk'.t2 Mk.newFlag1 = Mk.newFlag3 from Mk.extT2_new1]))
      · by_cases hik : i.1 < k
        · obtain ⟨s, hsv_s, hsf_s⟩ := htri_prev i hik
          by_cases hcs : Mk.SameFace h_cur s
          · rcases hsplit_old (emb (M.faceStep^[i.1] f₀)) (hcs.trans hsf_s) with h1 | h2
            · exact ⟨Mk.oldFlag h_cur, hh_cur'_sv.symm, h1⟩
            · exact ⟨h_cur', Mk'.sameVertex_refl _, h2⟩
          · exact ⟨Mk.oldFlag s,
              ((Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).mpr hsv_s).trans hh_cur'_sv.symm,
              (Map.addEdge_sameFace_untouched_iff hMkv.1 hxy hne_xy hcs _).mpr hsf_s⟩
        · have hik_eq : i.1 = k := by omega
          refine ⟨Mk.oldFlag h_cur, hh_cur'_sv.symm, ?_⟩
          have h1 : Mk'.faceStep^[1] (Mk.oldFlag h_cur) = emb' (M.faceStep^[i.1] f₀) := by
            rw [hprefL 1 (by omega), hik_eq]
            change Mk.oldFlag (Mk.faceStep h_cur) = Mk.oldFlag (emb (M.faceStep^[k] f₀))
            congr 1; simpa using hpref_cur 0 (by omega)
          exact h1 ▸ Mk'.sameFace_faceStep_iterate (Mk.oldFlag h_cur) 1
      · rcases Mk.cases_add4 z' with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · have hnot_hc : ¬ Mk.SameFace h_cur w := fun hsf => by
            rcases hsplit_old w hsf with h1 | h2
            · exact hz' (Mk.oldFlag h_cur) hh_cur'_sv.symm h1
            · exact hz' h_cur' (Mk'.sameVertex_refl _) h2
          have hnot_any : ∀ s : Fin Mk.F, Mk.SameVertex s h_cur → ¬ Mk.SameFace s w := by
            intro s hsv_s hsf_sw
            have hnot_cs : ¬ Mk.SameFace h_cur s := fun h => hnot_hc (h.trans hsf_sw)
            exact hz' (Mk.oldFlag s)
              (((Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).mpr hsv_s).trans hh_cur'_sv.symm)
              ((Map.addEdge_sameFace_untouched_iff hMkv.1 hxy hne_xy hnot_cs w).mpr hsf_sw)
          obtain ⟨z, hz_off, hsf_wz⟩ := hoff_hub w hnot_any
          exact ⟨z, hz_off, (Map.addEdge_sameFace_untouched_iff hMkv.1 hxy hne_xy hnot_hc (emb z)).mpr hsf_wz⟩
        · exfalso
          have h10 : Mk'.SameFace Mk.newFlag1 Mk.newFlag0 := by
            have := Mk'.sameFace_t0 Mk.newFlag1
            rwa [show Mk'.t0 Mk.newFlag1 = Mk.newFlag0 from Mk.extT0_new1] at this
          exact hz' (Mk.oldFlag h_cur) hh_cur'_sv.symm
            ((hL2 ▸ Mk'.sameFace_faceStep_iterate (Mk.oldFlag h_cur) 2).trans h10)
        · exfalso
          exact hz' (Mk.oldFlag h_cur) hh_cur'_sv.symm (hL2 ▸ Mk'.sameFace_faceStep_iterate (Mk.oldFlag h_cur) 2)
        · exfalso; exact hz' h_cur' (Mk'.sameVertex_refl _) (Mk'.sameFace_refl _)
        · exfalso
          have h23 : Mk'.SameFace Mk.newFlag2 Mk.newFlag3 := by
            have := Mk'.sameFace_t0 Mk.newFlag2
            rwa [show Mk'.t0 Mk.newFlag2 = Mk.newFlag3 from Mk.extT0_new2] at this
          exact hz' h_cur' (Mk'.sameVertex_refl _) h23
  obtain ⟨M', emb, h_cur, spoke, hM'v, hM'e, hM'N, hlab, ht0, ht2, hsv, hse, hunt,
    hhub_lab, hhub_fresh, _, hpref_cur, hspoke_v, hspoke_inj, hspoke_old, hcov, htri_prev, hoff_hub⟩ :=
    hind (r - 1) le_rfl
  let spoke' : Fin r → Fin M'.F := fun i => spoke ⟨i.1, by omega⟩
  refine ⟨M', emb, h_cur, spoke', hM'v, hM'e, hM'N, hlab, ht0, ht2, hsv, hse, hunt,
    hhub_lab, hhub_fresh, fun i => hspoke_v ⟨i.1, by omega⟩,
    fun i j hij => hspoke_inj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      (fun h => hij (Fin.ext (congrArg (Fin.val : Fin (r - 1 + 1) → ℕ) h))),
    fun i z => hspoke_old ⟨i.1, by omega⟩ z,
    fun z' => (hcov z').imp id fun ⟨i, hi⟩ => ⟨⟨i.1, by omega⟩, hi⟩,
    fun i => ?_, fun z' hz' => hoff_hub z' hz'⟩
  by_cases hi : i.1 < r - 1
  · exact htri_prev i hi
  · have hi_eq : i.1 = r - 1 := by omega
    refine ⟨h_cur, M'.sameVertex_refl _, ?_⟩
    have h1 : M'.faceStep h_cur = emb (M.faceStep^[i.1] f₀) := by
      rw [hi_eq]; simpa using hpref_cur 0 (by omega)
    exact h1 ▸ M'.sameFace_faceStep h_cur

end

/-! ## Carving a separate boundary cycle inside a face (`addRimCycle`) -/

public section

/-- Given a valid `NodeMap` `M` and a face `f₀` with `M.AppearsAround f₀ ω` (`4 ≤ ω.length`,
`ω.Nodup`), adds `ω.length` chords inside `f₀` to produce a valid `NodeMap` `M'` (same Euler
characteristic, same nodes, untouched outside `f₀`) with a shrunk face `f'` of exact length
`ω.length` bounded solely by brand-new boundary cycle edges whose corners carry `ω` in cyclic order.
-/
theorem NodeMap.addRimCycle {M : NodeMap} (hM : M.IsValid) {f₀ : Fin M.F} {ω : List ℕ}
    (h4 : 4 ≤ ω.length) (hnd : ω.Nodup) (happ : M.AppearsAround f₀ ω) :
    ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F) (f' : Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      (∀ z, M'.lab (emb z) = M.lab z) ∧
      (∀ z, M'.t0 (emb z) = emb (M.t0 z)) ∧
      (∀ z, M'.t2 (emb z) = emb (M.t2 z)) ∧
      (∀ a b, M'.SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
      (∀ a b, M'.SameEdge (emb a) (emb b) ↔ M.SameEdge a b) ∧
      (∀ z, ¬ M.SameFace f₀ z →
        M'.faceStep (emb z) = emb (M.faceStep z) ∧
        M'.faceLength (emb z) = M.faceLength z ∧
        (∀ w, M'.SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
        (∀ ω', M.AppearsAround z ω' → M'.AppearsAround (emb z) ω')) ∧
      M'.faceLength f' = ω.length ∧
      M'.AppearsAround f' ω ∧
      (∀ i j : Fin ω.length, i ≠ j → ¬ M'.SameVertex (M'.faceStep^[i.1] f') (M'.faceStep^[j.1] f')) ∧
      (∀ i : Fin ω.length, ∀ z : Fin M.F, ¬ M'.SameEdge (M'.faceStep^[i.1] f') (emb z)) ∧
      (∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M'.SameFace f' (emb z)) := by
  let m := ω.length
  have hm_pos : 0 < m := by omega
  obtain ⟨r, hsf_r, pos, hsm, hlt_pos, hlab_pos⟩ := happ
  let L := M.faceLength r
  let shift := pos ⟨0, hm_pos⟩
  let f₂ : Fin M.F := M.faceStep^[shift] r
  have hsf2 : M.SameFace f₀ f₂ := hsf_r.trans (M.sameFace_faceStep_iterate r shift)
  have hfl2 : M.faceLength f₂ = L := hM.1.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate r shift)
  let idx : Fin m → ℕ := fun j => pos j - shift
  have hidx0 : idx ⟨0, hm_pos⟩ = 0 := by simp [idx, shift]
  have hidx_lt : ∀ j : Fin m, idx j < L := fun j => by have := hlt_pos j; dsimp only [idx]; omega
  have hidx_mono : ∀ i j : Fin m, i < j → idx i < idx j := by
    intro i j hij
    have hlt := hsm hij
    have hle : shift ≤ pos i := by
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, hm_pos⟩ := Fin.ext hi0; rw [this]
      · exact le_of_lt (hsm (Fin.mk_lt_mk.mpr (by omega)))
    dsimp only [idx]; omega
  have hidx_lab : ∀ j : Fin m, M.lab (M.faceStep^[idx j] f₂) = some ω[j] := by
    intro j
    have hle : shift ≤ pos j := by
      by_cases hj0 : j.1 = 0
      · have : j = ⟨0, hm_pos⟩ := Fin.ext hj0; rw [this]
      · exact le_of_lt (hsm (Fin.mk_lt_mk.mpr (by omega)))
    dsimp only [f₂, idx]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    exact hlab_pos j
  have hind : ∀ (k : ℕ) (hk : k < m),
      ∃ (Mk : NodeMap) (emb : Fin M.F ↪ Fin Mk.F) (f_cur : Fin Mk.F),
        Mk.IsValid ∧ Mk.eulerChar = M.eulerChar ∧ (∀ v, Mk.IsNode v ↔ M.IsNode v) ∧
        (∀ z, Mk.lab (emb z) = M.lab z) ∧
        (∀ z, Mk.t0 (emb z) = emb (M.t0 z)) ∧
        (∀ z, Mk.t2 (emb z) = emb (M.t2 z)) ∧
        (∀ a b, Mk.SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
        (∀ a b, Mk.SameEdge (emb a) (emb b) ↔ M.SameEdge a b) ∧
        (∀ z, ¬ M.SameFace f₀ z →
          Mk.faceStep (emb z) = emb (M.faceStep z) ∧
          Mk.faceLength (emb z) = M.faceLength z ∧
          (∀ w, Mk.SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
          (∀ ω', M.AppearsAround z ω' → Mk.AppearsAround (emb z) ω')) ∧
        Mk.faceLength f_cur = k + (L - idx ⟨k, hk⟩) ∧
        (∀ j : Fin k, Mk.lab (Mk.faceStep^[j.1] f_cur) = some (ω[j.1]'(by omega)) ∧
          ∀ z : Fin M.F, ¬ Mk.SameEdge (Mk.faceStep^[j.1] f_cur) (emb z)) ∧
        (∀ d : ℕ, d < L - idx ⟨k, hk⟩ →
          Mk.faceStep^[k + d] f_cur = emb (M.faceStep^[idx ⟨k, hk⟩ + d] f₂)) ∧
        (∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ Mk.SameFace f_cur (emb z)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨M, Function.Embedding.refl _, f₂, hM, rfl, fun _ => Iff.rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
        fun _ _ => ⟨rfl, rfl, fun _ => Iff.rfl, fun _ h => h⟩,
        by rw [hfl2, hidx0]; omega,
        fun j => Fin.elim0 j,
        fun d _ => by simp [hidx0],
        fun z hz hsf => hz (hsf2.trans hsf)⟩
    | succ k ih =>
      intro hk
      obtain ⟨Mk, emb, f_cur, hMkv, hMke, hMkN, hlab, ht0, ht2, hsv, hse, hunt,
        hfl_cur, hrim, hsuf, hoff⟩ := ih (by omega)
      let x := Mk.faceStep^[k] f_cur
      let step := idx ⟨k + 1, hk⟩ - idx ⟨k, by omega⟩
      have hmono_k : idx ⟨k, by omega⟩ < idx ⟨k + 1, hk⟩ :=
        hidx_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hflx : Mk.faceLength x = k + (L - idx ⟨k, by omega⟩) :=
        (hMkv.1.faceLength_eq_of_sameFace (Mk.sameFace_faceStep_iterate f_cur k)).trans hfl_cur
      have hstep_lt : step < Mk.faceLength x := by
        have := hidx_lt ⟨k + 1, hk⟩; dsimp only [step]; omega
      let y := Mk.faceStep^[step] x
      have hx_eq : x = emb (M.faceStep^[idx ⟨k, by omega⟩] f₂) := by
        have := hsuf 0 (by have := hidx_lt ⟨k, by omega⟩; omega)
        simpa [x] using this
      have hy_eq : y = emb (M.faceStep^[idx ⟨k + 1, hk⟩] f₂) := by
        have hlt_d : step < L - idx ⟨k, by omega⟩ := by
          have := hidx_lt ⟨k + 1, hk⟩; dsimp only [step]; omega
        have h1 := hsuf step hlt_d
        have hadd : idx ⟨k, by omega⟩ + step = idx ⟨k + 1, hk⟩ := by dsimp only [step]; omega
        rw [hadd] at h1
        simpa [y, x, ← Function.iterate_add_apply, Nat.add_comm] using h1
      have hx_lab : Mk.lab x = some (ω[k]'(by omega)) := by
        rw [hx_eq, hlab]; exact hidx_lab ⟨k, by omega⟩
      have hy_lab : Mk.lab y = some (ω[k + 1]'(by omega)) := by
        rw [hy_eq, hlab]; exact hidx_lab ⟨k + 1, hk⟩
      have hxy : Mk.SameFaceOrbit x y := ⟨step, rfl⟩
      have hne_xy : x ≠ y := fun h => by
        have h1 := hx_lab.symm.trans ((congrArg Mk.lab h).trans hy_lab)
        have h2 := (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h1)
        omega
      let Mk' := Mk.addEdge x y
      have hMk'v : Mk'.IsValid := Mk.addEdge_isValid hMkv hxy hne_xy
      let emb' : Fin M.F ↪ Fin Mk'.F := emb.trans ⟨Mk.oldFlag, Mk.oldFlag_injective⟩
      obtain ⟨_, _, _, hprefR, hRL, hRL1⟩ :=
        Map.addEdge_faceStep_prefix hMkv.1 hxy hne_xy hstep_lt rfl
      obtain ⟨_, hflR⟩ := Map.faceLength_addEdge hMkv.1 hxy hne_xy hstep_lt rfl
      let rem : ℕ := L - idx ⟨k + 1, hk⟩
      let f_cur' : Fin Mk'.F := Mk'.faceStep^[rem] (Mk.oldFlag y)
      have hfl_fcur' : Mk'.faceLength f_cur' = (k + 1) + (L - idx ⟨k + 1, hk⟩) := by
        have hsf := Mk'.sameFace_faceStep_iterate (Mk.oldFlag y) rem
        rw [hMk'v.1.faceLength_eq_of_sameFace hsf, hflR, hflx]
        have := hidx_lt ⟨k + 1, hk⟩; dsimp only [step]; omega
      have hnot_x_old : ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ Mk.SameFace x (emb z) := fun z hz h =>
        hoff z hz ((Mk.sameFace_faceStep_iterate f_cur k).trans h)
      have hstep_add_k : Mk.faceLength x - step = rem + k := by
        have := hidx_lt ⟨k + 1, hk⟩; dsimp only [rem, step]; omega
      have hiter_lt_k : ∀ j < k, Mk'.faceStep^[j] f_cur' = Mk.oldFlag (Mk.faceStep^[j] f_cur) := by
        intro j hj
        dsimp only [f_cur']
        rw [← Function.iterate_add_apply, Nat.add_comm, hprefR (rem + j) (by omega)]
        congr 1; dsimp only [x]
        rw [← Function.iterate_add_apply, faceStep_iterate_mod, hfl_cur]
        have hsum : step + (rem + j) + k = j + (k + (L - idx ⟨k, by omega⟩)) := by
          have := hidx_lt ⟨k + 1, hk⟩; dsimp only [rem, step]; omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hiter_k : Mk'.faceStep^[k] f_cur' = Mk.newFlag2 := by
        dsimp only [f_cur']
        rw [← Function.iterate_add_apply, Nat.add_comm, ← hstep_add_k, hRL]
      have hiter_suf : ∀ d < rem, Mk'.faceStep^[k + 1 + d] f_cur' = emb' (M.faceStep^[idx ⟨k + 1, hk⟩ + d] f₂) := by
        intro d hd
        have h1 : Mk'.faceStep^[k + 1 + d] f_cur' = Mk'.faceStep^[d] (Mk.oldFlag y) := by
          dsimp only [f_cur']
          rw [← Function.iterate_add_apply, show k + 1 + d + rem = d + (Mk.faceLength x - step + 1) by omega,
            Function.iterate_add_apply, hRL1]
        rw [h1, hprefR d (by omega)]
        change Mk.oldFlag (Mk.faceStep^[step + d] x) = Mk.oldFlag (emb (M.faceStep^[idx ⟨k + 1, hk⟩ + d] f₂))
        congr 1; dsimp only [x]
        rw [← Function.iterate_add_apply, show step + d + k = k + (step + d) by omega]
        have hds : step + d < L - idx ⟨k, by omega⟩ := by
          have := hidx_lt ⟨k + 1, hk⟩; dsimp only [rem, step] at hd ⊢; omega
        rw [hsuf (step + d) hds]
        congr 2; dsimp only [step]; omega
      refine ⟨Mk', emb', f_cur',
        hMk'v, (Mk.addEdge_eulerChar hMkv hxy hne_xy).trans hMke,
        fun v => (Mk.addEdge_isNode_iff x y v).trans (hMkN v),
        fun z => by simp [emb', Mk', NodeMap.addEdge, Map.oldFlag, (emb z).2, hlab z],
        fun z => by change Mk.extT0 (Mk.oldFlag (emb z)) = Mk.oldFlag (emb (M.t0 z)); rw [Map.extT0_old, ht0],
        fun z => by change Mk.extT2 (Mk.oldFlag (emb z)) = Mk.oldFlag (emb (M.t2 z)); rw [Map.extT2_old, ht2],
        fun a b => (Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).trans (hsv a b),
        fun a b => sameEdge_ext_old_iff.trans (hse a b),
        fun z hz => ?_,
        hfl_fcur', fun j => ?_, hiter_suf, fun z hz => ?_⟩
      · have hnx := hnot_x_old z hz
        refine ⟨Map.addEdge_faceStep_untouched hMkv.1 hxy hnx ▸ (congrArg Mk.oldFlag (hunt z hz).1),
          (Map.addEdge_faceLength_untouched hMkv.1 hxy hnx).trans (hunt z hz).2.1,
          fun w => (Map.addEdge_sameFace_untouched_iff hMkv.1 hxy hne_xy hnx (emb w)).trans ((hunt z hz).2.2.1 w),
          fun ω' hω' => Mk.addEdge_appearsAround_untouched hMkv.1 hxy hnx ((hunt z hz).2.2.2 ω' hω')⟩
      · by_cases hjk : j.1 < k
        · rw [hiter_lt_k j.1 hjk]
          refine ⟨by simp [Mk', Map.oldFlag, (Mk.faceStep^[j.1] f_cur).2, (hrim ⟨j.1, hjk⟩).1],
            fun z h => (hrim ⟨j.1, hjk⟩).2 z (sameEdge_ext_old_iff.mp h)⟩
        · have hjlt : j.1 < k + 1 := j.2
          have hj_eq : j.1 = k := by omega
          have hj_fin : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj_eq
          subst hj_fin
          rw [hiter_k]
          exact ⟨by simp [Mk', Map.newFlag2, hx_lab],
            fun z => not_sameEdge_ext_new_old Mk.newFlag2 (by simp [Map.newFlag2]) (emb z)⟩
      · intro hsf
        have hsf_y : Mk'.SameFace (Mk.oldFlag y) (Mk.oldFlag (emb z)) :=
          (Mk'.sameFace_faceStep_iterate (Mk.oldFlag y) rem).trans hsf
        exact (Map.addEdge_not_sameFace_split_untouched hMkv.1 hxy hne_xy (hnot_x_old z hz)).2 hsf_y
  obtain ⟨Mk, emb, f_cur, hMkv, hMke, hMkN, hlab, ht0, ht2, hsv, hse, hunt,
    hfl_cur, hrim, hsuf, hoff⟩ := hind (m - 1) (by omega)
  let x := Mk.faceStep^[m - 1] f_cur
  let step := L - idx ⟨m - 1, by omega⟩
  have hflx : Mk.faceLength x = (m - 1) + step :=
    (hMkv.1.faceLength_eq_of_sameFace (Mk.sameFace_faceStep_iterate f_cur (m - 1))).trans hfl_cur
  have hstep_lt : step < Mk.faceLength x := by rw [hflx]; omega
  have hstep_eq : Mk.faceStep^[step] x = f_cur := by
    dsimp only [x]
    rw [← Function.iterate_add_apply, Nat.add_comm, ← hfl_cur]
    exact Mk.faceStep_iterate_faceLength f_cur
  have hx_eq : x = emb (M.faceStep^[idx ⟨m - 1, by omega⟩] f₂) := by
    have := hsuf 0 (by have := hidx_lt ⟨m - 1, by omega⟩; omega); simpa [x] using this
  have hx_lab : Mk.lab x = some (ω[m - 1]'(by omega)) := by
    rw [hx_eq, hlab]; exact hidx_lab ⟨m - 1, by omega⟩
  have hfcur_lab : Mk.lab f_cur = some (ω[0]'(by omega)) := by
    simpa using (hrim ⟨0, by omega⟩).1
  have hxy : Mk.SameFaceOrbit x f_cur := ⟨step, hstep_eq⟩
  have hne_xy : x ≠ f_cur := fun h => by
    have h1 := hx_lab.symm.trans ((congrArg Mk.lab h).trans hfcur_lab)
    have h2 := (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h1)
    omega
  let M' := Mk.addEdge x f_cur
  have hM'v : M'.IsValid := Mk.addEdge_isValid hMkv hxy hne_xy
  let emb' : Fin M.F ↪ Fin M'.F := emb.trans ⟨Mk.oldFlag, Mk.oldFlag_injective⟩
  let f' : Fin M'.F := Mk.oldFlag f_cur
  obtain ⟨_, _, _, hprefR, hRL, _⟩ :=
    Map.addEdge_faceStep_prefix hMkv.1 hxy hne_xy hstep_lt hstep_eq
  obtain ⟨_, hflR⟩ := Map.faceLength_addEdge hMkv.1 hxy hne_xy hstep_lt hstep_eq
  have hfl_f' : M'.faceLength f' = m := by rw [hflR, hflx]; omega
  have hnot_x_old : ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ Mk.SameFace x (emb z) := fun z hz h =>
    hoff z hz ((Mk.sameFace_faceStep_iterate f_cur (m - 1)).trans h)
  have hiter_f' : ∀ j : Fin m,
      M'.lab (M'.faceStep^[j.1] f') = some ω[j] ∧
      ∀ z : Fin M.F, ¬ M'.SameEdge (M'.faceStep^[j.1] f') (emb' z) := by
    intro j
    by_cases hjm : j.1 < m - 1
    · have hstep_j : M'.faceStep^[j.1] f' = Mk.oldFlag (Mk.faceStep^[j.1] f_cur) := by
        rw [hprefR j.1 (by omega)]
        congr 1; dsimp only [x]
        rw [← Function.iterate_add_apply, faceStep_iterate_mod, hfl_cur]
        have hsum : step + j.1 + (m - 1) = j.1 + (m - 1 + step) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hstep_j]
      exact ⟨by simp [M', Map.oldFlag, (Mk.faceStep^[j.1] f_cur).2, (hrim ⟨j.1, hjm⟩).1],
        fun z h => (hrim ⟨j.1, hjm⟩).2 z (sameEdge_ext_old_iff.mp h)⟩
    · have hj_eq : j.1 = m - 1 := by have := j.2; omega
      have hstep_j : M'.faceStep^[j.1] f' = Mk.newFlag2 := by
        rw [hj_eq, show m - 1 = Mk.faceLength x - step by omega]; exact hRL
      rw [hstep_j]
      refine ⟨?_, fun z => not_sameEdge_ext_new_old Mk.newFlag2 (by simp [Map.newFlag2]) (emb z)⟩
      simp only [Fin.getElem_fin, hj_eq]
      simp [M', Map.newFlag2, hx_lab]
  refine ⟨M', emb', f',
    hM'v, (Mk.addEdge_eulerChar hMkv hxy hne_xy).trans hMke,
    fun v => (Mk.addEdge_isNode_iff x f_cur v).trans (hMkN v),
    fun z => by simp [emb', M', NodeMap.addEdge, Map.oldFlag, (emb z).2, hlab z],
    fun z => by change Mk.extT0 (Mk.oldFlag (emb z)) = Mk.oldFlag (emb (M.t0 z)); rw [Map.extT0_old, ht0],
    fun z => by change Mk.extT2 (Mk.oldFlag (emb z)) = Mk.oldFlag (emb (M.t2 z)); rw [Map.extT2_old, ht2],
    fun a b => (Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).trans (hsv a b),
    fun a b => sameEdge_ext_old_iff.trans (hse a b),
    fun z hz => ?_,
    hfl_f',
    ⟨f', M'.sameFace_refl _, fun i => i.1, fun _ _ h => h, fun i => by rw [hfl_f']; exact i.2,
      fun i => (hiter_f' i).1⟩,
    ?_, fun i => (hiter_f' i).2, fun z hz => ?_⟩
  · have hnx := hnot_x_old z hz
    refine ⟨Map.addEdge_faceStep_untouched hMkv.1 hxy hnx ▸ (congrArg Mk.oldFlag (hunt z hz).1),
      (Map.addEdge_faceLength_untouched hMkv.1 hxy hnx).trans (hunt z hz).2.1,
      fun w => (Map.addEdge_sameFace_untouched_iff hMkv.1 hxy hne_xy hnx (emb w)).trans ((hunt z hz).2.2.1 w),
      fun ω' hω' => Mk.addEdge_appearsAround_untouched hMkv.1 hxy hnx ((hunt z hz).2.2.2 ω' hω')⟩
  · intro i j hij hsv_ij
    have h1 := hM'v.lab_eq_of_sameVertex hsv_ij
    rw [(hiter_f' i).1, (hiter_f' j).1] at h1
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h1)))
  · exact (Map.addEdge_not_sameFace_split_untouched hMkv.1 hxy hne_xy (hnot_x_old z hz)).2

end

/-! ## Peeling a sphere `NodeMap` down to a connected subgraph (`peelToConnectedSubgraph`) -/

private theorem deleteEdge_faceStep_untouched {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (u : Fin (M.deleteEdge x).F)
    (h1 : ¬ M.SameFace x (M.deleteEdgeEquiv x u).1)
    (h2 : ¬ M.SameFace (M.t2 x) (M.deleteEdgeEquiv x u).1) :
    (M.deleteEdgeEquiv x ((M.deleteEdge x).faceStep u)).1 =
      M.faceStep (M.deleteEdgeEquiv x u).1 := by
  change (M.deleteEdgeEquiv x ((M.deleteEdge x).t1 ((M.deleteEdge x).t0 u))).1 = _
  have hnot_se : ¬ M.SameEdge x (M.t1 (M.deleteEdgeEquiv x ((M.deleteEdge x).t0 u)).1) := by
    rw [Map.deleteEdgeEquiv_t0]
    intro hse
    have hsf_u : M.SameFace (M.deleteEdgeEquiv x u).1 (M.t1 (M.t0 (M.deleteEdgeEquiv x u).1)) :=
      (M.sameFace_t0 _).trans (M.sameFace_t1 _)
    rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
    · rw [h] at hsf_u; exact h1 hsf_u.symm
    · rw [h] at hsf_u; exact h1 ((M.sameFace_t0 x).trans hsf_u.symm)
    · rw [h] at hsf_u; exact h2 hsf_u.symm
    · rw [h] at hsf_u; exact h2 ((M.sameFace_t0 (M.t2 x)).trans hsf_u.symm)
  rw [Map.deleteEdgeEquiv_t1_of_not_sameEdge M x _ hnot_se, Map.deleteEdgeEquiv_t0]
  rfl

private noncomputable abbrev NodeMap.deleteEdge (M : NodeMap) (x : Fin M.F) : NodeMap where
  toMap := M.toMap.deleteEdge x
  lab z := M.lab (M.toMap.deleteEdgeEquiv x z).1

private theorem NodeMap.deleteEdge_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hcl : (M.toMap.deleteEdge x).IsClosed) : (M.deleteEdge x).IsValid := by
  refine ⟨hcl, fun z => ⟨?_, ?_⟩, fun a b v ha hb => ?_⟩
  · change M.lab (M.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t1 z)).1 =
      M.lab (M.deleteEdgeEquiv x z).1
    have hsv : M.SameVertex (M.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t1 z)).1
        (M.deleteEdgeEquiv x z).1 :=
      (Map.deleteEdge_sameVertex_iff hM.1 x _ _).mp ((M.toMap.deleteEdge x).sameVertex_t1 z).symm
    exact hM.lab_eq_of_sameVertex hsv
  · change M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t2 z)).1 =
      M.lab (M.toMap.deleteEdgeEquiv x z).1
    rw [Map.deleteEdgeEquiv_t2]
    exact (hM.2.1 _).2
  · exact (Map.deleteEdge_sameVertex_iff hM.1 x a b).mpr (hM.2.2 _ _ v ha hb)

private theorem pendant_of_unique_edge_at_vertex {M : Map} (hM : M.IsClosed) {y : Fin M.F}
    (hnl : ¬ M.SameVertex y (M.t0 y))
    (huniq : ∀ z : Fin M.F, M.SameVertex y z → M.SameEdge y z) :
    M.t1 y = M.t2 y := by
  have hse : M.SameEdge y (M.t1 y) := huniq (M.t1 y) (M.sameVertex_t1 y)
  rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
  · exact absurd h (hM.t1_ne y)
  · exact absurd (h ▸ M.sameVertex_t1 y) hnl
  · exact h
  · exfalso
    have ht02 : M.SameVertex (M.t0 (M.t2 y)) (M.t0 y) := by
      rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 y)).symm
    exact hnl ((M.sameVertex_t1 y).trans ((congrArg (Quot.mk M.vStep) h).trans ht02))

private theorem exists_pendant_outside_keep {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {keep : Fin M.F → Prop} (hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b))
    (hkeep_ne : ∃ z, keep z)
    (hkeep_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)))
    (hnonkeep_ex : ∃ z, ¬ keep z)
    (hall_bridge : ∀ z : Fin M.F, ¬ keep z → M.SameFace z (M.t2 z)) :
    ∃ x : Fin M.F, ¬ keep x ∧ (M.t1 x = M.t2 x ∨ M.t1 (M.t0 x) = M.t0 (M.t2 x)) := by
  classical
  have hisBridge : ∀ z : Fin M.F, ¬ keep z → M.IsBridge z := fun z hz =>
    (M.isBridge_iff_sameFace_t2 hM hχ z).mpr (hall_bridge z hz)
  have hwalk_avoid : ∀ {x : Fin M.F} {u v : Quot M.vStep} (w : M.graph.Walk u v),
      (∀ a b, s(a, b) ∈ w.edges → ∃ z : Fin M.F, ¬ M.SameEdge x z ∧
        ((Quot.mk M.vStep z = a ∧ Quot.mk M.vStep (M.t0 z) = b) ∨
         (Quot.mk M.vStep z = b ∧ Quot.mk M.vStep (M.t0 z) = a))) →
      ∀ fu fv : Fin M.F, Quot.mk M.vStep fu = u → Quot.mk M.vStep fv = v →
        Relation.EqvGen (M.stepAvoidEdge x) fu fv := by
    intro x u v w havoid
    induction w with
    | nil =>
      intro fu fv h1 h2
      exact Map.stepAvoidEdge_of_sameVertex (h1.trans h2.symm)
    | @cons a b c hab rest ih =>
      intro fu fv h1 h2
      obtain ⟨z, hxz, hz⟩ := havoid a b (by simp [SimpleGraph.Walk.edges_cons])
      have hrest := ih (fun p q hpq => havoid p q (List.mem_cons_of_mem _ hpq))
      rcases hz with ⟨hza, hzb⟩ | ⟨hzb, hza⟩
      · have h_step : Relation.EqvGen (M.stepAvoidEdge x) z (M.t0 z) :=
          Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hxz⟩)
        exact Relation.EqvGen.trans _ z _ (Map.stepAvoidEdge_of_sameVertex (h1.trans hza.symm))
          (Relation.EqvGen.trans _ (M.t0 z) _ h_step (hrest (M.t0 z) fv hzb h2))
      · have hxz0 : ¬ M.SameEdge x (M.t0 z) := fun h => hxz (h.trans (M.sameEdge_t0 z).symm)
        have h_step : Relation.EqvGen (M.stepAvoidEdge x) (M.t0 z) z :=
          Relation.EqvGen.rel _ _ (Or.inr ⟨(hM.t0_t0 z).symm, hxz0⟩)
        exact Relation.EqvGen.trans _ (M.t0 z) _ (Map.stepAvoidEdge_of_sameVertex (h1.trans hza.symm))
          (Relation.EqvGen.trans _ z _ h_step (hrest z fv hzb h2))
  let V_keep : Set (Quot M.vStep) := {q | ∃ z, keep z ∧ Quot.mk M.vStep z = q}
  have hnot_both_keep : ∀ z : Fin M.F, ¬ keep z →
      ¬ (Quot.mk M.vStep z ∈ V_keep ∧ Quot.mk M.vStep (M.t0 z) ∈ V_keep) := by
    intro z hnk ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩
    obtain ⟨w, hw⟩ := hkeep_conn a b ha hb
    apply hisBridge z hnk
    refine hwalk_avoid w (fun u v huv => ?_) z (M.t0 z) hza.symm hzb.symm
    obtain ⟨e, he, hends⟩ := hw u v huv
    exact ⟨e, fun hse => hnk ((hkeep_se z e hse).mpr he), hends⟩
  have hreach_keep : ∀ q : Quot M.vStep, ∃ v₀ ∈ V_keep, Nonempty (M.graph.Walk v₀ q) := by
    obtain ⟨z₀, hz₀⟩ := hkeep_ne
    intro q
    induction q using Quot.ind with
    | _ z =>
      refine ⟨Quot.mk M.vStep z₀, ⟨z₀, hz₀, rfl⟩, ?_⟩
      have hconn : Relation.EqvGen M.step z₀ z := hM.2.2.2.2 z₀ z
      have hreach : ∀ a b : Fin M.F, Relation.EqvGen M.step a b →
          Nonempty (M.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b)) := by
        intro a b hab
        induction hab with
        | refl _ => exact ⟨SimpleGraph.Walk.nil⟩
        | symm _ _ _ ih => obtain ⟨w⟩ := ih; exact ⟨w.reverse⟩
        | trans _ _ _ _ _ ih1 ih2 => obtain ⟨w1⟩ := ih1; obtain ⟨w2⟩ := ih2; exact ⟨w1.append w2⟩
        | rel c d hcd =>
          rcases hcd with rfl | rfl | rfl
          · by_cases hsame : Quot.mk M.vStep c = Quot.mk M.vStep (M.t0 c)
            · rw [hsame]; exact ⟨SimpleGraph.Walk.nil⟩
            · exact ⟨SimpleGraph.Walk.cons ⟨hsame, c, Or.inl ⟨rfl, rfl⟩⟩ SimpleGraph.Walk.nil⟩
          · rw [M.sameVertex_t1 c]; exact ⟨SimpleGraph.Walk.nil⟩
          · rw [M.sameVertex_t2 c]; exact ⟨SimpleGraph.Walk.nil⟩
      exact hreach z₀ z hconn
  obtain ⟨e₀, he₀⟩ := hnonkeep_ex
  have hex_out : ∃ q : Quot M.vStep, q ∉ V_keep := by
    by_contra hall; push Not at hall
    exact hnot_both_keep e₀ he₀ ⟨hall _, hall _⟩
  let GoodPath (l : ℕ) : Prop :=
    ∃ (u v : Quot M.vStep) (w : M.graph.Walk u v),
      w.IsPath ∧ w.length = l ∧ u ∈ V_keep ∧ (∀ q ∈ w.support.tail, q ∉ V_keep)
  have hex_good1 : ∃ l ≥ 1, GoodPath l := by
    obtain ⟨q₀, hq₀⟩ := hex_out
    obtain ⟨v₀, hv₀, ⟨w0⟩⟩ := hreach_keep q₀
    let p := w0.toPath
    have hex_suf' : ∀ (n : ℕ) {a b : Quot M.vStep} (w : M.graph.Walk a b),
        w.length ≤ n → w.IsPath → a ∈ V_keep → b ∉ V_keep →
        ∃ (u : Quot M.vStep) (w' : M.graph.Walk u b),
          w'.IsPath ∧ 1 ≤ w'.length ∧ u ∈ V_keep ∧ ∀ q ∈ w'.support.tail, q ∉ V_keep := by
      intro n
      induction n with
      | zero =>
        intro a b w hlen _ ha hb
        cases w with
        | nil => exact absurd ha hb
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro a b w hlen hp ha hb
        by_cases hall : ∀ q ∈ w.support.tail, q ∉ V_keep
        · cases w with
          | nil => exact absurd ha hb
          | cons hxy rest => exact ⟨a, SimpleGraph.Walk.cons hxy rest, hp, by simp, ha, hall⟩
        · push Not at hall
          obtain ⟨z, hz_tail, hz_keep⟩ := hall
          cases w with
          | nil => simp at hz_tail
          | @cons _ y _ hxy rest =>
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hz_tail
            let w' := rest.dropUntil z hz_tail
            have hlen' : w'.length ≤ n := by
              have h1 : w'.length ≤ rest.length := SimpleGraph.Walk.length_dropUntil_le_length rest hz_tail
              simp at hlen; omega
            exact ih w' hlen' (hp.of_cons.dropUntil hz_tail) hz_keep hb
    obtain ⟨u, w', hwp, hwlen, hu, htail⟩ := hex_suf' p.1.length p.1 le_rfl p.2 hv₀ hq₀
    exact ⟨w'.length, hwlen, u, q₀, w', hwp, rfl, hu, htail⟩
  have hfin_v : Finite (Quot M.vStep) := Finite.of_surjective (Quot.mk M.vStep) Quot.exists_rep
  let _ : Fintype (Quot M.vStep) := Fintype.ofFinite _
  have hbound : ∀ l, GoodPath l → l ≤ Nat.card (Quot M.vStep) := by
    rintro l ⟨u, v, w, hp, rfl, _, _⟩
    have hnd := hp.support_nodup
    have hle : w.support.length ≤ Fintype.card (Quot M.vStep) := by
      have hcard := List.toFinset_card_of_nodup hnd
      have hle' : w.support.toFinset.card ≤ Fintype.card (Quot M.vStep) := Finset.card_le_univ _
      omega
    have hlen : w.length + 1 = w.support.length := by rw [SimpleGraph.Walk.length_support]
    rw [Nat.card_eq_fintype_card]; omega
  obtain ⟨l₀, hl₀_ge, hl₀_gp⟩ := hex_good1
  let S_l : Finset ℕ := (Finset.range (Nat.card (Quot M.vStep) + 1)).filter GoodPath
  have hS_ne : S_l.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound l₀ hl₀_gp; omega), hl₀_gp⟩⟩
  let l_max := S_l.max' hS_ne
  have hl_gp : GoodPath l_max := (Finset.mem_filter.mp (Finset.max'_mem S_l hS_ne)).2
  have hl_ge1 : 1 ≤ l_max := le_trans hl₀_ge (Finset.le_max' S_l l₀
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound l₀ hl₀_gp; omega), hl₀_gp⟩))
  have hl_max : ∀ l, GoodPath l → l ≤ l_max := fun l hl =>
    Finset.le_max' S_l l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound l hl; omega), hl⟩)
  obtain ⟨u, v, w, hwp, hwlen, hu_keep, htail_out⟩ := hl_gp
  have hv_out : v ∉ V_keep := by
    cases w with
    | nil => simp at hwlen; omega
    | cons _ rest => exact htail_out v (by simp)
  cases hrev : w.reverse with
  | nil =>
    have := congrArg SimpleGraph.Walk.length hrev
    simp [hwlen] at this; omega
  | @cons _ prev _ hv_prev rest_rev =>
    obtain ⟨hne_vp, y, hy1, hy2⟩ := (hM.graph_adj_iff).mp hv_prev
    have hy_nk : ¬ keep y := fun hk => hv_out ⟨y, hk, hy1⟩
    have huniq : ∀ z : Fin M.F, M.SameVertex y z → M.SameEdge y z := by
      intro z hyz
      by_contra hne_se
      have hz_nk : ¬ keep z := fun hk => hv_out ⟨z, hk, (hyz.symm.trans hy1)⟩
      have hnl_z : ¬ M.SameVertex z (M.t0 z) := fun h =>
        Map.not_isBridge_of_sameVertex h (hisBridge z hz_nk)
      have hzv : Quot.mk M.vStep z = v := hyz.symm.trans hy1
      let q_next := Quot.mk M.vStep (M.t0 z)
      have hz_adj : M.graph.Adj v q_next :=
        ⟨fun h => hnl_z (hzv.trans h), z, Or.inl ⟨hzv, rfl⟩⟩
      by_cases hq_in : q_next ∈ w.support
      · let w_cyc := w.dropUntil q_next hq_in
        apply hisBridge z hz_nk
        refine (hwalk_avoid w_cyc (fun a b hab => ?_) (M.t0 z) z rfl hzv).symm
        have hab_w : s(a, b) ∈ w.edges := SimpleGraph.Walk.edges_dropUntil_subset_edges w hq_in hab
        by_cases hv_ab : v = a ∨ v = b
        · have hrev_e : s(a, b) ∈ w.reverse.edges := by
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact hab_w
          rw [hrev, SimpleGraph.Walk.edges_cons, List.mem_cons] at hrev_e
          rcases hrev_e with heq | htail_e
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨y, fun h => hne_se h.symm, Or.inl ⟨hy1, hy2⟩⟩
            · exact ⟨y, fun h => hne_se h.symm, Or.inr ⟨hy1, hy2⟩⟩
          · exfalso
            have hv_not_rest : v ∉ rest_rev.support := by
              have hnd := hwp.reverse.support_nodup
              rw [hrev, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1
            rcases hv_ab with rfl | rfl
            · exact hv_not_rest (SimpleGraph.Walk.fst_mem_support_of_mem_edges rest_rev htail_e)
            · exact hv_not_rest (SimpleGraph.Walk.snd_mem_support_of_mem_edges rest_rev htail_e)
        · push Not at hv_ab
          obtain ⟨_, e, he⟩ := SimpleGraph.Walk.adj_of_mem_edges w hab_w
          refine ⟨e, fun hse => ?_, he⟩
          have he_v : Quot.mk M.vStep e = v ∨ Quot.mk M.vStep (M.t0 e) = v := by
            rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
            · left; exact h ▸ hzv
            · right; rw [h, hM.t0_t0]; exact hzv
            · left; rw [h]; exact (M.sameVertex_t2 z).symm.trans hzv
            · right; rw [h, hM.t0_t0]; exact (M.sameVertex_t2 z).symm.trans hzv
          rcases he with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases he_v with h1 | h2
          · exact hv_ab.1 (h1.symm.trans ha)
          · exact hv_ab.2 (h2.symm.trans hb)
          · exact hv_ab.2 (h1.symm.trans hb)
          · exact hv_ab.1 (h2.symm.trans ha)
      · by_cases hq_keep : q_next ∈ V_keep
        · obtain ⟨a_k, ha_k, hqa⟩ := hq_keep
          obtain ⟨u_k, hu_k, hua⟩ := hu_keep
          obtain ⟨wk, hwk⟩ := hkeep_conn a_k u_k ha_k hu_k
          apply hisBridge z hz_nk
          have h1 : Relation.EqvGen (M.stepAvoidEdge z) (M.t0 z) u_k := by
            refine hwalk_avoid wk (fun a b hab => ?_) (M.t0 z) u_k hqa.symm rfl
            obtain ⟨e, he, hends⟩ := hwk a b hab
            exact ⟨e, fun hse => hz_nk ((hkeep_se z e hse).mpr he), hends⟩
          have h2 : Relation.EqvGen (M.stepAvoidEdge z) u_k z := by
            refine hwalk_avoid w (fun a b hab => ?_) u_k z hua hzv
            obtain ⟨_, e, he⟩ := SimpleGraph.Walk.adj_of_mem_edges w hab
            refine ⟨e, fun hse => ?_, he⟩
            have he_q : Quot.mk M.vStep e = q_next ∨ Quot.mk M.vStep (M.t0 e) = q_next := by
              rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
              · right; rw [h]
              · left; rw [h]
              · right; rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 z)).symm
              · left; rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 z)).symm
            rcases he with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases he_q with h1' | h2'
            · exact hq_in (h1' ▸ ha ▸ SimpleGraph.Walk.fst_mem_support_of_mem_edges w hab)
            · exact hq_in (h2' ▸ hb ▸ SimpleGraph.Walk.snd_mem_support_of_mem_edges w hab)
            · exact hq_in (h1' ▸ hb ▸ SimpleGraph.Walk.snd_mem_support_of_mem_edges w hab)
            · exact hq_in (h2' ▸ ha ▸ SimpleGraph.Walk.fst_mem_support_of_mem_edges w hab)
          exact (Relation.EqvGen.trans _ u_k _ h1 h2).symm
        · let w_ext := w.append (SimpleGraph.Walk.cons hz_adj SimpleGraph.Walk.nil)
          have hw_ext_p : w_ext.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            have hsupp : w_ext.support = w.support ++ [q_next] := by
              simp [w_ext, SimpleGraph.Walk.support_append]
            rw [hsupp, List.nodup_append]
            exact ⟨hwp.support_nodup, List.nodup_singleton _, fun a ha b hb hab => by
              simp at hb; subst hb; subst hab; exact hq_in ha⟩
          have hw_ext_len : w_ext.length = l_max + 1 := by simp [w_ext, hwlen]
          have hw_ext_tail : ∀ q ∈ w_ext.support.tail, q ∉ V_keep := by
            intro q hq
            have hsupp : w_ext.support = w.support ++ [q_next] := by
              simp [w_ext, SimpleGraph.Walk.support_append]
            rw [hsupp] at hq
            cases hw_s : w.support with
            | nil => exact (SimpleGraph.Walk.support_ne_nil w hw_s).elim
            | cons a t =>
              rw [hw_s, List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hq
              rcases hq with ht | rfl
              · exact htail_out q (by rw [hw_s]; exact ht)
              · exact hq_keep
          have hle := hl_max (l_max + 1) ⟨u, q_next, w_ext, hw_ext_p, hw_ext_len, hu_keep, hw_ext_tail⟩
          omega
    exact ⟨y, hy_nk, Or.inl (pendant_of_unique_edge_at_vertex hM (fun h => hne_vp (hy1.symm.trans (h.trans hy2))) huniq)⟩

public section

/-- **Peeling a sphere `NodeMap` down to a connected subgraph (with vertex-rotation skipping):**
given a valid sphere `NodeMap` `M` (`M.IsValid`, `M.eulerChar = 2`) and a nonempty edge-closed
predicate `keep : Fin M.F → Prop` whose kept edges form a connected subgraph of `M.toMap.graph`,
repeatedly deleting non-bridge edges and pendant edges outside `keep` yields a valid sphere
`NodeMap` `M'` whose flags biject with `{z : Fin M.F // keep z}`, preserving `lab`, `t0`, `t2`,
`SameVertex`, `SameEdge`, leaving untouched faces unchanged, and mapping `M'.t1 (e z)` to the first
kept flag along the vertex rotation `(M.t1 ∘ M.t2)^[k] (M.t1 z)`, and whose `SameFace` on kept
flags contains `EqvGen (M.faceStepOff keep)`. -/
theorem NodeMap.peelToConnectedSubgraph_rot_sf {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {keep : Fin M.F → Prop} (hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b))
    (hkeep_ne : ∃ z, keep z)
    (hkeep_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u))) :
    ∃ (M' : NodeMap) (e : {z : Fin M.F // keep z} ≃ Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ z : {z : Fin M.F // keep z}, M'.lab (e z) = M.lab z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t0 (e z))).1 = M.t0 z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t2 (e z))).1 = M.t2 z.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameVertex (e a) (e b) ↔ M.SameVertex a.1 b.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameEdge (e a) (e b) ↔ M.SameEdge a.1 b.1) ∧
      (∀ f : {z : Fin M.F // keep z}, (∀ w : Fin M.F, M.SameFace f.1 w → keep w) →
        (∀ n : ℕ, (e.symm (M'.faceStep^[n] (e f))).1 = M.faceStep^[n] f.1) ∧
        M'.faceLength (e f) = M.faceLength f.1 ∧
        (∀ w : {z : Fin M.F // keep z}, M'.SameFace (e f) (e w) ↔ M.SameFace f.1 w.1) ∧
        (∀ ω : List ℕ, M.AppearsAround f.1 ω → M'.AppearsAround (e f) ω)) ∧
      (∀ (z : {z : Fin M.F // keep z}) (k : ℕ),
        (∀ i < k, ¬ keep ((M.t1 ∘ M.t2)^[i] (M.t1 z.1))) →
        keep ((M.t1 ∘ M.t2)^[k] (M.t1 z.1)) →
        (e.symm (M'.t1 (e z))).1 = (M.t1 ∘ M.t2)^[k] (M.t1 z.1)) ∧
      (∀ a b : {z : Fin M.F // keep z},
        Relation.EqvGen (M.toMap.faceStepOff keep) a.1 b.1 → M'.SameFace (e a) (e b)) := by
  classical
  suffices h : ∀ (n : ℕ) (M : NodeMap), M.IsValid → M.eulerChar = 2 →
      ∀ (keep : Fin M.F → Prop),
        Nat.card {z : Fin M.F // ¬ keep z} = n →
        (∀ a b, M.SameEdge a b → (keep a ↔ keep b)) →
        (∃ z, keep z) →
        (∀ a b : Fin M.F, keep a → keep b →
          ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
            ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
              ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
               (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u))) →
        ∃ (M' : NodeMap) (e : {z : Fin M.F // keep z} ≃ Fin M'.F),
          M'.IsValid ∧ M'.eulerChar = 2 ∧
          (∀ z : {z : Fin M.F // keep z}, M'.lab (e z) = M.lab z.1) ∧
          (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t0 (e z))).1 = M.t0 z.1) ∧
          (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t2 (e z))).1 = M.t2 z.1) ∧
          (∀ a b : {z : Fin M.F // keep z}, M'.SameVertex (e a) (e b) ↔ M.SameVertex a.1 b.1) ∧
          (∀ a b : {z : Fin M.F // keep z}, M'.SameEdge (e a) (e b) ↔ M.SameEdge a.1 b.1) ∧
          (∀ f : {z : Fin M.F // keep z}, (∀ w : Fin M.F, M.SameFace f.1 w → keep w) →
            (∀ k : ℕ, (e.symm (M'.faceStep^[k] (e f))).1 = M.faceStep^[k] f.1) ∧
            M'.faceLength (e f) = M.faceLength f.1 ∧
            (∀ w : {z : Fin M.F // keep z}, M'.SameFace (e f) (e w) ↔ M.SameFace f.1 w.1) ∧
            (∀ ω : List ℕ, M.AppearsAround f.1 ω → M'.AppearsAround (e f) ω)) ∧
          (∀ (z : {z : Fin M.F // keep z}) (k : ℕ),
            (∀ i < k, ¬ keep ((M.t1 ∘ M.t2)^[i] (M.t1 z.1))) →
            keep ((M.t1 ∘ M.t2)^[k] (M.t1 z.1)) →
            (e.symm (M'.t1 (e z))).1 = (M.t1 ∘ M.t2)^[k] (M.t1 z.1)) ∧
          (∀ a b : {z : Fin M.F // keep z},
            Relation.EqvGen (M.toMap.faceStepOff keep) a.1 b.1 → M'.SameFace (e a) (e b)) by
    exact h (Nat.card {z : Fin M.F // ¬ keep z}) M hM hχ keep rfl hkeep_se hkeep_ne hkeep_conn
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hM hχ keep hcard hkeep_se hkeep_ne hkeep_conn
    by_cases hall : ∀ z : Fin M.F, keep z
    · refine ⟨M, Equiv.subtypeUnivEquiv hall, hM, hχ, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => ⟨fun _ => rfl, rfl, fun _ => Iff.rfl, fun _ h => h⟩,
        fun z k hlt _ => ?_, fun a b hab => ?_⟩
      · cases k with
        | zero => rfl
        | succ k' => exact absurd (hall (M.t1 z.1)) (hlt 0 (Nat.zero_lt_succ k'))
      · exact Map.sameFace_iff_eqvGen.mpr (hab.mono fun u v huv => by
          rcases huv with hf | ⟨_, hnk⟩
          · exact hf
          · exact (hnk (hall u)).elim)
    · push Not at hall
      have hdel_ex : ∃ x : Fin M.F, ¬ keep x ∧
          ((¬ M.SameFace x (M.t2 x)) ∨ (M.t1 x = M.t2 x ∨ M.t1 (M.t0 x) = M.t0 (M.t2 x))) := by
        by_cases hnb : ∃ x : Fin M.F, ¬ keep x ∧ ¬ M.SameFace x (M.t2 x)
        · obtain ⟨x, hnk, hnf⟩ := hnb; exact ⟨x, hnk, Or.inl hnf⟩
        · push Not at hnb
          obtain ⟨x, hnk, hpend⟩ := exists_pendant_outside_keep hM.1 hχ hkeep_se hkeep_ne hkeep_conn hall hnb
          exact ⟨x, hnk, Or.inr hpend⟩
      obtain ⟨x, hx_nk, hx_kind⟩ := hdel_ex
      have hE2 : 2 ≤ Nat.card (Quot M.eStep) := by
        have hfin_e : Finite (Quot M.eStep) := Finite.of_surjective (Quot.mk M.eStep) Quot.exists_rep
        let _ : Fintype (Quot M.eStep) := Fintype.ofFinite _
        obtain ⟨z₀, hz₀⟩ := hkeep_ne
        have hne : Quot.mk M.eStep x ≠ Quot.mk M.eStep z₀ := fun h => hx_nk ((hkeep_se x z₀ h).mpr hz₀)
        have hcard2 : ({Quot.mk M.eStep x, Quot.mk M.eStep z₀} : Finset (Quot M.eStep)).card = 2 :=
          Finset.card_pair hne
        have hle : ({Quot.mk M.eStep x, Quot.mk M.eStep z₀} : Finset (Quot M.eStep)).card ≤
            Fintype.card (Quot M.eStep) := Finset.card_le_univ _
        rw [hcard2, ← Nat.card_eq_fintype_card] at hle
        exact hle
      let M₁ := M.deleteEdge x
      let eqv := M.toMap.deleteEdgeEquiv x
      have hM₁_props : M₁.toMap.IsClosed ∧ M₁.eulerChar = 2 ∧
          (∀ a b : Fin M₁.F,
            (¬ M.SameFace x (eqv a).1 ∧ ¬ M.SameFace (M.t2 x) (eqv a).1) →
            (M₁.SameFace a b ↔ M.SameFace (eqv a).1 (eqv b).1)) ∧
          (∀ a b : Fin M₁.F,
            (M.SameFace (eqv a).1 (eqv b).1 ∨
              (M.SameFace x (eqv a).1 ∧ M.SameFace (M.t2 x) (eqv b).1) ∨
              (M.SameFace (M.t2 x) (eqv a).1 ∧ M.SameFace x (eqv b).1)) →
            M₁.SameFace a b) := by
        rcases hx_kind with hnf | hpend
        · obtain ⟨hcl, _, hsf, _, hχ', _⟩ := Map.deleteEdge_of_not_sameFace hM.1 x hE2 hnf
          refine ⟨hcl, hχ'.trans hχ, fun a b ⟨h1, h2⟩ => ?_, fun a b h => (hsf a b).mpr h⟩
          rw [hsf a b]; tauto
        · obtain ⟨hcl, _, hsf, _, hχ', _⟩ := Map.deleteEdge_of_pendant hM.1 x hE2 hpend
          have hsf_xt2 : M.SameFace x (M.t2 x) := by
            rcases hpend with hp | hp
            · exact hp ▸ M.sameFace_t1 x
            · exact (M.sameFace_t0 x).trans ((hp ▸ M.sameFace_t1 (M.t0 x)).trans (M.sameFace_t0 (M.t2 x)).symm)
          refine ⟨hcl, hχ'.trans hχ, fun a b _ => hsf a b, fun a b h => (hsf a b).mpr ?_⟩
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · exact h1.symm.trans (hsf_xt2.trans h2)
          · exact h1.symm.trans (hsf_xt2.symm.trans h2)
      obtain ⟨hM₁_cl, hM₁_χ, hM₁_sf, hM₁_sf_of⟩ := hM₁_props
      have hM₁_val : M₁.IsValid := M.deleteEdge_isValid hM x hM₁_cl
      let keep₁ : Fin M₁.F → Prop := fun z => keep (eqv z).1
      have hkeep₁_se : ∀ a b, M₁.SameEdge a b → (keep₁ a ↔ keep₁ b) := fun a b h =>
        hkeep_se _ _ ((Map.deleteEdge_sameEdge_iff hM.1 x a b).mp h)
      have hkeep_not_se_x : ∀ z : Fin M.F, keep z → ¬ M.SameEdge x z := fun z hz hse =>
        hx_nk ((hkeep_se x z hse).mpr hz)
      let e_step : {z : Fin M.F // keep z} ≃ {z : Fin M₁.F // keep₁ z} :=
        { toFun := fun z => ⟨eqv.symm ⟨z.1, hkeep_not_se_x z.1 z.2⟩, by
            dsimp only [keep₁]; rw [Equiv.apply_symm_apply]; exact z.2⟩
          invFun := fun z => ⟨(eqv z.1).1, z.2⟩
          left_inv := fun z => Subtype.ext (by simp)
          right_inv := fun z => Subtype.ext (by apply eqv.injective; apply Subtype.ext; simp) }
      have he_step_val : ∀ z : {z : Fin M.F // keep z}, (eqv (e_step z).1).1 = z.1 := fun z => by
        simp [e_step]
      have hkeep₁_ne : ∃ z, keep₁ z := by
        obtain ⟨z₀, hz₀⟩ := hkeep_ne; exact ⟨(e_step ⟨z₀, hz₀⟩).1, (e_step ⟨z₀, hz₀⟩).2⟩
      have hlt_n : Nat.card {z : Fin M₁.F // ¬ keep₁ z} < n := by
        have hF : M₁.F + 4 = M.F := Map.deleteEdge_F_add_four hM.1 x
        have hsumM := Nat.card_congr (Equiv.sumCompl keep)
        have hsumM₁ := Nat.card_congr (Equiv.sumCompl keep₁)
        rw [Nat.card_sum, Nat.card_fin] at hsumM hsumM₁
        have hkeep_eq : Nat.card {z : Fin M.F // keep z} = Nat.card {z : Fin M₁.F // keep₁ z} :=
          Nat.card_congr e_step
        omega
      have hkeep₁_conn : ∀ a b : Fin M₁.F, keep₁ a → keep₁ b →
          ∃ w : M₁.toMap.graph.Walk (Quot.mk M₁.vStep a) (Quot.mk M₁.vStep b),
            ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M₁.F, keep₁ z ∧
              ((Quot.mk M₁.vStep z = u ∧ Quot.mk M₁.vStep (M₁.t0 z) = v) ∨
               (Quot.mk M₁.vStep z = v ∧ Quot.mk M₁.vStep (M₁.t0 z) = u)) := by
        intro a b ha hb
        obtain ⟨w, hw⟩ := hkeep_conn (eqv a).1 (eqv b).1 ha hb
        have hlift : ∀ {u v : Quot M.vStep} (q : M.toMap.graph.Walk u v),
            (∀ p r, s(p, r) ∈ q.edges → ∃ z : Fin M.F, keep z ∧
              ((Quot.mk M.vStep z = p ∧ Quot.mk M.vStep (M.t0 z) = r) ∨
               (Quot.mk M.vStep z = r ∧ Quot.mk M.vStep (M.t0 z) = p))) →
            ∀ fa fb : Fin M₁.F, Quot.mk M.vStep (eqv fa).1 = u → Quot.mk M.vStep (eqv fb).1 = v →
            ∃ w₁ : M₁.toMap.graph.Walk (Quot.mk M₁.vStep fa) (Quot.mk M₁.vStep fb),
              ∀ p r, s(p, r) ∈ w₁.edges → ∃ z : Fin M₁.F, keep₁ z ∧
                ((Quot.mk M₁.vStep z = p ∧ Quot.mk M₁.vStep (M₁.t0 z) = r) ∨
                 (Quot.mk M₁.vStep z = r ∧ Quot.mk M₁.vStep (M₁.t0 z) = p)) := by
          intro u v q
          induction q with
          | nil =>
            intro _ fa fb h1 h2
            have hsv : M₁.SameVertex fa fb := (Map.deleteEdge_sameVertex_iff hM.1 x fa fb).mpr (h1.trans h2.symm)
            rw [hsv]; exact ⟨SimpleGraph.Walk.nil, fun _ _ h => by simp at h⟩
          | @cons p r c hpr rest ih =>
            intro hq fa fb h1 h2
            obtain ⟨z, hz_k, hzr⟩ := hq p r (by simp [SimpleGraph.Walk.edges_cons])
            let z₁ : Fin M₁.F := (e_step ⟨z, hz_k⟩).1
            have hz₁_k : keep₁ z₁ := (e_step ⟨z, hz_k⟩).2
            have hz₁_val : (eqv z₁).1 = z := he_step_val ⟨z, hz_k⟩
            have hz₁_t0 : (eqv (M₁.t0 z₁)).1 = M.t0 z := by
              change (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 z₁)).1 = M.t0 z
              rw [Map.deleteEdgeEquiv_t0, hz₁_val]
            have hne_pr : p ≠ r := M.toMap.graph.ne_of_adj hpr
            have hrest := ih (fun s t hst => hq s t (List.mem_cons_of_mem _ hst))
            rcases hzr with ⟨hzp, hzr'⟩ | ⟨hzr', hzp⟩
            · have hfa : Quot.mk M₁.vStep fa = Quot.mk M₁.vStep z₁ :=
                (Map.deleteEdge_sameVertex_iff hM.1 x fa z₁).mpr (h1.trans (hzp.symm.trans (by rw [hz₁_val])))
              have hadj₁ : M₁.toMap.graph.Adj (Quot.mk M₁.vStep z₁) (Quot.mk M₁.vStep (M₁.t0 z₁)) := by
                refine ⟨fun h => ?_, z₁, Or.inl ⟨rfl, rfl⟩⟩
                have hsv_z := (Map.deleteEdge_sameVertex_iff hM.1 x z₁ (M₁.t0 z₁)).mp h
                rw [hz₁_val, hz₁_t0] at hsv_z
                exact hne_pr (hzp.symm.trans (hsv_z.trans hzr'))
              obtain ⟨w_r, hw_r⟩ := hrest (M₁.t0 z₁) fb (hz₁_t0.symm ▸ hzr') h2
              rw [hfa]
              refine ⟨SimpleGraph.Walk.cons hadj₁ w_r, fun s t hst => ?_⟩
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hst
              rcases hst with heq | hst'
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨z₁, hz₁_k, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨z₁, hz₁_k, Or.inr ⟨rfl, rfl⟩⟩
              · exact hw_r s t hst'
            · have hfa : Quot.mk M₁.vStep fa = Quot.mk M₁.vStep (M₁.t0 z₁) :=
                (Map.deleteEdge_sameVertex_iff hM.1 x fa (M₁.t0 z₁)).mpr (h1.trans (hzp.symm.trans (by rw [hz₁_t0])))
              have hadj₁ : M₁.toMap.graph.Adj (Quot.mk M₁.vStep (M₁.t0 z₁)) (Quot.mk M₁.vStep z₁) := by
                refine ⟨fun h => ?_, z₁, Or.inr ⟨rfl, rfl⟩⟩
                have hsv_z := (Map.deleteEdge_sameVertex_iff hM.1 x (M₁.t0 z₁) z₁).mp h
                rw [hz₁_t0, hz₁_val] at hsv_z
                exact hne_pr (hzp.symm.trans (hsv_z.trans hzr'))
              obtain ⟨w_r, hw_r⟩ := hrest z₁ fb (hz₁_val.symm ▸ hzr') h2
              rw [hfa]
              refine ⟨SimpleGraph.Walk.cons hadj₁ w_r, fun s t hst => ?_⟩
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hst
              rcases hst with heq | hst'
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨z₁, hz₁_k, Or.inr ⟨rfl, rfl⟩⟩
                · exact ⟨z₁, hz₁_k, Or.inl ⟨rfl, rfl⟩⟩
              · exact hw_r s t hst'
        exact hlift w hw a b rfl rfl
      obtain ⟨M', e₁, hM'v, hM'χ, hlab₁, ht0₁, ht2₁, hsv₁, hse₁, hface₁, hrot₁, hsf₁⟩ :=
        ih _ hlt_n M₁ hM₁_val hM₁_χ keep₁ rfl hkeep₁_se hkeep₁_ne hkeep₁_conn
      let e : {z : Fin M.F // keep z} ≃ Fin M'.F := e_step.trans e₁
      refine ⟨M', e, hM'v, hM'χ,
        fun z => by rw [show e z = e₁ (e_step z) from rfl, hlab₁]; exact congrArg M.lab (he_step_val z),
        fun z => by
          have h1 := ht0₁ (e_step z)
          change (eqv (e₁.symm (M'.t0 (e₁ (e_step z)))).1).1 = M.t0 z.1
          rw [h1]
          change (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 (e_step z).1)).1 = M.t0 z.1
          rw [Map.deleteEdgeEquiv_t0, he_step_val z],
        fun z => by
          have h1 := ht2₁ (e_step z)
          change (eqv (e₁.symm (M'.t2 (e₁ (e_step z)))).1).1 = M.t2 z.1
          rw [h1]
          change (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t2 (e_step z).1)).1 = M.t2 z.1
          rw [Map.deleteEdgeEquiv_t2, he_step_val z],
        fun a b => (hsv₁ (e_step a) (e_step b)).trans (by
          rw [Map.deleteEdge_sameVertex_iff hM.1 x (e_step a).1 (e_step b).1, he_step_val a, he_step_val b]),
        fun a b => (hse₁ (e_step a) (e_step b)).trans (by
          rw [Map.deleteEdge_sameEdge_iff hM.1 x (e_step a).1 (e_step b).1, he_step_val a, he_step_val b]),
        fun f hf => ?_,
        fun z k hlt hkeep_k => ?_,
        fun a b hab => ?_⟩
      have hf_off1 : ¬ M.SameFace x f.1 := fun h => hx_nk (hf x h.symm)
      have hf_off2 : ¬ M.SameFace (M.t2 x) f.1 := fun h =>
        hx_nk ((hkeep_se x (M.t2 x) (M.sameEdge_t2 x)).mpr (hf (M.t2 x) h.symm))
      have hf_all1 : ∀ w₁ : Fin M₁.F, M₁.SameFace (e_step f).1 w₁ → keep₁ w₁ := by
        intro w₁ hw₁
        have hsf_M : M.SameFace f.1 (eqv w₁).1 := by
          have := (hM₁_sf (e_step f).1 w₁ ⟨by rw [he_step_val f]; exact hf_off1,
            by rw [he_step_val f]; exact hf_off2⟩).mp hw₁
          rwa [he_step_val f] at this
        exact hf _ hsf_M
      have hiter_M₁ : ∀ k : ℕ, (eqv (M₁.faceStep^[k] (e_step f).1)).1 = M.faceStep^[k] f.1 := by
        intro k
        induction k with
        | zero => exact he_step_val f
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have h1 : ¬ M.SameFace x (eqv (M₁.faceStep^[k] (e_step f).1)).1 := by
            rw [ihk]; exact fun h => hf_off1 (h.trans (M.sameFace_faceStep_iterate f.1 k).symm)
          have h2 : ¬ M.SameFace (M.t2 x) (eqv (M₁.faceStep^[k] (e_step f).1)).1 := by
            rw [ihk]; exact fun h => hf_off2 (h.trans (M.sameFace_faceStep_iterate f.1 k).symm)
          rw [deleteEdge_faceStep_untouched hM.1 x _ h1 h2, ihk]
      have hfl_M₁ : M₁.faceLength (e_step f).1 = M.faceLength f.1 := by
        unfold Map.faceLength
        rw [Function.minimalPeriod_eq_minimalPeriod_iff]
        intro k
        change M₁.faceStep^[k] (e_step f).1 = (e_step f).1 ↔ M.faceStep^[k] f.1 = f.1
        constructor
        · intro hk; have := congrArg (fun z => (eqv z).1) hk; rw [hiter_M₁ k, he_step_val f] at this; exact this
        · intro hk; apply eqv.injective; apply Subtype.ext; rw [hiter_M₁ k, he_step_val f]; exact hk
      have happ_M₁ : ∀ ω : List ℕ, M.AppearsAround f.1 ω → M₁.AppearsAround (e_step f).1 ω := by
        intro ω hω
        obtain ⟨r, hfr, pos, hsm, hlt_p, hlab_p⟩ := hω
        have hr_k : keep r := hf r hfr
        let r₁ : Fin M₁.F := (e_step ⟨r, hr_k⟩).1
        have hr_off1 : ¬ M.SameFace x r := fun h => hf_off1 (h.trans hfr.symm)
        have hr_off2 : ¬ M.SameFace (M.t2 x) r := fun h => hf_off2 (h.trans hfr.symm)
        have hiter_r₁ : ∀ k : ℕ, (eqv (M₁.faceStep^[k] r₁)).1 = M.faceStep^[k] r := by
          intro k; induction k with
          | zero => exact he_step_val ⟨r, hr_k⟩
          | succ k ihk =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            have h1 : ¬ M.SameFace x (eqv (M₁.faceStep^[k] r₁)).1 := by
              rw [ihk]; exact fun h => hr_off1 (h.trans (M.sameFace_faceStep_iterate r k).symm)
            have h2 : ¬ M.SameFace (M.t2 x) (eqv (M₁.faceStep^[k] r₁)).1 := by
              rw [ihk]; exact fun h => hr_off2 (h.trans (M.sameFace_faceStep_iterate r k).symm)
            rw [deleteEdge_faceStep_untouched hM.1 x _ h1 h2, ihk]
        have hfl_r₁ : M₁.faceLength r₁ = M.faceLength r := by
          unfold Map.faceLength; rw [Function.minimalPeriod_eq_minimalPeriod_iff]; intro k
          change M₁.faceStep^[k] r₁ = r₁ ↔ M.faceStep^[k] r = r
          constructor
          · intro hk; have := congrArg (fun z => (eqv z).1) hk; rw [hiter_r₁ k, he_step_val ⟨r, hr_k⟩] at this; exact this
          · intro hk; apply eqv.injective; apply Subtype.ext; rw [hiter_r₁ k, he_step_val ⟨r, hr_k⟩]; exact hk
        have hsf_r₁ : M₁.SameFace (e_step f).1 r₁ :=
          (hM₁_sf (e_step f).1 r₁ ⟨by rw [he_step_val f]; exact hf_off1,
            by rw [he_step_val f]; exact hf_off2⟩).mpr (by rw [he_step_val f, he_step_val ⟨r, hr_k⟩]; exact hfr)
        refine ⟨r₁, hsf_r₁, pos, hsm, fun i => by rw [hfl_r₁]; exact hlt_p i, fun i => ?_⟩
        change M.lab (eqv (M₁.faceStep^[pos i] r₁)).1 = some ω[i]
        rw [hiter_r₁ (pos i)]
        exact hlab_p i
      obtain ⟨hiter', hfl', hsf', happ'⟩ := hface₁ (e_step f) hf_all1
      refine ⟨fun k => ?_, hfl'.trans hfl_M₁, fun w => ?_, fun ω hω => happ' ω (happ_M₁ ω hω)⟩
      · change (eqv (e₁.symm (M'.faceStep^[k] (e₁ (e_step f)))).1).1 = M.faceStep^[k] f.1
        rw [hiter' k, hiter_M₁ k]
      · rw [show e f = e₁ (e_step f) from rfl, show e w = e₁ (e_step w) from rfl, hsf' (e_step w)]
        have := hM₁_sf (e_step f).1 (e_step w).1 ⟨by rw [he_step_val f]; exact hf_off1,
          by rw [he_step_val f]; exact hf_off2⟩
        rwa [he_step_val f, he_step_val w] at this
      · let s : ℕ → Fin M.F := fun i => (M.t1 ∘ M.t2)^[i] (M.t1 z.1)
        have hs_succ : ∀ i, s (i + 1) = M.t1 (M.t2 (s i)) := fun i =>
          Function.iterate_succ_apply' (M.t1 ∘ M.t2) i (M.t1 z.1)
        have hnot_se_k : ¬ M.SameEdge x (s k) := hkeep_not_se_x (s k) hkeep_k
        have hstep_from : ∀ (d : ℕ) (i : ℕ) (w : Fin M₁.F),
            i + d = k → (eqv w).1 = s i →
            ∃ j : ℕ, (∀ m < j, ¬ keep₁ ((M₁.t1 ∘ M₁.t2)^[m] w)) ∧
              (eqv ((M₁.t1 ∘ M₁.t2)^[j] w)).1 = s k := by
          intro d
          induction d using Nat.strong_induction_on with
          | _ d ihd =>
            intro i w hid hw
            by_cases hik : i = k
            · exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), by simpa [hik] using hw⟩
            · have hi_lt : i < k := by omega
              have hw_nk : ¬ keep₁ w := by dsimp only [keep₁]; rw [hw]; exact hlt i hi_lt
              let w2 : Fin M₁.F := M₁.t2 w
              have hw2_val : (eqv w2).1 = M.t2 (s i) := by
                change (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t2 w)).1 = M.t2 (s i)
                rw [Map.deleteEdgeEquiv_t2, hw]
              have hcases := Map.deleteEdgeEquiv_t1_cases hM.1 x w2
              dsimp only at hcases
              rw [hw2_val] at hcases
              change (¬ M.SameEdge x (M.t1 (M.t2 (s i))) ∧ (eqv (M₁.t1 w2)).1 = M.t1 (M.t2 (s i))) ∨
                (M.SameEdge x (M.t1 (M.t2 (s i))) ∧ ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.t2 (s i))))) ∧
                  (eqv (M₁.t1 w2)).1 = M.t1 (M.t2 (M.t1 (M.t2 (s i))))) ∨
                (M.SameEdge x (M.t1 (M.t2 (s i))) ∧ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.t2 (s i))))) ∧
                  ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.t2 (M.t1 (M.t2 (s i))))))) ∧
                  (eqv (M₁.t1 w2)).1 = M.t1 (M.t2 (M.t1 (M.t2 (M.t1 (M.t2 (s i))))))) at hcases
              rw [← hs_succ i, ← hs_succ (i + 1), ← hs_succ (i + 2)] at hcases
              have hnext : ∃ δ : ℕ, 1 ≤ δ ∧ i + δ ≤ k ∧ (eqv (M₁.t1 w2)).1 = s (i + δ) := by
                rcases hcases with ⟨_, heq⟩ | ⟨hse1, _, heq⟩ | ⟨hse1, hse2, _, heq⟩
                · exact ⟨1, by omega, by omega, heq⟩
                · have hne1 : i + 1 ≠ k := fun h => hnot_se_k (h ▸ hse1)
                  exact ⟨2, by omega, by omega, heq⟩
                · have hne1 : i + 1 ≠ k := fun h => hnot_se_k (h ▸ hse1)
                  have hne2 : i + 2 ≠ k := fun h => hnot_se_k (h ▸ hse2)
                  exact ⟨3, by omega, by omega, heq⟩
              obtain ⟨δ, hδ1, hle_k, heq_next⟩ := hnext
              obtain ⟨j', hj'_lt, hj'_eq⟩ := ihd (k - (i + δ)) (by omega) (i + δ) (M₁.t1 w2) (by omega) heq_next
              refine ⟨j' + 1, fun m hm => ?_, ?_⟩
              · cases m with
                | zero => exact hw_nk
                | succ m' =>
                  rw [Function.iterate_succ_apply]
                  exact hj'_lt m' (by omega)
              · rw [Function.iterate_succ_apply]
                exact hj'_eq
        have hinit : ∃ i₀ ≤ k, (eqv (M₁.t1 (e_step z).1)).1 = s i₀ := by
          have hcases := Map.deleteEdgeEquiv_t1_cases hM.1 x (e_step z).1
          dsimp only at hcases
          rw [he_step_val z] at hcases
          have hs0 : M.t1 z.1 = s 0 := rfl
          change (¬ M.SameEdge x (M.t1 z.1) ∧ (eqv (M₁.t1 (e_step z).1)).1 = M.t1 z.1) ∨
            (M.SameEdge x (M.t1 z.1) ∧ ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 z.1))) ∧
              (eqv (M₁.t1 (e_step z).1)).1 = M.t1 (M.t2 (M.t1 z.1))) ∨
            (M.SameEdge x (M.t1 z.1) ∧ M.SameEdge x (M.t1 (M.t2 (M.t1 z.1))) ∧
              ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.t2 (M.t1 z.1))))) ∧
              (eqv (M₁.t1 (e_step z).1)).1 = M.t1 (M.t2 (M.t1 (M.t2 (M.t1 z.1))))) at hcases
          rw [hs0, ← hs_succ 0, ← hs_succ 1] at hcases
          rcases hcases with ⟨_, heq⟩ | ⟨hse0, _, heq⟩ | ⟨hse0, hse1, _, heq⟩
          · exact ⟨0, by omega, heq⟩
          · have hne0 : 0 ≠ k := fun h => hnot_se_k (h ▸ hse0)
            exact ⟨1, by omega, heq⟩
          · have hne0 : 0 ≠ k := fun h => hnot_se_k (h ▸ hse0)
            have hne1 : 1 ≠ k := fun h => hnot_se_k (h ▸ hse1)
            exact ⟨2, by omega, heq⟩
        obtain ⟨i₀, hi₀_le, hi₀_eq⟩ := hinit
        obtain ⟨k₁, hk₁_lt, hk₁_eq⟩ := hstep_from (k - i₀) i₀ (M₁.t1 (e_step z).1) (by omega) hi₀_eq
        have hk₁_keep : keep₁ ((M₁.t1 ∘ M₁.t2)^[k₁] (M₁.t1 (e_step z).1)) := by
          dsimp only [keep₁]; rw [hk₁_eq]; exact hkeep_k
        have hrot_res := hrot₁ (e_step z) k₁ hk₁_lt hk₁_keep
        change (eqv (e₁.symm (M'.t1 (e₁ (e_step z)))).1).1 = s k
        rw [hrot_res, hk₁_eq]
      · -- Lift `EqvGen (M.faceStepOff keep) a.1 b.1` to `EqvGen (M₁.faceStepOff keep₁) (e_step a).1 (e_step b).1`.
        have hex_w0 : ∃ w₀ : Fin M₁.F, M.SameFace x (eqv w₀).1 ∨ M.SameFace (M.t2 x) (eqv w₀).1 := by
          obtain ⟨z₀, hz₀⟩ := hkeep_ne
          have hconn : Relation.EqvGen M.step x z₀ := hM.1.2.2.2.2 x z₀
          have hsymm : ∀ u v, M.step u v → M.step v u := by
            intro u v huv; rcases huv with rfl | rfl | rfl
            · exact Or.inl (hM.1.t0_t0 u).symm
            · exact Or.inr (Or.inl (hM.1.t1_t1 u).symm)
            · exact Or.inr (Or.inr (hM.1.t2_t2 u).symm)
          have hrt : Relation.ReflTransGen M.step x z₀ := by
            have hrev : ∀ {p q}, Relation.ReflTransGen M.step p q → Relation.ReflTransGen M.step q p := by
              intro p q h
              induction h with
              | refl => exact .refl
              | tail _ hs iht => exact .head (hsymm _ _ hs) iht
            have hconv : ∀ p q, Relation.EqvGen M.step p q → Relation.ReflTransGen M.step p q := by
              intro p q hpq
              induction hpq with
              | refl _ => exact .refl
              | symm _ _ _ ihs => exact hrev ihs
              | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
              | rel _ _ h => exact .single h
            exact hconv x z₀ hconn
          have hstep_ex : ∀ {u : Fin M.F}, Relation.ReflTransGen M.step u z₀ → M.SameEdge x u →
              ∃ w₀ : Fin M₁.F, M.SameFace x (eqv w₀).1 ∨ M.SameFace (M.t2 x) (eqv w₀).1 := by
            intro u hru
            induction hru using Relation.ReflTransGen.head_induction_on with
            | refl => intro hse; exact (hkeep_not_se_x z₀ hz₀ hse).elim
            | @head p q hpq _ ihu =>
              intro hpx
              by_cases hqx : M.SameEdge x q
              · exact ihu hqx
              · refine ⟨eqv.symm ⟨q, hqx⟩, ?_⟩
                have hqval : (eqv (eqv.symm ⟨q, hqx⟩)).1 = q := by simp
                rw [hqval]
                have hp_sf : M.SameFace x p ∨ M.SameFace (M.t2 x) p := by
                  rcases (M.sameEdge_iff hM.1).mp hpx with rfl | rfl | rfl | rfl
                  · exact Or.inl (M.sameFace_refl _)
                  · exact Or.inl (M.sameFace_t0 _)
                  · exact Or.inr (M.sameFace_refl _)
                  · exact Or.inr (M.sameFace_t0 _)
                rcases hpq with rfl | rfl | rfl
                · exact (hqx (hpx.trans (M.sameEdge_t0 p))).elim
                · exact hp_sf.imp (fun h => h.trans (M.sameFace_t1 p)) (fun h => h.trans (M.sameFace_t1 p))
                · exact (hqx (hpx.trans (M.sameEdge_t2 p))).elim
          exact hstep_ex hrt (M.sameEdge_refl x)
        obtain ⟨w₀, hw₀⟩ := hex_w0
        let R₁ := M₁.toMap.faceStepOff keep₁
        let cls : Fin M.F → Quot R₁ := fun z =>
          if h : ¬ M.SameEdge x z then Quot.mk R₁ (eqv.symm ⟨z, h⟩) else Quot.mk R₁ w₀
        have hsf_to_cls : ∀ u v : Fin M₁.F, M₁.SameFace u v → Quot.mk R₁ u = Quot.mk R₁ v := fun u v huv =>
          peel_eqvGen_cls_eq (Quot.mk R₁) (fun p q hpq => Quot.sound (Or.inl hpq))
            (Map.sameFace_iff_eqvGen.mp huv)
        have hcls_w0 : ∀ u : Fin M₁.F, (M.SameFace x (eqv u).1 ∨ M.SameFace (M.t2 x) (eqv u).1) →
            Quot.mk R₁ u = Quot.mk R₁ w₀ := fun u hu => by
          apply hsf_to_cls u w₀ (hM₁_sf_of u w₀ ?_)
          rcases hu with h1 | h1 <;> rcases hw₀ with h2 | h2
          · exact Or.inl (h1.symm.trans h2)
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · exact Or.inl (h1.symm.trans h2)
        have hcls_of_not : ∀ (z : Fin M.F) (hz : ¬ M.SameEdge x z),
            cls z = Quot.mk R₁ (eqv.symm ⟨z, hz⟩) := fun z hz => by
          dsimp only [cls]; split_ifs; rfl
        have hcls_of_se : ∀ (z : Fin M.F), M.SameEdge x z → cls z = Quot.mk R₁ w₀ := fun z hz => by
          dsimp only [cls]; split_ifs; rfl
        have hcls_step : ∀ u v, M.toMap.faceStepOff keep u v → cls u = cls v := by
          intro u v huv
          rcases huv with (rfl | rfl) | ⟨rfl, hunk⟩
          · -- `v = M.t0 u`
            by_cases hu : M.SameEdge x u
            · rw [hcls_of_se u hu, hcls_of_se (M.t0 u) (hu.trans (M.sameEdge_t0 u))]
            · have hv : ¬ M.SameEdge x (M.t0 u) := fun h => hu (h.trans (M.sameEdge_t0 u).symm)
              rw [hcls_of_not u hu, hcls_of_not (M.t0 u) hv]
              have ht0_eq : M₁.t0 (eqv.symm ⟨u, hu⟩) = eqv.symm ⟨M.t0 u, hv⟩ := by
                apply eqv.injective; apply Subtype.ext
                change (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 _)).1 = _
                rw [Map.deleteEdgeEquiv_t0]; simp [eqv]
              rw [← ht0_eq]; exact Quot.sound (Or.inl (Or.inl rfl))
          · -- `v = M.t1 u`
            by_cases hu : M.SameEdge x u <;> by_cases hv : M.SameEdge x (M.t1 u)
            · rw [hcls_of_se u hu, hcls_of_se (M.t1 u) hv]
            · rw [hcls_of_se u hu, hcls_of_not (M.t1 u) hv]
              symm
              apply hcls_w0 (eqv.symm ⟨M.t1 u, hv⟩)
              simp only [Equiv.apply_symm_apply]
              rcases (M.sameEdge_iff hM.1).mp hu with rfl | rfl | rfl | rfl
              · exact Or.inl (M.sameFace_t1 _)
              · exact Or.inl ((M.sameFace_t0 _).trans (M.sameFace_t1 _))
              · exact Or.inr (M.sameFace_t1 _)
              · exact Or.inr ((M.sameFace_t0 _).trans (M.sameFace_t1 _))
            · rw [hcls_of_not u hu, hcls_of_se (M.t1 u) hv]
              apply hcls_w0 (eqv.symm ⟨u, hu⟩)
              simp only [Equiv.apply_symm_apply]
              rcases (M.sameEdge_iff hM.1).mp hv with h | h | h | h
              · exact Or.inl (h ▸ (M.sameFace_t1 u).symm)
              · exact Or.inl ((M.sameFace_t0 x).trans (h ▸ (M.sameFace_t1 u).symm))
              · exact Or.inr (h ▸ (M.sameFace_t1 u).symm)
              · exact Or.inr ((M.sameFace_t0 (M.t2 x)).trans (h ▸ (M.sameFace_t1 u).symm))
            · rw [hcls_of_not u hu, hcls_of_not (M.t1 u) hv]
              have ht1_eq : M₁.t1 (eqv.symm ⟨u, hu⟩) = eqv.symm ⟨M.t1 u, hv⟩ := by
                apply eqv.injective; apply Subtype.ext
                change (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t1 _)).1 = _
                rw [Map.deleteEdgeEquiv_t1_of_not_sameEdge M.toMap x _ (by simpa [eqv] using hv)]
                simp [eqv]
              rw [← ht1_eq]; exact Quot.sound (Or.inl (Or.inr rfl))
          · -- `v = M.t2 u` with `¬ keep u`
            by_cases hu : M.SameEdge x u
            · rw [hcls_of_se u hu, hcls_of_se (M.t2 u) (hu.trans (M.sameEdge_t2 u))]
            · have hv : ¬ M.SameEdge x (M.t2 u) := fun h => hu (h.trans (M.sameEdge_t2 u).symm)
              rw [hcls_of_not u hu, hcls_of_not (M.t2 u) hv]
              have ht2_eq : M₁.t2 (eqv.symm ⟨u, hu⟩) = eqv.symm ⟨M.t2 u, hv⟩ := by
                apply eqv.injective; apply Subtype.ext
                change (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t2 _)).1 = _
                rw [Map.deleteEdgeEquiv_t2]; simp [eqv]
              rw [← ht2_eq]
              exact Quot.sound (Or.inr ⟨rfl, by dsimp only [keep₁]; simpa [eqv] using hunk⟩)
        have hq_eq : cls a.1 = cls b.1 := peel_eqvGen_cls_eq cls hcls_step hab
        have hna : ¬ M.SameEdge x a.1 := hkeep_not_se_x a.1 a.2
        have hnb : ¬ M.SameEdge x b.1 := hkeep_not_se_x b.1 b.2
        rw [hcls_of_not a.1 hna, hcls_of_not b.1 hnb] at hq_eq
        have heqv1 : Relation.EqvGen R₁ (e_step a).1 (e_step b).1 := Quot.eq.mp hq_eq
        exact hsf₁ (e_step a) (e_step b) heqv1

/-- Peel away all edges outside a nonempty connected kept edge set in a sphere `NodeMap`,
producing a sphere `NodeMap` whose flags biject with the kept flags, whose kept faces are untouched,
and whose `t1` is the first kept flag along the vertex rotation `(M.t1 ∘ M.t2)^[k] (M.t1 z)`. -/
theorem NodeMap.peelToConnectedSubgraph_rot {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {keep : Fin M.F → Prop} (hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b))
    (hkeep_ne : ∃ z, keep z)
    (hkeep_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u))) :
    ∃ (M' : NodeMap) (e : {z : Fin M.F // keep z} ≃ Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ z : {z : Fin M.F // keep z}, M'.lab (e z) = M.lab z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t0 (e z))).1 = M.t0 z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t2 (e z))).1 = M.t2 z.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameVertex (e a) (e b) ↔ M.SameVertex a.1 b.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameEdge (e a) (e b) ↔ M.SameEdge a.1 b.1) ∧
      (∀ f : {z : Fin M.F // keep z}, (∀ w : Fin M.F, M.SameFace f.1 w → keep w) →
        (∀ n : ℕ, (e.symm (M'.faceStep^[n] (e f))).1 = M.faceStep^[n] f.1) ∧
        M'.faceLength (e f) = M.faceLength f.1 ∧
        (∀ w : {z : Fin M.F // keep z}, M'.SameFace (e f) (e w) ↔ M.SameFace f.1 w.1) ∧
        (∀ ω : List ℕ, M.AppearsAround f.1 ω → M'.AppearsAround (e f) ω)) ∧
      (∀ (z : {z : Fin M.F // keep z}) (k : ℕ),
        (∀ i < k, ¬ keep ((M.t1 ∘ M.t2)^[i] (M.t1 z.1))) →
        keep ((M.t1 ∘ M.t2)^[k] (M.t1 z.1)) →
        (e.symm (M'.t1 (e z))).1 = (M.t1 ∘ M.t2)^[k] (M.t1 z.1)) := by
  obtain ⟨M', e, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ :=
    M.peelToConnectedSubgraph_rot_sf hM hχ hkeep_se hkeep_ne hkeep_conn
  exact ⟨M', e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Peel away all edges outside a nonempty connected kept edge set in a sphere `NodeMap`,
producing a sphere `NodeMap` whose flags biject with the kept flags and whose kept faces are
completely untouched (`faceStep`, `faceLength`, `SameFace`, `AppearsAround`). -/
theorem NodeMap.peelToConnectedSubgraph {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {keep : Fin M.F → Prop} (hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b))
    (hkeep_ne : ∃ z, keep z)
    (hkeep_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u))) :
    ∃ (M' : NodeMap) (e : {z : Fin M.F // keep z} ≃ Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ z : {z : Fin M.F // keep z}, M'.lab (e z) = M.lab z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t0 (e z))).1 = M.t0 z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t2 (e z))).1 = M.t2 z.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameVertex (e a) (e b) ↔ M.SameVertex a.1 b.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameEdge (e a) (e b) ↔ M.SameEdge a.1 b.1) ∧
      (∀ f : {z : Fin M.F // keep z}, (∀ w : Fin M.F, M.SameFace f.1 w → keep w) →
        (∀ n : ℕ, (e.symm (M'.faceStep^[n] (e f))).1 = M.faceStep^[n] f.1) ∧
        M'.faceLength (e f) = M.faceLength f.1 ∧
        (∀ w : {z : Fin M.F // keep z}, M'.SameFace (e f) (e w) ↔ M.SameFace f.1 w.1) ∧
        (∀ ω : List ℕ, M.AppearsAround f.1 ω → M'.AppearsAround (e f) ω)) := by
  obtain ⟨M', e, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
    M.peelToConnectedSubgraph_rot hM hχ hkeep_se hkeep_ne hkeep_conn
  exact ⟨M', e, h1, h2, h3, h4, h5, h6, h7, h8⟩

end

end MinorDecomp
