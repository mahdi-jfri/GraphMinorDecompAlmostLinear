module

public import MinorDecomp.Bridge.RotationRendition
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Option
import MinorDecomp.Wram.FastArithHook

/-!
# Face-cycle counting and bridge-gluing for all-positive signed rotations

This file supplies two purely combinatorial tools on all-positive `SignedRotation`s:

1. **`SignedRotation.facePerm` and `card_fStep_toMap_allPos`**: when all edge signs of `SR` are
   `true`, the face permutation `facePerm SR d = SR.rot (d.1, !d.2)` governs the `s = false`
   facial walks (`SR.toMap.faceStep (d, false) = (facePerm SR d, false)`), and the faces
   `Quot SR.toMap.fStep` are in canonical bijection with `Quotient (Perm.SameCycle.setoid (facePerm SR))`.
2. **`SignedRotation.bridge`**: given two valid, connected, all-positive `SignedRotation`s
   `SR₁, SR₂` and darts `d₁, d₂` in each, adds a single bridge edge joining `SR₁.vert d₁` to
   `SR₂.vert d₂` inside the faces of `d₁` and `d₂`. The resulting rotation system is valid,
   connected, all-positive, merges the two faces of `d₁` and `d₂` into one (giving
   `eulerChar = χ₁ + χ₂ - 2`, hence `2` for two sphere maps), and leaves every other face — in
   particular `f_out` and `f_in` — untouched with identical `AppearsAround`.
-/

@[expose] public section

namespace MinorDecomp

namespace SignedRotation

/-! ## Face permutation of an all-positive signed rotation -/

/-- Flip the end bit of a dart `(e, b)`. -/
def flipDart {m : ℕ} (d : Fin m × Bool) : Fin m × Bool :=
  (d.1, !d.2)

/-- The face permutation `d ↦ SR.rot (flipDart d)` of an all-positive signed rotation:
matches `SR.toMap.faceStep` on flags with side `s = false`. -/
def facePerm (SR : SignedRotation) : Equiv.Perm (Fin SR.m × Bool) where
  toFun d := SR.rot (flipDart d)
  invFun d := flipDart (SR.rot.symm d)
  left_inv d := by simp [flipDart]
  right_inv d := by simp [flipDart]

theorem toMapEquiv_faceStep_false {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    (d : Fin SR.m × Bool) :
    SR.toMap.faceStep (SR.toMapEquiv.symm (d, false)) =
      SR.toMapEquiv.symm (SR.facePerm d, false) := by
  apply SR.toMapEquiv.injective
  rw [toMapEquiv_faceStep]
  simp [hpos, facePerm, flipDart]

theorem toMapEquiv_faceStep_false_iterate {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    (k : ℕ) (d : Fin SR.m × Bool) :
    SR.toMap.faceStep^[k] (SR.toMapEquiv.symm (d, false)) =
      SR.toMapEquiv.symm (SR.facePerm^[k] d, false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      toMapEquiv_faceStep_false hpos]

/-- Setoid of `SR.facePerm`-cycles on darts `Fin SR.m × Bool`. -/
def faceSetoid (SR : SignedRotation) : Setoid (Fin SR.m × Bool) where
  r := SR.facePerm.SameCycle
  iseqv := ⟨fun _ => .rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Classify a flag of an all-positive `SR.toMap` by its `facePerm`-cycle. -/
def faceOrbCls (SR : SignedRotation) (x : Fin SR.toMap.F) :
    Quotient SR.faceSetoid :=
  let p := SR.toMapEquiv x
  Quotient.mk SR.faceSetoid (if p.2 then flipDart p.1 else p.1)

private theorem faceOrbCls_t0 {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    (x : Fin SR.toMap.F) : SR.faceOrbCls (SR.toMap.t0 x) = SR.faceOrbCls x := by
  unfold faceOrbCls
  rw [toMapEquiv_t0]
  dsimp only
  rw [hpos]
  cases h : (SR.toMapEquiv x).2 <;> simp [flipDart]

private theorem faceOrbCls_t1 (SR : SignedRotation) (x : Fin SR.toMap.F) :
    SR.faceOrbCls (SR.toMap.t1 x) = SR.faceOrbCls x := by
  unfold faceOrbCls
  rw [toMapEquiv_t1]
  dsimp only
  cases h : (SR.toMapEquiv x).2
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact Quotient.sound ⟨1, by simp [facePerm, flipDart]⟩
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    exact Quotient.sound ⟨-1, by simp [facePerm, flipDart]⟩

/-- For an all-positive signed rotation, two flags lie in the same face iff they have the same
`faceOrbCls`. -/
theorem sameFace_allPos_iff {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    {x y : Fin SR.toMap.F} :
    SR.toMap.SameFace x y ↔ SR.faceOrbCls x = SR.faceOrbCls y := by
  constructor
  · intro h
    rw [Map.sameFace_iff_eqvGen] at h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact (faceOrbCls_t0 hpos u).symm
      · exact (faceOrbCls_t1 SR u).symm
  · intro hcls
    have to_false : ∀ z : Fin SR.toMap.F,
        SR.toMap.SameFace z (SR.toMapEquiv.symm
          (if (SR.toMapEquiv z).2 then flipDart (SR.toMapEquiv z).1 else (SR.toMapEquiv z).1,
            false)) := by
      intro z
      cases hs : (SR.toMapEquiv z).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hz : z = SR.toMapEquiv.symm ((SR.toMapEquiv z).1, false) := by
          apply SR.toMapEquiv.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext rfl hs
        conv_lhs => rw [hz]
        rfl
      · simp only [↓reduceIte]
        have hz : SR.toMap.t0 z = SR.toMapEquiv.symm (flipDart (SR.toMapEquiv z).1, false) := by
          apply SR.toMapEquiv.injective
          rw [toMapEquiv_t0]; simp [hs, hpos, flipDart]
        rw [← hz]
        exact Quot.sound (Or.inl rfl)
    have hsc : SR.facePerm.SameCycle
        (if (SR.toMapEquiv x).2 then flipDart (SR.toMapEquiv x).1 else (SR.toMapEquiv x).1)
        (if (SR.toMapEquiv y).2 then flipDart (SR.toMapEquiv y).1 else (SR.toMapEquiv y).1) :=
      Quotient.exact hcls
    obtain ⟨k, -, hk⟩ := hsc.exists_pow_eq'
    have hiter : SR.toMap.faceStep^[k]
        (SR.toMapEquiv.symm
          (if (SR.toMapEquiv x).2 then flipDart (SR.toMapEquiv x).1 else (SR.toMapEquiv x).1,
            false)) =
        SR.toMapEquiv.symm
          (if (SR.toMapEquiv y).2 then flipDart (SR.toMapEquiv y).1 else (SR.toMapEquiv y).1,
            false) := by
      rw [toMapEquiv_faceStep_false_iterate hpos]
      congr 1; exact Prod.ext (by simpa [Equiv.Perm.coe_pow] using hk) rfl
    have hsf : SR.toMap.SameFace
        (SR.toMapEquiv.symm
          (if (SR.toMapEquiv x).2 then flipDart (SR.toMapEquiv x).1 else (SR.toMapEquiv x).1,
            false))
        (SR.toMapEquiv.symm
          (if (SR.toMapEquiv y).2 then flipDart (SR.toMapEquiv y).1 else (SR.toMapEquiv y).1,
            false)) := by
      rw [← hiter]
      exact SR.toMap.sameFace_faceStep_iterate _ k
    exact (to_false x).trans (hsf.trans (to_false y).symm)

/-- Canonical bijection between faces of an all-positive `SR.toMap` and `facePerm`-orbits. -/
noncomputable def fStepEquivFaceOrbs {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true) :
    Quot SR.toMap.fStep ≃ Quotient SR.faceSetoid :=
  Equiv.ofBijective
    (Quot.lift SR.faceOrbCls fun _ _ h => by
      rcases h with rfl | rfl
      · exact (faceOrbCls_t0 hpos _).symm
      · exact (faceOrbCls_t1 SR _).symm)
    ⟨fun a b hab => by
      induction a using Quot.ind with
      | _ x =>
        induction b using Quot.ind with
        | _ y => exact (sameFace_allPos_iff hpos).mpr hab,
     fun q => by
      induction q using Quotient.inductionOn with
      | _ d =>
        refine ⟨Quot.mk _ (SR.toMapEquiv.symm (d, false)), ?_⟩
        simp [faceOrbCls]⟩

theorem card_fStep_toMap_allPos {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true) :
    Nat.card (Quot SR.toMap.fStep) =
      Nat.card (Quotient SR.faceSetoid) :=
  Nat.card_congr (fStepEquivFaceOrbs hpos)

/-! ## Bridge-gluing two all-positive signed rotations -/

section Bridge

/-- Reindexing `Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂`. -/
def sumFinEquiv (n₁ n₂ : ℕ) : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂ where
  toFun x := if h : x.1 < n₁ then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1 - n₁, by omega⟩
  invFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨n₁ + j.1, by omega⟩
  left_inv x := by ext; dsimp only; split_ifs <;> (simp; try omega)
  right_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
    · simp [hi]
    · have h : ¬ (n₁ + j < n₁) := by omega
      simp [h]

/-- Reindexing `Fin (m₁ + m₂ + 1) ≃ (Fin m₁ ⊕ Fin m₂) ⊕ Unit`. -/
def bridgeEdgeEquiv (m₁ m₂ : ℕ) : Fin (m₁ + m₂ + 1) ≃ (Fin m₁ ⊕ Fin m₂) ⊕ Unit where
  toFun x :=
    if h1 : x.1 < m₁ then Sum.inl (Sum.inl ⟨x.1, h1⟩)
    else if h2 : x.1 < m₁ + m₂ then Sum.inl (Sum.inr ⟨x.1 - m₁, by omega⟩)
    else Sum.inr ()
  invFun
    | Sum.inl (Sum.inl e) => ⟨e.1, by omega⟩
    | Sum.inl (Sum.inr e) => ⟨m₁ + e.1, by omega⟩
    | Sum.inr () => ⟨m₁ + m₂, by omega⟩
  left_inv x := by
    ext; dsimp only
    split_ifs <;> (simp; try omega)
  right_inv e := by
    rcases e with (⟨e, he⟩ | ⟨e, he⟩) | ⟨⟩
    · simp [he]
    · have h1 : ¬ (m₁ + e < m₁) := by omega
      have h2 : m₁ + e < m₁ + m₂ := by omega
      simp [h1, h2]
    · have h1 : ¬ (m₁ + m₂ < m₁) := by omega
      have h2 : ¬ (m₁ + m₂ < m₁ + m₂) := by omega
      simp [h1]

/-- Reindexing darts of a bridged rotation system into
`(Fin m₁ × Bool) ⊕ (Fin m₂ × Bool) ⊕ Bool` (where the last `Bool` is the end of the bridge edge:
`false` at `SR₁.vert d₁`, `true` at `SR₂.vert d₂`). -/
def bridgeDartEquiv (m₁ m₂ : ℕ) :
    Fin (m₁ + m₂ + 1) × Bool ≃ ((Fin m₁ × Bool) ⊕ (Fin m₂ × Bool)) ⊕ Bool where
  toFun p :=
    match bridgeEdgeEquiv m₁ m₂ p.1 with
    | Sum.inl (Sum.inl e) => Sum.inl (Sum.inl (e, p.2))
    | Sum.inl (Sum.inr e) => Sum.inl (Sum.inr (e, p.2))
    | Sum.inr () => Sum.inr p.2
  invFun
    | Sum.inl (Sum.inl (e, b)) => ((bridgeEdgeEquiv m₁ m₂).symm (Sum.inl (Sum.inl e)), b)
    | Sum.inl (Sum.inr (e, b)) => ((bridgeEdgeEquiv m₁ m₂).symm (Sum.inl (Sum.inr e)), b)
    | Sum.inr b => ((bridgeEdgeEquiv m₁ m₂).symm (Sum.inr ()), b)
  left_inv p := by
    rcases p with ⟨e, b⟩
    dsimp only
    cases h : bridgeEdgeEquiv m₁ m₂ e with
    | inl x =>
      cases x with
      | inl e₁ =>
        simp only [Prod.mk.injEq, and_true]
        rw [← h]; exact Equiv.symm_apply_apply _ _
      | inr e₂ =>
        simp only [Prod.mk.injEq, and_true]
        rw [← h]; exact Equiv.symm_apply_apply _ _
    | inr u =>
      cases u
      simp only [Prod.mk.injEq, and_true]
      rw [← h]; exact Equiv.symm_apply_apply _ _
  right_inv q := by
    rcases q with (⟨e, b⟩ | ⟨e, b⟩) | b <;> simp

private theorem bridgeDartEquiv_bridgeEdgeEquiv_inl_inl (m₁ m₂ : ℕ) (e : Fin m₁) (b : Bool) :
    bridgeDartEquiv m₁ m₂ ((bridgeEdgeEquiv m₁ m₂).symm (Sum.inl (Sum.inl e)), b) =
      Sum.inl (Sum.inl (e, b)) := by
  simp [bridgeDartEquiv]

private theorem bridgeDartEquiv_bridgeEdgeEquiv_inl_inr (m₁ m₂ : ℕ) (e : Fin m₂) (b : Bool) :
    bridgeDartEquiv m₁ m₂ ((bridgeEdgeEquiv m₁ m₂).symm (Sum.inl (Sum.inr e)), b) =
      Sum.inl (Sum.inr (e, b)) := by
  simp [bridgeDartEquiv]

/-- Insert a fresh element right before `d₀` in a permutation `σ` on `α`. -/
def insertBefore {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (d₀ : α) :
    Equiv.Perm (Option α) where
  toFun
    | none => some d₀
    | some x => if σ x = d₀ then none else some (σ x)
  invFun
    | none => some (σ.symm d₀)
    | some y => if y = d₀ then none else some (σ.symm y)
  left_inv x := by
    cases x with
    | none => simp
    | some a =>
      dsimp only
      by_cases h : σ a = d₀
      · simp only [h, ↓reduceIte]; rw [← h, Equiv.symm_apply_apply]
      · simp [h]
  right_inv y := by
    cases y with
    | none => simp
    | some b =>
      dsimp only
      by_cases h : b = d₀
      · simp [h]
      · simp [h]

/-- Combined rotation on `((Fin m₁ × Bool) ⊕ (Fin m₂ × Bool)) ⊕ Bool`:
inserts `inr false` right before `d₁` in `SR₁.rot`, and `inr true` right before `d₂` in `SR₂.rot`. -/
def bridgeRotAux (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    Equiv.Perm (((Fin SR₁.m × Bool) ⊕ (Fin SR₂.m × Bool)) ⊕ Bool) :=
  let e : (((Fin SR₁.m × Bool) ⊕ (Fin SR₂.m × Bool)) ⊕ Bool) ≃
      Option (Fin SR₁.m × Bool) ⊕ Option (Fin SR₂.m × Bool) :=
    { toFun := fun
        | Sum.inl (Sum.inl x) => Sum.inl (some x)
        | Sum.inl (Sum.inr y) => Sum.inr (some y)
        | Sum.inr false => Sum.inl none
        | Sum.inr true => Sum.inr none
      invFun := fun
        | Sum.inl (some x) => Sum.inl (Sum.inl x)
        | Sum.inl none => Sum.inr false
        | Sum.inr (some y) => Sum.inl (Sum.inr y)
        | Sum.inr none => Sum.inr true
      left_inv := by rintro ((x | y) | (_ | _)) <;> rfl
      right_inv := by rintro ((_ | x) | (_ | y)) <;> rfl }
  e.trans ((Equiv.sumCongr (insertBefore SR₁.rot d₁) (insertBefore SR₂.rot d₂)).trans e.symm)

private theorem bridgeRotAux_inl_inl (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) (x : Fin SR₁.m × Bool) :
    bridgeRotAux SR₁ SR₂ d₁ d₂ (Sum.inl (Sum.inl x)) =
      if SR₁.rot x = d₁ then Sum.inr false else Sum.inl (Sum.inl (SR₁.rot x)) := by
  unfold bridgeRotAux insertBefore
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inl]
  by_cases h : SR₁.rot x = d₁ <;> simp [h]

private theorem bridgeRotAux_inl_inr (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) (y : Fin SR₂.m × Bool) :
    bridgeRotAux SR₁ SR₂ d₁ d₂ (Sum.inl (Sum.inr y)) =
      if SR₂.rot y = d₂ then Sum.inr true else Sum.inl (Sum.inr (SR₂.rot y)) := by
  unfold bridgeRotAux insertBefore
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr]
  by_cases h : SR₂.rot y = d₂ <;> simp [h]

private theorem bridgeRotAux_inr_false (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    bridgeRotAux SR₁ SR₂ d₁ d₂ (Sum.inr false) = Sum.inl (Sum.inl d₁) := rfl

private theorem bridgeRotAux_inr_true (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    bridgeRotAux SR₁ SR₂ d₁ d₂ (Sum.inr true) = Sum.inl (Sum.inr d₂) := rfl

/-- Join two all-positive signed rotations `SR₁` and `SR₂` by a single bridge edge connecting
`SR₁.vert d₁` to `SR₂.vert d₂`, inserted right before `d₁` and `d₂` in their respective rotations. -/
def bridge (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) : SignedRotation where
  n := SR₁.n + SR₂.n
  m := SR₁.m + SR₂.m + 1
  vert p :=
    (sumFinEquiv SR₁.n SR₂.n).symm <|
      match bridgeDartEquiv SR₁.m SR₂.m p with
      | Sum.inl (Sum.inl x) => Sum.inl (SR₁.vert x)
      | Sum.inl (Sum.inr y) => Sum.inr (SR₂.vert y)
      | Sum.inr false => Sum.inl (SR₁.vert d₁)
      | Sum.inr true => Sum.inr (SR₂.vert d₂)
  rot := (bridgeDartEquiv SR₁.m SR₂.m).trans
    ((bridgeRotAux SR₁ SR₂ d₁ d₂).trans (bridgeDartEquiv SR₁.m SR₂.m).symm)
  sign _ := true

/-- Typed dart equivalence on `Fin (SR₁.bridge SR₂ d₁ d₂).m × Bool`. -/
abbrev bridgeDart (SR₁ SR₂ : SignedRotation) (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    Fin (SR₁.bridge SR₂ d₁ d₂).m × Bool ≃ ((Fin SR₁.m × Bool) ⊕ (Fin SR₂.m × Bool)) ⊕ Bool :=
  bridgeDartEquiv SR₁.m SR₂.m

theorem bridge_sign (SR₁ SR₂ : SignedRotation) (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (e : Fin (SR₁.bridge SR₂ d₁ d₂).m) : (SR₁.bridge SR₂ d₁ d₂).sign e = true := rfl

private theorem bridgeDart_flip (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (p : Fin (SR₁.bridge SR₂ d₁ d₂).m × Bool) :
    SR₁.bridgeDart SR₂ d₁ d₂ (flipDart p) =
      match SR₁.bridgeDart SR₂ d₁ d₂ p with
      | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl (flipDart x))
      | Sum.inl (Sum.inr y) => Sum.inl (Sum.inr (flipDart y))
      | Sum.inr b => Sum.inr (!b) := by
  rcases p with ⟨e, b⟩
  change bridgeDartEquiv SR₁.m SR₂.m (e, !b) =
    match bridgeDartEquiv SR₁.m SR₂.m (e, b) with
    | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl (flipDart x))
    | Sum.inl (Sum.inr y) => Sum.inl (Sum.inr (flipDart y))
    | Sum.inr b' => Sum.inr (!b')
  simp only [bridgeDartEquiv, Equiv.coe_fn_mk]
  cases bridgeEdgeEquiv SR₁.m SR₂.m e with
  | inl x => cases x <;> rfl
  | inr u => cases u; rfl

private theorem bridgeDart_rot (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (p : Fin (SR₁.bridge SR₂ d₁ d₂).m × Bool) :
    SR₁.bridgeDart SR₂ d₁ d₂ ((SR₁.bridge SR₂ d₁ d₂).rot p) =
      bridgeRotAux SR₁ SR₂ d₁ d₂ (SR₁.bridgeDart SR₂ d₁ d₂ p) := by
  change bridgeDartEquiv SR₁.m SR₂.m ((bridgeDartEquiv SR₁.m SR₂.m).symm
    (bridgeRotAux SR₁ SR₂ d₁ d₂ (bridgeDartEquiv SR₁.m SR₂.m p))) = _
  exact Equiv.apply_symm_apply _ _

theorem bridge_isValid {SR₁ SR₂ : SignedRotation} (hV₁ : SR₁.IsValid) (hV₂ : SR₂.IsValid)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    (SR₁.bridge SR₂ d₁ d₂).IsValid := by
  let B := SR₁.bridge SR₂ d₁ d₂
  refine ⟨?_, ?_, ?_⟩
  · intro p
    change (sumFinEquiv SR₁.n SR₂.n).symm
        (match SR₁.bridgeDart SR₂ d₁ d₂ (B.rot p) with
         | Sum.inl (Sum.inl x) => Sum.inl (SR₁.vert x)
         | Sum.inl (Sum.inr y) => Sum.inr (SR₂.vert y)
         | Sum.inr false => Sum.inl (SR₁.vert d₁)
         | Sum.inr true => Sum.inr (SR₂.vert d₂)) =
      (sumFinEquiv SR₁.n SR₂.n).symm
        (match SR₁.bridgeDart SR₂ d₁ d₂ p with
         | Sum.inl (Sum.inl x) => Sum.inl (SR₁.vert x)
         | Sum.inl (Sum.inr y) => Sum.inr (SR₂.vert y)
         | Sum.inr false => Sum.inl (SR₁.vert d₁)
         | Sum.inr true => Sum.inr (SR₂.vert d₂))
    congr 1
    rw [bridgeDart_rot]
    rcases h : SR₁.bridgeDart SR₂ d₁ d₂ p with (x | y) | b
    · rw [bridgeRotAux_inl_inl]
      split_ifs with h1
      · rw [← h1, hV₁.1]
      · exact congrArg Sum.inl (hV₁.1 x)
    · rw [bridgeRotAux_inl_inr]
      split_ifs with h2
      · rw [← h2, hV₂.1]
      · exact congrArg Sum.inr (hV₂.1 y)
    · cases b <;> rfl
  · intro v
    rcases hv : sumFinEquiv SR₁.n SR₂.n v with v₁ | v₂
    · obtain ⟨x, hx⟩ := hV₁.2.1 v₁
      refine ⟨(SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl x)), ?_⟩
      change (sumFinEquiv SR₁.n SR₂.n).symm
        (match bridgeDartEquiv SR₁.m SR₂.m ((bridgeDartEquiv SR₁.m SR₂.m).symm (Sum.inl (Sum.inl x))) with
         | Sum.inl (Sum.inl x) => Sum.inl (SR₁.vert x)
         | Sum.inl (Sum.inr y) => Sum.inr (SR₂.vert y)
         | Sum.inr false => Sum.inl (SR₁.vert d₁)
         | Sum.inr true => Sum.inr (SR₂.vert d₂)) = v
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [hx, ← hv]
      exact Equiv.symm_apply_apply _ _
    · obtain ⟨y, hy⟩ := hV₂.2.1 v₂
      refine ⟨(SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr y)), ?_⟩
      change (sumFinEquiv SR₁.n SR₂.n).symm
        (match bridgeDartEquiv SR₁.m SR₂.m ((bridgeDartEquiv SR₁.m SR₂.m).symm (Sum.inl (Sum.inr y))) with
         | Sum.inl (Sum.inl x) => Sum.inl (SR₁.vert x)
         | Sum.inl (Sum.inr y) => Sum.inr (SR₂.vert y)
         | Sum.inr false => Sum.inl (SR₁.vert d₁)
         | Sum.inr true => Sum.inr (SR₂.vert d₂)) = v
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [hy, ← hv]
      exact Equiv.symm_apply_apply _ _
  · intro p₁ p₂ hv
    have hv' :
        (match SR₁.bridgeDart SR₂ d₁ d₂ p₁ with
         | Sum.inl (Sum.inl x) => Sum.inl (SR₁.vert x)
         | Sum.inl (Sum.inr y) => Sum.inr (SR₂.vert y)
         | Sum.inr false => Sum.inl (SR₁.vert d₁)
         | Sum.inr true => Sum.inr (SR₂.vert d₂)) =
        (match SR₁.bridgeDart SR₂ d₁ d₂ p₂ with
         | Sum.inl (Sum.inl x) => Sum.inl (SR₁.vert x)
         | Sum.inl (Sum.inr y) => Sum.inr (SR₂.vert y)
         | Sum.inr false => Sum.inl (SR₁.vert d₁)
         | Sum.inr true => Sum.inr (SR₂.vert d₂)) :=
      (sumFinEquiv SR₁.n SR₂.n).symm.injective hv
    have hconj : ∀ t p, SR₁.bridgeDart SR₂ d₁ d₂ (B.rot^[t] p) =
        (bridgeRotAux SR₁ SR₂ d₁ d₂)^[t] (SR₁.bridgeDart SR₂ d₁ d₂ p) := by
      intro t
      induction t with
      | zero => intro p; rfl
      | succ t ih =>
        intro p
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bridgeDart_rot, ih]
    have hstep1 : ∀ x : Fin SR₁.m × Bool,
        ∃ k, (bridgeRotAux SR₁ SR₂ d₁ d₂)^[k] (Sum.inl (Sum.inl x)) =
          Sum.inl (Sum.inl (SR₁.rot x)) := by
      intro x
      by_cases h : SR₁.rot x = d₁
      · refine ⟨2, ?_⟩
        change bridgeRotAux SR₁ SR₂ d₁ d₂ (bridgeRotAux SR₁ SR₂ d₁ d₂ (Sum.inl (Sum.inl x))) = _
        rw [bridgeRotAux_inl_inl]
        simp only [h, ↓reduceIte, bridgeRotAux_inr_false]
      · refine ⟨1, ?_⟩
        change bridgeRotAux SR₁ SR₂ d₁ d₂ (Sum.inl (Sum.inl x)) = _
        rw [bridgeRotAux_inl_inl]
        simp only [h, ↓reduceIte]
    have hstep2 : ∀ y : Fin SR₂.m × Bool,
        ∃ k, (bridgeRotAux SR₁ SR₂ d₁ d₂)^[k] (Sum.inl (Sum.inr y)) =
          Sum.inl (Sum.inr (SR₂.rot y)) := by
      intro y
      by_cases h : SR₂.rot y = d₂
      · refine ⟨2, ?_⟩
        change bridgeRotAux SR₁ SR₂ d₁ d₂ (bridgeRotAux SR₁ SR₂ d₁ d₂ (Sum.inl (Sum.inr y))) = _
        rw [bridgeRotAux_inl_inr]
        simp only [h, ↓reduceIte, bridgeRotAux_inr_true]
      · refine ⟨1, ?_⟩
        change bridgeRotAux SR₁ SR₂ d₁ d₂ (Sum.inl (Sum.inr y)) = _
        rw [bridgeRotAux_inl_inr]
        simp only [h, ↓reduceIte]
    have hreach1 : ∀ x₁ x₂ : Fin SR₁.m × Bool, SR₁.vert x₁ = SR₁.vert x₂ →
        ∃ k, (bridgeRotAux SR₁ SR₂ d₁ d₂)^[k] (Sum.inl (Sum.inl x₁)) = Sum.inl (Sum.inl x₂) := by
      intro x₁ x₂ h
      obtain ⟨k, hk⟩ := hV₁.2.2 x₁ x₂ h
      clear h; subst hk
      induction k with
      | zero => exact ⟨0, rfl⟩
      | succ k ih =>
        obtain ⟨k₁, hk₁⟩ := ih
        obtain ⟨k₂, hk₂⟩ := hstep1 (SR₁.rot^[k] x₁)
        exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂, Function.iterate_succ_apply']⟩
    have hreach2 : ∀ y₁ y₂ : Fin SR₂.m × Bool, SR₂.vert y₁ = SR₂.vert y₂ →
        ∃ k, (bridgeRotAux SR₁ SR₂ d₁ d₂)^[k] (Sum.inl (Sum.inr y₁)) = Sum.inl (Sum.inr y₂) := by
      intro y₁ y₂ h
      obtain ⟨k, hk⟩ := hV₂.2.2 y₁ y₂ h
      clear h; subst hk
      induction k with
      | zero => exact ⟨0, rfl⟩
      | succ k ih =>
        obtain ⟨k₁, hk₁⟩ := ih
        obtain ⟨k₂, hk₂⟩ := hstep2 (SR₂.rot^[k] y₁)
        exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂, Function.iterate_succ_apply']⟩
    have hto_br1 : ∀ x : Fin SR₁.m × Bool, SR₁.vert x = SR₁.vert d₁ →
        ∃ k, (bridgeRotAux SR₁ SR₂ d₁ d₂)^[k] (Sum.inl (Sum.inl x)) = Sum.inr false := by
      intro x hx
      have hv_symm : SR₁.vert (SR₁.rot.symm d₁) = SR₁.vert d₁ := by
        have h := hV₁.1 (SR₁.rot.symm d₁); rw [Equiv.apply_symm_apply] at h; exact h.symm
      obtain ⟨k, hk⟩ := hreach1 x (SR₁.rot.symm d₁) (hx.trans hv_symm.symm)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', hk, bridgeRotAux_inl_inl]
      simp
    have hto_br2 : ∀ y : Fin SR₂.m × Bool, SR₂.vert y = SR₂.vert d₂ →
        ∃ k, (bridgeRotAux SR₁ SR₂ d₁ d₂)^[k] (Sum.inl (Sum.inr y)) = Sum.inr true := by
      intro y hy
      have hv_symm : SR₂.vert (SR₂.rot.symm d₂) = SR₂.vert d₂ := by
        have h := hV₂.1 (SR₂.rot.symm d₂); rw [Equiv.apply_symm_apply] at h; exact h.symm
      obtain ⟨k, hk⟩ := hreach2 y (SR₂.rot.symm d₂) (hy.trans hv_symm.symm)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', hk, bridgeRotAux_inl_inr]
      simp
    have hgoal : ∃ k, (bridgeRotAux SR₁ SR₂ d₁ d₂)^[k] (SR₁.bridgeDart SR₂ d₁ d₂ p₁) =
        SR₁.bridgeDart SR₂ d₁ d₂ p₂ := by
      rcases h1 : SR₁.bridgeDart SR₂ d₁ d₂ p₁ with (x₁ | y₁) | b₁ <;>
        rcases h2 : SR₁.bridgeDart SR₂ d₁ d₂ p₂ with (x₂ | y₂) | b₂ <;>
        simp only [h1, h2] at hv'
      · exact hreach1 x₁ x₂ (Sum.inl.inj hv')
      · exact absurd hv' (by simp)
      · cases b₂
        · exact hto_br1 x₁ (Sum.inl.inj hv')
        · exact absurd hv' (by simp)
      · exact absurd hv' (by simp)
      · exact hreach2 y₁ y₂ (Sum.inr.inj hv')
      · cases b₂
        · exact absurd hv' (by simp)
        · exact hto_br2 y₁ (Sum.inr.inj hv')
      · cases b₁
        · obtain ⟨k, hk⟩ := hreach1 d₁ x₂ (Sum.inl.inj hv')
          exact ⟨k + 1, by rw [Function.iterate_succ_apply, bridgeRotAux_inr_false, hk]⟩
        · exact absurd hv' (by simp)
      · cases b₁
        · exact absurd hv' (by simp)
        · obtain ⟨k, hk⟩ := hreach2 d₂ y₂ (Sum.inr.inj hv')
          exact ⟨k + 1, by rw [Function.iterate_succ_apply, bridgeRotAux_inr_true, hk]⟩
      · cases b₁ <;> cases b₂
        · exact ⟨0, rfl⟩
        · exact absurd hv' (by simp)
        · exact absurd hv' (by simp)
        · exact ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := hgoal
    exact ⟨k, (SR₁.bridgeDart SR₂ d₁ d₂).injective (by rw [hconj, hk])⟩

theorem bridge_isConnected {SR₁ SR₂ : SignedRotation} (hC₁ : SR₁.IsConnected)
    (hC₂ : SR₂.IsConnected) (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    (SR₁.bridge SR₂ d₁ d₂).IsConnected := by
  let B := SR₁.bridge SR₂ d₁ d₂
  refine ⟨by change 0 < SR₁.m + SR₂.m + 1; omega, ?_⟩
  have hne : Nonempty (Fin B.n) := ⟨(sumFinEquiv SR₁.n SR₂.n).symm (Sum.inl (SR₁.vert d₁))⟩
  have h1 : ∀ u v : Fin SR₁.n,
      B.adj.Reachable ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inl u))
        ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inl v)) := by
    intro u v
    obtain ⟨w⟩ := hC₁.2 u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      rcases hab with ⟨hne_ab, e, he⟩
      have hadj : B.adj.Adj ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inl a))
          ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inl b)) := by
        refine ⟨fun h => hne_ab (Sum.inl.inj ((sumFinEquiv SR₁.n SR₂.n).symm.injective h)),
          (bridgeEdgeEquiv SR₁.m SR₂.m).symm (Sum.inl (Sum.inl e)), ?_⟩
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp [B, bridge, bridgeDartEquiv, h1, h2]
        · right; simp [B, bridge, bridgeDartEquiv, h1, h2]
      exact hadj.reachable.trans ih
  have h2 : ∀ u v : Fin SR₂.n,
      B.adj.Reachable ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inr u))
        ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inr v)) := by
    intro u v
    obtain ⟨w⟩ := hC₂.2 u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      rcases hab with ⟨hne_ab, e, he⟩
      have hadj : B.adj.Adj ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inr a))
          ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inr b)) := by
        refine ⟨fun h => hne_ab (Sum.inr.inj ((sumFinEquiv SR₁.n SR₂.n).symm.injective h)),
          (bridgeEdgeEquiv SR₁.m SR₂.m).symm (Sum.inl (Sum.inr e)), ?_⟩
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp [B, bridge, bridgeDartEquiv, h1, h2]
        · right; simp [B, bridge, bridgeDartEquiv, h1, h2]
      exact hadj.reachable.trans ih
  have hbr : B.adj.Reachable ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inl (SR₁.vert d₁)))
      ((sumFinEquiv SR₁.n SR₂.n).symm (Sum.inr (SR₂.vert d₂))) := by
    apply SimpleGraph.Adj.reachable
    refine ⟨fun h => by have := (sumFinEquiv SR₁.n SR₂.n).symm.injective h; simp at this,
      (bridgeEdgeEquiv SR₁.m SR₂.m).symm (Sum.inr ()), Or.inl ?_⟩
    simp [B, bridge, bridgeDartEquiv]
  refine ⟨fun u v => ?_⟩
  have hu : u = (sumFinEquiv SR₁.n SR₂.n).symm (sumFinEquiv SR₁.n SR₂.n u) :=
    (Equiv.symm_apply_apply _ _).symm
  have hv : v = (sumFinEquiv SR₁.n SR₂.n).symm (sumFinEquiv SR₁.n SR₂.n v) :=
    (Equiv.symm_apply_apply _ _).symm
  rw [hu, hv]
  cases sumFinEquiv SR₁.n SR₂.n u <;> cases sumFinEquiv SR₁.n SR₂.n v
  · exact h1 _ _
  · exact (h1 _ (SR₁.vert d₁)).trans (hbr.trans (h2 (SR₂.vert d₂) _))
  · exact (h2 _ (SR₂.vert d₂)).trans (hbr.symm.trans (h1 (SR₁.vert d₁) _))
  · exact h2 _ _

/-- Embed an edge of `SR₁` into `SR₁.bridge SR₂ d₁ d₂`. -/
def bridgeEdgeL (SR₁ SR₂ : SignedRotation) (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (e : Fin SR₁.m) : Fin (SR₁.bridge SR₂ d₁ d₂).m :=
  (bridgeEdgeEquiv SR₁.m SR₂.m).symm (Sum.inl (Sum.inl e))

/-- Embed an edge of `SR₂` into `SR₁.bridge SR₂ d₁ d₂`. -/
def bridgeEdgeR (SR₁ SR₂ : SignedRotation) (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (e : Fin SR₂.m) : Fin (SR₁.bridge SR₂ d₁ d₂).m :=
  (bridgeEdgeEquiv SR₁.m SR₂.m).symm (Sum.inl (Sum.inr e))

/-- Embed a flag of `SR₁.toMap` into `(SR₁.bridge SR₂ d₁ d₂).toMap`. -/
def bridgeFlagL (SR₁ SR₂ : SignedRotation) (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (x : Fin SR₁.toMap.F) : Fin (SR₁.bridge SR₂ d₁ d₂).toMap.F :=
  let p := SR₁.toMapEquiv x
  (SR₁.bridge SR₂ d₁ d₂).toMapEquiv.symm (((SR₁.bridgeEdgeL SR₂ d₁ d₂ p.1.1, p.1.2), p.2))

/-- Embed a flag of `SR₂.toMap` into `(SR₁.bridge SR₂ d₁ d₂).toMap`. -/
def bridgeFlagR (SR₁ SR₂ : SignedRotation) (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (x : Fin SR₂.toMap.F) : Fin (SR₁.bridge SR₂ d₁ d₂).toMap.F :=
  let p := SR₂.toMapEquiv x
  (SR₁.bridge SR₂ d₁ d₂).toMapEquiv.symm (((SR₁.bridgeEdgeR SR₂ d₁ d₂ p.1.1, p.1.2), p.2))

/-- Classification of `facePerm`-orbits of `SR₁.bridge SR₂ d₁ d₂`:
all faces of `SR₁` other than `d₁`'s face, all faces of `SR₂` other than `d₂`'s face, plus one
merged face (`Sum.inr ()`). -/
noncomputable def bridgeFaceCls (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (p : Fin (SR₁.bridge SR₂ d₁ d₂).m × Bool) :
    ({q : Quotient (SR₁.faceSetoid) //
        q ≠ Quotient.mk (SR₁.faceSetoid) d₁} ⊕
     {q : Quotient (SR₂.faceSetoid) //
        q ≠ Quotient.mk (SR₂.faceSetoid) d₂}) ⊕ Unit := by
  classical
  exact match SR₁.bridgeDart SR₂ d₁ d₂ p with
  | Sum.inl (Sum.inl x) =>
    let q := Quotient.mk (SR₁.faceSetoid) x
    if h : q = Quotient.mk (SR₁.faceSetoid) d₁ then Sum.inr ()
    else Sum.inl (Sum.inl ⟨q, h⟩)
  | Sum.inl (Sum.inr y) =>
    let q := Quotient.mk (SR₂.faceSetoid) y
    if h : q = Quotient.mk (SR₂.faceSetoid) d₂ then Sum.inr ()
    else Sum.inl (Sum.inr ⟨q, h⟩)
  | Sum.inr _ => Sum.inr ()

private theorem bridgeFaceCls_facePerm (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (p : Fin (SR₁.bridge SR₂ d₁ d₂).m × Bool) :
    bridgeFaceCls SR₁ SR₂ d₁ d₂ ((SR₁.bridge SR₂ d₁ d₂).facePerm p) =
      bridgeFaceCls SR₁ SR₂ d₁ d₂ p := by
  classical
  unfold bridgeFaceCls
  have hfp : SR₁.bridgeDart SR₂ d₁ d₂ ((SR₁.bridge SR₂ d₁ d₂).facePerm p) =
      bridgeRotAux SR₁ SR₂ d₁ d₂ (SR₁.bridgeDart SR₂ d₁ d₂ (flipDart p)) :=
    bridgeDart_rot SR₁ SR₂ d₁ d₂ (flipDart p)
  rw [hfp, bridgeDart_flip]
  rcases h : SR₁.bridgeDart SR₂ d₁ d₂ p with (x | y) | b
  · rw [bridgeRotAux_inl_inl]
    have hsc : Quotient.mk SR₁.faceSetoid (SR₁.facePerm x) = Quotient.mk SR₁.faceSetoid x :=
      Quotient.sound ⟨-1, by simp⟩
    have hfp1 : SR₁.rot (flipDart x) = SR₁.facePerm x := rfl
    rw [hfp1]
    by_cases hxd : SR₁.facePerm x = d₁
    · simp only [hxd, ↓reduceIte]
      have hq : Quotient.mk SR₁.faceSetoid x = Quotient.mk SR₁.faceSetoid d₁ := by
        rw [← hsc, hxd]
      simp [hq]
    · simp only [hxd, ↓reduceIte, hsc]
  · rw [bridgeRotAux_inl_inr]
    have hsc : Quotient.mk SR₂.faceSetoid (SR₂.facePerm y) = Quotient.mk SR₂.faceSetoid y :=
      Quotient.sound ⟨-1, by simp⟩
    have hfp2 : SR₂.rot (flipDart y) = SR₂.facePerm y := rfl
    rw [hfp2]
    by_cases hyd : SR₂.facePerm y = d₂
    · simp only [hyd, ↓reduceIte]
      have hq : Quotient.mk SR₂.faceSetoid y = Quotient.mk SR₂.faceSetoid d₂ := by
        rw [← hsc, hyd]
      simp [hq]
    · simp only [hyd, ↓reduceIte, hsc]
  · cases b
    · simp only [Bool.not_false, bridgeRotAux_inr_true]
      simp
    · simp only [Bool.not_true, bridgeRotAux_inr_false]
      simp

private theorem bridge_sameCycle_iff (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (p q : Fin (SR₁.bridge SR₂ d₁ d₂).m × Bool) :
    (SR₁.bridge SR₂ d₁ d₂).facePerm.SameCycle p q ↔
      bridgeFaceCls SR₁ SR₂ d₁ d₂ p = bridgeFaceCls SR₁ SR₂ d₁ d₂ q := by
  classical
  let B := SR₁.bridge SR₂ d₁ d₂
  constructor
  · intro h
    obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
    clear h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, bridgeFaceCls_facePerm, ih]
  · intro hcls
    have hstep1 : ∀ x : Fin SR₁.m × Bool, SR₁.facePerm x ≠ d₁ →
        B.facePerm ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl x))) =
          (SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl (SR₁.facePerm x))) := by
      intro x hx
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      change SR₁.bridgeDart SR₂ d₁ d₂
          (B.rot (flipDart ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl x))))) = _
      rw [Equiv.apply_symm_apply, bridgeDart_rot, bridgeDart_flip, Equiv.apply_symm_apply,
        bridgeRotAux_inl_inl]
      have hx' : SR₁.rot (flipDart x) ≠ d₁ := hx
      simp only [hx', ↓reduceIte]
      rfl
    have hstep2 : ∀ y : Fin SR₂.m × Bool, SR₂.facePerm y ≠ d₂ →
        B.facePerm ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr y))) =
          (SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr (SR₂.facePerm y))) := by
      intro y hy
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      change SR₁.bridgeDart SR₂ d₁ d₂
          (B.rot (flipDart ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr y))))) = _
      rw [Equiv.apply_symm_apply, bridgeDart_rot, bridgeDart_flip, Equiv.apply_symm_apply,
        bridgeRotAux_inl_inr]
      have hy' : SR₂.rot (flipDart y) ≠ d₂ := hy
      simp only [hy', ↓reduceIte]
      rfl
    have hbr_false_to_d₂ :
        B.facePerm ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr false)) =
          (SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr d₂)) := by
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      change SR₁.bridgeDart SR₂ d₁ d₂
          (B.rot (flipDart ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr false)))) = _
      rw [Equiv.apply_symm_apply, bridgeDart_rot, bridgeDart_flip, Equiv.apply_symm_apply]
      rfl
    have hbr_true_to_d₁ :
        B.facePerm ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr true)) =
          (SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl d₁)) := by
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      change SR₁.bridgeDart SR₂ d₁ d₂
          (B.rot (flipDart ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr true)))) = _
      rw [Equiv.apply_symm_apply, bridgeDart_rot, bridgeDart_flip, Equiv.apply_symm_apply]
      rfl
    have hpred1_to_br :
        B.facePerm ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl (SR₁.facePerm.symm d₁)))) =
          (SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr false) := by
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      change SR₁.bridgeDart SR₂ d₁ d₂
          (B.rot (flipDart ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl (SR₁.facePerm.symm d₁)))))) = _
      rw [Equiv.apply_symm_apply, bridgeDart_rot, bridgeDart_flip, Equiv.apply_symm_apply,
        bridgeRotAux_inl_inl]
      change (if SR₁.facePerm (SR₁.facePerm.symm d₁) = d₁ then _ else _) = _
      simp
    have hpred2_to_br :
        B.facePerm ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr (SR₂.facePerm.symm d₂)))) =
          (SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr true) := by
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      change SR₁.bridgeDart SR₂ d₁ d₂
          (B.rot (flipDart ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr (SR₂.facePerm.symm d₂)))))) = _
      rw [Equiv.apply_symm_apply, bridgeDart_rot, bridgeDart_flip, Equiv.apply_symm_apply,
        bridgeRotAux_inl_inr]
      change (if SR₂.facePerm (SR₂.facePerm.symm d₂) = d₂ then _ else _) = _
      simp
    have hsc_orbit1_off : ∀ x₁ x₂ : Fin SR₁.m × Bool,
        ¬ SR₁.facePerm.SameCycle x₁ d₁ → SR₁.facePerm.SameCycle x₁ x₂ →
        B.facePerm.SameCycle
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl x₁)))
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl x₂))) := by
      intro x₁ x₂ hne hsc
      obtain ⟨k, -, rfl⟩ := hsc.exists_pow_eq'
      clear hsc
      induction k with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ k ih =>
        have hnotd : SR₁.facePerm ((SR₁.facePerm ^ k) x₁) ≠ d₁ := by
          intro heq
          refine hne ⟨((k + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
          exact heq
        exact ih.trans ⟨1, by simpa [pow_succ'] using hstep1 _ hnotd⟩
    have hsc_orbit2_off : ∀ y₁ y₂ : Fin SR₂.m × Bool,
        ¬ SR₂.facePerm.SameCycle y₁ d₂ → SR₂.facePerm.SameCycle y₁ y₂ →
        B.facePerm.SameCycle
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr y₁)))
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr y₂))) := by
      intro y₁ y₂ hne hsc
      obtain ⟨k, -, rfl⟩ := hsc.exists_pow_eq'
      clear hsc
      induction k with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ k ih =>
        have hnotd : SR₂.facePerm ((SR₂.facePerm ^ k) y₁) ≠ d₂ := by
          intro heq
          refine hne ⟨((k + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
          exact heq
        exact ih.trans ⟨1, by simpa [pow_succ'] using hstep2 _ hnotd⟩
    have hsc_d1_to_br : ∀ x : Fin SR₁.m × Bool, SR₁.facePerm.SameCycle x d₁ →
        B.facePerm.SameCycle
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl x)))
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr false)) := by
      intro x hsc
      have hsc_pred : SR₁.facePerm.SameCycle d₁ (SR₁.facePerm.symm d₁) :=
        ⟨-1, by simp⟩
      have hex : ∃ m : ℕ, (SR₁.facePerm ^ m) x = SR₁.facePerm.symm d₁ := by
        obtain ⟨m, -, hm⟩ := (hsc.trans hsc_pred).exists_pow_eq'
        exact ⟨m, hm⟩
      let m₀ := Nat.find hex
      have hm₀ : (SR₁.facePerm ^ m₀) x = SR₁.facePerm.symm d₁ := Nat.find_spec hex
      have hwalk : ∀ j ≤ m₀, B.facePerm.SameCycle
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl x)))
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl ((SR₁.facePerm ^ j) x)))) := by
        intro j
        induction j with
        | zero => intro _; exact Equiv.Perm.SameCycle.rfl
        | succ j ihj =>
          intro hj
          have hne_pred : (SR₁.facePerm ^ j) x ≠ SR₁.facePerm.symm d₁ :=
            Nat.find_min hex (by omega)
          have hne_d1 : SR₁.facePerm ((SR₁.facePerm ^ j) x) ≠ d₁ := fun heq =>
            hne_pred (SR₁.facePerm.injective (by simpa using heq))
          exact (ihj (by omega)).trans ⟨1, by simpa [pow_succ'] using hstep1 _ hne_d1⟩
      have hw := hwalk m₀ le_rfl
      rw [hm₀] at hw
      exact hw.trans ⟨1, by simpa using hpred1_to_br⟩
    have hsc_d2_to_br : ∀ y : Fin SR₂.m × Bool, SR₂.facePerm.SameCycle y d₂ →
        B.facePerm.SameCycle
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr y)))
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr true)) := by
      intro y hsc
      have hsc_pred : SR₂.facePerm.SameCycle d₂ (SR₂.facePerm.symm d₂) :=
        ⟨-1, by simp⟩
      have hex : ∃ m : ℕ, (SR₂.facePerm ^ m) y = SR₂.facePerm.symm d₂ := by
        obtain ⟨m, -, hm⟩ := (hsc.trans hsc_pred).exists_pow_eq'
        exact ⟨m, hm⟩
      let m₀ := Nat.find hex
      have hm₀ : (SR₂.facePerm ^ m₀) y = SR₂.facePerm.symm d₂ := Nat.find_spec hex
      have hwalk : ∀ j ≤ m₀, B.facePerm.SameCycle
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr y)))
          ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr ((SR₂.facePerm ^ j) y)))) := by
        intro j
        induction j with
        | zero => intro _; exact Equiv.Perm.SameCycle.rfl
        | succ j ihj =>
          intro hj
          have hne_pred : (SR₂.facePerm ^ j) y ≠ SR₂.facePerm.symm d₂ :=
            Nat.find_min hex (by omega)
          have hne_d2 : SR₂.facePerm ((SR₂.facePerm ^ j) y) ≠ d₂ := fun heq =>
            hne_pred (SR₂.facePerm.injective (by simpa using heq))
          exact (ihj (by omega)).trans ⟨1, by simpa [pow_succ'] using hstep2 _ hne_d2⟩
      have hw := hwalk m₀ le_rfl
      rw [hm₀] at hw
      exact hw.trans ⟨1, by simpa using hpred2_to_br⟩
    have hbr_step : B.facePerm.SameCycle
        ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr false))
        ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr d₂))) :=
      ⟨1, by simpa using hbr_false_to_d₂⟩
    have hbr_ft : B.facePerm.SameCycle
        ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr false))
        ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr true)) :=
      hbr_step.trans (hsc_d2_to_br d₂ Equiv.Perm.SameCycle.rfl)
    have hto_merged : ∀ z : Fin B.m × Bool, bridgeFaceCls SR₁ SR₂ d₁ d₂ z = Sum.inr () →
        B.facePerm.SameCycle z ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr false)) := by
      intro z hz
      have hz_eq : z = (SR₁.bridgeDart SR₂ d₁ d₂).symm (SR₁.bridgeDart SR₂ d₁ d₂ z) :=
        (Equiv.symm_apply_apply _ _).symm
      unfold bridgeFaceCls at hz
      rcases h : SR₁.bridgeDart SR₂ d₁ d₂ z with (x | y) | b <;> simp only [h] at hz
      · by_cases hxd : Quotient.mk SR₁.faceSetoid x = Quotient.mk SR₁.faceSetoid d₁
        · rw [hz_eq, h]; exact hsc_d1_to_br x (Quotient.exact hxd)
        · simp only [hxd, ↓reduceDIte] at hz; simp at hz
      · by_cases hyd : Quotient.mk SR₂.faceSetoid y = Quotient.mk SR₂.faceSetoid d₂
        · rw [hz_eq, h]; exact (hsc_d2_to_br y (Quotient.exact hyd)).trans hbr_ft.symm
        · simp only [hyd, ↓reduceDIte] at hz; simp at hz
      · rw [hz_eq, h]
        cases b
        · exact Equiv.Perm.SameCycle.rfl
        · exact hbr_ft.symm
    cases hcp : bridgeFaceCls SR₁ SR₂ d₁ d₂ p with
    | inr u =>
      cases u
      exact (hto_merged p hcp).trans (hto_merged q (hcls.symm.trans hcp)).symm
    | inl side =>
      have hp_eq : p = (SR₁.bridgeDart SR₂ d₁ d₂).symm (SR₁.bridgeDart SR₂ d₁ d₂ p) :=
        (Equiv.symm_apply_apply _ _).symm
      have hq_eq : q = (SR₁.bridgeDart SR₂ d₁ d₂).symm (SR₁.bridgeDart SR₂ d₁ d₂ q) :=
        (Equiv.symm_apply_apply _ _).symm
      have hcq : bridgeFaceCls SR₁ SR₂ d₁ d₂ q = Sum.inl side := hcls.symm.trans hcp
      cases side with
      | inl q1 =>
        unfold bridgeFaceCls at hcp hcq
        rcases hp : SR₁.bridgeDart SR₂ d₁ d₂ p with (x₁ | y₁) | b₁ <;>
          simp only [hp] at hcp
        · by_cases hx₁ : Quotient.mk SR₁.faceSetoid x₁ = Quotient.mk SR₁.faceSetoid d₁
          · simp only [hx₁, ↓reduceDIte] at hcp; simp at hcp
          · simp only [hx₁, ↓reduceDIte] at hcp
            rcases hq : SR₁.bridgeDart SR₂ d₁ d₂ q with (x₂ | y₂) | b₂ <;>
              simp only [hq] at hcq
            · by_cases hx₂ : Quotient.mk SR₁.faceSetoid x₂ = Quotient.mk SR₁.faceSetoid d₁
              · simp only [hx₂, ↓reduceDIte] at hcq; simp at hcq
              · simp only [hx₂, ↓reduceDIte] at hcq
                have heq : Quotient.mk SR₁.faceSetoid x₁ = Quotient.mk SR₁.faceSetoid x₂ := by
                  have h1 := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj hcp))
                  have h2 := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj hcq))
                  exact h1.trans h2.symm
                rw [hp_eq, hq_eq, hp, hq]
                exact hsc_orbit1_off x₁ x₂ (fun h => hx₁ (Quotient.sound h)) (Quotient.exact heq)
            · by_cases hy₂ : Quotient.mk SR₂.faceSetoid y₂ = Quotient.mk SR₂.faceSetoid d₂ <;>
                simp [hy₂] at hcq
            · simp at hcq
        · by_cases hy₁ : Quotient.mk SR₂.faceSetoid y₁ = Quotient.mk SR₂.faceSetoid d₂ <;>
            simp [hy₁] at hcp
        · simp at hcp
      | inr q2 =>
        unfold bridgeFaceCls at hcp hcq
        rcases hp : SR₁.bridgeDart SR₂ d₁ d₂ p with (x₁ | y₁) | b₁ <;>
          simp only [hp] at hcp
        · by_cases hx₁ : Quotient.mk SR₁.faceSetoid x₁ = Quotient.mk SR₁.faceSetoid d₁ <;>
            simp [hx₁] at hcp
        · by_cases hy₁ : Quotient.mk SR₂.faceSetoid y₁ = Quotient.mk SR₂.faceSetoid d₂
          · simp only [hy₁, ↓reduceDIte] at hcp; simp at hcp
          · simp only [hy₁, ↓reduceDIte] at hcp
            rcases hq : SR₁.bridgeDart SR₂ d₁ d₂ q with (x₂ | y₂) | b₂ <;>
              simp only [hq] at hcq
            · by_cases hx₂ : Quotient.mk SR₁.faceSetoid x₂ = Quotient.mk SR₁.faceSetoid d₁ <;>
                simp [hx₂] at hcq
            · by_cases hy₂ : Quotient.mk SR₂.faceSetoid y₂ = Quotient.mk SR₂.faceSetoid d₂
              · simp only [hy₂, ↓reduceDIte] at hcq; simp at hcq
              · simp only [hy₂, ↓reduceDIte] at hcq
                have heq : Quotient.mk SR₂.faceSetoid y₁ = Quotient.mk SR₂.faceSetoid y₂ := by
                  have h1 := congrArg Subtype.val (Sum.inr.inj (Sum.inl.inj hcp))
                  have h2 := congrArg Subtype.val (Sum.inr.inj (Sum.inl.inj hcq))
                  exact h1.trans h2.symm
                rw [hp_eq, hq_eq, hp, hq]
                exact hsc_orbit2_off y₁ y₂ (fun h => hy₁ (Quotient.sound h)) (Quotient.exact heq)
            · simp at hcq
        · simp at hcp

theorem card_fStep_bridge {SR₁ SR₂ : SignedRotation}
    (hpos₁ : ∀ e, SR₁.sign e = true) (hpos₂ : ∀ e, SR₂.sign e = true)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    Nat.card (Quot (SR₁.bridge SR₂ d₁ d₂).toMap.fStep) + 1 =
      Nat.card (Quot SR₁.toMap.fStep) + Nat.card (Quot SR₂.toMap.fStep) := by
  classical
  let B := SR₁.bridge SR₂ d₁ d₂
  rw [card_fStep_toMap_allPos (bridge_sign SR₁ SR₂ d₁ d₂),
    card_fStep_toMap_allPos hpos₁, card_fStep_toMap_allPos hpos₂]
  let Q₁ := Quotient (SR₁.faceSetoid)
  let Q₂ := Quotient (SR₂.faceSetoid)
  let q₁₀ : Q₁ := Quotient.mk _ d₁
  let q₂₀ : Q₂ := Quotient.mk _ d₂
  let f : Quotient (B.faceSetoid) →
      ({q : Q₁ // q ≠ q₁₀} ⊕ {q : Q₂ // q ≠ q₂₀}) ⊕ Unit :=
    Quotient.lift (bridgeFaceCls SR₁ SR₂ d₁ d₂) fun _ _ h =>
      (bridge_sameCycle_iff SR₁ SR₂ d₁ d₂ _ _).mp h
  have hinj : Function.Injective f := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | _ p =>
      induction b using Quotient.inductionOn with
      | _ q => exact Quotient.sound ((bridge_sameCycle_iff SR₁ SR₂ d₁ d₂ p q).mpr hab)
  have hsurj : Function.Surjective f := by
    rintro ((⟨q, hq⟩ | ⟨q, hq⟩) | ⟨⟩)
    · induction q using Quotient.inductionOn with
      | _ x =>
        refine ⟨Quotient.mk _ ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inl x))), ?_⟩
        change bridgeFaceCls SR₁ SR₂ d₁ d₂ _ = _
        unfold bridgeFaceCls
        rw [Equiv.apply_symm_apply]
        have hq' : Quotient.mk SR₁.faceSetoid x ≠ Quotient.mk SR₁.faceSetoid d₁ := hq
        simp only [hq', ↓reduceDIte]
    · induction q using Quotient.inductionOn with
      | _ y =>
        refine ⟨Quotient.mk _ ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inl (Sum.inr y))), ?_⟩
        change bridgeFaceCls SR₁ SR₂ d₁ d₂ _ = _
        unfold bridgeFaceCls
        rw [Equiv.apply_symm_apply]
        have hq' : Quotient.mk SR₂.faceSetoid y ≠ Quotient.mk SR₂.faceSetoid d₂ := hq
        simp only [hq', ↓reduceDIte]
    · refine ⟨Quotient.mk _ ((SR₁.bridgeDart SR₂ d₁ d₂).symm (Sum.inr false)), ?_⟩
      change bridgeFaceCls SR₁ SR₂ d₁ d₂ _ = _
      unfold bridgeFaceCls
      rw [Equiv.apply_symm_apply]
  have hcardB : Nat.card (Quotient (B.faceSetoid)) =
      Nat.card {q : Q₁ // q ≠ q₁₀} + Nat.card {q : Q₂ // q ≠ q₂₀} + 1 := by
    rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)]
    have : Finite Q₁ := Finite.of_surjective (Quotient.mk _) Quotient.exists_rep
    have : Finite Q₂ := Finite.of_surjective (Quotient.mk _) Quotient.exists_rep
    have : Finite {q : Q₁ // q ≠ q₁₀} := Subtype.finite
    have : Finite {q : Q₂ // q ≠ q₂₀} := Subtype.finite
    have hu : Nat.card Unit = 1 := Nat.card_unique
    rw [Nat.card_sum, Nat.card_sum, hu]
  have hcard1 : Nat.card Q₁ = Nat.card {q : Q₁ // q ≠ q₁₀} + 1 := by
    let _ : Fintype Q₁ := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let e : Q₁ ≃ Option {q : Q₁ // q ≠ q₁₀} :=
      { toFun := fun q => if h : q = q₁₀ then none else some ⟨q, h⟩
        invFun := fun | none => q₁₀ | some x => x.1
        left_inv := fun q => by by_cases h : q = q₁₀ <;> simp [h]
        right_inv := fun | none => by simp | some ⟨q, h⟩ => by simp [h] }
    rw [Fintype.card_congr e, Fintype.card_option]
  have hcard2 : Nat.card Q₂ = Nat.card {q : Q₂ // q ≠ q₂₀} + 1 := by
    let _ : Fintype Q₂ := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let e : Q₂ ≃ Option {q : Q₂ // q ≠ q₂₀} :=
      { toFun := fun q => if h : q = q₂₀ then none else some ⟨q, h⟩
        invFun := fun | none => q₂₀ | some x => x.1
        left_inv := fun q => by by_cases h : q = q₂₀ <;> simp [h]
        right_inv := fun | none => by simp | some ⟨q, h⟩ => by simp [h] }
    rw [Fintype.card_congr e, Fintype.card_option]
  change Nat.card (Quotient B.faceSetoid) + 1 = Nat.card Q₁ + Nat.card Q₂
  omega

theorem bridge_eulerChar {SR₁ SR₂ : SignedRotation}
    (hV₁ : SR₁.IsValid) (hV₂ : SR₂.IsValid)
    (hpos₁ : ∀ e, SR₁.sign e = true) (hpos₂ : ∀ e, SR₂.sign e = true)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    (SR₁.bridge SR₂ d₁ d₂).toMap.eulerChar =
      SR₁.toMap.eulerChar + SR₂.toMap.eulerChar - 2 := by
  unfold Map.eulerChar
  rw [card_vStep_toMap (bridge_isValid hV₁ hV₂ d₁ d₂), card_eStep_toMap,
    card_vStep_toMap hV₁, card_eStep_toMap, card_vStep_toMap hV₂, card_eStep_toMap]
  have hf := card_fStep_bridge hpos₁ hpos₂ d₁ d₂
  change (((SR₁.n + SR₂.n : ℕ) : ℤ) - ((SR₁.m + SR₂.m + 1 : ℕ) : ℤ) + _) = _
  omega

/-- Combined vertex labelling on `SR₁.bridge SR₂ d₁ d₂`. -/
def bridgeVertLabel {SR₁ SR₂ : SignedRotation} (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool)
    (lab₁ : Fin SR₁.n → Option ℕ) (lab₂ : Fin SR₂.n → Option ℕ) :
    Fin (SR₁.bridge SR₂ d₁ d₂).n → Option ℕ :=
  fun u =>
    match sumFinEquiv SR₁.n SR₂.n u with
    | Sum.inl u₁ => lab₁ u₁
    | Sum.inr u₂ => lab₂ u₂

private theorem bridgeFlagL_injective (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    Function.Injective (SR₁.bridgeFlagL SR₂ d₁ d₂) := by
  intro x y h
  have h' := congrArg (SR₁.bridge SR₂ d₁ d₂).toMapEquiv h
  simp only [bridgeFlagL, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
  have he : (SR₁.toMapEquiv x).1.1 = (SR₁.toMapEquiv y).1.1 :=
    Sum.inl.inj (Sum.inl.inj ((bridgeEdgeEquiv SR₁.m SR₂.m).symm.injective h'.1.1))
  exact SR₁.toMapEquiv.injective (Prod.ext (Prod.ext he h'.1.2) h'.2)

private theorem bridgeFlagR_injective (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) :
    Function.Injective (SR₁.bridgeFlagR SR₂ d₁ d₂) := by
  intro x y h
  have h' := congrArg (SR₁.bridge SR₂ d₁ d₂).toMapEquiv h
  simp only [bridgeFlagR, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
  have he : (SR₂.toMapEquiv x).1.1 = (SR₂.toMapEquiv y).1.1 :=
    Sum.inr.inj (Sum.inl.inj ((bridgeEdgeEquiv SR₁.m SR₂.m).symm.injective h'.1.1))
  exact SR₂.toMapEquiv.injective (Prod.ext (Prod.ext he h'.1.2) h'.2)

private theorem bridgeRotAux_symm_inl_inl (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) {x : Fin SR₁.m × Bool} (hx : x ≠ d₁) :
    (bridgeRotAux SR₁ SR₂ d₁ d₂).symm (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl (SR₁.rot.symm x)) := by
  apply (bridgeRotAux SR₁ SR₂ d₁ d₂).injective
  rw [Equiv.apply_symm_apply, bridgeRotAux_inl_inl]
  simp [hx]

private theorem bridgeRotAux_symm_inl_inr (SR₁ SR₂ : SignedRotation)
    (d₁ : Fin SR₁.m × Bool) (d₂ : Fin SR₂.m × Bool) {y : Fin SR₂.m × Bool} (hy : y ≠ d₂) :
    (bridgeRotAux SR₁ SR₂ d₁ d₂).symm (Sum.inl (Sum.inr y)) = Sum.inl (Sum.inr (SR₂.rot.symm y)) := by
  apply (bridgeRotAux SR₁ SR₂ d₁ d₂).injective
  rw [Equiv.apply_symm_apply, bridgeRotAux_inl_inr]
  simp [hy]

theorem bridge_not_sameFace_left_right {SR₁ SR₂ : SignedRotation}
    (hpos₁ : ∀ e, SR₁.sign e = true) (hpos₂ : ∀ e, SR₂.sign e = true)
    {d₁ : Fin SR₁.m × Bool} {d₂ : Fin SR₂.m × Bool}
    {x : Fin SR₁.toMap.F} {y : Fin SR₂.toMap.F}
    (hnx : ¬ SR₁.toMap.SameFace x (SR₁.toMapEquiv.symm (d₁, false)))
    (hny : ¬ SR₂.toMap.SameFace y (SR₂.toMapEquiv.symm (d₂, false))) :
    ¬ (SR₁.bridge SR₂ d₁ d₂).toMap.SameFace
        (SR₁.bridgeFlagL SR₂ d₁ d₂ x) (SR₁.bridgeFlagR SR₂ d₁ d₂ y) := by
  let B := SR₁.bridge SR₂ d₁ d₂
  rw [sameFace_allPos_iff (bridge_sign SR₁ SR₂ d₁ d₂)]
  intro hq
  have hsc : B.facePerm.SameCycle _ _ := Quotient.exact hq
  have hcls := (bridge_sameCycle_iff SR₁ SR₂ d₁ d₂ _ _).mp hsc
  have hnx' : Quotient.mk (SR₁.faceSetoid)
      (if (SR₁.toMapEquiv x).2 then flipDart (SR₁.toMapEquiv x).1 else (SR₁.toMapEquiv x).1) ≠
      Quotient.mk (SR₁.faceSetoid) d₁ := by
    intro h
    exact hnx ((sameFace_allPos_iff hpos₁).mpr (by simpa [faceOrbCls] using h))
  have hny' : Quotient.mk (SR₂.faceSetoid)
      (if (SR₂.toMapEquiv y).2 then flipDart (SR₂.toMapEquiv y).1 else (SR₂.toMapEquiv y).1) ≠
      Quotient.mk (SR₂.faceSetoid) d₂ := by
    intro h
    exact hny ((sameFace_allPos_iff hpos₂).mpr (by simpa [faceOrbCls] using h))
  have hl : bridgeFaceCls SR₁ SR₂ d₁ d₂
      (if (B.toMapEquiv (SR₁.bridgeFlagL SR₂ d₁ d₂ x)).2
       then flipDart (B.toMapEquiv (SR₁.bridgeFlagL SR₂ d₁ d₂ x)).1
       else (B.toMapEquiv (SR₁.bridgeFlagL SR₂ d₁ d₂ x)).1) =
      Sum.inl (Sum.inl ⟨_, hnx'⟩) := by
    unfold bridgeFaceCls
    have hd : SR₁.bridgeDart SR₂ d₁ d₂
        (if (B.toMapEquiv (SR₁.bridgeFlagL SR₂ d₁ d₂ x)).2
         then flipDart (B.toMapEquiv (SR₁.bridgeFlagL SR₂ d₁ d₂ x)).1
         else (B.toMapEquiv (SR₁.bridgeFlagL SR₂ d₁ d₂ x)).1) =
        Sum.inl (Sum.inl (if (SR₁.toMapEquiv x).2 then flipDart (SR₁.toMapEquiv x).1
          else (SR₁.toMapEquiv x).1)) := by
      have heq : B.toMapEquiv (SR₁.bridgeFlagL SR₂ d₁ d₂ x) =
          ((SR₁.bridgeEdgeL SR₂ d₁ d₂ (SR₁.toMapEquiv x).1.1, (SR₁.toMapEquiv x).1.2),
            (SR₁.toMapEquiv x).2) := by
        simp [B, bridgeFlagL]
      rw [heq]
      cases (SR₁.toMapEquiv x).2
      · exact bridgeDartEquiv_bridgeEdgeEquiv_inl_inl SR₁.m SR₂.m _ _
      · exact bridgeDartEquiv_bridgeEdgeEquiv_inl_inl SR₁.m SR₂.m _ _
    rw [hd]
    simp [hnx']
  have hr : bridgeFaceCls SR₁ SR₂ d₁ d₂
      (if (B.toMapEquiv (SR₁.bridgeFlagR SR₂ d₁ d₂ y)).2
       then flipDart (B.toMapEquiv (SR₁.bridgeFlagR SR₂ d₁ d₂ y)).1
       else (B.toMapEquiv (SR₁.bridgeFlagR SR₂ d₁ d₂ y)).1) =
      Sum.inl (Sum.inr ⟨_, hny'⟩) := by
    unfold bridgeFaceCls
    have hd : SR₁.bridgeDart SR₂ d₁ d₂
        (if (B.toMapEquiv (SR₁.bridgeFlagR SR₂ d₁ d₂ y)).2
         then flipDart (B.toMapEquiv (SR₁.bridgeFlagR SR₂ d₁ d₂ y)).1
         else (B.toMapEquiv (SR₁.bridgeFlagR SR₂ d₁ d₂ y)).1) =
        Sum.inl (Sum.inr (if (SR₂.toMapEquiv y).2 then flipDart (SR₂.toMapEquiv y).1
          else (SR₂.toMapEquiv y).1)) := by
      have heq : B.toMapEquiv (SR₁.bridgeFlagR SR₂ d₁ d₂ y) =
          ((SR₁.bridgeEdgeR SR₂ d₁ d₂ (SR₂.toMapEquiv y).1.1, (SR₂.toMapEquiv y).1.2),
            (SR₂.toMapEquiv y).2) := by
        simp [B, bridgeFlagR]
      rw [heq]
      cases (SR₂.toMapEquiv y).2
      · exact bridgeDartEquiv_bridgeEdgeEquiv_inl_inr SR₁.m SR₂.m _ _
      · exact bridgeDartEquiv_bridgeEdgeEquiv_inl_inr SR₁.m SR₂.m _ _
    rw [hd]
    simp [hny']
  rw [hl, hr] at hcls
  simp at hcls

/-- On any face of `SR₁` distinct from `d₁`'s face, `AppearsAround` transfers verbatim into
`SR₁.bridge SR₂ d₁ d₂`. -/
theorem bridge_appearsAround_left {SR₁ SR₂ : SignedRotation}
    (hpos₁ : ∀ e, SR₁.sign e = true)
    {d₁ : Fin SR₁.m × Bool} {d₂ : Fin SR₂.m × Bool}
    {lab₁ : Fin SR₁.n → Option ℕ} {lab₂ : Fin SR₂.n → Option ℕ}
    {x₀ : Fin SR₁.toMap.F} {ω : List ℕ}
    (hne : ¬ SR₁.toMap.SameFace x₀ (SR₁.toMapEquiv.symm (d₁, false)))
    (ha : (SR₁.toNodeMap lab₁).AppearsAround x₀ ω) :
    ((SR₁.bridge SR₂ d₁ d₂).toNodeMap (bridgeVertLabel d₁ d₂ lab₁ lab₂)).AppearsAround
      (SR₁.bridgeFlagL SR₂ d₁ d₂ x₀) ω := by
  let B := SR₁.bridge SR₂ d₁ d₂
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ := ha
  let x' : Fin SR₁.toMap.F := x
  have hne_x : ¬ SR₁.toMap.SameFace x' (SR₁.toMapEquiv.symm (d₁, false)) :=
    fun h => hne (hfx.trans h)
  have hL_t0 : ∀ z : Fin SR₁.toMap.F,
      B.toMap.t0 (SR₁.bridgeFlagL SR₂ d₁ d₂ z) = SR₁.bridgeFlagL SR₂ d₁ d₂ (SR₁.toMap.t0 z) := by
    intro z
    apply B.toMapEquiv.injective
    rw [toMapEquiv_t0]
    simp only [B, bridgeFlagL, Equiv.apply_symm_apply, toMapEquiv_t0, hpos₁, bridge_sign]
  have hL_t1 : ∀ z : Fin SR₁.toMap.F,
      ¬ SR₁.toMap.SameFace z (SR₁.toMapEquiv.symm (d₁, false)) →
      B.toMap.t1 (SR₁.bridgeFlagL SR₂ d₁ d₂ z) = SR₁.bridgeFlagL SR₂ d₁ d₂ (SR₁.toMap.t1 z) := by
    intro z hnez
    apply B.toMapEquiv.injective
    rw [toMapEquiv_t1]
    dsimp only [bridgeFlagL]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, toMapEquiv_t1]
    dsimp only
    have hbd : SR₁.bridgeDart SR₂ d₁ d₂ (SR₁.bridgeEdgeL SR₂ d₁ d₂ (SR₁.toMapEquiv z).1.1,
        (SR₁.toMapEquiv z).1.2) = Sum.inl (Sum.inl (SR₁.toMapEquiv z).1) :=
      bridgeDartEquiv_bridgeEdgeEquiv_inl_inl SR₁.m SR₂.m _ _
    cases hs : (SR₁.toMapEquiv z).2
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      refine Prod.ext ?_ rfl
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      have hne_d1 : (SR₁.toMapEquiv z).1 ≠ d₁ := by
        intro heq; apply hnez
        rw [sameFace_allPos_iff hpos₁]
        simp [faceOrbCls, hs, heq]
      have hsymm : SR₁.bridgeDart SR₂ d₁ d₂
          (B.rot.symm (SR₁.bridgeEdgeL SR₂ d₁ d₂ (SR₁.toMapEquiv z).1.1, (SR₁.toMapEquiv z).1.2)) =
          (bridgeRotAux SR₁ SR₂ d₁ d₂).symm (Sum.inl (Sum.inl (SR₁.toMapEquiv z).1)) := by
        apply (bridgeRotAux SR₁ SR₂ d₁ d₂).injective
        rw [← bridgeDart_rot, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hbd]
      rw [hsymm, bridgeRotAux_symm_inl_inl SR₁ SR₂ d₁ d₂ hne_d1]
      exact (bridgeDartEquiv_bridgeEdgeEquiv_inl_inl SR₁.m SR₂.m _ _).symm
    · simp only [↓reduceIte, Bool.not_true]
      refine Prod.ext ?_ rfl
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      have hne_d1 : SR₁.rot (SR₁.toMapEquiv z).1 ≠ d₁ := by
        intro heq; apply hnez
        rw [sameFace_allPos_iff hpos₁]
        simp only [faceOrbCls, hs, ↓reduceIte, Equiv.apply_symm_apply, Bool.false_eq_true]
        exact Quotient.sound ⟨1, by simpa [facePerm, flipDart] using heq⟩
      rw [bridgeDart_rot, hbd, bridgeRotAux_inl_inl]
      simp only [hne_d1, ↓reduceIte]
      exact (bridgeDartEquiv_bridgeEdgeEquiv_inl_inl SR₁.m SR₂.m _ _).symm
  have hL_faceStep : ∀ z : Fin SR₁.toMap.F,
      ¬ SR₁.toMap.SameFace z (SR₁.toMapEquiv.symm (d₁, false)) →
      B.toMap.faceStep (SR₁.bridgeFlagL SR₂ d₁ d₂ z) =
        SR₁.bridgeFlagL SR₂ d₁ d₂ (SR₁.toMap.faceStep z) := by
    intro z hnez
    unfold Map.faceStep
    rw [hL_t0 z, hL_t1 (SR₁.toMap.t0 z) (fun h => hnez ((SR₁.toMap.sameFace_t0 z).trans h))]
  have hL_iter : ∀ (k : ℕ) (z : Fin SR₁.toMap.F),
      ¬ SR₁.toMap.SameFace z (SR₁.toMapEquiv.symm (d₁, false)) →
      B.toMap.faceStep^[k] (SR₁.bridgeFlagL SR₂ d₁ d₂ z) =
        SR₁.bridgeFlagL SR₂ d₁ d₂ (SR₁.toMap.faceStep^[k] z) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro z hnez
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih z hnez, hL_faceStep]
      intro h
      exact hnez ((SR₁.toMap.sameFace_faceStep_iterate z k).trans h)
  have hL_sf : B.toMap.SameFace (SR₁.bridgeFlagL SR₂ d₁ d₂ x₀) (SR₁.bridgeFlagL SR₂ d₁ d₂ x') := by
    have heqv := Map.sameFace_iff_eqvGen.mp hfx
    have hmap : ∀ a b : Fin SR₁.toMap.F, Relation.EqvGen SR₁.toMap.fStep a b →
        ¬ SR₁.toMap.SameFace a (SR₁.toMapEquiv.symm (d₁, false)) →
        Relation.EqvGen B.toMap.fStep
          (SR₁.bridgeFlagL SR₂ d₁ d₂ a) (SR₁.bridgeFlagL SR₂ d₁ d₂ b) := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih =>
        intro hnv
        have hnu : ¬ SR₁.toMap.SameFace u (SR₁.toMapEquiv.symm (d₁, false)) :=
          fun h => hnv ((Map.sameFace_iff_eqvGen.mpr huv).symm.trans h)
        exact Relation.EqvGen.symm _ _ (ih hnu)
      | trans u v w huv hvw ih1 ih2 =>
        intro hnu
        have hnv : ¬ SR₁.toMap.SameFace v (SR₁.toMapEquiv.symm (d₁, false)) :=
          fun h => hnu ((Map.sameFace_iff_eqvGen.mpr huv).trans h)
        exact Relation.EqvGen.trans _ _ _ (ih1 hnu) (ih2 hnv)
      | rel u v huv =>
        intro hnu
        rcases huv with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (hL_t0 u).symm)
        · exact Relation.EqvGen.rel _ _ (Or.inr (hL_t1 u hnu).symm)
    exact Map.sameFace_iff_eqvGen.mpr (hmap x₀ x' heqv hne)
  have hL_fl : B.toMap.faceLength (SR₁.bridgeFlagL SR₂ d₁ d₂ x') = SR₁.toMap.faceLength x' := by
    have hiff : ∀ k, Function.IsPeriodicPt B.toMap.faceStep k (SR₁.bridgeFlagL SR₂ d₁ d₂ x') ↔
        Function.IsPeriodicPt SR₁.toMap.faceStep k x' := fun k => by
      change B.toMap.faceStep^[k] (SR₁.bridgeFlagL SR₂ d₁ d₂ x') = SR₁.bridgeFlagL SR₂ d₁ d₂ x' ↔
        SR₁.toMap.faceStep^[k] x' = x'
      rw [hL_iter k x' hne_x, (bridgeFlagL_injective SR₁ SR₂ d₁ d₂).eq_iff]
    have hmem : B.toMap.faceStep^[SR₁.toMap.faceLength x'] (SR₁.bridgeFlagL SR₂ d₁ d₂ x') =
        SR₁.bridgeFlagL SR₂ d₁ d₂ x' := by
      rw [hL_iter _ x' hne_x, Map.faceStep_iterate_faceLength]
    have hmem2 : SR₁.toMap.faceStep^[B.toMap.faceLength (SR₁.bridgeFlagL SR₂ d₁ d₂ x')] x' = x' := by
      apply bridgeFlagL_injective SR₁ SR₂ d₁ d₂
      rw [← hL_iter _ x' hne_x, Map.faceStep_iterate_faceLength]
    by_cases h : x' ∈ Function.periodicPts SR₁.toMap.faceStep
    · have hpos1 : 0 < SR₁.toMap.faceLength x' := Function.minimalPeriod_pos_of_mem_periodicPts h
      have hpos2 : 0 < B.toMap.faceLength (SR₁.bridgeFlagL SR₂ d₁ d₂ x') :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨SR₁.toMap.faceLength x', hpos1, hmem⟩
      exact le_antisymm
        (Function.IsPeriodicPt.minimalPeriod_le hpos1 hmem)
        (Function.IsPeriodicPt.minimalPeriod_le hpos2 hmem2)
    · have hnot : SR₁.bridgeFlagL SR₂ d₁ d₂ x' ∉ Function.periodicPts B.toMap.faceStep := by
        rintro ⟨k, hk, hper⟩; exact h ⟨k, hk, (hiff k).mp hper⟩
      rw [Map.faceLength, Map.faceLength,
        Function.minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hnot,
        Function.minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr h]
  refine ⟨SR₁.bridgeFlagL SR₂ d₁ d₂ x', hL_sf, pos, hmono, ?_, ?_⟩
  · intro i
    change pos i < B.toMap.faceLength (SR₁.bridgeFlagL SR₂ d₁ d₂ x')
    rw [hL_fl]
    exact hlt i
  · intro i
    change bridgeVertLabel d₁ d₂ lab₁ lab₂
      (B.vert (B.toMapEquiv (B.toMap.faceStep^[pos i] (SR₁.bridgeFlagL SR₂ d₁ d₂ x'))).1) = some ω[i]
    rw [hL_iter (pos i) x' hne_x]
    have hv : bridgeVertLabel d₁ d₂ lab₁ lab₂
        (B.vert (B.toMapEquiv (SR₁.bridgeFlagL SR₂ d₁ d₂ (SR₁.toMap.faceStep^[pos i] x'))).1) =
        lab₁ (SR₁.vert (SR₁.toMapEquiv (SR₁.toMap.faceStep^[pos i] x')).1) := by
      have h1 : (B.toMapEquiv (SR₁.bridgeFlagL SR₂ d₁ d₂ (SR₁.toMap.faceStep^[pos i] x'))).1 =
          (SR₁.bridgeEdgeL SR₂ d₁ d₂ (SR₁.toMapEquiv (SR₁.toMap.faceStep^[pos i] x')).1.1,
            (SR₁.toMapEquiv (SR₁.toMap.faceStep^[pos i] x')).1.2) := by
        dsimp only [bridgeFlagL]
        rw [Equiv.apply_symm_apply]
      rw [h1]
      dsimp only [B, bridge, bridgeEdgeL, bridgeVertLabel]
      rw [bridgeDartEquiv_bridgeEdgeEquiv_inl_inl, Equiv.apply_symm_apply]
    rw [hv]
    exact hlab i

/-- On any face of `SR₂` distinct from `d₂`'s face, `AppearsAround` transfers verbatim into
`SR₁.bridge SR₂ d₁ d₂`. -/
theorem bridge_appearsAround_right {SR₁ SR₂ : SignedRotation}
    (hpos₂ : ∀ e, SR₂.sign e = true)
    {d₁ : Fin SR₁.m × Bool} {d₂ : Fin SR₂.m × Bool}
    {lab₁ : Fin SR₁.n → Option ℕ} {lab₂ : Fin SR₂.n → Option ℕ}
    {y₀ : Fin SR₂.toMap.F} {ω : List ℕ}
    (hne : ¬ SR₂.toMap.SameFace y₀ (SR₂.toMapEquiv.symm (d₂, false)))
    (ha : (SR₂.toNodeMap lab₂).AppearsAround y₀ ω) :
    ((SR₁.bridge SR₂ d₁ d₂).toNodeMap (bridgeVertLabel d₁ d₂ lab₁ lab₂)).AppearsAround
      (SR₁.bridgeFlagR SR₂ d₁ d₂ y₀) ω := by
  let B := SR₁.bridge SR₂ d₁ d₂
  obtain ⟨y, hfy, pos, hmono, hlt, hlab⟩ := ha
  let y' : Fin SR₂.toMap.F := y
  have hne_y : ¬ SR₂.toMap.SameFace y' (SR₂.toMapEquiv.symm (d₂, false)) :=
    fun h => hne (hfy.trans h)
  have hR_t0 : ∀ z : Fin SR₂.toMap.F,
      B.toMap.t0 (SR₁.bridgeFlagR SR₂ d₁ d₂ z) = SR₁.bridgeFlagR SR₂ d₁ d₂ (SR₂.toMap.t0 z) := by
    intro z
    apply B.toMapEquiv.injective
    rw [toMapEquiv_t0]
    simp only [B, bridgeFlagR, Equiv.apply_symm_apply, toMapEquiv_t0, hpos₂, bridge_sign]
  have hR_t1 : ∀ z : Fin SR₂.toMap.F,
      ¬ SR₂.toMap.SameFace z (SR₂.toMapEquiv.symm (d₂, false)) →
      B.toMap.t1 (SR₁.bridgeFlagR SR₂ d₁ d₂ z) = SR₁.bridgeFlagR SR₂ d₁ d₂ (SR₂.toMap.t1 z) := by
    intro z hnez
    apply B.toMapEquiv.injective
    rw [toMapEquiv_t1]
    dsimp only [bridgeFlagR]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, toMapEquiv_t1]
    dsimp only
    have hbd : SR₁.bridgeDart SR₂ d₁ d₂ (SR₁.bridgeEdgeR SR₂ d₁ d₂ (SR₂.toMapEquiv z).1.1,
        (SR₂.toMapEquiv z).1.2) = Sum.inl (Sum.inr (SR₂.toMapEquiv z).1) :=
      bridgeDartEquiv_bridgeEdgeEquiv_inl_inr SR₁.m SR₂.m _ _
    cases hs : (SR₂.toMapEquiv z).2
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      refine Prod.ext ?_ rfl
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      have hne_d2 : (SR₂.toMapEquiv z).1 ≠ d₂ := by
        intro heq; apply hnez
        rw [sameFace_allPos_iff hpos₂]
        simp [faceOrbCls, hs, heq]
      have hsymm : SR₁.bridgeDart SR₂ d₁ d₂
          (B.rot.symm (SR₁.bridgeEdgeR SR₂ d₁ d₂ (SR₂.toMapEquiv z).1.1, (SR₂.toMapEquiv z).1.2)) =
          (bridgeRotAux SR₁ SR₂ d₁ d₂).symm (Sum.inl (Sum.inr (SR₂.toMapEquiv z).1)) := by
        apply (bridgeRotAux SR₁ SR₂ d₁ d₂).injective
        rw [← bridgeDart_rot, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hbd]
      rw [hsymm, bridgeRotAux_symm_inl_inr SR₁ SR₂ d₁ d₂ hne_d2]
      exact (bridgeDartEquiv_bridgeEdgeEquiv_inl_inr SR₁.m SR₂.m _ _).symm
    · simp only [↓reduceIte, Bool.not_true]
      refine Prod.ext ?_ rfl
      apply (SR₁.bridgeDart SR₂ d₁ d₂).injective
      have hne_d2 : SR₂.rot (SR₂.toMapEquiv z).1 ≠ d₂ := by
        intro heq; apply hnez
        rw [sameFace_allPos_iff hpos₂]
        simp only [faceOrbCls, hs, ↓reduceIte, Equiv.apply_symm_apply, Bool.false_eq_true]
        exact Quotient.sound ⟨1, by simpa [facePerm, flipDart] using heq⟩
      rw [bridgeDart_rot, hbd, bridgeRotAux_inl_inr]
      simp only [hne_d2, ↓reduceIte]
      exact (bridgeDartEquiv_bridgeEdgeEquiv_inl_inr SR₁.m SR₂.m _ _).symm
  have hR_faceStep : ∀ z : Fin SR₂.toMap.F,
      ¬ SR₂.toMap.SameFace z (SR₂.toMapEquiv.symm (d₂, false)) →
      B.toMap.faceStep (SR₁.bridgeFlagR SR₂ d₁ d₂ z) =
        SR₁.bridgeFlagR SR₂ d₁ d₂ (SR₂.toMap.faceStep z) := by
    intro z hnez
    unfold Map.faceStep
    rw [hR_t0 z, hR_t1 (SR₂.toMap.t0 z) (fun h => hnez ((SR₂.toMap.sameFace_t0 z).trans h))]
  have hR_iter : ∀ (k : ℕ) (z : Fin SR₂.toMap.F),
      ¬ SR₂.toMap.SameFace z (SR₂.toMapEquiv.symm (d₂, false)) →
      B.toMap.faceStep^[k] (SR₁.bridgeFlagR SR₂ d₁ d₂ z) =
        SR₁.bridgeFlagR SR₂ d₁ d₂ (SR₂.toMap.faceStep^[k] z) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro z hnez
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih z hnez, hR_faceStep]
      intro h
      exact hnez ((SR₂.toMap.sameFace_faceStep_iterate z k).trans h)
  have hR_sf : B.toMap.SameFace (SR₁.bridgeFlagR SR₂ d₁ d₂ y₀) (SR₁.bridgeFlagR SR₂ d₁ d₂ y') := by
    have heqv := Map.sameFace_iff_eqvGen.mp hfy
    have hmap : ∀ a b : Fin SR₂.toMap.F, Relation.EqvGen SR₂.toMap.fStep a b →
        ¬ SR₂.toMap.SameFace a (SR₂.toMapEquiv.symm (d₂, false)) →
        Relation.EqvGen B.toMap.fStep
          (SR₁.bridgeFlagR SR₂ d₁ d₂ a) (SR₁.bridgeFlagR SR₂ d₁ d₂ b) := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih =>
        intro hnv
        have hnu : ¬ SR₂.toMap.SameFace u (SR₂.toMapEquiv.symm (d₂, false)) :=
          fun h => hnv ((Map.sameFace_iff_eqvGen.mpr huv).symm.trans h)
        exact Relation.EqvGen.symm _ _ (ih hnu)
      | trans u v w huv hvw ih1 ih2 =>
        intro hnu
        have hnv : ¬ SR₂.toMap.SameFace v (SR₂.toMapEquiv.symm (d₂, false)) :=
          fun h => hnu ((Map.sameFace_iff_eqvGen.mpr huv).trans h)
        exact Relation.EqvGen.trans _ _ _ (ih1 hnu) (ih2 hnv)
      | rel u v huv =>
        intro hnu
        rcases huv with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (hR_t0 u).symm)
        · exact Relation.EqvGen.rel _ _ (Or.inr (hR_t1 u hnu).symm)
    exact Map.sameFace_iff_eqvGen.mpr (hmap y₀ y' heqv hne)
  have hR_fl : B.toMap.faceLength (SR₁.bridgeFlagR SR₂ d₁ d₂ y') = SR₂.toMap.faceLength y' := by
    have hiff : ∀ k, Function.IsPeriodicPt B.toMap.faceStep k (SR₁.bridgeFlagR SR₂ d₁ d₂ y') ↔
        Function.IsPeriodicPt SR₂.toMap.faceStep k y' := fun k => by
      change B.toMap.faceStep^[k] (SR₁.bridgeFlagR SR₂ d₁ d₂ y') = SR₁.bridgeFlagR SR₂ d₁ d₂ y' ↔
        SR₂.toMap.faceStep^[k] y' = y'
      rw [hR_iter k y' hne_y, (bridgeFlagR_injective SR₁ SR₂ d₁ d₂).eq_iff]
    have hmem : B.toMap.faceStep^[SR₂.toMap.faceLength y'] (SR₁.bridgeFlagR SR₂ d₁ d₂ y') =
        SR₁.bridgeFlagR SR₂ d₁ d₂ y' := by
      rw [hR_iter _ y' hne_y, Map.faceStep_iterate_faceLength]
    have hmem2 : SR₂.toMap.faceStep^[B.toMap.faceLength (SR₁.bridgeFlagR SR₂ d₁ d₂ y')] y' = y' := by
      apply bridgeFlagR_injective SR₁ SR₂ d₁ d₂
      rw [← hR_iter _ y' hne_y, Map.faceStep_iterate_faceLength]
    by_cases h : y' ∈ Function.periodicPts SR₂.toMap.faceStep
    · have hpos1 : 0 < SR₂.toMap.faceLength y' := Function.minimalPeriod_pos_of_mem_periodicPts h
      have hpos2 : 0 < B.toMap.faceLength (SR₁.bridgeFlagR SR₂ d₁ d₂ y') :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨SR₂.toMap.faceLength y', hpos1, hmem⟩
      exact le_antisymm
        (Function.IsPeriodicPt.minimalPeriod_le hpos1 hmem)
        (Function.IsPeriodicPt.minimalPeriod_le hpos2 hmem2)
    · have hnot : SR₁.bridgeFlagR SR₂ d₁ d₂ y' ∉ Function.periodicPts B.toMap.faceStep := by
        rintro ⟨k, hk, hper⟩; exact h ⟨k, hk, (hiff k).mp hper⟩
      rw [Map.faceLength, Map.faceLength,
        Function.minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hnot,
        Function.minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr h]
  refine ⟨SR₁.bridgeFlagR SR₂ d₁ d₂ y', hR_sf, pos, hmono, ?_, ?_⟩
  · intro i
    change pos i < B.toMap.faceLength (SR₁.bridgeFlagR SR₂ d₁ d₂ y')
    rw [hR_fl]
    exact hlt i
  · intro i
    change bridgeVertLabel d₁ d₂ lab₁ lab₂
      (B.vert (B.toMapEquiv (B.toMap.faceStep^[pos i] (SR₁.bridgeFlagR SR₂ d₁ d₂ y'))).1) = some ω[i]
    rw [hR_iter (pos i) y' hne_y]
    have hv : bridgeVertLabel d₁ d₂ lab₁ lab₂
        (B.vert (B.toMapEquiv (SR₁.bridgeFlagR SR₂ d₁ d₂ (SR₂.toMap.faceStep^[pos i] y'))).1) =
        lab₂ (SR₂.vert (SR₂.toMapEquiv (SR₂.toMap.faceStep^[pos i] y')).1) := by
      have h1 : (B.toMapEquiv (SR₁.bridgeFlagR SR₂ d₁ d₂ (SR₂.toMap.faceStep^[pos i] y'))).1 =
          (SR₁.bridgeEdgeR SR₂ d₁ d₂ (SR₂.toMapEquiv (SR₂.toMap.faceStep^[pos i] y')).1.1,
            (SR₂.toMapEquiv (SR₂.toMap.faceStep^[pos i] y')).1.2) := by
        dsimp only [bridgeFlagR]
        rw [Equiv.apply_symm_apply]
      rw [h1]
      dsimp only [B, bridge, bridgeEdgeR, bridgeVertLabel]
      rw [bridgeDartEquiv_bridgeEdgeEquiv_inl_inr, Equiv.apply_symm_apply]
    rw [hv]
    exact hlab i

end Bridge

end SignedRotation

end MinorDecomp
