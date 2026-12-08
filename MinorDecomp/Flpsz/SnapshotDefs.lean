/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.Untangled
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Section 12 (Part 1) of `[FLPSZ]`: Canonical Snapshots, Partial Solutions, Camera, Observations 12.1–12.2

This file formalizes Definitions 12.1–12.5, Definition 12.9, **Observation 12.1** (with explicit
computable constant `c = 33`), and **Observation 12.2** (snapshot reconstruction and isomorphism)
of `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi, *Hitting Topological Minors is FPT*,
`arXiv:1904.02944v2`, Section 12, pp. 67–72):

* **Part 1 (Ordered Frame Key & Shift Lemmas)**:
  - `Workspace.frameRank` and `Workspace.frameKey`, giving an injective `ℕ`-valued key on
    `Fin (2 * q) × Fin (2 * q)` that agrees strictly with `Workspace.frameLt q ℓ` on `Frame[ℓ]`.
  - Horizontal shift lemmas (`frameSide_shift_lr`, `frameLt_shift_lr_iff`) for moving left/right
    nooses of `Frame[i]` to `Frame[i + 1]` (used by Lemma 13.1).
* **Part 2 (`CanonicalSnapshot` & Observation 12.1, `c = 33`)**:
  - `CanonicalSnapshot I η` with `DecidableEq` and `Fintype` instances, canonicalizing `V(C)` to
    `Fin s` in exact `frameLt` order and `T` to `Finset (Fin I.snapBound)`.
  - `FlpszInstance.card_canonicalSnapshot_le` (**Observation 12.1**):
    `Fintype.card (CanonicalSnapshot I η) ≤ (I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (33 * η)`.
* **Part 3 (`IsSdEta`, `PartialSolution`, `camera`, `IsRealizable`, Observation 12.2)**:
  - `IsSdEta H η H'` (Definition 12.3),
  - `FlpszInstance.starRooted`, `FlpszInstance.liftStarTopoMinor`, `PartialSolution` (Definition 12.4),
  - `FlpszInstance.camera` (Definition 12.5) and `FlpszInstance.IsRealizable` (Definition 12.9),
  - `CanonicalSnapshot.toRootedGraph`, `FlpszInstance.observation_12_2_iso` (**Observation 12.2**),
    and `FlpszInstance.camera_eq_iso` (explicit root- and order-preserving isomorphism between two
    partial solutions with identical cameras, powering Observation 13.2 and Lemma 13.4).
-/

namespace MinorDecomp

/-! ## Part 1: Ordered Frame Key and Horizontal Shift Lemmas -/

@[expose] public section

namespace Workspace

/-- Clockwise rank of a cell `(i, j) ∈ Frame[ℓ]` in a `2q`-workspace:
`up` (`0 .. 2q-1`), `right` (`2q .. 4q-1`), `down` (`4q .. 6q-1`), `left` (`6q .. 8q-1`). -/
def frameRank (q ℓ : ℕ) (p : Fin (2 * q) × Fin (2 * q)) : ℕ :=
  match frameSide q ℓ p.1 p.2 with
  | .up => p.2.1
  | .right => 2 * q + p.1.1
  | .down => 4 * q + (2 * q - 1 - p.2.1)
  | .left => 6 * q + (2 * q - 1 - p.1.1)

/-- Strictly injective `ℕ`-valued total sorting key on `Fin (2 * q) × Fin (2 * q)` that agrees
strictly with `frameLt q ℓ` on `Frame[ℓ]`. -/
def frameKey (q ℓ : ℕ) (p : Fin (2 * q) × Fin (2 * q)) : ℕ :=
  (frameRank q ℓ p * (2 * q) + p.1.1) * (2 * q) + p.2.1

/-- Horizontally shift a left-noose of `Frame[i]` one cell left, and a right-noose one cell right,
landing in `Frame[i + 1]` (`i + 1 < q`). -/
def shiftLR {q : ℕ} (i : ℕ) (hi : i + 1 < q) (p : Fin (2 * q) × Fin (2 * q)) :
    Fin (2 * q) × Fin (2 * q) :=
  if frameSide q i p.1 p.2 = .right then
    (p.1, ⟨q + (i + 1), by omega⟩)
  else
    (p.1, ⟨q - 1 - (i + 1), by omega⟩)

end Workspace

end

namespace Workspace

public theorem frameKey_inj {q ℓ : ℕ} {p₁ p₂ : Fin (2 * q) × Fin (2 * q)}
    (h : frameKey q ℓ p₁ = frameKey q ℓ p₂) : p₁ = p₂ := by
  unfold frameKey at h
  have h1 := p₁.1.2; have h2 := p₁.2.2; have h3 := p₂.1.2; have h4 := p₂.2.2
  have h2_eq : p₁.2.1 = p₂.2.1 := by
    have hm := congrArg (· % (2 * q)) h
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h4] using hm
  have hq_pos : 0 < 2 * q := by omega
  have hdiv : frameRank q ℓ p₁ * (2 * q) + p₁.1.1 = frameRank q ℓ p₂ * (2 * q) + p₂.1.1 := by
    nlinarith
  have h1_eq : p₁.1.1 = p₂.1.1 := by
    have hm := congrArg (· % (2 * q)) hdiv
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3] using hm
  exact Prod.ext (Fin.ext h1_eq) (Fin.ext h2_eq)

public theorem frameRank_lt_iff {q ℓ : ℕ} {p₁ p₂ : Fin (2 * q) × Fin (2 * q)} :
    frameLt q ℓ p₁ p₂ ↔ frameRank q ℓ p₁ < frameRank q ℓ p₂ := by
  have h1 := p₁.1.2; have h2 := p₁.2.2; have h3 := p₂.1.2; have h4 := p₂.2.2
  unfold frameLt frameRank
  cases hs₁ : frameSide q ℓ p₁.1 p₁.2 <;> cases hs₂ : frameSide q ℓ p₂.1 p₂.2 <;>
    simp [FrameSide.rank] <;> omega

private theorem frameSide_coord {q ℓ : ℕ} {p : Fin (2 * q) × Fin (2 * q)}
    (hp : inFrame q ℓ p.1 p.2) :
    (frameSide q ℓ p.1 p.2 = .up → p.1.1 = q - 1 - ℓ) ∧
    (frameSide q ℓ p.1 p.2 = .down → p.1.1 = q + ℓ) ∧
    (frameSide q ℓ p.1 p.2 = .right → p.2.1 = q + ℓ) ∧
    (frameSide q ℓ p.1 p.2 = .left → p.2.1 = q - 1 - ℓ) := by
  rcases hp with ⟨_, hc⟩
  unfold frameSide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    by_cases h1 : p.1.1 = q - 1 - ℓ
    · exact h1
    · exfalso; simp only [h1, ↓reduceIte] at h
      by_cases h2 : p.1.1 = q + ℓ
      · simp [h2] at h
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : p.2.1 = q + ℓ <;> simp [h3] at h
  · intro h
    by_cases h1 : p.1.1 = q - 1 - ℓ
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : p.1.1 = q + ℓ
      · exact h2
      · exfalso; simp only [h2, ↓reduceIte] at h
        by_cases h3 : p.2.1 = q + ℓ <;> simp [h3] at h
  · intro h
    by_cases h1 : p.1.1 = q - 1 - ℓ
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : p.1.1 = q + ℓ
      · simp [h2] at h
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : p.2.1 = q + ℓ
        · exact h3
        · simp [h3] at h
  · intro h
    by_cases h1 : p.1.1 = q - 1 - ℓ
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : p.1.1 = q + ℓ
      · simp [h2] at h
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : p.2.1 = q + ℓ
        · simp [h3] at h
        · rcases hc with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
          · exact absurd a h1
          · exact absurd a h2
          · exact a
          · exact absurd a h3

public theorem frameRank_inj_on_frame {q ℓ : ℕ} {p₁ p₂ : Fin (2 * q) × Fin (2 * q)}
    (hp₁ : inFrame q ℓ p₁.1 p₁.2) (hp₂ : inFrame q ℓ p₂.1 p₂.2)
    (heq : frameRank q ℓ p₁ = frameRank q ℓ p₂) : p₁ = p₂ := by
  have h1 := p₁.1.2; have h2 := p₁.2.2; have h3 := p₂.1.2; have h4 := p₂.2.2
  have hc1 := frameSide_coord hp₁
  have hc2 := frameSide_coord hp₂
  unfold frameRank at heq
  cases hs₁ : frameSide q ℓ p₁.1 p₁.2 <;> cases hs₂ : frameSide q ℓ p₂.1 p₂.2 <;>
    simp only [hs₁, hs₂] at heq
  all_goals try omega
  · exact Prod.ext (Fin.ext ((hc1.1 hs₁).trans (hc2.1 hs₂).symm)) (Fin.ext (by omega))
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext ((hc1.2.2.1 hs₁).trans (hc2.2.2.1 hs₂).symm))
  · exact Prod.ext (Fin.ext ((hc1.2.1 hs₁).trans (hc2.2.1 hs₂).symm)) (Fin.ext (by omega))
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext ((hc1.2.2.2 hs₁).trans (hc2.2.2.2 hs₂).symm))

public theorem frameLt_iff_frameKey_lt {q ℓ : ℕ} {p₁ p₂ : Fin (2 * q) × Fin (2 * q)}
    (hp₁ : inFrame q ℓ p₁.1 p₁.2) (hp₂ : inFrame q ℓ p₂.1 p₂.2) :
    frameLt q ℓ p₁ p₂ ↔ frameKey q ℓ p₁ < frameKey q ℓ p₂ := by
  rw [frameRank_lt_iff]
  unfold frameKey
  have h1 := p₁.1.2; have h2 := p₁.2.2; have h3 := p₂.1.2; have h4 := p₂.2.2
  constructor
  · intro hlt
    have hq_pos : 0 < 2 * q := by omega
    have hstep : frameRank q ℓ p₁ * (2 * q) + p₁.1.1 < frameRank q ℓ p₂ * (2 * q) + p₂.1.1 := by
      nlinarith
    nlinarith
  · intro hlt
    by_contra hge
    have hle : frameRank q ℓ p₂ ≤ frameRank q ℓ p₁ := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hgt
    · have hp := frameRank_inj_on_frame hp₁ hp₂ heq.symm
      subst hp; omega
    · have hq_pos : 0 < 2 * q := by omega
      have hstep : frameRank q ℓ p₂ * (2 * q) + p₂.1.1 < frameRank q ℓ p₁ * (2 * q) + p₁.1.1 := by
        nlinarith
      nlinarith

public theorem shiftLR_spec {q i : ℕ} (hi : i + 1 < q) {p : Fin (2 * q) × Fin (2 * q)}
    (hp : inFrame q i p.1 p.2)
    (hlr : frameSide q i p.1 p.2 = .left ∨ frameSide q i p.1 p.2 = .right) :
    inFrame q (i + 1) (shiftLR i hi p).1 (shiftLR i hi p).2 ∧
    frameSide q (i + 1) (shiftLR i hi p).1 (shiftLR i hi p).2 = frameSide q i p.1 p.2 ∧
    (shiftLR i hi p).1 = p.1 ∧
    ((frameSide q i p.1 p.2 = .right ∧ p.2.1 = q + i ∧ (shiftLR i hi p).2.1 = q + i + 1) ∨
     (frameSide q i p.1 p.2 = .left ∧ p.2.1 = q - 1 - i ∧ (shiftLR i hi p).2.1 = q - 1 - (i + 1))) := by
  have hc := frameSide_coord hp
  rcases hp with ⟨_, hfr⟩
  have hne_up : p.1.1 ≠ q - 1 - i := by
    intro h; unfold frameSide at hlr; simp [h] at hlr
  have hne_down : p.1.1 ≠ q + i := by
    intro h; unfold frameSide at hlr
    have hne : q + i ≠ q - 1 - i := by omega
    simp [h, hne] at hlr
  have hrow_range : q - 1 - i < p.1.1 ∧ p.1.1 < q + i := by
    rcases hfr with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, b, c⟩ | ⟨_, b, c⟩ <;> omega
  unfold shiftLR
  rcases hlr with hL | hR
  · have hcol : p.2.1 = q - 1 - i := hc.2.2.2 hL
    have hif : (if frameSide q i p.1 p.2 = .right then (p.1, (⟨q + (i + 1), by omega⟩ : Fin (2 * q)))
        else (p.1, ⟨q - 1 - (i + 1), by omega⟩)) = (p.1, ⟨q - 1 - (i + 1), by omega⟩) :=
      ite_eq_right_iff.mpr fun h => absurd (hL.symm.trans h) (by decide)
    rw [hif]; dsimp only
    refine ⟨⟨hi, Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))⟩, ?_, rfl,
      Or.inr ⟨hL, hcol, rfl⟩⟩
    rw [hL]; unfold frameSide
    have h1 : p.1.1 ≠ q - 1 - (i + 1) := by omega
    have h2 : p.1.1 ≠ q + (i + 1) := by omega
    have h3 : (q - 1 - (i + 1)) ≠ q + (i + 1) := by omega
    simp [h1, h2, h3]
  · have hcol : p.2.1 = q + i := hc.2.2.1 hR
    have hif : (if frameSide q i p.1 p.2 = .right then (p.1, (⟨q + (i + 1), by omega⟩ : Fin (2 * q)))
        else (p.1, ⟨q - 1 - (i + 1), by omega⟩)) = (p.1, ⟨q + (i + 1), by omega⟩) :=
      ite_eq_left_iff.mpr fun h => absurd hR h
    rw [hif]; dsimp only
    refine ⟨⟨hi, Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))⟩, ?_, rfl,
      Or.inl ⟨hR, hcol, by omega⟩⟩
    rw [hR]; unfold frameSide
    have h1 : p.1.1 ≠ q - 1 - (i + 1) := by omega
    have h2 : p.1.1 ≠ q + (i + 1) := by omega
    simp [h1, h2]

public theorem frameLt_shiftLR_iff {q i : ℕ} (hi : i + 1 < q)
    {p₁ p₂ : Fin (2 * q) × Fin (2 * q)}
    (hp₁ : inFrame q i p₁.1 p₁.2) (hp₂ : inFrame q i p₂.1 p₂.2)
    (hlr₁ : frameSide q i p₁.1 p₁.2 = .left ∨ frameSide q i p₁.1 p₁.2 = .right)
    (hlr₂ : frameSide q i p₂.1 p₂.2 = .left ∨ frameSide q i p₂.1 p₂.2 = .right) :
    frameLt q (i + 1) (shiftLR i hi p₁) (shiftLR i hi p₂) ↔ frameLt q i p₁ p₂ := by
  have s1 := shiftLR_spec hi hp₁ hlr₁
  have s2 := shiftLR_spec hi hp₂ hlr₂
  unfold frameLt
  rw [s1.2.1, s2.2.1, s1.2.2.1, s2.2.2.1]
  rcases hlr₁ with h1 | h1 <;> rcases hlr₂ with h2 | h2 <;> simp [h1, h2]

end Workspace

/-! ## Part 2: Canonical `η`-Snapshots and Observation 12.1 (`c = 33`) -/

@[expose] public section

namespace FlpszInstance

/-- Domain size bound `3 * (δ⋆ + t)` from `[FLPSZ, Definition 12.1]`. -/
def snapBound (I : FlpszInstance) : ℕ := 3 * (I.δ_star + I.t)

end FlpszInstance

/-- A canonical `η`-snapshot (`[FLPSZ, Definitions 12.1–12.2]`, pp. 67, with `V(C)` canonicalized
to `Fin s` in exact `frameLt` order and `T` canonicalized inside `Fin I.snapBound`). -/
structure CanonicalSnapshot (I : FlpszInstance) (η : ℕ) where
  /-- Canonical set `T ⊆ Fin (3(δ⋆ + t))`. -/
  T : Finset (Fin I.snapBound)
  /-- Root subset `T' ⊆ T`. -/
  T' : Finset (Fin I.snapBound)
  /-- Root-label index `ρ : Fin M → Option (Fin |R(G)|)`. -/
  rho : Fin I.snapBound → Option (Fin I.G.roots.card)
  /-- Retained edge set `𝒫 ⊆ Sym2 (Fin M)` with `|𝒫| ≤ M`. -/
  edges : Finset (Sym2 (Fin I.snapBound))
  /-- Cardinality bound `|𝒫| ≤ 3(δ⋆ + t)`. -/
  edges_card : edges.card ≤ I.snapBound
  /-- Apex-neighborhood demand `out : Fin M → 2^A`. -/
  out : Fin I.snapBound → Finset {a : ℕ // a ∈ I.A}
  /-- Number of boundary vertices `s = |V(C)| ≤ η`. -/
  s : Fin (η + 1)
  /-- Attachment map `f : Fin s → Fin M ⊕ Fin s`. -/
  f : Fin s.1 → Fin I.snapBound ⊕ Fin s.1

/-- Equivalence between `CanonicalSnapshot I η` and a nested product/sigma type for `Fintype` and
`DecidableEq`. -/
def CanonicalSnapshot.equivProd (I : FlpszInstance) (η : ℕ) :
    CanonicalSnapshot I η ≃
      Finset (Fin I.snapBound) ×
      Finset (Fin I.snapBound) ×
      (Fin I.snapBound → Option (Fin I.G.roots.card)) ×
      {E : Finset (Sym2 (Fin I.snapBound)) // E.card ≤ I.snapBound} ×
      (Fin I.snapBound → Finset {a : ℕ // a ∈ I.A}) ×
      (Σ s : Fin (η + 1), (Fin s.1 → Fin I.snapBound ⊕ Fin s.1)) where
  toFun σ := (σ.T, σ.T', σ.rho, ⟨σ.edges, σ.edges_card⟩, σ.out, ⟨σ.s, σ.f⟩)
  invFun p :=
    { T := p.1
      T' := p.2.1
      rho := p.2.2.1
      edges := p.2.2.2.1.1
      edges_card := p.2.2.2.1.2
      out := p.2.2.2.2.1
      s := p.2.2.2.2.2.1
      f := p.2.2.2.2.2.2 }
  left_inv σ := by cases σ; rfl
  right_inv p := by rcases p with ⟨_, _, _, ⟨_, _⟩, _, ⟨_, _⟩⟩; rfl

noncomputable instance (I : FlpszInstance) (η : ℕ) : Fintype (CanonicalSnapshot I η) :=
  letI := Classical.decEq (Fin I.snapBound)
  letI := Classical.decEq (Sym2 (Fin I.snapBound))
  letI := Classical.decEq {a : ℕ // a ∈ I.A}
  Fintype.ofEquiv _ (CanonicalSnapshot.equivProd I η).symm

end

namespace FlpszInstance

private theorem card_bounded_edgeSets_le (M : ℕ) :
    Fintype.card {E : Finset (Sym2 (Fin M)) // E.card ≤ M} ≤ (M ^ 2 + 1) ^ M := by
  classical
  let decode : (Fin M → Option (Sym2 (Fin M))) → {E : Finset (Sym2 (Fin M)) // E.card ≤ M} :=
    fun g => ⟨Finset.univ.biUnion fun i => (g i).toFinset, by
      calc (Finset.univ.biUnion fun i : Fin M => (g i).toFinset).card
          ≤ ∑ i : Fin M, ((g i).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin M, 1 := Finset.sum_le_sum fun i _ => by cases g i <;> simp
        _ = M := by simp⟩
  have hsurj : Function.Surjective decode := by
    rintro ⟨E, hE⟩
    let L := E.toList
    have hLlen : L.length = E.card := Finset.length_toList E
    refine ⟨fun i => if h : i.1 < L.length then some (L[i.1]'h) else none, ?_⟩
    apply Subtype.ext
    ext e
    simp only [decode, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h
      · simp only [Option.toFinset_some, Finset.mem_singleton] at hi
        subst hi
        exact (Finset.mem_toList (s := E)).mp (List.getElem_mem h)
      · simp at hi
    · intro he
      have hmem : e ∈ L := (Finset.mem_toList (s := E)).mpr he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨k, by omega⟩, ?_⟩
      simp [hk]
  have hle := Fintype.card_le_of_surjective decode hsurj
  have hsym : Fintype.card (Sym2 (Fin M)) ≤ M ^ 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right]
    have hmul : (M + 1) * M ≤ 2 * (M ^ 2) := by
      cases M with
      | zero => simp
      | succ k => nlinarith
    have hsub : M + 1 - 1 = M := by omega
    rw [hsub]
    exact Nat.div_le_of_le_mul hmul
  calc Fintype.card {E : Finset (Sym2 (Fin M)) // E.card ≤ M}
      ≤ Fintype.card (Fin M → Option (Sym2 (Fin M))) := hle
    _ = (Fintype.card (Sym2 (Fin M)) + 1) ^ M := by
        simp [Fintype.card_option]
    _ ≤ (M ^ 2 + 1) ^ M := Nat.pow_le_pow_left (by omega) M

/-- **Observation 12.1** (`[FLPSZ, Observation 12.1]`), with explicit
computable constant **`c = 33`**: for `1 ≤ I.t`, `1 ≤ I.δ_star`, `2 ≤ η`, and
`I.G.roots.card ≤ I.δ_star`,
`Fintype.card (CanonicalSnapshot I η) ≤ (I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (33 * η)`. -/
public theorem card_canonicalSnapshot_le (I : FlpszInstance) {η : ℕ}
    (ht : 1 ≤ I.t) (hδ : 1 ≤ I.δ_star) (hη : 2 ≤ η)
    (hR : I.G.roots.card ≤ I.δ_star) :
    Fintype.card (CanonicalSnapshot I η) ≤
      (I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (33 * η) := by
  classical
  set S := I.t + I.δ_star
  set M := I.snapBound
  have hM_eq : M = 3 * S := by dsimp [M, S, snapBound]; omega
  have hS_ge2 : 2 ≤ S := by omega
  have hcard_eq : Fintype.card (CanonicalSnapshot I η) =
      2 ^ M * 2 ^ M * (I.G.roots.card + 1) ^ M *
      Fintype.card {E : Finset (Sym2 (Fin M)) // E.card ≤ M} *
      (2 ^ I.A.card) ^ M *
      (∑ s : Fin (η + 1), (M + s.1) ^ s.1) := by
    rw [Fintype.card_congr (CanonicalSnapshot.equivProd I η)]
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option, Fintype.card_sigma, Fintype.card_sum]
    rw [Fintype.card_coe]
    ring
  -- Factor 1 & 2: `2 ^ M ≤ S ^ M`
  have hf1 : 2 ^ M ≤ S ^ M := Nat.pow_le_pow_left hS_ge2 M
  -- Factor 3: `(I.G.roots.card + 1) ^ M ≤ S ^ M`
  have hf3 : (I.G.roots.card + 1) ^ M ≤ S ^ M := Nat.pow_le_pow_left (by omega) M
  -- Factor 4: `(M ^ 2 + 1) ^ M ≤ S ^ (6 * M)`
  have hf4 : Fintype.card {E : Finset (Sym2 (Fin M)) // E.card ≤ M} ≤ S ^ (6 * M) := by
    have hbase : M ^ 2 + 1 ≤ S ^ 6 := by
      have h1 : M ^ 2 + 1 = 9 * S ^ 2 + 1 := by rw [hM_eq]; ring
      have h2 : 16 ≤ S ^ 4 := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ S ^ 4 := Nat.pow_le_pow_left hS_ge2 4
      have h3 : S ^ 6 = S ^ 2 * S ^ 4 := by ring
      nlinarith
    calc Fintype.card {E : Finset (Sym2 (Fin M)) // E.card ≤ M}
        ≤ (M ^ 2 + 1) ^ M := card_bounded_edgeSets_le M
      _ ≤ (S ^ 6) ^ M := Nat.pow_le_pow_left hbase M
      _ = S ^ (6 * M) := by rw [← pow_mul]
  -- Factor 5: `(2 ^ I.A.card) ^ M ≤ S ^ (3 * (I.t ^ 2 + I.t * I.δ_star))`
  have hf5 : (2 ^ I.A.card) ^ M ≤ S ^ (3 * (I.t ^ 2 + I.t * I.δ_star)) := by
    have hA : 2 ^ I.A.card ≤ 2 ^ I.t := Nat.pow_le_pow_right (by omega) I.A_card
    have hexp : I.t * M = 3 * (I.t ^ 2 + I.t * I.δ_star) := by rw [hM_eq]; dsimp [S]; ring
    calc (2 ^ I.A.card) ^ M
        ≤ (2 ^ I.t) ^ M := Nat.pow_le_pow_left hA M
      _ = 2 ^ (I.t * M) := by rw [← pow_mul]
      _ = 2 ^ (3 * (I.t ^ 2 + I.t * I.δ_star)) := by rw [hexp]
      _ ≤ S ^ (3 * (I.t ^ 2 + I.t * I.δ_star)) := Nat.pow_le_pow_left hS_ge2 _
  -- Factor 6: `∑_{s ≤ η} (M + s)^s ≤ S ^ M * η ^ (4 * η)`
  have hf6 : (∑ s : Fin (η + 1), (M + s.1) ^ s.1) ≤ S ^ M * η ^ (4 * η) := by
    have hsum_le : (∑ s : Fin (η + 1), (M + s.1) ^ s.1) ≤ (η + 1) * (M + η) ^ η := by
      have hterm : ∀ s : Fin (η + 1), (M + s.1) ^ s.1 ≤ (M + η) ^ η := fun s => by
        have hs : s.1 ≤ η := Nat.lt_succ_iff.mp s.2
        calc (M + s.1) ^ s.1 ≤ (M + η) ^ s.1 := Nat.pow_le_pow_left (by omega) _
          _ ≤ (M + η) ^ η := Nat.pow_le_pow_right (by omega) hs
      calc (∑ s : Fin (η + 1), (M + s.1) ^ s.1)
          ≤ ∑ _s : Fin (η + 1), (M + η) ^ η := Finset.sum_le_sum fun s _ => hterm s
        _ = (η + 1) * (M + η) ^ η := by simp
    have hη1 : η + 1 ≤ η ^ η := by
      have h2n : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Nat.pow_succ]
          omega
      exact (h2n η).trans (Nat.pow_le_pow_left hη η)
    have hpow_le : (M + η) ^ η ≤ S ^ M * η ^ (3 * η) := by
      by_cases hle : S ≤ η
      · have hbase : M + η ≤ η ^ 3 := by
          have : M + η ≤ 4 * η := by omega
          have h4 : 4 ≤ η ^ 2 := by nlinarith
          nlinarith
        calc (M + η) ^ η
            ≤ (η ^ 3) ^ η := Nat.pow_le_pow_left hbase η
          _ = η ^ (3 * η) := by rw [← pow_mul]
          _ ≤ S ^ M * η ^ (3 * η) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      · have hlt : η < S := by omega
        have hbase : M + η ≤ S ^ 3 := by
          have : M + η ≤ 4 * S := by omega
          have h4 : 4 ≤ S ^ 2 := by nlinarith
          nlinarith
        calc (M + η) ^ η
            ≤ (M + η) ^ S := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ (S ^ 3) ^ S := Nat.pow_le_pow_left hbase S
          _ = S ^ M := by rw [← pow_mul, hM_eq]
          _ ≤ S ^ M * η ^ (3 * η) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    calc (∑ s : Fin (η + 1), (M + s.1) ^ s.1)
        ≤ (η + 1) * (M + η) ^ η := hsum_le
      _ ≤ η ^ η * (S ^ M * η ^ (3 * η)) := Nat.mul_le_mul hη1 hpow_le
      _ = S ^ M * (η ^ η * η ^ (3 * η)) := by ring
      _ = S ^ M * η ^ (4 * η) := by
          congr 1; rw [← pow_add]; congr 1; omega
  -- Combine all 6 factors
  have hSM_le : 10 * M + 3 * (I.t ^ 2 + I.t * I.δ_star) ≤ 33 * (I.t ^ 2 + I.t * I.δ_star) := by
    have h1 : S ≤ I.t ^ 2 + I.t * I.δ_star := by
      dsimp [S]; nlinarith
    rw [hM_eq]; omega
  rw [hcard_eq]
  calc 2 ^ M * 2 ^ M * (I.G.roots.card + 1) ^ M *
        Fintype.card {E : Finset (Sym2 (Fin M)) // E.card ≤ M} *
        (2 ^ I.A.card) ^ M * (∑ s : Fin (η + 1), (M + s.1) ^ s.1)
      ≤ S ^ M * S ^ M * S ^ M * S ^ (6 * M) * S ^ (3 * (I.t ^ 2 + I.t * I.δ_star)) *
        (S ^ M * η ^ (4 * η)) := by
          gcongr
    _ = S ^ (10 * M + 3 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (4 * η) := by
          have hSprod : S ^ M * S ^ M * S ^ M * S ^ (6 * M) *
              S ^ (3 * (I.t ^ 2 + I.t * I.δ_star)) * S ^ M =
              S ^ (10 * M + 3 * (I.t ^ 2 + I.t * I.δ_star)) := by
            simp only [← pow_add]; congr 1; omega
          calc S ^ M * S ^ M * S ^ M * S ^ (6 * M) * S ^ (3 * (I.t ^ 2 + I.t * I.δ_star)) *
                (S ^ M * η ^ (4 * η))
              = (S ^ M * S ^ M * S ^ M * S ^ (6 * M) * S ^ (3 * (I.t ^ 2 + I.t * I.δ_star)) *
                S ^ M) * η ^ (4 * η) := by ring
            _ = S ^ (10 * M + 3 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (4 * η) := by rw [hSprod]
    _ ≤ S ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) * η ^ (33 * η) := by
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hSM_le)
            (Nat.pow_le_pow_right (by omega) (by omega))

end FlpszInstance

/-! ## Part 3: `IsSdEta`, `PartialSolution`, `camera`, `IsRealizable`, Observation 12.2 -/

@[expose] public section

open Classical in
/-- Degree of a vertex `v` in a `FinSimpleGraph`. -/
noncomputable def FinSimpleGraph.deg (H : FinSimpleGraph) (v : ℕ) : ℕ :=
  (H.verts.filter fun w => H.adj.Adj v w).card

open Classical in
/-- `H' ∈ sd^η(H)` (`[FLPSZ, Definition 12.3]`):
1. `R(H') = V(H') ∩ R(H)` with identical root labels,
2. `H'[V(H') ∩ V(H)]` is a subgraph of `H`,
3. every new vertex `u ∈ V(H') \ V(H)` has degree **exactly 1** in `H'` (so every component
   containing only new vertices is a `K_2`, and every new vertex adjacent to `V(H)` is pendant),
4. each `v ∈ V(H') ∩ V(H)` has at most `deg_H(v)` new pendant neighbors,
5. `|V(H') \ V(H)| ≤ η`. -/
def IsSdEta (H : RootedGraph) (η : ℕ) (H' : RootedGraph) : Prop :=
  H'.roots = H'.graph.verts ∩ H.roots ∧
  (∀ v ∈ H'.roots, H'.label v = H.label v) ∧
  (∀ u v, u ∈ H.graph.verts → v ∈ H.graph.verts → H'.graph.adj.Adj u v → H.graph.adj.Adj u v) ∧
  (∀ u ∈ H'.graph.verts \ H.graph.verts, ∃! w, H'.graph.adj.Adj u w) ∧
  (∀ v ∈ H'.graph.verts ∩ H.graph.verts,
    ((H'.graph.verts \ H.graph.verts).filter fun u => H'.graph.adj.Adj v u).card ≤ H.graph.deg v) ∧
  (H'.graph.verts \ H.graph.verts).card ≤ η

namespace FlpszInstance

open Classical in
/-- The rooted graph `G*_ℓ` induced on `I.diskExtVerts W ℓ` with roots `I.G.roots ∩ diskExtVerts W ℓ`. -/
noncomputable def starRooted (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ : ℕ) : RootedGraph where
  graph := I.starG W ℓ
  roots := I.G.roots ∩ I.diskExtVerts W ℓ
  roots_sub v hv := by
    rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
    exact Finset.mem_inter.mpr ⟨I.G.roots_sub h1, h2⟩
  label := I.G.label
  label_inj u hu v hv := I.G.label_inj u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1

/-- Lift a `RootedTopoMinor H' (I.starRooted W ℓ)` to a `RootedTopoMinor H' I.G`. -/
noncomputable def liftStarTopoMinor (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ : ℕ) {H' : RootedGraph} (M : RootedTopoMinor H' (I.starRooted W ℓ)) :
    RootedTopoMinor H' I.G where
  phi := M.phi
  phi_maps h hh := (Finset.mem_inter.mp (M.phi_maps h hh)).1
  phi_inj := M.phi_inj
  phi_roots h hh := ⟨(Finset.mem_inter.mp (M.phi_roots h hh).1).1, (M.phi_roots h hh).2⟩
  varphi u v hlt hadj :=
    (M.varphi u v hlt hadj).map
      (SimpleGraph.Hom.ofLE (fun _ _ (h : (I.starRooted W ℓ).graph.adj.Adj _ _) => h.1))
  varphi_isPath u v hlt hadj := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    simpa using (M.varphi_isPath u v hlt hadj).support_nodup
  intern_avoid_branch u v hlt hadj h hh := by
    rw [SimpleGraph.Walk.support_map]
    simpa using M.intern_avoid_branch u v hlt hadj h hh
  intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x := by
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
    simpa using M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x

/-- An `(ℓ, η)`-partial solution (`[FLPSZ, Definition 12.4]`). -/
structure PartialSolution (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ η : ℕ) where
  /-- Ambient rooted graph `H` with `|E(H)| + is(H) ≤ 3(δ⋆ + t)`. -/
  H : RootedGraph
  /-- Restricted graph `H' ∈ sd^η(H)`. -/
  H' : RootedGraph
  /-- Size bound `|E(H)| + is(H) ≤ 3(δ⋆ + t)`. -/
  H_size : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.snapBound
  /-- Snapshot domain bound `|T| + |𝒫| ≤ 3(δ⋆ + t)` (`T = V(H') ∩ V(H)`, `𝒫 = E(H') ∩ E(H)`). -/
  TP_size : (H'.graph.verts ∩ H.graph.verts).card +
    (H'.graph.edgePairs.filter fun p => p.1 ∈ H.graph.verts ∧ p.2 ∈ H.graph.verts).card ≤
    I.snapBound
  /-- `H' ∈ sd^η(H)`. -/
  H'_sd : IsSdEta H η H'
  /-- Physical witness `M_phys` of `H'` in `G*_ℓ`. -/
  M_phys : RootedTopoMinor H' (I.starRooted W ℓ)
  /-- Apex-neighborhood demand `out : V(H') → 2^A`. -/
  out : ℕ → Finset ℕ
  /-- Condition 2(a): every vertex of the representation `M_rep` outside `φ(V(H') \ V(H))`
  belongs to `V(G̃_{ℓ-1})`. -/
  rep_in_prev :
    ∀ x ∈ (I.repWitness (I.liftStarTopoMinor W ℓ M_phys)).realization.verts,
      x ∉ (H'.graph.verts \ H.graph.verts).image M_phys.phi →
      1 ≤ ℓ ∧ x ∈ I.diskExtVerts W (ℓ - 1)
  /-- Condition 2(b): every `φ(v)` for `v ∈ V(H') \ V(H)` lies in a left or right noose of
  `Frame[ℓ]`. -/
  new_in_lr : ∀ v ∈ H'.graph.verts \ H.graph.verts,
    ∃ i j : Fin (2 * q), Workspace.inFrame q ℓ i j ∧
      (Workspace.frameSide q ℓ i j = .left ∨ Workspace.frameSide q ℓ i j = .right) ∧
      M_phys.phi v ∈ W.cell i j
  /-- Condition 2(c): every noose of `Frame[ℓ]` contains at most one vertex of `φ(V(H'))`. -/
  noose_uniq : ∀ i j : Fin (2 * q), Workspace.inFrame q ℓ i j →
    ∀ v₁ ∈ H'.graph.verts, ∀ v₂ ∈ H'.graph.verts,
      M_phys.phi v₁ ∈ W.cell i j → M_phys.phi v₂ ∈ W.cell i j → v₁ = v₂
  /-- Condition 2(d): for `v ∈ (V(H') ∩ V(H)) \ R(H')`, `out(v) ⊆ A ∩ N_G(φ(v))`. -/
  out_sub : ∀ v ∈ (H'.graph.verts ∩ H.graph.verts) \ H'.roots,
    ∀ a ∈ out v, a ∈ I.A ∧ I.G.graph.adj.Adj a (M_phys.phi v)

end FlpszInstance

end

@[expose] public section

namespace FlpszInstance.PartialSolution

/-- The old vertex set `T = V(H') ∩ V(H)`. -/
def T_set {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : Finset ℕ :=
  P.H'.graph.verts ∩ P.H.graph.verts

/-- The new boundary vertex set `C = V(H') \ V(H)`. -/
def C_set {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : Finset ℕ :=
  P.H'.graph.verts \ P.H.graph.verts

/-- The lifted witness of `H'` in `I.G`. -/
noncomputable def M_G {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : RootedTopoMinor P.H' I.G :=
  I.liftStarTopoMinor W ℓ P.M_phys

/-- Sorted list of old vertices `T_set` in ascending `ℕ`-order. -/
noncomputable def tList {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : List ℕ :=
  P.T_set.sort (· ≤ ·)

open Classical in
/-- For `v ∈ C_set`, its unique enclosing cell in `Frame[ℓ]`, or `none` outside `C_set`. -/
noncomputable def cellOfOpt {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) (v : ℕ) :
    Option (Fin (2 * q) × Fin (2 * q)) :=
  if h : v ∈ P.C_set then
    some ((P.new_in_lr v h).choose, (P.new_in_lr v h).choose_spec.choose)
  else none

/-- Sorting key on `C_set` induced by `Workspace.frameKey q ℓ` of the enclosing cell. -/
noncomputable def cKey {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) (v : ℕ) : ℕ :=
  match P.cellOfOpt v with
  | some p => Workspace.frameKey q ℓ p
  | none => 0

end FlpszInstance.PartialSolution

end

namespace FlpszInstance.PartialSolution

public theorem tList_length {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : P.tList.length = P.T_set.card :=
  Finset.length_sort _

public theorem tList_length_le {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : P.tList.length ≤ I.snapBound := by
  rw [tList_length]; exact le_trans (Nat.le_add_right _ _) P.TP_size

public theorem mem_tList {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) {v : ℕ} : v ∈ P.tList ↔ v ∈ P.T_set :=
  Finset.mem_sort _

public theorem tList_nodup {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : P.tList.Nodup :=
  Finset.sort_nodup _ _

public theorem cellOfOpt_spec {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) {v : ℕ} (hv : v ∈ P.C_set) :
    ∃ p : Fin (2 * q) × Fin (2 * q),
      P.cellOfOpt v = some p ∧
      Workspace.inFrame q ℓ p.1 p.2 ∧
      (Workspace.frameSide q ℓ p.1 p.2 = .left ∨ Workspace.frameSide q ℓ p.1 p.2 = .right) ∧
      P.M_phys.phi v ∈ W.cell p.1 p.2 := by
  classical
  have h := P.new_in_lr v hv
  refine ⟨(h.choose, h.choose_spec.choose), by simp [cellOfOpt, hv], ?_⟩
  exact h.choose_spec.choose_spec

public theorem cellOfOpt_eq_of_mem_cell {I : FlpszInstance} {q ℓ η : ℕ}
    {W : Workspace I.D.plane (2 * q)} (P : FlpszInstance.PartialSolution I W ℓ η)
    {v : ℕ} (hv : v ∈ P.C_set) {p : Fin (2 * q) × Fin (2 * q)}
    (hmem : P.M_phys.phi v ∈ W.cell p.1 p.2) :
    P.cellOfOpt v = some p := by
  obtain ⟨p₀, hopt, _, _, hmem₀⟩ := P.cellOfOpt_spec hv
  have heq : p₀ = p := by
    by_contra hne
    exact Finset.disjoint_left.mp (W.cell_disj p₀.1 p₀.2 p.1 p.2 hne) hmem₀ hmem
  rw [hopt, heq]

public theorem cKey_inj_on_C {I : FlpszInstance} {q ℓ η : ℕ}
    {W : Workspace I.D.plane (2 * q)} (P : FlpszInstance.PartialSolution I W ℓ η)
    {u v : ℕ} (hu : u ∈ P.C_set) (hv : v ∈ P.C_set) (heq : P.cKey u = P.cKey v) : u = v := by
  obtain ⟨pu, hoptu, hfu, _, hmu⟩ := P.cellOfOpt_spec hu
  obtain ⟨pv, hoptv, hfv, _, hmv⟩ := P.cellOfOpt_spec hv
  unfold cKey at heq
  rw [hoptu, hoptv] at heq
  have hp : pu = pv := Workspace.frameKey_inj heq
  subst hp
  exact P.noose_uniq pu.1 pu.2 hfu u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 hmu hmv

open Classical in
/-- Sorted list of new boundary vertices `C_set` in exact `Workspace.frameLt q ℓ` order. -/
public noncomputable def cList {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : List ℕ :=
  (P.C_set.image P.cKey |>.sort (· ≤ ·)).map fun k =>
    if h : ∃ v ∈ P.C_set, P.cKey v = k then h.choose else 0

public theorem cList_length {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : P.cList.length = P.C_set.card := by
  classical
  simp only [cList, List.length_map, Finset.length_sort]
  exact Finset.card_image_of_injOn fun u hu v hv h => P.cKey_inj_on_C hu hv h

public theorem cList_length_le {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : P.cList.length ≤ η := by
  rw [cList_length]; exact P.H'_sd.2.2.2.2.2

public theorem mem_cList {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) {v : ℕ} : v ∈ P.cList ↔ v ∈ P.C_set := by
  classical
  simp only [cList, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨u, hu, rfl⟩, hvu⟩
    have hex : ∃ w ∈ P.C_set, P.cKey w = P.cKey u := ⟨u, hu, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)] at hvu
    rw [← hvu]; exact hex.choose_spec.1
  · intro hv
    refine ⟨P.cKey v, ⟨v, hv, rfl⟩, ?_⟩
    have hex : ∃ w ∈ P.C_set, P.cKey w = P.cKey v := ⟨v, hv, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact P.cKey_inj_on_C hex.choose_spec.1 hv hex.choose_spec.2

public theorem cList_nodup {I : FlpszInstance} {q ℓ η : ℕ} {W : Workspace I.D.plane (2 * q)}
    (P : FlpszInstance.PartialSolution I W ℓ η) : P.cList.Nodup := by
  classical
  unfold cList
  refine ((P.C_set.image P.cKey).sort_nodup (· ≤ ·)).map_on ?_
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_sort, Finset.mem_image] at hk₁ hk₂
  obtain ⟨u₁, hu₁, rfl⟩ := hk₁
  obtain ⟨u₂, hu₂, rfl⟩ := hk₂
  have hx1 : ∃ w ∈ P.C_set, P.cKey w = P.cKey u₁ := ⟨u₁, hu₁, rfl⟩
  have hx2 : ∃ w ∈ P.C_set, P.cKey w = P.cKey u₂ := ⟨u₂, hu₂, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hx1), dite_eq_left_of_eq_true (eq_true hx2)] at heq
  rw [← hx1.choose_spec.2, heq, hx2.choose_spec.2]

public theorem cList_strict_order {I : FlpszInstance} {q ℓ η : ℕ}
    {W : Workspace I.D.plane (2 * q)} (P : FlpszInstance.PartialSolution I W ℓ η)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < P.cList.length) (hk₂ : k₂ < P.cList.length) (hlt : k₁ < k₂) :
    P.cKey (P.cList[k₁]'hk₁) < P.cKey (P.cList[k₂]'hk₂) := by
  classical
  set S := P.C_set.image P.cKey
  have hlen : (S.sort (· ≤ ·)).length = P.cList.length := by simp [cList, S]
  have hpw := Finset.pairwise_sort S (· ≤ ·)
  have hnd := S.sort_nodup (· ≤ ·)
  have hget_key : ∀ (k : ℕ) (hk : k < P.cList.length),
      P.cKey (P.cList[k]'hk) = (S.sort (· ≤ ·))[k]'(by omega) := by
    intro k hk
    have hkS : (S.sort (· ≤ ·))[k]'(by omega) ∈ S :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    obtain ⟨u, hu, hku⟩ := Finset.mem_image.mp hkS
    have hex : ∃ w ∈ P.C_set, P.cKey w = (S.sort (· ≤ ·))[k]'(by omega) := ⟨u, hu, hku⟩
    have hcget : P.cList[k]'hk =
        (if h : ∃ v ∈ P.C_set, P.cKey v = (S.sort (· ≤ ·))[k]'(by omega) then h.choose else 0) := by
      simp [cList, S]
    rw [hcget, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec.2
  rw [hget_key k₁ hk₁, hget_key k₂ hk₂]
  have hle : (S.sort (· ≤ ·))[k₁]'(by omega) ≤ (S.sort (· ≤ ·))[k₂]'(by omega) :=
    List.pairwise_iff_getElem.mp hpw k₁ k₂ (by omega) (by omega) hlt
  have hne : (S.sort (· ≤ ·))[k₁]'(by omega) ≠ (S.sort (· ≤ ·))[k₂]'(by omega) := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  omega

public theorem cList_frameLt {I : FlpszInstance} {q ℓ η : ℕ}
    {W : Workspace I.D.plane (2 * q)} (P : FlpszInstance.PartialSolution I W ℓ η)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < P.cList.length) (hk₂ : k₂ < P.cList.length)
    {p₁ p₂ : Fin (2 * q) × Fin (2 * q)}
    (hp₁ : P.cellOfOpt (P.cList[k₁]'hk₁) = some p₁)
    (hp₂ : P.cellOfOpt (P.cList[k₂]'hk₂) = some p₂) :
    k₁ < k₂ ↔ Workspace.frameLt q ℓ p₁ p₂ := by
  have hm₁ : P.cList[k₁]'hk₁ ∈ P.C_set := P.mem_cList.mp (List.getElem_mem hk₁)
  have hm₂ : P.cList[k₂]'hk₂ ∈ P.C_set := P.mem_cList.mp (List.getElem_mem hk₂)
  obtain ⟨p₁', hopt₁, hf₁, _, _⟩ := P.cellOfOpt_spec hm₁
  obtain ⟨p₂', hopt₂, hf₂, _, _⟩ := P.cellOfOpt_spec hm₂
  rw [hp₁] at hopt₁; injection hopt₁ with hpeq₁; subst hpeq₁
  rw [hp₂] at hopt₂; injection hopt₂ with hpeq₂; subst hpeq₂
  rw [Workspace.frameLt_iff_frameKey_lt hf₁ hf₂]
  have hk_eq : ∀ {k : ℕ} (hk : k < P.cList.length) {p : Fin (2 * q) × Fin (2 * q)},
      P.cellOfOpt (P.cList[k]'hk) = some p → P.cKey (P.cList[k]'hk) = Workspace.frameKey q ℓ p := by
    intro k hk p hp; unfold cKey; rw [hp]
  rw [← hk_eq hk₁ hp₁, ← hk_eq hk₂ hp₂]
  constructor
  · exact P.cList_strict_order hk₁ hk₂
  · intro hlt
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
    · omega
    · have := P.cList_strict_order hk₂ hk₁ hgt; omega

public theorem cList_unique_neighbor {I : FlpszInstance} {q ℓ η : ℕ}
    {W : Workspace I.D.plane (2 * q)} (P : FlpszInstance.PartialSolution I W ℓ η)
    {u : ℕ} (hu : u ∈ P.C_set) : ∃! w, P.H'.graph.adj.Adj u w :=
  P.H'_sd.2.2.2.1 u hu

end FlpszInstance.PartialSolution

@[expose] public section

namespace FlpszInstance

open Classical in
/-- Canonical index of a root vertex `r ∈ I.G.roots` in `I.G.roots.sort (· ≤ ·)`. -/
noncomputable def rootIdx (I : FlpszInstance) (r : ℕ) : Option (Fin I.G.roots.card) :=
  let L := I.G.roots.sort (· ≤ ·)
  if h : ∃ k : Fin I.G.roots.card, L[k.1]'(by rw [Finset.length_sort]; exact k.2) = r then
    some h.choose
  else none

open Classical in
/-- The `(ℓ, η)`-camera (`[FLPSZ, Definition 12.5]`), mapping an
`(ℓ, η)`-partial solution to its `CanonicalSnapshot I η`. -/
noncomputable def camera (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ η : ℕ) (P : I.PartialSolution W ℓ η) : CanonicalSnapshot I η :=
  let M := I.snapBound
  let tL := P.tList
  let cL := P.cList
  let tSet : Finset (Fin M) := Finset.univ.filter fun i : Fin M => i.1 < tL.length
  let tRoots : Finset (Fin M) := Finset.univ.filter fun i : Fin M =>
    ∃ h : i.1 < tL.length, tL[i.1]'h ∈ P.H'.roots
  let rhoFn : Fin M → Option (Fin I.G.roots.card) := fun i =>
    if h : i.1 < tL.length then
      if tL[i.1]'h ∈ P.H'.roots then I.rootIdx (P.M_phys.phi (tL[i.1]'h)) else none
    else none
  let edgeSet : Finset (Sym2 (Fin M)) :=
    ((Finset.univ : Finset (Fin M × Fin M)).filter fun p =>
      p.1.1 < p.2.1 ∧ ∃ (h1 : p.1.1 < tL.length) (h2 : p.2.1 < tL.length),
        P.H'.graph.adj.Adj (tL[p.1.1]'h1) (tL[p.2.1]'h2)).image fun p => s(p.1, p.2)
  let outFn : Fin M → Finset {a : ℕ // a ∈ I.A} := fun i =>
    if h : i.1 < tL.length then
      if tL[i.1]'h ∈ P.H'.roots then ∅
      else Finset.univ.filter fun a : {x : ℕ // x ∈ I.A} => a.1 ∈ P.out (tL[i.1]'h)
    else ∅
  let sFin : Fin (η + 1) := ⟨cL.length, Nat.lt_succ_of_le P.cList_length_le⟩
  let fFn : Fin sFin.1 → Fin M ⊕ Fin sFin.1 := fun k =>
    let u := cL[k.1]'k.2
    let hu : u ∈ P.C_set := P.mem_cList.mp (List.getElem_mem k.2)
    let w := (P.cList_unique_neighbor hu).choose
    if hwT : w ∈ P.T_set then
      have hex : ∃ i : Fin M, ∃ h : i.1 < tL.length, tL[i.1]'h = w := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_tList.mpr hwT)
        exact ⟨⟨idx, lt_of_lt_of_le hidx P.tList_length_le⟩, hidx, heq⟩
      Sum.inl hex.choose
    else
      have hwC : w ∈ P.C_set := by
        have hwV : w ∈ P.H'.graph.verts :=
          (P.H'.graph.adj_verts u w (P.cList_unique_neighbor hu).choose_spec.1).2
        refine Finset.mem_sdiff.mpr ⟨hwV, fun hwH => hwT (Finset.mem_inter.mpr ⟨hwV, hwH⟩)⟩
      have hex : ∃ j : Fin sFin.1, cL[j.1]'j.2 = w := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_cList.mpr hwC)
        exact ⟨⟨idx, hidx⟩, heq⟩
      Sum.inr hex.choose
  { T := tSet
    T' := tRoots
    rho := rhoFn
    edges := edgeSet
    edges_card := by
      have hsub_card :
          ((Finset.univ : Finset (Fin M × Fin M)).filter fun p =>
            p.1.1 < p.2.1 ∧ ∃ (h1 : p.1.1 < tL.length) (h2 : p.2.1 < tL.length),
              P.H'.graph.adj.Adj (tL[p.1.1]'h1) (tL[p.2.1]'h2)).card ≤
          (P.H'.graph.edgePairs.filter fun e => e.1 ∈ P.H.graph.verts ∧ e.2 ∈ P.H.graph.verts).card := by
        refine Finset.card_le_card_of_injOn
          (fun p => if h : p.1.1 < tL.length ∧ p.2.1 < tL.length then
            (tL[p.1.1]'h.1, tL[p.2.1]'h.2) else (0, 0)) ?_ ?_
        · intro p hp
          obtain ⟨hlt, h1, h2, hadj⟩ := (Finset.mem_filter.mp hp).2
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true (show p.1.1 < tL.length ∧ p.2.1 < tL.length from ⟨h1, h2⟩))]
          have hpw := Finset.pairwise_sort P.T_set (· ≤ ·)
          have hle : tL[p.1.1]'h1 ≤ tL[p.2.1]'h2 :=
            List.pairwise_iff_getElem.mp hpw p.1.1 p.2.1 h1 h2 hlt
          have hne : tL[p.1.1]'h1 ≠ tL[p.2.1]'h2 := P.H'.graph.adj.ne_of_adj hadj
          have hm1 : tL[p.1.1]'h1 ∈ P.T_set := P.mem_tList.mp (List.getElem_mem h1)
          have hm2 : tL[p.2.1]'h2 ∈ P.T_set := P.mem_tList.mp (List.getElem_mem h2)
          simp only [Finset.mem_coe, Finset.mem_filter, FinSimpleGraph.edgePairs, Finset.mem_product]
          exact ⟨⟨⟨(Finset.mem_inter.mp hm1).1, (Finset.mem_inter.mp hm2).1⟩,
            lt_of_le_of_ne hle hne, hadj⟩,
            (Finset.mem_inter.mp hm1).2, (Finset.mem_inter.mp hm2).2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨_, h11, h12, _⟩ := (Finset.mem_filter.mp hp₁).2
          obtain ⟨_, h21, h22, _⟩ := (Finset.mem_filter.mp hp₂).2
          dsimp only at heq
          rw [dite_eq_left_of_eq_true (eq_true (show p₁.1.1 < tL.length ∧ p₁.2.1 < tL.length from ⟨h11, h12⟩)),
              dite_eq_left_of_eq_true (eq_true (show p₂.1.1 < tL.length ∧ p₂.2.1 < tL.length from ⟨h21, h22⟩))] at heq
          rcases Prod.mk.inj heq with ⟨he1, he2⟩
          have hnd := P.tList_nodup
          have hi1 := (List.Nodup.getElem_inj_iff hnd).mp he1
          have hi2 := (List.Nodup.getElem_inj_iff hnd).mp he2
          exact Prod.ext (Fin.ext hi1) (Fin.ext hi2)
      exact le_trans Finset.card_image_le (le_trans hsub_card (le_trans (Nat.le_add_left _ _) P.TP_size))
    out := outFn
    s := sFin
    f := fFn }

/-- An `η`-snapshot `σ` is `(ℓ, η)`-realizable (`[FLPSZ, Definition 12.9]`). -/
def IsRealizable (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ η : ℕ) (σ : CanonicalSnapshot I η) : Prop :=
  ∃ P : I.PartialSolution W ℓ η, I.camera W ℓ η P = σ

end FlpszInstance

end

/-! ## Observation 12.2: Reconstructing `H'` and Explicit Camera-Equality Isomorphism -/

namespace FlpszInstance

public theorem rootIdx_spec (I : FlpszInstance) {r : ℕ} (hr : r ∈ I.G.roots) :
    ∃ k : Fin I.G.roots.card,
      I.rootIdx r = some k ∧
      (I.G.roots.sort (· ≤ ·))[k.1]'(by rw [Finset.length_sort]; exact k.2) = r := by
  classical
  have hmem : r ∈ I.G.roots.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hr
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
  have hidx' : idx < I.G.roots.card := by rwa [Finset.length_sort] at hidx
  have hex : ∃ k : Fin I.G.roots.card,
      (I.G.roots.sort (· ≤ ·))[k.1]'(by rw [Finset.length_sort]; exact k.2) = r :=
    ⟨⟨idx, hidx'⟩, heq⟩
  refine ⟨hex.choose, ?_, hex.choose_spec⟩
  unfold rootIdx
  exact dite_eq_left_of_eq_true (eq_true hex)

public theorem rootIdx_inj (I : FlpszInstance) {r₁ r₂ : ℕ} (h1 : r₁ ∈ I.G.roots)
    (h2 : r₂ ∈ I.G.roots) (heq : I.rootIdx r₁ = I.rootIdx r₂) : r₁ = r₂ := by
  obtain ⟨k₁, hk₁, hv₁⟩ := I.rootIdx_spec h1
  obtain ⟨k₂, hk₂, hv₂⟩ := I.rootIdx_spec h2
  rw [hk₁, hk₂] at heq
  injection heq with hkeq
  subst hkeq
  exact hv₁.symm.trans hv₂

/-- Reconstructed finite simple graph `J` of a `CanonicalSnapshot I η`
(`[FLPSZ, Observation 12.2]`): vertices `i ∈ σ.T` live at `i.1`, and
boundary vertices `k : Fin σ.s.1` live at `I.snapBound + k.1`. -/
public noncomputable def snapshotGraph (I : FlpszInstance) {η : ℕ}
    (σ : CanonicalSnapshot I η) : FinSimpleGraph :=
  letI := Classical.decEq ℕ
  let M := I.snapBound
  let tV : Finset ℕ := σ.T.image Fin.val
  let cV : Finset ℕ := (Finset.range σ.s.1).image (fun k => M + k)
  let adjRel : ℕ → ℕ → Prop := fun x y =>
    (∃ (i j : Fin M), x = i.1 ∧ y = j.1 ∧ i ∈ σ.T ∧ j ∈ σ.T ∧ s(i, j) ∈ σ.edges ∧ i ≠ j) ∨
    (∃ (k : Fin σ.s.1) (i : Fin M),
      ((x = M + k.1 ∧ y = i.1) ∨ (y = M + k.1 ∧ x = i.1)) ∧ i ∈ σ.T ∧ σ.f k = Sum.inl i) ∨
    (∃ (k₁ k₂ : Fin σ.s.1),
      ((x = M + k₁.1 ∧ y = M + k₂.1) ∨ (y = M + k₁.1 ∧ x = M + k₂.1)) ∧
      σ.f k₁ = Sum.inr k₂ ∧ k₁ ≠ k₂)
  { verts := tV ∪ cV
    adj :=
      { Adj := adjRel
        symm := ⟨fun x y h => by
          rcases h with ⟨i, j, rfl, rfl, hi, hj, he, hne⟩ |
            ⟨k, i, hxy, hi, hf⟩ | ⟨k₁, k₂, hxy, hf, hne⟩
          · exact Or.inl ⟨j, i, rfl, rfl, hj, hi, by rwa [Sym2.eq_swap], hne.symm⟩
          · exact Or.inr (Or.inl ⟨k, i, hxy.symm, hi, hf⟩)
          · exact Or.inr (Or.inr ⟨k₁, k₂, hxy.symm, hf, hne⟩)⟩
        loopless := ⟨fun x h => by
          rcases h with ⟨i, j, hx, hy, _, _, _, hne⟩ |
            ⟨k, i, ⟨hx, hy⟩ | ⟨hy, hx⟩, _, _⟩ | ⟨k₁, k₂, ⟨hx, hy⟩ | ⟨hy, hx⟩, _, hne⟩
          · exact hne (Fin.ext (hx.symm.trans hy))
          · have := i.2; omega
          · have := i.2; omega
          · exact hne (Fin.ext (by omega))
          · exact hne (Fin.ext (by omega))⟩ }
    adj_verts := fun x y h => by
      have memT : ∀ {i : Fin M}, i ∈ σ.T → i.1 ∈ tV ∪ cV := fun {i} hi =>
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      have memC : ∀ {k : Fin σ.s.1}, M + k.1 ∈ tV ∪ cV := fun {k} =>
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.1, Finset.mem_range.mpr k.2, rfl⟩)
      rcases h with ⟨i, j, rfl, rfl, hi, hj, _, _⟩ |
        ⟨k, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hi, _⟩ |
        ⟨k₁, k₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _, _⟩
      · exact ⟨memT hi, memT hj⟩
      · exact ⟨memC, memT hi⟩
      · exact ⟨memT hi, memC⟩
      · exact ⟨memC, memC⟩
      · exact ⟨memC, memC⟩ }

/-- Helper: characterize `s(i, j) ∈ (I.camera W ℓ η P).edges`. -/
private theorem mem_camera_edges_iff (I : FlpszInstance) {q ℓ η : ℕ}
    {W : Workspace I.D.plane (2 * q)} (P : I.PartialSolution W ℓ η)
    {i j : Fin I.snapBound} (hi : i.1 < P.tList.length) (hj : j.1 < P.tList.length) :
    s(i, j) ∈ (I.camera W ℓ η P).edges ↔
      P.H'.graph.adj.Adj (P.tList[i.1]'hi) (P.tList[j.1]'hj) := by
  classical
  simp only [camera, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, ha, hb, hadj⟩, hsym⟩
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  · intro hadj
    have hne : i ≠ j := by
      intro h; subst h; exact P.H'.graph.adj.loopless.irrefl _ hadj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨(i, j), ⟨hlt, hi, hj, hadj⟩, rfl⟩
    · exact ⟨(j, i), ⟨hgt, hj, hi, hadj.symm⟩, Sym2.eq_swap⟩

/-- Helper: characterize `(I.camera W ℓ η P).f k` when `f k = Sum.inl i`. -/
private theorem camera_f_eq_inl_iff (I : FlpszInstance) {q ℓ η : ℕ}
    {W : Workspace I.D.plane (2 * q)} (P : I.PartialSolution W ℓ η)
    (k : Fin (I.camera W ℓ η P).s.1) (i : Fin I.snapBound) (hi : i.1 < P.tList.length) :
    (I.camera W ℓ η P).f k = Sum.inl i ↔
      P.H'.graph.adj.Adj (P.cList[k.1]'k.2) (P.tList[i.1]'hi) := by
  classical
  set u := P.cList[k.1]'k.2
  have hu : u ∈ P.C_set := P.mem_cList.mp (List.getElem_mem k.2)
  set w := (P.cList_unique_neighbor hu).choose
  have hw_adj : P.H'.graph.adj.Adj u w := (P.cList_unique_neighbor hu).choose_spec.1
  have hw_uniq : ∀ y, P.H'.graph.adj.Adj u y → y = w := (P.cList_unique_neighbor hu).choose_spec.2
  change (if hwT : w ∈ P.T_set then _ else _) = Sum.inl i ↔ _
  constructor
  · intro hf
    by_cases hwT : w ∈ P.T_set
    · rw [dite_eq_left_of_eq_true (eq_true hwT)] at hf
      injection hf with hi_eq
      subst hi_eq
      have hspec := (show ∃ i' : Fin I.snapBound, ∃ h : i'.1 < P.tList.length, P.tList[i'.1]'h = w from by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_tList.mpr hwT)
        exact ⟨⟨idx, lt_of_lt_of_le hidx P.tList_length_le⟩, hidx, heq⟩).choose_spec
      rcases hspec with ⟨_, heqw⟩
      exact heqw.symm ▸ hw_adj
    · rw [dite_eq_right_of_eq_false (eq_false hwT)] at hf
      cases hf
  · intro hadj
    have hweq : P.tList[i.1]'hi = w := hw_uniq _ hadj
    have hwT : w ∈ P.T_set := hweq ▸ P.mem_tList.mp (List.getElem_mem hi)
    rw [dite_eq_left_of_eq_true (eq_true hwT)]
    have hspec := (show ∃ i' : Fin I.snapBound, ∃ h : i'.1 < P.tList.length, P.tList[i'.1]'h = w from by
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_tList.mpr hwT)
      exact ⟨⟨idx, lt_of_lt_of_le hidx P.tList_length_le⟩, hidx, heq⟩).choose_spec
    rcases hspec with ⟨h', heqw⟩
    have hidx_eq : ((show ∃ i' : Fin I.snapBound, ∃ h : i'.1 < P.tList.length, P.tList[i'.1]'h = w from by
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_tList.mpr hwT)
      exact ⟨⟨idx, lt_of_lt_of_le hidx P.tList_length_le⟩, hidx, heq⟩).choose).1 = i.1 :=
      (List.Nodup.getElem_inj_iff P.tList_nodup).mp (heqw.trans hweq.symm)
    exact congrArg Sum.inl (Fin.ext hidx_eq)

/-- Helper: characterize `(I.camera W ℓ η P).f k₁ = Sum.inr k₂`. -/
private theorem camera_f_eq_inr_iff (I : FlpszInstance) {q ℓ η : ℕ}
    {W : Workspace I.D.plane (2 * q)} (P : I.PartialSolution W ℓ η)
    (k₁ k₂ : Fin P.cList.length) :
    (I.camera W ℓ η P).f k₁ = Sum.inr k₂ ↔
      P.H'.graph.adj.Adj (P.cList[k₁.1]'k₁.2) (P.cList[k₂.1]'k₂.2) := by
  classical
  set u := P.cList[k₁.1]'k₁.2
  have hu : u ∈ P.C_set := P.mem_cList.mp (List.getElem_mem k₁.2)
  set w := (P.cList_unique_neighbor hu).choose
  have hw_adj : P.H'.graph.adj.Adj u w := (P.cList_unique_neighbor hu).choose_spec.1
  have hw_uniq : ∀ y, P.H'.graph.adj.Adj u y → y = w := (P.cList_unique_neighbor hu).choose_spec.2
  unfold camera
  dsimp only
  constructor
  · intro hf
    by_cases hwT : w ∈ P.T_set
    · rw [dite_eq_left_of_eq_true (eq_true hwT)] at hf
      cases hf
    · rw [dite_eq_right_of_eq_false (eq_false hwT)] at hf
      injection hf with hk2_eq
      subst hk2_eq
      have hwC : w ∈ P.C_set := by
        have hwV : w ∈ P.H'.graph.verts := (P.H'.graph.adj_verts u w hw_adj).2
        exact Finset.mem_sdiff.mpr ⟨hwV, fun hwH => hwT (Finset.mem_inter.mpr ⟨hwV, hwH⟩)⟩
      have hspec := (show ∃ j : Fin P.cList.length, P.cList[j.1]'j.2 = w from by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_cList.mpr hwC)
        exact ⟨⟨idx, hidx⟩, heq⟩).choose_spec
      exact hspec.symm ▸ hw_adj
  · intro hadj
    have hweq : P.cList[k₂.1]'k₂.2 = w := hw_uniq _ hadj
    have hwC : w ∈ P.C_set := hweq ▸ P.mem_cList.mp (List.getElem_mem k₂.2)
    have hwT : w ∉ P.T_set := fun hT => (Finset.mem_sdiff.mp hwC).2 (Finset.mem_inter.mp hT).2
    rw [dite_eq_right_of_eq_false (eq_false hwT)]
    have hspec := (show ∃ j : Fin P.cList.length, P.cList[j.1]'j.2 = w from by
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_cList.mpr hwC)
      exact ⟨⟨idx, hidx⟩, heq⟩).choose_spec
    have hidx_eq : ((show ∃ j : Fin P.cList.length, P.cList[j.1]'j.2 = w from by
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_cList.mpr hwC)
      exact ⟨⟨idx, hidx⟩, heq⟩).choose).1 = k₂.1 :=
      (List.Nodup.getElem_inj_iff P.cList_nodup).mp (hspec.trans hweq.symm)
    exact congrArg Sum.inr (Fin.ext hidx_eq)

/-- **Observation 12.2** (`[FLPSZ, Observation 12.2]`):
For any `(ℓ, η)`-partial solution `P` with `σ = I.camera W ℓ η P`, the reconstructed graph
`J = I.snapshotGraph σ` is isomorphic to `P.H'.graph` via an explicit bijection `iso` mapping
`i ∈ σ.T` to `P.tList[i]` and `I.snapBound + k` (`k < σ.s`) to `P.cList[k]`. -/
public theorem observation_12_2_iso (I : FlpszInstance) {q ℓ η : ℕ}
    {W : Workspace I.D.plane (2 * q)} (P : I.PartialSolution W ℓ η) :
    let σ := I.camera W ℓ η P
    let J := I.snapshotGraph σ
    ∃ (iso : ℕ → ℕ),
      (∀ (i : Fin I.snapBound) (hi : i.1 < P.tList.length), iso i.1 = P.tList[i.1]'hi) ∧
      (∀ (k : Fin σ.s.1), iso (I.snapBound + k.1) = P.cList[k.1]'k.2) ∧
      (∀ x ∈ J.verts, iso x ∈ P.H'.graph.verts) ∧
      (∀ y ∈ P.H'.graph.verts, ∃ x ∈ J.verts, iso x = y) ∧
      (∀ x₁ ∈ J.verts, ∀ x₂ ∈ J.verts, iso x₁ = iso x₂ → x₁ = x₂) ∧
      (∀ x₁ ∈ J.verts, ∀ x₂ ∈ J.verts, J.adj.Adj x₁ x₂ ↔ P.H'.graph.adj.Adj (iso x₁) (iso x₂)) := by
  classical
  set σ := I.camera W ℓ η P
  set J := I.snapshotGraph σ
  set M := I.snapBound
  let iso : ℕ → ℕ := fun x =>
    if h1 : x < P.tList.length then P.tList[x]'h1
    else if h2 : M ≤ x ∧ x - M < P.cList.length then P.cList[x - M]'h2.2
    else 0
  have hiso_T : ∀ (i : Fin M) (hi : i.1 < P.tList.length), iso i.1 = P.tList[i.1]'hi := fun i hi => by
    simp [iso, hi]
  have hiso_C : ∀ (k : Fin σ.s.1), iso (M + k.1) = P.cList[k.1]'k.2 := fun k => by
    have hlt : ¬ M + k.1 < P.tList.length := by have := P.tList_length_le; omega
    have hge : M ≤ M + k.1 ∧ M + k.1 - M < P.cList.length :=
      ⟨Nat.le_add_right M k.1, by rw [Nat.add_sub_cancel_left]; exact k.2⟩
    dsimp only [iso]
    rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_left_of_eq_true (eq_true hge)]
    simp only [Nat.add_sub_cancel_left]; rfl
  have hmemJ_iff : ∀ x, x ∈ J.verts ↔
      (∃ (i : Fin M) (hi : i.1 < P.tList.length), x = i.1) ∨
      (∃ (k : Fin σ.s.1), x = M + k.1) := by
    intro x
    simp only [J, snapshotGraph, Finset.mem_union, Finset.mem_image, Finset.mem_range, σ, camera,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨⟨k, hk⟩, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨k, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨k.1, k.2, rfl⟩
  have hTC_disj : ∀ (i : ℕ) (hi : i < P.tList.length) (k : ℕ) (hk : k < P.cList.length),
      P.tList[i]'hi ≠ P.cList[k]'hk := by
    intro i hi k hk heq
    have h1 : P.tList[i]'hi ∈ P.T_set := P.mem_tList.mp (List.getElem_mem hi)
    have h2 : P.cList[k]'hk ∈ P.C_set := P.mem_cList.mp (List.getElem_mem hk)
    rw [heq] at h1
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  refine ⟨iso, hiso_T, hiso_C, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (hmemJ_iff x).mp hx with ⟨i, hi, rfl⟩ | ⟨k, rfl⟩
    · rw [hiso_T i hi]; exact (Finset.mem_inter.mp (P.mem_tList.mp (List.getElem_mem hi))).1
    · rw [hiso_C k]; exact (Finset.mem_sdiff.mp (P.mem_cList.mp (List.getElem_mem k.2))).1
  · intro y hy
    by_cases hyH : y ∈ P.H.graph.verts
    · have hyT : y ∈ P.T_set := Finset.mem_inter.mpr ⟨hy, hyH⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (P.mem_tList.mpr hyT)
      refine ⟨idx, (hmemJ_iff idx).mpr (Or.inl ⟨⟨idx, lt_of_lt_of_le hidx P.tList_length_le⟩, hidx, rfl⟩),
        hiso_T ⟨idx, lt_of_lt_of_le hidx P.tList_length_le⟩ hidx⟩
    · have hyC : y ∈ P.C_set := Finset.mem_sdiff.mpr ⟨hy, hyH⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (P.mem_cList.mpr hyC)
      exact ⟨M + idx, (hmemJ_iff (M + idx)).mpr (Or.inr ⟨⟨idx, hidx⟩, rfl⟩), hiso_C ⟨idx, hidx⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases (hmemJ_iff x₁).mp hx₁ with ⟨i₁, hi₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
      rcases (hmemJ_iff x₂).mp hx₂ with ⟨i₂, hi₂, rfl⟩ | ⟨k₂, rfl⟩
    · rw [hiso_T i₁ hi₁, hiso_T i₂ hi₂] at heq
      exact (List.Nodup.getElem_inj_iff P.tList_nodup).mp heq
    · rw [hiso_T i₁ hi₁, hiso_C k₂] at heq
      exact absurd heq (hTC_disj i₁.1 hi₁ k₂.1 k₂.2)
    · rw [hiso_C k₁, hiso_T i₂ hi₂] at heq
      exact absurd heq.symm (hTC_disj i₂.1 hi₂ k₁.1 k₁.2)
    · rw [hiso_C k₁, hiso_C k₂] at heq
      have := (List.Nodup.getElem_inj_iff P.cList_nodup).mp heq
      omega
  · intro x₁ hx₁ x₂ hx₂
    have memT_iff : ∀ i : Fin M, i ∈ σ.T ↔ i.1 < P.tList.length := fun i => by
      simp [σ, camera]
    rcases (hmemJ_iff x₁).mp hx₁ with ⟨i₁, hi₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
      rcases (hmemJ_iff x₂).mp hx₂ with ⟨i₂, hi₂, rfl⟩ | ⟨k₂, rfl⟩
    · rw [hiso_T i₁ hi₁, hiso_T i₂ hi₂]
      constructor
      · rintro (⟨a, b, ha, hb, _, _, he, _⟩ | ⟨k, i, ⟨h1, _⟩ | ⟨_, h1⟩, _, _⟩ | ⟨a, b, ⟨h1, _⟩ | ⟨_, h1⟩, _, _⟩)
        · have ha' : a = i₁ := Fin.ext ha.symm; have hb' : b = i₂ := Fin.ext hb.symm
          subst ha'; subst hb'
          exact (I.mem_camera_edges_iff P hi₁ hi₂).mp he
        · have := i₁.2; omega
        · have := i₂.2; omega
        · have := i₁.2; omega
        · have := i₂.2; omega
      · intro hadj
        exact Or.inl ⟨i₁, i₂, rfl, rfl, (memT_iff i₁).mpr hi₁, (memT_iff i₂).mpr hi₂,
          (I.mem_camera_edges_iff P hi₁ hi₂).mpr hadj,
          fun h => by subst h; exact P.H'.graph.adj.loopless.irrefl _ hadj⟩
    · rw [hiso_T i₁ hi₁, hiso_C k₂]
      constructor
      · rintro (⟨_, b, _, hb, _, _, _, _⟩ | ⟨k, i, ⟨h1, _⟩ | ⟨h1, h2⟩, _, hf⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h1⟩, _, _⟩)
        · have := b.2; omega
        · have := i₁.2; omega
        · have hk : k = k₂ := Fin.ext (by omega)
          have hi : i = i₁ := Fin.ext h2.symm
          rw [hk, hi] at hf
          exact ((I.camera_f_eq_inl_iff P k₂ i₁ hi₁).mp hf).symm
        · have := i₁.2; omega
        · have := i₁.2; omega
      · intro hadj
        exact Or.inr (Or.inl ⟨k₂, i₁, Or.inr ⟨rfl, rfl⟩, (memT_iff i₁).mpr hi₁,
          (I.camera_f_eq_inl_iff P k₂ i₁ hi₁).mpr hadj.symm⟩)
    · rw [hiso_C k₁, hiso_T i₂ hi₂]
      constructor
      · rintro (⟨a, _, ha, _, _, _, _, _⟩ | ⟨k, i, ⟨h1, h2⟩ | ⟨_, h2⟩, _, hf⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨h2, _⟩, _, _⟩)
        · have := a.2; omega
        · have hk : k = k₁ := Fin.ext (by omega)
          have hi : i = i₂ := Fin.ext h2.symm
          rw [hk, hi] at hf
          exact (I.camera_f_eq_inl_iff P k₁ i₂ hi₂).mp hf
        · have := i₂.2; omega
        · have := i₂.2; omega
        · have := i₂.2; omega
      · intro hadj
        exact Or.inr (Or.inl ⟨k₁, i₂, Or.inl ⟨rfl, rfl⟩, (memT_iff i₂).mpr hi₂,
          (I.camera_f_eq_inl_iff P k₁ i₂ hi₂).mpr hadj⟩)
    · rw [hiso_C k₁, hiso_C k₂]
      constructor
      · rintro (⟨a, _, ha, _, _, _, _, _⟩ | ⟨_, i, ⟨_, h2⟩ | ⟨h2, _⟩, _, _⟩ | ⟨a, b, ⟨h1, h2⟩ | ⟨h1, h2⟩, hf, _⟩)
        · have := a.2; omega
        · have := i.2; omega
        · have := i.2; omega
        · have ha : a = k₁ := Fin.ext (by omega)
          have hb : b = k₂ := Fin.ext (by omega)
          rw [ha, hb] at hf
          exact (I.camera_f_eq_inr_iff P k₁ k₂).mp hf
        · have ha : a = k₂ := Fin.ext (by omega)
          have hb : b = k₁ := Fin.ext (by omega)
          rw [ha, hb] at hf
          exact ((I.camera_f_eq_inr_iff P k₂ k₁).mp hf).symm
      · intro hadj
        have hne : k₁ ≠ k₂ := fun h => by subst h; exact P.H'.graph.adj.loopless.irrefl _ hadj
        exact Or.inr (Or.inr ⟨k₁, k₂, Or.inl ⟨rfl, rfl⟩, (I.camera_f_eq_inr_iff P k₁ k₂).mpr hadj, hne⟩)

/-- Explicit root-, label-, `out`-, `frameLt`-, and adjacency-preserving isomorphism between any
two partial solutions `P₁` (at `ℓ₁`) and `P₂` (at `ℓ₂`) whose cameras coincide. Powers both
Observation 13.2 and Lemma 13.4. -/
public theorem camera_eq_iso (I : FlpszInstance) {q ℓ₁ ℓ₂ η : ℕ}
    {W : Workspace I.D.plane (2 * q)}
    (P₁ : I.PartialSolution W ℓ₁ η) (P₂ : I.PartialSolution W ℓ₂ η)
    (hcam : I.camera W ℓ₁ η P₁ = I.camera W ℓ₂ η P₂) :
    P₁.tList.length = P₂.tList.length ∧
    P₁.cList.length = P₂.cList.length ∧
    ∃ (τ τ_inv : ℕ → ℕ),
      (∀ (i : ℕ) (h1 : i < P₁.tList.length) (h2 : i < P₂.tList.length),
        τ (P₁.tList[i]'h1) = P₂.tList[i]'h2 ∧ τ_inv (P₂.tList[i]'h2) = P₁.tList[i]'h1) ∧
      (∀ (k : ℕ) (h1 : k < P₁.cList.length) (h2 : k < P₂.cList.length),
        τ (P₁.cList[k]'h1) = P₂.cList[k]'h2 ∧ τ_inv (P₂.cList[k]'h2) = P₁.cList[k]'h1) ∧
      (∀ v ∈ P₁.H'.graph.verts, τ v ∈ P₂.H'.graph.verts ∧ τ_inv (τ v) = v) ∧
      (∀ v ∈ P₂.H'.graph.verts, τ_inv v ∈ P₁.H'.graph.verts ∧ τ (τ_inv v) = v) ∧
      (∀ v ∈ P₁.T_set, τ v ∈ P₂.T_set) ∧
      (∀ v ∈ P₁.C_set, τ v ∈ P₂.C_set) ∧
      (∀ u ∈ P₁.H'.graph.verts, ∀ v ∈ P₁.H'.graph.verts,
        P₁.H'.graph.adj.Adj u v ↔ P₂.H'.graph.adj.Adj (τ u) (τ v)) ∧
      (∀ v ∈ P₁.T_set, (v ∈ P₁.H'.roots ↔ τ v ∈ P₂.H'.roots) ∧
        (v ∈ P₁.H'.roots → P₁.M_phys.phi v = P₂.M_phys.phi (τ v) ∧
          P₁.H'.label v = P₂.H'.label (τ v))) ∧
      (∀ v ∈ P₁.T_set \ P₁.H'.roots, ∀ a ∈ I.A, a ∈ P₁.out v ↔ a ∈ P₂.out (τ v)) := by
  classical
  have hT_eq : (I.camera W ℓ₁ η P₁).T = (I.camera W ℓ₂ η P₂).T := congrArg CanonicalSnapshot.T hcam
  have hT'_eq : (I.camera W ℓ₁ η P₁).T' = (I.camera W ℓ₂ η P₂).T' := congrArg CanonicalSnapshot.T' hcam
  have hrho_eq : (I.camera W ℓ₁ η P₁).rho = (I.camera W ℓ₂ η P₂).rho := congrArg CanonicalSnapshot.rho hcam
  have hout_eq : (I.camera W ℓ₁ η P₁).out = (I.camera W ℓ₂ η P₂).out := congrArg CanonicalSnapshot.out hcam
  have hs_eq : (I.camera W ℓ₁ η P₁).s = (I.camera W ℓ₂ η P₂).s := congrArg CanonicalSnapshot.s hcam
  have htlen : P₁.tList.length = P₂.tList.length := by
    have hcard := congrArg Finset.card hT_eq
    have h1 : ((I.camera W ℓ₁ η P₁).T).card = P₁.tList.length := by
      have heq : (I.camera W ℓ₁ η P₁).T = (Finset.range P₁.tList.length).attach.image
          (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) P₁.tList_length_le⟩) := by
        ext i; simp only [camera, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨i.1, h, Fin.ext rfl⟩, fun ⟨a, ha, he⟩ => by cases he; exact ha⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have h2 : ((I.camera W ℓ₂ η P₂).T).card = P₂.tList.length := by
      have heq : (I.camera W ℓ₂ η P₂).T = (Finset.range P₂.tList.length).attach.image
          (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) P₂.tList_length_le⟩) := by
        ext i; simp only [camera, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨i.1, h, Fin.ext rfl⟩, fun ⟨a, ha, he⟩ => by cases he; exact ha⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    omega
  have hclen : P₁.cList.length = P₂.cList.length := congrArg Fin.val hs_eq
  obtain ⟨iso₁, h1T, h1C, h1V, h1Surj, h1Inj, h1Adj⟩ := I.observation_12_2_iso P₁
  obtain ⟨iso₂, h2T, h2C, h2V, h2Surj, h2Inj, h2Adj⟩ := I.observation_12_2_iso P₂
  have hJ_eq : I.snapshotGraph (I.camera W ℓ₁ η P₁) = I.snapshotGraph (I.camera W ℓ₂ η P₂) :=
    congrArg I.snapshotGraph hcam
  let J₁ := I.snapshotGraph (I.camera W ℓ₁ η P₁)
  let J₂ := I.snapshotGraph (I.camera W ℓ₂ η P₂)
  have hJ_verts : J₁.verts = J₂.verts := congrArg FinSimpleGraph.verts hJ_eq
  let inv₁ : ℕ → ℕ := fun v => if h : ∃ x ∈ J₁.verts, iso₁ x = v then h.choose else 0
  let inv₂ : ℕ → ℕ := fun v => if h : ∃ x ∈ J₂.verts, iso₂ x = v then h.choose else 0
  let τ : ℕ → ℕ := fun v => iso₂ (inv₁ v)
  let τ_inv : ℕ → ℕ := fun v => iso₁ (inv₂ v)
  have hinv1_spec : ∀ v ∈ P₁.H'.graph.verts, inv₁ v ∈ J₁.verts ∧ iso₁ (inv₁ v) = v := fun v hv => by
    have hex := h1Surj v hv
    dsimp only [inv₁]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
  have hinv2_spec : ∀ v ∈ P₂.H'.graph.verts, inv₂ v ∈ J₂.verts ∧ iso₂ (inv₂ v) = v := fun v hv => by
    have hex := h2Surj v hv
    dsimp only [inv₂]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
  have hinv1_iso : ∀ x ∈ J₁.verts, inv₁ (iso₁ x) = x := fun x hx => by
    have hsp := hinv1_spec (iso₁ x) (h1V x hx)
    exact h1Inj _ hsp.1 x hx hsp.2
  have hinv2_iso : ∀ x ∈ J₂.verts, inv₂ (iso₂ x) = x := fun x hx => by
    have hsp := hinv2_spec (iso₂ x) (h2V x hx)
    exact h2Inj _ hsp.1 x hx hsp.2
  have hmemJ1_T : ∀ (i : Fin I.snapBound), i.1 < P₁.tList.length → i.1 ∈ J₁.verts := fun i hi => by
    simp only [J₁, snapshotGraph, Finset.mem_union, Finset.mem_image, camera, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inl ⟨i, hi, rfl⟩
  have hmemJ1_C : ∀ (k : Fin (I.camera W ℓ₁ η P₁).s.1), I.snapBound + k.1 ∈ J₁.verts := fun k => by
    simp only [J₁, snapshotGraph, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨k.1, k.2, rfl⟩
  have hmemJ2_T : ∀ (i : Fin I.snapBound), i.1 < P₂.tList.length → i.1 ∈ J₂.verts := fun i hi => by
    simp only [J₂, snapshotGraph, Finset.mem_union, Finset.mem_image, camera, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inl ⟨i, hi, rfl⟩
  have hmemJ2_C : ∀ (k : Fin (I.camera W ℓ₂ η P₂).s.1), I.snapBound + k.1 ∈ J₂.verts := fun k => by
    simp only [J₂, snapshotGraph, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨k.1, k.2, rfl⟩
  have hτ_tList : ∀ (i : ℕ) (h1 : i < P₁.tList.length) (h2 : i < P₂.tList.length),
      τ (P₁.tList[i]'h1) = P₂.tList[i]'h2 ∧ τ_inv (P₂.tList[i]'h2) = P₁.tList[i]'h1 := by
    intro i h1 h2
    let iF : Fin I.snapBound := ⟨i, lt_of_lt_of_le h1 P₁.tList_length_le⟩
    constructor
    · dsimp only [τ]
      rw [← h1T iF h1, hinv1_iso iF.1 (hmemJ1_T iF h1), h2T iF h2]
    · dsimp only [τ_inv]
      rw [← h2T iF h2, hinv2_iso iF.1 (hmemJ2_T iF h2), h1T iF h1]
  have hτ_cList : ∀ (k : ℕ) (h1 : k < P₁.cList.length) (h2 : k < P₂.cList.length),
      τ (P₁.cList[k]'h1) = P₂.cList[k]'h2 ∧ τ_inv (P₂.cList[k]'h2) = P₁.cList[k]'h1 := by
    intro k h1 h2
    let k1 : Fin (I.camera W ℓ₁ η P₁).s.1 := ⟨k, h1⟩
    let k2 : Fin (I.camera W ℓ₂ η P₂).s.1 := ⟨k, h2⟩
    constructor
    · change iso₂ (inv₁ (P₁.cList[k1.1]'k1.2)) = P₂.cList[k2.1]'k2.2
      rw [← h1C k1, hinv1_iso (I.snapBound + k1.1) (hmemJ1_C k1)]
      exact h2C k2
    · change iso₁ (inv₂ (P₂.cList[k2.1]'k2.2)) = P₁.cList[k1.1]'k1.2
      rw [← h2C k2, hinv2_iso (I.snapBound + k2.1) (hmemJ2_C k2)]
      exact h1C k1
  refine ⟨htlen, hclen, τ, τ_inv, hτ_tList, hτ_cList, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hinv1_in, hinv1_eq⟩ := hinv1_spec v hv
    have hinv1_in2 : inv₁ v ∈ J₂.verts := hJ_verts ▸ hinv1_in
    refine ⟨h2V _ hinv1_in2, ?_⟩
    dsimp only [τ_inv, τ]
    rw [hinv2_iso _ hinv1_in2, hinv1_eq]
  · intro v hv
    obtain ⟨hinv2_in, hinv2_eq⟩ := hinv2_spec v hv
    have hinv2_in1 : inv₂ v ∈ J₁.verts := hJ_verts.symm ▸ hinv2_in
    refine ⟨h1V _ hinv2_in1, ?_⟩
    dsimp only [τ, τ_inv]
    rw [hinv1_iso _ hinv2_in1, hinv2_eq]
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (P₁.mem_tList.mpr hv)
    rw [(hτ_tList i hi (htlen ▸ hi)).1]
    exact P₂.mem_tList.mp (List.getElem_mem _)
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (P₁.mem_cList.mpr hv)
    rw [(hτ_cList k hk (hclen ▸ hk)).1]
    exact P₂.mem_cList.mp (List.getElem_mem _)
  · intro u hu v hv
    obtain ⟨hu1, hu1e⟩ := hinv1_spec u hu
    obtain ⟨hv1, hv1e⟩ := hinv1_spec v hv
    have hu2 : inv₁ u ∈ J₂.verts := hJ_verts ▸ hu1
    have hv2 : inv₁ v ∈ J₂.verts := hJ_verts ▸ hv1
    have h1 := h1Adj _ hu1 _ hv1
    have h2 := h2Adj _ hu2 _ hv2
    rw [hu1e, hv1e] at h1
    have hJadj : J₁.adj.Adj (inv₁ u) (inv₁ v) ↔ J₂.adj.Adj (inv₁ u) (inv₁ v) := by
      rw [show J₁ = J₂ from hJ_eq]
    exact h1.symm.trans (hJadj.trans h2)
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (P₁.mem_tList.mpr hv)
    have hi2 : i < P₂.tList.length := htlen ▸ hi
    rw [(hτ_tList i hi hi2).1]
    let iF : Fin I.snapBound := ⟨i, lt_of_lt_of_le hi P₁.tList_length_le⟩
    have hmemT' : iF ∈ (I.camera W ℓ₁ η P₁).T' ↔ iF ∈ (I.camera W ℓ₂ η P₂).T' := by rw [hT'_eq]
    have hr_iff : P₁.tList[i]'hi ∈ P₁.H'.roots ↔ P₂.tList[i]'hi2 ∈ P₂.H'.roots := by
      simp only [camera, Finset.mem_filter, Finset.mem_univ, true_and, iF] at hmemT'
      exact ⟨fun h => (hmemT'.mp ⟨hi, h⟩).2, fun h => (hmemT'.mpr ⟨hi2, h⟩).2⟩
    refine ⟨hr_iff, fun hr1 => ?_⟩
    have hr2 : P₂.tList[i]'hi2 ∈ P₂.H'.roots := hr_iff.mp hr1
    have hrho_i := congrFun hrho_eq iF
    simp only [camera, iF, hi, hi2, ↓reduceDIte, hr1, hr2, ↓reduceIte] at hrho_i
    have hp1 := P₁.M_phys.phi_roots _ hr1
    have hp2 := P₂.M_phys.phi_roots _ hr2
    have hphi_eq : P₁.M_phys.phi (P₁.tList[i]'hi) = P₂.M_phys.phi (P₂.tList[i]'hi2) :=
      I.rootIdx_inj (Finset.mem_inter.mp hp1.1).1 (Finset.mem_inter.mp hp2.1).1 hrho_i
    exact ⟨hphi_eq, by rw [hp1.2, hp2.2, hphi_eq]; rfl⟩
  · intro v hv a ha
    rcases Finset.mem_sdiff.mp hv with ⟨hvT, hvNotR⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (P₁.mem_tList.mpr hvT)
    have hi2 : i < P₂.tList.length := htlen ▸ hi
    rw [(hτ_tList i hi hi2).1]
    let iF : Fin I.snapBound := ⟨i, lt_of_lt_of_le hi P₁.tList_length_le⟩
    have hmemT' : iF ∈ (I.camera W ℓ₁ η P₁).T' ↔ iF ∈ (I.camera W ℓ₂ η P₂).T' := by rw [hT'_eq]
    have hvNotR2 : P₂.tList[i]'hi2 ∉ P₂.H'.roots := by
      simp only [camera, Finset.mem_filter, Finset.mem_univ, true_and, iF] at hmemT'
      intro h2; exact hvNotR (hmemT'.mpr ⟨hi2, h2⟩).2
    have hout_i := congrFun hout_eq iF
    have hmem_out : (⟨a, ha⟩ : {x : ℕ // x ∈ I.A}) ∈ (I.camera W ℓ₁ η P₁).out iF ↔
        (⟨a, ha⟩ : {x : ℕ // x ∈ I.A}) ∈ (I.camera W ℓ₂ η P₂).out iF := by rw [hout_i]
    simpa only [camera, iF, hi, hi2, ↓reduceDIte, hvNotR, hvNotR2, ↓reduceIte,
      Finset.mem_filter, Finset.mem_univ, true_and] using hmem_out

end FlpszInstance

end MinorDecomp
