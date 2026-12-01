module

public import MinorDecomp.Folio.EulerMinor
public import MinorDecomp.Grid.ApexGrid
public import MinorDecomp.Planar.Statement
public import MinorDecomp.Statement.Surface
import MinorDecomp.Planar.Main
import MinorDecomp.Rim.GridBag
import MinorDecomp.Maps.KeepSurface
import Mathlib.Computability.Primrec.Basic

/-!
# The apex-grid exclusion step of Lemma 14.1 (Dominated almost-embedding exclusion)

This file proves the apex-grid exclusion bound for apex-free almost embeddings used in the
formalization of the rooted-minor subroutine of Section 14 (Lemma 14.1, which the paper obtains
from `[KPS, Theorem 3.8]`).

## Main definitions and theorems
* `apexGridExclN g v := max 4 (13 * (v + 1 + 6 * g) + 1)`.
* `apexGridExclSide g v w := w * (planarForcingBound (apexGridExclN g v) + 1) + 1`, with
  `computable_apexGridExclSide`.
* `apexGridExclusion_simple`: exclusion of an `apexGrid (apexGridExclSide g v w)` minor model in any
  `(J : SimpleGraph ℕ, V : Finset ℕ)` admitting an apex-free `AlmostEmbedding` within `(g, v, w)`
  (matches `KTWTheorem163Statement` directly on `deleteSimpleVerts (D.torso J t) A`).
-/

namespace MinorDecomp

/-! ## Section 1: Explicit computable bound for the apex-grid exclusion step of Lemma 14.1 -/

@[expose] public section

/-- Order `n = max{4, 13(v + 1 + 6g) + 1}` of the planar triangulation `T_n` used in the apex-grid
exclusion step of Lemma 14.1 (Section 14). -/
def apexGridExclN (g v : ℕ) : ℕ :=
  max 4 (13 * (v + 1 + 6 * g) + 1)

/-- Side length `b = w (b_pl(n) + 1) + 1` of the excluded apex grid in the apex-grid exclusion step
of Lemma 14.1 (Section 14). -/
def apexGridExclSide (g v w : ℕ) : ℕ :=
  w * (planarForcingBound (apexGridExclN g v) + 1) + 1

end

public theorem computable_apexGridExclSide :
    Computable (fun x : ℕ × ℕ × ℕ => apexGridExclSide x.1 x.2.1 x.2.2) := by
  have h1 : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have h2 : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have h3 : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have hadd {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x + g x) := Primrec.nat_add.to_comp.comp hf hg
  have hsub {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x - g x) := Primrec.nat_sub.to_comp.comp hf hg
  have hmul {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x * g x) := Primrec.nat_mul.to_comp.comp hf hg
  have hmax {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => max (f x) (g x)) := by
    have heq : (fun x => max (f x) (g x)) = fun x => f x + (g x - f x) := by
      funext x; omega
    rw [heq]; exact hadd hf (hsub hg hf)
  have hN : Computable (fun x : ℕ × ℕ × ℕ => apexGridExclN x.1 x.2.1) :=
    hmax (Computable.const 4)
      (hadd (hmul (Computable.const 13)
        (hadd (hadd h2 (Computable.const 1)) (hmul (Computable.const 6) h1)))
        (Computable.const 1))
  exact hadd (hmul h3 (hadd (computable_planarForcingBound.comp hN) (Computable.const 1)))
    (Computable.const 1)

/-! ## Section 2: Inserting vortex wheels into faces of a closed map -/

/-- `Map.addEdge` never merges distinct old faces: if two old flags are in the same face of
`M.addEdge x y`, they were already in the same face of `M`. -/
private lemma sameFace_of_sameFace_addEdge_old {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u v : Fin M.F}
    (h : (M.addEdge x y).SameFace (M.oldFlag u) (M.oldFlag v)) : M.SameFace u v := by
  let cls : Fin (M.addEdge x y).F → Quot M.fStep := fun z =>
    if hz : z.1 < M.F then Quot.mk M.fStep ⟨z.1, hz⟩ else Quot.mk M.fStep x
  have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = Quot.mk M.fStep w := fun w => by
    simp [cls, Map.oldFlag, w.2]
  have hcls_new0 : cls M.newFlag0 = Quot.mk M.fStep x := by simp [cls, Map.newFlag0]
  have hcls_new1 : cls M.newFlag1 = Quot.mk M.fStep x := by simp [cls, Map.newFlag1]
  have hcls_new2 : cls M.newFlag2 = Quot.mk M.fStep x := by simp [cls, Map.newFlag2]
  have hcls_new3 : cls M.newFlag3 = Quot.mk M.fStep x := by simp [cls, Map.newFlag3]
  have hsfxy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
  have hinv : ∀ a b : Fin (M.addEdge x y).F, (M.addEdge x y).fStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag w) = cls (M.extT0 (M.oldFlag w))
        rw [Map.extT0_old, hcls_old, hcls_old]; exact M.sameFace_t0 w
      · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [Map.extT0_new0, hcls_new0, hcls_new1]
      · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [Map.extT0_new1, hcls_new1, hcls_new0]
      · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [Map.extT0_new2, hcls_new2, hcls_new3]
      · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [Map.extT0_new3, hcls_new3, hcls_new2]
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : w = x
        · subst h1
          have ht1 : (M.addEdge w y).t1 (M.oldFlag w) = M.newFlag0 := by simp [Map.addEdge, Map.oldFlag]
          rw [ht1, hcls_old, hcls_new0]
        · by_cases h2 : w = M.t1 x
          · subst h2
            have ht1 : (M.addEdge x y).t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by
              simp [Map.addEdge, Map.oldFlag, hM.t1_ne x]
            rw [ht1, hcls_old, hcls_new2]; exact (M.sameFace_t1 x).symm
          · by_cases h3 : w = y
            · subst h3
              have hne2 : w ≠ M.t1 x := fun heq => hM.not_sameFaceOrbit_t1 x (heq ▸ hxy)
              have ht1 : (M.addEdge x w).t1 (M.oldFlag w) = M.newFlag3 := by
                simp [Map.addEdge, Map.oldFlag, h1, h2]
              rw [ht1, hcls_old, hcls_new3]; exact hsfxy.symm
            · by_cases h4 : w = M.t1 y
              · subst h4
                have ht1 : (M.addEdge x y).t1 (M.oldFlag (M.t1 y)) = M.newFlag1 := by
                  simp [Map.addEdge, Map.oldFlag, h1, h2, h3]
                rw [ht1, hcls_old, hcls_new1]; exact (hsfxy.trans (M.sameFace_t1 y)).symm
              · have ht1 : (M.addEdge x y).t1 (M.oldFlag w) = M.oldFlag (M.t1 w) := by
                  simp [Map.addEdge, Map.oldFlag, h1, h2, h3, h4]
                rw [ht1, hcls_old, hcls_old]; exact M.sameFace_t1 w
      · rw [Map.addEdge_t1_new0, hcls_new0, hcls_old]
      · rw [Map.addEdge_t1_new1, hcls_new1, hcls_old]; exact hsfxy.trans (M.sameFace_t1 y)
      · rw [Map.addEdge_t1_new2, hcls_new2, hcls_old]; exact M.sameFace_t1 x
      · rw [Map.addEdge_t1_new3, hcls_new3, hcls_old]; exact hsfxy
  have heq := eqvGen_cls_eq cls hinv (Map.sameFace_iff_eqvGen.mp h)
  rwa [hcls_old, hcls_old] at heq

/-- `Map.addLeaf` creates a new vertex `M.newFlag1` distinct from all old vertices. -/
private lemma addLeaf_not_sameVertex_new1' {M : Map} (hM : M.IsClosed) (x u : Fin M.F) :
    ¬ (M.addLeaf x).SameVertex (M.oldFlag u) M.newFlag1 := by
  intro h
  let cls : Fin (M.addLeaf x).F → Bool := fun z => decide (z.1 = M.F + 1 ∨ z.1 = M.F + 3)
  have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = false := fun w => by
    simp only [cls, Map.oldFlag, decide_eq_false_iff_not]; omega
  have hcls_new0 : cls M.newFlag0 = false := by
    simp only [cls, Map.newFlag0, decide_eq_false_iff_not]; omega
  have hcls_new2 : cls M.newFlag2 = false := by
    simp only [cls, Map.newFlag2, decide_eq_false_iff_not]; omega
  have hcls_new1 : cls M.newFlag1 = true := by simp [cls, Map.newFlag1]
  have hcls_new3 : cls M.newFlag3 = true := by simp [cls, Map.newFlag3]
  have hinv : ∀ a b : Fin (M.addLeaf x).F, (M.addLeaf x).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : w = x
        · subst h1
          have ht1 : (M.addLeaf w).t1 (M.oldFlag w) = M.newFlag0 := by simp [Map.addLeaf, Map.oldFlag]
          rw [ht1, hcls_old, hcls_new0]
        · by_cases h2 : w = M.t1 x
          · subst h2
            have ht1 : (M.addLeaf x).t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by
              simp [Map.addLeaf, Map.oldFlag, hM.t1_ne x]
            rw [ht1, hcls_old, hcls_new2]
          · have ht1 : (M.addLeaf x).t1 (M.oldFlag w) = M.oldFlag (M.t1 w) := by
              simp [Map.addLeaf, Map.oldFlag, h1, h2]
            rw [ht1, hcls_old, hcls_old]
      · have ht1 : (M.addLeaf x).t1 M.newFlag0 = M.oldFlag x := by simp [Map.addLeaf, Map.newFlag0]
        rw [ht1, hcls_new0, hcls_old]
      · have ht1 : (M.addLeaf x).t1 M.newFlag1 = M.newFlag3 := by simp [Map.addLeaf, Map.newFlag1]
        rw [ht1, hcls_new1, hcls_new3]
      · have ht1 : (M.addLeaf x).t1 M.newFlag2 = M.oldFlag (M.t1 x) := by simp [Map.addLeaf, Map.newFlag2]
        rw [ht1, hcls_new2, hcls_old]
      · have ht1 : (M.addLeaf x).t1 M.newFlag3 = M.newFlag1 := by simp [Map.addLeaf, Map.newFlag3]
        rw [ht1, hcls_new3, hcls_new1]
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
        rw [Map.extT2_old, hcls_old, hcls_old]
      · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [Map.extT2_new0, hcls_new0, hcls_new2]
      · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [Map.extT2_new1, hcls_new1, hcls_new3]
      · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [Map.extT2_new2, hcls_new2, hcls_new0]
      · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [Map.extT2_new3, hcls_new3, hcls_new1]
  have heq := eqvGen_cls_eq cls hinv (Map.sameVertex_iff_eqvGen.mp h)
  rw [hcls_old, hcls_new1] at heq
  exact Bool.false_ne_true heq

/-- `Map.addLeaf` step orbit along the face of `x`. -/
private lemma addLeaf_faceStep_prefix' {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    (∀ j ≤ M.faceLength x - 1, (M.addLeaf x).faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x)) ∧
    (M.addLeaf x).faceStep^[M.faceLength x] (M.oldFlag x) = M.newFlag2 ∧
    (M.addLeaf x).faceStep^[M.faceLength x + 1] (M.oldFlag x) = M.newFlag1 ∧
    (M.addLeaf x).faceStep^[M.faceLength x + 2] (M.oldFlag x) = M.oldFlag x := by
  let L := M.faceLength x
  have hLpos : 0 < L := hM.faceLength_pos x
  have hpref : ∀ j ≤ L - 1, (M.addLeaf x).faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      change (M.addLeaf x).t1 (M.extT0 (M.oldFlag (M.faceStep^[j] x))) = M.oldFlag (M.faceStep^[j + 1] x)
      rw [Map.extT0_old]
      have hne1 : M.t0 (M.faceStep^[j] x) ≠ x := by
        intro h; exact hM.not_sameFaceOrbit_t0 x ⟨j, hM.t0_injective (by rw [h, hM.t0_t0])⟩
      have hne2 : M.t0 (M.faceStep^[j] x) ≠ M.t1 x := by
        intro h
        have h1 : M.faceStep^[j + 1] x = x := by
          rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hM.t1_t1]
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < L) hLpos).mp h1
        omega
      simp [Map.addLeaf, Map.oldFlag, (M.t0 (M.faceStep^[j] x)).2, hne1, hne2, Function.iterate_succ_apply', Map.faceStep]
  have hL0 : (M.addLeaf x).faceStep^[L] (M.oldFlag x) = M.newFlag2 := by
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL1]
    rw [Function.iterate_succ_apply', hpref (L - 1) le_rfl]
    change (M.addLeaf x).t1 (M.extT0 (M.oldFlag (M.faceStep^[L - 1] x))) = M.newFlag2
    rw [Map.extT0_old]
    have ht0 : M.t0 (M.faceStep^[L - 1] x) = M.t1 x := by
      have hper : M.faceStep^[L - 1 + 1] x = x := by rw [← hL1]; exact M.faceStep_iterate_faceLength x
      rw [Function.iterate_succ_apply'] at hper
      exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
    rw [ht0]; simp [Map.addLeaf, Map.oldFlag, (M.t1 x).2, hM.t1_ne x]
  have hL1 : (M.addLeaf x).faceStep^[L + 1] (M.oldFlag x) = M.newFlag1 := by
    rw [Function.iterate_succ_apply', hL0]
    change (M.addLeaf x).t1 (M.extT0 M.newFlag2) = M.newFlag1
    rw [Map.extT0_new2]; simp [Map.addLeaf, Map.newFlag3]
  have hL2 : (M.addLeaf x).faceStep^[L + 2] (M.oldFlag x) = M.oldFlag x := by
    rw [Function.iterate_succ_apply', hL1]
    change (M.addLeaf x).t1 (M.extT0 M.newFlag1) = M.oldFlag x
    rw [Map.extT0_new1]; simp [Map.addLeaf, Map.newFlag0]
  exact ⟨hpref, hL0, hL1, hL2⟩

/-- One step of adding a spoke `(a₁, hub)` followed by a rim edge `(a₀, a₁)` inside a face
`(a₀, …, a₁, …, u_hub)` where `u_hub` is at position `L - 1` (`0 < p₁ < L - 1`).
Returns an opaque closed map `M''` preserving Euler characteristic, old vertices/edges,
untouched faces, and the remaining face `(a₁, …, u_hub')` with `u_hub'` still at position `L' - 1`. -/
private theorem vortexWheel_step {M : Map} (hM : M.IsClosed) (a0 : Fin M.F)
    (p1 : ℕ) (hp1_pos : 0 < p1) (hp1_lt : p1 < M.faceLength a0 - 1) :
    let L := M.faceLength a0
    let a1 := M.faceStep^[p1] a0
    let uhub := M.faceStep^[L - 1] a0
    ∃ (M'' : Map) (emb : Fin M.F → Fin M''.F) (spoke rim uhub' : Fin M''.F),
      M''.IsClosed ∧ M''.eulerChar = M.eulerChar ∧
      (∀ u v, M''.SameVertex (emb u) (emb v) ↔ M.SameVertex u v) ∧
      (∀ u, M''.t0 (emb u) = emb (M.t0 u)) ∧
      (∀ u v, ¬ M.SameFace u v → ¬ M''.SameFace (emb u) (emb v)) ∧
      (∀ u, ¬ M.SameFace a0 u →
        M''.faceLength (emb u) = M.faceLength u ∧
        ∀ j, M''.faceStep^[j] (emb u) = emb (M.faceStep^[j] u)) ∧
      -- Spoke `(a₁, uhub)` and rim `(a₀, a₁)` edges:
      M''.SameVertex spoke (emb a1) ∧ M''.SameVertex (M''.t0 spoke) (emb uhub) ∧
      M''.SameVertex rim (emb a0) ∧ M''.SameVertex (M''.t0 rim) (emb a1) ∧
      -- Remaining face invariant at `emb a1`:
      M''.SameVertex uhub' (emb uhub) ∧
      M''.faceLength (emb a1) = L - p1 ∧
      (∀ j ≤ L - p1 - 2, M''.faceStep^[j] (emb a1) = emb (M.faceStep^[p1 + j] a0)) ∧
      M''.faceStep^[L - p1 - 1] (emb a1) = uhub' := by
  intro L a1 uhub
  have hL_ge3 : 3 ≤ L := by omega
  have hL_a1 : M.faceLength a1 = L :=
    hM.faceLength_eq_of_sameFace (Map.IsClosed.sameFace_of_sameFaceOrbit ⟨p1, rfl⟩)
  have hk_eq : M.faceStep^[L - 1 - p1] a1 = uhub := by
    dsimp only [a1, uhub]
    rw [← Function.iterate_add_apply, show L - 1 - p1 + p1 = L - 1 by omega]
  have horb1 : M.SameFaceOrbit a1 uhub := ⟨L - 1 - p1, hk_eq⟩
  have hne1 : a1 ≠ uhub := by
    intro h
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by omega : p1 < L) (by omega : L - 1 < L)).mp h
    omega
  -- Substep 1: `M1 = M.addEdge a1 uhub` (adds spoke `(a1, uhub)` and splits the face).
  have hsub1 :
      ∃ (M1 : Map) (e1 : Fin M.F → Fin M1.F) (spoke uhub1 rim2 : Fin M1.F),
        M1.IsClosed ∧ M1.eulerChar = M.eulerChar ∧
        (∀ u v, M1.SameVertex (e1 u) (e1 v) ↔ M.SameVertex u v) ∧
        (∀ u, M1.t0 (e1 u) = e1 (M.t0 u)) ∧
        (∀ u v, ¬ M.SameFace u v → ¬ M1.SameFace (e1 u) (e1 v)) ∧
        (∀ u, ¬ M.SameFace a0 u →
          M1.faceLength (e1 u) = M.faceLength u ∧
          ∀ j, M1.faceStep^[j] (e1 u) = e1 (M.faceStep^[j] u)) ∧
        M1.SameVertex spoke (e1 a1) ∧ M1.SameVertex (M1.t0 spoke) (e1 uhub) ∧
        M1.SameVertex uhub1 (e1 uhub) ∧
        M1.SameVertex rim2 (e1 a1) ∧
        M1.faceLength (e1 a1) = L - p1 ∧
        (∀ j ≤ L - p1 - 2, M1.faceStep^[j] (e1 a1) = e1 (M.faceStep^[p1 + j] a0)) ∧
        M1.faceStep^[L - p1 - 1] (e1 a1) = uhub1 ∧
        ¬ M1.SameFace (e1 a1) (e1 a0) ∧
        M1.SameFaceOrbit (e1 a0) rim2 ∧
        e1 a0 ≠ rim2 ∧
        M1.SameFace (e1 uhub) (e1 a0) := by
    let M1 := M.addEdge a1 uhub
    have hM1 : M1.IsClosed := Map.addEdge_isClosed hM horb1 hne1
    have hk_lt : L - 1 - p1 < M.faceLength a1 := by rw [hL_a1]; omega
    have hP1 := Map.addEdge_faceStep_prefix hM horb1 hne1 hk_lt hk_eq
    have hL1 := Map.faceLength_addEdge hM horb1 hne1 hk_lt hk_eq
    have hcard1 := Map.card_fStep_addEdge hM horb1 hne1
    have hstep_uhub_a0 : M1.faceStep (M.oldFlag uhub) = M.oldFlag a0 := by
      have ha : M1.faceStep^[1] (M.oldFlag uhub) = M.oldFlag (M.faceStep^[L - 1 - p1 + 1] a1) :=
        hP1.2.2.2.1 1 (by rw [hL_a1]; omega)
      rw [Function.iterate_one] at ha
      have hb : M.faceStep^[L - 1 - p1 + 1] a1 = a0 := by
        dsimp only [a1]
        rw [← Function.iterate_add_apply, show L - 1 - p1 + 1 + p1 = L by omega]
        exact M.faceStep_iterate_faceLength a0
      exact ha.trans (congrArg M.oldFlag hb)
    have hstep_uhub_rim2 : M1.faceStep^[p1 + 1] (M.oldFlag uhub) = M.newFlag2 := by
      have h := hP1.2.2.2.2.1
      rw [hL_a1, show L - (L - 1 - p1) = p1 + 1 by omega] at h
      exact h
    have ha0_to_rim2 : M1.faceStep^[p1] (M.oldFlag a0) = M.newFlag2 := by
      rw [← hstep_uhub_a0, ← Function.iterate_succ_apply M1.faceStep p1 (M.oldFlag uhub)]
      exact hstep_uhub_rim2
    have hsf_uhub_a0 : M1.SameFace (M.oldFlag uhub) (M.oldFlag a0) :=
      Map.IsClosed.sameFace_of_sameFaceOrbit ⟨1, hstep_uhub_a0⟩
    have hsf_a0_a1 : M.SameFace a0 a1 := Map.IsClosed.sameFace_of_sameFaceOrbit ⟨p1, rfl⟩
    refine ⟨M1, M.oldFlag, M.newFlag0, M.newFlag1, M.newFlag2, hM1,
      Map.eulerChar_addEdge hM horb1 hne1,
      fun u v => Map.sameVertex_addEdge_old_iff hM horb1 hne1,
      fun u => Map.extT0_old M u,
      fun u v hnf h => hnf (sameFace_of_sameFace_addEdge_old hM horb1 hne1 h),
      fun u hu => ?_,
      (Map.addEdge_t1_new0 M a1 uhub) ▸ M1.sameVertex_t1 M.newFlag0,
      ?_, ?_, ?_,
      by rw [hL1.1]; omega,
      fun j hj => ?_,
      by rw [show L - p1 - 1 = L - 1 - p1 by omega]; exact hP1.2.1,
      fun h => hcard1.2 (h.trans hsf_uhub_a0.symm),
      ⟨p1, ha0_to_rim2⟩,
      M.oldFlag_ne_newFlag2 a0,
      hsf_uhub_a0⟩
    · have hu1 : ¬ M.SameFace a1 u := fun h => hu (hsf_a0_a1.trans h)
      refine ⟨Map.addEdge_faceLength_untouched hM horb1 hu1, fun j => ?_⟩
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact Map.addEdge_faceStep_untouched hM horb1
          (fun h => hu1 (h.trans (M.sameFace_faceStep_iterate u j).symm))
    · change M1.SameVertex (M.extT0 M.newFlag0) _
      rw [Map.extT0_new0]
      exact ((Map.addEdge_t1_new1 M a1 uhub) ▸ M1.sameVertex_t1 M.newFlag1).trans
        ((Map.sameVertex_addEdge_old_iff hM horb1 hne1).mpr (M.sameVertex_t1 uhub).symm)
    · exact ((Map.addEdge_t1_new1 M a1 uhub) ▸ M1.sameVertex_t1 M.newFlag1).trans
        ((Map.sameVertex_addEdge_old_iff hM horb1 hne1).mpr (M.sameVertex_t1 uhub).symm)
    · exact ((Map.addEdge_t1_new2 M a1 uhub) ▸ M1.sameVertex_t1 M.newFlag2).trans
        ((Map.sameVertex_addEdge_old_iff hM horb1 hne1).mpr (M.sameVertex_t1 a1).symm)
    · have h := hP1.1 j (by omega)
      refine h.trans (congrArg M.oldFlag ?_)
      dsimp only [a1]; rw [← Function.iterate_add_apply, Nat.add_comm]
  obtain ⟨M1, e1, spoke1, uhub1, rim2, hM1, hM1χ, he1_sv, he1_t0, he1_nsf, he1_unt,
    hsp1, hsp2, huhub1, hrim2, hL1_a1, hpref1, huhub1_step, hnf_a1_a0, horb2, hne2, hsf_uhub_a0⟩ := hsub1
  -- Substep 2: `M2 = M1.addEdge (e1 a0) rim2` (adds rim edge `(a0, a1)` inside the SECOND face,
  -- leaving the FIRST face at `e1 a1` and all untouched faces completely unchanged!).
  let M2 := M1.addEdge (e1 a0) rim2
  have hM2 : M2.IsClosed := Map.addEdge_isClosed hM1 horb2 hne2
  have hnf_a0_a1 : ¬ M1.SameFace (e1 a0) (e1 a1) := fun h => hnf_a1_a0 h.symm
  have hiter_a1 : ∀ j, M2.faceStep^[j] (M1.oldFlag (e1 a1)) = M1.oldFlag (M1.faceStep^[j] (e1 a1)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addEdge_faceStep_untouched hM1 horb2
        (fun h => hnf_a0_a1 (h.trans (M1.sameFace_faceStep_iterate (e1 a1) j).symm))
  refine ⟨M2, fun u => M1.oldFlag (e1 u), M1.oldFlag spoke1, M1.newFlag0, M1.oldFlag uhub1,
    hM2, (Map.eulerChar_addEdge hM1 horb2 hne2).trans hM1χ,
    fun u v => (Map.sameVertex_addEdge_old_iff hM1 horb2 hne2).trans (he1_sv u v),
    fun u => by change M1.extT0 (M1.oldFlag (e1 u)) = _; rw [Map.extT0_old, he1_t0],
    fun u v hnf h => he1_nsf u v hnf (sameFace_of_sameFace_addEdge_old hM1 horb2 hne2 h),
    fun u hu => ?_,
    (Map.sameVertex_addEdge_old_iff hM1 horb2 hne2).mpr hsp1,
    by
      change M2.SameVertex (M1.extT0 (M1.oldFlag spoke1)) _
      rw [Map.extT0_old]
      exact (Map.sameVertex_addEdge_old_iff hM1 horb2 hne2).mpr hsp2,
    by dsimp only; exact (Map.addEdge_t1_new0 M1 (e1 a0) rim2) ▸ M2.sameVertex_t1 M1.newFlag0,
    by
      change M2.SameVertex (M1.extT0 M1.newFlag0) _
      rw [Map.extT0_new0]
      exact (((Map.addEdge_t1_new1 M1 (e1 a0) rim2) ▸ M2.sameVertex_t1 M1.newFlag1).trans
        ((Map.sameVertex_addEdge_old_iff hM1 horb2 hne2).mpr (M1.sameVertex_t1 rim2).symm)).trans
        ((Map.sameVertex_addEdge_old_iff hM1 horb2 hne2).mpr hrim2),
    (Map.sameVertex_addEdge_old_iff hM1 horb2 hne2).mpr huhub1,
    (Map.addEdge_faceLength_untouched hM1 horb2 hnf_a0_a1).trans hL1_a1,
    fun j hj => (hiter_a1 j).trans (congrArg M1.oldFlag (hpref1 j hj)),
    (hiter_a1 (L - p1 - 1)).trans (congrArg M1.oldFlag huhub1_step)⟩
  · have hnf_u : ¬ M1.SameFace (e1 a0) (e1 u) := he1_nsf a0 u hu
    obtain ⟨hLu, hstep_u⟩ := he1_unt u hu
    refine ⟨(Map.addEdge_faceLength_untouched hM1 horb2 hnf_u).trans hLu, fun j => ?_⟩
    have hiter_u : M2.faceStep^[j] (M1.oldFlag (e1 u)) = M1.oldFlag (M1.faceStep^[j] (e1 u)) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact Map.addEdge_faceStep_untouched hM1 horb2
          (fun h => hnf_u (h.trans (M1.sameFace_faceStep_iterate (e1 u) j).symm))
    exact hiter_u.trans (congrArg M1.oldFlag (hstep_u j))

/-- Iterating `vortexWheel_step` along `r + 1` corners `0 = p 0 < p 1 < ... < p r < L - 1`
in a face where `uhub = M.faceStep^[L - 1] a0` is already joined to `a0`. -/
private theorem vortexWheel_iter :
    ∀ (r : ℕ) {M : Map} (_hM : M.IsClosed) (a0 : Fin M.F)
      (p : Fin (r + 1) → ℕ) (_hp0 : p 0 = 0) (_hp_mono : StrictMono p)
      (_hp_lt : ∀ i, p i < M.faceLength a0 - 1),
      ∃ (M' : Map) (emb : Fin M.F → Fin M'.F)
        (spokes : Fin r → Fin M'.F) (rims : Fin r → Fin M'.F),
        M'.IsClosed ∧ M'.eulerChar = M.eulerChar ∧
        (∀ u v, M'.SameVertex (emb u) (emb v) ↔ M.SameVertex u v) ∧
        (∀ u, M'.t0 (emb u) = emb (M.t0 u)) ∧
        (∀ u v, ¬ M.SameFace u v → ¬ M'.SameFace (emb u) (emb v)) ∧
        (∀ u, ¬ M.SameFace a0 u →
          M'.faceLength (emb u) = M.faceLength u ∧
          ∀ j, M'.faceStep^[j] (emb u) = emb (M.faceStep^[j] u)) ∧
        (∀ i : Fin r,
          M'.SameVertex (spokes i) (emb (M.faceStep^[p i.succ] a0)) ∧
          M'.SameVertex (M'.t0 (spokes i)) (emb (M.faceStep^[M.faceLength a0 - 1] a0))) ∧
        (∀ i : Fin r,
          M'.SameVertex (rims i) (emb (M.faceStep^[p i.castSucc] a0)) ∧
          M'.SameVertex (M'.t0 (rims i)) (emb (M.faceStep^[p i.succ] a0)))
  | 0, M, hM, _, _, _, _, _ =>
    ⟨M, id, Fin.elim0, Fin.elim0, hM, rfl, fun _ _ => Iff.rfl, fun _ => rfl,
      fun _ _ h => h, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | r + 1, M, hM, a0, p, hp0, hp_mono, hp_lt => by
    have hp1_pos : 0 < p 1 := by
      have h : p 0 < p 1 := hp_mono (Fin.zero_lt_one : (0 : Fin (r + 2)) < 1)
      omega
    have hp1_lt : p 1 < M.faceLength a0 - 1 := hp_lt 1
    obtain ⟨M1, e1, sp0, rm0, uhub1, hM1, hM1χ, he1_sv, he1_t0, he1_nsf, he1_unt,
      hsp0_1, hsp0_2, hrm0_1, hrm0_2, huhub1_sv, hL1, hpref1, huhub1_step⟩ :=
      vortexWheel_step hM a0 (p 1) hp1_pos hp1_lt
    let a1 := M.faceStep^[p 1] a0
    let p' : Fin (r + 1) → ℕ := fun i => p i.succ - p 1
    have hp'0 : p' 0 = 0 := Nat.sub_self _
    have hp'_mono : StrictMono p' := fun i j hij => by
      have h1 : p 1 ≤ p i.succ := by
        rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
        · exact le_rfl
        · exact le_of_lt (hp_mono (Fin.succ_lt_succ_iff.mpr hpos))
      have h2 : p i.succ < p j.succ := hp_mono (Fin.succ_lt_succ_iff.mpr hij)
      dsimp only [p']; omega
    have hp'_lt : ∀ i : Fin (r + 1), p' i < M1.faceLength (e1 a1) - 1 := fun i => by
      have hi := hp_lt i.succ
      dsimp only [p']; rw [hL1]; omega
    obtain ⟨M2, e2, sps, rms, hM2, hM2χ, he2_sv, he2_t0, he2_nsf, he2_unt, hsps, hrms⟩ :=
      vortexWheel_iter r hM1 (e1 a1) p' hp'0 hp'_mono hp'_lt
    have hsf_a0_a1 : M.SameFace a0 a1 := Map.IsClosed.sameFace_of_sameFaceOrbit ⟨p 1, rfl⟩
    have hstep_match : ∀ i : Fin (r + 1),
        M1.faceStep^[p' i] (e1 a1) = e1 (M.faceStep^[p i.succ] a0) := fun i => by
      have hi := hp_lt i.succ
      have h1 : p 1 ≤ p i.succ := by
        rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
        · exact le_rfl
        · exact le_of_lt (hp_mono (Fin.succ_lt_succ_iff.mpr hpos))
      have h := hpref1 (p' i) (by dsimp only [p']; omega)
      refine h.trans (congrArg e1 ?_)
      dsimp only [p']; rw [show p 1 + (p i.succ - p 1) = p i.succ by omega]
    have huhub_eq : M1.faceStep^[M1.faceLength (e1 a1) - 1] (e1 a1) = uhub1 := by
      rw [hL1]; exact huhub1_step
    refine ⟨M2, fun u => e2 (e1 u),
      Fin.cases (e2 sp0) sps, Fin.cases (e2 rm0) rms,
      hM2, hM2χ.trans hM1χ,
      fun u v => (he2_sv _ _).trans (he1_sv u v),
      fun u => by rw [he2_t0, he1_t0],
      fun u v hnf => he2_nsf _ _ (he1_nsf u v hnf),
      fun u hu => ?_,
      fun i => ?_, fun i => ?_⟩
    · have hnf_u : ¬ M1.SameFace (e1 a1) (e1 u) := he1_nsf a1 u (fun h => hu (hsf_a0_a1.trans h))
      obtain ⟨hL1u, hstep1u⟩ := he1_unt u hu
      obtain ⟨hL2u, hstep2u⟩ := he2_unt (e1 u) hnf_u
      exact ⟨hL2u.trans hL1u, fun j => (hstep2u j).trans (congrArg e2 (hstep1u j))⟩
    · refine Fin.cases ?_ ?_ i
      · dsimp only [Fin.cases_zero]
        refine ⟨(he2_sv _ _).mpr hsp0_1, ?_⟩
        rw [he2_t0]; exact (he2_sv _ _).mpr hsp0_2
      · intro j; dsimp only [Fin.cases_succ]
        obtain ⟨h1, h2⟩ := hsps j
        rw [hstep_match j.succ] at h1
        rw [huhub_eq] at h2
        exact ⟨h1, h2.trans ((he2_sv _ _).mpr huhub1_sv)⟩
    · refine Fin.cases ?_ ?_ i
      · dsimp only [Fin.cases_zero]
        refine ⟨?_, ?_⟩
        · simp only [Fin.castSucc_zero, hp0, Function.iterate_zero_apply]
          exact (he2_sv _ _).mpr hrm0_1
        · rw [he2_t0]; exact (he2_sv _ _).mpr hrm0_2
      · intro j; dsimp only [Fin.cases_succ]
        obtain ⟨h1, h2⟩ := hrms j
        rw [hstep_match j.castSucc] at h1
        rw [hstep_match j.succ] at h2
        exact ⟨h1, h2⟩

/-- Insert a complete vortex wheel (a new hub vertex, spokes to every vertex corner `pos i`, and
rim edges joining consecutive vertex corners `pos i` to `pos (i + 1)`) inside the face of `x`
when `k ≥ 1`. Preserves `IsClosed`, `eulerChar`, all old vertices/edges, and all untouched faces. -/
private theorem addVortexWheel {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    {k : ℕ} (hk : 1 ≤ k) (pos : Fin k → ℕ) (hmono : StrictMono pos)
    (hlt : ∀ i, pos i < M.faceLength x) :
    ∃ (M' : Map) (emb : Fin M.F → Fin M'.F) (hub : Fin M'.F)
      (spokes : Fin k → Fin M'.F) (rims : Fin (k - 1) → Fin M'.F),
      M'.IsClosed ∧ M'.eulerChar = M.eulerChar ∧
      (∀ u v, M'.SameVertex (emb u) (emb v) ↔ M.SameVertex u v) ∧
      (∀ u, M'.t0 (emb u) = emb (M.t0 u)) ∧
      (∀ u, ¬ M'.SameVertex (emb u) hub) ∧
      (∀ u v, ¬ M.SameFace u v → ¬ M'.SameFace (emb u) (emb v)) ∧
      (∀ u, ¬ M.SameFace x u →
        M'.faceLength (emb u) = M.faceLength u ∧
        ∀ j, M'.faceStep^[j] (emb u) = emb (M.faceStep^[j] u)) ∧
      (∀ i : Fin k,
        M'.SameVertex (spokes i) (emb (M.faceStep^[pos i] x)) ∧
        M'.SameVertex (M'.t0 (spokes i)) hub) ∧
      (∀ i : Fin (k - 1),
        M'.SameVertex (rims i) (emb (M.faceStep^[pos ⟨i.1, by omega⟩] x)) ∧
        M'.SameVertex (M'.t0 (rims i)) (emb (M.faceStep^[pos ⟨i.1 + 1, by omega⟩] x))) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  let c0 := M.faceStep^[pos 0] x
  have hsf_x_c0 : M.SameFace x c0 := Map.IsClosed.sameFace_of_sameFaceOrbit ⟨pos 0, rfl⟩
  have hL_c0 : M.faceLength c0 = M.faceLength x := hM.faceLength_eq_of_sameFace hsf_x_c0
  -- Step 1: `M1 = M.addLeaf c0` (adds hub `M.newFlag1` and first spoke `M.newFlag0` to `c0`).
  have hstep1 :
      ∃ (M1 : Map) (e1 : Fin M.F → Fin M1.F) (hub1 sp0 : Fin M1.F),
        M1.IsClosed ∧ M1.eulerChar = M.eulerChar ∧
        (∀ u v, M1.SameVertex (e1 u) (e1 v) ↔ M.SameVertex u v) ∧
        (∀ u, M1.t0 (e1 u) = e1 (M.t0 u)) ∧
        (∀ u, ¬ M1.SameVertex (e1 u) hub1) ∧
        (∀ u v, ¬ M.SameFace u v → ¬ M1.SameFace (e1 u) (e1 v)) ∧
        (∀ u, ¬ M.SameFace x u →
          M1.faceLength (e1 u) = M.faceLength u ∧
          ∀ j, M1.faceStep^[j] (e1 u) = e1 (M.faceStep^[j] u)) ∧
        M1.SameVertex sp0 (e1 c0) ∧ M1.SameVertex (M1.t0 sp0) hub1 ∧
        M1.faceLength (e1 c0) = M.faceLength x + 2 ∧
        (∀ j ≤ M.faceLength x - 1, M1.faceStep^[j] (e1 c0) = e1 (M.faceStep^[j] c0)) ∧
        M1.faceStep^[M.faceLength x + 1] (e1 c0) = hub1 := by
    let M1 := M.addLeaf c0
    have hM1 := Map.addLeaf_isClosed hM c0
    have hP := addLeaf_faceStep_prefix' hM c0
    rw [hL_c0] at hP
    refine ⟨M1, M.oldFlag, M.newFlag1, M.newFlag0, hM1, Map.eulerChar_addLeaf hM c0,
      fun u v => Map.sameVertex_addLeaf_old_iff hM c0,
      fun u => Map.extT0_old M u,
      fun u => addLeaf_not_sameVertex_new1' hM c0 u,
      fun u v hnf h => hnf ((Map.sameFace_addLeaf_old_iff hM c0).mp h),
      fun u hu => ?_,
      (show M1.t1 M.newFlag0 = M.oldFlag c0 by simp [M1, Map.addLeaf, Map.newFlag0]) ▸
        M1.sameVertex_t1 M.newFlag0,
      by change M1.SameVertex (M.extT0 M.newFlag0) _; rw [Map.extT0_new0]; exact M1.sameVertex_refl _,
      by rw [Map.faceLength_addLeaf hM c0, hL_c0],
      hP.1, hP.2.2.1⟩
    have huc0 : ¬ M.SameFace c0 u := fun h => hu (hsf_x_c0.trans h)
    refine ⟨Map.addLeaf_faceLength_untouched M c0 huc0, fun j => ?_⟩
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addLeaf_faceStep_untouched M c0
        (fun h => huc0 (h.trans (M.sameFace_faceStep_iterate u j).symm))
  obtain ⟨M1, e1, hub1, sp0, hM1, hM1χ, he1_sv, he1_t0, hhub1_ne, he1_nsf, he1_unt,
    hsp0_1, hsp0_2, hL1, hpref1, hhub1_step⟩ := hstep1
  -- Step 2: iterate `vortexWheel_iter` on `p i := pos i - pos 0`!
  let p : Fin (r + 1) → ℕ := fun i => pos i - pos 0
  have hp0 : p 0 = 0 := Nat.sub_self _
  have hp_mono : StrictMono p := fun i j hij => by
    have h0i : pos 0 ≤ pos i := by
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (hmono hpos)
    have hij' : pos i < pos j := hmono hij
    dsimp only [p]; omega
  have hp_lt : ∀ i : Fin (r + 1), p i < M1.faceLength (e1 c0) - 1 := fun i => by
    have hi := hlt i; dsimp only [p]; rw [hL1]; omega
  obtain ⟨M2, e2, sps, rms, hM2, hM2χ, he2_sv, he2_t0, he2_nsf, he2_unt, hsps, hrms⟩ :=
    vortexWheel_iter r hM1 (e1 c0) p hp0 hp_mono hp_lt
  have hstep_match : ∀ i : Fin (r + 1),
      M1.faceStep^[p i] (e1 c0) = e1 (M.faceStep^[pos i] x) := fun i => by
    have h0i : pos 0 ≤ pos i := by
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (hmono hpos)
    have hi := hlt i
    have h := hpref1 (p i) (by dsimp only [p]; omega)
    refine h.trans (congrArg e1 ?_)
    dsimp only [c0, p]
    rw [← Function.iterate_add_apply, show pos i - pos 0 + pos 0 = pos i by omega]
  have hhub1_eq : M1.faceStep^[M1.faceLength (e1 c0) - 1] (e1 c0) = hub1 := by
    rw [hL1]; exact hhub1_step
  refine ⟨M2, fun u => e2 (e1 u), e2 hub1,
    Fin.cases (e2 sp0) sps, rms,
    hM2, hM2χ.trans hM1χ,
    fun u v => (he2_sv _ _).trans (he1_sv u v),
    fun u => by rw [he2_t0, he1_t0],
    fun u h => hhub1_ne u ((he2_sv _ _).mp h),
    fun u v hnf => he2_nsf _ _ (he1_nsf u v hnf),
    fun u hu => ?_,
    fun i => ?_, fun i => ?_⟩
  · have hnf_u : ¬ M1.SameFace (e1 c0) (e1 u) := he1_nsf c0 u (fun h => hu (hsf_x_c0.trans h))
    obtain ⟨hL1u, hstep1u⟩ := he1_unt u hu
    obtain ⟨hL2u, hstep2u⟩ := he2_unt (e1 u) hnf_u
    exact ⟨hL2u.trans hL1u, fun j => (hstep2u j).trans (congrArg e2 (hstep1u j))⟩
  · refine Fin.cases ?_ ?_ i
    · dsimp only [Fin.cases_zero]
      refine ⟨(he2_sv _ _).mpr hsp0_1, ?_⟩
      rw [he2_t0]; exact (he2_sv _ _).mpr hsp0_2
    · intro j; dsimp only [Fin.cases_succ]
      obtain ⟨h1, h2⟩ := hsps j
      rw [hstep_match j.succ] at h1
      rw [hhub1_eq] at h2
      exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hrms i
    have h1' : M2.SameVertex (rms i) (e2 (e1 (M.faceStep^[pos i.castSucc] x))) := by
      rwa [hstep_match i.castSucc] at h1
    have h2' : M2.SameVertex (M2.t0 (rms i)) (e2 (e1 (M.faceStep^[pos i.succ] x))) := by
      rwa [hstep_match i.succ] at h2
    exact ⟨h1', h2'⟩

/-- Insert vortex wheels into all pairwise distinct nonempty vortex faces of an `AlmostEmbedding`. -/
private theorem addAllVortexWheels :
    ∀ (m : ℕ) {M : Map} (hM : M.IsClosed)
      (f : Fin m → Fin M.F) (hf_disj : ∀ i j : Fin m, i ≠ j → ¬ M.SameFace (f i) (f j))
      (k : Fin m → ℕ) (pos : ∀ i : Fin m, Fin (k i) → ℕ)
      (hmono : ∀ i, StrictMono (pos i)) (hlt : ∀ i j, pos i j < M.faceLength (f i)),
      ∃ (M' : Map) (emb : Fin M.F → Fin M'.F)
        (hub : ∀ i : Fin m, 1 ≤ k i → Fin M'.F)
        (spoke : ∀ i : Fin m, Fin (k i) → Fin M'.F)
        (rim : ∀ i : Fin m, Fin (k i - 1) → Fin M'.F),
        M'.IsClosed ∧ M'.eulerChar = M.eulerChar ∧
        (∀ u v, M'.SameVertex (emb u) (emb v) ↔ M.SameVertex u v) ∧
        (∀ u, M'.t0 (emb u) = emb (M.t0 u)) ∧
        (∀ (i : Fin m) (hi : 1 ≤ k i) (u : Fin M.F), ¬ M'.SameVertex (emb u) (hub i hi)) ∧
        (∀ (i j : Fin m) (hi : 1 ≤ k i) (hj : 1 ≤ k j), i ≠ j →
          ¬ M'.SameVertex (hub i hi) (hub j hj)) ∧
        (∀ (i : Fin m) (j : Fin (k i)),
          M'.SameVertex (spoke i j) (emb (M.faceStep^[pos i j] (f i))) ∧
          M'.SameVertex (M'.t0 (spoke i j)) (hub i (by have := j.2; omega))) ∧
        (∀ (i : Fin m) (j : Fin (k i - 1)),
          M'.SameVertex (rim i j) (emb (M.faceStep^[pos i ⟨j.1, by omega⟩] (f i))) ∧
          M'.SameVertex (M'.t0 (rim i j)) (emb (M.faceStep^[pos i ⟨j.1 + 1, by omega⟩] (f i))))
  | 0, M, hM, _, _, _, _, _, _ =>
    ⟨M, id, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      hM, rfl, fun _ _ => Iff.rfl, fun _ => rfl,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | m + 1, M, hM, f, hf_disj, k, pos, hmono, hlt => by
    by_cases hk0 : 1 ≤ k 0
    · obtain ⟨M1, e1, hub0, sp0, rm0, hM1, hM1χ, he1_sv, he1_t0, hhub0_ne, he1_nsf, he1_unt,
        hsp0, hrm0⟩ := addVortexWheel hM (f 0) hk0 (pos 0) (hmono 0) (hlt 0)
      have hunt_succ : ∀ i : Fin m,
          M1.faceLength (e1 (f i.succ)) = M.faceLength (f i.succ) ∧
          ∀ s, M1.faceStep^[s] (e1 (f i.succ)) = e1 (M.faceStep^[s] (f i.succ)) := fun i =>
        he1_unt (f i.succ) (hf_disj 0 i.succ (Fin.succ_ne_zero i).symm)
      obtain ⟨M2, e2, hubs, sps, rms, hM2, hM2χ, he2_sv, he2_t0, hhubs_ne, hhubs_disj,
        hsps, hrms⟩ :=
        addAllVortexWheels m hM1 (fun i => e1 (f i.succ))
          (fun i j hij => he1_nsf _ _ (hf_disj i.succ j.succ (fun h => hij (Fin.succ_inj.mp h))))
          (fun i => k i.succ) (fun i => pos i.succ) (fun i => hmono i.succ)
          (fun i j => by rw [(hunt_succ i).1]; exact hlt i.succ j)
      refine ⟨M2, fun u => e2 (e1 u),
        Fin.cases (fun _ => e2 hub0) hubs,
        Fin.cases (fun j => e2 (sp0 j)) sps,
        Fin.cases (fun j => e2 (rm0 j)) rms,
        hM2, hM2χ.trans hM1χ,
        fun u v => (he2_sv _ _).trans (he1_sv u v),
        fun u => by rw [he2_t0, he1_t0],
        fun i => Fin.cases (fun _ u h => hhub0_ne u ((he2_sv _ _).mp h))
          (fun j hj u => hhubs_ne j hj (e1 u)) i,
        ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · intro _ _ h; exact absurd rfl h
        · intro _ hj _ h; exact hhubs_ne j' hj hub0 h
        · intro hi _ _ h; exact hhubs_ne i' hi hub0 h.symm
        · intro hi hj hne; exact hhubs_disj i' j' hi hj (fun h => hne (congrArg Fin.succ h))
      · intro i
        refine Fin.cases (fun j => ?_) (fun i' j => ?_) i
        · dsimp only [Fin.cases_zero]
          obtain ⟨h1, h2⟩ := hsp0 j
          refine ⟨(he2_sv _ _).mpr h1, ?_⟩
          rw [he2_t0]; exact (he2_sv _ _).mpr h2
        · dsimp only [Fin.cases_succ]
          obtain ⟨h1, h2⟩ := hsps i' j
          rw [(hunt_succ i').2] at h1
          exact ⟨h1, h2⟩
      · intro i
        refine Fin.cases (fun j => ?_) (fun i' j => ?_) i
        · dsimp only [Fin.cases_zero]
          obtain ⟨h1, h2⟩ := hrm0 j
          refine ⟨(he2_sv _ _).mpr h1, ?_⟩
          rw [he2_t0]; exact (he2_sv _ _).mpr h2
        · dsimp only [Fin.cases_succ]
          obtain ⟨h1, h2⟩ := hrms i' j
          have h1' : M2.SameVertex (rms i' j) (e2 (e1 (M.faceStep^[pos i'.succ ⟨j.1, by omega⟩] (f i'.succ)))) := by
            rwa [(hunt_succ i').2] at h1
          have h2' : M2.SameVertex (M2.t0 (rms i' j)) (e2 (e1 (M.faceStep^[pos i'.succ ⟨j.1 + 1, by omega⟩] (f i'.succ)))) := by
            rwa [(hunt_succ i').2] at h2
          exact ⟨h1', h2'⟩
    · have hk0_eq : k 0 = 0 := by omega
      obtain ⟨M2, e2, hubs, sps, rms, hM2, hM2χ, he2_sv, he2_t0, hhubs_ne, hhubs_disj,
        hsps, hrms⟩ :=
        addAllVortexWheels m hM (fun i => f i.succ)
          (fun i j hij => hf_disj i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
          (fun i => k i.succ) (fun i => pos i.succ) (fun i => hmono i.succ)
          (fun i j => hlt i.succ j)
      refine ⟨M2, e2,
        Fin.cases (fun h => (hk0 h).elim) hubs,
        Fin.cases (fun j => (by have := j.2; omega : False).elim) sps,
        Fin.cases (fun j => (by have := j.2; omega : False).elim) rms,
        hM2, hM2χ, he2_sv, he2_t0,
        fun i => Fin.cases (fun h => (hk0 h).elim) hhubs_ne i,
        ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases (fun h => (hk0 h).elim) (fun i' => ?_) i
        refine Fin.cases (fun _ h => (hk0 h).elim) (fun j' hi hj hne =>
          hhubs_disj i' j' hi hj (fun h => hne (congrArg Fin.succ h))) j
      · intro i
        refine Fin.cases (fun j => (by have := j.2; omega : False).elim) hsps i
      · intro i
        refine Fin.cases (fun j => (by have := j.2; omega : False).elim) hrms i

/-! ## Section 3: Canonical graph of a closed map (`mapGraph`) -/

/-- Canonical (possibly non-simple) graph of a closed map `M`, with one vertex per vertex orbit
and one edge per edge orbit, tautologically satisfying `(mapGraph M).EmbedsInMap M`. -/
private lemma exists_mapGraph {M : Map} (hM : M.IsClosed) :
    ∃ (G : Graph) (toV : Quot M.vStep → Fin G.n),
      G.IsValid ∧ Function.Bijective toV ∧ G.EmbedsInMap M ∧
      (∀ x : Fin M.F, ¬ M.SameVertex x (M.t0 x) →
        G.adj.Adj (toV (Quot.mk M.vStep x)).1 (toV (Quot.mk M.vStep (M.t0 x))).1) := by
  classical
  let _ : Fintype (Quot M.vStep) := Fintype.ofFinite _
  let _ : Fintype (Quot M.eStep) := Fintype.ofFinite _
  let eV : Quot M.vStep ≃ Fin (Fintype.card (Quot M.vStep)) := Fintype.equivFin (Quot M.vStep)
  let eE : Fin (Fintype.card (Quot M.eStep)) ≃ Quot M.eStep := (Fintype.equivFin (Quot M.eStep)).symm
  let repV : Fin (Fintype.card (Quot M.vStep)) → Fin M.F := fun i => (Quot.exists_rep (eV.symm i)).choose
  have hrepV : ∀ i, Quot.mk M.vStep (repV i) = eV.symm i := fun i => (Quot.exists_rep (eV.symm i)).choose_spec
  let repE : Fin (Fintype.card (Quot M.eStep)) → Fin M.F := fun j => (Quot.exists_rep (eE j)).choose
  have hrepE : ∀ j, Quot.mk M.eStep (repE j) = eE j := fun j => (Quot.exists_rep (eE j)).choose_spec
  let edges : List (ℕ × ℕ) :=
    (List.finRange (Fintype.card (Quot M.eStep))).map fun j =>
      ((eV (Quot.mk M.vStep (repE j))).1, (eV (Quot.mk M.vStep (M.t0 (repE j)))).1)
  let G : Graph := ⟨Fintype.card (Quot M.vStep), edges⟩
  have hG_valid : G.IsValid := by
    intro e he
    simp only [G, edges, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨j, rfl⟩ := he
    exact ⟨(eV _).2, (eV _).2⟩
  have hG_m : G.m = Fintype.card (Quot M.eStep) := by
    simp [Graph.m, G, edges]
  let φ : ℕ → Fin M.F := fun u => if hu : u < G.n then repV ⟨u, hu⟩ else ⟨0, hM.1⟩
  let ψ : Fin G.m → Fin M.F := fun j => repE ⟨j.1, hG_m ▸ j.2⟩
  have hemb : G.EmbedsInMap M := by
    refine ⟨φ, ψ, ?_, ?_, ?_⟩
    · intro u hu v hv hsv
      simp only [φ, hu, hv, ↓reduceDIte] at hsv
      change Quot.mk M.vStep (repV ⟨u, hu⟩) = Quot.mk M.vStep (repV ⟨v, hv⟩) at hsv
      rw [hrepV, hrepV] at hsv
      exact congrArg Fin.val (eV.symm.injective hsv)
    · intro i j hse
      dsimp only [ψ] at hse
      change Quot.mk M.eStep (repE _) = Quot.mk M.eStep (repE _) at hse
      rw [hrepE, hrepE] at hse
      exact Fin.ext (by simpa using congrArg Fin.val (eE.injective hse))
    · intro j
      have hge : G.edge j = ((eV (Quot.mk M.vStep (repE ⟨j.1, hG_m ▸ j.2⟩))).1,
          (eV (Quot.mk M.vStep (M.t0 (repE ⟨j.1, hG_m ▸ j.2⟩)))).1) := by
        have hj' : j.1 < edges.length := j.2
        change edges[j.1]'hj' = _
        dsimp only [edges]
        rw [List.getElem_map]; simp only [List.getElem_finRange, Fin.cast_mk]
      rw [hge]
      have hlt1 : (eV (Quot.mk M.vStep (repE ⟨j.1, hG_m ▸ j.2⟩))).1 < G.n := (eV _).2
      have hlt2 : (eV (Quot.mk M.vStep (M.t0 (repE ⟨j.1, hG_m ▸ j.2⟩)))).1 < G.n := (eV _).2
      constructor
      · simp only [ψ, φ, hlt1, ↓reduceDIte]
        change Quot.mk M.vStep _ = Quot.mk M.vStep (repV _)
        rw [hrepV, Equiv.symm_apply_apply]
      · simp only [ψ, φ, hlt2, ↓reduceDIte]
        change Quot.mk M.vStep _ = Quot.mk M.vStep (repV _)
        rw [hrepV, Equiv.symm_apply_apply]
  refine ⟨G, eV, hG_valid, eV.bijective, hemb, fun x hnl => ?_⟩
  let j := eE.symm (Quot.mk M.eStep x)
  have hse : M.SameEdge (repE j) x := by
    change Quot.mk M.eStep (repE j) = Quot.mk M.eStep x
    rw [hrepE, Equiv.apply_symm_apply]
  have hmem : ((eV (Quot.mk M.vStep (repE j))).1, (eV (Quot.mk M.vStep (M.t0 (repE j)))).1) ∈ G.edges :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hne : (eV (Quot.mk M.vStep x)).1 ≠ (eV (Quot.mk M.vStep (M.t0 x))).1 := fun h =>
    hnl (eV.injective (Fin.ext h))
  refine ⟨hne, _, hmem, ?_⟩
  rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
  · left; exact ⟨by rw [h], by rw [h]⟩
  · right; exact ⟨by rw [h, hM.t0_t0], by rw [h]⟩
  · left; exact ⟨by rw [h, ← M.sameVertex_t2 (repE j)],
      by rw [h, hM.t0_t2, ← M.sameVertex_t2 (M.t0 (repE j))]⟩
  · right; exact ⟨by rw [h, hM.t0_t0, ← M.sameVertex_t2 (repE j)],
      by rw [h, hM.t0_t2, ← M.sameVertex_t2 (M.t0 (repE j))]⟩

/-! ## Section 4: Simple quotient graph of a connected partition -/

/-- Build the simple quotient graph on `Fin k` from a pairwise disjoint family of nonempty connected
subsets `P : Fin k → Finset ℕ` of a valid graph `G`, proving `Q.IsSimple`, `Q.HasMinor G`, and the
exact adjacency characterization. -/
private lemma exists_simple_quotient_minor {G : Graph} (_hG : G.IsValid) {k : ℕ}
    (P : Fin k → Finset ℕ)
    (hP_sub : ∀ i, ∀ v ∈ P i, v < G.n)
    (hP_conn : ∀ i, G.IsConnectedSet (P i : Set ℕ))
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    ∃ Q : Graph, Q.n = k ∧ Q.IsSimple ∧ Q.HasMinor G ∧
      ∀ i j : Fin k, Q.adj.Adj i.1 j.1 ↔
        i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, G.adj.Adj u v := by
  classical
  let hasAdj (a b : ℕ) : Prop :=
    ∃ (ha : a < k) (hb : b < k), a < b ∧ ∃ u ∈ P ⟨a, ha⟩, ∃ v ∈ P ⟨b, hb⟩, G.adj.Adj u v
  let edges : List (ℕ × ℕ) :=
    (List.range k).flatMap fun a =>
      ((List.range k).filter fun b => decide (hasAdj a b)).map fun b => (a, b)
  let Q : Graph := ⟨k, edges⟩
  have hmem_e : ∀ e : ℕ × ℕ, e ∈ Q.edges ↔ hasAdj e.1 e.2 := by
    intro e
    simp only [Q, edges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨a, _, b, ⟨_, hab⟩, rfl⟩; exact hab
    · intro h; have ⟨ha, hb, _⟩ := h; exact ⟨e.1, ha, e.2, ⟨hb, h⟩, rfl⟩
  have hQ_simple : Q.IsSimple := by
    refine ⟨fun e he => ?_, fun e he => ?_, ?_⟩
    · obtain ⟨ha, hb, _⟩ := (hmem_e e).mp he; exact ⟨ha, hb⟩
    · obtain ⟨_, _, hlt, _⟩ := (hmem_e e).mp he; omega
    · have hnd : Q.edges.Nodup := by
        dsimp only [Q, edges]
        refine List.nodup_flatMap.mpr ⟨fun a _ =>
          (List.nodup_range.filter _).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
        refine List.Pairwise.imp (fun {a b} hab => ?_) List.nodup_range
        intro e ha hb
        simp only [List.mem_map] at ha hb
        obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, hb'⟩ := hb
        exact hab (congrArg Prod.fst hb'.symm)
      refine hnd.map_on fun e₁ h₁ e₂ h₂ hsym => ?_
      have h1 := (hmem_e e₁).mp h₁
      have h2 := (hmem_e e₂).mp h₂
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨a, b⟩ | ⟨a, b⟩
      · exact Prod.ext a b
      · obtain ⟨_, _, hlt1, _⟩ := h1; obtain ⟨_, _, hlt2, _⟩ := h2; omega
  have hQ_adj : ∀ i j : Fin k, Q.adj.Adj i.1 j.1 ↔ i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, G.adj.Adj u v := by
    intro i j
    constructor
    · rintro ⟨hne, e, he, hJ⟩
      obtain ⟨ha, hb, _, u, hu, v, hv, huv⟩ := (hmem_e e).mp he
      refine ⟨fun h => hne (congrArg Fin.val h), ?_⟩
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi : (⟨e.1, ha⟩ : Fin k) = i := Fin.ext h1
        have hj : (⟨e.2, hb⟩ : Fin k) = j := Fin.ext h2
        exact ⟨u, hi ▸ hu, v, hj ▸ hv, huv⟩
      · have hi : (⟨e.2, hb⟩ : Fin k) = i := Fin.ext h2
        have hj : (⟨e.1, ha⟩ : Fin k) = j := Fin.ext h1
        exact ⟨v, hi ▸ hv, u, hj ▸ hu, huv.symm⟩
    · rintro ⟨hne, u, hu, v, hv, huv⟩
      have hne' : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact ⟨hne', (i.1, j.1), (hmem_e _).mpr ⟨i.2, j.2, hlt, u, hu, v, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hne', (j.1, i.1), (hmem_e _).mpr ⟨j.2, i.2, hgt, v, hv, u, hu, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  -- Build the minor model of `Q` in `G` with branches `(P i).toList`.
  obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (H := Q) (G := G) hQ_simple.1
    (fun i => (P i).toList)
    (fun i v hv => hP_sub i v (Finset.mem_toList.mp hv))
    (fun i => by
      have heq : ({v | v ∈ (P i).toList} : Set ℕ) = (P i : Set ℕ) := by ext v; simp
      rw [heq]; exact hP_conn i)
    (fun i j hij => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      exact Finset.disjoint_left.mp (hP_disj i j hij) (Finset.mem_toList.mp hv1) (Finset.mem_toList.mp hv2))
    (fun j => by
      obtain ⟨ha, hb, _, u, hu, v, hv, huv⟩ := (hmem_e (Q.edge j)).mp (List.getElem_mem j.2)
      exact ⟨ha, hb, u, Finset.mem_toList.mpr hu, v, Finset.mem_toList.mpr hv, huv⟩)
  exact ⟨Q, rfl, hQ_simple, ⟨M, hM⟩, hQ_adj⟩

/-! ## Section 5: Shortest-path spanning partition & radius-2 treewidth bound -/

open Classical in
/-- Given a valid graph `G` and pairwise disjoint nonempty connected vertex sets `B0 : Fin k → Finset ℕ`
inside `Finset.range G.n` (`0 < k`), extend `B0` to a pairwise disjoint family `P : Fin k → Finset ℕ` of
connected sets whose union is the full set `K` of vertices `< G.n` reachable from `⋃ B0` in `G`. -/
private lemma extend_to_spanning_partition {G : Graph} (hG : G.IsValid) {k : ℕ} (hk_pos : 0 < k)
    (B0 : Fin k → Finset ℕ)
    (hB0_sub : ∀ i, ∀ u ∈ B0 i, u < G.n)
    (hB0_conn : ∀ i, G.IsConnectedSet (B0 i : Set ℕ))
    (hB0_disj : ∀ i j, i ≠ j → Disjoint (B0 i) (B0 j)) :
    let U0 : Finset ℕ := Finset.univ.biUnion B0
    let K : Finset ℕ := (Finset.range G.n).filter fun u => ∃ w ∈ U0, G.adj.Reachable u w
    ∃ (P : Fin k → Finset ℕ) (owner : ℕ → Fin k),
      (∀ i, B0 i ⊆ P i) ∧
      (∀ i, P i ⊆ K) ∧
      (∀ i, G.IsConnectedSet (P i : Set ℕ)) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ u ∈ K, u ∈ P (owner u)) ∧
      (∀ i u, u ∈ P i ↔ u ∈ K ∧ owner u = i) := by
  intro U0 K
  let i0 : Fin k := ⟨0, hk_pos⟩
  -- For every `u ∈ K`, define `distU u` as the minimum length of a walk from `u` to `U0`.
  have hhas_walk : ∀ u ∈ K, ∃ d : ℕ, ∃ w ∈ U0, ∃ p : G.adj.Walk u w, p.length = d := by
    intro u hu
    obtain ⟨_, w, hw, ⟨p⟩⟩ := Finset.mem_filter.mp hu
    exact ⟨p.length, w, hw, p, rfl⟩
  let distU (u : ℕ) : ℕ := if hu : u ∈ K then Nat.find (hhas_walk u hu) else 0
  have hdistU_spec : ∀ u (hu : u ∈ K), ∃ w ∈ U0, ∃ p : G.adj.Walk u w, p.length = distU u := fun u hu => by
    simp only [distU, hu, ↓reduceDIte]; exact Nat.find_spec (hhas_walk u hu)
  have hdistU_min : ∀ u (hu : u ∈ K) {w : ℕ} (hw : w ∈ U0) (p : G.adj.Walk u w),
      distU u ≤ p.length := fun u hu w hw p => by
    simp only [distU, hu, ↓reduceDIte]; exact Nat.find_min' (hhas_walk u hu) ⟨w, hw, p, rfl⟩
  have hU0_sub_K : U0 ⊆ K := fun u hu => by
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB0_sub i u hui), u, hu, .refl u⟩
  have hdistU_zero_iff : ∀ u ∈ K, distU u = 0 ↔ u ∈ U0 := by
    intro u hu
    constructor
    · intro h0
      obtain ⟨w, hw, p, hp⟩ := hdistU_spec u hu
      rw [h0] at hp
      cases p with
      | nil => exact hw
      | cons _ _ => simp at hp
    · intro hu0
      have hle := hdistU_min u hu hu0 SimpleGraph.Walk.nil
      simp only [SimpleGraph.Walk.length_nil] at hle; omega
  have hstep_down : ∀ u ∈ K, 0 < distU u → ∃ v ∈ K, G.adj.Adj u v ∧ distU v = distU u - 1 := by
    intro u hu hpos
    obtain ⟨w, hw, p, hp⟩ := hdistU_spec u hu
    cases p with
    | nil => simp at hp; omega
    | @cons _ v _ huv rest =>
      have hv_lt : v < G.n := by
        obtain ⟨_, e, he, hJ⟩ := huv
        have hev := hG e he
        rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hev.2; exact hev.1]
      have hvK : v ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, w, hw, ⟨rest⟩⟩
      have hle1 : distU v ≤ distU u - 1 := by
        have h := hdistU_min v hvK hw rest
        simp only [SimpleGraph.Walk.length_cons] at hp; omega
      have hle2 : distU u ≤ distU v + 1 := by
        obtain ⟨w', hw', p', hp'⟩ := hdistU_spec v hvK
        have h := hdistU_min u hu hw' (SimpleGraph.Walk.cons huv p')
        simp only [SimpleGraph.Walk.length_cons, hp'] at h; exact h
      exact ⟨v, hvK, huv, by omega⟩
  -- Define `owner` by strong recursion on `d = distU u`!
  let ownerStep : (d : ℕ) → (∀ m < d, ℕ → Fin k) → ℕ → Fin k := fun d rec u =>
    if hu : u ∈ K then
      if h0 : d = 0 then
        if hu0 : u ∈ U0 then (Finset.mem_biUnion.mp hu0).choose else i0
      else
        if hd : distU u = d then
          let h := hstep_down u hu (by omega)
          rec (d - 1) (by omega) h.choose
        else i0
    else i0
  let ownerAt : ℕ → ℕ → Fin k := WellFounded.fix Nat.lt_wfRel.wf ownerStep
  let owner : ℕ → Fin k := fun u => ownerAt (distU u) u
  have howner_B0 : ∀ i u, u ∈ B0 i → owner u = i := by
    intro i u hu
    have hu0 : u ∈ U0 := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩
    have huK : u ∈ K := hU0_sub_K hu0
    have hd0 : distU u = 0 := (hdistU_zero_iff u huK).mpr hu0
    dsimp only [owner, ownerAt]; rw [hd0, WellFounded.fix_eq]
    simp only [ownerStep, huK, ↓reduceDIte, hu0]
    have hspec := (Finset.mem_biUnion.mp hu0).choose_spec.2
    by_contra hne
    exact Finset.disjoint_left.mp (hB0_disj _ i hne) hspec hu
  let P : Fin k → Finset ℕ := fun i => K.filter fun u => owner u = i
  have hP_iff : ∀ i u, u ∈ P i ↔ u ∈ K ∧ owner u = i := fun i u => Finset.mem_filter
  have hB0_sub_P : ∀ i, B0 i ⊆ P i := fun i u hu =>
    (hP_iff i u).mpr ⟨hU0_sub_K (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩), howner_B0 i u hu⟩
  have howner_step : ∀ u (hu : u ∈ K) (hpos : 0 < distU u),
      let v := (hstep_down u hu hpos).choose
      v ∈ K ∧ G.adj.Adj u v ∧ distU v = distU u - 1 ∧ owner u = owner v := by
    intro u hu hpos
    have hsp := (hstep_down u hu hpos).choose_spec
    refine ⟨hsp.1, hsp.2.1, hsp.2.2, ?_⟩
    dsimp only [owner, ownerAt]
    conv_lhs => rw [WellFounded.fix_eq]
    simp only [ownerStep, hu, show distU u ≠ 0 by omega, ↓reduceDIte]
    rw [hsp.2.2]
  have hP_conn : ∀ i, G.IsConnectedSet (P i : Set ℕ) := by
    intro i
    obtain ⟨⟨w₀, hw₀⟩⟩ := (hB0_conn i).nonempty
    have hw₀P : w₀ ∈ P i := hB0_sub_P i hw₀
    have hB0_reach : ∀ a (ha : a ∈ B0 i) b (hb : b ∈ B0 i),
        (G.adj.induce (P i : Set ℕ)).Reachable ⟨a, hB0_sub_P i ha⟩ ⟨b, hB0_sub_P i hb⟩ := by
      intro a ha b hb
      obtain ⟨w⟩ := (hB0_conn i).preconnected ⟨a, ha⟩ ⟨b, hb⟩
      let f : (G.adj.induce (B0 i : Set ℕ)) →g (G.adj.induce (P i : Set ℕ)) :=
        ⟨fun z => ⟨z.1, hB0_sub_P i z.2⟩, fun h => h⟩
      exact ⟨w.map f⟩
    have hreach_w0 : ∀ d u (huP : u ∈ P i), distU u = d →
        (G.adj.induce (P i : Set ℕ)).Reachable ⟨u, huP⟩ ⟨w₀, hw₀P⟩ := by
      intro d
      induction d with
      | zero =>
        intro u huP hd0
        obtain ⟨huK, hou⟩ := (hP_iff i u).mp huP
        have hu0 : u ∈ U0 := (hdistU_zero_iff u huK).mp hd0
        obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp hu0
        have hji : j = i := (howner_B0 j u huj).symm.trans hou
        subst hji
        exact hB0_reach u huj w₀ hw₀
      | succ d ih =>
        intro u huP hd
        obtain ⟨huK, hou⟩ := (hP_iff i u).mp huP
        have hpos : 0 < distU u := by omega
        obtain ⟨hvK, huv, hdv, hov⟩ := howner_step u huK hpos
        set v := (hstep_down u huK hpos).choose
        have hvP : v ∈ P i := (hP_iff i v).mpr ⟨hvK, hov.symm.trans hou⟩
        have hstep_adj : (G.adj.induce (P i : Set ℕ)).Adj ⟨u, huP⟩ ⟨v, hvP⟩ := huv
        exact hstep_adj.reachable.trans (ih v hvP (by omega))
    refine { nonempty := ⟨⟨w₀, hw₀P⟩⟩, preconnected := fun a b =>
      (hreach_w0 (distU a.1) a.1 a.2 rfl).trans (hreach_w0 (distU b.1) b.1 b.2 rfl).symm }
  refine ⟨P, owner, hB0_sub_P, fun i u hu => ((hP_iff i u).mp hu).1, hP_conn, ?_, ?_, hP_iff⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    exact hij (((hP_iff i u).mp hui).2.symm.trans ((hP_iff j u).mp huj).2)
  · intro u hu; exact (hP_iff (owner u) u).mpr ⟨hu, rfl⟩

/-- Variant of `extend_to_spanning_partition` on a connected induced subgraph `G[S]` with nonempty
seed set `R ⊆ S`: assigns every `u ∈ S` to some `r ∈ R` so each fiber `F r` is connected in `G[S]`
and `F r ∩ R = {r}`. -/
private lemma partition_connected_to_seeds {G : Graph} {S R : Finset ℕ}
    (hRS : R ⊆ S) (hR_ne : R.Nonempty) (hS_conn : G.IsConnectedSet (S : Set ℕ)) :
    ∃ owner : ℕ → ℕ,
      (∀ u ∈ S, owner u ∈ R) ∧
      (∀ r ∈ R, owner r = r) ∧
      (∀ r ∈ R, G.IsConnectedSet ((S.filter fun u => owner u = r) : Set ℕ)) := by
  classical
  have hhas : ∀ u (hu : u ∈ S), ∃ d : ℕ, ∃ r : S, r.1 ∈ R ∧
      ∃ p : (G.adj.induce (S : Set ℕ)).Walk ⟨u, hu⟩ r, p.length = d := by
    intro u hu
    obtain ⟨r₀, hr₀⟩ := hR_ne
    obtain ⟨p⟩ := hS_conn.preconnected ⟨u, hu⟩ ⟨r₀, hRS hr₀⟩
    exact ⟨p.length, ⟨r₀, hRS hr₀⟩, hr₀, p, rfl⟩
  let distR (u : ℕ) : ℕ := if hu : u ∈ S then Nat.find (hhas u hu) else 0
  have hdistR_spec : ∀ u (hu : u ∈ S), ∃ r : S, r.1 ∈ R ∧
      ∃ p : (G.adj.induce (S : Set ℕ)).Walk ⟨u, hu⟩ r, p.length = distR u := fun u hu => by
    simp only [distR, hu, ↓reduceDIte]; exact Nat.find_spec (hhas u hu)
  have hdistR_min : ∀ u (hu : u ∈ S) {r : S} (hr : r.1 ∈ R)
      (p : (G.adj.induce (S : Set ℕ)).Walk ⟨u, hu⟩ r), distR u ≤ p.length := fun u hu r hr p => by
    simp only [distR, hu, ↓reduceDIte]; exact Nat.find_min' (hhas u hu) ⟨r, hr, p, rfl⟩
  have hdistR_zero : ∀ u (hu : u ∈ S), distR u = 0 ↔ u ∈ R := by
    intro u hu
    constructor
    · intro h0
      obtain ⟨r, hr, p, hp⟩ := hdistR_spec u hu
      rw [h0] at hp
      cases p with
      | nil => exact hr
      | cons _ _ => simp at hp
    · intro huR
      have hle := hdistR_min u hu (r := ⟨u, hu⟩) huR SimpleGraph.Walk.nil
      simp only [SimpleGraph.Walk.length_nil] at hle; omega
  have hstep : ∀ u (hu : u ∈ S), 0 < distR u →
      ∃ v ∈ S, G.adj.Adj u v ∧ distR v = distR u - 1 := by
    intro u hu hpos
    obtain ⟨r, hr, p, hp⟩ := hdistR_spec u hu
    cases p with
    | nil => simp at hp; omega
    | @cons _ v _ huv rest =>
      have hle1 : distR v.1 ≤ distR u - 1 := by
        have h := hdistR_min v.1 v.2 hr rest
        simp only [SimpleGraph.Walk.length_cons] at hp; omega
      have hle2 : distR u ≤ distR v.1 + 1 := by
        obtain ⟨r', hr', p', hp'⟩ := hdistR_spec v.1 v.2
        have h := hdistR_min u hu hr' (SimpleGraph.Walk.cons huv p')
        simp only [SimpleGraph.Walk.length_cons, hp'] at h; exact h
      exact ⟨v.1, v.2, huv, by omega⟩
  let ownerStep : (d : ℕ) → (∀ m < d, ℕ → ℕ) → ℕ → ℕ := fun d rec u =>
    if hu : u ∈ S then
      if h0 : d = 0 then u
      else if hd : distR u = d then
        rec (d - 1) (by omega) (hstep u hu (by omega)).choose
      else u
    else u
  let ownerAt : ℕ → ℕ → ℕ := WellFounded.fix Nat.lt_wfRel.wf ownerStep
  let owner : ℕ → ℕ := fun u => ownerAt (distR u) u
  have howner_R : ∀ r ∈ R, owner r = r := by
    intro r hr
    have hrS : r ∈ S := hRS hr
    have hd0 : distR r = 0 := (hdistR_zero r hrS).mpr hr
    dsimp only [owner, ownerAt]; rw [hd0, WellFounded.fix_eq]
    simp [ownerStep, hrS]
  have howner_step : ∀ u (hu : u ∈ S) (hpos : 0 < distR u),
      let v := (hstep u hu hpos).choose
      v ∈ S ∧ G.adj.Adj u v ∧ distR v = distR u - 1 ∧ owner u = owner v := by
    intro u hu hpos
    have hsp := (hstep u hu hpos).choose_spec
    refine ⟨hsp.1, hsp.2.1, hsp.2.2, ?_⟩
    dsimp only [owner, ownerAt]
    conv_lhs => rw [WellFounded.fix_eq]
    simp only [ownerStep, hu, show distR u ≠ 0 by omega, ↓reduceDIte]
    rw [hsp.2.2]
  have howner_mem : ∀ d u, u ∈ S → distR u = d → owner u ∈ R := by
    intro d
    induction d with
    | zero =>
      intro u hu hd0
      have huR : u ∈ R := (hdistR_zero u hu).mp hd0
      rw [howner_R u huR]; exact huR
    | succ d ih =>
      intro u hu hd
      obtain ⟨hvS, _, hdv, hov⟩ := howner_step u hu (by omega)
      rw [hov]; exact ih _ hvS (by omega)
  have hreach : ∀ r (hr : r ∈ R) d u (hu : u ∈ S.filter fun x => owner x = r), distR u = d →
      (G.adj.induce ((S.filter fun x => owner x = r) : Set ℕ)).Reachable
        ⟨u, hu⟩ ⟨r, Finset.mem_filter.mpr ⟨hRS hr, howner_R r hr⟩⟩ := by
    intro r hr d
    induction d with
    | zero =>
      intro u hu hd0
      obtain ⟨huS, hor⟩ := Finset.mem_filter.mp hu
      have huR : u ∈ R := (hdistR_zero u huS).mp hd0
      have hur : u = r := (howner_R u huR).symm.trans hor
      subst hur; exact .refl _
    | succ d ih =>
      intro u hu hd
      obtain ⟨huS, hor⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, huv, hdv, hov⟩ := howner_step u huS (by omega)
      set v := (hstep u huS (by omega)).choose
      have hvF : v ∈ S.filter fun x => owner x = r := Finset.mem_filter.mpr ⟨hvS, hov.symm.trans hor⟩
      have hadj : (G.adj.induce ((S.filter fun x => owner x = r) : Set ℕ)).Adj ⟨u, hu⟩ ⟨v, hvF⟩ := huv
      exact hadj.reachable.trans (ih v hvF (by omega))
  refine ⟨owner, fun u hu => howner_mem (distR u) u hu rfl, howner_R, fun r hr => ?_⟩
  have hrF : r ∈ S.filter fun x => owner x = r := Finset.mem_filter.mpr ⟨hRS hr, howner_R r hr⟩
  exact { nonempty := ⟨⟨r, hrF⟩⟩, preconnected := fun a b =>
    (hreach r hr (distR a.1) a.1 a.2 rfl).trans (hreach r hr (distR b.1) b.1 b.2 rfl).symm }

/-- Any graph `I` that is a minor of a graph `G_M` embedded in a closed map `M` with
`2 - M.eulerChar ≤ g` and whose vertices are covered by the radius-2 neighborhoods of at most
`v + 1` centers cannot have `I.TreewidthGt (planarForcingBound (apexGridExclN g v))`
(the apex-grid exclusion step of Lemma 14.1). -/
private theorem indexGraph_not_treewidthGt {I G_M : Graph} {M : Map} {g v : ℕ}
    (hM : M.IsClosed) (hgen : 2 - M.eulerChar ≤ (g : ℤ))
    (hemb : G_M.EmbedsInMap M) (hI_valid : I.IsValid) (hI_min : I.HasMinor G_M)
    (Centers : Finset ℕ) (_hC_sub : Centers ⊆ Finset.range I.n) (hC_card : Centers.card ≤ v + 1)
    (hcover : ∀ u < I.n, ∃ c ∈ Centers,
      u = c ∨ I.adj.Adj c u ∨ ∃ y < I.n, I.adj.Adj c y ∧ I.adj.Adj y u) :
    ¬ I.TreewidthGt (planarForcingBound (apexGridExclN g v)) := by
  classical
  intro htw
  let n := apexGridExclN g v
  have hn4 : 4 ≤ n := le_max_left _ _
  have hn_big : 13 * (v + 1 + 6 * g) < n := by
    have : 13 * (v + 1 + 6 * g) + 1 ≤ n := le_max_right _ _
    omega
  -- Step 1: Leaf-Seymour gives a `triangulationT n` minor model `MT` in `I`!
  have hTn_min : (triangulationT n).HasMinor I :=
    leaf_seymour (triangulationT n) I (triangulationT_isSimple n)
      (triangulationT_planar (by omega)) hI_valid htw
  obtain ⟨MT, hMT⟩ := hTn_min
  -- Step 2: Extend `MT` to a spanning connected partition `P : Fin n → Finset ℕ` of the component `K`!
  let B0 : Fin n → Finset ℕ := fun i => (MT.branch.getD i.1 []).toFinset
  have hB0_sub : ∀ i, ∀ u ∈ B0 i, u < I.n := fun i u hu =>
    hMT.2.2.1 i.1 i.2 u (List.mem_toFinset.mp hu)
  have hB0_conn : ∀ i, I.IsConnectedSet (B0 i : Set ℕ) := fun i => by
    have heq : (B0 i : Set ℕ) = MT.branchSet i.1 := by ext u; simp [B0, MinorModel.branchSet]
    rw [heq]; exact hMT.2.2.2.1 i.1 i.2
  have hB0_disj : ∀ i j, i ≠ j → Disjoint (B0 i) (B0 j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro u hu hv
    exact Set.disjoint_left.mp (hMT.2.2.2.2.1 i.1 i.2 j.1 j.2 (Fin.val_ne_of_ne hij))
      (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv)
  let U0 : Finset ℕ := Finset.univ.biUnion B0
  let K : Finset ℕ := (Finset.range I.n).filter fun u => ∃ w ∈ U0, I.adj.Reachable u w
  obtain ⟨P, owner, hB0_P, hP_K, hP_conn, hP_disj, hK_owner, hP_iff⟩ :=
    extend_to_spanning_partition hI_valid (by omega : 0 < n) B0 hB0_sub hB0_conn hB0_disj
  have hP_sub : ∀ i, ∀ u ∈ P i, u < I.n := fun i u hu =>
    Finset.mem_range.mp (Finset.mem_filter.mp (hP_K i hu)).1
  -- Step 3: Build the simple spanning quotient `Q` of `I[K]` on `Fin n`!
  obtain ⟨Q, hQn, hQ_simple, hQ_min_I, hQ_adj⟩ :=
    exists_simple_quotient_minor hI_valid P hP_sub hP_conn hP_disj
  -- `triangulationT n` is a spanning subgraph of `Q` (`adj` monotone)!
  have hTn_le_Q : ∀ a b : Fin n, (triangulationT n).adj.Adj a.1 b.1 → Q.adj.Adj a.1 b.1 := by
    intro a b hab
    obtain ⟨hne, e, he, hJ⟩ := hab
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hIm, p, hp, q, hq, hjoin⟩ := hMT.2.2.2.2.2 ⟨j, hj⟩
    change p ∈ MT.branchSet ((triangulationT n).edges[j]'hj).1 at hp
    change q ∈ MT.branchSet ((triangulationT n).edges[j]'hj).2 at hq
    have hpq_ne : p ≠ q := by
      have hev := (triangulationT_isSimple n).1 _ (List.getElem_mem hj)
      have hne_e := (triangulationT_isSimple n).2.1 _ (List.getElem_mem hj)
      exact fun heq => Set.disjoint_left.mp (hMT.2.2.2.2.1 _ hev.1 _ hev.2 hne_e) hp (heq ▸ hq)
    have hIadj : I.adj.Adj p q := ⟨hpq_ne, I.edge ⟨MT.edge.getD j 0, hIm⟩, List.getElem_mem hIm, hjoin⟩
    rw [hQ_adj a b]
    refine ⟨fun h => hne (congrArg Fin.val h), ?_⟩
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨p, hB0_P a (List.mem_toFinset.mpr (by rwa [← h1])),
        q, hB0_P b (List.mem_toFinset.mpr (by rwa [← h2])), hIadj⟩
    · exact ⟨q, hB0_P a (List.mem_toFinset.mpr (by rwa [← h2])),
        p, hB0_P b (List.mem_toFinset.mpr (by rwa [← h1])), hIadj.symm⟩
  have hQ_conn : Q.IsConnectedSet (Set.Iio Q.n) := by
    rw [hQn]
    have hTc := triangulationT_connected (by omega : 1 ≤ n)
    refine { nonempty := hTc.nonempty, preconnected := fun a b => ?_ }
    obtain ⟨w⟩ := hTc.preconnected a b
    exact ⟨w.map ⟨id, fun {x y} hxy => hTn_le_Q ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ hxy⟩⟩
  -- Step 4: Euler edge bound on `Q.HasMinor G_M`!
  have hQ_min_GM : Q.HasMinor G_M := Graph.HasMinor.trans hQ_simple.1 hQ_min_I hI_min
  have hEuler := euler_edge_bound_of_map_minor hQ_simple (by omega) hQ_conn hM hemb hQ_min_GM
  -- Count extra undirected edges of `Q` not in `triangulationT n`: at most `3 * g`!
  let edgeSet (G : Graph) : Finset (Sym2 ℕ) := (G.edges.map fun e => s(e.1, e.2)).toFinset
  have hcard_es : ∀ G : Graph, G.IsSimple → (edgeSet G).card = G.m := fun G hGs => by
    unfold edgeSet; rw [List.toFinset_card_of_nodup hGs.2.2, List.length_map]; rfl
  have hTn_es_sub : edgeSet (triangulationT n) ⊆ edgeSet Q := by
    intro s hs
    simp only [edgeSet, List.mem_toFinset, List.mem_map] at hs ⊢
    obtain ⟨e, he, rfl⟩ := hs
    have hev := (triangulationT_isSimple n).1 e he
    have hne := (triangulationT_isSimple n).2.1 e he
    have hadj : Q.adj.Adj e.1 e.2 :=
      hTn_le_Q ⟨e.1, hev.1⟩ ⟨e.2, hev.2⟩ ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨_, e', he', hJ⟩ := hadj
    refine ⟨e', he', ?_⟩
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
  let extraEdges : Finset (Sym2 ℕ) := edgeSet Q \ edgeSet (triangulationT n)
  have hextra_card : extraEdges.card ≤ 3 * g := by
    have hsub_card : extraEdges.card = (edgeSet Q).card - (edgeSet (triangulationT n)).card := by
      dsimp only [extraEdges]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTn_es_sub]
    have hcardQ := hcard_es Q hQ_simple
    have hcardT := hcard_es (triangulationT n) (triangulationT_isSimple n)
    have hTm := triangulationT_m_eq hn4
    have hle : (triangulationT n).m ≤ Q.m := by
      rw [← hcardT, ← hcardQ]; exact Finset.card_le_card hTn_es_sub
    omega
  -- Collect all endpoints of `extraEdges` (`≤ 6 * g`) and owner images of `Centers ∩ K` (`≤ v + 1`)!
  let extraVerts : Finset ℕ := (Finset.range n).filter fun x =>
    ∃ y < n, s(x, y) ∈ extraEdges
  have hextraVerts_card : extraVerts.card ≤ 2 * extraEdges.card := by
    -- Each undirected edge `s(a, b) ∈ extraEdges` contributes at most 2 endpoints `{a, b}`!
    let pairOf (s : Sym2 ℕ) : Finset ℕ :=
      if h : ∃ e ∈ Q.edges, s(e.1, e.2) = s then
        {(h.choose).1, (h.choose).2}
      else ∅
    have hpair_le : ∀ s ∈ extraEdges, (pairOf s).card ≤ 2 := fun s _ => by
      dsimp only [pairOf]; split_ifs
      · exact Finset.card_le_two
      · simp
    have hsub : extraVerts ⊆ extraEdges.biUnion pairOf := by
      intro x hx
      obtain ⟨_, y, _, hxy⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_biUnion.mpr ⟨s(x, y), hxy, ?_⟩
      have hmemQ : s(x, y) ∈ edgeSet Q := (Finset.mem_sdiff.mp hxy).1
      simp only [edgeSet, List.mem_toFinset, List.mem_map] at hmemQ
      have hex : ∃ e ∈ Q.edges, s(e.1, e.2) = s(x, y) := hmemQ
      simp only [pairOf, hex, ↓reduceDIte]
      have hspec := hex.choose_spec.2
      rw [Sym2.eq_iff] at hspec
      rcases hspec with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [Finset.mem_insert]; exact Or.inl h1.symm
      · rw [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr h2.symm
    calc extraVerts.card ≤ (extraEdges.biUnion pairOf).card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ extraEdges, (pairOf s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ extraEdges, 2 := Finset.sum_le_sum hpair_le
      _ = 2 * extraEdges.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let centerImgs : Finset ℕ := (Centers.filter fun c => c ∈ K).image fun c => (owner c).1
  have hcenterImgs_card : centerImgs.card ≤ v + 1 :=
    le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) hC_card)
  let S : Finset ℕ := centerImgs ∪ extraVerts
  have hS_card : S.card ≤ v + 1 + 6 * g := by
    calc S.card ≤ centerImgs.card + extraVerts.card := Finset.card_union_le _ _
      _ ≤ (v + 1) + 2 * extraEdges.card := Nat.add_le_add hcenterImgs_card hextraVerts_card
      _ ≤ v + 1 + 6 * g := by omega
  -- Helper: any edge of `Q` is either in `triangulationT n` or both its endpoints lie in `extraVerts`!
  have hQ_edge_cases : ∀ a b : Fin n, Q.adj.Adj a.1 b.1 →
      (triangulationT n).adj.Adj a.1 b.1 ∨ (a.1 ∈ extraVerts ∧ b.1 ∈ extraVerts) := by
    intro a b hab
    obtain ⟨hne, e, he, hJ⟩ := hab
    have hs_in_Q : s(a.1, b.1) ∈ edgeSet Q := by
      simp only [edgeSet, List.mem_toFinset, List.mem_map]
      refine ⟨e, he, ?_⟩
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    by_cases hsT : s(a.1, b.1) ∈ edgeSet (triangulationT n)
    · left
      simp only [edgeSet, List.mem_toFinset, List.mem_map] at hsT
      obtain ⟨e', he', hsym⟩ := hsT
      refine ⟨hne, e', he', ?_⟩
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · right
      have hsex : s(a.1, b.1) ∈ extraEdges := Finset.mem_sdiff.mpr ⟨hs_in_Q, hsT⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.2, b.1, b.2, hsex⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.2, a.1, a.2, Sym2.eq_swap ▸ hsex⟩⟩
  -- Step 5: Every `x < n` lies in the radius-2 ball in `triangulationT n` of some `c ∈ S`!
  let ball2 (c : ℕ) : Finset ℕ := (Finset.range n).filter fun x =>
    x = c ∨ (triangulationT n).adj.Adj c x ∨
      ∃ y, (triangulationT n).adj.Adj c y ∧ (triangulationT n).adj.Adj y x
  have hcover_Tn : Finset.range n ⊆ S.biUnion ball2 := by
    intro x hx
    have hx_lt : x < n := Finset.mem_range.mp hx
    let xi : Fin n := ⟨x, hx_lt⟩
    obtain ⟨⟨u, huP⟩⟩ := (hP_conn xi).nonempty
    have huK : u ∈ K := hP_K xi huP
    have hou : owner u = xi := ((hP_iff xi u).mp huP).2
    have hu_lt : u < I.n := Finset.mem_range.mp (Finset.mem_filter.mp huK).1
    -- Project `u`'s length-≤ 2 path from `c ∈ Centers` in `I` to `Q`!
    obtain ⟨c, hcC, hcu⟩ := hcover u hu_lt
    -- Any vertex reachable from `u ∈ K` in `I` also belongs to `K`!
    have hK_step : ∀ {p q : ℕ}, q ∈ K → I.adj.Adj p q → p ∈ K := by
      intro p q hq hpq
      obtain ⟨_, w, hw, hreach⟩ := Finset.mem_filter.mp hq
      have hp_lt : p < I.n := by
        obtain ⟨_, e, he, hJ⟩ := hpq
        have hev := hI_valid e he
        rcases hJ with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hev.1; exact hev.2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, w, hw, hpq.reachable.trans hreach⟩
    have howner_adj : ∀ {p q : ℕ} (hp : p ∈ K) (hq : q ∈ K), I.adj.Adj p q →
        owner p = owner q ∨ Q.adj.Adj (owner p).1 (owner q).1 := by
      intro p q hp hq hpq
      by_cases heq : owner p = owner q
      · exact Or.inl heq
      · right; exact (hQ_adj (owner p) (owner q)).mpr ⟨heq, p, hK_owner p hp, q, hK_owner q hq, hpq⟩
    rcases hcu with rfl | hcu_adj | ⟨y, _, hcy, hyu⟩
    · -- Distance 0: `c = u ∈ K`, so `x = (owner u).1 ∈ centerImgs ⊆ S`!
      have hxS : x ∈ S := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hcC, huK⟩, by rw [hou]⟩)
      exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
    · -- Distance 1: `c — u`, so `c ∈ K`, and `owner c = xi` or `Q.adj (owner c) xi`!
      have hcK : c ∈ K := hK_step huK hcu_adj
      have hcS : (owner c).1 ∈ S := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hcK⟩, rfl⟩)
      rcases howner_adj hcK huK hcu_adj with heq | hqadj
      · rw [hou] at heq
        exact Finset.mem_biUnion.mpr ⟨(owner c).1, hcS,
          Finset.mem_filter.mpr ⟨hx, Or.inl (congrArg Fin.val heq.symm)⟩⟩
      · rw [hou] at hqadj
        rcases hQ_edge_cases (owner c) xi hqadj with hT | ⟨_, hx_ex⟩
        · exact Finset.mem_biUnion.mpr ⟨(owner c).1, hcS,
            Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inl hT)⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_right _ hx_ex,
            Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
    · -- Distance 2: `c — y — u`, so `y, c ∈ K`!
      have hyK : y ∈ K := hK_step huK hyu
      have hcK : c ∈ K := hK_step hyK hcy
      have hcS : (owner c).1 ∈ S := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hcK⟩, rfl⟩)
      rcases howner_adj hyK huK hyu with hyu_eq | hyu_q
      · -- `owner y = xi`, collapses to distance ≤ 1 from `owner c`!
        rw [hou] at hyu_eq
        rcases howner_adj hcK hyK hcy with hcy_eq | hcy_q
        · rw [hyu_eq] at hcy_eq
          exact Finset.mem_biUnion.mpr ⟨(owner c).1, hcS,
            Finset.mem_filter.mpr ⟨hx, Or.inl (congrArg Fin.val hcy_eq.symm)⟩⟩
        · rw [hyu_eq] at hcy_q
          rcases hQ_edge_cases (owner c) xi hcy_q with hT | ⟨_, hx_ex⟩
          · exact Finset.mem_biUnion.mpr ⟨(owner c).1, hcS,
              Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inl hT)⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_right _ hx_ex,
              Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
      · -- `Q.adj (owner y) xi`!
        rw [hou] at hyu_q
        rcases hQ_edge_cases (owner y) xi hyu_q with hT2 | ⟨_, hx_ex⟩
        · -- Second edge `(owner y, xi)` is in `T_n`; inspect first edge `(owner c, owner y)`!
          rcases howner_adj hcK hyK hcy with hcy_eq | hcy_q
          · rw [← hcy_eq] at hT2
            exact Finset.mem_biUnion.mpr ⟨(owner c).1, hcS,
              Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inl hT2)⟩⟩
          · rcases hQ_edge_cases (owner c) (owner y) hcy_q with hT1 | ⟨_, hy_ex⟩
            · exact Finset.mem_biUnion.mpr ⟨(owner c).1, hcS,
                Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inr ⟨(owner y).1, hT1, hT2⟩)⟩⟩
            · exact Finset.mem_biUnion.mpr ⟨(owner y).1, Finset.mem_union_right _ hy_ex,
                Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inl hT2)⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_right _ hx_ex,
            Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
  -- Step 6: Counting contradiction!
  have hcount : n ≤ 13 * S.card := by
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ ≤ (S.biUnion ball2).card := Finset.card_le_card hcover_Tn
      _ ≤ ∑ c ∈ S, (ball2 c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S, 13 := Finset.sum_le_sum fun c _ => triangulationT_ball2_card_le n c
      _ = 13 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-! ## Section 6: Proof of the apex-grid exclusion step of Lemma 14.1 (`apexGridExclusion_simple`)
-/

private lemma list_getD_eq {α : Type*} (l : List α) (k : ℕ) (d : α) (hk : k < l.length) :
    l.getD k d = l[k]'hk := by
  simp [List.getD, hk]

/-- Phase 1 of the apex-grid exclusion step of Lemma 14.1: given an apex-free almost embedding `E`
of `(J, V)` with genus `≤ g`, at most `v` vortices, and vortex bag size `≤ w ≥ 1`, add a wheel (hub
+ spokes + rim) inside each nonempty vortex face to obtain a closed map `M_I` of the same Euler
characteristic, its canonical map graph `G_M`, disjoint `HubVerts` (`≤ v`) and `RimVerts` (each rim
vertex adjacent to a hub), and vertex bags `bagOf` (`≤ w`, empty on hubs, `≤ 1` off rims) whose
vertex supports `SuppV u = { z < G_M.n | u ∈ bagOf z }` are connected in `G_M` and preserve edges of
`J`. -/
private theorem exists_surface_bag_model {J : SimpleGraph ℕ} {V : Finset ℕ} {E : AlmostEmbedding}
    {g v w : ℕ}
    (hE : E.IsAlmostEmbedding J V) (hapex : E.apex = [])
    (hgen : 2 - E.map.eulerChar ≤ (g : ℤ))
    (hv : E.vortices.length ≤ v) (hw_pos : 1 ≤ w)
    (hw : ∀ W ∈ E.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ w) :
    ∃ (M_I : Map) (G_M : Graph) (HubVerts RimVerts : Finset ℕ) (bagOf : ℕ → Finset ℕ)
      (SuppV : ℕ → Finset ℕ),
      M_I.IsClosed ∧
      2 - M_I.eulerChar ≤ (g : ℤ) ∧
      G_M.IsValid ∧
      G_M.EmbedsInMap M_I ∧
      (∀ z ∈ HubVerts, z < G_M.n) ∧
      (∀ z ∈ RimVerts, z < G_M.n) ∧
      HubVerts.card ≤ v ∧
      Disjoint HubVerts RimVerts ∧
      (∀ r ∈ RimVerts, ∃ h ∈ HubVerts, G_M.adj.Adj h r) ∧
      (∀ z ∈ HubVerts, bagOf z = ∅) ∧
      (∀ z, (bagOf z).card ≤ w) ∧
      (∀ z, z ∉ RimVerts → (bagOf z).card ≤ 1) ∧
      (∀ u, SuppV u = (Finset.range G_M.n).filter fun z => u ∈ bagOf z) ∧
      (∀ u ∈ V, G_M.IsConnectedSet (SuppV u : Set ℕ)) ∧
      (∀ u v, J.Adj u v → ∃ a ∈ SuppV u, ∃ b ∈ SuppV v, a = b ∨ G_M.adj.Adj a b) := by
  classical
  obtain ⟨hMapValid, _, hNodeV, hBaseAdj, hVortSub, hCovV, hCovE, hVortDisj, hSites, hPD,
    hApp, hFaceDisj⟩ := hE
  have hlab_eq : ∀ a b : Fin E.map.F, E.map.SameVertex a b → E.map.lab a = E.map.lab b :=
    fun a b hab => eqvGen_cls_eq E.map.lab (fun p q hpq => by
      rcases hpq with rfl | rfl
      · exact (hMapValid.1.2.1 p).1.symm
      · exact (hMapValid.1.2.1 p).2.symm) (Map.sameVertex_iff_eqvGen.mp hab)
  -- 1. Extract face flags and strictly increasing vertex corner positions for all vortices.
  let m := E.vortices.length
  let vort (i : Fin m) : Vortex := E.vortices[i.1]'i.2
  have hvort_mem : ∀ i : Fin m, vort i ∈ E.vortices := fun i => List.getElem_mem i.2
  have hApp_fin : ∀ i : Fin m, ∃ (x : Fin E.map.F),
      E.map.SameFace ⟨(vort i).face, (hApp _ (hvort_mem i)).choose⟩ x ∧
      ∃ pos : Fin (vort i).sites.length → ℕ, StrictMono pos ∧
        (∀ j, pos j < E.map.faceLength x) ∧
        ∀ j, E.map.lab (E.map.faceStep^[pos j] x) = some ((vort i).sites[j.1]'j.2) := fun i =>
    (hApp _ (hvort_mem i)).choose_spec
  let fV : Fin m → Fin E.map.F := fun i => (hApp_fin i).choose
  let posV : ∀ i : Fin m, Fin (vort i).sites.length → ℕ :=
    fun i => (hApp_fin i).choose_spec.2.choose
  have hfV_sf : ∀ i : Fin m,
      E.map.SameFace ⟨(vort i).face, (hApp _ (hvort_mem i)).choose⟩ (fV i) :=
    fun i => (hApp_fin i).choose_spec.1
  have hposV_mono : ∀ i, StrictMono (posV i) := fun i => (hApp_fin i).choose_spec.2.choose_spec.1
  have hposV_lt : ∀ i j, posV i j < E.map.faceLength (fV i) :=
    fun i j => (hApp_fin i).choose_spec.2.choose_spec.2.1 j
  have hposV_lab : ∀ i j,
      E.map.lab (E.map.faceStep^[posV i j] (fV i)) = some ((vort i).sites[j.1]'j.2) :=
    fun i j => (hApp_fin i).choose_spec.2.choose_spec.2.2 j
  have hfV_disj : ∀ i j : Fin m, i ≠ j → ¬ E.map.SameFace (fV i) (fV j) := fun i j hij h =>
    hFaceDisj i j hij _ _ ((hfV_sf i).trans (h.trans (hfV_sf j).symm))
  -- 2. Insert all vortex wheels into `E.map.toMap` → closed map `M_I` with `eulerChar = E.map.eulerChar`!
  obtain ⟨M_I, emb, hubF, spokeF, rimF, hMI_closed, hMI_euler, hemb_sv, hemb_t0,
    hhub_ne_old, hhub_disj, hspoke, hrim⟩ :=
    addAllVortexWheels m hMapValid.1.1 fV hfV_disj
      (fun i => (vort i).sites.length) posV hposV_mono hposV_lt
  -- 3. Form the canonical graph `G_M` embedded in `M_I`!
  obtain ⟨G_M, toV, hGM_valid, htoV_bij, hGM_emb, hGM_edge⟩ := exists_mapGraph hMI_closed
  -- Helper: canonical vertex index `< G_M.n` of a flag in `M_I`.
  let vOf (z : Fin M_I.F) : ℕ := (toV (Quot.mk M_I.vStep z)).1
  have hvOf_lt : ∀ z, vOf z < G_M.n := fun z => (toV (Quot.mk M_I.vStep z)).2
  have hvOf_eq_iff : ∀ z₁ z₂, vOf z₁ = vOf z₂ ↔ M_I.SameVertex z₁ z₂ := fun z₁ z₂ =>
    ⟨fun h => htoV_bij.1 (Fin.ext h),
     fun h => congrArg (fun q => (toV q).1) h⟩
  have hvOf_adj : ∀ z : Fin M_I.F, ¬ M_I.SameVertex z (M_I.t0 z) →
      G_M.adj.Adj (vOf z) (vOf (M_I.t0 z)) := fun z hnl => hGM_edge z hnl
  -- 4. Identify `HubVerts` (`≤ v`), `RimVerts`, and `bagOf : ℕ → Finset ℕ` (`≤ w`) on `G_M`!
  let siteFlag (i : Fin m) (j : Fin (vort i).sites.length) : Fin E.map.F :=
    E.map.faceStep^[posV i j] (fV i)
  let siteVert (i : Fin m) (j : Fin (vort i).sites.length) : ℕ := vOf (emb (siteFlag i j))
  -- Uniqueness of `(i, j)` for any vertex `siteVert i j`!
  have hsite_unique : ∀ (i₁ : Fin m) (j₁ : Fin (vort i₁).sites.length)
      (i₂ : Fin m) (j₂ : Fin (vort i₂).sites.length),
      siteVert i₁ j₁ = siteVert i₂ j₂ → i₁ = i₂ ∧ j₁.1 = j₂.1 := by
    intro i₁ j₁ i₂ j₂ heq
    have hsv_old : E.map.SameVertex (siteFlag i₁ j₁) (siteFlag i₂ j₂) :=
      (hemb_sv _ _).mp ((hvOf_eq_iff _ _).mp heq)
    have hsite_eq : (vort i₁).sites[j₁.1]'j₁.2 = (vort i₂).sites[j₂.1]'j₂.2 := by
      have h := hlab_eq _ _ hsv_old
      rw [hposV_lab i₁ j₁, hposV_lab i₂ j₂] at h
      exact Option.some.inj h
    have hi : i₁ = i₂ := by
      by_contra hne
      have hm1 : (vort i₁).sites[j₁.1]'j₁.2 ∈ (vort i₁).verts :=
        ((hSites _ (hvort_mem i₁)).2 _).mp (List.getElem_mem j₁.2) |>.2
      have hm2 : (vort i₂).sites[j₂.1]'j₂.2 ∈ (vort i₂).verts :=
        ((hSites _ (hvort_mem i₂)).2 _).mp (List.getElem_mem j₂.2) |>.2
      exact hVortDisj i₁ i₂ hne _ hm1 (hsite_eq ▸ hm2)
    subst hi
    have hnd := (hSites _ (hvort_mem i₁)).1
    exact ⟨rfl, (List.Nodup.getElem_inj_iff hnd).mp hsite_eq⟩
  let HubVerts : Finset ℕ := (Finset.univ : Finset (Fin m)).biUnion fun i =>
    if hi : 1 ≤ (vort i).sites.length then {vOf (hubF i hi)} else ∅
  have hHub_sub : ∀ z ∈ HubVerts, z < G_M.n := by
    intro z hz
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
    split_ifs at hzi with hi
    · rw [Finset.mem_singleton] at hzi; subst hzi; exact hvOf_lt _
    · simp at hzi
  have hHub_card : HubVerts.card ≤ v := by
    calc HubVerts.card ≤ ∑ i : Fin m, (if hi : 1 ≤ (vort i).sites.length then ({vOf (hubF i hi)} : Finset ℕ) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      _ = m := by simp
      _ ≤ v := hv
  let RimVerts : Finset ℕ := (Finset.univ : Finset (Fin m)).biUnion fun i =>
    (Finset.univ : Finset (Fin (vort i).sites.length)).image fun j => siteVert i j
  have hRim_sub : ∀ z ∈ RimVerts, z < G_M.n := by
    intro z hz
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzi
    exact hvOf_lt _
  have hHub_disj_Rim : Disjoint HubVerts RimVerts := by
    rw [Finset.disjoint_left]
    intro z hzH hzR
    obtain ⟨i₁, _, hz1⟩ := Finset.mem_biUnion.mp hzH
    split_ifs at hz1 with hi₁
    · rw [Finset.mem_singleton] at hz1
      obtain ⟨i₂, _, hz2⟩ := Finset.mem_biUnion.mp hzR
      obtain ⟨j₂, _, h2⟩ := Finset.mem_image.mp hz2
      exact hhub_ne_old i₁ hi₁ (siteFlag i₂ j₂) ((hvOf_eq_iff _ _).mp (h2.trans hz1))
    · simp at hz1
  -- Every rim vertex `r ∈ RimVerts` is adjacent in `G_M` to its hub!
  have hRim_adj_Hub : ∀ r ∈ RimVerts, ∃ h ∈ HubVerts, G_M.adj.Adj h r := by
    intro r hr
    obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hri
    have hi : 1 ≤ (vort i).sites.length := by have := j.2; omega
    refine ⟨vOf (hubF i hi), Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
      simp only [hi, ↓reduceDIte, Finset.mem_singleton]⟩, ?_⟩
    obtain ⟨hs1, hs2⟩ := hspoke i j
    have hnl : ¬ M_I.SameVertex (spokeF i j) (M_I.t0 (spokeF i j)) := fun h =>
      hhub_ne_old i hi (siteFlag i j) (hs1.symm.trans (h.trans hs2))
    have hadj := hvOf_adj (spokeF i j) hnl
    have heq1 : vOf (spokeF i j) = siteVert i j := (hvOf_eq_iff _ _).mpr hs1
    have heq2 : vOf (M_I.t0 (spokeF i j)) = vOf (hubF i hi) := (hvOf_eq_iff _ _).mpr hs2
    rw [heq1, heq2] at hadj
    exact hadj.symm
  -- Define `bagOf z : Finset ℕ` for every `z < G_M.n`!
  have hbase_unique : ∀ (u : ℕ) (x y : Fin E.map.F),
      E.map.lab x = some u → E.map.lab y = some u → vOf (emb x) = vOf (emb y) := fun u x y hx hy =>
    (hvOf_eq_iff _ _).mpr ((hemb_sv x y).mpr (hMapValid.1.2.2 x y u hx hy))
  let bagOf (z : ℕ) : Finset ℕ :=
    if hsite : ∃ (i : Fin m) (j : Fin (vort i).sites.length), siteVert i j = z then
      ((vort hsite.choose).bags.getD hsite.choose_spec.choose.1 []).toFinset
    else if hnode : ∃ (x : Fin E.map.F) (u : ℕ), E.map.lab x = some u ∧ vOf (emb x) = z then
      {hnode.choose_spec.choose}
    else ∅
  have hbagOf_site : ∀ (i : Fin m) (j : Fin (vort i).sites.length),
      bagOf (siteVert i j) = ((vort i).bags.getD j.1 []).toFinset := by
    intro i j
    have hsite : ∃ (i' : Fin m) (j' : Fin (vort i').sites.length), siteVert i' j' = siteVert i j :=
      ⟨i, j, rfl⟩
    simp only [bagOf, hsite, ↓reduceDIte]
    obtain ⟨hi, hj⟩ := hsite_unique hsite.choose hsite.choose_spec.choose i j hsite.choose_spec.choose_spec
    rw [hj]
    exact congrArg (fun x : Fin m => ((vort x).bags.getD j.1 []).toFinset) hi
  have hbagOf_hub : ∀ z ∈ HubVerts, bagOf z = ∅ := by
    intro z hz
    have hns : ¬ ∃ (i : Fin m) (j : Fin (vort i).sites.length), siteVert i j = z := by
      rintro ⟨i, j, rfl⟩
      exact Finset.disjoint_left.mp hHub_disj_Rim hz
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    have hnn : ¬ ∃ (x : Fin E.map.F) (u : ℕ), E.map.lab x = some u ∧ vOf (emb x) = z := by
      rintro ⟨x, _, _, rfl⟩
      obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
      split_ifs at hzi with hi
      · rw [Finset.mem_singleton] at hzi
        exact hhub_ne_old i hi x ((hvOf_eq_iff _ _).mp hzi)
      · simp at hzi
    simp only [bagOf, hns, hnn, ↓reduceDIte]
  have hbagOf_card : ∀ z, (bagOf z).card ≤ w := by
    have hsite_card : ∀ (i' : Fin m) (j' : Fin (vort i').sites.length),
        ((vort i').bags.getD j'.1 []).toFinset.card ≤ w := by
      intro i' j'
      have hlen : (vort i').bags.length = (vort i').sites.length := (hPD _ (hvort_mem i')).1
      have hj_bag : j'.1 < (vort i').bags.length := by have := j'.2; omega
      rw [list_getD_eq _ _ _ hj_bag]
      exact hw _ (hvort_mem i') _ (List.getElem_mem hj_bag)
    intro z
    dsimp only [bagOf]
    split_ifs with hsite hnode
    · exact hsite_card hsite.choose hsite.choose_spec.choose
    · simp [hw_pos]
    · simp
  have hbagOf_offRim_card : ∀ z, z ∉ RimVerts → (bagOf z).card ≤ 1 := by
    intro z hz
    have hns : ¬ ∃ (i : Fin m) (j : Fin (vort i).sites.length), siteVert i j = z := by
      rintro ⟨i, j, rfl⟩
      exact hz (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    simp only [bagOf, hns, ↓reduceDIte]
    split_ifs <;> simp
  -- 5. Vertex supports `SuppV u := { z < G_M.n | u ∈ bagOf z }` are nonempty, connected, and
  -- preserve edges of `J`!
  let SuppV (u : ℕ) : Finset ℕ := (Finset.range G_M.n).filter fun z => u ∈ bagOf z
  have hmem_SuppV_base : ∀ (u : ℕ) (x : Fin E.map.F), E.map.lab x = some u →
      vOf (emb x) ∈ SuppV u := by
    intro u x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hvOf_lt _), ?_⟩
    by_cases hsite : ∃ (i : Fin m) (j : Fin (vort i).sites.length), siteVert i j = vOf (emb x)
    · obtain ⟨i, j, hEq⟩ := hsite
      rw [← hEq, hbagOf_site i j, List.mem_toFinset]
      have hsv_old : E.map.SameVertex (siteFlag i j) x :=
        (hemb_sv _ _).mp ((hvOf_eq_iff _ _).mp hEq)
      have hu_site : (vort i).sites[j.1]'j.2 = u := by
        have h := hlab_eq _ _ hsv_old
        rw [hposV_lab i j, hx] at h; exact Option.some.inj h
      rw [← hu_site]
      exact (hPD _ (hvort_mem i)).2.1 j
    · have hnode : ∃ (x' : Fin E.map.F) (u' : ℕ), E.map.lab x' = some u' ∧ vOf (emb x') = vOf (emb x) :=
        ⟨x, u, hx, rfl⟩
      simp only [bagOf, hsite, hnode, ↓reduceDIte, Finset.mem_singleton]
      have hsv_old : E.map.SameVertex hnode.choose x :=
        (hemb_sv _ _).mp ((hvOf_eq_iff _ _).mp hnode.choose_spec.choose_spec.2)
      have h := hlab_eq _ _ hsv_old
      rw [hnode.choose_spec.choose_spec.1, hx] at h
      exact (Option.some.inj h).symm
  have hbag_mem_verts : ∀ (i' : Fin m) (j' : Fin (vort i').sites.length) (u : ℕ),
      u ∈ (vort i').bags.getD j'.1 [] → u ∈ (vort i').verts := by
    intro i' j' u hub
    have hlen : (vort i').bags.length = (vort i').sites.length := (hPD _ (hvort_mem i')).1
    have hjb : j'.1 < (vort i').bags.length := by have := j'.2; omega
    rw [list_getD_eq _ _ _ hjb] at hub
    exact (hPD _ (hvort_mem i')).2.2.1 _ (List.getElem_mem hjb) u hub
  have hSuppV_conn : ∀ u ∈ V, G_M.IsConnectedSet (SuppV u : Set ℕ) := by
    intro u huV
    have huA : u ∉ E.apex := by simp [hapex]
    by_cases hVort : ∃ i : Fin m, u ∈ (vort i).verts
    · obtain ⟨i, hui⟩ := hVort
      have hpd := hPD _ (hvort_mem i)
      have hSupp_eq : ∀ z, z ∈ SuppV u ↔
          ∃ j : Fin (vort i).sites.length, z = siteVert i j ∧ u ∈ (vort i).bags.getD j.1 [] := by
        intro z
        constructor
        · intro hz
          have hub := (Finset.mem_filter.mp hz).2
          by_cases hsite : ∃ (i' : Fin m) (j' : Fin (vort i').sites.length), siteVert i' j' = z
          · obtain ⟨i', j', rfl⟩ := hsite
            rw [hbagOf_site i' j', List.mem_toFinset] at hub
            have hu_v' : u ∈ (vort i').verts := hbag_mem_verts i' j' u hub
            have hii' : i' = i := by
              by_contra hne; exact hVortDisj i' i hne u hu_v' hui
            subst hii'
            exact ⟨j', rfl, hub⟩
          · simp only [bagOf, hsite, ↓reduceDIte] at hub
            split_ifs at hub with hnode
            · rw [Finset.mem_singleton] at hub
              have hlab_u : E.map.lab hnode.choose = some u := by
                rw [hub]; exact hnode.choose_spec.choose_spec.1
              have hu_site : u ∈ (vort i).sites :=
                ((hSites _ (hvort_mem i)).2 u).mpr ⟨⟨hnode.choose, hlab_u⟩, hui⟩
              obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hu_site
              have hsv := hbase_unique u (siteFlag i ⟨idx, hidx⟩) hnode.choose
                (by rw [hposV_lab]; exact congrArg some hEq) hlab_u
              exact (hsite ⟨i, ⟨idx, hidx⟩, hsv.trans hnode.choose_spec.choose_spec.2⟩).elim
            · simp at hub
        · rintro ⟨j, rfl, hub⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hvOf_lt _), ?_⟩
          rw [hbagOf_site i j, List.mem_toFinset]; exact hub
      obtain ⟨bag, hbag_mem, hubag⟩ := hpd.2.2.2.1 u hui
      obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.mp hbag_mem
      have hj0' : j0 < (vort i).sites.length := by have := hpd.1; omega
      have hne_Supp : (SuppV u : Set ℕ).Nonempty :=
        ⟨siteVert i ⟨j0, hj0'⟩, (hSupp_eq _).mpr ⟨⟨j0, hj0'⟩, rfl, by
          rw [list_getD_eq _ _ _ hj0]; exact hubag⟩⟩
      refine { nonempty := hne_Supp.to_subtype, preconnected := ?_ }
      have hrim_reach : ∀ (j₁ j₂ : Fin (vort i).sites.length),
          j₁.1 ≤ j₂.1 →
          (h1 : siteVert i j₁ ∈ SuppV u) → (h2 : siteVert i j₂ ∈ SuppV u) →
          (G_M.adj.induce (SuppV u : Set ℕ)).Reachable ⟨siteVert i j₁, h1⟩ ⟨siteVert i j₂, h2⟩ := by
        intro j₁ j₂ hle
        obtain ⟨d, hd⟩ : ∃ d, j₂.1 = j₁.1 + d := ⟨j₂.1 - j₁.1, by omega⟩
        induction d generalizing j₂ with
        | zero =>
          intro h1 h2
          have : j₁ = j₂ := Fin.ext (by omega)
          subst this; exact .refl _
        | succ d ih =>
          intro h1 h2
          have hmid_lt : j₁.1 + d < (vort i).sites.length := by have := j₂.2; omega
          let jmid : Fin (vort i).sites.length := ⟨j₁.1 + d, hmid_lt⟩
          have hu1 : u ∈ (vort i).bags.getD j₁.1 [] := by
            obtain ⟨j', hEq, hub⟩ := (hSupp_eq _).mp h1
            have := (hsite_unique i j₁ i j' hEq).2; rwa [this]
          have hu2 : u ∈ (vort i).bags.getD j₂.1 [] := by
            obtain ⟨j', hEq, hub⟩ := (hSupp_eq _).mp h2
            have := (hsite_unique i j₂ i j' hEq).2; rwa [this]
          have hum : u ∈ (vort i).bags.getD jmid.1 [] :=
            hpd.2.2.2.2.2 u j₁.1 jmid.1 j₂.1 (by dsimp [jmid]; omega) (by dsimp [jmid]; omega) hu1 hu2
          have hmid : siteVert i jmid ∈ SuppV u := (hSupp_eq _).mpr ⟨jmid, rfl, hum⟩
          have hrim_lt : jmid.1 < (vort i).sites.length - 1 := by have := j₂.2; dsimp [jmid]; omega
          obtain ⟨hr1, hr2⟩ := hrim i ⟨jmid.1, hrim_lt⟩
          have hne_s : siteVert i jmid ≠ siteVert i j₂ := fun h => by
            have := (hsite_unique i jmid i j₂ h).2; dsimp [jmid] at this; omega
          have hnl : ¬ M_I.SameVertex (rimF i ⟨jmid.1, hrim_lt⟩) (M_I.t0 (rimF i ⟨jmid.1, hrim_lt⟩)) := by
            intro h
            have h1' : vOf (rimF i ⟨jmid.1, hrim_lt⟩) = siteVert i jmid := (hvOf_eq_iff _ _).mpr hr1
            have h2' : vOf (M_I.t0 (rimF i ⟨jmid.1, hrim_lt⟩)) = siteVert i j₂ := by
              have : (⟨jmid.1 + 1, by have := j₂.2; omega⟩ : Fin (vort i).sites.length) = j₂ :=
                Fin.ext (by dsimp [jmid]; omega)
              rw [← this]; exact (hvOf_eq_iff _ _).mpr hr2
            exact hne_s (h1'.symm.trans (((hvOf_eq_iff _ _).mpr h).trans h2'))
          have hadj_gm : G_M.adj.Adj (siteVert i jmid) (siteVert i j₂) := by
            have h := hvOf_adj (rimF i ⟨jmid.1, hrim_lt⟩) hnl
            have h1' : vOf (rimF i ⟨jmid.1, hrim_lt⟩) = siteVert i jmid := (hvOf_eq_iff _ _).mpr hr1
            have h2' : vOf (M_I.t0 (rimF i ⟨jmid.1, hrim_lt⟩)) = siteVert i j₂ := by
              have : (⟨jmid.1 + 1, by have := j₂.2; omega⟩ : Fin (vort i).sites.length) = j₂ :=
                Fin.ext (by dsimp [jmid]; omega)
              rw [← this]; exact (hvOf_eq_iff _ _).mpr hr2
            rwa [h1', h2'] at h
          exact (ih jmid (by dsimp [jmid]; omega) rfl h1 hmid).trans (SimpleGraph.Adj.reachable hadj_gm)
      intro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨ja, rfl, _⟩ := (hSupp_eq a).mp ha
      obtain ⟨jb, rfl, _⟩ := (hSupp_eq b).mp hb
      rcases le_total ja.1 jb.1 with hle | hle
      · exact hrim_reach ja jb hle ha hb
      · exact (hrim_reach jb ja hle hb ha).symm
    · have hIsNode : E.map.IsNode u := by
        rcases hCovV u huV huA with h | ⟨W, hW, huW⟩
        · exact h
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hW
          exact (hVort ⟨⟨idx, hidx⟩, huW⟩).elim
      obtain ⟨x, hx⟩ := hIsNode
      have hsing : SuppV u = {vOf (emb x)} := by
        ext z
        simp only [Finset.mem_singleton]
        constructor
        · intro hz
          have hub := (Finset.mem_filter.mp hz).2
          by_cases hsite : ∃ (i : Fin m) (j : Fin (vort i).sites.length), siteVert i j = z
          · obtain ⟨i, j, rfl⟩ := hsite
            rw [hbagOf_site i j, List.mem_toFinset] at hub
            exact (hVort ⟨i, hbag_mem_verts i j u hub⟩).elim
          · simp only [bagOf, hsite, ↓reduceDIte] at hub
            split_ifs at hub with hnode
            · rw [Finset.mem_singleton] at hub
              have hlab_u : E.map.lab hnode.choose = some u := by
                rw [hub]; exact hnode.choose_spec.choose_spec.1
              exact (hnode.choose_spec.choose_spec.2).symm.trans (hbase_unique u hnode.choose x hlab_u hx)
            · simp at hub
        · rintro rfl; exact hmem_SuppV_base u x hx
      rw [hsing]
      have : Nonempty (({vOf (emb x)} : Finset ℕ) : Set ℕ) := ⟨⟨_, Finset.mem_singleton_self _⟩⟩
      exact ⟨fun a b => by
        have ha : a.1 = vOf (emb x) := Finset.mem_singleton.mp a.2
        have hb : b.1 = vOf (emb x) := Finset.mem_singleton.mp b.2
        rw [Subtype.ext (ha.trans hb.symm)]⟩
  have hSuppV_edge : ∀ u v, J.Adj u v →
      ∃ a ∈ SuppV u, ∃ b ∈ SuppV v, a = b ∨ G_M.adj.Adj a b := by
    intro u v huv
    have huA : u ∉ E.apex := by simp [hapex]
    have hvA : v ∉ E.apex := by simp [hapex]
    rcases hCovE u v huv huA hvA with ⟨x, hreal, hlu, hlv⟩ | ⟨W, hW, e, heW, hJ⟩
    · refine ⟨vOf (emb x), hmem_SuppV_base u x hlu, vOf (emb (E.map.t0 x)),
        hmem_SuppV_base v (E.map.t0 x) hlv, Or.inr ?_⟩
      have hnl : ¬ M_I.SameVertex (emb x) (M_I.t0 (emb x)) := by
        rw [hemb_t0, hemb_sv]
        intro hsv
        exact (hMapValid.2.2.1 x hreal).2.2 (hlab_eq _ _ hsv)
      have h := hvOf_adj (emb x) hnl
      rwa [hemb_t0] at h
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hW
      let i : Fin m := ⟨idx, hidx⟩
      have hpd := hPD _ (hvort_mem i)
      obtain ⟨bag, hbag, he1, he2⟩ := hpd.2.2.2.2.1 e heW
      obtain ⟨jidx, hjidx, rfl⟩ := List.mem_iff_getElem.mp hbag
      have hj' : jidx < (vort i).sites.length := by have := hpd.1; omega
      let j : Fin (vort i).sites.length := ⟨jidx, hj'⟩
      have hub : u ∈ (vort i).bags.getD j.1 [] := by
        rw [list_getD_eq _ _ _ hjidx]
        rcases hJ with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
      have hvb : v ∈ (vort i).bags.getD j.1 [] := by
        rw [list_getD_eq _ _ _ hjidx]
        rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
      refine ⟨siteVert i j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hvOf_lt _), ?_⟩,
        siteVert i j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hvOf_lt _), ?_⟩, Or.inl rfl⟩
      · rw [hbagOf_site i j, List.mem_toFinset]; exact hub
      · rw [hbagOf_site i j, List.mem_toFinset]; exact hvb
  exact ⟨M_I, G_M, HubVerts, RimVerts, bagOf, SuppV,
    hMI_closed, hMI_euler.symm ▸ hgen, hGM_valid, hGM_emb, hHub_sub, hRim_sub,
    hHub_card, hHub_disj_Rim, hRim_adj_Hub, hbagOf_hub, hbagOf_card, hbagOf_offRim_card,
    fun _ => rfl, hSuppV_conn, hSuppV_edge⟩

/-- **The apex-grid exclusion step of Lemma 14.1 (Dominated almost-embedding exclusion,
simple-graph form)** (Section 14):
If `(J : SimpleGraph ℕ, V : Finset ℕ)` has an apex-free almost embedding `E` on a closed surface
of Euler genus `2 - E.map.eulerChar ≤ g`, with at most `v` vortices and vortex path bags of order
`≤ w` (`1 ≤ w`), then `(J, V)` excludes `apexGrid (apexGridExclSide g v w)` as a minor. -/
public theorem apexGridExclusion_simple {J : SimpleGraph ℕ} {V : Finset ℕ} {E : AlmostEmbedding}
    {g v w : ℕ}
    (hE : E.IsAlmostEmbedding J V) (hapex : E.apex = [])
    (hgen : 2 - E.map.eulerChar ≤ (g : ℤ))
    (hv : E.vortices.length ≤ v) (hw_pos : 1 ≤ w)
    (hw : ∀ W ∈ E.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ w)
    {s : ℕ} (hs : apexGridExclSide g v w ≤ s)
    (B : Fin (apexGrid s).n → Finset ℕ)
    (hB_sub : ∀ x, B x ⊆ V)
    (hB_conn : ∀ x, (J.induce (B x : Set ℕ)).Connected)
    (hB_disj : ∀ x y, x ≠ y → Disjoint (B x) (B y))
    (hB_join : ∀ x y : Fin (apexGrid s).n, (apexGrid s).adj.Adj x.1 y.1 →
      ∃ u ∈ B x, ∃ v ∈ B y, J.Adj u v) :
    False := by
  classical
  obtain ⟨M_I, G_M, HubVerts, RimVerts, bagOf, SuppV,
    hMI_closed, hMI_gen, hGM_valid, hGM_emb, hHub_sub, hRim_sub,
    hHub_card, hHub_disj_Rim, hRim_adj_Hub, hbagOf_hub, hbagOf_card, hbagOf_offRim_card,
    hSuppV_def, hSuppV_conn, hSuppV_edge⟩ :=
    exists_surface_bag_model hE hapex hgen hv hw_pos hw
  -- 6. Lift the `apexGrid s` branches `B b` (`b : Fin (s * s + 1)`) to `Supp b` in `G_M`!
  let Supp (b : Fin (apexGrid s).n) : Finset ℕ := (B b).biUnion SuppV
  have hSupp_sub : ∀ b, ∀ z ∈ Supp b, z < G_M.n := fun b z hz => by
    obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp hz
    rw [hSuppV_def] at hzu
    exact Finset.mem_range.mp (Finset.mem_filter.mp hzu).1
  have hSupp_disj_Hub : ∀ b, Disjoint (Supp b) HubVerts := fun b => by
    rw [Finset.disjoint_left]; intro z hzS hzH
    obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp hzS
    rw [hSuppV_def] at hzu
    have hub := (Finset.mem_filter.mp hzu).2
    rw [hbagOf_hub z hzH] at hub; simp at hub
  have hSupp_conn : ∀ b, G_M.IsConnectedSet (Supp b : Set ℕ) := by
    intro b
    obtain ⟨⟨u₀, hu₀⟩⟩ := (hB_conn b).nonempty
    obtain ⟨⟨z₀, hz₀⟩⟩ := (hSuppV_conn u₀ (hB_sub b hu₀)).nonempty
    have hz₀S : z₀ ∈ Supp b := Finset.mem_biUnion.mpr ⟨u₀, hu₀, hz₀⟩
    have hsame_u : ∀ u (hu : u ∈ B b) a (ha : a ∈ SuppV u) c (hc : c ∈ SuppV u),
        (G_M.adj.induce (Supp b : Set ℕ)).Reachable
          ⟨a, Finset.mem_biUnion.mpr ⟨u, hu, ha⟩⟩ ⟨c, Finset.mem_biUnion.mpr ⟨u, hu, hc⟩⟩ := by
      intro u hu a ha c hc
      obtain ⟨p⟩ := (hSuppV_conn u (hB_sub b hu)).preconnected ⟨a, ha⟩ ⟨c, hc⟩
      let embU : (G_M.adj.induce (SuppV u : Set ℕ)) →g (G_M.adj.induce (Supp b : Set ℕ)) :=
        ⟨fun z => ⟨z.1, Finset.mem_biUnion.mpr ⟨u, hu, z.2⟩⟩, fun h => h⟩
      exact ⟨p.map embU⟩
    refine { nonempty := ⟨⟨z₀, hz₀S⟩⟩, preconnected := ?_ }
    intro ⟨za, hza⟩ ⟨zb, hzb⟩
    obtain ⟨ua, hua, hzau⟩ := Finset.mem_biUnion.mp hza
    obtain ⟨ub, hub, hzbu⟩ := Finset.mem_biUnion.mp hzb
    obtain ⟨w⟩ := (hB_conn b).preconnected ⟨ua, hua⟩ ⟨ub, hub⟩
    suffices ∀ {p q : (B b : Set ℕ)} (_ : (J.induce (B b : Set ℕ)).Walk p q)
        (zp : ℕ) (hzp : zp ∈ SuppV p.1) (zq : ℕ) (hzq : zq ∈ SuppV q.1),
        (G_M.adj.induce (Supp b : Set ℕ)).Reachable
          ⟨zp, Finset.mem_biUnion.mpr ⟨p.1, p.2, hzp⟩⟩
          ⟨zq, Finset.mem_biUnion.mpr ⟨q.1, q.2, hzq⟩⟩ from this w za hzau zb hzbu
    intro p q w
    induction w with
    | @nil p => intro zp hzp zq hzq; exact hsame_u p.1 p.2 zp hzp zq hzq
    | @cons p1 p2 _ h12 _ ih =>
      intro zp hzp zq hzq
      obtain ⟨x1, hx1, x2, hx2, hstep⟩ := hSuppV_edge p1.1 p2.1 h12
      have h1 : (G_M.adj.induce (Supp b : Set ℕ)).Reachable
          ⟨zp, Finset.mem_biUnion.mpr ⟨p1.1, p1.2, hzp⟩⟩
          ⟨x1, Finset.mem_biUnion.mpr ⟨p1.1, p1.2, hx1⟩⟩ := hsame_u p1.1 p1.2 zp hzp x1 hx1
      have hmid : (G_M.adj.induce (Supp b : Set ℕ)).Reachable
          ⟨x1, Finset.mem_biUnion.mpr ⟨p1.1, p1.2, hx1⟩⟩
          ⟨x2, Finset.mem_biUnion.mpr ⟨p2.1, p2.2, hx2⟩⟩ := by
        rcases hstep with rfl | hadj
        · exact .refl _
        · exact SimpleGraph.Adj.reachable hadj
      exact h1.trans (hmid.trans (ih x2 hx2 zq hzq))
  have hSupp_join : ∀ b₁ b₂ : Fin (apexGrid s).n, (apexGrid s).adj.Adj b₁.1 b₂.1 →
      ∃ z₁ ∈ Supp b₁, ∃ z₂ ∈ Supp b₂, z₁ = z₂ ∨ G_M.adj.Adj z₁ z₂ := by
    intro b₁ b₂ hadj
    obtain ⟨u₁, hu₁, u₂, hu₂, hJ⟩ := hB_join b₁ b₂ hadj
    obtain ⟨z₁, hz₁, z₂, hz₂, hstep⟩ := hSuppV_edge u₁ u₂ hJ
    exact ⟨z₁, Finset.mem_biUnion.mpr ⟨u₁, hu₁, hz₁⟩, z₂, Finset.mem_biUnion.mpr ⟨u₂, hu₂, hz₂⟩, hstep⟩
  -- Label set `L0 z := { b | z ∈ Supp b }` has card ≤ w everywhere, and card ≤ 1 outside `RimVerts`!
  let L0 (z : ℕ) : Finset (Fin (apexGrid s).n) := Finset.univ.filter fun b => z ∈ Supp b
  have hL0_card_le : ∀ z, (L0 z).card ≤ (bagOf z).card := by
    intro z
    have hex_u : ∀ b ∈ L0 z, ∃ u ∈ bagOf z, u ∈ B b := by
      intro b hb
      obtain ⟨u, hub, hzu⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hb).2
      rw [hSuppV_def] at hzu
      exact ⟨u, (Finset.mem_filter.mp hzu).2, hub⟩
    let pick (b : Fin (apexGrid s).n) : ℕ := if h : b ∈ L0 z then (hex_u b h).choose else 0
    have hinj : Set.InjOn pick (L0 z : Set (Fin (apexGrid s).n)) := by
      intro b₁ hb₁ b₂ hb₂ hEq
      have h1 : pick b₁ ∈ B b₁ := by
        have hb₁' : b₁ ∈ L0 z := hb₁
        simp only [pick, hb₁', ↓reduceDIte]
        exact (hex_u b₁ hb₁').choose_spec.2
      have h2 : pick b₂ ∈ B b₂ := by
        have hb₂' : b₂ ∈ L0 z := hb₂
        simp only [pick, hb₂', ↓reduceDIte]
        exact (hex_u b₂ hb₂').choose_spec.2
      by_contra hne
      exact Finset.disjoint_left.mp (hB_disj b₁ b₂ hne) h1 (hEq ▸ h2)
    have hsub : (L0 z).image pick ⊆ bagOf z := by
      intro u hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      simp only [pick, hb, ↓reduceDIte]; exact (hex_u b hb).choose_spec.1
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hOffRim_unique : ∀ z, z ∉ RimVerts → ∀ b₁ b₂, z ∈ Supp b₁ → z ∈ Supp b₂ → b₁ = b₂ := by
    intro z hz b₁ b₂ h1 h2
    have hle1 : (L0 z).card ≤ 1 := le_trans (hL0_card_le z) (hbagOf_offRim_card z hz)
    exact Finset.card_le_one.mp hle1 b₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      b₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  -- 7. One-shot connected partition of `G_M` into the contracted index graph `I`!
  -- For each `b` whose `Supp b` meets `RimVerts`, partition `Supp b` to seeds `Supp b ∩ RimVerts`!
  have hpart_b : ∀ b : Fin (apexGrid s).n, (Supp b ∩ RimVerts).Nonempty →
      ∃ ownerB : ℕ → ℕ,
        (∀ z ∈ Supp b, ownerB z ∈ Supp b ∩ RimVerts) ∧
        (∀ r ∈ Supp b ∩ RimVerts, ownerB r = r) ∧
        (∀ r ∈ Supp b ∩ RimVerts, G_M.IsConnectedSet ((Supp b |>.filter fun z => ownerB z = r) : Set ℕ)) :=
    fun b hne => partition_connected_to_seeds Finset.inter_subset_left hne (hSupp_conn b)
  let OffBranches : Finset (Fin (apexGrid s).n) :=
    Finset.univ.filter fun b => ¬ (Supp b ∩ RimVerts).Nonempty
  -- Vertex type of `I`: `HubVerts ⊕ RimVerts ⊕ OffBranches`!
  let VType := (HubVerts : Set ℕ) ⊕ (RimVerts : Set ℕ) ⊕ (OffBranches : Set (Fin (apexGrid s).n))
  let _ : Fintype VType := inferInstance
  let eI : Fin (Fintype.card VType) ≃ VType := (Fintype.equivFin VType).symm
  -- Branch `Part : VType → Finset ℕ` in `G_M`!
  let PartV : VType → Finset ℕ
    | Sum.inl ⟨h, _⟩ => {h}
    | Sum.inr (Sum.inl ⟨r, _⟩) =>
        insert r (Finset.univ.biUnion fun b : Fin (apexGrid s).n =>
          if hne : (Supp b ∩ RimVerts).Nonempty then
            (Supp b).filter fun z => (hpart_b b hne).choose z = r
          else ∅)
    | Sum.inr (Sum.inr ⟨b, _⟩) => Supp b
  -- Label set `L : VType → Finset (Fin (apexGrid s).n)`!
  let LV : VType → Finset (Fin (apexGrid s).n)
    | Sum.inl _ => ∅
    | Sum.inr (Sum.inl ⟨r, _⟩) => L0 r
    | Sum.inr (Sum.inr ⟨b, _⟩) => {b}
  have hPartV_sub : ∀ p, ∀ z ∈ PartV p, z < G_M.n := by
    rintro (⟨h, hh⟩ | ⟨r, hr⟩ | ⟨b, _⟩) z hz
    · rw [Finset.mem_singleton] at hz; subst hz; exact hHub_sub z hh
    · rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hRim_sub z hr
      · obtain ⟨b, _, hzb⟩ := Finset.mem_biUnion.mp hz'
        split_ifs at hzb with hne
        · exact hSupp_sub b z (Finset.mem_filter.mp hzb).1
        · simp at hzb
    · exact hSupp_sub b z hz
  have hPartV_conn : ∀ p, G_M.IsConnectedSet (PartV p : Set ℕ) := by
    rintro (⟨h, _⟩ | ⟨r, _⟩ | ⟨b, _⟩)
    · have : Nonempty (({h} : Finset ℕ) : Set ℕ) := ⟨⟨h, Finset.mem_singleton_self h⟩⟩
      exact ⟨fun a b => by
        rw [Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)]⟩
    · -- Union of `{r}` with connected fibers `(Supp b).filter (ownerB z = r)` that each contain `r`!
      have hrP : r ∈ PartV (Sum.inr (Sum.inl ⟨r, ‹_›⟩)) := Finset.mem_insert_self r _
      refine { nonempty := ⟨⟨r, hrP⟩⟩, preconnected := ?_ }
      have hto_r : ∀ z (hz : z ∈ PartV (Sum.inr (Sum.inl ⟨r, ‹_›⟩))),
          (G_M.adj.induce (PartV (Sum.inr (Sum.inl ⟨r, ‹_›⟩)) : Set ℕ)).Reachable ⟨z, hz⟩ ⟨r, hrP⟩ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact .refl _
        · obtain ⟨b, _, hzb⟩ := Finset.mem_biUnion.mp hz'
          split_ifs at hzb with hne
          · have hspec := (hpart_b b hne).choose_spec
            obtain ⟨hzS, hown⟩ := Finset.mem_filter.mp hzb
            have hr_seed : r ∈ Supp b ∩ RimVerts := hown ▸ hspec.1 z hzS
            have hr_filt : r ∈ (Supp b).filter fun x => (hpart_b b hne).choose x = r :=
              Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hr_seed).1, hspec.2.1 r hr_seed⟩
            have hconn_f := hspec.2.2 r hr_seed
            obtain ⟨w⟩ := hconn_f.preconnected ⟨z, hzb⟩ ⟨r, hr_filt⟩
            have hsub_P : ∀ x, x ∈ (Supp b).filter (fun y => (hpart_b b hne).choose y = r) →
                x ∈ PartV (Sum.inr (Sum.inl ⟨r, ‹_›⟩)) := fun x hx =>
              Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, by simp [hne, hx]⟩)
            let embP : (G_M.adj.induce (((Supp b).filter fun y => (hpart_b b hne).choose y = r) : Set ℕ)) →g
                (G_M.adj.induce (PartV (Sum.inr (Sum.inl ⟨r, ‹_›⟩)) : Set ℕ)) :=
              ⟨fun q => ⟨q.1, hsub_P q.1 q.2⟩, fun h => h⟩
            exact ⟨w.map embP⟩
          · simp at hzb
      exact fun a b => (hto_r a.1 a.2).trans (hto_r b.1 b.2).symm
    · exact hSupp_conn b
  -- Helper characterizing membership in `PartV (inr (inl r))`:
  have hPartV_rim_mem : ∀ (r : RimVerts) (z : ℕ), z ∈ PartV (Sum.inr (Sum.inl r)) →
      (z = r.1) ∨ (z ∉ RimVerts ∧ ∃ (b : Fin (apexGrid s).n) (hne : (Supp b ∩ RimVerts).Nonempty),
        z ∈ Supp b ∧ (hpart_b b hne).choose z = r.1) := by
    intro r z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Or.inl rfl
    · obtain ⟨b, _, hzb⟩ := Finset.mem_biUnion.mp hz'
      split_ifs at hzb with hne
      · obtain ⟨hzS, hown⟩ := Finset.mem_filter.mp hzb
        by_cases hzR : z ∈ RimVerts
        · left
          have hseed : z ∈ Supp b ∩ RimVerts := Finset.mem_inter.mpr ⟨hzS, hzR⟩
          exact ((hpart_b b hne).choose_spec.2.1 z hseed).symm.trans hown
        · exact Or.inr ⟨hzR, b, hne, hzS, hown⟩
      · simp at hzb
  have hPartV_disj : ∀ p q : VType, p ≠ q → Disjoint (PartV p) (PartV q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro z hzp hzq
    cases p with
    | inl h =>
      have hzh : z = h.1 := Finset.mem_singleton.mp hzp; subst hzh
      cases q with
      | inl h' =>
        have : h.1 = h'.1 := Finset.mem_singleton.mp hzq
        exact hpq (congrArg Sum.inl (Subtype.ext this))
      | inr q' =>
        cases q' with
        | inl r =>
          rcases hPartV_rim_mem r h.1 hzq with hhr | ⟨_, b, _, hzS, _⟩
          · exact Finset.disjoint_left.mp hHub_disj_Rim h.2 (hhr ▸ r.2)
          · exact Finset.disjoint_left.mp (hSupp_disj_Hub b) hzS h.2
        | inr b => exact Finset.disjoint_left.mp (hSupp_disj_Hub b.1) hzq h.2
    | inr p' =>
      cases p' with
      | inl r =>
        cases q with
        | inl h =>
          have hzh : z = h.1 := Finset.mem_singleton.mp hzq; subst hzh
          rcases hPartV_rim_mem r h.1 hzp with hhr | ⟨_, b, _, hzS, _⟩
          · exact Finset.disjoint_left.mp hHub_disj_Rim h.2 (hhr ▸ r.2)
          · exact Finset.disjoint_left.mp (hSupp_disj_Hub b) hzS h.2
        | inr q' =>
          cases q' with
          | inl r' =>
            rcases hPartV_rim_mem r z hzp with rfl | ⟨hzR, b₁, hne₁, hzS₁, hown₁⟩
            · rcases hPartV_rim_mem r' r.1 hzq with hrr | ⟨hnotR, _⟩
              · exact hpq (congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext hrr))
              · exact hnotR r.2
            · rcases hPartV_rim_mem r' z hzq with rfl | ⟨_, b₂, hne₂, hzS₂, hown₂⟩
              · exact hzR r'.2
              · have hb : b₁ = b₂ := hOffRim_unique z hzR b₁ b₂ hzS₁ hzS₂
                subst hb
                exact hpq (congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext (hown₁.symm.trans hown₂)))
          | inr b =>
            have hb_off : ¬ (Supp b.1 ∩ RimVerts).Nonempty := (Finset.mem_filter.mp b.2).2
            rcases hPartV_rim_mem r z hzp with rfl | ⟨hzR, b₁, hne₁, hzS₁, _⟩
            · exact hb_off ⟨r.1, Finset.mem_inter.mpr ⟨hzq, r.2⟩⟩
            · have hb : b₁ = b.1 := hOffRim_unique z hzR b₁ b.1 hzS₁ hzq
              subst hb; exact hb_off hne₁
      | inr b =>
        have hb_off : ¬ (Supp b.1 ∩ RimVerts).Nonempty := (Finset.mem_filter.mp b.2).2
        cases q with
        | inl h =>
          have hzh : z = h.1 := Finset.mem_singleton.mp hzq; subst hzh
          exact Finset.disjoint_left.mp (hSupp_disj_Hub b.1) hzp h.2
        | inr q' =>
          cases q' with
          | inl r =>
            rcases hPartV_rim_mem r z hzq with rfl | ⟨hzR, b₁, hne₁, hzS₁, _⟩
            · exact hb_off ⟨r.1, Finset.mem_inter.mpr ⟨hzp, r.2⟩⟩
            · have hb : b₁ = b.1 := hOffRim_unique z hzR b₁ b.1 hzS₁ hzp
              subst hb; exact hb_off hne₁
          | inr b' =>
            have hzR : z ∉ RimVerts := fun h => hb_off ⟨z, Finset.mem_inter.mpr ⟨hzp, h⟩⟩
            have hbb' : b.1 = b'.1 := hOffRim_unique z hzR b.1 b'.1 hzp hzq
            exact hpq (congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext hbb'))
  -- Build the simple quotient graph `I` of `G_M` on `Fin (Fintype.card VType)`!
  obtain ⟨I, hIn, hI_simple, hI_min, hI_adj⟩ :=
    exists_simple_quotient_minor hGM_valid (fun k => PartV (eI k))
      (fun k => hPartV_sub (eI k)) (fun k => hPartV_conn (eI k))
      (fun k₁ k₂ h => hPartV_disj _ _ (fun heq => h (eI.injective heq)))
  -- Every vertex `z ∈ Supp b` belongs to `PartV (partOf b z)` for some `partOf` with `b ∈ LV (partOf)`!
  have hpart_of_Supp : ∀ (b : Fin (apexGrid s).n) (z : ℕ), z ∈ Supp b →
      ∃ p : VType, z ∈ PartV p ∧ b ∈ LV p := by
    intro b z hz
    by_cases hne : (Supp b ∩ RimVerts).Nonempty
    · let r := (hpart_b b hne).choose z
      have hr : r ∈ Supp b ∩ RimVerts := (hpart_b b hne).choose_spec.1 z hz
      refine ⟨Sum.inr (Sum.inl ⟨r, (Finset.mem_inter.mp hr).2⟩), ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, by
          simp [hne, hz, r]⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hr).1⟩
    · refine ⟨Sum.inr (Sum.inr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩), hz,
        Finset.mem_singleton_self b⟩
  -- Conversely, `b ∈ LV p ↔ (PartV p ∩ Supp b).Nonempty`!
  have hLV_iff : ∀ (p : VType) (b : Fin (apexGrid s).n),
      b ∈ LV p ↔ ∃ z ∈ PartV p, z ∈ Supp b := by
    intro p b
    cases p with
    | inl h =>
      simp only [LV, Finset.notMem_empty, false_iff, not_exists]
      rintro z ⟨hz, hzb⟩
      rw [Finset.mem_singleton] at hz; subst hz
      exact Finset.disjoint_left.mp (hSupp_disj_Hub b) hzb h.2
    | inr p' =>
      cases p' with
      | inl r =>
        constructor
        · intro hb
          exact ⟨r.1, Finset.mem_insert_self r.1 _, (Finset.mem_filter.mp hb).2⟩
        · rintro ⟨z, hzP, hzS⟩
          rcases hPartV_rim_mem r z hzP with rfl | ⟨hzR, b', hne', hzS', hown'⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS⟩
          · have hb' : b' = b := hOffRim_unique z hzR b' b hzS' hzS
            subst hb'
            have hr := (hpart_b b' hne').choose_spec.1 z hzS'
            rw [hown'] at hr
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hr).1⟩
      | inr b' =>
        constructor
        · intro hb
          have : b = b'.1 := Finset.mem_singleton.mp hb; subst this
          obtain ⟨⟨z, hz⟩⟩ := (hSupp_conn b'.1).nonempty
          exact ⟨z, hz, hz⟩
        · rintro ⟨z, hz1, hz2⟩
          have hb'_off : ¬ (Supp b'.1 ∩ RimVerts).Nonempty := (Finset.mem_filter.mp b'.2).2
          have hzR : z ∉ RimVerts := fun h => hb'_off ⟨z, Finset.mem_inter.mpr ⟨hz1, h⟩⟩
          exact Finset.mem_singleton.mpr (hOffRim_unique z hzR b b'.1 hz2 hz1)
  -- 8. Centers `Centers ⊆ Finset.range I.n` of cardinality `≤ v + 1` radius-2 cover `I`!
  let xApex : Fin (apexGrid s).n := ⟨s * s, by simp [apexGrid]⟩
  let hubCenters : Finset ℕ := (Finset.univ : Finset (HubVerts : Set ℕ)).image fun h => (eI.symm (Sum.inl h)).1
  let Centers : Finset ℕ :=
    if hB : xApex ∈ OffBranches then
      insert (eI.symm (Sum.inr (Sum.inr ⟨xApex, hB⟩))).1 hubCenters
    else hubCenters
  have hCenters_sub : Centers ⊆ Finset.range I.n := by
    intro u hu
    rw [Finset.mem_range, hIn]
    dsimp only [Centers] at hu
    split_ifs at hu with hB
    · rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact (eI.symm _).2
      · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hu'; exact (eI.symm _).2
    · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hu; exact (eI.symm _).2
  have hhubCenters_card : hubCenters.card ≤ v := by
    calc hubCenters.card ≤ (Finset.univ : Finset (HubVerts : Set ℕ)).card := Finset.card_image_le
      _ = HubVerts.card := by simp
      _ ≤ v := hHub_card
  have hCenters_card : Centers.card ≤ v + 1 := by
    dsimp only [Centers]
    split_ifs
    · exact le_trans (Finset.card_insert_le _ _) (by omega)
    · omega
  have hCenters_cover : ∀ u < I.n, ∃ c ∈ Centers,
      u = c ∨ I.adj.Adj c u ∨ ∃ y < I.n, I.adj.Adj c y ∧ I.adj.Adj y u := by
    intro u hu
    let ku : Fin (Fintype.card VType) := ⟨u, hIn ▸ hu⟩
    have hhub_in_C : ∀ h : (HubVerts : Set ℕ), (eI.symm (Sum.inl h)).1 ∈ Centers := fun h => by
      have hm : (eI.symm (Sum.inl h)).1 ∈ hubCenters := Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩
      dsimp only [Centers]; split_ifs
      · exact Finset.mem_insert_of_mem hm
      · exact hm
    have hrim_adj_hub : ∀ r : (RimVerts : Set ℕ),
        ∃ h : (HubVerts : Set ℕ), I.adj.Adj (eI.symm (Sum.inl h)).1 (eI.symm (Sum.inr (Sum.inl r))).1 := by
      intro r
      obtain ⟨h, hhH, hadj⟩ := hRim_adj_Hub r.1 r.2
      refine ⟨⟨h, hhH⟩, (hI_adj _ _).mpr ⟨(fun heq => by
        have h1 := eI.symm.injective heq; cases h1),
        h, by rw [Equiv.apply_symm_apply]; exact Finset.mem_singleton_self h,
        r.1, by rw [Equiv.apply_symm_apply]; exact Finset.mem_insert_self r.1 _, hadj⟩⟩
    cases hp : eI ku with
    | inl h =>
      refine ⟨(eI.symm (Sum.inl h)).1, hhub_in_C h, Or.inl ?_⟩
      have : ku = eI.symm (Sum.inl h) := by rw [← hp, Equiv.symm_apply_apply]
      exact congrArg Fin.val this
    | inr p' =>
      cases p' with
      | inl r =>
        obtain ⟨h, hadj⟩ := hrim_adj_hub r
        have hku : eI.symm (Sum.inr (Sum.inl r)) = ku := by rw [← hp, Equiv.symm_apply_apply]
        have hu_eq : (eI.symm (Sum.inr (Sum.inl r))).1 = u := congrArg Fin.val hku
        rw [hu_eq] at hadj
        exact ⟨(eI.symm (Sum.inl h)).1, hhub_in_C h, Or.inr (Or.inl hadj)⟩
      | inr b =>
        have hku : ku = eI.symm (Sum.inr (Sum.inr b)) := by rw [← hp, Equiv.symm_apply_apply]
        by_cases hbx : b.1 = xApex
        · -- Case B (`xApex ∈ OffBranches`): `u` itself IS the apex center!
          have hB : xApex ∈ OffBranches := hbx ▸ b.2
          have hc : (eI.symm (Sum.inr (Sum.inr ⟨xApex, hB⟩))).1 ∈ Centers := by
            simp [Centers, hB]
          refine ⟨_, hc, Or.inl ?_⟩
          have hb_eq : b = ⟨xApex, hB⟩ := Subtype.ext hbx
          rw [← hb_eq, ← hku]
        · -- `b.1 < s * s`, so `(b.1, xApex)` is an edge of `apexGrid s`!
          have hb_lt : b.1.1 < s * s := by
            have h1 := b.1.2; simp only [apexGrid] at h1
            have h2 : b.1.1 ≠ s * s := fun h => hbx (Fin.ext h)
            omega
          obtain ⟨z1, hz1, z2, hz2, hstep⟩ := hSupp_join b.1 xApex (apexGrid_adj_apex hb_lt)
          have hb_off : ¬ (Supp b.1 ∩ RimVerts).Nonempty := (Finset.mem_filter.mp b.2).2
          have hz1_notR : z1 ∉ RimVerts := fun h => hb_off ⟨z1, Finset.mem_inter.mpr ⟨hz1, h⟩⟩
          have hz_ne : z1 ≠ z2 := fun h => hbx (hOffRim_unique z1 hz1_notR b.1 xApex hz1 (h ▸ hz2))
          have hGM_adj : G_M.adj.Adj z1 z2 := hstep.resolve_left hz_ne
          by_cases hB : xApex ∈ OffBranches
          · -- Case B: `z2 ∈ Supp xApex = PartV (inr (inr xApex))`, so `u` is adjacent to apex center!
            have hc : (eI.symm (Sum.inr (Sum.inr ⟨xApex, hB⟩))).1 ∈ Centers := by simp [Centers, hB]
            have hadj : I.adj.Adj (eI.symm (Sum.inr (Sum.inr ⟨xApex, hB⟩))).1 ku.1 := by
              rw [hku, hI_adj]
              refine ⟨fun heq => hbx (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj (eI.symm.injective heq)))).symm,
                z2, by simp [PartV, hz2], z1, by simp [PartV, hz1], hGM_adj.symm⟩
            exact ⟨_, hc, Or.inr (Or.inl hadj)⟩
          · -- Case A: `Supp xApex` meets `RimVerts`, so `z2 ∈ PartV (inr (inl r))` for some `r ∈ RimVerts`,
            -- giving `hub — r — u` (distance 2)!
            have hne_ax : (Supp xApex ∩ RimVerts).Nonempty := by
              by_contra h; exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            let r := (hpart_b xApex hne_ax).choose z2
            have hrR : r ∈ RimVerts := (Finset.mem_inter.mp ((hpart_b xApex hne_ax).choose_spec.1 z2 hz2)).2
            have hz2P : z2 ∈ PartV (Sum.inr (Sum.inl ⟨r, hrR⟩)) :=
              Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨xApex, Finset.mem_univ _, by simp [hne_ax, hz2, r]⟩)
            obtain ⟨h, hadj1⟩ := hrim_adj_hub ⟨r, hrR⟩
            have hadj2 : I.adj.Adj (eI.symm (Sum.inr (Sum.inl ⟨r, hrR⟩))).1 ku.1 := by
              rw [hku, hI_adj]
              refine ⟨(fun heq => by
                have h1 := eI.symm.injective heq
                injection h1 with h2
                cases h2),
                z2, by simpa using hz2P, z1, by rw [Equiv.apply_symm_apply]; exact hz1, hGM_adj.symm⟩
            exact ⟨(eI.symm (Sum.inl h)).1, hhub_in_C h,
              Or.inr (Or.inr ⟨(eI.symm (Sum.inr (Sum.inl ⟨r, hrR⟩))).1,
                by rw [hIn]; exact (eI.symm _).2, hadj1, hadj2⟩)⟩
  -- 9. Therefore `¬ I.TreewidthGt (planarForcingBound (apexGridExclN g v))`!
  have hnot_tw : ¬ I.TreewidthGt (planarForcingBound (apexGridExclN g v)) :=
    indexGraph_not_treewidthGt hMI_closed hMI_gen hGM_emb hI_simple.1 hI_min
      Centers hCenters_sub hCenters_card hCenters_cover
  -- 10. Extract a tree decomposition `D` of `I` of width `≤ planarForcingBound (apexGridExclN g v)`
  -- and lift it to a tree decomposition `D'` of `grid s s` with bag size `< s` — contradicting
  -- `grid_minor_bag_card_ge`!
  rw [Graph.TreewidthGt] at hnot_tw
  push Not at hnot_tw
  obtain ⟨D, hD_td, hD_w⟩ := hnot_tw
  -- Helper: `ISupp b := { k < I.n | b ∈ LV (eI k) }` is nonempty and connected in `I`!
  let ISupp (b : Fin (apexGrid s).n) : Finset ℕ :=
    (Finset.range I.n).filter fun k => ∃ hk : k < Fintype.card VType, b ∈ LV (eI ⟨k, hk⟩)
  have hISupp_sub : ∀ b, ∀ k ∈ ISupp b, k < I.n := fun b k hk => Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have hISupp_conn : ∀ b, I.IsConnectedSet (ISupp b : Set ℕ) := by
    intro b
    obtain ⟨⟨z₀, hz₀⟩⟩ := (hSupp_conn b).nonempty
    obtain ⟨p₀, _, hbp₀⟩ := hpart_of_Supp b z₀ hz₀
    have hk₀ : (eI.symm p₀).1 ∈ ISupp b := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [hIn]; exact (eI.symm p₀).2), (eI.symm p₀).2, by simpa using hbp₀⟩
    refine { nonempty := ⟨⟨_, hk₀⟩⟩, preconnected := ?_ }
    -- Map any walk in `G_M[Supp b]` to a walk in `I[ISupp b]`!
    have hwalk : ∀ {z₁ z₂ : (Supp b : Set ℕ)} (_ : (G_M.adj.induce (Supp b : Set ℕ)).Walk z₁ z₂)
        (k₁ k₂ : Fin (Fintype.card VType)) (hz1 : z₁.1 ∈ PartV (eI k₁)) (hz2 : z₂.1 ∈ PartV (eI k₂))
        (hk1 : k₁.1 ∈ ISupp b) (hk2 : k₂.1 ∈ ISupp b),
        (I.adj.induce (ISupp b : Set ℕ)).Reachable ⟨k₁.1, hk1⟩ ⟨k₂.1, hk2⟩ := by
      intro z₁ z₂ p
      induction p with
      | @nil z =>
        intro k₁ k₂ hz1 hz2 hk1 hk2
        have heq : k₁ = k₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hPartV_disj _ _ (fun h => hne (eI.injective h))) hz1 hz2
        subst heq; exact .refl _
      | @cons za zb _ hab _ ih =>
        intro k₁ k₂ hza hzk2 hk1 hk2
        obtain ⟨pb, hzb, hbp⟩ := hpart_of_Supp b zb.1 zb.2
        let kb := eI.symm pb
        have hzb' : zb.1 ∈ PartV (eI kb) := by simpa [kb] using hzb
        have hkb : kb.1 ∈ ISupp b := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by rw [hIn]; exact kb.2), kb.2, by simpa [kb] using hbp⟩
        have hstep : (I.adj.induce (ISupp b : Set ℕ)).Reachable ⟨k₁.1, hk1⟩ ⟨kb.1, hkb⟩ := by
          by_cases heq : k₁ = kb
          · subst heq; exact .refl _
          · exact SimpleGraph.Adj.reachable ((hI_adj k₁ kb).mpr ⟨heq, za.1, hza, zb.1, hzb', hab⟩)
        exact hstep.trans (ih kb k₂ hzb' hzk2 hkb hk2)
    intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    obtain ⟨hk1_lt, hb1⟩ := (Finset.mem_filter.mp hk₁).2
    obtain ⟨hk2_lt, hb2⟩ := (Finset.mem_filter.mp hk₂).2
    obtain ⟨z₁, hz1P, hz1S⟩ := (hLV_iff _ b).mp hb1
    obtain ⟨z₂, hz2P, hz2S⟩ := (hLV_iff _ b).mp hb2
    obtain ⟨p⟩ := (hSupp_conn b).preconnected ⟨z₁, hz1S⟩ ⟨z₂, hz2S⟩
    exact hwalk p ⟨k₁, hk1_lt⟩ ⟨k₂, hk2_lt⟩ hz1P hz2P hk₁ hk₂
  -- Lift `D` to `D'` on `grid s s`!
  let gridLab (k : ℕ) : Finset ℕ :=
    if hk : k < Fintype.card VType then
      ((LV (eI ⟨k, hk⟩)).image Fin.val).filter (· < s * s)
    else ∅
  have hgridLab_card : ∀ k, (gridLab k).card ≤ w := fun k => by
    dsimp only [gridLab]
    split_ifs with hk
    · refine le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_image_le ?_)
      cases eI ⟨k, hk⟩ with
      | inl _ => simp [LV]
      | inr p' =>
        cases p' with
        | inl r => exact le_trans (hL0_card_le r.1) (hbagOf_card r.1)
        | inr _ => simp [LV, hw_pos]
    · simp
  let D' : TreeDecomp :=
    { bags := (List.finRange D.k).map fun t => ((D.bag t.1).biUnion gridLab).toList
      treeEdges := D.treeEdges }
  have hD'_k : D'.k = D.k := by simp [D', TreeDecomp.k]
  have hD'_bag : ∀ t : Fin D.k, D'.bag t.1 = (D.bag t.1).biUnion gridLab := fun t => by
    change (D'.bags.getD t.1 []).toFinset = _
    dsimp only [D']
    rw [list_getD_eq _ _ _ (by simp [t.2])]
    simp
  have hD'_tree : D'.tree.IsTree := by
    have hDtree := hD_td.2.2.1
    let eT : Fin D.k ≃ Fin D'.k := finCongr hD'_k.symm
    have hiso : D.tree ≃g D'.tree :=
      { toEquiv := eT
        map_rel_iff' := fun {a b} => by
          simp [TreeDecomp.tree, D', eT] }
    exact hiso.isTree_iff.mp hDtree
  have hD'_td : D'.IsTreeDecomposition (grid s s) := by
    refine ⟨?_, hD_td.2.1, hD'_tree, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; have h := hD_td.1 e he; rw [hD'_k]; exact h
    · intro hs0
      have : 1 ≤ s := by unfold apexGridExclSide at hs; omega
      have : 0 < s * s := Nat.mul_pos this this
      simp [grid] at hs0; omega
    · intro t v hv
      have ht : t.1 < D.k := hD'_k ▸ t.2
      rw [hD'_bag ⟨t.1, ht⟩] at hv
      obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hv
      dsimp only [gridLab] at hvk
      split_ifs at hvk with hk
      · exact (Finset.mem_filter.mp hvk).2
      · simp at hvk
    · intro v hv
      let bv : Fin (apexGrid s).n := ⟨v, by simp only [apexGrid]; simp only [grid] at hv; omega⟩
      obtain ⟨⟨k, hk⟩⟩ := (hISupp_conn bv).nonempty
      obtain ⟨t, ht⟩ := hD_td.2.2.2.2.2.1 k (hISupp_sub bv k hk)
      refine ⟨⟨t.1, hD'_k.symm ▸ t.2⟩, ?_⟩
      rw [hD'_bag t]
      obtain ⟨hk_lt, hbv⟩ := (Finset.mem_filter.mp hk).2
      exact Finset.mem_biUnion.mpr ⟨k, ht, by
        simp only [gridLab, hk_lt, ↓reduceDIte, Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨bv, hbv, rfl⟩, hv⟩⟩
    · intro e he
      have hev := grid_isValid s s e he
      have hne := (grid_isSimple s s).2.1 e he
      let b1 : Fin (apexGrid s).n := ⟨e.1, by simp only [apexGrid]; simp only [grid] at hev; omega⟩
      let b2 : Fin (apexGrid s).n := ⟨e.2, by simp only [apexGrid]; simp only [grid] at hev; omega⟩
      have hadj_a : (apexGrid s).adj.Adj b1.1 b2.1 :=
        apexGrid_adj_grid ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨z1, hz1, z2, hz2, hstep⟩ := hSupp_join b1 b2 hadj_a
      obtain ⟨p1, hz1P, hb1P⟩ := hpart_of_Supp b1 z1 hz1
      obtain ⟨p2, hz2P, hb2P⟩ := hpart_of_Supp b2 z2 hz2
      let k1 := eI.symm p1
      let k2 := eI.symm p2
      have h1in : ∀ t : Fin D.k, k1.1 ∈ D.bag t.1 → e.1 ∈ D'.bag t.1 := fun t ht => by
        rw [hD'_bag t]
        exact Finset.mem_biUnion.mpr ⟨k1.1, ht, by
          simp only [gridLab, k1.2, ↓reduceDIte, Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨b1, by simpa [k1] using hb1P, rfl⟩, hev.1⟩⟩
      have h2in : ∀ t : Fin D.k, k2.1 ∈ D.bag t.1 → e.2 ∈ D'.bag t.1 := fun t ht => by
        rw [hD'_bag t]
        exact Finset.mem_biUnion.mpr ⟨k2.1, ht, by
          simp only [gridLab, k2.2, ↓reduceDIte, Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨b2, by simpa [k2] using hb2P, rfl⟩, hev.2⟩⟩
      by_cases hkeq : k1 = k2
      · obtain ⟨t, ht⟩ := hD_td.2.2.2.2.2.1 k1.1 (by rw [hIn]; exact k1.2)
        exact ⟨⟨t.1, hD'_k.symm ▸ t.2⟩, h1in t ht, h2in t (hkeq ▸ ht)⟩
      · have hadjI : I.adj.Adj k1.1 k2.1 := by
          rw [hI_adj k1 k2]
          refine ⟨hkeq, z1, by simpa [k1] using hz1P, z2, by simpa [k2] using hz2P, ?_⟩
          rcases hstep with rfl | h
          · exact (Finset.disjoint_left.mp (hPartV_disj p1 p2 (fun eq => hkeq (congrArg eI.symm eq))) hz1P hz2P).elim
          · exact h
        obtain ⟨_, eI', heI', hJI⟩ := hadjI
        obtain ⟨t, ht1, ht2⟩ := hD_td.2.2.2.2.2.2.1 eI' heI'
        refine ⟨⟨t.1, hD'_k.symm ▸ t.2⟩, ?_, ?_⟩
        · rcases hJI with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1in t (h1 ▸ ht1)
          · exact h1in t (h2 ▸ ht2)
        · rcases hJI with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2in t (h2 ▸ ht2)
          · exact h2in t (h1 ▸ ht1)
    · intro v hv
      let bv : Fin (apexGrid s).n := ⟨v, by simp only [apexGrid]; simp only [grid] at hv; omega⟩
      have hocc := occSet_connected_of_isConnectedSet hD_td (hISupp_sub bv) (hISupp_conn bv)
      let eT : Fin D.k ≃ Fin D'.k := finCongr hD'_k.symm
      have hmem_iff : ∀ t : Fin D.k, v ∈ D'.bag (eT t).1 ↔ ∃ k ∈ ISupp bv, k ∈ D.bag t.1 := by
        intro t
        change v ∈ D'.bag t.1 ↔ _
        rw [hD'_bag t, Finset.mem_biUnion]
        constructor
        · rintro ⟨k, hkD, hvk⟩
          dsimp only [gridLab] at hvk
          split_ifs at hvk with hk_lt
          · obtain ⟨himg, _⟩ := Finset.mem_filter.mp hvk
            obtain ⟨b', hb', hbv_eq⟩ := Finset.mem_image.mp himg
            have hbe : b' = bv := Fin.ext hbv_eq
            subst hbe
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hIn]; exact hk_lt), hk_lt, hb'⟩, hkD⟩
          · simp at hvk
        · rintro ⟨k, hkS, hkD⟩
          obtain ⟨hk_lt, hbv⟩ := (Finset.mem_filter.mp hkS).2
          exact ⟨k, hkD, by
            simp only [gridLab, hk_lt, ↓reduceDIte, Finset.mem_filter, Finset.mem_image]
            exact ⟨⟨bv, hbv, rfl⟩, hv⟩⟩
      let f : {t : Fin D.k | ∃ k ∈ (ISupp bv : Set ℕ), k ∈ D.bag t.1} →
          {t : Fin D'.k | v ∈ D'.bag t.1} := fun x => ⟨eT x.1, (hmem_iff x.1).mpr x.2⟩
      have hsurj : Function.Surjective f := fun ⟨t', ht'⟩ =>
        ⟨⟨eT.symm t', (hmem_iff (eT.symm t')).mp (by simpa using ht')⟩, Subtype.ext (by simp [f])⟩
      have hadj_map : ∀ a b, (D.tree.induce _).Adj a b → (D'.tree.induce _).Adj (f a) (f b) := by
        intro a b hab
        simpa [f, TreeDecomp.tree, D', eT] using hab
      obtain ⟨⟨a₀, ha₀⟩⟩ := hocc.nonempty
      refine { nonempty := ⟨f ⟨a₀, ha₀⟩⟩, preconnected := fun x y => ?_ }
      obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      obtain ⟨w⟩ := hocc.preconnected a b
      exact ⟨w.map ⟨f, fun {u v} huv => hadj_map u v huv⟩⟩
  -- Every bag of `D'` has cardinality `< s`!
  have hD'_small : ∀ t : Fin D'.k, (D'.bag t.1).card < s := by
    intro t
    have ht : t.1 < D.k := hD'_k ▸ t.2
    rw [hD'_bag ⟨t.1, ht⟩]
    have hbw : (D.bag t.1).card ≤ planarForcingBound (apexGridExclN g v) + 1 := by
      have hlt : (D.bag t.1).card < planarForcingBound (apexGridExclN g v) + 2 := hD_w ⟨t.1, ht⟩
      omega
    calc ((D.bag t.1).biUnion gridLab).card
        ≤ ∑ k ∈ D.bag t.1, (gridLab k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ D.bag t.1, w := Finset.sum_le_sum fun k _ => hgridLab_card k
      _ = (D.bag t.1).card * w := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (planarForcingBound (apexGridExclN g v) + 1) * w := Nat.mul_le_mul_right w hbw
      _ < s := by unfold apexGridExclSide at hs; rw [Nat.mul_comm]; omega
  -- Contradicts `grid_minor_bag_card_ge`!
  obtain ⟨t, ht⟩ := grid_minor_bag_card_ge hD'_td (Graph.HasMinor.refl (grid_isValid s s))
  exact absurd ht (not_le.mpr (hD'_small t))

end MinorDecomp
