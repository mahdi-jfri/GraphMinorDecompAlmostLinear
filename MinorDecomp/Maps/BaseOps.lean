module

public import MinorDecomp.Maps.KeepSurface
import MinorDecomp.Wram.FastArithHook

/-!
# Surface-preserving operations on `BaseMap` and marking real edges

This file lifts three surface-preserving operations of `MinorDecomp/Maps/KeepSurface.lean` to
`BaseMap` (`BaseMap.addEdge`, `BaseMap.addLeaf`, `BaseMap.addLoop`),
where every newly added edge is non-real (`real = false`) and every newly added vertex is
unlabeled (`lab = none`). For each operation, we prove:

- `BaseMap.IsValid` is preserved.
- The base graph (`IsNode`, `BaseAdj`) is unchanged.
- `NodeMap.AppearsAround` is preserved on untouched faces (and on the modified face for `addLeaf`
  and `addLoop`).

We also define `BaseMap.markReal M x` (marking a non-real edge real when its ends are labeled,
distinct, and not yet joined by a real edge) and prove that it preserves `BaseMap.IsValid` and
adds exactly that edge to `BaseAdj`.
-/

namespace MinorDecomp

public section

namespace BaseMap

/-! ## Helper: `IsValid` facts on `BaseMap` and `NodeMap` -/

theorem IsValid.isClosed {M : BaseMap} (h : M.IsValid) : M.IsClosed := h.1.1

theorem IsValid.lab_t1 {M : BaseMap} (h : M.IsValid) (x : Fin M.F) : M.lab (M.t1 x) = M.lab x :=
  (h.1.2.1 x).1

theorem IsValid.lab_t2 {M : BaseMap} (h : M.IsValid) (x : Fin M.F) : M.lab (M.t2 x) = M.lab x :=
  (h.1.2.1 x).2

theorem IsValid.lab_eq_of_sameVertex {M : BaseMap} (h : M.IsValid) {x y : Fin M.F}
    (hsv : M.SameVertex x y) : M.lab x = M.lab y := by
  rw [Map.sameVertex_iff_eqvGen] at hsv
  induction hsv with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact (h.lab_t1 a).symm
    · exact (h.lab_t2 a).symm

theorem IsValid.real_t0 {M : BaseMap} (h : M.IsValid) (x : Fin M.F) : M.real (M.t0 x) = M.real x :=
  (h.2.1 x).1

theorem IsValid.real_t2 {M : BaseMap} (h : M.IsValid) (x : Fin M.F) : M.real (M.t2 x) = M.real x :=
  (h.2.1 x).2

private theorem sameEdge_ext_old_iff {M : Map} {t1' : Fin (M.F + 4) → Fin (M.F + 4)} {u v : Fin M.F} :
    (Map.mk (M.F + 4) M.extT0 t1' M.extT2).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  let M' : Map := ⟨M.F + 4, M.extT0, t1', M.extT2⟩
  let cls : Fin (M.F + 4) → Option (Quot M.eStep) := fun z =>
    if h : z.1 < M.F then some (Quot.mk M.eStep ⟨z.1, h⟩) else none
  constructor
  · intro h
    rw [Map.sameEdge_iff_eqvGen] at h
    have heq : cls (M.oldFlag u) = cls (M.oldFlag v) :=
      eqvGen_cls_eq cls (fun a b hab => by
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT0 (M.oldFlag w))
            rw [Map.extT0_old]
            simp only [cls, Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
            exact congrArg some (M.sameEdge_t0 w)
          · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
          · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
            rw [Map.extT2_old]
            simp only [cls, Map.oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
            exact congrArg some (M.sameEdge_t2 w)
          · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
          · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]) h
    simp only [cls, Map.oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    rw [Map.sameEdge_iff_eqvGen]
    exact eqvGen_map M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Or.inl (M.extT0_old a).symm
      · exact Or.inr (M.extT2_old a).symm) (Map.sameEdge_iff_eqvGen.mp h)

/-! ## 1. `BaseMap.addEdge` -/

/-- Add a non-real edge inside a face of `M` between corners `x` and `y`. -/
abbrev addEdge (M : BaseMap) (x y : Fin M.F) : BaseMap where
  toMap := M.toMap.addEdge x y
  lab z :=
    if h : z.1 < M.F then M.lab ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
    else M.lab y
  real z := if h : z.1 < M.F then M.real ⟨z.1, h⟩ else false

section AddEdge

variable {M : BaseMap} {x y : Fin M.F}

theorem addEdge_isValid (hM : M.IsValid) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).IsValid := by
  have hC := hM.isClosed
  have hlab_old : ∀ u : Fin M.F, (M.addEdge x y).lab (M.toMap.oldFlag u) = M.lab u := fun u => by
    simp [addEdge, Map.oldFlag, u.2]
  have hreal_old : ∀ u : Fin M.F, (M.addEdge x y).real (M.toMap.oldFlag u) = M.real u := fun u => by
    simp [addEdge, Map.oldFlag, u.2]
  have hlab_new0 : (M.addEdge x y).lab M.toMap.newFlag0 = M.lab x := by simp [addEdge, Map.newFlag0]
  have hlab_new1 : (M.addEdge x y).lab M.toMap.newFlag1 = M.lab y := by simp [addEdge, Map.newFlag1]
  have hlab_new2 : (M.addEdge x y).lab M.toMap.newFlag2 = M.lab x := by simp [addEdge, Map.newFlag2]
  have hlab_new3 : (M.addEdge x y).lab M.toMap.newFlag3 = M.lab y := by simp [addEdge, Map.newFlag3]
  have hsv_new : ∀ z : Fin (M.addEdge x y).F,
      ∃ u : Fin M.F, (M.addEdge x y).lab z = M.lab u ∧
        (M.addEdge x y).SameVertex z (M.toMap.oldFlag u) := by
    intro z
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, hlab_old u, Map.sameVertex_refl _ _⟩
    · refine ⟨x, hlab_new0, ?_⟩
      exact (Map.sameVertex_t1 (M.toMap.addEdge x y) M.toMap.newFlag0).trans (by
        rw [show (M.toMap.addEdge x y).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by simp [Map.addEdge, Map.newFlag0]])
    · refine ⟨M.t1 y, by rw [hlab_new1, hM.lab_t1], ?_⟩
      exact (Map.sameVertex_t1 (M.toMap.addEdge x y) M.toMap.newFlag1).trans (by
        rw [show (M.toMap.addEdge x y).t1 M.toMap.newFlag1 = M.toMap.oldFlag (M.t1 y) by simp [Map.addEdge, Map.newFlag1]])
    · refine ⟨M.t1 x, by rw [hlab_new2, hM.lab_t1], ?_⟩
      exact (Map.sameVertex_t1 (M.toMap.addEdge x y) M.toMap.newFlag2).trans (by
        rw [show (M.toMap.addEdge x y).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) by simp [Map.addEdge, Map.newFlag2]])
    · refine ⟨y, hlab_new3, ?_⟩
      exact (Map.sameVertex_t1 (M.toMap.addEdge x y) M.toMap.newFlag3).trans (by
        rw [show (M.toMap.addEdge x y).t1 M.toMap.newFlag3 = M.toMap.oldFlag y by simp [Map.addEdge, Map.newFlag3]])
  refine ⟨⟨Map.addEdge_isClosed hC hxy hne, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_⟩
    · rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · rcases h1.symm with rfl
          rw [show (M.addEdge x y).t1 (M.toMap.oldFlag x) = M.toMap.newFlag0 by simp [Map.addEdge, Map.oldFlag, x.2]]
          rw [hlab_new0, hlab_old]
        · by_cases h2 : u = M.t1 x
          · rcases h2 with rfl
            rw [show (M.addEdge x y).t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag2 by simp [Map.addEdge, Map.oldFlag, (M.t1 x).2, hC.t1_ne x]]
            rw [hlab_new2, hlab_old, hM.lab_t1]
          · by_cases h3 : u = y
            · rcases h3.symm with rfl
              have hne' : y ≠ x := hne.symm
              have hne2 : y ≠ M.t1 x := fun h => hC.not_sameFaceOrbit_t1 x (by rw [← h]; exact hxy)
              rw [show (M.addEdge x y).t1 (M.toMap.oldFlag y) = M.toMap.newFlag3 by simp [Map.addEdge, Map.oldFlag, y.2, hne', hne2]]
              rw [hlab_new3, hlab_old]
            · by_cases h4 : u = M.t1 y
              · rcases h4 with rfl
                have h1' : M.t1 y ≠ x := fun h => by
                  have h1o : M.SameFaceOrbit (M.t0 x) (M.t1 y) :=
                    Map.sameFaceOrbit_trans (hC.sameFaceOrbit_t0_iff.mpr (by rw [hC.t0_t0]; exact hxy))
                      (hC.sameFaceOrbit_t0_t1 y)
                  rw [h] at h1o
                  exact hC.sameFaceOrbit_disjoint_t0 x x ⟨M.toMap.sameFaceOrbit_refl x, h1o⟩
                have h2' : M.t1 y ≠ M.t1 x := fun h => hne (hC.t1_injective h).symm
                have h3' : M.t1 y ≠ y := hC.t1_ne y
                rw [show (M.addEdge x y).t1 (M.toMap.oldFlag (M.t1 y)) = M.toMap.newFlag1 by
                  simp [Map.addEdge, Map.oldFlag, (M.t1 y).2, h1', h2', h3']]
                rw [hlab_new1, hlab_old, hM.lab_t1]
              · rw [show (M.addEdge x y).t1 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t1 u) by
                  simp [Map.addEdge, Map.oldFlag, u.2, h1, h2, h3, h4]]
                rw [hlab_old, hlab_old, hM.lab_t1]
      · rw [show (M.addEdge x y).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by simp [addEdge, Map.addEdge, Map.newFlag0], hlab_old, hlab_new0]
      · rw [show (M.addEdge x y).t1 M.toMap.newFlag1 = M.toMap.oldFlag (M.t1 y) by simp [addEdge, Map.addEdge, Map.newFlag1], hlab_old, hM.lab_t1, hlab_new1]
      · rw [show (M.addEdge x y).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) by simp [addEdge, Map.addEdge, Map.newFlag2], hlab_old, hM.lab_t1, hlab_new2]
      · rw [show (M.addEdge x y).t1 M.toMap.newFlag3 = M.toMap.oldFlag y by simp [addEdge, Map.addEdge, Map.newFlag3], hlab_old, hlab_new3]
    · rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change (M.addEdge x y).lab (M.toMap.extT2 (M.toMap.oldFlag u)) = _
        rw [Map.extT2_old, hlab_old, hlab_old, hM.lab_t2]
      · change (M.addEdge x y).lab (M.toMap.extT2 M.toMap.newFlag0) = _; rw [Map.extT2_new0, hlab_new2, hlab_new0]
      · change (M.addEdge x y).lab (M.toMap.extT2 M.toMap.newFlag1) = _; rw [Map.extT2_new1, hlab_new3, hlab_new1]
      · change (M.addEdge x y).lab (M.toMap.extT2 M.toMap.newFlag2) = _; rw [Map.extT2_new2, hlab_new0, hlab_new2]
      · change (M.addEdge x y).lab (M.toMap.extT2 M.toMap.newFlag3) = _; rw [Map.extT2_new3, hlab_new1, hlab_new3]
  · intro a b v ha hb
    obtain ⟨u, hu, hau⟩ := hsv_new a
    obtain ⟨w, hw, hbw⟩ := hsv_new b
    have huv : M.SameVertex u w := hM.1.2.2 u w v (hu.symm.trans ha) (hw.symm.trans hb)
    exact hau.trans (((Map.sameVertex_addEdge_old_iff hC hxy hne).mpr huv).trans hbw.symm)
  · intro z
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · change (M.addEdge x y).real (M.toMap.extT0 (M.toMap.oldFlag u)) = _
        rw [Map.extT0_old, hreal_old, hreal_old, hM.real_t0]
      · change (M.addEdge x y).real (M.toMap.extT2 (M.toMap.oldFlag u)) = _
        rw [Map.extT2_old, hreal_old, hreal_old, hM.real_t2]
    all_goals
      refine ⟨?_, ?_⟩
      · change (M.addEdge x y).real (M.toMap.extT0 _) = _
        simp [addEdge, Map.extT0, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
      · change (M.addEdge x y).real (M.toMap.extT2 _) = _
        simp [addEdge, Map.extT2, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
  · intro z hz
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [hreal_old] at hz
      have h0 : (M.addEdge x y).t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) := M.toMap.extT0_old u
      rw [h0, hlab_old, hlab_old]
      exact hM.2.2.1 u hz
    all_goals simp [addEdge, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at hz
  · intro a b ha hb hpair
    rcases M.toMap.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rcases M.toMap.cases_add4 b with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [hreal_old] at ha hb
        have h0u : (M.addEdge x y).t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) := M.toMap.extT0_old u
        have h0w : (M.addEdge x y).t0 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t0 w) := M.toMap.extT0_old w
        rw [h0u, h0w, hlab_old, hlab_old, hlab_old, hlab_old] at hpair
        exact sameEdge_ext_old_iff.mpr (hM.2.2.2 u w ha hb hpair)
      all_goals simp [addEdge, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at hb
    all_goals simp [addEdge, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at ha

theorem addEdge_isNode_iff (M : BaseMap) (x y : Fin M.F) (v : ℕ) :
    (M.addEdge x y).IsNode v ↔ M.IsNode v := by
  constructor
  · rintro ⟨z, hz⟩
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · simp only [addEdge, Map.oldFlag, u.2, ↓reduceDIte] at hz; exact ⟨u, hz⟩
    · simp only [addEdge, Map.newFlag0, lt_self_iff_false, ↓reduceDIte, true_or, ↓reduceIte] at hz; exact ⟨x, hz⟩
    · simp only [addEdge, Map.newFlag1, show ¬ M.F + 1 < M.F by omega, ↓reduceDIte,
        show ¬ (M.F + 1 = M.F ∨ M.F + 1 = M.F + 2) by omega, ↓reduceIte] at hz; exact ⟨y, hz⟩
    · simp only [addEdge, Map.newFlag2, show ¬ M.F + 2 < M.F by omega, ↓reduceDIte, or_true, ↓reduceIte] at hz; exact ⟨x, hz⟩
    · simp only [addEdge, Map.newFlag3, show ¬ M.F + 3 < M.F by omega, ↓reduceDIte,
        show ¬ (M.F + 3 = M.F ∨ M.F + 3 = M.F + 2) by omega, ↓reduceIte] at hz; exact ⟨y, hz⟩
  · rintro ⟨u, hu⟩
    exact ⟨M.toMap.oldFlag u, by simp [addEdge, Map.oldFlag, u.2, hu]⟩

theorem addEdge_appearsAround_untouched (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y)
    {f₀ : Fin M.F} (hf : ¬ M.SameFace x f₀) {ω : List ℕ} (ha : M.AppearsAround f₀ ω) :
    (M.addEdge x y).AppearsAround (M.toMap.oldFlag f₀) ω := by
  obtain ⟨f, hff, pos, hmono, hlt, hlab⟩ := ha
  have hnf : ¬ M.SameFace x f := fun h => hf (h.trans hff.symm)
  have hiter : ∀ n, (M.toMap.addEdge x y).faceStep^[n] (M.toMap.oldFlag f) =
      M.toMap.oldFlag (M.faceStep^[n] f) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addEdge_faceStep_untouched hM hxy
        (fun h => hnf (h.trans (M.toMap.sameFace_faceStep_iterate f n).symm))
  have hsf : (M.addEdge x y).SameFace (M.toMap.oldFlag f₀) (M.toMap.oldFlag f) := by
    have hwalk : ∀ w₁ w₂ : Fin M.F, Relation.EqvGen M.fStep w₁ w₂ → ¬ M.SameFace x w₁ →
        Relation.EqvGen (M.toMap.addEdge x y).fStep (M.toMap.oldFlag w₁) (M.toMap.oldFlag w₂) := by
      intro w₁ w₂ hw
      induction hw with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm c d hcd ih =>
        intro hnd; exact (ih (fun hc => hnd (hc.trans (Quot.eqvGen_sound hcd)))).symm
      | trans c d e hcd _ ih1 ih2 =>
        intro hnc; exact Relation.EqvGen.trans _ _ _ (ih1 hnc)
          (ih2 (fun hd => hnc (hd.trans (Quot.eqvGen_sound hcd).symm)))
      | rel c d hcd =>
        intro hnc
        rcases hcd with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (M.toMap.extT0_old c).symm)
        · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
          have h1 : c ≠ x := fun h => hnc (by rw [h]; exact M.toMap.sameFace_refl x)
          have h2 : c ≠ M.t1 x := fun h => hnc (by rw [h]; exact M.toMap.sameFace_t1 x)
          have h3 : c ≠ y := fun h => hnc (by rw [h]; exact Map.IsClosed.sameFace_of_sameFaceOrbit hxy)
          have h4 : c ≠ M.t1 y := fun h => hnc (by rw [h]; exact (Map.IsClosed.sameFace_of_sameFaceOrbit hxy).trans (M.toMap.sameFace_t1 y))
          simp [Map.addEdge, Map.oldFlag, c.2, h1, h2, h3, h4]
    exact Map.sameFace_iff_eqvGen.mpr (hwalk f₀ f (Map.sameFace_iff_eqvGen.mp hff) hf)
  refine ⟨M.toMap.oldFlag f, hsf, pos, hmono, ?_, ?_⟩
  · intro i
    change pos i < (M.toMap.addEdge x y).faceLength (M.toMap.oldFlag f)
    rw [Map.addEdge_faceLength_untouched hM hxy hnf]
    exact hlt i
  · intro i
    change (M.addEdge x y).lab ((M.toMap.addEdge x y).faceStep^[pos i] (M.toMap.oldFlag f)) = some ω[i]
    rw [hiter (pos i)]
    simp [addEdge, Map.oldFlag, (M.faceStep^[pos i] f).2, hlab i]

end AddEdge

section SubdivideEdge

variable {M : BaseMap} {x : Fin M.F}

end SubdivideEdge

/-! ## 2. `BaseMap.addLeaf` -/

/-- Add a new unlabeled leaf vertex inside the face of `x`, joined to corner `x` by a non-real edge. -/
abbrev addLeaf (M : BaseMap) (x : Fin M.F) : BaseMap where
  toMap := M.toMap.addLeaf x
  lab z :=
    if h : z.1 < M.F then M.lab ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
    else none
  real z := if h : z.1 < M.F then M.real ⟨z.1, h⟩ else false

section AddLeaf

variable {M : BaseMap} {x : Fin M.F}

theorem addLeaf_isValid (hM : M.IsValid) : (M.addLeaf x).IsValid := by
  have hC := hM.isClosed
  have hlab_old : ∀ u : Fin M.F, (M.addLeaf x).lab (M.toMap.oldFlag u) = M.lab u := fun u => by
    simp [addLeaf, Map.oldFlag, u.2]
  have hreal_old : ∀ u : Fin M.F, (M.addLeaf x).real (M.toMap.oldFlag u) = M.real u := fun u => by
    simp [addLeaf, Map.oldFlag, u.2]
  have hlab_new0 : (M.addLeaf x).lab M.toMap.newFlag0 = M.lab x := by simp [addLeaf, Map.newFlag0]
  have hlab_new1 : (M.addLeaf x).lab M.toMap.newFlag1 = none := by simp [addLeaf, Map.newFlag1]
  have hlab_new2 : (M.addLeaf x).lab M.toMap.newFlag2 = M.lab x := by simp [addLeaf, Map.newFlag2]
  have hlab_new3 : (M.addLeaf x).lab M.toMap.newFlag3 = none := by simp [addLeaf, Map.newFlag3]
  have hsv_new : ∀ z : Fin (M.addLeaf x).F, ∀ v : ℕ, (M.addLeaf x).lab z = some v →
      ∃ u : Fin M.F, M.lab u = some v ∧ (M.addLeaf x).SameVertex z (M.toMap.oldFlag u) := by
    intro z v hz
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [hlab_old] at hz; exact ⟨u, hz, Map.sameVertex_refl _ _⟩
    · rw [hlab_new0] at hz
      refine ⟨x, hz, (Map.sameVertex_t1 (M.toMap.addLeaf x) M.toMap.newFlag0).trans ?_⟩
      rw [show (M.toMap.addLeaf x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by simp [Map.addLeaf, Map.newFlag0]]
    · rw [hlab_new1] at hz; cases hz
    · rw [hlab_new2] at hz
      refine ⟨M.t1 x, by rw [hM.lab_t1, hz], (Map.sameVertex_t1 (M.toMap.addLeaf x) M.toMap.newFlag2).trans ?_⟩
      rw [show (M.toMap.addLeaf x).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) by simp [Map.addLeaf, Map.newFlag2]]
    · rw [hlab_new3] at hz; cases hz
  refine ⟨⟨Map.addLeaf_isClosed hC x, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_⟩
    · rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · rcases h1.symm with rfl
          rw [show (M.addLeaf x).t1 (M.toMap.oldFlag x) = M.toMap.newFlag0 by simp [Map.addLeaf, Map.oldFlag, x.2]]
          rw [hlab_new0, hlab_old]
        · by_cases h2 : u = M.t1 x
          · rcases h2 with rfl
            rw [show (M.addLeaf x).t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag2 by simp [Map.addLeaf, Map.oldFlag, (M.t1 x).2, hC.t1_ne x]]
            rw [hlab_new2, hlab_old, hM.lab_t1]
          · rw [show (M.addLeaf x).t1 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t1 u) by simp [Map.addLeaf, Map.oldFlag, u.2, h1, h2]]
            rw [hlab_old, hlab_old, hM.lab_t1]
      · rw [show (M.addLeaf x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by simp [addLeaf, Map.addLeaf, Map.newFlag0], hlab_old, hlab_new0]
      · rw [show (M.addLeaf x).t1 M.toMap.newFlag1 = M.toMap.newFlag3 by simp [addLeaf, Map.addLeaf, Map.newFlag1], hlab_new3, hlab_new1]
      · rw [show (M.addLeaf x).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) by simp [addLeaf, Map.addLeaf, Map.newFlag2], hlab_old, hM.lab_t1, hlab_new2]
      · rw [show (M.addLeaf x).t1 M.toMap.newFlag3 = M.toMap.newFlag1 by simp [addLeaf, Map.addLeaf, Map.newFlag3], hlab_new1, hlab_new3]
    · rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change (M.addLeaf x).lab (M.toMap.extT2 (M.toMap.oldFlag u)) = _
        rw [Map.extT2_old, hlab_old, hlab_old, hM.lab_t2]
      · change (M.addLeaf x).lab (M.toMap.extT2 M.toMap.newFlag0) = _; rw [Map.extT2_new0, hlab_new2, hlab_new0]
      · change (M.addLeaf x).lab (M.toMap.extT2 M.toMap.newFlag1) = _; rw [Map.extT2_new1, hlab_new3, hlab_new1]
      · change (M.addLeaf x).lab (M.toMap.extT2 M.toMap.newFlag2) = _; rw [Map.extT2_new2, hlab_new0, hlab_new2]
      · change (M.addLeaf x).lab (M.toMap.extT2 M.toMap.newFlag3) = _; rw [Map.extT2_new3, hlab_new1, hlab_new3]
  · intro a b v ha hb
    obtain ⟨u, hu, hau⟩ := hsv_new a v ha
    obtain ⟨w, hw, hbw⟩ := hsv_new b v hb
    exact hau.trans (((Map.sameVertex_addLeaf_old_iff hC x).mpr (hM.1.2.2 u w v hu hw)).trans hbw.symm)
  · intro z
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · change (M.addLeaf x).real (M.toMap.extT0 (M.toMap.oldFlag u)) = _
        rw [Map.extT0_old, hreal_old, hreal_old, hM.real_t0]
      · change (M.addLeaf x).real (M.toMap.extT2 (M.toMap.oldFlag u)) = _
        rw [Map.extT2_old, hreal_old, hreal_old, hM.real_t2]
    all_goals
      refine ⟨?_, ?_⟩
      · change (M.addLeaf x).real (M.toMap.extT0 _) = _
        simp [addLeaf, Map.extT0, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
      · change (M.addLeaf x).real (M.toMap.extT2 _) = _
        simp [addLeaf, Map.extT2, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
  · intro z hz
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [hreal_old] at hz
      have h0 : (M.addLeaf x).t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) := M.toMap.extT0_old u
      rw [h0, hlab_old, hlab_old]
      exact hM.2.2.1 u hz
    all_goals simp [addLeaf, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at hz
  · intro a b ha hb hpair
    rcases M.toMap.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rcases M.toMap.cases_add4 b with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [hreal_old] at ha hb
        have h0u : (M.addLeaf x).t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) := M.toMap.extT0_old u
        have h0w : (M.addLeaf x).t0 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t0 w) := M.toMap.extT0_old w
        rw [h0u, h0w, hlab_old, hlab_old, hlab_old, hlab_old] at hpair
        exact sameEdge_ext_old_iff.mpr (hM.2.2.2 u w ha hb hpair)
      all_goals simp [addLeaf, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at hb
    all_goals simp [addLeaf, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at ha

theorem addLeaf_isNode_iff (M : BaseMap) (x : Fin M.F) (v : ℕ) :
    (M.addLeaf x).IsNode v ↔ M.IsNode v := by
  constructor
  · rintro ⟨z, hz⟩
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · simp only [addLeaf, Map.oldFlag, u.2, ↓reduceDIte] at hz; exact ⟨u, hz⟩
    · simp only [addLeaf, Map.newFlag0, lt_self_iff_false, ↓reduceDIte, true_or, ↓reduceIte] at hz; exact ⟨x, hz⟩
    · simp [addLeaf, Map.newFlag1] at hz
    · simp only [addLeaf, Map.newFlag2, show ¬ M.F + 2 < M.F by omega, ↓reduceDIte, or_true, ↓reduceIte] at hz; exact ⟨x, hz⟩
    · simp [addLeaf, Map.newFlag3] at hz
  · rintro ⟨u, hu⟩
    exact ⟨M.toMap.oldFlag u, by simp [addEdge, addLeaf, Map.oldFlag, u.2, hu]⟩

theorem addLeaf_appearsAround_untouched (hM : M.IsClosed)
    {f₀ : Fin M.F} (hf : ¬ M.SameFace x f₀) {ω : List ℕ} (ha : M.AppearsAround f₀ ω) :
    (M.addLeaf x).AppearsAround (M.toMap.oldFlag f₀) ω := by
  obtain ⟨f, hff, pos, hmono, hlt, hlab⟩ := ha
  have hnf : ¬ M.SameFace x f := fun h => hf (h.trans hff.symm)
  have hiter : ∀ n, (M.toMap.addLeaf x).faceStep^[n] (M.toMap.oldFlag f) =
      M.toMap.oldFlag (M.faceStep^[n] f) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addLeaf_faceStep_untouched M.toMap x
        (fun h => hnf (h.trans (M.toMap.sameFace_faceStep_iterate f n).symm))
  refine ⟨M.toMap.oldFlag f, (Map.sameFace_addLeaf_old_iff hM x).mpr hff, pos, hmono, ?_, ?_⟩
  · intro i
    change pos i < (M.toMap.addLeaf x).faceLength (M.toMap.oldFlag f)
    rw [Map.addLeaf_faceLength_untouched M.toMap x hnf]
    exact hlt i
  · intro i
    change (M.addLeaf x).lab ((M.toMap.addLeaf x).faceStep^[pos i] (M.toMap.oldFlag f)) = some ω[i]
    rw [hiter (pos i)]
    simp [addLeaf, Map.oldFlag, (M.faceStep^[pos i] f).2, hlab i]

end AddLeaf

/-! ## 3. `BaseMap.addLoop` -/

/-- Add a non-real untwisted loop at corner `x` inside its face. -/
abbrev addLoop (M : BaseMap) (x : Fin M.F) : BaseMap where
  toMap := M.toMap.addLoop x
  lab z := if h : z.1 < M.F then M.lab ⟨z.1, h⟩ else M.lab x
  real z := if h : z.1 < M.F then M.real ⟨z.1, h⟩ else false

section AddLoop

variable {M : BaseMap} {x : Fin M.F}

theorem addLoop_isValid (hM : M.IsValid) : (M.addLoop x).IsValid := by
  have hC := hM.isClosed
  have hlab_old : ∀ u : Fin M.F, (M.addLoop x).lab (M.toMap.oldFlag u) = M.lab u := fun u => by
    simp [addLoop, Map.oldFlag, u.2]
  have hreal_old : ∀ u : Fin M.F, (M.addLoop x).real (M.toMap.oldFlag u) = M.real u := fun u => by
    simp [addLoop, Map.oldFlag, u.2]
  have hlab_new0 : (M.addLoop x).lab M.toMap.newFlag0 = M.lab x := by simp [addLoop, Map.newFlag0]
  have hlab_new1 : (M.addLoop x).lab M.toMap.newFlag1 = M.lab x := by simp [addLoop, Map.newFlag1]
  have hlab_new2 : (M.addLoop x).lab M.toMap.newFlag2 = M.lab x := by simp [addLoop, Map.newFlag2]
  have hlab_new3 : (M.addLoop x).lab M.toMap.newFlag3 = M.lab x := by simp [addLoop, Map.newFlag3]
  have hsv_new : ∀ z : Fin (M.addLoop x).F,
      ∃ u : Fin M.F, (M.addLoop x).lab z = M.lab u ∧
        (M.addLoop x).SameVertex z (M.toMap.oldFlag u) := by
    intro z
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, hlab_old u, Map.sameVertex_refl _ _⟩
    · refine ⟨x, hlab_new0, (Map.sameVertex_t1 (M.toMap.addLoop x) M.toMap.newFlag0).trans ?_⟩
      rw [show (M.toMap.addLoop x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by simp [Map.addLoop, Map.newFlag0]]
    · refine ⟨M.t1 x, by rw [hlab_new1, hM.lab_t1], (Map.sameVertex_t1 (M.toMap.addLoop x) M.toMap.newFlag1).trans ?_⟩
      rw [show (M.toMap.addLoop x).t1 M.toMap.newFlag1 = M.toMap.oldFlag (M.t1 x) by simp [Map.addLoop, Map.newFlag1]]
    · refine ⟨x, hlab_new2,
        (Map.sameVertex_t2 (M.toMap.addLoop x) M.toMap.newFlag2).trans
          ((Map.sameVertex_t1 (M.toMap.addLoop x) _).trans ?_)⟩
      change (M.toMap.addLoop x).SameVertex ((M.toMap.addLoop x).t1 (M.toMap.extT2 M.toMap.newFlag2)) _
      rw [Map.extT2_new2, show (M.toMap.addLoop x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by simp [Map.addLoop, Map.newFlag0]]
      exact Map.sameVertex_refl _ _
    · refine ⟨M.t1 x, by rw [hlab_new3, hM.lab_t1],
        (Map.sameVertex_t2 (M.toMap.addLoop x) M.toMap.newFlag3).trans
          ((Map.sameVertex_t1 (M.toMap.addLoop x) _).trans ?_)⟩
      change (M.toMap.addLoop x).SameVertex ((M.toMap.addLoop x).t1 (M.toMap.extT2 M.toMap.newFlag3)) _
      rw [Map.extT2_new3, show (M.toMap.addLoop x).t1 M.toMap.newFlag1 = M.toMap.oldFlag (M.t1 x) by simp [Map.addLoop, Map.newFlag1]]
      exact Map.sameVertex_refl _ _
  refine ⟨⟨Map.addLoop_isClosed hC x, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_⟩
    · rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · rcases h1.symm with rfl
          rw [show (M.addLoop x).t1 (M.toMap.oldFlag x) = M.toMap.newFlag0 by simp [Map.addLoop, Map.oldFlag, x.2]]
          rw [hlab_new0, hlab_old]
        · by_cases h2 : u = M.t1 x
          · rcases h2 with rfl
            rw [show (M.addLoop x).t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag1 by simp [Map.addLoop, Map.oldFlag, (M.t1 x).2, hC.t1_ne x]]
            rw [hlab_new1, hlab_old, hM.lab_t1]
          · rw [show (M.addLoop x).t1 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t1 u) by simp [Map.addLoop, Map.oldFlag, u.2, h1, h2]]
            rw [hlab_old, hlab_old, hM.lab_t1]
      · rw [show (M.addLoop x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by simp [addLoop, Map.addLoop, Map.newFlag0], hlab_old, hlab_new0]
      · rw [show (M.addLoop x).t1 M.toMap.newFlag1 = M.toMap.oldFlag (M.t1 x) by simp [addLoop, Map.addLoop, Map.newFlag1], hlab_old, hM.lab_t1, hlab_new1]
      · rw [show (M.addLoop x).t1 M.toMap.newFlag2 = M.toMap.newFlag3 by simp [addLoop, Map.addLoop, Map.newFlag2], hlab_new3, hlab_new2]
      · rw [show (M.addLoop x).t1 M.toMap.newFlag3 = M.toMap.newFlag2 by simp [addLoop, Map.addLoop, Map.newFlag3], hlab_new2, hlab_new3]
    · rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change (M.addLoop x).lab (M.toMap.extT2 (M.toMap.oldFlag u)) = _
        rw [Map.extT2_old, hlab_old, hlab_old, hM.lab_t2]
      all_goals
        change (M.addLoop x).lab (M.toMap.extT2 _) = _
        simp [addLoop, Map.extT2, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
  · intro a b v ha hb
    obtain ⟨u, hu, hau⟩ := hsv_new a
    obtain ⟨w, hw, hbw⟩ := hsv_new b
    exact hau.trans (((Map.sameVertex_addLoop_old_iff hC x).mpr
      (hM.1.2.2 u w v (hu.symm.trans ha) (hw.symm.trans hb))).trans hbw.symm)
  · intro z
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · change (M.addLoop x).real (M.toMap.extT0 (M.toMap.oldFlag u)) = _
        rw [Map.extT0_old, hreal_old, hreal_old, hM.real_t0]
      · change (M.addLoop x).real (M.toMap.extT2 (M.toMap.oldFlag u)) = _
        rw [Map.extT2_old, hreal_old, hreal_old, hM.real_t2]
    all_goals
      refine ⟨?_, ?_⟩
      · change (M.addLoop x).real (M.toMap.extT0 _) = _
        simp [addLoop, Map.extT0, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
      · change (M.addLoop x).real (M.toMap.extT2 _) = _
        simp [addLoop, Map.extT2, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
  · intro z hz
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [hreal_old] at hz
      have h0 : (M.addLoop x).t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) := M.toMap.extT0_old u
      rw [h0, hlab_old, hlab_old]
      exact hM.2.2.1 u hz
    all_goals simp [addLoop, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at hz
  · intro a b ha hb hpair
    rcases M.toMap.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rcases M.toMap.cases_add4 b with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [hreal_old] at ha hb
        have h0u : (M.addLoop x).t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) := M.toMap.extT0_old u
        have h0w : (M.addLoop x).t0 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t0 w) := M.toMap.extT0_old w
        rw [h0u, h0w, hlab_old, hlab_old, hlab_old, hlab_old] at hpair
        exact sameEdge_ext_old_iff.mpr (hM.2.2.2 u w ha hb hpair)
      all_goals simp [addLoop, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at hb
    all_goals simp [addLoop, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at ha

theorem addLoop_isNode_iff (M : BaseMap) (x : Fin M.F) (v : ℕ) :
    (M.addLoop x).IsNode v ↔ M.IsNode v := by
  constructor
  · rintro ⟨z, hz⟩
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · simp only [addLoop, Map.oldFlag, u.2, ↓reduceDIte] at hz; exact ⟨u, hz⟩
    all_goals simp only [addLoop, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3,
      lt_self_iff_false, show ¬ M.F + 1 < M.F by omega, show ¬ M.F + 2 < M.F by omega,
      show ¬ M.F + 3 < M.F by omega, ↓reduceDIte] at hz; exact ⟨x, hz⟩
  · rintro ⟨u, hu⟩
    exact ⟨M.toMap.oldFlag u, by simp [addLoop, Map.oldFlag, u.2, hu]⟩

theorem addLoop_appearsAround_untouched (hM : M.IsClosed)
    {f₀ : Fin M.F} (hf : ¬ M.SameFace x f₀) {ω : List ℕ} (ha : M.AppearsAround f₀ ω) :
    (M.addLoop x).AppearsAround (M.toMap.oldFlag f₀) ω := by
  obtain ⟨f, hff, pos, hmono, hlt, hlab⟩ := ha
  have hnf : ¬ M.SameFace x f := fun h => hf (h.trans hff.symm)
  have hiter : ∀ n, (M.toMap.addLoop x).faceStep^[n] (M.toMap.oldFlag f) =
      M.toMap.oldFlag (M.faceStep^[n] f) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addLoop_faceStep_untouched M.toMap x
        (fun h => hnf (h.trans (M.toMap.sameFace_faceStep_iterate f n).symm))
  refine ⟨M.toMap.oldFlag f, (Map.sameFace_addLoop_old_iff hM x).mpr hff, pos, hmono, ?_, ?_⟩
  · intro i
    change pos i < (M.toMap.addLoop x).faceLength (M.toMap.oldFlag f)
    rw [Map.addLoop_faceLength_untouched M.toMap x hnf]
    exact hlt i
  · intro i
    change (M.addLoop x).lab ((M.toMap.addLoop x).faceStep^[pos i] (M.toMap.oldFlag f)) = some ω[i]
    rw [hiter (pos i)]
    simp [addLoop, Map.oldFlag, (M.faceStep^[pos i] f).2, hlab i]

end AddLoop

/-! ## 4. Marking a non-real edge real (`markReal`) -/

/-- Mark the edge of flag `x` real (all four of its flags). -/
abbrev markReal (M : BaseMap) (x : Fin M.F) : BaseMap where
  toNodeMap := M.toNodeMap
  real z := M.real z || (z == x || z == M.t0 x || z == M.t2 x || z == M.t0 (M.t2 x))

section MarkReal

variable {M : BaseMap} {x : Fin M.F}

private theorem markReal_real_iff (hM : M.IsClosed) (x z : Fin M.F) :
    (M.markReal x).real z = true ↔ M.real z = true ∨ M.SameEdge x z := by
  simp only [markReal, Bool.or_eq_true, beq_iff_eq, Map.sameEdge_iff hM]
  tauto

theorem markReal_isValid (hM : M.IsValid) {u v : ℕ}
    (hu : M.lab x = some u) (hv : M.lab (M.t0 x) = some v) (huv : u ≠ v)
    (hnadj : ¬ M.BaseAdj u v) : (M.markReal x).IsValid := by
  have hC := hM.isClosed
  have hpair_edge : ∀ z : Fin M.F, M.SameEdge x z →
      s(M.lab z, M.lab (M.t0 z)) = s(some u, some v) := by
    intro z hz
    rcases (Map.sameEdge_iff hC).mp hz with h | h | h | h
    · rw [h, hu, hv]
    · rw [h, hC.t0_t0, hu, hv, Sym2.eq_swap]
    · rw [h, hM.lab_t2, hC.t0_t2, hM.lab_t2, hu, hv]
    · rw [h, hC.t0_t0, hM.lab_t2, hC.t0_t2, hM.lab_t2, hu, hv, Sym2.eq_swap]
  refine ⟨hM.1, ?_, ?_, ?_⟩
  · intro z
    refine ⟨Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_⟩
    · rw [markReal_real_iff hC, markReal_real_iff hC, hM.real_t0]
      exact ⟨fun h => h.imp id (fun hs => hs.trans (M.toMap.sameEdge_t0 z).symm),
             fun h => h.imp id (fun hs => hs.trans (M.toMap.sameEdge_t0 z))⟩
    · rw [markReal_real_iff hC, markReal_real_iff hC, hM.real_t2]
      exact ⟨fun h => h.imp id (fun hs => hs.trans (M.toMap.sameEdge_t2 z).symm),
             fun h => h.imp id (fun hs => hs.trans (M.toMap.sameEdge_t2 z))⟩
  · intro z hz
    rw [markReal_real_iff hC] at hz
    rcases hz with hz | hse
    · exact hM.2.2.1 z hz
    · rcases (Map.sameEdge_iff hC).mp hse with h | h | h | h
      · rw [h]; simp [hu, hv, huv]
      · rw [h]; simp [hC.t0_t0, hu, hv, huv.symm]
      · rw [h]; simp [hM.lab_t2, hC.t0_t2, hu, hv, huv]
      · rw [h]; simp [hC.t0_t0, hM.lab_t2, hC.t0_t2, hu, hv, huv.symm]
  · intro a b ha hb hpair
    rw [markReal_real_iff hC] at ha hb
    rcases ha with ha | hsea <;> rcases hb with hb | hseb
    · exact hM.2.2.2 a b ha hb hpair
    · exfalso
      rw [hpair_edge b hseb] at hpair
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnadj ⟨a, ha, h1, h2⟩
      · exact hnadj ⟨M.t0 a, by rw [hM.real_t0, ha], h2, by rw [hC.t0_t0]; exact h1⟩
    · exfalso
      rw [hpair_edge a hsea] at hpair
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnadj ⟨b, hb, h1.symm, h2.symm⟩
      · exact hnadj ⟨M.t0 b, by rw [hM.real_t0, hb], h1.symm, by rw [hC.t0_t0]; exact h2.symm⟩
    · exact hsea.symm.trans hseb

theorem markReal_baseAdj_iff (hM : M.IsValid) {u v : ℕ}
    (hu : M.lab x = some u) (hv : M.lab (M.t0 x) = some v) (a b : ℕ) :
    (M.markReal x).BaseAdj a b ↔ M.BaseAdj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have hC := hM.isClosed
  constructor
  · rintro ⟨z, hz, ha, hb⟩
    rw [markReal_real_iff hC] at hz
    rcases hz with hz | hse
    · exact Or.inl ⟨z, hz, ha, hb⟩
    · rcases (Map.sameEdge_iff hC).mp hse with h | h | h | h
      · rw [h, hu] at ha; rw [h, hv] at hb; exact Or.inr (Or.inl ⟨(Option.some.inj ha).symm, (Option.some.inj hb).symm⟩)
      · rw [h, hv] at ha; rw [h, hC.t0_t0, hu] at hb; exact Or.inr (Or.inr ⟨(Option.some.inj ha).symm, (Option.some.inj hb).symm⟩)
      · rw [h, hM.lab_t2, hu] at ha; rw [h, hC.t0_t2, hM.lab_t2, hv] at hb
        exact Or.inr (Or.inl ⟨(Option.some.inj ha).symm, (Option.some.inj hb).symm⟩)
      · rw [h, hC.t0_t2, hM.lab_t2, hv] at ha; rw [h, hC.t0_t0, hM.lab_t2, hu] at hb
        exact Or.inr (Or.inr ⟨(Option.some.inj ha).symm, (Option.some.inj hb).symm⟩)
  · rintro (⟨z, hz, ha, hb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨z, (markReal_real_iff hC x z).mpr (Or.inl hz), ha, hb⟩
    · exact ⟨x, (markReal_real_iff hC x x).mpr (Or.inr (M.toMap.sameEdge_refl x)), hu, hv⟩
    · exact ⟨M.t0 x, (markReal_real_iff hC x (M.t0 x)).mpr (Or.inr (M.toMap.sameEdge_t0 x)),
        hv, by rw [hC.t0_t0]; exact hu⟩

end MarkReal

end BaseMap

end

end MinorDecomp
