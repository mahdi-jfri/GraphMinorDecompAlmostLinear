module

public import MinorDecomp.Nest.PathOps
public import MinorDecomp.Crooked.Bijection
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# `[KTW, Lemma 4.4]` and non-center society-path separation

This file proves **`[KTW, Lemma 4.4]`** (`arXiv:2010.12397v2`, p. 22) and the planar separation
lemma used for hook-switching in Claim 1 of `[KTW, Lemma 4.5]` (`KTW45.lean`):

1. **Map chord lifting (`addEdge_sameFaceSide_old_iff`, `sameFaceSide_of_sameVertex_avoids`)**:
   adding a chord `(x, y)` inside a face of a closed map preserves `SameFaceSide` for any cycle
   not using the new chord; and moving around any vertex disjoint from a simple cycle preserves
   `SameFaceSide`.
2. **Non-center society-path separation**: any simple path `W` between two distinct society vertices
   whose edges avoid `R.center` traces a simple cycle `Γ_W` in `T.map.addEdge w₀ w₁`, splitting
   `S.sites \ {W.first, W.last}` into two open cyclic arcs, one of which (`nonCenterArc`) lies on
   the side opposite `T.centerFlag`. Every path `P` vertex-disjoint from `W` starting in
   `nonCenterArc` avoids `(R.cells[R.center]'hCyl.1).verts` and (if it ends in `S.sites`) ends in
   `nonCenterArc`; moreover, `nonCenterArc` nests strictly for disjoint paths inside it.
3. **`TracedMap.ktw_lemma_4_4`**: in a cylindrical rendition, every path of a proper crooked
   transaction contains an edge of `(R.cells[R.center]'hCyl.1).edges`.
4. **`TracedMap.nonCenter_hook_arc_empty`** & **`isCrookedPairing_replace_across_empty_arc`**:
   switching one endpoint of a crooked transaction along a non-center path `W` that avoids all
   other transaction paths and meets its own path only before its first `R.center`-edge moves
   across an open cyclic arc of `S.sites` disjoint from `Q.ends`, hence preserves
   `IsCrookedPairing`.
-/

namespace MinorDecomp

/-! ## 1. Map helpers: `addEdge` preserves `SameFaceSide` and vertex-avoidance -/

private theorem addEdge_sameEdge_old_iff' {M : Map} (x y u v : Fin M.F) :
    (M.addEdge x y).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  let M' := M.addEdge x y
  constructor
  · intro h
    have hinv : ∀ a b : Fin M'.F, M'.eStep a b →
        (if ha : a.1 < M.F then some (Quot.mk M.eStep ⟨a.1, ha⟩) else none) =
        (if hb : b.1 < M.F then some (Quot.mk M.eStep ⟨b.1, hb⟩) else none) := by
      intro a b hab
      rcases hab with rfl | rfl
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]
          simp only [Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t0 w)
        · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [Map.newFlag0, Map.newFlag1]
        · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [Map.newFlag0, Map.newFlag1]
        · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [Map.newFlag2, Map.newFlag3]
        · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w]
          simp only [Map.oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t2 w)
        · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
        · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
        · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
        · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
    have heq := eqvGen_cls_eq (fun a : Fin M'.F =>
      if ha : a.1 < M.F then some (Quot.mk M.eStep ⟨a.1, ha⟩) else none) hinv
      (Map.sameEdge_iff_eqvGen.mp h)
    simp only [Map.oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    exact Quot.eqvGen_sound (eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (M.extT0_old a).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (M.extT2_old a).symm))
      (Map.sameEdge_iff_eqvGen.mp h))

private theorem addEdge_not_sameEdge_new_old' {M : Map} (x y : Fin M.F)
    {z : Fin (M.addEdge x y).F} (hz : M.F ≤ z.1) (u : Fin M.F) :
    ¬ (M.addEdge x y).SameEdge z (M.oldFlag u) := by
  let M' := M.addEdge x y
  intro h
  have hinv : ∀ a b : Fin M'.F, M'.eStep a b → decide (a.1 < M.F) = decide (b.1 < M.F) := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]
        simp [Map.oldFlag, w.2, (M.t0 w).2]
      · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [Map.newFlag2, Map.newFlag3]
      · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [Map.newFlag2, Map.newFlag3]
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w]
        simp [Map.oldFlag, w.2, (M.t2 w).2]
      · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
      · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
  have heq := eqvGen_cls_eq (fun a : Fin M'.F => decide (a.1 < M.F)) hinv (Map.sameEdge_iff_eqvGen.mp h)
  have hz' : ¬ z.1 < M.F := by omega
  simp [hz', Map.oldFlag, u.2] at heq

private theorem sfs_trans {M : Map} {Γ : List (Fin M.F)} {a b c : Fin M.F}
    (h1 : M.SameFaceSide Γ a b) (h2 : M.SameFaceSide Γ b c) : M.SameFaceSide Γ a c :=
  Relation.EqvGen.trans _ _ _ h1 h2

/-- Adding a chord `(x, y)` inside a face of a closed map `M` preserves `SameFaceSide` for any list
`Γ` of old flags. -/
private theorem addEdge_sameFaceSide_old_iff {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) (Γ : List (Fin M.F)) (a b : Fin M.F) :
    (M.addEdge x y).SameFaceSide (Γ.map M.oldFlag) (M.oldFlag a) (M.oldFlag b) ↔
      M.SameFaceSide Γ a b := by
  let M' := M.addEdge x y
  have hM' : M'.IsClosed := Map.addEdge_isClosed hM hxy hne
  have hsf_xy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
  have hSFS_xy : M.SameFaceSide Γ x y :=
    (Map.sameFace_iff_eqvGen.mp hsf_xy).mono fun _ _ h => Or.inl h
  have hnot_on_new : ∀ z : Fin M'.F, M.F ≤ z.1 → ¬ M'.OnCycle (Γ.map M.oldFlag) z := by
    intro z hz ⟨c, hc, hse⟩
    rcases List.mem_map.mp hc with ⟨u, _, rfl⟩
    exact addEdge_not_sameEdge_new_old' x y hz u hse.symm
  have hon_old : ∀ u : Fin M.F, M'.OnCycle (Γ.map M.oldFlag) (M.oldFlag u) ↔ M.OnCycle Γ u := by
    intro u; constructor
    · rintro ⟨c, hc, hse⟩; rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
      exact ⟨w, hw, (addEdge_sameEdge_old_iff' x y w u).mp hse⟩
    · rintro ⟨w, hw, hse⟩
      exact ⟨M.oldFlag w, List.mem_map.mpr ⟨w, hw, rfl⟩, (addEdge_sameEdge_old_iff' x y w u).mpr hse⟩
  constructor
  · intro h
    letI : Setoid (Fin M.F) := ⟨M.SameFaceSide Γ,
      ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h, fun h1 h2 => sfs_trans h1 h2⟩⟩
    let cls : Fin M'.F → Quotient ‹Setoid (Fin M.F)› := fun z =>
      if hz : z.1 < M.F then Quotient.mk _ ⟨z.1, hz⟩
      else if z.1 = M.F ∨ z.1 = M.F + 2 then Quotient.mk _ x
      else Quotient.mk _ y
    have hcls_old : ∀ u : Fin M.F, cls (M.oldFlag u) = Quotient.mk _ u := fun u => by
      simp [cls, Map.oldFlag, u.2]
    have hcls_0 : cls M.newFlag0 = Quotient.mk _ x := by simp [cls, Map.newFlag0]
    have hcls_1 : cls M.newFlag1 = Quotient.mk _ y := by simp [cls, Map.newFlag1]
    have hcls_2 : cls M.newFlag2 = Quotient.mk _ x := by simp [cls, Map.newFlag2]
    have hcls_3 : cls M.newFlag3 = Quotient.mk _ y := by simp [cls, Map.newFlag3]
    have hq_xy : (Quotient.mk _ x : Quotient ‹Setoid (Fin M.F)›) = Quotient.mk _ y :=
      Quotient.sound hSFS_xy
    have hinv : ∀ p q : Fin M'.F, (M'.fStep p q ∨ (q = M'.t2 p ∧ ¬ M'.OnCycle (Γ.map M.oldFlag) p)) →
        cls p = cls q := by
      intro p q hpq
      rcases hpq with (rfl | rfl) | ⟨rfl, hno⟩
      · rcases M.cases_add4 p with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M'.t0 (M.oldFlag u) = M.oldFlag (M.t0 u) from M.extT0_old u, hcls_old, hcls_old]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
        · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0, hcls_0, hcls_1]; exact hq_xy
        · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1, hcls_1, hcls_0]; exact hq_xy.symm
        · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2, hcls_2, hcls_3]; exact hq_xy
        · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3, hcls_3, hcls_2]; exact hq_xy.symm
      · rcases M.cases_add4 p with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · by_cases h1 : u = x
          · subst h1
            have ht1 : M'.t1 (M.oldFlag u) = M.newFlag0 := by
              rw [← Map.addEdge_t1_new0 M u y, hM'.t1_t1]
            rw [ht1, hcls_old, hcls_0]
          · by_cases h2 : u = M.t1 x
            · subst h2
              have ht1 : M'.t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by
                rw [← Map.addEdge_t1_new2 M x y, hM'.t1_t1]
              rw [ht1, hcls_old, hcls_2]
              exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))))
            · by_cases h3 : u = y
              · subst h3
                have ht1 : M'.t1 (M.oldFlag u) = M.newFlag3 := by
                  rw [← Map.addEdge_t1_new3 M x u, hM'.t1_t1]
                rw [ht1, hcls_old, hcls_3]
              · by_cases h4 : u = M.t1 y
                · subst h4
                  have ht1 : M'.t1 (M.oldFlag (M.t1 y)) = M.newFlag1 := by
                    rw [← Map.addEdge_t1_new1 M x y, hM'.t1_t1]
                  rw [ht1, hcls_old, hcls_1]
                  exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))))
                · have ht1 : M'.t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
                    simp [M', Map.addEdge, Map.oldFlag, u.2, h1, h2, h3, h4]
                  rw [ht1, hcls_old, hcls_old]
                  exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))
        · rw [Map.addEdge_t1_new0, hcls_0, hcls_old]
        · rw [Map.addEdge_t1_new1, hcls_1, hcls_old]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))
        · rw [Map.addEdge_t1_new2, hcls_2, hcls_old]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))
        · rw [Map.addEdge_t1_new3, hcls_3, hcls_old]
      · rcases M.cases_add4 p with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M'.t2 (M.oldFlag u) = M.oldFlag (M.t2 u) from M.extT2_old u, hcls_old, hcls_old]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, mt (hon_old u).mpr hno⟩))
        · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0, hcls_0, hcls_2]
        · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1, hcls_1, hcls_3]
        · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2, hcls_2, hcls_0]
        · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3, hcls_3, hcls_1]
    have heq := eqvGen_cls_eq cls hinv h
    rw [hcls_old, hcls_old] at heq
    exact Quotient.exact heq
  · intro h
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact sfs_trans ih1 ih2
    | rel u v huv =>
      rcases huv with (rfl | rfl) | ⟨rfl, hno⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (M.extT0_old u).symm))
      · by_cases h1 : u = x
        · subst h1
          have ht1 : M'.t1 (M.oldFlag u) = M.newFlag0 := by rw [← Map.addEdge_t1_new0 M u y, hM'.t1_t1]
          have hstep1 : M'.SameFaceSide (Γ.map M.oldFlag) (M.oldFlag u) M.newFlag0 :=
            Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm))
          have hstep2 : M'.SameFaceSide (Γ.map M.oldFlag) M.newFlag0 M.newFlag2 :=
            Relation.EqvGen.rel _ _ (Or.inr ⟨M.extT2_new0.symm, hnot_on_new M.newFlag0 (by simp [Map.newFlag0])⟩)
          have hstep3 : M'.SameFaceSide (Γ.map M.oldFlag) M.newFlag2 (M.oldFlag (M.t1 u)) :=
            Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new2 M u y).symm))
          exact sfs_trans hstep1 (sfs_trans hstep2 hstep3)
        · by_cases h2 : u = M.t1 x
          · subst h2
            have ht1 : M'.t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by rw [← Map.addEdge_t1_new2 M x y, hM'.t1_t1]
            have hstep1 : M'.SameFaceSide (Γ.map M.oldFlag) (M.oldFlag (M.t1 x)) M.newFlag2 :=
              Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm))
            have hstep2 : M'.SameFaceSide (Γ.map M.oldFlag) M.newFlag2 M.newFlag0 :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨M.extT2_new2.symm, hnot_on_new M.newFlag2 (by simp [Map.newFlag2])⟩)
            have hstep3 : M'.SameFaceSide (Γ.map M.oldFlag) M.newFlag0 (M.oldFlag (M.t1 (M.t1 x))) := by
              rw [hM.t1_t1]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new0 M x y).symm))
            exact sfs_trans hstep1 (sfs_trans hstep2 hstep3)
          · by_cases h3 : u = y
            · subst h3
              have ht1 : M'.t1 (M.oldFlag u) = M.newFlag3 := by rw [← Map.addEdge_t1_new3 M x u, hM'.t1_t1]
              have hstep1 : M'.SameFaceSide (Γ.map M.oldFlag) (M.oldFlag u) M.newFlag3 :=
                Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm))
              have hstep2 : M'.SameFaceSide (Γ.map M.oldFlag) M.newFlag3 M.newFlag1 :=
                Relation.EqvGen.rel _ _ (Or.inr ⟨M.extT2_new3.symm, hnot_on_new M.newFlag3 (by simp [Map.newFlag3])⟩)
              have hstep3 : M'.SameFaceSide (Γ.map M.oldFlag) M.newFlag1 (M.oldFlag (M.t1 u)) :=
                Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new1 M x u).symm))
              exact sfs_trans hstep1 (sfs_trans hstep2 hstep3)
            · by_cases h4 : u = M.t1 y
              · subst h4
                have ht1 : M'.t1 (M.oldFlag (M.t1 y)) = M.newFlag1 := by rw [← Map.addEdge_t1_new1 M x y, hM'.t1_t1]
                have hstep1 : M'.SameFaceSide (Γ.map M.oldFlag) (M.oldFlag (M.t1 y)) M.newFlag1 :=
                  Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm))
                have hstep2 : M'.SameFaceSide (Γ.map M.oldFlag) M.newFlag1 M.newFlag3 :=
                  Relation.EqvGen.rel _ _ (Or.inr ⟨M.extT2_new1.symm, hnot_on_new M.newFlag1 (by simp [Map.newFlag1])⟩)
                have hstep3 : M'.SameFaceSide (Γ.map M.oldFlag) M.newFlag3 (M.oldFlag (M.t1 (M.t1 y))) := by
                  rw [hM.t1_t1]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new3 M x y).symm))
                exact sfs_trans hstep1 (sfs_trans hstep2 hstep3)
              · have ht1 : M'.t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
                  simp [M', Map.addEdge, Map.oldFlag, u.2, h1, h2, h3, h4]
                exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨(M.extT2_old u).symm, mt (hon_old u).mp hno⟩)

/-- Moving around any vertex that is NOT a vertex of a simple cycle `Γ` stays in the same
`SameFaceSide Γ`-class. -/
private theorem sameFaceSide_of_sameVertex_avoids {M : Map} (hM : M.IsClosed) {Γ : List (Fin M.F)}
    (hΓ : M.IsCycle Γ) {z₁ z₂ : Fin M.F} (hsv : M.SameVertex z₁ z₂)
    (hav : ∀ c ∈ Γ, ¬ M.SameVertex z₁ c) :
    M.SameFaceSide Γ z₁ z₂ := by
  have hnot_on : ∀ w : Fin M.F, M.SameVertex z₁ w → ¬ M.OnCycle Γ w := by
    intro w hzw ⟨c, hc, hse⟩
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
    · exact hav _ (List.getElem_mem hi) (hzw.trans (h ▸ M.sameVertex_refl _))
    · have hnext := hΓ.2.2.2 ⟨i, hi⟩
      rw [h] at hzw
      exact hav _ (List.getElem_mem _) (hzw.trans hnext)
    · exact hav _ (List.getElem_mem hi) (hzw.trans (h ▸ (M.sameVertex_t2 _).symm))
    · have hnext := hΓ.2.2.2 ⟨i, hi⟩
      have ht02 : M.SameVertex (M.t0 (M.t2 (Γ[i]'hi))) (M.t0 (Γ[i]'hi)) := by
        rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm
      rw [h] at hzw
      exact hav _ (List.getElem_mem _) (hzw.trans (ht02.trans hnext))
  have hwalk : ∀ a b : Fin M.F, Relation.EqvGen M.vStep a b → M.SameVertex z₁ a →
      M.SameFaceSide Γ a b := by
    intro a b hab
    induction hab with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm c d hcd ih => intro hzd; exact Relation.EqvGen.symm _ _ (ih (hzd.trans (Quot.eqvGen_sound hcd).symm))
    | trans c d e hcd _ ih1 ih2 =>
      intro hzc; exact sfs_trans (ih1 hzc) (ih2 (hzc.trans (Quot.eqvGen_sound hcd)))
    | rel c d hcd =>
      intro hzc
      rcases hcd with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on c hzc⟩)
  exact hwalk z₁ z₂ (Map.sameVertex_iff_eqvGen.mp hsv) (M.sameVertex_refl z₁)

/-- Moving along a sequence of chords of non-vortex cells in `M` whose endpoints avoid `Γ` preserves
`SameFaceSide Γ`. -/
private theorem sameFaceSide_along_node_chain {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {M' : Map} (hM' : M'.IsClosed) (emb : Fin T.map.F → Fin M'.F)
    (hemb_t0 : ∀ z, M'.t0 (emb z) = emb (T.map.t0 z))
    (hemb_sv : ∀ u v, T.map.SameVertex u v → M'.SameVertex (emb u) (emb v))
    {Γ : List (Fin M'.F)} (hΓ : M'.IsCycle Γ)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    {b : ℕ} (hb : b < P.verts.length)
    (h0_node : R.map.IsNode (P.verts[0]'(List.length_pos_of_ne_nil hP.1)))
    (hb_node : R.map.IsNode (P.verts[b]'hb))
    (hav_ctr : ∀ m (hm : m < b),
      (Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m, by have := hP.2.2.1; omega⟩).1).1 ≠ R.center)
    (hav_Γ : ∀ m (hm : m ≤ b), ∀ z : Fin T.map.F, T.map.lab z = some (P.verts[m]'(by omega)) →
      ∀ c ∈ Γ, ¬ M'.SameVertex (emb z) c)
    {z₀ z_b : Fin T.map.F}
    (hz₀ : T.map.lab z₀ = some (P.verts[0]'(List.length_pos_of_ne_nil hP.1)))
    (hzb : T.map.lab z_b = some (P.verts[b]'hb)) :
    M'.SameFaceSide Γ (emb z₀) (emb z_b) := by
  classical
  have hP_pos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  let ns : List ℕ := (List.range (b + 1)).filter fun m =>
    if hm : m < P.verts.length then decide (R.map.IsNode (P.verts[m]'hm)) else false
  have hns_mem : ∀ m, m ∈ ns ↔ ∃ hm : m ≤ b, R.map.IsNode (P.verts[m]'(by omega)) := by
    intro m; simp only [ns, List.mem_filter, List.mem_range]; constructor
    · rintro ⟨hm1, hdec⟩; have hmlt : m < P.verts.length := by omega
      simp only [hmlt, ↓reduceDIte, decide_eq_true_eq] at hdec; exact ⟨by omega, hdec⟩
    · rintro ⟨hm1, hn⟩; refine ⟨by omega, ?_⟩
      simp only [show m < P.verts.length by omega, ↓reduceDIte, decide_eq_true_eq]; exact hn
  have hns_pw : ns.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hns_ord : ∀ i j (hi : i < ns.length) (hj : j < ns.length), i < j → ns[i]'hi < ns[j]'hj :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hns_pw i j hi hj hij
  have h0_mem : 0 ∈ ns := (hns_mem 0).mpr ⟨Nat.zero_le _, h0_node⟩
  have hb_mem : b ∈ ns := (hns_mem b).mpr ⟨le_refl _, hb_node⟩
  have hns_pos : 0 < ns.length := List.length_pos_of_mem h0_mem
  have hns_first : ns[0]'hns_pos = 0 := by
    rcases List.mem_iff_getElem.mp h0_mem with ⟨i, hi, hi0⟩
    by_cases h0 : i = 0; · subst h0; exact hi0
    · have := hns_ord 0 i hns_pos hi (by omega); omega
  have hns_last : ns[ns.length - 1]'(by omega) = b := by
    rcases List.mem_iff_getElem.mp hb_mem with ⟨i, hi, hib⟩
    by_cases hlast_i : i = ns.length - 1; · subst hlast_i; exact hib
    · have hlt := hns_ord i (ns.length - 1) hi (by omega) (by omega)
      have hle := ((hns_mem (ns[ns.length - 1]'(by omega))).mp (List.getElem_mem _)).1; omega
  have hns_le : ∀ i (hi : i < ns.length), ns[i]'hi ≤ b :=
    fun i hi => ((hns_mem _).mp (List.getElem_mem hi)).1
  have hns_lt : ∀ i (hi : i < ns.length), ns[i]'hi < P.verts.length :=
    fun i hi => lt_of_le_of_lt (hns_le i hi) hb
  have hstep : ∀ q (hq : q + 1 < ns.length),
      ∀ (za zb : Fin T.map.F),
        T.map.lab za = some (P.verts[ns[q]'(by omega)]'(hns_lt q (by omega))) →
        T.map.lab zb = some (P.verts[ns[q + 1]'hq]'(hns_lt (q + 1) hq)) →
        M'.SameFaceSide Γ (emb za) (emb zb) := by
    intro q hq za zb hza hzb
    set m₁ := ns[q]'(by omega)
    set m₂ := ns[q + 1]'hq
    have hm12 : m₁ < m₂ := hns_ord q (q + 1) (by omega) hq (by omega)
    have ⟨hm1_le, hn1⟩ := (hns_mem m₁).mp (List.getElem_mem (by omega))
    have ⟨hm2_le, hn2⟩ := (hns_mem m₂).mp (List.getElem_mem hq)
    have hm2_v : m₂ < P.verts.length := hns_lt (q + 1) hq
    have hno_mid : ∀ m (_ : m₁ < m) (hm2 : m < m₂), ¬ R.map.IsNode (P.verts[m]'(by omega)) := by
      intro m h1 h2 hn
      rcases List.mem_iff_getElem.mp ((hns_mem m).mpr ⟨by omega, hn⟩) with ⟨r, hr, hrm⟩
      by_cases hle : r ≤ q
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · have := hns_ord r q hr (by omega) hlt; omega
      · by_cases hge : q + 1 ≤ r
        · rcases eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have := hns_ord (q + 1) r hq hr hlt; omega
        · omega
    have hEL := hP.2.2.1
    let c := Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁, by omega⟩).1
    have hc_ne : c.1 ≠ R.center := hav_ctr m₁ (by omega)
    have hsame_cell : ∀ d (hd : m₁ + d < m₂),
        Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁ + d, by omega⟩).1 = c := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hlt1 := (hP.2.2.2.2 ⟨m₁ + d, by omega⟩).1
        have hlt2 := (hP.2.2.2.2 ⟨m₁ + d + 1, by omega⟩).1
        have hJ1 := (hP.2.2.2.2 ⟨m₁ + d, by omega⟩).2.2
        have hJ2 := (hP.2.2.2.2 ⟨m₁ + d + 1, by omega⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : m₁ + d < P.verts.length),
            List.getD_eq_getElem _ _ (by omega : m₁ + d + 1 < P.verts.length)] at hJ1
        rw [List.getD_eq_getElem _ _ (by omega : m₁ + d + 1 < P.verts.length),
            List.getD_eq_getElem _ _ (by omega : m₁ + d + 1 + 1 < P.verts.length)] at hJ2
        have hmem1 : P.verts[m₁ + d + 1]'(by omega) ∈ R.cells[c].verts := by
          have he1_m := Rendition.cellOfEdge_mem hR hlt1
          rw [show R.cells[Rendition.cellOfEdge hR hlt1] = R.cells[c] by congr 1] at he1_m
          obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[c] (List.getElem_mem c.2) _ he1_m
          rcases hJ1 with ⟨_, hb1⟩ | ⟨ha1, _⟩
          · exact hb1 ▸ h2
          · exact ha1 ▸ h1
        let c2 := Rendition.cellOfEdge hR hlt2
        have hmem2 : P.verts[m₁ + d + 1]'(by omega) ∈ R.cells[c2].verts := by
          have he2_m := Rendition.cellOfEdge_mem hR hlt2
          obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[c2] (List.getElem_mem c2.2) _ he2_m
          rcases hJ2 with ⟨ha2, _⟩ | ⟨_, hb2⟩
          · exact ha2 ▸ h1
          · exact hb2 ▸ h2
        by_contra hne_c
        exact hno_mid (m₁ + d + 1) (by omega) (by omega) (hR.shared_vert_is_node hne_c hmem2 hmem1)
    have hvm1_c : P.verts[m₁]'(by omega) ∈ R.cells[c].verts := by
      have hlt1 := (hP.2.2.2.2 ⟨m₁, by omega⟩).1
      have hJ1 := (hP.2.2.2.2 ⟨m₁, by omega⟩).2.2
      rw [List.getD_eq_getElem _ _ (by omega : m₁ < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : m₁ + 1 < P.verts.length)] at hJ1
      obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[c] (List.getElem_mem c.2) _ (Rendition.cellOfEdge_mem hR hlt1)
      rcases hJ1 with ⟨ha1, _⟩ | ⟨_, hb1⟩
      · exact ha1 ▸ h1
      · exact hb1 ▸ h2
    have hvm2_c : P.verts[m₂]'(by omega) ∈ R.cells[c].verts := by
      have hsc := hsame_cell (m₂ - 1 - m₁) (by omega)
      have hlt2 := (hP.2.2.2.2 ⟨m₂ - 1, by omega⟩).1
      have hJ2 := (hP.2.2.2.2 ⟨m₂ - 1, by omega⟩).2.2
      rw [List.getD_eq_getElem _ _ (by omega : m₂ - 1 < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : m₂ - 1 + 1 < P.verts.length)] at hJ2
      have hidx : m₁ + (m₂ - 1 - m₁) = m₂ - 1 := by omega
      have hsc' : Rendition.cellOfEdge hR hlt2 = c := by simpa only [hidx] using hsc
      have he2_m := Rendition.cellOfEdge_mem hR hlt2
      rw [show R.cells[Rendition.cellOfEdge hR hlt2] = R.cells[c] by congr 1] at he2_m
      obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[c] (List.getElem_mem c.2) _ he2_m
      have hge2 : P.verts[m₂ - 1 + 1]'(by omega) = P.verts[m₂]'(by omega) := by congr 1; omega
      rw [hge2] at hJ2
      rcases hJ2 with ⟨_, hb2⟩ | ⟨ha2, _⟩
      · exact hb2 ▸ h2
      · exact ha2 ▸ h1
    have hp1 : P.verts[m₁]'(by omega) ∈ R.cells[c].ports :=
      hR.node_in_cell_is_port (List.getElem_mem c.2) hvm1_c hn1
    have hp2 : P.verts[m₂]'(by omega) ∈ R.cells[c].ports :=
      hR.node_in_cell_is_port (List.getElem_mem c.2) hvm2_c hn2
    have hvne : P.verts[m₁]'(by omega) ≠ P.verts[m₂]'(by omega) := fun heq => by
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; omega
    let ch := (T.cellData c hc_ne).chord (P.verts[m₁]'(by omega)) (P.verts[m₂]'(by omega))
    obtain ⟨hch1, hch2⟩ := (T.cellData c hc_ne).chord_lab _ hp1 _ hp2 hvne
    have h1 : M'.SameFaceSide Γ (emb za) (emb ch) :=
      sameFaceSide_of_sameVertex_avoids hM' hΓ
        (hemb_sv za ch (T.valid.2.2 _ _ _ hza hch1)) (hav_Γ m₁ hm1_le za hza)
    have h2 : M'.SameFaceSide Γ (emb ch) (emb (T.map.t0 ch)) := by
      rw [← hemb_t0 ch]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    have h3 : M'.SameFaceSide Γ (emb (T.map.t0 ch)) (emb zb) :=
      sameFaceSide_of_sameVertex_avoids hM' hΓ
        (hemb_sv (T.map.t0 ch) zb (T.valid.2.2 _ _ _ hch2 hzb)) (hav_Γ m₂ hm2_le (T.map.t0 ch) hch2)
    exact sfs_trans h1 (sfs_trans h2 h3)
  have hwalk : ∀ q (hq : q < ns.length),
      ∀ z : Fin T.map.F,
        T.map.lab z = some (P.verts[ns[q]'hq]'(hns_lt q hq)) →
        M'.SameFaceSide Γ (emb z₀) (emb z) := by
    intro q
    induction q with
    | zero =>
      intro hq z hz
      have hge0 : P.verts[ns[0]'hq]'(hns_lt 0 hq) = P.verts[0]'hP_pos := by congr 1
      rw [hge0] at hz
      exact sameFaceSide_of_sameVertex_avoids hM' hΓ
        (hemb_sv z₀ z (T.valid.2.2 _ _ _ hz₀ hz)) (hav_Γ 0 (Nat.zero_le _) z₀ hz₀)
    | succ q ih =>
      intro hq z hz
      have hprev_node := ((hns_mem (ns[q]'(by omega))).mp (List.getElem_mem (by omega))).2
      obtain ⟨z_prev, hz_prev⟩ := (T.isNode_iff _).mpr hprev_node
      exact sfs_trans (ih (by omega) z_prev hz_prev) (hstep q hq z_prev z hz_prev hz)
  have hlast_lab : T.map.lab z_b = some (P.verts[ns[ns.length - 1]'(by omega)]'(hns_lt (ns.length - 1) (by omega))) := by
    convert hzb using 2; congr 1
  exact hwalk (ns.length - 1) (by omega) z_b hlast_lab

/-! ## 2. Non-center society-path tracing and separation in `T.map` -/

namespace TracedMap

/-- For a society vertex `v ∈ S.sites`, its `faceStep`-position along `T.outerCorner`. -/
private noncomputable def outerSitePos {S : Society} {R : Rendition} (T : TracedMap S R)
    {v : ℕ} (hv : v ∈ S.sites) : ℕ :=
  (Classical.choose T.outerCorner_spec.2) ⟨S.sites.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩

/-- For a society vertex `v ∈ S.sites`, the corner flag on `T.outerCorner`'s `faceStep`-orbit
labeled `v`. -/
private noncomputable def outerSiteFlag {S : Society} {R : Rendition} (T : TracedMap S R)
    {v : ℕ} (hv : v ∈ S.sites) : Fin T.map.F :=
  T.map.faceStep^[T.outerSitePos hv] T.outerCorner

private theorem outerSitePos_lt {S : Society} {R : Rendition} (T : TracedMap S R)
    {v : ℕ} (hv : v ∈ S.sites) :
    T.outerSitePos hv < T.map.faceLength T.outerCorner :=
  (Classical.choose_spec T.outerCorner_spec.2).2.1 _

private theorem outerSitePos_strictMono {S : Society} {R : Rendition} (T : TracedMap S R)
    {u v : ℕ} (hu : u ∈ S.sites) (hv : v ∈ S.sites)
    (hlt : S.sites.idxOf u < S.sites.idxOf v) :
    T.outerSitePos hu < T.outerSitePos hv :=
  (Classical.choose_spec T.outerCorner_spec.2).1 (Fin.mk_lt_mk.mpr hlt)

private theorem outerSiteFlag_lab {S : Society} {R : Rendition} (T : TracedMap S R)
    {v : ℕ} (hv : v ∈ S.sites) :
    T.map.lab (T.outerSiteFlag hv) = some v := by
  unfold outerSiteFlag outerSitePos
  rw [(Classical.choose_spec T.outerCorner_spec.2).2.2]
  congr 1; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)

private theorem outerSiteFlag_sameFace {S : Society} {R : Rendition} (T : TracedMap S R)
    {v : ℕ} (hv : v ∈ S.sites) :
    T.map.SameFace T.outerFlag (T.outerSiteFlag hv) :=
  T.outerCorner_spec.1.trans (T.map.toMap.sameFace_faceStep_iterate T.outerCorner _)

private theorem outerSiteFlag_sameFaceOrbit {S : Society} {R : Rendition} (T : TracedMap S R)
    {u v : ℕ} (hu : u ∈ S.sites) (hv : v ∈ S.sites) :
    T.map.SameFaceOrbit (T.outerSiteFlag hu) (T.outerSiteFlag hv) := by
  let L := T.map.faceLength T.outerCorner
  have hpu := T.outerSitePos_lt hu
  have hpv := T.outerSitePos_lt hv
  by_cases hle : T.outerSitePos hu ≤ T.outerSitePos hv
  · exact ⟨T.outerSitePos hv - T.outerSitePos hu, by
      unfold outerSiteFlag
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]⟩
  · refine ⟨L - T.outerSitePos hu + T.outerSitePos hv, ?_⟩
    unfold outerSiteFlag
    rw [← Function.iterate_add_apply]
    have hsum : L - T.outerSitePos hu + T.outerSitePos hv + T.outerSitePos hu = T.outerSitePos hv + L := by omega
    rw [hsum, Function.iterate_add_apply, T.map.toMap.faceStep_iterate_faceLength T.outerCorner]

private theorem outerSiteFlag_ne {S : Society} {R : Rendition} (T : TracedMap S R)
    {u v : ℕ} (hu : u ∈ S.sites) (hv : v ∈ S.sites) (hne : u ≠ v) :
    T.outerSiteFlag hu ≠ T.outerSiteFlag hv := fun h =>
  hne (Option.some.inj ((T.outerSiteFlag_lab hu).symm.trans (h ▸ T.outerSiteFlag_lab hv)))

/-- Build the `FlagPath` trace in `T.map` of any simple path `W` between distinct society vertices
avoiding `R.center`'s edges. -/
private theorem nonCenter_path_flagPath {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {W : Path} (hW : W.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hWf : W.first ∈ S.sites) (hWl : W.last ∈ S.sites) (hWne : W.first ≠ W.last)
    (hWav : ∀ e ∈ W.edges, e ∉ (R.cells[R.center]'hCyl.1).edges) :
    ∃ Q : List (Fin T.map.F), 0 < Q.length ∧
      T.map.toMap.FlagPath (Quot.mk T.map.vStep (T.outerSiteFlag hWf))
        (Quot.mk T.map.vStep (T.outerSiteFlag hWl)) Q ∧
      (∀ f ∈ Q, ∃ v ∈ W.verts, T.map.lab f = some v) ∧
      (∀ f ∈ Q, ∃ v ∈ W.verts, T.map.lab (T.map.t0 f) = some v) ∧
      (∀ f ∈ Q, ¬ T.map.SameFace f T.outerFlag) ∧
      (∀ i j : Fin Q.length, i ≠ j → ¬ T.map.SameEdge Q[i] Q[j]) := by
  classical
  have hW_pos : 0 < W.verts.length := List.length_pos_of_ne_nil hW.1
  have hW_first_eq : W.verts[0]'hW_pos = W.first := by
    rcases List.exists_cons_of_ne_nil hW.1 with ⟨v, vs, hvs⟩; simp [Path.first, hvs]
  have hW_last_eq : W.verts[W.verts.length - 1]'(by omega) = W.last := by
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    simp [show W.verts.length - 1 < W.verts.length by omega]
  have hW_ge2 : 2 ≤ W.verts.length := by
    by_contra hlt; have h1 : W.verts.length = 1 := by omega
    have : W.verts[0]'hW_pos = W.verts[W.verts.length - 1]'(by omega) := by congr 1; omega
    exact hWne (hW_first_eq.symm.trans (this.trans hW_last_eq))
  let ns : List ℕ := (List.range W.verts.length).filter fun m =>
    if hm : m < W.verts.length then decide (R.map.IsNode (W.verts[m]'hm)) else false
  have hns_mem : ∀ m, m ∈ ns ↔ ∃ hm : m < W.verts.length, R.map.IsNode (W.verts[m]'hm) := by
    intro m; simp only [ns, List.mem_filter, List.mem_range]; constructor
    · rintro ⟨hm, hdec⟩; simp only [hm, ↓reduceDIte, decide_eq_true_eq] at hdec; exact ⟨hm, hdec⟩
    · rintro ⟨hm, hn⟩; exact ⟨hm, by simp only [hm, ↓reduceDIte, decide_eq_true_eq]; exact hn⟩
  have hns_pw : ns.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hns_ord : ∀ i j (hi : i < ns.length) (hj : j < ns.length), i < j → ns[i]'hi < ns[j]'hj :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hns_pw i j hi hj hij
  have h0_mem : 0 ∈ ns := (hns_mem 0).mpr ⟨hW_pos, hW_first_eq.symm ▸ hR.site_isNode hWf⟩
  have hl_mem : W.verts.length - 1 ∈ ns := (hns_mem _).mpr ⟨by omega, hW_last_eq.symm ▸ hR.site_isNode hWl⟩
  have hns_ge2 : 2 ≤ ns.length := by
    by_contra hlt
    rcases List.mem_iff_getElem.mp h0_mem with ⟨i, hi, hi0⟩
    rcases List.mem_iff_getElem.mp hl_mem with ⟨j, hj, hjl⟩
    have : i = j := by omega
    subst this; omega
  have hns_first : ns[0]'(by omega) = 0 := by
    rcases List.mem_iff_getElem.mp h0_mem with ⟨i, hi, hi0⟩
    by_cases h0 : i = 0; · subst h0; exact hi0
    · have := hns_ord 0 i (by omega) hi (by omega); omega
  have hns_last : ns[ns.length - 1]'(by omega) = W.verts.length - 1 := by
    rcases List.mem_iff_getElem.mp hl_mem with ⟨i, hi, hil⟩
    by_cases hl : i = ns.length - 1; · subst hl; exact hil
    · have hlt := hns_ord i (ns.length - 1) hi (by omega) (by omega)
      have hlt2 := ((hns_mem _).mp (List.getElem_mem (by omega : ns.length - 1 < ns.length))).1; omega
  have hseg : ∀ q (hq : q + 1 < ns.length),
      let m₁ := ns[q]'(by omega)
      let m₂ := ns[q + 1]'hq
      ∃ hm₁ : m₁ < W.edges.length, ∃ hm₂ : m₂ < W.verts.length,
        let c := Rendition.cellOfEdge hR (hW.2.2.2.2 ⟨m₁, hm₁⟩).1
        c.1 ≠ R.center ∧
        W.verts[m₁]'(by have := hW.2.2.1; omega) ≠ W.verts[m₂]'hm₂ ∧
        W.verts[m₁]'(by have := hW.2.2.1; omega) ∈ R.cells[c].ports ∧
        W.verts[m₂]'hm₂ ∈ R.cells[c].ports := by
    intro q hq m₁ m₂
    have hm12 : m₁ < m₂ := hns_ord q (q + 1) (by omega) hq (by omega)
    have ⟨hm1_lt, hn1⟩ := (hns_mem m₁).mp (List.getElem_mem (by omega))
    have ⟨hm2_lt, hn2⟩ := (hns_mem m₂).mp (List.getElem_mem hq)
    have hEL := hW.2.2.1
    have hm1_e : m₁ < W.edges.length := by omega
    have hno_mid : ∀ m (_ : m₁ < m) (hm2 : m < m₂), ¬ R.map.IsNode (W.verts[m]'(by omega)) := by
      intro m h1 h2 hn
      rcases List.mem_iff_getElem.mp ((hns_mem m).mpr ⟨by omega, hn⟩) with ⟨r, hr, hrm⟩
      by_cases hle : r ≤ q
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · have := hns_ord r q hr (by omega) hlt; omega
      · by_cases hge : q + 1 ≤ r
        · rcases eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have := hns_ord (q + 1) r hq hr hlt; omega
        · omega
    let c := Rendition.cellOfEdge hR (hW.2.2.2.2 ⟨m₁, hm1_e⟩).1
    have hc_ne : c.1 ≠ R.center := fun hEq => by
      have hm := Rendition.cellOfEdge_mem hR (hW.2.2.2.2 ⟨m₁, hm1_e⟩).1
      rw [show R.cells[Rendition.cellOfEdge hR (hW.2.2.2.2 ⟨m₁, hm1_e⟩).1] = R.cells[R.center]'hCyl.1 by
        rw [Fin.getElem_fin]; congr 1] at hm
      exact hWav _ (List.getElem_mem hm1_e) hm
    have hsame_cell : ∀ d (hd : m₁ + d < m₂),
        Rendition.cellOfEdge hR (hW.2.2.2.2 ⟨m₁ + d, by omega⟩).1 = c := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hlt1 := (hW.2.2.2.2 ⟨m₁ + d, by omega⟩).1
        have hlt2 := (hW.2.2.2.2 ⟨m₁ + d + 1, by omega⟩).1
        have hJ1 := (hW.2.2.2.2 ⟨m₁ + d, by omega⟩).2.2
        have hJ2 := (hW.2.2.2.2 ⟨m₁ + d + 1, by omega⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : m₁ + d < W.verts.length),
            List.getD_eq_getElem _ _ (by omega : m₁ + d + 1 < W.verts.length)] at hJ1
        rw [List.getD_eq_getElem _ _ (by omega : m₁ + d + 1 < W.verts.length),
            List.getD_eq_getElem _ _ (by omega : m₁ + d + 1 + 1 < W.verts.length)] at hJ2
        have hmem1 : W.verts[m₁ + d + 1]'(by omega) ∈ R.cells[c].verts := by
          have hm1 := Rendition.cellOfEdge_mem hR hlt1
          rw [show R.cells[Rendition.cellOfEdge hR hlt1] = R.cells[c] by congr 1] at hm1
          obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[c] (List.getElem_mem c.2) _ hm1
          rcases hJ1 with ⟨_, hb1⟩ | ⟨ha1, _⟩; exact hb1 ▸ h2; exact ha1 ▸ h1
        let c2 := Rendition.cellOfEdge hR hlt2
        have hmem2 : W.verts[m₁ + d + 1]'(by omega) ∈ R.cells[c2].verts := by
          obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[c2] (List.getElem_mem c2.2) _ (Rendition.cellOfEdge_mem hR hlt2)
          rcases hJ2 with ⟨ha2, _⟩ | ⟨_, hb2⟩; exact ha2 ▸ h1; exact hb2 ▸ h2
        by_contra hne_c
        exact hno_mid (m₁ + d + 1) (by omega) (by omega) (hR.shared_vert_is_node hne_c hmem2 hmem1)
    have hvm1_c : W.verts[m₁]'hm1_lt ∈ R.cells[c].verts := by
      have hlt1 := (hW.2.2.2.2 ⟨m₁, hm1_e⟩).1
      have hJ1 := (hW.2.2.2.2 ⟨m₁, hm1_e⟩).2.2
      rw [List.getD_eq_getElem _ _ hm1_lt, List.getD_eq_getElem _ _ (by omega : m₁ + 1 < W.verts.length)] at hJ1
      obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[c] (List.getElem_mem c.2) _ (Rendition.cellOfEdge_mem hR hlt1)
      rcases hJ1 with ⟨ha1, _⟩ | ⟨_, hb1⟩; exact ha1 ▸ h1; exact hb1 ▸ h2
    have hvm2_c : W.verts[m₂]'hm2_lt ∈ R.cells[c].verts := by
      have hsc := hsame_cell (m₂ - 1 - m₁) (by omega)
      have hlt2 := (hW.2.2.2.2 ⟨m₂ - 1, by omega⟩).1
      have hJ2 := (hW.2.2.2.2 ⟨m₂ - 1, by omega⟩).2.2
      rw [List.getD_eq_getElem _ _ (by omega : m₂ - 1 < W.verts.length),
          List.getD_eq_getElem _ _ (by omega : m₂ - 1 + 1 < W.verts.length)] at hJ2
      have hidx : m₁ + (m₂ - 1 - m₁) = m₂ - 1 := by omega
      have hsc' : Rendition.cellOfEdge hR hlt2 = c := by simpa only [hidx] using hsc
      have hm2 := Rendition.cellOfEdge_mem hR hlt2
      rw [show R.cells[Rendition.cellOfEdge hR hlt2] = R.cells[c] by congr 1] at hm2
      obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[c] (List.getElem_mem c.2) _ hm2
      have hge2 : W.verts[m₂ - 1 + 1]'(by omega) = W.verts[m₂]'hm2_lt := by congr 1; omega
      rw [hge2] at hJ2
      rcases hJ2 with ⟨_, hb2⟩ | ⟨ha2, _⟩; exact hb2 ▸ h2; exact ha2 ▸ h1
    refine ⟨hm1_e, hm2_lt, hc_ne, fun heq => by have := (List.Nodup.getElem_inj_iff hW.2.1).mp heq; omega,
      hR.node_in_cell_is_port (List.getElem_mem c.2) hvm1_c hn1,
      hR.node_in_cell_is_port (List.getElem_mem c.2) hvm2_c hn2⟩
  let Q : List (Fin T.map.F) := List.ofFn fun q : Fin (ns.length - 1) =>
    let hs := hseg q.1 (by omega)
    let c := Rendition.cellOfEdge hR (hW.2.2.2.2 ⟨ns[q.1]'(by omega), hs.1⟩).1
    (T.cellData c hs.2.2.1).chord
      (W.verts[ns[q.1]'(by omega)]'(by have := hW.2.2.1; have := hs.1; omega))
      (W.verts[ns[q.1 + 1]'(by omega)]'hs.2.1)
  have hQ_len : Q.length = ns.length - 1 := by simp [Q]
  have hQ_pos : 0 < Q.length := by omega
  have hns_lt : ∀ i (hi : i < ns.length), ns[i]'hi < W.verts.length :=
    fun i hi => ((hns_mem _).mp (List.getElem_mem hi)).1
  have hQ_labs : ∀ q (hq : q < Q.length),
      T.map.lab (Q[q]'hq) = some (W.verts[ns[q]'(by omega)]'(hns_lt q (by omega))) ∧
      T.map.lab (T.map.t0 (Q[q]'hq)) = some (W.verts[ns[q + 1]'(by omega)]'(hns_lt (q + 1) (by omega))) := by
    intro q hq
    have hq' : q < ns.length - 1 := by omega
    have hget : Q[q]'hq = (T.cellData _ (hseg q (by omega)).2.2.1).chord
        (W.verts[ns[q]'(by omega)]'(hns_lt q (by omega)))
        (W.verts[ns[q + 1]'(by omega)]'(hns_lt (q + 1) (by omega))) := by
      simp [Q, List.getElem_ofFn]
    rw [hget]
    exact (T.cellData _ (hseg q (by omega)).2.2.1).chord_lab _ (hseg q (by omega)).2.2.2.2.1 _
      (hseg q (by omega)).2.2.2.2.2 (hseg q (by omega)).2.2.2.1
  have hQ_fp : T.map.toMap.FlagPath (Quot.mk T.map.vStep (T.outerSiteFlag hWf))
      (Quot.mk T.map.vStep (T.outerSiteFlag hWl)) Q := by
    right
    refine ⟨hQ_pos, ?_, ?_, ?_, ?_, ?_⟩
    · apply T.valid.2.2 _ _ W.first
      · have h0 := (hQ_labs 0 hQ_pos).1
        rw [h0]; congr 1; convert hW_first_eq using 2
      · exact T.outerSiteFlag_lab hWf
    · apply T.valid.2.2 _ _ W.last
      · have hl := (hQ_labs (Q.length - 1) (by omega)).2
        rw [hl]; congr 1
        have hidx : Q.length - 1 + 1 = ns.length - 1 := by omega
        have : ns[Q.length - 1 + 1]'(by omega) = W.verts.length - 1 := by
          simpa only [hidx] using hns_last
        convert hW_last_eq using 2
      · exact T.outerSiteFlag_lab hWl
    · intro i hi
      exact T.valid.2.2 _ _ _ (hQ_labs i.1 i.2).2 (hQ_labs (i.1 + 1) hi).1
    · intro i j hij hsv
      have h1 := (hQ_labs i.1 i.2).1
      have h2 := (hQ_labs j.1 j.2).1
      have hveq := Option.some.inj (h1.symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans h2))
      have hns_eq := (List.Nodup.getElem_inj_iff hW.2.1).mp hveq
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · have := hns_ord i.1 j.1 (by omega) (by omega) hlt; omega
      · have := hns_ord j.1 i.1 (by omega) (by omega) hgt; omega
    · intro i heq
      have h1 := (hQ_labs i.1 i.2).1
      have h2 := T.outerSiteFlag_lab hWl
      have hveq := Option.some.inj (h1.symm.trans ((T.valid.lab_eq_of_sameVertex heq).trans h2))
      rw [← hW_last_eq] at hveq
      have hns_eq := (List.Nodup.getElem_inj_iff hW.2.1).mp hveq
      have hlt := hns_ord i.1 (ns.length - 1) (by omega) (by omega) (by omega)
      omega
  refine ⟨Q, hQ_pos, hQ_fp, ?_, ?_, ?_, ?_⟩
  · intro f hf; rcases List.mem_iff_getElem.mp hf with ⟨q, hq, rfl⟩
    exact ⟨_, List.getElem_mem _, (hQ_labs q hq).1⟩
  · intro f hf; rcases List.mem_iff_getElem.mp hf with ⟨q, hq, rfl⟩
    exact ⟨_, List.getElem_mem _, (hQ_labs q hq).2⟩
  · intro f hf hsf
    rcases List.mem_ofFn.mp hf with ⟨q, rfl⟩
    have hsfA := (T.cellData _ (hseg q.1 (by omega)).2.2.1).chord_sameFace_faceA
      _ (hseg q.1 (by omega)).2.2.2.2.1 _ (hseg q.1 (by omega)).2.2.2.2.2 (hseg q.1 (by omega)).2.2.2.1
    exact (T.cell_ne_outer _ (hseg q.1 (by omega)).2.2.1).1 (hsfA.symm.trans hsf)
  · intro i j hij hse
    have h1 := hQ_labs i.1 i.2
    have h2 := hQ_labs j.1 j.2
    have hM := T.valid.1
    rcases hQ_fp with ⟨hQnil, _⟩ | ⟨_, _, _, _, hnd_Q, _⟩
    · simp [hQnil] at hQ_pos
    · rcases (T.map.toMap.sameEdge_iff hM).mp hse with h | h | h | h
      · exact hnd_Q i j hij (h ▸ T.map.sameVertex_refl _)
      · have hveq := Option.some.inj (h1.2.symm.trans ((T.valid.lab_eq_of_sameVertex (h ▸ T.map.sameVertex_refl _)).trans h2.1))
        have hns_eq := (List.Nodup.getElem_inj_iff hW.2.1).mp hveq
        have hji : j.1 = i.1 + 1 := by
          rcases lt_trichotomy j.1 (i.1 + 1) with hlt | heq' | hgt
          · have := hns_ord j.1 (i.1 + 1) (by omega) (by omega) hlt; omega
          · exact heq'
          · have := hns_ord (i.1 + 1) j.1 (by omega) (by omega) hgt; omega
        have htj : T.map.t0 Q[j] = Q[i] := by rw [h, hM.t0_t0]
        have hveq2 := Option.some.inj (h2.2.symm.trans ((T.valid.lab_eq_of_sameVertex (htj ▸ T.map.sameVertex_refl _)).trans h1.1))
        have hns_eq2 := (List.Nodup.getElem_inj_iff hW.2.1).mp hveq2
        have := hns_ord i.1 (j.1 + 1) (by omega) (by omega) (by omega); omega
      · exact hnd_Q i j hij (h ▸ T.map.sameVertex_t2 _)
      · have ht02 : T.map.SameVertex (T.map.t0 Q[i]) (T.map.t0 (T.map.t2 Q[i])) := by
          rw [hM.t0_t2]; exact T.map.sameVertex_t2 _
        have hveq := Option.some.inj (h1.2.symm.trans ((T.valid.lab_eq_of_sameVertex (h ▸ ht02)).trans h2.1))
        have hns_eq := (List.Nodup.getElem_inj_iff hW.2.1).mp hveq
        have hji : j.1 = i.1 + 1 := by
          rcases lt_trichotomy j.1 (i.1 + 1) with hlt | heq' | hgt
          · have := hns_ord j.1 (i.1 + 1) (by omega) (by omega) hlt; omega
          · exact heq'
          · have := hns_ord (i.1 + 1) j.1 (by omega) (by omega) hgt; omega
        have htj : T.map.SameVertex (T.map.t0 Q[j]) Q[i] := by
          rw [h, hM.t0_t0]; exact (T.map.sameVertex_t2 _).symm
        have hveq2 := Option.some.inj (h2.2.symm.trans ((T.valid.lab_eq_of_sameVertex htj).trans h1.1))
        have hns_eq2 := (List.Nodup.getElem_inj_iff hW.2.1).mp hveq2
        have := hns_ord i.1 (j.1 + 1) (by omega) (by omega) (by omega); omega

/-- Build the closing simple cycle `Γ_W = newFlag1 :: (Q.map oldFlag)` in `M' := T.map.addEdge w₀ w₁`. -/
private theorem closing_cycle_isCycle {M : Map} (hM : M.IsClosed) {w₀ w₁ : Fin M.F}
    (h01 : M.SameFaceOrbit w₀ w₁) (hne : w₀ ≠ w₁) {Q : List (Fin M.F)} (hQ_pos : 0 < Q.length)
    (hQ : M.FlagPath (Quot.mk M.vStep w₀) (Quot.mk M.vStep w₁) Q)
    (hQ_e : ∀ i j : Fin Q.length, i ≠ j → ¬ M.SameEdge Q[i] Q[j]) :
    (M.addEdge w₀ w₁).IsCycle (M.newFlag1 :: Q.map M.oldFlag) := by
  let M' := M.addEdge w₀ w₁
  have hsv_old : ∀ u v : Fin M.F, M'.SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v :=
    fun u v => Map.sameVertex_addEdge_old_iff hM h01 hne
  have hse_old : ∀ u v : Fin M.F, M'.SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v :=
    fun u v => addEdge_sameEdge_old_iff' w₀ w₁ u v
  have hnew1_v : M'.SameVertex M.newFlag1 (M.oldFlag w₁) := by
    have h1 : M'.SameVertex M.newFlag1 (M.oldFlag (M.t1 w₁)) := by
      rw [← Map.addEdge_t1_new1 M w₀ w₁]; exact M'.sameVertex_t1 M.newFlag1
    exact h1.trans ((hsv_old _ _).mpr (M.sameVertex_t1 w₁).symm)
  have hnew1_t0_v : M'.SameVertex (M'.t0 M.newFlag1) (M.oldFlag w₀) := by
    rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]
    rw [← Map.addEdge_t1_new0 M w₀ w₁]; exact M'.sameVertex_t1 M.newFlag0
  rcases hQ with ⟨rfl, _⟩ | ⟨_, h0, hlast, hchain, hnd, hnev⟩
  · simp at hQ_pos
  · let Γ := M.newFlag1 :: Q.map M.oldFlag
    have hΓ_len : Γ.length = Q.length + 1 := by simp [Γ]
    have hΓ_zero : ∀ (k : Fin Γ.length), k.1 = 0 → Γ[k] = M.newFlag1 := fun k hk => by
      rw [Fin.getElem_fin]; have : Γ[k.1]'k.2 = Γ[0]'(by simp [Γ]) := by congr 1
      exact this
    have hΓ_succ : ∀ (k : Fin Γ.length) (hk : k.1 ≠ 0),
        Γ[k] = M.oldFlag (Q[k.1 - 1]'(by have hlt : k.1 < Q.length + 1 := (by simpa [Γ] using k.2); omega)) := fun k hk => by
      rw [Fin.getElem_fin]
      have hlt : k.1 < Q.length + 1 := by simpa [Γ] using k.2
      have h1 : k.1 = (k.1 - 1) + 1 := by omega
      have : Γ[k.1]'k.2 = Γ[(k.1 - 1) + 1]'(by simp [Γ]; omega) := by
        congr 1
      rw [this]; simp [Γ]
    refine ⟨by simp [Γ], ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hi : i.1 < Q.length + 1 := by simpa [Γ] using i.2
      have hj : j.1 < Q.length + 1 := by simpa [Γ] using j.2
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
        rw [hΓ_zero i hi0, hΓ_succ j hj0] at hsv
        exact hnev ⟨j.1 - 1, by omega⟩ ((hsv_old _ _).mp (hsv.symm.trans hnew1_v))
      · by_cases hj0 : j.1 = 0
        · rw [hΓ_zero j hj0, hΓ_succ i hi0] at hsv
          exact hnev ⟨i.1 - 1, by omega⟩ ((hsv_old _ _).mp (hsv.trans hnew1_v))
        · rw [hΓ_succ i hi0, hΓ_succ j hj0] at hsv
          exact hnd ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
            (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
            ((hsv_old _ _).mp hsv)
    · intro i j hij hse
      have hi : i.1 < Q.length + 1 := by simpa [Γ] using i.2
      have hj : j.1 < Q.length + 1 := by simpa [Γ] using j.2
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
        rw [hΓ_zero i hi0, hΓ_succ j hj0] at hse
        exact addEdge_not_sameEdge_new_old' w₀ w₁ (by dsimp [Map.newFlag1]; omega) _ hse
      · by_cases hj0 : j.1 = 0
        · rw [hΓ_zero j hj0, hΓ_succ i hi0] at hse
          exact addEdge_not_sameEdge_new_old' w₀ w₁ (by dsimp [Map.newFlag1]; omega) _ hse.symm
        · rw [hΓ_succ i hi0, hΓ_succ j hj0] at hse
          exact hQ_e ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
            (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
            ((hse_old _ _).mp hse)
    · intro idx
      have hidx : idx.1 < Q.length + 1 := by simpa [Γ] using idx.2
      by_cases hi0 : idx.1 = 0
      · have hmod : (idx.1 + 1) % Γ.length = 1 := by rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hgn : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = M.oldFlag (Q[0]'hQ_pos) := by
          have : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = Γ[1]'(by rw [hΓ_len]; omega) := by congr 1
          rw [this]; simp [Γ]
        rw [hΓ_zero idx hi0, hgn]
        exact hnew1_t0_v.trans ((hsv_old _ _).mpr h0.symm)
      · rw [hΓ_succ idx hi0, show M'.t0 (M.oldFlag _) = M.oldFlag (M.t0 _) from M.extT0_old _]
        by_cases hlast_i : idx.1 + 1 < Γ.length
        · have hmod : (idx.1 + 1) % Γ.length = idx.1 + 1 := Nat.mod_eq_of_lt hlast_i
          have hgn : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) =
              M.oldFlag (Q[idx.1]'(by omega)) := by
            have : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = Γ[idx.1 + 1]'hlast_i := by congr 1
            rw [this]; simp [Γ]
          rw [hgn]
          have hc := hchain ⟨idx.1 - 1, by omega⟩ (by dsimp only; omega)
          have hidx' : idx.1 - 1 + 1 = idx.1 := by omega
          exact (hsv_old _ _).mpr (by simpa only [Fin.getElem_fin, hidx'] using hc)
        · have hmod : (idx.1 + 1) % Γ.length = 0 := by
            have : idx.1 + 1 = Γ.length := by omega
            rw [this, Nat.mod_self]
          have hgn : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = M.newFlag1 := by
            have : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = Γ[0]'(by simp [Γ]) := by congr 1
            exact this
          rw [hgn]
          have hidx' : idx.1 - 1 = Q.length - 1 := by omega
          have hqeq : Q[idx.1 - 1]'(by omega) = Q[Q.length - 1]'(by omega) := by congr 1
          rw [hqeq]
          exact ((hsv_old _ _).mpr hlast).trans hnew1_v.symm

/-- Splitting of `outerCorner`'s face orbit under `M.addEdge w₀ w₁`: every society vertex
`v ∈ S.sites \ {u, w}` lies in `SameFace` with `newFlag0` if `CyclicBetween (idx u) (idx w) (idx v)`
(when `pos u < pos w`, and reversed when `pos w < pos u`), and with `newFlag2` otherwise. -/
private theorem outerSiteFlag_split_faces {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS_nd : S.sites.Nodup) {u w : ℕ} (hu : u ∈ S.sites) (hw : w ∈ S.sites) (hne : u ≠ w) :
    let w₀ := T.outerSiteFlag hu
    let w₁ := T.outerSiteFlag hw
    let M' := T.map.toMap.addEdge w₀ w₁
    ∀ v (hv : v ∈ S.sites), v ≠ u → v ≠ w →
      (CyclicBetween (S.sites.idxOf u) (S.sites.idxOf w) (S.sites.idxOf v) →
        M'.SameFace (T.map.toMap.oldFlag (T.outerSiteFlag hv)) T.map.toMap.newFlag0) ∧
      (CyclicBetween (S.sites.idxOf w) (S.sites.idxOf u) (S.sites.idxOf v) →
        M'.SameFace (T.map.toMap.oldFlag (T.outerSiteFlag hv)) T.map.toMap.newFlag2) := by
  intro w₀ w₁ M' v hv hvu hvw
  let M := T.map.toMap
  have hM := T.valid.1
  have h01 : M.SameFaceOrbit w₀ w₁ := T.outerSiteFlag_sameFaceOrbit hu hw
  have h01_ne : w₀ ≠ w₁ := T.outerSiteFlag_ne hu hw hne
  let L := M.faceLength T.outerCorner
  have hL0 : M.faceLength w₀ = L :=
    hM.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate T.outerCorner (T.outerSitePos hu))
  let pu := T.outerSitePos hu
  let pw := T.outerSitePos hw
  let pv := T.outerSitePos hv
  have hpu : pu < L := T.outerSitePos_lt hu
  have hpw : pw < L := T.outerSitePos_lt hw
  have hpv : pv < L := T.outerSitePos_lt hv
  have hpu_ne_pw : pu ≠ pw := fun h => h01_ne (by dsimp only [w₀, w₁, outerSiteFlag]; rw [show T.outerSitePos hu = pu from rfl, show T.outerSitePos hw = pw from rfl, h])
  have hpu_ne_pv : pu ≠ pv := fun h => T.outerSiteFlag_ne hu hv hvu.symm (by dsimp only [outerSiteFlag]; rw [show T.outerSitePos hu = pu from rfl, show T.outerSitePos hv = pv from rfl, h])
  let k := if pu < pw then pw - pu else L - pu + pw
  have hk_lt : k < M.faceLength w₀ := by rw [hL0]; dsimp only [k]; split_ifs <;> omega
  have hk_eq : M.faceStep^[k] w₀ = w₁ := by
    dsimp only [k, w₀, w₁, outerSiteFlag]
    split_ifs with hlt
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
    · rw [← Function.iterate_add_apply]
      have hsum : L - pu + pw + pu = pw + L := by omega
      rw [hsum, Function.iterate_add_apply, M.faceStep_iterate_faceLength T.outerCorner]
  have hpref := Map.addEdge_faceStep_prefix hM h01 h01_ne hk_lt hk_eq
  have hnew0_x : M'.SameFace (M.oldFlag w₀) M.newFlag0 := by
    rw [← Map.addEdge_t1_new0 M w₀ w₁]; exact (M'.sameFace_t1 M.newFlag0).symm
  have hnew2_y : M'.SameFace (M.oldFlag w₁) M.newFlag2 := by
    have h23 : M'.SameFace M.newFlag2 M.newFlag3 := by
      rw [← M.extT0_new2]; exact M'.sameFace_t0 M.newFlag2
    have h3y : M'.SameFace M.newFlag3 (M.oldFlag w₁) := by
      rw [← Map.addEdge_t1_new3 M w₀ w₁]; exact M'.sameFace_t1 M.newFlag3
    exact (h23.trans h3y).symm
  have eq_of_idx : ∀ {a b : ℕ} (ha : a ∈ S.sites) (hb : b ∈ S.sites), S.sites.idxOf a = S.sites.idxOf b → a = b := by
    intro a b ha hb h
    have h1 := List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ha)
    have h2 := List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hb)
    rw [List.getElem_idxOf] at h1 h2
    have h3 : S.sites[S.sites.idxOf a]? = S.sites[S.sites.idxOf b]? := by rw [h]
    rw [h1, h2] at h3; exact Option.some.inj h3
  have hiu_ne_iw : S.sites.idxOf u ≠ S.sites.idxOf w := fun h => hne (eq_of_idx hu hw h)
  have hiu_ne_iv : S.sites.idxOf u ≠ S.sites.idxOf v := fun h => hvu (eq_of_idx hv hu h.symm)
  have hiw_ne_iv : S.sites.idxOf w ≠ S.sites.idxOf v := fun h => hvw (eq_of_idx hv hw h.symm)
  -- Express `outerSiteFlag hv` as `M.faceStep^[d] w₀` with `0 < d < L`!
  let d := if pu < pv then pv - pu else L - pu + pv
  have hd_lt : d < L := by dsimp only [d]; split_ifs <;> omega
  have hd_eq : M.faceStep^[d] w₀ = T.outerSiteFlag hv := by
    dsimp only [d, w₀, outerSiteFlag]
    split_ifs with hlt
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
    · rw [← Function.iterate_add_apply]
      have hsum : L - pu + pv + pu = pv + L := by omega
      rw [hsum, Function.iterate_add_apply, M.faceStep_iterate_faceLength T.outerCorner]
  have hlt_iff_p : ∀ {a b : ℕ} (ha : a ∈ S.sites) (hb : b ∈ S.sites),
      S.sites.idxOf a < S.sites.idxOf b ↔ T.outerSitePos ha < T.outerSitePos hb := by
    intro a b ha hb; constructor
    · exact T.outerSitePos_strictMono ha hb
    · intro hp; by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
      · have hab : b = a := eq_of_idx hb ha heq
        subst hab; omega
      · exact lt_asymm hp (T.outerSitePos_strictMono hb ha hlt)
  constructor
  · intro hcb
    have hd_lt_k : d < k := by
      unfold CyclicBetween at hcb
      dsimp only [d, k]
      have h1 := hlt_iff_p hu hw
      have h2 := hlt_iff_p hu hv
      have h3 := hlt_iff_p hv hw
      have h4 := hlt_iff_p hw hv
      have h5 := hlt_iff_p hv hu
      split_ifs at hcb ⊢ <;> omega
    have hstep := hpref.1 d (by omega)
    rw [hd_eq] at hstep
    have hsf_d : M'.SameFace (M.oldFlag w₀) (M.oldFlag (T.outerSiteFlag hv)) := by
      rw [← hstep]; exact M'.sameFace_faceStep_iterate (M.oldFlag w₀) d
    exact hsf_d.symm.trans hnew0_x
  · intro hcb
    have hk_lt_d : k < d := by
      unfold CyclicBetween at hcb
      dsimp only [d, k]
      have h1 := hlt_iff_p hu hw
      have h2 := hlt_iff_p hu hv
      have h3 := hlt_iff_p hv hw
      have h4 := hlt_iff_p hw hv
      have h5 := hlt_iff_p hv hu
      split_ifs at hcb ⊢ <;> omega
    have hstep := hpref.2.2.2.1 (d - k) (by rw [hL0]; omega)
    have hsum : k + (d - k) = d := by omega
    rw [hsum, hd_eq] at hstep
    have hsf_d : M'.SameFace (M.oldFlag w₁) (M.oldFlag (T.outerSiteFlag hv)) := by
      rw [← hstep]; exact M'.sameFace_faceStep_iterate (M.oldFlag w₁) (d - k)
    exact hsf_d.symm.trans hnew2_y

/-- Package for the non-center separation of a path `W` between two distinct society vertices
avoiding `R.center`'s edges. -/
private structure NonCenterSep {S : Society} {R : Rendition} (T : TracedMap S R)
    (W : Path) where
  /-- Whether the non-center side is `CyclicBetween (idx W.first) (idx W.last) ·` (`true`)
  or `CyclicBetween (idx W.last) (idx W.first) ·` (`false`). -/
  side : Bool
  /-- The underlying flag-path trace of `W` in `T.map`. -/
  Q : List (Fin T.map.F)
  hWf : W.first ∈ S.sites
  hWl : W.last ∈ S.sites
  hWne : W.first ≠ W.last
  hQ_pos : 0 < Q.length
  hQ_fp : T.map.toMap.FlagPath (Quot.mk T.map.vStep (T.outerSiteFlag hWf))
    (Quot.mk T.map.vStep (T.outerSiteFlag hWl)) Q
  hQ_labs : ∀ f ∈ Q, ∃ v ∈ W.verts, T.map.lab f = some v
  hQ_e : ∀ i j : Fin Q.length, i ≠ j → ¬ T.map.SameEdge Q[i] Q[j]
  hside_spec : let M' := T.map.toMap.addEdge (T.outerSiteFlag hWf) (T.outerSiteFlag hWl)
    let Γ := T.map.toMap.newFlag1 :: Q.map T.map.toMap.oldFlag
    if side then
      ¬ M'.SameFaceSide Γ T.map.toMap.newFlag0 (T.map.toMap.oldFlag T.centerFlag) ∧
        M'.SameFaceSide Γ T.map.toMap.newFlag2 (T.map.toMap.oldFlag T.centerFlag)
    else
      M'.SameFaceSide Γ T.map.toMap.newFlag0 (T.map.toMap.oldFlag T.centerFlag) ∧
        ¬ M'.SameFaceSide Γ T.map.toMap.newFlag2 (T.map.toMap.oldFlag T.centerFlag)

private def NonCenterSep.arc {S : Society} {R : Rendition} {T : TracedMap S R} {W : Path}
    (D : T.NonCenterSep W) (v : ℕ) : Prop :=
  v ∈ S.sites ∧ v ≠ W.first ∧ v ≠ W.last ∧
    if D.side then CyclicBetween (S.sites.idxOf W.first) (S.sites.idxOf W.last) (S.sites.idxOf v)
    else CyclicBetween (S.sites.idxOf W.last) (S.sites.idxOf W.first) (S.sites.idxOf v)

private theorem exists_nonCenterSep {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {W : Path} (hW : W.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hWf : W.first ∈ S.sites) (hWl : W.last ∈ S.sites) (hWne : W.first ≠ W.last)
    (hWav : ∀ e ∈ W.edges, e ∉ (R.cells[R.center]'hCyl.1).edges) :
    Nonempty (T.NonCenterSep W) := by
  classical
  obtain ⟨Q, hQ_pos, hQ_fp, hQ_labs, _, _, hQ_e⟩ :=
    T.nonCenter_path_flagPath hR hCyl hW hWf hWl hWne hWav
  let w₀ := T.outerSiteFlag hWf
  let w₁ := T.outerSiteFlag hWl
  have h01 := T.outerSiteFlag_sameFaceOrbit hWf hWl
  have h01_ne := T.outerSiteFlag_ne hWf hWl hWne
  let M' := T.map.toMap.addEdge w₀ w₁
  have hM' := Map.addEdge_isClosed T.valid.1 h01 h01_ne
  have hχ' : M'.eulerChar = 2 := (Map.eulerChar_addEdge T.valid.1 h01 h01_ne).trans T.sphere
  let Γ := T.map.toMap.newFlag1 :: Q.map T.map.toMap.oldFlag
  have hΓ := closing_cycle_isCycle T.valid.1 h01 h01_ne hQ_pos hQ_fp hQ_e
  obtain ⟨_, hsep_e, hcov⟩ := Map.cycle_two_sides hM' hχ' hΓ
  have h01_f : M'.SameFaceSide Γ T.map.toMap.newFlag0 T.map.toMap.newFlag1 :=
    Relation.EqvGen.rel _ _ (Or.inl (Or.inl T.map.toMap.extT0_new0.symm))
  have h23_f : M'.SameFaceSide Γ T.map.toMap.newFlag2 (M'.t2 T.map.toMap.newFlag1) := by
    rw [show M'.t2 T.map.toMap.newFlag1 = T.map.toMap.newFlag3 from T.map.toMap.extT2_new1]
    exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl T.map.toMap.extT0_new2.symm))
  have hne02 : ¬ M'.SameFaceSide Γ T.map.toMap.newFlag0 T.map.toMap.newFlag2 := fun h =>
    hsep_e T.map.toMap.newFlag1 List.mem_cons_self (sfs_trans (Relation.EqvGen.symm _ _ h01_f) (sfs_trans h h23_f))
  rcases hcov T.map.toMap.newFlag1 List.mem_cons_self (T.map.toMap.oldFlag T.centerFlag) with hc1 | hc2
  · have hc0 : M'.SameFaceSide Γ T.map.toMap.newFlag0 (T.map.toMap.oldFlag T.centerFlag) :=
      sfs_trans h01_f (Relation.EqvGen.symm _ _ hc1)
    exact ⟨⟨false, Q, hWf, hWl, hWne, hQ_pos, hQ_fp, hQ_labs, hQ_e,
      by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hc0, fun h => hne02 (sfs_trans hc0 (Relation.EqvGen.symm _ _ h))⟩⟩⟩
  · have hc2' : M'.SameFaceSide Γ T.map.toMap.newFlag2 (T.map.toMap.oldFlag T.centerFlag) :=
      sfs_trans h23_f (Relation.EqvGen.symm _ _ hc2)
    exact ⟨⟨true, Q, hWf, hWl, hWne, hQ_pos, hQ_fp, hQ_labs, hQ_e,
      by simp only [↓reduceIte]; exact ⟨fun h => hne02 (sfs_trans h (Relation.EqvGen.symm _ _ hc2')), hc2'⟩⟩⟩

/-- Every society vertex `v` in `D.arc` is NOT `SameFaceSide Γ_W` to `centerFlag` in `M'_W`. -/
private theorem NonCenterSep.arc_not_sameFaceSide_center {S : Society} {R : Rendition}
    {T : TracedMap S R} (hS_nd : S.sites.Nodup) {W : Path} (D : T.NonCenterSep W)
    {v : ℕ} (hv : v ∈ S.sites) (harc : D.arc v) :
    let M' := T.map.toMap.addEdge (T.outerSiteFlag D.hWf) (T.outerSiteFlag D.hWl)
    let Γ := T.map.toMap.newFlag1 :: D.Q.map T.map.toMap.oldFlag
    ¬ M'.SameFaceSide Γ (T.map.toMap.oldFlag (T.outerSiteFlag hv)) (T.map.toMap.oldFlag T.centerFlag) := by
  intro M' Γ hsfs
  have hsp := T.outerSiteFlag_split_faces hS_nd D.hWf D.hWl D.hWne v hv harc.2.1 harc.2.2.1
  have hside := D.hside_spec
  have harc_cb := harc.2.2.2
  cases hb : D.side
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hside harc_cb
    have hsf2 : M'.SameFaceSide Γ (T.map.toMap.oldFlag (T.outerSiteFlag hv)) T.map.toMap.newFlag2 :=
      (Map.sameFace_iff_eqvGen.mp (hsp.2 harc_cb)).mono fun _ _ h => Or.inl h
    exact hside.2 (sfs_trans (Relation.EqvGen.symm _ _ hsf2) hsfs)
  · simp only [hb, ↓reduceIte] at hside harc_cb
    have hsf0 : M'.SameFaceSide Γ (T.map.toMap.oldFlag (T.outerSiteFlag hv)) T.map.toMap.newFlag0 :=
      (Map.sameFace_iff_eqvGen.mp (hsp.1 harc_cb)).mono fun _ _ h => Or.inl h
    exact hside.1 (sfs_trans (Relation.EqvGen.symm _ _ hsf0) hsfs)

/-- Conversely, every society vertex `v ∈ S.sites \ {W.first, W.last}` that is NOT
`SameFaceSide Γ_W` to `centerFlag` lies in `D.arc`. -/
private theorem NonCenterSep.mem_arc_of_not_sameFaceSide_center {S : Society} {R : Rendition}
    {T : TracedMap S R} (hS_nd : S.sites.Nodup) {W : Path} (D : T.NonCenterSep W)
    {v : ℕ} (hv : v ∈ S.sites) (hvu : v ≠ W.first) (hvw : v ≠ W.last)
    (hnot : let M' := T.map.toMap.addEdge (T.outerSiteFlag D.hWf) (T.outerSiteFlag D.hWl)
      let Γ := T.map.toMap.newFlag1 :: D.Q.map T.map.toMap.oldFlag
      ¬ M'.SameFaceSide Γ (T.map.toMap.oldFlag (T.outerSiteFlag hv)) (T.map.toMap.oldFlag T.centerFlag)) :
    D.arc v := by
  have hsp := T.outerSiteFlag_split_faces hS_nd D.hWf D.hWl D.hWne v hv hvu hvw
  have hside := D.hside_spec
  have eq_of_idx : ∀ {a b : ℕ} (ha : a ∈ S.sites) (hb : b ∈ S.sites), S.sites.idxOf a = S.sites.idxOf b → a = b := by
    intro a b ha hb h
    have h1 := List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ha)
    have h2 := List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hb)
    rw [List.getElem_idxOf] at h1 h2
    have h3 : S.sites[S.sites.idxOf a]? = S.sites[S.sites.idxOf b]? := by rw [h]
    rw [h1, h2] at h3; exact Option.some.inj h3
  have hiu_ne_iw : S.sites.idxOf W.first ≠ S.sites.idxOf W.last := fun h => D.hWne (eq_of_idx D.hWf D.hWl h)
  have hiu_ne_iv : S.sites.idxOf W.first ≠ S.sites.idxOf v := fun h => hvu (eq_of_idx hv D.hWf h.symm)
  have hiw_ne_iv : S.sites.idxOf W.last ≠ S.sites.idxOf v := fun h => hvw (eq_of_idx hv D.hWl h.symm)
  have hcb_or : CyclicBetween (S.sites.idxOf W.first) (S.sites.idxOf W.last) (S.sites.idxOf v) ∨
      CyclicBetween (S.sites.idxOf W.last) (S.sites.idxOf W.first) (S.sites.idxOf v) := by
    unfold CyclicBetween; split_ifs <;> omega
  refine ⟨hv, hvu, hvw, ?_⟩
  cases hb : D.side
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hside ⊢
    rcases hcb_or with hcb | hcb
    · exfalso
      have hsf0 : (T.map.toMap.addEdge (T.outerSiteFlag D.hWf) (T.outerSiteFlag D.hWl)).SameFaceSide
          (T.map.toMap.newFlag1 :: D.Q.map T.map.toMap.oldFlag)
          (T.map.toMap.oldFlag (T.outerSiteFlag hv)) T.map.toMap.newFlag0 :=
        (Map.sameFace_iff_eqvGen.mp (hsp.1 hcb)).mono fun _ _ h => Or.inl h
      exact hnot (sfs_trans hsf0 hside.1)
    · exact hcb
  · simp only [hb, ↓reduceIte] at hside ⊢
    rcases hcb_or with hcb | hcb
    · exact hcb
    · exfalso
      have hsf2 : (T.map.toMap.addEdge (T.outerSiteFlag D.hWf) (T.outerSiteFlag D.hWl)).SameFaceSide
          (T.map.toMap.newFlag1 :: D.Q.map T.map.toMap.oldFlag)
          (T.map.toMap.oldFlag (T.outerSiteFlag hv)) T.map.toMap.newFlag2 :=
        (Map.sameFace_iff_eqvGen.mp (hsp.2 hcb)).mono fun _ _ h => Or.inl h
      exact hnot (sfs_trans hsf2 hside.2)

/-- **Path separation across a non-center society path**: any path `P` in `S.graph` vertex-disjoint
from `W` starting in `D.arc` avoids `(R.cells[R.center]'hCyl.1).verts` completely, and if `P.last ∈ S.sites`,
then `P.last ∈ D.arc`. -/
private theorem NonCenterSep.disjoint_path_separates {S : Society} {R : Rendition}
    {T : TracedMap S R} (hS_nd : S.sites.Nodup) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {W : Path} (hW : W.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (D : T.NonCenterSep W)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hdisj : ∀ v ∈ P.verts, v ∉ W.verts) (hstart : D.arc P.first) :
    (∀ v ∈ P.verts, v ∉ (R.cells[R.center]'hCyl.1).verts) ∧
    (∀ e ∈ P.edges, e ∉ (R.cells[R.center]'hCyl.1).edges) ∧
    (P.last ∈ S.sites → D.arc P.last) := by
  classical
  let w₀ := T.outerSiteFlag D.hWf
  let w₁ := T.outerSiteFlag D.hWl
  have h01 := T.outerSiteFlag_sameFaceOrbit D.hWf D.hWl
  have h01_ne := T.outerSiteFlag_ne D.hWf D.hWl D.hWne
  let M' := T.map.toMap.addEdge w₀ w₁
  have hM' := Map.addEdge_isClosed T.valid.1 h01 h01_ne
  let Γ := T.map.toMap.newFlag1 :: D.Q.map T.map.toMap.oldFlag
  have hΓ := closing_cycle_isCycle T.valid.1 h01 h01_ne D.hQ_pos D.hQ_fp D.hQ_e
  have hsv_old : ∀ u v : Fin T.map.F, M'.SameVertex (T.map.toMap.oldFlag u) (T.map.toMap.oldFlag v) ↔
      T.map.SameVertex u v := fun u v => Map.sameVertex_addEdge_old_iff T.valid.1 h01 h01_ne
  have hnew1_v : M'.SameVertex T.map.toMap.newFlag1 (T.map.toMap.oldFlag w₁) := by
    have h1 : M'.SameVertex T.map.toMap.newFlag1 (T.map.toMap.oldFlag (T.map.t1 w₁)) := by
      rw [← Map.addEdge_t1_new1 T.map.toMap w₀ w₁]; exact M'.sameVertex_t1 T.map.toMap.newFlag1
    exact h1.trans ((hsv_old _ _).mpr (T.map.sameVertex_t1 w₁).symm)
  have hW_last_mem : W.last ∈ W.verts := by
    have hp := List.length_pos_of_ne_nil hW.1
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]; exact List.getElem_mem _
  have hav_Γ : ∀ v ∈ P.verts, ∀ z : Fin T.map.F, T.map.lab z = some v →
      ∀ c ∈ Γ, ¬ M'.SameVertex (T.map.toMap.oldFlag z) c := by
    intro v hv z hz c hc hsv
    rcases List.mem_cons.mp hc with rfl | hc'
    · have h1 := (hsv_old _ _).mp (hsv.trans hnew1_v)
      have heq := Option.some.inj (hz.symm.trans ((T.valid.lab_eq_of_sameVertex h1).trans (T.outerSiteFlag_lab D.hWl)))
      exact hdisj v hv (heq ▸ hW_last_mem)
    · rcases List.mem_map.mp hc' with ⟨q, hq, rfl⟩
      obtain ⟨w, hwW, hqw⟩ := D.hQ_labs q hq
      have h1 := (hsv_old _ _).mp hsv
      have heq := Option.some.inj (hz.symm.trans ((T.valid.lab_eq_of_sameVertex h1).trans hqw))
      exact hdisj v hv (heq ▸ hwW)
  have hP_pos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  have hP_f0 : P.verts[0]'hP_pos = P.first := by
    rcases List.exists_cons_of_ne_nil hP.1 with ⟨v, vs, hvs⟩; simp [Path.first, hvs]
  have hnot_ctr_v : ∀ v ∈ P.verts, v ∉ (R.cells[R.center]'hCyl.1).verts := by
    by_contra hex; push Not at hex
    rcases hex with ⟨v, hvP, hvC⟩
    rcases List.mem_iff_getElem.mp hvP with ⟨k0, hk0, rfl⟩
    have hex_k : ∃ k, ∃ hk : k < P.verts.length, P.verts[k]'hk ∈ (R.cells[R.center]'hCyl.1).verts := ⟨k0, hk0, hvC⟩
    let b := Nat.find hex_k
    have hb : b < P.verts.length := (Nat.find_spec hex_k).1
    have hbC : P.verts[b]'hb ∈ (R.cells[R.center]'hCyl.1).verts := (Nat.find_spec hex_k).2
    have hb_min : ∀ m (hm : m < b), P.verts[m]'(by omega) ∉ (R.cells[R.center]'hCyl.1).verts :=
      fun m hm hmem => Nat.find_min hex_k hm ⟨by omega, hmem⟩
    have hb_node : R.map.IsNode (P.verts[b]'hb) := by
      by_cases hb0 : b = 0
      · have hbe : P.verts[b]'hb = P.verts[0]'hP_pos := by congr 1
        rw [hbe, hP_f0]; exact hR.site_isNode hstart.1
      · have hEL := hP.2.2.1
        have hlt_e := (hP.2.2.2.2 ⟨b - 1, by omega⟩).1
        have hJ := (hP.2.2.2.2 ⟨b - 1, by omega⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : b - 1 < P.verts.length),
            List.getD_eq_getElem _ _ (by omega : b - 1 + 1 < P.verts.length)] at hJ
        have hge : P.verts[b - 1 + 1]'(by omega) = P.verts[b]'hb := by congr 1; omega
        rw [hge] at hJ
        let c := Rendition.cellOfEdge hR hlt_e
        have hcmem := Rendition.cellOfEdge_mem hR hlt_e
        obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[c] (List.getElem_mem c.2) _ hcmem
        have hvb_c : P.verts[b]'hb ∈ R.cells[c].verts := by
          rcases hJ with ⟨_, hb2⟩ | ⟨ha2, _⟩; exact hb2 ▸ h2; exact ha2 ▸ h1
        have hvm_c : P.verts[b - 1]'(by omega) ∈ R.cells[c].verts := by
          rcases hJ with ⟨ha1, _⟩ | ⟨_, hb1⟩; exact ha1 ▸ h1; exact hb1 ▸ h2
        have hc_ne : c ≠ ⟨R.center, hCyl.1⟩ := fun heq => by
          rw [show R.cells[c] = R.cells[R.center]'hCyl.1 by rw [Fin.getElem_fin]; congr 1; exact congrArg Fin.val heq] at hvm_c
          exact hb_min (b - 1) (by omega) hvm_c
        exact hR.shared_vert_is_node hc_ne hvb_c hbC
    have hb_port : P.verts[b]'hb ∈ (R.cells[R.center]'hCyl.1).ports :=
      hR.node_in_cell_is_port (List.getElem_mem hCyl.1) hbC hb_node
    have hex_zc : ∃ zc : Fin T.map.F, T.map.SameFace T.centerFlag zc ∧ T.map.lab zc = some (P.verts[b]'hb) := by
      obtain ⟨x, hfx, pos, _, _, hlab⟩ := T.center_appears hCyl.1
      rcases List.mem_iff_getElem.mp hb_port with ⟨j, hj, hjeq⟩
      exact ⟨T.map.faceStep^[pos ⟨j, hj⟩] x, hfx.trans (T.map.toMap.sameFace_faceStep_iterate x _),
        by have hl := hlab ⟨j, hj⟩; simpa only [Fin.getElem_fin, hjeq] using hl⟩
    obtain ⟨zc, hzc_sf, hzc_lab⟩ := hex_zc
    have hav_e : ∀ m (hm : m < b),
        (Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m, by have := hP.2.2.1; omega⟩).1).1 ≠ R.center := by
      intro m hm hEq
      have hlt_e := (hP.2.2.2.2 ⟨m, by have := hP.2.2.1; omega⟩).1
      have hJ := (hP.2.2.2.2 ⟨m, by have := hP.2.2.1; omega⟩).2.2
      rw [List.getD_eq_getElem _ _ (by omega : m < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : m + 1 < P.verts.length)] at hJ
      have hmem_c := Rendition.cellOfEdge_mem hR hlt_e
      rw [show R.cells[Rendition.cellOfEdge hR hlt_e] = R.cells[R.center]'hCyl.1 by rw [Fin.getElem_fin]; congr 1] at hmem_c
      obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 (R.cells[R.center]'hCyl.1) (List.getElem_mem hCyl.1) _ hmem_c
      have hvm : P.verts[m]'(by omega) ∈ (R.cells[R.center]'hCyl.1).verts := by
        rcases hJ with ⟨ha, _⟩ | ⟨_, hb'⟩; exact ha ▸ h1; exact hb' ▸ h2
      exact hb_min m hm hvm
    have hsfs1 : M'.SameFaceSide Γ (T.map.toMap.oldFlag (T.outerSiteFlag hstart.1)) (T.map.toMap.oldFlag zc) :=
      sameFaceSide_along_node_chain T hR hCyl hM' T.map.toMap.oldFlag T.map.toMap.extT0_old
        (fun u v h => (hsv_old u v).mpr h) hΓ hP hb
        (hP_f0.symm ▸ hR.site_isNode hstart.1) hb_node hav_e
        (fun m hm z hz => hav_Γ _ (List.getElem_mem _) z hz)
        (by rw [hP_f0]; exact T.outerSiteFlag_lab hstart.1) hzc_lab
    have hsf_ctr : M'.SameFace (T.map.toMap.oldFlag T.centerFlag) (T.map.toMap.oldFlag zc) :=
      (Map.addEdge_sameFace_untouched_iff T.valid.1 h01 h01_ne
        (fun h => T.outer_ne_center ((T.outerSiteFlag_sameFace D.hWf).trans h)) zc).mpr hzc_sf
    have hsfs2 : M'.SameFaceSide Γ (T.map.toMap.oldFlag zc) (T.map.toMap.oldFlag T.centerFlag) :=
      (Map.sameFace_iff_eqvGen.mp hsf_ctr.symm).mono fun _ _ h => Or.inl h
    exact D.arc_not_sameFaceSide_center hS_nd hstart.1 hstart (sfs_trans hsfs1 hsfs2)
  have hnot_ctr_e : ∀ e ∈ P.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := by
    intro e he heC
    rcases List.mem_iff_getElem.mp he with ⟨m, hm, rfl⟩
    have hEL := hP.2.2.1
    have hJ := (hP.2.2.2.2 ⟨m, hm⟩).2.2
    rw [List.getD_eq_getElem _ _ (by omega : m < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : m + 1 < P.verts.length)] at hJ
    obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 (R.cells[R.center]'hCyl.1) (List.getElem_mem hCyl.1) _ heC
    have hvm : P.verts[m]'(by omega) ∈ (R.cells[R.center]'hCyl.1).verts := by
      rcases hJ with ⟨ha, _⟩ | ⟨_, hb'⟩; exact ha ▸ h1; exact hb' ▸ h2
    exact hnot_ctr_v _ (List.getElem_mem _) hvm
  refine ⟨hnot_ctr_v, hnot_ctr_e, fun hlast_site => ?_⟩
  have hP_fl : P.verts[P.verts.length - 1]'(by omega) = P.last := by
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    simp [show P.verts.length - 1 < P.verts.length by omega]
  have hP_last_mem : P.last ∈ P.verts := hP_fl ▸ List.getElem_mem _
  have hW_first_mem : W.first ∈ W.verts := by
    rcases List.exists_cons_of_ne_nil hW.1 with ⟨v, vs, hvs⟩; simp [Path.first, hvs]
  have hne_f : P.last ≠ W.first := fun h => hdisj P.last hP_last_mem (h ▸ hW_first_mem)
  have hne_l : P.last ≠ W.last := fun h => hdisj P.last hP_last_mem (h ▸ hW_last_mem)
  have hsfs_end : M'.SameFaceSide Γ (T.map.toMap.oldFlag (T.outerSiteFlag hstart.1))
      (T.map.toMap.oldFlag (T.outerSiteFlag hlast_site)) :=
    sameFaceSide_along_node_chain T hR hCyl hM' T.map.toMap.oldFlag T.map.toMap.extT0_old
      (fun u v h => (hsv_old u v).mpr h) hΓ hP (show P.verts.length - 1 < P.verts.length by omega)
      (hP_f0.symm ▸ hR.site_isNode hstart.1) (hP_fl.symm ▸ hR.site_isNode hlast_site)
      (fun m hm hEq => by
        have hlt_e := (hP.2.2.2.2 ⟨m, by have := hP.2.2.1; omega⟩).1
        have hmem_c := Rendition.cellOfEdge_mem hR hlt_e
        rw [show R.cells[Rendition.cellOfEdge hR hlt_e] = R.cells[R.center]'hCyl.1 by rw [Fin.getElem_fin]; congr 1] at hmem_c
        exact hnot_ctr_e _ (List.getElem_mem _) hmem_c)
      (fun m hm z hz => hav_Γ _ (List.getElem_mem _) z hz)
      (by rw [hP_f0]; exact T.outerSiteFlag_lab hstart.1)
      (by rw [hP_fl]; exact T.outerSiteFlag_lab hlast_site)
  exact D.mem_arc_of_not_sameFaceSide_center hS_nd hlast_site hne_f hne_l
    (fun h => D.arc_not_sameFaceSide_center hS_nd hstart.1 hstart (sfs_trans hsfs_end h))

/-- **Strict nesting of `nonCenterArc`**: if `Q` is a path avoiding `R.center`'s edges with distinct
society vertex endpoints, vertex-disjoint from `W`, and `Q.first ∈ D_W.arc`, then
`D_Q.arc ⊆ D_W.arc` and `Q.first ∈ D_W.arc ∧ ¬ D_Q.arc Q.first`. -/
private theorem NonCenterSep.arc_ssubset {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS_nd : S.sites.Nodup) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {W Q : Path} (hW : W.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (DW : T.NonCenterSep W) (DQ : T.NonCenterSep Q)
    (hdisj : ∀ v ∈ Q.verts, v ∉ W.verts) (hQf : DW.arc Q.first) :
    (∀ v, DQ.arc v → DW.arc v) ∧ ¬ DQ.arc Q.first := by
  have hQl : DW.arc Q.last := (DW.disjoint_path_separates hS_nd hR hCyl hW hQ hdisj hQf).2.2 DQ.hWl
  -- First show `¬ DQ.arc W.first` by lifting both chords simultaneously into `M_both`!
  have hWf_not_DQ : ¬ DQ.arc W.first := by
    intro hWf_in
    let M := T.map.toMap
    have hM := T.valid.1
    let w₀ := T.outerSiteFlag DW.hWf
    let w₁ := T.outerSiteFlag DW.hWl
    let q₀ := T.outerSiteFlag DQ.hWf
    let q₁ := T.outerSiteFlag DQ.hWl
    have hw_orb := T.outerSiteFlag_sameFaceOrbit DW.hWf DW.hWl
    have hw_ne := T.outerSiteFlag_ne DW.hWf DW.hWl DW.hWne
    have hq_orb := T.outerSiteFlag_sameFaceOrbit DQ.hWf DQ.hWl
    have hq_ne := T.outerSiteFlag_ne DQ.hWf DQ.hWl DQ.hWne
    let M_W := M.addEdge w₀ w₁
    let M_Q := M.addEdge q₀ q₁
    have hM_W := Map.addEdge_isClosed hM hw_orb hw_ne
    have hM_Q := Map.addEdge_isClosed hM hq_orb hq_ne
    let Γ_W := M.newFlag1 :: DW.Q.map M.oldFlag
    let Γ_Q := M.newFlag1 :: DQ.Q.map M.oldFlag
    have hΓ_W := closing_cycle_isCycle hM hw_orb hw_ne DW.hQ_pos DW.hQ_fp DW.hQ_e
    have hΓ_Q := closing_cycle_isCycle hM hq_orb hq_ne DQ.hQ_pos DQ.hQ_fp DQ.hQ_e
    -- Both `q₀` and `q₁` lie on the SAME face of `M_W` (the non-center side of `(w₀, w₁)`),
    -- so `M_W.SameFaceOrbit (M.oldFlag q₀) (M.oldFlag q₁)`!
    have hsp_q0 := T.outerSiteFlag_split_faces hS_nd DW.hWf DW.hWl DW.hWne Q.first DQ.hWf hQf.2.1 hQf.2.2.1
    have hsp_q1 := T.outerSiteFlag_split_faces hS_nd DW.hWf DW.hWl DW.hWne Q.last DQ.hWl hQl.2.1 hQl.2.2.1
    have hsf_q01 : M_W.SameFace (M.oldFlag q₀) (M.oldFlag q₁) := by
      have h1 := hQf.2.2.2; have h2 := hQl.2.2.2
      cases hb : DW.side
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact (hsp_q0.2 h1).trans (hsp_q1.2 h2).symm
      · simp only [hb, ↓reduceIte] at h1 h2
        exact (hsp_q0.1 h1).trans (hsp_q1.1 h2).symm
    -- Moreover, `q₀` and `q₁` have the SAME orientation color `T.orient = true`, so they are in the
    -- same `faceStep`-orbit (not the `t0`-orbit) of `M_W`!
    have hq01_orb_W : M_W.SameFaceOrbit (M.oldFlag q₀) (M.oldFlag q₁) := by
      rcases hM_W.sameFace_iff_orbits.mp hsf_q01 with h | ⟨k, hk⟩
      · exact h
      · exfalso
        -- Extend `T.orient` to `M_W`: `q₀` and `q₁` both have color `true`, while `t0 q₀` has `false`!
        let colW : Fin M_W.F → Bool := fun z =>
          if hz : z.1 < M.F then T.orient ⟨z.1, hz⟩
          else if z.1 = M.F ∨ z.1 = M.F + 3 then false else true
        have hcw0 : T.orient w₀ = true :=
          (T.orient_isOrientation.col_faceStep_iterate T.outerCorner _).trans T.orient_outerCorner
        have hcw1 : T.orient w₁ = true :=
          (T.orient_isOrientation.col_faceStep_iterate T.outerCorner _).trans T.orient_outerCorner
        have hcq0 : colW (M.oldFlag q₀) = true := by
          have hq0_lt : q₀.1 < M.F := q₀.2
          simp only [colW, Map.oldFlag, hq0_lt, ↓reduceDIte, Fin.eta]
          exact (T.orient_isOrientation.col_faceStep_iterate T.outerCorner _).trans T.orient_outerCorner
        have hcq1 : colW (M.oldFlag q₁) = true := by
          have hq1_lt : q₁.1 < M.F := q₁.2
          simp only [colW, Map.oldFlag, hq1_lt, ↓reduceDIte, Fin.eta]
          exact (T.orient_isOrientation.col_faceStep_iterate T.outerCorner _).trans T.orient_outerCorner
        have ht1_col : ∀ x : Fin M.F, T.orient (M.t1 x) = !(T.orient x) :=
          T.orient_isOrientation.col_t1_eq_not
        have hcolW_t0 : ∀ z : Fin M_W.F, colW (M_W.t0 z) = !(colW z) := by
          intro z; rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [show M_W.t0 (M.oldFlag u) = M.oldFlag (M.t0 u) from M.extT0_old u]
            simp only [colW, Map.oldFlag, u.2, (M.t0 u).2, ↓reduceDIte, Fin.eta]
            exact T.orient_isOrientation.col_t0_eq_not u
          · rw [show M_W.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [colW, Map.newFlag0, Map.newFlag1]
          · rw [show M_W.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [colW, Map.newFlag0, Map.newFlag1]
          · rw [show M_W.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [colW, Map.newFlag2, Map.newFlag3]
          · rw [show M_W.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [colW, Map.newFlag2, Map.newFlag3]
        have hcolW_t1 : ∀ z : Fin M_W.F, colW (M_W.t1 z) = !(colW z) := by
          intro z; rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
          · by_cases h1 : u = w₀
            · subst h1; rw [show M_W.t1 (M.oldFlag w₀) = M.newFlag0 from by rw [← Map.addEdge_t1_new0 M w₀ w₁, hM_W.t1_t1]]
              simp [colW, Map.oldFlag, Map.newFlag0, w₀.2, hcw0]
            · by_cases h2 : u = M.t1 w₀
              · subst h2; rw [show M_W.t1 (M.oldFlag (M.t1 w₀)) = M.newFlag2 from by rw [← Map.addEdge_t1_new2 M w₀ w₁, hM_W.t1_t1]]
                simp [colW, Map.oldFlag, Map.newFlag2, (M.t1 w₀).2, ht1_col, hcw0]
              · by_cases h3 : u = w₁
                · subst h3; rw [show M_W.t1 (M.oldFlag w₁) = M.newFlag3 from by rw [← Map.addEdge_t1_new3 M w₀ w₁, hM_W.t1_t1]]
                  simp [colW, Map.oldFlag, Map.newFlag3, w₁.2, hcw1]
                · by_cases h4 : u = M.t1 w₁
                  · subst h4; rw [show M_W.t1 (M.oldFlag (M.t1 w₁)) = M.newFlag1 from by rw [← Map.addEdge_t1_new1 M w₀ w₁, hM_W.t1_t1]]
                    simp [colW, Map.oldFlag, Map.newFlag1, (M.t1 w₁).2, ht1_col, hcw1]
                  · have ht1 : M_W.t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
                      simp [M_W, Map.addEdge, Map.oldFlag, u.2, h1, h2, h3, h4]
                    rw [ht1]; simp only [colW, Map.oldFlag, u.2, (M.t1 u).2, ↓reduceDIte, Fin.eta]
                    exact ht1_col u
          · rw [Map.addEdge_t1_new0]; simp [colW, Map.oldFlag, Map.newFlag0, w₀.2, hcw0]
          · rw [Map.addEdge_t1_new1]; simp [colW, Map.oldFlag, Map.newFlag1, (M.t1 w₁).2, ht1_col, hcw1]
          · rw [Map.addEdge_t1_new2]; simp [colW, Map.oldFlag, Map.newFlag2, (M.t1 w₀).2, ht1_col, hcw0]
          · rw [Map.addEdge_t1_new3]; simp [colW, Map.oldFlag, Map.newFlag3, w₁.2, hcw1]
        have hcolW_fs : ∀ n z, colW (M_W.faceStep^[n] z) = colW z := by
          intro n z; induction n with
          | zero => rfl
          | succ n ih => rw [Function.iterate_succ_apply', Map.faceStep, hcolW_t1, hcolW_t0, Bool.not_not, ih]
        have hbad := hcolW_fs k (M_W.t0 (M.oldFlag q₀))
        rw [hk, hcq1, hcolW_t0, hcq0] at hbad; exact Bool.noConfusion hbad
    have hq01_ne_W : M.oldFlag q₀ ≠ M.oldFlag q₁ := fun h => hq_ne (M.oldFlag_injective h)
    let M_both := M_W.addEdge (M.oldFlag q₀) (M.oldFlag q₁)
    have hM_both := Map.addEdge_isClosed hM_W hq01_orb_W hq01_ne_W
    let Γ_W' := Γ_W.map M_W.oldFlag
    let Γ_Q' := M_W.newFlag1 :: DQ.Q.map (fun z => M_W.oldFlag (M.oldFlag z))
    -- Every flag `z` with `M_both.OnCycle Γ_Q' z` is NOT `SameFaceSide Γ_W'` to `centerFlag`!
    have hQ'_not_ctr : ∀ z : Fin M_both.F, M_both.OnCycle Γ_Q' z →
        ¬ M_both.SameFaceSide Γ_W' z (M_W.oldFlag (M.oldFlag T.centerFlag)) := by
      have hq0_not : ¬ M_both.SameFaceSide Γ_W' (M_W.oldFlag (M.oldFlag q₀))
          (M_W.oldFlag (M.oldFlag T.centerFlag)) := fun h =>
        DW.arc_not_sameFaceSide_center hS_nd DQ.hWf hQf
          ((addEdge_sameFaceSide_old_iff hM_W hq01_orb_W hq01_ne_W Γ_W _ _).mp h)
      have hsv_old_W : ∀ u v : Fin M.F, M_W.SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v :=
        fun u v => Map.sameVertex_addEdge_old_iff hM hw_orb hw_ne
      have hnew1_W_v : M_W.SameVertex M.newFlag1 (M.oldFlag w₁) := by
        have h1 : M_W.SameVertex M.newFlag1 (M.oldFlag (M.t1 w₁)) := by
          rw [← Map.addEdge_t1_new1 M w₀ w₁]; exact M_W.sameVertex_t1 M.newFlag1
        exact h1.trans ((hsv_old_W _ _).mpr (M.sameVertex_t1 w₁).symm)
      have hW_last_mem : W.last ∈ W.verts := by
        have hp := List.length_pos_of_ne_nil hW.1
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]; exact List.getElem_mem _
      have hQ_flags_sfs : ∀ f ∈ DQ.Q, M_W.SameFaceSide Γ_W (M.oldFlag f) (M.oldFlag q₀) := by
        -- Induct along `DQ.Q` from `q₀`: every vertex of `DQ.Q` is in `Q.verts`, disjoint from `W.verts`!
        have hav_v : ∀ v ∈ Q.verts, ∀ z : Fin M.F, T.map.lab z = some v →
            ∀ c ∈ Γ_W, ¬ M_W.SameVertex (M.oldFlag z) c := by
          intro v hv z hz c hc hsv
          rcases List.mem_cons.mp hc with rfl | hc'
          · have h1 := (hsv_old_W _ _).mp (hsv.trans hnew1_W_v)
            have heq := Option.some.inj (hz.symm.trans ((T.valid.lab_eq_of_sameVertex h1).trans (T.outerSiteFlag_lab DW.hWl)))
            exact hdisj v hv (heq ▸ hW_last_mem)
          · rcases List.mem_map.mp hc' with ⟨d, hd, rfl⟩
            obtain ⟨w, hwW, hdw⟩ := DW.hQ_labs d hd
            have h1 := (hsv_old_W _ _).mp hsv
            have heq := Option.some.inj (hz.symm.trans ((T.valid.lab_eq_of_sameVertex h1).trans hdw))
            exact hdisj v hv (heq ▸ hwW)
        rcases DQ.hQ_fp with ⟨hQnil, _⟩ | ⟨_, h0, _, hchain, _, _⟩
        · intro f hf; simp [hQnil] at hf
        · have hind : ∀ r (hr : r < DQ.Q.length), M_W.SameFaceSide Γ_W (M.oldFlag (DQ.Q[r]'hr)) (M.oldFlag q₀) := by
            intro r
            induction r with
            | zero =>
              intro hr
              obtain ⟨v, hvQ, hlv⟩ := DQ.hQ_labs _ (List.getElem_mem hr)
              exact sameFaceSide_of_sameVertex_avoids hM_W hΓ_W ((hsv_old_W _ _).mpr h0) (hav_v v hvQ _ hlv)
            | succ r ih =>
              intro hr
              have hprev := ih (by omega)
              obtain ⟨v, hvQ, hlv⟩ := DQ.hQ_labs _ (List.getElem_mem hr)
              have hstep1 : M_W.SameFaceSide Γ_W (M.oldFlag (DQ.Q[r + 1]'hr))
                  (M_W.t0 (M.oldFlag (DQ.Q[r]'(by omega)))) := by
                rw [show M_W.t0 (M.oldFlag _) = M.oldFlag (M.t0 _) from M.extT0_old _]
                exact sameFaceSide_of_sameVertex_avoids hM_W hΓ_W
                  ((hsv_old_W _ _).mpr (hchain ⟨r, by omega⟩ hr).symm) (hav_v v hvQ _ hlv)
              have hstep2 : M_W.SameFaceSide Γ_W (M_W.t0 (M.oldFlag (DQ.Q[r]'(by omega))))
                  (M.oldFlag (DQ.Q[r]'(by omega))) :=
                Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
              exact sfs_trans hstep1 (sfs_trans hstep2 hprev)
          intro f hf; rcases List.mem_iff_getElem.mp hf with ⟨r, hr, rfl⟩; exact hind r hr
      -- Every `g ∈ Γ_Q'` is NOT on `Γ_W'` and IS `SameFaceSide Γ_W'` to `q₀`!
      have hg_sfs : ∀ g ∈ Γ_Q', ¬ M_both.OnCycle Γ_W' g ∧
          M_both.SameFaceSide Γ_W' g (M_W.oldFlag (M.oldFlag q₀)) := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · refine ⟨?_, ?_⟩
          · rintro ⟨c, hc, hse⟩
            rcases List.mem_map.mp hc with ⟨u, _, rfl⟩
            exact addEdge_not_sameEdge_new_old' (M.oldFlag q₀) (M.oldFlag q₁) (by dsimp [Map.newFlag1]; omega) u hse.symm
          · have h1 : M_both.SameFaceSide Γ_W' M_W.newFlag1 M_W.newFlag0 :=
              Relation.EqvGen.rel _ _ (Or.inl (Or.inl M_W.extT0_new1.symm))
            have h2 : M_both.SameFaceSide Γ_W' M_W.newFlag0 (M_W.oldFlag (M.oldFlag q₀)) :=
              Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new0 M_W _ _).symm))
            exact sfs_trans h1 h2
        · rcases List.mem_map.mp hg' with ⟨f, hf, rfl⟩
          refine ⟨?_,
            (addEdge_sameFaceSide_old_iff hM_W hq01_orb_W hq01_ne_W Γ_W _ _).mpr (hQ_flags_sfs f hf)⟩
          rintro ⟨c, hc, hse⟩
          rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
          have hseW := (addEdge_sameEdge_old_iff' (M.oldFlag q₀) (M.oldFlag q₁) _ _).mp hse
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact addEdge_not_sameEdge_new_old' w₀ w₁ (z := M.newFlag1) (by change M.F ≤ M.F + 1; omega) f hseW
          · rcases List.mem_map.mp hu' with ⟨d, hd, rfl⟩
            have hseM := (addEdge_sameEdge_old_iff' w₀ w₁ d f).mp hseW
            obtain ⟨vq, hvq, hfq⟩ := DQ.hQ_labs f hf
            obtain ⟨vw, hvw, hdw⟩ := DW.hQ_labs d hd
            rcases (M.sameEdge_iff hM).mp hseM with h | h | h | h
            · exact hdisj vq hvq ((Option.some.inj (hfq.symm.trans (h ▸ hdw))) ▸ hvw)
            · rcases List.mem_iff_getElem.mp hd with ⟨idx, hidx, rfl⟩
              have hveq : M.SameVertex f (M.t0 (DW.Q[idx]'hidx)) := h ▸ M.sameVertex_refl _
              rcases DW.hQ_fp with ⟨hWnil, _⟩ | ⟨_, _, hlastW, hchainW, _, _⟩
              · simp [hWnil] at hidx
              · by_cases hi1 : idx + 1 < DW.Q.length
                · obtain ⟨w', hw', hlw'⟩ := DW.hQ_labs _ (List.getElem_mem hi1)
                  have heq := Option.some.inj (hfq.symm.trans ((T.valid.lab_eq_of_sameVertex (hveq.trans (hchainW ⟨idx, hidx⟩ hi1))).trans hlw'))
                  exact hdisj vq hvq (heq ▸ hw')
                · have hge : DW.Q[idx]'hidx = DW.Q[DW.Q.length - 1]'(by omega) := by congr 1; omega
                  have heq := Option.some.inj (hfq.symm.trans ((T.valid.lab_eq_of_sameVertex (hveq.trans (hge ▸ hlastW))).trans (T.outerSiteFlag_lab DW.hWl)))
                  exact hdisj vq hvq (heq ▸ hW_last_mem)
            · exact hdisj vq hvq ((Option.some.inj (hfq.symm.trans ((T.valid.lab_eq_of_sameVertex (h ▸ (M.sameVertex_t2 _).symm)).trans hdw))) ▸ hvw)
            · have hveq : M.SameVertex f (M.t0 d) := by
                rw [h, hM.t0_t2]; exact (M.sameVertex_t2 _).symm
              rcases List.mem_iff_getElem.mp hd with ⟨idx, hidx, rfl⟩
              rcases DW.hQ_fp with ⟨hWnil, _⟩ | ⟨_, _, hlastW, hchainW, _, _⟩
              · simp [hWnil] at hidx
              · by_cases hi1 : idx + 1 < DW.Q.length
                · obtain ⟨w', hw', hlw'⟩ := DW.hQ_labs _ (List.getElem_mem hi1)
                  have heq := Option.some.inj (hfq.symm.trans ((T.valid.lab_eq_of_sameVertex (hveq.trans (hchainW ⟨idx, hidx⟩ hi1))).trans hlw'))
                  exact hdisj vq hvq (heq ▸ hw')
                · have hge : DW.Q[idx]'hidx = DW.Q[DW.Q.length - 1]'(by omega) := by congr 1; omega
                  have heq := Option.some.inj (hfq.symm.trans ((T.valid.lab_eq_of_sameVertex (hveq.trans (hge ▸ hlastW))).trans (T.outerSiteFlag_lab DW.hWl)))
                  exact hdisj vq hvq (heq ▸ hW_last_mem)
      intro z ⟨g, hg, hse⟩ hsfs_ctr
      obtain ⟨hg_not_on, hg_to_q0⟩ := hg_sfs g hg
      have hzg : M_both.SameFaceSide Γ_W' z g := by
        rcases (M_both.sameEdge_iff hM_both).mp hse with h | h | h | h
        · rw [h]; exact Relation.EqvGen.refl _
        · rw [h]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
        · rw [h]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hg_not_on⟩))
        · rw [h]
          have h1 : M_both.SameFaceSide Γ_W' (M_both.t0 (M_both.t2 g)) (M_both.t2 g) :=
            Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
          have h2 : M_both.SameFaceSide Γ_W' (M_both.t2 g) g :=
            Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hg_not_on⟩))
          exact sfs_trans h1 h2
      exact hq0_not (sfs_trans (Relation.EqvGen.symm _ _ hg_to_q0) (sfs_trans (Relation.EqvGen.symm _ _ hzg) hsfs_ctr))
    -- Therefore EVERY `SameFaceSide Γ_W'`-walk reaching `centerFlag` is also a `SameFaceSide Γ_Q'`-walk!
    have hlift_ctr : ∀ a b : Fin M_both.F, M_both.SameFaceSide Γ_W' a b →
        M_both.SameFaceSide Γ_W' b (M_W.oldFlag (M.oldFlag T.centerFlag)) →
        M_both.SameFaceSide Γ_Q' a b := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm x y hxy ih =>
        intro hx; exact Relation.EqvGen.symm _ _ (ih (sfs_trans (Relation.EqvGen.symm _ _ hxy) hx))
      | trans x y w hxy hyw ih1 ih2 =>
        intro hw; exact sfs_trans (ih1 (sfs_trans hyw hw)) (ih2 hw)
      | rel x y hxy =>
        intro hy
        rcases hxy with hf | ⟨rfl, hnoW⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl hf)
        · have hx : M_both.SameFaceSide Γ_W' x (M_W.oldFlag (M.oldFlag T.centerFlag)) :=
            sfs_trans (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnoW⟩)) hy
          exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon => hQ'_not_ctr x hon hx⟩)
    -- Pick `w_ctr : Fin M_W.F` (`newFlag0` or `newFlag2`) on the `centerFlag` side of `Γ_W`!
    let w_ctr : Fin M_W.F := if DW.side then M.newFlag2 else M.newFlag0
    have hw_ctr_W : M_W.SameFaceSide Γ_W w_ctr (M.oldFlag T.centerFlag) := by
      have hs := DW.hside_spec; dsimp only [w_ctr]; cases hb : DW.side
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact hs.1
      · simp only [hb, ↓reduceIte] at hs ⊢; exact hs.2
    have hw_ctr_both : M_both.SameFaceSide Γ_W' (M_W.oldFlag w_ctr) (M_W.oldFlag (M.oldFlag T.centerFlag)) :=
      (addEdge_sameFaceSide_old_iff hM_W hq01_orb_W hq01_ne_W Γ_W _ _).mpr hw_ctr_W
    have hw_ctr_Q' : M_both.SameFaceSide Γ_Q' (M_W.oldFlag w_ctr) (M_W.oldFlag (M.oldFlag T.centerFlag)) :=
      hlift_ctr _ _ hw_ctr_both (Relation.EqvGen.refl _)
    -- Map `M_both` down to `Quot (M_Q.SameFaceSide Γ_Q)`!
    -- Crucial fact: `w₀` and `w₁` are in the SAME face of `M_Q` (both are in the same open arc of `S.sites \ {Q.first, Q.last}`)!
    have hsf_w01_Q : M_Q.SameFace (M.oldFlag w₀) (M.oldFlag w₁) := by
      have hsp_w0 := T.outerSiteFlag_split_faces hS_nd DQ.hWf DQ.hWl DQ.hWne W.first DW.hWf
        (fun h => hdisj Q.first (by rcases List.exists_cons_of_ne_nil hQ.1 with ⟨v, vs, hvs⟩; simp [Path.first, hvs])
          (h ▸ by rcases List.exists_cons_of_ne_nil hW.1 with ⟨v, vs, hvs⟩; simp [Path.first, hvs]))
        (fun h => hdisj Q.last (by
          have hp := List.length_pos_of_ne_nil hQ.1
          unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]; exact List.getElem_mem _)
          (h ▸ by rcases List.exists_cons_of_ne_nil hW.1 with ⟨v, vs, hvs⟩; simp [Path.first, hvs]))
      have hW_last_mem : W.last ∈ W.verts := by
        have hp := List.length_pos_of_ne_nil hW.1
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]; exact List.getElem_mem _
      have hsp_w1 := T.outerSiteFlag_split_faces hS_nd DQ.hWf DQ.hWl DQ.hWne W.last DW.hWl
        (fun h => hdisj Q.first (by rcases List.exists_cons_of_ne_nil hQ.1 with ⟨v, vs, hvs⟩; simp [Path.first, hvs])
          (h ▸ hW_last_mem))
        (fun h => hdisj Q.last (by
          have hp := List.length_pos_of_ne_nil hQ.1
          unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]; exact List.getElem_mem _)
          (h ▸ hW_last_mem))
      -- Since `Q.first` and `Q.last` are BOTH on the same arc of `S.sites \ {W.first, W.last}`,
      -- `W.first` and `W.last` are BOTH on the same arc of `S.sites \ {Q.first, Q.last}`!
      have h1 := hQf.2.2.2; have h2 := hQl.2.2.2
      have hsame_arc : (CyclicBetween (S.sites.idxOf Q.first) (S.sites.idxOf Q.last) (S.sites.idxOf W.first) ∧
          CyclicBetween (S.sites.idxOf Q.first) (S.sites.idxOf Q.last) (S.sites.idxOf W.last)) ∨
          (CyclicBetween (S.sites.idxOf Q.last) (S.sites.idxOf Q.first) (S.sites.idxOf W.first) ∧
          CyclicBetween (S.sites.idxOf Q.last) (S.sites.idxOf Q.first) (S.sites.idxOf W.last)) := by
        cases hb : DW.side <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
          unfold CyclicBetween at h1 h2 ⊢ <;> split_ifs at h1 h2 ⊢ <;> omega
      rcases hsame_arc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact (hsp_w0.1 ha).trans (hsp_w1.1 hb).symm
      · exact (hsp_w0.2 ha).trans (hsp_w1.2 hb).symm
    have hSFS_w01_Q : M_Q.SameFaceSide Γ_Q (M.oldFlag w₀) (M.oldFlag w₁) :=
      (Map.sameFace_iff_eqvGen.mp hsf_w01_Q).mono fun _ _ h => Or.inl h
    -- Note: `{w₀, t1 w₀, w₁, t1 w₁}` is completely disjoint from `{q₀, t1 q₀, q₁, t1 q₁}`!
    have hdisj_corners : ∀ u : Fin M.F, (u = w₀ ∨ u = M.t1 w₀ ∨ u = w₁ ∨ u = M.t1 w₁) →
        u ≠ q₀ ∧ u ≠ M.t1 q₀ ∧ u ≠ q₁ ∧ u ≠ M.t1 q₁ := by
      have hlab_t1 : ∀ x : Fin M.F, T.map.lab (M.t1 x) = T.map.lab x :=
        fun x => T.valid.lab_eq_of_sameVertex (M.sameVertex_t1 x).symm
      have hWf_mem : W.first ∈ W.verts := by
        rcases List.exists_cons_of_ne_nil hW.1 with ⟨v, vs, hvs⟩; simp [Path.first, hvs]
      have hWl_mem : W.last ∈ W.verts := by
        have hp := List.length_pos_of_ne_nil hW.1
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]; exact List.getElem_mem _
      have hQf_mem : Q.first ∈ Q.verts := by
        rcases List.exists_cons_of_ne_nil hQ.1 with ⟨v, vs, hvs⟩; simp [Path.first, hvs]
      have hQl_mem : Q.last ∈ Q.verts := by
        have hp := List.length_pos_of_ne_nil hQ.1
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (Nat.sub_lt hp Nat.one_pos)]; exact List.getElem_mem _
      intro u hu
      have huW : ∃ v ∈ W.verts, T.map.lab u = some v := by
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨W.first, hWf_mem, T.outerSiteFlag_lab DW.hWf⟩
        · exact ⟨W.first, hWf_mem, (hlab_t1 w₀).trans (T.outerSiteFlag_lab DW.hWf)⟩
        · exact ⟨W.last, hWl_mem, T.outerSiteFlag_lab DW.hWl⟩
        · exact ⟨W.last, hWl_mem, (hlab_t1 w₁).trans (T.outerSiteFlag_lab DW.hWl)⟩
      rcases huW with ⟨v, hvW, hlv⟩
      refine ⟨fun h => hdisj Q.first hQf_mem ((Option.some.inj ((h ▸ hlv).symm.trans (T.outerSiteFlag_lab DQ.hWf))) ▸ hvW),
        fun h => hdisj Q.first hQf_mem ((Option.some.inj ((h ▸ hlv).symm.trans ((hlab_t1 q₀).trans (T.outerSiteFlag_lab DQ.hWf)))) ▸ hvW),
        fun h => hdisj Q.last hQl_mem ((Option.some.inj ((h ▸ hlv).symm.trans (T.outerSiteFlag_lab DQ.hWl))) ▸ hvW),
        fun h => hdisj Q.last hQl_mem ((Option.some.inj ((h ▸ hlv).symm.trans ((hlab_t1 q₁).trans (T.outerSiteFlag_lab DQ.hWl)))) ▸ hvW)⟩
    letI : Setoid (Fin M_Q.F) := ⟨M_Q.SameFaceSide Γ_Q,
      ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h, fun h1 h2 => sfs_trans h1 h2⟩⟩
    let cls : Fin M_both.F → Quotient ‹Setoid (Fin M_Q.F)› := fun z =>
      if h1 : z.1 < M.F then Quotient.mk _ (M.oldFlag ⟨z.1, h1⟩)
      else if z.1 = M.F ∨ z.1 = M.F + 2 then Quotient.mk _ (M.oldFlag w₀)
      else if z.1 = M.F + 1 ∨ z.1 = M.F + 3 then Quotient.mk _ (M.oldFlag w₁)
      else if z.1 = M_W.F then Quotient.mk _ M.newFlag0
      else if z.1 = M_W.F + 1 then Quotient.mk _ M.newFlag1
      else if z.1 = M_W.F + 2 then Quotient.mk _ M.newFlag2
      else Quotient.mk _ M.newFlag3
    have hMWF : M_W.F = M.F + 4 := rfl
    have hc_old : ∀ u : Fin M.F, cls (M_W.oldFlag (M.oldFlag u)) = Quotient.mk _ (M.oldFlag u) := fun u => by
      simp [cls, Map.oldFlag, u.2]
    have hc_w0 : cls (M_W.oldFlag M.newFlag0) = Quotient.mk _ (M.oldFlag w₀) := by simp [cls, Map.oldFlag, Map.newFlag0]
    have hc_w1 : cls (M_W.oldFlag M.newFlag1) = Quotient.mk _ (M.oldFlag w₁) := by simp [cls, Map.oldFlag, Map.newFlag1]
    have hc_w2 : cls (M_W.oldFlag M.newFlag2) = Quotient.mk _ (M.oldFlag w₀) := by simp [cls, Map.oldFlag, Map.newFlag2]
    have hc_w3 : cls (M_W.oldFlag M.newFlag3) = Quotient.mk _ (M.oldFlag w₁) := by simp [cls, Map.oldFlag, Map.newFlag3]
    have hc_n0 : cls M_W.newFlag0 = Quotient.mk _ M.newFlag0 := by simp [cls, Map.newFlag0, hMWF]
    have hc_n1 : cls M_W.newFlag1 = Quotient.mk _ M.newFlag1 := by dsimp only [cls, Map.newFlag1, hMWF]; split_ifs <;> first | rfl | omega
    have hc_n2 : cls M_W.newFlag2 = Quotient.mk _ M.newFlag2 := by dsimp only [cls, Map.newFlag2, hMWF]; split_ifs <;> first | rfl | omega
    have hc_n3 : cls M_W.newFlag3 = Quotient.mk _ M.newFlag3 := by dsimp only [cls, Map.newFlag3, hMWF]; split_ifs <;> first | rfl | omega
    have hq_w01 : (Quotient.mk _ (M.oldFlag w₀) : Quotient ‹Setoid (Fin M_Q.F)›) =
        Quotient.mk _ (M.oldFlag w₁) := Quotient.sound hSFS_w01_Q
    have hnot_on_Q_old : ∀ u : Fin M.F, ¬ M_both.OnCycle Γ_Q' (M_W.oldFlag (M.oldFlag u)) →
        ¬ M_Q.OnCycle Γ_Q (M.oldFlag u) := by
      intro u hno ⟨c, hc, hse⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact addEdge_not_sameEdge_new_old' q₀ q₁ (z := M.newFlag1) (by change M.F ≤ M.F + 1; omega) u hse
      · rcases List.mem_map.mp hc' with ⟨d, hd, rfl⟩
        have hseM := (addEdge_sameEdge_old_iff' q₀ q₁ d u).mp hse
        have hseB : M_both.SameEdge (M_W.oldFlag (M.oldFlag d)) (M_W.oldFlag (M.oldFlag u)) :=
          (addEdge_sameEdge_old_iff' (M.oldFlag q₀) (M.oldFlag q₁) _ _).mpr ((addEdge_sameEdge_old_iff' w₀ w₁ d u).mpr hseM)
        exact hno ⟨M_W.oldFlag (M.oldFlag d), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d, hd, rfl⟩), hseB⟩
    have hnot_on_Q_new : ∀ z : Fin M_both.F, M_W.F ≤ z.1 → ¬ M_both.OnCycle Γ_Q' z → False := by
      intro z hz hno
      apply hno
      refine ⟨M_W.newFlag1, List.mem_cons_self, ?_⟩
      rcases M_W.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · exact (Nat.not_le.mpr u.2 hz).elim
      · exact ((M_both.sameEdge_t0 M_W.newFlag0).trans (by rw [show M_both.t0 M_W.newFlag0 = M_W.newFlag1 from M_W.extT0_new0])).symm
      · exact M_both.sameEdge_refl _
      · exact (((M_both.sameEdge_t2 M_W.newFlag2).trans (by rw [show M_both.t2 M_W.newFlag2 = M_W.newFlag0 from M_W.extT2_new2])).trans
          ((M_both.sameEdge_t0 M_W.newFlag0).trans (by rw [show M_both.t0 M_W.newFlag0 = M_W.newFlag1 from M_W.extT0_new0]))).symm
      · exact ((M_both.sameEdge_t2 M_W.newFlag3).trans (by rw [show M_both.t2 M_W.newFlag3 = M_W.newFlag1 from M_W.extT2_new3])).symm
    have hinv : ∀ a b : Fin M_both.F,
        (M_both.fStep a b ∨ (b = M_both.t2 a ∧ ¬ M_both.OnCycle Γ_Q' a)) → cls a = cls b := by
      intro a b hab
      rcases hab with (rfl | rfl) | ⟨rfl, hno⟩
      · rcases M_W.cases_add4 a with ⟨x, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M_both.t0 (M_W.oldFlag x) = M_W.oldFlag (M_W.t0 x) from M_W.extT0_old x]
          rcases M.cases_add4 x with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [show M_W.t0 (M.oldFlag u) = M.oldFlag (M.t0 u) from M.extT0_old u, hc_old, hc_old]
            exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (M.extT0_old u).symm)))
          · rw [show M_W.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0, hc_w0, hc_w1]; exact hq_w01
          · rw [show M_W.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1, hc_w1, hc_w0]; exact hq_w01.symm
          · rw [show M_W.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2, hc_w2, hc_w3]; exact hq_w01
          · rw [show M_W.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3, hc_w3, hc_w2]; exact hq_w01.symm
        · rw [show M_both.t0 M_W.newFlag0 = M_W.newFlag1 from M_W.extT0_new0, hc_n0, hc_n1]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inl M.extT0_new0.symm)))
        · rw [show M_both.t0 M_W.newFlag1 = M_W.newFlag0 from M_W.extT0_new1, hc_n1, hc_n0]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inl M.extT0_new1.symm)))
        · rw [show M_both.t0 M_W.newFlag2 = M_W.newFlag3 from M_W.extT0_new2, hc_n2, hc_n3]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inl M.extT0_new2.symm)))
        · rw [show M_both.t0 M_W.newFlag3 = M_W.newFlag2 from M_W.extT0_new3, hc_n3, hc_n2]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inl M.extT0_new3.symm)))
      · rcases M_W.cases_add4 a with ⟨x, rfl⟩ | rfl | rfl | rfl | rfl
        · -- `x : Fin M_W.F`
          have ht1_q0 : M_W.t1 (M.oldFlag q₀) = M.oldFlag (M.t1 q₀) := by
            have hne_w : q₀ ≠ w₀ ∧ q₀ ≠ M.t1 w₀ ∧ q₀ ≠ w₁ ∧ q₀ ≠ M.t1 w₁ :=
              ⟨fun h => (hdisj_corners q₀ (Or.inl h)).1 rfl, fun h => (hdisj_corners q₀ (Or.inr (Or.inl h))).1 rfl,
               fun h => (hdisj_corners q₀ (Or.inr (Or.inr (Or.inl h)))).1 rfl, fun h => (hdisj_corners q₀ (Or.inr (Or.inr (Or.inr h)))).1 rfl⟩
            simp [M_W, Map.addEdge, Map.oldFlag, q₀.2, hne_w.1, hne_w.2.1, hne_w.2.2.1, hne_w.2.2.2]
          have ht1_q1 : M_W.t1 (M.oldFlag q₁) = M.oldFlag (M.t1 q₁) := by
            have hne_w : q₁ ≠ w₀ ∧ q₁ ≠ M.t1 w₀ ∧ q₁ ≠ w₁ ∧ q₁ ≠ M.t1 w₁ :=
              ⟨fun h => (hdisj_corners q₁ (Or.inl h)).2.2.1 rfl, fun h => (hdisj_corners q₁ (Or.inr (Or.inl h))).2.2.1 rfl,
               fun h => (hdisj_corners q₁ (Or.inr (Or.inr (Or.inl h)))).2.2.1 rfl, fun h => (hdisj_corners q₁ (Or.inr (Or.inr (Or.inr h)))).2.2.1 rfl⟩
            simp [M_W, Map.addEdge, Map.oldFlag, q₁.2, hne_w.1, hne_w.2.1, hne_w.2.2.1, hne_w.2.2.2]
          by_cases hx1 : x = M.oldFlag q₀
          · subst hx1
            rw [show M_both.t1 (M_W.oldFlag (M.oldFlag q₀)) = M_W.newFlag0 from by rw [← Map.addEdge_t1_new0 M_W _ _, hM_both.t1_t1],
              hc_old, hc_n0]
            exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (by rw [← Map.addEdge_t1_new0 M q₀ q₁, hM_Q.t1_t1]))))
          · by_cases hx2 : x = M_W.t1 (M.oldFlag q₀)
            · subst hx2
              rw [show M_both.t1 (M_W.oldFlag (M_W.t1 (M.oldFlag q₀))) = M_W.newFlag2 from by rw [← Map.addEdge_t1_new2 M_W _ _, hM_both.t1_t1],
                ht1_q0, hc_old, hc_n2]
              exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (by rw [← Map.addEdge_t1_new2 M q₀ q₁, hM_Q.t1_t1]))))
            · by_cases hx3 : x = M.oldFlag q₁
              · subst hx3
                rw [show M_both.t1 (M_W.oldFlag (M.oldFlag q₁)) = M_W.newFlag3 from by rw [← Map.addEdge_t1_new3 M_W _ _, hM_both.t1_t1],
                  hc_old, hc_n3]
                exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (by rw [← Map.addEdge_t1_new3 M q₀ q₁, hM_Q.t1_t1]))))
              · by_cases hx4 : x = M_W.t1 (M.oldFlag q₁)
                · subst hx4
                  rw [show M_both.t1 (M_W.oldFlag (M_W.t1 (M.oldFlag q₁))) = M_W.newFlag1 from by rw [← Map.addEdge_t1_new1 M_W _ _, hM_both.t1_t1],
                    ht1_q1, hc_old, hc_n1]
                  exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (by rw [← Map.addEdge_t1_new1 M q₀ q₁, hM_Q.t1_t1]))))
                · have ht1_B : M_both.t1 (M_W.oldFlag x) = M_W.oldFlag (M_W.t1 x) := by
                    dsimp only [M_both, Map.addEdge]
                    have hlt : (M_W.oldFlag x).1 < M_W.F := x.2
                    rw [dite_eq_left hlt]
                    have hxe : (⟨(M_W.oldFlag x).1, hlt⟩ : Fin M_W.F) = x := Fin.ext rfl
                    rw [hxe]
                    simp only [hx1, hx2, hx3, hx4, ↓reduceIte]
                  rw [ht1_B]
                  rcases M.cases_add4 x with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
                  · by_cases hu1 : u = w₀
                    · subst hu1
                      rw [show M_W.t1 (M.oldFlag w₀) = M.newFlag0 from by rw [← Map.addEdge_t1_new0 M w₀ w₁, hM_W.t1_t1],
                        hc_old, hc_w0]
                    · by_cases hu2 : u = M.t1 w₀
                      · subst hu2
                        rw [show M_W.t1 (M.oldFlag (M.t1 w₀)) = M.newFlag2 from by rw [← Map.addEdge_t1_new2 M w₀ w₁, hM_W.t1_t1],
                          hc_old, hc_w2]
                        have hneq := hdisj_corners w₀ (Or.inl rfl)
                        have ht1Q : M_Q.t1 (M.oldFlag w₀) = M.oldFlag (M.t1 w₀) := by
                          simp [M_Q, Map.addEdge, Map.oldFlag, w₀.2, hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2]
                        exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1Q.symm))))
                      · by_cases hu3 : u = w₁
                        · subst hu3
                          rw [show M_W.t1 (M.oldFlag w₁) = M.newFlag3 from by rw [← Map.addEdge_t1_new3 M w₀ w₁, hM_W.t1_t1],
                            hc_old, hc_w3]
                        · by_cases hu4 : u = M.t1 w₁
                          · subst hu4
                            rw [show M_W.t1 (M.oldFlag (M.t1 w₁)) = M.newFlag1 from by rw [← Map.addEdge_t1_new1 M w₀ w₁, hM_W.t1_t1],
                              hc_old, hc_w1]
                            have hneq := hdisj_corners w₁ (Or.inr (Or.inr (Or.inl rfl)))
                            have ht1Q : M_Q.t1 (M.oldFlag w₁) = M.oldFlag (M.t1 w₁) := by
                              simp [M_Q, Map.addEdge, Map.oldFlag, w₁.2, hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2]
                            exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1Q.symm))))
                          · have ht1W : M_W.t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
                              simp [M_W, Map.addEdge, Map.oldFlag, u.2, hu1, hu2, hu3, hu4]
                            have hu_nq1 : u ≠ q₀ := fun h => hx1 (congrArg M.oldFlag h)
                            have hu_nq2 : u ≠ M.t1 q₀ := fun h => hx2 (by rw [ht1_q0, h])
                            have hu_nq3 : u ≠ q₁ := fun h => hx3 (congrArg M.oldFlag h)
                            have hu_nq4 : u ≠ M.t1 q₁ := fun h => hx4 (by rw [ht1_q1, h])
                            have ht1Q : M_Q.t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
                              simp [M_Q, Map.addEdge, Map.oldFlag, u.2, hu_nq1, hu_nq2, hu_nq3, hu_nq4]
                            rw [ht1W, hc_old, hc_old]
                            exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1Q.symm)))
                  · rw [Map.addEdge_t1_new0, hc_w0, hc_old]
                  · rw [Map.addEdge_t1_new1, hc_w1, hc_old]
                    have hneq := hdisj_corners w₁ (Or.inr (Or.inr (Or.inl rfl)))
                    have ht1Q : M_Q.t1 (M.oldFlag w₁) = M.oldFlag (M.t1 w₁) := by
                      simp [M_Q, Map.addEdge, Map.oldFlag, w₁.2, hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2]
                    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1Q.symm)))
                  · rw [Map.addEdge_t1_new2, hc_w2, hc_old]
                    have hneq := hdisj_corners w₀ (Or.inl rfl)
                    have ht1Q : M_Q.t1 (M.oldFlag w₀) = M.oldFlag (M.t1 w₀) := by
                      simp [M_Q, Map.addEdge, Map.oldFlag, w₀.2, hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2]
                    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1Q.symm)))
                  · rw [Map.addEdge_t1_new3, hc_w3, hc_old]
        · rw [Map.addEdge_t1_new0, hc_n0, hc_old]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new0 M q₀ q₁).symm)))
        · rw [Map.addEdge_t1_new1, hc_n1]
          have ht1_q1 : M_W.t1 (M.oldFlag q₁) = M.oldFlag (M.t1 q₁) := by
            have hne_w : q₁ ≠ w₀ ∧ q₁ ≠ M.t1 w₀ ∧ q₁ ≠ w₁ ∧ q₁ ≠ M.t1 w₁ :=
              ⟨fun h => (hdisj_corners q₁ (Or.inl h)).2.2.1 rfl, fun h => (hdisj_corners q₁ (Or.inr (Or.inl h))).2.2.1 rfl,
               fun h => (hdisj_corners q₁ (Or.inr (Or.inr (Or.inl h)))).2.2.1 rfl, fun h => (hdisj_corners q₁ (Or.inr (Or.inr (Or.inr h)))).2.2.1 rfl⟩
            simp [M_W, Map.addEdge, Map.oldFlag, q₁.2, hne_w.1, hne_w.2.1, hne_w.2.2.1, hne_w.2.2.2]
          rw [ht1_q1, hc_old]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new1 M q₀ q₁).symm)))
        · rw [Map.addEdge_t1_new2, hc_n2]
          have ht1_q0 : M_W.t1 (M.oldFlag q₀) = M.oldFlag (M.t1 q₀) := by
            have hne_w : q₀ ≠ w₀ ∧ q₀ ≠ M.t1 w₀ ∧ q₀ ≠ w₁ ∧ q₀ ≠ M.t1 w₁ :=
              ⟨fun h => (hdisj_corners q₀ (Or.inl h)).1 rfl, fun h => (hdisj_corners q₀ (Or.inr (Or.inl h))).1 rfl,
               fun h => (hdisj_corners q₀ (Or.inr (Or.inr (Or.inl h)))).1 rfl, fun h => (hdisj_corners q₀ (Or.inr (Or.inr (Or.inr h)))).1 rfl⟩
            simp [M_W, Map.addEdge, Map.oldFlag, q₀.2, hne_w.1, hne_w.2.1, hne_w.2.2.1, hne_w.2.2.2]
          rw [ht1_q0, hc_old]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new2 M q₀ q₁).symm)))
        · rw [Map.addEdge_t1_new3, hc_n3, hc_old]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new3 M q₀ q₁).symm)))
      · rcases M_W.cases_add4 a with ⟨x, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M_both.t2 (M_W.oldFlag x) = M_W.oldFlag (M_W.t2 x) from M_W.extT2_old x]
          rcases M.cases_add4 x with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [show M_W.t2 (M.oldFlag u) = M.oldFlag (M.t2 u) from M.extT2_old u, hc_old, hc_old]
            exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨(M.extT2_old u).symm, hnot_on_Q_old u hno⟩))
          · rw [show M_W.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0, hc_w0, hc_w2]
          · rw [show M_W.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1, hc_w1, hc_w3]
          · rw [show M_W.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2, hc_w2, hc_w0]
          · rw [show M_W.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3, hc_w3, hc_w1]
        · exact (hnot_on_Q_new M_W.newFlag0 (by simp [Map.newFlag0]) hno).elim
        · exact (hnot_on_Q_new M_W.newFlag1 (by simp [Map.newFlag1]) hno).elim
        · exact (hnot_on_Q_new M_W.newFlag2 (by simp [Map.newFlag2]) hno).elim
        · exact (hnot_on_Q_new M_W.newFlag3 (by simp [Map.newFlag3]) hno).elim
    have hcls_eq := eqvGen_cls_eq cls hinv hw_ctr_Q'
    have hcls_wctr : cls (M_W.oldFlag w_ctr) = Quotient.mk _ (M.oldFlag w₀) := by
      dsimp only [w_ctr]; cases DW.side
      · exact hc_w0
      · exact hc_w2
    rw [hcls_wctr, hc_old] at hcls_eq
    have hw0_ctr : M_Q.SameFaceSide Γ_Q (M.oldFlag w₀) (M.oldFlag T.centerFlag) :=
      Quotient.exact hcls_eq
    exact DQ.arc_not_sameFaceSide_center hS_nd DW.hWf hWf_in hw0_ctr
  -- Now `¬ DQ.arc W.first` + `DW.arc Q.first` + `DW.arc Q.last` implies `∀ v, DQ.arc v → DW.arc v`!
  refine ⟨fun v hv => ?_, fun h => h.2.1 rfl⟩
  have h1 := hQf.2.2.2; have h2 := hQl.2.2.2; have h3 := hv.2.2.2
  have hWf_ne_Q : W.first ≠ Q.first ∧ W.first ≠ Q.last :=
    ⟨hQf.2.1.symm, hQl.2.1.symm⟩
  have hcb_W_not : ¬ (if DQ.side then CyclicBetween (S.sites.idxOf Q.first) (S.sites.idxOf Q.last) (S.sites.idxOf W.first)
      else CyclicBetween (S.sites.idxOf Q.last) (S.sites.idxOf Q.first) (S.sites.idxOf W.first)) :=
    fun h => hWf_not_DQ ⟨DW.hWf, hWf_ne_Q.1, hWf_ne_Q.2, h⟩
  have hv_ne_Wf : v ≠ W.first := fun h => hWf_not_DQ (h ▸ hv)
  have hiu_ne_iw : S.sites.idxOf W.first ≠ S.sites.idxOf W.last := fun heq => by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr DW.hWf)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr DW.hWl)
    exact DW.hWne (by rw [← h1, ← h2]; congr 1)
  have hv_ne_Wl : v ≠ W.last := by
    intro heq
    have hcb_Wl := heq ▸ h3
    cases hdw : DW.side <;> cases hdq : DQ.side <;>
      simp only [hdw, hdq, Bool.false_eq_true, ↓reduceIte] at h1 h2 hcb_W_not hcb_Wl <;>
      unfold CyclicBetween at h1 h2 hcb_W_not hcb_Wl <;> split_ifs at h1 h2 hcb_W_not hcb_Wl <;> omega
  refine ⟨hv.1, hv_ne_Wf, hv_ne_Wl, ?_⟩
  cases hdw : DW.side <;> cases hdq : DQ.side <;>
    simp only [hdw, hdq, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 hcb_W_not ⊢ <;>
    unfold CyclicBetween at h1 h2 h3 hcb_W_not ⊢ <;> split_ifs at h1 h2 h3 hcb_W_not ⊢ <;> omega

/-! ## 3. `[KTW, Lemma 4.4]` and hook-switch empty-arc theorem -/

public section

/-- **`[KTW, Lemma 4.4]`** (`arXiv:2010.12397v2`, p. 22): in a cylindrical rendition of a society,
no member of a proper crooked transaction avoids the center cell `R.center` (every member contains
at least one edge in `(R.cells[R.center]'hCyl.1).edges`). -/
theorem ktw_lemma_4_4 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites) :
    ∀ P ∈ Q.paths, ∃ e ∈ P.edges, e ∈ (R.cells[R.center]'hCyl.1).edges := by
  classical
  by_contra hex; push Not at hex
  -- Minimize `(S.sites.filter fun v => D.arc v ∧ v ∈ Q.ends).length` over all `P ∈ Q.paths` avoiding `R.center`!
  have hQ_pair := hQ.isCrookedPairing hC
  have hP_valid : ∀ P ∈ Q.paths, P.first ∈ S.sites ∧ P.last ∈ S.sites ∧ P.first ≠ P.last := by
    intro P hP
    have hmem : (P.first, P.last) ∈ Q.paths.map fun X => (X.first, X.last) :=
      List.mem_map.mpr ⟨P, hP, rfl⟩
    refine ⟨hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, hmem, Or.inl rfl⟩),
      hQ_pair.1.mem_sites (mem_pairEnds_iff.mpr ⟨_, hmem, Or.inr rfl⟩),
      hQ_pair.1.fst_ne_snd hmem⟩
  let P_pred (k : ℕ) : Prop := ∃ (idx : Fin Q.paths.length),
    (∀ e ∈ Q.paths[idx].edges, e ∉ (R.cells[R.center]'hCyl.1).edges) ∧
    ∃ D : T.NonCenterSep Q.paths[idx],
      (S.sites.filter fun v => decide (D.arc v ∧ v ∈ Q.ends)).length = k
  have hex_k : ∃ k, P_pred k := by
    rcases hex with ⟨P, hP, hav⟩
    rcases List.mem_iff_getElem.mp hP with ⟨i, hi, rfl⟩
    have hv := hP_valid _ hP
    obtain ⟨D⟩ := T.exists_nonCenterSep hR hCyl (hQ.1 _ hP).1 hv.1 hv.2.1 hv.2.2 hav
    exact ⟨_, ⟨i, hi⟩, hav, D, rfl⟩
  let k_min := Nat.find hex_k
  obtain ⟨idx, hav, D, hcard⟩ := Nat.find_spec hex_k
  let P := Q.paths[idx]
  -- Since `Q` is crooked, `P.first` and `P.last` are NOT consecutive in `Q.ends`, so `D.arc` contains some `u ∈ Q.ends`!
  have hnot_cons : ¬ ConsecutiveIn S.sites Q.ends P.first P.last := hC P (List.getElem_mem idx.2)
  have hu_ex : ∃ u ∈ Q.ends, D.arc u := by
    by_contra hno; push Not at hno
    apply hnot_cons
    unfold ConsecutiveIn
    cases hb : D.side
    · right
      intro z hz hcb
      have hz_s : z ∈ S.sites := hQ_pair.1.mem_sites (Transaction.pairEnds_eq_ends Q ▸ hz)
      have hz_ne1 : z ≠ P.first := fun h => by subst h; unfold CyclicBetween at hcb; split_ifs at hcb <;> omega
      have hz_ne2 : z ≠ P.last := fun h => by subst h; unfold CyclicBetween at hcb; split_ifs at hcb <;> omega
      exact hno z hz ⟨hz_s, hz_ne1, hz_ne2, by simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hcb⟩
    · left
      intro z hz hcb
      have hz_s : z ∈ S.sites := hQ_pair.1.mem_sites (Transaction.pairEnds_eq_ends Q ▸ hz)
      have hz_ne1 : z ≠ P.first := fun h => by subst h; unfold CyclicBetween at hcb; split_ifs at hcb <;> omega
      have hz_ne2 : z ≠ P.last := fun h => by subst h; unfold CyclicBetween at hcb; split_ifs at hcb <;> omega
      exact hno z hz ⟨hz_s, hz_ne1, hz_ne2, by simp only [hb, ↓reduceIte]; exact hcb⟩
  obtain ⟨u, hu_ends, hu_arc⟩ := hu_ex
  -- Find the path `Q.paths[idx']` having `u` as an endpoint (`idx' ≠ idx`)!
  rw [Transaction.ends, List.mem_flatMap] at hu_ends
  rcases hu_ends with ⟨P', hP'_mem, hu_P'⟩
  rcases List.mem_iff_getElem.mp hP'_mem with ⟨j, hj, rfl⟩
  let idx' : Fin Q.paths.length := ⟨j, hj⟩
  have hne_idx : idx' ≠ idx := by
    intro heq; subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_P'
    rcases hu_P' with rfl | rfl
    · exact hu_arc.2.1 rfl
    · exact hu_arc.2.2.1 rfl
  have hdisj : ∀ v ∈ Q.paths[idx'].verts, v ∉ P.verts := fun v hv1 hv2 =>
    hQ.2.1 idx' idx hne_idx v hv1 hv2
  -- Orient `Q.paths[idx']` so it starts at `u`!
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_P'
  have hav' : ∀ e ∈ Q.paths[idx'].edges, e ∉ (R.cells[R.center]'hCyl.1).edges := by
    rcases hu_P' with hu_eq | hu_eq
    · exact (D.disjoint_path_separates hS.2.1 hR hCyl (hQ.1 _ (List.getElem_mem idx.2)).1
        (hQ.1 _ (List.getElem_mem idx'.2)).1 hdisj (hu_eq ▸ hu_arc)).2.1
    · have hrev_p := Path.reverse_isPathIn (hQ.1 _ (List.getElem_mem idx'.2)).1
      have hrev_f : Q.paths[idx'].reverse.first = u := (Path.reverse_first (hQ.1 _ (List.getElem_mem idx'.2)).1.1).trans hu_eq.symm
      have hrev_d : ∀ v ∈ Q.paths[idx'].reverse.verts, v ∉ P.verts := fun v hv => hdisj v (List.mem_reverse.mp hv)
      have hsep := (D.disjoint_path_separates hS.2.1 hR hCyl (hQ.1 _ (List.getElem_mem idx.2)).1
        hrev_p hrev_d (hrev_f ▸ hu_arc)).2.1
      intro e he; exact hsep e (List.mem_reverse.mpr he)
  have hP'_f_arc : D.arc Q.paths[idx'].first := by
    rcases hu_P' with hu_eq | hu_eq
    · exact hu_eq ▸ hu_arc
    · have hrev_p := Path.reverse_isPathIn (hQ.1 _ (List.getElem_mem idx'.2)).1
      have hrev_f : Q.paths[idx'].reverse.first = u := (Path.reverse_first (hQ.1 _ (List.getElem_mem idx'.2)).1.1).trans hu_eq.symm
      have hrev_l : Q.paths[idx'].reverse.last = Q.paths[idx'].first := Path.reverse_last (hQ.1 _ (List.getElem_mem idx'.2)).1.1
      have hrev_d : ∀ v ∈ Q.paths[idx'].reverse.verts, v ∉ P.verts := fun v hv => hdisj v (List.mem_reverse.mp hv)
      have hv' := hP_valid _ (List.getElem_mem idx'.2)
      exact hrev_l ▸ (D.disjoint_path_separates hS.2.1 hR hCyl (hQ.1 _ (List.getElem_mem idx.2)).1
        hrev_p hrev_d (hrev_f ▸ hu_arc)).2.2 (hrev_l.symm ▸ hv'.1)
  have hv' := hP_valid _ (List.getElem_mem idx'.2)
  obtain ⟨D'⟩ := T.exists_nonCenterSep hR hCyl (hQ.1 _ (List.getElem_mem idx'.2)).1 hv'.1 hv'.2.1 hv'.2.2 hav'
  obtain ⟨hsub_arc, hnot_f⟩ := D.arc_ssubset hS.2.1 hR hCyl (hQ.1 _ (List.getElem_mem idx.2)).1
    (hQ.1 _ (List.getElem_mem idx'.2)).1 D' hdisj hP'_f_arc
  -- Strictly fewer elements of `Q.ends` in `D'.arc`!
  let L1 := S.sites.filter fun v => decide (D.arc v ∧ v ∈ Q.ends)
  let L2 := S.sites.filter fun v => decide (D'.arc v ∧ v ∈ Q.ends)
  have hsub_fin : L2.toFinset ⊂ L1.toFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun v hv => ?_, fun heq => ?_⟩
    · rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv ⊢
      exact ⟨hv.1, hsub_arc v hv.2.1, hv.2.2⟩
    · have hf_ends : Q.paths[idx'].first ∈ Q.ends :=
        List.mem_flatMap.mpr ⟨Q.paths[idx'], List.getElem_mem idx'.2, List.mem_cons_self⟩
      have hf1 : Q.paths[idx'].first ∈ L1.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hv'.1, decide_eq_true ⟨hP'_f_arc, hf_ends⟩⟩)
      rw [← heq, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hf1
      exact hnot_f hf1.2.1
  have hlt_len : L2.length < L1.length := by
    have hnd1 : L1.Nodup := hS.2.1.filter _
    have hnd2 : L2.Nodup := hS.2.1.filter _
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    exact Finset.card_lt_card hsub_fin
  exact Nat.find_min hex_k (hcard ▸ hlt_len) ⟨idx', hav', D', rfl⟩

/-- **Hook-switch empty-arc theorem**: given a proper crooked transaction `Q`, a path `W` avoiding
`R.center`'s edges from `W.first = Q.paths[idx].first` (or `.last`) to `W.last ∈ S.sites \ Q.ends`
that is disjoint from every `Q.paths[j]` (`j ≠ idx`) and meets `Q.paths[idx]` ONLY in a prefix
(or suffix) whose edges avoid `R.center`, one of the two open cyclic arcs of `S.sites` between
`W.first` and `W.last` contains NO element of `Q.ends`. -/
theorem nonCenter_hook_arc_empty {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {Q : Transaction} (hQ : Q.IsTransaction S) (hC : Q.IsCrooked S.sites)
    (idx : Fin Q.paths.length) (fromFirst : Bool)
    {W : Path} (hW : W.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hWf : W.first = if fromFirst then Q.paths[idx].first else Q.paths[idx].last)
    (hWl : W.last ∈ S.sites) (hWl_not : W.last ∉ Q.ends)
    (hWav : ∀ e ∈ W.edges, e ∉ (R.cells[R.center]'hCyl.1).edges)
    (hW_other : ∀ j : Fin Q.paths.length, j ≠ idx → ∀ v ∈ Q.paths[j].verts, v ∉ W.verts)
    (q : ℕ) (hq : q < Q.paths[idx].verts.length)
    (hW_self : if fromFirst then
        (∀ k (hk : k < Q.paths[idx].verts.length), Q.paths[idx].verts[k]'hk ∈ W.verts → k ≤ q) ∧
        (∀ m (hm : m < q), Q.paths[idx].edges[m]'(by have := (hQ.1 _ (List.getElem_mem idx.2)).1.2.2.1; have hq' := hq; simp only [Fin.getElem_fin] at hq' ⊢; omega) ∉ (R.cells[R.center]'hCyl.1).edges)
      else
        (∀ k (hk : k < Q.paths[idx].verts.length), Q.paths[idx].verts[k]'hk ∈ W.verts → q ≤ k) ∧
        (∀ m (hm : q ≤ m) (hml : m < Q.paths[idx].edges.length), Q.paths[idx].edges[m]'hml ∉ (R.cells[R.center]'hCyl.1).edges)) :
    ∃ b : Bool, ∀ z ∈ Q.ends,
      ¬ (if b then CyclicBetween (S.sites.idxOf W.first) (S.sites.idxOf W.last) (S.sites.idxOf z)
         else CyclicBetween (S.sites.idxOf W.last) (S.sites.idxOf W.first) (S.sites.idxOf z)) := by
  classical
  have hQ_pair := hQ.isCrookedPairing hC
  have hWf_ends : W.first ∈ Q.ends := by
    rw [hWf]; refine List.mem_flatMap.mpr ⟨Q.paths[idx], List.getElem_mem idx.2, ?_⟩
    cases fromFirst <;> simp
  have hWf_site : W.first ∈ S.sites := hQ_pair.1.mem_sites (Transaction.pairEnds_eq_ends Q ▸ hWf_ends)
  have hWne : W.first ≠ W.last := fun h => hWl_not (h ▸ hWf_ends)
  obtain ⟨D⟩ := T.exists_nonCenterSep hR hCyl hW hWf_site hWl hWne hWav
  refine ⟨D.side, fun z hz hcb => ?_⟩
  have hz_site : z ∈ S.sites := hQ_pair.1.mem_sites (Transaction.pairEnds_eq_ends Q ▸ hz)
  have hz_ne_l : z ≠ W.last := fun h => hWl_not (h ▸ hz)
  have hz_ne_f : z ≠ W.first := fun h => by
    subst h; cases hb : D.side <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcb <;>
      unfold CyclicBetween at hcb <;> split_ifs at hcb <;> omega
  have hz_arc : D.arc z := ⟨hz_site, hz_ne_f, hz_ne_l, hcb⟩
  rw [Transaction.ends, List.mem_flatMap] at hz
  rcases hz with ⟨P', hP'_mem, hz_P'⟩
  rcases List.mem_iff_getElem.mp hP'_mem with ⟨j, hj, rfl⟩
  by_cases hjeq : j = idx.1
  · -- `z` is the OTHER endpoint of `Q.paths[idx]`!
    have hPj : Q.paths[j]'hj = Q.paths[idx] := by congr 1
    rw [hPj] at hz_P'
    obtain ⟨ec, hec_mem, hec_ctr⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem idx.2)
    rcases List.mem_iff_getElem.mp hec_mem with ⟨ec_i, hec_i, rfl⟩
    have hec_i' : ec_i < Q.paths[idx].edges.length := hec_i
    have hP_in : Q.paths[idx].IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      (hQ.1 _ (List.getElem_mem idx.2)).1
    have hEL := hP_in.2.2.1
    obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 (R.cells[R.center]'hCyl.1) (List.getElem_mem hCyl.1) _ hec_ctr
    have hJ := (hP_in.2.2.2.2 ⟨ec_i, hec_i'⟩).2.2
    dsimp only at hJ
    rw [List.getD_eq_getElem _ _ (by omega : ec_i < Q.paths[idx].verts.length),
        List.getD_eq_getElem _ _ (by omega : ec_i + 1 < Q.paths[idx].verts.length)] at hJ
    have hve1 : Q.paths[idx].verts[ec_i]'(by omega) ∈ (R.cells[R.center]'hCyl.1).verts := by
      rcases hJ with ⟨ha, _⟩ | ⟨_, hb⟩; exact ha ▸ h1; exact hb ▸ h2
    have hve2 : Q.paths[idx].verts[ec_i + 1]'(by omega) ∈ (R.cells[R.center]'hCyl.1).verts := by
      rcases hJ with ⟨_, hb⟩ | ⟨ha, _⟩; exact hb ▸ h2; exact ha ▸ h1
    cases hb_f : fromFirst
    · -- `W.first = Q.paths[idx].last`, so `z = Q.paths[idx].first`, and `ec_i < q`!
      simp only [hb_f, Bool.false_eq_true, ↓reduceIte] at hWf hW_self
      have hz_eq : z = Q.paths[idx].first := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_P'
        rcases hz_P' with h | h; · exact h
        · exact (hz_ne_f (h.trans hWf.symm)).elim
      have hec_lt : ec_i < q := by
        by_contra hge; exact hW_self.2 ec_i (by omega) hec_i' hec_ctr
      let suf := Q.paths[idx].subpath 0 ec_i
      have hsuf_p := Path.subpath_isPathIn hP_in (Nat.zero_le ec_i) (by omega)
      have hsuf_f : suf.first = z := by
        dsimp only [suf]
        rw [Path.subpath_first (Nat.zero_le ec_i) (by omega), hz_eq]
        unfold Path.first
        rw [List.headD_eq_head?, List.head?_eq_getElem?,
            List.getElem?_eq_getElem (by omega : 0 < Q.paths[idx].verts.length)]
        rfl
      have hsuf_disj : ∀ v ∈ suf.verts, v ∉ W.verts := by
        intro v hv hvW
        rcases (Path.mem_subpath_verts_iff (Nat.zero_le ec_i) (by omega) v).mp hv with ⟨k, _, hk2, hkl, rfl⟩
        have := hW_self.1 k hkl hvW; omega
      have hno_ctr := (D.disjoint_path_separates hS.2.1 hR hCyl hW hsuf_p hsuf_disj (hsuf_f ▸ hz_arc)).1
      exact hno_ctr (Q.paths[idx].verts[ec_i]'(by omega))
        ((Path.mem_subpath_verts_iff (Nat.zero_le ec_i) (by omega) _).mpr ⟨ec_i, Nat.zero_le _, le_refl _, by omega, rfl⟩) hve1
    · -- `W.first = Q.paths[idx].first`, so `z = Q.paths[idx].last`, and `q ≤ ec_i`, so `q < ec_i + 1`!
      simp only [hb_f, ↓reduceIte] at hWf hW_self
      have hz_eq : z = Q.paths[idx].last := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_P'
        rcases hz_P' with h | h; · exact (hz_ne_f (h.trans hWf.symm)).elim
        · exact h
      have hec_ge : q ≤ ec_i := by
        by_contra hlt; exact hW_self.2 ec_i (by omega) hec_ctr
      let suf := (Q.paths[idx].subpath (ec_i + 1) (Q.paths[idx].verts.length - 1)).reverse
      have hsuf0_p := Path.subpath_isPathIn hP_in (show ec_i + 1 ≤ Q.paths[idx].verts.length - 1 by omega) (by omega)
      have hsuf_p := Path.reverse_isPathIn hsuf0_p
      have hsuf_f : suf.first = z := by
        dsimp only [suf]
        rw [Path.reverse_first hsuf0_p.1, Path.subpath_last (by omega) (by omega), hz_eq]
        unfold Path.last
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by omega : Q.paths[idx].verts.length - 1 < Q.paths[idx].verts.length)]
        rfl
      have hsuf_disj : ∀ v ∈ suf.verts, v ∉ W.verts := by
        intro v hv hvW
        rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp (List.mem_reverse.mp hv) with ⟨k, hk1, _, hkl, rfl⟩
        have := hW_self.1 k hkl hvW; omega
      have hno_ctr := (D.disjoint_path_separates hS.2.1 hR hCyl hW hsuf_p hsuf_disj (hsuf_f ▸ hz_arc)).1
      exact hno_ctr (Q.paths[idx].verts[ec_i + 1]'(by omega))
        (List.mem_reverse.mpr ((Path.mem_subpath_verts_iff (by omega) (by omega) _).mpr
          ⟨ec_i + 1, le_refl _, by omega, by omega, rfl⟩)) hve2
  · -- `j ≠ idx.1`: `Q.paths[j]` is completely disjoint from `W`, contradicting `ktw_lemma_4_4`!
    let j' : Fin Q.paths.length := ⟨j, hj⟩
    have hj'_ne : j' ≠ idx := fun h => hjeq (congrArg Fin.val h)
    obtain ⟨ec, hec_mem, hec_ctr⟩ := T.ktw_lemma_4_4 hS hR hCyl hQ hC _ (List.getElem_mem j'.2)
    have hdisj := hW_other j' hj'_ne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_P'
    rcases hz_P' with h | h
    · exact (D.disjoint_path_separates hS.2.1 hR hCyl hW (hQ.1 _ (List.getElem_mem j'.2)).1
        hdisj (h ▸ hz_arc)).2.1 ec hec_mem hec_ctr
    · have hrev_p := Path.reverse_isPathIn (hQ.1 _ (List.getElem_mem j'.2)).1
      have hrev_f : Q.paths[j'].reverse.first = z := (Path.reverse_first (hQ.1 _ (List.getElem_mem j'.2)).1.1).trans h.symm
      exact (D.disjoint_path_separates hS.2.1 hR hCyl hW hrev_p
        (fun v hv => hdisj v (List.mem_reverse.mp hv)) (hrev_f ▸ hz_arc)).2.1
        ec (List.mem_reverse.mpr hec_mem) hec_ctr

end

end TracedMap

/-! ## 4. Endpoint replacement across an empty arc preserves `IsCrookedPairing` -/

public section

/-- Replacing one endpoint `x` of `pairs[idx]` by a new society vertex `w ∈ Ω \ pairEnds pairs`,
when one of the two open cyclic arcs of `Ω` between `x` and `w` contains no element of
`pairEnds pairs`, preserves `IsCrookedPairing Ω`. -/
theorem isCrookedPairing_replace_across_empty_arc {Ω : List ℕ} (hΩ : Ω.Nodup)
    {pairs : List (ℕ × ℕ)} (hcp : IsCrookedPairing Ω pairs)
    (idx : Fin pairs.length) (replaceFst : Bool) {w : ℕ}
    (hw : w ∈ Ω) (hw_not : w ∉ pairEnds pairs)
    (b : Bool)
    (hempty : let x := if replaceFst then pairs[idx].1 else pairs[idx].2
      ∀ z ∈ pairEnds pairs,
        ¬ (if b then CyclicBetween (Ω.idxOf x) (Ω.idxOf w) (Ω.idxOf z)
           else CyclicBetween (Ω.idxOf w) (Ω.idxOf x) (Ω.idxOf z))) :
    let p' := if replaceFst then (w, pairs[idx].2) else (pairs[idx].1, w)
    IsCrookedPairing Ω (pairs.set idx.1 p') := by
  classical
  intro p'
  set x := if replaceFst then pairs[idx].1 else pairs[idx].2
  have hempty' : ∀ z ∈ pairEnds pairs,
      ¬ (if b then CyclicBetween (Ω.idxOf x) (Ω.idxOf w) (Ω.idxOf z)
         else CyclicBetween (Ω.idxOf w) (Ω.idxOf x) (Ω.idxOf z)) := hempty
  have hx_mem : x ∈ pairEnds pairs := by
    refine mem_pairEnds_iff.mpr ⟨pairs[idx], List.getElem_mem idx.2, ?_⟩
    dsimp only [x]; cases replaceFst <;> simp
  have hxΩ : x ∈ Ω := hcp.1.mem_sites hx_mem
  have hxw : x ≠ w := fun h => hw_not (h ▸ hx_mem)
  -- Helper: `CyclicBetween` among `pairEnds pairs` is unchanged when replacing `x` by `w`!
  have hcb_swap_z : ∀ {u v : ℕ}, u ∈ pairEnds pairs → v ∈ pairEnds pairs → u ≠ x → v ≠ x →
      (CyclicBetween (Ω.idxOf u) (Ω.idxOf v) (Ω.idxOf x) ↔
       CyclicBetween (Ω.idxOf u) (Ω.idxOf v) (Ω.idxOf w)) := by
    intro u v hu hv hux hvx
    have huΩ := hcp.1.mem_sites hu; have hvΩ := hcp.1.mem_sites hv
    have hnu := hempty' u hu; have hnv := hempty' v hv
    have hinj : ∀ {a b' : ℕ}, a ∈ Ω → b' ∈ Ω → Ω.idxOf a = Ω.idxOf b' → a = b' := fun ha hb' h => by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb')
      rw [← h1, ← h2]; congr 1
    have hix_w : Ω.idxOf x ≠ Ω.idxOf w := fun h => hxw (hinj hxΩ hw h)
    have hiu_x : Ω.idxOf u ≠ Ω.idxOf x := fun h => hux (hinj huΩ hxΩ h)
    have hiv_x : Ω.idxOf v ≠ Ω.idxOf x := fun h => hvx (hinj hvΩ hxΩ h)
    have hiu_w : Ω.idxOf u ≠ Ω.idxOf w := fun h => hw_not (hinj huΩ hw h ▸ hu)
    have hiv_w : Ω.idxOf v ≠ Ω.idxOf w := fun h => hw_not (hinj hvΩ hw h ▸ hv)
    cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnu hnv <;>
      unfold CyclicBetween at hnu hnv ⊢ <;> split_ifs at hnu hnv ⊢ <;> omega
  have hcb_swap_l : ∀ {v z : ℕ}, v ∈ pairEnds pairs → z ∈ pairEnds pairs → v ≠ x → z ≠ x →
      (CyclicBetween (Ω.idxOf x) (Ω.idxOf v) (Ω.idxOf z) ↔
       CyclicBetween (Ω.idxOf w) (Ω.idxOf v) (Ω.idxOf z)) := by
    intro v z hv hz hvx hzx
    have hvΩ := hcp.1.mem_sites hv; have hzΩ := hcp.1.mem_sites hz
    have hnv := hempty' v hv; have hnz := hempty' z hz
    have hinj : ∀ {a b' : ℕ}, a ∈ Ω → b' ∈ Ω → Ω.idxOf a = Ω.idxOf b' → a = b' := fun ha hb' h => by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb')
      rw [← h1, ← h2]; congr 1
    have hix_w : Ω.idxOf x ≠ Ω.idxOf w := fun h => hxw (hinj hxΩ hw h)
    have hiv_x : Ω.idxOf v ≠ Ω.idxOf x := fun h => hvx (hinj hvΩ hxΩ h)
    have hiz_x : Ω.idxOf z ≠ Ω.idxOf x := fun h => hzx (hinj hzΩ hxΩ h)
    have hiv_w : Ω.idxOf v ≠ Ω.idxOf w := fun h => hw_not (hinj hvΩ hw h ▸ hv)
    have hiz_w : Ω.idxOf z ≠ Ω.idxOf w := fun h => hw_not (hinj hzΩ hw h ▸ hz)
    cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnv hnz <;>
      unfold CyclicBetween at hnv hnz ⊢ <;> split_ifs at hnv hnz ⊢ <;> omega
  have hcb_swap_r : ∀ {u z : ℕ}, u ∈ pairEnds pairs → z ∈ pairEnds pairs → u ≠ x → z ≠ x →
      (CyclicBetween (Ω.idxOf u) (Ω.idxOf x) (Ω.idxOf z) ↔
       CyclicBetween (Ω.idxOf u) (Ω.idxOf w) (Ω.idxOf z)) := by
    intro u z hu hz hux hzx
    have huΩ := hcp.1.mem_sites hu; have hzΩ := hcp.1.mem_sites hz
    have hnu := hempty' u hu; have hnz := hempty' z hz
    have hinj : ∀ {a b' : ℕ}, a ∈ Ω → b' ∈ Ω → Ω.idxOf a = Ω.idxOf b' → a = b' := fun ha hb' h => by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb')
      rw [← h1, ← h2]; congr 1
    have hix_w : Ω.idxOf x ≠ Ω.idxOf w := fun h => hxw (hinj hxΩ hw h)
    have hiu_x : Ω.idxOf u ≠ Ω.idxOf x := fun h => hux (hinj huΩ hxΩ h)
    have hiz_x : Ω.idxOf z ≠ Ω.idxOf x := fun h => hzx (hinj hzΩ hxΩ h)
    have hiu_w : Ω.idxOf u ≠ Ω.idxOf w := fun h => hw_not (hinj huΩ hw h ▸ hu)
    have hiz_w : Ω.idxOf z ≠ Ω.idxOf w := fun h => hw_not (hinj hzΩ hw h ▸ hz)
    cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnu hnz <;>
      unfold CyclicBetween at hnu hnz ⊢ <;> split_ifs at hnu hnz ⊢ <;> omega
  -- Describe `pairEnds (pairs.set idx.1 p')` cleanly!
  let pairs' := pairs.set idx.1 p'
  have hpe_iff : ∀ v, v ∈ pairEnds pairs' ↔ (v ∈ pairEnds pairs ∧ v ≠ x) ∨ v = w := by
    intro v; constructor
    · intro hv
      rcases mem_pairEnds_iff.mp hv with ⟨q, hq, hqv⟩
      rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
      have hj' : j < pairs.length := by simpa [pairs'] using hj
      by_cases hji : j = idx.1
      · subst hji
        have hget : pairs'[idx.1]'hj = p' := List.getElem_set_self hj
        rw [hget] at hqv
        dsimp only [p', x] at hqv ⊢
        cases hrf : replaceFst <;> simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hqv ⊢
        · rcases hqv with rfl | rfl
          · left; exact ⟨mem_pairEnds_iff.mpr ⟨pairs[idx], List.getElem_mem idx.2, Or.inl rfl⟩,
              hcp.1.fst_ne_snd (List.getElem_mem idx.2)⟩
          · exact Or.inr rfl
        · rcases hqv with rfl | rfl
          · exact Or.inr rfl
          · left; exact ⟨mem_pairEnds_iff.mpr ⟨pairs[idx], List.getElem_mem idx.2, Or.inr rfl⟩,
              (hcp.1.fst_ne_snd (List.getElem_mem idx.2)).symm⟩
      · have hget : pairs'[j]'hj = pairs[j]'hj' := List.getElem_set_ne (Ne.symm hji) hj
        rw [hget] at hqv
        left
        refine ⟨mem_pairEnds_iff.mpr ⟨pairs[j]'hj', List.getElem_mem hj', hqv⟩, fun hEq => ?_⟩
        -- `pairs[j]` and `pairs[idx]` cannot share `x` since `(pairEnds pairs).Nodup`!
        have hnd_pe := hcp.1.1
        rw [pairEnds, List.nodup_flatMap] at hnd_pe
        have hdisj_j := List.pairwise_iff_getElem.mp hnd_pe.2
        have hmem_i : x ∈ [pairs[idx].1, pairs[idx].2] := by dsimp only [x]; cases replaceFst <;> simp
        have hmem_j : x ∈ [(pairs[j]'hj').1, (pairs[j]'hj').2] := by
          rcases hqv with h1 | h2
          · simp [← hEq, h1]
          · simp [← hEq, h2]
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact hdisj_j j idx.1 hj' idx.2 hlt hmem_j hmem_i
        · exact hdisj_j idx.1 j idx.2 hj' hgt hmem_i hmem_j
    · rintro (⟨hv, hne⟩ | rfl)
      · rcases mem_pairEnds_iff.mp hv with ⟨q, hq, hqv⟩
        rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
        by_cases hji : j = idx.1
        · subst hji
          have hmem : p' ∈ pairs' := by
            have hget : pairs'[idx.1]'(by simp [pairs', idx.2]) = p' := List.getElem_set_self _
            exact hget ▸ List.getElem_mem _
          refine mem_pairEnds_iff.mpr ⟨p', hmem, ?_⟩
          dsimp only [p', x] at hne ⊢
          cases hrf : replaceFst <;> simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          · rcases hqv with rfl | rfl; exact Or.inl rfl; exact (hne rfl).elim
          · rcases hqv with rfl | rfl; exact (hne rfl).elim; exact Or.inr rfl
        · have hget : pairs'[j]'(by simp [pairs', hj]) = pairs[j]'hj := List.getElem_set_ne (Ne.symm hji) _
          exact mem_pairEnds_iff.mpr ⟨pairs[j]'hj, hget ▸ List.getElem_mem _, hqv⟩
      · have hget : pairs'[idx.1]'(by simp [pairs', idx.2]) = p' := List.getElem_set_self _
        refine mem_pairEnds_iff.mpr ⟨p', hget ▸ List.getElem_mem _, ?_⟩
        dsimp only [p']; cases replaceFst <;> simp
  have hnd' : (pairEnds pairs').Nodup := by
    have hnd_pe := hcp.1.1
    rw [pairEnds, List.nodup_flatMap] at hnd_pe ⊢
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
      have hj' : j < pairs.length := by simpa [pairs'] using hj
      by_cases hji : j = idx.1
      · subst hji; rw [List.getElem_set_self hj]
        dsimp only [p']; cases replaceFst <;> simp only [Bool.false_eq_true, ↓reduceIte,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true]
        · intro h; exact hw_not (h ▸ mem_pairEnds_iff.mpr ⟨pairs[idx], List.getElem_mem idx.2, Or.inl rfl⟩)
        · intro h; exact hw_not (h.symm ▸ mem_pairEnds_iff.mpr ⟨pairs[idx], List.getElem_mem idx.2, Or.inr rfl⟩)
      · rw [List.getElem_set_ne (Ne.symm hji) hj]; exact hnd_pe.1 _ (List.getElem_mem hj')
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij v hvi hvj
      have hi' : i < pairs.length := by simpa [pairs'] using hi
      have hj' : j < pairs.length := by simpa [pairs'] using hj
      have hdisj_orig := List.pairwise_iff_getElem.mp hnd_pe.2 i j hi' hj' hij
      by_cases hii : i = idx.1
      · subst hii
        have hji : j ≠ idx.1 := by omega
        rw [List.getElem_set_self hi] at hvi
        rw [List.getElem_set_ne (Ne.symm hji) hj] at hvj
        have hv_other : v ∈ pairEnds pairs := mem_pairEnds_iff.mpr ⟨pairs[j]'hj', List.getElem_mem hj', by simpa using hvj⟩
        dsimp only [p'] at hvi; cases replaceFst <;> simp only [Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hvi
        · rcases hvi with rfl | rfl
          · exact hdisj_orig (by simp) hvj
          · exact hw_not hv_other
        · rcases hvi with rfl | rfl
          · exact hw_not hv_other
          · exact hdisj_orig (by simp) hvj
      · by_cases hji : j = idx.1
        · subst hji
          rw [List.getElem_set_ne (Ne.symm hii) hi] at hvi
          rw [List.getElem_set_self hj] at hvj
          have hv_other : v ∈ pairEnds pairs := mem_pairEnds_iff.mpr ⟨pairs[i]'hi', List.getElem_mem hi', by simpa using hvi⟩
          dsimp only [p'] at hvj; cases replaceFst <;> simp only [Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hvj
          · rcases hvj with rfl | rfl
            · exact hdisj_orig hvi (by simp)
            · exact hw_not hv_other
          · rcases hvj with rfl | rfl
            · exact hw_not hv_other
            · exact hdisj_orig hvi (by simp)
        · rw [List.getElem_set_ne (Ne.symm hii) hi] at hvi
          rw [List.getElem_set_ne (Ne.symm hji) hj] at hvj
          exact hdisj_orig hvi hvj
  -- Step 1: `IsTwoBankPairing Ω pairs'` by transferring `IsTwoBankPairing` via `exists_banks_perm`!
  have htwo' : IsTwoBankPairing Ω pairs' := by
    have hm_pos : 0 < pairs.length := Fin.pos idx
    rcases IsTwoBankPairing.exists_banks_perm hΩ hcp.1 with ⟨a, b_bank, π, e, hord, hpair_e⟩
    -- Replace `x` by `w` in whichever boundary (`a` or `b_bank`) contains `x`!
    let f_rep : ℕ → ℕ := fun v => if v = x then w else v
    have hf_ord : CyclicSublist (List.ofFn (fun i => f_rep (a i)) ++ List.ofFn (fun i => f_rep (b_bank i))) Ω := by
      let xs := List.ofFn a ++ List.ofFn b_bank
      let ys := xs.map f_rep
      have hys_eq : List.ofFn (fun i => f_rep (a i)) ++ List.ofFn (fun i => f_rep (b_bank i)) = ys := by
        simp [ys, xs, List.map_append, List.map_ofFn]; rfl
      rw [hys_eq]
      have hxs_nd : xs.Nodup := hord.nodup hΩ
      have hxs_in_pe : ∀ u ∈ xs, u ∈ pairEnds pairs := by
        intro u hu
        simp only [xs, List.mem_append, List.mem_ofFn] at hu
        rcases hu with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · let k := e.symm i
          have hk := hpair_e k
          simp only [k, Equiv.apply_symm_apply] at hk
          refine mem_pairEnds_iff.mpr ⟨pairs[k], List.getElem_mem k.2, ?_⟩
          rcases hk with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
        · let k := e.symm (π.symm j)
          have hk := hpair_e k
          simp only [k, Equiv.apply_symm_apply] at hk
          refine mem_pairEnds_iff.mpr ⟨pairs[k], List.getElem_mem k.2, ?_⟩
          rcases hk with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2.symm
          · exact Or.inl h1.symm
      have hys_nd : ys.Nodup := by
        rw [List.nodup_map_iff_inj_on hxs_nd]
        intro u hu v hv heq
        dsimp only [f_rep] at heq
        split_ifs at heq with h1 h2 h2
        · exact h1.trans h2.symm
        · exact (hw_not (heq ▸ hxs_in_pe v hv)).elim
        · exact (hw_not (heq.symm ▸ hxs_in_pe u hu)).elim
        · exact heq
      have hys_sub : ∀ u ∈ ys, u ∈ Ω := by
        intro u hu; rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        dsimp only [f_rep]; split_ifs; · exact hw
        · exact hord.subset v hv
      apply cyclicSublist_of_triple_order hΩ hys_nd hys_sub
      intro i1 i2 i3 h1 h2 h3 h12 h23
      have h1' : i1 < xs.length := by simpa [ys] using h1
      have h2' : i2 < xs.length := by simpa [ys] using h2
      have h3' : i3 < xs.length := by simpa [ys] using h3
      simp only [ys, List.getElem_map]
      set u1 := xs[i1]'h1'; set u2 := xs[i2]'h2'; set u3 := xs[i3]'h3'
      have hu1 := hxs_in_pe u1 (List.getElem_mem h1')
      have hu2 := hxs_in_pe u2 (List.getElem_mem h2')
      have hu3 := hxs_in_pe u3 (List.getElem_mem h3')
      have hne12 : u1 ≠ u2 := fun h => by have := (List.Nodup.getElem_inj_iff hxs_nd).mp h; omega
      have hne13 : u1 ≠ u3 := fun h => by have := (List.Nodup.getElem_inj_iff hxs_nd).mp h; omega
      have hne23 : u2 ≠ u3 := fun h => by have := (List.Nodup.getElem_inj_iff hxs_nd).mp h; omega
      have hntri : ¬ CyclicBetween (Ω.idxOf u1) (Ω.idxOf u2) (Ω.idxOf u3) := by
        have hcb_xs : ¬ CyclicBetween (xs.idxOf u1) (xs.idxOf u2) (xs.idxOf u3) := by
          rw [List.Nodup.idxOf_getElem hxs_nd i1 h1', List.Nodup.idxOf_getElem hxs_nd i2 h2',
            List.Nodup.idxOf_getElem hxs_nd i3 h3']
          unfold CyclicBetween; split_ifs <;> omega
        exact mt (hord.cyclicBetween_iff hΩ (List.getElem_mem h1') (List.getElem_mem h2') (List.getElem_mem h3')).mpr hcb_xs
      by_cases hx1 : u1 = x
      · have hx2 : u2 ≠ x := fun h => hne12 (hx1.trans h.symm)
        have hx3 : u3 ≠ x := fun h => hne13 (hx1.trans h.symm)
        simp only [f_rep, hx1, hx2, hx3, ↓reduceIte]
        rw [← hcb_swap_l hu2 hu3 hx2 hx3]; simpa [hx1] using hntri
      · by_cases hx2 : u2 = x
        · have hx3 : u3 ≠ x := fun h => hne23 (hx2.trans h.symm)
          simp only [f_rep, hx1, hx2, hx3, ↓reduceIte]
          rw [← hcb_swap_r hu1 hu3 hx1 hx3]; simpa [hx2] using hntri
        · by_cases hx3 : u3 = x
          · simp only [f_rep, hx1, hx2, hx3, ↓reduceIte]
            rw [← hcb_swap_z hu1 hu2 hx1 hx2]; simpa [hx3] using hntri
          · simp only [f_rep, hx1, hx2, hx3, ↓reduceIte]; exact hntri
    -- Build segments `A', B'` directly from `hf_ord`!
    rcases hf_ord with ⟨rot, hsub⟩
    let Ω' := Ω.rotate rot
    have hΩ'_nd : Ω'.Nodup := List.nodup_rotate.mpr hΩ
    have hmono := CyclicSublist.sublist_idxOf_strictMono hsub hΩ'_nd
    let a' : Fin pairs.length → ℕ := fun i => f_rep (a i)
    let b' : Fin pairs.length → ℕ := fun i => f_rep (b_bank i)
    have ha'_mem : ∀ i, a' i ∈ Ω' := fun i => hsub.subset (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have hb'_mem : ∀ i, b' i ∈ Ω' := fun i => hsub.subset (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have hsplit_idx : Ω'.idxOf (a' ⟨pairs.length - 1, by omega⟩) < Ω'.idxOf (b' ⟨0, hm_pos⟩) := by
      have hm := hmono (pairs.length - 1) pairs.length (by simp; omega) (by simp; omega) (by omega)
      have h1 : (List.ofFn a' ++ List.ofFn b')[pairs.length - 1]'(by simp; omega) = a' ⟨pairs.length - 1, by omega⟩ := by
        simp [List.getElem_append_left (show pairs.length - 1 < (List.ofFn a').length by simp; omega)]
      have h2 : (List.ofFn a' ++ List.ofFn b')[pairs.length]'(by simp; omega) = b' ⟨0, hm_pos⟩ := by
        simp [List.getElem_append_right (show (List.ofFn a').length ≤ pairs.length by simp)]
      rwa [h1, h2] at hm
    let t := Ω'.idxOf (b' ⟨0, hm_pos⟩)
    have ht_le : t ≤ Ω.length := by rw [← List.length_rotate Ω rot]; exact le_of_lt (List.idxOf_lt_length_iff.mpr (hb'_mem ⟨0, hm_pos⟩))
    have hΩ_pos : 0 < Ω.length := List.length_pos_of_mem hw
    let A' : Set ℕ := {v | ∃ j < t, Ω.getD ((rot + j) % Ω.length) 0 = v}
    let B' : Set ℕ := {v | ∃ j < Ω.length - t, Ω.getD ((rot + t + j) % Ω.length) 0 = v}
    have hA'_seg : IsSegment Ω A' := ⟨rot, t, ht_le, rfl⟩
    have hB'_seg : IsSegment Ω B' := ⟨rot + t, Ω.length - t, by omega, rfl⟩
    have hAB'_disj : Disjoint A' B' := by
      rw [Set.disjoint_left]; rintro v ⟨j1, hj1, h1v⟩ ⟨j2, hj2, h2v⟩
      have heq := h1v.trans h2v.symm
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hΩ_pos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hΩ_pos)] at heq
      have hmod : (rot + j1) % Ω.length = (rot + (t + j2)) % Ω.length := by
        rw [← Nat.add_assoc]; exact (List.Nodup.getElem_inj_iff hΩ).mp heq
      have hmeq : j1 ≡ t + j2 [MOD Ω.length] := Nat.ModEq.add_left_cancel' rot hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : j1 < Ω.length),
          Nat.mod_eq_of_lt (by omega : t + j2 < Ω.length)] at hmeq
      omega
    have ha'_in_A : ∀ i, a' i ∈ A' := fun i => by
      have hi_lt : Ω'.idxOf (a' i) < t := by
        by_cases hlast : i.1 = pairs.length - 1
        · have heq : i = ⟨pairs.length - 1, by omega⟩ := Fin.ext hlast
          rw [heq]; exact hsplit_idx
        · have hm := hmono i.1 (pairs.length - 1) (by simp; omega) (by simp; omega) (by omega)
          have h1 : (List.ofFn a' ++ List.ofFn b')[i.1]'(by simp; omega) = a' i := by
            simp [List.getElem_append_left (show i.1 < (List.ofFn a').length by simp)]
          have h2 : (List.ofFn a' ++ List.ofFn b')[pairs.length - 1]'(by simp; omega) = a' ⟨pairs.length - 1, by omega⟩ := by
            simp [List.getElem_append_left (show pairs.length - 1 < (List.ofFn a').length by simp; omega)]
          rw [h1, h2] at hm; exact lt_trans hm hsplit_idx
      refine ⟨Ω'.idxOf (a' i), hi_lt, ?_⟩
      have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (ha'_mem i))
      conv_rhs => rw [← hget]
      simp only [Ω', List.getElem_rotate, List.getD_eq_getElem _ _ (Nat.mod_lt _ hΩ_pos)]
      congr 1; rw [Nat.add_comm]
    have hb'_in_B : ∀ i, b' i ∈ B' := fun i => by
      have hi_ge : t ≤ Ω'.idxOf (b' i) := by
        by_cases h0 : i.1 = 0
        · have heq : i = ⟨0, hm_pos⟩ := Fin.ext h0; rw [heq]
        · have hm := hmono pairs.length (pairs.length + i.1) (by simp; omega) (by simp) (by omega)
          have h1 : (List.ofFn a' ++ List.ofFn b')[pairs.length]'(by simp; omega) = b' ⟨0, hm_pos⟩ := by
            simp [List.getElem_append_right (show (List.ofFn a').length ≤ pairs.length by simp)]
          have h2 : (List.ofFn a' ++ List.ofFn b')[pairs.length + i.1]'(by simp) = b' i := by
            simp [List.getElem_append_right (show (List.ofFn a').length ≤ pairs.length + i.1 by simp)]
          rw [h1, h2] at hm; exact le_of_lt hm
      have hi_lt : Ω'.idxOf (b' i) < Ω.length := by
        rw [← List.length_rotate Ω rot]; exact List.idxOf_lt_length_iff.mpr (hb'_mem i)
      refine ⟨Ω'.idxOf (b' i) - t, by omega, ?_⟩
      have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hb'_mem i))
      conv_rhs => rw [← hget]
      simp only [Ω', List.getElem_rotate, List.getD_eq_getElem _ _ (Nat.mod_lt _ hΩ_pos)]
      congr 1; rw [Nat.add_assoc, Nat.add_sub_cancel' hi_ge, Nat.add_comm]
    refine ⟨hnd', A', B', hA'_seg, hB'_seg, hAB'_disj, fun q hq => ?_⟩
    -- Every pair `q ∈ pairs'` equals `(f_rep pairs[k].1, f_rep pairs[k].2)` for some `k : Fin pairs.length`!
    have hex_r : ∃ k : Fin pairs.length, q = (f_rep pairs[k].1, f_rep pairs[k].2) := by
      rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
      have hj' : j < pairs.length := by simpa [pairs'] using hj
      by_cases hji : j = idx.1
      · subst hji; refine ⟨idx, ?_⟩
        rw [List.getElem_set_self hj]
        have hne_fl := hcp.1.fst_ne_snd (List.getElem_mem idx.2)
        dsimp only [p', f_rep, x]
        cases replaceFst <;> simp [hne_fl, hne_fl.symm]
      · refine ⟨⟨j, hj'⟩, ?_⟩
        rw [List.getElem_set_ne (Ne.symm hji) hj]
        have hnd_pe := hcp.1.1
        rw [pairEnds, List.nodup_flatMap] at hnd_pe
        have hdisj_j := List.pairwise_iff_getElem.mp hnd_pe.2
        have hmem_i : x ∈ [pairs[idx].1, pairs[idx].2] := by dsimp only [x]; cases replaceFst <;> simp
        have h1ne : (pairs[j]'hj').1 ≠ x := fun h => by
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · exact hdisj_j j idx.1 hj' idx.2 hlt (by simp [← h]) hmem_i
          · exact hdisj_j idx.1 j idx.2 hj' hgt hmem_i (by simp [← h])
        have h2ne : (pairs[j]'hj').2 ≠ x := fun h => by
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · exact hdisj_j j idx.1 hj' idx.2 hlt (by simp [← h]) hmem_i
          · exact hdisj_j idx.1 j idx.2 hj' hgt hmem_i (by simp [← h])
        simp [f_rep, h1ne, h2ne]
    rcases hex_r with ⟨k, rfl⟩
    rcases hpair_e k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1 ▸ ha'_in_A (e k), h2 ▸ hb'_in_B (π (e k))⟩
    · right; exact ⟨h1 ▸ hb'_in_B (π (e k)), h2 ▸ ha'_in_A (e k)⟩
  -- Step 2: `IsCrookedPairs Ω pairs'`!
  refine ⟨htwo', fun q hq hcons => ?_⟩
  rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
  have hj' : j < pairs.length := by simpa [pairs'] using hj
  by_cases hji : j = idx.1
  · subst hji
    rw [List.getElem_set_self hj] at hcons
    have hnot := hcp.2 pairs[idx] (List.getElem_mem idx.2)
    have hne_fl := hcp.1.fst_ne_snd (List.getElem_mem idx.2)
    apply hnot
    dsimp only [pairs', p', x] at hcons hcb_swap_l hcb_swap_r hpe_iff
    cases hrf : replaceFst <;> simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hcons hcb_swap_l hcb_swap_r hpe_iff
    · -- `p' = (pairs[idx].1, w)`, `x = pairs[idx].2`
      have h1_mem : pairs[idx].1 ∈ pairEnds pairs := mem_pairEnds_iff.mpr ⟨pairs[idx], List.getElem_mem idx.2, Or.inl rfl⟩
      rcases hcons with hall | hall
      · left; intro z hz hcb
        by_cases hzx : z = pairs[idx].2
        · subst hzx; unfold CyclicBetween at hcb; split_ifs at hcb <;> omega
        · exact hall z ((hpe_iff z).mpr (Or.inl ⟨hz, hzx⟩)) ((hcb_swap_r h1_mem hz hne_fl hzx).mp hcb)
      · right; intro z hz hcb
        by_cases hzx : z = pairs[idx].2
        · subst hzx; unfold CyclicBetween at hcb; split_ifs at hcb <;> omega
        · exact hall z ((hpe_iff z).mpr (Or.inl ⟨hz, hzx⟩)) ((hcb_swap_l h1_mem hz hne_fl hzx).mp hcb)
    · -- `p' = (w, pairs[idx].2)`, `x = pairs[idx].1`
      have h2_mem : pairs[idx].2 ∈ pairEnds pairs := mem_pairEnds_iff.mpr ⟨pairs[idx], List.getElem_mem idx.2, Or.inr rfl⟩
      rcases hcons with hall | hall
      · left; intro z hz hcb
        by_cases hzx : z = pairs[idx].1
        · subst hzx; unfold CyclicBetween at hcb; split_ifs at hcb <;> omega
        · exact hall z ((hpe_iff z).mpr (Or.inl ⟨hz, hzx⟩)) ((hcb_swap_l h2_mem hz hne_fl.symm hzx).mp hcb)
      · right; intro z hz hcb
        by_cases hzx : z = pairs[idx].1
        · subst hzx; unfold CyclicBetween at hcb; split_ifs at hcb <;> omega
        · exact hall z ((hpe_iff z).mpr (Or.inl ⟨hz, hzx⟩)) ((hcb_swap_r h2_mem hz hne_fl.symm hzx).mp hcb)
  · rw [List.getElem_set_ne (Ne.symm hji) hj] at hcons
    have hnot := hcp.2 (pairs[j]'hj') (List.getElem_mem hj')
    have h1_mem : (pairs[j]'hj').1 ∈ pairEnds pairs := mem_pairEnds_iff.mpr ⟨pairs[j]'hj', List.getElem_mem hj', Or.inl rfl⟩
    have h2_mem : (pairs[j]'hj').2 ∈ pairEnds pairs := mem_pairEnds_iff.mpr ⟨pairs[j]'hj', List.getElem_mem hj', Or.inr rfl⟩
    have hnd_pe := hcp.1.1
    rw [pairEnds, List.nodup_flatMap] at hnd_pe
    have hdisj_j := List.pairwise_iff_getElem.mp hnd_pe.2
    have hmem_i : x ∈ [pairs[idx].1, pairs[idx].2] := by dsimp only [x]; cases replaceFst <;> simp
    have h1ne : (pairs[j]'hj').1 ≠ x := fun h => by
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact hdisj_j j idx.1 hj' idx.2 hlt (by simp [← h]) hmem_i
      · exact hdisj_j idx.1 j idx.2 hj' hgt hmem_i (by simp [← h])
    have h2ne : (pairs[j]'hj').2 ≠ x := fun h => by
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact hdisj_j j idx.1 hj' idx.2 hlt (by simp [← h]) hmem_i
      · exact hdisj_j idx.1 j idx.2 hj' hgt hmem_i (by simp [← h])
    apply hnot
    rcases hcons with hall | hall
    · left; intro z hz hcb
      by_cases hzx : z = x
      · subst hzx; exact hall w ((hpe_iff w).mpr (Or.inr rfl)) ((hcb_swap_z h1_mem h2_mem h1ne h2ne).mp hcb)
      · exact hall z ((hpe_iff z).mpr (Or.inl ⟨hz, hzx⟩)) hcb
    · right; intro z hz hcb
      by_cases hzx : z = x
      · subst hzx; exact hall w ((hpe_iff w).mpr (Or.inr rfl)) ((hcb_swap_z h2_mem h1_mem h2ne h1ne).mp hcb)
      · exact hall z ((hpe_iff z).mpr (Or.inl ⟨hz, hzx⟩)) hcb

end

end MinorDecomp
