module

public import MinorDecomp.Nest.Defs
public import MinorDecomp.Torso.AddChords
public import MinorDecomp.Plane.CycleSides
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Refined non-vortex cell map for tracing grounded cycles

Given a cylindrical rendition `R` of a society `S`, this file constructs a sphere `NodeMap`
`TracedMap S R` extending `R.map` by adding boundary-arc chords inside every non-vortex cell
`i ≠ R.center`, following the same chord-addition construction as `MinorDecomp/Torso/AddChords.lean`:

* Cells with `≤ 1` terminal are left untouched.
* A 2-terminal cell `[u, v]` gets a single chord joining `u` and `v`, splitting its face into two
  subfaces `faceA i` and `faceB i` (allowing either boundary arc choice when shrinking the cell,
  Section 10).
* A 3-terminal cell `[u, v, w]` gets three boundary-arc chords joining `(u, v)`, `(v, w)`, `(w, u)`
  around a central triangular face `triFace i` of length `3`.

Every face outside the modified cell (including `R.outer`, `R.center`, and all previously refined
cells) is preserved verbatim, and `SameFaceSide` is preserved for every old flag list `Γ`
(`MultiCellStepSfs`, `exists_refine_ordinaryCells_sfs`).
-/

namespace MinorDecomp

/-! ## Helper lemmas on `BaseMap.addEdge` -/

private theorem baseMap_addEdge_lab_old {M : BaseMap} (x y z : Fin M.F) :
    (M.addEdge x y).lab (M.toMap.oldFlag z) = M.lab z := by
  simp [BaseMap.addEdge, Map.oldFlag, z.2]

private theorem baseMap_addEdge_lab_new0 {M : BaseMap} (x y : Fin M.F) :
    (M.addEdge x y).lab M.toMap.newFlag0 = M.lab x := by
  simp [BaseMap.addEdge, Map.newFlag0]

private theorem baseMap_addEdge_lab_new1 {M : BaseMap} (x y : Fin M.F) :
    (M.addEdge x y).lab M.toMap.newFlag1 = M.lab y := by
  simp [BaseMap.addEdge, Map.newFlag1]

private theorem baseMap_addEdge_lab_new2 {M : BaseMap} (x y : Fin M.F) :
    (M.addEdge x y).lab M.toMap.newFlag2 = M.lab x := by
  simp [BaseMap.addEdge, Map.newFlag2]

private theorem baseMap_addEdge_lab_new3 {M : BaseMap} (x y : Fin M.F) :
    (M.addEdge x y).lab M.toMap.newFlag3 = M.lab y := by
  simp [BaseMap.addEdge, Map.newFlag3]

private theorem map_addEdge_sameEdge_old_iff {M : Map} (x y u v : Fin M.F) :
    (M.addEdge x y).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  let M' := M.addEdge x y
  constructor
  · intro h
    let cls : Fin M'.F → Option (Quot M.eStep) := fun a =>
      if ha : a.1 < M.F then some (Quot.mk M.eStep ⟨a.1, ha⟩) else none
    have hinv : ∀ a b : Fin M'.F, M'.eStep a b → cls a = cls b := by
      intro a b hab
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
        · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]
    have heq := eqvGen_cls_eq cls hinv (Map.sameEdge_iff_eqvGen.mp h)
    simp only [cls, Map.oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    exact Map.sameEdge_iff_eqvGen.mpr (eqvGen_map M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Or.inl (M.extT0_old a).symm
      · exact Or.inr (M.extT2_old a).symm) (Map.sameEdge_iff_eqvGen.mp h))

private theorem map_addEdge_not_sameEdge_new_old {M : Map} (x y : Fin M.F)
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

/-- Any flag in the same face of `M.addEdge x y` as an untouched old flag `M.oldFlag u` is itself
`M.oldFlag w` for some `w` with `M.SameFace u w`. -/
private theorem map_addEdge_sameFace_untouched_mem {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u)
    {z : Fin (M.addEdge x y).F} (hz : (M.addEdge x y).SameFace (M.oldFlag u) z) :
    ∃ w : Fin M.F, z = M.oldFlag w ∧ M.SameFace u w := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  have hsfxy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
  have hnot_corner : ∀ w : Fin M.F, M.SameFace u w →
      w ≠ x ∧ w ≠ M.t1 x ∧ w ≠ y ∧ w ≠ M.t1 y := by
    intro w hwu
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact hu (by rw [← h]; exact hwu.symm)
    · intro h; exact hu ((M.sameFace_t1 x).trans (by rw [← h]; exact hwu.symm))
    · intro h; exact hu (hsfxy.trans (by rw [← h]; exact hwu.symm))
    · intro h; exact hu ((hsfxy.trans (M.sameFace_t1 y)).trans (by rw [← h]; exact hwu.symm))
  let inU (a : Fin (M.addEdge x y).F) : Prop :=
    ∃ w : Fin M.F, a = M.oldFlag w ∧ M.SameFace u w
  have hinU_t0 : ∀ a, inU a → inU ((M.addEdge x y).t0 a) := by
    rintro a ⟨w, rfl, hwu⟩
    exact ⟨M.t0 w, M.extT0_old w, hwu.trans (M.sameFace_t0 w)⟩
  have hinU_t1 : ∀ a, inU a → inU ((M.addEdge x y).t1 a) := by
    rintro a ⟨w, rfl, hwu⟩
    obtain ⟨h1, h2, h3, h4⟩ := hnot_corner w hwu
    exact ⟨M.t1 w, by simp [Map.addEdge, Map.oldFlag, w.2, h1, h2, h3, h4], hwu.trans (M.sameFace_t1 w)⟩
  have hinU_eqv : ∀ a b, Relation.EqvGen (M.addEdge x y).fStep a b → (inU a ↔ inU b) := by
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel c d hcd =>
      rcases hcd with rfl | rfl
      · exact ⟨hinU_t0 c, fun h => by have := hinU_t0 _ h; rwa [hM'.t0_t0] at this⟩
      · exact ⟨hinU_t1 c, fun h => by have := hinU_t1 _ h; rwa [hM'.t1_t1] at this⟩
  exact (hinU_eqv _ _ (Map.sameFace_iff_eqvGen.mp hz)).mp ⟨u, rfl, M.sameFace_refl u⟩

/-- The two sides `newFlag0` and `newFlag2` of the added edge in `M.addEdge x y` lie in different
faces, and belong to the faces of `oldFlag x` and `oldFlag y` respectively. -/
private theorem map_addEdge_new_faces {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).SameFace M.newFlag0 (M.oldFlag x) ∧
    (M.addEdge x y).SameFace M.newFlag2 (M.oldFlag y) ∧
    ¬ (M.addEdge x y).SameFace M.newFlag0 M.newFlag2 := by
  have h0 : (M.addEdge x y).SameFace M.newFlag0 (M.oldFlag x) := by
    rw [← Map.addEdge_t1_new0 M x y]
    exact (M.addEdge x y).sameFace_t1 M.newFlag0
  have h2 : (M.addEdge x y).SameFace M.newFlag2 (M.oldFlag y) := by
    have h23 : (M.addEdge x y).SameFace M.newFlag2 M.newFlag3 := by
      rw [← M.extT0_new2]
      exact (M.addEdge x y).sameFace_t0 M.newFlag2
    have h3y : (M.addEdge x y).SameFace M.newFlag3 (M.oldFlag y) := by
      rw [← Map.addEdge_t1_new3 M x y]
      exact (M.addEdge x y).sameFace_t1 M.newFlag3
    exact h23.trans h3y
  have hne_xy := (Map.card_fStep_addEdge hM hxy hne).2
  exact ⟨h0, h2, fun h => hne_xy ((h0.symm.trans h).trans h2)⟩

/-- Neither `newFlag0` nor `newFlag2` in `M.addEdge x y` lies in any untouched face `u`. -/
private theorem map_addEdge_not_sameFace_new_untouched {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    ¬ (M.addEdge x y).SameFace M.newFlag0 (M.oldFlag u) ∧
    ¬ (M.addEdge x y).SameFace M.newFlag2 (M.oldFlag u) := by
  obtain ⟨h0, h2, _⟩ := map_addEdge_new_faces hM hxy hne
  obtain ⟨hux, huy⟩ := Map.addEdge_not_sameFace_split_untouched hM hxy hne hu
  exact ⟨fun h => hux (h0.symm.trans h), fun h => huy (h2.symm.trans h)⟩

private theorem sfs_trans {M : Map} {Γ : List (Fin M.F)} {a b c : Fin M.F}
    (h1 : M.SameFaceSide Γ a b) (h2 : M.SameFaceSide Γ b c) : M.SameFaceSide Γ a c :=
  Relation.EqvGen.trans _ _ _ h1 h2

private theorem sameFace_to_sfs {M : Map} {Γ : List (Fin M.F)} {a b : Fin M.F}
    (h : M.SameFace a b) : M.SameFaceSide Γ a b :=
  (Map.sameFace_iff_eqvGen.mp h).mono fun _ _ hf => Or.inl hf

public section

/-- Adding a chord `(x, y)` inside a face of a closed map `M` preserves `SameFaceSide` for any list
`Γ` of old flags. -/
theorem addEdge_sameFaceSide_old_iff' {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) (Γ : List (Fin M.F)) (a b : Fin M.F) :
    (M.addEdge x y).SameFaceSide (Γ.map M.oldFlag) (M.oldFlag a) (M.oldFlag b) ↔
      M.SameFaceSide Γ a b := by
  let M' := M.addEdge x y
  have hM' : M'.IsClosed := Map.addEdge_isClosed hM hxy hne
  have hSFS_xy : M.SameFaceSide Γ x y := sameFace_to_sfs (Map.IsClosed.sameFace_of_sameFaceOrbit hxy)
  have hnot_on_new : ∀ z : Fin M'.F, M.F ≤ z.1 → ¬ M'.OnCycle (Γ.map M.oldFlag) z := by
    intro z hz ⟨c, hc, hse⟩
    rcases List.mem_map.mp hc with ⟨u, _, rfl⟩
    exact map_addEdge_not_sameEdge_new_old x y hz u hse.symm
  have hon_old : ∀ u : Fin M.F, M'.OnCycle (Γ.map M.oldFlag) (M.oldFlag u) ↔ M.OnCycle Γ u := by
    intro u; constructor
    · rintro ⟨c, hc, hse⟩; rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
      exact ⟨w, hw, (map_addEdge_sameEdge_old_iff x y w u).mp hse⟩
    · rintro ⟨w, hw, hse⟩
      exact ⟨M.oldFlag w, List.mem_map.mpr ⟨w, hw, rfl⟩, (map_addEdge_sameEdge_old_iff x y w u).mpr hse⟩
  constructor
  · intro h
    let _ : Setoid (Fin M.F) := ⟨M.SameFaceSide Γ,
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
            rw [show M'.t1 (M.oldFlag u) = M.newFlag0 by rw [← Map.addEdge_t1_new0 M u y, hM'.t1_t1],
              hcls_old, hcls_0]
          · by_cases h2 : u = M.t1 x
            · subst h2
              rw [show M'.t1 (M.oldFlag (M.t1 x)) = M.newFlag2 by
                rw [← Map.addEdge_t1_new2 M x y, hM'.t1_t1], hcls_old, hcls_2]
              exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))))
            · by_cases h3 : u = y
              · subst h3
                rw [show M'.t1 (M.oldFlag u) = M.newFlag3 by
                  rw [← Map.addEdge_t1_new3 M x u, hM'.t1_t1], hcls_old, hcls_3]
              · by_cases h4 : u = M.t1 y
                · subst h4
                  rw [show M'.t1 (M.oldFlag (M.t1 y)) = M.newFlag1 by
                    rw [← Map.addEdge_t1_new1 M x y, hM'.t1_t1], hcls_old, hcls_1]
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
          exact sfs_trans (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm)))
            (sfs_trans (Relation.EqvGen.rel _ _ (Or.inr ⟨M.extT2_new0.symm, hnot_on_new M.newFlag0 (by simp [Map.newFlag0])⟩))
              (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new2 M u y).symm))))
        · by_cases h2 : u = M.t1 x
          · subst h2
            have ht1 : M'.t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by rw [← Map.addEdge_t1_new2 M x y, hM'.t1_t1]
            exact sfs_trans (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm)))
              (sfs_trans (Relation.EqvGen.rel _ _ (Or.inr ⟨M.extT2_new2.symm, hnot_on_new M.newFlag2 (by simp [Map.newFlag2])⟩))
                (by rw [hM.t1_t1]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new0 M x y).symm))))
          · by_cases h3 : u = y
            · subst h3
              have ht1 : M'.t1 (M.oldFlag u) = M.newFlag3 := by rw [← Map.addEdge_t1_new3 M x u, hM'.t1_t1]
              exact sfs_trans (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm)))
                (sfs_trans (Relation.EqvGen.rel _ _ (Or.inr ⟨M.extT2_new3.symm, hnot_on_new M.newFlag3 (by simp [Map.newFlag3])⟩))
                  (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new1 M x u).symm))))
            · by_cases h4 : u = M.t1 y
              · subst h4
                have ht1 : M'.t1 (M.oldFlag (M.t1 y)) = M.newFlag1 := by rw [← Map.addEdge_t1_new1 M x y, hM'.t1_t1]
                exact sfs_trans (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm)))
                  (sfs_trans (Relation.EqvGen.rel _ _ (Or.inr ⟨M.extT2_new1.symm, hnot_on_new M.newFlag1 (by simp [Map.newFlag1])⟩))
                    (by rw [hM.t1_t1]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new3 M x y).symm))))
              · have ht1 : M'.t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
                  simp [M', Map.addEdge, Map.oldFlag, u.2, h1, h2, h3, h4]
                exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨(M.extT2_old u).symm, mt (hon_old u).mp hno⟩)

/-- Every flag (old or new) of `M.addEdge x y` lies on the same side of `Γ.map M.oldFlag` as an
old flag of `M` carrying the exact same vertex label. -/
theorem addEdge_flag_to_old_sfs {M : BaseMap} {x y : Fin M.F}
    (Γ : List (Fin M.F)) (z : Fin (M.addEdge x y).F) :
    ∃ u : Fin M.F,
      (M.addEdge x y).SameFaceSide (Γ.map M.toMap.oldFlag) z (M.toMap.oldFlag u) ∧
      (M.addEdge x y).lab z = M.lab u := by
  let M' := M.addEdge x y
  have hnot_on_new : ∀ w : Fin M'.F, M.F ≤ w.1 → ¬ M'.OnCycle (Γ.map M.toMap.oldFlag) w := by
    intro w hw ⟨c, hc, hse⟩
    rcases List.mem_map.mp hc with ⟨u, _, rfl⟩
    exact map_addEdge_not_sameEdge_new_old x y hw u hse.symm
  rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
  · exact ⟨u, Relation.EqvGen.refl _, baseMap_addEdge_lab_old x y u⟩
  · exact ⟨x, Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new0 M.toMap x y).symm)),
      baseMap_addEdge_lab_new0 x y⟩
  · exact ⟨y, sfs_trans
      (Relation.EqvGen.rel _ _ (Or.inr ⟨M.toMap.extT2_new1.symm, hnot_on_new M.toMap.newFlag1 (by simp [Map.newFlag1])⟩))
      (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new3 M.toMap x y).symm))),
      baseMap_addEdge_lab_new1 x y⟩
  · exact ⟨x, sfs_trans
      (Relation.EqvGen.rel _ _ (Or.inr ⟨M.toMap.extT2_new2.symm, hnot_on_new M.toMap.newFlag2 (by simp [Map.newFlag2])⟩))
      (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new0 M.toMap x y).symm))),
      baseMap_addEdge_lab_new2 x y⟩
  · exact ⟨y, Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Map.addEdge_t1_new3 M.toMap x y).symm)),
      baseMap_addEdge_lab_new3 x y⟩

end

/-! ## Cell refinement step (`CellRefinement` and `TracedMap`) -/

@[expose] public section

/-- The refined map data for a single non-vortex cell (with `ports.length ≤ 3`) inside a `NodeMap`
`M`. For `ports.length ≤ 1`, `faceA = faceB` is the untouched cell face; for `ports.length = 2`,
`faceA` and `faceB` are the two sides of the single added chord; for `ports.length = 3`,
`faceA = faceB` is the central triangle face bounded by the three added chords. -/
structure CellRefinement (M : NodeMap) (c : Cell) where
  faceA : Fin M.F
  faceB : Fin M.F
  chord : ℕ → ℕ → Fin M.F
  faceB_eq_of_ne_two : c.ports.length ≠ 2 → faceB = faceA
  faceA_ne_faceB_of_two : c.ports.length = 2 → ¬ M.SameFace faceA faceB
  port_in_faceA : ∀ p ∈ c.ports, ∃ z : Fin M.F, M.SameFace z faceA ∧ M.lab z = some p
  port_in_faceB : ∀ p ∈ c.ports, ∃ z : Fin M.F, M.SameFace z faceB ∧ M.lab z = some p
  chord_lab : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
    M.lab (chord a b) = some a ∧ M.lab (M.t0 (chord a b)) = some b
  chord_t0 : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → M.t0 (chord a b) = chord b a
  chord_sameFace_faceA : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → M.SameFace (chord a b) faceA
  chord_t2_faceB_of_two : c.ports.length = 2 →
    ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → M.SameFace (M.t2 (chord a b)) faceB
  chord_sameEdge_iff : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
    ∀ a' ∈ c.ports, ∀ b' ∈ c.ports, a' ≠ b' →
      (M.SameEdge (chord a b) (chord a' b') ↔ (a = a' ∧ b = b') ∨ (a = b' ∧ b = a'))
  tri_boundary : c.ports.length = 3 →
    ∀ z : Fin M.F, M.SameFace z faceA →
      ∃ a ∈ c.ports, ∃ b ∈ c.ports, a ≠ b ∧ M.SameEdge z (chord a b)
  tri_t2_ne : c.ports.length = 3 →
    ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → ¬ M.SameFace (M.t2 (chord a b)) faceA

/-- A refined sphere `NodeMap` for a cylindrical rendition `R` of `S`, obtained by adding
boundary-arc chords inside every non-vortex cell `i ≠ R.center`. -/
structure TracedMap (S : Society) (R : Rendition) where
  map : NodeMap
  valid : map.IsValid
  sphere : map.eulerChar = 2
  hF : R.map.F ≤ map.F
  lab_old : ∀ z : Fin R.map.F, map.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = R.map.lab z
  isNode_iff : ∀ v, map.IsNode v ↔ R.map.IsNode v
  outerFlag : Fin map.F
  outer_appears : map.AppearsAround outerFlag S.sites
  centerFlag : Fin map.F
  center_appears : ∀ h : R.center < R.cells.length, map.AppearsAround centerFlag R.cells[R.center].ports
  outer_ne_center : ¬ map.SameFace outerFlag centerFlag
  cellData : ∀ i : Fin R.cells.length, i.1 ≠ R.center → CellRefinement map R.cells[i]
  cell_ne_outer : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
    ¬ map.SameFace (cellData i hi).faceA outerFlag ∧ ¬ map.SameFace (cellData i hi).faceB outerFlag
  cell_ne_center : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
    ¬ map.SameFace (cellData i hi).faceA centerFlag ∧ ¬ map.SameFace (cellData i hi).faceB centerFlag
  cells_face_disjoint : ∀ (i j : Fin R.cells.length) (hi : i.1 ≠ R.center) (hj : j.1 ≠ R.center),
    i ≠ j →
      ¬ map.SameFace (cellData i hi).faceA (cellData j hj).faceA ∧
      ¬ map.SameFace (cellData i hi).faceA (cellData j hj).faceB ∧
      ¬ map.SameFace (cellData i hi).faceB (cellData j hj).faceA ∧
      ¬ map.SameFace (cellData i hi).faceB (cellData j hj).faceB
  chords_disjoint_cells : ∀ (i j : Fin R.cells.length) (hi : i.1 ≠ R.center) (hj : j.1 ≠ R.center),
    i ≠ j →
    ∀ a ∈ R.cells[i].ports, ∀ b ∈ R.cells[i].ports, a ≠ b →
    ∀ a' ∈ R.cells[j].ports, ∀ b' ∈ R.cells[j].ports, a' ≠ b' →
      ¬ map.SameEdge ((cellData i hi).chord a b) ((cellData j hj).chord a' b')

/-- Shrunk face representative of any cell `i` under a 2-terminal arc choice `arcChoice`. -/
def TracedMap.shrunkFace {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) (i : Fin R.cells.length) : Fin T.map.F :=
  if hi : i.1 = R.center then T.centerFlag
  else if arcChoice i then (T.cellData i hi).faceB
  else (T.cellData i hi).faceA

end

/-! ## Embedding `CellRefinement` across an untouched `addEdge` -/

private def CellRefinement.lift {M M' : NodeMap} {c : Cell} (cr : CellRefinement M c)
    (hF : M.F ≤ M'.F)
    (hmap_t0 : ∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
      ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩)
    (hmap_t2 : ∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
      ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩)
    (hmap_lab : ∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z)
    (hmap_e : ∀ u v : Fin M.F,
      M'.SameEdge ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameEdge u v)
    (hmap_fA : ∀ v : Fin M.F,
      M'.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩
        ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace cr.faceA v)
    (hmap_fB : ∀ v : Fin M.F,
      M'.SameFace ⟨cr.faceB.1, Nat.lt_of_lt_of_le cr.faceB.2 hF⟩
        ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace cr.faceB v)
    (hmap_fA_mem : ∀ z : Fin M'.F,
      M'.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩ z →
        ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace cr.faceA w) :
    CellRefinement M' c :=
  let liftF (z : Fin M.F) : Fin M'.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩
  { faceA := liftF cr.faceA
    faceB := liftF cr.faceB
    chord := fun a b => liftF (cr.chord a b)
    faceB_eq_of_ne_two := fun h => congrArg liftF (cr.faceB_eq_of_ne_two h)
    faceA_ne_faceB_of_two := fun h hsf => cr.faceA_ne_faceB_of_two h ((hmap_fA cr.faceB).mp hsf)
    port_in_faceA := fun p hp => by
      obtain ⟨z, hzf, hzl⟩ := cr.port_in_faceA p hp
      exact ⟨liftF z, ((hmap_fA z).mpr hzf.symm).symm, (hmap_lab z).trans hzl⟩
    port_in_faceB := fun p hp => by
      obtain ⟨z, hzf, hzl⟩ := cr.port_in_faceB p hp
      exact ⟨liftF z, ((hmap_fB z).mpr hzf.symm).symm, (hmap_lab z).trans hzl⟩
    chord_lab := fun a ha b hb hab => by
      obtain ⟨h1, h2⟩ := cr.chord_lab a ha b hb hab
      exact ⟨(hmap_lab _).trans h1, by rw [hmap_t0]; exact (hmap_lab _).trans h2⟩
    chord_t0 := fun a ha b hb hab => by
      rw [hmap_t0]
      exact congrArg liftF (cr.chord_t0 a ha b hb hab)
    chord_sameFace_faceA := fun a ha b hb hab =>
      ((hmap_fA _).mpr (cr.chord_sameFace_faceA a ha b hb hab).symm).symm
    chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
      rw [hmap_t2]
      exact ((hmap_fB _).mpr (cr.chord_t2_faceB_of_two h2 a ha b hb hab).symm).symm
    chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' =>
      (hmap_e _ _).trans (cr.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab')
    tri_boundary := fun h3 z hz => by
      obtain ⟨w, rfl, hw⟩ := hmap_fA_mem z hz.symm
      obtain ⟨a, ha, b, hb, hab, hse⟩ := cr.tri_boundary h3 w hw.symm
      exact ⟨a, ha, b, hb, hab, (hmap_e _ _).mpr hse⟩
    tri_t2_ne := fun h3 a ha b hb hab hsf => by
      rw [hmap_t2] at hsf
      exact cr.tri_t2_ne h3 a ha b hb hab ((hmap_fA _).mp hsf.symm).symm }

/-! ## Abstract 3-port `CellRefinement` constructor (opaque `M` avoids `addEdge` blowup) -/

private theorem threeChord_sameEdge_iff {M : Map} (t_uv t_vw t_wu : Fin M.F)
    (hne1 : ¬ M.SameEdge t_uv t_vw) (hne2 : ¬ M.SameEdge t_uv t_wu) (hne3 : ¬ M.SameEdge t_vw t_wu)
    {u v w : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {a b a' b' : ℕ} (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w) (hab : a ≠ b)
    (ha' : a' = u ∨ a' = v ∨ a' = w) (hb' : b' = u ∨ b' = v ∨ b' = w) (hab' : a' ≠ b') :
    let ch : ℕ → ℕ → Fin M.F := fun x y =>
      if x = u then if y = v then t_uv else M.t0 t_wu
      else if x = v then if y = w then t_vw else M.t0 t_uv
      else if y = u then t_wu else M.t0 t_vw
    M.SameEdge (ch a b) (ch a' b') ↔ (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  intro ch
  have hse_t0_l : ∀ p q : Fin M.F, M.SameEdge (M.t0 p) q ↔ M.SameEdge p q := fun p q =>
    ⟨fun h => (M.sameEdge_t0 p).trans h, fun h => (M.sameEdge_t0 p).symm.trans h⟩
  have hse_t0_r : ∀ p q : Fin M.F, M.SameEdge p (M.t0 q) ↔ M.SameEdge p q := fun p q =>
    ⟨fun h => h.trans (M.sameEdge_t0 q).symm, fun h => h.trans (M.sameEdge_t0 q)⟩
  have hne1' : ¬ M.SameEdge t_vw t_uv := fun h => hne1 h.symm
  have hne2' : ¬ M.SameEdge t_wu t_uv := fun h => hne2 h.symm
  have hne3' : ¬ M.SameEdge t_wu t_vw := fun h => hne3 h.symm
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  all_goals try exact (hab rfl).elim
  all_goals try exact (hab' rfl).elim
  all_goals simp only [ch, huv, huv.symm, huw, huw.symm, hvw, hvw.symm,
    ↓reduceIte, hse_t0_l, hse_t0_r, M.sameEdge_refl,
    hne1, hne2, hne3, hne1', hne2', hne3',
    and_true, and_false, or_false, or_true, iff_self]

/-- Build `CellRefinement M c` for a 3-terminal cell `[u, v, w]` over an opaque closed `NodeMap`
`M`, keeping all case splits completely independent of nested `addEdge` terms. -/
private def mkThreePortCellRef {M : NodeMap} (hC : M.IsClosed) {c : Cell} {u v w : ℕ}
    (hports : c.ports = [u, v, w]) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (t_uv t_vw t_wu : Fin M.F)
    (hfl3 : M.faceLength t_uv = 3)
    (htri_step1 : M.faceStep^[1] t_uv = t_vw)
    (htri_step2 : M.faceStep^[2] t_uv = t_wu)
    (hlab_tuv : M.lab t_uv = some u) (hlab_tvw : M.lab t_vw = some v) (hlab_twu : M.lab t_wu = some w)
    (hlab_tuv0 : M.lab (M.t0 t_uv) = some v) (hlab_tvw0 : M.lab (M.t0 t_vw) = some w)
    (hlab_twu0 : M.lab (M.t0 t_wu) = some u)
    (hne_uv_vw : ¬ M.SameEdge t_uv t_vw) (hne_uv_wu : ¬ M.SameEdge t_uv t_wu)
    (hne_vw_wu : ¬ M.SameEdge t_vw t_wu)
    (ht2_uv_ne : ¬ M.SameFace (M.t2 t_uv) t_uv) (ht2_vw_ne : ¬ M.SameFace (M.t2 t_vw) t_uv)
    (ht2_wu_ne : ¬ M.SameFace (M.t2 t_wu) t_uv) :
    CellRefinement M c :=
  let ch : ℕ → ℕ → Fin M.F := fun a b =>
    if a = u then if b = v then t_uv else M.t0 t_wu
    else if a = v then if b = w then t_vw else M.t0 t_uv
    else if b = u then t_wu else M.t0 t_vw
  have hmem3 : ∀ a ∈ c.ports, a = u ∨ a = v ∨ a = w := fun a ha => by rw [hports] at ha; simpa using ha
  have hsf_vw : M.SameFace t_vw t_uv := by
    rw [← htri_step1]; exact (M.toMap.sameFace_faceStep_iterate t_uv 1).symm
  have hsf_wu : M.SameFace t_wu t_uv := by
    rw [← htri_step2]; exact (M.toMap.sameFace_faceStep_iterate t_uv 2).symm
  have htri_all : ∀ z : Fin M.F, M.SameFace z t_uv →
      M.SameEdge z t_uv ∨ M.SameEdge z t_vw ∨ M.SameEdge z t_wu := by
    intro z hz
    rcases hC.sameFace_iff_orbits.mp hz.symm with horb | horb
    · obtain ⟨r, hr, rfl⟩ := hC.exists_lt_faceLength_of_sameFaceOrbit horb
      rw [hfl3] at hr
      rcases r with _ | _ | _ | r
      · exact Or.inl (M.toMap.sameEdge_refl _)
      · rw [htri_step1]; exact Or.inr (Or.inl (M.toMap.sameEdge_refl _))
      · rw [htri_step2]; exact Or.inr (Or.inr (M.toMap.sameEdge_refl _))
      · omega
    · have horb' : M.SameFaceOrbit t_uv (M.t0 z) := hC.sameFaceOrbit_t0_iff.mp horb
      obtain ⟨r, hr, heq⟩ := hC.exists_lt_faceLength_of_sameFaceOrbit horb'
      rw [hfl3] at hr
      have hz_se : M.SameEdge z (M.t0 z) := M.toMap.sameEdge_t0 z
      rcases r with _ | _ | _ | r
      · exact Or.inl (hz_se.trans (by rw [← heq]; exact M.toMap.sameEdge_refl _))
      · rw [htri_step1] at heq; exact Or.inr (Or.inl (hz_se.trans (by rw [← heq])))
      · rw [htri_step2] at heq; exact Or.inr (Or.inr (hz_se.trans (by rw [← heq])))
      · omega
  { faceA := t_uv, faceB := t_uv, chord := ch
    faceB_eq_of_ne_two := fun _ => rfl
    faceA_ne_faceB_of_two := fun h => by simp [hports] at h
    port_in_faceA := fun p hp => by
      rcases hmem3 p hp with rfl | rfl | rfl
      · exact ⟨t_uv, M.toMap.sameFace_refl _, hlab_tuv⟩
      · exact ⟨t_vw, hsf_vw, hlab_tvw⟩
      · exact ⟨t_wu, hsf_wu, hlab_twu⟩
    port_in_faceB := fun p hp => by
      rcases hmem3 p hp with rfl | rfl | rfl
      · exact ⟨t_uv, M.toMap.sameFace_refl _, hlab_tuv⟩
      · exact ⟨t_vw, hsf_vw, hlab_tvw⟩
      · exact ⟨t_wu, hsf_wu, hlab_twu⟩
    chord_lab := fun a ha b hb hab => by
      rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
      all_goals try exact (hab rfl).elim
      · simp [ch, hlab_tuv, hlab_tuv0]
      · simp [ch, hvw.symm, hlab_twu0, hC.t0_t0, hlab_twu]
      · simp [ch, huv.symm, huw, hlab_tuv0, hC.t0_t0, hlab_tuv]
      · simp [ch, huv.symm, hlab_tvw, hlab_tvw0]
      · simp [ch, huw.symm, hvw.symm, hlab_twu, hlab_twu0]
      · simp [ch, huw.symm, hvw.symm, huv.symm, hlab_tvw0, hC.t0_t0, hlab_tvw]
    chord_t0 := fun a ha b hb hab => by
      rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
      all_goals try exact (hab rfl).elim
      · simp [ch, huv.symm, huw]
      · simp [ch, huw.symm, hvw.symm, hC.t0_t0]
      · simp [ch, huv.symm, huw, hC.t0_t0]
      · simp [ch, huv.symm, huw.symm, hvw.symm]
      · simp [ch, huw.symm, hvw.symm]
      · simp [ch, huw.symm, hvw.symm, huv.symm, hC.t0_t0]
    chord_sameFace_faceA := fun a ha b hb hab => by
      rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
      all_goals try exact (hab rfl).elim
      · simp [ch]; exact M.toMap.sameFace_refl _
      · simp [ch, hvw.symm]; exact (M.toMap.sameFace_t0 t_wu).symm.trans hsf_wu
      · simp [ch, huv.symm, huw]; exact (M.toMap.sameFace_t0 t_uv).symm
      · simp [ch, huv.symm]; exact hsf_vw
      · simp [ch, huw.symm, hvw.symm]; exact hsf_wu
      · simp [ch, huw.symm, hvw.symm, huv.symm]; exact (M.toMap.sameFace_t0 t_vw).symm.trans hsf_vw
    chord_t2_faceB_of_two := fun h => by simp [hports] at h
    chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' =>
      threeChord_sameEdge_iff t_uv t_vw t_wu hne_uv_vw hne_uv_wu hne_vw_wu huv huw hvw
        (hmem3 a ha) (hmem3 b hb) hab (hmem3 a' ha') (hmem3 b' hb') hab'
    tri_boundary := fun _ z hz => by
      have hpu : u ∈ c.ports := by rw [hports]; simp
      have hpv : v ∈ c.ports := by rw [hports]; simp
      have hpw : w ∈ c.ports := by rw [hports]; simp
      rcases htri_all z hz with h | h | h
      · exact ⟨u, hpu, v, hpv, huv, by simpa [ch] using h⟩
      · exact ⟨v, hpv, w, hpw, hvw, by simpa [ch, huv.symm] using h⟩
      · exact ⟨w, hpw, u, hpu, huw.symm, by simpa [ch, huw.symm, hvw.symm] using h⟩
    tri_t2_ne := fun _ a ha b hb hab => by
      have ht2_t0 : ∀ q : Fin M.F, ¬ M.SameFace (M.t2 q) t_uv →
          ¬ M.SameFace (M.t2 (M.t0 q)) t_uv := fun q hq h => by
        rw [← hC.t0_t2] at h; exact hq ((M.toMap.sameFace_t0 _).trans h)
      rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
      all_goals try exact (hab rfl).elim
      · simp [ch]; exact ht2_uv_ne
      · simp [ch, hvw.symm]; exact ht2_t0 t_wu ht2_wu_ne
      · simp [ch, huv.symm, huw]; exact ht2_t0 t_uv ht2_uv_ne
      · simp [ch, huv.symm]; exact ht2_vw_ne
      · simp [ch, huw.symm, hvw.symm]; exact ht2_wu_ne
      · simp [ch, huw.symm, hvw.symm, huv.symm]; exact ht2_t0 t_vw ht2_vw_ne }

private theorem threeChord_not_sameEdge {M : Map} {c : Cell} {u v w : ℕ}
    (hports : c.ports = [u, v, w]) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (t_uv t_vw t_wu z : Fin M.F)
    (huv_ne : ¬ M.SameEdge t_uv z) (hvw_ne : ¬ M.SameEdge t_vw z) (hwu_ne : ¬ M.SameEdge t_wu z)
    {a b : ℕ} (ha : a ∈ c.ports) (hb : b ∈ c.ports) (hab : a ≠ b) :
    ¬ M.SameEdge
      (if a = u then if b = v then t_uv else M.t0 t_wu
       else if a = v then if b = w then t_vw else M.t0 t_uv
       else if b = u then t_wu else M.t0 t_vw) z := by
  have hmem3 : ∀ x ∈ c.ports, x = u ∨ x = v ∨ x = w := fun x hx => by rw [hports] at hx; simpa using hx
  have hse_t0 : ∀ q : Fin M.F, ¬ M.SameEdge q z → ¬ M.SameEdge (M.t0 q) z := fun q hq h =>
    hq ((M.sameEdge_t0 q).trans h)
  rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
  all_goals try exact (hab rfl).elim
  · simp only [↓reduceIte]; exact huv_ne
  · simp only [hvw.symm, ↓reduceIte]; exact hse_t0 t_wu hwu_ne
  · simp only [huv.symm, huw, ↓reduceIte]; exact hse_t0 t_uv huv_ne
  · simp only [huv.symm, ↓reduceIte]; exact hvw_ne
  · simp only [huw.symm, hvw.symm, ↓reduceIte]; exact hwu_ne
  · simp only [huw.symm, hvw.symm, huv.symm, ↓reduceIte]; exact hse_t0 t_vw hvw_ne

/-! ## Refining a single non-vortex cell (with `SameFaceSide` preservation) -/

private structure SingleCellStep (M : BaseMap) (f : Fin M.F) (c : Cell) where
  M' : BaseMap
  hF : M.F ≤ M'.F
  valid : M'.IsValid
  euler : M'.eulerChar = M.eulerChar
  orient : M'.IsOrientable ↔ M.IsOrientable
  isNode_iff : ∀ v, M'.IsNode v ↔ M.IsNode v
  t0_old : ∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
    ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩
  t2_old : ∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
    ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩
  lab_old : ∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z
  sameEdge_old : ∀ u v : Fin M.F,
    M'.SameEdge ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameEdge u v
  sameVertex_old : ∀ u v : Fin M.F,
    M'.SameVertex ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameVertex u v
  ref : CellRefinement M'.toNodeMap c
  chord_not_sameEdge_old : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → ∀ u : Fin M.F,
    ¬ M'.SameEdge (ref.chord a b) ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩
  untouched_sameFace : ∀ u : Fin M.F, ¬ M.SameFace f u → ∀ v : Fin M.F,
    M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace u v
  untouched_faceStep : ∀ u : Fin M.F, ¬ M.SameFace f u →
    M'.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = ⟨(M.faceStep u).1, Nat.lt_of_lt_of_le (M.faceStep u).2 hF⟩
  untouched_mem : ∀ u : Fin M.F, ¬ M.SameFace f u → ∀ z : Fin M'.F,
    M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ z →
      ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace u w
  untouched_appears : ∀ u : Fin M.F, ¬ M.SameFace f u → ∀ ω,
    M.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω
  ref_ne_untouched : ∀ u : Fin M.F, ¬ M.SameFace f u →
    ¬ M'.SameFace ref.faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧
    ¬ M'.SameFace ref.faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩
  sfs_old_iff : ∀ (Γ : List (Fin M.F)) (a b : Fin M.F),
    M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
      ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔
    M.SameFaceSide Γ a b
  sfs_ref_faceA : ∀ (Γ : List (Fin M.F)),
    M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
      ref.faceA ⟨f.1, Nat.lt_of_lt_of_le f.2 hF⟩
  sfs_flag_to_old : ∀ (Γ : List (Fin M.F)) (z : Fin M'.F),
    ∃ u : Fin M.F,
      M'.SameFaceSide (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩)
        z ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧
      M'.lab z = M.lab u

private theorem threeAddEdge_sfs_aux {M : BaseMap} (hC : M.IsClosed) {f x₀ x₁ : Fin M.F}
    (hfx₀ : M.SameFace f x₀) (hx₀x₁ : M.SameFaceOrbit x₀ x₁) (hne₀₁ : x₀ ≠ x₁)
    (hsf1_n2 : (M.addEdge x₀ x₁).SameFace M.toMap.newFlag2 (M.toMap.oldFlag x₁))
    {y₁ y₂ : Fin (M.addEdge x₀ x₁).F}
    (hy₁y₂ : (M.addEdge x₀ x₁).SameFaceOrbit y₁ y₂) (hne1 : y₁ ≠ y₂)
    {z₂ z₀ : Fin ((M.addEdge x₀ x₁).addEdge y₁ y₂).F}
    (hz₂z₀ : ((M.addEdge x₀ x₁).addEdge y₁ y₂).SameFaceOrbit z₂ z₀) (hne2 : z₂ ≠ z₀)
    (hF_le : M.F ≤ (((M.addEdge x₀ x₁).addEdge y₁ y₂).addEdge z₂ z₀).F) :
    let M₁ := M.addEdge x₀ x₁
    let M₂ := M₁.addEdge y₁ y₂
    let M₃ := M₂.addEdge z₂ z₀
    (∀ (Γ : List (Fin M.F)) (a b : Fin M.F),
      M₃.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩)
        ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_le⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_le⟩ ↔
      M.SameFaceSide Γ a b) ∧
    (∀ (Γ : List (Fin M.F)),
      M₃.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩)
        (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) ⟨f.1, Nat.lt_of_lt_of_le f.2 hF_le⟩) ∧
    (∀ (Γ : List (Fin M.F)) (z : Fin M₃.F),
      ∃ u : Fin M.F,
        M₃.SameFaceSide (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 hF_le⟩)
          z ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_le⟩ ∧
        M₃.lab z = M.lab u) := by
  intro M₁ M₂ M₃
  have hC₁ : M₁.IsClosed := Map.addEdge_isClosed hC hx₀x₁ hne₀₁
  have hC₂ : M₂.IsClosed := Map.addEdge_isClosed hC₁ hy₁y₂ hne1
  have hcast : ∀ a : Fin M.F,
      M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag a)) =
        ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_le⟩ := fun _ => Fin.ext rfl
  have hmap3 : ∀ Γ : List (Fin M.F),
      ((Γ.map M.toMap.oldFlag).map M₁.toMap.oldFlag).map M₂.toMap.oldFlag =
        Γ.map (fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩) := fun Γ => by
    rw [List.map_map, List.map_map]; congr 1
  refine ⟨fun Γ a b => ?_, fun Γ => ?_, fun Γ z => ?_⟩
  · rw [← hmap3 Γ, ← hcast a, ← hcast b,
      addEdge_sameFaceSide_old_iff' hC₂ hz₂z₀ hne2,
      addEdge_sameFaceSide_old_iff' hC₁ hy₁y₂ hne1,
      addEdge_sameFaceSide_old_iff' hC hx₀x₁ hne₀₁]
  · rw [← hmap3 Γ, ← hcast f,
      addEdge_sameFaceSide_old_iff' hC₂ hz₂z₀ hne2,
      addEdge_sameFaceSide_old_iff' hC₁ hy₁y₂ hne1]
    exact sfs_trans (sameFace_to_sfs hsf1_n2)
      ((addEdge_sameFaceSide_old_iff' hC hx₀x₁ hne₀₁ Γ x₁ f).mpr
        (sameFace_to_sfs (hfx₀.trans (Map.IsClosed.sameFace_of_sameFaceOrbit hx₀x₁)).symm))
  · rw [← hmap3 Γ]
    obtain ⟨z2, hs3, hl3⟩ := addEdge_flag_to_old_sfs ((Γ.map M.toMap.oldFlag).map M₁.toMap.oldFlag) z
    obtain ⟨z1, hs2, hl2⟩ := addEdge_flag_to_old_sfs (Γ.map M.toMap.oldFlag) z2
    obtain ⟨z0, hs1, hl1⟩ := addEdge_flag_to_old_sfs Γ z1
    have hs2' := (addEdge_sameFaceSide_old_iff' hC₂ hz₂z₀ hne2 _ z2 (M₁.toMap.oldFlag z1)).mpr hs2
    have hs1' := (addEdge_sameFaceSide_old_iff' hC₂ hz₂z₀ hne2 _ (M₁.toMap.oldFlag z1)
      (M₁.toMap.oldFlag (M.toMap.oldFlag z0))).mpr
      ((addEdge_sameFaceSide_old_iff' hC₁ hy₁y₂ hne1 _ z1 (M.toMap.oldFlag z0)).mpr hs1)
    exact ⟨z0, hcast z0 ▸ sfs_trans hs3 (sfs_trans hs2' hs1'), hl3.trans (hl2.trans hl1)⟩

private theorem threeAddEdge_base_aux {M : BaseMap} (hC : M.IsClosed) {f x₀ x₁ : Fin M.F}
    (hx₀x₁ : M.SameFaceOrbit x₀ x₁) (hne₀₁ : x₀ ≠ x₁)
    {y₁ y₂ : Fin (M.addEdge x₀ x₁).F}
    (hy₁y₂ : (M.addEdge x₀ x₁).SameFaceOrbit y₁ y₂) (hne1 : y₁ ≠ y₂)
    {z₂ z₀ : Fin ((M.addEdge x₀ x₁).addEdge y₁ y₂).F}
    (hz₂z₀ : ((M.addEdge x₀ x₁).addEdge y₁ y₂).SameFaceOrbit z₂ z₀) (hne2 : z₂ ≠ z₀)
    (hF_le : M.F ≤ (((M.addEdge x₀ x₁).addEdge y₁ y₂).addEdge z₂ z₀).F)
    (hunt_step : ∀ z : Fin M.F, ¬ M.SameFace f z →
      ¬ M.SameFace x₀ z ∧ ¬ (M.addEdge x₀ x₁).SameFace y₁ (M.toMap.oldFlag z) ∧
      ¬ ((M.addEdge x₀ x₁).addEdge y₁ y₂).SameFace z₂ ((M.addEdge x₀ x₁).toMap.oldFlag (M.toMap.oldFlag z))) :
    let M₁ := M.addEdge x₀ x₁
    let M₂ := M₁.addEdge y₁ y₂
    let M₃ := M₂.addEdge z₂ z₀
    M₃.eulerChar = M.eulerChar ∧
    (M₃.IsOrientable ↔ M.IsOrientable) ∧
    (∀ a, M₃.IsNode a ↔ M.IsNode a) ∧
    (∀ z : Fin M.F, M₃.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ = ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF_le⟩) ∧
    (∀ z : Fin M.F, M₃.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ = ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF_le⟩) ∧
    (∀ z : Fin M.F, M₃.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ = M.lab z) ∧
    (∀ a b : Fin M.F, M₃.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_le⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_le⟩ ↔ M.SameEdge a b) ∧
    (∀ a b : Fin M.F, M₃.SameVertex ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_le⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_le⟩ ↔ M.SameVertex a b) ∧
    (∀ z : Fin M.F, ¬ M.SameFace f z → ∀ q : Fin M.F,
      M₃.SameFace ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ ⟨q.1, Nat.lt_of_lt_of_le q.2 hF_le⟩ ↔ M.SameFace z q) ∧
    (∀ z : Fin M.F, ¬ M.SameFace f z →
      M₃.faceStep ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ = ⟨(M.faceStep z).1, Nat.lt_of_lt_of_le (M.faceStep z).2 hF_le⟩) ∧
    (∀ z : Fin M.F, ¬ M.SameFace f z → ∀ q : Fin M₃.F,
      M₃.SameFace ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ q → ∃ w : Fin M.F, q = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF_le⟩ ∧ M.SameFace z w) ∧
    (∀ z : Fin M.F, ¬ M.SameFace f z → ∀ ω, M.AppearsAround z ω → M₃.AppearsAround ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ ω) := by
  intro M₁ M₂ M₃
  have hC₁ : M₁.IsClosed := Map.addEdge_isClosed hC hx₀x₁ hne₀₁
  have hC₂ : M₂.IsClosed := Map.addEdge_isClosed hC₁ hy₁y₂ hne1
  have hcast : ∀ a : Fin M.F,
      M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag a)) =
        ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_le⟩ := fun _ => Fin.ext rfl
  refine ⟨
    (Map.eulerChar_addEdge hC₂ hz₂z₀ hne2).trans ((Map.eulerChar_addEdge hC₁ hy₁y₂ hne1).trans (Map.eulerChar_addEdge hC hx₀x₁ hne₀₁)),
    (Map.isOrientable_addEdge_iff hC₂ hz₂z₀ hne2).trans ((Map.isOrientable_addEdge_iff hC₁ hy₁y₂ hne1).trans (Map.isOrientable_addEdge_iff hC hx₀x₁ hne₀₁)),
    fun a => (BaseMap.addEdge_isNode_iff M₂ z₂ z₀ a).trans ((BaseMap.addEdge_isNode_iff M₁ y₁ y₂ a).trans (BaseMap.addEdge_isNode_iff M x₀ x₁ a)),
    fun z => by
      rw [← hcast z, ← hcast (M.t0 z)]
      change M₂.toMap.extT0 (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z))) = _
      rw [Map.extT0_old]; congr 1
      change M₁.toMap.extT0 (M₁.toMap.oldFlag (M.toMap.oldFlag z)) = _
      rw [Map.extT0_old]; congr 1; exact M.toMap.extT0_old z,
    fun z => by
      rw [← hcast z, ← hcast (M.t2 z)]
      change M₂.toMap.extT2 (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z))) = _
      rw [Map.extT2_old]; congr 1
      change M₁.toMap.extT2 (M₁.toMap.oldFlag (M.toMap.oldFlag z)) = _
      rw [Map.extT2_old]; congr 1; exact M.toMap.extT2_old z,
    fun z => by
      rw [← hcast z, baseMap_addEdge_lab_old, baseMap_addEdge_lab_old, baseMap_addEdge_lab_old],
    fun a b => by
      rw [← hcast a, ← hcast b, map_addEdge_sameEdge_old_iff,
        map_addEdge_sameEdge_old_iff, map_addEdge_sameEdge_old_iff],
    fun a b => by
      rw [← hcast a, ← hcast b, Map.sameVertex_addEdge_old_iff hC₂ hz₂z₀ hne2,
        Map.sameVertex_addEdge_old_iff hC₁ hy₁y₂ hne1, Map.sameVertex_addEdge_old_iff hC hx₀x₁ hne₀₁],
    fun z hz q => by
      obtain ⟨h0, h1, h2⟩ := hunt_step z hz
      rw [← hcast z, ← hcast q, Map.addEdge_sameFace_untouched_iff hC₂ hz₂z₀ hne2 h2,
        Map.addEdge_sameFace_untouched_iff hC₁ hy₁y₂ hne1 h1, Map.addEdge_sameFace_untouched_iff hC hx₀x₁ hne₀₁ h0],
    fun z hz => by
      obtain ⟨h0, h1, h2⟩ := hunt_step z hz
      rw [← hcast z, ← hcast (M.faceStep z), Map.addEdge_faceStep_untouched hC₂ hz₂z₀ h2,
        Map.addEdge_faceStep_untouched hC₁ hy₁y₂ h1, Map.addEdge_faceStep_untouched hC hx₀x₁ h0],
    fun z hz q hq => by
      obtain ⟨h0, h1, h2⟩ := hunt_step z hz; rw [← hcast z] at hq
      obtain ⟨q₂, rfl, hq₂⟩ := map_addEdge_sameFace_untouched_mem hC₂ hz₂z₀ hne2 h2 hq
      obtain ⟨q₁, rfl, hq₁⟩ := map_addEdge_sameFace_untouched_mem hC₁ hy₁y₂ hne1 h1 hq₂
      obtain ⟨q₀, rfl, hq₀⟩ := map_addEdge_sameFace_untouched_mem hC hx₀x₁ hne₀₁ h0 hq₁
      exact ⟨q₀, hcast q₀, hq₀⟩,
    fun z hz ω hω => by
      obtain ⟨h0, h1, h2⟩ := hunt_step z hz; rw [← hcast z]
      exact BaseMap.addEdge_appearsAround_untouched hC₂ hz₂z₀ h2
        (BaseMap.addEdge_appearsAround_untouched hC₁ hy₁y₂ h1
          (BaseMap.addEdge_appearsAround_untouched hC hx₀x₁ h0 hω))⟩

/-- Refine a 3-terminal cell `[u, v, w]` inside its face `f`. -/
private theorem exists_refine_threePort {M : BaseMap} (hM : M.IsValid) {f : Fin M.F} {c : Cell}
    {u v w : ℕ} (hports : c.ports = [u, v, w]) (hnd : c.ports.Nodup) (happ : M.AppearsAround f c.ports) :
    Nonempty (SingleCellStep M f c) := by
  have hC := hM.isClosed
  rw [hports] at hnd happ
  have hnd' : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    exact ⟨hnd.1.1, hnd.1.2, hnd.2.1⟩
  rcases hnd' with ⟨huv, huw, hvw⟩
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ := happ
  let p0 := pos ⟨0, by simp⟩; let p1 := pos ⟨1, by simp⟩; let p2 := pos ⟨2, by simp⟩
  have hp01 : p0 < p1 := hmono (Fin.mk_lt_mk.mpr (by omega))
  have hp12 : p1 < p2 := hmono (Fin.mk_lt_mk.mpr (by omega))
  have hp2L : p2 < M.faceLength x := hlt ⟨2, by simp⟩
  let x₀ : Fin M.F := M.faceStep^[p0] x
  let x₁ : Fin M.F := M.faceStep^[p1] x
  let x₂ : Fin M.F := M.faceStep^[p2] x
  have hL₀ : M.faceLength x₀ = M.faceLength x :=
    hC.faceLength_eq_of_sameFace (M.toMap.sameFace_faceStep_iterate x p0)
  have hfx₀ : M.SameFace f x₀ := hfx.trans (M.toMap.sameFace_faceStep_iterate x p0)
  have hlab₀ : M.lab x₀ = some u := hlab ⟨0, by simp⟩
  have hlab₁ : M.lab x₁ = some v := hlab ⟨1, by simp⟩
  have hlab₂ : M.lab x₂ = some w := hlab ⟨2, by simp⟩
  let k₁ := p1 - p0; let k₂ := p2 - p1; let k₃ := M.faceLength x₀ - (p2 - p0)
  have hk₁_lt : k₁ < M.faceLength x₀ := by omega
  have hk₁_eq : M.faceStep^[k₁] x₀ = x₁ := by
    dsimp only [k₁, x₀, x₁]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp01)]
  have hk₁₂_eq : M.faceStep^[k₁ + k₂] x₀ = x₂ := by
    dsimp only [k₁, k₂, x₀, x₂]; rw [← Function.iterate_add_apply]; congr 1; omega
  have hx₀x₁ : M.SameFaceOrbit x₀ x₁ := ⟨k₁, hk₁_eq⟩
  have hne₀₁ : x₀ ≠ x₁ := fun h => huv (Option.some.inj (hlab₀.symm.trans (h ▸ hlab₁)))
  let M₁ := M.addEdge x₀ x₁
  have hV₁ : M₁.IsValid := BaseMap.addEdge_isValid hM hx₀x₁ hne₀₁
  have hC₁ : M₁.IsClosed := hV₁.isClosed
  obtain ⟨_, hsf1_n2, hne1_02⟩ := map_addEdge_new_faces hC hx₀x₁ hne₀₁
  let y₁ : Fin M₁.F := M.toMap.oldFlag x₁
  let y₂ : Fin M₁.F := M.toMap.oldFlag x₂
  let y₀ : Fin M₁.F := M.toMap.newFlag2
  have hright1 := Map.addEdge_faceStep_right hC hx₀x₁ hne₀₁ hk₁_lt hk₁_eq
  have hfl1 : M₁.faceLength y₁ = M.faceLength x₀ - k₁ + 1 :=
    (Map.faceLength_addEdge hC hx₀x₁ hne₀₁ hk₁_lt hk₁_eq).2
  have hy₁_to_y₂ : M₁.faceStep^[k₂] y₁ = y₂ := by
    have h := hright1.1 k₂ (by omega); simpa only [M₁, y₁, y₂, hk₁₂_eq] using h
  have hy₁_to_y₀ : M₁.faceStep^[k₂ + k₃] y₁ = y₀ := by
    have heq : M.faceLength x₀ - k₁ = k₂ + k₃ := by
      have hp2L₀ : p2 < M.faceLength x₀ := hL₀.symm ▸ hp2L
      dsimp only [k₁, k₂, k₃]; omega
    exact heq ▸ hright1.2
  have hlab1_y₁ : M₁.lab y₁ = some v := (baseMap_addEdge_lab_old x₀ x₁ x₁).trans hlab₁
  have hlab1_y₂ : M₁.lab y₂ = some w := (baseMap_addEdge_lab_old x₀ x₁ x₂).trans hlab₂
  have hlab1_y₀ : M₁.lab y₀ = some u := (baseMap_addEdge_lab_new2 x₀ x₁).trans hlab₀
  have hy₁y₂ : M₁.SameFaceOrbit y₁ y₂ := ⟨k₂, hy₁_to_y₂⟩
  have hne1_y₁y₂ : y₁ ≠ y₂ := fun h => hvw (Option.some.inj (hlab1_y₁.symm.trans (h ▸ hlab1_y₂)))
  have hk₂_lt1 : k₂ < M₁.faceLength y₁ := by omega
  let M₂ := M₁.addEdge y₁ y₂
  have hV₂ : M₂.IsValid := BaseMap.addEdge_isValid hV₁ hy₁y₂ hne1_y₁y₂
  have hC₂ : M₂.IsClosed := hV₂.isClosed
  obtain ⟨_, hsf2_n2, hne2_02⟩ := map_addEdge_new_faces hC₁ hy₁y₂ hne1_y₁y₂
  let z₂ : Fin M₂.F := M₁.toMap.oldFlag y₂
  let z₀ : Fin M₂.F := M₁.toMap.oldFlag y₀
  have hright2 := Map.addEdge_faceStep_right hC₁ hy₁y₂ hne1_y₁y₂ hk₂_lt1 hy₁_to_y₂
  have hfl2 : M₂.faceLength z₂ = M₁.faceLength y₁ - k₂ + 1 :=
    (Map.faceLength_addEdge hC₁ hy₁y₂ hne1_y₁y₂ hk₂_lt1 hy₁_to_y₂).2
  have hz₂_to_z₀ : M₂.faceStep^[k₃] z₂ = z₀ := by
    have h := hright2.1 k₃ (by omega); simpa only [M₂, z₂, z₀, hy₁_to_y₀] using h
  have hz₂_to_n2 : M₂.faceStep^[k₃ + 1] z₂ = M₁.toMap.newFlag2 := by
    have heq : M₁.faceLength y₁ - k₂ = k₃ + 1 := by
      have hp2L₀ : p2 < M.faceLength x₀ := hL₀.symm ▸ hp2L
      rw [hfl1]; dsimp only [k₁, k₂, k₃]; omega
    exact heq ▸ hright2.2
  have hlab2_z₂ : M₂.lab z₂ = some w := (baseMap_addEdge_lab_old y₁ y₂ y₂).trans hlab1_y₂
  have hlab2_z₀ : M₂.lab z₀ = some u := (baseMap_addEdge_lab_old y₁ y₂ y₀).trans hlab1_y₀
  have hz₂z₀ : M₂.SameFaceOrbit z₂ z₀ := ⟨k₃, hz₂_to_z₀⟩
  have hne2_z₂z₀ : z₂ ≠ z₀ := fun h => huw.symm (Option.some.inj (hlab2_z₂.symm.trans (h ▸ hlab2_z₀)))
  have hk₃_lt2 : k₃ < M₂.faceLength z₂ := by omega
  let M₃ := M₂.addEdge z₂ z₀
  have hV₃ : M₃.IsValid := BaseMap.addEdge_isValid hV₂ hz₂z₀ hne2_z₂z₀
  have hC₃ : M₃.IsClosed := hV₃.isClosed
  obtain ⟨_, hsf3_n2, hne3_02⟩ := map_addEdge_new_faces hC₂ hz₂z₀ hne2_z₂z₀
  have hright3 := Map.addEdge_faceStep_right hC₂ hz₂z₀ hne2_z₂z₀ hk₃_lt2 hz₂_to_z₀
  have hfl3 : M₃.faceLength (M₂.toMap.oldFlag z₀) = 3 := by
    have h := (Map.faceLength_addEdge hC₂ hz₂z₀ hne2_z₂z₀ hk₃_lt2 hz₂_to_z₀).2
    change M₃.faceLength (M₂.toMap.oldFlag z₀) = M₂.faceLength z₂ - k₃ + 1 at h
    rw [hfl2, hfl1] at h; have hp2L₀ : p2 < M.faceLength x₀ := hL₀.symm ▸ hp2L
    dsimp only [k₁, k₂, k₃] at h ⊢; omega
  let t_uv : Fin M₃.F := M₂.toMap.oldFlag z₀
  let t_vw : Fin M₃.F := M₂.toMap.oldFlag M₁.toMap.newFlag2
  let t_wu : Fin M₃.F := M₂.toMap.newFlag2
  have htri_step1 : M₃.faceStep^[1] t_uv = t_vw := by
    have h := hright3.1 1 (by omega); simpa only [M₃, t_uv, t_vw, hz₂_to_n2] using h
  have htri_step2 : M₃.faceStep^[2] t_uv = t_wu := by
    have heq : M₂.faceLength z₂ - k₃ = 2 := by
      have hp2L₀ : p2 < M.faceLength x₀ := hL₀.symm ▸ hp2L
      rw [hfl2, hfl1]; dsimp only [k₁, k₂, k₃]; omega
    exact heq ▸ hright3.2
  have hlab_tuv : M₃.lab t_uv = some u := (baseMap_addEdge_lab_old z₂ z₀ z₀).trans hlab2_z₀
  have hlab_tvw : M₃.lab t_vw = some v :=
    (baseMap_addEdge_lab_old z₂ z₀ M₁.toMap.newFlag2).trans ((baseMap_addEdge_lab_new2 y₁ y₂).trans hlab1_y₁)
  have hlab_twu : M₃.lab t_wu = some w := (baseMap_addEdge_lab_new2 z₂ z₀).trans hlab2_z₂
  have hlab_tuv0 : M₃.lab (M₃.t0 t_uv) = some v := by
    have ht0 : M₃.t0 t_uv = M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag3) := by
      change M₂.toMap.extT0 (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) = _
      rw [Map.extT0_old]; congr 1
      change M₁.toMap.extT0 (M₁.toMap.oldFlag M.toMap.newFlag2) = _
      rw [Map.extT0_old]; congr 1; exact M.toMap.extT0_new2
    rw [ht0, baseMap_addEdge_lab_old, baseMap_addEdge_lab_old, baseMap_addEdge_lab_new3, hlab₁]
  have hlab_tvw0 : M₃.lab (M₃.t0 t_vw) = some w := by
    have ht0 : M₃.t0 t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag3 := by
      change M₂.toMap.extT0 (M₂.toMap.oldFlag M₁.toMap.newFlag2) = _
      rw [Map.extT0_old]; congr 1; exact M₁.toMap.extT0_new2
    rw [ht0, baseMap_addEdge_lab_old, baseMap_addEdge_lab_new3, hlab1_y₂]
  have hlab_twu0 : M₃.lab (M₃.t0 t_wu) = some u := by
    rw [show M₃.t0 t_wu = M₂.toMap.newFlag3 from M₂.toMap.extT0_new2,
      baseMap_addEdge_lab_new3, hlab2_z₀]
  have hne_uv_vw : ¬ M₃.SameEdge t_uv t_vw := by
    rw [show t_uv = M₂.toMap.oldFlag z₀ from rfl, show t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag2 from rfl,
        map_addEdge_sameEdge_old_iff]
    intro h; exact map_addEdge_not_sameEdge_new_old y₁ y₂ (by simp [Map.newFlag2]) y₀ h.symm
  have hne_uv_wu : ¬ M₃.SameEdge t_uv t_wu := fun h =>
    map_addEdge_not_sameEdge_new_old z₂ z₀ (by dsimp only [t_wu]; simp [Map.newFlag2]) z₀ h.symm
  have hne_vw_wu : ¬ M₃.SameEdge t_vw t_wu := fun h =>
    map_addEdge_not_sameEdge_new_old z₂ z₀ (by dsimp only [t_wu]; simp [Map.newFlag2]) M₁.toMap.newFlag2 h.symm
  have ht2_uv_ne : ¬ M₃.SameFace (M₃.t2 t_uv) t_uv := by
    have ht2 : M₃.t2 t_uv = M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag0) := by
      change M₂.toMap.extT2 (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) = _
      rw [Map.extT2_old]; congr 1
      change M₁.toMap.extT2 (M₁.toMap.oldFlag M.toMap.newFlag2) = _
      rw [Map.extT2_old]; congr 1; exact M.toMap.extT2_new2
    rw [ht2]
    have h1 : ¬ M₁.SameFace y₁ M.toMap.newFlag0 := fun h => hne1_02 (hsf1_n2.trans h).symm
    have h2 : ¬ M₂.SameFace z₂ (M₁.toMap.oldFlag M.toMap.newFlag0) :=
      (Map.addEdge_not_sameFace_split_untouched hC₁ hy₁y₂ hne1_y₁y₂ h1).2
    exact fun h => (Map.addEdge_not_sameFace_split_untouched hC₂ hz₂z₀ hne2_z₂z₀ h2).2 h.symm
  have ht2_vw_ne : ¬ M₃.SameFace (M₃.t2 t_vw) t_uv := by
    have ht2 : M₃.t2 t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag0 := by
      change M₂.toMap.extT2 (M₂.toMap.oldFlag M₁.toMap.newFlag2) = _
      rw [Map.extT2_old]; congr 1; exact M₁.toMap.extT2_new2
    rw [ht2]
    have h2 : ¬ M₂.SameFace z₂ M₁.toMap.newFlag0 := fun h => hne2_02 (hsf2_n2.trans h).symm
    exact fun h => (Map.addEdge_not_sameFace_split_untouched hC₂ hz₂z₀ hne2_z₂z₀ h2).2 h.symm
  have ht2_wu_ne : ¬ M₃.SameFace (M₃.t2 t_wu) t_uv := by
    rw [show M₃.t2 t_wu = M₂.toMap.newFlag0 from M₂.toMap.extT2_new2]
    exact fun h => hne3_02 (h.trans hsf3_n2.symm)
  have hF_le : M.F ≤ M₃.F := by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; omega
  have hcast : ∀ a : Fin M.F,
      M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag a)) =
        ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_le⟩ := fun _ => Fin.ext rfl
  have hunt_step : ∀ z : Fin M.F, ¬ M.SameFace f z →
      ¬ M.SameFace x₀ z ∧ ¬ M₁.SameFace y₁ (M.toMap.oldFlag z) ∧
      ¬ M₂.SameFace z₂ (M₁.toMap.oldFlag (M.toMap.oldFlag z)) := by
    intro z hz
    have h0 : ¬ M.SameFace x₀ z := fun h => hz (hfx₀.trans h)
    have h1 : ¬ M₁.SameFace y₁ (M.toMap.oldFlag z) :=
      (Map.addEdge_not_sameFace_split_untouched hC hx₀x₁ hne₀₁ h0).2
    have h2 : ¬ M₂.SameFace z₂ (M₁.toMap.oldFlag (M.toMap.oldFlag z)) :=
      (Map.addEdge_not_sameFace_split_untouched hC₁ hy₁y₂ hne1_y₁y₂ h1).2
    exact ⟨h0, h1, h2⟩
  let ref3 : CellRefinement M₃.toNodeMap c :=
    mkThreePortCellRef hC₃ hports huv huw hvw t_uv t_vw t_wu hfl3 htri_step1 htri_step2
      hlab_tuv hlab_tvw hlab_twu hlab_tuv0 hlab_tvw0 hlab_twu0
      hne_uv_vw hne_uv_wu hne_vw_wu ht2_uv_ne ht2_vw_ne ht2_wu_ne
  have hch_ne_old : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → ∀ z : Fin M.F,
      ¬ M₃.SameEdge (ref3.chord a b) ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := by
    intro a ha b hb hab z
    have huv_ne : ¬ M₃.SameEdge t_uv ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := by
      rw [← hcast z]; change ¬ M₃.SameEdge (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) _
      rw [map_addEdge_sameEdge_old_iff, map_addEdge_sameEdge_old_iff]
      exact map_addEdge_not_sameEdge_new_old x₀ x₁ (by simp [Map.newFlag2]) z
    have hvw_ne : ¬ M₃.SameEdge t_vw ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := by
      rw [← hcast z]; change ¬ M₃.SameEdge (M₂.toMap.oldFlag M₁.toMap.newFlag2) _
      rw [map_addEdge_sameEdge_old_iff]
      exact map_addEdge_not_sameEdge_new_old y₁ y₂ (by simp [Map.newFlag2]) (M.toMap.oldFlag z)
    have hwu_ne : ¬ M₃.SameEdge t_wu ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := by
      rw [← hcast z]
      exact map_addEdge_not_sameEdge_new_old z₂ z₀ (by dsimp only [t_wu]; simp [Map.newFlag2])
        (M₁.toMap.oldFlag (M.toMap.oldFlag z))
    exact threeChord_not_sameEdge hports huv huw hvw t_uv t_vw t_wu
      ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ huv_ne hvw_ne hwu_ne ha hb hab
  have href_ne_unt : ∀ z : Fin M.F, ¬ M.SameFace f z →
      ¬ M₃.SameFace t_uv ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := by
    intro z hz; obtain ⟨_, _, h2⟩ := hunt_step z hz; rw [← hcast z]
    exact (Map.addEdge_not_sameFace_split_untouched hC₂ hz₂z₀ hne2_z₂z₀ h2).2
  obtain ⟨hs_old, hs_ref, hs_flag⟩ :=
    threeAddEdge_sfs_aux hC hfx₀ hx₀x₁ hne₀₁ hsf1_n2 hy₁y₂ hne1_y₁y₂ hz₂z₀ hne2_z₂z₀ hF_le
  obtain ⟨hb_eu, hb_or, hb_nd, hb_t0, hb_t2, hb_lab, hb_se, hb_sv, hb_usf, hb_ufs, hb_umem, hb_uapp⟩ :=
    threeAddEdge_base_aux hC hx₀x₁ hne₀₁ hy₁y₂ hne1_y₁y₂ hz₂z₀ hne2_z₂z₀ hF_le hunt_step
  exact ⟨{
    M' := M₃, hF := hF_le, valid := hV₃
    euler := hb_eu, orient := hb_or, isNode_iff := hb_nd
    t0_old := hb_t0, t2_old := hb_t2, lab_old := hb_lab
    sameEdge_old := hb_se, sameVertex_old := hb_sv
    ref := ref3, chord_not_sameEdge_old := hch_ne_old
    untouched_sameFace := hb_usf, untouched_faceStep := hb_ufs
    untouched_mem := hb_umem, untouched_appears := hb_uapp
    ref_ne_untouched := fun z hz => ⟨href_ne_unt z hz, href_ne_unt z hz⟩
    sfs_old_iff := hs_old, sfs_ref_faceA := hs_ref, sfs_flag_to_old := hs_flag }⟩

/-- Refine one non-vortex cell (`c.ports.length ≤ 3`) inside its face `f`. -/
private theorem exists_refine_ordinaryCell {M : BaseMap} (hM : M.IsValid) {f : Fin M.F} {c : Cell}
    (hnd : c.ports.Nodup) (hlen : c.ports.length ≤ 3) (happ : M.AppearsAround f c.ports) :
    Nonempty (SingleCellStep M f c) := by
  have hC := hM.isClosed
  rcases hports : c.ports with _ | ⟨u, rest⟩
  · exact ⟨{
      M' := M, hF := le_rfl, valid := hM, euler := rfl, orient := Iff.rfl, isNode_iff := fun _ => Iff.rfl
      t0_old := fun _ => rfl, t2_old := fun _ => rfl, lab_old := fun _ => rfl
      sameEdge_old := fun _ _ => Iff.rfl, sameVertex_old := fun _ _ => Iff.rfl
      ref := {
        faceA := f, faceB := f, chord := fun _ _ => f
        faceB_eq_of_ne_two := fun _ => rfl
        faceA_ne_faceB_of_two := fun h => by simp [hports] at h
        port_in_faceA := fun _ hp => by simp [hports] at hp
        port_in_faceB := fun _ hp => by simp [hports] at hp
        chord_lab := fun _ ha => by simp [hports] at ha
        chord_t0 := fun _ ha => by simp [hports] at ha
        chord_sameFace_faceA := fun _ ha => by simp [hports] at ha
        chord_t2_faceB_of_two := fun h => by simp [hports] at h
        chord_sameEdge_iff := fun _ ha => by simp [hports] at ha
        tri_boundary := fun h => by simp [hports] at h
        tri_t2_ne := fun h => by simp [hports] at h }
      chord_not_sameEdge_old := fun _ ha => by simp [hports] at ha
      untouched_sameFace := fun _ _ _ => Iff.rfl
      untouched_faceStep := fun _ _ => rfl
      untouched_mem := fun _ _ z hz => ⟨z, rfl, hz⟩
      untouched_appears := fun _ _ _ h => h
      ref_ne_untouched := fun u hu => ⟨hu, hu⟩
      sfs_old_iff := fun Γ a b => by simp [List.map_id']
      sfs_ref_faceA := fun Γ => by simp [List.map_id']; exact Relation.EqvGen.refl _
      sfs_flag_to_old := fun Γ z => ⟨z, by simp [List.map_id']; exact Relation.EqvGen.refl _, rfl⟩ }⟩
  · rcases rest with _ | ⟨v, rest'⟩
    · obtain ⟨x, hfx, pos, _, _, hlab⟩ := happ
      have hxu : M.lab (M.faceStep^[pos ⟨0, by simp [hports]⟩] x) = some u := by
        simpa [hports] using hlab ⟨0, by simp [hports]⟩
      have hsf_u : M.SameFace (M.faceStep^[pos ⟨0, by simp [hports]⟩] x) f :=
        (hfx.trans (M.toMap.sameFace_faceStep_iterate x _)).symm
      exact ⟨{
        M' := M, hF := le_rfl, valid := hM, euler := rfl, orient := Iff.rfl, isNode_iff := fun _ => Iff.rfl
        t0_old := fun _ => rfl, t2_old := fun _ => rfl, lab_old := fun _ => rfl
        sameEdge_old := fun _ _ => Iff.rfl, sameVertex_old := fun _ _ => Iff.rfl
        ref := {
          faceA := f, faceB := f, chord := fun _ _ => f
          faceB_eq_of_ne_two := fun _ => rfl
          faceA_ne_faceB_of_two := fun h => by simp [hports] at h
          port_in_faceA := fun p hp => by
            rw [hports, List.mem_singleton] at hp; subst hp; exact ⟨_, hsf_u, hxu⟩
          port_in_faceB := fun p hp => by
            rw [hports, List.mem_singleton] at hp; subst hp; exact ⟨_, hsf_u, hxu⟩
          chord_lab := fun a ha b hb hab => by
            rw [hports, List.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim
          chord_t0 := fun a ha b hb hab => by
            rw [hports, List.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim
          chord_sameFace_faceA := fun a ha b hb hab => by
            rw [hports, List.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim
          chord_t2_faceB_of_two := fun h => by simp [hports] at h
          chord_sameEdge_iff := fun a ha b hb hab => by
            rw [hports, List.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim
          tri_boundary := fun h => by simp [hports] at h
          tri_t2_ne := fun h => by simp [hports] at h }
        chord_not_sameEdge_old := fun a ha b hb hab => by
          rw [hports, List.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim
        untouched_sameFace := fun _ _ _ => Iff.rfl
        untouched_faceStep := fun _ _ => rfl
        untouched_mem := fun _ _ z hz => ⟨z, rfl, hz⟩
        untouched_appears := fun _ _ _ h => h
        ref_ne_untouched := fun u hu => ⟨hu, hu⟩
        sfs_old_iff := fun Γ a b => by simp [List.map_id']
        sfs_ref_faceA := fun Γ => by simp [List.map_id']; exact Relation.EqvGen.refl _
        sfs_flag_to_old := fun Γ z => ⟨z, by simp [List.map_id']; exact Relation.EqvGen.refl _, rfl⟩ }⟩
    · rcases rest' with _ | ⟨w, rest''⟩
      · have huv : u ≠ v := by simpa [hports] using hnd
        rw [hports] at happ
        obtain ⟨x, hfx, pos, hmono, _, hlab⟩ := happ
        let x₀ : Fin M.F := M.faceStep^[pos ⟨0, by simp⟩] x
        let x₁ : Fin M.F := M.faceStep^[pos ⟨1, by simp⟩] x
        have hp01 : pos ⟨0, by simp⟩ < pos ⟨1, by simp⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
        have hfx₀ : M.SameFace f x₀ := hfx.trans (M.toMap.sameFace_faceStep_iterate x _)
        have hx₀x₁ : M.SameFaceOrbit x₀ x₁ :=
          ⟨pos ⟨1, by simp⟩ - pos ⟨0, by simp⟩, by
            dsimp only [x₀, x₁]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp01)]⟩
        have hlab₀ : M.lab x₀ = some u := hlab ⟨0, by simp⟩
        have hlab₁ : M.lab x₁ = some v := hlab ⟨1, by simp⟩
        have hne₀₁ : x₀ ≠ x₁ := fun h => huv (Option.some.inj (hlab₀.symm.trans (h ▸ hlab₁)))
        let M₁ := M.addEdge x₀ x₁
        have hV₁ : M₁.IsValid := BaseMap.addEdge_isValid hM hx₀x₁ hne₀₁
        obtain ⟨hsf0x, _, hne02⟩ := map_addEdge_new_faces hC hx₀x₁ hne₀₁
        let ch : ℕ → ℕ → Fin M₁.F := fun a _ => if a = u then M.toMap.newFlag0 else M.toMap.newFlag1
        have hlab_n0 : M₁.lab M.toMap.newFlag0 = some u := (baseMap_addEdge_lab_new0 x₀ x₁).trans hlab₀
        have hlab_n1 : M₁.lab M.toMap.newFlag1 = some v := (baseMap_addEdge_lab_new1 x₀ x₁).trans hlab₁
        have hlab_n2 : M₁.lab M.toMap.newFlag2 = some u := (baseMap_addEdge_lab_new2 x₀ x₁).trans hlab₀
        have hlab_n3 : M₁.lab M.toMap.newFlag3 = some v := (baseMap_addEdge_lab_new3 x₀ x₁).trans hlab₁
        have hmem2 : ∀ a ∈ c.ports, a = u ∨ a = v := fun a ha => by rw [hports] at ha; simpa using ha
        refine ⟨{
          M' := M₁, hF := by dsimp [M₁, BaseMap.addEdge, Map.addEdge]; omega
          valid := hV₁, euler := Map.eulerChar_addEdge hC hx₀x₁ hne₀₁
          orient := Map.isOrientable_addEdge_iff hC hx₀x₁ hne₀₁
          isNode_iff := BaseMap.addEdge_isNode_iff M x₀ x₁
          t0_old := fun z => M.toMap.extT0_old z, t2_old := fun z => M.toMap.extT2_old z
          lab_old := fun z => baseMap_addEdge_lab_old x₀ x₁ z
          sameEdge_old := fun a b => map_addEdge_sameEdge_old_iff x₀ x₁ a b
          sameVertex_old := fun _ _ => Map.sameVertex_addEdge_old_iff hC hx₀x₁ hne₀₁
          ref := {
            faceA := M.toMap.newFlag0, faceB := M.toMap.newFlag2, chord := ch
            faceB_eq_of_ne_two := fun h => by simp [hports] at h
            faceA_ne_faceB_of_two := fun _ => hne02
            port_in_faceA := fun p hp => by
              rcases hmem2 p hp with rfl | rfl
              · exact ⟨M.toMap.newFlag0, M₁.toMap.sameFace_refl _, hlab_n0⟩
              · exact ⟨M.toMap.newFlag1, by
                  rw [← show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0]
                  exact (M₁.toMap.sameFace_t0 M.toMap.newFlag0).symm, hlab_n1⟩
            port_in_faceB := fun p hp => by
              rcases hmem2 p hp with rfl | rfl
              · exact ⟨M.toMap.newFlag2, M₁.toMap.sameFace_refl _, hlab_n2⟩
              · exact ⟨M.toMap.newFlag3, by
                  rw [← show M₁.t0 M.toMap.newFlag2 = M.toMap.newFlag3 from M.toMap.extT0_new2]
                  exact (M₁.toMap.sameFace_t0 M.toMap.newFlag2).symm, hlab_n3⟩
            chord_lab := fun a ha b hb hab => by
              rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
              · exact (hab rfl).elim
              · simp [ch, hlab_n0, show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0, hlab_n1]
              · simp [ch, huv.symm, hlab_n1, show M₁.t0 M.toMap.newFlag1 = M.toMap.newFlag0 from M.toMap.extT0_new1, hlab_n0]
              · exact (hab rfl).elim
            chord_t0 := fun a ha b hb hab => by
              rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
              · exact (hab rfl).elim
              · simp [ch, huv.symm]; exact M.toMap.extT0_new0
              · simp [ch, huv.symm]; exact M.toMap.extT0_new1
              · exact (hab rfl).elim
            chord_sameFace_faceA := fun a ha b hb hab => by
              rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
              · exact (hab rfl).elim
              · simp [ch]; exact M₁.toMap.sameFace_refl _
              · simp [ch, huv.symm]
                rw [← show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0]
                exact (M₁.toMap.sameFace_t0 M.toMap.newFlag0).symm
              · exact (hab rfl).elim
            chord_t2_faceB_of_two := fun _ a ha b hb hab => by
              rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
              · exact (hab rfl).elim
              · simp [ch]; rw [show M₁.t2 M.toMap.newFlag0 = M.toMap.newFlag2 from M.toMap.extT2_new0]
                exact M₁.toMap.sameFace_refl _
              · simp [ch, huv.symm]
                rw [show M₁.t2 M.toMap.newFlag1 = M.toMap.newFlag3 from M.toMap.extT2_new1]
                rw [← show M₁.t0 M.toMap.newFlag2 = M.toMap.newFlag3 from M.toMap.extT0_new2]
                exact (M₁.toMap.sameFace_t0 M.toMap.newFlag2).symm
              · exact (hab rfl).elim
            chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
              rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl <;>
                rcases hmem2 a' ha' with rfl | rfl <;> rcases hmem2 b' hb' with rfl | rfl
              all_goals try exact (hab rfl).elim
              all_goals try exact (hab' rfl).elim
              · simp [ch, M₁.toMap.sameEdge_refl]
              · simp [ch, huv.symm]
                rw [← show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0]
                exact M₁.toMap.sameEdge_t0 _
              · simp [ch, huv.symm]
                rw [← show M₁.t0 M.toMap.newFlag1 = M.toMap.newFlag0 from M.toMap.extT0_new1]
                exact M₁.toMap.sameEdge_t0 _
              · simp [ch, huv.symm, M₁.toMap.sameEdge_refl]
            tri_boundary := fun h => by simp [hports] at h
            tri_t2_ne := fun h => by simp [hports] at h }
          chord_not_sameEdge_old := fun a ha b hb hab z => by
            apply map_addEdge_not_sameEdge_new_old x₀ x₁ _ z
            dsimp only [ch]; split_ifs <;> simp [Map.newFlag0, Map.newFlag1]
          untouched_sameFace := fun z hz q =>
            Map.addEdge_sameFace_untouched_iff hC hx₀x₁ hne₀₁ (fun h => hz (hfx₀.trans h)) q
          untouched_faceStep := fun z hz =>
            Map.addEdge_faceStep_untouched hC hx₀x₁ (fun h => hz (hfx₀.trans h))
          untouched_mem := fun z hz q hq =>
            map_addEdge_sameFace_untouched_mem hC hx₀x₁ hne₀₁ (fun h => hz (hfx₀.trans h)) hq
          untouched_appears := fun z hz ω hω =>
            BaseMap.addEdge_appearsAround_untouched hC hx₀x₁ (fun h => hz (hfx₀.trans h)) hω
          ref_ne_untouched := fun z hz =>
            map_addEdge_not_sameFace_new_untouched hC hx₀x₁ hne₀₁ (fun h => hz (hfx₀.trans h))
          sfs_old_iff := fun Γ a b => addEdge_sameFaceSide_old_iff' hC hx₀x₁ hne₀₁ Γ a b
          sfs_ref_faceA := fun Γ => sfs_trans (sameFace_to_sfs hsf0x)
            ((addEdge_sameFaceSide_old_iff' hC hx₀x₁ hne₀₁ Γ x₀ f).mpr (sameFace_to_sfs hfx₀.symm))
          sfs_flag_to_old := fun Γ z => addEdge_flag_to_old_sfs Γ z }⟩
      · have hnil : rest'' = [] := by
          rw [hports] at hlen; simp at hlen; exact List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        exact exists_refine_threePort hM hports hnd happ

/-! ## Folding `exists_refine_ordinaryCell` over a list of non-vortex cells -/

/-- Specification of refining a list `cs` of non-vortex cells occupying pairwise distinct faces of
`M`. -/
public structure MultiCellStep (M : BaseMap) (cs : List Cell) where
  M' : BaseMap
  hF : M.F ≤ M'.F
  valid : M'.IsValid
  euler : M'.eulerChar = M.eulerChar
  orient : M'.IsOrientable ↔ M.IsOrientable
  isNode_iff : ∀ v, M'.IsNode v ↔ M.IsNode v
  t0_old : ∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
    ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩
  t2_old : ∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
    ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩
  lab_old : ∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z
  sameEdge_old : ∀ u v : Fin M.F,
    M'.SameEdge ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameEdge u v
  sameVertex_old : ∀ u v : Fin M.F,
    M'.SameVertex ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameVertex u v
  refs : ∀ k : Fin cs.length, CellRefinement M'.toNodeMap cs[k]
  chord_not_sameEdge_old : ∀ k : Fin cs.length,
    ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b → ∀ u : Fin M.F,
      ¬ M'.SameEdge ((refs k).chord a b) ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩
  chords_disjoint : ∀ i j : Fin cs.length, i ≠ j →
    ∀ a ∈ cs[i].ports, ∀ b ∈ cs[i].ports, a ≠ b →
    ∀ a' ∈ cs[j].ports, ∀ b' ∈ cs[j].ports, a' ≠ b' →
      ¬ M'.SameEdge ((refs i).chord a b) ((refs j).chord a' b')
  faces_disjoint : ∀ i j : Fin cs.length, i ≠ j →
    ¬ M'.SameFace (refs i).faceA (refs j).faceA ∧
    ¬ M'.SameFace (refs i).faceA (refs j).faceB ∧
    ¬ M'.SameFace (refs i).faceB (refs j).faceA ∧
    ¬ M'.SameFace (refs i).faceB (refs j).faceB
  untouched_sameFace : ∀ u : Fin M.F,
    (∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u) →
    ∀ v : Fin M.F,
      M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace u v
  untouched_faceStep : ∀ u : Fin M.F,
    (∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u) →
    M'.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = ⟨(M.faceStep u).1, Nat.lt_of_lt_of_le (M.faceStep u).2 hF⟩
  untouched_mem : ∀ u : Fin M.F,
    (∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u) →
    ∀ z : Fin M'.F,
      M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ z →
        ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace u w
  untouched_appears : ∀ u : Fin M.F,
    (∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u) →
    ∀ ω, M.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω
  refs_ne_untouched : ∀ k : Fin cs.length, ∀ u : Fin M.F,
    (∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u) →
    ¬ M'.SameFace (refs k).faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧
    ¬ M'.SameFace (refs k).faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩

/-- Extension of `MultiCellStep` that also records `SameFaceSide` preservation for every old flag
list `Γ`, keeping every refined cell's `faceA` on the same side of `Γ` as its original face. -/
public structure MultiCellStepSfs (M : BaseMap) (cs : List Cell) where
  ms : MultiCellStep M cs
  sfs_old_iff : ∀ (Γ : List (Fin M.F)) (a b : Fin M.F),
    ms.M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 ms.hF⟩)
      ⟨a.1, Nat.lt_of_lt_of_le a.2 ms.hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 ms.hF⟩ ↔
    M.SameFaceSide Γ a b
  sfs_ref_faceA : ∀ (Γ : List (Fin M.F)) (k : Fin cs.length) (hf : cs[k].face < M.F),
    ms.M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 ms.hF⟩)
      (ms.refs k).faceA ⟨cs[k].face, Nat.lt_of_lt_of_le hf ms.hF⟩
  sfs_flag_to_old : ∀ (Γ : List (Fin M.F)) (z : Fin ms.M'.F),
    ∃ u : Fin M.F,
      ms.M'.SameFaceSide (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 ms.hF⟩)
        z ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ ∧
      ms.M'.lab z = M.lab u

/-- Refine a list of non-vortex cells (`≤ 3` terminals) occupying pairwise distinct faces of `M`,
returning a `MultiCellStepSfs` that also preserves `SameFaceSide` for every old flag list `Γ`. -/
public theorem exists_refine_ordinaryCells_sfs {M : BaseMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    Nonempty (MultiCellStepSfs M cs) := by
  induction cs generalizing M with
  | nil =>
    exact ⟨{
      ms := {
        M' := M, hF := le_rfl, valid := hM, euler := rfl, orient := Iff.rfl, isNode_iff := fun _ => Iff.rfl
        t0_old := fun _ => rfl, t2_old := fun _ => rfl, lab_old := fun _ => rfl
        sameEdge_old := fun _ _ => Iff.rfl, sameVertex_old := fun _ _ => Iff.rfl
        refs := fun k => Fin.elim0 k, chord_not_sameEdge_old := fun k => Fin.elim0 k
        chords_disjoint := fun i => Fin.elim0 i, faces_disjoint := fun i => Fin.elim0 i
        untouched_sameFace := fun _ _ _ => Iff.rfl, untouched_faceStep := fun _ _ => rfl
        untouched_mem := fun _ _ z hz => ⟨z, rfl, hz⟩, untouched_appears := fun _ _ _ h => h
        refs_ne_untouched := fun k => Fin.elim0 k }
      sfs_old_iff := fun Γ a b => by simp [List.map_id']
      sfs_ref_faceA := fun _ k => Fin.elim0 k
      sfs_flag_to_old := fun Γ z => ⟨z, by simp [List.map_id']; exact Relation.EqvGen.refl _, rfl⟩ }⟩
  | cons c rest ih =>
    obtain ⟨hc_nd, hc_len, hc_f, hc_app⟩ := hcs c List.mem_cons_self
    obtain ⟨s1⟩ := exists_refine_ordinaryCell hM hc_nd hc_len hc_app
    have hnot_head : ∀ c' ∈ rest, ∀ hc' : c'.face < M.F,
        ¬ M.SameFace ⟨c.face, hc_f⟩ ⟨c'.face, hc'⟩ := by
      intro c' hc'_mem hc'
      rcases List.mem_iff_getElem.mp hc'_mem with ⟨k, hk, rfl⟩
      have h0ne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (c :: rest).length) ≠ ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      exact hdist ⟨0, Nat.zero_lt_succ _⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ h0ne hc_f hc'
    have hrest : ∀ c' ∈ rest, c'.ports.Nodup ∧ c'.ports.length ≤ 3 ∧
        ∃ h : c'.face < s1.M'.F, s1.M'.AppearsAround ⟨c'.face, h⟩ c'.ports := by
      intro c' hc'_mem
      obtain ⟨hnd', hlen', hf', happ'⟩ := hcs c' (List.mem_cons_of_mem c hc'_mem)
      exact ⟨hnd', hlen', Nat.lt_of_lt_of_le hf' s1.hF,
        s1.untouched_appears ⟨c'.face, hf'⟩ (hnot_head c' hc'_mem hf') c'.ports happ'⟩
    have hdist_rest : ∀ i j : Fin rest.length, i ≠ j →
        ∀ (hi : rest[i].face < s1.M'.F) (hj : rest[j].face < s1.M'.F),
          ¬ s1.M'.SameFace ⟨rest[i].face, hi⟩ ⟨rest[j].face, hj⟩ := by
      intro i j hij _ _
      obtain ⟨_, _, hi0, _⟩ := hcs rest[i] (List.mem_cons_of_mem c (List.getElem_mem i.2))
      obtain ⟨_, _, hj0, _⟩ := hcs rest[j] (List.mem_cons_of_mem c (List.getElem_mem j.2))
      rw [s1.untouched_sameFace ⟨rest[i].face, hi0⟩ (hnot_head rest[i] (List.getElem_mem i.2) hi0)
        ⟨rest[j].face, hj0⟩]
      exact hdist ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        (fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))) hi0 hj0
    obtain ⟨w2⟩ := ih s1.valid hrest hdist_rest
    let s2 := w2.ms
    have hhead_unt : ∀ c' ∈ rest, ∀ hc' : c'.face < s1.M'.F,
        ¬ s1.M'.SameFace ⟨c'.face, hc'⟩ s1.ref.faceA ∧
        ¬ s1.M'.SameFace ⟨c'.face, hc'⟩ s1.ref.faceB := by
      intro c' hc'_mem _
      obtain ⟨_, _, hf0, _⟩ := hcs c' (List.mem_cons_of_mem c hc'_mem)
      have hne := s1.ref_ne_untouched ⟨c'.face, hf0⟩ (hnot_head c' hc'_mem hf0)
      exact ⟨fun h => hne.1 h.symm, fun h => hne.2 h.symm⟩
    let ref0 : CellRefinement s2.M'.toNodeMap c :=
      s1.ref.lift s2.hF s2.t0_old s2.t2_old s2.lab_old s2.sameEdge_old
        (s2.untouched_sameFace s1.ref.faceA (fun c' hc' hcf => (hhead_unt c' hc' hcf).1))
        (s2.untouched_sameFace s1.ref.faceB (fun c' hc' hcf => (hhead_unt c' hc' hcf).2))
        (s2.untouched_mem s1.ref.faceA (fun c' hc' hcf => (hhead_unt c' hc' hcf).1))
    have hF_le : M.F ≤ s2.M'.F := le_trans s1.hF s2.hF
    have hlift_eq : ∀ u : Fin M.F,
        (⟨(⟨u.1, Nat.lt_of_lt_of_le u.2 s1.hF⟩ : Fin s1.M'.F).1,
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le u.2 s1.hF) s2.hF⟩ : Fin s2.M'.F) =
        ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_le⟩ := fun _ => rfl
    have hmap_comp : ∀ Γ : List (Fin M.F),
        (Γ.map fun z : Fin M.F => (⟨z.1, Nat.lt_of_lt_of_le z.2 s1.hF⟩ : Fin s1.M'.F)).map
          (fun z : Fin s1.M'.F => (⟨z.1, Nat.lt_of_lt_of_le z.2 s2.hF⟩ : Fin s2.M'.F)) =
        Γ.map fun z : Fin M.F => (⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ : Fin s2.M'.F) := fun Γ => by
      rw [List.map_map]; rfl
    have hu_rest : ∀ u : Fin M.F,
        (∀ c' ∈ c :: rest, ∀ hc' : c'.face < M.F, ¬ M.SameFace ⟨c'.face, hc'⟩ u) →
        ∀ c' ∈ rest, ∀ hc' : c'.face < s1.M'.F,
          ¬ s1.M'.SameFace ⟨c'.face, hc'⟩ ⟨u.1, Nat.lt_of_lt_of_le u.2 s1.hF⟩ := by
      intro u hu c' hc'_mem _
      obtain ⟨_, _, hf0, _⟩ := hcs c' (List.mem_cons_of_mem c hc'_mem)
      rw [s1.untouched_sameFace ⟨c'.face, hf0⟩ (hnot_head c' hc'_mem hf0) u]
      exact hu c' (List.mem_cons_of_mem c hc'_mem) hf0
    refine ⟨{
      ms := {
        M' := s2.M', hF := hF_le, valid := s2.valid, euler := s2.euler.trans s1.euler
        orient := s2.orient.trans s1.orient
        isNode_iff := fun v => (s2.isNode_iff v).trans (s1.isNode_iff v)
        t0_old := fun z => by rw [← hlift_eq z, s2.t0_old, s1.t0_old]
        t2_old := fun z => by rw [← hlift_eq z, s2.t2_old, s1.t2_old]
        lab_old := fun z => by rw [← hlift_eq z, s2.lab_old, s1.lab_old]
        sameEdge_old := fun u v => by rw [← hlift_eq u, ← hlift_eq v, s2.sameEdge_old, s1.sameEdge_old]
        sameVertex_old := fun u v => by rw [← hlift_eq u, ← hlift_eq v, s2.sameVertex_old, s1.sameVertex_old]
        refs := fun k => Fin.cases ref0 s2.refs k
        chord_not_sameEdge_old := fun k => by
          refine Fin.cases ?_ ?_ k
          · intro a ha b hb hab u
            change ¬ s2.M'.SameEdge ⟨(s1.ref.chord a b).1, _⟩ _
            rw [← hlift_eq u, s2.sameEdge_old]; exact s1.chord_not_sameEdge_old a ha b hb hab u
          · intro k' a ha b hb hab u
            rw [← hlift_eq u]; exact s2.chord_not_sameEdge_old k' a ha b hb hab ⟨u.1, Nat.lt_of_lt_of_le u.2 s1.hF⟩
        chords_disjoint := fun i j => by
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
          · intro hne; exact (hne rfl).elim
          · intro j' _ a ha b hb hab a' ha' b' hb' hab' hse
            exact s2.chord_not_sameEdge_old j' a' ha' b' hb' hab' (s1.ref.chord a b) hse.symm
          · intro i' _ a ha b hb hab a' ha' b' hb' hab' hse
            exact s2.chord_not_sameEdge_old i' a ha b hb hab (s1.ref.chord a' b') hse
          · intro i' j' hij; exact s2.chords_disjoint j' i' (fun h => hij (by rw [h]))
        faces_disjoint := fun i j => by
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
          · intro hne; exact (hne rfl).elim
          · intro j' _
            have hA := s2.refs_ne_untouched j' s1.ref.faceA (fun c' hc' hcf => (hhead_unt c' hc' hcf).1)
            have hB := s2.refs_ne_untouched j' s1.ref.faceB (fun c' hc' hcf => (hhead_unt c' hc' hcf).2)
            exact ⟨fun h => hA.1 h.symm, fun h => hA.2 h.symm, fun h => hB.1 h.symm, fun h => hB.2 h.symm⟩
          · intro i' _
            have hA := s2.refs_ne_untouched i' s1.ref.faceA (fun c' hc' hcf => (hhead_unt c' hc' hcf).1)
            have hB := s2.refs_ne_untouched i' s1.ref.faceB (fun c' hc' hcf => (hhead_unt c' hc' hcf).2)
            exact ⟨hA.1, hB.1, hA.2, hB.2⟩
          · intro i' j' hij; exact s2.faces_disjoint j' i' (fun h => hij (by rw [h]))
        untouched_sameFace := fun u hu v => by
          rw [← hlift_eq u, ← hlift_eq v, s2.untouched_sameFace _ (hu_rest u hu),
            s1.untouched_sameFace u (hu c List.mem_cons_self hc_f) v]
        untouched_faceStep := fun u hu => by
          rw [← hlift_eq u, ← hlift_eq (M.faceStep u), s2.untouched_faceStep _ (hu_rest u hu),
            s1.untouched_faceStep u (hu c List.mem_cons_self hc_f)]
        untouched_mem := fun u hu z hz => by
          rw [← hlift_eq u] at hz
          obtain ⟨w₁, rfl, hw₁⟩ := s2.untouched_mem _ (hu_rest u hu) z hz
          obtain ⟨w₀, rfl, hw₀⟩ := s1.untouched_mem u (hu c List.mem_cons_self hc_f) w₁ hw₁
          exact ⟨w₀, hlift_eq w₀, hw₀⟩
        untouched_appears := fun u hu ω hω => by
          rw [← hlift_eq u]
          exact s2.untouched_appears _ (hu_rest u hu) ω (s1.untouched_appears u (hu c List.mem_cons_self hc_f) ω hω)
        refs_ne_untouched := fun k u hu => by
          refine Fin.cases ?_ ?_ k
          · change ¬ s2.M'.SameFace ⟨s1.ref.faceA.1, _⟩ _ ∧ ¬ s2.M'.SameFace ⟨s1.ref.faceB.1, _⟩ _
            rw [← hlift_eq u,
              s2.untouched_sameFace s1.ref.faceA (fun c' hc' hcf => (hhead_unt c' hc' hcf).1),
              s2.untouched_sameFace s1.ref.faceB (fun c' hc' hcf => (hhead_unt c' hc' hcf).2)]
            exact s1.ref_ne_untouched u (hu c List.mem_cons_self hc_f)
          · intro k'; rw [← hlift_eq u]
            exact s2.refs_ne_untouched k' ⟨u.1, Nat.lt_of_lt_of_le u.2 s1.hF⟩ (hu_rest u hu) }
      sfs_old_iff := fun Γ a b => by
        rw [← hmap_comp Γ, ← hlift_eq a, ← hlift_eq b, w2.sfs_old_iff, s1.sfs_old_iff]
      sfs_ref_faceA := fun Γ k => by
        refine Fin.cases ?_ ?_ k
        · intro hf
          rw [← hmap_comp Γ]
          change s2.M'.SameFaceSide _ ⟨s1.ref.faceA.1, _⟩ ⟨c.face, _⟩
          rw [← hlift_eq ⟨c.face, hf⟩, w2.sfs_old_iff]
          exact s1.sfs_ref_faceA Γ
        · intro k' hf
          rw [← hmap_comp Γ]
          exact w2.sfs_ref_faceA _ k' (Nat.lt_of_lt_of_le hf s1.hF)
      sfs_flag_to_old := fun Γ z => by
        rw [← hmap_comp Γ]
        obtain ⟨z1, hs2, hl2⟩ := w2.sfs_flag_to_old _ z
        obtain ⟨z0, hs1, hl1⟩ := s1.sfs_flag_to_old Γ z1
        have hs1' := (w2.sfs_old_iff _ z1 ⟨z0.1, Nat.lt_of_lt_of_le z0.2 s1.hF⟩).mpr hs1
        exact ⟨z0, hlift_eq z0 ▸ sfs_trans hs2 hs1', hl2.trans hl1⟩ }⟩

public theorem exists_refine_ordinaryCells {M : BaseMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    Nonempty (MultiCellStep M cs) :=
  (exists_refine_ordinaryCells_sfs hM cs hcs hdist).map (·.ms)

/-! ## Existence of `TracedMap` for any cylindrical rendition -/

public section

/-- Build a `TracedMap S R` from any `MultiCellStep` refining the non-vortex cells (`i ≠ R.center`)
of `R`. Its underlying `NodeMap` is literally `ms.M'.toNodeMap`. -/
def tracedMap_of_multiCellStep {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (ms : MultiCellStep ⟨R.map, fun _ => false⟩
      (((List.finRange R.cells.length).filter (fun i => decide (i.1 ≠ R.center))).map
        (fun i => R.cells[i]))) :
    TracedMap S R :=
  let M₀ : BaseMap := ⟨R.map, fun _ => false⟩
  let ordIdxs : List (Fin R.cells.length) :=
    (List.finRange R.cells.length).filter (fun i => decide (i.1 ≠ R.center))
  let cs : List Cell := ordIdxs.map (fun i => R.cells[i])
  have hcs_len : cs.length = ordIdxs.length := List.length_map _
  have ho_lt : R.outer < R.map.F := hR.outer_appears.1
  have ho_app : R.map.AppearsAround ⟨R.outer, ho_lt⟩ S.sites := hR.outer_appears.2
  have hcenter : R.center < R.cells.length := hCyl.1
  have hc_lt : R.cells[R.center].face < R.map.F := (hR.cell_props (List.getElem_mem hcenter)).2.2.2.1
  have hc_app : R.map.AppearsAround ⟨R.cells[R.center].face, hc_lt⟩ R.cells[R.center].ports :=
    (hR.cell_props (List.getElem_mem hcenter)).2.2.2.2
  have ho_unt : ∀ c ∈ cs, ∀ hcf : c.face < M₀.F, ¬ M₀.SameFace ⟨c.face, hcf⟩ ⟨R.outer, ho_lt⟩ := by
    intro c hc hcf
    rw [List.mem_map] at hc
    rcases hc with ⟨i, _, rfl⟩
    exact hR.cell_ne_outer (List.getElem_mem i.2) hcf ho_lt
  have hc_unt : ∀ c ∈ cs, ∀ hcf : c.face < M₀.F,
      ¬ M₀.SameFace ⟨c.face, hcf⟩ ⟨R.cells[R.center].face, hc_lt⟩ := by
    intro c hc hcf
    rw [List.mem_map] at hc
    rcases hc with ⟨i, hi, rfl⟩
    simp only [ordIdxs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    exact hR.cells_face_disjoint (show i ≠ ⟨R.center, hcenter⟩ from fun h => hi (congrArg Fin.val h)) hcf hc_lt
  let posOf (i : Fin R.cells.length) (hi : i.1 ≠ R.center) : Fin cs.length :=
    ⟨ordIdxs.idxOf i, by
      rw [hcs_len]
      exact List.idxOf_lt_length_iff.mpr (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩)⟩
  have hcs_posOf : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center), cs[posOf i hi] = R.cells[i] := by
    intro i hi
    simp only [cs, posOf, Fin.getElem_fin, List.getElem_map, List.getElem_idxOf]
  have hposOf_inj : ∀ (i j : Fin R.cells.length) (hi : i.1 ≠ R.center) (hj : j.1 ≠ R.center),
      posOf i hi = posOf j hj → i = j := by
    intro i j hi hj h
    have hidx : ordIdxs.idxOf i = ordIdxs.idxOf j := congrArg Fin.val h
    have hi_lt : ordIdxs.idxOf i < ordIdxs.length := hcs_len ▸ (posOf i hi).2
    have hj_lt : ordIdxs.idxOf j < ordIdxs.length := hcs_len ▸ (posOf j hj).2
    have h1 := List.getElem_idxOf hi_lt
    have h2 := List.getElem_idxOf hj_lt
    rw [← h1, ← h2]
    congr 1
  have hcast_faceA : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement ms.M'.toNodeMap c₁),
      (h ▸ cr).faceA = cr.faceA := fun h _ => by cases h; rfl
  have hcast_faceB : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement ms.M'.toNodeMap c₁),
      (h ▸ cr).faceB = cr.faceB := fun h _ => by cases h; rfl
  have hcast_chord : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement ms.M'.toNodeMap c₁) (a b : ℕ),
      (h ▸ cr).chord a b = cr.chord a b := fun h _ _ _ => by cases h; rfl
  { map := ms.M'.toNodeMap
    valid := ms.valid.1
    sphere := ms.euler.trans hR.map_sphere
    hF := ms.hF
    lab_old := ms.lab_old
    isNode_iff := ms.isNode_iff
    outerFlag := ⟨R.outer, Nat.lt_of_lt_of_le ho_lt ms.hF⟩
    outer_appears := ms.untouched_appears ⟨R.outer, ho_lt⟩ ho_unt S.sites ho_app
    centerFlag := ⟨R.cells[R.center].face, Nat.lt_of_lt_of_le hc_lt ms.hF⟩
    center_appears := fun _ =>
      ms.untouched_appears ⟨R.cells[R.center].face, hc_lt⟩ hc_unt _ hc_app
    outer_ne_center := by
      rw [ms.untouched_sameFace ⟨R.outer, ho_lt⟩ ho_unt ⟨R.cells[R.center].face, hc_lt⟩]
      exact fun h => hR.cell_ne_outer (List.getElem_mem hcenter) hc_lt ho_lt h.symm
    cellData := fun i hi => hcs_posOf i hi ▸ ms.refs (posOf i hi)
    cell_ne_outer := fun i hi => by
      rw [hcast_faceA, hcast_faceB]
      exact ms.refs_ne_untouched (posOf i hi) ⟨R.outer, ho_lt⟩ ho_unt
    cell_ne_center := fun i hi => by
      rw [hcast_faceA, hcast_faceB]
      exact ms.refs_ne_untouched (posOf i hi) ⟨R.cells[R.center].face, hc_lt⟩ hc_unt
    cells_face_disjoint := fun i j hi hj hij => by
      rw [hcast_faceA, hcast_faceB, hcast_faceA, hcast_faceB]
      exact ms.faces_disjoint (posOf i hi) (posOf j hj) (fun hp => hij (hposOf_inj i j hi hj hp))
    chords_disjoint_cells := fun i j hi hj hij a ha b hb hab a' ha' b' hb' hab' => by
      rw [hcast_chord, hcast_chord]
      exact ms.chords_disjoint (posOf i hi) (posOf j hj) (fun hp => hij (hposOf_inj i j hi hj hp))
        a (hcs_posOf i hi ▸ ha) b (hcs_posOf i hi ▸ hb) hab
        a' (hcs_posOf j hj ▸ ha') b' (hcs_posOf j hj ▸ hb') hab' }

/-- Every cylindrical rendition `R` of a society `S` admits a refined sphere `NodeMap`
`TracedMap S R` obtained by adding boundary-arc chords inside every non-vortex cell `i ≠ R.center`.
-/
theorem exists_tracedMap {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) :
    Nonempty (TracedMap S R) := by
  let M₀ : BaseMap := ⟨R.map, fun _ => false⟩
  have hM₀ : M₀.IsValid := by
    refine ⟨hR.map_valid, fun _ => ⟨rfl, rfl⟩, fun _ h => by simp [M₀] at h,
      fun _ _ h => by simp [M₀] at h⟩
  let ordIdxs : List (Fin R.cells.length) :=
    (List.finRange R.cells.length).filter (fun i => decide (i.1 ≠ R.center))
  have hordIdxs_nd : ordIdxs.Nodup := (List.nodup_finRange _).filter _
  let cs : List Cell := ordIdxs.map (fun i => R.cells[i])
  have hcs_len : cs.length = ordIdxs.length := List.length_map _
  have hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M₀.F, M₀.AppearsAround ⟨c.face, h⟩ c.ports := by
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨i, hi, rfl⟩
    simp only [ordIdxs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    obtain ⟨hnd, _, _, hf, happ⟩ := hR.cell_props (List.getElem_mem i.2)
    exact ⟨hnd, hCyl.2 i hi, hf, happ⟩
  have hdist : ∀ a b : Fin cs.length, a ≠ b →
      ∀ (ha : cs[a].face < M₀.F) (hb : cs[b].face < M₀.F),
        ¬ M₀.SameFace ⟨cs[a].face, ha⟩ ⟨cs[b].face, hb⟩ := by
    intro a b hab ha hb
    have ha' : a.1 < ordIdxs.length := hcs_len ▸ a.2
    have hb' : b.1 < ordIdxs.length := hcs_len ▸ b.2
    have hi_ne : ordIdxs[a.1]'ha' ≠ ordIdxs[b.1]'hb' := fun h =>
      hab (Fin.ext ((List.Nodup.getElem_inj_iff hordIdxs_nd).mp h))
    have hca : cs[a] = R.cells[ordIdxs[a.1]'ha'] := by simp [cs]
    have hcb : cs[b] = R.cells[ordIdxs[b.1]'hb'] := by simp [cs]
    have hfa : (⟨cs[a].face, ha⟩ : Fin M₀.F) = ⟨R.cells[ordIdxs[a.1]'ha'].face, hca ▸ ha⟩ := by
      congr 1; exact congrArg Cell.face hca
    have hfb : (⟨cs[b].face, hb⟩ : Fin M₀.F) = ⟨R.cells[ordIdxs[b.1]'hb'].face, hcb ▸ hb⟩ := by
      congr 1; exact congrArg Cell.face hcb
    rw [hfa, hfb]
    exact hR.cells_face_disjoint hi_ne (hca ▸ ha) (hcb ▸ hb)
  obtain ⟨ms⟩ := exists_refine_ordinaryCells hM₀ cs hcs hdist
  exact ⟨tracedMap_of_multiCellStep hR hCyl ms⟩

/-- Every terminal of any cell `i` appears on `T.shrunkFace arcChoice i` (for any `arcChoice`). -/
theorem TracedMap.port_in_shrunkFace {S : Society} {R : Rendition} (hCyl : R.IsCylindrical)
    (T : TracedMap S R) (arcChoice : Fin R.cells.length → Bool)
    (i : Fin R.cells.length) {p : ℕ} (hp : p ∈ R.cells[i].ports) :
    ∃ z : Fin T.map.F, T.map.SameFace z (T.shrunkFace arcChoice i) ∧ T.map.lab z = some p := by
  unfold TracedMap.shrunkFace
  split_ifs with h1 h2
  · obtain ⟨x, hfx, pos, _, _, hlab⟩ := T.center_appears hCyl.1
    have hp' : p ∈ R.cells[R.center].ports := by
      have hfin : i = ⟨R.center, hCyl.1⟩ := Fin.ext h1
      simpa [hfin] using hp
    rcases List.mem_iff_getElem.mp hp' with ⟨k, hk, rfl⟩
    exact ⟨T.map.faceStep^[pos ⟨k, hk⟩] x,
      (hfx.trans (T.map.toMap.sameFace_faceStep_iterate x _)).symm, hlab ⟨k, hk⟩⟩
  · exact (T.cellData i h1).port_in_faceB p hp
  · exact (T.cellData i h1).port_in_faceA p hp

end

end MinorDecomp
