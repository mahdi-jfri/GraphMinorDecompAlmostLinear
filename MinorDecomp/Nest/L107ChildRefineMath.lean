module

public import MinorDecomp.Nest.InnerCrop
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic 2-Terminal Boundary Cell Refinement (`L107ChildRefineMath`)

Provides a completely deterministic replacement `l107ChildRefineList` for `refineTwoPortList`
(`MinorDecomp/Nest/InnerCrop.lean`): for each 2-terminal boundary cell `(f, [u, v])`, it walks the
`faceStep`-orbit of `f` (`0 .. faceLength f - 1`) to pick the last corners `x₀, x₁` labeled
`u, v`, applies `BaseMap.addEdge`, and yields the exact same 12 refinement invariants together
with explicit flag numbers `M.F + 4 * i` (`faceA`), `M.F + 4 * i + 2` (`faceB`), and
`M.F + 4 * i` / `M.F + 4 * i + 1` (`chord`).
-/

namespace MinorDecomp

open scoped Classical

/-! ## 1. Deterministic corner finder along a `faceStep`-orbit -/

@[expose] public section

/-- Deterministic orbit scan matching the Word-RAM face walk: after `k` steps along
`M.faceStep^[j] f` (`j < k`), returns the last flag with `M.lab z = some v`, or `f` if none. -/
def l107ChildFindLoop (M : NodeMap) (f : Fin M.F) (v : ℕ) : ℕ → Fin M.F
  | 0 => f
  | k + 1 =>
    let z := M.faceStep^[k] f
    if M.lab z = some v then z else l107ChildFindLoop M f v k

/-- Deterministic corner of terminal `v` on the `faceStep`-orbit of `f`. -/
noncomputable def l107ChildFindCorner (M : NodeMap) (f : Fin M.F) (v : ℕ) : Fin M.F :=
  l107ChildFindLoop M f v (M.faceLength f)

/-- Deterministic single `addEdge` on a `NodeMap`. -/
def l107ChildAddEdgeMap (M : NodeMap) (x y : Fin M.F) : NodeMap :=
  (BaseMap.addEdge ⟨M, fun _ => false⟩ x y).toNodeMap

/-- Deterministic single 2-terminal cell refinement on face `f` with terminals `(u, v)`. -/
noncomputable def l107ChildRefineOne (M : NodeMap) (f : Fin M.F) (u v : ℕ) : NodeMap :=
  l107ChildAddEdgeMap M (l107ChildFindCorner M f u) (l107ChildFindCorner M f v)

/-- Deterministic fold refining a list of pairwise distinct 2-terminal faces by `BaseMap.addEdge`.
-/
noncomputable def l107ChildRefineList :
    (M : NodeMap) → (cells : List Cell) → (Fin cells.length → Fin M.F) → NodeMap
  | M, [], _ => M
  | M, hd :: tl, faces =>
    let f0 := faces ⟨0, by simp⟩
    let M₁ := l107ChildRefineOne M f0 (hd.ports.getD 0 0) (hd.ports.getD 1 0)
    l107ChildRefineList M₁ tl (fun i => M.toMap.oldFlag (faces ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

end

public section

lemma l107ChildAddEdgeMap_F (M : NodeMap) (x y : Fin M.F) :
    (l107ChildAddEdgeMap M x y).F = M.F + 4 := rfl

theorem l107ChildRefineList_F (M : NodeMap) (cells : List Cell)
    (faces : Fin cells.length → Fin M.F) :
    (l107ChildRefineList M cells faces).F = M.F + 4 * cells.length := by
  induction cells generalizing M with
  | nil => simp [l107ChildRefineList]
  | cons hd tl ih =>
    simp only [l107ChildRefineList, List.length_cons]
    refine (ih _ _).trans ?_
    change M.F + 4 + 4 * tl.length = M.F + 4 * (tl.length + 1)
    omega

lemma l107ChildFindLoop_orbit (M : NodeMap) (f : Fin M.F) (v : ℕ) (k : ℕ) :
    M.SameFaceOrbit f (l107ChildFindLoop M f v k) := by
  induction k with
  | zero => exact M.toMap.sameFaceOrbit_refl f
  | succ k ih =>
    dsimp only [l107ChildFindLoop]
    split_ifs
    · exact ⟨k, rfl⟩
    · exact ih

lemma l107ChildFindLoop_lab (M : NodeMap) (f : Fin M.F) (v : ℕ) :
    ∀ k, (∃ j < k, M.lab (M.faceStep^[j] f) = some v) →
      M.lab (l107ChildFindLoop M f v k) = some v
  | 0, ⟨_, hj, _⟩ => by omega
  | k + 1, ⟨j, hj, hlj⟩ => by
    dsimp only [l107ChildFindLoop]
    split_ifs with h
    · exact h
    · apply l107ChildFindLoop_lab M f v k
      refine ⟨j, ?_, hlj⟩
      by_cases hjk : j = k
      · subst hjk; exact absurd hlj h
      · omega

/-- If `v` appears in `ps` with `M.AppearsAround f ps`, then `l107ChildFindCorner M f v` lies in
`M.SameFaceOrbit f` and has `M.lab = some v`. -/
theorem l107ChildFindCorner_spec {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {ps : List ℕ}
    (happ : M.AppearsAround f ps) {v : ℕ} (hv : v ∈ ps) :
    M.SameFaceOrbit f (l107ChildFindCorner M f v) ∧ M.lab (l107ChildFindCorner M f v) = some v := by
  refine ⟨l107ChildFindLoop_orbit M f v _, l107ChildFindLoop_lab M f v _ ?_⟩
  obtain ⟨r, hfr, pos, _, _, hlab⟩ := happ
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
  let z := M.faceStep^[pos ⟨idx, hidx⟩] r
  have hfz : M.SameFace f z := hfr.trans (M.toMap.sameFace_faceStep_iterate r _)
  have hlz : M.lab z = some ps[idx] := hlab ⟨idx, hidx⟩
  rcases hM.1.corner_orbit_split hfz with ⟨horb, _⟩ | ⟨_, horb⟩
  · obtain ⟨j, hj, hzj⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb
    exact ⟨j, hj, hzj ▸ hlz⟩
  · obtain ⟨j, hj, hzj⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb
    exact ⟨j, hj, by rw [hzj, (hM.2.1 z).1, hlz]⟩

end

/-! ## 2. Private `addEdge` invariance helpers (mirroring `InnerCrop.lean`) -/

private theorem l107_addEdge_sameEdge_old_iff {M : Map} (x y u v : Fin M.F) :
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
          rw [Map.extT0_old]; simp only [cls, Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t0 w)
        · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
        · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
          rw [Map.extT2_old]; simp only [cls, Map.oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t2 w)
        · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
        · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]
    have hgen : ∀ a b : Fin M'.F, Relation.EqvGen M'.eStep a b → cls a = cls b := by
      intro a b hab; induction hab with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel p q hpq => exact hinv p q hpq
    have heq := hgen _ _ (Map.sameEdge_iff_eqvGen.mp h)
    simp only [cls, Map.oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    have hgen : ∀ a b : Fin M.F, Relation.EqvGen M.eStep a b →
        Relation.EqvGen M'.eStep (M.oldFlag a) (M.oldFlag b) := by
      intro a b hab; induction hab with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel p q hpq =>
        rcases hpq with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (M.extT0_old p).symm)
        · exact Relation.EqvGen.rel _ _ (Or.inr (M.extT2_old p).symm)
    exact Map.sameEdge_iff_eqvGen.mpr (hgen u v (Map.sameEdge_iff_eqvGen.mp h))

private theorem l107_addEdge_not_sameEdge_new_old {M : Map} (x y : Fin M.F)
    {z : Fin (M.addEdge x y).F} (hz : M.F ≤ z.1) (u : Fin M.F) :
    ¬ (M.addEdge x y).SameEdge z (M.oldFlag u) := by
  let M' := M.addEdge x y
  intro h
  have hinv : ∀ a b : Fin M'.F, M'.eStep a b → decide (a.1 < M.F) = decide (b.1 < M.F) := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]; simp [Map.oldFlag, w.2, (M.t0 w).2]
      · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [Map.newFlag2, Map.newFlag3]
      · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [Map.newFlag2, Map.newFlag3]
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w]; simp [Map.oldFlag, w.2, (M.t2 w).2]
      · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
      · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
  have hgen : ∀ a b : Fin M'.F, Relation.EqvGen M'.eStep a b →
      decide (a.1 < M.F) = decide (b.1 < M.F) := by
    intro a b hab; induction hab with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel p q hpq => exact hinv p q hpq
  have heq := hgen _ _ (Map.sameEdge_iff_eqvGen.mp h)
  have hz' : ¬ z.1 < M.F := by omega
  simp [hz', Map.oldFlag, u.2] at heq

private theorem l107_addEdge_t1_x (M : Map) (x y : Fin M.F) :
    (M.addEdge x y).t1 (M.oldFlag x) = M.newFlag0 := by
  simp [Map.addEdge, Map.oldFlag, x.2]

private theorem l107_addEdge_t1_t1x {M : Map} (hM : M.IsClosed) (x y : Fin M.F) :
    (M.addEdge x y).t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by
  simp [Map.addEdge, Map.oldFlag, (M.t1 x).2, hM.t1_ne x]

private theorem l107_addEdge_t1_y {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).t1 (M.oldFlag y) = M.newFlag3 := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  rw [← Map.addEdge_t1_new3 M x y, hM'.t1_t1]

private theorem l107_addEdge_t1_t1y {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).t1 (M.oldFlag (M.t1 y)) = M.newFlag1 := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  rw [← Map.addEdge_t1_new1 M x y, hM'.t1_t1]

private theorem l107_addEdge_t1_other (M : Map) (x y z : Fin M.F)
    (h1 : z ≠ x) (h2 : z ≠ M.t1 x) (h3 : z ≠ y) (h4 : z ≠ M.t1 y) :
    (M.addEdge x y).t1 (M.oldFlag z) = M.oldFlag (M.t1 z) := by
  simp [Map.addEdge, Map.oldFlag, z.2, h1, h2, h3, h4]

private theorem l107_addEdge_sameFace_untouched_mem {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u)
    {z : Fin (M.addEdge x y).F} (hz : (M.addEdge x y).SameFace (M.oldFlag u) z) :
    ∃ w : Fin M.F, z = M.oldFlag w ∧ M.SameFace u w := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  have hsfxy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
  have hnot_c : ∀ w : Fin M.F, M.SameFace u w → w ≠ x ∧ w ≠ M.t1 x ∧ w ≠ y ∧ w ≠ M.t1 y := by
    intro w hwu
    refine ⟨fun h => hu (h ▸ hwu.symm), fun h => hu ((M.sameFace_t1 x).trans (h ▸ hwu.symm)),
      fun h => hu (hsfxy.trans (h ▸ hwu.symm)),
      fun h => hu ((hsfxy.trans (M.sameFace_t1 y)).trans (h ▸ hwu.symm))⟩
  let inU (a : Fin (M.addEdge x y).F) : Prop := ∃ w : Fin M.F, a = M.oldFlag w ∧ M.SameFace u w
  have hfwd : ∀ {a b}, (M.addEdge x y).fStep a b → inU a → inU b := by
    rintro a _ (rfl | rfl) ⟨w, rfl, hwu⟩
    · exact ⟨M.t0 w, M.extT0_old w, hwu.trans (M.sameFace_t0 w)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hnot_c w hwu
      exact ⟨M.t1 w, l107_addEdge_t1_other M x y w h1 h2 h3 h4, hwu.trans (M.sameFace_t1 w)⟩
  have hsym : ∀ {a b}, (M.addEdge x y).fStep a b → (M.addEdge x y).fStep b a := by
    rintro a _ (rfl | rfl)
    · exact Or.inl (hM'.t0_t0 a).symm
    · exact Or.inr (hM'.t1_t1 a).symm
  have hiff : ∀ a b, Relation.EqvGen (M.addEdge x y).fStep a b → (inU a ↔ inU b) := by
    intro a b hw; induction hw with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel _ _ hxy => exact ⟨hfwd hxy, hfwd (hsym hxy)⟩
  exact (hiff _ _ (Map.sameFace_iff_eqvGen.mp hz)).mp ⟨u, rfl, M.sameFace_refl u⟩

private theorem l107_addEdge_sameFaceSide_old_iff {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {Γ : List (Fin M.F)} {a b : Fin M.F} :
    (M.addEdge x y).SameFaceSide (Γ.map M.oldFlag) (M.oldFlag a) (M.oldFlag b) ↔
      M.SameFaceSide Γ a b := by
  let M' := M.addEdge x y
  let Γ' := Γ.map M.oldFlag
  have hsfxy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
  have hnot_on_new : ∀ z : Fin M'.F, M.F ≤ z.1 → ¬ M'.OnCycle Γ' z := by
    rintro z hz ⟨c', hc', hse⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc'
    exact l107_addEdge_not_sameEdge_new_old x y hz c hse.symm
  have hon_old : ∀ u : Fin M.F, M'.OnCycle Γ' (M.oldFlag u) ↔ M.OnCycle Γ u := fun u => by
    constructor
    · rintro ⟨c', hc', hse⟩; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact ⟨c, hc, (l107_addEdge_sameEdge_old_iff x y c u).mp hse⟩
    · rintro ⟨c, hc, hse⟩
      exact ⟨M.oldFlag c, List.mem_map_of_mem hc, (l107_addEdge_sameEdge_old_iff x y c u).mpr hse⟩
  let proj : Fin M'.F → Fin M.F := fun z => if hz : z.1 < M.F then ⟨z.1, hz⟩ else x
  have hproj_old : ∀ u : Fin M.F, proj (M.oldFlag u) = u := fun u => by simp [proj, Map.oldFlag, u.2]
  have hsf_proj : ∀ u : Fin M.F, M.SameFace x u → M.SameFaceSide Γ x u := fun u hxu =>
    (Map.sameFace_iff_eqvGen.mp hxu).mono fun _ _ h => Or.inl h
  constructor
  · intro h
    have hgen : ∀ p q, M'.SameFaceSide Γ' p q → M.SameFaceSide Γ (proj p) (proj q) := by
      intro p q hpq; induction hpq with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel p q hpq =>
        rcases hpq with (rfl | rfl) | ⟨rfl, hnot⟩
        · rcases M.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w, hproj_old, hproj_old]
            exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
          · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [proj, Map.newFlag0, Map.newFlag1]; exact Relation.EqvGen.refl _
          · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [proj, Map.newFlag0, Map.newFlag1]; exact Relation.EqvGen.refl _
          · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [proj, Map.newFlag2, Map.newFlag3]; exact Relation.EqvGen.refl _
          · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [proj, Map.newFlag2, Map.newFlag3]; exact Relation.EqvGen.refl _
        · rcases M.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · by_cases hw : w = x ∨ w = M.t1 x ∨ w = y ∨ w = M.t1 y
            · have hwx : M.SameFace x w := by
                rcases hw with hw | hw | hw | hw <;> rw [hw]
                · exact M.sameFace_refl x
                · exact M.sameFace_t1 x
                · exact hsfxy
                · exact hsfxy.trans (M.sameFace_t1 y)
              have hwt : M'.t1 (M.oldFlag w) = M.newFlag0 ∨ M'.t1 (M.oldFlag w) = M.newFlag2 ∨
                  M'.t1 (M.oldFlag w) = M.newFlag3 ∨ M'.t1 (M.oldFlag w) = M.newFlag1 := by
                rcases hw with hw | hw | hw | hw <;> rw [hw]
                · exact Or.inl (l107_addEdge_t1_x M x y)
                · exact Or.inr (Or.inl (l107_addEdge_t1_t1x hM x y))
                · exact Or.inr (Or.inr (Or.inl (l107_addEdge_t1_y hM hxy hne)))
                · exact Or.inr (Or.inr (Or.inr (l107_addEdge_t1_t1y hM hxy hne)))
              rw [hproj_old]
              rcases hwt with h | h | h | h <;> rw [h] <;>
                simp [proj, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] <;>
                exact (hsf_proj w hwx).symm
            · push Not at hw
              rw [show M'.t1 (M.oldFlag w) = M.oldFlag (M.t1 w) from
                l107_addEdge_t1_other M x y w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2, hproj_old, hproj_old]
              exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
          · rw [show M'.t1 M.newFlag0 = M.oldFlag x from Map.addEdge_t1_new0 M x y, hproj_old]
            simp [proj, Map.newFlag0]; exact Relation.EqvGen.refl _
          · rw [show M'.t1 M.newFlag1 = M.oldFlag (M.t1 y) from Map.addEdge_t1_new1 M x y, hproj_old]
            simp [proj, Map.newFlag1]; exact hsf_proj (M.t1 y) (hsfxy.trans (M.sameFace_t1 y))
          · rw [show M'.t1 M.newFlag2 = M.oldFlag (M.t1 x) from Map.addEdge_t1_new2 M x y, hproj_old]
            simp [proj, Map.newFlag2]; exact hsf_proj (M.t1 x) (M.sameFace_t1 x)
          · rw [show M'.t1 M.newFlag3 = M.oldFlag y from Map.addEdge_t1_new3 M x y, hproj_old]
            simp [proj, Map.newFlag3]; exact hsf_proj y hsfxy
        · rcases M.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w, hproj_old, hproj_old]
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => hnot ((hon_old w).mpr h)⟩)
          · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]; simp [proj, Map.newFlag0, Map.newFlag2]; exact Relation.EqvGen.refl _
          · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]; simp [proj, Map.newFlag1, Map.newFlag3]; exact Relation.EqvGen.refl _
          · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]; simp [proj, Map.newFlag0, Map.newFlag2]; exact Relation.EqvGen.refl _
          · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]; simp [proj, Map.newFlag1, Map.newFlag3]; exact Relation.EqvGen.refl _
    have hwalk := hgen _ _ h
    rwa [hproj_old, hproj_old] at hwalk
  · intro h
    have h02 : M'.SameFaceSide Γ' M.newFlag0 M.newFlag2 :=
      M.extT2_new0 ▸ Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on_new M.newFlag0 (by simp [Map.newFlag0])⟩)
    have h13 : M'.SameFaceSide Γ' M.newFlag1 M.newFlag3 :=
      M.extT2_new1 ▸ Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on_new M.newFlag1 (by simp [Map.newFlag1])⟩)
    have ht1_lift : ∀ w : Fin M.F, M'.SameFaceSide Γ' (M.oldFlag w) (M.oldFlag (M.t1 w)) := by
      intro w
      by_cases h1 : w = x
      · subst h1
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _
            ((l107_addEdge_t1_x M w y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))) h02)
          ((Map.addEdge_t1_new2 M w y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))
      · by_cases h2 : w = M.t1 x
        · rw [h2, hM.t1_t1]
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.trans _ _ _
              ((l107_addEdge_t1_t1x hM x y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))) h02.symm)
            ((Map.addEdge_t1_new0 M x y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))
        · by_cases h3 : w = y
          · subst h3
            exact Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.trans _ _ _
                ((l107_addEdge_t1_y hM hxy hne) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))) h13.symm)
              ((Map.addEdge_t1_new1 M x w) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))
          · by_cases h4 : w = M.t1 y
            · rw [h4, hM.t1_t1]
              exact Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.trans _ _ _
                  ((l107_addEdge_t1_t1y hM hxy hne) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))) h13)
                ((Map.addEdge_t1_new3 M x y) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))
            · exact (l107_addEdge_t1_other M x y w h1 h2 h3 h4) ▸
                Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
    have hgen : ∀ u v, M.SameFaceSide Γ u v → M'.SameFaceSide Γ' (M.oldFlag u) (M.oldFlag v) := by
      intro u v huv; induction huv with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel p q hpq =>
        rcases hpq with (rfl | rfl) | ⟨rfl, hnot⟩
        · exact (M.extT0_old p) ▸ Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        · exact ht1_lift p
        · exact (M.extT2_old p) ▸ Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => hnot ((hon_old p).mp h)⟩)
    exact hgen a b h

/-! ## 3. Full specification of `l107ChildRefineList` -/

public section

/-- Deterministic version of `refineTwoPortList`: produces `M' = l107ChildRefineList M cells faces`
with explicit `CellRefinement`s whose `faceA`, `faceB`, and `chord` are `M.F + 4 * i`,
`M.F + 4 * i + 2`, and `M.F + 4 * i` / `M.F + 4 * i + 1`. -/
theorem l107ChildRefineList_spec (cells : List Cell) :
    ∀ {M : NodeMap}, M.IsValid → M.eulerChar = 2 →
    ∀ (faces : Fin cells.length → Fin M.F),
    (∀ i : Fin cells.length, cells[i].ports.length = 2 ∧ cells[i].ports.Nodup ∧ M.AppearsAround (faces i) cells[i].ports) →
    (∀ i j : Fin cells.length, i ≠ j → ¬ M.SameFace (faces i) (faces j)) →
    let M' := l107ChildRefineList M cells faces
    have hF : M.F ≤ M'.F := by rw [l107ChildRefineList_F]; omega
    ∃ (refs : ∀ i : Fin cells.length, CellRefinement M' cells[i]),
      (∀ i : Fin cells.length,
        (refs i).faceA.1 = M.F + 4 * i.1 ∧
        (refs i).faceB.1 = M.F + 4 * i.1 + 2 ∧
        ∀ a b, ((refs i).chord a b).1 =
          if a = cells[i].ports.getD 0 0 then M.F + 4 * i.1 else M.F + 4 * i.1 + 1) ∧
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z) ∧
      (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      (∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩) ∧
      (∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩) ∧
      (∀ a b : Fin M.F, M'.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔ M.SameEdge a b) ∧
      (∀ u : Fin M.F, (∀ i : Fin cells.length, ¬ M.SameFace (faces i) u) →
        (∀ v : Fin M.F, M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace u v) ∧
        (∀ z : Fin M'.F, M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ z →
          ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace u w) ∧
        (∀ ω, M.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω)) ∧
      (∀ i : Fin cells.length, ∀ u : Fin M.F, (∀ j : Fin cells.length, ¬ M.SameFace (faces j) u) →
        ¬ M'.SameFace (refs i).faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧
        ¬ M'.SameFace (refs i).faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩) ∧
      (∀ i j : Fin cells.length, i ≠ j →
        ¬ M'.SameFace (refs i).faceA (refs j).faceA ∧ ¬ M'.SameFace (refs i).faceA (refs j).faceB ∧
        ¬ M'.SameFace (refs i).faceB (refs j).faceA ∧ ¬ M'.SameFace (refs i).faceB (refs j).faceB) ∧
      (∀ i : Fin cells.length, ∀ a ∈ cells[i].ports, ∀ b ∈ cells[i].ports, a ≠ b →
        ∀ z : Fin M.F, ¬ M'.SameEdge ((refs i).chord a b) ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩) ∧
      (∀ i j : Fin cells.length, i ≠ j →
        ∀ a ∈ cells[i].ports, ∀ b ∈ cells[i].ports, a ≠ b →
        ∀ a' ∈ cells[j].ports, ∀ b' ∈ cells[j].ports, a' ≠ b' →
        ¬ M'.SameEdge ((refs i).chord a b) ((refs j).chord a' b')) ∧
      (∀ (Γ : List (Fin M.F)) (a b : Fin M.F),
        M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
          ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔
        M.SameFaceSide Γ a b) ∧
      (∀ (i : Fin cells.length) (Γ : List (Fin M.F)),
        M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
          (refs i).faceA ⟨(faces i).1, Nat.lt_of_lt_of_le (faces i).2 hF⟩ ∧
        M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
          (refs i).faceB ⟨(faces i).1, Nat.lt_of_lt_of_le (faces i).2 hF⟩) := by
  induction cells with
  | nil =>
    intro M hM hχ faces _ _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, hM, hχ, fun _ => rfl, fun _ => Iff.rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl,
      fun u _ => ⟨fun _ => Iff.rfl, fun z hz => ⟨z, rfl, hz⟩, fun _ h => h⟩,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun Γ a b => by
        have hm : Γ.map (fun z : Fin M.F => (⟨z.1, Nat.lt_of_lt_of_le z.2 (by simp [l107ChildRefineList])⟩ : Fin (l107ChildRefineList M [] faces).F)) = Γ :=
          List.map_id'' (fun z => Fin.ext rfl) Γ
        rw [hm]; rfl, fun i => Fin.elim0 i⟩
  | cons hd tl ih =>
    intro M hM hχ faces hcs hdisj
    let f0 : Fin M.F := faces ⟨0, by simp⟩
    obtain ⟨hlen2, hnd2, happ2⟩ := hcs ⟨0, by simp⟩
    dsimp only [Fin.getElem_fin, List.getElem_cons_zero] at hlen2 hnd2 happ2
    rcases hports : hd.ports with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
    · simp [hports] at hlen2
    · simp [hports] at hlen2
    · have huv : u ≠ v := by simpa [hports] using hnd2
      have hget0 : hd.ports.getD 0 0 = u := by simp [hports]
      have hget1 : hd.ports.getD 1 0 = v := by simp [hports]
      have hu_mem : u ∈ hd.ports := by simp [hports]
      have hv_mem : v ∈ hd.ports := by simp [hports]
      let x₀ : Fin M.F := l107ChildFindCorner M f0 (hd.ports.getD 0 0)
      let x₁ : Fin M.F := l107ChildFindCorner M f0 (hd.ports.getD 1 0)
      obtain ⟨horb₀, hlab₀'⟩ := l107ChildFindCorner_spec hM happ2 (hget0.symm ▸ hu_mem)
      obtain ⟨horb₁, hlab₁'⟩ := l107ChildFindCorner_spec hM happ2 (hget1.symm ▸ hv_mem)
      have hlab₀ : M.lab x₀ = some u := hlab₀'.trans (congrArg some hget0)
      have hlab₁ : M.lab x₁ = some v := hlab₁'.trans (congrArg some hget1)
      have hfx₀ : M.SameFace f0 x₀ := Map.IsClosed.sameFace_of_sameFaceOrbit horb₀
      have hx₀x₁ : M.SameFaceOrbit x₀ x₁ :=
        Map.sameFaceOrbit_trans (hM.1.sameFaceOrbit_symm horb₀) horb₁
      have hne₀₁ : x₀ ≠ x₁ := fun h =>
        huv (Option.some.inj (hlab₀.symm.trans ((congrArg M.lab h).trans hlab₁)))
      let BM : BaseMap := ⟨M, fun _ => false⟩
      have hBM : BM.IsValid := ⟨hM, fun _ => ⟨rfl, rfl⟩,
        fun _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩
      let M₁r : NodeMap := (BaseMap.addEdge BM x₀ x₁).toNodeMap
      have hV1r : M₁r.IsValid := (BaseMap.addEdge_isValid hBM hx₀x₁ hne₀₁).1
      have hχ1r : M₁r.eulerChar = 2 := (Map.eulerChar_addEdge hM.1 hx₀x₁ hne₀₁).trans hχ
      have hsf_hd_x0 : ∀ z : Fin M.F, M.SameFace f0 z ↔ M.SameFace x₀ z :=
        fun z => ⟨fun h => hfx₀.symm.trans h, fun h => hfx₀.trans h⟩
      have hsf_0_x0 : M₁r.SameFace M.toMap.newFlag0 (M.toMap.oldFlag x₀) :=
        (Map.addEdge_t1_new0 M.toMap x₀ x₁) ▸ M₁r.toMap.sameFace_t1 M.toMap.newFlag0
      have hsf_2_t1x0 : M₁r.SameFace M.toMap.newFlag2 (M.toMap.oldFlag (M.t1 x₀)) :=
        (Map.addEdge_t1_new2 M.toMap x₀ x₁) ▸ M₁r.toMap.sameFace_t1 M.toMap.newFlag2
      have hsf_2_x1 : M₁r.SameFace M.toMap.newFlag2 (M.toMap.oldFlag x₁) :=
        ((show M₁r.t0 M.toMap.newFlag2 = M.toMap.newFlag3 from M.toMap.extT0_new2) ▸
            M₁r.toMap.sameFace_t0 M.toMap.newFlag2).trans
          ((Map.addEdge_t1_new3 M.toMap x₀ x₁) ▸ M₁r.toMap.sameFace_t1 M.toMap.newFlag3)
      have hne_02 : ¬ M₁r.SameFace M.toMap.newFlag0 M.toMap.newFlag2 := fun h02 =>
        (Map.card_fStep_addEdge hM.1 hx₀x₁ hne₀₁).2 ((hsf_0_x0.symm.trans h02).trans hsf_2_x1)
      let ch0 : ℕ → ℕ → Fin M₁r.F := fun a _ => if a = u then M.toMap.newFlag0 else M.toMap.newFlag1
      have hmem2 : ∀ a ∈ hd.ports, a = u ∨ a = v := fun a ha => by rw [hports] at ha; simpa using ha
      have hlab_n0 : M₁r.lab M.toMap.newFlag0 = some u := by
        show (BM.addEdge x₀ x₁).lab M.toMap.newFlag0 = some u
        simp [BM, Map.newFlag0]; exact hlab₀
      have hlab_n1 : M₁r.lab M.toMap.newFlag1 = some v := by
        show (BM.addEdge x₀ x₁).lab M.toMap.newFlag1 = some v
        simp [BM, Map.newFlag1]; exact hlab₁
      have hlab_n2 : M₁r.lab M.toMap.newFlag2 = some u := by
        show (BM.addEdge x₀ x₁).lab M.toMap.newFlag2 = some u
        simp [BM, Map.newFlag2]; exact hlab₀
      have hlab_n3 : M₁r.lab M.toMap.newFlag3 = some v := by
        show (BM.addEdge x₀ x₁).lab M.toMap.newFlag3 = some v
        simp [BM, Map.newFlag3]; exact hlab₁
      let ref0 : CellRefinement M₁r hd := {
        faceA := M.toMap.newFlag0, faceB := M.toMap.newFlag2, chord := ch0
        faceB_eq_of_ne_two := fun h => (h hlen2).elim
        faceA_ne_faceB_of_two := fun _ => hne_02
        port_in_faceA := fun p hp => by
          rcases hmem2 p hp with rfl | rfl
          · exact ⟨M.toMap.newFlag0, M₁r.toMap.sameFace_refl _, hlab_n0⟩
          · exact ⟨M.toMap.newFlag1, (show M₁r.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0) ▸
              (M₁r.toMap.sameFace_t0 _).symm, hlab_n1⟩
        port_in_faceB := fun p hp => by
          rcases hmem2 p hp with rfl | rfl
          · exact ⟨M.toMap.newFlag2, M₁r.toMap.sameFace_refl _, hlab_n2⟩
          · exact ⟨M.toMap.newFlag3, (show M₁r.t0 M.toMap.newFlag2 = M.toMap.newFlag3 from M.toMap.extT0_new2) ▸
              (M₁r.toMap.sameFace_t0 _).symm, hlab_n3⟩
        chord_lab := fun a ha b hb hab => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [ch0, hlab_n0, show M₁r.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0, hlab_n1]
          · simp [ch0, huv.symm, hlab_n1, show M₁r.t0 M.toMap.newFlag1 = M.toMap.newFlag0 from M.toMap.extT0_new1, hlab_n0]
          · exact (hab rfl).elim
        chord_t0 := fun a ha b hb hab => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [ch0, huv.symm]; exact M.toMap.extT0_new0
          · simp [ch0, huv.symm]; exact M.toMap.extT0_new1
          · exact (hab rfl).elim
        chord_sameFace_faceA := fun a ha b hb hab => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [ch0]; exact M₁r.toMap.sameFace_refl _
          · simp [ch0, huv.symm]
            exact (show M₁r.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0) ▸
              (M₁r.toMap.sameFace_t0 _).symm
          · exact (hab rfl).elim
        chord_t2_faceB_of_two := fun _ a ha b hb hab => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [ch0]; rw [show M₁r.t2 M.toMap.newFlag0 = M.toMap.newFlag2 from M.toMap.extT2_new0]
            exact M₁r.toMap.sameFace_refl _
          · simp [ch0, huv.symm]; rw [show M₁r.t2 M.toMap.newFlag1 = M.toMap.newFlag3 from M.toMap.extT2_new1]
            exact (show M₁r.t0 M.toMap.newFlag2 = M.toMap.newFlag3 from M.toMap.extT0_new2) ▸
              (M₁r.toMap.sameFace_t0 _).symm
          · exact (hab rfl).elim
        chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
          rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl <;>
            rcases hmem2 a' ha' with rfl | rfl <;> rcases hmem2 b' hb' with rfl | rfl
          all_goals try exact (hab rfl).elim
          all_goals try exact (hab' rfl).elim
          · simp [ch0, M₁r.toMap.sameEdge_refl]
          · simp [ch0, huv.symm, show M.toMap.newFlag1 = M₁r.t0 M.toMap.newFlag0 from M.toMap.extT0_new0.symm,
              M₁r.toMap.sameEdge_t0]
          · simp only [ch0, huv.symm, ↓reduceIte, true_and, or_true, iff_true]
            rw [show M.toMap.newFlag1 = M₁r.t0 M.toMap.newFlag0 from M.toMap.extT0_new0.symm]
            exact (M₁r.toMap.sameEdge_t0 _).symm
          · simp [ch0, huv.symm, M₁r.toMap.sameEdge_refl]
        tri_boundary := fun h => by omega
        tri_t2_ne := fun h => by omega }
      let faces1 : Fin tl.length → Fin M₁r.F := fun i => M.toMap.oldFlag (faces ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      have htl_ne_hd : ∀ i : Fin tl.length, ¬ M.SameFace x₀ (faces ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := fun i =>
        (hsf_hd_x0 _).not.mp (hdisj ⟨0, by simp⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (by simp))
      have hcs1 : ∀ i : Fin tl.length,
          tl[i].ports.length = 2 ∧ tl[i].ports.Nodup ∧ M₁r.AppearsAround (faces1 i) tl[i].ports := by
        intro i; obtain ⟨hl, hn, ha⟩ := hcs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        exact ⟨hl, hn, BaseMap.addEdge_appearsAround_untouched (M := BM) hM.1 hx₀x₁ (htl_ne_hd i) ha⟩
      have hdisj1 : ∀ i j : Fin tl.length, i ≠ j → ¬ M₁r.SameFace (faces1 i) (faces1 j) := by
        intro i j hij; dsimp only [faces1]
        rw [Map.addEdge_sameFace_untouched_iff hM.1 hx₀x₁ hne₀₁ (htl_ne_hd i)]
        exact hdisj ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
      -- Apply IH on `(M₁r, tl, faces1)` (note `l107ChildRefineList M (hd :: tl) faces` is defeq to
      -- `M'`!):
      obtain ⟨refs1, hexact1, hV', hχ', hlab', hN', ht0', ht2', hse', hunt', hne_unt', hne_tl',
        hch_old', hch_tl', hsfs', hface_sfs'⟩ := ih hV1r hχ1r faces1 hcs1 hdisj1
      let M' := l107ChildRefineList M₁r tl faces1
      have hF2 : M₁r.F ≤ M'.F := by rw [l107ChildRefineList_F]; omega
      have hF : M.F ≤ M'.F := le_trans (show M.F ≤ M₁r.F by change M.F ≤ M.F + 4; omega) hF2
      have hcast : ∀ z : Fin M.F, (⟨(M.toMap.oldFlag z).1, Nat.lt_of_lt_of_le (M.toMap.oldFlag z).2 hF2⟩ : Fin M'.F) =
          ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ := fun _ => Fin.ext rfl
      have href0_unt : ∀ i : Fin tl.length, ¬ M₁r.SameFace (faces1 i) ref0.faceA ∧ ¬ M₁r.SameFace (faces1 i) ref0.faceB := by
        intro i
        obtain ⟨h1, h2⟩ := Map.addEdge_not_sameFace_split_untouched hM.1 hx₀x₁ hne₀₁ (htl_ne_hd i)
        exact ⟨fun h => h1 (h.trans hsf_0_x0).symm, fun h => h2 (h.trans hsf_2_x1).symm⟩
      have h0A_unt := hunt' ref0.faceA (fun i => (href0_unt i).1)
      have h0B_unt := hunt' ref0.faceB (fun i => (href0_unt i).2)
      let lift0 (z : Fin M₁r.F) : Fin M'.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩
      let ref0' : CellRefinement M' hd := {
        faceA := lift0 ref0.faceA, faceB := lift0 ref0.faceB
        chord := fun a b => lift0 (ref0.chord a b)
        faceB_eq_of_ne_two := fun h => (h hlen2).elim
        faceA_ne_faceB_of_two := fun _ => by rw [h0A_unt.1]; exact ref0.faceA_ne_faceB_of_two hlen2
        port_in_faceA := fun p hp => by
          obtain ⟨z, hzf, hlz⟩ := ref0.port_in_faceA p hp
          exact ⟨lift0 z, ((h0A_unt.1 z).mpr hzf.symm).symm, (hlab' z).trans hlz⟩
        port_in_faceB := fun p hp => by
          obtain ⟨z, hzf, hlz⟩ := ref0.port_in_faceB p hp
          exact ⟨lift0 z, ((h0B_unt.1 z).mpr hzf.symm).symm, (hlab' z).trans hlz⟩
        chord_lab := fun a ha b hb hab => by
          have := ref0.chord_lab a ha b hb hab
          exact ⟨(hlab' _).trans this.1, by rw [ht0']; exact (hlab' _).trans this.2⟩
        chord_t0 := fun a ha b hb hab => by rw [ht0', ref0.chord_t0 a ha b hb hab]
        chord_sameFace_faceA := fun a ha b hb hab =>
          ((h0A_unt.1 _).mpr (ref0.chord_sameFace_faceA a ha b hb hab).symm).symm
        chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
          rw [ht2']; exact ((h0B_unt.1 _).mpr (ref0.chord_t2_faceB_of_two h2 a ha b hb hab).symm).symm
        chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' =>
          (hse' _ _).trans (ref0.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab')
        tri_boundary := fun h => by omega
        tri_t2_ne := fun h => by omega }
      let refs : ∀ i : Fin (hd :: tl).length, CellRefinement M' (hd :: tl)[i] := fun i =>
        match i with
        | ⟨0, _⟩ => ref0'
        | ⟨r + 1, hr⟩ => refs1 ⟨r, Nat.lt_of_succ_lt_succ hr⟩
      dsimp only [l107ChildRefineList, l107ChildRefineOne, l107ChildAddEdgeMap]
      refine ⟨refs, ?_, hV', hχ',
        fun z => by
          rw [← hcast z, hlab' (M.toMap.oldFlag z)]
          show (BM.addEdge x₀ x₁).lab (M.toMap.oldFlag z) = M.lab z
          simp [BM, Map.oldFlag, z.2],
        fun v => (hN' v).trans (BaseMap.addEdge_isNode_iff BM x₀ x₁ v),
        fun z => by
          rw [← hcast z, ht0' (M.toMap.oldFlag z)]; apply Fin.ext; dsimp only
          exact congrArg Fin.val (show M₁r.t0 (M.toMap.oldFlag z) = M.toMap.oldFlag (M.t0 z) from M.toMap.extT0_old z),
        fun z => by
          rw [← hcast z, ht2' (M.toMap.oldFlag z)]; apply Fin.ext; dsimp only
          exact congrArg Fin.val (show M₁r.t2 (M.toMap.oldFlag z) = M.toMap.oldFlag (M.t2 z) from M.toMap.extT2_old z),
        fun a b => by rw [← hcast a, ← hcast b, hse', l107_addEdge_sameEdge_old_iff],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rcases i with ⟨_ | r, hi⟩
        · refine ⟨by simp [refs, ref0', lift0, ref0, Map.newFlag0],
            by simp [refs, ref0', lift0, ref0, Map.newFlag2],
            fun a b => by
              simp only [refs, ref0', lift0, ref0, ch0, Fin.getElem_fin, List.getElem_cons_zero, hget0]
              split_ifs <;> simp [Map.newFlag0, Map.newFlag1]⟩
        · obtain ⟨hA, hB, hCh⟩ := hexact1 ⟨r, Nat.lt_of_succ_lt_succ hi⟩
          have hM1F : M₁r.F = M.F + 4 := rfl
          refine ⟨by dsimp only [refs]; rw [hA, hM1F]; dsimp only; omega,
            by dsimp only [refs]; rw [hB, hM1F]; dsimp only; omega,
            fun a b => by
              dsimp only [refs]
              rw [hCh a b, hM1F]
              simp only [Fin.getElem_fin, List.getElem_cons_succ]
              split_ifs <;> omega⟩
      · intro u hu
        have hu0 : ¬ M.SameFace x₀ u := fun h => hu ⟨0, by simp⟩ (hfx₀.trans h)
        have hu1 : ∀ i : Fin tl.length, ¬ M₁r.SameFace (faces1 i) (M.toMap.oldFlag u) := fun i => by
          dsimp only [faces1]; rw [Map.addEdge_sameFace_untouched_iff hM.1 hx₀x₁ hne₀₁ (htl_ne_hd i)]
          exact hu ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        obtain ⟨h1, h2, h3⟩ := hunt' (M.toMap.oldFlag u) hu1
        refine ⟨fun v => by rw [← hcast u, ← hcast v, h1, Map.addEdge_sameFace_untouched_iff hM.1 hx₀x₁ hne₀₁ hu0],
          fun z hz => by
            rw [← hcast u] at hz; obtain ⟨w1, rfl, hw1⟩ := h2 z hz
            obtain ⟨w, rfl, hw⟩ := l107_addEdge_sameFace_untouched_mem hM.1 hx₀x₁ hne₀₁ hu0 hw1
            exact ⟨w, hcast w, hw⟩,
          fun ω hω => by
            rw [← hcast u]; exact h3 ω (BaseMap.addEdge_appearsAround_untouched (M := BM) hM.1 hx₀x₁ hu0 hω)⟩
      · intro i u hu
        have hu0 : ¬ M.SameFace x₀ u := fun h => hu ⟨0, by simp⟩ (hfx₀.trans h)
        have hu1 : ∀ j : Fin tl.length, ¬ M₁r.SameFace (faces1 j) (M.toMap.oldFlag u) := fun j => by
          dsimp only [faces1]; rw [Map.addEdge_sameFace_untouched_iff hM.1 hx₀x₁ hne₀₁ (htl_ne_hd j)]
          exact hu ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        rcases i with ⟨_ | m, hi⟩
        · dsimp only [refs, ref0', lift0]; rw [← hcast u]
          obtain ⟨hux, huy⟩ := Map.addEdge_not_sameFace_split_untouched hM.1 hx₀x₁ hne₀₁ hu0
          exact ⟨by rw [h0A_unt.1]; exact fun h => hux (hsf_0_x0.symm.trans h),
            by rw [h0B_unt.1]; exact fun h => huy (hsf_2_x1.symm.trans h)⟩
        · dsimp only [refs]; rw [← hcast u]
          exact hne_unt' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ (M.toMap.oldFlag u) hu1
      · intro i j hij
        rcases i with ⟨_ | m, hi⟩ <;> rcases j with ⟨_ | m', hj⟩
        · exact (hij rfl).elim
        · dsimp only [refs, ref0', lift0]
          have hA := hne_unt' ⟨m', Nat.lt_of_succ_lt_succ hj⟩ ref0.faceA (fun q => (href0_unt q).1)
          have hB := hne_unt' ⟨m', Nat.lt_of_succ_lt_succ hj⟩ ref0.faceB (fun q => (href0_unt q).2)
          exact ⟨fun h => hA.1 h.symm, fun h => hA.2 h.symm, fun h => hB.1 h.symm, fun h => hB.2 h.symm⟩
        · dsimp only [refs, ref0', lift0]
          have hA := hne_unt' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ ref0.faceA (fun q => (href0_unt q).1)
          have hB := hne_unt' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ ref0.faceB (fun q => (href0_unt q).2)
          exact ⟨hA.1, hB.1, hA.2, hB.2⟩
        · dsimp only [refs]
          exact hne_tl' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ ⟨m', Nat.lt_of_succ_lt_succ hj⟩
            (fun h => hij (Fin.ext (congrArg Nat.succ (congrArg Fin.val h))))
      · intro i a ha b hb hab z
        rcases i with ⟨_ | m, hi⟩
        · dsimp only [refs, ref0', lift0]; rw [← hcast z, hse']
          have hge : M.F ≤ (ref0.chord a b).1 := by
            rcases hmem2 a ha with rfl | rfl <;> simp [ref0, ch0, huv.symm, Map.newFlag0, Map.newFlag1]
          exact l107_addEdge_not_sameEdge_new_old x₀ x₁ hge z
        · dsimp only [refs]; rw [← hcast z]
          exact hch_old' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ a ha b hb hab (M.toMap.oldFlag z)
      · intro i j hij a ha b hb hab a' ha' b' hb' hab'
        rcases i with ⟨_ | m, hi⟩ <;> rcases j with ⟨_ | m', hj⟩
        · exact (hij rfl).elim
        · dsimp only [refs, ref0', lift0]
          exact fun h => hch_old' ⟨m', Nat.lt_of_succ_lt_succ hj⟩ a' ha' b' hb' hab' (ref0.chord a b) h.symm
        · dsimp only [refs, ref0', lift0]
          exact hch_old' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ a ha b hb hab (ref0.chord a' b')
        · dsimp only [refs]
          exact hch_tl' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ ⟨m', Nat.lt_of_succ_lt_succ hj⟩
            (fun h => hij (Fin.ext (congrArg Nat.succ (congrArg Fin.val h))))
            a ha b hb hab a' ha' b' hb' hab'
      · intro Γ a b
        have hmap_eq : (Γ.map M.toMap.oldFlag).map (fun z => (⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩ : Fin M'.F)) =
            Γ.map (fun z => (⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ : Fin M'.F)) := by
          rw [List.map_map]; rfl
        have h := (hsfs' (Γ.map M.toMap.oldFlag) (M.toMap.oldFlag a) (M.toMap.oldFlag b)).trans
          (l107_addEdge_sameFaceSide_old_iff hM.1 hx₀x₁ hne₀₁)
        rw [hmap_eq, hcast a, hcast b] at h
        exact h
      · intro i Γ
        have hmap_eq : (Γ.map M.toMap.oldFlag).map (fun z => (⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩ : Fin M'.F)) =
            Γ.map (fun z => (⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ : Fin M'.F)) := by
          rw [List.map_map]; rfl
        rcases i with ⟨_ | m, hi⟩
        · have h1A : M₁r.SameFaceSide (Γ.map M.toMap.oldFlag) ref0.faceA (M.toMap.oldFlag f0) :=
            Relation.EqvGen.trans _ _ _
              ((Map.sameFace_iff_eqvGen.mp hsf_0_x0).mono fun _ _ hf => Or.inl hf)
              ((l107_addEdge_sameFaceSide_old_iff hM.1 hx₀x₁ hne₀₁).mpr
                ((Map.sameFace_iff_eqvGen.mp hfx₀.symm).mono fun _ _ hf => Or.inl hf))
          have h1B : M₁r.SameFaceSide (Γ.map M.toMap.oldFlag) ref0.faceB (M.toMap.oldFlag f0) :=
            Relation.EqvGen.trans _ _ _
              ((Map.sameFace_iff_eqvGen.mp hsf_2_t1x0).mono fun _ _ hf => Or.inl hf)
              ((l107_addEdge_sameFaceSide_old_iff hM.1 hx₀x₁ hne₀₁).mpr
                ((Map.sameFace_iff_eqvGen.mp ((M.toMap.sameFace_t1 x₀).symm.trans hfx₀.symm)).mono
                  fun _ _ hf => Or.inl hf))
          have h := And.intro
            ((hsfs' (Γ.map M.toMap.oldFlag) ref0.faceA (M.toMap.oldFlag f0)).mpr h1A)
            ((hsfs' (Γ.map M.toMap.oldFlag) ref0.faceB (M.toMap.oldFlag f0)).mpr h1B)
          rw [hmap_eq, hcast f0] at h
          exact h
        · have h := hface_sfs' ⟨m, Nat.lt_of_succ_lt_succ hi⟩ (Γ.map M.toMap.oldFlag)
          rw [hmap_eq, hcast (faces ⟨m + 1, hi⟩)] at h
          exact h
    · simp [hports] at hlen2

end

end MinorDecomp
