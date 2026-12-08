module

public import MinorDecomp.Wall.CrosscapFlipRect
import MinorDecomp.Nest.Claim10A
import MinorDecomp.Nest.Lemma103
import MinorDecomp.Wall.OrthTrans
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Outer-`Γ15` exit lemmas for `RecX` and `RecY` in `M_rim`

This file proves the pure `M_rim` exit theorems needed to pull back `CI'_14 ⊆ CI_{15}` from the
untwisted flip cylinder `S_flip` to the original society `S` in Case 2 of `[GSW, Lemma 7.1]` for
crosscap transactions:

1. `ExitReach`: collapsed face/cross reachability strictly inside `onChosenSide Γ_rec side` avoiding
   `Γ15_rim`.
2. `cc_extract_exitReach`: extracts an `ExitReach` witness from any `M.SameFaceSide Γ15 a b`
   crossing out of `onChosenSide Γ_rec side`.
3. `cc_Γ15_rim_props`: lifts `Γ15` (`C 15`) into `M_rim`, proving it is a separating cycle with
   `embR` sending `T.onDiskSide Γ15` to the `embR T.centerFlag` side and `T.onOuterSide Γ15` to the
   `r_rim` side.
4. `cc_outerΓ15_exit_X` / `cc_outerΓ15_exit_Y`: any cell `i` with `inRecX ctx i` (resp.
   `inRecY ctx i`) and `T.onOuterSide Γ15 (T.shrunkFace arcChoice i)` admits an `ExitReach` walk
   inside `onChosenSide Γ_RecX side_X` (resp. `side_Y`) avoiding `Γ15_rim` to a boundary flag
   `z_exit` on `rimX`, or on `Φ_XL` strictly above `uL 14`, or on `Φ_XR` strictly above `uR 14`
   (resp. `rimY_fwd`, `Φ_YL` strictly above `vL 14`, or `Φ_YR` strictly above `vR 14`).
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. Collapsed `ExitReach` extraction -/

section ExitReachSec

/-- Reachability from `a` to `z_exit` inside `onChosenSide M Γ_rec side` by alternating
`SameFace` jumps (between flags off `Γ15`) and `t2` crossings off both `Γ15` and `Γ_rec`. -/
public inductive ExitReach (M : Map) (Γ_rec : List (Fin M.F)) (side : Fin M.F)
    (Γ15 : List (Fin M.F)) : Fin M.F → Fin M.F → Prop
  | refl (a : Fin M.F) :
      onChosenSide M Γ_rec side a → ¬ M.OnCycle Γ15 a →
      ExitReach M Γ_rec side Γ15 a a
  | face (a b c : Fin M.F) :
      onChosenSide M Γ_rec side a → ¬ M.OnCycle Γ15 a →
      M.SameFace a b → ¬ M.OnCycle Γ15 b →
      ExitReach M Γ_rec side Γ15 b c →
      ExitReach M Γ_rec side Γ15 a c
  | cross (a c : Fin M.F) :
      onChosenSide M Γ_rec side a → ¬ M.OnCycle Γ15 a → ¬ M.OnCycle Γ_rec a →
      ExitReach M Γ_rec side Γ15 (M.t2 a) c →
      ExitReach M Γ_rec side Γ15 a c

private lemma cc_faceStepOff_symm {M : Map} (hM : M.IsClosed) {Γ : List (Fin M.F)} {a b : Fin M.F}
    (h : M.faceStepOff (M.OnCycle Γ) a b) : M.faceStepOff (M.OnCycle Γ) b a := by
  rcases h with (rfl | rfl) | ⟨rfl, hnot⟩
  · exact Or.inl (Or.inl (hM.t0_t0 a).symm)
  · exact Or.inl (Or.inr (hM.t1_t1 a).symm)
  · refine Or.inr ⟨(hM.t2_t2 a).symm, fun ⟨c, hc, hse⟩ => hnot ⟨c, hc, hse.trans (M.sameEdge_t2 a).symm⟩⟩

private lemma cc_eqvGen_faceStepOff_to_rt {M : Map} (hM : M.IsClosed) {Γ : List (Fin M.F)}
    {a b : Fin M.F} (h : M.SameFaceSide Γ a b) :
    Relation.ReflTransGen (M.faceStepOff (M.OnCycle Γ)) a b := by
  have hsymm : ∀ x y, Relation.ReflTransGen (M.faceStepOff (M.OnCycle Γ)) x y →
      Relation.ReflTransGen (M.faceStepOff (M.OnCycle Γ)) y x := fun x y hxy => by
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (cc_faceStepOff_symm hM hstep) ih
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | rel _ _ hstep => exact Relation.ReflTransGen.single hstep
  | symm _ _ _ ih => exact hsymm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2

private lemma cc_rt_faceStepOff_to_eqvGen {M : Map} {Γ : List (Fin M.F)} {a b : Fin M.F}
    (h : Relation.ReflTransGen (M.faceStepOff (M.OnCycle Γ)) a b) : M.SameFaceSide Γ a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

/-- Extract an `ExitReach` walk from `a` (`onChosenSide M Γ_rec side a`) to a first `Γ_rec`-crossing
flag `z_exit` along any `M.SameFaceSide Γ15 a b` path ending outside `onChosenSide M Γ_rec side`. -/
public lemma cc_extract_exitReach {M : Map} (hM : M.IsClosed)
    {Γ_rec Γ15 : List (Fin M.F)} {side a b : Fin M.F}
    (hpath : M.SameFaceSide Γ15 a b)
    (ha : onChosenSide M Γ_rec side a) (hb : ¬ onChosenSide M Γ_rec side b) :
    ∃ x z_exit : Fin M.F,
      M.SameFace a x ∧ ¬ M.OnCycle Γ15 x ∧
      ExitReach M Γ_rec side Γ15 x z_exit ∧
      M.OnCycle Γ_rec z_exit ∧ ¬ M.OnCycle Γ15 z_exit ∧
      M.SameFaceSide Γ15 z_exit b := by
  have hrt := cc_eqvGen_faceStepOff_to_rt hM hpath
  have hgo : ∀ u, Relation.ReflTransGen (M.faceStepOff (M.OnCycle Γ15)) u b →
      onChosenSide M Γ_rec side u →
      ∃ x z_exit : Fin M.F,
        M.SameFace u x ∧ ¬ M.OnCycle Γ15 x ∧
        ExitReach M Γ_rec side Γ15 x z_exit ∧
        M.OnCycle Γ_rec z_exit ∧ ¬ M.OnCycle Γ15 z_exit ∧
        M.SameFaceSide Γ15 z_exit b := by
    intro u hub
    induction hub using Relation.ReflTransGen.head_induction_on with
    | refl => intro hu; exact (hb hu).elim
    | @head u v huv hvb ih =>
      intro hu
      rcases huv with hf | ⟨rfl, hnot15⟩
      · have hsf : M.SameFace u v := Map.sameFace_iff_eqvGen.mpr (Relation.EqvGen.rel _ _ hf)
        have hv : onChosenSide M Γ_rec side v :=
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (by
            rcases hf with rfl | rfl
            · exact Or.inl (hM.t0_t0 u).symm
            · exact Or.inr (hM.t1_t1 u).symm))) hu
        obtain ⟨x, z, hvx, hxn, hER, hzrec, hzn, hzb⟩ := ih hv
        exact ⟨x, z, hsf.trans hvx, hxn, hER, hzrec, hzn, hzb⟩
      · by_cases hrec : M.OnCycle Γ_rec u
        · exact ⟨u, u, M.sameFace_refl u, hnot15, ExitReach.refl u hu hnot15, hrec, hnot15,
            Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot15⟩))
              (cc_rt_faceStepOff_to_eqvGen hvb)⟩
        · have hv : onChosenSide M Γ_rec side (M.t2 u) :=
            Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hrec⟩))) hu
          have hnot15' : ¬ M.OnCycle Γ15 (M.t2 u) := fun ⟨c, hc, hse⟩ =>
            hnot15 ⟨c, hc, hse.trans (M.sameEdge_t2 u).symm⟩
          obtain ⟨x', z, hvx', hx'n, hER', hzrec, hzn, hzb⟩ := ih hv
          exact ⟨u, z, M.sameFace_refl u, hnot15,
            ExitReach.cross u z hu hnot15 hrec
              (ExitReach.face (M.t2 u) x' z hv hnot15' hvx' hx'n hER'),
            hzrec, hzn, hzb⟩
  exact hgo a hrt ha

end ExitReachSec

/-! ## 2. Lifting `Γ15` into `M_rim` -/

section LiftGamma15

private lemma cc_embR_injective {S : Society} {R : Rendition} {T : TracedMap S R}
    (rim : RimMapData T) : Function.Injective rim.embR := by
  intro a b hab
  have hse : T.map.SameEdge a b := (rim.hMr_se a b).mp (hab ▸ rim.M_rim.toMap.sameEdge_refl _)
  rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; rw [← rim.hMr_t0] at hab; exact rim.hMr_val.1.t0_ne _ hab.symm
  · exfalso; rw [← rim.hMr_t2] at hab; exact rim.hMr_val.1.t2_ne _ hab.symm
  · exfalso; rw [← rim.hMr_t0, ← rim.hMr_t2] at hab; exact rim.hMr_val.1.t0_t2_ne _ hab.symm

/-- Lifting `Γ15 := T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)` into `M_rim` gives a
separating cycle `Γ15_rim` whose two sides correspond exactly to `T.onDiskSide Γ15` (`embR T.centerFlag`)
and `T.onOuterSide Γ15` (`r_rim`). -/
public lemma cc_Γ15_rim_props {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {s : ℕ} (hs18 : 18 ≤ s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (rim : RimMapData T) :
    let r15 : Fin s := ⟨15, by omega⟩
    let Γ15 := T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)
    let Γ15_rim := Γ15.map rim.embR
    rim.M_rim.IsCycle Γ15_rim ∧
    (∀ z : Fin T.map.F, rim.M_rim.OnCycle Γ15_rim (rim.embR z) ↔ T.map.OnCycle Γ15 z) ∧
    ¬ rim.M_rim.SameFaceSide Γ15_rim (rim.embR T.centerFlag) rim.r_rim ∧
    (∀ z : Fin T.map.F, T.onDiskSide Γ15 z →
      rim.M_rim.SameFaceSide Γ15_rim (rim.embR z) (rim.embR T.centerFlag)) ∧
    (∀ z : Fin T.map.F, T.onOuterSide Γ15 z →
      rim.M_rim.SameFaceSide Γ15_rim (rim.embR z) rim.r_rim) := by
  intro r15 Γ15 Γ15_rim
  have hΓ15_cyc : T.map.IsCycle Γ15 := T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)
  have hΓ15_sep : T.SeparatesCenter Γ15 := hN.separates r15
  have hrim_cyc : rim.M_rim.IsCycle Γ15_rim := by
    have hlen : Γ15_rim.length = Γ15.length := List.length_map _
    refine ⟨by rw [hlen]; exact hΓ15_cyc.1, ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hi : i.1 < Γ15.length := hlen ▸ i.2
      have hj : j.1 < Γ15.length := hlen ▸ j.2
      simp only [Γ15_rim, Fin.getElem_fin, List.getElem_map] at hsv
      exact hΓ15_cyc.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (Fin.val : Fin Γ15.length → ℕ) h))) ((rim.hMr_sv _ _).mp hsv)
    · intro i j hij hse
      have hi : i.1 < Γ15.length := hlen ▸ i.2
      have hj : j.1 < Γ15.length := hlen ▸ j.2
      simp only [Γ15_rim, Fin.getElem_fin, List.getElem_map] at hse
      exact hΓ15_cyc.2.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (Fin.val : Fin Γ15.length → ℕ) h))) ((rim.hMr_se _ _).mp hse)
    · intro i
      have hi : i.1 < Γ15.length := hlen ▸ i.2
      simp only [Γ15_rim, Fin.getElem_fin, List.getElem_map, hlen, rim.hMr_t0]
      exact (rim.hMr_sv _ _).mpr (hΓ15_cyc.2.2.2 ⟨i.1, hi⟩)
  have hon_iff : ∀ z : Fin T.map.F, rim.M_rim.OnCycle Γ15_rim (rim.embR z) ↔ T.map.OnCycle Γ15 z := by
    intro z; constructor
    · rintro ⟨c, hc, hse⟩
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact ⟨c0, hc0, (rim.hMr_se _ _).mp hse⟩
    · rintro ⟨c0, hc0, hse⟩
      exact ⟨rim.embR c0, List.mem_map_of_mem hc0, (rim.hMr_se _ _).mpr hse⟩
  have hdisk_ne_out : ∀ z : Fin T.map.F, T.onDiskSide Γ15 z → ¬ T.map.SameFace T.outerFlag z := by
    intro z hzd hsf
    have hzo : T.map.SameFaceSide Γ15 z T.outerFlag :=
      (Map.sameFace_iff_eqvGen.mp hsf.symm).mono fun _ _ f => Or.inl f
    exact hΓ15_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzd) hzo)
  have ht1_emb : ∀ z : Fin T.map.F, ¬ T.map.SameFace T.outerFlag z →
      rim.M_rim.t1 (rim.embR z) = rim.embR (T.map.t1 z) := by
    intro z hne
    have hne0 : ¬ T.map.SameFace T.outerFlag (T.map.t0 z) := fun h =>
      hne (h.trans (T.map.toMap.sameFace_t0 z).symm)
    have hfs := (rim.hMr_unt (T.map.t0 z) hne0).1
    have h1 : rim.M_rim.faceStep (rim.embR (T.map.t0 z)) = rim.M_rim.t1 (rim.embR z) := by
      rw [← rim.hMr_t0]; change rim.M_rim.t1 (rim.M_rim.t0 (rim.M_rim.t0 (rim.embR z))) = _
      rw [rim.hMr_val.1.t0_t0]
    have h2 : T.map.faceStep (T.map.t0 z) = T.map.t1 z := by
      change T.map.t1 (T.map.t0 (T.map.t0 z)) = _; rw [T.valid.1.t0_t0]
    rw [← h1, hfs, h2]
  -- Invariant `Q_disk w := ∃ z, w = embR z ∧ T.onDiskSide Γ15 z` under `faceStepOff (OnCycle Γ15_rim)`:
  let Q_disk : Fin rim.M_rim.F → Prop := fun w => ∃ z : Fin T.map.F, w = rim.embR z ∧ T.onDiskSide Γ15 z
  have hQ_step : ∀ a b, rim.M_rim.toMap.faceStepOff (rim.M_rim.OnCycle Γ15_rim) a b →
      Q_disk a → Q_disk b := by
    rintro a b hstep ⟨z, rfl, hzd⟩
    rcases hstep with (rfl | rfl) | ⟨rfl, hnot⟩
    · exact ⟨T.map.t0 z, rim.hMr_t0 z,
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 z).symm))) hzd⟩
    · exact ⟨T.map.t1 z, ht1_emb z (hdisk_ne_out z hzd),
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (T.valid.1.t1_t1 z).symm))) hzd⟩
    · have hnotT : ¬ T.map.OnCycle Γ15 z := fun h => hnot ((hon_iff z).mpr h)
      exact ⟨T.map.t2 z, rim.hMr_t2 z,
        Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotT⟩))) hzd⟩
  have hQ_inv : ∀ a b, rim.M_rim.SameFaceSide Γ15_rim a b → (Q_disk a ↔ Q_disk b) := by
    intro a b hab
    induction hab with
    | refl => exact Iff.rfl
    | rel x y hxy => exact ⟨hQ_step x y hxy, hQ_step y x (cc_faceStepOff_symm rim.hMr_val.1 hxy)⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hnot_Q_rim : ¬ Q_disk rim.r_rim := by
    rintro ⟨z, hz, _⟩
    have hSpos : 0 < S.sites.length := by
      have hlen := rim.hfl_r
      have hpos : 0 < rim.M_rim.faceLength rim.r_rim := rim.hMr_val.1.faceLength_pos rim.r_rim
      omega
    exact rim.hr_new 0 hSpos z (hz ▸ rim.M_rim.toMap.sameEdge_refl _)
  have hsep_rim : ¬ rim.M_rim.SameFaceSide Γ15_rim (rim.embR T.centerFlag) rim.r_rim := fun h =>
    hnot_Q_rim ((hQ_inv _ _ h).mp ⟨T.centerFlag, rfl, Relation.EqvGen.refl _⟩)
  -- Lift `T.onDiskSide Γ15 z` step-by-step:
  have hdisk_lift : ∀ z : Fin T.map.F, T.onDiskSide Γ15 z →
      rim.M_rim.SameFaceSide Γ15_rim (rim.embR z) (rim.embR T.centerFlag) := by
    intro z hzd
    have hrt := cc_eqvGen_faceStepOff_to_rt T.valid.1 hzd
    have hgo : ∀ u, Relation.ReflTransGen (T.map.toMap.faceStepOff (T.map.OnCycle Γ15)) u T.centerFlag →
        rim.M_rim.SameFaceSide Γ15_rim (rim.embR u) (rim.embR T.centerFlag) := by
      intro u hu
      induction hu using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.EqvGen.refl _
      | @head u v huv hvc ih =>
        have hud : T.onDiskSide Γ15 u :=
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ huv) (cc_rt_faceStepOff_to_eqvGen hvc)
        have hstep_rim : rim.M_rim.SameFaceSide Γ15_rim (rim.embR u) (rim.embR v) := by
          rcases huv with (rfl | rfl) | ⟨rfl, hnot⟩
          · rw [← rim.hMr_t0]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
          · rw [← ht1_emb u (hdisk_ne_out u hud)]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
          · rw [← rim.hMr_t2]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => hnot ((hon_iff u).mp h)⟩)
        exact Relation.EqvGen.trans _ _ _ hstep_rim ih
    exact hgo z hrt
  -- `T.onOuterSide Γ15 z` goes to the `r_rim` side by `cycle_two_sides`:
  have houter_lift : ∀ z : Fin T.map.F, T.onOuterSide Γ15 z →
      rim.M_rim.SameFaceSide Γ15_rim (rim.embR z) rim.r_rim := by
    intro z hzo
    have hnot_d : ¬ T.onDiskSide Γ15 z :=
      (T.onDiskSide_iff_not_onOuterSide hΓ15_cyc hΓ15_sep z).not.mpr (not_not.mpr hzo)
    have hnot_Qz : ¬ Q_disk (rim.embR z) := fun ⟨z', hz', hz'd⟩ =>
      hnot_d (cc_embR_injective rim hz' ▸ hz'd)
    have hnot_ctr : ¬ rim.M_rim.SameFaceSide Γ15_rim (rim.embR z) (rim.embR T.centerFlag) := fun h =>
      hnot_Qz ((hQ_inv _ _ h).mpr ⟨T.centerFlag, rfl, Relation.EqvGen.refl _⟩)
    obtain ⟨_, _, htwo⟩ := rim.M_rim.toMap.cycle_two_sides rim.hMr_val.1 rim.hMr_chi hrim_cyc
    have hne : Γ15_rim ≠ [] := List.ne_nil_of_length_pos hrim_cyc.1
    let c0 := Γ15_rim[0]'hrim_cyc.1
    have hc0 : c0 ∈ Γ15_rim := List.getElem_mem hrim_cyc.1
    rcases htwo c0 hc0 (rim.embR T.centerFlag) with hct | hct <;>
    rcases htwo c0 hc0 rim.r_rim with hrm | hrm <;>
    rcases htwo c0 hc0 (rim.embR z) with hzf | hzf
    · exact (hsep_rim (Relation.EqvGen.trans _ _ _ hct (Relation.EqvGen.symm _ _ hrm))).elim
    · exact (hsep_rim (Relation.EqvGen.trans _ _ _ hct (Relation.EqvGen.symm _ _ hrm))).elim
    · exact (hnot_ctr (Relation.EqvGen.trans _ _ _ hzf (Relation.EqvGen.symm _ _ hct))).elim
    · exact Relation.EqvGen.trans _ _ _ hzf (Relation.EqvGen.symm _ _ hrm)
    · exact Relation.EqvGen.trans _ _ _ hzf (Relation.EqvGen.symm _ _ hrm)
    · exact (hnot_ctr (Relation.EqvGen.trans _ _ _ hzf (Relation.EqvGen.symm _ _ hct))).elim
    · exact (hsep_rim (Relation.EqvGen.trans _ _ _ hct (Relation.EqvGen.symm _ _ hrm))).elim
    · exact (hsep_rim (Relation.EqvGen.trans _ _ _ hct (Relation.EqvGen.symm _ _ hrm))).elim
  exact ⟨hrim_cyc, hon_iff, hsep_rim, hdisk_lift, houter_lift⟩

end LiftGamma15

/-! ## 3. Cut-side chord position bound (`j < idx(u14)`) and `Exit` theorems -/

section CutSideExit

/-- If a subpath `P_s` of `S.graph` has a simple subpath between indices `ka < kb` whose edges all
lie in `C.edges`, whose endpoints `a = P_s.verts[ka]`, `b = P_s.verts[kb]` are nodes of `R.map` with
no nodes strictly between them, and `i` (`i.1 ≠ R.center`) owns `P_s.edges[ka]`, then
`(T.cellData i hi).chord a b` lies on `T.fullTrace hR hG hAv`. -/
public lemma cc_chord_on_fullTrace_of_subpath {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C)
    {P_s : Path} (hPs : P_s.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    {ka kb : ℕ} (hkab : ka < kb) (hkb : kb < P_s.verts.length)
    (ha_nd : R.map.IsNode (P_s.verts[ka]'(by omega)))
    (hb_nd : R.map.IsNode (P_s.verts[kb]'hkb))
    (hno_mid : ∀ t (ht : t < P_s.verts.length), ka < t → t < kb → ¬ R.map.IsNode (P_s.verts[t]'ht))
    (hV_in_C : ∀ t (ht : t < P_s.verts.length), ka ≤ t → t ≤ kb → P_s.verts[t]'ht ∈ C.verts)
    (hE_in_C : ∀ t (ht : t < P_s.edges.length), ka ≤ t → t < kb → P_s.edges[t]'ht ∈ C.edges)
    {i : Fin R.cells.length} (hi : i.1 ≠ R.center)
    (he_i : P_s.edges[ka]'(by have := hPs.2.2.1; omega) ∈ R.cells[i].edges)
    (ha_p : P_s.verts[ka]'(by omega) ∈ R.cells[i].ports)
    (hb_p : P_s.verts[kb]'hkb ∈ R.cells[i].ports) :
    T.map.OnCycle (T.fullTrace hR hG hAv)
      ((T.cellData i hi).chord (P_s.verts[ka]'(by omega)) (P_s.verts[kb]'hkb)) := by
  classical
  have hC := hG.1
  have hLpos : 0 < C.verts.length := hC.1
  have hL : C.verts.length = C.edges.length := hC.2.1.symm
  have hC_nd : C.verts.Nodup := hC.2.2.1
  have hEL : P_s.edges.length + 1 = P_s.verts.length := hPs.2.2.1
  -- All edges `P_s.edges[t]` (`ka ≤ t < kb`) are owned by the same cell `i`:
  have hall_i : ∀ t (ht : t < P_s.edges.length), ka ≤ t → t < kb → P_s.edges[t]'ht ∈ R.cells[i].edges := by
    intro t
    induction t with
    | zero =>
      intro ht h1 _
      have h0 : ka = 0 := by omega
      have heq : P_s.edges[0]'ht = P_s.edges[ka]'(by omega) := by congr 1; exact h0.symm
      rw [heq]; exact he_i
    | succ t ih =>
      intro ht h1 h2
      by_cases hb : t + 1 = ka
      · have heq : P_s.edges[t + 1]'ht = P_s.edges[ka]'(by omega) := by congr 1
        rw [heq]; exact he_i
      · have hprev := ih (by omega) (by omega) (by omega)
        have ht1_lt : t + 1 < P_s.verts.length := by omega
        have hnot_nd := hno_mid (t + 1) ht1_lt (by omega) h2
        obtain ⟨hlt_t, _, hJt⟩ := hPs.2.2.2.2 ⟨t, by omega⟩
        obtain ⟨hlt_t1, _, hJt1⟩ := hPs.2.2.2.2 ⟨t + 1, ht⟩
        rw [List.getD_eq_getElem _ _ (by omega : t < P_s.verts.length),
            List.getD_eq_getElem _ _ ht1_lt] at hJt
        rw [List.getD_eq_getElem _ _ ht1_lt,
            List.getD_eq_getElem _ _ (by omega : t + 1 + 1 < P_s.verts.length)] at hJt1
        have hv_i : P_s.verts[t + 1]'ht1_lt ∈ R.cells[i].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hprev
          rcases hJt with ⟨_, h2'⟩ | ⟨h1', _⟩; exact h2'.symm ▸ hv2; exact h1'.symm ▸ hv1
        let j := Rendition.cellOfEdge hR hlt_t1
        have hj_mem : P_s.edges[t + 1]'ht ∈ R.cells[j].edges := Rendition.cellOfEdge_mem hR hlt_t1
        have hv_j : P_s.verts[t + 1]'ht1_lt ∈ R.cells[j].verts := by
          obtain ⟨_, hv1, hv2⟩ := hR.edge_ends_in_cell (List.getElem_mem j.2) hj_mem
          rcases hJt1 with ⟨h1', _⟩ | ⟨_, h2'⟩; exact h1'.symm ▸ hv1; exact h2'.symm ▸ hv2
        have hij : i = j := by
          by_contra hne; exact hnot_nd (hR.shared_vert_is_node hne hv_i hv_j)
        exact hij ▸ hj_mem
  -- For each `t` with `ka ≤ t < kb`, `P_s.edges[t]` equals `C.edges[q]` for some `q < L`, joining
  -- `C.verts[q]` and `C.verts[(q + 1) % L]`:
  have hstep_edge : ∀ t (ht : t < P_s.edges.length), ka ≤ t → t < kb →
      ∃ (q : ℕ) (hq : q < C.verts.length),
        C.edges[q]'(by omega) = P_s.edges[t]'ht ∧
        ((C.verts[q]'hq = P_s.verts[t]'(by omega) ∧ C.verts[(q + 1) % C.verts.length]'(Nat.mod_lt _ hLpos) = P_s.verts[t + 1]'(by omega)) ∨
         (C.verts[q]'hq = P_s.verts[t + 1]'(by omega) ∧ C.verts[(q + 1) % C.verts.length]'(Nat.mod_lt _ hLpos) = P_s.verts[t]'(by omega))) := by
    intro t ht h1 h2
    obtain ⟨q, hqe, hgq⟩ := List.mem_iff_getElem.mp (hE_in_C t ht h1 h2)
    have hq : q < C.verts.length := by omega
    obtain ⟨hlt_t, _, hJt⟩ := hPs.2.2.2.2 ⟨t, ht⟩
    rw [List.getD_eq_getElem _ _ (by omega : t < P_s.verts.length),
        List.getD_eq_getElem _ _ (by omega : t + 1 < P_s.verts.length)] at hJt
    have hJc := hC.edge_joins ⟨q, hqe⟩
    simp only [Fin.getElem_fin] at hJc hJt
    have hge_edge : S.graph.edge ⟨C.edges[q]'hqe, hC.edge_lt ⟨q, hqe⟩⟩ = S.graph.edge ⟨P_s.edges[t]'ht, hlt_t⟩ := by
      congr 1; exact Fin.ext hgq
    rw [hge_edge] at hJc
    refine ⟨q, hq, hgq, ?_⟩
    rcases hJc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> rcases hJt with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact Or.inl ⟨hc1.symm.trans hp1, hc2.symm.trans hp2⟩
    · exact Or.inr ⟨hc1.symm.trans hp1, hc2.symm.trans hp2⟩
    · exact Or.inr ⟨hc2.symm.trans hp2, hc1.symm.trans hp1⟩
    · exact Or.inl ⟨hc2.symm.trans hp2, hc1.symm.trans hp1⟩
  -- Check `C.verts.length ≥ 2` (since `a ≠ b` are both in `C.verts`):
  have hne_ab : P_s.verts[ka]'(by omega) ≠ P_s.verts[kb]'hkb := fun h => by
    have := (hPs.2.1.getElem_inj_iff).mp h; omega
  have hL2 : 2 ≤ C.verts.length := by
    obtain ⟨pa, hpa, hga⟩ := List.mem_iff_getElem.mp (hV_in_C ka (by omega) le_rfl (le_of_lt hkab))
    obtain ⟨pb, hpb, hgb⟩ := List.mem_iff_getElem.mp (hV_in_C kb hkb (le_of_lt hkab) le_rfl)
    have hne : pa ≠ pb := fun h => hne_ab (hga.symm.trans ((by subst h; rfl : C.verts[pa]'hpa = C.verts[pb]'hpb).trans hgb))
    omega
  -- Look at the first step `t = ka`: it goes either forward or backward along `C`!
  obtain ⟨q0, hq0, hq0_e, hq0_dir⟩ := hstep_edge ka (by omega) le_rfl hkab
  -- Local cyclic distance and `nodePositions` helpers:
  let cycDist : ℕ → ℕ → ℕ → ℕ := fun L a b => if a ≤ b then b - a else L - a + b
  have hcd_pos : ∀ {L a b : ℕ}, a < L → b < L → a ≠ b → 0 < cycDist L a b := fun {L a b} ha hb hne => by
    dsimp only [cycDist]; split_ifs <;> omega
  have hadd_cd : ∀ {L a b : ℕ}, a < L → b < L → (a + cycDist L a b) % L = b := fun {L a b} ha hb => by
    dsimp only [cycDist]; split_ifs with h
    · rw [show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
    · rw [show a + (L - a + b) = b + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  let ps := nodePositions R C
  have hmem_ps : ∀ k : Fin C.verts.length, k ∈ ps ↔ R.map.IsNode (C.verts[k.1]'k.2) := fun k => by
    simp [ps, nodePositions]
  have hps_sm : ∀ a b : Fin ps.length, a < b → ps[a] < ps[b] := by
    have hpw : (List.finRange C.verts.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
    have hpw_ps := hpw.sublist (List.filter_sublist : ps.Sublist (List.finRange C.verts.length))
    rw [List.pairwise_iff_getElem] at hpw_ps
    intro a b hab; exact hpw_ps a.1 b.1 a.2 b.2 hab
  have hps_len_eq : ps.length = (Rendition.cycleNodes R C).length := by
    have hmap : ps.map (fun k : Fin C.verts.length => C.verts[k.1]'k.2) = Rendition.cycleNodes R C := by
      unfold ps nodePositions Rendition.cycleNodes
      have h1 : (List.finRange C.verts.length).map (fun k : Fin C.verts.length => C.verts[k.1]'k.2) = C.verts :=
        List.ext_getElem (by simp) fun i hi _ => by simp
      conv_rhs => rw [← h1, List.filter_map]
      rfl
    rw [← hmap, List.length_map]
  have hps_len2 : 2 ≤ ps.length := by
    have := hG.cycleNodes_length_ge_two hR; omega
  have hΓ_len : (T.fullTrace hR hG hAv).length = ps.length := by
    rw [TracedMap.fullTrace_length, hps_len_eq]
  -- Helper: if a consecutive node-pair `(pa, pb)` on `C` has `pa` owning an edge in cell `i`,
  -- then `(T.cellData i hi).chord C[pa] C[pb] ∈ T.fullTrace hR hG hAv`!
  have hpair_in_trace : ∀ (pa pb : Fin C.verts.length) (hne : pa ≠ pb),
      R.map.IsNode (C.verts[pa.1]'pa.2) → R.map.IsNode (C.verts[pb.1]'pb.2) →
      (∀ d, 0 < d → d < cycDist C.verts.length pa.1 pb.1 →
        ¬ R.map.IsNode (C.verts[(pa.1 + d) % C.verts.length]'(Nat.mod_lt _ hLpos))) →
      C.edges[pa.1]'(by omega) ∈ R.cells[i].edges →
      (T.cellData i hi).chord (C.verts[pa.1]'pa.2) (C.verts[pb.1]'pb.2) ∈ T.fullTrace hR hG hAv := by
    intro pa pb hne hpa_nd hpb_nd hno_d he_pa
    have hpa_mem : pa ∈ ps := (hmem_ps pa).mpr hpa_nd
    obtain ⟨idx, hidx, hgidx⟩ := List.mem_iff_getElem.mp hpa_mem
    have hnext_eq : ps[(idx + 1) % ps.length]'(Nat.mod_lt _ (by omega)) = pb := by
      let b' := ps[(idx + 1) % ps.length]'(Nat.mod_lt _ (by omega))
      have hb'_nd : R.map.IsNode (C.verts[b'.1]'b'.2) :=
        (hmem_ps b').mp (List.getElem_mem _)
      have hpa_ne_b' : pa ≠ b' := by
        intro heq
        have hidx_ne : idx ≠ (idx + 1) % ps.length := by
          by_cases h : idx + 1 < ps.length
          · rw [Nat.mod_eq_of_lt h]; omega
          · rw [show idx + 1 = ps.length by omega, Nat.mod_self]; omega
        rcases lt_or_gt_of_ne hidx_ne with h1 | h2
        · have := hps_sm ⟨idx, hidx⟩ ⟨(idx + 1) % ps.length, Nat.mod_lt _ (by omega)⟩ h1
          simp only [Fin.getElem_fin, hgidx] at this; exact absurd (this.trans_eq heq.symm) (lt_irrefl _)
        · have := hps_sm ⟨(idx + 1) % ps.length, Nat.mod_lt _ (by omega)⟩ ⟨idx, hidx⟩ h2
          simp only [Fin.getElem_fin, hgidx] at this; exact absurd (this.trans_eq heq) (lt_irrefl _)
      have hcd1 : 0 < cycDist C.verts.length pa.1 b'.1 := hcd_pos pa.2 b'.2 (fun h => hpa_ne_b' (Fin.ext h))
      have hcd2 : 0 < cycDist C.verts.length pa.1 pb.1 := hcd_pos pa.2 pb.2 (fun h => hne (Fin.ext h))
      have hpb_mem : pb ∈ ps := (hmem_ps pb).mpr hpb_nd
      obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hpb_mem
      have hle1 : cycDist C.verts.length pa.1 b'.1 ≤ cycDist C.verts.length pa.1 pb.1 := by
        dsimp only [cycDist]
        by_cases h1 : idx + 1 < ps.length
        · have hb'eq : b' = ps[idx + 1]'h1 := by dsimp only [b']; congr 1; exact Nat.mod_eq_of_lt h1
          have hlt_ab : pa.1 < b'.1 := by
            have := hps_sm ⟨idx, hidx⟩ ⟨idx + 1, h1⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
            simp only [Fin.getElem_fin, hgidx, ← hb'eq] at this; exact this
          rw [if_pos (le_of_lt hlt_ab)]
          by_cases hji : idx < j
          · have hlt_aj : pa.1 < pb.1 := by
              have := hps_sm ⟨idx, hidx⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr hji)
              simp only [Fin.getElem_fin, hgidx, hgj] at this; exact this
            have hle_bj : b'.1 ≤ pb.1 := by
              by_cases hje : idx + 1 = j
              · subst hje; rw [hb'eq, hgj]
              · have := hps_sm ⟨idx + 1, h1⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr (by omega))
                simp only [Fin.getElem_fin, ← hb'eq, hgj] at this; exact le_of_lt this
            rw [if_pos (le_of_lt hlt_aj)]; omega
          · have hlt_ja : pb.1 < pa.1 := by
              have hne_ji : j ≠ idx := fun h => hne (hgidx.symm.trans ((by subst h; rfl : ps[idx]'hidx = ps[j]'hj).trans hgj))
              have := hps_sm ⟨j, hj⟩ ⟨idx, hidx⟩ (Fin.mk_lt_mk.mpr (by omega))
              simp only [Fin.getElem_fin, hgidx, hgj] at this; exact this
            rw [if_neg (not_le_of_gt hlt_ja)]; have := b'.2; omega
        · have hb'eq : b' = ps[0]'(by omega) := by
            dsimp only [b']; congr 1; rw [show idx + 1 = ps.length by omega, Nat.mod_self]
          have hlt_ba : b'.1 < pa.1 := by
            have := hps_sm ⟨0, by omega⟩ ⟨idx, hidx⟩ (Fin.mk_lt_mk.mpr (by omega))
            simp only [Fin.getElem_fin, hgidx, ← hb'eq] at this; exact this
          rw [if_neg (not_le_of_gt hlt_ba)]
          have hne_ji : j ≠ idx := fun h => hne (hgidx.symm.trans ((by subst h; rfl : ps[idx]'hidx = ps[j]'hj).trans hgj))
          have hlt_ja : pb.1 < pa.1 := by
            have := hps_sm ⟨j, hj⟩ ⟨idx, hidx⟩ (Fin.mk_lt_mk.mpr (by omega))
            simp only [Fin.getElem_fin, hgidx, hgj] at this; exact this
          have hle_bj : b'.1 ≤ pb.1 := by
            by_cases hj0 : j = 0
            · subst hj0; rw [hb'eq, hgj]
            · have := hps_sm ⟨0, by omega⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr (by omega))
              simp only [Fin.getElem_fin, ← hb'eq, hgj] at this; exact le_of_lt this
          rw [if_neg (not_le_of_gt hlt_ja)]; omega
      have hle2 : cycDist C.verts.length pa.1 pb.1 ≤ cycDist C.verts.length pa.1 b'.1 := by
        by_contra hgt
        have hlt : cycDist C.verts.length pa.1 b'.1 < cycDist C.verts.length pa.1 pb.1 := by omega
        have hmod : (pa.1 + cycDist C.verts.length pa.1 b'.1) % C.verts.length = b'.1 := hadd_cd pa.2 b'.2
        exact hno_d (cycDist C.verts.length pa.1 b'.1) hcd1 hlt (by simpa only [hmod] using hb'_nd)
      have heq_d : cycDist C.verts.length pa.1 b'.1 = cycDist C.verts.length pa.1 pb.1 := le_antisymm hle1 hle2
      have h1 := hadd_cd pa.2 b'.2
      have h2 := hadd_cd pa.2 pb.2
      rw [heq_d] at h1
      exact Fin.ext (h1.symm.trans h2)
    have hcell_eq : Rendition.cycleCellAt hR hC pa.1 = i := by
      have hce := Rendition.cycleCellAt_eq_of_lt hR hC pa.2
      rw [hce]
      obtain ⟨_, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 _ (hC.edge_lt ⟨pa.1, by omega⟩)
      exact (huniq _ (Rendition.cellOfEdge_mem hR (hC.edge_lt ⟨pa.1, by omega⟩))).trans (huniq i he_pa).symm
    have hget : (T.fullTrace hR hG hAv)[idx]'(by omega) =
        (T.cellData i hi).chord (C.verts[pa.1]'pa.2) (C.verts[pb.1]'pb.2) := by
      unfold TracedMap.fullTrace
      rw [List.getElem_ofFn]
      have hchord_congr : ∀ {j₁ j₂ : Fin R.cells.length} (hj₁ : j₁.1 ≠ R.center) (hj₂ : j₂.1 ≠ R.center),
          j₁ = j₂ → ∀ u v, (T.cellData j₁ hj₁).chord u v = (T.cellData j₂ hj₂).chord u v := by
        rintro j₁ j₂ hj₁ hj₂ rfl u v; rfl
      simp only [Fin.getElem_fin]
      have hpa_eq : (nodePositions R C)[idx]'hidx = pa := hgidx
      have hpb_eq : (nodePositions R C)[(idx + 1) % (nodePositions R C).length]'(Nat.mod_lt _ (by change 0 < ps.length; omega)) = pb := hnext_eq
      rw [hchord_congr _ hi (by rw [hpa_eq]; exact hcell_eq)]
      simp only [hpa_eq, hpb_eq]
    exact hget ▸ List.getElem_mem (by omega)
  -- Track the two directions along `C`:
  rcases hq0_dir with ⟨hq0_a, hq0_next⟩ | ⟨hq0_next, hq0_a⟩
  · -- Forward along `C`: `P_s[ka + d] = C[(q0 + d) % L]` for all `d ≤ kb - ka`!
    have hfwd : ∀ d (hd : d ≤ kb - ka),
        P_s.verts[ka + d]'(by omega) = C.verts[(q0 + d) % C.verts.length]'(Nat.mod_lt _ hLpos) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd
        rcases d with _ | _ | d'
        · simp only [Nat.add_zero, Nat.mod_eq_of_lt hq0]; exact hq0_a.symm
        · exact hq0_next.symm
        · have hprev := ih (d' + 1) (by omega) (by omega)
          have hprev2 := ih d' (by omega) (by omega)
          obtain ⟨qt, hqt, hqt_e, hqt_dir⟩ := hstep_edge (ka + d' + 1) (by omega) (by omega) (by omega)
          have hidx_eq : ka + (d' + 1) = ka + d' + 1 := by omega
          have hidx2_eq : ka + (d' + 2) = ka + d' + 1 + 1 := by omega
          have hprev' : P_s.verts[ka + d' + 1]'(by omega) = C.verts[(q0 + (d' + 1)) % C.verts.length]'(Nat.mod_lt _ hLpos) := by
            have hge : P_s.verts[ka + d' + 1]'(by omega) = P_s.verts[ka + (d' + 1)]'(by omega) := by congr 1
            exact hge.trans hprev
          rcases hqt_dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hqt_val : qt = (q0 + (d' + 1)) % C.verts.length :=
              (hC_nd.getElem_inj_iff).mp (h1.trans hprev')
            have hge2 : P_s.verts[ka + (d' + 2)]'(by omega) = P_s.verts[ka + d' + 1 + 1]'(by omega) := by congr 1
            rw [hge2, ← h2, hqt_val]; congr 1; rw [Nat.mod_add_mod]; congr 1
          · have hqt1_val : (qt + 1) % C.verts.length = (q0 + (d' + 1)) % C.verts.length :=
              (hC_nd.getElem_inj_iff).mp (h2.trans hprev')
            have hqt_val : qt = (q0 + d') % C.verts.length := by
              have hmod : (qt + 1) % C.verts.length = ((q0 + d') % C.verts.length + 1) % C.verts.length := by
                rw [hqt1_val, Nat.mod_add_mod]; congr 1
              have hlt1 := Nat.mod_lt (q0 + d') hLpos
              by_cases hA : qt + 1 < C.verts.length <;> by_cases hB : (q0 + d') % C.verts.length + 1 < C.verts.length
              · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hmod; omega
              · rw [Nat.mod_eq_of_lt hA, show (q0 + d') % C.verts.length + 1 = C.verts.length by omega, Nat.mod_self] at hmod; omega
              · rw [show qt + 1 = C.verts.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hB] at hmod; omega
              · omega
            have hdup : P_s.verts[ka + (d' + 2)]'(by omega) = P_s.verts[ka + d']'(by omega) := by
              have hge2 : P_s.verts[ka + (d' + 2)]'(by omega) = P_s.verts[ka + d' + 1 + 1]'(by omega) := by congr 1
              rw [hge2, ← h1, hprev2]; congr 1
            have := (hPs.2.1.getElem_inj_iff).mp hdup; omega
    have hd_lt_L : kb - ka < C.verts.length := by
      by_contra hge
      have hdup : P_s.verts[ka + C.verts.length]'(by omega) = P_s.verts[ka]'(by omega) := by
        have h0 := hfwd 0 (Nat.zero_le _); simp only [Nat.add_zero] at h0
        rw [hfwd C.verts.length (by omega), h0]; congr 1; simp
      have := (hPs.2.1.getElem_inj_iff).mp hdup; omega
    let pa : Fin C.verts.length := ⟨q0, hq0⟩
    let pb : Fin C.verts.length := ⟨(q0 + (kb - ka)) % C.verts.length, Nat.mod_lt _ hLpos⟩
    have hga : C.verts[pa.1]'pa.2 = P_s.verts[ka]'(by omega) := hq0_a
    have hgb : C.verts[pb.1]'pb.2 = P_s.verts[kb]'hkb := by
      have h := hfwd (kb - ka) le_rfl
      have hk_eq : ka + (kb - ka) = kb := by omega
      simpa only [hk_eq] using h.symm
    have hcd : cycDist C.verts.length pa.1 pb.1 = kb - ka := by
      dsimp only [cycDist, pa, pb]
      by_cases hwrap : q0 + (kb - ka) < C.verts.length
      · rw [Nat.mod_eq_of_lt hwrap]; split_ifs <;> omega
      · have hmod : (q0 + (kb - ka)) % C.verts.length = q0 + (kb - ka) - C.verts.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; split_ifs <;> omega
    have hmem := hpair_in_trace pa pb (fun h => hne_ab (hga.symm.trans ((congrArg (fun x : Fin C.verts.length => C.verts[x.1]'x.2) h).trans hgb)))
      (hga.symm ▸ ha_nd) (hgb.symm ▸ hb_nd) (fun d hd0 hdlt => by
        rw [hcd] at hdlt
        have h := hfwd d (le_of_lt hdlt)
        exact h ▸ hno_mid (ka + d) (by omega) (by omega) (by omega))
      (by dsimp only [pa]; rw [hq0_e]; exact he_i)
    rw [hga, hgb] at hmem
    exact ⟨_, hmem, T.map.toMap.sameEdge_refl _⟩
  · -- Backward along `C`: `P_s[ka + d] = C[(q0 + 1 + L - d) % L]` (i.e. `C[(pb + (kb - ka - d)) % L]`)!
    have hL_ge1 : 1 ≤ C.verts.length := by omega
    have hbwd : ∀ d (hd : d ≤ kb - ka),
        P_s.verts[ka + d]'(by omega) =
          C.verts[(q0 + 1 + d * (C.verts.length - 1)) % C.verts.length]'(Nat.mod_lt _ hLpos) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd
        rcases d with _ | _ | d'
        · simp only [Nat.add_zero, Nat.zero_mul]; exact hq0_a.symm
        · have hmod : (q0 + 1 + 1 * (C.verts.length - 1)) % C.verts.length = q0 := by
            rw [show q0 + 1 + 1 * (C.verts.length - 1) = q0 + C.verts.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq0]
          rw [← hq0_next]; congr 1; exact hmod.symm
        · have hprev := ih (d' + 1) (by omega) (by omega)
          have hprev2 := ih d' (by omega) (by omega)
          obtain ⟨qt, hqt, hqt_e, hqt_dir⟩ := hstep_edge (ka + d' + 1) (by omega) (by omega) (by omega)
          have hidx_eq : ka + (d' + 1) = ka + d' + 1 := by omega
          have hidx2_eq : ka + (d' + 2) = ka + d' + 1 + 1 := by omega
          have hprev' : P_s.verts[ka + d' + 1]'(by omega) =
              C.verts[(q0 + 1 + (d' + 1) * (C.verts.length - 1)) % C.verts.length]'(Nat.mod_lt _ hLpos) := by
            have hge : P_s.verts[ka + d' + 1]'(by omega) = P_s.verts[ka + (d' + 1)]'(by omega) := by congr 1
            exact hge.trans hprev
          rcases hqt_dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · -- Step went forward (`qt → qt + 1`), which must return to `d'`, contradicting `Nodup`!
            have hqt_val : qt = (q0 + 1 + (d' + 1) * (C.verts.length - 1)) % C.verts.length :=
              (hC_nd.getElem_inj_iff).mp (h1.trans hprev')
            have hmod : (qt + 1) % C.verts.length = (q0 + 1 + d' * (C.verts.length - 1)) % C.verts.length := by
              rw [hqt_val, Nat.mod_add_mod]
              have hstep : q0 + 1 + (d' + 1) * (C.verts.length - 1) + 1 =
                  (q0 + 1 + d' * (C.verts.length - 1)) + C.verts.length := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              rw [hstep, Nat.add_mod_right]
            have hdup : P_s.verts[ka + (d' + 2)]'(by omega) = P_s.verts[ka + d']'(by omega) := by
              have hge2 : P_s.verts[ka + (d' + 2)]'(by omega) = P_s.verts[ka + d' + 1 + 1]'(by omega) := by congr 1
              rw [hge2, ← h2, hprev2]; congr 1
            have := (hPs.2.1.getElem_inj_iff).mp hdup; omega
          · -- Step went backward (`qt + 1 → qt`)!
            have hqt1_val : (qt + 1) % C.verts.length = (q0 + 1 + (d' + 1) * (C.verts.length - 1)) % C.verts.length :=
              (hC_nd.getElem_inj_iff).mp (h2.trans hprev')
            have hqt_val : qt = (q0 + 1 + (d' + 2) * (C.verts.length - 1)) % C.verts.length := by
              have hstep : q0 + 1 + (d' + 2) * (C.verts.length - 1) + 1 =
                  (q0 + 1 + (d' + 1) * (C.verts.length - 1)) + C.verts.length := by
                rw [show d' + 2 = (d' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
              have hmod : (qt + 1) % C.verts.length = ((q0 + 1 + (d' + 2) * (C.verts.length - 1)) % C.verts.length + 1) % C.verts.length := by
                rw [hqt1_val, Nat.mod_add_mod, hstep, Nat.add_mod_right]
              have hlt2 := Nat.mod_lt (q0 + 1 + (d' + 2) * (C.verts.length - 1)) hLpos
              by_cases hA : qt + 1 < C.verts.length <;>
              by_cases hB : (q0 + 1 + (d' + 2) * (C.verts.length - 1)) % C.verts.length + 1 < C.verts.length
              · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hmod; omega
              · rw [Nat.mod_eq_of_lt hA, show (q0 + 1 + (d' + 2) * (C.verts.length - 1)) % C.verts.length + 1 = C.verts.length by omega, Nat.mod_self] at hmod; omega
              · rw [show qt + 1 = C.verts.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hB] at hmod; omega
              · omega
            have hge2 : P_s.verts[ka + (d' + 2)]'(by omega) = P_s.verts[ka + d' + 1 + 1]'(by omega) := by congr 1
            rw [hge2, ← h1]; congr 1
    have hd_lt_L : kb - ka < C.verts.length := by
      by_contra hge
      have hdup : P_s.verts[ka + C.verts.length]'(by omega) = P_s.verts[ka]'(by omega) := by
        have h0 := hbwd 0 (Nat.zero_le _); simp only [Nat.add_zero, Nat.zero_mul] at h0
        rw [hbwd C.verts.length (by omega), h0]; congr 1
        rw [Nat.mul_comm, Nat.add_mul_mod_self_right]
      have := (hPs.2.1.getElem_inj_iff).mp hdup; omega
    let pb : Fin C.verts.length := ⟨(q0 + 1 + (kb - ka) * (C.verts.length - 1)) % C.verts.length, Nat.mod_lt _ hLpos⟩
    let pa : Fin C.verts.length := ⟨(q0 + 1) % C.verts.length, Nat.mod_lt _ hLpos⟩
    have hga : C.verts[pa.1]'pa.2 = P_s.verts[ka]'(by omega) := hq0_a
    have hgb : C.verts[pb.1]'pb.2 = P_s.verts[kb]'hkb := by
      have h := hbwd (kb - ka) le_rfl
      have hge : P_s.verts[ka + (kb - ka)]'(by omega) = P_s.verts[kb]'hkb := by congr 1; omega
      exact (hge.symm.trans h).symm
    have hfwd_pb : ∀ d (hd : d ≤ kb - ka),
        C.verts[(pb.1 + d) % C.verts.length]'(Nat.mod_lt _ hLpos) = P_s.verts[kb - d]'(by omega) := by
      intro d hd
      have h := hbwd (kb - ka - d) (by omega)
      have hge : P_s.verts[kb - d]'(by omega) = P_s.verts[ka + (kb - ka - d)]'(by omega) := by congr 1; omega
      rw [hge, h]; congr 1
      dsimp only [pb]; rw [Nat.mod_add_mod]
      have hsum : q0 + 1 + (kb - ka) * (C.verts.length - 1) + d =
          q0 + 1 + (kb - ka - d) * (C.verts.length - 1) + d * C.verts.length := by
        have h1 : (kb - ka) * (C.verts.length - 1) = (kb - ka - d) * (C.verts.length - 1) + d * (C.verts.length - 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        have h2 : d * (C.verts.length - 1) + d = d * C.verts.length := by
          have : d * (C.verts.length - 1) + d * 1 = d * (C.verts.length - 1 + 1) := (Nat.mul_add d _ 1).symm
          rw [Nat.mul_one, show C.verts.length - 1 + 1 = C.verts.length by omega] at this; exact this
        omega
      rw [hsum, Nat.add_mul_mod_self_right]
    have hpa_from_pb : pa.1 = (pb.1 + (kb - ka)) % C.verts.length := by
      have h := hfwd_pb (kb - ka) le_rfl
      have hge : P_s.verts[kb - (kb - ka)]'(by omega) = P_s.verts[ka]'(by omega) := by congr 1; omega
      exact (hC_nd.getElem_inj_iff).mp (hga.trans (h.trans hge).symm)
    have hcd : cycDist C.verts.length pb.1 pa.1 = kb - ka := by
      dsimp only [cycDist]; rw [hpa_from_pb]
      by_cases hwrap : pb.1 + (kb - ka) < C.verts.length
      · rw [Nat.mod_eq_of_lt hwrap]; split_ifs <;> omega
      · have hmod : (pb.1 + (kb - ka)) % C.verts.length = pb.1 + (kb - ka) - C.verts.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; split_ifs <;> omega
    -- Show `C.edges[pb.1] ∈ R.cells[i].edges` using `P_s.edges[kb - 1] ∈ R.cells[i].edges`!
    have hpb_edge : C.edges[pb.1]'(by omega) ∈ R.cells[i].edges := by
      obtain ⟨ql, hql, hql_e, hql_dir⟩ := hstep_edge (kb - 1) (by omega) (by omega) (by omega)
      have hql_mem : P_s.edges[kb - 1]'(by omega) ∈ R.cells[i].edges := hall_i (kb - 1) (by omega) (by omega) (by omega)
      have hge_kb : P_s.verts[kb - 1 + 1]'(by omega) = P_s.verts[kb]'hkb := by congr 1; omega
      rcases hql_dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- `C[ql] = P_s[kb - 1]` and `C[ql + 1] = P_s[kb] = C[pb]`: only possible if `L = 2`!
        have hpb_next : (ql + 1) % C.verts.length = pb.1 := (hC_nd.getElem_inj_iff).mp (h2.trans (hge_kb.trans hgb.symm))
        have hprev_eq : ql = (pb.1 + 1) % C.verts.length := (hC_nd.getElem_inj_iff).mp (h1.trans (hfwd_pb 1 (by omega)).symm)
        -- Then `((pb + 1) + 1) % L = pb`, so `L = 2` and `kb - ka = 1`!
        have hL2_eq : C.verts.length = 2 := by
          rw [hprev_eq, Nat.mod_add_mod] at hpb_next
          have := pb.2
          by_cases h : pb.1 + 2 < C.verts.length
          · rw [Nat.mod_eq_of_lt h] at hpb_next; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hpb_next; omega
        -- For `L = 2`, `kb - ka = 1` (`< L`), so `pb = q0` and `C.edges[q0] = P_s.edges[ka] ∈ R.cells[i].edges`!
        have hkb_ka : kb - ka = 1 := by omega
        have hpb_q0 : pb.1 = q0 := by
          dsimp only [pb]; rw [hkb_ka, hL2_eq]; simp only [Nat.one_mul]; omega
        have hge_e : C.edges[pb.1]'(by omega) = C.edges[q0]'(by omega) := by congr 1
        rw [hge_e, hq0_e]; exact he_i
      · have hql_pb : ql = pb.1 := (hC_nd.getElem_inj_iff).mp (h1.trans (hge_kb.trans hgb.symm))
        have hge_e : C.edges[pb.1]'(by omega) = C.edges[ql]'(by omega) := by congr 1; exact hql_pb.symm
        rw [hge_e, hql_e]; exact hql_mem
    have hmem := hpair_in_trace pb pa (fun h => hne_ab (hga.symm.trans ((congrArg (fun x : Fin C.verts.length => C.verts[x.1]'x.2) h.symm).trans hgb)))
      (hgb.symm ▸ hb_nd) (hga.symm ▸ ha_nd) (fun d hd0 hdlt => by
        rw [hcd] at hdlt
        rw [hfwd_pb d (le_of_lt hdlt)]
        exact hno_mid (kb - d) (by omega) (by omega) (by omega)) hpb_edge
    rw [hgb, hga] at hmem
    have ht0 := (T.cellData i hi).chord_t0 _ ha_p _ hb_p hne_ab
    refine ⟨(T.cellData i hi).chord (P_s.verts[kb]'hkb) (P_s.verts[ka]'(by omega)), hmem, ?_⟩
    rw [← ht0]; exact (T.map.toMap.sameEdge_t0 _).symm

/-- Unified X-side cut-chord exclusion: if `Φ[j]` is a chord on `P_s = pathSlice (D.pO col) 0 kX`
with `¬ T.map.OnCycle Γ15 (Φ[j])` and `¬ T.onDiskSide Γ15 (Φ[j])`, then `j < nds.idxOf u14` for any
node `u14 ∈ nds ∩ (C r15).verts`. -/
private lemma cc_cutSide_X_above_C15 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    (col : Fin w) (kX : ℕ) (hkX_hi : kX ≤ D.xHi col ⟨0, hs⟩) (hkX_lt : kX < (D.pO col).verts.length)
    (P_s : Path) (hPs : P_s = pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX_lt)
    (Φ : List (Fin T.map.F)) (nds : List ℕ) (hnds_len : nds.length = Φ.length + 1)
    (hnds_sub : nds.Sublist P_s.verts)
    (hnds_iff : ∀ v, v ∈ nds ↔ v ∈ P_s.verts ∧ R.map.IsNode v)
    (hΦ_st : ∀ j (hj : j < Φ.length),
      T.map.lab (Φ[j]'hj) = some (nds[j]'(by omega)) ∧
      T.map.lab (T.map.t0 (Φ[j]'hj)) = some (nds[j + 1]'(by omega)))
    (hΦ_at : ∀ j (hj : j < Φ.length),
      ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (ka : ℕ) (hka_e : ka < P_s.edges.length) (hka_v : ka < P_s.verts.length),
        P_s.verts[ka]'hka_v = nds[j]'(by omega) ∧ P_s.edges[ka]'hka_e ∈ R.cells[i].edges ∧
        nds[j]'(by omega) ∈ R.cells[i].ports ∧ nds[j + 1]'(by omega) ∈ R.cells[i].ports ∧
        Φ[j]'hj = (T.cellData i hi).chord (nds[j]'(by omega)) (nds[j + 1]'(by omega)))
    (u14 : ℕ) (hu14_nds : u14 ∈ nds) (hu14_C15 : u14 ∈ (C ⟨15, by omega⟩).verts)
    (j : ℕ) (hj : j < Φ.length)
    (hnot_on : ¬ T.map.OnCycle (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩)) (Φ[j]'hj))
    (hnot_disk : ¬ T.onDiskSide (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩)) (Φ[j]'hj)) :
    j < nds.idxOf u14 := by
  classical
  let r0 : Fin s := ⟨0, hs⟩
  let r15 : Fin s := ⟨15, by omega⟩
  let Γ15 := T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)
  have hPs_p : P_s.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    hPs ▸ pathSlice_isPathIn (D.hpO_path col).1 (Nat.zero_le _) hkX_lt
  have hPs_nd : P_s.verts.Nodup := hPs_p.2.1
  have hnds_nd : nds.Nodup := hPs_nd.sublist hnds_sub
  have hPs_len : P_s.verts.length = kX + 1 := by rw [hPs, pathSlice_length]; omega
  have hPs_v : ∀ t (ht : t < P_s.verts.length), P_s.verts[t]'ht = (D.pO col).verts[t]'(by omega) := fun t ht => by
    have h1 : P_s.verts[t]'ht = (pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX_lt).verts[t]'(by rw [pathSlice_length]; omega) := by
      simp only [hPs]
    rw [h1, pathSlice_getElem]; simp only [Nat.zero_add]
  have hro : D.xHi col r15 < D.xLo col r0 := (D.hxy_ring_ord col (show r0 < r15 from Fin.mk_lt_mk.mpr (by omega))).1
  have hord0 := D.hxy_ord col r0
  have hord15 := D.hxy_ord col r15
  change kX ≤ D.xHi col r0 at hkX_hi
  -- Map each `q < nds.length` to its strictly increasing index `pos q < P_s.verts.length`:
  have hpos_lt : ∀ q (hq : q < nds.length), P_s.verts.idxOf (nds[q]'hq) < P_s.verts.length := fun q hq =>
    List.idxOf_lt_length_iff.mpr (hnds_sub.subset (List.getElem_mem hq))
  have hpos_get : ∀ q (hq : q < nds.length), P_s.verts[P_s.verts.idxOf (nds[q]'hq)]'(hpos_lt q hq) = nds[q]'hq := fun q hq =>
    List.getElem_idxOf (hpos_lt q hq)
  have hpos_sm : ∀ q₁ q₂ (hq1 : q₁ < nds.length) (hq2 : q₂ < nds.length), q₁ < q₂ →
      P_s.verts.idxOf (nds[q₁]'hq1) < P_s.verts.idxOf (nds[q₂]'hq2) := fun q₁ q₂ hq1 hq2 h12 =>
    sublist_idxOf_lt hnds_sub hPs_nd hq1 hq2 h12
  -- Existence of `j_lo` and `j_hi` in `nds` hitting `C r15`:
  let S15 : Finset (Fin nds.length) := Finset.univ.filter fun q => nds[q.1]'q.2 ∈ (C r15).verts
  have hS15_ne : S15.Nonempty := by
    refine ⟨⟨nds.idxOf u14, List.idxOf_lt_length_iff.mpr hu14_nds⟩, ?_⟩
    simp only [S15, Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_idxOf]
    exact hu14_C15
  let q_lo := S15.min' hS15_ne
  let q_hi := S15.max' hS15_ne
  have hqlo_mem : nds[q_lo.1]'q_lo.2 ∈ (C r15).verts := (Finset.mem_filter.mp (Finset.min'_mem S15 hS15_ne)).2
  have hqhi_mem : nds[q_hi.1]'q_hi.2 ∈ (C r15).verts := (Finset.mem_filter.mp (Finset.max'_mem S15 hS15_ne)).2
  have hqlo_le_u : q_lo.1 ≤ nds.idxOf u14 := by
    have hm : (⟨nds.idxOf u14, List.idxOf_lt_length_iff.mpr hu14_nds⟩ : Fin nds.length) ∈ S15 := by
      simp only [S15, Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_idxOf]; exact hu14_C15
    exact Finset.min'_le S15 _ hm
  -- Helper: `P_s.verts[t] ∈ (C r15).verts ↔ D.xLo col r15 ≤ t ∧ t ≤ D.xHi col r15`:
  have hPs_mem_C15 : ∀ t (ht : t < P_s.verts.length),
      P_s.verts[t]'ht ∈ (C r15).verts ↔ D.xLo col r15 ≤ t ∧ t ≤ D.xHi col r15 := fun t ht => by
    rw [hPs_v t ht, D.hxy_mem_C col r15 t (by omega)]
    constructor
    · rintro (h | h); exact h; omega
    · exact Or.inl
  by_contra hge
  have hj_ge : q_lo.1 ≤ j := by omega
  by_cases hj_hi : q_hi.1 ≤ j
  · -- Case `j ≥ q_hi`: `nds[j + 1] ∉ (C r15).verts` and its index in `D.pO col` is strictly between `xHi r15` and `yLo r15`!
    have hj1_notC : nds[j + 1]'(by omega) ∉ (C r15).verts := fun hc => by
      have hm : (⟨j + 1, by omega⟩ : Fin nds.length) ∈ S15 := by
        simp only [S15, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc
      have hle : j + 1 ≤ q_hi.1 := Finset.le_max' S15 _ hm
      omega
    let kb := P_s.verts.idxOf (nds[j + 1]'(by omega))
    have hkb_lt : kb < P_s.verts.length := hpos_lt (j + 1) (by omega)
    have hkb_gt_hi : D.xHi col r15 < kb := by
      have h1 : P_s.verts.idxOf (nds[q_hi.1]'q_hi.2) < kb := hpos_sm q_hi.1 (j + 1) q_hi.2 (by omega) (by omega)
      have h2 := (hPs_mem_C15 _ (hpos_lt q_hi.1 q_hi.2)).mp (by rw [hpos_get]; exact hqhi_mem)
      have h3 : ¬ (D.xLo col r15 ≤ kb ∧ kb ≤ D.xHi col r15) := fun h =>
        hj1_notC (hpos_get (j + 1) (by omega) ▸ (hPs_mem_C15 kb hkb_lt).mpr h)
      omega
    have hnot_O15 : nds[j + 1]'(by omega) ∉ (T.outerSubgraph arcChoice Γ15).verts := fun ho =>
      D.hxy_not_outer col r15 kb (by omega) ⟨hkb_gt_hi, by omega⟩
        (Or.inl (by rw [← hPs_v kb hkb_lt, hpos_get]; exact ho))
    have ht0_disk : T.onDiskSide Γ15 (T.map.t0 (Φ[j]'hj)) := by
      rcases T.two_sides_dichotomy (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15))
          (hN.separates r15) (T.map.t0 (Φ[j]'hj)) with hd | ho
      · exact hd
      · exact (hnot_O15 (Or.inr ⟨T.map.t0 (Φ[j]'hj), (hΦ_st j hj).2, ho⟩)).elim
    exact hnot_disk (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))) ht0_disk)
  · -- Case `q_lo ≤ j < q_hi`: `Φ[j]` is on `Γ15`!
    obtain ⟨i, hi, ka, hka_e, hka_v, hka_eq, he_i, ha_p, hb_p, hch⟩ := hΦ_at j hj
    let kb := P_s.verts.idxOf (nds[j + 1]'(by omega))
    have hkb_lt : kb < P_s.verts.length := hpos_lt (j + 1) (by omega)
    have hka_idx : ka = P_s.verts.idxOf (nds[j]'(by omega)) := by
      rw [← hka_eq]; exact (List.Nodup.idxOf_getElem hPs_nd ka hka_v).symm
    have hkab : ka < kb := hka_idx ▸ hpos_sm j (j + 1) (by omega) (by omega) (Nat.lt_succ_self j)
    have hlo_ka : D.xLo col r15 ≤ ka := by
      have h1 := (hPs_mem_C15 _ (hpos_lt q_lo.1 q_lo.2)).mp (by rw [hpos_get]; exact hqlo_mem)
      by_cases heq : q_lo.1 = j
      · have hEq : nds[j]'(by omega) = nds[q_lo.1]'q_lo.2 := by congr 1; exact heq.symm
        rw [hka_idx, hEq]; exact h1.1
      · have hlt := hpos_sm q_lo.1 j q_lo.2 (by omega) (by omega)
        rw [← hka_idx] at hlt; omega
    have hkb_hi : kb ≤ D.xHi col r15 := by
      have h1 := (hPs_mem_C15 _ (hpos_lt q_hi.1 q_hi.2)).mp (by rw [hpos_get]; exact hqhi_mem)
      by_cases heq : j + 1 = q_hi.1
      · simp only [kb, heq]; exact h1.2
      · have hlt := hpos_sm (j + 1) q_hi.1 (by omega) q_hi.2 (by omega)
        exact le_trans (le_of_lt hlt) h1.2
    have hno_mid : ∀ t (ht : t < P_s.verts.length), ka < t → t < kb → ¬ R.map.IsNode (P_s.verts[t]'ht) := by
      intro t ht h1 h2 hnd
      have hm : P_s.verts[t]'ht ∈ nds := (hnds_iff _).mpr ⟨List.getElem_mem ht, hnd⟩
      obtain ⟨q, hq, hgq⟩ := List.mem_iff_getElem.mp hm
      have hpos_q : P_s.verts.idxOf (nds[q]'hq) = t := by rw [hgq]; exact List.Nodup.idxOf_getElem hPs_nd t ht
      by_cases hqj : q ≤ j
      · rcases lt_or_eq_of_le hqj with hlt | rfl
        · have := hpos_sm q j hq (by omega) hlt; omega
        · omega
      · have hq1 : j + 1 ≤ q := by omega
        rcases lt_or_eq_of_le hq1 with hlt | rfl
        · have := hpos_sm (j + 1) q (by omega) hq hlt; omega
        · omega
    -- `P_s.edges[t] ∈ (C r15).edges` for `ka ≤ t < kb` via `D.hradX col` (`IsOrthogonalToCycle`):
    have hE_in_C : ∀ t (ht : t < P_s.edges.length), ka ≤ t → t < kb → P_s.edges[t]'ht ∈ (C r15).edges := by
      intro t ht h1 h2
      let R_X := pathSlice (D.pO col) 0 (D.mid col) (Nat.zero_le _) (D.hmid_lt col)
      obtain ⟨a0, a1, ha01, ha1lt, hV_rad, hE_rad⟩ := (D.hradX col).2 r15
      change a1 < R_X.verts.length at ha1lt
      change ∀ k : Fin R_X.verts.length, R_X.verts[k] ∈ (C r15).verts ↔ a0 ≤ k.1 ∧ k.1 ≤ a1 at hV_rad
      change ∀ k : Fin R_X.edges.length, R_X.edges[k] ∈ (C r15).edges ↔ a0 ≤ k.1 ∧ k.1 < a1 at hE_rad
      have hRX_len : R_X.verts.length = D.mid col + 1 := by dsimp only [R_X]; rw [pathSlice_length]; omega
      have hRX_v : ∀ u (hu : u < R_X.verts.length), R_X.verts[u]'hu = (D.pO col).verts[u]'(by omega) := fun u hu => by
        dsimp only [R_X]; rw [pathSlice_getElem]; simp only [Nat.zero_add]
      have ha0_eq : a0 = D.xLo col r15 := by
        have h1' : a0 ≤ D.xLo col r15 := ((hV_rad ⟨D.xLo col r15, by omega⟩).mp (by
          simp only [Fin.getElem_fin]; rw [hRX_v]; exact (D.hxy_mem_C col r15 (D.xLo col r15) (by omega)).mpr (Or.inl ⟨le_rfl, hord15.1⟩))).1
        have h2' : D.xLo col r15 ≤ a0 := by
          have hm := (hV_rad ⟨a0, by omega⟩).mpr ⟨le_rfl, ha01⟩
          simp only [Fin.getElem_fin] at hm; rw [hRX_v] at hm
          rcases (D.hxy_mem_C col r15 a0 (by omega)).mp hm with h | h; exact h.1; omega
        omega
      have ha1_eq : a1 = D.xHi col r15 := by
        have h1' : D.xHi col r15 ≤ a1 := ((hV_rad ⟨D.xHi col r15, by omega⟩).mp (by
          simp only [Fin.getElem_fin]; rw [hRX_v]; exact (D.hxy_mem_C col r15 (D.xHi col r15) (by omega)).mpr (Or.inl ⟨hord15.1, le_rfl⟩))).2
        have h2' : a1 ≤ D.xHi col r15 := by
          have hm := (hV_rad ⟨a1, ha1lt⟩).mpr ⟨ha01, le_rfl⟩
          simp only [Fin.getElem_fin] at hm; rw [hRX_v] at hm
          rcases (D.hxy_mem_C col r15 a1 (by omega)).mp hm with h | h; exact h.2; omega
        omega
      have hRX_elen : R_X.edges.length = D.mid col := by dsimp only [R_X, pathSlice]; simp
      have ht_RX : t < R_X.edges.length := by omega
      have hge_edge : P_s.edges[t]'ht = R_X.edges[t]'ht_RX := by
        have h1' : P_s.edges[t]'ht = (pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX_lt).edges[t]'(by simp [pathSlice]; have := hPs_p.2.2.1; omega) := by
          simp only [hPs]
        rw [h1']; simp only [R_X, pathSlice, List.getElem_ofFn]
      rw [hge_edge]
      exact (hE_rad ⟨t, ht_RX⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hon := cc_chord_on_fullTrace_of_subpath T hR (hN.grounded r15) (hN.avoids_center r15)
      hPs_p hkab hkb_lt ((hnds_iff _).mp (hka_eq ▸ List.getElem_mem (by omega))).2
      ((hnds_iff _).mp (hpos_get (j + 1) (by omega) ▸ List.getElem_mem (by omega))).2
      hno_mid (fun t ht h1 h2 => (hPs_mem_C15 t ht).mpr ⟨by omega, by omega⟩) hE_in_C hi he_i
      (hka_eq ▸ ha_p) (hpos_get (j + 1) (by omega) ▸ hb_p)
    rw [hka_eq, hpos_get (j + 1) (by omega), ← hch] at hon
    exact hnot_on hon

/-- Unified Y-side cut-chord exclusion: if `Φ[j]` is a chord on `P_s = (pathSlice (D.pO col) kY (len-1)).reverse`
with `¬ T.map.OnCycle Γ15 (Φ[j])` and `¬ T.onDiskSide Γ15 (Φ[j])`, then `j < nds.idxOf v14` for any
node `v14 ∈ nds ∩ (C r15).verts`. -/
private lemma cc_cutSide_Y_above_C15 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    (col : Fin w) (kY : ℕ) (hkY_lo : D.yLo col ⟨0, hs⟩ ≤ kY) (hkY_lt : kY < (D.pO col).verts.length)
    (P_s : Path)
    (hPs : P_s = (pathSlice (D.pO col) kY ((D.pO col).verts.length - 1) (Nat.le_sub_one_of_lt hkY_lt)
      (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY_lt) Nat.zero_lt_one)).reverse)
    (Φ : List (Fin T.map.F)) (nds : List ℕ) (hnds_len : nds.length = Φ.length + 1)
    (hnds_sub : nds.Sublist P_s.verts)
    (hnds_iff : ∀ v, v ∈ nds ↔ v ∈ P_s.verts ∧ R.map.IsNode v)
    (hΦ_st : ∀ j (hj : j < Φ.length),
      T.map.lab (Φ[j]'hj) = some (nds[j]'(by omega)) ∧
      T.map.lab (T.map.t0 (Φ[j]'hj)) = some (nds[j + 1]'(by omega)))
    (hΦ_at : ∀ j (hj : j < Φ.length),
      ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (ka : ℕ) (hka_e : ka < P_s.edges.length) (hka_v : ka < P_s.verts.length),
        P_s.verts[ka]'hka_v = nds[j]'(by omega) ∧ P_s.edges[ka]'hka_e ∈ R.cells[i].edges ∧
        nds[j]'(by omega) ∈ R.cells[i].ports ∧ nds[j + 1]'(by omega) ∈ R.cells[i].ports ∧
        Φ[j]'hj = (T.cellData i hi).chord (nds[j]'(by omega)) (nds[j + 1]'(by omega)))
    (v14 : ℕ) (hv14_nds : v14 ∈ nds) (hv14_C15 : v14 ∈ (C ⟨15, by omega⟩).verts)
    (j : ℕ) (hj : j < Φ.length)
    (hnot_on : ¬ T.map.OnCycle (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩)) (Φ[j]'hj))
    (hnot_disk : ¬ T.onDiskSide (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩)) (Φ[j]'hj)) :
    j < nds.idxOf v14 := by
  classical
  let r0 : Fin s := ⟨0, hs⟩
  let r15 : Fin s := ⟨15, by omega⟩
  let Γ15 := T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)
  let Praw := pathSlice (D.pO col) kY ((D.pO col).verts.length - 1) (Nat.le_sub_one_of_lt hkY_lt)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY_lt) Nat.zero_lt_one)
  have hPraw_p := pathSlice_isPathIn (D.hpO_path col).1 (Nat.le_sub_one_of_lt hkY_lt)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY_lt) Nat.zero_lt_one)
  have hPs_p : P_s.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    hPs ▸ Path.reverse_isPathIn hPraw_p
  have hPs_nd : P_s.verts.Nodup := hPs_p.2.1
  have hPraw_len : Praw.verts.length = (D.pO col).verts.length - kY := by
    dsimp only [Praw]; rw [pathSlice_length]; omega
  have hPs_len : P_s.verts.length = (D.pO col).verts.length - kY := by
    rw [hPs]; simp only [Path.reverse, List.length_reverse]; exact hPraw_len
  have hPs_v : ∀ t (ht : t < P_s.verts.length),
      P_s.verts[t]'ht = (D.pO col).verts[(D.pO col).verts.length - 1 - t]'(by omega) := fun t ht => by
    have h1 : P_s.verts[t]'ht = Praw.verts.reverse[t]'(by rw [List.length_reverse, hPraw_len]; omega) := by
      simp only [hPs, Praw, Path.reverse]
    rw [h1, List.getElem_reverse]; dsimp only [Praw]; rw [pathSlice_getElem]
    congr 1; rw [pathSlice_length]; omega
  have hro : D.yHi col r0 < D.yLo col r15 := (D.hxy_ring_ord col (show r0 < r15 from Fin.mk_lt_mk.mpr (by omega))).2
  have hord0 := D.hxy_ord col r0
  have hord15 := D.hxy_ord col r15
  change D.yLo col r0 ≤ kY at hkY_lo
  have hpos_lt : ∀ q (hq : q < nds.length), P_s.verts.idxOf (nds[q]'hq) < P_s.verts.length := fun q hq =>
    List.idxOf_lt_length_iff.mpr (hnds_sub.subset (List.getElem_mem hq))
  have hpos_get : ∀ q (hq : q < nds.length), P_s.verts[P_s.verts.idxOf (nds[q]'hq)]'(hpos_lt q hq) = nds[q]'hq := fun q hq =>
    List.getElem_idxOf (hpos_lt q hq)
  have hpos_sm : ∀ q₁ q₂ (hq1 : q₁ < nds.length) (hq2 : q₂ < nds.length), q₁ < q₂ →
      P_s.verts.idxOf (nds[q₁]'hq1) < P_s.verts.idxOf (nds[q₂]'hq2) := fun q₁ q₂ hq1 hq2 h12 =>
    sublist_idxOf_lt hnds_sub hPs_nd hq1 hq2 h12
  let S15 : Finset (Fin nds.length) := Finset.univ.filter fun q => nds[q.1]'q.2 ∈ (C r15).verts
  have hS15_ne : S15.Nonempty := by
    refine ⟨⟨nds.idxOf v14, List.idxOf_lt_length_iff.mpr hv14_nds⟩, ?_⟩
    simp only [S15, Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_idxOf]
    exact hv14_C15
  let q_lo := S15.min' hS15_ne
  let q_hi := S15.max' hS15_ne
  have hqlo_mem : nds[q_lo.1]'q_lo.2 ∈ (C r15).verts := (Finset.mem_filter.mp (Finset.min'_mem S15 hS15_ne)).2
  have hqhi_mem : nds[q_hi.1]'q_hi.2 ∈ (C r15).verts := (Finset.mem_filter.mp (Finset.max'_mem S15 hS15_ne)).2
  have hqlo_le_v : q_lo.1 ≤ nds.idxOf v14 := by
    have hm : (⟨nds.idxOf v14, List.idxOf_lt_length_iff.mpr hv14_nds⟩ : Fin nds.length) ∈ S15 := by
      simp only [S15, Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_idxOf]; exact hv14_C15
    exact Finset.min'_le S15 _ hm
  have hPs_mem_C15 : ∀ t (ht : t < P_s.verts.length),
      P_s.verts[t]'ht ∈ (C r15).verts ↔
        (D.pO col).verts.length - 1 - D.yHi col r15 ≤ t ∧ t ≤ (D.pO col).verts.length - 1 - D.yLo col r15 := fun t ht => by
    rw [hPs_v t ht, D.hxy_mem_C col r15 _ (by omega)]
    constructor
    · rintro (h | h); omega; omega
    · intro h; exact Or.inr (by omega)
  by_contra hge
  have hj_ge : q_lo.1 ≤ j := by omega
  by_cases hj_hi : q_hi.1 ≤ j
  · have hj1_notC : nds[j + 1]'(by omega) ∉ (C r15).verts := fun hc => by
      have hm : (⟨j + 1, by omega⟩ : Fin nds.length) ∈ S15 := by
        simp only [S15, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc
      have hle : j + 1 ≤ q_hi.1 := Finset.le_max' S15 _ hm
      omega
    let kb := P_s.verts.idxOf (nds[j + 1]'(by omega))
    have hkb_lt : kb < P_s.verts.length := hpos_lt (j + 1) (by omega)
    let orig_kb := (D.pO col).verts.length - 1 - kb
    have horig_lt_yLo : orig_kb < D.yLo col r15 := by
      have h1 : P_s.verts.idxOf (nds[q_hi.1]'q_hi.2) < kb := hpos_sm q_hi.1 (j + 1) q_hi.2 (by omega) (by omega)
      have h2 := (hPs_mem_C15 _ (hpos_lt q_hi.1 q_hi.2)).mp (by rw [hpos_get]; exact hqhi_mem)
      have h3 : ¬ ((D.pO col).verts.length - 1 - D.yHi col r15 ≤ kb ∧ kb ≤ (D.pO col).verts.length - 1 - D.yLo col r15) := fun h =>
        hj1_notC (hpos_get (j + 1) (by omega) ▸ (hPs_mem_C15 kb hkb_lt).mpr h)
      omega
    have hnot_O15 : nds[j + 1]'(by omega) ∉ (T.outerSubgraph arcChoice Γ15).verts := fun ho =>
      D.hxy_not_outer col r15 orig_kb (by omega) ⟨by omega, horig_lt_yLo⟩
        (Or.inl (by rw [← hPs_v kb hkb_lt, hpos_get]; exact ho))
    have ht0_disk : T.onDiskSide Γ15 (T.map.t0 (Φ[j]'hj)) := by
      rcases T.two_sides_dichotomy (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15))
          (hN.separates r15) (T.map.t0 (Φ[j]'hj)) with hd | ho
      · exact hd
      · exact (hnot_O15 (Or.inr ⟨T.map.t0 (Φ[j]'hj), (hΦ_st j hj).2, ho⟩)).elim
    exact hnot_disk (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))) ht0_disk)
  · obtain ⟨i, hi, ka, hka_e, hka_v, hka_eq, he_i, ha_p, hb_p, hch⟩ := hΦ_at j hj
    let kb := P_s.verts.idxOf (nds[j + 1]'(by omega))
    have hkb_lt : kb < P_s.verts.length := hpos_lt (j + 1) (by omega)
    have hka_idx : ka = P_s.verts.idxOf (nds[j]'(by omega)) := by
      rw [← hka_eq]; exact (List.Nodup.idxOf_getElem hPs_nd ka hka_v).symm
    have hkab : ka < kb := hka_idx ▸ hpos_sm j (j + 1) (by omega) (by omega) (Nat.lt_succ_self j)
    have hlo_ka : (D.pO col).verts.length - 1 - D.yHi col r15 ≤ ka := by
      have h1 := (hPs_mem_C15 _ (hpos_lt q_lo.1 q_lo.2)).mp (by rw [hpos_get]; exact hqlo_mem)
      by_cases heq : q_lo.1 = j
      · have hEq : nds[j]'(by omega) = nds[q_lo.1]'q_lo.2 := by congr 1; exact heq.symm
        rw [hka_idx, hEq]; exact h1.1
      · have hlt := hpos_sm q_lo.1 j q_lo.2 (by omega) (by omega)
        rw [← hka_idx] at hlt; omega
    have hkb_hi : kb ≤ (D.pO col).verts.length - 1 - D.yLo col r15 := by
      have h1 := (hPs_mem_C15 _ (hpos_lt q_hi.1 q_hi.2)).mp (by rw [hpos_get]; exact hqhi_mem)
      by_cases heq : j + 1 = q_hi.1
      · simp only [kb, heq]; exact h1.2
      · have hlt := hpos_sm (j + 1) q_hi.1 (by omega) q_hi.2 (by omega)
        exact le_trans (le_of_lt hlt) h1.2
    have hno_mid : ∀ t (ht : t < P_s.verts.length), ka < t → t < kb → ¬ R.map.IsNode (P_s.verts[t]'ht) := by
      intro t ht h1 h2 hnd
      have hm : P_s.verts[t]'ht ∈ nds := (hnds_iff _).mpr ⟨List.getElem_mem ht, hnd⟩
      obtain ⟨q, hq, hgq⟩ := List.mem_iff_getElem.mp hm
      have hpos_q : P_s.verts.idxOf (nds[q]'hq) = t := by rw [hgq]; exact List.Nodup.idxOf_getElem hPs_nd t ht
      by_cases hqj : q ≤ j
      · rcases lt_or_eq_of_le hqj with hlt | rfl
        · have := hpos_sm q j hq (by omega) hlt; omega
        · omega
      · have hq1 : j + 1 ≤ q := by omega
        rcases lt_or_eq_of_le hq1 with hlt | rfl
        · have := hpos_sm (j + 1) q (by omega) hq hlt; omega
        · omega
    have hE_in_C : ∀ t (ht : t < P_s.edges.length), ka ≤ t → t < kb → P_s.edges[t]'ht ∈ (C r15).edges := by
      intro t ht h1 h2
      let R_Yraw := pathSlice (D.pO col) (D.mid col) ((D.pO col).verts.length - 1)
        (by have := D.hmid_lt col; omega) (by have := D.hmid_lt col; omega)
      let R_Y := R_Yraw.reverse
      obtain ⟨a0, a1, ha01, ha1lt, hV_rad, hE_rad⟩ := (D.hradY col).2 r15
      change a1 < R_Y.verts.length at ha1lt
      change ∀ k : Fin R_Y.verts.length, R_Y.verts[k] ∈ (C r15).verts ↔ a0 ≤ k.1 ∧ k.1 ≤ a1 at hV_rad
      change ∀ k : Fin R_Y.edges.length, R_Y.edges[k] ∈ (C r15).edges ↔ a0 ≤ k.1 ∧ k.1 < a1 at hE_rad
      have hRYraw_len : R_Yraw.verts.length = (D.pO col).verts.length - D.mid col := by
        dsimp only [R_Yraw]; rw [pathSlice_length]; omega
      have hRY_len : R_Y.verts.length = (D.pO col).verts.length - D.mid col := by
        simp only [R_Y, Path.reverse, List.length_reverse]; exact hRYraw_len
      have hRY_v : ∀ u (hu : u < R_Y.verts.length),
          R_Y.verts[u]'hu = (D.pO col).verts[(D.pO col).verts.length - 1 - u]'(by omega) := fun u hu => by
        simp only [R_Y, Path.reverse]
        rw [List.getElem_reverse]; dsimp only [R_Yraw]; rw [pathSlice_getElem]
        congr 1; rw [pathSlice_length]; omega
      have ha0_eq : a0 = (D.pO col).verts.length - 1 - D.yHi col r15 := by
        have h1' : a0 ≤ (D.pO col).verts.length - 1 - D.yHi col r15 :=
          ((hV_rad ⟨(D.pO col).verts.length - 1 - D.yHi col r15, by omega⟩).mp (by
            simp only [Fin.getElem_fin]; rw [hRY_v]
            have hge : (D.pO col).verts[(D.pO col).verts.length - 1 - ((D.pO col).verts.length - 1 - D.yHi col r15)]'(by omega) =
                (D.pO col).verts[D.yHi col r15]'(by omega) := by congr 1; omega
            rw [hge]; exact (D.hxy_mem_C col r15 (D.yHi col r15) (by omega)).mpr (Or.inr ⟨hord15.2.2.2.1, le_rfl⟩))).1
        have h2' : (D.pO col).verts.length - 1 - D.yHi col r15 ≤ a0 := by
          have hm := (hV_rad ⟨a0, by omega⟩).mpr ⟨le_rfl, ha01⟩
          simp only [Fin.getElem_fin] at hm; rw [hRY_v] at hm
          rcases (D.hxy_mem_C col r15 _ (by omega)).mp hm with h | h <;> omega
        omega
      have ha1_eq : a1 = (D.pO col).verts.length - 1 - D.yLo col r15 := by
        have h1' : (D.pO col).verts.length - 1 - D.yLo col r15 ≤ a1 :=
          ((hV_rad ⟨(D.pO col).verts.length - 1 - D.yLo col r15, by omega⟩).mp (by
            simp only [Fin.getElem_fin]; rw [hRY_v]
            have hge : (D.pO col).verts[(D.pO col).verts.length - 1 - ((D.pO col).verts.length - 1 - D.yLo col r15)]'(by omega) =
                (D.pO col).verts[D.yLo col r15]'(by omega) := by congr 1; omega
            rw [hge]; exact (D.hxy_mem_C col r15 (D.yLo col r15) (by omega)).mpr (Or.inr ⟨le_rfl, hord15.2.2.2.1⟩))).2
        have h2' : a1 ≤ (D.pO col).verts.length - 1 - D.yLo col r15 := by
          have hm := (hV_rad ⟨a1, ha1lt⟩).mpr ⟨ha01, le_rfl⟩
          simp only [Fin.getElem_fin] at hm; rw [hRY_v] at hm
          rcases (D.hxy_mem_C col r15 _ (by omega)).mp hm with h | h <;> omega
        omega
      have hRY_elen : R_Y.edges.length = (D.pO col).verts.length - 1 - D.mid col := by
        simp only [R_Y, R_Yraw, Path.reverse, List.length_reverse, pathSlice, List.length_ofFn]
      have ht_RY : t < R_Y.edges.length := by omega
      have hge_edge : P_s.edges[t]'ht = R_Y.edges[t]'ht_RY := by
        have h1' : P_s.edges[t]'ht = Praw.edges.reverse[t]'(by simp [Praw, pathSlice]; have := hPs_p.2.2.1; omega) := by
          simp only [hPs, Praw, Path.reverse]
        rw [h1', List.getElem_reverse]
        simp only [R_Y, Path.reverse]
        rw [List.getElem_reverse]
        simp only [Praw, R_Yraw, pathSlice, List.length_ofFn, List.getElem_ofFn]
        congr 1; omega
      rw [hge_edge]
      exact (hE_rad ⟨t, ht_RY⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hon := cc_chord_on_fullTrace_of_subpath T hR (hN.grounded r15) (hN.avoids_center r15)
      hPs_p hkab hkb_lt ((hnds_iff _).mp (hka_eq ▸ List.getElem_mem (by omega))).2
      ((hnds_iff _).mp (hpos_get (j + 1) (by omega) ▸ List.getElem_mem (by omega))).2
      hno_mid (fun t ht h1 h2 => (hPs_mem_C15 t ht).mpr ⟨by omega, by omega⟩) hE_in_C hi he_i
      (hka_eq ▸ ha_p) (hpos_get (j + 1) (by omega) ▸ hb_p)
    rw [hka_eq, hpos_get (j + 1) (by omega), ← hch] at hon
    exact hnot_on hon

/-- **X-side Outer-`Γ15` Exit Theorem:** every cell `i` with `inRecX ctx i` and
`T.onOuterSide Γ15 (T.shrunkFace arcChoice i)` admits an `ExitReach` walk inside
`onChosenSide M_rim Γ_RecX side_X` avoiding `Γ15_rim` to a boundary flag `z_exit` lying on
`ctx.rimX`, or on `ctx.Φ_XL[j]` strictly above `uL 14`, or on `ctx.Φ_XR[j]` strictly above `uR 14`. -/
public theorem cc_outerΓ15_exit_X {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {i : Fin R.cells.length} (hi_X : inRecX ctx i)
    (hi_out : T.onOuterSide (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩))
      (T.shrunkFace arcChoice i)) :
    let r15 : Fin s := ⟨15, by omega⟩
    let Γ15 := T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)
    let Γ15_rim := Γ15.map ctx.rim.embR
    let uL14 := ((D.ringCyc r15).verts.rotate (D.rot r15))[cc_maxNodeIdx_X hS hCyl hw2 hP D r15 colCutL]'(
      (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r15 colCutL).2.2.1.choose)
    let uR14 := ((D.ringCyc r15).verts.rotate (D.rot r15))[cc_minNodeIdx_X hS hCyl hw2 hP D r15 colCutR]'(
      (cc_minNodeIdx_X_spec hS hCyl hw2 hP D r15 colCutR).2.2.1.choose)
    ∃ x z_exit : Fin ctx.rim.M_rim.F,
      ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) x ∧
      ¬ ctx.rim.M_rim.OnCycle Γ15_rim x ∧
      ExitReach ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X Γ15_rim x z_exit ∧
      ctx.rim.M_rim.OnCycle ctx.Γ_RecX z_exit ∧
      ¬ ctx.rim.M_rim.OnCycle Γ15_rim z_exit ∧
      ((∃ c ∈ ctx.rimX, ctx.rim.M_rim.SameEdge z_exit c) ∨
       (∃ (j : ℕ) (hj : j < ctx.Φ_XL.length),
          j < ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL]).idxOf uL14 ∧
          ctx.rim.M_rim.SameEdge z_exit (ctx.rim.embR (ctx.Φ_XL[j]'hj))) ∨
       (∃ (j : ℕ) (hj : j < ctx.Φ_XR.length),
          j < ([ctx.xXR] ++ ctx.inXR ++ [ctx.vXR]).idxOf uR14 ∧
          ctx.rim.M_rim.SameEdge z_exit (ctx.rim.embR (ctx.Φ_XR[j]'hj)))) := by
  classical
  intro r15 Γ15 Γ15_rim uL14 uR14
  obtain ⟨_, hon_iff, hsep_rim, hdisk_lift, houter_lift⟩ :=
    cc_Γ15_rim_props hS hCyl hs18 hN ctx.rim
  have hpath := houter_lift (T.shrunkFace arcChoice i) hi_out
  obtain ⟨x, z_exit, hsf, hxn, hER, hzrec, hzn, hzrim⟩ :=
    cc_extract_exitReach ctx.rim.hMr_val.1 hpath hi_X.2 ctx.hrim_not_X
  refine ⟨x, z_exit, hsf, hxn, hER, hzrec, hzn, ?_⟩
  obtain ⟨c, hc_mem, hse_cz⟩ := hzrec
  rw [ctx.hΓX_eq] at hc_mem
  simp only [List.mem_append, List.mem_map, List.mem_reverse] at hc_mem
  -- Helper: if `z_exit` is `SameEdge` with `embR f`, then `¬ T.map.OnCycle Γ15 f` and `¬ T.onDiskSide Γ15 f`:
  have hnot_on_not_disk : ∀ f : Fin T.map.F, ctx.rim.M_rim.SameEdge z_exit (ctx.rim.embR f) →
      ¬ T.map.OnCycle Γ15 f ∧ ¬ T.onDiskSide Γ15 f := by
    intro f hse
    have hnf : ¬ T.map.OnCycle Γ15 f := fun h => by
      obtain ⟨g, hg, hseg⟩ := (hon_iff f).mpr h
      exact hzn ⟨g, hg, hseg.trans hse.symm⟩
    refine ⟨hnf, fun hd => ?_⟩
    have hf_ctr := hdisk_lift f hd
    have hnot_rim : ¬ ctx.rim.M_rim.OnCycle Γ15_rim (ctx.rim.embR f) := fun h => hnf ((hon_iff f).mp h)
    have hz_f : ctx.rim.M_rim.SameFaceSide Γ15_rim z_exit (ctx.rim.embR f) := by
      rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse.symm with rfl | rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (ctx.rim.hMr_val.1.t0_t0 _).symm))
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_rim⟩))
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (ctx.rim.hMr_val.1.t0_t0 _).symm)))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_rim⟩)))
    exact hsep_rim (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hf_ctr)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hz_f) hzrim))
  have hring := cc_rung_nodes_ordered hS hCyl hs18 hw2 hP ctx
  have huL14_nds : uL14 ∈ [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] := by
    have h := (hring.1 ⟨14, by decide⟩).1
    simp only [List.mem_append]; left; right; exact h
  have huR14_nds : uR14 ∈ [ctx.xXR] ++ ctx.inXR ++ [ctx.vXR] := by
    have h := (hring.1 ⟨14, by decide⟩).2.1
    simp only [List.mem_append]; left; right; exact h
  have huL14_C15 : uL14 ∈ (C r15).verts :=
    (D.hringCyc_verts r15 _).mp (List.mem_rotate.mp (List.getElem_mem _))
  have huR14_C15 : uR14 ∈ (C r15).verts :=
    (D.hringCyc_verts r15 _).mp (List.mem_rotate.mp (List.getElem_mem _))
  rcases hc_mem with ((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨_, ⟨f, hf, rfl⟩, rfl⟩) | ⟨f, hf, rfl⟩
  · -- `f ∈ Φ_XL`:
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨hn_on, hn_d⟩ := hnot_on_not_disk _ hse_cz.symm
    have hj_lt := cc_cutSide_X_above_C15 hs18 colCutL ctx.kXL ctx.hkXL_hi ctx.hkXL_lt ctx.P_XL ctx.hPXL_eq
      ctx.Φ_XL ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL]) (by simp [ctx.hΦXL_len]) ctx.hnds_XL_sub ctx.hnds_XL_iff
      ctx.hΦXL_st ctx.hΦ_at.1 uL14 huL14_nds huL14_C15 j hj hn_on hn_d
    exact Or.inr (Or.inl ⟨j, hj, hj_lt, hse_cz.symm⟩)
  · -- `f ∈ G0_X`: impossible (`G0_X ⊆ Γ0 ⊆ onDiskSide Γ15`)!
    exfalso
    obtain ⟨_, hn_d⟩ := hnot_on_not_disk f hse_cz.symm
    obtain ⟨g, hg, hseg⟩ := ctx.hG0X_on_Γ0 f hf
    have hg_d : T.onDiskSide Γ15 g :=
      hN.nested ⟨0, hs⟩ r15 (Fin.mk_lt_mk.mpr (by omega)) g hg
    have hlab_g : ∃ v ∈ (C ⟨0, hs⟩).verts, T.map.lab g = some v := by
      have hm : T.map.lab g ∈ (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)).map T.map.lab :=
        List.mem_map_of_mem hg
      rw [(T.fullTrace_labs hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)).1] at hm
      obtain ⟨v, _, hlv⟩ := List.mem_map.mp hm
      exact ⟨v, T.trackNodes_fullTrace_subset hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩) ⟨g, hg, hlv.symm⟩, hlv.symm⟩
    have hg_not15 : ¬ T.map.OnCycle Γ15 g := fun ⟨c15, hc15, hse15⟩ => by
      obtain ⟨v, hv0, hlg⟩ := hlab_g
      have htn : v ∈ T.trackNodes Γ15 := by
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc15
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse15 with h | h | h | h
        · exact ⟨_, hc15, (congrArg T.map.lab h.symm).trans hlg⟩
        · have hl2 := (T.fullTrace_labs hR (hN.grounded r15) (hN.avoids_center r15)).2 ⟨q, hq⟩
          exact ⟨Γ15[(q + 1) % Γ15.length]'(Nat.mod_lt _ (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)).1),
            List.getElem_mem _, hl2.symm.trans ((congrArg T.map.lab h.symm).trans hlg)⟩
        · exact ⟨_, hc15, (T.valid.2.1 _).2.symm.trans ((congrArg T.map.lab h.symm).trans hlg)⟩
        · have hl2 := (T.fullTrace_labs hR (hN.grounded r15) (hN.avoids_center r15)).2 ⟨q, hq⟩
          rw [T.valid.1.t0_t2] at h
          exact ⟨Γ15[(q + 1) % Γ15.length]'(Nat.mod_lt _ (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)).1),
            List.getElem_mem _, hl2.symm.trans ((T.valid.2.1 _).2.symm.trans ((congrArg T.map.lab h.symm).trans hlg))⟩
      exact Set.disjoint_left.mp (hN.disjoint ⟨0, hs⟩ r15 (fun h => by have := congrArg Fin.val h; change 0 = 15 at this; omega))
        hv0 (T.trackNodes_fullTrace_subset hR (hN.grounded r15) (hN.avoids_center r15) htn)
    have hfg : T.map.SameFaceSide Γ15 f g := by
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hseg with rfl | rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 _).symm))
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hg_not15⟩))
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 _).symm)))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hg_not15⟩)))
    exact hn_d (Relation.EqvGen.trans _ _ _ hfg hg_d)
  · -- `f ∈ Φ_XR`:
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    have hse_f : ctx.rim.M_rim.SameEdge z_exit (ctx.rim.embR (ctx.Φ_XR[j]'hj)) :=
      hse_cz.symm.trans (ctx.rim.M_rim.toMap.sameEdge_t0 _).symm
    obtain ⟨hn_on, hn_d⟩ := hnot_on_not_disk _ hse_f
    have hj_lt := cc_cutSide_X_above_C15 hs18 colCutR ctx.kXR ctx.hkXR_hi ctx.hkXR_lt ctx.P_XR ctx.hPXR_eq
      ctx.Φ_XR ([ctx.xXR] ++ ctx.inXR ++ [ctx.vXR]) (by simp [ctx.hΦXR_len]) ctx.hnds_XR_sub ctx.hnds_XR_iff
      ctx.hΦXR_st ctx.hΦ_at.2.1 uR14 huR14_nds huR14_C15 j hj hn_on hn_d
    exact Or.inr (Or.inr ⟨j, hj, hj_lt, hse_f⟩)
  · -- `f ∈ rimX`:
    exact Or.inl ⟨f, hf, hse_cz.symm.trans (ctx.rim.M_rim.toMap.sameEdge_t0 _).symm⟩

/-- **Y-side Outer-`Γ15` Exit Theorem:** symmetric counterpart of `cc_outerΓ15_exit_X` for `RecY`. -/
public theorem cc_outerΓ15_exit_Y {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {i : Fin R.cells.length} (hi_Y : inRecY ctx i)
    (hi_out : T.onOuterSide (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩))
      (T.shrunkFace arcChoice i)) :
    let r15 : Fin s := ⟨15, by omega⟩
    let Γ15 := T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)
    let Γ15_rim := Γ15.map ctx.rim.embR
    let vL14 := ((D.ringCyc r15).verts.rotate (D.rot r15))[cc_maxNodeIdx_Y hS hCyl hw2 hP D r15 colCutL]'(
      (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r15 colCutL).2.2.1.choose)
    let vR14 := ((D.ringCyc r15).verts.rotate (D.rot r15))[cc_minNodeIdx_Y hS hCyl hw2 hP D r15 colCutR]'(
      (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r15 colCutR).2.2.1.choose)
    ∃ x z_exit : Fin ctx.rim.M_rim.F,
      ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) x ∧
      ¬ ctx.rim.M_rim.OnCycle Γ15_rim x ∧
      ExitReach ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y Γ15_rim x z_exit ∧
      ctx.rim.M_rim.OnCycle ctx.Γ_RecY z_exit ∧
      ¬ ctx.rim.M_rim.OnCycle Γ15_rim z_exit ∧
      ((∃ c ∈ ctx.rimY_fwd, ctx.rim.M_rim.SameEdge z_exit c) ∨
       (∃ (j : ℕ) (hj : j < ctx.Φ_YL.length),
          j < ([ctx.yYL] ++ ctx.inYL ++ [ctx.vYL]).idxOf vL14 ∧
          ctx.rim.M_rim.SameEdge z_exit (ctx.rim.embR (ctx.Φ_YL[j]'hj))) ∨
       (∃ (j : ℕ) (hj : j < ctx.Φ_YR.length),
          j < ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR]).idxOf vR14 ∧
          ctx.rim.M_rim.SameEdge z_exit (ctx.rim.embR (ctx.Φ_YR[j]'hj)))) := by
  classical
  intro r15 Γ15 Γ15_rim vL14 vR14
  obtain ⟨_, hon_iff, hsep_rim, hdisk_lift, houter_lift⟩ :=
    cc_Γ15_rim_props hS hCyl hs18 hN ctx.rim
  have hpath := houter_lift (T.shrunkFace arcChoice i) hi_out
  obtain ⟨x, z_exit, hsf, hxn, hER, hzrec, hzn, hzrim⟩ :=
    cc_extract_exitReach ctx.rim.hMr_val.1 hpath hi_Y.2 ctx.hrim_not_Y
  refine ⟨x, z_exit, hsf, hxn, hER, hzrec, hzn, ?_⟩
  obtain ⟨c, hc_mem, hse_cz⟩ := hzrec
  rw [ctx.hΓY_eq] at hc_mem
  simp only [List.mem_append, List.mem_map, List.mem_reverse] at hc_mem
  have hnot_on_not_disk : ∀ f : Fin T.map.F, ctx.rim.M_rim.SameEdge z_exit (ctx.rim.embR f) →
      ¬ T.map.OnCycle Γ15 f ∧ ¬ T.onDiskSide Γ15 f := by
    intro f hse
    have hnf : ¬ T.map.OnCycle Γ15 f := fun h => by
      obtain ⟨g, hg, hseg⟩ := (hon_iff f).mpr h
      exact hzn ⟨g, hg, hseg.trans hse.symm⟩
    refine ⟨hnf, fun hd => ?_⟩
    have hf_ctr := hdisk_lift f hd
    have hnot_rim : ¬ ctx.rim.M_rim.OnCycle Γ15_rim (ctx.rim.embR f) := fun h => hnf ((hon_iff f).mp h)
    have hz_f : ctx.rim.M_rim.SameFaceSide Γ15_rim z_exit (ctx.rim.embR f) := by
      rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse.symm with rfl | rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (ctx.rim.hMr_val.1.t0_t0 _).symm))
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_rim⟩))
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (ctx.rim.hMr_val.1.t0_t0 _).symm)))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_rim⟩)))
    exact hsep_rim (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hf_ctr)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hz_f) hzrim))
  have hring := cc_rung_nodes_ordered hS hCyl hs18 hw2 hP ctx
  have hvL14_nds : vL14 ∈ [ctx.yYL] ++ ctx.inYL ++ [ctx.vYL] := by
    have h := (hring.1 ⟨14, by decide⟩).2.2.1
    simp only [List.mem_append]; left; right; exact h
  have hvR14_nds : vR14 ∈ [ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] := by
    have h := (hring.1 ⟨14, by decide⟩).2.2.2
    simp only [List.mem_append]; left; right; exact h
  have hvL14_C15 : vL14 ∈ (C r15).verts :=
    (D.hringCyc_verts r15 _).mp (List.mem_rotate.mp (List.getElem_mem _))
  have hvR14_C15 : vR14 ∈ (C r15).verts :=
    (D.hringCyc_verts r15 _).mp (List.mem_rotate.mp (List.getElem_mem _))
  rcases hc_mem with ((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨_, ⟨f, hf, rfl⟩, rfl⟩) | hf
  · -- `f ∈ Φ_YR`:
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨hn_on, hn_d⟩ := hnot_on_not_disk _ hse_cz.symm
    have hj_lt := cc_cutSide_Y_above_C15 hs18 colCutR ctx.kYR ctx.hkYR_lo ctx.hkYR_lt ctx.P_YR ctx.hPYR_eq
      ctx.Φ_YR ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR]) (by simp [ctx.hΦYR_len]) ctx.hnds_YR_sub ctx.hnds_YR_iff
      ctx.hΦYR_st ctx.hΦ_at.2.2.2 vR14 hvR14_nds hvR14_C15 j hj hn_on hn_d
    exact Or.inr (Or.inr ⟨j, hj, hj_lt, hse_cz.symm⟩)
  · -- `f ∈ G0_Y`: impossible!
    exfalso
    obtain ⟨_, hn_d⟩ := hnot_on_not_disk f hse_cz.symm
    obtain ⟨g, hg, hseg⟩ := ctx.hG0Y_on_Γ0 f hf
    have hg_d : T.onDiskSide Γ15 g :=
      hN.nested ⟨0, hs⟩ r15 (Fin.mk_lt_mk.mpr (by omega)) g hg
    have hlab_g : ∃ v ∈ (C ⟨0, hs⟩).verts, T.map.lab g = some v := by
      have hm : T.map.lab g ∈ (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)).map T.map.lab :=
        List.mem_map_of_mem hg
      rw [(T.fullTrace_labs hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)).1] at hm
      obtain ⟨v, _, hlv⟩ := List.mem_map.mp hm
      exact ⟨v, T.trackNodes_fullTrace_subset hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩) ⟨g, hg, hlv.symm⟩, hlv.symm⟩
    have hg_not15 : ¬ T.map.OnCycle Γ15 g := fun ⟨c15, hc15, hse15⟩ => by
      obtain ⟨v, hv0, hlg⟩ := hlab_g
      have htn : v ∈ T.trackNodes Γ15 := by
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc15
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse15 with h | h | h | h
        · exact ⟨_, hc15, (congrArg T.map.lab h.symm).trans hlg⟩
        · have hl2 := (T.fullTrace_labs hR (hN.grounded r15) (hN.avoids_center r15)).2 ⟨q, hq⟩
          exact ⟨Γ15[(q + 1) % Γ15.length]'(Nat.mod_lt _ (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)).1),
            List.getElem_mem _, hl2.symm.trans ((congrArg T.map.lab h.symm).trans hlg)⟩
        · exact ⟨_, hc15, (T.valid.2.1 _).2.symm.trans ((congrArg T.map.lab h.symm).trans hlg)⟩
        · have hl2 := (T.fullTrace_labs hR (hN.grounded r15) (hN.avoids_center r15)).2 ⟨q, hq⟩
          rw [T.valid.1.t0_t2] at h
          exact ⟨Γ15[(q + 1) % Γ15.length]'(Nat.mod_lt _ (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)).1),
            List.getElem_mem _, hl2.symm.trans ((T.valid.2.1 _).2.symm.trans ((congrArg T.map.lab h.symm).trans hlg))⟩
      exact Set.disjoint_left.mp (hN.disjoint ⟨0, hs⟩ r15 (fun h => by have := congrArg Fin.val h; change 0 = 15 at this; omega))
        hv0 (T.trackNodes_fullTrace_subset hR (hN.grounded r15) (hN.avoids_center r15) htn)
    have hfg : T.map.SameFaceSide Γ15 f g := by
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hseg with rfl | rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 _).symm))
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hg_not15⟩))
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (T.valid.1.t0_t0 _).symm)))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hg_not15⟩)))
    exact hn_d (Relation.EqvGen.trans _ _ _ hfg hg_d)
  · -- `f ∈ Φ_YL`:
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    have hse_f : ctx.rim.M_rim.SameEdge z_exit (ctx.rim.embR (ctx.Φ_YL[j]'hj)) :=
      hse_cz.symm.trans (ctx.rim.M_rim.toMap.sameEdge_t0 _).symm
    obtain ⟨hn_on, hn_d⟩ := hnot_on_not_disk _ hse_f
    have hj_lt := cc_cutSide_Y_above_C15 hs18 colCutL ctx.kYL ctx.hkYL_lo ctx.hkYL_lt ctx.P_YL ctx.hPYL_eq
      ctx.Φ_YL ([ctx.yYL] ++ ctx.inYL ++ [ctx.vYL]) (by simp [ctx.hΦYL_len]) ctx.hnds_YL_sub ctx.hnds_YL_iff
      ctx.hΦYL_st ctx.hΦ_at.2.2.1 vL14 hvL14_nds hvL14_C15 j hj hn_on hn_d
    exact Or.inr (Or.inl ⟨j, hj, hj_lt, hse_f⟩)
  · -- `c ∈ rimY_fwd`:
    exact Or.inl ⟨c, hf, hse_cz.symm⟩

end CutSideExit

end Wall

end MinorDecomp
