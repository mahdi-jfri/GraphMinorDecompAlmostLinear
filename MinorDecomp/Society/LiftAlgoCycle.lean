module

public import MinorDecomp.Society.LiftAlgoMath2
import MinorDecomp.Society.FrameMap
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2 & 3 cycle-extraction correctness on `R_cap.map` (Lemma 8.7 Word-RAM algorithm)

This file proves the core correctness theorem `algoCycle_correct` for Phases 2 and 3 of the
linear-time word-RAM algorithm for **Lemma 8.7 (Lifting through terminal partitions)** (Section 8):

1. Peeling `R_cap.map` to `isCompEdge` via `NodeMap.peelToConnectedSubgraph_rot_sf` yields the
   loopless connected sphere map `M_comp` whose `t1` equals `t1CompLoop` and whose `SameFace`
   equals `ReachIn`-connectivity (`EqvGen (faceStepOff isCompEdge)`).
2. Peeling `R_cap.map` to the 2-connected outer block `V_blk` of `M_comp` containing `Ω` via
   `NodeMap.peel_block_face_sides` yields the separating block-face cycle `C_D_math`.
3. Every non-`f_out` flag at any marked vertex and every flag at `C'` lies in `ReachIn`; by the
   4-neighbour guarantee `DiskBagGuarantees`, no hanging lobe of `M_comp` can enclose `f_in`, so
   every flag of `C_D_math` lies in `ReachIn` and every face along `C_D_math` meets a mark.
4. From any valid BFS 3 start `(v₀, z_in)` (`IsBfsStart`), `rotToReachInLoop` terminates in
   `< R_cap.map.F` steps at a flag `a` of `C_D_math` (or `t0(C_D_math)`), and `stackLoopEraseAux`
   terminates in `< R_cap.map.F` steps returning the exact cyclic rotation `(C_D, D_algo)`
   satisfying `AlgoCycleValid`.
-/

namespace MinorDecomp

/-! ## Section 1: Context structure and basic `R_cap.map` properties -/

private structure Phase23Ctx where
  D : LiftInputData
  hD : D.IsValid
  B_cap : Finset ℕ
  R_cap : Rendition
  hBG : DiskBagGuarantees D.S_cap_algo B_cap
  hR_rend : R_cap.IsRendition D.S_cap_algo
  hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap
  hDM : IsDiskMap D.S_cap_algo B_cap R_cap
  f_in : Fin R_cap.map.F
  hf_in : R_cap.map.lab f_in = some D.J.n

namespace Phase23Ctx

private abbrev A (ctx : Phase23Ctx) : NodeMap := ctx.R_cap.map
private theorem hAv (ctx : Phase23Ctx) : ctx.A.IsValid := ctx.hR_rend.1
private theorem hAχ (ctx : Phase23Ctx) : ctx.A.eulerChar = 2 := ctx.hR_rend.2.1
private theorem hΩ4 (ctx : Phase23Ctx) : 4 ≤ ctx.D.Ω.length := (ctx.D.four_le_Ω_and_C ctx.hD).1
private theorem hC4 (ctx : Phase23Ctx) : 4 ≤ ctx.D.C.length := (ctx.D.four_le_Ω_and_C ctx.hD).2
private theorem hΩnd (ctx : Phase23Ctx) : ctx.D.Ω.Nodup := ctx.hD.2.1.2.1

private theorem hlab_eq (ctx : Phase23Ctx) (z : Fin ctx.A.F) :
    ctx.A.lab z = some (LiftInputData.flagLab ctx.R_cap z) := by
  have hsome := ctx.hDM.1 z
  cases hl : ctx.A.lab z with
  | none => simp [hl] at hsome
  | some v => simp [LiftInputData.flagLab, hl]

private theorem hlab_mem_B (ctx : Phase23Ctx) (z : Fin ctx.A.F) :
    LiftInputData.flagLab ctx.R_cap z ∈ ctx.B_cap :=
  (ctx.hDCS.1 _).mp ⟨z, ctx.hlab_eq z⟩

private noncomputable def f_out (ctx : Phase23Ctx) : Fin ctx.A.F :=
  ⟨ctx.R_cap.outer, ctx.hDM.2.1.choose⟩

private theorem hf_out_len (ctx : Phase23Ctx) :
    ctx.A.faceLength ctx.f_out = ctx.D.Ω.length :=
  ctx.hDM.2.1.choose_spec.1

private theorem hf_out_lab (ctx : Phase23Ctx) (i : Fin ctx.D.Ω.length) :
    ctx.A.lab (ctx.A.faceStep^[i.1] ctx.f_out) = some ctx.D.Ω[i] :=
  ctx.hDM.2.1.choose_spec.2 i

private theorem hf_out_t0_lab (ctx : Phase23Ctx) (i : Fin ctx.D.Ω.length) :
    ctx.A.lab (ctx.A.t0 (ctx.A.faceStep^[i.1] ctx.f_out)) =
      some (ctx.D.Ω[(i.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))) := by
  have h1 := (ctx.hAv.2.1 (ctx.A.t0 (ctx.A.faceStep^[i.1] ctx.f_out))).1
  have h2 : ctx.A.faceStep (ctx.A.faceStep^[i.1] ctx.f_out) =
      ctx.A.faceStep^[(i.1 + 1) % ctx.D.Ω.length] ctx.f_out := by
    have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out (i.1 + 1)
    rw [ctx.hf_out_len] at hmod
    rw [← Function.iterate_succ_apply' ctx.A.faceStep]
    exact hmod.symm
  have h3 := ctx.hf_out_lab ⟨(i.1 + 1) % ctx.D.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩
  exact h1.symm.trans (by change ctx.A.lab (ctx.A.faceStep _) = _; rw [h2]; exact h3)

private theorem hC_sub (ctx : Phase23Ctx) : ∀ v ∈ ctx.D.C, v ∈ ctx.B_cap :=
  (ctx.D.disk_bag_transport ctx.hD ctx.hBG).2.2.2.2.1

private theorem hC'_sub (ctx : Phase23Ctx) : ∀ v ∈ ctx.D.C', v ∈ ctx.B_cap :=
  (ctx.D.disk_bag_transport ctx.hD ctx.hBG).2.2.2.2.2.1

private theorem hmem_C'_iff (ctx : Phase23Ctx) (v : ℕ) :
    v ∈ ctx.D.C' ↔ ctx.D.J.n ≤ v ∧ v < ctx.D.baseG := by
  simp only [LiftInputData.C', LiftInputData.baseG, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩; wr_omega
  · rintro ⟨h1, h2⟩; exact ⟨v - ctx.D.J.n, by wr_omega, by wr_omega⟩

private theorem hf_out_lab_mem_Ω (ctx : Phase23Ctx) {w : Fin ctx.A.F}
    (hw : ctx.A.SameFace ctx.f_out w) :
    LiftInputData.flagLab ctx.R_cap w ∈ ctx.D.Ω := by
  rcases ctx.hAv.1.sameFace_iff_orbits.mp hw with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
    rw [ctx.hf_out_len] at hmod
    have hr : k % ctx.D.Ω.length < ctx.D.Ω.length := Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)
    have hlab := ctx.hf_out_lab ⟨k % ctx.D.Ω.length, hr⟩
    dsimp only at hlab
    rw [hmod, hk] at hlab
    have heq : LiftInputData.flagLab ctx.R_cap w = ctx.D.Ω[k % ctx.D.Ω.length]'hr :=
      Option.some.inj ((ctx.hlab_eq w).symm.trans hlab)
    rw [heq]; exact List.getElem_mem hr
  · obtain ⟨k', hk'⟩ := ctx.hAv.1.sameFaceOrbit_t0_iff.mp ⟨k, hk⟩
    have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k'
    rw [ctx.hf_out_len] at hmod
    have hr : k' % ctx.D.Ω.length < ctx.D.Ω.length := Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)
    have hlab := ctx.hf_out_t0_lab ⟨k' % ctx.D.Ω.length, hr⟩
    dsimp only at hlab
    rw [hmod, hk', ctx.hAv.1.t0_t0] at hlab
    have heq : LiftInputData.flagLab ctx.R_cap w = ctx.D.Ω[(k' % ctx.D.Ω.length + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)) :=
      Option.some.inj ((ctx.hlab_eq w).symm.trans hlab)
    rw [heq]; exact List.getElem_mem _

private theorem houter_rim_se (ctx : Phase23Ctx) {a b : Fin ctx.A.F} (h : ctx.A.SameEdge a b) :
    LiftInputData.isOuterRimFlag ctx.R_cap a ↔ LiftInputData.isOuterRimFlag ctx.R_cap b := by
  constructor
  · rintro ⟨h1, w, hsf, hse⟩; exact ⟨h1, w, hsf, hse.trans h⟩
  · rintro ⟨h1, w, hsf, hse⟩; exact ⟨h1, w, hsf, hse.trans h.symm⟩

private theorem houter_rim_loopless (ctx : Phase23Ctx) {z : Fin ctx.A.F}
    (hz : LiftInputData.isOuterRimFlag ctx.R_cap z) :
    LiftInputData.flagLab ctx.R_cap z ≠ LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z) := by
  obtain ⟨h_lt, w, hsf, hse⟩ := hz
  have hsf' : ctx.A.SameFace ctx.f_out w := hsf
  have hw_ne : LiftInputData.flagLab ctx.R_cap w ≠ LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) := by
    have h1 : ∀ i : Fin ctx.D.Ω.length,
        LiftInputData.flagLab ctx.R_cap (ctx.A.faceStep^[i.1] ctx.f_out) ≠
        LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (ctx.A.faceStep^[i.1] ctx.f_out)) := by
      intro i heq
      have hlab1 : ctx.A.lab (ctx.A.faceStep^[i.1] ctx.f_out) = some ctx.D.Ω[i] := ctx.hf_out_lab i
      have hlab2 := ctx.hf_out_t0_lab i
      have hEq : ctx.D.Ω[i] = ctx.D.Ω[(i.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)) :=
        Option.some.inj (hlab1.symm.trans ((ctx.hlab_eq _).trans ((congrArg some heq).trans ((ctx.hlab_eq _).symm.trans hlab2))))
      have hidx := (List.Nodup.getElem_inj_iff ctx.hΩnd).mp hEq
      have hΩ4 := ctx.hΩ4
      by_cases hlt : i.1 + 1 < ctx.D.Ω.length
      · rw [Nat.mod_eq_of_lt hlt] at hidx; wr_omega
      · rw [show i.1 + 1 = ctx.D.Ω.length by wr_omega, Nat.mod_self] at hidx; wr_omega
    rcases ctx.hAv.1.sameFace_iff_orbits.mp hsf' with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
      rw [ctx.hf_out_len] at hmod
      have hr : k % ctx.D.Ω.length < ctx.D.Ω.length := Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)
      have hw_eq : w = ctx.A.faceStep^[k % ctx.D.Ω.length] ctx.f_out := hk.symm.trans hmod.symm
      rw [hw_eq]; exact h1 ⟨k % ctx.D.Ω.length, hr⟩
    · obtain ⟨k', hk'⟩ := ctx.hAv.1.sameFaceOrbit_t0_iff.mp ⟨k, hk⟩
      have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k'
      rw [ctx.hf_out_len] at hmod
      have hr : k' % ctx.D.Ω.length < ctx.D.Ω.length := Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)
      have hw_eq : ctx.A.t0 w = ctx.A.faceStep^[k' % ctx.D.Ω.length] ctx.f_out := hk'.symm.trans hmod.symm
      intro heq; apply h1 ⟨k' % ctx.D.Ω.length, hr⟩
      rw [← hw_eq, ctx.hAv.1.t0_t0]; exact heq.symm
  rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with rfl | rfl | rfl | rfl
  · exact hw_ne
  · rw [ctx.hAv.1.t0_t0]; exact hw_ne.symm
  · have hl1 : LiftInputData.flagLab ctx.R_cap (ctx.A.t2 w) = LiftInputData.flagLab ctx.R_cap w :=
      Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 w).2.trans (ctx.hlab_eq w)))
    have hl2 : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (ctx.A.t2 w)) = LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) := by
      rw [ctx.hAv.1.t0_t2]
      exact Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 (ctx.A.t0 w)).2.trans (ctx.hlab_eq _)))
    rw [hl1, hl2]; exact hw_ne
  · have hl1 : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (ctx.A.t2 w)) = LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) := by
      rw [ctx.hAv.1.t0_t2]
      exact Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 (ctx.A.t0 w)).2.trans (ctx.hlab_eq _)))
    have hl2 : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (ctx.A.t0 (ctx.A.t2 w))) = LiftInputData.flagLab ctx.R_cap w := by
      rw [ctx.hAv.1.t0_t0]
      exact Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 w).2.trans (ctx.hlab_eq w)))
    rw [hl1, hl2]; exact hw_ne.symm

private theorem hsurv_se (ctx : Phase23Ctx) {a b : Fin ctx.A.F} (h : ctx.A.SameEdge a b) :
    ctx.D.isSurvFlag ctx.R_cap a ↔ ctx.D.isSurvFlag ctx.R_cap b := by
  have hfl_t2 : ∀ x : Fin ctx.A.F, LiftInputData.flagLab ctx.R_cap (ctx.A.t2 x) = LiftInputData.flagLab ctx.R_cap x :=
    fun x => Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 x).2.trans (ctx.hlab_eq x)))
  have hstep : ∀ x y, ctx.A.eStep x y → (ctx.D.isSurvFlag ctx.R_cap x ↔ ctx.D.isSurvFlag ctx.R_cap y) := by
    intro x y hxy
    rcases hxy with rfl | rfl
    · unfold LiftInputData.isSurvFlag
      rw [ctx.houter_rim_se (ctx.A.sameEdge_t0 x), ctx.hAv.1.t0_t0]
      constructor
      · rintro (h1 | ⟨hne, hm1, hm2, hc1, hc2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨hne.symm, hm2, hm1, hc2, hc1⟩
      · rintro (h1 | ⟨hne, hm1, hm2, hc1, hc2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨hne.symm, hm2, hm1, hc2, hc1⟩
    · unfold LiftInputData.isSurvFlag
      rw [ctx.houter_rim_se (ctx.A.sameEdge_t2 x), hfl_t2 x, ctx.hAv.1.t0_t2, hfl_t2 (ctx.A.t0 x)]
  have hgen := Map.sameEdge_iff_eqvGen.mp h
  clear h
  induction hgen with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  | rel _ _ hr => exact hstep _ _ hr

private theorem hcomp_se (ctx : Phase23Ctx) {a b : Fin ctx.A.F} (h : ctx.A.SameEdge a b) :
    ctx.D.isCompEdge ctx.R_cap a ↔ ctx.D.isCompEdge ctx.R_cap b := by
  have hfl_t2 : ∀ x : Fin ctx.A.F, LiftInputData.flagLab ctx.R_cap (ctx.A.t2 x) = LiftInputData.flagLab ctx.R_cap x :=
    fun x => Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 x).2.trans (ctx.hlab_eq x)))
  have hstep : ∀ x y, ctx.A.eStep x y → (ctx.D.isCompEdge ctx.R_cap x ↔ ctx.D.isCompEdge ctx.R_cap y) := by
    intro x y hxy
    rcases hxy with rfl | rfl
    · unfold LiftInputData.isCompEdge
      rw [ctx.hsurv_se (ctx.A.sameEdge_t0 x), ctx.hAv.1.t0_t0]; tauto
    · unfold LiftInputData.isCompEdge
      rw [ctx.hsurv_se (ctx.A.sameEdge_t2 x), hfl_t2 x, ctx.hAv.1.t0_t2, hfl_t2 (ctx.A.t0 x)]
  have hgen := Map.sameEdge_iff_eqvGen.mp h
  clear h
  induction hgen with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  | rel _ _ hr => exact hstep _ _ hr

private theorem hcomp_loopless (ctx : Phase23Ctx) {z : Fin ctx.A.F}
    (hz : ctx.D.isCompEdge ctx.R_cap z) : ¬ ctx.A.SameVertex z (ctx.A.t0 z) := by
  intro hsv
  have hlab := ctx.hAv.lab_eq_of_sameVertex hsv
  have hfl : LiftInputData.flagLab ctx.R_cap z = LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z) :=
    Option.some.inj ((ctx.hlab_eq z).symm.trans (hlab.trans (ctx.hlab_eq _)))
  rcases hz.1 with hor | ⟨hne, _⟩
  · exact ctx.houter_rim_loopless hor hfl
  · exact hne hfl

private theorem hinCompΩFlag_of_sameVertex (ctx : Phase23Ctx) {a b : Fin ctx.A.F}
    (ha : ctx.D.inCompΩFlag ctx.R_cap a) (hsv : ctx.A.SameVertex a b) :
    ctx.D.inCompΩFlag ctx.R_cap b := by
  obtain ⟨h_lt, hgen⟩ := ha
  refine ⟨h_lt, Relation.EqvGen.trans _ a _ hgen ?_⟩
  have hv : Relation.EqvGen ctx.A.vStep a b := Map.sameVertex_iff_eqvGen.mp hsv
  exact hv.mono fun x y hxy => by
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private theorem hinCompΩ_iff_flag (ctx : Phase23Ctx) (z : Fin ctx.A.F) :
    ctx.D.inCompΩ ctx.R_cap (LiftInputData.flagLab ctx.R_cap z) ↔ ctx.D.inCompΩFlag ctx.R_cap z := by
  constructor
  · rintro ⟨w, hw, hwf⟩
    have hsv : ctx.A.SameVertex w z := ctx.hAv.2.2 w z _ hw (ctx.hlab_eq z)
    exact ctx.hinCompΩFlag_of_sameVertex hwf hsv
  · intro hzf; exact ⟨z, ctx.hlab_eq z, hzf⟩

private theorem hcomp_outer (ctx : Phase23Ctx) (w : Fin ctx.A.F)
    (hw : ctx.A.SameFace ctx.f_out w) : ctx.D.isCompEdge ctx.R_cap w := by
  have houter_surv : ∀ x, ctx.A.SameFace ctx.f_out x → ctx.D.isSurvFlag ctx.R_cap x := fun x hx =>
    Or.inl ⟨ctx.hDM.2.1.choose, x, hx, ctx.A.sameEdge_refl x⟩
  have hreach : ∀ x, ctx.A.SameFace ctx.f_out x → ctx.D.inCompΩFlag ctx.R_cap x := by
    intro x hx
    have hfgen : Relation.EqvGen ctx.A.fStep ctx.f_out x := Map.sameFace_iff_eqvGen.mp hx
    refine ⟨ctx.hDM.2.1.choose, ?_⟩
    have hstep_lift : ∀ a b, Relation.EqvGen ctx.A.fStep a b → ctx.A.SameFace ctx.f_out a →
        Relation.EqvGen (ctx.D.CompStep ctx.R_cap) a b := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact .refl _
      | symm p q hpq ih =>
        intro hq
        have hp : ctx.A.SameFace ctx.f_out p := hq.trans (Map.sameFace_iff_eqvGen.mpr hpq).symm
        exact (ih hp).symm
      | trans p q r hpq _ ih1 ih2 =>
        intro hp
        have hq : ctx.A.SameFace ctx.f_out q := hp.trans (Map.sameFace_iff_eqvGen.mpr hpq)
        exact Relation.EqvGen.trans _ q _ (ih1 hp) (ih2 hq)
      | rel p q hpq =>
        intro hp
        rcases hpq with rfl | rfl
        · exact .rel _ _ (Or.inr (Or.inr ⟨rfl, houter_surv p hp⟩))
        · exact .rel _ _ (Or.inl rfl)
    exact hstep_lift ctx.f_out x hfgen (ctx.A.sameFace_refl _)
  exact ⟨houter_surv w hw,
    (ctx.hinCompΩ_iff_flag w).mpr (hreach w hw),
    (ctx.hinCompΩ_iff_flag (ctx.A.t0 w)).mpr (hreach (ctx.A.t0 w) (hw.trans (ctx.A.sameFace_t0 w)))⟩

private theorem hcomp_conn (ctx : Phase23Ctx) :
    ∀ a b : Fin ctx.A.F, ctx.D.isCompEdge ctx.R_cap a → ctx.D.isCompEdge ctx.R_cap b →
      ∃ w : ctx.A.toMap.graph.Walk (Quot.mk ctx.A.vStep a) (Quot.mk ctx.A.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin ctx.A.F, ctx.D.isCompEdge ctx.R_cap z ∧
          ((Quot.mk ctx.A.vStep z = u ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = v) ∨
           (Quot.mk ctx.A.vStep z = v ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = u)) := by
  have hsymm : ∀ x y, ctx.D.CompStep ctx.R_cap x y → ctx.D.CompStep ctx.R_cap y x := by
    intro x y h
    rcases h with rfl | rfl | ⟨rfl, hs⟩
    · exact Or.inl (ctx.hAv.1.t1_t1 x).symm
    · exact Or.inr (Or.inl (ctx.hAv.1.t2_t2 x).symm)
    · exact Or.inr (Or.inr ⟨(ctx.hAv.1.t0_t0 x).symm, (ctx.hsurv_se (ctx.A.sameEdge_t0 x)).mp hs⟩)
  have hrev : ∀ {p q}, Relation.ReflTransGen (ctx.D.CompStep ctx.R_cap) p q →
      Relation.ReflTransGen (ctx.D.CompStep ctx.R_cap) q p := by
    intro p q h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact .head (hsymm _ _ hs) ih
  have hconv : ∀ p q, Relation.EqvGen (ctx.D.CompStep ctx.R_cap) p q →
      Relation.ReflTransGen (ctx.D.CompStep ctx.R_cap) p q := by
    intro p q h
    induction h with
    | refl _ => exact .refl
    | symm _ _ _ ih => exact hrev ih
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
    | rel _ _ hr => exact .single hr
  have hfrom_out : ∀ z : Fin ctx.A.F, ctx.D.inCompΩFlag ctx.R_cap z →
      ∃ w : ctx.A.toMap.graph.Walk (Quot.mk ctx.A.vStep ctx.f_out) (Quot.mk ctx.A.vStep z),
        ∀ u v, s(u, v) ∈ w.edges → ∃ e : Fin ctx.A.F, ctx.D.isCompEdge ctx.R_cap e ∧
          ((Quot.mk ctx.A.vStep e = u ∧ Quot.mk ctx.A.vStep (ctx.A.t0 e) = v) ∨
           (Quot.mk ctx.A.vStep e = v ∧ Quot.mk ctx.A.vStep (ctx.A.t0 e) = u)) := by
    intro z ⟨_, hgen⟩
    have hrt := hconv ctx.f_out z hgen
    clear hgen
    induction hrt with
    | refl => exact ⟨.nil, fun _ _ h => by simp at h⟩
    | @tail x y hfx hxy ih =>
      have hx_in : ctx.D.inCompΩFlag ctx.R_cap x := by
        refine ⟨ctx.hDM.2.1.choose, ?_⟩
        clear ih hxy
        induction hfx with
        | refl => exact .refl _
        | tail _ hs i => exact .trans _ _ _ i (.rel _ _ hs)
      have hy_in : ctx.D.inCompΩFlag ctx.R_cap y :=
        ⟨ctx.hDM.2.1.choose, .trans _ x _ hx_in.choose_spec (.rel _ _ hxy)⟩
      obtain ⟨w, hw⟩ := ih
      rcases hxy with rfl | rfl | ⟨rfl, hs⟩
      · refine ⟨w.copy rfl (ctx.A.sameVertex_t1 x), fun u v huv => ?_⟩
        exact hw u v ((SimpleGraph.Walk.edges_copy w rfl (ctx.A.sameVertex_t1 x)) ▸ huv)
      · refine ⟨w.copy rfl (ctx.A.sameVertex_t2 x), fun u v huv => ?_⟩
        exact hw u v ((SimpleGraph.Walk.edges_copy w rfl (ctx.A.sameVertex_t2 x)) ▸ huv)
      · have hce : ctx.D.isCompEdge ctx.R_cap x :=
          ⟨hs, (ctx.hinCompΩ_iff_flag x).mpr hx_in, (ctx.hinCompΩ_iff_flag (ctx.A.t0 x)).mpr hy_in⟩
        have hne : Quot.mk ctx.A.vStep x ≠ Quot.mk ctx.A.vStep (ctx.A.t0 x) := ctx.hcomp_loopless hce
        have hadj : ctx.A.toMap.graph.Adj (Quot.mk ctx.A.vStep x) (Quot.mk ctx.A.vStep (ctx.A.t0 x)) :=
          ⟨hne, x, Or.inl ⟨rfl, rfl⟩⟩
        refine ⟨w.append (.cons hadj .nil), fun u v huv => ?_⟩
        rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons,
          SimpleGraph.Walk.edges_nil, List.mem_singleton] at huv
        rcases huv with h1 | h2
        · exact hw u v h1
        · rw [Sym2.eq_iff] at h2
          exact ⟨x, hce, h2.imp (fun ⟨ha, hb⟩ => ⟨ha.symm, hb.symm⟩)
            (fun ⟨ha, hb⟩ => ⟨hb.symm, ha.symm⟩)⟩
  intro a b ha hb
  obtain ⟨wa, hwa⟩ := hfrom_out a ((ctx.hinCompΩ_iff_flag a).mp ha.2.1)
  obtain ⟨wb, hwb⟩ := hfrom_out b ((ctx.hinCompΩ_iff_flag b).mp hb.2.1)
  refine ⟨wa.reverse.append wb, fun u v huv => ?_⟩
  rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at huv
  rcases huv with h1 | h2
  · exact hwa u v h1
  · exact hwb u v h2

private theorem hC'_not_comp (ctx : Phase23Ctx) {z : Fin ctx.A.F}
    (hz : LiftInputData.flagLab ctx.R_cap z ∈ ctx.D.C') :
    ¬ ctx.D.isCompEdge ctx.R_cap z := by
  intro hce
  rcases hce.1 with ⟨_, w, hsf, hse⟩ | ⟨_, _, _, hnotC', _⟩
  · have hw_eq : LiftInputData.flagLab ctx.R_cap z ∈ ctx.D.Ω := by
      rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with rfl | rfl | rfl | rfl
      · exact ctx.hf_out_lab_mem_Ω hsf
      · exact ctx.hf_out_lab_mem_Ω (hsf.trans (ctx.A.sameFace_t0 w))
      · have hfl := Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 w).2.trans (ctx.hlab_eq w)))
        rw [hfl]; exact ctx.hf_out_lab_mem_Ω hsf
      · have hfl : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (ctx.A.t2 w)) =
            LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) := by
          rw [ctx.hAv.1.t0_t2]
          exact Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 (ctx.A.t0 w)).2.trans (ctx.hlab_eq _)))
        rw [hfl]; exact ctx.hf_out_lab_mem_Ω (hsf.trans (ctx.A.sameFace_t0 w))
    have hlt : LiftInputData.flagLab ctx.R_cap z < ctx.D.J.n := ctx.hD.2.1.2.2 _ hw_eq
    have hge := ((ctx.hmem_C'_iff _).mp hz).1
    wr_omega
  · exact hnotC' ((ctx.hmem_C'_iff _).mp hz)

private theorem hf_in_not_comp (ctx : Phase23Ctx) : ¬ ctx.D.isCompEdge ctx.R_cap ctx.f_in := by
  apply ctx.hC'_not_comp
  have hfl : LiftInputData.flagLab ctx.R_cap ctx.f_in = ctx.D.J.n :=
    Option.some.inj ((ctx.hlab_eq ctx.f_in).symm.trans ctx.hf_in)
  rw [hfl, ctx.hmem_C'_iff]
  have hC4 := ctx.hC4
  unfold LiftInputData.baseG LiftInputData.mC; wr_omega

/-! ## Section 2: `ReachIn` covers `C'` and all non-`f_out` flags at marks -/

/-- Any two flags at a vertex `u` with no `isCompEdge` flags at `u` are joined in `faceStepOff isCompEdge`. -/
private theorem reachIn_sameVertex_of_no_comp (ctx : Phase23Ctx) {a b : Fin ctx.A.F}
    (hsv : ctx.A.SameVertex a b)
    (hno : ∀ w : Fin ctx.A.F, ctx.A.SameVertex a w → ¬ ctx.D.isCompEdge ctx.R_cap w) :
    Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) a b := by
  have hv := Map.sameVertex_iff_eqvGen.mp hsv
  have haux : ∀ p q, Relation.EqvGen ctx.A.vStep p q → ctx.A.SameVertex a p →
      Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) p q := by
    intro p q hpq
    induction hpq with
    | refl _ => intro _; exact .refl _
    | symm x y hxy ih => intro hy; exact (ih (hy.trans (Map.sameVertex_iff_eqvGen.mpr hxy).symm)).symm
    | trans x y z hxy _ i1 i2 =>
      intro hx; exact .trans _ y _ (i1 hx) (i2 (hx.trans (Map.sameVertex_iff_eqvGen.mpr hxy)))
    | rel x y hxy =>
      intro hx
      rcases hxy with rfl | rfl
      · exact .rel _ _ (Or.inl (Or.inr rfl))
      · exact .rel _ _ (Or.inr ⟨rfl, hno x hx⟩)
  exact haux a b hv (ctx.A.sameVertex_refl a)

/-- At a marked vertex `m ∈ B_cap \ C'`, EVERY two non-`f_out` flags are connected by
`faceStepOff isCompEdge`. -/
private theorem reachIn_sameVertex_mark_non_outer (ctx : Phase23Ctx) {m : ℕ}
    (hm_mark : ctx.D.isMarkAlgo ctx.R_cap m = true)
    {a b : Fin ctx.A.F} (ha : ctx.A.lab a = some m) (hb : ctx.A.lab b = some m)
    (hao : ¬ ctx.A.SameFace ctx.f_out a) (hbo : ¬ ctx.A.SameFace ctx.f_out b) :
    Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) a b := by
  -- Every `isCompEdge` flag at `m` must be an outer-boundary cycle flag!
  have hcomp_outer_at_m : ∀ z : Fin ctx.A.F, ctx.A.lab z = some m → ctx.D.isCompEdge ctx.R_cap z →
      LiftInputData.isOuterRimFlag ctx.R_cap z := by
    intro z hlz hce
    rcases hce.1 with hor | ⟨_, hmf, _, _, _⟩
    · exact hor
    · have hfl : LiftInputData.flagLab ctx.R_cap z = m :=
        Option.some.inj ((ctx.hlab_eq z).symm.trans hlz)
      rw [hfl, hm_mark] at hmf; cases hmf
  by_cases hmΩ : m ∈ ctx.D.Ω
  · obtain ⟨i₀, hi₀, hm_eq⟩ := List.mem_iff_getElem.mp hmΩ
    let x₀ : Fin ctx.A.F := ctx.A.faceStep^[i₀] ctx.f_out
    have hx₀_lab : ctx.A.lab x₀ = some m := by
      have := ctx.hf_out_lab ⟨i₀, hi₀⟩; simpa [x₀, hm_eq] using this
    -- The ONLY `isCompEdge` flags at `m` are `{x₀, t1 x₀, t2 x₀, t2 (t1 x₀)}`:
    have hcomp_at_m : ∀ z : Fin ctx.A.F, ctx.A.lab z = some m → ctx.D.isCompEdge ctx.R_cap z →
        z = x₀ ∨ z = ctx.A.t1 x₀ ∨ z = ctx.A.t2 x₀ ∨ z = ctx.A.t2 (ctx.A.t1 x₀) := by
      intro z hlz hce
      obtain ⟨_, w, hsf, hse⟩ := hcomp_outer_at_m z hlz hce
      have hsf_z_edge : ∃ i : Fin ctx.D.Ω.length, ctx.A.SameEdge (ctx.A.faceStep^[i.1] ctx.f_out) z := by
        rcases ctx.hAv.1.sameFace_iff_orbits.mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
          rw [ctx.hf_out_len] at hmod
          have hr : k % ctx.D.Ω.length < ctx.D.Ω.length := Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)
          have hk' : ctx.A.faceStep^[k] ctx.f_out = w := hk
          exact ⟨⟨k % ctx.D.Ω.length, hr⟩, by dsimp only; rw [hmod, hk']; exact hse⟩
        · obtain ⟨k', hk'⟩ := ctx.hAv.1.sameFaceOrbit_t0_iff.mp ⟨k, hk⟩
          have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k'
          rw [ctx.hf_out_len] at hmod
          have hr : k' % ctx.D.Ω.length < ctx.D.Ω.length := Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)
          have hk'' : ctx.A.faceStep^[k'] ctx.f_out = ctx.A.t0 w := hk'
          exact ⟨⟨k' % ctx.D.Ω.length, hr⟩, by dsimp only; rw [hmod, hk'']; exact (ctx.A.sameEdge_t0 w).symm.trans hse⟩
      obtain ⟨i, hi⟩ := hsf_z_edge
      have hprev_eq : ∀ j : Fin ctx.D.Ω.length, (j.1 + 1) % ctx.D.Ω.length = i₀ →
          ctx.A.t0 (ctx.A.faceStep^[j.1] ctx.f_out) = ctx.A.t1 x₀ := by
        intro j hj
        have hstep : ctx.A.faceStep (ctx.A.faceStep^[j.1] ctx.f_out) = x₀ := by
          have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out (j.1 + 1)
          rw [ctx.hf_out_len, hj] at hmod
          rw [← Function.iterate_succ_apply' ctx.A.faceStep]
          exact hmod.symm
        have := congrArg ctx.A.t1 hstep
        change ctx.A.t1 (ctx.A.t1 (ctx.A.t0 (ctx.A.faceStep^[j.1] ctx.f_out))) = ctx.A.t1 x₀ at this
        rwa [ctx.hAv.1.t1_t1] at this
      rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hi with rfl | rfl | rfl | rfl
      · have hEq : ctx.D.Ω[i] = ctx.D.Ω[i₀] := Option.some.inj ((ctx.hf_out_lab i).symm.trans (hlz.trans (congrArg some hm_eq.symm)))
        have hi_eq := (List.Nodup.getElem_inj_iff ctx.hΩnd).mp hEq
        exact Or.inl (by dsimp only [x₀]; rw [hi_eq])
      · have hEq : ctx.D.Ω[(i.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)) = ctx.D.Ω[i₀] :=
          Option.some.inj ((ctx.hf_out_t0_lab i).symm.trans (hlz.trans (congrArg some hm_eq.symm)))
        exact Or.inr (Or.inl (hprev_eq i ((List.Nodup.getElem_inj_iff ctx.hΩnd).mp hEq)))
      · have hl' : ctx.A.lab (ctx.A.faceStep^[i.1] ctx.f_out) = some m := (ctx.hAv.2.1 _).2.symm.trans hlz
        have hEq : ctx.D.Ω[i] = ctx.D.Ω[i₀] := Option.some.inj ((ctx.hf_out_lab i).symm.trans (hl'.trans (congrArg some hm_eq.symm)))
        have hi_eq := (List.Nodup.getElem_inj_iff ctx.hΩnd).mp hEq
        exact Or.inr (Or.inr (Or.inl (by dsimp only [x₀]; rw [hi_eq])))
      · have hl' : ctx.A.lab (ctx.A.t0 (ctx.A.faceStep^[i.1] ctx.f_out)) = some m := by
          rw [ctx.hAv.1.t0_t2] at hlz; exact (ctx.hAv.2.1 _).2.symm.trans hlz
        have hEq : ctx.D.Ω[(i.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)) = ctx.D.Ω[i₀] :=
          Option.some.inj ((ctx.hf_out_t0_lab i).symm.trans (hl'.trans (congrArg some hm_eq.symm)))
        rw [ctx.hAv.1.t0_t2]
        exact Or.inr (Or.inr (Or.inr (congrArg ctx.A.t2 (hprev_eq i ((List.Nodup.getElem_inj_iff ctx.hΩnd).mp hEq)))))
    -- Now every non-`f_out` flag at `m` reaches `ctx.A.t2 x₀` via rotation `rot = t1 ∘ t2`!
    have hreach : ∀ z : Fin ctx.A.F, ctx.A.lab z = some m → ¬ ctx.A.SameFace ctx.f_out z →
        Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) (ctx.A.t2 x₀) z := by
      intro z hlz hoz
      let rot : Equiv.Perm (Fin ctx.A.F) :=
        Equiv.ofBijective (ctx.A.t1 ∘ ctx.A.t2) (ctx.hAv.1.t1_involutive.bijective.comp ctx.hAv.1.t2_involutive.bijective)
      let L := Function.minimalPeriod rot x₀
      have hL_pos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts
        ⟨orderOf rot, orderOf_pos rot, by
          show rot^[orderOf rot] x₀ = x₀
          rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
      have hL_ge2 : 2 ≤ L := by
        by_contra hlt
        have hL1 : L = 1 := by wr_omega
        have hfix : rot x₀ = x₀ := by
          have := Function.iterate_minimalPeriod (f := rot) (x := x₀)
          simpa [L, hL1] using this
        have ht1_eq : ctx.A.t2 x₀ = ctx.A.t1 x₀ := by
          have := congrArg ctx.A.t1 hfix
          change ctx.A.t1 (ctx.A.t1 (ctx.A.t2 x₀)) = ctx.A.t1 x₀ at this
          rwa [ctx.hAv.1.t1_t1] at this
        have hΩ4 := ctx.hΩ4
        have hlab_t2 : ctx.A.lab (ctx.A.t0 (ctx.A.t2 x₀)) =
            some (ctx.D.Ω[(i₀ + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by wr_omega))) := by
          rw [ctx.hAv.1.t0_t2, (ctx.hAv.2.1 _).2]; exact ctx.hf_out_t0_lab ⟨i₀, hi₀⟩
        have hlab_t1 : ctx.A.lab (ctx.A.t0 (ctx.A.t1 x₀)) =
            some (ctx.D.Ω[(i₀ + ctx.D.Ω.length - 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by wr_omega))) := by
          have hprev : ctx.A.faceStep (ctx.A.faceStep^[(i₀ + ctx.D.Ω.length - 1) % ctx.D.Ω.length] ctx.f_out) = x₀ := by
            rw [← Function.iterate_succ_apply' ctx.A.faceStep, ← ctx.hf_out_len,
              ← ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out, ctx.hf_out_len]
            have hm : ((i₀ + ctx.D.Ω.length - 1) % ctx.D.Ω.length + 1) % ctx.D.Ω.length = i₀ := by
              rw [Nat.mod_add_mod, show i₀ + ctx.D.Ω.length - 1 + 1 = i₀ + ctx.D.Ω.length by wr_omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
            rw [hm]
          have ht0_eq : ctx.A.t0 (ctx.A.t1 x₀) = ctx.A.faceStep^[(i₀ + ctx.D.Ω.length - 1) % ctx.D.Ω.length] ctx.f_out := by
            rw [← hprev]; change ctx.A.t0 (ctx.A.t1 (ctx.A.t1 (ctx.A.t0 _))) = _; rw [ctx.hAv.1.t1_t1, ctx.hAv.1.t0_t0]
          rw [ht0_eq]; exact ctx.hf_out_lab ⟨(i₀ + ctx.D.Ω.length - 1) % ctx.D.Ω.length, Nat.mod_lt _ (by wr_omega)⟩
        have hEq := Option.some.inj (hlab_t2.symm.trans ((congrArg (fun u => ctx.A.lab (ctx.A.t0 u)) ht1_eq).trans hlab_t1))
        have hidx := (List.Nodup.getElem_inj_iff ctx.hΩnd).mp hEq
        by_cases h1 : i₀ = 0
        · subst h1
          rw [Nat.mod_eq_of_lt (by wr_omega : 1 < ctx.D.Ω.length),
            Nat.mod_eq_of_lt (by wr_omega : 0 + ctx.D.Ω.length - 1 < ctx.D.Ω.length)] at hidx; wr_omega
        · by_cases h2 : i₀ + 1 < ctx.D.Ω.length
          · rw [Nat.mod_eq_of_lt h2, show i₀ + ctx.D.Ω.length - 1 = (i₀ - 1) + ctx.D.Ω.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega : i₀ - 1 < ctx.D.Ω.length)] at hidx; wr_omega
          · rw [show i₀ + 1 = ctx.D.Ω.length by wr_omega, Nat.mod_self,
              show i₀ + ctx.D.Ω.length - 1 = (i₀ - 1) + ctx.D.Ω.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega : i₀ - 1 < ctx.D.Ω.length)] at hidx; wr_omega
      have hparity : ∀ j : ℕ, ∀ y : Fin ctx.A.F, rot^[j] y ≠ ctx.A.t1 y ∧ rot^[j] y ≠ ctx.A.t2 y := by
        intro j
        induction j with
        | zero => intro y; exact ⟨fun h => ctx.hAv.1.t1_ne y h.symm, fun h => ctx.hAv.1.t2_ne y h.symm⟩
        | succ j ihj =>
          intro y
          constructor
          · intro h
            rw [Function.iterate_succ_apply'] at h
            have h' : ctx.A.t2 (rot^[j] y) = y := by
              have := congrArg ctx.A.t1 h
              change ctx.A.t1 (ctx.A.t1 (ctx.A.t2 (rot^[j] y))) = ctx.A.t1 (ctx.A.t1 y) at this
              rwa [ctx.hAv.1.t1_t1, ctx.hAv.1.t1_t1] at this
            exact (ihj y).2 (by calc rot^[j] y = ctx.A.t2 (ctx.A.t2 (rot^[j] y)) := (ctx.hAv.1.t2_t2 _).symm
              _ = ctx.A.t2 y := congrArg ctx.A.t2 h')
          · intro h
            rw [Function.iterate_succ_apply] at h
            have h' : rot^[j] (ctx.A.t1 (ctx.A.t2 y)) = ctx.A.t1 (ctx.A.t1 (ctx.A.t2 y)) := by
              rw [ctx.hAv.1.t1_t1]; exact h
            exact (ihj (ctx.A.t1 (ctx.A.t2 y))).1 h'
      have hind : ∀ k, 1 ≤ k → k < L →
          Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) (ctx.A.t2 x₀) (rot^[k] x₀) := by
        intro k hk1 hkL
        induction k with
        | zero => wr_omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; exact .rel _ _ (Or.inl (Or.inr rfl))
          · have hprev := ih (by wr_omega) (by wr_omega)
            have hlab_k : ctx.A.lab (rot^[k] x₀) = some m := by
              have hsv_k : ctx.A.SameVertex x₀ (rot^[k] x₀) := by
                clear ih hprev hk0 hk1 hkL
                induction k with
                | zero => rfl
                | succ j ihj =>
                  rw [Function.iterate_succ_apply']
                  exact ihj.trans ((ctx.A.sameVertex_t2 _).trans (ctx.A.sameVertex_t1 _))
              exact (ctx.hAv.lab_eq_of_sameVertex hsv_k.symm).trans hx₀_lab
            have hnk : ¬ ctx.D.isCompEdge ctx.R_cap (rot^[k] x₀) := by
              intro hk_true
              rcases hcomp_at_m _ hlab_k hk_true with h1 | h2 | h3 | h4
              · have := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp h1
                have hle := Nat.le_of_dvd (by wr_omega : 0 < k) this
                wr_omega
              · exact (hparity k x₀).1 h2
              · exact (hparity k x₀).2 h3
              · have hper : rot^[k + 1] x₀ = x₀ := by
                  rw [Function.iterate_succ_apply', h4]
                  change ctx.A.t1 (ctx.A.t2 (ctx.A.t2 (ctx.A.t1 x₀))) = x₀
                  rw [ctx.hAv.1.t2_t2, ctx.hAv.1.t1_t1]
                have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
                have hle := Nat.le_of_dvd (by wr_omega : 0 < k + 1) hdvd
                wr_omega
            rw [Function.iterate_succ_apply']
            exact .trans _ _ _ hprev
              (.trans _ _ _ (.rel _ _ (Or.inr ⟨rfl, hnk⟩)) (.rel _ _ (Or.inl (Or.inr rfl))))
      have hrot_mod : ∀ k : ℕ, rot^[k] x₀ = rot^[k % L] x₀ := by
        intro k
        have hmul : ∀ q, rot^[L * q] x₀ = x₀ := by
          intro q; induction q with
          | zero => rfl
          | succ q ihq =>
            rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq]
            exact Function.iterate_minimalPeriod
        conv_lhs => rw [← Nat.div_add_mod k L, add_comm]
        rw [Function.iterate_add_apply, hmul]
      -- Since `SameVertex x₀ z`, `z = rot^[r] x₀` or `z = t2 (rot^[r] x₀)` for some `r < L`.
      have hsv_xz : ctx.A.SameVertex x₀ z := ctx.hAv.2.2 x₀ z m hx₀_lab hlz
      have horb_z : ∃ r < L, z = rot^[r] x₀ ∨ z = ctx.A.t2 (rot^[r] x₀) := by
        have hv_gen := Map.sameVertex_iff_eqvGen.mp hsv_xz
        have hv_symm : ∀ p q, ctx.A.vStep p q → ctx.A.vStep q p := by
          intro p q hpq; rcases hpq with rfl | rfl
          · exact Or.inl (ctx.hAv.1.t1_t1 p).symm
          · exact Or.inr (ctx.hAv.1.t2_t2 p).symm
        have hv_rev : ∀ {p q}, Relation.ReflTransGen ctx.A.vStep p q → Relation.ReflTransGen ctx.A.vStep q p := by
          intro p q h; induction h with
          | refl => exact .refl
          | tail _ hs ih => exact .head (hv_symm _ _ hs) ih
        have hv_rt : Relation.ReflTransGen ctx.A.vStep x₀ z := by
          have hconv : ∀ p q, Relation.EqvGen ctx.A.vStep p q → Relation.ReflTransGen ctx.A.vStep p q := by
            intro p q h; induction h with
            | refl _ => exact .refl
            | symm _ _ _ ih => exact hv_rev ih
            | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
            | rel _ _ hr => exact .single hr
          exact hconv x₀ z hv_gen
        clear hlz hoz hsv_xz hv_gen
        induction hv_rt with
        | refl => exact ⟨0, hL_pos, Or.inl rfl⟩
        | @tail p q _ hpq ih =>
          obtain ⟨r, hr, hp1 | hp2⟩ := ih
          · rcases hpq with rfl | rfl
            · refine ⟨(r + L - 1) % L, Nat.mod_lt _ hL_pos, Or.inr ?_⟩
              have hstep : rot (rot^[(r + L - 1) % L] x₀) = rot^[r] x₀ := by
                rw [← Function.iterate_succ_apply' rot, hrot_mod]
                have hm : ((r + L - 1) % L + 1) % L = r := by
                  rw [Nat.mod_add_mod, show r + L - 1 + 1 = r + L by wr_omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hr]
                rw [hm]
              rw [hp1, ← hstep]; change ctx.A.t1 (ctx.A.t1 (ctx.A.t2 _)) = _
              rw [ctx.hAv.1.t1_t1]
            · exact ⟨r, hr, Or.inr (congrArg ctx.A.t2 hp1)⟩
          · rcases hpq with rfl | rfl
            · refine ⟨(r + 1) % L, Nat.mod_lt _ hL_pos, Or.inl ?_⟩
              rw [hp2, ← hrot_mod (r + 1), Function.iterate_succ_apply']; rfl
            · exact ⟨r, hr, Or.inl (by rw [hp2, ctx.hAv.1.t2_t2])⟩
      obtain ⟨r, hr, rfl | rfl⟩ := horb_z
      · by_cases hr0 : r = 0
        · subst hr0; exfalso; exact hoz (ctx.A.sameFace_faceStep_iterate ctx.f_out i₀)
        · exact hind r (by wr_omega) hr
      · by_cases hr0 : r = 0
        · subst hr0; exact .refl _
        · have hprev := hind r (by wr_omega) hr
          have hlab_r : ctx.A.lab (rot^[r] x₀) = some m := by
            rw [← (ctx.hAv.2.1 (rot^[r] x₀)).2]; exact hlz
          by_cases hkr : ctx.D.isCompEdge ctx.R_cap (rot^[r] x₀)
          · rcases hcomp_at_m _ hlab_r hkr with h1 | h2 | h3 | h4
            · exfalso
              have := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp h1
              have := Nat.le_of_dvd (by wr_omega : 0 < r) this; wr_omega
            · exact (hparity r x₀).1 h2 |>.elim
            · exact (hparity r x₀).2 h3 |>.elim
            · exfalso
              rw [h4, ctx.hAv.1.t2_t2] at hoz
              exact hoz ((ctx.A.sameFace_faceStep_iterate ctx.f_out i₀).trans (ctx.A.sameFace_t1 x₀))
          · exact .trans _ _ _ hprev (.rel _ _ (Or.inr ⟨rfl, hkr⟩))
    exact .trans _ (ctx.A.t2 x₀) _ (hreach a ha hao).symm (hreach b hb hbo)
  · -- `m ∉ D.Ω`: NO flag at `m` is `isCompEdge`!
    apply ctx.reachIn_sameVertex_of_no_comp (ctx.hAv.2.2 a b m ha hb)
    intro w haw hce
    have hlw : ctx.A.lab w = some m := (ctx.hAv.lab_eq_of_sameVertex haw.symm).trans ha
    obtain ⟨_, u, hsf, hse⟩ := hcomp_outer_at_m w hlw hce
    have hm_in_Ω : m ∈ ctx.D.Ω := by
      have hfl : LiftInputData.flagLab ctx.R_cap w = m :=
        Option.some.inj ((ctx.hlab_eq w).symm.trans hlw)
      rw [← hfl]
      rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with rfl | rfl | rfl | rfl
      · exact ctx.hf_out_lab_mem_Ω hsf
      · exact ctx.hf_out_lab_mem_Ω (hsf.trans (ctx.A.sameFace_t0 u))
      · have h1 := Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 u).2.trans (ctx.hlab_eq u)))
        rw [h1]; exact ctx.hf_out_lab_mem_Ω hsf
      · have h1 : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (ctx.A.t2 u)) =
            LiftInputData.flagLab ctx.R_cap (ctx.A.t0 u) := by
          rw [ctx.hAv.1.t0_t2]
          exact Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 (ctx.A.t0 u)).2.trans (ctx.hlab_eq _)))
        rw [h1]; exact ctx.hf_out_lab_mem_Ω (hsf.trans (ctx.A.sameFace_t0 u))
    exact hmΩ hm_in_Ω

/-- Every flag at any `c' ∈ D.C'` lies in `ReachIn`. -/
private theorem hC'_in_reachIn (ctx : Phase23Ctx) {z : Fin ctx.A.F}
    (hz : LiftInputData.flagLab ctx.R_cap z ∈ ctx.D.C') :
    ctx.D.ReachIn ctx.R_cap ctx.f_in z := by
  have hmC : 4 ≤ ctx.D.mC := ctx.hC4
  -- Walk `r = 0, 1, ..., mC - 1` along `C'` via `C'RimEdges`:
  have hstep_C' : ∀ r < ctx.D.mC,
      ∃ w : Fin ctx.A.F, ctx.A.lab w = some (ctx.D.J.n + r) ∧
        ctx.D.ReachIn ctx.R_cap ctx.f_in w := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨ctx.f_in, by simpa using ctx.hf_in, .refl _⟩
    | succ r ih =>
      intro hr
      obtain ⟨w, hlw, hrw⟩ := ih (by wr_omega)
      have hr_mem : ctx.D.J.n + r ∈ ctx.D.C' := (ctx.hmem_C'_iff _).mpr ⟨by wr_omega, by unfold LiftInputData.baseG; wr_omega⟩
      have hr1_mem : ctx.D.J.n + (r + 1) ∈ ctx.D.C' := (ctx.hmem_C'_iff _).mpr ⟨by wr_omega, by unfold LiftInputData.baseG; wr_omega⟩
      have hadjG : ctx.D.G_cap_algo.adj.Adj (ctx.D.J.n + r) (ctx.D.J.n + (r + 1)) := by
        refine ⟨by wr_omega, (ctx.D.J.n + r, ctx.D.J.n + (r + 1)), ?_, Or.inl ⟨rfl, rfl⟩⟩
        change (ctx.D.J.n + r, ctx.D.J.n + (r + 1)) ∈ ctx.D.capEdgesTagged.map Prod.fst
        refine List.mem_map.mpr ⟨((ctx.D.J.n + r, ctx.D.J.n + (r + 1)), 3, 0), ?_, rfl⟩
        unfold LiftInputData.capEdgesTagged
        apply List.mem_append_right
        refine List.mem_map.mpr ⟨(ctx.D.J.n + r, ctx.D.J.n + (r + 1)), ?_, rfl⟩
        unfold LiftInputData.capAuxEdges
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        refine List.mem_map.mpr ⟨r, List.mem_range.mpr (by wr_omega), ?_⟩
        rw [Nat.mod_eq_of_lt hr]
      have hadjT : (setTorso ctx.D.G_cap_algo ctx.B_cap).Adj (ctx.D.J.n + r) (ctx.D.J.n + (r + 1)) :=
        ⟨by wr_omega, ctx.hC'_sub _ hr_mem, ctx.hC'_sub _ hr1_mem, Or.inl hadjG⟩
      obtain ⟨e, he1, he2⟩ := ctx.D.edge_of_torso_in_Rcap ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.hDM hadjT
      have hwe : Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) w e := by
        apply ctx.reachIn_sameVertex_of_no_comp (ctx.hAv.2.2 w e _ hlw he1)
        intro u hu
        apply ctx.hC'_not_comp
        have hlu : ctx.A.lab u = some (ctx.D.J.n + r) := (ctx.hAv.lab_eq_of_sameVertex hu.symm).trans hlw
        have hfl : LiftInputData.flagLab ctx.R_cap u = ctx.D.J.n + r :=
          Option.some.inj ((ctx.hlab_eq u).symm.trans hlu)
        rw [hfl]; exact hr_mem
      exact ⟨ctx.A.t0 e, he2, .trans _ w _ hrw (.trans _ e _ hwe (.rel _ _ (Or.inl (Or.inl rfl))))⟩
  obtain ⟨h1, h2⟩ := (ctx.hmem_C'_iff _).mp hz
  have hr : LiftInputData.flagLab ctx.R_cap z - ctx.D.J.n < ctx.D.mC := by
    unfold LiftInputData.baseG at h2; wr_omega
  obtain ⟨w, hlw, hrw⟩ := hstep_C' (LiftInputData.flagLab ctx.R_cap z - ctx.D.J.n) hr
  have hlw' : ctx.A.lab w = some (LiftInputData.flagLab ctx.R_cap z) := by
    rwa [Nat.add_sub_of_le h1] at hlw
  have hwz := ctx.reachIn_sameVertex_of_no_comp (ctx.hAv.2.2 w z _ hlw' (ctx.hlab_eq z)) (fun u hu => by
    apply ctx.hC'_not_comp
    have hlu := (ctx.hAv.lab_eq_of_sameVertex hu.symm).trans hlw'
    have hfl := Option.some.inj ((ctx.hlab_eq u).symm.trans hlu)
    rw [hfl]; exact hz)
  exact .trans _ w _ hrw hwz

/-- Every non-`f_out` flag at any marked vertex `m ∈ B_cap \ C'` lies in `ReachIn`. -/
private theorem hmark_non_outer_in_reachIn (ctx : Phase23Ctx) {m : ℕ}
    (hmB : m ∈ ctx.B_cap) (hm_notC' : m ∉ ctx.D.C')
    (hm_mark : ctx.D.isMarkAlgo ctx.R_cap m = true)
    {z : Fin ctx.A.F} (hlz : ctx.A.lab z = some m) (hzo : ¬ ctx.A.SameFace ctx.f_out z) :
    ctx.D.ReachIn ctx.R_cap ctx.f_in z := by
  -- First, any vertex `c₀ ∈ D.C` has a non-`f_out` flag in `ReachIn` (from the spoke to `C'`).
  have hC_reach : ∀ c₀ ∈ ctx.D.C, ∃ w : Fin ctx.A.F,
      ctx.A.lab w = some c₀ ∧ ¬ ctx.A.SameFace ctx.f_out w ∧ ctx.D.ReachIn ctx.R_cap ctx.f_in w := by
    intro c₀ hc₀
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc₀
    have hr_mC : r < ctx.D.mC := hr
    have hr_C' : ctx.D.J.n + r ∈ ctx.D.C' :=
      (ctx.hmem_C'_iff _).mpr ⟨by wr_omega, by unfold LiftInputData.baseG; wr_omega⟩
    have hc_lt : ctx.D.C[r]'hr < ctx.D.J.n := (ctx.D.toLiftInput ctx.hD).C_lt (ctx.D.C_eq ctx.hD ▸ List.getElem_mem hr)
    have hadjG : ctx.D.G_cap_algo.adj.Adj (ctx.D.J.n + r) (ctx.D.C[r]'hr) := by
      refine ⟨by wr_omega, (ctx.D.J.n + r, ctx.D.C[r]'hr), ?_, Or.inl ⟨rfl, rfl⟩⟩
      change (ctx.D.J.n + r, ctx.D.C[r]'hr) ∈ ctx.D.capEdgesTagged.map Prod.fst
      refine List.mem_map.mpr ⟨((ctx.D.J.n + r, ctx.D.C[r]'hr), 3, 0), ?_, rfl⟩
      unfold LiftInputData.capEdgesTagged
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨(ctx.D.J.n + r, ctx.D.C[r]'hr), ?_, rfl⟩
      unfold LiftInputData.capAuxEdges
      apply List.mem_append_left; apply List.mem_append_right
      refine List.mem_map.mpr ⟨r, List.mem_range.mpr hr_mC, ?_⟩
      rw [List.getD_eq_getElem _ _ hr]
    have hadjT : (setTorso ctx.D.G_cap_algo ctx.B_cap).Adj (ctx.D.J.n + r) (ctx.D.C[r]'hr) :=
      ⟨by wr_omega, ctx.hC'_sub _ hr_C', ctx.hC_sub _ (List.getElem_mem hr), Or.inl hadjG⟩
    obtain ⟨e, he1, he2⟩ := ctx.D.edge_of_torso_in_Rcap ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.hDM hadjT
    have he_in : ctx.D.ReachIn ctx.R_cap ctx.f_in e := by
      apply ctx.hC'_in_reachIn
      have hfl := Option.some.inj ((ctx.hlab_eq e).symm.trans he1)
      rw [hfl]; exact hr_C'
    have hnot_out : ¬ ctx.A.SameFace ctx.f_out (ctx.A.t0 e) := by
      intro hsf
      have he_Ω := ctx.hf_out_lab_mem_Ω (hsf.trans (ctx.A.sameFace_t0 e).symm)
      have hfl := Option.some.inj ((ctx.hlab_eq e).symm.trans he1)
      rw [hfl] at he_Ω
      have := ctx.hD.2.1.2.2 _ he_Ω; dsimp only at this; wr_omega
    exact ⟨ctx.A.t0 e, he2, hnot_out, .trans _ e _ he_in (.rel _ _ (Or.inl (Or.inl rfl)))⟩
  -- Now walk along `marks_connected_in_Rcap` from `m` to `c₀ ∈ D.C`!
  obtain ⟨c₀, hc₀, q, hq⟩ := ctx.D.marks_connected_in_Rcap ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS hmB hm_notC' hm_mark
  have hwalk_reach : ∀ {a b : ℕ} (w : (setTorso ctx.D.G_cap_algo ctx.B_cap).Walk a b),
      (∀ x ∈ w.support, x ∈ ctx.B_cap ∧ x ∉ ctx.D.C' ∧ ctx.D.isMarkAlgo ctx.R_cap x = true) →
      (∃ fb : Fin ctx.A.F, ctx.A.lab fb = some b ∧ ¬ ctx.A.SameFace ctx.f_out fb ∧ ctx.D.ReachIn ctx.R_cap ctx.f_in fb) →
      ∃ fa : Fin ctx.A.F, ctx.A.lab fa = some a ∧ ¬ ctx.A.SameFace ctx.f_out fa ∧ ctx.D.ReachIn ctx.R_cap ctx.f_in fa := by
    intro a b w
    induction w with
    | nil => intro _ hb; exact hb
    | @cons u v _ huv rest ih =>
      intro hsupp hb
      obtain ⟨fv, hfv_lab, hfv_no, hfv_in⟩ := ih (fun x hx => hsupp x (List.mem_cons_of_mem _ hx)) hb
      obtain ⟨e, he1, he2⟩ := ctx.D.edge_of_torso_in_Rcap ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.hDM huv
      have hv_mark : ctx.D.isMarkAlgo ctx.R_cap v = true :=
        (hsupp v (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))).2.2
      -- Pick the non-`f_out` side of edge `e`: either `e` itself or `ctx.A.t2 e`!
      have hpick : ∃ e' : Fin ctx.A.F, ctx.A.lab e' = some u ∧ ctx.A.lab (ctx.A.t0 e') = some v ∧
          ¬ ctx.A.SameFace ctx.f_out e' := by
        by_cases hsf : ctx.A.SameFace ctx.f_out e
        · refine ⟨ctx.A.t2 e, (ctx.hAv.2.1 e).2.trans he1, ?_, ?_⟩
          · rw [ctx.hAv.1.t0_t2]; exact (ctx.hAv.2.1 (ctx.A.t0 e)).2.trans he2
          · intro hsf2
            have hne_orbs : ∀ x : Fin ctx.A.F, ctx.A.SameFace ctx.f_out x → ¬ ctx.A.SameFace ctx.f_out (ctx.A.t2 x) := by
              intro x hx hx2
              -- Since `f_out` has `Ω.Nodup` and length `Ω.length ≥ 4`, the ONLY flags in `f_out` with label `u`
              -- are `f_i` (orbit of `f_out`) and `t0 f_{i-1} = t1 f_i` (orbit of `t0 f_out`)!
              have hlab_uniq : ∀ y : Fin ctx.A.F, ctx.A.SameFace ctx.f_out y → ctx.A.lab y = ctx.A.lab x →
                  y = x ∨ y = ctx.A.t1 x := by
                intro y hy hly
                have hget_orb : ∀ w : Fin ctx.A.F, ctx.A.SameFace ctx.f_out w →
                    ∃ i : Fin ctx.D.Ω.length,
                      w = ctx.A.faceStep^[i.1] ctx.f_out ∨ w = ctx.A.t1 (ctx.A.faceStep^[i.1] ctx.f_out) := by
                  intro w hw
                  rcases ctx.hAv.1.sameFace_iff_orbits.mp hw with ⟨k, hk⟩ | ⟨k, hk⟩
                  · have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
                    rw [ctx.hf_out_len] at hmod
                    exact ⟨⟨k % ctx.D.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩, Or.inl (hk.symm.trans hmod.symm)⟩
                  · obtain ⟨k', hk'⟩ := ctx.hAv.1.sameFaceOrbit_t0_iff.mp ⟨k, hk⟩
                    have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k'
                    rw [ctx.hf_out_len] at hmod
                    let r := (k' % ctx.D.Ω.length + 1) % ctx.D.Ω.length
                    have hr : r < ctx.D.Ω.length := Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)
                    refine ⟨⟨r, hr⟩, Or.inr ?_⟩
                    have hstep : ctx.A.faceStep (ctx.A.faceStep^[k' % ctx.D.Ω.length] ctx.f_out) = ctx.A.faceStep^[r] ctx.f_out := by
                      rw [← Function.iterate_succ_apply' ctx.A.faceStep, ← ctx.hf_out_len,
                        ← ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out, ctx.hf_out_len]
                    have ht0_w : ctx.A.t0 w = ctx.A.faceStep^[k' % ctx.D.Ω.length] ctx.f_out := hk'.symm.trans hmod.symm
                    rw [← ht0_w] at hstep
                    have := congrArg ctx.A.t1 hstep
                    change ctx.A.t1 (ctx.A.t1 (ctx.A.t0 (ctx.A.t0 w))) = _ at this
                    rw [ctx.hAv.1.t1_t1, ctx.hAv.1.t0_t0] at this; exact this
                obtain ⟨ix, hix⟩ := hget_orb x hx
                obtain ⟨iy, hiy⟩ := hget_orb y hy
                have hlab_i : ∀ (i : Fin ctx.D.Ω.length) (w : Fin ctx.A.F),
                    (w = ctx.A.faceStep^[i.1] ctx.f_out ∨ w = ctx.A.t1 (ctx.A.faceStep^[i.1] ctx.f_out)) →
                    ctx.A.lab w = some ctx.D.Ω[i] := by
                  rintro i w (rfl | rfl)
                  · exact ctx.hf_out_lab i
                  · exact (ctx.hAv.2.1 _).1.trans (ctx.hf_out_lab i)
                have hEq := Option.some.inj ((hlab_i iy y hiy).symm.trans (hly.trans (hlab_i ix x hix)))
                have hij : iy = ix := Fin.ext ((List.Nodup.getElem_inj_iff ctx.hΩnd).mp hEq)
                subst hij
                rcases hix with rfl | rfl <;> rcases hiy with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact Or.inr (ctx.hAv.1.t1_t1 _).symm
                · exact Or.inl rfl
              rcases hlab_uniq (ctx.A.t2 x) hx2 (ctx.hAv.2.1 x).2 with h1 | h2
              · exact ctx.hAv.1.t2_ne x h1
              · -- `t2 x = t1 x`, so `x` is a pendant/isolated-side edge on `f_out`!
                -- Then `t0 (t2 x) = t0 (t1 x)`, so its two adjacent vertices along `f_out` are equal,
                -- contradicting `Ω.Nodup` and `4 ≤ Ω.length`!
                have h1' : ctx.A.lab (ctx.A.t0 x) = ctx.A.lab (ctx.A.t0 (ctx.A.t1 x)) := by
                  rw [← h2, ctx.hAv.1.t0_t2, (ctx.hAv.2.1 (ctx.A.t0 x)).2]
                -- Specifically, `x` is either `f_i` or `t1 f_i` for some `i`, and in both cases
                -- `lab (t0 x)` and `lab (t0 (t1 x))` are `Ω[(i+1)%L]` and `Ω[(i-1)%L]`, distinct since `L ≥ 4`!
                have hget : ∃ i : Fin ctx.D.Ω.length,
                    x = ctx.A.faceStep^[i.1] ctx.f_out ∨ x = ctx.A.t1 (ctx.A.faceStep^[i.1] ctx.f_out) := by
                  rcases ctx.hAv.1.sameFace_iff_orbits.mp hx with ⟨k, hk⟩ | ⟨k, hk⟩
                  · have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
                    rw [ctx.hf_out_len] at hmod
                    exact ⟨⟨k % ctx.D.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩, Or.inl (hk.symm.trans hmod.symm)⟩
                  · obtain ⟨k', hk'⟩ := ctx.hAv.1.sameFaceOrbit_t0_iff.mp ⟨k, hk⟩
                    have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k'
                    rw [ctx.hf_out_len] at hmod
                    let r := (k' % ctx.D.Ω.length + 1) % ctx.D.Ω.length
                    refine ⟨⟨r, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩, Or.inr ?_⟩
                    have hstep : ctx.A.faceStep (ctx.A.faceStep^[k' % ctx.D.Ω.length] ctx.f_out) = ctx.A.faceStep^[r] ctx.f_out := by
                      rw [← Function.iterate_succ_apply' ctx.A.faceStep, ← ctx.hf_out_len,
                        ← ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out, ctx.hf_out_len]
                    have ht0_x : ctx.A.t0 x = ctx.A.faceStep^[k' % ctx.D.Ω.length] ctx.f_out := hk'.symm.trans hmod.symm
                    rw [← ht0_x] at hstep
                    have := congrArg ctx.A.t1 hstep
                    change ctx.A.t1 (ctx.A.t1 (ctx.A.t0 (ctx.A.t0 x))) = _ at this
                    rw [ctx.hAv.1.t1_t1, ctx.hAv.1.t0_t0] at this; exact this
                obtain ⟨i, rfl | rfl⟩ := hget
                · have hΩ4 := ctx.hΩ4
                  have hi2 := i.2
                  have hprev : ctx.A.t0 (ctx.A.t1 (ctx.A.faceStep^[i.1] ctx.f_out)) =
                      ctx.A.faceStep^[(i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length] ctx.f_out := by
                    have hs : ctx.A.faceStep (ctx.A.faceStep^[(i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length] ctx.f_out) =
                        ctx.A.faceStep^[i.1] ctx.f_out := by
                      have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out ((i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length + 1)
                      rw [ctx.hf_out_len] at hmod
                      have hm : ((i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length + 1) % ctx.D.Ω.length = i.1 := by
                        rw [Nat.mod_add_mod, show i.1 + ctx.D.Ω.length - 1 + 1 = i.1 + ctx.D.Ω.length by wr_omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
                      rw [hm] at hmod
                      rw [← Function.iterate_succ_apply' ctx.A.faceStep]
                      exact hmod.symm
                    rw [← hs]; change ctx.A.t0 (ctx.A.t1 (ctx.A.t1 (ctx.A.t0 _))) = _
                    rw [ctx.hAv.1.t1_t1, ctx.hAv.1.t0_t0]
                  rw [hprev, ctx.hf_out_t0_lab i, ctx.hf_out_lab ⟨(i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length, Nat.mod_lt _ (by wr_omega)⟩] at h1'
                  have hidx := (List.Nodup.getElem_inj_iff ctx.hΩnd).mp (Option.some.inj h1')
                  dsimp only at hidx
                  by_cases h0 : i.1 = 0
                  · rw [h0] at hidx
                    have h1m : (0 + 1) % ctx.D.Ω.length = 1 := Nat.mod_eq_of_lt (by wr_omega)
                    have h2m : (0 + ctx.D.Ω.length - 1) % ctx.D.Ω.length = ctx.D.Ω.length - 1 := by
                      simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by wr_omega)
                    wr_omega
                  · by_cases hlt : i.1 + 1 < ctx.D.Ω.length
                    · have h1m : (i.1 + 1) % ctx.D.Ω.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
                      have h2m : (i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length = i.1 - 1 := by
                        rw [show i.1 + ctx.D.Ω.length - 1 = (i.1 - 1) + ctx.D.Ω.length by wr_omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
                      wr_omega
                    · have h1m : (i.1 + 1) % ctx.D.Ω.length = 0 := by rw [show i.1 + 1 = ctx.D.Ω.length by wr_omega, Nat.mod_self]
                      have h2m : (i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length = i.1 - 1 := by
                        rw [show i.1 + ctx.D.Ω.length - 1 = (i.1 - 1) + ctx.D.Ω.length by wr_omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
                      wr_omega
                · rw [ctx.hAv.1.t1_t1] at h1'
                  have hΩ4 := ctx.hΩ4
                  have hi2 := i.2
                  have hprev : ctx.A.t0 (ctx.A.t1 (ctx.A.faceStep^[i.1] ctx.f_out)) =
                      ctx.A.faceStep^[(i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length] ctx.f_out := by
                    have hs : ctx.A.faceStep (ctx.A.faceStep^[(i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length] ctx.f_out) =
                        ctx.A.faceStep^[i.1] ctx.f_out := by
                      have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out ((i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length + 1)
                      rw [ctx.hf_out_len] at hmod
                      have hm : ((i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length + 1) % ctx.D.Ω.length = i.1 := by
                        rw [Nat.mod_add_mod, show i.1 + ctx.D.Ω.length - 1 + 1 = i.1 + ctx.D.Ω.length by wr_omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
                      rw [hm] at hmod
                      rw [← Function.iterate_succ_apply' ctx.A.faceStep]
                      exact hmod.symm
                    rw [← hs]; change ctx.A.t0 (ctx.A.t1 (ctx.A.t1 (ctx.A.t0 _))) = _
                    rw [ctx.hAv.1.t1_t1, ctx.hAv.1.t0_t0]
                  rw [hprev, ctx.hf_out_t0_lab i, ctx.hf_out_lab ⟨(i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length, Nat.mod_lt _ (by wr_omega)⟩] at h1'
                  have hidx := (List.Nodup.getElem_inj_iff ctx.hΩnd).mp (Option.some.inj h1'.symm)
                  dsimp only at hidx
                  by_cases h0 : i.1 = 0
                  · rw [h0] at hidx
                    have h1m : (0 + 1) % ctx.D.Ω.length = 1 := Nat.mod_eq_of_lt (by wr_omega)
                    have h2m : (0 + ctx.D.Ω.length - 1) % ctx.D.Ω.length = ctx.D.Ω.length - 1 := by
                      simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by wr_omega)
                    wr_omega
                  · by_cases hlt : i.1 + 1 < ctx.D.Ω.length
                    · have h1m : (i.1 + 1) % ctx.D.Ω.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
                      have h2m : (i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length = i.1 - 1 := by
                        rw [show i.1 + ctx.D.Ω.length - 1 = (i.1 - 1) + ctx.D.Ω.length by wr_omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
                      wr_omega
                    · have h1m : (i.1 + 1) % ctx.D.Ω.length = 0 := by rw [show i.1 + 1 = ctx.D.Ω.length by wr_omega, Nat.mod_self]
                      have h2m : (i.1 + ctx.D.Ω.length - 1) % ctx.D.Ω.length = i.1 - 1 := by
                        rw [show i.1 + ctx.D.Ω.length - 1 = (i.1 - 1) + ctx.D.Ω.length by wr_omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
                      wr_omega
            exact hne_orbs e hsf hsf2
        · exact ⟨e, he1, he2, hsf⟩
      obtain ⟨e', he'1, he'2, he'no⟩ := hpick
      have ht0_no : ¬ ctx.A.SameFace ctx.f_out (ctx.A.t0 e') := fun h => he'no (h.trans (ctx.A.sameFace_t0 e').symm)
      have hconn_v := ctx.reachIn_sameVertex_mark_non_outer hv_mark hfv_lab he'2 hfv_no ht0_no
      exact ⟨e', he'1, he'no, .trans _ fv _ hfv_in (.trans _ (ctx.A.t0 e') _ hconn_v
        (.rel _ _ (Or.inl (Or.inl (ctx.hAv.1.t0_t0 e').symm))))⟩
  obtain ⟨fm, hfm_lab, hfm_no, hfm_in⟩ := hwalk_reach q hq (hC_reach c₀ hc₀)
  exact .trans _ fm _ hfm_in (ctx.reachIn_sameVertex_mark_non_outer hm_mark hfm_lab hlz hfm_no hzo)

/-! ## Section 3: `M_comp`, outer block `V_blk`, `C_D_math`, and `ReachIn` containment -/

private def ReachAvoiding (G : SimpleGraph ℕ) (v u w : ℕ) : Prop :=
  ∃ p : G.Walk u w, ∀ x ∈ p.support, x ≠ v

private theorem reachAvoiding_refl {G : SimpleGraph ℕ} {v u : ℕ} (huv : u ≠ v) :
    ReachAvoiding G v u u :=
  ⟨.nil, fun x hx => by simp at hx; exact hx ▸ huv⟩

private theorem reachAvoiding_trans {G : SimpleGraph ℕ} {v a b c : ℕ}
    (h1 : ReachAvoiding G v a b) (h2 : ReachAvoiding G v b c) :
    ReachAvoiding G v a c := by
  obtain ⟨p1, hp1⟩ := h1
  obtain ⟨p2, hp2⟩ := h2
  refine ⟨p1.append p2, fun x hx => ?_⟩
  rcases (SimpleGraph.Walk.mem_support_append_iff p1 p2).mp hx with h | h
  · exact hp1 x h
  · exact hp2 x h

private theorem cycle_reachAvoiding {G : SimpleGraph ℕ} {L : List ℕ}
    (hL4 : 4 ≤ L.length) (hLnd : L.Nodup)
    (hstep : ∀ i : Fin L.length, G.Adj L[i] (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by wr_omega))))
    {v a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hav : a ≠ v) (hbv : b ≠ v) :
    ∃ p : G.Walk a b, (∀ x ∈ p.support, x ∈ L) ∧ (∀ x ∈ p.support, x ≠ v) := by
  have hfwd : ∀ (s k : ℕ), ∃ p : G.Walk (L[s % L.length]'(Nat.mod_lt _ (by wr_omega)))
      (L[(s + k) % L.length]'(Nat.mod_lt _ (by wr_omega))),
      ∀ x ∈ p.support, ∃ t ≤ k, x = L[(s + t) % L.length]'(Nat.mod_lt _ (by wr_omega)) := by
    intro s k
    induction k with
    | zero =>
      refine ⟨.nil, fun x hx => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact ⟨0, le_rfl, hx⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      let idx : Fin L.length := ⟨(s + k) % L.length, Nat.mod_lt _ (by wr_omega)⟩
      have hadj : G.Adj (L[(s + k) % L.length]'(Nat.mod_lt _ (by wr_omega)))
          (L[(s + (k + 1)) % L.length]'(Nat.mod_lt _ (by wr_omega))) := by
        have h1 := hstep idx
        have hmod : ((s + k) % L.length + 1) % L.length = (s + (k + 1)) % L.length := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        simpa [idx, hmod] using h1
      refine ⟨p.append (.cons hadj .nil), fun x hx => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff p (.cons hadj .nil)).mp hx with h1 | h2
      · obtain ⟨t, ht, rfl⟩ := hp x h1; exact ⟨t, by wr_omega, rfl⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact ⟨k, by wr_omega, rfl⟩
        · exact ⟨k + 1, le_rfl, rfl⟩
  obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb
  let n := L.length
  let d1 := (ib + n - ia) % n
  let d2 := (ia + n - ib) % n
  have hd1_eq : (ia + d1) % n = ib := by
    dsimp only [d1]; rw [Nat.add_mod_mod, show ia + (ib + n - ia) = ib + n by wr_omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hib]
  have hd2_eq : (ib + d2) % n = ia := by
    dsimp only [d2]; rw [Nat.add_mod_mod, show ib + (ia + n - ib) = ia + n by wr_omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hia]
  obtain ⟨p1, hp1⟩ := hfwd ia d1
  obtain ⟨p2, hp2⟩ := hfwd ib d2
  let q1 : G.Walk (L[ia]'hia) (L[ib]'hib) :=
    p1.copy (by simp only [Nat.mod_eq_of_lt hia]) (by simp only [show (ia + d1) % L.length = ib from hd1_eq])
  let q2 : G.Walk (L[ib]'hib) (L[ia]'hia) :=
    p2.copy (by simp only [Nat.mod_eq_of_lt hib]) (by simp only [show (ib + d2) % L.length = ia from hd2_eq])
  by_cases hv1 : ∀ x ∈ q1.support, x ≠ v
  · refine ⟨q1, fun x hx => ?_, hv1⟩
    rw [SimpleGraph.Walk.support_copy] at hx
    obtain ⟨t, _, rfl⟩ := hp1 x hx; exact List.getElem_mem _
  · push Not at hv1
    obtain ⟨x0, hx0, rfl⟩ := hv1
    rw [SimpleGraph.Walk.support_copy] at hx0
    obtain ⟨t1, ht1, hx0_eq⟩ := hp1 _ hx0
    refine ⟨q2.reverse, fun x hx => ?_, fun x hx hxv => ?_⟩
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hx
      obtain ⟨t, _, rfl⟩ := hp2 x hx; exact List.getElem_mem _
    · subst hxv
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hx
      obtain ⟨t2, ht2, hx2_eq⟩ := hp2 _ hx
      have hidx_eq : (ia + t1) % n = (ib + t2) % n :=
        (List.Nodup.getElem_inj_iff hLnd).mp (hx0_eq.symm.trans hx2_eq)
      have ht1_pos : 0 < t1 := by
        by_contra h0
        have ht1_0 : t1 = 0 := by wr_omega
        rw [ht1_0, Nat.add_zero] at hx0_eq
        simp only [Nat.mod_eq_of_lt hia] at hx0_eq
        exact hav hx0_eq.symm
      have ht1_lt : t1 < d1 := by
        by_contra hge
        have ht1_d : t1 = d1 := by wr_omega
        rw [ht1_d] at hx0_eq
        have h1 : L[(ia + d1) % L.length]'(Nat.mod_lt _ (by wr_omega)) = L[ib]'hib := by
          simp only [show (ia + d1) % L.length = ib from hd1_eq]
        exact hbv (hx0_eq.trans h1).symm
      have ht2_pos : 0 < t2 := by
        by_contra h0
        have ht2_0 : t2 = 0 := by wr_omega
        rw [ht2_0, Nat.add_zero] at hx2_eq
        simp only [Nat.mod_eq_of_lt hib] at hx2_eq
        exact hbv hx2_eq.symm
      have ht2_lt : t2 < d2 := by
        by_contra hge
        have ht2_d : t2 = d2 := by wr_omega
        rw [ht2_d] at hx2_eq
        have h2 : L[(ib + d2) % L.length]'(Nat.mod_lt _ (by wr_omega)) = L[ia]'hia := by
          simp only [show (ib + d2) % L.length = ia from hd2_eq]
        exact hav (hx2_eq.trans h2).symm
      have hne_ab : ia ≠ ib := by intro h; subst h; simp [d1, n] at ht1_lt
      have hsum : d1 + d2 = n := by
        dsimp only [d1, d2]
        by_cases hlt : ia < ib
        · rw [show ib + n - ia = (ib - ia) + n by wr_omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by wr_omega : ib - ia < n),
            Nat.mod_eq_of_lt (by wr_omega : ia + n - ib < n)]; wr_omega
        · rw [Nat.mod_eq_of_lt (by wr_omega : ib + n - ia < n),
            show ia + n - ib = (ia - ib) + n by wr_omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by wr_omega : ia - ib < n)]; wr_omega
      have hmod_d : ((ia + t1) + n - ia) % n = t1 := by
        rw [show ia + t1 + n - ia = t1 + n by wr_omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by wr_omega : t1 < n)]
      have hmod2 : ((ib + t2) + n - ia) % n = (d1 + t2) % n := by
        have h1 : (ib + t2 + n - ia) % n = ((ib + n - ia) + t2) % n := by congr 1; wr_omega
        dsimp only [d1]
        rw [h1, Nat.mod_add_mod]
      have hcong : ((ia + t1) + n - ia) % n = ((ib + t2) + n - ia) % n := by
        have h1 : (ia + t1 + n - ia) % n = ((ia + t1) % n + (n - ia)) % n := by
          rw [show ia + t1 + n - ia = (ia + t1) + (n - ia) by wr_omega, Nat.mod_add_mod]
        have h2 : (ib + t2 + n - ia) % n = ((ib + t2) % n + (n - ia)) % n := by
          rw [show ib + t2 + n - ia = (ib + t2) + (n - ia) by wr_omega, Nat.mod_add_mod]
        rw [h1, h2, hidx_eq]
      rw [hmod_d, hmod2] at hcong
      have hd12 : d1 + t2 < n := by wr_omega
      rw [Nat.mod_eq_of_lt hd12] at hcong; wr_omega

/-- Simple graph on `ℕ` of `isCompEdge` edges in `R_cap.map`. -/
private def compGraph (ctx : Phase23Ctx) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ z : Fin ctx.A.F, ctx.D.isCompEdge ctx.R_cap z ∧
    ctx.A.lab z = some u ∧ ctx.A.lab (ctx.A.t0 z) = some v
  symm := ⟨fun _ _ ⟨hne, z, hz, hu, hv⟩ =>
    ⟨hne.symm, ctx.A.t0 z, (ctx.hcomp_se (ctx.A.sameEdge_t0 z)).mp hz, hv, by rw [ctx.hAv.1.t0_t0]; exact hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Outer 2-connected block vertex set `V_blk` of `compGraph` containing `Ω`. -/
private noncomputable def V_blk (ctx : Phase23Ctx) : Finset ℕ := by
  classical
  exact ctx.B_cap.filter fun u =>
    ∀ v : ℕ, u ≠ v → ∃ ω ∈ ctx.D.Ω, ω ≠ v ∧ ReachAvoiding ctx.compGraph v u ω

/-- Outer 2-connected block edge predicate `keep_blk` on `R_cap.map`. -/
private def keep_blk (ctx : Phase23Ctx) (z : Fin ctx.A.F) : Prop :=
  ctx.D.isCompEdge ctx.R_cap z ∧
    LiftInputData.flagLab ctx.R_cap z ∈ ctx.V_blk ∧
    LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z) ∈ ctx.V_blk

private theorem hΩ_sub_Vblk (ctx : Phase23Ctx) : ∀ ω ∈ ctx.D.Ω, ω ∈ ctx.V_blk := by
  classical
  intro ω hω
  exact Finset.mem_filter.mpr ⟨ctx.hBG.1.1 (List.mem_toFinset.mpr hω),
    fun v hωv => ⟨ω, hω, hωv, reachAvoiding_refl hωv⟩⟩

private theorem hcomp_Ω_step (ctx : Phase23Ctx) (i : Fin ctx.D.Ω.length) :
    ctx.compGraph.Adj ctx.D.Ω[i]
      (ctx.D.Ω[(i.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))) := by
  let xi := ctx.A.faceStep^[i.1] ctx.f_out
  have hce : ctx.D.isCompEdge ctx.R_cap xi := ctx.hcomp_outer xi (ctx.A.sameFace_faceStep_iterate ctx.f_out i.1)
  have hlab1 : ctx.A.lab xi = some ctx.D.Ω[i] := ctx.hf_out_lab i
  have hlab2 := ctx.hf_out_t0_lab i
  have hne : ctx.D.Ω[i] ≠ ctx.D.Ω[(i.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)) := by
    intro h
    exact ctx.hcomp_loopless hce (ctx.hAv.2.2 xi (ctx.A.t0 xi) _ hlab1 (h ▸ hlab2))
  exact ⟨hne, xi, hce, hlab1, hlab2⟩

private theorem hcompGraph_mem_B (ctx : Phase23Ctx) {u v : ℕ} (h : ctx.compGraph.Adj u v) :
    u ∈ ctx.B_cap ∧ v ∈ ctx.B_cap := by
  obtain ⟨_, z, _, hu, hv⟩ := h
  exact ⟨(ctx.hDCS.1 u).mp ⟨z, hu⟩, (ctx.hDCS.1 v).mp ⟨ctx.A.t0 z, hv⟩⟩

/-- Key 5-line cut-vertex lemma: if `v ∈ V_blk`, `u ∉ V_blk`, and `compGraph.Adj v u`, then any
vertex `x` reachable from `u` in `compGraph - {v}` satisfies `x ∉ V_blk`. -/
private theorem comp_off_blk_unique_cut (ctx : Phase23Ctx) {v u x : ℕ}
    (hv : v ∈ ctx.V_blk) (hu : u ∉ ctx.V_blk) (hvu : ctx.compGraph.Adj v u)
    (hreach : ReachAvoiding ctx.compGraph v u x) : x ∉ ctx.V_blk := by
  classical
  intro hx
  apply hu
  refine Finset.mem_filter.mpr ⟨(ctx.hcompGraph_mem_B hvu).2, fun w huw => ?_⟩
  by_cases hwv : w = v
  · subst w
    have hxv : x ≠ v := by
      obtain ⟨p, hp⟩ := hreach; exact hp x (SimpleGraph.Walk.end_mem_support p)
    obtain ⟨ω, hωΩ, hωv, hpx⟩ := (Finset.mem_filter.mp hx).2 v hxv
    exact ⟨ω, hωΩ, hωv, reachAvoiding_trans hreach hpx⟩
  · obtain ⟨ω, hωΩ, hωw, hpv⟩ := (Finset.mem_filter.mp hv).2 w (Ne.symm hwv)
    have huv_ra : ReachAvoiding ctx.compGraph w u v :=
      ⟨.cons hvu.symm .nil, fun t ht => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact huw
        · exact Ne.symm hwv⟩
    exact ⟨ω, hωΩ, hωw, reachAvoiding_trans huv_ra hpv⟩

private theorem hpath_in_Vblk (ctx : Phase23Ctx) {u ω : ℕ} (huB : u ∈ ctx.V_blk) (hωΩ : ω ∈ ctx.D.Ω)
    (p : ctx.compGraph.Walk u ω) (hp : p.IsPath) : ∀ x ∈ p.support, x ∈ ctx.V_blk := by
  classical
  intro x hx
  have hxB : x ∈ ctx.B_cap := by
    cases p with
    | nil => simp at hx; subst hx; exact (Finset.mem_filter.mp huB).1
    | cons hadj _ =>
      have hmem : ∀ {a b : ℕ} (q : ctx.compGraph.Walk a b), a ∈ ctx.B_cap → ∀ t ∈ q.support, t ∈ ctx.B_cap := by
        intro a b q
        induction q with
        | nil => intro ha t ht; simp at ht; exact ht ▸ ha
        | cons h12 _ ihq =>
          intro ha t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ha
          · exact ihq (ctx.hcompGraph_mem_B h12).2 t ht'
      exact hmem _ (Finset.mem_filter.mp huB).1 x hx
  refine Finset.mem_filter.mpr ⟨hxB, fun w hxw => ?_⟩
  let p1 := p.takeUntil x hx
  let p2 := p.dropUntil x hx
  by_cases hw2 : w ∈ p2.support
  · have hw1 : w ∉ p1.support := by
      intro hw1
      have hcat := p.take_spec hx
      have hnd := hp.support_nodup
      rw [← hcat, SimpleGraph.Walk.support_append] at hnd
      have htail : w ∈ p2.support.tail := by
        have hsupp : p2.support = x :: p2.support.tail := by cases p2 <;> rfl
        rw [hsupp, List.mem_cons] at hw2
        rcases hw2 with rfl | htl
        · exact (hxw rfl).elim
        · exact htl
      exact (List.nodup_append.mp hnd).2.2 w hw1 w htail rfl
    have huw : u ≠ w := fun h => hw1 (h ▸ SimpleGraph.Walk.start_mem_support p1)
    obtain ⟨ω', hω'Ω, hω'w, q, hqw⟩ := (Finset.mem_filter.mp huB).2 w huw
    refine ⟨ω', hω'Ω, hω'w, p1.reverse.append q, fun z hz => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff p1.reverse q).mp hz with h1 | h2
    · intro hzw; subst hzw; exact hw1 (by simpa using h1)
    · exact hqw z h2
  · exact ⟨ω, hωΩ, fun h => hw2 (h ▸ SimpleGraph.Walk.end_mem_support p2), p2,
      fun z hz hzw => hw2 (hzw ▸ hz)⟩

private theorem hkeep_blk_se (ctx : Phase23Ctx) {a b : Fin ctx.A.F} (h : ctx.A.SameEdge a b) :
    ctx.keep_blk a ↔ ctx.keep_blk b := by
  have hfl_t2 : ∀ x : Fin ctx.A.F, LiftInputData.flagLab ctx.R_cap (ctx.A.t2 x) = LiftInputData.flagLab ctx.R_cap x :=
    fun x => Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 x).2.trans (ctx.hlab_eq x)))
  have hstep : ∀ x y, ctx.A.eStep x y → (ctx.keep_blk x ↔ ctx.keep_blk y) := by
    intro x y hxy
    rcases hxy with rfl | rfl
    · unfold keep_blk; rw [ctx.hcomp_se (ctx.A.sameEdge_t0 x), ctx.hAv.1.t0_t0]; tauto
    · unfold keep_blk; rw [ctx.hcomp_se (ctx.A.sameEdge_t2 x), hfl_t2 x, ctx.hAv.1.t0_t2, hfl_t2 (ctx.A.t0 x)]
  have hgen := Map.sameEdge_iff_eqvGen.mp h
  clear h
  induction hgen with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  | rel _ _ hr => exact hstep _ _ hr

/-- Lift a `compGraph` walk whose support stays in `V_blk` to a `keep_blk`-edge walk in `ctx.A.toMap.graph`. -/
private theorem lift_blk_walk (ctx : Phase23Ctx) {a b : ℕ} (q : ctx.compGraph.Walk a b)
    (hq_blk : ∀ x ∈ q.support, x ∈ ctx.V_blk)
    {fa fb : Fin ctx.A.F} (hfa : ctx.A.lab fa = some a) (hfb : ctx.A.lab fb = some b) :
    ∃ w : ctx.A.toMap.graph.Walk (Quot.mk ctx.A.vStep fa) (Quot.mk ctx.A.vStep fb),
      (∀ x ∈ w.support, ∃ u ∈ q.support, ∀ z : Fin ctx.A.F, Quot.mk ctx.A.vStep z = x → ctx.A.lab z = some u) ∧
      ∀ u₁ u₂, s(u₁, u₂) ∈ w.edges → ∃ z : Fin ctx.A.F, ctx.keep_blk z ∧
        ((Quot.mk ctx.A.vStep z = u₁ ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = u₂) ∨
         (Quot.mk ctx.A.vStep z = u₂ ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = u₁)) := by
  induction q generalizing fa fb with
  | @nil a =>
    have hsv : ctx.A.SameVertex fa fb := ctx.hAv.2.2 fa fb a hfa hfb
    rw [hsv]
    refine ⟨.nil, fun x hx => ?_, fun _ _ h => by simp at h⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; subst hx
    exact ⟨a, by simp, fun z hz => (ctx.hAv.lab_eq_of_sameVertex hz).trans hfb⟩
  | @cons u v c huv rest ih =>
    obtain ⟨hne, z, hz_ce, hz1, hz2⟩ := huv
    have hz_blk : ctx.keep_blk z := by
      have hfl1 : LiftInputData.flagLab ctx.R_cap z = u := Option.some.inj ((ctx.hlab_eq z).symm.trans hz1)
      have hfl2 : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z) = v := Option.some.inj ((ctx.hlab_eq _).symm.trans hz2)
      exact ⟨hz_ce, hfl1 ▸ hq_blk u (List.mem_cons_self ..),
        hfl2 ▸ hq_blk v (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))⟩
    obtain ⟨w', hw'_s, hw'_e⟩ := ih (fun x hx => hq_blk x (List.mem_cons_of_mem _ hx)) hz2 hfb
    have hfa_z : Quot.mk ctx.A.vStep fa = Quot.mk ctx.A.vStep z := ctx.hAv.2.2 fa z u hfa hz1
    have hadj : ctx.A.toMap.graph.Adj (Quot.mk ctx.A.vStep z) (Quot.mk ctx.A.vStep (ctx.A.t0 z)) :=
      ⟨ctx.hcomp_loopless hz_ce, z, Or.inl ⟨rfl, rfl⟩⟩
    rw [hfa_z]
    refine ⟨.cons hadj w', fun x hx => ?_, fun u₁ u₂ hu => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨u, List.mem_cons_self .., fun t ht => (ctx.hAv.lab_eq_of_sameVertex ht).trans hz1⟩
      · obtain ⟨u', hu', hl'⟩ := hw'_s x hx'
        exact ⟨u', List.mem_cons_of_mem _ hu', hl'⟩
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hu
      rcases hu with heq | hu'
      · rw [Sym2.eq_iff] at heq
        exact ⟨z, hz_blk, heq.imp (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩)⟩
      · exact hw'_e u₁ u₂ hu'

/-- Every pair of vertices in `V_blk` is 2-connected in `compGraph` staying inside `V_blk`. -/
private theorem hVblk_two_conn (ctx : Phase23Ctx) {v a b : ℕ}
    (ha : a ∈ ctx.V_blk) (hb : b ∈ ctx.V_blk) (hav : a ≠ v) (hbv : b ≠ v) :
    ∃ q : ctx.compGraph.Walk a b, (∀ x ∈ q.support, x ∈ ctx.V_blk) ∧ (∀ x ∈ q.support, x ≠ v) := by
  classical
  obtain ⟨ωa, hωaΩ, hωav, pa, hpa⟩ := (Finset.mem_filter.mp ha).2 v hav
  obtain ⟨ωb, hωbΩ, hωbv, pb, hpb⟩ := (Finset.mem_filter.mp hb).2 v hbv
  obtain ⟨pΩ, hpΩ_in, hpΩ_v⟩ := cycle_reachAvoiding ctx.hΩ4 ctx.hΩnd ctx.hcomp_Ω_step hωaΩ hωbΩ hωav hωbv
  let pa' := pa.toPath
  let pb' := pb.toPath
  have hpa'_blk : ∀ x ∈ pa'.1.support, x ∈ ctx.V_blk :=
    ctx.hpath_in_Vblk ha hωaΩ pa'.1 pa'.2
  have hpb'_blk : ∀ x ∈ pb'.1.support, x ∈ ctx.V_blk :=
    ctx.hpath_in_Vblk hb hωbΩ pb'.1 pb'.2
  refine ⟨(pa'.1.append pΩ).append pb'.1.reverse, fun x hx => ?_, fun x hx => ?_⟩
  · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1 | h2
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1 with h1a | h1b
      · exact hpa'_blk x h1a
      · exact ctx.hΩ_sub_Vblk x (hpΩ_in x h1b)
    · exact hpb'_blk x (by simpa using h2)
  · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1 | h2
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1 with h1a | h1b
      · exact hpa x (SimpleGraph.Walk.support_toPath_subset_support pa h1a)
      · exact hpΩ_v x h1b
    · exact hpb x (SimpleGraph.Walk.support_toPath_subset_support pb (by simpa using h2))

/-- Applying `NodeMap.peel_block_face_sides` to `keep_blk` yields the separating cycle `C_D_math`. -/
private theorem build_CD_math (ctx : Phase23Ctx) :
    ∃ C_D : List (Fin ctx.A.F),
      ctx.A.toMap.IsCycle C_D ∧ 2 ≤ C_D.length ∧
      (∀ c ∈ C_D, ctx.keep_blk c) ∧
      (∀ c ∈ C_D, ctx.A.toMap.SameFaceSide C_D ctx.f_in c) ∧
      (∀ c ∈ C_D, ctx.A.toMap.SameFaceSide C_D ctx.f_out (ctx.A.t2 c)) ∧
      ¬ ctx.A.toMap.SameFaceSide C_D ctx.f_in ctx.f_out ∧
      (∀ z : Fin ctx.A.F, ctx.keep_blk z → ¬ ctx.A.toMap.OnCycle C_D z →
        ctx.A.toMap.SameFaceSide C_D ctx.f_out z) := by
  have hfout_blk : ∀ w : Fin ctx.A.F, ctx.A.SameFace ctx.f_out w → ctx.keep_blk w := fun w hw =>
    ⟨ctx.hcomp_outer w hw,
     ctx.hΩ_sub_Vblk _ (ctx.hf_out_lab_mem_Ω hw),
     ctx.hΩ_sub_Vblk _ (ctx.hf_out_lab_mem_Ω (hw.trans (ctx.A.sameFace_t0 w)))⟩
  have hfin_nk : ¬ ctx.keep_blk ctx.f_in := fun h => ctx.hf_in_not_comp h.1
  have h2conn : ∀ v a b : Fin ctx.A.F, ctx.keep_blk v → ctx.keep_blk a → ctx.keep_blk b →
      ¬ ctx.A.SameVertex a v → ¬ ctx.A.SameVertex b v →
      ∃ w : ctx.A.toMap.graph.Walk (Quot.mk ctx.A.vStep a) (Quot.mk ctx.A.vStep b),
        (∀ x ∈ w.support, x ≠ Quot.mk ctx.A.vStep v) ∧
        ∀ u₁ u₂, s(u₁, u₂) ∈ w.edges → ∃ z : Fin ctx.A.F, ctx.keep_blk z ∧
          ((Quot.mk ctx.A.vStep z = u₁ ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = u₂) ∨
           (Quot.mk ctx.A.vStep z = u₂ ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = u₁)) := by
    intro v a b hv ha hb hav hbv
    have hav' : LiftInputData.flagLab ctx.R_cap a ≠ LiftInputData.flagLab ctx.R_cap v := fun h =>
      hav (ctx.hAv.2.2 a v _ (ctx.hlab_eq a) (h ▸ ctx.hlab_eq v))
    have hbv' : LiftInputData.flagLab ctx.R_cap b ≠ LiftInputData.flagLab ctx.R_cap v := fun h =>
      hbv (ctx.hAv.2.2 b v _ (ctx.hlab_eq b) (h ▸ ctx.hlab_eq v))
    obtain ⟨q, hq_blk, hq_v⟩ := ctx.hVblk_two_conn ha.2.1 hb.2.1 hav' hbv'
    obtain ⟨w, hw_s, hw_e⟩ := ctx.lift_blk_walk q hq_blk (ctx.hlab_eq a) (ctx.hlab_eq b)
    refine ⟨w, fun x hx hxv => ?_, hw_e⟩
    obtain ⟨u, huq, hlu⟩ := hw_s x hx
    exact hq_v u huq (Option.some.inj ((hlu v hxv.symm).symm.trans (ctx.hlab_eq v)))
  have hconn : ∀ a b : Fin ctx.A.F, ctx.keep_blk a → ctx.keep_blk b →
      ∃ w : ctx.A.toMap.graph.Walk (Quot.mk ctx.A.vStep a) (Quot.mk ctx.A.vStep b),
        ∀ u₁ u₂, s(u₁, u₂) ∈ w.edges → ∃ z : Fin ctx.A.F, ctx.keep_blk z ∧
          ((Quot.mk ctx.A.vStep z = u₁ ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = u₂) ∨
           (Quot.mk ctx.A.vStep z = u₂ ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = u₁)) := by
    intro a b ha hb
    -- Pick a dummy vertex `v_dummy ∉ B_cap` (e.g. `D.nCap + 1`) to reuse `hVblk_two_conn`!
    have hna : LiftInputData.flagLab ctx.R_cap a ≠ ctx.D.nCap + 1 := by
      have h1 : LiftInputData.flagLab ctx.R_cap a < ctx.D.nCap := ctx.hR_rend.2.2.1 _ ⟨a, ctx.hlab_eq a⟩
      wr_omega
    have hnb : LiftInputData.flagLab ctx.R_cap b ≠ ctx.D.nCap + 1 := by
      have h1 : LiftInputData.flagLab ctx.R_cap b < ctx.D.nCap := ctx.hR_rend.2.2.1 _ ⟨b, ctx.hlab_eq b⟩
      wr_omega
    obtain ⟨q, hq_blk, _⟩ := ctx.hVblk_two_conn ha.2.1 hb.2.1 hna hnb
    obtain ⟨w, _, hw_e⟩ := ctx.lift_blk_walk q hq_blk (ctx.hlab_eq a) (ctx.hlab_eq b)
    exact ⟨w, hw_e⟩
  have h3verts : ∀ a b : Fin ctx.A.F, ctx.keep_blk a → ctx.keep_blk b →
      ∃ c : Fin ctx.A.F, ctx.keep_blk c ∧ ¬ ctx.A.SameVertex c a ∧ ¬ ctx.A.SameVertex c b := by
    intro a b _ _
    have hΩ4 := ctx.hΩ4
    have hfin : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
    have hex : ∃ (i : ℕ) (hi : i < 3), ctx.D.Ω[i]'(by wr_omega) ≠ LiftInputData.flagLab ctx.R_cap a ∧
        ctx.D.Ω[i]'(by wr_omega) ≠ LiftInputData.flagLab ctx.R_cap b := by
      by_contra hall; push Not at hall
      have hsub : (({0, 1, 2} : Finset ℕ).image fun i => ctx.D.Ω.getD i 0) ⊆
          {LiftInputData.flagLab ctx.R_cap a, LiftInputData.flagLab ctx.R_cap b} := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have hi3 : i < 3 := by simp at hi; wr_omega
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        by_cases h1 : ctx.D.Ω[i]'(by wr_omega) = LiftInputData.flagLab ctx.R_cap a
        · simp [h1]
        · simp [hall i hi3 h1]
      have hinj : ((({0, 1, 2} : Finset ℕ).image fun i => ctx.D.Ω.getD i 0)).card = 3 := by
        rw [Finset.card_image_of_injOn, hfin]
        intro i hi j hj hij
        have hi3 : i < 3 := by simp at hi; wr_omega
        have hj3 : j < 3 := by simp at hj; wr_omega
        dsimp only at hij
        rw [List.getD_eq_getElem _ _ (by wr_omega : i < ctx.D.Ω.length),
          List.getD_eq_getElem _ _ (by wr_omega : j < ctx.D.Ω.length)] at hij
        exact (List.Nodup.getElem_inj_iff ctx.hΩnd).mp hij
      have hle := Finset.card_le_card hsub
      have hle2 : ({LiftInputData.flagLab ctx.R_cap a, LiftInputData.flagLab ctx.R_cap b} : Finset ℕ).card ≤ 2 :=
        Finset.card_le_two
      wr_omega
    obtain ⟨i, hi3, hia, hib⟩ := hex
    let c := ctx.A.faceStep^[i] ctx.f_out
    have hc_lab : ctx.A.lab c = some (ctx.D.Ω[i]'(by wr_omega)) := ctx.hf_out_lab ⟨i, by wr_omega⟩
    refine ⟨c, hfout_blk c (ctx.A.sameFace_faceStep_iterate ctx.f_out i), ?_, ?_⟩
    · intro h; exact hia (Option.some.inj (hc_lab.symm.trans ((ctx.hAv.lab_eq_of_sameVertex h).trans (ctx.hlab_eq a))))
    · intro h; exact hib (Option.some.inj (hc_lab.symm.trans ((ctx.hAv.lab_eq_of_sameVertex h).trans (ctx.hlab_eq b))))
  obtain ⟨C_D, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    ctx.A.peel_block_face_sides ctx.hAv ctx.hAχ (fun _ _ h => ctx.hkeep_blk_se h)
      hfout_blk hfin_nk hconn (fun _ hz => ctx.hcomp_loopless hz.1) h3verts h2conn
  exact ⟨C_D, h1, h2, h3, h4, h5, h6, h7⟩

/-- Reversing a cycle `C` by `C.reverse.map A.t0` yields a simple cycle with the exact same
`OnCycle`, `SameFaceSide`, and `keep_blk` / side-separation properties. -/
private theorem isCycle_reverse_t0 (ctx : Phase23Ctx) {C : List (Fin ctx.A.F)}
    (hC : ctx.A.toMap.IsCycle C) :
    let C' := C.reverse.map ctx.A.t0
    ctx.A.toMap.IsCycle C' ∧
    C'.length = C.length ∧
    (∀ z, ctx.A.toMap.OnCycle C' z ↔ ctx.A.toMap.OnCycle C z) ∧
    (∀ a b, ctx.A.toMap.SameFaceSide C' a b ↔ ctx.A.toMap.SameFaceSide C a b) := by
  intro C'
  have hlen : C'.length = C.length := by simp [C']
  have hget : ∀ i : Fin C'.length, C'[i] = ctx.A.t0 (C[C.length - 1 - i.1]'(by wr_omega)) := by
    intro i; simp [C', List.getElem_reverse]
  have hon : ∀ z, ctx.A.toMap.OnCycle C' z ↔ ctx.A.toMap.OnCycle C z := by
    intro z; constructor
    · rintro ⟨c', hc', hse⟩
      simp only [C', List.mem_map, List.mem_reverse] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      exact ⟨c, hc, (ctx.A.sameEdge_t0 c).trans hse⟩
    · rintro ⟨c, hc, hse⟩
      exact ⟨ctx.A.t0 c, List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩,
        (ctx.A.sameEdge_t0 c).symm.trans hse⟩
  have hside : ∀ a b, ctx.A.toMap.SameFaceSide C' a b ↔ ctx.A.toMap.SameFaceSide C a b := by
    intro a b
    have hstep : ∀ x y, ctx.A.toMap.faceStepOff (ctx.A.toMap.OnCycle C') x y ↔
        ctx.A.toMap.faceStepOff (ctx.A.toMap.OnCycle C) x y :=
      fun x y => or_congr_right (and_congr_right fun _ => not_congr (hon x))
    exact ⟨fun h => h.mono fun _ _ hs => (hstep _ _).mp hs,
      fun h => h.mono fun _ _ hs => (hstep _ _).mpr hs⟩
  have hCpos : 0 < C.length := hC.1
  have hcyc : ctx.A.toMap.IsCycle C' := by
    refine ⟨by wr_omega, ?_, ?_, ?_⟩
    · intro i j hij hsv
      rw [hget i, hget j] at hsv
      let i' : Fin C.length := ⟨C.length - 1 - i.1, by wr_omega⟩
      let j' : Fin C.length := ⟨C.length - 1 - j.1, by wr_omega⟩
      have hnext_i : ctx.A.SameVertex (ctx.A.t0 C[i']) (C[(i'.1 + 1) % C.length]'(Nat.mod_lt _ hCpos)) := hC.2.2.2 i'
      have hnext_j : ctx.A.SameVertex (ctx.A.t0 C[j']) (C[(j'.1 + 1) % C.length]'(Nat.mod_lt _ hCpos)) := hC.2.2.2 j'
      have hne' : (⟨(i'.1 + 1) % C.length, Nat.mod_lt _ hCpos⟩ : Fin C.length) ≠
          ⟨(j'.1 + 1) % C.length, Nat.mod_lt _ hCpos⟩ := by
        intro hEq
        have hm : (i'.1 + 1) % C.length = (j'.1 + 1) % C.length := congrArg Fin.val hEq
        have hij_ne : i'.1 ≠ j'.1 := fun h => hij (Fin.ext (by dsimp only [i', j'] at h; wr_omega))
        by_cases h1 : i'.1 + 1 < C.length <;> by_cases h2 : j'.1 + 1 < C.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact hij_ne (by wr_omega)
        · rw [Nat.mod_eq_of_lt h1, show j'.1 + 1 = C.length by wr_omega, Nat.mod_self] at hm; wr_omega
        · rw [show i'.1 + 1 = C.length by wr_omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hm; wr_omega
        · wr_omega
      exact hC.2.1 _ _ hne' (hnext_i.symm.trans (hsv.trans hnext_j))
    · intro i j hij hse
      rw [hget i, hget j] at hse
      have hne' : (⟨C.length - 1 - i.1, by wr_omega⟩ : Fin C.length) ≠ ⟨C.length - 1 - j.1, by wr_omega⟩ :=
        fun h => hij (Fin.ext (by have := Fin.mk.inj h; wr_omega))
      exact hC.2.2.1 _ _ hne' ((ctx.A.sameEdge_t0 _).trans (hse.trans (ctx.A.sameEdge_t0 _).symm))
    · intro i
      rw [hget i, ctx.hAv.1.t0_t0]
      let nxt : Fin C'.length := ⟨(i.1 + 1) % C'.length, Nat.mod_lt _ (by wr_omega)⟩
      change ctx.A.SameVertex (C[C.length - 1 - i.1]'(by wr_omega)) C'[nxt]
      rw [hget nxt]
      let p : Fin C.length := ⟨C.length - 1 - nxt.1, by wr_omega⟩
      have hp_next : (p.1 + 1) % C.length = C.length - 1 - i.1 := by
        have hp1 : p.1 = C.length - 1 - (i.1 + 1) % C.length := by
          change C.length - 1 - (i.1 + 1) % C'.length = _
          exact congrArg (fun m => C.length - 1 - (i.1 + 1) % m) hlen
        rw [hp1]
        by_cases h1 : i.1 + 1 < C.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by wr_omega : C.length - 1 - (i.1 + 1) + 1 < C.length)]; wr_omega
        · rw [show i.1 + 1 = C.length by wr_omega, Nat.mod_self, show C.length - 1 - 0 + 1 = C.length by wr_omega,
            Nat.mod_self]; wr_omega
      have hstep := hC.2.2.2 p
      have hidx : (⟨(p.1 + 1) % C.length, Nat.mod_lt _ hCpos⟩ : Fin C.length) = ⟨C.length - 1 - i.1, by wr_omega⟩ :=
        Fin.ext hp_next
      rw [Fin.getElem_fin] at hstep
      have hstep' : ctx.A.SameVertex (ctx.A.t0 (C[p.1]'p.2)) (C[C.length - 1 - i.1]'(by wr_omega)) := by
        simpa [hp_next] using hstep
      exact hstep'.symm
  exact ⟨hcyc, hlen, hon, hside⟩

/-! ## Section 4: `M_comp` orbit excursions, `ReachIn` containment, rotation, and `algoCycle_correct` -/

/-- Helper: cyclic rotation of a simple cycle `C` by `k` preserves `IsCycle`, `OnCycle`, and
`SameFaceSide`. -/
private theorem isCycle_rotate (ctx : Phase23Ctx) {C : List (Fin ctx.A.F)}
    (hC : ctx.A.toMap.IsCycle C) (k : ℕ) :
    let C' := C.rotate k
    ctx.A.toMap.IsCycle C' ∧
    C'.length = C.length ∧
    (∀ z, ctx.A.toMap.OnCycle C' z ↔ ctx.A.toMap.OnCycle C z) ∧
    (∀ a b, ctx.A.toMap.SameFaceSide C' a b ↔ ctx.A.toMap.SameFaceSide C a b) := by
  intro C'
  have hCpos : 0 < C.length := hC.1
  have hlen : C'.length = C.length := List.length_rotate (l := C) (n := k)
  have hget : ∀ i : Fin C'.length, C'[i] = C[(i.1 + k) % C.length]'(Nat.mod_lt _ hCpos) := fun i => by
    simp only [C', Fin.getElem_fin, List.getElem_rotate]
  have hon : ∀ z, ctx.A.toMap.OnCycle C' z ↔ ctx.A.toMap.OnCycle C z := fun z => by
    constructor
    · rintro ⟨c, hc, hse⟩; exact ⟨c, List.mem_rotate.mp hc, hse⟩
    · rintro ⟨c, hc, hse⟩; exact ⟨c, List.mem_rotate.mpr hc, hse⟩
  have hside : ∀ a b, ctx.A.toMap.SameFaceSide C' a b ↔ ctx.A.toMap.SameFaceSide C a b := fun a b =>
    ⟨fun h => h.mono fun _ _ hs => hs.imp id fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ((hon _).mpr h3)⟩,
     fun h => h.mono fun _ _ hs => hs.imp id fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ((hon _).mp h3)⟩⟩
  have hidx_ne : ∀ i j : Fin C'.length, i ≠ j →
      (⟨(i.1 + k) % C.length, Nat.mod_lt _ hCpos⟩ : Fin C.length) ≠
      ⟨(j.1 + k) % C.length, Nat.mod_lt _ hCpos⟩ := by
    intro i j hij hEq
    have hm : (i.1 + k) % C.length = (j.1 + k) % C.length := congrArg Fin.val hEq
    have hdiv := Nat.div_add_mod k C.length
    have hmod_lt := Nat.mod_lt k hCpos
    have h1 : ((i.1 + k) % C.length + (C.length - k % C.length)) % C.length = i.1 := by
      rw [Nat.mod_add_mod, show i.1 + k + (C.length - k % C.length) = i.1 + C.length * (k / C.length) + C.length by wr_omega]
      rw [Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by wr_omega : i.1 < C.length)]
    have h2 : ((j.1 + k) % C.length + (C.length - k % C.length)) % C.length = j.1 := by
      rw [Nat.mod_add_mod, show j.1 + k + (C.length - k % C.length) = j.1 + C.length * (k / C.length) + C.length by wr_omega]
      rw [Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by wr_omega : j.1 < C.length)]
    exact hij (Fin.ext (by rw [← h1, ← h2, hm]))
  refine ⟨⟨by wr_omega, ?_, ?_, ?_⟩, hlen, hon, hside⟩
  · intro i j hij hsv
    rw [hget i, hget j] at hsv
    exact hC.2.1 _ _ (hidx_ne i j hij) hsv
  · intro i j hij hse
    rw [hget i, hget j] at hse
    exact hC.2.2.1 _ _ (hidx_ne i j hij) hse
  · intro i
    rw [hget i]
    let nxt : Fin C'.length := ⟨(i.1 + 1) % C'.length, Nat.mod_lt _ (by wr_omega)⟩
    change ctx.A.SameVertex (ctx.A.t0 _) C'[nxt]
    rw [hget nxt]
    have hnxt_val : nxt.1 = (i.1 + 1) % C.length :=
      congrArg (fun m => (i.1 + 1) % m) hlen
    have hm : ((i.1 + k) % C.length + 1) % C.length = (nxt.1 + k) % C.length := by
      rw [hnxt_val, Nat.mod_add_mod, Nat.mod_add_mod, show i.1 + k + 1 = i.1 + 1 + k by wr_omega]
    have hstep := hC.2.2.2 ⟨(i.1 + k) % C.length, Nat.mod_lt _ hCpos⟩
    simpa [hm] using hstep

set_option maxHeartbeats 800000 in
/-- Main Phase 2 & 3 theorem inside `Phase23Ctx`: peeling `R_cap.map` to `M_comp` via
`peelToConnectedSubgraph_rot_sf`, extracting the exact cycle `C_D` from any valid BFS 3 start
`(v₀, z_in)` via `rotToReachInLoop` + `stackLoopEraseAux`, and verifying all properties of
`AlgoCycleValid`. -/
private theorem extract_cycle_spec (ctx : Phase23Ctx)
    (keep : Fin ctx.A.F → Bool) (hkeep : ∀ z, keep z = true ↔ ctx.D.isCompEdge ctx.R_cap z)
    (inR : Fin ctx.A.F → Bool) (hinR : ∀ z, inR z = true ↔ ctx.D.ReachIn ctx.R_cap ctx.f_in z) :
    let t1C : Fin ctx.A.F → Fin ctx.A.F := fun z =>
      LiftInputData.t1CompLoop ctx.A.toMap keep ctx.A.F (ctx.A.t1 z)
    (∃ v₀ z_in, ctx.D.IsBfsStart ctx.R_cap ctx.f_in v₀ z_in) ∧
    (∀ v₀ z_in, ctx.D.IsBfsStart ctx.R_cap ctx.f_in v₀ z_in →
      let a := LiftInputData.rotToReachInLoop ctx.A.toMap t1C inR ctx.A.F z_in
      let res := LiftInputData.stackLoopEraseAux ctx.A.F (fun z => t1C (ctx.A.t0 z))
        (LiftInputData.flagLab ctx.R_cap) v₀ ctx.A.F a []
      ctx.D.AlgoCycleValid ctx.R_cap ctx.f_in (res.map Prod.fst) (res.map Prod.snd)) := by
  classical
  intro t1C
  -- Step 1: Build `M_comp` via `NodeMap.peelToConnectedSubgraph_rot_sf`.
  have hkeep_ne : ∃ z, ctx.D.isCompEdge ctx.R_cap z := ⟨ctx.f_out, ctx.hcomp_outer ctx.f_out (ctx.A.sameFace_refl _)⟩
  obtain ⟨M_comp, e_c, hMcv, hMcχ, hlab_c, ht0_c, ht2_c, hsv_c, hse_c, hface_c, hrot_c, hsf_c⟩ :=
    ctx.A.peelToConnectedSubgraph_rot_sf ctx.hAv ctx.hAχ (fun _ _ h => ctx.hcomp_se h) hkeep_ne ctx.hcomp_conn
  have ht0_symm : ∀ w : Fin M_comp.F, (e_c.symm (M_comp.t0 w)).1 = ctx.A.t0 (e_c.symm w).1 := fun w => by
    simpa using ht0_c (e_c.symm w)
  have ht2_symm : ∀ w : Fin M_comp.F, (e_c.symm (M_comp.t2 w)).1 = ctx.A.t2 (e_c.symm w).1 := fun w => by
    simpa using ht2_c (e_c.symm w)
  -- Prove `t1C z = (e_c.symm (M_comp.t1 (e_c ⟨z, hz⟩))).1` for all `isCompEdge` flags `z`.
  have hrot_step : ∀ (z : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w}),
      ∃ k < ctx.A.F,
        (∀ i < k, ¬ ctx.D.isCompEdge ctx.R_cap ((ctx.A.t1 ∘ ctx.A.t2)^[i] (ctx.A.t1 z.1))) ∧
        ctx.D.isCompEdge ctx.R_cap ((ctx.A.t1 ∘ ctx.A.t2)^[k] (ctx.A.t1 z.1)) ∧
        (e_c.symm (M_comp.t1 (e_c z))).1 = (ctx.A.t1 ∘ ctx.A.t2)^[k] (ctx.A.t1 z.1) := by
    intro z
    have hbij : Function.Bijective (ctx.A.t1 ∘ ctx.A.t2) :=
      ctx.hAv.1.t1_involutive.bijective.comp ctx.hAv.1.t2_involutive.bijective
    let perm : Equiv.Perm (Fin ctx.A.F) := Equiv.ofBijective (ctx.A.t1 ∘ ctx.A.t2) hbij
    have hex_k : ∃ k : ℕ, ctx.D.isCompEdge ctx.R_cap ((ctx.A.t1 ∘ ctx.A.t2)^[k] (ctx.A.t1 z.1)) := by
      have hpos : 0 < orderOf perm := orderOf_pos perm
      refine ⟨orderOf perm - 1, ?_⟩
      have hiter : perm^[orderOf perm] (ctx.A.t2 z.1) = ctx.A.t2 z.1 := by
        rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
      have hstep1 : perm (ctx.A.t2 z.1) = ctx.A.t1 z.1 := by
        change ctx.A.t1 (ctx.A.t2 (ctx.A.t2 z.1)) = ctx.A.t1 z.1; rw [ctx.hAv.1.t2_t2]
      have heq : (ctx.A.t1 ∘ ctx.A.t2)^[orderOf perm - 1] (ctx.A.t1 z.1) = ctx.A.t2 z.1 := by
        change perm^[orderOf perm - 1] (ctx.A.t1 z.1) = ctx.A.t2 z.1
        rw [← hstep1, ← Function.iterate_succ_apply, show (orderOf perm - 1).succ = orderOf perm by wr_omega]
        exact hiter
      rw [heq]; exact (ctx.hcomp_se (ctx.A.sameEdge_t2 z.1)).mp z.2
    let k := Nat.find hex_k
    have hk_ce : ctx.D.isCompEdge ctx.R_cap ((ctx.A.t1 ∘ ctx.A.t2)^[k] (ctx.A.t1 z.1)) := Nat.find_spec hex_k
    have hk_min : ∀ i < k, ¬ ctx.D.isCompEdge ctx.R_cap ((ctx.A.t1 ∘ ctx.A.t2)^[i] (ctx.A.t1 z.1)) :=
      fun i hi => Nat.find_min hex_k hi
    have hk_lt : k < ctx.A.F := by
      -- All `i ∈ [0, k]` have distinct `perm^[i] (ctx.A.t1 z.1)` (by minimality of `k` vs periodicity)!
      let L := Function.minimalPeriod perm (ctx.A.t1 z.1)
      have hL_le : L ≤ ctx.A.F := by
        have hper : Function.IsPeriodicPt perm (orderOf perm) (ctx.A.t1 z.1) := by
          show perm^[orderOf perm] (ctx.A.t1 z.1) = ctx.A.t1 z.1
          rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
        have hLpos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf perm, orderOf_pos perm, hper⟩
        have hinj : Function.Injective (fun i : Fin L => perm^[i.1] (ctx.A.t1 z.1)) := by
          intro a b hab
          wlog hlt : a.1 < b.1 generalizing a b
          · by_cases heq : a = b; · exact heq
            exact (this hab.symm (by wr_omega)).symm
          exfalso
          have hiter_eq : perm^[b.1 - a.1] (ctx.A.t1 z.1) = ctx.A.t1 z.1 := by
            apply perm.injective.iterate a.1
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by wr_omega)]
            exact hab.symm
          have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hiter_eq
          have hle := Nat.le_of_dvd (by wr_omega : 0 < b.1 - a.1) hdvd
          have := b.2; wr_omega
        have hcard := Fintype.card_le_of_injective _ hinj
        simpa using hcard
      have hk_lt_L : k < L := by
        by_contra hge
        have hLpos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts
          ⟨orderOf perm, orderOf_pos perm, by
            show perm^[orderOf perm] (ctx.A.t1 z.1) = ctx.A.t1 z.1
            rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
        have hmod : perm^[k] (ctx.A.t1 z.1) = perm^[k % L] (ctx.A.t1 z.1) := by
          have hmul : ∀ q, perm^[L * q] (ctx.A.t1 z.1) = ctx.A.t1 z.1 := by
            intro q; induction q with
            | zero => rfl
            | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq]; exact Function.iterate_minimalPeriod
          conv_lhs => rw [← Nat.div_add_mod k L, add_comm]
          rw [Function.iterate_add_apply, hmul]
        have hlt_k : k % L < k := lt_of_lt_of_le (Nat.mod_lt k hLpos) (by wr_omega)
        exact hk_min (k % L) hlt_k (by change ctx.D.isCompEdge ctx.R_cap (perm^[k % L] (ctx.A.t1 z.1)); rw [← hmod]; exact hk_ce)
      wr_omega
    exact ⟨k, hk_lt, hk_min, hk_ce, hrot_c z k hk_min hk_ce⟩
  have ht1C_eq : ∀ z : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w},
      t1C z.1 = (e_c.symm (M_comp.t1 (e_c z))).1 := by
    intro z
    obtain ⟨k, hk_lt, hk_min, hk_ce, hrot_eq⟩ := hrot_step z
    rw [hrot_eq]
    exact t1CompLoop_eq ctx.A.toMap keep k ctx.A.F (ctx.A.t1 z.1) hk_lt
      (fun i hi => Bool.eq_false_iff.mpr (fun ht => hk_min i hi ((hkeep _).mp ht)))
      ((hkeep _).mpr hk_ce)
  have hnextC_eq : ∀ z : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w},
      t1C (ctx.A.t0 z.1) = (e_c.symm (M_comp.faceStep (e_c z))).1 := by
    intro z
    let z0 : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w} :=
      ⟨ctx.A.t0 z.1, (ctx.hcomp_se (ctx.A.sameEdge_t0 z.1)).mp z.2⟩
    have ht0_e : M_comp.t0 (e_c z) = e_c z0 := by
      apply e_c.symm.injective; apply Subtype.ext; rw [ht0_c, Equiv.symm_apply_apply]
    change t1C z0.1 = (e_c.symm (M_comp.t1 (M_comp.t0 (e_c z)))).1
    rw [ht0_e, ht1C_eq z0]
  -- Helper: `M_comp.t1` preserves `EqvGen (faceStepOff isCompEdge)` (and hence `SameFaceSide` for any `keep_blk` cycle).
  have hrot_faceStepOff : ∀ z : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w},
      Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap))
        z.1 (e_c.symm (M_comp.t1 (e_c z))).1 := by
    intro z
    obtain ⟨k, _, hk_min, _, hrot_eq⟩ := hrot_step z
    rw [hrot_eq]
    have hind : ∀ m ≤ k, Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap))
        z.1 ((ctx.A.t1 ∘ ctx.A.t2)^[m] (ctx.A.t1 z.1)) := by
      intro m; induction m with
      | zero => intro _; exact .rel _ _ (Or.inl (Or.inr rfl))
      | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply']
        exact .trans _ _ _ (ih (by wr_omega))
          (.trans _ _ _ (.rel _ _ (Or.inr ⟨rfl, hk_min m (by wr_omega)⟩)) (.rel _ _ (Or.inl (Or.inr rfl))))
    exact hind k le_rfl
  have hfaceStep_faceStepOff : ∀ z : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w},
      Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap))
        z.1 (e_c.symm (M_comp.faceStep (e_c z))).1 := by
    intro z
    let z0 : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w} :=
      ⟨ctx.A.t0 z.1, (ctx.hcomp_se (ctx.A.sameEdge_t0 z.1)).mp z.2⟩
    have ht0_e : M_comp.t0 (e_c z) = e_c z0 := by
      apply e_c.symm.injective; apply Subtype.ext; rw [ht0_c, Equiv.symm_apply_apply]
    change Relation.EqvGen _ z.1 (e_c.symm (M_comp.t1 (M_comp.t0 (e_c z)))).1
    rw [ht0_e]
    exact .trans _ z0.1 _ (.rel _ _ (Or.inl (Or.inl rfl))) (hrot_faceStepOff z0)
  -- Step 2: Obtain `C_D_math` from `build_CD_math`.
  obtain ⟨C_D_math, hCDm_cyc, hCDm_len, hCDm_blk, hCDm_in, hCDm_out, hCDm_sep, hCDm_blk_out⟩ :=
    ctx.build_CD_math
  -- Step 3: Unified orbit-excursion lemma for ANY cycle `C_S` with the same block-face properties!
  have horbit_excursions : ∀ (C_S : List (Fin ctx.A.F)),
      ctx.A.toMap.IsCycle C_S → (hCS_len : 2 ≤ C_S.length) →
      (hCS_blk : ∀ c ∈ C_S, ctx.keep_blk c) →
      (∀ c ∈ C_S, ctx.A.toMap.SameFaceSide C_S ctx.f_in c) →
      (∀ c ∈ C_S, ctx.A.toMap.SameFaceSide C_S ctx.f_out (ctx.A.t2 c)) →
      ¬ ctx.A.toMap.SameFaceSide C_S ctx.f_in ctx.f_out →
      (∀ z : Fin ctx.A.F, ctx.keep_blk z → ¬ ctx.A.toMap.OnCycle C_S z →
        ctx.A.toMap.SameFaceSide C_S ctx.f_out z) →
      ∀ (i : Fin C_S.length),
        let j : Fin C_S.length := ⟨(i.1 + 1) % C_S.length, Nat.mod_lt _ (by wr_omega)⟩
        let ci : Fin M_comp.F := e_c ⟨C_S[i], (hCS_blk _ (List.getElem_mem i.2)).1⟩
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ M_comp.faceLength ci ∧
          M_comp.faceStep^[d] ci = e_c ⟨C_S[j], (hCS_blk _ (List.getElem_mem j.2)).1⟩ ∧
          (∀ m, 1 ≤ m → m < d →
            let w := (e_c.symm (M_comp.faceStep^[m] ci)).1
            ¬ ctx.keep_blk w ∧
            (LiftInputData.flagLab ctx.R_cap w = LiftInputData.flagLab ctx.R_cap C_S[j] ∨
             LiftInputData.flagLab ctx.R_cap w ∉ ctx.V_blk)) := by
    intro C_S hCS_cyc hCS_len hCS_blk hCS_in hCS_out hCS_sep hCS_blk_out i
    let j : Fin C_S.length := ⟨(i.1 + 1) % C_S.length, Nat.mod_lt _ (by wr_omega)⟩
    let ci : Fin M_comp.F := e_c ⟨C_S[i], (hCS_blk _ (List.getElem_mem i.2)).1⟩
    let cj : Fin M_comp.F := e_c ⟨C_S[j], (hCS_blk _ (List.getElem_mem j.2)).1⟩
    let v : ℕ := LiftInputData.flagLab ctx.R_cap C_S[j]
    have hv_blk : v ∈ ctx.V_blk := (hCS_blk _ (List.getElem_mem j.2)).2.1
    have hcomp_to_side : ∀ a b, Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) a b →
        ctx.A.toMap.SameFaceSide C_S a b := fun _ _ h =>
      h.mono fun _ _ hs => hs.imp id fun ⟨h1, h2⟩ =>
        ⟨h1, fun hon => h2 (let ⟨c, hc, hse⟩ := hon; (ctx.hcomp_se hse).mp (hCS_blk c hc).1)⟩
    have hiter_in : ∀ m, ctx.A.toMap.SameFaceSide C_S ctx.f_in (e_c.symm (M_comp.faceStep^[m] ci)).1 := by
      intro m; induction m with
      | zero =>
        simp only [Function.iterate_zero_apply, ci, Equiv.symm_apply_apply]
        exact hCS_in _ (List.getElem_mem i.2)
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        have hstep := hcomp_to_side _ _ (hfaceStep_faceStepOff (e_c.symm (M_comp.faceStep^[m] ci)))
        simp only [Equiv.apply_symm_apply] at hstep
        exact .trans _ _ _ ihm hstep
    -- Only two `keep_blk` flags at `v` lie on the `f_in`-side: `C_S[j]` and `ctx.A.t0 C_S[i]`.
    have honly_two : ∀ y : Fin ctx.A.F, ctx.keep_blk y → LiftInputData.flagLab ctx.R_cap y = v →
        ctx.A.toMap.SameFaceSide C_S ctx.f_in y → y = C_S[j] ∨ y = ctx.A.t0 C_S[i] := by
      intro y hy_blk hy_v hy_in
      have hy_on : ctx.A.toMap.OnCycle C_S y := by
        by_contra hnot
        exact hCS_sep (.trans _ y _ hy_in (hCS_blk_out y hy_blk hnot).symm)
      obtain ⟨c, hc, hse_cy⟩ := hy_on
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
      have hsv_yv : ctx.A.SameVertex y C_S[j] :=
        ctx.hAv.2.2 y C_S[j] v (by rw [ctx.hlab_eq y, hy_v]) (ctx.hlab_eq C_S[j])
      rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse_cy with rfl | rfl | rfl | rfl
      · have hrj : (⟨r, hr⟩ : Fin C_S.length) = j := by
          by_contra hne; exact hCS_cyc.2.1 ⟨r, hr⟩ j hne hsv_yv
        left; rw [← hrj]; rfl
      · let r1 : Fin C_S.length := ⟨(r + 1) % C_S.length, Nat.mod_lt _ (by wr_omega)⟩
        have hr1j : r1 = j := by
          by_contra hne; exact hCS_cyc.2.1 r1 j hne ((hCS_cyc.2.2.2 ⟨r, hr⟩).symm.trans hsv_yv)
        have hri : (⟨r, hr⟩ : Fin C_S.length) = i := by
          have hm : (r + 1) % C_S.length = (i.1 + 1) % C_S.length := congrArg Fin.val hr1j
          apply Fin.ext; dsimp only
          by_cases h1 : r + 1 < C_S.length <;> by_cases h2 : i.1 + 1 < C_S.length
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; wr_omega
          · rw [Nat.mod_eq_of_lt h1, show i.1 + 1 = C_S.length by wr_omega, Nat.mod_self] at hm; wr_omega
          · rw [show r + 1 = C_S.length by wr_omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hm; wr_omega
          · wr_omega
        right; rw [← hri]; rfl
      · exfalso; exact hCS_sep (.trans _ _ _ hy_in (hCS_out _ (List.getElem_mem hr)).symm)
      · exfalso
        have hout' : ctx.A.toMap.SameFaceSide C_S ctx.f_out (ctx.A.t0 (ctx.A.t2 (C_S[r]'hr))) :=
          .trans _ (ctx.A.t2 (C_S[r]'hr)) _ (hCS_out _ (List.getElem_mem hr)) (.rel _ _ (Or.inl (Or.inl rfl)))
        exact hCS_sep (.trans _ _ _ hy_in hout'.symm)
    -- Let `d` be the minimal `k ≥ 1` where `M_comp.faceStep^[k] ci` is `keep_blk`.
    have hex_d : ∃ k : ℕ, ctx.keep_blk (e_c.symm (M_comp.faceStep^[k + 1] ci)).1 := by
      have hpos : 0 < M_comp.faceLength ci := hMcv.1.faceLength_pos ci
      refine ⟨M_comp.faceLength ci - 1, ?_⟩
      rw [show M_comp.faceLength ci - 1 + 1 = M_comp.faceLength ci by wr_omega,
        M_comp.faceStep_iterate_faceLength ci]
      simpa [ci] using hCS_blk _ (List.getElem_mem i.2)
    let k0 := Nat.find hex_d
    let d := k0 + 1
    have hd_blk : ctx.keep_blk (e_c.symm (M_comp.faceStep^[d] ci)).1 := Nat.find_spec hex_d
    have hd_min : ∀ m, 1 ≤ m → m < d → ¬ ctx.keep_blk (e_c.symm (M_comp.faceStep^[m] ci)).1 := by
      intro m hm1 hmd
      have := Nat.find_min hex_d (show m - 1 < k0 by wr_omega)
      rwa [show m - 1 + 1 = m by wr_omega] at this
    have hd_le : d ≤ M_comp.faceLength ci := by
      have hpos : 0 < M_comp.faceLength ci := hMcv.1.faceLength_pos ci
      have hle : k0 ≤ M_comp.faceLength ci - 1 := Nat.find_min' hex_d (by
        rw [show M_comp.faceLength ci - 1 + 1 = M_comp.faceLength ci by wr_omega,
          M_comp.faceStep_iterate_faceLength ci]
        simpa [ci] using hCS_blk _ (List.getElem_mem i.2))
      wr_omega
    -- Step 1 flag `w₁ = faceStep ci` has tail label `v`!
    have hw1_tail : LiftInputData.flagLab ctx.R_cap (e_c.symm (M_comp.faceStep ci)).1 = v := by
      have h1 : M_comp.lab (M_comp.faceStep ci) = M_comp.lab (M_comp.t0 ci) := (hMcv.2.1 (M_comp.t0 ci)).1
      rw [← Equiv.apply_symm_apply e_c (M_comp.faceStep ci), hlab_c,
        ← Equiv.apply_symm_apply e_c (M_comp.t0 ci), hlab_c, ht0_c] at h1
      have h2 : ctx.A.lab (ctx.A.t0 C_S[i]) = some v :=
        (ctx.hAv.lab_eq_of_sameVertex (hCS_cyc.2.2.2 i)).trans (ctx.hlab_eq C_S[j])
      exact Option.some.inj ((ctx.hlab_eq _).symm.trans (h1.trans h2))
    -- Track vertices for `1 ≤ m < d`: either `v` or reachable in `compGraph - {v}` from `u₁ := flagLab (t0 w₁) ∉ V_blk`!
    have hstep_tail : ∀ m, LiftInputData.flagLab ctx.R_cap (e_c.symm (M_comp.faceStep^[m + 1] ci)).1 =
        LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (e_c.symm (M_comp.faceStep^[m] ci)).1) := by
      intro m
      rw [Function.iterate_succ_apply']
      have h1 : M_comp.lab (M_comp.faceStep (M_comp.faceStep^[m] ci)) =
          M_comp.lab (M_comp.t0 (M_comp.faceStep^[m] ci)) := (hMcv.2.1 _).1
      rw [← Equiv.apply_symm_apply e_c (M_comp.faceStep _), hlab_c,
        ← Equiv.apply_symm_apply e_c (M_comp.t0 _), hlab_c, ht0_symm] at h1
      exact Option.some.inj ((ctx.hlab_eq _).symm.trans (h1.trans (ctx.hlab_eq _)))
    -- Track vertices for `1 ≤ m < d`: either `v` or in a hanging lobe attached at `v`.
    let InLobeAt : ℕ → Prop := fun x =>
      x = v ∨ (x ∉ ctx.V_blk ∧ ∃ u', u' ∉ ctx.V_blk ∧ ctx.compGraph.Adj v u' ∧
        ReachAvoiding ctx.compGraph v u' x)
    have hexcursion : ∀ m, 1 ≤ m → m < d →
        let w := (e_c.symm (M_comp.faceStep^[m] ci)).1
        InLobeAt (LiftInputData.flagLab ctx.R_cap w) ∧
        InLobeAt (LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w)) := by
      intro m hm1 hmd
      induction m with
      | zero => wr_omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          wr_set w1 := (e_c.symm (M_comp.faceStep ci)).1
          have hw1_nk : ¬ ctx.keep_blk w1 := hd_min 1 le_rfl hmd
          have hw1_ce : ctx.D.isCompEdge ctx.R_cap w1 := (e_c.symm _).2
          have hhead_not : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w1) ∉ ctx.V_blk :=
            fun h => hw1_nk ⟨hw1_ce, hw1_tail ▸ hv_blk, h⟩
          have hhead_ne_v : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w1) ≠ v :=
            fun h => hhead_not (h ▸ hv_blk)
          have hadj1 : ctx.compGraph.Adj v (LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w1)) :=
            ⟨hhead_ne_v.symm, w1, hw1_ce, hw1_tail ▸ ctx.hlab_eq w1, ctx.hlab_eq (ctx.A.t0 w1)⟩
          exact ⟨Or.inl hw1_tail, Or.inr ⟨hhead_not, _, hhead_not, hadj1, reachAvoiding_refl hhead_ne_v⟩⟩
        · have hprev := ih (by wr_omega) (by wr_omega)
          wr_set w := (e_c.symm (M_comp.faceStep^[m + 1] ci)).1
          have htail_eq : LiftInputData.flagLab ctx.R_cap w =
              LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (e_c.symm (M_comp.faceStep^[m] ci)).1) := hstep_tail m
          have htail_lobe : InLobeAt (LiftInputData.flagLab ctx.R_cap w) := htail_eq ▸ hprev.2
          refine ⟨htail_lobe, ?_⟩
          have hw_ce : ctx.D.isCompEdge ctx.R_cap w := (e_c.symm _).2
          have hw_nk : ¬ ctx.keep_blk w := hd_min (m + 1) (by wr_omega) hmd
          by_cases hhv : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) = v
          · exact Or.inl hhv
          · have hth_ne : LiftInputData.flagLab ctx.R_cap w ≠ LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) := by
              intro heq
              exact ctx.hcomp_loopless hw_ce
                (ctx.hAv.2.2 w (ctx.A.t0 w) _ (ctx.hlab_eq w) (heq ▸ ctx.hlab_eq (ctx.A.t0 w)))
            have hadj : ctx.compGraph.Adj (LiftInputData.flagLab ctx.R_cap w)
                (LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w)) :=
              ⟨hth_ne, w, hw_ce, ctx.hlab_eq w, ctx.hlab_eq (ctx.A.t0 w)⟩
            rcases htail_lobe with htv | ⟨ht_not, u', hu'_not, hvu', hra⟩
            · have hhead_not : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) ∉ ctx.V_blk :=
                fun h => hw_nk ⟨hw_ce, htv ▸ hv_blk, h⟩
              exact Or.inr ⟨hhead_not, _, hhead_not, htv ▸ hadj, reachAvoiding_refl hhv⟩
            · have htv_ne : LiftInputData.flagLab ctx.R_cap w ≠ v := fun h => ht_not (h ▸ hv_blk)
              have hra' : ReachAvoiding ctx.compGraph v u' (LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w)) :=
                reachAvoiding_trans hra ⟨.cons hadj .nil, fun x hx => by
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · exact htv_ne
                  · exact hhv⟩
              have hhead_not : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) ∉ ctx.V_blk :=
                ctx.comp_off_blk_unique_cut hv_blk hu'_not hvu' hra'
              exact Or.inr ⟨hhead_not, u', hu'_not, hvu', hra'⟩
    -- At step `d`, `y = (e_c.symm (M_comp.faceStep^[d] ci)).1` is `keep_blk`, so `flagLab y = v`.
    wr_set y := (e_c.symm (M_comp.faceStep^[d] ci)).1
    have hy_v : LiftInputData.flagLab ctx.R_cap y = v := by
      by_cases hd1 : d = 1
      · dsimp only [y]; rw [hd1, Function.iterate_one]; exact hw1_tail
      · have hprev := (hexcursion (d - 1) (by wr_omega) (by wr_omega)).2
        have hyeq : LiftInputData.flagLab ctx.R_cap y =
            LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (e_c.symm (M_comp.faceStep^[d - 1] ci)).1) := by
          dsimp only [y]
          have := hstep_tail (d - 1)
          rwa [show d - 1 + 1 = d by wr_omega] at this
        rcases hyeq ▸ hprev with h | ⟨hnot, _⟩
        · exact h
        · exact (hnot hd_blk.2.1).elim
    have hy_cj : M_comp.faceStep^[d] ci = cj := by
      rcases honly_two y hd_blk hy_v (hiter_in d) with h1 | h2
      · apply e_c.symm.injective; apply Subtype.ext
        exact h1.trans (congrArg Subtype.val (Equiv.symm_apply_apply e_c ⟨C_S[j], (hCS_blk _ (List.getElem_mem j.2)).1⟩).symm)
      · exfalso
        have ht0_eq : M_comp.faceStep^[d] ci = M_comp.t0 ci := by
          apply e_c.symm.injective; apply Subtype.ext
          rw [ht0_symm]
          exact h2.trans (congrArg (fun x : {w // ctx.D.isCompEdge ctx.R_cap w} => ctx.A.t0 x.1)
            (Equiv.symm_apply_apply e_c ⟨C_S[i], (hCS_blk _ (List.getElem_mem i.2)).1⟩).symm)
        exact hMcv.1.not_sameFaceOrbit_t0 ci ⟨d, ht0_eq⟩
    refine ⟨d, by wr_omega, hd_le, hy_cj, fun m hm1 hmd => ?_⟩
    refine ⟨hd_min m hm1 hmd, ?_⟩
    rcases (hexcursion m hm1 hmd).1 with h | ⟨hnot, _⟩
    · exact Or.inl h
    · exact Or.inr hnot
  -- Step 4: For any `C_S` with the block-face properties, `stackLoopEraseAux` starting at `C_S[0]`
  -- returns `C_S.map (fun c => (c, flagLab c))` in `< ctx.A.F` steps.
  have hMcomp_F_le : M_comp.F ≤ ctx.A.F := by
    have hinj : Function.Injective (fun x : Fin M_comp.F => (e_c.symm x).1) :=
      fun _ _ h => e_c.symm.injective (Subtype.ext h)
    simpa using Fintype.card_le_of_injective _ hinj
  have hfaceLen_le : ∀ x : Fin M_comp.F, M_comp.faceLength x ≤ M_comp.F := by
    intro x
    let L := M_comp.faceLength x
    have hLpos : 0 < L := hMcv.1.faceLength_pos x
    have hinj : Function.Injective (fun i : Fin L => M_comp.faceStep^[i.1] x) := by
      intro a b hab
      wlog hlt : a.1 < b.1 generalizing a b
      · by_cases heq : a = b; · exact heq
        exact (this hab.symm (by wr_omega)).symm
      exfalso
      have hbij : Function.Bijective M_comp.faceStep :=
        hMcv.1.t1_involutive.bijective.comp hMcv.1.t0_involutive.bijective
      have hiter_eq : M_comp.faceStep^[b.1 - a.1] x = x := by
        apply hbij.1.iterate a.1
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by wr_omega)]
        exact hab.symm
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hiter_eq
      have hle := Nat.le_of_dvd (by wr_omega : 0 < b.1 - a.1) hdvd
      have : b.1 < L := b.2
      exact absurd hle (by change ¬ (L ≤ b.1 - a.1); wr_omega)
    simpa [L] using Fintype.card_le_of_injective _ hinj
  have hiter_nextC : ∀ (z : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w}) (m : ℕ),
      (fun w => t1C (ctx.A.t0 w))^[m] z.1 = (e_c.symm (M_comp.faceStep^[m] (e_c z))).1 := by
    intro z m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hstep := hnextC_eq (e_c.symm (M_comp.faceStep^[m] (e_c z)))
      simpa using hstep
  have hspine_of_CS : ∀ (C_S : List (Fin ctx.A.F)),
      ctx.A.toMap.IsCycle C_S → (hCS_len : 2 ≤ C_S.length) →
      (∀ c ∈ C_S, ctx.keep_blk c) →
      (∀ c ∈ C_S, ctx.A.toMap.SameFaceSide C_S ctx.f_in c) →
      (∀ c ∈ C_S, ctx.A.toMap.SameFaceSide C_S ctx.f_out (ctx.A.t2 c)) →
      ¬ ctx.A.toMap.SameFaceSide C_S ctx.f_in ctx.f_out →
      (∀ z : Fin ctx.A.F, ctx.keep_blk z → ¬ ctx.A.toMap.OnCycle C_S z →
        ctx.A.toMap.SameFaceSide C_S ctx.f_out z) →
      LiftInputData.stackLoopEraseAux ctx.A.F (fun z => t1C (ctx.A.t0 z))
        (LiftInputData.flagLab ctx.R_cap) (LiftInputData.flagLab ctx.R_cap (C_S[0]'(by wr_omega)))
        ctx.A.F (C_S[0]'(by wr_omega)) [] =
        C_S.map (fun c => (c, LiftInputData.flagLab ctx.R_cap c)) := by
    intro C_S hCS_cyc hCS_len hCS_blk hCS_in hCS_out hCS_sep hCS_blk_out
    have hex_step := horbit_excursions C_S hCS_cyc hCS_len hCS_blk hCS_in hCS_out hCS_sep hCS_blk_out
    let stepD : Fin C_S.length → ℕ := fun i => (hex_step i).choose
    have hstepD_pos : ∀ i : Fin C_S.length, 1 ≤ stepD i := fun i => (hex_step i).choose_spec.1
    have hstepD_eq : ∀ i : Fin C_S.length,
        M_comp.faceStep^[stepD i] (e_c ⟨C_S[i], (hCS_blk _ (List.getElem_mem i.2)).1⟩) =
          e_c ⟨C_S[(i.1 + 1) % C_S.length]'(Nat.mod_lt _ (by wr_omega)),
            (hCS_blk _ (List.getElem_mem _)).1⟩ := fun i => (hex_step i).choose_spec.2.2.1
    have hstepD_mid : ∀ i : Fin C_S.length, ∀ m, 1 ≤ m → m < stepD i →
        let w := (e_c.symm (M_comp.faceStep^[m] (e_c ⟨C_S[i], (hCS_blk _ (List.getElem_mem i.2)).1⟩))).1
        ¬ ctx.keep_blk w ∧
        (LiftInputData.flagLab ctx.R_cap w =
            LiftInputData.flagLab ctx.R_cap (C_S[(i.1 + 1) % C_S.length]'(Nat.mod_lt _ (by wr_omega))) ∨
         LiftInputData.flagLab ctx.R_cap w ∉ ctx.V_blk) :=
      fun i m hm1 hmd => (hex_step i).choose_spec.2.2.2 m hm1 hmd
    let posNat : ℕ → ℕ := fun k =>
      Nat.rec 0 (fun r acc => if h : r < C_S.length then acc + stepD ⟨r, h⟩ else acc) k
    let pos : Fin C_S.length → ℕ := fun i => posNat i.1
    let c0 : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w} :=
      ⟨C_S[0]'(by wr_omega), (hCS_blk _ (List.getElem_mem _)).1⟩
    have hpos_succ : ∀ (r : ℕ) (hr : r < C_S.length), posNat (r + 1) = posNat r + stepD ⟨r, hr⟩ := by
      intro r hr; simp [posNat, hr]
    have hpos_at : ∀ i : Fin C_S.length,
        M_comp.faceStep^[pos i] (e_c c0) = e_c ⟨C_S[i], (hCS_blk _ (List.getElem_mem i.2)).1⟩ := by
      intro ⟨k, hk⟩
      induction k with
      | zero => simp [pos, posNat, c0]
      | succ k ih =>
        have hk' : k < C_S.length := by wr_omega
        have h1 : pos ⟨k + 1, hk⟩ = pos ⟨k, hk'⟩ + stepD ⟨k, hk'⟩ := hpos_succ k hk'
        rw [h1, add_comm, Function.iterate_add_apply, ih hk']
        simpa [Nat.mod_eq_of_lt hk] using hstepD_eq ⟨k, hk'⟩
    have hpos_lt_fLen : pos ⟨C_S.length - 1, by wr_omega⟩ < M_comp.faceLength (e_c c0) := by
      suffices ¬ M_comp.faceLength (e_c c0) ≤ pos ⟨C_S.length - 1, by wr_omega⟩ by wr_omega
      intro hfL_le
      have hLpos : 0 < M_comp.faceLength (e_c c0) := hMcv.1.faceLength_pos (e_c c0)
      let fL := M_comp.faceLength (e_c c0)
      have hper : M_comp.faceStep^[fL] (e_c c0) = e_c c0 := M_comp.faceStep_iterate_faceLength (e_c c0)
      -- Locate `fL` between `pos i` and `pos (i + 1)` for some `i < C_S.length - 1` (or `fL = pos i` for `i ≥ 1`).
      have hex_i : ∃ i : Fin C_S.length, 0 < i.1 ∧
          (fL = pos i ∨ (pos ⟨i.1 - 1, by wr_omega⟩ < fL ∧ fL < pos i)) := by
        suffices h : ∀ (r : ℕ) (hr : r < C_S.length), 0 < fL → fL ≤ pos ⟨r, hr⟩ →
            ∃ i : Fin C_S.length, 0 < i.1 ∧
              (fL = pos i ∨ (pos ⟨i.1 - 1, by wr_omega⟩ < fL ∧ fL < pos i)) from
          h (C_S.length - 1) (by wr_omega) hLpos hfL_le
        intro r
        induction r with
        | zero => intro hr hf0 hle; simp [pos, posNat] at hle; wr_omega
        | succ r ihr =>
          intro hr hf0 hle
          rcases le_or_gt fL (pos ⟨r, by wr_omega⟩) with hprev | hgt_r
          · exact ihr (by wr_omega) hf0 hprev
          · rcases eq_or_lt_of_le hle with heq | hlt_r
            · exact ⟨⟨r + 1, hr⟩, Nat.succ_pos r, Or.inl heq⟩
            · exact ⟨⟨r + 1, hr⟩, Nat.succ_pos r, Or.inr ⟨hgt_r, hlt_r⟩⟩
      obtain ⟨i, hi0, hcase | ⟨hgt, hlt⟩⟩ := hex_i
      · have hEq := (hpos_at i).symm.trans (hcase ▸ hper)
        have hC_eq : C_S[i] = C_S[0]'(by wr_omega) := by
          have := congrArg (fun x => (e_c.symm x).1) hEq
          simpa [c0] using this
        have hne : i ≠ ⟨0, by wr_omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; wr_omega
        exact hCS_cyc.2.1 i ⟨0, by wr_omega⟩ hne (by rw [hC_eq]; rfl)
      · let ip : Fin C_S.length := ⟨i.1 - 1, by wr_omega⟩
        let m := fL - pos ip
        have hm1 : 1 ≤ m := by dsimp only [m, ip]; wr_omega
        have hmd : m < stepD ip := by
          have := hpos_succ (i.1 - 1) (by wr_omega)
          have hpi : pos i = pos ip + stepD ip := by
            simpa [pos, ip, show i.1 - 1 + 1 = i.1 by wr_omega] using this
          dsimp only [m]; wr_omega
        have hnk := (hstepD_mid ip m hm1 hmd).1
        have hiter_eq : M_comp.faceStep^[m] (e_c ⟨C_S[ip], (hCS_blk _ (List.getElem_mem ip.2)).1⟩) = e_c c0 := by
          rw [← hpos_at ip, ← Function.iterate_add_apply,
            show m + pos ip = fL by dsimp only [m, ip]; wr_omega]
          exact hper
        rw [hiter_eq] at hnk
        exact hnk (by simpa [c0] using hCS_blk _ (List.getElem_mem (show 0 < C_S.length by wr_omega)))
    have hlab_next : ∀ (i : Fin C_S.length),
        LiftInputData.flagLab ctx.R_cap (t1C (ctx.A.t0 C_S[i])) =
          LiftInputData.flagLab ctx.R_cap (C_S[(i.1 + 1) % C_S.length]'(Nat.mod_lt _ (by wr_omega))) := by
      intro i
      let ci : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w} := ⟨C_S[i], (hCS_blk _ (List.getElem_mem i.2)).1⟩
      rw [hnextC_eq ci]
      have h1 : M_comp.lab (M_comp.faceStep (e_c ci)) = M_comp.lab (M_comp.t0 (e_c ci)) := (hMcv.2.1 _).1
      rw [← Equiv.apply_symm_apply e_c (M_comp.faceStep _), hlab_c,
        ← Equiv.apply_symm_apply e_c (M_comp.t0 _), hlab_c, ht0_symm, Equiv.symm_apply_apply] at h1
      have h2 : ctx.A.lab (ctx.A.t0 C_S[i]) =
          some (LiftInputData.flagLab ctx.R_cap (C_S[(i.1 + 1) % C_S.length]'(Nat.mod_lt _ (by wr_omega)))) :=
        (ctx.hAv.lab_eq_of_sameVertex (hCS_cyc.2.2.2 i)).trans (ctx.hlab_eq _)
      exact Option.some.inj ((ctx.hlab_eq _).symm.trans (h1.trans h2))
    apply stackLoopEraseAux_spine (fun z => t1C (ctx.A.t0 z)) (LiftInputData.flagLab ctx.R_cap)
      (C_S[0]'(by wr_omega)) C_S hCS_len pos rfl
    · intro i hi
      have h1 : pos ⟨i.1 + 1, hi⟩ = pos i + stepD i := hpos_succ i.1 i.2
      have h2 := hstepD_pos i; wr_omega
    · intro i
      rw [hiter_nextC c0 (pos i), hpos_at i, Equiv.symm_apply_apply]
    · intro i hi
      have h1 := hlab_next ⟨i.1 - 1, by wr_omega⟩
      simpa [show (i.1 - 1 + 1) % C_S.length = i.1 by rw [show i.1 - 1 + 1 = i.1 by wr_omega, Nat.mod_eq_of_lt i.2]] using h1
    · intro i m hi hm1 hm2 j hji
      rw [hiter_nextC c0 m]
      rcases Nat.eq_or_lt_of_le hm2 with rfl | hmlt
      · rw [hpos_at i, Equiv.symm_apply_apply]
        intro heq
        have hsv : ctx.A.SameVertex C_S[i] C_S[j] :=
          ctx.hAv.2.2 _ _ _ (ctx.hlab_eq _) (heq ▸ ctx.hlab_eq _)
        exact hCS_cyc.2.1 i j (fun h => by have := congrArg Fin.val h; wr_omega) hsv
      · let ip : Fin C_S.length := ⟨i.1 - 1, by wr_omega⟩
        let r := m - pos ip
        have hr1 : 1 ≤ r := by dsimp only [r, ip]; wr_omega
        have hpi : pos i = pos ip + stepD ip := by
          have := hpos_succ (i.1 - 1) (by wr_omega)
          simpa [pos, ip, show i.1 - 1 + 1 = i.1 by wr_omega] using this
        have hrd : r < stepD ip := by dsimp only [r]; wr_omega
        have hm_eq : M_comp.faceStep^[m] (e_c c0) =
            M_comp.faceStep^[r] (e_c ⟨C_S[ip], (hCS_blk _ (List.getElem_mem ip.2)).1⟩) := by
          rw [← hpos_at ip, ← Function.iterate_add_apply,
            show r + pos ip = m by dsimp only [r, ip]; wr_omega]
        rw [hm_eq]
        have hmid := (hstepD_mid ip r hr1 hrd).2
        have hmod : (ip.1 + 1) % C_S.length = i.1 := by
          dsimp only [ip]; rw [show i.1 - 1 + 1 = i.1 by wr_omega, Nat.mod_eq_of_lt i.2]
        rcases hmid with heq_i | hnot_blk
        · rw [heq_i]
          intro heq
          have hsv : ctx.A.SameVertex (C_S[(ip.1 + 1) % C_S.length]'(Nat.mod_lt _ (by wr_omega))) C_S[j] :=
            ctx.hAv.2.2 _ _ _ (ctx.hlab_eq _) (heq ▸ ctx.hlab_eq _)
          have hsv' : ctx.A.SameVertex C_S[i] C_S[j] := by simpa [hmod] using hsv
          exact hCS_cyc.2.1 i j (fun h => by have := congrArg Fin.val h; wr_omega) hsv'
        · intro heq
          exact hnot_blk (heq ▸ (hCS_blk _ (List.getElem_mem j.2)).2.1)
    · have h1 := hlab_next ⟨C_S.length - 1, by wr_omega⟩
      have hmod : (C_S.length - 1 + 1) % C_S.length = 0 := by
        rw [show C_S.length - 1 + 1 = C_S.length by wr_omega, Nat.mod_self]
      simpa [hmod] using h1
    · exact lt_of_lt_of_le hpos_lt_fLen (le_trans (hfaceLen_le (e_c c0)) hMcomp_F_le)
  -- Helper: symmetry and `ReflTransGen` of `faceStepOff`.
  have hfaceStepOff_symm : ∀ (S : Fin ctx.A.F → Prop),
      (∀ a b, ctx.A.SameEdge a b → (S a ↔ S b)) →
      ∀ x y, ctx.A.toMap.faceStepOff S x y → ctx.A.toMap.faceStepOff S y x := by
    intro S hS_se x y hxy
    rcases hxy with (rfl | rfl) | ⟨rfl, hnx⟩
    · exact Or.inl (Or.inl (ctx.hAv.1.t0_t0 x).symm)
    · exact Or.inl (Or.inr (ctx.hAv.1.t1_t1 x).symm)
    · exact Or.inr ⟨(ctx.hAv.1.t2_t2 x).symm, fun h => hnx ((hS_se _ _ (ctx.A.sameEdge_t2 x)).mpr h)⟩
  have hfaceStepOff_rt : ∀ (S : Fin ctx.A.F → Prop),
      (∀ a b, ctx.A.SameEdge a b → (S a ↔ S b)) →
      ∀ x y, Relation.EqvGen (ctx.A.toMap.faceStepOff S) x y →
        Relation.ReflTransGen (ctx.A.toMap.faceStepOff S) x y := by
    intro S hS_se x y h
    have hrev : ∀ {a b}, Relation.ReflTransGen (ctx.A.toMap.faceStepOff S) a b →
        Relation.ReflTransGen (ctx.A.toMap.faceStepOff S) b a := by
      intro a b hrt; induction hrt with
      | refl => exact .refl
      | tail _ hs ih => exact .head (hfaceStepOff_symm S hS_se _ _ hs) ih
    induction h with
    | refl _ => exact .refl
    | rel _ _ hr => exact .single hr
    | symm _ _ _ ih => exact hrev ih
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  -- Helper: if `ReachIn z` and `SameVertex z w` and `¬ ReachIn w` (or `isCompEdge w`), there is
  -- an `isCompEdge` flag `w'` at the same vertex with `ReachIn w'`.
  have hexists_comp_reachIn_of_sameVertex : ∀ {z w : Fin ctx.A.F},
      ctx.D.ReachIn ctx.R_cap ctx.f_in z → ctx.A.SameVertex z w →
      (ctx.D.isCompEdge ctx.R_cap w ∨ ¬ ctx.D.ReachIn ctx.R_cap ctx.f_in w) →
      ∃ w' : Fin ctx.A.F, ctx.A.SameVertex z w' ∧ ctx.D.isCompEdge ctx.R_cap w' ∧
        ctx.D.ReachIn ctx.R_cap ctx.f_in w' := by
    intro z w hrz hsv hor
    have hv_symm : ∀ a b, ctx.A.vStep a b → ctx.A.vStep b a := fun a b h => by
      rcases h with rfl | rfl
      · exact Or.inl (ctx.hAv.1.t1_t1 a).symm
      · exact Or.inr (ctx.hAv.1.t2_t2 a).symm
    have hv_rev : ∀ {a b}, Relation.ReflTransGen ctx.A.vStep a b → Relation.ReflTransGen ctx.A.vStep b a := by
      intro a b h; induction h with
      | refl => exact .refl
      | tail _ hs ih => exact .head (hv_symm _ _ hs) ih
    have hv_rt : Relation.ReflTransGen ctx.A.vStep z w := by
      have hconv : ∀ a b, Relation.EqvGen ctx.A.vStep a b → Relation.ReflTransGen ctx.A.vStep a b := by
        intro a b h; induction h with
        | refl _ => exact .refl
        | rel _ _ hr => exact .single hr
        | symm _ _ _ ih => exact hv_rev ih
        | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      exact hconv z w (Map.sameVertex_iff_eqvGen.mp hsv)
    suffices h : ∀ {a b : Fin ctx.A.F}, Relation.ReflTransGen ctx.A.vStep a b →
        ctx.D.ReachIn ctx.R_cap ctx.f_in a →
        (ctx.D.isCompEdge ctx.R_cap b ∨ ¬ ctx.D.ReachIn ctx.R_cap ctx.f_in b) →
        ∃ w', ctx.A.SameVertex a w' ∧ ctx.D.isCompEdge ctx.R_cap w' ∧ ctx.D.ReachIn ctx.R_cap ctx.f_in w' from
      h hv_rt hrz hor
    intro a b hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hra hcase
      rcases hcase with hce | hnr
      · exact ⟨b, rfl, hce, hra⟩
      · exact (hnr hra).elim
    | @head x y hxy hrest ih =>
      intro hrx hcase
      by_cases hxce : ctx.D.isCompEdge ctx.R_cap x
      · exact ⟨x, rfl, hxce, hrx⟩
      · have hry : ctx.D.ReachIn ctx.R_cap ctx.f_in y := by
          rcases hxy with rfl | rfl
          · exact .trans _ x _ hrx (.rel _ _ (Or.inl (Or.inr rfl)))
          · exact .trans _ x _ hrx (.rel _ _ (Or.inr ⟨rfl, hxce⟩))
        obtain ⟨w', hsv', hce', hrw'⟩ := ih hry hcase
        exact ⟨w', (Quot.sound hxy).trans hsv', hce', hrw'⟩
  -- Helper: `ReachIn` implies `SameFaceSide C_D_math f_in`.
  have hreachIn_to_side : ∀ {z : Fin ctx.A.F},
      ctx.D.ReachIn ctx.R_cap ctx.f_in z → ctx.A.toMap.SameFaceSide C_D_math ctx.f_in z := by
    intro z hz
    exact hz.mono fun _ _ hs => hs.imp id fun ⟨h1, h2⟩ =>
      ⟨h1, fun ⟨c, hc, hse⟩ => h2 ((ctx.hcomp_se hse).mp (hCDm_blk c hc).1)⟩
  -- Helper: `M_comp.SameFace` implies `EqvGen (faceStepOff isCompEdge)`.
  have hMcomp_sf_to_fso : ∀ {a b : Fin M_comp.F}, M_comp.SameFace a b →
      Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) (e_c.symm a).1 (e_c.symm b).1 := by
    intro a b hsf
    have hgen := Map.sameFace_iff_eqvGen.mp hsf
    clear hsf
    induction hgen with
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact .trans _ _ _ i1 i2
    | rel u v huv =>
      rcases huv with rfl | rfl
      · rw [ht0_symm]; exact .rel _ _ (Or.inl (Or.inl rfl))
      · have h1 := hrot_faceStepOff (e_c.symm u)
        simpa using h1
  -- Helper: `D.J.n ∉ ctx.V_blk` (since `D.J.n ∈ D.C'` has no `isCompEdge` flags and is not in `Ω`).
  have hJn_not_blk : ctx.D.J.n ∉ ctx.V_blk := by
    classical
    intro hblk
    have hJn_C' : ctx.D.J.n ∈ ctx.D.C' :=
      (ctx.hmem_C'_iff _).mpr ⟨le_rfl, by unfold LiftInputData.baseG LiftInputData.mC; have := ctx.hC4; wr_omega⟩
    obtain ⟨ω, hωΩ, _, p, _⟩ := (Finset.mem_filter.mp hblk).2 (ctx.D.nCap + 1) (by
      have := ctx.hR_rend.2.2.1 _ ⟨ctx.f_in, ctx.hf_in⟩; dsimp only [LiftInputData.S_cap_algo, LiftInputData.G_cap_algo] at this; wr_omega)
    cases p with
    | nil =>
      have := ctx.hD.2.1.2.2 _ hωΩ; dsimp only at this; wr_omega
    | cons hadj _ =>
      obtain ⟨_, z, hz_ce, hzl, _⟩ := hadj
      have hfl := Option.some.inj ((ctx.hlab_eq z).symm.trans hzl)
      exact ctx.hC'_not_comp (hfl ▸ hJn_C') hz_ce
  -- Step 5: Every flag `c ∈ C_D_math` satisfies `ReachIn c`.
  have hCDm_reachIn : ∀ c ∈ C_D_math, ctx.D.ReachIn ctx.R_cap ctx.f_in c := by
    classical
    by_contra hnot_all
    push Not at hnot_all
    obtain ⟨c_bad, hc_bad_mem, hc_bad_nr⟩ := hnot_all
    -- Since all flags of `C_D_math` lie in one `M_comp.faceStep`-orbit, NONE of them is in `ReachIn`.
    have hCDm_same_sf : ∀ i j : Fin C_D_math.length,
        M_comp.SameFace (e_c ⟨C_D_math[i], (hCDm_blk _ (List.getElem_mem i.2)).1⟩)
          (e_c ⟨C_D_math[j], (hCDm_blk _ (List.getElem_mem j.2)).1⟩) := by
      have hstep_sf : ∀ i : Fin C_D_math.length,
          let j : Fin C_D_math.length := ⟨(i.1 + 1) % C_D_math.length, Nat.mod_lt _ (by wr_omega)⟩
          M_comp.SameFace (e_c ⟨C_D_math[i], (hCDm_blk _ (List.getElem_mem i.2)).1⟩)
            (e_c ⟨C_D_math[j], (hCDm_blk _ (List.getElem_mem j.2)).1⟩) := by
        intro i j
        obtain ⟨d, _, _, hd_eq, _⟩ :=
          horbit_excursions C_D_math hCDm_cyc hCDm_len hCDm_blk hCDm_in hCDm_out hCDm_sep hCDm_blk_out i
        rw [← hd_eq]; exact M_comp.sameFace_faceStep_iterate _ d
      have hfrom0 : ∀ k (hk : k < C_D_math.length),
          M_comp.SameFace (e_c ⟨C_D_math[0]'(by wr_omega), (hCDm_blk _ (List.getElem_mem _)).1⟩)
            (e_c ⟨C_D_math[k]'hk, (hCDm_blk _ (List.getElem_mem hk)).1⟩) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hst := hstep_sf ⟨k, by wr_omega⟩
          simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hk] at hst
          exact (ih (by wr_omega)).trans hst
      intro i j
      exact (hfrom0 i.1 i.2).symm.trans (hfrom0 j.1 j.2)
    have hCDm_none_reachIn : ∀ c ∈ C_D_math, ¬ ctx.D.ReachIn ctx.R_cap ctx.f_in c := by
      intro c hc hrc
      obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hc_bad_mem
      have hfso := hMcomp_sf_to_fso (hCDm_same_sf ⟨ic, hic⟩ ⟨ib, hib⟩)
      simp only [Equiv.symm_apply_apply] at hfso
      exact hc_bad_nr (.trans _ _ _ hrc hfso)
    let U_reach : Finset ℕ :=
      ctx.B_cap.filter fun u => ∃ z : Fin ctx.A.F, ctx.A.lab z = some u ∧ ctx.D.ReachIn ctx.R_cap ctx.f_in z
    have hJn_Ureach : ctx.D.J.n ∈ U_reach :=
      Finset.mem_filter.mpr ⟨(ctx.hDCS.1 _).mp ⟨ctx.f_in, ctx.hf_in⟩, ctx.f_in, ctx.hf_in, .refl _⟩
    by_cases hex_comp : ∃ z : Fin ctx.A.F, ctx.D.isCompEdge ctx.R_cap z ∧ ctx.D.ReachIn ctx.R_cap ctx.f_in z
    · -- Case B: `∃ z₀`, `isCompEdge z₀ ∧ ReachIn z₀`. Let `F_in` be its face in `M_comp`.
      obtain ⟨z₀, hz₀_ce, hz₀_r⟩ := hex_comp
      let f_mc : Fin M_comp.F := e_c ⟨z₀, hz₀_ce⟩
      -- Every `isCompEdge` flag `z` with `ReachIn z` lies in `F_in` (`M_comp.SameFace f_mc`).
      have hreach_in_Fin : ∀ z : Fin ctx.A.F, (hz : ctx.D.isCompEdge ctx.R_cap z) →
          ctx.D.ReachIn ctx.R_cap ctx.f_in z → M_comp.SameFace f_mc (e_c ⟨z, hz⟩) := fun z hz hrz =>
        hsf_c ⟨z₀, hz₀_ce⟩ ⟨z, hz⟩ (.trans _ ctx.f_in _ hz₀_r.symm hrz)
      -- No flag in `F_in` is `keep_blk`.
      have hFin_no_blk : ∀ w : Fin M_comp.F, M_comp.SameFace f_mc w → ¬ ctx.keep_blk (e_c.symm w).1 := by
        intro w hsf hblk
        wr_set z := (e_c.symm w).1
        have hrz : ctx.D.ReachIn ctx.R_cap ctx.f_in z :=
          .trans _ z₀ _ hz₀_r (by simpa [f_mc] using hMcomp_sf_to_fso hsf)
        have hside : ctx.A.toMap.SameFaceSide C_D_math ctx.f_in z := hreachIn_to_side hrz
        have hon : ctx.A.toMap.OnCycle C_D_math z := by
          by_contra hnot
          exact hCDm_sep (.trans _ z _ hside (hCDm_blk_out z hblk hnot).symm)
        obtain ⟨c, hc, hse⟩ := hon
        rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with h1 | h2 | h3 | h4
        · exact hCDm_none_reachIn c hc (h1 ▸ hrz)
        · exact hCDm_none_reachIn c hc (.trans _ (ctx.A.t0 c) _ (h2 ▸ hrz) (.rel _ _ (Or.inl (Or.inl (ctx.hAv.1.t0_t0 c).symm))))
        · exact hCDm_sep (.trans _ _ _ (h3 ▸ hside) (hCDm_out c hc).symm)
        · have hout' : ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (ctx.A.t0 (ctx.A.t2 c)) :=
            .trans _ (ctx.A.t2 c) _ (hCDm_out c hc) (.rel _ _ (Or.inl (Or.inl rfl)))
          exact hCDm_sep (.trans _ _ _ (h4 ▸ hside) hout'.symm)
      -- Pick an endpoint `u₀` of `z₀` with `u₀ ∉ V_blk`.
      have hz₀_nk : ¬ ctx.keep_blk z₀ := by
        simpa [f_mc] using hFin_no_blk f_mc (M_comp.sameFace_refl f_mc)
      have hex_u0 : ∃ z0' : Fin ctx.A.F, ∃ hce : ctx.D.isCompEdge ctx.R_cap z0',
          M_comp.SameFace f_mc (e_c ⟨z0', hce⟩) ∧ LiftInputData.flagLab ctx.R_cap z0' ∉ ctx.V_blk := by
        by_cases h1 : LiftInputData.flagLab ctx.R_cap z₀ ∈ ctx.V_blk
        · have h2 : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z₀) ∉ ctx.V_blk :=
            fun h => hz₀_nk ⟨hz₀_ce, h1, h⟩
          have ht0_ce : ctx.D.isCompEdge ctx.R_cap (ctx.A.t0 z₀) :=
            (ctx.hcomp_se (ctx.A.sameEdge_t0 z₀)).mp hz₀_ce
          refine ⟨ctx.A.t0 z₀, ht0_ce, ?_, h2⟩
          have ht0_eq : e_c ⟨ctx.A.t0 z₀, ht0_ce⟩ = M_comp.t0 f_mc := by
            apply e_c.symm.injective; apply Subtype.ext; rw [ht0_c, Equiv.symm_apply_apply]
          rw [ht0_eq]; exact M_comp.sameFace_t0 f_mc
        · exact ⟨z₀, hz₀_ce, M_comp.sameFace_refl f_mc, h1⟩
      obtain ⟨z0', hz0'_ce, hz0'_sf, hu0_not_blk⟩ := hex_u0
      wr_set u₀ := LiftInputData.flagLab ctx.R_cap z0'
      -- Connect `u₀ ∉ V_blk` to `Ω[0] ∈ V_blk` in `compGraph`, and take the first vertex `v ∈ V_blk`.
      have hΩ0_mem : ctx.D.Ω[0]'(by have := ctx.hΩ4; wr_omega) ∈ ctx.D.Ω := List.getElem_mem _
      have hΩ0_blk : ctx.D.Ω[0]'(by have := ctx.hΩ4; wr_omega) ∈ ctx.V_blk := ctx.hΩ_sub_Vblk _ hΩ0_mem
      have hcomp_walk : ∃ p : ctx.compGraph.Walk u₀ (ctx.D.Ω[0]'(by have := ctx.hΩ4; wr_omega)), True := by
        obtain ⟨w, hw_e⟩ := ctx.hcomp_conn z0' ctx.f_out hz0'_ce (ctx.hcomp_outer ctx.f_out (ctx.A.sameFace_refl _))
        have hlift : ∀ {a b : Quot ctx.A.vStep} (q : ctx.A.toMap.graph.Walk a b),
            (∀ u₁ u₂, s(u₁, u₂) ∈ q.edges → ∃ z : Fin ctx.A.F, ctx.D.isCompEdge ctx.R_cap z ∧
              ((Quot.mk ctx.A.vStep z = u₁ ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = u₂) ∨
               (Quot.mk ctx.A.vStep z = u₂ ∧ Quot.mk ctx.A.vStep (ctx.A.t0 z) = u₁))) →
            ∀ fa fb : Fin ctx.A.F, Quot.mk ctx.A.vStep fa = a → Quot.mk ctx.A.vStep fb = b →
            Nonempty (ctx.compGraph.Walk (LiftInputData.flagLab ctx.R_cap fa) (LiftInputData.flagLab ctx.R_cap fb)) := by
          intro a b q
          induction q with
          | nil =>
            intro _ fa fb hfa hfb
            have hlab_ab : LiftInputData.flagLab ctx.R_cap fa = LiftInputData.flagLab ctx.R_cap fb :=
              Option.some.inj ((ctx.hlab_eq fa).symm.trans ((ctx.hAv.lab_eq_of_sameVertex (hfa.trans hfb.symm)).trans (ctx.hlab_eq fb)))
            exact ⟨hlab_ab ▸ .nil⟩
          | @cons p q' r hpq rest ih =>
            intro he fa fb hfa hfb
            obtain ⟨z, hz_ce, hz_ends⟩ := he p q' (List.mem_cons_self ..)
            rcases hz_ends with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
            · have hl1 : LiftInputData.flagLab ctx.R_cap fa = LiftInputData.flagLab ctx.R_cap z :=
                Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.lab_eq_of_sameVertex (hfa.trans hz1.symm)).trans (ctx.hlab_eq _)))
              have hne : LiftInputData.flagLab ctx.R_cap z ≠ LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z) := fun h =>
                ctx.hcomp_loopless hz_ce (ctx.hAv.2.2 z (ctx.A.t0 z) _ (ctx.hlab_eq z) (h ▸ ctx.hlab_eq (ctx.A.t0 z)))
              have hadj : ctx.compGraph.Adj (LiftInputData.flagLab ctx.R_cap fa)
                  (LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z)) :=
                hl1 ▸ ⟨hne, z, hz_ce, ctx.hlab_eq z, ctx.hlab_eq (ctx.A.t0 z)⟩
              obtain ⟨qrest⟩ := ih (fun u₁ u₂ hu => he u₁ u₂ (List.mem_cons_of_mem _ hu)) (ctx.A.t0 z) fb hz2 hfb
              exact ⟨.cons hadj qrest⟩
            · have hl1 : LiftInputData.flagLab ctx.R_cap fa = LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z) :=
                Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.lab_eq_of_sameVertex (hfa.trans hz2.symm)).trans (ctx.hlab_eq _)))
              have hne : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z) ≠ LiftInputData.flagLab ctx.R_cap z := fun h =>
                ctx.hcomp_loopless hz_ce (ctx.hAv.2.2 z (ctx.A.t0 z) _ (ctx.hlab_eq z) (h.symm ▸ ctx.hlab_eq (ctx.A.t0 z)))
              have hadj : ctx.compGraph.Adj (LiftInputData.flagLab ctx.R_cap fa) (LiftInputData.flagLab ctx.R_cap z) :=
                hl1 ▸ ⟨hne, ctx.A.t0 z, (ctx.hcomp_se (ctx.A.sameEdge_t0 z)).mp hz_ce,
                  ctx.hlab_eq (ctx.A.t0 z), by rw [ctx.hAv.1.t0_t0]; exact ctx.hlab_eq z⟩
              obtain ⟨qrest⟩ := ih (fun u₁ u₂ hu => he u₁ u₂ (List.mem_cons_of_mem _ hu)) z fb hz1 hfb
              exact ⟨.cons hadj qrest⟩
        obtain ⟨q⟩ := hlift w hw_e z0' ctx.f_out rfl rfl
        have hfl_out : LiftInputData.flagLab ctx.R_cap ctx.f_out = ctx.D.Ω[0]'(by have := ctx.hΩ4; wr_omega) :=
          Option.some.inj ((ctx.hlab_eq ctx.f_out).symm.trans (by simpa using ctx.hf_out_lab ⟨0, by have := ctx.hΩ4; wr_omega⟩))
        exact ⟨hfl_out ▸ q, trivial⟩
      obtain ⟨p_u0_Ω, _⟩ := hcomp_walk
      have hex_cut : ∃ v u₁ : ℕ, v ∈ ctx.V_blk ∧ u₁ ∉ ctx.V_blk ∧ ctx.compGraph.Adj v u₁ ∧
          ReachAvoiding ctx.compGraph v u₁ u₀ := by
        suffices h : ∀ {a b : ℕ} (q : ctx.compGraph.Walk a b), a ∉ ctx.V_blk → b ∈ ctx.V_blk →
            ∃ v u₁, v ∈ ctx.V_blk ∧ u₁ ∉ ctx.V_blk ∧ ctx.compGraph.Adj v u₁ ∧
              ReachAvoiding ctx.compGraph v u₁ a from h p_u0_Ω hu0_not_blk hΩ0_blk
        intro a b q
        induction q with
        | nil => intro ha hb; exact (ha hb).elim
        | @cons x y _ hxy rest ih =>
          intro hx hb
          by_cases hy : y ∈ ctx.V_blk
          · exact ⟨y, x, hy, hx, hxy.symm, reachAvoiding_refl (fun h => hx (h ▸ hy))⟩
          · obtain ⟨v, u₁, hv, hu₁, hvu₁, hra⟩ := ih hy hb
            have hxv : x ≠ v := fun h => hx (h ▸ hv)
            have hyv : y ≠ v := fun h => hy (h ▸ hv)
            exact ⟨v, u₁, hv, hu₁, hvu₁, reachAvoiding_trans hra ⟨.cons hxy.symm .nil, fun t ht => by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl
              · exact hyv
              · exact hxv⟩⟩
      obtain ⟨v, u₁, hv_blk, hu₁_not_blk, hvu₁, hra_u0⟩ := hex_cut
      let K_all : Finset ℕ := ctx.B_cap.filter fun x =>
        x ∉ ctx.V_blk ∧ ∃ u', u' ∉ ctx.V_blk ∧ ctx.compGraph.Adj v u' ∧ ReachAvoiding ctx.compGraph v u' x
      have hu0_K : u₀ ∈ K_all :=
        Finset.mem_filter.mpr ⟨ctx.hlab_mem_B z0', hu0_not_blk, u₁, hu₁_not_blk, hvu₁, hra_u0⟩
      -- Every flag `w` in `F_in` has `flagLab (e_c.symm w).1 = v ∨ flagLab (e_c.symm w).1 ∈ K_all`.
      have hFin_sub : ∀ w : Fin M_comp.F, M_comp.SameFace f_mc w →
          LiftInputData.flagLab ctx.R_cap (e_c.symm w).1 = v ∨
          LiftInputData.flagLab ctx.R_cap (e_c.symm w).1 ∈ K_all := by
        intro w hsf
        have hgen := Map.sameFace_iff_eqvGen.mp (hz0'_sf.symm.trans hsf)
        have hf_step : ∀ a b : Fin M_comp.F, M_comp.SameFace f_mc a → M_comp.fStep a b →
            (LiftInputData.flagLab ctx.R_cap (e_c.symm a).1 = v ∨
             LiftInputData.flagLab ctx.R_cap (e_c.symm a).1 ∈ K_all) →
            (LiftInputData.flagLab ctx.R_cap (e_c.symm b).1 = v ∨
             LiftInputData.flagLab ctx.R_cap (e_c.symm b).1 ∈ K_all) := by
          intro a b hfa hab ha_in
          rcases hab with rfl | rfl
          · -- `b = M_comp.t0 a`
            wr_set za := (e_c.symm a).1
            have hza_ce : ctx.D.isCompEdge ctx.R_cap za := (e_c.symm a).2
            have hza_nk : ¬ ctx.keep_blk za := hFin_no_blk a hfa
            rw [ht0_symm]
            by_cases hbv : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 za) = v
            · exact Or.inl hbv
            · right
              have hne : LiftInputData.flagLab ctx.R_cap za ≠ LiftInputData.flagLab ctx.R_cap (ctx.A.t0 za) := fun h =>
                ctx.hcomp_loopless hza_ce (ctx.hAv.2.2 za (ctx.A.t0 za) _ (ctx.hlab_eq za) (h ▸ ctx.hlab_eq (ctx.A.t0 za)))
              have hadj : ctx.compGraph.Adj (LiftInputData.flagLab ctx.R_cap za)
                  (LiftInputData.flagLab ctx.R_cap (ctx.A.t0 za)) :=
                ⟨hne, za, hza_ce, ctx.hlab_eq za, ctx.hlab_eq (ctx.A.t0 za)⟩
              rcases ha_in with hav | haK
              · have hb_not : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 za) ∉ ctx.V_blk :=
                  fun h => hza_nk ⟨hza_ce, hav ▸ hv_blk, h⟩
                exact Finset.mem_filter.mpr ⟨ctx.hlab_mem_B _, hb_not, _, hb_not, hav ▸ hadj, reachAvoiding_refl hbv⟩
              · obtain ⟨_, ha_not, u', hu'_not, hvu', hra⟩ := Finset.mem_filter.mp haK
                have hav : LiftInputData.flagLab ctx.R_cap za ≠ v := fun h => ha_not (h ▸ hv_blk)
                have hra' : ReachAvoiding ctx.compGraph v u' (LiftInputData.flagLab ctx.R_cap (ctx.A.t0 za)) :=
                  reachAvoiding_trans hra ⟨.cons hadj .nil, fun t ht => by
                    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                      List.mem_cons, List.not_mem_nil, or_false] at ht
                    rcases ht with rfl | rfl
                    · exact hav
                    · exact hbv⟩
                have hb_not : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 za) ∉ ctx.V_blk :=
                  ctx.comp_off_blk_unique_cut hv_blk hu'_not hvu' hra'
                exact Finset.mem_filter.mpr ⟨ctx.hlab_mem_B _, hb_not, u', hu'_not, hvu', hra'⟩
          · -- `b = M_comp.t1 a`: same label!
            have hl : M_comp.lab (M_comp.t1 a) = M_comp.lab a := (hMcv.2.1 a).1
            rw [← Equiv.apply_symm_apply e_c (M_comp.t1 a), hlab_c,
              ← Equiv.apply_symm_apply e_c a, hlab_c] at hl
            rw [Equiv.apply_symm_apply] at hl
            have hfl : LiftInputData.flagLab ctx.R_cap (e_c.symm (M_comp.t1 a)).1 =
                LiftInputData.flagLab ctx.R_cap (e_c.symm a).1 :=
              Option.some.inj ((ctx.hlab_eq _).symm.trans (hl.trans (ctx.hlab_eq _)))
            rw [hfl]; exact ha_in
        have hf_symm : ∀ a b : Fin M_comp.F, M_comp.fStep a b → M_comp.fStep b a := fun a b h => by
          rcases h with rfl | rfl
          · exact Or.inl (hMcv.1.t0_t0 a).symm
          · exact Or.inr (hMcv.1.t1_t1 a).symm
        have hf_rev : ∀ {a b : Fin M_comp.F}, Relation.ReflTransGen M_comp.fStep a b →
            Relation.ReflTransGen M_comp.fStep b a := by
          intro a b h; induction h with
          | refl => exact .refl
          | tail _ hs ih => exact .head (hf_symm _ _ hs) ih
        have hrt : Relation.ReflTransGen M_comp.fStep (e_c ⟨z0', hz0'_ce⟩) w := by
          have hconv : ∀ a b, Relation.EqvGen M_comp.fStep a b → Relation.ReflTransGen M_comp.fStep a b := by
            intro a b h; induction h with
            | refl _ => exact .refl
            | rel _ _ hr => exact .single hr
            | symm _ _ _ ih => exact hf_rev ih
            | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
          exact hconv _ _ hgen
        have hind : ∀ {x : Fin M_comp.F}, Relation.ReflTransGen M_comp.fStep (e_c ⟨z0', hz0'_ce⟩) x →
            M_comp.SameFace f_mc x ∧
            (LiftInputData.flagLab ctx.R_cap (e_c.symm x).1 = v ∨
             LiftInputData.flagLab ctx.R_cap (e_c.symm x).1 ∈ K_all) := by
          intro x hrt_x
          induction hrt_x with
          | refl => exact ⟨hz0'_sf, Or.inr (by simpa [u₀] using hu0_K)⟩
          | @tail a b _ hab ih => exact ⟨ih.1.trans (Quot.sound hab), hf_step a b ih.1 hab ih.2⟩
        exact (hind hrt).2
      -- Define `U := K_all ∪ (U_reach.erase v)` and derive contradiction with `hBG.2 U`.
      let U : Finset ℕ := K_all ∪ U_reach.erase v
      have hU_ne : U.Nonempty := ⟨ctx.D.J.n, Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨fun h => hJn_not_blk (h ▸ hv_blk), hJn_Ureach⟩)⟩
      have hU_sub : U ⊆ ctx.B_cap := Finset.union_subset (Finset.filter_subset _ _)
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ _))
      have hU_disj : Disjoint U ctx.D.Ω.toFinset := by
        rw [Finset.disjoint_left]
        intro ω hωU hωΩ
        have hω_mem : ω ∈ ctx.D.Ω := List.mem_toFinset.mp hωΩ
        have hω_blk : ω ∈ ctx.V_blk := ctx.hΩ_sub_Vblk ω hω_mem
        rcases Finset.mem_union.mp hωU with hK | hUr
        · exact (Finset.mem_filter.mp hK).2.1 hω_blk
        · obtain ⟨hωv, hUr'⟩ := Finset.mem_erase.mp hUr
          obtain ⟨_, z_ω, hz_lab, hz_r⟩ := Finset.mem_filter.mp hUr'
          obtain ⟨iω, hiω, hΩi⟩ := List.mem_iff_getElem.mp hω_mem
          let w_out := ctx.A.faceStep^[iω] ctx.f_out
          have hw_out_lab : ctx.A.lab w_out = some ω := hΩi ▸ ctx.hf_out_lab ⟨iω, hiω⟩
          have hw_out_ce : ctx.D.isCompEdge ctx.R_cap w_out :=
            ctx.hcomp_outer w_out (ctx.A.sameFace_faceStep_iterate ctx.f_out iω)
          obtain ⟨w', hsv', hw'_ce, hw'_r⟩ := hexists_comp_reachIn_of_sameVertex hz_r
            (ctx.hAv.2.2 z_ω w_out ω hz_lab hw_out_lab) (Or.inl hw_out_ce)
          have hw'_lab : LiftInputData.flagLab ctx.R_cap w' = ω :=
            Option.some.inj ((ctx.hlab_eq w').symm.trans ((ctx.hAv.lab_eq_of_sameVertex hsv'.symm).trans hz_lab))
          have hsf' := hreach_in_Fin w' hw'_ce hw'_r
          rcases hFin_sub _ hsf' with hv_eq | hK'
          · simp only [Equiv.symm_apply_apply] at hv_eq; exact hωv (hw'_lab ▸ hv_eq)
          · simp only [Equiv.symm_apply_apply] at hK'; exact (Finset.mem_filter.mp (hw'_lab ▸ hK')).2.1 hω_blk
      -- Show `torsoNbrs D.G_cap_algo B_cap U ⊆ {v}`.
      have hK_step : ∀ u ∈ K_all, ∀ y ∈ ctx.B_cap \ U, (setTorso ctx.D.G_cap_algo ctx.B_cap).Adj u y → y = v := by
        intro u huK y hyBU hadj
        by_contra hyv
        obtain ⟨hyB, hyU⟩ := Finset.mem_sdiff.mp hyBU
        have hy_notK : y ∉ K_all := fun h => hyU (Finset.mem_union_left _ h)
        have hy_notR : y ∉ U_reach := fun h => hyU (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyv, h⟩))
        obtain ⟨e, he1, he2⟩ := ctx.D.edge_of_torso_in_Rcap ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.hDM hadj
        have he_nr : ¬ ctx.D.ReachIn ctx.R_cap ctx.f_in e := fun hre =>
          hy_notR (Finset.mem_filter.mpr ⟨hyB, ctx.A.t0 e, he2, .trans _ e _ hre (.rel _ _ (Or.inl (Or.inl rfl)))⟩)
        have ht0_nr : ¬ ctx.D.ReachIn ctx.R_cap ctx.f_in (ctx.A.t0 e) := fun hrt =>
          hy_notR (Finset.mem_filter.mpr ⟨hyB, ctx.A.t0 e, he2, hrt⟩)
        obtain ⟨_, hu_not_blk, u', hu'_not, hvu', hra⟩ := Finset.mem_filter.mp huK
        by_cases hce : ctx.D.isCompEdge ctx.R_cap e
        · have hadj_c : ctx.compGraph.Adj u y := ⟨hadj.ne, e, hce, he1, he2⟩
          have huv : u ≠ v := fun h => hu_not_blk (h ▸ hv_blk)
          have hra' : ReachAvoiding ctx.compGraph v u' y :=
            reachAvoiding_trans hra ⟨.cons hadj_c .nil, fun t ht => by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl
              · exact huv
              · exact hyv⟩
          have hy_not_blk := ctx.comp_off_blk_unique_cut hv_blk hu'_not hvu' hra'
          exact hy_notK (Finset.mem_filter.mpr ⟨hyB, hy_not_blk, u', hu'_not, hvu', hra'⟩)
        · -- Since `u ∈ K_all` is in `inCompΩ` (reachable from `v ∈ V_blk`), `¬ isCompEdge e` implies `¬ isSurvFlag e`.
          have hu_inComp : ctx.D.inCompΩ ctx.R_cap u := by
            obtain ⟨q, _⟩ := hra
            cases hq : q with
            | nil =>
              obtain ⟨_, zw, hzw_ce, _, hzw2⟩ := hvu'
              have hfl2 := Option.some.inj ((ctx.hlab_eq _).symm.trans hzw2)
              exact hfl2 ▸ hzw_ce.2.2
            | cons hstep _ =>
              -- Take last edge of `q` or just observe `u'` has `inCompΩ u'` and `q` is in `compGraph`:
              have hmem_in : ∀ {a b : ℕ} (w : ctx.compGraph.Walk a b), ctx.D.inCompΩ ctx.R_cap a → ctx.D.inCompΩ ctx.R_cap b := by
                intro a b w; induction w with
                | nil => intro ha; exact ha
                | cons h12 _ ihw =>
                  intro _; obtain ⟨_, zw, hzw_ce, _, hzw2⟩ := h12
                  exact ihw (Option.some.inj ((ctx.hlab_eq _).symm.trans hzw2) ▸ hzw_ce.2.2)
              obtain ⟨_, zw, hzw_ce, _, hzw2⟩ := hvu'
              exact hmem_in q (Option.some.inj ((ctx.hlab_eq _).symm.trans hzw2) ▸ hzw_ce.2.2)
          have he_nsurv : ¬ ctx.D.isSurvFlag ctx.R_cap e := by
            intro hsurv
            apply hce
            refine ⟨hsurv, ?_, ?_⟩
            · have hfl1 := Option.some.inj ((ctx.hlab_eq e).symm.trans he1); rwa [hfl1]
            · obtain ⟨zw, hzw_lab, hzw_flag⟩ := hu_inComp
              obtain ⟨h_out, hgen⟩ := hzw_flag
              have hfl2 := Option.some.inj ((ctx.hlab_eq (ctx.A.t0 e)).symm.trans he2)
              rw [hfl2]
              refine ⟨ctx.A.t0 e, he2, h_out, .trans _ zw _ hgen (.trans _ e _ ?_ (.rel _ _ (Or.inr (Or.inr ⟨rfl, hsurv⟩))))⟩
              exact (Map.sameVertex_iff_eqvGen.mp (ctx.hAv.2.2 zw e u hzw_lab he1)).mono fun _ _ hv =>
                hv.imp id (fun h => Or.inl h)
          have he_no_out : ¬ ctx.A.SameFace ctx.f_out e := fun hsf =>
            he_nsurv (Or.inl ⟨ctx.f_out.2, e, hsf, ctx.A.sameEdge_refl e⟩)
          have ht0_no_out : ¬ ctx.A.SameFace ctx.f_out (ctx.A.t0 e) := fun hsf =>
            he_no_out (hsf.trans (ctx.A.sameFace_t0 e).symm)
          have hfl1 := Option.some.inj ((ctx.hlab_eq e).symm.trans he1)
          have hfl2 := Option.some.inj ((ctx.hlab_eq (ctx.A.t0 e)).symm.trans he2)
          have hu_notC' : u ∉ ctx.D.C' := by
            intro huC'
            obtain ⟨q, _⟩ := hra
            have hex_adj : ∃ x, ctx.compGraph.Adj u x := by
              suffices hlast : ∀ {a b : ℕ} (w : ctx.compGraph.Walk a b),
                  (∃ x, ctx.compGraph.Adj a x) → ∃ x, ctx.compGraph.Adj b x from
                hlast q ⟨v, hvu'.symm⟩
              intro a b w
              induction w with
              | nil => exact id
              | @cons p q' _ hpq _ ih => intro _; exact ih ⟨p, hpq.symm⟩
            obtain ⟨_, _, zw, hzw_ce, hzw1, _⟩ := hex_adj
            exact ctx.hC'_not_comp (Option.some.inj ((ctx.hlab_eq zw).symm.trans hzw1) ▸ huC') hzw_ce
          have hor_mark : ctx.D.isMarkAlgo ctx.R_cap u = true ∨ ctx.D.isMarkAlgo ctx.R_cap y = true ∨ y ∈ ctx.D.C' := by
            by_contra hnone; push Not at hnone
            obtain ⟨hmu, hmy, hyC'⟩ := hnone
            apply he_nsurv; right
            rw [hfl1, hfl2]
            exact ⟨hadj.ne, Bool.eq_false_iff.mpr hmu, Bool.eq_false_iff.mpr hmy,
              fun h => hu_notC' ((ctx.hmem_C'_iff u).mpr h),
              fun h => hyC' ((ctx.hmem_C'_iff y).mpr h)⟩
          rcases hor_mark with hmu | hmy | hyC'
          · exact he_nr (ctx.hmark_non_outer_in_reachIn (Finset.mem_filter.mp huK).1 hu_notC' hmu he1 he_no_out)
          · by_cases hyC' : y ∈ ctx.D.C'
            · exact ht0_nr (ctx.hC'_in_reachIn (hfl2 ▸ hyC'))
            · exact ht0_nr (ctx.hmark_non_outer_in_reachIn hyB hyC' hmy he2 ht0_no_out)
          · exact ht0_nr (ctx.hC'_in_reachIn (hfl2 ▸ hyC'))
      have hnbrs_sub : torsoNbrs ctx.D.G_cap_algo ctx.B_cap U ⊆ {v} := by
        intro y hy
        rw [Finset.mem_singleton]
        obtain ⟨hyB, hy_notU, u, huU, hadj⟩ := Finset.mem_filter.mp hy
        have hyBU : y ∈ ctx.B_cap \ U := Finset.mem_sdiff.mpr ⟨hyB, hy_notU⟩
        rcases Finset.mem_union.mp huU with huK | huUr
        · exact hK_step u huK y hyBU hadj
        · by_contra hyv
          obtain ⟨huv, huR⟩ := Finset.mem_erase.mp huUr
          obtain ⟨_, z_u, hz_lab, hz_r⟩ := Finset.mem_filter.mp huR
          have hy_notR : y ∉ U_reach := fun h => hy_notU (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyv, h⟩))
          obtain ⟨e, he1, he2⟩ := ctx.D.edge_of_torso_in_Rcap ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.hDM hadj
          have he_nr : ¬ ctx.D.ReachIn ctx.R_cap ctx.f_in e := fun hre =>
            hy_notR (Finset.mem_filter.mpr ⟨hyB, ctx.A.t0 e, he2, .trans _ e _ hre (.rel _ _ (Or.inl (Or.inl rfl)))⟩)
          obtain ⟨w', hsv', hw'_ce, hw'_r⟩ := hexists_comp_reachIn_of_sameVertex hz_r
            (ctx.hAv.2.2 z_u e u hz_lab he1) (Or.inr he_nr)
          have hw'_lab : LiftInputData.flagLab ctx.R_cap w' = u :=
            Option.some.inj ((ctx.hlab_eq w').symm.trans ((ctx.hAv.lab_eq_of_sameVertex hsv'.symm).trans hz_lab))
          rcases hFin_sub _ (hreach_in_Fin w' hw'_ce hw'_r) with hv_eq | huK
          · simp only [Equiv.symm_apply_apply] at hv_eq; exact huv (hw'_lab ▸ hv_eq)
          · simp only [Equiv.symm_apply_apply] at huK
            exact hyv (hK_step u (hw'_lab ▸ huK) y hyBU hadj)
      have hcard4 := ctx.hBG.2 U hU_ne hU_sub hU_disj
      dsimp only [LiftInputData.S_cap_algo] at hcard4
      have hcard1 : (torsoNbrs ctx.D.G_cap_algo ctx.B_cap U).card ≤ 1 :=
        le_trans (Finset.card_le_card hnbrs_sub) (by simp)
      wr_omega
    · -- Case A: NO `isCompEdge` flag lies in `ReachIn`. Then `torsoNbrs U_reach = ∅`, contradicting `hBG.2`!
      push Not at hex_comp
      have hUr_ne : U_reach.Nonempty := ⟨ctx.D.J.n, hJn_Ureach⟩
      have hUr_sub : U_reach ⊆ ctx.B_cap := Finset.filter_subset _ _
      have hUr_disj : Disjoint U_reach ctx.D.Ω.toFinset := by
        rw [Finset.disjoint_left]
        intro ω hωR hωΩ
        obtain ⟨_, z_ω, hz_lab, hz_r⟩ := Finset.mem_filter.mp hωR
        obtain ⟨iω, hiω, hΩi⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hωΩ)
        let w_out := ctx.A.faceStep^[iω] ctx.f_out
        have hw_out_lab : ctx.A.lab w_out = some ω := hΩi ▸ ctx.hf_out_lab ⟨iω, hiω⟩
        have hw_out_ce : ctx.D.isCompEdge ctx.R_cap w_out :=
          ctx.hcomp_outer w_out (ctx.A.sameFace_faceStep_iterate ctx.f_out iω)
        obtain ⟨w', _, hw'_ce, hw'_r⟩ := hexists_comp_reachIn_of_sameVertex hz_r
          (ctx.hAv.2.2 z_ω w_out ω hz_lab hw_out_lab) (Or.inl hw_out_ce)
        exact hex_comp w' hw'_ce hw'_r
      have hUr_nbrs : torsoNbrs ctx.D.G_cap_algo ctx.B_cap U_reach = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨hyB, hy_notR, u, huR, hadj⟩ := Finset.mem_filter.mp hy
        obtain ⟨_, z_u, hz_lab, hz_r⟩ := Finset.mem_filter.mp huR
        obtain ⟨e, he1, he2⟩ := ctx.D.edge_of_torso_in_Rcap ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.hDM hadj
        have he_nr : ¬ ctx.D.ReachIn ctx.R_cap ctx.f_in e := fun hre =>
          hy_notR (Finset.mem_filter.mpr ⟨hyB, ctx.A.t0 e, he2, .trans _ e _ hre (.rel _ _ (Or.inl (Or.inl rfl)))⟩)
        obtain ⟨w', _, hw'_ce, hw'_r⟩ := hexists_comp_reachIn_of_sameVertex hz_r
          (ctx.hAv.2.2 z_u e u hz_lab he1) (Or.inr he_nr)
        exact hex_comp w' hw'_ce hw'_r
      have hcard4 := ctx.hBG.2 U_reach hUr_ne hUr_sub hUr_disj
      dsimp only [LiftInputData.S_cap_algo] at hcard4
      rw [hUr_nbrs, Finset.card_empty] at hcard4; wr_omega
  -- Step 6: Every face along `c ∈ C_D_math` meets a marked vertex (`hinside_mark`).
  have hCDm_inside_mark : ∀ c ∈ C_D_math, ∃ w : Fin ctx.A.F, ∃ m,
      ctx.A.SameFace c w ∧ ctx.A.lab w = some m ∧ ctx.D.isMarkAlgo ctx.R_cap m = true := by
    classical
    intro c hc
    by_contra hno_mark
    push Not at hno_mark
    have hno_mark_fl : ∀ w : Fin ctx.A.F, ctx.A.SameFace c w →
        ctx.D.isMarkAlgo ctx.R_cap (LiftInputData.flagLab ctx.R_cap w) = false := fun w hw =>
      Bool.eq_false_iff.mpr (hno_mark w (LiftInputData.flagLab ctx.R_cap w) hw (ctx.hlab_eq w))
    -- Step 6a: No flag on `c`'s face has label in `D.C'`.
    have hno_C' : ∀ w : Fin ctx.A.F, ctx.A.SameFace c w → LiftInputData.flagLab ctx.R_cap w ∉ ctx.D.C' := by
      intro w hcw hwC'
      have hc_notC' : LiftInputData.flagLab ctx.R_cap c ∉ ctx.D.C' := fun h =>
        ctx.hC'_not_comp h (hCDm_blk c hc).1
      -- Walk `fStep` from `w` to `c` inside `SameFace c` to find an edge from `C'` to `¬ C'`.
      have hf_symm : ∀ a b : Fin ctx.A.F, ctx.A.fStep a b → ctx.A.fStep b a := fun a b h => by
        rcases h with rfl | rfl
        · exact Or.inl (ctx.hAv.1.t0_t0 a).symm
        · exact Or.inr (ctx.hAv.1.t1_t1 a).symm
      have hf_rev : ∀ {a b : Fin ctx.A.F}, Relation.ReflTransGen ctx.A.fStep a b →
          Relation.ReflTransGen ctx.A.fStep b a := by
        intro a b h; induction h with
        | refl => exact .refl
        | tail _ hs ih => exact .head (hf_symm _ _ hs) ih
      have hrt : Relation.ReflTransGen ctx.A.fStep w c := by
        have hconv : ∀ a b, Relation.EqvGen ctx.A.fStep a b → Relation.ReflTransGen ctx.A.fStep a b := by
          intro a b h; induction h with
          | refl _ => exact .refl
          | rel _ _ hr => exact .single hr
          | symm _ _ _ ih => exact hf_rev ih
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        exact hconv w c (Map.sameFace_iff_eqvGen.mp hcw.symm)
      have hex_edge : ∃ e : Fin ctx.A.F, ctx.A.SameFace c e ∧
          LiftInputData.flagLab ctx.R_cap e ∈ ctx.D.C' ∧
          LiftInputData.flagLab ctx.R_cap (ctx.A.t0 e) ∉ ctx.D.C' := by
        suffices h : ∀ {a b : Fin ctx.A.F}, Relation.ReflTransGen ctx.A.fStep a b →
            ctx.A.SameFace c a → LiftInputData.flagLab ctx.R_cap a ∈ ctx.D.C' →
            LiftInputData.flagLab ctx.R_cap b ∉ ctx.D.C' →
            ∃ e, ctx.A.SameFace c e ∧ LiftInputData.flagLab ctx.R_cap e ∈ ctx.D.C' ∧
              LiftInputData.flagLab ctx.R_cap (ctx.A.t0 e) ∉ ctx.D.C' from
          h hrt hcw hwC' hc_notC'
        intro a b q
        induction q using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ ha hb; exact (hb ha).elim
        | @head x y hxy _ ih =>
          intro hcx hxC' hb
          have hcy : ctx.A.SameFace c y := hcx.trans (Quot.sound hxy)
          by_cases hyC' : LiftInputData.flagLab ctx.R_cap y ∈ ctx.D.C'
          · exact ih hcy hyC' hb
          · rcases hxy with rfl | rfl
            · exact ⟨x, hcx, hxC', hyC'⟩
            · exfalso
              have hl : LiftInputData.flagLab ctx.R_cap (ctx.A.t1 x) = LiftInputData.flagLab ctx.R_cap x :=
                Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 x).1.trans (ctx.hlab_eq x)))
              exact hyC' (hl ▸ hxC')
      obtain ⟨e, hce_sf, heC', ht0_notC'⟩ := hex_edge
      wr_set u := LiftInputData.flagLab ctx.R_cap e
      wr_set v := LiftInputData.flagLab ctx.R_cap (ctx.A.t0 e)
      have huv_ne : u ≠ v := fun h => ht0_notC' (h ▸ heC')
      -- By `hDM.2.2.1`, `(setTorso D.G_cap_algo B_cap).Adj u v` (as `u ∈ C'` is disjoint from `Ω`).
      have hadjT : (setTorso ctx.D.G_cap_algo ctx.B_cap).Adj u v := by
        rcases ctx.hDM.2.2.1 e u v (ctx.hlab_eq e) (ctx.hlab_eq (ctx.A.t0 e)) huv_ne with hT | hcons
        · exact hT
        · exfalso
          have huΩ : u ∈ ctx.D.Ω := by
            obtain ⟨i, hi⟩ := hcons
            rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]; exact List.getElem_mem _
            · rw [h1]; exact List.getElem_mem _
          have h1 := (ctx.hmem_C'_iff u).mp heC'
          have h2 := ctx.hD.2.1.2.2 u huΩ; dsimp only at h2; wr_omega
      -- Every `G_cap_algo`-neighbor of `u ∈ C'` lies in `C ∪ C' ⊆ B_cap`, so `v ∈ D.C`!
      have hGcap_nbr_C' : ∀ x ∈ ctx.D.C', ∀ y, ctx.D.G_cap_algo.adj.Adj x y → y ∈ ctx.D.C ∨ y ∈ ctx.D.C' := by
        intro x hxC' y hxy
        obtain ⟨hx1, hx2⟩ := (ctx.hmem_C'_iff x).mp hxC'
        obtain ⟨_, e0, he0_mem, he0_end⟩ := hxy
        have htagged : ∃ t, (e0, t) ∈ ctx.D.capEdgesTagged := by
          obtain ⟨⟨e', t⟩, ht, hfst⟩ := List.mem_map.mp he0_mem
          exact ⟨t, hfst ▸ ht⟩
        obtain ⟨t, ht⟩ := htagged
        unfold LiftInputData.capEdgesTagged at ht
        rcases List.mem_append.mp ht with h12 | haux
        · exfalso
          rcases List.mem_append.mp h12 with h1 | h2
          · unfold LiftInputData.capKeepJTagged at h1
            obtain ⟨eJ, heJ_mem, heJ_eq⟩ := List.mem_filterMap.mp h1
            rw [List.mem_range] at heJ_mem
            dsimp only at heJ_eq
            by_cases hcond : eJ ∉ ctx.D.cH.edges ∧ (ctx.D.ownerEJ.getD eJ 0 = 0 ∨ ctx.D.extFlag (ctx.D.ownerEJ.getD eJ 0 - 1) = false)
            · have hfst : ctx.D.J.edges.getD eJ (0, 0) = e0 := by
                have hdec : decide (eJ ∉ ctx.D.cH.edges ∧ (ctx.D.ownerEJ.getD eJ 0 = 0 ∨ ctx.D.extFlag (ctx.D.ownerEJ.getD eJ 0 - 1) = false)) = true :=
                  decide_eq_true hcond
                simp only [hdec, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heJ_eq
                exact heJ_eq.1
              rw [List.getD_eq_getElem _ _ heJ_mem] at hfst
              have he'J := ctx.hD.2.1.1 _ (List.getElem_mem heJ_mem)
              dsimp only at he'J
              rw [← hfst] at he0_end
              rcases he0_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
            · have hdec : decide (eJ ∉ ctx.D.cH.edges ∧ (ctx.D.ownerEJ.getD eJ 0 = 0 ∨ ctx.D.extFlag (ctx.D.ownerEJ.getD eJ 0 - 1) = false)) = false :=
                decide_eq_false hcond
              simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heJ_eq
          · unfold LiftInputData.capExtGTagged at h2
            obtain ⟨eG, heG_mem, heG_eq⟩ := List.mem_filterMap.mp h2
            rw [List.mem_range] at heG_mem
            dsimp only at heG_eq
            by_cases hcond : 0 < ctx.D.ownerEG.getD eG 0 ∧ ctx.D.extFlag (ctx.D.ownerEG.getD eG 0 - 1) = true
            · have hfst : (ctx.D.fromG (ctx.D.G.edges.getD eG (0, 0)).1,
                  ctx.D.fromG (ctx.D.G.edges.getD eG (0, 0)).2) = e0 := by
                have hdec : decide (0 < ctx.D.ownerEG.getD eG 0 ∧ ctx.D.extFlag (ctx.D.ownerEG.getD eG 0 - 1) = true) = true :=
                  decide_eq_true hcond
                simp only [hdec, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heG_eq
                exact heG_eq.1
              rw [List.getD_eq_getElem _ _ heG_mem] at hfst
              have he'G := ctx.hD.1.1 _ (List.getElem_mem heG_mem)
              dsimp only at he'G
              have hfrom_not : ∀ w < ctx.D.G.n, ¬ (ctx.D.J.n ≤ ctx.D.fromG w ∧ ctx.D.fromG w < ctx.D.baseG) := by
                intro w hw
                unfold LiftInputData.fromG
                split_ifs with h0
                · have hwR : w ∈ ctx.D.R := ((ctx.hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw).1).mp h0
                  have hwJ : w < ctx.D.J.n := ctx.D.A_J.R_lt w hwR
                  wr_omega
                · wr_omega
              rw [← hfst] at he0_end
              rcases he0_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hfrom_not _ he'G.1 ⟨hx1, hx2⟩
              · exact hfrom_not _ he'G.2 ⟨hx1, hx2⟩
            · have hdec : decide (0 < ctx.D.ownerEG.getD eG 0 ∧ ctx.D.extFlag (ctx.D.ownerEG.getD eG 0 - 1) = true) = false :=
                decide_eq_false hcond
              simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heG_eq
        · obtain ⟨e', he', heq⟩ := List.mem_map.mp haux
          have hfst := congrArg Prod.fst heq; dsimp only at hfst
          rw [← hfst] at he0_end
          unfold LiftInputData.capAuxEdges at he'
          have hmC := ctx.hC4
          have hΩ4 := ctx.hΩ4
          rcases List.mem_append.mp he' with h1234 | hsp2
          · rcases List.mem_append.mp h1234 with h123 | hsp1
            · rcases List.mem_append.mp h123 with h12 | hrim
              · rcases List.mem_append.mp h12 with hΩe | hCe
                · exfalso
                  obtain ⟨r, hr, hre⟩ := List.mem_map.mp hΩe
                  rw [List.mem_range] at hr; rw [← hre] at he0_end
                  have hlt1 : ctx.D.Ω.getD r 0 < ctx.D.J.n := by
                    rw [List.getD_eq_getElem _ _ hr]; exact ctx.hD.2.1.2.2 _ (List.getElem_mem hr)
                  have hlt2 : ctx.D.Ω.getD ((r + 1) % ctx.D.Ω.length) 0 < ctx.D.J.n := by
                    have hmr := Nat.mod_lt (r + 1) (by wr_omega : 0 < ctx.D.Ω.length)
                    rw [List.getD_eq_getElem _ _ hmr]; exact ctx.hD.2.1.2.2 _ (List.getElem_mem hmr)
                  rcases he0_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
                · exfalso
                  obtain ⟨r, hr, hre⟩ := List.mem_map.mp hCe
                  rw [List.mem_range] at hr; rw [← hre] at he0_end
                  have hlt1 : ctx.D.C.getD r 0 < ctx.D.J.n := by
                    rw [List.getD_eq_getElem _ _ hr]
                    exact (ctx.D.toLiftInput ctx.hD).C_lt (ctx.D.C_eq ctx.hD ▸ List.getElem_mem hr)
                  have hlt2 : ctx.D.C.getD ((r + 1) % ctx.D.mC) 0 < ctx.D.J.n := by
                    have hmr : (r + 1) % ctx.D.mC < ctx.D.C.length := Nat.mod_lt _ (by wr_omega)
                    rw [List.getD_eq_getElem _ _ hmr]
                    exact (ctx.D.toLiftInput ctx.hD).C_lt (ctx.D.C_eq ctx.hD ▸ List.getElem_mem hmr)
                  rcases he0_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
              · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hrim
                rw [List.mem_range] at hr; rw [← hre] at he0_end
                rcases he0_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · right; exact (ctx.hmem_C'_iff _).mpr ⟨by wr_omega, by unfold LiftInputData.baseG; have := Nat.mod_lt (r + 1) (by wr_omega : 0 < ctx.D.mC); wr_omega⟩
                · right; exact (ctx.hmem_C'_iff _).mpr ⟨by wr_omega, by unfold LiftInputData.baseG; wr_omega⟩
            · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hsp1
              rw [List.mem_range] at hr; rw [← hre] at he0_end
              have hltC : ctx.D.C.getD r 0 < ctx.D.J.n := by
                rw [List.getD_eq_getElem _ _ hr]
                exact (ctx.D.toLiftInput ctx.hD).C_lt (ctx.D.C_eq ctx.hD ▸ List.getElem_mem hr)
              rcases he0_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · left; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
              · wr_omega
          · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hsp2
            rw [List.mem_range] at hr; rw [← hre] at he0_end
            have hmr : (r + 1) % ctx.D.mC < ctx.D.C.length := Nat.mod_lt _ (by wr_omega)
            have hltC : ctx.D.C.getD ((r + 1) % ctx.D.mC) 0 < ctx.D.J.n := by
              rw [List.getD_eq_getElem _ _ hmr]
              exact (ctx.D.toLiftInput ctx.hD).C_lt (ctx.D.C_eq ctx.hD ▸ List.getElem_mem hmr)
            rcases he0_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; rw [List.getD_eq_getElem _ _ hmr]; exact List.getElem_mem hmr
            · wr_omega
      have hv_in_C : v ∈ ctx.D.C := by
        rcases hadjT.2.2.2 with hadjG | ⟨w₁, hw₁, _, _, _, h1, _⟩
        · rcases hGcap_nbr_C' u heC' v hadjG with hvC | hvC'
          · exact hvC
          · exact (ht0_notC' hvC').elim
        · exfalso
          rcases hGcap_nbr_C' u heC' w₁ h1.symm with hwC | hwC'
          · exact hw₁.2 (ctx.hC_sub w₁ hwC)
          · exact hw₁.2 (ctx.hC'_sub w₁ hwC')
      have hv_mark : ctx.D.isMarkAlgo ctx.R_cap v = true := by
        simp [LiftInputData.isMarkAlgo, hv_in_C]
      have hv_not := hno_mark_fl (ctx.A.t0 e) (hce_sf.trans (ctx.A.sameFace_t0 e))
      rw [hv_mark] at hv_not; cases hv_not
    -- Step 6b: Every non-loop flag `w` on `c`'s face satisfies `isCompEdge w`.
    have hnonloop_ce : ∀ w : Fin ctx.A.F, ctx.A.SameFace c w →
        LiftInputData.flagLab ctx.R_cap w ≠ LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) →
        ctx.D.isCompEdge ctx.R_cap w := by
      have hinComp_on_face : ∀ w : Fin ctx.A.F, ctx.A.SameFace c w →
          ctx.D.inCompΩ ctx.R_cap (LiftInputData.flagLab ctx.R_cap w) := by
        intro w hcw
        have hgen := Map.sameFace_iff_eqvGen.mp hcw
        have hf_symm : ∀ a b : Fin ctx.A.F, ctx.A.fStep a b → ctx.A.fStep b a := fun a b h => by
          rcases h with rfl | rfl
          · exact Or.inl (ctx.hAv.1.t0_t0 a).symm
          · exact Or.inr (ctx.hAv.1.t1_t1 a).symm
        have hf_rev : ∀ {a b}, Relation.ReflTransGen ctx.A.fStep a b → Relation.ReflTransGen ctx.A.fStep b a := by
          intro a b h; induction h with
          | refl => exact .refl
          | tail _ hs ih => exact .head (hf_symm _ _ hs) ih
        have hrt : Relation.ReflTransGen ctx.A.fStep c w := by
          have hconv : ∀ a b, Relation.EqvGen ctx.A.fStep a b → Relation.ReflTransGen ctx.A.fStep a b := by
            intro a b h; induction h with
            | refl _ => exact .refl
            | rel _ _ hr => exact .single hr
            | symm _ _ _ ih => exact hf_rev ih
            | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
          exact hconv c w hgen
        have hind : ∀ {x : Fin ctx.A.F}, Relation.ReflTransGen ctx.A.fStep c x →
            ctx.A.SameFace c x ∧ ctx.D.inCompΩ ctx.R_cap (LiftInputData.flagLab ctx.R_cap x) := by
          intro x hrt_x
          induction hrt_x with
          | refl => exact ⟨ctx.A.sameFace_refl c, (hCDm_blk c hc).1.2.1⟩
          | @tail a b _ hab ih =>
            refine ⟨ih.1.trans (Quot.sound hab), ?_⟩
            rcases hab with rfl | rfl
            · by_cases heq : LiftInputData.flagLab ctx.R_cap a = LiftInputData.flagLab ctx.R_cap (ctx.A.t0 a)
              · rw [← heq]; exact ih.2
              · have hsurv_a : ctx.D.isSurvFlag ctx.R_cap a := Or.inr
                  ⟨heq, hno_mark_fl a ih.1, hno_mark_fl (ctx.A.t0 a) (ih.1.trans (ctx.A.sameFace_t0 a)),
                    fun h => hno_C' a ih.1 ((ctx.hmem_C'_iff _).mpr h),
                    fun h => hno_C' (ctx.A.t0 a) (ih.1.trans (ctx.A.sameFace_t0 a)) ((ctx.hmem_C'_iff _).mpr h)⟩
                obtain ⟨za, hza_lab, h_out, hgen_a⟩ := ih.2
                refine ⟨ctx.A.t0 a, ctx.hlab_eq _, h_out, .trans _ za _ hgen_a
                  (.trans _ a _ ?_ (.rel _ _ (Or.inr (Or.inr ⟨rfl, hsurv_a⟩))))⟩
                exact (Map.sameVertex_iff_eqvGen.mp (ctx.hAv.2.2 za a _ hza_lab (ctx.hlab_eq a))).mono
                  fun _ _ hv => hv.imp id (fun h => Or.inl h)
            · have hl : LiftInputData.flagLab ctx.R_cap (ctx.A.t1 a) = LiftInputData.flagLab ctx.R_cap a :=
                Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 a).1.trans (ctx.hlab_eq a)))
              rw [hl]; exact ih.2
        exact (hind hrt).2
      intro w hcw hne
      refine ⟨Or.inr ⟨hne, hno_mark_fl w hcw, hno_mark_fl (ctx.A.t0 w) (hcw.trans (ctx.A.sameFace_t0 w)),
        fun h => hno_C' w hcw ((ctx.hmem_C'_iff _).mpr h),
        fun h => hno_C' (ctx.A.t0 w) (hcw.trans (ctx.A.sameFace_t0 w)) ((ctx.hmem_C'_iff _).mpr h)⟩,
        hinComp_on_face w hcw, hinComp_on_face (ctx.A.t0 w) (hcw.trans (ctx.A.sameFace_t0 w))⟩
    -- Step 6c: First entry of a `ReachIn` path from `f_in` to `c` into `SameFace c` must cross a loop `y`.
    have hfin_not_Fc : ¬ ctx.A.SameFace c ctx.f_in := fun hsf => by
      have hJn_C' : LiftInputData.flagLab ctx.R_cap ctx.f_in ∈ ctx.D.C' := by
        have hfl := Option.some.inj ((ctx.hlab_eq ctx.f_in).symm.trans ctx.hf_in)
        rw [hfl]; exact (ctx.hmem_C'_iff _).mpr ⟨le_rfl, by unfold LiftInputData.baseG LiftInputData.mC; have := ctx.hC4; wr_omega⟩
      exact hno_C' ctx.f_in hsf hJn_C'
    have hrt_finc : Relation.ReflTransGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) ctx.f_in c :=
      hfaceStepOff_rt _ (fun _ _ h => ctx.hcomp_se h) ctx.f_in c (hCDm_reachIn c hc)
    have hex_entry : ∃ y : Fin ctx.A.F, ctx.A.SameFace c y ∧ ¬ ctx.D.isCompEdge ctx.R_cap y ∧
        Relation.ReflTransGen (fun a b => ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap) a b ∧
          ¬ ctx.A.SameFace c a ∧ ¬ ctx.A.SameFace c b) ctx.f_in (ctx.A.t2 y) := by
      suffices h : ∀ {a b : Fin ctx.A.F},
          Relation.ReflTransGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) a b →
          ¬ ctx.A.SameFace c a → ctx.A.SameFace c b →
          ∃ y, ctx.A.SameFace c y ∧ ¬ ctx.D.isCompEdge ctx.R_cap y ∧
            Relation.ReflTransGen (fun p q => ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap) p q ∧
              ¬ ctx.A.SameFace c p ∧ ¬ ctx.A.SameFace c q) a (ctx.A.t2 y) from
        h hrt_finc hfin_not_Fc (ctx.A.sameFace_refl c)
      intro a b q
      induction q using Relation.ReflTransGen.head_induction_on with
      | refl => intro hna hb; exact (hna hb).elim
      | @head x y hxy _ ih =>
        intro hnx hcb
        by_cases hcy : ctx.A.SameFace c y
        · rcases hxy with hf | ⟨rfl, hnx_ce⟩
          · exact (hnx (hcy.trans (Quot.sound hf).symm)).elim
          · exact ⟨ctx.A.t2 x, hcy, fun h => hnx_ce ((ctx.hcomp_se (ctx.A.sameEdge_t2 x)).mpr h),
              (ctx.hAv.1.t2_t2 x).symm ▸ .refl⟩
        · obtain ⟨z, hcz, hnz_ce, hpref⟩ := ih hcy hcb
          exact ⟨z, hcz, hnz_ce, .head ⟨hxy, hnx, hcy⟩ hpref⟩
    obtain ⟨y, hcy, hny_ce, hpref⟩ := hex_entry
    -- `y` is a loop (`flagLab y = flagLab (t0 y) =: v_y`), so `[y]` is a 1-edge simple cycle!
    have hy_loop : LiftInputData.flagLab ctx.R_cap y = LiftInputData.flagLab ctx.R_cap (ctx.A.t0 y) := by
      by_contra hne; exact hny_ce (hnonloop_ce y hcy hne)
    wr_set v_y := LiftInputData.flagLab ctx.R_cap y
    have hy_cyc : ctx.A.toMap.IsCycle [y] := by
      refine ⟨by simp, fun i j hij => ?_, fun i j hij => ?_, fun i => ?_⟩
      · exfalso; exact hij (Fin.ext (by have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2; wr_omega))
      · exfalso; exact hij (Fin.ext (by have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2; wr_omega))
      · have hi0 : i.1 = 0 := by have hi : i.1 < 1 := i.2; wr_omega
        simpa [hi0] using ctx.hAv.2.2 (ctx.A.t0 y) y v_y (hy_loop ▸ ctx.hlab_eq (ctx.A.t0 y)) (ctx.hlab_eq y)
    have hy_sep : ¬ ctx.A.toMap.SameFaceSide [y] y (ctx.A.t2 y) :=
      (ctx.A.toMap.cycle_two_sides ctx.hAv.1 ctx.hAχ hy_cyc).2.1 y (List.mem_cons_self ..)
    -- Every step in `hpref` stays outside `SameFace c`, so it never crosses `OnCycle [y]`:
    have hfin_t2y : ctx.A.toMap.SameFaceSide [y] ctx.f_in (ctx.A.t2 y) := by
      have hconv : ∀ {a b : Fin ctx.A.F},
          Relation.ReflTransGen (fun p q => ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap) p q ∧
            ¬ ctx.A.SameFace c p ∧ ¬ ctx.A.SameFace c q) a b →
          ctx.A.toMap.SameFaceSide [y] a b := by
        intro a b q; induction q with
        | refl => exact .refl _
        | @tail p q' _ hstep ih =>
          refine .trans _ p _ ih ?_
          rcases hstep.1 with hf | ⟨rfl, _⟩
          · exact .rel _ _ (Or.inl hf)
          · refine .rel _ _ (Or.inr ⟨rfl, fun ⟨w, hw, hse⟩ => ?_⟩)
            simp only [List.mem_singleton] at hw; subst w
            rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with rfl | rfl | rfl | rfl
            · exact hstep.2.1 hcy
            · exact hstep.2.1 (hcy.trans (ctx.A.sameFace_t0 y))
            · rw [ctx.hAv.1.t2_t2] at hstep; exact hstep.2.2 hcy
            · have ht : ctx.A.t2 (ctx.A.t0 (ctx.A.t2 y)) = ctx.A.t0 y := by
                rw [ctx.hAv.1.t0_t2, ctx.hAv.1.t2_t2]
              rw [ht] at hstep; exact hstep.2.2 (hcy.trans (ctx.A.sameFace_t0 y))
      exact hconv hpref
    have hfin_not_y : ¬ ctx.A.toMap.SameFaceSide [y] ctx.f_in y := fun h =>
      hy_sep (.trans _ ctx.f_in _ h.symm hfin_t2y)
    -- Every vertex `u ≠ v_y` has all flags on the same side of `[y]`.
    have hside_not_vy : ∀ a b : Fin ctx.A.F, ctx.A.SameVertex a b →
        LiftInputData.flagLab ctx.R_cap a ≠ v_y → ctx.A.toMap.SameFaceSide [y] a b := by
      intro a b hab hne
      apply Map.sameFaceSide_of_sameVertex_not_on_cycle ctx.hAv.1 hy_cyc _ hab
      intro w hw hsv
      simp only [List.mem_singleton] at hw; subst w
      have hfl := Option.some.inj ((ctx.hlab_eq a).symm.trans ((ctx.hAv.lab_eq_of_sameVertex hsv.symm).trans (ctx.hlab_eq y)))
      exact hne hfl
    -- `y` and `f_out` lie on the SAME side of `[y]` (using `V_blk` path from `c` or `t0 c` avoiding `v_y`).
    have hy_fout : ctx.A.toMap.SameFaceSide [y] y ctx.f_out := by
      have hex_start : ∃ s : Fin ctx.A.F, ctx.A.SameFace y s ∧
          LiftInputData.flagLab ctx.R_cap s ∈ ctx.V_blk ∧ LiftInputData.flagLab ctx.R_cap s ≠ v_y := by
        by_cases h1 : LiftInputData.flagLab ctx.R_cap c = v_y
        · refine ⟨ctx.A.t0 c, hcy.symm.trans (ctx.A.sameFace_t0 c), (hCDm_blk c hc).2.2, fun h2 => ?_⟩
          exact ctx.hcomp_loopless (hCDm_blk c hc).1
            (ctx.hAv.2.2 c (ctx.A.t0 c) v_y (h1 ▸ ctx.hlab_eq c) (h2 ▸ ctx.hlab_eq (ctx.A.t0 c)))
        · exact ⟨c, hcy.symm, (hCDm_blk c hc).2.1, h1⟩
      obtain ⟨s, hys, hs_blk, hs_ne⟩ := hex_start
      obtain ⟨ω, hωΩ, hω_ne, q, hq_avoid⟩ := (Finset.mem_filter.mp hs_blk).2 v_y hs_ne
      have hwalk_side : ∀ {a b : ℕ} (p : ctx.compGraph.Walk a b), (∀ x ∈ p.support, x ≠ v_y) →
          ∀ fa fb : Fin ctx.A.F, ctx.A.lab fa = some a → ctx.A.lab fb = some b →
          ctx.A.toMap.SameFaceSide [y] fa fb := by
        intro a b p
        induction p with
        | nil =>
          intro hp fa fb hfa hfb
          have hfl := Option.some.inj ((ctx.hlab_eq fa).symm.trans hfa)
          exact hside_not_vy fa fb (ctx.hAv.2.2 fa fb _ hfa hfb) (hfl ▸ hp _ (by simp))
        | @cons u w _ huw rest ih =>
          intro hp fa fb hfa hfb
          obtain ⟨_, e, _, he1, he2⟩ := huw
          have hu_ne : u ≠ v_y := hp u (List.mem_cons_self ..)
          have hfa_e : ctx.A.toMap.SameFaceSide [y] fa e :=
            hside_not_vy fa e (ctx.hAv.2.2 fa e u hfa he1)
              (Option.some.inj ((ctx.hlab_eq fa).symm.trans hfa) ▸ hu_ne)
          exact .trans _ e _ hfa_e (.trans _ (ctx.A.t0 e) _ (.rel _ _ (Or.inl (Or.inl rfl)))
            (ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (ctx.A.t0 e) fb he2 hfb))
      obtain ⟨iω, hiω, hΩi⟩ := List.mem_iff_getElem.mp hωΩ
      let w_out := ctx.A.faceStep^[iω] ctx.f_out
      have hw_out_lab : ctx.A.lab w_out = some ω := hΩi ▸ ctx.hf_out_lab ⟨iω, hiω⟩
      have hs_wout := hwalk_side q hq_avoid s w_out (ctx.hlab_eq s) hw_out_lab
      have hys_side : ctx.A.toMap.SameFaceSide [y] y s :=
        (Map.sameFace_iff_eqvGen.mp hys).mono fun _ _ h => Or.inl h
      have hwout_fout : ctx.A.toMap.SameFaceSide [y] w_out ctx.f_out :=
        (Map.sameFace_iff_eqvGen.mp (ctx.A.sameFace_faceStep_iterate ctx.f_out iω).symm).mono fun _ _ h => Or.inl h
      exact .trans _ s _ hys_side (.trans _ w_out _ hs_wout hwout_fout)
    have hfin_not_fout : ¬ ctx.A.toMap.SameFaceSide [y] ctx.f_in ctx.f_out := fun h =>
      hfin_not_y (.trans _ ctx.f_out _ h hy_fout.symm)
    -- `U := {u ∈ B_cap | u ≠ v_y ∧ ∃ w, lab w = some u ∧ SameFaceSide [y] f_in w}` contradicts `hBG.2 U`!
    let U : Finset ℕ := ctx.B_cap.filter fun u =>
      u ≠ v_y ∧ ∃ w : Fin ctx.A.F, ctx.A.lab w = some u ∧ ctx.A.toMap.SameFaceSide [y] ctx.f_in w
    have hJn_ne_vy : ctx.D.J.n ≠ v_y := fun h => by
      have hJn_C' : ctx.D.J.n ∈ ctx.D.C' :=
        (ctx.hmem_C'_iff _).mpr ⟨le_rfl, by unfold LiftInputData.baseG LiftInputData.mC; have := ctx.hC4; wr_omega⟩
      exact hno_C' y hcy (by change v_y ∈ ctx.D.C'; rw [← h]; exact hJn_C')
    have hU_ne : U.Nonempty := ⟨ctx.D.J.n, Finset.mem_filter.mpr
      ⟨(ctx.hDCS.1 _).mp ⟨ctx.f_in, ctx.hf_in⟩, hJn_ne_vy, ctx.f_in, ctx.hf_in, .refl _⟩⟩
    have hU_sub : U ⊆ ctx.B_cap := Finset.filter_subset _ _
    have hU_disj : Disjoint U ctx.D.Ω.toFinset := by
      rw [Finset.disjoint_left]
      intro ω hωU hωΩ
      obtain ⟨_, hω_ne, w, hwl, hw_side⟩ := Finset.mem_filter.mp hωU
      obtain ⟨iω, hiω, hΩi⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hωΩ)
      let w_out := ctx.A.faceStep^[iω] ctx.f_out
      have hw_out_lab : ctx.A.lab w_out = some ω := hΩi ▸ ctx.hf_out_lab ⟨iω, hiω⟩
      have hw_wout := hside_not_vy w w_out (ctx.hAv.2.2 w w_out ω hwl hw_out_lab)
        (Option.some.inj ((ctx.hlab_eq w).symm.trans hwl) ▸ hω_ne)
      have hwout_fout : ctx.A.toMap.SameFaceSide [y] w_out ctx.f_out :=
        (Map.sameFace_iff_eqvGen.mp (ctx.A.sameFace_faceStep_iterate ctx.f_out iω).symm).mono fun _ _ h => Or.inl h
      exact hfin_not_fout (.trans _ w _ hw_side (.trans _ w_out _ hw_wout hwout_fout))
    have hnbrs_sub : torsoNbrs ctx.D.G_cap_algo ctx.B_cap U ⊆ {v_y} := by
      intro x hx
      rw [Finset.mem_singleton]
      by_contra hxv
      obtain ⟨hxB, hx_notU, u, huU, hadj⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, huv, wu, hwu_lab, hwu_side⟩ := Finset.mem_filter.mp huU
      obtain ⟨e, he1, he2⟩ := ctx.D.edge_of_torso_in_Rcap ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.hDM hadj
      have hwu_e := hside_not_vy wu e (ctx.hAv.2.2 wu e u hwu_lab he1)
        (Option.some.inj ((ctx.hlab_eq wu).symm.trans hwu_lab) ▸ huv)
      exact hx_notU (Finset.mem_filter.mpr ⟨hxB, hxv, ctx.A.t0 e, he2,
        .trans _ wu _ hwu_side (.trans _ e _ hwu_e (.rel _ _ (Or.inl (Or.inl rfl))))⟩)
    have hcard4 := ctx.hBG.2 U hU_ne hU_sub hU_disj
    dsimp only [LiftInputData.S_cap_algo] at hcard4
    have hcard1 : (torsoNbrs ctx.D.G_cap_algo ctx.B_cap U).card ≤ 1 :=
      le_trans (Finset.card_le_card hnbrs_sub) (by simp)
    wr_omega
  -- Step 7: Existence of a valid BFS 3 start `(v₀, z_in)`.
  have hexists_start : ∃ v₀ z_in, ctx.D.IsBfsStart ctx.R_cap ctx.f_in v₀ z_in := by
    by_cases hΩ_onW : ∃ ω ∈ ctx.D.Ω, ctx.D.onW ctx.R_cap ctx.f_in ω
    · obtain ⟨ω, hωΩ, hωW⟩ := hΩ_onW
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hωΩ
      let z_in := ctx.A.faceStep^[i] ctx.f_out
      have hz_sf : ctx.A.SameFace ctx.f_out z_in := ctx.A.sameFace_faceStep_iterate ctx.f_out i
      exact ⟨ctx.D.Ω[i]'hi, z_in, ctx.hcomp_outer z_in hz_sf, ctx.hf_out_lab ⟨i, hi⟩, hωW,
        Or.inl ⟨List.getElem_mem hi, ctx.f_out.2, hz_sf⟩⟩
    · push Not at hΩ_onW
      let c₀ := C_D_math[0]'(by wr_omega)
      have hc₀_mem : c₀ ∈ C_D_math := List.getElem_mem _
      have hc₀_onW : ctx.D.onW ctx.R_cap ctx.f_in (LiftInputData.flagLab ctx.R_cap c₀) :=
        ⟨c₀, (hCDm_blk c₀ hc₀_mem).1, hCDm_reachIn c₀ hc₀_mem, ctx.hlab_eq c₀⟩
      have hΩ0_mem : ctx.D.Ω[0]'(by have := ctx.hΩ4; wr_omega) ∈ ctx.D.Ω := List.getElem_mem _
      obtain ⟨q, _, _⟩ := ctx.hVblk_two_conn (ctx.hΩ_sub_Vblk _ hΩ0_mem) (hCDm_blk c₀ hc₀_mem).2.1
        (show ctx.D.Ω[0]'(by have := ctx.hΩ4; wr_omega) ≠ ctx.D.nCap + 1 by
          have := ctx.hD.2.1.2.2 _ hΩ0_mem; dsimp only at this; unfold LiftInputData.nCap; wr_omega)
        (show LiftInputData.flagLab ctx.R_cap c₀ ≠ ctx.D.nCap + 1 by
          have := ctx.hR_rend.2.2.1 _ ⟨c₀, ctx.hlab_eq c₀⟩; dsimp only [LiftInputData.S_cap_algo, LiftInputData.G_cap_algo] at this; wr_omega)
      -- Take the first vertex `v₀` on `q` satisfying `onW v₀`.
      suffices h : ∀ {a b : ℕ} (p : ctx.compGraph.Walk a b),
          ¬ ctx.D.onW ctx.R_cap ctx.f_in a → ctx.D.onW ctx.R_cap ctx.f_in b →
          ∃ v₀ u : ℕ, ctx.D.onW ctx.R_cap ctx.f_in v₀ ∧ ¬ ctx.D.onW ctx.R_cap ctx.f_in u ∧
            ctx.compGraph.Adj v₀ u ∧ ctx.D.CompPathAvoidOnW ctx.R_cap ctx.f_in a u by
        obtain ⟨v₀, u, hv₀W, hu_notW, hadj, hpath⟩ := h q (hΩ_onW _ hΩ0_mem) hc₀_onW
        obtain ⟨_, z_in, hz_ce, hz1, hz2⟩ := hadj
        exact ⟨v₀, z_in, hz_ce, hz1, hv₀W, Or.inr ⟨u, hz2, hu_notW, _, hΩ0_mem, hpath⟩⟩
      intro a b p
      induction p with
      | nil => intro hna hb; exact (hna hb).elim
      | @cons x y _ hxy rest ih =>
        intro hnx hb
        by_cases hyW : ctx.D.onW ctx.R_cap ctx.f_in y
        · exact ⟨y, x, hyW, hnx, hxy.symm, .refl⟩
        · obtain ⟨v₀, u, hv₀W, hu_notW, hadj, hpath⟩ := ih hyW hb
          obtain ⟨_, e, he_ce, he1, he2⟩ := hxy
          exact ⟨v₀, u, hv₀W, hu_notW, hadj, .head ⟨hnx, hyW, e, he_ce, he1, he2⟩ hpath⟩
  -- Step 8: Correctness of `rotToReachInLoop` + `stackLoopEraseAux` from ANY `IsBfsStart v₀ z_in`.
  refine ⟨hexists_start, fun v₀ z_in hstart => ?_⟩
  obtain ⟨hz_ce, hz_lab, hv₀_onW, hstart_case⟩ := hstart
  -- 8a: `z_in` lies on the `f_out`-side of `C_D_math`.
  have hCDm_onW : ∀ c ∈ C_D_math, ctx.D.onW ctx.R_cap ctx.f_in (LiftInputData.flagLab ctx.R_cap c) :=
    fun c hc => ⟨c, (hCDm_blk c hc).1, hCDm_reachIn c hc, ctx.hlab_eq c⟩
  have hnot_onW_side : ∀ {u : ℕ}, ¬ ctx.D.onW ctx.R_cap ctx.f_in u →
      ∀ a b : Fin ctx.A.F, ctx.A.lab a = some u → ctx.A.lab b = some u →
      ctx.A.toMap.SameFaceSide C_D_math a b := by
    intro u hu a b ha hb
    apply Map.sameFaceSide_of_sameVertex_not_on_cycle ctx.hAv.1 hCDm_cyc _ (ctx.hAv.2.2 a b u ha hb)
    intro c hc hsv
    have hfl := Option.some.inj ((ctx.hlab_eq c).symm.trans ((ctx.hAv.lab_eq_of_sameVertex hsv).trans ha))
    exact hu (hfl ▸ hCDm_onW c hc)
  have hz_in_out : ctx.A.toMap.SameFaceSide C_D_math ctx.f_out z_in := by
    rcases hstart_case with ⟨_, h_out, hsf⟩ | ⟨u, ht0_lab, hu_notW, w₀, hw₀Ω, hpath⟩
    · exact (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ h => Or.inl h
    · have hw₀_notW : ¬ ctx.D.onW ctx.R_cap ctx.f_in w₀ := by
        rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨_, hhead, _⟩
        · exact hu_notW
        · exact hhead.1
      have hpath_side : ∀ {a b : ℕ}, ctx.D.CompPathAvoidOnW ctx.R_cap ctx.f_in a b →
          ¬ ctx.D.onW ctx.R_cap ctx.f_in a →
          ∀ fa fb : Fin ctx.A.F, ctx.A.lab fa = some a → ctx.A.lab fb = some b →
          ctx.A.toMap.SameFaceSide C_D_math fa fb := by
        intro a b hp
        induction hp with
        | refl => intro hna fa fb hfa hfb; exact hnot_onW_side hna fa fb hfa hfb
        | @tail p q _ hstep ih =>
          intro hna fa fb hfa hfb
          obtain ⟨hnp, hnq, e, _, he1, he2⟩ := hstep
          exact .trans _ e _ (ih hna fa e hfa he1)
            (.trans _ (ctx.A.t0 e) _ (.rel _ _ (Or.inl (Or.inl rfl))) (hnot_onW_side hnq (ctx.A.t0 e) fb he2 hfb))
      obtain ⟨i₀, hi₀, hΩi⟩ := List.mem_iff_getElem.mp hw₀Ω
      let w_out := ctx.A.faceStep^[i₀] ctx.f_out
      have hw_out_lab : ctx.A.lab w_out = some w₀ := hΩi ▸ ctx.hf_out_lab ⟨i₀, hi₀⟩
      have hfout_wout : ctx.A.toMap.SameFaceSide C_D_math ctx.f_out w_out :=
        (Map.sameFace_iff_eqvGen.mp (ctx.A.sameFace_faceStep_iterate ctx.f_out i₀)).mono fun _ _ h => Or.inl h
      exact .trans _ w_out _ hfout_wout
        (.trans _ (ctx.A.t0 z_in) _ (hpath_side hpath hw₀_notW w_out (ctx.A.t0 z_in) hw_out_lab ht0_lab)
          (.rel _ _ (Or.inl (Or.inl (ctx.hAv.1.t0_t0 z_in).symm))))
  -- 8b: `v₀` is a vertex of `C_D_math`: `∃ i₀, flagLab C_D_math[i₀] = v₀`.
  have hv₀_on_CDm : ∃ i₀ : Fin C_D_math.length, LiftInputData.flagLab ctx.R_cap C_D_math[i₀] = v₀ := by
    by_contra hnot; push Not at hnot
    obtain ⟨z_w, _, hz_w_r, hz_w_lab⟩ := hv₀_onW
    have hside_zw : ctx.A.toMap.SameFaceSide C_D_math z_w z_in := by
      apply Map.sameFaceSide_of_sameVertex_not_on_cycle ctx.hAv.1 hCDm_cyc _ (ctx.hAv.2.2 z_w z_in v₀ hz_w_lab hz_lab)
      intro c hc hsv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hfl := Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.lab_eq_of_sameVertex hsv).trans hz_w_lab))
      exact hnot ⟨i, hi⟩ hfl
    exact hCDm_sep (.trans _ z_w _ (hreachIn_to_side hz_w_r) (.trans _ z_in _ hside_zw hz_in_out.symm))
  obtain ⟨i₀, hi₀_lab⟩ := hv₀_on_CDm
  let L := C_D_math.length
  let iprev : Fin L := ⟨(i₀.1 + L - 1) % L, Nat.mod_lt _ (by wr_omega)⟩
  let c_fwd : Fin ctx.A.F := C_D_math[i₀]
  let c_bwd : Fin ctx.A.F := ctx.A.t0 C_D_math[iprev]
  have hiprev_next : (iprev.1 + 1) % L = i₀.1 := by
    dsimp only [iprev]
    rw [Nat.mod_add_mod, show i₀.1 + L - 1 + 1 = i₀.1 + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
  have hc_fwd_r : ctx.D.ReachIn ctx.R_cap ctx.f_in c_fwd := hCDm_reachIn c_fwd (List.getElem_mem i₀.2)
  have hc_bwd_r : ctx.D.ReachIn ctx.R_cap ctx.f_in c_bwd :=
    .trans _ C_D_math[iprev] _ (hCDm_reachIn _ (List.getElem_mem iprev.2)) (.rel _ _ (Or.inl (Or.inl rfl)))
  have hc_fwd_lab : ctx.A.lab c_fwd = some v₀ := hi₀_lab ▸ ctx.hlab_eq c_fwd
  have hc_bwd_lab : ctx.A.lab c_bwd = some v₀ := by
    have h1 := ctx.hAv.lab_eq_of_sameVertex (hCDm_cyc.2.2.2 iprev)
    have h2 : C_D_math[(iprev.1 + 1) % L]'(Nat.mod_lt _ (by wr_omega)) = c_fwd := by
      dsimp only [c_fwd]; simp only [Fin.getElem_fin, hiprev_next]
    exact h1.trans (h2 ▸ hc_fwd_lab)
  -- Classify all flags at `v₀` on `C_D_math`: the ONLY ones on the `f_out`-side are `t2 c_fwd` and `t2 c_bwd`.
  have hon_at_v0 : ∀ w : Fin ctx.A.F, ctx.A.lab w = some v₀ → ctx.A.toMap.OnCycle C_D_math w →
      ctx.A.toMap.SameFaceSide C_D_math ctx.f_out w → w = ctx.A.t2 c_fwd ∨ w = ctx.A.t2 c_bwd := by
    intro w hwl hon hout
    obtain ⟨c, hc, hse⟩ := hon
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with rfl | rfl | rfl | rfl
    · exact (hCDm_sep (.trans _ _ _ (hCDm_in _ (List.getElem_mem hr)) hout.symm)).elim
    · have hin' : ctx.A.toMap.SameFaceSide C_D_math ctx.f_in (ctx.A.t0 (C_D_math[r]'hr)) :=
        .trans _ (C_D_math[r]'hr) _ (hCDm_in _ (List.getElem_mem hr)) (.rel _ _ (Or.inl (Or.inl rfl)))
      exact (hCDm_sep (.trans _ _ _ hin' hout.symm)).elim
    · have hl_r : ctx.A.lab (C_D_math[r]'hr) = some v₀ := (ctx.hAv.2.1 _).2.symm.trans hwl
      have hri0 : (⟨r, hr⟩ : Fin L) = i₀ := by
        by_contra hne; exact hCDm_cyc.2.1 ⟨r, hr⟩ i₀ hne (ctx.hAv.2.2 _ _ v₀ hl_r hc_fwd_lab)
      have hr_val : r = i₀.1 := congrArg Fin.val hri0
      left; dsimp only [c_fwd]; simp only [Fin.getElem_fin, hr_val]
    · have hl_t0 : ctx.A.lab (ctx.A.t0 (C_D_math[r]'hr)) = some v₀ := by
        rw [ctx.hAv.1.t0_t2] at hwl; exact (ctx.hAv.2.1 _).2.symm.trans hwl
      let r1 : Fin L := ⟨(r + 1) % L, Nat.mod_lt _ (by wr_omega)⟩
      have hr1_i0 : r1 = i₀ := by
        by_contra hne
        exact hCDm_cyc.2.1 r1 i₀ hne ((hCDm_cyc.2.2.2 ⟨r, hr⟩).symm.trans (ctx.hAv.2.2 _ _ v₀ hl_t0 hc_fwd_lab))
      have hrip : (⟨r, hr⟩ : Fin L) = iprev := by
        have hm : (r + 1) % L = i₀.1 := congrArg Fin.val hr1_i0
        apply Fin.ext; dsimp only [iprev]
        by_cases h1 : r + 1 < L
        · rw [Nat.mod_eq_of_lt h1] at hm
          rw [show i₀.1 + L - 1 = r + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · rw [show r + 1 = L by wr_omega, Nat.mod_self] at hm
          rw [← hm, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega : L - 1 < L)]; wr_omega
      have hr_val : r = iprev.1 := congrArg Fin.val hrip
      right; dsimp only [c_bwd]; rw [ctx.hAv.1.t0_t2]; simp only [Fin.getElem_fin, hr_val]
  -- 8c: Trace `σ := M_comp.t1 ∘ M_comp.t2` from `y₀ := e_c ⟨z_in, hz_ce⟩`.
  let σ : Fin M_comp.F → Fin M_comp.F := M_comp.t1 ∘ M_comp.t2
  let y₀ : Fin M_comp.F := e_c ⟨z_in, hz_ce⟩
  have hiter_rot : ∀ k : ℕ, (t1C ∘ ctx.A.t2)^[k] z_in = (e_c.symm (σ^[k] y₀)).1 := by
    intro k; induction k with
    | zero => simp [y₀]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      let zk := e_c.symm (σ^[k] y₀)
      let zk2 : {w : Fin ctx.A.F // ctx.D.isCompEdge ctx.R_cap w} :=
        ⟨ctx.A.t2 zk.1, (ctx.hcomp_se (ctx.A.sameEdge_t2 zk.1)).mp zk.2⟩
      have ht2_e : M_comp.t2 (σ^[k] y₀) = e_c zk2 := by
        apply e_c.symm.injective; apply Subtype.ext; rw [ht2_symm, Equiv.symm_apply_apply]
      change t1C zk2.1 = (e_c.symm (M_comp.t1 (M_comp.t2 (σ^[k] y₀)))).1
      rw [ht2_e, ht1C_eq zk2]
  have hy_lab : ∀ k : ℕ, ctx.A.lab (e_c.symm (σ^[k] y₀)).1 = some v₀ := by
    intro k; induction k with
    | zero => simpa [y₀] using hz_lab
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 : M_comp.lab (M_comp.t1 (M_comp.t2 (σ^[k] y₀))) = M_comp.lab (σ^[k] y₀) :=
        (hMcv.2.1 _).1.trans (hMcv.2.1 _).2
      rw [← Equiv.apply_symm_apply e_c (M_comp.t1 _), hlab_c,
        ← Equiv.apply_symm_apply e_c (σ^[k] y₀), hlab_c] at h1
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans ih
  have hcomp_to_side : ∀ a b, Relation.EqvGen (ctx.A.toMap.faceStepOff (ctx.D.isCompEdge ctx.R_cap)) a b →
      ctx.A.toMap.SameFaceSide C_D_math a b := fun _ _ h =>
    h.mono fun _ _ hs => hs.imp id fun ⟨h1, h2⟩ =>
      ⟨h1, fun ⟨c, hc, hse⟩ => h2 ((ctx.hcomp_se hse).mp (hCDm_blk c hc).1)⟩
  have hstep_out : ∀ k, ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (e_c.symm (σ^[k] y₀)).1 →
      ¬ ctx.D.ReachIn ctx.R_cap ctx.f_in (ctx.A.t2 (e_c.symm (σ^[k] y₀)).1) →
      ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (ctx.A.t2 (e_c.symm (σ^[k] y₀)).1) ∧
      ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (e_c.symm (σ^[k + 1] y₀)).1 := by
    intro k hk_out hnr
    wr_set wk := (e_c.symm (σ^[k] y₀)).1
    have hnot_on : ¬ ctx.A.toMap.OnCycle C_D_math wk := by
      intro hon
      rcases hon_at_v0 wk (hy_lab k) hon hk_out with h1 | h2
      · rw [h1, ctx.hAv.1.t2_t2] at hnr; exact hnr hc_fwd_r
      · rw [h2, ctx.hAv.1.t2_t2] at hnr; exact hnr hc_bwd_r
    have ht2_out : ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (ctx.A.t2 wk) :=
      .trans _ wk _ hk_out (.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
    have ht2_e : (e_c.symm (M_comp.t2 (σ^[k] y₀))).1 = ctx.A.t2 wk := ht2_symm (σ^[k] y₀)
    have hrot_out : ctx.A.toMap.SameFaceSide C_D_math (ctx.A.t2 wk) (e_c.symm (σ^[k + 1] y₀)).1 := by
      rw [Function.iterate_succ_apply']
      have h1 := hcomp_to_side _ _ (hrot_faceStepOff (e_c.symm (M_comp.t2 (σ^[k] y₀))))
      change ctx.A.toMap.SameFaceSide C_D_math (ctx.A.t2 wk) (e_c.symm (M_comp.t1 (M_comp.t2 (σ^[k] y₀)))).1
      simpa [ht2_e] using h1
    exact ⟨ht2_out, .trans _ (ctx.A.t2 wk) _ ht2_out hrot_out⟩
  have hex_hit : ∃ k : ℕ, ctx.D.ReachIn ctx.R_cap ctx.f_in (ctx.A.t2 (e_c.symm (σ^[k] y₀)).1) := by
    by_contra hnone; push Not at hnone
    have hall_out : ∀ k, ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (e_c.symm (σ^[k] y₀)).1 ∧
        ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (e_c.symm (M_comp.t2 (σ^[k] y₀))).1 := by
      intro k
      have h1 : ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (e_c.symm (σ^[k] y₀)).1 := by
        induction k with
        | zero => simpa [y₀] using hz_in_out
        | succ k ih => exact (hstep_out k ih (hnone k)).2
      exact ⟨h1, by rw [ht2_symm]; exact (hstep_out k h1 (hnone k)).1⟩
    -- Every `x` with `M_comp.SameVertex y₀ x` equals `σ^[k] y₀` or `M_comp.t2 (σ^[k] y₀)`.
    have hbij_σ : Function.Bijective σ :=
      hMcv.1.t1_involutive.bijective.comp hMcv.1.t2_involutive.bijective
    let permσ : Equiv.Perm (Fin M_comp.F) := Equiv.ofBijective σ hbij_σ
    have hσ_ord : 0 < orderOf permσ := orderOf_pos permσ
    have hσ_per : ∀ x : Fin M_comp.F, σ^[orderOf permσ] x = x := fun x => by
      change permσ^[orderOf permσ] x = x; rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
    have hin_orb : ∀ x : Fin M_comp.F, M_comp.SameVertex y₀ x →
        ∃ k, x = σ^[k] y₀ ∨ x = M_comp.t2 (σ^[k] y₀) := by
      intro x hsv
      have hv_symm : ∀ a b : Fin M_comp.F, M_comp.vStep a b → M_comp.vStep b a := fun a b h => by
        rcases h with rfl | rfl
        · exact Or.inl (hMcv.1.t1_t1 a).symm
        · exact Or.inr (hMcv.1.t2_t2 a).symm
      have hv_rev : ∀ {a b}, Relation.ReflTransGen M_comp.vStep a b → Relation.ReflTransGen M_comp.vStep b a := by
        intro a b h; induction h with
        | refl => exact .refl
        | tail _ hs ih => exact .head (hv_symm _ _ hs) ih
      have hrt : Relation.ReflTransGen M_comp.vStep y₀ x := by
        have hconv : ∀ a b, Relation.EqvGen M_comp.vStep a b → Relation.ReflTransGen M_comp.vStep a b := by
          intro a b h; induction h with
          | refl _ => exact .refl
          | rel _ _ hr => exact .single hr
          | symm _ _ _ ih => exact hv_rev ih
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        exact hconv y₀ x (Map.sameVertex_iff_eqvGen.mp hsv)
      clear hsv
      induction hrt with
      | refl => exact ⟨0, Or.inl rfl⟩
      | @tail a b _ hab ih =>
        obtain ⟨k, rfl | rfl⟩ := ih
        · rcases hab with rfl | rfl
          · refine ⟨k + orderOf permσ - 1, Or.inr ?_⟩
            have h1 : σ (M_comp.t2 (M_comp.t1 (σ^[k] y₀))) = σ^[k] y₀ := by
              change M_comp.t1 (M_comp.t2 (M_comp.t2 (M_comp.t1 (σ^[k] y₀)))) = σ^[k] y₀
              rw [hMcv.1.t2_t2, hMcv.1.t1_t1]
            have h2 : σ^[k + orderOf permσ] y₀ = σ^[k] y₀ := by
              rw [Function.iterate_add_apply, hσ_per]
            have h3 : σ (σ^[k + orderOf permσ - 1] y₀) = σ (M_comp.t2 (M_comp.t1 (σ^[k] y₀))) := by
              rw [← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one,
                show k + orderOf permσ - 1 + 1 = k + orderOf permσ by wr_omega, h2, h1]
            have h4 := hbij_σ.1 h3
            rw [h4, hMcv.1.t2_t2]
          · exact ⟨k, Or.inr rfl⟩
        · rcases hab with rfl | rfl
          · exact ⟨k + 1, Or.inl (Function.iterate_succ_apply' σ k y₀).symm⟩
          · exact ⟨k, Or.inl (hMcv.1.t2_t2 _)⟩
    let cf_e : Fin M_comp.F := e_c ⟨c_fwd, (hCDm_blk c_fwd (List.getElem_mem i₀.2)).1⟩
    have hsv_cf : M_comp.SameVertex y₀ cf_e :=
      hMcv.2.2 y₀ cf_e v₀ (by rw [hlab_c]; exact hz_lab) (by rw [hlab_c]; exact hc_fwd_lab)
    obtain ⟨k, hcf | hcf⟩ := hin_orb cf_e hsv_cf
    · have hout := hcf ▸ (hall_out k).1
      simp only [cf_e, Equiv.symm_apply_apply] at hout
      exact hCDm_sep (.trans _ c_fwd _ (hCDm_in c_fwd (List.getElem_mem i₀.2)) hout.symm)
    · have hout := hcf ▸ (hall_out k).2
      simp only [cf_e, Equiv.symm_apply_apply] at hout
      exact hCDm_sep (.trans _ c_fwd _ (hCDm_in c_fwd (List.getElem_mem i₀.2)) hout.symm)
  let k_min := Nat.find hex_hit
  have hk_hit : ctx.D.ReachIn ctx.R_cap ctx.f_in (ctx.A.t2 (e_c.symm (σ^[k_min] y₀)).1) := Nat.find_spec hex_hit
  have hk_min : ∀ i < k_min, ¬ ctx.D.ReachIn ctx.R_cap ctx.f_in (ctx.A.t2 (e_c.symm (σ^[i] y₀)).1) :=
    fun i hi => Nat.find_min hex_hit hi
  have hk_lt : k_min < ctx.A.F := by
    have hbij_σ : Function.Bijective σ :=
      hMcv.1.t1_involutive.bijective.comp hMcv.1.t2_involutive.bijective
    let permσ : Equiv.Perm (Fin M_comp.F) := Equiv.ofBijective σ hbij_σ
    let P := Function.minimalPeriod permσ y₀
    have hPpos : 0 < P := Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf permσ, orderOf_pos permσ, by
      show permσ^[orderOf permσ] y₀ = y₀; rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
    have hP_le : P ≤ M_comp.F := by
      have hinj : Function.Injective (fun i : Fin P => permσ^[i.1] y₀) := by
        intro a b hab
        wlog hlt : a.1 < b.1 generalizing a b
        · by_cases heq : a = b; · exact heq
          exact (this hab.symm (by wr_omega)).symm
        exfalso
        have hiter_eq : permσ^[b.1 - a.1] y₀ = y₀ := by
          apply permσ.injective.iterate a.1
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by wr_omega)]; exact hab.symm
        have hle := Nat.le_of_dvd (by wr_omega : 0 < b.1 - a.1) (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hiter_eq)
        have := b.2; wr_omega
      simpa using Fintype.card_le_of_injective _ hinj
    have hk_lt_P : k_min < P := by
      by_contra hge
      have hmod : σ^[k_min] y₀ = σ^[k_min % P] y₀ := by
        have hmul : ∀ q, permσ^[P * q] y₀ = y₀ := by
          intro q; induction q with
          | zero => rfl
          | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq]; exact Function.iterate_minimalPeriod
        change permσ^[k_min] y₀ = permσ^[k_min % P] y₀
        conv_lhs => rw [← Nat.div_add_mod k_min P, add_comm]
        rw [Function.iterate_add_apply, hmul]
      exact hk_min (k_min % P) (lt_of_lt_of_le (Nat.mod_lt k_min hPpos) (by wr_omega)) (hmod ▸ hk_hit)
    wr_omega
  have ha_eq : LiftInputData.rotToReachInLoop ctx.A.toMap t1C inR ctx.A.F z_in =
      ctx.A.t2 (e_c.symm (σ^[k_min] y₀)).1 := by
    rw [rotToReachInLoop_eq ctx.A.toMap t1C inR k_min ctx.A.F z_in hk_lt
      (fun i hi => by rw [hiter_rot i]; exact Bool.eq_false_iff.mpr (fun ht => hk_min i hi ((hinR _).mp ht)))
      (by rw [hiter_rot k_min]; exact (hinR _).mpr hk_hit), hiter_rot k_min]
  -- Show `w_kmin` is on the `f_out`-side, hence `a = c_fwd ∨ a = c_bwd`.
  have hw_kmin_out : ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (e_c.symm (σ^[k_min] y₀)).1 := by
    suffices h : ∀ m ≤ k_min, ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (e_c.symm (σ^[m] y₀)).1 from h k_min le_rfl
    intro m; induction m with
    | zero => intro _; simpa [y₀] using hz_in_out
    | succ m ih => intro hm; exact (hstep_out m (ih (by wr_omega)) (hk_min m (by wr_omega))).2
  have ha_cases : ctx.A.t2 (e_c.symm (σ^[k_min] y₀)).1 = c_fwd ∨
      ctx.A.t2 (e_c.symm (σ^[k_min] y₀)).1 = c_bwd := by
    wr_set wk := (e_c.symm (σ^[k_min] y₀)).1
    have hon : ctx.A.toMap.OnCycle C_D_math wk := by
      by_contra hnot
      have ht2_out : ctx.A.toMap.SameFaceSide C_D_math ctx.f_out (ctx.A.t2 wk) :=
        .trans _ wk _ hw_kmin_out (.rel _ _ (Or.inr ⟨rfl, hnot⟩))
      exact hCDm_sep (.trans _ (ctx.A.t2 wk) _ (hreachIn_to_side hk_hit) ht2_out.symm)
    rcases hon_at_v0 wk (hy_lab k_min) hon hw_kmin_out with h1 | h2
    · left; rw [h1, ctx.hAv.1.t2_t2]
    · right; rw [h2, ctx.hAv.1.t2_t2]
  -- 8d: Helper to package `AlgoCycleValid` for any `C_S` sharing `OnCycle` / `SameFaceSide` with `C_D_math`.
  have hbuild_valid : ∀ (C_S : List (Fin ctx.A.F)),
      ctx.A.toMap.IsCycle C_S → 2 ≤ C_S.length →
      (∀ c ∈ C_S, ctx.keep_blk c) →
      (∀ c ∈ C_S, ctx.A.toMap.SameFaceSide C_S ctx.f_in c) →
      (∀ c ∈ C_S, ctx.A.toMap.SameFaceSide C_S ctx.f_out (ctx.A.t2 c)) →
      ¬ ctx.A.toMap.SameFaceSide C_S ctx.f_in ctx.f_out →
      (∀ a b, ctx.A.toMap.SameFaceSide C_S a b ↔ ctx.A.toMap.SameFaceSide C_D_math a b) →
      (∀ c ∈ C_S, ∃ w : Fin ctx.A.F, ∃ m, ctx.A.SameFace c w ∧ ctx.A.lab w = some m ∧
        ctx.D.isMarkAlgo ctx.R_cap m = true) →
      ctx.D.AlgoCycleValid ctx.R_cap ctx.f_in C_S (C_S.map (LiftInputData.flagLab ctx.R_cap)) := by
    intro C_S hCS_cyc hCS_len hCS_blk hCS_in hCS_out hCS_sep hCS_side hCS_mark
    refine ⟨hCS_cyc, hCS_len, fun c hc => (hCS_blk c hc).1, rfl, ?_, hCS_in,
      ⟨ctx.f_out.2, hCS_out⟩, ⟨ctx.f_out.2, hCS_sep⟩, ?_, ?_, hCS_mark, ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hi' : i < C_S.length := by simpa [List.length_map] using hi
      have hj' : j < C_S.length := by simpa [List.length_map] using hj
      simp only [List.getElem_map] at hij
      by_contra hne
      have hne' : (⟨i, hi'⟩ : Fin C_S.length) ≠ ⟨j, hj'⟩ := fun h => hne (Fin.ext (Fin.mk.inj h))
      exact hCS_cyc.2.1 ⟨i, hi'⟩ ⟨j, hj'⟩ hne'
        (ctx.hAv.2.2 _ _ _ (ctx.hlab_eq _) (hij ▸ ctx.hlab_eq _))
    · intro m hm z hlz hno
      have hmB : m ∈ ctx.B_cap := (ctx.hDCS.1 m).mp ⟨z, hlz⟩
      by_cases hmC' : m ∈ ctx.D.C'
      · exact (hCS_side _ _).mpr (hreachIn_to_side (ctx.hC'_in_reachIn
          (Option.some.inj ((ctx.hlab_eq z).symm.trans hlz) ▸ hmC')))
      · exact (hCS_side _ _).mpr (hreachIn_to_side
          (ctx.hmark_non_outer_in_reachIn hmB hmC' hm hlz (hno ctx.f_out.2)))
    · intro z hz
      exact (hCS_side _ _).mpr (hreachIn_to_side (ctx.hC'_in_reachIn ((ctx.hmem_C'_iff _).mpr hz)))
    · intro v hv hvC'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
      exact ctx.hC'_not_comp ((ctx.hmem_C'_iff _).mpr hvC') (hCS_blk c hc).1
    · intro v hv hmv
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
      rcases (hCS_blk c hc).1.1 with hout | ⟨_, hnm, _, _, _⟩
      · obtain ⟨_, w, hsf, hse⟩ := hout
        rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with rfl | rfl | rfl | rfl
        · exact ctx.hf_out_lab_mem_Ω hsf
        · exact ctx.hf_out_lab_mem_Ω (hsf.trans (ctx.A.sameFace_t0 w))
        · have hl := Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 w).2.trans (ctx.hlab_eq w)))
          rw [hl]; exact ctx.hf_out_lab_mem_Ω hsf
        · have hl : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (ctx.A.t2 w)) =
              LiftInputData.flagLab ctx.R_cap (ctx.A.t0 w) := by
            rw [ctx.hAv.1.t0_t2]
            exact Option.some.inj ((ctx.hlab_eq _).symm.trans ((ctx.hAv.2.1 _).2.trans (ctx.hlab_eq _)))
          rw [hl]; exact ctx.hf_out_lab_mem_Ω (hsf.trans (ctx.A.sameFace_t0 w))
      · rw [hmv] at hnm; cases hnm
  -- Finish the two cases `a = c_fwd` and `a = c_bwd`!
  dsimp only
  rw [ha_eq]
  rcases ha_cases with hfwd | hbwd
  · rw [hfwd]
    let C_S := C_D_math.rotate i₀.1
    obtain ⟨hCS_cyc, hCS_len, hCS_on, hCS_side⟩ := ctx.isCycle_rotate hCDm_cyc i₀.1
    have hCS_mem : ∀ c, c ∈ C_S ↔ c ∈ C_D_math := fun c => List.mem_rotate
    have hCS_pos : 0 < C_S.length := by rw [hCS_len]; wr_omega
    have hCS0 : C_S[0]'hCS_pos = c_fwd := by
      simp only [C_S, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt i₀.2, c_fwd, Fin.getElem_fin]
    have hCS0_lab : LiftInputData.flagLab ctx.R_cap (C_S[0]'hCS_pos) = v₀ := by
      rw [hCS0]; exact hi₀_lab
    have hres := hspine_of_CS C_S hCS_cyc (by rw [hCS_len]; wr_omega)
      (fun c hc => hCDm_blk c ((hCS_mem c).mp hc))
      (fun c hc => (hCS_side _ _).mpr (hCDm_in c ((hCS_mem c).mp hc)))
      (fun c hc => (hCS_side _ _).mpr (hCDm_out c ((hCS_mem c).mp hc)))
      (fun h => hCDm_sep ((hCS_side _ _).mp h))
      (fun z hzk hno => (hCS_side _ _).mpr (hCDm_blk_out z hzk (fun h => hno ((hCS_on z).mpr h))))
    rw [hCS0, hi₀_lab] at hres
    rw [hres, List.map_map, List.map_map]
    simpa [Function.comp_def] using hbuild_valid C_S hCS_cyc (by rw [hCS_len]; wr_omega)
      (fun c hc => hCDm_blk c ((hCS_mem c).mp hc))
      (fun c hc => (hCS_side _ _).mpr (hCDm_in c ((hCS_mem c).mp hc)))
      (fun c hc => (hCS_side _ _).mpr (hCDm_out c ((hCS_mem c).mp hc)))
      (fun h => hCDm_sep ((hCS_side _ _).mp h))
      hCS_side
      (fun c hc => hCDm_inside_mark c ((hCS_mem c).mp hc))
  · rw [hbwd]
    let C_rev := C_D_math.reverse.map ctx.A.t0
    obtain ⟨hrev_cyc, hrev_len, hrev_on, hrev_side⟩ := ctx.isCycle_reverse_t0 hCDm_cyc
    let j₀ := L - 1 - iprev.1
    let C_S := C_rev.rotate j₀
    obtain ⟨hCS_cyc, hCS_len, hCS_on, hCS_side0⟩ := ctx.isCycle_rotate hrev_cyc j₀
    have hCS_side : ∀ a b, ctx.A.toMap.SameFaceSide C_S a b ↔ ctx.A.toMap.SameFaceSide C_D_math a b :=
      fun a b => (hCS_side0 a b).trans (hrev_side a b)
    have hCS_on_CD : ∀ z, ctx.A.toMap.OnCycle C_S z ↔ ctx.A.toMap.OnCycle C_D_math z :=
      fun z => (hCS_on z).trans (hrev_on z)
    have hCS_mem : ∀ c, c ∈ C_S → ∃ c' ∈ C_D_math, c = ctx.A.t0 c' := fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_rotate.mp hc)
      exact ⟨c', List.mem_reverse.mp hc', rfl⟩
    have hCS_pos : 0 < C_S.length := by rw [hCS_len, hrev_len]; wr_omega
    have hCS0 : C_S[0]'hCS_pos = c_bwd := by
      have hj₀_lt : j₀ < C_rev.length := by rw [hrev_len]; wr_omega
      simp only [C_S, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hj₀_lt]
      simp only [C_rev, List.getElem_map, List.getElem_reverse]
      have hidx : C_D_math.length - 1 - j₀ = iprev.1 := by dsimp only [j₀, L]; wr_omega
      simp only [hidx, c_bwd, Fin.getElem_fin]
    have hCS0_lab : LiftInputData.flagLab ctx.R_cap c_bwd = v₀ :=
      Option.some.inj ((ctx.hlab_eq c_bwd).symm.trans hc_bwd_lab)
    have hCS_blk : ∀ c ∈ C_S, ctx.keep_blk c := fun c hc => by
      obtain ⟨c', hc', rfl⟩ := hCS_mem c hc
      exact (ctx.hkeep_blk_se (ctx.A.sameEdge_t0 c')).mp (hCDm_blk c' hc')
    have hCS_in : ∀ c ∈ C_S, ctx.A.toMap.SameFaceSide C_S ctx.f_in c := fun c hc => by
      obtain ⟨c', hc', rfl⟩ := hCS_mem c hc
      exact (hCS_side _ _).mpr (.trans _ c' _ (hCDm_in c' hc') (.rel _ _ (Or.inl (Or.inl rfl))))
    have hCS_out : ∀ c ∈ C_S, ctx.A.toMap.SameFaceSide C_S ctx.f_out (ctx.A.t2 c) := fun c hc => by
      obtain ⟨c', hc', rfl⟩ := hCS_mem c hc
      rw [← ctx.hAv.1.t0_t2]
      exact (hCS_side _ _).mpr (.trans _ (ctx.A.t2 c') _ (hCDm_out c' hc') (.rel _ _ (Or.inl (Or.inl rfl))))
    have hCS_mark : ∀ c ∈ C_S, ∃ w : Fin ctx.A.F, ∃ m, ctx.A.SameFace c w ∧
        ctx.A.lab w = some m ∧ ctx.D.isMarkAlgo ctx.R_cap m = true := fun c hc => by
      obtain ⟨c', hc', rfl⟩ := hCS_mem c hc
      obtain ⟨w, m, hsf, hwl, hm⟩ := hCDm_inside_mark c' hc'
      exact ⟨w, m, (ctx.A.sameFace_t0 c').symm.trans hsf, hwl, hm⟩
    have hres := hspine_of_CS C_S hCS_cyc (by rw [hCS_len, hrev_len]; wr_omega) hCS_blk hCS_in hCS_out
      (fun h => hCDm_sep ((hCS_side _ _).mp h))
      (fun z hzk hno => (hCS_side _ _).mpr (hCDm_blk_out z hzk (fun h => hno ((hCS_on_CD z).mpr h))))
    rw [hCS0, hCS0_lab] at hres
    rw [hres, List.map_map, List.map_map]
    simpa [Function.comp_def] using hbuild_valid C_S hCS_cyc (by rw [hCS_len, hrev_len]; wr_omega) hCS_blk hCS_in hCS_out
      (fun h => hCDm_sep ((hCS_side _ _).mp h)) hCS_side hCS_mark

end Phase23Ctx

/-! ## Section 5: Public exports -/

public section

/-- There exists a flag `f_in` of `R_cap.map` labelled by `D.J.n ∈ D.C'`. -/
theorem LiftInputData.exists_f_in_cap (D : LiftInputData) (hD : D.IsValid)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap) :
    ∃ f_in : Fin R_cap.map.F, R_cap.map.lab f_in = some D.J.n := by
  have hmC : 4 ≤ D.mC := (D.four_le_Ω_and_C hD).2
  have hJn_B : D.J.n ∈ B_cap := (D.disk_bag_transport hD hBG).2.2.2.2.2.1 D.J.n
    (by simp only [LiftInputData.C', List.mem_map, List.mem_range]; exact ⟨0, by wr_omega, by wr_omega⟩)
  exact (hDCS.1 D.J.n).mpr hJn_B

/-- **Phase 2 & 3 cycle-extraction correctness (Lemma 8.7, Steps 4–6):**
Given a valid `LiftInputData` `D`, a `Disk` output `(B_cap, R_cap)` satisfying `DiskBagGuarantees`,
`IsRendition`, `DiskCellStructure`, and `IsDiskMap`, a flag `f_in` at `D.J.n`, and boolean tables
`keep` (deciding `isCompEdge`) and `inR` (deciding `ReachIn f_in`), there exists a valid BFS 3
start `(v₀, z_in)` (`IsBfsStart`), and from ANY such start pair `(v₀, z_in)`, `rotToReachInLoop`
followed by `stackLoopEraseAux` (both bounded by `R_cap.map.F` steps) produces `(C_D, D_algo)`
satisfying `AlgoCycleValid`. -/
theorem LiftInputData.algoCycle_correct (D : LiftInputData) (hD : D.IsValid)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    (hR_rend : R_cap.IsRendition D.S_cap_algo)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap)
    (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    (f_in : Fin R_cap.map.F) (hf_in : R_cap.map.lab f_in = some D.J.n)
    (keep : Fin R_cap.map.F → Bool) (hkeep : ∀ z, keep z = true ↔ D.isCompEdge R_cap z)
    (inR : Fin R_cap.map.F → Bool) (hinR : ∀ z, inR z = true ↔ D.ReachIn R_cap f_in z) :
    let t1C : Fin R_cap.map.F → Fin R_cap.map.F := fun z =>
      LiftInputData.t1CompLoop R_cap.map.toMap keep R_cap.map.F (R_cap.map.t1 z)
    (∃ v₀ z_in, D.IsBfsStart R_cap f_in v₀ z_in) ∧
    (∀ v₀ z_in, D.IsBfsStart R_cap f_in v₀ z_in →
      let a := LiftInputData.rotToReachInLoop R_cap.map.toMap t1C inR R_cap.map.F z_in
      let res := LiftInputData.stackLoopEraseAux R_cap.map.F (fun z => t1C (R_cap.map.t0 z))
        (LiftInputData.flagLab R_cap) v₀ R_cap.map.F a []
      D.AlgoCycleValid R_cap f_in (res.map Prod.fst) (res.map Prod.snd)) :=
  let ctx : Phase23Ctx := ⟨D, hD, B_cap, R_cap, hBG, hR_rend, hDCS, hDM, f_in, hf_in⟩
  ctx.extract_cycle_spec keep hkeep inR hinR

end

end MinorDecomp
