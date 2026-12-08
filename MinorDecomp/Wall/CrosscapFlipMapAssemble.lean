module

public import MinorDecomp.Wall.CrosscapFlipDiv
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions: assembling `M_flip`

Given `ctx : FlipRectsCtx`, `dX : RecDivDataX hs18 ctx`, and `dY : RecDivDataY hs18 ctx`, this file
assembles the flip-cylinder sphere map `M_flip`:
1. Build the subdivided cube skeleton `M_skel` (`cubeSkeleton_exists`) with 6 simple faces
   `f_out, f_center, f_RecX, f_GapR, f_RecY, f_GapL` and the 6-face cover.
2. Paste `ccMRecX ctx` into `f_RecX` and `ccMRecY ctx` into `f_RecY` via
   `NodeMap.pasteSimpleFace_by_faceLabs`.
3. Split `f_GapL` and `f_GapR` along the 16 nested rung pairs via `addLadderRungs_full` (`k = 16`),
   producing `stripL, stripR : Fin 17 → Fin M_flip.F` and `rungChordL, rungChordR : Fin 16 → Fin M_flip.F`.
4. Define the 16 base cycles `Γ_base m` (`m : Fin 16`) and prove the unified `InDisk m`
   invariant characterizing `M_flip.SameFaceSide (Γ_base m) z f_center` across all 6 face regions,
   yielding separation (`f_out` vs `f_center`), nesting (`m₁ < m₂`), and exact
   `InDiskX`/`InDiskY`/`stripL`/`stripR` equivalence.
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. Auxiliary map-pasting and label-matching helpers -/

section AssembleHelpers

/-- `IsSimpleFace` transfers across `SameFace`. -/
public lemma cc_isSimpleFace_of_sameFace {M : NodeMap} (hM : M.IsValid) {f g : Fin M.F}
    (hSf : M.IsSimpleFace f) (hfg : M.SameFace f g) : M.IsSimpleFace g := by
  rcases hM.1.sameFace_iff_orbits.mp hfg with ho1 | ho2
  · obtain ⟨shift, _, rfl⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit ho1
    exact isSimpleFace_rotate_cc hM hSf shift
  · have ho1 : M.SameFaceOrbit f (M.t0 g) := hM.1.sameFaceOrbit_t0_iff.mp ho2
    obtain ⟨shift, _, hsheq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit ho1
    have hg : g = M.t1 (M.faceStep^[shift + 1] f) := by
      rw [Function.iterate_succ_apply']
      change g = M.t1 (M.t1 (M.t0 (M.faceStep^[shift] f)))
      rw [hM.1.t1_t1, hsheq, hM.1.t0_t0]
    rw [hg]
    exact (isSimpleFace_t1_and_faceLabs hM (isSimpleFace_rotate_cc hM hSf (shift + 1))).1

/-- Every flag of `M₁.pasteFace M₂ x₁ x₂` is either `pasteInL a ha` or `pasteInR b hb`. -/
private lemma cc_pasteFace_cases {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) (z : Fin (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).F) :
    (∃ (a : Fin M₁.F) (ha : ¬ M₁.SameFace x₁ a), z = Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ a ha) ∨
    (∃ (b : Fin M₂.F) (hb : ¬ M₂.SameFace x₂ b), z = Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ b hb) := by
  cases heq : (Map.pasteEquiv M₁ M₂ x₁ x₂) z with
  | inl a =>
    left; refine ⟨a.1, a.2, ?_⟩
    rw [Map.pasteInL_eq]; exact ((Map.pasteEquiv M₁ M₂ x₁ x₂).symm_apply_apply z).symm.trans (congrArg _ heq)
  | inr b =>
    right; refine ⟨b.1, b.2, ?_⟩
    rw [Map.pasteInR_eq]; exact ((Map.pasteEquiv M₁ M₂ x₁ x₂).symm_apply_apply z).symm.trans (congrArg _ heq)

/-- `pasteInL` and `pasteInR` preserve `AppearsAround` on untouched faces. -/
private lemma cc_pasteInL_appearsAround {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    {f : Fin M₁.F} (hf : ¬ M₁.SameFace x₁ f) {ω : List ℕ} (happ : M₁.AppearsAround f ω) :
    (M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂).AppearsAround
      (Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ f hf) ω := by
  let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
  let inL := Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := happ
  have hr : ¬ M₁.SameFace x₁ r := fun h => hf (h.trans hfr.symm)
  have hiter : ∀ n, P.faceStep^[n] (inL r hr) =
      inL (M₁.faceStep^[n] r) (fun h => hr (h.trans (M₁.toMap.sameFace_faceStep_iterate r n).symm)) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Map.pasteFace_faceStep_L]
      dsimp only [inL]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
      congr 1; exact congrArg Sum.inl (Subtype.ext (Function.iterate_succ_apply' M₁.faceStep n r).symm)
  have hfl : P.faceLength (inL r hr) = M₁.faceLength r := by
    unfold Map.faceLength; rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n; change P.faceStep^[n] (inL r hr) = inL r hr ↔ M₁.faceStep^[n] r = r
    rw [hiter n]
    refine ⟨fun h => ?_, fun h => by
      dsimp only [inL]; rw [Map.pasteInL_eq, Map.pasteInL_eq]; congr 1; exact congrArg Sum.inl (Subtype.ext h)⟩
    dsimp only [inL] at h; rw [Map.pasteInL_eq, Map.pasteInL_eq] at h
    exact congrArg Subtype.val (Sum.inl.inj ((Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂).symm.injective h))
  have hsf : P.SameFace (inL f hf) (inL r hr) :=
    (pasteFace_sameFace_characterization h1.1 h2.1 hL hS₂).1 f hf r hr |>.mpr hfr
  refine ⟨inL r hr, hsf, pos, hsm, fun i => hfl.symm ▸ hlt i, fun i => ?_⟩
  rw [hiter (pos i)]
  have hlb : ∀ z hz, P.lab (inL z hz) = M₁.lab z := fun z hz => by
    dsimp only [P, inL, NodeMap.pasteSimpleFace]; rw [Map.pasteInL_eq]; simp
  exact (hlb _ _).trans (hlab i)

private lemma cc_pasteInR_appearsAround {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    {f : Fin M₂.F} (hf : ¬ M₂.SameFace x₂ f) {ω : List ℕ} (happ : M₂.AppearsAround f ω) :
    (M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂).AppearsAround
      (Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ f hf) ω := by
  let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
  let inR := Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := happ
  have hr : ¬ M₂.SameFace x₂ r := fun h => hf (h.trans hfr.symm)
  have hstep : ∀ z hz, P.faceStep (inR z hz) =
      inR (M₂.faceStep z) (fun h => hz (h.trans (M₂.toMap.sameFace_faceStep z).symm)) := fun z hz => by
    unfold Map.faceStep; rw [Map.pasteFace_t0_R, Map.pasteFace_t1_R]
  have hiter : ∀ n, P.faceStep^[n] (inR r hr) =
      inR (M₂.faceStep^[n] r) (fun h => hr (h.trans (M₂.toMap.sameFace_faceStep_iterate r n).symm)) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstep]
      dsimp only [inR]; rw [Map.pasteInR_eq, Map.pasteInR_eq]
      congr 1; exact congrArg Sum.inr (Subtype.ext (Function.iterate_succ_apply' M₂.faceStep n r).symm)
  have hfl : P.faceLength (inR r hr) = M₂.faceLength r := by
    unfold Map.faceLength; rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n; change P.faceStep^[n] (inR r hr) = inR r hr ↔ M₂.faceStep^[n] r = r
    rw [hiter n]
    refine ⟨fun h => ?_, fun h => by
      dsimp only [inR]; rw [Map.pasteInR_eq, Map.pasteInR_eq]; congr 1; exact congrArg Sum.inr (Subtype.ext h)⟩
    dsimp only [inR] at h; rw [Map.pasteInR_eq, Map.pasteInR_eq] at h
    exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂).symm.injective h))
  have hsf : P.SameFace (inR f hf) (inR r hr) :=
    (pasteFace_sameFace_characterization h1.1 h2.1 hL hS₂).2.1 f hf r hr |>.mpr hfr
  refine ⟨inR r hr, hsf, pos, hsm, fun i => hfl.symm ▸ hlt i, fun i => ?_⟩
  rw [hiter (pos i)]
  have hlb : ∀ z hz, P.lab (inR z hz) = M₂.lab z := fun z hz => by
    dsimp only [P, inR, NodeMap.pasteSimpleFace]; rw [Map.pasteInR_eq]; simp
  exact (hlb _ _).trans (hlab i)

/-- For `pasteFace`, if `a, b` are interior flags of `M₂` (both sides off `x₂`), then
`P.SameEdge (inR a) (inR b) ↔ M₂.SameEdge a b`. -/
private lemma cc_pasteInR_sameEdge_int {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) (hP : (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).IsClosed)
    {a b : Fin M₂.F} (ha : ¬ M₂.SameFace x₂ a) (hb : ¬ M₂.SameFace x₂ b)
    (ha2 : ¬ M₂.SameFace x₂ (M₂.t2 a)) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).SameEdge
      (Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ a ha)
      (Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ b hb) ↔ M₂.SameEdge a b := by
  let inR := Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  have hinj : ∀ u hu v hv, inR u hu = inR v hv → u = v := fun u hu v hv h => by
    dsimp only [inR] at h; rw [Map.pasteInR_eq, Map.pasteInR_eq] at h
    exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁ M₂ x₁ x₂).symm.injective h))
  rw [Map.sameEdge_iff hP, Map.sameEdge_iff h2]
  have ht0 := Map.pasteFace_t0_R h1 h2 hL hS₂ a ha
  have ht2 := Map.pasteFace_t2_R_out h1 h2 hL hS₂ a ha ha2
  have ht02 : (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t0 ((M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t2 (inR a ha)) =
      inR (M₂.t0 (M₂.t2 a)) (fun h => ha2 (h.trans (M₂.sameFace_t0 _).symm)) := by
    rw [ht2, Map.pasteFace_t0_R]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (hinj _ _ _ _ h)
    · rw [ht0] at h; exact Or.inr (Or.inl (hinj _ _ _ _ h))
    · rw [ht2] at h; exact Or.inr (Or.inr (Or.inl (hinj _ _ _ _ h)))
    · rw [ht02] at h; exact Or.inr (Or.inr (Or.inr (hinj _ _ _ _ h)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ht0.symm)
    · exact Or.inr (Or.inr (Or.inl ht2.symm))
    · exact Or.inr (Or.inr (Or.inr ht02.symm))

private lemma cc_pasteInL_sameEdge_int {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) (hP : (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).IsClosed)
    {a b : Fin M₁.F} (ha : ¬ M₁.SameFace x₁ a) (hb : ¬ M₁.SameFace x₁ b)
    (ha2 : ¬ M₁.SameFace x₁ (M₁.t2 a)) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).SameEdge
      (Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ a ha)
      (Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ b hb) ↔ M₁.SameEdge a b := by
  let inL := Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  have hinj : ∀ u hu v hv, inL u hu = inL v hv → u = v := fun u hu v hv h => by
    dsimp only [inL] at h; rw [Map.pasteInL_eq, Map.pasteInL_eq] at h
    exact congrArg Subtype.val (Sum.inl.inj ((Map.pasteEquiv M₁ M₂ x₁ x₂).symm.injective h))
  rw [Map.sameEdge_iff hP, Map.sameEdge_iff h1]
  have ht0 := Map.pasteFace_t0_L h1 h2 hL hS₂ a ha
  have ht2 := Map.pasteFace_t2_L_out h1 h2 hL hS₂ a ha ha2
  have ht02 : (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t0 ((M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t2 (inL a ha)) =
      inL (M₁.t0 (M₁.t2 a)) (fun h => ha2 (h.trans (M₁.sameFace_t0 _).symm)) := by
    rw [ht2, Map.pasteFace_t0_L]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (hinj _ _ _ _ h)
    · rw [ht0] at h; exact Or.inr (Or.inl (hinj _ _ _ _ h))
    · rw [ht2] at h; exact Or.inr (Or.inr (Or.inl (hinj _ _ _ _ h)))
    · rw [ht02] at h; exact Or.inr (Or.inr (Or.inr (hinj _ _ _ _ h)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ht0.symm)
    · exact Or.inr (Or.inr (Or.inl ht2.symm))
    · exact Or.inr (Or.inr (Or.inr ht02.symm))

/-- Existential wrapper around `NodeMap.pasteSimpleFace_by_faceLabs` keeping `P`, `inL`, `inR`
opaque so nested pastes never trigger exponential `whnf` unfolding. -/
private theorem cc_pasteSimpleFace_exists {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hlabs : M₁.faceLabs x₁ = M₂.faceLabs x₂)
    (hdisj_nodes : ∀ v, M₁.IsNode v → M₂.IsNode v → some v ∈ M₁.faceLabs x₁) :
    ∃ (P : NodeMap)
      (inL : ∀ a : Fin M₁.F, ¬ M₁.SameFace x₁ a → Fin P.F)
      (inR : ∀ b : Fin M₂.F, ¬ M₂.SameFace x₂ b → Fin P.F),
      P.IsValid ∧
      P.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
      (∀ v, P.IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v) ∧
      (∀ a ha, P.lab (inL a ha) = M₁.lab a) ∧
      (∀ b hb, P.lab (inR b hb) = M₂.lab b) ∧
      (∀ a ha, P.t0 (inL a ha) = inL (M₁.t0 a) (fun h => ha (h.trans (M₁.toMap.sameFace_t0 a).symm))) ∧
      (∀ b hb, P.t0 (inR b hb) = inR (M₂.t0 b) (fun h => hb (h.trans (M₂.toMap.sameFace_t0 b).symm))) ∧
      (∀ a ha ha2, P.t2 (inL a ha) = inL (M₁.t2 a) ha2) ∧
      (∀ b hb hb2, P.t2 (inR b hb) = inR (M₂.t2 b) hb2) ∧
      (∀ f hf, P.faceLabs (inL f hf) = M₁.faceLabs f ∧ (M₁.IsSimpleFace f → P.IsSimpleFace (inL f hf))) ∧
      (∀ f hf, P.faceLabs (inR f hf) = M₂.faceLabs f ∧ (M₂.IsSimpleFace f → P.IsSimpleFace (inR f hf))) ∧
      (∀ a ha b hb, P.SameFace (inL a ha) (inL b hb) ↔ M₁.SameFace a b) ∧
      (∀ a ha b hb, P.SameFace (inR a ha) (inR b hb) ↔ M₂.SameFace a b) ∧
      (∀ a ha b hb, ¬ P.SameFace (inL a ha) (inR b hb)) ∧
      (∀ a ha b hb (_ : ¬ M₁.SameFace x₁ (M₁.t2 a)), P.SameEdge (inL a ha) (inL b hb) ↔ M₁.SameEdge a b) ∧
      (∀ a ha b hb (_ : ¬ M₂.SameFace x₂ (M₂.t2 a)), P.SameEdge (inR a ha) (inR b hb) ↔ M₂.SameEdge a b) ∧
      (∀ f hf ω, M₁.AppearsAround f ω → P.AppearsAround (inL f hf) ω) ∧
      (∀ f hf ω, M₂.AppearsAround f ω → P.AppearsAround (inR f hf) ω) ∧
      (∀ z : Fin P.F, (∃ a ha, z = inL a ha) ∨ (∃ b hb, z = inR b hb)) := by
  have hL : M₁.faceLength x₁ = M₂.faceLength x₂ := by
    have := congrArg List.length hlabs; simpa [NodeMap.faceLabs, Map.faceFlags] using this
  obtain ⟨hPval, hPchi, _, hPnode, hLlabs, hRlabs, hLsf, hRsf, hLRsf, _, _⟩ :=
    NodeMap.pasteSimpleFace_by_faceLabs h1 h2 hS₁ hS₂ hlabs hdisj_nodes
  let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
  let inL := Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  let inR := Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  refine ⟨P, inL, inR, hPval, hPchi, hPnode,
    fun a ha => by dsimp only [P, inL, NodeMap.pasteSimpleFace]; rw [Map.pasteInL_eq]; simp,
    fun b hb => by dsimp only [P, inR, NodeMap.pasteSimpleFace]; rw [Map.pasteInR_eq]; simp,
    fun a ha => Map.pasteFace_t0_L h1.1 h2.1 hL hS₂ a ha,
    fun b hb => Map.pasteFace_t0_R h1.1 h2.1 hL hS₂ b hb,
    fun a ha ha2 => Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ a ha ha2,
    fun b hb hb2 => Map.pasteFace_t2_R_out h1.1 h2.1 hL hS₂ b hb hb2,
    hLlabs, hRlabs, hLsf, hRsf, hLRsf,
    fun a ha b hb ha2 => cc_pasteInL_sameEdge_int h1.1 h2.1 hL hS₂ hPval.1 ha hb ha2,
    fun a ha b hb ha2 => cc_pasteInR_sameEdge_int h1.1 h2.1 hL hS₂ hPval.1 ha hb ha2,
    fun f hf _ happ => cc_pasteInL_appearsAround h1 h2 hL hS₂ hf happ,
    fun f hf _ happ => cc_pasteInR_appearsAround h1 h2 hL hS₂ hf happ,
    cc_pasteFace_cases h1.1 h2.1 hL hS₂⟩

/-- Extract mutual disjointness of `bdryX` and `bdryY` from `ctx.hall_nodup` via a direct permutation. -/
private lemma cc_hall_disj_mem {c0 c1 c2 c3 c4 c5 c6 c7 : ℕ}
    {l1 l2 l3 l4 l5 l6 l7 l8 : List ℕ}
    (hnd : ([c0, c1, c2, c3, c4, c5, c6, c7] ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8).Nodup) :
    let bX := [c0] ++ l5 ++ [c4] ++ l3 ++ [c5] ++ l6.reverse ++ [c1] ++ l1.reverse
    let bY := [c2] ++ l7 ++ [c6] ++ l4 ++ [c7] ++ l8.reverse ++ [c3] ++ l2.reverse
    (∀ u ∈ bX, u ∉ bY) := by
  intro bX bY
  have hperm : (bX ++ bY).Perm
      ([c0, c1, c2, c3, c4, c5, c6, c7] ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8) := by
    have h1 : bX.Perm ([c0, c1, c4, c5] ++ l1 ++ l3 ++ l5 ++ l6) := by
      dsimp only [bX]
      refine (List.Perm.append_left _ (List.reverse_perm l1)).trans ?_
      refine (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_left _ (List.reverse_perm l6)))).trans ?_
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    have h2 : bY.Perm ([c2, c3, c6, c7] ++ l2 ++ l4 ++ l7 ++ l8) := by
      dsimp only [bY]
      refine (List.Perm.append_left _ (List.reverse_perm l2)).trans ?_
      refine (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_left _ (List.reverse_perm l8)))).trans ?_
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    refine (h1.append h2).trans ?_
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndXY : (bX ++ bY).Nodup := hperm.nodup_iff.mpr hnd
  exact fun u huX huY => (List.nodup_append.mp hndXY).2.2 u huX u huY rfl

/-- Node-rank function for cube-skeleton nodes relative to cycle `m` (`0` = outside, `1` = on cycle
`m`, `2` = inside). -/
private def ccNodeRank (vXL vXR vYL vYR : ℕ) (inG0X inG0Y inXL inXR inYL inYR : List ℕ)
    (uLm uRm vLm vRm u : ℕ) : ℕ :=
  if u ∈ [vXL, vXR, vYL, vYR] ++ inG0X ++ inG0Y ∨
     (u ∈ inXL ∧ inXL.idxOf uLm < inXL.idxOf u) ∨
     (u ∈ inXR ∧ inXR.idxOf uRm < inXR.idxOf u) ∨
     (u ∈ inYL ∧ inYL.idxOf vLm < inYL.idxOf u) ∨
     (u ∈ inYR ∧ inYR.idxOf vRm < inYR.idxOf u)
  then 2
  else if u = uLm ∨ u = uRm ∨ u = vLm ∨ u = vRm
  then 1 else 0

/-- Evaluation of `ccNodeRank` on all 6 blocks (`B0`, `B2`, `inXL`, `inXR`, `inYL`, `inYR`). -/
private lemma cc_nodeRank_blocks {xXL xXR yYR yYL vXL vXR vYR vYL : ℕ}
    {inX inY inG0X inG0Y inXL inXR inYR inYL : List ℕ}
    (hnd : ([xXL, xXR, yYR, yYL, vXL, vXR, vYR, vYL] ++
      inX ++ inY ++ inG0X ++ inG0Y ++ inXL ++ inXR ++ inYR ++ inYL).Nodup)
    {uLm uRm vLm vRm : ℕ}
    (huL : uLm ∈ inXL) (huR : uRm ∈ inXR) (hvL : vLm ∈ inYL) (hvR : vRm ∈ inYR) :
    let rk := ccNodeRank vXL vXR vYL vYR inG0X inG0Y inXL inXR inYL inYR uLm uRm vLm vRm
    (∀ u ∈ [xXL, xXR, yYR, yYL] ++ inX ++ inY, rk u = 0) ∧
    (∀ u ∈ [vXL, vXR, vYL, vYR] ++ inG0X ++ inG0Y, rk u = 2) ∧
    (∀ k (hk : k < inXL.length), rk (inXL[k]'hk) = if k < inXL.idxOf uLm then 0 else if k = inXL.idxOf uLm then 1 else 2) ∧
    (∀ k (hk : k < inXR.length), rk (inXR[k]'hk) = if k < inXR.idxOf uRm then 0 else if k = inXR.idxOf uRm then 1 else 2) ∧
    (∀ k (hk : k < inYL.length), rk (inYL[k]'hk) = if k < inYL.idxOf vLm then 0 else if k = inYL.idxOf vLm then 1 else 2) ∧
    (∀ k (hk : k < inYR.length), rk (inYR[k]'hk) = if k < inYR.idxOf vRm then 0 else if k = inYR.idxOf vRm then 1 else 2) := by
  intro rk
  let B0 := [xXL, xXR, yYR, yYL] ++ inX ++ inY
  let B2 := [vXL, vXR, vYL, vYR] ++ inG0X ++ inG0Y
  have hperm : (B0 ++ (B2 ++ (inXL ++ (inXR ++ (inYR ++ inYL))))).Perm
      ([xXL, xXR, yYR, yYL, vXL, vXR, vYR, vYL] ++ inX ++ inY ++ inG0X ++ inG0Y ++ inXL ++ inXR ++ inYR ++ inYL) := by
    rw [List.perm_iff_count]; intro x; dsimp only [B0, B2]
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hnd6 : (B0 ++ (B2 ++ (inXL ++ (inXR ++ (inYR ++ inYL))))).Nodup := hperm.nodup_iff.mpr hnd
  have hsp : ∀ {A B : List ℕ}, (A ++ B).Nodup → A.Nodup ∧ B.Nodup ∧ ∀ x ∈ A, x ∉ B := fun h => by
    rw [List.nodup_append] at h; exact ⟨h.1, h.2.1, fun x hx1 hx2 => h.2.2 x hx1 x hx2 rfl⟩
  have s0 := hsp hnd6; have s1 := hsp s0.2.1; have s2 := hsp s1.2.1; have s3 := hsp s2.2.1; have s4 := hsp s3.2.1
  have hndXL := s2.1; have hndXR := s3.1; have hndYR := s4.1; have hndYL := s4.2.1
  have h0 : ∀ u ∈ B0, rk u = 0 := fun u hu => by
    have hn := s0.2.2 u hu
    simp only [List.mem_append, not_or] at hn
    dsimp only [rk, ccNodeRank]
    have hnot2 : ¬ (u ∈ B2 ∨ (u ∈ inXL ∧ inXL.idxOf uLm < inXL.idxOf u) ∨
        (u ∈ inXR ∧ inXR.idxOf uRm < inXR.idxOf u) ∨
        (u ∈ inYL ∧ inYL.idxOf vLm < inYL.idxOf u) ∨
        (u ∈ inYR ∧ inYR.idxOf vRm < inYR.idxOf u)) := by
      rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact hn.1 h
      · exact hn.2.1 h
      · exact hn.2.2.1 h
      · exact hn.2.2.2.2 h
      · exact hn.2.2.2.1 h
    have hnot1 : ¬ (u = uLm ∨ u = uRm ∨ u = vLm ∨ u = vRm) := by
      rintro (rfl | rfl | rfl | rfl)
      · exact hn.2.1 huL
      · exact hn.2.2.1 huR
      · exact hn.2.2.2.2 hvL
      · exact hn.2.2.2.1 hvR
    rw [if_neg hnot2, if_neg hnot1]
  have h2 : ∀ u ∈ B2, rk u = 2 := fun u hu => by dsimp only [rk, ccNodeRank]; rw [if_pos (Or.inl hu)]
  have hXL : ∀ k (hk : k < inXL.length), rk (inXL[k]'hk) =
      if k < inXL.idxOf uLm then 0 else if k = inXL.idxOf uLm then 1 else 2 := fun k hk => by
    have hmem : inXL[k]'hk ∈ inXL := List.getElem_mem hk
    have hidx : inXL.idxOf (inXL[k]'hk) = k := List.Nodup.idxOf_getElem hndXL k hk
    have hnoB2 : inXL[k]'hk ∉ B2 := fun h => s1.2.2 _ h (by simp [hmem])
    have hnoR : inXL[k]'hk ∉ inXR ∧ inXL[k]'hk ∉ inYR ∧ inXL[k]'hk ∉ inYL := by
      have := s2.2.2 _ hmem; simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2.1, this.2.2⟩
    have heq : inXL[k]'hk = uLm ↔ k = inXL.idxOf uLm := by
      have hg := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr huL)
      exact ⟨fun h => (hndXL.getElem_inj_iff).mp (h.trans hg.symm), fun h => by subst h; exact hg⟩
    dsimp only [rk, ccNodeRank]
    have hc2 : (inXL[k]'hk ∈ B2 ∨ (inXL[k]'hk ∈ inXL ∧ inXL.idxOf uLm < inXL.idxOf (inXL[k]'hk)) ∨
        (inXL[k]'hk ∈ inXR ∧ inXR.idxOf uRm < inXR.idxOf (inXL[k]'hk)) ∨
        (inXL[k]'hk ∈ inYL ∧ inYL.idxOf vLm < inYL.idxOf (inXL[k]'hk)) ∨
        (inXL[k]'hk ∈ inYR ∧ inYR.idxOf vRm < inYR.idxOf (inXL[k]'hk))) ↔ inXL.idxOf uLm < k := by
      rw [hidx]
      refine ⟨?_, fun h => Or.inr (Or.inl ⟨hmem, h⟩)⟩
      rintro (h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact (hnoB2 h).elim
      · exact h
      · exact (hnoR.1 h).elim
      · exact (hnoR.2.2 h).elim
      · exact (hnoR.2.1 h).elim
    have hc1 : (inXL[k]'hk = uLm ∨ inXL[k]'hk = uRm ∨ inXL[k]'hk = vLm ∨ inXL[k]'hk = vRm) ↔ k = inXL.idxOf uLm :=
      ⟨by rintro (h | h | h | h); exact heq.mp h; exact (hnoR.1 (h ▸ huR)).elim
          exact (hnoR.2.2 (h ▸ hvL)).elim; exact (hnoR.2.1 (h ▸ hvR)).elim,
       fun h => Or.inl (heq.mpr h)⟩
    by_cases hlt : k < inXL.idxOf uLm
    · rw [if_neg (fun h => by have := hc2.mp h; omega), if_neg (fun h => by have := hc1.mp h; omega), if_pos hlt]
    · by_cases heq' : k = inXL.idxOf uLm
      · rw [if_neg (fun h => by have := hc2.mp h; omega), if_pos (hc1.mpr heq'), if_neg hlt, if_pos heq']
      · rw [if_pos (hc2.mpr (by omega)), if_neg hlt, if_neg heq']
  have hXR : ∀ k (hk : k < inXR.length), rk (inXR[k]'hk) =
      if k < inXR.idxOf uRm then 0 else if k = inXR.idxOf uRm then 1 else 2 := fun k hk => by
    have hmem : inXR[k]'hk ∈ inXR := List.getElem_mem hk
    have hidx : inXR.idxOf (inXR[k]'hk) = k := List.Nodup.idxOf_getElem hndXR k hk
    have hnoB2 : inXR[k]'hk ∉ B2 := fun h => s1.2.2 _ h (by simp [hmem])
    have hnoXL : inXR[k]'hk ∉ inXL := fun h => s2.2.2 _ h (by simp [hmem])
    have hnoY : inXR[k]'hk ∉ inYR ∧ inXR[k]'hk ∉ inYL := by
      have := s3.2.2 _ hmem; simp only [List.mem_append, not_or] at this; exact this
    have heq : inXR[k]'hk = uRm ↔ k = inXR.idxOf uRm := by
      have hg := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr huR)
      exact ⟨fun h => (hndXR.getElem_inj_iff).mp (h.trans hg.symm), fun h => by subst h; exact hg⟩
    dsimp only [rk, ccNodeRank]
    have hc2 : (inXR[k]'hk ∈ B2 ∨ (inXR[k]'hk ∈ inXL ∧ inXL.idxOf uLm < inXL.idxOf (inXR[k]'hk)) ∨
        (inXR[k]'hk ∈ inXR ∧ inXR.idxOf uRm < inXR.idxOf (inXR[k]'hk)) ∨
        (inXR[k]'hk ∈ inYL ∧ inYL.idxOf vLm < inYL.idxOf (inXR[k]'hk)) ∨
        (inXR[k]'hk ∈ inYR ∧ inYR.idxOf vRm < inYR.idxOf (inXR[k]'hk))) ↔ inXR.idxOf uRm < k := by
      rw [hidx]
      refine ⟨?_, fun h => Or.inr (Or.inr (Or.inl ⟨hmem, h⟩))⟩
      rintro (h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact (hnoB2 h).elim
      · exact (hnoXL h).elim
      · exact h
      · exact (hnoY.2 h).elim
      · exact (hnoY.1 h).elim
    have hc1 : (inXR[k]'hk = uLm ∨ inXR[k]'hk = uRm ∨ inXR[k]'hk = vLm ∨ inXR[k]'hk = vRm) ↔ k = inXR.idxOf uRm :=
      ⟨by rintro (h | h | h | h); exact (hnoXL (h ▸ huL)).elim; exact heq.mp h
          exact (hnoY.2 (h ▸ hvL)).elim; exact (hnoY.1 (h ▸ hvR)).elim,
       fun h => Or.inr (Or.inl (heq.mpr h))⟩
    by_cases hlt : k < inXR.idxOf uRm
    · rw [if_neg (fun h => by have := hc2.mp h; omega), if_neg (fun h => by have := hc1.mp h; omega), if_pos hlt]
    · by_cases heq' : k = inXR.idxOf uRm
      · rw [if_neg (fun h => by have := hc2.mp h; omega), if_pos (hc1.mpr heq'), if_neg hlt, if_pos heq']
      · rw [if_pos (hc2.mpr (by omega)), if_neg hlt, if_neg heq']
  have hYL : ∀ k (hk : k < inYL.length), rk (inYL[k]'hk) =
      if k < inYL.idxOf vLm then 0 else if k = inYL.idxOf vLm then 1 else 2 := fun k hk => by
    have hmem : inYL[k]'hk ∈ inYL := List.getElem_mem hk
    have hidx : inYL.idxOf (inYL[k]'hk) = k := List.Nodup.idxOf_getElem hndYL k hk
    have hnoB2 : inYL[k]'hk ∉ B2 := fun h => s1.2.2 _ h (by simp [hmem])
    have hnoXL : inYL[k]'hk ∉ inXL := fun h => s2.2.2 _ h (by simp [hmem])
    have hnoXR : inYL[k]'hk ∉ inXR := fun h => s3.2.2 _ h (by simp [hmem])
    have hnoYR : inYL[k]'hk ∉ inYR := fun h => s4.2.2 _ h hmem
    have heq : inYL[k]'hk = vLm ↔ k = inYL.idxOf vLm := by
      have hg := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hvL)
      exact ⟨fun h => (hndYL.getElem_inj_iff).mp (h.trans hg.symm), fun h => by subst h; exact hg⟩
    dsimp only [rk, ccNodeRank]
    have hc2 : (inYL[k]'hk ∈ B2 ∨ (inYL[k]'hk ∈ inXL ∧ inXL.idxOf uLm < inXL.idxOf (inYL[k]'hk)) ∨
        (inYL[k]'hk ∈ inXR ∧ inXR.idxOf uRm < inXR.idxOf (inYL[k]'hk)) ∨
        (inYL[k]'hk ∈ inYL ∧ inYL.idxOf vLm < inYL.idxOf (inYL[k]'hk)) ∨
        (inYL[k]'hk ∈ inYR ∧ inYR.idxOf vRm < inYR.idxOf (inYL[k]'hk))) ↔ inYL.idxOf vLm < k := by
      rw [hidx]
      refine ⟨?_, fun h => Or.inr (Or.inr (Or.inr (Or.inl ⟨hmem, h⟩)))⟩
      rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · exact (hnoB2 h).elim
      · exact (hnoXL h).elim
      · exact (hnoXR h).elim
      · exact h
      · exact (hnoYR h).elim
    have hc1 : (inYL[k]'hk = uLm ∨ inYL[k]'hk = uRm ∨ inYL[k]'hk = vLm ∨ inYL[k]'hk = vRm) ↔ k = inYL.idxOf vLm :=
      ⟨by rintro (h | h | h | h); exact (hnoXL (h ▸ huL)).elim; exact (hnoXR (h ▸ huR)).elim
          exact heq.mp h; exact (hnoYR (h ▸ hvR)).elim,
       fun h => Or.inr (Or.inr (Or.inl (heq.mpr h)))⟩
    by_cases hlt : k < inYL.idxOf vLm
    · rw [if_neg (fun h => by have := hc2.mp h; omega), if_neg (fun h => by have := hc1.mp h; omega), if_pos hlt]
    · by_cases heq' : k = inYL.idxOf vLm
      · rw [if_neg (fun h => by have := hc2.mp h; omega), if_pos (hc1.mpr heq'), if_neg hlt, if_pos heq']
      · rw [if_pos (hc2.mpr (by omega)), if_neg hlt, if_neg heq']
  have hYR : ∀ k (hk : k < inYR.length), rk (inYR[k]'hk) =
      if k < inYR.idxOf vRm then 0 else if k = inYR.idxOf vRm then 1 else 2 := fun k hk => by
    have hmem : inYR[k]'hk ∈ inYR := List.getElem_mem hk
    have hidx : inYR.idxOf (inYR[k]'hk) = k := List.Nodup.idxOf_getElem hndYR k hk
    have hnoB2 : inYR[k]'hk ∉ B2 := fun h => s1.2.2 _ h (by simp [hmem])
    have hnoXL : inYR[k]'hk ∉ inXL := fun h => s2.2.2 _ h (by simp [hmem])
    have hnoXR : inYR[k]'hk ∉ inXR := fun h => s3.2.2 _ h (by simp [hmem])
    have hnoYL : inYR[k]'hk ∉ inYL := s4.2.2 _ hmem
    have heq : inYR[k]'hk = vRm ↔ k = inYR.idxOf vRm := by
      have hg := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hvR)
      exact ⟨fun h => (hndYR.getElem_inj_iff).mp (h.trans hg.symm), fun h => by subst h; exact hg⟩
    dsimp only [rk, ccNodeRank]
    have hc2 : (inYR[k]'hk ∈ B2 ∨ (inYR[k]'hk ∈ inXL ∧ inXL.idxOf uLm < inXL.idxOf (inYR[k]'hk)) ∨
        (inYR[k]'hk ∈ inXR ∧ inXR.idxOf uRm < inXR.idxOf (inYR[k]'hk)) ∨
        (inYR[k]'hk ∈ inYL ∧ inYL.idxOf vLm < inYL.idxOf (inYR[k]'hk)) ∨
        (inYR[k]'hk ∈ inYR ∧ inYR.idxOf vRm < inYR.idxOf (inYR[k]'hk))) ↔ inYR.idxOf vRm < k := by
      rw [hidx]
      refine ⟨?_, fun h => Or.inr (Or.inr (Or.inr (Or.inr ⟨hmem, h⟩)))⟩
      rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
      · exact (hnoB2 h).elim
      · exact (hnoXL h).elim
      · exact (hnoXR h).elim
      · exact (hnoYL h).elim
      · exact h
    have hc1 : (inYR[k]'hk = uLm ∨ inYR[k]'hk = uRm ∨ inYR[k]'hk = vLm ∨ inYR[k]'hk = vRm) ↔ k = inYR.idxOf vRm :=
      ⟨by rintro (h | h | h | h); exact (hnoXL (h ▸ huL)).elim; exact (hnoXR (h ▸ huR)).elim
          exact (hnoYL (h ▸ hvL)).elim; exact heq.mp h,
       fun h => Or.inr (Or.inr (Or.inr (heq.mpr h)))⟩
    by_cases hlt : k < inYR.idxOf vRm
    · rw [if_neg (fun h => by have := hc2.mp h; omega), if_neg (fun h => by have := hc1.mp h; omega), if_pos hlt]
    · by_cases heq' : k = inYR.idxOf vRm
      · rw [if_neg (fun h => by have := hc2.mp h; omega), if_pos (hc1.mpr heq'), if_neg hlt, if_pos heq']
      · rw [if_pos (hc2.mpr (by omega)), if_neg hlt, if_neg heq']
  exact ⟨h0, h2, hXL, hXR, hYL, hYR⟩

/-- Generic rank profile on any 8-piece boundary cycle `[a0] ++ lA ++ [vA] ++ lG ++ [vB] ++ lB.reverse ++ [b0] ++ lO.reverse`. -/
private lemma cc_rank_on_rectBdry {rk : ℕ → ℕ} {a0 vA vB b0 : ℕ} {lA lG lB lO : List ℕ} {iA iB : ℕ}
    (hiA : iA < lA.length) (hiB : iB < lB.length)
    (ha0 : rk a0 = 0) (hb0 : rk b0 = 0) (hlO : ∀ u ∈ lO, rk u = 0)
    (hvA : rk vA = 2) (hvB : rk vB = 2) (hlG : ∀ u ∈ lG, rk u = 2)
    (hlA : ∀ k (hk : k < lA.length), rk (lA[k]'hk) = if k < iA then 0 else if k = iA then 1 else 2)
    (hlB : ∀ k (hk : k < lB.length), rk (lB[k]'hk) = if k < iB then 0 else if k = iB then 1 else 2) :
    let L := [a0] ++ lA ++ [vA] ++ lG ++ [vB] ++ lB.reverse ++ [b0] ++ lO.reverse
    let a := 1 + iA
    let b := 3 + lA.length + lG.length + (lB.length - 1 - iB)
    ∀ j (hj : j < L.length),
      rk (L[j]'hj) = if j < a then 0 else if j = a then 1 else if j < b then 2 else if j = b then 1 else 0 := by
  intro L a b j hj
  by_cases h0 : j = 0
  · subst h0; have hg : L[0]'hj = a0 := by simp [L]
    rw [hg, ha0]; dsimp only [a]; split_ifs <;> omega
  · by_cases h1 : j < 1 + lA.length
    · have hg : L[j]'hj = lA[j - 1]'(by omega) := by
        dsimp only [L]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
        simp
      rw [hg, hlA]; dsimp only [a, b]; split_ifs <;> omega
    · by_cases h2 : j < 3 + lA.length + lG.length
      · have h2v : rk (L[j]'hj) = 2 := by
          by_cases hv1 : j = 1 + lA.length
          · have hg : L[j]'hj = vA := by
              dsimp only [L]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp [hv1]
            rw [hg, hvA]
          · by_cases hvG : j < 2 + lA.length + lG.length
            · have hg : L[j]'hj = lG[j - (2 + lA.length)]'(by omega) := by
                dsimp only [L]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                    List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                simp only [List.length_append, List.length_singleton]; congr 1; omega
              rw [hg]; exact hlG _ (List.getElem_mem _)
            · have hg : L[j]'hj = vB := by
                dsimp only [L]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                    List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                simp only [List.length_append, List.length_singleton]
                have : j - (1 + lA.length + 1 + lG.length) = 0 := by omega
                simp [this]
              rw [hg, hvB]
        rw [h2v]; dsimp only [a, b]; split_ifs <;> omega
      · by_cases h3 : j < 3 + lA.length + lG.length + lB.length
        · have hg : L[j]'hj = lB[lB.length - 1 - (j - (3 + lA.length + lG.length))]'(by omega) := by
            dsimp only [L]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_reverse]
            simp only [List.length_append, List.length_singleton]; congr 1; omega
          rw [hg, hlB]; dsimp only [a, b]; split_ifs <;> omega
        · have h0v : rk (L[j]'hj) = 0 := by
            by_cases hb : j = 3 + lA.length + lG.length + lB.length
            · have hg : L[j]'hj = b0 := by
                dsimp only [L]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                simp only [List.length_append, List.length_singleton, List.length_reverse]
                have : j - (1 + lA.length + 1 + lG.length + 1 + lB.length) = 0 := by omega
                simp [this]
              rw [hg, hb0]
            · have hg : L[j]'hj = lO.reverse[j - (4 + lA.length + lG.length + lB.length)]'(by dsimp only [L] at hj; simp only [List.length_append, List.length_singleton, List.length_reverse] at hj ⊢; omega) := by
                dsimp only [L]
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_append, List.length_singleton, List.length_reverse]; congr 1; omega
              rw [hg]; exact hlO _ (List.mem_reverse.mp (List.getElem_mem _))
          rw [h0v]; dsimp only [a, b]; split_ifs <;> omega

/-- Generic rank profile on a gap-face cycle `[a0] ++ lA ++ [vA, vB] ++ lB.reverse ++ [b0]`. -/
private lemma cc_rank_on_gapBdry {rk : ℕ → ℕ} {a0 vA vB b0 : ℕ} {lA lB : List ℕ} {iA iB : ℕ}
    (hiA : iA < lA.length) (hiB : iB < lB.length)
    (ha0 : rk a0 = 0) (hb0 : rk b0 = 0) (hvA : rk vA = 2) (hvB : rk vB = 2)
    (hlA : ∀ k (hk : k < lA.length), rk (lA[k]'hk) = if k < iA then 0 else if k = iA then 1 else 2)
    (hlB : ∀ k (hk : k < lB.length), rk (lB[k]'hk) = if k < iB then 0 else if k = iB then 1 else 2) :
    let L := [a0] ++ lA ++ [vA, vB] ++ lB.reverse ++ [b0]
    let a := 1 + iA
    let b := 2 + lA.length + lB.length - iB
    ∀ j (hj : j < L.length),
      rk (L[j]'hj) = if j < a then 0 else if j = a then 1 else if j < b then 2 else if j = b then 1 else 0 := by
  intro L a b j hj
  by_cases h0 : j = 0
  · subst h0; have hg : L[0]'hj = a0 := by simp [L]
    rw [hg, ha0]; dsimp only [a]; split_ifs <;> omega
  · by_cases h1 : j < 1 + lA.length
    · have hg : L[j]'hj = lA[j - 1]'(by omega) := by
        dsimp only [L]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp
      rw [hg, hlA]; dsimp only [a, b]; split_ifs <;> omega
    · by_cases h2 : j < 3 + lA.length
      · have h2v : rk (L[j]'hj) = 2 := by
          have hg : L[j]'hj = [vA, vB][j - (1 + lA.length)]'(by simp; omega) := by
            dsimp only [L]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_singleton]
          rw [hg]
          have : j - (1 + lA.length) = 0 ∨ j - (1 + lA.length) = 1 := by omega
          rcases this with h | h <;> simp [h, hvA, hvB]
        rw [h2v]; dsimp only [a, b]; split_ifs <;> omega
      · by_cases h3 : j < 3 + lA.length + lB.length
        · have hg : L[j]'hj = lB[lB.length - 1 - (j - (3 + lA.length))]'(by omega) := by
            dsimp only [L]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
                List.getElem_reverse]
            simp only [List.length_append, List.length_cons, List.length_nil]; congr 1; omega
          rw [hg, hlB]; dsimp only [a, b]; split_ifs <;> omega
        · have hg : L[j]'hj = b0 := by
            dsimp only [L] at hj ⊢; simp at hj
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
            have : j - (1 + lA.length + 2 + lB.length) = 0 := by omega
            simp [this]
          rw [hg, hb0]; dsimp only [a, b]; split_ifs <;> omega

private lemma cc_rank_sum_ge_three {len a b j : ℕ}
    (ha : 0 < a) (hab : a + 1 < b) (hb : b + 1 < len) (hj : j < len) :
    let rk (k : ℕ) : ℕ := if k < a then 0 else if k = a then 1 else if k < b then 2 else if k = b then 1 else 0
    (3 ≤ rk j + rk ((j + 1) % len)) ↔ (a ≤ j ∧ j < b) := by
  intro rk
  by_cases hlast : j + 1 < len
  · rw [Nat.mod_eq_of_lt hlast]; dsimp only [rk]; split_ifs <;> omega
  · rw [show j + 1 = len by omega, Nat.mod_self]; dsimp only [rk]; split_ifs <;> omega

end AssembleHelpers

/-! ## 2. `FlipMapData` and `cc_build_flipMapData` -/

section FlipMapAssemble

/-- Bundled assembled flip-cylinder sphere map `M_flip` with its 6 face regions, 16 base cycle
cycles `Γ_base m`, and exact `SameFaceSide` characterization against `f_center` and `f_out`. -/
public structure FlipMapData {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx) where
  M_flip : NodeMap
  hMf_val : M_flip.IsValid
  hMf_chi : M_flip.eulerChar = 2
  f_out : Fin M_flip.F
  f_center : Fin M_flip.F
  hS_out : M_flip.IsSimpleFace f_out
  hS_ctr : M_flip.IsSimpleFace f_center
  hlabs_out : M_flip.faceLabs f_out =
    ([ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]).map some
  hlabs_ctr : M_flip.faceLabs f_center =
    ([ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse).map some
  hout_ne_ctr : ¬ M_flip.SameFace f_out f_center
  embX : ∀ z : Fin (ccMRecX ctx).F, ¬ (ccMRecX ctx).SameFace (ccBX ctx) z → Fin M_flip.F
  embY : ∀ z : Fin (ccMRecY ctx).F, ¬ (ccMRecY ctx).SameFace (ccBY ctx) z → Fin M_flip.F
  stripL : Fin 17 → Fin M_flip.F
  stripR : Fin 17 → Fin M_flip.F
  rungChordL : Fin 16 → Fin M_flip.F
  rungChordR : Fin 16 → Fin M_flip.F
  hnode_iff : ∀ u, M_flip.IsNode u ↔ (ccMRecX ctx).IsNode u ∨ (ccMRecY ctx).IsNode u
  hembX_lab : ∀ z hz, M_flip.lab (embX z hz) = (ccMRecX ctx).lab z
  hembX_t0 : ∀ z hz, M_flip.t0 (embX z hz) =
    embX ((ccMRecX ctx).t0 z) (fun h => hz (h.trans ((ccMRecX ctx).toMap.sameFace_t0 z).symm))
  hembX_t2_int : ∀ z hz (ht2 : ¬ (ccMRecX ctx).SameFace (ccBX ctx) ((ccMRecX ctx).t2 z)),
    M_flip.t2 (embX z hz) = embX ((ccMRecX ctx).t2 z) ht2
  hembX_sf : ∀ a ha b hb, M_flip.SameFace (embX a ha) (embX b hb) ↔ (ccMRecX ctx).SameFace a b
  hembX_sf_mem : ∀ a ha (z : Fin M_flip.F), M_flip.SameFace (embX a ha) z →
    ∃ (b : Fin (ccMRecX ctx).F) (hb : ¬ (ccMRecX ctx).SameFace (ccBX ctx) b),
      z = embX b hb ∧ (ccMRecX ctx).SameFace a b
  hembX_se_int : ∀ a ha b hb (_ : ¬ (ccMRecX ctx).SameFace (ccBX ctx) ((ccMRecX ctx).t2 a)),
    M_flip.SameEdge (embX a ha) (embX b hb) ↔ (ccMRecX ctx).SameEdge a b
  hembX_app : ∀ z hz ω, (ccMRecX ctx).AppearsAround z ω → M_flip.AppearsAround (embX z hz) ω
  hembY_lab : ∀ z hz, M_flip.lab (embY z hz) = (ccMRecY ctx).lab z
  hembY_t0 : ∀ z hz, M_flip.t0 (embY z hz) =
    embY ((ccMRecY ctx).t0 z) (fun h => hz (h.trans ((ccMRecY ctx).toMap.sameFace_t0 z).symm))
  hembY_t2_int : ∀ z hz (ht2 : ¬ (ccMRecY ctx).SameFace (ccBY ctx) ((ccMRecY ctx).t2 z)),
    M_flip.t2 (embY z hz) = embY ((ccMRecY ctx).t2 z) ht2
  hembY_sf : ∀ a ha b hb, M_flip.SameFace (embY a ha) (embY b hb) ↔ (ccMRecY ctx).SameFace a b
  hembY_sf_mem : ∀ a ha (z : Fin M_flip.F), M_flip.SameFace (embY a ha) z →
    ∃ (b : Fin (ccMRecY ctx).F) (hb : ¬ (ccMRecY ctx).SameFace (ccBY ctx) b),
      z = embY b hb ∧ (ccMRecY ctx).SameFace a b
  hembY_se_int : ∀ a ha b hb (_ : ¬ (ccMRecY ctx).SameFace (ccBY ctx) ((ccMRecY ctx).t2 a)),
    M_flip.SameEdge (embY a ha) (embY b hb) ↔ (ccMRecY ctx).SameEdge a b
  hembY_app : ∀ z hz ω, (ccMRecY ctx).AppearsAround z ω → M_flip.AppearsAround (embY z hz) ω
  hdisj_X_Y : ∀ a ha b hb, ¬ M_flip.SameFace (embX a ha) (embY b hb)
  hdisj_X_out : ∀ a ha, ¬ M_flip.SameFace (embX a ha) f_out
  hdisj_X_ctr : ∀ a ha, ¬ M_flip.SameFace (embX a ha) f_center
  hdisj_Y_out : ∀ b hb, ¬ M_flip.SameFace (embY b hb) f_out
  hdisj_Y_ctr : ∀ b hb, ¬ M_flip.SameFace (embY b hb) f_center
  hstripL_simple : ∀ t : Fin 17, M_flip.IsSimpleFace (stripL t)
  hstripR_simple : ∀ t : Fin 17, M_flip.IsSimpleFace (stripR t)
  hstripL_disj : ∀ t₁ t₂ : Fin 17, t₁ ≠ t₂ → ¬ M_flip.SameFace (stripL t₁) (stripL t₂)
  hstripR_disj : ∀ t₁ t₂ : Fin 17, t₁ ≠ t₂ → ¬ M_flip.SameFace (stripR t₁) (stripR t₂)
  hstripL_out_ctr : ∀ t : Fin 17, ¬ M_flip.SameFace (stripL t) f_out ∧ ¬ M_flip.SameFace (stripL t) f_center
  hstripR_out_ctr : ∀ t : Fin 17, ¬ M_flip.SameFace (stripR t) f_out ∧ ¬ M_flip.SameFace (stripR t) f_center
  hstripL_XY : ∀ t : Fin 17, (∀ a ha, ¬ M_flip.SameFace (stripL t) (embX a ha)) ∧
    (∀ b hb, ¬ M_flip.SameFace (stripL t) (embY b hb))
  hstripR_XY : ∀ t : Fin 17, (∀ a ha, ¬ M_flip.SameFace (stripR t) (embX a ha)) ∧
    (∀ b hb, ¬ M_flip.SameFace (stripR t) (embY b hb))
  hstripL_R : ∀ t₁ t₂ : Fin 17, ¬ M_flip.SameFace (stripL t₁) (stripR t₂)
  hrungL_props : ∀ j : Fin 16,
    M_flip.SameFace (stripL j.castSucc) (rungChordL j) ∧
    M_flip.SameFace (stripL j.succ) (M_flip.t2 (rungChordL j)) ∧
    M_flip.lab (rungChordL j) = some (dY.vL ⟨15 - j.1, by omega⟩) ∧
    M_flip.lab (M_flip.t0 (rungChordL j)) = some (dX.uL ⟨15 - j.1, by omega⟩) ∧
    M_flip.AppearsAround (stripL j.castSucc) [dY.vL ⟨15 - j.1, by omega⟩, dX.uL ⟨15 - j.1, by omega⟩]
  hrungR_props : ∀ j : Fin 16,
    M_flip.SameFace (stripR j.castSucc) (rungChordR j) ∧
    M_flip.SameFace (stripR j.succ) (M_flip.t2 (rungChordR j)) ∧
    M_flip.lab (rungChordR j) = some (dX.uR ⟨15 - j.1, by omega⟩) ∧
    M_flip.lab (M_flip.t0 (rungChordR j)) = some (dY.vR ⟨15 - j.1, by omega⟩) ∧
    M_flip.AppearsAround (stripR j.castSucc) [dX.uR ⟨15 - j.1, by omega⟩, dY.vR ⟨15 - j.1, by omega⟩]
  hrung_se_disj :
    (∀ j : Fin 16, ∀ a ha, ¬ M_flip.SameEdge (rungChordL j) (embX a ha)) ∧
    (∀ j : Fin 16, ∀ b hb, ¬ M_flip.SameEdge (rungChordL j) (embY b hb)) ∧
    (∀ j : Fin 16, ∀ a ha, ¬ M_flip.SameEdge (rungChordR j) (embX a ha)) ∧
    (∀ j : Fin 16, ∀ b hb, ¬ M_flip.SameEdge (rungChordR j) (embY b hb)) ∧
    (∀ j₁ j₂ : Fin 16, j₁ ≠ j₂ → ¬ M_flip.SameEdge (rungChordL j₁) (rungChordL j₂)) ∧
    (∀ j₁ j₂ : Fin 16, j₁ ≠ j₂ → ¬ M_flip.SameEdge (rungChordR j₁) (rungChordR j₂)) ∧
    (∀ j₁ j₂ : Fin 16, ¬ M_flip.SameEdge (rungChordL j₁) (rungChordR j₂))
  Γ_base : Fin 16 → List (Fin M_flip.F)
  hΓ_base_eq : ∀ m : Fin 16,
    Γ_base m =
      List.ofFn (fun k : Fin (dX.Φ_AX m).length => embX ((dX.Φ_AX m)[k.1]'k.2) (dX.hΦ_off_b m _ (List.getElem_mem k.2)).1) ++
      [rungChordR ⟨15 - m.1, by omega⟩] ++
      List.ofFn (fun k : Fin (dY.Φ_AY m).length => embY ((dY.Φ_AY m)[k.1]'k.2) (dY.hΦ_off_b m _ (List.getElem_mem k.2)).1) ++
      [rungChordL ⟨15 - m.1, by omega⟩]
  hΓ_base_cyc : ∀ m : Fin 16, M_flip.IsCycle (Γ_base m)
  hΓ_base_sep : ∀ m : Fin 16, ¬ M_flip.SameFaceSide (Γ_base m) f_out f_center
  hΓ_base_nested : ∀ m₁ m₂ : Fin 16, m₁ < m₂ → ∀ c ∈ Γ_base m₁, M_flip.SameFaceSide (Γ_base m₂) c f_center
  hΓ_base_X_iff : ∀ m : Fin 16, ∀ z hz, M_flip.SameFaceSide (Γ_base m) (embX z hz) f_center ↔ dX.InDiskX m z
  hΓ_base_Y_iff : ∀ m : Fin 16, ∀ z hz, M_flip.SameFaceSide (Γ_base m) (embY z hz) f_center ↔ dY.InDiskY m z
  hΓ_base_stripL_iff : ∀ m : Fin 16, ∀ t : Fin 17, M_flip.SameFaceSide (Γ_base m) (stripL t) f_center ↔ 15 - m.1 < t.1
  hΓ_base_stripR_iff : ∀ m : Fin 16, ∀ t : Fin 17, M_flip.SameFaceSide (Γ_base m) (stripR t) f_center ↔ 15 - m.1 < t.1

/-- Intermediate skeleton data for `M_flip` (Steps 1–6: cube skeleton, two pastes, 16+16 ladder
rungs, 6-region partition, and base cycles `Γ_base m`), before Step 7 (`InDisk`
classification). -/
private structure FlipMapSkel {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx) where
  M_flip : NodeMap
  hMf_val : M_flip.IsValid
  hMf_chi : M_flip.eulerChar = 2
  f_out : Fin M_flip.F
  f_center : Fin M_flip.F
  hS_out : M_flip.IsSimpleFace f_out
  hS_ctr : M_flip.IsSimpleFace f_center
  hlabs_out : M_flip.faceLabs f_out =
    ([ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]).map some
  hlabs_ctr : M_flip.faceLabs f_center =
    ([ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse).map some
  hlabs_bX : (ccMRecX ctx).faceLabs (ccBX ctx) =
    ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse).map some
  hlabs_bY : (ccMRecY ctx).faceLabs (ccBY ctx) =
    ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse).map some
  hout_ne_ctr : ¬ M_flip.SameFace f_out f_center
  embX : ∀ z : Fin (ccMRecX ctx).F, ¬ (ccMRecX ctx).SameFace (ccBX ctx) z → Fin M_flip.F
  embY : ∀ z : Fin (ccMRecY ctx).F, ¬ (ccMRecY ctx).SameFace (ccBY ctx) z → Fin M_flip.F
  stripL : Fin 17 → Fin M_flip.F
  stripR : Fin 17 → Fin M_flip.F
  rungChordL : Fin 16 → Fin M_flip.F
  rungChordR : Fin 16 → Fin M_flip.F
  hnode_iff : ∀ u, M_flip.IsNode u ↔ (ccMRecX ctx).IsNode u ∨ (ccMRecY ctx).IsNode u
  hall_regions : ∀ z : Fin M_flip.F,
    M_flip.SameFace f_out z ∨ M_flip.SameFace f_center z ∨
    (∃ a ha, z = embX a ha) ∨ (∃ b hb, z = embY b hb) ∨
    (∃ t : Fin 17, M_flip.SameFace (stripL t) z) ∨ (∃ t : Fin 17, M_flip.SameFace (stripR t) z)
  hembX_lab : ∀ z hz, M_flip.lab (embX z hz) = (ccMRecX ctx).lab z
  hembX_t0 : ∀ z hz, M_flip.t0 (embX z hz) =
    embX ((ccMRecX ctx).t0 z) (fun h => hz (h.trans ((ccMRecX ctx).toMap.sameFace_t0 z).symm))
  hembX_t2_int : ∀ z hz (ht2 : ¬ (ccMRecX ctx).SameFace (ccBX ctx) ((ccMRecX ctx).t2 z)),
    M_flip.t2 (embX z hz) = embX ((ccMRecX ctx).t2 z) ht2
  hembX_sf : ∀ a ha b hb, M_flip.SameFace (embX a ha) (embX b hb) ↔ (ccMRecX ctx).SameFace a b
  hembX_sf_mem : ∀ a ha (z : Fin M_flip.F), M_flip.SameFace (embX a ha) z →
    ∃ (b : Fin (ccMRecX ctx).F) (hb : ¬ (ccMRecX ctx).SameFace (ccBX ctx) b),
      z = embX b hb ∧ (ccMRecX ctx).SameFace a b
  hembX_se_int : ∀ a ha b hb (_ : ¬ (ccMRecX ctx).SameFace (ccBX ctx) ((ccMRecX ctx).t2 a)),
    M_flip.SameEdge (embX a ha) (embX b hb) ↔ (ccMRecX ctx).SameEdge a b
  hembX_app : ∀ z hz ω, (ccMRecX ctx).AppearsAround z ω → M_flip.AppearsAround (embX z hz) ω
  hembY_lab : ∀ z hz, M_flip.lab (embY z hz) = (ccMRecY ctx).lab z
  hembY_t0 : ∀ z hz, M_flip.t0 (embY z hz) =
    embY ((ccMRecY ctx).t0 z) (fun h => hz (h.trans ((ccMRecY ctx).toMap.sameFace_t0 z).symm))
  hembY_t2_int : ∀ z hz (ht2 : ¬ (ccMRecY ctx).SameFace (ccBY ctx) ((ccMRecY ctx).t2 z)),
    M_flip.t2 (embY z hz) = embY ((ccMRecY ctx).t2 z) ht2
  hembY_sf : ∀ a ha b hb, M_flip.SameFace (embY a ha) (embY b hb) ↔ (ccMRecY ctx).SameFace a b
  hembY_sf_mem : ∀ a ha (z : Fin M_flip.F), M_flip.SameFace (embY a ha) z →
    ∃ (b : Fin (ccMRecY ctx).F) (hb : ¬ (ccMRecY ctx).SameFace (ccBY ctx) b),
      z = embY b hb ∧ (ccMRecY ctx).SameFace a b
  hembY_se_int : ∀ a ha b hb (_ : ¬ (ccMRecY ctx).SameFace (ccBY ctx) ((ccMRecY ctx).t2 a)),
    M_flip.SameEdge (embY a ha) (embY b hb) ↔ (ccMRecY ctx).SameEdge a b
  hembY_app : ∀ z hz ω, (ccMRecY ctx).AppearsAround z ω → M_flip.AppearsAround (embY z hz) ω
  hdisj_X_Y : ∀ a ha b hb, ¬ M_flip.SameFace (embX a ha) (embY b hb)
  hdisj_X_out : ∀ a ha, ¬ M_flip.SameFace (embX a ha) f_out
  hdisj_X_ctr : ∀ a ha, ¬ M_flip.SameFace (embX a ha) f_center
  hdisj_Y_out : ∀ b hb, ¬ M_flip.SameFace (embY b hb) f_out
  hdisj_Y_ctr : ∀ b hb, ¬ M_flip.SameFace (embY b hb) f_center
  hstripL_simple : ∀ t : Fin 17, M_flip.IsSimpleFace (stripL t)
  hstripR_simple : ∀ t : Fin 17, M_flip.IsSimpleFace (stripR t)
  hstripL_disj : ∀ t₁ t₂ : Fin 17, t₁ ≠ t₂ → ¬ M_flip.SameFace (stripL t₁) (stripL t₂)
  hstripR_disj : ∀ t₁ t₂ : Fin 17, t₁ ≠ t₂ → ¬ M_flip.SameFace (stripR t₁) (stripR t₂)
  hstripL_out_ctr : ∀ t : Fin 17, ¬ M_flip.SameFace (stripL t) f_out ∧ ¬ M_flip.SameFace (stripL t) f_center
  hstripR_out_ctr : ∀ t : Fin 17, ¬ M_flip.SameFace (stripR t) f_out ∧ ¬ M_flip.SameFace (stripR t) f_center
  hstripL_XY : ∀ t : Fin 17, (∀ a ha, ¬ M_flip.SameFace (stripL t) (embX a ha)) ∧
    (∀ b hb, ¬ M_flip.SameFace (stripL t) (embY b hb))
  hstripR_XY : ∀ t : Fin 17, (∀ a ha, ¬ M_flip.SameFace (stripR t) (embX a ha)) ∧
    (∀ b hb, ¬ M_flip.SameFace (stripR t) (embY b hb))
  hstripL_R : ∀ t₁ t₂ : Fin 17, ¬ M_flip.SameFace (stripL t₁) (stripR t₂)
  hrungL_props : ∀ j : Fin 16,
    M_flip.SameFace (stripL j.castSucc) (rungChordL j) ∧
    M_flip.SameFace (stripL j.succ) (M_flip.t2 (rungChordL j)) ∧
    M_flip.lab (rungChordL j) = some (dY.vL ⟨15 - j.1, by omega⟩) ∧
    M_flip.lab (M_flip.t0 (rungChordL j)) = some (dX.uL ⟨15 - j.1, by omega⟩) ∧
    M_flip.AppearsAround (stripL j.castSucc) [dY.vL ⟨15 - j.1, by omega⟩, dX.uL ⟨15 - j.1, by omega⟩]
  hrungR_props : ∀ j : Fin 16,
    M_flip.SameFace (stripR j.castSucc) (rungChordR j) ∧
    M_flip.SameFace (stripR j.succ) (M_flip.t2 (rungChordR j)) ∧
    M_flip.lab (rungChordR j) = some (dX.uR ⟨15 - j.1, by omega⟩) ∧
    M_flip.lab (M_flip.t0 (rungChordR j)) = some (dY.vR ⟨15 - j.1, by omega⟩) ∧
    M_flip.AppearsAround (stripR j.castSucc) [dX.uR ⟨15 - j.1, by omega⟩, dY.vR ⟨15 - j.1, by omega⟩]
  hrung_se_disj :
    (∀ j : Fin 16, ∀ a ha, ¬ M_flip.SameEdge (rungChordL j) (embX a ha)) ∧
    (∀ j : Fin 16, ∀ b hb, ¬ M_flip.SameEdge (rungChordL j) (embY b hb)) ∧
    (∀ j : Fin 16, ∀ a ha, ¬ M_flip.SameEdge (rungChordR j) (embX a ha)) ∧
    (∀ j : Fin 16, ∀ b hb, ¬ M_flip.SameEdge (rungChordR j) (embY b hb)) ∧
    (∀ j₁ j₂ : Fin 16, j₁ ≠ j₂ → ¬ M_flip.SameEdge (rungChordL j₁) (rungChordL j₂)) ∧
    (∀ j₁ j₂ : Fin 16, j₁ ≠ j₂ → ¬ M_flip.SameEdge (rungChordR j₁) (rungChordR j₂)) ∧
    (∀ j₁ j₂ : Fin 16, ¬ M_flip.SameEdge (rungChordL j₁) (rungChordR j₂))
  hstripL_edge_idx : ∀ (t : Fin 17) (z : Fin M_flip.F), M_flip.SameFace (stripL t) z →
    (∃ cut : Fin 16, M_flip.SameEdge z (rungChordL cut)) ∨
    let L_GL := [ctx.yYL] ++ ctx.inYL ++ [ctx.vYL, ctx.vXL] ++ ctx.inXL.reverse ++ [ctx.xXL]
    ∃ (j : ℕ) (hj : j < L_GL.length) (hn : (j + 1) % L_GL.length < L_GL.length),
      (M_flip.lab z = some (L_GL[j]'hj) ∧ M_flip.lab (M_flip.t0 z) = some (L_GL[(j + 1) % L_GL.length]'hn) ∨
       M_flip.lab z = some (L_GL[(j + 1) % L_GL.length]'hn) ∧ M_flip.lab (M_flip.t0 z) = some (L_GL[j]'hj)) ∧
      (∀ m : Fin 16, 15 - m.1 < t.1 ↔
        1 + ctx.inYL.idxOf (dY.vL m) ≤ j ∧ j < 2 + ctx.inYL.length + ctx.inXL.length - ctx.inXL.idxOf (dX.uL m))
  hstripR_edge_idx : ∀ (t : Fin 17) (z : Fin M_flip.F), M_flip.SameFace (stripR t) z →
    (∃ cut : Fin 16, M_flip.SameEdge z (rungChordR cut)) ∨
    let L_GR := [ctx.xXR] ++ ctx.inXR ++ [ctx.vXR, ctx.vYR] ++ ctx.inYR.reverse ++ [ctx.yYR]
    ∃ (j : ℕ) (hj : j < L_GR.length) (hn : (j + 1) % L_GR.length < L_GR.length),
      (M_flip.lab z = some (L_GR[j]'hj) ∧ M_flip.lab (M_flip.t0 z) = some (L_GR[(j + 1) % L_GR.length]'hn) ∨
       M_flip.lab z = some (L_GR[(j + 1) % L_GR.length]'hn) ∧ M_flip.lab (M_flip.t0 z) = some (L_GR[j]'hj)) ∧
      (∀ m : Fin 16, 15 - m.1 < t.1 ↔
        1 + ctx.inXR.idxOf (dX.uR m) ≤ j ∧ j < 2 + ctx.inXR.length + ctx.inYR.length - ctx.inYR.idxOf (dY.vR m))
  Γ_base : Fin 16 → List (Fin M_flip.F)
  hΓ_base_eq : ∀ m : Fin 16,
    Γ_base m =
      List.ofFn (fun k : Fin (dX.Φ_AX m).length => embX ((dX.Φ_AX m)[k.1]'k.2) (dX.hΦ_off_b m _ (List.getElem_mem k.2)).1) ++
      [rungChordR ⟨15 - m.1, by omega⟩] ++
      List.ofFn (fun k : Fin (dY.Φ_AY m).length => embY ((dY.Φ_AY m)[k.1]'k.2) (dY.hΦ_off_b m _ (List.getElem_mem k.2)).1) ++
      [rungChordL ⟨15 - m.1, by omega⟩]
  hΓ_base_cyc : ∀ m : Fin 16, M_flip.IsCycle (Γ_base m)

/-- Boundary `faceLabs` and node-disjointness of `ccMRecX ctx` and `ccMRecY ctx`. -/
private lemma cc_recXY_bdry_and_disj {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) :
    (ccMRecX ctx).faceLabs (ccBX ctx) =
      ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse).map some ∧
    (ccMRecY ctx).faceLabs (ccBY ctx) =
      ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse).map some ∧
    (∀ u, (ccMRecX ctx).IsNode u → (ccMRecY ctx).IsNode u → False) := by
  let MX := ccMRecX ctx; let bX := ccBX ctx
  let MY := ccMRecY ctx; let bY := ccBY ctx
  let bdryX : List ℕ :=
    [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse
  let bdryY : List ℕ :=
    [ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse
  have hlabs_bX : MX.faceLabs bX = bdryX.map some := by
    have hfl : MX.faceLength bX = ctx.Γ_RecX.length :=
      Map.splitSide_bdryFace_length (side := ctx.side_X) ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
    have h1 : MX.faceLabs bX = ctx.Γ_RecX.map ctx.rim.M_rim.lab := by
      apply List.ext_getElem (by simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn]; exact hfl)
      intro k hk1 _
      have hk : k < ctx.Γ_RecX.length := by
        simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn] at hk1; exact hfl ▸ hk1
      simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
      change ctx.rim.M_rim.lab (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
        (MX.faceStep^[k] bX)) = ctx.rim.M_rim.lab (ctx.Γ_RecX[k]'hk)
      rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (MX.faceStep^[k] bX) =
          ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X ⟨k % ctx.Γ_RecX.length, Nat.mod_lt _ ctx.hΓX_cycle.1⟩)
        from Map.splitSide_bdryFace_iterate ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle k]
      have hmod : (⟨k % ctx.Γ_RecX.length, Nat.mod_lt _ ctx.hΓX_cycle.1⟩ : Fin ctx.Γ_RecX.length) = ⟨k, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hmod]
      have hsv : ctx.rim.M_rim.toMap.SameVertex (ctx.Γ_RecX[k]'hk) (ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X ⟨k, hk⟩)) := by
        have h1 : ctx.rim.M_rim.toMap.SameVertex (ctx.Γ_RecX[k]'hk) (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X ⟨k, hk⟩) := by
          unfold normCycleFlag; split_ifs; exact ctx.rim.M_rim.toMap.sameVertex_refl _; exact ctx.rim.M_rim.toMap.sameVertex_t2 _
        exact h1.trans (ctx.rim.M_rim.toMap.sameVertex_t2 _)
      exact (ctx.rim.hMr_val.lab_eq_of_sameVertex hsv).symm
    exact h1.trans ctx.hΓX_labs
  have hlabs_bY : MY.faceLabs bY = bdryY.map some := by
    have hfl : MY.faceLength bY = ctx.Γ_RecY.length :=
      Map.splitSide_bdryFace_length (side := ctx.side_Y) ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
    have h1 : MY.faceLabs bY = ctx.Γ_RecY.map ctx.rim.M_rim.lab := by
      apply List.ext_getElem (by simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn]; exact hfl)
      intro k hk1 _
      have hk : k < ctx.Γ_RecY.length := by
        simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn] at hk1; exact hfl ▸ hk1
      simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
      change ctx.rim.M_rim.lab (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
        (MY.faceStep^[k] bY)) = ctx.rim.M_rim.lab (ctx.Γ_RecY[k]'hk)
      rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (MY.faceStep^[k] bY) =
          ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y ⟨k % ctx.Γ_RecY.length, Nat.mod_lt _ ctx.hΓY_cycle.1⟩)
        from Map.splitSide_bdryFace_iterate ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle k]
      have hmod : (⟨k % ctx.Γ_RecY.length, Nat.mod_lt _ ctx.hΓY_cycle.1⟩ : Fin ctx.Γ_RecY.length) = ⟨k, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hmod]
      have hsv : ctx.rim.M_rim.toMap.SameVertex (ctx.Γ_RecY[k]'hk) (ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y ⟨k, hk⟩)) := by
        have h1 : ctx.rim.M_rim.toMap.SameVertex (ctx.Γ_RecY[k]'hk) (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y ⟨k, hk⟩) := by
          unfold normCycleFlag; split_ifs; exact ctx.rim.M_rim.toMap.sameVertex_refl _; exact ctx.rim.M_rim.toMap.sameVertex_t2 _
        exact h1.trans (ctx.rim.M_rim.toMap.sameVertex_t2 _)
      exact (ctx.rim.hMr_val.lab_eq_of_sameVertex hsv).symm
    exact h1.trans ctx.hΓY_labs
  have hbdry_disj : ∀ u ∈ bdryX, u ∉ bdryY := cc_hall_disj_mem ctx.hall_nodup
  have hMX_MY_disj : ∀ u, MX.IsNode u → MY.IsNode u → False := by
    intro u hX hY
    obtain ⟨zX, hzX_in, hzX_lab⟩ := (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle u).mp hX
    obtain ⟨zY, hzY_in, hzY_lab⟩ := (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle u).mp hY
    by_cases huX : u ∈ bdryX
    · have huY_not : u ∉ bdryY := hbdry_disj u huX
      have hzY_side : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y zY :=
        hzY_in.resolve_right fun ⟨c, hc, hse⟩ => by
          obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
          obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := ctx.hΓY_step_labs ⟨q, hq⟩
          rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse with h | h | h | h
          · exact huY_not (Option.some.inj (hl1.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab)) ▸ List.getElem_mem h1)
          · exact huY_not (Option.some.inj (hl2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab)) ▸ List.getElem_mem h2)
          · exact huY_not (Option.some.inj (hl1.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab))) ▸ List.getElem_mem h1)
          · rw [ctx.rim.hMr_val.1.t0_t2] at h
            exact huY_not (Option.some.inj (hl2.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab))) ▸ List.getElem_mem h2)
      have hconn := cc_node_sameSide_off_bdry ctx.rim.hMr_val ctx.hΓY_step_labs u zX zY hzX_lab hzY_lab huY_not
      exact ctx.hsides_disj zX hzX_in (Or.inl (Relation.EqvGen.trans _ _ _ hconn hzY_side))
    · have hzX_side : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X zX :=
        hzX_in.resolve_right fun ⟨c, hc, hse⟩ => by
          obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
          obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := ctx.hΓX_step_labs ⟨q, hq⟩
          rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse with h | h | h | h
          · exact huX (Option.some.inj (hl1.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab)) ▸ List.getElem_mem h1)
          · exact huX (Option.some.inj (hl2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab)) ▸ List.getElem_mem h2)
          · exact huX (Option.some.inj (hl1.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab))) ▸ List.getElem_mem h1)
          · rw [ctx.rim.hMr_val.1.t0_t2] at h
            exact huX (Option.some.inj (hl2.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab))) ▸ List.getElem_mem h2)
      have hconn := cc_node_sameSide_off_bdry ctx.rim.hMr_val ctx.hΓX_step_labs u zY zX hzY_lab hzX_lab huX
      exact ctx.hsides_disj zY (Or.inl (Relation.EqvGen.trans _ _ _ hconn hzX_side)) hzY_in
  exact ⟨hlabs_bX, hlabs_bY, hMX_MY_disj⟩

/-- Verify that each base cycle `Γ_base m` is a simple `IsCycle` in `M_flip`. -/
private lemma cc_flipMap_baseCycle_isCycle {M_flip MX MY : NodeMap} {bX : Fin MX.F} {bY : Fin MY.F}
    (hMf_val : M_flip.IsValid)
    (hMX_MY_disj : ∀ u, MX.IsNode u → MY.IsNode u → False)
    (embX : ∀ z : Fin MX.F, ¬ MX.SameFace bX z → Fin M_flip.F)
    (embY : ∀ z : Fin MY.F, ¬ MY.SameFace bY z → Fin M_flip.F)
    (hembX_lab : ∀ z hz, M_flip.lab (embX z hz) = MX.lab z)
    (hembX_t0 : ∀ z hz, M_flip.t0 (embX z hz) = embX (MX.t0 z) (fun h => hz (h.trans (MX.toMap.sameFace_t0 z).symm)))
    (hembY_lab : ∀ z hz, M_flip.lab (embY z hz) = MY.lab z)
    (hembY_t0 : ∀ z hz, M_flip.t0 (embY z hz) = embY (MY.t0 z) (fun h => hz (h.trans (MY.toMap.sameFace_t0 z).symm)))
    {ΦX : List (Fin MX.F)} {ndsX : List ℕ} {uL uR : ℕ}
    (hposX : 0 < ΦX.length) (hlenX : ndsX.length = ΦX.length + 1) (hndX : ndsX.Nodup)
    (hX_ends : ndsX.head? = some uL ∧ ndsX.getLast? = some uR)
    (hX_off : ∀ c ∈ ΦX, ¬ MX.SameFace bX c)
    (hX_st : ∀ k (hk : k < ΦX.length) (hk1 : k < ndsX.length) (hk2 : k + 1 < ndsX.length),
      MX.lab (ΦX[k]'hk) = some (ndsX[k]'hk1) ∧ MX.lab (MX.t0 (ΦX[k]'hk)) = some (ndsX[k + 1]'hk2))
    {ΦY : List (Fin MY.F)} {ndsY : List ℕ} {vR vL : ℕ}
    (hposY : 0 < ΦY.length) (hlenY : ndsY.length = ΦY.length + 1) (hndY : ndsY.Nodup)
    (hY_ends : ndsY.head? = some vR ∧ ndsY.getLast? = some vL)
    (hY_off : ∀ c ∈ ΦY, ¬ MY.SameFace bY c)
    (hY_st : ∀ k (hk : k < ΦY.length) (hk1 : k < ndsY.length) (hk2 : k + 1 < ndsY.length),
      MY.lab (ΦY[k]'hk) = some (ndsY[k]'hk1) ∧ MY.lab (MY.t0 (ΦY[k]'hk)) = some (ndsY[k + 1]'hk2))
    {rR rL : Fin M_flip.F}
    (hrR_lab : M_flip.lab rR = some uR ∧ M_flip.lab (M_flip.t0 rR) = some vR)
    (hrL_lab : M_flip.lab rL = some vL ∧ M_flip.lab (M_flip.t0 rL) = some uL) :
    M_flip.IsCycle
      (List.ofFn (fun k : Fin ΦX.length => embX (ΦX[k.1]'k.2) (hX_off _ (List.getElem_mem k.2))) ++
       [rR] ++
       List.ofFn (fun k : Fin ΦY.length => embY (ΦY[k.1]'k.2) (hY_off _ (List.getElem_mem k.2))) ++
       [rL]) := by
  let Γ :=
    List.ofFn (fun k : Fin ΦX.length => embX (ΦX[k.1]'k.2) (hX_off _ (List.getElem_mem k.2))) ++
    [rR] ++
    List.ofFn (fun k : Fin ΦY.length => embY (ΦY[k.1]'k.2) (hY_off _ (List.getElem_mem k.2))) ++
    [rL]
  let nX := ΦX.length; let nY := ΦY.length
  have hlenΓ : Γ.length = nX + 1 + nY + 1 := by
    simp only [Γ, List.length_append, List.length_ofFn, List.length_singleton]; dsimp only [nX, nY]
  let vΓ : List ℕ := ndsX ++ ndsY
  have hvΓ_len : vΓ.length = Γ.length := by simp [vΓ, hlenΓ, hlenX, hlenY, nX, nY]; omega
  have hndsX0 : ndsX[0]'(by omega) = uL := by
    have h := hX_ends.1; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  have hndsXl : ndsX[nX]'(by omega) = uR := by
    have h := hX_ends.2; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact (show ndsX[ndsX.length - 1]'(by omega) = ndsX[nX]'(by omega) by congr 1; omega).symm.trans (Option.some.inj h)
  have hndsY0 : ndsY[0]'(by omega) = vR := by
    have h := hY_ends.1; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  have hndsYl : ndsY[nY]'(by omega) = vL := by
    have h := hY_ends.2; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact (show ndsY[ndsY.length - 1]'(by omega) = ndsY[nY]'(by omega) by congr 1; omega).symm.trans (Option.some.inj h)
  have hvΓ_nd : vΓ.Nodup := by
    rw [List.nodup_append]
    refine ⟨hndX, hndY, fun a ha b hb hab => ?_⟩
    subst hab
    have hXa : MX.IsNode a := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      by_cases hlt : k < nX
      · exact ⟨_, (hX_st k hlt hk (by omega)).1⟩
      · exact ⟨_, by
          have h1 := (hX_st (nX - 1) (by omega) (by omega) (by omega)).2
          have h2 : ndsX[nX - 1 + 1]'(by omega) = ndsX[k]'hk := by congr 1; omega
          exact h1.trans (congrArg some h2)⟩
    have hYa : MY.IsNode a := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
      by_cases hlt : k < nY
      · exact ⟨_, (hY_st k hlt hk (by omega)).1⟩
      · exact ⟨_, by
          have h1 := (hY_st (nY - 1) (by omega) (by omega) (by omega)).2
          have h2 : ndsY[nY - 1 + 1]'(by omega) = ndsY[k]'hk := by congr 1; omega
          exact h1.trans (congrArg some h2)⟩
    exact hMX_MY_disj a hXa hYa
  have hstep_labs : ∀ (q : ℕ) (hq : q < Γ.length),
      M_flip.lab (Γ[q]'hq) = some (vΓ[q]'(by omega)) ∧
      M_flip.lab (M_flip.t0 (Γ[q]'hq)) = some (vΓ[(q + 1) % Γ.length]'(by rw [hvΓ_len]; exact Nat.mod_lt _ (by omega))) := by
    intro q hq
    by_cases hqX : q < nX
    · have hge : Γ[q]'hq = embX (ΦX[q]'hqX) (hX_off _ (List.getElem_mem hqX)) := by
        dsimp only [Γ]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
            List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
            List.getElem_append_left (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
      rw [hge, hembX_lab, hembX_t0, hembX_lab, (hX_st q hqX (by omega) (by omega)).1, (hX_st q hqX (by omega) (by omega)).2]
      have hmod : (q + 1) % Γ.length = q + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨congrArg some (by dsimp only [vΓ]; rw [List.getElem_append_left (by omega)]),
              congrArg some (by simp only [hmod]; dsimp only [vΓ]; rw [List.getElem_append_left (by omega)])⟩
    · by_cases hqR : q = nX
      · subst hqR
        have hge : Γ[nX]'hq = rR := by
          dsimp only [Γ]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
              List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
              List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
          simp only [List.length_ofFn, nX, Nat.sub_self, List.getElem_cons_zero]
        rw [hge, hrR_lab.1, hrR_lab.2]
        have hmod : (nX + 1) % Γ.length = nX + 1 := Nat.mod_eq_of_lt (by omega)
        have hsub0 : nX + 1 - ndsX.length = 0 := by omega
        refine ⟨congrArg some (by dsimp only [vΓ]; rw [List.getElem_append_left (by omega)]; exact hndsXl.symm),
                congrArg some (by simp only [hmod]; dsimp only [vΓ]; rw [List.getElem_append_right (by omega)]; simp only [hsub0]; exact hndsY0.symm)⟩
      · by_cases hqY : q < nX + 1 + nY
        · have hge : Γ[q]'hq = embY (ΦY[q - (nX + 1)]'(by omega)) (hY_off _ (List.getElem_mem (by omega))) := by
            dsimp only [Γ]
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega),
                List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega)]
            simp only [List.length_append, List.length_ofFn, List.length_singleton, List.getElem_ofFn, nX]
          rw [hge, hembY_lab, hembY_t0, hembY_lab,
              (hY_st (q - (nX + 1)) (by omega) (by omega) (by omega)).1,
              (hY_st (q - (nX + 1)) (by omega) (by omega) (by omega)).2]
          have hmod : (q + 1) % Γ.length = q + 1 := Nat.mod_eq_of_lt (by omega)
          refine ⟨congrArg some (by dsimp only [vΓ]; rw [List.getElem_append_right (by omega)]; congr 1; omega),
                  congrArg some (by simp only [hmod]; dsimp only [vΓ]; rw [List.getElem_append_right (by omega)]; congr 1; omega)⟩
        · have hqL : q = nX + 1 + nY := by omega
          subst hqL
          have hge : Γ[nX + 1 + nY]'hq = rL := by
            dsimp only [Γ]
            rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega)]
            simp only [List.length_append, List.length_ofFn, List.length_singleton, nX, nY, Nat.sub_self, List.getElem_cons_zero]
          rw [hge, hrL_lab.1, hrL_lab.2]
          have hmod : (nX + 1 + nY + 1) % Γ.length = 0 := by rw [← hlenΓ, Nat.mod_self]
          refine ⟨congrArg some (by
            dsimp only [vΓ]; rw [List.getElem_append_right (by omega)]
            have hidx : nX + 1 + nY - ndsX.length = nY := by omega
            simp only [hidx]; exact hndsYl.symm),
            congrArg some (by simp only [hmod]; dsimp only [vΓ]; rw [List.getElem_append_left (by omega)]; exact hndsX0.symm)⟩
  refine cc_isCycle_of_distinct_verts hMf_val.1 (by rw [hlenΓ]; omega) ?_ ?_
  · intro i j hij hsv
    have heq := Option.some.inj ((hstep_labs i.1 i.2).1.symm.trans ((hMf_val.lab_eq_of_sameVertex hsv).trans (hstep_labs j.1 j.2).1))
    exact hij (Fin.ext ((hvΓ_nd.getElem_inj_iff).mp heq))
  · intro i
    exact hMf_val.2.2 _ _ _ (hstep_labs i.1 i.2).2 (hstep_labs ((i.1 + 1) % Γ.length) (Nat.mod_lt _ (by omega))).1

/-- Build `FlipMapSkel` (Steps 1–6: cube skeleton, two pastes, 16+16 ladder rungs, and `Γ_base`). -/
private theorem cc_build_flipMapSkel {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx) :
    Nonempty (FlipMapSkel hs18 ctx dX dY) := by
  classical
  let MX := ccMRecX ctx; let bX := ccBX ctx
  let MY := ccMRecY ctx; let bY := ccBY ctx
  let bdryX : List ℕ :=
    [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse
  let bdryY : List ℕ :=
    [ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse
  let L_out : List ℕ := [ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]
  let L_ctr : List ℕ := [ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse
  let L_GL : List ℕ := [ctx.yYL] ++ ctx.inYL ++ [ctx.vYL, ctx.vXL] ++ ctx.inXL.reverse ++ [ctx.xXL]
  let L_GR : List ℕ := [ctx.xXR] ++ ctx.inXR ++ [ctx.vXR, ctx.vYR] ++ ctx.inYR.reverse ++ [ctx.yYR]
  have hMX_val : MX.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle
  have hMX_chi : MX.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle
  have hSbX : MX.IsSimpleFace bX := Map.splitSide_bdryFace_isSimple ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
  have hMY_val : MY.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle
  have hMY_chi : MY.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle
  have hSbY : MY.IsSimpleFace bY := Map.splitSide_bdryFace_isSimple ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
  obtain ⟨hlabs_bX, hlabs_bY, hMX_MY_disj⟩ := cc_recXY_bdry_and_disj ctx
  -- Step 1: Cube skeleton `M0`
  obtain ⟨M0, f_out0, f_ctr0, f_RX0, f_GR0, f_RY0, f_GL0, hM0_val, hM0_chi, hM0_node,
    hS0_out, hS0_ctr, hS0_RX, hS0_GR, hS0_RY, hS0_GL,
    hlab0_out, hlab0_ctr, hlab0_RX, hlab0_GR, hlab0_RY, hlab0_GL, hdisj0, hM0_cov⟩ :=
    cubeSkeleton_exists ctx.xXL ctx.xXR ctx.yYR ctx.yYL ctx.vXL ctx.vXR ctx.vYR ctx.vYL
      ctx.inX ctx.inY ctx.inG0X ctx.inG0Y ctx.inXL ctx.inXR ctx.inYR ctx.inYL ctx.hall_nodup
  have hM0_node_XY : ∀ u, M0.IsNode u ↔ u ∈ bdryX ∨ u ∈ bdryY := fun u => by
    rw [hM0_node, ← List.mem_append]
    have hperm : (bdryX ++ bdryY).Perm
        ([ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL, ctx.vXL, ctx.vXR, ctx.vYR, ctx.vYL] ++
          ctx.inX ++ ctx.inY ++ ctx.inG0X ++ ctx.inG0Y ++ ctx.inXL ++ ctx.inXR ++ ctx.inYR ++ ctx.inYL) := by
      have h1 : bdryX.Perm ([ctx.xXL, ctx.xXR, ctx.vXL, ctx.vXR] ++ ctx.inX ++ ctx.inG0X ++ ctx.inXL ++ ctx.inXR) := by
        dsimp only [bdryX]
        refine (List.Perm.append_left _ (List.reverse_perm ctx.inX)).trans ?_
        refine (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_left _ (List.reverse_perm ctx.inXR)))).trans ?_
        rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
      have h2 : bdryY.Perm ([ctx.yYR, ctx.yYL, ctx.vYR, ctx.vYL] ++ ctx.inY ++ ctx.inG0Y ++ ctx.inYR ++ ctx.inYL) := by
        dsimp only [bdryY]
        refine (List.Perm.append_left _ (List.reverse_perm ctx.inY)).trans ?_
        refine (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_left _ (List.reverse_perm ctx.inYL)))).trans ?_
        rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
      refine (h1.append h2).trans ?_
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    exact hperm.symm.mem_iff
  have hbdryX_node : ∀ u ∈ bdryX, MX.IsNode u := fun u hu => by
    have hm : some u ∈ MX.faceLabs bX := by rw [hlabs_bX]; exact List.mem_map_of_mem hu
    simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
    obtain ⟨_, ⟨i, rfl⟩, hl⟩ := hm; exact ⟨_, hl⟩
  have hbdryY_node : ∀ u ∈ bdryY, MY.IsNode u := fun u hu => by
    have hm : some u ∈ MY.faceLabs bY := by rw [hlabs_bY]; exact List.mem_map_of_mem hu
    simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
    obtain ⟨_, ⟨i, rfl⟩, hl⟩ := hm; exact ⟨_, hl⟩
  -- Step 2: Paste `M0` (`f_RX0`) with `MX` (`bX`) → `M1` (opaque via `cc_pasteSimpleFace_exists`)
  have hlabs1 : M0.faceLabs f_RX0 = MX.faceLabs bX := hlab0_RX.trans hlabs_bX.symm
  have hdisj_n1 : ∀ v, M0.IsNode v → MX.IsNode v → some v ∈ M0.faceLabs f_RX0 := fun v h0 hX => by
    rw [hlab0_RX]; apply List.mem_map_of_mem
    rcases (hM0_node_XY v).mp h0 with h | h
    · exact h
    · exact (hMX_MY_disj v hX (hbdryY_node v h)).elim
  obtain ⟨M1, inL1, inR1, hM1_val, hM1_chi_raw, hM1_node, h1L_lab, h1R_lab, h1L_t0, h1R_t0,
    h1L_t2, h1R_t2, h1L_labs, h1R_labs, h1L_sf, h1R_sf, h1LR_sf, h1L_se, h1R_se, h1L_app, h1R_app, h1_cases⟩ :=
    cc_pasteSimpleFace_exists hM0_val hMX_val hS0_RX hSbX hlabs1 hdisj_n1
  have hM1_chi : M1.eulerChar = 2 := by omega
  have h0_ne_RX_out : ¬ M0.SameFace f_RX0 f_out0 := fun h => hdisj0.2.1 h.symm
  have h0_ne_RX_ctr : ¬ M0.SameFace f_RX0 f_ctr0 := fun h => hdisj0.2.2.2.2.2.1 h.symm
  have h0_ne_RX_GR : ¬ M0.SameFace f_RX0 f_GR0 := hdisj0.2.2.2.2.2.2.2.2.2.1
  have h0_ne_RX_RY : ¬ M0.SameFace f_RX0 f_RY0 := hdisj0.2.2.2.2.2.2.2.2.2.2.1
  have h0_ne_RX_GL : ¬ M0.SameFace f_RX0 f_GL0 := hdisj0.2.2.2.2.2.2.2.2.2.2.2.1
  let f_out1 := inL1 f_out0 h0_ne_RX_out
  let f_ctr1 := inL1 f_ctr0 h0_ne_RX_ctr
  let f_GR1 := inL1 f_GR0 h0_ne_RX_GR
  let f_RY1 := inL1 f_RY0 h0_ne_RX_RY
  let f_GL1 := inL1 f_GL0 h0_ne_RX_GL
  -- Step 3: Paste `M1` (`f_RY1`) with `MY` (`bY`) → `M2` (opaque via `cc_pasteSimpleFace_exists`)
  have hS1_RY : M1.IsSimpleFace f_RY1 := (h1L_labs f_RY0 h0_ne_RX_RY).2 hS0_RY
  have hlabs2 : M1.faceLabs f_RY1 = MY.faceLabs bY :=
    ((h1L_labs f_RY0 h0_ne_RX_RY).1.trans hlab0_RY).trans hlabs_bY.symm
  have hdisj_n2 : ∀ v, M1.IsNode v → MY.IsNode v → some v ∈ M1.faceLabs f_RY1 := fun v h1 hY => by
    rw [(h1L_labs f_RY0 h0_ne_RX_RY).1, hlab0_RY]; apply List.mem_map_of_mem
    rcases (hM1_node v).mp h1 with h0 | hX
    · rcases (hM0_node_XY v).mp h0 with h | h
      · exact (hMX_MY_disj v (hbdryX_node v h) hY).elim
      · exact h
    · exact (hMX_MY_disj v hX hY).elim
  obtain ⟨M2, inL2, inR2, hM2_val, hM2_chi_raw, hM2_node, h2L_lab, h2R_lab, h2L_t0, h2R_t0,
    h2L_t2, h2R_t2, h2L_labs, h2R_labs, h2L_sf, h2R_sf, h2LR_sf, h2L_se, h2R_se, h2L_app, h2R_app, h2_cases⟩ :=
    cc_pasteSimpleFace_exists hM1_val hMY_val hS1_RY hSbY hlabs2 hdisj_n2
  have hM2_chi : M2.eulerChar = 2 := by omega
  have h1_ne_RY_out : ¬ M1.SameFace f_RY1 f_out1 := fun h => hdisj0.2.2.2.1 ((h1L_sf _ _ _ _).mp h).symm
  have h1_ne_RY_ctr : ¬ M1.SameFace f_RY1 f_ctr1 := fun h => hdisj0.2.2.2.2.2.2.2.1 ((h1L_sf _ _ _ _).mp h).symm
  have h1_ne_RY_GR : ¬ M1.SameFace f_RY1 f_GR1 := fun h => hdisj0.2.2.2.2.2.2.2.2.2.2.2.2.1 ((h1L_sf _ _ _ _).mp h).symm
  have h1_ne_RY_GL : ¬ M1.SameFace f_RY1 f_GL1 := fun h => hdisj0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ((h1L_sf _ _ _ _).mp h)
  have h1_ne_RY_X : ∀ a ha, ¬ M1.SameFace f_RY1 (inR1 a ha) := fun a ha => h1LR_sf f_RY0 h0_ne_RX_RY a ha
  let f_out2 := inL2 f_out1 h1_ne_RY_out
  let f_ctr2 := inL2 f_ctr1 h1_ne_RY_ctr
  let f_GR2 := inL2 f_GR1 h1_ne_RY_GR
  let f_GL2 := inL2 f_GL1 h1_ne_RY_GL
  have hS2_out : M2.IsSimpleFace f_out2 := (h2L_labs _ _).2 ((h1L_labs _ _).2 hS0_out)
  have hS2_ctr : M2.IsSimpleFace f_ctr2 := (h2L_labs _ _).2 ((h1L_labs _ _).2 hS0_ctr)
  have hS2_GR : M2.IsSimpleFace f_GR2 := (h2L_labs _ _).2 ((h1L_labs _ _).2 hS0_GR)
  have hS2_GL : M2.IsSimpleFace f_GL2 := (h2L_labs _ _).2 ((h1L_labs _ _).2 hS0_GL)
  have hlab2_out : M2.faceLabs f_out2 = L_out.map some := (h2L_labs _ _).1.trans ((h1L_labs _ _).1.trans hlab0_out)
  have hlab2_ctr : M2.faceLabs f_ctr2 = L_ctr.map some := (h2L_labs _ _).1.trans ((h1L_labs _ _).1.trans hlab0_ctr)
  have hlab2_GL : M2.faceLabs f_GL2 = L_GL.map some := (h2L_labs _ _).1.trans ((h1L_labs _ _).1.trans hlab0_GL)
  have hlab2_GR : M2.faceLabs f_GR2 = L_GR.map some := (h2L_labs _ _).1.trans ((h1L_labs _ _).1.trans hlab0_GR)
  -- Step 4: Ladder rungs in `f_GL2` (`k = 16`) → `M3`
  let aL : Fin 16 → ℕ := fun j => dY.vL ⟨15 - j.1, by omega⟩
  let bL : Fin 16 → ℕ := fun j => dX.uL ⟨15 - j.1, by omega⟩
  let pL : Fin 16 → ℕ := fun j => 1 + ctx.inYL.idxOf (aL j)
  let qL : Fin 16 → ℕ := fun j => 2 + ctx.inYL.length + ctx.inXL.length - ctx.inXL.idxOf (bL j)
  obtain ⟨hfl2_GL, hst2_GL⟩ := cc_simpleFace_step_labs hM2_val hlab2_GL
  have hpL_sm : ∀ i j : Fin 16, i < j → pL i < pL j := fun i j hij => by
    dsimp only [pL, aL]
    have := dY.hvL_ord ⟨15 - j.1, by omega⟩ ⟨15 - i.1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; omega))
    omega
  have hqL_sa : ∀ i j : Fin 16, i < j → qL j < qL i := fun i j hij => by
    dsimp only [qL, bL]
    have h1 := dX.huL_ord ⟨15 - j.1, by omega⟩ ⟨15 - i.1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; omega))
    have h2 := List.idxOf_lt_length_iff.mpr (dX.huL_mem ⟨15 - j.1, by omega⟩)
    omega
  have hpqL : pL ⟨15, by omega⟩ < qL ⟨15, by omega⟩ := by
    dsimp only [pL, qL, aL, bL]
    have h1 := List.idxOf_lt_length_iff.mpr (dY.hvL_mem ⟨15 - 15, by omega⟩)
    have h2 := List.idxOf_lt_length_iff.mpr (dX.huL_mem ⟨15 - 15, by omega⟩)
    omega
  have hqL_lt : qL ⟨0, by omega⟩ < M2.faceLength f_GL2 := by
    rw [hfl2_GL]; dsimp only [qL, L_GL]; simp; omega
  have hlab_aL : ∀ j : Fin 16, M2.lab (M2.faceStep^[pL j] f_GL2) = some (aL j) := fun j => by
    have hlt : ctx.inYL.idxOf (aL j) < ctx.inYL.length := List.idxOf_lt_length_iff.mpr (dY.hvL_mem ⟨15 - j.1, by omega⟩)
    have hp_lt : pL j < L_GL.length := by dsimp only [pL, L_GL]; simp; omega
    rw [(hst2_GL (pL j) hp_lt).1]; congr 1
    dsimp only [pL, L_GL]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp only [List.length_singleton, Nat.add_sub_cancel_left, List.getElem_idxOf hlt]
  have hlab_bL : ∀ j : Fin 16, M2.lab (M2.faceStep^[qL j] f_GL2) = some (bL j) := fun j => by
    have hlt : ctx.inXL.idxOf (bL j) < ctx.inXL.length := List.idxOf_lt_length_iff.mpr (dX.huL_mem ⟨15 - j.1, by omega⟩)
    have hq_lt' : qL j < L_GL.length := by dsimp only [qL, L_GL]; simp; omega
    rw [(hst2_GL (qL j) hq_lt').1]; congr 1
    dsimp only [qL, L_GL]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_reverse]
    simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]
    have hidx : ctx.inXL.length - 1 - (2 + ctx.inYL.length + ctx.inXL.length - ctx.inXL.idxOf (bL j) -
        (1 + ctx.inYL.length + 2)) = ctx.inXL.idxOf (bL j) := by omega
    simp only [hidx, List.getElem_idxOf hlt]
  obtain ⟨M3, e3, stripL3, rchL3, hM3_val, hM3_chi_eq, hM3_node, h3_lab, h3_t0, h3_t2, h3_se,
    h3_rch_new, h3_rch_disj, h3_unt, h3_stripS, h3_stripDisj, h3_rch_props, h3_jcls, h3_allz, h3_old_or_ch⟩ :=
    addLadderRungs_full (k := 16) (by decide) hM2_val hS2_GL aL bL pL qL hpL_sm hqL_sa hpqL hqL_lt hlab_aL hlab_bL
  -- Step 5: Ladder rungs in `e3 f_GR2` (`k = 16`) → `M_flip`
  have h2_ne_GL_GR : ¬ M2.SameFace f_GL2 f_GR2 := fun h =>
    hdisj0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ((h1L_sf _ _ _ _).mp ((h2L_sf _ _ _ _).mp h)).symm
  have h2_ne_GL_out : ¬ M2.SameFace f_GL2 f_out2 := fun h =>
    hdisj0.2.2.2.2.1 ((h1L_sf _ _ _ _).mp ((h2L_sf _ _ _ _).mp h)).symm
  have h2_ne_GL_ctr : ¬ M2.SameFace f_GL2 f_ctr2 := fun h =>
    hdisj0.2.2.2.2.2.2.2.2.1 ((h1L_sf _ _ _ _).mp ((h2L_sf _ _ _ _).mp h)).symm
  have hS3_GR : M3.IsSimpleFace (e3 f_GR2) := (h3_unt f_GR2 h2_ne_GL_GR).2.2.2.1 hS2_GR
  have hlab3_GR : M3.faceLabs (e3 f_GR2) = L_GR.map some :=
    (h3_unt f_GR2 h2_ne_GL_GR).2.2.1.trans hlab2_GR
  let aR : Fin 16 → ℕ := fun j => dX.uR ⟨15 - j.1, by omega⟩
  let bR : Fin 16 → ℕ := fun j => dY.vR ⟨15 - j.1, by omega⟩
  let pR : Fin 16 → ℕ := fun j => 1 + ctx.inXR.idxOf (aR j)
  let qR : Fin 16 → ℕ := fun j => 2 + ctx.inXR.length + ctx.inYR.length - ctx.inYR.idxOf (bR j)
  obtain ⟨hfl3_GR, hst3_GR⟩ := cc_simpleFace_step_labs hM3_val hlab3_GR
  have hpR_sm : ∀ i j : Fin 16, i < j → pR i < pR j := fun i j hij => by
    dsimp only [pR, aR]
    have := dX.huR_ord ⟨15 - j.1, by omega⟩ ⟨15 - i.1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; omega))
    omega
  have hqR_sa : ∀ i j : Fin 16, i < j → qR j < qR i := fun i j hij => by
    dsimp only [qR, bR]
    have h1 := dY.hvR_ord ⟨15 - j.1, by omega⟩ ⟨15 - i.1, by omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; omega))
    have h2 := List.idxOf_lt_length_iff.mpr (dY.hvR_mem ⟨15 - j.1, by omega⟩)
    omega
  have hpqR : pR ⟨15, by omega⟩ < qR ⟨15, by omega⟩ := by
    dsimp only [pR, qR, aR, bR]
    have h1 := List.idxOf_lt_length_iff.mpr (dX.huR_mem ⟨15 - 15, by omega⟩)
    have h2 := List.idxOf_lt_length_iff.mpr (dY.hvR_mem ⟨15 - 15, by omega⟩)
    omega
  have hqR_lt : qR ⟨0, by omega⟩ < M3.faceLength (e3 f_GR2) := by
    rw [hfl3_GR]; dsimp only [qR, L_GR]; simp; omega
  have hlab_aR : ∀ j : Fin 16, M3.lab (M3.faceStep^[pR j] (e3 f_GR2)) = some (aR j) := fun j => by
    have hlt : ctx.inXR.idxOf (aR j) < ctx.inXR.length := List.idxOf_lt_length_iff.mpr (dX.huR_mem ⟨15 - j.1, by omega⟩)
    have hp_lt : pR j < L_GR.length := by dsimp only [pR, L_GR]; simp; omega
    rw [(hst3_GR (pR j) hp_lt).1]; congr 1
    dsimp only [pR, L_GR]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp only [List.length_singleton, Nat.add_sub_cancel_left, List.getElem_idxOf hlt]
  have hlab_bR : ∀ j : Fin 16, M3.lab (M3.faceStep^[qR j] (e3 f_GR2)) = some (bR j) := fun j => by
    have hlt : ctx.inYR.idxOf (bR j) < ctx.inYR.length := List.idxOf_lt_length_iff.mpr (dY.hvR_mem ⟨15 - j.1, by omega⟩)
    have hq_lt' : qR j < L_GR.length := by dsimp only [qR, L_GR]; simp; omega
    rw [(hst3_GR (qR j) hq_lt').1]; congr 1
    dsimp only [qR, L_GR]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_reverse]
    simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]
    have hidx : ctx.inYR.length - 1 - (2 + ctx.inXR.length + ctx.inYR.length - ctx.inYR.idxOf (bR j) -
        (1 + ctx.inXR.length + 2)) = ctx.inYR.idxOf (bR j) := by omega
    simp only [hidx, List.getElem_idxOf hlt]
  obtain ⟨M_flip, e4, stripR, rchR, hMf_val, hMf_chi_eq, hMf_node, h4_lab, h4_t0, h4_t2, h4_se,
    h4_rch_new, h4_rch_disj, h4_unt, h4_stripS, h4_stripDisj, h4_rch_props, h4_jcls, h4_allz, h4_old_or_ch⟩ :=
    addLadderRungs_full (k := 16) (by decide) hM3_val hS3_GR aR bR pR qR hpR_sm hqR_sa hpqR hqR_lt hlab_aR hlab_bR
  -- Definitions of the 6 regions in `M_flip`:
  let f_out := e4 (e3 f_out2)
  let f_ctr := e4 (e3 f_ctr2)
  let stripL : Fin 17 → Fin M_flip.F := fun t => e4 (stripL3 t)
  let rchL : Fin 16 → Fin M_flip.F := fun j => e4 (rchL3 j)
  let embX : ∀ z : Fin MX.F, ¬ MX.SameFace bX z → Fin M_flip.F :=
    fun z hz => e4 (e3 (inL2 (inR1 z hz) (h1_ne_RY_X z hz)))
  let embY : ∀ z : Fin MY.F, ¬ MY.SameFace bY z → Fin M_flip.F :=
    fun z hz => e4 (e3 (inR2 z hz))
  -- Helper untouchedness in `M2` and `M3`:
  have h2_ne_GL_X : ∀ a ha, ¬ M2.SameFace f_GL2 (inL2 (inR1 a ha) (h1_ne_RY_X a ha)) := fun a ha h =>
    h1LR_sf f_GL0 h0_ne_RX_GL a ha ((h2L_sf _ _ _ _).mp h)
  have h2_ne_GL_Y : ∀ b hb, ¬ M2.SameFace f_GL2 (inR2 b hb) := fun b hb h =>
    h2LR_sf f_GL1 h1_ne_RY_GL b hb h
  have h3_ne_GR_out : ¬ M3.SameFace (e3 f_GR2) (e3 f_out2) := fun h =>
    hdisj0.2.2.1 ((h1L_sf _ _ _ _).mp ((h2L_sf _ _ _ _).mp ((h3_unt _ h2_ne_GL_GR).2.1 _ |>.mp h))).symm
  have h3_ne_GR_ctr : ¬ M3.SameFace (e3 f_GR2) (e3 f_ctr2) := fun h =>
    hdisj0.2.2.2.2.2.2.1 ((h1L_sf _ _ _ _).mp ((h2L_sf _ _ _ _).mp ((h3_unt _ h2_ne_GL_GR).2.1 _ |>.mp h))).symm
  have h3_ne_GR_X : ∀ a ha, ¬ M3.SameFace (e3 f_GR2) (e3 (inL2 (inR1 a ha) (h1_ne_RY_X a ha))) := fun a ha h =>
    h1LR_sf f_GR0 h0_ne_RX_GR a ha ((h2L_sf _ _ _ _).mp ((h3_unt _ h2_ne_GL_GR).2.1 _ |>.mp h))
  have h3_ne_GR_Y : ∀ b hb, ¬ M3.SameFace (e3 f_GR2) (e3 (inR2 b hb)) := fun b hb h =>
    h2LR_sf f_GR1 h1_ne_RY_GR b hb ((h3_unt _ h2_ne_GL_GR).2.1 _ |>.mp h)
  have h3_ne_GR_stripL : ∀ t : Fin 17, ¬ M3.SameFace (e3 f_GR2) (stripL3 t) := fun t h =>
    (h3_unt f_GR2 h2_ne_GL_GR).1 t h.symm
  -- Basic properties of `M_flip`:
  have hMf_chi : M_flip.eulerChar = 2 := by rw [hMf_chi_eq, hM3_chi_eq, hM2_chi]
  have hnode_iff : ∀ u, M_flip.IsNode u ↔ MX.IsNode u ∨ MY.IsNode u := fun u => by
    rw [hMf_node, hM3_node, hM2_node, hM1_node, hM0_node_XY]
    constructor
    · rintro (((hx | hy) | hX) | hY)
      · exact Or.inl (hbdryX_node u hx)
      · exact Or.inr (hbdryY_node u hy)
      · exact Or.inl hX
      · exact Or.inr hY
    · rintro (hX | hY)
      · exact Or.inl (Or.inr hX)
      · exact Or.inr hY
  -- Complete 6-region partition of ALL flags `z : Fin M_flip.F`!
  have hall_regions : ∀ z : Fin M_flip.F,
      M_flip.SameFace f_out z ∨ M_flip.SameFace f_ctr z ∨
      (∃ a ha, z = embX a ha) ∨ (∃ b hb, z = embY b hb) ∨
      (∃ t : Fin 17, M_flip.SameFace (stripL t) z) ∨ (∃ t : Fin 17, M_flip.SameFace (stripR t) z) := by
    intro z
    rcases h4_allz z with ⟨w3, rfl, hw3_nGR⟩ | ⟨t, ht⟩
    · rcases h3_allz w3 with ⟨w2, rfl, hw2_nGL⟩ | ⟨t, ht⟩
      · rcases h2_cases w2 with ⟨w1, hw1_nRY, rfl⟩ | ⟨b, hb, rfl⟩
        · rcases h1_cases w1 with ⟨w0, hw0_nRX, rfl⟩ | ⟨a, ha, rfl⟩
          · rcases hM0_cov w0 with h | h | h | h | h | h
            · left; exact ((h4_unt _ h3_ne_GR_out).2.1 _).mpr (((h3_unt _ h2_ne_GL_out).2.1 _).mpr
                ((h2L_sf _ _ _ _).mpr ((h1L_sf _ _ _ _).mpr h)))
            · right; left; exact ((h4_unt _ h3_ne_GR_ctr).2.1 _).mpr (((h3_unt _ h2_ne_GL_ctr).2.1 _).mpr
                ((h2L_sf _ _ _ _).mpr ((h1L_sf _ _ _ _).mpr h)))
            · exact (hw0_nRX h).elim
            · exact (hw3_nGR (((h3_unt _ h2_ne_GL_GR).2.1 _).mpr ((h2L_sf _ _ _ _).mpr ((h1L_sf _ _ _ _).mpr h)))).elim
            · exact (hw1_nRY ((h1L_sf _ _ _ _).mpr h)).elim
            · exact (hw2_nGL ((h2L_sf _ _ _ _).mpr ((h1L_sf _ _ _ _).mpr h))).elim
          · right; right; left; exact ⟨a, ha, rfl⟩
        · right; right; right; left; exact ⟨b, hb, rfl⟩
      · right; right; right; right; left
        exact ⟨t, ((h4_unt _ (h3_ne_GR_stripL t)).2.1 _).mpr ht⟩
    · right; right; right; right; right; exact ⟨t, ht⟩
  -- Embedding preservation properties for `embX` and `embY`:
  have hembX_lab : ∀ z hz, M_flip.lab (embX z hz) = MX.lab z := fun z hz => by
    dsimp only [embX]; rw [h4_lab, h3_lab, h2L_lab, h1R_lab]
  have hembY_lab : ∀ z hz, M_flip.lab (embY z hz) = MY.lab z := fun z hz => by
    dsimp only [embY]; rw [h4_lab, h3_lab, h2R_lab]
  have hembX_t0 : ∀ z hz, M_flip.t0 (embX z hz) =
      embX (MX.t0 z) (fun h => hz (h.trans (MX.toMap.sameFace_t0 z).symm)) := fun z hz => by
    dsimp only [embX]; simp only [h4_t0, h3_t0, h2L_t0, h1R_t0]
  have hembY_t0 : ∀ z hz, M_flip.t0 (embY z hz) =
      embY (MY.t0 z) (fun h => hz (h.trans (MY.toMap.sameFace_t0 z).symm)) := fun z hz => by
    dsimp only [embY]; simp only [h4_t0, h3_t0, h2R_t0]
  have hembX_t2_int : ∀ z hz (ht2 : ¬ MX.SameFace bX (MX.t2 z)),
      M_flip.t2 (embX z hz) = embX (MX.t2 z) ht2 := fun z hz ht2 => by
    dsimp only [embX]
    rw [h4_t2, h3_t2, h2L_t2 _ _ (by rw [h1R_t2 z hz ht2]; exact h1_ne_RY_X _ _)]
    simp only [h1R_t2 z hz ht2]
  have hembY_t2_int : ∀ z hz (ht2 : ¬ MY.SameFace bY (MY.t2 z)),
      M_flip.t2 (embY z hz) = embY (MY.t2 z) ht2 := fun z hz ht2 => by
    dsimp only [embY]; rw [h4_t2, h3_t2, h2R_t2 z hz ht2]
  have hembX_sf : ∀ a ha b hb, M_flip.SameFace (embX a ha) (embX b hb) ↔ MX.SameFace a b := fun a ha b hb =>
    ((h4_unt _ (h3_ne_GR_X a ha)).2.1 _).trans
      (((h3_unt _ (h2_ne_GL_X a ha)).2.1 _).trans
      ((h2L_sf _ _ _ _).trans (h1R_sf a ha b hb)))
  have hembY_sf : ∀ a ha b hb, M_flip.SameFace (embY a ha) (embY b hb) ↔ MY.SameFace a b := fun a ha b hb =>
    ((h4_unt _ (h3_ne_GR_Y a ha)).2.1 _).trans
      (((h3_unt _ (h2_ne_GL_Y a ha)).2.1 _).trans (h2R_sf a ha b hb))
  -- Disjointness across all 6 regions:
  have hdisj_X_Y : ∀ a ha b hb, ¬ M_flip.SameFace (embX a ha) (embY b hb) := fun a ha b hb h =>
    h2LR_sf _ _ b hb (((h3_unt _ (h2_ne_GL_X a ha)).2.1 _).mp (((h4_unt _ (h3_ne_GR_X a ha)).2.1 _).mp h))
  have hdisj_X_out : ∀ a ha, ¬ M_flip.SameFace (embX a ha) f_out := fun a ha h =>
    h1LR_sf f_out0 h0_ne_RX_out a ha ((h2L_sf _ _ _ _).mp (((h3_unt _ (h2_ne_GL_X a ha)).2.1 _).mp (((h4_unt _ (h3_ne_GR_X a ha)).2.1 _).mp h))).symm
  have hdisj_X_ctr : ∀ a ha, ¬ M_flip.SameFace (embX a ha) f_ctr := fun a ha h =>
    h1LR_sf f_ctr0 h0_ne_RX_ctr a ha ((h2L_sf _ _ _ _).mp (((h3_unt _ (h2_ne_GL_X a ha)).2.1 _).mp (((h4_unt _ (h3_ne_GR_X a ha)).2.1 _).mp h))).symm
  have hdisj_Y_out : ∀ b hb, ¬ M_flip.SameFace (embY b hb) f_out := fun b hb h =>
    h2LR_sf f_out1 h1_ne_RY_out b hb (((h3_unt _ (h2_ne_GL_Y b hb)).2.1 _).mp (((h4_unt _ (h3_ne_GR_Y b hb)).2.1 _).mp h)).symm
  have hdisj_Y_ctr : ∀ b hb, ¬ M_flip.SameFace (embY b hb) f_ctr := fun b hb h =>
    h2LR_sf f_ctr1 h1_ne_RY_ctr b hb (((h3_unt _ (h2_ne_GL_Y b hb)).2.1 _).mp (((h4_unt _ (h3_ne_GR_Y b hb)).2.1 _).mp h)).symm
  have hout_ne_ctr : ¬ M_flip.SameFace f_out f_ctr := fun h =>
    hdisj0.1 ((h1L_sf _ _ _ _).mp ((h2L_sf _ _ _ _).mp (((h3_unt _ h2_ne_GL_out).2.1 _).mp (((h4_unt _ h3_ne_GR_out).2.1 _).mp h))))
  have hstripL_out_ctr : ∀ t : Fin 17, ¬ M_flip.SameFace (stripL t) f_out ∧ ¬ M_flip.SameFace (stripL t) f_ctr := fun t =>
    ⟨fun h => (h3_unt f_out2 h2_ne_GL_out).1 t (((h4_unt _ (h3_ne_GR_stripL t)).2.1 _).mp h),
     fun h => (h3_unt f_ctr2 h2_ne_GL_ctr).1 t (((h4_unt _ (h3_ne_GR_stripL t)).2.1 _).mp h)⟩
  have hstripR_out_ctr : ∀ t : Fin 17, ¬ M_flip.SameFace (stripR t) f_out ∧ ¬ M_flip.SameFace (stripR t) f_ctr := fun t =>
    ⟨(h4_unt _ h3_ne_GR_out).1 t, (h4_unt _ h3_ne_GR_ctr).1 t⟩
  have hstripL_XY : ∀ t : Fin 17, (∀ a ha, ¬ M_flip.SameFace (stripL t) (embX a ha)) ∧
      (∀ b hb, ¬ M_flip.SameFace (stripL t) (embY b hb)) := fun t =>
    ⟨fun a ha h => (h3_unt _ (h2_ne_GL_X a ha)).1 t (((h4_unt _ (h3_ne_GR_stripL t)).2.1 _).mp h),
     fun b hb h => (h3_unt _ (h2_ne_GL_Y b hb)).1 t (((h4_unt _ (h3_ne_GR_stripL t)).2.1 _).mp h)⟩
  have hstripR_XY : ∀ t : Fin 17, (∀ a ha, ¬ M_flip.SameFace (stripR t) (embX a ha)) ∧
      (∀ b hb, ¬ M_flip.SameFace (stripR t) (embY b hb)) := fun t =>
    ⟨fun a ha => (h4_unt _ (h3_ne_GR_X a ha)).1 t, fun b hb => (h4_unt _ (h3_ne_GR_Y b hb)).1 t⟩
  have hstripL_R : ∀ t₁ t₂ : Fin 17, ¬ M_flip.SameFace (stripL t₁) (stripR t₂) := fun t₁ t₂ h =>
    (h4_unt _ (h3_ne_GR_stripL t₁)).1 t₂ h.symm
  have hembX_sf_mem : ∀ a ha (z : Fin M_flip.F), M_flip.SameFace (embX a ha) z →
      ∃ (b : Fin MX.F) (hb : ¬ MX.SameFace bX b), z = embX b hb ∧ MX.SameFace a b := by
    intro a ha z hsf
    rcases hall_regions z with h | h | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (hdisj_X_out a ha (hsf.trans h.symm)).elim
    · exact (hdisj_X_ctr a ha (hsf.trans h.symm)).elim
    · exact ⟨b, hb, rfl, (hembX_sf a ha b hb).mp hsf⟩
    · exact (hdisj_X_Y a ha b hb hsf).elim
    · exact ((hstripL_XY t).1 a ha (ht.trans hsf.symm)).elim
    · exact ((hstripR_XY t).1 a ha (ht.trans hsf.symm)).elim
  have hembY_sf_mem : ∀ a ha (z : Fin M_flip.F), M_flip.SameFace (embY a ha) z →
      ∃ (b : Fin MY.F) (hb : ¬ MY.SameFace bY b), z = embY b hb ∧ MY.SameFace a b := by
    intro a ha z hsf
    rcases hall_regions z with h | h | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (hdisj_Y_out a ha (hsf.trans h.symm)).elim
    · exact (hdisj_Y_ctr a ha (hsf.trans h.symm)).elim
    · exact (hdisj_X_Y b hb a ha hsf.symm).elim
    · exact ⟨b, hb, rfl, (hembY_sf a ha b hb).mp hsf⟩
    · exact ((hstripL_XY t).2 a ha (ht.trans hsf.symm)).elim
    · exact ((hstripR_XY t).2 a ha (ht.trans hsf.symm)).elim
  have hembX_se_int : ∀ a ha b hb (ha2 : ¬ MX.SameFace bX (MX.t2 a)),
      M_flip.SameEdge (embX a ha) (embX b hb) ↔ MX.SameEdge a b := fun a ha b hb ha2 => by
    dsimp only [embX]
    rw [h4_se, h3_se, h2L_se _ _ _ _ (by rw [h1R_t2 a ha ha2]; exact h1_ne_RY_X _ _), h1R_se a ha b hb ha2]
  have hembY_se_int : ∀ a ha b hb (ha2 : ¬ MY.SameFace bY (MY.t2 a)),
      M_flip.SameEdge (embY a ha) (embY b hb) ↔ MY.SameEdge a b := fun a ha b hb ha2 => by
    dsimp only [embY]
    rw [h4_se, h3_se, h2R_se a ha b hb ha2]
  have hrungL_props : ∀ j : Fin 16,
      M_flip.SameFace (stripL j.castSucc) (rchL j) ∧
      M_flip.SameFace (stripL j.succ) (M_flip.t2 (rchL j)) ∧
      M_flip.lab (rchL j) = some (dY.vL ⟨15 - j.1, by omega⟩) ∧
      M_flip.lab (M_flip.t0 (rchL j)) = some (dX.uL ⟨15 - j.1, by omega⟩) ∧
      M_flip.AppearsAround (stripL j.castSucc) [dY.vL ⟨15 - j.1, by omega⟩, dX.uL ⟨15 - j.1, by omega⟩] := fun j => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h3_rch_props j
    refine ⟨((h4_unt _ (h3_ne_GR_stripL j.castSucc)).2.1 _).mpr h1,
      by dsimp only [stripL, rchL]; rw [h4_t2]; exact ((h4_unt _ (h3_ne_GR_stripL j.succ)).2.1 _).mpr h2,
      (h4_lab _).trans h3, by dsimp only [rchL]; rw [h4_t0, h4_lab]; exact h4,
      (h4_unt _ (h3_ne_GR_stripL j.castSucc)).2.2.2.2 _ h5⟩
  have hrung_se_disj :
      (∀ j : Fin 16, ∀ a ha, ¬ M_flip.SameEdge (rchL j) (embX a ha)) ∧
      (∀ j : Fin 16, ∀ b hb, ¬ M_flip.SameEdge (rchL j) (embY b hb)) ∧
      (∀ j : Fin 16, ∀ a ha, ¬ M_flip.SameEdge (rchR j) (embX a ha)) ∧
      (∀ j : Fin 16, ∀ b hb, ¬ M_flip.SameEdge (rchR j) (embY b hb)) ∧
      (∀ j₁ j₂ : Fin 16, j₁ ≠ j₂ → ¬ M_flip.SameEdge (rchL j₁) (rchL j₂)) ∧
      (∀ j₁ j₂ : Fin 16, j₁ ≠ j₂ → ¬ M_flip.SameEdge (rchR j₁) (rchR j₂)) ∧
      (∀ j₁ j₂ : Fin 16, ¬ M_flip.SameEdge (rchL j₁) (rchR j₂)) := by
    refine ⟨fun j a ha h => h3_rch_new j _ ((h4_se _ _).mp h),
      fun j b hb h => h3_rch_new j _ ((h4_se _ _).mp h),
      fun j a ha => h4_rch_new j _, fun j b hb => h4_rch_new j _,
      fun j₁ j₂ hne h => h3_rch_disj j₁ j₂ hne ((h4_se _ _).mp h), h4_rch_disj,
      fun j₁ j₂ h => h4_rch_new j₂ (rchL3 j₁) h.symm⟩
  -- Step 6: Base 16-cycles `Γ_base m`
  let Γ_base (m : Fin 16) : List (Fin M_flip.F) :=
    List.ofFn (fun k : Fin (dX.Φ_AX m).length => embX ((dX.Φ_AX m)[k.1]'k.2) (dX.hΦ_off_b m _ (List.getElem_mem k.2)).1) ++
    [rchR ⟨15 - m.1, by omega⟩] ++
    List.ofFn (fun k : Fin (dY.Φ_AY m).length => embY ((dY.Φ_AY m)[k.1]'k.2) (dY.hΦ_off_b m _ (List.getElem_mem k.2)).1) ++
    [rchL ⟨15 - m.1, by omega⟩]
  have hΓ_base_cyc : ∀ m : Fin 16, M_flip.IsCycle (Γ_base m) := fun m => by
    have hm := m.2
    have h15 : (⟨15 - (15 - m.1), by omega⟩ : Fin 16) = m := by apply Fin.ext; dsimp only; omega
    exact cc_flipMap_baseCycle_isCycle hMf_val hMX_MY_disj embX embY
      hembX_lab hembX_t0 hembY_lab hembY_t0
      (dX.hΦ_pos m) (dX.hnds_len m) (dX.hnds_nd m) (dX.hnds_ends m)
      (fun c hc => (dX.hΦ_off_b m c hc).1) (dX.hΦ_st m)
      (dY.hΦ_pos m) (dY.hnds_len m) (dY.hnds_nd m) (dY.hnds_ends m)
      (fun c hc => (dY.hΦ_off_b m c hc).1) (dY.hΦ_st m)
      ⟨by simpa only [aR, h15] using (h4_rch_props ⟨15 - m.1, by omega⟩).2.2.1,
       by simpa only [bR, h15] using (h4_rch_props ⟨15 - m.1, by omega⟩).2.2.2.1⟩
      ⟨by simpa only [h15] using (hrungL_props ⟨15 - m.1, by omega⟩).2.2.1,
       by simpa only [h15] using (hrungL_props ⟨15 - m.1, by omega⟩).2.2.2.1⟩
  -- Classify any non-rung-chord edge of `stripL t` and `stripR t`:
  have hstripL_disj_flip : ∀ t₁ t₂ : Fin 17, t₁ ≠ t₂ → ¬ M_flip.SameFace (stripL t₁) (stripL t₂) := fun t₁ t₂ hne h =>
    h3_stripDisj t₁ t₂ hne (((h4_unt _ (h3_ne_GR_stripL t₁)).2.1 _).mp h)
  have hstripL_edge_idx : ∀ (t : Fin 17) (z : Fin M_flip.F), M_flip.SameFace (stripL t) z →
      (∃ cut : Fin 16, M_flip.SameEdge z (rchL cut)) ∨
      ∃ (j : ℕ) (hj : j < L_GL.length) (hn : (j + 1) % L_GL.length < L_GL.length),
        (M_flip.lab z = some (L_GL[j]'hj) ∧ M_flip.lab (M_flip.t0 z) = some (L_GL[(j + 1) % L_GL.length]'hn) ∨
         M_flip.lab z = some (L_GL[(j + 1) % L_GL.length]'hn) ∧ M_flip.lab (M_flip.t0 z) = some (L_GL[j]'hj)) ∧
        (∀ m : Fin 16, 15 - m.1 < t.1 ↔
          1 + ctx.inYL.idxOf (dY.vL m) ≤ j ∧ j < 2 + ctx.inYL.length + ctx.inXL.length - ctx.inXL.idxOf (dX.uL m)) := by
    intro t z htz
    rcases h4_allz z with ⟨w3, rfl, _⟩ | ⟨t', ht'⟩
    · have ht3 : M3.SameFace (stripL3 t) w3 := ((h4_unt _ (h3_ne_GR_stripL t)).2.1 _).mp htz
      rcases h3_old_or_ch w3 with ⟨w2, rfl⟩ | ⟨cut, hcut⟩
      · right
        have hsf2 : M2.SameFace f_GL2 w2 := by
          by_contra hnot; exact (h3_unt w2 hnot).1 t ht3
        obtain ⟨j, hj, hcase⟩ := cc_simpleFace_flag_cases hM2_val hlab2_GL hsf2
        obtain ⟨t0, ht0_sf, ht0_cut⟩ := h3_jcls j (hfl2_GL.symm ▸ hj)
        have ht_eq : t = t0 := by
          by_contra hne
          have hsf_t0 : M3.SameFace (stripL3 t) (e3 (M2.faceStep^[j] f_GL2)) := by
            rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
            · exact ht3
            · rw [← h3_t0] at ht3; exact ht3.trans (M3.toMap.sameFace_t0 _).symm
          exact h3_stripDisj t t0 hne (hsf_t0.trans ht0_sf.symm)
        subst ht_eq
        refine ⟨j, hj, Nat.mod_lt _ (by omega), ?_, fun m => ?_⟩
        · rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
          · left; exact ⟨(h4_lab _).trans ((h3_lab _).trans h1),
              by rw [h4_t0, h3_t0, h4_lab, h3_lab]; exact h2⟩
          · right; exact ⟨(h4_lab _).trans ((h3_lab _).trans h1),
              by rw [h4_t0, h3_t0, h4_lab, h3_lab]; exact h2⟩
        · have hm := m.2
          have h15 : (⟨15 - (15 - m.1), by omega⟩ : Fin 16) = m := by apply Fin.ext; dsimp only; omega
          have hc := ht0_cut ⟨15 - m.1, by omega⟩
          dsimp only [pL, qL, aL, bL] at hc; rwa [h15] at hc
      · exact Or.inl ⟨cut, (h4_se _ _).mpr hcut⟩
    · exact (hstripL_R t t' (htz.trans ht'.symm)).elim
  have hstripR_edge_idx : ∀ (t : Fin 17) (z : Fin M_flip.F), M_flip.SameFace (stripR t) z →
      (∃ cut : Fin 16, M_flip.SameEdge z (rchR cut)) ∨
      ∃ (j : ℕ) (hj : j < L_GR.length) (hn : (j + 1) % L_GR.length < L_GR.length),
        (M_flip.lab z = some (L_GR[j]'hj) ∧ M_flip.lab (M_flip.t0 z) = some (L_GR[(j + 1) % L_GR.length]'hn) ∨
         M_flip.lab z = some (L_GR[(j + 1) % L_GR.length]'hn) ∧ M_flip.lab (M_flip.t0 z) = some (L_GR[j]'hj)) ∧
        (∀ m : Fin 16, 15 - m.1 < t.1 ↔
          1 + ctx.inXR.idxOf (dX.uR m) ≤ j ∧ j < 2 + ctx.inXR.length + ctx.inYR.length - ctx.inYR.idxOf (dY.vR m)) := by
    intro t z htz
    rcases h4_old_or_ch z with ⟨w3, rfl⟩ | ⟨cut, hcut⟩
    · right
      have hsf3 : M3.SameFace (e3 f_GR2) w3 := by
        by_contra hnot; exact (h4_unt w3 hnot).1 t htz
      obtain ⟨j, hj, hcase⟩ := cc_simpleFace_flag_cases hM3_val hlab3_GR hsf3
      obtain ⟨t0, ht0_sf, ht0_cut⟩ := h4_jcls j (hfl3_GR.symm ▸ hj)
      have ht_eq : t = t0 := by
        by_contra hne
        have hsf_t0 : M_flip.SameFace (stripR t) (e4 (M3.faceStep^[j] (e3 f_GR2))) := by
          rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
          · exact htz
          · rw [← h4_t0] at htz; exact htz.trans (M_flip.toMap.sameFace_t0 _).symm
        exact h4_stripDisj t t0 hne (hsf_t0.trans ht0_sf.symm)
      subst ht_eq
      refine ⟨j, hj, Nat.mod_lt _ (by omega), ?_, fun m => ?_⟩
      · rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
        · left; exact ⟨(h4_lab _).trans h1, by rw [h4_t0, h4_lab]; exact h2⟩
        · right; exact ⟨(h4_lab _).trans h1, by rw [h4_t0, h4_lab]; exact h2⟩
      · have hm := m.2
        have h15 : (⟨15 - (15 - m.1), by omega⟩ : Fin 16) = m := by apply Fin.ext; dsimp only; omega
        have hc := ht0_cut ⟨15 - m.1, by omega⟩
        dsimp only [pR, qR, aR, bR] at hc; rwa [h15] at hc
    · exact Or.inl ⟨cut, hcut⟩
  exact ⟨⟨M_flip, hMf_val, hMf_chi, f_out, f_ctr,
    (h4_unt _ h3_ne_GR_out).2.2.2.1 ((h3_unt _ h2_ne_GL_out).2.2.2.1 hS2_out),
    (h4_unt _ h3_ne_GR_ctr).2.2.2.1 ((h3_unt _ h2_ne_GL_ctr).2.2.2.1 hS2_ctr),
    (h4_unt _ h3_ne_GR_out).2.2.1.trans ((h3_unt _ h2_ne_GL_out).2.2.1.trans hlab2_out),
    (h4_unt _ h3_ne_GR_ctr).2.2.1.trans ((h3_unt _ h2_ne_GL_ctr).2.2.1.trans hlab2_ctr),
    hlabs_bX, hlabs_bY, hout_ne_ctr,
    embX, embY, stripL, stripR, rchL, rchR, hnode_iff, hall_regions,
    hembX_lab, hembX_t0, hembX_t2_int, hembX_sf, hembX_sf_mem, hembX_se_int,
    fun z hz ω happ => (h4_unt _ (h3_ne_GR_X z hz)).2.2.2.2 ω
      ((h3_unt _ (h2_ne_GL_X z hz)).2.2.2.2 ω (h2L_app _ _ ω (h1R_app z hz ω happ))),
    hembY_lab, hembY_t0, hembY_t2_int, hembY_sf, hembY_sf_mem, hembY_se_int,
    fun z hz ω happ => (h4_unt _ (h3_ne_GR_Y z hz)).2.2.2.2 ω
      ((h3_unt _ (h2_ne_GL_Y z hz)).2.2.2.2 ω (h2R_app z hz ω happ)),
    hdisj_X_Y, hdisj_X_out, hdisj_X_ctr, hdisj_Y_out, hdisj_Y_ctr,
    fun t => (h4_unt _ (h3_ne_GR_stripL t)).2.2.2.1 (h3_stripS t), h4_stripS,
    hstripL_disj_flip, h4_stripDisj, hstripL_out_ctr, hstripR_out_ctr,
    hstripL_XY, hstripR_XY, hstripL_R,
    hrungL_props, h4_rch_props, hrung_se_disj, hstripL_edge_idx, hstripR_edge_idx,
    Γ_base, fun _ => rfl, hΓ_base_cyc⟩⟩

/-- Build `FlipMapData` by verifying the unified `InDisk m` invariant on `FlipMapSkel`. -/
public theorem cc_build_flipMapData {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx) :
    Nonempty (FlipMapData hs18 ctx dX dY) := by
  classical
  obtain ⟨⟨M_flip, hMf_val, hMf_chi, f_out, f_ctr, hS_out, hS_ctr, hlab_out_flip, hlab_ctr_flip,
    hlabs_bX, hlabs_bY, hout_ne_ctr, embX, embY, stripL, stripR, rchL, rchR, hnode_iff, hall_regions,
    hembX_lab, hembX_t0, hembX_t2_int, hembX_sf, hembX_sf_mem, hembX_se_int, hembX_app,
    hembY_lab, hembY_t0, hembY_t2_int, hembY_sf, hembY_sf_mem, hembY_se_int, hembY_app,
    hdisj_X_Y, hdisj_X_out, hdisj_X_ctr, hdisj_Y_out, hdisj_Y_ctr,
    hstripL_simple, hstripR_simple, hstripL_disj_flip, h4_stripDisj,
    hstripL_out_ctr, hstripR_out_ctr, hstripL_XY, hstripR_XY, hstripL_R,
    hrungL_props, h4_rch_props, hrung_se_disj, hstripL_edge_idx, hstripR_edge_idx,
    Γ_base, hΓ_base_eq, hΓ_base_cyc⟩⟩ := cc_build_flipMapSkel hs18 ctx dX dY
  let MX := ccMRecX ctx; let bX := ccBX ctx
  let MY := ccMRecY ctx; let bY := ccBY ctx
  let bdryX : List ℕ :=
    [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse
  let bdryY : List ℕ :=
    [ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse
  let L_out : List ℕ := [ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]
  let L_ctr : List ℕ := [ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse
  let L_GL : List ℕ := [ctx.yYL] ++ ctx.inYL ++ [ctx.vYL, ctx.vXL] ++ ctx.inXL.reverse ++ [ctx.xXL]
  let L_GR : List ℕ := [ctx.xXR] ++ ctx.inXR ++ [ctx.vXR, ctx.vYR] ++ ctx.inYR.reverse ++ [ctx.yYR]
  have hMX_val : MX.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle
  have hMY_val : MY.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle
  -- Step 7: Unified `InDisk m` invariant in `M_flip`!
  let InDisk (m : Fin 16) (z : Fin M_flip.F) : Prop :=
    M_flip.SameFace f_ctr z ∨
    (∃ a ha, z = embX a ha ∧ dX.InDiskX m a) ∨
    (∃ b hb, z = embY b hb ∧ dY.InDiskY m b) ∨
    (∃ t : Fin 17, M_flip.SameFace (stripL t) z ∧ 15 - m.1 < t.1) ∨
    (∃ t : Fin 17, M_flip.SameFace (stripR t) z ∧ 15 - m.1 < t.1)
  have hInDisk_ctr : ∀ m, InDisk m f_ctr := fun m => Or.inl (M_flip.toMap.sameFace_refl _)
  have hInDisk_out : ∀ m, ¬ InDisk m f_out := fun m h => by
    rcases h with h | ⟨a, ha, he, _⟩ | ⟨b, hb, he, _⟩ | ⟨t, ht, _⟩ | ⟨t, ht, _⟩
    · exact hout_ne_ctr h.symm
    · exact hdisj_X_out a ha (he ▸ M_flip.toMap.sameFace_refl _)
    · exact hdisj_Y_out b hb (he ▸ M_flip.toMap.sameFace_refl _)
    · exact (hstripL_out_ctr t).1 ht
    · exact (hstripR_out_ctr t).1 ht
  have hInDiskX_sf : ∀ m {u v : Fin MX.F}, MX.SameFace u v → (dX.InDiskX m u ↔ dX.InDiskX m v) := by
    intro m u v hsf
    have he := Map.sameFace_iff_eqvGen.mp hsf; clear hsf
    induction he with
    | rel _ _ h => exact dX.hInDisk_fStep m _ _ h
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hInDiskY_sf : ∀ m {u v : Fin MY.F}, MY.SameFace u v → (dY.InDiskY m u ↔ dY.InDiskY m v) := by
    intro m u v hsf
    have he := Map.sameFace_iff_eqvGen.mp hsf; clear hsf
    induction he with
    | rel _ _ h => exact dY.hInDisk_fStep m _ _ h
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hInDisk_X_iff : ∀ m a ha, InDisk m (embX a ha) ↔ dX.InDiskX m a := fun m a ha =>
    ⟨fun h => by
      rcases h with h | ⟨a', ha', heq, hind⟩ | ⟨b, hb, heq, _⟩ | ⟨t, ht, _⟩ | ⟨t, ht, _⟩
      · exact (hdisj_X_ctr a ha h.symm).elim
      · exact (hInDiskX_sf m ((hembX_sf a ha a' ha').mp (heq ▸ M_flip.toMap.sameFace_refl _))).mpr hind
      · exact (hdisj_X_Y a ha b hb (heq ▸ M_flip.toMap.sameFace_refl _)).elim
      · exact ((hstripL_XY t).1 a ha ht).elim
      · exact ((hstripR_XY t).1 a ha ht).elim,
     fun h => Or.inr (Or.inl ⟨a, ha, rfl, h⟩)⟩
  have hInDisk_Y_iff : ∀ m b hb, InDisk m (embY b hb) ↔ dY.InDiskY m b := fun m b hb =>
    ⟨fun h => by
      rcases h with h | ⟨a, ha, heq, _⟩ | ⟨b', hb', heq, hind⟩ | ⟨t, ht, _⟩ | ⟨t, ht, _⟩
      · exact (hdisj_Y_ctr b hb h.symm).elim
      · exact (hdisj_X_Y a ha b hb (heq.symm ▸ M_flip.toMap.sameFace_refl _)).elim
      · exact (hInDiskY_sf m ((hembY_sf b hb b' hb').mp (heq ▸ M_flip.toMap.sameFace_refl _))).mpr hind
      · exact ((hstripL_XY t).2 b hb ht).elim
      · exact ((hstripR_XY t).2 b hb ht).elim,
     fun h => Or.inr (Or.inr (Or.inl ⟨b, hb, rfl, h⟩))⟩
  have hInDisk_stripL_iff : ∀ m (t : Fin 17) z, M_flip.SameFace (stripL t) z → (InDisk m z ↔ 15 - m.1 < t.1) := by
    intro m t z htz
    constructor
    · rintro (h | ⟨a, ha, rfl, _⟩ | ⟨b, hb, rfl, _⟩ | ⟨t', ht', hlt⟩ | ⟨t', ht', _⟩)
      · exact ((hstripL_out_ctr t).2 (htz.trans h.symm)).elim
      · exact ((hstripL_XY t).1 a ha htz).elim
      · exact ((hstripL_XY t).2 b hb htz).elim
      · have hteq : t = t' := by
          by_contra hne; exact hstripL_disj_flip t t' hne (htz.trans ht'.symm)
        exact hteq ▸ hlt
      · exact (hstripL_R t t' (htz.trans ht'.symm)).elim
    · exact fun hlt => Or.inr (Or.inr (Or.inr (Or.inl ⟨t, htz, hlt⟩)))
  have hInDisk_stripR_iff : ∀ m (t : Fin 17) z, M_flip.SameFace (stripR t) z → (InDisk m z ↔ 15 - m.1 < t.1) := by
    intro m t z htz
    constructor
    · rintro (h | ⟨a, ha, rfl, _⟩ | ⟨b, hb, rfl, _⟩ | ⟨t', ht', _⟩ | ⟨t', ht', hlt⟩)
      · exact ((hstripR_out_ctr t).2 (htz.trans h.symm)).elim
      · exact ((hstripR_XY t).1 a ha htz).elim
      · exact ((hstripR_XY t).2 b hb htz).elim
      · exact (hstripL_R t' t (ht'.trans htz.symm)).elim
      · have hteq : t = t' := by
          by_contra hne; exact h4_stripDisj t t' hne (htz.trans ht'.symm)
        exact hteq ▸ hlt
    · exact fun hlt => Or.inr (Or.inr (Or.inr (Or.inr ⟨t, htz, hlt⟩)))
  have hInDisk_sf : ∀ m {u v : Fin M_flip.F}, M_flip.SameFace u v → (InDisk m u ↔ InDisk m v) := by
    intro m u v huv
    rcases hall_regions u with h | h | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · have hv : M_flip.SameFace f_out v := h.trans huv
      have hnu : ¬ InDisk m u := fun hu => by
        rcases hu with h1 | ⟨a, ha, rfl, _⟩ | ⟨b, hb, rfl, _⟩ | ⟨t, ht, _⟩ | ⟨t, ht, _⟩
        · exact hout_ne_ctr (h.trans h1.symm)
        · exact hdisj_X_out a ha h.symm
        · exact hdisj_Y_out b hb h.symm
        · exact (hstripL_out_ctr t).1 (ht.trans h.symm)
        · exact (hstripR_out_ctr t).1 (ht.trans h.symm)
      have hnv : ¬ InDisk m v := fun hv1 => by
        rcases hv1 with h1 | ⟨a, ha, rfl, _⟩ | ⟨b, hb, rfl, _⟩ | ⟨t, ht, _⟩ | ⟨t, ht, _⟩
        · exact hout_ne_ctr (hv.trans h1.symm)
        · exact hdisj_X_out a ha hv.symm
        · exact hdisj_Y_out b hb hv.symm
        · exact (hstripL_out_ctr t).1 (ht.trans hv.symm)
        · exact (hstripR_out_ctr t).1 (ht.trans hv.symm)
      exact ⟨fun x => (hnu x).elim, fun x => (hnv x).elim⟩
    · exact ⟨fun _ => Or.inl (h.trans huv), fun _ => Or.inl h⟩
    · obtain ⟨a', ha', rfl, hsf⟩ := hembX_sf_mem a ha v huv
      rw [hInDisk_X_iff, hInDisk_X_iff]; exact hInDiskX_sf m hsf
    · obtain ⟨b', hb', rfl, hsf⟩ := hembY_sf_mem b hb v huv
      rw [hInDisk_Y_iff, hInDisk_Y_iff]; exact hInDiskY_sf m hsf
    · rw [hInDisk_stripL_iff m t u ht, hInDisk_stripL_iff m t v (ht.trans huv)]
    · rw [hInDisk_stripR_iff m t u ht, hInDisk_stripR_iff m t v (ht.trans huv)]
  have hbX_edge_idx : ∀ (a : Fin MX.F) (ha : ¬ MX.SameFace bX a) (ha2 : MX.SameFace bX (MX.t2 a)),
      ∃ (j : ℕ) (hj : j < bdryX.length),
        (MX.lab a = some (bdryX[j]'hj) ∧ MX.lab (MX.t0 a) = some (bdryX[(j + 1) % bdryX.length]'(Nat.mod_lt _ (by omega))) ∨
         MX.lab a = some (bdryX[(j + 1) % bdryX.length]'(Nat.mod_lt _ (by omega))) ∧ MX.lab (MX.t0 a) = some (bdryX[j]'hj)) ∧
        ∀ m : Fin 16, dX.InDiskX m a ↔
          1 + ctx.inXL.idxOf (dX.uL m) ≤ j ∧
          j < 3 + ctx.inXL.length + ctx.inG0X.length + (ctx.inXR.length - 1 - ctx.inXR.idxOf (dX.uR m)) := by
    intro a _ ha2
    obtain ⟨j, hj, hcase⟩ := cc_simpleFace_flag_cases hMX_val hlabs_bX ha2
    refine ⟨j, hj, ?_, fun m => ?_⟩
    · rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · left; exact ⟨(hMX_val.2.1 a).2.symm.trans h1,
          by rw [hMX_val.1.t0_t2] at h2; exact (hMX_val.2.1 (MX.t0 a)).2.symm.trans h2⟩
      · right; exact ⟨(hMX_val.2.1 a).2.symm.trans h1,
          by rw [hMX_val.1.t0_t2] at h2; exact (hMX_val.2.1 (MX.t0 a)).2.symm.trans h2⟩
    · rcases hcase with ⟨heq, _, _⟩ | ⟨heq, _, _⟩
      · have ha_eq : a = MX.t2 (MX.faceStep^[j] bX) := by rw [← heq, hMX_val.1.t2_t2]
        rw [ha_eq]; exact dX.hInDisk_bdry m j hj
      · have ha_eq : a = MX.t0 (MX.t2 (MX.faceStep^[j] bX)) := by
          have := congrArg MX.t2 heq; rw [hMX_val.1.t2_t2, ← hMX_val.1.t0_t2] at this; exact this
        rw [ha_eq]; exact (dX.hInDisk_fStep m (MX.t2 (MX.faceStep^[j] bX)) _ (Or.inl rfl)).symm.trans (dX.hInDisk_bdry m j hj)
  have hbY_edge_idx : ∀ (b : Fin MY.F) (hb : ¬ MY.SameFace bY b) (hb2 : MY.SameFace bY (MY.t2 b)),
      ∃ (j : ℕ) (hj : j < bdryY.length),
        (MY.lab b = some (bdryY[j]'hj) ∧ MY.lab (MY.t0 b) = some (bdryY[(j + 1) % bdryY.length]'(Nat.mod_lt _ (by omega))) ∨
         MY.lab b = some (bdryY[(j + 1) % bdryY.length]'(Nat.mod_lt _ (by omega))) ∧ MY.lab (MY.t0 b) = some (bdryY[j]'hj)) ∧
        ∀ m : Fin 16, dY.InDiskY m b ↔
          1 + ctx.inYR.idxOf (dY.vR m) ≤ j ∧
          j < 3 + ctx.inYR.length + ctx.inG0Y.length + (ctx.inYL.length - 1 - ctx.inYL.idxOf (dY.vL m)) := by
    intro b _ hb2
    obtain ⟨j, hj, hcase⟩ := cc_simpleFace_flag_cases hMY_val hlabs_bY hb2
    refine ⟨j, hj, ?_, fun m => ?_⟩
    · rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · left; exact ⟨(hMY_val.2.1 b).2.symm.trans h1,
          by rw [hMY_val.1.t0_t2] at h2; exact (hMY_val.2.1 (MY.t0 b)).2.symm.trans h2⟩
      · right; exact ⟨(hMY_val.2.1 b).2.symm.trans h1,
          by rw [hMY_val.1.t0_t2] at h2; exact (hMY_val.2.1 (MY.t0 b)).2.symm.trans h2⟩
    · rcases hcase with ⟨heq, _, _⟩ | ⟨heq, _, _⟩
      · have hb_eq : b = MY.t2 (MY.faceStep^[j] bY) := by rw [← heq, hMY_val.1.t2_t2]
        rw [hb_eq]; exact dY.hInDisk_bdry m j hj
      · have hb_eq : b = MY.t0 (MY.t2 (MY.faceStep^[j] bY)) := by
          have := congrArg MY.t2 heq; rw [hMY_val.1.t2_t2, ← hMY_val.1.t0_t2] at this; exact this
        rw [hb_eq]; exact (dY.hInDisk_fStep m (MY.t2 (MY.faceStep^[j] bY)) _ (Or.inl rfl)).symm.trans (dY.hInDisk_bdry m j hj)
  -- Node-rank classification on all 6 cube-skeleton faces (`0` = outside, `1` = on cycle `m`, `2` =
  -- inside):
  let nodeRank (m : Fin 16) : ℕ → ℕ :=
    ccNodeRank ctx.vXL ctx.vXR ctx.vYL ctx.vYR ctx.inG0X ctx.inG0Y ctx.inXL ctx.inXR ctx.inYL ctx.inYR
      (dX.uL m) (dX.uR m) (dY.vL m) (dY.vR m)
  have hrk_all := fun m : Fin 16 => cc_nodeRank_blocks ctx.hall_nodup (dX.huL_mem m) (dX.huR_mem m) (dY.hvL_mem m) (dY.hvR_mem m)
  have hrk_0 : ∀ (m : Fin 16) (u : ℕ), u ∈ [ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL] ++ ctx.inX ++ ctx.inY →
      nodeRank m u = 0 := fun m => (hrk_all m).1
  have hrk_2 : ∀ (m : Fin 16) (u : ℕ), u ∈ [ctx.vXL, ctx.vXR, ctx.vYL, ctx.vYR] ++ ctx.inG0X ++ ctx.inG0Y →
      nodeRank m u = 2 := fun m => (hrk_all m).2.1
  have hrk_bdryX : ∀ (m : Fin 16) (j : ℕ) (hj : j < bdryX.length),
      let a := 1 + ctx.inXL.idxOf (dX.uL m)
      let b := 3 + ctx.inXL.length + ctx.inG0X.length + (ctx.inXR.length - 1 - ctx.inXR.idxOf (dX.uR m))
      nodeRank m (bdryX[j]'hj) = if j < a then 0 else if j = a then 1 else if j < b then 2 else if j = b then 1 else 0 := fun m =>
    cc_rank_on_rectBdry (List.idxOf_lt_length_iff.mpr (dX.huL_mem m)) (List.idxOf_lt_length_iff.mpr (dX.huR_mem m))
      (hrk_0 m _ (by simp)) (hrk_0 m _ (by simp)) (fun u hu => hrk_0 m u (by simp [hu]))
      (hrk_2 m _ (by simp)) (hrk_2 m _ (by simp)) (fun u hu => hrk_2 m u (by simp [hu]))
      (hrk_all m).2.2.1 (hrk_all m).2.2.2.1
  have hrk_bdryY : ∀ (m : Fin 16) (j : ℕ) (hj : j < bdryY.length),
      let a := 1 + ctx.inYR.idxOf (dY.vR m)
      let b := 3 + ctx.inYR.length + ctx.inG0Y.length + (ctx.inYL.length - 1 - ctx.inYL.idxOf (dY.vL m))
      nodeRank m (bdryY[j]'hj) = if j < a then 0 else if j = a then 1 else if j < b then 2 else if j = b then 1 else 0 := fun m =>
    cc_rank_on_rectBdry (List.idxOf_lt_length_iff.mpr (dY.hvR_mem m)) (List.idxOf_lt_length_iff.mpr (dY.hvL_mem m))
      (hrk_0 m _ (by simp)) (hrk_0 m _ (by simp)) (fun u hu => hrk_0 m u (by simp [hu]))
      (hrk_2 m _ (by simp)) (hrk_2 m _ (by simp)) (fun u hu => hrk_2 m u (by simp [hu]))
      (hrk_all m).2.2.2.2.2 (hrk_all m).2.2.2.2.1
  have hrk_GL : ∀ (m : Fin 16) (j : ℕ) (hj : j < L_GL.length),
      let a := 1 + ctx.inYL.idxOf (dY.vL m)
      let b := 2 + ctx.inYL.length + ctx.inXL.length - ctx.inXL.idxOf (dX.uL m)
      nodeRank m (L_GL[j]'hj) = if j < a then 0 else if j = a then 1 else if j < b then 2 else if j = b then 1 else 0 := fun m =>
    cc_rank_on_gapBdry (List.idxOf_lt_length_iff.mpr (dY.hvL_mem m)) (List.idxOf_lt_length_iff.mpr (dX.huL_mem m))
      (hrk_0 m _ (by simp)) (hrk_0 m _ (by simp)) (hrk_2 m _ (by simp)) (hrk_2 m _ (by simp))
      (hrk_all m).2.2.2.2.1 (hrk_all m).2.2.1
  have hrk_GR : ∀ (m : Fin 16) (j : ℕ) (hj : j < L_GR.length),
      let a := 1 + ctx.inXR.idxOf (dX.uR m)
      let b := 2 + ctx.inXR.length + ctx.inYR.length - ctx.inYR.idxOf (dY.vR m)
      nodeRank m (L_GR[j]'hj) = if j < a then 0 else if j = a then 1 else if j < b then 2 else if j = b then 1 else 0 := fun m =>
    cc_rank_on_gapBdry (List.idxOf_lt_length_iff.mpr (dX.huR_mem m)) (List.idxOf_lt_length_iff.mpr (dY.hvR_mem m))
      (hrk_0 m _ (by simp)) (hrk_0 m _ (by simp)) (hrk_2 m _ (by simp)) (hrk_2 m _ (by simp))
      (hrk_all m).2.2.2.1 (hrk_all m).2.2.2.2.2
  let IsBdryFlag (z : Fin M_flip.F) : Prop :=
    M_flip.SameFace f_out z ∨ M_flip.SameFace f_ctr z ∨
    (∃ a ha, z = embX a ha ∧ MX.SameFace bX (MX.t2 a)) ∨
    (∃ b hb, z = embY b hb ∧ MY.SameFace bY (MY.t2 b)) ∨
    (∃ t : Fin 17, M_flip.SameFace (stripL t) z ∧ ¬ ∃ cut : Fin 16, M_flip.SameEdge z (rchL cut)) ∨
    (∃ t : Fin 17, M_flip.SameFace (stripR t) z ∧ ¬ ∃ cut : Fin 16, M_flip.SameEdge z (rchR cut))
  have hBdry_rank : ∀ (m : Fin 16) (z : Fin M_flip.F), IsBdryFlag z →
      ∃ u v : ℕ, M_flip.lab z = some u ∧ M_flip.lab (M_flip.t0 z) = some v ∧
        (InDisk m z ↔ 3 ≤ nodeRank m u + nodeRank m v) := by
    intro m z hz
    have hmem_out : ∀ u ∈ L_out, u ∈ [ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL] ++ ctx.inX ++ ctx.inY := fun u hu => by
      simp only [L_out, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with ((((h | h) | (h | h)) | h) | h) <;> simp [h]
    have hmem_ctr : ∀ u ∈ L_ctr, u ∈ [ctx.vXL, ctx.vXR, ctx.vYL, ctx.vYR] ++ ctx.inG0X ++ ctx.inG0Y := fun u hu => by
      simp only [L_ctr, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with ((((h | h) | h) | (h | h)) | h) <;> simp [h]
    rcases hz with h | h | ⟨a, ha, rfl, ha2⟩ | ⟨b, hb, rfl, hb2⟩ | ⟨t, ht, hno⟩ | ⟨t, ht, hno⟩
    · obtain ⟨j, hj, hcase⟩ := cc_simpleFace_flag_cases hMf_val hlab_out_flip h
      have hpos_out : 0 < L_out.length := by dsimp only [L_out]; simp
      have h0j : nodeRank m (L_out[j]'hj) = 0 := hrk_0 m _ (hmem_out _ (List.getElem_mem hj))
      have h0n : nodeRank m (L_out[(j + 1) % L_out.length]'(Nat.mod_lt _ hpos_out)) = 0 :=
        hrk_0 m _ (hmem_out _ (List.getElem_mem (Nat.mod_lt (j + 1) hpos_out)))
      have hnot : ¬ InDisk m z := fun hi => hInDisk_out m ((hInDisk_sf m h).mpr hi)
      rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · exact ⟨_, _, h1, h2, by rw [h0j, h0n]; exact ⟨fun hi => (hnot hi).elim, by omega⟩⟩
      · exact ⟨_, _, h1, h2, by rw [h0j, h0n]; exact ⟨fun hi => (hnot hi).elim, by omega⟩⟩
    · obtain ⟨j, hj, hcase⟩ := cc_simpleFace_flag_cases hMf_val hlab_ctr_flip h
      have hpos_ctr : 0 < L_ctr.length := by dsimp only [L_ctr]; simp
      have h2j : nodeRank m (L_ctr[j]'hj) = 2 := hrk_2 m _ (hmem_ctr _ (List.getElem_mem hj))
      have h2n : nodeRank m (L_ctr[(j + 1) % L_ctr.length]'(Nat.mod_lt _ hpos_ctr)) = 2 :=
        hrk_2 m _ (hmem_ctr _ (List.getElem_mem (Nat.mod_lt (j + 1) hpos_ctr)))
      have hin : InDisk m z := Or.inl h
      rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · exact ⟨_, _, h1, h2, by rw [h2j, h2n]; exact ⟨fun _ => by omega, fun _ => hin⟩⟩
      · exact ⟨_, _, h1, h2, by rw [h2j, h2n]; exact ⟨fun _ => by omega, fun _ => hin⟩⟩
    · obtain ⟨j, hj, hlabs, hind⟩ := hbX_edge_idx a ha ha2
      have hL := List.idxOf_lt_length_iff.mpr (dX.huL_mem m)
      have hR := List.idxOf_lt_length_iff.mpr (dX.huR_mem m)
      have hsum := cc_rank_sum_ge_three
        (len := bdryX.length) (a := 1 + ctx.inXL.idxOf (dX.uL m))
        (b := 3 + ctx.inXL.length + ctx.inG0X.length + (ctx.inXR.length - 1 - ctx.inXR.idxOf (dX.uR m)))
        (by omega) (by omega) (by dsimp only [bdryX]; simp; omega) hj
      dsimp only at hsum
      rw [← hrk_bdryX m j hj, ← hrk_bdryX m ((j + 1) % bdryX.length) (Nat.mod_lt _ (by omega))] at hsum
      rcases hlabs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨_, _, (hembX_lab a ha).trans h1, by rw [hembX_t0, hembX_lab]; exact h2, ?_⟩
        rw [hInDisk_X_iff, hind m, ← hsum]
      · refine ⟨_, _, (hembX_lab a ha).trans h1, by rw [hembX_t0, hembX_lab]; exact h2, ?_⟩
        rw [hInDisk_X_iff, hind m, ← hsum, Nat.add_comm]
    · obtain ⟨j, hj, hlabs, hind⟩ := hbY_edge_idx b hb hb2
      have hR := List.idxOf_lt_length_iff.mpr (dY.hvR_mem m)
      have hL := List.idxOf_lt_length_iff.mpr (dY.hvL_mem m)
      have hsum := cc_rank_sum_ge_three
        (len := bdryY.length) (a := 1 + ctx.inYR.idxOf (dY.vR m))
        (b := 3 + ctx.inYR.length + ctx.inG0Y.length + (ctx.inYL.length - 1 - ctx.inYL.idxOf (dY.vL m)))
        (by omega) (by omega) (by dsimp only [bdryY]; simp; omega) hj
      dsimp only at hsum
      rw [← hrk_bdryY m j hj, ← hrk_bdryY m ((j + 1) % bdryY.length) (Nat.mod_lt _ (by omega))] at hsum
      rcases hlabs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨_, _, (hembY_lab b hb).trans h1, by rw [hembY_t0, hembY_lab]; exact h2, ?_⟩
        rw [hInDisk_Y_iff, hind m, ← hsum]
      · refine ⟨_, _, (hembY_lab b hb).trans h1, by rw [hembY_t0, hembY_lab]; exact h2, ?_⟩
        rw [hInDisk_Y_iff, hind m, ← hsum, Nat.add_comm]
    · rcases hstripL_edge_idx t z ht with hex | ⟨j, hj, hn, hlabs, hcut⟩
      · exact (hno hex).elim
      · have hYL := List.idxOf_lt_length_iff.mpr (dY.hvL_mem m)
        have hXL := List.idxOf_lt_length_iff.mpr (dX.huL_mem m)
        have hsum := cc_rank_sum_ge_three
          (len := L_GL.length) (a := 1 + ctx.inYL.idxOf (dY.vL m))
          (b := 2 + ctx.inYL.length + ctx.inXL.length - ctx.inXL.idxOf (dX.uL m))
          (by omega) (by omega) (by dsimp only [L_GL]; simp; omega) hj
        dsimp only at hsum
        rw [← hrk_GL m j hj, ← hrk_GL m ((j + 1) % L_GL.length) hn] at hsum
        have hind : InDisk m z ↔ 1 + ctx.inYL.idxOf (dY.vL m) ≤ j ∧
            j < 2 + ctx.inYL.length + ctx.inXL.length - ctx.inXL.idxOf (dX.uL m) :=
          (hInDisk_stripL_iff m t z ht).trans (hcut m)
        rcases hlabs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨_, _, h1, h2, hind.trans hsum.symm⟩
        · exact ⟨_, _, h1, h2, by rw [Nat.add_comm]; exact hind.trans hsum.symm⟩
    · rcases hstripR_edge_idx t z ht with hex | ⟨j, hj, hn, hlabs, hcut⟩
      · exact (hno hex).elim
      · have hXR := List.idxOf_lt_length_iff.mpr (dX.huR_mem m)
        have hYR := List.idxOf_lt_length_iff.mpr (dY.hvR_mem m)
        have hsum := cc_rank_sum_ge_three
          (len := L_GR.length) (a := 1 + ctx.inXR.idxOf (dX.uR m))
          (b := 2 + ctx.inXR.length + ctx.inYR.length - ctx.inYR.idxOf (dY.vR m))
          (by omega) (by omega) (by dsimp only [L_GR]; simp; omega) hj
        dsimp only at hsum
        rw [← hrk_GR m j hj, ← hrk_GR m ((j + 1) % L_GR.length) hn] at hsum
        have hind : InDisk m z ↔ 1 + ctx.inXR.idxOf (dX.uR m) ≤ j ∧
            j < 2 + ctx.inXR.length + ctx.inYR.length - ctx.inYR.idxOf (dY.vR m) :=
          (hInDisk_stripR_iff m t z ht).trans (hcut m)
        rcases hlabs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨_, _, h1, h2, hind.trans hsum.symm⟩
        · exact ⟨_, _, h1, h2, by rw [Nat.add_comm]; exact hind.trans hsum.symm⟩
  -- Every flag `z` is EITHER interior `embX`, interior `embY`, on `rchL`, on `rchR`, or `IsBdryFlag z`!
  have hflag_dich : ∀ z : Fin M_flip.F,
      (∃ a ha, z = embX a ha ∧ ¬ MX.SameFace bX (MX.t2 a)) ∨
      (∃ b hb, z = embY b hb ∧ ¬ MY.SameFace bY (MY.t2 b)) ∨
      (∃ cut : Fin 16, M_flip.SameEdge z (rchL cut)) ∨
      (∃ cut : Fin 16, M_flip.SameEdge z (rchR cut)) ∨
      IsBdryFlag z := by
    intro z
    rcases hall_regions z with h | h | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · by_cases ha2 : MX.SameFace bX (MX.t2 a)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl, ha2⟩))))))
      · exact Or.inl ⟨a, ha, rfl, ha2⟩
    · by_cases hb2 : MY.SameFace bY (MY.t2 b)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, rfl, hb2⟩)))))))
      · exact Or.inr (Or.inl ⟨b, hb, rfl, hb2⟩)
    · by_cases hex : ∃ cut : Fin 16, M_flip.SameEdge z (rchL cut)
      · exact Or.inr (Or.inr (Or.inl hex))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, hex⟩))))))))
    · by_cases hex : ∃ cut : Fin 16, M_flip.SameEdge z (rchR cut)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hex)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, hex⟩))))))))
  -- `IsBdryFlag` is closed under `M_flip.t2`!
  have hBdry_t2 : ∀ z, IsBdryFlag z → IsBdryFlag (M_flip.t2 z) := by
    intro z hz
    have hnot_intX : ¬ ∃ a ha, z = embX a ha ∧ ¬ MX.SameFace bX (MX.t2 a) := by
      rintro ⟨a, ha, rfl, ha2⟩
      rcases hz with h | h | ⟨a', ha', heq, ha2'⟩ | ⟨b, hb, heq, _⟩ | ⟨t, ht, _⟩ | ⟨t, ht, _⟩
      · exact hdisj_X_out a ha h.symm
      · exact hdisj_X_ctr a ha h.symm
      · have hsf : MX.SameFace a a' := (hembX_sf a ha a' ha').mp (heq ▸ M_flip.toMap.sameFace_refl _)
        have h1 : M_flip.SameEdge (embX a ha) (embX a' ha') := heq ▸ M_flip.toMap.sameEdge_refl _
        have hse : MX.SameEdge a a' := (hembX_se_int a ha a' ha' ha2).mp h1
        rcases (MX.toMap.sameEdge_iff hMX_val.1).mp hse with rfl | rfl | rfl | rfl
        · exact ha2 ha2'
        · exact ha2 (by rw [← hMX_val.1.t0_t2] at ha2'; exact ha2'.trans (MX.toMap.sameFace_t0 _).symm)
        · exact ha (by rw [hMX_val.1.t2_t2] at ha2'; exact ha2')
        · exact ha (by rw [← hMX_val.1.t0_t2, hMX_val.1.t2_t2] at ha2'; exact ha2'.trans (MX.toMap.sameFace_t0 _).symm)
      · exact hdisj_X_Y a ha b hb (heq ▸ M_flip.toMap.sameFace_refl _)
      · exact (hstripL_XY t).1 a ha ht
      · exact (hstripR_XY t).1 a ha ht
    have hnot_intY : ¬ ∃ b hb, z = embY b hb ∧ ¬ MY.SameFace bY (MY.t2 b) := by
      rintro ⟨b, hb, rfl, hb2⟩
      rcases hz with h | h | ⟨a, ha, heq, _⟩ | ⟨b', hb', heq, hb2'⟩ | ⟨t, ht, _⟩ | ⟨t, ht, _⟩
      · exact hdisj_Y_out b hb h.symm
      · exact hdisj_Y_ctr b hb h.symm
      · exact hdisj_X_Y a ha b hb (heq.symm ▸ M_flip.toMap.sameFace_refl _)
      · have hse : MY.SameEdge b b' := (hembY_se_int b hb b' hb' hb2).mp (heq ▸ M_flip.toMap.sameEdge_refl _)
        rcases (MY.toMap.sameEdge_iff hMY_val.1).mp hse with rfl | rfl | rfl | rfl
        · exact hb2 hb2'
        · exact hb2 (by rw [← hMY_val.1.t0_t2] at hb2'; exact hb2'.trans (MY.toMap.sameFace_t0 _).symm)
        · exact hb (by rw [hMY_val.1.t2_t2] at hb2'; exact hb2')
        · exact hb (by rw [← hMY_val.1.t0_t2, hMY_val.1.t2_t2] at hb2'; exact hb2'.trans (MY.toMap.sameFace_t0 _).symm)
      · exact (hstripL_XY t).2 b hb ht
      · exact (hstripR_XY t).2 b hb ht
    have hnot_rL : ¬ ∃ cut : Fin 16, M_flip.SameEdge z (rchL cut) := by
      rintro ⟨cut, hse⟩
      have hsf_r : M_flip.SameFace (stripL cut.castSucc) z ∨ M_flip.SameFace (stripL cut.succ) z := by
        obtain ⟨hs1, hs2, _, _, _⟩ := hrungL_props cut
        rcases (M_flip.toMap.sameEdge_iff hMf_val.1).mp hse.symm with rfl | rfl | rfl | rfl
        · exact Or.inl hs1
        · exact Or.inl (hs1.trans (M_flip.toMap.sameFace_t0 _))
        · exact Or.inr hs2
        · exact Or.inr (hs2.trans (M_flip.toMap.sameFace_t0 _))
      rcases hz with h | h | ⟨a, ha, rfl, _⟩ | ⟨b, hb, rfl, _⟩ | ⟨t, _, hno⟩ | ⟨t, ht, _⟩
      · rcases hsf_r with h1 | h1
        · exact (hstripL_out_ctr _).1 (h1.trans h.symm)
        · exact (hstripL_out_ctr _).1 (h1.trans h.symm)
      · rcases hsf_r with h1 | h1
        · exact (hstripL_out_ctr _).2 (h1.trans h.symm)
        · exact (hstripL_out_ctr _).2 (h1.trans h.symm)
      · exact hrung_se_disj.1 cut a ha hse.symm
      · exact hrung_se_disj.2.1 cut b hb hse.symm
      · exact hno ⟨cut, hse⟩
      · rcases hsf_r with h1 | h1
        · exact hstripL_R _ t (h1.trans ht.symm)
        · exact hstripL_R _ t (h1.trans ht.symm)
    have hnot_rR : ¬ ∃ cut : Fin 16, M_flip.SameEdge z (rchR cut) := by
      rintro ⟨cut, hse⟩
      have hsf_r : M_flip.SameFace (stripR cut.castSucc) z ∨ M_flip.SameFace (stripR cut.succ) z := by
        obtain ⟨hs1, hs2, _, _, _⟩ := h4_rch_props cut
        rcases (M_flip.toMap.sameEdge_iff hMf_val.1).mp hse.symm with rfl | rfl | rfl | rfl
        · exact Or.inl hs1
        · exact Or.inl (hs1.trans (M_flip.toMap.sameFace_t0 _))
        · exact Or.inr hs2
        · exact Or.inr (hs2.trans (M_flip.toMap.sameFace_t0 _))
      rcases hz with h | h | ⟨a, ha, rfl, _⟩ | ⟨b, hb, rfl, _⟩ | ⟨t, ht, _⟩ | ⟨t, _, hno⟩
      · rcases hsf_r with h1 | h1
        · exact (hstripR_out_ctr _).1 (h1.trans h.symm)
        · exact (hstripR_out_ctr _).1 (h1.trans h.symm)
      · rcases hsf_r with h1 | h1
        · exact (hstripR_out_ctr _).2 (h1.trans h.symm)
        · exact (hstripR_out_ctr _).2 (h1.trans h.symm)
      · exact hrung_se_disj.2.2.1 cut a ha hse.symm
      · exact hrung_se_disj.2.2.2.1 cut b hb hse.symm
      · rcases hsf_r with h1 | h1
        · exact hstripL_R t _ (ht.trans h1.symm)
        · exact hstripL_R t _ (ht.trans h1.symm)
      · exact hno ⟨cut, hse⟩
    rcases hflag_dich (M_flip.t2 z) with ⟨a, ha, heq, ha2⟩ | ⟨b, hb, heq, hb2⟩ | ⟨cut, hse⟩ | ⟨cut, hse⟩ | hb
    · exfalso
      have hzeq : z = embX (MX.t2 a) ha2 := by
        have h1 := congrArg M_flip.t2 heq
        rw [hMf_val.1.t2_t2, hembX_t2_int a ha ha2] at h1; exact h1
      exact hnot_intX ⟨MX.t2 a, ha2, hzeq, by rw [hMX_val.1.t2_t2]; exact ha⟩
    · exfalso
      have hzeq : z = embY (MY.t2 b) hb2 := by
        have h1 := congrArg M_flip.t2 heq
        rw [hMf_val.1.t2_t2, hembY_t2_int b hb hb2] at h1; exact h1
      exact hnot_intY ⟨MY.t2 b, hb2, hzeq, by rw [hMY_val.1.t2_t2]; exact hb⟩
    · exact (hnot_rL ⟨cut, (M_flip.toMap.sameEdge_t2 z).trans hse⟩).elim
    · exact (hnot_rR ⟨cut, (M_flip.toMap.sameEdge_t2 z).trans hse⟩).elim
    · exact hb
  -- `InDisk m` is invariant under `M_flip.t2` off `Γ_base m`!
  have hInDisk_t2 : ∀ (m : Fin 16) (z : Fin M_flip.F), ¬ M_flip.OnCycle (Γ_base m) z →
      (InDisk m (M_flip.t2 z) ↔ InDisk m z) := by
    intro m z hnot
    rcases hflag_dich z with ⟨a, ha, rfl, ha2⟩ | ⟨b, hb, rfl, hb2⟩ | ⟨cut, hse⟩ | ⟨cut, hse⟩ | hbdry
    · rw [hembX_t2_int a ha ha2, hInDisk_X_iff, hInDisk_X_iff]
      apply dX.hInDisk_t2_int m a ha ha2
      rintro ⟨c, hc, hse⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hmem : embX ((dX.Φ_AX m)[k]'hk) (dX.hΦ_off_b m _ (List.getElem_mem hk)).1 ∈ Γ_base m := by
        rw [hΓ_base_eq m]; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
        rw [List.mem_ofFn]; exact ⟨⟨k, hk⟩, rfl⟩
      exact hnot ⟨_, hmem, ((hembX_se_int a ha _ _ ha2).mpr hse.symm).symm⟩
    · rw [hembY_t2_int b hb hb2, hInDisk_Y_iff, hInDisk_Y_iff]
      apply dY.hInDisk_t2_int m b hb hb2
      rintro ⟨c, hc, hse⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hmem : embY ((dY.Φ_AY m)[k]'hk) (dY.hΦ_off_b m _ (List.getElem_mem hk)).1 ∈ Γ_base m := by
        rw [hΓ_base_eq m]; apply List.mem_append_left; apply List.mem_append_right
        rw [List.mem_ofFn]; exact ⟨⟨k, hk⟩, rfl⟩
      exact hnot ⟨_, hmem, ((hembY_se_int b hb _ _ hb2).mpr hse.symm).symm⟩
    · have hne : cut.1 ≠ 15 - m.1 := fun h => by
        have hce : cut = ⟨15 - m.1, by omega⟩ := Fin.ext h
        have hmem : rchL cut ∈ Γ_base m := by
          rw [hce, hΓ_base_eq m]; apply List.mem_append_right; exact List.mem_singleton_self _
        exact hnot ⟨rchL cut, hmem, hse.symm⟩
      obtain ⟨hs1, hs2, _, _, _⟩ := hrungL_props cut
      rcases (M_flip.toMap.sameEdge_iff hMf_val.1).mp hse.symm with rfl | rfl | rfl | rfl
      · rw [hInDisk_stripL_iff m cut.succ _ hs2, hInDisk_stripL_iff m cut.castSucc _ hs1]
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      · rw [show M_flip.t2 (M_flip.t0 (rchL cut)) = M_flip.t0 (M_flip.t2 (rchL cut)) from (hMf_val.1.t0_t2 _).symm,
            hInDisk_stripL_iff m cut.succ _ (hs2.trans (M_flip.toMap.sameFace_t0 _)),
            hInDisk_stripL_iff m cut.castSucc _ (hs1.trans (M_flip.toMap.sameFace_t0 _))]
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      · rw [hMf_val.1.t2_t2, hInDisk_stripL_iff m cut.castSucc _ hs1, hInDisk_stripL_iff m cut.succ _ hs2]
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      · rw [show M_flip.t2 (M_flip.t0 (M_flip.t2 (rchL cut))) = M_flip.t0 (rchL cut) by
              rw [hMf_val.1.t0_t2, hMf_val.1.t2_t2],
            hInDisk_stripL_iff m cut.castSucc _ (hs1.trans (M_flip.toMap.sameFace_t0 _)),
            hInDisk_stripL_iff m cut.succ _ (hs2.trans (M_flip.toMap.sameFace_t0 _))]
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
    · have hne : cut.1 ≠ 15 - m.1 := fun h => by
        have hce : cut = ⟨15 - m.1, by omega⟩ := Fin.ext h
        have hmem : rchR cut ∈ Γ_base m := by
          rw [hce, hΓ_base_eq m]; apply List.mem_append_left; apply List.mem_append_left
          apply List.mem_append_right; exact List.mem_singleton_self _
        exact hnot ⟨rchR cut, hmem, hse.symm⟩
      obtain ⟨hs1, hs2, _, _, _⟩ := h4_rch_props cut
      rcases (M_flip.toMap.sameEdge_iff hMf_val.1).mp hse.symm with rfl | rfl | rfl | rfl
      · rw [hInDisk_stripR_iff m cut.succ _ hs2, hInDisk_stripR_iff m cut.castSucc _ hs1]
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      · rw [show M_flip.t2 (M_flip.t0 (rchR cut)) = M_flip.t0 (M_flip.t2 (rchR cut)) from (hMf_val.1.t0_t2 _).symm,
            hInDisk_stripR_iff m cut.succ _ (hs2.trans (M_flip.toMap.sameFace_t0 _)),
            hInDisk_stripR_iff m cut.castSucc _ (hs1.trans (M_flip.toMap.sameFace_t0 _))]
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      · rw [hMf_val.1.t2_t2, hInDisk_stripR_iff m cut.castSucc _ hs1, hInDisk_stripR_iff m cut.succ _ hs2]
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      · rw [show M_flip.t2 (M_flip.t0 (M_flip.t2 (rchR cut))) = M_flip.t0 (rchR cut) by
              rw [hMf_val.1.t0_t2, hMf_val.1.t2_t2],
            hInDisk_stripR_iff m cut.castSucc _ (hs1.trans (M_flip.toMap.sameFace_t0 _)),
            hInDisk_stripR_iff m cut.succ _ (hs2.trans (M_flip.toMap.sameFace_t0 _))]
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
    · obtain ⟨u, v, hu, hv, hiff1⟩ := hBdry_rank m z hbdry
      obtain ⟨u', v', hu', hv', hiff2⟩ := hBdry_rank m (M_flip.t2 z) (hBdry_t2 z hbdry)
      have heu : u' = u := Option.some.inj (hu'.symm.trans ((hMf_val.2.1 z).2.trans hu))
      have hev : v' = v := Option.some.inj (hv'.symm.trans
        ((by rw [hMf_val.1.t0_t2]; exact (hMf_val.2.1 (M_flip.t0 z)).2 : M_flip.lab (M_flip.t0 (M_flip.t2 z)) = M_flip.lab (M_flip.t0 z)).trans hv))
      rw [hiff2, heu, hev, ← hiff1]
  -- Exact equivalence `InDisk m z ↔ M_flip.SameFaceSide (Γ_base m) z f_ctr`!
  have hInDisk_sfs_inv : ∀ (m : Fin 16) {x y : Fin M_flip.F}, M_flip.SameFaceSide (Γ_base m) x y →
      (InDisk m x ↔ InDisk m y) := by
    intro m x y hs
    induction hs with
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
    | rel a b hab =>
      rcases hab with hf | ⟨rfl, hnot⟩
      · exact hInDisk_sf m (Quot.sound hf)
      · exact (hInDisk_t2 m a hnot).symm
  have hInDisk_iff_sfs : ∀ (m : Fin 16) (z : Fin M_flip.F),
      InDisk m z ↔ M_flip.SameFaceSide (Γ_base m) z f_ctr := by
    intro m z
    constructor
    · intro hiz
      let c := rchR ⟨15 - m.1, by omega⟩
      have hc_mem : c ∈ Γ_base m := by
        dsimp only [c]; rw [hΓ_base_eq m]; apply List.mem_append_left; apply List.mem_append_left
        apply List.mem_append_right; exact List.mem_singleton_self _
      have hnot_c : ¬ InDisk m c := by
        rw [hInDisk_stripR_iff m (⟨15 - m.1, by omega⟩ : Fin 16).castSucc c (h4_rch_props ⟨15 - m.1, by omega⟩).1]
        simp only [Fin.val_castSucc]; omega
      have htwo := M_flip.toMap.cycle_two_sides hMf_val.1 hMf_chi (hΓ_base_cyc m)
      have hctr_t2 : M_flip.SameFaceSide (Γ_base m) f_ctr (M_flip.t2 c) := by
        rcases htwo.2.2 c hc_mem f_ctr with h | h
        · exact (hnot_c ((hInDisk_sfs_inv m h).mp (hInDisk_ctr m))).elim
        · exact h
      rcases htwo.2.2 c hc_mem z with h | h
      · exact (hnot_c ((hInDisk_sfs_inv m h).mp hiz)).elim
      · exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hctr_t2)
    · intro hs
      exact (hInDisk_sfs_inv m hs).mpr (hInDisk_ctr m)
  -- Assemble `FlipMapData`!
  refine ⟨⟨M_flip, hMf_val, hMf_chi, f_out, f_ctr,
    hS_out, hS_ctr, hlab_out_flip, hlab_ctr_flip, hout_ne_ctr,
    embX, embY, stripL, stripR, rchL, rchR, hnode_iff,
    hembX_lab, hembX_t0, hembX_t2_int, hembX_sf, hembX_sf_mem, hembX_se_int, hembX_app,
    hembY_lab, hembY_t0, hembY_t2_int, hembY_sf, hembY_sf_mem, hembY_se_int, hembY_app,
    hdisj_X_Y, hdisj_X_out, hdisj_X_ctr, hdisj_Y_out, hdisj_Y_ctr,
    hstripL_simple, hstripR_simple, hstripL_disj_flip, h4_stripDisj,
    hstripL_out_ctr, hstripR_out_ctr, hstripL_XY, hstripR_XY, hstripL_R,
    hrungL_props, h4_rch_props, hrung_se_disj,
    Γ_base, hΓ_base_eq, hΓ_base_cyc,
    fun m h => hInDisk_out m ((hInDisk_iff_sfs m f_out).mpr h),
    ?_,
    fun m z hz => (hInDisk_iff_sfs m (embX z hz)).symm.trans (hInDisk_X_iff m z hz),
    fun m z hz => (hInDisk_iff_sfs m (embY z hz)).symm.trans (hInDisk_Y_iff m z hz),
    fun m t => (hInDisk_iff_sfs m (stripL t)).symm.trans (hInDisk_stripL_iff m t (stripL t) (M_flip.toMap.sameFace_refl _)),
    fun m t => (hInDisk_iff_sfs m (stripR t)).symm.trans (hInDisk_stripR_iff m t (stripR t) (M_flip.toMap.sameFace_refl _))⟩⟩
  -- `hΓ_base_nested`:
  intro m₁ m₂ h12 c hc
  rw [← hInDisk_iff_sfs m₂ c]
  rw [hΓ_base_eq m₁] at hc
  simp only [List.mem_append, List.mem_ofFn, List.mem_singleton] at hc
  rcases hc with ((⟨k, rfl⟩ | rfl) | ⟨k, rfl⟩) | rfl
  · rw [hInDisk_X_iff]
    exact (dX.hInDisk_nested m₁ m₂ h12 _ (List.getElem_mem k.2)).1
  · rw [hInDisk_stripR_iff m₂ ⟨15 - m₁.1, by omega⟩ _ (h4_rch_props ⟨15 - m₁.1, by omega⟩).1]
    have := Fin.lt_def.mp h12; have := m₂.2; dsimp only; omega
  · rw [hInDisk_Y_iff]
    exact (dY.hInDisk_nested m₁ m₂ h12 _ (List.getElem_mem k.2)).1
  · rw [hInDisk_stripL_iff m₂ ⟨15 - m₁.1, by omega⟩ _ (hrungL_props ⟨15 - m₁.1, by omega⟩).1]
    have := Fin.lt_def.mp h12; have := m₂.2; dsimp only; omega

end FlipMapAssemble

end Wall

end MinorDecomp
