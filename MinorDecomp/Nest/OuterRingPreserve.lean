module

public import MinorDecomp.Nest.TracedMap
public import MinorDecomp.Nest.DiskPaste
import MinorDecomp.Wram.FastArithHook

/-!
# Outer-Cycle Side Preservation under Simple-Face Pasting

Provides `pasteSimpleFace_sfs_color` and `ringColor_false_of_onDiskSide`, lifting a
`SameFaceSide`-invariant 2-coloring across `NodeMap.pasteSimpleFace` (setting the pasted side to
`false`), and deducing that any cycle `Γ` in a sphere map whose vertex labels all miss the
`true`-side labels puts its entire `false`-anchor side into `col = false`.

The `SameFaceSide`-preserving cell refinement (`MultiCellStepSfs`,
`exists_refine_ordinaryCells_sfs`, `addEdge_sameFaceSide_old_iff'`, `addEdge_flag_to_old_sfs`)
lives in `MinorDecomp/Nest/TracedMap.lean` and is re-exported via `public import`.
-/

namespace MinorDecomp

private theorem sfs_trans' {M : Map} {Γ : List (Fin M.F)} {a b c : Fin M.F}
    (h1 : M.SameFaceSide Γ a b) (h2 : M.SameFaceSide Γ b c) : M.SameFaceSide Γ a c :=
  Relation.EqvGen.trans _ _ _ h1 h2

private theorem sameFace_to_sfs' {M : Map} {Γ : List (Fin M.F)} {a b : Fin M.F}
    (h : M.SameFace a b) : M.SameFaceSide Γ a b :=
  (Map.sameFace_iff_eqvGen.mp h).mono fun _ _ hf => Or.inl hf

public section

/-! ## Lifting a `SameFaceSide`-invariant 2-coloring across `pasteSimpleFace` -/

/-- Lift a `SameFaceSide Γ₁`-invariant 2-coloring `col₁` across `M₁.pasteSimpleFace M₂ x₁ x₂`:
flags coming from `M₁` keep `col₁` while all flags coming from `M₂` receive `false`, provided
`Γ₁` stays strictly off `x₁`, `col₁ outer₁ = true`, and `col₁ x₁ = false`. -/
theorem pasteSimpleFace_sfs_color {M₁ M₂ : NodeMap} (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    {Γ₁ : List (Fin M₁.F)} {outer₁ : Fin M₁.F}
    (hΓ_off : ∀ c ∈ Γ₁, ¬ M₁.SameFace x₁ c ∧ ¬ M₁.SameFace x₁ (M₁.t2 c))
    (col₁ : Fin M₁.F → Bool)
    (hcol₁_outer : col₁ outer₁ = true)
    (hcol₁_x₁ : col₁ x₁ = false)
    (hcol₁_sfs : ∀ a b : Fin M₁.F, M₁.SameFaceSide Γ₁ a b → col₁ a = col₁ b)
    (hcol₁_true_sfs : ∀ w : Fin M₁.F, col₁ w = true → M₁.SameFaceSide Γ₁ w outer₁) :
    let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
    let inL := Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
    let inR := Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
    let Γ_P : List (Fin P.F) := Γ₁.pmap (fun c hc => inL c (hΓ_off c hc).1) (fun _ h => h)
    have houter : ¬ M₁.SameFace x₁ outer₁ := fun hsf => by
      have := hcol₁_sfs x₁ outer₁ (sameFace_to_sfs' hsf)
      rw [hcol₁_x₁, hcol₁_outer] at this; exact Bool.false_ne_true this
    ∃ col : Fin P.F → Bool,
      (∀ w (hw : ¬ M₁.SameFace x₁ w), col (inL w hw) = col₁ w) ∧
      (∀ w (hw : ¬ M₂.SameFace x₂ w), col (inR w hw) = false) ∧
      (∀ a b : Fin P.F, P.SameFaceSide Γ_P a b → col a = col b) ∧
      (∀ z : Fin P.F, col z = true → P.SameFaceSide Γ_P z (inL outer₁ houter)) ∧
      (∀ z : Fin P.F, col z = true →
        ∃ (w : Fin M₁.F) (hw : ¬ M₁.SameFace x₁ w), z = inL w hw ∧
          col₁ w = true ∧ P.lab z = M₁.lab w) ∧
      (∀ z : Fin P.F, col z = false →
        (∃ (w : Fin M₁.F) (hw : ¬ M₁.SameFace x₁ w), z = inL w hw ∧
          col₁ w = false ∧ P.lab z = M₁.lab w) ∨
        (∃ (w : Fin M₂.F) (hw : ¬ M₂.SameFace x₂ w), z = inR w hw ∧ P.lab z = M₂.lab w)) := by
  classical
  intro P inL inR Γ_P houter
  have hP_closed : P.toMap.IsClosed := Map.pasteFace_isClosed h1.1 h2.1 hL hS₂
  let e := Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂
  have hinL_inj : ∀ {w₁ w₂ : Fin M₁.F} {hw₁ : ¬ M₁.SameFace x₁ w₁} {hw₂ : ¬ M₁.SameFace x₁ w₂},
      inL w₁ hw₁ = inL w₂ hw₂ → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ h
    have h' := congrArg e h
    simp only [inL, Map.pasteInL_eq, e, Equiv.apply_symm_apply, Sum.inl.injEq, Subtype.mk.injEq] at h'
    exact h'
  let col : Fin P.F → Bool := fun z =>
    match e z with
    | Sum.inl ⟨w, _⟩ => col₁ w
    | Sum.inr _ => false
  have hcol_L : ∀ w (hw : ¬ M₁.SameFace x₁ w), col (inL w hw) = col₁ w := by
    intro w hw; simp [col, inL, Map.pasteInL_eq, e]
  have hcol_R : ∀ w (hw : ¬ M₂.SameFace x₂ w), col (inR w hw) = false := by
    intro w hw; simp [col, inR, Map.pasteInR_eq, e]
  have hnot_sf_of_true : ∀ w : Fin M₁.F, col₁ w = true → ¬ M₁.SameFace x₁ w := by
    intro w hw hsf
    have := hcol₁_sfs x₁ w (sameFace_to_sfs' hsf)
    rw [hcol₁_x₁, hw] at this; exact Bool.false_ne_true this
  have hΓ_not_x1 : ∀ u : Fin M₁.F, M₁.SameFace x₁ u → ¬ M₁.OnCycle Γ₁ u := by
    intro u hu ⟨c, hc, hse⟩
    rcases (M₁.toMap.sameEdge_iff h1.1).mp hse with h | h | h | h
    · exact (hΓ_off c hc).1 (h ▸ hu)
    · exact (hΓ_off c hc).1 ((h ▸ hu).trans (M₁.toMap.sameFace_t0 c).symm)
    · exact (hΓ_off c hc).2 (h ▸ hu)
    · exact (hΓ_off c hc).2 ((h ▸ hu).trans (M₁.toMap.sameFace_t0 (M₁.t2 c)).symm)
  have hP_on_iff_L : ∀ w (hw : ¬ M₁.SameFace x₁ w), P.OnCycle Γ_P (inL w hw) ↔ M₁.OnCycle Γ₁ w := by
    intro w hw; constructor
    · rintro ⟨c', hc', hse⟩
      rcases List.mem_pmap.mp hc' with ⟨c, hc, rfl⟩
      refine ⟨c, hc, ?_⟩
      rcases (P.toMap.sameEdge_iff hP_closed).mp hse with h | h | h | h
      · rw [hinL_inj h]; exact M₁.toMap.sameEdge_refl _
      · rw [Map.pasteFace_t0_L h1.1 h2.1 hL hS₂ c (hΓ_off c hc).1] at h
        rw [hinL_inj h]; exact M₁.toMap.sameEdge_t0 c
      · rw [Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ c (hΓ_off c hc).1 (hΓ_off c hc).2] at h
        rw [hinL_inj h]; exact M₁.toMap.sameEdge_t2 c
      · rw [Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ c (hΓ_off c hc).1 (hΓ_off c hc).2,
            Map.pasteFace_t0_L h1.1 h2.1 hL hS₂ (M₁.t2 c) (hΓ_off c hc).2] at h
        rw [hinL_inj h]; exact (M₁.toMap.sameEdge_t2 c).trans (M₁.toMap.sameEdge_t0 _)
    · rintro ⟨c, hc, hse⟩
      have hc_mem : inL c (hΓ_off c hc).1 ∈ Γ_P := List.mem_pmap.mpr ⟨c, hc, rfl⟩
      refine ⟨inL c (hΓ_off c hc).1, hc_mem, ?_⟩
      rcases (M₁.toMap.sameEdge_iff h1.1).mp hse with h | h | h | h
      · have hEq : inL w hw = inL c (hΓ_off c hc).1 := by congr 1
        rw [hEq]; exact P.toMap.sameEdge_refl _
      · have hEq : inL w hw = P.t0 (inL c (hΓ_off c hc).1) := by
          subst h; dsimp only [inL]; rw [Map.pasteFace_t0_L h1.1 h2.1 hL hS₂ c (hΓ_off c hc).1]
        rw [hEq]; exact P.toMap.sameEdge_t0 _
      · have hEq : inL w hw = P.t2 (inL c (hΓ_off c hc).1) := by
          subst h; dsimp only [inL]; rw [Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ c (hΓ_off c hc).1 (hΓ_off c hc).2]
        rw [hEq]; exact P.toMap.sameEdge_t2 _
      · have h1' := Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ c (hΓ_off c hc).1 (hΓ_off c hc).2
        have h2' := Map.pasteFace_t0_L h1.1 h2.1 hL hS₂ (M₁.t2 c) (hΓ_off c hc).2
        have hEq : inL w hw = P.t0 (P.t2 (inL c (hΓ_off c hc).1)) := by
          subst h; dsimp only [inL]; rw [h1', h2']
        rw [hEq]; exact (P.toMap.sameEdge_t2 _).trans (P.toMap.sameEdge_t0 _)
  have hstep : ∀ a b : Fin P.F, (P.fStep a b ∨ (b = P.t2 a ∧ ¬ P.OnCycle Γ_P a)) → col a = col b := by
    intro a b hab
    have ha_cases : (∃ (w : Fin M₁.F) (hw : ¬ M₁.SameFace x₁ w), a = inL w hw) ∨
        (∃ (w : Fin M₂.F) (hw : ¬ M₂.SameFace x₂ w), a = inR w hw) := by
      cases he : e a with
      | inl p => left; exact ⟨p.1, p.2, by dsimp only [inL]; rw [Map.pasteInL_eq, ← he]; exact (e.symm_apply_apply a).symm⟩
      | inr p => right; exact ⟨p.1, p.2, by dsimp only [inR]; rw [Map.pasteInR_eq, ← he]; exact (e.symm_apply_apply a).symm⟩
    rcases hab with (rfl | rfl) | ⟨rfl, hno⟩
    · rcases ha_cases with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · rw [Map.pasteFace_t0_L, hcol_L, hcol_L]
        exact hcol₁_sfs w (M₁.t0 w) (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      · rw [Map.pasteFace_t0_R, hcol_R, hcol_R]
    · rcases ha_cases with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · rw [Map.pasteFace_t1_L, hcol_L, hcol_L]
        exact hcol₁_sfs w (M₁.t1 w) (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))
      · rw [Map.pasteFace_t1_R, hcol_R, hcol_R]
    · rcases ha_cases with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · have hno1 : ¬ M₁.OnCycle Γ₁ w := mt (hP_on_iff_L w hw).mpr hno
        have hwt2 : M₁.SameFaceSide Γ₁ w (M₁.t2 w) := Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno1⟩)
        by_cases ht2 : M₁.SameFace x₁ (M₁.t2 w)
        · rw [Map.pasteFace_t2_L_in h1.1 h2.1 hL hS₂ w hw ht2, hcol_L, hcol_R]
          have := hcol₁_sfs x₁ w (sfs_trans' (sameFace_to_sfs' ht2) hwt2.symm)
          rw [← this, hcol₁_x₁]
        · rw [Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ w hw ht2, hcol_L, hcol_L]
          exact hcol₁_sfs w (M₁.t2 w) hwt2
      · rw [hcol_R]
        cases he2 : e (P.t2 (inR w hw)) with
        | inr q => simp [col, he2]
        | inl q =>
          have hq_eq : P.t2 (inR w hw) = inL q.1 q.2 := by
            dsimp only [inL]; rw [Map.pasteInL_eq, ← he2]; exact (e.symm_apply_apply _).symm
          have hback : inR w hw = P.t2 (inL q.1 q.2) := by rw [← hq_eq, hP_closed.t2_t2]
          have hqt2 : M₁.SameFace x₁ (M₁.t2 q.1) := by
            by_contra hno_t2
            rw [Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ q.1 q.2 hno_t2] at hback
            have h' := congrArg e hback
            simp only [inR, Map.pasteInR_eq, Map.pasteInL_eq, e, Equiv.apply_symm_apply] at h'
            cases h'
          have hq_not_on : ¬ M₁.OnCycle Γ₁ q.1 := fun ⟨c, hc, hse⟩ =>
            hΓ_not_x1 (M₁.t2 q.1) hqt2 ⟨c, hc, hse.trans (M₁.toMap.sameEdge_t2 q.1)⟩
          have hq_sfs : M₁.SameFaceSide Γ₁ x₁ q.1 :=
            sfs_trans' (sameFace_to_sfs' hqt2) (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hq_not_on⟩)))
          have hcol_q : col₁ q.1 = false := (hcol₁_sfs x₁ q.1 hq_sfs).symm.trans hcol₁_x₁
          simp [col, he2, hcol_q]
  have hsfs_L_of_true : ∀ (a b : Fin M₁.F) (hab : M₁.SameFaceSide Γ₁ a b)
      (ha : col₁ a = true),
        P.SameFaceSide Γ_P (inL a (hnot_sf_of_true a ha))
          (inL b (hnot_sf_of_true b ((hcol₁_sfs a b hab).symm.trans ha))) := by
    intro a b hab
    induction hab with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm u v h ih =>
      intro hv
      have hu : col₁ u = true := (hcol₁_sfs u v h).trans hv
      exact Relation.EqvGen.symm _ _ (ih hu)
    | trans u v w h1' h2' ih1 ih2 =>
      intro hu
      have hv : col₁ v = true := (hcol₁_sfs u v h1').symm.trans hu
      exact sfs_trans' (ih1 hu) (ih2 hv)
    | rel u v huv =>
      intro hu
      have hu_ns : ¬ M₁.SameFace x₁ u := hnot_sf_of_true u hu
      rcases huv with (rfl | rfl) | ⟨rfl, hno⟩
      · have ht0 := Map.pasteFace_t0_L h1.1 h2.1 hL hS₂ u hu_ns
        exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl ht0.symm))
      · have ht1 := Map.pasteFace_t1_L h1.1 h2.1 hL hS₂ u hu_ns
        exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ht1.symm))
      · have hv_true : col₁ (M₁.t2 u) = true :=
          (hcol₁_sfs u (M₁.t2 u) (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩))).symm.trans hu
        have hv_ns : ¬ M₁.SameFace x₁ (M₁.t2 u) := hnot_sf_of_true (M₁.t2 u) hv_true
        have ht2 := Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ u hu_ns hv_ns
        exact Relation.EqvGen.rel _ _ (Or.inr ⟨ht2.symm, mt (hP_on_iff_L u hu_ns).mp hno⟩)
  refine ⟨col, hcol_L, hcol_R, fun a b hab => eqvGen_cls_eq col hstep hab, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · cases he : e z with
    | inl p =>
      have hzeq : z = inL p.1 p.2 := by dsimp only [inL]; rw [Map.pasteInL_eq, ← he]; exact (e.symm_apply_apply z).symm
      have hp : col₁ p.1 = true := by simpa [col, he] using hz
      rw [hzeq]
      exact hsfs_L_of_true p.1 outer₁ (hcol₁_true_sfs p.1 hp) hp
    | inr p => simp [col, he] at hz
  · cases he : e z with
    | inl p =>
      have hzeq : z = inL p.1 p.2 := by dsimp only [inL]; rw [Map.pasteInL_eq, ← he]; exact (e.symm_apply_apply z).symm
      have hp : col₁ p.1 = true := by simpa [col, he] using hz
      refine ⟨p.1, p.2, hzeq, hp, ?_⟩
      change (match e z with | Sum.inl q => M₁.lab q.1 | Sum.inr q => M₂.lab q.1) = M₁.lab p.1
      rw [he]
    | inr p => simp [col, he] at hz
  · cases he : e z with
    | inl p =>
      left
      have hzeq : z = inL p.1 p.2 := by dsimp only [inL]; rw [Map.pasteInL_eq, ← he]; exact (e.symm_apply_apply z).symm
      have hp : col₁ p.1 = false := by simpa [col, he] using hz
      refine ⟨p.1, p.2, hzeq, hp, ?_⟩
      change (match e z with | Sum.inl q => M₁.lab q.1 | Sum.inr q => M₂.lab q.1) = M₁.lab p.1
      rw [he]
    | inr p =>
      right
      have hzeq : z = inR p.1 p.2 := by dsimp only [inR]; rw [Map.pasteInR_eq, ← he]; exact (e.symm_apply_apply z).symm
      refine ⟨p.1, p.2, hzeq, ?_⟩
      change (match e z with | Sum.inl q => M₁.lab q.1 | Sum.inr q => M₂.lab q.1) = M₂.lab p.1
      rw [he]

/-- If `col : Fin M.F → Bool` is `SameFaceSide Γ_r`-invariant with every `col = true` flag
on the `outer`-side of `Γ_r` and either unlabelled or labelled in `O_r`, and `Γ` is a cycle whose
flags all have labels outside `O_r` and separates `f_op` from `outer`, then every flag on the
`f_op`-side of `Γ` has `col z = false`. -/
theorem ringColor_false_of_onDiskSide {M : NodeMap} (hM : M.IsValid)
    {Γ_r Γ : List (Fin M.F)} {outer f_op : Fin M.F} {O_r : Set ℕ}
    (col : Fin M.F → Bool)
    (hcol_sfs : ∀ a b : Fin M.F, M.SameFaceSide Γ_r a b → col a = col b)
    (hcol_true_sfs : ∀ z : Fin M.F, col z = true → M.SameFaceSide Γ_r z outer)
    (hcol_true_lab : ∀ z : Fin M.F, col z = true → ∀ v, M.lab z = some v → v ∈ O_r)
    (hΓ_lab : ∀ c ∈ Γ, (∃ v ∉ O_r, M.lab c = some v) ∧ (∃ v ∉ O_r, M.lab (M.t0 c) = some v))
    (hsep : ¬ M.SameFaceSide Γ f_op outer) :
    ∀ z : Fin M.F, M.SameFaceSide Γ z f_op → col z = false := by
  have hnot_on_true : ∀ w : Fin M.F, col w = true → ¬ M.OnCycle Γ w := by
    intro w hw ⟨c, hc, hse⟩
    obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := hΓ_lab c hc
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
    · exact hv1 (hcol_true_lab w hw v1 (h ▸ hl1))
    · exact hv2 (hcol_true_lab w hw v2 (h ▸ hl2))
    · exact hv1 (hcol_true_lab w hw v1 (h ▸ (hM.2.1 c).2.trans hl1))
    · have hl : M.lab (M.t0 (M.t2 c)) = some v2 := by rw [hM.1.t0_t2, (hM.2.1 _).2]; exact hl2
      exact hv2 (hcol_true_lab w hw v2 (h ▸ hl))
  have hsfs_of_true : ∀ a b : Fin M.F, M.SameFaceSide Γ_r a b → col a = true → M.SameFaceSide Γ a b := by
    intro a b hab
    induction hab with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm x y h ih => intro hy; exact Relation.EqvGen.symm _ _ (ih ((hcol_sfs x y h).trans hy))
    | trans x y z h1 _ ih1 ih2 => intro hx; exact sfs_trans' (ih1 hx) (ih2 ((hcol_sfs x y h1).symm.trans hx))
    | rel x y hxy =>
      intro hx
      rcases hxy with (rfl | rfl) | ⟨rfl, _⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on_true x hx⟩)
  intro z hzf
  cases hcz : col z with
  | false => rfl
  | true =>
    have hzo : M.SameFaceSide Γ z outer := hsfs_of_true z outer (hcol_true_sfs z hcz) hcz
    exact (hsep (sfs_trans' hzf.symm hzo)).elim

end

end MinorDecomp
