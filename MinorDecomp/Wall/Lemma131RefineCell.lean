module

public import MinorDecomp.Wall.Lemma131MapTables
import MinorDecomp.Wram.FastArithHook

/-!
# Single-cell concrete `IsDiskMap` chord-refinement step for Lemma 13.1

Proves `diskRefineCell_spec`: refining one ordinary 2-terminal or 3-terminal cell `c` of a `BaseMap`
whose face length matches `c.ports.length` (the `IsDiskMap` property) preserves validity,
Euler characteristic, node set, and untouched faces, and produces a `CellRefinement` whose
`faceA` and `chord` match the closed-form formulas of `diskRefineShrunk` and `diskRefineChord`.
-/

namespace MinorDecomp

public section


structure DiskCellStep (M M' : BaseMap) (c : Cell) where
  hF : M.F ≤ M'.F
  valid : M'.IsValid
  euler : M'.eulerChar = M.eulerChar
  isNode_iff : ∀ v, M'.IsNode v ↔ M.IsNode v
  t0_old : ∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
    ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩
  t2_old : ∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
    ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩
  lab_old : ∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z
  lab_pred : ∀ (P : ℕ → Prop), (∀ z : Fin M.F, ∃ v, P v ∧ M.lab z = some v) →
    ∀ z : Fin M'.F, ∃ v, P v ∧ M'.lab z = some v
  sameEdge_old : ∀ u v : Fin M.F,
    M'.SameEdge ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameEdge u v
  ref : CellRefinement M'.toNodeMap c
  faceA_val : ref.faceA.1 =
    if c.ports.length = 2 then M.F else if c.ports.length = 3 then M.F + 2 else c.face
  chord_val : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
    (ref.chord a b).1 =
      if c.ports.length = 2 then
        if (nodeMapLabTable M'.toNodeMap).getD M.F 0 = a then M.F else M.F + 1
      else if c.ports.length = 3 then
        let u₀ := (nodeMapLabTable M'.toNodeMap).getD (M.F + 2) 0
        let u₁ := (nodeMapLabTable M'.toNodeMap).getD (M.F + 6) 0
        if a = u₀ then (if b = u₁ then M.F + 2 else M.F + 11)
        else if a = u₁ then (if b = (nodeMapLabTable M'.toNodeMap).getD (M.F + 10) 0 then M.F + 6 else M.F + 3)
        else (if b = u₀ then M.F + 10 else M.F + 7)
      else c.face
  chord_not_sameEdge_old : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → ∀ u : Fin M.F,
    ¬ M'.SameEdge (ref.chord a b) ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩
  untouched_sameFace : ∀ u : Fin M.F, ∀ hf : c.face < M.F, ¬ M.SameFace ⟨c.face, hf⟩ u → ∀ v : Fin M.F,
    M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace u v
  untouched_mem : ∀ u : Fin M.F, ∀ hf : c.face < M.F, ¬ M.SameFace ⟨c.face, hf⟩ u →
    ∀ z : Fin M'.F,
      M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ z →
        ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace u w
  untouched_appears : ∀ u : Fin M.F, ∀ hf : c.face < M.F, ¬ M.SameFace ⟨c.face, hf⟩ u → ∀ ω,
    M.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω
  untouched_faceLength : ∀ u : Fin M.F, ∀ hf : c.face < M.F, ¬ M.SameFace ⟨c.face, hf⟩ u →
    M'.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = M.faceLength u
  ref_ne_untouched : ∀ u : Fin M.F, ∀ hf : c.face < M.F, ¬ M.SameFace ⟨c.face, hf⟩ u →
    ¬ M'.SameFace ref.faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧
    ¬ M'.SameFace ref.faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩

private def ch2 (u : ℕ) {F : ℕ} (f0 f1 : Fin F) (a _ : ℕ) : Fin F :=
  if a = u then f0 else f1

private def mkRef2 {M₁ : BaseMap} {c : Cell} {u v : ℕ} {f0 f1 f2 f3 : Fin M₁.F}
    (h2 : c.ports.length = 2) (huv : u ≠ v) (hmem2 : ∀ a ∈ c.ports, a = u ∨ a = v)
    (hne02 : ¬ M₁.SameFace f0 f2)
    (ht0_0 : M₁.t0 f0 = f1) (ht0_1 : M₁.t0 f1 = f0) (ht0_2 : M₁.t0 f2 = f3)
    (ht2_0 : M₁.t2 f0 = f2) (ht2_1 : M₁.t2 f1 = f3)
    (hl0 : M₁.lab f0 = some u) (hl1 : M₁.lab f1 = some v)
    (hl2 : M₁.lab f2 = some u) (hl3 : M₁.lab f3 = some v) :
    CellRefinement M₁.toNodeMap c where
  faceA := f0
  faceB := f2
  chord := ch2 u f0 f1
  faceB_eq_of_ne_two := fun h => (h h2).elim
  faceA_ne_faceB_of_two := fun _ => hne02
  port_in_faceA := fun p hp => by
    rcases hmem2 p hp with rfl | rfl
    · exact ⟨f0, M₁.toMap.sameFace_refl _, hl0⟩
    · exact ⟨f1, by rw [← ht0_0]; exact (M₁.toMap.sameFace_t0 f0).symm, hl1⟩
  port_in_faceB := fun p hp => by
    rcases hmem2 p hp with rfl | rfl
    · exact ⟨f2, M₁.toMap.sameFace_refl _, hl2⟩
    · exact ⟨f3, by rw [← ht0_2]; exact (M₁.toMap.sameFace_t0 f2).symm, hl3⟩
  chord_lab := fun a ha b hb hab => by
    rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
    · exact (hab rfl).elim
    · simp only [ch2, ↓reduceIte, hl0, ht0_0, hl1, and_self]
    · simp only [ch2, huv.symm, ↓reduceIte, hl1, ht0_1, hl0, and_self]
    · exact (hab rfl).elim
  chord_t0 := fun a ha b hb hab => by
    rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
    · exact (hab rfl).elim
    · simp only [ch2, huv.symm, ↓reduceIte]; exact ht0_0
    · simp only [ch2, huv.symm, ↓reduceIte]; exact ht0_1
    · exact (hab rfl).elim
  chord_sameFace_faceA := fun a ha b hb hab => by
    rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
    · exact (hab rfl).elim
    · simp only [ch2, ↓reduceIte]; exact M₁.toMap.sameFace_refl _
    · simp only [ch2, huv.symm, ↓reduceIte]
      rw [← ht0_0]; exact (M₁.toMap.sameFace_t0 f0).symm
    · exact (hab rfl).elim
  chord_t2_faceB_of_two := fun _ a ha b hb hab => by
    rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
    · exact (hab rfl).elim
    · simp only [ch2, ↓reduceIte]; rw [ht2_0]; exact M₁.toMap.sameFace_refl _
    · simp only [ch2, huv.symm, ↓reduceIte]
      rw [ht2_1, ← ht0_2]; exact (M₁.toMap.sameFace_t0 f2).symm
    · exact (hab rfl).elim
  chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
    rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl <;>
      rcases hmem2 a' ha' with rfl | rfl <;> rcases hmem2 b' hb' with rfl | rfl
    all_goals try exact (hab rfl).elim
    all_goals try exact (hab' rfl).elim
    · simp [ch2, M₁.toMap.sameEdge_refl]
    · simp [ch2, huv.symm]
      rw [← ht0_0]; exact M₁.toMap.sameEdge_t0 _
    · simp [ch2, huv.symm]
      rw [← ht0_1]; exact M₁.toMap.sameEdge_t0 _
    · simp [ch2, huv.symm, M₁.toMap.sameEdge_refl]
  tri_boundary := fun h => by wr_omega
  tri_t2_ne := fun h => by wr_omega

private def ch3 (M₃ : BaseMap) (u v w : ℕ) (t_uv t_vw t_wu : Fin M₃.F) (a b : ℕ) : Fin M₃.F :=
  if a = u then if b = v then t_uv else M₃.t0 t_wu
  else if a = v then if b = w then t_vw else M₃.t0 t_uv
  else if b = u then t_wu else M₃.t0 t_vw

private def mkRef3 {M₃ : BaseMap} (hC₃ : M₃.IsClosed) {c : Cell} {u v w : ℕ}
    {t_uv t_vw t_wu : Fin M₃.F}
    (h2 : c.ports.length ≠ 2) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu_c : u ∈ c.ports) (hv_c : v ∈ c.ports) (hw_c : w ∈ c.ports)
    (hmem3 : ∀ a ∈ c.ports, a = u ∨ a = v ∨ a = w)
    (hsf_vw : M₃.SameFace t_vw t_uv) (hsf_wu : M₃.SameFace t_wu t_uv)
    (hlab_tuv : M₃.lab t_uv = some u) (hlab_tvw : M₃.lab t_vw = some v)
    (hlab_twu : M₃.lab t_wu = some w)
    (hlab_tuv0 : M₃.lab (M₃.t0 t_uv) = some v) (hlab_tvw0 : M₃.lab (M₃.t0 t_vw) = some w)
    (hlab_twu0 : M₃.lab (M₃.t0 t_wu) = some u)
    (hne_uv_vw : ¬ M₃.SameEdge t_uv t_vw) (hne_uv_wu : ¬ M₃.SameEdge t_uv t_wu)
    (hne_vw_wu : ¬ M₃.SameEdge t_vw t_wu)
    (ht2_uv_ne : ¬ M₃.SameFace (M₃.t2 t_uv) t_uv)
    (ht2_vw_ne : ¬ M₃.SameFace (M₃.t2 t_vw) t_uv)
    (ht2_wu_ne : ¬ M₃.SameFace (M₃.t2 t_wu) t_uv)
    (htri_all : ∀ z : Fin M₃.F, M₃.SameFace z t_uv →
      M₃.SameEdge z t_uv ∨ M₃.SameEdge z t_vw ∨ M₃.SameEdge z t_wu) :
    CellRefinement M₃.toNodeMap c where
  faceA := t_uv
  faceB := t_uv
  chord := ch3 M₃ u v w t_uv t_vw t_wu
  faceB_eq_of_ne_two := fun _ => rfl
  faceA_ne_faceB_of_two := fun h => (h2 h).elim
  port_in_faceA := fun p hp => by
    rcases hmem3 p hp with rfl | rfl | rfl
    · exact ⟨t_uv, M₃.toMap.sameFace_refl _, hlab_tuv⟩
    · exact ⟨t_vw, hsf_vw, hlab_tvw⟩
    · exact ⟨t_wu, hsf_wu, hlab_twu⟩
  port_in_faceB := fun p hp => by
    rcases hmem3 p hp with rfl | rfl | rfl
    · exact ⟨t_uv, M₃.toMap.sameFace_refl _, hlab_tuv⟩
    · exact ⟨t_vw, hsf_vw, hlab_tvw⟩
    · exact ⟨t_wu, hsf_wu, hlab_twu⟩
  chord_lab := fun a ha b hb hab => by
    rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
    all_goals try exact (hab rfl).elim
    · simp only [ch3, ↓reduceIte, hlab_tuv, hlab_tuv0, and_self]
    · simp only [ch3, hvw.symm, ↓reduceIte, hlab_twu0, hC₃.t0_t0, hlab_twu, and_self]
    · simp only [ch3, huv.symm, huw, ↓reduceIte, hlab_tuv0, hC₃.t0_t0, hlab_tuv, and_self]
    · simp only [ch3, huv.symm, ↓reduceIte, hlab_tvw, hlab_tvw0, and_self]
    · simp only [ch3, huw.symm, hvw.symm, ↓reduceIte, hlab_twu, hlab_twu0, and_self]
    · simp only [ch3, huw.symm, hvw.symm, huv.symm, ↓reduceIte, hlab_tvw0, hC₃.t0_t0, hlab_tvw, and_self]
  chord_t0 := fun a ha b hb hab => by
    rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
    all_goals try exact (hab rfl).elim
    · simp only [ch3, huv.symm, huw, ↓reduceIte]
    · simp only [ch3, hvw.symm, huw.symm, ↓reduceIte, hC₃.t0_t0]
    · simp only [ch3, huv.symm, huw, ↓reduceIte, hC₃.t0_t0]
    · simp only [ch3, huv.symm, huw.symm, hvw.symm, ↓reduceIte]
    · simp only [ch3, huw.symm, hvw.symm, ↓reduceIte]
    · simp only [ch3, huw.symm, hvw.symm, huv.symm, ↓reduceIte, hC₃.t0_t0]
  chord_sameFace_faceA := fun a ha b hb hab => by
    rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
    all_goals try exact (hab rfl).elim
    · simp only [ch3, ↓reduceIte]; exact M₃.toMap.sameFace_refl _
    · simp only [ch3, hvw.symm, ↓reduceIte]; exact (M₃.toMap.sameFace_t0 t_wu).symm.trans hsf_wu
    · simp only [ch3, huv.symm, huw, ↓reduceIte]; exact (M₃.toMap.sameFace_t0 t_uv).symm
    · simp only [ch3, huv.symm, ↓reduceIte]; exact hsf_vw
    · simp only [ch3, huw.symm, hvw.symm, ↓reduceIte]; exact hsf_wu
    · simp only [ch3, huw.symm, hvw.symm, huv.symm, ↓reduceIte]
      exact (M₃.toMap.sameFace_t0 t_vw).symm.trans hsf_vw
  chord_t2_faceB_of_two := fun h => (h2 h).elim
  chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' =>
    threeChord_sameEdge_iff' t_uv t_vw t_wu hne_uv_vw hne_uv_wu hne_vw_wu huv huw hvw
      (hmem3 a ha) (hmem3 b hb) hab (hmem3 a' ha') (hmem3 b' hb') hab'
  tri_boundary := fun _ z hz => by
    rcases htri_all z hz with h1 | h2' | h3'
    · exact ⟨u, hu_c, v, hv_c, huv, by simpa only [ch3, ↓reduceIte] using h1⟩
    · exact ⟨v, hv_c, w, hw_c, hvw, by simpa only [ch3, huv.symm, ↓reduceIte] using h2'⟩
    · exact ⟨w, hw_c, u, hu_c, huw.symm, by simpa only [ch3, huw.symm, hvw.symm, ↓reduceIte] using h3'⟩
  tri_t2_ne := fun _ a ha b hb hab => by
    have hsf_t0 : ∀ q : Fin M₃.F, ¬ M₃.SameFace (M₃.t2 q) t_uv →
        ¬ M₃.SameFace (M₃.t2 (M₃.t0 q)) t_uv := by
      intro q hq h; rw [← hC₃.t0_t2] at h; exact hq ((M₃.toMap.sameFace_t0 (M₃.t2 q)).trans h)
    rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
    all_goals try exact (hab rfl).elim
    · simp only [ch3, ↓reduceIte]; exact ht2_uv_ne
    · simp only [ch3, hvw.symm, ↓reduceIte]; exact hsf_t0 t_wu ht2_wu_ne
    · simp only [ch3, huv.symm, huw, ↓reduceIte]; exact hsf_t0 t_uv ht2_uv_ne
    · simp only [ch3, huv.symm, ↓reduceIte]; exact ht2_vw_ne
    · simp only [ch3, huw.symm, hvw.symm, ↓reduceIte]; exact ht2_wu_ne
    · simp only [ch3, huw.symm, hvw.symm, huv.symm, ↓reduceIte]; exact hsf_t0 t_vw ht2_vw_ne

private theorem ch3_not_sameEdge {M₃ : BaseMap} {u v w : ℕ} {t_uv t_vw t_wu z : Fin M₃.F}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huv_ne : ¬ M₃.SameEdge t_uv z) (hvw_ne : ¬ M₃.SameEdge t_vw z)
    (hwu_ne : ¬ M₃.SameEdge t_wu z)
    {a b : ℕ} (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w) (hab : a ≠ b) :
    ¬ M₃.SameEdge (ch3 M₃ u v w t_uv t_vw t_wu a b) z := by
  have hse_t0 : ∀ q : Fin M₃.F, ¬ M₃.SameEdge q z → ¬ M₃.SameEdge (M₃.t0 q) z :=
    fun q hq h => hq ((M₃.toMap.sameEdge_t0 q).trans h)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals try exact (hab rfl).elim
  · simp only [ch3, ↓reduceIte]; exact huv_ne
  · simp only [ch3, hvw.symm, ↓reduceIte]; exact hse_t0 t_wu hwu_ne
  · simp only [ch3, huv.symm, huw, ↓reduceIte]; exact hse_t0 t_uv huv_ne
  · simp only [ch3, huv.symm, ↓reduceIte]; exact hvw_ne
  · simp only [ch3, huw.symm, hvw.symm, ↓reduceIte]; exact hwu_ne
  · simp only [ch3, huw.symm, hvw.symm, huv.symm, ↓reduceIte]; exact hse_t0 t_vw hvw_ne

private theorem ch3_val {M₃ : BaseMap} {u v w f : ℕ} {t_uv t_vw t_wu : Fin M₃.F}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (htuv_val : t_uv.1 = f + 2) (htvw_val : t_vw.1 = f + 6) (htwu_val : t_wu.1 = f + 10)
    (htuv0_val : (M₃.t0 t_uv).1 = f + 3) (htvw0_val : (M₃.t0 t_vw).1 = f + 7)
    (htwu0_val : (M₃.t0 t_wu).1 = f + 11)
    {a b : ℕ} (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w) (hab : a ≠ b) :
    (ch3 M₃ u v w t_uv t_vw t_wu a b).1 =
      if a = u then (if b = v then f + 2 else f + 11)
      else if a = v then (if b = w then f + 6 else f + 3)
      else (if b = u then f + 10 else f + 7) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals try exact (hab rfl).elim
  · simp only [ch3, ↓reduceIte, htuv_val]
  · simp only [ch3, hvw.symm, ↓reduceIte, htwu0_val]
  · simp only [ch3, huv.symm, huw, ↓reduceIte, htuv0_val]
  · simp only [ch3, huv.symm, ↓reduceIte, htvw_val]
  · simp only [ch3, huw.symm, hvw.symm, ↓reduceIte, htwu_val]
  · simp only [ch3, huw.symm, hvw.symm, huv.symm, ↓reduceIte, htvw0_val]

private theorem diskRefineCell_spec_2 {M : BaseMap} (hM : M.IsValid) {c : Cell}
    (hnd : c.ports.Nodup) (hf : c.face < M.F)
    (happ : M.AppearsAround ⟨c.face, hf⟩ c.ports)
    (h2 : c.ports.length = 2) (hfl2_0 : M.faceLength ⟨c.face, hf⟩ = 2) :
    Nonempty (DiskCellStep M (diskRefineCell M c) c) := by
  have hC := hM.isClosed
  have hM'_eq : diskRefineCell M c = M.addEdge ⟨c.face, hf⟩ (M.faceStep ⟨c.face, hf⟩) := by
    unfold diskRefineCell; simp [h2, hf]
  let x₀ : Fin M.F := ⟨c.face, hf⟩
  let x₁ : Fin M.F := M.faceStep x₀
  have hfl2 : M.faceLength x₀ = c.ports.length := by rw [h2]; exact hfl2_0
  obtain ⟨hmem_orb, hne_orb, hcov_orb⟩ := faceOrbit_exact_ports hM.1 hnd hfl2 happ
  obtain ⟨u, _, hlab₀⟩ := hmem_orb ⟨0, by wr_omega⟩
  obtain ⟨v, _, hlab₁⟩ := hmem_orb ⟨1, by wr_omega⟩
  have huv : u ≠ v := fun heq =>
    hne_orb ⟨0, by wr_omega⟩ ⟨1, by wr_omega⟩ (by intro h; simp at h) (by rw [hlab₀, hlab₁, heq])
  have hmem2 : ∀ a ∈ c.ports, a = u ∨ a = v := by
    intro a ha
    obtain ⟨⟨k, hk⟩, hklab⟩ := hcov_orb a ha
    have hk2 : k < 2 := by wr_omega
    rcases k with _ | _ | k
    · left; exact Option.some.inj (hklab.symm.trans hlab₀)
    · right; exact Option.some.inj (hklab.symm.trans hlab₁)
    · wr_omega
  have hx₀x₁ : M.SameFaceOrbit x₀ x₁ := ⟨1, rfl⟩
  have hne₀₁ : x₀ ≠ x₁ := fun h => huv (Option.some.inj (hlab₀.symm.trans (h ▸ hlab₁)))
  let M₁ := M.addEdge x₀ x₁
  have hV₁ : M₁.IsValid := BaseMap.addEdge_isValid hM hx₀x₁ hne₀₁
  obtain ⟨_, _, hne02⟩ := map_addEdge_new_faces' hC hx₀x₁ hne₀₁
  have hlab_n0 : M₁.lab M.toMap.newFlag0 = some u := by simp [M₁, Map.newFlag0]; exact hlab₀
  have hlab_n1 : M₁.lab M.toMap.newFlag1 = some v := by simp [M₁, Map.newFlag1]; exact hlab₁
  have hlab_n2 : M₁.lab M.toMap.newFlag2 = some u := by simp [M₁, Map.newFlag2]; exact hlab₀
  have hlab_n3 : M₁.lab M.toMap.newFlag3 = some v := by simp [M₁, Map.newFlag3]; exact hlab₁
  have hltF : M.F ≤ M₁.F := by dsimp [M₁, BaseMap.addEdge, Map.addEdge]; wr_omega
  have htab0 : (nodeMapLabTable M₁.toNodeMap).getD M.F 0 = u := by
    have h := nodeMapLabTable_getD M₁.toNodeMap M.toMap.newFlag0
    change (nodeMapLabTable M₁.toNodeMap).getD M.F 0 = (M₁.lab M.toMap.newFlag0).getD 0 at h
    rw [h, hlab_n0]; rfl
  let ref2 : CellRefinement M₁.toNodeMap c :=
    mkRef2 (M₁ := M₁) h2 huv hmem2 hne02
      M.toMap.extT0_new0 M.toMap.extT0_new1 M.toMap.extT0_new2
      M.toMap.extT2_new0 M.toMap.extT2_new1 hlab_n0 hlab_n1 hlab_n2 hlab_n3
  rw [hM'_eq]
  exact ⟨{
    hF := hltF, valid := hV₁, euler := Map.eulerChar_addEdge hC hx₀x₁ hne₀₁
    isNode_iff := BaseMap.addEdge_isNode_iff M x₀ x₁
    t0_old := fun z => M.toMap.extT0_old z
    t2_old := fun z => M.toMap.extT2_old z
    lab_old := fun z => by simp [z.2]
    lab_pred := fun P hP => baseMap_addEdge_lab_in_set x₀ x₁ P hP
    sameEdge_old := fun a b => map_addEdge_sameEdge_old_iff' x₀ x₁ a b
    ref := ref2
    faceA_val := by simp [ref2, mkRef2, Map.newFlag0, h2]
    chord_val := fun a _ b _ _ => by
      change (ch2 u M.toMap.newFlag0 M.toMap.newFlag1 a b).1 =
        if c.ports.length = 2 then
          if (nodeMapLabTable M₁.toNodeMap).getD M.F 0 = a then M.F else M.F + 1
        else _
      simp only [h2, ↓reduceIte, htab0]
      by_cases hau : a = u
      · subst hau; simp [ch2, Map.newFlag0]
      · simp [ch2, hau, Ne.symm hau, Map.newFlag1]
    chord_not_sameEdge_old := fun a _ _ _ _ z => by
      apply map_addEdge_not_sameEdge_new_old' x₀ x₁ _ z
      dsimp only [ref2, mkRef2, ch2]; split_ifs <;> simp [Map.newFlag0, Map.newFlag1]
    untouched_sameFace := fun z _ hz q => Map.addEdge_sameFace_untouched_iff hC hx₀x₁ hne₀₁ hz q
    untouched_mem := fun z _ hz q hq => map_addEdge_sameFace_untouched_mem' hC hx₀x₁ hne₀₁ hz hq
    untouched_appears := fun z _ hz ω hω => BaseMap.addEdge_appearsAround_untouched hC hx₀x₁ hz hω
    untouched_faceLength := fun z _ hz => map_addEdge_faceLength_untouched hC hx₀x₁ hne₀₁ hz
    ref_ne_untouched := fun z _ hz => map_addEdge_not_sameFace_new_untouched' hC hx₀x₁ hne₀₁ hz }⟩

private theorem diskRefineCell_spec_3 {M : BaseMap} (hM : M.IsValid) {c : Cell}
    (hnd : c.ports.Nodup) (hf : c.face < M.F)
    (happ : M.AppearsAround ⟨c.face, hf⟩ c.ports)
    (h2 : c.ports.length ≠ 2) (h3 : c.ports.length = 3)
    (hfl3_0 : M.faceLength ⟨c.face, hf⟩ = 3) :
    Nonempty (DiskCellStep M (diskRefineCell M c) c) := by
  have hC := hM.isClosed
  have hnot2 : ¬ (c.ports.length = 2 ∧ c.face < M.F) := fun h => h2 h.1
  have hcond3 : c.ports.length = 3 ∧ c.face < M.F := ⟨h3, hf⟩
  let x₀ : Fin M.F := ⟨c.face, hf⟩
  let x₁ : Fin M.F := M.faceStep x₀
  let x₂ : Fin M.F := M.faceStep x₁
  have hfl3_len : M.faceLength x₀ = c.ports.length := by rw [h3]; exact hfl3_0
  obtain ⟨hmem_orb, hne_orb, hcov_orb⟩ := faceOrbit_exact_ports hM.1 hnd hfl3_len happ
  obtain ⟨u, hu_c, hlab₀⟩ := hmem_orb ⟨0, by wr_omega⟩
  obtain ⟨v, hv_c, hlab₁⟩ := hmem_orb ⟨1, by wr_omega⟩
  obtain ⟨w, hw_c, hlab₂⟩ := hmem_orb ⟨2, by wr_omega⟩
  have huv : u ≠ v := fun heq => hne_orb ⟨0, by wr_omega⟩ ⟨1, by wr_omega⟩ (by intro h; simp at h) (by rw [hlab₀, hlab₁, heq])
  have huw : u ≠ w := fun heq => hne_orb ⟨0, by wr_omega⟩ ⟨2, by wr_omega⟩ (by intro h; simp at h) (by rw [hlab₀, hlab₂, heq])
  have hvw : v ≠ w := fun heq => hne_orb ⟨1, by wr_omega⟩ ⟨2, by wr_omega⟩ (by intro h; simp at h) (by rw [hlab₁, hlab₂, heq])
  have hmem3 : ∀ a ∈ c.ports, a = u ∨ a = v ∨ a = w := by
    intro a ha
    obtain ⟨⟨k, hk⟩, hklab⟩ := hcov_orb a ha
    have hk3 : k < 3 := by wr_omega
    rcases k with _ | _ | _ | k
    · left; exact Option.some.inj (hklab.symm.trans hlab₀)
    · right; left; exact Option.some.inj (hklab.symm.trans hlab₁)
    · right; right; exact Option.some.inj (hklab.symm.trans hlab₂)
    · wr_omega
  have hx₀x₁ : M.SameFaceOrbit x₀ x₁ := ⟨1, rfl⟩
  have hne₀₁ : x₀ ≠ x₁ := fun h => huv (Option.some.inj (hlab₀.symm.trans (h ▸ hlab₁)))
  let M₁ := M.addEdge x₀ x₁
  have hV₁ : M₁.IsValid := BaseMap.addEdge_isValid hM hx₀x₁ hne₀₁
  have hC₁ : M₁.IsClosed := hV₁.isClosed
  obtain ⟨_, hsf1_n2, hne1_02⟩ := map_addEdge_new_faces' hC hx₀x₁ hne₀₁
  let y₁ : Fin M₁.F := M.toMap.oldFlag x₁
  let y₂ : Fin M₁.F := M.toMap.oldFlag x₂
  let y₀ : Fin M₁.F := M.toMap.newFlag2
  have hright1 := Map.addEdge_faceStep_right hC hx₀x₁ hne₀₁ (by wr_omega : 1 < M.faceLength x₀) rfl
  have hfl1 : M₁.faceLength y₁ = 3 := by
    have h := (Map.faceLength_addEdge hC hx₀x₁ hne₀₁ (by wr_omega : 1 < M.faceLength x₀) rfl).2
    change M₁.faceLength y₁ = M.faceLength x₀ - 1 + 1 at h; wr_omega
  have hy₁_to_y₂ : M₁.faceStep^[1] y₁ = y₂ := by
    have h := hright1.1 1 (by wr_omega)
    change M₁.faceStep^[1] y₁ = M.toMap.oldFlag (M.faceStep^[2] x₀) at h
    exact h
  have hy₁_to_y₀ : M₁.faceStep^[2] y₁ = y₀ := by
    have heq : 2 = M.faceLength x₀ - 1 := by wr_omega
    rw [heq]; exact hright1.2
  have hlab1_y₁ : M₁.lab y₁ = some v := by simp [M₁, y₁, Map.oldFlag, x₁.2]; exact hlab₁
  have hlab1_y₂ : M₁.lab y₂ = some w := by simp [M₁, y₂, Map.oldFlag, x₂.2]; exact hlab₂
  have hlab1_y₀ : M₁.lab y₀ = some u := by simp [M₁, y₀, Map.newFlag2]; exact hlab₀
  have hy₁y₂ : M₁.SameFaceOrbit y₁ y₂ := ⟨1, hy₁_to_y₂⟩
  have hne1_y₁y₂ : y₁ ≠ y₂ := fun h => hvw (Option.some.inj (hlab1_y₁.symm.trans (h ▸ hlab1_y₂)))
  let M₂ := M₁.addEdge y₁ y₂
  have hV₂ : M₂.IsValid := BaseMap.addEdge_isValid hV₁ hy₁y₂ hne1_y₁y₂
  have hC₂ : M₂.IsClosed := hV₂.isClosed
  obtain ⟨_, hsf2_n2, hne2_02⟩ := map_addEdge_new_faces' hC₁ hy₁y₂ hne1_y₁y₂
  let z₂ : Fin M₂.F := M₁.toMap.oldFlag y₂
  let z₀ : Fin M₂.F := M₁.toMap.oldFlag y₀
  have hright2 := Map.addEdge_faceStep_right hC₁ hy₁y₂ hne1_y₁y₂ (by wr_omega : 1 < M₁.faceLength y₁) hy₁_to_y₂
  have hfl2 : M₂.faceLength z₂ = 3 := by
    have h := (Map.faceLength_addEdge hC₁ hy₁y₂ hne1_y₁y₂ (by wr_omega : 1 < M₁.faceLength y₁) hy₁_to_y₂).2
    change M₂.faceLength z₂ = M₁.faceLength y₁ - 1 + 1 at h; wr_omega
  have hz₂_to_z₀ : M₂.faceStep^[1] z₂ = z₀ := by
    have h := hright2.1 1 (by wr_omega); simpa only [M₂, z₂, z₀, hy₁_to_y₀] using h
  have hz₂_to_n2 : M₂.faceStep^[2] z₂ = M₁.toMap.newFlag2 := by
    have heq : 2 = M₁.faceLength y₁ - 1 := by wr_omega
    rw [heq]; exact hright2.2
  have hlab2_z₂ : M₂.lab z₂ = some w := by simp [M₂, z₂, Map.oldFlag, y₂.2, hlab1_y₂]
  have hlab2_z₀ : M₂.lab z₀ = some u := by simp [M₂, z₀, Map.oldFlag, y₀.2, hlab1_y₀]
  have hz₂z₀ : M₂.SameFaceOrbit z₂ z₀ := ⟨1, hz₂_to_z₀⟩
  have hne2_z₂z₀ : z₂ ≠ z₀ := fun h => huw.symm (Option.some.inj (hlab2_z₂.symm.trans (h ▸ hlab2_z₀)))
  let M₃ := M₂.addEdge z₂ z₀
  have hV₃ : M₃.IsValid := BaseMap.addEdge_isValid hV₂ hz₂z₀ hne2_z₂z₀
  have hC₃ : M₃.IsClosed := hV₃.isClosed
  obtain ⟨_, hsf3_n2, hne3_02⟩ := map_addEdge_new_faces' hC₂ hz₂z₀ hne2_z₂z₀
  have hright3 := Map.addEdge_faceStep_right hC₂ hz₂z₀ hne2_z₂z₀ (by wr_omega : 1 < M₂.faceLength z₂) hz₂_to_z₀
  have hfl3 : M₃.faceLength (M₂.toMap.oldFlag z₀) = 3 := by
    have h := (Map.faceLength_addEdge hC₂ hz₂z₀ hne2_z₂z₀ (by wr_omega : 1 < M₂.faceLength z₂) hz₂_to_z₀).2
    change M₃.faceLength (M₂.toMap.oldFlag z₀) = M₂.faceLength z₂ - 1 + 1 at h; wr_omega
  let t_uv : Fin M₃.F := M₂.toMap.oldFlag z₀
  let t_vw : Fin M₃.F := M₂.toMap.oldFlag M₁.toMap.newFlag2
  let t_wu : Fin M₃.F := M₂.toMap.newFlag2
  have htri_step1 : M₃.faceStep^[1] t_uv = t_vw := by
    have h := hright3.1 1 (by wr_omega); simpa only [M₃, t_uv, t_vw, hz₂_to_n2] using h
  have htri_step2 : M₃.faceStep^[2] t_uv = t_wu := by
    have heq : 2 = M₂.faceLength z₂ - 1 := by wr_omega
    rw [heq]; exact hright3.2
  have hsf_vw : M₃.SameFace t_vw t_uv := by
    rw [← htri_step1]; exact (M₃.toMap.sameFace_faceStep_iterate t_uv 1).symm
  have hsf_wu : M₃.SameFace t_wu t_uv := by
    rw [← htri_step2]; exact (M₃.toMap.sameFace_faceStep_iterate t_uv 2).symm
  have hlab_tuv : M₃.lab t_uv = some u := by simp [M₃, t_uv, Map.oldFlag, z₀.2, hlab2_z₀]
  have hlab_tvw : M₃.lab t_vw = some v := by
    simp [M₃, BaseMap.addEdge, t_vw, Map.oldFlag, M₂, Map.newFlag2, hlab1_y₁]
  have hlab_twu : M₃.lab t_wu = some w := by simp [M₃, t_wu, Map.newFlag2, hlab2_z₂]
  have ht0_tuv : M₃.t0 t_uv = M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag3) := by
    change M₂.toMap.extT0 (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) = _
    rw [Map.extT0_old]; congr 1
    change M₁.toMap.extT0 (M₁.toMap.oldFlag M.toMap.newFlag2) = _
    rw [Map.extT0_old]; congr 1; exact M.toMap.extT0_new2
  have ht0_tvw : M₃.t0 t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag3 := by
    change M₂.toMap.extT0 (M₂.toMap.oldFlag M₁.toMap.newFlag2) = _
    rw [Map.extT0_old]; congr 1; exact M₁.toMap.extT0_new2
  have ht0_twu : M₃.t0 t_wu = M₂.toMap.newFlag3 := M₂.toMap.extT0_new2
  have hlab_tuv0 : M₃.lab (M₃.t0 t_uv) = some v := by
    rw [ht0_tuv]; simp [M₃, M₂, M₁, BaseMap.addEdge, Map.oldFlag, Map.newFlag3]; exact hlab₁
  have hlab_tvw0 : M₃.lab (M₃.t0 t_vw) = some w := by
    rw [ht0_tvw]; simp [M₃, M₂, BaseMap.addEdge, Map.oldFlag, Map.newFlag3]; exact hlab1_y₂
  have hlab_twu0 : M₃.lab (M₃.t0 t_wu) = some u := by
    rw [ht0_twu]; simp [M₃, Map.newFlag3]; exact hlab2_z₀
  have hne_uv_vw : ¬ M₃.SameEdge t_uv t_vw := by
    rw [show t_uv = M₂.toMap.oldFlag z₀ from rfl, show t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag2 from rfl,
      map_addEdge_sameEdge_old_iff']
    intro h; exact map_addEdge_not_sameEdge_new_old' y₁ y₂ (by simp [Map.newFlag2]) y₀ h.symm
  have hne_uv_wu : ¬ M₃.SameEdge t_uv t_wu := fun h =>
    map_addEdge_not_sameEdge_new_old' z₂ z₀ (by dsimp only [t_wu]; simp [Map.newFlag2]) z₀ h.symm
  have hne_vw_wu : ¬ M₃.SameEdge t_vw t_wu := fun h =>
    map_addEdge_not_sameEdge_new_old' z₂ z₀ (by dsimp only [t_wu]; simp [Map.newFlag2]) M₁.toMap.newFlag2 h.symm
  have ht2_uv_ne : ¬ M₃.SameFace (M₃.t2 t_uv) t_uv := by
    have ht2 : M₃.t2 t_uv = M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag0) := by
      change M₂.toMap.extT2 (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) = _
      rw [Map.extT2_old]; congr 1
      change M₁.toMap.extT2 (M₁.toMap.oldFlag M.toMap.newFlag2) = _
      rw [Map.extT2_old]; congr 1; exact M.toMap.extT2_new2
    rw [ht2]
    have h1 : ¬ M₁.SameFace y₁ M.toMap.newFlag0 := fun h => hne1_02 (hsf1_n2.trans h).symm
    have h2' : ¬ M₂.SameFace z₂ (M₁.toMap.oldFlag M.toMap.newFlag0) :=
      (Map.addEdge_not_sameFace_split_untouched hC₁ hy₁y₂ hne1_y₁y₂ h1).2
    exact fun h => (Map.addEdge_not_sameFace_split_untouched hC₂ hz₂z₀ hne2_z₂z₀ h2').2 h.symm
  have ht2_vw_ne : ¬ M₃.SameFace (M₃.t2 t_vw) t_uv := by
    have ht2 : M₃.t2 t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag0 := by
      change M₂.toMap.extT2 (M₂.toMap.oldFlag M₁.toMap.newFlag2) = _
      rw [Map.extT2_old]; congr 1; exact M₁.toMap.extT2_new2
    rw [ht2]
    have h2' : ¬ M₂.SameFace z₂ M₁.toMap.newFlag0 := fun h => hne2_02 (hsf2_n2.trans h).symm
    exact fun h => (Map.addEdge_not_sameFace_split_untouched hC₂ hz₂z₀ hne2_z₂z₀ h2').2 h.symm
  have ht2_wu_ne : ¬ M₃.SameFace (M₃.t2 t_wu) t_uv := by
    have ht2 : M₃.t2 t_wu = M₂.toMap.newFlag0 := M₂.toMap.extT2_new2
    rw [ht2]; exact fun h => hne3_02 (h.trans hsf3_n2.symm)
  have htri_all : ∀ z : Fin M₃.F, M₃.SameFace z t_uv →
      M₃.SameEdge z t_uv ∨ M₃.SameEdge z t_vw ∨ M₃.SameEdge z t_wu := by
    intro z hz
    rcases hC₃.sameFace_iff_orbits.mp hz.symm with horb | horb
    · obtain ⟨r, hr, rfl⟩ := hC₃.exists_lt_faceLength_of_sameFaceOrbit horb
      rw [hfl3] at hr
      rcases r with _ | _ | _ | r
      · exact Or.inl (M₃.toMap.sameEdge_refl _)
      · rw [htri_step1]; exact Or.inr (Or.inl (M₃.toMap.sameEdge_refl _))
      · rw [htri_step2]; exact Or.inr (Or.inr (M₃.toMap.sameEdge_refl _))
      · wr_omega
    · have horb' : M₃.SameFaceOrbit t_uv (M₃.t0 z) := hC₃.sameFaceOrbit_t0_iff.mp horb
      obtain ⟨r, hr, heq⟩ := hC₃.exists_lt_faceLength_of_sameFaceOrbit horb'
      rw [hfl3] at hr
      have hz_se : M₃.SameEdge z (M₃.t0 z) := M₃.toMap.sameEdge_t0 z
      rcases r with _ | _ | _ | r
      · exact Or.inl (hz_se.trans (by rw [← heq]; exact M₃.toMap.sameEdge_refl _))
      · rw [htri_step1] at heq; exact Or.inr (Or.inl (hz_se.trans (by rw [← heq])))
      · rw [htri_step2] at heq; exact Or.inr (Or.inr (hz_se.trans (by rw [← heq])))
      · wr_omega
  have hF_le : M.F ≤ M₃.F := by dsimp [M₃, M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega
  have hcast : ∀ z : Fin M.F, M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z)) =
      ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := fun _ => rfl
  have hunt_step : ∀ z : Fin M.F, ¬ M.SameFace x₀ z →
      ¬ M.SameFace x₀ z ∧ ¬ M₁.SameFace y₁ (M.toMap.oldFlag z) ∧
        ¬ M₂.SameFace z₂ (M₁.toMap.oldFlag (M.toMap.oldFlag z)) := by
    intro z hz
    have h1 : ¬ M₁.SameFace y₁ (M.toMap.oldFlag z) :=
      (Map.addEdge_not_sameFace_split_untouched hC hx₀x₁ hne₀₁ hz).2
    have h2' : ¬ M₂.SameFace z₂ (M₁.toMap.oldFlag (M.toMap.oldFlag z)) :=
      (Map.addEdge_not_sameFace_split_untouched hC₁ hy₁y₂ hne1_y₁y₂ h1).2
    exact ⟨hz, h1, h2'⟩
  have htuv_val : t_uv.1 = M.F + 2 := rfl
  have htvw_val : t_vw.1 = M.F + 6 := rfl
  have htwu_val : t_wu.1 = M.F + 10 := rfl
  have htuv0_val : (M₃.t0 t_uv).1 = M.F + 3 := by rw [ht0_tuv]; rfl
  have htvw0_val : (M₃.t0 t_vw).1 = M.F + 7 := by rw [ht0_tvw]; rfl
  have htwu0_val : (M₃.t0 t_wu).1 = M.F + 11 := by rw [ht0_twu]; rfl
  have htab_u : (nodeMapLabTable M₃.toNodeMap).getD (M.F + 2) 0 = u := by
    have h := nodeMapLabTable_getD M₃.toNodeMap t_uv
    simpa [htuv_val, hlab_tuv] using h
  have htab_v : (nodeMapLabTable M₃.toNodeMap).getD (M.F + 6) 0 = v := by
    have h := nodeMapLabTable_getD M₃.toNodeMap t_vw
    simpa [htvw_val, hlab_tvw] using h
  have htab_w : (nodeMapLabTable M₃.toNodeMap).getD (M.F + 10) 0 = w := by
    have h := nodeMapLabTable_getD M₃.toNodeMap t_wu
    simpa [htwu_val, hlab_twu] using h
  have hM'_eq : diskRefineCell M c = M₃ := by
    unfold diskRefineCell
    simp [h3, hf]; rfl
  let ref3 : CellRefinement M₃.toNodeMap c :=
    mkRef3 hC₃ h2 huv huw hvw hu_c hv_c hw_c hmem3 hsf_vw hsf_wu
      hlab_tuv hlab_tvw hlab_twu hlab_tuv0 hlab_tvw0 hlab_twu0
      hne_uv_vw hne_uv_wu hne_vw_wu ht2_uv_ne ht2_vw_ne ht2_wu_ne htri_all
  have hch_ne_old : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → ∀ z : Fin M.F,
      ¬ M₃.SameEdge (ref3.chord a b) ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := by
    intro a ha b hb hab z
    have huv_ne : ¬ M₃.SameEdge t_uv ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := by
      rw [← hcast z]
      change ¬ M₃.SameEdge (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) _
      rw [map_addEdge_sameEdge_old_iff', map_addEdge_sameEdge_old_iff']
      exact map_addEdge_not_sameEdge_new_old' x₀ x₁ (by simp [Map.newFlag2]) z
    have hvw_ne : ¬ M₃.SameEdge t_vw ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := by
      rw [← hcast z]
      change ¬ M₃.SameEdge (M₂.toMap.oldFlag M₁.toMap.newFlag2) _
      rw [map_addEdge_sameEdge_old_iff']
      exact map_addEdge_not_sameEdge_new_old' y₁ y₂ (by simp [Map.newFlag2]) (M.toMap.oldFlag z)
    have hwu_ne : ¬ M₃.SameEdge t_wu ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := by
      rw [← hcast z]
      exact map_addEdge_not_sameEdge_new_old' z₂ z₀ (by dsimp only [t_wu]; simp [Map.newFlag2])
        (M₁.toMap.oldFlag (M.toMap.oldFlag z))
    exact ch3_not_sameEdge huv huw hvw huv_ne hvw_ne hwu_ne (hmem3 a ha) (hmem3 b hb) hab
  rw [hM'_eq]
  exact ⟨{
    hF := hF_le, valid := hV₃
    euler := (Map.eulerChar_addEdge hC₂ hz₂z₀ hne2_z₂z₀).trans
      ((Map.eulerChar_addEdge hC₁ hy₁y₂ hne1_y₁y₂).trans (Map.eulerChar_addEdge hC hx₀x₁ hne₀₁))
    isNode_iff := fun a => (BaseMap.addEdge_isNode_iff M₂ z₂ z₀ a).trans
      ((BaseMap.addEdge_isNode_iff M₁ y₁ y₂ a).trans (BaseMap.addEdge_isNode_iff M x₀ x₁ a))
    t0_old := fun z => by
      rw [← hcast z, ← hcast (M.t0 z)]
      change M₂.toMap.extT0 (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z))) = _
      rw [Map.extT0_old]; congr 1
      change M₁.toMap.extT0 (M₁.toMap.oldFlag (M.toMap.oldFlag z)) = _
      rw [Map.extT0_old]; congr 1; exact M.toMap.extT0_old z
    t2_old := fun z => by
      rw [← hcast z, ← hcast (M.t2 z)]
      change M₂.toMap.extT2 (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z))) = _
      rw [Map.extT2_old]; congr 1
      change M₁.toMap.extT2 (M₁.toMap.oldFlag (M.toMap.oldFlag z)) = _
      rw [Map.extT2_old]; congr 1; exact M.toMap.extT2_old z
    lab_old := fun z => by
      rw [← hcast z]
      have hz1 : z.1 < M₁.F := by dsimp [M₁, BaseMap.addEdge, Map.addEdge]; wr_omega
      have hz2 : z.1 < M₂.F := by dsimp [M₂, M₁, BaseMap.addEdge, Map.addEdge]; wr_omega
      simp [M₃, M₂, M₁, Map.oldFlag, z.2, hz1, hz2]
    lab_pred := fun P hP =>
      baseMap_addEdge_lab_in_set z₂ z₀ P
        (baseMap_addEdge_lab_in_set y₁ y₂ P (baseMap_addEdge_lab_in_set x₀ x₁ P hP))
    sameEdge_old := fun a b => by
      rw [← hcast a, ← hcast b, map_addEdge_sameEdge_old_iff',
        map_addEdge_sameEdge_old_iff', map_addEdge_sameEdge_old_iff']
    ref := ref3
    faceA_val := by simp [ref3, mkRef3, htuv_val, h3]
    chord_val := fun a ha b hb hab => by
      simp only [ref3, mkRef3, h3, ↓reduceIte, htab_u, htab_v, htab_w]
      exact ch3_val huv huw hvw htuv_val htvw_val htwu_val htuv0_val htvw0_val htwu0_val
        (hmem3 a ha) (hmem3 b hb) hab
    chord_not_sameEdge_old := hch_ne_old
    untouched_sameFace := fun z _ hz q => by
      obtain ⟨h0, h1, h2'⟩ := hunt_step z hz
      rw [← hcast z, ← hcast q,
        Map.addEdge_sameFace_untouched_iff hC₂ hz₂z₀ hne2_z₂z₀ h2',
        Map.addEdge_sameFace_untouched_iff hC₁ hy₁y₂ hne1_y₁y₂ h1,
        Map.addEdge_sameFace_untouched_iff hC hx₀x₁ hne₀₁ h0]
    untouched_mem := fun z _ hz q hq => by
      obtain ⟨h0, h1, h2'⟩ := hunt_step z hz
      rw [← hcast z] at hq
      obtain ⟨q₂, rfl, hq₂⟩ := map_addEdge_sameFace_untouched_mem' hC₂ hz₂z₀ hne2_z₂z₀ h2' hq
      obtain ⟨q₁, rfl, hq₁⟩ := map_addEdge_sameFace_untouched_mem' hC₁ hy₁y₂ hne1_y₁y₂ h1 hq₂
      obtain ⟨q₀, rfl, hq₀⟩ := map_addEdge_sameFace_untouched_mem' hC hx₀x₁ hne₀₁ h0 hq₁
      exact ⟨q₀, hcast q₀, hq₀⟩
    untouched_appears := fun z _ hz ω hω => by
      obtain ⟨h0, h1, h2'⟩ := hunt_step z hz
      rw [← hcast z]
      exact BaseMap.addEdge_appearsAround_untouched hC₂ hz₂z₀ h2'
        (BaseMap.addEdge_appearsAround_untouched hC₁ hy₁y₂ h1
          (BaseMap.addEdge_appearsAround_untouched hC hx₀x₁ h0 hω))
    untouched_faceLength := fun z _ hz => by
      obtain ⟨h0, h1, h2'⟩ := hunt_step z hz
      rw [← hcast z,
        map_addEdge_faceLength_untouched hC₂ hz₂z₀ hne2_z₂z₀ h2',
        map_addEdge_faceLength_untouched hC₁ hy₁y₂ hne1_y₁y₂ h1,
        map_addEdge_faceLength_untouched hC hx₀x₁ hne₀₁ h0]
    ref_ne_untouched := fun z _ hz => by
      obtain ⟨_, _, h2'⟩ := hunt_step z hz
      have hne := (Map.addEdge_not_sameFace_split_untouched hC₂ hz₂z₀ hne2_z₂z₀ h2').2
      rw [← hcast z]; exact ⟨hne, hne⟩ }⟩

private theorem diskRefineCell_spec_le1 {M : BaseMap} (hM : M.IsValid) {c : Cell}
    (hlen : c.ports.length ≤ 3) (hf : c.face < M.F)
    (happ : M.AppearsAround ⟨c.face, hf⟩ c.ports)
    (h2 : c.ports.length ≠ 2) (h3 : c.ports.length ≠ 3) :
    Nonempty (DiskCellStep M (diskRefineCell M c) c) := by
  have hM'_eq : diskRefineCell M c = M := by
    unfold diskRefineCell
    simp [h2, h3]
  have hle1 : c.ports.length ≤ 1 := by wr_omega
  have hport_in : ∀ p ∈ c.ports, ∃ z : Fin M.F, M.SameFace z ⟨c.face, hf⟩ ∧ M.lab z = some p := by
    intro p hp
    obtain ⟨x, hfx, pos, _, _, hlab⟩ := happ
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨M.faceStep^[pos ⟨k, hk⟩] x,
      (hfx.trans (M.toMap.sameFace_faceStep_iterate x _)).symm, hlab ⟨k, hk⟩⟩
  have hno2 : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → False := by
    intro a ha b hb hab
    obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb
    have : ia = ib := by wr_omega
    exact hab (by subst this; rfl)
  rw [hM'_eq]
  exact ⟨{
    hF := le_rfl, valid := hM, euler := rfl, isNode_iff := fun _ => Iff.rfl
    t0_old := fun _ => rfl, t2_old := fun _ => rfl, lab_old := fun _ => rfl
    lab_pred := fun _ hP => hP
    sameEdge_old := fun _ _ => Iff.rfl
    ref := {
      faceA := ⟨c.face, hf⟩, faceB := ⟨c.face, hf⟩, chord := fun _ _ => ⟨c.face, hf⟩
      faceB_eq_of_ne_two := fun _ => rfl
      faceA_ne_faceB_of_two := fun h => (h2 h).elim
      port_in_faceA := hport_in
      port_in_faceB := hport_in
      chord_lab := fun a ha b hb hab => (hno2 a ha b hb hab).elim
      chord_t0 := fun a ha b hb hab => (hno2 a ha b hb hab).elim
      chord_sameFace_faceA := fun a ha b hb hab => (hno2 a ha b hb hab).elim
      chord_t2_faceB_of_two := fun h => (h2 h).elim
      chord_sameEdge_iff := fun a ha b hb hab => (hno2 a ha b hb hab).elim
      tri_boundary := fun h => (h3 h).elim
      tri_t2_ne := fun h => (h3 h).elim }
    faceA_val := by simp [h2, h3]
    chord_val := fun a ha b hb hab => (hno2 a ha b hb hab).elim
    chord_not_sameEdge_old := fun a ha b hb hab => (hno2 a ha b hb hab).elim
    untouched_sameFace := fun _ _ _ _ => Iff.rfl
    untouched_mem := fun _ _ _ z hz => ⟨z, rfl, hz⟩
    untouched_appears := fun _ _ _ _ h => h
    untouched_faceLength := fun _ _ _ => rfl
    ref_ne_untouched := fun _ _ hu => ⟨hu, hu⟩ }⟩

theorem diskRefineCell_spec {M : BaseMap} (hM : M.IsValid) {c : Cell}
    (hnd : c.ports.Nodup) (hlen : c.ports.length ≤ 3) (hf : c.face < M.F)
    (happ : M.AppearsAround ⟨c.face, hf⟩ c.ports)
    (hfl : (c.ports.length = 2 → M.faceLength ⟨c.face, hf⟩ = 2) ∧
           (c.ports.length = 3 → M.faceLength ⟨c.face, hf⟩ = 3)) :
    Nonempty (DiskCellStep M (diskRefineCell M c) c) := by
  by_cases h2 : c.ports.length = 2
  · exact diskRefineCell_spec_2 hM hnd hf happ h2 (hfl.1 h2)
  · by_cases h3 : c.ports.length = 3
    · exact diskRefineCell_spec_3 hM hnd hf happ h2 h3 (hfl.2 h3)
    · exact diskRefineCell_spec_le1 hM hlen hf happ h2 h3

end

end MinorDecomp
