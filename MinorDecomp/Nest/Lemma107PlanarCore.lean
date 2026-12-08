module

public import MinorDecomp.Nest.Lemma107Color
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Refined Planar Band Surface (`AA^R`) and Layer Separation (Lemma 10.7)

This file constructs the refined planar band surface (`AA^R`) for **Lemma 10.7**
(`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026), together with general topological helpers
shared with the crosscap (`AA`) and handle (`ABA^R B^R`) cases:

1. **General `SameFaceSide`, path-chaining, and `addFreeZeroPortFace` helpers:**
   * `sameFaceSide_along_disjoint_path`: any flag-path avoiding all vertices of `Γ` keeps its two
     endpoints on the same side of `Γ`.
   * `addFreeZeroPortFace`: inserts an untwisted loop at a face corner via `BaseMap.addLoop`,
     creating a fresh monogon face for 0-terminal isolated cells without disturbing any other face
     or any `AppearsAround` boundary order.
   * `doublePaste_sameFaceSide_color`: glues three face-invariant Boolean colorings across a
     two-stage `Map.pasteFace` (`paste (paste M₁ B) M₂`) whenever seam colors agree.
2. **`RefinedPlanarBand`:**
   Refines `rc.M_out` and `rectMapLift rc rect` via `exists_refine_ordinaryCells` before pasting
   with `planarBandSkeleton_full`, lifts all `CellRefinement`s into `M_ref`, and provides
   `planarBand_trace_and_color` to trace any two-piece cycle `(P_out, P_rect)` and produce its
   separating Boolean 2-coloring on `M_ref`.
-/

namespace MinorDecomp

/-! ## 1. General `SameFaceSide`, disjoint-path, `addFreeZeroPortFace`, and double-paste coloring -/

public section

/-- If every flag of `Γ` has both endpoint labels in `V_Γ` and a flag-path `Φ` (`0 < Φ.length`,
consecutive vertex links) has every vertex label outside `V_Γ`, then any flag at the start vertex
of `Φ` and any flag at the end vertex of `Φ` lie on the same side of `Γ`. -/
theorem sameFaceSide_along_disjoint_path {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} {V_Γ : Set ℕ}
    (hΓ_V : ∀ c ∈ Γ, (∃ v ∈ V_Γ, M.lab c = some v) ∧ (∃ v ∈ V_Γ, M.lab (M.t0 c) = some v))
    {Φ : List (Fin M.F)} (hΦ_ne : 0 < Φ.length)
    (hΦ_link : ∀ k : Fin Φ.length, ∀ hk : k.1 + 1 < Φ.length,
      M.SameVertex (M.t0 Φ[k]) (Φ[k.1 + 1]'hk))
    (hΦ_off_V : ∀ k : Fin Φ.length,
      (∃ v, v ∉ V_Γ ∧ M.lab Φ[k] = some v) ∧ (∃ v, v ∉ V_Γ ∧ M.lab (M.t0 Φ[k]) = some v))
    {z_start z_end : Fin M.F}
    (hs : M.SameVertex z_start (Φ[0]'hΦ_ne))
    (he : M.SameVertex z_end (M.t0 (Φ[Φ.length - 1]'(by omega)))) :
    M.SameFaceSide Γ z_start z_end := by
  have hnot_on_of_off : ∀ (w : Fin M.F) (v : ℕ), v ∉ V_Γ → M.lab w = some v → ¬ M.OnCycle Γ w := by
    intro w v hv hlw ⟨c, hc, hse⟩
    obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := hΓ_V c hc
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with rfl | rfl | rfl | rfl
    · exact hv (Option.some.inj (hlw.symm.trans hl1) ▸ hv1)
    · exact hv (Option.some.inj (hlw.symm.trans hl2) ▸ hv2)
    · exact hv (Option.some.inj (hlw.symm.trans ((hM.2.1 c).2.trans hl1)) ▸ hv1)
    · have ht02 : M.lab (M.t0 (M.t2 c)) = some v2 := by
        rw [hM.1.t0_t2, (hM.2.1 _).2]; exact hl2
      exact hv (Option.some.inj (hlw.symm.trans ht02) ▸ hv2)
  have hsv_sfs : ∀ (a b : Fin M.F) (v : ℕ), v ∉ V_Γ → M.lab a = some v → M.SameVertex a b →
      M.SameFaceSide Γ a b := by
    intro a b v hv hla hab
    have hgen : ∀ x y : Fin M.F, Relation.EqvGen M.vStep x y → M.lab x = some v →
        M.SameFaceSide Γ x y := by
      intro x y hxy
      induction hxy with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm x y h' ih =>
        intro hly
        have hlx : M.lab x = some v := (hM.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr h')).trans hly
        exact Relation.EqvGen.symm _ _ (ih hlx)
      | trans x y z h1 _ ih1 ih2 =>
        intro hlx
        have hly : M.lab y = some v := (hM.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr h1)).symm.trans hlx
        exact Relation.EqvGen.trans _ _ _ (ih1 hlx) (ih2 hly)
      | rel x y hxy =>
        intro hlx
        rcases hxy with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on_of_off x v hv hlx⟩)
    exact hgen a b (Map.sameVertex_iff_eqvGen.mp hab) hla
  have hwalk : ∀ k (hk : k < Φ.length), M.SameFaceSide Γ (Φ[0]'hΦ_ne) (M.t0 (Φ[k]'hk)) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      obtain ⟨v, hv, hlv⟩ := (hΦ_off_V ⟨k, by omega⟩).2
      have hlink := hsv_sfs _ _ v hv hlv (hΦ_link ⟨k, by omega⟩ hk)
      have hstep : M.SameFaceSide Γ (Φ[k + 1]'hk) (M.t0 (Φ[k + 1]'hk)) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      exact Relation.EqvGen.trans _ _ _ hprev (Relation.EqvGen.trans _ _ _ hlink hstep)
  obtain ⟨v0, hv0, hl0⟩ := (hΦ_off_V ⟨0, hΦ_ne⟩).1
  obtain ⟨vl, hvl, hll⟩ := (hΦ_off_V ⟨Φ.length - 1, by omega⟩).2
  have h1 : M.SameFaceSide Γ z_start (Φ[0]'hΦ_ne) :=
    Relation.EqvGen.symm _ _ (hsv_sfs _ _ v0 hv0 hl0 hs.symm)
  have h2 : M.SameFaceSide Γ (M.t0 (Φ[Φ.length - 1]'(by omega))) z_end :=
    hsv_sfs _ _ vl hvl hll he.symm
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ (hwalk (Φ.length - 1) (by omega)) h2)

/-- Add a fresh monogon face `f_free` inside `f_host` of a valid `NodeMap` `M` via `BaseMap.addLoop`,
preserving `IsValid`, `eulerChar`, `IsOrientable`, `IsNode`, `AppearsAround f_host ω`, and every
untouched face's `SameFace`, `SameVertex`, and `AppearsAround`. -/
theorem addFreeZeroPortFace {M : NodeMap} (hM : M.IsValid) {f_host : Fin M.F} {ω : List ℕ}
    (happ : M.AppearsAround f_host ω) :
    ∃ (M' : NodeMap) (emb : Fin M.F → Fin M'.F) (f_free : Fin M'.F),
      M'.IsValid ∧
      M'.eulerChar = M.eulerChar ∧
      (M'.IsOrientable ↔ M.IsOrientable) ∧
      (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      M'.AppearsAround (emb f_host) ω ∧
      (∀ u : Fin M.F, ¬ M'.SameFace f_free (emb u)) ∧
      (∀ u v : Fin M.F, M'.SameVertex (emb u) (emb v) ↔ M.SameVertex u v) ∧
      (∀ u : Fin M.F, ¬ M.SameFace f_host u →
        (∀ v : Fin M.F, M'.SameFace (emb u) (emb v) ↔ M.SameFace u v) ∧
        (∀ z : Fin M'.F, M'.SameFace (emb u) z → ∃ w : Fin M.F, z = emb w ∧ M.SameFace u w) ∧
        (∀ ps : List ℕ, M.AppearsAround u ps → M'.AppearsAround (emb u) ps)) := by
  obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := happ
  let BM : BaseMap := { toNodeMap := M, real := fun _ => false }
  have hBM : BM.IsValid := ⟨hM, fun _ => ⟨rfl, rfl⟩, fun _ h => by simp [BM] at h, fun _ _ h => by simp [BM] at h⟩
  let BM' := BM.addLoop r
  let M' : NodeMap := BM'.toNodeMap
  have hBM' : BM'.IsValid := BaseMap.addLoop_isValid hBM
  have hM' : M'.IsValid := hBM'.1
  have hchi : M'.eulerChar = M.eulerChar := Map.eulerChar_addLoop hM.1 r
  have hori : M'.IsOrientable ↔ M.IsOrientable := Map.isOrientable_addLoop_iff hM.1 r
  have hnode : ∀ v, M'.IsNode v ↔ M.IsNode v := fun v => BaseMap.addLoop_isNode_iff BM r v
  let emb : Fin M.F → Fin M'.F := M.toMap.oldFlag
  let f_free : Fin M'.F := M.toMap.newFlag2
  -- Helper `t1` values of `M' = (BM.addLoop r).toNodeMap`:
  have ht1_new2 : M'.t1 M.toMap.newFlag2 = M.toMap.newFlag3 := by
    change (M.toMap.addLoop r).t1 M.toMap.newFlag2 = M.toMap.newFlag3
    simp [Map.addLoop, Map.newFlag2, show ¬ M.F + 2 < M.F by omega]
  have ht1_new3 : M'.t1 M.toMap.newFlag3 = M.toMap.newFlag2 := by
    change (M.toMap.addLoop r).t1 M.toMap.newFlag3 = M.toMap.newFlag2
    simp [Map.addLoop, Map.newFlag3, show ¬ M.F + 3 < M.F by omega]
  have ht1_other : ∀ w : Fin M.F, w ≠ r → w ≠ M.t1 r → M'.t1 (emb w) = emb (M.t1 w) := fun w h1 h2 => by
    change (M.toMap.addLoop r).t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w)
    simp [Map.addLoop, Map.oldFlag, w.2, h1, h2]
  -- Show `f_free` (`newFlag2`) is a monogon `{newFlag2, newFlag3}` disjoint from all `oldFlag u`:
  have hf_free_only : ∀ z : Fin M'.F, M'.SameFace f_free z → z = M.toMap.newFlag2 ∨ z = M.toMap.newFlag3 := by
    let P : Fin M'.F → Prop := fun z => z = M.toMap.newFlag2 ∨ z = M.toMap.newFlag3
    have hinv : ∀ a b : Fin M'.F, M'.fStep a b → (P a ↔ P b) := by
      intro a b hab
      rcases hab with rfl | rfl
      · constructor
        · rintro (rfl | rfl)
          · right; exact M.toMap.extT0_new2
          · left; exact M.toMap.extT0_new3
        · rintro (h | h)
          · right; exact hM'.1.t0_injective (h.trans M.toMap.extT0_new3.symm)
          · left; exact hM'.1.t0_injective (h.trans M.toMap.extT0_new2.symm)
      · constructor
        · rintro (rfl | rfl)
          · right; exact ht1_new2
          · left; exact ht1_new3
        · rintro (h | h)
          · right; exact hM'.1.t1_injective (h.trans ht1_new3.symm)
          · left; exact hM'.1.t1_injective (h.trans ht1_new2.symm)
    have heqv : ∀ a b : Fin M'.F, Relation.EqvGen M'.fStep a b → (P a ↔ P b) := by
      intro a b h; induction h with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel _ _ h' => exact hinv _ _ h'
    intro z hz
    exact (heqv f_free z (Map.sameFace_iff_eqvGen.mp hz)).mp (Or.inl rfl)
  have hf_free_ne_old : ∀ u : Fin M.F, ¬ M'.SameFace f_free (emb u) := fun u hu => by
    rcases hf_free_only (emb u) hu with h | h
    · exact M.toMap.oldFlag_ne_newFlag2 u h
    · exact M.toMap.oldFlag_ne_newFlag3 u h
  -- `faceStep` iterates on `oldFlag r` agree verbatim for `k < M.faceLength r`, and `faceLength = L + 1`:
  let L := M.faceLength r
  have hL_pos : 0 < L := hM.1.faceLength_pos r
  have hstep_r : ∀ k, k < L - 1 → M'.faceStep (emb (M.faceStep^[k] r)) = emb (M.faceStep^[k + 1] r) := by
    intro k hk
    have hnot1 : M.t0 (M.faceStep^[k] r) ≠ r := fun h =>
      hM.1.not_sameFaceOrbit_t0 r ⟨k, hM.1.t0_injective (by rw [h, hM.1.t0_t0])⟩
    have hnot2 : M.t0 (M.faceStep^[k] r) ≠ M.t1 r := fun h => by
      have hfs : M.faceStep^[k + 1] r = r := by
        rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = r; rw [h, hM.1.t1_t1]
      have hle := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < k + 1) hfs
      change L ≤ k + 1 at hle; omega
    have ht0 : M'.t0 (emb (M.faceStep^[k] r)) = emb (M.t0 (M.faceStep^[k] r)) := M.toMap.extT0_old _
    change M'.t1 (M'.t0 (emb (M.faceStep^[k] r))) = emb (M.faceStep^[k + 1] r)
    rw [ht0, ht1_other _ hnot1 hnot2, Function.iterate_succ_apply']; rfl
  have hiter_r : ∀ k, k < L → M'.faceStep^[k] (emb r) = emb (M.faceStep^[k] r) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega), hstep_r k (by omega)]
  have hfl_r' : M'.faceLength (emb r) = L + 1 := Map.faceLength_addLoop hM.1 r
  have hsf_host_r : M'.SameFace (emb f_host) (emb r) :=
    (Map.sameFace_addLoop_old_iff hM.1 r).mpr hfr
  -- Helper for untouched faces `u` (`¬ M.SameFace f_host u`):
  have hunt_mem : ∀ u : Fin M.F, ¬ M.SameFace f_host u →
      ∀ z : Fin M'.F, M'.SameFace (emb u) z → ∃ w : Fin M.F, z = emb w ∧ M.SameFace u w := by
    intro u hu z hz
    have hur : ¬ M.SameFace r u := fun h => hu (hfr.trans h)
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨w, rfl, (Map.sameFace_addLoop_old_iff hM.1 r).mp hz⟩
    · exfalso
      have h0r : M'.SameFace (emb r) M.toMap.newFlag0 := by
        have ht : M'.t1 (emb r) = M.toMap.newFlag0 := by
          change (M.toMap.addLoop r).t1 (M.toMap.oldFlag r) = M.toMap.newFlag0
          simp [Map.addLoop, Map.oldFlag, r.2]
        exact ht ▸ M'.toMap.sameFace_t1 (emb r)
      exact hur ((Map.sameFace_addLoop_old_iff hM.1 r).mp (h0r.trans hz.symm))
    · exfalso
      have h1r : M'.SameFace (emb r) M.toMap.newFlag1 := by
        have ht0 : M'.t1 (emb r) = M.toMap.newFlag0 := by
          change (M.toMap.addLoop r).t1 (M.toMap.oldFlag r) = M.toMap.newFlag0
          simp [Map.addLoop, Map.oldFlag, r.2]
        have h01 : M'.SameFace M.toMap.newFlag0 M.toMap.newFlag1 :=
          M.toMap.extT0_new0 ▸ M'.toMap.sameFace_t0 M.toMap.newFlag0
        exact (ht0 ▸ M'.toMap.sameFace_t1 (emb r)).trans h01
      exact hur ((Map.sameFace_addLoop_old_iff hM.1 r).mp (h1r.trans hz.symm))
    · exact absurd hz.symm (hf_free_ne_old u)
    · exfalso
      have h23 : M'.SameFace f_free M.toMap.newFlag3 := M.toMap.extT0_new2 ▸ M'.toMap.sameFace_t0 f_free
      exact hf_free_ne_old u (h23.trans hz.symm)
  refine ⟨M', emb, f_free, hM', hchi, hori, hnode,
    ⟨emb r, hsf_host_r, pos, hsm, fun i => by rw [hfl_r']; exact Nat.lt_succ_of_lt (hlt i), fun i => by
      rw [hiter_r (pos i) (hlt i)]
      change (BM.addLoop r).lab (M.toMap.oldFlag (M.faceStep^[pos i] r)) = some ω[i]
      simp [BM, Map.oldFlag, (M.faceStep^[pos i] r).2, hlab i]⟩,
    hf_free_ne_old,
    fun u v => Map.sameVertex_addLoop_old_iff hM.1 r,
    fun u hu => ⟨fun v => Map.sameFace_addLoop_old_iff hM.1 r, hunt_mem u hu, fun ps happ =>
      BaseMap.addLoop_appearsAround_untouched (M := BM) (x := r) hM.1 (fun h => hu (hfr.trans h)) happ⟩⟩

/-- **Double-paste seam coloring (`paste (paste M₁ B) M₂`):**
Given two-stage face pasting `P₁ = paste(M₁, B)` (gluing `x₁ ~ b₁`) and `P = paste(P₁, M₂)`
(gluing `inR1 b₂ ~ x₂`), with face-invariant Boolean colorings `col₁, colB, col₂` that are
`t2`-invariant off `Γ₁, Γ₂` and the pasted faces and agree across every seam edge (`b₁` and `b₂`),
the combined coloring `colP` on `P` is invariant under `P.SameFaceSide (Γ₁_lifted ++ Γ₂_lifted)`. -/
theorem doublePaste_sameFaceSide_color
    {M₁ B M₂ : Map} (h1 : M₁.IsClosed) (hB : B.IsClosed) (h2 : M₂.IsClosed)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hSx₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁)
    (hSb₂ : B.IsSimpleFace b₂) (hSx₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hL₂ : (M₁.pasteFace B x₁ b₁ h1 hB hL₁ hSb₁).faceLength
      (Map.pasteInR M₁ B x₁ b₁ h1 hB hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hS₂' : (M₁.pasteFace B x₁ b₁ h1 hB hL₁ hSb₁).IsSimpleFace
      (Map.pasteInR M₁ B x₁ b₁ h1 hB hL₁ hSb₁ b₂ hb12))
    {Γ₁ : List (Fin M₁.F)} {Γ₂ : List (Fin M₂.F)}
    (hΓ₁_off : ∀ c ∈ Γ₁, ¬ M₁.SameFace x₁ c)
    (hΓ₂_off : ∀ c ∈ Γ₂, ¬ M₂.SameFace x₂ c)
    (col₁ : Fin M₁.F → Bool) (colB : Fin B.F → Bool) (col₂ : Fin M₂.F → Bool)
    (h1_t0 : ∀ z, col₁ (M₁.t0 z) = col₁ z) (h1_t1 : ∀ z, col₁ (M₁.t1 z) = col₁ z)
    (hB_t0 : ∀ z, colB (B.t0 z) = colB z) (hB_t1 : ∀ z, colB (B.t1 z) = colB z)
    (h2_t0 : ∀ z, col₂ (M₂.t0 z) = col₂ z) (h2_t1 : ∀ z, col₂ (M₂.t1 z) = col₂ z)
    (h1_t2 : ∀ z, ¬ M₁.SameFace x₁ z → ¬ M₁.SameFace x₁ (M₁.t2 z) → (∀ c ∈ Γ₁, ¬ M₁.SameEdge z c) → col₁ (M₁.t2 z) = col₁ z)
    (hB_t2 : ∀ z, ¬ B.SameFace b₁ z → ¬ B.SameFace b₂ z → ¬ B.SameFace b₁ (B.t2 z) → ¬ B.SameFace b₂ (B.t2 z) → colB (B.t2 z) = colB z)
    (h2_t2 : ∀ z, ¬ M₂.SameFace x₂ z → ¬ M₂.SameFace x₂ (M₂.t2 z) → (∀ c ∈ Γ₂, ¬ M₂.SameEdge z c) → col₂ (M₂.t2 z) = col₂ z)
    -- Seam agreement along `b₁` (indexed by `k : Fin (B.faceLength b₁)`):
    (hseam1 : ∀ k : Fin (M₁.faceLength x₁),
      let w₁ := M₁.t2 (M₁.faceStep^[k.1] x₁)
      let wB := B.t2 (B.faceStep^[k.1] b₁)
      (∀ (k' : Fin (M₂.faceLength x₂)), B.SameEdge wB (B.faceStep^[k'.1] b₂) →
        col₁ w₁ = col₂ (M₂.t2 (M₂.faceStep^[k'.1] x₂))) ∧
      (¬ B.SameFace b₂ wB → col₁ w₁ = colB wB))
    -- Seam agreement along `b₂` (when `B.t2` does not enter `b₁`):
    (hseam2 : ∀ k' : Fin (M₂.faceLength x₂),
      let w₂ := M₂.t2 (M₂.faceStep^[k'.1] x₂)
      let wB := B.t2 (B.faceStep^[k'.1] b₂)
      ¬ B.SameFace b₁ wB → col₂ w₂ = colB wB) :
    let P₁ := M₁.pasteFace B x₁ b₁ h1 hB hL₁ hSb₁
    let inL1 := Map.pasteInL M₁ B x₁ b₁ h1 hB hL₁ hSb₁
    let inR1 := Map.pasteInR M₁ B x₁ b₁ h1 hB hL₁ hSb₁
    let hP1 : P₁.IsClosed := Map.pasteFace_isClosed h1 hB hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let P := P₁.pasteFace M₂ b₂' x₂ hP1 h2 hL₂ hSx₂
    let inL2 := Map.pasteInL P₁ M₂ b₂' x₂ hP1 h2 hL₂ hSx₂
    let inR2 := Map.pasteInR P₁ M₂ b₂' x₂ hP1 h2 hL₂ hSx₂
    let Γ_P : List (Fin P.F) :=
      Γ₁.attach.map (fun ⟨c, hc⟩ =>
        inL2 (inL1 c (hΓ₁_off c hc))
          (fun h => (pasteFace_sameFace_characterization h1 hB hL₁ hSb₁).2.2 c (hΓ₁_off c hc) b₂ hb12 h.symm)) ++
      Γ₂.attach.map (fun ⟨c, hc⟩ => inR2 c (hΓ₂_off c hc))
    ∃ colP : Fin P.F → Bool,
      (∀ z (hz : ¬ M₁.SameFace x₁ z),
        colP (inL2 (inL1 z hz)
          (fun h => (pasteFace_sameFace_characterization h1 hB hL₁ hSb₁).2.2 z hz b₂ hb12 h.symm)) = col₁ z) ∧
      (∀ z (hz1 : ¬ B.SameFace b₁ z) (hz2 : ¬ P₁.SameFace b₂' (inR1 z hz1)),
        colP (inL2 (inR1 z hz1) hz2) = colB z) ∧
      (∀ z (hz : ¬ M₂.SameFace x₂ z), colP (inR2 z hz) = col₂ z) ∧
      (∀ a b : Fin P.F, P.SameFaceSide Γ_P a b → colP a = colP b) := by
  classical
  intro P₁ inL1 inR1 hP1 b₂' P inL2 inR2 Γ_P
  obtain ⟨hSF1L, hSF1R, hSF1LR⟩ := pasteFace_sameFace_characterization h1 hB hL₁ hSb₁
  have hP2 : P.IsClosed := Map.pasteFace_isClosed hP1 h2 hL₂ hSx₂
  -- Helper: `P₁.faceStep^[k] b₂' = inR1 (B.faceStep^[k] b₂) _` and `B.faceLength b₂ = M₂.faceLength x₂`:
  have hstepR1 : ∀ (z : Fin B.F) (hz : ¬ B.SameFace b₁ z),
      P₁.faceStep (inR1 z hz) = inR1 (B.faceStep z) (fun h => hz (h.trans (B.sameFace_faceStep z).symm)) := fun z hz => by
    unfold Map.faceStep; rw [Map.pasteFace_t0_R, Map.pasteFace_t1_R]
  have hiterR1 : ∀ (n : ℕ),
      P₁.faceStep^[n] b₂' = inR1 (B.faceStep^[n] b₂) (fun h => hb12 (h.trans (B.sameFace_faceStep_iterate b₂ n).symm)) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstepR1]
      dsimp only [inR1]; rw [Map.pasteInR_eq, Map.pasteInR_eq]
      congr 1; exact congrArg Sum.inr (Subtype.ext (Function.iterate_succ_apply' B.faceStep n b₂).symm)
  have hLb2 : B.faceLength b₂ = M₂.faceLength x₂ := by
    have hfl : P₁.faceLength b₂' = B.faceLength b₂ := by
      unfold Map.faceLength; rw [Function.minimalPeriod_eq_minimalPeriod_iff]
      intro n; change P₁.faceStep^[n] b₂' = b₂' ↔ B.faceStep^[n] b₂ = b₂
      rw [hiterR1 n]; dsimp only [inR1, b₂']; rw [Map.pasteInR_eq, Map.pasteInR_eq]
      exact ⟨fun h => congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁ B x₁ b₁).symm.injective h)),
        fun h => congrArg _ (congrArg Sum.inr (Subtype.ext h))⟩
    exact hfl.symm.trans hL₂
  -- Define `colP` on the three pieces of `P`:
  let colP : Fin P.F → Bool := fun z =>
    match Map.pasteEquiv P₁ M₂ b₂' x₂ z with
    | Sum.inr p2 => col₂ p2.1
    | Sum.inl p1 =>
      match Map.pasteEquiv M₁ B x₁ b₁ p1.1 with
      | Sum.inl q1 => col₁ q1.1
      | Sum.inr qB => colB qB.1
  have hcolP_L1 : ∀ z (hz : ¬ M₁.SameFace x₁ z),
      colP (inL2 (inL1 z hz) (fun h => hSF1LR z hz b₂ hb12 h.symm)) = col₁ z := fun z hz => by
    dsimp only [colP, inL2, inL1]
    rw [Map.pasteInL_eq, Equiv.apply_symm_apply]
    dsimp only
    rw [Map.pasteInL_eq, Equiv.apply_symm_apply]
  have hcolP_R1 : ∀ z (hz1 : ¬ B.SameFace b₁ z) (hz2 : ¬ P₁.SameFace b₂' (inR1 z hz1)),
      colP (inL2 (inR1 z hz1) hz2) = colB z := fun z hz1 hz2 => by
    dsimp only [colP, inL2, inR1]
    rw [Map.pasteInL_eq, Equiv.apply_symm_apply]
    dsimp only
    rw [Map.pasteInR_eq, Equiv.apply_symm_apply]
  have hcolP_R2 : ∀ z (hz : ¬ M₂.SameFace x₂ z), colP (inR2 z hz) = col₂ z := fun z hz => by
    dsimp only [colP, inR2]
    rw [Map.pasteInR_eq, Equiv.apply_symm_apply]
  -- `colP` is `t0`- and `t1`-invariant everywhere on `P`:
  have hcolP_t0 : ∀ z : Fin P.F, colP (P.t0 z) = colP z := by
    intro z
    rcases he2 : Map.pasteEquiv P₁ M₂ b₂' x₂ z with p1 | p2
    · have hz : z = inL2 p1.1 p1.2 := by dsimp only [inL2]; rw [Map.pasteInL_eq, ← he2, Equiv.symm_apply_apply]
      rw [hz, Map.pasteFace_t0_L]
      rcases he1 : Map.pasteEquiv M₁ B x₁ b₁ p1.1 with q1 | qB
      · have hp1 : p1.1 = inL1 q1.1 q1.2 := by dsimp only [inL1]; rw [Map.pasteInL_eq, ← he1, Equiv.symm_apply_apply]
        have hp1t : P₁.t0 p1.1 = inL1 (M₁.t0 q1.1) (fun h => q1.2 (h.trans (M₁.sameFace_t0 q1.1).symm)) := by
          rw [hp1, Map.pasteFace_t0_L]
        dsimp only [colP, inL2]
        rw [Map.pasteInL_eq, Map.pasteInL_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only
        rw [hp1t, hp1]
        dsimp only [inL1]
        rw [Map.pasteInL_eq, Map.pasteInL_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h1_t0 q1.1
      · have hp1 : p1.1 = inR1 qB.1 qB.2 := by dsimp only [inR1]; rw [Map.pasteInR_eq, ← he1, Equiv.symm_apply_apply]
        have hp1t : P₁.t0 p1.1 = inR1 (B.t0 qB.1) (fun h => qB.2 (h.trans (B.sameFace_t0 qB.1).symm)) := by
          rw [hp1, Map.pasteFace_t0_R]
        dsimp only [colP, inL2]
        rw [Map.pasteInL_eq, Map.pasteInL_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only
        rw [hp1t, hp1]
        dsimp only [inR1]
        rw [Map.pasteInR_eq, Map.pasteInR_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hB_t0 qB.1
    · have hz : z = inR2 p2.1 p2.2 := by dsimp only [inR2]; rw [Map.pasteInR_eq, ← he2, Equiv.symm_apply_apply]
      rw [hz, Map.pasteFace_t0_R, hcolP_R2, hcolP_R2, h2_t0]
  have hcolP_t1 : ∀ z : Fin P.F, colP (P.t1 z) = colP z := by
    intro z
    rcases he2 : Map.pasteEquiv P₁ M₂ b₂' x₂ z with p1 | p2
    · have hz : z = inL2 p1.1 p1.2 := by dsimp only [inL2]; rw [Map.pasteInL_eq, ← he2, Equiv.symm_apply_apply]
      rw [hz, Map.pasteFace_t1_L]
      rcases he1 : Map.pasteEquiv M₁ B x₁ b₁ p1.1 with q1 | qB
      · have hp1 : p1.1 = inL1 q1.1 q1.2 := by dsimp only [inL1]; rw [Map.pasteInL_eq, ← he1, Equiv.symm_apply_apply]
        have hp1t : P₁.t1 p1.1 = inL1 (M₁.t1 q1.1) (fun h => q1.2 (h.trans (M₁.sameFace_t1 q1.1).symm)) := by
          rw [hp1, Map.pasteFace_t1_L]
        dsimp only [colP, inL2]
        rw [Map.pasteInL_eq, Map.pasteInL_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only
        rw [hp1t, hp1]
        dsimp only [inL1]
        rw [Map.pasteInL_eq, Map.pasteInL_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h1_t1 q1.1
      · have hp1 : p1.1 = inR1 qB.1 qB.2 := by dsimp only [inR1]; rw [Map.pasteInR_eq, ← he1, Equiv.symm_apply_apply]
        have hp1t : P₁.t1 p1.1 = inR1 (B.t1 qB.1) (fun h => qB.2 (h.trans (B.sameFace_t1 qB.1).symm)) := by
          rw [hp1, Map.pasteFace_t1_R]
        dsimp only [colP, inL2]
        rw [Map.pasteInL_eq, Map.pasteInL_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only
        rw [hp1t, hp1]
        dsimp only [inR1]
        rw [Map.pasteInR_eq, Map.pasteInR_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hB_t1 qB.1
    · have hz : z = inR2 p2.1 p2.2 := by dsimp only [inR2]; rw [Map.pasteInR_eq, ← he2, Equiv.symm_apply_apply]
      rw [hz, Map.pasteFace_t1_R, hcolP_R2, hcolP_R2, h2_t1]
  -- Helper: given `w` in `b₂` of `B`, its `faceBij` image in `M₂` is `M₂.faceStep^[k'] x₂` (or `t0` of it)!
  have hbij2_eq : ∀ (w : Fin B.F) (hw1 : ¬ B.SameFace b₁ w) (hw2 : B.SameFace b₂ w),
      ∃ k' : Fin (M₂.faceLength x₂),
        B.SameEdge w (B.faceStep^[k'.1] b₂) ∧
        col₂ (M₂.t2 (Map.faceBij hP1 h2 b₂' x₂ hL₂ ⟨inR1 w hw1, (hSF1R b₂ hb12 w hw1).mpr hw2⟩).1) =
          col₂ (M₂.t2 (M₂.faceStep^[k'.1] x₂)) := by
    intro w hw1 hw2
    let p : { z : Fin P₁.F // P₁.SameFace b₂' z } := ⟨inR1 w hw1, (hSF1R b₂ hb12 w hw1).mpr hw2⟩
    obtain ⟨⟨i, b⟩, hib⟩ := (Map.faceFlagsEquiv hP1 b₂').surjective p
    have hbij : (Map.faceBij hP1 h2 b₂' x₂ hL₂ p).1 =
        (Map.faceFlagsEquiv h2 x₂ (finCongr hL₂ i, b)).1 := by
      rw [← hib, Map.faceBij_apply_equiv]
    let k' : Fin (M₂.faceLength x₂) := finCongr hL₂ i
    have hpi : p.1 = (Map.faceFlagsEquiv hP1 b₂' (i, b)).1 := congrArg Subtype.val hib.symm
    refine ⟨k', ?_, ?_⟩
    · cases b
      · rw [Map.faceFlagsEquiv_apply_false, hiterR1 i.1] at hpi
        have hw_eq : w = B.faceStep^[i.1] b₂ := by
          dsimp only [p, inR1] at hpi; rw [Map.pasteInR_eq, Map.pasteInR_eq] at hpi
          exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁ B x₁ b₁).symm.injective hpi))
        rw [hw_eq]; exact B.sameEdge_refl _
      · rw [Map.faceFlagsEquiv_apply_true, hiterR1 i.1, Map.pasteFace_t0_R] at hpi
        have hw_eq : w = B.t0 (B.faceStep^[i.1] b₂) := by
          dsimp only [p, inR1] at hpi; rw [Map.pasteInR_eq, Map.pasteInR_eq] at hpi
          exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁ B x₁ b₁).symm.injective hpi))
        rw [hw_eq]; exact (B.sameEdge_t0 _).symm
    · rw [hbij]
      cases b
      · rw [Map.faceFlagsEquiv_apply_false]
      · rw [Map.faceFlagsEquiv_apply_true, ← h2.t0_t2, h2_t0]
  -- Helper: from `B.SameEdge (B.t2 qB) (B.faceStep^[k'] b₂)` with `B.SameFace b₂ (B.t2 qB)`, get color & `¬ b₁`:
  have hse_b2_aux : ∀ (qB : Fin B.F) (hqB1 : ¬ B.SameFace b₁ qB) (hqB2_t2 : B.SameFace b₂ (B.t2 qB))
      (k' : Fin (M₂.faceLength x₂)), B.SameEdge (B.t2 qB) (B.faceStep^[k'.1] b₂) →
      colB qB = colB (B.t2 (B.faceStep^[k'.1] b₂)) ∧ ¬ B.SameFace b₁ (B.t2 (B.faceStep^[k'.1] b₂)) := by
    intro qB hqB1 hqB2_t2 k' hse'
    have hfl_b2 : B.SameFace b₂ (B.faceStep^[k'.1] b₂) := B.sameFace_faceStep_iterate b₂ k'.1
    rcases (B.sameEdge_iff hB).mp hse' with h | h | h | h
    · have hq : qB = B.t2 (B.faceStep^[k'.1] b₂) := by rw [h, hB.t2_t2]
      exact ⟨congrArg colB hq, hq ▸ hqB1⟩
    · have hq : qB = B.t0 (B.t2 (B.faceStep^[k'.1] b₂)) := by rw [hB.t0_t2, h, hB.t0_t0, hB.t2_t2]
      exact ⟨by rw [hq, hB_t0], fun hsf => hqB1 (hq ▸ hsf.trans (B.sameFace_t0 _))⟩
    · exfalso
      have hsf : B.SameFace b₂ (B.t2 (B.faceStep^[k'.1] b₂)) := by rw [h, hB.t2_t2]; exact hqB2_t2
      exact hSb₂.1 _ hfl_b2 hsf
    · exfalso
      have hsf : B.SameFace b₂ (B.t2 (B.faceStep^[k'.1] b₂)) := by
        have h1 : B.t2 (B.faceStep^[k'.1] b₂) = B.t0 (B.t2 qB) := by rw [h, hB.t0_t2, hB.t2_t2]
        rw [h1]; exact hqB2_t2.trans (B.sameFace_t0 _)
      exact hSb₂.1 _ hfl_b2 hsf
  -- Helper: `colP` is `t2`-invariant at every `z` off `Γ_P`!
  have hcolP_t2_L1 : ∀ (q1 : Fin M₁.F) (hq1 : ¬ M₁.SameFace x₁ q1),
      let z := inL2 (inL1 q1 hq1) (fun h => hSF1LR q1 hq1 b₂ hb12 h.symm)
      ¬ P.OnCycle Γ_P z → colP (P.t2 z) = colP z := by
    intro q1 hq1 z hnot
    by_cases h1in : M₁.SameFace x₁ (M₁.t2 q1)
    · -- `q1` sits on the `x₁ ~ b₁` seam!
      obtain ⟨⟨k, b⟩, hkb⟩ := (Map.faceFlagsEquiv h1 x₁).surjective ⟨M₁.t2 q1, h1in⟩
      have hq1_col : col₁ q1 = col₁ (M₁.t2 (M₁.faceStep^[k.1] x₁)) := by
        have h1eq : M₁.t2 q1 = (Map.faceFlagsEquiv h1 x₁ (k, b)).1 := congrArg Subtype.val hkb.symm
        have hq : q1 = M₁.t2 (Map.faceFlagsEquiv h1 x₁ (k, b)).1 := by rw [← h1eq, h1.t2_t2]
        rw [hq]
        cases b
        · rw [Map.faceFlagsEquiv_apply_false]
        · rw [Map.faceFlagsEquiv_apply_true, ← h1.t0_t2, h1_t0]
      let uB : { w : Fin B.F // B.SameFace b₁ w } := Map.faceBij h1 hB x₁ b₁ hL₁ ⟨M₁.t2 q1, h1in⟩
      have huB_eq : uB.1 = (Map.faceFlagsEquiv hB b₁ (finCongr hL₁ k, b)).1 := by
        dsimp only [uB]; rw [← hkb, Map.faceBij_apply_equiv]
      have hP1t2 : P₁.t2 (inL1 q1 hq1) = inR1 (B.t2 uB.1) (hSb₁.1 uB.1 uB.2) :=
        Map.pasteFace_t2_L_in h1 hB hL₁ hSb₁ q1 hq1 h1in
      have hcolB_u : colB (B.t2 uB.1) = colB (B.t2 (B.faceStep^[k.1] b₁)) := by
        rw [huB_eq]; cases b
        · rw [Map.faceFlagsEquiv_apply_false]; rfl
        · rw [Map.faceFlagsEquiv_apply_true, ← hB.t0_t2, hB_t0]; rfl
      have hsf_b2_iff : B.SameFace b₂ (B.t2 uB.1) ↔ B.SameFace b₂ (B.t2 (B.faceStep^[k.1] b₁)) := by
        rw [huB_eq]; cases b
        · rw [Map.faceFlagsEquiv_apply_false]; rfl
        · rw [Map.faceFlagsEquiv_apply_true, ← hB.t0_t2]
          exact ⟨fun h => h.trans (B.sameFace_t0 _).symm, fun h => h.trans (B.sameFace_t0 _)⟩
      have hse_b2_iff : ∀ k' : Fin (M₂.faceLength x₂),
          B.SameEdge (B.t2 uB.1) (B.faceStep^[k'.1] b₂) ↔
          B.SameEdge (B.t2 (B.faceStep^[k.1] b₁)) (B.faceStep^[k'.1] b₂) := fun k' => by
        rw [huB_eq]; cases b
        · rw [Map.faceFlagsEquiv_apply_false]; rfl
        · rw [Map.faceFlagsEquiv_apply_true, ← hB.t0_t2]
          exact ⟨fun h => (B.sameEdge_t0 _).trans h, fun h => (B.sameEdge_t0 _).symm.trans h⟩
      by_cases h2in : B.SameFace b₂ (B.t2 uB.1)
      · have hP1_b2 : P₁.SameFace b₂' (P₁.t2 (inL1 q1 hq1)) := by
          rw [hP1t2]; exact (hSF1R b₂ hb12 _ _).mpr h2in
        have hPt2 : P.t2 z = inR2 (M₂.t2 (Map.faceBij hP1 h2 b₂' x₂ hL₂ ⟨P₁.t2 (inL1 q1 hq1), hP1_b2⟩).1)
            (hSx₂.1 _ (Map.faceBij hP1 h2 b₂' x₂ hL₂ ⟨P₁.t2 (inL1 q1 hq1), hP1_b2⟩).2) :=
          Map.pasteFace_t2_L_in hP1 h2 hL₂ hSx₂ (inL1 q1 hq1) _ hP1_b2
        rw [hPt2, hcolP_R2, hcolP_L1, hq1_col]
        obtain ⟨k', hse', hcol2'⟩ := hbij2_eq (B.t2 uB.1) (hSb₁.1 uB.1 uB.2) h2in
        have hsub_eq : (⟨P₁.t2 (inL1 q1 hq1), hP1_b2⟩ : { w : Fin P₁.F // P₁.SameFace b₂' w }) =
            ⟨inR1 (B.t2 uB.1) (hSb₁.1 uB.1 uB.2), (hSF1R b₂ hb12 _ _).mpr h2in⟩ := Subtype.ext hP1t2
        rw [hsub_eq, hcol2']
        exact ((hseam1 k).1 k' ((hse_b2_iff k').mp hse')).symm
      · have hP1_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 (inL1 q1 hq1)) := fun h =>
          h2in ((hSF1R b₂ hb12 _ _).mp (hP1t2 ▸ h))
        have hPt2_raw : P.t2 z = inL2 (P₁.t2 (inL1 q1 hq1)) hP1_nb2 :=
          Map.pasteFace_t2_L_out hP1 h2 hL₂ hSx₂ (inL1 q1 hq1) _ hP1_nb2
        have hPt2 : P.t2 z = inL2 (inR1 (B.t2 uB.1) (hSb₁.1 uB.1 uB.2)) (hP1t2 ▸ hP1_nb2) := by
          rw [hPt2_raw]; dsimp only [inL2]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
          congr 1; exact congrArg Sum.inl (Subtype.ext hP1t2)
        rw [hPt2, hcolP_R1, hcolP_L1, hq1_col, hcolB_u]
        exact ((hseam1 k).2 (fun h => h2in (hsf_b2_iff.mpr h))).symm
    · have hP1t2 : P₁.t2 (inL1 q1 hq1) = inL1 (M₁.t2 q1) h1in :=
        Map.pasteFace_t2_L_out h1 hB hL₁ hSb₁ q1 hq1 h1in
      have hP1_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 (inL1 q1 hq1)) := by
        rw [hP1t2]; exact fun h => hSF1LR (M₁.t2 q1) h1in b₂ hb12 h.symm
      have hPt2_raw : P.t2 z = inL2 (P₁.t2 (inL1 q1 hq1)) hP1_nb2 :=
        Map.pasteFace_t2_L_out hP1 h2 hL₂ hSx₂ (inL1 q1 hq1) _ hP1_nb2
      have hPt2 : P.t2 z = inL2 (inL1 (M₁.t2 q1) h1in) (fun h => hSF1LR _ h1in b₂ hb12 h.symm) := by
        rw [hPt2_raw]; dsimp only [inL2]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
        congr 1; exact congrArg Sum.inl (Subtype.ext hP1t2)
      rw [hPt2, hcolP_L1, hcolP_L1]
      refine h1_t2 q1 hq1 h1in fun c hc hse => hnot ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩), ?_⟩
      exact ((pasteFace_sameEdge_L hP1 h2 hL₂ hSx₂ _ hP1_nb2 _).mpr
        ((pasteFace_sameEdge_L h1 hB hL₁ hSb₁ hq1 h1in (hΓ₁_off c hc)).mpr hse)).symm
  have hcolP_t2 : ∀ z : Fin P.F, ¬ P.OnCycle Γ_P z → colP (P.t2 z) = colP z := by
    intro z hnot
    rcases he2 : Map.pasteEquiv P₁ M₂ b₂' x₂ z with p1 | p2
    · have hz : z = inL2 p1.1 p1.2 := by dsimp only [inL2]; rw [Map.pasteInL_eq, ← he2, Equiv.symm_apply_apply]
      rcases he1 : Map.pasteEquiv M₁ B x₁ b₁ p1.1 with q1 | qB
      · have hp1 : p1.1 = inL1 q1.1 q1.2 := by dsimp only [inL1]; rw [Map.pasteInL_eq, ← he1, Equiv.symm_apply_apply]
        have hz' : z = inL2 (inL1 q1.1 q1.2) (fun h => hSF1LR q1.1 q1.2 b₂ hb12 h.symm) := by
          rw [hz]; dsimp only [inL2]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
          congr 1; exact congrArg Sum.inl (Subtype.ext hp1)
        rw [hz'] at hnot ⊢
        exact hcolP_t2_L1 q1.1 q1.2 hnot
      · -- `z` is in `B \ (b₁ ∪ b₂)`:
        have hp1 : p1.1 = inR1 qB.1 qB.2 := by dsimp only [inR1]; rw [Map.pasteInR_eq, ← he1, Equiv.symm_apply_apply]
        have hqB2 : ¬ B.SameFace b₂ qB.1 := fun h => p1.2 (hp1 ▸ (hSF1R b₂ hb12 qB.1 qB.2).mpr h)
        have hz_eq : z = inL2 (inR1 qB.1 qB.2) (hp1 ▸ p1.2) := by
          rw [hz]; dsimp only [inL2]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
          congr 1; exact congrArg Sum.inl (Subtype.ext hp1)
        by_cases h1in : B.SameFace b₁ (B.t2 qB.1)
        · -- `P.t2 z` enters `M₁ \ x₁`! Reduce by involution `hP2.t2_t2` to `hcolP_t2_L1`!
          let v1 := (Map.faceBij h1 hB x₁ b₁ hL₁).symm ⟨B.t2 qB.1, h1in⟩
          have hv1_not : ¬ M₁.SameFace x₁ (M₁.t2 v1.1) := hSx₁.1 v1.1 v1.2
          have hP1t2 : P₁.t2 p1.1 = inL1 (M₁.t2 v1.1) hv1_not := by
            rw [hp1]; exact Map.pasteFace_t2_R_toL h1 hB hL₁ hSb₁ qB.1 qB.2 h1in hv1_not
          have hP1_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 p1.1) := by
            rw [hP1t2]; exact fun h => hSF1LR _ hv1_not b₂ hb12 h.symm
          have hPt2_raw : P.t2 z = inL2 (P₁.t2 p1.1) hP1_nb2 := by
            rw [hz]; exact Map.pasteFace_t2_L_out hP1 h2 hL₂ hSx₂ p1.1 p1.2 hP1_nb2
          have hPt2 : P.t2 z = inL2 (inL1 (M₁.t2 v1.1) hv1_not) (fun h => hSF1LR _ hv1_not b₂ hb12 h.symm) := by
            rw [hPt2_raw]; dsimp only [inL2]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
            congr 1; exact congrArg Sum.inl (Subtype.ext hP1t2)
          have hnot' : ¬ P.OnCycle Γ_P (P.t2 z) := fun ⟨c, hc, hse⟩ => hnot ⟨c, hc, hse.trans (P.sameEdge_t2 z).symm⟩
          have hrev := hcolP_t2_L1 (M₁.t2 v1.1) hv1_not (hPt2 ▸ hnot')
          rw [← hPt2, hP2.t2_t2] at hrev
          exact hrev.symm
        · -- `B.t2 qB.1` is NOT in `b₁`:
          have hP1t2 : P₁.t2 p1.1 = inR1 (B.t2 qB.1) h1in := by
            rw [hp1]; exact Map.pasteFace_t2_R_out h1 hB hL₁ hSb₁ qB.1 qB.2 h1in
          by_cases h2in : B.SameFace b₂ (B.t2 qB.1)
          · have hP1_b2 : P₁.SameFace b₂' (P₁.t2 p1.1) := by
              rw [hP1t2]; exact (hSF1R b₂ hb12 _ _).mpr h2in
            have hPt2 : P.t2 z = inR2 (M₂.t2 (Map.faceBij hP1 h2 b₂' x₂ hL₂ ⟨P₁.t2 p1.1, hP1_b2⟩).1)
                (hSx₂.1 _ (Map.faceBij hP1 h2 b₂' x₂ hL₂ ⟨P₁.t2 p1.1, hP1_b2⟩).2) := by
              rw [hz]; exact Map.pasteFace_t2_L_in hP1 h2 hL₂ hSx₂ p1.1 p1.2 hP1_b2
            rw [hPt2, hcolP_R2, hz_eq, hcolP_R1]
            obtain ⟨k', hse', hcol2'⟩ := hbij2_eq (B.t2 qB.1) h1in h2in
            have hsub_eq : (⟨P₁.t2 p1.1, hP1_b2⟩ : { w : Fin P₁.F // P₁.SameFace b₂' w }) =
                ⟨inR1 (B.t2 qB.1) h1in, (hSF1R b₂ hb12 _ _).mpr h2in⟩ := Subtype.ext hP1t2
            rw [hsub_eq, hcol2']
            obtain ⟨hqB_col, hnb1⟩ := hse_b2_aux qB.1 qB.2 h2in k' hse'
            rw [hqB_col]; exact hseam2 k' hnb1
          · have hP1_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 p1.1) := fun h =>
              h2in ((hSF1R b₂ hb12 _ _).mp (hP1t2 ▸ h))
            have hPt2_raw : P.t2 z = inL2 (P₁.t2 p1.1) hP1_nb2 := by
              rw [hz]; exact Map.pasteFace_t2_L_out hP1 h2 hL₂ hSx₂ p1.1 p1.2 hP1_nb2
            have hPt2 : P.t2 z = inL2 (inR1 (B.t2 qB.1) h1in) (hP1t2 ▸ hP1_nb2) := by
              rw [hPt2_raw]; dsimp only [inL2]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
              congr 1; exact congrArg Sum.inl (Subtype.ext hP1t2)
            rw [hPt2, hcolP_R1, hz_eq, hcolP_R1]
            exact hB_t2 qB.1 qB.2 hqB2 h1in h2in
    · -- `z = inR2 p2.1 p2.2` (`p2.1 ∈ M₂ \ x₂`):
      have hz : z = inR2 p2.1 p2.2 := by dsimp only [inR2]; rw [Map.pasteInR_eq, ← he2, Equiv.symm_apply_apply]
      by_cases h2in : M₂.SameFace x₂ (M₂.t2 p2.1)
      · let u1 := (Map.faceBij hP1 h2 b₂' x₂ hL₂).symm ⟨M₂.t2 p2.1, h2in⟩
        have hP2_not_b2 : ¬ P₁.SameFace b₂' (P₁.t2 u1.1) := hS₂'.1 u1.1 u1.2
        have hPt2 : P.t2 z = inL2 (P₁.t2 u1.1) hP2_not_b2 := by
          rw [hz]; exact Map.pasteFace_t2_R_toL hP1 h2 hL₂ hSx₂ p2.1 p2.2 h2in hP2_not_b2
        have hnot' : ¬ P.OnCycle Γ_P (P.t2 z) := fun ⟨c, hc, hse⟩ => hnot ⟨c, hc, hse.trans (P.sameEdge_t2 z).symm⟩
        let p1' : { w : Fin P₁.F // ¬ P₁.SameFace b₂' w } := ⟨P₁.t2 u1.1, hP2_not_b2⟩
        rcases he1 : Map.pasteEquiv M₁ B x₁ b₁ p1'.1 with q1 | qB
        · have hp1' : p1'.1 = inL1 q1.1 q1.2 := by dsimp only [inL1]; rw [Map.pasteInL_eq, ← he1, Equiv.symm_apply_apply]
          have hPt2' : P.t2 z = inL2 (inL1 q1.1 q1.2) (fun h => hSF1LR q1.1 q1.2 b₂ hb12 h.symm) := by
            rw [hPt2]; dsimp only [inL2]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
            congr 1; exact congrArg Sum.inl (Subtype.ext hp1')
          have hrev := hcolP_t2_L1 q1.1 q1.2 (hPt2' ▸ hnot')
          rw [← hPt2', hP2.t2_t2] at hrev; exact hrev.symm
        · have hp1' : p1'.1 = inR1 qB.1 qB.2 := by dsimp only [inR1]; rw [Map.pasteInR_eq, ← he1, Equiv.symm_apply_apply]
          have hqB_eq : P.t2 z = inL2 (inR1 qB.1 qB.2) (hp1' ▸ p1'.2) := by
            rw [hPt2]; dsimp only [inL2]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
            congr 1; exact congrArg Sum.inl (Subtype.ext hp1')
          have hP1t2_qB : P₁.t2 (inR1 qB.1 qB.2) = u1.1 := by
            rw [← hp1']; exact hP1.t2_t2 u1.1
          have hqB_nb1 : ¬ B.SameFace b₁ (B.t2 qB.1) := fun h1in => by
            let v1 := (Map.faceBij h1 hB x₁ b₁ hL₁).symm ⟨B.t2 qB.1, h1in⟩
            have hL := Map.pasteFace_t2_R_toL h1 hB hL₁ hSb₁ qB.1 qB.2 h1in (hSx₁.1 v1.1 v1.2)
            exact hSF1LR _ (hSx₁.1 v1.1 v1.2) b₂ hb12 ((hL.symm.trans hP1t2_qB) ▸ u1.2).symm
          have hu1_eq : u1.1 = inR1 (B.t2 qB.1) hqB_nb1 := by
            rw [← hP1t2_qB]; exact Map.pasteFace_t2_R_out h1 hB hL₁ hSb₁ qB.1 qB.2 hqB_nb1
          have hu1_sf : P₁.SameFace b₂' (inR1 (B.t2 qB.1) hqB_nb1) := hu1_eq ▸ u1.2
          have hqB_b2 : B.SameFace b₂ (B.t2 qB.1) := (hSF1R b₂ hb12 _ hqB_nb1).mp hu1_sf
          obtain ⟨k', hse', hcol2'⟩ := hbij2_eq (B.t2 qB.1) hqB_nb1 hqB_b2
          have hbij_u1 : Map.faceBij hP1 h2 b₂' x₂ hL₂ ⟨inR1 (B.t2 qB.1) hqB_nb1, (hSF1R b₂ hb12 _ _).mpr hqB_b2⟩ =
              ⟨M₂.t2 p2.1, h2in⟩ := by
            have hsub : (⟨inR1 (B.t2 qB.1) hqB_nb1, (hSF1R b₂ hb12 _ _).mpr hqB_b2⟩ : { w : Fin P₁.F // P₁.SameFace b₂' w }) = u1 :=
              Subtype.ext hu1_eq.symm
            rw [hsub, Equiv.apply_symm_apply]
          rw [hbij_u1, h2.t2_t2] at hcol2'
          rw [hqB_eq, hcolP_R1, hz, hcolP_R2, hcol2']
          obtain ⟨hqB_col, hnb1⟩ := hse_b2_aux qB.1 qB.2 hqB_b2 k' hse'
          rw [hqB_col]; exact (hseam2 k' hnb1).symm
      · have hPt2 : P.t2 z = inR2 (M₂.t2 p2.1) h2in := by
          rw [hz]; exact Map.pasteFace_t2_R_out hP1 h2 hL₂ hSx₂ p2.1 p2.2 h2in
        rw [hPt2, hcolP_R2, hz, hcolP_R2]
        refine h2_t2 p2.1 p2.2 h2in fun c hc hse => hnot ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩), ?_⟩
        rw [hz]; exact ((pasteFace_sameEdge_R hP1 h2 hL₂ hSx₂ p2.2 h2in (hΓ₂_off c hc)).mpr hse).symm
  refine ⟨colP, hcolP_L1, hcolP_R1, hcolP_R2, fun a b hab => ?_⟩
  induction hab with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel u v huv =>
    rcases huv with (rfl | rfl) | ⟨rfl, hnot⟩
    · exact (hcolP_t0 u).symm
    · exact (hcolP_t1 u).symm
    · exact (hcolP_t2 u hnot).symm

end

/-! ## 2. Seam matching, two-piece cycle gluing, and `RefinedPlanarBand` -/

section RefinedPlanarBandSec

/-- Helper: rotating the starting flag of a simple face `f` by `shift` rotates `M.faceLabs f`. -/
public theorem faceLabs_rotate' {M : NodeMap} (hM : M.IsValid) (f : Fin M.F) (shift : ℕ) :
    M.faceLabs (M.faceStep^[shift] f) = (M.faceLabs f).rotate shift := by
  have hfl : M.faceLength (M.faceStep^[shift] f) = M.faceLength f :=
    hM.1.faceLength_eq_of_sameFace (M.toMap.sameFace_faceStep_iterate f shift)
  have hpos : 0 < M.faceLength f := hM.1.faceLength_pos f
  apply List.ext_getElem (by simp [NodeMap.faceLabs, Map.faceFlags, hfl])
  intro k hk1 _
  simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn, List.getElem_rotate,
    List.length_map, List.length_ofFn]
  rw [← Function.iterate_add_apply, Nat.add_comm k shift, M.toMap.faceStep_iterate_mod_faceLength]

/-- Helper: rotating a simple face `f` by `shift` preserves `IsSimpleFace`. -/
public theorem isSimpleFace_rotate' {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    (hS : M.IsSimpleFace f) (shift : ℕ) : M.IsSimpleFace (M.faceStep^[shift] f) := by
  have hsf : M.SameFace f (M.faceStep^[shift] f) := M.toMap.sameFace_faceStep_iterate f shift
  have hfl : M.faceLength (M.faceStep^[shift] f) = M.faceLength f :=
    hM.1.faceLength_eq_of_sameFace hsf
  have hpos : 0 < M.faceLength f := hM.1.faceLength_pos f
  refine ⟨fun z hzf hzt2 => hS.1 z (hsf.trans hzf) (hsf.trans hzt2), fun i j hij => ?_⟩
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      ← M.toMap.faceStep_iterate_mod_faceLength f (i.1 + shift),
      ← M.toMap.faceStep_iterate_mod_faceLength f (j.1 + shift)] at hij
  have hmv : (i.1 + shift) % M.faceLength f = (j.1 + shift) % M.faceLength f :=
    congrArg Fin.val (hS.2 ⟨(i.1 + shift) % M.faceLength f, Nat.mod_lt _ hpos⟩
      ⟨(j.1 + shift) % M.faceLength f, Nat.mod_lt _ hpos⟩ hij)
  have hmod_cancel : ∀ a b c L : ℕ, a < L → b < L → (a + c) % L = (b + c) % L → a = b := by
    intro a b c L ha hb h
    have hL : 0 < L := by omega
    have h1 : ((a + c) % L + (L - c % L)) % L = a := by
      rw [Nat.mod_add_mod, show a + c + (L - c % L) = a + (c + (L - c % L)) by omega]
      have hdiv : c + (L - c % L) = (c / L + 1) * L := by
        have := Nat.mod_lt c hL; have hdm := Nat.div_add_mod c L
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c / L) L]; omega
      rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have h2 : ((b + c) % L + (L - c % L)) % L = b := by
      rw [Nat.mod_add_mod, show b + c + (L - c % L) = b + (c + (L - c % L)) by omega]
      have hdiv : c + (L - c % L) = (c / L + 1) * L := by
        have := Nat.mod_lt c hL; have hdm := Nat.div_add_mod c L
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c / L) L]; omega
      rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [← h1, h, h2]
  exact Fin.ext (hmod_cancel i.1 j.1 shift (M.faceLength f) (hfl ▸ i.2) (hfl ▸ j.2) hmv)

/-- Helper: given a face `f` with `M.faceLabs f = vs.map some`, returns the labels of
`M.faceStep^[k] f` and `M.t0 (M.faceStep^[k] f)` directly from `vs`. -/
public theorem faceStep_lab_and_t0 {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {vs : List ℕ}
    (hlabs : M.faceLabs f = vs.map some) (k : Fin (M.faceLength f)) :
    M.lab (M.faceStep^[k.1] f) = some (vs[k.1]'(by
      have h := congrArg List.length hlabs; simp [NodeMap.faceLabs, Map.faceFlags] at h; omega)) ∧
    M.lab (M.t0 (M.faceStep^[k.1] f)) = some (vs[(k.1 + 1) % M.faceLength f]'(by
      have h := congrArg List.length hlabs; simp [NodeMap.faceLabs, Map.faceFlags] at h
      have hpos := hM.1.faceLength_pos f; exact h ▸ Nat.mod_lt _ hpos)) := by
  have hlen : M.faceLength f = vs.length := by
    have h := congrArg List.length hlabs; simpa [NodeMap.faceLabs, Map.faceFlags] using h
  have hget : ∀ j (hj : j < M.faceLength f), M.lab (M.faceStep^[j] f) = some (vs[j]'(hlen ▸ hj)) := fun j hj => by
    have h1 := congrArg (fun l => l[j]?) hlabs
    rw [List.getElem?_eq_getElem (by simp [NodeMap.faceLabs, Map.faceFlags, hj]),
        List.getElem?_eq_getElem (by simp [hlen ▸ hj])] at h1
    simpa [NodeMap.faceLabs, Map.faceFlags] using Option.some.inj h1
  refine ⟨hget k.1 k.2, ?_⟩
  have hstep : M.t1 (M.t0 (M.faceStep^[k.1] f)) = M.faceStep^[(k.1 + 1) % M.faceLength f] f := by
    rw [M.toMap.faceStep_iterate_mod_faceLength f (k.1 + 1), Function.iterate_succ_apply']; rfl
  rw [← (hM.2.1 _).1, hstep]
  exact hget ((k.1 + 1) % M.faceLength f) (Nat.mod_lt _ (hM.1.faceLength_pos f))

/-- Helper: every vertex label on a simple face `f` with `M.faceLabs f = vs.map some` belongs to `vs`. -/
public theorem lab_mem_of_sameFace {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {vs : List ℕ}
    (hlabs : M.faceLabs f = vs.map some) {z : Fin M.F} (hz : M.SameFace f z) {v : ℕ}
    (hlz : M.lab z = some v) : v ∈ vs := by
  have hlen : M.faceLength f = vs.length := by
    have h := congrArg List.length hlabs; simpa [NodeMap.faceLabs, Map.faceFlags] using h
  obtain ⟨⟨k, b⟩, hkb⟩ := (Map.faceFlagsEquiv hM.1 f).surjective ⟨z, hz⟩
  have hzeq : z = (Map.faceFlagsEquiv hM.1 f (k, b)).1 := congrArg Subtype.val hkb.symm
  obtain ⟨hl1, hl2⟩ := faceStep_lab_and_t0 hM hlabs k
  cases b
  · rw [Map.faceFlagsEquiv_apply_false] at hzeq
    rw [hzeq] at hlz
    exact Option.some.inj (hlz.symm.trans hl1) ▸ List.getElem_mem _
  · rw [Map.faceFlagsEquiv_apply_true] at hzeq
    rw [hzeq] at hlz
    exact Option.some.inj (hlz.symm.trans hl2) ▸ List.getElem_mem _

/-- **Planar band seam-matching lemma (pure vertex-partition proof):**
On the planar band skeleton `B` with faces `f_outer, f_rect, f_open₁, f_open₂` and split vertices
`uX = inX[pX]` and `uY = inY[pY]`, the arc indicators `col_o k := decide (idx₁_o ≤ k < idx₂_o)` and
`col_r k' := decide (idx₁_r ≤ k' < idx₂_r)` agree with each other on every shared seam edge and with
`colB z := decide (B.SameFace f_open₁ z)` on every edge bordering `f_open₁` or `f_open₂`. -/
private theorem planarSeamColor_aux {B : NodeMap} (hB : B.IsValid)
    {c0 c1 c2 c3 : ℕ} {inX inG1 inY inG2 inR inL : List ℕ}
    (hnd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup)
    {f_outer f_rect f_open₁ f_open₂ : Fin B.F}
    (hSout : B.IsSimpleFace f_outer) (hSrect : B.IsSimpleFace f_rect)
    (hne_12 : ¬ B.SameFace f_open₁ f_open₂)
    (hlout : B.faceLabs f_outer = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some)
    (hlrect : B.faceLabs f_rect = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some)
    (hlop1 : B.faceLabs f_open₁ = ([c1] ++ inR ++ [c2] ++ inG1.reverse).map some)
    (hlop2 : B.faceLabs f_open₂ = ([c3] ++ inL ++ [c0] ++ inG2.reverse).map some)
    (hcover : ∀ z : Fin B.F, B.SameFace f_outer z ∨ B.SameFace f_rect z ∨
      B.SameFace f_open₁ z ∨ B.SameFace f_open₂ z)
    (pX : Fin inX.length) (pY : Fin inY.length) :
    let idx₁_o := 1 + pX.1
    let idx₂_o := 1 + inX.length + 1 + inG1.length + 1 + pY.1
    let idx₁_r := 1 + pX.1
    let idx₂_r := 1 + inX.length + 1 + inR.length + 1 + pY.1
    let col_o (k : Fin (B.faceLength f_outer)) : Bool := decide (idx₁_o ≤ k.1 ∧ k.1 < idx₂_o)
    let col_r (k' : Fin (B.faceLength f_rect)) : Bool := decide (idx₁_r ≤ k'.1 ∧ k'.1 < idx₂_r)
    let colB (z : Fin B.F) : Bool := @decide (B.SameFace f_open₁ z) (Classical.propDecidable _)
    (∀ k : Fin (B.faceLength f_outer),
      (∀ k' : Fin (B.faceLength f_rect),
        B.SameEdge (B.t2 (B.faceStep^[k.1] f_outer)) (B.faceStep^[k'.1] f_rect) →
        col_o k = col_r k') ∧
      (¬ B.SameFace f_rect (B.t2 (B.faceStep^[k.1] f_outer)) →
        col_o k = colB (B.t2 (B.faceStep^[k.1] f_outer)))) ∧
    (∀ k' : Fin (B.faceLength f_rect),
      ¬ B.SameFace f_outer (B.t2 (B.faceStep^[k'.1] f_rect)) →
      col_r k' = colB (B.t2 (B.faceStep^[k'.1] f_rect))) := by
  classical
  intro idx₁_o idx₂_o idx₁_r idx₂_r col_o col_r colB
  let vo : List ℕ := [c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2
  let vr : List ℕ := [c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL
  let v1 : List ℕ := [c1] ++ inR ++ [c2] ++ inG1.reverse
  let v2 : List ℕ := [c3] ++ inL ++ [c0] ++ inG2.reverse
  have hLo : B.faceLength f_outer = vo.length := by
    have h := congrArg List.length hlout; simpa [NodeMap.faceLabs, Map.faceFlags, vo] using h
  have hLr : B.faceLength f_rect = vr.length := by
    have h := congrArg List.length hlrect; simpa [NodeMap.faceLabs, Map.faceFlags, vr] using h
  -- Partition `all = [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL` into
  -- `S_true`, `S_false`, `{uX}`, `{uY}`:
  let uX := inX[pX.1]'pX.2
  let uY := inY[pY.1]'pY.2
  let S_true : Set ℕ :=
    {v | v = c1 ∨ v = c2 ∨ v ∈ inG1 ∨ v ∈ inR ∨
         (∃ i : ℕ, ∃ hi : i < inX.length, pX.1 < i ∧ inX[i]'hi = v) ∨
         (∃ j : ℕ, ∃ hj : j < inY.length, j < pY.1 ∧ inY[j]'hj = v)}
  let S_false : Set ℕ :=
    {v | v = c0 ∨ v = c3 ∨ v ∈ inG2 ∨ v ∈ inL ∨
         (∃ i : ℕ, ∃ hi : i < inX.length, i < pX.1 ∧ inX[i]'hi = v) ∨
         (∃ j : ℕ, ∃ hj : j < inY.length, pY.1 < j ∧ inY[j]'hj = v)}
  -- `S_true`, `S_false`, and `{uX, uY}` are pairwise disjoint by `hnd`!
  have hnd_all : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup := hnd
  have hnd_X : inX.Nodup := by
    have : inX.Sublist ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL) := by
      simp only [List.append_assoc]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    exact this.nodup hnd_all
  have hnd_Y : inY.Nodup := by
    have : inY.Sublist ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL) := by
      simp only [List.append_assoc]
      exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
        ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))
    exact this.nodup hnd_all
  -- Helper: blocks of `hnd_all` are pairwise disjoint!
  have hdisj_TF : ∀ v, v ∈ S_true → v ∉ S_false ∧ v ≠ uX ∧ v ≠ uY := by
    have h1 : ([c0, c1, c2, c3] ++ (inX ++ (inG1 ++ (inY ++ (inG2 ++ (inR ++ inL)))))).Nodup := by
      simpa [List.append_assoc] using hnd_all
    rw [List.nodup_append] at h1; obtain ⟨hc_nd, h1, hd_c⟩ := h1
    rw [List.nodup_append] at h1; obtain ⟨_, h1, hd_X⟩ := h1
    rw [List.nodup_append] at h1; obtain ⟨_, h1, hd_G1⟩ := h1
    rw [List.nodup_append] at h1; obtain ⟨_, h1, hd_Y⟩ := h1
    rw [List.nodup_append] at h1; obtain ⟨_, h1, hd_G2⟩ := h1
    rw [List.nodup_append] at h1; obtain ⟨_, _, hd_RL⟩ := h1
    have hc_ne : c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc_nd
      exact ⟨hc_nd.1.1, hc_nd.1.2.1, hc_nd.1.2.2, hc_nd.2.1.1, hc_nd.2.1.2, hc_nd.2.2.1⟩
    intro v hvT
    have hnot_uX : v ≠ uX := by
      intro h; subst h
      rcases hvT with hc | hc | hG1 | hR | ⟨i, hi, hlt, heq⟩ | ⟨j, hj, _, heq⟩
      · exact hd_c c1 (by simp) uX (List.mem_append_left _ (List.getElem_mem pX.2)) hc.symm
      · exact hd_c c2 (by simp) uX (List.mem_append_left _ (List.getElem_mem pX.2)) hc.symm
      · exact hd_X uX (List.getElem_mem pX.2) uX (List.mem_append_left _ hG1) rfl
      · exact hd_X uX (List.getElem_mem pX.2) uX (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hR)))) rfl
      · have := (List.Nodup.getElem_inj_iff hnd_X).mp heq; omega
      · exact hd_X uX (List.getElem_mem pX.2) (inY[j]'hj) (List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem hj))) heq.symm
    have hnot_uY : v ≠ uY := by
      intro h; subst h
      rcases hvT with hc | hc | hG1 | hR | ⟨i, hi, _, heq⟩ | ⟨j, hj, hlt, heq⟩
      · exact hd_c c1 (by simp) uY (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem pY.2)))) hc.symm
      · exact hd_c c2 (by simp) uY (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem pY.2)))) hc.symm
      · exact hd_G1 uY hG1 uY (List.mem_append_left _ (List.getElem_mem pY.2)) rfl
      · exact hd_Y uY (List.getElem_mem pY.2) uY (List.mem_append_right _ (List.mem_append_left _ hR)) rfl
      · exact hd_X (inX[i]'hi) (List.getElem_mem hi) uY (List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem pY.2))) heq
      · have := (List.Nodup.getElem_inj_iff hnd_Y).mp heq; omega
    refine ⟨fun hvF => ?_, hnot_uX, hnot_uY⟩
    rcases hvT with rfl | rfl | hG1 | hR | ⟨i, hi, hlt, heq⟩ | ⟨j, hj, hlt, heq⟩
    · rcases hvF with h | h | h | h | ⟨i', hi', _, h⟩ | ⟨j', hj', _, h⟩
      · exact hc_ne.1 h.symm
      · exact hc_ne.2.2.2.2.1 h
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))))) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_left _ (h ▸ List.getElem_mem hi')) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (h ▸ List.getElem_mem hj')))) rfl
    · rcases hvF with h | h | h | h | ⟨i', hi', _, h⟩ | ⟨j', hj', _, h⟩
      · exact hc_ne.2.1 h.symm
      · exact hc_ne.2.2.2.2.2 h
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))))) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_left _ (h ▸ List.getElem_mem hi')) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (h ▸ List.getElem_mem hj')))) rfl
    · rcases hvF with rfl | rfl | h | h | ⟨i', hi', _, h⟩ | ⟨j', hj', _, h⟩
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_left _ hG1)) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_left _ hG1)) rfl
      · exact hd_G1 _ hG1 _ (List.mem_append_right _ (List.mem_append_left _ h)) rfl
      · exact hd_G1 _ hG1 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))) rfl
      · exact hd_X _ (h ▸ List.getElem_mem hi') _ (List.mem_append_left _ hG1) rfl
      · exact hd_G1 _ hG1 _ (List.mem_append_left _ (h ▸ List.getElem_mem hj')) rfl
    · rcases hvF with rfl | rfl | h | h | ⟨i', hi', _, h⟩ | ⟨j', hj', _, h⟩
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hR))))) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hR))))) rfl
      · exact hd_G2 _ h _ (List.mem_append_left _ hR) rfl
      · exact hd_RL _ hR _ h rfl
      · exact hd_X _ (h ▸ List.getElem_mem hi') _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hR)))) rfl
      · exact hd_Y _ (h ▸ List.getElem_mem hj') _ (List.mem_append_right _ (List.mem_append_left _ hR)) rfl
    · subst heq
      rcases hvF with h | h | h | h | ⟨i', hi', hlt', heq'⟩ | ⟨j', hj', _, heq'⟩
      · exact hd_c _ (by simp) _ (List.mem_append_left _ (h ▸ List.getElem_mem hi)) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_left _ (h ▸ List.getElem_mem hi)) rfl
      · exact hd_X _ (List.getElem_mem hi) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) rfl
      · exact hd_X _ (List.getElem_mem hi) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))) rfl
      · have := (List.Nodup.getElem_inj_iff hnd_X).mp heq'; omega
      · exact hd_X _ (List.getElem_mem hi) _ (List.mem_append_right _ (List.mem_append_left _ (heq' ▸ List.getElem_mem hj'))) rfl
    · subst heq
      rcases hvF with h | h | h | h | ⟨i', hi', _, heq'⟩ | ⟨j', hj', hlt', heq'⟩
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (h ▸ List.getElem_mem hj)))) rfl
      · exact hd_c _ (by simp) _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (h ▸ List.getElem_mem hj)))) rfl
      · exact hd_Y _ (List.getElem_mem hj) _ (List.mem_append_left _ h) rfl
      · exact hd_Y _ (List.getElem_mem hj) _ (List.mem_append_right _ (List.mem_append_right _ h)) rfl
      · exact hd_X _ (heq' ▸ List.getElem_mem hi') _ (List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem hj))) rfl
      · have := (List.Nodup.getElem_inj_iff hnd_Y).mp heq'; omega
  -- Helper: classify each vertex of a 4-block cyclic list `[c0] ++ inX ++ [c1] ++ mid1 ++ [c2] ++ inY ++ [c3] ++ mid2`!
  have hclassify : ∀ (mid1 mid2 : List ℕ),
      (∀ v ∈ mid1, v ∈ S_true) → (∀ v ∈ mid2, v ∈ S_false) →
      let vs := [c0] ++ inX ++ [c1] ++ mid1 ++ [c2] ++ inY ++ [c3] ++ mid2
      let i1 := 1 + pX.1
      let i2 := 1 + inX.length + 1 + mid1.length + 1 + pY.1
      ∀ (k : ℕ) (hk : k < vs.length),
        let u := vs[k]'hk
        let w := vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega))
        (i1 ≤ k ∧ k < i2 → (u ∈ S_true ∨ u = uX ∨ u = uY) ∧ (w ∈ S_true ∨ w = uX ∨ w = uY) ∧ (u ∈ S_true ∨ w ∈ S_true)) ∧
        (¬ (i1 ≤ k ∧ k < i2) → (u ∈ S_false ∨ u = uX ∨ u = uY) ∧ (w ∈ S_false ∨ w = uX ∨ w = uY) ∧ (u ∈ S_false ∨ w ∈ S_false)) := by
    intro mid1 mid2 hm1 hm2 vs i1 i2
    have hv_len : vs.length = 1 + inX.length + 1 + mid1.length + 1 + inY.length + 1 + mid2.length := by
      simp [vs]; omega
    have hv_cls : ∀ (q : ℕ) (hq : q < vs.length),
        (q = i1 → vs[q]'hq = uX) ∧
        (q = i2 → vs[q]'hq = uY) ∧
        (i1 < q ∧ q < i2 → vs[q]'hq ∈ S_true) ∧
        ((q < i1 ∨ i2 < q) → vs[q]'hq ∈ S_false) := by
      intro q hq
      have hvs_eq : vs = ([c0] ++ inX) ++ ([c1] ++ mid1) ++ ([c2] ++ inY) ++ ([c3] ++ mid2) := by
        simp [vs, List.append_assoc]
      have hget : ∀ (a : List ℕ) (b : List ℕ) (idx : ℕ) (h1 : idx < a.length) (h2 : idx < (a ++ b).length),
          (a ++ b)[idx]'h2 = a[idx]'h1 := fun a b idx h1 h2 => List.getElem_append_left h1
      -- Case split on which of the 8 pieces `q` falls into:
      have hcases :
          (q = 0 ∧ vs[q]'hq = c0) ∨
          (∃ h1 : 1 ≤ q ∧ q < 1 + inX.length, vs[q]'hq = inX[q - 1]'(by omega)) ∨
          (q = 1 + inX.length ∧ vs[q]'hq = c1) ∨
          (1 + inX.length + 1 ≤ q ∧ q < 1 + inX.length + 1 + mid1.length ∧ vs[q]'hq ∈ mid1) ∨
          (q = 1 + inX.length + 1 + mid1.length ∧ vs[q]'hq = c2) ∨
          (∃ h5 : 1 + inX.length + 1 + mid1.length + 1 ≤ q ∧ q < 1 + inX.length + 1 + mid1.length + 1 + inY.length,
            vs[q]'hq = inY[q - (1 + inX.length + 1 + mid1.length + 1)]'(by omega)) ∨
          (q = 1 + inX.length + 1 + mid1.length + 1 + inY.length ∧ vs[q]'hq = c3) ∨
          (1 + inX.length + 1 + mid1.length + 1 + inY.length + 1 ≤ q ∧ vs[q]'hq ∈ mid2) := by
        by_cases h0 : q < 1
        · left; refine ⟨by omega, ?_⟩
          have : q = 0 := by omega
          subst this; simp [vs]
        · by_cases h1 : q < 1 + inX.length
          · right; left; refine ⟨⟨by omega, h1⟩, ?_⟩
            dsimp only [vs]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
            simp
          · by_cases h2 : q < 1 + inX.length + 1
            · right; right; left; refine ⟨by omega, ?_⟩
              dsimp only [vs]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp [show q - (1 + inX.length) = 0 by omega]
            · by_cases h3 : q < 1 + inX.length + 1 + mid1.length
              · right; right; right; left; refine ⟨by omega, h3, ?_⟩
                dsimp only [vs]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                    List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                exact List.getElem_mem _
              · by_cases h4 : q < 1 + inX.length + 1 + mid1.length + 1
                · right; right; right; right; left; refine ⟨by omega, ?_⟩
                  dsimp only [vs]
                  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                      List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                  simp [show q - (1 + inX.length + 1 + mid1.length) = 0 by omega]
                · by_cases h5 : q < 1 + inX.length + 1 + mid1.length + 1 + inY.length
                  · right; right; right; right; right; left; refine ⟨⟨by omega, h5⟩, ?_⟩
                    dsimp only [vs]
                    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                        List.getElem_append_right (by simp; omega)]
                    congr 1; simp; omega
                  · by_cases h6 : q < 1 + inX.length + 1 + mid1.length + 1 + inY.length + 1
                    · right; right; right; right; right; right; left; refine ⟨by omega, ?_⟩
                      dsimp only [vs]
                      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                      simp [show q - (1 + inX.length + 1 + mid1.length + 1 + inY.length) = 0 by omega]
                    · right; right; right; right; right; right; right; refine ⟨by omega, ?_⟩
                      dsimp only [vs]
                      rw [List.getElem_append_right (by simp; omega)]
                      exact List.getElem_mem _
      refine ⟨fun hqi1 => ?_, fun hqi2 => ?_, fun ⟨hlt1, hlt2⟩ => ?_, fun hor => ?_⟩
      · rcases hcases with ⟨_, _⟩ | ⟨⟨_, _⟩, heq⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
        all_goals first | omega | (rw [heq]; congr 1; omega)
      · rcases hcases with ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, heq⟩ | ⟨_, _⟩ | ⟨_, _⟩
        all_goals first | omega | (rw [heq]; congr 1; omega)
      · rcases hcases with ⟨_, _⟩ | ⟨⟨_, hlt⟩, heq⟩ | ⟨_, heq⟩ | ⟨_, _, hm⟩ | ⟨_, heq⟩ | ⟨⟨_, hlt⟩, heq⟩ | ⟨_, _⟩ | ⟨_, _⟩
        · omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q - 1, by omega, by omega, heq.symm⟩))))
        · exact Or.inl heq
        · exact hm1 _ hm
        · exact Or.inr (Or.inl heq)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q - (1 + inX.length + 1 + mid1.length + 1), by omega, by omega, heq.symm⟩))))
        · omega
        · omega
      · rcases hcases with ⟨_, heq⟩ | ⟨⟨_, hlt⟩, heq⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨⟨_, hlt⟩, heq⟩ | ⟨_, heq⟩ | ⟨_, hm⟩
        · exact Or.inl heq
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q - 1, by omega, by omega, heq.symm⟩))))
        · omega
        · omega
        · omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q - (1 + inX.length + 1 + mid1.length + 1), by omega, by omega, heq.symm⟩))))
        · exact Or.inr (Or.inl heq)
        · exact hm2 _ hm
    intro k hk
    have hq_mod : (k + 1) % vs.length < vs.length := Nat.mod_lt _ (by omega)
    obtain ⟨hu1, hu2, huT, huF⟩ := hv_cls k hk
    obtain ⟨hw1, hw2, hwT, hwF⟩ := hv_cls ((k + 1) % vs.length) hq_mod
    have hgap : i1 + 1 < i2 := by omega
    have hmod_lt : k + 1 < vs.length → (k + 1) % vs.length = k + 1 := Nat.mod_eq_of_lt
    have hmod_end : k + 1 = vs.length → (k + 1) % vs.length = 0 := fun h => by rw [h, Nat.mod_self]
    constructor
    · rintro ⟨hk1, hk2⟩
      have hkm : (k + 1) % vs.length = k + 1 := hmod_lt (by omega)
      have hu : vs[k]'hk ∈ S_true ∨ vs[k]'hk = uX ∨ vs[k]'hk = uY := by
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · exact Or.inr (Or.inl (hu1 rfl))
        · exact Or.inl (huT ⟨hlt, hk2⟩)
      have hw : vs[(k + 1) % vs.length]'hq_mod ∈ S_true ∨ vs[(k + 1) % vs.length]'hq_mod = uX ∨
          vs[(k + 1) % vs.length]'hq_mod = uY := by
        by_cases he : k + 1 = i2
        · exact Or.inr (Or.inr (hw2 (hkm.trans he)))
        · exact Or.inl (hwT ⟨by omega, by omega⟩)
      have hone : vs[k]'hk ∈ S_true ∨ vs[(k + 1) % vs.length]'hq_mod ∈ S_true := by
        by_cases he : k = i1
        · exact Or.inr (hwT ⟨by omega, by omega⟩)
        · exact Or.inl (huT ⟨by omega, hk2⟩)
      exact ⟨hu, hw, hone⟩
    · intro hnot
      have hcases_k : k < i1 ∨ i2 ≤ k := by omega
      have hu : vs[k]'hk ∈ S_false ∨ vs[k]'hk = uX ∨ vs[k]'hk = uY := by
        rcases hcases_k with hlt | hge
        · exact Or.inl (huF (Or.inl hlt))
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact Or.inr (Or.inr (hu2 rfl))
          · exact Or.inl (huF (Or.inr hgt))
      have hw : vs[(k + 1) % vs.length]'hq_mod ∈ S_false ∨ vs[(k + 1) % vs.length]'hq_mod = uX ∨
          vs[(k + 1) % vs.length]'hq_mod = uY := by
        by_cases hend : k + 1 = vs.length
        · exact Or.inl (hwF (Or.inl (by rw [hmod_end hend]; omega)))
        · have hkm : (k + 1) % vs.length = k + 1 := hmod_lt (by omega)
          by_cases he : k + 1 = i1
          · exact Or.inr (Or.inl (hw1 (hkm.trans he)))
          · exact Or.inl (hwF (by omega))
      have hone : vs[k]'hk ∈ S_false ∨ vs[(k + 1) % vs.length]'hq_mod ∈ S_false := by
        by_cases he : k = i2
        · by_cases hend : k + 1 = vs.length
          · exact Or.inr (hwF (Or.inl (by rw [hmod_end hend]; omega)))
          · exact Or.inr (hwF (Or.inr (by rw [hmod_lt (by omega)]; omega)))
        · exact Or.inl (huF (by omega))
      exact ⟨hu, hw, hone⟩
  have hco := hclassify inG1 inG2 (fun v hv => Or.inr (Or.inr (Or.inl hv))) (fun v hv => Or.inr (Or.inr (Or.inl hv)))
  have hcr := hclassify inR inL (fun v hv => Or.inr (Or.inr (Or.inr (Or.inl hv)))) (fun v hv => Or.inr (Or.inr (Or.inr (Or.inl hv))))
  have hv1_T : ∀ v ∈ v1, v ∈ S_true := fun v hv => by
    simp only [v1, List.mem_append, List.mem_singleton, List.mem_reverse] at hv
    rcases hv with ((rfl | h) | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl h))
  have hv2_F : ∀ v ∈ v2, v ∈ S_false := fun v hv => by
    simp only [v2, List.mem_append, List.mem_singleton, List.mem_reverse] at hv
    rcases hv with ((rfl | h) | rfl) | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl h))
  -- Helper: endpoint labels of `B.t2 e` equal `{B.lab e, B.lab (B.t0 e)}`!
  have hsameEdge_ends : ∀ (a b : Fin B.F) (ua wa ub wb : ℕ),
      B.SameEdge a b → B.lab a = some ua → B.lab (B.t0 a) = some wa →
      B.lab b = some ub → B.lab (B.t0 b) = some wb →
      (ua = ub ∧ wa = wb) ∨ (ua = wb ∧ wa = ub) := by
    intro a b ua wa ub wb hse ha1 ha2 hb1 hb2
    rcases (B.toMap.sameEdge_iff hB.1).mp hse with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨Option.some.inj (ha1.symm.trans hb1), Option.some.inj (ha2.symm.trans hb2)⟩
    · rw [hB.1.t0_t0] at hb2
      exact Or.inr ⟨Option.some.inj (ha1.symm.trans hb2), Option.some.inj (ha2.symm.trans hb1)⟩
    · rw [(hB.2.1 a).2] at hb1; rw [hB.1.t0_t2, (hB.2.1 _).2] at hb2
      exact Or.inl ⟨Option.some.inj (ha1.symm.trans hb1), Option.some.inj (ha2.symm.trans hb2)⟩
    · rw [hB.1.t0_t2, (hB.2.1 _).2] at hb1; rw [hB.1.t0_t0, (hB.2.1 _).2] at hb2
      exact Or.inr ⟨Option.some.inj (ha1.symm.trans hb2), Option.some.inj (ha2.symm.trans hb1)⟩
  have hcol_of_open : ∀ (u w : ℕ) (b : Bool) (z : Fin B.F),
      B.lab z = some u → B.lab (B.t0 z) = some w →
      (b = true → (u ∈ S_true ∨ u = uX ∨ u = uY) ∧ (w ∈ S_true ∨ w = uX ∨ w = uY) ∧ (u ∈ S_true ∨ w ∈ S_true)) →
      (b = false → (u ∈ S_false ∨ u = uX ∨ u = uY) ∧ (w ∈ S_false ∨ w = uX ∨ w = uY) ∧ (u ∈ S_false ∨ w ∈ S_false)) →
      (B.SameFace f_open₁ z ∨ B.SameFace f_open₂ z) →
      b = colB z := by
    intro u w b z hlu hlw hT hF hop
    rcases hop with h1 | h2
    · have hcB : colB z = true := decide_eq_true h1
      rw [hcB]; cases hb : b
      · exfalso
        have hu1 := hv1_T u (lab_mem_of_sameFace hB hlop1 h1 hlu)
        have hw1 := hv1_T w (lab_mem_of_sameFace hB hlop1 (h1.trans (B.toMap.sameFace_t0 z)) hlw)
        rcases (hF hb).2.2 with h | h
        · exact (hdisj_TF u hu1).1 h
        · exact (hdisj_TF w hw1).1 h
      · rfl
    · have hnot1 : ¬ B.SameFace f_open₁ z := fun h1 => hne_12 (h1.trans h2.symm)
      have hcB : colB z = false := decide_eq_false hnot1
      rw [hcB]; cases hb : b
      · rfl
      · exfalso
        have hu2 := hv2_F u (lab_mem_of_sameFace hB hlop2 h2 hlu)
        have hw2 := hv2_F w (lab_mem_of_sameFace hB hlop2 (h2.trans (B.toMap.sameFace_t0 z)) hlw)
        rcases (hT hb).2.2 with h | h
        · exact (hdisj_TF u h).1 hu2
        · exact (hdisj_TF w h).1 hw2
  constructor
  · intro k
    have hk_v : k.1 < vo.length := hLo ▸ k.2
    obtain ⟨hl1, hl2⟩ := faceStep_lab_and_t0 hB hlout k
    have ht2_l1 : B.lab (B.t2 (B.faceStep^[k.1] f_outer)) = some (vo[k.1]'hk_v) := by
      rw [(hB.2.1 _).2]; exact hl1
    have ht2_l2 : B.lab (B.t0 (B.t2 (B.faceStep^[k.1] f_outer))) =
        some (vo[(k.1 + 1) % vo.length]'(Nat.mod_lt _ (by omega))) := by
      rw [hB.1.t0_t2, (hB.2.1 _).2, hl2]
      exact congrArg some (by congr 1; exact congrArg ((k.1 + 1) % ·) hLo)
    have hko := hco k.1 hk_v
    constructor
    · intro k' hse
      have hk'_v : k'.1 < vr.length := hLr ▸ k'.2
      obtain ⟨hl1', hl2'⟩ := faceStep_lab_and_t0 hB hlrect k'
      have hkr := hcr k'.1 hk'_v
      have hl2'_m : B.lab (B.t0 (B.faceStep^[k'.1] f_rect)) =
          some (vr[(k'.1 + 1) % vr.length]'(Nat.mod_lt _ (by omega))) := by
        rw [hl2']; exact congrArg some (by congr 1; exact congrArg ((k'.1 + 1) % ·) hLr)
      have hends := hsameEdge_ends _ _ _ _ _ _ hse ht2_l1 ht2_l2 hl1' hl2'_m
      have hcontra : ∀ x : ℕ, x ∈ S_true → ¬ (x ∈ S_false ∨ x = uX ∨ x = uY) := fun x hxT h => by
        rcases h with hf | hux | huy
        · exact (hdisj_TF x hxT).1 hf
        · exact (hdisj_TF x hxT).2.1 hux
        · exact (hdisj_TF x hxT).2.2 huy
      cases ho : col_o k <;> cases hr : col_r k'
      · rfl
      · exfalso
        have ho_f : ¬ (idx₁_o ≤ k.1 ∧ k.1 < idx₂_o) := of_decide_eq_false ho
        have hr_t : idx₁_r ≤ k'.1 ∧ k'.1 < idx₂_r := of_decide_eq_true hr
        obtain ⟨h1, h2, _⟩ := hko.2 ho_f
        obtain ⟨_, _, h3⟩ := hkr.1 hr_t
        rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rcases h3 with h | h
          · exact hcontra _ (e1 ▸ h) h1
          · exact hcontra _ (e2 ▸ h) h2
        · rcases h3 with h | h
          · exact hcontra _ (e2 ▸ h) h2
          · exact hcontra _ (e1 ▸ h) h1
      · exfalso
        have ho_t : idx₁_o ≤ k.1 ∧ k.1 < idx₂_o := of_decide_eq_true ho
        have hr_f : ¬ (idx₁_r ≤ k'.1 ∧ k'.1 < idx₂_r) := of_decide_eq_false hr
        obtain ⟨_, _, h3⟩ := hko.1 ho_t
        obtain ⟨h1, h2, _⟩ := hkr.2 hr_f
        rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rcases h3 with h | h
          · exact hcontra _ (e1.symm ▸ h) h1
          · exact hcontra _ (e2.symm ▸ h) h2
        · rcases h3 with h | h
          · exact hcontra _ (e1.symm ▸ h) h2
          · exact hcontra _ (e2.symm ▸ h) h1
      · rfl
    · intro hnr
      have hop : B.SameFace f_open₁ (B.t2 (B.faceStep^[k.1] f_outer)) ∨
          B.SameFace f_open₂ (B.t2 (B.faceStep^[k.1] f_outer)) := by
        rcases hcover (B.t2 (B.faceStep^[k.1] f_outer)) with ho | hr | h1 | h2
        · exact (hSout.1 _ (B.toMap.sameFace_faceStep_iterate f_outer k.1) ho).elim
        · exact (hnr hr).elim
        · exact Or.inl h1
        · exact Or.inr h2
      exact hcol_of_open _ _ (col_o k) _ ht2_l1 ht2_l2
        (fun ht => hko.1 (of_decide_eq_true ht)) (fun hf => hko.2 (of_decide_eq_false hf)) hop
  · intro k' hno
    have hk'_v : k'.1 < vr.length := hLr ▸ k'.2
    obtain ⟨hl1', hl2'⟩ := faceStep_lab_and_t0 hB hlrect k'
    have ht2_l1 : B.lab (B.t2 (B.faceStep^[k'.1] f_rect)) = some (vr[k'.1]'hk'_v) := by
      rw [(hB.2.1 _).2]; exact hl1'
    have ht2_l2 : B.lab (B.t0 (B.t2 (B.faceStep^[k'.1] f_rect))) =
        some (vr[(k'.1 + 1) % vr.length]'(Nat.mod_lt _ (by omega))) := by
      rw [hB.1.t0_t2, (hB.2.1 _).2, hl2']
      exact congrArg some (by congr 1; exact congrArg ((k'.1 + 1) % ·) hLr)
    have hkr := hcr k'.1 hk'_v
    have hop : B.SameFace f_open₁ (B.t2 (B.faceStep^[k'.1] f_rect)) ∨
        B.SameFace f_open₂ (B.t2 (B.faceStep^[k'.1] f_rect)) := by
      rcases hcover (B.t2 (B.faceStep^[k'.1] f_rect)) with ho | hr | h1 | h2
      · exact (hno ho).elim
      · exact (hSrect.1 _ (B.toMap.sameFace_faceStep_iterate f_rect k'.1) hr).elim
      · exact Or.inl h1
      · exact Or.inr h2
    exact hcol_of_open _ _ (col_r k') _ ht2_l1 ht2_l2
      (fun ht => hkr.1 (of_decide_eq_true ht)) (fun hf => hkr.2 (of_decide_eq_false hf)) hop

/-- Lift `rect.M_rect` vertices from `rc.S_g` to `S` via `rc.emb.vEmb`. -/
@[expose] public def rectMapLift {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C} {g : Fin s}
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st) : NodeMap :=
  { toMap := rect.M_rect.toMap, lab := fun z => (rect.M_rect.lab z).map rc.emb.vEmb }

/-- Lift `rect.rectCells` vertices and edges from `rc.S_g` to `S` via `rc.emb`. -/
@[expose] public def liftRectCells {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C} {g : Fin s}
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st) : List Cell :=
  rect.rectCells.map fun c =>
    { ports := c.ports.map rc.emb.vEmb
      verts := c.verts.map rc.emb.vEmb
      edges := c.edges.map rc.emb.eEmb
      face := c.face }

public theorem rectMapLift_props {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C} {g : Fin s}
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st) :
    let M_r := rectMapLift rc rect
    let cs_r := liftRectCells rc rect
    M_r.IsValid ∧ M_r.eulerChar = 2 ∧ M_r.IsOrientable ∧ M_r.IsSimpleFace rect.f_rect ∧
    (∀ v, M_r.IsNode v ↔ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v) ∧
    M_r.faceLabs rect.f_rect =
      ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++
       rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++
       [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).map some ∧
    ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++
      rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++
      [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).Nodup ∧
    (∀ v, v ∈ rect.inR.map rc.emb.vEmb ∨ v ∈ rect.inL.map rc.emb.vEmb → v ∉ rc.Ω_g) ∧
    (∀ u, rect.M_rect.IsNode u → rc.emb.vEmb u ∈ rc.Ω_g →
      rc.emb.vEmb u ∈ [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++
        [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1]) ∧
    (∀ c ∈ cs_r, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
      (∀ v ∈ c.verts, v ∈ rc.emb.vEmb '' rect.V_rect) ∧
      ∃ h : c.face < M_r.F, M_r.AppearsAround ⟨c.face, h⟩ c.ports ∧ ¬ M_r.SameFace ⟨c.face, h⟩ rect.f_rect) ∧
    (∀ i j : Fin cs_r.length, i ≠ j → ∀ (hi : cs_r[i].face < M_r.F) (hj : cs_r[j].face < M_r.F),
      ¬ M_r.SameFace ⟨cs_r[i].face, hi⟩ ⟨cs_r[j].face, hj⟩) ∧
    (∀ c ∈ cs_r, ∀ e ∈ c.edges, ∃ h : e < S.graph.m, e ∈ rc.emb.eEmb '' rect.E_rect ∧
      (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts) ∧
    (∀ e ∈ rc.emb.eEmb '' rect.E_rect, ∃ i : Fin cs_r.length, e ∈ cs_r[i].edges ∧
      ∀ i' : Fin cs_r.length, e ∈ cs_r[i'].edges → i' = i) ∧
    (∀ v ∈ rc.emb.vEmb '' rect.V_rect, M_r.IsNode v ∨ ∃ c ∈ cs_r, v ∈ c.verts) ∧
    (∀ c ∈ cs_r, ∀ v ∈ c.verts, M_r.IsNode v → v ∈ c.ports) ∧
    (∀ i j : Fin cs_r.length, i ≠ j → ∀ v ∈ cs_r[i].verts, v ∈ cs_r[j].verts → M_r.IsNode v) := by
  intro M_r cs_r
  have hv_lt : ∀ u ∈ rect.V_rect, u < rc.S_g.graph.n := fun u hu => (st.hV_sub (rect.hV_sub_st hu)).1
  have he_lt : ∀ e ∈ rect.E_rect, e < rc.S_g.graph.m := fun e he => (st.hE_sub (rect.hE_sub_st he)).1
  have hval : M_r.IsValid := by
    refine ⟨rect.hvalid.1, fun z => ⟨by simp [M_r, rectMapLift, (rect.hvalid.2.1 z).1],
      by simp [M_r, rectMapLift, (rect.hvalid.2.1 z).2]⟩, fun a b v ha hb => ?_⟩
    simp only [M_r, rectMapLift, Option.map_eq_some_iff] at ha hb
    obtain ⟨ua, hua, rfl⟩ := ha; obtain ⟨ub, hub, heq⟩ := hb
    exact rect.hvalid.2.2 a b ua hua ((rc.emb.hv_inj (hv_lt ua (rect.hnodes_sub ua ⟨a, hua⟩))
      (hv_lt ub (rect.hnodes_sub ub ⟨b, hub⟩)) heq.symm) ▸ hub)
  have hnode : ∀ v, M_r.IsNode v ↔ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v := fun v => by
    constructor
    · rintro ⟨z, hz⟩; simp only [M_r, rectMapLift, Option.map_eq_some_iff] at hz
      obtain ⟨u, hu, rfl⟩ := hz; exact ⟨u, ⟨z, hu⟩, rfl⟩
    · rintro ⟨u, ⟨z, hz⟩, rfl⟩; exact ⟨z, by simp [M_r, rectMapLift, hz]⟩
  have hbdry_lt : ∀ a ∈ [rect.x1] ++ rect.inX ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ rect.inY ++ [rect.y1] ++ rect.inL,
      a < rc.S_g.graph.n := fun a ha => by
    have hm : some a ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs]; exact List.mem_map_of_mem ha
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm
    exact hv_lt a (rect.hnodes_sub a ⟨z, hz⟩)
  have hlabs : M_r.faceLabs rect.f_rect =
      ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++
       rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++
       [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).map some := by
    have h1 : M_r.faceLabs rect.f_rect = (rect.M_rect.faceLabs rect.f_rect).map (Option.map rc.emb.vEmb) := by
      simp [NodeMap.faceLabs, M_r, rectMapLift, List.map_map]
    rw [h1, rect.hf_labs, List.map_map]; simp [Function.comp_def, List.map_append]
  have hnd : ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++
      rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++
      [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).Nodup := by
    have hEq : [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++
        rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++
        [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb =
        ([rect.x1] ++ rect.inX ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ rect.inY ++ [rect.y1] ++ rect.inL).map rc.emb.vEmb := by
      simp [List.map_append]
    rw [hEq]; exact rect.hnd_bdry.map_on fun a ha b hb hab => rc.emb.hv_inj (hbdry_lt a ha) (hbdry_lt b hb) hab
  have hu_site : ∀ u, u < rc.S_g.graph.n → rc.emb.vEmb u ∈ rc.Ω_g → u ∈ rc.S_g.sites := fun u hult hΩ => by
    have hΩ' : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ hΩ
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hΩ'
    exact (rc.emb.hv_inj (rc.hS_g.2.2 w hw) hult hweq) ▸ hw
  have hRL_miss : ∀ v, v ∈ rect.inR.map rc.emb.vEmb ∨ v ∈ rect.inL.map rc.emb.vEmb → v ∉ rc.Ω_g := by
    intro v hv hΩ
    obtain ⟨u, huRL, rfl⟩ : ∃ u, (u ∈ rect.inR ∨ u ∈ rect.inL) ∧ rc.emb.vEmb u = v := by
      rcases hv with h | h
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inl hu, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inr hu, rfl⟩
    have hu_b : u ∈ [rect.x1] ++ rect.inX ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ rect.inY ++ [rect.y1] ++ rect.inL := by
      rcases huRL with h | h <;> simp [h]
    have hu_n : rect.M_rect.IsNode u := by
      have hm : some u ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs]; exact List.mem_map_of_mem hu_b
      simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact ⟨z, hz⟩
    have hu_XY := rect.hV_sites u (rect.hnodes_sub u hu_n) (hu_site u (hbdry_lt u hu_b) hΩ)
    have hnd_b : ((([rect.x1] ++ rect.inX ++ [rect.xR]) ++ rect.inR) ++
        (([rect.yR] ++ rect.inY ++ [rect.y1]) ++ rect.inL)).Nodup := by simpa [List.append_assoc] using rect.hnd_bdry
    obtain ⟨hnd_1, hnd_2, hdisj_12⟩ := List.nodup_append.mp hnd_b
    obtain ⟨_, _, hdisj_XR⟩ := List.nodup_append.mp hnd_1
    obtain ⟨_, _, hdisj_YL⟩ := List.nodup_append.mp hnd_2
    rcases huRL with huR | huL
    · simp only [List.mem_append, List.mem_singleton] at hu_XY
      rcases hu_XY with ((((h | h) | h) | h) | h) | h
      · exact hdisj_XR u (by simp [h]) u huR rfl
      · exact hdisj_XR u (by simp [h]) u huR rfl
      · exact hdisj_XR u (by simp [h]) u huR rfl
      · exact hdisj_12 u (List.mem_append_right _ huR) u (by simp [h]) rfl
      · exact hdisj_12 u (List.mem_append_right _ huR) u (by simp [h]) rfl
      · exact hdisj_12 u (List.mem_append_right _ huR) u (by simp [h]) rfl
    · simp only [List.mem_append, List.mem_singleton] at hu_XY
      rcases hu_XY with ((((h | h) | h) | h) | h) | h
      · exact hdisj_12 u (by simp [h]) u (List.mem_append_right _ huL) rfl
      · exact hdisj_12 u (by simp [h]) u (List.mem_append_right _ huL) rfl
      · exact hdisj_12 u (by simp [h]) u (List.mem_append_right _ huL) rfl
      · exact hdisj_YL u (by simp [h]) u huL rfl
      · exact hdisj_YL u (by simp [h]) u huL rfl
      · exact hdisj_YL u (by simp [h]) u huL rfl
  have hnode_Ω : ∀ u, rect.M_rect.IsNode u → rc.emb.vEmb u ∈ rc.Ω_g →
      rc.emb.vEmb u ∈ [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++
        [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] := fun u hu hΩ => by
    have hmem := rect.hV_sites u (rect.hnodes_sub u hu) (hu_site u (hv_lt u (rect.hnodes_sub u hu)) hΩ)
    have hEq : [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++
        [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] =
        ([rect.x1] ++ rect.inX ++ [rect.xR] ++ [rect.yR] ++ rect.inY ++ [rect.y1]).map rc.emb.vEmb := by
      simp [List.map_append]
    rw [hEq]; exact List.mem_map_of_mem hmem
  refine ⟨hval, rect.hchi, rect.hori, rect.hf_simple, hnode, hlabs, hnd, hRL_miss, hnode_Ω, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hnd0, hpv0, hv0, hf0, ⟨r0, hsf0, pos0, hsm0, hlt0, hlab0⟩, hnf0⟩ := rect.hcells_props c0 hc0
    refine ⟨hnd0.map_on fun a ha b hb hab => rc.emb.hv_inj (hv_lt a (hv0 a (hpv0 a ha))) (hv_lt b (hv0 b (hpv0 b hb))) hab,
      by simp [rect.hcells_ord c0 hc0],
      fun v hv => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact List.mem_map_of_mem (hpv0 u hu),
      fun v hv => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv; exact ⟨u, hv0 u hu, rfl⟩,
      hf0, ⟨r0, hsf0, fun q => pos0 ⟨q.1, by simpa using q.2⟩,
        fun a b hab => hsm0 (Fin.mk_lt_mk.mpr hab), fun q => hlt0 ⟨q.1, by simpa using q.2⟩, fun q => by
          have hq' : q.1 < c0.ports.length := by simpa using q.2
          simp only [Fin.getElem_fin, M_r, rectMapLift, List.getElem_map]
          exact congrArg (Option.map rc.emb.vEmb) (hlab0 ⟨q.1, hq'⟩)⟩, hnf0⟩
  · intro i j hij hi hj
    have hi' : i.1 < rect.rectCells.length := by simpa [cs_r, liftRectCells] using i.2
    have hj' : j.1 < rect.rectCells.length := by simpa [cs_r, liftRectCells] using j.2
    have hfi : cs_r[i].face = rect.rectCells[i.1].face := by
      rw [Fin.getElem_fin]; simp [cs_r, liftRectCells]
    have hfj : cs_r[j].face = rect.rectCells[j.1].face := by
      rw [Fin.getElem_fin]; simp [cs_r, liftRectCells]
    have hfa : (⟨cs_r[i].face, hi⟩ : Fin M_r.F) = ⟨rect.rectCells[i.1].face, hfi ▸ hi⟩ := Fin.ext hfi
    have hfb : (⟨cs_r[j].face, hj⟩ : Fin M_r.F) = ⟨rect.rectCells[j.1].face, hfj ▸ hj⟩ := Fin.ext hfj
    rw [hfa, hfb]
    exact rect.hcells_disj ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) (hfi ▸ hi) (hfj ▸ hj)
  · intro c hc e he
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    obtain ⟨he0_lt, he0_E, hv1, hv2⟩ := rect.hcells_edges c0 hc0 e0 he0
    refine ⟨rc.emb.he_lt e0 he0_lt, ⟨e0, he0_E, rfl⟩, ?_, ?_⟩
    · rw [rc.emb.he_ends e0 he0_lt]; exact List.mem_map_of_mem hv1
    · rw [rc.emb.he_ends e0 he0_lt]; exact List.mem_map_of_mem hv2
  · rintro e ⟨e0, he0_E, rfl⟩
    obtain ⟨i, hi_mem, hi_uniq⟩ := rect.hcells_cov e0 he0_E
    refine ⟨⟨i.1, by simp [cs_r, liftRectCells, i.2]⟩, by simp [cs_r, liftRectCells]; exact ⟨e0, hi_mem, rfl⟩, fun i' hi' => ?_⟩
    have hi'_lt : i'.1 < rect.rectCells.length := by simpa [cs_r, liftRectCells] using i'.2
    have hget_e : cs_r[i'].edges = rect.rectCells[i'.1].edges.map rc.emb.eEmb := by
      rw [Fin.getElem_fin]; simp [cs_r, liftRectCells]
    rw [hget_e] at hi'
    obtain ⟨e1, he1, heq⟩ := List.mem_map.mp hi'
    have he1_lt : e1 < rc.S_g.graph.m := (rect.hcells_edges _ (List.getElem_mem hi'_lt) e1 he1).1
    have he1_eq : e1 = e0 := rc.emb.he_inj he1_lt (he_lt e0 he0_E) heq
    exact Fin.ext (congrArg (Fin.val (n := rect.rectCells.length))
      (hi_uniq ⟨i'.1, hi'_lt⟩ (by simpa [Fin.getElem_fin] using he1_eq ▸ he1)))
  · rintro v ⟨u, hu, rfl⟩
    rcases rect.hcells_verts u hu with hn | ⟨c0, hc0, huc⟩
    · exact Or.inl ((hnode _).mpr ⟨u, hn, rfl⟩)
    · exact Or.inr ⟨_, List.mem_map_of_mem hc0, List.mem_map_of_mem huc⟩
  · intro c hc v hv hn
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u', hu', heq⟩ := (hnode _).mp hn
    have hV0 := (rect.hcells_props c0 hc0).2.2.1 u hu
    have hu_eq : u' = u := rc.emb.hv_inj (hv_lt u' (rect.hnodes_sub u' hu')) (hv_lt u hV0) heq
    exact List.mem_map_of_mem (rect.hcells_node_port c0 hc0 u hu (hu_eq ▸ hu'))
  · intro i j hij v hvi hvj
    have hi' : i.1 < rect.rectCells.length := by simpa [cs_r, liftRectCells] using i.2
    have hj' : j.1 < rect.rectCells.length := by simpa [cs_r, liftRectCells] using j.2
    have hvi_eq : cs_r[i].verts = rect.rectCells[i.1].verts.map rc.emb.vEmb := by
      rw [Fin.getElem_fin]; simp [cs_r, liftRectCells]
    have hvj_eq : cs_r[j].verts = rect.rectCells[j.1].verts.map rc.emb.vEmb := by
      rw [Fin.getElem_fin]; simp [cs_r, liftRectCells]
    rw [hvi_eq] at hvi; rw [hvj_eq] at hvj
    obtain ⟨ui, hui, rfl⟩ := List.mem_map.mp hvi
    obtain ⟨uj, huj, heq⟩ := List.mem_map.mp hvj
    have hui_V := (rect.hcells_props _ (List.getElem_mem hi')).2.2.1 ui hui
    have huj_V := (rect.hcells_props _ (List.getElem_mem hj')).2.2.1 uj huj
    have hu_eq : uj = ui := rc.emb.hv_inj (hv_lt uj huj_V) (hv_lt ui hui_V) heq
    exact (hnode _).mpr ⟨ui, rect.hcells_shared ⟨i.1, hi'⟩ ⟨j.1, hj'⟩
      (fun h => hij (Fin.ext (Fin.mk.inj h))) ui hui (hu_eq ▸ huj), rfl⟩

/-- Lifted two-piece cycle flag list `Φ₁_lifted ++ Φ₂_rev_lifted` in `P = paste (paste M₁ B) M₂`. -/
public noncomputable def twoPieceCycleFlags
    {M₁ B M₂ : NodeMap} (h1 : M₁.IsValid) (hB : B.IsValid) (h2 : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂) (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (Φ₁ : List (Fin M₁.F)) (hΦ₁_off : ∀ c ∈ Φ₁, ¬ M₁.SameFace x₁ c)
    (Φ₂ : List (Fin M₂.F)) (hΦ₂_off : ∀ c ∈ Φ₂, ¬ M₂.SameFace x₂ c) :
    List (Fin ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).F) :=
  let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁
  let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
  let b₂' := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12
  let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
  let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
  Φ₁.attach.map (fun ⟨c, hc⟩ => inL2 (inL1 c (hΦ₁_off c hc))
    (fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 c (hΦ₁_off c hc) b₂ hb12 h.symm)) ++
  (Φ₂.reverse.map M₂.t0).attach.map (fun ⟨c, hc⟩ => inR2 c (by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact fun h => hΦ₂_off d (List.mem_reverse.mp hd) (h.trans (M₂.toMap.sameFace_t0 d).symm)))

/-- Every flag of `twoPieceCycleFlags` is off `outer_P`, `f_open₁`, and `f_open₂`. -/
public theorem twoPieceCycleFlags_off_spec
    {M₁ B M₂ : NodeMap} (h1 : M₁.IsValid) (hB : B.IsValid) (h2 : M₂.IsValid)
    {x₁ outer₁ : Fin M₁.F} {b₁ b₂ f_op1 f_op2 : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (h1_o_ne_x : ¬ M₁.SameFace x₁ outer₁)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hout1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ outer₁ h1_o_ne_x))
    (hop1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op1 hb1_op1))
    (hop2_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op2 hb1_op2))
    {Φ₁ : List (Fin M₁.F)} (hΦ₁_off : ∀ c ∈ Φ₁, ¬ M₁.SameFace x₁ c)
    (hΦ₁_no : ∀ c ∈ Φ₁, ¬ M₁.SameFace outer₁ c)
    {Φ₂ : List (Fin M₂.F)} (hΦ₂_off : ∀ c ∈ Φ₂, ¬ M₂.SameFace x₂ c) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let P := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let outer_P := inL2 (inL1 outer₁ h1_o_ne_x) hout1_ne_b2
    let f_open₁ := inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2
    let f_open₂ := inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2
    ∀ c ∈ twoPieceCycleFlags h1 hB h2 hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ Φ₁ hΦ₁_off Φ₂ hΦ₂_off,
      ¬ P.SameFace outer_P c ∧ ¬ P.SameFace f_open₁ c ∧ ¬ P.SameFace f_open₂ c := by
  intro P₁ inL1 inR1 b₂' P inL2 outer_P f_open₁ f_open₂ c hc
  obtain ⟨hSF1L, _, hSF1LR⟩ := pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁
  obtain ⟨hSF2L, _, hSF2LR⟩ := pasteFace_sameFace_characterization hP1_val.1 h2.1 hL₂ hS₂
  dsimp only [twoPieceCycleFlags] at hc
  rcases List.mem_append.mp hc with hL | hR
  · obtain ⟨⟨d, hd⟩, _, rfl⟩ := List.mem_map.mp hL
    refine ⟨fun h => hΦ₁_no d hd ((hSF1L _ _ _ _).mp ((hSF2L _ _ _ _).mp h)),
      fun h => hSF1LR d (hΦ₁_off d hd) f_op1 hb1_op1 ((hSF2L _ _ _ _).mp h).symm,
      fun h => hSF1LR d (hΦ₁_off d hd) f_op2 hb1_op2 ((hSF2L _ _ _ _).mp h).symm⟩
  · obtain ⟨⟨d, hd⟩, _, rfl⟩ := List.mem_map.mp hR
    exact ⟨fun h => hSF2LR _ _ _ _ h, fun h => hSF2LR _ _ _ _ h, fun h => hSF2LR _ _ _ _ h⟩

/-- Glues a simple chord flag-path `Φ₁` in `M₁ \ x₁` (from `uX` to `uY`) with the reversal of a
simple chord flag-path `Φ₂` in `M₂ \ x₂` (from `uX` to `uY`), meeting in vertex labels only at
`{uX, uY}` (`uX ≠ uY`), into a valid simple cycle `Γ` in `P = paste (paste M₁ B) M₂`. -/
public theorem glueTwoPieceCycle_aux
    {M₁ B M₂ : NodeMap} (h1 : M₁.IsValid) (hB : B.IsValid) (h2 : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (_hS₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁) (_hSb₂ : B.IsSimpleFace b₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hP2_val : ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).IsValid)
    {uX uY : ℕ} (_huXY : uX ≠ uY)
    {Φ₁ : List (Fin M₁.F)} {nds₁ : List ℕ} (hΦ₁_pos : 0 < Φ₁.length) (hnds₁_len : nds₁.length = Φ₁.length + 1)
    (hnds₁_nd : nds₁.Nodup) (hnds₁_0 : nds₁[0]'(by omega) = uX) (hnds₁_l : nds₁[Φ₁.length]'(by omega) = uY)
    (hΦ₁_lab : ∀ k : Fin Φ₁.length, M₁.lab Φ₁[k] = some (nds₁[k.1]'(by omega)) ∧ M₁.lab (M₁.t0 Φ₁[k]) = some (nds₁[k.1 + 1]'(by omega)))
    (hΦ₁_off : ∀ c ∈ Φ₁, ¬ M₁.SameFace x₁ c ∧ ¬ M₁.SameFace x₁ (M₁.t2 c))
    (hΦ₁_edg : ∀ a b : Fin Φ₁.length, a ≠ b → ¬ M₁.SameEdge Φ₁[a] Φ₁[b])
    {Φ₂ : List (Fin M₂.F)} {nds₂ : List ℕ} (hΦ₂_pos : 0 < Φ₂.length) (hnds₂_len : nds₂.length = Φ₂.length + 1)
    (hnds₂_nd : nds₂.Nodup) (hnds₂_0 : nds₂[0]'(by omega) = uX) (hnds₂_l : nds₂[Φ₂.length]'(by omega) = uY)
    (hΦ₂_lab : ∀ k : Fin Φ₂.length, M₂.lab Φ₂[k] = some (nds₂[k.1]'(by omega)) ∧ M₂.lab (M₂.t0 Φ₂[k]) = some (nds₂[k.1 + 1]'(by omega)))
    (hΦ₂_off : ∀ c ∈ Φ₂, ¬ M₂.SameFace x₂ c ∧ ¬ M₂.SameFace x₂ (M₂.t2 c))
    (hΦ₂_edg : ∀ a b : Fin Φ₂.length, a ≠ b → ¬ M₂.SameEdge Φ₂[a] Φ₂[b])
    (hinter : ∀ v, v ∈ nds₁ → v ∈ nds₂ → v = uX ∨ v = uY) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let b₂' := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12
    let P := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let Γ := twoPieceCycleFlags h1 hB h2 hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ Φ₁ (fun c hc => (hΦ₁_off c hc).1) Φ₂ (fun c hc => (hΦ₂_off c hc).1)
    P.IsCycle Γ ∧
    (∀ c ∈ Γ, (∃ v, (v ∈ nds₁ ∨ v ∈ nds₂) ∧ P.lab c = some v) ∧
      (∃ v, (v ∈ nds₁ ∨ v ∈ nds₂) ∧ P.lab (P.t0 c) = some v)) ∧
    (∀ v, (∃ c ∈ Γ, P.lab c = some v) ↔ v ∈ nds₁ ∨ v ∈ nds₂) ∧
    nds₁.Sublist (Γ.map fun c => (P.lab c).getD 0) ∧
    (∀ k : Fin Φ₁.length, ∃ c ∈ Γ, P.SameEdge c (Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
      (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ Φ₁[k] (hΦ₁_off _ (List.getElem_mem k.2)).1)
      (fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 _ _ b₂ hb12 h.symm))) ∧
    (∀ k : Fin Φ₂.length, ∃ c ∈ Γ, P.SameEdge c (Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
      Φ₂[k] (hΦ₂_off _ (List.getElem_mem k.2)).1)) := by
  intro P₁ b₂' P Γ
  let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
  let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
  let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
  let Φ₂_rev : List (Fin M₂.F) := Φ₂.reverse.map M₂.t0
  have hΓ_def : Γ = Φ₁.attach.map (fun ⟨c, hc⟩ => inL2 (inL1 c (hΦ₁_off c hc).1)
        (fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 c (hΦ₁_off c hc).1 b₂ hb12 h.symm)) ++
      Φ₂_rev.attach.map (fun ⟨c, hc⟩ => inR2 c (by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        exact fun h => (hΦ₂_off d (List.mem_reverse.mp hd)).1 (h.trans (M₂.toMap.sameFace_t0 d).symm))) := rfl
  obtain ⟨_, _, hSF1LR⟩ := pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁
  have hlabL : ∀ (c : Fin M₁.F) (hc : ¬ M₁.SameFace x₁ c),
      P.lab (inL2 (inL1 c hc) (fun h => hSF1LR c hc b₂ hb12 h.symm)) = M₁.lab c := fun c hc => by
    dsimp only [P, P₁, inL2, inL1]; simp [Map.pasteInL_eq]
  have hlabR : ∀ (c : Fin M₂.F) (hc : ¬ M₂.SameFace x₂ c),
      P.lab (inR2 c hc) = M₂.lab c := fun c hc => by
    dsimp only [P, inR2]; simp [Map.pasteInR_eq]
  have ht0L : ∀ (c : Fin M₁.F) (hc : ¬ M₁.SameFace x₁ c),
      P.t0 (inL2 (inL1 c hc) (fun h => hSF1LR c hc b₂ hb12 h.symm)) =
        inL2 (inL1 (M₁.t0 c) (fun h => hc (h.trans (M₁.toMap.sameFace_t0 c).symm)))
          (fun h => hSF1LR _ _ b₂ hb12 h.symm) := fun c hc => by
    rw [Map.pasteFace_t0_L]; dsimp only [inL2]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
    congr 1; exact congrArg Sum.inl (Subtype.ext (Map.pasteFace_t0_L h1.1 hB.1 hL₁ hSb₁ c hc))
  have hΓ_len : Γ.length = Φ₁.length + Φ₂.length := by rw [hΓ_def]; simp [Φ₂_rev]
  have hinR2_ext : ∀ (a b : Fin M₂.F) (ha : ¬ M₂.SameFace x₂ a) (hb : ¬ M₂.SameFace x₂ b),
      a = b → inR2 a ha = inR2 b hb := fun a b ha hb h => by subst h; rfl
  have hgetL : ∀ (k : ℕ) (hk : k < Γ.length) (h1k : k < Φ₁.length),
      Γ[k]'hk = inL2 (inL1 (Φ₁[k]'h1k) (hΦ₁_off _ (List.getElem_mem h1k)).1)
        (fun h => hSF1LR _ _ b₂ hb12 h.symm) := fun k hk h1k => by
    simp only [hΓ_def]; rw [List.getElem_append_left (by simp [h1k]), List.getElem_map, List.getElem_attach]
  have hgetR : ∀ (k : ℕ) (hk : k < Γ.length) (h1k : ¬ k < Φ₁.length),
      Γ[k]'hk = inR2 (M₂.t0 (Φ₂[Φ₂.length - 1 - (k - Φ₁.length)]'(by omega)))
        (fun h => (hΦ₂_off _ (List.getElem_mem _)).1 (h.trans (M₂.toMap.sameFace_t0 _).symm)) := fun k hk h1k => by
    simp only [hΓ_def]; rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_attach]
    refine hinR2_ext _ _ _ _ ?_
    simp only [Φ₂_rev, List.length_map, List.length_attach, List.getElem_map, List.getElem_reverse]
  -- Exact vertex list `vΓ` of length `Φ₁.length + Φ₂.length`: `nds₁.dropLast ++ nds₂.tail.reverse`!
  let vΓ (k : ℕ) : ℕ :=
    if h : k < Φ₁.length then nds₁[k]'(by omega)
    else nds₂[Φ₁.length + Φ₂.length - k]'(by omega)
  have hΓ_lab : ∀ k : Fin Γ.length,
      P.lab Γ[k] = some (vΓ k.1) ∧ P.lab (P.t0 Γ[k]) = some (vΓ ((k.1 + 1) % Γ.length)) := by
    intro k
    have hk_lt : k.1 < Φ₁.length + Φ₂.length := hΓ_len ▸ k.2
    by_cases h1k : k.1 < Φ₁.length
    · have hget : Γ[k] = inL2 (inL1 (Φ₁[k.1]'h1k) (hΦ₁_off _ (List.getElem_mem h1k)).1)
          (fun h => hSF1LR _ _ b₂ hb12 h.symm) := hgetL k.1 k.2 h1k
      have hlab1 := hΦ₁_lab ⟨k.1, h1k⟩; simp only [Fin.getElem_fin] at hlab1
      rw [hget, ht0L, hlabL, hlabL, hlab1.1, hlab1.2]
      refine ⟨by simp [vΓ, h1k], ?_⟩
      have hmod : (k.1 + 1) % Γ.length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      by_cases h1' : k.1 + 1 < Φ₁.length
      · simp [vΓ, h1']
      · simp only [vΓ, h1', ↓reduceDIte]
        congr 1
        exact (show nds₁[k.1 + 1]'(by omega) = nds₁[Φ₁.length]'(by omega) by congr 1; omega).trans
          (hnds₁_l.trans (hnds₂_l.symm.trans (by congr 1; omega)))
    · have hget : Γ[k] = inR2 (M₂.t0 (Φ₂[Φ₂.length - 1 - (k.1 - Φ₁.length)]'(by omega)))
          (fun h => (hΦ₂_off _ (List.getElem_mem _)).1 (h.trans (M₂.toMap.sameFace_t0 _).symm)) :=
        hgetR k.1 k.2 h1k
      have hlab2 := hΦ₂_lab ⟨Φ₂.length - 1 - (k.1 - Φ₁.length), by omega⟩; simp only [Fin.getElem_fin] at hlab2
      have ht0R : P.t0 Γ[k] = inR2 (Φ₂[Φ₂.length - 1 - (k.1 - Φ₁.length)]'(by omega))
          (hΦ₂_off _ (List.getElem_mem _)).1 := by
        rw [hget, Map.pasteFace_t0_R]; exact hinR2_ext _ _ _ _ (h2.1.t0_t0 _)
      rw [ht0R, hget, hlabR, hlabR, hlab2.2, hlab2.1]
      refine ⟨by simp only [vΓ, h1k, ↓reduceDIte]; congr 2; omega, ?_⟩
      by_cases hlast : k.1 + 1 = Γ.length
      · rw [hlast, Nat.mod_self]; simp only [vΓ, hΦ₁_pos, ↓reduceDIte]
        congr 1
        exact (show nds₂[Φ₂.length - 1 - (k.1 - Φ₁.length)]'(by omega) = nds₂[0]'(by omega) by congr 1; omega).trans
          (hnds₂_0.trans hnds₁_0.symm)
      · have hmod : (k.1 + 1) % Γ.length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hnot1 : ¬ (k.1 + 1 < Φ₁.length) := by omega
        rw [hmod]; simp only [vΓ, hnot1, ↓reduceDIte]; congr 2; omega
  have hvΓ_inj : ∀ a b : Fin Γ.length, vΓ a.1 = vΓ b.1 → a = b := by
    intro a b hab
    have ha_lt : a.1 < Φ₁.length + Φ₂.length := hΓ_len ▸ a.2
    have hb_lt : b.1 < Φ₁.length + Φ₂.length := hΓ_len ▸ b.2
    by_cases ha : a.1 < Φ₁.length <;> by_cases hb : b.1 < Φ₁.length
    · simp only [vΓ, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnds₁_nd).mp hab)
    · exfalso; simp only [vΓ, ha, hb, ↓reduceDIte] at hab
      have h1m : nds₁[a.1]'(by omega) ∈ nds₁ := List.getElem_mem _
      have h2m : nds₁[a.1]'(by omega) ∈ nds₂ := hab ▸ List.getElem_mem _
      rcases hinter _ h1m h2m with hX | hY
      · have ha0 : a.1 = 0 := (List.Nodup.getElem_inj_iff hnds₁_nd).mp (hX.trans hnds₁_0.symm)
        have hb0 : Φ₁.length + Φ₂.length - b.1 = 0 :=
          (List.Nodup.getElem_inj_iff hnds₂_nd).mp (hab.symm.trans (hX.trans hnds₂_0.symm))
        omega
      · have haL : a.1 = Φ₁.length := (List.Nodup.getElem_inj_iff hnds₁_nd).mp (hY.trans hnds₁_l.symm)
        omega
    · exfalso; simp only [vΓ, ha, hb, ↓reduceDIte] at hab
      have h1m : nds₂[Φ₁.length + Φ₂.length - a.1]'(by omega) ∈ nds₁ := hab ▸ List.getElem_mem _
      have h2m : nds₂[Φ₁.length + Φ₂.length - a.1]'(by omega) ∈ nds₂ := List.getElem_mem _
      rcases hinter _ h1m h2m with hX | hY
      · have ha0 : Φ₁.length + Φ₂.length - a.1 = 0 :=
          (List.Nodup.getElem_inj_iff hnds₂_nd).mp (hX.trans hnds₂_0.symm)
        omega
      · have hbL : b.1 = Φ₁.length :=
          (List.Nodup.getElem_inj_iff hnds₁_nd).mp (hab.symm.trans (hY.trans hnds₁_l.symm))
        omega
    · simp only [vΓ, ha, hb, ↓reduceDIte] at hab
      have heq := (List.Nodup.getElem_inj_iff hnds₂_nd).mp hab
      exact Fin.ext (by omega)
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab hsv
    have hlab_eq := (hΓ_lab a).1.symm.trans ((hP2_val.lab_eq_of_sameVertex hsv).trans (hΓ_lab b).1)
    exact hab (hvΓ_inj a b (Option.some.inj hlab_eq))
  · intro a b hab hse
    have ha_lt : a.1 < Φ₁.length + Φ₂.length := hΓ_len ▸ a.2
    have hb_lt : b.1 < Φ₁.length + Φ₂.length := hΓ_len ▸ b.2
    by_cases ha : a.1 < Φ₁.length <;> by_cases hb : b.1 < Φ₁.length
    · rw [Fin.getElem_fin, Fin.getElem_fin, hgetL a.1 a.2 ha, hgetL b.1 b.2 hb] at hse
      have ht2_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 (inL1 (Φ₁[a.1]'ha) (hΦ₁_off _ (List.getElem_mem ha)).1)) := by
        rw [Map.pasteFace_t2_L_out h1.1 hB.1 hL₁ hSb₁ _ _ (hΦ₁_off _ (List.getElem_mem ha)).2]
        exact fun h => hSF1LR _ _ b₂ hb12 h.symm
      have hse1 := (pasteFace_sameEdge_L hP1_val.1 h2.1 hL₂ hS₂ _ ht2_nb2 _).mp hse
      have hse0 := (pasteFace_sameEdge_L h1.1 hB.1 hL₁ hSb₁ _ (hΦ₁_off _ (List.getElem_mem ha)).2 _).mp hse1
      exact hΦ₁_edg ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Fin.ext (Fin.mk.inj h))) hse0
    · rw [Fin.getElem_fin, Fin.getElem_fin, hgetL a.1 a.2 ha, hgetR b.1 b.2 hb] at hse
      have ht2_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 (inL1 (Φ₁[a.1]'ha) (hΦ₁_off _ (List.getElem_mem ha)).1)) := by
        rw [Map.pasteFace_t2_L_out h1.1 hB.1 hL₁ hSb₁ _ _ (hΦ₁_off _ (List.getElem_mem ha)).2]
        exact fun h => hSF1LR _ _ b₂ hb12 h.symm
      exact pasteFace_not_sameEdge_LR hP1_val.1 h2.1 hL₂ hS₂ _ ht2_nb2 _ hse
    · rw [Fin.getElem_fin, Fin.getElem_fin, hgetR a.1 a.2 ha, hgetL b.1 b.2 hb] at hse
      have ht2_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 (inL1 (Φ₁[b.1]'hb) (hΦ₁_off _ (List.getElem_mem hb)).1)) := by
        rw [Map.pasteFace_t2_L_out h1.1 hB.1 hL₁ hSb₁ _ _ (hΦ₁_off _ (List.getElem_mem hb)).2]
        exact fun h => hSF1LR _ _ b₂ hb12 h.symm
      exact pasteFace_not_sameEdge_LR hP1_val.1 h2.1 hL₂ hS₂ _ ht2_nb2 _ hse.symm
    · rw [Fin.getElem_fin, Fin.getElem_fin, hgetR a.1 a.2 ha, hgetR b.1 b.2 hb] at hse
      have ht2_nx2 : ¬ M₂.SameFace x₂ (M₂.t2 (M₂.t0 (Φ₂[Φ₂.length - 1 - (a.1 - Φ₁.length)]'(by omega)))) := by
        rw [← h2.1.t0_t2]
        exact fun h => (hΦ₂_off _ (List.getElem_mem _)).2 (h.trans (M₂.toMap.sameFace_t0 _).symm)
      have hse2 := (pasteFace_sameEdge_R hP1_val.1 h2.1 hL₂ hS₂ _ ht2_nx2 _).mp hse
      have hse2' : M₂.SameEdge (Φ₂[Φ₂.length - 1 - (a.1 - Φ₁.length)]'(by omega))
          (Φ₂[Φ₂.length - 1 - (b.1 - Φ₁.length)]'(by omega)) :=
        (M₂.toMap.sameEdge_t0 _).trans (hse2.trans (M₂.toMap.sameEdge_t0 _).symm)
      exact hΦ₂_edg ⟨Φ₂.length - 1 - (a.1 - Φ₁.length), by omega⟩ ⟨Φ₂.length - 1 - (b.1 - Φ₁.length), by omega⟩
        (fun h => hab (Fin.ext (by have := Fin.mk.inj h; omega))) hse2'
  · intro k
    exact hP2_val.2.2 _ _ _ (hΓ_lab k).2 (hΓ_lab ⟨(k.1 + 1) % Γ.length, Nat.mod_lt _ (by omega)⟩).1
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hmem : ∀ idx (hidx : idx < Γ.length), vΓ idx ∈ nds₁ ∨ vΓ idx ∈ nds₂ := fun idx hidx => by
      by_cases h1i : idx < Φ₁.length
      · left; simp only [vΓ, h1i, ↓reduceDIte]; exact List.getElem_mem _
      · right; simp only [vΓ, h1i, ↓reduceDIte]; exact List.getElem_mem _
    exact ⟨⟨vΓ k, hmem k hk, (hΓ_lab ⟨k, hk⟩).1⟩,
      ⟨vΓ ((k + 1) % Γ.length), hmem _ (Nat.mod_lt _ (by omega)), (hΓ_lab ⟨k, hk⟩).2⟩⟩
  · intro v; constructor
    · rintro ⟨c, hc, hlc⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hv := Option.some.inj (hlc.symm.trans (hΓ_lab ⟨k, hk⟩).1)
      subst hv
      by_cases h1k : k < Φ₁.length
      · left; simp only [vΓ, h1k, ↓reduceDIte]; exact List.getElem_mem _
      · right; simp only [vΓ, h1k, ↓reduceDIte]; exact List.getElem_mem _
    · intro hv
      rcases hv with hv1 | hv2
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv1
        by_cases hjL : j < Φ₁.length
        · refine ⟨Γ[j]'(by omega), List.getElem_mem _, ?_⟩
          have hl := (hΓ_lab ⟨j, by omega⟩).1; simp only [Fin.getElem_fin] at hl
          rw [hl]; simp [vΓ, hjL]
        · have hj_eq : j = Φ₁.length := by omega
          subst hj_eq
          refine ⟨Γ[Φ₁.length]'(by omega), List.getElem_mem _, ?_⟩
          have hl := (hΓ_lab ⟨Φ₁.length, by omega⟩).1; simp only [Fin.getElem_fin] at hl
          rw [hl]; simp only [vΓ, lt_self_iff_false, ↓reduceDIte]
          congr 1
          exact (show nds₂[Φ₁.length + Φ₂.length - Φ₁.length]'(by omega) = nds₂[Φ₂.length]'(by omega) by congr 1; omega).trans
            (hnds₂_l.trans hnds₁_l.symm)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv2
        by_cases hj0 : j = 0
        · subst hj0
          refine ⟨Γ[0]'(by omega), List.getElem_mem _, ?_⟩
          have hl := (hΓ_lab ⟨0, by omega⟩).1; simp only [Fin.getElem_fin] at hl
          rw [hl]; simp only [vΓ, hΦ₁_pos, ↓reduceDIte, hnds₁_0, hnds₂_0]
        · refine ⟨Γ[Φ₁.length + Φ₂.length - j]'(by omega), List.getElem_mem _, ?_⟩
          have hl := (hΓ_lab ⟨Φ₁.length + Φ₂.length - j, by omega⟩).1; simp only [Fin.getElem_fin] at hl
          rw [hl]
          have hnot1 : ¬ (Φ₁.length + Φ₂.length - j < Φ₁.length) := by omega
          simp only [vΓ, hnot1, ↓reduceDIte]
          congr 2; omega
  · have hpref : (Γ.map fun c => (P.lab c).getD 0).take (Φ₁.length + 1) = nds₁ := by
      apply List.ext_getElem (by simp [hΓ_len, hnds₁_len]; omega)
      intro j hj1 hj2
      have hj_lt : j < Φ₁.length + 1 := by omega
      simp only [List.getElem_take, List.getElem_map]
      have hlj := (hΓ_lab ⟨j, by omega⟩).1; simp only [Fin.getElem_fin] at hlj
      rw [hlj, Option.getD_some]
      by_cases hj1' : j < Φ₁.length
      · simp [vΓ, hj1']
      · have hjeq : j = Φ₁.length := by omega
        subst hjeq
        simp only [vΓ, lt_self_iff_false, ↓reduceDIte]
        exact (show nds₂[Φ₁.length + Φ₂.length - Φ₁.length]'(by omega) = nds₂[Φ₂.length]'(by omega) by congr 1; omega).trans
          (hnds₂_l.trans hnds₁_l.symm)
    rw [← hpref]; exact List.take_sublist _ _
  · intro k
    refine ⟨Γ[k.1]'(by omega), List.getElem_mem _, ?_⟩
    rw [hgetL k.1 (by omega) k.2]; exact P.toMap.sameEdge_refl _
  · intro k
    refine ⟨Γ[Φ₁.length + (Φ₂.length - 1 - k.1)]'(by omega), List.getElem_mem _, ?_⟩
    rw [hgetR (Φ₁.length + (Φ₂.length - 1 - k.1)) (by omega) (by omega)]
    have hidx : Φ₂.length - 1 - (Φ₁.length + (Φ₂.length - 1 - k.1) - Φ₁.length) = k.1 := by omega
    have hfl : M₂.t0 (Φ₂[Φ₂.length - 1 - (Φ₁.length + (Φ₂.length - 1 - k.1) - Φ₁.length)]'(by omega)) = M₂.t0 Φ₂[k] := by
      congr 1; simp only [Fin.getElem_fin]; congr 1
    have ht0_off : ¬ M₂.SameFace x₂ (M₂.t0 Φ₂[k]) :=
      fun h => (hΦ₂_off _ (List.getElem_mem k.2)).1 (h.trans (M₂.toMap.sameFace_t0 _).symm)
    rw [hinR2_ext _ _ _ ht0_off hfl]
    have ht0R : P.t0 (inR2 Φ₂[k] (hΦ₂_off _ (List.getElem_mem k.2)).1) =
        inR2 (M₂.t0 Φ₂[k]) ht0_off :=
      Map.pasteFace_t0_R hP1_val.1 h2.1 hL₂ hS₂ Φ₂[k] _
    rw [← ht0R]; exact (P.toMap.sameEdge_t0 _).symm

end RefinedPlanarBandSec



section BuildRefinedPlanarBand

/-- Helper: retrieves `uX = inX[pX]` and `uY = inY[pY]` at their exact positions in
`[c0] ++ inX ++ [c1] ++ mid1 ++ [c2] ++ inY ++ [c3] ++ mid2`. -/
private lemma fourBlock_idx_get (c0 c1 c2 c3 : ℕ) (inX mid1 inY mid2 : List ℕ)
    (pX : Fin inX.length) (pY : Fin inY.length) :
    let vs := [c0] ++ inX ++ [c1] ++ mid1 ++ [c2] ++ inY ++ [c3] ++ mid2
    vs[1 + pX.1]'(by simp [vs]; omega) = inX[pX.1]'pX.2 ∧
    vs[1 + inX.length + 1 + mid1.length + 1 + pY.1]'(by simp [vs]; omega) = inY[pY.1]'pY.2 := by
  intro vs
  constructor
  · dsimp only [vs]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp)]
    simp
  · dsimp only [vs]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega

/-- Helper: boundary-index identity for `sphere_path_telescoping_color` with reference `k_ref = L - 1`. -/
private lemma normalized_arc_at_last (L idx₁ idx₂ k : ℕ)
    (h1 : idx₁ < idx₂) (h2 : idx₂ < L) (hk : k < L) :
    let base := (L - 1 + 1) % L
    let pos (x : ℕ) : ℕ := (x + L - base) % L
    xor (decide (pos idx₁ ≤ pos k)) (decide (pos idx₂ ≤ pos k)) = decide (idx₁ ≤ k ∧ k < idx₂) := by
  intro base pos
  have hbase : base = 0 := by dsimp only [base]; rw [show L - 1 + 1 = L by omega, Nat.mod_self]
  have hpos : ∀ x < L, pos x = x := fun x hx => by
    dsimp only [pos]; rw [hbase, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  rw [hpos idx₁ (by omega), hpos idx₂ h2, hpos k hk]
  by_cases h1k : idx₁ ≤ k <;> by_cases h2k : idx₂ ≤ k <;> simp [h1k, h2k] <;> omega

/-- Builds the separating 2-coloring on `P = paste (paste M₁ B) M₂` from already-traced chord paths
`Φ₁` in `M₁` and `Φ₂` in `M₂` joining `uX = inX[pX]` to `uY = inY[pY]`. -/
public theorem planarBand_twoPieceColor_aux
    {M₁ B M₂ : NodeMap} (h1 : M₁.IsValid) (hB : B.IsValid) (h2 : M₂.IsValid)
    (h1_chi : M₁.eulerChar = 2) (h2_chi : M₂.eulerChar = 2)
    {x₁ : Fin M₁.F} {b₁ b₂ f_op1 f_op2 : Fin B.F} {x₂ : Fin M₂.F}
    (hS₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁) (hSb₂ : B.IsSimpleFace b₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (_hb2_op1 : ¬ B.SameFace b₂ f_op1) (_hb2_op2 : ¬ B.SameFace b₂ f_op2) (hop12 : ¬ B.SameFace f_op1 f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hSb₂' : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsSimpleFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12))
    {c0 c1 c2 c3 : ℕ} {inX inG1 inY inG2 inR inL : List ℕ}
    (hskel_nd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup)
    (hl1 : M₁.faceLabs x₁ = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some)
    (hlb1 : B.faceLabs b₁ = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some)
    (hlb2 : B.faceLabs b₂ = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some)
    (hl2 : M₂.faceLabs x₂ = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some)
    (hlop1 : B.faceLabs f_op1 = ([c1] ++ inR ++ [c2] ++ inG1.reverse).map some)
    (hlop2 : B.faceLabs f_op2 = ([c3] ++ inL ++ [c0] ++ inG2.reverse).map some)
    (hB_disj12 : ∀ z₁ z₂, B.SameFace f_op1 z₁ → B.SameFace f_op2 z₂ → ¬ B.SameVertex z₁ z₂)
    (hB_cover : ∀ z : Fin B.F, B.SameFace b₁ z ∨ B.SameFace b₂ z ∨ B.SameFace f_op1 z ∨ B.SameFace f_op2 z)
    (pX : Fin inX.length) (pY : Fin inY.length)
    {Φ₁ : List (Fin M₁.F)} (hΦ₁_pos : 0 < Φ₁.length)
    (hΦ₁_off : ∀ c ∈ Φ₁, ¬ M₁.SameFace x₁ c ∧ ¬ M₁.SameFace x₁ (M₁.t2 c))
    (hΦ₁_edg : ∀ a b : Fin Φ₁.length, a ≠ b → ¬ M₁.SameEdge Φ₁[a] Φ₁[b])
    (hΦ₁_vnd : ∀ a b : Fin Φ₁.length, a ≠ b → ¬ M₁.SameVertex Φ₁[a] Φ₁[b])
    (hΦ₁_vlast : ∀ a : Fin Φ₁.length, ¬ M₁.SameVertex Φ₁[a] (M₁.t0 (Φ₁[Φ₁.length - 1]'(by omega))))
    (hΦ₁_link : ∀ a : Fin Φ₁.length, ∀ ha : a.1 + 1 < Φ₁.length, M₁.SameVertex (M₁.t0 Φ₁[a]) (Φ₁[a.1 + 1]'ha))
    (hΦ₁_lab0 : M₁.lab (Φ₁[0]'hΦ₁_pos) = some (inX[pX.1]'pX.2))
    (hΦ₁_labl : M₁.lab (M₁.t0 (Φ₁[Φ₁.length - 1]'(by omega))) = some (inY[pY.1]'pY.2))
    {Φ₂ : List (Fin M₂.F)} (hΦ₂_pos : 0 < Φ₂.length)
    (hΦ₂_off : ∀ c ∈ Φ₂, ¬ M₂.SameFace x₂ c ∧ ¬ M₂.SameFace x₂ (M₂.t2 c))
    (hΦ₂_edg : ∀ a b : Fin Φ₂.length, a ≠ b → ¬ M₂.SameEdge Φ₂[a] Φ₂[b])
    (hΦ₂_vnd : ∀ a b : Fin Φ₂.length, a ≠ b → ¬ M₂.SameVertex Φ₂[a] Φ₂[b])
    (hΦ₂_vlast : ∀ a : Fin Φ₂.length, ¬ M₂.SameVertex Φ₂[a] (M₂.t0 (Φ₂[Φ₂.length - 1]'(by omega))))
    (hΦ₂_link : ∀ a : Fin Φ₂.length, ∀ ha : a.1 + 1 < Φ₂.length, M₂.SameVertex (M₂.t0 Φ₂[a]) (Φ₂[a.1 + 1]'ha))
    (hΦ₂_lab0 : M₂.lab (Φ₂[0]'hΦ₂_pos) = some (inX[pX.1]'pX.2))
    (hΦ₂_labl : M₂.lab (M₂.t0 (Φ₂[Φ₂.length - 1]'(by omega))) = some (inY[pY.1]'pY.2))
    (hop1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op1 hb1_op1))
    (hop2_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op2 hb1_op2)) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let P := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let f_open₁ := inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2
    let f_open₂ := inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2
    let Γ := twoPieceCycleFlags h1 hB h2 hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ Φ₁ (fun c hc => (hΦ₁_off c hc).1) Φ₂ (fun c hc => (hΦ₂_off c hc).1)
    ∃ col : Fin P.F → Bool,
      col f_open₁ = true ∧ col f_open₂ = false ∧
      (∀ a b : Fin P.F, P.SameFaceSide Γ a b → col a = col b) := by
  classical
  intro P₁ inR1 b₂' P inL2 f_open₁ f_open₂ Γ
  let Φ₂_rev : List (Fin M₂.F) := Φ₂.reverse.map M₂.t0
  let vo := [c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2
  let vr := [c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL
  have hL1_len : M₁.faceLength x₁ = vo.length := by
    have h := congrArg List.length hl1; simpa [NodeMap.faceLabs, Map.faceFlags, vo] using h
  have hL2_len : M₂.faceLength x₂ = vr.length := by
    have h := congrArg List.length hl2; simpa [NodeMap.faceLabs, Map.faceFlags, vr] using h
  have hLb2_eq : B.faceLength b₂ = M₂.faceLength x₂ := by
    have h1' := congrArg List.length hlb2; have h2' := congrArg List.length hl2
    simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn] at h1' h2'
    exact h1'.trans h2'.symm
  let idx₁_o : Fin (M₁.faceLength x₁) := ⟨1 + pX.1, by rw [hL1_len]; simp [vo]; omega⟩
  let idx₂_o : Fin (M₁.faceLength x₁) := ⟨1 + inX.length + 1 + inG1.length + 1 + pY.1, by rw [hL1_len]; simp [vo]; omega⟩
  let idx₁_r : Fin (M₂.faceLength x₂) := ⟨1 + pX.1, by rw [hL2_len]; simp [vr]; omega⟩
  let idx₂_r : Fin (M₂.faceLength x₂) := ⟨1 + inX.length + 1 + inR.length + 1 + pY.1, by rw [hL2_len]; simp [vr]; omega⟩
  have h1_uX_lab : M₁.lab (M₁.faceStep^[idx₁_o.1] x₁) = some (inX[pX.1]'pX.2) := by
    rw [(faceStep_lab_and_t0 h1 hl1 idx₁_o).1]; exact congrArg some (fourBlock_idx_get c0 c1 c2 c3 inX inG1 inY inG2 pX pY).1
  have h1_uY_lab : M₁.lab (M₁.faceStep^[idx₂_o.1] x₁) = some (inY[pY.1]'pY.2) := by
    rw [(faceStep_lab_and_t0 h1 hl1 idx₂_o).1]; exact congrArg some (fourBlock_idx_get c0 c1 c2 c3 inX inG1 inY inG2 pX pY).2
  have h2_uX_lab : M₂.lab (M₂.faceStep^[idx₁_r.1] x₂) = some (inX[pX.1]'pX.2) := by
    rw [(faceStep_lab_and_t0 h2 hl2 idx₁_r).1]; exact congrArg some (fourBlock_idx_get c0 c1 c2 c3 inX inR inY inL pX pY).1
  have h2_uY_lab : M₂.lab (M₂.faceStep^[idx₂_r.1] x₂) = some (inY[pY.1]'pY.2) := by
    rw [(faceStep_lab_and_t0 h2 hl2 idx₂_r).1]; exact congrArg some (fourBlock_idx_get c0 c1 c2 c3 inX inR inY inL pX pY).2
  let k_ref₁ : Fin (M₁.faceLength x₁) := ⟨M₁.faceLength x₁ - 1, by have := h1.1.faceLength_pos x₁; omega⟩
  obtain ⟨col₁, h1_t0, h1_t1, h1_t2, _, h1_bdry⟩ := sphere_path_telescoping_color h1.1 h1_chi hS₁ k_ref₁
    Φ₁.length Φ₁ idx₁_o idx₂_o rfl hΦ₁_pos hΦ₁_off hΦ₁_vnd hΦ₁_vlast hΦ₁_edg hΦ₁_link
    (h1.2.2 _ _ _ hΦ₁_lab0 h1_uX_lab) (h1.2.2 _ _ _ hΦ₁_labl h1_uY_lab)
  let k_ref₂ : Fin (M₂.faceLength x₂) := ⟨M₂.faceLength x₂ - 1, by have := h2.1.faceLength_pos x₂; omega⟩
  obtain ⟨col₂, h2_t0, h2_t1, h2_t2, _, h2_bdry⟩ := sphere_path_telescoping_color h2.1 h2_chi hS₂ k_ref₂
    Φ₂.length Φ₂ idx₁_r idx₂_r rfl hΦ₂_pos hΦ₂_off hΦ₂_vnd hΦ₂_vlast hΦ₂_edg hΦ₂_link
    (h2.2.2 _ _ _ hΦ₂_lab0 h2_uX_lab) (h2.2.2 _ _ _ hΦ₂_labl h2_uY_lab)
  have h1_bdry' : ∀ k : Fin (M₁.faceLength x₁),
      col₁ (M₁.t2 (M₁.faceStep^[k.1] x₁)) = decide (idx₁_o.1 ≤ k.1 ∧ k.1 < idx₂_o.1) := fun k =>
    (h1_bdry k).trans (normalized_arc_at_last _ idx₁_o.1 idx₂_o.1 k.1 (by dsimp only [idx₁_o, idx₂_o]; omega) idx₂_o.2 k.2)
  have h2_bdry' : ∀ k' : Fin (M₂.faceLength x₂),
      col₂ (M₂.t2 (M₂.faceStep^[k'.1] x₂)) = decide (idx₁_r.1 ≤ k'.1 ∧ k'.1 < idx₂_r.1) := fun k' =>
    (h2_bdry k').trans (normalized_arc_at_last _ idx₁_r.1 idx₂_r.1 k'.1 (by dsimp only [idx₁_r, idx₂_r]; omega) idx₂_r.2 k'.2)
  let colB : Fin B.F → Bool := fun z => @decide (B.SameFace f_op1 z) (Classical.propDecidable _)
  have hseam := planarSeamColor_aux hB hskel_nd hSb₁ hSb₂ hop12 hlb1 hlb2 hlop1 hlop2 hB_cover pX pY
  have hΦ₂_rev_off : ∀ c ∈ Φ₂_rev, ¬ M₂.SameFace x₂ c := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact fun h => (hΦ₂_off d (List.mem_reverse.mp hd)).1 (h.trans (M₂.toMap.sameFace_t0 d).symm)
  obtain ⟨colP, _, hcolP_R1, _, hcolP_sfs⟩ := doublePaste_sameFaceSide_color h1.1 hB.1 h2.1
    hS₁ hSb₁ hSb₂ hS₂ hb12 hL₁ hL₂ hSb₂'
    (fun c hc => (hΦ₁_off c hc).1) hΦ₂_rev_off col₁ colB col₂
    h1_t0 h1_t1
    (fun z => by dsimp only [colB]; exact decide_eq_decide.mpr ⟨fun h => h.trans (B.toMap.sameFace_t0 z).symm, fun h => h.trans (B.toMap.sameFace_t0 z)⟩)
    (fun z => by dsimp only [colB]; exact decide_eq_decide.mpr ⟨fun h => h.trans (B.toMap.sameFace_t1 z).symm, fun h => h.trans (B.toMap.sameFace_t1 z)⟩)
    h2_t0 h2_t1 h1_t2
    (fun z hz1 hz2 hzt1 hzt2 => by
      dsimp only [colB]; refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
      · rcases hB_cover z with ho | hr | h1' | h2'
        · exact (hz1 ho).elim
        · exact (hz2 hr).elim
        · exact h1'
        · exact (hB_disj12 _ _ h h2' (B.toMap.sameVertex_t2 z).symm).elim
      · rcases hB_cover (B.t2 z) with ho | hr | h1' | h2'
        · exact (hzt1 ho).elim
        · exact (hzt2 hr).elim
        · exact h1'
        · exact (hB_disj12 _ _ h h2' (B.toMap.sameVertex_t2 z)).elim)
    (fun z hz hzt hmiss => h2_t2 z hz hzt fun d hd hse =>
      hmiss (M₂.t0 d) (List.mem_map_of_mem (List.mem_reverse.mpr hd)) (hse.trans (M₂.toMap.sameEdge_t0 d)))
    (fun k => by
      dsimp only
      rw [h1_bdry' k]
      have hs1 := hseam.1 ⟨k.1, hL₁ ▸ k.2⟩
      exact ⟨fun k' hse => by rw [h2_bdry' k']; exact hs1.1 ⟨k'.1, hLb2_eq.symm ▸ k'.2⟩ hse,
        fun hnr => hs1.2 hnr⟩)
    (fun k' hno => by rw [h2_bdry' k']; exact hseam.2 ⟨k'.1, hLb2_eq.symm ▸ k'.2⟩ hno)
  refine ⟨colP, ?_, ?_, hcolP_sfs⟩
  · rw [hcolP_R1]; exact decide_eq_true (B.toMap.sameFace_refl f_op1)
  · rw [hcolP_R1]; exact decide_eq_false hop12

/-- Traces a single simple path `P` in `(M, cs, refs)` from `uX` to `uY`, returning its chord list
`Φ` and nodup node list `nds` with exact endpoints and off-face invariants. -/
public theorem traceOnePiecePath_aux {G : Graph} {V_p E_p : Set ℕ}
    {M : NodeMap} (hM : M.IsValid) {cs : List Cell}
    (refs : ∀ i : Fin cs.length, CellRefinement M cs[i])
    (h_edges : ∀ c ∈ cs, ∀ e ∈ c.edges, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (h_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) → ∃ i : Fin cs.length, e ∈ cs[i].edges ∧ ∀ i' : Fin cs.length, e ∈ cs[i'].edges → i' = i)
    (h_cov_E : ∀ e ∈ E_p, ∃ c ∈ cs, e ∈ c.edges)
    (h_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (h_sh : ∀ i j : Fin cs.length, i ≠ j → ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    (h_cd : ∀ i j : Fin cs.length, i ≠ j → ∀ a ∈ cs[i].ports, ∀ b ∈ cs[i].ports, a ≠ b →
      ∀ a' ∈ cs[j].ports, ∀ b' ∈ cs[j].ports, a' ≠ b' → ¬ M.SameEdge ((refs i).chord a b) ((refs j).chord a' b'))
    (hV_lt : ∀ v ∈ V_p, v < G.n) (hE_lt : ∀ e ∈ E_p, e < G.m)
    {P : Path} {uX uY : ℕ}
    (hP : P.IsPathIn G V_p E_p) (hP_len : 2 ≤ P.verts.length)
    (hP_f : P.first = uX) (hP_l : P.last = uY)
    (huX_node : M.IsNode uX) (huY_node : M.IsNode uY) :
    ∃ (Φ : List (Fin M.F)) (nds : List ℕ) (hΦ : 0 < Φ.length) (hlen : nds.length = Φ.length + 1),
      nds.Nodup ∧
      nds[0]'(by omega) = uX ∧ nds[Φ.length]'(by omega) = uY ∧
      (∀ v, v ∈ nds ↔ v ∈ P.verts ∧ M.IsNode v) ∧
      (∀ k : Fin Φ.length,
        M.lab Φ[k] = some (nds[k.1]'(by omega)) ∧
        M.lab (M.t0 Φ[k]) = some (nds[k.1 + 1]'(by omega)) ∧
        ∃ i : Fin cs.length, ∃ ha : nds[k.1]'(by omega) ∈ cs[i].ports,
          ∃ hb : nds[k.1 + 1]'(by omega) ∈ cs[i].ports,
          Φ[k] = (refs i).chord (nds[k.1]'(by omega)) (nds[k.1 + 1]'(by omega))) ∧
      (∀ a b : Fin Φ.length, a ≠ b → ¬ M.SameVertex Φ[a] Φ[b]) ∧
      (∀ a : Fin Φ.length, ¬ M.SameVertex Φ[a] (M.t0 (Φ[Φ.length - 1]'(by omega)))) ∧
      (∀ a b : Fin Φ.length, a ≠ b → ¬ M.SameEdge Φ[a] Φ[b]) ∧
      (∀ a : Fin Φ.length, ∀ ha : a.1 + 1 < Φ.length, M.SameVertex (M.t0 Φ[a]) (Φ[a.1 + 1]'ha)) ∧
      nds.Sublist P.verts ∧
      (∀ (p q : ℕ) (hp : p < q) (hq : q < P.verts.length),
        M.IsNode (P.verts[p]'(by omega)) → M.IsNode (P.verts[q]'hq) →
        (∀ t (ht : p < t) (htq : t < q), ¬ M.IsNode (P.verts[t]'(by omega))) →
        ∀ (i : Fin cs.length), P.edges[p]'(by have := hP.2.2.1; omega) ∈ cs[i].edges →
          P.verts[p]'(by omega) ∈ cs[i].ports ∧ P.verts[q]'hq ∈ cs[i].ports ∧
          ∃ k : Fin Φ.length, Φ[k] = (refs i).chord (P.verts[p]'(by omega)) (P.verts[q]'hq)) := by
  have hP_inG : P.IsPathIn G {v | v < G.n} {e | e < G.m} :=
    ⟨hP.1, hP.2.1, hP.2.2.1, fun v hv => hV_lt v (hP.2.2.2.1 v hv),
      fun q => ⟨(hP.2.2.2.2 q).1, hE_lt _ (hP.2.2.2.2 q).2.1, (hP.2.2.2.2 q).2.2⟩⟩
  have hP_E : ∀ e ∈ P.edges, ∃ c ∈ cs, e ∈ c.edges := fun e he => by
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp he
    exact h_cov_E _ (hP.2.2.2.2 ⟨q, hq⟩).2.1
  obtain ⟨Φ, nds, hΦ_pos, hnds_len, hnds_nd, hnds_h, hnds_g, hnds_iff,
      hΦ_spec, hΦ_vnd, hΦ_vlast, hΦ_edg, hΦ_link, hnds_sub, hseg_match⟩ :=
    traceSimplePath_in_cells hM refs h_edges h_cov h_np h_sh h_cd
      hP_inG hP_len (hP_f.symm ▸ huX_node) (hP_l.symm ▸ huY_node) hP_E
  have hnds_0 : nds[0]'(by omega) = uX := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < nds.length)] at hnds_h
    exact (Option.some.inj hnds_h).trans hP_f
  have hnds_l : nds[Φ.length]'(by omega) = uY := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : nds.length - 1 < nds.length)] at hnds_g
    exact (show nds[Φ.length]'(by omega) = nds[nds.length - 1]'(by omega) by congr 1; omega).trans
      ((Option.some.inj hnds_g).trans hP_l)
  exact ⟨Φ, nds, hΦ_pos, hnds_len, hnds_nd, hnds_0, hnds_l, hnds_iff,
    fun k => let ⟨h1, h2, i, _, ha, hb, hch⟩ := hΦ_spec k; ⟨h1, h2, i, ha, hb, hch⟩,
    hΦ_vnd, hΦ_vlast, hΦ_edg, hΦ_link, hnds_sub, hseg_match⟩

@[expose] public def cellRefCast {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement M c₂) :
    CellRefinement M c₁ :=
  h ▸ cr

public theorem cellRefCast_faceA {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement M c₂) :
    (cellRefCast h cr).faceA = cr.faceA := by subst h; rfl

public theorem cellRefCast_faceB {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement M c₂) :
    (cellRefCast h cr).faceB = cr.faceB := by subst h; rfl

public theorem cellRefCast_chord {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement M c₂) (u v : ℕ) :
    (cellRefCast h cr).chord u v = cr.chord u v := by subst h; rfl

public theorem pasteSimpleFace_appearsAround_L_aux {A C : NodeMap} (hA : A.IsValid) (hC : C.IsValid)
    {xA : Fin A.F} {xC : Fin C.F} (hSC : C.IsSimpleFace xC) (hL : A.faceLength xA = C.faceLength xC)
    {f : Fin A.F} (hf : ¬ A.SameFace xA f) {ps : List ℕ} (happ : A.AppearsAround f ps) :
    (A.pasteSimpleFace C xA xC hA.1 hC.1 hL hSC).AppearsAround
      (Map.pasteInL A.toMap C.toMap xA xC hA.1 hC.1 hL hSC f hf) ps := by
  obtain ⟨r0, hsf, pos, hsm, hlt, hlab⟩ := happ
  have hr0 : ¬ A.SameFace xA r0 := fun h => hf (h.trans hsf.symm)
  have hiter : ∀ k, (A.pasteSimpleFace C xA xC hA.1 hC.1 hL hSC).faceStep^[k]
      (Map.pasteInL A.toMap C.toMap xA xC hA.1 hC.1 hL hSC r0 hr0) =
      Map.pasteInL A.toMap C.toMap xA xC hA.1 hC.1 hL hSC (A.faceStep^[k] r0)
        (fun h => hr0 (h.trans (A.toMap.sameFace_faceStep_iterate r0 k).symm)) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Map.pasteFace_faceStep_L]
      have hstep_eq : A.faceStep (A.faceStep^[k] r0) = A.faceStep^[k + 1] r0 :=
        (Function.iterate_succ_apply' A.faceStep k r0).symm
      have hsub_eq : (⟨A.faceStep (A.faceStep^[k] r0),
          fun h => hr0 (h.trans ((A.toMap.sameFace_faceStep_iterate r0 k).trans (A.toMap.sameFace_faceStep _)).symm)⟩ :
          {z : Fin A.F // ¬ A.SameFace xA z}) =
          ⟨A.faceStep^[k + 1] r0, fun h => hr0 (h.trans (A.toMap.sameFace_faceStep_iterate r0 (k + 1)).symm)⟩ :=
        Subtype.ext hstep_eq
      exact congrArg (fun p : {z : Fin A.F // ¬ A.SameFace xA z} =>
        Map.pasteInL A.toMap C.toMap xA xC hA.1 hC.1 hL hSC p.1 p.2) hsub_eq
  refine ⟨Map.pasteInL A.toMap C.toMap xA xC hA.1 hC.1 hL hSC r0 hr0,
    ((pasteFace_sameFace_characterization hA.1 hC.1 hL hSC).1 f hf r0 hr0).mpr hsf, pos, hsm,
    fun i => (Map.pasteFace_faceLength_L hA.1 hC.1 hL hSC r0 hr0).symm ▸ hlt i, fun i => ?_⟩
  rw [hiter (pos i)]; simp [Map.pasteInL_eq, hlab i]

public theorem doublePaste_openings_disj_aux {M₁ B M₂ : NodeMap}
    (h1 : M₁.IsValid) (hB : B.IsValid) (h2 : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ f_op1 f_op2 : Fin B.F} {x₂ : Fin M₂.F}
    (hS₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hSb₂' : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsSimpleFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12))
    (hop1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op1 hb1_op1))
    (hop2_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op2 hb1_op2))
    (hB_disj12 : ∀ z₁ z₂, B.SameFace f_op1 z₁ → B.SameFace f_op2 z₂ → ¬ B.SameVertex z₁ z₂) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let P := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    ∀ z₁ z₂, P.SameFace (inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2) z₁ →
      P.SameFace (inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2) z₂ → ¬ P.SameVertex z₁ z₂ := by
  intro P₁ inR1 b₂' P inL2 z₁ z₂ hz1 hz2 hsv
  let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
  let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
  obtain ⟨_, hP1_SFR, hP1_SFLR⟩ := pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁
  obtain ⟨hP2_SFL, _, hP2_SFLR⟩ := pasteFace_sameFace_characterization hP1_val.1 h2.1 hL₂ hS₂
  obtain ⟨_, hSVR1, _⟩ := pasteFace_sameVertex_characterization h1.1 hB.1 hL₁ hS₁ hSb₁
  obtain ⟨hSVL2, _, _⟩ := pasteFace_sameVertex_characterization hP1_val.1 h2.1 hL₂ hSb₂' hS₂
  have hmemR : ∀ (f : Fin B.F) (hf : ¬ B.SameFace b₁ f) (w : Fin P₁.F), P₁.SameFace (inR1 f hf) w →
      ∃ (u : Fin B.F) (hu : ¬ B.SameFace b₁ u), B.SameFace f u ∧ w = inR1 u hu := by
    intro f hf w hw
    rcases he : Map.pasteEquiv M₁.toMap B.toMap x₁ b₁ w with p | p
    · have hw' : w = inL1 p.1 p.2 := by dsimp only [inL1]; rw [Map.pasteInL_eq, ← he, Equiv.symm_apply_apply]
      rw [hw'] at hw; exact absurd hw.symm (hP1_SFLR p.1 p.2 f hf)
    · have hw' : w = inR1 p.1 p.2 := by dsimp only [inR1]; rw [Map.pasteInR_eq, ← he, Equiv.symm_apply_apply]
      rw [hw'] at hw; exact ⟨p.1, p.2, (hP1_SFR f hf p.1 p.2).mp hw, hw'⟩
  have hmemL : ∀ (f : Fin P₁.F) (hf : ¬ P₁.SameFace b₂' f) (z : Fin P.F), P.SameFace (inL2 f hf) z →
      ∃ (w : Fin P₁.F) (hw : ¬ P₁.SameFace b₂' w), P₁.SameFace f w ∧ z = inL2 w hw := by
    intro f hf z hz
    rcases he : Map.pasteEquiv P₁.toMap M₂.toMap b₂' x₂ z with p | p
    · have hz' : z = inL2 p.1 p.2 := by dsimp only [inL2]; rw [Map.pasteInL_eq, ← he, Equiv.symm_apply_apply]
      rw [hz'] at hz; exact ⟨p.1, p.2, (hP2_SFL f hf p.1 p.2).mp hz, hz'⟩
    · have hz' : z = inR2 p.1 p.2 := by dsimp only [inR2]; rw [Map.pasteInR_eq, ← he, Equiv.symm_apply_apply]
      rw [hz'] at hz; exact absurd hz (hP2_SFLR f hf p.1 p.2)
  obtain ⟨w₁, hw₁, hsf1, rfl⟩ := hmemL _ hop1_ne_b2 z₁ hz1
  obtain ⟨w₂, hw₂, hsf2, rfl⟩ := hmemL _ hop2_ne_b2 z₂ hz2
  obtain ⟨u₁, hu₁, hsf1', rfl⟩ := hmemR f_op1 hb1_op1 w₁ hsf1
  obtain ⟨u₂, hu₂, hsf2', rfl⟩ := hmemR f_op2 hb1_op2 w₂ hsf2
  exact hB_disj12 u₁ u₂ hsf1' hsf2' ((hSVR1 u₁ hu₁ u₂ hu₂).mp ((hSVL2 _ hw₁ _ hw₂).mp hsv))

end BuildRefinedPlanarBand

end MinorDecomp
