module

public import MinorDecomp.Maps.BaseOps
import Mathlib.Algebra.BigOperators.Fin
public import MinorDecomp.Maps.ContractEdge
import MinorDecomp.Wram.FastArithHook

/-!
# Labeled leaf insertion and contraction of internally disjoint paths

This file provides two combinatorial map operations used to turn a surface dissection map into the
`BaseMap` of an almost embedding:

1. `BaseMap.addLabeledLeaf M x v`: inserts a new degree-1 vertex labeled `some v` (when
   `¬ M.IsNode v`) joined to corner `x` by a non-real edge. Preserves `BaseMap.IsValid`,
   `eulerChar`, `BaseAdj`, face distinctness, and `NodeMap.AppearsAround` on *every* face of `M`
   (including the face of `x`). Iterated as `BaseMap.addLabeledLeaves`.
2. `NodeMap.contractDisjointPaths`: contracts a list of internally vertex-disjoint paths in a
   minimum-degree-2 `NodeMap` (whose internal vertices are unlabeled and whose contracted edges
   avoid a designated family of faces) down to single edges and marks them real, preserving
   `BaseMap.IsValid`, `eulerChar`, labeled nodes, face distinctness, and `NodeMap.AppearsAround` on
   all designated faces.
-/

namespace MinorDecomp

public section

/-! ## 1. Inserting a labeled leaf vertex (`BaseMap.addLabeledLeaf`) -/

namespace BaseMap

/-- Add a new degree-1 vertex labeled `some v` inside the face of `x`, joined to corner `x` by a
non-real edge. -/
abbrev addLabeledLeaf (M : BaseMap) (x : Fin M.F) (v : ℕ) : BaseMap where
  toMap := M.toMap.addLeaf x
  lab z :=
    if h : z.1 < M.F then M.lab ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
    else some v
  real z := if h : z.1 < M.F then M.real ⟨z.1, h⟩ else false

section AddLabeledLeaf

variable {M : BaseMap} {x : Fin M.F} {v : ℕ}

theorem addLabeledLeaf_isValid (hM : M.IsValid) (hv : ¬ M.IsNode v) :
    (M.addLabeledLeaf x v).IsValid := by
  have hC := hM.isClosed
  have hlab_old : ∀ u : Fin M.F, (M.addLabeledLeaf x v).lab (M.toMap.oldFlag u) = M.lab u :=
    fun u => by simp [Map.oldFlag, u.2]
  have hreal_old : ∀ u : Fin M.F, (M.addLabeledLeaf x v).real (M.toMap.oldFlag u) = M.real u :=
    fun u => by simp [Map.oldFlag, u.2]
  have hlab0 : (M.addLabeledLeaf x v).lab M.toMap.newFlag0 = M.lab x := by
    simp [Map.newFlag0]
  have hlab1 : (M.addLabeledLeaf x v).lab M.toMap.newFlag1 = some v := by
    simp [Map.newFlag1]
  have hlab2 : (M.addLabeledLeaf x v).lab M.toMap.newFlag2 = M.lab x := by
    simp [Map.newFlag2]
  have hlab3 : (M.addLabeledLeaf x v).lab M.toMap.newFlag3 = some v := by
    simp [Map.newFlag3]
  have hsv_old_or_new : ∀ z : Fin (M.addLabeledLeaf x v).F, ∀ w : ℕ,
      (M.addLabeledLeaf x v).lab z = some w →
      (w = v ∧ (M.addLabeledLeaf x v).SameVertex z M.toMap.newFlag1) ∨
      (∃ u : Fin M.F, M.lab u = some w ∧ (M.addLabeledLeaf x v).SameVertex z (M.toMap.oldFlag u)) := by
    intro z w hz
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [hlab_old] at hz; exact Or.inr ⟨u, hz, Map.sameVertex_refl _ _⟩
    · rw [hlab0] at hz
      refine Or.inr ⟨x, hz, (Map.sameVertex_t1 (M.toMap.addLeaf x) M.toMap.newFlag0).trans ?_⟩
      rw [show (M.toMap.addLeaf x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by
        simp [Map.addLeaf, Map.newFlag0]]
    · rw [hlab1] at hz; exact Or.inl ⟨(Option.some.inj hz).symm, Map.sameVertex_refl _ _⟩
    · rw [hlab2] at hz
      refine Or.inr ⟨M.t1 x, by rw [hM.lab_t1, hz],
        (Map.sameVertex_t1 (M.toMap.addLeaf x) M.toMap.newFlag2).trans ?_⟩
      rw [show (M.toMap.addLeaf x).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) by
        simp [Map.addLeaf, Map.newFlag2]]
    · rw [hlab3] at hz
      refine Or.inl ⟨(Option.some.inj hz).symm,
        (Map.sameVertex_t1 (M.toMap.addLeaf x) M.toMap.newFlag3).trans ?_⟩
      rw [show (M.toMap.addLeaf x).t1 M.toMap.newFlag3 = M.toMap.newFlag1 by
        simp [Map.addLeaf, Map.newFlag3]]
  have hbase := addLeaf_isValid (x := x) hM
  refine ⟨⟨hbase.1.1, ?_, ?_⟩, hbase.2.1, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_⟩
    · rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst u
          rw [show (M.addLabeledLeaf x v).t1 (M.toMap.oldFlag x) = M.toMap.newFlag0 by
            simp [Map.addLeaf, Map.oldFlag, x.2], hlab0, hlab_old]
        · by_cases h2 : u = M.t1 x
          · subst h2
            rw [show (M.addLabeledLeaf x v).t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag2 by
              simp [Map.addLeaf, Map.oldFlag, (M.t1 x).2, hC.t1_ne x], hlab2, hlab_old, hM.lab_t1]
          · rw [show (M.addLabeledLeaf x v).t1 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t1 u) by
              simp [Map.addLeaf, Map.oldFlag, u.2, h1, h2], hlab_old, hlab_old, hM.lab_t1]
      · rw [show (M.addLabeledLeaf x v).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by
          simp [Map.addLeaf, Map.newFlag0], hlab_old, hlab0]
      · rw [show (M.addLabeledLeaf x v).t1 M.toMap.newFlag1 = M.toMap.newFlag3 by
          simp [Map.addLeaf, Map.newFlag1], hlab3, hlab1]
      · rw [show (M.addLabeledLeaf x v).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) by
          simp [Map.addLeaf, Map.newFlag2], hlab_old, hM.lab_t1, hlab2]
      · rw [show (M.addLabeledLeaf x v).t1 M.toMap.newFlag3 = M.toMap.newFlag1 by
          simp [Map.addLeaf, Map.newFlag3], hlab1, hlab3]
    · rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change (M.addLabeledLeaf x v).lab (M.toMap.extT2 (M.toMap.oldFlag u)) = _
        rw [Map.extT2_old, hlab_old, hlab_old, hM.lab_t2]
      · change (M.addLabeledLeaf x v).lab (M.toMap.extT2 M.toMap.newFlag0) = _
        rw [Map.extT2_new0, hlab2, hlab0]
      · change (M.addLabeledLeaf x v).lab (M.toMap.extT2 M.toMap.newFlag1) = _
        rw [Map.extT2_new1, hlab3, hlab1]
      · change (M.addLabeledLeaf x v).lab (M.toMap.extT2 M.toMap.newFlag2) = _
        rw [Map.extT2_new2, hlab0, hlab2]
      · change (M.addLabeledLeaf x v).lab (M.toMap.extT2 M.toMap.newFlag3) = _
        rw [Map.extT2_new3, hlab1, hlab3]
  · intro a b w ha hb
    rcases hsv_old_or_new a w ha with ⟨rfl, ha1⟩ | ⟨u, hu, hau⟩ <;>
    rcases hsv_old_or_new b w hb with ⟨hw, hb1⟩ | ⟨u', hu', hbu'⟩
    · exact ha1.trans hb1.symm
    · exact absurd ⟨u', hu'⟩ hv
    · exact absurd ⟨u, hw ▸ hu⟩ hv
    · exact hau.trans (((Map.sameVertex_addLeaf_old_iff hC x).mpr (hM.1.2.2 u u' w hu hu')).trans hbu'.symm)
  · intro z hz
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [hreal_old] at hz
      have h0 : (M.addLabeledLeaf x v).t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) :=
        M.toMap.extT0_old u
      rw [h0, hlab_old, hlab_old]
      exact hM.2.2.1 u hz
    all_goals simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at hz
  · intro a b ha hb hpair
    rcases M.toMap.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rcases M.toMap.cases_add4 b with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [hreal_old] at ha hb
        have h0u : (M.addLabeledLeaf x v).t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) :=
          M.toMap.extT0_old u
        have h0w : (M.addLabeledLeaf x v).t0 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t0 w) :=
          M.toMap.extT0_old w
        rw [h0u, h0w, hlab_old, hlab_old, hlab_old, hlab_old] at hpair
        have hse := hM.2.2.2 u w ha hb hpair
        exact hbase.2.2.2 (M.toMap.oldFlag u) (M.toMap.oldFlag w)
          (by simpa [addLeaf, Map.oldFlag, u.2] using ha)
          (by simpa [addLeaf, Map.oldFlag, w.2] using hb)
          (by
            have h0u' : (M.addLeaf x).t0 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t0 u) :=
              M.toMap.extT0_old u
            have h0w' : (M.addLeaf x).t0 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t0 w) :=
              M.toMap.extT0_old w
            rw [h0u', h0w']
            simpa [addLeaf, Map.oldFlag, u.2, w.2, (M.t0 u).2, (M.t0 w).2] using hpair)
      all_goals simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at hb
    all_goals simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at ha

theorem addLabeledLeaf_isNode_iff (M : BaseMap) (x : Fin M.F) (v w : ℕ) :
    (M.addLabeledLeaf x v).IsNode w ↔ M.IsNode w ∨ w = v := by
  constructor
  · rintro ⟨z, hz⟩
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · left; exact ⟨u, by simpa [Map.oldFlag, u.2] using hz⟩
    · left; exact ⟨x, by simpa [Map.newFlag0] using hz⟩
    · right; simp [Map.newFlag1] at hz; exact hz.symm
    · left; exact ⟨x, by simpa [Map.newFlag2] using hz⟩
    · right; simp [Map.newFlag3] at hz; exact hz.symm
  · rintro (⟨u, hu⟩ | rfl)
    · exact ⟨M.toMap.oldFlag u, by simp [Map.oldFlag, u.2, hu]⟩
    · exact ⟨M.toMap.newFlag1, by simp [Map.newFlag1]⟩

theorem addLabeledLeaf_baseAdj_iff (M : BaseMap) (x : Fin M.F) (v a b : ℕ) :
    (M.addLabeledLeaf x v).BaseAdj a b ↔ M.BaseAdj a b := by
  constructor
  · rintro ⟨z, hr, h1, h2⟩
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · have h0 : (M.addLabeledLeaf x v).t0 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t0 w) :=
        M.toMap.extT0_old w
      rw [h0] at h2
      simp only [Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte] at hr h1 h2
      exact ⟨w, hr, h1, h2⟩
    all_goals simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3] at hr
  · rintro ⟨w, hr, h1, h2⟩
    refine ⟨M.toMap.oldFlag w, by simp [Map.oldFlag, w.2, hr],
      by simp [Map.oldFlag, w.2, h1], ?_⟩
    have h0 : (M.addLabeledLeaf x v).t0 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t0 w) :=
      M.toMap.extT0_old w
    rw [h0]; simp [Map.oldFlag, (M.t0 w).2, h2]

theorem addLabeledLeaf_eulerChar (hM : M.IsClosed) :
    (M.addLabeledLeaf x v).eulerChar = M.eulerChar :=
  Map.eulerChar_addLeaf hM x

/-- `addLabeledLeaf` preserves `AppearsAround` on EVERY face of `M` (both untouched faces and the
face containing `x`). -/
theorem addLabeledLeaf_appearsAround (hM : M.IsValid) {f₀ : Fin M.F} {ω : List ℕ}
    (ha : M.AppearsAround f₀ ω) :
    (M.addLabeledLeaf x v).AppearsAround (M.toMap.oldFlag f₀) ω := by
  have hC := hM.isClosed
  have hlab_old : ∀ u : Fin M.F, (M.addLabeledLeaf x v).lab (M.toMap.oldFlag u) = M.lab u :=
    fun u => by simp [Map.oldFlag, u.2]
  by_cases hsf : M.SameFace x f₀
  · -- Modified face: shift the witness of `ha` to start at `x`, where the first `L` steps of
    -- `addLeaf` coincide identically with `oldFlag (M.faceStep^[j] x)`.
    have hC' := Map.addLeaf_isClosed hC x
    have ht1' : ∀ z, (M.addLabeledLeaf x v).lab ((M.addLabeledLeaf x v).t1 z) =
        (M.addLabeledLeaf x v).lab z := by
      -- Even without `¬ IsNode v`, `lab ∘ t1 = lab` holds directly on all flags!
      intro z
      rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst u
          rw [show (M.addLabeledLeaf x v).t1 (M.toMap.oldFlag x) = M.toMap.newFlag0 by
            simp [Map.addLeaf, Map.oldFlag, x.2]]
          simp [Map.newFlag0, Map.oldFlag, x.2]
        · by_cases h2 : u = M.t1 x
          · subst h2
            rw [show (M.addLabeledLeaf x v).t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag2 by
              simp [Map.addLeaf, Map.oldFlag, (M.t1 x).2, hC.t1_ne x]]
            simp [Map.newFlag2, Map.oldFlag, (M.t1 x).2, hM.lab_t1]
          · rw [show (M.addLabeledLeaf x v).t1 (M.toMap.oldFlag u) = M.toMap.oldFlag (M.t1 u) by
              simp [Map.addLeaf, Map.oldFlag, u.2, h1, h2], hlab_old, hlab_old, hM.lab_t1]
      · rw [show (M.addLabeledLeaf x v).t1 M.toMap.newFlag0 = M.toMap.oldFlag x by
          simp [Map.addLeaf, Map.newFlag0]]; simp [Map.newFlag0, Map.oldFlag, x.2]
      · rw [show (M.addLabeledLeaf x v).t1 M.toMap.newFlag1 = M.toMap.newFlag3 by
          simp [Map.addLeaf, Map.newFlag1]]; simp [Map.newFlag1, Map.newFlag3]
      · rw [show (M.addLabeledLeaf x v).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) by
          simp [Map.addLeaf, Map.newFlag2]]; simp [Map.newFlag2, Map.oldFlag, (M.t1 x).2, hM.lab_t1]
      · rw [show (M.addLabeledLeaf x v).t1 M.toMap.newFlag3 = M.toMap.newFlag1 by
          simp [Map.addLeaf, Map.newFlag3]]; simp [Map.newFlag1, Map.newFlag3]
    -- Helper: if `ω'` has a witness starting in the `faceStep`-orbit of `x`, it lifts to `addLabeledLeaf`.
    have hlift_orbit : ∀ {ω' : List ℕ} (f : Fin M.F), M.SameFaceOrbit x f →
        (∃ pos : Fin ω'.length → ℕ, StrictMono pos ∧ (∀ i, pos i < M.faceLength f) ∧
          ∀ i, M.lab (M.faceStep^[pos i] f) = some ω'[i]) →
        (M.addLabeledLeaf x v).AppearsAround (M.toMap.oldFlag f₀) ω' := by
      intro ω' f hxf ⟨pos, hmono, hlt, hlab⟩
      let L := M.faceLength x
      have hLf : M.faceLength f = L := hC.faceLength_eq_of_sameFace (Map.IsClosed.sameFace_of_sameFaceOrbit hxf)
      have hLpos : 0 < L := hC.faceLength_pos x
      obtain ⟨s, hsL, hxs⟩ := hC.exists_lt_faceLength_of_sameFaceOrbit hxf
      -- First prove the `addLeaf` prefix formula for `j < L`.
      have hpref : ∀ j < L, (M.toMap.addLeaf x).faceStep^[j] (M.toMap.oldFlag x) =
          M.toMap.oldFlag (M.faceStep^[j] x) := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', ih (by omega)]
          change (M.toMap.addLeaf x).t1 (M.toMap.extT0 (M.toMap.oldFlag (M.faceStep^[j] x))) =
            M.toMap.oldFlag (M.faceStep^[j + 1] x)
          rw [Map.extT0_old]
          have hne1 : M.t0 (M.faceStep^[j] x) ≠ x := fun h =>
            hC.not_sameFaceOrbit_t0 x ⟨j, hC.t0_injective (by rw [h, hC.t0_t0])⟩
          have hne2 : M.t0 (M.faceStep^[j] x) ≠ M.t1 x := fun h => by
            have h1 : M.faceStep^[j + 1] x = x := by
              rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hC.t1_t1]
            have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < L) hLpos).mp h1
            omega
          rw [show (M.toMap.addLeaf x).t1 (M.toMap.oldFlag (M.t0 (M.faceStep^[j] x))) =
            M.toMap.oldFlag (M.t1 (M.t0 (M.faceStep^[j] x))) by
              simp [Map.addLeaf, Map.oldFlag, (M.t0 _).2, hne1, hne2]]
          rw [Function.iterate_succ_apply']; rfl
      -- Compute rotated positions relative to `x`: for each `i`, `q i := (s + pos i) % L`.
      -- Partition indices into `pos i + s < L` (tail of `ω'`) and `pos i + s ≥ L` (head of `ω'`).
      -- Instead of manual index arithmetic, count how many `i` have `s + pos i < L` (`c`), rotate `ω'` by `c`!
      by_cases hnil : ω'.length = 0
      · have hωnil : ω' = [] := List.eq_nil_of_length_eq_zero hnil
        subst hωnil
        exact ⟨M.toMap.oldFlag f₀, Map.sameFace_refl _ _, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      have hlen_pos : 0 < ω'.length := Nat.pos_of_ne_zero hnil
      let c := (Finset.univ.filter fun i : Fin ω'.length => s + pos i < L).card
      -- Show `ω'.rotate c` appears around `oldFlag x` in `addLabeledLeaf`, then rotate back!
      have hc_le : c ≤ ω'.length := (Finset.card_filter_le _ _).trans (by simp)
      have hc_split : ∀ i : Fin ω'.length, i.1 < c ↔ s + pos i < L := by
        -- Since `pos` is strictly monotone, `{i | s + pos i < L}` is a downward-closed initial segment!
        have hdown : ∀ a b : Fin ω'.length, a ≤ b → s + pos b < L → s + pos a < L := fun a b hab hb => by
          have : pos a ≤ pos b := hmono.monotone hab
          omega
        intro i
        constructor
        · intro hi
          by_contra hge
          have hsub : Finset.univ.filter (fun j : Fin ω'.length => s + pos j < L) ⊆
              Finset.univ.filter (fun j : Fin ω'.length => j.1 < i.1) := by
            intro j hj
            rw [Finset.mem_filter] at hj ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hji
            exact hge (hdown i j (Fin.mk_le_mk.mpr (by omega)) hj.2)
          have hle := Finset.card_le_card hsub
          have hcard_lt : (Finset.univ.filter (fun j : Fin ω'.length => j.1 < i.1)).card = i.1 := by
            let g : Fin i.1 → Fin ω'.length := fun k => ⟨k.1, lt_trans k.2 i.2⟩
            have hbij : Finset.univ.filter (fun j : Fin ω'.length => j.1 < i.1) = Finset.univ.image g := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
              exact ⟨fun hj => ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
            rw [hbij, Finset.card_image_of_injective Finset.univ (show Function.Injective g from fun a b h => Fin.ext (congrArg (Fin.val : Fin ω'.length → ℕ) h)), Finset.card_fin]
          omega
        · intro hi
          have hsub : Finset.univ.filter (fun j : Fin ω'.length => j.1 ≤ i.1) ⊆
              Finset.univ.filter (fun j : Fin ω'.length => s + pos j < L) := by
            intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _, hdown j i (Fin.mk_le_mk.mpr hj.2) hi⟩
          have hle := Finset.card_le_card hsub
          have hcard_le : (Finset.univ.filter (fun j : Fin ω'.length => j.1 ≤ i.1)).card = i.1 + 1 := by
            let g : Fin (i.1 + 1) → Fin ω'.length := fun k => ⟨k.1, by omega⟩
            have hbij : Finset.univ.filter (fun j : Fin ω'.length => j.1 ≤ i.1) = Finset.univ.image g := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
              exact ⟨fun hj => ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; dsimp at this; omega⟩
            rw [hbij, Finset.card_image_of_injective Finset.univ (show Function.Injective g from fun a b h => Fin.ext (congrArg (Fin.val : Fin ω'.length → ℕ) h)), Finset.card_fin]
          omega
      -- Now for `ω'.rotate c`, index `k` corresponds to `(k + c) % ω'.length` in `ω'`:
      -- for `k < ω'.length - c`, `k + c ≥ c` so `s + pos (k+c) ≥ L`, giving `(s + pos (k+c)) - L < s`;
      -- for `k ≥ ω'.length - c`, `k + c - ω'.length < c` so `s + pos (...) < L`, giving `s ≤ s + pos (...) < L`!
      let pos' : Fin (ω'.rotate c).length → ℕ := fun k =>
        let idx : Fin ω'.length := ⟨(k.1 + c) % ω'.length, Nat.mod_lt _ hlen_pos⟩
        (s + pos idx) % L
      have hpos'_eval : ∀ k : Fin (ω'.rotate c).length,
          (∀ hlt_kc : k.1 + c < ω'.length, pos' k = s + pos ⟨k.1 + c, hlt_kc⟩ - L ∧ pos' k < s) ∧
          (∀ hge_kc : ω'.length ≤ k.1 + c,
            pos' k = s + pos ⟨k.1 + c - ω'.length, by
              have hk : k.1 < ω'.length := by simpa [List.length_rotate] using k.2
              omega⟩ ∧
              s ≤ pos' k ∧ pos' k < L) := by
        intro k
        have hk : k.1 < ω'.length := by simpa [List.length_rotate] using k.2
        constructor
        · intro hlt_kc
          have hmod : (k.1 + c) % ω'.length = k.1 + c := Nat.mod_eq_of_lt hlt_kc
          have hgeL : ¬ s + pos ⟨k.1 + c, hlt_kc⟩ < L := by
            rw [← hc_split]; dsimp; omega
          have hlt2L : s + pos ⟨k.1 + c, hlt_kc⟩ < L + L := by
            have := hlt ⟨k.1 + c, hlt_kc⟩; rw [hLf] at this; omega
          have hpos_lt : pos ⟨k.1 + c, hlt_kc⟩ < L := by rw [← hLf]; exact hlt _
          have hmodL : (s + pos ⟨k.1 + c, hlt_kc⟩) % L = s + pos ⟨k.1 + c, hlt_kc⟩ - L := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp only [pos']
          have hfin : (⟨(k.1 + c) % ω'.length, Nat.mod_lt _ hlen_pos⟩ : Fin ω'.length) = ⟨k.1 + c, hlt_kc⟩ :=
            Fin.ext hmod
          rw [hfin, hmodL]
          exact ⟨rfl, by omega⟩
        · intro hge_kc
          have hlt_sub : k.1 + c - ω'.length < ω'.length := by omega
          have hmod : (k.1 + c) % ω'.length = k.1 + c - ω'.length := by
            rw [Nat.mod_eq_sub_mod hge_kc, Nat.mod_eq_of_lt hlt_sub]
          have hltL : s + pos ⟨k.1 + c - ω'.length, hlt_sub⟩ < L :=
            (hc_split ⟨k.1 + c - ω'.length, hlt_sub⟩).mp (by dsimp; omega)
          dsimp only [pos']
          have hfin : (⟨(k.1 + c) % ω'.length, Nat.mod_lt _ hlen_pos⟩ : Fin ω'.length) =
              ⟨k.1 + c - ω'.length, hlt_sub⟩ := Fin.ext hmod
          rw [hfin, Nat.mod_eq_of_lt hltL]
          exact ⟨rfl, by omega, hltL⟩
      have hrot_app : (M.addLabeledLeaf x v).AppearsAround (M.toMap.oldFlag f₀) (ω'.rotate c) := by
        refine ⟨M.toMap.oldFlag x, (Map.sameFace_addLeaf_old_iff hC x).mpr hsf.symm, pos', ?_, ?_, ?_⟩
        · intro i j hij
          by_cases hi : i.1 + c < ω'.length <;> by_cases hj : j.1 + c < ω'.length
          · rw [(hpos'_eval i).1 hi |>.1, (hpos'_eval j).1 hj |>.1]
            have h1 : pos ⟨i.1 + c, hi⟩ < pos ⟨j.1 + c, hj⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
            have h2 : ¬ s + pos ⟨i.1 + c, hi⟩ < L := by rw [← hc_split]; dsimp; omega
            omega
          · have h1 := (hpos'_eval i).1 hi |>.2
            have h2 := (hpos'_eval j).2 (by omega) |>.2.1
            omega
          · exfalso; have : i.1 < j.1 := hij; omega
          · rw [(hpos'_eval i).2 (by omega) |>.1, (hpos'_eval j).2 (by omega) |>.1]
            have hi' : i.1 < ω'.length := by simpa [List.length_rotate] using i.2
            have hj' : j.1 < ω'.length := by simpa [List.length_rotate] using j.2
            have h1 : pos ⟨i.1 + c - ω'.length, by omega⟩ < pos ⟨j.1 + c - ω'.length, by omega⟩ :=
              hmono (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega))
            omega
        · intro k
          change pos' k < (M.toMap.addLeaf x).faceLength (M.toMap.oldFlag x)
          rw [Map.faceLength_addLeaf hC x]
          have hltL : pos' k < L := Nat.mod_lt _ hLpos
          omega
        · intro k
          have hltL : pos' k < L := Nat.mod_lt _ hLpos
          change (M.addLabeledLeaf x v).lab ((M.toMap.addLeaf x).faceStep^[pos' k] (M.toMap.oldFlag x)) =
            some (ω'.rotate c)[k]
          rw [hpref (pos' k) hltL, hlab_old]
          let idx : Fin ω'.length := ⟨(k.1 + c) % ω'.length, Nat.mod_lt _ hlen_pos⟩
          have hstep : M.faceStep^[pos' k] x = M.faceStep^[pos idx] f := by
            rw [← hxs, ← Function.iterate_add_apply, Nat.add_comm (pos idx) s]
            dsimp only [pos', idx]
            exact M.toMap.faceStep_iterate_mod_faceLength x (s + pos idx)
          rw [hstep, hlab idx]
          simp [idx, List.getElem_rotate]
      exact (NodeMap.appearsAround_rotate_iff hC' c).mp hrot_app
    -- Now dispatch on which of the two `faceStep`-orbits of `x` the witness `f` lies in!
    obtain ⟨f, hff, pos, hmono, hlt, hlab⟩ := ha
    have hxf_face : M.SameFace x f := hsf.trans hff
    rcases (hC.sameFace_iff_orbits).mp hxf_face with h1 | h2
    · exact hlift_orbit f h1 ⟨pos, hmono, hlt, hlab⟩
    · -- Reverse `ω` first so the witness moves to the `faceStep`-orbit of `x`!
      have hrev := NodeMap.appearsAround_reverse hC hM.lab_t1 ⟨f, hff, pos, hmono, hlt, hlab⟩
      -- Look at `appearsAround_reverse`: its witness is `M.t1 (M.faceStep^[L - 1] f)`, which lies in the orbit of `x`!
      let L := M.faceLength f
      have hLpos : 0 < L := hC.faceLength_pos f
      let f' := M.t1 (M.faceStep^[L - 1] f)
      have hxf' : M.SameFaceOrbit x f' := by
        have hstep : M.SameFaceOrbit (M.t0 x) (M.faceStep^[L - 1] f) :=
          Map.sameFaceOrbit_trans h2 ⟨L - 1, rfl⟩
        have hsplit := hC.corner_orbit_split (hxf_face.trans (M.toMap.sameFace_faceStep_iterate f (L - 1)))
        rcases hsplit with ⟨hbad, _⟩ | ⟨_, hgood⟩
        · exact absurd ⟨hbad, hstep⟩ (hC.sameFaceOrbit_disjoint_t0 x _)
        · exact hgood
      have hrev_app : (M.addLabeledLeaf x v).AppearsAround (M.toMap.oldFlag f₀) ω.reverse := by
        -- Build witness directly at `f'` (same calculation as `NodeMap.appearsAround_reverse`).
        have hLf' : M.faceLength f' = L :=
          hC.faceLength_eq_of_sameFace ((M.toMap.sameFace_faceStep_iterate f (L - 1)).trans (M.toMap.sameFace_t1 _))
        refine hlift_orbit f' hxf' ⟨fun i => L - 1 - pos ⟨ω.length - 1 - i.1, by
          have hi : i.1 < ω.length := by simpa [List.length_reverse] using i.2
          omega⟩, ?_, ?_, ?_⟩
        · intro i j hij
          have hi : i.1 < ω.length := by simpa [List.length_reverse] using i.2
          have hj : j.1 < ω.length := by simpa [List.length_reverse] using j.2
          have h1 : pos ⟨ω.length - 1 - j.1, by omega⟩ < pos ⟨ω.length - 1 - i.1, by omega⟩ :=
            hmono (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega))
          have h2 : pos ⟨ω.length - 1 - i.1, by omega⟩ ≤ L - 1 := by have := hlt ⟨ω.length - 1 - i.1, by omega⟩; omega
          dsimp only; omega
        · intro i; dsimp only; rw [hLf']; omega
        · intro i
          have hi : i.1 < ω.length := by simpa [List.length_reverse] using i.2
          let idx : Fin ω.length := ⟨ω.length - 1 - i.1, by omega⟩
          have hle : pos idx ≤ L - 1 := by have := hlt idx; omega
          have hst : M.faceStep^[L - 1 - pos idx] f' = M.t1 (M.faceStep^[pos idx] f) := by
            dsimp only [f']
            rw [hC.faceStep_iterate_t1]
            congr 1
            have h2' : M.faceStep^[L - 1] f = M.faceStep^[L - 1 - pos idx] (M.faceStep^[pos idx] f) := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
            rw [h2', hC.faceStepInv_iterate_faceStep]
          rw [hst, hM.lab_t1, hlab idx]
          simp [idx, List.getElem_reverse]
      exact (NodeMap.appearsAround_reverse_iff hC' ht1').mp hrev_app
  · -- Untouched face: `faceStep` and `faceLength` are identical.
    obtain ⟨f, hff, pos, hmono, hlt, hlab⟩ := ha
    have hnf : ¬ M.SameFace x f := fun h => hsf (h.trans hff.symm)
    have hiter : ∀ n, (M.toMap.addLeaf x).faceStep^[n] (M.toMap.oldFlag f) =
        M.toMap.oldFlag (M.faceStep^[n] f) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact Map.addLeaf_faceStep_untouched M.toMap x
          (fun h => hnf (h.trans (M.toMap.sameFace_faceStep_iterate f n).symm))
    refine ⟨M.toMap.oldFlag f, (Map.sameFace_addLeaf_old_iff hC x).mpr hff, pos, hmono, ?_, ?_⟩
    · intro i
      change pos i < (M.toMap.addLeaf x).faceLength (M.toMap.oldFlag f)
      rw [Map.addLeaf_faceLength_untouched M.toMap x hnf]
      exact hlt i
    · intro i
      change (M.addLabeledLeaf x v).lab ((M.toMap.addLeaf x).faceStep^[pos i] (M.toMap.oldFlag f)) = some ω[i]
      rw [hiter (pos i), hlab_old, hlab i]

end AddLabeledLeaf

/-- Insert a list of vertices as labeled leaves into a valid `BaseMap`, preserving `IsValid`,
`eulerChar`, `BaseAdj`, face distinctness, and `AppearsAround` for a designated family of faces. -/
theorem exists_addLabeledLeaves {M₀ : BaseMap} (hM₀ : M₀.IsValid)
    {k : ℕ} (vf₀ : Fin k → Fin M₀.F) (t : Fin k → List ℕ)
    (hvdisj : ∀ i j : Fin k, i ≠ j → ¬ M₀.SameFace (vf₀ i) (vf₀ j))
    (hvapp : ∀ i : Fin k, M₀.AppearsAround (vf₀ i) (t i))
    (vs : List ℕ) :
    ∃ (M : BaseMap) (vf : Fin k → Fin M.F),
      M.IsValid ∧ M.eulerChar = M₀.eulerChar ∧
      (∀ w, M.IsNode w ↔ M₀.IsNode w ∨ w ∈ vs) ∧
      (∀ a b, M.BaseAdj a b ↔ M₀.BaseAdj a b) ∧
      (∀ i j : Fin k, i ≠ j → ¬ M.SameFace (vf i) (vf j)) ∧
      (∀ i : Fin k, M.AppearsAround (vf i) (t i)) := by
  induction vs with
  | nil =>
    exact ⟨M₀, vf₀, hM₀, rfl, fun w => by simp, fun _ _ => Iff.rfl, hvdisj, hvapp⟩
  | cons v rest ih =>
    obtain ⟨M, vf, hM, heuler, hnode, hadj, hdisj, happ⟩ := ih
    by_cases hv : M.IsNode v
    · refine ⟨M, vf, hM, heuler, fun w => ?_, hadj, hdisj, happ⟩
      rw [hnode w]; simp only [List.mem_cons]
      exact ⟨fun h => h.imp id Or.inr, fun h => by rcases h with h | rfl | h; exact Or.inl h; exact (hnode w).mp hv; exact Or.inr h⟩
    · let x : Fin M.F := ⟨0, hM.isClosed.F_pos⟩
      let M' := M.addLabeledLeaf x v
      refine ⟨M', fun i => M.toMap.oldFlag (vf i), addLabeledLeaf_isValid hM hv,
        (addLabeledLeaf_eulerChar hM.isClosed).trans heuler, ?_, ?_, ?_, ?_⟩
      · intro w
        rw [addLabeledLeaf_isNode_iff, hnode w]
        simp only [List.mem_cons]; tauto
      · intro a b
        rw [addLabeledLeaf_baseAdj_iff, hadj]
      · intro i j hij hsf
        exact hdisj i j hij ((Map.sameFace_addLeaf_old_iff hM.isClosed x).mp hsf)
      · intro i
        exact addLabeledLeaf_appearsAround hM (happ i)

end BaseMap

/-! ## 2. Contracting internally disjoint paths and marking real edges -/

/-- A path of flags in a `NodeMap` joining distinct labeled endpoints `(u, v)` through pairwise
distinct unlabeled internal vertices, avoiding a designated family of faces on all contracted edges. -/
structure ContractPath (NM : NodeMap) {k : ℕ} (vf : Fin k → Fin NM.F) where
  u : ℕ
  v : ℕ
  huv : u ≠ v
  edges : List (Fin NM.F)
  hne : edges ≠ []
  hstart : NM.lab (edges.head hne) = some u
  hend : NM.lab (NM.t0 (edges.getLast hne)) = some v
  hchain : ∀ (j : ℕ) (h1 : j < edges.length) (h2 : j + 1 < edges.length),
    NM.SameVertex (NM.t0 edges[j]) edges[j + 1]
  hunlab : ∀ (j : ℕ) (hj : j + 1 < edges.length),
    NM.lab (NM.t0 (edges[j]'(by omega))) = none
  hdistinct : ∀ (a b : ℕ) (ha : a < edges.length) (hb : b < edges.length), a < b →
    ¬ NM.SameVertex (NM.t0 edges[a]) (NM.t0 edges[b])
  hdistinct_start : ∀ (a : ℕ) (ha : a < edges.length),
    ¬ NM.SameVertex (edges.head hne) (NM.t0 edges[a])
  havoid : ∀ (j : ℕ) (hj : j + 1 < edges.length) (i : Fin k),
    ¬ NM.SameFace (edges[j]'(by omega)) (vf i) ∧
    ¬ NM.SameFace (NM.t2 (edges[j]'(by omega))) (vf i)

/-- Two `ContractPath`s have vertex-disjoint internal vertices (none of the internal vertices of one
coincides with any vertex of the other). -/
@[expose] def ContractPath.InternallyDisjoint {NM : NodeMap} {k : ℕ} {vf : Fin k → Fin NM.F}
    (P Q : ContractPath NM vf) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < P.edges.length) (l : ℕ) (hl : l < Q.edges.length),
    ¬ NM.SameVertex (NM.t0 (P.edges[j]'(by omega))) Q.edges[l] ∧
    ¬ NM.SameVertex (NM.t0 (P.edges[j]'(by omega))) (NM.t0 Q.edges[l])


private theorem contractPath_dropFirst {NM : NodeMap} (hNM : NM.IsValid)
    (hdeg : ∀ z, NM.t1 z ≠ NM.t2 z) {k : ℕ} {vf : Fin k → Fin NM.F}
    (P₀ : ContractPath NM vf) (hP₀_len : 2 ≤ P₀.edges.length)
    (hnonloop : ¬ NM.SameVertex (P₀.edges[0]'(by omega)) (NM.t0 (P₀.edges[0]'(by omega))))
    (hvf_surv : ∀ i : Fin k, ¬ NM.SameEdge (P₀.edges[0]'(by omega)) (vf i))
    (htail_surv : ∀ (j : ℕ) (hj : j + 1 < P₀.edges.length), ¬ NM.SameEdge (P₀.edges[0]'(by omega)) (P₀.edges[j + 1]'hj)) :
    let x : Fin NM.F := P₀.edges[0]'(by omega)
    let NM₁ := NM.contractSimpleEdge hNM.1 x hnonloop (hdeg x) (hdeg (NM.t0 x))
    let vf₁ : Fin k → Fin NM₁.F := fun i => NM.toMap.contractFlag hNM.1 x (vf i) (hvf_surv i)
    ∃ P : ContractPath NM₁ vf₁,
      P.u = P₀.u ∧ P.v = P₀.v ∧
      P.edges = List.ofFn (fun (j : Fin (P₀.edges.length - 1)) =>
        NM.toMap.contractFlag hNM.1 x (P₀.edges[j.1 + 1]'(by omega)) (htail_surv j.1 (by omega))) := by
  intro x NM₁ vf₁
  classical
  have hx_head : x = P₀.edges.head P₀.hne := by rw [List.head_eq_getElem_zero]
  have hval_t0 : ∀ y : Fin NM₁.F,
      NM.toMap.contractVal hNM.1 x (NM₁.t0 y) = NM.t0 (NM.toMap.contractVal hNM.1 x y) :=
    Map.contractSimpleEdge_val_t0 hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))
  have hval_t2 : ∀ y : Fin NM₁.F,
      NM.toMap.contractVal hNM.1 x (NM₁.t2 y) = NM.t2 (NM.toMap.contractVal hNM.1 x y) :=
    Map.contractSimpleEdge_val_t2 hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))
  have hlab_surv : ∀ (z : Fin NM.F) (hz : ¬ NM.SameEdge x z),
      NM₁.lab (NM.toMap.contractFlag hNM.1 x z hz) =
        if NM.SameVertex (NM.t0 x) z then NM.lab x else NM.lab z := fun z hz => by
    simp [NM₁, Map.contractVal_contractFlag]
  let edges₁ : List (Fin NM₁.F) :=
    List.ofFn fun (j : Fin (P₀.edges.length - 1)) =>
      NM.toMap.contractFlag hNM.1 x (P₀.edges[j.1 + 1]'(by omega)) (htail_surv j.1 (by omega))
  have hne₁ : edges₁ ≠ [] := by
    intro h; have := congrArg List.length h; simp [edges₁] at this; omega
  have hget₁ : ∀ (j : ℕ) (hj : j < edges₁.length),
      edges₁[j] = NM.toMap.contractFlag hNM.1 x (P₀.edges[j + 1]'(by simp [edges₁] at hj; omega))
        (htail_surv j (by simp [edges₁] at hj; omega)) := fun j hj => by
    simp [edges₁]
  have hhead₁ : edges₁.head hne₁ = NM.toMap.contractFlag hNM.1 x (P₀.edges[1]'(by omega))
      (htail_surv 0 (by omega)) := by
    rw [List.head_eq_getElem_zero, hget₁]
  have hlast₁ : edges₁.getLast hne₁ =
      NM.toMap.contractFlag hNM.1 x (P₀.edges[(P₀.edges.length - 2) + 1]'(by omega))
        (htail_surv (P₀.edges.length - 2) (by omega)) := by
    rw [List.getLast_eq_getElem, hget₁]
    congr 1; simp only [edges₁, List.length_ofFn]; congr 1
  refine ⟨{
    u := P₀.u
    v := P₀.v
    huv := P₀.huv
    edges := edges₁
    hne := hne₁
    hstart := by
      rw [hhead₁, hlab_surv]
      have hch0 : NM.SameVertex (NM.t0 x) (P₀.edges[1]'(by omega)) := P₀.hchain 0 (by omega) (by omega)
      simp only [hch0, ↓reduceIte]; rw [hx_head]; exact P₀.hstart
    hend := by
      rw [hlast₁]
      have ht0 : NM₁.t0 (NM.toMap.contractFlag hNM.1 x (P₀.edges[(P₀.edges.length - 2) + 1]'(by omega))
          (htail_surv (P₀.edges.length - 2) (by omega))) =
          NM.toMap.contractFlag hNM.1 x (NM.t0 (P₀.edges[(P₀.edges.length - 2) + 1]'(by omega)))
            (fun h => htail_surv (P₀.edges.length - 2) (by omega) (h.trans (NM.toMap.sameEdge_t0 _).symm)) := by
        apply NM.toMap.contractVal_injective hNM.1 x
        rw [hval_t0, Map.contractVal_contractFlag, Map.contractVal_contractFlag]
      rw [ht0, hlab_surv]
      have hne : ¬ NM.SameVertex (NM.t0 x) (NM.t0 (P₀.edges[(P₀.edges.length - 2) + 1]'(by omega))) :=
        P₀.hdistinct 0 ((P₀.edges.length - 2) + 1) (by omega) (by omega) (by omega)
      simp only [hne, ↓reduceIte]
      have hgl : P₀.edges[(P₀.edges.length - 2) + 1]'(by omega) = P₀.edges.getLast P₀.hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hgl]; exact P₀.hend
    hchain := by
      intro j h1 h2
      rw [hget₁ j h1, hget₁ (j + 1) h2]
      refine (Map.contractSimpleEdge_sameVertex_iff hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x)) _ _).mpr (Or.inl ?_)
      rw [hval_t0, Map.contractVal_contractFlag, Map.contractVal_contractFlag]
      exact P₀.hchain (j + 1) (by simp [edges₁] at h1; omega) (by simp [edges₁] at h2; omega)
    hunlab := by
      intro j hj
      rw [hget₁ j (by omega)]
      have ht0 : NM₁.t0 (NM.toMap.contractFlag hNM.1 x (P₀.edges[j + 1]'(by simp [edges₁] at hj; omega))
          (htail_surv j (by simp [edges₁] at hj; omega))) =
          NM.toMap.contractFlag hNM.1 x (NM.t0 (P₀.edges[j + 1]'(by simp [edges₁] at hj; omega)))
            (fun h => htail_surv j (by simp [edges₁] at hj; omega) (h.trans (NM.toMap.sameEdge_t0 _).symm)) := by
        apply NM.toMap.contractVal_injective hNM.1 x
        rw [hval_t0, Map.contractVal_contractFlag, Map.contractVal_contractFlag]
      rw [ht0, hlab_surv]
      have hne : ¬ NM.SameVertex (NM.t0 x) (NM.t0 (P₀.edges[j + 1]'(by simp [edges₁] at hj; omega))) :=
        P₀.hdistinct 0 (j + 1) (by omega) (by simp [edges₁] at hj; omega) (by omega)
      simp only [hne, ↓reduceIte]
      exact P₀.hunlab (j + 1) (by simp [edges₁] at hj; omega)
    hdistinct := by
      intro p q hp hq hpq hsv
      rw [hget₁ p hp, hget₁ q hq] at hsv
      rw [Map.contractSimpleEdge_sameVertex_iff (x := x) hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at hsv
      simp only [hval_t0, Map.contractVal_contractFlag] at hsv
      rcases hsv with h | ⟨h1 | h2, _⟩
      · exact P₀.hdistinct (p + 1) (q + 1) (by simp [edges₁] at hp; omega)
          (by simp [edges₁] at hq; omega) (by omega) h
      · exact P₀.hdistinct_start (p + 1) (by simp [edges₁] at hp; omega) (by rw [← hx_head]; exact h1)
      · exact P₀.hdistinct 0 (p + 1) (by omega) (by simp [edges₁] at hp; omega) (by omega) h2
    hdistinct_start := by
      intro p hp hsv
      rw [hhead₁, hget₁ p hp] at hsv
      rw [Map.contractSimpleEdge_sameVertex_iff (x := x) hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at hsv
      simp only [hval_t0, Map.contractVal_contractFlag] at hsv
      have hch0 : NM.SameVertex (NM.t0 x) (P₀.edges[1]'(by omega)) := P₀.hchain 0 (by omega) (by omega)
      rcases hsv with h | ⟨_, h1 | h2⟩
      · exact P₀.hdistinct 0 (p + 1) (by omega) (by simp [edges₁] at hp; omega) (by omega) (hch0.trans h)
      · exact P₀.hdistinct_start (p + 1) (by simp [edges₁] at hp; omega) (by rw [← hx_head]; exact h1)
      · exact P₀.hdistinct 0 (p + 1) (by omega) (by simp [edges₁] at hp; omega) (by omega) h2
    havoid := by
      intro j hj i
      rw [hget₁ j (by omega)]
      have ⟨hf1, hf2⟩ := P₀.havoid (j + 1) (by simp [edges₁] at hj; omega) i
      refine ⟨?_, ?_⟩
      · intro h; rw [Map.contractSimpleEdge_sameFace_iff (x := x) hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at h
        simp only [vf₁, Map.contractVal_contractFlag] at h; exact hf1 h
      · intro h; rw [Map.contractSimpleEdge_sameFace_iff (x := x) hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at h
        simp only [vf₁, hval_t2, Map.contractVal_contractFlag] at h; exact hf2 h
  }, rfl, rfl, rfl⟩

private theorem contractPath_mapOther {NM : NodeMap} (hNM : NM.IsValid)
    (hdeg : ∀ z, NM.t1 z ≠ NM.t2 z) {k : ℕ} {vf : Fin k → Fin NM.F}
    (x : Fin NM.F) (hnonloop : ¬ NM.SameVertex x (NM.t0 x))
    (hvf_surv : ∀ i : Fin k, ¬ NM.SameEdge x (vf i))
    (P : ContractPath NM vf)
    (hnot_t0 : ∀ (l : ℕ) (hl : l < P.edges.length),
      ¬ NM.SameVertex (NM.t0 x) (P.edges[l]'hl) ∧ ¬ NM.SameVertex (NM.t0 x) (NM.t0 (P.edges[l]'hl)))
    (hother_surv : ∀ (l : ℕ) (hl : l < P.edges.length), ¬ NM.SameEdge x (P.edges[l]'hl)) :
    let NM₁ := NM.contractSimpleEdge hNM.1 x hnonloop (hdeg x) (hdeg (NM.t0 x))
    let vf₁ : Fin k → Fin NM₁.F := fun i => NM.toMap.contractFlag hNM.1 x (vf i) (hvf_surv i)
    ∃ P' : ContractPath NM₁ vf₁,
      P'.u = P.u ∧ P'.v = P.v ∧
      P'.edges = List.ofFn (fun (j : Fin P.edges.length) =>
        NM.toMap.contractFlag hNM.1 x (P.edges[j.1]'j.2) (hother_surv j.1 j.2)) := by
  intro NM₁ vf₁
  classical
  have hval_t0 : ∀ y : Fin NM₁.F,
      NM.toMap.contractVal hNM.1 x (NM₁.t0 y) = NM.t0 (NM.toMap.contractVal hNM.1 x y) :=
    Map.contractSimpleEdge_val_t0 hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))
  have hval_t2 : ∀ y : Fin NM₁.F,
      NM.toMap.contractVal hNM.1 x (NM₁.t2 y) = NM.t2 (NM.toMap.contractVal hNM.1 x y) :=
    Map.contractSimpleEdge_val_t2 hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))
  have hlab_surv : ∀ (z : Fin NM.F) (hz : ¬ NM.SameEdge x z),
      NM₁.lab (NM.toMap.contractFlag hNM.1 x z hz) =
        if NM.SameVertex (NM.t0 x) z then NM.lab x else NM.lab z := fun z hz => by
    simp [NM₁, Map.contractVal_contractFlag]
  let edges₁ : List (Fin NM₁.F) :=
    List.ofFn fun (j : Fin P.edges.length) =>
      NM.toMap.contractFlag hNM.1 x (P.edges[j.1]'j.2) (hother_surv j.1 j.2)
  have hlen1 : edges₁.length = P.edges.length := List.length_ofFn
  have hne₁ : edges₁ ≠ [] := by
    intro h
    have hlen0 := congrArg List.length h
    have hpos := List.length_pos_of_ne_nil P.hne
    rw [hlen1, List.length_nil] at hlen0; omega
  have hget₁ : ∀ (j : ℕ) (hj : j < edges₁.length),
      edges₁[j] = NM.toMap.contractFlag hNM.1 x (P.edges[j]'(by omega))
        (hother_surv j (by omega)) := fun j hj => by
    simp [edges₁]
  have hhead₁ : edges₁.head hne₁ = NM.toMap.contractFlag hNM.1 x (P.edges.head P.hne)
      (by rw [List.head_eq_getElem_zero]; exact hother_surv 0 (List.length_pos_of_ne_nil P.hne)) := by
    rw [List.head_eq_getElem_zero, hget₁]; simp [List.head_eq_getElem_zero]
  have hlast₁ : edges₁.getLast hne₁ = NM.toMap.contractFlag hNM.1 x (P.edges.getLast P.hne)
      (by rw [List.getLast_eq_getElem]; exact hother_surv _ (Nat.sub_lt (List.length_pos_of_ne_nil P.hne) Nat.zero_lt_one)) := by
    rw [List.getLast_eq_getElem, hget₁]
    congr 1; simp [edges₁, List.getLast_eq_getElem]
  refine ⟨{
    u := P.u
    v := P.v
    huv := P.huv
    edges := edges₁
    hne := hne₁
    hstart := by
      rw [hhead₁, hlab_surv]
      have hn0 : ¬ NM.SameVertex (NM.t0 x) (P.edges.head P.hne) := by
        rw [List.head_eq_getElem_zero]; exact (hnot_t0 0 (List.length_pos_of_ne_nil P.hne)).1
      simp only [hn0, ↓reduceIte]; exact P.hstart
    hend := by
      rw [hlast₁]
      have hlenP := List.length_pos_of_ne_nil P.hne
      have hlast_surv : ¬ NM.SameEdge x (P.edges.getLast P.hne) := by
        rw [List.getLast_eq_getElem]; exact hother_surv _ (by omega)
      have ht0 : NM₁.t0 (NM.toMap.contractFlag hNM.1 x (P.edges.getLast P.hne) hlast_surv) =
          NM.toMap.contractFlag hNM.1 x (NM.t0 (P.edges.getLast P.hne))
            (fun h => hlast_surv (h.trans (NM.toMap.sameEdge_t0 _).symm)) := by
        apply NM.toMap.contractVal_injective hNM.1 x
        rw [hval_t0, Map.contractVal_contractFlag, Map.contractVal_contractFlag]
      rw [ht0, hlab_surv]
      have hn : ¬ NM.SameVertex (NM.t0 x) (NM.t0 (P.edges.getLast P.hne)) := by
        rw [List.getLast_eq_getElem]; exact (hnot_t0 _ (by omega)).2
      simp only [hn, ↓reduceIte]; exact P.hend
    hchain := by
      intro j h1 h2
      rw [hget₁ j h1, hget₁ (j + 1) h2]
      refine (Map.contractSimpleEdge_sameVertex_iff hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x)) _ _).mpr (Or.inl ?_)
      rw [hval_t0, Map.contractVal_contractFlag, Map.contractVal_contractFlag]
      exact P.hchain j (by omega) (by omega)
    hunlab := by
      intro j hj
      rw [hget₁ j (by omega)]
      have hj' : j < P.edges.length := by omega
      have ht0 : NM₁.t0 (NM.toMap.contractFlag hNM.1 x (P.edges[j]'hj') (hother_surv j hj')) =
          NM.toMap.contractFlag hNM.1 x (NM.t0 (P.edges[j]'hj'))
            (fun h => hother_surv j hj' (h.trans (NM.toMap.sameEdge_t0 _).symm)) := by
        apply NM.toMap.contractVal_injective hNM.1 x
        rw [hval_t0, Map.contractVal_contractFlag, Map.contractVal_contractFlag]
      rw [ht0, hlab_surv]
      have hn := (hnot_t0 j hj').2
      simp only [hn, ↓reduceIte]
      exact P.hunlab j (by omega)
    hdistinct := by
      intro p q hp hq hpq hsv
      rw [hget₁ p hp, hget₁ q hq] at hsv
      rw [Map.contractSimpleEdge_sameVertex_iff hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at hsv
      simp only [hval_t0, Map.contractVal_contractFlag] at hsv
      have hp' : p < P.edges.length := by omega
      have hq' : q < P.edges.length := by omega
      rcases hsv with h | ⟨h1 | h2, h3 | h4⟩
      · exact P.hdistinct p q hp' hq' hpq h
      · exact P.hdistinct p q hp' hq' hpq (h1.symm.trans h3)
      · exact (hnot_t0 q hq').2 h4
      · exact (hnot_t0 p hp').2 h2
      · exact (hnot_t0 p hp').2 h2
    hdistinct_start := by
      intro p hp hsv
      rw [hhead₁, hget₁ p hp] at hsv
      rw [Map.contractSimpleEdge_sameVertex_iff hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at hsv
      simp only [hval_t0, Map.contractVal_contractFlag] at hsv
      have hp' : p < P.edges.length := by omega
      have hn0 : ¬ NM.SameVertex (NM.t0 x) (P.edges.head P.hne) := by
        rw [List.head_eq_getElem_zero]; exact (hnot_t0 0 (List.length_pos_of_ne_nil P.hne)).1
      rcases hsv with h | ⟨h1 | h2, h3 | h4⟩
      · exact P.hdistinct_start p hp' h
      · exact P.hdistinct_start p hp' (h1.symm.trans h3)
      · exact (hnot_t0 p hp').2 h4
      · exact hn0 h2
      · exact hn0 h2
    havoid := by
      intro j hj i
      rw [hget₁ j (by omega)]
      have ⟨hf1, hf2⟩ := P.havoid j (by omega) i
      refine ⟨?_, ?_⟩
      · intro h; rw [Map.contractSimpleEdge_sameFace_iff hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at h
        simp only [vf₁, Map.contractVal_contractFlag] at h; exact hf1 h
      · intro h; rw [Map.contractSimpleEdge_sameFace_iff hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at h
        simp only [vf₁, hval_t2, Map.contractVal_contractFlag] at h; exact hf2 h
  }, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
private theorem contractDisjointPaths_step {NM : NodeMap} (hNM : NM.IsValid)
    (hdeg : ∀ z, NM.t1 z ≠ NM.t2 z)
    {k : ℕ} (vf : Fin k → Fin NM.F) (t : Fin k → List ℕ)
    (hvd : ∀ i j : Fin k, i ≠ j → ¬ NM.SameFace (vf i) (vf j))
    (hva : ∀ i : Fin k, NM.AppearsAround (vf i) (t i))
    (Ps : List (ContractPath NM vf))
    (hdisj : ∀ (a b : Fin Ps.length), a ≠ b → Ps[a].InternallyDisjoint Ps[b])
    {N : ℕ} (hsum : (Ps.map fun P => P.edges.length - 1).sum = N + 1) :
    ∃ (NM₁ : NodeMap) (vf₁ : Fin k → Fin NM₁.F) (Ps₁ : List (ContractPath NM₁ vf₁)),
      NM₁.IsValid ∧ (∀ z, NM₁.t1 z ≠ NM₁.t2 z) ∧
      NM₁.eulerChar = NM.eulerChar ∧
      (∀ w, NM₁.IsNode w ↔ NM.IsNode w) ∧
      (∀ i j : Fin k, i ≠ j → ¬ NM₁.SameFace (vf₁ i) (vf₁ j)) ∧
      (∀ i : Fin k, NM₁.AppearsAround (vf₁ i) (t i)) ∧
      ∃ hlen : Ps₁.length = Ps.length,
        (∀ a : Fin Ps.length,
          (Ps₁[a.1]'(hlen.symm ▸ a.2)).u = Ps[a].u ∧ (Ps₁[a.1]'(hlen.symm ▸ a.2)).v = Ps[a].v) ∧
        (∀ (a b : Fin Ps₁.length), a ≠ b → Ps₁[a].InternallyDisjoint Ps₁[b]) ∧
        (Ps₁.map fun P => P.edges.length - 1).sum = N := by
  classical
  have hex_ge2 : ∃ idx : Fin Ps.length, 2 ≤ Ps[idx].edges.length := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ p ∈ Ps.map (fun P => P.edges.length - 1), p = 0 := by
      intro p hp
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hP
      have hlt2 : Ps[idx].edges.length < 2 := hnone ⟨idx, hidx⟩
      omega
    have h0 : (Ps.map fun P => P.edges.length - 1).sum = 0 := List.sum_eq_zero hall0
    omega
  obtain ⟨idx, hidx_ge2⟩ := hex_ge2
  let P₀ := Ps[idx]
  have hP₀_len : 2 ≤ P₀.edges.length := hidx_ge2
  let x : Fin NM.F := P₀.edges[0]'(by omega)
  have hx_head : x = P₀.edges.head P₀.hne := by rw [List.head_eq_getElem_zero]
  have hx_lab : NM.lab x = some P₀.u := by rw [hx_head]; exact P₀.hstart
  have hnonloop : ¬ NM.SameVertex x (NM.t0 x) := by
    have h := P₀.hdistinct_start 0 (by omega); rwa [← hx_head] at h
  have hunlab_x : NM.lab (NM.t0 x) = none := P₀.hunlab 0 (by omega)
  let NM₁ := NM.contractSimpleEdge hNM.1 x hnonloop (hdeg x) (hdeg (NM.t0 x))
  have hval_t0 : ∀ y : Fin NM₁.F,
      NM.toMap.contractVal hNM.1 x (NM₁.t0 y) = NM.t0 (NM.toMap.contractVal hNM.1 x y) :=
    Map.contractSimpleEdge_val_t0 hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))
  have hsurv_of_not_t0 : ∀ z : Fin NM.F, ¬ NM.SameVertex (NM.t0 x) z →
      ¬ NM.SameVertex (NM.t0 x) (NM.t0 z) → ¬ NM.SameEdge x z := by
    intro z hz1 hz2 hse
    rw [Map.sameEdge_iff hNM.1] at hse
    rcases hse with rfl | rfl | rfl | rfl
    · exact hz2 (NM.toMap.sameVertex_refl _)
    · exact hz1 (NM.toMap.sameVertex_refl _)
    · exact hz2 (by rw [hNM.1.t0_t2]; exact NM.toMap.sameVertex_t2 (NM.t0 x))
    · exact hz1 (by rw [hNM.1.t0_t2]; exact NM.toMap.sameVertex_t2 (NM.t0 x))
  have hvf_surv : ∀ i : Fin k, ¬ NM.SameEdge x (vf i) := by
    intro i hse
    have ⟨hf1, hf2⟩ := P₀.havoid 0 (by omega) i
    rw [Map.sameEdge_iff hNM.1] at hse
    rcases hse with h | h | h | h
    · exact hf1 (by rw [h]; exact NM.toMap.sameFace_refl _)
    · exact hf1 (by rw [h]; exact NM.toMap.sameFace_t0 x)
    · exact hf2 (by rw [h]; exact NM.toMap.sameFace_refl _)
    · exact hf2 (by rw [h]; exact NM.toMap.sameFace_t0 _)
  let vf₁ : Fin k → Fin NM₁.F := fun i => NM.toMap.contractFlag hNM.1 x (vf i) (hvf_surv i)
  have htail_surv : ∀ (j : ℕ) (hj : j + 1 < P₀.edges.length), ¬ NM.SameEdge x (P₀.edges[j + 1]'hj) := by
    intro j hj hse
    have hne_end : ¬ NM.SameVertex (NM.t0 x) (NM.t0 (P₀.edges[j + 1]'hj)) :=
      P₀.hdistinct 0 (j + 1) (by omega) hj (by omega)
    have hne_start : ¬ NM.SameVertex x (NM.t0 (P₀.edges[j + 1]'hj)) := by
      rw [hx_head]; exact P₀.hdistinct_start (j + 1) hj
    rw [Map.sameEdge_iff hNM.1] at hse
    rcases hse with h | h | h | h
    · exact hne_end (by rw [h]; exact NM.toMap.sameVertex_refl _)
    · exact hne_start (by rw [h, hNM.1.t0_t0]; exact NM.toMap.sameVertex_refl _)
    · exact hne_end (by rw [h, hNM.1.t0_t2]; exact NM.toMap.sameVertex_t2 (NM.t0 x))
    · exact hne_start (by rw [h, hNM.1.t0_t0]; exact NM.toMap.sameVertex_t2 x)
  have hother_surv : ∀ (a : Fin Ps.length) (ha : a ≠ idx) (l : ℕ) (hl : l < Ps[a].edges.length),
      ¬ NM.SameEdge x (Ps[a].edges[l]'hl) := fun a ha l hl =>
    hsurv_of_not_t0 _ (hdisj idx a ha.symm 0 (by omega) l hl).1 (hdisj idx a ha.symm 0 (by omega) l hl).2
  have hlab_eq_nm : ∀ {u w : Fin NM.F}, NM.SameVertex u w → NM.lab u = NM.lab w := by
    intro u w h
    rw [Map.sameVertex_iff_eqvGen] at h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih' => exact ih'.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel p q hpq => rcases hpq with rfl | rfl; exact (hNM.2.1 p).1.symm; exact (hNM.2.1 p).2.symm
  obtain ⟨P_idx, hP_idx_u, hP_idx_v, hP_idx_e⟩ :=
    contractPath_dropFirst hNM hdeg P₀ hP₀_len hnonloop hvf_surv htail_surv
  have hP_other : ∀ (a : Fin Ps.length) (ha : a ≠ idx), ∃ P' : ContractPath NM₁ vf₁,
      P'.u = Ps[a].u ∧ P'.v = Ps[a].v ∧
      P'.edges = List.ofFn (fun (j : Fin Ps[a].edges.length) =>
        NM.toMap.contractFlag hNM.1 x (Ps[a].edges[j.1]'j.2) (hother_surv a ha j.1 j.2)) :=
    fun a ha => contractPath_mapOther hNM hdeg x hnonloop hvf_surv Ps[a]
      (fun l hl => hdisj idx a ha.symm 0 (by omega) l hl) (hother_surv a ha)
  let mapPath : Fin Ps.length → ContractPath NM₁ vf₁ := fun a =>
    if ha : a = idx then P_idx else (hP_other a ha).choose
  have hmap_uv : ∀ a, (mapPath a).u = Ps[a].u ∧ (mapPath a).v = Ps[a].v := fun a => by
    by_cases ha : a = idx
    · subst a; simp only [mapPath, ↓reduceDIte]; exact ⟨hP_idx_u, hP_idx_v⟩
    · simp only [mapPath, ha, ↓reduceDIte]; exact ⟨(hP_other a ha).choose_spec.1, (hP_other a ha).choose_spec.2.1⟩
  have hmap_idx : (mapPath idx).edges = List.ofFn (fun (j : Fin (P₀.edges.length - 1)) =>
      NM.toMap.contractFlag hNM.1 x (P₀.edges[j.1 + 1]'(by omega)) (htail_surv j.1 (by omega))) := by
    simp only [mapPath, ↓reduceDIte]; exact hP_idx_e
  have hmap_ne : ∀ (a : Fin Ps.length) (ha : a ≠ idx),
      (mapPath a).edges = List.ofFn (fun (j : Fin Ps[a].edges.length) =>
        NM.toMap.contractFlag hNM.1 x (Ps[a].edges[j.1]'j.2) (hother_surv a ha j.1 j.2)) := fun a ha => by
    simp only [mapPath, ha, ↓reduceDIte]; exact (hP_other a ha).choose_spec.2.2
  let Ps₁ : List (ContractPath NM₁ vf₁) := List.ofFn mapPath
  have hlen_Ps₁ : Ps₁.length = Ps.length := List.length_ofFn
  refine ⟨NM₁, vf₁, Ps₁,
    NodeMap.contractSimpleEdge_isValid hNM hnonloop (hdeg x) (hdeg (NM.t0 x)),
    Map.contractSimpleEdge_deg_ge_two hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x)) hdeg,
    Map.contractSimpleEdge_eulerChar hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x)),
    NodeMap.contractSimpleEdge_isNode_iff hNM hnonloop (hdeg x) (hdeg (NM.t0 x)) hunlab_x,
    ?_, ?_, hlen_Ps₁, ?_, ?_, ?_⟩
  · intro i j hij hsf
    rw [Map.contractSimpleEdge_sameFace_iff hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at hsf
    simp only [vf₁, Map.contractVal_contractFlag] at hsf
    exact hvd i j hij hsf
  · intro i
    have ⟨hf1, hf2⟩ := P₀.havoid 0 (by omega) i
    exact NodeMap.contractSimpleEdge_appearsAround_untouched hNM hnonloop (hdeg x) (hdeg (NM.t0 x))
      hunlab_x (by simpa [vf₁] using hf1) (by simpa [vf₁] using hf2) (by simpa [vf₁] using hva i)
  · intro a
    simp only [Ps₁, List.getElem_ofFn]; exact hmap_uv a
  · intro a b hab j hj l hl
    let a' : Fin Ps.length := ⟨a.1, hlen_Ps₁ ▸ a.2⟩
    let b' : Fin Ps.length := ⟨b.1, hlen_Ps₁ ▸ b.2⟩
    have hab' : a' ≠ b' := fun h => hab (Fin.ext (congrArg (Fin.val : Fin Ps.length → ℕ) h))
    have ha_eq : Ps₁[a] = mapPath a' := by simp [Ps₁, a']
    have hb_eq : Ps₁[b] = mapPath b' := by simp [Ps₁, b']
    have hj_m : j + 1 < (mapPath a').edges.length := by rw [← ha_eq]; exact hj
    have hl_m : l < (mapPath b').edges.length := by rw [← hb_eq]; exact hl
    have hwa : ∀ (a'' : Fin Ps.length) (hj_m' : j + 1 < (mapPath a'').edges.length),
        ∃ (j₀ : ℕ) (hj₀ : j₀ + 1 < Ps[a''].edges.length),
        NM.toMap.contractVal hNM.1 x (NM₁.t0 ((mapPath a'').edges[j]'(by omega))) =
          NM.t0 (Ps[a''].edges[j₀]'(by omega)) ∧
        ¬ NM.SameVertex x (NM.t0 (Ps[a''].edges[j₀]'(by omega))) ∧
        ¬ NM.SameVertex (NM.t0 x) (NM.t0 (Ps[a''].edges[j₀]'(by omega))) := by
      intro a'' hj_m'
      by_cases ha : a'' = idx
      · subst a''
        have hj'' : j + 1 + 1 < P₀.edges.length := by rw [hmap_idx, List.length_ofFn] at hj_m'; omega
        refine ⟨j + 1, hj'', ?_, ?_, ?_⟩
        · rw [hval_t0]; congr 1
          have hget : (mapPath idx).edges[j]'(by omega) =
              NM.toMap.contractFlag hNM.1 x (P₀.edges[j + 1]'(by omega)) (htail_surv j (by omega)) := by
            simp only [hmap_idx, List.getElem_ofFn]
          rw [hget, Map.contractVal_contractFlag]
        · intro hsv
          have h1 := (hlab_eq_nm hsv).symm.trans hx_lab
          rw [P₀.hunlab (j + 1) hj''] at h1; cases h1
        · exact P₀.hdistinct 0 (j + 1) (by omega) (by omega) (by omega)
      · have hj'' : j + 1 < Ps[a''].edges.length := by rw [hmap_ne a'' ha, List.length_ofFn] at hj_m'; exact hj_m'
        refine ⟨j, hj'', ?_, ?_, ?_⟩
        · rw [hval_t0]; congr 1
          have hget : (mapPath a'').edges[j]'(by omega) =
              NM.toMap.contractFlag hNM.1 x (Ps[a''].edges[j]'(by omega)) (hother_surv a'' ha j (by omega)) := by
            simp only [hmap_ne a'' ha, List.getElem_ofFn]
          rw [hget, Map.contractVal_contractFlag]
        · intro hsv
          have h1 := (hlab_eq_nm hsv).symm.trans hx_lab
          rw [Ps[a''].hunlab j hj''] at h1; cases h1
        · exact (hdisj idx a'' (Ne.symm ha) 0 (by omega) j (by omega)).2
    have hwb : ∀ (b'' : Fin Ps.length) (hl_m' : l < (mapPath b'').edges.length),
        ∃ (l₀ : ℕ) (hl₀ : l₀ < Ps[b''].edges.length),
        NM.toMap.contractVal hNM.1 x ((mapPath b'').edges[l]'hl_m') = Ps[b''].edges[l₀]'hl₀ := by
      intro b'' hl_m'
      by_cases hb : b'' = idx
      · subst b''
        have hl'' : l + 1 < P₀.edges.length := by rw [hmap_idx, List.length_ofFn] at hl_m'; omega
        refine ⟨l + 1, hl'', ?_⟩
        have hget : (mapPath idx).edges[l]'hl_m' =
            NM.toMap.contractFlag hNM.1 x (P₀.edges[l + 1]'hl'') (htail_surv l hl'') := by
          simp only [hmap_idx, List.getElem_ofFn]
        rw [hget, Map.contractVal_contractFlag]
      · have hl'' : l < Ps[b''].edges.length := by rw [hmap_ne b'' hb, List.length_ofFn] at hl_m'; exact hl_m'
        refine ⟨l, hl'', ?_⟩
        have hget : (mapPath b'').edges[l]'hl_m' =
            NM.toMap.contractFlag hNM.1 x (Ps[b''].edges[l]'hl'') (hother_surv b'' hb l hl'') := by
          simp only [hmap_ne b'' hb, List.getElem_ofFn]
        rw [hget, Map.contractVal_contractFlag]
    obtain ⟨j₀, hj₀, hval_a, hna1, hna2⟩ := hwa a' hj_m
    obtain ⟨l₀, hl₀, hval_b⟩ := hwb b' hl_m
    obtain ⟨hd1, hd2⟩ := hdisj a' b' hab' j₀ hj₀ l₀ hl₀
    have he_a : Ps₁[a].edges[j]'(by omega) = (mapPath a').edges[j]'(by omega) := by simp only [ha_eq]
    have he_b : Ps₁[b].edges[l]'hl = (mapPath b').edges[l]'hl_m := by simp only [hb_eq]
    have h1 : NM.toMap.contractVal hNM.1 x (NM₁.t0 (Ps₁[a].edges[j]'(by omega))) =
        NM.t0 (Ps[a'].edges[j₀]'(by omega)) := by rw [he_a]; exact hval_a
    have h2a : NM.toMap.contractVal hNM.1 x (Ps₁[b].edges[l]'hl) = Ps[b'].edges[l₀]'hl₀ := by
      rw [he_b]; exact hval_b
    constructor
    · intro hsv
      rw [Map.contractSimpleEdge_sameVertex_iff hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at hsv
      rw [h1, h2a] at hsv
      rcases hsv with h | ⟨h' | h', _⟩
      · exact hd1 h
      · exact hna1 h'
      · exact hna2 h'
    · intro hsv
      rw [Map.contractSimpleEdge_sameVertex_iff hNM.1 hnonloop (hdeg x) (hdeg (NM.t0 x))] at hsv
      have h2 : NM.toMap.contractVal hNM.1 x (NM₁.t0 (Ps₁[b].edges[l]'hl)) =
          NM.t0 (Ps[b'].edges[l₀]'hl₀) := by rw [hval_t0, h2a]
      rw [h1, h2] at hsv
      rcases hsv with h | ⟨h' | h', _⟩
      · exact hd2 h
      · exact hna1 h'
      · exact hna2 h'
  · have hsum_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ), (List.ofFn f).sum = ∑ a : Fin n, f a := by
      intro n
      induction n with
      | zero => intro f; simp
      | succ n ih => intro f; rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]
    have hlen_map : ∀ a : Fin Ps.length,
        (mapPath a).edges.length - 1 =
          if a = idx then Ps[a].edges.length - 2 else Ps[a].edges.length - 1 := by
      intro a
      by_cases ha : a = idx
      · subst a; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hmap_idx, List.length_ofFn]
        change (P₀.edges.length - 1) - 1 = P₀.edges.length - 2; omega
      · rw [ite_eq_right_iff.mpr (fun h => absurd h ha), hmap_ne a ha, List.length_ofFn]
    have hsum_eq : (Ps₁.map fun P => P.edges.length - 1).sum =
        ∑ a : Fin Ps.length, ((mapPath a).edges.length - 1) := by
      dsimp only [Ps₁]; rw [List.map_ofFn, hsum_ofFn]; rfl
    have hsum_old : (Ps.map fun P => P.edges.length - 1).sum =
        ∑ a : Fin Ps.length, (Ps[a].edges.length - 1) := by
      rw [← hsum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hsum_eq]
    have h1 := Finset.add_sum_erase Finset.univ (fun a : Fin Ps.length => (mapPath a).edges.length - 1) (Finset.mem_univ idx)
    have h2 := Finset.add_sum_erase Finset.univ (fun a : Fin Ps.length => Ps[a].edges.length - 1) (Finset.mem_univ idx)
    have hrest : ∑ a ∈ Finset.univ.erase idx, ((mapPath a).edges.length - 1) =
        ∑ a ∈ Finset.univ.erase idx, (Ps[a].edges.length - 1) :=
      Finset.sum_congr rfl fun a ha => by
        rw [hlen_map a, ite_eq_right_iff.mpr (fun h => absurd h (Finset.ne_of_mem_erase ha))]
    have hidx_eq : (mapPath idx).edges.length - 1 + 1 = Ps[idx].edges.length - 1 := by
      rw [hlen_map idx, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; omega
    omega

/-- Contract all internal edges of a list of internally disjoint `ContractPath`s in a
minimum-degree-2 `NodeMap`, then mark the resulting single edges real to obtain a valid `BaseMap`. -/
theorem NodeMap.contractDisjointPaths {NM₀ : NodeMap} (hNM₀ : NM₀.IsValid)
    (hdeg₀ : ∀ z, NM₀.t1 z ≠ NM₀.t2 z)
    {k : ℕ} (vf₀ : Fin k → Fin NM₀.F) (t : Fin k → List ℕ)
    (hvdisj : ∀ i j : Fin k, i ≠ j → ¬ NM₀.SameFace (vf₀ i) (vf₀ j))
    (hvapp : ∀ i : Fin k, NM₀.AppearsAround (vf₀ i) (t i))
    (Ps₀ : List (ContractPath NM₀ vf₀))
    (hdisj₀ : ∀ (a b : Fin Ps₀.length), a ≠ b → Ps₀[a].InternallyDisjoint Ps₀[b])
    (hpairs₀ : ∀ (a b : Fin Ps₀.length), a ≠ b → s(Ps₀[a].u, Ps₀[a].v) ≠ s(Ps₀[b].u, Ps₀[b].v)) :
    ∃ (M : BaseMap) (vf : Fin k → Fin M.F),
      M.IsValid ∧
      M.eulerChar = NM₀.eulerChar ∧
      (∀ w, M.IsNode w ↔ NM₀.IsNode w) ∧
      (∀ a b, M.BaseAdj a b ↔
        ∃ P ∈ Ps₀, (a = P.u ∧ b = P.v) ∨ (a = P.v ∧ b = P.u)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ M.SameFace (vf i) (vf j)) ∧
      (∀ i : Fin k, M.AppearsAround (vf i) (t i)) := by
  have hcontract : ∀ (N : ℕ) (NM : NodeMap), NM.IsValid → (∀ z, NM.t1 z ≠ NM.t2 z) →
      ∀ (vf : Fin k → Fin NM.F),
      (∀ i j : Fin k, i ≠ j → ¬ NM.SameFace (vf i) (vf j)) →
      (∀ i : Fin k, NM.AppearsAround (vf i) (t i)) →
      ∀ (Ps : List (ContractPath NM vf)),
      (∀ (a b : Fin Ps.length), a ≠ b → Ps[a].InternallyDisjoint Ps[b]) →
      (Ps.map fun P => P.edges.length - 1).sum = N →
      ∃ (NM' : NodeMap) (vf' : Fin k → Fin NM'.F) (es : Fin Ps.length → Fin NM'.F),
        NM'.IsValid ∧
        NM'.eulerChar = NM.eulerChar ∧
        (∀ w, NM'.IsNode w ↔ NM.IsNode w) ∧
        (∀ i j : Fin k, i ≠ j → ¬ NM'.SameFace (vf' i) (vf' j)) ∧
        (∀ i : Fin k, NM'.AppearsAround (vf' i) (t i)) ∧
        (∀ a : Fin Ps.length, NM'.lab (es a) = some Ps[a].u ∧ NM'.lab (NM'.t0 (es a)) = some Ps[a].v) := by
    intro N
    induction N with
    | zero =>
      intro NM hNM _ vf hvd hva Ps _ hsum
      refine ⟨NM, vf, fun a => Ps[a].edges.head Ps[a].hne, hNM, rfl, fun _ => Iff.rfl, hvd, hva, ?_⟩
      intro a
      have hlen1 : Ps[a].edges.length = 1 := by
        have hle0 : Ps[a].edges.length - 1 ≤ (Ps.map fun P => P.edges.length - 1).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨Ps[a], List.getElem_mem a.2, rfl⟩)
        have hpos : 0 < Ps[a].edges.length := List.length_pos_of_ne_nil Ps[a].hne
        omega
      have hlast : Ps[a].edges.getLast Ps[a].hne = Ps[a].edges.head Ps[a].hne := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]; congr 1; omega
      exact ⟨Ps[a].hstart, by dsimp only; rw [← hlast]; exact Ps[a].hend⟩
    | succ N ih =>
      intro NM hNM hdeg vf hvd hva Ps hdisj hsum
      obtain ⟨NM₁, vf₁, Ps₁, hNM₁, hdeg₁, heul₁, hnod₁, hvd₁, hva₁, hlen₁, huv₁, hdisj₁, hsum₁⟩ :=
        contractDisjointPaths_step hNM hdeg vf t hvd hva Ps hdisj hsum
      obtain ⟨NM', vf', es', hNM', heul', hnod', hvd', hva', hlab'⟩ :=
        ih NM₁ hNM₁ hdeg₁ vf₁ hvd₁ hva₁ Ps₁ hdisj₁ hsum₁
      refine ⟨NM', vf', fun a => es' ⟨a.1, hlen₁.symm ▸ a.2⟩, hNM',
        heul'.trans heul₁, fun w => (hnod' w).trans (hnod₁ w), hvd', hva', fun a => ?_⟩
      have ha' := hlab' ⟨a.1, hlen₁.symm ▸ a.2⟩
      exact ⟨ha'.1.trans (congrArg some (huv₁ a).1), ha'.2.trans (congrArg some (huv₁ a).2)⟩
  -- Run the contraction loop!
  obtain ⟨NM₁, vf₁, es₁, hNM₁, heul₁, hnod₁, hvd₁, hva₁, hlab₁⟩ :=
    hcontract _ NM₀ hNM₀ hdeg₀ vf₀ hvdisj hvapp Ps₀ hdisj₀ rfl
  -- Step 2: Build initial `BaseMap` with `real := fun _ => false` and mark `es₁ 0, …, es₁ (m-1)` real!
  let M_init : BaseMap := { toNodeMap := NM₁, real := fun _ => false }
  have hM_init : M_init.IsValid :=
    ⟨hNM₁, fun _ => ⟨rfl, rfl⟩, fun _ h => absurd h Bool.false_ne_true,
      fun _ _ h => absurd h Bool.false_ne_true⟩
  have hmark : ∀ (n : ℕ) (hn : n ≤ Ps₀.length),
      ∃ M : BaseMap,
        M.toNodeMap = NM₁ ∧ M.IsValid ∧
        ∀ a b : ℕ, M.BaseAdj a b ↔
          ∃ (idx : Fin Ps₀.length), idx.1 < n ∧
            ((a = Ps₀[idx].u ∧ b = Ps₀[idx].v) ∨ (a = Ps₀[idx].v ∧ b = Ps₀[idx].u)) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨M_init, rfl, hM_init, fun a b => by
        simp only [M_init, BaseMap.BaseAdj, Bool.false_eq_true, false_and, exists_false,
          Nat.not_lt_zero]⟩
    | succ n ih =>
      intro hn
      obtain ⟨M, hM_eq, hM_val, hM_adj⟩ := ih (by omega)
      let idx : Fin Ps₀.length := ⟨n, hn⟩
      let x : Fin M.F := hM_eq.symm ▸ es₁ idx
      have hx_u : M.lab x = some Ps₀[idx].u := by
        cases M with | mk toNM real => cases hM_eq; exact (hlab₁ idx).1
      have hx_v : M.lab (M.t0 x) = some Ps₀[idx].v := by
        cases M with | mk toNM real => cases hM_eq; exact (hlab₁ idx).2
      have hnadj : ¬ M.BaseAdj Ps₀[idx].u Ps₀[idx].v := by
        rw [hM_adj]
        rintro ⟨j, hjlt, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hne : j ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          exact hpairs₀ j idx hne (by rw [h1, h2])
        · have hne : j ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          exact hpairs₀ j idx hne (by rw [h1, h2, Sym2.eq_swap])
      refine ⟨M.markReal x, hM_eq, BaseMap.markReal_isValid hM_val hx_u hx_v Ps₀[idx].huv hnadj, ?_⟩
      intro a b
      rw [BaseMap.markReal_baseAdj_iff hM_val hx_u hx_v, hM_adj]
      constructor
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, by omega, h⟩
        · exact ⟨idx, by dsimp [idx]; omega, h⟩
      · rintro ⟨j, hj, h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact Or.inl ⟨j, hlt, h⟩
        · have hjeq : j = idx := Fin.ext heq
          subst hjeq; exact Or.inr h
  obtain ⟨M, hM_eq, hM_val, hM_adj⟩ := hmark Ps₀.length le_rfl
  refine ⟨M, hM_eq.symm ▸ vf₁, hM_val, ?_, ?_, ?_, ?_, ?_⟩
  · cases M with | mk toNM real => cases hM_eq; exact heul₁
  · cases M with | mk toNM real => cases hM_eq; exact hnod₁
  · intro a b
    rw [hM_adj]
    constructor
    · rintro ⟨idx, _, h⟩; exact ⟨Ps₀[idx], List.getElem_mem idx.2, h⟩
    · rintro ⟨P, hP, h⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
      exact ⟨⟨j, hj⟩, hj, h⟩
  · cases M with | mk toNM real => cases hM_eq; exact hvd₁
  · cases M with | mk toNM real => cases hM_eq; exact hva₁

end

end MinorDecomp
