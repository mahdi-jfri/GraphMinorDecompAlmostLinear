module

public import MinorDecomp.Wall.Lemma131MapTables
public import MinorDecomp.Nest.ScanAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete monotone-reindexed map peeling from `IsFaceSideArray` for Lemma 13.1

Bridges `IsFaceSideArray` (the output of `traceSideScan` from `MinorDecomp/Nest/ScanAlgo.lean`)
to `Map.SameFaceSide`, aligns the cycle `C` to `f_side` (`alignCycleBySide`), extracts the
monotone kept-flag list (`keptFlagsBySide`), rewires `t1` in one `O(|C|)` loop (`peelRewireLoop`),
and proves `concretePeelMap_spec` via `Map.Iso` against `NodeMap.peel_to_side_of_cycle`.
-/

namespace MinorDecomp

/-! ## Section 3: Concrete monotone-reindexed map peeling from `IsFaceSideArray` -/

@[expose] public section

/-- Align a cycle `C` to the `side = 1` side using the `0/1` array `side` from `traceSideScan`. -/
def alignCycleBySide (M : Map) (C : List (Fin M.F)) (side : List ℕ) : List (Fin M.F) :=
  C.map fun c => if side.getD c.1 0 == 1 then c else M.t2 c

/-- Monotone list of flags kept when peeling `M` to the `side = 1` side: `z` is kept iff
`side[z] = 1 ∨ side[t2 z] = 1`. -/
def keptFlagsBySide (M : Map) (side : List ℕ) : List (Fin M.F) :=
  (List.finRange M.F).filter fun z => (side.getD z.1 0 == 1) || (side.getD (M.t2 z).1 0 == 1)

/-- Concrete `τ₁` partner (in old flag coordinates) of a kept flag when peeling `M` along an
aligned cycle `C'` (`C' ⊆ side = 1`): flags on the peeled boundary face `t2(C')` are rewired along
the new boundary face, and all strictly interior flags keep `M.t1`. -/
def concretePeelT1Old (M : Map) (C' : List (Fin M.F)) (z : Fin M.F) : Fin M.F :=
  if hL : 0 < C'.length then
    match C'.findIdx? (fun c => decide (M.t0 (M.t2 c) = z)) with
    | some i => M.t2 (C'[(i + 1) % C'.length]'(Nat.mod_lt _ hL))
    | none =>
      match C'.findIdx? (fun c => decide (M.t2 c = z)) with
      | some i => M.t0 (M.t2 (C'[(i + C'.length - 1) % C'.length]'(Nat.mod_lt _ hL)))
      | none => M.t1 z
  else M.t1 z

/-- Concrete peeled `NodeMap` on `Fin kept.length`, obtained by monotone reindexing via `kept`
and rewiring `t1` along the boundary face `t2(C')`. -/
def concretePeelMap (M : NodeMap) (C' : List (Fin M.F)) (kept : List (Fin M.F)) : NodeMap where
  F := kept.length
  t0 x :=
    let j := kept.idxOf (M.t0 kept[x])
    if hj : j < kept.length then ⟨j, hj⟩ else x
  t1 x :=
    let j := kept.idxOf (concretePeelT1Old M.toMap C' kept[x])
    if hj : j < kept.length then ⟨j, hj⟩ else x
  t2 x :=
    let j := kept.idxOf (M.t2 kept[x])
    if hj : j < kept.length then ⟨j, hj⟩ else x
  lab x := M.lab kept[x]

/-- The cycle-edge mark array `onC` of length `M.F` for a cycle `C`. -/
def cycleMarkArray (M : Map) (C : List (Fin M.F)) : List ℕ :=
  (List.finRange M.F).map fun z =>
    if C.any (fun c => decide (z = c ∨ z = M.t0 c ∨ z = M.t2 c ∨ z = M.t0 (M.t2 c))) then 1 else 0

end

public section

lemma cycleMarkArray_spec {M : Map} (hM : M.IsClosed) (C : List (Fin M.F)) :
    (cycleMarkArray M C).length = M.F ∧
    ∀ z : Fin M.F, ((cycleMarkArray M C).getD z.1 0 ≠ 0 ↔ M.OnCycle C z) ∧
      ((cycleMarkArray M C).getD z.1 0 = 0 ∨ (cycleMarkArray M C).getD z.1 0 = 1) := by
  refine ⟨by simp [cycleMarkArray], fun z => ?_⟩
  have hget : (cycleMarkArray M C).getD z.1 0 =
      if C.any (fun c => decide (z = c ∨ z = M.t0 c ∨ z = M.t2 c ∨ z = M.t0 (M.t2 c))) then 1 else 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [cycleMarkArray, z.2])]
    simp [cycleMarkArray]
  rw [hget]
  constructor
  · split_ifs with h
    · simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨c, hc, h4⟩ := h
      refine ⟨c, hc, (M.sameEdge_iff hM).mpr h4⟩
    · simp only [ne_eq, not_true_eq_false, false_iff]
      rintro ⟨c, hc, hse⟩
      exact h (List.any_eq_true.mpr ⟨c, hc, decide_eq_true ((M.sameEdge_iff hM).mp hse)⟩)
  · split_ifs <;> simp

lemma alignCycleBySide_eq {M : Map} (C : List (Fin M.F)) (f_side : Fin M.F) (side : List ℕ)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide C f_side z) :
    alignCycleBySide M C side = M.alignCycleToSide C f_side := by
  unfold alignCycleBySide Map.alignCycleToSide
  apply List.map_congr_left
  intro c _
  by_cases hs : M.SameFaceSide C f_side c
  · have h1 : side.getD c.1 0 = 1 := (hside c).mpr hs
    simp only [h1, beq_self_eq_true, ↓reduceIte, hs]
  · have h0 : side.getD c.1 0 ≠ 1 := fun h => hs ((hside c).mp h)
    simp only [beq_iff_eq, h0, ↓reduceIte, hs]

lemma keptFlagsBySide_spec {M : Map} (C : List (Fin M.F)) (f_side : Fin M.F) (side : List ℕ)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide C f_side z) :
    (keptFlagsBySide M side).Nodup ∧
    (∀ z : Fin M.F, z ∈ keptFlagsBySide M side ↔
      M.SameFaceSide C f_side z ∨ M.SameFaceSide C f_side (M.t2 z)) := by
  refine ⟨(List.nodup_finRange M.F).filter _, fun z => ?_⟩
  simp only [keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and,
    Bool.or_eq_true, beq_iff_eq]
  exact or_congr (hside z) (hside (M.t2 z))

private lemma concretePeelT1Old_spec {M : Map} (hM : M.IsClosed) {C' : List (Fin M.F)}
    (hC' : M.IsCycle C') :
    let L := C'.length
    have hL : 0 < L := hC'.1
    (∀ j : Fin L, concretePeelT1Old M C' (M.t0 (M.t2 (C'[j.1]'j.2))) =
      M.t2 (C'[(j.1 + 1) % L]'(Nat.mod_lt _ hL))) ∧
    (∀ j : Fin L, concretePeelT1Old M C' (M.t2 (C'[j.1]'j.2)) =
      M.t0 (M.t2 (C'[(j.1 + L - 1) % L]'(Nat.mod_lt _ hL)))) ∧
    (∀ z : Fin M.F, (∀ c ∈ C', z ≠ M.t2 c ∧ z ≠ M.t0 (M.t2 c)) →
      concretePeelT1Old M C' z = M.t1 z) := by
  intro L hL
  have hfind_uniq : ∀ (p : Fin M.F → Bool) (j : Fin L),
      p (C'[j.1]'j.2) = true → (∀ k : Fin L, p (C'[k.1]'k.2) = true → k = j) →
      C'.findIdx? p = some j.1 := by
    intro p j hpj huniq
    have hlt : C'.findIdx p < C'.length :=
      List.findIdx_lt_length_of_exists ⟨C'[j.1]'j.2, List.getElem_mem j.2, hpj⟩
    have hp := List.findIdx_getElem (w := hlt)
    have heq : (⟨C'.findIdx p, hlt⟩ : Fin L) = j := huniq ⟨C'.findIdx p, hlt⟩ hp
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨j.2, hpj, fun k hk => ?_⟩
    cases hpk : p (C'[k]'(by wr_omega))
    · simp
    · have : (⟨k, by wr_omega⟩ : Fin L) = j := huniq ⟨k, by wr_omega⟩ hpk
      have : k = j.1 := congrArg Fin.val this; wr_omega
  refine ⟨fun j => ?_, fun j => ?_, fun z hz => ?_⟩
  · have hf : C'.findIdx? (fun c => decide (M.t0 (M.t2 c) = M.t0 (M.t2 (C'[j.1]'j.2)))) = some j.1 := by
      apply hfind_uniq _ j (by simp)
      intro k hk
      simp only [decide_eq_true_eq] at hk
      by_contra hne
      have hse1 : M.SameEdge (C'[k.1]'k.2) (M.t0 (M.t2 (C'[k.1]'k.2))) := (M.sameEdge_t2 _).trans (M.sameEdge_t0 _)
      have hse2 : M.SameEdge (C'[j.1]'j.2) (M.t0 (M.t2 (C'[j.1]'j.2))) := (M.sameEdge_t2 _).trans (M.sameEdge_t0 _)
      exact hC'.2.2.1 k j hne (hse1.trans (hk ▸ hse2.symm))
    unfold concretePeelT1Old
    rw [dif_pos hL, hf]
  · have hf1 : C'.findIdx? (fun c => decide (M.t0 (M.t2 c) = M.t2 (C'[j.1]'j.2))) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro c hc
      simp only [decide_eq_false_iff_not]
      intro heq
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hrj : (⟨r, hr⟩ : Fin L) = j
      · cases hrj; exact hM.t0_ne _ heq
      · have hse1 : M.SameEdge (C'[r]'hr) (M.t0 (M.t2 (C'[r]'hr))) := (M.sameEdge_t2 _).trans (M.sameEdge_t0 _)
        exact hC'.2.2.1 ⟨r, hr⟩ j hrj (hse1.trans (heq ▸ (M.sameEdge_t2 _).symm))
    have hf2 : C'.findIdx? (fun c => decide (M.t2 c = M.t2 (C'[j.1]'j.2))) = some j.1 := by
      apply hfind_uniq _ j (by simp)
      intro k hk
      simp only [decide_eq_true_eq] at hk
      by_contra hne
      exact hC'.2.2.1 k j hne ((M.sameEdge_t2 _).trans (hk ▸ (M.sameEdge_t2 _).symm))
    unfold concretePeelT1Old
    rw [dif_pos hL, hf1, hf2]
  · have hf1 : C'.findIdx? (fun c => decide (M.t0 (M.t2 c) = z)) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro c hc; simp only [decide_eq_false_iff_not]; exact (hz c hc).2.symm
    have hf2 : C'.findIdx? (fun c => decide (M.t2 c = z)) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro c hc; simp only [decide_eq_false_iff_not]; exact (hz c hc).1.symm
    unfold concretePeelT1Old
    split_ifs <;> simp [hf1, hf2]

/-- **Concrete cycle-side peeling theorem:** `concretePeelMap M C' kept` satisfies all properties
of `NodeMap.peel_to_side_of_cycle` directly with the concrete monotone bijection `e ⟨z, hz⟩ = ⟨kept.idxOf z, _⟩`. -/
theorem concretePeelMap_spec {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (f_side : Fin M.F) (side : List ℕ)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z) :
    let C' := M.toMap.alignCycleToSide C f_side
    let keep : Fin M.F → Prop := fun z =>
      M.toMap.SameFaceSide C' f_side z ∨ M.toMap.SameFaceSide C' f_side (M.t2 z)
    let kept := keptFlagsBySide M.toMap side
    let M' := concretePeelMap M C' kept
    ∃ (e : {z : Fin M.F // keep z} ≃ Fin M'.F) (f_C' : Fin M'.F),
      (∀ z : {z : Fin M.F // keep z}, (e z).1 = kept.idxOf z.1) ∧
      (∀ x : Fin M'.F, (e.symm x).1 = kept[x]) ∧
      f_C'.1 = kept.idxOf (M.t2 (C'[0]'(by rw [Map.alignCycleToSide_length]; exact hC.1))) ∧
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ z : {z : Fin M.F // keep z}, M'.lab (e z) = M.lab z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t0 (e z))).1 = M.t0 z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t2 (e z))).1 = M.t2 z.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameVertex (e a) (e b) ↔ M.SameVertex a.1 b.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameEdge (e a) (e b) ↔ M.SameEdge a.1 b.1) ∧
      M'.faceLength f_C' = C'.length ∧
      (∀ i : Fin C'.length,
        (e.symm (M'.faceStep^[i.1] f_C')).1 = M.t2 C'[i] ∧
        M'.lab (M'.faceStep^[i.1] f_C') = M.lab C'[i]) ∧
      (∀ f : Fin M.F, M.toMap.SameFaceSide C' f_side f →
        ∃ hf : keep f,
          ¬ M'.SameFace f_C' (e ⟨f, hf⟩) ∧
          (∀ n : ℕ, (e.symm (M'.faceStep^[n] (e ⟨f, hf⟩))).1 = M.faceStep^[n] f) ∧
          M'.faceLength (e ⟨f, hf⟩) = M.faceLength f ∧
          (∀ w : {z : Fin M.F // keep z}, M'.SameFace (e ⟨f, hf⟩) (e w) ↔ M.SameFace f w.1) ∧
          (∀ ω : List ℕ, M.AppearsAround f ω → M'.AppearsAround (e ⟨f, hf⟩) ω)) := by
  intro C' keep kept M'
  have hC'_cyc : M.toMap.IsCycle C' := M.toMap.alignCycleToSide_isCycle hM.1 hC f_side
  have hC'_side : ∀ c ∈ C', M.toMap.SameFaceSide C' f_side c :=
    M.toMap.alignCycleToSide_on_side hM.1 hχ hC f_side
  have hC'_sfs := M.toMap.alignCycleToSide_sameFaceSide_iff C f_side
  obtain ⟨_, hC'_sep, _⟩ := Map.cycle_two_sides hM.1 hχ hC'_cyc
  obtain ⟨M_abs, e_abs, f_abs, hMav, hMaχ, hlab_a, ht0_a, ht2_a, hsv_a, hse_a, hfl_a, hiter_a, hface_a⟩ :=
    M.peel_to_side_of_cycle hM hχ hC'_cyc hC'_side
  obtain ⟨hkept_nd, hkept_mem0⟩ := keptFlagsBySide_spec C f_side side hside
  have hkept_mem : ∀ z : Fin M.F, z ∈ kept ↔ keep z := fun z =>
    (hkept_mem0 z).trans (or_congr (hC'_sfs _ _).symm (hC'_sfs _ _).symm)
  let e : {z : Fin M.F // keep z} ≃ Fin M'.F :=
    { toFun := fun z => ⟨kept.idxOf z.1, List.idxOf_lt_length_of_mem ((hkept_mem z.1).mpr z.2)⟩
      invFun := fun x => ⟨kept[x], (hkept_mem _).mp (List.getElem_mem x.2)⟩
      left_inv := fun z => Subtype.ext (List.getElem_idxOf _)
      right_inv := fun x => Fin.ext (List.Nodup.idxOf_getElem hkept_nd x.1 x.2) }
  have hL : 0 < C'.length := hC'_cyc.1
  have ht1_spec := concretePeelT1Old_spec hM.1 hC'_cyc
  -- Match `M_abs.t1` with `concretePeelT1Old`:
  have ht1_a : ∀ z : {z : Fin M.F // keep z},
      (e_abs.symm (M_abs.t1 (e_abs z))).1 = concretePeelT1Old M.toMap C' z.1 := by
    intro z
    by_cases hs : M.toMap.SameFaceSide C' f_side z.1
    · have hnot_t2 : ∀ c ∈ C', z.1 ≠ M.t2 c ∧ z.1 ≠ M.t0 (M.t2 c) := fun c hc => by
        refine ⟨fun heq => hC'_sep c hc (.trans _ _ _ (hC'_side c hc).symm (heq ▸ hs)),
          fun heq => hC'_sep c hc (.trans _ _ _ (hC'_side c hc).symm
            (.trans _ z.1 _ hs (heq ▸ .rel _ _ (Or.inl (Or.inl (hM.1.t0_t0 _).symm)))))⟩
      rw [ht1_spec.2.2 z.1 hnot_t2]
      have ht0_s : M.toMap.SameFaceSide C' f_side (M.t0 z.1) :=
        .trans _ z.1 _ hs (.rel _ _ (Or.inl (Or.inl rfl)))
      obtain ⟨hf0, _, hiter0, _, _, _⟩ := hface_a (M.t0 z.1) ht0_s
      have ht0_e : M_abs.t0 (e_abs z) = e_abs ⟨M.t0 z.1, hf0⟩ := by
        apply e_abs.symm.injective; apply Subtype.ext; rw [Equiv.symm_apply_apply]; exact ht0_a z
      have hfs1 := hiter0 1
      simp only [Function.iterate_one] at hfs1
      have hmt1 : M_abs.t1 (e_abs z) = M_abs.faceStep (e_abs ⟨M.t0 z.1, hf0⟩) := by
        change _ = M_abs.t1 (M_abs.t0 (e_abs ⟨M.t0 z.1, hf0⟩))
        rw [← ht0_e, hMav.1.t0_t0]
      rw [hmt1, hfs1]
      change M.t1 (M.t0 (M.t0 z.1)) = M.t1 z.1
      rw [hM.1.t0_t0]
    · have ht2_s : M.toMap.SameFaceSide C' f_side (M.t2 z.1) := z.2.resolve_left hs
      have hon : M.toMap.OnCycle C' z.1 := by
        by_contra hnot
        have hnot2 : ¬ M.toMap.OnCycle C' (M.t2 z.1) := fun ⟨c, hc, hse⟩ =>
          hnot ⟨c, hc, hse.trans (M.sameEdge_t2 z.1).symm⟩
        exact hs (.trans _ (M.t2 z.1) _ ht2_s (.rel _ _ (Or.inr ⟨(hM.1.t2_t2 z.1).symm, hnot2⟩)))
      obtain ⟨c, hc, hse⟩ := hon
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      rcases (M.sameEdge_iff hM.1).mp hse with h1 | h2 | h3 | h4
      · exact (hs (h1 ▸ hC'_side _ (List.getElem_mem hi))).elim
      · exact (hs (.trans _ _ _ (hC'_side _ (List.getElem_mem hi)) (h2 ▸ .rel _ _ (Or.inl (Or.inl rfl))))).elim
      · -- `z.1 = M.t2 C'[i]`:
        let ip : Fin C'.length := ⟨(i + C'.length - 1) % C'.length, Nat.mod_lt _ hL⟩
        have hip_nxt : (ip.1 + 1) % C'.length = i := by
          dsimp only [ip]
          rw [Nat.mod_add_mod, show i + C'.length - 1 + 1 = i + C'.length by wr_omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have hstep_ip : M_abs.faceStep (M_abs.faceStep^[ip.1] f_abs) = M_abs.faceStep^[i] f_abs := by
          have hmod := M_abs.toMap.faceStep_iterate_mod_faceLength f_abs (ip.1 + 1)
          rw [hfl_a, hip_nxt] at hmod
          rw [← Function.iterate_succ_apply' M_abs.faceStep]; exact hmod.symm
        have heq_z : e_abs z = M_abs.faceStep^[i] f_abs := by
          apply e_abs.symm.injective; apply Subtype.ext
          rw [Equiv.symm_apply_apply, (hiter_a ⟨i, hi⟩).1]; exact h3
        have ht1_eq : M_abs.t1 (e_abs z) = M_abs.t0 (M_abs.faceStep^[ip.1] f_abs) := by
          rw [heq_z, ← hstep_ip]; change M_abs.t1 (M_abs.t1 (M_abs.t0 _)) = _; rw [hMav.1.t1_t1]
        rw [ht1_eq, h3, ht1_spec.2.1 ⟨i, hi⟩]
        have h0 := ht0_a (e_abs.symm (M_abs.faceStep^[ip.1] f_abs))
        simp only [Equiv.apply_symm_apply] at h0
        rw [h0]; exact congrArg M.t0 (hiter_a ip).1
      · -- `z.1 = M.t0 (M.t2 C'[i])`:
        let inxt : Fin C'.length := ⟨(i + 1) % C'.length, Nat.mod_lt _ hL⟩
        have hstep_i : M_abs.faceStep (M_abs.faceStep^[i] f_abs) = M_abs.faceStep^[inxt.1] f_abs := by
          have hmod := M_abs.toMap.faceStep_iterate_mod_faceLength f_abs (i + 1)
          rw [hfl_a] at hmod
          rw [← Function.iterate_succ_apply' M_abs.faceStep]; exact hmod.symm
        have heq_z : e_abs z = M_abs.t0 (M_abs.faceStep^[i] f_abs) := by
          apply e_abs.symm.injective; apply Subtype.ext; rw [Equiv.symm_apply_apply]
          have h0 := ht0_a (e_abs.symm (M_abs.faceStep^[i] f_abs))
          simp only [Equiv.apply_symm_apply] at h0
          rw [h0, h4]; exact congrArg M.t0 (hiter_a ⟨i, hi⟩).1.symm
        rw [heq_z]
        change (e_abs.symm (M_abs.faceStep (M_abs.faceStep^[i] f_abs))).1 = _
        rw [hstep_i, (hiter_a inxt).1, h4, ht1_spec.1 ⟨i, hi⟩]; rfl
  -- Build `Map.Iso M'.toMap M_abs.toMap` via `iso_equiv := e.symm.trans e_abs`:
  have hkeep_t0 : ∀ z : {z : Fin M.F // keep z}, keep (M.t0 z.1) := fun z => by
    rw [← ht0_a z]; exact (e_abs.symm _).2
  have hkeep_t1 : ∀ z : {z : Fin M.F // keep z}, keep (concretePeelT1Old M.toMap C' z.1) := fun z => by
    rw [← ht1_a z]; exact (e_abs.symm _).2
  have hkeep_t2 : ∀ z : {z : Fin M.F // keep z}, keep (M.t2 z.1) := fun z => by
    rw [← ht2_a z]; exact (e_abs.symm _).2
  let iso : Map.Iso M'.toMap M_abs.toMap := {
    equiv := e.symm.trans e_abs
    map_t0 := fun x => by
      let zx := e.symm x
      have hlt : kept.idxOf (M.t0 zx.1) < kept.length :=
        List.idxOf_lt_length_of_mem ((hkept_mem _).mpr (hkeep_t0 zx))
      have ht0_M' : M'.t0 x = ⟨kept.idxOf (M.t0 zx.1), hlt⟩ := by
        dsimp only [M', concretePeelMap, zx, e, Equiv.coe_fn_symm_mk]; exact dif_pos hlt
      rw [ht0_M']
      apply e_abs.symm.injective; apply Subtype.ext
      change (e_abs.symm (e_abs (e.symm ⟨kept.idxOf (M.t0 zx.1), hlt⟩))).1 = (e_abs.symm (M_abs.t0 (e_abs zx))).1
      rw [Equiv.symm_apply_apply, ht0_a zx]
      exact List.getElem_idxOf hlt
    map_t1 := fun x => by
      let zx := e.symm x
      have hlt : kept.idxOf (concretePeelT1Old M.toMap C' zx.1) < kept.length :=
        List.idxOf_lt_length_of_mem ((hkept_mem _).mpr (hkeep_t1 zx))
      have ht1_M' : M'.t1 x = ⟨kept.idxOf (concretePeelT1Old M.toMap C' zx.1), hlt⟩ := by
        dsimp only [M', concretePeelMap, zx, e, Equiv.coe_fn_symm_mk]; exact dif_pos hlt
      rw [ht1_M']
      apply e_abs.symm.injective; apply Subtype.ext
      change (e_abs.symm (e_abs (e.symm ⟨kept.idxOf _, hlt⟩))).1 = (e_abs.symm (M_abs.t1 (e_abs zx))).1
      rw [Equiv.symm_apply_apply, ht1_a zx]
      exact List.getElem_idxOf hlt
    map_t2 := fun x => by
      let zx := e.symm x
      have hlt : kept.idxOf (M.t2 zx.1) < kept.length :=
        List.idxOf_lt_length_of_mem ((hkept_mem _).mpr (hkeep_t2 zx))
      have ht2_M' : M'.t2 x = ⟨kept.idxOf (M.t2 zx.1), hlt⟩ := by
        dsimp only [M', concretePeelMap, zx, e, Equiv.coe_fn_symm_mk]; exact dif_pos hlt
      rw [ht2_M']
      apply e_abs.symm.injective; apply Subtype.ext
      change (e_abs.symm (e_abs (e.symm ⟨kept.idxOf _, hlt⟩))).1 = (e_abs.symm (M_abs.t2 (e_abs zx))).1
      rw [Equiv.symm_apply_apply, ht2_a zx]
      exact List.getElem_idxOf hlt }
  have hiso_lab : ∀ x : Fin M'.F, M'.lab x = M_abs.lab (iso.equiv x) := fun x => by
    change M.lab (e.symm x).1 = M_abs.lab (e_abs (e.symm x))
    exact (hlab_a (e.symm x)).symm
  have hiso_e : ∀ z : {z : Fin M.F // keep z}, iso.equiv (e z) = e_abs z := fun z => by
    change e_abs (e.symm (e z)) = e_abs z; rw [e.symm_apply_apply]
  have hiso_symm : ∀ y : Fin M_abs.F, e.symm (iso.equiv.symm y) = e_abs.symm y := fun y => by
    change e.symm (e (e_abs.symm y)) = e_abs.symm y; rw [e.symm_apply_apply]
  have hiso_fs : ∀ (n : ℕ) (x : Fin M'.F), iso.equiv (M'.faceStep^[n] x) = M_abs.faceStep^[n] (iso.equiv x) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih x]
      change iso.equiv (M'.t1 (M'.t0 _)) = M_abs.t1 (M_abs.t0 _)
      rw [iso.map_t1, iso.map_t0]
  have hiso_fl : ∀ x : Fin M'.F, M'.faceLength x = M_abs.faceLength (iso.equiv x) := by
    intro x
    have hM'c : M'.toMap.IsClosed := iso.isClosed_iff.mpr hMav.1
    have hret : ∀ k, M'.faceStep^[k] x = x ↔ M_abs.faceStep^[k] (iso.equiv x) = iso.equiv x := fun k => by
      rw [← hiso_fs k x]; exact iso.equiv.injective.eq_iff.symm
    have h1 : M'.faceLength x ≤ M_abs.faceLength (iso.equiv x) :=
      Function.IsPeriodicPt.minimalPeriod_le (hMav.1.faceLength_pos _)
        ((hret _).mpr (M_abs.toMap.faceStep_iterate_faceLength _))
    have h2 : M_abs.faceLength (iso.equiv x) ≤ M'.faceLength x :=
      Function.IsPeriodicPt.minimalPeriod_le (hM'c.faceLength_pos _)
        ((hret _).mp (M'.toMap.faceStep_iterate_faceLength x))
    wr_omega
  have hiso_sv : ∀ a b : Fin M'.F, M'.SameVertex a b ↔ M_abs.SameVertex (iso.equiv a) (iso.equiv b) := by
    intro a b
    constructor
    · intro h
      exact Map.sameVertex_iff_eqvGen.mpr (eqvGen_map iso.equiv (fun _ _ hst => iso.map_vStep hst) (Map.sameVertex_iff_eqvGen.mp h))
    · intro h
      have h' := eqvGen_map iso.symm.equiv (fun _ _ hst => iso.symm.map_vStep hst) (Map.sameVertex_iff_eqvGen.mp h)
      simpa [Map.Iso.symm] using Map.sameVertex_iff_eqvGen.mpr h'
  have hiso_se : ∀ a b : Fin M'.F, M'.SameEdge a b ↔ M_abs.SameEdge (iso.equiv a) (iso.equiv b) := by
    intro a b
    constructor
    · intro h
      exact Map.sameEdge_iff_eqvGen.mpr (eqvGen_map iso.equiv (fun _ _ hst => iso.map_eStep hst) (Map.sameEdge_iff_eqvGen.mp h))
    · intro h
      have h' := eqvGen_map iso.symm.equiv (fun _ _ hst => iso.symm.map_eStep hst) (Map.sameEdge_iff_eqvGen.mp h)
      simpa [Map.Iso.symm] using Map.sameEdge_iff_eqvGen.mpr h'
  have hiso_sf : ∀ a b : Fin M'.F, M'.SameFace a b ↔ M_abs.SameFace (iso.equiv a) (iso.equiv b) := by
    intro a b
    constructor
    · intro h
      exact Map.sameFace_iff_eqvGen.mpr (eqvGen_map iso.equiv (fun _ _ hst => iso.map_fStep hst) (Map.sameFace_iff_eqvGen.mp h))
    · intro h
      have h' := eqvGen_map iso.symm.equiv (fun _ _ hst => iso.symm.map_fStep hst) (Map.sameFace_iff_eqvGen.mp h)
      simpa [Map.Iso.symm] using Map.sameFace_iff_eqvGen.mpr h'
  have hM'_v : M'.IsValid := by
    refine ⟨iso.isClosed_iff.mpr hMav.1, fun x => ?_, fun a b v ha hb => ?_⟩
    · rw [hiso_lab, hiso_lab, hiso_lab, iso.map_t1, iso.map_t2]; exact hMav.2.1 (iso.equiv x)
    · rw [hiso_sv]; rw [hiso_lab] at ha hb; exact hMav.2.2 _ _ v ha hb
  have hM'_χ : M'.eulerChar = 2 := iso.eulerChar_eq.trans hMaχ
  let f_C' : Fin M'.F := iso.equiv.symm f_abs
  have hf_C'_val : f_C'.1 = kept.idxOf (M.t2 (C'[0]'hL)) := by
    have h0 := (hiter_a ⟨0, hL⟩).1
    simp only [Function.iterate_zero, id_eq, Fin.getElem_fin] at h0
    have h1 : e.symm f_C' = e_abs.symm f_abs := hiso_symm f_abs
    have h2 : (e.symm f_C').1 = M.t2 (C'[0]'hL) := by rw [h1, h0]
    have h3 : f_C' = e (e.symm f_C') := (e.apply_symm_apply f_C').symm
    conv_lhs => rw [h3]
    change kept.idxOf (e.symm f_C').1 = _
    rw [h2]
  refine ⟨e, f_C', fun _ => rfl, fun _ => rfl, hf_C'_val, hM'_v, hM'_χ,
    fun z => by rw [hiso_lab, hiso_e, hlab_a],
    fun z => by
      have h1 : iso.equiv (M'.t0 (e z)) = M_abs.t0 (e_abs z) := by rw [iso.map_t0, hiso_e]
      have h2 := congrArg (fun y => (e_abs.symm y).1) h1
      simpa [iso] using h2.trans (ht0_a z),
    fun z => by
      have h1 : iso.equiv (M'.t2 (e z)) = M_abs.t2 (e_abs z) := by rw [iso.map_t2, hiso_e]
      have h2 := congrArg (fun y => (e_abs.symm y).1) h1
      simpa [iso] using h2.trans (ht2_a z),
    fun a b => by rw [hiso_sv, hiso_e, hiso_e, hsv_a],
    fun a b => by rw [hiso_se, hiso_e, hiso_e, hse_a],
    by rw [hiso_fl]; simpa [f_C'] using hfl_a,
    fun i => by
      have hfs : iso.equiv (M'.faceStep^[i.1] f_C') = M_abs.faceStep^[i.1] f_abs := by
        rw [hiso_fs]; simp [f_C']
      refine ⟨?_, ?_⟩
      · have h1 := congrArg (fun y => (e_abs.symm y).1) hfs
        simpa [iso] using h1.trans (hiter_a i).1
      · rw [hiso_lab, hfs]; exact (hiter_a i).2,
    fun f hf => by
      obtain ⟨hkeep_f, hne, hiter, hfl, hsf, happ⟩ := hface_a f hf
      refine ⟨hkeep_f, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hiso_sf, hiso_e]; simpa [f_C'] using hne
      · intro n
        have hfs : iso.equiv (M'.faceStep^[n] (e ⟨f, hkeep_f⟩)) = M_abs.faceStep^[n] (e_abs ⟨f, hkeep_f⟩) := by
          rw [hiso_fs, hiso_e]
        have h1 := congrArg (fun y => (e_abs.symm y).1) hfs
        simpa [iso] using h1.trans (hiter n)
      · rw [hiso_fl, hiso_e]; exact hfl
      · intro w; rw [hiso_sf, hiso_e, hiso_e]; exact hsf w
      · intro ω hω
        obtain ⟨x₀, hx₀, idx, hmono, hlt, hlab⟩ := happ ω hω
        refine ⟨iso.equiv.symm x₀, ?_, idx, hmono, ?_, ?_⟩
        · rw [hiso_sf, hiso_e, iso.equiv.apply_symm_apply]; exact hx₀
        · intro k; rw [hiso_fl, iso.equiv.apply_symm_apply]; exact hlt k
        · intro k; rw [hiso_lab, hiso_fs, iso.equiv.apply_symm_apply]; exact hlab k⟩

/-- Functional model of the word-RAM `t1'` rewiring loop along `C'`: starting from
`t1Init[x] = oldToNew[t1[kept[x]]]`, each step `i = 0 .. L - 1` sets
`t1'[oldToNew[t0[t2[C'[i]]]]] := oldToNew[t2[C'[(i+1)%L]]]` and
`t1'[oldToNew[t2[C'[(i+1)%L]]]] := oldToNew[t0[t2[C'[i]]]]`. -/
@[expose] def peelRewireStep (M : Map) (C' : List (Fin M.F)) (kept : List (Fin M.F))
    (t1Cur : List ℕ) (i : ℕ) : List ℕ :=
  if hL : 0 < C'.length then
    if hi : i < C'.length then
      let a := M.t0 (M.t2 (C'[i]'hi))
      let b := M.t2 (C'[(i + 1) % C'.length]'(Nat.mod_lt _ hL))
      let xa := kept.idxOf a
      let xb := kept.idxOf b
      (t1Cur.set xa xb).set xb xa
    else t1Cur
  else t1Cur

@[expose] def peelRewireLoop (M : Map) (C' : List (Fin M.F)) (kept : List (Fin M.F))
    (t1Init : List ℕ) : ℕ → List ℕ
  | 0 => t1Init
  | k + 1 => peelRewireStep M C' kept (peelRewireLoop M C' kept t1Init k) k

lemma peelRewireLoop_length (M : Map) (C' kept : List (Fin M.F)) (t1Init : List ℕ) (k : ℕ) :
    (peelRewireLoop M C' kept t1Init k).length = t1Init.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold peelRewireLoop peelRewireStep
    split_ifs <;> simp [ih]

/-- The word-RAM rewiring loop produces `mapT1Table (concretePeelMap M C' kept).toMap` verbatim! -/
theorem peelRewireLoop_eq_mapT1Table {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (f_side : Fin M.F) (side : List ℕ)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z) :
    let C' := M.toMap.alignCycleToSide C f_side
    let kept := keptFlagsBySide M.toMap side
    let t1Init : List ℕ := kept.map fun z => kept.idxOf (M.t1 z)
    peelRewireLoop M.toMap C' kept t1Init C'.length =
      mapT1Table (concretePeelMap M C' kept).toMap := by
  intro C' kept t1Init
  have hC'_cyc := M.toMap.alignCycleToSide_isCycle hM.1 hC f_side
  have hC'_side := M.toMap.alignCycleToSide_on_side hM.1 hχ hC f_side
  have hC'_sfs := M.toMap.alignCycleToSide_sameFaceSide_iff C f_side
  have hL : 0 < C'.length := hC'_cyc.1
  obtain ⟨hkept_nd, hkept_mem0⟩ := keptFlagsBySide_spec C f_side side hside
  have hkept_mem : ∀ z : Fin M.F, z ∈ kept ↔
      M.toMap.SameFaceSide C' f_side z ∨ M.toMap.SameFaceSide C' f_side (M.t2 z) := fun z =>
    (hkept_mem0 z).trans (or_congr (hC'_sfs _ _).symm (hC'_sfs _ _).symm)
  have hC'_t2_kept : ∀ i (hi : i < C'.length), M.t2 (C'[i]'hi) ∈ kept := fun i hi =>
    (hkept_mem _).mpr (Or.inr (by rw [hM.1.t2_t2]; exact hC'_side _ (List.getElem_mem hi)))
  have hC'_t0t2_kept : ∀ i (hi : i < C'.length), M.t0 (M.t2 (C'[i]'hi)) ∈ kept := fun i hi =>
    (hkept_mem _).mpr (Or.inr (by
      rw [← hM.1.t0_t2, hM.1.t2_t2]
      exact .trans _ _ _ (hC'_side _ (List.getElem_mem hi)) (.rel _ _ (Or.inl (Or.inl rfl)))))
  have ht1_spec := concretePeelT1Old_spec hM.1 hC'_cyc
  -- Prove invariant for `k ≤ C'.length`:
  have hinv : ∀ k ≤ C'.length, ∀ x : Fin kept.length,
      (peelRewireLoop M.toMap C' kept t1Init k)[x.1]'(by rw [peelRewireLoop_length]; simp [t1Init, x.2]) =
        if ∃ i : Fin C'.length, i.1 < k ∧
            (kept[x] = M.t0 (M.t2 C'[i]) ∨ kept[x] = M.t2 (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ hL))) then
          kept.idxOf (concretePeelT1Old M.toMap C' kept[x])
        else kept.idxOf (M.t1 kept[x]) := by
    intro k hk
    induction k with
    | zero =>
      intro x
      simp [peelRewireLoop, t1Init]
    | succ k ih =>
      intro x
      have hkl : k < C'.length := by wr_omega
      let a := M.t0 (M.t2 (C'[k]'hkl))
      let b := M.t2 (C'[(k + 1) % C'.length]'(Nat.mod_lt _ hL))
      have ha_mem : a ∈ kept := hC'_t0t2_kept k hkl
      have hb_mem : b ∈ kept := hC'_t2_kept ((k + 1) % C'.length) (Nat.mod_lt _ hL)
      have hxa_lt : kept.idxOf a < kept.length := List.idxOf_lt_length_of_mem ha_mem
      have hxb_lt : kept.idxOf b < kept.length := List.idxOf_lt_length_of_mem hb_mem
      have hab_ne : a ≠ b := by
        intro heq
        by_cases h1 : (k + 1) % C'.length = k
        · have heq' : M.t0 (M.t2 (C'[k]'hkl)) = M.t2 (C'[k]'hkl) := by
            simpa only [a, b, h1] using heq
          exact hM.1.t0_ne _ heq'
        · have hse1 : M.SameEdge (C'[k]'hkl) a := (M.sameEdge_t2 _).trans (M.sameEdge_t0 _)
          have hse2 : M.SameEdge (C'[(k + 1) % C'.length]'(Nat.mod_lt _ hL)) b := M.sameEdge_t2 _
          exact hC'_cyc.2.2.1 ⟨k, hkl⟩ ⟨(k + 1) % C'.length, Nat.mod_lt _ hL⟩
            (fun h => h1 (congrArg Fin.val h).symm) (hse1.trans (heq ▸ hse2.symm))
      have hstep : peelRewireLoop M.toMap C' kept t1Init (k + 1) =
          ((peelRewireLoop M.toMap C' kept t1Init k).set (kept.idxOf a) (kept.idxOf b)).set (kept.idxOf b) (kept.idxOf a) := by
        show peelRewireStep M.toMap C' kept (peelRewireLoop M.toMap C' kept t1Init k) k = _
        unfold peelRewireStep
        rw [dif_pos hL, dif_pos hkl]
      have hlen_k : (peelRewireLoop M.toMap C' kept t1Init k).length = kept.length := by
        rw [peelRewireLoop_length]; simp [t1Init]
      by_cases hxb : x.1 = kept.idxOf b
      · have hkx : kept[x.1]'x.2 = b := by
          have := List.getElem_idxOf hxb_lt
          simpa only [← hxb] using this
        have hgoal_lhs : (peelRewireLoop M.toMap C' kept t1Init (k + 1))[x.1]'(by rw [peelRewireLoop_length]; simp [t1Init, x.2]) = kept.idxOf a := by
          have h1 : (((peelRewireLoop M.toMap C' kept t1Init k).set (kept.idxOf a) (kept.idxOf b)).set (kept.idxOf b) (kept.idxOf a))[x.1]'(by rw [List.length_set, List.length_set, hlen_k]; exact x.2) = kept.idxOf a := by
            have := List.getElem_set_self (l := (peelRewireLoop M.toMap C' kept t1Init k).set (kept.idxOf a) (kept.idxOf b))
              (i := kept.idxOf b) (a := kept.idxOf a) (by rw [List.length_set, List.length_set, hlen_k]; exact hxb_lt)
            simpa only [← hxb] using this
          simpa only [hstep] using h1
        have hcond : ∃ i : Fin C'.length, i.1 < k + 1 ∧
            (kept[x] = M.t0 (M.t2 C'[i]) ∨ kept[x] = M.t2 (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ hL))) :=
          ⟨⟨k, hkl⟩, Nat.lt_succ_self k, Or.inr hkx⟩
        rw [hgoal_lhs, if_pos hcond, Fin.getElem_fin, hkx]
        have hpred : (((k + 1) % C'.length) + C'.length - 1) % C'.length = k := by
          by_cases hlast : k + 1 < C'.length
          · rw [Nat.mod_eq_of_lt hlast, show k + 1 + C'.length - 1 = k + C'.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hkl]
          · have hk1 : k + 1 = C'.length := by wr_omega
            rw [hk1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
        have ht1b := ht1_spec.2.1 ⟨(k + 1) % C'.length, Nat.mod_lt _ hL⟩
        dsimp only [b]
        rw [ht1b]
        congr 1; dsimp only [a]; congr 3
        exact hpred.symm
      · by_cases hxa : x.1 = kept.idxOf a
        · have hkx : kept[x.1]'x.2 = a := by
            have := List.getElem_idxOf hxa_lt
            simpa only [← hxa] using this
          have hgoal_lhs : (peelRewireLoop M.toMap C' kept t1Init (k + 1))[x.1]'(by rw [peelRewireLoop_length]; simp [t1Init, x.2]) = kept.idxOf b := by
            have h1 : (((peelRewireLoop M.toMap C' kept t1Init k).set (kept.idxOf a) (kept.idxOf b)).set (kept.idxOf b) (kept.idxOf a))[x.1]'(by rw [List.length_set, List.length_set, hlen_k]; exact x.2) = kept.idxOf b := by
              rw [List.getElem_set_ne (fun h => hxb h.symm)]
              have := List.getElem_set_self (l := peelRewireLoop M.toMap C' kept t1Init k)
                (i := kept.idxOf a) (a := kept.idxOf b) (by rw [List.length_set, hlen_k]; exact hxa_lt)
              simpa only [← hxa] using this
            simpa only [hstep] using h1
          have hcond : ∃ i : Fin C'.length, i.1 < k + 1 ∧
              (kept[x] = M.t0 (M.t2 C'[i]) ∨ kept[x] = M.t2 (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ hL))) :=
            ⟨⟨k, hkl⟩, Nat.lt_succ_self k, Or.inl hkx⟩
          rw [hgoal_lhs, if_pos hcond, Fin.getElem_fin, hkx]
          dsimp only [a]
          rw [ht1_spec.1 ⟨k, hkl⟩]
        · have hgoal_lhs : (peelRewireLoop M.toMap C' kept t1Init (k + 1))[x.1]'(by rw [peelRewireLoop_length]; simp [t1Init, x.2]) =
              (peelRewireLoop M.toMap C' kept t1Init k)[x.1]'(by rw [peelRewireLoop_length]; simp [t1Init, x.2]) := by
            simp only [hstep]
            rw [List.getElem_set_ne (fun h => hxb h.symm), List.getElem_set_ne (fun h => hxa h.symm)]
          rw [hgoal_lhs, ih (by wr_omega) x]
          have hne_a : kept[x] ≠ a := fun h => hxa (by rw [Fin.getElem_fin] at h; rw [← h, List.Nodup.idxOf_getElem hkept_nd])
          have hne_b : kept[x] ≠ b := fun h => hxb (by rw [Fin.getElem_fin] at h; rw [← h, List.Nodup.idxOf_getElem hkept_nd])
          have hiff : (∃ i : Fin C'.length, i.1 < k + 1 ∧
              (kept[x] = M.t0 (M.t2 C'[i]) ∨ kept[x] = M.t2 (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ hL)))) ↔
              (∃ i : Fin C'.length, i.1 < k ∧
              (kept[x] = M.t0 (M.t2 C'[i]) ∨ kept[x] = M.t2 (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ hL)))) := by
            constructor
            · rintro ⟨i, hi, hdisj⟩
              by_cases hik : i.1 = k
              · have hieq : i = ⟨k, hkl⟩ := Fin.ext hik; subst hieq
                rcases hdisj with h1 | h2
                · exact (hne_a h1).elim
                · exact (hne_b h2).elim
              · exact ⟨i, by wr_omega, hdisj⟩
            · rintro ⟨i, hi, hdisj⟩; exact ⟨i, by wr_omega, hdisj⟩
          by_cases hc : ∃ i : Fin C'.length, i.1 < k ∧
              (kept[x] = M.t0 (M.t2 C'[i]) ∨ kept[x] = M.t2 (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ hL)))
          · rw [if_pos hc, if_pos (hiff.mpr hc)]
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h))]
  -- Now compare elementwise against `mapT1Table (concretePeelMap M C' kept).toMap`:
  obtain ⟨e, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    concretePeelMap_spec hM hχ hC f_side side hside
  apply List.ext_getElem
  · rw [peelRewireLoop_length, mapT1Table_length]; simp [t1Init, concretePeelMap]
  · intro x hx1 hx2
    have hx : x < kept.length := by rw [mapT1Table_length] at hx2; exact hx2
    rw [hinv C'.length le_rfl ⟨x, hx⟩]
    have hmap_get : (mapT1Table (concretePeelMap M C' kept).toMap)[x]'hx2 =
        ((concretePeelMap M C' kept).t1 ⟨x, hx⟩).1 := by
      simp [mapT1Table]
    rw [hmap_get]
    -- Show `concretePeelT1Old M.toMap C' kept[x] ∈ kept`:
    have hpeel_mem : concretePeelT1Old M.toMap C' (kept[x]'hx) ∈ kept := by
      by_cases h1 : ∃ i : Fin C'.length, kept[x]'hx = M.t0 (M.t2 (C'[i.1]'i.2))
      · obtain ⟨i, hi⟩ := h1; rw [hi, ht1_spec.1 i]; exact hC'_t2_kept _ _
      · by_cases h2 : ∃ i : Fin C'.length, kept[x]'hx = M.t2 (C'[i.1]'i.2)
        · obtain ⟨i, hi⟩ := h2; rw [hi, ht1_spec.2.1 i]; exact hC'_t0t2_kept _ _
        · have hnot : ∀ c ∈ C', kept[x]'hx ≠ M.t2 c ∧ kept[x]'hx ≠ M.t0 (M.t2 c) := fun c hc => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
            exact ⟨fun h => h2 ⟨⟨i, hi⟩, h⟩, fun h => h1 ⟨⟨i, hi⟩, h⟩⟩
          rw [ht1_spec.2.2 _ hnot]
          have hs : M.toMap.SameFaceSide C' f_side (kept[x]'hx) := by
            rcases (hkept_mem (kept[x]'hx)).mp (List.getElem_mem hx) with h | h
            · exact h
            · by_contra hns
              have hon : M.toMap.OnCycle C' (kept[x]'hx) := by
                by_contra hno
                have hno2 : ¬ M.toMap.OnCycle C' (M.t2 (kept[x]'hx)) := fun ⟨c, hc, hse⟩ =>
                  hno ⟨c, hc, hse.trans (M.sameEdge_t2 _).symm⟩
                exact hns (.trans _ _ _ h (.rel _ _ (Or.inr ⟨(hM.1.t2_t2 _).symm, hno2⟩)))
              obtain ⟨c, hc, hse⟩ := hon
              rcases (M.sameEdge_iff hM.1).mp hse with he | he | he | he
              · exact hns (he ▸ hC'_side c hc)
              · exact hns (.trans _ _ _ (hC'_side c hc) (he ▸ .rel _ _ (Or.inl (Or.inl rfl))))
              · exact (hnot c hc).1 he
              · exact (hnot c hc).2 he
          exact (hkept_mem _).mpr (Or.inl (.trans _ _ _ hs (.rel _ _ (Or.inl (Or.inr rfl)))))
    have hlt_peel : kept.idxOf (concretePeelT1Old M.toMap C' (kept[x]'hx)) < kept.length :=
      List.idxOf_lt_length_of_mem hpeel_mem
    have hM'_t1 : ((concretePeelMap M C' kept).t1 ⟨x, hx⟩).1 = kept.idxOf (concretePeelT1Old M.toMap C' (kept[x]'hx)) := by
      dsimp only [concretePeelMap]; rw [Fin.getElem_fin, dif_pos hlt_peel]
    rw [hM'_t1]
    split_ifs with hex
    · rfl
    · have hnot : ∀ c ∈ C', kept[x]'hx ≠ M.t2 c ∧ kept[x]'hx ≠ M.t0 (M.t2 c) := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        refine ⟨fun heq => ?_, fun heq => hex ⟨⟨i, hi⟩, hi, Or.inl heq⟩⟩
        let ip : Fin C'.length := ⟨(i + C'.length - 1) % C'.length, Nat.mod_lt _ hL⟩
        have hip_nxt : (ip.1 + 1) % C'.length = i := by
          dsimp only [ip]
          rw [Nat.mod_add_mod, show i + C'.length - 1 + 1 = i + C'.length by wr_omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        refine hex ⟨ip, ip.2, Or.inr ?_⟩
        rw [Fin.getElem_fin, heq]; congr 2; exact hip_nxt.symm
      simp only [Fin.getElem_fin]; rw [ht1_spec.2.2 _ hnot]

end


end MinorDecomp
