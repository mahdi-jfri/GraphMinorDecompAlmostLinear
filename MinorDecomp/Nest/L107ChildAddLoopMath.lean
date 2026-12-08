module

public import MinorDecomp.Nest.Lemma107PlanarCore
public import MinorDecomp.Nest.Lemma107BandHost
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic `addLoop` and Ascending `l107ChildSetList` (`L107ChildAddLoopMath`)

Provides the deterministic `BaseMap.addLoop` helper `l107ChildAddLoopMap`, proves its exact
`NodeMap.encode` layout and `AppearsAround` preservation at any
flag on the host face (`l107ChildAddLoop_spec`), and defines the exposed ascending list
`l107ChildSetList` matching both `setList` and `Subgraph.toSocietyEmbed`.
-/

namespace MinorDecomp

open scoped Classical

/-! ## 1. Ascending set list `l107ChildSetList` -/

@[expose] public section

/-- Exposed ascending list of elements of `A` in `0 .. N - 1`. -/
noncomputable def l107ChildSetList (N : ℕ) (A : Set ℕ) : List ℕ :=
  (List.range N).filter fun v => decide (v ∈ A)

end

public section

theorem mem_l107ChildSetList {N : ℕ} {A : Set ℕ} (hA : ∀ v ∈ A, v < N) {v : ℕ} :
    v ∈ l107ChildSetList N A ↔ v ∈ A := by
  simp only [l107ChildSetList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hv => ⟨hA v hv, hv⟩⟩

theorem l107ChildSetList_length_le (N : ℕ) (A : Set ℕ) :
    (l107ChildSetList N A).length ≤ N :=
  le_trans (List.length_filter_le _ _) (by simp)

end

/-! ## 2. Deterministic `addLoop` at an arbitrary flag on `f_host` -/

@[expose] public section

/-- Deterministic `NodeMap` obtained by adding an untwisted loop at corner `x` via
`BaseMap.addLoop`. -/
def l107ChildAddLoopMap (M : NodeMap) (x : Fin M.F) : NodeMap :=
  (BaseMap.addLoop ⟨M, fun _ => false⟩ x).toNodeMap

/-- The `t0` table of `l107ChildAddLoopMap M x` as a list of `M.F + 4` flag indices. -/
def l107ChildAddLoopT0 (M : Map) : List ℕ :=
  List.ofFn (fun z : Fin M.F => (M.t0 z).1) ++ [M.F + 1, M.F, M.F + 3, M.F + 2]

/-- The `t2` table of `l107ChildAddLoopMap M x` as a list of `M.F + 4` flag indices. -/
def l107ChildAddLoopT2 (M : Map) : List ℕ :=
  List.ofFn (fun z : Fin M.F => (M.t2 z).1) ++ [M.F + 2, M.F + 3, M.F, M.F + 1]

/-- The encoded label table of `l107ChildAddLoopMap M x` (`0` for `none`, `v + 1` for `some v`). -/
def l107ChildAddLoopLab (M : NodeMap) (x : Fin M.F) : List ℕ :=
  let lx := match M.lab x with | some v => v + 1 | none => 0
  List.ofFn (fun z : Fin M.F => match M.lab z with | some v => v + 1 | none => 0) ++
    [lx, lx, lx, lx]

end

private lemma faceStep_iter_inj_lt {M : Map} (hM : M.IsClosed) (r : Fin M.F) {a b : ℕ}
    (ha : a < M.faceLength r) (hb : b < M.faceLength r)
    (heq : M.faceStep^[a] r = M.faceStep^[b] r) : a = b := by
  have hinj : Function.Injective M.faceStep := fun _ _ h => hM.t0_injective (hM.t1_injective h)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hper : M.faceStep^[b - a] r = r := by
      apply hinj.iterate a
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
      exact heq.symm
    have hle := Function.IsPeriodicPt.minimalPeriod_le (by wr_omega : 0 < b - a) hper
    change M.faceLength r ≤ b - a at hle
    wr_omega
  · have hper : M.faceStep^[a - b] r = r := by
      apply hinj.iterate b
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
      exact heq
    have hle := Function.IsPeriodicPt.minimalPeriod_le (by wr_omega : 0 < a - b) hper
    change M.faceLength r ≤ a - b at hle
    wr_omega

public section

lemma l107ChildAddLoopMap_F (M : NodeMap) (x : Fin M.F) :
    (l107ChildAddLoopMap M x).F = M.F + 4 := rfl

/-- Adding a loop at ANY flag `x` on the face `f_host` preserves `AppearsAround f_host ω`,
together with all properties of `addFreeZeroPortFace`. -/
theorem l107ChildAddLoop_spec {M : NodeMap} (hM : M.IsValid) {f_host x : Fin M.F} {ω : List ℕ}
    (hfx : M.SameFace f_host x) (happ : M.AppearsAround f_host ω) :
    let M' := l107ChildAddLoopMap M x
    let emb : Fin M.F → Fin M'.F := M.toMap.oldFlag
    let f_free : Fin M'.F := M.toMap.newFlag2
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
  intro M' emb f_free
  let BM : BaseMap := ⟨M, fun _ => false⟩
  have hBM : BM.IsValid := ⟨hM, fun _ => ⟨rfl, rfl⟩,
    fun _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩
  have hM' : M'.IsValid := (BaseMap.addLoop_isValid (M := BM) (x := x) hBM).1
  have hchi : M'.eulerChar = M.eulerChar := Map.eulerChar_addLoop hM.1 x
  have hori : M'.IsOrientable ↔ M.IsOrientable := Map.isOrientable_addLoop_iff hM.1 x
  have hnode : ∀ v, M'.IsNode v ↔ M.IsNode v := fun v => BaseMap.addLoop_isNode_iff BM x v
  have ht1_new2 : M'.t1 M.toMap.newFlag2 = M.toMap.newFlag3 := by
    change (M.toMap.addLoop x).t1 M.toMap.newFlag2 = M.toMap.newFlag3
    simp [Map.addLoop, Map.newFlag2, show ¬ M.F + 2 < M.F by wr_omega]
  have ht1_new3 : M'.t1 M.toMap.newFlag3 = M.toMap.newFlag2 := by
    change (M.toMap.addLoop x).t1 M.toMap.newFlag3 = M.toMap.newFlag2
    simp [Map.addLoop, Map.newFlag3, show ¬ M.F + 3 < M.F by wr_omega]
  have ht1_other : ∀ w : Fin M.F, w ≠ x → w ≠ M.t1 x → M'.t1 (emb w) = emb (M.t1 w) :=
    fun w h1 h2 => by
      change (M.toMap.addLoop x).t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w)
      simp [Map.addLoop, Map.oldFlag, w.2, h1, h2]
  have hf_free_only : ∀ z : Fin M'.F, M'.SameFace f_free z →
      z = M.toMap.newFlag2 ∨ z = M.toMap.newFlag3 := by
    let P : Fin M'.F → Prop := fun z => z = M.toMap.newFlag2 ∨ z = M.toMap.newFlag3
    have hinv : ∀ a b : Fin M'.F, M'.fStep a b → (P a ↔ P b) := by
      intro a b hab
      rcases hab with rfl | rfl
      · constructor
        · rintro (rfl | rfl)
          · exact Or.inr M.toMap.extT0_new2
          · exact Or.inl M.toMap.extT0_new3
        · rintro (h | h)
          · exact Or.inr (hM'.1.t0_injective (h.trans M.toMap.extT0_new3.symm))
          · exact Or.inl (hM'.1.t0_injective (h.trans M.toMap.extT0_new2.symm))
      · constructor
        · rintro (rfl | rfl)
          · exact Or.inr ht1_new2
          · exact Or.inl ht1_new3
        · rintro (h | h)
          · exact Or.inr (hM'.1.t1_injective (h.trans ht1_new3.symm))
          · exact Or.inl (hM'.1.t1_injective (h.trans ht1_new2.symm))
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
  have happ' : M'.AppearsAround (emb f_host) ω := by
    obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := happ
    have hxr : M.SameFace x r := hfx.symm.trans hfr
    have hL_eq : M.faceLength r = M.faceLength x := hM.1.faceLength_eq_of_sameFace hxr
    have hfl_r' : M'.faceLength (emb r) = M.faceLength r + 1 := by
      have hsf' : M'.SameFace (emb x) (emb r) := (Map.sameFace_addLoop_old_iff hM.1 x).mpr hxr
      rw [hM'.1.faceLength_eq_of_sameFace hsf']
      change (M.toMap.addLoop x).faceLength (M.toMap.oldFlag x) = M.faceLength r + 1
      rw [Map.faceLength_addLoop hM.1 x, hL_eq]
    have hsf_host_r : M'.SameFace (emb f_host) (emb r) :=
      (Map.sameFace_addLoop_old_iff hM.1 x).mpr hfr
    have hlab_old : ∀ u : Fin M.F, M'.lab (emb u) = M.lab u := fun u => by
      simp [M', l107ChildAddLoopMap, emb, Map.oldFlag, u.2]
    have hstep_gen : ∀ u : Fin M.F, M.t0 u ≠ x → M.t0 u ≠ M.t1 x →
        M'.faceStep (emb u) = emb (M.faceStep u) := fun u h1 h2 => by
      change M'.t1 (M'.t0 (emb u)) = emb (M.t1 (M.t0 u))
      rw [show M'.t0 (emb u) = emb (M.t0 u) from M.toMap.extT0_old u, ht1_other _ h1 h2]
    rcases (hM.1.sameFace_iff_orbits).mp hxr.symm with horb | horb
    · obtain ⟨k, hkL, hxk⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb
      let L := M.faceLength r
      have hnot_x : ∀ j, M.t0 (M.faceStep^[j] r) ≠ x := fun j heq =>
        hM.1.sameFaceOrbit_disjoint_t0 r x
          ⟨⟨k, hxk⟩, heq ▸ hM.1.sameFaceOrbit_t0_iff.mpr (by rw [hM.1.t0_t0]; exact ⟨j, rfl⟩)⟩
      have ht1x_eq : ∀ j < L, M.t0 (M.faceStep^[j] r) = M.t1 x ↔ (j + 1) % L = k := fun j _ => by
        constructor
        · intro heq
          have hfs : M.faceStep^[j + 1] r = x := by
            rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [heq, hM.1.t1_t1]
          rw [← M.toMap.faceStep_iterate_mod_faceLength r (j + 1), ← hxk] at hfs
          exact faceStep_iter_inj_lt hM.1 r (Nat.mod_lt _ (hM.1.faceLength_pos r)) hkL hfs
        · intro hmod
          have hfs : M.faceStep^[j + 1] r = x := by
            rw [← M.toMap.faceStep_iterate_mod_faceLength r (j + 1), hmod, hxk]
          rw [Function.iterate_succ_apply'] at hfs
          exact hM.1.t1_injective (by rw [hM.1.t1_t1]; exact hfs)
      by_cases hk0 : k = 0
      · have hiter : ∀ j < L, M'.faceStep^[j] (emb r) = emb (M.faceStep^[j] r) := by
          intro j; induction j with
          | zero => intro _; rfl
          | succ j ih =>
            intro hj
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by wr_omega)]
            apply hstep_gen _ (hnot_x j)
            intro heq; have hmod := (ht1x_eq j (by wr_omega)).mp heq
            rw [Nat.mod_eq_of_lt hj] at hmod; wr_omega
        exact ⟨emb r, hsf_host_r, pos, hsm, fun i => by rw [hfl_r']; exact Nat.lt_succ_of_lt (hlt i),
          fun i => by rw [hiter (pos i) (hlt i), hlab_old, hlab i]⟩
      · have hiter_lo : ∀ j < k, M'.faceStep^[j] (emb r) = emb (M.faceStep^[j] r) := by
          intro j; induction j with
          | zero => intro _; rfl
          | succ j ih =>
            intro hj
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by wr_omega)]
            apply hstep_gen _ (hnot_x j)
            intro heq; have hmod := (ht1x_eq j (by wr_omega)).mp heq
            rw [Nat.mod_eq_of_lt (by wr_omega)] at hmod; wr_omega
        have hstep_km1 : M'.faceStep (emb (M.faceStep^[k - 1] r)) = M.toMap.newFlag1 := by
          have ht0_eq : M.t0 (M.faceStep^[k - 1] r) = M.t1 x :=
            (ht1x_eq (k - 1) (by wr_omega)).mpr (by rw [show k - 1 + 1 = k by wr_omega, Nat.mod_eq_of_lt hkL])
          change M'.t1 (M'.t0 (emb (M.faceStep^[k - 1] r))) = M.toMap.newFlag1
          rw [show M'.t0 (emb _) = emb (M.t0 _) from M.toMap.extT0_old _, ht0_eq]
          change (M.toMap.addLoop x).t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag1
          simp [Map.addLoop, Map.oldFlag, (M.t1 x).2, hM.1.t1_ne x]
        have hstep_new1 : M'.faceStep M.toMap.newFlag1 = emb x := by
          change M'.t1 (M'.t0 M.toMap.newFlag1) = emb x
          rw [show M'.t0 M.toMap.newFlag1 = M.toMap.newFlag0 from M.toMap.extT0_new1]
          change (M.toMap.addLoop x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x
          simp [Map.addLoop, Map.newFlag0]
        have hiter_k : M'.faceStep^[k + 1] (emb r) = emb (M.faceStep^[k] r) := by
          rw [Function.iterate_succ_apply',
            show M'.faceStep^[k] (emb r) = M'.faceStep^[k - 1 + 1] (emb r) by congr 1; wr_omega,
            Function.iterate_succ_apply', hiter_lo (k - 1) (by wr_omega), hstep_km1, hstep_new1, hxk]
        have hiter_hi : ∀ d, k + d < L → M'.faceStep^[k + d + 1] (emb r) = emb (M.faceStep^[k + d] r) := by
          intro d; induction d with
          | zero => intro _; simpa using hiter_k
          | succ d ih =>
            intro hd
            rw [show k + (d + 1) + 1 = (k + d + 1) + 1 by wr_omega, Function.iterate_succ_apply',
              ih (by wr_omega), show k + (d + 1) = (k + d) + 1 by wr_omega, Function.iterate_succ_apply']
            apply hstep_gen _ (hnot_x (k + d))
            intro heq; have hmod := (ht1x_eq (k + d) (by wr_omega)).mp heq
            rw [Nat.mod_eq_of_lt (by wr_omega : k + d + 1 < L)] at hmod; wr_omega
        let pos' : Fin ω.length → ℕ := fun i => if pos i < k then pos i else pos i + 1
        refine ⟨emb r, hsf_host_r, pos',
          fun i j hij => by have hp := hsm hij; dsimp only [pos']; split_ifs <;> wr_omega,
          fun i => by have hp := hlt i; rw [hfl_r']; dsimp only [pos']; split_ifs <;> wr_omega,
          fun i => by
            dsimp only [pos']; split_ifs with hlti
            · rw [hiter_lo (pos i) hlti, hlab_old, hlab i]
            · have hhi := hiter_hi (pos i - k) (by have := hlt i; wr_omega)
              rw [show k + (pos i - k) = pos i by wr_omega] at hhi
              rw [hhi, hlab_old, hlab i]⟩
    · have horb' : M.SameFaceOrbit r (M.t0 x) := hM.1.sameFaceOrbit_t0_iff.mp horb
      obtain ⟨k, hkL, hxk⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb'
      let L := M.faceLength r
      have hnot_t1x : ∀ j, M.t0 (M.faceStep^[j] r) ≠ M.t1 x := fun j heq => by
        have h1 : M.SameFaceOrbit (M.t0 r) (M.t1 x) :=
          heq ▸ hM.1.sameFaceOrbit_t0_iff.mpr (by rw [hM.1.t0_t0]; exact ⟨j, rfl⟩)
        have h2 : M.SameFaceOrbit (M.t0 r) (M.t0 x) :=
          Map.sameFaceOrbit_trans h1 (hM.1.sameFaceOrbit_symm (hM.1.sameFaceOrbit_t0_t1 x))
        exact hM.1.sameFaceOrbit_disjoint_t0 r (M.t0 x) ⟨horb', h2⟩
      have hx_eq : ∀ j < L, M.t0 (M.faceStep^[j] r) = x ↔ j = k := fun j hjL => by
        constructor
        · intro heq
          have h1 : M.faceStep^[j] r = M.faceStep^[k] r := by rw [hxk, ← heq, hM.1.t0_t0]
          exact faceStep_iter_inj_lt hM.1 r hjL hkL h1
        · rintro rfl; rw [hxk, hM.1.t0_t0]
      have hiter_lo : ∀ j ≤ k, M'.faceStep^[j] (emb r) = emb (M.faceStep^[j] r) := by
        intro j; induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by wr_omega)]
          apply hstep_gen _ (fun heq => by have := (hx_eq j (by wr_omega)).mp heq; wr_omega) (hnot_t1x j)
      have hstep_k : M'.faceStep (emb (M.faceStep^[k] r)) = M.toMap.newFlag0 := by
        change M'.t1 (M'.t0 (emb (M.faceStep^[k] r))) = M.toMap.newFlag0
        rw [show M'.t0 (emb _) = emb (M.t0 _) from M.toMap.extT0_old _, hxk, hM.1.t0_t0]
        change (M.toMap.addLoop x).t1 (M.toMap.oldFlag x) = M.toMap.newFlag0
        simp [Map.addLoop, Map.oldFlag, x.2]
      have hstep_new0 : M'.faceStep M.toMap.newFlag0 = emb (M.faceStep (M.t0 x)) := by
        change M'.t1 (M'.t0 M.toMap.newFlag0) = emb (M.t1 (M.t0 (M.t0 x)))
        rw [show M'.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0, hM.1.t0_t0]
        change (M.toMap.addLoop x).t1 M.toMap.newFlag1 = M.toMap.oldFlag (M.t1 x)
        simp [Map.addLoop, Map.newFlag1]
      have hiter_kp1 : M'.faceStep^[k + 2] (emb r) = emb (M.faceStep^[k + 1] r) := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hiter_lo k le_rfl,
          hstep_k, hstep_new0, ← hxk, ← Function.iterate_succ_apply' M.faceStep]
      have hiter_hi : ∀ d, k + 1 + d < L →
          M'.faceStep^[k + 1 + d + 1] (emb r) = emb (M.faceStep^[k + 1 + d] r) := by
        intro d; induction d with
        | zero => intro _; simpa using hiter_kp1
        | succ d ih =>
          intro hd
          rw [show k + 1 + (d + 1) + 1 = (k + 1 + d + 1) + 1 by wr_omega, Function.iterate_succ_apply',
            ih (by wr_omega), show k + 1 + (d + 1) = (k + 1 + d) + 1 by wr_omega,
            Function.iterate_succ_apply']
          apply hstep_gen _ (fun heq => by have := (hx_eq (k + 1 + d) (by wr_omega)).mp heq; wr_omega)
            (hnot_t1x (k + 1 + d))
      let pos' : Fin ω.length → ℕ := fun i => if pos i ≤ k then pos i else pos i + 1
      refine ⟨emb r, hsf_host_r, pos',
        fun i j hij => by have hp := hsm hij; dsimp only [pos']; split_ifs <;> wr_omega,
        fun i => by have hp := hlt i; rw [hfl_r']; dsimp only [pos']; split_ifs <;> wr_omega,
        fun i => by
          dsimp only [pos']; split_ifs with hlei
          · rw [hiter_lo (pos i) hlei, hlab_old, hlab i]
          · have hhi := hiter_hi (pos i - (k + 1)) (by have := hlt i; wr_omega)
            rw [show k + 1 + (pos i - (k + 1)) = pos i by wr_omega] at hhi
            rw [hhi, hlab_old, hlab i]⟩
  have hunt_mem : ∀ u : Fin M.F, ¬ M.SameFace f_host u →
      ∀ z : Fin M'.F, M'.SameFace (emb u) z → ∃ w : Fin M.F, z = emb w ∧ M.SameFace u w := by
    intro u hu z hz
    have hux : ¬ M.SameFace x u := fun h => hu (hfx.trans h)
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨w, rfl, (Map.sameFace_addLoop_old_iff hM.1 x).mp hz⟩
    · exfalso
      have h0x : M'.SameFace (emb x) M.toMap.newFlag0 := by
        have ht : M'.t1 (emb x) = M.toMap.newFlag0 := by
          change (M.toMap.addLoop x).t1 (M.toMap.oldFlag x) = M.toMap.newFlag0
          simp [Map.addLoop, Map.oldFlag, x.2]
        exact ht ▸ M'.toMap.sameFace_t1 (emb x)
      exact hux ((Map.sameFace_addLoop_old_iff hM.1 x).mp (h0x.trans hz.symm))
    · exfalso
      have h0x : M'.SameFace (emb x) M.toMap.newFlag0 := by
        have ht : M'.t1 (emb x) = M.toMap.newFlag0 := by
          change (M.toMap.addLoop x).t1 (M.toMap.oldFlag x) = M.toMap.newFlag0
          simp [Map.addLoop, Map.oldFlag, x.2]
        exact ht ▸ M'.toMap.sameFace_t1 (emb x)
      have h01 : M'.SameFace M.toMap.newFlag0 M.toMap.newFlag1 :=
        M.toMap.extT0_new0 ▸ M'.toMap.sameFace_t0 M.toMap.newFlag0
      exact hux ((Map.sameFace_addLoop_old_iff hM.1 x).mp ((h0x.trans h01).trans hz.symm))
    · exact absurd hz.symm (hf_free_ne_old u)
    · exfalso
      have h23 : M'.SameFace f_free M.toMap.newFlag3 :=
        M.toMap.extT0_new2 ▸ M'.toMap.sameFace_t0 f_free
      exact hf_free_ne_old u (h23.trans hz.symm)
  exact ⟨hM', hchi, hori, hnode, happ', hf_free_ne_old,
    fun u v => Map.sameVertex_addLoop_old_iff hM.1 x,
    fun u hu => ⟨fun v => Map.sameFace_addLoop_old_iff hM.1 x, hunt_mem u hu, fun ps happU =>
      BaseMap.addLoop_appearsAround_untouched (M := BM) (x := x) hM.1
        (fun h => hu (hfx.trans h)) happU⟩⟩

end

end MinorDecomp
