module

public import MinorDecomp.Statement.Surface
public import MinorDecomp.Plane.EdgeOps
import MinorDecomp.Maps.Basic
import MinorDecomp.Maps.Faces
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import MinorDecomp.Wram.FastArithHook

/-!
# Shrinking sphere node maps by edge deletion and contraction

Given a closed sphere `NodeMap` (`eulerChar = 2`) whose labeled vertices lie below `n` and
which carries `K` pairwise distinct marked faces, each with a `Nodup` list of node labels
appearing around it, we repeatedly apply two surface-preserving reductions from
`MinorDecomp/Plane/EdgeOps.lean`:

1. **Delete** an edge between two distinct faces when at least one side is unmarked.
2. **Contract** a non-loop edge when at least one endpoint is unlabeled.

Both operations preserve `IsValid`, `eulerChar = 2`, the exact set of `IsNode`s, pairwise
distinctness of the `K` marked faces, and `AppearsAround` for every `Nodup` list around each
marked face, while strictly decreasing `M.F` by `4`. When neither reduction applies (and
`E ≥ 2`), every vertex is labeled (or `V ≤ 1`, so `V ≤ n + 1`) and every face is marked (or
`F ≤ 1`, so `F ≤ K + 1`), so Euler's formula `V - E + F = 2` gives `E ≤ n + K` and
`M'.F = 4 * E ≤ 4 * (n + K + 1)`.
-/

public section

namespace MinorDecomp

namespace NodeMap

/-! ## General helpers -/

private theorem lab_eq_of_sameVertex {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (h : M.SameVertex a b) : M.lab a = M.lab b := by
  rw [Map.sameVertex_iff_eqvGen] at h
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact (hM.2.1 u).1.symm
    · exact (hM.2.1 u).2.symm

private theorem minimalPeriod_of_fin_cycle {α : Type*} (f : α → α) {n : ℕ} (hn : 0 < n)
    (g : Fin n → α) (hinj : Function.Injective g)
    (hstep : ∀ i : Fin n, f (g i) = g ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩) :
    (∀ k : ℕ, f^[k] (g ⟨0, hn⟩) = g ⟨k % n, Nat.mod_lt _ hn⟩) ∧
    Function.minimalPeriod f (g ⟨0, hn⟩) = n := by
  have hiter : ∀ k : ℕ, f^[k] (g ⟨0, hn⟩) = g ⟨k % n, Nat.mod_lt _ hn⟩ := by
    intro k
    induction k with
    | zero => simp [Nat.zero_mod]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstep]
      congr 1
      ext
      simp [Nat.add_mod]
  refine ⟨hiter, ?_⟩
  apply le_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_le hn (by
      show f^[n] (g ⟨0, hn⟩) = g ⟨0, hn⟩
      rw [hiter]; congr 1; ext; simp)
  · by_contra hlt
    push Not at hlt
    have hpos : 0 < Function.minimalPeriod f (g ⟨0, hn⟩) := by
      have hper : Function.IsPeriodicPt f n (g ⟨0, hn⟩) := by
        show f^[n] (g ⟨0, hn⟩) = g ⟨0, hn⟩
        rw [hiter]; congr 1; ext; simp
      exact Function.IsPeriodicPt.minimalPeriod_pos hn hper
    have heq : f^[Function.minimalPeriod f (g ⟨0, hn⟩)] (g ⟨0, hn⟩) = g ⟨0, hn⟩ :=
      Function.iterate_minimalPeriod
    rw [hiter] at heq
    have hidx := congrArg Fin.val (hinj heq)
    simp only [Nat.mod_eq_of_lt hlt] at hidx
    omega

private theorem surjective_of_injective_card_eq {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Surjective f := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hfc : Fintype.card α = Fintype.card β := by
    simpa [Nat.card_eq_fintype_card] using hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hfc⟩ |>.2

private theorem exists_nonLoop_of_two_verts {M : Map} (hM : M.IsClosed)
    (hV : 2 ≤ Nat.card (Quot M.vStep)) (u : Fin M.F) :
    ∃ z : Fin M.F, M.SameVertex u z ∧ ¬ M.SameVertex z (M.t0 z) := by
  by_contra hall
  push Not at hall
  have hclosed : ∀ a b : Fin M.F, M.step a b → (M.SameVertex u a ↔ M.SameVertex u b) := by
    rintro a _ (rfl | rfl | rfl)
    · constructor
      · intro ha; exact ha.trans (hall a ha)
      · intro hb
        have hb' := hall (M.t0 a) hb
        rw [hM.t0_t0] at hb'
        exact hb.trans hb'
    · exact ⟨fun h => h.trans (M.sameVertex_t1 a), fun h => h.trans (M.sameVertex_t1 a).symm⟩
    · exact ⟨fun h => h.trans (M.sameVertex_t2 a), fun h => h.trans (M.sameVertex_t2 a).symm⟩
  have hevery : ∀ z : Fin M.F, M.SameVertex u z := by
    intro z
    classical
    have h := eqvGen_cls_eq (fun w => decide (M.SameVertex u w))
      (fun a b hab => by simp [hclosed a b hab]) (hM.2.2.2.2 u z)
    simpa [M.sameVertex_refl u] using h.symm
  have hV1 : Nat.card (Quot M.vStep) = 1 :=
    card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
      (fun _ => ⟨u, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
      (fun a b _ => Map.sameVertex_iff_eqvGen.mp ((hevery a).symm.trans (hevery b)))
  omega

private theorem exists_distinct_face_edge_of_two_faces {M : Map} (hM : M.IsClosed)
    (hF : 2 ≤ Nat.card (Quot M.fStep)) (u : Fin M.F) :
    ∃ z : Fin M.F, M.SameFace u z ∧ ¬ M.SameFace z (M.t2 z) := by
  have hVdual : 2 ≤ Nat.card (Quot M.dual.vStep) := by
    have hcard : Nat.card (Quot M.dual.vStep) = Nat.card (Quot M.fStep) :=
      card_quot_eq_of_cls (Quot.mk M.fStep) Quot.exists_rep
        (fun _ _ h => Quot.sound h.symm)
        (fun _ _ h => Map.sameVertex_iff_eqvGen.mp (Map.dual_sameVertex_iff.mpr h))
    omega
  obtain ⟨z, hz1, hz2⟩ := exists_nonLoop_of_two_verts (Map.dual_isClosed_iff.mpr hM) hVdual u
  exact ⟨z, Map.dual_sameVertex_iff.mp hz1, fun h => hz2 (Map.dual_sameVertex_iff.mpr h)⟩

private theorem card_vStep_le_of_all_labeled {M : NodeMap} (hM : M.IsValid) {n : ℕ}
    (hbound : ∀ v, M.IsNode v → v < n)
    (hall : ∀ z : Fin M.F, M.lab z ≠ none) :
    Nat.card (Quot M.vStep) ≤ n := by
  classical
  let f : Fin M.F → Fin n := fun z =>
    ⟨(M.lab z).get (Option.isSome_iff_ne_none.mpr (hall z)),
      hbound _ ⟨z, (Option.some_get _).symm⟩⟩
  let cls : Quot M.vStep → Fin n := Quot.lift f (fun a b hab => by
    have hl : M.lab a = M.lab b := lab_eq_of_sameVertex hM (Quot.sound hab)
    apply Fin.ext; dsimp only [f]
    exact Option.some.inj ((Option.some_get _).trans (hl.trans (Option.some_get _).symm)))
  have hinj : Function.Injective cls := by
    intro q₁ q₂ hq
    obtain ⟨a, rfl⟩ := Quot.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quot.exists_rep q₂
    have hval : (f a).1 = (f b).1 := congrArg Fin.val hq
    have ha : M.lab a = some (f a).1 := (Option.some_get _).symm
    have hb : M.lab b = some (f a).1 := by rw [hval]; exact (Option.some_get _).symm
    exact hM.2.2 a b (f a).1 ha hb
  have _ : Finite (Quot M.vStep) := Finite.of_surjective (Quot.mk M.vStep) Quot.exists_rep
  simpa [Nat.card_fin] using Nat.card_le_card_of_injective cls hinj

private theorem card_fStep_le_of_all_marked {M : Map} {K : ℕ} (faces : Fin K → Fin M.F)
    (hall : ∀ z : Fin M.F, ∃ i : Fin K, M.SameFace (faces i) z) :
    Nat.card (Quot M.fStep) ≤ K := by
  let g : Fin K → Quot M.fStep := fun i => Quot.mk M.fStep (faces i)
  have hsurj : Function.Surjective g := by
    intro q
    obtain ⟨z, rfl⟩ := Quot.exists_rep q
    obtain ⟨i, hi⟩ := hall z
    exact ⟨i, hi⟩
  have _ : Finite (Quot M.fStep) := Finite.of_surjective (Quot.mk M.fStep) Quot.exists_rep
  simpa [Nat.card_fin] using Nat.card_le_card_of_surjective g hsurj

/-! ## Move 1: Edge deletion between two distinct faces -/

noncomputable abbrev delEdge (M : NodeMap) (x : Fin M.F) : NodeMap where
  toMap := M.toMap.deleteEdge x
  lab z := M.lab (M.toMap.deleteEdgeEquiv x z).1

theorem delEdge_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hcl : (M.toMap.deleteEdge x).IsClosed) : (M.delEdge x).IsValid := by
  refine ⟨hcl, fun z => ⟨?_, ?_⟩, fun a b v ha hb => ?_⟩
  · change M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t1 z)).1 =
      M.lab (M.toMap.deleteEdgeEquiv x z).1
    have hsv := (Map.deleteEdge_sameVertex_iff hM.1 x _ _).mp
      ((M.toMap.deleteEdge x).sameVertex_t1 z).symm
    exact lab_eq_of_sameVertex hM hsv
  · change M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t2 z)).1 =
      M.lab (M.toMap.deleteEdgeEquiv x z).1
    rw [Map.deleteEdgeEquiv_t2]
    exact (hM.2.1 _).2
  · exact (Map.deleteEdge_sameVertex_iff hM.1 x a b).mpr (hM.2.2 _ _ v ha hb)

theorem delEdge_isNode_iff {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnf : ¬ M.SameFace x (M.t2 x)) (v : ℕ) :
    (M.delEdge x).IsNode v ↔ M.IsNode v := by
  obtain ⟨_, hV, _, _, _, _⟩ := Map.deleteEdge_of_not_sameFace hM.1 x hE2 hnf
  let e := M.toMap.deleteEdgeEquiv x
  have _ : Finite (Quot (M.toMap.deleteEdge x).vStep) :=
    Finite.of_surjective (Quot.mk _) Quot.exists_rep
  have _ : Finite (Quot M.vStep) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
  let φ : Quot (M.toMap.deleteEdge x).vStep → Quot M.vStep :=
    Quot.lift (fun z => Quot.mk M.vStep (e z).1) (fun a b hab =>
      (Map.deleteEdge_sameVertex_iff hM.1 x a b).mp (Quot.sound hab))
  have hinj : Function.Injective φ := by
    intro q₁ q₂ hq
    obtain ⟨a, rfl⟩ := Quot.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quot.exists_rep q₂
    exact (Map.deleteEdge_sameVertex_iff hM.1 x a b).mpr hq
  have hsurj := surjective_of_injective_card_eq φ hinj hV
  constructor
  · rintro ⟨z, hz⟩; exact ⟨(e z).1, hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨q, hq⟩ := hsurj (Quot.mk M.vStep z)
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    exact ⟨a, (lab_eq_of_sameVertex hM hq).trans hz⟩

private theorem delEdge_faceStep_untouched {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (z : Fin (M.deleteEdge x).F)
    (hf1 : ¬ M.SameFace x (M.deleteEdgeEquiv x z).1)
    (hf2 : ¬ M.SameFace (M.t2 x) (M.deleteEdgeEquiv x z).1) :
    (M.deleteEdgeEquiv x ((M.deleteEdge x).faceStep z)).1 =
      M.faceStep (M.deleteEdgeEquiv x z).1 := by
  unfold Map.faceStep
  have hnot : ¬ M.SameEdge x (M.t1 (M.deleteEdgeEquiv x ((M.deleteEdge x).t0 z)).1) := by
    rw [Map.deleteEdgeEquiv_t0]
    intro hs
    have hsf : M.SameFace (M.deleteEdgeEquiv x z).1 (M.t1 (M.t0 (M.deleteEdgeEquiv x z).1)) :=
      (M.sameFace_t0 _).trans (M.sameFace_t1 _)
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · exact hf1 (hsf.trans (by rw [h])).symm
    · exact hf1 ((M.sameFace_t0 x).trans (hsf.trans (by rw [h])).symm)
    · exact hf2 (hsf.trans (by rw [h])).symm
    · exact hf2 ((M.sameFace_t0 (M.t2 x)).trans (hsf.trans (by rw [h])).symm)
  rw [Map.deleteEdgeEquiv_t1_of_not_sameEdge M x _ hnot, Map.deleteEdgeEquiv_t0]

theorem delEdge_appearsAround_untouched {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnf : ¬ M.SameFace x (M.t2 x))
    {f₀ : Fin (M.delEdge x).F}
    (hf1 : ¬ M.SameFace x (M.toMap.deleteEdgeEquiv x f₀).1)
    (hf2 : ¬ M.SameFace (M.t2 x) (M.toMap.deleteEdgeEquiv x f₀).1)
    {ω : List ℕ} (ha : M.AppearsAround (M.toMap.deleteEdgeEquiv x f₀).1 ω) :
    (M.delEdge x).AppearsAround f₀ ω := by
  let M' := M.delEdge x
  let e := M.toMap.deleteEdgeEquiv x
  obtain ⟨hM'_cl, _, hsf', _, _, _⟩ := Map.deleteEdge_of_not_sameFace hM.1 x hE2 hnf
  obtain ⟨y, hfy, pos, hmono, hlt, hlab⟩ := ha
  have hnot_se : ∀ w : Fin M.F, M.SameFace (e f₀).1 w → ¬ M.SameEdge x w := by
    intro w hw hs
    rcases (M.sameEdge_iff hM.1).mp hs with rfl | rfl | rfl | rfl
    · exact hf1 hw.symm
    · exact hf1 ((M.toMap.sameFace_t0 x).trans hw.symm)
    · exact hf2 hw.symm
    · exact hf2 ((M.toMap.sameFace_t0 (M.t2 x)).trans hw.symm)
  let y' : Fin M'.F := e.symm ⟨y, hnot_se y hfy⟩
  have hiter : ∀ k : ℕ, (e (M'.faceStep^[k] y')).1 = M.faceStep^[k] y := by
    intro k
    induction k with
    | zero => simp [y', e]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hsf_k : M.SameFace (e f₀).1 (e (M'.faceStep^[k] y')).1 := by
        rw [ih]; exact hfy.trans (M.toMap.sameFace_faceStep_iterate y k)
      have h1 : ¬ M.SameFace x (e (M'.faceStep^[k] y')).1 :=
        fun h => hf1 (h.trans hsf_k.symm)
      have h2 : ¬ M.SameFace (M.t2 x) (e (M'.faceStep^[k] y')).1 :=
        fun h => hf2 (h.trans hsf_k.symm)
      rw [delEdge_faceStep_untouched hM.1 x _ h1 h2, ih]
  have hlen : M'.faceLength y' = M.faceLength y := by
    have hLpos := hM.1.faceLength_pos y
    have hL'pos := hM'_cl.faceLength_pos y'
    apply le_antisymm
    · apply Function.IsPeriodicPt.minimalPeriod_le hLpos
      show M'.faceStep^[M.faceLength y] y' = y'
      apply e.injective; apply Subtype.ext
      rw [hiter, M.toMap.faceStep_iterate_faceLength]; simp [y', e]
    · apply Function.IsPeriodicPt.minimalPeriod_le hL'pos
      show M.faceStep^[M'.faceLength y'] y = y
      have h := hiter (M'.faceLength y')
      rw [M'.toMap.faceStep_iterate_faceLength] at h
      simpa [y', e] using h.symm
  refine ⟨y', (hsf' f₀ y').mpr (Or.inl (by simpa [y', e] using hfy)), pos, hmono,
    fun i => hlen.symm ▸ hlt i, fun i => ?_⟩
  change M.lab (e (M'.faceStep^[pos i] y')).1 = some ω[i]
  rw [hiter]
  exact hlab i

/-- On a closed map with `¬ SameFace x (t2 x)` and `2 ≤ E`, the two faces `f(x)` and `f(t2 x)`
cannot both be monogons. -/
private theorem not_both_monogon {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (h1 : M.faceLength x = 1) (h2 : M.faceLength (M.t0 (M.t2 x)) = 1) : False := by
  have ht1x : M.t1 x = M.t0 x := by
    have := h1 ▸ M.faceStep_iterate_faceLength x
    rw [Function.iterate_one] at this
    exact hM.t1_injective (by rw [hM.t1_t1]; exact this.symm)
  have ht1t2 : M.t1 (M.t2 x) = M.t0 (M.t2 x) := by
    have := h2 ▸ M.faceStep_iterate_faceLength (M.t0 (M.t2 x))
    rw [Function.iterate_one] at this
    unfold Map.faceStep at this
    rw [hM.t0_t0] at this
    exact this
  have hclosed : ∀ a b : Fin M.F, M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
    rintro a _ (rfl | rfl | rfl)
    · exact ⟨fun h => h.trans (M.sameEdge_t0 a), fun h => h.trans (M.sameEdge_t0 a).symm⟩
    · have hmap : ∀ c, M.SameEdge x c → M.SameEdge x (M.t1 c) := by
        intro c hc
        rcases (M.sameEdge_iff hM).mp hc with hc' | hc' | hc' | hc'
        · rw [hc', ht1x]; exact M.sameEdge_t0 x
        · rw [hc', ← ht1x, hM.t1_t1]; exact M.sameEdge_refl x
        · rw [hc', ht1t2]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
        · rw [hc', ← ht1t2, hM.t1_t1]; exact M.sameEdge_t2 x
      exact ⟨hmap a, fun h => by simpa [hM.t1_t1] using hmap (M.t1 a) h⟩
    · exact ⟨fun h => h.trans (M.sameEdge_t2 a), fun h => h.trans (M.sameEdge_t2 a).symm⟩
  have hevery : ∀ z : Fin M.F, M.SameEdge x z := by
    intro z
    classical
    have h := eqvGen_cls_eq (fun w => decide (M.SameEdge x w))
      (fun a b hab => by simp [hclosed a b hab]) (hM.2.2.2.2 x z)
    simpa [M.sameEdge_refl x] using h.symm
  have hE1 : Nat.card (Quot M.eStep) = 1 :=
    card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
      (fun _ => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
      (fun a b _ => Map.sameEdge_iff_eqvGen.mp ((hevery a).symm.trans (hevery b)))
  omega

/-- Helper: in `delEdge x` (with `¬ SameFace x (t2 x)` and `2 ≤ E`), if `ω.Nodup` appears in the
`x`-orbit of `f(x)`, then `ω` appears around the merged face of `delEdge x`. -/
private theorem delEdge_appearsAround_merged_orbit {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnf : ¬ M.SameFace x (M.t2 x))
    {f₀ : Fin (M.delEdge x).F} (hf₀ : M.SameFace x (M.toMap.deleteEdgeEquiv x f₀).1)
    {ω : List ℕ} (hnd : ω.Nodup)
    {y : Fin M.F} (hy : M.SameFaceOrbit x y)
    {pos : Fin ω.length → ℕ} (hmono : StrictMono pos)
    (hlt : ∀ i, pos i < M.faceLength y)
    (hlab : ∀ i, M.lab (M.faceStep^[pos i] y) = some ω[i]) :
    (M.delEdge x).AppearsAround f₀ ω := by
  let M' := M.delEdge x
  let e := M.toMap.deleteEdgeEquiv x
  obtain ⟨hM'_cl, _, hsf', _, _, _⟩ := Map.deleteEdge_of_not_sameFace hM.1 x hE2 hnf
  let L := M.faceLength x
  let w₀ := M.t0 (M.t2 x)
  let L' := M.faceLength w₀
  have hLpos : 0 < L := hM.1.faceLength_pos x
  have hL'pos : 0 < L' := hM.1.faceLength_pos w₀
  have hnot11 : ¬ (L = 1 ∧ L' = 1) := fun h => not_both_monogon hM.1 x hE2 h.1 h.2
  have hLy : M.faceLength y = L :=
    hM.1.faceLength_eq_of_sameFace (Map.IsClosed.sameFace_of_sameFaceOrbit hy)
  obtain ⟨s, hsL, hs_eq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit hy
  -- `u j = faceStep^[j] x`, `w j = faceStep^[j] w₀`.
  let u : ℕ → Fin M.F := fun j => M.faceStep^[j] x
  let w : ℕ → Fin M.F := fun j => M.faceStep^[j] w₀
  have hu_inj : ∀ i j, i < L → j < L → u i = u j → i = j :=
    fun i j hi hj h => (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  have hw_inj : ∀ i j, i < L' → j < L' → w i = w j → i = j :=
    fun i j hi hj h => (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  have hu_ne_w : ∀ i j, u i ≠ w j := by
    intro i j h
    have hsf1 : M.SameFace x (u i) := M.toMap.sameFace_faceStep_iterate x i
    have hsf2 : M.SameFace (M.t2 x) (w j) :=
      (M.toMap.sameFace_t0 (M.t2 x)).trans (M.toMap.sameFace_faceStep_iterate w₀ j)
    exact hnf (hsf1.trans (h ▸ hsf2.symm))
  have hu_surv : ∀ j, 0 < j → j < L → ¬ M.SameEdge x (u j) := by
    intro j hj0 hjL hs
    rcases (M.toMap.sameEdge_iff hM.1).mp hs with h | h | h | h
    · have := hu_inj j 0 hjL hLpos h; omega
    · exact hM.1.not_sameFaceOrbit_t0 x ⟨j, h⟩
    · exact hnf ((M.toMap.sameFace_faceStep_iterate x j).trans
        (show M.SameFace (u j) (M.t2 x) by rw [h]; exact M.toMap.sameFace_refl _))
    · exact hnf ((M.toMap.sameFace_faceStep_iterate x j).trans
        (show M.SameFace (u j) (M.t2 x) by rw [h]; exact (M.toMap.sameFace_t0 (M.t2 x)).symm))
  have hw_surv : ∀ j, 0 < j → j < L' → ¬ M.SameEdge x (w j) := by
    intro j hj0 hjL hs
    rcases (M.toMap.sameEdge_iff hM.1).mp hs with h | h | h | h
    · exact hnf ((M.toMap.sameFace_t0 (M.t2 x)).trans
        ((M.toMap.sameFace_faceStep_iterate w₀ j).trans
          (show M.SameFace (w j) x by rw [h]; exact M.toMap.sameFace_refl _))).symm
    · exact hnf ((M.toMap.sameFace_t0 (M.t2 x)).trans
        ((M.toMap.sameFace_faceStep_iterate w₀ j).trans
          (show M.SameFace (w j) x by rw [h]; exact (M.toMap.sameFace_t0 x).symm))).symm
    · exact hM.1.not_sameFaceOrbit_t0 w₀ ⟨j, by rw [show M.faceStep^[j] w₀ = w j from rfl, h]; dsimp only [w₀]; rw [hM.1.t0_t0]⟩
    · have := hw_inj j 0 hjL hL'pos h; omega
  -- Helper: compute `M'.faceStep` from `u j` when `1 ≤ j < L - 1`, and from `w j` when `1 ≤ j < L' - 1`.
  have hstep_u : ∀ j (hj0 : 0 < j) (hj1 : j + 1 < L),
      M'.faceStep (e.symm ⟨u j, hu_surv j hj0 (by omega)⟩) =
        e.symm ⟨u (j + 1), hu_surv (j + 1) (by omega) hj1⟩ := by
    intro j hj0 hj1
    apply e.injective; apply Subtype.ext
    simp only [e, Equiv.apply_symm_apply]
    unfold Map.faceStep
    have hnot : ¬ M.SameEdge x (M.t1 (e ((M.toMap.deleteEdge x).t0
        (e.symm ⟨u j, hu_surv j hj0 (by omega)⟩))).1) := by
      rw [Map.deleteEdgeEquiv_t0]; simp only [e, Equiv.apply_symm_apply]
      have : M.t1 (M.t0 (u j)) = u (j + 1) := (Function.iterate_succ_apply' M.faceStep j x).symm
      rw [this]; exact hu_surv (j + 1) (by omega) hj1
    rw [Map.deleteEdgeEquiv_t1_of_not_sameEdge M.toMap x _ hnot, Map.deleteEdgeEquiv_t0]
    simp only [e, Equiv.apply_symm_apply]
    exact (Function.iterate_succ_apply' M.faceStep j x).symm
  have hstep_w : ∀ j (hj0 : 0 < j) (hj1 : j + 1 < L'),
      M'.faceStep (e.symm ⟨w j, hw_surv j hj0 (by omega)⟩) =
        e.symm ⟨w (j + 1), hw_surv (j + 1) (by omega) hj1⟩ := by
    intro j hj0 hj1
    apply e.injective; apply Subtype.ext
    simp only [e, Equiv.apply_symm_apply]
    unfold Map.faceStep
    have hnot : ¬ M.SameEdge x (M.t1 (e ((M.toMap.deleteEdge x).t0
        (e.symm ⟨w j, hw_surv j hj0 (by omega)⟩))).1) := by
      rw [Map.deleteEdgeEquiv_t0]; simp only [e, Equiv.apply_symm_apply]
      have : M.t1 (M.t0 (w j)) = w (j + 1) := (Function.iterate_succ_apply' M.faceStep j w₀).symm
      rw [this]; exact hw_surv (j + 1) (by omega) hj1
    rw [Map.deleteEdgeEquiv_t1_of_not_sameEdge M.toMap x _ hnot, Map.deleteEdgeEquiv_t0]
    simp only [e, Equiv.apply_symm_apply]
    exact (Function.iterate_succ_apply' M.faceStep j w₀).symm
  -- Also `M.t1 (M.t0 (u (L - 1))) = x` and `M.t1 (M.t0 (w (L' - 1))) = w₀`.
  have hu_end : M.t1 (M.t0 (u (L - 1))) = x := by
    have h : M.faceStep^[L - 1 + 1] x = x := by
      rw [Nat.sub_add_cancel hLpos]; exact M.toMap.faceStep_iterate_faceLength x
    rwa [Function.iterate_succ_apply'] at h
  have hw_end : M.t1 (M.t0 (w (L' - 1))) = w₀ := by
    have h : M.faceStep^[L' - 1 + 1] w₀ = w₀ := by
      rw [Nat.sub_add_cancel hL'pos]; exact M.toMap.faceStep_iterate_faceLength w₀
    rwa [Function.iterate_succ_apply'] at h
  have hw1_eq : w 1 = M.t1 (M.t2 x) := by
    simp only [w, w₀, Function.iterate_one, Map.faceStep, hM.1.t0_t0]
  have hu1_eq : u 1 = M.t1 (M.t0 x) := by
    simp only [u, Function.iterate_one, Map.faceStep]
  have hlab_w1 : M.lab (w 1) = M.lab x := by
    rw [hw1_eq, (hM.2.1 _).1, (hM.2.1 _).2]
  -- Split into the three cases: (L = 1, L' ≥ 2), (L ≥ 2, L' = 1), (L ≥ 2, L' ≥ 2).
  by_cases hL1 : L = 1
  · -- Subcase B: `L = 1`, `L' ≥ 2`.
    have hL'2 : 2 ≤ L' := by omega
    let z₀ : Fin M'.F := e.symm ⟨w 1, hw_surv 1 (by omega) (by omega)⟩
    have hsf_z₀ : M'.SameFace f₀ z₀ := (hsf' f₀ z₀).mpr (Or.inr (Or.inl ⟨hf₀, by
      simp only [z₀, e, Equiv.apply_symm_apply]
      exact (M.toMap.sameFace_t0 (M.t2 x)).trans (M.toMap.sameFace_faceStep_iterate w₀ 1)⟩))
    have hω_le : ω.length ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h0 := hlt ⟨0, by omega⟩
      have h1 := hlt ⟨1, by omega⟩
      have hm := hmono (Fin.mk_lt_mk.mpr (show (0 : ℕ) < 1 by omega) :
        (⟨0, by omega⟩ : Fin ω.length) < ⟨1, by omega⟩)
      omega
    refine ⟨z₀, hsf_z₀, fun _ => 0, fun i j hij => by omega,
      fun _ => hM'_cl.faceLength_pos z₀, fun i => ?_⟩
    have hi0 : pos i = 0 := by have := hlt i; omega
    have hyx : y = x := by rw [← hs_eq, show s = 0 by omega]; rfl
    have hli := hlab i
    rw [hi0, hyx, Function.iterate_zero_apply] at hli
    change M.lab (e z₀).1 = some ω[i]
    simpa [z₀, e, hlab_w1] using hli
  · have hL2 : 2 ≤ L := by omega
    by_cases hL'1 : L' = 1
    · -- Subcase C: `L ≥ 2`, `L' = 1`.
      -- Since `L' = 1`, `w 1 = w₀ = t0 (t2 x)`, so `t1 (t2 x) = t0 (t2 x)`, hence `SameVertex x (u 1)`.
      have hw1_loop : M.t1 (M.t2 x) = w₀ := by
        rw [← hw1_eq]; exact hL'1 ▸ M.toMap.faceStep_iterate_faceLength w₀
      have hlab_u1 : M.lab (u 1) = M.lab x := by
        have hsv : M.SameVertex x (u 1) := by
          rw [hu1_eq]
          have h1 : M.SameVertex x (M.t2 x) := M.toMap.sameVertex_t2 x
          have h2 : M.SameVertex (M.t2 x) w₀ := hw1_loop ▸ M.toMap.sameVertex_t1 (M.t2 x)
          have h3 : M.SameVertex w₀ (M.t0 x) := by
            dsimp only [w₀]; rw [hM.1.t0_t2]; exact (M.toMap.sameVertex_t2 (M.t0 x)).symm
          exact h1.trans (h2.trans (h3.trans (M.toMap.sameVertex_t1 (M.t0 x))))
        exact (lab_eq_of_sameVertex hM hsv).symm
      -- `M'.faceStep` on `u (L - 1)` jumps directly to `u 1`!
      have hstep_u_wrap :
          M'.faceStep (e.symm ⟨u (L - 1), hu_surv (L - 1) (by omega) (by omega)⟩) =
            e.symm ⟨u 1, hu_surv 1 (by omega) (by omega)⟩ := by
        apply e.injective; apply Subtype.ext
        simp only [e, Equiv.apply_symm_apply]
        unfold Map.faceStep
        have hcases := Map.deleteEdgeEquiv_t1_cases hM.1 x
          ((M.toMap.deleteEdge x).t0 (e.symm ⟨u (L - 1), hu_surv (L - 1) (by omega) (by omega)⟩))
        rw [Map.deleteEdgeEquiv_t0] at hcases
        simp only [e, Equiv.apply_symm_apply, hu_end] at hcases
        have h1 : M.SameEdge x x := M.toMap.sameEdge_refl x
        have h2 : M.SameEdge x (M.t1 (M.t2 x)) := by
          rw [hw1_loop]; exact (M.toMap.sameEdge_t2 x).trans (M.toMap.sameEdge_t0 _)
        have h3 : M.t1 (M.t2 (M.t1 (M.t2 x))) = u 1 := by
          rw [hw1_loop]; dsimp only [w₀]; rw [hM.1.t0_t2, hM.1.t2_t2, hu1_eq]
        rcases hcases with ⟨hn1, _⟩ | ⟨_, hn2, _⟩ | ⟨_, _, _, heq⟩
        · exact absurd h1 hn1
        · exact absurd h2 hn2
        · exact heq.trans h3
      -- Build the `(L - 1)`-cycle `g : Fin (L - 1) → Fin M'.F` starting at any shift `r₀ < L - 1`:
      let n := L - 1
      have hn : 0 < n := by omega
      let cycU : Fin n → Fin M'.F := fun i =>
        e.symm ⟨u (i.1 + 1), hu_surv (i.1 + 1) (by omega) (by have := i.isLt; dsimp only [n] at this; omega)⟩
      have hcycle : ∀ r₀ : Fin n,
          (∀ k : ℕ, M'.faceStep^[k] (cycU r₀) = cycU ⟨(r₀.1 + k) % n, Nat.mod_lt _ hn⟩) ∧
          M'.faceLength (cycU r₀) = n := by
        intro r₀
        let g : Fin n → Fin M'.F := fun i => cycU ⟨(r₀.1 + i.1) % n, Nat.mod_lt _ hn⟩
        have hg0 : g ⟨0, hn⟩ = cycU r₀ := by
          dsimp only [g]; congr 1; ext; simp [Nat.mod_eq_of_lt r₀.isLt]
        have hres := minimalPeriod_of_fin_cycle M'.faceStep hn g
          (fun i j hij => by
            have hval : u ((r₀.1 + i.1) % n + 1) = u ((r₀.1 + j.1) % n + 1) :=
              congrArg Subtype.val (e.symm.injective hij)
            have hmod := hu_inj _ _ (by have := Nat.mod_lt (r₀.1 + i.1) hn; omega)
              (by have := Nat.mod_lt (r₀.1 + j.1) hn; omega) hval
            have heq : (r₀.1 + i.1) % n = (r₀.1 + j.1) % n := by omega
            ext
            have hi := i.isLt; have hj := j.isLt; have hr := r₀.isLt
            by_cases h1 : r₀.1 + i.1 < n <;> by_cases h2 : r₀.1 + j.1 < n
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)] at heq; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt h2] at heq; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega)
          (fun i => by
            set a := (r₀.1 + i.1) % n
            have ha : a < n := Nat.mod_lt _ hn
            have hnext : (r₀.1 + (i.1 + 1) % n) % n = (a + 1) % n := by
              dsimp only [a]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
              conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            dsimp only [g, cycU]
            by_cases hlast : a + 1 = n
            · have hmod0 : (a + 1) % n = 0 := by rw [hlast, Nat.mod_self]
              have hidx_eq : (r₀.1 + (i.1 + 1) % n) % n + 1 = 1 := by rw [hnext, hmod0]
              have ha_eq : a + 1 = L - 1 := by omega
              convert hstep_u_wrap using 2
              · exact congrArg e.symm (Subtype.ext (congrArg u ha_eq))
              · exact Subtype.ext (congrArg u hidx_eq)
            · have hlt_n : a + 1 < n := by omega
              have hidx_eq : (r₀.1 + (i.1 + 1) % n) % n + 1 = (a + 1) + 1 := by
                rw [hnext, Nat.mod_eq_of_lt hlt_n]
              convert hstep_u (a + 1) (by omega) (by omega) using 2
              exact Subtype.ext (congrArg u hidx_eq))
        rw [hg0] at hres
        refine ⟨fun k => ?_, hres.2⟩
        rw [hres.1 k]; dsimp only [g]; congr 1; ext; simp [Nat.add_mod]
      -- Note: in `M`, `u 0 = x` and `u 1` have the same label, so at most one of them is hit by `pos`.
      have hnot_both_hit : ∀ i j : Fin ω.length,
          M.faceStep^[pos i] y = u 0 → M.faceStep^[pos j] y = u 1 → False := by
        intro i j hi hj
        have hli := hlab i; rw [hi] at hli
        have hlj := hlab j; rw [hj, hlab_u1] at hlj
        have hωeq : ω[i] = ω[j] := Option.some.inj (hli.symm.trans hlj)
        have hij : i = j := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hωeq)
        subst hij
        have h01 := hu_inj 0 1 hLpos (by omega) (hi.symm.trans hj)
        omega
      -- Helper: `M.faceStep^[k] y = u ((s + k) % L)`.
      have hy_iter : ∀ k : ℕ, M.faceStep^[k] y = u ((s + k) % L) := by
        intro k
        rw [← hs_eq, ← Function.iterate_add_apply, Nat.add_comm]
        exact (M.toMap.faceStep_iterate_mod_faceLength x (s + k)).symm
      -- Now choose `r₀` and `pos'` based on `s`:
      by_cases hs0 : s = 0
      · -- `y = u 0`: start at `u 1` (`r₀ = 0`).
        obtain ⟨hiter, hflen⟩ := hcycle ⟨0, hn⟩
        have hsf_z₀ : M'.SameFace f₀ (cycU ⟨0, hn⟩) := (hsf' f₀ _).mpr (Or.inl (by
          simp only [cycU, e, Equiv.apply_symm_apply]
          exact hf₀.symm.trans (M.toMap.sameFace_faceStep_iterate x 1)))
        let pos' : Fin ω.length → ℕ := fun i => if pos i = 0 then 0 else pos i - 1
        refine ⟨cycU ⟨0, hn⟩, hsf_z₀, pos', ?_, ?_, ?_⟩
        · intro i j hij
          have hpm := hmono hij
          dsimp only [pos']
          split_ifs with hi hj hj
          · omega
          · by_contra hle
            have hj1 : pos j = 1 := by omega
            exact hnot_both_hit i j
              (by rw [hy_iter, hs0, hi]; simp [u])
              (by rw [hy_iter, hs0, hj1, zero_add, Nat.mod_eq_of_lt (by omega)])
          · omega
          · omega
        · intro i
          rw [hflen]
          have := hlt i
          dsimp only [pos', n]; split_ifs <;> omega
        · intro i
          have hpL : pos i < L := hLy ▸ hlt i
          change M.lab (e (M'.faceStep^[pos' i] (cycU ⟨0, hn⟩))).1 = some ω[i]
          have hp'_lt : pos' i < n := by dsimp only [pos', n]; split_ifs <;> omega
          rw [hiter (pos' i)]
          simp only [cycU, zero_add, Nat.mod_eq_of_lt hp'_lt, e, Equiv.apply_symm_apply]
          have hli := hlab i
          rw [hy_iter, hs0, zero_add, Nat.mod_eq_of_lt hpL] at hli
          dsimp only [pos']
          split_ifs with hi
          · rw [hi] at hli; rw [zero_add, hlab_u1]; exact hli
          · rwa [show pos i - 1 + 1 = pos i by omega]
      · by_cases hs1 : s = 1
        · -- `y = u 1`: if `L = 2`, then `n = 1` and `ω.length ≤ 1` (since `u 0` and `u 1` have same label).
          by_cases hL2eq : L = 2
          · obtain ⟨hiter, hflen⟩ := hcycle ⟨0, hn⟩
            have hsf_z₀ : M'.SameFace f₀ (cycU ⟨0, hn⟩) := (hsf' f₀ _).mpr (Or.inl (by
              simp only [cycU, e, Equiv.apply_symm_apply]
              exact hf₀.symm.trans (M.toMap.sameFace_faceStep_iterate x 1)))
            have hω_le : ω.length ≤ 1 := by
              by_contra hgt
              push Not at hgt
              have h0 := hlt ⟨0, by omega⟩
              have h1 := hlt ⟨1, by omega⟩
              have hm := hmono (Fin.mk_lt_mk.mpr (show (0 : ℕ) < 1 by omega) :
                (⟨0, by omega⟩ : Fin ω.length) < ⟨1, by omega⟩)
              have hp0 : pos ⟨0, by omega⟩ = 0 := by omega
              have hp1 : pos ⟨1, by omega⟩ = 1 := by omega
              exact hnot_both_hit ⟨1, by omega⟩ ⟨0, by omega⟩
                (by rw [hy_iter, hs1, hp1, hL2eq])
                (by rw [hy_iter, hs1, hp0, hL2eq])
            refine ⟨cycU ⟨0, hn⟩, hsf_z₀, fun _ => 0, fun i j hij => by omega,
              fun _ => hM'_cl.faceLength_pos _, fun i => ?_⟩
            have hpL : pos i < 2 := by have := hlt i; omega
            have hli := hlab i
            rw [hy_iter, hs1, hL2eq] at hli
            change M.lab (e (cycU ⟨0, hn⟩)).1 = some ω[i]
            simp only [cycU, zero_add, e, Equiv.apply_symm_apply]
            have hcas : pos i = 0 ∨ pos i = 1 := by omega
            rcases hcas with hp0 | hp1
            · rw [hp0] at hli; simpa using hli
            · rw [hp1] at hli; rw [hlab_u1]; exact hli
          · -- `s = 1` and `L ≥ 3` (`n ≥ 2`):
            by_cases hhit0 : ∃ i₀ : Fin ω.length, pos i₀ = L - 1
            · obtain ⟨i₀, hi₀⟩ := hhit0
              have hno0 : ∀ i : Fin ω.length, pos i ≠ 0 := by
                intro i hi
                exact hnot_both_hit i₀ i
                  (by rw [hy_iter, hs1, hi₀, show 1 + (L - 1) = L by omega, Nat.mod_self])
                  (by rw [hy_iter, hs1, hi, add_zero, Nat.mod_eq_of_lt hL2])
              obtain ⟨hiter, hflen⟩ := hcycle ⟨1, by omega⟩
              have hsf_z₀ : M'.SameFace f₀ (cycU ⟨1, by omega⟩) := (hsf' f₀ _).mpr (Or.inl (by
                simp only [cycU, e, Equiv.apply_symm_apply]
                exact hf₀.symm.trans (M.toMap.sameFace_faceStep_iterate x 2)))
              let pos' : Fin ω.length → ℕ := fun i => pos i - 1
              refine ⟨cycU ⟨1, by omega⟩, hsf_z₀, pos', ?_, ?_, ?_⟩
              · intro i j hij
                have hpm := hmono hij
                have h1 := hno0 i
                dsimp only [pos']; omega
              · intro i
                rw [hflen]
                have := hlt i
                dsimp only [pos', n]; omega
              · intro i
                have hpL : pos i < L := hLy ▸ hlt i
                have h1 := hno0 i
                change M.lab (e (M'.faceStep^[pos' i] (cycU ⟨1, by omega⟩))).1 = some ω[i]
                rw [hiter (pos' i)]
                simp only [cycU, e, Equiv.apply_symm_apply]
                have hli := hlab i
                rw [hy_iter, hs1] at hli
                by_cases hlast : pos i = L - 1
                · have hmod : (1 + pos' i) % n = 0 := by
                    have : 1 + pos' i = n := by dsimp only [pos', n]; omega
                    rw [this, Nat.mod_self]
                  rw [hmod, zero_add, hlab_u1]
                  rw [hlast, show 1 + (L - 1) = L by omega, Nat.mod_self] at hli
                  exact hli
                · have hmod : (1 + pos' i) % n = pos i := by
                    have : 1 + pos' i = pos i := by dsimp only [pos']; omega
                    rw [this, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod]
                  rw [Nat.mod_eq_of_lt (by omega : 1 + pos i < L)] at hli
                  rwa [Nat.add_comm 1 (pos i)] at hli
            · -- `pos` never hits `L - 1`, so `pos i < L - 1 = n` for all `i`!
              push Not at hhit0
              obtain ⟨hiter, hflen⟩ := hcycle ⟨0, hn⟩
              have hsf_z₀ : M'.SameFace f₀ (cycU ⟨0, hn⟩) := (hsf' f₀ _).mpr (Or.inl (by
                simp only [cycU, e, Equiv.apply_symm_apply]
                exact hf₀.symm.trans (M.toMap.sameFace_faceStep_iterate x 1)))
              refine ⟨cycU ⟨0, hn⟩, hsf_z₀, pos, hmono, fun i => ?_, fun i => ?_⟩
              · rw [hflen]; have := hlt i; have := hhit0 i; dsimp only [n]; omega
              · have hpL : pos i < L := hLy ▸ hlt i
                have hne := hhit0 i
                change M.lab (e (M'.faceStep^[pos i] (cycU ⟨0, hn⟩))).1 = some ω[i]
                rw [hiter (pos i)]
                simp only [cycU, zero_add, Nat.mod_eq_of_lt (show pos i < n by dsimp only [n]; omega),
                  e, Equiv.apply_symm_apply]
                have hli := hlab i
                rw [hy_iter, hs1, Nat.mod_eq_of_lt (by omega : 1 + pos i < L)] at hli
                rwa [Nat.add_comm 1 (pos i)] at hli
        · -- `s ≥ 2`: start at `y = u s` (`r₀ = s - 1`).
          have hs2 : 2 ≤ s := by omega
          obtain ⟨hiter, hflen⟩ := hcycle ⟨s - 1, by omega⟩
          have hsf_z₀ : M'.SameFace f₀ (cycU ⟨s - 1, by omega⟩) := (hsf' f₀ _).mpr (Or.inl (by
            simp only [cycU, e, Equiv.apply_symm_apply]
            have : s - 1 + 1 = s := by omega
            rw [this]
            exact hf₀.symm.trans (M.toMap.sameFace_faceStep_iterate x s)))
          let pos' : Fin ω.length → ℕ := fun i =>
            if pos i ≤ L - s then pos i else pos i - 1
          refine ⟨cycU ⟨s - 1, by omega⟩, hsf_z₀, pos', ?_, ?_, ?_⟩
          · intro i j hij
            have hpm := hmono hij
            dsimp only [pos']
            split_ifs with hi hj hj
            · exact hpm
            · by_contra hle
              have hi_eq : pos i = L - s := by omega
              have hj_eq : pos j = L - s + 1 := by omega
              exact hnot_both_hit i j
                (by rw [hy_iter, hi_eq, show s + (L - s) = L by omega, Nat.mod_self])
                (by rw [hy_iter, hj_eq, show s + (L - s + 1) = L + 1 by omega,
                      Nat.add_mod_left, Nat.mod_eq_of_lt hL2])
            · omega
            · omega
          · intro i
            rw [hflen]
            have := hlt i
            dsimp only [pos', n]
            split_ifs <;> omega
          · intro i
            have hpL : pos i < L := hLy ▸ hlt i
            change M.lab (e (M'.faceStep^[pos' i] (cycU ⟨s - 1, by omega⟩))).1 = some ω[i]
            rw [hiter (pos' i)]
            simp only [cycU, e, Equiv.apply_symm_apply]
            have hli := hlab i
            rw [hy_iter] at hli
            dsimp only [pos']
            split_ifs with hle
            · by_cases heq : pos i = L - s
              · have hmod : (s - 1 + pos i) % n = 0 := by
                  have : s - 1 + pos i = n := by dsimp only [n]; omega
                  rw [this, Nat.mod_self]
                rw [hmod, zero_add, hlab_u1]
                rw [heq, show s + (L - s) = L by omega, Nat.mod_self] at hli
                exact hli
              · have hmod : (s - 1 + pos i) % n + 1 = s + pos i := by
                  rw [Nat.mod_eq_of_lt (by dsimp only [n]; omega)]; omega
                rw [hmod]
                rw [Nat.mod_eq_of_lt (by omega : s + pos i < L)] at hli
                exact hli
            · have hmod : (s - 1 + (pos i - 1)) % n + 1 = (s + pos i) % L := by
                have h1 : s - 1 + (pos i - 1) = n + (s + pos i - L - 1) := by dsimp only [n]; omega
                have h2 : s + pos i - L - 1 < n := by dsimp only [n]; omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
                have h3 : s + pos i = L + (s + pos i - L) := by omega
                rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              rw [hmod]
              exact hli
    · -- Subcase A: `L ≥ 2` and `L' ≥ 2`.
      have hL'2 : 2 ≤ L' := by omega
      -- Compute the two crossing steps: `u (L - 1) → w 1` and `w (L' - 1) → u 1`.
      have hstep_uw :
          M'.faceStep (e.symm ⟨u (L - 1), hu_surv (L - 1) (by omega) (by omega)⟩) =
            e.symm ⟨w 1, hw_surv 1 (by omega) (by omega)⟩ := by
        apply e.injective; apply Subtype.ext
        simp only [e, Equiv.apply_symm_apply]
        unfold Map.faceStep
        have hcases := Map.deleteEdgeEquiv_t1_cases hM.1 x
          ((M.toMap.deleteEdge x).t0 (e.symm ⟨u (L - 1), hu_surv (L - 1) (by omega) (by omega)⟩))
        rw [Map.deleteEdgeEquiv_t0] at hcases
        simp only [e, Equiv.apply_symm_apply, hu_end] at hcases
        have h1 : M.SameEdge x x := M.toMap.sameEdge_refl x
        have h2 : ¬ M.SameEdge x (M.t1 (M.t2 x)) := by
          rw [← hw1_eq]; exact hw_surv 1 (by omega) (by omega)
        rcases hcases with ⟨hn1, _⟩ | ⟨_, _, heq⟩ | ⟨_, h2', _, _⟩
        · exact absurd h1 hn1
        · exact heq.trans hw1_eq.symm
        · exact absurd h2' h2
      have hstep_wu :
          M'.faceStep (e.symm ⟨w (L' - 1), hw_surv (L' - 1) (by omega) (by omega)⟩) =
            e.symm ⟨u 1, hu_surv 1 (by omega) (by omega)⟩ := by
        apply e.injective; apply Subtype.ext
        simp only [e, Equiv.apply_symm_apply]
        unfold Map.faceStep
        have hcases := Map.deleteEdgeEquiv_t1_cases hM.1 x
          ((M.toMap.deleteEdge x).t0 (e.symm ⟨w (L' - 1), hw_surv (L' - 1) (by omega) (by omega)⟩))
        rw [Map.deleteEdgeEquiv_t0] at hcases
        simp only [e, Equiv.apply_symm_apply, hw_end] at hcases
        have h1 : M.SameEdge x w₀ := (M.toMap.sameEdge_t2 x).trans (M.toMap.sameEdge_t0 _)
        have hstep2 : M.t1 (M.t2 w₀) = u 1 := by
          dsimp only [w₀]; rw [hM.1.t0_t2, hM.1.t2_t2, hu1_eq]
        have h2 : ¬ M.SameEdge x (M.t1 (M.t2 w₀)) := by
          rw [hstep2]; exact hu_surv 1 (by omega) (by omega)
        rcases hcases with ⟨hn1, _⟩ | ⟨_, _, heq⟩ | ⟨_, h2', _, _⟩
        · exact absurd h1 hn1
        · exact heq.trans hstep2
        · exact absurd h2' h2
      -- Build the full merged cycle of length `N := (L' - 1) + (L - 1)`:
      -- `0 .. L' - 2` are `w 1 .. w (L' - 1)`; `L' - 1 .. N - 1` are `u 1 .. u (L - 1)`.
      let N := (L' - 1) + (L - 1)
      have hN : 0 < N := by omega
      let cyc : Fin N → Fin M'.F := fun i =>
        if h : i.1 < L' - 1 then
          e.symm ⟨w (i.1 + 1), hw_surv (i.1 + 1) (by omega) (by omega)⟩
        else
          e.symm ⟨u (i.1 - (L' - 1) + 1), hu_surv _ (by omega) (by omega)⟩
      have hcyc_inj : Function.Injective cyc := by
        intro i j hij
        dsimp only [cyc] at hij
        split_ifs at hij with hi hj hj
        · have hval := congrArg Subtype.val (e.symm.injective hij)
          ext; have := hw_inj _ _ (by omega) (by omega) hval; omega
        · have hval := congrArg Subtype.val (e.symm.injective hij)
          exact False.elim (hu_ne_w _ _ hval.symm)
        · have hval := congrArg Subtype.val (e.symm.injective hij)
          exact False.elim (hu_ne_w _ _ hval)
        · have hval := congrArg Subtype.val (e.symm.injective hij)
          ext; have := hu_inj _ _ (by omega) (by omega) hval; omega
      have hcyc_step : ∀ i : Fin N, M'.faceStep (cyc i) = cyc ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩ := by
        intro i
        dsimp only [cyc]
        split_ifs with h1 h2 h2
        · have hlt1 : i.1 + 1 < L' - 1 := by
            have := Nat.mod_eq_of_lt (show i.1 + 1 < N by omega)
            omega
          convert hstep_w (i.1 + 1) (by omega) (by omega) using 2
          ext; simp [Nat.mod_eq_of_lt (show i.1 + 1 < N by omega)]
        · have heq1 : i.1 + 1 = L' - 1 := by
            have := Nat.mod_eq_of_lt (show i.1 + 1 < N by omega)
            omega
          convert hstep_wu using 2
          · ext; simp [heq1]
          · ext
            have hmod : (i.1 + 1) % N = L' - 1 := by rw [Nat.mod_eq_of_lt (show i.1 + 1 < N by omega), heq1]
            simp [hmod]
        · have heqN : i.1 + 1 = N := by
            by_contra hne
            have hltN : i.1 + 1 < N := by omega
            rw [Nat.mod_eq_of_lt hltN] at h2; omega
          convert hstep_uw using 2
          · ext; simp [show i.1 - (L' - 1) + 1 = L - 1 by omega]
          · ext; simp [heqN, Nat.mod_self]
        · have hltN : i.1 + 1 < N := by
            by_contra hge
            have heqN : i.1 + 1 = N := by omega
            rw [heqN, Nat.mod_self] at h2; omega
          convert hstep_u (i.1 - (L' - 1) + 1) (by omega) (by omega) using 2
          apply Subtype.ext
          have hmod : (i.1 + 1) % N = i.1 + 1 := Nat.mod_eq_of_lt hltN
          have heq : (i.1 + 1) % N - (L' - 1) + 1 = i.1 - (L' - 1) + 1 + 1 := by rw [hmod]; omega
          exact congrArg u heq
      -- Shifted cycle starting at any `r₀ : Fin N`:
      have hshift : ∀ r₀ : Fin N,
          (∀ k : ℕ, M'.faceStep^[k] (cyc r₀) = cyc ⟨(r₀.1 + k) % N, Nat.mod_lt _ hN⟩) ∧
          M'.faceLength (cyc r₀) = N := by
        intro r₀
        let g : Fin N → Fin M'.F := fun i => cyc ⟨(r₀.1 + i.1) % N, Nat.mod_lt _ hN⟩
        have hg0 : g ⟨0, hN⟩ = cyc r₀ := by
          dsimp only [g]; congr 1; ext; simp [Nat.mod_eq_of_lt r₀.isLt]
        have h := minimalPeriod_of_fin_cycle M'.faceStep hN g
          (fun i j hij => by
            have hmod : (r₀.1 + i.1) % N = (r₀.1 + j.1) % N := congrArg Fin.val (hcyc_inj hij)
            ext
            have hi := i.isLt; have hj := j.isLt; have hr := r₀.isLt
            by_cases h1 : r₀.1 + i.1 < N <;> by_cases h2 : r₀.1 + j.1 < N
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt h2] at hmod; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega)
          (fun i => by
            dsimp only [g]
            rw [hcyc_step]
            congr 1; ext
            change ((r₀.1 + i.1) % N + 1) % N = (r₀.1 + (i.1 + 1) % N) % N
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc])
        rw [hg0] at h
        refine ⟨fun k => ?_, h.2⟩
        rw [h.1 k]
        dsimp only [g]
        congr 1; ext; simp [Nat.add_mod]
      have hy_iter : ∀ k : ℕ, M.faceStep^[k] y = u ((s + k) % L) := by
        intro k
        rw [← hs_eq, ← Function.iterate_add_apply, Nat.add_comm]
        exact (M.toMap.faceStep_iterate_mod_faceLength x (s + k)).symm
      by_cases hs0 : s = 0
      · -- `y = u 0`: start at `r₀ = 0` (`cyc 0 = w 1`).
        obtain ⟨hiter, hflen⟩ := hshift ⟨0, hN⟩
        have hsf_z₀ : M'.SameFace f₀ (cyc ⟨0, hN⟩) := (hsf' f₀ _).mpr (Or.inr (Or.inl ⟨hf₀, by
          dsimp only [cyc]
          simp only [show 0 < L' - 1 by omega, ↓reduceDIte, e, Equiv.apply_symm_apply]
          exact (M.toMap.sameFace_t0 (M.t2 x)).trans (M.toMap.sameFace_faceStep_iterate w₀ 1)⟩))
        let pos' : Fin ω.length → ℕ := fun i => if pos i = 0 then 0 else L' - 2 + pos i
        refine ⟨cyc ⟨0, hN⟩, hsf_z₀, pos', ?_, ?_, ?_⟩
        · intro i j hij
          have hpm := hmono hij
          dsimp only [pos']
          split_ifs <;> omega
        · intro i
          rw [hflen]
          have := hlt i
          dsimp only [pos', N]
          split_ifs <;> omega
        · intro i
          have hpL : pos i < L := hLy ▸ hlt i
          change M.lab (e (M'.faceStep^[pos' i] (cyc ⟨0, hN⟩))).1 = some ω[i]
          rw [hiter (pos' i)]
          have hp'_lt : pos' i < N := by dsimp only [pos', N]; split_ifs <;> omega
          have hli := hlab i
          rw [hy_iter, hs0, zero_add, Nat.mod_eq_of_lt hpL] at hli
          dsimp only [cyc]
          simp only [zero_add, Nat.mod_eq_of_lt hp'_lt]
          dsimp only [pos']
          split_ifs with h0 hlt1 hlt1
          · simp only [e, Equiv.apply_symm_apply, hlab_w1]
            rwa [h0] at hli
          · omega
          · omega
          · simp only [e, Equiv.apply_symm_apply]
            rwa [show L' - 2 + pos i - (L' - 1) + 1 = pos i by omega]
      · -- `1 ≤ s < L`: start at `r₀ = (L' - 1) + (s - 1)` (`cyc r₀ = u s`).
        have hs1 : 1 ≤ s := by omega
        let r₀ : Fin N := ⟨L' - 1 + (s - 1), by dsimp only [N]; omega⟩
        obtain ⟨hiter, hflen⟩ := hshift r₀
        have hsf_z₀ : M'.SameFace f₀ (cyc r₀) := (hsf' f₀ _).mpr (Or.inl (by
          dsimp only [cyc, r₀]
          simp only [show ¬ (L' - 1 + (s - 1) < L' - 1) by omega, ↓reduceDIte,
            e, Equiv.apply_symm_apply]
          have : L' - 1 + (s - 1) - (L' - 1) + 1 = s := by omega
          rw [this]
          exact hf₀.symm.trans (M.toMap.sameFace_faceStep_iterate x s)))
        let pos' : Fin ω.length → ℕ := fun i =>
          if pos i ≤ L - s then pos i else pos i + (L' - 2)
        refine ⟨cyc r₀, hsf_z₀, pos', ?_, ?_, ?_⟩
        · intro i j hij
          have hpm := hmono hij
          dsimp only [pos']
          split_ifs <;> omega
        · intro i
          rw [hflen]
          have := hlt i
          dsimp only [pos', N]
          split_ifs <;> omega
        · intro i
          have hpL : pos i < L := hLy ▸ hlt i
          change M.lab (e (M'.faceStep^[pos' i] (cyc r₀))).1 = some ω[i]
          rw [hiter (pos' i)]
          have hli := hlab i
          rw [hy_iter] at hli
          dsimp only [pos']
          split_ifs with hle
          · by_cases heq : pos i = L - s
            · have hmod : (r₀.1 + pos i) % N = 0 := by
                have : r₀.1 + pos i = N := by dsimp only [r₀, N]; omega
                rw [this, Nat.mod_self]
              dsimp only [cyc]
              simp only [hmod, show 0 < L' - 1 by omega, ↓reduceDIte, e, Equiv.apply_symm_apply,
                hlab_w1]
              rw [heq, show s + (L - s) = L by omega, Nat.mod_self] at hli
              exact hli
            · have hmod : (r₀.1 + pos i) % N = L' - 1 + (s - 1 + pos i) := by
                rw [Nat.mod_eq_of_lt (by dsimp only [r₀, N]; omega)]
                dsimp only [r₀]; omega
              dsimp only [cyc]
              simp only [hmod, show ¬ (L' - 1 + (s - 1 + pos i) < L' - 1) by omega, ↓reduceDIte,
                e, Equiv.apply_symm_apply]
              rw [show L' - 1 + (s - 1 + pos i) - (L' - 1) + 1 = s + pos i by omega]
              rw [Nat.mod_eq_of_lt (by omega : s + pos i < L)] at hli
              exact hli
          · have hmod : (r₀.1 + (pos i + (L' - 2))) % N = L' - 1 + (s + pos i - L - 1) := by
              have h1 : r₀.1 + (pos i + (L' - 2)) = N + (L' - 1 + (s + pos i - L - 1)) := by
                dsimp only [r₀, N]; omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [N]; omega)]
            dsimp only [cyc]
            simp only [hmod, show ¬ (L' - 1 + (s + pos i - L - 1) < L' - 1) by omega, ↓reduceDIte,
              e, Equiv.apply_symm_apply]
            have hidx : L' - 1 + (s + pos i - L - 1) - (L' - 1) + 1 = (s + pos i) % L := by
              have h3 : s + pos i = L + (s + pos i - L) := by omega
              rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hidx]
            exact hli

theorem delEdge_appearsAround_merged {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnf : ¬ M.SameFace x (M.t2 x))
    {f₀ : Fin (M.delEdge x).F} (hf₀ : M.SameFace x (M.toMap.deleteEdgeEquiv x f₀).1)
    {ω : List ℕ} (hnd : ω.Nodup) (ha : M.AppearsAround x ω) :
    (M.delEdge x).AppearsAround f₀ ω := by
  obtain ⟨hM'_cl, _, _, _, _, _⟩ := Map.deleteEdge_of_not_sameFace hM.1 x hE2 hnf
  have hM'_val : (M.delEdge x).IsValid := delEdge_isValid hM x hM'_cl
  obtain ⟨y, hfy, pos, hmono, hlt, hlab⟩ := ha
  rcases hM.1.sameFace_iff_orbits.mp hfy with horb | horb
  · exact delEdge_appearsAround_merged_orbit hM x hE2 hnf hf₀ hnd horb hmono hlt hlab
  · -- Reverse `ω`: `appearsAround_reverse` switches to the `x`-orbit!
    let L := M.faceLength y
    have hLpos : 0 < L := hM.1.faceLength_pos y
    let y' := M.t1 (M.faceStep^[L - 1] y)
    have horb' : M.SameFaceOrbit x y' := by
      -- `y` is in `t0 x`-orbit, so `faceStep^[L - 1] y` is in `t0 x`-orbit,
      -- and `t1` swaps `t0 x`-orbit with `x`-orbit!
      have h1 : M.SameFaceOrbit (M.t0 x) (M.faceStep^[L - 1] y) :=
        Map.sameFaceOrbit_trans horb ⟨L - 1, rfl⟩
      have h2 : M.SameFaceOrbit x (M.t1 (M.t0 x)) := ⟨1, rfl⟩
      have h3 : M.SameFaceOrbit (M.t0 (M.t0 x)) (M.t1 (M.faceStep^[L - 1] y)) := by
        -- `t1` maps the `t0 x`-orbit into the `x`-orbit:
        obtain ⟨k, hk⟩ := h1
        have hstep : M.t1 (M.faceStep^[k] (M.t0 x)) = M.faceStepInv^[k] (M.t1 (M.t0 x)) :=
          hM.1.t1_faceStep_iterate k (M.t0 x)
        have hsymm : M.SameFaceOrbit (M.faceStepInv^[k] (M.t1 (M.t0 x))) (M.t1 (M.t0 x)) :=
          ⟨k, hM.1.faceStep_iterate_faceStepInv k _⟩
        rw [hM.1.t0_t0, ← hk, hstep]
        exact Map.sameFaceOrbit_trans h2 (hM.1.sameFaceOrbit_symm hsymm)
      rwa [hM.1.t0_t0] at h3
    have hL' : M.faceLength y' = L :=
      hM.1.faceLength_eq_of_sameFace
        ((M.toMap.sameFace_faceStep_iterate y (L - 1)).trans (M.toMap.sameFace_t1 _))
    let pos' : Fin ω.reverse.length → ℕ := fun i =>
      L - 1 - pos ⟨ω.length - 1 - i.1, by
        have hi : i.1 < ω.length := by simpa [List.length_reverse] using i.2
        omega⟩
    have hrev := delEdge_appearsAround_merged_orbit hM x hE2 hnf hf₀ (List.nodup_reverse.mpr hnd)
      horb' (pos := pos')
      (fun i j hij => by
        have hi : i.1 < ω.length := by simpa [List.length_reverse] using i.2
        have hj : j.1 < ω.length := by simpa [List.length_reverse] using j.2
        have hlt_ji := hmono (show (⟨ω.length - 1 - j.1, by omega⟩ : Fin ω.length) <
          ⟨ω.length - 1 - i.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hle_i : pos ⟨ω.length - 1 - i.1, by omega⟩ ≤ L - 1 := by
          have := hlt ⟨ω.length - 1 - i.1, by omega⟩; omega
        dsimp only [pos']; omega)
      (fun i => by rw [hL']; dsimp only [pos']; omega)
      (fun i => by
        have hi : i.1 < ω.length := by simpa [List.length_reverse] using i.2
        let idx : Fin ω.length := ⟨ω.length - 1 - i.1, by omega⟩
        have hle : pos idx ≤ L - 1 := by have := hlt idx; omega
        have hstep : M.faceStep^[L - 1 - pos idx] y' = M.t1 (M.faceStep^[pos idx] y) := by
          dsimp only [y']
          rw [hM.1.faceStep_iterate_t1]
          congr 1
          have h2 : M.faceStep^[L - 1] y = M.faceStep^[L - 1 - pos idx] (M.faceStep^[pos idx] y) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
          rw [h2, hM.1.faceStepInv_iterate_faceStep]
        dsimp only [pos']
        rw [hstep, (hM.2.1 _).1, hlab idx]
        simp [idx, List.getElem_reverse])
    exact hM'_val.appearsAround_reverse_iff.mp hrev

/-! ## Move 2: Contracting a non-loop edge with an unlabeled endpoint -/

noncomputable abbrev conEdge (M : NodeMap) (x : Fin M.F) : NodeMap where
  toMap := M.toMap.contractEdge x
  lab z :=
    let p := (M.toMap.dual.deleteEdgeEquiv x z).1
    if Classical.propDecidable (M.SameVertex (M.t0 x) p) |>.decide then M.lab x else M.lab p

private theorem card_eStep_dual (M : Map) :
    Nat.card (Quot M.dual.eStep) = Nat.card (Quot M.eStep) :=
  card_quot_eq_of_cls (Quot.mk M.eStep) Quot.exists_rep
    (fun _ _ h => Quot.sound h.symm)
    (fun _ _ h => Map.sameEdge_iff_eqvGen.mp (Map.dual_sameEdge_iff.mpr h))

private theorem card_vStep_dual (M : Map) :
    Nat.card (Quot M.dual.vStep) = Nat.card (Quot M.fStep) :=
  card_quot_eq_of_cls (Quot.mk M.fStep) Quot.exists_rep
    (fun _ _ h => Quot.sound h.symm)
    (fun _ _ h => Map.sameVertex_iff_eqvGen.mp (Map.dual_sameVertex_iff.mpr h))

private theorem card_fStep_dual (M : Map) :
    Nat.card (Quot M.dual.fStep) = Nat.card (Quot M.vStep) :=
  card_quot_eq_of_cls (Quot.mk M.vStep) Quot.exists_rep
    (fun _ _ h => Quot.sound h.symm)
    (fun _ _ h => Map.sameFace_iff_eqvGen.mp (Map.dual_sameFace_iff.mpr h))

theorem conEdge_props {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnl : ¬ M.SameVertex x (M.t0 x)) :
    (M.contractEdge x).IsClosed ∧
    (∀ a b : Fin (M.contractEdge x).F,
      (M.contractEdge x).SameVertex a b ↔
        M.SameVertex (M.dual.deleteEdgeEquiv x a).1 (M.dual.deleteEdgeEquiv x b).1 ∨
        (M.SameVertex x (M.dual.deleteEdgeEquiv x a).1 ∧ M.SameVertex (M.t0 x) (M.dual.deleteEdgeEquiv x b).1) ∨
        (M.SameVertex (M.t0 x) (M.dual.deleteEdgeEquiv x a).1 ∧ M.SameVertex x (M.dual.deleteEdgeEquiv x b).1)) ∧
    (∀ a b : Fin (M.contractEdge x).F,
      (M.contractEdge x).SameFace a b ↔
        M.SameFace (M.dual.deleteEdgeEquiv x a).1 (M.dual.deleteEdgeEquiv x b).1) ∧
    Nat.card (Quot (M.contractEdge x).fStep) = Nat.card (Quot M.fStep) ∧
    (M.contractEdge x).eulerChar = M.eulerChar := by
  have hdual_M : M.dual.IsClosed := Map.dual_isClosed_iff.mpr hM
  have hdual_E2 : 2 ≤ Nat.card (Quot M.dual.eStep) := by rw [card_eStep_dual]; exact hE2
  have hdual_nf : ¬ M.dual.SameFace x (M.dual.t2 x) := fun h => hnl (Map.dual_sameFace_iff.mp h)
  obtain ⟨hc, hV, hsf, _, hχ, _⟩ := Map.deleteEdge_of_not_sameFace hdual_M x hdual_E2 hdual_nf
  refine ⟨Map.dual_isClosed_iff.mpr hc, fun a b => ?_, fun a b => ?_, ?_, ?_⟩
  · have h1 : (M.contractEdge x).SameVertex a b ↔ (M.dual.deleteEdge x).SameFace a b :=
      Map.dual_sameVertex_iff (M := M.dual.deleteEdge x)
    rw [h1, hsf a b]
    exact or_congr M.dual_sameFace_iff
      (or_congr (and_congr M.dual_sameFace_iff M.dual_sameFace_iff)
        (and_congr M.dual_sameFace_iff M.dual_sameFace_iff))
  · exact (Map.dual_sameFace_iff (M := M.dual.deleteEdge x)).trans
      ((Map.deleteEdge_sameVertex_iff hdual_M x a b).trans M.dual_sameVertex_iff)
  · simpa [Map.contractEdge, card_fStep_dual, card_vStep_dual] using hV
  · simpa [Map.contractEdge, Map.dual_eulerChar] using hχ

theorem conEdge_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnl : ¬ M.SameVertex x (M.t0 x))
    (_hunlab : M.lab (M.t0 x) = none) :
    (M.conEdge x).IsValid := by
  classical
  let M' := M.conEdge x
  let e := M.toMap.dual.deleteEdgeEquiv x
  obtain ⟨hM'_cl, hsv', _, _, _⟩ := conEdge_props hM.1 x hE2 hnl
  have hlab_eval : ∀ z : Fin M'.F, M'.lab z =
      if M.SameVertex (M.t0 x) (e z).1 then M.lab x else M.lab (e z).1 := by
    intro z; simp [M', e]
  have hlab_inv : ∀ a b : Fin M'.F, M'.SameVertex a b → M'.lab a = M'.lab b := by
    intro a b hab
    rw [hlab_eval, hlab_eval]
    have hsv := (hsv' a b).mp hab
    split_ifs with ha hb hb
    · rfl
    · rcases hsv with h | ⟨hx, _⟩ | ⟨_, hx⟩
      · exact absurd (ha.trans h) hb
      · exact absurd (hx.trans ha.symm) hnl
      · exact lab_eq_of_sameVertex hM hx
    · rcases hsv with h | ⟨hx, _⟩ | ⟨_, hx⟩
      · exact absurd (hb.trans h.symm) ha
      · exact (lab_eq_of_sameVertex hM hx).symm
      · exact absurd (hx.trans hb.symm) hnl
    · rcases hsv with h | ⟨hx, ht⟩ | ⟨ht, hx⟩
      · exact lab_eq_of_sameVertex hM h
      · exact absurd ht hb
      · exact absurd ht ha
  refine ⟨hM'_cl, fun z => ⟨hlab_inv _ _ (M'.toMap.sameVertex_t1 z).symm,
    hlab_inv _ _ (M'.toMap.sameVertex_t2 z).symm⟩, fun a b v ha hb => ?_⟩
  rw [hlab_eval] at ha hb
  refine (hsv' a b).mpr ?_
  split_ifs at ha hb with h1 h2 h2
  · exact Or.inl (h1.symm.trans h2)
  · exact Or.inr (Or.inr ⟨h1, hM.2.2 x _ v ha hb⟩)
  · exact Or.inr (Or.inl ⟨hM.2.2 x _ v hb ha, h2⟩)
  · exact Or.inl (hM.2.2 _ _ v ha hb)

theorem conEdge_isNode_iff {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnl : ¬ M.SameVertex x (M.t0 x))
    (hunlab : M.lab (M.t0 x) = none) (v : ℕ) :
    (M.conEdge x).IsNode v ↔ M.IsNode v := by
  classical
  let M' := M.conEdge x
  let e := M.toMap.dual.deleteEdgeEquiv x
  have hlab_eval : ∀ z : Fin M'.F, M'.lab z =
      if M.SameVertex (M.t0 x) (e z).1 then M.lab x else M.lab (e z).1 := by
    intro z; simp [M', e]
  constructor
  · rintro ⟨z, hz⟩
    rw [hlab_eval] at hz
    split_ifs at hz with h
    · exact ⟨x, hz⟩
    · exact ⟨(e z).1, hz⟩
  · rintro ⟨z, hz⟩
    by_cases hse : ¬ M.SameEdge x z
    · have hse' : ¬ M.toMap.dual.SameEdge x z := fun h => hse (M.toMap.dual_sameEdge_iff.mp h)
      refine ⟨e.symm ⟨z, hse'⟩, ?_⟩
      rw [hlab_eval (e.symm ⟨z, hse'⟩)]
      simp only [e, Equiv.apply_symm_apply]
      split_ifs with ht0
      · exfalso
        have := (lab_eq_of_sameVertex hM ht0).symm.trans hunlab
        rw [hz] at this; cases this
      · exact hz
    · push Not at hse
      have hlab_x : M.lab x = some v := by
        rcases (M.toMap.sameEdge_iff hM.1).mp hse with rfl | rfl | rfl | rfl
        · exact hz
        · rw [hunlab] at hz; cases hz
        · exact ((hM.2.1 x).2).symm.trans hz
        · have hsv : M.SameVertex (M.t0 x) (M.t0 (M.t2 x)) := by
            rw [hM.1.t0_t2]; exact M.toMap.sameVertex_t2 (M.t0 x)
          have := (lab_eq_of_sameVertex hM hsv).symm.trans hunlab
          rw [hz] at this; cases this
      by_cases hp0 : M.t1 x ≠ M.t2 x
      · have hsurv : ¬ M.toMap.dual.SameEdge x (M.t1 x) := by
          rw [Map.dual_sameEdge_iff, Map.sameEdge_iff hM.1]
          rintro (h | h | h | h)
          · exact hM.1.t1_ne x h
          · exact hnl (h ▸ M.toMap.sameVertex_t1 x)
          · exact hp0 h
          · exact hnl ((M.toMap.sameVertex_t1 x).trans
              (by rw [h, hM.1.t0_t2]; exact (M.toMap.sameVertex_t2 (M.t0 x)).symm))
        refine ⟨e.symm ⟨M.t1 x, hsurv⟩, ?_⟩
        rw [hlab_eval (e.symm ⟨M.t1 x, hsurv⟩)]
        simp only [e, Equiv.apply_symm_apply]
        have hnt0 : ¬ M.SameVertex (M.t0 x) (M.t1 x) :=
          fun h => hnl ((M.toMap.sameVertex_t1 x).trans h.symm)
        simp only [hnt0, ↓reduceIte]
        exact ((hM.2.1 x).1).trans hlab_x
      · push Not at hp0
        have hp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := Map.not_both_pendant hM.1 x hE2 hp0
        have hsurv : ¬ M.toMap.dual.SameEdge x (M.t1 (M.t0 x)) := by
          rw [Map.dual_sameEdge_iff, Map.sameEdge_iff hM.1]
          rintro (h | h | h | h)
          · exact hnl ((h ▸ M.toMap.sameVertex_t1 (M.t0 x)).symm)
          · exact hM.1.t1_ne (M.t0 x) h
          · exact hnl ((M.toMap.sameVertex_t2 x).trans
              (by rw [← h]; exact (M.toMap.sameVertex_t1 (M.t0 x)).symm))
          · exact hp1 h
        refine ⟨e.symm ⟨M.t1 (M.t0 x), hsurv⟩, ?_⟩
        rw [hlab_eval (e.symm ⟨M.t1 (M.t0 x), hsurv⟩)]
        simp only [e, Equiv.apply_symm_apply, M.toMap.sameVertex_t1 (M.t0 x), ↓reduceIte]
        exact hlab_x

private theorem conEdgeEquiv_faceStep_cases {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (z : Fin (M.contractEdge x).F) :
    let u := (M.dual.deleteEdgeEquiv x z).1
    let v := (M.dual.deleteEdgeEquiv x ((M.contractEdge x).faceStep z)).1
    (¬ M.SameEdge x (M.faceStep u) ∧ v = M.faceStep u) ∨
    (M.SameEdge x (M.faceStep u) ∧ ¬ M.SameEdge x (M.faceStep^[2] u) ∧
      v = M.faceStep^[2] u) ∨
    (M.SameEdge x (M.faceStep u) ∧ M.SameEdge x (M.faceStep^[2] u) ∧
      ¬ M.SameEdge x (M.faceStep^[3] u) ∧ v = M.faceStep^[3] u) := by
  have hcases := Map.deleteEdgeEquiv_t1_cases (Map.dual_isClosed_iff.mpr hM) x
    ((M.dual.deleteEdge x).t2 z)
  have ht0 : (M.dual.deleteEdgeEquiv x ((M.dual.deleteEdge x).t2 z)).1 =
      M.t0 (M.dual.deleteEdgeEquiv x z).1 :=
    Map.deleteEdgeEquiv_t2 M.dual x z
  dsimp only at hcases ⊢
  rw [ht0] at hcases
  have hval : (M.dual.deleteEdgeEquiv x ((M.dual.deleteEdge x).t1 ((M.dual.deleteEdge x).t2 z))).1 =
      (M.dual.deleteEdgeEquiv x ((M.contractEdge x).faceStep z)).1 := rfl
  rw [hval] at hcases
  have hs1 : M.dual.t1 (M.t0 (M.dual.deleteEdgeEquiv x z).1) =
      M.faceStep (M.dual.deleteEdgeEquiv x z).1 := rfl
  have hs2 : M.dual.t1 (M.dual.t2 (M.dual.t1 (M.t0 (M.dual.deleteEdgeEquiv x z).1))) =
      M.faceStep^[2] (M.dual.deleteEdgeEquiv x z).1 := rfl
  have hs3 : M.dual.t1 (M.dual.t2 (M.dual.t1 (M.dual.t2 (M.dual.t1 (M.t0 (M.dual.deleteEdgeEquiv x z).1))))) =
      M.faceStep^[3] (M.dual.deleteEdgeEquiv x z).1 := rfl
  rw [hs3, hs2, hs1] at hcases
  simpa only [Map.dual_sameEdge_iff] using hcases

/-- For a non-loop edge `x` in a closed map with `2 ≤ E`, any flag `u` on edge `x` escapes edge `x`
in 1 or 2 applications of `faceStep`, landing at `v(t0 x)` (in 1 step) or `v(x)` (in 2 steps) when
`u` is at `v(x)`. -/
private theorem next_surv_of_sameEdge_contract {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnl : ¬ M.SameVertex x (M.t0 x))
    {u : Fin M.F} (hu : M.SameEdge x u) (hvx : M.SameVertex x u) :
    (¬ M.SameEdge x (M.faceStep u) ∧ M.SameVertex (M.t0 x) (M.faceStep u)) ∨
    (M.SameEdge x (M.faceStep u) ∧ ¬ M.SameEdge x (M.faceStep^[2] u) ∧
      M.SameVertex x (M.faceStep^[2] u)) := by
  have hux : u = x ∨ u = M.t2 x := by
    rcases (M.sameEdge_iff hM).mp hu with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hvx) hnl
    · exact Or.inr h
    · exact absurd (hvx.trans (by rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm)) hnl
  have ht0u : M.SameVertex (M.t0 x) (M.t0 u) := by
    rcases hux with hu_eq | hu_eq
    · rw [hu_eq]; exact M.sameVertex_refl _
    · rw [hu_eq, hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x)
  have hv1 : M.SameVertex (M.t0 x) (M.faceStep u) :=
    ht0u.trans (M.sameVertex_t1 (M.t0 u))
  by_cases hs1 : ¬ M.SameEdge x (M.faceStep u)
  · exact Or.inl ⟨hs1, hv1⟩
  · push Not at hs1
    have hf1 : M.faceStep u = M.t2 (M.t0 u) := by
      rcases hux with hu_eq | hu_eq
      · rw [hu_eq] at hs1 hv1 ⊢
        rcases (M.sameEdge_iff hM).mp hs1 with h | h | h | h
        · exact absurd (hv1.trans (by rw [h])).symm hnl
        · exact absurd h (hM.t1_ne (M.t0 x))
        · exact absurd ((M.sameVertex_t2 x).trans (hv1.trans (by rw [h])).symm) hnl
        · rw [h, hM.t0_t2]
      · rw [hu_eq] at hs1 hv1 ⊢
        rcases (M.sameEdge_iff hM).mp hs1 with h | h | h | h
        · exact absurd (hv1.trans (by rw [h])).symm hnl
        · rw [h, hM.t0_t2, hM.t2_t2]
        · exact absurd ((M.sameVertex_t2 x).trans (hv1.trans (by rw [h])).symm) hnl
        · exact absurd h (hM.t1_ne (M.t0 (M.t2 x)))
    have hf2 : M.faceStep^[2] u = M.t1 (M.t2 u) := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hf1]
      unfold Map.faceStep
      rw [← hM.t0_t2, hM.t0_t0]
    have hv2 : M.SameVertex x (M.faceStep^[2] u) := by
      rw [hf2]
      exact hvx.trans ((M.sameVertex_t2 u).trans (M.sameVertex_t1 (M.t2 u)))
    have hs2 : ¬ M.SameEdge x (M.faceStep^[2] u) := by
      intro hs
      rcases hux with hu_eq | hu_eq
      · rw [hu_eq] at hf1 hf2 hv2 hs
        have hp1 : M.t1 (M.t0 x) = M.t0 (M.t2 x) := by rw [hM.t0_t2]; exact hf1
        rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
        · rw [hf2] at h
          have hp0 : M.t1 x = M.t2 x := hM.t1_injective (by rw [hM.t1_t1]; exact h.symm)
          exact Map.not_both_pendant hM x hE2 hp0 hp1
        · exact hnl (hv2.trans (h ▸ M.sameVertex_refl _))
        · rw [hf2] at h; exact hM.t1_ne (M.t2 x) h
        · exact hnl (hv2.trans (h ▸ (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm)))
      · rw [hu_eq] at hf1 hf2 hv2 hs
        have hp1 : M.t1 (M.t0 x) = M.t0 (M.t2 x) := by
          have : M.t1 (M.t0 (M.t2 x)) = M.t0 x := by
            have := hf1; rw [hM.t0_t2, hM.t2_t2] at this; exact this
          exact hM.t1_injective (by rw [hM.t1_t1]; exact this.symm)
        rw [hM.t2_t2] at hf2
        rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
        · rw [hf2] at h; exact hM.t1_ne x h
        · exact hnl (hv2.trans (h ▸ M.sameVertex_refl _))
        · rw [hf2] at h; exact Map.not_both_pendant hM x hE2 h hp1
        · exact hnl (hv2.trans (h ▸ (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm)))
    exact Or.inr ⟨hs1, hs2, hv2⟩

theorem conEdge_appearsAround {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnl : ¬ M.SameVertex x (M.t0 x))
    (hunlab : M.lab (M.t0 x) = none)
    {f₀ : Fin (M.conEdge x).F}
    {ω : List ℕ} (hnd : ω.Nodup) (ha : M.AppearsAround (M.toMap.dual.deleteEdgeEquiv x f₀).1 ω) :
    (M.conEdge x).AppearsAround f₀ ω := by
  classical
  let M' := M.conEdge x
  let e := M.toMap.dual.deleteEdgeEquiv x
  obtain ⟨hM'_cl, _, hsf_con, _, _⟩ := conEdge_props hM.1 x hE2 hnl
  by_cases hω : ω.length = 0
  · refine ⟨f₀, M'.toMap.sameFace_refl f₀, fun i => False.elim (by have := i.isLt; omega),
      fun i => False.elim (by have := i.isLt; omega), fun i => False.elim (by have := i.isLt; omega),
      fun i => False.elim (by have := i.isLt; omega)⟩
  · have hωpos : 0 < ω.length := Nat.pos_of_ne_zero hω
    obtain ⟨y, hfy, pos, hmono, hlt, hlab⟩ := ha
    let p₀ := pos ⟨0, hωpos⟩
    let c₀ := M.faceStep^[p₀] y
    let L := M.faceLength c₀
    have hLpos : 0 < L := hM.1.faceLength_pos c₀
    have hLy : M.faceLength y = L :=
      (hM.1.faceLength_eq_of_sameFace (M.toMap.sameFace_faceStep_iterate y p₀)).symm
    have hfc₀ : M.SameFace (e f₀).1 c₀ := hfy.trans (M.toMap.sameFace_faceStep_iterate y p₀)
    let q : Fin ω.length → ℕ := fun i => pos i - p₀
    have hq0 : q ⟨0, hωpos⟩ = 0 := Nat.sub_self _
    have hq_mono : StrictMono q := by
      intro i j hij
      have h0 : p₀ ≤ pos i := by
        by_cases hi0 : i.1 = 0
        · have : i = ⟨0, hωpos⟩ := Fin.ext hi0; rw [this]
        · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
      have hm := hmono hij
      dsimp only [q]; omega
    have hq_lt : ∀ i, q i < L := by
      intro i; have := hlt i; dsimp only [q]; omega
    have hq_lab : ∀ i, M.lab (M.faceStep^[q i] c₀) = some ω[i] := by
      intro i
      have h0 : p₀ ≤ pos i := by
        by_cases hi0 : i.1 = 0
        · have : i = ⟨0, hωpos⟩ := Fin.ext hi0; rw [this]
        · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
      dsimp only [q, c₀]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h0]
      exact hlab i
    have hlab_eval : ∀ z : Fin M'.F, M'.lab z =
        if M.SameVertex (M.t0 x) (e z).1 then M.lab x else M.lab (e z).1 := by
      intro z; simp [M', e]
    let skip : Fin ω.length → ℕ := fun i =>
      if ¬ M.SameEdge x (M.faceStep^[q i] c₀) then 0
      else if ¬ M.SameEdge x (M.faceStep^[q i + 1] c₀) then 1
      else 2
    have hskip_surv : ∀ i : Fin ω.length, ¬ M.SameEdge x (M.faceStep^[q i + skip i] c₀) := by
      intro i
      dsimp only [skip]
      by_cases h1 : ¬ M.SameEdge x (M.faceStep^[q i] c₀)
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), add_zero]; exact h1
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1)]
        by_cases h2 : ¬ M.SameEdge x (M.faceStep^[q i + 1] c₀)
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]; exact h2
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
          have h1' : M.SameEdge x (M.faceStep^[q i] c₀) := not_not.mp h1
          have h2' : M.SameEdge x (M.faceStep^[q i + 1] c₀) := not_not.mp h2
          have hli := hq_lab i
          have hvx : M.SameVertex x (M.faceStep^[q i] c₀) := by
            rcases (M.toMap.sameEdge_iff hM.1).mp h1' with h | h | h | h
            · rw [h]; exact M.toMap.sameVertex_refl x
            · rw [h, hunlab] at hli; cases hli
            · rw [h]; exact M.toMap.sameVertex_t2 x
            · have hsv : M.SameVertex (M.t0 x) (M.t0 (M.t2 x)) := by
                rw [hM.1.t0_t2]; exact M.toMap.sameVertex_t2 (M.t0 x)
              have := (lab_eq_of_sameVertex hM hsv).symm.trans hunlab
              rw [h] at hli; rw [hli] at this; cases this
          rcases next_surv_of_sameEdge_contract hM.1 x hE2 hnl h1' hvx with ⟨hs1, _⟩ | ⟨_, hs2, _⟩
          · rw [Function.iterate_succ_apply'] at h2'; exact absurd h2' hs1
          · rw [show q i + 2 = 2 + q i by omega, Function.iterate_add_apply]; exact hs2
    have hskip_props : ∀ i : Fin ω.length,
        ¬ M.SameEdge x (M.faceStep^[q i + skip i] c₀) ∧
        (∀ t, t < skip i → M.SameEdge x (M.faceStep^[q i + t] c₀)) ∧
        M'.lab (e.symm ⟨M.faceStep^[q i + skip i] c₀,
          fun h => hskip_surv i (M.toMap.dual_sameEdge_iff.mp h)⟩) = some ω[i] := by
      intro i
      refine ⟨hskip_surv i, ?_, ?_⟩
      · intro t ht
        dsimp only [skip] at ht
        by_cases h1 : ¬ M.SameEdge x (M.faceStep^[q i] c₀)
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)] at ht; omega
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1)] at ht
          have h1' : M.SameEdge x (M.faceStep^[q i] c₀) := not_not.mp h1
          by_cases h2 : ¬ M.SameEdge x (M.faceStep^[q i + 1] c₀)
          · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)] at ht
            have : t = 0 := by omega
            subst this; simpa using h1'
          · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2)] at ht
            have h2' : M.SameEdge x (M.faceStep^[q i + 1] c₀) := not_not.mp h2
            have : t = 0 ∨ t = 1 := by omega
            rcases this with rfl | rfl
            · simpa using h1'
            · exact h2'
      · have hli := hq_lab i
        have hval := hlab_eval (e.symm ⟨M.faceStep^[q i + skip i] c₀,
          fun h => hskip_surv i (M.toMap.dual_sameEdge_iff.mp h)⟩)
        rw [hval]
        simp only [e, Equiv.apply_symm_apply]
        by_cases h1 : ¬ M.SameEdge x (M.faceStep^[q i] c₀)
        · have hs0 : skip i = 0 := by dsimp only [skip]; exact ite_eq_left_iff.mpr (fun hn => absurd h1 hn)
          rw [hs0, add_zero]
          have hnt0 : ¬ M.SameVertex (M.t0 x) (M.faceStep^[q i] c₀) := fun h => by
            have := (lab_eq_of_sameVertex hM h).symm.trans hunlab
            rw [hli] at this; cases this
          simp only [hnt0, ↓reduceIte, hli]
        · have h1' : M.SameEdge x (M.faceStep^[q i] c₀) := not_not.mp h1
          have hvx : M.SameVertex x (M.faceStep^[q i] c₀) := by
            rcases (M.toMap.sameEdge_iff hM.1).mp h1' with h | h | h | h
            · rw [h]; exact M.toMap.sameVertex_refl x
            · rw [h, hunlab] at hli; cases hli
            · rw [h]; exact M.toMap.sameVertex_t2 x
            · have hsv : M.SameVertex (M.t0 x) (M.t0 (M.t2 x)) := by
                rw [hM.1.t0_t2]; exact M.toMap.sameVertex_t2 (M.t0 x)
              have := (lab_eq_of_sameVertex hM hsv).symm.trans hunlab
              rw [h] at hli; rw [hli] at this; cases this
          have hlab_x : M.lab x = some ω[i] := (lab_eq_of_sameVertex hM hvx).trans hli
          by_cases h2 : ¬ M.SameEdge x (M.faceStep^[q i + 1] c₀)
          · have hs1 : skip i = 1 := by
              dsimp only [skip]
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
                ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
            rw [hs1]
            rcases next_surv_of_sameEdge_contract hM.1 x hE2 hnl h1' hvx with ⟨_, hv1⟩ | ⟨hs1', _, _⟩
            · rw [Function.iterate_succ_apply']; simp only [hv1, ↓reduceIte, hlab_x]
            · rw [Function.iterate_succ_apply'] at h2; exact absurd hs1' h2
          · have hs2 : skip i = 2 := by
              dsimp only [skip]
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
                ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
            rw [hs2]
            have h2' : M.SameEdge x (M.faceStep^[q i + 1] c₀) := not_not.mp h2
            rcases next_surv_of_sameEdge_contract hM.1 x hE2 hnl h1' hvx with ⟨hs1', _⟩ | ⟨_, _, hv2⟩
            · rw [Function.iterate_succ_apply'] at h2'; exact absurd h2' hs1'
            · have hv2' : M.SameVertex x (M.faceStep^[q i + 2] c₀) := by
                rw [show q i + 2 = 2 + q i by omega, Function.iterate_add_apply]; exact hv2
              have hnt0 : ¬ M.SameVertex (M.t0 x) (M.faceStep^[q i + 2] c₀) :=
                fun h => hnl (hv2'.trans h.symm)
              simp only [hnt0, ↓reduceIte]
              exact (lab_eq_of_sameVertex hM hv2').symm.trans hlab_x
    -- Let `s₀ = skip 0`, `u₀ = e.symm (faceStep^[s₀] c₀)`.
    let s₀ := skip ⟨0, hωpos⟩
    have hs₀_surv : ¬ M.SameEdge x (M.faceStep^[s₀] c₀) := by
      have := (hskip_props ⟨0, hωpos⟩).1; rwa [hq0, zero_add] at this
    have hs₀_surv_d : ¬ M.toMap.dual.SameEdge x (M.faceStep^[s₀] c₀) :=
      fun h => hs₀_surv (M.toMap.dual_sameEdge_iff.mp h)
    let u₀ : Fin M'.F := e.symm ⟨M.faceStep^[s₀] c₀, hs₀_surv_d⟩
    have hsf_u₀ : M'.SameFace f₀ u₀ :=
      (hsf_con f₀ u₀).mpr (by
        simp only [u₀, e, Equiv.apply_symm_apply]
        exact hfc₀.trans (M.toMap.sameFace_faceStep_iterate c₀ s₀))
    -- Counting surviving indices in `[s₀, b)`:
    let cnt : ℕ → ℕ := fun b => ((Finset.Ico s₀ b).filter fun j => ¬ M.SameEdge x (M.faceStep^[j] c₀)).card
    -- Strong induction: for any `d` with `s₀ ≤ d` and `¬ SameEdge x (faceStep^[d] c₀)`,
    -- `M'.faceStep^[cnt d] u₀ = e.symm ⟨faceStep^[d] c₀, _⟩`.
    have hcnt_iter : ∀ d, s₀ ≤ d → ∀ (hd : ¬ M.SameEdge x (M.faceStep^[d] c₀)),
        M'.faceStep^[cnt d] u₀ = e.symm ⟨M.faceStep^[d] c₀, fun h => hd (M.toMap.dual_sameEdge_iff.mp h)⟩ := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro hsd hd
        by_cases heq : d = s₀
        · subst heq
          have hc0 : cnt s₀ = 0 := by simp [cnt]
          rw [hc0]; rfl
        · let S := (Finset.Ico s₀ d).filter fun j => ¬ M.SameEdge x (M.faceStep^[j] c₀)
          have hSne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hs₀_surv⟩⟩
          let d' := S.max' hSne
          have hd'_mem : d' ∈ S := Finset.max'_mem S hSne
          have hd'_ico : s₀ ≤ d' ∧ d' < d := Finset.mem_Ico.mp (Finset.mem_filter.mp hd'_mem).1
          have hd'_surv : ¬ M.SameEdge x (M.faceStep^[d'] c₀) := (Finset.mem_filter.mp hd'_mem).2
          have hbetween : ∀ j, d' < j → j < d → M.SameEdge x (M.faceStep^[j] c₀) := by
            intro j hj1 hj2
            by_contra hns
            have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hj2⟩, hns⟩
            have := Finset.le_max' S j hj_mem
            omega
          have hcnt_step : cnt d = cnt d' + 1 := by
            have hS_eq : S = insert d' ((Finset.Ico s₀ d').filter fun j => ¬ M.SameEdge x (M.faceStep^[j] c₀)) := by
              ext j
              simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3⟩
                have hle : j ≤ d' := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩)
                rcases eq_or_lt_of_le hle with rfl | hlt'
                · exact Or.inl rfl
                · exact Or.inr ⟨⟨h1, hlt'⟩, h3⟩
              · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
                · exact ⟨hd'_ico, hd'_surv⟩
                · exact ⟨⟨h1, by omega⟩, h3⟩
            have hnotmem : d' ∉ (Finset.Ico s₀ d').filter fun j => ¬ M.SameEdge x (M.faceStep^[j] c₀) := by
              simp
            change S.card = _ + 1
            rw [hS_eq, Finset.card_insert_of_notMem hnotmem]
          have hfstep : M'.faceStep (e.symm ⟨M.faceStep^[d'] c₀, fun h => hd'_surv (M.toMap.dual_sameEdge_iff.mp h)⟩) =
              e.symm ⟨M.faceStep^[d] c₀, fun h => hd (M.toMap.dual_sameEdge_iff.mp h)⟩ := by
            apply e.injective; apply Subtype.ext
            have hcases := conEdgeEquiv_faceStep_cases hM.1 x
              (e.symm ⟨M.faceStep^[d'] c₀, fun h => hd'_surv (M.toMap.dual_sameEdge_iff.mp h)⟩)
            simp only [e, Equiv.apply_symm_apply] at hcases
            have h1eq : M.faceStep (M.faceStep^[d'] c₀) = M.faceStep^[d' + 1] c₀ :=
              (Function.iterate_succ_apply' M.faceStep d' c₀).symm
            have h2eq : M.faceStep^[2] (M.faceStep^[d'] c₀) = M.faceStep^[d' + 2] c₀ := by
              rw [← Function.iterate_add_apply, Nat.add_comm]
            have h3eq : M.faceStep^[3] (M.faceStep^[d'] c₀) = M.faceStep^[d' + 3] c₀ := by
              rw [← Function.iterate_add_apply, Nat.add_comm]
            rw [h1eq, h2eq, h3eq] at hcases
            rcases hcases with ⟨hn1, hv⟩ | ⟨hs1, hn2, hv⟩ | ⟨hs1, hs2, hn3, hv⟩
            · have hd_eq : d = d' + 1 := by
                by_contra hne
                exact hn1 (hbetween (d' + 1) (by omega) (by omega))
              rw [hv, ← hd_eq]; simp [e]; rfl
            · have hne1 : d ≠ d' + 1 := fun h => hd (h ▸ hs1)
              have hd_eq : d = d' + 2 := by
                by_contra hne
                exact hn2 (hbetween (d' + 2) (by omega) (by omega))
              rw [hv, ← hd_eq]; simp [e]; rfl
            · have hne1 : d ≠ d' + 1 := fun h => hd (h ▸ hs1)
              have hne2 : d ≠ d' + 2 := fun h => hd (h ▸ hs2)
              have hd_eq : d = d' + 3 := by
                by_contra hne
                exact hn3 (hbetween (d' + 3) (by omega) (by omega))
              rw [hv, ← hd_eq]; simp [e]; rfl
          rw [hcnt_step, Function.iterate_succ_apply', ih d' hd'_ico.2 hd'_ico.1 hd'_surv, hfstep]
    -- Compute `M'.faceLength u₀ = cnt (s₀ + L)`.
    have hsL_eq : M.faceStep^[s₀ + L] c₀ = M.faceStep^[s₀] c₀ := by
      rw [Function.iterate_add_apply, M.toMap.faceStep_iterate_faceLength]
    have hsL_surv : ¬ M.SameEdge x (M.faceStep^[s₀ + L] c₀) := hsL_eq ▸ hs₀_surv
    have hcnt_pos : 0 < cnt (s₀ + L) := Finset.card_pos.mpr
      ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hs₀_surv⟩⟩
    have hper : M'.faceStep^[cnt (s₀ + L)] u₀ = u₀ := by
      rw [hcnt_iter (s₀ + L) (by omega) hsL_surv]
      exact congrArg e.symm (Subtype.ext hsL_eq)
    have hflen : M'.faceLength u₀ = cnt (s₀ + L) := by
      apply le_antisymm
      · exact Function.IsPeriodicPt.minimalPeriod_le hcnt_pos hper
      · by_contra hlt'
        push Not at hlt'
        let p := M'.faceLength u₀
        have hp_pos : 0 < p := hM'_cl.faceLength_pos u₀
        have hex_d : ∃ d, s₀ ≤ d ∧ d < s₀ + L ∧ ¬ M.SameEdge x (M.faceStep^[d] c₀) ∧ cnt d = p := by
          have hle_cnt : ∃ d, s₀ ≤ d ∧ d < s₀ + L ∧ p < cnt (d + 1) :=
            ⟨s₀ + L - 1, by omega, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
          let d := Nat.find hle_cnt
          have hd_spec : s₀ ≤ d ∧ d < s₀ + L ∧ p < cnt (d + 1) := Nat.find_spec hle_cnt
          have hmin : ∀ m < d, ¬ (s₀ ≤ m ∧ m < s₀ + L ∧ p < cnt (m + 1)) := fun m hm => Nat.find_min hle_cnt hm
          have hcnt_le : cnt d ≤ p := by
            by_cases hd0 : d = s₀
            · rw [hd0]; simp [cnt]
            · have := hmin (d - 1) (by omega)
              have hsub : d - 1 + 1 = d := by omega
              rw [hsub] at this
              omega
          have hstep_cnt : cnt (d + 1) ≤ cnt d + 1 := by
            have hsub : (Finset.Ico s₀ (d + 1)).filter (fun j => ¬ M.SameEdge x (M.faceStep^[j] c₀)) ⊆
                insert d ((Finset.Ico s₀ d).filter (fun j => ¬ M.SameEdge x (M.faceStep^[j] c₀))) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert] at hj ⊢
              rcases eq_or_lt_of_le (show j ≤ d by omega) with rfl | hltj
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨hj.1.1, hltj⟩, hj.2⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          have hcnt_eq : cnt d = p := by omega
          have hsurv_d : ¬ M.SameEdge x (M.faceStep^[d] c₀) := by
            by_contra hns
            have heq_set : (Finset.Ico s₀ (d + 1)).filter (fun j => ¬ M.SameEdge x (M.faceStep^[j] c₀)) =
                (Finset.Ico s₀ d).filter (fun j => ¬ M.SameEdge x (M.faceStep^[j] c₀)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_Ico]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3⟩
                have hne : j ≠ d := fun heq => h3 (heq ▸ hns)
                exact ⟨⟨h1, by omega⟩, h3⟩
              · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
            have : cnt (d + 1) = cnt d := congrArg Finset.card heq_set
            omega
          exact ⟨d, hd_spec.1, hd_spec.2.1, hsurv_d, hcnt_eq⟩
        obtain ⟨d, hsd, hdL, hsurv_d, hcnt_d⟩ := hex_d
        have hstep_d := hcnt_iter d hsd hsurv_d
        rw [hcnt_d, M'.toMap.faceStep_iterate_faceLength] at hstep_d
        have hval := congrArg Subtype.val (e.symm.injective hstep_d.symm)
        have hd_gt : s₀ < d := by
          by_contra hle
          have : d = s₀ := by omega
          subst this; simp [cnt] at hcnt_d; omega
        have hdiff : M.faceStep^[d - s₀] (M.faceStep^[s₀] c₀) = M.faceStep^[s₀] c₀ := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hsd]; exact hval
        have hL_s₀ : M.faceLength (M.faceStep^[s₀] c₀) = L :=
          hM.1.faceLength_eq_of_sameFace (M.toMap.sameFace_faceStep_iterate c₀ s₀)
        have := Function.IsPeriodicPt.minimalPeriod_le (show 0 < d - s₀ by omega) hdiff
        change M.faceLength (M.faceStep^[s₀] c₀) ≤ d - s₀ at this
        omega
    let target : Fin ω.length → ℕ := fun i => q i + skip i
    have htarget_ge : ∀ i, s₀ ≤ target i := by
      intro i
      by_contra hlt'
      have hmem := (hskip_props ⟨0, hωpos⟩).2.1 (target i) (by omega)
      rw [hq0, zero_add] at hmem
      exact (hskip_props i).1 hmem
    have htarget_mono : StrictMono target := by
      intro i j hij
      have hqm := hq_mono hij
      have hle : target i ≤ target j := by
        by_contra hgt
        push Not at hgt
        have ht : target j - q i < skip i := by dsimp only [target] at hgt ⊢; omega
        have hmem := (hskip_props i).2.1 (target j - q i) ht
        rw [Nat.add_sub_cancel' (by dsimp only [target] at hgt ⊢; omega)] at hmem
        exact (hskip_props j).1 hmem
      have hne : target i ≠ target j := by
        intro heq
        have hli := (hskip_props i).2.2
        have hlj := (hskip_props j).2.2
        have hsame : M'.lab (e.symm ⟨M.faceStep^[target i] c₀,
              fun h => (hskip_props i).1 (M.toMap.dual_sameEdge_iff.mp h)⟩) =
            M'.lab (e.symm ⟨M.faceStep^[target j] c₀,
              fun h => (hskip_props j).1 (M.toMap.dual_sameEdge_iff.mp h)⟩) := by
          congr 2; apply Subtype.ext; exact congrArg (fun k => M.faceStep^[k] c₀) heq
        rw [hli, hlj] at hsame
        have hij' : i = j := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj hsame))
        exact hij.ne hij'
      omega
    have htarget_lt : ∀ i, target i < s₀ + L := by
      intro i
      have hqiL : q i < L := hq_lt i
      have hle : target i ≤ s₀ + L := by
        by_contra hgt
        have ht : s₀ + L - q i < skip i := by dsimp only [target] at hgt ⊢; omega
        have hmem := (hskip_props i).2.1 (s₀ + L - q i) ht
        rw [Nat.add_sub_cancel' (by omega)] at hmem
        exact hsL_surv hmem
      have hne : target i ≠ s₀ + L := by
        intro heq
        by_cases hi0 : i.1 = 0
        · have : i = ⟨0, hωpos⟩ := Fin.ext hi0
          rw [this] at heq; dsimp only [target, s₀] at heq; rw [hq0, zero_add] at heq; omega
        · have hli := (hskip_props i).2.2
          have hl0 := (hskip_props ⟨0, hωpos⟩).2.2
          have hsame : M'.lab (e.symm ⟨M.faceStep^[target i] c₀,
                fun h => (hskip_props i).1 (M.toMap.dual_sameEdge_iff.mp h)⟩) =
              M'.lab (e.symm ⟨M.faceStep^[q ⟨0, hωpos⟩ + skip ⟨0, hωpos⟩] c₀,
                fun h => (hskip_props ⟨0, hωpos⟩).1 (M.toMap.dual_sameEdge_iff.mp h)⟩) := by
            congr 2; apply Subtype.ext
            change M.faceStep^[target i] c₀ = M.faceStep^[q ⟨0, hωpos⟩ + skip ⟨0, hωpos⟩] c₀
            rw [heq, hq0, zero_add, hsL_eq]
          rw [hli, hl0] at hsame
          have hi0' : i = ⟨0, hωpos⟩ := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj hsame))
          exact hi0 (congrArg Fin.val hi0')
      omega
    have hcnt_lt_of_surv : ∀ a b, s₀ ≤ a → a < b → ¬ M.SameEdge x (M.faceStep^[a] c₀) → cnt a < cnt b := by
      intro a b hsa hab ha
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
        exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
      · have hmem : a ∈ (Finset.Ico s₀ b).filter (fun j => ¬ M.SameEdge x (M.faceStep^[j] c₀)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hsa, hab⟩, ha⟩
        rw [← heq] at hmem
        simp at hmem
    refine ⟨u₀, hsf_u₀, fun i => cnt (target i), ?_, ?_, ?_⟩
    · intro i j hij
      exact hcnt_lt_of_surv (target i) (target j) (htarget_ge i) (htarget_mono hij) (hskip_props i).1
    · intro i
      rw [hflen]
      exact hcnt_lt_of_surv (target i) (s₀ + L) (htarget_ge i) (htarget_lt i) (hskip_props i).1
    · intro i
      rw [hcnt_iter (target i) (htarget_ge i) (hskip_props i).1]
      exact (hskip_props i).2.2

/-! ## Main shrinking theorem -/

/-- Any valid sphere `NodeMap` (`eulerChar = 2`) with labels below `n` and `K` pairwise distinct
marked faces carrying `Nodup` label lists can be shrunk to a valid sphere `NodeMap` `M'` with
`M'.F ≤ 4 * (n + K + 1)`, the exact same `IsNode`s, and `K` pairwise distinct faces carrying the
same label lists around them. -/
theorem exists_shrunk_sphere {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {n K : ℕ} (hbound : ∀ v, M.IsNode v → v < n)
    (faces : Fin K → Fin M.F) (ω : Fin K → List ℕ)
    (hdist : ∀ i j : Fin K, i ≠ j → ¬ M.SameFace (faces i) (faces j))
    (hnd : ∀ i : Fin K, (ω i).Nodup)
    (happ : ∀ i : Fin K, M.AppearsAround (faces i) (ω i)) :
    ∃ (M' : NodeMap) (faces' : Fin K → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      M'.F ≤ 4 * (n + K + 1) ∧
      (∀ i j : Fin K, i ≠ j → ¬ M'.SameFace (faces' i) (faces' j)) ∧
      (∀ i : Fin K, M'.AppearsAround (faces' i) (ω i)) := by
  -- Strong induction on `M.F`.
  suffices h : ∀ F : ℕ, ∀ (M : NodeMap), M.F = F →
      M.IsValid → M.eulerChar = 2 →
      (∀ v, M.IsNode v → v < n) →
      ∀ (faces : Fin K → Fin M.F),
      (∀ i j : Fin K, i ≠ j → ¬ M.SameFace (faces i) (faces j)) →
      (∀ i : Fin K, M.AppearsAround (faces i) (ω i)) →
      ∃ (M' : NodeMap) (faces' : Fin K → Fin M'.F),
        M'.IsValid ∧ M'.eulerChar = 2 ∧
        (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
        M'.F ≤ 4 * (n + K + 1) ∧
        (∀ i j : Fin K, i ≠ j → ¬ M'.SameFace (faces' i) (faces' j)) ∧
        (∀ i : Fin K, M'.AppearsAround (faces' i) (ω i)) by
    exact h M.F M rfl hM hχ hbound faces hdist happ
  intro F
  induction F using Nat.strongRecOn with
  | ind F ih =>
    intro M hMF hM hχ hbound faces hdist happ
    have h4E : M.F = 4 * Nat.card (Quot M.eStep) := M.toMap.F_eq_four_mul_edges hM.1
    by_cases hE2 : 2 ≤ Nat.card (Quot M.eStep)
    · -- Case 1: There is an unlabeled vertex AND `2 ≤ V` → contract an incident non-loop edge!
      by_cases hcon : (∃ z : Fin M.F, M.lab z = none) ∧ 2 ≤ Nat.card (Quot M.vStep)
      · obtain ⟨⟨z, hz⟩, hV2⟩ := hcon
        obtain ⟨u, hzu, hnl_u⟩ := exists_nonLoop_of_two_verts hM.1 hV2 z
        have hu_lab : M.lab u = none := (lab_eq_of_sameVertex hM hzu).symm.trans hz
        let x := M.t0 u
        have hnl : ¬ M.SameVertex x (M.t0 x) := by
          dsimp only [x]; rw [hM.1.t0_t0]; exact fun h => hnl_u h.symm
        have hunlab : M.lab (M.t0 x) = none := by dsimp only [x]; rw [hM.1.t0_t0]; exact hu_lab
        let M₁ := M.conEdge x
        let e := M.toMap.dual.deleteEdgeEquiv x
        obtain ⟨hM₁_cl, _, hsf_con, hF₁, hχ₁⟩ := conEdge_props hM.1 x hE2 hnl
        have hM₁_val : M₁.IsValid := conEdge_isValid hM x hE2 hnl hunlab
        have hM₁_node : ∀ v, M₁.IsNode v ↔ M.IsNode v := conEdge_isNode_iff hM x hE2 hnl hunlab
        have hM₁_F : M₁.F + 4 = M.F := Map.contractEdge_F_add_four hM.1 x
        -- Lift every marked face `faces i` to a surviving flag `faces₁ i` in the same face!
        have _ : Finite (Quot M₁.fStep) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
        have _ : Finite (Quot M.fStep) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
        let φ : Quot M₁.fStep → Quot M.fStep :=
          Quot.lift (fun a => Quot.mk M.fStep (e a).1) (fun a b hab =>
            (hsf_con a b).mp (Quot.sound hab))
        have hφ_inj : Function.Injective φ := by
          intro q₁ q₂ hq
          obtain ⟨a, rfl⟩ := Quot.exists_rep q₁
          obtain ⟨b, rfl⟩ := Quot.exists_rep q₂
          exact (hsf_con a b).mpr hq
        have hφ_surj := surjective_of_injective_card_eq φ hφ_inj hF₁
        have hrep : ∀ i : Fin K, ∃ a : Fin M₁.F, M.SameFace (faces i) (e a).1 := by
          intro i
          obtain ⟨q, hq⟩ := hφ_surj (Quot.mk M.fStep (faces i))
          obtain ⟨a, rfl⟩ := Quot.exists_rep q
          exact ⟨a, hq.symm⟩
        let faces₁ : Fin K → Fin M₁.F := fun i => (hrep i).choose
        have hfaces₁ : ∀ i : Fin K, M.SameFace (faces i) (e (faces₁ i)).1 :=
          fun i => (hrep i).choose_spec
        have hdist₁ : ∀ i j : Fin K, i ≠ j → ¬ M₁.SameFace (faces₁ i) (faces₁ j) := by
          intro i j hij hsf
          have hsfM := (hsf_con (faces₁ i) (faces₁ j)).mp hsf
          exact hdist i j hij ((hfaces₁ i).trans (hsfM.trans (hfaces₁ j).symm))
        have happ₁ : ∀ i : Fin K, M₁.AppearsAround (faces₁ i) (ω i) := by
          intro i
          exact conEdge_appearsAround hM x hE2 hnl hunlab (hnd i)
            (NodeMap.appearsAround_of_sameFace (hfaces₁ i) (happ i))
        obtain ⟨M', faces', h1, h2, h3, h4, h5, h6⟩ :=
          ih M₁.F (by omega) M₁ rfl hM₁_val (hχ₁.trans hχ)
            (fun v hv => hbound v ((hM₁_node v).mp hv)) faces₁ hdist₁ happ₁
        exact ⟨M', faces', h1, h2, fun v => (h3 v).trans (hM₁_node v), h4, h5, h6⟩
      · -- Case 2: There is an unmarked face AND `2 ≤ F` → delete an incident edge!
        by_cases hdel : (∃ z : Fin M.F, ∀ i : Fin K, ¬ M.SameFace (faces i) z) ∧
            2 ≤ Nat.card (Quot M.fStep)
        · obtain ⟨⟨z, hz⟩, hF2⟩ := hdel
          obtain ⟨u, hzu, hnf_u⟩ := exists_distinct_face_edge_of_two_faces hM.1 hF2 z
          let x := M.t2 u
          have hnf : ¬ M.SameFace x (M.t2 x) := by
            dsimp only [x]; rw [hM.1.t2_t2]; exact fun h => hnf_u h.symm
          have hunm : ∀ i : Fin K, ¬ M.SameFace (faces i) (M.t2 x) := by
            intro i hsf
            dsimp only [x] at hsf; rw [hM.1.t2_t2] at hsf
            exact hz i (hsf.trans hzu.symm)
          let M₁ := M.delEdge x
          let e := M.toMap.deleteEdgeEquiv x
          obtain ⟨hM₁_cl, _, hsf₁, _, hχ₁, _⟩ := Map.deleteEdge_of_not_sameFace hM.1 x hE2 hnf
          have hM₁_val : M₁.IsValid := delEdge_isValid hM x hM₁_cl
          have hM₁_node : ∀ v, M₁.IsNode v ↔ M.IsNode v := delEdge_isNode_iff hM x hE2 hnf
          have hM₁_F : M₁.F + 4 = M.F := Map.deleteEdge_F_add_four hM.1 x
          -- Pick a surviving flag for each marked face `faces i`:
          -- If `¬ SameFace x (faces i)`, then `faces i` itself survives!
          -- If `SameFace x (faces i)`, the merged face has a surviving flag (since `2 ≤ E`).
          have hmerged_surv : ∃ a : Fin M₁.F, M.SameFace x (e a).1 ∨ M.SameFace (M.t2 x) (e a).1 := by
            by_cases hL1 : M.faceLength x = 1
            · have hL'2 : 2 ≤ M.faceLength (M.t0 (M.t2 x)) := by
                have hpos := hM.1.faceLength_pos (M.t0 (M.t2 x))
                by_contra hlt
                exact not_both_monogon hM.1 x hE2 hL1 (by omega)
              have hsurv : ¬ M.SameEdge x (M.t1 (M.t2 x)) := by
                rw [Map.sameEdge_iff hM.1]
                rintro (h | h | h | h)
                · exact hnf ((M.toMap.sameFace_t1 (M.t2 x)).trans (by rw [h])).symm
                · exact hnf ((M.toMap.sameFace_t1 (M.t2 x)).trans
                    (by rw [h]; exact (M.toMap.sameFace_t0 x).symm)).symm
                · exact hM.1.t1_ne (M.t2 x) h
                · have h1 : Function.IsPeriodicPt M.faceStep 1 (M.t0 (M.t2 x)) := by
                    show M.faceStep (M.t0 (M.t2 x)) = M.t0 (M.t2 x)
                    unfold Map.faceStep; rw [hM.1.t0_t0]; exact h
                  have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < 1) h1
                  change M.faceLength (M.t0 (M.t2 x)) ≤ 1 at this
                  omega
              exact ⟨e.symm ⟨M.t1 (M.t2 x), hsurv⟩, Or.inr (by
                simp only [e, Equiv.apply_symm_apply]; exact M.toMap.sameFace_t1 (M.t2 x))⟩
            · have hL2 : 2 ≤ M.faceLength x := by have := hM.1.faceLength_pos x; omega
              have hsurv : ¬ M.SameEdge x (M.t1 (M.t0 x)) := by
                rw [Map.sameEdge_iff hM.1]
                rintro (h | h | h | h)
                · have h1 : Function.IsPeriodicPt M.faceStep 1 x := h
                  have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < 1) h1
                  change M.faceLength x ≤ 1 at this
                  omega
                · exact hM.1.t1_ne (M.t0 x) h
                · exact hnf ((M.toMap.sameFace_t0 x).trans
                    ((M.toMap.sameFace_t1 (M.t0 x)).trans (by rw [h])))
                · exact hnf ((M.toMap.sameFace_t0 x).trans
                    ((M.toMap.sameFace_t1 (M.t0 x)).trans (by rw [h]; exact (M.toMap.sameFace_t0 (M.t2 x)).symm)))
              exact ⟨e.symm ⟨M.t1 (M.t0 x), hsurv⟩, Or.inl (by
                simp only [e, Equiv.apply_symm_apply]
                exact (M.toMap.sameFace_t0 x).trans (M.toMap.sameFace_t1 (M.t0 x)))⟩
          have hrep : ∀ i : Fin K, ∃ a : Fin M₁.F,
              (¬ M.SameFace x (faces i) ∧ (e a).1 = faces i) ∨
              (M.SameFace x (faces i) ∧ (M.SameFace x (e a).1 ∨ M.SameFace (M.t2 x) (e a).1)) := by
            intro i
            by_cases hfx : M.SameFace x (faces i)
            · obtain ⟨a, ha⟩ := hmerged_surv
              exact ⟨a, Or.inr ⟨hfx, ha⟩⟩
            · have hsurv : ¬ M.SameEdge x (faces i) := by
                rw [Map.sameEdge_iff hM.1]
                rintro (h | h | h | h)
                · exact hfx (h ▸ M.toMap.sameFace_refl x)
                · exact hfx (h ▸ M.toMap.sameFace_t0 x)
                · exact hunm i (h ▸ M.toMap.sameFace_refl _)
                · exact hunm i (h ▸ (M.toMap.sameFace_t0 (M.t2 x)).symm)
              exact ⟨e.symm ⟨faces i, hsurv⟩, Or.inl ⟨hfx, by simp [e]⟩⟩
          let faces₁ : Fin K → Fin M₁.F := fun i => (hrep i).choose
          have hfaces₁ := fun i => (hrep i).choose_spec
          have hdist₁ : ∀ i j : Fin K, i ≠ j → ¬ M₁.SameFace (faces₁ i) (faces₁ j) := by
            intro i j hij hsf
            rw [hsf₁] at hsf
            rcases hfaces₁ i with ⟨hni, hei⟩ | ⟨hxi, hmi⟩ <;>
            rcases hfaces₁ j with ⟨hnj, hej⟩ | ⟨hxj, hmj⟩
            · rw [hei, hej] at hsf
              rcases hsf with h | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hdist i j hij h
              · exact hni h1
              · exact hunm i h1.symm
            · rw [hei] at hsf
              rcases hsf with h | ⟨h1, _⟩ | ⟨h1, _⟩
              · rcases hmj with hm | hm
                · exact hni (hm.trans h.symm)
                · exact hunm i (h.trans hm.symm)
              · exact hni h1
              · exact hunm i h1.symm
            · rw [hej] at hsf
              rcases hsf with h | ⟨_, h2⟩ | ⟨_, h2⟩
              · rcases hmi with hm | hm
                · exact hnj (hm.trans h)
                · exact hunm j (h.symm.trans hm.symm)
              · exact hunm j h2.symm
              · exact hnj h2
            · exact hdist i j hij (hxi.symm.trans hxj)
          have happ₁ : ∀ i : Fin K, M₁.AppearsAround (faces₁ i) (ω i) := by
            intro i
            rcases hfaces₁ i with ⟨hni, hei⟩ | ⟨hxi, hmi⟩
            · apply delEdge_appearsAround_untouched hM x hE2 hnf
              · rw [hei]; exact hni
              · rw [hei]; exact fun h => hunm i h.symm
              · rw [hei]; exact happ i
            · rcases hmi with hm | hm
              · exact delEdge_appearsAround_merged hM x hE2 hnf hm (hnd i)
                  (NodeMap.appearsAround_of_sameFace hxi.symm (happ i))
              · -- `faces₁ i` is in `f(t2 x)`, which in `M₁` is the SAME face as `f(x)`!
                -- If `faceLength x ≥ 2`, there is a surviving flag `a` in `f(x)`, which has `M₁.SameFace (faces₁ i) a`!
                -- If `faceLength x = 1`, `ω i` has length `≤ 1` and `w 1` in `f(t2 x)` has the same label as `x`!
                by_cases hL1 : M.faceLength x = 1
                · have hL'2 : 2 ≤ M.faceLength (M.t0 (M.t2 x)) := by
                    have hpos := hM.1.faceLength_pos (M.t0 (M.t2 x))
                    by_contra hlt; exact not_both_monogon hM.1 x hE2 hL1 (by omega)
                  have hw1_surv : ¬ M.SameEdge x (M.t1 (M.t2 x)) := by
                    rw [Map.sameEdge_iff hM.1]
                    rintro (h | h | h | h)
                    · exact hnf ((M.toMap.sameFace_t1 (M.t2 x)).trans (by rw [h])).symm
                    · exact hnf ((M.toMap.sameFace_t1 (M.t2 x)).trans
                        (by rw [h]; exact (M.toMap.sameFace_t0 x).symm)).symm
                    · exact hM.1.t1_ne (M.t2 x) h
                    · have h1 : Function.IsPeriodicPt M.faceStep 1 (M.t0 (M.t2 x)) := by
                        show M.faceStep (M.t0 (M.t2 x)) = M.t0 (M.t2 x)
                        unfold Map.faceStep; rw [hM.1.t0_t0]; exact h
                      have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < 1) h1
                      change M.faceLength (M.t0 (M.t2 x)) ≤ 1 at this
                      omega
                  let z₀ : Fin M₁.F := e.symm ⟨M.t1 (M.t2 x), hw1_surv⟩
                  have hsf_z₀ : M₁.SameFace (faces₁ i) z₀ := (hsf₁ _ _).mpr (Or.inl (by
                    simp only [z₀, e, Equiv.apply_symm_apply]
                    exact hm.symm.trans (M.toMap.sameFace_t1 (M.t2 x))))
                  obtain ⟨y, hfy, pos, hmono, hlt, hlab⟩ :=
                    NodeMap.appearsAround_of_sameFace hxi.symm (happ i)
                  have hLy : M.faceLength y = 1 :=
                    (hM.1.faceLength_eq_of_sameFace hfy).trans hL1
                  have hω_le : (ω i).length ≤ 1 := by
                    by_contra hgt; push Not at hgt
                    have h0 := hlt ⟨0, by omega⟩; have h1 := hlt ⟨1, by omega⟩
                    have := hmono (Fin.mk_lt_mk.mpr (show (0 : ℕ) < 1 by omega) :
                      (⟨0, by omega⟩ : Fin (ω i).length) < ⟨1, by omega⟩)
                    omega
                  refine ⟨z₀, hsf_z₀, fun _ => 0, fun a b hab => by omega,
                    fun _ => hM₁_cl.faceLength_pos z₀, fun j => ?_⟩
                  have hj0 : pos j = 0 := by have := hlt j; omega
                  have hlj := hlab j; rw [hj0, Function.iterate_zero_apply] at hlj
                  have ht1x : M.t1 x = M.t0 x := by
                    have := hL1 ▸ M.toMap.faceStep_iterate_faceLength x
                    rw [Function.iterate_one] at this
                    exact hM.1.t1_injective (by rw [hM.1.t1_t1]; exact this.symm)
                  have hsv_xy : M.SameVertex x y := by
                    rcases hM.1.sameFace_iff_orbits.mp hfy with horb | horb
                    · obtain ⟨k, hk, heq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb
                      have : k = 0 := by omega
                      subst this; rw [← heq]; exact M.toMap.sameVertex_refl x
                    · obtain ⟨k, hk, heq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb
                      have hL0 : M.faceLength (M.t0 x) = 1 :=
                        (hM.1.faceLength_eq_of_sameFace (M.toMap.sameFace_t0 x)).trans hL1
                      have : k = 0 := by omega
                      subst this; rw [← heq, Function.iterate_zero_apply, ← ht1x]
                      exact M.toMap.sameVertex_t1 x
                  change M.lab (e z₀).1 = some (ω i)[j]
                  simp only [z₀, e, Equiv.apply_symm_apply, (hM.2.1 _).1, (hM.2.1 _).2]
                  exact (lab_eq_of_sameVertex hM hsv_xy).trans hlj
                · have hL2 : 2 ≤ M.faceLength x := by have := hM.1.faceLength_pos x; omega
                  have hsurv : ¬ M.SameEdge x (M.t1 (M.t0 x)) := by
                    rw [Map.sameEdge_iff hM.1]
                    rintro (h | h | h | h)
                    · have h1 : Function.IsPeriodicPt M.faceStep 1 x := h
                      have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < 1) h1
                      change M.faceLength x ≤ 1 at this; omega
                    · exact hM.1.t1_ne (M.t0 x) h
                    · exact hnf ((M.toMap.sameFace_t0 x).trans
                        ((M.toMap.sameFace_t1 (M.t0 x)).trans (by rw [h])))
                    · exact hnf ((M.toMap.sameFace_t0 x).trans
                        ((M.toMap.sameFace_t1 (M.t0 x)).trans (by rw [h]; exact (M.toMap.sameFace_t0 (M.t2 x)).symm)))
                  let a : Fin M₁.F := e.symm ⟨M.t1 (M.t0 x), hsurv⟩
                  have ha_fx : M.SameFace x (e a).1 := by
                    simp only [a, e, Equiv.apply_symm_apply]
                    exact (M.toMap.sameFace_t0 x).trans (M.toMap.sameFace_t1 (M.t0 x))
                  have hsf_a : M₁.SameFace (faces₁ i) a :=
                    (hsf₁ _ _).mpr (Or.inr (Or.inr ⟨hm, ha_fx⟩))
                  exact NodeMap.appearsAround_of_sameFace hsf_a.symm
                    (delEdge_appearsAround_merged hM x hE2 hnf ha_fx (hnd i)
                      (NodeMap.appearsAround_of_sameFace hxi.symm (happ i)))
          obtain ⟨M', faces', h1, h2, h3, h4, h5, h6⟩ :=
            ih M₁.F (by omega) M₁ rfl hM₁_val (hχ₁.trans hχ)
              (fun v hv => hbound v ((hM₁_node v).mp hv)) faces₁ hdist₁ happ₁
          exact ⟨M', faces', h1, h2, fun v => (h3 v).trans (hM₁_node v), h4, h5, h6⟩
        · -- Neither Move 1 nor Move 2 applies!
          have hVle : Nat.card (Quot M.vStep) ≤ n + 1 := by
            by_cases hV2 : 2 ≤ Nat.card (Quot M.vStep)
            · have hall : ∀ z : Fin M.F, M.lab z ≠ none := fun z hz => hcon ⟨⟨z, hz⟩, hV2⟩
              exact (card_vStep_le_of_all_labeled hM hbound hall).trans (Nat.le_succ n)
            · omega
          have hFle : Nat.card (Quot M.fStep) ≤ K + 1 := by
            by_cases hF2 : 2 ≤ Nat.card (Quot M.fStep)
            · have hall : ∀ z : Fin M.F, ∃ i : Fin K, M.SameFace (faces i) z := by
                intro z
                by_contra hnone
                push Not at hnone
                exact hdel ⟨⟨z, hnone⟩, hF2⟩
              exact (card_fStep_le_of_all_marked faces hall).trans (Nat.le_succ K)
            · omega
          have hχ_eq : (Nat.card (Quot M.vStep) : ℤ) - Nat.card (Quot M.eStep) +
              Nat.card (Quot M.fStep) = 2 := hχ
          have hEle : Nat.card (Quot M.eStep) ≤ n + K := by omega
          exact ⟨M, faces, hM, hχ, fun _ => Iff.rfl, by omega, hdist, happ⟩
    · -- `E ≤ 1`, so `M.F ≤ 4 ≤ 4 * (n + K + 1)`.
      exact ⟨M, faces, hM, hχ, fun _ => Iff.rfl, by omega, hdist, happ⟩

end NodeMap

end MinorDecomp
