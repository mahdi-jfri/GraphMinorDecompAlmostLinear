module

public import MinorDecomp.Rim.PlanarOps
public import MinorDecomp.Maps.PasteFace
public import MinorDecomp.Maps.ChangeSurface
public import MinorDecomp.Maps.Surfaces
public import MinorDecomp.Society.Peel
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card

/-!
# Combinatorial sphere-map base cases, face fanning, and `(≤ 2)`-clique-sum gluing

This file provides purely combinatorial sphere-`NodeMap` operations (with no `GraphMinor` imports)
used by Thomassen's proof of Wagner's theorem (`MinorDecomp/Bridge/Wagner.lean`):

1. **`EmbedsSphereFin`**: a simple graph `K : SimpleGraph (Fin N)` embeds in the sphere iff there is
   a valid sphere `NodeMap` (`eulerChar = 2`) with labeled vertices `0, …, N - 1` realizing every
   adjacency of `K`.
2. **`NodeMap.fanFromCorner`**: triangulates the face of a corner `a` by repeatedly adding chords
   `addEdge a (faceStep^[2] a)`, connecting `lab a` to every vertex on that face while leaving all
   other faces untouched.
3. **Small graphs (`embedsSphereFin_of_le_four`)**: builds an explicit sphere `NodeMap` of `K_4`
   from `Map.sphere`, `rimAddLabeledLeaf`, `addEdge`, and `fanFromCorner`, so every simple graph on
   at most `4` vertices embeds in the sphere.
4. **Gluing along cliques of size `≤ 2`**:
   - `embedsSphereFin_glue_zero`: joins two disjoint sphere `NodeMap`s via `Map.joinBridge`.
   - `embedsSphereFin_glue_one`: joins two sphere `NodeMap`s sharing one vertex via `Map.joinBridge`
     followed by `NodeMap.contract_nonLoop`.
   - `embedsSphereFin_glue_two`: joins two sphere `NodeMap`s sharing an edge `ab` by peeling a
     simple bigon `[a, b]` in each (`NodeMap.addEdge_bigon_and_shrunk`) and pasting them with
     `Map.pasteFace`.
-/

namespace MinorDecomp

/-! ## Core predicate `EmbedsSphereFin` -/

@[expose] public section

/-- A finite simple graph `K : SimpleGraph (Fin N)` embeds in the sphere if there is a valid sphere
`NodeMap` whose labeled nodes include `0, …, N - 1` and which realizes every edge of `K`. -/
def EmbedsSphereFin {N : ℕ} (K : SimpleGraph (Fin N)) : Prop :=
  ∃ M : NodeMap, M.IsValid ∧ M.eulerChar = 2 ∧
    (∀ u : Fin N, M.IsNode u.1) ∧
    (∀ u v : Fin N, K.Adj u v → ∃ z : Fin M.F, M.lab z = some u.1 ∧ M.lab (M.t0 z) = some v.1)

end

/-! ## Shared helper lemmas -/

private theorem wg_eqvGen_cls_eq {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hstep : ∀ a b, r a b → cls a = cls b) {a b : α} (h : Relation.EqvGen r a b) :
    cls a = cls b := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ hr => exact hstep _ _ hr

private theorem wg_eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hstep : ∀ a b, r a b → Relation.EqvGen s (f a) (f b)) {a b : α}
    (h : Relation.EqvGen r a b) : Relation.EqvGen s (f a) (f b) := by
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  | rel _ _ hr => exact hstep _ _ hr

private theorem wg_lab_of_sameVertex {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (hsv : M.SameVertex a b) : M.lab a = M.lab b :=
  wg_eqvGen_cls_eq M.lab (fun u _ huv => by
    rcases huv with rfl | rfl
    · exact (hM.2.1 u).1.symm
    · exact (hM.2.1 u).2.symm) (Map.sameVertex_iff_eqvGen.mp hsv)

private theorem wg_faceStep_iterate_mod {M : Map} (x : Fin M.F) (n : ℕ) :
    M.faceStep^[n] x = M.faceStep^[n % M.faceLength x] x := by
  have hmul : ∀ q, M.faceStep^[M.faceLength x * q] x = x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
      exact M.faceStep_iterate_faceLength x
  conv_lhs => rw [← Nat.div_add_mod n (M.faceLength x), add_comm]
  rw [Function.iterate_add_apply, hmul]

/-! ## 1. Fanning a face from a corner (`NodeMap.fanFromCorner`) -/

public section

/-- Given a valid sphere `NodeMap` `M`, a corner `a` with `M.lab a = some u`, and another face
representative `g` (`¬ M.SameFace a g`, optional via predicate `P`), we can triangulate the face of
`a` from `a` without altering any face distinct from `a`:
- `M'` is valid with `M'.eulerChar = M.eulerChar`;
- every existing node and existing adjacency is preserved;
- every vertex appearing along the face of `a` (with a label `v`) gets an edge to `u` (if `v ≠ u`);
- every face `f` with `¬ M.SameFace a f` survives verbatim via an embedding `ι : Fin M.F → Fin M'.F`
  that preserves `lab`, `faceStep`, `faceLength`, and `¬ M'.SameFace` with `a`. -/
theorem NodeMap.fanFromCorner {M : NodeMap} (hM : M.IsValid) (a : Fin M.F) :
    ∃ (M' : NodeMap) (ι : Fin M.F → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
      (∀ w, M'.IsNode w ↔ M.IsNode w) ∧
      (∀ z : Fin M.F, M'.lab (ι z) = M.lab z) ∧
      (∀ z : Fin M.F, M'.t0 (ι z) = ι (M.t0 z)) ∧
      (∀ f : Fin M.F, ¬ M.SameFace a f →
        (∀ n : ℕ, M'.faceStep^[n] (ι f) = ι (M.faceStep^[n] f)) ∧
        M'.faceLength (ι f) = M.faceLength f) ∧
      (∀ k : ℕ, ∃ z : Fin M'.F,
        (M'.lab z = M.lab a ∧ M'.lab (M'.t0 z) = M.lab (M.faceStep^[k] a)) ∨
        M.lab (M.faceStep^[k] a) = M.lab a) := by
  suffices hrec : ∀ (L : ℕ) (M : NodeMap) (hM : M.IsValid) (a : Fin M.F),
      M.faceLength a = L →
      ∃ (M' : NodeMap) (ι : Fin M.F → Fin M'.F),
        M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
        (∀ w, M'.IsNode w ↔ M.IsNode w) ∧
        (∀ z : Fin M.F, M'.lab (ι z) = M.lab z) ∧
        (∀ z : Fin M.F, M'.t0 (ι z) = ι (M.t0 z)) ∧
        (∀ f : Fin M.F, ¬ M.SameFace a f →
          (∀ n : ℕ, M'.faceStep^[n] (ι f) = ι (M.faceStep^[n] f)) ∧
          M'.faceLength (ι f) = M.faceLength f) ∧
        (∀ k : ℕ, ∃ z : Fin M'.F,
          (M'.lab z = M.lab a ∧ M'.lab (M'.t0 z) = M.lab (M.faceStep^[k] a)) ∨
          M.lab (M.faceStep^[k] a) = M.lab a) by
    exact hrec (M.faceLength a) M hM a rfl
  intro L
  induction L with
  | zero =>
    intro M hM a hL
    exact absurd hL (Nat.ne_of_gt (hM.1.faceLength_pos a))
  | succ L ih =>
    intro M hM a hL
    by_cases hL2 : L + 1 ≤ 2
    · refine ⟨M, id, hM, rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun k => ?_⟩
      rw [wg_faceStep_iterate_mod a k, hL]
      have hmod : k % (L + 1) < L + 1 := Nat.mod_lt k (by omega)
      have h01 : k % (L + 1) = 0 ∨ k % (L + 1) = 1 := by omega
      rcases h01 with h0 | h1
      · exact ⟨a, Or.inr (by simp [h0])⟩
      · refine ⟨a, Or.inl ⟨rfl, ?_⟩⟩
        rw [h1, Function.iterate_one]
        unfold Map.faceStep
        exact (hM.2.1 (M.t0 a)).1.symm
    · have hL3 : 3 ≤ L + 1 := by omega
      let b : Fin M.F := M.faceStep^[2] a
      have hab_orb : M.SameFaceOrbit a b := ⟨2, rfl⟩
      have hab_ne : a ≠ b := by
        intro heq
        have h0 := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
          (by rw [hL]; omega : 0 < M.faceLength a) (by rw [hL]; omega : 2 < M.faceLength a)).mp
          heq
        omega
      let M₁ : NodeMap := M.addEdge a b
      have hM₁ : M₁.IsValid := M.addEdge_isValid hM hab_orb hab_ne
      have hχ₁ : M₁.eulerChar = M.eulerChar := M.addEdge_eulerChar hM hab_orb hab_ne
      obtain ⟨_, _, _, hprefR, hRL, hRL1⟩ :=
        Map.addEdge_faceStep_prefix hM.1 hab_orb hab_ne (k := 2) (by rw [hL]; omega) rfl
      obtain ⟨_, hflR⟩ := Map.faceLength_addEdge hM.1 hab_orb hab_ne (k := 2) (by rw [hL]; omega) rfl
      obtain ⟨_, hsf_b2⟩ := Map.addEdge_not_sameFace_left_right hM.1 hab_orb hab_ne
      have hfl_new2 : M₁.faceLength M.toMap.newFlag2 = L := by
        have := hM₁.1.faceLength_eq_of_sameFace hsf_b2
        rw [this, hflR, hL]; omega
      have hstep_new2 : M₁.faceStep M.toMap.newFlag2 = M.toMap.oldFlag b := by
        have h1 : M₁.faceStep^[M.faceLength a - 2 + 1] (M.toMap.oldFlag b) = M.toMap.oldFlag b := hRL1
        rw [Function.iterate_succ_apply', hRL] at h1
        exact h1
      have hiter_new2 : ∀ j, 1 ≤ j → j ≤ L - 1 →
          M₁.faceStep^[j] M.toMap.newFlag2 = M.toMap.oldFlag (M.faceStep^[j + 1] a) := by
        intro j hj1 hjL
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [Function.iterate_succ_apply, hstep_new2, hprefR j' (by rw [hL]; omega)]
        rw [show 2 + j' = j' + 1 + 1 by omega]
      obtain ⟨M₂, ι₂, hM₂, hχ₂, hnodes₂, hlab₂, ht0₂, huntouch₂, hfan₂⟩ :=
        ih M₁ hM₁ M.toMap.newFlag2 hfl_new2
      refine ⟨M₂, fun z => ι₂ (M.toMap.oldFlag z), hM₂, hχ₂.trans hχ₁,
        fun w => (hnodes₂ w).trans (M.addEdge_isNode_iff a b w),
        fun z => by rw [hlab₂]; simp [M₁, Map.oldFlag, z.2],
        fun z => by
          rw [ht0₂]
          change ι₂ (M.toMap.extT0 (M.toMap.oldFlag z)) = ι₂ (M.toMap.oldFlag (M.t0 z))
          rw [Map.extT0_old],
        fun f hf => ?_, fun k => ?_⟩
      · have hnot_sf_b : ¬ M₁.SameFace M.toMap.newFlag2 (M.toMap.oldFlag f) := by
          classical
          intro hsf
          have hsf_bf : M₁.SameFace (M.toMap.oldFlag b) (M.toMap.oldFlag f) := hsf_b2.trans hsf
          have hb_sf : M.SameFace a b := M.sameFace_faceStep_iterate a 2
          have hsf_af : M.SameFace a f := by
            let cls : Fin M₁.F → Option (Quot M.fStep) := fun q =>
              if h : q.1 < M.F then
                if M.SameFace a ⟨q.1, h⟩ then none else some (Quot.mk M.fStep ⟨q.1, h⟩)
              else none
            have hinv : ∀ u v : Fin M₁.F, M₁.fStep u v → cls u = cls v := by
              intro u v huv
              rcases huv with rfl | rfl
              · rcases M.toMap.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
                · change cls (M.toMap.oldFlag w) = cls (M.toMap.extT0 (M.toMap.oldFlag w))
                  rw [Map.extT0_old]
                  simp only [cls, Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
                  by_cases hw : M.SameFace a w
                  · have hw0 : M.SameFace a (M.t0 w) := hw.trans (M.sameFace_t0 w)
                    simp [hw, hw0]
                  · have hw0 : ¬ M.SameFace a (M.t0 w) := fun h => hw (h.trans (M.sameFace_t0 w).symm)
                    simp only [hw, hw0, ↓reduceIte]
                    exact congrArg some (M.sameFace_t0 w)
                · change cls M.toMap.newFlag0 = cls (M.toMap.extT0 M.toMap.newFlag0)
                  rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
                · change cls M.toMap.newFlag1 = cls (M.toMap.extT0 M.toMap.newFlag1)
                  rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
                · change cls M.toMap.newFlag2 = cls (M.toMap.extT0 M.toMap.newFlag2)
                  rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
                · change cls M.toMap.newFlag3 = cls (M.toMap.extT0 M.toMap.newFlag3)
                  rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
              · rcases M.toMap.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
                · by_cases hw : M.SameFace a w
                  · have ht1_none : cls (M₁.t1 (M.toMap.oldFlag w)) = none := by
                      by_cases h1 : w = a
                      · subst h1
                        have ht : M₁.t1 (M.toMap.oldFlag w) = M.toMap.newFlag0 := by
                          simp [M₁, Map.addEdge, Map.oldFlag, w.2, Map.newFlag0]
                        rw [ht]; simp [cls, Map.newFlag0]
                      · by_cases h2 : w = M.t1 a
                        · subst h2
                          have ht : M₁.t1 (M.toMap.oldFlag (M.t1 a)) = M.toMap.newFlag2 := by
                            simp [M₁, Map.addEdge, Map.oldFlag, (M.t1 a).2, hM.1.t1_ne a, Map.newFlag2]
                          rw [ht]; simp [cls, Map.newFlag2]
                        · by_cases h3 : w = b
                          · subst h3
                            have hb1 : b ≠ a := hab_ne.symm
                            have hb2 : b ≠ M.t1 a := fun h => hM.1.not_sameFaceOrbit_t1 a (h ▸ hab_orb)
                            have ht : M₁.t1 (M.toMap.oldFlag b) = M.toMap.newFlag3 := by
                              simp [M₁, Map.addEdge, Map.oldFlag, b.2, hb1, hb2, Map.newFlag3]
                            rw [ht]; simp [cls, Map.newFlag3]
                          · by_cases h4 : w = M.t1 b
                            · subst h4
                              have hne1 : M.t1 b ≠ a := fun h => by
                                have hb : b = M.t1 a := by rw [← h, hM.1.t1_t1]
                                exact hM.1.not_sameFaceOrbit_t1 a (hb ▸ hab_orb)
                              have hne2 : M.t1 b ≠ M.t1 a := fun h => hab_ne (hM.1.t1_injective h.symm)
                              have hne3 : M.t1 b ≠ b := hM.1.t1_ne b
                              have ht : M₁.t1 (M.toMap.oldFlag (M.t1 b)) = M.toMap.newFlag1 := by
                                simp [M₁, Map.addEdge, Map.oldFlag, (M.t1 b).2, hne1, hne2, hne3, Map.newFlag1]
                              rw [ht]; simp [cls, Map.newFlag1]
                            · have ht1_eq : M₁.t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w) := by
                                simp [M₁, Map.addEdge, Map.oldFlag, w.2, h1, h2, h3, h4]
                              rw [ht1_eq]
                              have hw1 : M.SameFace a (M.t1 w) := hw.trans (M.sameFace_t1 w)
                              simp [cls, Map.oldFlag, (M.t1 w).2, hw1]
                    rw [ht1_none]; simp [cls, Map.oldFlag, w.2, hw]
                  · have h1 : w ≠ a := fun h => hw (h ▸ M.sameFace_refl a)
                    have h2 : w ≠ M.t1 a := fun h => hw (h ▸ M.sameFace_t1 a)
                    have h3 : w ≠ b := fun h => hw (h ▸ hb_sf)
                    have h4 : w ≠ M.t1 b := fun h => hw (h ▸ hb_sf.trans (M.sameFace_t1 b))
                    have ht1_eq : M₁.t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w) := by
                      simp [M₁, Map.addEdge, Map.oldFlag, w.2, h1, h2, h3, h4]
                    rw [ht1_eq]
                    have hw1 : ¬ M.SameFace a (M.t1 w) := fun h => hw (h.trans (M.sameFace_t1 w).symm)
                    simp only [cls, Map.oldFlag, w.2, (M.t1 w).2, ↓reduceDIte, hw, hw1, ↓reduceIte]
                    exact congrArg some (M.sameFace_t1 w)
                · rw [show M₁.t1 M.toMap.newFlag0 = M.toMap.oldFlag a from Map.addEdge_t1_new0 M.toMap a b]
                  simp [cls, Map.newFlag0, Map.oldFlag, a.2, M.sameFace_refl a]
                · rw [show M₁.t1 M.toMap.newFlag1 = M.toMap.oldFlag (M.t1 b) from Map.addEdge_t1_new1 M.toMap a b]
                  have hbt1 : M.SameFace a (M.t1 b) := hb_sf.trans (M.sameFace_t1 b)
                  simp [cls, Map.newFlag1, Map.oldFlag, (M.t1 b).2, hbt1]
                · rw [show M₁.t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 a) from Map.addEdge_t1_new2 M.toMap a b]
                  simp [cls, Map.newFlag2, Map.oldFlag, (M.t1 a).2, M.sameFace_t1 a]
                · rw [show M₁.t1 M.toMap.newFlag3 = M.toMap.oldFlag b from Map.addEdge_t1_new3 M.toMap a b]
                  simp [cls, Map.newFlag3, Map.oldFlag, b.2, hb_sf]
            have hcls := wg_eqvGen_cls_eq cls hinv (Map.sameFace_iff_eqvGen.mp hsf_bf)
            simp only [cls, Map.oldFlag, b.2, f.2, ↓reduceDIte, hb_sf, hf, ↓reduceIte] at hcls
            cases hcls
          exact hf hsf_af
        obtain ⟨hiter₂, hfl₂⟩ := huntouch₂ (M.toMap.oldFlag f) hnot_sf_b
        have hiter₁ : ∀ n : ℕ, M₁.faceStep^[n] (M.toMap.oldFlag f) = M.toMap.oldFlag (M.faceStep^[n] f) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn]
            exact Map.addEdge_faceStep_untouched hM.1 hab_orb
              (fun h => hf (h.trans (M.sameFace_faceStep_iterate f n).symm))
        refine ⟨fun n => by rw [hiter₂ n, hiter₁ n], ?_⟩
        rw [hfl₂, Map.addEdge_faceLength_untouched hM.1 hab_orb hf]
      · rw [wg_faceStep_iterate_mod a k, hL]
        have hmod : k % (L + 1) < L + 1 := Nat.mod_lt k (by omega)
        by_cases hk0 : k % (L + 1) = 0
        · exact ⟨ι₂ (M.toMap.oldFlag a), Or.inr (by simp [hk0])⟩
        · by_cases hk1 : k % (L + 1) = 1
          · refine ⟨ι₂ (M.toMap.oldFlag a), Or.inl ⟨?_, ?_⟩⟩
            · rw [hlab₂]; simp [M₁, Map.oldFlag, a.2]
            · rw [ht0₂, hlab₂]
              change M₁.lab (M.toMap.extT0 (M.toMap.oldFlag a)) = _
              rw [Map.extT0_old]
              simp only [M₁, Map.oldFlag, (M.t0 a).2, ↓reduceDIte]
              rw [hk1, Function.iterate_one]; unfold Map.faceStep
              exact (hM.2.1 (M.t0 a)).1.symm
          · have hge2 : 2 ≤ k % (L + 1) := by omega
            let j := k % (L + 1) - 1
            have hj1 : 1 ≤ j := by omega
            have hjL : j ≤ L - 1 := by omega
            obtain ⟨z, hz⟩ := hfan₂ j
            have hlab_n2 : M₁.lab M.toMap.newFlag2 = M.lab a := by simp [M₁, Map.newFlag2]
            have hlab_step : M₁.lab (M₁.faceStep^[j] M.toMap.newFlag2) = M.lab (M.faceStep^[k % (L + 1)] a) := by
              rw [hiter_new2 j hj1 hjL, show j + 1 = k % (L + 1) by omega]
              simp [M₁, Map.oldFlag, (M.faceStep^[k % (L + 1)] a).2]
            rw [hlab_n2, hlab_step] at hz
            exact ⟨z, hz⟩

end

/-! ## 1b. Labeled leaf attachment (`NodeMap.wagnerAddLeaf`) -/

@[expose] public section

/-- Add a fresh leaf at corner `x` and label the new leaf vertex with `u`. -/
abbrev NodeMap.wagnerAddLeaf (M : NodeMap) (x : Fin M.F) (u : ℕ) : NodeMap where
  toMap := M.toMap.addLeaf x
  lab z := if h : z.1 < M.F then M.lab ⟨z.1, h⟩
           else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
           else some u

end

public section

theorem NodeMap.wagnerAddLeaf_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) {u : ℕ}
    (hu : ¬ M.IsNode u) : (M.wagnerAddLeaf x u).IsValid := by
  have hbase := M.addLeaf_isValid hM x
  refine ⟨hbase.1, ?_, ?_⟩
  · intro z
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · constructor
      · by_cases hwx : w = x
        · subst hwx
          have ht1 : (M.toMap.addLeaf w).t1 (M.toMap.oldFlag w) = M.toMap.newFlag0 := by
            simp [Map.addLeaf, Map.oldFlag, w.2, Map.newFlag0]
          rw [ht1]; simp [Map.newFlag0, Map.oldFlag, w.2]
        · by_cases hwx1 : w = M.t1 x
          · subst hwx1
            have ht1 : (M.toMap.addLeaf x).t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag2 := by
              have hne : M.t1 x ≠ x := hM.1.t1_ne x
              simp [Map.addLeaf, Map.oldFlag, (M.t1 x).2, hne, Map.newFlag2]
            rw [ht1]; simp [Map.newFlag2, Map.oldFlag, (M.t1 x).2, (hM.2.1 x).1]
          · have ht1 : (M.toMap.addLeaf x).t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w) := by
              simp [Map.addLeaf, Map.oldFlag, w.2, hwx, hwx1]
            rw [ht1]; simp [Map.oldFlag, w.2, (M.t1 w).2, (hM.2.1 w).1]
      · have ht2 : (M.toMap.addLeaf x).t2 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t2 w) :=
          M.toMap.extT2_old w
        rw [ht2]; simp [Map.oldFlag, w.2, (M.t2 w).2, (hM.2.1 w).2]
    · constructor
      · have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag0 = M.toMap.oldFlag x := by
          simp [Map.addLeaf, Map.newFlag0, Map.oldFlag]
        rw [ht1]; simp [Map.newFlag0, Map.oldFlag, x.2]
      · rw [show (M.toMap.addLeaf x).t2 M.toMap.newFlag0 = M.toMap.newFlag2 from M.toMap.extT2_new0]
        simp [Map.newFlag0, Map.newFlag2]
    · constructor
      · have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag1 = M.toMap.newFlag3 := by
          simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        rw [ht1]; simp [Map.newFlag1, Map.newFlag3]
      · rw [show (M.toMap.addLeaf x).t2 M.toMap.newFlag1 = M.toMap.newFlag3 from M.toMap.extT2_new1]
        simp [Map.newFlag1, Map.newFlag3]
    · constructor
      · have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) := by
          simp [Map.addLeaf, Map.newFlag2, Map.oldFlag]
        rw [ht1]; simp [Map.newFlag2, Map.oldFlag, (M.t1 x).2, (hM.2.1 x).1]
      · rw [show (M.toMap.addLeaf x).t2 M.toMap.newFlag2 = M.toMap.newFlag0 from M.toMap.extT2_new2]
        simp [Map.newFlag0, Map.newFlag2]
    · constructor
      · have ht1 : (M.toMap.addLeaf x).t1 M.toMap.newFlag3 = M.toMap.newFlag1 := by
          simp [Map.addLeaf, Map.newFlag1, Map.newFlag3]
        rw [ht1]; simp [Map.newFlag1, Map.newFlag3]
      · rw [show (M.toMap.addLeaf x).t2 M.toMap.newFlag3 = M.toMap.newFlag1 from M.toMap.extT2_new3]
        simp [Map.newFlag1, Map.newFlag3]
  · intro a b v ha hb
    have hlab_old_ne : ∀ w : Fin M.F, M.lab w ≠ some u := fun w hw => hu ⟨w, hw⟩
    by_cases hvu : v = u
    · subst hvu
      have ha13 : a = M.toMap.newFlag1 ∨ a = M.toMap.newFlag3 := by
        rcases M.toMap.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · simp [Map.oldFlag, w.2] at ha; exact absurd ha (hlab_old_ne w)
        · simp [Map.newFlag0] at ha; exact absurd ha (hlab_old_ne x)
        · exact Or.inl rfl
        · simp [Map.newFlag2] at ha; exact absurd ha (hlab_old_ne x)
        · exact Or.inr rfl
      have hb13 : b = M.toMap.newFlag1 ∨ b = M.toMap.newFlag3 := by
        rcases M.toMap.cases_add4 b with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · simp [Map.oldFlag, w.2] at hb; exact absurd hb (hlab_old_ne w)
        · simp [Map.newFlag0] at hb; exact absurd hb (hlab_old_ne x)
        · exact Or.inl rfl
        · simp [Map.newFlag2] at hb; exact absurd hb (hlab_old_ne x)
        · exact Or.inr rfl
      have h13 : (M.toMap.addLeaf x).SameVertex M.toMap.newFlag1 M.toMap.newFlag3 := by
        have ht2 : (M.toMap.addLeaf x).t2 M.toMap.newFlag1 = M.toMap.newFlag3 := M.toMap.extT2_new1
        rw [← ht2]; exact Map.sameVertex_t2 _ _
      rcases ha13 with rfl | rfl <;> rcases hb13 with rfl | rfl
      · exact Map.sameVertex_refl _ _
      · exact h13
      · exact h13.symm
      · exact Map.sameVertex_refl _ _
    · have hbase_a : (M.addLeaf x).lab a = some v := by
        rcases M.toMap.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · simpa [Map.oldFlag, w.2] using ha
        · simpa [Map.newFlag0] using ha
        · simp [Map.newFlag1] at ha; exact absurd ha.symm hvu
        · simpa [Map.newFlag2] using ha
        · simp [Map.newFlag3] at ha; exact absurd ha.symm hvu
      have hbase_b : (M.addLeaf x).lab b = some v := by
        rcases M.toMap.cases_add4 b with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · simpa [Map.oldFlag, w.2] using hb
        · simpa [Map.newFlag0] using hb
        · simp [Map.newFlag1] at hb; exact absurd hb.symm hvu
        · simpa [Map.newFlag2] using hb
        · simp [Map.newFlag3] at hb; exact absurd hb.symm hvu
      exact hbase.2.2 a b v hbase_a hbase_b

theorem NodeMap.wagnerAddLeaf_eulerChar {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) (u : ℕ) :
    (M.wagnerAddLeaf x u).eulerChar = M.eulerChar :=
  Map.eulerChar_addLeaf hM.1 x

theorem NodeMap.wagnerAddLeaf_isNode_iff (M : NodeMap) (x : Fin M.F) (u v : ℕ) :
    (M.wagnerAddLeaf x u).IsNode v ↔ M.IsNode v ∨ v = u := by
  constructor
  · rintro ⟨z, hz⟩
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · simp [Map.oldFlag, w.2] at hz; exact Or.inl ⟨w, hz⟩
    · simp [Map.newFlag0] at hz; exact Or.inl ⟨x, hz⟩
    · simp [Map.newFlag1] at hz; exact Or.inr hz.symm
    · simp [Map.newFlag2] at hz; exact Or.inl ⟨x, hz⟩
    · simp [Map.newFlag3] at hz; exact Or.inr hz.symm
  · rintro (⟨w, hw⟩ | hvu)
    · exact ⟨M.toMap.oldFlag w, by simp [Map.oldFlag, w.2, hw]⟩
    · subst hvu; exact ⟨M.toMap.newFlag1, by simp [Map.newFlag1]⟩

end

/-! ## 2. Base case: `K_4` embeds in the sphere (`N ≤ 4`) -/

private theorem exists_k4_sphereNodeMap :
    ∃ M : NodeMap, M.IsValid ∧ M.eulerChar = 2 ∧
      (∀ u < 4, M.IsNode u) ∧
      (∀ u < 4, ∀ v < 4, u ≠ v →
        ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) := by
  -- Start from `Map.sphere` with nodes `0` and `1` and edge `0-1`.
  let M₀ : NodeMap := ⟨Map.sphere, fun z => some (z.1 % 2)⟩
  have hM₀ : M₀.IsValid := by
    refine ⟨Map.sphere_isClosed, fun z => by fin_cases z <;> decide, fun a b v ha hb => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [M₀] at ha hb
    all_goals try exact Map.sameVertex_refl _ _
    all_goals try (subst hb; cases ha)
    · exact Quot.sound (r := Map.sphere.vStep) (Or.inl rfl)
    · exact Quot.sound (r := Map.sphere.vStep) (Or.inl rfl)
    · exact (Map.sameVertex_t1 Map.sphere ⟨0, by decide⟩).symm
    · exact (Map.sameVertex_t1 Map.sphere ⟨1, by decide⟩).symm
  have hχ₀ : M₀.eulerChar = 2 := Map.eulerChar_sphere
  -- Attach leaf `2` at flag `0` (vertex `0`), creating edge `0-2`.
  have hnot2 : ¬ M₀.IsNode 2 := by
    rintro ⟨z, hz⟩; fin_cases z <;> simp [M₀] at hz
  let x₀ : Fin M₀.F := ⟨0, by decide⟩
  let M₁ := M₀.wagnerAddLeaf x₀ 2
  have hM₁ : M₁.IsValid := M₀.wagnerAddLeaf_isValid hM₀ x₀ hnot2
  have hχ₁ : M₁.eulerChar = 2 := (M₀.wagnerAddLeaf_eulerChar hM₀ x₀ 2).trans hχ₀
  -- In `M₁`, `faceStep (newFlag1) = oldFlag 0`, `faceStep^[2] (newFlag1) = oldFlag 3` (vertex `1`).
  have hstep1 : M₁.faceStep M₀.toMap.newFlag1 = M₀.toMap.oldFlag ⟨0, by decide⟩ := by
    change M₁.t1 (M₀.toMap.extT0 M₀.toMap.newFlag1) = _
    rw [Map.extT0_new1]; decide
  have hstep2 : M₁.faceStep (M₀.toMap.oldFlag ⟨0, by decide⟩) = M₀.toMap.oldFlag ⟨3, by decide⟩ := by
    change M₁.t1 (M₀.toMap.extT0 (M₀.toMap.oldFlag ⟨0, by decide⟩)) = _
    rw [Map.extT0_old]; decide
  have horb12 : M₁.SameFaceOrbit M₀.toMap.newFlag1 (M₀.toMap.oldFlag ⟨3, by decide⟩) :=
    ⟨2, by rw [Function.iterate_succ_apply, Function.iterate_one, hstep1, hstep2]⟩
  have hne12 : M₀.toMap.newFlag1 ≠ M₀.toMap.oldFlag ⟨3, by decide⟩ := by decide
  -- Add edge `2-1` across the face, creating a triangular face `newFlag1 → oldFlag 0 → newFlag1' → newFlag1`.
  let M₂ := M₁.addEdge M₀.toMap.newFlag1 (M₀.toMap.oldFlag ⟨3, by decide⟩)
  have hM₂ : M₂.IsValid := M₁.addEdge_isValid hM₁ horb12 hne12
  have hχ₂ : M₂.eulerChar = 2 := (M₁.addEdge_eulerChar hM₁ horb12 hne12).trans hχ₁
  -- Attach leaf `3` at `oldFlag newFlag1` (vertex `2`, on the triangular face `{2, 0, 1}`).
  have hnot3 : ¬ M₂.IsNode 3 := by
    rw [NodeMap.addEdge_isNode_iff, NodeMap.wagnerAddLeaf_isNode_iff]
    rintro (⟨z, hz⟩ | h)
    · fin_cases z <;> simp [M₀] at hz
    · omega
  let c₂ : Fin M₂.F := M₁.toMap.oldFlag M₀.toMap.newFlag1
  let M₃ := M₂.wagnerAddLeaf c₂ 3
  have hM₃ : M₃.IsValid := M₂.wagnerAddLeaf_isValid hM₂ c₂ hnot3
  have hχ₃ : M₃.eulerChar = 2 := (M₂.wagnerAddLeaf_eulerChar hM₂ c₂ 3).trans hχ₂
  -- Fan from `newFlag1` (vertex `3`) across its face, which contains vertices `2`, `0`, and `1`!
  obtain ⟨M₄, ι, hM₄, hχ₄, hnodes₄, hlab₄, ht0₄, _, hfan₄⟩ := M₃.fanFromCorner hM₃ M₂.toMap.newFlag1
  -- Compute concrete face steps in `M₃` starting at `M₂.toMap.newFlag1` (label `3`).
  have hl3_0 : M₃.lab M₂.toMap.newFlag1 = some 3 := by simp [M₃, Map.newFlag1]
  have hf3_1 : M₃.faceStep M₂.toMap.newFlag1 = M₂.toMap.oldFlag c₂ := by decide
  have hf3_2 : M₃.faceStep^[2] M₂.toMap.newFlag1 = M₂.toMap.oldFlag (M₁.toMap.oldFlag (M₀.toMap.oldFlag ⟨0, by decide⟩)) := by decide
  have hf3_3 : M₃.faceStep^[3] M₂.toMap.newFlag1 = M₂.toMap.oldFlag M₁.toMap.newFlag1 := by decide
  have hl3_2 : M₃.lab (M₃.faceStep^[1] M₂.toMap.newFlag1) = some 2 := by
    rw [Function.iterate_one, hf3_1]; decide
  have hl3_v0 : M₃.lab (M₃.faceStep^[2] M₂.toMap.newFlag1) = some 0 := by
    rw [hf3_2]; decide
  have hl3_v1 : M₃.lab (M₃.faceStep^[3] M₂.toMap.newFlag1) = some 1 := by
    rw [hf3_3]; decide
  -- Helper: existing edges in `M₃` lift to `M₄` via `ι`.
  have hlift : ∀ z : Fin M₃.F, ∀ u v : ℕ, M₃.lab z = some u → M₃.lab (M₃.t0 z) = some v →
      ∃ z' : Fin M₄.F, M₄.lab z' = some u ∧ M₄.lab (M₄.t0 z') = some v := fun z u v h1 h2 =>
    ⟨ι z, (hlab₄ z).trans h1, by rw [ht0₄, hlab₄, h2]⟩
  -- Witness the 6 unordered edges of `K_4` (both directions via `t0`).
  have hedge : ∀ u v : ℕ, (∃ z : Fin M₄.F, M₄.lab z = some u ∧ M₄.lab (M₄.t0 z) = some v) →
      ∃ z : Fin M₄.F, M₄.lab z = some v ∧ M₄.lab (M₄.t0 z) = some u := by
    rintro u v ⟨z, h1, h2⟩
    exact ⟨M₄.t0 z, h2, by rw [hM₄.1.t0_t0]; exact h1⟩
  have he01 : ∃ z : Fin M₄.F, M₄.lab z = some 0 ∧ M₄.lab (M₄.t0 z) = some 1 :=
    hlift (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M₀.toMap.oldFlag ⟨0, by decide⟩))) 0 1 (by decide) (by decide)
  have he02 : ∃ z : Fin M₄.F, M₄.lab z = some 0 ∧ M₄.lab (M₄.t0 z) = some 2 :=
    hlift (M₂.toMap.oldFlag (M₁.toMap.oldFlag M₀.toMap.newFlag0)) 0 2 (by decide) (by decide)
  have he21 : ∃ z : Fin M₄.F, M₄.lab z = some 2 ∧ M₄.lab (M₄.t0 z) = some 1 :=
    hlift (M₂.toMap.oldFlag M₁.toMap.newFlag0) 2 1 (by decide) (by decide)
  have he32 : ∃ z : Fin M₄.F, M₄.lab z = some 3 ∧ M₄.lab (M₄.t0 z) = some 2 := by
    obtain ⟨z, h | h⟩ := hfan₄ 1
    · rw [hl3_0, hl3_2] at h; exact ⟨z, h⟩
    · rw [hl3_0, hl3_2] at h; cases h
  have he30 : ∃ z : Fin M₄.F, M₄.lab z = some 3 ∧ M₄.lab (M₄.t0 z) = some 0 := by
    obtain ⟨z, h | h⟩ := hfan₄ 2
    · rw [hl3_0, hl3_v0] at h; exact ⟨z, h⟩
    · rw [hl3_0, hl3_v0] at h; cases h
  have he31 : ∃ z : Fin M₄.F, M₄.lab z = some 3 ∧ M₄.lab (M₄.t0 z) = some 1 := by
    obtain ⟨z, h | h⟩ := hfan₄ 3
    · rw [hl3_0, hl3_v1] at h; exact ⟨z, h⟩
    · rw [hl3_0, hl3_v1] at h; cases h
  refine ⟨M₄, hM₄, hχ₄.trans hχ₃, ?_, ?_⟩
  · intro u hu
    match u with
    | 0 => obtain ⟨z, hz, _⟩ := he01; exact ⟨z, hz⟩
    | 1 => obtain ⟨z, _, hz⟩ := he01; exact ⟨M₄.t0 z, hz⟩
    | 2 => obtain ⟨z, _, hz⟩ := he02; exact ⟨M₄.t0 z, hz⟩
    | 3 => obtain ⟨z, hz, _⟩ := he30; exact ⟨z, hz⟩
    | n + 4 => omega
  · intro u hu v hv huv
    match u, v with
    | 0, 1 => exact he01
    | 1, 0 => exact hedge _ _ he01
    | 0, 2 => exact he02
    | 2, 0 => exact hedge _ _ he02
    | 0, 3 => exact hedge _ _ he30
    | 3, 0 => exact he30
    | 1, 2 => exact hedge _ _ he21
    | 2, 1 => exact he21
    | 1, 3 => exact hedge _ _ he31
    | 3, 1 => exact he31
    | 2, 3 => exact hedge _ _ he32
    | 3, 2 => exact he32
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl huv
    | _ + 4, _ | _, _ + 4 => omega

public section

/-- Every finite simple graph on at most `4` vertices embeds in the sphere. -/
theorem embedsSphereFin_of_le_four {N : ℕ} (hN : N ≤ 4) (K : SimpleGraph (Fin N)) :
    EmbedsSphereFin K := by
  obtain ⟨M, hM, hχ, hnodes, hadj⟩ := exists_k4_sphereNodeMap
  exact ⟨M, hM, hχ, fun u => hnodes u.1 (by omega), fun u v huv =>
    hadj u.1 (by omega) v.1 (by omega) (Fin.val_ne_of_ne huv.ne)⟩

end

/-! ## 3. Gluing two sphere `NodeMap`s along `|S| = 0` or `|S| = 1` (`joinBridge`) -/

private abbrev jbL' (M₁ M₂ : Map) (u : Fin M₁.F) : Fin (M₁.F + M₂.F + 4) := ⟨u.1, by omega⟩
private abbrev jbR' (M₁ M₂ : Map) (v : Fin M₂.F) : Fin (M₁.F + M₂.F + 4) := ⟨M₁.F + v.1, by omega⟩
private abbrev jbN0 (M₁ M₂ : Map) : Fin (M₁.F + M₂.F + 4) := ⟨M₁.F + M₂.F, by omega⟩
private abbrev jbN1 (M₁ M₂ : Map) : Fin (M₁.F + M₂.F + 4) := ⟨M₁.F + M₂.F + 1, by omega⟩
private abbrev jbN2 (M₁ M₂ : Map) : Fin (M₁.F + M₂.F + 4) := ⟨M₁.F + M₂.F + 2, by omega⟩
private abbrev jbN3 (M₁ M₂ : Map) : Fin (M₁.F + M₂.F + 4) := ⟨M₁.F + M₂.F + 3, by omega⟩

private theorem nodeMap_joinBridge {M₁ M₂ : NodeMap} (hM₁ : M₁.IsValid) (hM₂ : M₂.IsValid)
    (hdisj : ∀ v, M₁.IsNode v → ¬ M₂.IsNode v)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) :
    ∃ (M : NodeMap),
      M.IsValid ∧ M.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
      (∀ v, M.IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v) ∧
      (∀ u v, (∃ z : Fin M₁.F, M₁.lab z = some u ∧ M₁.lab (M₁.t0 z) = some v) →
        ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) ∧
      (∀ u v, (∃ z : Fin M₂.F, M₂.lab z = some u ∧ M₂.lab (M₂.t0 z) = some v) →
        ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) ∧
      (∃ z : Fin M.F, M.lab z = M₁.lab x₁ ∧ M.lab (M.t0 z) = M₂.lab x₂) := by
  let A := M₁.toMap
  let B := M₂.toMap
  let P := A.joinBridge B x₁ x₂
  have hP : P.IsClosed := Map.joinBridge_isClosed hM₁.1 hM₂.1
  let labFn (z : Fin P.F) : Option ℕ :=
    if h1 : z.1 < A.F then M₁.lab ⟨z.1, h1⟩
    else if h2 : z.1 < A.F + B.F then M₂.lab ⟨z.1 - A.F, by dsimp only [B] at h2; omega⟩
    else if z.1 = A.F + B.F ∨ z.1 = A.F + B.F + 2 then M₁.lab x₁
    else M₂.lab x₂
  let M : NodeMap := ⟨P, labFn⟩
  have hL_lab : ∀ u : Fin A.F, M.lab (jbL' A B u) = M₁.lab u := fun u => by
    simp [M, labFn, jbL', u.2]
  have hR_lab : ∀ v : Fin B.F, M.lab (jbR' A B v) = M₂.lab v := fun v => by
    have h1 : ¬ A.F + v.1 < A.F := by omega
    have h2 : A.F + v.1 < A.F + B.F := by omega
    simp only [M, labFn, jbR', h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have hN0_lab : M.lab (jbN0 A B) = M₁.lab x₁ := by
    simp [M, labFn, jbN0]
  have hN1_lab : M.lab (jbN1 A B) = M₂.lab x₂ := by
    have h1 : ¬ A.F + B.F + 1 < A.F := by omega
    have h2 : ¬ A.F + B.F + 1 < A.F + B.F := by omega
    simp [M, labFn, jbN1, h1, h2]
  have hN2_lab : M.lab (jbN2 A B) = M₁.lab x₁ := by
    have h1 : ¬ A.F + B.F + 2 < A.F := by omega
    have h2 : ¬ A.F + B.F + 2 < A.F + B.F := by omega
    simp [M, labFn, jbN2, h1, h2]
  have hN3_lab : M.lab (jbN3 A B) = M₂.lab x₂ := by
    have h1 : ¬ A.F + B.F + 3 < A.F := by omega
    have h2 : ¬ A.F + B.F + 3 < A.F + B.F := by omega
    simp [M, labFn, jbN3, h1, h2]
  have ht0_L : ∀ u : Fin A.F, P.t0 (jbL' A B u) = jbL' A B (A.t0 u) := fun u => by
    simp [P, Map.joinBridge, jbL', u.2]
  have ht0_R : ∀ v : Fin B.F, P.t0 (jbR' A B v) = jbR' A B (B.t0 v) := fun v => by
    have h1 : ¬ A.F + v.1 < A.F := by omega
    have h2 : A.F + v.1 < A.F + B.F := by omega
    apply Fin.ext; simp only [P, Map.joinBridge, h1, h2, ↓reduceDIte]
    have hEq : (⟨A.F + v.1 - A.F, by omega⟩ : Fin B.F) = v := Fin.ext (by dsimp; omega)
    rw [hEq]
  have ht0_N0 : P.t0 (jbN0 A B) = jbN1 A B := by
    apply Fin.ext; simp [P, Map.joinBridge]
  have ht2_L : ∀ u : Fin A.F, P.t2 (jbL' A B u) = jbL' A B (A.t2 u) := fun u => by
    simp [P, Map.joinBridge, jbL', u.2]
  have ht2_R : ∀ v : Fin B.F, P.t2 (jbR' A B v) = jbR' A B (B.t2 v) := fun v => by
    have h1 : ¬ A.F + v.1 < A.F := by omega
    have h2 : A.F + v.1 < A.F + B.F := by omega
    apply Fin.ext; simp only [P, Map.joinBridge, h1, h2, ↓reduceDIte]
    have hEq : (⟨A.F + v.1 - A.F, by omega⟩ : Fin B.F) = v := Fin.ext (by dsimp; omega)
    rw [hEq]
  have ht1_N0 : P.t1 (jbN0 A B) = jbL' A B x₁ := by
    apply Fin.ext; simp [P, Map.joinBridge]
  have ht1_N1 : P.t1 (jbN1 A B) = jbR' A B (B.t1 x₂) := by
    have h1 : ¬ A.F + B.F + 1 < A.F := by omega
    have h2 : ¬ A.F + B.F + 1 < A.F + B.F := by omega
    apply Fin.ext; simp [P, Map.joinBridge, h1, h2]
  have ht1_N2 : P.t1 (jbN2 A B) = jbL' A B (A.t1 x₁) := by
    have h1 : ¬ A.F + B.F + 2 < A.F := by omega
    have h2 : ¬ A.F + B.F + 2 < A.F + B.F := by omega
    apply Fin.ext; simp [P, Map.joinBridge, h1, h2]
  have ht1_N3 : P.t1 (jbN3 A B) = jbR' A B x₂ := by
    have h1 : ¬ A.F + B.F + 3 < A.F := by omega
    have h2 : ¬ A.F + B.F + 3 < A.F + B.F := by omega
    apply Fin.ext; simp [P, Map.joinBridge, h1, h2]
  have ht2_N0 : P.t2 (jbN0 A B) = jbN2 A B := by
    apply Fin.ext; simp [P, Map.joinBridge]
  have ht2_N1 : P.t2 (jbN1 A B) = jbN3 A B := by
    have h1 : ¬ A.F + B.F + 1 < A.F := by omega
    have h2 : ¬ A.F + B.F + 1 < A.F + B.F := by omega
    apply Fin.ext; simp [P, Map.joinBridge, h1, h2]
  have ht2_N2 : P.t2 (jbN2 A B) = jbN0 A B := by
    have h1 : ¬ A.F + B.F + 2 < A.F := by omega
    have h2 : ¬ A.F + B.F + 2 < A.F + B.F := by omega
    apply Fin.ext; simp [P, Map.joinBridge, h1, h2]
  have ht2_N3 : P.t2 (jbN3 A B) = jbN1 A B := by
    have h1 : ¬ A.F + B.F + 3 < A.F := by omega
    have h2 : ¬ A.F + B.F + 3 < A.F + B.F := by omega
    apply Fin.ext; simp [P, Map.joinBridge, h1, h2]
  have hcases : ∀ z : Fin P.F, (∃ u : Fin A.F, z = jbL' A B u) ∨
      (∃ v : Fin B.F, z = jbR' A B v) ∨
      z = jbN0 A B ∨ z = jbN1 A B ∨ z = jbN2 A B ∨ z = jbN3 A B := fun z => by
    have hz : z.1 < A.F + B.F + 4 := z.2
    by_cases h1 : z.1 < A.F
    · exact Or.inl ⟨⟨z.1, h1⟩, Fin.ext rfl⟩
    · by_cases h2 : z.1 < A.F + B.F
      · exact Or.inr (Or.inl ⟨⟨z.1 - A.F, by omega⟩, Fin.ext (by dsimp [jbR']; omega)⟩)
      · by_cases h3 : z.1 = A.F + B.F
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [jbN0]; omega))))
        · by_cases h4 : z.1 = A.F + B.F + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [jbN1]; omega)))))
          · by_cases h5 : z.1 = A.F + B.F + 2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp [jbN2]; omega))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp [jbN3]; omega))))))
  -- Lift `SameVertex` from `M₁` and `M₂` into `P`.
  have hL_vstep : ∀ u : Fin A.F, P.SameVertex (jbL' A B u) (jbL' A B (A.t1 u)) := fun u => by
    by_cases h1 : u = x₁
    · subst h1
      have ha : P.t1 (jbL' A B u) = jbN0 A B := by
        apply Fin.ext; simp [P, Map.joinBridge, u.2]
      exact (ha ▸ P.sameVertex_t1 (jbL' A B u)).trans
        ((ht2_N0 ▸ P.sameVertex_t2 (jbN0 A B)).trans (ht1_N2 ▸ P.sameVertex_t1 (jbN2 A B)))
    · by_cases h2 : u = A.t1 x₁
      · subst h2
        have hne : A.t1 x₁ ≠ x₁ := hM₁.1.t1_ne x₁
        have ha : P.t1 (jbL' A B (A.t1 x₁)) = jbN2 A B := by
          apply Fin.ext; simp [P, Map.joinBridge, (A.t1 x₁).2, hne]
        rw [hM₁.1.t1_t1]
        exact (ha ▸ P.sameVertex_t1 _).trans
          ((ht2_N2 ▸ P.sameVertex_t2 (jbN2 A B)).trans (ht1_N0 ▸ P.sameVertex_t1 (jbN0 A B)))
      · have ha : P.t1 (jbL' A B u) = jbL' A B (A.t1 u) := by
          apply Fin.ext; simp [P, Map.joinBridge, u.2, h1, h2]
        exact ha ▸ P.sameVertex_t1 (jbL' A B u)
  have hR_vstep : ∀ v : Fin B.F, P.SameVertex (jbR' A B v) (jbR' A B (B.t1 v)) := fun v => by
    have hv1 : ¬ A.F + v.1 < A.F := by omega
    have hv2 : A.F + v.1 < A.F + B.F := by omega
    have hsub : (⟨A.F + v.1 - A.F, by omega⟩ : Fin B.F) = v := Fin.ext (by dsimp; omega)
    by_cases h1 : v = x₂
    · subst h1
      have ha : P.t1 (jbR' A B v) = jbN3 A B := by
        apply Fin.ext; simp only [P, Map.joinBridge, hv1, hv2, ↓reduceDIte, hsub, ↓reduceIte]
      exact (ha ▸ P.sameVertex_t1 (jbR' A B v)).trans
        ((ht2_N3 ▸ P.sameVertex_t2 (jbN3 A B)).trans (ht1_N1 ▸ P.sameVertex_t1 (jbN1 A B)))
    · by_cases h2 : v = B.t1 x₂
      · subst h2
        have hne : B.t1 x₂ ≠ x₂ := hM₂.1.t1_ne x₂
        have ha : P.t1 (jbR' A B (B.t1 x₂)) = jbN1 A B := by
          apply Fin.ext; simp only [P, Map.joinBridge, hv1, hv2, ↓reduceDIte, hsub, hne, ↓reduceIte]
        rw [hM₂.1.t1_t1]
        exact (ha ▸ P.sameVertex_t1 _).trans
          ((ht2_N1 ▸ P.sameVertex_t2 (jbN1 A B)).trans (ht1_N3 ▸ P.sameVertex_t1 (jbN3 A B)))
      · have ha : P.t1 (jbR' A B v) = jbR' A B (B.t1 v) := by
          apply Fin.ext; simp only [P, Map.joinBridge, hv1, hv2, ↓reduceDIte, hsub, h1, h2, ↓reduceIte]
        exact ha ▸ P.sameVertex_t1 (jbR' A B v)
  have hL_sv : ∀ u₁ u₂ : Fin A.F, A.SameVertex u₁ u₂ → P.SameVertex (jbL' A B u₁) (jbL' A B u₂) := by
    intro u₁ u₂ h
    exact Quot.eqvGen_sound (wg_eqvGen_map (jbL' A B) (fun a _ hab => by
      rcases hab with rfl | rfl
      · exact Map.sameVertex_iff_eqvGen.mp (hL_vstep a)
      · exact Relation.EqvGen.rel _ _ (Or.inr (ht2_L a).symm)) (Map.sameVertex_iff_eqvGen.mp h))
  have hR_sv : ∀ v₁ v₂ : Fin B.F, B.SameVertex v₁ v₂ → P.SameVertex (jbR' A B v₁) (jbR' A B v₂) := by
    intro v₁ v₂ h
    exact Quot.eqvGen_sound (wg_eqvGen_map (jbR' A B) (fun a _ hab => by
      rcases hab with rfl | rfl
      · exact Map.sameVertex_iff_eqvGen.mp (hR_vstep a)
      · exact Relation.EqvGen.rel _ _ (Or.inr (ht2_R a).symm)) (Map.sameVertex_iff_eqvGen.mp h))
  -- Check `M.IsValid`.
  have hM_valid : M.IsValid := by
    refine ⟨hP, ?_, ?_⟩
    · intro z
      rcases hcases z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | rfl | rfl | rfl | rfl
      · refine ⟨?_, ?_⟩
        · by_cases h1 : u = x₁
          · subst h1
            have ha : P.t1 (jbL' A B u) = jbN0 A B := by
              apply Fin.ext; simp [P, Map.joinBridge, u.2]
            rw [ha, hN0_lab, hL_lab]
          · by_cases h2 : u = A.t1 x₁
            · subst h2
              have hne : A.t1 x₁ ≠ x₁ := hM₁.1.t1_ne x₁
              have ha : P.t1 (jbL' A B (A.t1 x₁)) = jbN2 A B := by
                apply Fin.ext; simp [P, Map.joinBridge, (A.t1 x₁).2, hne]
              rw [ha, hN2_lab, hL_lab, (hM₁.2.1 x₁).1]
            · have ha : P.t1 (jbL' A B u) = jbL' A B (A.t1 u) := by
                apply Fin.ext; simp [P, Map.joinBridge, u.2, h1, h2]
              rw [ha, hL_lab, hL_lab, (hM₁.2.1 u).1]
        · rw [ht2_L, hL_lab, hL_lab, (hM₁.2.1 u).2]
      · have hv1 : ¬ A.F + v.1 < A.F := by omega
        have hv2 : A.F + v.1 < A.F + B.F := by omega
        have hsub : (⟨A.F + v.1 - A.F, by omega⟩ : Fin B.F) = v := Fin.ext (by dsimp; omega)
        refine ⟨?_, ?_⟩
        · by_cases h1 : v = x₂
          · subst h1
            have ha : P.t1 (jbR' A B v) = jbN3 A B := by
              apply Fin.ext; simp only [P, Map.joinBridge, hv1, hv2, ↓reduceDIte, hsub, ↓reduceIte]
            rw [ha, hN3_lab, hR_lab]
          · by_cases h2 : v = B.t1 x₂
            · subst h2
              have hne : B.t1 x₂ ≠ x₂ := hM₂.1.t1_ne x₂
              have ha : P.t1 (jbR' A B (B.t1 x₂)) = jbN1 A B := by
                apply Fin.ext; simp only [P, Map.joinBridge, hv1, hv2, ↓reduceDIte, hsub, hne, ↓reduceIte]
              rw [ha, hN1_lab, hR_lab, (hM₂.2.1 x₂).1]
            · have ha : P.t1 (jbR' A B v) = jbR' A B (B.t1 v) := by
                apply Fin.ext; simp only [P, Map.joinBridge, hv1, hv2, ↓reduceDIte, hsub, h1, h2, ↓reduceIte]
              rw [ha, hR_lab, hR_lab, (hM₂.2.1 v).1]
        · rw [ht2_R, hR_lab, hR_lab, (hM₂.2.1 v).2]
      · exact ⟨by rw [ht1_N0, hL_lab, hN0_lab], by rw [ht2_N0, hN2_lab, hN0_lab]⟩
      · exact ⟨by rw [ht1_N1, hR_lab, hN1_lab, (hM₂.2.1 x₂).1], by rw [ht2_N1, hN3_lab, hN1_lab]⟩
      · exact ⟨by rw [ht1_N2, hL_lab, hN2_lab, (hM₁.2.1 x₁).1], by rw [ht2_N2, hN0_lab, hN2_lab]⟩
      · exact ⟨by rw [ht1_N3, hR_lab, hN3_lab], by rw [ht2_N3, hN1_lab, hN3_lab]⟩
    · intro a b w ha hb
      have hrep : ∀ z : Fin P.F, M.lab z = some w →
          (∃ u : Fin A.F, M₁.lab u = some w ∧ P.SameVertex z (jbL' A B u)) ∨
          (∃ v : Fin B.F, M₂.lab v = some w ∧ P.SameVertex z (jbR' A B v)) := by
        intro z hz
        rcases hcases z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [hL_lab] at hz; exact Or.inl ⟨u, hz, P.sameVertex_refl _⟩
        · rw [hR_lab] at hz; exact Or.inr ⟨v, hz, P.sameVertex_refl _⟩
        · rw [hN0_lab] at hz; exact Or.inl ⟨x₁, hz, ht1_N0 ▸ P.sameVertex_t1 _⟩
        · rw [hN1_lab] at hz
          exact Or.inr ⟨B.t1 x₂, (hM₂.2.1 x₂).1.trans hz, ht1_N1 ▸ P.sameVertex_t1 _⟩
        · rw [hN2_lab] at hz
          exact Or.inl ⟨A.t1 x₁, (hM₁.2.1 x₁).1.trans hz, ht1_N2 ▸ P.sameVertex_t1 _⟩
        · rw [hN3_lab] at hz; exact Or.inr ⟨x₂, hz, ht1_N3 ▸ P.sameVertex_t1 _⟩
      rcases hrep a ha with ⟨u₁, hu₁, hsa⟩ | ⟨v₁, hv₁, hsa⟩ <;>
      rcases hrep b hb with ⟨u₂, hu₂, hsb⟩ | ⟨v₂, hv₂, hsb⟩
      · exact hsa.trans ((hL_sv u₁ u₂ (hM₁.2.2 u₁ u₂ w hu₁ hu₂)).trans hsb.symm)
      · exact absurd ⟨v₂, hv₂⟩ (hdisj w ⟨u₁, hu₁⟩)
      · exact absurd ⟨v₁, hv₁⟩ (hdisj w ⟨u₂, hu₂⟩)
      · exact hsa.trans ((hR_sv v₁ v₂ (hM₂.2.2 v₁ v₂ w hv₁ hv₂)).trans hsb.symm)
  refine ⟨M, hM_valid, Map.eulerChar_joinBridge hM₁.1 hM₂.1, ?_, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨z, hz⟩
      rcases hcases z with ⟨u, rfl⟩ | ⟨q, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [hL_lab] at hz; exact Or.inl ⟨u, hz⟩
      · rw [hR_lab] at hz; exact Or.inr ⟨q, hz⟩
      · rw [hN0_lab] at hz; exact Or.inl ⟨x₁, hz⟩
      · rw [hN1_lab] at hz; exact Or.inr ⟨x₂, hz⟩
      · rw [hN2_lab] at hz; exact Or.inl ⟨x₁, hz⟩
      · rw [hN3_lab] at hz; exact Or.inr ⟨x₂, hz⟩
    · rintro (⟨u, hu⟩ | ⟨q, hq⟩)
      · exact ⟨jbL' A B u, (hL_lab u).trans hu⟩
      · exact ⟨jbR' A B q, (hR_lab q).trans hq⟩
  · rintro u v ⟨z, h1, h2⟩
    exact ⟨jbL' A B z, (hL_lab z).trans h1, by rw [ht0_L, hL_lab, h2]⟩
  · rintro u v ⟨z, h1, h2⟩
    exact ⟨jbR' A B z, (hR_lab z).trans h1, by rw [ht0_R, hR_lab, h2]⟩
  · exact ⟨jbN0 A B, hN0_lab, by rw [ht0_N0, hN1_lab]⟩

/-! ## 4. Gluing two sphere `NodeMap`s along a shared edge (`pasteFace` on bigons) -/

/-- Around a simple-face corner `u = M.faceStep^[i] x`, every flag outside face `x` at the same
vertex as `u` is connected to `M.t2 u` by `vStep` steps that stay outside face `x`. -/
private theorem simpleCorner_vStep_outside {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    (hS : M.IsSimpleFace x) (i : Fin (M.faceLength x)) :
    let u := M.faceStep^[i.1] x
    let R := { z : Fin M.F // ¬ M.SameFace x z }
    let rStep : R → R → Prop := fun a b => b.1 = M.t1 a.1 ∨ b.1 = M.t2 a.1
    ∀ z : R, M.SameVertex u z.1 →
      Relation.EqvGen rStep z ⟨M.t2 u, hS.1 u (M.sameFace_faceStep_iterate x i.1)⟩ := by
  intro u R rStep
  let d := Function.minimalPeriod M.vertexStep u
  have hd_pos : 0 < d := hM.vertexStep_pos_period u
  have huf : M.SameFace x u := M.sameFace_faceStep_iterate x i.1
  have hu2 : ¬ M.SameFace x (M.t2 u) := hS.1 u huf
  have hvin_only : ∀ w : Fin M.F, M.SameFace x w → M.SameVertex u w → w = u ∨ w = M.t1 u := by
    intro w hwf hwv
    rcases hM.corner_orbit_split hwf with ⟨ho1, _⟩ | ⟨_, ho2⟩
    · obtain ⟨j, hj, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
      have hij : i = ⟨j, hj⟩ := hS.2 i ⟨j, hj⟩ hwv
      have heq : j = i.1 := (congrArg Fin.val hij).symm
      subst heq; exact Or.inl rfl
    · obtain ⟨j, hj, hj_eq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho2
      have hzv' : M.SameVertex u (M.faceStep^[j] x) := by
        rw [hj_eq]; exact hwv.trans (M.sameVertex_t1 w)
      have hij : i = ⟨j, hj⟩ := hS.2 i ⟨j, hj⟩ hzv'
      have heq : j = i.1 := (congrArg Fin.val hij).symm
      subst heq
      exact Or.inr (hM.t1_injective (by rw [hM.t1_t1]; exact hj_eq.symm))
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have hfix : M.vertexStep u = u := by
      have hper : M.vertexStep^[d] u = u := Function.iterate_minimalPeriod
      rw [hd1, Function.iterate_one] at hper; exact hper
    have ht2u : M.t2 u = M.t1 u := hM.t2_injective (by rw [hM.t2_t2]; exact hfix.symm)
    exact hu2 (by rw [ht2u]; exact huf.trans (M.sameFace_t1 u))
  have hv_iter_same : ∀ j, M.SameVertex u (M.vertexStep^[j] u) := fun j => by
    induction j with
    | zero => exact M.sameVertex_refl u
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))
  have hmem_R1 : ∀ j, 1 ≤ j → j < d → ¬ M.SameFace x (M.vertexStep^[j] u) := by
    intro j hj1 hjd hf
    rcases hvin_only _ hf (hv_iter_same j) with h1 | h2
    · have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp h1
      omega
    · exact hM.not_sameVertexOrbit_t1 u ⟨j, h2⟩
  have hmem_R2 : ∀ j, 1 ≤ j → j < d → ¬ M.SameFace x (M.t1 (M.vertexStep^[j] u)) :=
    fun j hj1 hjd hf => hmem_R1 j hj1 hjd (hf.trans (M.sameFace_t1 _).symm)
  have hend : M.t1 (M.vertexStep^[d - 1] u) = M.t2 u := by
    have hper : M.vertexStep (M.vertexStep^[d - 1] u) = u := by
      rw [← Function.iterate_succ_apply' M.vertexStep, show (d - 1).succ = d by omega]
      exact Function.iterate_minimalPeriod
    exact hM.t2_injective (by rw [hM.t2_t2]; exact hper)
  have hpath : ∀ j (hj1 : 1 ≤ j) (hjd : j < d),
      Relation.EqvGen rStep ⟨M.vertexStep^[1] u, hmem_R1 1 (le_refl _) (by omega)⟩
        ⟨M.vertexStep^[j] u, hmem_R1 j hj1 hjd⟩ := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hj1 hjd
      by_cases hj0 : j = 0
      · subst hj0; exact Relation.EqvGen.refl _
      · have hj1' : 1 ≤ j := by omega
        have hstep1 : rStep ⟨M.vertexStep^[j] u, hmem_R1 j hj1' (by omega)⟩
            ⟨M.t1 (M.vertexStep^[j] u), hmem_R2 j hj1' (by omega)⟩ := Or.inl rfl
        have hstep2 : rStep ⟨M.t1 (M.vertexStep^[j] u), hmem_R2 j hj1' (by omega)⟩
            ⟨M.vertexStep^[j + 1] u, hmem_R1 (j + 1) hj1 hjd⟩ :=
          Or.inr (by dsimp only; rw [Function.iterate_succ_apply']; rfl)
        exact Relation.EqvGen.trans _ _ _ (ih hj1' (by omega))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep1) (Relation.EqvGen.rel _ _ hstep2))
  have hstart_to_end : Relation.EqvGen rStep
      ⟨M.vertexStep^[1] u, hmem_R1 1 (le_refl _) (by omega)⟩ ⟨M.t2 u, hu2⟩ :=
    Relation.EqvGen.trans _ ⟨M.vertexStep^[d - 1] u, hmem_R1 (d - 1) (by omega) (by omega)⟩ _
      (hpath (d - 1) (by omega) (by omega)) (Relation.EqvGen.rel _ _ (Or.inl hend.symm))
  rintro ⟨z, hzR⟩ hzv
  rcases hM.sameVertex_iff_orbits.mp hzv with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · let r := k % d
    have hr : r < d := Nat.mod_lt k hd_pos
    have hmod : M.vertexStep^[r] u = M.vertexStep^[k] u := Function.iterate_mod_minimalPeriod_eq
    have hr1 : 1 ≤ r := by
      by_contra h0; have hr0 : r = 0 := by omega
      rw [hr0] at hmod; exact hzR (by rw [← hmod]; exact huf)
    have hEq : (⟨M.vertexStep^[k] u, hzR⟩ : R) = ⟨M.vertexStep^[r] u, hmem_R1 r hr1 hr⟩ :=
      Subtype.ext hmod.symm
    rw [hEq]
    exact Relation.EqvGen.trans _ _ _ (hpath r hr1 hr).symm hstart_to_end
  · have h1 : M.t1 (M.vertexStep^[k] (M.t1 u)) = (M.t1 ∘ M.t2)^[k] u := by
      change M.t1 ((M.t2 ∘ M.t1)^[k] (M.t1 u)) = (M.t1 ∘ M.t2)^[k] u
      rw [DihedralPair.left_iterate_comp M.t1 M.t2 k (M.t1 u), hM.t1_t1]
    obtain ⟨m, hm⟩ := DihedralPair.inv_in_orbit hM.t1_involutive hM.t2_involutive u k
    have hz_eq : M.vertexStep^[k] (M.t1 u) = M.t1 (M.vertexStep^[m] u) := by
      have h' : M.t1 (M.vertexStep^[k] (M.t1 u)) = M.vertexStep^[m] u := h1.trans hm.symm
      exact hM.t1_injective (by rw [h', hM.t1_t1])
    let r := m % d
    have hr : r < d := Nat.mod_lt m hd_pos
    have hmod : M.vertexStep^[r] u = M.vertexStep^[m] u := Function.iterate_mod_minimalPeriod_eq
    have hz_eq' : M.vertexStep^[k] (M.t1 u) = M.t1 (M.vertexStep^[r] u) := hz_eq.trans (congrArg M.t1 hmod.symm)
    have hr1 : 1 ≤ r := by
      by_contra h0; have hr0 : r = 0 := by omega
      rw [hr0] at hz_eq'; exact hzR (by rw [hz_eq']; exact huf.trans (M.sameFace_t1 u))
    have hEq : (⟨M.vertexStep^[k] (M.t1 u), hzR⟩ : R) =
        ⟨M.t1 (M.vertexStep^[r] u), hmem_R2 r hr1 hr⟩ := Subtype.ext hz_eq'
    rw [hEq]
    have hstep : rStep ⟨M.vertexStep^[r] u, hmem_R1 r hr1 hr⟩
        ⟨M.t1 (M.vertexStep^[r] u), hmem_R2 r hr1 hr⟩ := Or.inl rfl
    exact Relation.EqvGen.trans _ ⟨M.vertexStep^[r] u, hmem_R1 r hr1 hr⟩ _
      (Relation.EqvGen.rel _ _ hstep).symm
      (Relation.EqvGen.trans _ _ _ (hpath r hr1 hr).symm hstart_to_end)

/-- Peel a simple bigon `[a, b]` along an existing edge `x` (`M.lab x = some a`,
`M.lab (M.t0 x) = some b`, `a ≠ b`) in a valid sphere `NodeMap`: the new map is valid, has the same
`eulerChar` and node set, has a simple bigon face at `f` with `lab f = some a` and
`lab (faceStep f) = some b`, and realizes every old adjacency (including `a-b`) strictly outside
face `f`. -/
private theorem peel_simple_bigon {M : NodeMap} (hM : M.IsValid) {x : Fin M.F} {a b : ℕ}
    (ha : M.lab x = some a) (hb : M.lab (M.t0 x) = some b) (hab : a ≠ b) :
    ∃ (M' : NodeMap) (f : Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
      (∀ w, M'.IsNode w ↔ M.IsNode w) ∧
      M'.faceLength f = 2 ∧
      M'.toMap.IsSimpleFace f ∧
      M'.lab f = some a ∧ M'.lab (M'.faceStep f) = some b ∧
      (∀ u v, (∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) →
        ∃ z' : Fin M'.F, ¬ M'.SameFace f z' ∧ M'.lab z' = some u ∧ M'.lab (M'.t0 z') = some v) := by
  let y : Fin M.F := M.faceStep x
  have hy_lab : M.lab y = some b := by
    unfold y Map.faceStep; rw [(hM.2.1 (M.t0 x)).1]; exact hb
  have hxy : M.SameFaceOrbit x y := ⟨1, rfl⟩
  have hne : x ≠ y := fun h => hab (Option.some.inj (ha.symm.trans ((congrArg M.lab h).trans hy_lab)))
  have hLgt1 : 1 < M.faceLength x := by
    have hpos := hM.1.faceLength_pos x
    by_contra hle
    have h1 : M.faceLength x = 1 := by omega
    have hfix : M.faceStep x = x := by
      have := M.faceStep_iterate_faceLength x; rwa [h1, Function.iterate_one] at this
    exact hne hfix.symm
  let M' := M.addEdge x y
  have hM' : M'.IsValid := M.addEdge_isValid hM hxy hne
  have hχ' : M'.eulerChar = M.eulerChar := M.addEdge_eulerChar hM hxy hne
  obtain ⟨_, hL1, hL2, _, _, _⟩ := Map.addEdge_faceStep_prefix hM.1 hxy hne (k := 1) hLgt1 rfl
  obtain ⟨hflL, _⟩ := Map.faceLength_addEdge hM.1 hxy hne (k := 1) hLgt1 rfl
  let f : Fin M'.F := M.toMap.oldFlag x
  have hfl : M'.faceLength f = 2 := hflL
  have hfs1 : M'.faceStep f = M.toMap.newFlag1 := by simpa [f] using hL1
  -- The bigon face `f` consists strictly of `{oldFlag x, oldFlag (t0 x), newFlag0, newFlag1}`!
  have hbigon_mem : ∀ z : Fin M'.F, M'.SameFace f z →
      z = M.toMap.oldFlag x ∨ z = M.toMap.oldFlag (M.t0 x) ∨
      z = M.toMap.newFlag0 ∨ z = M.toMap.newFlag1 := by
    intro z hsf
    obtain ⟨⟨i, side⟩, hi⟩ := (Map.faceFlagsEquiv hM'.1 f).surjective ⟨z, hsf⟩
    have hz : z = (Map.faceFlagsEquiv hM'.1 f (i, side)).1 := (congrArg Subtype.val hi).symm
    have hi2 : i.1 < 2 := by have := i.2; omega
    have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hi01 with h0 | h1 <;> cases side
    · rw [hz, Map.faceFlagsEquiv_apply_false, h0]; exact Or.inl rfl
    · rw [hz, Map.faceFlagsEquiv_apply_true, h0, Function.iterate_zero_apply]
      exact Or.inr (Or.inl (M.toMap.extT0_old x))
    · rw [hz, Map.faceFlagsEquiv_apply_false, h1, Function.iterate_one, hfs1]
      exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hz, Map.faceFlagsEquiv_apply_true, h1, Function.iterate_one, hfs1]
      exact Or.inr (Or.inr (Or.inl M.toMap.extT0_new1))
  have hsf_simple : M'.toMap.IsSimpleFace f := by
    refine ⟨?_, ?_⟩
    · intro z hsf hsf2
      rcases hbigon_mem z hsf with rfl | rfl | rfl | rfl <;>
      rcases hbigon_mem (M'.t2 _) hsf2 with h | h | h | h
      all_goals change M.toMap.extT2 _ = _ at h
      all_goals first
        | (rw [Map.extT2_old] at h; exact hM.1.t2_ne x (M.toMap.oldFlag_injective h))
        | (rw [Map.extT2_old] at h; exact hM.1.t0_ne_t2 x (M.toMap.oldFlag_injective h).symm)
        | (rw [Map.extT2_old] at h; exact M.toMap.oldFlag_ne_newFlag0 _ h)
        | (rw [Map.extT2_old] at h; exact M.toMap.oldFlag_ne_newFlag1 _ h)
        | (rw [Map.extT2_old] at h; exact hM.1.t0_ne_t2 x (hM.1.t2_injective (by rw [hM.1.t2_t2]; exact M.toMap.oldFlag_injective h)))
        | (rw [Map.extT2_old] at h; exact hM.1.t2_ne (M.t0 x) (M.toMap.oldFlag_injective h))
        | (rw [Map.extT2_new0] at h; exact (M.toMap.oldFlag_ne_newFlag2 _ h.symm))
        | (rw [Map.extT2_new0] at h; have := congrArg Fin.val h; simp [Map.newFlag0, Map.newFlag1, Map.newFlag2] at this)
        | (rw [Map.extT2_new1] at h; exact (M.toMap.oldFlag_ne_newFlag3 _ h.symm))
        | (rw [Map.extT2_new1] at h; have := congrArg Fin.val h; simp [Map.newFlag0, Map.newFlag1, Map.newFlag3] at this)
    · intro i j hsv
      have hi : i.1 < 2 := by have := i.2; omega
      have hj : j.1 < 2 := by have := j.2; omega
      have hlab_i : M'.lab (M'.faceStep^[i.1] f) = if i.1 = 0 then some a else some b := by
        have h01 : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases h01 with h0 | h1
        · simp [h0, M', f, Map.oldFlag, x.2, ha]
        · simp [h1, hfs1, M', Map.newFlag1, hy_lab]
      have hlab_j : M'.lab (M'.faceStep^[j.1] f) = if j.1 = 0 then some a else some b := by
        have h01 : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases h01 with h0 | h1
        · simp [h0, M', f, Map.oldFlag, x.2, ha]
        · simp [h1, hfs1, M', Map.newFlag1, hy_lab]
      have heq := wg_lab_of_sameVertex hM' hsv
      rw [hlab_i, hlab_j] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact absurd (Option.some.inj heq) hab
      · exact absurd (Option.some.inj heq).symm hab
      · exact Fin.ext (by omega)
  refine ⟨M', f, hM', hχ', M.addEdge_isNode_iff x y, hfl, hsf_simple,
    by simp [M', f, Map.oldFlag, x.2, ha],
    by rw [hfs1]; simp [M', Map.newFlag1, hy_lab], ?_⟩
  rintro u v ⟨z, hzu, hzv⟩
  by_cases hsf : M'.SameFace f (M.toMap.oldFlag z)
  · -- `oldFlag z` is in the bigon, so `oldFlag (t2 z)` is strictly outside the bigon (by `IsSimpleFace`)!
    have hnot : ¬ M'.SameFace f (M.toMap.oldFlag (M.t2 z)) := by
      have ht2 : M'.t2 (M.toMap.oldFlag z) = M.toMap.oldFlag (M.t2 z) := M.toMap.extT2_old z
      rw [← ht2]; exact hsf_simple.1 _ hsf
    refine ⟨M.toMap.oldFlag (M.t2 z), hnot, ?_, ?_⟩
    · simp only [M', Map.oldFlag, (M.t2 z).2, ↓reduceDIte]; rw [(hM.2.1 z).2]; exact hzu
    · change M'.lab (M.toMap.extT0 (M.toMap.oldFlag (M.t2 z))) = some v
      rw [Map.extT0_old]; simp only [M', Map.oldFlag, (M.t0 (M.t2 z)).2, ↓reduceDIte]
      rw [hM.1.t0_t2, (hM.2.1 (M.t0 z)).2]; exact hzv
  · refine ⟨M.toMap.oldFlag z, hsf, by simp [M', Map.oldFlag, z.2, hzu], ?_⟩
    change M'.lab (M.toMap.extT0 (M.toMap.oldFlag z)) = some v
    rw [Map.extT0_old]; simp [M', Map.oldFlag, (M.t0 z).2, hzv]

/-- Glue two valid sphere `NodeMap`s `M₁` and `M₂` whose labeled node sets intersect inside
`{a, b}` (`a ≠ b`), when both `M₁` and `M₂` contain an edge between `a` and `b`. -/
private theorem nodeMap_glue_edge {M₁ M₂ : NodeMap} (hM₁ : M₁.IsValid) (hM₂ : M₂.IsValid)
    (hχ₁ : M₁.eulerChar = 2) (hχ₂ : M₂.eulerChar = 2)
    {a b : ℕ} (hab : a ≠ b)
    (hinter : ∀ v, M₁.IsNode v → M₂.IsNode v → v = a ∨ v = b)
    {x₁ : Fin M₁.F} (hx₁a : M₁.lab x₁ = some a) (hx₁b : M₁.lab (M₁.t0 x₁) = some b)
    {x₂ : Fin M₂.F} (hx₂a : M₂.lab x₂ = some a) (hx₂b : M₂.lab (M₂.t0 x₂) = some b) :
    ∃ M : NodeMap, M.IsValid ∧ M.eulerChar = 2 ∧
      (∀ v, M.IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v) ∧
      (∀ u v, (∃ z : Fin M₁.F, M₁.lab z = some u ∧ M₁.lab (M₁.t0 z) = some v) →
        ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) ∧
      (∀ u v, (∃ z : Fin M₂.F, M₂.lab z = some u ∧ M₂.lab (M₂.t0 z) = some v) →
        ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) := by
  classical
  obtain ⟨N₁, f₁, hN₁, hχN₁, hnodesN₁, hfl₁, hS₁, hf₁a, hf₁b, hadjN₁⟩ :=
    peel_simple_bigon hM₁ hx₁a hx₁b hab
  obtain ⟨N₂, f₂, hN₂, hχN₂, hnodesN₂, hfl₂, hS₂, hf₂a, hf₂b, hadjN₂⟩ :=
    peel_simple_bigon hM₂ hx₂a hx₂b hab
  have hL : N₁.toMap.faceLength f₁ = N₂.toMap.faceLength f₂ := hfl₁.trans hfl₂.symm
  let P : Map := N₁.toMap.pasteFace N₂.toMap f₁ f₂ hN₁.1 hN₂.1 hL hS₂
  have hP : P.IsClosed := Map.pasteFace_isClosed hN₁.1 hN₂.1 hL hS₂
  have hχP : P.eulerChar = 2 := by
    dsimp only [P]
    rw [Map.eulerChar_pasteFace hN₁.1 hN₂.1 hL hS₂]
    have h1 : N₁.toMap.eulerChar = 2 := hχN₁.trans hχ₁
    have h2 : N₂.toMap.eulerChar = 2 := hχN₂.trans hχ₂
    omega
  let e := Map.pasteEquiv N₁.toMap N₂.toMap f₁ f₂
  let ψ := Map.faceBij hN₁.1 hN₂.1 f₁ f₂ hL
  let inL (z : Fin N₁.F) (hz : ¬ N₁.SameFace f₁ z) : Fin P.F :=
    Map.pasteInL N₁.toMap N₂.toMap f₁ f₂ hN₁.1 hN₂.1 hL hS₂ z hz
  let inR (z : Fin N₂.F) (hz : ¬ N₂.SameFace f₂ z) : Fin P.F :=
    Map.pasteInR N₁.toMap N₂.toMap f₁ f₂ hN₁.1 hN₂.1 hL hS₂ z hz
  let M : NodeMap := ⟨P, fun z => match e z with | Sum.inl p => N₁.lab p.1 | Sum.inr p => N₂.lab p.1⟩
  have hL_lab : ∀ z hz, M.lab (inL z hz) = N₁.lab z := fun z hz => by
    dsimp only [M, inL]; rw [Map.pasteInL_eq]; simp [e]
  have hR_lab : ∀ z hz, M.lab (inR z hz) = N₂.lab z := fun z hz => by
    dsimp only [M, inR]; rw [Map.pasteInR_eq]; simp [e]
  -- `ψ` preserves node labels on the bigon face (`f₁ ↦ f₂` at `a`, `faceStep f₁ ↦ faceStep f₂` at `b`).
  have hψ_lab : ∀ w : {z : Fin N₁.F // N₁.SameFace f₁ z}, N₂.lab (ψ w).1 = N₁.lab w.1 := by
    intro w
    obtain ⟨⟨i, side⟩, rfl⟩ := (Map.faceFlagsEquiv hN₁.1 f₁).surjective w
    have hi : i.1 < 2 := by have := i.2; omega
    have h01 : i.1 = 0 ∨ i.1 = 1 := by omega
    rw [show ψ (Map.faceFlagsEquiv hN₁.1 f₁ (i, side)) =
      Map.faceFlagsEquiv hN₂.1 f₂ (finCongr hL i, side) from
      Map.faceBij_apply_equiv hN₁.1 hN₂.1 f₁ f₂ hL i side]
    cases side
    · rw [Map.faceFlagsEquiv_apply_false, Map.faceFlagsEquiv_apply_false]
      have hval : (finCongr hL i).1 = i.1 := rfl
      rw [hval]
      rcases h01 with h0 | h1
      · simp [h0, hf₁a, hf₂a]
      · simp [h1, hf₁b, hf₂b]
    · rw [Map.faceFlagsEquiv_apply_true, Map.faceFlagsEquiv_apply_true]
      have hval : (finCongr hL i).1 = i.1 := rfl
      rw [hval]
      have ht0_lab : ∀ (Q : NodeMap) (hQ : Q.IsValid) (z : Fin Q.F), Q.lab (Q.t0 z) = Q.lab (Q.faceStep z) := by
        intro Q hQ z; unfold Map.faceStep; exact (hQ.2.1 (Q.t0 z)).1.symm
      rw [ht0_lab N₂ hN₂, ht0_lab N₁ hN₁]
      rcases h01 with h0 | h1
      · simp [h0, hf₁b, hf₂b]
      · have h2_1 : N₁.faceStep (N₁.faceStep f₁) = f₁ := by
          have := N₁.toMap.faceStep_iterate_faceLength f₁; rwa [hfl₁] at this
        have h2_2 : N₂.faceStep (N₂.faceStep f₂) = f₂ := by
          have := N₂.toMap.faceStep_iterate_faceLength f₂; rwa [hfl₂] at this
        simp [h1, h2_1, h2_2, hf₁a, hf₂a]
  -- Helper: `inL` and `inR` cover all flags of `P`.
  have hcases : ∀ z : Fin P.F, (∃ p : {q : Fin N₁.F // ¬ N₁.SameFace f₁ q}, z = inL p.1 p.2) ∨
      (∃ p : {q : Fin N₂.F // ¬ N₂.SameFace f₂ q}, z = inR p.1 p.2) := fun z => by
    cases h : e z with
    | inl p => exact Or.inl ⟨p, by apply e.injective; dsimp only [inL]; rw [Map.pasteInL_eq]; simp [e, h]⟩
    | inr p => exact Or.inr ⟨p, by apply e.injective; dsimp only [inR]; rw [Map.pasteInR_eq]; simp [e, h]⟩
  -- Check `M.IsValid`.
  have hM_valid : M.IsValid := by
    refine ⟨hP, ?_, ?_⟩
    · intro z
      rcases hcases z with ⟨⟨p, hp⟩, rfl⟩ | ⟨⟨p, hp⟩, rfl⟩
      · refine ⟨?_, ?_⟩
        · rw [Map.pasteFace_t1_L hN₁.1 hN₂.1 hL hS₂ p hp, hL_lab, hL_lab]; exact (hN₁.2.1 p).1
        · by_cases h2 : N₁.SameFace f₁ (N₁.t2 p)
          · rw [Map.pasteFace_t2_L_in hN₁.1 hN₂.1 hL hS₂ p hp h2, hR_lab, hL_lab,
              (hN₂.2.1 _).2, hψ_lab ⟨N₁.t2 p, h2⟩, (hN₁.2.1 p).2]
          · rw [Map.pasteFace_t2_L_out hN₁.1 hN₂.1 hL hS₂ p hp h2, hL_lab, hL_lab]; exact (hN₁.2.1 p).2
      · refine ⟨?_, ?_⟩
        · rw [Map.pasteFace_t1_R hN₁.1 hN₂.1 hL hS₂ p hp, hR_lab, hR_lab]; exact (hN₂.2.1 p).1
        · by_cases h2 : N₂.SameFace f₂ (N₂.t2 p)
          · have h' : ¬ N₁.SameFace f₁ (N₁.t2 (ψ.symm ⟨N₂.t2 p, h2⟩).1) :=
              hS₁.1 _ (ψ.symm ⟨N₂.t2 p, h2⟩).2
            rw [Map.pasteFace_t2_R_toL hN₁.1 hN₂.1 hL hS₂ p hp h2 h', hL_lab, hR_lab, (hN₁.2.1 _).2]
            have hinv := hψ_lab (ψ.symm ⟨N₂.t2 p, h2⟩)
            rw [Equiv.apply_symm_apply] at hinv
            rw [← hinv, (hN₂.2.1 p).2]
          · rw [Map.pasteFace_t2_R_out hN₁.1 hN₂.1 hL hS₂ p hp h2, hR_lab, hR_lab]; exact (hN₂.2.1 p).2
    · -- Label injectivity onto vertices of `P`.
      -- Helper: lifting outside-`f₁` (resp. outside-`f₂`) `vStep` paths into `P.SameVertex`.
      have hL_rStep : ∀ (p q : {z : Fin N₁.F // ¬ N₁.SameFace f₁ z}),
          Relation.EqvGen (fun x y : {z : Fin N₁.F // ¬ N₁.SameFace f₁ z} =>
            y.1 = N₁.t1 x.1 ∨ y.1 = N₁.t2 x.1) p q →
          P.SameVertex (inL p.1 p.2) (inL q.1 q.2) := fun p q h =>
        Quot.eqvGen_sound (wg_eqvGen_map (fun x : {z : Fin N₁.F // ¬ N₁.SameFace f₁ z} => inL x.1 x.2)
          (fun x y hxy => by
            rcases hxy with h1 | h2
            · have hy : inL y.1 y.2 = P.t1 (inL x.1 x.2) := by
                rw [Map.pasteFace_t1_L hN₁.1 hN₂.1 hL hS₂ x.1 x.2]; congr 1
              exact Relation.EqvGen.rel _ _ (Or.inl hy)
            · have hx2 : ¬ N₁.SameFace f₁ (N₁.t2 x.1) := by rw [← h2]; exact y.2
              have hy : inL y.1 y.2 = P.t2 (inL x.1 x.2) := by
                rw [Map.pasteFace_t2_L_out hN₁.1 hN₂.1 hL hS₂ x.1 x.2 hx2]; congr 1
              exact Relation.EqvGen.rel _ _ (Or.inr hy)) h)
      have hR_rStep : ∀ (p q : {z : Fin N₂.F // ¬ N₂.SameFace f₂ z}),
          Relation.EqvGen (fun x y : {z : Fin N₂.F // ¬ N₂.SameFace f₂ z} =>
            y.1 = N₂.t1 x.1 ∨ y.1 = N₂.t2 x.1) p q →
          P.SameVertex (inR p.1 p.2) (inR q.1 q.2) := fun p q h =>
        Quot.eqvGen_sound (wg_eqvGen_map (fun x : {z : Fin N₂.F // ¬ N₂.SameFace f₂ z} => inR x.1 x.2)
          (fun x y hxy => by
            rcases hxy with h1 | h2
            · have hy : inR y.1 y.2 = P.t1 (inR x.1 x.2) := by
                rw [Map.pasteFace_t1_R hN₁.1 hN₂.1 hL hS₂ x.1 x.2]; congr 1
              exact Relation.EqvGen.rel _ _ (Or.inl hy)
            · have hx2 : ¬ N₂.SameFace f₂ (N₂.t2 x.1) := by rw [← h2]; exact y.2
              have hy : inR y.1 y.2 = P.t2 (inR x.1 x.2) := by
                rw [Map.pasteFace_t2_R_out hN₁.1 hN₂.1 hL hS₂ x.1 x.2 hx2]; congr 1
              exact Relation.EqvGen.rel _ _ (Or.inr hy)) h)
      -- Bridge across the glued bigon at corner `i : Fin 2` (`i = 0 ↦ a`, `i = 1 ↦ b`):
      have hcorner_glue : ∀ (i : Fin (N₁.toMap.faceLength f₁)),
          P.SameVertex
            (inL (N₁.t2 (N₁.faceStep^[i.1] f₁)) (hS₁.1 _ (N₁.sameFace_faceStep_iterate f₁ i.1)))
            (inR (N₂.t2 (N₂.faceStep^[i.1] f₂))
              (hS₂.1 _ (N₂.sameFace_faceStep_iterate f₂ i.1))) := by
        intro i
        have h2in : N₁.SameFace f₁ (N₁.t2 (N₁.t2 (N₁.faceStep^[i.1] f₁))) := by
          rw [hN₁.1.t2_t2]; exact N₁.sameFace_faceStep_iterate f₁ i.1
        have hψi : (ψ ⟨N₁.t2 (N₁.t2 (N₁.faceStep^[i.1] f₁)), h2in⟩).1 = N₂.faceStep^[i.1] f₂ := by
          have hsub : (⟨N₁.t2 (N₁.t2 (N₁.faceStep^[i.1] f₁)), h2in⟩ :
              {z : Fin N₁.F // N₁.SameFace f₁ z}) =
              ⟨N₁.faceStep^[i.1] f₁, N₁.sameFace_faceStep_iterate f₁ i.1⟩ :=
            Subtype.ext (hN₁.1.t2_t2 _)
          rw [hsub]; exact Map.faceBij_apply_false hN₁.1 hN₂.1 f₁ f₂ hL i
        have ht2 : P.t2 (inL (N₁.t2 (N₁.faceStep^[i.1] f₁))
            (hS₁.1 _ (N₁.sameFace_faceStep_iterate f₁ i.1))) =
            inR (N₂.t2 (N₂.faceStep^[i.1] f₂))
              (hS₂.1 _ (N₂.sameFace_faceStep_iterate f₂ i.1)) := by
          refine (Map.pasteFace_t2_L_in hN₁.1 hN₂.1 hL hS₂
            (N₁.t2 (N₁.faceStep^[i.1] f₁)) (hS₁.1 _ (N₁.sameFace_faceStep_iterate f₁ i.1)) h2in).trans ?_
          dsimp only [inR]
          congr 1; exact congrArg N₂.t2 hψi
        rw [← ht2]
        exact P.sameVertex_t2 _
      -- Any flag of `N₁` outside `f₁` at a vertex disjoint from `f₁` lifts `SameVertex` directly.
      have hL_sv_off : ∀ (p q : {z : Fin N₁.F // ¬ N₁.SameFace f₁ z}),
          (∀ w : Fin N₁.F, N₁.SameVertex p.1 w → ¬ N₁.SameFace f₁ w) →
          N₁.SameVertex p.1 q.1 → P.SameVertex (inL p.1 p.2) (inL q.1 q.2) := by
        intro p q hoff hsv
        have hstep : ∀ x y : Fin N₁.F, Relation.EqvGen N₁.vStep x y →
            N₁.SameVertex p.1 x →
            ∀ (hx : ¬ N₁.SameFace f₁ x) (hy : ¬ N₁.SameFace f₁ y),
              P.SameVertex (inL x hx) (inL y hy) := by
          intro x y h
          induction h with
          | refl _ => intro _ _ _; exact P.sameVertex_refl _
          | symm u v huv ih =>
            intro hpv hu hv
            exact (ih (hpv.trans (Quot.eqvGen_sound huv).symm) hv hu).symm
          | trans u v w huv hvw ih1 ih2 =>
            intro hpu hu hw
            have hv : ¬ N₁.SameFace f₁ v := hoff v (hpu.trans (Quot.eqvGen_sound huv))
            exact (ih1 hpu hu hv).trans (ih2 (hpu.trans (Quot.eqvGen_sound huv)) hv hw)
          | rel u v huv =>
            intro _ hu hv
            rcases huv with rfl | rfl
            · have hy : inL (N₁.t1 u) hv = P.t1 (inL u hu) :=
                (Map.pasteFace_t1_L hN₁.1 hN₂.1 hL hS₂ u hu).symm
              exact hy ▸ P.sameVertex_t1 _
            · have hy : inL (N₁.t2 u) hv = P.t2 (inL u hu) :=
                (Map.pasteFace_t2_L_out hN₁.1 hN₂.1 hL hS₂ u hu hv).symm
              exact hy ▸ P.sameVertex_t2 _
        exact hstep p.1 q.1 (Map.sameVertex_iff_eqvGen.mp hsv) (N₁.sameVertex_refl _) p.2 q.2
      have hR_sv_off : ∀ (p q : {z : Fin N₂.F // ¬ N₂.SameFace f₂ z}),
          (∀ w : Fin N₂.F, N₂.SameVertex p.1 w → ¬ N₂.SameFace f₂ w) →
          N₂.SameVertex p.1 q.1 → P.SameVertex (inR p.1 p.2) (inR q.1 q.2) := by
        intro p q hoff hsv
        have hstep : ∀ x y : Fin N₂.F, Relation.EqvGen N₂.vStep x y →
            N₂.SameVertex p.1 x →
            ∀ (hx : ¬ N₂.SameFace f₂ x) (hy : ¬ N₂.SameFace f₂ y),
              P.SameVertex (inR x hx) (inR y hy) := by
          intro x y h
          induction h with
          | refl _ => intro _ _ _; exact P.sameVertex_refl _
          | symm u v huv ih =>
            intro hpv hu hv
            exact (ih (hpv.trans (Quot.eqvGen_sound huv).symm) hv hu).symm
          | trans u v w huv hvw ih1 ih2 =>
            intro hpu hu hw
            have hv : ¬ N₂.SameFace f₂ v := hoff v (hpu.trans (Quot.eqvGen_sound huv))
            exact (ih1 hpu hu hv).trans (ih2 (hpu.trans (Quot.eqvGen_sound huv)) hv hw)
          | rel u v huv =>
            intro _ hu hv
            rcases huv with rfl | rfl
            · have hy : inR (N₂.t1 u) hv = P.t1 (inR u hu) :=
                (Map.pasteFace_t1_R hN₁.1 hN₂.1 hL hS₂ u hu).symm
              exact hy ▸ P.sameVertex_t1 _
            · have hy : inR (N₂.t2 u) hv = P.t2 (inR u hu) :=
                (Map.pasteFace_t2_R_out hN₁.1 hN₂.1 hL hS₂ u hu hv).symm
              exact hy ▸ P.sameVertex_t2 _
        exact hstep p.1 q.1 (Map.sameVertex_iff_eqvGen.mp hsv) (N₂.sameVertex_refl _) p.2 q.2
      -- Now prove injectivity of `M.lab` on `P`-vertices!
      intro z₁ z₂ v hz₁ hz₂
      by_cases hva : v = a
      · subst hva
        have hto : ∀ z : Fin P.F, M.lab z = some v →
            P.SameVertex z (inL (N₁.t2 f₁) (hS₁.1 f₁ (N₁.sameFace_refl f₁))) := by
          intro z hz
          rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
          · rw [hL_lab] at hz
            have h1 := simpleCorner_vStep_outside hN₁.1 hS₁ ⟨0, by omega⟩ p (hN₁.2.2 f₁ p.1 v hf₁a hz)
            exact hL_rStep p _ h1
          · rw [hR_lab] at hz
            have h2 := simpleCorner_vStep_outside hN₂.1 hS₂ ⟨0, by omega⟩ p (hN₂.2.2 f₂ p.1 v hf₂a hz)
            exact (hR_rStep p _ h2).trans (hcorner_glue ⟨0, by omega⟩).symm
        exact (hto z₁ hz₁).trans (hto z₂ hz₂).symm
      · by_cases hvb : v = b
        · subst hvb
          have hto : ∀ z : Fin P.F, M.lab z = some v →
              P.SameVertex z (inL (N₁.t2 (N₁.faceStep f₁)) (hS₁.1 _ (N₁.sameFace_faceStep_iterate f₁ 1))) := by
            intro z hz
            rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
            · rw [hL_lab] at hz
              have h1 := simpleCorner_vStep_outside hN₁.1 hS₁ ⟨1, by omega⟩ p
                (hN₁.2.2 (N₁.faceStep f₁) p.1 v hf₁b hz)
              exact hL_rStep p _ h1
            · rw [hR_lab] at hz
              have h2 := simpleCorner_vStep_outside hN₂.1 hS₂ ⟨1, by omega⟩ p
                (hN₂.2.2 (N₂.faceStep f₂) p.1 v hf₂b hz)
              exact (hR_rStep p _ h2).trans (hcorner_glue ⟨1, by omega⟩).symm
          exact (hto z₁ hz₁).trans (hto z₂ hz₂).symm
        · -- `v ∉ {a, b}`, so `v` belongs to at most one of `N₁`, `N₂` and avoids `f₁`, `f₂`!
          have hlab_f1_ab : ∀ w : Fin N₁.F, N₁.SameFace f₁ w → N₁.lab w = some a ∨ N₁.lab w = some b := by
            intro w hwf
            obtain ⟨⟨i, side⟩, hi⟩ := (Map.faceFlagsEquiv hN₁.1 f₁).surjective ⟨w, hwf⟩
            have hw : w = (Map.faceFlagsEquiv hN₁.1 f₁ (i, side)).1 := (congrArg Subtype.val hi).symm
            have hi2 : i.1 < 2 := by have := i.2; omega
            have h01 : i.1 = 0 ∨ i.1 = 1 := by omega
            cases side
            · rw [hw, Map.faceFlagsEquiv_apply_false]
              rcases h01 with h0 | h1
              · exact Or.inl (by simp [h0, hf₁a])
              · exact Or.inr (by simp [h1, hf₁b])
            · rw [hw, Map.faceFlagsEquiv_apply_true]
              have ht0 : N₁.lab (N₁.t0 (N₁.faceStep^[i.1] f₁)) = N₁.lab (N₁.faceStep (N₁.faceStep^[i.1] f₁)) := by
                unfold Map.faceStep; exact (hN₁.2.1 _).1.symm
              rw [ht0]
              rcases h01 with h0 | h1
              · exact Or.inr (by simp [h0, hf₁b])
              · have h2 : N₁.faceStep (N₁.faceStep f₁) = f₁ := by
                  have := N₁.toMap.faceStep_iterate_faceLength f₁; rwa [hfl₁] at this
                exact Or.inl (by simp [h1, h2, hf₁a])
          have hlab_f2_ab : ∀ w : Fin N₂.F, N₂.SameFace f₂ w → N₂.lab w = some a ∨ N₂.lab w = some b := by
            intro w hwf
            obtain ⟨⟨i, side⟩, hi⟩ := (Map.faceFlagsEquiv hN₂.1 f₂).surjective ⟨w, hwf⟩
            have hw : w = (Map.faceFlagsEquiv hN₂.1 f₂ (i, side)).1 := (congrArg Subtype.val hi).symm
            have hi2 : i.1 < 2 := by have := i.2; omega
            have h01 : i.1 = 0 ∨ i.1 = 1 := by omega
            cases side
            · rw [hw, Map.faceFlagsEquiv_apply_false]
              rcases h01 with h0 | h1
              · exact Or.inl (by simp [h0, hf₂a])
              · exact Or.inr (by simp [h1, hf₂b])
            · rw [hw, Map.faceFlagsEquiv_apply_true]
              have ht0 : N₂.lab (N₂.t0 (N₂.faceStep^[i.1] f₂)) = N₂.lab (N₂.faceStep (N₂.faceStep^[i.1] f₂)) := by
                unfold Map.faceStep; exact (hN₂.2.1 _).1.symm
              rw [ht0]
              rcases h01 with h0 | h1
              · exact Or.inr (by simp [h0, hf₂b])
              · have h2 : N₂.faceStep (N₂.faceStep f₂) = f₂ := by
                  have := N₂.toMap.faceStep_iterate_faceLength f₂; rwa [hfl₂] at this
                exact Or.inl (by simp [h1, h2, hf₂a])
          rcases hcases z₁ with ⟨p₁, rfl⟩ | ⟨p₁, rfl⟩ <;> rcases hcases z₂ with ⟨p₂, rfl⟩ | ⟨p₂, rfl⟩
          · rw [hL_lab] at hz₁ hz₂
            refine hL_sv_off p₁ p₂ (fun w hpw hwf => ?_) (hN₁.2.2 p₁.1 p₂.1 v hz₁ hz₂)
            have hlw := (wg_lab_of_sameVertex hN₁ hpw).symm.trans hz₁
            rcases hlab_f1_ab w hwf with h | h
            · exact hva (Option.some.inj (hlw.symm.trans h))
            · exact hvb (Option.some.inj (hlw.symm.trans h))
          · rw [hL_lab] at hz₁; rw [hR_lab] at hz₂
            rcases hinter v ((hnodesN₁ v).mp ⟨p₁.1, hz₁⟩) ((hnodesN₂ v).mp ⟨p₂.1, hz₂⟩) with h | h
            · exact absurd h hva
            · exact absurd h hvb
          · rw [hR_lab] at hz₁; rw [hL_lab] at hz₂
            rcases hinter v ((hnodesN₁ v).mp ⟨p₂.1, hz₂⟩) ((hnodesN₂ v).mp ⟨p₁.1, hz₁⟩) with h | h
            · exact absurd h hva
            · exact absurd h hvb
          · rw [hR_lab] at hz₁ hz₂
            refine hR_sv_off p₁ p₂ (fun w hpw hwf => ?_) (hN₂.2.2 p₁.1 p₂.1 v hz₁ hz₂)
            have hlw := (wg_lab_of_sameVertex hN₂ hpw).symm.trans hz₁
            rcases hlab_f2_ab w hwf with h | h
            · exact hva (Option.some.inj (hlw.symm.trans h))
            · exact hvb (Option.some.inj (hlw.symm.trans h))
  refine ⟨M, hM_valid, hχP, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨z, hz⟩
      rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rw [hL_lab] at hz; exact Or.inl ((hnodesN₁ v).mp ⟨p.1, hz⟩)
      · rw [hR_lab] at hz; exact Or.inr ((hnodesN₂ v).mp ⟨p.1, hz⟩)
    · intro hv
      rcases hv with hv1 | hv2
      · obtain ⟨z, hz⟩ := (hnodesN₁ v).mpr hv1
        by_cases hsf : N₁.SameFace f₁ z
        · exact ⟨inL (N₁.t2 z) (hS₁.1 z hsf), (hL_lab _ _).trans ((hN₁.2.1 z).2.trans hz)⟩
        · exact ⟨inL z hsf, (hL_lab _ _).trans hz⟩
      · obtain ⟨z, hz⟩ := (hnodesN₂ v).mpr hv2
        by_cases hsf : N₂.SameFace f₂ z
        · exact ⟨inR (N₂.t2 z) (hS₂.1 z hsf), (hR_lab _ _).trans ((hN₂.2.1 z).2.trans hz)⟩
        · exact ⟨inR z hsf, (hR_lab _ _).trans hz⟩
  · intro u v huv
    obtain ⟨z', hz'f, hz'u, hz'v⟩ := hadjN₁ u v huv
    refine ⟨inL z' hz'f, (hL_lab z' hz'f).trans hz'u, ?_⟩
    rw [Map.pasteFace_t0_L hN₁.1 hN₂.1 hL hS₂ z' hz'f, hL_lab]; exact hz'v
  · intro u v huv
    obtain ⟨z', hz'f, hz'u, hz'v⟩ := hadjN₂ u v huv
    refine ⟨inR z' hz'f, (hR_lab z' hz'f).trans hz'u, ?_⟩
    rw [Map.pasteFace_t0_R hN₁.1 hN₂.1 hL hS₂ z' hz'f, hR_lab]; exact hz'v

/-! ## 5. Gluing theorems for `EmbedsSphereFin` along separations of order `≤ 2` -/

/-- Relabeling a valid `NodeMap` by an injective map `f : ℕ → ℕ` preserves `IsValid` and `eulerChar`. -/
private theorem relabel_sphere_nodeMap {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {S : Finset ℕ} (f : ℕ → ℕ) (hinj : ∀ u ∈ S, ∀ v ∈ S, f u = f v → u = v) :
    ∃ M' : NodeMap, M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ u ∈ S, M.IsNode u → M'.IsNode (f u)) ∧
      (∀ w, M'.IsNode w → ∃ u ∈ S, f u = w) ∧
      (∀ u ∈ S, ∀ v ∈ S,
        (∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) →
        ∃ z' : Fin M'.F, M'.lab z' = some (f u) ∧ M'.lab (M'.t0 z') = some (f v)) := by
  classical
  let labFn (z : Fin M.F) : Option ℕ :=
    match M.lab z with
    | some u => if u ∈ S then some (f u) else none
    | none => none
  let M' : NodeMap := ⟨M.toMap, labFn⟩
  have hM' : M'.IsValid := by
    refine ⟨hM.1, fun z => ⟨by simp [M', labFn, (hM.2.1 z).1], by simp [M', labFn, (hM.2.1 z).2]⟩, ?_⟩
    intro a b w ha hb
    cases hla : M.lab a with
    | none => simp [M', labFn, hla] at ha
    | some ua =>
      cases hlb : M.lab b with
      | none => simp [M', labFn, hlb] at hb
      | some ub =>
        simp only [M', labFn, hla, hlb] at ha hb
        split_ifs at ha with hua
        split_ifs at hb with hub
        have hEq : ua = ub := hinj ua hua ub hub ((Option.some.inj ha).trans (Option.some.inj hb).symm)
        exact hM.2.2 a b ua hla (hEq ▸ hlb)
  refine ⟨M', hM', hχ, ?_, ?_, ?_⟩
  · rintro u hu ⟨z, hz⟩
    exact ⟨z, by simp [M', labFn, hz, hu]⟩
  · rintro w ⟨z, hz⟩
    cases hl : M.lab z with
    | none => simp [M', labFn, hl] at hz
    | some u =>
      simp only [M', labFn, hl] at hz
      split_ifs at hz with hu
      exact ⟨u, hu, Option.some.inj hz⟩
  · rintro u hu v hv ⟨z, h1, h2⟩
    exact ⟨z, by simp [M', labFn, h1, hu], by simp [M', labFn, h2, hv]⟩

public section

/-- **Gluing along a `0`-cut (`A₁ ∩ A₂ = ∅`):** if `K` separates across disjoint `A₁, A₂` and both
induced subgraphs (via `Fin A₁.card ≃ A₁`, `Fin A₂.card ≃ A₂`) embed in the sphere, then `K` embeds
in the sphere. -/
theorem embedsSphereFin_glue_zero {N : ℕ} {K : SimpleGraph (Fin N)}
    {A₁ A₂ : Finset (Fin N)} (hU : A₁ ∪ A₂ = Finset.univ) (hdisj : Disjoint A₁ A₂)
    (hsep : ∀ x y : Fin N, K.Adj x y → (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂))
    {e₁ : Fin A₁.card ≃ {x : Fin N // x ∈ A₁}}
    {e₂ : Fin A₂.card ≃ {x : Fin N // x ∈ A₂}}
    (h1 : EmbedsSphereFin (SimpleGraph.comap (fun i => (e₁ i).1) K))
    (h2 : EmbedsSphereFin (SimpleGraph.comap (fun i => (e₂ i).1) K)) :
    EmbedsSphereFin K := by
  obtain ⟨M₁, hM₁, hχ₁, hnodes₁, hadj₁⟩ := h1
  obtain ⟨M₂, hM₂, hχ₂, hnodes₂, hadj₂⟩ := h2
  let f₁ (k : ℕ) : ℕ := if h : k < A₁.card then (e₁ ⟨k, h⟩).1.1 else 0
  let f₂ (k : ℕ) : ℕ := if h : k < A₂.card then (e₂ ⟨k, h⟩).1.1 else 0
  obtain ⟨R₁, hR₁, hχR₁, hnodesR₁, hdomR₁, hadjR₁⟩ := relabel_sphere_nodeMap hM₁ hχ₁
    (S := Finset.range A₁.card) f₁ (fun u hu v hv heq => by
      have hu' := Finset.mem_range.mp hu; have hv' := Finset.mem_range.mp hv
      simp only [f₁, hu', hv', ↓reduceDIte] at heq
      have := e₁.injective (Subtype.ext (Fin.ext heq))
      exact congrArg Fin.val this)
  obtain ⟨R₂, hR₂, hχR₂, hnodesR₂, hdomR₂, hadjR₂⟩ := relabel_sphere_nodeMap hM₂ hχ₂
    (S := Finset.range A₂.card) f₂ (fun u hu v hv heq => by
      have hu' := Finset.mem_range.mp hu; have hv' := Finset.mem_range.mp hv
      simp only [f₂, hu', hv', ↓reduceDIte] at heq
      have := e₂.injective (Subtype.ext (Fin.ext heq))
      exact congrArg Fin.val this)
  have hRdisj : ∀ w, R₁.IsNode w → ¬ R₂.IsNode w := by
    intro w hw1 hw2
    obtain ⟨u₁, hu₁, rfl⟩ := hdomR₁ w hw1
    obtain ⟨u₂, hu₂, hEq⟩ := hdomR₂ _ hw2
    have hu₁' := Finset.mem_range.mp hu₁; have hu₂' := Finset.mem_range.mp hu₂
    simp only [f₁, f₂, hu₁', hu₂', ↓reduceDIte] at hEq
    exact Finset.disjoint_left.mp hdisj (e₁ ⟨u₁, hu₁'⟩).2 (Fin.ext hEq.symm ▸ (e₂ ⟨u₂, hu₂'⟩).2)
  obtain ⟨M, hM, hχ, hnodesM, hadjL, hadjR, _⟩ :=
    nodeMap_joinBridge hR₁ hR₂ hRdisj ⟨0, hR₁.1.F_pos⟩ ⟨0, hR₂.1.F_pos⟩
  refine ⟨M, hM, by omega, ?_, ?_⟩
  · intro u
    rw [hnodesM]
    have huU : u ∈ A₁ ∪ A₂ := hU ▸ Finset.mem_univ u
    rcases Finset.mem_union.mp huU with hu1 | hu2
    · left
      let i := e₁.symm ⟨u, hu1⟩
      have hfu : f₁ i.1 = u.1 := by
        simp only [f₁, i.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₁} => x.1.1) (e₁.apply_symm_apply ⟨u, hu1⟩)
      rw [← hfu]; exact hnodesR₁ i.1 (Finset.mem_range.mpr i.2) (hnodes₁ i)
    · right
      let i := e₂.symm ⟨u, hu2⟩
      have hfu : f₂ i.1 = u.1 := by
        simp only [f₂, i.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₂} => x.1.1) (e₂.apply_symm_apply ⟨u, hu2⟩)
      rw [← hfu]; exact hnodesR₂ i.1 (Finset.mem_range.mpr i.2) (hnodes₂ i)
  · intro u v huv
    rcases hsep u v huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
    · let iu := e₁.symm ⟨u, hu1⟩; let iv := e₁.symm ⟨v, hv1⟩
      have hfu : f₁ iu.1 = u.1 := by
        simp only [f₁, iu.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₁} => x.1.1) (e₁.apply_symm_apply ⟨u, hu1⟩)
      have hfv : f₁ iv.1 = v.1 := by
        simp only [f₁, iv.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₁} => x.1.1) (e₁.apply_symm_apply ⟨v, hv1⟩)
      have hadj' : (SimpleGraph.comap (fun i => (e₁ i).1) K).Adj iu iv := by
        show K.Adj (e₁ iu).1 (e₁ iv).1
        rw [show (e₁ iu).1 = u from congrArg Subtype.val (e₁.apply_symm_apply ⟨u, hu1⟩),
            show (e₁ iv).1 = v from congrArg Subtype.val (e₁.apply_symm_apply ⟨v, hv1⟩)]
        exact huv
      rw [← hfu, ← hfv]
      exact hadjL _ _ (hadjR₁ iu.1 (Finset.mem_range.mpr iu.2) iv.1 (Finset.mem_range.mpr iv.2) (hadj₁ iu iv hadj'))
    · let iu := e₂.symm ⟨u, hu2⟩; let iv := e₂.symm ⟨v, hv2⟩
      have hfu : f₂ iu.1 = u.1 := by
        simp only [f₂, iu.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₂} => x.1.1) (e₂.apply_symm_apply ⟨u, hu2⟩)
      have hfv : f₂ iv.1 = v.1 := by
        simp only [f₂, iv.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₂} => x.1.1) (e₂.apply_symm_apply ⟨v, hv2⟩)
      have hadj' : (SimpleGraph.comap (fun i => (e₂ i).1) K).Adj iu iv := by
        show K.Adj (e₂ iu).1 (e₂ iv).1
        rw [show (e₂ iu).1 = u from congrArg Subtype.val (e₂.apply_symm_apply ⟨u, hu2⟩),
            show (e₂ iv).1 = v from congrArg Subtype.val (e₂.apply_symm_apply ⟨v, hv2⟩)]
        exact huv
      rw [← hfu, ← hfv]
      exact hadjR _ _ (hadjR₂ iu.1 (Finset.mem_range.mpr iu.2) iv.1 (Finset.mem_range.mpr iv.2) (hadj₂ iu iv hadj'))

/-- **Gluing along a `1`-cut (`A₁ ∩ A₂ = {c}`):** joins the two sphere `NodeMap`s (with `c` in `A₂`
temporarily relabeled to `N`) by `Map.joinBridge` and contracts the bridge edge via
`NodeMap.contract_nonLoop`. -/
theorem embedsSphereFin_glue_one {N : ℕ} {K : SimpleGraph (Fin N)}
    {A₁ A₂ : Finset (Fin N)} {c : Fin N}
    (hU : A₁ ∪ A₂ = Finset.univ) (hInt : A₁ ∩ A₂ = {c})
    (hsep : ∀ x y : Fin N, K.Adj x y → (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂))
    {e₁ : Fin A₁.card ≃ {x : Fin N // x ∈ A₁}}
    {e₂ : Fin A₂.card ≃ {x : Fin N // x ∈ A₂}}
    (h1 : EmbedsSphereFin (SimpleGraph.comap (fun i => (e₁ i).1) K))
    (h2 : EmbedsSphereFin (SimpleGraph.comap (fun i => (e₂ i).1) K)) :
    EmbedsSphereFin K := by
  classical
  obtain ⟨M₁, hM₁, hχ₁, hnodes₁, hadj₁⟩ := h1
  obtain ⟨M₂, hM₂, hχ₂, hnodes₂, hadj₂⟩ := h2
  have hc1 : c ∈ A₁ := (Finset.mem_inter.mp (hInt ▸ Finset.mem_singleton_self c)).1
  have hc2 : c ∈ A₂ := (Finset.mem_inter.mp (hInt ▸ Finset.mem_singleton_self c)).2
  let f₁ (k : ℕ) : ℕ := if h : k < A₁.card then (e₁ ⟨k, h⟩).1.1 else 0
  let f₂ (k : ℕ) : ℕ :=
    if h : k < A₂.card then
      if (e₂ ⟨k, h⟩).1 = c then N else (e₂ ⟨k, h⟩).1.1
    else 0
  obtain ⟨R₁, hR₁, hχR₁, hnodesR₁, hdomR₁, hadjR₁⟩ := relabel_sphere_nodeMap hM₁ hχ₁
    (S := Finset.range A₁.card) f₁ (fun u hu v hv heq => by
      have hu' := Finset.mem_range.mp hu; have hv' := Finset.mem_range.mp hv
      simp only [f₁, hu', hv', ↓reduceDIte] at heq
      exact congrArg Fin.val (e₁.injective (Subtype.ext (Fin.ext heq))))
  obtain ⟨R₂, hR₂, hχR₂, hnodesR₂, hdomR₂, hadjR₂⟩ := relabel_sphere_nodeMap hM₂ hχ₂
    (S := Finset.range A₂.card) f₂ (fun u hu v hv heq => by
      have hu' := Finset.mem_range.mp hu; have hv' := Finset.mem_range.mp hv
      simp only [f₂, hu', hv', ↓reduceDIte] at heq
      split_ifs at heq with huc hvc hvc
      · exact congrArg Fin.val (e₂.injective (Subtype.ext (huc.trans hvc.symm)))
      · exfalso; have := (e₂ ⟨v, hv'⟩).1.2; omega
      · exfalso; have := (e₂ ⟨u, hu'⟩).1.2; omega
      · exact congrArg Fin.val (e₂.injective (Subtype.ext (Fin.ext heq))))
  have hRdisj : ∀ w, R₁.IsNode w → ¬ R₂.IsNode w := by
    intro w hw1 hw2
    obtain ⟨u₁, hu₁, rfl⟩ := hdomR₁ w hw1
    obtain ⟨u₂, hu₂, hEq⟩ := hdomR₂ _ hw2
    have hu₁' := Finset.mem_range.mp hu₁; have hu₂' := Finset.mem_range.mp hu₂
    simp only [f₁, f₂, hu₁', hu₂', ↓reduceDIte] at hEq
    split_ifs at hEq with h2c
    · have := (e₁ ⟨u₁, hu₁'⟩).1.2; omega
    · have hmem : (e₂ ⟨u₂, hu₂'⟩).1 ∈ A₁ ∩ A₂ :=
        Finset.mem_inter.mpr ⟨Fin.ext hEq ▸ (e₁ ⟨u₁, hu₁'⟩).2, (e₂ ⟨u₂, hu₂'⟩).2⟩
      rw [hInt, Finset.mem_singleton] at hmem
      exact h2c hmem
  -- Find flags at `c.1` in `R₁` and at `N` in `R₂`.
  let ic₁ := e₁.symm ⟨c, hc1⟩
  have hfc₁ : f₁ ic₁.1 = c.1 := by
    simp only [f₁, ic₁.2, ↓reduceDIte]
    exact congrArg (fun x : {x : Fin N // x ∈ A₁} => x.1.1) (e₁.apply_symm_apply ⟨c, hc1⟩)
  obtain ⟨x₁, hx₁⟩ := hfc₁ ▸ hnodesR₁ ic₁.1 (Finset.mem_range.mpr ic₁.2) (hnodes₁ ic₁)
  let ic₂ := e₂.symm ⟨c, hc2⟩
  have hfc₂ : f₂ ic₂.1 = N := by
    simp only [f₂, ic₂.2, ↓reduceDIte]
    have hEq : (e₂ ic₂).1 = c := congrArg Subtype.val (e₂.apply_symm_apply ⟨c, hc2⟩)
    simp [hEq]
  obtain ⟨x₂, hx₂⟩ := hfc₂ ▸ hnodesR₂ ic₂.1 (Finset.mem_range.mpr ic₂.2) (hnodes₂ ic₂)
  obtain ⟨J, hJ, hχJ, hnodesJ, hadjL, hadjR, zbr, hzbr1, hzbr2⟩ :=
    nodeMap_joinBridge hR₁ hR₂ hRdisj x₁ x₂
  rw [hx₁] at hzbr1; rw [hx₂] at hzbr2
  obtain ⟨M, hM, hχM, hnodesM, hadjM⟩ :=
    J.contract_nonLoop hJ (by omega) hzbr1 hzbr2 (by have := c.2; omega)
  refine ⟨M, hM, hχM, ?_, ?_⟩
  · intro u
    have huN : u.1 ≠ N := by have := u.2; omega
    refine hnodesM u.1 huN ?_
    rw [hnodesJ]
    have huU : u ∈ A₁ ∪ A₂ := hU ▸ Finset.mem_univ u
    rcases Finset.mem_union.mp huU with hu1 | hu2
    · left
      let i := e₁.symm ⟨u, hu1⟩
      have hfu : f₁ i.1 = u.1 := by
        simp only [f₁, i.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₁} => x.1.1) (e₁.apply_symm_apply ⟨u, hu1⟩)
      rw [← hfu]; exact hnodesR₁ i.1 (Finset.mem_range.mpr i.2) (hnodes₁ i)
    · by_cases huc : u = c
      · left; subst huc; exact ⟨x₁, hx₁⟩
      · right
        let i := e₂.symm ⟨u, hu2⟩
        have hfu : f₂ i.1 = u.1 := by
          simp only [f₂, i.2, ↓reduceDIte]
          have hEq : (e₂ i).1 = u := congrArg Subtype.val (e₂.apply_symm_apply ⟨u, hu2⟩)
          simp [hEq, huc]
        rw [← hfu]; exact hnodesR₂ i.1 (Finset.mem_range.mpr i.2) (hnodes₂ i)
  · intro u v huv
    have huv_ne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv.ne
    have huN : u.1 ≠ N := by have := u.2; omega
    have hvN : v.1 ≠ N := by have := v.2; omega
    rcases hsep u v huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
    · let iu := e₁.symm ⟨u, hu1⟩; let iv := e₁.symm ⟨v, hv1⟩
      have hfu : f₁ iu.1 = u.1 := by
        simp only [f₁, iu.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₁} => x.1.1) (e₁.apply_symm_apply ⟨u, hu1⟩)
      have hfv : f₁ iv.1 = v.1 := by
        simp only [f₁, iv.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₁} => x.1.1) (e₁.apply_symm_apply ⟨v, hv1⟩)
      have hadj' : (SimpleGraph.comap (fun i => (e₁ i).1) K).Adj iu iv := by
        show K.Adj (e₁ iu).1 (e₁ iv).1
        rw [show (e₁ iu).1 = u from congrArg Subtype.val (e₁.apply_symm_apply ⟨u, hu1⟩),
            show (e₁ iv).1 = v from congrArg Subtype.val (e₁.apply_symm_apply ⟨v, hv1⟩)]
        exact huv
      obtain ⟨z, hz1, hz2⟩ :=
        hadjL _ _ (hadjR₁ iu.1 (Finset.mem_range.mpr iu.2) iv.1 (Finset.mem_range.mpr iv.2) (hadj₁ iu iv hadj'))
      rw [hfu] at hz1; rw [hfv] at hz2
      exact hadjM u.1 v.1 huv_ne huN hvN ⟨z, Or.inl hz1, Or.inl hz2⟩
    · let iu := e₂.symm ⟨u, hu2⟩; let iv := e₂.symm ⟨v, hv2⟩
      have hadj' : (SimpleGraph.comap (fun i => (e₂ i).1) K).Adj iu iv := by
        show K.Adj (e₂ iu).1 (e₂ iv).1
        rw [show (e₂ iu).1 = u from congrArg Subtype.val (e₂.apply_symm_apply ⟨u, hu2⟩),
            show (e₂ iv).1 = v from congrArg Subtype.val (e₂.apply_symm_apply ⟨v, hv2⟩)]
        exact huv
      obtain ⟨z, hz1, hz2⟩ :=
        hadjR _ _ (hadjR₂ iu.1 (Finset.mem_range.mpr iu.2) iv.1 (Finset.mem_range.mpr iv.2) (hadj₂ iu iv hadj'))
      have h1 : J.lab z = some u.1 ∨ (u.1 = c.1 ∧ J.lab z = some N) := by
        have hEq : (e₂ iu).1 = u := congrArg Subtype.val (e₂.apply_symm_apply ⟨u, hu2⟩)
        by_cases huc : u = c
        · right; refine ⟨congrArg Fin.val huc, ?_⟩
          have : f₂ iu.1 = N := by simp [f₂, iu.2, hEq, huc]
          rwa [this] at hz1
        · left
          have : f₂ iu.1 = u.1 := by simp [f₂, iu.2, hEq, huc]
          rwa [this] at hz1
      have h2 : J.lab (J.t0 z) = some v.1 ∨ (v.1 = c.1 ∧ J.lab (J.t0 z) = some N) := by
        have hEq : (e₂ iv).1 = v := congrArg Subtype.val (e₂.apply_symm_apply ⟨v, hv2⟩)
        by_cases hvc : v = c
        · right; refine ⟨congrArg Fin.val hvc, ?_⟩
          have : f₂ iv.1 = N := by simp [f₂, iv.2, hEq, hvc]
          rwa [this] at hz2
        · left
          have : f₂ iv.1 = v.1 := by simp [f₂, iv.2, hEq, hvc]
          rwa [this] at hz2
      exact hadjM u.1 v.1 huv_ne huN hvN ⟨z, h1, h2⟩

/-- **Gluing along a `2`-cut (`A₁ ∩ A₂ = {a, b}`, `a ≠ b`):** if both torsos (with edge `ab` added)
embed in the sphere, then `K` embeds in the sphere via `peel_simple_bigon` + `Map.pasteFace`. -/
theorem embedsSphereFin_glue_two {N : ℕ} {K : SimpleGraph (Fin N)}
    {A₁ A₂ : Finset (Fin N)} {a b : Fin N} (hab : a ≠ b)
    (hU : A₁ ∪ A₂ = Finset.univ) (hInt : A₁ ∩ A₂ = {a, b})
    (hsep : ∀ x y : Fin N, K.Adj x y → (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂))
    {e₁ : Fin A₁.card ≃ {x : Fin N // x ∈ A₁}}
    {e₂ : Fin A₂.card ≃ {x : Fin N // x ∈ A₂}}
    {T₁ : SimpleGraph (Fin A₁.card)} {T₂ : SimpleGraph (Fin A₂.card)}
    (hT₁_edge : ∀ i j, K.Adj (e₁ i).1 (e₁ j).1 → T₁.Adj i j)
    (hT₂_edge : ∀ i j, K.Adj (e₂ i).1 (e₂ j).1 → T₂.Adj i j)
    (hT₁_ab : ∀ ia ib, (e₁ ia).1 = a → (e₁ ib).1 = b → T₁.Adj ia ib)
    (hT₂_ab : ∀ ia ib, (e₂ ia).1 = a → (e₂ ib).1 = b → T₂.Adj ia ib)
    (h1 : EmbedsSphereFin T₁) (h2 : EmbedsSphereFin T₂) :
    EmbedsSphereFin K := by
  obtain ⟨M₁, hM₁, hχ₁, hnodes₁, hadj₁⟩ := h1
  obtain ⟨M₂, hM₂, hχ₂, hnodes₂, hadj₂⟩ := h2
  have ha1 : a ∈ A₁ := (Finset.mem_inter.mp (by rw [hInt]; simp)).1
  have ha2 : a ∈ A₂ := (Finset.mem_inter.mp (by rw [hInt]; simp)).2
  have hb1 : b ∈ A₁ := (Finset.mem_inter.mp (by rw [hInt]; simp)).1
  have hb2 : b ∈ A₂ := (Finset.mem_inter.mp (by rw [hInt]; simp)).2
  let f₁ (k : ℕ) : ℕ := if h : k < A₁.card then (e₁ ⟨k, h⟩).1.1 else 0
  let f₂ (k : ℕ) : ℕ := if h : k < A₂.card then (e₂ ⟨k, h⟩).1.1 else 0
  obtain ⟨R₁, hR₁, hχR₁, hnodesR₁, hdomR₁, hadjR₁⟩ := relabel_sphere_nodeMap hM₁ hχ₁
    (S := Finset.range A₁.card) f₁ (fun u hu v hv heq => by
      have hu' := Finset.mem_range.mp hu; have hv' := Finset.mem_range.mp hv
      simp only [f₁, hu', hv', ↓reduceDIte] at heq
      exact congrArg Fin.val (e₁.injective (Subtype.ext (Fin.ext heq))))
  obtain ⟨R₂, hR₂, hχR₂, hnodesR₂, hdomR₂, hadjR₂⟩ := relabel_sphere_nodeMap hM₂ hχ₂
    (S := Finset.range A₂.card) f₂ (fun u hu v hv heq => by
      have hu' := Finset.mem_range.mp hu; have hv' := Finset.mem_range.mp hv
      simp only [f₂, hu', hv', ↓reduceDIte] at heq
      exact congrArg Fin.val (e₂.injective (Subtype.ext (Fin.ext heq))))
  have hinter : ∀ w, R₁.IsNode w → R₂.IsNode w → w = a.1 ∨ w = b.1 := by
    intro w hw1 hw2
    obtain ⟨u₁, hu₁, rfl⟩ := hdomR₁ w hw1
    obtain ⟨u₂, hu₂, hEq⟩ := hdomR₂ _ hw2
    have hu₁' := Finset.mem_range.mp hu₁; have hu₂' := Finset.mem_range.mp hu₂
    simp only [f₁, f₂, hu₁', hu₂', ↓reduceDIte] at hEq
    have hmem : (e₁ ⟨u₁, hu₁'⟩).1 ∈ A₁ ∩ A₂ :=
      Finset.mem_inter.mpr ⟨(e₁ ⟨u₁, hu₁'⟩).2, Fin.ext hEq.symm ▸ (e₂ ⟨u₂, hu₂'⟩).2⟩
    rw [hInt] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> simp [f₁, hu₁', h]
  let ia₁ := e₁.symm ⟨a, ha1⟩; let ib₁ := e₁.symm ⟨b, hb1⟩
  let ia₂ := e₂.symm ⟨a, ha2⟩; let ib₂ := e₂.symm ⟨b, hb2⟩
  have he₁a : (e₁ ia₁).1 = a := congrArg Subtype.val (e₁.apply_symm_apply ⟨a, ha1⟩)
  have he₁b : (e₁ ib₁).1 = b := congrArg Subtype.val (e₁.apply_symm_apply ⟨b, hb1⟩)
  have he₂a : (e₂ ia₂).1 = a := congrArg Subtype.val (e₂.apply_symm_apply ⟨a, ha2⟩)
  have he₂b : (e₂ ib₂).1 = b := congrArg Subtype.val (e₂.apply_symm_apply ⟨b, hb2⟩)
  obtain ⟨x₁, hx₁a, hx₁b⟩ := hadjR₁ ia₁.1 (Finset.mem_range.mpr ia₁.2) ib₁.1
    (Finset.mem_range.mpr ib₁.2) (hadj₁ ia₁ ib₁ (hT₁_ab ia₁ ib₁ he₁a he₁b))
  obtain ⟨x₂, hx₂a, hx₂b⟩ := hadjR₂ ia₂.1 (Finset.mem_range.mpr ia₂.2) ib₂.1
    (Finset.mem_range.mpr ib₂.2) (hadj₂ ia₂ ib₂ (hT₂_ab ia₂ ib₂ he₂a he₂b))
  have hfa1 : f₁ ia₁.1 = a.1 := by simp [f₁, ia₁.2, he₁a]
  have hfb1 : f₁ ib₁.1 = b.1 := by simp [f₁, ib₁.2, he₁b]
  have hfa2 : f₂ ia₂.1 = a.1 := by simp [f₂, ia₂.2, he₂a]
  have hfb2 : f₂ ib₂.1 = b.1 := by simp [f₂, ib₂.2, he₂b]
  rw [hfa1] at hx₁a; rw [hfb1] at hx₁b; rw [hfa2] at hx₂a; rw [hfb2] at hx₂b
  obtain ⟨M, hM, hχM, hnodesM, hadjL, hadjR⟩ :=
    nodeMap_glue_edge hR₁ hR₂ hχR₁ hχR₂ (Fin.val_ne_of_ne hab) hinter hx₁a hx₁b hx₂a hx₂b
  refine ⟨M, hM, hχM, ?_, ?_⟩
  · intro u
    rw [hnodesM]
    have huU : u ∈ A₁ ∪ A₂ := hU ▸ Finset.mem_univ u
    rcases Finset.mem_union.mp huU with hu1 | hu2
    · left
      let i := e₁.symm ⟨u, hu1⟩
      have hfu : f₁ i.1 = u.1 := by
        simp only [f₁, i.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₁} => x.1.1) (e₁.apply_symm_apply ⟨u, hu1⟩)
      rw [← hfu]; exact hnodesR₁ i.1 (Finset.mem_range.mpr i.2) (hnodes₁ i)
    · right
      let i := e₂.symm ⟨u, hu2⟩
      have hfu : f₂ i.1 = u.1 := by
        simp only [f₂, i.2, ↓reduceDIte]
        exact congrArg (fun x : {x : Fin N // x ∈ A₂} => x.1.1) (e₂.apply_symm_apply ⟨u, hu2⟩)
      rw [← hfu]; exact hnodesR₂ i.1 (Finset.mem_range.mpr i.2) (hnodes₂ i)
  · intro u v huv
    rcases hsep u v huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
    · let iu := e₁.symm ⟨u, hu1⟩; let iv := e₁.symm ⟨v, hv1⟩
      have heu : (e₁ iu).1 = u := congrArg Subtype.val (e₁.apply_symm_apply ⟨u, hu1⟩)
      have hev : (e₁ iv).1 = v := congrArg Subtype.val (e₁.apply_symm_apply ⟨v, hv1⟩)
      have hfu : f₁ iu.1 = u.1 := by simp [f₁, iu.2, heu]
      have hfv : f₁ iv.1 = v.1 := by simp [f₁, iv.2, hev]
      rw [← hfu, ← hfv]
      exact hadjL _ _ (hadjR₁ iu.1 (Finset.mem_range.mpr iu.2) iv.1 (Finset.mem_range.mpr iv.2)
        (hadj₁ iu iv (hT₁_edge iu iv (by rw [heu, hev]; exact huv))))
    · let iu := e₂.symm ⟨u, hu2⟩; let iv := e₂.symm ⟨v, hv2⟩
      have heu : (e₂ iu).1 = u := congrArg Subtype.val (e₂.apply_symm_apply ⟨u, hu2⟩)
      have hev : (e₂ iv).1 = v := congrArg Subtype.val (e₂.apply_symm_apply ⟨v, hv2⟩)
      have hfu : f₂ iu.1 = u.1 := by simp [f₂, iu.2, heu]
      have hfv : f₂ iv.1 = v.1 := by simp [f₂, iv.2, hev]
      rw [← hfu, ← hfv]
      exact hadjR _ _ (hadjR₂ iu.1 (Finset.mem_range.mpr iu.2) iv.1 (Finset.mem_range.mpr iv.2)
        (hadj₂ iu iv (hT₂_edge iu iv (by rw [heu, hev]; exact huv))))

end

end MinorDecomp
