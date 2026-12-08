module

public import MinorDecomp.Plane.NonAlternating
public import MinorDecomp.Society.Peel
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Sphere-map block-face and cycle-side peeling for Lemma 8.7 (Steps 4 & 6–7)

This file provides the pure combinatorial sphere-map theorems needed for Steps 4 and 6–7 of
**Lemma 8.7 (Lifting through terminal partitions)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

* `Map.face_isCycle_of_twoConnected`: in any loopless 2-connected closed sphere map with at least
  three vertices, every face boundary is a simple cycle (`Map.IsCycle`).
* `NodeMap.peel_block_face_sides`: peeling a sphere `NodeMap` to a loopless 2-connected kept block
  with at least three vertices containing `f_out` (while omitting `f_in`) yields a simple cycle
  `C_D` bounding the block face `f_D` containing `f_in`, separating `f_in` (`C_D`-side) from
  `f_out` (`t2(C_D)`-side), such that every kept edge off `C_D` lies on the `f_out`-side and every
  original face along `C_D` on the `f_in`-side contains an unkept flag.
* `NodeMap.peel_to_side_of_cycle`: peeling away all edges strictly on the opposite side of a simple
  cycle `C` keeps every face on the chosen side completely untouched and collapses the opposite
  side into a single dedicated face whose exact boundary walk is `C` (in the same cyclic order).
-/

namespace MinorDecomp

/-! ## Section 1: Faces of a loopless 2-connected sphere map are simple cycles -/

private theorem not_isBridge_of_twoConnected {M : Map} (hM : M.IsClosed)
    (hloopless : ∀ z : Fin M.F, ¬ M.SameVertex z (M.t0 z))
    (h3verts : ∀ a b : Quot M.vStep, ∃ c : Quot M.vStep, c ≠ a ∧ c ≠ b)
    (h2conn : ∀ v a b : Quot M.vStep, a ≠ v → b ≠ v →
      ∃ w : M.graph.Walk a b, ∀ u ∈ w.support, u ≠ v)
    (x : Fin M.F) : ¬ M.IsBridge x := by
  intro hbr
  let u0 : Quot M.vStep := Quot.mk M.vStep x
  let v0 : Quot M.vStep := Quot.mk M.vStep (M.t0 x)
  have huv : u0 ≠ v0 := hloopless x
  obtain ⟨c, hcu, hcv⟩ := h3verts u0 v0
  -- Walk from `u0` to `c` avoiding `v0`, and walk from `c` to `v0` avoiding `u0`:
  -- neither walk can traverse edge `x`!
  obtain ⟨w1, hw1⟩ := h2conn v0 u0 c huv hcv
  obtain ⟨w2, hw2⟩ := h2conn u0 c v0 hcu huv.symm
  have liftWalk : ∀ {a b : Quot M.vStep} (w : M.graph.Walk a b),
      (∀ s ∈ w.support, s ≠ u0) ∨ (∀ s ∈ w.support, s ≠ v0) →
      ∀ fa fb : Fin M.F, Quot.mk M.vStep fa = a → Quot.mk M.vStep fb = b →
      Relation.EqvGen (M.stepAvoidEdge x) fa fb := by
    intro a b w hav
    induction w with
    | nil =>
      intro fa fb hfa hfb
      exact Map.stepAvoidEdge_of_sameVertex (hfa.trans hfb.symm)
    | @cons p q r hpq rest ih =>
      intro fa fb hfa hfb
      obtain ⟨_, z, hz1, hz2⟩ := hM.graph_adj_iff.mp hpq
      have hnot_x : ¬ M.SameEdge x z := by
        intro hse
        have hpair : (p = u0 ∧ q = v0) ∨ (p = v0 ∧ q = u0) := by
          rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
          · exact Or.inl ⟨hz1.symm, hz2.symm⟩
          · exact Or.inr ⟨hz1.symm, hz2.symm.trans (by rw [hM.t0_t0])⟩
          · exact Or.inl ⟨hz1.symm.trans (M.sameVertex_t2 x).symm,
              hz2.symm.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm)⟩
          · exact Or.inr ⟨hz1.symm.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm),
              hz2.symm.trans (by rw [hM.t0_t0]; exact (M.sameVertex_t2 x).symm)⟩
        rcases hav with hnu | hnv
        · rcases hpair with ⟨hp, _⟩ | ⟨_, hq⟩
          · exact hnu p (by simp) hp
          · exact hnu q (by simp) hq
        · rcases hpair with ⟨_, hq⟩ | ⟨hp, _⟩
          · exact hnv q (by simp) hq
          · exact hnv p (by simp) hp
      have h1 : Relation.EqvGen (M.stepAvoidEdge x) fa z :=
        Map.stepAvoidEdge_of_sameVertex (hfa.trans hz1.symm)
      have h2 : Relation.EqvGen (M.stepAvoidEdge x) z (M.t0 z) :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_x⟩)
      have hav' : (∀ s ∈ rest.support, s ≠ u0) ∨ (∀ s ∈ rest.support, s ≠ v0) :=
        hav.imp (fun h s hs => h s (by simp [hs])) (fun h s hs => h s (by simp [hs]))
      exact Relation.EqvGen.trans _ z _ h1
        (Relation.EqvGen.trans _ (M.t0 z) _ h2 (ih hav' (M.t0 z) fb hz2 hfb))
  obtain ⟨fc, hfc⟩ := Quot.exists_rep c
  exact hbr (Relation.EqvGen.trans _ fc _
    (liftWalk w1 (Or.inr hw1) x fc rfl hfc)
    (liftWalk w2 (Or.inl hw2) fc (M.t0 x) hfc rfl))

public section

/-- Every face boundary of a loopless 2-connected closed sphere map with at least three vertices is
a simple cycle. -/
theorem Map.face_isCycle_of_twoConnected {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (hloopless : ∀ z : Fin M.F, ¬ M.SameVertex z (M.t0 z))
    (h3verts : ∀ a b : Quot M.vStep, ∃ c : Quot M.vStep, c ≠ a ∧ c ≠ b)
    (h2conn : ∀ v a b : Quot M.vStep, a ≠ v → b ≠ v →
      ∃ w : M.graph.Walk a b, ∀ u ∈ w.support, u ≠ v)
    (f : Fin M.F) :
    let L := M.faceLength f
    let C := (List.finRange L).map fun i => M.faceStep^[i.1] f
    2 ≤ L ∧
    (∀ i j : Fin L, i ≠ j → ¬ M.SameVertex (M.faceStep^[i.1] f) (M.faceStep^[j.1] f)) ∧
    M.IsCycle C := by
  intro L C
  have hLpos : 0 < L := hM.faceLength_pos f
  have hstep_ne_v : ∀ z : Fin M.F, ¬ M.SameVertex z (M.faceStep z) := fun z h => by
    have h1 : M.SameVertex (M.t0 z) (M.faceStep z) := M.sameVertex_t1 (M.t0 z)
    exact hloopless z (h.trans h1.symm)
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have hper : M.faceStep f = f := by
      have := M.faceStep_iterate_faceLength f
      simpa [L, hL1] using this
    exact hstep_ne_v f (by rw [hper]; rfl)
  have hnodup_v : ∀ i j : Fin L, i ≠ j →
      ¬ M.SameVertex (M.faceStep^[i.1] f) (M.faceStep^[j.1] f) := by
    intro i j hij hsame
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm hsame.symm (by omega)
    let x := M.faceStep^[i.1] f
    have hLx : M.faceLength x = L :=
      hM.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate f i.1)
    let k := j.1 - i.1
    have hk_pos : 0 < k := by omega
    have hk_lt : k < M.faceLength x := by rw [hLx]; omega
    have hkx : M.faceStep^[k] x = M.faceStep^[j.1] f := by
      dsimp only [x, k]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    have hsame_xk : M.SameVertex x (M.faceStep^[k] x) := by rw [hkx]; exact hsame
    have hk_gt1 : 1 < k := by
      by_contra hle
      have hk1 : k = 1 := by omega
      rw [hk1, Function.iterate_one] at hsame_xk
      exact hstep_ne_v x hsame_xk
    have hk_lt_pred : k + 1 < M.faceLength x := by
      by_contra hge
      have hnext : M.faceStep (M.faceStep^[k] x) = x := by
        rw [← Function.iterate_succ_apply' M.faceStep k x, show k.succ = M.faceLength x by omega]
        exact M.faceStep_iterate_faceLength x
      exact hstep_ne_v (M.faceStep^[k] x) (by rw [hnext]; exact hsame_xk.symm)
    let v0 : Quot M.vStep := Quot.mk M.vStep x
    let K₁ : Set (Quot M.vStep) := {v0}
    let K₂ : Set (Quot M.vStep) := {u | u ≠ v0}
    have hdisj : Disjoint K₁ K₂ := by
      rw [Set.disjoint_left]; intro u hu1 hu2; exact hu2 hu1
    have hK₁ : ∀ u ∈ K₁, ∀ v ∈ K₁, ∃ w : M.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₁ := by
      rintro u rfl v rfl
      exact ⟨.nil, fun z hz => by simp at hz; exact hz⟩
    have hK₂ : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : M.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₂ :=
      fun u hu v hv => h2conn v0 u v hu hv
    have hi1 : Quot.mk M.vStep (M.faceStep^[0] x) ∈ K₁ := rfl
    have hj1 : Quot.mk M.vStep (M.faceStep^[1] x) ∈ K₂ := fun h => hstep_ne_v x h.symm
    have hi2 : Quot.mk M.vStep (M.faceStep^[k] x) ∈ K₁ := hsame_xk.symm
    have hj2 : Quot.mk M.vStep (M.faceStep^[k + 1] x) ∈ K₂ := fun h => by
      have : M.SameVertex (M.faceStep^[k] x) (M.faceStep (M.faceStep^[k] x)) := by
        rw [← Function.iterate_succ_apply' M.faceStep k x]
        exact hsame_xk.symm.trans h.symm
      exact hstep_ne_v _ this
    exact Map.no_alternating_contacts hM hχ x hdisj hK₁ hK₂
      (by omega : 0 < 1) hk_gt1 (by omega : k < k + 1) hk_lt_pred hi1 hj1 hi2 hj2
  have hlenC : C.length = L := by simp [C]
  have hC_get : ∀ i : Fin C.length, C[i] = M.faceStep^[i.1] f := fun i => by simp [C]
  refine ⟨hL2, hnodup_v, by omega, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hC_get i, hC_get j]
    exact hnodup_v ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  · intro i j hij hse
    rw [hC_get i, hC_get j] at hse
    have hi_lt : i.1 < L := by omega
    have hj_lt : j.1 < L := by omega
    have hne_ij : (⟨i.1, hi_lt⟩ : Fin L) ≠ ⟨j.1, hj_lt⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
    rcases (M.sameEdge_iff hM).mp hse with heq | heq | heq | heq
    · exact hnodup_v ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hne_ij (by rw [heq]; rfl)
    · have hsf_t0 : M.SameFaceOrbit (M.faceStep^[i.1] f) (M.t0 (M.faceStep^[i.1] f)) := by
        rw [← heq]
        refine ⟨(j.1 + L - i.1) % L, ?_⟩
        rw [← Function.iterate_add_apply, ← M.faceStep_iterate_mod_faceLength f]
        have hmod : ((j.1 + L - i.1) % L + i.1) % L = j.1 := by
          rw [Nat.mod_add_mod, show j.1 + L - i.1 + i.1 = j.1 + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
        change M.faceStep^[((j.1 + L - i.1) % L + i.1) % L] f = M.faceStep^[j.1] f
        rw [hmod]
      exact hM.not_sameFaceOrbit_t0 _ hsf_t0
    · exact hnodup_v ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hne_ij (heq ▸ M.sameVertex_t2 _)
    · have hsf_t2 : M.SameFace (M.faceStep^[i.1] f) (M.t2 (M.faceStep^[i.1] f)) := by
        have h1 : M.SameFace (M.faceStep^[i.1] f) (M.faceStep^[j.1] f) :=
          (M.sameFace_faceStep_iterate f i.1).symm.trans (M.sameFace_faceStep_iterate f j.1)
        rw [heq] at h1
        exact h1.trans (M.sameFace_t0 _).symm
      exact not_isBridge_of_twoConnected hM hloopless h3verts h2conn _
        (Map.sameFace_t2_imp_isBridge hM hχ (x := M.faceStep^[i.1] f) hsf_t2)
  · intro i
    have hnext_get : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
        M.faceStep^[(i.1 + 1) % L] f := by
      have := hC_get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩
      simpa [Fin.getElem_fin, hlenC] using this
    rw [hC_get i, hnext_get]
    have hmod_step : M.faceStep^[(i.1 + 1) % L] f = M.faceStep (M.faceStep^[i.1] f) := by
      rw [show L = M.faceLength f from rfl, M.faceStep_iterate_mod_faceLength f (i.1 + 1),
        Function.iterate_succ_apply']
    rw [hmod_step]
    exact M.sameVertex_t1 _

end

/-! ## Section 2: Peeling a sphere `NodeMap` to a 2-connected kept block -/

private theorem reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ x y, r x y → r y x) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head (hsymm _ _ hstep) ih

private theorem walk_edges_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') : (w.copy hu hv).edges = w.edges := by
  subst hu; subst hv; rfl

/-- Helper: an `EqvGen` of a symmetric relation is a `ReflTransGen`. -/
private theorem eqvGen_to_reflTransGen {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ x y, r x y → r y x) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.ReflTransGen r a b := by
  induction h with
  | refl _ => exact .refl
  | symm _ _ _ ih => exact reflTransGen_symm hsymm ih
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ hxy => exact .single hxy

/-- Along any `EqvGen M.step` path from `a` to `b` where `keep b` holds, there exists a flag `z`
with `keep z` reachable from `a` via `faceStepOff keep` (never crossing any kept edge). -/
private theorem exists_keep_faceStepOff {M : Map} (hM : M.IsClosed) {keep : Fin M.F → Prop}
    {a b : Fin M.F} (hconn : Relation.EqvGen M.step a b) (hb : keep b) :
    ∃ z : Fin M.F, keep z ∧ Relation.EqvGen (M.faceStepOff keep) a z := by
  have hsymm : ∀ x y, M.step x y → M.step y x := by
    intro x y h
    rcases h with rfl | rfl | rfl
    · exact Or.inl (hM.t0_t0 x).symm
    · exact Or.inr (Or.inl (hM.t1_t1 x).symm)
    · exact Or.inr (Or.inr (hM.t2_t2 x).symm)
  have hrt : Relation.ReflTransGen M.step a b := eqvGen_to_reflTransGen hsymm hconn
  clear hconn
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨b, hb, .refl b⟩
  | @head x y hxy _ ih =>
    by_cases hx : keep x
    · exact ⟨x, hx, .refl x⟩
    · obtain ⟨z, hz, hrz⟩ := ih
      have hstep : M.faceStepOff keep x y := by
        rcases hxy with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨rfl, hx⟩
      exact ⟨z, hz, .trans _ y _ (.rel _ _ hstep) hrz⟩

/-- In a sphere map, the `C`-side of a face boundary cycle `C` of a single face `f` consists ONLY of
flags in `f`'s face. -/
private theorem sameFaceSide_faceBoundary_iff {M : Map} (hM : M.IsClosed) {f : Fin M.F}
    {C : List (Fin M.F)} (hC_len : C.length = M.faceLength f)
    (hC_get : ∀ i : Fin C.length, C[i] = M.faceStep^[i.1] f) (z : Fin M.F) :
    M.SameFaceSide C f z ↔ M.SameFace f z := by
  have hon_of_sf : ∀ w : Fin M.F, M.SameFace f w → M.OnCycle C w := by
    intro w hsf
    rcases (hM.sameFace_iff_orbits (x := f) (y := w)).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
    · let r := k % M.faceLength f
      have hr : r < C.length := by rw [hC_len]; exact Nat.mod_lt k (hM.faceLength_pos f)
      refine ⟨C[r]'hr, List.getElem_mem hr, ?_⟩
      have hg : C[r]'hr = M.faceStep^[r] f := by simpa [Fin.getElem_fin] using hC_get ⟨r, hr⟩
      rw [hg, show r = k % M.faceLength f from rfl, M.faceStep_iterate_mod_faceLength f k, hk]
      exact M.sameEdge_refl _
    · obtain ⟨k', hk'⟩ := hM.sameFaceOrbit_t0_iff.mp ⟨k, hk⟩
      let r := k' % M.faceLength f
      have hr : r < C.length := by rw [hC_len]; exact Nat.mod_lt k' (hM.faceLength_pos f)
      refine ⟨C[r]'hr, List.getElem_mem hr, ?_⟩
      have hg : C[r]'hr = M.faceStep^[r] f := by simpa [Fin.getElem_fin] using hC_get ⟨r, hr⟩
      rw [hg, show r = k' % M.faceLength f from rfl, M.faceStep_iterate_mod_faceLength f k', hk']
      exact (M.sameEdge_t0 w).symm
  constructor
  · intro hside
    have hinv : ∀ u v, M.faceStepOff (M.OnCycle C) u v → (M.SameFace f u ↔ M.SameFace f v) := by
      intro u v h
      rcases h with hf | ⟨rfl, hnot⟩
      · exact ⟨fun hu => hu.trans (Quot.sound hf), fun hv => hv.trans (Quot.sound hf).symm⟩
      · constructor
        · intro hu; exact (hnot (hon_of_sf u hu)).elim
        · intro hv
          obtain ⟨c, hc, hse⟩ := hon_of_sf (M.t2 u) hv
          exact (hnot ⟨c, hc, hse.trans (M.sameEdge_t2 u).symm⟩).elim
    exact (eqvGen_cls_eq (fun w => M.SameFace f w) (fun u v h => propext (hinv u v h)) hside).mp
      (M.sameFace_refl f)
  · intro hsf
    exact (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ h => Or.inl h

public section

/-- **Block-face boundary and two-sides decomposition (Lemma 8.7, Step 6):**
Peeling a valid sphere `NodeMap` `M` to a nonempty connected kept edge set `keep` whose peeled map
is loopless, 2-connected, and has at least three vertices, keeping the face `f_out` and omitting
`f_in`, yields a simple cycle `C_D` of kept flags bounding the block face containing `f_in` such
that:
1. `C_D` is a simple cycle (`M.IsCycle C_D`) of length `≥ 2`, with all edges kept;
2. `f_in` lies on the `C_D`-side (`M.SameFaceSide C_D f_in c` for all `c ∈ C_D`), while `f_out`
   lies on the `t2(C_D)`-side (`M.SameFaceSide C_D f_out (M.t2 c)` for all `c ∈ C_D`), and
   `¬ M.SameFaceSide C_D f_in f_out`;
3. every kept edge off `C_D` lies on the `f_out`-side (`M.SameFaceSide C_D f_out z`);
4. every original face of `M` along `c ∈ C_D` (on the `f_in`-side) contains an unkept flag. -/
theorem NodeMap.peel_block_face_sides {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {keep : Fin M.F → Prop} (hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b))
    {f_out f_in : Fin M.F}
    (hfout_keep : ∀ w : Fin M.F, M.SameFace f_out w → keep w)
    (hfin_not_keep : ¬ keep f_in)
    (hkeep_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)))
    (hloopless : ∀ z : Fin M.F, keep z → ¬ M.SameVertex z (M.t0 z))
    (h3verts : ∀ a b : Fin M.F, keep a → keep b →
      ∃ c : Fin M.F, keep c ∧ ¬ M.SameVertex c a ∧ ¬ M.SameVertex c b)
    (h2conn : ∀ v a b : Fin M.F, keep v → keep a → keep b →
      ¬ M.SameVertex a v → ¬ M.SameVertex b v →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        (∀ x ∈ w.support, x ≠ Quot.mk M.vStep v) ∧
        ∀ u₁ u₂, s(u₁, u₂) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u₁ ∧ Quot.mk M.vStep (M.t0 z) = u₂) ∨
           (Quot.mk M.vStep z = u₂ ∧ Quot.mk M.vStep (M.t0 z) = u₁))) :
    ∃ C_D : List (Fin M.F),
      M.toMap.IsCycle C_D ∧ 2 ≤ C_D.length ∧
      (∀ c ∈ C_D, keep c) ∧
      (∀ c ∈ C_D, M.toMap.SameFaceSide C_D f_in c) ∧
      (∀ c ∈ C_D, M.toMap.SameFaceSide C_D f_out (M.t2 c)) ∧
      ¬ M.toMap.SameFaceSide C_D f_in f_out ∧
      (∀ z : Fin M.F, keep z → ¬ M.toMap.OnCycle C_D z → M.toMap.SameFaceSide C_D f_out z) ∧
      (∀ c ∈ C_D, ∃ w : Fin M.F, M.SameFace c w ∧ ¬ keep w) := by
  have hkeep_ne : ∃ z, keep z := ⟨f_out, hfout_keep f_out (M.sameFace_refl f_out)⟩
  obtain ⟨M_blk, e, hMbv, hMbχ, _, ht0, ht2, hsv, hse, hface, hrot⟩ :=
    M.peelToConnectedSubgraph_rot hM hχ hkeep_se hkeep_ne hkeep_conn
  -- Transfer looplessness, ≥ 3 vertices, and 2-connectivity to `M_blk.toMap`.
  have hMb_loopless : ∀ z : Fin M_blk.F, ¬ M_blk.SameVertex z (M_blk.t0 z) := fun z h => by
    let hz := e.symm z
    have h1 : M_blk.SameVertex (e hz) (e (e.symm (M_blk.t0 (e hz)))) := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h
    rw [hsv, ht0] at h1
    exact hloopless hz.1 hz.2 h1
  have hMb_3verts : ∀ a b : Quot M_blk.vStep, ∃ c : Quot M_blk.vStep, c ≠ a ∧ c ≠ b := by
    intro a b
    obtain ⟨fa, rfl⟩ := Quot.exists_rep a
    obtain ⟨fb, rfl⟩ := Quot.exists_rep b
    obtain ⟨fc, hfc_k, hca, hcb⟩ := h3verts (e.symm fa).1 (e.symm fb).1 (e.symm fa).2 (e.symm fb).2
    refine ⟨Quot.mk M_blk.vStep (e ⟨fc, hfc_k⟩), ?_, ?_⟩
    · intro h; apply hca
      have h' : M_blk.SameVertex (e ⟨fc, hfc_k⟩) (e (e.symm fa)) := by
        rw [Equiv.apply_symm_apply]; exact h
      exact (hsv _ _).mp h'
    · intro h; apply hcb
      have h' : M_blk.SameVertex (e ⟨fc, hfc_k⟩) (e (e.symm fb)) := by
        rw [Equiv.apply_symm_apply]; exact h
      exact (hsv _ _).mp h'
  have hMb_2conn : ∀ v a b : Quot M_blk.vStep, a ≠ v → b ≠ v →
      ∃ w : M_blk.toMap.graph.Walk a b, ∀ u ∈ w.support, u ≠ v := by
    intro v a b hav hbv
    obtain ⟨fv, rfl⟩ := Quot.exists_rep v
    obtain ⟨fa, rfl⟩ := Quot.exists_rep a
    obtain ⟨fb, rfl⟩ := Quot.exists_rep b
    have hav' : ¬ M.SameVertex (e.symm fa).1 (e.symm fv).1 := fun h => by
      have h' := (hsv (e.symm fa) (e.symm fv)).mpr h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
      exact hav h'
    have hbv' : ¬ M.SameVertex (e.symm fb).1 (e.symm fv).1 := fun h => by
      have h' := (hsv (e.symm fb) (e.symm fv)).mpr h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
      exact hbv h'
    obtain ⟨w, hwav, hwe⟩ := h2conn (e.symm fv).1 (e.symm fa).1 (e.symm fb).1
      (e.symm fv).2 (e.symm fa).2 (e.symm fb).2 hav' hbv'
    -- Lift `w` (whose edges are all kept!) to `M_blk.toMap.graph`.
    have hlift : ∀ {p q : Quot M.vStep} (wp : M.toMap.graph.Walk p q),
        (∀ x ∈ wp.support, x ≠ Quot.mk M.vStep (e.symm fv).1) →
        (∀ u₁ u₂, s(u₁, u₂) ∈ wp.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u₁ ∧ Quot.mk M.vStep (M.t0 z) = u₂) ∨
           (Quot.mk M.vStep z = u₂ ∧ Quot.mk M.vStep (M.t0 z) = u₁))) →
        ∀ (fp fq : {z : Fin M.F // keep z}),
          Quot.mk M.vStep fp.1 = p → Quot.mk M.vStep fq.1 = q →
          ∃ wb : M_blk.toMap.graph.Walk (Quot.mk M_blk.vStep (e fp)) (Quot.mk M_blk.vStep (e fq)),
            ∀ x ∈ wb.support, x ≠ Quot.mk M_blk.vStep fv := by
      intro p q wp
      induction wp with
      | nil =>
        intro hav_w _ fp fq hfp hfq
        have hEq : Quot.mk M_blk.vStep (e fp) = Quot.mk M_blk.vStep (e fq) :=
          (hsv fp fq).mpr (hfp.trans hfq.symm)
        refine ⟨SimpleGraph.Walk.nil.copy rfl hEq, fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx
        intro hfv
        have hfv' : M_blk.SameVertex (e fp) (e (e.symm fv)) := by rw [Equiv.apply_symm_apply]; exact hfv
        have h1 : M.SameVertex fp.1 (e.symm fv).1 := (hsv fp (e.symm fv)).mp hfv'
        exact hav_w _ (by simp) (hfp.symm.trans h1)
      | @cons p1 p2 p3 hp12 rest ih =>
        intro hav_w hedg fp fq hfp hfq
        obtain ⟨z, hzk, hz_end⟩ := hedg p1 p2 (by simp)
        obtain ⟨z', hz'k, hz'1, hz'2⟩ : ∃ z' : Fin M.F, keep z' ∧
            Quot.mk M.vStep z' = p1 ∧ Quot.mk M.vStep (M.t0 z') = p2 := by
          rcases hz_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨z, hzk, h1, h2⟩
          · exact ⟨M.t0 z, (hkeep_se z (M.t0 z) (M.sameEdge_t0 z)).mp hzk, h2, by rw [hM.1.t0_t0]; exact h1⟩
        let fz : {z : Fin M.F // keep z} := ⟨z', hz'k⟩
        let fz0 : {z : Fin M.F // keep z} := ⟨M.t0 z', (hkeep_se z' (M.t0 z') (M.sameEdge_t0 z')).mp hz'k⟩
        have hadj_b : M_blk.toMap.graph.Adj (Quot.mk M_blk.vStep (e fp)) (Quot.mk M_blk.vStep (e fz0)) := by
          refine ⟨fun h => hp12.ne (hfp.symm.trans (((hsv fp fz0).mp h).trans hz'2)), e fz, Or.inl ⟨?_, ?_⟩⟩
          · exact (hsv fz fp).mpr (hz'1.trans hfp.symm)
          · have h1 : M_blk.t0 (e fz) = e fz0 := by
              apply e.symm.injective; apply Subtype.ext; rw [ht0]; simp [fz, fz0]
            rw [h1]
        obtain ⟨wb, hwb⟩ := ih (fun x hx => hav_w x (by simp [hx]))
          (fun u₁ u₂ hu => hedg u₁ u₂ (by simp [hu])) fz0 fq hz'2 hfq
        refine ⟨SimpleGraph.Walk.cons hadj_b wb, fun x hx => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · intro hfv
          have hfv' : M_blk.SameVertex (e fp) (e (e.symm fv)) := by rw [Equiv.apply_symm_apply]; exact hfv
          have h1 : M.SameVertex fp.1 (e.symm fv).1 := (hsv fp (e.symm fv)).mp hfv'
          exact hav_w _ (by simp) (hfp.symm.trans h1)
        · exact hwb x hx'
    obtain ⟨wb, hwb⟩ := hlift w hwav hwe (e.symm fa) (e.symm fb) rfl rfl
    have hefa : Quot.mk M_blk.vStep (e (e.symm fa)) = Quot.mk M_blk.vStep fa := by simp
    have hefb : Quot.mk M_blk.vStep (e (e.symm fb)) = Quot.mk M_blk.vStep fb := by simp
    exact ⟨wb.copy hefa hefb, fun u hu => by rw [SimpleGraph.Walk.support_copy] at hu; exact hwb u hu⟩
  -- Find a kept flag `z_hit` reachable from `f_in` via `faceStepOff keep`.
  obtain ⟨z_hit, hz_keep, hz_reach⟩ :=
    exists_keep_faceStepOff hM.1 (hM.1.connected f_in f_out)
      (hfout_keep f_out (M.sameFace_refl f_out))
  let f_D : Fin M_blk.F := e ⟨z_hit, hz_keep⟩
  let f_out_b : Fin M_blk.F := e ⟨f_out, hfout_keep f_out (M.sameFace_refl f_out)⟩
  obtain ⟨hL2, hnodup_b, hCb_cyc⟩ :=
    Map.face_isCycle_of_twoConnected hMbv.1 hMbχ hMb_loopless hMb_3verts hMb_2conn f_D
  let L := M_blk.faceLength f_D
  let C_b : List (Fin M_blk.F) := (List.finRange L).map fun i => M_blk.faceStep^[i.1] f_D
  let C_D : List (Fin M.F) := C_b.map fun w => (e.symm w).1
  have hCD_len : C_D.length = L := by simp [C_D, C_b]
  have hCD_get : ∀ i : Fin C_D.length, C_D[i] = (e.symm (M_blk.faceStep^[i.1] f_D)).1 := fun i => by
    simp [C_D, C_b]
  have hCD_keep : ∀ c ∈ C_D, keep c := by
    intro c hc
    simp only [C_D, List.mem_map] at hc
    obtain ⟨w, _, rfl⟩ := hc
    exact (e.symm w).2
  -- `C_D` is a simple cycle in `M.toMap`.
  have hCD_cyc : M.toMap.IsCycle C_D := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i j hij hsame
      have hi' : i.1 < C_b.length := by simpa [C_D] using i.2
      have hj' : j.1 < C_b.length := by simpa [C_D] using j.2
      have h1 : M_blk.SameVertex (C_b[i.1]'hi') (C_b[j.1]'hj') := by
        have h2 := (hsv (e.symm (C_b[i.1]'hi')) (e.symm (C_b[j.1]'hj'))).mpr (by simpa [C_D] using hsame)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2; exact h2
      exact hCb_cyc.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) h1
    · intro i j hij hsame
      have hi' : i.1 < C_b.length := by simpa [C_D] using i.2
      have hj' : j.1 < C_b.length := by simpa [C_D] using j.2
      have h1 : M_blk.SameEdge (C_b[i.1]'hi') (C_b[j.1]'hj') := by
        have h2 := (hse (e.symm (C_b[i.1]'hi')) (e.symm (C_b[j.1]'hj'))).mpr (by simpa [C_D] using hsame)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2; exact h2
      exact hCb_cyc.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) h1
    · intro i
      have hi' : i.1 < C_b.length := by simpa [C_D] using i.2
      have hnext_lt : (i.1 + 1) % C_b.length < C_b.length := Nat.mod_lt _ (by simp [C_b]; omega)
      have h1 := hCb_cyc.2.2.2 ⟨i.1, hi'⟩
      have h2 := (hsv (e.symm (M_blk.t0 (C_b[i.1]'hi'))) (e.symm (C_b[(i.1 + 1) % C_b.length]'hnext_lt))).mp
        (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h1)
      have ht0_eq : (e.symm (M_blk.t0 (C_b[i.1]'hi'))).1 = M.t0 (e.symm (C_b[i.1]'hi')).1 := by
        have := ht0 (e.symm (C_b[i.1]'hi')); simpa using this
      rw [ht0_eq] at h2
      simpa [C_D] using h2
  -- Key helper 1: `M_blk.t1` lifts to a `faceStepOff keep` chain in `M`.
  have hrot_lift : ∀ a : {z : Fin M.F // keep z},
      Relation.EqvGen (M.toMap.faceStepOff keep) a.1 (e.symm (M_blk.t1 (e a))).1 := by
    intro a
    have hex_k : ∃ k : ℕ, keep ((M.t1 ∘ M.t2)^[k] (M.t1 a.1)) := by
      -- Since `M.t1 ∘ M.t2` is bijective on `Fin M.F`, its orbit through `M.t1 a.1` contains `M.t2 a.1`
      -- (because `(M.t1 ∘ M.t2) (M.t2 a.1) = M.t1 a.1`), and `keep (M.t2 a.1)` holds!
      have hbij : Function.Bijective (M.t1 ∘ M.t2) :=
        (hM.1.t1_involutive.bijective).comp (hM.1.t2_involutive.bijective)
      let perm : Equiv.Perm (Fin M.F) := Equiv.ofBijective (M.t1 ∘ M.t2) hbij
      have hpos : 0 < orderOf perm := orderOf_pos perm
      refine ⟨orderOf perm - 1, ?_⟩
      have hiter : perm^[orderOf perm] (M.t2 a.1) = M.t2 a.1 := by
        rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
      have hstep1 : perm (M.t2 a.1) = M.t1 a.1 := by
        change M.t1 (M.t2 (M.t2 a.1)) = M.t1 a.1; rw [hM.1.t2_t2]
      have heq : (M.t1 ∘ M.t2)^[orderOf perm - 1] (M.t1 a.1) = M.t2 a.1 := by
        change perm^[orderOf perm - 1] (M.t1 a.1) = M.t2 a.1
        rw [← hstep1, ← Function.iterate_succ_apply, show (orderOf perm - 1).succ = orderOf perm by omega]
        exact hiter
      rw [heq]
      exact (hkeep_se a.1 (M.t2 a.1) (M.sameEdge_t2 a.1)).mp a.2
    classical
    let k := Nat.find hex_k
    have hk_keep : keep ((M.t1 ∘ M.t2)^[k] (M.t1 a.1)) := Nat.find_spec hex_k
    have hk_min : ∀ j < k, ¬ keep ((M.t1 ∘ M.t2)^[j] (M.t1 a.1)) := fun j hj => Nat.find_min hex_k hj
    rw [hrot a k hk_min hk_keep]
    -- Induct on `m ≤ k`: `EqvGen (faceStepOff keep) a.1 ((M.t1 ∘ M.t2)^[m] (M.t1 a.1))`.
    have hind : ∀ m ≤ k, Relation.EqvGen (M.toMap.faceStepOff keep) a.1 ((M.t1 ∘ M.t2)^[m] (M.t1 a.1)) := by
      intro m
      induction m with
      | zero => intro _; exact .rel _ _ (Or.inl (Or.inr rfl))
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hnk : ¬ keep ((M.t1 ∘ M.t2)^[m] (M.t1 a.1)) := hk_min m (by omega)
        rw [Function.iterate_succ_apply']
        exact .trans _ _ _ hprev (.trans _ _ _ (.rel _ _ (Or.inr ⟨rfl, hnk⟩)) (.rel _ _ (Or.inl (Or.inr rfl))))
    exact hind k le_rfl
  -- Key helper 2: Every `M_blk.SameFace` lifts to `EqvGen (faceStepOff keep)` (hence `SameFaceSide C_D`)!
  have hsf_lift_keep : ∀ a b : {z : Fin M.F // keep z},
      M_blk.SameFace (e a) (e b) → Relation.EqvGen (M.toMap.faceStepOff keep) a.1 b.1 := by
    intro a b hsf
    have hgen : ∀ u v : Fin M_blk.F, Relation.EqvGen M_blk.fStep u v →
        Relation.EqvGen (M.toMap.faceStepOff keep) (e.symm u).1 (e.symm v).1 := by
      intro u v h
      induction h with
      | refl x => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · have h0 := ht0 (e.symm x); simp only [Equiv.apply_symm_apply] at h0
          rw [h0]; exact .rel _ _ (Or.inl (Or.inl rfl))
        · have h1 := hrot_lift (e.symm x); simpa using h1
    have := hgen (e a) (e b) (Map.sameFace_iff_eqvGen.mp hsf)
    simpa using this
  -- Since `OnCycle C_D → keep`, `faceStepOff keep → faceStepOff (OnCycle C_D)`!
  have hon_keep : ∀ z, M.toMap.OnCycle C_D z → keep z := by
    rintro z ⟨c, hc, hse_cz⟩
    exact (hkeep_se c z hse_cz).mp (hCD_keep c hc)
  have hkeep_to_side : ∀ a b, Relation.EqvGen (M.toMap.faceStepOff keep) a b → M.toMap.SameFaceSide C_D a b :=
    fun _ _ h => h.mono fun _ _ hs => hs.imp id fun ⟨h1, h2⟩ => ⟨h1, fun hon => h2 (hon_keep _ hon)⟩
  -- Check `hCD_in`: every `c ∈ C_D` has `SameFaceSide C_D f_in c`!
  have hCD_in : ∀ c ∈ C_D, M.toMap.SameFaceSide C_D f_in c := by
    intro c hc
    simp only [C_D, C_b, List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hc
    have hsf_b : M_blk.SameFace f_D (M_blk.faceStep^[i.1] f_D) := M_blk.sameFace_faceStep_iterate f_D i.1
    have h1 := hsf_lift_keep ⟨z_hit, hz_keep⟩ (e.symm (M_blk.faceStep^[i.1] f_D)) (by simpa [f_D] using hsf_b)
    exact hkeep_to_side _ _ (Relation.EqvGen.trans _ _ _ hz_reach h1)
  -- `f_out_b` is NOT in the same face of `M_blk` as `f_D` (because `f_out` is untouched and `¬ keep f_in`).
  have hfout_ne_fD : ¬ M_blk.SameFace f_out_b f_D := by
    intro hsf
    have h1 := hsf_lift_keep ⟨f_out, hfout_keep f_out (M.sameFace_refl f_out)⟩ ⟨z_hit, hz_keep⟩ hsf
    have hreach_out_in : Relation.EqvGen (M.toMap.faceStepOff keep) f_out f_in :=
      Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hz_reach)
    -- Any `faceStepOff keep` step from `f_out` stays in `f_out` because every flag of `f_out` satisfies `keep`!
    have hinv : ∀ u v, M.toMap.faceStepOff keep u v → (M.SameFace f_out u ↔ M.SameFace f_out v) := by
      intro u v h
      rcases h with hf | ⟨rfl, hnk⟩
      · exact ⟨fun hu => hu.trans (Quot.sound hf), fun hv => hv.trans (Quot.sound hf).symm⟩
      · exact ⟨fun hu => (hnk (hfout_keep u hu)).elim,
          fun hv => (hnk ((hkeep_se u (M.t2 u) (M.sameEdge_t2 u)).mpr (hfout_keep (M.t2 u) hv))).elim⟩
    have hsf_oi : M.SameFace f_out f_in :=
      (eqvGen_cls_eq (fun w => M.SameFace f_out w) (fun u v h => propext (hinv u v h)) hreach_out_in).mp
        (M.sameFace_refl f_out)
    exact hfin_not_keep (hfout_keep f_in hsf_oi)
  -- Key helper 3: Every `M_blk.SameFaceSide C_b` lifts to `M.SameFaceSide C_D`!
  have hside_lift : ∀ a b : Fin M_blk.F,
      M_blk.toMap.SameFaceSide C_b a b → M.toMap.SameFaceSide C_D (e.symm a).1 (e.symm b).1 := by
    intro a b h
    induction h with
    | refl x => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel x y hxy =>
      rcases hxy with hf | ⟨rfl, hnot_on⟩
      · have hsf_xy : M_blk.SameFace x y := Quot.sound hf
        exact hkeep_to_side _ _ (hsf_lift_keep (e.symm x) (e.symm y) (by simpa using hsf_xy))
      · have ht2_eq : (e.symm (M_blk.t2 x)).1 = M.t2 (e.symm x).1 := by
          have := ht2 (e.symm x); simpa using this
        rw [ht2_eq]
        refine .rel _ _ (Or.inr ⟨rfl, fun hon => hnot_on ?_⟩)
        obtain ⟨c, hc, hse_c⟩ := hon
        simp only [C_D, List.mem_map] at hc
        obtain ⟨wb, hwb, rfl⟩ := hc
        exact ⟨wb, hwb, by simpa using (hse (e.symm wb) (e.symm x)).mpr hse_c⟩
  -- In `M_blk`, `cycle_two_sides` on `C_b` puts every flag NOT on `f_D` (including `f_out_b` and `M_blk.t2 C_b[i]`)
  -- on the `M_blk.t2 f_D`-side!
  obtain ⟨_, hCb_sep, hCb_cov⟩ := Map.cycle_two_sides hMbv.1 hMbχ hCb_cyc
  have hfD_mem_Cb : f_D ∈ C_b := by
    simp only [C_b, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨0, by omega⟩, rfl⟩
  have hCb_sf_iff : ∀ w : Fin M_blk.F, M_blk.toMap.SameFaceSide C_b f_D w ↔ M_blk.SameFace f_D w :=
    sameFaceSide_faceBoundary_iff hMbv.1 (by simp [C_b, L]) (fun i => by simp [C_b])
  have hfout_b_side : M_blk.toMap.SameFaceSide C_b f_out_b (M_blk.t2 f_D) := by
    rcases hCb_cov f_D hfD_mem_Cb f_out_b with h1 | h2
    · exfalso; exact hfout_ne_fD ((hCb_sf_iff f_out_b).mp h1.symm).symm
    · exact h2
  -- Check `hCD_out`: every `c ∈ C_D` has `SameFaceSide C_D f_out (M.t2 c)`!
  have hCD_out : ∀ c ∈ C_D, M.toMap.SameFaceSide C_D f_out (M.t2 c) := by
    intro c hc
    simp only [C_D, List.mem_map] at hc
    obtain ⟨wb, hwb, rfl⟩ := hc
    have hwb_sf : M_blk.SameFace f_D wb := by
      simp only [C_b, List.mem_map, List.mem_finRange, true_and] at hwb
      obtain ⟨i, rfl⟩ := hwb
      exact M_blk.sameFace_faceStep_iterate f_D i.1
    have hwb_t2_not_sf : ¬ M_blk.SameFace f_D (M_blk.t2 wb) := fun h =>
      hCb_sep wb hwb (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ ((hCb_sf_iff wb).mpr hwb_sf))
        ((hCb_sf_iff (M_blk.t2 wb)).mpr h))
    have hwb_t2_side : M_blk.toMap.SameFaceSide C_b (M_blk.t2 wb) (M_blk.t2 f_D) := by
      rcases hCb_cov f_D hfD_mem_Cb (M_blk.t2 wb) with h1 | h2
      · exact (hwb_t2_not_sf ((hCb_sf_iff _).mp h1.symm)).elim
      · exact h2
    have hl := hside_lift f_out_b (M_blk.t2 wb)
      (Relation.EqvGen.trans _ _ _ hfout_b_side (Relation.EqvGen.symm _ _ hwb_t2_side))
    have ht2_eq : (e.symm (M_blk.t2 wb)).1 = M.t2 (e.symm wb).1 := by
      have := ht2 (e.symm wb); simpa using this
    have hfout_eq : (e.symm f_out_b).1 = f_out := by simp [f_out_b]
    rw [hfout_eq, ht2_eq] at hl; exact hl
  -- Check `hCD_sep`: `¬ SameFaceSide C_D f_in f_out`.
  obtain ⟨_, hCD_two_sep, _⟩ := Map.cycle_two_sides hM.1 hχ hCD_cyc
  have hCD_sep : ¬ M.toMap.SameFaceSide C_D f_in f_out := fun h => by
    have hc0 : C_D[0]'(by omega) ∈ C_D := List.getElem_mem (by omega)
    exact hCD_two_sep _ hc0
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hCD_in _ hc0))
        (Relation.EqvGen.trans _ _ _ h (hCD_out _ hc0)))
  -- Check `hCD_keep_out`: every kept flag off `C_D` lies on the `f_out`-side!
  have hCD_keep_out : ∀ z : Fin M.F, keep z → ¬ M.toMap.OnCycle C_D z → M.toMap.SameFaceSide C_D f_out z := by
    intro z hzk hnot_on
    let zb : Fin M_blk.F := e ⟨z, hzk⟩
    have hnot_sf : ¬ M_blk.SameFace f_D zb := by
      intro hsf
      have hon_b : M_blk.toMap.OnCycle C_b zb := by
        rcases (hMbv.1.sameFace_iff_orbits (x := f_D) (y := zb)).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
        · let r := k % L
          have hr : r < C_b.length := by simp [C_b]; exact Nat.mod_lt k (hMbv.1.faceLength_pos f_D)
          refine ⟨C_b[r]'hr, List.getElem_mem hr, ?_⟩
          have hget : C_b[r]'hr = M_blk.faceStep^[k % M_blk.faceLength f_D] f_D := by
            simp [C_b, r, L]
          rw [hget, M_blk.toMap.faceStep_iterate_mod_faceLength f_D k, hk]
          exact M_blk.sameEdge_refl _
        · obtain ⟨k', hk'⟩ := hMbv.1.sameFaceOrbit_t0_iff.mp ⟨k, hk⟩
          let r := k' % L
          have hr : r < C_b.length := by simp [C_b]; exact Nat.mod_lt k' (hMbv.1.faceLength_pos f_D)
          refine ⟨C_b[r]'hr, List.getElem_mem hr, ?_⟩
          have hget : C_b[r]'hr = M_blk.faceStep^[k' % M_blk.faceLength f_D] f_D := by
            simp [C_b, r, L]
          rw [hget, M_blk.toMap.faceStep_iterate_mod_faceLength f_D k', hk']
          exact (M_blk.sameEdge_t0 zb).symm
      obtain ⟨wb, hwb, hse_wb⟩ := hon_b
      apply hnot_on
      refine ⟨(e.symm wb).1, List.mem_map.mpr ⟨wb, hwb, rfl⟩, ?_⟩
      exact (hse (e.symm wb) ⟨z, hzk⟩).mp (by simpa [zb] using hse_wb)
    have hzb_side : M_blk.toMap.SameFaceSide C_b zb (M_blk.t2 f_D) := by
      rcases hCb_cov f_D hfD_mem_Cb zb with h1 | h2
      · exact (hnot_sf ((hCb_sf_iff zb).mp h1.symm)).elim
      · exact h2
    have hl := hside_lift f_out_b zb
      (Relation.EqvGen.trans _ _ _ hfout_b_side (Relation.EqvGen.symm _ _ hzb_side))
    simpa [f_out_b, zb] using hl
  -- Check `hCD_inside_unkept`: every face of `M` along `c ∈ C_D` contains an unkept flag!
  have hCD_inside_unkept : ∀ c ∈ C_D, ∃ w : Fin M.F, M.SameFace c w ∧ ¬ keep w := by
    intro c hc
    by_contra hall
    push Not at hall
    simp only [C_D, List.mem_map] at hc
    obtain ⟨wb, hwb, rfl⟩ := hc
    have hwb_sf : M_blk.SameFace f_D wb := by
      simp only [C_b, List.mem_map, List.mem_finRange, true_and] at hwb
      obtain ⟨i, rfl⟩ := hwb
      exact M_blk.sameFace_faceStep_iterate f_D i.1
    obtain ⟨hiter_c, hfl_c, _, _⟩ := hface (e.symm wb) hall
    -- Then `M_blk.faceLength wb = M.faceLength (e.symm wb).1` and every `M.faceStep^[k] (e.symm wb).1`
    -- equals `(e.symm (M_blk.faceStep^[k] wb)).1`, so `C_D` is literally the boundary of `(e.symm wb).1`'s face!
    have hwb_fl : M_blk.faceLength wb = L := hMbv.1.faceLength_eq_of_sameFace hwb_sf
    have hM_fl : M.faceLength (e.symm wb).1 = L := by
      have := hfl_c; simp only [Equiv.apply_symm_apply] at this; omega
    -- Show `M.OnCycle C_D w` for every `w` with `M.SameFace (e.symm wb).1 w`!
    have hon_of_sf : ∀ w : Fin M.F, M.SameFace (e.symm wb).1 w → M.toMap.OnCycle C_D w := by
      intro w hsf
      have hsf_iter : ∃ k, M.faceStep^[k] (e.symm wb).1 = w ∨ M.faceStep^[k] (e.symm wb).1 = M.t0 w := by
        rcases (hM.1.sameFace_iff_orbits (x := (e.symm wb).1) (y := w)).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k, Or.inl hk⟩
        · obtain ⟨k', hk'⟩ := hM.1.sameFaceOrbit_t0_iff.mp ⟨k, hk⟩
          exact ⟨k', Or.inr hk'⟩
      obtain ⟨k, hk⟩ := hsf_iter
      have hiter_k : (e.symm (M_blk.faceStep^[k] wb)).1 = M.faceStep^[k] (e.symm wb).1 := by
        have := hiter_c k; simpa using this
      -- `M_blk.faceStep^[k] wb` is in `C_b` (same face orbit as `f_D`!).
      have horb : M_blk.SameFaceOrbit f_D (M_blk.faceStep^[k] wb) := by
        simp only [C_b, List.mem_map, List.mem_finRange, true_and] at hwb
        obtain ⟨i, rfl⟩ := hwb
        exact ⟨i.1 + k, by rw [add_comm, Function.iterate_add_apply]⟩
      obtain ⟨m, hm⟩ := horb
      let r := m % L
      have hr : r < C_b.length := by simp [C_b]; exact Nat.mod_lt m (hMbv.1.faceLength_pos f_D)
      have hmem_Cb : M_blk.faceStep^[k] wb ∈ C_b := by
        have hget : C_b[r]'hr = M_blk.faceStep^[k] wb := by
          have h0 : C_b[r]'hr = M_blk.faceStep^[m % M_blk.faceLength f_D] f_D := by
            simp [C_b, r, L]
          rw [h0, M_blk.toMap.faceStep_iterate_mod_faceLength f_D m, hm]
        rw [← hget]; exact List.getElem_mem hr
      refine ⟨(e.symm (M_blk.faceStep^[k] wb)).1, List.mem_map.mpr ⟨_, hmem_Cb, rfl⟩, ?_⟩
      rw [hiter_k]
      rcases hk with h1 | h2
      · rw [h1]; exact M.sameEdge_refl _
      · rw [h2]; exact (M.sameEdge_t0 w).symm
    -- Now `M.SameFaceSide C_D (e.symm wb).1 f_in` implies `M.SameFace (e.symm wb).1 f_in`!
    have hinv : ∀ u v, M.toMap.faceStepOff (M.toMap.OnCycle C_D) u v →
        (M.SameFace (e.symm wb).1 u ↔ M.SameFace (e.symm wb).1 v) := by
      intro u v h
      rcases h with hf | ⟨rfl, hnot⟩
      · exact ⟨fun hu => hu.trans (Quot.sound hf), fun hv => hv.trans (Quot.sound hf).symm⟩
      · exact ⟨fun hu => (hnot (hon_of_sf u hu)).elim,
          fun hv => (hnot (let ⟨c, hc, hse_c⟩ := hon_of_sf (M.t2 u) hv
            ⟨c, hc, hse_c.trans (M.sameEdge_t2 u).symm⟩)).elim⟩
    have hside_in : M.toMap.SameFaceSide C_D (e.symm wb).1 f_in :=
      (hCD_in _ (List.mem_map.mpr ⟨wb, hwb, rfl⟩)).symm
    have hsf_in : M.SameFace (e.symm wb).1 f_in :=
      (eqvGen_cls_eq (fun u => M.SameFace (e.symm wb).1 u) (fun u v h => propext (hinv u v h)) hside_in).mp
        (M.sameFace_refl _)
    exact hfin_not_keep (hall f_in hsf_in)
  exact ⟨C_D, hCD_cyc, by rw [hCD_len]; exact hL2, hCD_keep, hCD_in, hCD_out, hCD_sep,
    hCD_keep_out, hCD_inside_unkept⟩

/-! ## Section 3: Peeling the opposite side of a simple cycle into a single dedicated face -/

/-- **Cycle-side peeling (Lemma 8.7, Step 7):**
Given a valid sphere `NodeMap` `M`, a simple cycle `C` (`M.IsCycle C`), and a flag `f_side` on the
`C`-side (`∀ c ∈ C, M.SameFaceSide C f_side c`), peeling away all edges strictly on the opposite
(`t2(C)`) side produces a sphere `NodeMap` `M'` with flag bijection `e : {z // keep_side z} ≃ Fin M'.F`
such that:
1. every face of `M` on the `f_side`-side is completely untouched (`faceStep`, `faceLength`,
   `SameFace`, `AppearsAround`);
2. the opposite side collapses into a single face `f_C'` (`f_C' = e ⟨M.t2 C[0], _⟩`) whose exact
   length is `C.length` and whose `k`-th face step is `e ⟨M.t2 C[k], _⟩` (with label `M.lab C[k]`),
   distinct from every face on the `f_side`-side! -/
theorem NodeMap.peel_to_side_of_cycle {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C)
    {f_side : Fin M.F} (hf_side : ∀ c ∈ C, M.toMap.SameFaceSide C f_side c) :
    let keep : Fin M.F → Prop := fun z =>
      M.toMap.SameFaceSide C f_side z ∨ M.toMap.SameFaceSide C f_side (M.t2 z)
    ∃ (M' : NodeMap) (e : {z : Fin M.F // keep z} ≃ Fin M'.F) (f_C' : Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ z : {z : Fin M.F // keep z}, M'.lab (e z) = M.lab z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t0 (e z))).1 = M.t0 z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t2 (e z))).1 = M.t2 z.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameVertex (e a) (e b) ↔ M.SameVertex a.1 b.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameEdge (e a) (e b) ↔ M.SameEdge a.1 b.1) ∧
      M'.faceLength f_C' = C.length ∧
      (∀ i : Fin C.length,
        (e.symm (M'.faceStep^[i.1] f_C')).1 = M.t2 C[i] ∧
        M'.lab (M'.faceStep^[i.1] f_C') = M.lab C[i]) ∧
      (∀ f : Fin M.F, M.toMap.SameFaceSide C f_side f →
        ∃ hf : keep f,
          ¬ M'.SameFace f_C' (e ⟨f, hf⟩) ∧
          (∀ n : ℕ, (e.symm (M'.faceStep^[n] (e ⟨f, hf⟩))).1 = M.faceStep^[n] f) ∧
          M'.faceLength (e ⟨f, hf⟩) = M.faceLength f ∧
          (∀ w : {z : Fin M.F // keep z}, M'.SameFace (e ⟨f, hf⟩) (e w) ↔ M.SameFace f w.1) ∧
          (∀ ω : List ℕ, M.AppearsAround f ω → M'.AppearsAround (e ⟨f, hf⟩) ω)) := by
  intro keep
  obtain ⟨_, hC_sep, _⟩ := Map.cycle_two_sides hM.1 hχ hC
  have hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b) := by
    have hstep : ∀ a b, M.eStep a b → (keep a ↔ keep b) := by
      intro a b hab
      rcases hab with rfl | rfl
      · have h0 : M.toMap.SameFaceSide C a (M.t0 a) := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        have h02 : M.toMap.SameFaceSide C (M.t2 a) (M.t2 (M.t0 a)) := by
          rw [← hM.1.t0_t2]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        exact ⟨fun h => h.imp (fun h1 => Relation.EqvGen.trans _ _ _ h1 h0)
            (fun h2 => Relation.EqvGen.trans _ _ _ h2 h02),
          fun h => h.imp (fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h0))
            (fun h2 => Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ h02))⟩
      · simp only [keep, hM.1.t2_t2]; exact or_comm
    intro a b h
    exact eqvGen_cls_eq keep (fun u v huv => propext (hstep u v huv)) (Map.sameEdge_iff_eqvGen.mp h) |> Eq.to_iff
  have hC_keep : ∀ c ∈ C, keep c := fun c hc => Or.inl (hf_side c hc)
  have hkeep_ne : ∃ z, keep z := ⟨f_side, Or.inl (.refl _)⟩
  -- Connectedness of `keep`: every kept flag `z` has `SameFaceSide C f_side z` or `SameFaceSide C f_side (M.t2 z)`.
  have hkeep_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    have hreach_side : ∀ z : Fin M.F, M.toMap.SameFaceSide C f_side z →
        ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep f_side) (Quot.mk M.vStep z),
          ∀ u v, s(u, v) ∈ w.edges → ∃ e0 : Fin M.F, keep e0 ∧
            ((Quot.mk M.vStep e0 = u ∧ Quot.mk M.vStep (M.t0 e0) = v) ∨
             (Quot.mk M.vStep e0 = v ∧ Quot.mk M.vStep (M.t0 e0) = u)) := by
      intro z hz
      have hsymm : ∀ x y, M.toMap.faceStepOff (M.toMap.OnCycle C) x y →
          M.toMap.faceStepOff (M.toMap.OnCycle C) y x := by
        intro x y h
        rcases h with (rfl | rfl) | ⟨rfl, hnot⟩
        · exact Or.inl (Or.inl (hM.1.t0_t0 x).symm)
        · exact Or.inl (Or.inr (hM.1.t1_t1 x).symm)
        · exact Or.inr ⟨(hM.1.t2_t2 x).symm, fun hon => hnot (let ⟨c, hc, hse⟩ := hon
            ⟨c, hc, hse.trans (M.sameEdge_t2 x).symm⟩)⟩
      have hrt : Relation.ReflTransGen (M.toMap.faceStepOff (M.toMap.OnCycle C)) f_side z :=
        eqvGen_to_reflTransGen hsymm hz
      induction hrt with
      | refl => exact ⟨.nil, fun _ _ h => by simp at h⟩
      | @tail x y hfx hxy ih =>
        have hx_s : M.toMap.SameFaceSide C f_side x := by
          clear ih hxy
          induction hfx with
          | refl => exact .refl _
          | tail _ hstep ih' => exact Relation.EqvGen.trans _ _ _ ih' (.rel _ _ hstep)
        obtain ⟨w, hw⟩ := ih hx_s
        rcases hxy with (rfl | rfl) | ⟨rfl, _⟩
        · by_cases hne : Quot.mk M.vStep x = Quot.mk M.vStep (M.t0 x)
          · refine ⟨w.copy rfl hne, fun u v huv => ?_⟩
            rw [walk_edges_copy] at huv; exact hw u v huv
          · have hadj : M.toMap.graph.Adj (Quot.mk M.vStep x) (Quot.mk M.vStep (M.t0 x)) :=
              ⟨hne, x, Or.inl ⟨rfl, rfl⟩⟩
            refine ⟨w.append (.cons hadj .nil), fun u v huv => ?_⟩
            rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons,
              SimpleGraph.Walk.edges_nil, List.mem_singleton] at huv
            rcases huv with h1 | h2
            · exact hw u v h1
            · rw [Sym2.eq_iff] at h2
              exact ⟨x, Or.inl hx_s, h2.imp (fun ⟨ha, hb⟩ => ⟨ha.symm, hb.symm⟩)
                (fun ⟨ha, hb⟩ => ⟨hb.symm, ha.symm⟩)⟩
        · refine ⟨w.copy rfl (M.sameVertex_t1 x), fun u v huv => ?_⟩
          rw [walk_edges_copy w rfl (M.sameVertex_t1 x)] at huv; exact hw u v huv
        · refine ⟨w.copy rfl (M.sameVertex_t2 x), fun u v huv => ?_⟩
          rw [walk_edges_copy w rfl (M.sameVertex_t2 x)] at huv; exact hw u v huv
    have hto_side : ∀ z : Fin M.F, keep z →
        ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep f_side) (Quot.mk M.vStep z),
          ∀ u v, s(u, v) ∈ w.edges → ∃ e0 : Fin M.F, keep e0 ∧
            ((Quot.mk M.vStep e0 = u ∧ Quot.mk M.vStep (M.t0 e0) = v) ∨
             (Quot.mk M.vStep e0 = v ∧ Quot.mk M.vStep (M.t0 e0) = u)) := by
      intro z hz
      rcases hz with h1 | h2
      · exact hreach_side z h1
      · obtain ⟨w, hw⟩ := hreach_side (M.t2 z) h2
        refine ⟨w.copy rfl (M.sameVertex_t2 z).symm, fun u v huv => ?_⟩
        rw [walk_edges_copy] at huv; exact hw u v huv
    intro a b ha hb
    obtain ⟨wa, hwa⟩ := hto_side a ha
    obtain ⟨wb, hwb⟩ := hto_side b hb
    refine ⟨wa.reverse.append wb, fun u v huv => ?_⟩
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at huv
    rcases huv with h1 | h2
    · exact hwa u v h1
    · exact hwb u v h2
  obtain ⟨M', e, hM'v, hM'χ, hlab, ht0, ht2, hsv, hse, hface, hrot⟩ :=
    M.peelToConnectedSubgraph_rot hM hχ hkeep_se hkeep_ne hkeep_conn
  -- Every flag on the `f_side`-side is untouched (its entire face stays on the `f_side`-side!).
  have hside_face_keep : ∀ f : Fin M.F, M.toMap.SameFaceSide C f_side f →
      ∀ w : Fin M.F, M.SameFace f w → keep w := fun f hf w hfw =>
    Or.inl (Relation.EqvGen.trans _ _ _ hf
      ((Map.sameFace_iff_eqvGen.mp hfw).mono fun _ _ h => Or.inl h))
  -- Identify the collapsed face `f_C' := e ⟨M.t2 C[0], _⟩` and trace `M'.faceStep` on `e ⟨M.t2 C[i], _⟩`!
  have hC_t2_keep : ∀ i : Fin C.length, keep (M.t2 C[i]) := fun i =>
    Or.inr (by rw [hM.1.t2_t2]; exact hf_side C[i] (List.getElem_mem i.2))
  let dFlag : Fin C.length → Fin M'.F := fun i => e ⟨M.t2 C[i], hC_t2_keep i⟩
  let f_C' : Fin M'.F := dFlag ⟨0, hC.1⟩
  -- Key step: `M'.faceStep (dFlag i) = dFlag ⟨(i.1 + 1) % C.length, _⟩`!
  have hfaceStep_d : ∀ i : Fin C.length,
      M'.faceStep (dFlag i) = dFlag ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩ := by
    intro i
    let a : {z : Fin M.F // keep z} := ⟨M.t0 (M.t2 C[i]),
      (hkeep_se (M.t2 C[i]) (M.t0 (M.t2 C[i])) (M.sameEdge_t0 _)).mp (hC_t2_keep i)⟩
    have ha_eq : M'.t0 (dFlag i) = e a := by
      apply e.symm.injective; apply Subtype.ext; rw [ht0]; simp [a]
    -- Show `M'.t1 (e a) = dFlag ⟨(i.1 + 1) % C.length, _⟩`!
    -- Both `a.1` and `b := M.t2 C[(i+1)%L]` lie at the same vertex `v_{i+1}` and on the OPPOSITE side
    -- (`¬ SameFaceSide C f_side`). Every kept flag at `v_{i+1}` on the opposite side MUST be either
    -- `a.1` or `b`!
    let j : Fin C.length := ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩
    let b : {z : Fin M.F // keep z} := ⟨M.t2 C[j], hC_t2_keep j⟩
    have ha_opp : ¬ M.toMap.SameFaceSide C f_side a.1 := by
      intro h
      have h1 : M.toMap.SameFaceSide C f_side (M.t2 C[i]) :=
        Relation.EqvGen.trans _ _ _ h
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hM.1.t0_t0 _).symm)))
      exact hC_sep C[i] (List.getElem_mem i.2)
        (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (hf_side C[i] (List.getElem_mem i.2))) h1)
    -- In `M'`, let `y := e.symm (M'.t1 (e a))`.
    let y : {z : Fin M.F // keep z} := e.symm (M'.t1 (e a))
    -- 1. `y.1 ≠ a.1` (since `M'.t1` has no fixed points).
    have hy_ne_a : y.1 ≠ a.1 := fun h =>
      hM'v.1.t1_ne (e a) (by
        have hya : y = a := Subtype.ext h
        dsimp only [y] at hya
        exact e.symm.injective (hya.trans (e.symm_apply_apply a).symm))
    -- 2. `M.SameVertex a.1 y.1` (since `M'.SameVertex (e a) (M'.t1 (e a))`).
    have hy_sv : M.SameVertex a.1 y.1 :=
      (hsv a y).mp (by simpa [y] using M'.sameVertex_t1 (e a))
    -- 3. `¬ M.SameFaceSide C f_side y.1` (because rotating via `hrot` from `a.1` stays on the opposite side:
    --    every `M.t1` preserves `SameFaceSide` and every intermediate `M.t2` crosses an unkept edge, which is off `C`!).
    have hy_opp : ¬ M.toMap.SameFaceSide C f_side y.1 := by
      have hex_k : ∃ k : ℕ, keep ((M.t1 ∘ M.t2)^[k] (M.t1 a.1)) := by
        have hbij : Function.Bijective (M.t1 ∘ M.t2) :=
          (hM.1.t1_involutive.bijective).comp (hM.1.t2_involutive.bijective)
        let perm : Equiv.Perm (Fin M.F) := Equiv.ofBijective (M.t1 ∘ M.t2) hbij
        have hpos : 0 < orderOf perm := orderOf_pos perm
        refine ⟨orderOf perm - 1, ?_⟩
        have hiter : perm^[orderOf perm] (M.t2 a.1) = M.t2 a.1 := by
          rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
        have heq : (M.t1 ∘ M.t2)^[orderOf perm - 1] (M.t1 a.1) = M.t2 a.1 := by
          have h1 : perm (M.t2 a.1) = M.t1 a.1 := by
            change M.t1 (M.t2 (M.t2 a.1)) = M.t1 a.1; rw [hM.1.t2_t2]
          change perm^[orderOf perm - 1] (M.t1 a.1) = M.t2 a.1
          rw [← h1, ← Function.iterate_succ_apply, show (orderOf perm - 1).succ = orderOf perm by omega]
          exact hiter
        rw [heq]; exact (hkeep_se a.1 (M.t2 a.1) (M.sameEdge_t2 a.1)).mp a.2
      classical
      let k := Nat.find hex_k
      have hk_keep := Nat.find_spec hex_k
      have hk_min : ∀ m < k, ¬ keep ((M.t1 ∘ M.t2)^[m] (M.t1 a.1)) := fun m hm => Nat.find_min hex_k hm
      have hy_eq : y.1 = (M.t1 ∘ M.t2)^[k] (M.t1 a.1) := hrot a k hk_min hk_keep
      have hind : ∀ m ≤ k, M.toMap.SameFaceSide C a.1 ((M.t1 ∘ M.t2)^[m] (M.t1 a.1)) := by
        intro m
        induction m with
        | zero => intro _; exact .rel _ _ (Or.inl (Or.inr rfl))
        | succ m ih =>
          intro hm
          have hnk : ¬ keep ((M.t1 ∘ M.t2)^[m] (M.t1 a.1)) := hk_min m (by omega)
          have hnot_on : ¬ M.toMap.OnCycle C ((M.t1 ∘ M.t2)^[m] (M.t1 a.1)) := by
            rintro ⟨c, hc, hse_c⟩
            exact hnk ((hkeep_se c _ hse_c).mp (hC_keep c hc))
          rw [Function.iterate_succ_apply']
          exact Relation.EqvGen.trans _ _ _ (ih (by omega))
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
              (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))))
      intro hy_s
      have h_ay : M.toMap.SameFaceSide C a.1 y.1 := hy_eq ▸ hind k le_rfl
      exact ha_opp (Relation.EqvGen.trans _ _ _ hy_s (Relation.EqvGen.symm _ _ h_ay))
    -- 4. Since `keep y.1` and `¬ SameFaceSide C f_side y.1`, we MUST have `SameFaceSide C f_side (M.t2 y.1)`,
    --    which forces `M.OnCycle C y.1` (otherwise `M.t2` crosses off `C`, giving `SameFaceSide C f_side y.1`!).
    have hy_on : M.toMap.OnCycle C y.1 := by
      by_contra hnot
      rcases y.2 with h1 | h2
      · exact hy_opp h1
      · have hnot2 : ¬ M.toMap.OnCycle C (M.t2 y.1) := by
          rintro ⟨c, hc, hse_c⟩
          exact hnot ⟨c, hc, hse_c.trans (M.sameEdge_t2 y.1).symm⟩
        exact hy_opp (Relation.EqvGen.trans _ _ _ h2
          (Relation.EqvGen.rel _ _ (Or.inr ⟨(hM.1.t2_t2 y.1).symm, hnot2⟩)))
    obtain ⟨c, hc, hse_cy⟩ := hy_on
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
    have hsv_a_j : M.SameVertex a.1 C[j] := by
      have h1 : M.SameVertex (M.t0 (M.t2 C[i])) (M.t0 C[i]) := by
        rw [hM.1.t0_t2]; exact (M.sameVertex_t2 _).symm
      exact h1.trans (hC.2.2.2 i)
    -- Match all 4 flags of `C[r]` against `y.1`:
    have hy_eq_b : y.1 = b.1 := by
      rcases (M.sameEdge_iff hM.1).mp hse_cy with heq | heq | heq | heq
      · exfalso; exact hy_opp (heq ▸ hf_side C[r] (List.getElem_mem hr))
      · exfalso
        exact hy_opp (heq ▸ Relation.EqvGen.trans _ _ _ (hf_side C[r] (List.getElem_mem hr))
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
      · -- `y.1 = M.t2 C[r]`: `SameVertex C[r] C[j]` forces `r = j`!
        have hsv_rj : M.SameVertex (C[r]'hr) C[j] :=
          (M.sameVertex_t2 _).trans (heq.symm ▸ hy_sv.symm.trans hsv_a_j)
        have hr_eq : (⟨r, hr⟩ : Fin C.length) = j := by
          by_contra hne; exact hC.2.1 ⟨r, hr⟩ j hne hsv_rj
        rw [heq]; dsimp only [b]; rw [← hr_eq]; rfl
      · -- `y.1 = M.t0 (M.t2 C[r])`: `SameVertex C[(r+1)%L] C[j]` forces `(r+1)%L = j`, so `r = i`,
        -- contradicting `y.1 ≠ a.1`!
        exfalso
        let r1 : Fin C.length := ⟨(r + 1) % C.length, Nat.mod_lt _ hC.1⟩
        have hsv_r1 : M.SameVertex y.1 C[r1] := by
          rw [heq]
          have h1 : M.SameVertex (M.t0 (M.t2 (C[r]'hr))) (M.t0 (C[r]'hr)) := by
            rw [hM.1.t0_t2]; exact (M.sameVertex_t2 _).symm
          exact h1.trans (hC.2.2.2 ⟨r, hr⟩)
        have hr1_eq : r1 = j := by
          by_contra hne
          exact hC.2.1 r1 j hne (hsv_r1.symm.trans (hy_sv.symm.trans hsv_a_j))
        have hri : (⟨r, hr⟩ : Fin C.length) = i := by
          have hm : (r + 1) % C.length = (i.1 + 1) % C.length := congrArg Fin.val hr1_eq
          apply Fin.ext; dsimp only
          by_cases h1 : r + 1 < C.length <;> by_cases h2 : i.1 + 1 < C.length
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; omega
          · rw [Nat.mod_eq_of_lt h1, show i.1 + 1 = C.length by omega, Nat.mod_self] at hm; omega
          · rw [show r + 1 = C.length by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hm; omega
          · have : r + 1 = C.length := by omega
            have : i.1 + 1 = C.length := by omega
            omega
        apply hy_ne_a
        rw [heq]; dsimp only [a]; rw [← hri]; rfl
    change M'.t1 (M'.t0 (dFlag i)) = dFlag j
    rw [ha_eq]
    have : y = b := Subtype.ext hy_eq_b
    dsimp only [y] at this
    exact e.symm.injective (this.trans (e.symm_apply_apply b).symm)
  -- Iterate `hfaceStep_d`:
  have hiter_d : ∀ k : ℕ, M'.faceStep^[k] f_C' = dFlag ⟨k % C.length, Nat.mod_lt k hC.1⟩ := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.zero_mod]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hfaceStep_d]
      congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
  have hfl_fC' : M'.faceLength f_C' = C.length := by
    have hper : M'.faceStep^[C.length] f_C' = f_C' := by
      rw [hiter_d]
      exact congrArg dFlag (Fin.ext (Nat.mod_self C.length))
    have hdvd : M'.faceLength f_C' ∣ C.length :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
    have hpos : 0 < M'.faceLength f_C' := hM'v.1.faceLength_pos f_C'
    have hle : M'.faceLength f_C' ≤ C.length := Nat.le_of_dvd hC.1 hdvd
    by_contra hne
    have hlt : M'.faceLength f_C' < C.length := by omega
    have hmin : dFlag ⟨M'.faceLength f_C', hlt⟩ = f_C' := by
      have h0 : M'.faceStep^[M'.faceLength f_C'] f_C' = f_C' := M'.faceStep_iterate_faceLength f_C'
      rw [hiter_d] at h0
      exact (congrArg dFlag (Fin.ext (Nat.mod_eq_of_lt hlt).symm)).trans h0
    have h1 : M.t2 (C[M'.faceLength f_C']'hlt) = M.t2 (C[0]'hC.1) := by
      have := congrArg (fun z => (e.symm z).1) hmin
      simpa [dFlag, f_C'] using this
    have h2 := hM.1.t2_involutive.injective h1
    exact hC.2.1 ⟨M'.faceLength f_C', hlt⟩ ⟨0, hC.1⟩ (fun h => by have := Fin.mk.inj h; omega)
      (congrArg (Quot.mk M.vStep) h2)
  refine ⟨M', e, f_C', hM'v, hM'χ, hlab, ht0, ht2, hsv, hse, hfl_fC', ?_, ?_⟩
  · intro i
    rw [hiter_d i.1]
    have hmod : (⟨i.1 % C.length, Nat.mod_lt i.1 hC.1⟩ : Fin C.length) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.2)
    rw [hmod]
    refine ⟨by simp [dFlag], ?_⟩
    rw [hlab]
    exact (hM.2.1 C[i]).2
  · intro f hf
    have hfk : keep f := Or.inl hf
    obtain ⟨hiter_f, hfl_f, hsf_f, happ_f⟩ := hface ⟨f, hfk⟩ (hside_face_keep f hf)
    refine ⟨hfk, ?_, hiter_f, hfl_f, hsf_f, happ_f⟩
    intro hsame
    have hsf_M : M.SameFace f (M.t2 (C[0]'hC.1)) :=
      (hsf_f ⟨M.t2 (C[0]'hC.1), hC_t2_keep ⟨0, hC.1⟩⟩).mp hsame.symm
    have hside_opp : M.toMap.SameFaceSide C f_side (M.t2 (C[0]'hC.1)) :=
      Relation.EqvGen.trans _ _ _ hf ((Map.sameFace_iff_eqvGen.mp hsf_M).mono fun _ _ h => Or.inl h)
    exact hC_sep (C[0]'hC.1) (List.getElem_mem hC.1)
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (hf_side _ (List.getElem_mem hC.1))) hside_opp)

end

end MinorDecomp
