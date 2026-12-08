module

public import MinorDecomp.Dyn.ClosureQuery
public import MinorDecomp.Dyn.Exploration
import MinorDecomp.Wram.FastArithHook

/-!
# Blockage Search, Claims A.8 and A.10 (`[Dyn2023, §4.4, App. A.3]`)

This file formalizes claims from the proof of **Lemma 4.23** (`lem:closure-maintenance`)
from Korhonen, Majewski, Nadara, Pilipczuk, and Sokołowski, *Dynamic Treewidth*
(`arXiv:2304.01744v1`, Section 4.4 and Appendix A.3), building on
`ClosureQuery.lean` (Claim A.7 and Step 1: bottom-up DP `zetaDP`):

* **Section 1 (Downward hereditariness & Claim A.8):**
  `isCanonicalRep_of_ancestor` proves that canonical representatives of `R_{c,ℓ}` restrict to
  canonical representatives on every descendant subtree, yielding **Claim A.8** (`claim_A_8`):
  for the closure `X = lambdaVerts AT Tpref lam` produced by Step 1 and every `x ∉ Tpref`, the
  local torso `torsoFinGraph G_x (X_x ∪ adh(x))` is uniquely recovered from `reps^c(T_x)` as the
  unique maximum-vertex-count representative whose vertices lie in `X ∪ adh(x)`.
* **Section 2 (`profile` & Claim A.10):**
  `profile G VG X AT x` records all distinct pairs in `bag(x)` connected by a walk in `G[VG]`
  internally disjoint from `X`. `claim_A_10` proves the exact top-down recurrence for `profile(y)`
  from `profile(parent(y)) ∩ pairFinset (adh(y))`, `AT.edges y`, and the child torsos `H_z`.
* **Section 3 (Blockage test from `profile`):**
  `isBlockageCandidate_iff_profile` characterizes `IsBlockageCandidate` purely in terms of
  `profile(x)`, `bag(x) ∩ X` and `bag(x) \ X`; the condition on the bag is `bag(x) \ X ≠ ∅`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open Classical
open RootedTD

/-! ## Section 1: Downward Hereditariness of `IsCanonicalRep` and Claim A.8 -/

section ClaimA8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: substituting an equivalent child subset `Y'` for `Y` (via `FixBndIso Y_adh H_y H_y'`)
in `combinedSimpleGraph H_y H_z B J` induces a `FixBndIso X` on the resulting torso on
`Xset ∪ Y ∪ Z ∪ X`. -/
private lemma combined_torso_fixBndIso_left
    {B X Y_adh Z_adh : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {Xset Y Y' Z : Finset ℕ} {H_y H_y' H_z : FinGraph}
    (hX_sub : Xset ⊆ B \ X) (hX_adh : X ⊆ B)
    (hY_adh : Y_adh ⊆ B) (hZ_adh : Z_adh ⊆ B)
    (hHy_v : H_y.verts = Y ∪ Y_adh) (hHy'_v : H_y'.verts = Y' ∪ Y_adh)
    (hHz_v : H_z.verts = Z ∪ Z_adh)
    (hHy_can : H_y.IsCanonical) (hHy'_can : H_y'.IsCanonical) (hHz_can : H_z.IsCanonical)
    (hYB : Disjoint Y B) (hY'B : Disjoint Y' B) (hZB : Disjoint Z B)
    (hYZ : Disjoint Y Z) (hY'Z : Disjoint Y' Z)
    (hiso_y : FixBndIso Y_adh H_y H_y') :
    let G1 := combinedSimpleGraph H_y H_z B J
    let G2 := combinedSimpleGraph H_y' H_z B J
    let V1 := Y ∪ Z ∪ B
    let V2 := Y' ∪ Z ∪ B
    let A1 := Xset ∪ Y ∪ Z ∪ X
    let A2 := Xset ∪ Y' ∪ Z ∪ X
    FixBndIso X (torsoFinGraph G1 V1 A1) (torsoFinGraph G2 V2 A2) := by
  intro G1 G2 V1 V2 A1 A2
  obtain ⟨_, _, ey, hey_bnd, hey_adj⟩ := hiso_y
  have hY_disj_Yadh : Disjoint Y Y_adh := Disjoint.mono_right hY_adh hYB
  have hY'_disj_Yadh : Disjoint Y' Y_adh := Disjoint.mono_right hY_adh hY'B
  have hdisj_Y_rest : Disjoint Y (Z ∪ B) := Finset.disjoint_union_right.mpr ⟨hYZ, hYB⟩
  have hdisj_Y'_rest : Disjoint Y' (Z ∪ B) := Finset.disjoint_union_right.mpr ⟨hY'Z, hY'B⟩
  -- `ey` restricts to a bijection `Y ≃ Y'` (since it fixes `Y_adh` pointwise).
  have hey_Y : ∀ v (hv : v ∈ Y), (ey ⟨v, hHy_v ▸ Finset.mem_union_left _ hv⟩).1 ∈ Y' := by
    intro v hv
    have hm : (ey ⟨v, hHy_v ▸ Finset.mem_union_left _ hv⟩).1 ∈ Y' ∪ Y_adh :=
      hHy'_v ▸ (ey ⟨v, hHy_v ▸ Finset.mem_union_left _ hv⟩).2
    rcases Finset.mem_union.mp hm with h | h
    · exact h
    · exfalso
      let w := (ey ⟨v, hHy_v ▸ Finset.mem_union_left _ hv⟩).1
      have hw1 : w ∈ H_y.verts := by rw [hHy_v]; exact Finset.mem_union_right _ h
      have hfix := hey_bnd w h hw1
      have hinj := ey.injective (Subtype.ext hfix.symm)
      have hv_eq : v = w := congrArg Subtype.val hinj
      exact Finset.disjoint_left.mp hY_disj_Yadh hv (hv_eq ▸ h)
  have heys_Y : ∀ v (hv : v ∈ Y'), (ey.symm ⟨v, hHy'_v ▸ Finset.mem_union_left _ hv⟩).1 ∈ Y := by
    intro v hv
    have hm : (ey.symm ⟨v, hHy'_v ▸ Finset.mem_union_left _ hv⟩).1 ∈ Y ∪ Y_adh :=
      hHy_v ▸ (ey.symm ⟨v, hHy'_v ▸ Finset.mem_union_left _ hv⟩).2
    rcases Finset.mem_union.mp hm with h | h
    · exact h
    · exfalso
      have hfix := hey_bnd _ h (ey.symm ⟨v, hHy'_v ▸ Finset.mem_union_left _ hv⟩).2
      have h1 : (ey (ey.symm ⟨v, hHy'_v ▸ Finset.mem_union_left _ hv⟩)).1 =
          (ey.symm ⟨v, hHy'_v ▸ Finset.mem_union_left _ hv⟩).1 := hfix
      simp only [Equiv.apply_symm_apply] at h1
      exact Finset.disjoint_left.mp hY'_disj_Yadh hv (h1 ▸ h)
  -- Build an ambient bijection `f : V1 ≃ V2` acting as `ey` on `Y` and `id` on `Z ∪ B`.
  let fFun : V1 → V2 := fun u =>
    if hu : u.1 ∈ Y then
      ⟨(ey ⟨u.1, hHy_v ▸ Finset.mem_union_left _ hu⟩).1,
        Finset.mem_union_left _ (Finset.mem_union_left _ (hey_Y u.1 hu))⟩
    else
      ⟨u.1, by
        have hm := u.2
        simp only [V1, V2, Finset.mem_union] at hm ⊢
        tauto⟩
  let gFun : V2 → V1 := fun u =>
    if hu : u.1 ∈ Y' then
      ⟨(ey.symm ⟨u.1, hHy'_v ▸ Finset.mem_union_left _ hu⟩).1,
        Finset.mem_union_left _ (Finset.mem_union_left _ (heys_Y u.1 hu))⟩
    else
      ⟨u.1, by
        have hm := u.2
        simp only [V1, V2, Finset.mem_union] at hm ⊢
        tauto⟩
  have hfg_left : Function.LeftInverse gFun fFun := by
    intro u; apply Subtype.ext
    dsimp only [fFun, gFun]
    by_cases h1 : u.1 ∈ Y
    · simp only [h1, ↓reduceDIte, hey_Y u.1 h1]
      exact congrArg Subtype.val (ey.symm_apply_apply ⟨u.1, hHy_v ▸ Finset.mem_union_left _ h1⟩)
    · have huZB : u.1 ∈ Z ∪ B := by have hm := u.2; simp only [V1, Finset.mem_union] at hm ⊢; tauto
      have h2 : u.1 ∉ Y' := Finset.disjoint_right.mp hdisj_Y'_rest huZB
      simp only [h1, h2, ↓reduceDIte]
  have hfg_right : Function.RightInverse gFun fFun := by
    intro u; apply Subtype.ext
    dsimp only [fFun, gFun]
    by_cases h1 : u.1 ∈ Y'
    · simp only [h1, ↓reduceDIte, heys_Y u.1 h1]
      exact congrArg Subtype.val (ey.apply_symm_apply ⟨u.1, hHy'_v ▸ Finset.mem_union_left _ h1⟩)
    · have huZB : u.1 ∈ Z ∪ B := by have hm := u.2; simp only [V2, Finset.mem_union] at hm ⊢; tauto
      have h2 : u.1 ∉ Y := Finset.disjoint_right.mp hdisj_Y_rest huZB
      simp only [h1, h2, ↓reduceDIte]
  let f : V1 ≃ V2 := ⟨fFun, gFun, hfg_left, hfg_right⟩
  -- `f` preserves `A1 ↔ A2` and fixes `Z ∪ B` (hence `X`, `Y_adh`, `Z_adh`).
  have hf_id_ZB : ∀ (u : V1), u.1 ∈ Z ∪ B → (f u).1 = u.1 := by
    intro u hu
    have hnY : u.1 ∉ Y := Finset.disjoint_right.mp hdisj_Y_rest hu
    dsimp only [f, fFun]; simp [hnY]
  have hf_A_iff : ∀ u : V1, u.1 ∈ A1 ↔ (f u).1 ∈ A2 := by
    intro u
    by_cases huY : u.1 ∈ Y
    · have hfu : (f u).1 ∈ Y' := by dsimp only [f, fFun]; simp [huY, hey_Y u.1 huY]
      constructor
      · intro _; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hfu))
      · intro _; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ huY))
    · have hfu : (f u).1 = u.1 := by dsimp only [f, fFun]; simp [huY]
      have hnY' : u.1 ∉ Y' := by
        have hm := u.2; have huZB : u.1 ∈ Z ∪ B := by simp only [V1, Finset.mem_union] at hm ⊢; tauto
        exact Finset.disjoint_right.mp hdisj_Y'_rest huZB
      rw [hfu]
      simp only [A1, A2, Finset.mem_union, huY, hnY', false_or, or_false]
  -- `f` is a graph isomorphism `G1[V1] ≃g G2[V2]`.
  have hf_adj : ∀ u v : V1, G1.Adj u.1 v.1 ↔ G2.Adj (f u).1 (f v).1 := by
    intro u v
    have hneq_iff : u.1 ≠ v.1 ↔ (f u).1 ≠ (f v).1 :=
      ⟨fun h heq => h (congrArg Subtype.val (f.injective (Subtype.ext heq))),
       fun h heq => h (congrArg (fun x : V1 => (f x).1) (Subtype.ext heq))⟩
    have hf_ey : ∀ (w : V1) (hw : w.1 ∈ H_y.verts),
        (f w).1 = (ey ⟨w.1, hw⟩).1 := by
      intro w hw
      have hw' := hw; rw [hHy_v, Finset.mem_union] at hw'
      rcases hw' with hwY | hwA
      · dsimp only [f, fFun]; simp [hwY]
      · rw [hf_id_ZB w (Finset.mem_union_right _ (hY_adh hwA)), hey_bnd w.1 hwA hw]
    have hHy_iff : s(u.1, v.1) ∈ H_y.edges ↔ s((f u).1, (f v).1) ∈ H_y'.edges := by
      constructor
      · intro he
        obtain ⟨hnd, hend⟩ := hHy_can _ he
        have hne : u.1 ≠ v.1 := by simpa [Sym2.mk_isDiag_iff] using hnd
        have huH : u.1 ∈ H_y.verts := hend u.1 (by simp)
        have hvH : v.1 ∈ H_y.verts := hend v.1 (by simp)
        have hadj' := (hey_adj ⟨u.1, huH⟩ ⟨v.1, hvH⟩).mp ⟨hne, huH, hvH, he⟩
        rw [hf_ey u huH, hf_ey v hvH]
        exact hadj'.2.2.2
      · intro he
        obtain ⟨hnd, hend⟩ := hHy'_can _ he
        have hne' : (f u).1 ≠ (f v).1 := by simpa [Sym2.mk_isDiag_iff] using hnd
        have huH' : (f u).1 ∈ H_y'.verts := hend (f u).1 (by simp)
        have hvH' : (f v).1 ∈ H_y'.verts := hend (f v).1 (by simp)
        have huH : u.1 ∈ H_y.verts := by
          rw [hHy'_v, Finset.mem_union] at huH'
          rcases huH' with h | h
          · by_cases huY : u.1 ∈ Y
            · exact hHy_v ▸ Finset.mem_union_left _ huY
            · exfalso
              have hfu : (f u).1 = u.1 := by dsimp only [f, fFun]; simp [huY]
              have hm := u.2; have huZB : u.1 ∈ Z ∪ B := by simp only [V1, Finset.mem_union] at hm ⊢; tauto
              exact Finset.disjoint_left.mp hdisj_Y'_rest (hfu ▸ h) huZB
          · by_cases huY : u.1 ∈ Y
            · exact hHy_v ▸ Finset.mem_union_left _ huY
            · have hfu : (f u).1 = u.1 := by dsimp only [f, fFun]; simp [huY]
              exact hHy_v ▸ Finset.mem_union_right _ (hfu ▸ h)
        have hvH : v.1 ∈ H_y.verts := by
          rw [hHy'_v, Finset.mem_union] at hvH'
          rcases hvH' with h | h
          · by_cases hvY : v.1 ∈ Y
            · exact hHy_v ▸ Finset.mem_union_left _ hvY
            · exfalso
              have hfv : (f v).1 = v.1 := by dsimp only [f, fFun]; simp [hvY]
              have hm := v.2; have hvZB : v.1 ∈ Z ∪ B := by simp only [V1, Finset.mem_union] at hm ⊢; tauto
              exact Finset.disjoint_left.mp hdisj_Y'_rest (hfv ▸ h) hvZB
          · by_cases hvY : v.1 ∈ Y
            · exact hHy_v ▸ Finset.mem_union_left _ hvY
            · have hfv : (f v).1 = v.1 := by dsimp only [f, fFun]; simp [hvY]
              exact hHy_v ▸ Finset.mem_union_right _ (hfv ▸ h)
        have he1 : H_y'.toSimpleGraph.Adj (ey ⟨u.1, huH⟩).1 (ey ⟨v.1, hvH⟩).1 := by
          rw [← hf_ey u huH, ← hf_ey v hvH]; exact ⟨hne', huH', hvH', he⟩
        exact ((hey_adj ⟨u.1, huH⟩ ⟨v.1, hvH⟩).mpr he1).2.2.2
    have hZB_eq : ∀ (w : V1), w.1 ∈ Z ∪ B ∨ (f w).1 ∈ Z ∪ B → (f w).1 = w.1 := by
      intro w hw
      rcases hw with h | h
      · exact hf_id_ZB w h
      · by_cases hwY : w.1 ∈ Y
        · exfalso
          have hfw : (f w).1 ∈ Y' := by dsimp only [f, fFun]; simp [hwY, hey_Y w.1 hwY]
          exact Finset.disjoint_left.mp hdisj_Y'_rest hfw h
        · dsimp only [f, fFun]; simp [hwY]
    have hHz_iff : s(u.1, v.1) ∈ H_z.edges ↔ s((f u).1, (f v).1) ∈ H_z.edges := by
      constructor
      · intro he
        obtain ⟨_, hend⟩ := hHz_can _ he
        have huZB : u.1 ∈ Z ∪ B := by
          have hm := hend u.1 (by simp); rw [hHz_v, Finset.mem_union] at hm
          rcases hm with h | h; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ (hZ_adh h)
        have hvZB : v.1 ∈ Z ∪ B := by
          have hm := hend v.1 (by simp); rw [hHz_v, Finset.mem_union] at hm
          rcases hm with h | h; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ (hZ_adh h)
        rw [hf_id_ZB u huZB, hf_id_ZB v hvZB]; exact he
      · intro he
        obtain ⟨_, hend⟩ := hHz_can _ he
        have huZB : (f u).1 ∈ Z ∪ B := by
          have hm := hend (f u).1 (by simp); rw [hHz_v, Finset.mem_union] at hm
          rcases hm with h | h; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ (hZ_adh h)
        have hvZB : (f v).1 ∈ Z ∪ B := by
          have hm := hend (f v).1 (by simp); rw [hHz_v, Finset.mem_union] at hm
          rcases hm with h | h; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ (hZ_adh h)
        rw [hZB_eq u (Or.inr huZB), hZB_eq v (Or.inr hvZB)] at he; exact he
    have hJ_iff : (u.1 ∈ B ∧ v.1 ∈ B ∧ s(u.1, v.1) ∈ J) ↔
        ((f u).1 ∈ B ∧ (f v).1 ∈ B ∧ s((f u).1, (f v).1) ∈ J) := by
      constructor
      · rintro ⟨huB, hvB, hJ⟩
        rw [hf_id_ZB u (Finset.mem_union_right _ huB), hf_id_ZB v (Finset.mem_union_right _ hvB)]
        exact ⟨huB, hvB, hJ⟩
      · rintro ⟨huB, hvB, hJ⟩
        have heq_u := hZB_eq u (Or.inr (Finset.mem_union_right _ huB))
        have heq_v := hZB_eq v (Or.inr (Finset.mem_union_right _ hvB))
        rw [heq_u] at huB; rw [heq_v] at hvB; rw [heq_u, heq_v] at hJ
        exact ⟨huB, hvB, hJ⟩
    have hHy_adj_iff : H_y.toSimpleGraph.Adj u.1 v.1 ↔ H_y'.toSimpleGraph.Adj (f u).1 (f v).1 := by
      constructor
      · intro h
        have he' := hHy_iff.mp h.2.2.2
        obtain ⟨hnd, hend⟩ := hHy'_can _ he'
        exact ⟨by simpa [Sym2.mk_isDiag_iff] using hnd, hend _ (by simp), hend _ (by simp), he'⟩
      · intro h
        have he := hHy_iff.mpr h.2.2.2
        obtain ⟨hnd, hend⟩ := hHy_can _ he
        exact ⟨by simpa [Sym2.mk_isDiag_iff] using hnd, hend _ (by simp), hend _ (by simp), he⟩
    have hHz_adj_iff : H_z.toSimpleGraph.Adj u.1 v.1 ↔ H_z.toSimpleGraph.Adj (f u).1 (f v).1 := by
      constructor
      · intro h
        have he' := hHz_iff.mp h.2.2.2
        obtain ⟨hnd, hend⟩ := hHz_can _ he'
        exact ⟨by simpa [Sym2.mk_isDiag_iff] using hnd, hend _ (by simp), hend _ (by simp), he'⟩
      · intro h
        have he := hHz_iff.mpr h.2.2.2
        obtain ⟨hnd, hend⟩ := hHz_can _ he
        exact ⟨by simpa [Sym2.mk_isDiag_iff] using hnd, hend _ (by simp), hend _ (by simp), he⟩
    dsimp only [G1, G2, combinedSimpleGraph]
    rw [hHy_adj_iff, hHz_adj_iff, hneq_iff, hJ_iff]
  -- Restrict `f` to `A1 ≃ A2` and transport walks internally disjoint from `A1`/`A2`.
  have hA1_sub : A1 ⊆ V1 := by
    intro w hw; simp only [A1, V1, Finset.mem_union] at hw ⊢
    rcases hw with ((hwX | hwY) | hwZ) | hwA
    · exact Or.inr (Finset.mem_sdiff.mp (hX_sub hwX)).1
    · exact Or.inl (Or.inl hwY)
    · exact Or.inl (Or.inr hwZ)
    · exact Or.inr (hX_adh hwA)
  have hA2_sub : A2 ⊆ V2 := by
    intro w hw; simp only [A2, V2, Finset.mem_union] at hw ⊢
    rcases hw with ((hwX | hwY) | hwZ) | hwA
    · exact Or.inr (Finset.mem_sdiff.mp (hX_sub hwX)).1
    · exact Or.inl (Or.inl hwY)
    · exact Or.inl (Or.inr hwZ)
    · exact Or.inr (hX_adh hwA)
  let eA : (torsoFinGraph G1 V1 A1).verts ≃ (torsoFinGraph G2 V2 A2).verts := {
    toFun := fun u => ⟨(f ⟨u.1, hA1_sub u.2⟩).1, (hf_A_iff ⟨u.1, hA1_sub u.2⟩).mp u.2⟩
    invFun := fun u => ⟨(f.symm ⟨u.1, hA2_sub u.2⟩).1, by
      have := (hf_A_iff (f.symm ⟨u.1, hA2_sub u.2⟩)).mpr
      simp only [Equiv.apply_symm_apply] at this
      exact this u.2⟩
    left_inv := fun u => Subtype.ext (by
      change (f.symm ⟨(f ⟨u.1, hA1_sub u.2⟩).1, _⟩).1 = u.1
      exact congrArg Subtype.val (f.symm_apply_apply ⟨u.1, hA1_sub u.2⟩))
    right_inv := fun u => Subtype.ext (by
      change (f ⟨(f.symm ⟨u.1, hA2_sub u.2⟩).1, _⟩).1 = u.1
      exact congrArg Subtype.val (f.apply_symm_apply ⟨u.1, hA2_sub u.2⟩))
  }
  refine ⟨Finset.subset_union_right, Finset.subset_union_right, eA, ?_, ?_⟩
  · intro x hx _
    exact hf_id_ZB ⟨x, hA1_sub (Finset.mem_union_right _ hx)⟩ (Finset.mem_union_right _ (hX_adh hx))
  · intro u v
    -- Clean 10-line walk map directly on `G1.induce V1`!
    have hind_mem : ∀ {G' : SimpleGraph ℕ} {S : Finset ℕ} {s t : ℕ} (r : G'.Walk s t)
        (hr : ∀ w ∈ r.support, w ∈ S) (x : S), x ∈ (r.induce (S : Set ℕ) hr).support → x.1 ∈ r.support := by
      intro G' S s t r hr x hx
      induction r with
      | nil => simp only [SimpleGraph.Walk.induce, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx ⊢; exact congrArg Subtype.val hx
      | cons _ rest ih =>
        simp only [SimpleGraph.Walk.induce, SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'; exact Or.inl rfl; exact Or.inr (ih _ hx')
    have hwalk_fwd : ∀ {a b : V1} (p : G1.Walk a.1 b.1),
        (∀ w ∈ p.support, w ∈ V1) →
        ∃ q : G2.Walk (f a).1 (f b).1, ∀ w ∈ q.support, ∃ w' ∈ p.support, ∃ hw' : w' ∈ V1, w = (f ⟨w', hw'⟩).1 := by
      intro a b p hpV
      let p' : (G1.induce (V1 : Set ℕ)).Walk a b :=
        p.induce (V1 : Set ℕ) (fun w hw => hpV w hw)
      let hom : (G1.induce (V1 : Set ℕ)) →g G2 :=
        { toFun := fun x => (f x).1, map_rel' := @fun x y h => (hf_adj x y).mp h }
      refine ⟨p'.map hom, fun w hw => ?_⟩
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨x.1, hind_mem p hpV x hx, x.2, rfl⟩
    have hwalk_bwd : ∀ {a b : V2} (p : G2.Walk a.1 b.1),
        (∀ w ∈ p.support, w ∈ V2) →
        ∃ q : G1.Walk (f.symm a).1 (f.symm b).1, ∀ w ∈ q.support, ∃ w' ∈ p.support, ∃ hw' : w' ∈ V2, w = (f.symm ⟨w', hw'⟩).1 := by
      intro a b p hpV
      let p' : (G2.induce (V2 : Set ℕ)).Walk a b :=
        p.induce (V2 : Set ℕ) (fun w hw => hpV w hw)
      let hom : (G2.induce (V2 : Set ℕ)) →g G1 :=
        { toFun := fun x => (f.symm x).1,
          map_rel' := @fun x y h => (hf_adj (f.symm x) (f.symm y)).mpr (by simpa using h) }
      refine ⟨p'.map hom, fun w hw => ?_⟩
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨x.1, hind_mem p hpV x hx, x.2, rfl⟩
    rw [torsoFinGraph_toSimpleGraph, torsoFinGraph_toSimpleGraph]
    simp only [torso]
    constructor
    · rintro ⟨hne, _, _, p, hpV, hpA⟩
      obtain ⟨q, hq⟩ := hwalk_fwd (a := ⟨u.1, hA1_sub u.2⟩) (b := ⟨v.1, hA1_sub v.2⟩) p hpV
      refine ⟨fun heq => hne (congrArg Subtype.val (eA.injective (Subtype.ext heq))), (eA u).2, (eA v).2, q, ?_, ?_⟩
      · intro w hw; obtain ⟨w', _, hw', rfl⟩ := hq w hw; exact (f ⟨w', hw'⟩).2
      · intro w hw hwA
        obtain ⟨w', hw'p, hw'V, rfl⟩ := hq w hw
        have hw'A1 : w' ∈ A1 := (hf_A_iff ⟨w', hw'V⟩).mpr hwA
        rcases hpA w' hw'p hw'A1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rintro ⟨hne, _, _, p, hpV, hpA⟩
      obtain ⟨q, hq⟩ := hwalk_bwd (a := f ⟨u.1, hA1_sub u.2⟩) (b := f ⟨v.1, hA1_sub v.2⟩) p hpV
      have hu_eq : (f.symm (f ⟨u.1, hA1_sub u.2⟩)).1 = u.1 := by simp
      have hv_eq : (f.symm (f ⟨v.1, hA1_sub v.2⟩)).1 = v.1 := by simp
      let q' : G1.Walk u.1 v.1 := q.copy hu_eq hv_eq
      refine ⟨fun heq => hne (congrArg (fun x => (eA x).1) (Subtype.ext heq)), u.2, v.2, q', ?_, ?_⟩
      · intro w hw
        rw [SimpleGraph.Walk.support_copy] at hw
        obtain ⟨w', _, hw', rfl⟩ := hq w hw; exact (f.symm ⟨w', hw'⟩).2
      · intro w hw hwA
        rw [SimpleGraph.Walk.support_copy] at hw
        obtain ⟨w', hw'p, hw'V, rfl⟩ := hq w hw
        have hw'A2 : w' ∈ A2 := by
          have := (hf_A_iff (f.symm ⟨w', hw'V⟩)).mp hwA
          simpa using this
        rcases hpA w' hw'p hw'A2 with h | h
        · left; have : (⟨w', hw'V⟩ : V2) = f ⟨u.1, hA1_sub u.2⟩ := Subtype.ext h
          rw [this]; exact hu_eq
        · right; have : (⟨w', hw'V⟩ : V2) = f ⟨v.1, hA1_sub v.2⟩ := Subtype.ext h
          rw [this]; exact hv_eq

/-- Downward hereditariness of `IsCanonicalRep` to a child of a node in a binary `BoundariedTD`. -/
theorem isCanonicalRep_child {c : ℕ} {BG : BoundariedGraph}
    (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary)
    {x y : V} (hpy : BT.tree.parent y = some x) {W : Finset ℕ}
    (hcan : IsCanonicalRep c (BT.inducedBG hBT x) (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) W) :
    IsCanonicalRep c (BT.inducedBG hBT y) (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y)
      (W ∩ BT.bComponent y) := by
  have hind_sdiff : ∀ u : V, (BT.inducedBG hBT u).verts \ (BT.inducedBG hBT u).bnd = BT.bComponent u := fun _ => rfl
  have hadh_sub_par : ∀ {c' : V}, BT.tree.parent c' = some x → BT.bAdhesion c' ⊆ BT.bag x := by
    intro c' hpc'; unfold BoundariedTD.bAdhesion; rw [hpc']; exact Finset.inter_subset_right
  have hcmp_disj_par : ∀ {c' : V}, BT.tree.parent c' = some x → Disjoint (BT.bComponent c') (BT.bag x) := by
    intro c' hpc'
    rw [Finset.disjoint_left]; intro u huc hux
    obtain ⟨hu_sub, hu_nadh⟩ := Finset.mem_sdiff.mp huc
    obtain ⟨w, hw, huw⟩ := (BT.mem_bags_iff).mp hu_sub
    have hnot : ¬ BT.tree.Ancestor c' x := fun h => by
      have h1 := BT.tree.depth_le_of_ancestor h; have h2 := BT.tree.depth_eq_succ_of_parent hpc'; omega
    have huc' : u ∈ BT.bag c' := BT.toRootedTD.mem_bag_of_ancestor_between hBT.1.1 huw hux ((BT.tree.mem_subtree_iff).mp hw) hnot
    exact hu_nadh (by unfold BoundariedTD.bAdhesion; rw [hpc']; exact Finset.mem_inter.mpr ⟨huc', hux⟩)
  have hcmp_disj_sib : ∀ {c₁ c₂ : V}, BT.tree.parent c₁ = some x → BT.tree.parent c₂ = some x → c₁ ≠ c₂ →
      Disjoint (BT.bComponent c₁) (BT.bComponent c₂) := by
    intro c₁ c₂ hp1 hp2 hne12
    rw [Finset.disjoint_left]; intro u hu1 hu2
    obtain ⟨hu1s, hu1na⟩ := Finset.mem_sdiff.mp hu1
    obtain ⟨hu2s, _⟩ := Finset.mem_sdiff.mp hu2
    obtain ⟨w₁, hw₁, huw₁⟩ := (BT.mem_bags_iff).mp hu1s
    obtain ⟨w₂, hw₂, huw₂⟩ := (BT.mem_bags_iff).mp hu2s
    have hnot12 : ¬ BT.tree.Ancestor c₁ w₂ := fun h => by
      rcases BT.tree.ancestor_total h ((BT.tree.mem_subtree_iff).mp hw₂) with h' | h'
      · have := BT.tree.depth_eq_succ_of_parent hp1; have := BT.tree.depth_eq_succ_of_parent hp2
        exact hne12 (BT.tree.eq_of_ancestor_of_depth_eq h' (by omega))
      · have := BT.tree.depth_eq_succ_of_parent hp1; have := BT.tree.depth_eq_succ_of_parent hp2
        exact hne12 (BT.tree.eq_of_ancestor_of_depth_eq h' (by omega)).symm
    have huc1 : u ∈ BT.bag c₁ := BT.toRootedTD.mem_bag_of_ancestor_between hBT.1.1 huw₁ huw₂ ((BT.tree.mem_subtree_iff).mp hw₁) hnot12
    have huVG : u ∈ BG.verts := hBT.1.1.1 w₁ huw₁
    have htw1 := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 huVG huw₁
    have htw2 := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 huVG huw₂
    have htx : BT.tree.Ancestor (BT.toRootedTD.topNode hBT.1.1 huVG) x := by
      have h1 := BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hp1) ((BT.tree.mem_subtree_iff).mp hw₁)
      rcases BT.tree.ancestor_total htw1 h1 with ht | hx_t
      · exact ht
      · -- `x ⪯ topNode u ⪯ w₁` and `topNode u ⪯ w₂` ⇒ `topNode u = x` (otherwise `topNode u` is in both `subtree c₁` and `subtree c₂`)!
        by_cases hteq : BT.toRootedTD.topNode hBT.1.1 huVG = x
        · exact hteq ▸ BT.tree.ancestor_refl x
        · exfalso
          obtain ⟨d, hd_ch, hd_t⟩ := BT.tree.exists_child_anc_of_strict hx_t (Ne.symm hteq)
          have hpd := (BT.tree.mem_children_iff).mp hd_ch
          have hd_w1 := BT.tree.ancestor_trans hd_t htw1
          have hd_w2 := BT.tree.ancestor_trans hd_t htw2
          have hd1 : d = c₁ := by
            rcases BT.tree.ancestor_total hd_w1 ((BT.tree.mem_subtree_iff).mp hw₁) with h' | h'
            · have := BT.tree.depth_eq_succ_of_parent hpd; have := BT.tree.depth_eq_succ_of_parent hp1
              exact BT.tree.eq_of_ancestor_of_depth_eq h' (by omega)
            · have := BT.tree.depth_eq_succ_of_parent hpd; have := BT.tree.depth_eq_succ_of_parent hp1
              exact (BT.tree.eq_of_ancestor_of_depth_eq h' (by omega)).symm
          have hd2 : d = c₂ := by
            rcases BT.tree.ancestor_total hd_w2 ((BT.tree.mem_subtree_iff).mp hw₂) with h' | h'
            · have := BT.tree.depth_eq_succ_of_parent hpd; have := BT.tree.depth_eq_succ_of_parent hp2
              exact BT.tree.eq_of_ancestor_of_depth_eq h' (by omega)
            · have := BT.tree.depth_eq_succ_of_parent hpd; have := BT.tree.depth_eq_succ_of_parent hp2
              exact (BT.tree.eq_of_ancestor_of_depth_eq h' (by omega)).symm
          exact hne12 (hd1.symm.trans hd2)
    have hux : u ∈ BT.bag x := by
      by_cases htx_eq : x = BT.toRootedTD.topNode hBT.1.1 huVG
      · exact htx_eq ▸ BT.toRootedTD.topNode_mem_bag hBT.1.1 huVG
      · have hnot' : ¬ BT.tree.Ancestor x (BT.toRootedTD.topNode hBT.1.1 huVG) := fun h => htx_eq (BT.tree.ancestor_antisymm h htx)
        exact BT.toRootedTD.mem_bag_of_ancestor_between hBT.1.1 huc1 (BT.toRootedTD.topNode_mem_bag hBT.1.1 huVG)
          (BT.tree.ancestor_of_parent hp1) hnot'
    exact Finset.disjoint_left.mp (hcmp_disj_par hp1) hu1 hux
  have hcmp_sub_par : ∀ {c' : V}, BT.tree.parent c' = some x → BT.bComponent c' ⊆ BT.bComponent x := by
    intro c' hpc' u huc'
    obtain ⟨hu_sub, _⟩ := Finset.mem_sdiff.mp huc'
    obtain ⟨w, hw, huw⟩ := (BT.mem_bags_iff).mp hu_sub
    have hu_xsub : u ∈ BT.bags (BT.tree.subtree x) :=
      (BT.mem_bags_iff).mpr ⟨w, (BT.tree.mem_subtree_iff).mpr (BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpc') ((BT.tree.mem_subtree_iff).mp hw)), huw⟩
    have hu_nadhx : u ∉ BT.bAdhesion x := fun hadhx =>
      Finset.disjoint_left.mp (hcmp_disj_par hpc') huc' (BT.bAdhesion_subset_bag hBT x hadhx)
    exact Finset.mem_sdiff.mpr ⟨hu_xsub, hu_nadhx⟩
  have hcmp_part : BT.bComponent x = (BT.bag x \ BT.bAdhesion x) ∪ (BT.tree.children x).biUnion BT.bComponent := by
    ext u; constructor
    · intro hux
      by_cases hub : u ∈ BT.bag x
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hub, (Finset.mem_sdiff.mp hux).2⟩)
      · apply Finset.mem_union_right
        obtain ⟨w, hw, huw⟩ := (BT.mem_bags_iff).mp (Finset.mem_sdiff.mp hux).1
        have hne_wx : x ≠ w := fun h => hub (h ▸ huw)
        obtain ⟨c', hc', hc'w⟩ := BT.tree.exists_child_anc_of_strict ((BT.tree.mem_subtree_iff).mp hw) hne_wx
        refine Finset.mem_biUnion.mpr ⟨c', hc', Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨w, (BT.tree.mem_subtree_iff).mpr hc'w, huw⟩, fun hadh => ?_⟩⟩
        exact hub (hadh_sub_par ((BT.tree.mem_children_iff).mp hc') hadh)
    · intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · obtain ⟨hub, hna⟩ := Finset.mem_sdiff.mp h1
        exact Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨x, BT.tree.self_mem_subtree x, hub⟩, hna⟩
      · obtain ⟨c', hc', huc'⟩ := Finset.mem_biUnion.mp h2
        exact hcmp_sub_par ((BT.tree.mem_children_iff).mp hc') huc'
  have hy_ch : y ∈ BT.tree.children x := (BT.tree.mem_children_iff).mpr hpy
  have hY_sub : W ∩ BT.bComponent y ⊆ (BT.inducedBG hBT y).verts \ (BT.inducedBG hBT y).bnd :=
    by rw [hind_sdiff y]; exact Finset.inter_subset_right
  have hY_card : (W ∩ BT.bComponent y).card ≤ c :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hcan.2.1
  have hW_cmp : W ⊆ BT.bComponent x := by
    have := hcan.1; rwa [hind_sdiff x] at this
  have hAdh_y_sub : BT.bAdhesion y ⊆ BT.bag x := hadh_sub_par hpy
  have hcmpy_disj_bag : Disjoint (BT.bComponent y) (BT.bag x) := hcmp_disj_par hpy
  rcases BT.tree.binary_children_cases hbin x with h0 | ⟨y', h1⟩ | ⟨y', z', hne', h2⟩
  · rw [h0] at hy_ch; exact absurd hy_ch (Finset.notMem_empty _)
  · have hy_eq : y = y' := Finset.mem_singleton.mp (h1 ▸ hy_ch)
    subst hy_eq
    have hcmp_x : BT.bComponent x = (BT.bag x \ BT.bAdhesion x) ∪ BT.bComponent y := by
      rw [hcmp_part, h1, Finset.singleton_biUnion]
    let Xset := W ∩ (BT.bag x \ BT.bAdhesion x)
    let Y := W ∩ BT.bComponent y
    have hX_sub : Xset ⊆ BT.bag x \ BT.bAdhesion x := Finset.inter_subset_right
    have hY_cmp : Y ⊆ BT.bComponent y := Finset.inter_subset_right
    have hdXY : Disjoint Xset Y := Finset.disjoint_left.mpr fun u huX huY =>
      Finset.disjoint_left.mp hcmpy_disj_bag (hY_cmp huY) (Finset.mem_sdiff.mp (hX_sub huX)).1
    have hW_eq : W = Xset ∪ Y := by
      ext u; simp only [Xset, Y, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro huW
        rcases Finset.mem_union.mp (hcmp_x ▸ hW_cmp huW) with h | h
        · exact Or.inl ⟨huW, h⟩
        · exact Or.inr ⟨huW, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdepth_split : ∀ {A B : Finset ℕ}, A ⊆ BT.bag x \ BT.bAdhesion x → B ⊆ BT.bComponent y →
        bDepthSum (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) (A ∪ B) =
          bDepthSum (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) B + B.card := by
      intro A B hA hB
      have hdAB : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB =>
        Finset.disjoint_left.mp hcmpy_disj_bag (hB huB) (Finset.mem_sdiff.mp (hA huA)).1
      unfold bDepthSum
      rw [Finset.sum_union hdAB]
      have hA0 : ∑ u ∈ A, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u = 0 :=
        Finset.sum_eq_zero fun u hu => bDepthFun_inducedSubTD_bag BT hBT x (Finset.mem_sdiff.mp (hA hu)).1
      have hB1 : ∑ u ∈ B, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u =
          ∑ u ∈ B, (bDepthFun (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) u + 1) :=
        Finset.sum_congr rfl fun u hu => bDepthFun_inducedSubTD_child BT hBT hy_ch (hB hu)
      rw [hA0, zero_add, hB1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    refine ⟨hY_sub, hY_card, fun Y' hEqY => ?_⟩
    have hY'cmp : Y' ⊆ BT.bComponent y := by
      have := hEqY.2.2.2.1; rwa [hind_sdiff y] at this
    have hcardY : Y.card = Y'.card := torsoEquiv_card_eq hEqY.2.2
    have hdXY' : Disjoint Xset Y' := Finset.disjoint_left.mpr fun u huX huY' =>
      Finset.disjoint_left.mp hcmpy_disj_bag (hY'cmp huY') (Finset.mem_sdiff.mp (hX_sub huX)).1
    have hW'_sub : Xset ∪ Y' ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
      rw [hind_sdiff x, hcmp_x]; exact Finset.union_subset_union hX_sub hY'cmp
    have hW'_card : (Xset ∪ Y').card ≤ c := by
      rw [Finset.card_union_of_disjoint hdXY', ← hcardY, ← Finset.card_union_of_disjoint hdXY, ← hW_eq]
      exact hcan.2.1
    have hiso_W : FixBndIso (BT.bAdhesion x)
        (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (W ∪ BT.bAdhesion x))
        (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts ((Xset ∪ Y') ∪ BT.bAdhesion x)) := by
      rw [hW_eq, torsoFinGraph_eq_of_torso_eq (claim_A_5_one BT hBT h1 hX_sub hY_cmp),
        torsoFinGraph_eq_of_torso_eq (claim_A_5_one BT hBT h1 hX_sub hY'cmp)]
      have hsub := combined_torso_fixBndIso_left (J := BT.edges x) (Z := ∅) (Z_adh := ∅) (H_z := ⟨∅, ∅⟩)
        (H_y := torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts (Y ∪ BT.bAdhesion y))
        (H_y' := torsoFinGraph (BT.inducedBG hBT y).G (BT.inducedBG hBT y).verts (Y' ∪ BT.bAdhesion y))
        hX_sub (BT.bAdhesion_subset_bag hBT x) hAdh_y_sub (Finset.empty_subset _)
        rfl rfl rfl (torsoFinGraph_isCanonical _ _ _) (torsoFinGraph_isCanonical _ _ _)
        (fun _ h => absurd h (Finset.notMem_empty _))
        (Disjoint.mono_left hY_cmp hcmpy_disj_bag) (Disjoint.mono_left hY'cmp hcmpy_disj_bag)
        (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
        hEqY.2.2.2.2
      simpa only [Finset.union_empty] using hsub
    have hleW := hcan.2.2 (Xset ∪ Y') ⟨hcan.2.1, hW'_card, hcan.1, hW'_sub, hiso_W⟩
    unfold bSubsetLe at hleW ⊢
    rw [hW_eq, hdepth_split hX_sub hY_cmp, hdepth_split hX_sub hY'cmp, hcardY] at hleW
    rcases hleW with hlt | ⟨heq, hlex⟩
    · exact Or.inl (Nat.lt_of_add_lt_add_right hlt)
    · right; refine ⟨Nat.add_right_cancel heq, ?_⟩
      rw [Finset.union_comm Xset Y, Finset.union_comm Xset Y'] at hlex
      rcases hlex with heqS | hltS
      · left; have := congrArg (· \ Xset) heqS
        rwa [Finset.union_sdiff_cancel_right hdXY.symm, Finset.union_sdiff_cancel_right hdXY'.symm] at this
      · right; exact (finsetLexLt_union_right_iff hcardY hdXY.symm hdXY'.symm).mpr hltS
  · -- Two children: WLOG `BT.tree.children x = {y, z}` with `y ≠ z`.
    have hex_z : ∃ z, y ≠ z ∧ BT.tree.children x = {y, z} := by
      have hm := h2 ▸ hy_ch
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ⟨z', hne', h2⟩
      · exact ⟨y', hne'.symm, by rw [h2, Finset.pair_comm]⟩
    obtain ⟨z, hne, hch⟩ := hex_z
    have hz_ch : z ∈ BT.tree.children x := hch ▸ by simp
    have hpz : BT.tree.parent z = some x := (BT.tree.mem_children_iff).mp hz_ch
    have hAdh_z_sub : BT.bAdhesion z ⊆ BT.bag x := hadh_sub_par hpz
    have hcmpz_disj_bag : Disjoint (BT.bComponent z) (BT.bag x) := hcmp_disj_par hpz
    have hcmpy_disj_cmpz : Disjoint (BT.bComponent y) (BT.bComponent z) := hcmp_disj_sib hpy hpz hne
    have hcmp_x : BT.bComponent x = (BT.bag x \ BT.bAdhesion x) ∪ BT.bComponent y ∪ BT.bComponent z := by
      rw [hcmp_part, hch, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.union_assoc]
    let Xset := W ∩ (BT.bag x \ BT.bAdhesion x)
    let Y := W ∩ BT.bComponent y
    let Z := W ∩ BT.bComponent z
    have hX_sub : Xset ⊆ BT.bag x \ BT.bAdhesion x := Finset.inter_subset_right
    have hY_cmp : Y ⊆ BT.bComponent y := Finset.inter_subset_right
    have hZ_cmp : Z ⊆ BT.bComponent z := Finset.inter_subset_right
    have hdXY : Disjoint Xset Y := Finset.disjoint_left.mpr fun u huX huY =>
      Finset.disjoint_left.mp hcmpy_disj_bag (hY_cmp huY) (Finset.mem_sdiff.mp (hX_sub huX)).1
    have hdXZ : Disjoint Xset Z := Finset.disjoint_left.mpr fun u huX huZ =>
      Finset.disjoint_left.mp hcmpz_disj_bag (hZ_cmp huZ) (Finset.mem_sdiff.mp (hX_sub huX)).1
    have hdYZ : Disjoint Y Z := Disjoint.mono hY_cmp hZ_cmp hcmpy_disj_cmpz
    have hW_eq : W = Xset ∪ Y ∪ Z := by
      ext u; simp only [Xset, Y, Z, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro huW
        rcases Finset.mem_union.mp (hcmp_x ▸ hW_cmp huW) with h1 | h2
        · rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact Or.inl (Or.inl ⟨huW, h1a⟩)
          · exact Or.inl (Or.inr ⟨huW, h1b⟩)
        · exact Or.inr ⟨huW, h2⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hdepth_split : ∀ {A B C : Finset ℕ}, A ⊆ BT.bag x \ BT.bAdhesion x →
        B ⊆ BT.bComponent y → C ⊆ BT.bComponent z →
        bDepthSum (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) (A ∪ B ∪ C) =
          bDepthSum (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) B + B.card +
          (bDepthSum (BT.inducedSubTD z) (BT.inducedSubTD_isBoundariedTD hBT z) C + C.card) := by
      intro A B C hA hB hC
      have hdAB : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB =>
        Finset.disjoint_left.mp hcmpy_disj_bag (hB huB) (Finset.mem_sdiff.mp (hA huA)).1
      have hdAC : Disjoint A C := Finset.disjoint_left.mpr fun u huA huC =>
        Finset.disjoint_left.mp hcmpz_disj_bag (hC huC) (Finset.mem_sdiff.mp (hA huA)).1
      have hdBC : Disjoint B C := Disjoint.mono hB hC hcmpy_disj_cmpz
      unfold bDepthSum
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩), Finset.sum_union hdAB]
      have hA0 : ∑ u ∈ A, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u = 0 :=
        Finset.sum_eq_zero fun u hu => bDepthFun_inducedSubTD_bag BT hBT x (Finset.mem_sdiff.mp (hA hu)).1
      have hB1 : ∑ u ∈ B, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u =
          ∑ u ∈ B, (bDepthFun (BT.inducedSubTD y) (BT.inducedSubTD_isBoundariedTD hBT y) u + 1) :=
        Finset.sum_congr rfl fun u hu => bDepthFun_inducedSubTD_child BT hBT hy_ch (hB hu)
      have hC1 : ∑ u ∈ C, bDepthFun (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) u =
          ∑ u ∈ C, (bDepthFun (BT.inducedSubTD z) (BT.inducedSubTD_isBoundariedTD hBT z) u + 1) :=
        Finset.sum_congr rfl fun u hu => bDepthFun_inducedSubTD_child BT hBT hz_ch (hC hu)
      rw [hA0, zero_add, hB1, hC1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    refine ⟨hY_sub, hY_card, fun Y' hEqY => ?_⟩
    have hY'cmp : Y' ⊆ BT.bComponent y := by
      have := hEqY.2.2.2.1; rwa [hind_sdiff y] at this
    have hcardY : Y.card = Y'.card := torsoEquiv_card_eq hEqY.2.2
    have hdXY' : Disjoint Xset Y' := Finset.disjoint_left.mpr fun u huX huY' =>
      Finset.disjoint_left.mp hcmpy_disj_bag (hY'cmp huY') (Finset.mem_sdiff.mp (hX_sub huX)).1
    have hdY'Z : Disjoint Y' Z := Disjoint.mono hY'cmp hZ_cmp hcmpy_disj_cmpz
    have hW'_sub : Xset ∪ Y' ∪ Z ⊆ (BT.inducedBG hBT x).verts \ (BT.inducedBG hBT x).bnd := by
      rw [hind_sdiff x, hcmp_x]
      exact Finset.union_subset_union (Finset.union_subset_union hX_sub hY'cmp) hZ_cmp
    have hW'_card : (Xset ∪ Y' ∪ Z).card ≤ c := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdXZ, hdY'Z⟩),
        Finset.card_union_of_disjoint hdXY', ← hcardY,
        ← Finset.card_union_of_disjoint hdXY,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩), ← hW_eq]
      exact hcan.2.1
    have hiso_W : FixBndIso (BT.bAdhesion x)
        (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (W ∪ BT.bAdhesion x))
        (torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts ((Xset ∪ Y' ∪ Z) ∪ BT.bAdhesion x)) := by
      rw [hW_eq, torsoFinGraph_eq_of_torso_eq (claim_A_5 BT hBT hne hch hX_sub hY_cmp hZ_cmp),
        torsoFinGraph_eq_of_torso_eq (claim_A_5 BT hBT hne hch hX_sub hY'cmp hZ_cmp)]
      exact combined_torso_fixBndIso_left hX_sub (BT.bAdhesion_subset_bag hBT x)
        hAdh_y_sub hAdh_z_sub rfl rfl rfl
        (torsoFinGraph_isCanonical _ _ _) (torsoFinGraph_isCanonical _ _ _) (torsoFinGraph_isCanonical _ _ _)
        (Disjoint.mono_left hY_cmp hcmpy_disj_bag) (Disjoint.mono_left hY'cmp hcmpy_disj_bag)
        (Disjoint.mono_left hZ_cmp hcmpz_disj_bag) hdYZ hdY'Z hEqY.2.2.2.2
    have hleW := hcan.2.2 (Xset ∪ Y' ∪ Z) ⟨hcan.2.1, hW'_card, hcan.1, hW'_sub, hiso_W⟩
    unfold bSubsetLe at hleW ⊢
    rw [hW_eq, hdepth_split hX_sub hY_cmp hZ_cmp, hdepth_split hX_sub hY'cmp hZ_cmp, hcardY] at hleW
    rcases hleW with hlt | ⟨heq, hlex⟩
    · exact Or.inl (Nat.lt_of_add_lt_add_right (Nat.lt_of_add_lt_add_right hlt))
    · right; refine ⟨Nat.add_right_cancel (Nat.add_right_cancel heq), ?_⟩
      have hd_D : Disjoint Y (Xset ∪ Z) := Finset.disjoint_union_right.mpr ⟨hdXY.symm, hdYZ⟩
      have hd_D' : Disjoint Y' (Xset ∪ Z) := Finset.disjoint_union_right.mpr ⟨hdXY'.symm, hdY'Z⟩
      have hrew1 : Xset ∪ Y ∪ Z = Y ∪ (Xset ∪ Z) := by ext w; simp only [Finset.mem_union]; tauto
      have hrew2 : Xset ∪ Y' ∪ Z = Y' ∪ (Xset ∪ Z) := by ext w; simp only [Finset.mem_union]; tauto
      rw [hrew1, hrew2] at hlex
      rcases hlex with heqS | hltS
      · left; have := congrArg (· \ (Xset ∪ Z)) heqS
        rwa [Finset.union_sdiff_cancel_right hd_D, Finset.union_sdiff_cancel_right hd_D'] at this
      · right; exact (finsetLexLt_union_right_iff hcardY hd_D hd_D').mpr hltS

/-- Downward hereditariness of `IsCanonicalRep` to any descendant `u` of `a`. -/
theorem isCanonicalRep_of_ancestor {c : ℕ} {BG : BoundariedGraph}
    (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary)
    {a u : V} (hanc : BT.tree.Ancestor a u) {W : Finset ℕ}
    (hcan : IsCanonicalRep c (BT.inducedBG hBT a) (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) W) :
    IsCanonicalRep c (BT.inducedBG hBT u) (BT.inducedSubTD u) (BT.inducedSubTD_isBoundariedTD hBT u)
      (W ∩ BT.bComponent u) := by
  suffices h : ∀ d : ℕ, ∀ v : V, BT.tree.depth v = d → BT.tree.Ancestor a v →
      IsCanonicalRep c (BT.inducedBG hBT v) (BT.inducedSubTD v) (BT.inducedSubTD_isBoundariedTD hBT v)
        (W ∩ BT.bComponent v) from
    h (BT.tree.depth u) u rfl hanc
  intro d
  induction d with
  | zero =>
    intro v hv hav
    have hvr := (BT.tree.depth_eq_zero_iff).mp hv
    have hav_eq : a = v := BT.tree.ancestor_antisymm hav (hvr ▸ BT.tree.root_ancestor a)
    subst hav_eq
    have hW_cmp : W ⊆ BT.bComponent a := hcan.1
    rwa [Finset.inter_eq_left.mpr hW_cmp]
  | succ d ih =>
    intro v hv hav
    by_cases heq : a = v
    · subst heq
      have hW_cmp : W ⊆ BT.bComponent a := hcan.1
      rwa [Finset.inter_eq_left.mpr hW_cmp]
    · cases hpv : BT.tree.parent v with
      | none =>
        have hvr := BT.tree.parent_eq_none_iff.mp hpv
        exact absurd (BT.tree.ancestor_antisymm hav (hvr ▸ BT.tree.root_ancestor a)) heq
      | some p =>
        have hap : BT.tree.Ancestor a p := BT.tree.ancestor_parent_of_ne hav heq hpv
        have hdp := BT.tree.depth_eq_succ_of_parent hpv
        have hcan_p := ih p (by omega) hap
        have hcan_v := isCanonicalRep_child BT hBT hbin hpv hcan_p
        have hsub : BT.bComponent v ⊆ BT.bComponent p := by
          intro w hwv
          obtain ⟨hw_sub, hw_nadhv⟩ := Finset.mem_sdiff.mp hwv
          obtain ⟨t, ht, hwt⟩ := (BT.mem_bags_iff).mp hw_sub
          have hw_psub : w ∈ BT.bags (BT.tree.subtree p) :=
            (BT.mem_bags_iff).mpr ⟨t, (BT.tree.mem_subtree_iff).mpr
              (BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpv) ((BT.tree.mem_subtree_iff).mp ht)), hwt⟩
          refine Finset.mem_sdiff.mpr ⟨hw_psub, fun hwp_adh => ?_⟩
          have hwp : w ∈ BT.bag p := BT.bAdhesion_subset_bag hBT p hwp_adh
          have hnot : ¬ BT.tree.Ancestor v p := fun h => by
            have := BT.tree.depth_le_of_ancestor h; omega
          have hwv_bag : w ∈ BT.bag v :=
            BT.toRootedTD.mem_bag_of_ancestor_between hBT.1.1 hwt hwp ((BT.tree.mem_subtree_iff).mp ht) hnot
          exact hw_nadhv (by unfold BoundariedTD.bAdhesion; rw [hpv]; exact Finset.mem_inter.mpr ⟨hwv_bag, hwp⟩)
        rwa [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub] at hcan_v

/-- **Claim A.8 (`[Dyn2023, App. A.3]`):**
Let `X = lambdaVerts AT Tpref lam` be the closure constructed by Step 1 (`zetaDP_root_spec`) from
canonical appendix choices `lam`. For every node `x ∉ Tpref`, letting `X_x := X ∩ AT.component x`:
1. The pair `(d_x, H_x) := (bDepthSum (BT.inducedSubTD x) _ X_x, torsoFinGraph G_x (X_x ∪ adh(x)))`
   belongs to `reps c G_x (BT.inducedSubTD x) _`.
2. Moreover, `(d_x, H_x)` is the **unique** maximum-vertex-count element of
   `{q ∈ reps c G_x (BT.inducedSubTD x) _ | q.2.verts ⊆ X ∪ AT.adhesion x}`! -/
theorem claim_A_8 {c : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {lam : V → ℕ × FinGraph} (hlam : IsLambdaOn c AT hAT (AT.tree.appendices Tpref) lam)
    {x : V} (hx : x ∉ Tpref) :
    let BT := BoundariedTD.ofAnnotatedTD AT
    let hBT := ofAnnotatedTD_isBoundariedTD hAT
    let X := lambdaVerts AT Tpref lam
    let Xx := X ∩ AT.component x
    let target : ℕ × FinGraph :=
      (bDepthSum (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x) Xx,
       torsoFinGraph (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (Xx ∪ AT.adhesion x))
    let R := reps c (BT.inducedBG hBT x) (BT.inducedSubTD x) (BT.inducedSubTD_isBoundariedTD hBT x)
    target ∈ R ∧
    target.2.verts ⊆ X ∪ AT.adhesion x ∧
    ∀ q ∈ R, q.2.verts ⊆ X ∪ AT.adhesion x →
      q.2.verts.card ≤ target.2.verts.card ∧
      (q.2.verts.card = target.2.verts.card → q = target) := by
  intro BT hBT X Xx target R
  obtain ⟨a, ha_app, hanc_ax⟩ := exists_appendix_ancestor hpref hne hx
  obtain ⟨Wa, hcanWa, hlam_a_eq1, hlam_a_eq2⟩ := mem_reps_iff.mp (hlam a ha_app)
  have hX_inter_a : X ∩ AT.component a = Wa := by
    have hprops := lambda_props hAT hpref hne hlam
    have h1 := hprops.1 a ha_app
    rw [h1, hlam_a_eq2]
    dsimp only [torsoFinGraph, BoundariedTD.inducedBG]
    rw [ofAnnotatedTD_bAdhesion]
    have hWa_cmp : Wa ⊆ AT.component a := by
      have := hcanWa.1; rwa [ofAnnotatedTD_inducedBG_sdiff_bnd hAT a] at this
    exact Finset.union_sdiff_cancel_right (Disjoint.mono_left hWa_cmp (AT.disjoint_component_adhesion a))
  have hsub_xa : AT.component x ⊆ AT.component a := by
    intro w hwx
    obtain ⟨⟨s, hxs, hws⟩, _⟩ := (AT.mem_component_iff).mp hwx
    refine (AT.mem_component_iff).mpr ⟨⟨s, AT.tree.ancestor_trans hanc_ax hxs, hws⟩, fun hwa_adh => ?_⟩
    cases hpa : AT.tree.parent a with
    | none => simp [RootedTD.adhesion, hpa] at hwa_adh
    | some pa =>
      have hw_pa : w ∈ AT.bag pa := AT.toRootedTD.adhesion_subset_parent_bag hpa hwa_adh
      have hx_pa := AT.toRootedTD.ancestor_of_mem_component hAT.1 hwx hw_pa
      have h1 := AT.tree.depth_le_of_ancestor (AT.tree.ancestor_trans hanc_ax hx_pa)
      have h2 := AT.tree.depth_eq_succ_of_parent hpa
      omega
  have hXx_eq : Xx = Wa ∩ BT.bComponent x := by
    have hcmp_eq : BT.bComponent x = AT.component x := ofAnnotatedTD_bComponent x
    rw [hcmp_eq, ← hX_inter_a, Finset.inter_assoc, Finset.inter_eq_right.mpr hsub_xa]
  have hcanXx : IsCanonicalRep c (BT.inducedBG hBT x) (BT.inducedSubTD x)
      (BT.inducedSubTD_isBoundariedTD hBT x) Xx := by
    rw [hXx_eq]
    exact isCanonicalRep_of_ancestor BT hBT hbin hanc_ax hcanWa
  have htarget_mem : target ∈ R := by
    rw [mem_reps_iff]
    refine ⟨Xx, hcanXx, rfl, ?_⟩
    dsimp only [target, BoundariedTD.inducedBG]; rw [ofAnnotatedTD_bAdhesion]
  have htarget_sub : target.2.verts ⊆ X ∪ AT.adhesion x :=
    Finset.union_subset_union_left Finset.inter_subset_left
  refine ⟨htarget_mem, htarget_sub, fun q hq hq_sub => ?_⟩
  obtain ⟨Yq, hcanYq, hq1, hq2⟩ := mem_reps_iff.mp hq
  have hYq_cmp : Yq ⊆ AT.component x := by
    have := hcanYq.1; rwa [ofAnnotatedTD_inducedBG_sdiff_bnd hAT x] at this
  have hYq_disj_adh : Disjoint Yq (AT.adhesion x) :=
    Disjoint.mono_left hYq_cmp (AT.disjoint_component_adhesion x)
  have hXx_disj_adh : Disjoint Xx (AT.adhesion x) :=
    Disjoint.mono_left Finset.inter_subset_right (AT.disjoint_component_adhesion x)
  have hq_verts : q.2.verts = Yq ∪ AT.adhesion x := by
    rw [hq2]; dsimp only [torsoFinGraph, BoundariedTD.inducedBG]; rw [ofAnnotatedTD_bAdhesion]
  have hYq_sub_Xx : Yq ⊆ Xx := by
    intro v hv
    have hv_mem : v ∈ X ∪ AT.adhesion x := hq_sub (hq_verts ▸ Finset.mem_union_left _ hv)
    have hv_nadh : v ∉ AT.adhesion x := Finset.disjoint_left.mp hYq_disj_adh hv
    exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hv_mem).resolve_right hv_nadh, hYq_cmp hv⟩
  have hcard_le : q.2.verts.card ≤ target.2.verts.card := by
    rw [hq_verts]; exact Finset.card_le_card (Finset.union_subset_union_left hYq_sub_Xx)
  refine ⟨hcard_le, fun hcard_eq => ?_⟩
  rw [hq_verts] at hcard_eq
  change (Yq ∪ AT.adhesion x).card = (Xx ∪ AT.adhesion x).card at hcard_eq
  rw [Finset.card_union_of_disjoint hYq_disj_adh, Finset.card_union_of_disjoint hXx_disj_adh] at hcard_eq
  have hYq_eq : Yq = Xx := Finset.eq_of_subset_of_card_le hYq_sub_Xx (by omega)
  apply Prod.ext
  · rw [hq1, hYq_eq]
  · rw [hq2, hYq_eq]; dsimp only [target, BoundariedTD.inducedBG]; rw [ofAnnotatedTD_bAdhesion]

end ClaimA8

section ClaimA9

end ClaimA9

/-! ## Section 2: `profile` and Claim A.10 (`[Dyn2023, App. A.3]`) -/

section ProfileAndClaimA10

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`profile(x)` (`[Dyn2023, App. A.3]`):**
The set of unordered pairs `s(u, v) ∈ pairFinset (AT.bag x)` such that there exists a walk in
`G[VG]` between `u` and `v` internally disjoint from `X`. -/
noncomputable def profile (G : SimpleGraph ℕ) (VG X : Finset ℕ) (AT : AnnotatedTD V) (x : V) :
    Finset (Sym2 ℕ) :=
  (pairFinset (AT.bag x)).filter fun e =>
    ∀ u v : ℕ, e = s(u, v) → ∃ p : G.Walk u v, InternallyDisjointFrom VG X p

lemma mem_profile_iff {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V} {x : V} {u v : ℕ} :
    s(u, v) ∈ profile G VG X AT x ↔
      u ≠ v ∧ u ∈ AT.bag x ∧ v ∈ AT.bag x ∧ ∃ p : G.Walk u v, InternallyDisjointFrom VG X p := by
  simp only [profile, Finset.mem_filter, mem_pairFinset_iff]
  constructor
  · rintro ⟨⟨hne, hu, hv⟩, hall⟩
    exact ⟨hne, hu, hv, hall u v rfl⟩
  · rintro ⟨hne, hu, hv, p, hpVG, hpX⟩
    refine ⟨⟨hne, hu, hv⟩, fun a b hab => ?_⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p, hpVG, hpX⟩
    · exact ⟨p.reverse, fun w hw => hpVG w (by simpa using hw),
        fun w hw hwX => (hpX w (by simpa using hw) hwX).symm⟩

/-- On any node `x` with `AT.bag x ⊆ X` (in particular any `x ∈ Tpref`), `profile x` is simply the
edge set of `torso G VG X` induced on `AT.bag x`. -/
lemma mem_profile_iff_torso_of_bag_subset {G : SimpleGraph ℕ} {VG X : Finset ℕ}
    {AT : AnnotatedTD V} {x : V} (hsub : AT.bag x ⊆ X) {u v : ℕ} :
    s(u, v) ∈ profile G VG X AT x ↔
      u ∈ AT.bag x ∧ v ∈ AT.bag x ∧ (torso G VG X).Adj u v := by
  rw [mem_profile_iff]
  simp only [torso]
  constructor
  · rintro ⟨hne, hu, hv, p, hp⟩; exact ⟨hu, hv, hne, hsub hu, hsub hv, p, hp⟩
  · rintro ⟨hu, hv, hne, _, _, p, hp⟩; exact ⟨hne, hu, hv, p, hp⟩

/-- Edge set of the local auxiliary graph `K_y` at a child `y` of `x` (`[Dyn2023, Claim A.10]`,
with the verified fix `AT.adhesion y` in place of `AT.adhesion x`):
`AT.edges y ∪ (profile(x) ∩ pairFinset (AT.adhesion y)) ∪ ⋃_{z ∈ children y} (H_z.edges ∩ pairFinset (AT.adhesion z))`. -/
noncomputable def localProfileEdges {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (X : Finset ℕ) (AT : AnnotatedTD V) (hAT : AT.IsAnnotatedTD G VG) (x y : V) :
    Finset (Sym2 ℕ) :=
  let BT := BoundariedTD.ofAnnotatedTD AT
  let hBT := ofAnnotatedTD_isBoundariedTD hAT
  AT.edges y ∪
    (profile G VG X AT x ∩ pairFinset (AT.adhesion y)) ∪
    (AT.tree.children y).biUnion fun z =>
      (torsoFinGraph (BT.inducedBG hBT z).G (BT.inducedBG hBT z).verts
        ((X ∩ AT.component z) ∪ AT.adhesion z)).edges ∩ pairFinset (AT.adhesion z)

/-- The local auxiliary graph `K_y` on `AT.bag y` for Claim A.10. -/
noncomputable def localProfileGraph {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (X : Finset ℕ) (AT : AnnotatedTD V) (hAT : AT.IsAnnotatedTD G VG) (x y : V) :
    SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ s(u, v) ∈ localProfileEdges X AT hAT x y
  symm := ⟨fun _ _ ⟨hne, he⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- **Claim A.10 (`[Dyn2023, App. A.3]`):**
For any node `y` with parent `x` in `AT` and any distinct `u, v ∈ AT.bag y`,
`s(u, v) ∈ profile G VG X AT y` if and only if `u` and `v` are joined by a walk in the local
graph `K_y = localProfileGraph X AT hAT x y` lying in `AT.bag y` and internally disjoint from
`X ∩ AT.bag y`. -/
theorem claim_A_10 {G : SimpleGraph ℕ} {VG X : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {x y : V} (hpy : AT.tree.parent y = some x)
    {u v : ℕ} (hne : u ≠ v) (hu : u ∈ AT.bag y) (hv : v ∈ AT.bag y) :
    s(u, v) ∈ profile G VG X AT y ↔
      ∃ p : (localProfileGraph X AT hAT x y).Walk u v,
        InternallyDisjointFrom (AT.bag y) (X ∩ AT.bag y) p := by
  let BT := BoundariedTD.ofAnnotatedTD AT
  let hBT := ofAnnotatedTD_isBoundariedTD hAT
  let Ky := localProfileGraph X AT hAT x y
  have hmem_append : ∀ {H : SimpleGraph ℕ} {a b c : ℕ}
      (p : H.Walk a b) (q : H.Walk b c) {w : ℕ}, w ∈ (p.append q).support →
      w ∈ p.support ∨ w ∈ q.support := by
    intro H a b c p q w hw
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
    rcases hw with h | h; exact Or.inl h; exact Or.inr (List.mem_of_mem_tail h)
  constructor
  · -- (`→`): Given `p : G.Walk u v` internally disjoint from `X`, project it to a walk in `Ky`.
    intro hprof
    obtain ⟨_, _, _, p0, hp0⟩ := mem_profile_iff.mp hprof
    -- Strong induction on `p.length` for any `a, b ∈ AT.bag y` and `p : G.Walk a b` internally disjoint from `X`.
    suffices h : ∀ n : ℕ, ∀ {a b : ℕ} (p : G.Walk a b), p.length ≤ n →
        a ∈ AT.bag y → b ∈ AT.bag y → InternallyDisjointFrom VG X p →
        ∃ q : Ky.Walk a b, InternallyDisjointFrom (AT.bag y) (X ∩ AT.bag y) q from
      h p0.length p0 le_rfl hu hv hp0
    intro n
    induction n with
    | zero =>
      intro a b p hlen ha _ _
      cases p with
      | nil =>
        exact ⟨SimpleGraph.Walk.nil, fun w hw => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ ha,
          fun w hw _ => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact Or.inl hw⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro a b p hlen ha hb ⟨hpVG, hpX⟩
      cases p with
      | nil =>
        exact ⟨SimpleGraph.Walk.nil, fun w hw => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ ha,
          fun w hw _ => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact Or.inl hw⟩
      | @cons a a₁ b haa₁ rest =>
        simp only [SimpleGraph.Walk.length_cons] at hlen
        have haVG : a ∈ VG := hpVG a (SimpleGraph.Walk.start_mem_support _)
        have ha₁VG : a₁ ∈ VG := hpVG a₁ (List.mem_cons_of_mem _ rest.start_mem_support)
        -- Helper: any edge `G.Adj a a₁` with `a, a₁ ∈ AT.bag y` is an edge of `Ky`!
        have hadj_in_bag : a₁ ∈ AT.bag y → Ky.Adj a a₁ := fun ha₁y => by
          refine ⟨G.ne_of_adj haa₁, ?_⟩
          set t := AT.toRootedTD.topEdgeNode hAT.1 haVG ha₁VG
          have htspec := AT.toRootedTD.topEdgeNode_spec hAT.1 haVG ha₁VG haa₁
          have hanc_ty : AT.tree.Ancestor t y := htspec.2 y ha ha₁y
          by_cases hty : t = y
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            exact (hAT.2 y s(a, a₁)).mpr ⟨a, haVG, a₁, ha₁VG, haVG, ha₁VG, haa₁, rfl, hty⟩
          · -- `t` is a strict ancestor of `y` ⇒ `t` is an ancestor of `x = parent y` ⇒ `a, a₁ ∈ AT.bag x`!
            have hanc_tx : AT.tree.Ancestor t x := AT.tree.ancestor_parent_of_ne hanc_ty hty hpy
            have ha_x : a ∈ AT.bag x := by
              by_cases hxt : x = t
              · exact hxt ▸ htspec.1.1
              · have hnot : ¬ AT.tree.Ancestor x t := fun h => hxt (AT.tree.ancestor_antisymm h hanc_tx)
                exact AT.toRootedTD.mem_bag_of_ancestor_between hAT.1 ha htspec.1.1 (AT.tree.ancestor_of_parent hpy) hnot
            have ha₁_x : a₁ ∈ AT.bag x := by
              by_cases hxt : x = t
              · exact hxt ▸ htspec.1.2
              · have hnot : ¬ AT.tree.Ancestor x t := fun h => hxt (AT.tree.ancestor_antisymm h hanc_tx)
                exact AT.toRootedTD.mem_bag_of_ancestor_between hAT.1 ha₁y htspec.1.2 (AT.tree.ancestor_of_parent hpy) hnot
            have ha_adh : a ∈ AT.adhesion y := by unfold RootedTD.adhesion; rw [hpy]; exact Finset.mem_inter.mpr ⟨ha, ha_x⟩
            have ha₁_adh : a₁ ∈ AT.adhesion y := by unfold RootedTD.adhesion; rw [hpy]; exact Finset.mem_inter.mpr ⟨ha₁y, ha₁_x⟩
            apply Finset.mem_union_left; apply Finset.mem_union_right
            refine Finset.mem_inter.mpr ⟨mem_profile_iff.mpr ⟨G.ne_of_adj haa₁, ha_x, ha₁_x,
              SimpleGraph.Walk.cons haa₁ SimpleGraph.Walk.nil, ?_, ?_⟩,
              mem_pairFinset_iff.mpr ⟨G.ne_of_adj haa₁, ha_adh, ha₁_adh⟩⟩
            · intro w hw
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl; exact haVG; exact ha₁VG
            · intro w hw _
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hw
              exact hw
        -- Find the FIRST vertex `c` on `rest` lying in `AT.bag y`!
        have hfirst : ∀ {s t : ℕ} (w : G.Walk s t), t ∈ AT.bag y →
            ∃ (c : ℕ) (hc : c ∈ AT.bag y) (w₁ : G.Walk s c) (w₂ : G.Walk c t),
              w₁.length + w₂.length = w.length ∧
              (∀ z ∈ w₁.support, z ∈ w.support) ∧
              (∀ z ∈ w₂.support, z ∈ w.support) ∧
              (∀ z ∈ w₁.support, z ∈ AT.bag y → z = c) := by
          intro s t w ht
          induction w with
          | @nil s₀ =>
            exact ⟨s₀, ht, SimpleGraph.Walk.nil, SimpleGraph.Walk.nil, rfl,
              fun _ h => h, fun _ h => h, fun z hz _ => by
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz⟩
          | @cons s₀ s₁ t₀ h01 r₀ ihr =>
            by_cases hs₀ : s₀ ∈ AT.bag y
            · exact ⟨s₀, hs₀, SimpleGraph.Walk.nil, SimpleGraph.Walk.cons h01 r₀, by simp,
                fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact SimpleGraph.Walk.start_mem_support _,
                fun _ h => h, fun z hz _ => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz⟩
            · obtain ⟨c, hc, w₁, w₂, hlen', hw1, hw2, havoid⟩ := ihr ht
              refine ⟨c, hc, SimpleGraph.Walk.cons h01 w₁, w₂, by simp; omega,
                fun z hz => by
                  rcases List.mem_cons.mp hz with heq | hz'
                  · rw [heq]; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (hw1 z hz'),
                fun z hz => List.mem_cons_of_mem _ (hw2 z hz),
                fun z hz hzy => by
                  rcases List.mem_cons.mp hz with heq | hz'
                  · rw [heq] at hzy; exact absurd hzy hs₀
                  · exact havoid z hz' hzy⟩
        obtain ⟨c, hc_bag, w₁, w₂, hw_len, hw1_sub, hw2_sub, hw1_avoid⟩ := hfirst rest hb
        -- Build `Ky.Walk c b` by IH on `w₂` (`w₂.length ≤ n`)!
        have hw₂_len : w₂.length ≤ n := by omega
        -- Check `InternallyDisjointFrom VG X w₂` (if `c = a`, then `w₂` is already a subwalk from `a` to `b` of length `≤ n`!).
        by_cases hca : c = a
        · subst hca
          exact ih w₂ hw₂_len ha hb
            ⟨fun w hw => hpVG w (List.mem_cons_of_mem _ (hw2_sub w hw)),
             fun w hw hwX => hpX w (List.mem_cons_of_mem _ (hw2_sub w hw)) hwX⟩
        · -- `c ≠ a`. If `c = b`, `w₂` is trivial; if `c ≠ b`, then `c ∉ X`!
          have hc_notX_of_ne : c ≠ b → c ∉ X := fun hcb hcX => by
            have hc_in_p : c ∈ (SimpleGraph.Walk.cons haa₁ rest).support :=
              List.mem_cons_of_mem _ (hw2_sub c w₂.start_mem_support)
            rcases hpX c hc_in_p hcX with h1 | h2
            · exact hca h1
            · exact hcb h2
          -- Build a single edge `Ky.Adj a c`!
          have hac_Ky : Ky.Adj a c := by
            by_cases ha₁y : a₁ ∈ AT.bag y
            · have ha₁c : a₁ = c := hw1_avoid a₁ w₁.start_mem_support ha₁y
              subst ha₁c; exact hadj_in_bag ha₁y
            · -- `a₁ ∉ AT.bag y`: the walk `seg := cons haa₁ w₁ : G.Walk a c` has all internal vertices outside `AT.bag y`!
              let seg : G.Walk a c := SimpleGraph.Walk.cons haa₁ w₁
              have hseg_VG : ∀ w ∈ seg.support, w ∈ VG := fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact haVG
                · exact hpVG w (List.mem_cons_of_mem _ (hw1_sub w hw'))
              have hseg_X : ∀ w ∈ seg.support, w ∈ X → w = a ∨ w = c := fun w hw hwX => by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact Or.inl rfl
                · rcases hpX w (List.mem_cons_of_mem _ (hw1_sub w hw')) hwX with h1 | h2
                  · exact Or.inl h1
                  · subst h2
                    exact Or.inr (hw1_avoid w hw' hb)
              have hw₁_nobag : ∀ w ∈ w₁.support, w ≠ c → w ∉ AT.bag y := fun w hw hwc hwb => hwc (hw1_avoid w hw hwb)
              by_cases ha₁_cmp : a₁ ∈ AT.component y
              · -- `a₁ ∈ AT.component y \ AT.bag y` ⇒ `a₁ ∈ AT.component z` for some child `z ∈ AT.tree.children y`!
                have hcmp_y : AT.component y = (AT.bag y \ AT.adhesion y) ∪ (AT.tree.children y).biUnion AT.component := by
                  ext w
                  constructor
                  · intro hw
                    by_cases hwb : w ∈ AT.bag y
                    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwb, Finset.disjoint_left.mp (AT.disjoint_component_adhesion y) hw⟩)
                    · apply Finset.mem_union_right
                      have hwVG : w ∈ VG := (AT.toRootedTD.component_subset_of_isRootedTD hAT.1 y) hw
                      have hanc_yw : AT.tree.Ancestor y (AT.toRootedTD.topNode hAT.1 hwVG) :=
                        AT.toRootedTD.ancestor_of_mem_component hAT.1 hw (AT.toRootedTD.topNode_mem_bag hAT.1 hwVG)
                      have hne_yw : y ≠ AT.toRootedTD.topNode hAT.1 hwVG := fun h => hwb (h ▸ AT.toRootedTD.topNode_mem_bag hAT.1 hwVG)
                      obtain ⟨z, hz_ch, hanc_zw⟩ := AT.tree.exists_child_anc_of_strict hanc_yw hne_yw
                      refine Finset.mem_biUnion.mpr ⟨z, hz_ch, ?_⟩
                      have hpz : AT.tree.parent z = some y := (AT.tree.mem_children_iff).mp hz_ch
                      have hw_nadh : w ∉ AT.adhesion z := fun h => hwb (AT.toRootedTD.adhesion_subset_parent_bag hpz h)
                      have hw_sub : w ∈ AT.bags (AT.tree.subtree z) :=
                        (AT.mem_bags_iff).mpr ⟨AT.toRootedTD.topNode hAT.1 hwVG, (AT.tree.mem_subtree_iff).mpr hanc_zw,
                          AT.toRootedTD.topNode_mem_bag hAT.1 hwVG⟩
                      exact Finset.mem_sdiff.mpr ⟨hw_sub, hw_nadh⟩
                  · intro hw
                    rcases Finset.mem_union.mp hw with h1 | h2
                    · obtain ⟨hwb, hwn⟩ := Finset.mem_sdiff.mp h1
                      exact Finset.mem_sdiff.mpr ⟨(AT.mem_bags_iff).mpr ⟨y, AT.tree.self_mem_subtree y, hwb⟩, hwn⟩
                    · obtain ⟨z, hz_ch, hwz⟩ := Finset.mem_biUnion.mp h2
                      have hpz := (AT.tree.mem_children_iff).mp hz_ch
                      obtain ⟨⟨s, hzs, hws⟩, _⟩ := (AT.mem_component_iff).mp hwz
                      refine (AT.mem_component_iff).mpr ⟨⟨s, AT.tree.ancestor_trans (AT.tree.ancestor_of_parent hpz) hzs, hws⟩, fun hwy_adh => ?_⟩
                      have hwy_bag : w ∈ AT.bag y := AT.toRootedTD.adhesion_subset_bag y hwy_adh
                      have hzy := AT.toRootedTD.ancestor_of_mem_component hAT.1 hwz hwy_bag
                      have h1 := AT.tree.depth_le_of_ancestor hzy; have h2 := AT.tree.depth_eq_succ_of_parent hpz; omega
                have ha₁_in_ch : a₁ ∈ (AT.tree.children y).biUnion AT.component := by
                  rcases Finset.mem_union.mp (hcmp_y ▸ ha₁_cmp) with h1 | h2
                  · exact absurd (Finset.mem_sdiff.mp h1).1 ha₁y
                  · exact h2
                obtain ⟨z, hz_ch, ha₁_z⟩ := Finset.mem_biUnion.mp ha₁_in_ch
                have hpz : AT.tree.parent z = some y := (AT.tree.mem_children_iff).mp hz_ch
                -- Every vertex of `w₁.toPath` strictly before `c` lies in `AT.component z`, and `a, c ∈ AT.adhesion z`!
                let w₁p := w₁.toPath
                have hw₁p_sub : ∀ w ∈ w₁p.1.support, w ∈ w₁.support := fun w hw => SimpleGraph.Walk.support_toPath_subset_support w₁ hw
                have hw₁p_in_z : ∀ w ∈ w₁p.1.support, w ≠ c → w ∈ AT.component z := by
                  suffices hsuf : ∀ {s t : ℕ} (q : G.Walk s t), q.IsPath → s ∈ AT.component z →
                      (∀ w ∈ q.support, w ∈ VG) → (∀ w ∈ q.support, w ≠ t → w ∉ AT.bag y) →
                      ∀ w ∈ q.support, w ≠ t → w ∈ AT.component z from
                    hsuf w₁p.1 w₁p.2 ha₁_z
                      (fun w hw => hseg_VG w (List.mem_cons_of_mem _ (hw₁p_sub w hw)))
                      (fun w hw hne' => hw₁_nobag w (hw₁p_sub w hw) hne')
                  intro s t q hqp hs_z hqVG hqnb
                  induction q with
                  | nil => intro w hw hne'; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact absurd hw hne'
                  | @cons s₀ s₁ t₀ h01 r₀ ihr =>
                    intro w hw hwt
                    rcases List.mem_cons.mp hw with heq | hw'
                    · exact heq ▸ hs_z
                    · have hs₁VG : s₁ ∈ VG := hqVG s₁ (List.mem_cons_of_mem _ r₀.start_mem_support)
                      by_cases hs₁t : s₁ = t₀
                      · subst hs₁t
                        have hr0_nil : r₀ = SimpleGraph.Walk.nil := by
                          have hnd := hqp.support_nodup
                          have htail : r₀.support.Nodup := (List.nodup_cons.mp hnd).2
                          cases r₀ with
                          | nil => rfl
                          | cons h' r' =>
                            exfalso
                            have hmem : s₁ ∈ (SimpleGraph.Walk.cons h' r').support.tail := by
                              simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                              exact r'.end_mem_support
                            have hnd' := List.nodup_cons.mp htail
                            exact hnd'.1 hmem
                        subst hr0_nil
                        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw'
                        exact absurd hw' hwt
                      · have hs₁_nadh : s₁ ∉ AT.adhesion z := fun h =>
                          hqnb s₁ (List.mem_cons_of_mem _ r₀.start_mem_support) hs₁t
                            (AT.toRootedTD.adhesion_subset_parent_bag hpz h)
                        have hs₁_z : s₁ ∈ AT.component z := by
                          by_contra hnot
                          have hs₁_out : s₁ ∈ VG \ (AT.component z ∪ AT.adhesion z) :=
                            Finset.mem_sdiff.mpr ⟨hs₁VG, fun h => by rcases Finset.mem_union.mp h with h | h; exact hnot h; exact hs₁_nadh h⟩
                          exact AT.toRootedTD.component_separation hAT.1 z s₀ hs_z s₁ hs₁_out h01
                        exact ihr hqp.of_cons hs₁_z (fun z' hz' => hqVG z' (List.mem_cons_of_mem _ hz'))
                          (fun z' hz' hne' => hqnb z' (List.mem_cons_of_mem _ hz') hne') w hw' hwt
                -- `a ∈ AT.adhesion z` (since `a ∈ AT.bag y` is adjacent to `a₁ ∈ AT.component z`)
                have ha_adhz : a ∈ AT.adhesion z := by
                  by_contra hnot
                  have ha_ncmp : a ∉ AT.component z := fun h => by
                    have hzy := AT.toRootedTD.ancestor_of_mem_component hAT.1 h ha
                    have h1 := AT.tree.depth_le_of_ancestor hzy; have h2 := AT.tree.depth_eq_succ_of_parent hpz; omega
                  have ha_out : a ∈ VG \ (AT.component z ∪ AT.adhesion z) :=
                    Finset.mem_sdiff.mpr ⟨haVG, fun h => by rcases Finset.mem_union.mp h with h | h; exact ha_ncmp h; exact hnot h⟩
                  exact AT.toRootedTD.component_separation hAT.1 z a₁ ha₁_z a ha_out haa₁.symm
                -- `c ∈ AT.adhesion z` (since `c ∈ AT.bag y` is adjacent to the penultimate vertex of `w₁p` in `AT.component z`)
                have hc_adhz : c ∈ AT.adhesion z := by
                  have hne_a1c : a₁ ≠ c := fun h => ha₁y (h ▸ hc_bag)
                  have hpen : ∃ d ∈ AT.component z, G.Adj d c := by
                    suffices hsuf : ∀ {s t : ℕ} (q : G.Walk s t), q.IsPath → s ≠ t →
                        (∀ w ∈ q.support, w ≠ t → w ∈ AT.component z) → ∃ d ∈ AT.component z, G.Adj d t from
                      hsuf w₁p.1 w₁p.2 hne_a1c hw₁p_in_z
                    intro s t q hqp hst hq_z
                    induction q with
                    | nil => exact absurd rfl hst
                    | @cons s₀ s₁ t₀ h01 r₀ ihr =>
                      by_cases hs₁t : s₁ = t₀
                      · subst hs₁t; exact ⟨s₀, hq_z s₀ List.mem_cons_self hst, h01⟩
                      · exact ihr hqp.of_cons hs₁t (fun w hw hwt => hq_z w (List.mem_cons_of_mem _ hw) hwt)
                  obtain ⟨d, hd_z, hdc⟩ := hpen
                  by_contra hnot
                  have hc_ncmp : c ∉ AT.component z := fun h => by
                    have hzy := AT.toRootedTD.ancestor_of_mem_component hAT.1 h hc_bag
                    have h1 := AT.tree.depth_le_of_ancestor hzy; have h2 := AT.tree.depth_eq_succ_of_parent hpz; omega
                  have hc_out : c ∈ VG \ (AT.component z ∪ AT.adhesion z) :=
                    Finset.mem_sdiff.mpr ⟨hpVG c (List.mem_cons_of_mem _ (hw1_sub c w₁.end_mem_support)),
                      fun h => by rcases Finset.mem_union.mp h with h | h; exact hc_ncmp h; exact hnot h⟩
                  exact AT.toRootedTD.component_separation hAT.1 z d hd_z c hc_out hdc
                -- Every edge of `seg' := cons haa₁ w₁p.1` lies in `(BT.inducedBG hBT z).G`, and `seg'` is internally disjoint from `(X ∩ cmp(z)) ∪ adh(z)`!
                let seg' : G.Walk a c := SimpleGraph.Walk.cons haa₁ w₁p.1
                have hGz_adj : ∀ {s t : ℕ}, G.Adj s t →
                    (s ∈ AT.component z ∨ t ∈ AT.component z) →
                    s ∈ VG → t ∈ VG → (BT.inducedBG hBT z).G.Adj s t := by
                  intro s t hst hcmpor hsVG htVG
                  have hts := AT.toRootedTD.topEdgeNode_spec hAT.1 hsVG htVG hst
                  have htop_anc : AT.tree.Ancestor z (AT.toRootedTD.topEdgeNode hAT.1 hsVG htVG) := by
                    rcases hcmpor with hs_z | ht_z
                    · exact AT.toRootedTD.ancestor_of_mem_component hAT.1 hs_z hts.1.1
                    · exact AT.toRootedTD.ancestor_of_mem_component hAT.1 ht_z hts.1.2
                  refine ⟨G.ne_of_adj hst, AT.toRootedTD.topEdgeNode hAT.1 hsVG htVG,
                    (AT.tree.mem_subtree_iff).mpr htop_anc, ?_⟩
                  exact (hAT.2 _ s(s, t)).mpr ⟨s, hsVG, t, htVG, hsVG, htVG, hst, rfl, rfl⟩
                -- Clean direct lifting of `w₁p.1` (every edge of `w₁p.1` starts in `AT.component z`)!
                have hw₁p_lift : ∀ {s t : ℕ} (q : G.Walk s t), q.IsPath →
                    (∀ w ∈ q.support, w ∈ VG) →
                    (∀ w ∈ q.support, w ≠ t → w ∈ AT.component z) →
                    ∃ qz : (BT.inducedBG hBT z).G.Walk s t, qz.support = q.support := by
                  intro s t q hqp hqVG hq_z
                  induction q with
                  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
                  | @cons s₀ s₁ t₀ h01 r₀ ihr =>
                    have hs₀_ne : s₀ ≠ t₀ := by
                      intro h; subst h
                      have hnd := List.nodup_cons.mp hqp.support_nodup
                      exact hnd.1 r₀.end_mem_support
                    have hs₀_z : s₀ ∈ AT.component z := hq_z s₀ List.mem_cons_self hs₀_ne
                    have hstep := hGz_adj h01 (Or.inl hs₀_z) (hqVG s₀ List.mem_cons_self)
                      (hqVG s₁ (List.mem_cons_of_mem _ r₀.start_mem_support))
                    obtain ⟨qr, hqr⟩ := ihr hqp.of_cons
                      (fun w hw => hqVG w (List.mem_cons_of_mem _ hw))
                      (fun w hw hne' => hq_z w (List.mem_cons_of_mem _ hw) hne')
                    exact ⟨SimpleGraph.Walk.cons hstep qr, by simp [hqr]⟩
                obtain ⟨qw₁, hqw₁_supp⟩ := hw₁p_lift w₁p.1 w₁p.2
                  (fun w hw => hseg_VG w (List.mem_cons_of_mem _ (hw₁p_sub w hw))) hw₁p_in_z
                have hstep0 : (BT.inducedBG hBT z).G.Adj a a₁ := hGz_adj haa₁ (Or.inr ha₁_z) haVG ha₁VG
                let qz : (BT.inducedBG hBT z).G.Walk a c := SimpleGraph.Walk.cons hstep0 qw₁
                have hqz_supp : qz.support = a :: w₁p.1.support := by simp [qz, hqw₁_supp]
                have hverts_z : (BT.inducedBG hBT z).verts = AT.component z ∪ AT.adhesion z := by
                  have h1 := ofAnnotatedTD_inducedBG_sdiff_bnd hAT z
                  have h2 : (BT.inducedBG hBT z).bnd = AT.adhesion z := ofAnnotatedTD_bAdhesion z
                  have h3 : (BT.inducedBG hBT z).bnd ⊆ (BT.inducedBG hBT z).verts := (BT.inducedBG hBT z).bnd_sub
                  rw [← h1, ← h2, Finset.sdiff_union_of_subset h3]
                have htorso_ac : (torso (BT.inducedBG hBT z).G (BT.inducedBG hBT z).verts
                    ((X ∩ AT.component z) ∪ AT.adhesion z)).Adj a c := by
                  refine ⟨Ne.symm hca, Finset.mem_union_right _ ha_adhz, Finset.mem_union_right _ hc_adhz, qz, ?_, ?_⟩
                  · intro w hw
                    rw [hqz_supp, List.mem_cons] at hw
                    rcases hw with rfl | hw'
                    · exact hverts_z ▸ Finset.mem_union_right _ ha_adhz
                    · by_cases hwc : w = c
                      · exact hwc ▸ hverts_z ▸ Finset.mem_union_right _ hc_adhz
                      · exact hverts_z ▸ Finset.mem_union_left _ (hw₁p_in_z w hw' hwc)
                  · intro w hw hwA
                    rw [hqz_supp, List.mem_cons] at hw
                    rcases hw with rfl | hw'
                    · exact Or.inl rfl
                    · by_cases hwc : w = c
                      · exact Or.inr hwc
                      · have hw_z : w ∈ AT.component z := hw₁p_in_z w hw' hwc
                        rcases Finset.mem_union.mp hwA with hwX | hwAdh
                        · exact hseg_X w (List.mem_cons_of_mem _ (hw₁p_sub w hw')) (Finset.mem_inter.mp hwX).1
                        · exact absurd hwAdh (Finset.disjoint_left.mp (AT.disjoint_component_adhesion z) hw_z)
                refine ⟨Ne.symm hca, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz_ch,
                  Finset.mem_inter.mpr ⟨mem_edges_torsoFinGraph_iff.mpr htorso_ac,
                    mem_pairFinset_iff.mpr ⟨Ne.symm hca, ha_adhz, hc_adhz⟩⟩⟩)⟩
              · -- `a₁ ∉ AT.component y` and `a₁ ∉ AT.bag y` ⇒ `a₁ ∉ AT.component y ∪ AT.adhesion y`!
                -- Every vertex of `w₁p` before `c` stays outside `AT.component y ∪ AT.adhesion y`, so `a, c ∈ AT.adhesion y`
                -- and `s(a, c) ∈ profile x ∩ pairFinset (AT.adhesion y)`!
                let w₁p := w₁.toPath
                have hw₁p_sub : ∀ w ∈ w₁p.1.support, w ∈ w₁.support := fun w hw => SimpleGraph.Walk.support_toPath_subset_support w₁ hw
                have hw₁p_out : ∀ w ∈ w₁p.1.support, w ≠ c → w ∉ AT.component y := by
                  suffices hsuf : ∀ {s t : ℕ} (q : G.Walk s t), q.IsPath → s ∉ AT.component y →
                      (∀ w ∈ q.support, w ∈ VG) → (∀ w ∈ q.support, w ≠ t → w ∉ AT.bag y) →
                      ∀ w ∈ q.support, w ≠ t → w ∉ AT.component y from
                    hsuf w₁p.1 w₁p.2 ha₁_cmp
                      (fun w hw => hseg_VG w (List.mem_cons_of_mem _ (hw₁p_sub w hw)))
                      (fun w hw hne' => hw₁_nobag w (hw₁p_sub w hw) hne')
                  intro s t q hqp hs_nc hqVG hqnb
                  induction q with
                  | nil => intro w hw hne'; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact absurd hw hne'
                  | @cons s₀ s₁ t₀ h01 r₀ ihr =>
                    intro w hw hwt
                    rcases List.mem_cons.mp hw with heq | hw'
                    · exact heq ▸ hs_nc
                    · have hs₀VG := hqVG s₀ List.mem_cons_self
                      by_cases hs₁t : s₁ = t₀
                      · subst hs₁t
                        have hr0_nil : r₀ = SimpleGraph.Walk.nil := by
                          have htail := (List.nodup_cons.mp hqp.support_nodup).2
                          cases r₀ with
                          | nil => rfl
                          | cons h' r' =>
                            exfalso
                            exact (List.nodup_cons.mp htail).1 (by simp [r'.end_mem_support])
                        subst hr0_nil
                        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw'
                        exact absurd hw' hwt
                      · have hs₀_nadh : s₀ ∉ AT.adhesion y := fun h =>
                          hqnb s₀ List.mem_cons_self (fun h0 => by
                            subst h0; exact (List.nodup_cons.mp hqp.support_nodup).1 r₀.end_mem_support)
                            (AT.adhesion_subset_bag y h)
                        have hs₁_nc : s₁ ∉ AT.component y := fun hs₁_c =>
                          AT.toRootedTD.component_separation hAT.1 y s₁ hs₁_c s₀
                            (Finset.mem_sdiff.mpr ⟨hs₀VG, fun h => by rcases Finset.mem_union.mp h with h | h; exact hs_nc h; exact hs₀_nadh h⟩)
                            h01.symm
                        exact ihr hqp.of_cons hs₁_nc (fun z' hz' => hqVG z' (List.mem_cons_of_mem _ hz'))
                          (fun z' hz' hne' => hqnb z' (List.mem_cons_of_mem _ hz') hne') w hw' hwt
                have ha_adhy : a ∈ AT.adhesion y := by
                  by_contra hnot
                  have ha_cmpy : a ∈ AT.component y :=
                    Finset.mem_sdiff.mpr ⟨(AT.mem_bags_iff).mpr ⟨y, AT.tree.self_mem_subtree y, ha⟩, hnot⟩
                  have ha₁_nadh : a₁ ∉ AT.adhesion y := fun h => ha₁y (AT.adhesion_subset_bag y h)
                  exact AT.toRootedTD.component_separation hAT.1 y a ha_cmpy a₁
                    (Finset.mem_sdiff.mpr ⟨ha₁VG, fun h => by rcases Finset.mem_union.mp h with h | h; exact ha₁_cmp h; exact ha₁_nadh h⟩) haa₁
                have hc_adhy : c ∈ AT.adhesion y := by
                  have hne_a1c : a₁ ≠ c := fun h => ha₁y (h ▸ hc_bag)
                  have hpen : ∃ d ∈ VG, d ∉ AT.component y ∧ d ∉ AT.adhesion y ∧ G.Adj d c := by
                    suffices hsuf : ∀ {s t : ℕ} (q : G.Walk s t), q.IsPath → s ≠ t →
                        (∀ w ∈ q.support, w ∈ VG) →
                        (∀ w ∈ q.support, w ≠ t → w ∉ AT.component y) →
                        (∀ w ∈ q.support, w ≠ t → w ∉ AT.bag y) →
                        ∃ d ∈ VG, d ∉ AT.component y ∧ d ∉ AT.adhesion y ∧ G.Adj d t from
                      hsuf w₁p.1 w₁p.2 hne_a1c
                        (fun w hw => hseg_VG w (List.mem_cons_of_mem _ (hw₁p_sub w hw)))
                        hw₁p_out (fun w hw hne' => hw₁_nobag w (hw₁p_sub w hw) hne')
                    intro s t q hqp hst hqVG hqnc hqnb
                    induction q with
                    | nil => exact absurd rfl hst
                    | @cons s₀ s₁ t₀ h01 r₀ ihr =>
                      by_cases hs₁t : s₁ = t₀
                      · subst hs₁t
                        exact ⟨s₀, hqVG s₀ List.mem_cons_self, hqnc s₀ List.mem_cons_self hst,
                          fun h => hqnb s₀ List.mem_cons_self hst (AT.adhesion_subset_bag y h), h01⟩
                      · exact ihr hqp.of_cons hs₁t (fun w hw => hqVG w (List.mem_cons_of_mem _ hw))
                          (fun w hw hwt => hqnc w (List.mem_cons_of_mem _ hw) hwt)
                          (fun w hw hwt => hqnb w (List.mem_cons_of_mem _ hw) hwt)
                  obtain ⟨d, hdVG, hd_nc, hd_nadh, hdc⟩ := hpen
                  by_contra hnot
                  have hc_cmpy : c ∈ AT.component y :=
                    Finset.mem_sdiff.mpr ⟨(AT.mem_bags_iff).mpr ⟨y, AT.tree.self_mem_subtree y, hc_bag⟩, hnot⟩
                  exact AT.toRootedTD.component_separation hAT.1 y c hc_cmpy d
                    (Finset.mem_sdiff.mpr ⟨hdVG, fun h => by rcases Finset.mem_union.mp h with h | h; exact hd_nc h; exact hd_nadh h⟩) hdc.symm
                have ha_x : a ∈ AT.bag x := AT.toRootedTD.adhesion_subset_parent_bag hpy ha_adhy
                have hc_x : c ∈ AT.bag x := AT.toRootedTD.adhesion_subset_parent_bag hpy hc_adhy
                refine ⟨Ne.symm hca, Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨mem_profile_iff.mpr ⟨Ne.symm hca, ha_x, hc_x, seg, hseg_VG, hseg_X⟩,
                    mem_pairFinset_iff.mpr ⟨Ne.symm hca, ha_adhy, hc_adhy⟩⟩))⟩
          -- Combine `hac_Ky : Ky.Adj a c` with the IH walk from `c` to `b`!
          by_cases hcb : c = b
          · subst hcb
            refine ⟨SimpleGraph.Walk.cons hac_Ky SimpleGraph.Walk.nil, ?_, ?_⟩
            · intro w hw
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl; exact ha; exact hb
            · intro w hw _
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hw
              exact hw
          · have hc_nX : c ∉ X := hc_notX_of_ne hcb
            by_cases ha_in_w2 : a ∈ w₂.support
            · let w₂' := w₂.dropUntil a ha_in_w2
              have hw2'_len : w₂'.length ≤ n := le_trans (SimpleGraph.Walk.length_dropUntil_le_length w₂ ha_in_w2) hw₂_len
              exact ih w₂' hw2'_len ha hb
                ⟨fun w hw => hpVG w (List.mem_cons_of_mem _ (hw2_sub w (SimpleGraph.Walk.support_dropUntil_subset_support w₂ ha_in_w2 hw))),
                 fun w hw hwX => hpX w (List.mem_cons_of_mem _ (hw2_sub w (SimpleGraph.Walk.support_dropUntil_subset_support w₂ ha_in_w2 hw))) hwX⟩
            · have hw2_int : InternallyDisjointFrom VG X w₂ :=
                ⟨fun w hw => hpVG w (List.mem_cons_of_mem _ (hw2_sub w hw)),
                 fun w hw hwX => by
                   rcases hpX w (List.mem_cons_of_mem _ (hw2_sub w hw)) hwX with rfl | rfl
                   · exact absurd hw ha_in_w2
                   · exact Or.inr rfl⟩
              obtain ⟨q₂, hq₂_bag, hq₂_X⟩ := ih w₂ hw₂_len hc_bag hb hw2_int
              refine ⟨SimpleGraph.Walk.cons hac_Ky q₂, ?_, ?_⟩
              · intro w hw
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact ha
                · exact hq₂_bag w hw'
              · intro w hw hwX
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact Or.inl rfl
                · rcases hq₂_X w hw' hwX with rfl | rfl
                  · exact absurd (Finset.mem_inter.mp hwX).1 hc_nX
                  · exact Or.inr rfl
  · -- (`←`): Given `q : Ky.Walk u v` internally disjoint from `X ∩ AT.bag y`, expand each edge of `Ky` to a `G`-walk.
    rintro ⟨q, hq_bag, hq_X⟩
    have hedge_expand : ∀ {a b : ℕ}, Ky.Adj a b →
        ∃ w : G.Walk a b, InternallyDisjointFrom VG X w := by
      intro a b ⟨hab_ne, hab_E⟩
      rcases Finset.mem_union.mp hab_E with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨a', _, b', _, ha'VG, hb'VG, hG, hsym, _⟩ := (hAT.2 y s(a, b)).mp h1
          have hGab : G.Adj a b := by
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hG; exact hG.symm
          have haVG : a ∈ VG := by
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha'VG; exact hb'VG
          have hbVG : b ∈ VG := by
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb'VG; exact ha'VG
          refine ⟨SimpleGraph.Walk.cons hGab SimpleGraph.Walk.nil, ?_, ?_⟩
          · intro w hw
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl; exact haVG; exact hbVG
          · intro w hw _
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            exact hw
        · exact (mem_profile_iff.mp (Finset.mem_inter.mp h2).1).2.2.2
      · obtain ⟨z, hz_ch, hmem_z⟩ := Finset.mem_biUnion.mp h3
        have htorso := mem_edges_torsoFinGraph_iff.mp (Finset.mem_inter.mp hmem_z).1
        obtain ⟨_, _, _, qz, hqzV, hqzA⟩ := htorso
        -- Every edge of `(BT.inducedBG hBT z).G` is an edge of `G`, and every vertex lies in `VG`.
        have hG_lift : ∀ {s t : ℕ}, (BT.inducedBG hBT z).G.Adj s t → G.Adj s t := by
          intro s t ⟨_, w, _, hw_e⟩
          obtain ⟨a', _, b', _, _, _, hG, hsym, _⟩ := (hAT.2 w s(s, t)).mp hw_e
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hG; exact hG.symm
        let hom : (BT.inducedBG hBT z).G →g G := { toFun := id, map_rel' := @fun _ _ h => hG_lift h }
        refine ⟨qz.map hom, ?_, ?_⟩
        · intro w hw
          have hw' : w ∈ qz.support := by simpa [hom] using hw
          have hwV : w ∈ (BT.inducedBG hBT z).verts := hqzV w hw'
          obtain ⟨t, _, hwt⟩ := (AT.mem_bags_iff).mp hwV
          exact hAT.1.1 t hwt
        · intro w hw hwX
          have hw' : w ∈ qz.support := by simpa [hom] using hw
          have hwV : w ∈ (BT.inducedBG hBT z).verts := hqzV w hw'
          have hverts_z : (BT.inducedBG hBT z).verts = AT.component z ∪ AT.adhesion z := by
            have h1 := ofAnnotatedTD_inducedBG_sdiff_bnd hAT z
            have h2 : (BT.inducedBG hBT z).bnd = AT.adhesion z := ofAnnotatedTD_bAdhesion z
            have h3 : (BT.inducedBG hBT z).bnd ⊆ (BT.inducedBG hBT z).verts := (BT.inducedBG hBT z).bnd_sub
            rw [← h1, ← h2, Finset.sdiff_union_of_subset h3]
          have hwA : w ∈ (X ∩ AT.component z) ∪ AT.adhesion z := by
            rcases Finset.mem_union.mp (hverts_z ▸ hwV) with hc | ha
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwX, hc⟩)
            · exact Finset.mem_union_right _ ha
          exact hqzA w hw' hwA
    -- Expand `q.toPath` by induction into a walk in `G[VG]` internally disjoint from `X`.
    suffices hexp : ∀ {a b : ℕ} (r : Ky.Walk a b), r.IsPath →
        InternallyDisjointFrom (AT.bag y) (X ∩ AT.bag y) r →
        ∃ p : G.Walk a b, InternallyDisjointFrom VG X p by
      let qp := q.toPath
      have hqp_sub : ∀ w ∈ qp.1.support, w ∈ q.support := fun w hw => SimpleGraph.Walk.support_toPath_subset_support q hw
      exact mem_profile_iff.mpr ⟨hne, hu, hv, hexp qp.1 qp.2
        ⟨fun w hw => hq_bag w (hqp_sub w hw), fun w hw hwX => hq_X w (hqp_sub w hw) hwX⟩⟩
    intro a b r hrp ⟨hr_bag, hr_X⟩
    induction r with
    | @nil a₀ =>
      exact ⟨SimpleGraph.Walk.nil, fun w hw => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ hAT.1.1 y (hr_bag a₀ List.mem_cons_self),
        fun w hw _ => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact Or.inl hw⟩
    | @cons a₀ a₁ b₀ h01 rest ih =>
      obtain ⟨w01, hw01VG, hw01X⟩ := hedge_expand h01
      by_cases ha₁b : a₁ = b₀
      · subst ha₁b; exact ⟨w01, hw01VG, hw01X⟩
      · have ha₁_nX : a₁ ∉ X := fun ha₁X => by
          have ha₁_bag : a₁ ∈ AT.bag y := hr_bag a₁ (List.mem_cons_of_mem _ rest.start_mem_support)
          rcases hr_X a₁ (List.mem_cons_of_mem _ rest.start_mem_support) (Finset.mem_inter.mpr ⟨ha₁X, ha₁_bag⟩) with h1 | h2
          · exact (Ky.ne_of_adj h01).symm h1
          · exact ha₁b h2
        have ha0_not_in : a₀ ∉ rest.support := (List.nodup_cons.mp hrp.support_nodup).1
        obtain ⟨wrest, hwrestVG, hwrestX⟩ := ih hrp.of_cons
          (fun w hw => hr_bag w (List.mem_cons_of_mem _ hw))
          (fun w hw hwX => by
            rcases hr_X w (List.mem_cons_of_mem _ hw) hwX with rfl | rfl
            · exact absurd hw ha0_not_in
            · exact Or.inr rfl)
        refine ⟨w01.append wrest, ?_, ?_⟩
        · intro w hw
          rcases hmem_append w01 wrest hw with h1 | h2
          · exact hw01VG w h1
          · exact hwrestVG w h2
        · intro w hw hwX
          rcases hmem_append w01 wrest hw with h1 | h2
          · rcases hw01X w h1 hwX with rfl | rfl
            · exact Or.inl rfl
            · exact absurd hwX ha₁_nX
          · rcases hwrestX w h2 hwX with rfl | rfl
            · exact absurd hwX ha₁_nX
            · exact Or.inr rfl

end ProfileAndClaimA10

/-! ## Section 3: Exact Blockage Characterization from `profile` -/

section BlockageTest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact profile test for blockage candidates** (`[Dyn2023]`):
For `x ∉ Tpref`, `x` is a blockage candidate iff either `bag(x) ⊆ X` and every distinct pair in
`bag(x)` belongs to `profile(x)` (clique blockage), or there exists `u ∈ bag(x) \ X` connected in
`profile(x)` to every other `v ∈ bag(x)` (component blockage). -/
def IsProfileBlockage (G : SimpleGraph ℕ) (VG X : Finset ℕ) (AT : AnnotatedTD V)
    (Tpref : Finset V) (x : V) : Prop :=
  x ∉ Tpref ∧
  ((AT.bag x ⊆ X ∧ ∀ u ∈ AT.bag x, ∀ v ∈ AT.bag x, u ≠ v → s(u, v) ∈ profile G VG X AT x) ∨
   (∃ u ∈ AT.bag x \ X, ∀ v ∈ AT.bag x, v ≠ u → s(u, v) ∈ profile G VG X AT x))

theorem isBlockageCandidate_iff_isProfileBlockage {G : SimpleGraph ℕ} {VG X : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) {Tpref : Finset V} {x : V} :
    IsBlockageCandidate G VG AT.toRootedTD Tpref X x ↔ IsProfileBlockage G VG X AT Tpref x := by
  have hmem_append : ∀ {H : SimpleGraph ℕ} {a b c : ℕ}
      (p : H.Walk a b) (q : H.Walk b c) {w : ℕ}, w ∈ (p.append q).support →
      w ∈ p.support ∨ w ∈ q.support := by
    intro H a b c p q w hw
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
    rcases hw with h | h; exact Or.inl h; exact Or.inr (List.mem_of_mem_tail h)
  constructor
  · rintro ⟨hx, ⟨C, hCVG, hCconn, ⟨u, hu⟩, hsub⟩ | ⟨hbagX, hclq⟩⟩
    · obtain ⟨hu_bag, huC⟩ := Finset.mem_inter.mp hu
      have hC_sub_VG : C ⊆ VG := fun w hw => (Finset.mem_sdiff.mp (hCVG hw)).1
      have hC_disj_X : Disjoint C X := Finset.disjoint_left.mpr fun w hw => (Finset.mem_sdiff.mp (hCVG hw)).2
      refine ⟨hx, Or.inr ⟨u, Finset.mem_sdiff.mpr ⟨hu_bag, Finset.disjoint_left.mp hC_disj_X huC⟩, fun v hv hne => ?_⟩⟩
      -- Walk from `u ∈ C` to `v ∈ closedNeigh G VG C` staying inside `C` except possibly at `v`!
      have hreach : ∃ b ∈ C, ∃ qv : G.Walk b v,
          (∀ w ∈ qv.support, w ∈ VG) ∧ ∀ w ∈ qv.support, w ≠ v → w ∈ C := by
        rcases Finset.mem_union.mp (hsub hv) with hvC | hvN
        · exact ⟨v, hvC, SimpleGraph.Walk.nil,
            fun w hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hC_sub_VG hvC,
            fun w hw hnev => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact absurd hw hnev⟩
        · obtain ⟨hvVG, _, b, hbC, hbv⟩ := mem_openNeigh_iff.mp hvN
          refine ⟨b, hbC, SimpleGraph.Walk.cons hbv SimpleGraph.Walk.nil, ?_, ?_⟩
          · intro w hw
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl; exact hC_sub_VG hbC; exact hvVG
          · intro w hw hnev
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl; exact hbC; exact absurd rfl hnev
      obtain ⟨b, hbC, qv, hqvVG, hqvC⟩ := hreach
      obtain ⟨pC⟩ := hCconn.preconnected ⟨u, huC⟩ ⟨b, hbC⟩
      let qC : G.Walk u b := pC.map (SimpleGraph.Embedding.induce _).toHom
      refine mem_profile_iff.mpr ⟨hne.symm, hu_bag, hv, qC.append qv, ?_, ?_⟩
      · intro w hw
        rcases hmem_append qC qv hw with h1 | h2
        · exact hC_sub_VG (RootedTD.mem_pred_of_mem_support_induce pC h1)
        · exact hqvVG w h2
      · intro w hw hwX
        rcases hmem_append qC qv hw with h1 | h2
        · exact absurd hwX (Finset.disjoint_left.mp hC_disj_X (RootedTD.mem_pred_of_mem_support_induce pC h1))
        · by_cases hwv : w = v
          · exact Or.inr hwv
          · exact absurd hwX (Finset.disjoint_left.mp hC_disj_X (hqvC w h2 hwv))
    · refine ⟨hx, Or.inl ⟨hbagX, fun u hu v hv hne => ?_⟩⟩
      exact (mem_profile_iff_torso_of_bag_subset hbagX).mpr ⟨hu, hv, hclq u hu v hv hne⟩
  · rintro ⟨hx, ⟨hbagX, hclq⟩ | ⟨u, hu, hall⟩⟩
    · refine ⟨hx, Or.inr ⟨hbagX, fun u hu v hv hne => ?_⟩⟩
      exact ((mem_profile_iff_torso_of_bag_subset hbagX).mp (hclq u hu v hv hne)).2.2
    · obtain ⟨hu_bag, hu_nX⟩ := Finset.mem_sdiff.mp hu
      have huVG : u ∈ VG := hAT.1.1 x hu_bag
      -- Take `C` to be the connected component of `u` in `G[VG \ X]`!
      let C : Finset ℕ := (VG \ X).filter fun w => ∃ p : G.Walk u w, ∀ z ∈ p.support, z ∈ VG \ X
      have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huVG, hu_nX⟩, SimpleGraph.Walk.nil,
        fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ Finset.mem_sdiff.mpr ⟨huVG, hu_nX⟩⟩
      have hC_sub : C ⊆ VG \ X := Finset.filter_subset _ _
      have hC_conn : (G.induce (C : Set ℕ)).Connected := by
        have hreach : ∀ (a : C), (G.induce (C : Set ℕ)).Reachable ⟨u, huC⟩ a := by
          intro ⟨a, haC⟩
          obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp haC
          have hpC : ∀ z ∈ p.support, z ∈ C := fun z hz =>
            Finset.mem_filter.mpr ⟨hp z hz, p.takeUntil z hz, fun w hw =>
              hp w (SimpleGraph.Walk.support_takeUntil_subset_support p hz hw)⟩
          exact ⟨p.induce (C : Set ℕ) hpC⟩
        exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨u, huC⟩⟩ }
      have hbag_sub_N : AT.bag x ⊆ closedNeigh G VG C := by
        intro v hv
        by_cases hvu : v = u
        · exact Finset.mem_union_left _ (hvu ▸ huC)
        · obtain ⟨_, _, _, p, hpVG, hpX⟩ := mem_profile_iff.mp (hall v hv hvu)
          let q := p.toPath
          have hq_sub : ∀ w ∈ q.1.support, w ∈ p.support := fun w hw => SimpleGraph.Walk.support_toPath_subset_support p hw
          have hq_avoid : ∀ w ∈ q.1.support, w ≠ v → w ∈ VG \ X := fun w hw hne =>
            Finset.mem_sdiff.mpr ⟨hpVG w (hq_sub w hw), fun hwX => by
              rcases hpX w (hq_sub w hw) hwX with rfl | rfl
              · exact hu_nX hwX
              · exact hne rfl⟩
          -- Extract penultimate vertex `d` on `q` before `v` (`d ∈ C` and `G.Adj d v`)!
          have hpen : ∃ d ∈ C, G.Adj d v := by
            suffices hsuf : ∀ {s t : ℕ} (r : G.Walk s t), r.IsPath → s ≠ t →
                (∀ w ∈ r.support, w ≠ t → w ∈ VG \ X) →
                (∃ p0 : G.Walk u s, ∀ z ∈ p0.support, z ∈ VG \ X) →
                ∃ d ∈ C, G.Adj d t from
              hsuf q.1 q.2 (Ne.symm hvu) hq_avoid ⟨SimpleGraph.Walk.nil, fun z hz => by
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ Finset.mem_sdiff.mpr ⟨huVG, hu_nX⟩⟩
            intro s t r hrp hst hravoid ⟨p0, hp0⟩
            induction r with
            | nil => exact absurd rfl hst
            | @cons s₀ s₁ t₀ h01 rest ihr =>
              have hs₀_mem : s₀ ∈ VG \ X := hravoid s₀ List.mem_cons_self hst
              by_cases hs₁t : s₁ = t₀
              · subst hs₁t
                exact ⟨s₀, Finset.mem_filter.mpr ⟨hs₀_mem, p0, hp0⟩, h01⟩
              · have hs₁_mem : s₁ ∈ VG \ X := hravoid s₁ (List.mem_cons_of_mem _ rest.start_mem_support) hs₁t
                refine ihr hrp.of_cons hs₁t
                  (fun w hw hwt => hravoid w (List.mem_cons_of_mem _ hw) hwt)
                  (p0.concat h01) (fun z hz => ?_)
                rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
                rcases hz with h1 | rfl; exact hp0 z h1; exact hs₁_mem
          obtain ⟨d, hdC, hdv⟩ := hpen
          by_cases hvC : v ∈ C
          · exact Finset.mem_union_left _ hvC
          · exact Finset.mem_union_right _ (mem_openNeigh_iff.mpr ⟨hAT.1.1 x hv, hvC, d, hdC, hdv⟩)
      exact ⟨hx, Or.inl ⟨C, hC_sub, hC_conn, ⟨u, Finset.mem_inter.mpr ⟨hu_bag, huC⟩⟩, hbag_sub_N⟩⟩

end BlockageTest

section Lemma4_23

variable {V : Type*} [Fintype V] [DecidableEq V]

end Lemma4_23

end MinorDecomp.Dyn
