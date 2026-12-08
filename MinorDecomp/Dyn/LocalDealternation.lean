module

public import MinorDecomp.Dyn.Reorganize
import MinorDecomp.Wram.FastArithHook

/-!
# Local Dealternation Lemma (`[BP22, Lemma 7.13, §7.5]`)

This file proves the **Local Dealternation Lemma** (`lemma_7_13`) of Bojańczyk and Pilipczuk,
*Optimizing tree decompositions in MSO* (LMCS Vol. 18(1), 2022, paper 26; `arXiv:1701.06937v5`,
Section 7.5):

* **Claim 7.14** (`claim_7_14`): in a reduced elimination forest `F`, any tree factor contained in
  `U ∪ W` is monochromatic, and shares the color of its parent if the parent lies in `U ∪ W`.
* **Claim 7.15** (`claim_7_15`): for `|X| ≤ k + 1`, `fact_F(U ∪ W)` has at most `k + 2` forest
  factors and at most `2 * k + 1` context factors.
* **Claim 7.16** (`claim_7_16`): for every forest factor `A ∈ fact_F(U ∪ W)`, `A ∩ U` is either
  empty or a forest factor in `F`.
* **Claim 7.17** (`claim_7_17`): for every context factor `B ∈ fact_F(U ∪ W)` with spine
  `v_0, …, v_t`, every off-spine subtree attached to `v_j` inside `B` is monochromatic of `v_j`'s
  color, so each slice `C_j` is a monochromatic context factor.
* **Claim 7.18** (`claim_7_18`): at most `ℓ + 1` spine vertices of `B` are important (the bottom
  vertex `v_t` plus those dropping a separator vertex from `inducedAdhesion`).
* **Boundary peeling**: in a maximal non-important subpath `S' = [lo .. hi]`, we peel off the
  maximal monochromatic prefix `[lo .. p_top]` and the maximal monochromatic suffix
  `[p_bot .. hi]` (leaving both untouched as at most `2` monochromatic context factors), and
  reorganize only the strictly interior subpath `[p_top + 1 .. p_bot - 1]` (when
  `p_top + 1 < p_bot`) as an `InteriorSpine sep F`. So the monochromatic parent-child edges at the
  ends of `S'` stay, which keeps `(LD2)` and `(LD3)`.
* **Folding over disjoint interior spines** (`reorgList_exists`): folds `InteriorSpine.reorgStep_exists`
  and `InteriorSpine.transportDisjoint` over all extracted interior spines across all context
  factors of `fact_F(U ∪ W)`.
* **Lemma 7.13** (`lemma_7_13`): given a separation `sep = (U, X, W)` with `|X| ≤ k + 1`,
  `TreewidthAtMost G VG k`, and a reduced optimum-width elimination forest `F`, produces a reduced
  optimum-width elimination forest `F'` with `(F'.maxFactorization sep.U).card ≤ 8 * (k + 1) ^ 3`
  preserving all monochromatic `U'`-factors (`U' ⊆ U`) and `W'`-factors (`W' ⊆ W`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Claims 7.14, 7.15, 7.16 (`[BP22, §7.5]`) -/

section BasicClaims

variable {G : SimpleGraph ℕ} {VG : Finset ℕ} {sep : Separation G VG} {F : RootedForest ↥VG}

/-- **Claim 7.14** (`[BP22, §7.5]`): in a reduced elimination forest `F`, every tree factor
`F.subtree u ⊆ U ∪ W` is monochromatic (`⊆ U` or `⊆ W`). -/
theorem claim_7_14 (hred : IsReduced G VG F) {u : ↥VG} (hsub : F.subtree u ⊆ sep.U ∪ sep.W) :
    F.subtree u ⊆ sep.U ∨ F.subtree u ⊆ sep.W :=
  lemma_7_9 hred u hsub sep.disj_UW sep.no_edge

/-- Color consequence of Claim 7.14: every vertex in `F.subtree u` has the same color as `u`. -/
lemma claim_7_14_color (hred : IsReduced G VG F) {u : ↥VG}
    (hsub : F.subtree u ⊆ sep.U ∪ sep.W) {d : ↥VG} (hd : d ∈ F.subtree u) :
    sep.color d = sep.color u := by
  rcases claim_7_14 hred hsub with hU | hW
  · rw [sep.color_eq_true_iff.mpr (hU hd), sep.color_eq_true_iff.mpr (hU (F.self_mem_subtree u))]
  · rw [(sep.color_eq_false_iff_mem_W (hsub hd)).mpr (hW hd),
      (sep.color_eq_false_iff_mem_W (hsub (F.self_mem_subtree u))).mpr (hW (F.self_mem_subtree u))]

/-- Parent-color consequence of Claim 7.14: if `F.subtree u ⊆ U ∪ W` and `F.parent u = some p`
with `p ∈ U ∪ W`, then `sep.color p = sep.color u`. -/
lemma claim_7_14_parent (hred : IsReduced G VG F) {u p : ↥VG}
    (hsub : F.subtree u ⊆ sep.U ∪ sep.W) (hp : F.parent u = some p) (hpUW : p ∈ sep.U ∪ sep.W) :
    sep.color p = sep.color u := by
  obtain ⟨d, hud, hadj⟩ := hred p u hp
  have hd_sub : d ∈ F.subtree u := (F.mem_subtree_iff).mpr hud
  exact (sep.same_color_of_adj hpUW (hsub hd_sub) hadj).trans (claim_7_14_color hred hsub hd_sub)

/-- **Claim 7.15** (`[BP22, §7.5]`): when `|X| ≤ k + 1`, `F.maxFactorization (U ∪ W)` contains
at most `k + 2` forest factors and at most `2 * k + 1` context factors. -/
theorem claim_7_15 (sep : Separation G VG) (F : RootedForest ↥VG) {k : ℕ}
    (hX : sep.X.card ≤ k + 1) :
    letI := Classical.decPred F.IsForestFactor
    letI := Classical.decPred F.IsContextFactor
    ((F.maxFactorization (sep.U ∪ sep.W)).filter F.IsForestFactor).card ≤ k + 2 ∧
    ((F.maxFactorization (sep.U ∪ sep.W)).filter F.IsContextFactor).card ≤ 2 * k + 1 := by
  classical
  have hdisj : Disjoint sep.X (sep.U ∪ sep.W) :=
    Finset.disjoint_union_right.mpr ⟨sep.disj_UX.symm, sep.disj_XW⟩
  have hcov : sep.X ∪ (sep.U ∪ sep.W) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hv : v ∈ sep.U ∪ sep.X ∪ sep.W := by rw [sep.cover]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hUX | hW
    · rcases Finset.mem_union.mp hUX with hU | hX'
      · exact Or.inr (Or.inl hU)
      · exact Or.inl hX'
    · exact Or.inr (Or.inr hW)
  have ⟨hfor, hctx⟩ := F.lemma_7_3 hdisj hcov
  exact ⟨by omega, by omega⟩

/-- **Claim 7.16** (`[BP22, §7.5]`): for any forest factor `A ⊆ U ∪ W` in a reduced elimination
forest `F`, if `A ∩ U` is nonempty then `A ∩ U` is a forest factor in `F`. -/
theorem claim_7_16 (hred : IsReduced G VG F) {A : Finset ↥VG}
    (hAfor : F.IsForestFactor A) (hAsub : A ⊆ sep.U ∪ sep.W) (hne : (A ∩ sep.U).Nonempty) :
    F.IsForestFactor (A ∩ sep.U) := by
  rcases hAfor with ⟨R, hRne, hsib, rfl⟩
  let RU : Finset ↥VG := R.filter fun r => r ∈ sep.U
  have heq : R.biUnion F.subtree ∩ sep.U = RU.biUnion F.subtree := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion, RU, Finset.mem_filter]
    constructor
    · rintro ⟨⟨r, hrR, hrx⟩, hxU⟩
      have hrsub : F.subtree r ⊆ sep.U ∪ sep.W := fun z hz =>
        hAsub (Finset.mem_biUnion.mpr ⟨r, hrR, hz⟩)
      have hcol : sep.color r = true :=
        (claim_7_14_color hred hrsub hrx).symm.trans (sep.color_eq_true_iff.mpr hxU)
      exact ⟨r, ⟨hrR, sep.color_eq_true_iff.mp hcol⟩, hrx⟩
    · rintro ⟨r, ⟨hrR, hrU⟩, hrx⟩
      have hrsub : F.subtree r ⊆ sep.U ∪ sep.W := fun z hz =>
        hAsub (Finset.mem_biUnion.mpr ⟨r, hrR, hz⟩)
      have hcol : sep.color x = true :=
        (claim_7_14_color hred hrsub hrx).trans (sep.color_eq_true_iff.mpr hrU)
      exact ⟨⟨r, hrR, hrx⟩, sep.color_eq_true_iff.mp hcol⟩
  have hRUne : RU.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [heq] at hx
    obtain ⟨r, hr, _⟩ := Finset.mem_biUnion.mp hx
    exact ⟨r, hr⟩
  refine ⟨RU, hRUne, fun a ha b hb =>
    hsib a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1, heq⟩

end BasicClaims

/-! ## Spine of a context factor and Claims 7.17–7.18 (`[BP22, §7.5]`) -/

/-- Spine data for a context factor `B = F.subtree r \ R.biUnion F.subtree ⊆ sep.U ∪ sep.W`
whose appendix roots `R` share parent `s ∈ B`. -/
structure ContextSpine {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (sep : Separation G VG) (F : RootedForest ↥VG) where
  B : Finset ↥VG
  r : ↥VG
  s : ↥VG
  R : Finset ↥VG
  hRne : R.Nonempty
  hparR : ∀ a ∈ R, F.parent a = some s
  hrs : F.Ancestor r s
  hsB : s ∈ B
  hBeq : B = F.subtree r \ R.biUnion F.subtree
  hBsub : B ⊆ sep.U ∪ sep.W

namespace ContextSpine

variable {G : SimpleGraph ℕ} {VG : Finset ℕ} {sep : Separation G VG} {F : RootedForest ↥VG}
variable (cs : ContextSpine sep F)

/-- Spine length `t = depth(s) - depth(r)` (so there are `t + 1` spine vertices `v_0, …, v_t`). -/
private noncomputable def t : ℕ := F.depth cs.s - F.depth cs.r

private lemma step_t_eq : F.step^[cs.t] (some cs.s) = some cs.r := by
  rcases cs.hrs with ⟨k, hk⟩
  have hd := F.depth_add_of_step hk
  have hkt : k = cs.t := by unfold t; omega
  rwa [← hkt]

private lemma step_le_t_ne_none {d : ℕ} (hd : d ≤ cs.t) : F.step^[d] (some cs.s) ≠ none := by
  intro hnone
  have h1 := cs.step_t_eq
  rw [show cs.t = (cs.t - d) + d by omega, Function.iterate_add_apply, hnone,
    F.step_iterate_none] at h1
  cases h1

/-- The `j`-th spine vertex `v_j` (`0 ≤ j ≤ t`), from `v_0 = r` down to `v_t = s`. -/
private noncomputable def v (j : Fin (cs.t + 1)) : ↥VG :=
  Option.get (F.step^[cs.t - j.1] (some cs.s))
    ((Option.isSome_iff_ne_none).mpr (cs.step_le_t_ne_none (Nat.sub_le _ _)))

private lemma step_eq_some_v (j : Fin (cs.t + 1)) :
    F.step^[cs.t - j.1] (some cs.s) = some (cs.v j) := by
  unfold v
  exact (Option.some_get _).symm

private lemma v_zero : cs.v ⟨0, Nat.zero_lt_succ _⟩ = cs.r := by
  have h1 := cs.step_eq_some_v ⟨0, Nat.zero_lt_succ _⟩
  simp only [Nat.sub_zero, cs.step_t_eq] at h1
  exact (Option.some.inj h1).symm

private lemma v_last : cs.v ⟨cs.t, Nat.lt_succ_self _⟩ = cs.s := by
  have h1 := cs.step_eq_some_v ⟨cs.t, Nat.lt_succ_self _⟩
  simp only [Nat.sub_self, Function.iterate_zero, id_eq] at h1
  exact (Option.some.inj h1).symm

private lemma v_parent_succ (j : Fin (cs.t + 1)) (hj : j.1 + 1 < cs.t + 1) :
    F.parent (cs.v ⟨j.1 + 1, hj⟩) = some (cs.v j) := by
  have h1 := cs.step_eq_some_v j
  have h2 := cs.step_eq_some_v ⟨j.1 + 1, hj⟩
  have heq : cs.t - j.1 = (cs.t - (j.1 + 1)) + 1 := by omega
  rw [heq, Function.iterate_succ_apply', h2] at h1
  exact h1

private lemma ancestor_v_of_le {i j : Fin (cs.t + 1)} (hij : i ≤ j) :
    F.Ancestor (cs.v i) (cs.v j) := by
  refine ⟨j.1 - i.1, ?_⟩
  have h1 := cs.step_eq_some_v i
  have h2 := cs.step_eq_some_v j
  have hi2 := i.2
  have hj2 := j.2
  change i.1 ≤ j.1 at hij
  have heq : cs.t - i.1 = (j.1 - i.1) + (cs.t - j.1) := by omega
  rw [heq, Function.iterate_add_apply, h2] at h1
  exact h1

private lemma depth_v (j : Fin (cs.t + 1)) : F.depth (cs.v j) = F.depth cs.r + j.1 := by
  have h1 := F.depth_add_of_step (cs.step_eq_some_v j)
  have h2 := F.depth_add_of_step cs.step_t_eq
  have hj2 := j.2
  omega

private lemma v_mem_B (j : Fin (cs.t + 1)) : cs.v j ∈ cs.B := by
  rw [cs.hBeq]
  have hr_anc : F.Ancestor cs.r (cs.v j) := by
    rw [← cs.v_zero]
    exact cs.ancestor_v_of_le (Fin.zero_le j)
  have hjs : F.Ancestor (cs.v j) cs.s := by
    rw [← cs.v_last]
    exact cs.ancestor_v_of_le (by change j.1 ≤ cs.t; omega)
  refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hr_anc, fun hjR => ?_⟩
  have hs_for : F.IsForestFactor (cs.R.biUnion F.subtree) :=
    ⟨cs.R, cs.hRne, fun a ha b hb => (cs.hparR a ha).trans (cs.hparR b hb).symm, rfl⟩
  have hsR : cs.s ∈ cs.R.biUnion F.subtree := F.isForestFactor_downwards_closed hs_for hjR hjs
  exact (Finset.mem_sdiff.mp (cs.hBeq ▸ cs.hsB)).2 hsR

private lemma v_in_UW (j : Fin (cs.t + 1)) : cs.v j ∈ sep.U ∪ sep.W :=
  cs.hBsub (cs.v_mem_B j)

/-- **Claim 7.17** (`[BP22, §7.5]`): for `j < t`, every child `c ≠ v_{j+1}` of `v_j` has
`F.subtree c ⊆ B ⊆ U ∪ W` and is monochromatic of color `sep.color (v_j)`. -/
private lemma claim_7_17_lt (hred : IsReduced G VG F) (j : Fin (cs.t + 1)) (hj : j.1 < cs.t)
    {c : ↥VG} (hc : F.parent c = some (cs.v j)) (hne : c ≠ cs.v ⟨j.1 + 1, by omega⟩) :
    F.subtree c ⊆ cs.B ∧ ∀ d ∈ F.subtree c, d ∈ sep.U ∪ sep.W ∧ sep.color d = sep.color (cs.v j) := by
  have hsubB : F.subtree c ⊆ cs.B := by
    intro d hd
    rw [cs.hBeq]
    have hrd : F.Ancestor cs.r d := by
      have hrj : F.Ancestor cs.r (cs.v j) := cs.v_zero ▸ cs.ancestor_v_of_le (Fin.zero_le j)
      exact F.ancestor_trans hrj (F.ancestor_trans (F.ancestor_of_parent hc) ((F.mem_subtree_iff).mp hd))
    refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hrd, fun hdR => ?_⟩
    obtain ⟨a, haR, had⟩ := Finset.mem_biUnion.mp hdR
    have hv1s : F.Ancestor (cs.v ⟨j.1 + 1, by omega⟩) cs.s := by
      rw [← cs.v_last]
      exact cs.ancestor_v_of_le (by change j.1 + 1 ≤ cs.t; omega)
    have hv1d : F.Ancestor (cs.v ⟨j.1 + 1, by omega⟩) d :=
      F.ancestor_trans hv1s (F.ancestor_trans (F.ancestor_of_parent (cs.hparR a haR))
        ((F.mem_subtree_iff).mp had))
    have hpeq : F.parent c = F.parent (cs.v ⟨j.1 + 1, by omega⟩) :=
      hc.trans (cs.v_parent_succ j (by omega)).symm
    exact Finset.disjoint_left.mp (F.disjoint_subtree_of_parent_eq_ne hpeq hne)
      hd ((F.mem_subtree_iff).mpr hv1d)
  have hsubUW : F.subtree c ⊆ sep.U ∪ sep.W := Finset.Subset.trans hsubB cs.hBsub
  have hpcol : sep.color (cs.v j) = sep.color c :=
    claim_7_14_parent hred hsubUW hc (cs.v_in_UW j)
  refine ⟨hsubB, fun d hd => ⟨hsubUW hd, (claim_7_14_color hred hsubUW hd).trans hpcol.symm⟩⟩

/-- **Claim 7.17** (`[BP22, §7.5]`, bottom vertex `v_t = s`): every child `c ∉ R` of `s` has
`F.subtree c ⊆ B ⊆ U ∪ W` and is monochromatic of color `sep.color s`. -/
private lemma claim_7_17_last (hred : IsReduced G VG F) {c : ↥VG}
    (hc : F.parent c = some cs.s) (hnotR : c ∉ cs.R) :
    F.subtree c ⊆ cs.B ∧ ∀ d ∈ F.subtree c, d ∈ sep.U ∪ sep.W ∧ sep.color d = sep.color cs.s := by
  have hsubB : F.subtree c ⊆ cs.B := by
    intro d hd
    rw [cs.hBeq]
    have hrd : F.Ancestor cs.r d :=
      F.ancestor_trans cs.hrs (F.ancestor_trans (F.ancestor_of_parent hc) ((F.mem_subtree_iff).mp hd))
    refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hrd, fun hdR => ?_⟩
    obtain ⟨a, haR, had⟩ := Finset.mem_biUnion.mp hdR
    have hne : c ≠ a := fun hEq => hnotR (hEq ▸ haR)
    have hpeq : F.parent c = F.parent a := hc.trans (cs.hparR a haR).symm
    exact Finset.disjoint_left.mp (F.disjoint_subtree_of_parent_eq_ne hpeq hne) hd had
  have hsubUW : F.subtree c ⊆ sep.U ∪ sep.W := Finset.Subset.trans hsubB cs.hBsub
  have hpcol : sep.color cs.s = sep.color c :=
    claim_7_14_parent hred hsubUW hc (cs.hBsub cs.hsB)
  refine ⟨hsubB, fun d hd => ⟨hsubUW hd, (claim_7_14_color hred hsubUW hd).trans hpcol.symm⟩⟩

/-- Slice `C_j` attached to spine vertex `v_j` inside `B`. -/
private noncomputable def slice (j : Fin (cs.t + 1)) : Finset ↥VG :=
  if hj : j.1 < cs.t then
    F.subtree (cs.v j) \ F.subtree (cs.v ⟨j.1 + 1, by omega⟩)
  else
    F.subtree cs.s \ cs.R.biUnion F.subtree

private lemma v_mem_slice (j : Fin (cs.t + 1)) : cs.v j ∈ cs.slice j := by
  unfold slice
  split_ifs with hj
  · refine Finset.mem_sdiff.mpr ⟨F.self_mem_subtree _, fun h => ?_⟩
    have h1 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp h)
    have h2 := cs.depth_v j
    have h3 := cs.depth_v ⟨j.1 + 1, by omega⟩
    dsimp only at h3
    omega
  · have hjeq : j = ⟨cs.t, Nat.lt_succ_self _⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.not_lt.mp hj))
    rw [hjeq, cs.v_last]
    exact Finset.mem_sdiff.mpr ⟨F.self_mem_subtree _, (Finset.mem_sdiff.mp (cs.hBeq ▸ cs.hsB)).2⟩

private lemma slice_subset_B (j : Fin (cs.t + 1)) : cs.slice j ⊆ cs.B := by
  intro x hx
  unfold slice at hx
  split_ifs at hx with hj
  · obtain ⟨hxj, hnot1⟩ := Finset.mem_sdiff.mp hx
    rw [cs.hBeq]
    have hrx : F.Ancestor cs.r x :=
      F.ancestor_trans (cs.v_zero ▸ cs.ancestor_v_of_le (Fin.zero_le j)) ((F.mem_subtree_iff).mp hxj)
    refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hrx, fun hxR => ?_⟩
    obtain ⟨a, haR, hax⟩ := Finset.mem_biUnion.mp hxR
    have hv1s : F.Ancestor (cs.v ⟨j.1 + 1, by omega⟩) cs.s :=
      cs.v_last ▸ cs.ancestor_v_of_le (by change j.1 + 1 ≤ cs.t; omega)
    exact hnot1 ((F.mem_subtree_iff).mpr
      (F.ancestor_trans hv1s (F.ancestor_trans (F.ancestor_of_parent (cs.hparR a haR))
        ((F.mem_subtree_iff).mp hax))))
  · obtain ⟨hxs, hnotR⟩ := Finset.mem_sdiff.mp hx
    rw [cs.hBeq]
    exact Finset.mem_sdiff.mpr ⟨F.subtree_subset_of_ancestor cs.hrs hxs, hnotR⟩

private lemma slice_mono (hred : IsReduced G VG F) {j : Fin (cs.t + 1)} {x : ↥VG}
    (hx : x ∈ cs.slice j) : x ∈ sep.U ∪ sep.W ∧ sep.color x = sep.color (cs.v j) := by
  unfold slice at hx
  split_ifs at hx with hj
  · obtain ⟨hxj, hnot1⟩ := Finset.mem_sdiff.mp hx
    by_cases hxv : x = cs.v j
    · rw [hxv]; exact ⟨cs.v_in_UW j, rfl⟩
    · obtain ⟨c, hc, hcx⟩ := (F.strictAncestor_iff_exists_child).mp
        ⟨(F.mem_subtree_iff).mp hxj, Ne.symm hxv⟩
      have hne : c ≠ cs.v ⟨j.1 + 1, by omega⟩ := fun hEq =>
        hnot1 ((F.mem_subtree_iff).mpr (hEq ▸ hcx))
      exact (cs.claim_7_17_lt hred j hj ((F.mem_children_iff).mp hc) hne).2 x
        ((F.mem_subtree_iff).mpr hcx)
  · have hjeq : j = ⟨cs.t, Nat.lt_succ_self _⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.not_lt.mp hj))
    rw [hjeq, cs.v_last]
    obtain ⟨hxs, hnotR⟩ := Finset.mem_sdiff.mp hx
    by_cases hxs_eq : x = cs.s
    · rw [hxs_eq]; exact ⟨cs.hBsub cs.hsB, rfl⟩
    · obtain ⟨c, hc, hcx⟩ := (F.strictAncestor_iff_exists_child).mp
        ⟨(F.mem_subtree_iff).mp hxs, Ne.symm hxs_eq⟩
      have hcnotR : c ∉ cs.R := fun hcR =>
        hnotR (Finset.mem_biUnion.mpr ⟨c, hcR, (F.mem_subtree_iff).mpr hcx⟩)
      exact (cs.claim_7_17_last hred ((F.mem_children_iff).mp hc) hcnotR).2 x
        ((F.mem_subtree_iff).mpr hcx)

private lemma slice_disjoint {i j : Fin (cs.t + 1)} (hne : i ≠ j) :
    Disjoint (cs.slice i) (cs.slice j) := by
  have hlt_disj : ∀ {a b : Fin (cs.t + 1)}, a < b → Disjoint (cs.slice a) (cs.slice b) := by
    intro a b hab
    have ha : a.1 < cs.t := by have := b.2; change a.1 < b.1 at hab; omega
    have hsub_b : cs.slice b ⊆ F.subtree (cs.v ⟨a.1 + 1, by omega⟩) := by
      intro x hx
      have hxb : x ∈ F.subtree (cs.v b) := by
        unfold slice at hx
        split_ifs at hx with hb
        · exact (Finset.mem_sdiff.mp hx).1
        · have hbe : b = ⟨cs.t, Nat.lt_succ_self _⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp b.2) (Nat.not_lt.mp hb))
          rw [hbe, cs.v_last]
          exact (Finset.mem_sdiff.mp hx).1
      exact F.subtree_subset_of_ancestor (cs.ancestor_v_of_le (by change a.1 + 1 ≤ b.1; exact hab)) hxb
    rw [Finset.disjoint_left]
    intro x hxa hxb
    unfold slice at hxa
    simp only [ha, ↓reduceDIte] at hxa
    exact (Finset.mem_sdiff.mp hxa).2 (hsub_b hxb)
  rcases lt_trichotomy i j with h | h | h
  · exact hlt_disj h
  · exact absurd h hne
  · exact (hlt_disj h).symm

private lemma B_eq_biUnion_slice : cs.B = Finset.univ.biUnion cs.slice := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hxB
    rw [cs.hBeq] at hxB
    obtain ⟨hxr, hxnotR⟩ := Finset.mem_sdiff.mp hxB
    classical
    let S : Finset (Fin (cs.t + 1)) := Finset.univ.filter fun j => F.Ancestor (cs.v j) x
    have hSne : S.Nonempty := ⟨⟨0, Nat.zero_lt_succ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, cs.v_zero.symm ▸ (F.mem_subtree_iff).mp hxr⟩⟩
    obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S (fun j => j.1) hSne
    have hjx : F.Ancestor (cs.v j) x := (Finset.mem_filter.mp hjS).2
    refine ⟨j, ?_⟩
    unfold slice
    split_ifs with hjt
    · refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hjx, fun hx1 => ?_⟩
      have hmem1 : ⟨j.1 + 1, by omega⟩ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.mem_subtree_iff).mp hx1⟩
      have := hjmax ⟨j.1 + 1, by omega⟩ hmem1
      dsimp only at this
      omega
    · have hjeq : j = ⟨cs.t, Nat.lt_succ_self _⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.not_lt.mp hjt))
      rw [hjeq, cs.v_last] at hjx
      exact Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hjx, hxnotR⟩
  · rintro ⟨j, hxj⟩
    exact cs.slice_subset_B j hxj

/-- Union of slices over a contiguous interval `[lo .. hi]` of spine indices. -/
private noncomputable def intervalSlice (lo hi : Fin (cs.t + 1)) : Finset ↥VG :=
  (Finset.univ.filter fun j : Fin (cs.t + 1) => lo ≤ j ∧ j ≤ hi).biUnion cs.slice

private lemma intervalSlice_eq_lt {lo hi : Fin (cs.t + 1)} (_hle : lo ≤ hi) (hhi : hi.1 < cs.t) :
    cs.intervalSlice lo hi = F.subtree (cs.v lo) \ F.subtree (cs.v ⟨hi.1 + 1, by omega⟩) := by
  ext x
  simp only [intervalSlice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨j, ⟨hloj, hjhi⟩, hxj⟩
    have hj_lt : j.1 < cs.t := by change j.1 ≤ hi.1 at hjhi; omega
    unfold slice at hxj
    simp only [hj_lt, ↓reduceDIte] at hxj
    obtain ⟨hsub_j, hnot_j1⟩ := Finset.mem_sdiff.mp hxj
    refine ⟨F.subtree_subset_of_ancestor (cs.ancestor_v_of_le hloj) hsub_j, fun hx_hi1 => ?_⟩
    exact hnot_j1 (F.subtree_subset_of_ancestor
      (cs.ancestor_v_of_le (show ⟨j.1 + 1, by omega⟩ ≤ ⟨hi.1 + 1, by omega⟩ by
        change j.1 + 1 ≤ hi.1 + 1; change j.1 ≤ hi.1 at hjhi; omega)) hx_hi1)
  · rintro ⟨hxlo, hnot_hi1⟩
    have hxB : x ∈ cs.B := by
      rw [cs.hBeq]
      refine Finset.mem_sdiff.mpr
        ⟨F.subtree_subset_of_ancestor (cs.v_zero ▸ cs.ancestor_v_of_le (Fin.zero_le lo)) hxlo,
         fun hxR => ?_⟩
      obtain ⟨a, haR, hax⟩ := Finset.mem_biUnion.mp hxR
      have hhi1_s : F.Ancestor (cs.v ⟨hi.1 + 1, by omega⟩) cs.s :=
        cs.v_last ▸ cs.ancestor_v_of_le (by change hi.1 + 1 ≤ cs.t; omega)
      exact hnot_hi1 ((F.mem_subtree_iff).mpr
        (F.ancestor_trans hhi1_s (F.ancestor_trans (F.ancestor_of_parent (cs.hparR a haR))
          ((F.mem_subtree_iff).mp hax))))
    rw [cs.B_eq_biUnion_slice] at hxB
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxB
    refine ⟨j, ⟨?_, ?_⟩, hxj⟩
    · by_contra hlt
      have hj_lt : j < lo := not_le.mp hlt
      have hjt : j.1 < cs.t := by have := lo.2; change j.1 < lo.1 at hj_lt; omega
      unfold slice at hxj
      simp only [hjt, ↓reduceDIte] at hxj
      exact (Finset.mem_sdiff.mp hxj).2 (F.subtree_subset_of_ancestor
        (cs.ancestor_v_of_le (by change j.1 + 1 ≤ lo.1; exact hj_lt)) hxlo)
    · by_contra hgt
      have hhi_lt : hi < j := not_le.mp hgt
      have hxj_sub : x ∈ F.subtree (cs.v j) := by
        unfold slice at hxj
        split_ifs at hxj with hj_lt
        · exact (Finset.mem_sdiff.mp hxj).1
        · have hjeq : j = ⟨cs.t, Nat.lt_succ_self _⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.not_lt.mp hj_lt))
          rw [hjeq, cs.v_last]
          exact (Finset.mem_sdiff.mp hxj).1
      exact hnot_hi1 (F.subtree_subset_of_ancestor
        (cs.ancestor_v_of_le (by change hi.1 + 1 ≤ j.1; exact hhi_lt)) hxj_sub)

private lemma intervalSlice_eq_last {lo hi : Fin (cs.t + 1)} (hhi : hi.1 = cs.t) :
    cs.intervalSlice lo hi = F.subtree (cs.v lo) \ cs.R.biUnion F.subtree := by
  ext x
  simp only [intervalSlice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨j, ⟨hloj, _⟩, hxj⟩
    have hxB : x ∈ cs.B := cs.slice_subset_B j hxj
    have hxj_sub : x ∈ F.subtree (cs.v j) := by
      unfold slice at hxj
      split_ifs at hxj with hj_lt
      · exact (Finset.mem_sdiff.mp hxj).1
      · have hjeq : j = ⟨cs.t, Nat.lt_succ_self _⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.not_lt.mp hj_lt))
        rw [hjeq, cs.v_last]
        exact (Finset.mem_sdiff.mp hxj).1
    exact ⟨F.subtree_subset_of_ancestor (cs.ancestor_v_of_le hloj) hxj_sub,
      fun h => (Finset.mem_sdiff.mp (cs.hBeq ▸ hxB)).2 (Finset.mem_biUnion.mpr h)⟩
  · rintro ⟨hxlo, hnotR⟩
    have hxB : x ∈ cs.B := by
      rw [cs.hBeq]
      exact Finset.mem_sdiff.mpr
        ⟨F.subtree_subset_of_ancestor (cs.v_zero ▸ cs.ancestor_v_of_le (Fin.zero_le lo)) hxlo,
         fun h => hnotR (Finset.mem_biUnion.mp h)⟩
    rw [cs.B_eq_biUnion_slice] at hxB
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxB
    refine ⟨j, ⟨?_, by change j.1 ≤ hi.1; have := j.2; omega⟩, hxj⟩
    by_contra hlt
    have hj_lt : j < lo := not_le.mp hlt
    have hjt : j.1 < cs.t := by have := lo.2; change j.1 < lo.1 at hj_lt; omega
    unfold slice at hxj
    simp only [hjt, ↓reduceDIte] at hxj
    exact (Finset.mem_sdiff.mp hxj).2 (F.subtree_subset_of_ancestor
      (cs.ancestor_v_of_le (by change j.1 + 1 ≤ lo.1; exact hj_lt)) hxlo)

/-- Every contiguous interval `[lo .. hi]` of slices of `B` is a context factor in `F`. -/
private lemma intervalSlice_isContextFactor {lo hi : Fin (cs.t + 1)} (hle : lo ≤ hi) :
    F.IsContextFactor (cs.intervalSlice lo hi) := by
  by_cases hhi : hi.1 < cs.t
  · rw [cs.intervalSlice_eq_lt hle hhi]
    refine ⟨cs.v lo, {cs.v ⟨hi.1 + 1, by omega⟩}, Finset.singleton_nonempty _, ?_, ?_, by simp⟩
    · intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
      have hlo_hi1 : lo ≤ ⟨hi.1 + 1, by omega⟩ := by
        change lo.1 ≤ hi.1 + 1; change lo.1 ≤ hi.1 at hle; omega
      refine ⟨cs.ancestor_v_of_le hlo_hi1, fun hEq => ?_⟩
      have h1 := cs.depth_v lo
      have h2 := cs.depth_v ⟨hi.1 + 1, by omega⟩
      have hd : F.depth (cs.v lo) = F.depth (cs.v ⟨hi.1 + 1, by omega⟩) := congrArg F.depth hEq
      dsimp only at h2
      change lo.1 ≤ hi.1 at hle
      omega
  · have hhi_eq : hi.1 = cs.t := by have := hi.2; omega
    rw [cs.intervalSlice_eq_last hhi_eq]
    refine ⟨cs.v lo, cs.R, cs.hRne,
      fun a ha b hb => (cs.hparR a ha).trans (cs.hparR b hb).symm, ?_, rfl⟩
    intro a ha
    have hlos : F.Ancestor (cs.v lo) cs.s :=
      cs.v_last ▸ cs.ancestor_v_of_le (by change lo.1 ≤ cs.t; omega)
    refine ⟨F.ancestor_trans hlos (F.ancestor_of_parent (cs.hparR a ha)), fun hEq => ?_⟩
    have h1 := F.depth_le_of_ancestor hlos
    have h2 := F.depth_eq_succ_of_parent (cs.hparR a ha)
    rw [← hEq] at h2
    omega

/-- **Important vertices** on the spine of `B` (`[BP22, §7.5]`): either the bottom vertex `v_t = s`
or a vertex `v_j` (`j < t`) whose adhesion contains a separator vertex `x ∈ X` missing from
`inducedAdhesion (v_{j+1})`. -/
private def isImportant (j : Fin (cs.t + 1)) : Prop :=
  j.1 = cs.t ∨
    ∃ (hj : j.1 < cs.t) (a : ℕ) (ha : a ∈ VG),
      (⟨a, ha⟩ : ↥VG) ∈ sep.X ∧
      a ∈ inducedAdhesion G VG F (cs.v j) ∧
      a ∉ inducedAdhesion G VG F (cs.v ⟨j.1 + 1, by omega⟩)

/-- **Claim 7.18** (`[BP22, §7.5]`): if `F` has width at most `ℓ`, at most `ℓ + 1` vertices on
the spine of `B` are important. -/
private theorem claim_7_18 {ℓ : ℕ} (hw : EliminationForestWidthAtMost G VG F ℓ) :
    letI := Classical.decPred cs.isImportant
    (Finset.univ.filter cs.isImportant).card ≤ ℓ + 1 := by
  classical
  let impSet : Finset (Fin (cs.t + 1)) := Finset.univ.filter cs.isImportant
  let lastIdx : Fin (cs.t + 1) := ⟨cs.t, Nat.lt_succ_self _⟩
  let impStrict : Finset (Fin (cs.t + 1)) := impSet.filter fun j => j.1 < cs.t
  have himp_sub : impSet ⊆ insert lastIdx impStrict := by
    intro j hj
    by_cases hlt : j.1 < cs.t
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hlt⟩)
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by have := j.2; dsimp only [lastIdx]; omega)))
  -- For each `j ∈ impStrict`, pick its witness `a(j) ∈ X ∩ (adh(v_j) \ adh(v_{j+1}))`.
  have hex_wit : ∀ j ∈ impStrict, ∃ (hj : j.1 < cs.t) (a : ℕ) (ha : a ∈ VG),
      (⟨a, ha⟩ : ↥VG) ∈ sep.X ∧
      a ∈ inducedAdhesion G VG F (cs.v j) ∧
      a ∉ inducedAdhesion G VG F (cs.v ⟨j.1 + 1, by omega⟩) := by
    intro j hj
    have hlt : j.1 < cs.t := (Finset.mem_filter.mp hj).2
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 with hEq | hwit
    · omega
    · exact hwit
  let wit : Fin (cs.t + 1) → ℕ := fun j =>
    if h : j ∈ impStrict then Classical.choose (Classical.choose_spec (hex_wit j h)) else 0
  have hwit_spec : ∀ (j : Fin (cs.t + 1)) (hj : j ∈ impStrict),
      ∃ (hlt : j.1 < cs.t) (ha : wit j ∈ VG),
        (⟨wit j, ha⟩ : ↥VG) ∈ sep.X ∧
        wit j ∈ inducedAdhesion G VG F (cs.v j) ∧
        wit j ∉ inducedAdhesion G VG F (cs.v ⟨j.1 + 1, by omega⟩) := by
    intro j hj
    simp only [wit, hj, ↓reduceDIte]
    exact ⟨Classical.choose (hex_wit j hj), Classical.choose_spec (Classical.choose_spec (hex_wit j hj))⟩
  -- Every witness `wit j` is a strict ancestor of `r = v_0` and lies in `inducedAdhesion r`.
  have hwit_anc_r : ∀ (j : Fin (cs.t + 1)) (hj : j ∈ impStrict),
      ∃ (ha : wit j ∈ VG), F.Ancestor ⟨wit j, ha⟩ cs.r ∧ wit j ≠ cs.r.1 := by
    intro j hj
    obtain ⟨_, ha, haX, ha_adh, _⟩ := hwit_spec j hj
    obtain ⟨ha', hanc_j, hne_j, _, _, _⟩ := mem_inducedAdhesion_iff.mp ha_adh
    have hrj : F.Ancestor cs.r (cs.v j) := cs.v_zero ▸ cs.ancestor_v_of_le (Fin.zero_le j)
    refine ⟨ha, ?_, fun hEq => ?_⟩
    · rcases F.ancestor_total hanc_j hrj with har | hra
      · exact har
      · -- If `r ≤ a ≤ v_j`, then `a ∈ B ⊆ U ∪ W`, contradicting `a ∈ X`!
        exfalso
        have haB : (⟨wit j, ha⟩ : ↥VG) ∈ cs.B := by
          rw [cs.hBeq]
          refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hra, fun haR => ?_⟩
          have hs_for : F.IsForestFactor (cs.R.biUnion F.subtree) :=
            ⟨cs.R, cs.hRne, fun u hu v hv => (cs.hparR u hu).trans (cs.hparR v hv).symm, rfl⟩
          have hvjR : cs.v j ∈ cs.R.biUnion F.subtree :=
            F.isForestFactor_downwards_closed hs_for haR hanc_j
          exact (Finset.mem_sdiff.mp (cs.hBeq ▸ cs.v_mem_B j)).2 hvjR
        exact sep.not_mem_X_of_mem_UW (cs.hBsub haB) haX
    · have hreq : (⟨wit j, ha⟩ : ↥VG) = cs.r := Subtype.ext hEq
      exact sep.not_mem_X_of_mem_UW (cs.v_in_UW ⟨0, Nat.zero_lt_succ _⟩) (cs.v_zero ▸ hreq ▸ haX)
  have hwit_img : ∀ j ∈ impStrict, wit j ∈ inducedAdhesion G VG F cs.r := by
    intro j hj
    obtain ⟨_, ha, _, ha_adh, _⟩ := hwit_spec j hj
    obtain ⟨_, _, _, d, hvd, hadj⟩ := mem_inducedAdhesion_iff.mp ha_adh
    obtain ⟨ha', har, hner⟩ := hwit_anc_r j hj
    have hrj : F.Ancestor cs.r (cs.v j) := cs.v_zero ▸ cs.ancestor_v_of_le (Fin.zero_le j)
    exact mem_inducedAdhesion_iff.mpr ⟨ha', har, hner, d, F.ancestor_trans hrj hvd, hadj⟩
  have hwit_inj : Set.InjOn wit impStrict := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    have hlt_ne : ∀ {a b : Fin (cs.t + 1)}, a ∈ impStrict → b ∈ impStrict → a < b → wit a ≠ wit b := by
      intro a b ha_mem hb_mem hab hEq
      obtain ⟨halt, _, _, _, ha_not⟩ := hwit_spec a ha_mem
      obtain ⟨_, hb_vg, _, hb_adh, _⟩ := hwit_spec b hb_mem
      obtain ⟨_, _, _, d, hbd, hadj⟩ := mem_inducedAdhesion_iff.mp hb_adh
      obtain ⟨hb_vg', hbr, _⟩ := hwit_anc_r b hb_mem
      -- `wit b` is a strict ancestor of `v_{a+1}` and has neighbor `d ∈ subtree (v_b) ⊆ subtree (v_{a+1})`!
      have hr_a1 : F.Ancestor cs.r (cs.v ⟨a.1 + 1, by omega⟩) :=
        cs.v_zero ▸ cs.ancestor_v_of_le (Fin.zero_le _)
      have ha1_b : F.Ancestor (cs.v ⟨a.1 + 1, by omega⟩) (cs.v b) :=
        cs.ancestor_v_of_le (by change a.1 + 1 ≤ b.1; exact hab)
      have hne_a1 : wit b ≠ (cs.v ⟨a.1 + 1, by omega⟩).1 := fun hEq' => by
        obtain ⟨_, hb_vg'', hbX, _, _⟩ := hwit_spec b hb_mem
        have : (⟨wit b, hb_vg''⟩ : ↥VG) = cs.v ⟨a.1 + 1, by omega⟩ := Subtype.ext hEq'
        exact sep.not_mem_X_of_mem_UW (cs.v_in_UW _) (this ▸ hbX)
      have hb_in_a1 : wit b ∈ inducedAdhesion G VG F (cs.v ⟨a.1 + 1, by omega⟩) :=
        mem_inducedAdhesion_iff.mpr ⟨hb_vg', F.ancestor_trans hbr hr_a1, hne_a1, d,
          F.ancestor_trans ha1_b hbd, hadj⟩
      exact ha_not (hEq ▸ hb_in_a1)
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact hlt_ne hj₁ hj₂ h heq
    · exact hne h
    · exact hlt_ne hj₂ hj₁ h heq.symm
  have hstrict_le : impStrict.card ≤ ℓ :=
    le_trans (Finset.card_le_card_of_injOn wit hwit_img hwit_inj) (card_inducedAdhesion_le hw cs.r)
  calc impSet.card
      ≤ (insert lastIdx impStrict).card := Finset.card_le_card himp_sub
    _ ≤ impStrict.card + 1 := Finset.card_insert_le _ _
    _ ≤ ℓ + 1 := by omega

/-! ### Decomposition of a single context factor `B` via boundary peeling -/

/-- Decompose a maximal non-important interval `[lo .. hi]` (`lo ≤ hi < t`) by peeling off its
maximal monochromatic prefix and suffix, returning at most `2` untouched monochromatic `U`-factors
and at most `1` strictly interior `InteriorSpine sep F` whose `support ⊆ intervalSlice lo hi`. -/
private lemma decompose_nonImportant_interval (hred : IsReduced G VG F)
    {lo hi : Fin (cs.t + 1)} (hle : lo ≤ hi) (hhi_lt : hi.1 < cs.t)
    (hnonimp : ∀ j : Fin (cs.t + 1), lo ≤ j → j ≤ hi → ¬ cs.isImportant j) :
    ∃ (untouched : List (Finset ↥VG)) (optSp : Option (InteriorSpine sep F)),
      untouched.length ≤ 2 ∧
      (∀ Φ ∈ untouched, F.IsFactor Φ ∧ Φ ⊆ cs.intervalSlice lo hi ∩ sep.U) ∧
      (∀ sp, optSp = some sp → insert sp.vbot sp.body ⊆ cs.intervalSlice lo hi) ∧
      (cs.intervalSlice lo hi ∩ sep.U ⊆
        untouched.foldr (· ∪ ·) ∅ ∪ (optSp.map fun sp => sp.body ∩ sep.U).getD ∅) := by
  let col : Fin (cs.t + 1) → Bool := fun j => sep.color (cs.v j)
  -- Maximal monochromatic prefix `[lo .. p_top]` of `[lo .. hi]`.
  let prefSet : Finset (Fin (cs.t + 1)) :=
    Finset.univ.filter fun p => lo ≤ p ∧ p ≤ hi ∧ ∀ j, lo ≤ j → j ≤ p → col j = col lo
  have hlo_pref : lo ∈ prefSet := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_refl _, hle, fun j h1 h2 => by rw [le_antisymm h2 h1]⟩
  let p_top : Fin (cs.t + 1) := prefSet.max' ⟨lo, hlo_pref⟩
  have hptop_mem : p_top ∈ prefSet := Finset.max'_mem prefSet ⟨lo, hlo_pref⟩
  obtain ⟨hlo_ptop, hptop_hi, hptop_col⟩ := (Finset.mem_filter.mp hptop_mem).2
  have hpref_sub : cs.intervalSlice lo p_top ⊆ cs.intervalSlice lo hi := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, le_trans h2 hptop_hi⟩, hxj⟩
  have hpref_U : col lo = true → cs.intervalSlice lo p_top ⊆ sep.U := by
    intro hred_lo x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
    have hcx : sep.color x = true := (cs.slice_mono hred hxj).2.trans ((hptop_col j h1 h2).trans hred_lo)
    exact sep.color_eq_true_iff.mp hcx
  by_cases hfull : p_top = hi
  · -- Entire `[lo .. hi]` is monochromatic!
    by_cases hred_lo : col lo = true
    · refine ⟨[cs.intervalSlice lo p_top], none, by simp, ?_, (fun _ h => by cases h), ?_⟩
      · intro Φ hΦ
        rw [List.mem_singleton.mp hΦ]
        exact ⟨Or.inr (cs.intervalSlice_isContextFactor hlo_ptop),
          Finset.subset_inter hpref_sub (hpref_U hred_lo)⟩
      · intro x hx
        rw [hfull]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
    · refine ⟨[], none, by simp, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
      intro x hx
      exfalso
      obtain ⟨hxint, hxU⟩ := Finset.mem_inter.mp hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxint
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      have hcolj : col j = col lo := hptop_col j h1 (hfull ▸ h2)
      have hcx : col j = true := (cs.slice_mono hred hxj).2.symm.trans (sep.color_eq_true_iff.mpr hxU)
      exact hred_lo (hcolj.symm.trans hcx)
  · -- `p_top < hi`, so `col (p_top + 1) ≠ col lo`.
    have hptop_lt_hi : p_top.1 < hi.1 := by
      have hle' : p_top.1 ≤ hi.1 := hptop_hi
      have hne' : p_top.1 ≠ hi.1 := fun h => hfull (Fin.ext h)
      omega
    have hptop1_lt : p_top.1 + 1 < cs.t + 1 := by have := hi.2; omega
    let p_top1 : Fin (cs.t + 1) := ⟨p_top.1 + 1, hptop1_lt⟩
    have hptop1_diff : col p_top1 ≠ col lo := by
      intro hsame
      have hmem : p_top1 ∈ prefSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by change lo.1 ≤ p_top.1 + 1; change lo.1 ≤ p_top.1 at hlo_ptop; omega,
          by change p_top.1 + 1 ≤ hi.1; omega, fun j h1 h2 => ?_⟩
        by_cases hjeq : j = p_top1
        · exact hjeq ▸ hsame
        · exact hptop_col j h1 (by
            change j.1 ≤ p_top.1; change j.1 ≤ p_top.1 + 1 at h2
            have hne'' : j.1 ≠ p_top.1 + 1 := fun h => hjeq (Fin.ext h)
            omega)
      have hle_max : p_top1 ≤ p_top := Finset.le_max' prefSet p_top1 hmem
      change p_top.1 + 1 ≤ p_top.1 at hle_max
      omega
    -- Maximal monochromatic suffix `[p_bot .. hi]` of `[lo .. hi]`.
    let sufSet : Finset (Fin (cs.t + 1)) :=
      Finset.univ.filter fun p => lo ≤ p ∧ p ≤ hi ∧ ∀ j, p ≤ j → j ≤ hi → col j = col hi
    have hhi_suf : hi ∈ sufSet := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hle, le_refl _, fun j h1 h2 => by rw [le_antisymm h2 h1]⟩
    let p_bot : Fin (cs.t + 1) := sufSet.min' ⟨hi, hhi_suf⟩
    have hpbot_mem : p_bot ∈ sufSet := Finset.min'_mem sufSet ⟨hi, hhi_suf⟩
    obtain ⟨hlo_pbot, hpbot_hi, hpbot_col⟩ := (Finset.mem_filter.mp hpbot_mem).2
    have hptop1_le_pbot : p_top1.1 ≤ p_bot.1 := by
      by_contra hgt
      have hpbot_le_ptop : p_bot ≤ p_top := by change p_bot.1 ≤ p_top.1; dsimp only [p_top1] at hgt; omega
      have h1 : col p_top = col hi := hpbot_col p_top hpbot_le_ptop hptop_hi
      have h2 : col p_top1 = col hi := hpbot_col p_top1
        (by change p_bot.1 ≤ p_top.1 + 1; change p_bot.1 ≤ p_top.1 at hpbot_le_ptop; omega)
        (by change p_top.1 + 1 ≤ hi.1; omega)
      have h3 : col p_top = col lo := hptop_col p_top hlo_ptop (le_refl _)
      exact hptop1_diff ((h2.trans h1.symm).trans h3)
    have hsuf_sub : cs.intervalSlice p_bot hi ⊆ cs.intervalSlice lo hi := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hlo_pbot h1, h2⟩, hxj⟩
    have hsuf_U : col hi = true → cs.intervalSlice p_bot hi ⊆ sep.U := by
      intro hred_hi x hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      have hcx : sep.color x = true := (cs.slice_mono hred hxj).2.trans ((hpbot_col j h1 h2).trans hred_hi)
      exact sep.color_eq_true_iff.mp hcx
    let untouched : List (Finset ↥VG) :=
      (if col lo = true then [cs.intervalSlice lo p_top] else []) ++
      (if col hi = true then [cs.intervalSlice p_bot hi] else [])
    have huntouched_len : untouched.length ≤ 2 := by
      dsimp only [untouched]
      split_ifs <;> simp
    have huntouched_fac : ∀ Φ ∈ untouched, F.IsFactor Φ ∧ Φ ⊆ cs.intervalSlice lo hi ∩ sep.U := by
      intro Φ hΦ
      dsimp only [untouched] at hΦ
      rw [List.mem_append] at hΦ
      rcases hΦ with hL | hR
      · split_ifs at hL with hred_lo
        · rw [List.mem_singleton.mp hL]
          exact ⟨Or.inr (cs.intervalSlice_isContextFactor hlo_ptop),
            Finset.subset_inter hpref_sub (hpref_U hred_lo)⟩
        · cases hL
      · split_ifs at hR with hred_hi
        · rw [List.mem_singleton.mp hR]
          exact ⟨Or.inr (cs.intervalSlice_isContextFactor hpbot_hi),
            Finset.subset_inter hsuf_sub (hsuf_U hred_hi)⟩
        · cases hR
    have hmem_untouched_pref : ∀ {x : ↥VG}, col lo = true → x ∈ cs.intervalSlice lo p_top →
        x ∈ untouched.foldr (· ∪ ·) ∅ := by
      intro x hred_lo hx
      dsimp only [untouched]
      simp only [hred_lo, ↓reduceIte, List.cons_append, List.nil_append, List.foldr_cons]
      exact Finset.mem_union_left _ hx
    have hmem_untouched_suf : ∀ {x : ↥VG}, col hi = true → x ∈ cs.intervalSlice p_bot hi →
        x ∈ untouched.foldr (· ∪ ·) ∅ := by
      intro x hred_hi hx
      dsimp only [untouched]
      split_ifs with hred_lo
      · simp only [List.cons_append, List.nil_append, List.foldr_cons]
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
      · simp only [List.nil_append, List.foldr_cons]
        exact Finset.mem_union_left _ hx
    by_cases htwo : p_top1.1 = p_bot.1
    · -- Only 2 monochromatic runs `[lo .. p_top]` and `[p_bot .. hi]`; no `InteriorSpine` needed.
      refine ⟨untouched, none, huntouched_len, huntouched_fac, (fun _ h => by cases h), ?_⟩
      intro x hx
      obtain ⟨hxint, hxU⟩ := Finset.mem_inter.mp hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxint
      obtain ⟨hloj, hjhi⟩ := (Finset.mem_filter.mp hj).2
      have hcolj : col j = true := (cs.slice_mono hred hxj).2.symm.trans (sep.color_eq_true_iff.mpr hxU)
      apply Finset.mem_union_left
      by_cases hjle : j ≤ p_top
      · have hred_lo : col lo = true := (hptop_col j hloj hjle).symm.trans hcolj
        exact hmem_untouched_pref hred_lo
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloj, hjle⟩, hxj⟩)
      · have hpbot_le : p_bot ≤ j := by
          change p_bot.1 ≤ j.1; dsimp only [p_top1] at htwo
          have : p_top.1 < j.1 := not_le.mp hjle; omega
        have hred_hi : col hi = true := (hpbot_col j hpbot_le hjhi).symm.trans hcolj
        exact hmem_untouched_suf hred_hi
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpbot_le, hjhi⟩, hxj⟩)
    · -- `p_top + 1 < p_bot`: build the strictly interior `InteriorSpine sep F` on `[p_top + 1 .. p_bot - 1]`!
      have hlt_int : p_top1.1 < p_bot.1 := by omega
      let m : ℕ := p_bot.1 - p_top1.1
      have hm : 0 < m := by dsimp only [m]; omega
      let p_bot_prev : Fin (cs.t + 1) := ⟨p_bot.1 - 1, by have := p_bot.2; omega⟩
      have hpbot_prev_diff : col p_bot_prev ≠ col hi := by
        intro hsame
        have hmem : p_bot_prev ∈ sufSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change lo.1 ≤ p_bot.1 - 1; change lo.1 ≤ p_top.1 at hlo_ptop
               dsimp only [p_top1] at hlt_int; omega,
            by change p_bot.1 - 1 ≤ hi.1; change p_bot.1 ≤ hi.1 at hpbot_hi; omega,
            fun j h1 h2 => ?_⟩
          by_cases hjeq : j = p_bot_prev
          · exact hjeq ▸ hsame
          · exact hpbot_col j (by
              change p_bot.1 ≤ j.1; change p_bot.1 - 1 ≤ j.1 at h1
              have hne'' : j.1 ≠ p_bot.1 - 1 := fun h => hjeq (Fin.ext h)
              omega) h2
        have hmin_le : p_bot ≤ p_bot_prev := Finset.min'_le sufSet p_bot_prev hmem
        change p_bot.1 ≤ p_bot.1 - 1 at hmin_le
        dsimp only [p_top1] at hlt_int
        omega
      let idx (i : Fin m) : Fin (cs.t + 1) :=
        ⟨p_top1.1 + i.1, by have := i.2; have := p_bot.2; dsimp only [m] at *; omega⟩
      let sp : InteriorSpine sep F := {
        m := m
        hm := hm
        v := fun i => cs.v (idx i)
        vbot := cs.v p_bot
        v_parent_succ := fun i hi => by
          have h1 : idx ⟨i.1 + 1, hi⟩ = ⟨(idx i).1 + 1, by
            have := i.2; have := p_bot.2; dsimp only [idx, m] at *; omega⟩ :=
            Fin.ext (by dsimp only [idx]; omega)
          rw [h1]
          exact cs.v_parent_succ (idx i) _
        vbot_parent := by
          have h1 : p_bot = ⟨(idx ⟨m - 1, by omega⟩).1 + 1, by
            have := p_bot.2; dsimp only [idx, m] at *; omega⟩ :=
            Fin.ext (by dsimp only [idx, m]; omega)
          rw [h1]
          exact cs.v_parent_succ (idx ⟨m - 1, by omega⟩) _
        v_in_UW := fun i => cs.v_in_UW (idx i)
        offSpine_same_color := fun i c hc hne d hd => by
          have hlt_t : (idx i).1 < cs.t := by
            have := i.2; change p_bot.1 ≤ hi.1 at hpbot_hi; dsimp only [idx, m] at *; omega
          have hnext_eq : (if hi1 : i.1 + 1 < m then cs.v (idx ⟨i.1 + 1, hi1⟩) else cs.v p_bot) =
              cs.v ⟨(idx i).1 + 1, by omega⟩ := by
            split_ifs with hi1
            · exact congrArg cs.v (Fin.ext (by dsimp only [idx]; omega))
            · exact congrArg cs.v (Fin.ext (by have := i.2; dsimp only [idx, m] at *; omega))
          rw [hnext_eq] at hne
          exact (cs.claim_7_17_lt hred (idx i) hlt_t hc hne).2 d hd
        not_important := fun i a ha ha1 ha2 haX => by
          have hlt_t : (idx i).1 < cs.t := by
            have := i.2; change p_bot.1 ≤ hi.1 at hpbot_hi; dsimp only [idx, m] at *; omega
          have hnext_eq : (if hi1 : i.1 + 1 < m then cs.v (idx ⟨i.1 + 1, hi1⟩) else cs.v p_bot) =
              cs.v ⟨(idx i).1 + 1, by omega⟩ := by
            split_ifs with hi1
            · exact congrArg cs.v (Fin.ext (by dsimp only [idx]; omega))
            · exact congrArg cs.v (Fin.ext (by have := i.2; dsimp only [idx, m] at *; omega))
          rw [hnext_eq] at ha2
          have hlo_i : lo ≤ idx i := by
            change lo.1 ≤ p_top1.1 + i.1; change lo.1 ≤ p_top.1 at hlo_ptop; dsimp only [p_top1]; omega
          have hi_hi : idx i ≤ hi := by
            change p_top1.1 + i.1 ≤ hi.1; have := i.2; change p_bot.1 ≤ hi.1 at hpbot_hi
            dsimp only [m] at *; omega
          exact hnonimp (idx i) hlo_i hi_hi (Or.inr ⟨hlt_t, a, ha, haX, ha1, ha2⟩)
        top_diff_color := fun p hp => by
          have hidx0 : idx ⟨0, hm⟩ = p_top1 := Fin.ext rfl
          have hpar0 : F.parent (cs.v p_top1) = some (cs.v p_top) := cs.v_parent_succ p_top hptop1_lt
          have hpeq : p = cs.v p_top := Option.some.inj (hp.symm.trans (hidx0 ▸ hpar0))
          rw [hidx0, hpeq]
          have hcol_ptop : col p_top = col lo := hptop_col p_top hlo_ptop (le_refl _)
          constructor
          · intro h1 h2
            exact hptop1_diff ((sep.color_eq_true_iff.mpr h1).trans
              ((sep.color_eq_true_iff.mpr h2).symm.trans hcol_ptop))
          · intro h1 h2
            exact hptop1_diff (((sep.color_eq_false_iff_mem_W (cs.v_in_UW _)).mpr h1).trans
              (((sep.color_eq_false_iff_mem_W (cs.v_in_UW _)).mpr h2).symm.trans hcol_ptop))
        bot_diff_color := by
          have hidxlast : idx ⟨m - 1, by omega⟩ = p_bot_prev :=
            Fin.ext (by dsimp only [idx, p_bot_prev, m]; omega)
          rw [hidxlast]
          have hcol_pbot : col p_bot = col hi := hpbot_col p_bot (le_refl _) hpbot_hi
          constructor
          · intro h1 h2
            exact hpbot_prev_diff ((sep.color_eq_true_iff.mpr h1).trans
              ((sep.color_eq_true_iff.mpr h2).symm.trans hcol_pbot))
          · intro h1 h2
            exact hpbot_prev_diff (((sep.color_eq_false_iff_mem_W (cs.v_in_UW _)).mpr h1).trans
              (((sep.color_eq_false_iff_mem_W (cs.v_in_UW _)).mpr h2).symm.trans hcol_pbot))
      }
      have hbody_eq : sp.body = cs.intervalSlice p_top1 p_bot_prev := by
        have hle_int : p_top1 ≤ p_bot_prev := by
          change p_top1.1 ≤ p_bot.1 - 1; omega
        have hprev_lt : p_bot_prev.1 < cs.t := by
          change p_bot.1 - 1 < cs.t; change p_bot.1 ≤ hi.1 at hpbot_hi; omega
        rw [cs.intervalSlice_eq_lt hle_int hprev_lt]
        have hidx0 : idx ⟨0, hm⟩ = p_top1 := Fin.ext rfl
        have hprev1 : (⟨p_bot_prev.1 + 1, by omega⟩ : Fin (cs.t + 1)) = p_bot :=
          Fin.ext (by dsimp only [p_bot_prev]; omega)
        change F.subtree (cs.v (idx ⟨0, hm⟩)) \ F.subtree (cs.v p_bot) = _
        rw [hidx0, hprev1]
      refine ⟨untouched, some sp, huntouched_len, huntouched_fac, ?_, ?_⟩
      · intro sp' hsp'
        have hEq : sp' = sp := Option.some.inj hsp'.symm
        subst hEq
        refine Finset.insert_subset ?_ ?_
        · -- `sp.vbot = cs.v p_bot ∈ cs.slice p_bot ⊆ cs.intervalSlice lo hi`
          exact Finset.mem_biUnion.mpr ⟨p_bot, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_pbot, hpbot_hi⟩,
            cs.v_mem_slice p_bot⟩
        · -- `sp.body = cs.intervalSlice p_top1 p_bot_prev ⊆ cs.intervalSlice lo hi`
          rw [hbody_eq]
          intro x hx
          obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change lo.1 ≤ j.1; change p_top1.1 ≤ j.1 at h1; change lo.1 ≤ p_top.1 at hlo_ptop
               dsimp only [p_top1] at h1; omega,
            by change j.1 ≤ hi.1; change j.1 ≤ p_bot.1 - 1 at h2; change p_bot.1 ≤ hi.1 at hpbot_hi
               omega⟩, hxj⟩
      · intro x hx
        simp only [Option.map_some, Option.getD_some]
        obtain ⟨hxint, hxU⟩ := Finset.mem_inter.mp hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxint
        obtain ⟨hloj, hjhi⟩ := (Finset.mem_filter.mp hj).2
        have hcolj : col j = true := (cs.slice_mono hred hxj).2.symm.trans (sep.color_eq_true_iff.mpr hxU)
        by_cases hj1 : j ≤ p_top
        · apply Finset.mem_union_left
          have hred_lo : col lo = true := (hptop_col j hloj hj1).symm.trans hcolj
          exact hmem_untouched_pref hred_lo
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloj, hj1⟩, hxj⟩)
        · by_cases hj2 : p_bot ≤ j
          · apply Finset.mem_union_left
            have hred_hi : col hi = true := (hpbot_col j hj2 hjhi).symm.trans hcolj
            exact hmem_untouched_suf hred_hi
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, hjhi⟩, hxj⟩)
          · apply Finset.mem_union_right
            refine Finset.mem_inter.mpr ⟨?_, hxU⟩
            rw [hbody_eq]
            have h1 : p_top1 ≤ j := by
              change p_top.1 + 1 ≤ j.1; have : p_top.1 < j.1 := not_le.mp hj1; omega
            have h2 : j ≤ p_bot_prev := by
              change j.1 ≤ p_bot.1 - 1; have : j.1 < p_bot.1 := not_le.mp hj2; omega
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, hxj⟩

/-- Decompose an entire context factor `B` into:
* at most `3 * (ℓ + 1)` untouched monochromatic `U`-factors in `F` (important slices + peeled
  boundary blocks of maximal non-important subpaths), and
* at most `ℓ + 1` pairwise support-disjoint `InteriorSpine sep F`s inside `B`,
covering all of `B ∩ sep.U`. -/
private lemma decompose_contextFactor (hred : IsReduced G VG F) {ℓ : ℕ}
    (hw : EliminationForestWidthAtMost G VG F ℓ) :
    ∃ (untouched : List (Finset ↥VG)) (spines : List (InteriorSpine sep F)),
      untouched.length ≤ 3 * (ℓ + 1) ∧
      spines.length ≤ ℓ + 1 ∧
      (∀ Φ ∈ untouched, F.IsFactor Φ ∧ Φ ⊆ cs.B ∩ sep.U) ∧
      (∀ sp ∈ spines, insert sp.vbot sp.body ⊆ cs.B) ∧
      spines.Pairwise (fun sp₁ sp₂ => Disjoint (insert sp₁.vbot sp₁.body) (insert sp₂.vbot sp₂.body)) ∧
      (cs.B ∩ sep.U ⊆ untouched.foldr (· ∪ ·) ∅ ∪
        spines.foldr (fun sp acc => (sp.body ∩ sep.U) ∪ acc) ∅) := by
  classical
  let impSet : Finset (Fin (cs.t + 1)) := Finset.univ.filter cs.isImportant
  have himp_card : impSet.card ≤ ℓ + 1 := cs.claim_7_18 hw
  have hlast_imp : cs.isImportant ⟨cs.t, Nat.lt_succ_self _⟩ := Or.inl rfl
  -- Important red slices (at most `ℓ + 1`).
  let impList : List (Fin (cs.t + 1)) := (impSet.filter fun j => sep.color (cs.v j) = true).toList
  let impFactors : List (Finset ↥VG) := impList.map cs.slice
  have himpFactors_len : impFactors.length ≤ ℓ + 1 := by
    calc impFactors.length = impList.length := List.length_map _
      _ = (impSet.filter fun j => sep.color (cs.v j) = true).card := Finset.length_toList _
      _ ≤ impSet.card := Finset.card_filter_le _ _
      _ ≤ ℓ + 1 := himp_card
  have himpFactors_fac : ∀ Φ ∈ impFactors, F.IsFactor Φ ∧ Φ ⊆ cs.B ∩ sep.U := by
    intro Φ hΦ
    rcases List.mem_map.mp hΦ with ⟨j, hj, rfl⟩
    have hjcol : sep.color (cs.v j) = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    have hslice_eq : cs.slice j = cs.intervalSlice j j := by
      ext x
      simp only [intervalSlice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx; exact ⟨j, ⟨le_refl _, le_refl _⟩, hx⟩
      · rintro ⟨i, ⟨h1, h2⟩, hxi⟩; rw [le_antisymm h2 h1] at hxi; exact hxi
    refine ⟨hslice_eq ▸ Or.inr (cs.intervalSlice_isContextFactor (le_refl j)),
      Finset.subset_inter (cs.slice_subset_B j) fun x hx =>
        sep.color_eq_true_iff.mp ((cs.slice_mono hred hx).2.trans hjcol)⟩
  -- Right endpoints of maximal non-important intervals: `hi < t` non-important with `hi + 1` important.
  let rightEnds : Finset (Fin (cs.t + 1)) :=
    Finset.univ.filter fun hi =>
      ∃ h : hi.1 < cs.t, ¬ cs.isImportant hi ∧ cs.isImportant ⟨hi.1 + 1, by omega⟩
  have hright_card : rightEnds.card ≤ ℓ + 1 := by
    let nxt : Fin (cs.t + 1) → Fin (cs.t + 1) := fun hi =>
      if h : hi.1 < cs.t then ⟨hi.1 + 1, by omega⟩ else hi
    have hnxt_img : ∀ hi ∈ rightEnds, nxt hi ∈ impSet := by
      intro hi hhi
      obtain ⟨hlt, _, himp1⟩ := (Finset.mem_filter.mp hhi).2
      simp only [nxt, hlt, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp1⟩
    have hnxt_inj : Set.InjOn nxt rightEnds := by
      intro a ha b hb heq
      obtain ⟨ha_lt, _, _⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hb_lt, _, _⟩ := (Finset.mem_filter.mp hb).2
      simp only [nxt, ha_lt, hb_lt, ↓reduceDIte] at heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      exact Fin.ext (by omega)
    exact le_trans (Finset.card_le_card_of_injOn nxt hnxt_img hnxt_inj) himp_card
  -- For each `hi ∈ rightEnds`, its left endpoint `loOf hi`.
  let loSet (hi : Fin (cs.t + 1)) : Finset (Fin (cs.t + 1)) :=
    Finset.univ.filter fun j => j ≤ hi ∧ ∀ u, j ≤ u → u ≤ hi → ¬ cs.isImportant u
  let loOf (hi : Fin (cs.t + 1)) : Fin (cs.t + 1) :=
    if h : (loSet hi).Nonempty then (loSet hi).min' h else hi
  have hloOf_spec : ∀ hi ∈ rightEnds,
      loOf hi ≤ hi ∧ (∀ u, loOf hi ≤ u → u ≤ hi → ¬ cs.isImportant u) ∧
      (∀ u, u ≤ hi → (∀ w, u ≤ w → w ≤ hi → ¬ cs.isImportant w) → loOf hi ≤ u) := by
    intro hi hhi
    obtain ⟨_, hnot, _⟩ := (Finset.mem_filter.mp hhi).2
    have hhi_in : hi ∈ loSet hi := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_refl _, fun u h1 h2 => by rw [le_antisymm h2 h1]; exact hnot⟩
    have hSne : (loSet hi).Nonempty := ⟨hi, hhi_in⟩
    have hlo_eq : loOf hi = (loSet hi).min' hSne := by simp [loOf, hSne]
    have hmem : (loSet hi).min' hSne ∈ loSet hi := Finset.min'_mem (loSet hi) hSne
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hmem).2
    refine ⟨hlo_eq ▸ h1, fun u hu1 hu2 => h2 u (hlo_eq ▸ hu1) hu2, fun u hu1 hu2 => ?_⟩
    rw [hlo_eq]
    exact Finset.min'_le (loSet hi) u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, hu2⟩)
  -- Distinct right endpoints have disjoint intervals!
  have hintervals_disj : ∀ hi₁ ∈ rightEnds, ∀ hi₂ ∈ rightEnds, hi₁ ≠ hi₂ →
      Disjoint (cs.intervalSlice (loOf hi₁) hi₁) (cs.intervalSlice (loOf hi₂) hi₂) := by
    have haux : ∀ hi₁ ∈ rightEnds, ∀ hi₂ ∈ rightEnds, hi₁ < hi₂ →
        Disjoint (cs.intervalSlice (loOf hi₁) hi₁) (cs.intervalSlice (loOf hi₂) hi₂) := by
      intro hi₁ h₁ hi₂ h₂ hlt
      obtain ⟨h1_lt, _, himp1⟩ := (Finset.mem_filter.mp h₁).2
      have hnon2 := (hloOf_spec hi₂ h₂).2.1
      have hsep : hi₁.1 + 1 < (loOf hi₂).1 := by
        by_contra hnot
        have hle1 : loOf hi₂ ≤ ⟨hi₁.1 + 1, by omega⟩ := by change (loOf hi₂).1 ≤ hi₁.1 + 1; omega
        have hle2 : ⟨hi₁.1 + 1, by omega⟩ ≤ hi₂ := by change hi₁.1 + 1 ≤ hi₂.1; exact hlt
        exact hnon2 ⟨hi₁.1 + 1, by omega⟩ hle1 hle2 himp1
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j₁, hj₁, hxj₁⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨j₂, hj₂, hxj₂⟩ := Finset.mem_biUnion.mp hx2
      have hj1_le : j₁.1 ≤ hi₁.1 := (Finset.mem_filter.mp hj₁).2.2
      have hj2_ge : (loOf hi₂).1 ≤ j₂.1 := (Finset.mem_filter.mp hj₂).2.1
      have hjne : j₁ ≠ j₂ := fun hEq => by have := congrArg Fin.val hEq; omega
      exact Finset.disjoint_left.mp (cs.slice_disjoint hjne) hxj₁ hxj₂
    intro hi₁ h₁ hi₂ h₂ hne
    rcases lt_trichotomy hi₁ hi₂ with h | h | h
    · exact haux hi₁ h₁ hi₂ h₂ h
    · exact absurd h hne
    · exact (haux hi₂ h₂ hi₁ h₁ h).symm
  -- Apply `decompose_nonImportant_interval` to each `hi ∈ rightEnds`.
  have hdec : ∀ hi ∈ rightEnds,
      ∃ (untouched : List (Finset ↥VG)) (optSp : Option (InteriorSpine sep F)),
        untouched.length ≤ 2 ∧
        (∀ Φ ∈ untouched, F.IsFactor Φ ∧ Φ ⊆ cs.intervalSlice (loOf hi) hi ∩ sep.U) ∧
        (∀ sp, optSp = some sp → insert sp.vbot sp.body ⊆ cs.intervalSlice (loOf hi) hi) ∧
        (cs.intervalSlice (loOf hi) hi ∩ sep.U ⊆
          untouched.foldr (· ∪ ·) ∅ ∪ (optSp.map fun sp => sp.body ∩ sep.U).getD ∅) := by
    intro hi hhi
    obtain ⟨hlt, _, _⟩ := (Finset.mem_filter.mp hhi).2
    obtain ⟨hle, hnon, _⟩ := hloOf_spec hi hhi
    exact cs.decompose_nonImportant_interval hred hle hlt hnon
  let getUntouched (hi : Fin (cs.t + 1)) : List (Finset ↥VG) :=
    if h : hi ∈ rightEnds then Classical.choose (hdec hi h) else []
  let getOptSp (hi : Fin (cs.t + 1)) : Option (InteriorSpine sep F) :=
    if h : hi ∈ rightEnds then Classical.choose (Classical.choose_spec (hdec hi h)) else none
  have hget_spec : ∀ hi ∈ rightEnds,
      (getUntouched hi).length ≤ 2 ∧
      (∀ Φ ∈ getUntouched hi, F.IsFactor Φ ∧ Φ ⊆ cs.intervalSlice (loOf hi) hi ∩ sep.U) ∧
      (∀ sp, getOptSp hi = some sp → insert sp.vbot sp.body ⊆ cs.intervalSlice (loOf hi) hi) ∧
      (cs.intervalSlice (loOf hi) hi ∩ sep.U ⊆
        (getUntouched hi).foldr (· ∪ ·) ∅ ∪ ((getOptSp hi).map fun sp => sp.body ∩ sep.U).getD ∅) := by
    intro hi hhi
    simp only [getUntouched, getOptSp, hhi, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hdec hi hhi))
  let reList : List (Fin (cs.t + 1)) := rightEnds.toList
  have hreList_nodup : reList.Nodup := Finset.nodup_toList rightEnds
  have hreList_len : reList.length ≤ ℓ + 1 := by
    rw [Finset.length_toList]; exact hright_card
  let intUntouched : List (Finset ↥VG) := reList.flatMap getUntouched
  let spines : List (InteriorSpine sep F) := reList.filterMap getOptSp
  let untouched : List (Finset ↥VG) := impFactors ++ intUntouched
  -- Length bounds.
  have hintUntouched_len : intUntouched.length ≤ 2 * reList.length := by
    have haux : ∀ L : List (Fin (cs.t + 1)), (∀ hi ∈ L, (getUntouched hi).length ≤ 2) →
        (L.flatMap getUntouched).length ≤ 2 * L.length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hall a List.mem_cons_self
        have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem a hx))
        omega
    exact haux reList (fun hi hhi => (hget_spec hi (Finset.mem_toList.mp hhi)).1)
  have huntouched_len : untouched.length ≤ 3 * (ℓ + 1) := by
    simp only [untouched, List.length_append]
    omega
  have hspines_len : spines.length ≤ ℓ + 1 := by
    have haux : ∀ L : List (Fin (cs.t + 1)), (L.filterMap getOptSp).length ≤ L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filterMap_cons, List.length_cons]
        cases getOptSp a <;> simp <;> omega
    exact le_trans (haux reList) hreList_len
  -- Helper: `intervalSlice lo hi ⊆ cs.B`.
  have hint_sub_B : ∀ lo hi, cs.intervalSlice lo hi ⊆ cs.B := by
    intro lo hi x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact cs.slice_subset_B j hxj
  -- Factor validity for `untouched`.
  have huntouched_fac : ∀ Φ ∈ untouched, F.IsFactor Φ ∧ Φ ⊆ cs.B ∩ sep.U := by
    intro Φ hΦ
    rw [List.mem_append] at hΦ
    rcases hΦ with hL | hR
    · exact himpFactors_fac Φ hL
    · rcases List.mem_flatMap.mp hR with ⟨hi, hhi, hΦin⟩
      obtain ⟨hfac, hsub⟩ := (hget_spec hi (Finset.mem_toList.mp hhi)).2.1 Φ hΦin
      exact ⟨hfac, Finset.Subset.trans hsub (Finset.inter_subset_inter_right (hint_sub_B (loOf hi) hi))⟩
  -- Support containment for `spines`.
  have hspines_sub : ∀ sp ∈ spines, insert sp.vbot sp.body ⊆ cs.B := by
    intro sp hsp
    rcases List.mem_filterMap.mp hsp with ⟨hi, hhi, hopt⟩
    exact Finset.Subset.trans ((hget_spec hi (Finset.mem_toList.mp hhi)).2.2.1 sp hopt)
      (hint_sub_B (loOf hi) hi)
  -- Pairwise support disjointness for `spines`.
  have hspines_pw : spines.Pairwise (fun sp₁ sp₂ =>
      Disjoint (insert sp₁.vbot sp₁.body) (insert sp₂.vbot sp₂.body)) := by
    have haux : ∀ L : List (Fin (cs.t + 1)), L.Nodup → (∀ hi ∈ L, hi ∈ rightEnds) →
        (L.filterMap getOptSp).Pairwise (fun sp₁ sp₂ =>
          Disjoint (insert sp₁.vbot sp₁.body) (insert sp₂.vbot sp₂.body)) := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons a tl ih =>
        intro hnod hmem
        have hnod_cons := List.nodup_cons.mp hnod
        simp only [List.filterMap_cons]
        cases hopt : getOptSp a with
        | none =>
          exact ih hnod_cons.2 (fun x hx => hmem x (List.mem_cons_of_mem a hx))
        | some sp₁ =>
          refine List.pairwise_cons.mpr ⟨?_, ih hnod_cons.2 (fun x hx => hmem x (List.mem_cons_of_mem a hx))⟩
          intro sp₂ hsp₂
          rcases List.mem_filterMap.mp hsp₂ with ⟨b, hb, hopt2⟩
          have ha_re : a ∈ rightEnds := hmem a List.mem_cons_self
          have hb_re : b ∈ rightEnds := hmem b (List.mem_cons_of_mem a hb)
          have hab : a ≠ b := fun hEq => hnod_cons.1 (hEq ▸ hb)
          exact (hintervals_disj a ha_re b hb_re hab).mono
            ((hget_spec a ha_re).2.2.1 sp₁ hopt)
            ((hget_spec b hb_re).2.2.1 sp₂ hopt2)
    exact haux reList hreList_nodup (fun hi hhi => Finset.mem_toList.mp hhi)
  -- Helper: membership in `foldr (· ∪ ·) ∅`.
  have hmem_foldr_union : ∀ (L : List (Finset ↥VG)) {S : Finset ↥VG} {x : ↥VG},
      S ∈ L → x ∈ S → x ∈ L.foldr (· ∪ ·) ∅ := by
    intro L
    induction L with
    | nil => intro _ _ h; cases h
    | cons a tl ih =>
      intro S x hS hx
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hS with rfl | htl
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (ih htl hx)
  have hmem_foldr_spines : ∀ (L : List (InteriorSpine sep F)) {sp : InteriorSpine sep F} {x : ↥VG},
      sp ∈ L → x ∈ sp.body ∩ sep.U →
      x ∈ L.foldr (fun s acc => (s.body ∩ sep.U) ∪ acc) ∅ := by
    intro L
    induction L with
    | nil => intro _ _ h; cases h
    | cons a tl ih =>
      intro sp x hsp hx
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hsp with rfl | htl
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (ih htl hx)
  -- Coverage of `cs.B ∩ sep.U`.
  have hcov : cs.B ∩ sep.U ⊆ untouched.foldr (· ∪ ·) ∅ ∪
      spines.foldr (fun sp acc => (sp.body ∩ sep.U) ∪ acc) ∅ := by
    intro x hx
    obtain ⟨hxB, hxU⟩ := Finset.mem_inter.mp hx
    rw [cs.B_eq_biUnion_slice] at hxB
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxB
    have hjcol : sep.color (cs.v j) = true :=
      (cs.slice_mono hred hxj).2.symm.trans (sep.color_eq_true_iff.mpr hxU)
    by_cases hjimp : cs.isImportant j
    · apply Finset.mem_union_left
      have hj_in : cs.slice j ∈ untouched := by
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjimp⟩, hjcol⟩), rfl⟩
      exact hmem_foldr_union untouched hj_in hxj
    · -- `j` is not important; let `q` be the smallest important index `> j`, and `hi := q - 1`.
      let above : Finset (Fin (cs.t + 1)) := Finset.univ.filter fun q => j < q ∧ cs.isImportant q
      have hj_lt_t : j.1 < cs.t := by
        have := j.2
        have hne : j.1 ≠ cs.t := fun hEq => hjimp (Or.inl hEq)
        omega
      have habove_ne : above.Nonempty := ⟨⟨cs.t, Nat.lt_succ_self _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j.1 < cs.t; exact hj_lt_t, hlast_imp⟩⟩
      let q : Fin (cs.t + 1) := above.min' habove_ne
      have hq_mem := (Finset.mem_filter.mp (Finset.min'_mem above habove_ne)).2
      have hjq : j.1 < q.1 := hq_mem.1
      have hq_imp : cs.isImportant q := hq_mem.2
      let hi : Fin (cs.t + 1) := ⟨q.1 - 1, by have := q.2; omega⟩
      have hhi_lt : hi.1 < cs.t := by have := q.2; dsimp only [hi]; omega
      have hhi1_eq : (⟨hi.1 + 1, by omega⟩ : Fin (cs.t + 1)) = q :=
        Fin.ext (by dsimp only [hi]; omega)
      have hall_non : ∀ u : Fin (cs.t + 1), j ≤ u → u ≤ hi → ¬ cs.isImportant u := by
        intro u hju huhi huimp
        by_cases hju_eq : u = j
        · exact hjimp (hju_eq ▸ huimp)
        · have hu_in : u ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change j.1 < u.1; change j.1 ≤ u.1 at hju
               have : u.1 ≠ j.1 := fun h => hju_eq (Fin.ext h); omega, huimp⟩
          have hq_le := Finset.min'_le above u hu_in
          change q.1 ≤ u.1 at hq_le; change u.1 ≤ q.1 - 1 at huhi; omega
      have hhi_re : hi ∈ rightEnds := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi_lt,
        hall_non hi (by change j.1 ≤ q.1 - 1; omega) (le_refl _), hhi1_eq.symm ▸ hq_imp⟩
      have hlo_le_j : loOf hi ≤ j := (hloOf_spec hi hhi_re).2.2 j
        (by change j.1 ≤ q.1 - 1; omega) hall_non
      have hx_int : x ∈ cs.intervalSlice (loOf hi) hi ∩ sep.U :=
        Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_le_j, by change j.1 ≤ q.1 - 1; omega⟩, hxj⟩, hxU⟩
      have hcov_hi := (hget_spec hi hhi_re).2.2.2 hx_int
      rcases Finset.mem_union.mp hcov_hi with hx_u | hx_sp
      · -- `x ∈ (getUntouched hi).foldr (· ∪ ·) ∅`, so `x ∈ Φ` for some `Φ ∈ getUntouched hi ⊆ untouched`.
        have hex_Φ : ∀ (L : List (Finset ↥VG)), x ∈ L.foldr (· ∪ ·) ∅ → ∃ Φ ∈ L, x ∈ Φ := by
          intro L
          induction L with
          | nil => intro h; simp at h
          | cons a tl ih =>
            intro h
            simp only [List.foldr_cons, Finset.mem_union] at h
            rcases h with ha | htl
            · exact ⟨a, List.mem_cons_self, ha⟩
            · obtain ⟨Φ, hΦ, hxΦ⟩ := ih htl
              exact ⟨Φ, List.mem_cons_of_mem a hΦ, hxΦ⟩
        obtain ⟨Φ, hΦ, hxΦ⟩ := hex_Φ (getUntouched hi) hx_u
        apply Finset.mem_union_left
        have hΦ_in : Φ ∈ untouched := List.mem_append_right _
          (List.mem_flatMap.mpr ⟨hi, Finset.mem_toList.mpr hhi_re, hΦ⟩)
        exact hmem_foldr_union untouched hΦ_in hxΦ
      · cases hopt : getOptSp hi with
        | none => rw [hopt] at hx_sp; simp at hx_sp
        | some sp =>
          rw [hopt] at hx_sp
          simp only [Option.map_some, Option.getD_some] at hx_sp
          apply Finset.mem_union_right
          have hsp_in : sp ∈ spines :=
            List.mem_filterMap.mpr ⟨hi, Finset.mem_toList.mpr hhi_re, hopt⟩
          exact hmem_foldr_spines spines hsp_in hx_sp
  exact ⟨untouched, spines, huntouched_len, hspines_len, huntouched_fac, hspines_sub, hspines_pw, hcov⟩

end ContextSpine

/-! ## Folding single-subpath reorganizations over pairwise-disjoint interior spines -/

/-- Fold `InteriorSpine.reorgStep_exists` and `InteriorSpine.transportDisjoint` over a list `L`
of pairwise support-disjoint `InteriorSpine sep F`s. -/
private theorem reorgList_exists {G : SimpleGraph ℕ} {VG : Finset ℕ} {sep : Separation G VG}
    {F : RootedForest ↥VG} {ℓ : ℕ} (L : List (InteriorSpine sep F))
    (hL : L.Pairwise fun sp₁ sp₂ =>
      Disjoint (insert sp₁.vbot sp₁.body) (insert sp₂.vbot sp₂.body))
    (hF : IsEliminationForest G VG F) (hred : IsReduced G VG F)
    (hw : EliminationForestWidthAtMost G VG F ℓ) :
    ∃ (F' : RootedForest ↥VG) (factors : List (Finset ↥VG)),
      IsEliminationForest G VG F' ∧
      IsReduced G VG F' ∧
      EliminationForestWidthAtMost G VG F' ℓ ∧
      (∀ M Φ : Finset ↥VG, (M = sep.U ∨ M = sep.W) → F.IsFactor Φ → Φ ⊆ M → F'.IsFactor Φ) ∧
      factors.length ≤ L.length * ((5 * ℓ + 3) / 2) ∧
      (∀ Φ ∈ factors, F'.IsFactor Φ ∧ Φ ⊆ sep.U) ∧
      (∀ sp ∈ L, sp.body ∩ sep.U ⊆ factors.foldr (· ∪ ·) ∅) := by
  have hmain : ∀ (n : ℕ) {F : RootedForest ↥VG} (L : List (InteriorSpine sep F)),
      L.length = n →
      L.Pairwise (fun sp₁ sp₂ =>
        Disjoint (insert sp₁.vbot sp₁.body) (insert sp₂.vbot sp₂.body)) →
      IsEliminationForest G VG F → IsReduced G VG F →
      EliminationForestWidthAtMost G VG F ℓ →
      ∃ (F' : RootedForest ↥VG) (factors : List (Finset ↥VG)),
        IsEliminationForest G VG F' ∧
        IsReduced G VG F' ∧
        EliminationForestWidthAtMost G VG F' ℓ ∧
        (∀ M Φ : Finset ↥VG, (M = sep.U ∨ M = sep.W) → F.IsFactor Φ → Φ ⊆ M → F'.IsFactor Φ) ∧
        factors.length ≤ L.length * ((5 * ℓ + 3) / 2) ∧
        (∀ Φ ∈ factors, F'.IsFactor Φ ∧ Φ ⊆ sep.U) ∧
        (∀ sp ∈ L, sp.body ∩ sep.U ⊆ factors.foldr (· ∪ ·) ∅) := by
    intro n
    induction n with
    | zero =>
      intro F L hlen _ hF hred hw
      cases L with
      | nil =>
        exact ⟨F, [], hF, hred, hw, fun _ _ _ hΦ _ => hΦ, by simp, (fun _ h => by cases h),
          (fun _ h => by cases h)⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro F L hlen hL hF hred hw
      cases L with
      | nil => simp at hlen
      | cons sp rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hpw := List.pairwise_cons.mp hL
        obtain ⟨π, hF1, hred1, hw1, hpres1, r₁, Φ₁, hr₁, hΦ₁_fac, hΦ₁_sub, hΦ₁_cov⟩ :=
          sp.reorgStep_exists hF hred hw
        -- Transport each `sp₂ ∈ rest` to `sp.reorgForest π` preserving `vbot` and `body`.
        have hdisj_of_sup : ∀ sp₂ : InteriorSpine sep F,
            Disjoint (insert sp.vbot sp.body) (insert sp₂.vbot sp₂.body) →
            (∀ j : Fin sp₂.m, sp₂.v j ∉ sp.body ∧ sp₂.v j ≠ sp.vbot) ∧
            (sp₂.vbot ∉ sp.body ∧ sp₂.vbot ≠ sp.vbot) ∧
            Disjoint sp.body sp₂.body := by
          intro sp₂ hd
          have hmem_not : ∀ x ∈ insert sp₂.vbot sp₂.body, x ∉ sp.body ∧ x ≠ sp.vbot := by
            intro x hx
            have hnot := Finset.disjoint_right.mp hd hx
            simp only [Finset.mem_insert, not_or] at hnot
            exact ⟨hnot.2, hnot.1⟩
          refine ⟨fun j => hmem_not (sp₂.v j)
              (Finset.mem_insert_of_mem (sp₂.mem_body_iff.mpr ⟨j, sp₂.v_mem_slice j⟩)),
            hmem_not sp₂.vbot (Finset.mem_insert_self _ _),
            hd.mono (Finset.subset_insert _ _) (Finset.subset_insert _ _)⟩
        -- Build the transported list `rest'` together with exact `vbot`/`body` correspondence.
        have hex_trans : ∀ (M : List (InteriorSpine sep F)),
            (∀ sp₂ ∈ M, Disjoint (insert sp.vbot sp.body) (insert sp₂.vbot sp₂.body)) →
            M.Pairwise (fun a b => Disjoint (insert a.vbot a.body) (insert b.vbot b.body)) →
            ∃ M' : List (InteriorSpine sep (sp.reorgForest π)),
              M'.length = M.length ∧
              M'.Pairwise (fun a b => Disjoint (insert a.vbot a.body) (insert b.vbot b.body)) ∧
              (∀ sp₂ ∈ M, ∃ sp₂' ∈ M', sp₂'.body = sp₂.body) ∧
              (∀ sp₂' ∈ M', ∃ sp₂ ∈ M, insert sp₂'.vbot sp₂'.body = insert sp₂.vbot sp₂.body) := by
          intro M
          induction M with
          | nil => intro _ _; exact ⟨[], rfl, List.Pairwise.nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          | cons a tl ihtm =>
            intro hall hpwM
            have hpwM' := List.pairwise_cons.mp hpwM
            obtain ⟨tl', hlen', hpw_tl', hfwd, hbwd⟩ :=
              ihtm (fun x hx => hall x (List.mem_cons_of_mem a hx)) hpwM'.2
            have hda := hdisj_of_sup a (hall a List.mem_cons_self)
            let a' : InteriorSpine sep (sp.reorgForest π) :=
              sp.transportDisjoint a π hda.1 hda.2.1 hda.2.2
            have ha'_body : a'.body = a.body := sp.transportDisjoint_body a π hda.1 hda.2.1 hda.2.2
            have ha'_sup : insert a'.vbot a'.body = insert a.vbot a.body := by
              change insert a.vbot a'.body = insert a.vbot a.body; rw [ha'_body]
            refine ⟨a' :: tl', by simp [hlen'], List.pairwise_cons.mpr ⟨?_, hpw_tl'⟩, ?_, ?_⟩
            · intro b' hb'
              obtain ⟨b, hb, hbeq⟩ := hbwd b' hb'
              rw [ha'_sup, hbeq]
              exact hpwM'.1 b hb
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hxtl
              · exact ⟨a', List.mem_cons_self, ha'_body⟩
              · obtain ⟨x', hx', hxeq⟩ := hfwd x hxtl
                exact ⟨x', List.mem_cons_of_mem a' hx', hxeq⟩
            · intro x' hx'
              rcases List.mem_cons.mp hx' with rfl | hx'tl
              · exact ⟨a, List.mem_cons_self, ha'_sup⟩
              · obtain ⟨x, hx, hxeq⟩ := hbwd x' hx'tl
                exact ⟨x, List.mem_cons_of_mem a hx, hxeq⟩
        obtain ⟨rest', hrest'_len, hrest'_pw, hrest'_fwd, _⟩ := hex_trans rest hpw.1 hpw.2
        obtain ⟨F', facRest, hF', hred', hw', hpres', hfacRest_len, hfacRest_ok, hfacRest_cov⟩ :=
          ih rest' (hrest'_len.trans hlen) hrest'_pw hF1 hred1 hw1
        let facHead : List (Finset ↥VG) := (List.finRange r₁).map Φ₁
        refine ⟨F', facHead ++ facRest, hF', hred', hw',
          fun M Φ hM hΦ hsub => hpres' M Φ hM (hpres1 M Φ hM hΦ hsub) hsub, ?_, ?_, ?_⟩
        · simp only [facHead, List.length_append, List.length_map, List.length_finRange, List.length_cons]
          rw [hrest'_len] at hfacRest_len
          have hmul : (rest.length + 1) * ((5 * ℓ + 3) / 2) =
              rest.length * ((5 * ℓ + 3) / 2) + (5 * ℓ + 3) / 2 := Nat.succ_mul _ _
          omega
        · intro Φ hΦ
          rw [List.mem_append] at hΦ
          rcases hΦ with hL' | hR'
          · rcases List.mem_map.mp hL' with ⟨i, _, rfl⟩
            have hiU : Φ₁ i ⊆ sep.U := Finset.Subset.trans (hΦ₁_sub i) Finset.inter_subset_right
            exact ⟨hpres' sep.U (Φ₁ i) (Or.inl rfl) (hΦ₁_fac i) hiU, hiU⟩
          · exact hfacRest_ok Φ hR'
        · intro sp₂ hsp₂ x hx
          have hfoldr_app : (facHead ++ facRest).foldr (· ∪ ·) ∅ =
              facHead.foldr (· ∪ ·) ∅ ∪ facRest.foldr (· ∪ ·) ∅ := by
            induction facHead with
            | nil => simp
            | cons a tl ihf => simp [ihf, Finset.union_assoc]
          rw [hfoldr_app]
          rcases List.mem_cons.mp hsp₂ with rfl | hrest_mem
          · apply Finset.mem_union_left
            obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (hΦ₁_cov hx)
            have hmem_in : Φ₁ i ∈ facHead := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
            have hmem_fold : ∀ (L' : List (Finset ↥VG)), Φ₁ i ∈ L' → x ∈ L'.foldr (· ∪ ·) ∅ := by
              intro L'
              induction L' with
              | nil => intro h; cases h
              | cons a tl ihl =>
                intro h
                simp only [List.foldr_cons]
                rcases List.mem_cons.mp h with rfl | htl
                · exact Finset.mem_union_left _ hxi
                · exact Finset.mem_union_right _ (ihl htl)
            exact hmem_fold facHead hmem_in
          · apply Finset.mem_union_right
            obtain ⟨sp₂', hsp₂', hbeq⟩ := hrest'_fwd sp₂ hrest_mem
            exact hfacRest_cov sp₂' hsp₂' (hbeq.symm ▸ hx)
  exact hmain L.length L rfl hL hF hred hw

/-! ## Arithmetic bound for Lemma 7.13 -/

private lemma local_factor_bound (k : ℕ) :
    (k + 2) + (2 * k + 1) * (3 * (k + 1)) + (2 * k + 1) * (k + 1) * ((5 * k + 3) / 2) ≤
      8 * (k + 1) ^ 3 := by
  have hdiv : 2 * ((5 * k + 3) / 2) ≤ 5 * k + 3 := Nat.mul_div_le (5 * k + 3) 2
  have h1 : 2 * ((2 * k + 1) * (k + 1) * ((5 * k + 3) / 2)) ≤
      (2 * k + 1) * (k + 1) * (5 * k + 3) := by
    calc 2 * ((2 * k + 1) * (k + 1) * ((5 * k + 3) / 2))
        = (2 * k + 1) * (k + 1) * (2 * ((5 * k + 3) / 2)) :=
            Nat.mul_left_comm 2 ((2 * k + 1) * (k + 1)) ((5 * k + 3) / 2)
      _ ≤ (2 * k + 1) * (k + 1) * (5 * k + 3) := Nat.mul_le_mul_left _ hdiv
  have h2 : 2 * ((k + 2) + (2 * k + 1) * (3 * (k + 1))) + (2 * k + 1) * (k + 1) * (5 * k + 3) ≤
      2 * (8 * (k + 1) ^ 3) := by
    have hpow : (k + 1) ^ 3 = (k + 1) * ((k + 1) * (k + 1)) := by
      simp [pow_succ, Nat.mul_assoc]
    have hcomb : 2 * ((k + 2) + (2 * k + 1) * (3 * (k + 1))) + (2 * k + 1) * (k + 1) * (5 * k + 3) =
        2 * (k + 2) + (2 * k + 1) * (k + 1) * (5 * k + 9) := by
      rw [Nat.mul_add, Nat.add_assoc]
      congr 1
      have h3 : 2 * ((2 * k + 1) * (3 * (k + 1))) = (2 * k + 1) * (k + 1) * 6 := by
        calc 2 * ((2 * k + 1) * (3 * (k + 1)))
            = (2 * k + 1) * (2 * (3 * (k + 1))) := by rw [Nat.mul_left_comm]
          _ = (2 * k + 1) * ((k + 1) * 6) := by
              congr 1
              rw [← Nat.mul_assoc, Nat.mul_comm (2 * 3)]
          _ = (2 * k + 1) * (k + 1) * 6 := by rw [Nat.mul_assoc]
      rw [h3, ← Nat.mul_add]
      congr 1
      omega
    rw [hcomb]
    by_cases hk0 : k = 0
    · subst hk0; decide
    · have hk1 : 1 ≤ k := by omega
      have hpart1 : (2 * k + 1) * (k + 1) * (5 * k + 9) ≤ 14 * (k + 1) ^ 3 := by
        calc (2 * k + 1) * (k + 1) * (5 * k + 9)
            ≤ (2 * (k + 1)) * (k + 1) * (7 * (k + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right (k + 1) (by omega)) (by omega)
          _ = 14 * ((k + 1) * ((k + 1) * (k + 1))) := by
              rw [Nat.mul_assoc (2 * (k + 1)), Nat.mul_left_comm (k + 1) 7 (k + 1),
                ← Nat.mul_assoc (2 * (k + 1)) 7, Nat.mul_assoc 2 (k + 1) 7,
                Nat.mul_comm (k + 1) 7, ← Nat.mul_assoc 2 7, Nat.mul_assoc (2 * 7)]
          _ = 14 * (k + 1) ^ 3 := by rw [← hpow]
      have hpart2 : 2 * (k + 2) ≤ 2 * (k + 1) ^ 3 := by
        have hle_sq : 2 ≤ (k + 1) * (k + 1) := by
          have : 2 * 2 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hle_cb : k + 2 ≤ (k + 1) ^ 3 := by
          rw [hpow]
          have : (k + 1) * 2 ≤ (k + 1) * ((k + 1) * (k + 1)) := Nat.mul_le_mul_left _ hle_sq
          omega
        omega
      omega
  omega

/-! ## Lemma 7.13: Local Dealternation Lemma (`[BP22, §7.5]`) -/

/-- **Lemma 7.13 (Local Dealternation Lemma)** (`[BP22, §7.5]`, `lem:local-dealt`), proved with
the boundary peeling described in the module docstring:

Given a vertex separation `sep = (U, X, W)` of `(G, VG)` with `|X| ≤ k + 1`, `TreewidthAtMost G VG k`,
and a reduced optimum-width elimination forest `F` of `(G, VG)`, there exists a reduced
optimum-width elimination forest `F'` of `(G, VG)` such that:
1. `(F'.maxFactorization sep.U).card ≤ 8 * (k + 1) ^ 3` (equivalently `sep.U` is a disjoint union
   of at most `8 * (k + 1) ^ 3` factors of `F'`),
2. (`(LD2)`) every factor `Φ ⊆ sep.U` in `F` remains a factor in `F'`,
3. (`(LD3)`) every factor `Φ ⊆ sep.W` in `F` remains a factor in `F'`. -/
theorem lemma_7_13 {G : SimpleGraph ℕ} {VG : Finset ℕ} (sep : Separation G VG)
    {k : ℕ} (hX : sep.X.card ≤ k + 1) (htw : TreewidthAtMost G VG k)
    {F : RootedForest ↥VG} (hF : IsEliminationForest G VG F) (hred : IsReduced G VG F)
    (hopt : ∀ w : ℕ, TreewidthAtMost G VG w → EliminationForestWidthAtMost G VG F w) :
    ∃ F' : RootedForest ↥VG,
      IsEliminationForest G VG F' ∧
      IsReduced G VG F' ∧
      (∀ w : ℕ, TreewidthAtMost G VG w → EliminationForestWidthAtMost G VG F' w) ∧
      (F'.maxFactorization sep.U).card ≤ 8 * (k + 1) ^ 3 ∧
      (∀ Φ : Finset ↥VG, F.IsFactor Φ → Φ ⊆ sep.U → F'.IsFactor Φ) ∧
      (∀ Φ : Finset ↥VG, F.IsFactor Φ → Φ ⊆ sep.W → F'.IsFactor Φ) := by
  classical
  -- Work at the exact optimum treewidth `ℓ = k_opt ≤ k`.
  let ℓ : ℕ := Nat.find (exists_treewidthAtMost G VG)
  have htw_opt : TreewidthAtMost G VG ℓ := Nat.find_spec (exists_treewidthAtMost G VG)
  have hℓ_le : ℓ ≤ k := Nat.find_min' (exists_treewidthAtMost G VG) htw
  have hwℓ : EliminationForestWidthAtMost G VG F ℓ := hopt ℓ htw_opt
  -- Separate `F.maxFactorization (sep.U ∪ sep.W)` into forest factors and context factors.
  have ⟨hfor_card, hctx_card⟩ := claim_7_15 sep F hX
  let forSet : Finset (Finset ↥VG) := (F.maxFactorization (sep.U ∪ sep.W)).filter F.IsForestFactor
  let ctxSet : Finset (Finset ↥VG) := (F.maxFactorization (sep.U ∪ sep.W)).filter F.IsContextFactor
  let forList : List (Finset ↥VG) := forSet.toList
  let ctxList : List (Finset ↥VG) := ctxSet.toList
  have hforList_len : forList.length ≤ k + 2 := by rw [Finset.length_toList]; exact hfor_card
  have hctxList_len : ctxList.length ≤ 2 * k + 1 := by rw [Finset.length_toList]; exact hctx_card
  have hctxList_nodup : ctxList.Nodup := Finset.nodup_toList ctxSet
  -- Forest-factor `U`-parts (at most `k + 2`).
  let forFactors : List (Finset ↥VG) := (forList.map (· ∩ sep.U)).filter fun S => decide S.Nonempty
  have hforFactors_len : forFactors.length ≤ k + 2 :=
    le_trans (List.length_filter_le _ _) (by simpa using hforList_len)
  have hforFactors_ok : ∀ Φ ∈ forFactors, F.IsFactor Φ ∧ Φ ⊆ sep.U := by
    intro Φ hΦ
    obtain ⟨hmap, hne⟩ := List.mem_filter.mp hΦ
    rcases List.mem_map.mp hmap with ⟨A, hA, rfl⟩
    have hAmem := Finset.mem_filter.mp (Finset.mem_toList.mp hA)
    have hAsub : A ⊆ sep.U ∪ sep.W := ((F.mem_maxFactorization_iff).mp hAmem.1).2.1
    exact ⟨Or.inl (claim_7_16 hred hAmem.2 hAsub (of_decide_eq_true hne)), Finset.inter_subset_right⟩
  -- For each context factor `B ∈ ctxSet`, build a `ContextSpine` and decompose it.
  have hctx_dec : ∀ B ∈ ctxSet,
      ∃ (untouched : List (Finset ↥VG)) (spines : List (InteriorSpine sep F)),
        untouched.length ≤ 3 * (ℓ + 1) ∧
        spines.length ≤ ℓ + 1 ∧
        (∀ Φ ∈ untouched, F.IsFactor Φ ∧ Φ ⊆ B ∩ sep.U) ∧
        (∀ sp ∈ spines, insert sp.vbot sp.body ⊆ B) ∧
        spines.Pairwise (fun sp₁ sp₂ =>
          Disjoint (insert sp₁.vbot sp₁.body) (insert sp₂.vbot sp₂.body)) ∧
        (B ∩ sep.U ⊆ untouched.foldr (· ∪ ·) ∅ ∪
          spines.foldr (fun sp acc => (sp.body ∩ sep.U) ∪ acc) ∅) := by
    intro B hB
    have hBmem := Finset.mem_filter.mp hB
    have hBsub : B ⊆ sep.U ∪ sep.W := ((F.mem_maxFactorization_iff).mp hBmem.1).2.1
    rcases hBmem.2 with ⟨r, R, hRne, hsib, hanc, hBeq⟩
    obtain ⟨s, hs, hrs, hparR⟩ := F.isContextFactor_common_parent hRne hsib hanc
    let cs : ContextSpine sep F :=
      { B := B, r := r, s := s, R := R, hRne := hRne, hparR := hparR, hrs := hrs,
        hsB := hBeq ▸ hs, hBeq := hBeq, hBsub := hBsub }
    exact cs.decompose_contextFactor hred hwℓ
  let ctxUntouched (B : Finset ↥VG) : List (Finset ↥VG) :=
    if h : B ∈ ctxSet then Classical.choose (hctx_dec B h) else []
  let ctxSpines (B : Finset ↥VG) : List (InteriorSpine sep F) :=
    if h : B ∈ ctxSet then Classical.choose (Classical.choose_spec (hctx_dec B h)) else []
  have hctx_spec : ∀ B ∈ ctxSet,
      (ctxUntouched B).length ≤ 3 * (ℓ + 1) ∧
      (ctxSpines B).length ≤ ℓ + 1 ∧
      (∀ Φ ∈ ctxUntouched B, F.IsFactor Φ ∧ Φ ⊆ B ∩ sep.U) ∧
      (∀ sp ∈ ctxSpines B, insert sp.vbot sp.body ⊆ B) ∧
      (ctxSpines B).Pairwise (fun sp₁ sp₂ =>
        Disjoint (insert sp₁.vbot sp₁.body) (insert sp₂.vbot sp₂.body)) ∧
      (B ∩ sep.U ⊆ (ctxUntouched B).foldr (· ∪ ·) ∅ ∪
        (ctxSpines B).foldr (fun sp acc => (sp.body ∩ sep.U) ∪ acc) ∅) := by
    intro B hB
    simp only [ctxUntouched, ctxSpines, hB, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hctx_dec B hB))
  let allUntouched : List (Finset ↥VG) := forFactors ++ ctxList.flatMap ctxUntouched
  let allSpines : List (InteriorSpine sep F) := ctxList.flatMap ctxSpines
  -- Helper: flatMap length bound.
  have hflatMap_len : ∀ {α β : Type} (L : List α) (f : α → List β) (c : ℕ),
      (∀ a ∈ L, (f a).length ≤ c) → (L.flatMap f).length ≤ L.length * c := by
    intro α β L f c
    induction L with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hall
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hall a List.mem_cons_self
      have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem a hx))
      omega
  have hallUntouched_len : allUntouched.length ≤ (k + 2) + (2 * k + 1) * (3 * (k + 1)) := by
    simp only [allUntouched, List.length_append]
    have h1 : (ctxList.flatMap ctxUntouched).length ≤ ctxList.length * (3 * (ℓ + 1)) :=
      hflatMap_len ctxList ctxUntouched (3 * (ℓ + 1))
        (fun B hB => (hctx_spec B (Finset.mem_toList.mp hB)).1)
    have h2 : ctxList.length * (3 * (ℓ + 1)) ≤ (2 * k + 1) * (3 * (k + 1)) :=
      Nat.mul_le_mul hctxList_len (by omega)
    omega
  have hallSpines_len : allSpines.length ≤ (2 * k + 1) * (k + 1) := by
    have h1 : allSpines.length ≤ ctxList.length * (ℓ + 1) :=
      hflatMap_len ctxList ctxSpines (ℓ + 1)
        (fun B hB => (hctx_spec B (Finset.mem_toList.mp hB)).2.1)
    exact le_trans h1 (Nat.mul_le_mul hctxList_len (by omega))
  -- Pairwise support disjointness of `allSpines`.
  have hallSpines_pw : allSpines.Pairwise (fun sp₁ sp₂ =>
      Disjoint (insert sp₁.vbot sp₁.body) (insert sp₂.vbot sp₂.body)) := by
    have haux : ∀ L : List (Finset ↥VG), L.Nodup → (∀ B ∈ L, B ∈ ctxSet) →
        (L.flatMap ctxSpines).Pairwise (fun sp₁ sp₂ =>
          Disjoint (insert sp₁.vbot sp₁.body) (insert sp₂.vbot sp₂.body)) := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons B tl ih =>
        intro hnod hmem
        have hnod_c := List.nodup_cons.mp hnod
        have hB : B ∈ ctxSet := hmem B List.mem_cons_self
        have hpw_B := (hctx_spec B hB).2.2.2.2.1
        have hpw_tl := ih hnod_c.2 (fun C hC => hmem C (List.mem_cons_of_mem B hC))
        simp only [List.flatMap_cons]
        refine List.pairwise_append.mpr ⟨hpw_B, hpw_tl, ?_⟩
        intro sp₁ hsp₁ sp₂ hsp₂
        rcases List.mem_flatMap.mp hsp₂ with ⟨C, hC_tl, hsp₂C⟩
        have hC : C ∈ ctxSet := hmem C (List.mem_cons_of_mem B hC_tl)
        have hne : B ≠ C := fun hEq => hnod_c.1 (hEq ▸ hC_tl)
        have hdisjBC : Disjoint B C :=
          F.maxFactorization_disjoint (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hC).1 hne
        exact hdisjBC.mono
          ((hctx_spec B hB).2.2.2.1 sp₁ hsp₁)
          ((hctx_spec C hC).2.2.2.1 sp₂ hsp₂C)
    exact haux ctxList hctxList_nodup (fun B hB => Finset.mem_toList.mp hB)
  -- Reorganize all interior spines in one fold!
  obtain ⟨F', reorgFactors, hF', hred', hwℓ', hpres', hreorg_len, hreorg_ok, hreorg_cov⟩ :=
    reorgList_exists allSpines hallSpines_pw hF hred hwℓ
  -- Optimum width of `F'` follows immediately from `hwℓ'` and minimality of `ℓ = k_opt`.
  have hopt' : ∀ w : ℕ, TreewidthAtMost G VG w → EliminationForestWidthAtMost G VG F' w := by
    intro w htw_w v
    have hle : ℓ ≤ w := Nat.find_min' (exists_treewidthAtMost G VG) htw_w
    have := hwℓ' v
    omega
  -- Combine `allUntouched` (all preserved in `F'` by `hpres'`) and `reorgFactors`.
  let coverList : List (Finset ↥VG) := allUntouched ++ reorgFactors
  have hallUntouched_ok : ∀ Φ ∈ allUntouched, F.IsFactor Φ ∧ Φ ⊆ sep.U := by
    intro Φ hΦ
    rw [List.mem_append] at hΦ
    rcases hΦ with hL | hR
    · exact hforFactors_ok Φ hL
    · rcases List.mem_flatMap.mp hR with ⟨B, hB, hΦB⟩
      obtain ⟨hfac, hsub⟩ := (hctx_spec B (Finset.mem_toList.mp hB)).2.2.1 Φ hΦB
      exact ⟨hfac, Finset.Subset.trans hsub Finset.inter_subset_right⟩
  have hcover_ok : ∀ Φ ∈ coverList, F'.IsFactor Φ ∧ Φ ⊆ sep.U := by
    intro Φ hΦ
    rw [List.mem_append] at hΦ
    rcases hΦ with hL | hR
    · obtain ⟨hfac, hsub⟩ := hallUntouched_ok Φ hL
      exact ⟨hpres' sep.U Φ (Or.inl rfl) hfac hsub, hsub⟩
    · exact hreorg_ok Φ hR
  have hcover_len : coverList.length ≤ 8 * (k + 1) ^ 3 := by
    have h1 : reorgFactors.length ≤ (2 * k + 1) * (k + 1) * ((5 * k + 3) / 2) := by
      calc reorgFactors.length
          ≤ allSpines.length * ((5 * ℓ + 3) / 2) := hreorg_len
        _ ≤ (2 * k + 1) * (k + 1) * ((5 * k + 3) / 2) :=
            Nat.mul_le_mul hallSpines_len (Nat.div_le_div_right (by omega))
    have h2 := local_factor_bound k
    simp only [coverList, List.length_append]
    omega
  -- Verify `sep.U` is covered by `coverList`.
  have hex_foldr : ∀ {L : List (Finset ↥VG)} {x : ↥VG}, x ∈ L.foldr (· ∪ ·) ∅ → ∃ Φ ∈ L, x ∈ Φ := by
    intro L x
    induction L with
    | nil => intro h; simp at h
    | cons a tl ih =>
      intro h
      simp only [List.foldr_cons, Finset.mem_union] at h
      rcases h with ha | htl
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨Φ, hΦ, hxΦ⟩ := ih htl
        exact ⟨Φ, List.mem_cons_of_mem a hΦ, hxΦ⟩
  have hex_foldr_sp : ∀ {L : List (InteriorSpine sep F)} {x : ↥VG},
      x ∈ L.foldr (fun sp acc => (sp.body ∩ sep.U) ∪ acc) ∅ →
      ∃ sp ∈ L, x ∈ sp.body ∩ sep.U := by
    intro L x
    induction L with
    | nil => intro h; simp at h
    | cons a tl ih =>
      intro h
      simp only [List.foldr_cons, Finset.mem_union] at h
      rcases h with ha | htl
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨sp, hsp, hxsp⟩ := ih htl
        exact ⟨sp, List.mem_cons_of_mem a hsp, hxsp⟩
  have hcover_cov : sep.U ⊆ Finset.univ.biUnion (fun i : Fin coverList.length => coverList[i.1]'i.2) := by
    intro x hxU
    have hxUW : x ∈ (F.maxFactorization (sep.U ∪ sep.W)).biUnion id := by
      rw [F.maxFactorization_biUnion]
      exact Finset.mem_union_left _ hxU
    obtain ⟨A, hA_max, hxA⟩ := Finset.mem_biUnion.mp hxUW
    have hA_fac : F.IsFactor A := ((F.mem_maxFactorization_iff).mp hA_max).1
    have hmem_cover : ∃ Φ ∈ coverList, x ∈ Φ := by
      rcases hA_fac with hAfor | hActx
      · refine ⟨A ∩ sep.U, List.mem_append_left _ (List.mem_append_left _ ?_), Finset.mem_inter.mpr ⟨hxA, hxU⟩⟩
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨A, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨hA_max, hAfor⟩), rfl⟩, ?_⟩
        exact decide_eq_true ⟨x, Finset.mem_inter.mpr ⟨hxA, hxU⟩⟩
      · have hActx_set : A ∈ ctxSet := Finset.mem_filter.mpr ⟨hA_max, hActx⟩
        have hcovA := (hctx_spec A hActx_set).2.2.2.2.2 (Finset.mem_inter.mpr ⟨hxA, hxU⟩)
        rcases Finset.mem_union.mp hcovA with hxu | hxsp
        · obtain ⟨Φ, hΦ, hxΦ⟩ := hex_foldr hxu
          exact ⟨Φ, List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨A, Finset.mem_toList.mpr hActx_set, hΦ⟩)), hxΦ⟩
        · obtain ⟨sp, hsp, hxsp'⟩ := hex_foldr_sp hxsp
          have hsp_all : sp ∈ allSpines :=
            List.mem_flatMap.mpr ⟨A, Finset.mem_toList.mpr hActx_set, hsp⟩
          obtain ⟨Φ, hΦ, hxΦ⟩ := hex_foldr (hreorg_cov sp hsp_all hxsp')
          exact ⟨Φ, List.mem_append_right _ hΦ, hxΦ⟩
    obtain ⟨Φ, hΦ, hxΦ⟩ := hmem_cover
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hΦ
    exact Finset.mem_biUnion.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, hxΦ⟩
  have hmax_card : (F'.maxFactorization sep.U).card ≤ 8 * (k + 1) ^ 3 :=
    le_trans
      (F'.card_maxFactorization_le_of_cover
        (fun i => (hcover_ok _ (List.getElem_mem i.2)).1)
        (fun i => (hcover_ok _ (List.getElem_mem i.2)).2)
        hcover_cov)
      hcover_len
  exact ⟨F', hF', hred', hopt', hmax_card,
    fun Φ hΦ hsub => hpres' sep.U Φ (Or.inl rfl) hΦ hsub,
    fun Φ hΦ hsub => hpres' sep.W Φ (Or.inr rfl) hΦ hsub⟩

end MinorDecomp.Dyn
