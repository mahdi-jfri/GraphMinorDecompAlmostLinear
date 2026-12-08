module

public import MinorDecomp.Dyn.TypicalSeq
public import MinorDecomp.Dyn.Factors
public import MinorDecomp.Dyn.ReducedForest
import MinorDecomp.Wram.FastArithHook

/-!
# Spine reorganization for a single interior regular subpath (`[BP22, §7.5]`)

This file formalizes the spine reorganization step of `[BP22, Section 7.5]` (Claims 7.19–7.25)
for a single interior regular subpath `sp : InteriorSpine sep F` of a reduced elimination forest
`F` with respect to a vertex separation `sep = (U, X, W)` of `(G, VG)`.

An `InteriorSpine` requires its
top parent (if any) and its bottom spine child `vbot` to have colors different from the top and
bottom spine vertices, respectively. This guarantees that permuting `sp` via a block-shuffle
permutation `π` from `lemma_7_1_perm`:
* produces a valid reduced elimination forest `F' = reorgForest sp π` (**Claims 7.22, 7.23**),
* does not increase the width (**Claim 7.24**),
* partitions `sp.body ∩ U` into at most `(5 * ℓ + 3) / 2` `U`-factors in `F'` (**Claim 7.25**),
* preserves every monochromatic `U'`-factor (`U' ⊆ U`) and `W'`-factor (`W' ⊆ W`) (`(LD2)`/`(LD3)`),
* leaves every disjoint `InteriorSpine` completely valid with identical `inducedAdhesion` and `Q`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Separations `(U, X, W)` of `(G, VG)` -/

/-- A separation `(U, X, W)` partitioning `↥VG` with no edges between `U` and `W` (`[BP22, §7.5]`). -/
structure Separation (G : SimpleGraph ℕ) (VG : Finset ℕ) where
  U : Finset ↥VG
  X : Finset ↥VG
  W : Finset ↥VG
  disj_UX : Disjoint U X
  disj_UW : Disjoint U W
  disj_XW : Disjoint X W
  cover : U ∪ X ∪ W = Finset.univ
  no_edge : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u.1 w.1

namespace Separation

variable {G : SimpleGraph ℕ} {VG : Finset ℕ} (sep : Separation G VG)

/-- Color of a vertex in `U ∪ W`: `true` for `U` (red), `false` for `W` (blue). -/
def color (v : ↥VG) : Bool := decide (v ∈ sep.U)

lemma color_eq_true_iff {v : ↥VG} : sep.color v = true ↔ v ∈ sep.U := by
  simp [color]

lemma color_eq_false_iff_mem_W {v : ↥VG} (hv : v ∈ sep.U ∪ sep.W) :
    sep.color v = false ↔ v ∈ sep.W := by
  simp only [color, decide_eq_false_iff_not]
  constructor
  · intro hnotU
    exact (Finset.mem_union.mp hv).resolve_left hnotU
  · intro hvW hvU
    exact Finset.disjoint_left.mp sep.disj_UW hvU hvW

lemma mem_U_or_W_of_not_X {v : ↥VG} (hv : v ∉ sep.X) : v ∈ sep.U ∪ sep.W := by
  have hall : v ∈ sep.U ∪ sep.X ∪ sep.W := by rw [sep.cover]; exact Finset.mem_univ v
  rcases Finset.mem_union.mp hall with hUX | hW
  · exact Finset.mem_union_left _ ((Finset.mem_union.mp hUX).resolve_right hv)
  · exact Finset.mem_union_right _ hW

lemma not_mem_X_of_mem_UW {v : ↥VG} (hv : v ∈ sep.U ∪ sep.W) : v ∉ sep.X := by
  rcases Finset.mem_union.mp hv with hvU | hvW
  · exact Finset.disjoint_left.mp sep.disj_UX hvU
  · exact Finset.disjoint_right.mp sep.disj_XW hvW

lemma same_color_of_adj {u v : ↥VG} (hu : u ∈ sep.U ∪ sep.W) (hv : v ∈ sep.U ∪ sep.W)
    (hadj : G.Adj u.1 v.1) : sep.color u = sep.color v := by
  rcases Finset.mem_union.mp hu with huU | huW <;> rcases Finset.mem_union.mp hv with hvU | hvW
  · rw [sep.color_eq_true_iff.mpr huU, sep.color_eq_true_iff.mpr hvU]
  · exact absurd hadj (sep.no_edge u huU v hvW)
  · exact absurd hadj.symm (sep.no_edge v hvU u huW)
  · rw [(sep.color_eq_false_iff_mem_W hu).mpr huW, (sep.color_eq_false_iff_mem_W hv).mpr hvW]

end Separation

/-! ## Interior regular spine subpaths -/

/-- A single interior regular spine subpath `v_0 → v_1 → … → v_{m-1} → vbot` of a reduced
elimination forest `F` with respect to `sep = (U, X, W)`. -/
structure InteriorSpine {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (sep : Separation G VG) (F : RootedForest ↥VG) where
  m : ℕ
  hm : 0 < m
  v : Fin m → ↥VG
  vbot : ↥VG
  v_parent_succ : ∀ (i : Fin m) (hi : i.1 + 1 < m), F.parent (v ⟨i.1 + 1, hi⟩) = some (v i)
  vbot_parent : F.parent vbot = some (v ⟨m - 1, by omega⟩)
  v_in_UW : ∀ i : Fin m, v i ∈ sep.U ∪ sep.W
  offSpine_same_color : ∀ (i : Fin m) (c : ↥VG),
    F.parent c = some (v i) →
    c ≠ (if hi : i.1 + 1 < m then v ⟨i.1 + 1, hi⟩ else vbot) →
    ∀ d ∈ F.subtree c, d ∈ sep.U ∪ sep.W ∧ sep.color d = sep.color (v i)
  not_important : ∀ (i : Fin m) (a : ℕ) (ha : a ∈ VG),
    a ∈ inducedAdhesion G VG F (v i) →
    a ∉ inducedAdhesion G VG F (if hi : i.1 + 1 < m then v ⟨i.1 + 1, hi⟩ else vbot) →
    (⟨a, ha⟩ : ↥VG) ∉ sep.X
  top_diff_color : ∀ p : ↥VG, F.parent (v ⟨0, hm⟩) = some p →
    (v ⟨0, hm⟩ ∈ sep.U → p ∉ sep.U) ∧ (v ⟨0, hm⟩ ∈ sep.W → p ∉ sep.W)
  bot_diff_color :
    (v ⟨m - 1, by omega⟩ ∈ sep.U → vbot ∉ sep.U) ∧ (v ⟨m - 1, by omega⟩ ∈ sep.W → vbot ∉ sep.W)

namespace InteriorSpine

variable {G : SimpleGraph ℕ} {VG : Finset ℕ} {sep : Separation G VG} {F : RootedForest ↥VG}
variable (sp : InteriorSpine sep F)

/-- The spine child of `sp.v i`: either `sp.v (i + 1)` or `sp.vbot`. -/
def nextVert (i : Fin sp.m) : ↥VG :=
  if hi : i.1 + 1 < sp.m then sp.v ⟨i.1 + 1, hi⟩ else sp.vbot

/-- The last index `m - 1 : Fin sp.m`. -/
def lastIdx : Fin sp.m := ⟨sp.m - 1, Nat.sub_lt sp.hm Nat.zero_lt_one⟩

lemma parent_nextVert (i : Fin sp.m) : F.parent (sp.nextVert i) = some (sp.v i) := by
  unfold nextVert
  split_ifs with hi
  · exact sp.v_parent_succ i hi
  · have hm := sp.hm
    have hi2 := i.2
    have hm1 : i = ⟨sp.m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hm1]
    exact sp.vbot_parent

lemma depth_v (i : Fin sp.m) : F.depth (sp.v i) = F.depth (sp.v ⟨0, sp.hm⟩) + i.1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ n ih =>
    have hp := sp.v_parent_succ ⟨n, by omega⟩ hk
    have hsucc := F.depth_eq_succ_of_parent hp
    have hih := ih (by omega)
    dsimp only at hih ⊢
    rw [hsucc, hih]
    omega

lemma depth_vbot : F.depth sp.vbot = F.depth (sp.v ⟨0, sp.hm⟩) + sp.m := by
  have hm := sp.hm
  have h1 := F.depth_eq_succ_of_parent sp.vbot_parent
  have h2 := sp.depth_v ⟨sp.m - 1, by omega⟩
  dsimp only at h2
  omega

lemma v_injective : Function.Injective sp.v := by
  intro i j hij
  have h1 := sp.depth_v i
  have h2 := sp.depth_v j
  have hd : F.depth (sp.v i) = F.depth (sp.v j) := congrArg F.depth hij
  exact Fin.ext (by omega)

lemma v_ne_vbot (i : Fin sp.m) : sp.v i ≠ sp.vbot := by
  intro hEq
  have h1 := sp.depth_v i
  have h2 := sp.depth_vbot
  have hd : F.depth (sp.v i) = F.depth sp.vbot := congrArg F.depth hEq
  have := i.2
  omega

lemma ancestor_v_of_le {i j : Fin sp.m} (hij : i ≤ j) : F.Ancestor (sp.v i) (sp.v j) := by
  rcases j with ⟨k, hk⟩
  have hle : i.1 ≤ k := hij
  induction k with
  | zero =>
    have hi0 : i = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
    rw [hi0]; exact F.ancestor_refl _
  | succ n ih =>
    by_cases heq : i.1 = n + 1
    · have hi : i = ⟨n + 1, hk⟩ := Fin.ext heq
      rw [hi]; exact F.ancestor_refl _
    · have hlt : n < sp.m := by omega
      have hle' : i ≤ ⟨n, hlt⟩ := by change i.1 ≤ n; omega
      exact F.ancestor_trans (ih hlt hle' (by omega))
        (F.ancestor_of_parent (sp.v_parent_succ ⟨n, hlt⟩ hk))

lemma ancestor_v_vbot (i : Fin sp.m) : F.Ancestor (sp.v i) sp.vbot := by
  have hm := sp.hm
  have hi := i.2
  exact F.ancestor_trans (sp.ancestor_v_of_le (show i ≤ ⟨sp.m - 1, by omega⟩ by change i.1 ≤ sp.m - 1; omega))
    (F.ancestor_of_parent sp.vbot_parent)

/-- The slice `C_i = F.subtree (v_i) \ F.subtree (nextVert i)` (`[BP22, §7.5]`). -/
noncomputable def slice (i : Fin sp.m) : Finset ↥VG :=
  F.subtree (sp.v i) \ F.subtree (sp.nextVert i)

/-- The body `B'' = F.subtree (v_0) \ F.subtree vbot` of the interior subpath. -/
noncomputable def body : Finset ↥VG :=
  F.subtree (sp.v ⟨0, sp.hm⟩) \ F.subtree sp.vbot

lemma v_mem_slice (i : Fin sp.m) : sp.v i ∈ sp.slice i := by
  refine Finset.mem_sdiff.mpr ⟨F.self_mem_subtree _, ?_⟩
  intro h
  have h1 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp h)
  have h2 := F.depth_eq_succ_of_parent (sp.parent_nextVert i)
  omega

lemma mem_slice_iff {i : Fin sp.m} {x : ↥VG} :
    x ∈ sp.slice i ↔
      x = sp.v i ∨ ∃ c ∈ F.children (sp.v i), c ≠ sp.nextVert i ∧ F.Ancestor c x := by
  simp only [slice, Finset.mem_sdiff, RootedForest.mem_subtree_iff]
  constructor
  · rintro ⟨hvx, hnot⟩
    by_cases hEq : x = sp.v i
    · exact Or.inl hEq
    · right
      obtain ⟨c, hc, hcx⟩ := (F.strictAncestor_iff_exists_child).mp ⟨hvx, Ne.symm hEq⟩
      refine ⟨c, hc, fun hcn => hnot (hcn ▸ hcx), hcx⟩
  · rintro (rfl | ⟨c, hc, hne, hcx⟩)
    · exact (Finset.mem_sdiff.mp (sp.v_mem_slice i)).imp
        (fun h => (F.mem_subtree_iff).mp h) (fun h h' => h ((F.mem_subtree_iff).mpr h'))
    · refine ⟨F.ancestor_trans (F.ancestor_of_mem_children hc) hcx, fun hnx => ?_⟩
      have hpc : F.parent c = F.parent (sp.nextVert i) :=
        ((F.mem_children_iff).mp hc).trans (sp.parent_nextVert i).symm
      exact Finset.disjoint_left.mp (F.disjoint_subtree_of_parent_eq_ne hpc hne)
        ((F.mem_subtree_iff).mpr hcx) ((F.mem_subtree_iff).mpr hnx)

lemma slice_mono {i : Fin sp.m} {x : ↥VG} (hx : x ∈ sp.slice i) :
    x ∈ sep.U ∪ sep.W ∧ sep.color x = sep.color (sp.v i) := by
  rcases sp.mem_slice_iff.mp hx with rfl | ⟨c, hc, hne, hcx⟩
  · exact ⟨sp.v_in_UW i, rfl⟩
  · exact sp.offSpine_same_color i c ((F.mem_children_iff).mp hc) hne x ((F.mem_subtree_iff).mpr hcx)

lemma slice_disjoint {i j : Fin sp.m} (hne : i ≠ j) : Disjoint (sp.slice i) (sp.slice j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have h1 := Finset.mem_sdiff.mp hxi
  have h2 := Finset.mem_sdiff.mp hxj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hnext : F.Ancestor (sp.nextVert i) (sp.v j) := by
      unfold nextVert
      have hi : i.1 + 1 < sp.m := by omega
      simp only [hi, ↓reduceDIte]
      exact sp.ancestor_v_of_le (show (⟨i.1 + 1, hi⟩ : Fin sp.m) ≤ j by change i.1 + 1 ≤ j.1; omega)
    exact h1.2 (F.subtree_subset_of_ancestor hnext h2.1)
  · have hnext : F.Ancestor (sp.nextVert j) (sp.v i) := by
      unfold nextVert
      have hj : j.1 + 1 < sp.m := by omega
      simp only [hj, ↓reduceDIte]
      exact sp.ancestor_v_of_le (show (⟨j.1 + 1, hj⟩ : Fin sp.m) ≤ i by change j.1 + 1 ≤ i.1; omega)
    exact h2.2 (F.subtree_subset_of_ancestor hnext h1.1)

lemma body_eq_biUnion_slice : sp.body = Finset.univ.biUnion sp.slice := by
  ext x
  simp only [body, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx0, hxnotbot⟩
    -- Pick the largest `i : Fin sp.m` such that `x ∈ F.subtree (sp.v i)`.
    let S : Finset (Fin sp.m) := Finset.univ.filter fun i => x ∈ F.subtree (sp.v i)
    have hSne : S.Nonempty := ⟨⟨0, sp.hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
    obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (fun i => i.1) hSne
    refine ⟨i, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hiS).2, ?_⟩⟩
    unfold nextVert
    split_ifs with hi
    · intro hnext
      have hmem : (⟨i.1 + 1, hi⟩ : Fin sp.m) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩
      have hle : (⟨i.1 + 1, hi⟩ : Fin sp.m).1 ≤ i.1 := himax ⟨i.1 + 1, hi⟩ hmem
      dsimp only at hle
      omega
    · exact hxnotbot
  · rintro ⟨i, hxi⟩
    obtain ⟨hxvi, hxnotnext⟩ := Finset.mem_sdiff.mp hxi
    refine ⟨F.subtree_subset_of_ancestor (sp.ancestor_v_of_le (Nat.zero_le i.1)) hxvi, ?_⟩
    intro hxbot
    have hnext_bot : F.Ancestor (sp.nextVert i) sp.vbot := by
      unfold nextVert
      split_ifs with hi
      · exact sp.ancestor_v_vbot ⟨i.1 + 1, hi⟩
      · exact F.ancestor_refl sp.vbot
    exact hxnotnext (F.subtree_subset_of_ancestor hnext_bot hxbot)

lemma mem_body_iff {x : ↥VG} : x ∈ sp.body ↔ ∃ i : Fin sp.m, x ∈ sp.slice i := by
  rw [sp.body_eq_biUnion_slice]
  simp

lemma vbot_not_mem_body : sp.vbot ∉ sp.body := fun h =>
  (Finset.mem_sdiff.mp h).2 (F.self_mem_subtree sp.vbot)

lemma body_mono_sub_UW : sp.body ⊆ sep.U ∪ sep.W := by
  intro x hx
  obtain ⟨i, hxi⟩ := sp.mem_body_iff.mp hx
  exact (sp.slice_mono hxi).1

lemma v_not_mem_slice_other {i j : Fin sp.m} (hne : i ≠ j) : sp.v i ∉ sp.slice j := fun h =>
  Finset.disjoint_left.mp (sp.slice_disjoint hne) (sp.v_mem_slice i) h

lemma parent_mem_slice_of_ne {i : Fin sp.m} {x p : ↥VG}
    (hx : x ∈ sp.slice i) (hne : x ≠ sp.v i) (hp : F.parent x = some p) :
    p ∈ sp.slice i := by
  rcases sp.mem_slice_iff.mp hx with hEq | ⟨c, hc, hcn, hcx⟩
  · exact absurd hEq hne
  · by_cases hxc : x = c
    · subst hxc
      have hpeq : p = sp.v i := Option.some.inj (hp.symm.trans ((F.mem_children_iff).mp hc))
      exact hpeq ▸ sp.v_mem_slice i
    · exact sp.mem_slice_iff.mpr
        (Or.inr ⟨c, hc, hcn, F.ancestor_parent_of_ne hcx (Ne.symm hxc) hp⟩)

/-! ## Claims 7.19, 7.20, 7.21: `Q_i`, telescoping, and `pmax`/`pmin` bounds -/

/-- `Q_i = adh_s(v_i) \ adh_s(nextVert i)` (`[BP22, §7.5]`). -/
noncomputable def Q (i : Fin sp.m) : Finset ℕ :=
  inducedAdhesion G VG F (sp.v i) \ inducedAdhesion G VG F (sp.nextVert i)

/-- The word `x_i = +(-)^{|Q_i|}` (`[BP22, §7.5]`). -/
noncomputable def word (i : Fin sp.m) : List Sign :=
  Sign.plus :: List.replicate (sp.Q i).card Sign.minus

lemma mem_Q_iff {i : Fin sp.m} {a : ℕ} :
    a ∈ sp.Q i ↔
      ∃ (ha : a ∈ VG), F.Ancestor ⟨a, ha⟩ (sp.v i) ∧ a ≠ (sp.v i).1 ∧
        (∃ d ∈ sp.slice i, G.Adj a d.1) ∧
        (∀ d ∈ F.subtree (sp.nextVert i), ¬ G.Adj a d.1) := by
  simp only [Q, Finset.mem_sdiff, mem_inducedAdhesion_iff]
  constructor
  · rintro ⟨⟨ha, havi, hne, d, hvid, hadj⟩, hnot⟩
    have hno_next : ∀ d' ∈ F.subtree (sp.nextVert i), ¬ G.Adj a d'.1 := by
      intro d' hd' hadj'
      have ha_next : F.Ancestor ⟨a, ha⟩ (sp.nextVert i) :=
        F.ancestor_trans havi (F.ancestor_of_parent (sp.parent_nextVert i))
      have hne_next : a ≠ (sp.nextVert i).1 := by
        intro hEq
        have h1 := F.depth_le_of_ancestor havi
        have h2 := F.depth_eq_succ_of_parent (sp.parent_nextVert i)
        have hsub : (⟨a, ha⟩ : ↥VG) = sp.nextVert i := Subtype.ext hEq
        rw [hsub] at h1
        omega
      exact hnot ⟨ha, ha_next, hne_next, d', (F.mem_subtree_iff).mp hd', hadj'⟩
    have hd_slice : d ∈ sp.slice i := by
      refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hvid, fun hd_next => hno_next d hd_next hadj⟩
    exact ⟨ha, havi, hne, ⟨d, hd_slice, hadj⟩, hno_next⟩
  · rintro ⟨ha, havi, hne, ⟨d, hd_slice, hadj⟩, hno_next⟩
    refine ⟨⟨ha, havi, hne, d, (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hd_slice).1, hadj⟩, ?_⟩
    rintro ⟨_, _, _, d', hd', hadj'⟩
    exact hno_next d' ((F.mem_subtree_iff).mpr hd') hadj'

/-- **Claim 7.19** (`[BP22, §7.5]`, `cl:Q-mono`): every vertex in `Q_i` lies in `U ∪ W` and has the
same color as `v_i`. -/
lemma claim_7_19 {i : Fin sp.m} {a : ℕ} (haQ : a ∈ sp.Q i) :
    ∃ (ha : a ∈ VG), (⟨a, ha⟩ : ↥VG) ∈ sep.U ∪ sep.W ∧
      sep.color ⟨a, ha⟩ = sep.color (sp.v i) := by
  obtain ⟨ha, _, _, ⟨d, hd_slice, hadj⟩, _⟩ := sp.mem_Q_iff.mp haQ
  have ha_notX : (⟨a, ha⟩ : ↥VG) ∉ sep.X :=
    sp.not_important i a ha (Finset.mem_sdiff.mp haQ).1 (Finset.mem_sdiff.mp haQ).2
  have ha_UW : (⟨a, ha⟩ : ↥VG) ∈ sep.U ∪ sep.W := sep.mem_U_or_W_of_not_X ha_notX
  have hd_mono := sp.slice_mono hd_slice
  refine ⟨ha, ha_UW, (sep.same_color_of_adj ha_UW hd_mono.1 hadj).trans hd_mono.2⟩

/-- For reduced `F`, `adh_s(nextVert i) \ adh_s(v_i) = {v_i}`. -/
lemma inducedAdhesion_next_sdiff (hred : IsReduced G VG F) (i : Fin sp.m) :
    inducedAdhesion G VG F (sp.nextVert i) \ inducedAdhesion G VG F (sp.v i) = {(sp.v i).1} := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_inducedAdhesion_iff]
  constructor
  · rintro ⟨⟨ha, ha_next, hne_next, d, hdn, hadj⟩, hnot⟩
    by_contra hne_vi
    have ha_vi : F.Ancestor ⟨a, ha⟩ (sp.v i) :=
      F.ancestor_parent_of_ne ha_next (fun h => hne_next (congrArg Subtype.val h)) (sp.parent_nextVert i)
    exact hnot ⟨ha, ha_vi, hne_vi, d,
      F.ancestor_trans (F.ancestor_of_parent (sp.parent_nextVert i)) hdn, hadj⟩
  · rintro rfl
    obtain ⟨d, hdn, hadj⟩ := hred (sp.v i) (sp.nextVert i) (sp.parent_nextVert i)
    refine ⟨⟨(sp.v i).2, F.ancestor_of_parent (sp.parent_nextVert i), ?_, d, hdn, hadj⟩, ?_⟩
    · intro hEq
      have h1 := F.depth_eq_succ_of_parent (sp.parent_nextVert i)
      have hsub : sp.v i = sp.nextVert i := Subtype.ext hEq
      rw [hsub] at h1; omega
    · rintro ⟨_, _, hne, _⟩; exact hne rfl

/-- **Claim 7.20** (`[BP22, §7.5]`, `cl:telescope`):
`wsum (sp.word i) = |adh_s(nextVert i)| - |adh_s(v_i)|`. -/
lemma claim_7_20 (hred : IsReduced G VG F) (i : Fin sp.m) :
    wsum (sp.word i) =
      (inducedAdhesion G VG F (sp.nextVert i)).card - (inducedAdhesion G VG F (sp.v i)).card := by
  rw [word, wsum_plus_minus]
  set A := inducedAdhesion G VG F (sp.v i)
  set B := inducedAdhesion G VG F (sp.nextVert i)
  have hBA : (B \ A).card = 1 := by
    rw [sp.inducedAdhesion_next_sdiff hred i, Finset.card_singleton]
  have h1 : A.card = (A \ B).card + (A ∩ B).card := (Finset.card_sdiff_add_card_inter A B).symm
  have h2 : B.card = (B \ A).card + (B ∩ A).card := (Finset.card_sdiff_add_card_inter B A).symm
  rw [Finset.inter_comm] at h2
  change (1 : ℤ) - ((A \ B).card : ℤ) = (B.card : ℤ) - (A.card : ℤ)
  omega

/-- Per-color telescoping for Claim 7.21:
`wsum` of `sp.word i` (if `color (v_i) = c`, else `0`) equals
`|adh_s(nextVert i) ∩ C| - |adh_s(v_i) ∩ C|`. -/
private lemma claim_7_20_color (hred : IsReduced G VG F) (c : Bool) (i : Fin sp.m) :
    let C : Finset ℕ := (if c then sep.U else sep.W).image Subtype.val
    (if sep.color (sp.v i) = c then wsum (sp.word i) else 0) =
      ((inducedAdhesion G VG F (sp.nextVert i) ∩ C).card : ℤ) -
        ((inducedAdhesion G VG F (sp.v i) ∩ C).card : ℤ) := by
  intro C
  set A := inducedAdhesion G VG F (sp.v i)
  set B := inducedAdhesion G VG F (sp.nextVert i)
  have hvi_C : (sp.v i).1 ∈ C ↔ sep.color (sp.v i) = c := by
    cases c
    · simp only [C, Bool.false_eq_true, ↓reduceIte, Finset.mem_image, sep.color_eq_false_iff_mem_W (sp.v_in_UW i)]
      exact ⟨fun ⟨y, hyW, hy⟩ => (Subtype.ext hy) ▸ hyW, fun h => ⟨sp.v i, h, rfl⟩⟩
    · simp only [C, ↓reduceIte, Finset.mem_image, sep.color_eq_true_iff]
      exact ⟨fun ⟨y, hyU, hy⟩ => (Subtype.ext hy) ▸ hyU, fun h => ⟨sp.v i, h, rfl⟩⟩
  have hQ_C : ∀ a ∈ sp.Q i, a ∈ C ↔ sep.color (sp.v i) = c := by
    intro a haQ
    obtain ⟨ha, haUW, hacol⟩ := sp.claim_7_19 haQ
    cases c
    · simp only [C, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
      rw [← hacol, sep.color_eq_false_iff_mem_W haUW]
      exact ⟨fun ⟨y, hyW, hy⟩ => (Subtype.ext hy : y = ⟨a, ha⟩) ▸ hyW, fun h => ⟨⟨a, ha⟩, h, rfl⟩⟩
    · simp only [C, ↓reduceIte, Finset.mem_image]
      rw [← hacol, sep.color_eq_true_iff]
      exact ⟨fun ⟨y, hyU, hy⟩ => (Subtype.ext hy : y = ⟨a, ha⟩) ▸ hyU, fun h => ⟨⟨a, ha⟩, h, rfl⟩⟩
  have h1 : (A ∩ C).card = ((A ∩ C) \ (B ∩ C)).card + ((A ∩ C) ∩ (B ∩ C)).card :=
    (Finset.card_sdiff_add_card_inter _ _).symm
  have h2 : (B ∩ C).card = ((B ∩ C) \ (A ∩ C)).card + ((B ∩ C) ∩ (A ∩ C)).card :=
    (Finset.card_sdiff_add_card_inter _ _).symm
  rw [Finset.inter_comm (B ∩ C)] at h2
  have hsdiff_AB : (A ∩ C) \ (B ∩ C) = (A \ B) ∩ C := by ext x; simp; tauto
  have hsdiff_BA : (B ∩ C) \ (A ∩ C) = (B \ A) ∩ C := by ext x; simp; tauto
  rw [hsdiff_AB] at h1
  rw [hsdiff_BA, sp.inducedAdhesion_next_sdiff hred i] at h2
  split_ifs with hcol
  · have hQsub : sp.Q i ⊆ C := fun a ha => (hQ_C a ha).mpr hcol
    have hAB_eq : (A \ B) ∩ C = sp.Q i := Finset.inter_eq_left.mpr hQsub
    have hBA_eq : ({(sp.v i).1} : Finset ℕ) ∩ C = {(sp.v i).1} :=
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (hvi_C.mpr hcol))
    rw [hAB_eq] at h1
    rw [hBA_eq, Finset.card_singleton] at h2
    rw [word, wsum_plus_minus]
    omega
  · have hQdisj : (A \ B) ∩ C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨haQ, haC⟩ := Finset.mem_inter.mp ha
      exact hcol ((hQ_C a haQ).mp haC)
    have hBA_empty : ({(sp.v i).1} : Finset ℕ) ∩ C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨haEq, haC⟩ := Finset.mem_inter.mp ha
      rw [Finset.mem_singleton.mp haEq] at haC
      exact hcol (hvi_C.mp haC)
    rw [hQdisj, Finset.card_empty] at h1
    rw [hBA_empty, Finset.card_empty] at h2
    omega

/-- Prefix telescoping of `sp.word` along `0 .. k`. -/
lemma wsum_take_word (hred : IsReduced G VG F) (k : ℕ) (hk : k ≤ sp.m) :
    wsum (((List.finRange sp.m).take k).flatMap sp.word) =
      (inducedAdhesion G VG F (if h : k < sp.m then sp.v ⟨k, h⟩ else sp.vbot)).card -
        (inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩)).card := by
  induction k with
  | zero => simp [sp.hm]
  | succ n ih =>
    have hn : n < sp.m := by omega
    have htake : (List.finRange sp.m).take (n + 1) =
        (List.finRange sp.m).take n ++ [⟨n, hn⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.flatMap_append, wsum_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hn, ↓reduceDIte]
    have hstep := sp.claim_7_20 hred ⟨n, hn⟩
    unfold nextVert at hstep
    dsimp only at hstep
    rw [hstep]
    omega

/-- **Claim 7.21** (`[BP22, §7.5]`, `cl:reshuffle-prerequisites`):
`pmax(h) ≤ ℓ + 1 - |adh_s(v_0)|` and `pmin(h_c) ≥ -ℓ` for both colors `c`. -/
lemma claim_7_21 (hred : IsReduced G VG F) {ℓ : ℕ}
    (hw : EliminationForestWidthAtMost G VG F ℓ) :
    pmax ((List.finRange sp.m).flatMap sp.word) ≤
      ((ℓ + 1 - (inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩)).card : ℕ) : ℤ) ∧
    ∀ c : Bool,
      -(ℓ : ℤ) ≤
        pmin (((List.finRange sp.m).filter fun i => sep.color (sp.v i) == c).flatMap sp.word) := by
  have hadh_le : ∀ x : ↥VG, (inducedAdhesion G VG F x).card ≤ ℓ := card_inducedAdhesion_le hw
  constructor
  · -- Prove by induction on `k ≤ sp.m` that `pmax ((finRange.take k).flatMap word) ≤ ℓ + 1 - |adh(v_0)|`.
    have hpref : ∀ k (hk : k ≤ sp.m),
        pmax (((List.finRange sp.m).take k).flatMap sp.word) ≤
          (ℓ : ℤ) + 1 - (inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩)).card := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.take_zero, List.flatMap_nil, pmax_nil]
        have := hadh_le (sp.v ⟨0, sp.hm⟩)
        omega
      | succ n ih =>
        have hn : n < sp.m := by omega
        have htake : (List.finRange sp.m).take (n + 1) =
            (List.finRange sp.m).take n ++ [⟨n, hn⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        rw [htake, List.flatMap_append, pmax_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have h1 := ih (by omega)
        have h2 := sp.wsum_take_word hred n (by omega)
        simp only [hn, ↓reduceDIte] at h2
        have h3 : pmax (sp.word ⟨n, hn⟩) = 1 := pmax_plus_minus _
        have h4 := hadh_le (sp.v ⟨n, hn⟩)
        omega
    have hfull := hpref sp.m le_rfl
    rw [List.take_of_length_le (by simp)] at hfull
    have h0 := hadh_le (sp.v ⟨0, sp.hm⟩)
    omega
  · intro c
    let C : Finset ℕ := (if c then sep.U else sep.W).image Subtype.val
    -- Prove simultaneously `wsum` telescoping and `pmin ≥ -ℓ` for `take k`.
    have hboth : ∀ k (hk : k ≤ sp.m),
        wsum ((((List.finRange sp.m).take k).filter fun i => sep.color (sp.v i) == c).flatMap sp.word) =
          ((inducedAdhesion G VG F (if h : k < sp.m then sp.v ⟨k, h⟩ else sp.vbot) ∩ C).card : ℤ) -
            ((inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩) ∩ C).card : ℤ) ∧
        -(ℓ : ℤ) ≤
          pmin ((((List.finRange sp.m).take k).filter fun i => sep.color (sp.v i) == c).flatMap sp.word) := by
      intro k hk
      induction k with
      | zero => simp [sp.hm]
      | succ n ih =>
        have hn : n < sp.m := by omega
        obtain ⟨ih_sum, ih_min⟩ := ih (by omega)
        simp only [hn, ↓reduceDIte] at ih_sum
        have htake : (List.finRange sp.m).take (n + 1) =
            (List.finRange sp.m).take n ++ [⟨n, hn⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        rw [htake, List.filter_append, List.flatMap_append, wsum_append, pmin_append]
        have hstep := sp.claim_7_20_color hred c ⟨n, hn⟩
        change (if sep.color (sp.v ⟨n, hn⟩) = c then wsum (sp.word ⟨n, hn⟩) else 0) =
          ((inducedAdhesion G VG F (sp.nextVert ⟨n, hn⟩) ∩ C).card : ℤ) -
            ((inducedAdhesion G VG F (sp.v ⟨n, hn⟩) ∩ C).card : ℤ) at hstep
        unfold nextVert at hstep
        dsimp only at hstep
        by_cases hcol : sep.color (sp.v ⟨n, hn⟩) = c
        · have hbeq : (sep.color (sp.v ⟨n, hn⟩) == c) = true := by simp [hcol]
          simp only [List.filter_cons, hbeq, ↓reduceIte, List.filter_nil, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
          simp only [hcol, ↓reduceIte] at hstep
          have hsum_eq :
              wsum ((((List.finRange sp.m).take n).filter fun i => sep.color (sp.v i) == c).flatMap sp.word) +
                wsum (sp.word ⟨n, hn⟩) =
              ((inducedAdhesion G VG F (if h : n + 1 < sp.m then sp.v ⟨n + 1, h⟩ else sp.vbot) ∩ C).card : ℤ) -
                ((inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩) ∩ C).card : ℤ) := by
            omega
          refine ⟨hsum_eq, ?_⟩
          have hpmin_w : pmin (sp.word ⟨n, hn⟩) = min 0 (wsum (sp.word ⟨n, hn⟩)) := by
            rw [word, pmin_plus_minus, wsum_plus_minus]
          rw [hpmin_w]
          have h0 : ((inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩) ∩ C).card : ℤ) ≤ ℓ := by
            exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_left) (hadh_le _)
          omega
        · have hbeq : (sep.color (sp.v ⟨n, hn⟩) == c) = false := by
            cases hc1 : sep.color (sp.v ⟨n, hn⟩) <;> cases hc2 : c <;> simp_all
          simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
            List.flatMap_nil, wsum_nil, pmin_nil, add_zero]
          simp only [hcol, ↓reduceIte] at hstep
          refine ⟨?_, ?_⟩
          · rw [ih_sum]; omega
          · have h0 : ((inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩) ∩ C).card : ℤ) ≤ ℓ := by
              exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_left) (hadh_le _)
            omega
    have hfull := (hboth sp.m le_rfl).2
    rwa [List.take_of_length_le (by simp)] at hfull

/-! ## Reorganizing `F` along `sp` via a permutation `π` -/

/-- Helper for `reorgParent` on spine indices. -/
def reorgParentIdx (π : Equiv.Perm (Fin sp.m)) (i : Fin sp.m) : Option ↥VG :=
  let k := π.symm i
  if hk : k.1 = 0 then
    F.parent (sp.v ⟨0, sp.hm⟩)
  else
    some (sp.v (π ⟨k.1 - 1, by have := k.2; omega⟩))

/-- The reorganized parent map `reorgParent sp π` (`[BP22, §7.5]`). -/
noncomputable def reorgParent (π : Equiv.Perm (Fin sp.m)) (x : ↥VG) : Option ↥VG :=
  if x = sp.vbot then
    some (sp.v (π sp.lastIdx))
  else if hv : ∃ i : Fin sp.m, x = sp.v i then
    sp.reorgParentIdx π (Classical.choose hv)
  else
    F.parent x

lemma reorgParent_vbot (π : Equiv.Perm (Fin sp.m)) :
    sp.reorgParent π sp.vbot = some (sp.v (π sp.lastIdx)) := by
  simp [reorgParent]

lemma reorgParent_v_zero (π : Equiv.Perm (Fin sp.m)) :
    sp.reorgParent π (sp.v (π ⟨0, sp.hm⟩)) = F.parent (sp.v ⟨0, sp.hm⟩) := by
  have hne : sp.v (π ⟨0, sp.hm⟩) ≠ sp.vbot := sp.v_ne_vbot _
  have hex : ∃ i : Fin sp.m, sp.v (π ⟨0, sp.hm⟩) = sp.v i := ⟨π ⟨0, sp.hm⟩, rfl⟩
  simp only [reorgParent, hne, ↓reduceIte, hex, ↓reduceDIte]
  have hch : Classical.choose hex = π ⟨0, sp.hm⟩ := sp.v_injective (Classical.choose_spec hex).symm
  rw [hch]
  simp [reorgParentIdx]

lemma reorgParent_v_succ (π : Equiv.Perm (Fin sp.m)) (k : Fin sp.m) (hk : k.1 + 1 < sp.m) :
    sp.reorgParent π (sp.v (π ⟨k.1 + 1, hk⟩)) = some (sp.v (π k)) := by
  have hne : sp.v (π ⟨k.1 + 1, hk⟩) ≠ sp.vbot := sp.v_ne_vbot _
  have hex : ∃ i : Fin sp.m, sp.v (π ⟨k.1 + 1, hk⟩) = sp.v i := ⟨π ⟨k.1 + 1, hk⟩, rfl⟩
  simp only [reorgParent, hne, ↓reduceIte, hex, ↓reduceDIte]
  have hch : Classical.choose hex = π ⟨k.1 + 1, hk⟩ := sp.v_injective (Classical.choose_spec hex).symm
  rw [hch]
  simp [reorgParentIdx]

lemma reorgParent_other (π : Equiv.Perm (Fin sp.m)) {x : ↥VG}
    (hnotbot : x ≠ sp.vbot) (hnotv : ∀ i : Fin sp.m, x ≠ sp.v i) :
    sp.reorgParent π x = F.parent x := by
  have hnotex : ¬ ∃ i : Fin sp.m, x = sp.v i := fun ⟨i, hi⟩ => hnotv i hi
  simp [reorgParent, hnotbot, hnotex]

/-- Auxiliary depth function certifying acyclicity of `reorgParent sp π`. -/
private noncomputable def newDepth (π : Equiv.Perm (Fin sp.m)) (x : ↥VG) : ℕ :=
  if h : ∃ i : Fin sp.m, x ∈ sp.slice i then
    let i := Classical.choose h
    F.depth (sp.v ⟨0, sp.hm⟩) + (π.symm i).1 + (F.depth x - F.depth (sp.v i))
  else
    F.depth x

private lemma newDepth_of_mem_slice (π : Equiv.Perm (Fin sp.m)) {i : Fin sp.m} {x : ↥VG}
    (hx : x ∈ sp.slice i) :
    sp.newDepth π x = F.depth (sp.v ⟨0, sp.hm⟩) + (π.symm i).1 + (F.depth x - F.depth (sp.v i)) := by
  have hex : ∃ j : Fin sp.m, x ∈ sp.slice j := ⟨i, hx⟩
  simp only [newDepth, hex, ↓reduceDIte]
  have hch : Classical.choose hex = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (sp.slice_disjoint hne) (Classical.choose_spec hex) hx
  rw [hch]

private lemma newDepth_of_not_body (π : Equiv.Perm (Fin sp.m)) {x : ↥VG} (hx : x ∉ sp.body) :
    sp.newDepth π x = F.depth x := by
  have hnot : ¬ ∃ i : Fin sp.m, x ∈ sp.slice i := fun h => hx (sp.mem_body_iff.mpr h)
  simp [newDepth, hnot]

private lemma newDepth_lt_of_reorgParent (π : Equiv.Perm (Fin sp.m)) {x p : ↥VG}
    (hp : sp.reorgParent π x = some p) :
    sp.newDepth π p < sp.newDepth π x := by
  by_cases hbot : x = sp.vbot
  · subst hbot
    rw [sp.reorgParent_vbot] at hp
    have hp_eq : p = sp.v (π sp.lastIdx) := (Option.some.inj hp).symm
    subst hp_eq
    have hnot : sp.vbot ∉ sp.body := sp.vbot_not_mem_body
    rw [sp.newDepth_of_not_body π hnot, sp.newDepth_of_mem_slice π (sp.v_mem_slice _),
      Equiv.symm_apply_apply, Nat.sub_self, add_zero, sp.depth_vbot]
    have hm := sp.hm
    dsimp only [lastIdx]
    omega
  · by_cases hv : ∃ i : Fin sp.m, x = sp.v i
    · obtain ⟨i, rfl⟩ := hv
      set k := π.symm i with hk_def
      have hi_eq : i = π k := (Equiv.apply_symm_apply π i).symm
      rw [hi_eq] at hp ⊢
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = ⟨0, sp.hm⟩ := Fin.ext hk0
        rw [hk_eq] at hp ⊢
        rw [sp.reorgParent_v_zero] at hp
        have hp_notbody : p ∉ sp.body := by
          intro hp_in
          have h1 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hp_in).1)
          have h2 := F.depth_eq_succ_of_parent hp
          omega
        rw [sp.newDepth_of_not_body π hp_notbody, sp.newDepth_of_mem_slice π (sp.v_mem_slice _),
          Equiv.symm_apply_apply, Nat.sub_self]
        have h2 := F.depth_eq_succ_of_parent hp
        dsimp only
        omega
      · have hk2 := k.2
        have hk_eq : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hk_eq] at hp ⊢
        rw [sp.reorgParent_v_succ π ⟨k.1 - 1, by omega⟩ (by dsimp only; omega)] at hp
        have hp_eq : p = sp.v (π ⟨k.1 - 1, by omega⟩) := (Option.some.inj hp).symm
        subst hp_eq
        rw [sp.newDepth_of_mem_slice π (sp.v_mem_slice _),
          sp.newDepth_of_mem_slice π (sp.v_mem_slice _),
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, Nat.sub_self, Nat.sub_self]
        dsimp only
        omega
    · push Not at hv
      rw [sp.reorgParent_other π hbot hv] at hp
      by_cases hxbody : x ∈ sp.body
      · obtain ⟨i, hxi⟩ := sp.mem_body_iff.mp hxbody
        have hpi : p ∈ sp.slice i := sp.parent_mem_slice_of_ne hxi (hv i) hp
        rw [sp.newDepth_of_mem_slice π hpi, sp.newDepth_of_mem_slice π hxi]
        have h1 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hpi).1)
        have h2 := F.depth_eq_succ_of_parent hp
        omega
      · have hp_notbody : p ∉ sp.body := by
          intro hpbody
          have hp0 := (Finset.mem_sdiff.mp hpbody).1
          have hx0 : x ∈ F.subtree (sp.v ⟨0, sp.hm⟩) :=
            F.subtree_subset_of_ancestor ((F.mem_subtree_iff).mp hp0)
              ((F.mem_subtree_iff).mpr (F.ancestor_of_parent hp))
          have hxbot : x ∈ F.subtree sp.vbot := by
            by_contra hnot; exact hxbody (Finset.mem_sdiff.mpr ⟨hx0, hnot⟩)
          have hne_bot : sp.vbot ≠ x := Ne.symm hbot
          have hpbot : F.Ancestor sp.vbot p :=
            F.ancestor_parent_of_ne ((F.mem_subtree_iff).mp hxbot) hne_bot hp
          exact (Finset.mem_sdiff.mp hpbody).2 ((F.mem_subtree_iff).mpr hpbot)
        rw [sp.newDepth_of_not_body π hp_notbody, sp.newDepth_of_not_body π hxbody]
        have := F.depth_eq_succ_of_parent hp
        omega

/-- The reorganized rooted forest `F' = reorgForest sp π` (`[BP22, §7.5]`). -/
noncomputable def reorgForest (π : Equiv.Perm (Fin sp.m)) : RootedForest ↥VG where
  parent := sp.reorgParent π
  reaches_none := by
    intro x
    induction hd : sp.newDepth π x using Nat.strong_induction_on generalizing x with
    | ind d ih =>
      cases hp : sp.reorgParent π x with
      | none => exact ⟨1, by simp [parentStep, hp]⟩
      | some p =>
        have hlt : sp.newDepth π p < d := hd ▸ sp.newDepth_lt_of_reorgParent π hp
        obtain ⟨n, hn⟩ := ih (sp.newDepth π p) hlt p rfl
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        change (parentStep (sp.reorgParent π))^[n] (sp.reorgParent π x) = none
        rw [hp]
        exact hn

/-! ## Exact ancestor characterizations in `reorgForest sp π` -/

lemma reorgForest_ancestor_v_iff (π : Equiv.Perm (Fin sp.m)) (k₁ k₂ : Fin sp.m) :
    (sp.reorgForest π).Ancestor (sp.v (π k₁)) (sp.v (π k₂)) ↔ k₁ ≤ k₂ := by
  constructor
  · intro h
    have hnd : ∀ {a b : ↥VG}, (sp.reorgForest π).Ancestor a b →
        sp.newDepth π a ≤ sp.newDepth π b := by
      intro a b hab
      rcases hab with ⟨n, hn⟩
      induction n generalizing b with
      | zero =>
        have : b = a := Option.some.inj hn
        rw [this]
      | succ m ih =>
        rw [Function.iterate_succ_apply] at hn
        change (sp.reorgForest π).step^[m] (sp.reorgParent π b) = some a at hn
        cases hp : sp.reorgParent π b with
        | none => rw [hp, (sp.reorgForest π).step_iterate_none] at hn; cases hn
        | some p =>
          rw [hp] at hn
          have h1 := ih hn
          have h2 := sp.newDepth_lt_of_reorgParent π hp
          omega
    have hle := hnd h
    rw [sp.newDepth_of_mem_slice π (sp.v_mem_slice _), sp.newDepth_of_mem_slice π (sp.v_mem_slice _),
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Nat.sub_self, Nat.sub_self] at hle
    change k₁.1 ≤ k₂.1
    omega
  · intro hle
    rcases k₂ with ⟨n, hn⟩
    have hle' : k₁.1 ≤ n := hle
    induction n with
    | zero =>
      have hk1 : k₁ = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
      rw [hk1]; exact (sp.reorgForest π).ancestor_refl _
    | succ r ih =>
      by_cases heq : k₁.1 = r + 1
      · have hk1 : k₁ = ⟨r + 1, hn⟩ := Fin.ext heq
        rw [hk1]; exact (sp.reorgForest π).ancestor_refl _
      · have hr : r < sp.m := by omega
        have hle'' : k₁ ≤ ⟨r, hr⟩ := by change k₁.1 ≤ r; omega
        exact (sp.reorgForest π).ancestor_trans (ih hr hle'' (by omega))
          ((sp.reorgForest π).ancestor_of_parent (sp.reorgParent_v_succ π ⟨r, hr⟩ hn))

lemma reorgForest_ancestor_v_vbot (π : Equiv.Perm (Fin sp.m)) (i : Fin sp.m) :
    (sp.reorgForest π).Ancestor (sp.v i) sp.vbot := by
  have hm := sp.hm
  have hi := (π.symm i).2
  have h1 : (sp.reorgForest π).Ancestor (sp.v (π (π.symm i))) (sp.v (π sp.lastIdx)) :=
    (sp.reorgForest_ancestor_v_iff π _ _).mpr (by change (π.symm i).1 ≤ sp.m - 1; omega)
  rw [Equiv.apply_symm_apply] at h1
  exact (sp.reorgForest π).ancestor_trans h1
    ((sp.reorgForest π).ancestor_of_parent (sp.reorgParent_vbot π))

lemma reorgForest_ancestor_within_slice (π : Equiv.Perm (Fin sp.m)) {i : Fin sp.m} {a b : ↥VG}
    (ha : a ∈ sp.slice i) (hb : b ∈ sp.slice i) :
    (sp.reorgForest π).Ancestor a b ↔ F.Ancestor a b := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero => exact (Option.some.inj hn) ▸ F.ancestor_refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hn
      change (sp.reorgForest π).step^[m] (sp.reorgParent π b) = some a at hn
      by_cases hbv : b = sp.v i
      · subst hbv
        -- `a` is an ancestor of `sp.v i` in `F'` AND `a ∈ sp.slice i`, so `a = sp.v i`!
        have hnd : sp.newDepth π a < sp.newDepth π (sp.v i) := by
          cases hp : sp.reorgParent π (sp.v i) with
          | none => rw [hp, (sp.reorgForest π).step_iterate_none] at hn; cases hn
          | some p =>
            rw [hp] at hn
            have h1 : ∀ {x y : ↥VG} {k : ℕ}, (sp.reorgForest π).step^[k] (some y) = some x →
                sp.newDepth π x ≤ sp.newDepth π y := by
              intro x y k hk
              induction k generalizing y with
              | zero => exact (Option.some.inj hk) ▸ le_rfl
              | succ r ihr =>
                rw [Function.iterate_succ_apply] at hk
                change (sp.reorgForest π).step^[r] (sp.reorgParent π y) = some x at hk
                cases hpy : sp.reorgParent π y with
                | none => rw [hpy, (sp.reorgForest π).step_iterate_none] at hk; cases hk
                | some q =>
                  rw [hpy] at hk
                  have := ihr hk
                  have := sp.newDepth_lt_of_reorgParent π hpy
                  omega
            have := h1 hn
            have := sp.newDepth_lt_of_reorgParent π hp
            omega
        rw [sp.newDepth_of_mem_slice π ha, sp.newDepth_of_mem_slice π (sp.v_mem_slice i),
          Nat.sub_self] at hnd
        omega
      · have hnotbot : b ≠ sp.vbot := fun h => (Finset.mem_sdiff.mp (sp.mem_body_iff.mpr ⟨i, hb⟩)).2
          (h ▸ F.self_mem_subtree _)
        have hnotv : ∀ j : Fin sp.m, b ≠ sp.v j := fun j hEq => by
          by_cases hij : j = i
          · exact hbv (hij ▸ hEq)
          · exact sp.v_not_mem_slice_other hij (hEq ▸ hb)
        rw [sp.reorgParent_other π hnotbot hnotv] at hn
        cases hpb : F.parent b with
        | none => rw [hpb, (sp.reorgForest π).step_iterate_none] at hn; cases hn
        | some p =>
          rw [hpb] at hn
          have hpi : p ∈ sp.slice i := sp.parent_mem_slice_of_ne hb hbv hpb
          exact F.ancestor_trans (ih hpi hn) (F.ancestor_of_parent hpb)
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero => exact (Option.some.inj hn) ▸ (sp.reorgForest π).ancestor_refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hn
      change F.step^[m] (F.parent b) = some a at hn
      by_cases hbv : b = sp.v i
      · subst hbv
        have h1 : F.Ancestor a (sp.v i) := ⟨m + 1, by
          rw [Function.iterate_succ_apply]; exact hn⟩
        have h2 : F.Ancestor (sp.v i) a := (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp ha).1
        rw [F.ancestor_antisymm h1 h2]
        exact (sp.reorgForest π).ancestor_refl _
      · have hnotbot : b ≠ sp.vbot := fun h => (Finset.mem_sdiff.mp (sp.mem_body_iff.mpr ⟨i, hb⟩)).2
          (h ▸ F.self_mem_subtree _)
        have hnotv : ∀ j : Fin sp.m, b ≠ sp.v j := fun j hEq => by
          by_cases hij : j = i
          · exact hbv (hij ▸ hEq)
          · exact sp.v_not_mem_slice_other hij (hEq ▸ hb)
        cases hpb : F.parent b with
        | none => rw [hpb, F.step_iterate_none] at hn; cases hn
        | some p =>
          rw [hpb] at hn
          have hpi : p ∈ sp.slice i := sp.parent_mem_slice_of_ne hb hbv hpb
          have hpar' : (sp.reorgForest π).parent b = some p := by
            change sp.reorgParent π b = some p
            rw [sp.reorgParent_other π hnotbot hnotv, hpb]
          exact (sp.reorgForest π).ancestor_trans (ih hpi hn)
            ((sp.reorgForest π).ancestor_of_parent hpar')

/-- Helper: every ancestor of `sp.v 0` strictly above `sp.v 0` has the same parent path in `F`
and in `reorgForest sp π`. -/
private lemma reorgForest_ancestor_above_iff (π : Equiv.Perm (Fin sp.m)) {a b : ↥VG}
    (hb : b ∉ F.subtree (sp.v ⟨0, sp.hm⟩)) :
    (sp.reorgForest π).Ancestor a b ↔ F.Ancestor a b := by
  have hwalk : ∀ (x : ↥VG), x ∉ F.subtree (sp.v ⟨0, sp.hm⟩) →
      sp.reorgParent π x = F.parent x ∧
      (∀ p, F.parent x = some p → p ∉ F.subtree (sp.v ⟨0, sp.hm⟩)) := by
    intro x hx
    have hnotbot : x ≠ sp.vbot := fun h => hx (h ▸ (F.mem_subtree_iff).mpr (sp.ancestor_v_vbot _))
    have hnotv : ∀ i : Fin sp.m, x ≠ sp.v i := fun i h =>
      hx (h ▸ (F.mem_subtree_iff).mpr (sp.ancestor_v_of_le (Nat.zero_le i.1)))
    refine ⟨sp.reorgParent_other π hnotbot hnotv, fun p hp hp_in => hx ?_⟩
    exact (F.mem_subtree_iff).mpr (F.ancestor_trans ((F.mem_subtree_iff).mp hp_in) (F.ancestor_of_parent hp))
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero => exact (Option.some.inj hn) ▸ F.ancestor_refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hn
      change (sp.reorgForest π).step^[m] (sp.reorgParent π b) = some a at hn
      rw [(hwalk b hb).1] at hn
      cases hp : F.parent b with
      | none => rw [hp, (sp.reorgForest π).step_iterate_none] at hn; cases hn
      | some p =>
        rw [hp] at hn
        exact F.ancestor_trans (ih ((hwalk b hb).2 p hp) hn) (F.ancestor_of_parent hp)
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero => exact (Option.some.inj hn) ▸ (sp.reorgForest π).ancestor_refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hn
      change F.step^[m] (F.parent b) = some a at hn
      cases hp : F.parent b with
      | none => rw [hp, F.step_iterate_none] at hn; cases hn
      | some p =>
        rw [hp] at hn
        have hpar' : (sp.reorgForest π).parent b = some p := by
          change sp.reorgParent π b = some p; rw [(hwalk b hb).1, hp]
        exact (sp.reorgForest π).ancestor_trans (ih ((hwalk b hb).2 p hp) hn)
          ((sp.reorgForest π).ancestor_of_parent hpar')

/-- Helper: inside `F.subtree sp.vbot`, `reorgParent` equals `F.parent` everywhere except `sp.vbot`. -/
private lemma reorgForest_ancestor_below_vbot_iff (π : Equiv.Perm (Fin sp.m)) {a b : ↥VG}
    (ha : F.Ancestor sp.vbot a) (hb : F.Ancestor sp.vbot b) :
    (sp.reorgForest π).Ancestor a b ↔ F.Ancestor a b := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero => exact (Option.some.inj hn) ▸ F.ancestor_refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hn
      change (sp.reorgForest π).step^[m] (sp.reorgParent π b) = some a at hn
      by_cases hbot : b = sp.vbot
      · subst hbot
        -- `a` is an ancestor of `sp.vbot` in `F'` AND `F.Ancestor sp.vbot a`, so `newDepth a ≥ depth vbot`!
        have hnd : sp.newDepth π a < sp.newDepth π sp.vbot := by
          cases hp : sp.reorgParent π sp.vbot with
          | none => rw [hp, (sp.reorgForest π).step_iterate_none] at hn; cases hn
          | some p =>
            rw [hp] at hn
            have hle : ∀ {x y : ↥VG} {k : ℕ}, (sp.reorgForest π).step^[k] (some y) = some x →
                sp.newDepth π x ≤ sp.newDepth π y := by
              intro x y k hk
              induction k generalizing y with
              | zero => exact (Option.some.inj hk) ▸ le_rfl
              | succ r ihr =>
                rw [Function.iterate_succ_apply] at hk
                change (sp.reorgForest π).step^[r] (sp.reorgParent π y) = some x at hk
                cases hpy : sp.reorgParent π y with
                | none => rw [hpy, (sp.reorgForest π).step_iterate_none] at hk; cases hk
                | some q =>
                  rw [hpy] at hk
                  have := ihr hk
                  have := sp.newDepth_lt_of_reorgParent π hpy
                  omega
            have := hle hn; have := sp.newDepth_lt_of_reorgParent π hp; omega
        have hanot : a ∉ sp.body := fun h => (Finset.mem_sdiff.mp h).2 ((F.mem_subtree_iff).mpr ha)
        have hbotnot : sp.vbot ∉ sp.body := sp.vbot_not_mem_body
        rw [sp.newDepth_of_not_body π hanot, sp.newDepth_of_not_body π hbotnot] at hnd
        have := F.depth_le_of_ancestor ha
        omega
      · have hnotv : ∀ i : Fin sp.m, b ≠ sp.v i := fun i hEq => by
          have h1 := F.depth_le_of_ancestor hb
          have h2 := sp.depth_v i
          have h3 := sp.depth_vbot
          rw [hEq] at h1; omega
        rw [sp.reorgParent_other π hbot hnotv] at hn
        cases hp : F.parent b with
        | none => rw [hp, (sp.reorgForest π).step_iterate_none] at hn; cases hn
        | some p =>
          rw [hp] at hn
          have hbotp : F.Ancestor sp.vbot p := F.ancestor_parent_of_ne hb (Ne.symm hbot) hp
          exact F.ancestor_trans (ih hbotp hn) (F.ancestor_of_parent hp)
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero => exact (Option.some.inj hn) ▸ (sp.reorgForest π).ancestor_refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hn
      change F.step^[m] (F.parent b) = some a at hn
      by_cases hbot : b = sp.vbot
      · subst hbot
        have h1 : F.Ancestor a sp.vbot := ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hn⟩
        rw [F.ancestor_antisymm h1 ha]
        exact (sp.reorgForest π).ancestor_refl _
      · have hnotv : ∀ i : Fin sp.m, b ≠ sp.v i := fun i hEq => by
          have h1 := F.depth_le_of_ancestor hb
          have h2 := sp.depth_v i
          have h3 := sp.depth_vbot
          rw [hEq] at h1; omega
        cases hp : F.parent b with
        | none => rw [hp, F.step_iterate_none] at hn; cases hn
        | some p =>
          rw [hp] at hn
          have hbotp : F.Ancestor sp.vbot p := F.ancestor_parent_of_ne hb (Ne.symm hbot) hp
          have hpar' : (sp.reorgForest π).parent b = some p := by
            change sp.reorgParent π b = some p
            rw [sp.reorgParent_other π hbot hnotv, hp]
          exact (sp.reorgForest π).ancestor_trans (ih hbotp hn)
            ((sp.reorgForest π).ancestor_of_parent hpar')

/-- Every vertex in `sp.body` has `sp.v (π 0)` as an ancestor in `reorgForest sp π`. -/
lemma reorgForest_v0_ancestor_of_body (π : Equiv.Perm (Fin sp.m)) {x : ↥VG} (hx : x ∈ sp.body) :
    (sp.reorgForest π).Ancestor (sp.v (π ⟨0, sp.hm⟩)) x := by
  obtain ⟨i, hxi⟩ := sp.mem_body_iff.mp hx
  have h1 : (sp.reorgForest π).Ancestor (sp.v (π ⟨0, sp.hm⟩)) (sp.v i) := by
    have := (sp.reorgForest_ancestor_v_iff π ⟨0, sp.hm⟩ (π.symm i)).mpr (Nat.zero_le _)
    rwa [Equiv.apply_symm_apply] at this
  have h2 : (sp.reorgForest π).Ancestor (sp.v i) x :=
    (sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice i) hxi).mpr
      ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hxi).1)
  exact (sp.reorgForest π).ancestor_trans h1 h2

/-- Fundamental ancestor equivalence: whenever at least one of `a, b` lies outside `sp.body`,
`reorgForest` preserves the ancestor relation identically. -/
theorem reorgForest_ancestor_of_not_both_body (π : Equiv.Perm (Fin sp.m)) {a b : ↥VG}
    (h : a ∉ sp.body ∨ b ∉ sp.body) :
    (sp.reorgForest π).Ancestor a b ↔ F.Ancestor a b := by
  -- Helper: any `x ∈ F.subtree (sp.v 0)` is a descendant of `sp.v (π 0)` in `F'`.
  have hv0_anc_sub : ∀ x ∈ F.subtree (sp.v ⟨0, sp.hm⟩),
      (sp.reorgForest π).Ancestor (sp.v (π ⟨0, sp.hm⟩)) x := by
    intro x hx
    by_cases hxb : x ∈ sp.body
    · exact sp.reorgForest_v0_ancestor_of_body π hxb
    · have hxbot : F.Ancestor sp.vbot x := by
        by_contra hnot
        exact hxb (Finset.mem_sdiff.mpr ⟨hx, fun h' => hnot ((F.mem_subtree_iff).mp h')⟩)
      exact (sp.reorgForest π).ancestor_trans
        (sp.reorgForest_ancestor_v_vbot π (π ⟨0, sp.hm⟩))
        ((sp.reorgForest_ancestor_below_vbot_iff π (F.ancestor_refl _) hxbot).mpr hxbot)
  -- Helper: strict ancestors of `sp.v 0` in `F` = strict ancestors of `sp.v (π 0)` in `F'`.
  have hstrict_v0 : ∀ a : ↥VG,
      (a ∉ F.subtree (sp.v ⟨0, sp.hm⟩) ∧ (sp.reorgForest π).Ancestor a (sp.v (π ⟨0, sp.hm⟩))) ↔
      (a ∉ F.subtree (sp.v ⟨0, sp.hm⟩) ∧ F.Ancestor a (sp.v ⟨0, sp.hm⟩)) := by
    intro a
    refine and_congr_right fun hanot => ?_
    have hne1 : a ≠ sp.v (π ⟨0, sp.hm⟩) := fun hEq =>
      hanot (hEq ▸ (F.mem_subtree_iff).mpr (sp.ancestor_v_of_le (Nat.zero_le _)))
    have hne2 : a ≠ sp.v ⟨0, sp.hm⟩ := fun hEq => hanot (hEq ▸ F.self_mem_subtree _)
    cases hp : F.parent (sp.v ⟨0, sp.hm⟩) with
    | none =>
      have hp' : (sp.reorgForest π).parent (sp.v (π ⟨0, sp.hm⟩)) = none := by
        change sp.reorgParent π _ = none; rw [sp.reorgParent_v_zero, hp]
      constructor
      · intro h'
        have hEq : a = sp.v (π ⟨0, sp.hm⟩) := by
          rcases ((sp.reorgForest π).ancestor_iff_eq_or_parent).mp h' with rfl | ⟨p, hp'', _⟩
          · rfl
          · rw [hp'] at hp''; cases hp''
        exact absurd hEq hne1
      · intro hF
        have hEq : a = sp.v ⟨0, sp.hm⟩ := by
          rcases (F.ancestor_iff_eq_or_parent).mp hF with rfl | ⟨p, hp'', _⟩
          · rfl
          · rw [hp] at hp''; cases hp''
        exact absurd hEq hne2
    | some p =>
      have hp' : (sp.reorgForest π).parent (sp.v (π ⟨0, sp.hm⟩)) = some p := by
        change sp.reorgParent π _ = some p; rw [sp.reorgParent_v_zero, hp]
      have hpnot : p ∉ F.subtree (sp.v ⟨0, sp.hm⟩) := by
        intro hp_in
        have h1 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp hp_in)
        have h2 := F.depth_eq_succ_of_parent hp
        omega
      constructor
      · intro h'
        have hap' := (sp.reorgForest π).ancestor_parent_of_ne h' hne1 hp'
        exact F.ancestor_trans ((sp.reorgForest_ancestor_above_iff π hpnot).mp hap')
          (F.ancestor_of_parent hp)
      · intro hF
        have hap := F.ancestor_parent_of_ne hF hne2 hp
        exact (sp.reorgForest π).ancestor_trans
          ((sp.reorgForest_ancestor_above_iff π hpnot).mpr hap)
          ((sp.reorgForest π).ancestor_of_parent hp')
  -- Helper: any node NOT in `F.subtree (sp.v 0)` cannot be a descendant of `sp.v (π 0)` in `F'`.
  have hsub_v0_eq : (sp.reorgForest π).subtree (sp.v (π ⟨0, sp.hm⟩)) = F.subtree (sp.v ⟨0, sp.hm⟩) := by
    ext x
    simp only [RootedForest.mem_subtree_iff]
    constructor
    · intro hx
      by_contra hxnot
      have hx_ab := (sp.reorgForest_ancestor_above_iff π ((F.mem_subtree_iff).not.mpr hxnot)).mp hx
      exact hxnot (F.ancestor_trans (sp.ancestor_v_of_le (Nat.zero_le _)) hx_ab)
    · exact fun hx => hv0_anc_sub x ((F.mem_subtree_iff).mpr hx)
  -- Helper: `F'.subtree sp.vbot = F.subtree sp.vbot`.
  have hsub_vbot_eq : (sp.reorgForest π).subtree sp.vbot = F.subtree sp.vbot := by
    ext x
    simp only [RootedForest.mem_subtree_iff]
    constructor
    · intro hx
      by_contra hnot
      -- If `x` is a descendant of `sp.vbot` in `F'`, then `newDepth x ≥ depth vbot` and `x` is in
      -- `F'.subtree (sp.v (π 0)) = F.subtree (sp.v 0)`, so `x ∈ sp.body`!
      have hx0 : x ∈ F.subtree (sp.v ⟨0, sp.hm⟩) := by
        rw [← hsub_v0_eq]
        exact ((sp.reorgForest π).mem_subtree_iff).mpr
          ((sp.reorgForest π).ancestor_trans (sp.reorgForest_ancestor_v_vbot π _) hx)
      have hxbody : x ∈ sp.body := Finset.mem_sdiff.mpr ⟨hx0, fun h' => hnot ((F.mem_subtree_iff).mp h')⟩
      -- Walk up in `F'` from `x ∈ sp.slice i` to `sp.v i`: `sp.vbot` can't be on that path!
      obtain ⟨i, hxi⟩ := sp.mem_body_iff.mp hxbody
      have hvi_x : (sp.reorgForest π).Ancestor (sp.v i) x :=
        (sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice i) hxi).mpr
          ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hxi).1)
      rcases (sp.reorgForest π).ancestor_total hvi_x hx with h1 | h2
      · -- `F'.Ancestor (sp.v i) sp.vbot` and `F'.Ancestor sp.vbot x` and `F'.Ancestor (sp.v i) x`!
        have hnot_eq : sp.vbot ≠ sp.v i := (sp.v_ne_vbot i).symm
        -- Induct on `x ∈ sp.slice i` (via `F.depth x`) to show no ancestor of `x` below `sp.v i` is `sp.vbot`!
        have hno_bot : ∀ y ∈ sp.slice i, ¬ (sp.reorgForest π).Ancestor sp.vbot y := by
          intro y hy
          induction hdy : F.depth y using Nat.strong_induction_on generalizing y with
          | ind d ih =>
            intro hboty
            by_cases hyv : y = sp.v i
            · subst hyv
              exact hnot_eq ((sp.reorgForest π).ancestor_antisymm hboty (sp.reorgForest_ancestor_v_vbot π i))
            · have hy_ne_bot : y ≠ sp.vbot := fun hEq =>
                (Finset.mem_sdiff.mp (sp.mem_body_iff.mpr ⟨i, hy⟩)).2 (hEq ▸ F.self_mem_subtree _)
              have hy_notv : ∀ j : Fin sp.m, y ≠ sp.v j := fun j hEq => by
                by_cases hij : j = i
                · exact hyv (hij ▸ hEq)
                · exact sp.v_not_mem_slice_other hij (hEq ▸ hy)
              cases hpy : F.parent y with
              | none =>
                have h1' := (F.depth_eq_zero_iff).mpr hpy
                have h2' := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hy).1)
                exact hyv (F.eq_of_ancestor_of_depth_eq ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hy).1) (by omega)).symm
              | some p =>
                have hpy' : (sp.reorgForest π).parent y = some p := by
                  change sp.reorgParent π y = some p
                  rw [sp.reorgParent_other π hy_ne_bot hy_notv, hpy]
                have hbotp : (sp.reorgForest π).Ancestor sp.vbot p :=
                  (sp.reorgForest π).ancestor_parent_of_ne hboty (Ne.symm hy_ne_bot) hpy'
                have hpi : p ∈ sp.slice i := sp.parent_mem_slice_of_ne hy hyv hpy
                have hdp : F.depth p < d := by have := F.depth_eq_succ_of_parent hpy; omega
                exact ih (F.depth p) hdp p hpi rfl hbotp
        exact hno_bot x hxi hx
      · exact (sp.v_ne_vbot i).symm
          ((sp.reorgForest π).ancestor_antisymm h2 (sp.reorgForest_ancestor_v_vbot π i))
    · intro hx
      exact (sp.reorgForest_ancestor_below_vbot_iff π (F.ancestor_refl _) hx).mpr hx
  -- Now split on `b ∉ F.subtree (sp.v 0)` vs `b ∈ F.subtree (sp.v 0)`!
  by_cases hb0 : b ∉ F.subtree (sp.v ⟨0, sp.hm⟩)
  · exact sp.reorgForest_ancestor_above_iff π hb0
  · push Not at hb0
    by_cases ha0 : a ∉ F.subtree (sp.v ⟨0, sp.hm⟩)
    · -- `a` is outside `F.subtree (sp.v 0)`, `b` is inside `F.subtree (sp.v 0)`.
      constructor
      · intro hab'
        -- Both `a` and `sp.v (π 0)` are ancestors of `b` in `F'`, and `a ∉ F'.subtree (sp.v (π 0))`.
        have hv0b : (sp.reorgForest π).Ancestor (sp.v (π ⟨0, sp.hm⟩)) b := hv0_anc_sub b hb0
        have hav0' : (sp.reorgForest π).Ancestor a (sp.v (π ⟨0, sp.hm⟩)) := by
          rcases (sp.reorgForest π).ancestor_total hab' hv0b with h1 | h2
          · exact h1
          · exfalso; exact ha0 (hsub_v0_eq ▸ ((sp.reorgForest π).mem_subtree_iff).mpr h2)
        have hav0 : F.Ancestor a (sp.v ⟨0, sp.hm⟩) := ((hstrict_v0 a).mp ⟨ha0, hav0'⟩).2
        exact F.ancestor_trans hav0 ((F.mem_subtree_iff).mp hb0)
      · intro hab
        have hav0 : F.Ancestor a (sp.v ⟨0, sp.hm⟩) := by
          rcases F.ancestor_total hab ((F.mem_subtree_iff).mp hb0) with h1 | h2
          · exact h1
          · exfalso; exact ha0 ((F.mem_subtree_iff).mpr h2)
        have hav0' : (sp.reorgForest π).Ancestor a (sp.v (π ⟨0, sp.hm⟩)) :=
          ((hstrict_v0 a).mpr ⟨ha0, hav0⟩).2
        exact (sp.reorgForest π).ancestor_trans hav0' (hv0_anc_sub b hb0)
    · push Not at ha0
      -- Both `a` and `b` lie in `F.subtree (sp.v 0)`, and at least one is NOT in `sp.body`, hence in `F.subtree sp.vbot`!
      rcases h with hanotb | hbnotb
      · have habot : F.Ancestor sp.vbot a := by
          by_contra hnot; exact hanotb (Finset.mem_sdiff.mpr ⟨ha0, fun h' => hnot ((F.mem_subtree_iff).mp h')⟩)
        constructor
        · intro hab'
          have hbbot' : (sp.reorgForest π).Ancestor sp.vbot b :=
            (sp.reorgForest π).ancestor_trans
              ((sp.reorgForest_ancestor_below_vbot_iff π (F.ancestor_refl _) habot).mpr habot) hab'
          have hbbot : F.Ancestor sp.vbot b := by
            have := ((sp.reorgForest π).mem_subtree_iff).mpr hbbot'
            rw [hsub_vbot_eq] at this
            exact (F.mem_subtree_iff).mp this
          exact (sp.reorgForest_ancestor_below_vbot_iff π habot hbbot).mp hab'
        · intro hab
          have hbbot : F.Ancestor sp.vbot b := F.ancestor_trans habot hab
          exact (sp.reorgForest_ancestor_below_vbot_iff π habot hbbot).mpr hab
      · have hbbot : F.Ancestor sp.vbot b := by
          by_contra hnot; exact hbnotb (Finset.mem_sdiff.mpr ⟨hb0, fun h' => hnot ((F.mem_subtree_iff).mp h')⟩)
        by_cases habody : a ∈ sp.body
        · -- `a ∈ sp.slice i`, `b ∈ F.subtree sp.vbot`: `Ancestor a b ↔ a = sp.v i` (in BOTH `F` and `F'`!)
          obtain ⟨i, hai⟩ := sp.mem_body_iff.mp habody
          have hbot_in_sub' : (sp.reorgForest π).Ancestor sp.vbot b :=
            (sp.reorgForest_ancestor_below_vbot_iff π (F.ancestor_refl _) hbbot).mpr hbbot
          constructor
          · intro hab'
            -- In `F'`, `a` and `sp.v i` are both ancestors of `b` (since `sp.v i` anc `sp.vbot` anc `b`).
            have hvi_b' : (sp.reorgForest π).Ancestor (sp.v i) b :=
              (sp.reorgForest π).ancestor_trans (sp.reorgForest_ancestor_v_vbot π i) hbot_in_sub'
            -- Also `sp.v i` is an ancestor of `a` in `F'`, so `a` is on the path from `sp.v i` to `sp.vbot`!
            have ha_bot' : (sp.reorgForest π).Ancestor a sp.vbot := by
              rcases (sp.reorgForest π).ancestor_total hab' hbot_in_sub' with h1 | h2
              · exact h1
              · exfalso
                have h2F : a ∈ F.subtree sp.vbot := by
                  rw [← hsub_vbot_eq]; exact ((sp.reorgForest π).mem_subtree_iff).mpr h2
                exact (Finset.mem_sdiff.mp habody).2 h2F
            -- If `a ≠ sp.v i`, then `F'.subtree a = F.subtree a ⊆ sp.slice i` (doesn't contain `sp.vbot`!).
            have ha_eq : a = sp.v i := by
              by_contra hne
              -- Show `F'.Ancestor a sp.vbot` is impossible for `a ∈ sp.slice i \ {sp.v i}`:
              -- walk down from `sp.v i`? No, walk up from `sp.vbot`: its first step is `sp.v (π (m-1))`
              -- and all ancestors of `sp.vbot` in `F'` are either on the spine or above `sp.v 0`!
              have hanc_vbot : ∀ x : ↥VG, (sp.reorgForest π).Ancestor x sp.vbot →
                  x ∉ sp.body ∨ ∃ j : Fin sp.m, x = sp.v j := by
                intro x hx
                rcases hx with ⟨n, hn⟩
                cases n with
                | zero =>
                  left
                  have hEq : sp.vbot = x := Option.some.inj hn
                  exact hEq ▸ sp.vbot_not_mem_body
                | succ r =>
                  rw [Function.iterate_succ_apply] at hn
                  change (sp.reorgForest π).step^[r] (sp.reorgParent π sp.vbot) = some x at hn
                  rw [sp.reorgParent_vbot] at hn
                  -- Induct on `k` for `(reorgForest π).Ancestor x (sp.v (π k))`!
                  have hspine_anc : ∀ (k : Fin sp.m), (sp.reorgForest π).Ancestor x (sp.v (π k)) →
                      x ∉ sp.body ∨ ∃ j : Fin sp.m, x = sp.v j := by
                    intro k
                    rcases k with ⟨kn, hkn⟩
                    induction kn with
                    | zero =>
                      intro hx0
                      by_cases hxeq : x = sp.v (π ⟨0, hkn⟩)
                      · exact Or.inr ⟨π ⟨0, hkn⟩, hxeq⟩
                      · left
                        cases hp : F.parent (sp.v ⟨0, sp.hm⟩) with
                        | none =>
                          exfalso
                          have hp' : (sp.reorgForest π).parent (sp.v (π ⟨0, sp.hm⟩)) = none := by
                            change sp.reorgParent π _ = none; rw [sp.reorgParent_v_zero, hp]
                          rcases ((sp.reorgForest π).ancestor_iff_eq_or_parent).mp hx0 with rfl | ⟨_, hp'', _⟩
                          · exact hxeq rfl
                          · rw [hp'] at hp''; cases hp''
                        | some p =>
                          have hp' : (sp.reorgForest π).parent (sp.v (π ⟨0, sp.hm⟩)) = some p := by
                            change sp.reorgParent π _ = some p; rw [sp.reorgParent_v_zero, hp]
                          have hpnot : p ∉ F.subtree (sp.v ⟨0, sp.hm⟩) := by
                            intro hp_in
                            have := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp hp_in)
                            have := F.depth_eq_succ_of_parent hp; omega
                          have hxp := (sp.reorgForest_ancestor_above_iff π hpnot).mp
                            ((sp.reorgForest π).ancestor_parent_of_ne hx0 hxeq hp')
                          intro hxbody
                          have h1 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hxbody).1)
                          have h2 := F.depth_le_of_ancestor hxp
                          have h3 := F.depth_eq_succ_of_parent hp
                          omega
                    | succ kn' ihk =>
                      intro hxk
                      by_cases hxeq : x = sp.v (π ⟨kn' + 1, hkn⟩)
                      · exact Or.inr ⟨π ⟨kn' + 1, hkn⟩, hxeq⟩
                      · have hp' : (sp.reorgForest π).parent (sp.v (π ⟨kn' + 1, hkn⟩)) =
                            some (sp.v (π ⟨kn', by omega⟩)) :=
                          sp.reorgParent_v_succ π ⟨kn', by omega⟩ hkn
                        exact ihk (by omega) ((sp.reorgForest π).ancestor_parent_of_ne hxk hxeq hp')
                  exact hspine_anc sp.lastIdx ⟨r, hn⟩
              rcases hanc_vbot a ha_bot' with hnot | ⟨j, hj⟩
              · exact hnot habody
              · by_cases hij : j = i
                · exact hne (hij ▸ hj)
                · exact sp.v_not_mem_slice_other hij (hj ▸ hai)
            rw [ha_eq]
            exact F.ancestor_trans (sp.ancestor_v_vbot i) hbbot
          · intro hab
            -- `F.Ancestor a b` with `a ∈ sp.slice i`, `b ∈ F.subtree sp.vbot` ⇒ `a = sp.v i`!
            have ha_bot : F.Ancestor a sp.vbot := by
              rcases F.ancestor_total hab hbbot with h1 | h2
              · exact h1
              · exfalso; exact (Finset.mem_sdiff.mp habody).2 ((F.mem_subtree_iff).mpr h2)
            have ha_eq : a = sp.v i := by
              rcases sp.mem_slice_iff.mp hai with rfl | ⟨c, hc, hcn, hca⟩
              · rfl
              · exfalso
                have hcb : F.Ancestor c sp.vbot := F.ancestor_trans hca ha_bot
                have hnext_bot : F.Ancestor (sp.nextVert i) sp.vbot := by
                  unfold nextVert; split_ifs with hi
                  · exact sp.ancestor_v_vbot ⟨i.1 + 1, hi⟩
                  · exact F.ancestor_refl sp.vbot
                have hpc : F.parent c = F.parent (sp.nextVert i) :=
                  ((F.mem_children_iff).mp hc).trans (sp.parent_nextVert i).symm
                exact Finset.disjoint_left.mp (F.disjoint_subtree_of_parent_eq_ne hpc hcn)
                  ((F.mem_subtree_iff).mpr hcb) ((F.mem_subtree_iff).mpr hnext_bot)
            rw [ha_eq]
            exact (sp.reorgForest π).ancestor_trans (sp.reorgForest_ancestor_v_vbot π i) hbot_in_sub'
        · have habot : F.Ancestor sp.vbot a := by
            by_contra hnot; exact habody (Finset.mem_sdiff.mpr ⟨ha0, fun h' => hnot ((F.mem_subtree_iff).mp h')⟩)
          exact sp.reorgForest_ancestor_below_vbot_iff π habot hbbot

/-- Exact ancestor characterization when BOTH `a, b ∈ sp.body` (`a ∈ sp.slice i`, `b ∈ sp.slice j`, `i ≠ j`). -/
theorem reorgForest_ancestor_body_diff_slice (π : Equiv.Perm (Fin sp.m))
    {i j : Fin sp.m} (hij : i ≠ j) {a b : ↥VG} (ha : a ∈ sp.slice i) (hb : b ∈ sp.slice j) :
    (sp.reorgForest π).Ancestor a b ↔ a = sp.v i ∧ π.symm i < π.symm j := by
  have hvb : (sp.reorgForest π).Ancestor (sp.v j) b :=
    (sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice j) hb).mpr
      ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hb).1)
  constructor
  · intro hab'
    -- Walk up from `b` to `sp.v j`: `a ∉ sp.slice j`, so `a` must be an ancestor of `sp.v j`!
    have havj' : (sp.reorgForest π).Ancestor a (sp.v j) := by
      rcases (sp.reorgForest π).ancestor_total hab' hvb with h1 | h2
      · exact h1
      · exfalso
        -- `a` is between `sp.v j` and `b` in `F'`, so walk up from `b ∈ sp.slice j` to `a` stays in `sp.slice j`!
        have hstay : ∀ y ∈ sp.slice j, (sp.reorgForest π).Ancestor (sp.v j) a →
            (sp.reorgForest π).Ancestor a y → a ∈ sp.slice j := by
          intro y hy hja' hay'
          induction hdy : F.depth y using Nat.strong_induction_on generalizing y with
          | ind d ih =>
            by_cases hay_eq : a = y
            · exact hay_eq ▸ hy
            · by_cases hyv : y = sp.v j
              · subst hyv
                exact absurd ((sp.reorgForest π).ancestor_antisymm hja' hay') (Ne.symm hay_eq)
              · have hy_notbot : y ≠ sp.vbot := fun hEq =>
                  (Finset.mem_sdiff.mp (sp.mem_body_iff.mpr ⟨j, hy⟩)).2 (hEq ▸ F.self_mem_subtree _)
                have hy_notv : ∀ r : Fin sp.m, y ≠ sp.v r := fun r hEq => by
                  by_cases hrj : r = j
                  · exact hyv (hrj ▸ hEq)
                  · exact sp.v_not_mem_slice_other hrj (hEq ▸ hy)
                cases hpy : F.parent y with
                | none =>
                  have h1 := (F.depth_eq_zero_iff).mpr hpy
                  have h2 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hy).1)
                  exact absurd (F.eq_of_ancestor_of_depth_eq ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hy).1) (by omega)).symm hyv
                | some p =>
                  have hpy' : (sp.reorgForest π).parent y = some p := by
                    change sp.reorgParent π y = some p
                    rw [sp.reorgParent_other π hy_notbot hy_notv, hpy]
                  have hap' := (sp.reorgForest π).ancestor_parent_of_ne hay' hay_eq hpy'
                  have hdp : F.depth p < d := by have := F.depth_eq_succ_of_parent hpy; omega
                  exact ih (F.depth p) hdp p (sp.parent_mem_slice_of_ne hy hyv hpy) hap' rfl
        exact Finset.disjoint_left.mp (sp.slice_disjoint hij) ha (hstay b hb h2 hab')
    -- Now `a` is an ancestor of `sp.v j` in `F'`, and `a ∈ sp.slice i`, so `a = sp.v i` and `π.symm i < π.symm j`!
    have hanc_spine : ∀ (k : Fin sp.m), (sp.reorgForest π).Ancestor a (sp.v (π k)) →
        a = sp.v i ∧ π.symm i ≤ k := by
      intro k
      rcases k with ⟨kn, hkn⟩
      induction kn with
      | zero =>
        intro ha0
        by_cases haeq : a = sp.v (π ⟨0, hkn⟩)
        · have hi_eq : π ⟨0, hkn⟩ = i := by
            by_contra hne
            exact sp.v_not_mem_slice_other hne (haeq ▸ ha)
          refine ⟨hi_eq ▸ haeq, by rw [← hi_eq, Equiv.symm_apply_apply]⟩
        · exfalso
          -- `a` is a strict ancestor of `sp.v (π 0)` in `F'`, so `a ∉ sp.body`!
          have hanot : a ∉ F.subtree (sp.v ⟨0, sp.hm⟩) := by
            cases hp : F.parent (sp.v ⟨0, sp.hm⟩) with
            | none =>
              have hp' : (sp.reorgForest π).parent (sp.v (π ⟨0, sp.hm⟩)) = none := by
                change sp.reorgParent π _ = none; rw [sp.reorgParent_v_zero, hp]
              rcases ((sp.reorgForest π).ancestor_iff_eq_or_parent).mp ha0 with rfl | ⟨_, hp'', _⟩
              · exact absurd rfl haeq
              · rw [hp'] at hp''; cases hp''
            | some p =>
              have hp' : (sp.reorgForest π).parent (sp.v (π ⟨0, sp.hm⟩)) = some p := by
                change sp.reorgParent π _ = some p; rw [sp.reorgParent_v_zero, hp]
              have hpnot : p ∉ F.subtree (sp.v ⟨0, sp.hm⟩) := by
                intro hp_in
                have := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp hp_in)
                have := F.depth_eq_succ_of_parent hp; omega
              have hap := (sp.reorgForest_ancestor_above_iff π hpnot).mp
                ((sp.reorgForest π).ancestor_parent_of_ne ha0 haeq hp')
              intro ha_in
              have h1 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp ha_in)
              have h2 := F.depth_le_of_ancestor hap
              have h3 := F.depth_eq_succ_of_parent hp
              omega
          exact hanot (Finset.mem_sdiff.mp (sp.mem_body_iff.mpr ⟨i, ha⟩)).1
      | succ kn' ihk =>
        intro hak
        by_cases haeq : a = sp.v (π ⟨kn' + 1, hkn⟩)
        · have hi_eq : π ⟨kn' + 1, hkn⟩ = i := by
            by_contra hne
            exact sp.v_not_mem_slice_other hne (haeq ▸ ha)
          refine ⟨hi_eq ▸ haeq, by rw [← hi_eq, Equiv.symm_apply_apply]⟩
        · have hp' : (sp.reorgForest π).parent (sp.v (π ⟨kn' + 1, hkn⟩)) =
              some (sp.v (π ⟨kn', by omega⟩)) :=
            sp.reorgParent_v_succ π ⟨kn', by omega⟩ hkn
          have ⟨h1, h2⟩ := ihk (by omega) ((sp.reorgForest π).ancestor_parent_of_ne hak haeq hp')
          exact ⟨h1, le_trans h2 (by change kn' ≤ kn' + 1; omega)⟩
    have hj_eq : sp.v (π (π.symm j)) = sp.v j := by rw [Equiv.apply_symm_apply]
    obtain ⟨haeq, hle⟩ := hanc_spine (π.symm j) (hj_eq.symm ▸ havj')
    have hne_symm : π.symm i ≠ π.symm j := fun h => hij (π.symm.injective h)
    exact ⟨haeq, lt_of_le_of_ne hle hne_symm⟩
  · rintro ⟨rfl, hlt⟩
    have h1 : (sp.reorgForest π).Ancestor (sp.v (π (π.symm i))) (sp.v (π (π.symm j))) :=
      (sp.reorgForest_ancestor_v_iff π _ _).mpr (le_of_lt hlt)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    exact (sp.reorgForest π).ancestor_trans h1 hvb

/-- Same characterization in the original forest `F` when `a ∈ sp.slice i`, `b ∈ sp.slice j`, `i ≠ j`. -/
lemma ancestor_body_diff_slice {i j : Fin sp.m} (hij : i ≠ j) {a b : ↥VG}
    (ha : a ∈ sp.slice i) (hb : b ∈ sp.slice j) :
    F.Ancestor a b ↔ a = sp.v i ∧ i < j := by
  have h := sp.reorgForest_ancestor_body_diff_slice (Equiv.refl (Fin sp.m)) hij ha hb
  constructor
  · intro hab
    have hvi_a : F.Ancestor (sp.v i) a := (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp ha).1
    have hvj_b : F.Ancestor (sp.v j) b := (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hb).1
    have ha_eq : a = sp.v i := by
      rcases sp.mem_slice_iff.mp ha with rfl | ⟨c, hc, hcn, hca⟩
      · rfl
      · exfalso
        have hcb : F.Ancestor c b := F.ancestor_trans hca hab
        have hcb_in : b ∈ sp.slice i := sp.mem_slice_iff.mpr (Or.inr ⟨c, hc, hcn, hcb⟩)
        exact Finset.disjoint_left.mp (sp.slice_disjoint hij) hcb_in hb
    subst ha_eq
    refine ⟨rfl, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt
    · exfalso
      have hnext : F.Ancestor (sp.nextVert j) (sp.v i) := by
        unfold nextVert
        have hj : j.1 + 1 < sp.m := by omega
        simp only [hj, ↓reduceDIte]
        exact sp.ancestor_v_of_le (show (⟨j.1 + 1, hj⟩ : Fin sp.m) ≤ i by change j.1 + 1 ≤ i.1; omega)
      exact (Finset.mem_sdiff.mp hb).2 ((F.mem_subtree_iff).mpr (F.ancestor_trans hnext hab))
  · rintro ⟨rfl, hlt⟩
    exact F.ancestor_trans (sp.ancestor_v_of_le (le_of_lt hlt))
      ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hb).1)

/-- `F'.subtree x = F.subtree x` whenever `x ∉ sp.body`, AND whenever `x ∈ sp.slice i \ {sp.v i}`. -/
lemma reorgForest_subtree_eq_of_not_spine (π : Equiv.Perm (Fin sp.m)) {x : ↥VG}
    (hnotv : ∀ i : Fin sp.m, x ≠ sp.v i) :
    (sp.reorgForest π).subtree x = F.subtree x := by
  ext y
  simp only [RootedForest.mem_subtree_iff]
  by_cases hxbody : x ∈ sp.body
  · obtain ⟨i, hxi⟩ := sp.mem_body_iff.mp hxbody
    by_cases hybody : y ∈ sp.body
    · obtain ⟨j, hyj⟩ := sp.mem_body_iff.mp hybody
      by_cases hij : i = j
      · subst hij
        exact sp.reorgForest_ancestor_within_slice π hxi hyj
      · rw [sp.reorgForest_ancestor_body_diff_slice π hij hxi hyj,
          sp.ancestor_body_diff_slice hij hxi hyj]
        simp [hnotv i]
    · exact sp.reorgForest_ancestor_of_not_both_body π (Or.inr hybody)
  · exact sp.reorgForest_ancestor_of_not_both_body π (Or.inl hxbody)

/-- `inducedBag` and `inducedAdhesion` are unchanged for every `x ∉ sp.body`. -/
lemma reorgForest_inducedBag_eq_of_not_body (π : Equiv.Perm (Fin sp.m)) {x : ↥VG}
    (hx : x ∉ sp.body) :
    inducedBag G VG (sp.reorgForest π) x = inducedBag G VG F x := by
  ext a
  simp only [mem_inducedBag_iff]
  refine or_congr_right (exists_congr fun ha => ?_)
  rw [sp.reorgForest_ancestor_of_not_both_body π (Or.inr hx)]
  refine and_congr_right fun _ => exists_congr fun d => ?_
  rw [sp.reorgForest_ancestor_of_not_both_body π (Or.inl hx)]

lemma reorgForest_inducedAdhesion_eq_of_not_body (π : Equiv.Perm (Fin sp.m)) {x : ↥VG}
    (hx : x ∉ sp.body) :
    inducedAdhesion G VG (sp.reorgForest π) x = inducedAdhesion G VG F x := by
  simp [inducedAdhesion, sp.reorgForest_inducedBag_eq_of_not_body π hx]

/-! ## Claims 7.22, 7.23, 7.24, 7.25 and `(LD2)`/`(LD3)` for `reorgForest sp π` -/

/-- **Claim 7.22** (`[BP22, §7.5]`, `cl:reorganize-correct`):
if `π` preserves the order within each color, then `reorgForest sp π` is an elimination forest. -/
theorem claim_7_22 (hF : IsEliminationForest G VG F) (π : Equiv.Perm (Fin sp.m))
    (hmono : ∀ i j : Fin sp.m, sep.color (sp.v (π i)) = sep.color (sp.v (π j)) → i < j → π i < π j) :
    IsEliminationForest G VG (sp.reorgForest π) := by
  have hmono_symm : ∀ i j : Fin sp.m, sep.color (sp.v i) = sep.color (sp.v j) → i < j →
      π.symm i < π.symm j := by
    intro i j hcol hij
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | heq
    · have hlt' := hmono (π.symm j) (π.symm i) (by simp [hcol.symm]) hlt
      simp only [Equiv.apply_symm_apply] at hlt'
      exact not_lt.mpr (le_of_lt hij) hlt'
    · exact ne_of_lt hij (π.symm.injective heq.symm)
  intro u v hadj
  by_cases hboth : u ∈ sp.body ∧ v ∈ sp.body
  · obtain ⟨i, hui⟩ := sp.mem_body_iff.mp hboth.1
    obtain ⟨j, hvj⟩ := sp.mem_body_iff.mp hboth.2
    by_cases hij : i = j
    · subst hij
      rw [sp.reorgForest_ancestor_within_slice π hui hvj,
        sp.reorgForest_ancestor_within_slice π hvj hui]
      exact hF u v hadj
    · have hcol : sep.color (sp.v i) = sep.color (sp.v j) := by
        have h1 := sp.slice_mono hui
        have h2 := sp.slice_mono hvj
        rw [← h1.2, ← h2.2]
        exact sep.same_color_of_adj h1.1 h2.1 hadj
      rcases hF u v hadj with huv | hvu
      · left
        obtain ⟨rfl, hlt⟩ := (sp.ancestor_body_diff_slice hij hui hvj).mp huv
        exact (sp.reorgForest_ancestor_body_diff_slice π hij hui hvj).mpr ⟨rfl, hmono_symm i j hcol hlt⟩
      · right
        obtain ⟨rfl, hlt⟩ := (sp.ancestor_body_diff_slice (Ne.symm hij) hvj hui).mp hvu
        exact (sp.reorgForest_ancestor_body_diff_slice π (Ne.symm hij) hvj hui).mpr
          ⟨rfl, hmono_symm j i hcol.symm hlt⟩
  · have hnotboth : u ∉ sp.body ∨ v ∉ sp.body := by tauto
    rw [sp.reorgForest_ancestor_of_not_both_body π hnotboth,
      sp.reorgForest_ancestor_of_not_both_body π hnotboth.symm]
    exact hF u v hadj

/-- **Claim 7.23** (`[BP22, §7.5]`, `cl:reorganize-reduced`):
`reorgForest sp π` is reduced. -/
theorem claim_7_23 (hred : IsReduced G VG F) (π : Equiv.Perm (Fin sp.m))
    (hmono : ∀ i j : Fin sp.m, sep.color (sp.v (π i)) = sep.color (sp.v (π j)) → i < j → π i < π j) :
    IsReduced G VG (sp.reorgForest π) := by
  have hmono_symm : ∀ i j : Fin sp.m, sep.color (sp.v i) = sep.color (sp.v j) → i < j →
      π.symm i < π.symm j := by
    intro i j hcol hij
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | heq
    · have hlt' := hmono (π.symm j) (π.symm i) (by simp [hcol.symm]) hlt
      simp only [Equiv.apply_symm_apply] at hlt'
      exact not_lt.mpr (le_of_lt hij) hlt'
    · exact ne_of_lt hij (π.symm.injective heq.symm)
  intro u w hp'
  change sp.reorgParent π w = some u at hp'
  by_cases hw_bot : w = sp.vbot
  · subst hw_bot
    rw [sp.reorgParent_vbot] at hp'
    have hu_eq : u = sp.v (π sp.lastIdx) := (Option.some.inj hp').symm
    subst hu_eq
    set i := π sp.lastIdx
    obtain ⟨d, hdn, hadj⟩ := hred (sp.v i) (sp.nextVert i) (sp.parent_nextVert i)
    have hd_bot : F.Ancestor sp.vbot d := by
      by_contra hnotbot
      have hd0 : d ∈ F.subtree (sp.v ⟨0, sp.hm⟩) :=
        F.subtree_subset_of_ancestor (F.ancestor_trans (sp.ancestor_v_of_le (Nat.zero_le i.1))
          (F.ancestor_of_parent (sp.parent_nextVert i))) ((F.mem_subtree_iff).mpr hdn)
      have hdbody : d ∈ sp.body := Finset.mem_sdiff.mpr ⟨hd0, fun h => hnotbot ((F.mem_subtree_iff).mp h)⟩
      obtain ⟨j, hdj⟩ := sp.mem_body_iff.mp hdbody
      have hij : i < j := by
        have h1 : F.Ancestor (sp.v i) d :=
          F.ancestor_trans (F.ancestor_of_parent (sp.parent_nextVert i)) hdn
        have hne : i ≠ j := fun hEq =>
          (Finset.mem_sdiff.mp (hEq ▸ hdj)).2 ((F.mem_subtree_iff).mpr hdn)
        exact ((sp.ancestor_body_diff_slice hne (sp.v_mem_slice i) hdj).mp h1).2
      have hcol : sep.color (sp.v i) = sep.color (sp.v j) := by
        have hdj_m := sp.slice_mono hdj
        rw [← hdj_m.2]
        exact sep.same_color_of_adj (sp.v_in_UW i) hdj_m.1 hadj
      have hlt := hmono_symm i j hcol hij
      have hi_last : (π.symm i).1 = sp.m - 1 := by
        simp [i, lastIdx]
      have : (π.symm j).1 < sp.m := (π.symm j).2
      omega
    exact ⟨d, (sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mpr hd_bot, hadj⟩
  · by_cases hw_v : ∃ j : Fin sp.m, w = sp.v j
    · obtain ⟨j, rfl⟩ := hw_v
      set k := π.symm j
      have hj_eq : j = π k := (Equiv.apply_symm_apply π j).symm
      rw [hj_eq] at hp' ⊢
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = ⟨0, sp.hm⟩ := Fin.ext hk0
        rw [hk_eq] at hp' ⊢
        rw [sp.reorgParent_v_zero] at hp'
        obtain ⟨d, hd0, hadj⟩ := hred u (sp.v ⟨0, sp.hm⟩) hp'
        refine ⟨d, ?_, hadj⟩
        by_cases hdbody : d ∈ sp.body
        · exact sp.reorgForest_v0_ancestor_of_body π hdbody
        · have hdbot : F.Ancestor sp.vbot d := by
            by_contra hnot
            exact hdbody (Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hd0,
              fun h => hnot ((F.mem_subtree_iff).mp h)⟩)
          exact (sp.reorgForest π).ancestor_trans
            (sp.reorgForest_ancestor_v_vbot π (π ⟨0, sp.hm⟩))
            ((sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mpr hdbot)
      · have hk2 := k.2
        have hk_eq : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hk_eq] at hp' ⊢
        rw [sp.reorgParent_v_succ π ⟨k.1 - 1, by omega⟩ (by dsimp only; omega)] at hp'
        have hu_eq : u = sp.v (π ⟨k.1 - 1, by omega⟩) := (Option.some.inj hp').symm
        subst hu_eq
        set i := π ⟨k.1 - 1, by omega⟩
        obtain ⟨d, hdn, hadj⟩ := hred (sp.v i) (sp.nextVert i) (sp.parent_nextVert i)
        refine ⟨d, ?_, hadj⟩
        by_cases hdbody : d ∈ sp.body
        · obtain ⟨r, hdr⟩ := sp.mem_body_iff.mp hdbody
          have hir : i < r := by
            have h1 : F.Ancestor (sp.v i) d :=
              F.ancestor_trans (F.ancestor_of_parent (sp.parent_nextVert i)) hdn
            have hne : i ≠ r := fun hEq =>
              (Finset.mem_sdiff.mp (hEq ▸ hdr)).2 ((F.mem_subtree_iff).mpr hdn)
            exact ((sp.ancestor_body_diff_slice hne (sp.v_mem_slice i) hdr).mp h1).2
          have hcol : sep.color (sp.v i) = sep.color (sp.v r) := by
            have hdr_m := sp.slice_mono hdr
            rw [← hdr_m.2]
            exact sep.same_color_of_adj (sp.v_in_UW i) hdr_m.1 hadj
          have hlt := hmono_symm i r hcol hir
          have hi_idx : (π.symm i).1 = k.1 - 1 := by simp [i]
          have hle_k : (⟨(k.1 - 1) + 1, by omega⟩ : Fin sp.m) ≤ π.symm r := by
            change (k.1 - 1) + 1 ≤ (π.symm r).1; omega
          have hstep1 : (sp.reorgForest π).Ancestor (sp.v (π ⟨(k.1 - 1) + 1, by omega⟩)) (sp.v r) := by
            have := (sp.reorgForest_ancestor_v_iff π ⟨(k.1 - 1) + 1, by omega⟩ (π.symm r)).mpr hle_k
            rwa [Equiv.apply_symm_apply] at this
          have hstep2 : (sp.reorgForest π).Ancestor (sp.v r) d :=
            (sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice r) hdr).mpr
              ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hdr).1)
          exact (sp.reorgForest π).ancestor_trans hstep1 hstep2
        · have hd0 : d ∈ F.subtree (sp.v ⟨0, sp.hm⟩) :=
            F.subtree_subset_of_ancestor (F.ancestor_trans (sp.ancestor_v_of_le (Nat.zero_le i.1))
              (F.ancestor_of_parent (sp.parent_nextVert i))) ((F.mem_subtree_iff).mpr hdn)
          have hdbot : F.Ancestor sp.vbot d := by
            by_contra hnot
            exact hdbody (Finset.mem_sdiff.mpr ⟨hd0, fun h => hnot ((F.mem_subtree_iff).mp h)⟩)
          exact (sp.reorgForest π).ancestor_trans
            (sp.reorgForest_ancestor_v_vbot π _)
            ((sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mpr hdbot)
    · push Not at hw_v
      rw [sp.reorgParent_other π hw_bot hw_v] at hp'
      obtain ⟨d, hwd, hadj⟩ := hred u w hp'
      have hsub := sp.reorgForest_subtree_eq_of_not_spine π hw_v
      have hwd' : (sp.reorgForest π).Ancestor w d := by
        have : d ∈ (sp.reorgForest π).subtree w := hsub.symm ▸ (F.mem_subtree_iff).mpr hwd
        exact ((sp.reorgForest π).mem_subtree_iff).mp this
      exact ⟨d, hwd', hadj⟩

/-- Spine child of `sp.v (π k)` in `reorgForest sp π`. -/
def nextVert' (π : Equiv.Perm (Fin sp.m)) (k : Fin sp.m) : ↥VG :=
  if hk : k.1 + 1 < sp.m then sp.v (π ⟨k.1 + 1, hk⟩) else sp.vbot

lemma parent_nextVert' (π : Equiv.Perm (Fin sp.m)) (k : Fin sp.m) :
    (sp.reorgForest π).parent (sp.nextVert' π k) = some (sp.v (π k)) := by
  unfold nextVert'
  split_ifs with hk
  · exact sp.reorgParent_v_succ π k hk
  · have hm := sp.hm
    have hk2 := k.2
    have hm1 : k = sp.lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
    rw [hm1]
    exact sp.reorgParent_vbot π

/-- Key invariance for Claim 7.24 (`[BP22, §7.5]` eq. (470)):
`adh_{s'}(v_{π k}) \ adh_{s'}(nextVert' π k) = Q_{π k}`. -/
private lemma reorgForest_Q_eq (_hred : IsReduced G VG F) (π : Equiv.Perm (Fin sp.m))
    (hmono : ∀ i j : Fin sp.m, sep.color (sp.v (π i)) = sep.color (sp.v (π j)) → i < j → π i < π j)
    (k : Fin sp.m) :
    inducedAdhesion G VG (sp.reorgForest π) (sp.v (π k)) \
      inducedAdhesion G VG (sp.reorgForest π) (sp.nextVert' π k) = sp.Q (π k) := by
  have hmono_symm : ∀ i j : Fin sp.m, sep.color (sp.v i) = sep.color (sp.v j) → i < j →
      π.symm i < π.symm j := by
    intro i j hcol hij
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | heq
    · have hlt' := hmono (π.symm j) (π.symm i) (by simp [hcol.symm]) hlt
      simp only [Equiv.apply_symm_apply] at hlt'
      exact not_lt.mpr (le_of_lt hij) hlt'
    · exact ne_of_lt hij (π.symm.injective heq.symm)
  set i := π k with hi_def
  have hk_eq : π.symm i = k := Equiv.symm_apply_apply π k
  -- Helper: any `a ∈ sep.X` in `inducedAdhesion G VG F (sp.v r)` propagates all the way down to `sp.vbot`!
  have hX_prop : ∀ (r : Fin sp.m) (a : ℕ) (ha : a ∈ VG),
      (⟨a, ha⟩ : ↥VG) ∈ sep.X → a ∈ inducedAdhesion G VG F (sp.v r) →
      a ∈ inducedAdhesion G VG F sp.vbot := by
    intro r a ha haX
    have hdown : ∀ (n : ℕ) (hn : n < sp.m),
        a ∈ inducedAdhesion G VG F (sp.v ⟨n, hn⟩) →
        a ∈ inducedAdhesion G VG F sp.vbot := by
      intro n
      induction hrem : sp.m - n using Nat.strong_induction_on generalizing n with
      | ind rem ih =>
        intro hn ha_in
        have ha_next : a ∈ inducedAdhesion G VG F (sp.nextVert ⟨n, hn⟩) := by
          by_contra hnot
          exact sp.not_important ⟨n, hn⟩ a ha ha_in hnot haX
        unfold nextVert at ha_next
        split_ifs at ha_next with hlt
        · exact ih (sp.m - (n + 1)) (by omega) (n + 1) rfl hlt ha_next
        · exact ha_next
    exact hdown r.1 r.2
  -- Helper: `F'.subtree (sp.v i) = sp.slice i ∪ F'.subtree (sp.nextVert' π k)` (disjoint).
  have hsub_split : ∀ d : ↥VG, (sp.reorgForest π).Ancestor (sp.v i) d ↔
      d ∈ sp.slice i ∨ (sp.reorgForest π).Ancestor (sp.nextVert' π k) d := by
    intro d
    constructor
    · intro hvid'
      by_cases hdi : d ∈ sp.slice i
      · exact Or.inl hdi
      · right
        by_cases hdbody : d ∈ sp.body
        · obtain ⟨j, hdj⟩ := sp.mem_body_iff.mp hdbody
          have hij : i ≠ j := fun hEq => hdi (hEq ▸ hdj)
          have hlt : k < π.symm j := hk_eq ▸ ((sp.reorgForest_ancestor_body_diff_slice π hij (sp.v_mem_slice i) hdj).mp hvid').2
          unfold nextVert'
          have hk1 : k.1 + 1 < sp.m := by have := (π.symm j).2; omega
          simp only [hk1, ↓reduceDIte]
          have hle : (⟨k.1 + 1, hk1⟩ : Fin sp.m) ≤ π.symm j := by change k.1 + 1 ≤ (π.symm j).1; omega
          have hstep1 := (sp.reorgForest_ancestor_v_iff π ⟨k.1 + 1, hk1⟩ (π.symm j)).mpr hle
          rw [Equiv.apply_symm_apply] at hstep1
          exact (sp.reorgForest π).ancestor_trans hstep1
            ((sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice j) hdj).mpr
              ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hdj).1))
        · have hvid : F.Ancestor (sp.v i) d :=
            (sp.reorgForest_ancestor_of_not_both_body π (Or.inr hdbody)).mp hvid'
          have hdbot : F.Ancestor sp.vbot d := by
            have hd0 : d ∈ F.subtree (sp.v ⟨0, sp.hm⟩) :=
              F.subtree_subset_of_ancestor (sp.ancestor_v_of_le (Nat.zero_le i.1))
                ((F.mem_subtree_iff).mpr hvid)
            by_contra hnot
            exact hdbody (Finset.mem_sdiff.mpr ⟨hd0, fun h => hnot ((F.mem_subtree_iff).mp h)⟩)
          have hdbot' : (sp.reorgForest π).Ancestor sp.vbot d :=
            (sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mpr hdbot
          unfold nextVert'
          split_ifs with hk1
          · exact (sp.reorgForest π).ancestor_trans (sp.reorgForest_ancestor_v_vbot π _) hdbot'
          · exact hdbot'
    · rintro (hdi | hdn')
      · exact (sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice i) hdi).mpr
          ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hdi).1)
      · exact (sp.reorgForest π).ancestor_trans
          ((sp.reorgForest π).ancestor_of_parent (sp.parent_nextVert' π k)) hdn'
  -- Helper: strict ancestor of `sp.v i` in `F'` vs `F` for vertices of same color or outside `sp.body`.
  have hanc_same_color : ∀ (a : ↥VG),
      (a ∉ sp.body ∨ sep.color a = sep.color (sp.v i)) →
      ((sp.reorgForest π).Ancestor a (sp.v i) ∧ a ≠ sp.v i ↔ F.Ancestor a (sp.v i) ∧ a ≠ sp.v i) := by
    intro a ha
    refine and_congr_left fun hne => ?_
    rcases ha with hanot | hacol
    · exact sp.reorgForest_ancestor_of_not_both_body π (Or.inl hanot)
    · by_cases habody : a ∈ sp.body
      · obtain ⟨j, haj⟩ := sp.mem_body_iff.mp habody
        by_cases hji : j = i
        · rw [hji] at haj
          exact sp.reorgForest_ancestor_within_slice π haj (sp.v_mem_slice i)
        · rw [sp.reorgForest_ancestor_body_diff_slice π hji haj (sp.v_mem_slice i),
            sp.ancestor_body_diff_slice hji haj (sp.v_mem_slice i)]
          have hcol_ji : sep.color (sp.v j) = sep.color (sp.v i) := by
            rw [← (sp.slice_mono haj).2, hacol]
          refine and_congr_right fun _ => ?_
          constructor
          · intro hlt
            have hlt' := hmono (π.symm j) (π.symm i) (by simp [hcol_ji]) hlt
            simpa using hlt'
          · exact hmono_symm j i hcol_ji
      · exact sp.reorgForest_ancestor_of_not_both_body π (Or.inl habody)
  -- Helper: characterize `a ∈ adh_{s'}(v_i) \ adh_{s'}(nextVert' π k)` directly!
  ext a
  rw [Finset.mem_sdiff, sp.mem_Q_iff]
  simp only [mem_inducedAdhesion_iff]
  constructor
  · rintro ⟨⟨ha, ha_vi', hne_vi, d, hvid', hadj⟩, hnot_next'⟩
    have hno_next' : ∀ d' : ↥VG, (sp.reorgForest π).Ancestor (sp.nextVert' π k) d' → ¬ G.Adj a d'.1 := by
      intro d' hd' hadj'
      have ha_n' : (sp.reorgForest π).Ancestor ⟨a, ha⟩ (sp.nextVert' π k) :=
        (sp.reorgForest π).ancestor_trans ha_vi'
          ((sp.reorgForest π).ancestor_of_parent (sp.parent_nextVert' π k))
      have hne_n : a ≠ (sp.nextVert' π k).1 := by
        intro hEq
        have h1 := (sp.reorgForest π).depth_le_of_ancestor ha_vi'
        have h2 := (sp.reorgForest π).depth_eq_succ_of_parent (sp.parent_nextVert' π k)
        have hsub : (⟨a, ha⟩ : ↥VG) = sp.nextVert' π k := Subtype.ext hEq
        rw [hsub, hi_def] at h1; omega
      exact hnot_next' ⟨ha, ha_n', hne_n, d', hd', hadj'⟩
    have hd_slice : d ∈ sp.slice i := by
      rcases (hsub_split d).mp hvid' with hdi | hdn'
      · exact hdi
      · exact absurd hadj (hno_next' d hdn')
    -- Since `d ∈ sp.slice i` and `G.Adj a d`, either `a ∈ sep.X` or `color a = color (v i)`.
    have ha_case : (⟨a, ha⟩ : ↥VG) ∉ sp.body ∨ sep.color ⟨a, ha⟩ = sep.color (sp.v i) := by
      by_cases haX : (⟨a, ha⟩ : ↥VG) ∈ sep.X
      · left; intro habody; exact sep.not_mem_X_of_mem_UW (sp.body_mono_sub_UW habody) haX
      · right
        have haUW := sep.mem_U_or_W_of_not_X haX
        have hd_m := sp.slice_mono hd_slice
        exact (sep.same_color_of_adj haUW hd_m.1 hadj).trans hd_m.2
    have ha_vi : F.Ancestor ⟨a, ha⟩ (sp.v i) :=
      ((hanc_same_color ⟨a, ha⟩ ha_case).mp ⟨ha_vi', fun h => hne_vi (congrArg Subtype.val h)⟩).1
    -- Show `a ∉ sep.X`: otherwise `a ∈ adh_s(v_i)` ⇒ `a ∈ adh_s(sp.vbot) = adh_{s'}(sp.vbot)`, contradicting `hno_next'`!
    have ha_notX : (⟨a, ha⟩ : ↥VG) ∉ sep.X := by
      intro haX
      have ha_adh_vi : a ∈ inducedAdhesion G VG F (sp.v i) :=
        mem_inducedAdhesion_iff.mpr ⟨ha, ha_vi, hne_vi, d,
          (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hd_slice).1, hadj⟩
      have ha_adh_bot : a ∈ inducedAdhesion G VG F sp.vbot := hX_prop i a ha haX ha_adh_vi
      obtain ⟨_, _, _, d', hd'bot, hadj'⟩ := mem_inducedAdhesion_iff.mp ha_adh_bot
      have hd'bot' : (sp.reorgForest π).Ancestor sp.vbot d' :=
        (sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mpr hd'bot
      have hd'_next' : (sp.reorgForest π).Ancestor (sp.nextVert' π k) d' := by
        unfold nextVert'
        split_ifs with hk1
        · exact (sp.reorgForest π).ancestor_trans (sp.reorgForest_ancestor_v_vbot π _) hd'bot'
        · exact hd'bot'
      exact hno_next' d' hd'_next' hadj'
    have ha_col : sep.color ⟨a, ha⟩ = sep.color (sp.v i) := by
      have haUW := sep.mem_U_or_W_of_not_X ha_notX
      have hd_m := sp.slice_mono hd_slice
      exact (sep.same_color_of_adj haUW hd_m.1 hadj).trans hd_m.2
    -- Show `a` has no neighbor in `F.subtree (sp.nextVert i)`.
    refine ⟨ha, ha_vi, hne_vi, ⟨d, hd_slice, hadj⟩, ?_⟩
    intro d' hd' hadj'
    by_cases hd'body : d' ∈ sp.body
    · obtain ⟨j, hd'j⟩ := sp.mem_body_iff.mp hd'body
      have hij : i < j := by
        have h1 : F.Ancestor (sp.v i) d' :=
          F.ancestor_trans (F.ancestor_of_parent (sp.parent_nextVert i)) ((F.mem_subtree_iff).mp hd')
        have hne : i ≠ j := fun hEq => (Finset.mem_sdiff.mp (hEq ▸ hd'j)).2 hd'
        exact ((sp.ancestor_body_diff_slice hne (sp.v_mem_slice i) hd'j).mp h1).2
      have hcol_ij : sep.color (sp.v i) = sep.color (sp.v j) := by
        have hd'm := sp.slice_mono hd'j
        rw [← ha_col, ← hd'm.2]
        exact sep.same_color_of_adj (sep.mem_U_or_W_of_not_X ha_notX) hd'm.1 hadj'
      have hlt_k : k < π.symm j := hk_eq ▸ hmono_symm i j hcol_ij hij
      have hd'_next' : (sp.reorgForest π).Ancestor (sp.nextVert' π k) d' := by
        unfold nextVert'
        have hk1 : k.1 + 1 < sp.m := by have := (π.symm j).2; omega
        simp only [hk1, ↓reduceDIte]
        have hle : (⟨k.1 + 1, hk1⟩ : Fin sp.m) ≤ π.symm j := by change k.1 + 1 ≤ (π.symm j).1; omega
        have h1 := (sp.reorgForest_ancestor_v_iff π ⟨k.1 + 1, hk1⟩ (π.symm j)).mpr hle
        rw [Equiv.apply_symm_apply] at h1
        exact (sp.reorgForest π).ancestor_trans h1
          ((sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice j) hd'j).mpr
            ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hd'j).1))
      exact hno_next' d' hd'_next' hadj'
    · have hd'0 : d' ∈ F.subtree (sp.v ⟨0, sp.hm⟩) :=
        F.subtree_subset_of_ancestor (F.ancestor_trans (sp.ancestor_v_of_le (Nat.zero_le i.1))
          (F.ancestor_of_parent (sp.parent_nextVert i))) hd'
      have hd'bot : F.Ancestor sp.vbot d' := by
        by_contra hnot
        exact hd'body (Finset.mem_sdiff.mpr ⟨hd'0, fun h => hnot ((F.mem_subtree_iff).mp h)⟩)
      have hd'bot' : (sp.reorgForest π).Ancestor sp.vbot d' :=
        (sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mpr hd'bot
      have hd'_next' : (sp.reorgForest π).Ancestor (sp.nextVert' π k) d' := by
        unfold nextVert'
        split_ifs with hk1
        · exact (sp.reorgForest π).ancestor_trans (sp.reorgForest_ancestor_v_vbot π _) hd'bot'
        · exact hd'bot'
      exact hno_next' d' hd'_next' hadj'
  · rintro ⟨ha, ha_vi, hne_vi, ⟨d, hd_slice, hadj⟩, hno_next⟩
    have haQ : a ∈ sp.Q i := sp.mem_Q_iff.mpr ⟨ha, ha_vi, hne_vi, ⟨d, hd_slice, hadj⟩, hno_next⟩
    obtain ⟨_, haUW, hacol⟩ := sp.claim_7_19 haQ
    have ha_vi' : (sp.reorgForest π).Ancestor ⟨a, ha⟩ (sp.v i) :=
      ((hanc_same_color ⟨a, ha⟩ (Or.inr hacol)).mpr ⟨ha_vi, fun h => hne_vi (congrArg Subtype.val h)⟩).1
    have hvid' : (sp.reorgForest π).Ancestor (sp.v i) d :=
      (sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice i) hd_slice).mpr
        ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hd_slice).1)
    refine ⟨⟨ha, ha_vi', hne_vi, d, hvid', hadj⟩, ?_⟩
    rintro ⟨_, _, _, d', hd'_next', hadj'⟩
    -- Show `d' ∈ F.subtree (sp.nextVert i)`, contradicting `hno_next`!
    by_cases hd'body : d' ∈ sp.body
    · obtain ⟨j, hd'j⟩ := sp.mem_body_iff.mp hd'body
      have hlt_k : k < π.symm j := by
        have hvid'' : (sp.reorgForest π).Ancestor (sp.v i) d' :=
          (sp.reorgForest π).ancestor_trans
            ((sp.reorgForest π).ancestor_of_parent (sp.parent_nextVert' π k)) hd'_next'
        have hij : i ≠ j := by
          intro hEq
          subst hEq
          -- `d' ∈ sp.slice i` cannot be a descendant of `sp.nextVert' π k`!
          have h1 := (sp.reorgForest π).depth_le_of_ancestor hd'_next'
          -- Actually use `hsub_split`? Easier: `sp.nextVert' π k` is either `sp.vbot` or `sp.v (π (k+1))`,
          -- neither is in `sp.slice i`, and if `d' ∈ sp.slice i` has `sp.nextVert' π k` as ancestor in `F'`,
          -- compare with `sp.v i`!
          unfold nextVert' at hd'_next'
          split_ifs at hd'_next' with hk1
          · have hne' : π ⟨k.1 + 1, hk1⟩ ≠ i := fun h => by
              have h' := congrArg π.symm h
              rw [Equiv.symm_apply_apply, hk_eq] at h'
              have hv := congrArg Fin.val h'
              dsimp only at hv; omega
            have hlt' := ((sp.reorgForest_ancestor_body_diff_slice π hne' (sp.v_mem_slice _) hd'j).mp hd'_next').2
            rw [Equiv.symm_apply_apply, hk_eq] at hlt'
            exact not_lt.mpr (show k.1 ≤ k.1 + 1 by omega) hlt'
          · have hbot' : d' ∈ F.subtree sp.vbot := by
              have hF := (sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mp hd'_next'
              exact (F.mem_subtree_iff).mpr hF
            exact (Finset.mem_sdiff.mp hd'body).2 hbot'
        exact hk_eq ▸ ((sp.reorgForest_ancestor_body_diff_slice π hij (sp.v_mem_slice i) hd'j).mp hvid'').2
      have hcol_ij : sep.color (sp.v i) = sep.color (sp.v j) := by
        have hd'm := sp.slice_mono hd'j
        rw [← hacol, ← hd'm.2]
        exact sep.same_color_of_adj haUW hd'm.1 hadj'
      have hij : i < j := by
        have hlt' := hmono k (π.symm j) (by simp [← hi_def, hcol_ij]) hlt_k
        simpa [← hi_def] using hlt'
      have hd'_in : d' ∈ F.subtree (sp.nextVert i) := by
        unfold nextVert
        have hi1 : i.1 + 1 < sp.m := by have := j.2; omega
        simp only [hi1, ↓reduceDIte]
        have h1 : F.Ancestor (sp.v ⟨i.1 + 1, hi1⟩) (sp.v j) :=
          sp.ancestor_v_of_le (show (⟨i.1 + 1, hi1⟩ : Fin sp.m) ≤ j by change i.1 + 1 ≤ j.1; omega)
        exact F.subtree_subset_of_ancestor h1 (Finset.mem_sdiff.mp hd'j).1
      exact hno_next d' hd'_in hadj'
    · have hvid'' : (sp.reorgForest π).Ancestor (sp.v i) d' :=
        (sp.reorgForest π).ancestor_trans
          ((sp.reorgForest π).ancestor_of_parent (sp.parent_nextVert' π k)) hd'_next'
      have hvidF : F.Ancestor (sp.v i) d' :=
        (sp.reorgForest_ancestor_of_not_both_body π (Or.inr hd'body)).mp hvid''
      have hd'0 : d' ∈ F.subtree (sp.v ⟨0, sp.hm⟩) :=
        F.subtree_subset_of_ancestor (sp.ancestor_v_of_le (Nat.zero_le i.1))
          ((F.mem_subtree_iff).mpr hvidF)
      have hd'bot : F.Ancestor sp.vbot d' := by
        by_contra hnot
        exact hd'body (Finset.mem_sdiff.mpr ⟨hd'0, fun h => hnot ((F.mem_subtree_iff).mp h)⟩)
      have hd'_in : d' ∈ F.subtree (sp.nextVert i) := by
        unfold nextVert
        split_ifs with hi1
        · exact (F.mem_subtree_iff).mpr (F.ancestor_trans (sp.ancestor_v_vbot ⟨i.1 + 1, hi1⟩) hd'bot)
        · exact (F.mem_subtree_iff).mpr hd'bot
      exact hno_next d' hd'_in hadj'

/-- **Claim 7.24** (`[BP22, §7.5]`, `cl:reorganize-width`):
`reorgForest sp π` has width at most `ℓ`. -/
theorem claim_7_24 (hred : IsReduced G VG F) {ℓ : ℕ}
    (hw : EliminationForestWidthAtMost G VG F ℓ) (π : Equiv.Perm (Fin sp.m))
    (hmono : ∀ i j : Fin sp.m, sep.color (sp.v (π i)) = sep.color (sp.v (π j)) → i < j → π i < π j)
    (hpmax : pmax ((List.finRange sp.m).flatMap fun k => sp.word (π k)) ≤
      pmax ((List.finRange sp.m).flatMap sp.word)) :
    EliminationForestWidthAtMost G VG (sp.reorgForest π) ℓ := by
  have hred' : IsReduced G VG (sp.reorgForest π) := sp.claim_7_23 hred π hmono
  -- First check `inducedAdhesion G VG F' (sp.v (π 0)) = inducedAdhesion G VG F (sp.v 0)`.
  have hadh_v0 : inducedAdhesion G VG (sp.reorgForest π) (sp.v (π ⟨0, sp.hm⟩)) =
      inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩) := by
    ext a
    simp only [mem_inducedAdhesion_iff]
    constructor
    · rintro ⟨ha, ha_v0', hne, d, hd', hadj⟩
      have hanotbody : (⟨a, ha⟩ : ↥VG) ∉ sp.body := by
        intro habody
        have hv0a := sp.reorgForest_v0_ancestor_of_body π habody
        exact hne (congrArg Subtype.val ((sp.reorgForest π).ancestor_antisymm ha_v0' hv0a))
      have ha_v0 : F.Ancestor ⟨a, ha⟩ (sp.v ⟨0, sp.hm⟩) := by
        have h1 := (sp.reorgForest_ancestor_of_not_both_body π (Or.inl hanotbody)).mp ha_v0'
        rcases F.ancestor_total h1
            (sp.ancestor_v_of_le (show (⟨0, sp.hm⟩ : Fin sp.m) ≤ π ⟨0, sp.hm⟩ from Nat.zero_le _)) with h | h
        · exact h
        · exfalso
          have habot : F.Ancestor sp.vbot ⟨a, ha⟩ := by
            by_contra hnot
            exact hanotbody (Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr h,
              fun h' => hnot ((F.mem_subtree_iff).mp h')⟩)
          have := F.depth_le_of_ancestor habot
          have := F.depth_le_of_ancestor h1
          have := sp.depth_v (π ⟨0, sp.hm⟩)
          have := sp.depth_vbot
          have := (π ⟨0, sp.hm⟩).2
          omega
      have hne0 : a ≠ (sp.v ⟨0, sp.hm⟩).1 := fun hEq => by
        have hsub : (⟨a, ha⟩ : ↥VG) = sp.v ⟨0, sp.hm⟩ := Subtype.ext hEq
        exact hanotbody (hsub.symm ▸ sp.mem_body_iff.mpr ⟨⟨0, sp.hm⟩, sp.v_mem_slice _⟩)
      have hd0 : F.Ancestor (sp.v ⟨0, sp.hm⟩) d := by
        by_cases hdbody : d ∈ sp.body
        · exact (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hdbody).1
        · exact F.ancestor_trans (sp.ancestor_v_of_le (Nat.zero_le _))
            ((sp.reorgForest_ancestor_of_not_both_body π (Or.inr hdbody)).mp hd')
      exact ⟨ha, ha_v0, hne0, d, hd0, hadj⟩
    · rintro ⟨ha, ha_v0, hne0, d, hd0, hadj⟩
      have hanotbody : (⟨a, ha⟩ : ↥VG) ∉ sp.body := by
        intro habody
        have hv0a : F.Ancestor (sp.v ⟨0, sp.hm⟩) ⟨a, ha⟩ :=
          (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp habody).1
        exact hne0 (congrArg Subtype.val (F.ancestor_antisymm ha_v0 hv0a))
      have ha_v0' : (sp.reorgForest π).Ancestor ⟨a, ha⟩ (sp.v (π ⟨0, sp.hm⟩)) :=
        (sp.reorgForest_ancestor_of_not_both_body π (Or.inl hanotbody)).mpr
          (F.ancestor_trans ha_v0 (sp.ancestor_v_of_le (Nat.zero_le _)))
      have hne' : a ≠ (sp.v (π ⟨0, sp.hm⟩)).1 := fun hEq => by
        have hsub : (⟨a, ha⟩ : ↥VG) = sp.v (π ⟨0, sp.hm⟩) := Subtype.ext hEq
        exact hanotbody (hsub.symm ▸ sp.mem_body_iff.mpr ⟨_, sp.v_mem_slice _⟩)
      have hd' : (sp.reorgForest π).Ancestor (sp.v (π ⟨0, sp.hm⟩)) d := by
        by_cases hdbody : d ∈ sp.body
        · exact sp.reorgForest_v0_ancestor_of_body π hdbody
        · have hdbot : F.Ancestor sp.vbot d := by
            by_contra hnot
            exact hdbody (Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hd0,
              fun h => hnot ((F.mem_subtree_iff).mp h)⟩)
          exact (sp.reorgForest π).ancestor_trans (sp.reorgForest_ancestor_v_vbot π _)
            ((sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mpr hdbot)
      exact ⟨ha, ha_v0', hne', d, hd', hadj⟩
  -- Telescoping in `F'` along `k = 0 .. sp.m - 1`.
  have hstep' : ∀ k : Fin sp.m,
      wsum (sp.word (π k)) =
        ((inducedAdhesion G VG (sp.reorgForest π) (sp.nextVert' π k)).card : ℤ) -
          ((inducedAdhesion G VG (sp.reorgForest π) (sp.v (π k))).card : ℤ) := by
    intro k
    set A := inducedAdhesion G VG (sp.reorgForest π) (sp.v (π k))
    set B := inducedAdhesion G VG (sp.reorgForest π) (sp.nextVert' π k)
    have hAB : A \ B = sp.Q (π k) := sp.reorgForest_Q_eq hred π hmono k
    have hBA : B \ A = {(sp.v (π k)).1} := by
      ext a
      simp only [B, A, Finset.mem_sdiff, Finset.mem_singleton, mem_inducedAdhesion_iff]
      constructor
      · rintro ⟨⟨ha, han, hne_n, d, hdn, hadj⟩, hnot⟩
        by_contra hne_v
        have hav : (sp.reorgForest π).Ancestor ⟨a, ha⟩ (sp.v (π k)) :=
          (sp.reorgForest π).ancestor_parent_of_ne han (fun h => hne_n (congrArg Subtype.val h))
            (sp.parent_nextVert' π k)
        exact hnot ⟨ha, hav, hne_v, d,
          (sp.reorgForest π).ancestor_trans
            ((sp.reorgForest π).ancestor_of_parent (sp.parent_nextVert' π k)) hdn, hadj⟩
      · rintro rfl
        obtain ⟨d, hdn, hadj⟩ := hred' (sp.v (π k)) (sp.nextVert' π k) (sp.parent_nextVert' π k)
        refine ⟨⟨(sp.v (π k)).2, (sp.reorgForest π).ancestor_of_parent (sp.parent_nextVert' π k),
          ?_, d, hdn, hadj⟩, ?_⟩
        · intro hEq
          have h1 := (sp.reorgForest π).depth_eq_succ_of_parent (sp.parent_nextVert' π k)
          have hsub : sp.v (π k) = sp.nextVert' π k := Subtype.ext hEq
          rw [hsub] at h1; omega
        · rintro ⟨_, _, hne, _⟩; exact hne rfl
    have h1 := (Finset.card_sdiff_add_card_inter A B).symm
    have h2 := (Finset.card_sdiff_add_card_inter B A).symm
    rw [Finset.inter_comm] at h2
    rw [hAB] at h1
    rw [hBA, Finset.card_singleton] at h2
    rw [word, wsum_plus_minus]
    omega
  have htele' : ∀ (n : ℕ) (hn : n < sp.m),
      wsum (((List.finRange sp.m).take n).flatMap fun k => sp.word (π k)) =
        ((inducedAdhesion G VG (sp.reorgForest π) (sp.v (π ⟨n, hn⟩))).card : ℤ) -
          ((inducedAdhesion G VG (sp.reorgForest π) (sp.v (π ⟨0, sp.hm⟩))).card : ℤ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have htake : (List.finRange sp.m).take (r + 1) =
          (List.finRange sp.m).take r ++ [⟨r, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.flatMap_append, wsum_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hs := hstep' ⟨r, by omega⟩
      unfold nextVert' at hs
      simp only [hr, ↓reduceDIte] at hs
      omega
  -- Now bound `(inducedBag G VG (sp.reorgForest π) x).card ≤ ℓ + 1` for every `x : ↥VG`.
  intro x
  by_cases hxbody : x ∈ sp.body
  · obtain ⟨i, hxi⟩ := sp.mem_body_iff.mp hxbody
    by_cases hxv : x = sp.v i
    · subst hxv
      set k := π.symm i
      have hi_eq : sp.v i = sp.v (π k) := by rw [Equiv.apply_symm_apply]
      rw [hi_eq, card_inducedBag_eq]
      have htele := htele' k.1 k.2
      -- Prefix `take k.1 ++ [Sign.plus]` is a prefix of `(finRange m).flatMap (word ∘ π)`!
      have hsplit : (List.finRange sp.m).flatMap (fun j => sp.word (π j)) =
          (((List.finRange sp.m).take k.1).flatMap (fun j => sp.word (π j)) ++ [Sign.plus]) ++
          (List.replicate (sp.Q (π k)).card Sign.minus ++
            ((List.finRange sp.m).drop (k.1 + 1)).flatMap (fun j => sp.word (π j))) := by
        have hfin : List.finRange sp.m =
            (List.finRange sp.m).take k.1 ++ [k] ++ (List.finRange sp.m).drop (k.1 + 1) := by
          apply List.ext_getElem
          · simp; omega
          · intro r hr1 hr2
            simp only [List.getElem_finRange]
            by_cases h1 : r < k.1
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
              simp
            · by_cases h2 : r = k.1
              · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                simp [h2]
              · rw [List.getElem_append_right (by simp; omega)]
                simp; omega
        conv_lhs => rw [hfin]
        simp only [List.flatMap_append, List.flatMap_cons, word, List.append_assoc,
          List.cons_append, List.nil_append]
      have hle_pmax : wsum (((List.finRange sp.m).take k.1).flatMap fun j => sp.word (π j)) + 1 ≤
          pmax ((List.finRange sp.m).flatMap fun j => sp.word (π j)) := by
        rw [hsplit]
        have h1 := wsum_prefix_le_pmax
          (((List.finRange sp.m).take k.1).flatMap (fun j => sp.word (π j)) ++ [Sign.plus])
          (List.replicate (sp.Q (π k)).card Sign.minus ++
            ((List.finRange sp.m).drop (k.1 + 1)).flatMap (fun j => sp.word (π j)))
        rw [wsum_append] at h1
        simpa [wsum, Sign.val] using h1
      have hpmax_orig := (sp.claim_7_21 hred hw).1
      have hadh0 := card_inducedAdhesion_le hw (sp.v ⟨0, sp.hm⟩)
      rw [hadh_v0, Fin.eta] at htele
      have hpmax_bound : pmax ((List.finRange sp.m).flatMap fun j => sp.word (π j)) ≤
          (ℓ : ℤ) + 1 - (inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩)).card := by
        have hle1 := le_trans hpmax hpmax_orig
        have hcast : ((ℓ + 1 - (inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩)).card : ℕ) : ℤ) =
            (ℓ : ℤ) + 1 - ((inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩)).card : ℤ) := by
          omega
        omega
      omega
    · -- Off-spine vertex `x ∈ sp.slice i \ {sp.v i}`: `inducedBag F' x ⊆ inducedBag F x`!
      have hnotv : ∀ j : Fin sp.m, x ≠ sp.v j := fun j hEq => by
        by_cases hij : j = i
        · exact hxv (hij ▸ hEq)
        · exact sp.v_not_mem_slice_other hij (hEq ▸ hxi)
      have hsub_bag : inducedBag G VG (sp.reorgForest π) x ⊆ inducedBag G VG F x := by
        intro a ha
        rcases mem_inducedBag_iff.mp ha with rfl | ⟨haVG, hax', d, hxd', hadj⟩
        · exact self_mem_inducedBag F x
        · have hsub_x := sp.reorgForest_subtree_eq_of_not_spine π hnotv
          have hxd : F.Ancestor x d := by
            have : d ∈ F.subtree x := hsub_x ▸ ((sp.reorgForest π).mem_subtree_iff).mpr hxd'
            exact (F.mem_subtree_iff).mp this
          -- `d ∈ F.subtree x ⊆ sp.slice i`, so `d` has the same color as `sp.v i`!
          have hd_slice : d ∈ sp.slice i := by
            rcases sp.mem_slice_iff.mp hxi with hEq | ⟨c, hc, hcn, hcx⟩
            · exact absurd hEq hxv
            · exact sp.mem_slice_iff.mpr (Or.inr ⟨c, hc, hcn, F.ancestor_trans hcx hxd⟩)
          have hax : F.Ancestor ⟨a, haVG⟩ x := by
            by_cases habody : (⟨a, haVG⟩ : ↥VG) ∈ sp.body
            · obtain ⟨j, haj⟩ := sp.mem_body_iff.mp habody
              by_cases hji : j = i
              · subst hji
                exact (sp.reorgForest_ancestor_within_slice π haj hxi).mp hax'
              · obtain ⟨ha_eq, hlt⟩ := (sp.reorgForest_ancestor_body_diff_slice π hji haj hxi).mp hax'
                have hd_m := sp.slice_mono hd_slice
                have ha_m := sp.slice_mono haj
                have hcol : sep.color (sp.v j) = sep.color (sp.v i) := by
                  rw [← ha_m.2, ← hd_m.2]
                  exact sep.same_color_of_adj ha_m.1 hd_m.1 hadj
                have hlt_orig : j < i := by
                  have h1 := hmono (π.symm j) (π.symm i) (by simp [hcol]) hlt
                  simpa using h1
                exact (sp.ancestor_body_diff_slice hji haj hxi).mpr ⟨ha_eq, hlt_orig⟩
            · exact (sp.reorgForest_ancestor_of_not_both_body π (Or.inl habody)).mp hax'
          exact mem_inducedBag_iff.mpr (Or.inr ⟨haVG, hax, d, hxd, hadj⟩)
      exact le_trans (Finset.card_le_card hsub_bag) (hw x)
  · rw [sp.reorgForest_inducedBag_eq_of_not_body π hxbody]
    exact hw x

/-- **Claim 7.25** (`[BP22, §7.5]`, `cl:context-fewU`):
any contiguous interval `[a, b]` along the reorganized spine `π` yields a context factor
`⋃_{k = a}^b sp.slice (π k)` in `reorgForest sp π`. -/
theorem reorgForest_isContextFactor_interval (π : Equiv.Perm (Fin sp.m))
    {a b : Fin sp.m} (hab : a ≤ b) :
    (sp.reorgForest π).IsContextFactor
      ((Finset.univ.filter fun k : Fin sp.m => a ≤ k ∧ k ≤ b).biUnion fun k => sp.slice (π k)) := by
  refine ⟨sp.v (π a), {sp.nextVert' π b}, Finset.singleton_nonempty _,
    fun u hu v hv => by rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv], ?_, ?_⟩
  · intro u hu
    rw [Finset.mem_singleton.mp hu]
    have hanc : (sp.reorgForest π).Ancestor (sp.v (π a)) (sp.nextVert' π b) :=
      (sp.reorgForest π).ancestor_trans ((sp.reorgForest_ancestor_v_iff π a b).mpr hab)
        ((sp.reorgForest π).ancestor_of_parent (sp.parent_nextVert' π b))
    refine ⟨hanc, fun hEq => ?_⟩
    have h1 := (sp.reorgForest π).depth_le_of_ancestor ((sp.reorgForest_ancestor_v_iff π a b).mpr hab)
    have h2 := (sp.reorgForest π).depth_eq_succ_of_parent (sp.parent_nextVert' π b)
    rw [← hEq] at h2; omega
  · rw [Finset.singleton_biUnion]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, RootedForest.mem_subtree_iff]
    constructor
    · rintro ⟨k, ⟨hak, hkb⟩, hxk⟩
      have h1 : (sp.reorgForest π).Ancestor (sp.v (π a)) (sp.v (π k)) :=
        (sp.reorgForest_ancestor_v_iff π a k).mpr hak
      have h2 : (sp.reorgForest π).Ancestor (sp.v (π k)) x :=
        (sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice _) hxk).mpr
          ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hxk).1)
      refine ⟨(sp.reorgForest π).ancestor_trans h1 h2, fun hnb => ?_⟩
      unfold nextVert' at hnb
      split_ifs at hnb with hb1
      · have hne : π ⟨b.1 + 1, hb1⟩ ≠ π k := fun h => by
          have := π.injective h
          have := congrArg Fin.val this; change b.1 + 1 = k.1 at this; change k.1 ≤ b.1 at hkb; omega
        have hlt := ((sp.reorgForest_ancestor_body_diff_slice π hne (sp.v_mem_slice _) hxk).mp hnb).2
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlt
        change b.1 + 1 < k.1 at hlt; change k.1 ≤ b.1 at hkb; omega
      · have hbot := (sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mp hnb
        exact (Finset.mem_sdiff.mp (sp.mem_body_iff.mpr ⟨π k, hxk⟩)).2 ((F.mem_subtree_iff).mpr hbot)
    · rintro ⟨hax, hnotb⟩
      have hxbody : x ∈ sp.body := by
        by_contra hnotbody
        have haxF : F.Ancestor (sp.v (π a)) x :=
          (sp.reorgForest_ancestor_of_not_both_body π (Or.inr hnotbody)).mp hax
        have hx0 : x ∈ F.subtree (sp.v ⟨0, sp.hm⟩) :=
          F.subtree_subset_of_ancestor (sp.ancestor_v_of_le (Nat.zero_le _))
            ((F.mem_subtree_iff).mpr haxF)
        have hxbot : F.Ancestor sp.vbot x := by
          by_contra hnot
          exact hnotbody (Finset.mem_sdiff.mpr ⟨hx0, fun h => hnot ((F.mem_subtree_iff).mp h)⟩)
        have hxbot' : (sp.reorgForest π).Ancestor sp.vbot x :=
          (sp.reorgForest_ancestor_of_not_both_body π (Or.inl sp.vbot_not_mem_body)).mpr hxbot
        apply hnotb
        unfold nextVert'
        split_ifs with hb1
        · exact (sp.reorgForest π).ancestor_trans (sp.reorgForest_ancestor_v_vbot π _) hxbot'
        · exact hxbot'
      obtain ⟨j, hxj⟩ := sp.mem_body_iff.mp hxbody
      set k := π.symm j
      have hj_eq : π k = j := Equiv.apply_symm_apply π j
      refine ⟨k, ⟨?_, ?_⟩, hj_eq.symm ▸ hxj⟩
      · by_cases heq : π a = j
        · dsimp only [k]; rw [← heq, Equiv.symm_apply_apply]
        · exact le_of_lt (by
            have hlt := ((sp.reorgForest_ancestor_body_diff_slice π heq (sp.v_mem_slice _) hxj).mp hax).2
            rwa [Equiv.symm_apply_apply] at hlt)
      · by_contra hgt
        have hlt : b < k := not_le.mp hgt
        have hb1 : b.1 + 1 < sp.m := by have := k.2; omega
        have hstep1 : (sp.reorgForest π).Ancestor (sp.v (π ⟨b.1 + 1, hb1⟩)) (sp.v j) := by
          have h := (sp.reorgForest_ancestor_v_iff π ⟨b.1 + 1, hb1⟩ k).mpr
            (show (⟨b.1 + 1, hb1⟩ : Fin sp.m) ≤ k by change b.1 + 1 ≤ k.1; exact hlt)
          rwa [hj_eq] at h
        have hstep2 : (sp.reorgForest π).Ancestor (sp.v j) x :=
          (sp.reorgForest_ancestor_within_slice π (sp.v_mem_slice j) hxj).mpr
            ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hxj).1)
        apply hnotb
        unfold nextVert'
        simp only [hb1, ↓reduceDIte]
        exact (sp.reorgForest π).ancestor_trans hstep1 hstep2

/-! ## Preservation of monochromatic factors (`(LD2)` / `(LD3)`) -/

/-- Monochromatic parent-child preservation (`(I1)`): if `u` and `w` both belong to `M` (where
`M = sep.U` or `M = sep.W`) and `F.parent w = some u`, then `(sp.reorgForest π).parent w = some u`. -/
private lemma reorgParent_eq_of_same_side (π : Equiv.Perm (Fin sp.m))
    (hadj : ∀ (i : Fin sp.m) (hi : i.1 + 1 < sp.m),
      sep.color (sp.v i) = sep.color (sp.v ⟨i.1 + 1, hi⟩) →
      (π.symm ⟨i.1 + 1, hi⟩).1 = (π.symm i).1 + 1)
    {M : Finset ↥VG} (hM : M = sep.U ∨ M = sep.W)
    {u w : ↥VG} (hu : u ∈ M) (hw : w ∈ M) (hp : F.parent w = some u) :
    sp.reorgParent π w = some u := by
  have hnot_bot : w ≠ sp.vbot := by
    rintro rfl
    have hu_eq : u = sp.v sp.lastIdx := Option.some.inj (hp.symm.trans sp.vbot_parent)
    subst hu_eq
    rcases hM with rfl | rfl
    · exact sp.bot_diff_color.1 hu hw
    · exact sp.bot_diff_color.2 hu hw
  by_cases hwv : ∃ j : Fin sp.m, w = sp.v j
  · obtain ⟨j, rfl⟩ := hwv
    by_cases hj0 : j.1 = 0
    · exfalso
      have hj_eq : j = ⟨0, sp.hm⟩ := Fin.ext hj0
      rw [hj_eq] at hp hw
      rcases hM with rfl | rfl
      · exact (sp.top_diff_color u hp).1 hw hu
      · exact (sp.top_diff_color u hp).2 hw hu
    · have hi : (j.1 - 1) + 1 < sp.m := by omega
      let i : Fin sp.m := ⟨j.1 - 1, by omega⟩
      have hj_eq : j = ⟨i.1 + 1, hi⟩ := Fin.ext (by change j.1 = (j.1 - 1) + 1; omega)
      have hu_eq : u = sp.v i := Option.some.inj (hp.symm.trans (hj_eq ▸ sp.v_parent_succ i hi))
      subst hu_eq
      have hcol : sep.color (sp.v i) = sep.color (sp.v ⟨i.1 + 1, hi⟩) := by
        rw [← hj_eq]
        rcases hM with rfl | rfl
        · rw [sep.color_eq_true_iff.mpr hu, sep.color_eq_true_iff.mpr hw]
        · rw [(sep.color_eq_false_iff_mem_W (Finset.mem_union_right _ hu)).mpr hu,
            (sep.color_eq_false_iff_mem_W (Finset.mem_union_right _ hw)).mpr hw]
      have hsucc := hadj i hi hcol
      have hsymm_eq : π.symm j = ⟨(π.symm i).1 + 1, by rw [← hsucc]; exact (π.symm ⟨i.1 + 1, hi⟩).2⟩ := by
        apply Fin.ext; rw [hj_eq]; exact hsucc
      have hj_pi : sp.v j = sp.v (π ⟨(π.symm i).1 + 1, by rw [← hsucc]; exact (π.symm ⟨i.1 + 1, hi⟩).2⟩) := by
        rw [← hsymm_eq, Equiv.apply_symm_apply]
      rw [hj_pi, sp.reorgParent_v_succ π (π.symm i) (by rw [← hsucc]; exact (π.symm ⟨i.1 + 1, hi⟩).2),
        Equiv.apply_symm_apply]
  · push Not at hwv
    rw [sp.reorgParent_other π hnot_bot hwv, hp]

/-- Conditions **`(LD2)` and `(LD3)`** (`[BP22, §7.5]`):
for `M = sep.U` or `M = sep.W`, every factor `Φ ⊆ M` in `F` remains a factor in `reorgForest sp π`. -/
theorem reorgForest_preserves_mono_factor (π : Equiv.Perm (Fin sp.m))
    (_hmono : ∀ i j : Fin sp.m, sep.color (sp.v (π i)) = sep.color (sp.v (π j)) → i < j → π i < π j)
    (hadj : ∀ (i : Fin sp.m) (hi : i.1 + 1 < sp.m),
      sep.color (sp.v i) = sep.color (sp.v ⟨i.1 + 1, hi⟩) →
      (π.symm ⟨i.1 + 1, hi⟩).1 = (π.symm i).1 + 1)
    {M Φ : Finset ↥VG} (hM : M = sep.U ∨ M = sep.W)
    (hΦ : F.IsFactor Φ) (hsub : Φ ⊆ M) :
    (sp.reorgForest π).IsFactor Φ := by
  have hno_spine_sub : ∀ i : Fin sp.m, ¬ F.subtree (sp.v i) ⊆ M := by
    intro i hsi
    have hm := sp.hm
    have hi2 := i.2
    have hvm : sp.v sp.lastIdx ∈ M :=
      hsi ((F.mem_subtree_iff).mpr (sp.ancestor_v_of_le (show i ≤ sp.lastIdx by change i.1 ≤ sp.m - 1; omega)))
    have hbotm : sp.vbot ∈ M := hsi ((F.mem_subtree_iff).mpr (sp.ancestor_v_vbot i))
    rcases hM with rfl | rfl
    · exact sp.bot_diff_color.1 hvm hbotm
    · exact sp.bot_diff_color.2 hvm hbotm
  rcases hΦ with ⟨R, hRne, hsib, rfl⟩ | ⟨r, R, hRne, hsib, hanc, hΦeq⟩
  · -- Case 1: `Φ = R.biUnion F.subtree` is a forest factor in `F`.
    left
    have hR_notv : ∀ a ∈ R, ∀ i : Fin sp.m, a ≠ sp.v i := fun a ha i hEq => by
      have : F.subtree (sp.v i) ⊆ M := fun z hz => hsub (Finset.mem_biUnion.mpr ⟨a, ha, hEq ▸ hz⟩)
      exact hno_spine_sub i this
    have hsub_eq : ∀ a ∈ R, (sp.reorgForest π).subtree a = F.subtree a := fun a ha =>
      sp.reorgForest_subtree_eq_of_not_spine π (hR_notv a ha)
    by_cases hbotR : sp.vbot ∈ R
    · -- Show `R = {sp.vbot}` using `bot_diff_color` + `offSpine_same_color`!
      have hReq : R = {sp.vbot} := by
        ext a
        simp only [Finset.mem_singleton]
        constructor
        · intro haR
          by_contra hne
          have hm := sp.hm
          have hpa : F.parent a = some (sp.v sp.lastIdx) :=
            (hsib a haR sp.vbot hbotR).trans sp.vbot_parent
          have ha_off : a ≠ sp.nextVert sp.lastIdx := by
            unfold nextVert lastIdx
            have hnotlt : ¬ (sp.m - 1) + 1 < sp.m := by omega
            simp [hnotlt, hne]
          have ha_col := (sp.offSpine_same_color sp.lastIdx a hpa ha_off a (F.self_mem_subtree a)).2
          have haM : a ∈ M := hsub (Finset.mem_biUnion.mpr ⟨a, haR, F.self_mem_subtree a⟩)
          have hbotM : sp.vbot ∈ M := hsub (Finset.mem_biUnion.mpr ⟨sp.vbot, hbotR, F.self_mem_subtree _⟩)
          rcases hM with rfl | rfl
          · have hvmU : sp.v sp.lastIdx ∈ sep.U :=
              sep.color_eq_true_iff.mp (ha_col.symm.trans (sep.color_eq_true_iff.mpr haM))
            exact sp.bot_diff_color.1 hvmU hbotM
          · have hvmW : sp.v sp.lastIdx ∈ sep.W :=
              (sep.color_eq_false_iff_mem_W (sp.v_in_UW _)).mp
                (ha_col.symm.trans ((sep.color_eq_false_iff_mem_W (Finset.mem_union_right _ haM)).mpr haM))
            exact sp.bot_diff_color.2 hvmW hbotM
        · rintro rfl; exact hbotR
      rw [hReq, Finset.singleton_biUnion, ← hsub_eq sp.vbot hbotR]
      exact (sp.reorgForest π).isForestFactor_subtree sp.vbot
    · refine ⟨R, hRne, ?_, ?_⟩
      · intro a ha b hb
        change sp.reorgParent π a = sp.reorgParent π b
        rw [sp.reorgParent_other π (fun h => hbotR (h ▸ ha)) (hR_notv a ha),
          sp.reorgParent_other π (fun h => hbotR (h ▸ hb)) (hR_notv b hb)]
        exact hsib a ha b hb
      · apply Finset.biUnion_congr rfl
        intro a ha
        exact (hsub_eq a ha).symm
  · -- Case 2: `Φ = F.subtree r \ R.biUnion F.subtree` is a context factor in `F`.
    obtain ⟨s, hsΦ_raw, hrs, hparR⟩ := F.isContextFactor_common_parent hRne hsib hanc
    have hsΦ : s ∈ Φ := hΦeq ▸ hsΦ_raw
    have hrΦ : r ∈ Φ := hΦeq ▸ Finset.mem_sdiff.mpr ⟨F.self_mem_subtree r, fun hr => by
      obtain ⟨a, haR, har⟩ := Finset.mem_biUnion.mp hr
      exact (hanc a haR).2 (F.ancestor_antisymm (hanc a haR).1 ((F.mem_subtree_iff).mp har))⟩
    -- Property (1): for every `x ∈ Φ \ {r}`, `F.parent x = some p` with `p ∈ Φ`, and `F'.parent x = some p`.
    have hpar_in_Φ : ∀ x ∈ Φ, x ≠ r → ∃ p ∈ Φ, F.parent x = some p ∧ (sp.reorgForest π).parent x = some p := by
      intro x hxΦ hxr
      have hrx : F.Ancestor r x := (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp (hΦeq ▸ hxΦ)).1
      cases hp : F.parent x with
      | none =>
        exfalso
        have h1 := (F.depth_eq_zero_iff).mpr hp
        have h2 := F.depth_le_of_ancestor hrx
        exact hxr (F.eq_of_ancestor_of_depth_eq hrx (by omega)).symm
      | some p =>
        have hrp : F.Ancestor r p := F.ancestor_parent_of_ne hrx (Ne.symm hxr) hp
        have hpΦ : p ∈ Φ := by
          rw [hΦeq]
          refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hrp, fun hpR => ?_⟩
          exact (Finset.mem_sdiff.mp (hΦeq ▸ hxΦ)).2
            (F.isForestFactor_downwards_closed ⟨R, hRne, hsib, rfl⟩ hpR (F.ancestor_of_parent hp))
        refine ⟨p, hpΦ, rfl, sp.reorgParent_eq_of_same_side π hadj hM (hsub hpΦ) (hsub hxΦ) hp⟩
    -- Hence `F'.Ancestor r x` for every `x ∈ Φ`!
    have hr_anc' : ∀ x ∈ Φ, (sp.reorgForest π).Ancestor r x := by
      intro x hxΦ
      induction hdx : F.depth x using Nat.strong_induction_on generalizing x with
      | ind d ih =>
        by_cases hxr : x = r
        · exact hxr ▸ (sp.reorgForest π).ancestor_refl r
        · obtain ⟨p, hpΦ, hpx, hpx'⟩ := hpar_in_Φ x hxΦ hxr
          have hdp : F.depth p < d := by have := F.depth_eq_succ_of_parent hpx; omega
          exact (sp.reorgForest π).ancestor_trans (ih (F.depth p) hdp p hpΦ rfl)
            ((sp.reorgForest π).ancestor_of_parent hpx')
    -- Property (2): for every `x ∈ Φ \ {s}`, every `F'`-child `c` of `x` belongs to `Φ`!
    have hch_in_Φ : ∀ x ∈ Φ, x ≠ s → ∀ c : ↥VG, (sp.reorgForest π).parent c = some x → c ∈ Φ := by
      intro x hxΦ hxs c hpc'
      -- First note every `F`-child of `x` belongs to `Φ`.
      have hFch_Φ : ∀ d : ↥VG, F.parent d = some x → d ∈ Φ := by
        intro d hpd
        rw [hΦeq]
        refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr
          (F.ancestor_trans ((F.mem_subtree_iff).mp (Finset.mem_sdiff.mp (hΦeq ▸ hxΦ)).1)
            (F.ancestor_of_parent hpd)), fun hdR => ?_⟩
        obtain ⟨a, haR, had⟩ := Finset.mem_biUnion.mp hdR
        by_cases hda : d = a
        · exact hxs (Option.some.inj (hpd.symm.trans (hda ▸ hparR a haR)))
        · have hax : F.Ancestor a x := F.ancestor_parent_of_ne ((F.mem_subtree_iff).mp had) (Ne.symm hda) hpd
          exact (Finset.mem_sdiff.mp (hΦeq ▸ hxΦ)).2
            (Finset.mem_biUnion.mpr ⟨a, haR, (F.mem_subtree_iff).mpr hax⟩)
      -- Now show `F.parent c = some x`!
      change sp.reorgParent π c = some x at hpc'
      by_cases hcbot : c = sp.vbot
      · exfalso
        rw [hcbot, sp.reorgParent_vbot] at hpc'
        have hx_eq : x = sp.v (π sp.lastIdx) := (Option.some.inj hpc').symm
        -- Then `x = sp.v i` has `F`-child `sp.nextVert i ∈ Φ ⊆ M`!
        set i := π sp.lastIdx
        have hnext_Φ : sp.nextVert i ∈ Φ := hFch_Φ (sp.nextVert i) (hx_eq ▸ sp.parent_nextVert i)
        unfold nextVert at hnext_Φ
        split_ifs at hnext_Φ with hi1
        · -- `sp.v i` and `sp.v (i + 1)` are both in `M`, so `(π.symm (i+1)).1 = (π.symm i).1 + 1 = m`, impossible!
          have hxM : sp.v i ∈ M := hx_eq ▸ hsub hxΦ
          have hnextM : sp.v ⟨i.1 + 1, hi1⟩ ∈ M := hsub hnext_Φ
          have hcol : sep.color (sp.v i) = sep.color (sp.v ⟨i.1 + 1, hi1⟩) := by
            rcases hM with rfl | rfl
            · rw [sep.color_eq_true_iff.mpr hxM, sep.color_eq_true_iff.mpr hnextM]
            · rw [(sep.color_eq_false_iff_mem_W (Finset.mem_union_right _ hxM)).mpr hxM,
                (sep.color_eq_false_iff_mem_W (Finset.mem_union_right _ hnextM)).mpr hnextM]
          have hsucc := hadj i hi1 hcol
          have hi_last : (π.symm i).1 = sp.m - 1 := by simp [i, lastIdx]
          have : (π.symm ⟨i.1 + 1, hi1⟩).1 < sp.m := (π.symm _).2
          omega
        · have hm := sp.hm
          have hi2 := i.2
          have hi_last : i = sp.lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
          have hxM : sp.v sp.lastIdx ∈ M := hi_last ▸ hx_eq ▸ hsub hxΦ
          have hbotM : sp.vbot ∈ M := hsub hnext_Φ
          rcases hM with rfl | rfl
          · exact sp.bot_diff_color.1 hxM hbotM
          · exact sp.bot_diff_color.2 hxM hbotM
      · by_cases hcv : ∃ j : Fin sp.m, c = sp.v j
        · obtain ⟨j, rfl⟩ := hcv
          set k := π.symm j
          have hj_eq : j = π k := (Equiv.apply_symm_apply π j).symm
          rw [hj_eq] at hpc' ⊢
          by_cases hk0 : k.1 = 0
          · exfalso
            have hk_eq : k = ⟨0, sp.hm⟩ := Fin.ext hk0
            rw [hk_eq, sp.reorgParent_v_zero] at hpc'
            have hv0_Φ : sp.v ⟨0, sp.hm⟩ ∈ Φ := hFch_Φ _ hpc'
            have hxM : x ∈ M := hsub hxΦ
            have hv0M : sp.v ⟨0, sp.hm⟩ ∈ M := hsub hv0_Φ
            rcases hM with rfl | rfl
            · exact (sp.top_diff_color x hpc').1 hv0M hxM
            · exact (sp.top_diff_color x hpc').2 hv0M hxM
          · have hk2 := k.2
            have hk_eq : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hk_eq, sp.reorgParent_v_succ π ⟨k.1 - 1, by omega⟩ (by dsimp only; omega)] at hpc'
            have hx_eq : x = sp.v (π ⟨k.1 - 1, by omega⟩) := (Option.some.inj hpc').symm
            set i := π ⟨k.1 - 1, by omega⟩
            have hnext_Φ : sp.nextVert i ∈ Φ := hFch_Φ (sp.nextVert i) (hx_eq ▸ sp.parent_nextVert i)
            unfold nextVert at hnext_Φ
            split_ifs at hnext_Φ with hi1
            · -- `sp.v i` and `sp.v (i+1)` are both in `M`, so `π ⟨k, _⟩ = ⟨i+1, hi1⟩`!
              have hxM : sp.v i ∈ M := hx_eq ▸ hsub hxΦ
              have hnextM : sp.v ⟨i.1 + 1, hi1⟩ ∈ M := hsub hnext_Φ
              have hcol : sep.color (sp.v i) = sep.color (sp.v ⟨i.1 + 1, hi1⟩) := by
                rcases hM with rfl | rfl
                · rw [sep.color_eq_true_iff.mpr hxM, sep.color_eq_true_iff.mpr hnextM]
                · rw [(sep.color_eq_false_iff_mem_W (Finset.mem_union_right _ hxM)).mpr hxM,
                    (sep.color_eq_false_iff_mem_W (Finset.mem_union_right _ hnextM)).mpr hnextM]
              have hsucc := hadj i hi1 hcol
              have hi_idx : (π.symm i).1 = k.1 - 1 := by simp [i]
              have hk_symm : π.symm ⟨i.1 + 1, hi1⟩ = ⟨(k.1 - 1) + 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have heq_v : π ⟨(k.1 - 1) + 1, by omega⟩ = ⟨i.1 + 1, hi1⟩ := by
                rw [← hk_symm, Equiv.apply_symm_apply]
              rw [hk_eq, heq_v]
              exact hnext_Φ
            · exfalso
              have hm := sp.hm
              have hi2 := i.2
              have hi_last : i = sp.lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
              have hxM : sp.v sp.lastIdx ∈ M := hi_last ▸ hx_eq ▸ hsub hxΦ
              have hbotM : sp.vbot ∈ M := hsub hnext_Φ
              rcases hM with rfl | rfl
              · exact sp.bot_diff_color.1 hxM hbotM
              · exact sp.bot_diff_color.2 hxM hbotM
        · push Not at hcv
          rw [sp.reorgParent_other π hcbot hcv] at hpc'
          exact hFch_Φ c hpc'
    -- Define `R' := (sp.reorgForest π).children s \ Φ`.
    let R' : Finset ↥VG := (sp.reorgForest π).children s \ Φ
    have hR'_eq : Φ = (sp.reorgForest π).subtree r \ R'.biUnion (sp.reorgForest π).subtree := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, RootedForest.mem_subtree_iff, R',
        RootedForest.mem_children_iff]
      constructor
      · intro hxΦ
        refine ⟨hr_anc' x hxΦ, ?_⟩
        rintro ⟨c, ⟨hcs', hcnotΦ⟩, hcx'⟩
        -- Walk up in `F'` from `x ∈ Φ`: every step stays in `Φ` until hitting `r`, so `F'.Ancestor c r`,
        -- contradicting `F'.Ancestor r s` and `F'.parent c = some s`!
        have hcr' : (sp.reorgForest π).Ancestor c r := by
          rcases hcx' with ⟨n, hn⟩
          induction n generalizing x with
          | zero => exact absurd ((Option.some.inj hn) ▸ hxΦ) hcnotΦ
          | succ m ih =>
            by_cases hxr : x = r
            · exact hxr ▸ ⟨m + 1, hn⟩
            · obtain ⟨p, hpΦ, _, hpx'⟩ := hpar_in_Φ x hxΦ hxr
              rw [Function.iterate_succ_apply] at hn
              change (sp.reorgForest π).step^[m] ((sp.reorgForest π).parent x) = some c at hn
              rw [hpx'] at hn
              exact ih p hpΦ hn
        have hsr' : (sp.reorgForest π).Ancestor s r :=
          (sp.reorgForest π).ancestor_trans ((sp.reorgForest π).ancestor_of_parent hcs') hcr'
        have hrs' : (sp.reorgForest π).Ancestor r s := hr_anc' s hsΦ
        have heq_sr : s = r := (sp.reorgForest π).ancestor_antisymm hsr' hrs'
        have h1 := (sp.reorgForest π).depth_eq_succ_of_parent hcs'
        have h2 := (sp.reorgForest π).depth_le_of_ancestor hcr'
        rw [heq_sr] at h1; omega
      · rintro ⟨hrx', hnotR'⟩
        by_contra hxnotΦ
        -- Walk up from `x ∉ Φ` to `r ∈ Φ` in `F'`: first step into `Φ` must land at `s`!
        rcases hrx' with ⟨n, hn⟩
        induction n generalizing x with
        | zero => exact hxnotΦ ((Option.some.inj hn).symm ▸ hrΦ)
        | succ m ih =>
          rw [Function.iterate_succ_apply] at hn
          change (sp.reorgForest π).step^[m] ((sp.reorgForest π).parent x) = some r at hn
          cases hpx' : (sp.reorgForest π).parent x with
          | none => rw [hpx', (sp.reorgForest π).step_iterate_none] at hn; cases hn
          | some p =>
            rw [hpx'] at hn
            by_cases hpΦ : p ∈ Φ
            · by_cases hps : p = s
              · subst hps
                exact hnotR' ⟨x, ⟨hpx', hxnotΦ⟩, (sp.reorgForest π).ancestor_refl x⟩
              · exact hxnotΦ (hch_in_Φ p hpΦ hps x hpx')
            · exact ih p (fun ⟨c, hc, hcp⟩ => hnotR' ⟨c, hc,
                (sp.reorgForest π).ancestor_trans hcp ((sp.reorgForest π).ancestor_of_parent hpx')⟩) hpΦ hn
    -- Check `R'.Nonempty`: if `R' = ∅`, then `Φ = (sp.reorgForest π).subtree r`, which is a forest factor!
    rw [hR'_eq]
    by_cases hR'ne : R'.Nonempty
    · right
      refine ⟨r, R', hR'ne, ?_, ?_, rfl⟩
      · intro a ha b hb
        rw [((sp.reorgForest π).mem_children_iff).mp (Finset.mem_sdiff.mp ha).1,
          ((sp.reorgForest π).mem_children_iff).mp (Finset.mem_sdiff.mp hb).1]
      · intro a ha
        have has' := ((sp.reorgForest π).mem_children_iff).mp (Finset.mem_sdiff.mp ha).1
        have hrs' : (sp.reorgForest π).Ancestor r s := hr_anc' s hsΦ
        refine ⟨(sp.reorgForest π).ancestor_trans hrs' ((sp.reorgForest π).ancestor_of_parent has'), fun hEq => ?_⟩
        have h1 := (sp.reorgForest π).depth_le_of_ancestor hrs'
        have h2 := (sp.reorgForest π).depth_eq_succ_of_parent has'
        rw [← hEq] at h2; omega
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hR'ne
      rw [hR'ne, Finset.biUnion_empty, Finset.sdiff_empty]
      exact (sp.reorgForest π).isForestFactor_subtree r

/-! ## Disjointness invariance: reorganizing `sp` preserves any disjoint `InteriorSpine` -/

/-- If another interior spine `sp₂` is disjoint from `sp.body` (and its `vbot` is also not in
`sp.body` and `sp₂.vbot ≠ sp.vbot`, or more generally `sp₂.body` and `sp.body` are disjoint and
`sp₂`'s vertices are disjoint from `sp.body ∪ {sp.vbot}`), then `sp₂` remains a valid
`InteriorSpine` in `reorgForest sp π` with the exact same `slice` and `body`! -/
def transportDisjoint (sp₁ sp₂ : InteriorSpine sep F) (π : Equiv.Perm (Fin sp₁.m))
    (hdisj_v : ∀ j : Fin sp₂.m, sp₂.v j ∉ sp₁.body ∧ sp₂.v j ≠ sp₁.vbot)
    (hvbot_not : sp₂.vbot ∉ sp₁.body ∧ sp₂.vbot ≠ sp₁.vbot)
    (hdisj_body : Disjoint sp₁.body sp₂.body) :
    InteriorSpine sep (sp₁.reorgForest π) where
  m := sp₂.m
  hm := sp₂.hm
  v := sp₂.v
  vbot := sp₂.vbot
  v_parent_succ := fun i hi => by
    have hnotbot : sp₂.v ⟨i.1 + 1, hi⟩ ≠ sp₁.vbot := (hdisj_v ⟨i.1 + 1, hi⟩).2
    have hnotv : ∀ r : Fin sp₁.m, sp₂.v ⟨i.1 + 1, hi⟩ ≠ sp₁.v r := fun r hEq =>
      (hdisj_v ⟨i.1 + 1, hi⟩).1 (hEq ▸ sp₁.mem_body_iff.mpr ⟨r, sp₁.v_mem_slice r⟩)
    change sp₁.reorgParent π _ = _
    rw [sp₁.reorgParent_other π hnotbot hnotv]
    exact sp₂.v_parent_succ i hi
  vbot_parent := by
    have hnotv : ∀ r : Fin sp₁.m, sp₂.vbot ≠ sp₁.v r := fun r hEq =>
      hvbot_not.1 (hEq ▸ sp₁.mem_body_iff.mpr ⟨r, sp₁.v_mem_slice r⟩)
    change sp₁.reorgParent π _ = _
    rw [sp₁.reorgParent_other π hvbot_not.2 hnotv]
    exact sp₂.vbot_parent
  v_in_UW := sp₂.v_in_UW
  offSpine_same_color := fun i c hc' hne d hd' => by
    have hc_notv : ∀ r : Fin sp₁.m, c ≠ sp₁.v r := by
      intro r hEq
      subst hEq
      change sp₁.reorgParent π (sp₁.v r) = some (sp₂.v i) at hc'
      set k := π.symm r
      have hr_eq : r = π k := (Equiv.apply_symm_apply π r).symm
      rw [hr_eq] at hc'
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = ⟨0, sp₁.hm⟩ := Fin.ext hk0
        rw [hk_eq, sp₁.reorgParent_v_zero] at hc'
        by_cases hnext : sp₁.v ⟨0, sp₁.hm⟩ = sp₂.nextVert i
        · -- `sp₁.v 0 = sp₂.nextVert i`, so either `sp₁.v 0 = sp₂.v (i+1)` or `sp₁.v 0 = sp₂.vbot`,
          -- both contradicting `hdisj_v` / `hvbot_not`!
          unfold nextVert at hnext
          split_ifs at hnext with hi1
          · exact (hdisj_v ⟨i.1 + 1, hi1⟩).1 (hnext ▸ sp₁.mem_body_iff.mpr ⟨_, sp₁.v_mem_slice _⟩)
          · exact hvbot_not.1 (hnext ▸ sp₁.mem_body_iff.mpr ⟨_, sp₁.v_mem_slice _⟩)
        · -- `sp₁.v 0` is an off-spine child of `sp₂.v i`, so `sp₁.v 0 ∈ sp₂.slice i ⊆ sp₂.body`!
          have hmem2 : sp₁.v ⟨0, sp₁.hm⟩ ∈ sp₂.body :=
            sp₂.mem_body_iff.mpr ⟨i, sp₂.mem_slice_iff.mpr
              (Or.inr ⟨sp₁.v ⟨0, sp₁.hm⟩, (F.mem_children_iff).mpr hc', hnext, F.ancestor_refl _⟩)⟩
          exact Finset.disjoint_left.mp hdisj_body
            (sp₁.mem_body_iff.mpr ⟨_, sp₁.v_mem_slice _⟩) hmem2
      · have hk2 := k.2
        have hk_eq : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hk_eq, sp₁.reorgParent_v_succ π ⟨k.1 - 1, by omega⟩ (by dsimp only; omega)] at hc'
        have hEq2 : sp₂.v i = sp₁.v (π ⟨k.1 - 1, by omega⟩) := (Option.some.inj hc').symm
        exact (hdisj_v i).1 (hEq2 ▸ sp₁.mem_body_iff.mpr ⟨_, sp₁.v_mem_slice _⟩)
    have hc_notbot : c ≠ sp₁.vbot := by
      intro hEq
      subst hEq
      change sp₁.reorgParent π sp₁.vbot = some (sp₂.v i) at hc'
      rw [sp₁.reorgParent_vbot] at hc'
      have hEq2 : sp₂.v i = sp₁.v (π sp₁.lastIdx) := (Option.some.inj hc').symm
      exact (hdisj_v i).1 (hEq2 ▸ sp₁.mem_body_iff.mpr ⟨_, sp₁.v_mem_slice _⟩)
    have hcF : F.parent c = some (sp₂.v i) := by
      change sp₁.reorgParent π c = some (sp₂.v i) at hc'
      rwa [sp₁.reorgParent_other π hc_notbot hc_notv] at hc'
    have hsub_c : (sp₁.reorgForest π).subtree c = F.subtree c :=
      sp₁.reorgForest_subtree_eq_of_not_spine π hc_notv
    exact sp₂.offSpine_same_color i c hcF hne d (hsub_c ▸ hd')
  not_important := fun i a ha ha1 ha2 => by
    rw [sp₁.reorgForest_inducedAdhesion_eq_of_not_body π (hdisj_v i).1] at ha1
    have hnot_next : (if hi : i.1 + 1 < sp₂.m then sp₂.v ⟨i.1 + 1, hi⟩ else sp₂.vbot) ∉ sp₁.body := by
      split_ifs with hi
      · exact (hdisj_v ⟨i.1 + 1, hi⟩).1
      · exact hvbot_not.1
    rw [sp₁.reorgForest_inducedAdhesion_eq_of_not_body π hnot_next] at ha2
    exact sp₂.not_important i a ha ha1 ha2
  top_diff_color := fun p hp' => by
    have hnotv : ∀ r : Fin sp₁.m, sp₂.v ⟨0, sp₂.hm⟩ ≠ sp₁.v r := fun r hEq =>
      (hdisj_v ⟨0, sp₂.hm⟩).1 (hEq ▸ sp₁.mem_body_iff.mpr ⟨r, sp₁.v_mem_slice r⟩)
    change sp₁.reorgParent π _ = some p at hp'
    rw [sp₁.reorgParent_other π (hdisj_v ⟨0, sp₂.hm⟩).2 hnotv] at hp'
    exact sp₂.top_diff_color p hp'
  bot_diff_color := sp₂.bot_diff_color

lemma transportDisjoint_body (sp₁ sp₂ : InteriorSpine sep F) (π : Equiv.Perm (Fin sp₁.m))
    (hdisj_v : ∀ j : Fin sp₂.m, sp₂.v j ∉ sp₁.body ∧ sp₂.v j ≠ sp₁.vbot)
    (hvbot_not : sp₂.vbot ∉ sp₁.body ∧ sp₂.vbot ≠ sp₁.vbot)
    (hdisj_body : Disjoint sp₁.body sp₂.body) :
    (sp₁.transportDisjoint sp₂ π hdisj_v hvbot_not hdisj_body).body = sp₂.body := by
  unfold body
  have h1 : (sp₁.reorgForest π).subtree (sp₂.v ⟨0, sp₂.hm⟩) = F.subtree (sp₂.v ⟨0, sp₂.hm⟩) :=
    sp₁.reorgForest_subtree_eq_of_not_spine π (fun r hEq =>
      (hdisj_v ⟨0, sp₂.hm⟩).1 (hEq ▸ sp₁.mem_body_iff.mpr ⟨r, sp₁.v_mem_slice r⟩))
  have h2 : (sp₁.reorgForest π).subtree sp₂.vbot = F.subtree sp₂.vbot :=
    sp₁.reorgForest_subtree_eq_of_not_spine π (fun r hEq =>
      hvbot_not.1 (hEq ▸ sp₁.mem_body_iff.mpr ⟨r, sp₁.v_mem_slice r⟩))
  exact by change (sp₁.reorgForest π).subtree (sp₂.v ⟨0, sp₂.hm⟩) \ (sp₁.reorgForest π).subtree sp₂.vbot = _; rw [h1, h2]

/-! ## Complete single-subpath reorganization theorem -/

/-- Reorganizing a single interior regular subpath `sp` via `lemma_7_1_perm` yields a reduced
elimination forest `F'` of width at most `ℓ`, preserving all monochromatic `U`/`W`-factors,
partitioning `sp.body ∩ sep.U` into at most `(5 * ℓ + 3) / 2` `U`-factors in `F'`, and leaving
every disjoint `InteriorSpine` intact. -/
theorem reorgStep_exists (hF : IsEliminationForest G VG F) (hred : IsReduced G VG F)
    {ℓ : ℕ} (hw : EliminationForestWidthAtMost G VG F ℓ) :
    ∃ (π : Equiv.Perm (Fin sp.m)),
      IsEliminationForest G VG (sp.reorgForest π) ∧
      IsReduced G VG (sp.reorgForest π) ∧
      EliminationForestWidthAtMost G VG (sp.reorgForest π) ℓ ∧
      (∀ (M Φ : Finset ↥VG), (M = sep.U ∨ M = sep.W) → F.IsFactor Φ → Φ ⊆ M →
        (sp.reorgForest π).IsFactor Φ) ∧
      (∃ (r : ℕ) (Φ : Fin r → Finset ↥VG),
        r ≤ (5 * ℓ + 3) / 2 ∧
        (∀ i : Fin r, (sp.reorgForest π).IsFactor (Φ i)) ∧
        (∀ i : Fin r, Φ i ⊆ sp.body ∩ sep.U) ∧
        sp.body ∩ sep.U ⊆ Finset.univ.biUnion Φ) := by
  have ⟨hpmax_b, hpmin_b⟩ := sp.claim_7_21 hred hw
  let a : ℕ := ℓ + 1 - (inducedAdhesion G VG F (sp.v ⟨0, sp.hm⟩)).card
  obtain ⟨π, rs', halt', hne', hitems, hids, hcnt, hmono, hadj, hpmax_le⟩ :=
    lemma_7_1_perm (fun i => sep.color (sp.v i)) sp.word hpmax_b hpmin_b
  refine ⟨π, sp.claim_7_22 hF π hmono, sp.claim_7_23 hred π hmono,
    sp.claim_7_24 hred hw π hmono hpmax_le,
    fun M Φ hM hΦ hsub => sp.reorgForest_preserves_mono_factor π hmono hadj hM hΦ hsub, ?_⟩
  -- Build one context factor per red run `r ∈ rs'`!
  let redRuns := rs'.filter fun r => r.color == true
  have hred_len : redRuns.length ≤ (5 * ℓ + 3) / 2 := by
    have h1 := hcnt true
    change redRuns.length ≤ a / 2 + 2 * ℓ + 1 at h1
    have ha_le : a ≤ ℓ + 1 := Nat.sub_le _ _
    omega
  -- Map each run `r ∈ rs'` to the union of `sp.slice i` for `(i, _) ∈ r.items`.
  -- Show each run's `r.ids` is a contiguous nonempty interval `[lo, hi]` in `π`-order!
  have hrun_interval : ∀ r ∈ rs', ∃ (lo hi : Fin sp.m), lo ≤ hi ∧
      (∀ k : Fin sp.m, π k ∈ r.ids ↔ lo ≤ k ∧ k ≤ hi) := by
    intro r hr
    rcases List.append_of_mem hr with ⟨pre, suf, hrs'⟩
    have hids_split : (List.finRange sp.m).map π = runsIds pre ++ r.ids ++ runsIds suf := by
      rw [← hids, hrs', runsIds_append]
      simp [runsIds, List.append_assoc]
    have hr_pos : 0 < r.ids.length := by
      simp only [ColorRun.ids, List.length_map]
      exact List.length_pos_of_ne_nil (hne' r hr)
    have hlen_tot : (runsIds pre).length + r.ids.length + (runsIds suf).length = sp.m := by
      have := congrArg List.length hids_split
      simp only [List.length_map, List.length_finRange, List.length_append] at this
      exact this.symm
    let lo : Fin sp.m := ⟨(runsIds pre).length, by omega⟩
    let hi : Fin sp.m := ⟨(runsIds pre).length + r.ids.length - 1, by omega⟩
    refine ⟨lo, hi, by change lo.1 ≤ hi.1; dsimp only [lo, hi]; omega, fun k => ?_⟩
    constructor
    · intro hk_mem
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hk_mem
      have hidx : (runsIds pre).length + j < sp.m := by omega
      have heq_pi : π ⟨(runsIds pre).length + j, hidx⟩ = π k := by
        have h1 := congrArg (fun l => l[(runsIds pre).length + j]?) hids_split
        have hL : ((List.finRange sp.m).map π)[(runsIds pre).length + j]? =
            some (π ⟨(runsIds pre).length + j, hidx⟩) := by simp [hidx]
        have hR : (runsIds pre ++ r.ids ++ runsIds suf)[(runsIds pre).length + j]? = some r.ids[j] := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
          simp [hj]
        rw [hL, hR, hget] at h1
        exact Option.some.inj h1
      have hk_val : k = ⟨(runsIds pre).length + j, hidx⟩ := (π.injective heq_pi).symm
      rw [hk_val]
      exact ⟨by change lo.1 ≤ (runsIds pre).length + j; dsimp only [lo]; omega,
        by change (runsIds pre).length + j ≤ hi.1; dsimp only [hi]; omega⟩
    · rintro ⟨hlo, hhi⟩
      have hj : k.1 - (runsIds pre).length < r.ids.length := by
        change lo.1 ≤ k.1 at hlo; change k.1 ≤ hi.1 at hhi; dsimp only [lo, hi] at hlo hhi; omega
      have h1 := congrArg (fun l => l[k.1]?) hids_split
      have hL : ((List.finRange sp.m).map π)[k.1]? = some (π k) := by simp
      have hR : (runsIds pre ++ r.ids ++ runsIds suf)[k.1]? = some r.ids[k.1 - (runsIds pre).length] := by
        change lo.1 ≤ k.1 at hlo; change k.1 ≤ hi.1 at hhi; dsimp only [lo, hi] at hlo hhi
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
        simp [hj]
      rw [hL, hR] at h1
      rw [Option.some.inj h1]
      exact List.getElem_mem hj
  let runSet (r : ColorRun (Fin sp.m)) : Finset ↥VG :=
    (Finset.univ.filter fun i : Fin sp.m => i ∈ r.ids).biUnion sp.slice
  refine ⟨redRuns.length, fun idx => runSet (redRuns[idx.1]'idx.2), hred_len, ?_, ?_, ?_⟩
  · intro idx
    have hr_mem : redRuns[idx.1]'idx.2 ∈ rs' := (List.mem_filter.mp (List.getElem_mem idx.2)).1
    obtain ⟨lo, hi, hle, hiff⟩ := hrun_interval _ hr_mem
    have heq : runSet (redRuns[idx.1]'idx.2) =
        (Finset.univ.filter fun k : Fin sp.m => lo ≤ k ∧ k ≤ hi).biUnion fun k => sp.slice (π k) := by
      ext x
      simp only [runSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi_mem, hxi⟩
        refine ⟨π.symm i, (hiff (π.symm i)).mp (by simpa using hi_mem), by simpa using hxi⟩
      · rintro ⟨k, hk, hxk⟩
        exact ⟨π k, (hiff k).mpr hk, hxk⟩
    change (sp.reorgForest π).IsFactor (runSet (redRuns[idx.1]'idx.2))
    rw [heq]
    exact Or.inr (sp.reorgForest_isContextFactor_interval π hle)
  · intro idx x hx
    have hfilt := List.mem_filter.mp (List.getElem_mem idx.2)
    have hr_mem : redRuns[idx.1]'idx.2 ∈ rs' := hfilt.1
    have hr_col : (redRuns[idx.1]'idx.2).color = true := by simpa using hfilt.2
    obtain ⟨i, hi_mem, hxi⟩ := Finset.mem_biUnion.mp hx
    have hi_ids : i ∈ (redRuns[idx.1]'idx.2).ids := (Finset.mem_filter.mp hi_mem).2
    rcases List.mem_map.mp hi_ids with ⟨p, hp, rfl⟩
    have hp_col : sep.color (sp.v p.1) = true := (hitems _ hr_mem p hp).1.trans hr_col
    have hx_col : sep.color x = true := (sp.slice_mono hxi).2.trans hp_col
    exact Finset.mem_inter.mpr ⟨sp.mem_body_iff.mpr ⟨p.1, hxi⟩, sep.color_eq_true_iff.mp hx_col⟩
  · intro x hx
    obtain ⟨hxbody, hxU⟩ := Finset.mem_inter.mp hx
    obtain ⟨i, hxi⟩ := sp.mem_body_iff.mp hxbody
    have hi_col : sep.color (sp.v i) = true :=
      (sp.slice_mono hxi).2.symm.trans (sep.color_eq_true_iff.mpr hxU)
    have hi_in_ids : i ∈ runsIds rs' := by
      rw [hids]
      exact List.mem_map.mpr ⟨π.symm i, List.mem_finRange _, Equiv.apply_symm_apply π i⟩
    rcases List.mem_flatMap.mp hi_in_ids with ⟨r, hr_mem, hi_r⟩
    rcases List.mem_map.mp hi_r with ⟨p, hp, rfl⟩
    have hr_col : r.color = true := (hitems r hr_mem p hp).1.symm.trans hi_col
    have hr_red : r ∈ redRuns := List.mem_filter.mpr ⟨hr_mem, by simp [hr_col]⟩
    obtain ⟨idx, hidx, hr_eq⟩ := List.mem_iff_getElem.mp hr_red
    refine Finset.mem_biUnion.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, ?_⟩
    rw [hr_eq]
    exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_r⟩, hxi⟩

end InteriorSpine

end MinorDecomp.Dyn
