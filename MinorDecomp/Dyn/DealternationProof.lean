module

public import MinorDecomp.Dyn.LocalDealternation
import MinorDecomp.Wram.FastArithHook

/-!
# Proof of the Dealternation Lemma (`[BP22, Lemma 3.7]` / `[Dyn2023, Lemma 4.3]`)

This file completes the proof of the **Dealternation Lemma** (`bp22_lemma_3_7`) of
Bojańczyk and Pilipczuk, *Optimizing tree decompositions in MSO* (LMCS Vol. 18(1), 2022, paper 26;
`arXiv:1701.06937v5`, Lemma 3.7 and Section 7.4), cited as `[Dyn2023, Lemma 4.3]`
(`arXiv:2304.01744v1`):

* `component_subset_of_ancestor` and `component_disjoint_of_incomparable`: for any rooted tree
  decomposition `D` of `(G, VG)`, `cmp(y) ⊆ cmp(x)` whenever `x` is an ancestor of `y`, and
  `cmp(y)` is disjoint from `cmp(x) ∪ adh(x)` whenever `x` and `y` are incomparable in `D.tree`.
* `componentSep`: the separation `(cmp(t), adh(t), VG \ (cmp(t) ∪ adh(t)))` lifted to `↥VG`,
  with separator size `|adh(t)| ≤ ℓ + 1`.
* `bp22_lemma_3_7` (with explicit constant `C = 8`):
  bottom-up induction over downward-closed subsets `P ⊆ Fin m` starting from a reduced
  optimum-width elimination forest (`lemma_7_8`) and applying `lemma_7_13` at a minimum-depth node
  `x ∈ P` at each step.
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Lifting vertex subsets to `↥VG` -/

/-- Lift a vertex subset `S : Finset ℕ` into `Finset ↥VG` by filtering for membership in `S`. -/
private def liftSubset (VG S : Finset ℕ) : Finset ↥VG :=
  Finset.univ.filter fun v : ↥VG => v.1 ∈ S

private lemma mem_liftSubset_iff {VG S : Finset ℕ} {v : ↥VG} :
    v ∈ liftSubset VG S ↔ v.1 ∈ S := by
  simp [liftSubset]

private lemma image_val_liftSubset {VG S : Finset ℕ} (hS : S ⊆ VG) :
    (liftSubset VG S).image Subtype.val = S := by
  ext x
  simp only [Finset.mem_image, mem_liftSubset_iff]
  constructor
  · rintro ⟨⟨a, _⟩, haS, rfl⟩
    exact haS
  · intro hxS
    exact ⟨⟨x, hS hxS⟩, hxS, rfl⟩

private lemma card_liftSubset_eq {VG S : Finset ℕ} (hS : S ⊆ VG) :
    (liftSubset VG S).card = S.card := by
  rw [← Finset.card_image_of_injective (liftSubset VG S) Subtype.val_injective,
    image_val_liftSubset hS]

private lemma liftSubset_mono {VG S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    liftSubset VG S₁ ⊆ liftSubset VG S₂ := fun _ hv =>
  mem_liftSubset_iff.mpr (h (mem_liftSubset_iff.mp hv))

private lemma liftSubset_disjoint {VG S₁ S₂ : Finset ℕ} (h : Disjoint S₁ S₂) :
    Disjoint (liftSubset VG S₁) (liftSubset VG S₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact Finset.disjoint_left.mp h (mem_liftSubset_iff.mp hv₁) (mem_liftSubset_iff.mp hv₂)

/-! ## Nesting, disjointness, and separations of `RootedTD` components -/

section ComponentRelations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `x` is an ancestor of `y` in `D.tree`, then `D.component y ⊆ D.component x`. -/
lemma component_subset_of_ancestor {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {x y : V} (hxy : D.tree.Ancestor x y) :
    D.component y ⊆ D.component x := by
  intro v hv
  obtain ⟨⟨s, hys, hvs⟩, hvnot_y⟩ := (D.mem_component_iff).mp hv
  refine (D.mem_component_iff).mpr ⟨⟨s, D.tree.ancestor_trans hxy hys, hvs⟩, fun hvx => ?_⟩
  by_cases heq : x = y
  · exact hvnot_y (heq ▸ hvx)
  · cases hp : D.tree.parent x with
    | none =>
      have hroot : x = D.tree.root := D.tree.parent_eq_none_iff.mp hp
      rw [hroot, D.adhesion_root] at hvx
      exact Finset.notMem_empty v hvx
    | some p =>
      have hvp : v ∈ D.bag p := D.adhesion_subset_parent_bag hp hvx
      have hnot_yp : ¬ D.tree.Ancestor y p := by
        intro hyp
        have h1 := D.tree.depth_le_of_ancestor hxy
        have h2 := D.tree.depth_le_of_ancestor hyp
        have h3 := D.tree.depth_eq_succ_of_parent hp
        omega
      exact hvnot_y (D.mem_adhesion_of_in_and_out hD hys hvs hnot_yp hvp)

/-- If `x` and `y` are incomparable in `D.tree`, then `D.component y` is disjoint from
`D.component x ∪ D.adhesion x`. -/
lemma component_disjoint_of_incomparable {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {x y : V}
    (hnot_xy : ¬ D.tree.Ancestor x y) (hnot_yx : ¬ D.tree.Ancestor y x) :
    Disjoint (D.component y) (D.component x ∪ D.adhesion x) := by
  rw [Finset.disjoint_left]
  intro v hvy hvx
  rcases Finset.mem_union.mp hvx with hv_cmp | hv_adh
  · obtain ⟨⟨s, hxs, hvs⟩, _⟩ := (D.mem_component_iff).mp hv_cmp
    have hys : D.tree.Ancestor y s := D.ancestor_of_mem_component hD hvy hvs
    rcases D.tree.ancestor_total hxs hys with h | h
    · exact hnot_xy h
    · exact hnot_yx h
  · exact hnot_yx (D.ancestor_of_mem_component hD hvy (D.adhesion_subset_bag x hv_adh))

/-- The separation `(cmp(t), adh(t), VG \ (cmp(t) ∪ adh(t)))` of `(G, VG)` at node `t`. -/
private noncomputable def componentSep {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (t : V) : Separation G VG where
  U := liftSubset VG (D.component t)
  X := liftSubset VG (D.adhesion t)
  W := Finset.univ \ (liftSubset VG (D.component t) ∪ liftSubset VG (D.adhesion t))
  disj_UX := liftSubset_disjoint (D.disjoint_component_adhesion t)
  disj_UW := Finset.disjoint_of_subset_left Finset.subset_union_left Finset.disjoint_sdiff
  disj_XW := Finset.disjoint_of_subset_left Finset.subset_union_right Finset.disjoint_sdiff
  cover := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  no_edge := by
    intro u hu w hw
    have hu_cmp : u.1 ∈ D.component t := mem_liftSubset_iff.mp hu
    have hw_not : w.1 ∉ D.component t ∪ D.adhesion t := by
      intro hmem
      have hnot := (Finset.mem_sdiff.mp hw).2
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hnot (Finset.mem_union_left _ (mem_liftSubset_iff.mpr h1))
      · exact hnot (Finset.mem_union_right _ (mem_liftSubset_iff.mpr h2))
    exact D.component_separation hD t u.1 hu_cmp w.1 (Finset.mem_sdiff.mpr ⟨w.2, hw_not⟩)

end ComponentRelations

/-! ## Factor-count monotonicity under factor preservation -/

private lemma card_maxFactorization_le_of_preserves {V : Type*} [Fintype V] [DecidableEq V]
    {F F' : RootedForest V} {A : Finset V}
    (hpres : ∀ Φ : Finset V, F.IsFactor Φ → Φ ⊆ A → F'.IsFactor Φ) :
    (F'.maxFactorization A).card ≤ (F.maxFactorization A).card := by
  classical
  let M := F.maxFactorization A
  let L : List (Finset V) := M.toList
  have hL_len : L.length = M.card := Finset.length_toList M
  have hcard_le : (F'.maxFactorization A).card ≤ L.length := by
    apply F'.card_maxFactorization_le_of_cover (Φ := fun i : Fin L.length => L[i.1]'i.2)
    · intro i
      have hm := (F.mem_maxFactorization_iff).mp (Finset.mem_toList.mp (List.getElem_mem i.2))
      exact hpres _ hm.1 hm.2.1
    · intro i
      exact ((F.mem_maxFactorization_iff).mp (Finset.mem_toList.mp (List.getElem_mem i.2))).2.1
    · intro x hxA
      have hx_bi : x ∈ M.biUnion id := by rw [F.maxFactorization_biUnion]; exact hxA
      obtain ⟨Φ, hΦM, hxΦ⟩ := Finset.mem_biUnion.mp hx_bi
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hΦM)
      exact Finset.mem_biUnion.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, hxΦ⟩
  rwa [hL_len] at hcard_le

/-! ## Lemma 3.7 (`bp22_lemma_3_7`) -/

/-- Bottom-up induction over downward-closed node sets `P ⊆ Fin m` (`[BP22, §7.4]`). -/
private lemma dealternation_bottom_up {ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ} {m : ℕ}
    {D : RootedTD (Fin m)} (hD : D.IsRootedTD G VG) (hw : D.WidthAtMost ℓ) :
    ∀ (n : ℕ) (P : Finset (Fin m)), P.card = n →
      (∀ x ∈ P, ∀ y : Fin m, D.tree.Ancestor x y → y ∈ P) →
      ∃ F : RootedForest ↥VG,
        IsEliminationForest G VG F ∧
        IsReduced G VG F ∧
        (∀ k : ℕ, TreewidthAtMost G VG k → EliminationForestWidthAtMost G VG F k) ∧
        ∀ t ∈ P, (F.maxFactorization (liftSubset VG (D.component t))).card ≤ 8 * (ℓ + 1) ^ 3 := by
  intro n
  induction n with
  | zero =>
    intro P hPcard _
    obtain ⟨F, hF, hred, hopt⟩ := lemma_7_8 G VG
    have hPempty : P = ∅ := Finset.card_eq_zero.mp hPcard
    exact ⟨F, hF, hred, hopt, fun t ht => absurd (hPempty ▸ ht) (Finset.notMem_empty t)⟩
  | succ n ih =>
    intro P hPcard hdown
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    -- Pick a minimum-depth node `x ∈ P`: no other node of `P` can be an ancestor of `x`.
    obtain ⟨x, hxP, hxmin⟩ := Finset.exists_min_image P D.tree.depth hPne
    let P' : Finset (Fin m) := P.erase x
    have hnot_anc_x : ∀ y ∈ P', ¬ D.tree.Ancestor y x := by
      intro y hyP' hyx
      have hyP : y ∈ P := Finset.mem_of_mem_erase hyP'
      have hne : y ≠ x := Finset.ne_of_mem_erase hyP'
      have h1 : D.tree.depth x ≤ D.tree.depth y := hxmin y hyP
      have h2 : D.tree.depth y ≤ D.tree.depth x := D.tree.depth_le_of_ancestor hyx
      exact hne (D.tree.eq_of_ancestor_of_depth_eq hyx (by omega))
    have hP'_card : P'.card = n := by
      dsimp only [P']
      rw [Finset.card_erase_of_mem hxP, hPcard]
      rfl
    have hP'_down : ∀ y ∈ P', ∀ z : Fin m, D.tree.Ancestor y z → z ∈ P' := by
      intro y hyP' z hyz
      refine Finset.mem_erase.mpr ⟨fun hzx => hnot_anc_x y hyP' (hzx ▸ hyz),
        hdown y (Finset.mem_of_mem_erase hyP') z hyz⟩
    obtain ⟨F, hF, hred, hopt, hbound⟩ := ih P' hP'_card hP'_down
    -- Apply Local Dealternation (Lemma 7.13) at node `x`.
    let sep : Separation G VG := componentSep hD x
    have hX_card : sep.X.card ≤ ℓ + 1 := by
      have hadh_sub : D.adhesion x ⊆ VG :=
        Finset.Subset.trans (D.adhesion_subset_bag x) (hD.1 x)
      calc sep.X.card = (D.adhesion x).card := card_liftSubset_eq hadh_sub
        _ ≤ (D.bag x).card := Finset.card_le_card (D.adhesion_subset_bag x)
        _ ≤ ℓ + 1 := hw x
    have htw : TreewidthAtMost G VG ℓ := ⟨m, D, hD, hw⟩
    obtain ⟨F', hF', hred', hopt', hU_card, hpresU, hpresW⟩ :=
      lemma_7_13 sep hX_card htw hF hred hopt
    refine ⟨F', hF', hred', hopt', fun t htP => ?_⟩
    by_cases htx : t = x
    · exact htx ▸ hU_card
    · have htP' : t ∈ P' := Finset.mem_erase.mpr ⟨htx, htP⟩
      have hnot_tx : ¬ D.tree.Ancestor t x := hnot_anc_x t htP'
      by_cases hxt : D.tree.Ancestor x t
      · -- `cmp(t) ⊆ cmp(x) = sep.U`, preserved by `(LD2)`!
        have hsubU : liftSubset VG (D.component t) ⊆ sep.U :=
          liftSubset_mono (component_subset_of_ancestor hD hxt)
        exact le_trans
          (card_maxFactorization_le_of_preserves fun Φ hΦ hsub =>
            hpresU Φ hΦ (Finset.Subset.trans hsub hsubU))
          (hbound t htP')
      · -- `x` and `t` are incomparable, so `cmp(t) ⊆ sep.W`, preserved by `(LD3)`!
        have hdisj : Disjoint (D.component t) (D.component x ∪ D.adhesion x) :=
          component_disjoint_of_incomparable hD hxt hnot_tx
        have hsubW : liftSubset VG (D.component t) ⊆ sep.W := by
          intro v hv
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hUX => ?_⟩
          have hvt : v.1 ∈ D.component t := mem_liftSubset_iff.mp hv
          rcases Finset.mem_union.mp hUX with hvU | hvX
          · exact Finset.disjoint_left.mp hdisj hvt (Finset.mem_union_left _ (mem_liftSubset_iff.mp hvU))
          · exact Finset.disjoint_left.mp hdisj hvt (Finset.mem_union_right _ (mem_liftSubset_iff.mp hvX))
        exact le_trans
          (card_maxFactorization_le_of_preserves fun Φ hΦ hsub =>
            hpresW Φ hΦ (Finset.Subset.trans hsub hsubW))
          (hbound t htP')

/-- **Lemma 3.7** (`[BP22, §3 & §7]`, `lem:dealternation`) / **Lemma 4.3** (`[Dyn2023, §4.1]`):
for every rooted tree decomposition `D` of `(G, VG)` of width at most `ℓ`, there exists an
optimum-width elimination forest `F` of `(G, VG)` such that for every node `t`, `cmp_D(t)` is a
disjoint union of at most `8 * (ℓ + 1) ^ 3` factors of `F`. -/
theorem bp22_lemma_3_7 (ℓ : ℕ) (G : SimpleGraph ℕ) (VG : Finset ℕ) (m : ℕ)
    (D : RootedTD (Fin m)) (hD : D.IsRootedTD G VG) (hw : D.WidthAtMost ℓ) :
    ∃ F : RootedForest ↥VG,
      IsEliminationForest G VG F ∧
      (∀ k : ℕ, TreewidthAtMost G VG k → EliminationForestWidthAtMost G VG F k) ∧
      ∀ t : Fin m, ∃ (r : ℕ) (Φ : Fin r → Finset ↥VG),
        r ≤ 8 * (ℓ + 1) ^ 3 ∧
        (∀ i : Fin r, F.IsFactor (Φ i)) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (Φ i) (Φ j)) ∧
        (Finset.univ.biUnion Φ).image Subtype.val = D.component t := by
  classical
  obtain ⟨F, hF, _, hopt, hbound⟩ :=
    dealternation_bottom_up hD hw (Finset.univ : Finset (Fin m)).card Finset.univ rfl
      (fun _ _ _ _ => Finset.mem_univ _)
  refine ⟨F, hF, hopt, fun t => ?_⟩
  let U : Finset ↥VG := liftSubset VG (D.component t)
  let M : Finset (Finset ↥VG) := F.maxFactorization U
  let L : List (Finset ↥VG) := M.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList M
  have hL_len : L.length ≤ 8 * (ℓ + 1) ^ 3 := by
    rw [Finset.length_toList]
    exact hbound t (Finset.mem_univ t)
  refine ⟨L.length, fun i => L[i.1]'i.2, hL_len, ?_, ?_, ?_⟩
  · intro i
    exact ((F.mem_maxFactorization_iff).mp (Finset.mem_toList.mp (List.getElem_mem i.2))).1
  · intro i j hij
    have hiM : L[i.1]'i.2 ∈ M := Finset.mem_toList.mp (List.getElem_mem i.2)
    have hjM : L[j.1]'j.2 ∈ M := Finset.mem_toList.mp (List.getElem_mem j.2)
    have hne : L[i.1]'i.2 ≠ L[j.1]'j.2 := fun hEq =>
      hij (Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hEq))
    exact F.maxFactorization_disjoint hiM hjM hne
  · have hbi : Finset.univ.biUnion (fun i : Fin L.length => L[i.1]'i.2) = U := by
      rw [← F.maxFactorization_biUnion U]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
      constructor
      · rintro ⟨i, hxi⟩
        exact ⟨L[i.1]'i.2, Finset.mem_toList.mp (List.getElem_mem i.2), hxi⟩
      · rintro ⟨Φ, hΦM, hxΦ⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hΦM)
        exact ⟨⟨idx, hidx⟩, hxΦ⟩
    rw [hbi]
    exact image_val_liftSubset (D.component_subset_of_isRootedTD hD t)

end MinorDecomp.Dyn
