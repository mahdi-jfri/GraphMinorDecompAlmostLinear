module

public import MinorDecomp.Dyn.Dealternation
import MinorDecomp.Wram.FastArithHook

/-!
# Reduced elimination forests (`[BP22, §7.3]`)

This file formalizes Section 7.3 of Bojańczyk and Pilipczuk, *Optimizing tree decompositions in
MSO* (LMCS 18(1:26), 2022):

* `inducedAdhesion G VG F v`: the adhesion `inducedBag G VG F v \ {v.1}` of node `v` in the tree
  decomposition induced by elimination forest `F`, with `card_inducedBag_eq` and
  `card_inducedAdhesion_le`.
* **Lemma 3.6 / 7.6** (`exists_eliminationForest_of_rootedTD`): converting any
  rooted tree decomposition of width `≤ k` into an elimination forest of width `≤ k`, and existence
  of an optimum-width elimination forest (`exists_opt_eliminationForest`).
* **Definition 7.7** (`IsReduced`): every parent has a neighbor among the descendants of each of
  its children.
* **Lemma 7.8** (`lemma_7_8`, `exists_reduced_opt_eliminationForest`): every graph admits a
  reduced elimination forest of optimum width (proved by strong induction on `∑ v, F.depth v`).
* **Lemma 7.9** (`lemma_7_9`): in a reduced elimination forest `F`, every tree factor `F.subtree r`
  induces a connected subgraph of `G` (cannot be split into two nonempty parts with no edges
  between them).
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Induced adhesion of an elimination forest -/

/-- The adhesion of `v` in the tree decomposition induced by `F`: all strict ancestors of `v` in
`F` that have a neighbor in `F.subtree v` (`[BP22, §3 & §7.5]`). -/
noncomputable def inducedAdhesion (G : SimpleGraph ℕ) (VG : Finset ℕ)
    (F : RootedForest ↥VG) (v : ↥VG) : Finset ℕ :=
  inducedBag G VG F v \ {v.1}

lemma mem_inducedAdhesion_iff {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {F : RootedForest ↥VG} {v : ↥VG} {a : ℕ} :
    a ∈ inducedAdhesion G VG F v ↔
      ∃ (ha : a ∈ VG), F.Ancestor ⟨a, ha⟩ v ∧ a ≠ v.1 ∧
        ∃ d : ↥VG, F.Ancestor v d ∧ G.Adj a d.1 := by
  simp only [inducedAdhesion, Finset.mem_sdiff, Finset.mem_singleton, mem_inducedBag_iff]
  constructor
  · rintro ⟨rfl | ⟨ha, hanc, d, hvd, hadj⟩, hne⟩
    · exact absurd rfl hne
    · exact ⟨ha, hanc, hne, d, hvd, hadj⟩
  · rintro ⟨ha, hanc, hne, d, hvd, hadj⟩
    exact ⟨Or.inr ⟨ha, hanc, d, hvd, hadj⟩, hne⟩

lemma self_notMem_inducedAdhesion {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (F : RootedForest ↥VG) (v : ↥VG) : v.1 ∉ inducedAdhesion G VG F v := by
  simp [inducedAdhesion]

lemma inducedBag_eq_insert_inducedAdhesion {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (F : RootedForest ↥VG) (v : ↥VG) :
    inducedBag G VG F v = insert v.1 (inducedAdhesion G VG F v) := by
  ext a
  simp only [Finset.mem_insert, inducedAdhesion, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · intro ha
    by_cases h : a = v.1
    · exact Or.inl h
    · exact Or.inr ⟨ha, h⟩
  · rintro (rfl | ⟨ha, _⟩)
    · exact self_mem_inducedBag F v
    · exact ha

lemma card_inducedBag_eq {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (F : RootedForest ↥VG) (v : ↥VG) :
    (inducedBag G VG F v).card = (inducedAdhesion G VG F v).card + 1 := by
  rw [inducedBag_eq_insert_inducedAdhesion, Finset.card_insert_of_notMem (self_notMem_inducedAdhesion F v)]

lemma card_inducedAdhesion_le {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {F : RootedForest ↥VG} {k : ℕ} (hw : EliminationForestWidthAtMost G VG F k) (v : ↥VG) :
    (inducedAdhesion G VG F v).card ≤ k := by
  have h1 := hw v
  rw [card_inducedBag_eq] at h1
  omega

/-! ## Lemma 3.6 / 7.6: Optimum-width elimination forest (`[BP22, §7.3]`) -/

/-- **Lemma 3.6 / 7.6** (`[BP22, §7.3]`, `lem:sep-forest-opt`):
every rooted tree decomposition `D` of `(G, VG)` of width at most `k` yields an elimination
forest `F` of `(G, VG)` of width at most `k`. -/
theorem exists_eliminationForest_of_rootedTD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V} (hD : D.IsRootedTD G VG)
    {k : ℕ} (hw : D.WidthAtMost k) :
    ∃ F : RootedForest ↥VG, IsEliminationForest G VG F ∧ EliminationForestWidthAtMost G VG F k := by
  let top : ↥VG → V := fun u => D.topNode hD u.2
  let M : ℕ := VG.sup id + 1
  have hltM : ∀ u : ↥VG, u.1 < M := fun u =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) u.2)
  let rank : ↥VG → ℕ := fun u => D.tree.depth (top u) * M + u.1
  let rel : ↥VG → ↥VG → Prop := fun u v =>
    (D.tree.Ancestor (top u) (top v) ∧ top u ≠ top v) ∨ (top u = top v ∧ u.1 < v.1)
  have hrel_rank : ∀ {u v : ↥VG}, rel u v → rank u < rank v := by
    intro u v h
    rcases h with ⟨hanc, hne⟩ | ⟨heq, hlt⟩
    · have hdl : D.tree.depth (top u) < D.tree.depth (top v) := by
        have hle := D.tree.depth_le_of_ancestor hanc
        by_contra hnot
        exact hne (D.tree.eq_of_ancestor_of_depth_eq hanc (by omega))
      have huM := hltM u
      dsimp only [rank]
      have hmul : (D.tree.depth (top u) + 1) * M ≤ D.tree.depth (top v) * M :=
        Nat.mul_le_mul_right M hdl
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · dsimp only [rank]
      rw [heq]
      omega
  have hrel_trans : ∀ {a b c : ↥VG}, rel a b → rel b c → rel a c := by
    intro a b c hab hbc
    rcases hab with ⟨h1, hne1⟩ | ⟨heq1, hlt1⟩ <;> rcases hbc with ⟨h2, hne2⟩ | ⟨heq2, hlt2⟩
    · left
      refine ⟨D.tree.ancestor_trans h1 h2, fun hEq => ?_⟩
      exact hne1 (D.tree.ancestor_antisymm h1 (hEq ▸ h2))
    · left; exact ⟨heq2 ▸ h1, heq2 ▸ hne1⟩
    · left; exact ⟨heq1 ▸ h2, heq1 ▸ hne2⟩
    · right; exact ⟨heq1.trans heq2, lt_trans hlt1 hlt2⟩
  have hrel_total_above : ∀ {a b v : ↥VG}, rel a v → rel b v → a = b ∨ rel a b ∨ rel b a := by
    intro a b v hav hbv
    have ha_anc : D.tree.Ancestor (top a) (top v) := by
      rcases hav with ⟨h, _⟩ | ⟨heq, _⟩
      · exact h
      · exact heq ▸ D.tree.ancestor_refl _
    have hb_anc : D.tree.Ancestor (top b) (top v) := by
      rcases hbv with ⟨h, _⟩ | ⟨heq, _⟩
      · exact h
      · exact heq ▸ D.tree.ancestor_refl _
    by_cases heq : top a = top b
    · rcases lt_trichotomy a.1 b.1 with hlt | hEq | hgt
      · exact Or.inr (Or.inl (Or.inr ⟨heq, hlt⟩))
      · exact Or.inl (Subtype.ext hEq)
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hgt⟩))
    · rcases D.tree.ancestor_total ha_anc hb_anc with hab | hba
      · exact Or.inr (Or.inl (Or.inl ⟨hab, heq⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hba, Ne.symm heq⟩))
  classical
  let ancSet : ↥VG → Finset ↥VG := fun v => Finset.univ.filter fun u => rel u v
  let par : ↥VG → Option ↥VG := fun v =>
    if h : (ancSet v).Nonempty then
      some (Classical.choose (Finset.exists_max_image (ancSet v) rank h))
    else
      none
  have hpar_rel : ∀ {v p : ↥VG}, par v = some p → rel p v := by
    intro v p hp
    dsimp only [par] at hp
    split_ifs at hp with hne
    have hEq : Classical.choose (Finset.exists_max_image (ancSet v) rank hne) = p :=
      Option.some.inj hp
    have hspec := Classical.choose_spec (Finset.exists_max_image (ancSet v) rank hne)
    rw [hEq] at hspec
    exact (Finset.mem_filter.mp hspec.1).2
  have hpar_max : ∀ {v p u : ↥VG}, par v = some p → rel u v → u = p ∨ rel u p := by
    intro v p u hp huv
    dsimp only [par] at hp
    split_ifs at hp with hne
    have hEq : Classical.choose (Finset.exists_max_image (ancSet v) rank hne) = p :=
      Option.some.inj hp
    have hspec := Classical.choose_spec (Finset.exists_max_image (ancSet v) rank hne)
    rw [hEq] at hspec
    have hle : rank u ≤ rank p := hspec.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
    have hpv : rel p v := (Finset.mem_filter.mp hspec.1).2
    rcases hrel_total_above huv hpv with rfl | hup | hpu
    · exact Or.inl rfl
    · exact Or.inr hup
    · exfalso; have := hrel_rank hpu; omega
  have hreaches : ∀ v : ↥VG, ∃ n : ℕ, (parentStep par)^[n] (some v) = none := by
    intro v
    induction hrv : rank v using Nat.strong_induction_on generalizing v with
    | ind rv ih =>
      cases hp : par v with
      | none => exact ⟨1, by simp [parentStep, hp]⟩
      | some p =>
        have hlt : rank p < rv := hrv ▸ hrel_rank (hpar_rel hp)
        obtain ⟨n, hn⟩ := ih (rank p) hlt p rfl
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        change (parentStep par)^[n] (par v) = none
        rw [hp]
        exact hn
  let F : RootedForest ↥VG := { parent := par, reaches_none := hreaches }
  -- Characterize `F.Ancestor u v ↔ u = v ∨ rel u v`.
  have hanc_iff : ∀ u v : ↥VG, F.Ancestor u v ↔ u = v ∨ rel u v := by
    intro u v
    constructor
    · rintro ⟨n, hn⟩
      induction n generalizing v with
      | zero => exact Or.inl (Option.some.inj hn).symm
      | succ m ih =>
        rw [Function.iterate_succ_apply] at hn
        change F.step^[m] (par v) = some u at hn
        cases hp : par v with
        | none => rw [hp, F.step_iterate_none] at hn; cases hn
        | some p =>
          rw [hp] at hn
          have hpv : rel p v := hpar_rel hp
          rcases ih p hn with rfl | hup
          · exact Or.inr hpv
          · exact Or.inr (hrel_trans hup hpv)
    · rintro (rfl | huv)
      · exact F.ancestor_refl _
      · induction hrv : rank v using Nat.strong_induction_on generalizing v with
        | ind rv ih =>
          cases hp : par v with
          | none =>
            exfalso
            have hne : (ancSet v).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
            dsimp only [par] at hp
            simp only [hne, ↓reduceDIte] at hp
            cases hp
          | some p =>
            have hlt : rank p < rv := hrv ▸ hrel_rank (hpar_rel hp)
            rcases hpar_max hp huv with rfl | hup
            · exact F.ancestor_of_parent hp
            · exact F.ancestor_trans (ih (rank p) hlt p hup rfl) (F.ancestor_of_parent hp)
  have hF_elim : IsEliminationForest G VG F := by
    intro u v hadj
    obtain ⟨s, hus, hvs⟩ := hD.2.2.1 u.1 u.2 v.1 v.2 hadj
    have hu_s : D.tree.Ancestor (top u) s := D.topNode_ancestor_of_mem_bag hD u.2 hus
    have hv_s : D.tree.Ancestor (top v) s := D.topNode_ancestor_of_mem_bag hD v.2 hvs
    by_cases heq : top u = top v
    · rcases lt_trichotomy u.1 v.1 with hlt | hEq | hgt
      · left; exact (hanc_iff u v).mpr (Or.inr (Or.inr ⟨heq, hlt⟩))
      · left; exact (hanc_iff u v).mpr (Or.inl (Subtype.ext hEq))
      · right; exact (hanc_iff v u).mpr (Or.inr (Or.inr ⟨heq.symm, hgt⟩))
    · rcases D.tree.ancestor_total hu_s hv_s with huv | hvu
      · left; exact (hanc_iff u v).mpr (Or.inr (Or.inl ⟨huv, heq⟩))
      · right; exact (hanc_iff v u).mpr (Or.inr (Or.inl ⟨hvu, Ne.symm heq⟩))
  have hF_width : EliminationForestWidthAtMost G VG F k := by
    intro u
    have hsub : inducedBag G VG F u ⊆ D.bag (top u) := by
      intro a ha
      rcases mem_inducedBag_iff.mp ha with rfl | ⟨haVG, hau, d, hud, hadj⟩
      · exact D.topNode_mem_bag hD u.2
      · have ha_top : D.tree.Ancestor (top ⟨a, haVG⟩) (top u) := by
          rcases (hanc_iff ⟨a, haVG⟩ u).mp hau with hEq | hrel
          · rw [hEq]; exact D.tree.ancestor_refl _
          · rcases hrel with ⟨h, _⟩ | ⟨heq, _⟩
            · exact h
            · rw [heq]; exact D.tree.ancestor_refl _
        have hu_top : D.tree.Ancestor (top u) (top d) := by
          rcases (hanc_iff u d).mp hud with hEq | hrel
          · rw [hEq]; exact D.tree.ancestor_refl _
          · rcases hrel with ⟨h, _⟩ | ⟨heq, _⟩
            · exact h
            · rw [heq]; exact D.tree.ancestor_refl _
        obtain ⟨s, has, hds⟩ := hD.2.2.1 a haVG d.1 d.2 hadj
        have hd_s : D.tree.Ancestor (top d) s := D.topNode_ancestor_of_mem_bag hD d.2 hds
        exact D.mem_bag_of_ancestor_of_mem_bag hD haVG ha_top
          (D.tree.ancestor_trans hu_top hd_s) has
    exact le_trans (Finset.card_le_card hsub) (hw (top u))
  exact ⟨F, hF_elim, hF_width⟩

/-- Every finite graph `(G, VG)` has `TreewidthAtMost G VG VG.card`. -/
lemma exists_treewidthAtMost (G : SimpleGraph ℕ) (VG : Finset ℕ) :
    ∃ k : ℕ, TreewidthAtMost G VG k := by
  refine ⟨VG.card, 1, {
    tree := {
      root := 0
      parent := fun _ => none
      parent_root := rfl
      reaches_root := fun v => ⟨0, by fin_cases v; rfl⟩
    }
    bag := fun _ => VG
  }, ?_, fun _ => by simp⟩
  refine ⟨fun _ => Finset.Subset.refl _, fun v hv => ⟨0, hv⟩,
    fun u hu v hv _ => ⟨0, hu, hv⟩, fun v hv => ?_⟩
  exact {
    preconnected := fun x y => by
      have : x = y := Subtype.ext (Subsingleton.elim x.1 y.1)
      rw [this]
    nonempty := ⟨⟨0, hv⟩⟩
  }

/-! ## Definition 7.7 and Lemma 7.8: Reduced elimination forests (`[BP22, §7.3]`) -/

/-- **Definition 7.7** (`[BP22, §7.3]`): an elimination forest `F` of `(G, VG)` is *reduced* if
every vertex `u` has a neighbor in `G` among the descendants of each of its children `v` in `F`. -/
def IsReduced (G : SimpleGraph ℕ) (VG : Finset ℕ) (F : RootedForest ↥VG) : Prop :=
  ∀ u v : ↥VG, F.parent v = some u → ∃ d : ↥VG, F.Ancestor v d ∧ G.Adj u.1 d.1

/-- Lifting a child `v` of `u` up to `F.parent u` when `u` has no neighbor in `F.subtree v`. -/
private def liftChild {V : Type*} [DecidableEq V] (F : RootedForest V) (u v : V)
    (hp : F.parent v = some u) : RootedForest V where
  parent := fun x => if x = v then F.parent u else F.parent x
  reaches_none := by
    intro x
    induction hd : F.depth x using Nat.strong_induction_on generalizing x with
    | ind d ih =>
      by_cases hxv : x = v
      · rw [hxv] at hd ⊢
        cases hpu : F.parent u with
        | none => exact ⟨1, by simp [parentStep]⟩
        | some p =>
          have hdu : F.depth v = F.depth u + 1 := F.depth_eq_succ_of_parent hp
          have hdp : F.depth u = F.depth p + 1 := F.depth_eq_succ_of_parent hpu
          obtain ⟨k, hk⟩ := ih (F.depth p) (by omega) p rfl
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          simp only [parentStep, Option.bind_some, ↓reduceIte]
          simpa [hpu] using hk
      · cases hpx : F.parent x with
        | none => exact ⟨1, by simp [parentStep, hxv, hpx]⟩
        | some p =>
          have hdx : F.depth x = F.depth p + 1 := F.depth_eq_succ_of_parent hpx
          obtain ⟨k, hk⟩ := ih (F.depth p) (by omega) p rfl
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          change (parentStep fun y => if y = v then F.parent u else F.parent y)^[k]
            (if x = v then F.parent u else F.parent x) = none
          simp only [hxv, ↓reduceIte, hpx]
          exact hk

private lemma liftChild_ancestor_imp {V : Type*} [DecidableEq V] (F : RootedForest V) (u v : V)
    (hp : F.parent v = some u) {a b : V}
    (h : (liftChild F u v hp).Ancestor a b) : F.Ancestor a b := by
  rcases h with ⟨k, hk⟩
  induction k generalizing b with
  | zero =>
    have : b = a := Option.some.inj hk
    exact this ▸ F.ancestor_refl _
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hk
    change (liftChild F u v hp).step^[m] (if b = v then F.parent u else F.parent b) = some a at hk
    by_cases hbv : b = v
    · rw [hbv] at hk ⊢
      simp only [↓reduceIte] at hk
      cases hpu : F.parent u with
      | none => rw [hpu, (liftChild F u v hp).step_iterate_none] at hk; cases hk
      | some p =>
        rw [hpu] at hk
        exact F.ancestor_trans (ih hk)
          (F.ancestor_trans (F.ancestor_of_parent hpu) (F.ancestor_of_parent hp))
    · simp only [hbv, ↓reduceIte] at hk
      cases hpb : F.parent b with
      | none => rw [hpb, (liftChild F u v hp).step_iterate_none] at hk; cases hk
      | some p =>
        rw [hpb] at hk
        exact F.ancestor_trans (ih hk) (F.ancestor_of_parent hpb)

private lemma liftChild_ancestor_of_ne {V : Type*} [DecidableEq V] (F : RootedForest V) (u v : V)
    (hp : F.parent v = some u) {a b : V} (hab : F.Ancestor a b)
    (hnot : ¬ (a = u ∧ F.Ancestor v b)) :
    (liftChild F u v hp).Ancestor a b := by
  rcases hab with ⟨k, hk⟩
  induction k generalizing b with
  | zero =>
    have : b = a := Option.some.inj hk
    exact this ▸ (liftChild F u v hp).ancestor_refl _
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hk
    change F.step^[m] (F.parent b) = some a at hk
    by_cases hbv : b = v
    · rw [hbv] at hk hnot ⊢
      rw [hp] at hk
      have hau_ne : a ≠ u := fun hEq => hnot ⟨hEq, F.ancestor_refl v⟩
      have ham : F.Ancestor a u := ⟨m, hk⟩
      cases hpu : F.parent u with
      | none =>
        exfalso
        have hd0 := (F.depth_eq_zero_iff).mpr hpu
        have hle := F.depth_le_of_ancestor ham
        exact hau_ne (F.eq_of_ancestor_of_depth_eq ham (by omega))
      | some p =>
        have hap : F.Ancestor a p := F.ancestor_parent_of_ne ham hau_ne hpu
        rcases hap with ⟨m', hm'⟩
        have hstep_vp : (liftChild F u v hp).parent v = some p := by
          simp [liftChild, hpu]
        have hAnc_ap : (liftChild F u v hp).Ancestor a p := by
          have hno_v : ∀ (n : ℕ) (x : V), F.step^[n] (some x) = some a →
              F.depth x < F.depth v → (liftChild F u v hp).Ancestor a x := by
            intro n
            induction n with
            | zero =>
              intro x hx _; exact (Option.some.inj hx) ▸ (liftChild F u v hp).ancestor_refl _
            | succ r ihr =>
              intro x hx hdx
              rw [Function.iterate_succ_apply] at hx
              change F.step^[r] (F.parent x) = some a at hx
              have hxv : x ≠ v := fun h => by rw [h] at hdx; omega
              cases hpx : F.parent x with
              | none => rw [hpx, F.step_iterate_none] at hx; cases hx
              | some q =>
                rw [hpx] at hx
                have hdq : F.depth q < F.depth v := by
                  have := F.depth_eq_succ_of_parent hpx; omega
                have hpar_x : (liftChild F u v hp).parent x = some q := by
                  simp [liftChild, hxv, hpx]
                exact (liftChild F u v hp).ancestor_trans (ihr q hx hdq)
                  ((liftChild F u v hp).ancestor_of_parent hpar_x)
          have hdu := F.depth_eq_succ_of_parent hp
          have hdp := F.depth_eq_succ_of_parent hpu
          exact hno_v m' p hm' (by omega)
        exact (liftChild F u v hp).ancestor_trans hAnc_ap
          ((liftChild F u v hp).ancestor_of_parent hstep_vp)
    · cases hpb : F.parent b with
      | none => rw [hpb, F.step_iterate_none] at hk; cases hk
      | some p =>
        rw [hpb] at hk
        have hnot_p : ¬ (a = u ∧ F.Ancestor v p) := by
          rintro ⟨h1, hvp⟩
          exact hnot ⟨h1, F.ancestor_trans hvp (F.ancestor_of_parent hpb)⟩
        have hpar_b : (liftChild F u v hp).parent b = some p := by
          simp [liftChild, hbv, hpb]
        exact (liftChild F u v hp).ancestor_trans (ih hnot_p hk)
          ((liftChild F u v hp).ancestor_of_parent hpar_b)

private lemma liftChild_depth_le {V : Type*} [DecidableEq V] (F : RootedForest V) (u v : V)
    (hp : F.parent v = some u) (x : V) :
    (liftChild F u v hp).depth x ≤ F.depth x := by
  induction hd : F.depth x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases hxv : x = v
    · rw [hxv] at hd ⊢
      have hdu : F.depth v = F.depth u + 1 := F.depth_eq_succ_of_parent hp
      cases hpu : F.parent u with
      | none =>
        have hpar : (liftChild F u v hp).parent v = none := by simp [liftChild, hpu]
        rw [((liftChild F u v hp).depth_eq_zero_iff).mpr hpar]; omega
      | some p =>
        have hdp : F.depth u = F.depth p + 1 := F.depth_eq_succ_of_parent hpu
        have hpar : (liftChild F u v hp).parent v = some p := by simp [liftChild, hpu]
        rw [(liftChild F u v hp).depth_eq_succ_of_parent hpar]
        have := ih (F.depth p) (by omega) p rfl
        omega
    · cases hpx : F.parent x with
      | none =>
        have hpar : (liftChild F u v hp).parent x = none := by simp [liftChild, hxv, hpx]
        rw [((liftChild F u v hp).depth_eq_zero_iff).mpr hpar]; omega
      | some p =>
        have hdx : F.depth x = F.depth p + 1 := F.depth_eq_succ_of_parent hpx
        have hpar : (liftChild F u v hp).parent x = some p := by simp [liftChild, hxv, hpx]
        rw [(liftChild F u v hp).depth_eq_succ_of_parent hpar]
        have := ih (F.depth p) (by omega) p rfl
        omega

private lemma liftChild_depth_v_lt {V : Type*} [DecidableEq V] (F : RootedForest V) (u v : V)
    (hp : F.parent v = some u) :
    (liftChild F u v hp).depth v < F.depth v := by
  have hdu : F.depth v = F.depth u + 1 := F.depth_eq_succ_of_parent hp
  cases hpu : F.parent u with
  | none =>
    have hpar : (liftChild F u v hp).parent v = none := by simp [liftChild, hpu]
    rw [((liftChild F u v hp).depth_eq_zero_iff).mpr hpar]; omega
  | some p =>
    have hdp : F.depth u = F.depth p + 1 := F.depth_eq_succ_of_parent hpu
    have hpar : (liftChild F u v hp).parent v = some p := by simp [liftChild, hpu]
    rw [(liftChild F u v hp).depth_eq_succ_of_parent hpar]
    have := liftChild_depth_le F u v hp p
    omega

/-- **Lemma 7.8 (reduction step)** (`[BP22, §7.3]`, `lem:sep-forest-red-opt`):
any elimination forest `F` of `(G, VG)` of width at most `k` can be turned into a reduced
elimination forest `F'` of `(G, VG)` of width at most `k`. -/
theorem reduce_eliminationForest {G : SimpleGraph ℕ} {VG : Finset ℕ} {k : ℕ}
    (F : RootedForest ↥VG) (hF : IsEliminationForest G VG F)
    (hw : EliminationForestWidthAtMost G VG F k) :
    ∃ F' : RootedForest ↥VG,
      IsEliminationForest G VG F' ∧ IsReduced G VG F' ∧ EliminationForestWidthAtMost G VG F' k := by
  induction hsum : (∑ x : ↥VG, F.depth x) using Nat.strong_induction_on generalizing F with
  | ind s ih =>
    by_cases hred : IsReduced G VG F
    · exact ⟨F, hF, hred, hw⟩
    · unfold IsReduced at hred
      push Not at hred
      obtain ⟨u, v, hp, hno⟩ := hred
      let F₁ := liftChild F u v hp
      have hF₁_elim : IsEliminationForest G VG F₁ := by
        intro a b hadj
        rcases hF a b hadj with hab | hba
        · left
          refine liftChild_ancestor_of_ne F u v hp hab ?_
          rintro ⟨rfl, hvb⟩
          exact hno b hvb hadj
        · right
          refine liftChild_ancestor_of_ne F u v hp hba ?_
          rintro ⟨rfl, hva⟩
          exact hno a hva hadj.symm
      have hF₁_width : EliminationForestWidthAtMost G VG F₁ k := by
        intro x
        have hsub : inducedBag G VG F₁ x ⊆ inducedBag G VG F x := by
          intro a ha
          rcases mem_inducedBag_iff.mp ha with rfl | ⟨haVG, hax, d, hxd, hadj⟩
          · exact self_mem_inducedBag F x
          · exact mem_inducedBag_iff.mpr
              (Or.inr ⟨haVG, liftChild_ancestor_imp F u v hp hax, d,
                liftChild_ancestor_imp F u v hp hxd, hadj⟩)
        exact le_trans (Finset.card_le_card hsub) (hw x)
      have hlt : ∑ x : ↥VG, F₁.depth x < s := by
        rw [← hsum]
        exact Finset.sum_lt_sum (fun x _ => liftChild_depth_le F u v hp x)
          ⟨v, Finset.mem_univ v, liftChild_depth_v_lt F u v hp⟩
      exact ih (∑ x : ↥VG, F₁.depth x) hlt F₁ hF₁_elim hF₁_width rfl

/-- **Lemma 7.8** (`[BP22, §7.3]`, `lem:sep-forest-red-opt`):
every finite graph `(G, VG)` has a reduced elimination forest of optimum width. -/
theorem lemma_7_8 (G : SimpleGraph ℕ) (VG : Finset ℕ) :
    ∃ F : RootedForest ↥VG,
      IsEliminationForest G VG F ∧
      IsReduced G VG F ∧
      ∀ k : ℕ, TreewidthAtMost G VG k → EliminationForestWidthAtMost G VG F k := by
  classical
  let k_opt : ℕ := Nat.find (exists_treewidthAtMost G VG)
  have htw_opt : TreewidthAtMost G VG k_opt := Nat.find_spec (exists_treewidthAtMost G VG)
  rcases htw_opt with ⟨m, D, hD, hw⟩
  obtain ⟨F₀, hF₀, hwF₀⟩ := exists_eliminationForest_of_rootedTD hD hw
  obtain ⟨F, hF, hred, hwF⟩ := reduce_eliminationForest F₀ hF₀ hwF₀
  refine ⟨F, hF, hred, fun k hk v => ?_⟩
  have hle : k_opt ≤ k := Nat.find_min' (exists_treewidthAtMost G VG) hk
  have := hwF v
  omega

/-! ## Lemma 7.9: Connectedness of tree factors (`[BP22, §7.3]`) -/

/-- **Lemma 7.9** (`[BP22, §7.3]`, `lem:connected`):
in a reduced elimination forest `F` of `(G, VG)`, every tree factor `F.subtree r` is connected in
`G`: if `F.subtree r ⊆ A ∪ B` with `Disjoint A B` and no edge of `G` between `A` and `B`, then
`F.subtree r ⊆ A` or `F.subtree r ⊆ B`. -/
theorem lemma_7_9 {G : SimpleGraph ℕ} {VG : Finset ℕ} {F : RootedForest ↥VG}
    (hred : IsReduced G VG F) (r : ↥VG) {A B : Finset ↥VG}
    (hcov : F.subtree r ⊆ A ∪ B) (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a.1 b.1) :
    F.subtree r ⊆ A ∨ F.subtree r ⊆ B := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hnotA, hnotB⟩
  -- Pick a vertex `x ∈ F.subtree r` on the opposite side of `r`.
  have hcross_exists : ∃ v ∈ F.subtree r, ∃ u ∈ F.subtree r,
      F.parent v = some u ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := by
    have hwalk : ∀ (w : ↥VG), w ∈ F.subtree r →
        ((r ∈ A ∧ w ∈ B) ∨ (r ∈ B ∧ w ∈ A)) →
        ∃ v ∈ F.subtree r, ∃ u ∈ F.subtree r,
          F.parent v = some u ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := by
      intro w hw
      induction hdw : F.depth w using Nat.strong_induction_on generalizing w with
      | ind d ih =>
        intro hopp
        have hne : w ≠ r := by
          intro hEq; subst hEq
          rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.disjoint_left.mp hdisj h1 h2
          · exact Finset.disjoint_left.mp hdisj h2 h1
        have hrw : F.Ancestor r w := (F.mem_subtree_iff).mp hw
        cases hp : F.parent w with
        | none =>
          exfalso
          have hd0 := (F.depth_eq_zero_iff).mpr hp
          have hle := F.depth_le_of_ancestor hrw
          exact hne (F.eq_of_ancestor_of_depth_eq hrw (by omega)).symm
        | some p =>
          have hrp : F.Ancestor r p := F.ancestor_parent_of_ne hrw (Ne.symm hne) hp
          have hp_sub : p ∈ F.subtree r := (F.mem_subtree_iff).mpr hrp
          have hdp : F.depth p < d := by have := F.depth_eq_succ_of_parent hp; omega
          rcases Finset.mem_union.mp (hcov hp_sub) with hpA | hpB
          · rcases hopp with ⟨hrA, hwB⟩ | ⟨hrB, hwA⟩
            · exact ⟨w, hw, p, hp_sub, hp, Or.inl ⟨hpA, hwB⟩⟩
            · exact ih (F.depth p) hdp p hp_sub rfl (Or.inr ⟨hrB, hpA⟩)
          · rcases hopp with ⟨hrA, hwB⟩ | ⟨hrB, hwA⟩
            · exact ih (F.depth p) hdp p hp_sub rfl (Or.inl ⟨hrA, hpB⟩)
            · exact ⟨w, hw, p, hp_sub, hp, Or.inr ⟨hpB, hwA⟩⟩
    rcases Finset.mem_union.mp (hcov (F.self_mem_subtree r)) with hrA | hrB
    · obtain ⟨w, hw_sub, hw_notA⟩ := Finset.not_subset.mp hnotA
      have hwB : w ∈ B := (Finset.mem_union.mp (hcov hw_sub)).resolve_left hw_notA
      exact hwalk w hw_sub (Or.inl ⟨hrA, hwB⟩)
    · obtain ⟨w, hw_sub, hw_notB⟩ := Finset.not_subset.mp hnotB
      have hwA : w ∈ A := (Finset.mem_union.mp (hcov hw_sub)).resolve_right hw_notB
      exact hwalk w hw_sub (Or.inr ⟨hrB, hwA⟩)
  -- Pick a deepest crossing pair `(u, v)`.
  classical
  let crossSet : Finset ↥VG :=
    (F.subtree r).filter fun v => ∃ u ∈ F.subtree r,
      F.parent v = some u ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  have hcross_ne : crossSet.Nonempty := by
    obtain ⟨v, hv, u, hu, hp, hopp⟩ := hcross_exists
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, u, hu, hp, hopp⟩⟩
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image crossSet F.depth hcross_ne
  obtain ⟨hv_sub, u, _, hp, hopp⟩ := Finset.mem_filter.mp hv_mem
  -- Every descendant `d` of `v` must lie on the same side as `v` (else a deeper crossing exists).
  have hsame_side : ∀ d : ↥VG, F.Ancestor v d →
      (v ∈ A → d ∈ A) ∧ (v ∈ B → d ∈ B) := by
    intro d hvd
    rcases hvd with ⟨k, hk⟩
    induction k generalizing d with
    | zero =>
      have : d = v := Option.some.inj hk
      subst this; exact ⟨id, id⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hk
      change F.step^[m] (F.parent d) = some v at hk
      cases hpd : F.parent d with
      | none => rw [hpd, F.step_iterate_none] at hk; cases hk
      | some p =>
        rw [hpd] at hk
        have hvp : F.Ancestor v p := ⟨m, hk⟩
        have hvd' : F.Ancestor v d := F.ancestor_trans hvp (F.ancestor_of_parent hpd)
        have hp_sub : p ∈ F.subtree r :=
          F.subtree_subset_of_ancestor ((F.mem_subtree_iff).mp hv_sub) ((F.mem_subtree_iff).mpr hvp)
        have hd_sub : d ∈ F.subtree r :=
          F.subtree_subset_of_ancestor ((F.mem_subtree_iff).mp hv_sub) ((F.mem_subtree_iff).mpr hvd')
        have hdd : F.depth v < F.depth d := by
          have h1 := F.depth_le_of_ancestor hvp
          have h2 := F.depth_eq_succ_of_parent hpd
          omega
        have hdp_same := ih p hk
        constructor
        · intro hvA
          have hpA : p ∈ A := hdp_same.1 hvA
          rcases Finset.mem_union.mp (hcov hd_sub) with hdA | hdB
          · exact hdA
          · exfalso
            have hd_cross : d ∈ crossSet :=
              Finset.mem_filter.mpr ⟨hd_sub, p, hp_sub, hpd, Or.inl ⟨hpA, hdB⟩⟩
            have := hv_max d hd_cross
            omega
        · intro hvB
          have hpB : p ∈ B := hdp_same.2 hvB
          rcases Finset.mem_union.mp (hcov hd_sub) with hdA | hdB
          · exfalso
            have hd_cross : d ∈ crossSet :=
              Finset.mem_filter.mpr ⟨hd_sub, p, hp_sub, hpd, Or.inr ⟨hpB, hdA⟩⟩
            have := hv_max d hd_cross
            omega
          · exact hdB
  -- By `IsReduced`, `u` has a neighbor `d` in `F.subtree v`, contradicting `hno`.
  obtain ⟨d, hvd, hadj⟩ := hred u v hp
  rcases hopp with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · exact hno u huA d ((hsame_side d hvd).2 hvB) hadj
  · exact hno d ((hsame_side d hvd).1 hvA) u huB hadj.symm

end MinorDecomp.Dyn
