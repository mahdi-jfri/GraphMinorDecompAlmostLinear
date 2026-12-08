module

public import MinorDecomp.Dyn.Pulling
public import MinorDecomp.Dyn.PrefixUpdate
import MinorDecomp.Wram.FastArithHook

/-!
# Closure Linkedness Lemma (`[Dyn2023, §4.2, Lemma 4.7]`)

This file proves the **Closure Linkedness Lemma** (`[Dyn2023, Lemma 4.7]`, `arXiv:2304.01744v1`),
using the Pulling Lemma (`lemma_4_8` in `Pulling.lean`) and `lemma_4_9` (`Closure.lean`), following
the paper's proof with its two named claims:

* `IsConnComp G VG X C`: `C` is a connected component of `G[VG \ X]`.
* `claim_4_10` (`clm:cll-constructed-is-closure`): `X' = (X ∩ A) ∪ S` is a `k`-closure of
  `W = bags(T_pref)`.
* `claim_4_11` (`clm:cll-constructed-is-small`): `X' = (X ∩ A) ∪ S` is `c`-small with respect to
  `(T, bag)` and `T_pref`.
* **Lemma 4.7** (`lemma_4_7`, `lem:closure-linkedness-lemma`): for every `ω`-minimal `c`-small
  `k`-closure `X` of `bags(T_pref)` and every connected component `C` of `G[VG \ X]`,
  `N_G(C)` is `ω`-linked into `bags(T_pref)` (for any `ω : ℕ → ℤ`, including negative weights).
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Connected components of `G[VG \ X]` -/

/-- `C` is a connected component of `G - X` (i.e., `G[VG \ X]`): `C` is a nonempty connected
subset of `VG \ X` closed under adjacency inside `VG \ X`. -/
def IsConnComp (G : SimpleGraph ℕ) (VG X C : Finset ℕ) : Prop :=
  C ⊆ VG \ X ∧ C.Nonempty ∧ (G.induce (C : Set ℕ)).Connected ∧
  ∀ u ∈ C, ∀ v ∈ VG \ X, G.Adj u v → v ∈ C

lemma IsConnComp.subset_vg {G : SimpleGraph ℕ} {VG X C : Finset ℕ}
    (hC : IsConnComp G VG X C) : C ⊆ VG :=
  hC.1.trans Finset.sdiff_subset

lemma IsConnComp.disjoint_X {G : SimpleGraph ℕ} {VG X C : Finset ℕ}
    (hC : IsConnComp G VG X C) : Disjoint C X := by
  rw [Finset.disjoint_left]
  intro v hv
  exact (Finset.mem_sdiff.mp (hC.1 hv)).2

lemma IsConnComp.openNeigh_subset_X {G : SimpleGraph ℕ} {VG X C : Finset ℕ}
    (hC : IsConnComp G VG X C) : openNeigh G VG C ⊆ X := by
  intro v hv
  obtain ⟨hvVG, hvNotC, u, huC, huv⟩ := mem_openNeigh_iff.mp hv
  by_contra hvNotX
  exact hvNotC (hC.2.2.2 u huC v (Finset.mem_sdiff.mpr ⟨hvVG, hvNotX⟩) huv)

lemma IsConnComp.openNeigh_subset_vg {G : SimpleGraph ℕ} {VG X C : Finset ℕ}
    (_hC : IsConnComp G VG X C) : openNeigh G VG C ⊆ VG := by
  intro v hv
  exact (mem_openNeigh_iff.mp hv).1

/-- Any connected component `C` of `G - X` with `bags(W_pref) ⊆ X` (and `W_pref` nonempty) is
contained in `cmp(t)` for some appendix `t ∈ App(W_pref)`. -/
lemma IsConnComp.exists_appendix_contains {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG X C : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG)
    {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref) (hne : W_pref.Nonempty)
    (hWX : D.bags W_pref ⊆ X) (hC : IsConnComp G VG X C) :
    ∃ t ∈ D.tree.appendices W_pref, C ⊆ D.component t := by
  obtain ⟨u₀, hu₀C⟩ := hC.2.1
  have hu₀VG : u₀ ∈ VG := hC.subset_vg hu₀C
  have hu₀NotW : u₀ ∉ D.bags W_pref := fun h =>
    Finset.disjoint_left.mp hC.disjoint_X hu₀C (hWX h)
  obtain ⟨s, hu₀s⟩ := hD.2.1 u₀ hu₀VG
  have hsNotW : s ∉ W_pref := fun hsW =>
    hu₀NotW ((D.mem_bags_iff).mpr ⟨s, hsW, hu₀s⟩)
  obtain ⟨t, ⟨htA, hts⟩, _⟩ := D.tree.exists_unique_appendix_ancestor hpref hne hsNotW
  have hadh_sub : D.adhesion t ⊆ D.bags W_pref := by
    obtain ⟨_, p, hpW, htp⟩ := (D.tree.mem_appendices_iff).mp htA
    intro v hv
    have hvp : v ∈ D.bag p := by
      unfold RootedTD.adhesion at hv
      rw [htp] at hv
      exact (Finset.mem_inter.mp hv).2
    exact (D.mem_bags_iff).mpr ⟨p, hpW, hvp⟩
  have hu₀Comp : u₀ ∈ D.component t :=
    (D.mem_component_iff).mpr ⟨⟨s, hts, hu₀s⟩, fun h => hu₀NotW (hadh_sub h)⟩
  refine ⟨t, htA, fun v hvC => ?_⟩
  obtain ⟨p⟩ := hC.2.2.1.preconnected ⟨u₀, hu₀C⟩ ⟨v, hvC⟩
  let q : G.Walk u₀ v := p.map (SimpleGraph.Embedding.induce _).toHom
  by_contra hvNotComp
  have hqVG : ∀ w ∈ q.support, w ∈ VG := fun w hw =>
    hC.subset_vg (RootedTD.mem_pred_of_mem_support_induce p hw)
  obtain ⟨w, hwq, hwadh⟩ :=
    walk_meets_adhesion_of_mem_component_and_out hD t q hqVG hu₀Comp hvNotComp
  have hwC : w ∈ C := RootedTD.mem_pred_of_mem_support_induce p hwq
  exact Finset.disjoint_left.mp hC.disjoint_X hwC (hWX (hadh_sub hwadh))

/-! ## Claims 4.10 and 4.11 and Lemma 4.7 (`[Dyn2023, §4.2]`) -/

/-- **Claim 4.10** (`[Dyn2023, §4.2]`, `clm:cll-constructed-is-closure`):
if `X` is a `k`-closure of `W`, `C` is a connected component of `G - X`, `(A, S, B)` is a
separation of `(G, VG)` with `W ⊆ A ∪ S` and `N(C) ⊆ S ∪ B`, and `S` is linked into `N(C)`,
then `X' := (X ∩ A) ∪ S` is a `k`-closure of `W`. -/
theorem claim_4_10
    {G : SimpleGraph ℕ} {VG W X C A S B : Finset ℕ} {k : ℕ}
    (hclos : IsKClosure G VG k W X)
    (hC : IsConnComp G VG X C)
    (hsep : IsTripleSeparation G VG A S B)
    (hWAS : W ⊆ A ∪ S) (hNCSB : openNeigh G VG C ⊆ S ∪ B)
    (hSlinked : IsLinked G VG S (openNeigh G VG C)) :
    IsKClosure G VG k W ((X ∩ A) ∪ S) := by
  have hSVG : S ⊆ VG := by
    rw [← hsep.1]
    intro v hv; exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  refine ⟨?_, ?_, ?_⟩
  · -- `W ⊆ (X ∩ A) ∪ S`
    intro w hwW
    rcases Finset.mem_union.mp (hWAS hwW) with hwA | hwS
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hclos.1 hwW, hwA⟩)
    · exact Finset.mem_union_right _ hwS
  · -- `(X ∩ A) ∪ S ⊆ VG`
    intro v hv
    rcases Finset.mem_union.mp hv with hvXA | hvS
    · exact hclos.2.1 (Finset.mem_inter.mp hvXA).1
    · exact hSVG hvS
  · -- `tw(torso G VG ((X ∩ A) ∪ S)) ≤ 2 * k + 1` via Lemma 4.9 + Fact 3.4 + Pulling Lemma 4.8.
    rcases hclos.2.2 with ⟨m, D_X, hDX, hwDX⟩
    -- `N(C)` is a clique in `torso G VG X` (Lemma 4.9).
    have hNC_clique : ∀ u ∈ openNeigh G VG C, ∀ v ∈ openNeigh G VG C, u ≠ v →
        (torso G VG X).Adj u v := fun u hu v hv hne =>
      lemma_4_9 hC.subset_vg hC.disjoint_X hC.2.2.1 hu hv
        (hC.openNeigh_subset_X hu) (hC.openNeigh_subset_X hv) hne
    -- By Fact 3.4 (`clique_subset_bag`), some bag `D_X.bag r` contains `N(C)`.
    obtain ⟨r, hrNC⟩ := D_X.clique_subset_bag hDX hC.openNeigh_subset_X hNC_clique
    -- Hence `N(C) ⊆ D_X.bag r ∩ (S ∪ B)`, so `S` is linked into `D_X.bag r ∩ (S ∪ B)`.
    have hNC_sub : openNeigh G VG C ⊆ D_X.bag r ∩ (S ∪ B) :=
      Finset.subset_inter hrNC hNCSB
    have hlinked_r : IsLinked G VG S (D_X.bag r ∩ (S ∪ B)) := by
      intro K hK
      refine hSlinked K ⟨hK.1, fun u hu v hv p hpVG => hK.2 u hu v (hNC_sub hv) p hpVG⟩
    -- Apply Pulling Lemma (Lemma 4.8)!
    obtain ⟨D', _, hcard_le, _, hD'⟩ := lemma_4_8 hclos.2.1 hDX hsep r hlinked_r
    have hwD' : D'.WidthAtMost (2 * k + 1) := fun t => le_trans (hcard_le t) (hwDX t)
    exact treewidthAtMost_of_rootedTD hD' hwD'

/-- **Claim 4.11** (`[Dyn2023, §4.2]`, `clm:cll-constructed-is-small`):
if `X` is `c`-small with respect to `(D, W_pref)`, `C` is a connected component of `G - X`,
`(A, S, B)` is a separation of `(G, VG)` with `W ⊆ A ∪ S` and `N(C) ⊆ S ∪ B`, `|S| ≤ |N(C)|`,
`S` is an `(N(C), W)`-separator of minimum size among `(N(C), W)`-separators of size `≤ |S|`
(in particular, `S ⊆ cmp(t) ∪ adh(t)` for the appendix `t` containing `C`), then `X' := (X ∩ A) ∪ S`
is `c`-small. -/
theorem claim_4_11 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG X C A S B : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG)
    {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref) {c : ℕ}
    (hsmall : IsCSmall D W_pref c X)
    (hC : IsConnComp G VG X C)
    (hsep : IsTripleSeparation G VG A S B)
    (hWAS : D.bags W_pref ⊆ A ∪ S) (hNCSB : openNeigh G VG C ⊆ S ∪ B)
    (hSsep : IsSimpleSeparatorIn G VG (openNeigh G VG C) (D.bags W_pref) S)
    (hSmin : ∀ S' : Finset ℕ, IsSimpleSeparatorIn G VG (openNeigh G VG C) (D.bags W_pref) S' →
      S.card ≤ S'.card)
    (hScard : S.card ≤ (openNeigh G VG C).card) :
    IsCSmall D W_pref c ((X ∩ A) ∪ S) := by
  let W := D.bags W_pref
  let X' := (X ∩ A) ∪ S
  refine ⟨?_, ?_⟩
  · -- `W ⊆ X'`
    intro w hwW
    rcases Finset.mem_union.mp (hWAS hwW) with hwA | hwS
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hsmall.1 hwW, hwA⟩)
    · exact Finset.mem_union_right _ hwS
  · -- `|X' ∩ cmp(t')| ≤ c` for every appendix `t' ∈ App(W_pref)`.
    by_cases hne : W_pref.Nonempty
    · obtain ⟨t, htA, hCsub⟩ := hC.exists_appendix_contains hD hpref hne hsmall.1
      have hadh_sub_W : D.adhesion t ⊆ W := by
        obtain ⟨_, p, hpW, htp⟩ := (D.tree.mem_appendices_iff).mp htA
        intro v hv
        unfold RootedTD.adhesion at hv
        rw [htp] at hv
        exact (D.mem_bags_iff).mpr ⟨p, hpW, (Finset.mem_inter.mp hv).2⟩
      -- `N(C) ⊆ cmp(t) ∪ adh(t)` by `component_separation`.
      have hNC_sub : openNeigh G VG C ⊆ D.component t ∪ D.adhesion t := by
        intro v hv
        obtain ⟨hvVG, _, u, huC, huv⟩ := mem_openNeigh_iff.mp hv
        by_contra hnot
        have hvout : v ∈ VG \ (D.component t ∪ D.adhesion t) :=
          Finset.mem_sdiff.mpr ⟨hvVG, hnot⟩
        exact D.component_separation hD t u (hCsub huC) v hvout huv
      -- Show `S ⊆ cmp(t) ∪ adh(t)` using minimality `hSmin`.
      have hS_sub : S ⊆ D.component t ∪ D.adhesion t := by
        let S' := S ∩ (D.component t ∪ D.adhesion t)
        have hS'_sep : IsSimpleSeparatorIn G VG (openNeigh G VG C) W S' := by
          refine ⟨Finset.inter_subset_left.trans hSsep.1, fun u hu v hv p hpVG => ?_⟩
          rcases Finset.mem_union.mp (hNC_sub hu) with huComp | huAdh
          · -- First hit of `adh(t)` along `p` (since `v ∈ W` is disjoint from `cmp(t)`!).
            have hvNotComp : v ∉ D.component t := fun hvComp =>
              Finset.disjoint_left.mp (D.disjoint_component_bags_prefix hD hpref htA) hvComp hv
            -- Find first vertex `z` of `p` outside `cmp(t)`; `z ∈ adh(t) ⊆ W`, and all vertices
            -- before `z` lie in `cmp(t)`, so the prefix `q` to `z` lies in `cmp(t) ∪ adh(t)`.
            have hex : ∃ (z : ℕ) (q : G.Walk u z), z ∈ D.adhesion t ∧
                (∀ w ∈ q.support, w ∈ p.support) ∧
                (∀ w ∈ q.support, w ∈ D.component t ∪ D.adhesion t) := by
              clear hv hu
              induction p with
              | nil => exact absurd huComp hvNotComp
              | @cons a b c hab rest ih =>
                by_cases hbComp : b ∈ D.component t
                · obtain ⟨z, q, hzAdh, hqsupp, hqCA⟩ :=
                    ih (fun w hw => hpVG w (List.mem_cons_of_mem a hw)) hbComp hvNotComp
                  refine ⟨z, SimpleGraph.Walk.cons hab q, hzAdh, ?_, ?_⟩
                  · intro w hw
                    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                    rcases hw with rfl | hw
                    · exact SimpleGraph.Walk.start_mem_support _
                    · exact List.mem_cons_of_mem a (hqsupp w hw)
                  · intro w hw
                    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                    rcases hw with rfl | hw
                    · exact Finset.mem_union_left _ huComp
                    · exact hqCA w hw
                · have hbVG : b ∈ VG := hpVG b (List.mem_cons_of_mem a rest.start_mem_support)
                  have hbAdh : b ∈ D.adhesion t := by
                    by_contra hbNotAdh
                    have hbout : b ∈ VG \ (D.component t ∪ D.adhesion t) :=
                      Finset.mem_sdiff.mpr ⟨hbVG, fun h => by
                        rcases Finset.mem_union.mp h with h | h
                        · exact hbComp h
                        · exact hbNotAdh h⟩
                    exact D.component_separation hD t a huComp b hbout hab
                  refine ⟨b, SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, hbAdh, ?_, ?_⟩
                  · intro w hw
                    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                      List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl
                    · exact SimpleGraph.Walk.start_mem_support _
                    · exact List.mem_cons_of_mem a rest.start_mem_support
                  · intro w hw
                    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                      List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl
                    · exact Finset.mem_union_left _ huComp
                    · exact Finset.mem_union_right _ hbAdh
            obtain ⟨z, q, hzAdh, hqsupp, hqCA⟩ := hex
            obtain ⟨w, hwq, hwS⟩ := hSsep.2 u hu z (hadh_sub_W hzAdh) q
              (fun x hx => hpVG x (hqsupp x hx))
            exact ⟨w, hqsupp w hwq, Finset.mem_inter.mpr ⟨hwS, hqCA w hwq⟩⟩
          · -- `u ∈ adh(t) ⊆ W`, so `u` itself must be in `S` (0-length walk)!
            obtain ⟨w, hwu, hwS⟩ := hSsep.2 u hu u (hadh_sub_W huAdh) SimpleGraph.Walk.nil
              (fun x hx => by
                simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hx
                exact hx ▸ hC.openNeigh_subset_vg hu)
            simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hwu
            have huS : u ∈ S := hwu ▸ hwS
            exact ⟨u, p.start_mem_support,
              Finset.mem_inter.mpr ⟨huS, Finset.mem_union_right _ huAdh⟩⟩
        have hle := hSmin S' hS'_sep
        have hsub : S' ⊆ S := Finset.inter_subset_left
        have heq : S' = S := Finset.eq_of_subset_of_card_le hsub hle
        rw [← heq]
        exact Finset.inter_subset_right
      -- Now check every appendix `t' ∈ App(W_pref)`.
      intro t' ht'A
      by_cases hteq : t' = t
      · -- Case `t' = t`.
        subst t'
        -- `N(C) ∩ adh(t) ⊆ S ∩ adh(t)`.
        have hNC_adh_sub : openNeigh G VG C ∩ D.adhesion t ⊆ S ∩ D.adhesion t := by
          intro v hv
          obtain ⟨hvNC, hvAdh⟩ := Finset.mem_inter.mp hv
          obtain ⟨w, hvw, hwS⟩ := hSsep.2 v hvNC v (hadh_sub_W hvAdh) SimpleGraph.Walk.nil
            (fun x hx => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hx
              exact hx ▸ hC.openNeigh_subset_vg hvNC)
          simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hvw
          exact Finset.mem_inter.mpr ⟨hvw ▸ hwS, hvAdh⟩
        have hdisj_ca : Disjoint (D.component t) (D.adhesion t) := by
          rw [Finset.disjoint_left]
          intro v hvc hva
          exact ((D.mem_component_iff).mp hvc).2 hva
        -- Partition `N(C)` and `S` across `cmp(t)` and `adh(t)`.
        have hNC_split : (openNeigh G VG C ∩ D.component t).card +
            (openNeigh G VG C ∩ D.adhesion t).card = (openNeigh G VG C).card := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_of_subset_left Finset.inter_subset_right
              (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj_ca)),
            ← Finset.inter_union_distrib_left,
            Finset.inter_eq_left.mpr hNC_sub]
        have hS_split : (S ∩ D.component t).card + (S ∩ D.adhesion t).card = S.card := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_of_subset_left Finset.inter_subset_right
              (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj_ca)),
            ← Finset.inter_union_distrib_left,
            Finset.inter_eq_left.mpr hS_sub]
        have hadh_le : (openNeigh G VG C ∩ D.adhesion t).card ≤ (S ∩ D.adhesion t).card :=
          Finset.card_le_card hNC_adh_sub
        have hcomp_ge : (S ∩ D.component t).card ≤ (openNeigh G VG C ∩ D.component t).card := by
          omega
        -- `X' ∩ cmp(t) ⊆ ((X ∩ cmp(t)) \ (N(C) ∩ cmp(t))) ∪ (S ∩ cmp(t))`.
        have hX'_sub : X' ∩ D.component t ⊆
            ((X ∩ D.component t) \ (openNeigh G VG C ∩ D.component t)) ∪ (S ∩ D.component t) := by
          intro v hv
          obtain ⟨hvX', hvComp⟩ := Finset.mem_inter.mp hv
          rcases Finset.mem_union.mp hvX' with hvXA | hvS
          · obtain ⟨hvX, hvA⟩ := Finset.mem_inter.mp hvXA
            have hvNotNC : v ∉ openNeigh G VG C := fun hvNC => by
              rcases Finset.mem_union.mp (hNCSB hvNC) with hvS | hvB
              · exact Finset.disjoint_left.mp hsep.2.1 hvA hvS
              · exact Finset.disjoint_left.mp hsep.2.2.2.1 hvA hvB
            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_inter.mpr ⟨hvX, hvComp⟩, fun h => hvNotNC (Finset.mem_inter.mp h).1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvS, hvComp⟩)
        have hNC_sub_X : openNeigh G VG C ∩ D.component t ⊆ X ∩ D.component t := fun v hv =>
          Finset.mem_inter.mpr ⟨hC.openNeigh_subset_X (Finset.mem_inter.mp hv).1,
            (Finset.mem_inter.mp hv).2⟩
        have hcard1 : (X' ∩ D.component t).card ≤
            (((X ∩ D.component t) \ (openNeigh G VG C ∩ D.component t)) ∪ (S ∩ D.component t)).card :=
          Finset.card_le_card hX'_sub
        have hcard2 :
            (((X ∩ D.component t) \ (openNeigh G VG C ∩ D.component t)) ∪ (S ∩ D.component t)).card ≤
            ((X ∩ D.component t) \ (openNeigh G VG C ∩ D.component t)).card + (S ∩ D.component t).card :=
          Finset.card_union_le _ _
        have hcard3 : ((X ∩ D.component t) \ (openNeigh G VG C ∩ D.component t)).card +
            (openNeigh G VG C ∩ D.component t).card = (X ∩ D.component t).card :=
          Finset.card_sdiff_add_card_eq_card hNC_sub_X
        have hXc : (X ∩ D.component t).card ≤ c := hsmall.2 t htA
        change (X' ∩ D.component t).card ≤ c
        omega
      · -- Case `t' ≠ t`: `S` is disjoint from `cmp(t')`!
        have hdisj_S : Disjoint S (D.component t') := by
          rw [Finset.disjoint_left]
          intro v hvS hvComp'
          rcases Finset.mem_union.mp (hS_sub hvS) with hvComp | hvAdh
          · exact Finset.disjoint_left.mp
              (D.disjoint_component_appendices hD hpref htA ht'A (Ne.symm hteq)) hvComp hvComp'
          · exact Finset.disjoint_left.mp
              (D.disjoint_component_bags_prefix hD hpref ht'A) hvComp' (hadh_sub_W hvAdh)
        have hsub : X' ∩ D.component t' ⊆ X ∩ D.component t' := by
          intro v hv
          obtain ⟨hvX', hvComp'⟩ := Finset.mem_inter.mp hv
          rcases Finset.mem_union.mp hvX' with hvXA | hvS
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvXA).1, hvComp'⟩
          · exact absurd hvComp' (Finset.disjoint_left.mp hdisj_S hvS)
        exact le_trans (Finset.card_le_card hsub) (hsmall.2 t' ht'A)
    · -- `W_pref = ∅`, so `App(W_pref) = ∅` vacuously.
      intro t' ht'A
      obtain ⟨_, p, hpW, _⟩ := (D.tree.mem_appendices_iff).mp ht'A
      exact absurd ⟨p, hpW⟩ hne

/-- Build the canonical triple separation `(A, S, B)` induced by an `(N, W)`-separator `S ⊆ VG`:
`B` is the set of vertices reachable from `N \ S` in `G[VG \ S]`, and `A = (VG \ S) \ B`. -/
private lemma exists_tripleSep_of_separator {G : SimpleGraph ℕ} {VG N W S : Finset ℕ}
    (hN : N ⊆ VG) (hW : W ⊆ VG)
    (hS : IsSimpleSeparatorIn G VG N W S) :
    ∃ A B : Finset ℕ, IsTripleSeparation G VG A S B ∧ W ⊆ A ∪ S ∧ N ⊆ S ∪ B := by
  classical
  let G' := G.induce ((VG \ S : Finset ℕ) : Set ℕ)
  let B : Finset ℕ := (VG \ S).filter fun v =>
    ∃ (hv : v ∈ VG \ S) (u : ℕ) (huN : u ∈ N) (hu : u ∈ VG \ S),
      G'.Reachable ⟨u, hu⟩ ⟨v, hv⟩
  let A : Finset ℕ := (VG \ S) \ B
  have hB_sub : B ⊆ VG \ S := Finset.filter_subset _ _
  have hA_sub : A ⊆ VG \ S := Finset.sdiff_subset
  refine ⟨A, B, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `A ∪ S ∪ B = VG`
    ext v
    simp only [Finset.mem_union, A, Finset.mem_sdiff]
    constructor
    · rintro ((⟨⟨hvVG, _⟩, _⟩ | hvS) | hvB)
      · exact hvVG
      · exact hS.1 hvS
      · exact (Finset.mem_sdiff.mp (hB_sub hvB)).1
    · intro hvVG
      by_cases hvS : v ∈ S
      · exact Or.inl (Or.inr hvS)
      · by_cases hvB : v ∈ B
        · exact Or.inr hvB
        · exact Or.inl (Or.inl ⟨⟨hvVG, hvS⟩, hvB⟩)
  · -- `Disjoint A S`
    rw [Finset.disjoint_left]
    intro v hvA hvS
    exact (Finset.mem_sdiff.mp (hA_sub hvA)).2 hvS
  · -- `Disjoint S B`
    rw [Finset.disjoint_left]
    intro v hvS hvB
    exact (Finset.mem_sdiff.mp (hB_sub hvB)).2 hvS
  · -- `Disjoint A B`
    exact Finset.sdiff_disjoint
  · -- No edges between `A` and `B`.
    intro u huA v hvB hadj
    have huVS : u ∈ VG \ S := hA_sub huA
    have huNotB : u ∉ B := (Finset.mem_sdiff.mp huA).2
    obtain ⟨_, hvVS, a, haN, haVS, hreach⟩ := Finset.mem_filter.mp hvB
    have hvu : G'.Adj ⟨v, hvVS⟩ ⟨u, huVS⟩ := hadj.symm
    have huB : u ∈ B := Finset.mem_filter.mpr
      ⟨huVS, huVS, a, haN, haVS, hreach.trans hvu.reachable⟩
    exact huNotB huB
  · -- `W ⊆ A ∪ S`
    intro w hwW
    by_cases hwS : w ∈ S
    · exact Finset.mem_union_right _ hwS
    · have hwVS : w ∈ VG \ S := Finset.mem_sdiff.mpr ⟨hW hwW, hwS⟩
      have hwNotB : w ∉ B := by
        intro hwB
        obtain ⟨_, _, a, haN, haVS, ⟨p⟩⟩ := Finset.mem_filter.mp hwB
        let q : G.Walk a w := p.map (SimpleGraph.Embedding.induce _).toHom
        have hqVG : ∀ x ∈ q.support, x ∈ VG := fun x hx =>
          (Finset.mem_sdiff.mp (RootedTD.mem_pred_of_mem_support_induce p hx)).1
        obtain ⟨x, hxq, hxS⟩ := hS.2 a haN w hwW q hqVG
        exact (Finset.mem_sdiff.mp (RootedTD.mem_pred_of_mem_support_induce p hxq)).2 hxS
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwVS, hwNotB⟩)
  · -- `N ⊆ S ∪ B`
    intro u huN
    by_cases huS : u ∈ S
    · exact Finset.mem_union_left _ huS
    · have huVS : u ∈ VG \ S := Finset.mem_sdiff.mpr ⟨hN huN, huS⟩
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨huVS, huVS, u, huN, huVS, SimpleGraph.Reachable.refl _⟩)

/-- **Lemma 4.7 (Closure Linkedness Lemma)** (`[Dyn2023, §4.2]`, `lem:closure-linkedness-lemma`):

Let `k, c ∈ ℕ`, `ω : ℕ → ℤ`, `(T, bag)` a rooted tree decomposition of `(G, VG)`, `T_pref` a
prefix of `T`, and `X` an `ω`-minimal `c`-small `k`-closure of `bags(T_pref)`.
Then for every connected component `C` of `G - X`, its open neighbourhood `N_G(C)` is `ω`-linked
into `bags(T_pref)`. -/
theorem lemma_4_7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG X C : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG)
    {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    {k c : ℕ} {ω : ℕ → ℤ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hC : IsConnComp G VG X C) :
    IsWeightLinked G VG ω (openNeigh G VG C) (D.bags W_pref) := by
  classical
  let W := D.bags W_pref
  let N := openNeigh G VG C
  have hWVG : W ⊆ VG := fun v hv => by
    obtain ⟨t, _, hvt⟩ := (D.mem_bags_iff).mp hv; exact hD.1 t hvt
  -- Proof by contradiction.
  intro S₀ hS₀VG hS₀sep
  by_contra hnot
  push Not at hnot
  -- Define "bad" `(N, W)`-separators: those violating the `ω`-linkedness inequality.
  let IsBad (S : Finset ℕ) : Prop :=
    IsSimpleSeparatorIn G VG N W S ∧
    (S.card < N.card ∨ (S.card = N.card ∧ ∑ v ∈ S, ω v < ∑ v ∈ N, ω v))
  have hbad₀ : IsBad S₀ := by
    refine ⟨⟨hS₀VG, hS₀sep⟩, ?_⟩
    by_cases hlt : S₀.card < N.card
    · exact Or.inl hlt
    · have hle : S₀.card ≤ N.card := hnot.1
      have heq : S₀.card = N.card := by omega
      exact Or.inr ⟨heq, hnot.2 heq.symm⟩
  -- Pick a bad `(N, W)`-separator `S` of minimum cardinality!
  have hex_n : ∃ n : ℕ, ∃ S : Finset ℕ, IsBad S ∧ S.card = n := ⟨S₀.card, S₀, hbad₀, rfl⟩
  let nMin := Nat.find hex_n
  obtain ⟨S, ⟨hSsep, hSbad⟩, hScard_eq⟩ := Nat.find_spec hex_n
  have hS_le_N : S.card ≤ N.card := by rcases hSbad with h | ⟨h, _⟩ <;> omega
  -- Any `(N, W)`-separator `S'` has `|S| ≤ |S'|` (if `|S'| < |S| ≤ |N|`, `S'` would be bad!).
  have hSmin : ∀ S' : Finset ℕ, IsSimpleSeparatorIn G VG N W S' → S.card ≤ S'.card := by
    intro S' hS'
    by_contra hlt
    have hlt' : S'.card < S.card := by omega
    have hbad' : IsBad S' := ⟨hS', Or.inl (lt_of_lt_of_le hlt' hS_le_N)⟩
    exact Nat.find_min hex_n (hScard_eq ▸ hlt') ⟨S', hbad', rfl⟩
  -- Induce the canonical separation `(A, S, B)` with `W ⊆ A ∪ S` and `N ⊆ S ∪ B`.
  obtain ⟨A, B, hsep, hWAS, hNCSB⟩ := exists_tripleSep_of_separator hC.openNeigh_subset_vg hWVG hSsep
  -- `S` is linked into `N`:
  -- any `(S, N)`-separator `S'` is also an `(N, W)`-separator, hence `|S'| ≥ |S|`.
  have hSlinked : IsLinked G VG S N := by
    intro S' hS'
    refine hSmin S' ⟨hS'.1, fun u huN v hvW p hpVG => ?_⟩
    obtain ⟨s, hs_supp, hsS⟩ := hSsep.2 u huN v hvW p hpVG
    let q := (p.takeUntil s hs_supp).reverse
    have hq_sub : ∀ w ∈ q.support, w ∈ p.support := fun w hw => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
      exact SimpleGraph.Walk.support_takeUntil_subset_support p hs_supp hw
    obtain ⟨w, hwq, hwS'⟩ := hS'.2 s hsS u huN q (fun x hx => hpVG x (hq_sub x hx))
    exact ⟨w, hq_sub w hwq, hwS'⟩
  -- Construct `X' := (X ∩ A) ∪ S` and apply Claim 4.10 and Claim 4.11.
  let X' := (X ∩ A) ∪ S
  have hclos' : IsKClosure G VG k W X' :=
    claim_4_10 hmin.1 hC hsep hWAS hNCSB hSlinked
  have hsmall' : IsCSmall D W_pref c X' :=
    claim_4_11 hD hpref hmin.2.1 hC hsep hWAS hNCSB hSsep hSmin hS_le_N
  -- Compare `(|X'|, ω(X'))` against `(|X|, ω(X))` to contradict `ω`-minimality of `X`!
  -- Decompose `X = (X ∩ A) ⊔ (X ∩ (S ∪ B))` and `X' = (X ∩ A) ⊔ S`.
  have hdisj_XAS : Disjoint (X ∩ A) S :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right hsep.2.1
  have hdisj_XASB : Disjoint (X ∩ A) (X ∩ (S ∪ B)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvA := (Finset.mem_inter.mp hv1).2
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv2).2 with hvS | hvB
    · exact Finset.disjoint_left.mp hsep.2.1 hvA hvS
    · exact Finset.disjoint_left.mp hsep.2.2.2.1 hvA hvB
  have hX_split : X = (X ∩ A) ∪ (X ∩ (S ∪ B)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hvX
      have hvVG : v ∈ VG := hmin.1.2.1 hvX
      rw [← hsep.1] at hvVG
      rcases Finset.mem_union.mp hvVG with hvAS | hvB
      · rcases Finset.mem_union.mp hvAS with hvA | hvS
        · exact Or.inl ⟨hvX, hvA⟩
        · exact Or.inr ⟨hvX, Or.inl hvS⟩
      · exact Or.inr ⟨hvX, Or.inr hvB⟩
    · rintro (⟨hvX, _⟩ | ⟨hvX, _⟩) <;> exact hvX
  have hN_sub_XSB : N ⊆ X ∩ (S ∪ B) := Finset.subset_inter hC.openNeigh_subset_X hNCSB
  have hcard_X : X.card = (X ∩ A).card + (X ∩ (S ∪ B)).card := by
    conv_lhs => rw [hX_split]
    exact Finset.card_union_of_disjoint hdisj_XASB
  have hcard_X' : X'.card = (X ∩ A).card + S.card :=
    Finset.card_union_of_disjoint hdisj_XAS
  have hcard_N_le : N.card ≤ (X ∩ (S ∪ B)).card := Finset.card_le_card hN_sub_XSB
  have hopt := hmin.2.2 X' hclos' hsmall'
  rcases hSbad with hSlt | ⟨hSeq, hSw⟩
  · -- `|S| < |N| ≤ |X ∩ (S ∪ B)|`, so `|X'| < |X|`, contradicting `hopt`.
    rcases hopt with h1 | ⟨h1, _⟩ <;> omega
  · -- `|S| = |N|` and `ω(S) < ω(N)`.
    rcases hopt with h1 | ⟨h1, h2⟩
    · omega
    · -- `|X'| = |X|` forces `|X ∩ (S ∪ B)| = |N|`, hence `X ∩ (S ∪ B) = N`!
      have hEq_XSB : N = X ∩ (S ∪ B) :=
        Finset.eq_of_subset_of_card_le hN_sub_XSB (by omega)
      have hsum_X : ∑ v ∈ X, ω v = (∑ v ∈ X ∩ A, ω v) + ∑ v ∈ N, ω v := by
        conv_lhs => rw [hX_split]
        rw [Finset.sum_union hdisj_XASB, ← hEq_XSB]
      have hsum_X' : ∑ v ∈ X', ω v = (∑ v ∈ X ∩ A, ω v) + ∑ v ∈ S, ω v :=
        Finset.sum_union hdisj_XAS
      omega

end MinorDecomp.Dyn
