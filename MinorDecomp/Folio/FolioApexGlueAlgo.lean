/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.ApexGridDefs
public import MinorDecomp.Folio.Exchange
public import MinorDecomp.Wram.Incidence
public import WordRAM.Module
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Component Gluing and Folio Exchange (the apex-or-folio step of Lemma 14.1, completion step)

This file implements and verifies the component-gluing step used in our formalization of the
rooted-minor subroutine of Section 14 (Lemma 14.1, which the paper obtains from
`[KPS, Theorem 3.8]`), combining the component tree decompositions on `U_i ⊆ C_i` under a root bag
`X` and preserving the detail-`d` folio on `X` via `lemma_14_2_assemble`.

It provides:
1. **Folio preservation under component gluing (`folioOn_glue_components`):**
   Using **Lemma 14.2** (`lemma_14_2_assemble` in `MinorDecomp.Folio.Exchange`), proves that if
   `C_0, …, C_{r-1}` partition `V(G) \ X` with no cross-edges between distinct components, and
   each surviving subset `U_i ⊆ C_i` satisfies `folioOn G (X ∪ U_i) X d = folioOn G (X ∪ C_i) X d`,
   then `U = X ∪ ⋃_i U_i` satisfies `folioOn G U X d = folio G X d`.
2. **Tree-decomposition gluing (`glueTreeDecomps`, `glueTreeDecomps_valid`):**
   Prepends root bag `X`, adds `X` to every bag of each component tree decomposition `D_i` on
   `U_i`, shifts tree edges by `compOff Ds i`, and attaches each component's node `0` to the root
   `0` (handling `r = 0` cleanly as the single-bag decomposition `[X]`). Proves
   `IsInducedTreeDecomp G U D` and `D.WidthAtMost (w_comp + X.length)`.
3. **Verified parameter-free Word-RAM module (`folioApexGlueMod`):**
   Streams `0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode` directly from `X`,
   component surviving vertex lists `Us`, and encoded component tree decompositions `(Ds i).encode`
   in deterministic `O((|X| + 1) * (∑ (Ds i).encode.length + |U| + 1))` time with zero baked-in
   parameters (`folioApexGlueMod_noRand`, `folioApexGlueMod_names_nodup`, `folioApexGlueMod_meets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

namespace FolioApexGlue

/-! ## Section 1: Folio preservation under component gluing via Lemma 14.2 -/

private lemma reachable_map_induce_glue {G H : SimpleGraph ℕ} {S T : Finset ℕ}
    (f : ℕ → ℕ)
    (hf_mem : ∀ v ∈ S, f v ∈ T)
    (hf_adj : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj (f a) (f b))
    {a b : (S : Set ℕ)}
    (hr : (G.induce (S : Set ℕ)).Reachable a b) :
    (H.induce (T : Set ℕ)).Reachable ⟨f a.1, hf_mem a.1 a.2⟩ ⟨f b.1, hf_mem b.1 b.2⟩ := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v _ hadj _ ih =>
    have hstep : (H.induce (T : Set ℕ)).Adj ⟨f u.1, hf_mem u.1 u.2⟩ ⟨f v.1, hf_mem v.1 v.2⟩ :=
      hf_adj u.1 u.2 v.1 v.2 hadj
    exact hstep.reachable.trans ih

/-- Graph-isomorphism invariance between `folioVia G₁ X φ hφ d` and `folioOn G₂ U X d`:
if `f` is a bijection from `{0, …, G₁.n - 1}` onto `U ⊆ V(G₂)` preserving adjacency and
mapping `φ x` to `x` for all `x ∈ X`, then `folioVia G₁ X φ hφ d = folioOn G₂ U X d`. -/
theorem folioVia_eq_folioOn_of_iso {G₁ G₂ : Graph} {U X : Finset ℕ}
    {φ : ℕ → ℕ} (hφ : Set.InjOn φ X) (f : ℕ → ℕ)
    (hf_mem : ∀ v < G₁.n, f v < G₂.n ∧ f v ∈ U)
    (hf_inj : Set.InjOn f (Set.Iio G₁.n))
    (hf_surj : ∀ u ∈ U, ∃ v < G₁.n, f v = u)
    (hf_adj : ∀ u < G₁.n, ∀ v < G₁.n, G₁.adj.Adj u v ↔ G₂.adj.Adj (f u) (f v))
    (hf_X : ∀ x ∈ X, φ x < G₁.n ∧ f (φ x) = x)
    (d : ℕ) :
    folioVia G₁ X φ hφ d = folioOn G₂ U X d := by
  classical
  ext c
  refine Quotient.inductionOn c fun R => ?_
  change (R.detail ≤ d ∧ (R.map φ hφ).HasModel G₁) ↔ (R.detail ≤ d ∧ R.HasModelOn G₂ U)
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨M⟩
    refine ⟨{
      branch := fun u => (M.branch u).image f
      branch_subset := fun u w hw => by
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        exact (hf_mem v (M.branch_subset u v hv)).1
      branch_connected := fun u => by
        obtain ⟨v₀, hv₀⟩ := M.branch_nonempty u
        have : Nonempty ((M.branch u).image f : Set ℕ) :=
          ⟨⟨f v₀, Finset.mem_image_of_mem f hv₀⟩⟩
        refine ⟨fun a b => ?_⟩
        rcases Finset.mem_image.mp a.2 with ⟨va, hva, haeq⟩
        rcases Finset.mem_image.mp b.2 with ⟨vb, hvb, hbeq⟩
        have hr := (M.branch_connected u).preconnected ⟨va, hva⟩ ⟨vb, hvb⟩
        have hr' := reachable_map_induce_glue f
          (fun v hv => Finset.mem_image_of_mem f hv)
          (fun x hx y hy hxy => (hf_adj x (M.branch_subset u x hx) y (M.branch_subset u y hy)).mp hxy) hr
        simpa [Subtype.ext_iff, haeq, hbeq] using hr'
      branch_disjoint := fun u v huv => by
        rw [Finset.disjoint_left]
        intro w hwu hwv
        rcases Finset.mem_image.mp hwu with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hwv with ⟨b, hb, hba⟩
        have hab : a = b := hf_inj (M.branch_subset u a ha) (M.branch_subset v b hb) hba.symm
        subst hab
        exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) ha hb
      branch_inter_names := fun u => by
        ext x
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hxX⟩
          have ha_lt := M.branch_subset u a ha
          have hφ_lt := (hf_X (f a) hxX).1
          have hφ_eq := (hf_X (f a) hxX).2
          have ha_eq : a = φ (f a) := hf_inj ha_lt hφ_lt hφ_eq.symm
          have hmem : φ (f a) ∈ M.branch u ∩ X.image φ :=
            Finset.mem_inter.mpr ⟨ha_eq ▸ ha, Finset.mem_image_of_mem φ hxX⟩
          rw [M.branch_inter_names u] at hmem
          rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
          have hyX := R.label_subset u hy
          exact (hφ hyX hxX hyEq) ▸ hy
        · intro hx
          have hxX := R.label_subset u hx
          have hmem : φ x ∈ (R.map φ hφ).label u := Finset.mem_image_of_mem φ hx
          rw [← M.branch_inter_names u] at hmem
          exact ⟨⟨φ x, (Finset.mem_inter.mp hmem).1, (hf_X x hxX).2⟩, hxX⟩
      has_join := fun u v huv => by
        obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
        obtain ⟨_, e, he, hj⟩ := (hf_adj a (M.branch_subset u a ha) b (M.branch_subset v b hb)).mp hab
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        exact ⟨⟨idx, hidx⟩, f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb, hj⟩ },
      fun u w hw => by
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        exact (hf_mem v (M.branch_subset u v hv)).2⟩
  · rintro ⟨M, hMU⟩
    let finv (w : ℕ) : ℕ := if hw : w ∈ U then (hf_surj w hw).choose else 0
    have hfinv_lt : ∀ w ∈ U, finv w < G₁.n ∧ f (finv w) = w := fun w hw => by
      dsimp only [finv]; rw [dite_eq_left hw]; exact (hf_surj w hw).choose_spec
    have hfinv_X : ∀ x ∈ X, finv x = φ x := fun x hx => by
      have hxU : x ∈ U := (hf_mem (φ x) (hf_X x hx).1).2 |> fun h => (hf_X x hx).2 ▸ h
      exact hf_inj (hfinv_lt x hxU).1 (hf_X x hx).1 ((hfinv_lt x hxU).2.trans (hf_X x hx).2.symm)
    refine ⟨RowModel.mkOfAdj
      (branch := fun u => (M.branch u).image finv)
      (branch_subset := fun u v hv => by
        rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
        exact (hfinv_lt w (hMU u hw)).1)
      (branch_connected := fun u => by
        obtain ⟨w₀, hw₀⟩ := M.branch_nonempty u
        have : Nonempty ((M.branch u).image finv : Set ℕ) :=
          ⟨⟨finv w₀, Finset.mem_image_of_mem finv hw₀⟩⟩
        refine ⟨fun a b => ?_⟩
        rcases Finset.mem_image.mp a.2 with ⟨wa, hwa, haeq⟩
        rcases Finset.mem_image.mp b.2 with ⟨wb, hwb, hbeq⟩
        have hr := (M.branch_connected u).preconnected ⟨wa, hwa⟩ ⟨wb, hwb⟩
        have hr' := reachable_map_induce_glue finv
          (fun w hw => Finset.mem_image_of_mem finv hw)
          (fun x hx y hy hxy => (hf_adj (finv x) (hfinv_lt x (hMU u hx)).1
            (finv y) (hfinv_lt y (hMU u hy)).1).mpr
            (by rw [(hfinv_lt x (hMU u hx)).2, (hfinv_lt y (hMU u hy)).2]; exact hxy)) hr
        simpa [Subtype.ext_iff, haeq, hbeq] using hr')
      (branch_disjoint := fun u v huv => by
        rw [Finset.disjoint_left]
        intro a hau hav
        rcases Finset.mem_image.mp hau with ⟨wa, hwa, rfl⟩
        rcases Finset.mem_image.mp hav with ⟨wb, hwb, hEq⟩
        have hwab : wa = wb := by
          rw [← (hfinv_lt wa (hMU u hwa)).2, ← (hfinv_lt wb (hMU v hwb)).2, hEq]
        subst hwab
        exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) hwa hwb)
      (branch_inter_names := fun u => by
        ext v
        simp only [Row.map, Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, ⟨x, hxX, hxv⟩⟩
          have hwx : w = x := by
            rw [← (hfinv_lt w (hMU u hw)).2, ← hxv, (hf_X x hxX).2]
          subst hwx
          have hwL : w ∈ R.label u := by
            rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨hw, hxX⟩
          exact ⟨w, hwL, hfinv_X w hxX |>.symm⟩
        · rintro ⟨x, hxL, rfl⟩
          have hxX := R.label_subset u hxL
          have hxM : x ∈ M.branch u := by
            have : x ∈ M.branch u ∩ X := by rw [M.branch_inter_names u]; exact hxL
            exact (Finset.mem_inter.mp this).1
          exact ⟨⟨x, hxM, hfinv_X x hxX⟩, ⟨x, hxX, rfl⟩⟩)
      (has_adj := fun u v huv => by
        obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
        exact ⟨finv a, Finset.mem_image_of_mem finv ha, finv b, Finset.mem_image_of_mem finv hb,
          (hf_adj (finv a) (hfinv_lt a (hMU u ha)).1 (finv b) (hfinv_lt b (hMU v hb)).1).mpr
            (by rw [(hfinv_lt a (hMU u ha)).2, (hfinv_lt b (hMU v hb)).2]; exact hab)⟩)⟩

/-- Helper: reindexing `folioVia` along a bijection on the terminal set `X ≃ X'`. -/
private theorem folioVia_eq_of_folio_image {G₁ G₂ : Graph} {X : Finset ℕ}
    {φ : ℕ → ℕ} (hφ : Set.InjOn φ X) (d : ℕ)
    (h : folio G₁ (X.image φ) d = folio G₂ (X.image φ) d) :
    folioVia G₁ X φ hφ d = folioVia G₂ X φ hφ d := by
  rw [folioVia_eq_iff]
  intro R hdet
  have hdet' : (R.map φ hφ).detail ≤ d := by
    have : (R.map φ hφ).detail = R.detail := by
      unfold Row.detail Row.map
      congr 1; ext u; simp
    wr_omega
  exact (folio_eq_iff.mp h) (R.map φ hφ) hdet'

/-- Build the `Piece` corresponding to `G[X ∪ S]` with terminal names
`Finset.range (inducedSubgraph G X).n`. -/
private def compPiece {G : Graph} (hG : G.IsValid) {X : Finset ℕ} (hX : X ⊆ Finset.range G.n)
    (S : Finset ℕ) (hS : S ⊆ Finset.range G.n) :
    Piece (Finset.range (inducedSubgraph G X).n) where
  graph := inducedSubgraph G (X ∪ S)
  portVert j := inducedNewId (X ∪ S) ((inducedOrigV G X).getD j 0)
  valid := inducedSubgraph_isValid hG (X ∪ S)
  portVert_lt j hj := by
    obtain ⟨hjG, hjX⟩ := inducedOrigV_getD_mem (Finset.mem_range.mp hj)
    exact inducedNewId_lt hjG (Finset.mem_union_left S hjX)
  portVert_inj := by
    intro a ha b hb hEq
    obtain ⟨haG, haX⟩ := inducedOrigV_getD_mem (Finset.mem_range.mp ha)
    obtain ⟨hbG, hbX⟩ := inducedOrigV_getD_mem (Finset.mem_range.mp hb)
    have hXS : X ∪ S ⊆ Finset.range G.n := Finset.union_subset hX hS
    have horig : (inducedOrigV G X).getD a 0 = (inducedOrigV G X).getD b 0 :=
      inducedNewId_injOn hXS Finset.Subset.rfl
        (Finset.mem_union_left S haX) (Finset.mem_union_left S hbX) hEq
    have h1 := inducedNewId_origV_getD (Finset.mem_range.mp ha)
    have h2 := inducedNewId_origV_getD (Finset.mem_range.mp hb)
    rw [← h1, ← h2, horig]

/-- The `Piece.folio` of `compPiece hG hX S hS` agrees with `folioOn G (X ∪ S) X d` up to
reindexing `X` by `inducedNewId X`. -/
private theorem compPiece_folio_eq_iff {G : Graph} (hG : G.IsValid) {X : Finset ℕ}
    (hX : X ⊆ Finset.range G.n) {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ Finset.range G.n) (hS₂ : S₂ ⊆ Finset.range G.n) (d : ℕ)
    (hfol : folioOn G (X ∪ S₁) X d = folioOn G (X ∪ S₂) X d) :
    (compPiece hG hX S₁ hS₁).folio d = (compPiece hG hX S₂ hS₂).folio d := by
  let X' := Finset.range (inducedSubgraph G X).n
  have hmem_X : ∀ x ∈ X, inducedNewId X x ∈ X' := fun x hx =>
    Finset.mem_range.mpr (inducedNewId_lt (Finset.mem_range.mp (hX hx)) hx)
  have h1 : folioVia (inducedSubgraph G (X ∪ S₁)) X (inducedNewId (X ∪ S₁))
      (inducedNewId_injOn (Finset.union_subset hX hS₁) Finset.subset_union_left) d =
      folioVia (inducedSubgraph G (X ∪ S₂)) X (inducedNewId (X ∪ S₂))
      (inducedNewId_injOn (Finset.union_subset hX hS₂) Finset.subset_union_left) d := by
    rw [folioVia_inducedSubgraph_eq_folioOn hG (Finset.union_subset hX hS₁) Finset.subset_union_left d,
      folioVia_inducedSubgraph_eq_folioOn hG (Finset.union_subset hX hS₂) Finset.subset_union_left d,
      hfol]
  rw [Piece.folio, Piece.folio, folioVia_eq_iff]
  intro R hdet
  -- Pull `R : Row X'` back to `R₀ : Row X` along `j ↦ (inducedOrigV G X).getD j 0`.
  have hφ_inj : Set.InjOn (fun j => (inducedOrigV G X).getD j 0) X' := by
    intro a ha b hb hEq
    dsimp only at hEq
    have h1' := inducedNewId_origV_getD (Finset.mem_range.mp ha)
    have h2' := inducedNewId_origV_getD (Finset.mem_range.mp hb)
    rw [← h1', ← h2', hEq]
  have himg : X'.image (fun j => (inducedOrigV G X).getD j 0) = X := by
    ext x
    simp only [Finset.mem_image, X', Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact (inducedOrigV_getD_mem hj).2
    · intro hx
      exact ⟨inducedNewId X x, inducedNewId_lt (Finset.mem_range.mp (hX hx)) hx,
        inducedOrigV_getD_newId (Finset.mem_range.mp (hX hx)) hx⟩
  let R₀ : Row X :=
    { n := R.n
      graph := R.graph
      label := fun u => (R.label u).image (fun j => (inducedOrigV G X).getD j 0)
      label_subset := fun u x hx => by
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact (inducedOrigV_getD_mem (Finset.mem_range.mp (R.label_subset u hj))).2
      label_disjoint := fun u v huv => by
        rw [Finset.disjoint_left]
        intro x hxu hxv
        rcases Finset.mem_image.mp hxu with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hxv with ⟨b, hb, hba⟩
        have hab : a = b := hφ_inj (R.label_subset u ha) (R.label_subset v hb) hba.symm
        subst hab
        exact Finset.disjoint_left.mp (R.label_disjoint u v huv) ha hb }
  have hdet₀ : R₀.detail ≤ d := by
    have : R₀.detail = R.detail := by
      unfold Row.detail R₀; congr 1; ext u; simp
    wr_omega
  have hmap_eq : ∀ (S : Finset ℕ) (hS : S ⊆ Finset.range G.n),
      (R.map (compPiece hG hX S hS).portVert (compPiece hG hX S hS).portVert_inj).HasModel
        (inducedSubgraph G (X ∪ S)) ↔
      (R₀.map (inducedNewId (X ∪ S))
        (inducedNewId_injOn (Finset.union_subset hX hS) Finset.subset_union_left)).HasModel
        (inducedSubgraph G (X ∪ S)) := by
    intro S hS
    have hlab : ∀ u, (R.map (compPiece hG hX S hS).portVert (compPiece hG hX S hS).portVert_inj).label u =
        (R₀.map (inducedNewId (X ∪ S))
          (inducedNewId_injOn (Finset.union_subset hX hS) Finset.subset_union_left)).label u := by
      intro u
      simp [Row.map, R₀, compPiece, Finset.image_image, Function.comp_def]
    have himg_port : X'.image (compPiece hG hX S hS).portVert = X.image (inducedNewId (X ∪ S)) := by
      ext y
      simp only [Finset.mem_image, compPiece]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, (inducedOrigV_getD_mem (Finset.mem_range.mp hj)).2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨inducedNewId X x, hmem_X x hx, by
          rw [inducedOrigV_getD_newId (Finset.mem_range.mp (hX hx)) hx]⟩
    constructor
    · rintro ⟨M⟩
      refine ⟨⟨M.branch, M.branch_subset, M.branch_connected, M.branch_disjoint, fun u => ?_, M.has_join⟩⟩
      rw [← hlab u, ← himg_port]; exact M.branch_inter_names u
    · rintro ⟨M⟩
      refine ⟨⟨M.branch, M.branch_subset, M.branch_connected, M.branch_disjoint, fun u => ?_, M.has_join⟩⟩
      rw [hlab u, himg_port]; exact M.branch_inter_names u
  change (R.map _ _).HasModel (inducedSubgraph G (X ∪ S₁)) ↔
    (R.map _ _).HasModel (inducedSubgraph G (X ∪ S₂))
  rw [hmap_eq S₁ hS₁, hmap_eq S₂ hS₂]
  exact (folioVia_eq_iff.mp h1) R₀ hdet₀

/-- Isomorphism between `assemble (inducedSubgraph G X) (fun _ => X') (fun i => compPiece hG hX (S i) (hS i))`
and `G[X ∪ ⋃_i S i]` when `S : Fin r → Finset ℕ` are pairwise disjoint, disjoint from `X`, and have
no cross-edges in `G`. -/
private theorem assemble_compPieces_folio {G : Graph} (hG : G.IsValid) {X : Finset ℕ}
    (hX : X ⊆ Finset.range G.n) {r : ℕ} (S : Fin r → Finset ℕ)
    (hS_sub : ∀ i, S i ⊆ Finset.range G.n)
    (hS_disjX : ∀ i, Disjoint (S i) X)
    (hS_disj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hS_noCross : ∀ i j, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, ¬ G.adj.Adj u v)
    (d : ℕ) :
    let CtxG := inducedSubgraph G X
    let X' := Finset.range CtxG.n
    let P : ∀ _ : Fin r, Piece X' := fun i => compPiece hG hX (S i) (hS_sub i)
    let U := X ∪ Finset.univ.biUnion S
    folioVia (assemble CtxG (fun _ => X') P) X (inducedNewId X)
      (inducedNewId_injOn hX Finset.Subset.rfl) d = folioOn G U X d := by
  classical
  intro CtxG X' P U
  have hCtxV : CtxG.IsValid := inducedSubgraph_isValid hG X
  have hports : ∀ _ : Fin r, X' ⊆ Finset.range CtxG.n := fun _ => Finset.Subset.rfl
  let A := assemble_assembly hCtxV (fun _ => X') P hports
  let G_asm := assemble CtxG (fun _ => X') P
  -- Define `f : V(G_asm) → U`: context vertex `j < CtxG.n` maps to `origX[j]`,
  -- and private vertex `A.emb i v` maps to `orig(X ∪ S i)[v]`.
  let f (w : ℕ) : ℕ :=
    if hw : w < CtxG.n then (inducedOrigV G X).getD w 0
    else if hex : ∃ i : Fin r, ∃ v < (P i).graph.n, A.emb i v = w then
      let i := hex.choose
      let v := hex.choose_spec.choose
      (inducedOrigV G (X ∪ S i)).getD v 0
    else 0
  have hf_ctx : ∀ j < CtxG.n, f j = (inducedOrigV G X).getD j 0 := fun j hj => by
    dsimp only [f]; rw [dite_eq_left hj]
  have hf_emb : ∀ (i : Fin r) (v : ℕ) (hv : v < (P i).graph.n),
      f (A.emb i v) = (inducedOrigV G (X ∪ S i)).getD v 0 := by
    intro i v hv
    by_cases hctx : A.emb i v < CtxG.n
    · rw [hf_ctx _ hctx]
      have hmemC : A.emb i v ∈ (Context.ofGraph CtxG hCtxV).verts := Finset.mem_range.mpr hctx
      obtain ⟨p, hp, hpv⟩ := (A.emb_mem_ctx i v hv).mp hmemC
      have hpeq : A.emb i v = p := by rw [← hpv, A.emb_port i p hp]
      rw [hpeq, ← hpv]
      obtain ⟨hpG, hpX⟩ := inducedOrigV_getD_mem (Finset.mem_range.mp hp)
      exact (inducedOrigV_getD_newId hpG (Finset.mem_union_left (S i) hpX)).symm
    · have hex : ∃ i' : Fin r, ∃ v' < (P i').graph.n, A.emb i' v' = A.emb i v := ⟨i, v, hv, rfl⟩
      dsimp only [f]
      rw [dite_eq_right hctx, dite_eq_left hex]
      have huniq : ∀ (i' : Fin r) (v' : ℕ), v' < (P i').graph.n → A.emb i' v' = A.emb i v →
          (inducedOrigV G (X ∪ S i')).getD v' 0 = (inducedOrigV G (X ∪ S i)).getD v 0 := by
        intro i' v' hv' heq'
        have hpriv : A.emb i' v' ∉ (Context.ofGraph CtxG hCtxV).verts := by
          rw [heq']; simp [Context.ofGraph, hctx]
        have hii : i' = i := A.private_unique hv' hv hpriv heq'
        subst hii
        have hvv : v' = v := A.emb_inj i' hv' hv heq'
        subst hvv
        rfl
      exact huniq hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2
  have hf_mem : ∀ w < G_asm.n, f w < G.n ∧ f w ∈ U := by
    intro w hw
    rcases A.vert_cover w hw with hctx | ⟨i, v, hv, rfl⟩
    · have hj : w < CtxG.n := Finset.mem_range.mp hctx
      rw [hf_ctx w hj]
      obtain ⟨h1, h2⟩ := inducedOrigV_getD_mem hj
      exact ⟨h1, Finset.mem_union_left _ h2⟩
    · rw [hf_emb i v hv]
      obtain ⟨h1, h2⟩ := inducedOrigV_getD_mem hv
      refine ⟨h1, ?_⟩
      rcases Finset.mem_union.mp h2 with h2X | h2S
      · exact Finset.mem_union_left _ h2X
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h2S⟩)
  have hf_priv_S : ∀ (i : Fin r) (v : ℕ) (hv : v < (P i).graph.n),
      A.emb i v ∉ (Context.ofGraph CtxG hCtxV).verts →
      (inducedOrigV G (X ∪ S i)).getD v 0 ∈ S i := by
    intro i v hv hpriv
    obtain ⟨hvG, hvXS⟩ := inducedOrigV_getD_mem hv
    rcases Finset.mem_union.mp hvXS with hvX | hvS
    · exfalso; apply hpriv
      have hp : inducedNewId X ((inducedOrigV G (X ∪ S i)).getD v 0) ∈ X' :=
        Finset.mem_range.mpr (inducedNewId_lt hvG hvX)
      refine (A.emb_mem_ctx i v hv).mpr ⟨inducedNewId X ((inducedOrigV G (X ∪ S i)).getD v 0), hp, ?_⟩
      change inducedNewId (X ∪ S i) ((inducedOrigV G X).getD (inducedNewId X ((inducedOrigV G (X ∪ S i)).getD v 0)) 0) = v
      rw [inducedOrigV_getD_newId hvG hvX, inducedNewId_origV_getD hv]
    · exact hvS
  have hf_inj : Set.InjOn f (Set.Iio G_asm.n) := by
    intro a ha b hb hEq
    rcases A.vert_cover a ha with haC | ⟨i, va, hva, rfl⟩
    · have ha' : a < CtxG.n := Finset.mem_range.mp haC
      rw [hf_ctx a ha'] at hEq
      obtain ⟨haG, haX⟩ := inducedOrigV_getD_mem ha'
      rcases A.vert_cover b hb with hbC | ⟨j, vb, hvb, rfl⟩
      · have hb' : b < CtxG.n := Finset.mem_range.mp hbC
        rw [hf_ctx b hb'] at hEq
        have h1 := inducedNewId_origV_getD ha'
        have h2 := inducedNewId_origV_getD hb'
        rw [← h1, ← h2, hEq]
      · by_cases hbc : A.emb j vb ∈ (Context.ofGraph CtxG hCtxV).verts
        · have hb' : A.emb j vb < CtxG.n := Finset.mem_range.mp hbc
          rw [hf_ctx _ hb'] at hEq
          have h1 := inducedNewId_origV_getD ha'
          have h2 := inducedNewId_origV_getD hb'
          rw [← h1, ← h2, hEq]
        · rw [hf_emb j vb hvb] at hEq
          exact absurd (hEq ▸ haX) (Finset.disjoint_left.mp (hS_disjX j) (hf_priv_S j vb hvb hbc))
    · by_cases hac : A.emb i va ∈ (Context.ofGraph CtxG hCtxV).verts
      · have ha' : A.emb i va < CtxG.n := Finset.mem_range.mp hac
        rw [hf_ctx _ ha'] at hEq
        obtain ⟨_, haX⟩ := inducedOrigV_getD_mem ha'
        rcases A.vert_cover b hb with hbC | ⟨j, vb, hvb, rfl⟩
        · have hb' : b < CtxG.n := Finset.mem_range.mp hbC
          rw [hf_ctx b hb'] at hEq
          have h1 := inducedNewId_origV_getD ha'
          have h2 := inducedNewId_origV_getD hb'
          rw [← h1, ← h2, hEq]
        · by_cases hbc : A.emb j vb ∈ (Context.ofGraph CtxG hCtxV).verts
          · have hb' : A.emb j vb < CtxG.n := Finset.mem_range.mp hbc
            rw [hf_ctx _ hb'] at hEq
            have h1 := inducedNewId_origV_getD ha'
            have h2 := inducedNewId_origV_getD hb'
            rw [← h1, ← h2, hEq]
          · rw [hf_emb j vb hvb] at hEq
            exact absurd (hEq ▸ haX) (Finset.disjoint_left.mp (hS_disjX j) (hf_priv_S j vb hvb hbc))
      · rw [hf_emb i va hva] at hEq
        have haS := hf_priv_S i va hva hac
        rcases A.vert_cover b hb with hbC | ⟨j, vb, hvb, rfl⟩
        · have hb' : b < CtxG.n := Finset.mem_range.mp hbC
          rw [hf_ctx b hb'] at hEq
          exact absurd (hEq.symm ▸ (inducedOrigV_getD_mem hb').2) (Finset.disjoint_left.mp (hS_disjX i) haS)
        · by_cases hbc : A.emb j vb ∈ (Context.ofGraph CtxG hCtxV).verts
          · have hb' : A.emb j vb < CtxG.n := Finset.mem_range.mp hbc
            rw [hf_ctx _ hb'] at hEq
            exact absurd (hEq.symm ▸ (inducedOrigV_getD_mem hb').2) (Finset.disjoint_left.mp (hS_disjX i) haS)
          · rw [hf_emb j vb hvb] at hEq
            have hbS := hf_priv_S j vb hvb hbc
            have hij : i = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj i j hne) haS (hEq ▸ hbS)
            subst hij
            have hvv : va = vb := by
              have h1 := inducedNewId_origV_getD hva
              have h2 := inducedNewId_origV_getD hvb
              rw [← h1, ← h2, hEq]
            subst hvv; rfl
  have hf_surj : ∀ u ∈ U, ∃ w < G_asm.n, f w = u := by
    intro u hu
    rcases Finset.mem_union.mp hu with huX | huS
    · have huG := Finset.mem_range.mp (hX huX)
      have hj : inducedNewId X u < CtxG.n := inducedNewId_lt huG huX
      exact ⟨inducedNewId X u, A.ctx_lt _ (Finset.mem_range.mpr hj),
        by rw [hf_ctx _ hj, inducedOrigV_getD_newId huG huX]⟩
    · rcases Finset.mem_biUnion.mp huS with ⟨i, _, hui⟩
      have huG := Finset.mem_range.mp (hS_sub i hui)
      have hv : inducedNewId (X ∪ S i) u < (P i).graph.n :=
        inducedNewId_lt huG (Finset.mem_union_right X hui)
      exact ⟨A.emb i (inducedNewId (X ∪ S i) u), A.emb_lt i _ hv,
        by rw [hf_emb i _ hv, inducedOrigV_getD_newId huG (Finset.mem_union_right X hui)]⟩
  have hf_adj : ∀ a < G_asm.n, ∀ b < G_asm.n, G_asm.adj.Adj a b ↔ G.adj.Adj (f a) (f b) := by
    intro a ha b hb
    constructor
    · intro hab
      rcases (A.adj_iff a b).mp hab with hctx | ⟨i, u, hu, v, hv, huv, rfl, rfl⟩
      · obtain ⟨ha', hb'⟩ := (Context.ofGraph CtxG hCtxV).adj_verts a b hctx
        rw [hf_ctx a (Finset.mem_range.mp ha'), hf_ctx b (Finset.mem_range.mp hb')]
        exact (inducedSubgraph_adj_iff hG (Finset.mem_range.mp ha') (Finset.mem_range.mp hb')).mp hctx
      · rw [hf_emb i u hu, hf_emb i v hv]
        exact (inducedSubgraph_adj_iff hG hu hv).mp huv
    · intro hab
      -- Check whether `a` and `b` lie in the context or in pieces
      rcases A.vert_cover a ha with haC | ⟨i, va, hva, rfl⟩
      · have ha' : a < CtxG.n := Finset.mem_range.mp haC
        rw [hf_ctx a ha'] at hab
        rcases A.vert_cover b hb with hbC | ⟨j, vb, hvb, rfl⟩
        · have hb' : b < CtxG.n := Finset.mem_range.mp hbC
          rw [hf_ctx b hb'] at hab
          exact A.adj_of_ctx ((inducedSubgraph_adj_iff hG ha' hb').mpr hab)
        · rw [hf_emb j vb hvb] at hab
          have hp : a ∈ X' := haC
          have hpa : A.emb j ((P j).portVert a) = a := A.emb_port j a hp
          have hpa_lt := (P j).portVert_lt a hp
          have horig_pa : (inducedOrigV G (X ∪ S j)).getD ((P j).portVert a) 0 =
              (inducedOrigV G X).getD a 0 := by
            obtain ⟨haG, haX⟩ := inducedOrigV_getD_mem ha'
            exact inducedOrigV_getD_newId haG (Finset.mem_union_left (S j) haX)
          have hpadj : (P j).graph.adj.Adj ((P j).portVert a) vb :=
            (inducedSubgraph_adj_iff hG hpa_lt hvb).mpr (by rw [horig_pa]; exact hab)
          exact hpa ▸ A.adj_of_piece j hpa_lt hvb hpadj
      · by_cases hac : A.emb i va ∈ (Context.ofGraph CtxG hCtxV).verts
        · have ha' : A.emb i va < CtxG.n := Finset.mem_range.mp hac
          rw [hf_ctx _ ha'] at hab
          rcases A.vert_cover b hb with hbC | ⟨j, vb, hvb, rfl⟩
          · have hb' : b < CtxG.n := Finset.mem_range.mp hbC
            rw [hf_ctx b hb'] at hab
            exact A.adj_of_ctx ((inducedSubgraph_adj_iff hG ha' hb').mpr hab)
          · rw [hf_emb j vb hvb] at hab
            have hp : A.emb i va ∈ X' := hac
            have hpa : A.emb j ((P j).portVert (A.emb i va)) = A.emb i va := A.emb_port j _ hp
            have hpa_lt := (P j).portVert_lt _ hp
            have horig_pa : (inducedOrigV G (X ∪ S j)).getD ((P j).portVert (A.emb i va)) 0 =
                (inducedOrigV G X).getD (A.emb i va) 0 := by
              obtain ⟨haG, haX⟩ := inducedOrigV_getD_mem ha'
              exact inducedOrigV_getD_newId haG (Finset.mem_union_left (S j) haX)
            have hpadj : (P j).graph.adj.Adj ((P j).portVert (A.emb i va)) vb :=
              (inducedSubgraph_adj_iff hG hpa_lt hvb).mpr (by rw [horig_pa]; exact hab)
            exact hpa ▸ A.adj_of_piece j hpa_lt hvb hpadj
        · rw [hf_emb i va hva] at hab
          have haS := hf_priv_S i va hva hac
          rcases A.vert_cover b hb with hbC | ⟨j, vb, hvb, rfl⟩
          · have hb' : b < CtxG.n := Finset.mem_range.mp hbC
            rw [hf_ctx b hb'] at hab
            have hp : b ∈ X' := hbC
            have hpb : A.emb i ((P i).portVert b) = b := A.emb_port i b hp
            have hpb_lt := (P i).portVert_lt b hp
            have horig_pb : (inducedOrigV G (X ∪ S i)).getD ((P i).portVert b) 0 =
                (inducedOrigV G X).getD b 0 := by
              obtain ⟨hbG, hbX⟩ := inducedOrigV_getD_mem hb'
              exact inducedOrigV_getD_newId hbG (Finset.mem_union_left (S i) hbX)
            have hpadj : (P i).graph.adj.Adj va ((P i).portVert b) :=
              (inducedSubgraph_adj_iff hG hva hpb_lt).mpr (by rw [horig_pb]; exact hab)
            exact hpb ▸ A.adj_of_piece i hva hpb_lt hpadj
          · by_cases hbc : A.emb j vb ∈ (Context.ofGraph CtxG hCtxV).verts
            · have hb' : A.emb j vb < CtxG.n := Finset.mem_range.mp hbc
              rw [hf_ctx _ hb'] at hab
              have hp : A.emb j vb ∈ X' := hbc
              have hpb : A.emb i ((P i).portVert (A.emb j vb)) = A.emb j vb := A.emb_port i _ hp
              have hpb_lt := (P i).portVert_lt _ hp
              have horig_pb : (inducedOrigV G (X ∪ S i)).getD ((P i).portVert (A.emb j vb)) 0 =
                  (inducedOrigV G X).getD (A.emb j vb) 0 := by
                obtain ⟨hbG, hbX⟩ := inducedOrigV_getD_mem hb'
                exact inducedOrigV_getD_newId hbG (Finset.mem_union_left (S i) hbX)
              have hpadj : (P i).graph.adj.Adj va ((P i).portVert (A.emb j vb)) :=
                (inducedSubgraph_adj_iff hG hva hpb_lt).mpr (by rw [horig_pb]; exact hab)
              exact hpb ▸ A.adj_of_piece i hva hpb_lt hpadj
            · rw [hf_emb j vb hvb] at hab
              have hbS := hf_priv_S j vb hvb hbc
              have hij : i = j := by
                by_contra hne
                exact hS_noCross i j hne _ haS _ hbS hab
              subst hij
              exact A.adj_of_piece i hva hvb ((inducedSubgraph_adj_iff hG hva hvb).mpr hab)
  have hf_X : ∀ x ∈ X, inducedNewId X x < G_asm.n ∧ f (inducedNewId X x) = x := by
    intro x hx
    have hxG := Finset.mem_range.mp (hX hx)
    have hj : inducedNewId X x < CtxG.n := inducedNewId_lt hxG hx
    exact ⟨A.ctx_lt _ (Finset.mem_range.mpr hj), by rw [hf_ctx _ hj, inducedOrigV_getD_newId hxG hx]⟩
  exact folioVia_eq_folioOn_of_iso (inducedNewId_injOn hX Finset.Subset.rfl)
    f hf_mem hf_inj hf_surj hf_adj hf_X d

/-- **Component-gluing folio preservation (apex-or-folio completion step via Lemma 14.2):**
If `C : Fin r → Finset ℕ` partitions `V(G) \ X` with no edges between distinct components, and
each surviving subset `U i ⊆ C i` satisfies `folioOn G (X ∪ U i) X d = folioOn G (X ∪ C i) X d`,
then `U_all = X ∪ ⋃_i U i` satisfies `folioOn G U_all X d = folio G X d`. -/
public theorem folioOn_glue_components {G : Graph} (hG : G.IsValid) {X : Finset ℕ}
    (hX : X ⊆ Finset.range G.n) {r : ℕ} (C U : Fin r → Finset ℕ)
    (hC_sub : ∀ i, C i ⊆ Finset.range G.n)
    (hC_disjX : ∀ i, Disjoint (C i) X)
    (hC_disj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hC_cover : Finset.range G.n ⊆ X ∪ Finset.univ.biUnion C)
    (hC_noCross : ∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.adj.Adj u v)
    (hU_sub : ∀ i, U i ⊆ C i)
    (d : ℕ)
    (hU_fol : ∀ i, folioOn G (X ∪ U i) X d = folioOn G (X ∪ C i) X d) :
    folioOn G (X ∪ Finset.univ.biUnion U) X d = folio G X d := by
  let CtxG := inducedSubgraph G X
  let X' := Finset.range CtxG.n
  have hCtxV : CtxG.IsValid := inducedSubgraph_isValid hG X
  have hU_subG : ∀ i, U i ⊆ Finset.range G.n := fun i => Finset.Subset.trans (hU_sub i) (hC_sub i)
  have hU_disjX : ∀ i, Disjoint (U i) X := fun i => Disjoint.mono_left (hU_sub i) (hC_disjX i)
  have hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := fun i j hij =>
    Disjoint.mono (hU_sub i) (hU_sub j) (hC_disj i j hij)
  have hU_noCross : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, ¬ G.adj.Adj u v :=
    fun i j hij u hu v hv => hC_noCross i j hij u (hU_sub i hu) v (hU_sub j hv)
  let P₁ : ∀ i : Fin r, Piece X' := fun i => compPiece hG hX (U i) (hU_subG i)
  let P₂ : ∀ i : Fin r, Piece X' := fun i => compPiece hG hX (C i) (hC_sub i)
  have hP_fol : ∀ i : Fin r, (P₁ i).folio d = (P₂ i).folio d := fun i =>
    compPiece_folio_eq_iff hG hX (hU_subG i) (hC_sub i) d (hU_fol i)
  have hasm_eq : folio (assemble CtxG (fun _ => X') P₁) X' d =
      folio (assemble CtxG (fun _ => X') P₂) X' d :=
    (lemma_14_2_assemble hCtxV (fun _ => X') P₁ P₂ (fun _ => Finset.Subset.rfl) Finset.Subset.rfl d).1 hP_fol
  have himgX : X.image (inducedNewId X) = X' := by
    ext j
    simp only [Finset.mem_image, X', Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact inducedNewId_lt (Finset.mem_range.mp (hX hx)) hx
    · intro hj
      obtain ⟨hxG, hxX⟩ := inducedOrigV_getD_mem hj
      exact ⟨(inducedOrigV G X).getD j 0, hxX, inducedNewId_origV_getD hj⟩
  have hvia_eq := folioVia_eq_of_folio_image
    (G₁ := assemble CtxG (fun _ => X') P₁) (G₂ := assemble CtxG (fun _ => X') P₂)
    (inducedNewId_injOn hX Finset.Subset.rfl) d (by rw [himgX]; exact hasm_eq)
  have h1 := assemble_compPieces_folio hG hX U hU_subG hU_disjX hU_disj hU_noCross d
  have h2 := assemble_compPieces_folio hG hX C hC_sub hC_disjX hC_disj hC_noCross d
  have hUall_eq : X ∪ Finset.univ.biUnion C = Finset.range G.n := by
    refine Finset.Subset.antisymm ?_ hC_cover
    refine Finset.union_subset hX (Finset.biUnion_subset.mpr fun i _ => hC_sub i)
  rw [← h1, hvia_eq, h2, hUall_eq]
  -- `folioOn G (Finset.range G.n) X d = folio G X d`
  ext c
  refine Quotient.inductionOn c fun R => ?_
  change (R.detail ≤ d ∧ R.HasModelOn G (Finset.range G.n)) ↔ (R.detail ≤ d ∧ R.HasModel G)
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨M, _⟩; exact ⟨M⟩
  · rintro ⟨M⟩; exact ⟨M, fun u v hv => Finset.mem_range.mpr (M.branch_subset u v hv)⟩

/-! ## Section 2: Tree-decomposition gluing (`glueTreeDecomps`, `glueTreeDecomps_valid`) -/

/-- Glued surviving vertex list: `X` followed by the concatenation of all component surviving lists. -/
public def glueU (X : List ℕ) (Us : List (List ℕ)) : List ℕ :=
  X ++ Us.flatten

/-- Starting bag index of component `i` in `glueTreeDecomps X Ds`: `1 + ∑_{j < i} (Ds[j]).k`. -/
public def compBagOffset (Ds : List TreeDecomp) (i : ℕ) : ℕ :=
  1 + ((Ds.take i).map TreeDecomp.k).sum

/-- Glue component tree decompositions `Ds` along separator `X`:
prepend root bag `X`, add `X` to every bag of every `D_i`, shift each `D_i`'s tree edges by
`compBagOffset Ds i`, and add root-to-component edges `(0, compBagOffset Ds i)`. -/
public def glueTreeDecomps (X : List ℕ) (Ds : List TreeDecomp) : TreeDecomp where
  bags := X :: (Ds.flatMap fun D => D.bags.map fun b => X ++ b)
  treeEdges := (List.range Ds.length).flatMap fun i =>
    let off := compBagOffset Ds i
    (0, off) :: ((Ds.getD i ⟨[], []⟩).treeEdges.map fun e => (e.1 + off, e.2 + off))

lemma compBagOffset_succ (Ds : List TreeDecomp) {i : ℕ} (hi : i < Ds.length) :
    compBagOffset Ds (i + 1) = compBagOffset Ds i + (Ds[i]'hi).k := by
  unfold compBagOffset
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append]
  simp; wr_omega

lemma compBagOffset_mono (Ds : List TreeDecomp) {i j : ℕ} (hij : i ≤ j) :
    compBagOffset Ds i ≤ compBagOffset Ds j := by
  induction j with
  | zero =>
    have : i = 0 := by wr_omega
    subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by wr_omega)
      by_cases hj : j < Ds.length
      · rw [compBagOffset_succ Ds hj]; wr_omega
      · unfold compBagOffset at h1 ⊢
        rw [List.take_of_length_le (by wr_omega : Ds.length ≤ j)] at h1
        rw [List.take_of_length_le (by wr_omega : Ds.length ≤ j + 1)]
        exact h1

lemma compBagOffset_add_le (Ds : List TreeDecomp) {i : ℕ} (hi : i < Ds.length) :
    compBagOffset Ds i + (Ds[i]'hi).k ≤ compBagOffset Ds Ds.length := by
  rw [← compBagOffset_succ Ds hi]
  exact compBagOffset_mono Ds (by wr_omega)

lemma glueTreeDecomps_k (X : List ℕ) (Ds : List TreeDecomp) :
    (glueTreeDecomps X Ds).k = compBagOffset Ds Ds.length := by
  unfold glueTreeDecomps TreeDecomp.k compBagOffset
  rw [List.take_length, List.length_cons, List.length_flatMap]
  have hmap : (Ds.map fun D => (D.bags.map fun b => X ++ b).length) = Ds.map TreeDecomp.k := by
    congr 1; funext D; simp [TreeDecomp.k]
  rw [hmap]; wr_omega

lemma glueTreeDecomps_bag_zero (X : List ℕ) (Ds : List TreeDecomp) :
    (glueTreeDecomps X Ds).bag 0 = X.toFinset := by
  simp [glueTreeDecomps, TreeDecomp.bag]

lemma glueTreeDecomps_bag_comp (X : List ℕ) (Ds : List TreeDecomp)
    {i : ℕ} (hi : i < Ds.length) {t : ℕ} (ht : t < (Ds[i]'hi).k) :
    (glueTreeDecomps X Ds).bag (compBagOffset Ds i + t) =
      X.toFinset ∪ (Ds[i]'hi).bag t := by
  -- Prove by induction on `Ds`
  have hget : ∀ (L : List TreeDecomp) (i : ℕ) (hi : i < L.length) (t : ℕ) (ht : t < (L[i]'hi).k),
      (L.flatMap fun D => D.bags.map fun b => X ++ b).getD
        (((L.take i).map TreeDecomp.k).sum + t) [] = X ++ (L[i]'hi).bags.getD t [] := by
    intro L
    induction L with
    | nil => intro _ hi; simp at hi
    | cons D tl ih =>
      intro i hi t ht
      cases i with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
          List.flatMap_cons, List.getElem_cons_zero] at ht ⊢
        rw [List.getD_eq_getElem _ _ (by simp [TreeDecomp.k] at ht ⊢; wr_omega),
          List.getElem_append_left (by simp [TreeDecomp.k] at ht ⊢; wr_omega),
          List.getElem_map, List.getD_eq_getElem _ _ ht]
        rfl
      | succ i =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
          List.getElem_cons_succ] at ht ⊢
        have hlenD : (D.bags.map fun b => X ++ b).length = D.k := by simp [TreeDecomp.k]
        have hsub : ((tl.take i).map TreeDecomp.k).sum + t < (tl.flatMap fun D => D.bags.map fun b => X ++ b).length := by
          have h1 := compBagOffset_add_le tl (i := i) (by simp at hi; wr_omega)
          have h2 := glueTreeDecomps_k X tl
          unfold compBagOffset at h1
          unfold glueTreeDecomps TreeDecomp.k compBagOffset at h2
          simp only [List.length_cons] at h2
          change ((tl.take i).map TreeDecomp.k).sum + t < _
          have htk : (tl[i]'(by simp at hi; wr_omega)).k = (tl[i]'(by simp at hi; wr_omega)).bags.length := rfl
          have ht' : t < (tl[i]'(by simp at hi; wr_omega)).k := ht
          wr_omega
        have hidx_lt : D.k + (((tl.take i).map TreeDecomp.k).sum + t) <
            ((D.bags.map fun b => X ++ b) ++ tl.flatMap fun D => D.bags.map fun b => X ++ b).length := by
          rw [List.length_append, hlenD]; wr_omega
        rw [show D.k + ((tl.take i).map TreeDecomp.k).sum + t =
              D.k + (((tl.take i).map TreeDecomp.k).sum + t) by wr_omega,
          List.getD_eq_getElem _ _ hidx_lt,
          List.getElem_append_right (by wr_omega)]
        have hidx_eq : D.k + (((tl.take i).map TreeDecomp.k).sum + t) - (D.bags.map fun b => X ++ b).length =
            ((tl.take i).map TreeDecomp.k).sum + t := by wr_omega
        simp only [hidx_eq]
        rw [← List.getD_eq_getElem _ [] hsub]
        exact ih i (by simp at hi; wr_omega) t ht
  unfold TreeDecomp.bag glueTreeDecomps compBagOffset
  rw [show 1 + ((Ds.take i).map TreeDecomp.k).sum + t =
        (((Ds.take i).map TreeDecomp.k).sum + t) + 1 by wr_omega]
  simp only [List.getD_cons_succ]
  rw [hget Ds i hi t ht, List.toFinset_append]

/-- Every nonzero bag index `u < (glueTreeDecomps X Ds).k` lies in a unique component interval
`[compBagOffset Ds i, compBagOffset Ds i + (Ds[i]).k)`. -/
private lemma exists_comp_of_pos_node (Ds : List TreeDecomp) {u : ℕ}
    (hu0 : 0 < u) (hult : u < compBagOffset Ds Ds.length) :
    ∃ (i : ℕ) (hi : i < Ds.length) (t : ℕ), t < (Ds[i]'hi).k ∧ u = compBagOffset Ds i + t := by
  induction Ds using List.reverseRecOn with
  | nil => simp [compBagOffset] at hult; wr_omega
  | append_singleton Ds D ih =>
    have hoff_last : compBagOffset (Ds ++ [D]) Ds.length = compBagOffset Ds Ds.length := by
      unfold compBagOffset; simp
    have hoff_end : compBagOffset (Ds ++ [D]) (Ds ++ [D]).length = compBagOffset Ds Ds.length + D.k := by
      have hlen : (Ds ++ [D]).length = Ds.length + 1 := by simp
      rw [hlen, compBagOffset_succ (Ds ++ [D]) (by simp), hoff_last]; simp
    rw [hoff_end] at hult
    by_cases hlt : u < compBagOffset Ds Ds.length
    · obtain ⟨i, hi, t, ht, hu⟩ := ih hlt
      refine ⟨i, by simp; wr_omega, t, ?_, ?_⟩
      · simpa [List.getElem_append_left hi] using ht
      · rw [hu]; unfold compBagOffset; rw [List.take_append_of_le_length (by wr_omega)]
    · refine ⟨Ds.length, by simp, u - compBagOffset Ds Ds.length, ?_, ?_⟩
      · simp; wr_omega
      · rw [hoff_last]; wr_omega

/-- Number of edges in a finite simple tree `T` on `Fin k` is `k - 1` (so any nodup edge list
representing `D.tree` has length `D.k - 1`). -/
private lemma treeEdges_length_of_isTree {D : TreeDecomp}
    (hvalid : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (hnodup : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup)
    (htree : D.tree.IsTree) :
    D.treeEdges.length + 1 = D.k := by
  classical
  have hcard := htree.card_edgeFinset
  rw [Fintype.card_fin] at hcard
  have h0lt : 0 < D.k := Fin.pos htree.1.nonempty.some
  suffices hlen : D.treeEdges.length = D.tree.edgeFinset.card by wr_omega
  let f (e : ℕ × ℕ) : Sym2 (Fin D.k) :=
    if h : e.1 < D.k ∧ e.2 < D.k then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else s(⟨0, h0lt⟩, ⟨0, h0lt⟩)
  have hfin_eq : (D.treeEdges.map f).toFinset = D.tree.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [List.mem_toFinset, List.mem_map, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (∃ p ∈ D.treeEdges, f p = s(u, v)) ↔ D.tree.Adj u v
      constructor
      · rintro ⟨p, hp, hfp⟩
        obtain ⟨h1, h2, hne⟩ := hvalid p hp
        dsimp only [f] at hfp
        rw [dite_eq_left ⟨h1, h2⟩] at hfp
        rcases Sym2.eq_iff.mp hfp with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine ⟨fun heq => hne (by rw [← Fin.val_mk h1, ← Fin.val_mk h2, hu, hv, heq]),
            p, hp, Or.inl ⟨congrArg Fin.val hu, congrArg Fin.val hv⟩⟩
        · refine ⟨fun heq => hne (by rw [← Fin.val_mk h1, ← Fin.val_mk h2, hu, hv, heq]),
            p, hp, Or.inr ⟨congrArg Fin.val hu, congrArg Fin.val hv⟩⟩
      · rintro ⟨_, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine ⟨p, hp, ?_⟩
          obtain ⟨hp1, hp2, _⟩ := hvalid p hp
          dsimp only [f]; rw [dite_eq_left ⟨hp1, hp2⟩]
          exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
        · refine ⟨p, hp, ?_⟩
          obtain ⟨hp1, hp2, _⟩ := hvalid p hp
          dsimp only [f]; rw [dite_eq_left ⟨hp1, hp2⟩]
          exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
  have hnd_f : (D.treeEdges.map f).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    have hi := i.2; have hj := j.2
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hEq
    have hvi := hvalid _ (List.getElem_mem hi)
    have hvj := hvalid _ (List.getElem_mem hj)
    dsimp only [f] at hEq
    rw [dite_eq_left ⟨hvi.1, hvi.2.1⟩, dite_eq_left ⟨hvj.1, hvj.2.1⟩] at hEq
    have hsEq : s((D.treeEdges[i.1]'hi).1, (D.treeEdges[i.1]'hi).2) =
        s((D.treeEdges[j.1]'hj).1, (D.treeEdges[j.1]'hj).2) := by
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hij : (⟨i.1, by simp [hi]⟩ : Fin (D.treeEdges.map fun e => s(e.1, e.2)).length) =
        ⟨j.1, by simp [hj]⟩ := hinj (by simpa using hsEq)
    have hval := congrArg Fin.val hij
    exact Fin.ext hval
  rw [← hfin_eq, List.toFinset_card_of_nodup hnd_f, List.length_map]

/-- **Correctness of `glueTreeDecomps` (apex-or-folio completion step):**
Given valid separator `X`, pairwise-disjoint nonempty surviving lists `Us` disjoint from `X` with
no cross-edges between distinct `Us[i]` and `Us[j]` in `G`, and induced tree decompositions `Ds[i]`
of `G[Us[i]]` of width at most `w_comp`, `glueTreeDecomps X Ds` is an induced tree decomposition
of `G[glueU X Us]` of width at most `w_comp + X.length`. -/
public theorem glueTreeDecomps_valid {G : Graph} {X : List ℕ} {Us : List (List ℕ)}
    {Ds : List TreeDecomp} {w_comp : ℕ}
    (hX_nd : X.Nodup) (hX_lt : ∀ x ∈ X, x < G.n)
    (hlen : Ds.length = Us.length)
    (hU_ne : ∀ i (hi : i < Us.length), Us[i]'hi ≠ [])
    (hU_nd : ∀ i (hi : i < Us.length), (Us[i]'hi).Nodup)
    (hU_lt : ∀ i (hi : i < Us.length), ∀ v ∈ Us[i]'hi, v < G.n)
    (hU_disjX : ∀ i (hi : i < Us.length), ∀ v ∈ Us[i]'hi, v ∉ X)
    (hU_disj : ∀ i (hi : i < Us.length), ∀ j (hj : j < Us.length), i ≠ j →
      ∀ v ∈ Us[i]'hi, v ∉ Us[j]'hj)
    (hU_noCross : ∀ i (hi : i < Us.length), ∀ j (hj : j < Us.length), i ≠ j →
      ∀ u ∈ Us[i]'hi, ∀ v ∈ Us[j]'hj, ¬ G.adj.Adj u v)
    (hD : ∀ i (hi : i < Ds.length),
      (Ds[i]'hi).IsInducedTreeDecomp G (Us[i]'(hlen ▸ hi)).toFinset ∧
      (Ds[i]'hi).WidthAtMost w_comp) :
    let U := glueU X Us
    let D := glueTreeDecomps X Ds
    U.Nodup ∧ (∀ v ∈ U, v < G.n) ∧ X.toFinset ⊆ U.toFinset ∧
    D.IsInducedTreeDecomp G U.toFinset ∧ D.WidthAtMost (w_comp + X.length) := by
  classical
  wr_set U := glueU X Us
  wr_set D := glueTreeDecomps X Ds
  have hD_k_pos : ∀ i (hi : i < Ds.length), 1 ≤ (Ds[i]'hi).k := fun i hi =>
    Fin.pos (hD i hi).1.2.2.1.1.nonempty.some
  have hDk : D.k = compBagOffset Ds Ds.length := glueTreeDecomps_k X Ds
  -- 1. Properties of `U = glueU X Us`
  have hU_flat_nd : Us.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl; exact hU_nd i hi
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.disjoint_left]
      exact fun v hv => hU_disj i hi j hj (by wr_omega) v hv
  have hU_all_nd : U.Nodup := by
    unfold U glueU
    rw [List.nodup_append]
    refine ⟨hX_nd, hU_flat_nd, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    exact hU_disjX i hi x hxl hx
  have hU_all_lt : ∀ v ∈ U, v < G.n := by
    intro v hv
    rcases List.mem_append.mp hv with hvX | hvf
    · exact hX_lt v hvX
    · obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hvf
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
      exact hU_lt i hi v hvl
  have hX_sub_U : X.toFinset ⊆ U.toFinset := by
    intro x hx; simp [U, glueU, List.mem_toFinset.mp hx]
  have hUi_sub_U : ∀ i (hi : i < Us.length), (Us[i]'hi).toFinset ⊆ U.toFinset := by
    intro i hi v hv
    simp only [List.mem_toFinset, U, glueU, List.mem_append, List.mem_flatten] at hv ⊢
    exact Or.inr ⟨Us[i]'hi, List.getElem_mem hi, hv⟩
  -- 2. Valid tree edges of `D`
  have hedge_valid : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2 := by
    intro e he
    simp only [D, glueTreeDecomps, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_map] at he
    obtain ⟨i, hi, rfl | ⟨e', he', rfl⟩⟩ := he
    · have h1 := compBagOffset_add_le Ds hi
      have h2 := hD_k_pos i hi
      have h3 : 1 ≤ compBagOffset Ds i := by unfold compBagOffset; wr_omega
      wr_omega
    · rw [List.getD_eq_getElem _ _ hi] at he'
      obtain ⟨h1, h2, hne⟩ := (hD i hi).1.1 e' he'
      have h3 := compBagOffset_add_le Ds hi
      wr_omega
  -- 3. No duplicate undirected edges in `D.treeEdges`
  have hcomp_off_strict : ∀ i (hi : i < Ds.length), ∀ j (hj : j < Ds.length),
      i < j → compBagOffset Ds i + (Ds[i]'hi).k ≤ compBagOffset Ds j := fun i hi j hj hij => by
    rw [← compBagOffset_succ Ds hi]; exact compBagOffset_mono Ds hij
  have hedge_nodup : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup := by
    let block (i : ℕ) : List (Sym2 ℕ) :=
      s(0, compBagOffset Ds i) ::
        ((Ds.getD i ⟨[], []⟩).treeEdges.map fun e => s(e.1 + compBagOffset Ds i, e.2 + compBagOffset Ds i))
    have hmap_eq : (D.treeEdges.map fun e => s(e.1, e.2)) = (List.range Ds.length).flatMap block := by
      simp [D, glueTreeDecomps, List.map_flatMap, block, Function.comp_def]
    rw [hmap_eq, List.nodup_flatMap]
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi' : i < Ds.length := List.mem_range.mp hi
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        simp only [List.mem_map, List.getD_eq_getElem _ _ hi'] at hmem
        obtain ⟨e', _, heq⟩ := hmem
        have hoff_pos : 1 ≤ compBagOffset Ds i := by unfold compBagOffset; wr_omega
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
      · rw [List.getD_eq_getElem _ _ hi']
        have hnd_i := (hD i hi').1.2.1
        have hinj : Function.Injective (fun s : Sym2 ℕ => s.map (· + compBagOffset Ds i)) :=
          Sym2.map.injective (fun a b hab => by wr_omega)
        have hmap_s : ((Ds[i]'hi').treeEdges.map fun e => s(e.1 + compBagOffset Ds i, e.2 + compBagOffset Ds i)) =
            ((Ds[i]'hi').treeEdges.map fun e => s(e.1, e.2)).map (Sym2.map (· + compBagOffset Ds i)) := by
          simp [List.map_map, Function.comp_def]
        rw [hmap_s]
        exact hnd_i.map hinj
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_range, List.getElem_range] at hi hj ⊢
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro s hsi hsj
      have hsep := hcomp_off_strict i hi j hj hij
      have hki := hD_k_pos i hi
      have hkj := hD_k_pos j hj
      have hoffi : 1 ≤ compBagOffset Ds i := by unfold compBagOffset; wr_omega
      simp only [block, List.mem_cons, List.mem_map, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hj] at hsi hsj
      rcases hsi with rfl | ⟨ei, hei, rfl⟩
      · rcases hsj with heq | ⟨ej, _, heq⟩
        · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
      · obtain ⟨hi1, hi2, _⟩ := (hD i hi).1.1 ei hei
        rcases hsj with heq | ⟨ej, hej, heq⟩
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> wr_omega
        · obtain ⟨hj1, hj2, _⟩ := (hD j hj).1.1 ej hej
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> wr_omega
  -- 4. Adjacency helpers in `D.tree`
  have hadj_root : ∀ i (hi : i < Ds.length),
      D.tree.Adj ⟨0, by rw [hDk]; unfold compBagOffset; wr_omega⟩
        ⟨compBagOffset Ds i, by rw [hDk]; have := compBagOffset_add_le Ds hi; have := hD_k_pos i hi; wr_omega⟩ := by
    intro i hi
    have hoff_pos : 1 ≤ compBagOffset Ds i := by unfold compBagOffset; wr_omega
    refine ⟨fun h => by have := congrArg Fin.val h; simp at this; wr_omega,
      (0, compBagOffset Ds i), ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp only [D, glueTreeDecomps, List.mem_flatMap, List.mem_range, List.mem_cons]
    exact ⟨i, hi, Or.inl rfl⟩
  have hadj_comp : ∀ i (hi : i < Ds.length), ∀ (a b : Fin (Ds[i]'hi).k),
      (Ds[i]'hi).tree.Adj a b →
      D.tree.Adj
        ⟨a.1 + compBagOffset Ds i, by rw [hDk]; have := compBagOffset_add_le Ds hi; wr_omega⟩
        ⟨b.1 + compBagOffset Ds i, by rw [hDk]; have := compBagOffset_add_le Ds hi; wr_omega⟩ := by
    intro i hi a b hab
    obtain ⟨hne, e, he, hj⟩ := hab
    refine ⟨fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; wr_omega)),
      (e.1 + compBagOffset Ds i, e.2 + compBagOffset Ds i), ?_, ?_⟩
    · simp only [D, glueTreeDecomps, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map]
      exact ⟨i, hi, Or.inr ⟨e, by rwa [List.getD_eq_getElem _ _ hi], rfl⟩⟩
    · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simp [h1], by simp [h2]⟩
      · exact Or.inr ⟨by simp [h1], by simp [h2]⟩
  -- 5. `D.tree` is connected and has `D.k - 1` edges, hence `D.tree.IsTree`
  have hD_conn : D.tree.Connected := by
    have h0_lt : 0 < D.k := by rw [hDk]; unfold compBagOffset; wr_omega
    let root : Fin D.k := ⟨0, h0_lt⟩
    have hreach_root : ∀ u : Fin D.k, D.tree.Reachable root u := by
      intro u
      by_cases hu0 : u.1 = 0
      · have : u = root := Fin.ext hu0
        rw [this]
      · obtain ⟨i, hi, t, ht, hut⟩ := exists_comp_of_pos_node Ds (Nat.pos_of_ne_zero hu0) (Nat.lt_of_lt_of_eq u.2 hDk)
        have hcomp_conn := (hD i hi).1.2.2.1.1
        have h0i : 0 < (Ds[i]'hi).k := hD_k_pos i hi
        obtain ⟨w⟩ := hcomp_conn.preconnected ⟨0, h0i⟩ ⟨t, ht⟩
        have hlift : ∀ {a b : Fin (Ds[i]'hi).k},
            (Ds[i]'hi).tree.Walk a b →
            D.tree.Reachable
              ⟨a.1 + compBagOffset Ds i, by rw [hDk]; have := compBagOffset_add_le Ds hi; wr_omega⟩
              ⟨b.1 + compBagOffset Ds i, by rw [hDk]; have := compBagOffset_add_le Ds hi; wr_omega⟩ := by
          intro a b p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y _ hxy _ ih => exact (hadj_comp i hi x y hxy).reachable.trans ih
        have hr1 : D.tree.Reachable root ⟨compBagOffset Ds i, by
            rw [hDk]; have := compBagOffset_add_le Ds hi; wr_omega⟩ := (hadj_root i hi).reachable
        have hr2 := hlift w
        have hsrc : (⟨0 + compBagOffset Ds i, by rw [hDk]; have := compBagOffset_add_le Ds hi; wr_omega⟩ : Fin D.k) =
            ⟨compBagOffset Ds i, by rw [hDk]; have := compBagOffset_add_le Ds hi; wr_omega⟩ := Fin.ext (by simp)
        have hdst : (⟨t + compBagOffset Ds i, by rw [hDk]; have := compBagOffset_add_le Ds hi; wr_omega⟩ : Fin D.k) = u :=
          Fin.ext (by simp [hut, Nat.add_comm])
        rw [hsrc, hdst] at hr2
        exact hr1.trans hr2
    exact { preconnected := fun a b => (hreach_root a).symm.trans (hreach_root b), nonempty := ⟨root⟩ }
  have hD_edges_len : D.treeEdges.length + 1 = D.k := by
    have hsum : D.treeEdges.length = ((List.range Ds.length).map fun i =>
        1 + (Ds.getD i ⟨[], []⟩).treeEdges.length).sum := by
      simp [D, glueTreeDecomps, List.length_flatMap]; wr_omega
    have hsum2 : ((List.range Ds.length).map fun i =>
        1 + (Ds.getD i ⟨[], []⟩).treeEdges.length) = Ds.map TreeDecomp.k := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi1]
      have hlen_i := treeEdges_length_of_isTree (hD i hi1).1.1 (hD i hi1).1.2.1 (hD i hi1).1.2.2.1
      wr_omega
    rw [hsum, hsum2, hDk, compBagOffset, List.take_length]; wr_omega
  have hD_edgeFinset_card : D.tree.edgeFinset.card = D.treeEdges.length := by
    have h0lt : 0 < D.k := by rw [hDk]; unfold compBagOffset; wr_omega
    let f (e : ℕ × ℕ) : Sym2 (Fin D.k) :=
      if h : e.1 < D.k ∧ e.2 < D.k then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else s(⟨0, h0lt⟩, ⟨0, h0lt⟩)
    have hfin_eq : (D.treeEdges.map f).toFinset = D.tree.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [List.mem_toFinset, List.mem_map, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        change (∃ p ∈ D.treeEdges, f p = s(u, v)) ↔ D.tree.Adj u v
        constructor
        · rintro ⟨p, hp, hfp⟩
          obtain ⟨h1, h2, hne⟩ := hedge_valid p hp
          dsimp only [f] at hfp; rw [dite_eq_left ⟨h1, h2⟩] at hfp
          rcases Sym2.eq_iff.mp hfp with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨fun heq => hne (by rw [← Fin.val_mk h1, ← Fin.val_mk h2, hu, hv, heq]),
              p, hp, Or.inl ⟨congrArg Fin.val hu, congrArg Fin.val hv⟩⟩
          · exact ⟨fun heq => hne (by rw [← Fin.val_mk h1, ← Fin.val_mk h2, hu, hv, heq]),
              p, hp, Or.inr ⟨congrArg Fin.val hu, congrArg Fin.val hv⟩⟩
        · rintro ⟨_, p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · obtain ⟨hp1, hp2, _⟩ := hedge_valid p hp
            exact ⟨p, hp, by dsimp only [f]; rw [dite_eq_left ⟨hp1, hp2⟩]; exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)⟩
          · obtain ⟨hp1, hp2, _⟩ := hedge_valid p hp
            exact ⟨p, hp, by dsimp only [f]; rw [dite_eq_left ⟨hp1, hp2⟩]; exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)⟩
    have hnd_f : (D.treeEdges.map f).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hEq
      have hi := i.2; have hj := j.2
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at hEq
      have hvi := hedge_valid _ (List.getElem_mem hi)
      have hvj := hedge_valid _ (List.getElem_mem hj)
      dsimp only [f] at hEq
      rw [dite_eq_left ⟨hvi.1, hvi.2.1⟩, dite_eq_left ⟨hvj.1, hvj.2.1⟩] at hEq
      have hsEq : s((D.treeEdges[i.1]'hi).1, (D.treeEdges[i.1]'hi).2) =
          s((D.treeEdges[j.1]'hj).1, (D.treeEdges[j.1]'hj).2) := by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
      have hinj := List.nodup_iff_injective_getElem.mp hedge_nodup
      have hij : (⟨i.1, by simp [hi]⟩ : Fin (D.treeEdges.map fun e => s(e.1, e.2)).length) =
          ⟨j.1, by simp [hj]⟩ := hinj (by simpa using hsEq)
      have hval := congrArg Fin.val hij
      exact Fin.ext hval
    rw [← hfin_eq, List.toFinset_card_of_nodup hnd_f, List.length_map]
  have hD_edgeCard : Nat.card D.tree.edgeSet + 1 = Nat.card (Fin D.k) := by
    have hcard_es : Fintype.card D.tree.edgeSet = D.tree.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      hcard_es, hD_edgeFinset_card, hD_edges_len]
  have hD_tree : D.tree.IsTree :=
    (SimpleGraph.isTree_iff_connected_and_card (G := D.tree)).mpr ⟨hD_conn, hD_edgeCard⟩
  -- 6. Empty `U` implies `D.k = 1`
  have hD_empty : U.toFinset = ∅ → D.k = 1 := by
    intro hU0
    have hU_nil : U = [] := by
      cases hU : U with
      | nil => rfl
      | cons a _ =>
        have : a ∈ (∅ : Finset ℕ) := hU0 ▸ List.mem_toFinset.mpr (hU ▸ List.mem_cons_self)
        exact absurd this (Finset.notMem_empty a)
    have hDs_len0 : Ds.length = 0 := by
      by_contra hne
      have h0 : 0 < Us.length := by wr_omega
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hU_ne 0 h0)
      have hvU : v ∈ U := List.mem_append_right _ (List.mem_flatten.mpr ⟨Us[0]'h0, List.getElem_mem h0, hv⟩)
      rw [hU_nil] at hvU; simp at hvU
    have hDs_nil : Ds = [] := List.eq_nil_of_length_eq_zero hDs_len0
    simp [D, glueTreeDecomps, TreeDecomp.k, hDs_nil]
  -- 7. Bag subset, vertex cover, edge cover, running intersection, width
  have hD_bag_sub : ∀ t : Fin D.k, D.bag t.1 ⊆ U.toFinset := by
    intro t
    by_cases ht0 : t.1 = 0
    · rw [ht0, glueTreeDecomps_bag_zero]; exact hX_sub_U
    · obtain ⟨i, hi, s, hs, hts⟩ := exists_comp_of_pos_node Ds (Nat.pos_of_ne_zero ht0) (Nat.lt_of_lt_of_eq t.2 hDk)
      rw [hts, glueTreeDecomps_bag_comp X Ds hi hs]
      exact Finset.union_subset hX_sub_U
        (Finset.Subset.trans ((hD i hi).1.2.2.2.2.1 ⟨s, hs⟩) (hUi_sub_U i (hlen ▸ hi)))
  have hD_cover : ∀ v ∈ U.toFinset, ∃ t : Fin D.k, v ∈ D.bag t.1 := by
    intro v hv
    have hv' : v ∈ U := List.mem_toFinset.mp hv
    rcases List.mem_append.mp hv' with hvX | hvf
    · refine ⟨⟨0, by rw [hDk]; unfold compBagOffset; wr_omega⟩, ?_⟩
      rw [glueTreeDecomps_bag_zero]; exact List.mem_toFinset.mpr hvX
    · obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hvf
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
      have hiD : i < Ds.length := hlen.symm ▸ hi
      obtain ⟨s, hs⟩ := (hD i hiD).1.2.2.2.2.2.1 v (List.mem_toFinset.mpr hvl)
      refine ⟨⟨compBagOffset Ds i + s.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩, ?_⟩
      rw [glueTreeDecomps_bag_comp X Ds hiD s.2]
      exact Finset.mem_union_right _ hs
  have hX_in_all : ∀ x ∈ X, ∀ t : Fin D.k, x ∈ D.bag t.1 := by
    intro x hx t
    by_cases ht0 : t.1 = 0
    · rw [ht0, glueTreeDecomps_bag_zero]; exact List.mem_toFinset.mpr hx
    · obtain ⟨i, hi, s, hs, hts⟩ := exists_comp_of_pos_node Ds (Nat.pos_of_ne_zero ht0) (Nat.lt_of_lt_of_eq t.2 hDk)
      rw [hts, glueTreeDecomps_bag_comp X Ds hi hs]
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  have hD_edge_cover : ∀ u ∈ U.toFinset, ∀ v ∈ U.toFinset, G.adj.Adj u v →
      ∃ t : Fin D.k, u ∈ D.bag t.1 ∧ v ∈ D.bag t.1 := by
    intro u hu v hv hadj
    rcases List.mem_append.mp (List.mem_toFinset.mp hu) with huX | huf
    · obtain ⟨t, ht⟩ := hD_cover v hv
      exact ⟨t, hX_in_all u huX t, ht⟩
    · rcases List.mem_append.mp (List.mem_toFinset.mp hv) with hvX | hvf
      · obtain ⟨t, ht⟩ := hD_cover u hu
        exact ⟨t, ht, hX_in_all v hvX t⟩
      · obtain ⟨lu, hlu, hulu⟩ := List.mem_flatten.mp huf
        obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hlu
        obtain ⟨lv, hlv, hvlv⟩ := List.mem_flatten.mp hvf
        obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hlv
        have hiu_eq : iu = iv := by
          by_contra hne
          exact hU_noCross iu hiu iv hiv hne u hulu v hvlv hadj
        subst hiu_eq
        have hiD : iu < Ds.length := hlen.symm ▸ hiu
        obtain ⟨s, hsu, hsv⟩ := (hD iu hiD).1.2.2.2.2.2.2.1 u (List.mem_toFinset.mpr hulu)
          v (List.mem_toFinset.mpr hvlv) hadj
        refine ⟨⟨compBagOffset Ds iu + s.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩, ?_, ?_⟩
        · rw [glueTreeDecomps_bag_comp X Ds hiD s.2]; exact Finset.mem_union_right _ hsu
        · rw [glueTreeDecomps_bag_comp X Ds hiD s.2]; exact Finset.mem_union_right _ hsv
  have hD_run_inter : ∀ v ∈ U.toFinset, (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Connected := by
    intro v hv
    rcases List.mem_append.mp (List.mem_toFinset.mp hv) with hvX | hvf
    · -- `v ∈ X` appears in every bag, so the induced subgraph is isomorphic to `D.tree`.
      have h0_lt : 0 < D.k := by rw [hDk]; unfold compBagOffset; wr_omega
      refine { nonempty := ⟨⟨⟨0, h0_lt⟩, hX_in_all v hvX ⟨0, h0_lt⟩⟩⟩, preconnected := fun a b => ?_ }
      obtain ⟨w⟩ := hD_conn.preconnected a.1 b.1
      suffices ∀ {x y : Fin D.k} (p : D.tree.Walk x y),
          (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Reachable
            ⟨x, hX_in_all v hvX x⟩ ⟨y, hX_in_all v hvX y⟩ from this w
      intro x y p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons s t _ hst _ ih =>
        exact (show (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Adj
          ⟨s, hX_in_all v hvX s⟩ ⟨t, hX_in_all v hvX t⟩ from hst).reachable.trans ih
    · -- `v ∈ Us[i]` (`v ∉ X`) appears only inside component `i`'s bags.
      obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hvf
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
      have hiD : i < Ds.length := hlen.symm ▸ hi
      have hv_notX : v ∉ X := hU_disjX i hi v hvl
      have hcomp_conn := (hD i hiD).1.2.2.2.2.2.2.2 v (List.mem_toFinset.mpr hvl)
      have hmem_iff : ∀ (t : Fin D.k), v ∈ D.bag t.1 →
          ∃ (s : Fin (Ds[i]'hiD).k), t.1 = compBagOffset Ds i + s.1 ∧ v ∈ (Ds[i]'hiD).bag s.1 := by
        intro t ht
        by_cases ht0 : t.1 = 0
        · rw [ht0, glueTreeDecomps_bag_zero] at ht
          exact absurd (List.mem_toFinset.mp ht) hv_notX
        · obtain ⟨j, hj, s, hs, hts⟩ := exists_comp_of_pos_node Ds (Nat.pos_of_ne_zero ht0) (Nat.lt_of_lt_of_eq t.2 hDk)
          rw [hts, glueTreeDecomps_bag_comp X Ds hj hs] at ht
          rcases Finset.mem_union.mp ht with htX | htB
          · exact absurd (List.mem_toFinset.mp htX) hv_notX
          · have hvj : v ∈ Us[j]'(hlen ▸ hj) :=
              List.mem_toFinset.mp ((hD j hj).1.2.2.2.2.1 ⟨s, hs⟩ htB)
            have hij : j = i := by
              by_contra hne
              exact hU_disj j (hlen ▸ hj) i hi hne v hvj hvl
            subst hij
            exact ⟨⟨s, hs⟩, hts, htB⟩
      obtain ⟨⟨s₀, hs₀⟩⟩ := hcomp_conn.nonempty
      have hs₀_in : v ∈ D.bag (compBagOffset Ds i + s₀.1) := by
        rw [glueTreeDecomps_bag_comp X Ds hiD s₀.2]; exact Finset.mem_union_right _ hs₀
      refine { nonempty := ⟨⟨⟨compBagOffset Ds i + s₀.1, by
          rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩, hs₀_in⟩⟩, preconnected := fun a b => ?_ }
      obtain ⟨sa, hsa_eq, hsa_mem⟩ := hmem_iff a.1 a.2
      obtain ⟨sb, hsb_eq, hsb_mem⟩ := hmem_iff b.1 b.2
      obtain ⟨w⟩ := hcomp_conn.preconnected ⟨sa, hsa_mem⟩ ⟨sb, hsb_mem⟩
      suffices ∀ {x y : {s : Fin (Ds[i]'hiD).k | v ∈ (Ds[i]'hiD).bag s.1}}
          (p : ((Ds[i]'hiD).tree.induce {s : Fin (Ds[i]'hiD).k | v ∈ (Ds[i]'hiD).bag s.1}).Walk x y),
          (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Reachable
            ⟨⟨compBagOffset Ds i + x.1.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩,
              by change v ∈ D.bag (compBagOffset Ds i + x.1.1); rw [glueTreeDecomps_bag_comp X Ds hiD x.1.2]; exact Finset.mem_union_right _ x.2⟩
            ⟨⟨compBagOffset Ds i + y.1.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩,
              by change v ∈ D.bag (compBagOffset Ds i + y.1.1); rw [glueTreeDecomps_bag_comp X Ds hiD y.1.2]; exact Finset.mem_union_right _ y.2⟩ by
        have hr := this w
        have ha_eq : a = ⟨⟨compBagOffset Ds i + sa.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩,
            by change v ∈ D.bag (compBagOffset Ds i + sa.1); rw [glueTreeDecomps_bag_comp X Ds hiD sa.2]; exact Finset.mem_union_right _ hsa_mem⟩ :=
          Subtype.ext (Fin.ext hsa_eq)
        have hb_eq : b = ⟨⟨compBagOffset Ds i + sb.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩,
            by change v ∈ D.bag (compBagOffset Ds i + sb.1); rw [glueTreeDecomps_bag_comp X Ds hiD sb.2]; exact Finset.mem_union_right _ hsb_mem⟩ :=
          Subtype.ext (Fin.ext hsb_eq)
        convert hr using 1
      intro x y p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u₁ u₂ _ hadj _ ih =>
        have hstep : D.tree.Adj
            ⟨compBagOffset Ds i + u₁.1.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩
            ⟨compBagOffset Ds i + u₂.1.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩ := by
          have h := hadj_comp i hiD u₁.1 u₂.1 hadj
          convert h using 1 <;> (ext; dsimp; wr_omega)
        exact (show (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Adj
          ⟨⟨compBagOffset Ds i + u₁.1.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩,
            by change v ∈ D.bag (compBagOffset Ds i + u₁.1.1); rw [glueTreeDecomps_bag_comp X Ds hiD u₁.1.2]; exact Finset.mem_union_right _ u₁.2⟩
          ⟨⟨compBagOffset Ds i + u₂.1.1, by rw [hDk]; have := compBagOffset_add_le Ds hiD; wr_omega⟩,
            by change v ∈ D.bag (compBagOffset Ds i + u₂.1.1); rw [glueTreeDecomps_bag_comp X Ds hiD u₂.1.2]; exact Finset.mem_union_right _ u₂.2⟩
          from hstep).reachable.trans ih
  have hD_width : D.WidthAtMost (w_comp + X.length) := by
    intro t
    by_cases ht0 : t.1 = 0
    · rw [ht0, glueTreeDecomps_bag_zero]
      have hcard : X.toFinset.card ≤ X.length := List.toFinset_card_le X
      wr_omega
    · obtain ⟨i, hi, s, hs, hts⟩ := exists_comp_of_pos_node Ds (Nat.pos_of_ne_zero ht0) (Nat.lt_of_lt_of_eq t.2 hDk)
      rw [hts, glueTreeDecomps_bag_comp X Ds hi hs]
      have h1 : (X.toFinset ∪ (Ds[i]'hi).bag s).card ≤ X.toFinset.card + ((Ds[i]'hi).bag s).card :=
        Finset.card_union_le _ _
      have h2 : X.toFinset.card ≤ X.length := List.toFinset_card_le X
      have h3 : ((Ds[i]'hi).bag s).card ≤ w_comp + 1 := (hD i hi).2 ⟨s, hs⟩
      wr_omega
  exact ⟨hU_all_nd, hU_all_lt, hX_sub_U,
    ⟨hedge_valid, hedge_nodup, hD_tree, hD_empty, hD_bag_sub, hD_cover, hD_edge_cover, hD_run_inter⟩,
    hD_width⟩

/-- Combined pure correctness of the apex-or-folio completion gluing: under the component partition
and folio-preservation hypotheses, `0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode`
satisfies `IsFolioApexAnswer b G X d p`. -/
public theorem glueTreeDecomps_isAnswer {b : ℕ × ℕ × ℕ → ℕ} {G : Graph} {X : List ℕ}
    {Cs Us : List (List ℕ)} {Ds : List TreeDecomp} {w_comp d p : ℕ}
    (hG : G.IsValid) (hX_nd : X.Nodup) (hX_lt : ∀ x ∈ X, x < G.n)
    (hbw : w_comp + X.length ≤ b (p, X.length, d))
    (hlenC : Cs.length = Us.length) (hlenD : Ds.length = Us.length)
    (hC_lt : ∀ i (hi : i < Cs.length), ∀ v ∈ Cs[i]'hi, v < G.n)
    (hC_disjX : ∀ i (hi : i < Cs.length), ∀ v ∈ Cs[i]'hi, v ∉ X)
    (hC_disj : ∀ i (hi : i < Cs.length), ∀ j (hj : j < Cs.length), i ≠ j →
      ∀ v ∈ Cs[i]'hi, v ∉ Cs[j]'hj)
    (hC_cover : ∀ v < G.n, v ∈ X ∨ ∃ i, ∃ hi : i < Cs.length, v ∈ Cs[i]'hi)
    (hC_noCross : ∀ i (hi : i < Cs.length), ∀ j (hj : j < Cs.length), i ≠ j →
      ∀ u ∈ Cs[i]'hi, ∀ v ∈ Cs[j]'hj, ¬ G.adj.Adj u v)
    (hU_sub : ∀ i (hi : i < Us.length), ∀ v ∈ Us[i]'hi, v ∈ Cs[i]'(hlenC.symm ▸ hi))
    (hU_ne : ∀ i (hi : i < Us.length), Us[i]'hi ≠ [])
    (hU_nd : ∀ i (hi : i < Us.length), (Us[i]'hi).Nodup)
    (hU_fol : ∀ i (hi : i < Us.length),
      folioOn G (X.toFinset ∪ (Us[i]'hi).toFinset) X.toFinset d =
      folioOn G (X.toFinset ∪ (Cs[i]'(hlenC.symm ▸ hi)).toFinset) X.toFinset d)
    (hD : ∀ i (hi : i < Ds.length),
      (Ds[i]'hi).IsInducedTreeDecomp G (Us[i]'(hlenD ▸ hi)).toFinset ∧
      (Ds[i]'hi).WidthAtMost w_comp) :
    IsFolioApexAnswer b G X d p (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode) := by
  have hU_lt : ∀ i (hi : i < Us.length), ∀ v ∈ Us[i]'hi, v < G.n := fun i hi v hv =>
    hC_lt i (hlenC.symm ▸ hi) v (hU_sub i hi v hv)
  have hU_disjX : ∀ i (hi : i < Us.length), ∀ v ∈ Us[i]'hi, v ∉ X := fun i hi v hv =>
    hC_disjX i (hlenC.symm ▸ hi) v (hU_sub i hi v hv)
  have hU_disj : ∀ i (hi : i < Us.length), ∀ j (hj : j < Us.length), i ≠ j →
      ∀ v ∈ Us[i]'hi, v ∉ Us[j]'hj := fun i hi j hj hij v hvi hvj =>
    hC_disj i (hlenC.symm ▸ hi) j (hlenC.symm ▸ hj) hij v (hU_sub i hi v hvi) (hU_sub j hj v hvj)
  have hU_noCross : ∀ i (hi : i < Us.length), ∀ j (hj : j < Us.length), i ≠ j →
      ∀ u ∈ Us[i]'hi, ∀ v ∈ Us[j]'hj, ¬ G.adj.Adj u v := fun i hi j hj hij u hu v hv =>
    hC_noCross i (hlenC.symm ▸ hi) j (hlenC.symm ▸ hj) hij u (hU_sub i hi u hu) v (hU_sub j hj v hv)
  obtain ⟨hUnd, hUlt, hXsub, hDind, hDw⟩ := glueTreeDecomps_valid
    hX_nd hX_lt hlenD hU_ne hU_nd hU_lt hU_disjX hU_disj hU_noCross hD
  have hfol : folioOn G (glueU X Us).toFinset X.toFinset d = folio G X.toFinset d := by
    let Cfin : Fin Us.length → Finset ℕ := fun i => (Cs[i.1]'(hlenC.symm ▸ i.2)).toFinset
    let Ufin : Fin Us.length → Finset ℕ := fun i => (Us[i.1]'i.2).toFinset
    have hEqU : (glueU X Us).toFinset = X.toFinset ∪ Finset.univ.biUnion Ufin := by
      ext v
      simp only [glueU, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
        List.mem_flatten, Finset.mem_biUnion, Finset.mem_univ, true_and, Ufin]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨l, hl, hvl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
        exact ⟨⟨i, hi⟩, hvl⟩
      · rintro ⟨i, hvi⟩
        exact ⟨Us[i.1]'i.2, List.getElem_mem i.2, hvi⟩
    rw [hEqU]
    refine folioOn_glue_components hG (fun x hx => Finset.mem_range.mpr (hX_lt x (List.mem_toFinset.mp hx)))
      Cfin Ufin
      (fun i v hv => Finset.mem_range.mpr (hC_lt i.1 _ v (List.mem_toFinset.mp hv)))
      (fun i => Finset.disjoint_left.mpr fun v hv hvX =>
        hC_disjX i.1 _ v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hvX))
      (fun i j hij => Finset.disjoint_left.mpr fun v hvi hvj =>
        hC_disj i.1 _ j.1 _ (fun h => hij (Fin.ext h)) v (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj))
      (fun v hv => by
        rcases hC_cover v (Finset.mem_range.mp hv) with hvX | ⟨i, hi, hvi⟩
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hvX)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i, hlenC ▸ hi⟩, Finset.mem_univ _,
            List.mem_toFinset.mpr hvi⟩))
      (fun i j hij u hu v hv => hC_noCross i.1 _ j.1 _ (fun h => hij (Fin.ext h)) u
        (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv))
      (fun i v hv => List.mem_toFinset.mpr (hU_sub i.1 i.2 v (List.mem_toFinset.mp hv)))
      d (fun i => hU_fol i.1 i.2)
  exact Or.inl ⟨glueU X Us, glueTreeDecomps X Ds, rfl, hUnd, hUlt, hXsub, hDind,
    fun t => le_trans (hDw t) (by wr_omega), hfol⟩

/-! ## Section 3: Verified parameter-free Word-RAM module `folioApexGlueMod` -/

/-- Copy `len` words from `src[0..len-1]` to `dst[0..len-1]`, returning `dst + len`. -/
wram_def folioApexCopyWords (src, len, dst) {
  for i in 0 .. len {
    v := mem[src + i]
    mem[dst + i] := v
    skip
  }
  return dst + len
}

/-- Emit `0 :: encList (glueU X Us)` at `out`, returning the next free output pointer. -/
wram_def folioApexEmitGlueU (copyP : ℕ) (xPtr, xLen, uOff, uData, r, out) {
  totUs := mem[uOff + r]
  mem[out] := 0
  mem[out + 1] := xLen + totUs
  cur := copyP(xPtr, xLen, out + 2)
  cur := copyP(uData, totUs, cur)
  return cur
}

/-- Sum `1 + ∑_{i < r} (Ds[i]).k` by reading the leading word of each `(Ds[i]).encode`. -/
wram_def folioApexSumCompK (dOff, dEnc, r) {
  acc := 1
  for i in 0 .. r {
    pos := mem[dOff + i]
    k := mem[dEnc + pos]
    acc := acc + k
    skip
  }
  return acc
}

/-- Emit the `k_i` bags of component `i` (each prefixed with `X`), recording the start offset of
component `i`'s encoded tree edges in `ePos[i]`, and returning the updated output pointer. -/
wram_def folioApexEmitCompBags (copyP : ℕ) (xPtr, xLen, dOff, dEnc, i, ePos, cur) {
  pos := mem[dOff + i]
  k := mem[dEnc + pos]
  pos := pos + 1
  for t in 0 .. k {
    bLen := mem[dEnc + pos]
    mem[cur] := xLen + bLen
    cur := copyP(xPtr, xLen, cur + 1)
    cur := copyP(dEnc + pos + 1, bLen, cur)
    pos := pos + 1 + bLen
    skip
  }
  mem[ePos + i] := pos
  return cur
}

/-- Emit `encLists (glueTreeDecomps X Ds).bags` at `cur`, populating `ePos[0..r-1]`. -/
wram_def folioApexEmitAllBags (copyP sumKP compBagsP : ℕ) (xPtr, xLen, dOff, dEnc, r, ePos, cur) {
  totK := sumKP(dOff, dEnc, r)
  mem[cur] := totK
  mem[cur + 1] := xLen
  cur := copyP(xPtr, xLen, cur + 2)
  for i in 0 .. r {
    cur := compBagsP(xPtr, xLen, dOff, dEnc, i, ePos, cur)
    skip
  }
  return cur
}

/-- Sum `∑_{i < r} (1 + (Ds[i]).treeEdges.length)` using `ePos[0..r-1]`. -/
wram_def folioApexSumCompE (dEnc, ePos, r) {
  acc := 0
  for i in 0 .. r {
    pos := mem[ePos + i]
    eCnt := mem[dEnc + pos]
    acc := acc + 1 + eCnt
    skip
  }
  return acc
}

/-- Emit `eCnt` shifted tree edges `(u + off, v + off)` from `dEnc[src .. src + 2*eCnt - 1]`
into `cur[0 .. 2*eCnt - 1]`, returning `cur + 2 * eCnt`. -/
wram_def folioApexEmitShiftedEdges (dEnc, src, eCnt, off, cur) {
  for j in 0 .. eCnt {
    u := mem[dEnc + src + j + j]
    v := mem[dEnc + src + j + j + 1]
    mem[cur + j + j] := u + off
    mem[cur + j + j + 1] := v + off
    skip
  }
  return cur + eCnt + eCnt
}

/-- Emit `encPairs (glueTreeDecomps X Ds).treeEdges` at `cur`, returning the end pointer. -/
wram_def folioApexEmitAllEdges (sumEP shiftEP : ℕ) (dOff, dEnc, ePos, r, cur) {
  totE := sumEP(dEnc, ePos, r)
  mem[cur] := totE
  cur := cur + 1
  off := 1
  for i in 0 .. r {
    mem[cur] := 0
    mem[cur + 1] := off
    cur := cur + 2
    pos := mem[ePos + i]
    eCnt := mem[dEnc + pos]
    cur := shiftEP(dEnc, pos + 1, eCnt, off, cur)
    kPos := mem[dOff + i]
    k := mem[dEnc + kPos]
    off := off + k
    skip
  }
  return cur
}

/-- Top-level component-gluing writer (apex-or-folio completion step):
writes `0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode` contiguously at `out`,
using `r` scratch words at `ePos`, and returns the end pointer. -/
wram_def folioApexGlueAnswer (emitUP allBagsP allEdgesP : ℕ) (xPtr, xLen, uOff, uData, dOff, dEnc, r, ePos, out) {
  cur := emitUP(xPtr, xLen, uOff, uData, r, out)
  cur := allBagsP(xPtr, xLen, dOff, dEnc, r, ePos, cur)
  cur := allEdgesP(dOff, dEnc, ePos, r, cur)
  return cur
}

/-! ### Encoding decomposition helpers & specifications -/

/-- Exact offset of `encPairs D.treeEdges` inside `D.encode`. -/
def tdEdgeOffset (D : TreeDecomp) : ℕ :=
  (encLists D.bags).length

lemma tdEncode_split (D : TreeDecomp) :
    D.encode = D.k :: D.bags.flatMap encList ++ (D.treeEdges.length :: D.treeEdges.flatMap fun e => [e.1, e.2]) := by
  rfl

lemma tdEdgeOffset_eq (D : TreeDecomp) :
    tdEdgeOffset D = 1 + (D.bags.flatMap encList).length := by
  simp [tdEdgeOffset, encLists]; wr_omega

/-- Sum of bag-list lengths across `Ds`. -/
def totalBagWords (X : List ℕ) (Ds : List TreeDecomp) : ℕ :=
  (encLists (glueTreeDecomps X Ds).bags).length

/-- Total output length of `0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode`. -/
public def folioApexGlueOutLen (X : List ℕ) (Us : List (List ℕ)) (Ds : List TreeDecomp) : ℕ :=
  (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode).length

/-- Total number of bags across `Ds` (`∑ (Ds[i]).k`). -/
def sumCompKVal (Ds : List TreeDecomp) : ℕ :=
  (Ds.map TreeDecomp.k).sum

/-- Total number of component tree edges across `Ds` (`∑ (Ds[i]).treeEdges.length`). -/
def sumCompEVal (Ds : List TreeDecomp) : ℕ :=
  (Ds.map fun D => D.treeEdges.length).sum

/-- Exact `ePos` table produced by `folioApexEmitAllBags`: for `i < r`,
`start dFn i + tdEdgeOffset (Ds[i])`. -/
def compEdgePosTable (Ds : List TreeDecomp) : List ℕ :=
  let dFn (i : ℕ) : List ℕ := (Ds.getD i ⟨[], []⟩).encode
  (List.range Ds.length).map fun i => start dFn i + tdEdgeOffset (Ds.getD i ⟨[], []⟩)

/-- Step budget of `folioApexGlueAnswer`. -/
public def folioApexGlueCost (X : List ℕ) (Us : List (List ℕ)) (Ds : List TreeDecomp) : ℕ :=
  let dFn (i : ℕ) : List ℕ := (Ds.getD i ⟨[], []⟩).encode
  45 * (X.length + Us.flatten.length) +
  50 * totalBagWords X Ds +
  90 * sumCompKVal Ds +
  70 * sumCompEVal Ds +
  280 * Ds.length +
  10 * start dFn Ds.length + 500

def folioApexCopyWordsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, dst) args => ⨆ src : ℕ,
    ⌜args = [src, xs.length, dst] ∧ 10 < 2 ^ w ∧
      src + xs.length < 2 ^ w ∧ dst + xs.length < 2 ^ w⌝ *
    Assn.list src xs * Assn.free dst xs.length * $ ((35 * xs.length + 25 : ℕ) : ℤ)
  post := fun (xs, dst) args ret => ⨆ src : ℕ,
    ⌜args = [src, xs.length, dst] ∧ ret = dst + xs.length⌝ *
    Assn.list src xs * Assn.list dst xs

def folioApexEmitGlueUSpec (w : ℕ) : Spec (List ℕ × List (List ℕ) × ℕ) where
  pre := fun (X, Us, rem) args => ⨆ (xPtr : ℕ) (uOff : ℕ) (uData : ℕ) (out : ℕ),
    let uFn (i : ℕ) : List ℕ := Us.getD i []
    let uEnc := 0 :: encList (glueU X Us)
    ⌜args = [xPtr, X.length, uOff, uData, Us.length, out] ∧ 10 < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧ uOff + Us.length + 1 < 2 ^ w ∧
      uData + start uFn Us.length < 2 ^ w ∧ out + uEnc.length + rem < 2 ^ w⌝ *
    Assn.list xPtr X * Assn.adj uOff uData Us.length uFn *
    Assn.free out (uEnc.length + rem) *
    $ ((40 * (X.length + Us.flatten.length) + 120 : ℕ) : ℤ)
  post := fun (X, Us, rem) args ret => ⨆ (xPtr : ℕ) (uOff : ℕ) (uData : ℕ) (out : ℕ),
    let uFn (i : ℕ) : List ℕ := Us.getD i []
    let uEnc := 0 :: encList (glueU X Us)
    ⌜args = [xPtr, X.length, uOff, uData, Us.length, out] ∧ ret = out + uEnc.length⌝ *
    Assn.list xPtr X * Assn.adj uOff uData Us.length uFn *
    Assn.list out uEnc * Assn.free ret rem

def folioApexSumCompKSpec (w : ℕ) : Spec (List TreeDecomp) where
  pre := fun Ds args => ⨆ (dOff : ℕ) (dEnc : ℕ),
    let dFn (i : ℕ) : List ℕ := (Ds.getD i ⟨[], []⟩).encode
    ⌜args = [dOff, dEnc, Ds.length] ∧ 10 < 2 ^ w ∧
      1 + sumCompKVal Ds < 2 ^ w ∧
      dOff + Ds.length + 1 < 2 ^ w ∧ dEnc + start dFn Ds.length < 2 ^ w⌝ *
    Assn.adj dOff dEnc Ds.length dFn *
    $ ((35 * Ds.length + 30 : ℕ) : ℤ)
  post := fun Ds args ret => ⨆ (dOff : ℕ) (dEnc : ℕ),
    let dFn (i : ℕ) : List ℕ := (Ds.getD i ⟨[], []⟩).encode
    ⌜args = [dOff, dEnc, Ds.length] ∧ ret = 1 + sumCompKVal Ds⌝ *
    Assn.adj dOff dEnc Ds.length dFn

def folioApexEmitCompBagsSpec (w : ℕ) : Spec (List ℕ × List TreeDecomp × ℕ × List ℕ × ℕ) where
  pre := fun (X, Ds, i, ePos, rem) args => ⨆ (xPtr : ℕ) (dOff : ℕ) (dEnc : ℕ) (ePosP : ℕ) (cur : ℕ),
    let dFn (j : ℕ) : List ℕ := (Ds.getD j ⟨[], []⟩).encode
    let Di := Ds.getD i ⟨[], []⟩
    let outB := (Di.bags.map fun b => X ++ b).flatMap encList
    ⌜args = [xPtr, X.length, dOff, dEnc, i, ePosP, cur] ∧ 10 < 2 ^ w ∧
      i < Ds.length ∧ ePos.length = Ds.length ∧
      xPtr + X.length < 2 ^ w ∧ dOff + Ds.length + 1 < 2 ^ w ∧
      dEnc + start dFn Ds.length < 2 ^ w ∧ ePosP + Ds.length < 2 ^ w ∧
      cur + outB.length + rem < 2 ^ w⌝ *
    Assn.list xPtr X * Assn.adj dOff dEnc Ds.length dFn *
    Assn.list ePosP ePos * Assn.free cur (outB.length + rem) *
    $ ((45 * outB.length + 80 * Di.k + 60 : ℕ) : ℤ)
  post := fun (X, Ds, i, ePos, rem) args ret => ⨆ (xPtr : ℕ) (dOff : ℕ) (dEnc : ℕ) (ePosP : ℕ) (cur : ℕ),
    let dFn (j : ℕ) : List ℕ := (Ds.getD j ⟨[], []⟩).encode
    let Di := Ds.getD i ⟨[], []⟩
    let outB := (Di.bags.map fun b => X ++ b).flatMap encList
    ⌜args = [xPtr, X.length, dOff, dEnc, i, ePosP, cur] ∧ ret = cur + outB.length⌝ *
    Assn.list xPtr X * Assn.adj dOff dEnc Ds.length dFn *
    Assn.list ePosP (ePos.set i (start dFn i + tdEdgeOffset Di)) *
    Assn.list cur outB * Assn.free ret rem

def folioApexEmitAllBagsSpec (w : ℕ) : Spec (List ℕ × List TreeDecomp × ℕ) where
  pre := fun (X, Ds, rem) args => ⨆ (xPtr : ℕ) (dOff : ℕ) (dEnc : ℕ) (ePosP : ℕ) (cur : ℕ),
    let dFn (j : ℕ) : List ℕ := (Ds.getD j ⟨[], []⟩).encode
    let bagsEnc := encLists (glueTreeDecomps X Ds).bags
    ⌜args = [xPtr, X.length, dOff, dEnc, Ds.length, ePosP, cur] ∧ 10 < 2 ^ w ∧
      1 + sumCompKVal Ds < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧ dOff + Ds.length + 1 < 2 ^ w ∧
      dEnc + start dFn Ds.length < 2 ^ w ∧ ePosP + Ds.length < 2 ^ w ∧
      cur + bagsEnc.length + rem < 2 ^ w⌝ *
    Assn.list xPtr X * Assn.adj dOff dEnc Ds.length dFn *
    Assn.free ePosP Ds.length * Assn.free cur (bagsEnc.length + rem) *
    $ ((48 * bagsEnc.length + 85 * sumCompKVal Ds + 130 * Ds.length + 140 : ℕ) : ℤ)
  post := fun (X, Ds, rem) args ret => ⨆ (xPtr : ℕ) (dOff : ℕ) (dEnc : ℕ) (ePosP : ℕ) (cur : ℕ),
    let dFn (j : ℕ) : List ℕ := (Ds.getD j ⟨[], []⟩).encode
    let bagsEnc := encLists (glueTreeDecomps X Ds).bags
    ⌜args = [xPtr, X.length, dOff, dEnc, Ds.length, ePosP, cur] ∧ ret = cur + bagsEnc.length⌝ *
    Assn.list xPtr X * Assn.adj dOff dEnc Ds.length dFn *
    Assn.list ePosP (compEdgePosTable Ds) *
    Assn.list cur bagsEnc * Assn.free ret rem

def folioApexSumCompESpec (w : ℕ) : Spec (List TreeDecomp) where
  pre := fun Ds args => ⨆ (dEnc : ℕ) (ePosP : ℕ),
    let dFn (j : ℕ) : List ℕ := (Ds.getD j ⟨[], []⟩).encode
    ⌜args = [dEnc, ePosP, Ds.length] ∧ 10 < 2 ^ w ∧
      Ds.length + sumCompEVal Ds < 2 ^ w ∧
      dEnc + start dFn Ds.length < 2 ^ w ∧ ePosP + Ds.length < 2 ^ w⌝ *
    Assn.list dEnc (targets Ds.length dFn) * Assn.list ePosP (compEdgePosTable Ds) *
    $ ((35 * Ds.length + 30 : ℕ) : ℤ)
  post := fun Ds args ret => ⨆ (dEnc : ℕ) (ePosP : ℕ),
    let dFn (j : ℕ) : List ℕ := (Ds.getD j ⟨[], []⟩).encode
    ⌜args = [dEnc, ePosP, Ds.length] ∧ ret = Ds.length + sumCompEVal Ds⌝ *
    Assn.list dEnc (targets Ds.length dFn) * Assn.list ePosP (compEdgePosTable Ds)

def folioApexEmitShiftedEdgesSpec (w : ℕ) : Spec (List ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) where
  pre := fun (dEncList, src, es, off, rem) args => ⨆ (dEnc : ℕ) (cur : ℕ),
    ⌜args = [dEnc, src, es.length, off, cur] ∧ 10 < 2 ^ w ∧
      src + 2 * es.length ≤ dEncList.length ∧
      (∀ j (hj : j < es.length),
        dEncList.getD (src + 2 * j) 0 = (es[j]'hj).1 ∧
        dEncList.getD (src + 2 * j + 1) 0 = (es[j]'hj).2 ∧
        (es[j]'hj).1 + off < 2 ^ w ∧ (es[j]'hj).2 + off < 2 ^ w) ∧
      dEnc + dEncList.length < 2 ^ w ∧ cur + 2 * es.length + rem < 2 ^ w⌝ *
    Assn.list dEnc dEncList * Assn.free cur (2 * es.length + rem) *
    $ ((55 * es.length + 30 : ℕ) : ℤ)
  post := fun (dEncList, src, es, off, rem) args ret => ⨆ (dEnc : ℕ) (cur : ℕ),
    let outE := (es.map fun e => (e.1 + off, e.2 + off)).flatMap fun e => [e.1, e.2]
    ⌜args = [dEnc, src, es.length, off, cur] ∧ ret = cur + 2 * es.length⌝ *
    Assn.list dEnc dEncList * Assn.list cur outE * Assn.free ret rem

def folioApexEmitAllEdgesSpec (w : ℕ) : Spec (List ℕ × List TreeDecomp × ℕ) where
  pre := fun (X, Ds, rem) args => ⨆ (dOff : ℕ) (dEnc : ℕ) (ePosP : ℕ) (cur : ℕ),
    let dFn (j : ℕ) : List ℕ := (Ds.getD j ⟨[], []⟩).encode
    let edgesEnc := encPairs (glueTreeDecomps X Ds).treeEdges
    ⌜args = [dOff, dEnc, ePosP, Ds.length, cur] ∧ 10 < 2 ^ w ∧
      (∀ i (hi : i < Ds.length), ∀ e ∈ (Ds[i]'hi).treeEdges, e.1 < (Ds[i]'hi).k ∧ e.2 < (Ds[i]'hi).k) ∧
      1 + sumCompKVal Ds < 2 ^ w ∧ Ds.length + sumCompEVal Ds < 2 ^ w ∧
      dOff + Ds.length + 1 < 2 ^ w ∧ dEnc + start dFn Ds.length < 2 ^ w ∧
      ePosP + Ds.length < 2 ^ w ∧ cur + edgesEnc.length + rem < 2 ^ w⌝ *
    Assn.adj dOff dEnc Ds.length dFn * Assn.list ePosP (compEdgePosTable Ds) *
    Assn.free cur (edgesEnc.length + rem) *
    $ ((65 * sumCompEVal Ds + 130 * Ds.length + 80 : ℕ) : ℤ)
  post := fun (X, Ds, rem) args ret => ⨆ (dOff : ℕ) (dEnc : ℕ) (ePosP : ℕ) (cur : ℕ),
    let dFn (j : ℕ) : List ℕ := (Ds.getD j ⟨[], []⟩).encode
    let edgesEnc := encPairs (glueTreeDecomps X Ds).treeEdges
    ⌜args = [dOff, dEnc, ePosP, Ds.length, cur] ∧ ret = cur + edgesEnc.length⌝ *
    Assn.adj dOff dEnc Ds.length dFn * Assn.list ePosP (compEdgePosTable Ds) *
    Assn.list cur edgesEnc * Assn.free ret rem

/-- Complete specification of `folioApexGlueAnswer` (apex-or-folio completion step):
writes `0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode` contiguously at `out`,
preserving trailing free memory `rem`, and returns the end pointer. -/
public def folioApexGlueAnswerSpec (w : ℕ) : Spec (List ℕ × List (List ℕ) × List TreeDecomp × ℕ) where
  pre := fun (X, Us, Ds, rem) args =>
    ⨆ (xPtr : ℕ) (uOff : ℕ) (uData : ℕ) (dOff : ℕ) (dEnc : ℕ) (ePosP : ℕ) (out : ℕ),
    let uFn (i : ℕ) : List ℕ := Us.getD i []
    let dFn (i : ℕ) : List ℕ := (Ds.getD i ⟨[], []⟩).encode
    let outLen := folioApexGlueOutLen X Us Ds
    ⌜args = [xPtr, X.length, uOff, uData, dOff, dEnc, Ds.length, ePosP, out] ∧
      10 < 2 ^ w ∧ Ds.length = Us.length ∧
      (∀ i (hi : i < Ds.length), ∀ e ∈ (Ds[i]'hi).treeEdges, e.1 < (Ds[i]'hi).k ∧ e.2 < (Ds[i]'hi).k) ∧
      1 + sumCompKVal Ds < 2 ^ w ∧ Ds.length + sumCompEVal Ds < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧ uOff + Us.length + 1 < 2 ^ w ∧
      uData + start uFn Us.length < 2 ^ w ∧
      dOff + Ds.length + 1 < 2 ^ w ∧ dEnc + start dFn Ds.length < 2 ^ w ∧
      ePosP + Ds.length < 2 ^ w ∧ out + outLen + rem < 2 ^ w⌝ *
    Assn.list xPtr X * Assn.adj uOff uData Us.length uFn *
    Assn.adj dOff dEnc Ds.length dFn *
    Assn.free ePosP Ds.length * Assn.free out (outLen + rem) *
    $ (folioApexGlueCost X Us Ds : ℤ)
  post := fun (X, Us, Ds, rem) args ret =>
    ⨆ (xPtr : ℕ) (uOff : ℕ) (uData : ℕ) (dOff : ℕ) (dEnc : ℕ) (ePosP : ℕ) (out : ℕ),
    let uFn (i : ℕ) : List ℕ := Us.getD i []
    let dFn (i : ℕ) : List ℕ := (Ds.getD i ⟨[], []⟩).encode
    let ans := 0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode
    ⌜args = [xPtr, X.length, uOff, uData, dOff, dEnc, Ds.length, ePosP, out] ∧
      ret = out + ans.length⌝ *
    Assn.list xPtr X * Assn.adj uOff uData Us.length uFn *
    Assn.adj dOff dEnc Ds.length dFn *
    Assn.block ePosP Ds.length * Assn.list out ans * Assn.free ret rem

/-! ### Helper list lemmas for `targets` and `encLists` -/

private lemma targets_eq_flatten_getD (Us : List (List ℕ)) :
    targets Us.length (fun i => Us.getD i []) = Us.flatten := by
  have h : ∀ (L : List (List ℕ)) (k : ℕ), k ≤ L.length →
      targets k (fun i => L.getD i []) = (L.take k).flatten := by
    intro L k
    induction k with
    | zero => intro _; simp [targets]
    | succ k ih =>
      intro hk
      rw [targets_succ, ih (by wr_omega), List.take_add_one,
        List.getElem?_eq_getElem (by wr_omega), Option.toList_some, List.flatten_append,
        List.flatten_singleton, List.getD_eq_getElem _ _ (by wr_omega)]
  simpa using h Us Us.length le_rfl

private lemma start_eq_flatten_len (Us : List (List ℕ)) :
    start (fun i => Us.getD i []) Us.length = Us.flatten.length := by
  rw [← length_targets, targets_eq_flatten_getD]

private lemma targets_slice_eq {n : ℕ} {f : ℕ → List ℕ} {i : ℕ} (hi : i < n) :
    ((targets n f).drop (start f i)).take (f i).length = f i := by
  have h1 : targets n f = targets i f ++ f i ++ ((targets n f).drop (start f (i + 1))) := by
    have hpref : (targets n f).take (start f (i + 1)) = targets (i + 1) f := by
      have : ∀ m, i + 1 ≤ m → (targets m f).take (start f (i + 1)) = targets (i + 1) f := by
        intro m
        induction m with
        | zero => intro h; wr_omega
        | succ m ih =>
          intro hm
          rcases Nat.eq_or_lt_of_le hm with heq | hlt
          · have : i = m := by wr_omega
            subst this
            rw [← length_targets, List.take_length]
          · rw [targets_succ, List.take_append_of_le_length (by rw [length_targets]; exact start_mono f (by wr_omega))]
            exact ih (by wr_omega)
      exact this n hi
    conv_lhs => rw [← List.take_append_drop (start f (i + 1)) (targets n f), hpref, targets_succ]
  rw [h1, List.append_assoc, show start f i = (targets i f).length from (length_targets i f).symm,
    List.drop_left, List.take_left]

private lemma list_slice_split {α : Type} (l : List α) {pos len : ℕ} (_h : pos + len ≤ l.length) :
    l = l.take pos ++ (l.drop pos).take len ++ l.drop (pos + len) := by
  have h1 : l.drop pos = (l.drop pos).take len ++ (l.drop pos).drop len :=
    (List.take_append_drop len (l.drop pos)).symm
  rw [List.drop_drop] at h1
  conv_lhs => rw [← List.take_append_drop pos l, h1, ← List.append_assoc]

/-! ### Verification of every procedure in `folioApexGlueMod` -/

theorem folioApexCopyWords_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexCopyWords) :
    Meets w prog f (folioApexCopyWordsSpec w) := by
  sep_enter ⟨xs, dst⟩ with h10 hsrc hdst
  sep_apply (show Assn.free dst xs.length =
      Assn.list dst (xs.take 0) * Assn.free (dst + 0) (xs.length - 0) by simp)
  sep_for (fun i (v_t : ℕ) =>
    ⟨[src, xs.length, dst, i, v_t], i ≤ xs.length, 25 * (xs.length - i) + 10,
      [Assn.list src xs, Assn.list dst (xs.take i), Assn.free (dst + i) (xs.length - i)]⟩)
    with v_t
  · have hsp : xs.length - i = 1 + (xs.length - (i + 1)) := by wr_omega
    rw [hsp]
    sep_apply (Assn.free_add (dst + i) 1 (xs.length - (i + 1)))
    sep_step -- v := mem[src + i]
    sep_step -- mem[dst + i] := v
    have hlist : Assn.list dst (xs.take i) * Assn.list (dst + i) ((List.replicate 1 0).set 0 (xs[i]'hhi)) =
        Assn.list dst (xs.take (i + 1)) := by
      have hl : (xs.take i).length = i := by simp [Nat.min_eq_left (by wr_omega : i ≤ xs.length)]
      rw [show dst + i = dst + (xs.take i).length by rw [hl], ← Assn.list_append]
      congr 1
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]; rfl
    rw [show dst + i + 1 = dst + (i + 1) by wr_omega]
    sep_apply hlist
    sep_run
  · rw [Nat.sub_self, Assn.free_zero, List.take_length]
    sep_run

theorem folioApexEmitGlueU_meets {w : ℕ} {prog : Program} {f fCopy : ℕ}
    (hp : prog.procs[f]? = some (folioApexEmitGlueU fCopy))
    (hCopy : Meets w prog fCopy (folioApexCopyWordsSpec w)) :
    Meets w prog f (folioApexEmitGlueUSpec w) := by
  sep_enter ⟨X, Us, rem⟩ with h10 hx huOff huData hout
  wr_set uFn : ℕ → List ℕ := fun i => Us.getD i []
  have huFlat : targets Us.length uFn = Us.flatten := targets_eq_flatten_getD Us
  have huStart : start uFn Us.length = Us.flatten.length := start_eq_flatten_len Us
  have huEncLen : (0 :: encList (glueU X Us)).length = 2 + X.length + Us.flatten.length := by
    simp [encList, glueU]; wr_omega
  -- output header fits in a word
  have hout2 : out + 2 < 2 ^ w := by have := hout; simp [encList, glueU] at this; wr_omega
  sep_apply (adj_eq uOff uData Us.length uFn).symm
  have hlo := length_offsets Us.length uFn
  have hOr : (offsets Us.length uFn)[Us.length]'(by wr_omega) = start uFn Us.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ le_rfl]
  rw [show (encList (glueU X Us)).length + 1 + rem = 2 + (X.length + (Us.flatten.length + rem)) by
    simp [encList, glueU]; wr_omega]
  sep_apply (Assn.free_add out 2 _)
  sep_step -- totUs := mem[uOff + r]
  rw [hOr] at htotUs; subst htotUs
  rw [huStart, huFlat]
  sep_step -- mem[out] := 0
  sep_step -- mem[out + 1] := xLen + totUs
  sep_apply (Assn.free_add' (out + 2) X.length (Us.flatten.length + rem))
  sep_step -- cur := copyP(xPtr, xLen, out + 2)
  sep_apply (Assn.free_add' (out + 2 + X.length) Us.flatten.length rem)
  sep_step -- cur := copyP(uData, totUs, cur)
  have hhdr : ((List.replicate 2 0).set 0 0).set 1 (X.length + Us.flatten.length) =
      [0, X.length + Us.flatten.length] := by simp [List.set]
  rw [hhdr]
  have hcomb :
      Assn.list out [0, X.length + Us.flatten.length] *
      Assn.list (out + 2) X *
      Assn.list (out + 2 + X.length) Us.flatten =
      Assn.list out (0 :: encList (glueU X Us)) := by
    unfold encList glueU
    have hlen2 : ([0, X.length + Us.flatten.length] : List ℕ).length = 2 := rfl
    rw [show out + 2 = out + ([0, X.length + Us.flatten.length] : List ℕ).length by rfl,
      ← Assn.list_append]
    rw [show out + ([0, X.length + Us.flatten.length] : List ℕ).length + X.length =
      out + ([0, X.length + Us.flatten.length] ++ X).length by simp; wr_omega, ← Assn.list_append]
    simp [List.length_append]
  sep_apply (show Assn.list uOff (offsets Us.length uFn) * Assn.list uData Us.flatten =
      Assn.adj uOff uData Us.length uFn by rw [← huFlat, adj_eq])
  sep_apply hcomb
  sep_run

theorem folioApexSumCompK_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexSumCompK) :
    Meets w prog f (folioApexSumCompKSpec w) := by
  sep_enter Ds with h10 hKlt hdOff hdEnc
  wr_set dFn : ℕ → List ℕ := fun i => (Ds.getD i ⟨[], []⟩).encode
  sep_apply (adj_eq dOff dEnc Ds.length dFn).symm
  sep_step -- acc := 1
  let prefK (m : ℕ) : ℕ := 1 + ((Ds.take m).map TreeDecomp.k).sum
  have hpref_le : ∀ m ≤ Ds.length, prefK m ≤ 1 + sumCompKVal Ds := fun m hm => by
    unfold prefK sumCompKVal
    have hsub : Ds.take m ++ Ds.drop m = Ds := List.take_append_drop m Ds
    have hsum : (Ds.map TreeDecomp.k).sum =
        ((Ds.take m).map TreeDecomp.k).sum + ((Ds.drop m).map TreeDecomp.k).sum := by
      rw [← List.sum_append, ← List.map_append, hsub]
    wr_omega
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[dOff, dEnc, Ds.length, prefK i, i, t.1, t.2], i ≤ Ds.length, 25 * (Ds.length - i) + 10,
      [Assn.list dOff (offsets Ds.length dFn), Assn.list dEnc (targets Ds.length dFn)]⟩)
    with ⟨pos_t, k_t⟩
  · have hlo := length_offsets Ds.length dFn
    have hlt := length_targets Ds.length dFn
    have hOi : (offsets Ds.length dFn)[i]'(by wr_omega) = start dFn i := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hsu := start_succ dFn i
    have hsn := start_mono dFn (show i + 1 ≤ Ds.length by wr_omega)
    have hdLen : 0 < (dFn i).length := by
      dsimp only [dFn]; rw [tdEncode_split]; simp
    have hKget : (targets Ds.length dFn)[start dFn i]'(by wr_omega) = (Ds[i]'hhi).k := by
      rw [← List.getD_eq_getElem _ 0, show start dFn i = start dFn i + 0 by wr_omega,
        targets_getD hhi hdLen]
      dsimp only [dFn]; rw [List.getD_eq_getElem _ _ hhi, tdEncode_split]; rfl
    have hstepK : prefK (i + 1) = prefK i + (Ds[i]'hhi).k := by
      unfold prefK
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.map_append, List.sum_append]
      simp; wr_omega
    have hple := hpref_le (i + 1) (by wr_omega)
    sep_step -- pos := mem[dOff + i]
    rw [hOi] at hpos; subst hpos
    sep_step -- k := mem[dEnc + pos]
    rw [hKget] at hk; subst hk
    sep_step -- acc := acc + k
    subst hacc
    rw [← hstepK]
    sep_run
  · have hfin : prefK Ds.length = 1 + sumCompKVal Ds := by
      unfold prefK sumCompKVal; rw [List.take_length]
    rw [hfin]
    sep_apply (adj_eq dOff dEnc Ds.length dFn)
    sep_run

theorem folioApexEmitCompBags_meets {w : ℕ} {prog : Program} {f fCopy : ℕ}
    (hp : prog.procs[f]? = some (folioApexEmitCompBags fCopy))
    (hCopy : Meets w prog fCopy (folioApexCopyWordsSpec w)) :
    Meets w prog f (folioApexEmitCompBagsSpec w) := by
  sep_enter ⟨X, Ds, i, ePos, rem⟩ with h10 hi hePosLen hx hdOff hdEnc hePosP hcur
  wr_set dFn : ℕ → List ℕ := fun j => (Ds.getD j ⟨[], []⟩).encode
  wr_set Di := Ds.getD i ⟨[], []⟩
  wr_set outB := (Di.bags.map fun b => X ++ b).flatMap encList
  sep_apply (adj_eq dOff dEnc Ds.length dFn).symm
  have hlo := length_offsets Ds.length dFn
  have hlt := length_targets Ds.length dFn
  have hOi : (offsets Ds.length dFn)[i]'(by wr_omega) = start dFn i := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hsu := start_succ dFn i
  have hsn := start_mono dFn (show i + 1 ≤ Ds.length by wr_omega)
  have hdLen : 0 < (dFn i).length := by dsimp only [dFn]; rw [tdEncode_split]; simp
  have hKget : (targets Ds.length dFn)[start dFn i]'(by wr_omega) = Di.k := by
    rw [← List.getD_eq_getElem _ 0, show start dFn i = start dFn i + 0 by wr_omega,
      targets_getD hi hdLen]
    dsimp only [dFn, Di]; rw [tdEncode_split]; rfl
  let inPos (t : ℕ) : ℕ := start dFn i + 1 + ((Di.bags.take t).flatMap encList).length
  let prefOut (t : ℕ) : List ℕ := ((Di.bags.take t).map fun b => X ++ b).flatMap encList
  let suffOut (t : ℕ) : List ℕ := ((Di.bags.drop t).map fun b => X ++ b).flatMap encList
  have hps : ∀ t, prefOut t ++ suffOut t = outB := fun t => by
    dsimp only [prefOut, suffOut, outB]
    rw [← List.flatMap_append, ← List.map_append, List.take_append_drop]
  have hps_len : ∀ t, (prefOut t).length + (suffOut t).length = outB.length := fun t => by
    rw [← List.length_append, hps t]
  have hinPos_le : ∀ t ≤ Di.k, inPos t ≤ start dFn i + (dFn i).length := fun t ht => by
    have h1 : ((Di.bags.take t).flatMap encList).length ≤ (Di.bags.flatMap encList).length := by
      have := List.take_append_drop t Di.bags
      have hlen_eq : (Di.bags.flatMap encList).length =
          ((Di.bags.take t).flatMap encList).length + ((Di.bags.drop t).flatMap encList).length := by
        rw [← List.length_append, ← List.flatMap_append, this]
      wr_omega
    have h2 : (dFn i).length = 1 + (Di.bags.flatMap encList).length + (encPairs Di.treeEdges).length := by
      dsimp only [dFn, Di]; unfold TreeDecomp.encode encLists; simp; wr_omega
    dsimp only [inPos]; wr_omega
  sep_step -- pos := mem[dOff + i]
  rw [hOi] at hpos; subst hpos
  sep_step -- k := mem[dEnc + pos]
  rw [hKget] at hk; subst hk
  sep_step -- pos := pos + 1
  sep_apply (show Assn.free cur (outB.length + rem) =
      Assn.list cur (prefOut 0) * Assn.free (cur + (prefOut 0).length) ((suffOut 0).length + rem) by
    simp [prefOut, suffOut, outB])
  have hsuff0 : (suffOut 0).length = outB.length := by simp [suffOut, outB]
  -- initial input position matches `inPos 0`
  have hin0 : pos = inPos 0 := by simp [inPos, hpos]
  sep_for (fun t (bLen_t : ℕ) =>
    ⟨[xPtr, X.length, dOff, dEnc, i, ePosP, cur + (prefOut t).length, inPos t, Di.k, t, bLen_t],
      t ≤ Di.k, 45 * (suffOut t).length + 65 * (Di.k - t) + 15,
      [Assn.list xPtr X,
       Assn.list dOff (offsets Ds.length dFn),
       Assn.list dEnc (targets Ds.length dFn),
       Assn.list ePosP ePos,
       Assn.list cur (prefOut t),
       Assn.free (cur + (prefOut t).length) ((suffOut t).length + rem)]⟩)
    with bLen_t
  · wr_set bag := Di.bags[t]'hhi
    have hdi_drop : Di.bags.drop t = bag :: Di.bags.drop (t + 1) := List.drop_eq_getElem_cons hhi
    have hdi_take : Di.bags.take (t + 1) = Di.bags.take t ++ [bag] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    have hpref_step : prefOut (t + 1) = prefOut t ++ encList (X ++ bag) := by
      dsimp only [prefOut]; rw [hdi_take, List.map_append, List.flatMap_append]; simp
    have hsuff_step : suffOut t = encList (X ++ bag) ++ suffOut (t + 1) := by
      dsimp only [suffOut]; rw [hdi_drop, List.map_cons, List.flatMap_cons]
    have hsp : (suffOut t).length + rem = 1 + (X.length + (bag.length + ((suffOut (t + 1)).length + rem))) := by
      rw [hsuff_step, List.length_append]; simp [encList]; wr_omega
    have hin_step : inPos (t + 1) = inPos t + 1 + bag.length := by
      dsimp only [inPos]; rw [hdi_take, List.flatMap_append, List.flatMap_singleton, List.length_append]
      simp [encList]; wr_omega
    have hin_le' := hinPos_le (t + 1) (by wr_omega)
    have hps_t := hps_len t
    -- Show `targets` at `inPos t` holds `bag.length` followed by `bag`
    have hslice_all : ((targets Ds.length dFn).drop (start dFn i)).take (dFn i).length = dFn i :=
      targets_slice_eq hi
    have hdi_enc_split : dFn i =
        (Di.k :: (Di.bags.take t).flatMap encList) ++
        (bag.length :: bag) ++
        ((Di.bags.drop (t + 1)).flatMap encList ++ encPairs Di.treeEdges) := by
      have hbags : Di.bags = Di.bags.take t ++ [bag] ++ Di.bags.drop (t + 1) := by
        rw [List.append_assoc, List.singleton_append, ← hdi_drop, List.take_append_drop]
      dsimp only [dFn]
      change TreeDecomp.encode Di = _
      unfold TreeDecomp.encode encLists
      change (Di.k :: Di.bags.flatMap encList) ++ encPairs Di.treeEdges = _
      conv_lhs => rw [hbags, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
      simp [encList, List.append_assoc]
    have hget_at : ∀ r (hr : r < 1 + bag.length),
        (targets Ds.length dFn)[inPos t + r]'(by wr_omega) = (bag.length :: bag)[r]'(by simp; wr_omega) := by
      intro r hr
      have hidx_in : 1 + ((Di.bags.take t).flatMap encList).length + r < (dFn i).length := by
        rw [hdi_enc_split]; simp [List.length_append]; wr_omega
      have hprefL : (Di.k :: (Di.bags.take t).flatMap encList).length = 1 + ((Di.bags.take t).flatMap encList).length := by
        simp; wr_omega
      rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem (bag.length :: bag) 0,
        show inPos t + r = start dFn i + (1 + ((Di.bags.take t).flatMap encList).length + r) by
          dsimp only [inPos]; wr_omega,
        targets_getD hi hidx_in, hdi_enc_split,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; wr_omega),
        List.getElem?_append_right (by wr_omega), hprefL, Nat.add_sub_cancel_left]
    have hget_bLen : (targets Ds.length dFn)[inPos t]'(by wr_omega) = bag.length := by
      simpa using hget_at 0 (by wr_omega)
    have hbag_slice : ((targets Ds.length dFn).drop (inPos t + 1)).take bag.length = bag := by
      apply List.ext_getElem
      · simp; wr_omega
      · intro r hr1 hr2
        simp only [List.getElem_take, List.getElem_drop]
        have h := hget_at (r + 1) (by wr_omega)
        simp only [List.getElem_cons_succ] at h
        simpa [show inPos t + (r + 1) = inPos t + 1 + r by wr_omega] using h
    have hdEnc_split : Assn.list dEnc (targets Ds.length dFn) =
        Assn.list dEnc ((targets Ds.length dFn).take (inPos t + 1)) *
        Assn.list (dEnc + (inPos t + 1)) bag *
        Assn.list (dEnc + (inPos t + 1) + bag.length) ((targets Ds.length dFn).drop (inPos t + 1 + bag.length)) := by
      have hls := list_slice_split (targets Ds.length dFn) (pos := inPos t + 1) (len := bag.length) (by wr_omega)
      rw [hbag_slice] at hls
      conv_lhs => rw [hls]
      rw [Assn.list_append, Assn.list_append]
      have hl1 : ((targets Ds.length dFn).take (inPos t + 1)).length = inPos t + 1 := by
        simp [Nat.min_eq_left (by wr_omega : inPos t + 1 ≤ (targets Ds.length dFn).length)]
      rw [hl1, List.length_append, hl1, ← Nat.add_assoc]
      simp only [Nat.add_assoc]
    rw [hsp]
    sep_apply (Assn.free_add (cur + (prefOut t).length) 1 _)
    sep_step -- bLen := mem[dEnc + pos]
    rw [hget_bLen] at hbLen; subst hbLen
    sep_step -- mem[cur] := xLen + bLen
    sep_apply (Assn.free_add' (cur + (prefOut t).length + 1) X.length _)
    sep_step -- cur := copyP(xPtr, xLen, cur + 1)
    sep_apply hdEnc_split
    sep_apply (Assn.free_add' (cur + (prefOut t).length + 1 + X.length) bag.length _)
    sep_step -- cur := copyP(dEnc + pos + 1, bLen, cur)
    sep_apply hdEnc_split.symm
    sep_step -- pos := pos + 1 + bLen
    subst hcur_1 hcur_2 hpos_1
    have hlist :
        Assn.list cur (prefOut t) *
        Assn.list (cur + (prefOut t).length) ((List.replicate 1 0).set 0 (X.length + bag.length)) *
        Assn.list (cur + (prefOut t).length + 1) X *
        Assn.list (cur + (prefOut t).length + 1 + X.length) bag =
        Assn.list cur (prefOut (t + 1)) := by
      rw [hpref_step]
      have h1 : (List.replicate 1 0).set 0 (X.length + bag.length) = [X.length + bag.length] := rfl
      rw [h1,
        show cur + (prefOut t).length + 1 + X.length = cur + (prefOut t ++ [X.length + bag.length] ++ X).length by simp; wr_omega,
        show cur + (prefOut t).length + 1 = cur + (prefOut t ++ [X.length + bag.length]).length by simp; wr_omega,
        ← Assn.list_append, ← Assn.list_append, ← Assn.list_append]
      congr 1; simp [encList, List.append_assoc]
    have hcur_eq : cur + (prefOut t).length + 1 + X.length + bag.length = cur + (prefOut (t + 1)).length := by
      rw [hpref_step, List.length_append]; simp [encList]; wr_omega
    rw [← hin_step, hcur_eq]
    sep_apply hlist
    sep_run
  · have hpf : prefOut Di.k = outB := by
      dsimp only [prefOut, outB]
      change ((Di.bags.take Di.bags.length).map _).flatMap encList = _
      rw [List.take_length]
    have hsf : (suffOut Di.k).length = 0 := by
      dsimp only [suffOut]
      change (((Di.bags.drop Di.bags.length).map _).flatMap encList).length = 0
      rw [List.drop_length]; rfl
    have hin_fin : inPos Di.k = start dFn i + tdEdgeOffset Di := by
      dsimp only [inPos]
      change start dFn i + 1 + ((Di.bags.take Di.bags.length).flatMap encList).length = _
      rw [List.take_length, tdEdgeOffset_eq]; wr_omega
    rw [hpf, hsf, Nat.zero_add, hin_fin]
    sep_step -- mem[ePos + i] := pos
    sep_apply (adj_eq dOff dEnc Ds.length dFn)
    sep_run

theorem folioApexEmitAllBags_meets {w : ℕ} {prog : Program} {f fCopy fSumK fCompBags : ℕ}
    (hp : prog.procs[f]? = some (folioApexEmitAllBags fCopy fSumK fCompBags))
    (hCopy : Meets w prog fCopy (folioApexCopyWordsSpec w))
    (hSumK : Meets w prog fSumK (folioApexSumCompKSpec w))
    (hCompBags : Meets w prog fCompBags (folioApexEmitCompBagsSpec w)) :
    Meets w prog f (folioApexEmitAllBagsSpec w) := by
  sep_enter ⟨X, Ds, rem⟩ with h10 hKlt hx hdOff hdEnc hePosP hcur
  wr_set dFn : ℕ → List ℕ := fun j => (Ds.getD j ⟨[], []⟩).encode
  wr_set bagsEnc := encLists (glueTreeDecomps X Ds).bags
  let prefB (m : ℕ) : List ℕ :=
    (1 + sumCompKVal Ds) :: encList X ++
      ((Ds.take m).flatMap fun D => (D.bags.map fun b => X ++ b).flatMap encList)
  let suffB (m : ℕ) : List ℕ :=
    (Ds.drop m).flatMap fun D => (D.bags.map fun b => X ++ b).flatMap encList
  let prefKRem (m : ℕ) : ℕ := ((Ds.drop m).map TreeDecomp.k).sum
  let ePosAt (m : ℕ) : List ℕ :=
    (List.range m).map (fun j => start dFn j + tdEdgeOffset (Ds.getD j ⟨[], []⟩)) ++
    List.replicate (Ds.length - m) 0
  have hePosAt_len : ∀ m ≤ Ds.length, (ePosAt m).length = Ds.length := fun m hm => by
    simp [ePosAt]; wr_omega
  have hps : ∀ m, prefB m ++ suffB m = bagsEnc := fun m => by
    dsimp only [prefB, suffB, bagsEnc, glueTreeDecomps, encLists]
    have hK : (X :: Ds.flatMap fun D => D.bags.map fun b => X ++ b).length = 1 + sumCompKVal Ds := by
      have := glueTreeDecomps_k X Ds
      unfold glueTreeDecomps TreeDecomp.k compBagOffset at this
      rw [List.take_length] at this
      exact this
    rw [hK, List.flatMap_cons, List.append_assoc, ← List.flatMap_append]
    have hfm : ∀ L : List TreeDecomp,
        (L.flatMap fun D => D.bags.map fun b => X ++ b).flatMap encList =
        L.flatMap fun D => (D.bags.map fun b => X ++ b).flatMap encList := fun L => by
      induction L with
      | nil => rfl
      | cons D tl ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    rw [hfm Ds, List.take_append_drop, List.cons_append]
  have hps_len : ∀ m, (prefB m).length + (suffB m).length = bagsEnc.length := fun m => by
    rw [← List.length_append, hps m]
  have hsplit0 : bagsEnc.length + rem = 2 + (X.length + ((suffB 0).length + rem)) := by
    have := hps_len 0
    simp [prefB, encList] at this; wr_omega
  have hbags_ge : (suffB 0).length + X.length + 2 = bagsEnc.length := by
    have := hps_len 0; simp [prefB, encList] at this; wr_omega
  rw [hsplit0]
  sep_apply (Assn.free_add cur 2 _)
  sep_step -- totK := sumKP(dOff, dEnc, r)
  subst htotK
  sep_step -- mem[cur] := totK
  sep_step -- mem[cur + 1] := xLen
  sep_apply (Assn.free_add' (cur + 2) X.length _)
  sep_step -- cur := copyP(xPtr, xLen, cur + 2)
  have hhdr : ((List.replicate 2 0).set 0 (1 + sumCompKVal Ds)).set 1 X.length =
      [1 + sumCompKVal Ds, X.length] := by simp [List.set]
  rw [hhdr]
  have hpref0 : Assn.list cur [1 + sumCompKVal Ds, X.length] * Assn.list (cur + 2) X =
      Assn.list cur (prefB 0) := by
    rw [show cur + 2 = cur + ([1 + sumCompKVal Ds, X.length] : List ℕ).length by rfl,
      ← Assn.list_append]
    simp [prefB, encList]
  have hpref0_len : (prefB 0).length = 2 + X.length := by simp [prefB, encList]; wr_omega
  sep_apply hpref0
  sep_apply (show Assn.free ePosP Ds.length = Assn.list ePosP (ePosAt 0) by simp [ePosAt, Assn.free])
  sep_apply (show Assn.free (cur + 2 + X.length) ((suffB 0).length + rem) =
      Assn.free (cur + (prefB 0).length) ((suffB 0).length + rem) by rw [hpref0_len, Nat.add_assoc])
  have hcur0 : cur + 2 + X.length = cur + (prefB 0).length := by wr_omega
  have hprefK0 : prefKRem 0 = sumCompKVal Ds := by simp [prefKRem, sumCompKVal]
  sep_for fun i =>
    ⟨[xPtr, X.length, dOff, dEnc, Ds.length, ePosP, cur + (prefB i).length, 1 + sumCompKVal Ds, i],
      i ≤ Ds.length,
      48 * (suffB i).length + 85 * prefKRem i + 85 * (Ds.length - i) + 15,
      [Assn.list xPtr X,
       Assn.adj dOff dEnc Ds.length dFn,
       Assn.list ePosP (ePosAt i),
       Assn.list cur (prefB i),
       Assn.free (cur + (prefB i).length) ((suffB i).length + rem)]⟩
  · wr_set Di := Ds.getD i ⟨[], []⟩
    have hDi_eq : Di = Ds[i]'hhi := List.getD_eq_getElem _ _ hhi
    wr_set outB := (Di.bags.map fun b => X ++ b).flatMap encList
    have hpref_step : prefB (i + 1) = prefB i ++ outB := by
      dsimp only [prefB, outB]
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.flatMap_append,
        List.flatMap_singleton, hDi_eq, List.append_assoc]
    have hsuff_step : suffB i = outB ++ suffB (i + 1) := by
      dsimp only [suffB, outB]
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, hDi_eq]
    have hK_step : prefKRem i = Di.k + prefKRem (i + 1) := by
      dsimp only [prefKRem]; rw [List.drop_eq_getElem_cons hhi, List.map_cons, List.sum_cons, hDi_eq]
    have houtB_len : (((Ds.getD i ⟨[], []⟩).bags.map fun b => X ++ b).flatMap encList).length = outB.length := rfl
    have hDi_k_eq : (Ds.getD i ⟨[], []⟩).k = Di.k := rfl
    have hsuff_len_step : (suffB i).length = outB.length + (suffB (i + 1)).length := by
      rw [hsuff_step, List.length_append]
    have hsp : (suffB i).length + rem = outB.length + ((suffB (i + 1)).length + rem) := by wr_omega
    have hps_i := hps_len i
    have heLen := hePosAt_len i (by wr_omega)
    rw [hsp]
    sep_step -- cur := compBagsP(...)
    subst hcur_2
    have hlist : Assn.list cur (prefB i) * Assn.list (cur + (prefB i).length) outB =
        Assn.list cur (prefB (i + 1)) := by
      rw [← Assn.list_append, hpref_step]
    have heSet : (ePosAt i).set i (start dFn i + tdEdgeOffset Di) = ePosAt (i + 1) := by
      unfold ePosAt
      have hl : ((List.range i).map fun j => start dFn j + tdEdgeOffset (Ds.getD j ⟨[], []⟩)).length = i := by simp
      rw [List.set_append, hl,
        show Ds.length - i = (Ds.length - (i + 1)) + 1 by wr_omega,
        List.replicate_succ (n := Ds.length - (i + 1)), List.range_succ, List.map_append]
      simp [Di, List.append_assoc]
    have hcur_step : cur + (prefB i).length + outB.length = cur + (prefB (i + 1)).length := by
      have hlen_p : (prefB (i + 1)).length = (prefB i).length + outB.length := by
        rw [hpref_step, List.length_append]
      wr_omega
    rw [heSet, hcur_step]
    sep_apply hlist
    sep_run
  · have hpf : prefB Ds.length = bagsEnc := by
      have := hps Ds.length
      simp [suffB] at this; exact this
    have hsf : (suffB Ds.length).length = 0 := by simp [suffB]
    have heFin : ePosAt Ds.length = compEdgePosTable Ds := by simp [ePosAt, compEdgePosTable, dFn]
    rw [hpf, hsf, Nat.zero_add, heFin]
    sep_run

theorem folioApexSumCompE_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexSumCompE) :
    Meets w prog f (folioApexSumCompESpec w) := by
  sep_enter Ds with h10 hElt hdEnc hePosP
  wr_set dFn : ℕ → List ℕ := fun j => (Ds.getD j ⟨[], []⟩).encode
  sep_step -- acc := 0
  let prefE (m : ℕ) : ℕ := m + ((Ds.take m).map fun D => D.treeEdges.length).sum
  have hpref_le : ∀ m ≤ Ds.length, prefE m ≤ Ds.length + sumCompEVal Ds := fun m hm => by
    unfold prefE sumCompEVal
    have hsum : (Ds.map fun D => D.treeEdges.length).sum =
        ((Ds.take m).map fun D => D.treeEdges.length).sum +
        ((Ds.drop m).map fun D => D.treeEdges.length).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    wr_omega
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[dEnc, ePosP, Ds.length, prefE i, i, t.1, t.2], i ≤ Ds.length, 25 * (Ds.length - i) + 10,
      [Assn.list dEnc (targets Ds.length dFn), Assn.list ePosP (compEdgePosTable Ds)]⟩)
    with ⟨pos_t, eCnt_t⟩
  · have hlt := length_targets Ds.length dFn
    have hsu := start_succ dFn i
    have hsn := start_mono dFn (show i + 1 ≤ Ds.length by wr_omega)
    have hePosLen : (compEdgePosTable Ds).length = Ds.length := by simp [compEdgePosTable]
    have hgetP : (compEdgePosTable Ds)[i]'(by wr_omega) = start dFn i + tdEdgeOffset (Ds.getD i ⟨[], []⟩) := by
      simp [compEdgePosTable, dFn]
    have htd_lt : tdEdgeOffset (Ds.getD i ⟨[], []⟩) < (dFn i).length := by
      dsimp only [dFn]; rw [tdEdgeOffset_eq, tdEncode_split]
      simp [List.length_append]; wr_omega
    have hgetE : (targets Ds.length dFn)[start dFn i + tdEdgeOffset (Ds.getD i ⟨[], []⟩)]'(by wr_omega) =
        (Ds[i]'hhi).treeEdges.length := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hhi htd_lt]
      dsimp only [dFn]
      rw [List.getD_eq_getElem _ _ hhi]
      have h1 : (Ds[i]'hhi).encode =
          encLists (Ds[i]'hhi).bags ++
            ((Ds[i]'hhi).treeEdges.length :: (Ds[i]'hhi).treeEdges.flatMap fun e => [e.1, e.2]) := rfl
      rw [h1]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [tdEdgeOffset] : (encLists (Ds[i]'hhi).bags).length ≤ tdEdgeOffset (Ds[i]'hhi)),
        show tdEdgeOffset (Ds[i]'hhi) - (encLists (Ds[i]'hhi).bags).length = 0 by simp [tdEdgeOffset]]
      rfl
    have hstepE : prefE (i + 1) = prefE i + 1 + (Ds[i]'hhi).treeEdges.length := by
      unfold prefE
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.map_append, List.sum_append]
      simp; wr_omega
    have hple := hpref_le (i + 1) (by wr_omega)
    sep_step -- pos := mem[ePos + i]
    rw [hgetP] at hpos; subst hpos
    sep_step -- eCnt := mem[dEnc + pos]
    rw [hgetE] at heCnt; subst heCnt
    sep_step -- acc := acc + 1 + eCnt
    subst hacc
    rw [← hstepE]
    sep_run
  · have hfin : prefE Ds.length = Ds.length + sumCompEVal Ds := by
      unfold prefE sumCompEVal; rw [List.take_length]
    rw [hfin]; sep_run

theorem folioApexEmitShiftedEdges_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexEmitShiftedEdges) :
    Meets w prog f (folioApexEmitShiftedEdgesSpec w) := by
  sep_enter ⟨dEncList, src, es, off, rem⟩ with h10 hsrc hget hdEnc hcur
  let prefE (k : ℕ) : List ℕ :=
    ((es.take k).map fun e => (e.1 + off, e.2 + off)).flatMap fun e => [e.1, e.2]
  have hpref_len : ∀ k ≤ es.length, (prefE k).length = 2 * k := fun k hk => by
    induction k with
    | zero => simp [prefE]
    | succ k ih =>
      have hstep : prefE (k + 1) = prefE k ++ [(es[k]'(by wr_omega)).1 + off, (es[k]'(by wr_omega)).2 + off] := by
        dsimp only [prefE]
        rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega : k < es.length),
          Option.toList_some, List.map_append, List.flatMap_append]
        simp
      rw [hstep, List.length_append, ih (by wr_omega)]; simp; wr_omega
  sep_apply (show Assn.free cur (2 * es.length + rem) =
      Assn.list cur (prefE 0) * Assn.free (cur + 0) (2 * (es.length - 0) + rem) by simp [prefE])
  sep_for (fun j (t : ℕ × ℕ) =>
    ⟨[dEnc, src, es.length, off, cur, j, t.1, t.2], j ≤ es.length, 45 * (es.length - j) + 10,
      [Assn.list dEnc dEncList,
       Assn.list cur (prefE j),
       Assn.free (cur + 2 * j) (2 * (es.length - j) + rem)]⟩)
    with ⟨u_t, v_t⟩
  · have hsp : 2 * (es.length - j) + rem = 2 + (2 * (es.length - (j + 1)) + rem) := by wr_omega
    obtain ⟨hgu, hgv, hu_lt, hv_lt⟩ := hget j hhi
    rw [hsp]
    sep_apply (Assn.free_add (cur + 2 * j) 2 (2 * (es.length - (j + 1)) + rem))
    sep_step -- u := mem[dEnc + src + j + j]
    sep_step -- v := mem[dEnc + src + j + j + 1]
    have hgu' : dEncList[src + j + j]'(by wr_omega) = (es[j]'hhi).1 := by
      rw [← List.getD_eq_getElem _ 0, show src + j + j = src + 2 * j by wr_omega]; exact hgu
    have hgv' : dEncList[src + j + j + 1]'(by wr_omega) = (es[j]'hhi).2 := by
      rw [← List.getD_eq_getElem _ 0, show src + j + j + 1 = src + 2 * j + 1 by wr_omega]; exact hgv
    rw [hgu'] at hu; rw [hgv'] at hv; subst hu hv
    sep_step -- mem[cur + j + j] := u + off
    sep_step -- mem[cur + j + j + 1] := v + off
    have h2w : ((List.replicate 2 0).set 0 ((es[j]'hhi).1 + off)).set 1 ((es[j]'hhi).2 + off) =
        [(es[j]'hhi).1 + off, (es[j]'hhi).2 + off] := by simp [List.set]
    rw [show cur + j + j + 1 - (cur + 2 * j) = 1 by wr_omega, h2w]
    have hlist : Assn.list cur (prefE j) *
        Assn.list (cur + 2 * j) [(es[j]'hhi).1 + off, (es[j]'hhi).2 + off] =
        Assn.list cur (prefE (j + 1)) := by
      rw [show cur + 2 * j = cur + (prefE j).length by rw [hpref_len j (by wr_omega)],
        ← Assn.list_append]
      congr 1
      simp [prefE, List.take_add_one, List.getElem?_eq_getElem hhi]
    sep_apply (show Assn.free (cur + 2 * j + 2) (2 * (es.length - (j + 1)) + rem) =
        Assn.free (cur + 2 * (j + 1)) (2 * (es.length - (j + 1)) + rem) by
          rw [show cur + 2 * j + 2 = cur + 2 * (j + 1) by wr_omega])
    sep_apply hlist
    sep_run
  · rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, show cur + 2 * es.length = cur + es.length + es.length by wr_omega]
    have hfin : prefE es.length = ((es.map fun e => (e.1 + off, e.2 + off)).flatMap fun e => [e.1, e.2]) := by
      unfold prefE; rw [List.take_length]
    rw [hfin]
    sep_run

theorem folioApexEmitAllEdges_meets {w : ℕ} {prog : Program} {f fSumE fShiftE : ℕ}
    (hp : prog.procs[f]? = some (folioApexEmitAllEdges fSumE fShiftE))
    (hSumE : Meets w prog fSumE (folioApexSumCompESpec w))
    (hShiftE : Meets w prog fShiftE (folioApexEmitShiftedEdgesSpec w)) :
    Meets w prog f (folioApexEmitAllEdgesSpec w) := by
  sep_enter ⟨X, Ds, rem⟩ with h10 hEvalid hKlt hElt hdOff hdEnc hePosP hcur
  wr_set dFn : ℕ → List ℕ := fun j => (Ds.getD j ⟨[], []⟩).encode
  wr_set edgesEnc := encPairs (glueTreeDecomps X Ds).treeEdges
  let edgeBlock (i : ℕ) : List (ℕ × ℕ) :=
    let off := compBagOffset Ds i
    (0, off) :: ((Ds.getD i ⟨[], []⟩).treeEdges.map fun e => (e.1 + off, e.2 + off))
  let prefE (m : ℕ) : List ℕ :=
    (Ds.length + sumCompEVal Ds) ::
      (((List.range m).flatMap edgeBlock).flatMap fun e => [e.1, e.2])
  let suffE (m : ℕ) : List ℕ :=
    (((List.range (Ds.length - m)).flatMap fun j => edgeBlock (m + j)).flatMap fun e => [e.1, e.2])
  let remECnt (m : ℕ) : ℕ := ((Ds.drop m).map fun D => D.treeEdges.length).sum
  have htotE_len : (glueTreeDecomps X Ds).treeEdges.length = Ds.length + sumCompEVal Ds := by
    have h1 : (glueTreeDecomps X Ds).treeEdges.length =
        ((List.range Ds.length).map fun i => 1 + (Ds.getD i ⟨[], []⟩).treeEdges.length).sum := by
      simp [glueTreeDecomps, List.length_flatMap]; wr_omega
    have h2 : ((List.range Ds.length).map fun i => 1 + (Ds.getD i ⟨[], []⟩).treeEdges.length).sum =
        Ds.length + sumCompEVal Ds := by
      unfold sumCompEVal
      have hmap : (List.range Ds.length).map (fun i => (Ds.getD i ⟨[], []⟩).treeEdges.length) =
          Ds.map (fun D => D.treeEdges.length) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ hi1]
      rw [← hmap]
      induction Ds.length with
      | zero => simp
      | succ n ih => simp [List.range_succ, List.sum_append]; wr_omega
    rw [h1, h2]
  have hps : ∀ m ≤ Ds.length, prefE m ++ suffE m = edgesEnc := fun m hm => by
    dsimp only [prefE, suffE, edgesEnc, encPairs]
    rw [htotE_len, List.cons_append]
    congr 1
    rw [← List.flatMap_append]
    congr 1
    have hrng : List.range Ds.length = List.range m ++ (List.range (Ds.length - m)).map (m + ·) := by
      have := List.range_add (n := m) (m := Ds.length - m)
      rwa [Nat.add_sub_cancel' hm] at this
    conv_rhs => unfold glueTreeDecomps; dsimp only; rw [hrng, List.flatMap_append, List.flatMap_map]
  have hps_len : ∀ m ≤ Ds.length, (prefE m).length + (suffE m).length = edgesEnc.length := fun m hm => by
    rw [← List.length_append, hps m hm]
  have hsplit0 : edgesEnc.length + rem = 1 + ((suffE 0).length + rem) := by
    have := hps_len 0 (Nat.zero_le _); simp [prefE] at this; wr_omega
  sep_apply (adj_eq dOff dEnc Ds.length dFn).symm
  rw [hsplit0]
  sep_apply (Assn.free_add cur 1 ((suffE 0).length + rem))
  sep_step -- totE := sumEP(dEnc, ePos, r)
  subst htotE
  sep_step -- mem[cur] := totE
  sep_step -- cur := cur + 1
  sep_step -- off := 1
  sep_apply (show Assn.list cur ((List.replicate 1 0).set 0 (Ds.length + sumCompEVal Ds)) =
      Assn.list cur (prefE 0) by rfl)
  sep_apply (show Assn.free (cur + 1) ((suffE 0).length + rem) =
      Assn.free (cur + (prefE 0).length) ((suffE 0).length + rem) by rfl)
  have hoff0 : 1 = compBagOffset Ds 0 := rfl
  have hremE0 : remECnt 0 = sumCompEVal Ds := by simp [remECnt, sumCompEVal]
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[dOff, dEnc, ePosP, Ds.length, cur + (prefE i).length, Ds.length + sumCompEVal Ds,
      compBagOffset Ds i, i, t.1, t.2.1, t.2.2.1, t.2.2.2],
      i ≤ Ds.length,
      65 * remECnt i + 85 * (Ds.length - i) + 15,
      [Assn.list dOff (offsets Ds.length dFn),
       Assn.list dEnc (targets Ds.length dFn),
       Assn.list ePosP (compEdgePosTable Ds),
       Assn.list cur (prefE i),
       Assn.free (cur + (prefE i).length) ((suffE i).length + rem)]⟩)
    with ⟨pos_t, eCnt_t, kPos_t, k_t⟩
  · wr_set Di := Ds.getD i ⟨[], []⟩
    have hDi_eq : Di = Ds[i]'hhi := List.getD_eq_getElem _ _ hhi
    wr_set off := compBagOffset Ds i
    have hoff_lt : off < 2 ^ w := by
      have h1 := compBagOffset_mono Ds (show i ≤ Ds.length by wr_omega)
      have h2 : compBagOffset Ds Ds.length = 1 + sumCompKVal Ds := by
        simp [compBagOffset, sumCompKVal]
      wr_omega
    have hoff_succ : compBagOffset Ds (i + 1) = off + Di.k := by
      rw [compBagOffset_succ Ds hhi, hDi_eq]
    have hoff_end : off + Di.k ≤ 1 + sumCompKVal Ds := by
      have h1 := compBagOffset_add_le Ds hhi
      have h2 : compBagOffset Ds Ds.length = 1 + sumCompKVal Ds := by
        simp [compBagOffset, sumCompKVal]
      rw [← hDi_eq] at h1; wr_omega
    have hpref_step : prefE (i + 1) =
        prefE i ++ [0, off] ++ ((Di.treeEdges.map fun e => (e.1 + off, e.2 + off)).flatMap fun e => [e.1, e.2]) := by
      dsimp only [prefE, edgeBlock, Di, off]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_cons]
      simp [List.append_assoc]
    have hsuff_step : suffE i =
        [0, off] ++ ((Di.treeEdges.map fun e => (e.1 + off, e.2 + off)).flatMap fun e => [e.1, e.2]) ++
        suffE (i + 1) := by
      dsimp only [suffE]
      rw [show Ds.length - i = (Ds.length - (i + 1)) + 1 by wr_omega, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map, Nat.add_zero, List.flatMap_append]
      have hcongr : (List.range (Ds.length - (i + 1))).flatMap (fun j => edgeBlock (i + (j + 1))) =
          (List.range (Ds.length - (i + 1))).flatMap (fun j => edgeBlock (i + 1 + j)) :=
        List.flatMap_congr fun j _ => by rw [show i + (j + 1) = i + 1 + j by wr_omega]
      rw [hcongr]
      simp [edgeBlock, off]; rfl
    have hremE_step : remECnt i = Di.treeEdges.length + remECnt (i + 1) := by
      dsimp only [remECnt]; rw [List.drop_eq_getElem_cons hhi, List.map_cons, List.sum_cons, hDi_eq]
    have hpair_len : ((Di.treeEdges.map fun e => (e.1 + off, e.2 + off)).flatMap fun e => [e.1, e.2]).length =
        2 * Di.treeEdges.length := by
      induction Di.treeEdges with
      | nil => simp
      | cons _ _ ih => simp [ih]; wr_omega
    have hsp : (suffE i).length + rem = 2 + (2 * Di.treeEdges.length + ((suffE (i + 1)).length + rem)) := by
      rw [hsuff_step, List.length_append, List.length_append, hpair_len]; simp; wr_omega
    have hps_i := hps_len i (by wr_omega)
    have hlo := length_offsets Ds.length dFn
    have hlt := length_targets Ds.length dFn
    have hsu := start_succ dFn i
    have hsn := start_mono dFn (show i + 1 ≤ Ds.length by wr_omega)
    have hePosLen : (compEdgePosTable Ds).length = Ds.length := by simp [compEdgePosTable]
    have hgetP : (compEdgePosTable Ds)[i]'(by wr_omega) = start dFn i + tdEdgeOffset Di := by
      simp [compEdgePosTable, dFn, Di]
    have htd_lt : tdEdgeOffset Di < (dFn i).length := by
      dsimp only [dFn, Di]; rw [tdEdgeOffset_eq, tdEncode_split]; simp [List.length_append]; wr_omega
    have hgetE : (targets Ds.length dFn)[start dFn i + tdEdgeOffset Di]'(by wr_omega) = Di.treeEdges.length := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hhi htd_lt]
      have h1 : dFn i = encLists Di.bags ++ (Di.treeEdges.length :: Di.treeEdges.flatMap fun e => [e.1, e.2]) := rfl
      rw [h1]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [tdEdgeOffset] : (encLists Di.bags).length ≤ tdEdgeOffset Di),
        show tdEdgeOffset Di - (encLists Di.bags).length = 0 by simp [tdEdgeOffset]]
      rfl
    have hOi : (offsets Ds.length dFn)[i]'(by wr_omega) = start dFn i := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hdLen : 0 < (dFn i).length := by dsimp only [dFn]; rw [tdEncode_split]; simp
    have hKget : (targets Ds.length dFn)[start dFn i]'(by wr_omega) = Di.k := by
      rw [← List.getD_eq_getElem _ 0, show start dFn i = start dFn i + 0 by wr_omega, targets_getD hhi hdLen]
      dsimp only [dFn, Di]; rw [tdEncode_split]; rfl
    have hlen_d : (dFn i).length = tdEdgeOffset Di + 1 + 2 * Di.treeEdges.length := by
      have h1 : dFn i = encLists Di.bags ++ (Di.treeEdges.length :: Di.treeEdges.flatMap fun e => [e.1, e.2]) := rfl
      rw [h1, List.length_append, List.length_cons]
      have hfm : (Di.treeEdges.flatMap fun e => [e.1, e.2]).length = 2 * Di.treeEdges.length := by
        induction Di.treeEdges with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
      rw [hfm]; simp [tdEdgeOffset]; wr_omega
    have hsrc_le : start dFn i + tdEdgeOffset Di + 1 + 2 * Di.treeEdges.length ≤ (targets Ds.length dFn).length := by
      wr_omega
    have hget_edge : ∀ j (hj : j < Di.treeEdges.length),
        (targets Ds.length dFn).getD (start dFn i + tdEdgeOffset Di + 1 + 2 * j) 0 = (Di.treeEdges[j]'hj).1 ∧
        (targets Ds.length dFn).getD (start dFn i + tdEdgeOffset Di + 1 + 2 * j + 1) 0 = (Di.treeEdges[j]'hj).2 ∧
        (Di.treeEdges[j]'hj).1 + off < 2 ^ w ∧ (Di.treeEdges[j]'hj).2 + off < 2 ^ w := by
      intro j hj
      have hv := hEvalid i hhi (Di.treeEdges[j]'hj) (by rw [← hDi_eq]; exact List.getElem_mem hj)
      rw [← hDi_eq] at hv
      have hfm_get : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
          (es.flatMap fun x => [x.1, x.2]).getD (2 * k) 0 = (es[k]'hk).1 ∧
          (es.flatMap fun x => [x.1, x.2]).getD (2 * k + 1) 0 = (es[k]'hk).2 := by
        intro es; induction es with
        | nil => intro _ hk; simp at hk
        | cons _ _ ih =>
          intro k hk; cases k with
          | zero => simp
          | succ k =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            have := ih k (by simp at hk; wr_omega)
            simpa [show 2 * (k + 1) = 2 * k + 2 by wr_omega, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by wr_omega] using this
      obtain ⟨hf1, hf2⟩ := hfm_get Di.treeEdges j hj
      have h1 : dFn i = encLists Di.bags ++ (Di.treeEdges.length :: Di.treeEdges.flatMap fun e => [e.1, e.2]) := rfl
      refine ⟨?_, ?_, by wr_omega, by wr_omega⟩
      · rw [show start dFn i + tdEdgeOffset Di + 1 + 2 * j = start dFn i + (tdEdgeOffset Di + 1 + 2 * j) by wr_omega,
          targets_getD hhi (by wr_omega), h1, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp [tdEdgeOffset]; wr_omega),
          show tdEdgeOffset Di + 1 + 2 * j - (encLists Di.bags).length = 2 * j + 1 by simp [tdEdgeOffset]; wr_omega,
          List.getElem?_cons_succ]
        simpa [List.getD_eq_getElem?_getD] using hf1
      · rw [show start dFn i + tdEdgeOffset Di + 1 + 2 * j + 1 = start dFn i + (tdEdgeOffset Di + 1 + 2 * j + 1) by wr_omega,
          targets_getD hhi (by wr_omega), h1, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp [tdEdgeOffset]; wr_omega),
          show tdEdgeOffset Di + 1 + 2 * j + 1 - (encLists Di.bags).length = (2 * j + 1) + 1 by simp [tdEdgeOffset]; wr_omega,
          List.getElem?_cons_succ]
        simpa [List.getD_eq_getElem?_getD] using hf2
    rw [hsp]
    sep_apply (Assn.free_add (cur + (prefE i).length) 2 _)
    sep_step -- mem[cur] := 0
    sep_step -- mem[cur + 1] := off
    sep_step -- cur := cur + 2
    sep_step -- pos := mem[ePos + i]
    rw [hgetP] at hpos; subst hpos
    sep_step -- eCnt := mem[dEnc + pos]
    rw [hgetE] at heCnt; subst heCnt
    sep_step -- cur := shiftEP(dEnc, pos + 1, eCnt, off, cur)
    sep_step -- kPos := mem[dOff + i]
    rw [hOi] at hkPos; subst hkPos
    sep_step -- k := mem[dEnc + kPos]
    rw [hKget] at hk; subst hk
    sep_step -- off := off + k
    subst hcur_1 hcur_2 hoff_1
    have h2w : ((List.replicate 2 0).set 0 0).set 1 off = [0, off] := by simp [List.set]
    rw [h2w]
    have hlist :
        Assn.list cur (prefE i) *
        Assn.list (cur + (prefE i).length) [0, off] *
        Assn.list (cur + (prefE i).length + 2) ((Di.treeEdges.map fun e => (e.1 + off, e.2 + off)).flatMap fun e => [e.1, e.2]) =
        Assn.list cur (prefE (i + 1)) := by
      rw [hpref_step, ← Assn.list_append]
      rw [show cur + (prefE i).length + 2 = cur + (prefE i ++ [0, off]).length by simp; wr_omega,
        ← Assn.list_append]
    have hcur_step : cur + (prefE i).length + 2 + 2 * Di.treeEdges.length = cur + (prefE (i + 1)).length := by
      rw [hpref_step, List.length_append, List.length_append, hpair_len]; simp; wr_omega
    rw [← hoff_succ, hcur_step]
    sep_apply hlist
    sep_run
  · have hpf : prefE Ds.length = edgesEnc := by
      have := hps Ds.length le_rfl; simp [suffE] at this; exact this
    have hsf : (suffE Ds.length).length = 0 := by simp [suffE]
    rw [hpf, hsf, Nat.zero_add]
    sep_apply (adj_eq dOff dEnc Ds.length dFn)
    sep_run

theorem folioApexGlueAnswer_meets {w : ℕ} {prog : Program} {f fEmitU fAllBags fAllEdges : ℕ}
    (hp : prog.procs[f]? = some (folioApexGlueAnswer fEmitU fAllBags fAllEdges))
    (hEmitU : Meets w prog fEmitU (folioApexEmitGlueUSpec w))
    (hAllBags : Meets w prog fAllBags (folioApexEmitAllBagsSpec w))
    (hAllEdges : Meets w prog fAllEdges (folioApexEmitAllEdgesSpec w)) :
    Meets w prog f (folioApexGlueAnswerSpec w) := by
  sep_enter ⟨X, Us, Ds, rem⟩ with h10 hlenD hEvalid hKlt hElt hx huOff huData hdOff hdEnc hePosP hout
  wr_set uEnc := 0 :: encList (glueU X Us)
  wr_set bagsEnc := encLists (glueTreeDecomps X Ds).bags
  wr_set edgesEnc := encPairs (glueTreeDecomps X Ds).treeEdges
  wr_set ans := 0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode
  have hans_eq : ans = uEnc ++ bagsEnc ++ edgesEnc := by
    simp [ans, uEnc, bagsEnc, edgesEnc, TreeDecomp.encode, List.append_assoc]
  have houtLen : folioApexGlueOutLen X Us Ds = uEnc.length + bagsEnc.length + edgesEnc.length := by
    unfold folioApexGlueOutLen; change ans.length = _; rw [hans_eq, List.length_append, List.length_append]
  have hsplit : folioApexGlueOutLen X Us Ds + rem =
      ((encList (glueU X Us)).length + 1) + (bagsEnc.length + (edgesEnc.length + rem)) := by
    have huL : uEnc.length = (encList (glueU X Us)).length + 1 := rfl
    wr_omega
  have hbagsLen : (encLists (glueTreeDecomps X Ds).bags).length = bagsEnc.length := rfl
  have hedgesLen : (encPairs (glueTreeDecomps X Ds).treeEdges).length = edgesEnc.length := rfl
  rw [hsplit]
  sep_step -- cur := emitUP(...)
  subst hcur
  sep_step -- cur := allBagsP(...)
  subst hcur
  sep_step -- cur := allEdgesP(...)
  subst hcur
  have heBlk : Assn.list ePosP (compEdgePosTable Ds) ≤ Assn.block ePosP Ds.length :=
    Assn.list_le_block (by simp [compEdgePosTable])
  have hcomb :
      Assn.list out uEnc *
      Assn.list (out + uEnc.length) bagsEnc *
      Assn.list (out + uEnc.length + bagsEnc.length) edgesEnc =
      Assn.list out ans := by
    rw [hans_eq, ← Assn.list_append]
    rw [show out + uEnc.length + bagsEnc.length = out + (uEnc ++ bagsEnc).length by simp; wr_omega,
      ← Assn.list_append]
  have hans_len : out + uEnc.length + bagsEnc.length + edgesEnc.length = out + ans.length := by
    rw [hans_eq, List.length_append, List.length_append]; wr_omega
  have huL_eq : (encList (glueU X Us)).length + 1 = uEnc.length := rfl
  have htotB : totalBagWords X Ds = bagsEnc.length := rfl
  dsimp only [folioApexGlueCost]
  rw [htotB, huL_eq]
  sep_apply heBlk
  sep_apply hcomb
  sep_run

/-- Deterministic linkable module exporting the apex-or-folio completion gluing
(`folioApexGlueAnswer`). -/
public def folioApexGlueMod : Module String :=
  ⟨[("folioApexCopyWords", fun _ => folioApexCopyWords),
    ("folioApexEmitGlueU", fun idx => folioApexEmitGlueU (idx "folioApexCopyWords")),
    ("folioApexSumCompK", fun _ => folioApexSumCompK),
    ("folioApexEmitCompBags", fun idx => folioApexEmitCompBags (idx "folioApexCopyWords")),
    ("folioApexEmitAllBags", fun idx =>
      folioApexEmitAllBags (idx "folioApexCopyWords") (idx "folioApexSumCompK") (idx "folioApexEmitCompBags")),
    ("folioApexSumCompE", fun _ => folioApexSumCompE),
    ("folioApexEmitShiftedEdges", fun _ => folioApexEmitShiftedEdges),
    ("folioApexEmitAllEdges", fun idx =>
      folioApexEmitAllEdges (idx "folioApexSumCompE") (idx "folioApexEmitShiftedEdges")),
    ("folioApexGlueAnswer", fun idx =>
      folioApexGlueAnswer (idx "folioApexEmitGlueU") (idx "folioApexEmitAllBags") (idx "folioApexEmitAllEdges"))]⟩

public theorem folioApexGlueMod_noRand : folioApexGlueMod.NoRand := by
  unfold folioApexGlueMod; wram_no_rand

public theorem folioApexGlueMod_names_nodup : folioApexGlueMod.names.Nodup := by
  fast_names_nodup

/-- Every program linking `folioApexGlueMod` meets `folioApexGlueAnswerSpec` at
`"folioApexGlueAnswer"`. -/
public theorem folioApexGlueMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (h : folioApexGlueMod.Placed prog idx) :
    Meets w prog (idx "folioApexGlueAnswer") (folioApexGlueAnswerSpec w) := by
  have hCopy := folioApexCopyWords_meets (w := w) (h "folioApexCopyWords" (fun _ => folioApexCopyWords) (by first | mem_step | simp [folioApexGlueMod]))
  have hEmitU := folioApexEmitGlueU_meets (w := w) (h "folioApexEmitGlueU" (fun i => folioApexEmitGlueU (i "folioApexCopyWords")) (by first | mem_step | simp [folioApexGlueMod])) hCopy
  have hSumK := folioApexSumCompK_meets (w := w) (h "folioApexSumCompK" (fun _ => folioApexSumCompK) (by first | mem_step | simp [folioApexGlueMod]))
  have hCompBags := folioApexEmitCompBags_meets (w := w) (h "folioApexEmitCompBags" (fun i => folioApexEmitCompBags (i "folioApexCopyWords")) (by first | mem_step | simp [folioApexGlueMod])) hCopy
  have hAllBags := folioApexEmitAllBags_meets (w := w) (h "folioApexEmitAllBags" (fun i =>
    folioApexEmitAllBags (i "folioApexCopyWords") (i "folioApexSumCompK") (i "folioApexEmitCompBags")) (by first | mem_step | simp [folioApexGlueMod])) hCopy hSumK hCompBags
  have hSumE := folioApexSumCompE_meets (w := w) (h "folioApexSumCompE" (fun _ => folioApexSumCompE) (by first | mem_step | simp [folioApexGlueMod]))
  have hShiftE := folioApexEmitShiftedEdges_meets (w := w) (h "folioApexEmitShiftedEdges" (fun _ => folioApexEmitShiftedEdges) (by first | mem_step | simp [folioApexGlueMod]))
  have hAllEdges := folioApexEmitAllEdges_meets (w := w) (h "folioApexEmitAllEdges" (fun i =>
    folioApexEmitAllEdges (i "folioApexSumCompE") (i "folioApexEmitShiftedEdges")) (by first | mem_step | simp [folioApexGlueMod])) hSumE hShiftE
  exact folioApexGlueAnswer_meets (w := w) (h "folioApexGlueAnswer" (fun i =>
    folioApexGlueAnswer (i "folioApexEmitGlueU") (i "folioApexEmitAllBags") (i "folioApexEmitAllEdges")) (by first | mem_step | simp [folioApexGlueMod]))
    hEmitU hAllBags hAllEdges

end FolioApexGlue

end

end MinorDecomp
