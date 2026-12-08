/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.DiskPlaneGraph
public import MinorDecomp.Folio.RowToTopo
public import MinorDecomp.Flpsz.Patch
public import MinorDecomp.Flpsz.Workspace
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Disk `C`-Flat Decomposition, Workspace, and FLPSZ Bridge (the apex-or-folio step of Lemma 14.1)

This file formalizes part of the proof of **the apex-or-folio step of Lemma 14.1** in
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

* Given a flat compass wall `W` of height `3 * (8 * (q + 2)) + 16` (`q = folioApexQ p |X| d`)
  inside `F[U_cur] \ (X ∪ A_wall)` whose edges leaving `W.compassVerts` touch only
  `W.perimeterVerts`:
  1. Apply `exists_publicGrid_and_Bfree_block` and `build_disk_planeGraph` (with `freshBase = F.n`)
     to obtain `PG : PublicGridData W` and `DG : DiskPlaneGraphData PG F.n`.
  2. Define `G_plus` as `rootedGraphOfInduced F hF U_cur X` plus the isolated fresh rim vertices
     `DG.Fresh` (zero added edges!), apex set `A = X ∪ A_wall`, separation `(A', B')` of
     `G_plus \ A` along `PG.B ∪ DG.Fresh = V(C_outer)`, and `Bstar = B' + E(C_outer) + aux(B × B)`.
  3. Build a normalized `C`-flat decomposition `D_cflat` of `Bstar` on `(DG.Γ, DG.C_outer)` whose
     flaps are the connected components of retained omitted components of `W.compassGraph - PG.Z`
     (those with nonempty terminal set `⊆ PG.D`), and package `I : FlpszInstance`.
  4. Build `W_ws : Workspace DG.Γ (2 * q)` from the `B`-free `(2q + 4) × (2q + 4)` block of
     `PG.Part` by merging `(PG.D \ M_union) ∪ DG.Fresh` into ambient corner cell `(0, 0)`.
  5. Invoke `I.lemma_13_4_folioApex_GM22 W_ws` to obtain a vertex
     `z ∈ W_ws.verts ⊆ PG.D ⊆ W.compassVerts` avoided by rerouted witnesses for every `H` in the
     `δ_star`-folio of `F[U_cur]` (which also avoid `DG.Fresh` because
     `I.extRegion W_ws.verts ∪ I.diskExtVerts W_ws (q - 1) ⊆ PG.D ∪ Retained` is disjoint from
     `DG.Fresh`), and conclude `folioOn F (U_cur.erase z) X d = folioOn F U_cur X d` via
     `folioOn_eq_of_rooted_delete`.

## Main results
* `buildWorkspaceFromPublicGrid`: the workspace of step 4.
* `buildFlpszInstance`: the normalized `C`-flat decomposition and `FlpszInstance` of step 3.
* `folioOn_erase_of_redundantStamp`: for any redundancy stamp of `(I, W_ws)` and any vertex `z` in
  an upper cell of the matching frame, `folioOn F (U_cur.erase z) X d = folioOn F U_cur X d`.
-/

namespace MinorDecomp

/-! ## Section 1: Workspace construction from the `B`-free block of `PG.Part` -/

/-- Build a `Workspace DG.Γ (2 * q)` from the `B`-free `(2q + 4) × (2q + 4)` block of `PG.Part`,
merging the remaining vertices `(PG.D \ M_union) ∪ DG.Fresh` into ambient corner cell `(0, 0)`.
Every inner workspace cell `(i, j) : Fin (2 * q) × Fin (2 * q)` coincides verbatim with
`PG.Part (q + 2 + PG.bi * (2q + 4) + (i + 2)) (q + 2 + PG.bj * (2q + 4) + (j + 2))`. -/
public theorem buildWorkspaceFromPublicGrid {G_clean : Graph} {q : ℕ} (hq : 1 ≤ q)
    {W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)}
    (PG : PublicGridData W) {freshBase : ℕ} (DG : DiskPlaneGraphData PG freshBase)
    (hfresh : ∀ v ∈ PG.D, v < freshBase) :
    ∃ W_ws : Workspace DG.Γ (2 * q),
      W_ws.verts ⊆ PG.D ∧
      ∀ (i j : Fin (2 * q)),
        W_ws.cell i j =
          PG.Part ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2), by
            have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bi.2; wr_omega : PG.bi.1 ≤ 2)
            have := i.2; wr_omega⟩
                  ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2), by
            have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bj.2; wr_omega : PG.bj.1 ≤ 2)
            have := j.2; wr_omega⟩ := by
  classical
  let N := 8 * (q + 2)
  let m := 2 * q + 4
  let r₀ := q + 2 + PG.bi.1 * m
  let c₀ := q + 2 + PG.bj.1 * m
  have hr₀_ge : q + 2 ≤ r₀ := by dsimp only [r₀]; wr_omega
  have hc₀_ge : q + 2 ≤ c₀ := by dsimp only [c₀]; wr_omega
  have hbi_mul : PG.bi.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := PG.bi.2; wr_omega)
  have hbj_mul : PG.bj.1 * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := PG.bj.2; wr_omega)
  have hr₀_hi : r₀ + m ≤ 7 * (q + 2) := by
    have hm : m = 2 * q + 4 := rfl
    have hr : r₀ = q + 2 + PG.bi.1 * m := rfl
    wr_omega
  have hc₀_hi : c₀ + m ≤ 7 * (q + 2) := by
    have hm : m = 2 * q + 4 := rfl
    have hc : c₀ = q + 2 + PG.bj.1 * m := rfl
    wr_omega
  let M (i j : Fin m) : Finset ℕ :=
    PG.Part ⟨r₀ + i.1, by have := i.2; wr_omega⟩
            ⟨c₀ + j.1, by have := j.2; wr_omega⟩
  let M_union : Finset ℕ := Finset.univ.biUnion fun p : Fin m × Fin m => M p.1 p.2
  have hM_sub_D : ∀ i j : Fin m, M i j ⊆ PG.D := fun i j => PG.hP_sub _ _
  have hMu_sub_D : M_union ⊆ PG.D := by
    intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨⟨i, j⟩, _, h⟩; exact hM_sub_D i j h
  have hM_disj_B : ∀ i j : Fin m, Disjoint (M i j) PG.B := fun i j => PG.hBlock_Bfree i j
  have hB_sub_out : PG.B ⊆ PG.D \ M_union := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨PG.hB_sub hb, fun hbm => ?_⟩
    rcases Finset.mem_biUnion.mp hbm with ⟨⟨i, j⟩, _, hbij⟩
    exact Finset.disjoint_left.mp (hM_disj_B i j) hbij hb
  have hDisj_D_Fr : Disjoint PG.D DG.Fresh := by
    rw [Finset.disjoint_left]; intro x hxD hxF
    have h1 := hfresh x hxD; have h2 := DG.hFresh_ge x hxF; wr_omega
  let S := setTorso W.compassSociety.graph PG.Z
  -- Lift any walk in `S` staying inside `PG.D` to a walk in `DG.Γ.adj` with the same support!
  have hlift_S : ∀ {u v : ℕ} (w : S.Walk u v), (∀ x ∈ w.support, x ∈ PG.D) →
      ∃ w' : DG.Γ.adj.Walk u v, ∀ x ∈ w'.support, x ∈ w.support := by
    intro u v w hw
    induction w with
    | nil => exact ⟨.nil, fun x hx => hx⟩
    | @cons a b c hab rest ih =>
      have haD : a ∈ PG.D := hw a (SimpleGraph.Walk.start_mem_support _)
      have hbD : b ∈ PG.D := hw b (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      have habΓ : DG.Γ.adj.Adj a b := (DG.hΓ_adj_D a haD b hbD).mpr hab
      obtain ⟨w', hw'⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      refine ⟨SimpleGraph.Walk.cons habΓ w', fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
      exact hx.imp id (hw' x)
  -- Define ambient cells `cell i j` (`i, j : Fin m`, where `m = 2 * q + 4`).
  let cell (i j : Fin m) : Finset ℕ :=
    if i.1 = 0 ∧ j.1 = 0 then M i j ∪ (PG.D \ M_union) ∪ DG.Fresh else M i j
  have hcell_sub : ∀ i j : Fin m, cell i j ⊆ DG.Γ.verts := by
    intro i j v hv
    rw [DG.hΓ_verts]
    dsimp only [cell] at hv
    split_ifs at hv
    · rcases Finset.mem_union.mp hv with hv1 | hvF
      · rcases Finset.mem_union.mp hv1 with hvM | hvO
        · exact Finset.mem_union_left _ (hM_sub_D i j hvM)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hvO).1
      · exact Finset.mem_union_right _ hvF
    · exact Finset.mem_union_left _ (hM_sub_D i j hv)
  have hcell_ne : ∀ i j : Fin m, (cell i j).Nonempty := by
    intro i j
    obtain ⟨v, hv⟩ := PG.hP_ne ⟨r₀ + i.1, by have := i.2; dsimp only [r₀, m] at hr₀_hi ⊢; wr_omega⟩
      ⟨c₀ + j.1, by have := j.2; dsimp only [c₀, m] at hc₀_hi ⊢; wr_omega⟩
    dsimp only [cell]
    split_ifs
    · exact ⟨v, Finset.mem_union_left _ (Finset.mem_union_left _ hv)⟩
    · exact ⟨v, hv⟩
  have hM_disj : ∀ (i₁ j₁ i₂ j₂ : Fin m), (i₁, j₁) ≠ (i₂, j₂) → Disjoint (M i₁ j₁) (M i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ hne
    apply PG.hP_disj
    intro heq; apply hne
    have h1 : r₀ + i₁.1 = r₀ + i₂.1 := congrArg (fun p => p.1.1) heq
    have h2 : c₀ + j₁.1 = c₀ + j₂.1 := congrArg (fun p => p.2.1) heq
    exact Prod.ext (Fin.ext (by change i₁.1 = i₂.1; wr_omega)) (Fin.ext (by change j₁.1 = j₂.1; wr_omega))
  have hcell_disj : ∀ (i₁ j₁ i₂ j₂ : Fin m), (i₁, j₁) ≠ (i₂, j₂) → Disjoint (cell i₁ j₁) (cell i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hne_pair : ¬ ((i₁.1 = 0 ∧ j₁.1 = 0) ∧ (i₂.1 = 0 ∧ j₂.1 = 0)) := by
      rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
      exact hne (Prod.ext (Fin.ext (a1.trans a2.symm)) (Fin.ext (b1.trans b2.symm)))
    dsimp only [cell] at hv1 hv2
    split_ifs at hv1 hv2 with h1 h2
    · exact hne_pair ⟨h1, h2⟩
    · rcases Finset.mem_union.mp hv1 with hv1' | hvF
      · rcases Finset.mem_union.mp hv1' with hvM | hvO
        · exact Finset.disjoint_left.mp (hM_disj i₁ j₁ i₂ j₂ hne) hvM hv2
        · exact (Finset.mem_sdiff.mp hvO).2 (Finset.mem_biUnion.mpr ⟨(i₂, j₂), Finset.mem_univ _, hv2⟩)
      · exact Finset.disjoint_left.mp hDisj_D_Fr (hM_sub_D i₂ j₂ hv2) hvF
    · rcases Finset.mem_union.mp hv2 with hv2' | hvF
      · rcases Finset.mem_union.mp hv2' with hvM | hvO
        · exact Finset.disjoint_left.mp (hM_disj i₁ j₁ i₂ j₂ hne) hv1 hvM
        · exact (Finset.mem_sdiff.mp hvO).2 (Finset.mem_biUnion.mpr ⟨(i₁, j₁), Finset.mem_univ _, hv1⟩)
      · exact Finset.disjoint_left.mp hDisj_D_Fr (hM_sub_D i₁ j₁ hv1) hvF
    · exact Finset.disjoint_left.mp (hM_disj i₁ j₁ i₂ j₂ hne) hv1 hv2
  -- Connectivity of `cell (0, 0) = M 0 0 ∪ (PG.D \ M_union) ∪ DG.Fresh`!
  -- Every grid cell `(r, c) : Fin N × Fin N` OUTSIDE `[r₀, r₀ + m - 1] × [c₀, c₀ + m - 1]` PLUS `(r₀, c₀)`
  -- is grid-connected to `(0, 0)` (walk up to row `0` if `c ∉ [c₀, c₀ + m - 1]` or `r < r₀`, or walk to col `0`
  -- and then up to `(0, 0)`, and `(r₀, c₀)` steps up to `(r₀ - 1, c₀)` which is `< r₀`!).
  let inOuter (p : Fin N × Fin N) : Prop :=
    (p.1.1 = r₀ ∧ p.2.1 = c₀) ∨ p.1.1 < r₀ ∨ r₀ + m ≤ p.1.1 ∨ p.2.1 < c₀ ∨ c₀ + m ≤ p.2.1
  have hcell00_eq : ∀ v, v ∈ M ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ ∪ (PG.D \ M_union) ↔
      ∃ p : Fin N × Fin N, inOuter p ∧ v ∈ PG.Part p.1 p.2 := by
    intro v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hv0 | hvO
      · exact ⟨(⟨r₀, by dsimp only [N]; wr_omega⟩,
          ⟨c₀, by dsimp only [N]; wr_omega⟩), Or.inl ⟨rfl, rfl⟩, by simpa [M] using hv0⟩
      · obtain ⟨hvD, hvnotM⟩ := Finset.mem_sdiff.mp hvO
        obtain ⟨r, c, hvrc⟩ := PG.hP_cov v hvD
        refine ⟨(r, c), ?_, hvrc⟩
        by_contra hnot
        have hr_lo : r₀ ≤ r.1 := by by_contra h; exact hnot (Or.inr (Or.inl (Nat.lt_of_not_ge h)))
        have hr_hi' : r.1 < r₀ + m := by by_contra h; exact hnot (Or.inr (Or.inr (Or.inl (Nat.le_of_not_lt h))))
        have hc_lo : c₀ ≤ c.1 := by by_contra h; exact hnot (Or.inr (Or.inr (Or.inr (Or.inl (Nat.lt_of_not_ge h)))))
        have hc_hi' : c.1 < c₀ + m := by by_contra h; exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_of_not_lt h)))))
        apply hvnotM
        refine Finset.mem_biUnion.mpr ⟨(⟨r.1 - r₀, by wr_omega⟩, ⟨c.1 - c₀, by wr_omega⟩), Finset.mem_univ _, ?_⟩
        dsimp only [M]
        have hr_eq : (⟨r₀ + (r.1 - r₀), by wr_omega⟩ : Fin (8 * (q + 2))) = r :=
          Fin.ext (by change r₀ + (r.1 - r₀) = r.1; wr_omega)
        have hc_eq : (⟨c₀ + (c.1 - c₀), by wr_omega⟩ : Fin (8 * (q + 2))) = c :=
          Fin.ext (by change c₀ + (c.1 - c₀) = c.1; wr_omega)
        rwa [hr_eq, hc_eq]
    · rintro ⟨⟨r, c⟩, hp, hvrc⟩
      dsimp only [inOuter] at hp
      rcases hp with ⟨hr, hc⟩ | hout
      · refine Finset.mem_union_left _ ?_
        dsimp only [M]
        have hr_eq : (⟨r₀ + 0, by wr_omega⟩ : Fin (8 * (q + 2))) = r :=
          Fin.ext (by change r₀ + 0 = r.1; wr_omega)
        have hc_eq : (⟨c₀ + 0, by wr_omega⟩ : Fin (8 * (q + 2))) = c :=
          Fin.ext (by change c₀ + 0 = c.1; wr_omega)
        rwa [hr_eq, hc_eq]
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_sdiff.mpr ⟨PG.hP_sub r c hvrc, fun hvm => ?_⟩
        rcases Finset.mem_biUnion.mp hvm with ⟨⟨i, j⟩, _, hvij⟩
        have heq : (r, c) = (⟨r₀ + i.1, by have := i.2; wr_omega⟩,
            ⟨c₀ + j.1, by have := j.2; wr_omega⟩) := by
          by_contra hne
          exact Finset.disjoint_left.mp (PG.hP_disj _ _ _ _ hne) hvrc hvij
        have h1 : r.1 = r₀ + i.1 := congrArg (fun p => p.1.1) heq
        have h2 : c.1 = c₀ + j.1 := congrArg (fun p => p.2.1) heq
        have := i.2; have := j.2
        wr_omega
  -- Grid-connectivity of `inOuter` to `(0, 0)`:
  have hinOuter_step : ∀ (p₁ p₂ : Fin N × Fin N), inOuter p₁ → inOuter p₂ → CellGridAdj p₁ p₂ →
      ∀ x ∈ PG.Part p₁.1 p₁.2, ∀ y ∈ PG.Part p₂.1 p₂.2,
        ∃ w : DG.Γ.adj.Walk x y, ∀ z ∈ w.support, z ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ := by
    intro p₁ p₂ hp1 hp2 hga x hx y hy
    obtain ⟨a, ha, b, hb, hab⟩ := PG.hP_adj p₁ p₂ hga
    obtain ⟨w1, hw1⟩ := PG.hP_conn p₁.1 p₁.2 x hx a ha
    obtain ⟨w2, hw2⟩ := PG.hP_conn p₂.1 p₂.2 b hb y hy
    let ws : S.Walk x y := w1.append (SimpleGraph.Walk.cons hab w2)
    have hws_sub : ∀ z ∈ ws.support, z ∈ M ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ ∪ (PG.D \ M_union) := by
      intro z hz
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact (hcell00_eq z).mpr ⟨p₁, hp1, hw1 z h1⟩
      · have h2' := List.mem_of_mem_tail h2
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2'
        rcases h2' with rfl | h2''
        · exact (hcell00_eq z).mpr ⟨p₁, hp1, ha⟩
        · exact (hcell00_eq z).mpr ⟨p₂, hp2, hw2 z h2''⟩
    obtain ⟨wΓ, hwΓ⟩ := hlift_S ws (fun z hz => by
      rcases Finset.mem_union.mp (hws_sub z hz) with h1 | h2
      · exact hM_sub_D _ _ h1
      · exact (Finset.mem_sdiff.mp h2).1)
    exact ⟨wΓ, fun z hz => by
      dsimp only [cell]; simp only [and_self, ↓reduceIte]
      exact Finset.mem_union_left _ (hws_sub z (hwΓ z hz))⟩
  have hGridReach : ∀ p : Fin N × Fin N, inOuter p →
      Relation.ReflTransGen (fun p₁ p₂ : Fin N × Fin N => inOuter p₁ ∧ inOuter p₂ ∧ CellGridAdj p₁ p₂)
        p (⟨0, by dsimp only [N]; wr_omega⟩, ⟨0, by dsimp only [N]; wr_omega⟩) := by
    let p00 : Fin N × Fin N := (⟨0, by dsimp only [N]; wr_omega⟩, ⟨0, by dsimp only [N]; wr_omega⟩)
    -- Walk left to col 0 along a fixed row `r` when every `(r, c')` (`c' ≤ c`) is in `inOuter`:
    have hwalk_col0 : ∀ (r c : Fin N), (∀ (k : ℕ) (hk : k ≤ c.1), inOuter (r, ⟨k, lt_of_le_of_lt hk c.2⟩)) →
        Relation.ReflTransGen (fun p₁ p₂ => inOuter p₁ ∧ inOuter p₂ ∧ CellGridAdj p₁ p₂)
          (r, c) (r, ⟨0, by dsimp only [N]; wr_omega⟩) := by
      intro r ⟨c, hc⟩
      induction c with
      | zero => intro _; exact .refl
      | succ c ih =>
        intro hall
        have hstep : inOuter (r, ⟨c + 1, hc⟩) ∧ inOuter (r, ⟨c, by wr_omega⟩) ∧
            CellGridAdj (r, ⟨c + 1, hc⟩) (r, ⟨c, by wr_omega⟩) :=
          ⟨hall (c + 1) le_rfl, hall c (Nat.le_succ c), by dsimp only [CellGridAdj]; wr_omega⟩
        exact Relation.ReflTransGen.head hstep (ih (by wr_omega) (fun k hk => hall k (Nat.le_succ_of_le hk)))
    -- Walk up to row 0 along a fixed col `c` when every `(r', c)` (`r' ≤ r`) is in `inOuter`:
    have hwalk_row0 : ∀ (r c : Fin N), (∀ (k : ℕ) (hk : k ≤ r.1), inOuter (⟨k, lt_of_le_of_lt hk r.2⟩, c)) →
        Relation.ReflTransGen (fun p₁ p₂ => inOuter p₁ ∧ inOuter p₂ ∧ CellGridAdj p₁ p₂)
          (r, c) (⟨0, by dsimp only [N]; wr_omega⟩, c) := by
      intro ⟨r, hr⟩ c
      induction r with
      | zero => intro _; exact .refl
      | succ r ih =>
        intro hall
        have hstep : inOuter (⟨r + 1, hr⟩, c) ∧ inOuter (⟨r, by wr_omega⟩, c) ∧
            CellGridAdj (⟨r + 1, hr⟩, c) (⟨r, by wr_omega⟩, c) :=
          ⟨hall (r + 1) le_rfl, hall r (Nat.le_succ r), by dsimp only [CellGridAdj]; wr_omega⟩
        exact Relation.ReflTransGen.head hstep (ih (by wr_omega) (fun k hk => hall k (Nat.le_succ_of_le hk)))
    have hrow0_to_00 : ∀ c : Fin N,
        Relation.ReflTransGen (fun p₁ p₂ => inOuter p₁ ∧ inOuter p₂ ∧ CellGridAdj p₁ p₂)
          (⟨0, by dsimp only [N]; wr_omega⟩, c) p00 := fun c =>
      hwalk_col0 ⟨0, by dsimp only [N]; wr_omega⟩ c (fun _ _ => Or.inr (Or.inl (by change 0 < r₀; wr_omega)))
    have hcol0_to_00 : ∀ r : Fin N,
        Relation.ReflTransGen (fun p₁ p₂ => inOuter p₁ ∧ inOuter p₂ ∧ CellGridAdj p₁ p₂)
          (r, ⟨0, by dsimp only [N]; wr_omega⟩) p00 := fun r =>
      hwalk_row0 r ⟨0, by dsimp only [N]; wr_omega⟩ (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl (by change 0 < c₀; wr_omega)))))
    intro ⟨r, c⟩ hp
    dsimp only [inOuter] at hp
    rcases hp with ⟨hr, hc⟩ | hr_lo | hr_hi | hc_lo | hc_hi
    · let pup : Fin N × Fin N := (⟨r₀ - 1, by dsimp only [N]; wr_omega⟩, c)
      have hstep : inOuter (r, c) ∧ inOuter pup ∧ CellGridAdj (r, c) pup :=
        ⟨Or.inl ⟨hr, hc⟩, Or.inr (Or.inl (by change r₀ - 1 < r₀; wr_omega)),
          by change Int.natAbs ((r.1 : ℤ) - (r₀ - 1 : ℕ)) + Int.natAbs ((c.1 : ℤ) - c.1) = 1; wr_omega⟩
      exact Relation.ReflTransGen.head hstep
        ((hwalk_row0 pup.1 c (fun k hk => Or.inr (Or.inl (by change k < r₀; change k ≤ r₀ - 1 at hk; wr_omega)))).trans
          (hrow0_to_00 c))
    · exact (hwalk_row0 r c (fun k hk => Or.inr (Or.inl (by change k < r₀; wr_omega)))).trans (hrow0_to_00 c)
    · exact (hwalk_col0 r c (fun k _ => Or.inr (Or.inr (Or.inl hr_hi)))).trans (hcol0_to_00 r)
    · exact (hwalk_row0 r c (fun k _ => Or.inr (Or.inr (Or.inr (Or.inl hc_lo))))).trans (hrow0_to_00 c)
    · exact (hwalk_row0 r c (fun k _ => Or.inr (Or.inr (Or.inr (Or.inr hc_hi))))).trans (hrow0_to_00 c)
  have hcell00_conn : ∀ u ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩, ∀ v ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩,
      ∃ w : DG.Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ := by
    obtain ⟨v₀, hv₀⟩ := PG.hP_ne ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩
    have hv₀_00 : v₀ ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ := by
      dsimp only [cell]; simp only [and_self, ↓reduceIte]
      exact Finset.mem_union_left _ ((hcell00_eq v₀).mpr
        ⟨(⟨0, by dsimp only [N]; wr_omega⟩, ⟨0, by dsimp only [N]; wr_omega⟩),
          Or.inr (Or.inl (by dsimp only; wr_omega)), hv₀⟩)
    have hreach_from_cell : ∀ (p : Fin N × Fin N), inOuter p →
        ∀ u ∈ PG.Part p.1 p.2,
          ∃ w : DG.Γ.adj.Walk u v₀, ∀ x ∈ w.support, x ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ := by
      intro p hp
      have hchain := hGridReach p hp
      suffices ∀ (p₁ p₂ : Fin N × Fin N),
          Relation.ReflTransGen (fun a b => inOuter a ∧ inOuter b ∧ CellGridAdj a b) p₁ p₂ →
          inOuter p₁ → ∀ x ∈ PG.Part p₁.1 p₁.2, ∀ y ∈ PG.Part p₂.1 p₂.2,
            ∃ w : DG.Γ.adj.Walk x y, ∀ z ∈ w.support, z ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ from
        fun u hu => this p _ hchain hp u hu v₀ hv₀
      intro p₁ p₂ hr
      induction hr with
      | refl =>
        intro hp1 x hx y hy
        obtain ⟨ws, hws⟩ := PG.hP_conn p₁.1 p₁.2 x hx y hy
        obtain ⟨wΓ, hwΓ⟩ := hlift_S ws (fun z hz => PG.hP_sub _ _ (hws z hz))
        exact ⟨wΓ, fun z hz => by
          dsimp only [cell]; simp only [and_self, ↓reduceIte]
          exact Finset.mem_union_left _ ((hcell00_eq z).mpr ⟨p₁, hp1, hws z (hwΓ z hz)⟩)⟩
      | @tail q₁ q₂ _ hstep ih =>
        intro hp1 x hx y hy
        obtain ⟨hq1, hq2, hga⟩ := hstep
        obtain ⟨mid, hmid⟩ := PG.hP_ne q₁.1 q₁.2
        obtain ⟨w1, hw1⟩ := ih hp1 x hx mid hmid
        obtain ⟨w2, hw2⟩ := hinOuter_step q₁ q₂ hq1 hq2 hga mid hmid y hy
        refine ⟨w1.append w2, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with h1 | h2
        · exact hw1 z h1
        · exact hw2 z (List.mem_of_mem_tail h2)
    have hreach_all : ∀ u ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩,
        ∃ w : DG.Γ.adj.Walk u v₀, ∀ x ∈ w.support, x ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ := by
      intro u hu
      dsimp only [cell] at hu; simp only [and_self, ↓reduceIte] at hu
      rcases Finset.mem_union.mp hu with huD | huFr
      · obtain ⟨p, hp, hup⟩ := (hcell00_eq u).mp huD
        exact hreach_from_cell p hp u hup
      · obtain ⟨b, hbB, wb, hwb⟩ := DG.hC_conn_fresh u huFr
        have hb0 : b ∈ M ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ ∪ (PG.D \ M_union) :=
          Finset.mem_union_right _ (hB_sub_out hbB)
        obtain ⟨p, hp, hbp⟩ := (hcell00_eq b).mp hb0
        obtain ⟨w2, hw2⟩ := hreach_from_cell p hp b hbp
        refine ⟨wb.append w2, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with h1 | h2
        · dsimp only [cell]; simp only [and_self, ↓reduceIte]
          rcases Finset.mem_union.mp (hwb z h1) with hzB | hzFr
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hB_sub_out hzB))
          · exact Finset.mem_union_right _ hzFr
        · exact hw2 z (List.mem_of_mem_tail h2)
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hreach_all u hu
    obtain ⟨wv, hwv⟩ := hreach_all v hv
    refine ⟨wu.append wv.reverse, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact hwu z h1
    · have h2' := List.mem_of_mem_tail h2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2'
      exact hwv z h2'
  have hcell_conn : ∀ (i j : Fin m), ∀ u ∈ cell i j, ∀ v ∈ cell i j,
      ∃ w : DG.Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ cell i j := by
    intro i j u hu v hv
    by_cases h00 : i.1 = 0 ∧ j.1 = 0
    · have hi : i = ⟨0, by wr_omega⟩ := Fin.ext h00.1
      have hj : j = ⟨0, by wr_omega⟩ := Fin.ext h00.2
      rw [hi, hj] at hu hv ⊢; exact hcell00_conn u hu v hv
    · dsimp only [cell] at hu hv ⊢
      simp only [h00, ↓reduceIte] at hu hv ⊢
      obtain ⟨ws, hws⟩ := PG.hP_conn _ _ u hu v hv
      obtain ⟨wΓ, hwΓ⟩ := hlift_S ws (fun z hz => hM_sub_D i j (hws z hz))
      exact ⟨wΓ, fun z hz => hws z (hwΓ z hz)⟩
  have hcell_adj : ∀ p₁ p₂ : Fin m × Fin m, CellGridAdj p₁ p₂ →
      ∃ u ∈ cell p₁.1 p₁.2, ∃ v ∈ cell p₂.1 p₂.2, DG.Γ.adj.Adj u v := by
    intro p₁ p₂ hga
    let q₁ : Fin N × Fin N := (⟨r₀ + p₁.1.1, by have := p₁.1.2; dsimp only [r₀, N, m] at hr₀_hi ⊢; wr_omega⟩,
      ⟨c₀ + p₁.2.1, by have := p₁.2.2; dsimp only [c₀, N, m] at hc₀_hi ⊢; wr_omega⟩)
    let q₂ : Fin N × Fin N := (⟨r₀ + p₂.1.1, by have := p₂.1.2; dsimp only [r₀, N, m] at hr₀_hi ⊢; wr_omega⟩,
      ⟨c₀ + p₂.2.1, by have := p₂.2.2; dsimp only [c₀, N, m] at hc₀_hi ⊢; wr_omega⟩)
    have hga' : CellGridAdj q₁ q₂ := by dsimp only [CellGridAdj, q₁, q₂] at hga ⊢; wr_omega
    obtain ⟨u, hu, v, hv, huv⟩ := PG.hP_adj q₁ q₂ hga'
    have hu_c : u ∈ cell p₁.1 p₁.2 := by
      dsimp only [cell]; split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
      · exact hu
    have hv_c : v ∈ cell p₂.1 p₂.2 := by
      dsimp only [cell]; split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
      · exact hv
    exact ⟨u, hu_c, v, hv_c, (DG.hΓ_adj_D u (hM_sub_D _ _ hu) v (hM_sub_D _ _ hv)).mpr huv⟩
  have houter_cell : ∃ v ∈ cell ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩, DG.Γ.OnOuterFace v := by
    obtain ⟨b, hb⟩ := PG.hB_ne
    refine ⟨b, ?_, (DG.hC_onOuter b).mpr (Finset.mem_union_left _ hb)⟩
    dsimp only [cell]; simp only [and_self, ↓reduceIte]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (hB_sub_out hb))
  have houter_outside : ∀ v ∈ DG.Γ.verts, (∀ r c : Fin m, v ∉ cell r c) →
      ∃ w_v ∈ DG.Γ.verts, DG.Γ.OnOuterFace w_v ∧
        ∃ w : DG.Γ.adj.Walk v w_v, ∀ x ∈ w.support,
          ∀ r c : Fin m, 0 < r.1 → r.1 + 1 < m → 0 < c.1 → c.1 + 1 < m → x ∉ cell r c := by
    intro v hv hnone
    exfalso
    rw [DG.hΓ_verts] at hv
    rcases Finset.mem_union.mp hv with hvD | hvFr
    · by_cases hvm : v ∈ M_union
      · rcases Finset.mem_biUnion.mp hvm with ⟨⟨i, j⟩, _, hvij⟩
        apply hnone i j
        dsimp only [cell]; split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvij)
        · exact hvij
      · apply hnone ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩
        dsimp only [cell]; simp only [and_self, ↓reduceIte]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvD, hvm⟩))
    · apply hnone ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩
      dsimp only [cell]; simp only [and_self, ↓reduceIte]
      exact Finset.mem_union_right _ hvFr
  let amb : GridPartition DG.Γ (2 * q + 4) (2 * q + 4) :=
    { a_pos := by wr_omega
      b_pos := by wr_omega
      cell := cell
      cell_sub := hcell_sub
      cell_nonempty := hcell_ne
      cell_disj := hcell_disj
      cell_conn := hcell_conn
      cell_adj := hcell_adj
      outer_cell := houter_cell
      outer_outside := houter_outside }
  let W_ws : Workspace DG.Γ (2 * q) := ⟨amb⟩
  refine ⟨W_ws, fun v hv => ?_, fun i j => ?_⟩
  · rcases (W_ws.mem_verts_iff v).mp hv with ⟨i, j, hvij⟩
    change v ∈ cell ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩ at hvij
    dsimp only [cell] at hvij
    simp only [show ¬ (i.1 + 2 = 0 ∧ j.1 + 2 = 0) by wr_omega, ↓reduceIte] at hvij
    exact hM_sub_D _ _ hvij
  · change cell ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩ = _
    dsimp only [cell, M, r₀, c₀]
    simp only [show ¬ (i.1 + 2 = 0 ∧ j.1 + 2 = 0) by wr_omega, ↓reduceIte]
    rfl

/-! ## Section 2: Normalized `C`-flat decomposition and `FlpszInstance` -/

/-- Helper characterizing `setTorso` adjacency via `omittedCompNbrs`. -/
private lemma setTorso_adj_iff_omitted {K : Graph} {R : Finset ℕ} {u v : ℕ} :
    (setTorso K R).Adj u v ↔
      u ≠ v ∧ u ∈ R ∧ v ∈ R ∧
      (K.adj.Adj u v ∨ ∃ w < K.n, w ∉ R ∧
        u ∈ omittedCompNbrs K R w ∧ v ∈ omittedCompNbrs K R w) := by
  constructor
  · rintro ⟨hne, hu, hv, htrue | ⟨w₁, hw₁, w₂, hw₂, hreach, hw1u, hw2v⟩⟩
    · exact ⟨hne, hu, hv, Or.inl htrue⟩
    · refine ⟨hne, hu, hv, Or.inr ⟨w₁, hw₁.1, hw₁.2, ?_, ?_⟩⟩
      · exact (mem_omittedCompNbrs_iff hw₁).mpr ⟨hu, w₁, hw₁, SimpleGraph.Reachable.refl _, hw1u⟩
      · exact (mem_omittedCompNbrs_iff hw₁).mpr ⟨hv, w₂, hw₂, hreach, hw2v⟩
  · rintro ⟨hne, hu, hv, htrue | ⟨w, hwlt, hwnR, huN, hvN⟩⟩
    · exact ⟨hne, hu, hv, Or.inl htrue⟩
    · obtain ⟨_, w₁, hw₁, hr1, hw1u⟩ := (mem_omittedCompNbrs_iff ⟨hwlt, hwnR⟩).mp huN
      obtain ⟨_, w₂, hw₂, hr2, hw2v⟩ := (mem_omittedCompNbrs_iff ⟨hwlt, hwnR⟩).mp hvN
      exact ⟨hne, hu, hv, Or.inr ⟨w₁, hw₁, w₂, hw₂, hr1.symm.trans hr2, hw1u, hw2v⟩⟩

/-- Transport a `Workspace` across plane-graph / size equalities, keeping `verts` and cells unchanged. -/
public def Workspace.cast {Γ₁ Γ₂ : PlaneGraph} {q₁ q₂ : ℕ}
    (hΓ : Γ₁ = Γ₂) (hq : q₁ = q₂) (W : Workspace Γ₁ q₁) : Workspace Γ₂ q₂ :=
  hΓ ▸ hq ▸ W

public lemma Workspace.cast_verts {Γ₁ Γ₂ : PlaneGraph} {q₁ q₂ : ℕ}
    (hΓ : Γ₁ = Γ₂) (hq : q₁ = q₂) (W : Workspace Γ₁ q₁) :
    (W.cast hΓ hq).verts = W.verts := by
  subst hΓ; subst hq; rfl

public lemma Workspace.cast_cell {Γ₁ Γ₂ : PlaneGraph} {q : ℕ}
    (hΓ : Γ₁ = Γ₂) (W : Workspace Γ₁ q) (i j : Fin q) :
    (W.cast hΓ rfl).cell i j = W.cell i j := by
  subst hΓ; rfl

/-- Build the `FlpszInstance` on `G_plus = F[U_cur] + isolated(DG.Fresh)` with apex set
`A = X ∪ A_wall` and normalized `C`-flat decomposition on `(DG.Γ, DG.C_outer)` whose flaps are the
retained omitted components of `W.compassGraph - PG.Z`. -/
public theorem buildFlpszInstance {F G_clean : Graph} (hF : F.IsValid)
    (hGc : G_clean.IsValid) {U_cur X A_wall : Finset ℕ}
    (hU : U_cur ⊆ Finset.range F.n) (hXU : X ⊆ U_cur)
    (hA_wall_sub : A_wall ⊆ U_cur \ X)
    {t δ_star q : ℕ} (hA_card : (X ∪ A_wall).card ≤ t)
    (W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16))
    (PG : PublicGridData W) (DG : DiskPlaneGraphData PG F.n)
    (hcomp_sub : ∀ v ∈ W.compassVerts, v ∈ U_cur \ (X ∪ A_wall))
    (hcomp_adj : ∀ u ∈ W.compassVerts, ∀ v ∈ W.compassVerts, W.compassGraph.adj.Adj u v ↔ F.adj.Adj u v)
    (hcomp_sep : ∀ u ∈ W.compassVerts, ∀ v ∈ U_cur \ (X ∪ A_wall),
      F.adj.Adj u v → v ∉ W.compassVerts → u ∈ W.perimeterVerts) :
    ∃ I : FlpszInstance,
      I.A = X ∪ A_wall ∧
      I.t = t ∧ I.δ_star = δ_star ∧
      I.G.roots = X ∧ I.G.label = id ∧
      I.G.graph.verts = U_cur ∪ DG.Fresh ∧
      I.G.graph.adj = (rootedGraphOfInduced F hF U_cur X hU hXU).graph.adj ∧
      I.D.plane = DG.Γ ∧
      I.D.G0.verts = PG.D ∪ DG.Fresh ∧
      (∀ H ∈ I.D.flaps, Disjoint H.verts DG.Fresh) ∧
      (∀ (W_ws : Workspace I.D.plane (2 * q)), W_ws.verts ⊆ PG.D → ∀ ℓ v,
        v ∈ I.diskExtVerts W_ws ℓ ↔
          v ∈ W_ws.diskVerts ℓ ∨
            (v < W.compassGraph.n ∧ v ∈ W.compassVerts ∧ v ∉ PG.Z ∧
              (omittedCompNbrs W.compassGraph PG.Z v).Nonempty ∧
              omittedCompNbrs W.compassGraph PG.Z v ⊆ W_ws.diskVerts ℓ)) := by
  classical
  let F_r := rootedGraphOfInduced F hF U_cur X hU hXU
  let A : Finset ℕ := X ∪ A_wall
  let S := setTorso W.compassSociety.graph PG.Z
  have hcomp_valid : W.compassGraph.IsValid := W.compassGraph_isValid hGc
  have hD_sub_Z : PG.D ⊆ PG.Z := PG.hD_sub.trans Finset.sdiff_subset
  have hD_sub_comp : ∀ v ∈ PG.D, v ∈ W.compassVerts := fun v hv => PG.hZ_comp v (hD_sub_Z hv)
  have hD_sub_U : PG.D ⊆ U_cur \ A := fun v hv => hcomp_sub v (hD_sub_comp v hv)
  have hDisj_U_Fr : Disjoint U_cur DG.Fresh := by
    rw [Finset.disjoint_left]; intro v hvU hvFr
    have h1 := Finset.mem_range.mp (hU hvU)
    have h2 := DG.hFresh_ge v hvFr
    wr_omega
  have hDisj_A_Fr : Disjoint A DG.Fresh := by
    have hA_sub_U : A ⊆ U_cur := Finset.union_subset hXU (hA_wall_sub.trans Finset.sdiff_subset)
    exact Disjoint.mono_left hA_sub_U hDisj_U_Fr
  have hDisj_D_Fr : Disjoint PG.D DG.Fresh :=
    Disjoint.mono_left (hD_sub_U.trans Finset.sdiff_subset) hDisj_U_Fr
  have hFr_verts : F_r.graph.verts = U_cur := by
    ext v; simp [F_r, rootedGraphOfInduced, FinSimpleGraph.induce, FinSimpleGraph.ofGraph]
    exact fun hv => Finset.mem_range.mp (hU hv)
  -- Rooted graph `G_plus` = `F_r` plus isolated vertices `DG.Fresh` (ZERO added edges!).
  let G_plus : RootedGraph :=
    { graph :=
        { verts := U_cur ∪ DG.Fresh
          adj := F_r.graph.adj
          adj_verts := fun u v h =>
            ⟨Finset.mem_union_left _ (hFr_verts ▸ (F_r.graph.adj_verts u v h).1),
             Finset.mem_union_left _ (hFr_verts ▸ (F_r.graph.adj_verts u v h).2)⟩ }
      roots := X
      roots_sub := fun x hx => Finset.mem_union_left _ (hXU hx)
      label := id
      label_inj := fun _ _ _ _ h => h }
  have hFr_adj_iff : ∀ u v, F_r.graph.adj.Adj u v ↔ F.adj.Adj u v ∧ u ∈ U_cur ∧ v ∈ U_cur := fun u v => Iff.rfl
  have hGdel_verts : (G_plus.graph.deleteVerts A).verts = (U_cur \ A) ∪ DG.Fresh := by
    ext v
    simp only [FinSimpleGraph.mem_deleteVerts_verts, G_plus, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hvU | hvFr, hvA⟩
      · exact Or.inl ⟨hvU, hvA⟩
      · exact Or.inr hvFr
    · rintro (⟨hvU, hvA⟩ | hvFr)
      · exact ⟨Or.inl hvU, hvA⟩
      · exact ⟨Or.inr hvFr, fun hvA => Finset.disjoint_left.mp hDisj_A_Fr hvA hvFr⟩
  have hGdel_adj_iff : ∀ u v, (G_plus.graph.deleteVerts A).adj.Adj u v ↔
      F.adj.Adj u v ∧ u ∈ U_cur \ A ∧ v ∈ U_cur \ A := by
    intro u v
    simp only [FinSimpleGraph.deleteVerts, FinSimpleGraph.induce, G_plus, hFr_adj_iff,
      Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨⟨hFuv, huU, hvU⟩, ⟨_, huA⟩, ⟨_, hvA⟩⟩
      exact ⟨hFuv, ⟨huU, huA⟩, ⟨hvU, hvA⟩⟩
    · rintro ⟨hFuv, ⟨huU, huA⟩, ⟨hvU, hvA⟩⟩
      exact ⟨⟨hFuv, huU, hvU⟩, ⟨Or.inl huU, huA⟩, ⟨Or.inl hvU, hvA⟩⟩
  -- Retained omitted vertices: vertices `w ∈ W.compassVerts \ PG.Z` with `∅ ≠ omittedCompNbrs w ⊆ PG.D`.
  let Retained : Finset ℕ := (Finset.range W.compassGraph.n).filter fun w =>
    w ∈ W.compassVerts ∧ w ∉ PG.Z ∧
      (omittedCompNbrs W.compassGraph PG.Z w).Nonempty ∧
      omittedCompNbrs W.compassGraph PG.Z w ⊆ PG.D
  have hRet_spec : ∀ w, w ∈ Retained ↔ w < W.compassGraph.n ∧ w ∈ W.compassVerts ∧ w ∉ PG.Z ∧
      (omittedCompNbrs W.compassGraph PG.Z w).Nonempty ∧
      omittedCompNbrs W.compassGraph PG.Z w ⊆ PG.D := by
    intro w; simp [Retained]
  have hRet_sub_U : Retained ⊆ U_cur \ A := fun w hw => hcomp_sub w ((hRet_spec w).mp hw).2.1
  have hRet_disj_D : Disjoint Retained PG.D := by
    rw [Finset.disjoint_left]; intro w hwR hwD
    exact ((hRet_spec w).mp hwR).2.2.1 (hD_sub_Z hwD)
  have hRet_disj_Fr : Disjoint Retained DG.Fresh :=
    Disjoint.mono_left (hRet_sub_U.trans Finset.sdiff_subset) hDisj_U_Fr
  have hRet_notPer : ∀ w ∈ Retained, w ∉ W.perimeterVerts := by
    intro w hwR hwPer
    obtain ⟨hwlt, _, hwnZ, ⟨z, hz⟩, hsubD⟩ := (hRet_spec w).mp hwR
    have hzM : z ∈ PG.Marks := (PG.hMarks_def z).mpr
      ⟨hD_sub_Z (hsubD hz), Or.inr ⟨w, hwlt, hwnZ, hwPer, hz⟩⟩
    exact (Finset.mem_sdiff.mp (PG.hD_sub (hsubD hz))).2 hzM
  -- Key edge-closure property 1: no edge of `G_plus \ A` leaves `Retained` outside `PG.D ∪ Retained`!
  have hRet_closed : ∀ w ∈ Retained, ∀ v ∈ U_cur \ A, F.adj.Adj w v → v ∈ PG.D ∪ Retained := by
    intro w hwR v hvUA hFwv
    obtain ⟨hwlt, hwComp, hwnZ, hneN, hsubD⟩ := (hRet_spec w).mp hwR
    have hvComp : v ∈ W.compassVerts := by
      by_contra hvnC
      exact hRet_notPer w hwR (hcomp_sep w hwComp v hvUA hFwv hvnC)
    have hCwv : W.compassGraph.adj.Adj w v := (hcomp_adj w hwComp v hvComp).mpr hFwv
    by_cases hvZ : v ∈ PG.Z
    · have hvN : v ∈ omittedCompNbrs W.compassGraph PG.Z w :=
        (mem_omittedCompNbrs_iff ⟨hwlt, hwnZ⟩).mpr ⟨hvZ, w, ⟨hwlt, hwnZ⟩, SimpleGraph.Reachable.refl _, hCwv⟩
      exact Finset.mem_union_left _ (hsubD hvN)
    · have hvlt : v < W.compassGraph.n := (hcomp_valid.adj_lt hCwv).2
      have hstep : (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Adj
          ⟨w, ⟨hwlt, hwnZ⟩⟩ ⟨v, ⟨hvlt, hvZ⟩⟩ := hCwv
      have hNeq : omittedCompNbrs W.compassGraph PG.Z w = omittedCompNbrs W.compassGraph PG.Z v :=
        omittedCompNbrs_eq_of_reachable ⟨hwlt, hwnZ⟩ ⟨hvlt, hvZ⟩ hstep.reachable
      exact Finset.mem_union_right _ ((hRet_spec v).mpr ⟨hvlt, hvComp, hvZ, hNeq ▸ hneN, hNeq ▸ hsubD⟩)
  -- Key edge-closure property 2: every edge of `G_plus \ A` from `u ∈ PG.D` to `v ∉ PG.D ∪ Retained` has `u ∈ PG.B`!
  have hD_leave_in_B : ∀ u ∈ PG.D, ∀ v ∈ U_cur \ A, F.adj.Adj u v → v ∉ PG.D → v ∉ Retained → u ∈ PG.B := by
    intro u huD v hvUA hFuv hvnD hvnR
    have huComp : u ∈ W.compassVerts := hD_sub_comp u huD
    have huNotPer : u ∉ W.perimeterVerts := fun hper =>
      (Finset.mem_sdiff.mp (PG.hD_sub huD)).2 ((PG.hMarks_def u).mpr ⟨hD_sub_Z huD, Or.inl hper⟩)
    have hvComp : v ∈ W.compassVerts := by
      by_contra hvnC
      exact huNotPer (hcomp_sep u huComp v hvUA hFuv hvnC)
    have hCuv : W.compassGraph.adj.Adj u v := (hcomp_adj u huComp v hvComp).mpr hFuv
    by_cases hvZ : v ∈ PG.Z
    · have hSuv : S.Adj u v := setTorso_adj_iff_omitted.mpr ⟨hCuv.ne, hD_sub_Z huD, hvZ, Or.inl hCuv⟩
      exact PG.hB_sep u huD v (Finset.mem_sdiff.mpr ⟨hvZ, hvnD⟩) hSuv
    · have hvlt : v < W.compassGraph.n := (hcomp_valid.adj_lt hCuv).2
      have huN : u ∈ omittedCompNbrs W.compassGraph PG.Z v :=
        (mem_omittedCompNbrs_iff ⟨hvlt, hvZ⟩).mpr
          ⟨hD_sub_Z huD, v, ⟨hvlt, hvZ⟩, SimpleGraph.Reachable.refl _, hCuv.symm⟩
      have hnot_sub : ¬ omittedCompNbrs W.compassGraph PG.Z v ⊆ PG.D := fun hsub =>
        hvnR ((hRet_spec v).mpr ⟨hvlt, hvComp, hvZ, ⟨u, huN⟩, hsub⟩)
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨w', hw'N, hw'nD⟩ := hnot_sub
      have hw'Z : w' ∈ PG.Z := ((mem_omittedCompNbrs_iff ⟨hvlt, hvZ⟩).mp hw'N).1
      have hne_uw' : u ≠ w' := fun h => hw'nD (h ▸ huD)
      have hSuw' : S.Adj u w' :=
        setTorso_adj_iff_omitted.mpr ⟨hne_uw', hD_sub_Z huD, hw'Z, Or.inr ⟨v, hvlt, hvZ, huN, hw'N⟩⟩
      exact PG.hB_sep u huD w' (Finset.mem_sdiff.mpr ⟨hw'Z, hw'nD⟩) hSuw'
  -- Separation `(A', B')` of `G_plus \ A`:
  let B'verts : Finset ℕ := PG.D ∪ DG.Fresh ∪ Retained
  have hB'v_sub : B'verts ⊆ (G_plus.graph.deleteVerts A).verts := by
    rw [hGdel_verts]
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | hR
    · rcases Finset.mem_union.mp h1 with hD | hFr
      · exact Finset.mem_union_left _ (hD_sub_U hD)
      · exact Finset.mem_union_right _ hFr
    · exact Finset.mem_union_left _ (hRet_sub_U hR)
  let B' : FinSimpleGraph := (G_plus.graph.deleteVerts A).induce B'verts
  have hB'_verts : B'.verts = B'verts := Finset.inter_eq_right.mpr hB'v_sub
  let A'verts : Finset ℕ := ((G_plus.graph.deleteVerts A).verts \ B'verts) ∪ (PG.B ∪ DG.Fresh)
  have hA'v_sub : A'verts ⊆ (G_plus.graph.deleteVerts A).verts := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).1
    · rcases Finset.mem_union.mp h2 with hB | hFr
      · exact hB'v_sub (Finset.mem_union_left _ (Finset.mem_union_left _ (PG.hB_sub hB)))
      · exact hB'v_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hFr))
  let A' : FinSimpleGraph :=
    { verts := A'verts
      adj :=
        { Adj := fun u v => (G_plus.graph.deleteVerts A).adj.Adj u v ∧ ¬ B'.adj.Adj u v
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
          loopless := ⟨fun _ ⟨h1, _⟩ => (G_plus.graph.deleteVerts A).adj.loopless.irrefl _ h1⟩ }
      adj_verts := fun u v ⟨hdel, hnotB⟩ => by
        obtain ⟨hFuv, huUA, hvUA⟩ := (hGdel_adj_iff u v).mp hdel
        have hu_mem : u ∈ (G_plus.graph.deleteVerts A).verts := (G_plus.graph.deleteVerts A).adj_verts u v hdel |>.1
        have hv_mem : v ∈ (G_plus.graph.deleteVerts A).verts := (G_plus.graph.deleteVerts A).adj_verts u v hdel |>.2
        have hnot_both : ¬ (u ∈ B'verts ∧ v ∈ B'verts) := fun ⟨huB, hvB⟩ => hnotB ⟨hdel, huB, hvB⟩
        have hside : ∀ a b, F.adj.Adj a b → a ∈ U_cur \ A → b ∈ U_cur \ A →
            a ∈ (G_plus.graph.deleteVerts A).verts → ¬ (a ∈ B'verts ∧ b ∈ B'verts) → a ∈ A'verts := by
          intro a b hFab haUA hbUA haG hnb
          by_cases haB : a ∈ B'verts
          · have hb_notB : b ∉ B'verts := fun hb => hnb ⟨haB, hb⟩
            have hb_notD : b ∉ PG.D := fun h => hb_notB (Finset.mem_union_left _ (Finset.mem_union_left _ h))
            have hb_notR : b ∉ Retained := fun h => hb_notB (Finset.mem_union_right _ h)
            rcases Finset.mem_union.mp haB with ha1 | haR
            · rcases Finset.mem_union.mp ha1 with haD | haFr
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hD_leave_in_B a haD b hbUA hFab hb_notD hb_notR))
              · exact absurd haFr (fun h => Finset.disjoint_left.mp hDisj_U_Fr (Finset.mem_sdiff.mp haUA).1 h)
            · exfalso
              rcases Finset.mem_union.mp (hRet_closed a haR b hbUA hFab) with h | h
              · exact hb_notD h
              · exact hb_notR h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haG, haB⟩)
        exact ⟨hside u v hFuv huUA hvUA hu_mem hnot_both,
               hside v u hFuv.symm hvUA huUA hv_mem (fun ⟨h1, h2⟩ => hnot_both ⟨h2, h1⟩)⟩ }
  have hsep : (G_plus.graph.deleteVerts A).IsSep A' B' := by
    refine ⟨⟨hA'v_sub, fun _ _ h => h.1⟩, ⟨hB'_verts ▸ hB'v_sub, fun _ _ h => h.1⟩, ?_, ?_, ?_⟩
    · ext v; simp only [A', B', hB'_verts, A'verts, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hv; by_cases hB : v ∈ B'verts; exact Or.inr hB; exact Or.inl (Or.inl ⟨hv, hB⟩)
      · rintro ((⟨hv, _⟩ | hv) | hv)
        · exact hv
        · exact hA'v_sub (Finset.mem_union_right _ (Finset.mem_union.mpr hv))
        · exact hB'v_sub hv
    · intro u v
      constructor
      · intro h; by_cases hB : B'.adj.Adj u v; exact Or.inr hB; exact Or.inl ⟨h, hB⟩
      · rintro (h | h); exact h.1; exact h.1
    · intro u v ⟨hA, hB⟩; exact hA.2 hB
  have hsep_inter : ∀ v, v ∈ A'.verts ∩ B'.verts ↔ v ∈ PG.B ∪ DG.Fresh := by
    intro v
    simp only [A', B', hB'_verts, A'verts, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨(⟨_, hnot⟩ | hBF), hB'⟩
      · exact absurd hB' hnot
      · exact hBF
    · rintro (hB | hFr)
      · exact ⟨Or.inr (Or.inl hB), Finset.mem_union_left _ (Finset.mem_union_left _ (PG.hB_sub hB))⟩
      · exact ⟨Or.inr (Or.inr hFr), Finset.mem_union_left _ (Finset.mem_union_right _ hFr)⟩
  -- `Bstar` = `B'` plus all `DG.Γ`-edges inside `PG.B ∪ DG.Fresh`!
  let Bstar : FinSimpleGraph :=
    { verts := B'.verts
      adj :=
        { Adj := fun u v => B'.adj.Adj u v ∨ (u ∈ PG.B ∪ DG.Fresh ∧ v ∈ PG.B ∪ DG.Fresh ∧ DG.Γ.adj.Adj u v)
          symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) fun ⟨h1, h2, h3⟩ => Or.inr ⟨h2, h1, h3.symm⟩⟩
          loopless := ⟨fun _ h => h.elim (B'.adj.loopless.irrefl _) fun ⟨_, _, h3⟩ => DG.Γ.adj.loopless.irrefl _ h3⟩ }
      adj_verts := fun u v h => by
        rcases h with h | ⟨hu, hv, _⟩
        · exact B'.adj_verts u v h
        · rw [hB'_verts]
          have hsub : PG.B ∪ DG.Fresh ⊆ B'verts := fun x hx => by
            rcases Finset.mem_union.mp hx with hB | hFr
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (PG.hB_sub hB))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hFr)
          exact ⟨hsub hu, hsub hv⟩ }
  -- Planar base `G0` = `Bstar.induce (PG.D ∪ DG.Fresh)`.
  let G0 : FinSimpleGraph := Bstar.induce (PG.D ∪ DG.Fresh)
  have hG0_verts : G0.verts = PG.D ∪ DG.Fresh := by
    ext v; simp only [G0, Bstar, hB'_verts, B'verts, FinSimpleGraph.induce, Finset.mem_inter, Finset.mem_union]
    tauto
  have hG0_adj_le_Γ : G0.adj ≤ DG.Γ.adj := by
    intro u v h
    rcases h with ⟨hBstar, hu, hv⟩
    rcases hBstar with hB' | ⟨_, _, hΓ⟩
    · obtain ⟨hFuv, huUA, hvUA⟩ := (hGdel_adj_iff u v).mp hB'.1
      have huD : u ∈ PG.D := (Finset.mem_union.mp hu).resolve_right (fun h => Finset.disjoint_left.mp hDisj_U_Fr (Finset.mem_sdiff.mp huUA).1 h)
      have hvD : v ∈ PG.D := (Finset.mem_union.mp hv).resolve_right (fun h => Finset.disjoint_left.mp hDisj_U_Fr (Finset.mem_sdiff.mp hvUA).1 h)
      have hCuv : W.compassGraph.adj.Adj u v := (hcomp_adj u (hD_sub_comp u huD) v (hD_sub_comp v hvD)).mpr hFuv
      exact (DG.hΓ_adj_D u huD v hvD).mpr (setTorso_adj_iff_omitted.mpr ⟨hCuv.ne, hD_sub_Z huD, hD_sub_Z hvD, Or.inl hCuv⟩)
    · exact hΓ
  -- Flaps: one flap per connected component of `W.compassGraph - PG.Z` inside `Retained`!
  let compOf (w : ℕ) : Finset ℕ := Retained.filter fun v =>
    ∃ (hw : w < W.compassGraph.n ∧ w ∉ PG.Z) (hv : v < W.compassGraph.n ∧ v ∉ PG.Z),
      (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Reachable ⟨w, hw⟩ ⟨v, hv⟩
  have hcompOf_self : ∀ w ∈ Retained, w ∈ compOf w := fun w hw => by
    obtain ⟨hwlt, _, hwnZ, _, _⟩ := (hRet_spec w).mp hw
    exact Finset.mem_filter.mpr ⟨hw, ⟨hwlt, hwnZ⟩, ⟨hwlt, hwnZ⟩, SimpleGraph.Reachable.refl _⟩
  have hcompOf_sub : ∀ w, compOf w ⊆ Retained := fun _ => Finset.filter_subset _ _
  have hcompOf_nbrs : ∀ w ∈ Retained, ∀ v ∈ compOf w,
      omittedCompNbrs W.compassGraph PG.Z v = omittedCompNbrs W.compassGraph PG.Z w := by
    intro w _ v hv
    obtain ⟨_, hw, hv', hreach⟩ := Finset.mem_filter.mp hv
    exact (omittedCompNbrs_eq_of_reachable hw hv' hreach).symm
  have hcompOf_disj_or_eq : ∀ w₁ ∈ Retained, ∀ w₂ ∈ Retained,
      compOf w₁ = compOf w₂ ∨ Disjoint (compOf w₁) (compOf w₂) := by
    intro w₁ _ w₂ _
    by_cases hne : (compOf w₁ ∩ compOf w₂).Nonempty
    · left
      obtain ⟨z, hz⟩ := hne
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      obtain ⟨_, hw1, hz', hr1z⟩ := Finset.mem_filter.mp hz1
      obtain ⟨_, hw2, _, hr2z⟩ := Finset.mem_filter.mp hz2
      have hr12 : (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Reachable
          ⟨w₁, hw1⟩ ⟨w₂, hw2⟩ := hr1z.trans hr2z.symm
      ext x; simp only [compOf, Finset.mem_filter]
      exact ⟨fun ⟨hx, _, hx', h1x⟩ => ⟨hx, hw2, hx', hr12.symm.trans h1x⟩,
             fun ⟨hx, _, hx', h2x⟩ => ⟨hx, hw1, hx', hr12.trans h2x⟩⟩
    · right; rwa [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hne
  let mkFlap (K : Finset ℕ) : FinSimpleGraph :=
    let P := K.biUnion fun w => omittedCompNbrs W.compassGraph PG.Z w
    { verts := K ∪ P
      adj :=
        { Adj := fun u v => B'.adj.Adj u v ∧ (u ∈ K ∨ v ∈ K) ∧ u ∈ K ∪ P ∧ v ∈ K ∪ P
          symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h2.symm, h4, h3⟩⟩
          loopless := ⟨fun _ ⟨h1, _⟩ => B'.adj.loopless.irrefl _ h1⟩ }
      adj_verts := fun _ _ ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩ }
  let compList : List (Finset ℕ) := (Retained.image compOf).toList
  have hcompList_nd : compList.Nodup := Finset.nodup_toList _
  have hcompList_mem : ∀ K, K ∈ compList ↔ ∃ w ∈ Retained, compOf w = K := by
    intro K; simp [compList]
  let flaps : List FinSimpleGraph := compList.map mkFlap
  have hmkFlap_ports : ∀ w ∈ Retained,
      (mkFlap (compOf w)).verts ∩ G0.verts = omittedCompNbrs W.compassGraph PG.Z w := by
    intro w hw
    have hP_eq : (compOf w).biUnion (fun v => omittedCompNbrs W.compassGraph PG.Z v) =
        omittedCompNbrs W.compassGraph PG.Z w := by
      ext x; simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨v, hv, hx⟩; rwa [hcompOf_nbrs w hw v hv] at hx
      · intro hx; exact ⟨w, hcompOf_self w hw, hx⟩
    ext x
    simp only [mkFlap, hP_eq, hG0_verts, Finset.mem_inter, Finset.mem_union]
    have hsubD := ((hRet_spec w).mp hw).2.2.2.2
    constructor
    · rintro ⟨hxK | hxN, hxD | hxFr⟩
      · exact absurd hxD (Finset.disjoint_left.mp hRet_disj_D (hcompOf_sub w hxK))
      · exact absurd hxFr (Finset.disjoint_left.mp hRet_disj_Fr (hcompOf_sub w hxK))
      · exact hxN
      · exact hxN
    · intro hxN
      exact ⟨Or.inr hxN, Or.inl (hsubD hxN)⟩
  have hmkFlap_int : ∀ w ∈ Retained, (mkFlap (compOf w)).verts \ G0.verts = compOf w := by
    intro w hw
    have hP_eq : (compOf w).biUnion (fun v => omittedCompNbrs W.compassGraph PG.Z v) =
        omittedCompNbrs W.compassGraph PG.Z w := by
      ext x; simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨v, hv, hx⟩; rwa [hcompOf_nbrs w hw v hv] at hx
      · intro hx; exact ⟨w, hcompOf_self w hw, hx⟩
    ext x
    simp only [mkFlap, hP_eq, hG0_verts, Finset.mem_sdiff, Finset.mem_union, not_or]
    have hsubD := ((hRet_spec w).mp hw).2.2.2.2
    constructor
    · rintro ⟨hxK | hxN, hxnD, _⟩
      · exact hxK
      · exact absurd (hsubD hxN) hxnD
    · intro hxK
      exact ⟨Or.inl hxK, Finset.disjoint_left.mp hRet_disj_D (hcompOf_sub w hxK),
        Finset.disjoint_left.mp hRet_disj_Fr (hcompOf_sub w hxK)⟩
  -- Build `D_cflat : CFlatDecomp Bstar`!
  let D_cflat : CFlatDecomp Bstar :=
    { G0 := G0
      flaps := flaps
      plane := DG.Γ
      outerCycle := DG.C_outer
      G0_sub := ⟨Finset.inter_subset_left, fun _ _ h => h.1⟩
      flaps_sub := by
        intro H hH
        rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
        obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
        refine ⟨?_, fun u v h => Or.inl h.1⟩
        intro x hx
        rw [show Bstar.verts = B'verts from hB'_verts]
        rcases Finset.mem_union.mp hx with hxK | hxP
        · exact Finset.mem_union_right _ (hcompOf_sub w hxK)
        · rcases Finset.mem_biUnion.mp hxP with ⟨v, hv, hxv⟩
          rw [hcompOf_nbrs w hw v hv] at hxv
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (((hRet_spec w).mp hw).2.2.2.2 hxv))
      verts_cover := by
        intro v hv
        rw [show Bstar.verts = B'verts from hB'_verts] at hv
        rcases Finset.mem_union.mp hv with hv1 | hvR
        · left; rw [hG0_verts]; exact hv1
        · right
          refine ⟨mkFlap (compOf v), List.mem_map.mpr ⟨compOf v, (hcompList_mem _).mpr ⟨v, hvR, rfl⟩, rfl⟩, ?_⟩
          exact Finset.mem_union_left _ (hcompOf_self v hvR)
      edges_cover := by
        intro u v huv
        by_cases hboth : u ∈ PG.D ∪ DG.Fresh ∧ v ∈ PG.D ∪ DG.Fresh
        · left; exact ⟨huv, hboth.1, hboth.2⟩
        · right
          have hB' : B'.adj.Adj u v := by
            rcases huv with h | ⟨hu, hv, _⟩
            · exact h
            · exfalso; apply hboth
              have hsub : PG.B ∪ DG.Fresh ⊆ PG.D ∪ DG.Fresh := Finset.union_subset_union_left PG.hB_sub
              exact ⟨hsub hu, hsub hv⟩
          have huB' := B'.adj_verts u v hB' |>.1
          have hvB' := B'.adj_verts u v hB' |>.2
          rw [hB'_verts] at huB' hvB'
          have horR : u ∈ Retained ∨ v ∈ Retained := by
            rcases Finset.mem_union.mp huB' with hu1 | huR
            · rcases Finset.mem_union.mp hvB' with hv1 | hvR
              · exact absurd ⟨hu1, hv1⟩ hboth
              · exact Or.inr hvR
            · exact Or.inl huR
          obtain ⟨hFuv, huUA, hvUA⟩ := (hGdel_adj_iff u v).mp hB'.1
          have hcase : ∀ a b, B'.adj.Adj a b → F.adj.Adj a b → a ∈ Retained → b ∈ U_cur \ A →
              a ∈ (mkFlap (compOf a)).verts ∧ b ∈ (mkFlap (compOf a)).verts := by
            intro a b _ hFab haR hbUA
            refine ⟨Finset.mem_union_left _ (hcompOf_self a haR), ?_⟩
            obtain ⟨halt, haC, hanZ, _, _⟩ := (hRet_spec a).mp haR
            have hbDR := hRet_closed a haR b hbUA hFab
            rcases Finset.mem_union.mp hbDR with hbD | hbR
            · have hCab : W.compassGraph.adj.Adj a b := (hcomp_adj a haC b (hD_sub_comp b hbD)).mpr hFab
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, hcompOf_self a haR, ?_⟩)
              exact (mem_omittedCompNbrs_iff ⟨halt, hanZ⟩).mpr
                ⟨hD_sub_Z hbD, a, ⟨halt, hanZ⟩, SimpleGraph.Reachable.refl _, hCab⟩
            · obtain ⟨hblt, hbC, hbnZ, _, _⟩ := (hRet_spec b).mp hbR
              have hCab : W.compassGraph.adj.Adj a b := (hcomp_adj a haC b hbC).mpr hFab
              have hstep : (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Adj
                  ⟨a, ⟨halt, hanZ⟩⟩ ⟨b, ⟨hblt, hbnZ⟩⟩ := hCab
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbR, ⟨halt, hanZ⟩, ⟨hblt, hbnZ⟩, hstep.reachable⟩)
          rcases horR with huR | hvR
          · obtain ⟨huM, hvM⟩ := hcase u v hB' hFuv huR hvUA
            exact ⟨mkFlap (compOf u), List.mem_map.mpr ⟨compOf u, (hcompList_mem _).mpr ⟨u, huR, rfl⟩, rfl⟩,
              hB', Or.inl (hcompOf_self u huR), huM, hvM⟩
          · obtain ⟨hvM, huM⟩ := hcase v u hB'.symm hFuv.symm hvR huUA
            exact ⟨mkFlap (compOf v), List.mem_map.mpr ⟨compOf v, (hcompList_mem _).mpr ⟨v, hvR, rfl⟩, rfl⟩,
              hB', Or.inr (hcompOf_self v hvR), huM, hvM⟩
      G0_flap_edge_disj := by
        intro H hH u v ⟨h0, hF⟩
        rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
        obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
        rcases hF.2.1 with huK | hvK
        · rcases Finset.mem_union.mp h0.2.1 with h | h
          · exact Finset.disjoint_left.mp hRet_disj_D (hcompOf_sub w huK) h
          · exact Finset.disjoint_left.mp hRet_disj_Fr (hcompOf_sub w huK) h
        · rcases Finset.mem_union.mp h0.2.2 with h | h
          · exact Finset.disjoint_left.mp hRet_disj_D (hcompOf_sub w hvK) h
          · exact Finset.disjoint_left.mp hRet_disj_Fr (hcompOf_sub w hvK) h
      flaps_edge_disj := by
        intro i j hij u v ⟨hi, hj⟩
        have hi_lt : i.1 < compList.length := by simpa [flaps] using i.2
        have hj_lt : j.1 < compList.length := by simpa [flaps] using j.2
        have hi_eq : flaps[i] = mkFlap compList[i.1] := by simp [flaps]
        have hj_eq : flaps[j] = mkFlap compList[j.1] := by simp [flaps]
        rw [hi_eq] at hi; rw [hj_eq] at hj
        obtain ⟨wi, hwi, hKi⟩ := (hcompList_mem compList[i.1]).mp (List.getElem_mem hi_lt)
        obtain ⟨wj, hwj, hKj⟩ := (hcompList_mem compList[j.1]).mp (List.getElem_mem hj_lt)
        have hK_ne : compList[i.1] ≠ compList[j.1] := fun heq =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff hcompList_nd).mp heq))
        have hK_disj : Disjoint (compOf wi) (compOf wj) :=
          (hcompOf_disj_or_eq wi hwi wj hwj).resolve_left (fun heq => hK_ne (hKi.symm.trans (heq.trans hKj)))
        rw [← hKi] at hi; rw [← hKj] at hj
        obtain ⟨hB', hori, _, _⟩ := hi
        obtain ⟨_, horj, _, _⟩ := hj
        obtain ⟨hFuv, huUA, hvUA⟩ := (hGdel_adj_iff u v).mp hB'.1
        -- Both endpoints are in the same `compOf` if both are in `Retained`!
        have hsame_comp : ∀ a b, a ∈ compOf wi → b ∈ compOf wj → F.adj.Adj a b → False := by
          intro a b ha hb hFab
          have haR := hcompOf_sub wi ha; have hbR := hcompOf_sub wj hb
          obtain ⟨halt, haC, hanZ, _, _⟩ := (hRet_spec a).mp haR
          obtain ⟨hblt, hbC, hbnZ, _, _⟩ := (hRet_spec b).mp hbR
          have hCab : W.compassGraph.adj.Adj a b := (hcomp_adj a haC b hbC).mpr hFab
          obtain ⟨_, hwi', ha', hria⟩ := Finset.mem_filter.mp ha
          have hstep : (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Adj
              ⟨a, ha'⟩ ⟨b, ⟨hblt, hbnZ⟩⟩ := hCab
          have hb_in_i : b ∈ compOf wi := Finset.mem_filter.mpr ⟨hbR, hwi', ⟨hblt, hbnZ⟩, hria.trans hstep.reachable⟩
          exact Finset.disjoint_left.mp hK_disj hb_in_i hb
        rcases hori with hui | hvi <;> rcases horj with huj | hvj
        · exact Finset.disjoint_left.mp hK_disj hui huj
        · exact hsame_comp u v hui hvj hFuv
        · exact hsame_comp v u hvi huj hFuv.symm
        · exact Finset.disjoint_left.mp hK_disj hvi hvj
      outerCycle_in_G0 := by
        intro c hc
        have hreal : DG.Γ.map.real c = true := DG.hC_bounds.1.2 c hc
        obtain ⟨h1, h2, _⟩ := DG.Γ.map_valid.2.2.1 c hreal
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h1
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h2
        have hΓuv : DG.Γ.adj.Adj u v := ⟨c, hreal, hu, hv⟩
        have huBF : u ∈ PG.B ∪ DG.Fresh := (DG.hC_verts u).mp ⟨c, hc, hu⟩
        have hvBF : v ∈ PG.B ∪ DG.Fresh := (DG.hC_verts v).mp (by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have hclen_pos : 0 < DG.C_outer.length := DG.hC_bounds.1.1.1
          let j : Fin DG.C_outer.length := ⟨(i + 1) % DG.C_outer.length, Nat.mod_lt _ hclen_pos⟩
          have hsv := DG.hC_bounds.1.1.2.2.2 ⟨i, hi⟩
          have hlab := DG.Γ.map_valid.1.lab_eq_of_sameVertex hsv
          exact ⟨DG.C_outer[j], List.getElem_mem j.2, hlab.symm.trans hv⟩)
        refine ⟨u, v, hu, hv, ?_⟩
        have hsub : PG.B ∪ DG.Fresh ⊆ PG.D ∪ DG.Fresh := Finset.union_subset_union_left PG.hB_sub
        exact ⟨Or.inr ⟨huBF, hvBF, hΓuv⟩, hsub huBF, hsub hvBF⟩
      G0_verts_eq := hG0_verts.trans DG.hΓ_verts.symm
      G0_adj_le_plane := hG0_adj_le_Γ
      outerCycle_bounds := DG.hC_bounds
      flap_attach_card := by
        intro H hH
        rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
        obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
        rw [hmkFlap_ports w hw]
        obtain ⟨hwlt, _, hwnZ, _, _⟩ := (hRet_spec w).mp hw
        have hlt4 := PG.hZ.2.2.1 w hwlt hwnZ
        dsimp only [Wall.compassSociety] at hlt4
        wr_omega
      flap_attach_two := by
        intro H hH u v heq hne
        rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
        obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
        rw [hmkFlap_ports w hw] at heq
        obtain ⟨hwlt, _, hwnZ, _, hsubD⟩ := (hRet_spec w).mp hw
        have huN : u ∈ omittedCompNbrs W.compassGraph PG.Z w := heq.symm ▸ Finset.mem_insert_self u {v}
        have hvN : v ∈ omittedCompNbrs W.compassGraph PG.Z w := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have hSuv : S.Adj u v := setTorso_adj_iff_omitted.mpr ⟨hne, hD_sub_Z (hsubD huN), hD_sub_Z (hsubD hvN), Or.inr ⟨w, hwlt, hwnZ, huN, hvN⟩⟩
        exact (DG.hΓ_adj_D u (hsubD huN) v (hsubD hvN)).mpr hSuv
      flap_attach_three := by
        intro H hH a b c heq hab hac hbc
        rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
        obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
        rw [hmkFlap_ports w hw] at heq
        obtain ⟨hwlt, _, hwnZ, _, hsubD⟩ := (hRet_spec w).mp hw
        have haN : a ∈ omittedCompNbrs W.compassGraph PG.Z w := heq.symm ▸ by simp
        have hbN : b ∈ omittedCompNbrs W.compassGraph PG.Z w := heq.symm ▸ by simp
        have hcN : c ∈ omittedCompNbrs W.compassGraph PG.Z w := heq.symm ▸ by simp
        have hSab : S.Adj a b := setTorso_adj_iff_omitted.mpr ⟨hab, hD_sub_Z (hsubD haN), hD_sub_Z (hsubD hbN), Or.inr ⟨w, hwlt, hwnZ, haN, hbN⟩⟩
        have hSbc : S.Adj b c := setTorso_adj_iff_omitted.mpr ⟨hbc, hD_sub_Z (hsubD hbN), hD_sub_Z (hsubD hcN), Or.inr ⟨w, hwlt, hwnZ, hbN, hcN⟩⟩
        have hSca : S.Adj c a := setTorso_adj_iff_omitted.mpr ⟨hac.symm, hD_sub_Z (hsubD hcN), hD_sub_Z (hsubD haN), Or.inr ⟨w, hwlt, hwnZ, hcN, haN⟩⟩
        exact DG.hΓ_tri a (hsubD haN) b (hsubD hbN) c (hsubD hcN) hSab hSbc hSca
      flaps_inter_G0 := by
        intro i j hij x hx
        have hi_lt : i.1 < compList.length := by simpa [flaps] using i.2
        have hj_lt : j.1 < compList.length := by simpa [flaps] using j.2
        have hi_eq : flaps[i] = mkFlap compList[i.1] := by simp [flaps]
        have hj_eq : flaps[j] = mkFlap compList[j.1] := by simp [flaps]
        rw [hi_eq, hj_eq] at hx
        obtain ⟨wi, hwi, hKi⟩ := (hcompList_mem compList[i.1]).mp (List.getElem_mem hi_lt)
        obtain ⟨wj, hwj, hKj⟩ := (hcompList_mem compList[j.1]).mp (List.getElem_mem hj_lt)
        have hK_ne : compList[i.1] ≠ compList[j.1] := fun heq =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff hcompList_nd).mp heq))
        have hK_disj : Disjoint (compOf wi) (compOf wj) :=
          (hcompOf_disj_or_eq wi hwi wj hwj).resolve_left (fun heq => hK_ne (hKi.symm.trans (heq.trans hKj)))
        rw [← hKi, ← hKj] at hx
        obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
        by_contra hxn0
        have hxi' : x ∈ compOf wi := hmkFlap_int wi hwi ▸ Finset.mem_sdiff.mpr ⟨hxi, hxn0⟩
        have hxj' : x ∈ compOf wj := hmkFlap_int wj hwj ▸ Finset.mem_sdiff.mpr ⟨hxj, hxn0⟩
        exact Finset.disjoint_left.mp hK_disj hxi' hxj' }
  -- Prove `D_cflat.IsNormalized` directly (all 4 conditions hold by construction!).
  have hnorm : D_cflat.IsNormalized := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
      change ((mkFlap (compOf w)).verts \ G0.verts).Nonempty
      rw [hmkFlap_int w hw]
      exact ⟨w, hcompOf_self w hw⟩
    · intro H hH u v huv
      rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
      change u ∈ (mkFlap (compOf w)).verts \ G0.verts ∨ v ∈ (mkFlap (compOf w)).verts \ G0.verts
      rw [hmkFlap_int w hw]
      exact huv.2.1
    · intro H hH u hu v hv
      rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
      change u ∈ (mkFlap (compOf w)).verts \ G0.verts at hu
      change v ∈ (mkFlap (compOf w)).verts ∩ G0.verts at hv
      rw [hmkFlap_int w hw] at hu
      rw [hmkFlap_ports w hw] at hv
      have huR : u ∈ Retained := hcompOf_sub w hu
      obtain ⟨hult, huC, hunZ, _, _⟩ := (hRet_spec u).mp huR
      have hv_u : v ∈ omittedCompNbrs W.compassGraph PG.Z u := by rwa [hcompOf_nbrs w hw u hu]
      obtain ⟨hvZ, u', hu', hreach_uu', hCu'v⟩ := (mem_omittedCompNbrs_iff ⟨hult, hunZ⟩).mp hv_u
      obtain ⟨walk⟩ := hreach_uu'
      -- Lift `walk` inside `compOf w`, then step across `(u', v)`!
      have hlift : ∀ {a b : {x : ℕ // x < W.compassGraph.n ∧ x ∉ PG.Z}}
          (p : (W.compassGraph.adj.induce {x : ℕ | x < W.compassGraph.n ∧ x ∉ PG.Z}).Walk a b),
          a.1 ∈ compOf w →
          ∃ q : (mkFlap (compOf w)).adj.Walk a.1 b.1, ∀ z ∈ q.support, z ∈ compOf w := by
        intro a b p
        induction p with
        | @nil a0 =>
          intro ha0; exact ⟨.nil, fun z hz => by simp at hz; exact hz ▸ ha0⟩
        | @cons a1 a2 _ h12 rest ih =>
          intro ha1
          have ha1R : a1.1 ∈ Retained := hcompOf_sub w ha1
          obtain ⟨_, ha1C, _, _, _⟩ := (hRet_spec a1.1).mp ha1R
          have ha2C : a2.1 ∈ W.compassVerts := by
            -- `W.compassGraph.adj.Adj a1 a2` implies `a2 ∈ W.compassVerts`!
            obtain ⟨_, e, he, hj⟩ := h12
            rw [W.compassGraph_edge_mem_iff] at he
            obtain ⟨_, _, h1, h2⟩ := he
            rcases hj with ⟨_, h⟩ | ⟨h, _⟩
            · exact (show e.2 = a2.1 from h) ▸ h2
            · exact (show e.1 = a2.1 from h) ▸ h1
          have hFa12 : F.adj.Adj a1.1 a2.1 := (hcomp_adj a1.1 ha1C a2.1 ha2C).mp h12
          have ha2R : a2.1 ∈ Retained := by
            rcases Finset.mem_union.mp (hRet_closed a1.1 ha1R a2.1 (hcomp_sub a2.1 ha2C) hFa12) with hD | hR
            · exact absurd (hD_sub_Z hD) a2.2.2
            · exact hR
          obtain ⟨_, hw', _, hri1⟩ := Finset.mem_filter.mp ha1
          have ha2K : a2.1 ∈ compOf w :=
            Finset.mem_filter.mpr ⟨ha2R, hw', a2.2,
              hri1.trans (show (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Adj a1 a2 from h12).reachable⟩
          have hB'12 : B'.adj.Adj a1.1 a2.1 :=
            ⟨(hGdel_adj_iff _ _).mpr ⟨hFa12, hRet_sub_U ha1R, hRet_sub_U ha2R⟩,
              Finset.mem_union_right _ ha1R, Finset.mem_union_right _ ha2R⟩
          have hF12 : (mkFlap (compOf w)).adj.Adj a1.1 a2.1 :=
            ⟨hB'12, Or.inl ha1, Finset.mem_union_left _ ha1, Finset.mem_union_left _ ha2K⟩
          obtain ⟨q, hq⟩ := ih ha2K
          refine ⟨SimpleGraph.Walk.cons hF12 q, fun z hz => ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz; exact ha1; exact hq z hz
      obtain ⟨q1, hq1⟩ := hlift walk hu
      have hu'K : u' ∈ compOf w := hq1 u' (SimpleGraph.Walk.end_mem_support q1)
      have hu'R : u' ∈ Retained := hcompOf_sub w hu'K
      have hvD : v ∈ PG.D := ((hRet_spec w).mp hw).2.2.2.2 hv
      have hFu'v : F.adj.Adj u' v := (hcomp_adj u' ((hRet_spec u').mp hu'R).2.1 v (hD_sub_comp v hvD)).mp hCu'v
      have hB'u'v : B'.adj.Adj u' v :=
        ⟨(hGdel_adj_iff _ _).mpr ⟨hFu'v, hRet_sub_U hu'R, hD_sub_U hvD⟩,
          Finset.mem_union_right _ hu'R, Finset.mem_union_left _ (Finset.mem_union_left _ hvD)⟩
      have hv_in_fl : v ∈ (mkFlap (compOf w)).verts :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hcompOf_self w hw, hv⟩)
      have hFu'v_fl : (mkFlap (compOf w)).adj.Adj u' v :=
        ⟨hB'u'v, Or.inl hu'K, Finset.mem_union_left _ hu'K, hv_in_fl⟩
      refine ⟨q1.append (SimpleGraph.Walk.cons hFu'v_fl SimpleGraph.Walk.nil), fun z hz => ?_⟩
      change z ∈ (mkFlap (compOf w)).verts \ G0.verts
      rw [hmkFlap_int w hw]
      have hdrop : (q1.append (SimpleGraph.Walk.cons hFu'v_fl SimpleGraph.Walk.nil)).support.dropLast = q1.support := by
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
      rw [hdrop] at hz
      exact hq1 z hz
    · intro u v hΓuv hnotG0
      -- `u, v` cannot touch `DG.Fresh` (since every `DG.Γ`-edge touching `Fresh` lies in `PG.B ∪ Fresh`, hence in `G0`!)
      have huD : u ∈ PG.D := by
        have huV : u ∈ PG.D ∪ DG.Fresh := DG.hΓ_verts ▸ (DG.Γ.toFinSimpleGraph.adj_verts u v hΓuv).1
        rcases Finset.mem_union.mp huV with hD | hFr
        · exact hD
        · exfalso
          obtain ⟨huBF, hvBF⟩ := DG.hΓ_adj_fresh u v hΓuv (Or.inl hFr)
          have hsub : PG.B ∪ DG.Fresh ⊆ PG.D ∪ DG.Fresh := Finset.union_subset_union_left PG.hB_sub
          exact hnotG0 ⟨Or.inr ⟨huBF, hvBF, hΓuv⟩, hsub huBF, hsub hvBF⟩
      have hvD : v ∈ PG.D := by
        have hvV : v ∈ PG.D ∪ DG.Fresh := DG.hΓ_verts ▸ (DG.Γ.toFinSimpleGraph.adj_verts u v hΓuv).2
        rcases Finset.mem_union.mp hvV with hD | hFr
        · exact hD
        · exfalso
          obtain ⟨huBF, hvBF⟩ := DG.hΓ_adj_fresh u v hΓuv (Or.inr hFr)
          have hsub : PG.B ∪ DG.Fresh ⊆ PG.D ∪ DG.Fresh := Finset.union_subset_union_left PG.hB_sub
          exact hnotG0 ⟨Or.inr ⟨huBF, hvBF, hΓuv⟩, hsub huBF, hsub hvBF⟩
      have hSuv : S.Adj u v := (DG.hΓ_adj_D u huD v hvD).mp hΓuv
      rcases (setTorso_adj_iff_omitted.mp hSuv).2.2.2 with hCuv | ⟨w, hwlt, hwnZ, huN, hvN⟩
      · exfalso
        have hFuv : F.adj.Adj u v := (hcomp_adj u (hD_sub_comp u huD) v (hD_sub_comp v hvD)).mp hCuv
        have hB'uv : B'.adj.Adj u v :=
          ⟨(hGdel_adj_iff u v).mpr ⟨hFuv, hD_sub_U huD, hD_sub_U hvD⟩,
            Finset.mem_union_left _ (Finset.mem_union_left _ huD),
            Finset.mem_union_left _ (Finset.mem_union_left _ hvD)⟩
        exact hnotG0 ⟨Or.inl hB'uv, Finset.mem_union_left _ huD, Finset.mem_union_left _ hvD⟩
      · -- `u, v ∈ omittedCompNbrs W.compassGraph PG.Z w`!
        -- First: `w ∈ W.compassVerts` (since `u ∈ omittedCompNbrs ... w` means `w` reaches a neighbor of `u` in `W.compassGraph`!).
        have hwC : w ∈ W.compassVerts := by
          obtain ⟨_, w', hw', hreach, hCw'u⟩ := (mem_omittedCompNbrs_iff ⟨hwlt, hwnZ⟩).mp huN
          obtain ⟨p⟩ := hreach
          have hmem_of_adj : ∀ {a b}, W.compassGraph.adj.Adj a b → a ∈ W.compassVerts := fun h => by
            obtain ⟨_, e, he, hj⟩ := h
            rw [W.compassGraph_edge_mem_iff] at he
            obtain ⟨_, _, h1, h2⟩ := he
            rcases hj with ⟨h, _⟩ | ⟨_, h⟩
            · exact h ▸ h1
            · exact h ▸ h2
          cases p with
          | nil => exact hmem_of_adj hCw'u
          | cons h1 _ => exact hmem_of_adj h1
        -- Second: `omittedCompNbrs W.compassGraph PG.Z w ⊆ PG.D` (otherwise BOTH `u, v ∈ PG.B`, hence `(u, v) ∈ G0`!).
        have hsubD : omittedCompNbrs W.compassGraph PG.Z w ⊆ PG.D := by
          by_contra hnot
          rw [Finset.not_subset] at hnot
          obtain ⟨z, hzN, hznD⟩ := hnot
          have hzZ : z ∈ PG.Z := ((mem_omittedCompNbrs_iff ⟨hwlt, hwnZ⟩).mp hzN).1
          have huB : u ∈ PG.B := PG.hB_sep u huD z (Finset.mem_sdiff.mpr ⟨hzZ, hznD⟩)
            (setTorso_adj_iff_omitted.mpr ⟨fun h => hznD (h ▸ huD), hD_sub_Z huD, hzZ, Or.inr ⟨w, hwlt, hwnZ, huN, hzN⟩⟩)
          have hvB : v ∈ PG.B := PG.hB_sep v hvD z (Finset.mem_sdiff.mpr ⟨hzZ, hznD⟩)
            (setTorso_adj_iff_omitted.mpr ⟨fun h => hznD (h ▸ hvD), hD_sub_Z hvD, hzZ, Or.inr ⟨w, hwlt, hwnZ, hvN, hzN⟩⟩)
          exact hnotG0 ⟨Or.inr ⟨Finset.mem_union_left _ huB, Finset.mem_union_left _ hvB, hΓuv⟩,
            Finset.mem_union_left _ huD, Finset.mem_union_left _ hvD⟩
        have hwR : w ∈ Retained := (hRet_spec w).mpr ⟨hwlt, hwC, hwnZ, ⟨u, huN⟩, hsubD⟩
        refine ⟨mkFlap (compOf w), List.mem_map.mpr ⟨compOf w, (hcompList_mem _).mpr ⟨w, hwR, rfl⟩, rfl⟩, ?_, ?_⟩
        · change u ∈ (mkFlap (compOf w)).verts ∩ G0.verts; rw [hmkFlap_ports w hwR]; exact huN
        · change v ∈ (mkFlap (compOf w)).verts ∩ G0.verts; rw [hmkFlap_ports w hwR]; exact hvN
  let I : FlpszInstance :=
    { G := G_plus
      A := A
      t := t
      δ_star := δ_star
      A_card := hA_card
      A' := A'
      B' := B'
      Bstar := Bstar
      D := D_cflat
      sep := hsep
      Bstar_verts := rfl
      B'_adj_le := fun _ _ h => Or.inl h
      extra_in_C := fun u v hBs hnotB' => by
        rcases hBs with h | ⟨hu, hv, _⟩
        · exact absurd h hnotB'
        · exact ⟨(DG.hC_verts u).mpr hu, (DG.hC_verts v).mpr hv⟩
      sep_eq_C := fun v => (hsep_inter v).trans (DG.hC_verts v).symm
      norm := hnorm }
  refine ⟨I, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hG0_verts, ?_, ?_⟩
  · intro H hH
    rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
    rw [Finset.disjoint_left]
    intro v hvH hvFr
    rcases Finset.mem_union.mp hvH with hvK | hvP
    · exact Finset.disjoint_left.mp hRet_disj_Fr (hcompOf_sub w hvK) hvFr
    · rcases Finset.mem_biUnion.mp hvP with ⟨u, hu, hvu⟩
      rw [hcompOf_nbrs w hw u hu] at hvu
      exact Finset.disjoint_left.mp hDisj_D_Fr (((hRet_spec w).mp hw).2.2.2.2 hvu) hvFr
  · intro W_ws hW_sub ℓ v
    have hdisk_sub_D : W_ws.diskVerts ℓ ⊆ PG.D := fun x hx => by
      rcases (W_ws.mem_diskVerts_iff ℓ x).mp hx with ⟨_, _, hxfr⟩
      exact hW_sub (W_ws.frameVerts_sub_verts _ hxfr)
    rw [I.mem_diskExtVerts_iff W_ws ℓ v]
    constructor
    · rintro (hvD | ⟨H, hH, hports, hvH⟩)
      · exact Or.inl hvD
      · rcases List.mem_map.mp hH with ⟨K, hK, rfl⟩
        obtain ⟨w, hw, rfl⟩ := (hcompList_mem K).mp hK
        change (mkFlap (compOf w)).verts ∩ G0.verts ⊆ W_ws.diskVerts ℓ at hports
        rw [hmkFlap_ports w hw] at hports
        rcases Finset.mem_union.mp hvH with hvK | hvP
        · have hvR : v ∈ Retained := hcompOf_sub w hvK
          obtain ⟨hvlt, hvC, hvnZ, hvne, _⟩ := (hRet_spec v).mp hvR
          have hnbrs_eq : omittedCompNbrs W.compassGraph PG.Z v = omittedCompNbrs W.compassGraph PG.Z w :=
            hcompOf_nbrs w hw v hvK
          exact Or.inr ⟨hvlt, hvC, hvnZ, hvne, hnbrs_eq ▸ hports⟩
        · rcases Finset.mem_biUnion.mp hvP with ⟨u, hu, hvu⟩
          rw [hcompOf_nbrs w hw u hu] at hvu
          exact Or.inl (hports hvu)
    · rintro (hvD | ⟨hvlt, hvC, hvnZ, hvne, hsub_disk⟩)
      · exact Or.inl hvD
      · have hvR : v ∈ Retained := (hRet_spec v).mpr ⟨hvlt, hvC, hvnZ, hvne, hsub_disk.trans hdisk_sub_D⟩
        right
        refine ⟨mkFlap (compOf v), List.mem_map.mpr ⟨compOf v, (hcompList_mem _).mpr ⟨v, hvR, rfl⟩, rfl⟩, ?_, ?_⟩
        · change (mkFlap (compOf v)).verts ∩ G0.verts ⊆ W_ws.diskVerts ℓ
          rw [hmkFlap_ports v hvR]; exact hsub_disk
        · exact Finset.mem_union_left _ (hcompOf_self v hvR)

/-! ## Section 3: Deleting a vertex of a redundant stamp -/

private lemma one_le_flpszLambda (δ t : ℕ) :
    1 ≤ FlpszInstance.flpszLambda GraphMinor.GM22.hBound δ t :=
  le_trans (by decide : 1 ≤ 3) (le_trans (Nat.le_add_left 3 _) (le_max_right _ _))

private lemma one_le_flpszMu (δ t : ℕ) :
    1 ≤ FlpszInstance.flpszMu δ t :=
  Nat.le_add_left 1 _

private lemma up_noose_index_bounds {lam η μ q s : ℕ}
    (hlam : 1 ≤ lam) (hμ : 1 ≤ μ) (hs1 : 1 ≤ s) (hsub : s + μ - 1 ≤ q / lam)
    (heta : 2 * η + 3 ≤ lam) :
    lam * s - 1 < q ∧
    (lam * s - 1) + 1 < lam * s + (lam - 2 * η) ∧
    q - 1 - (lam * s - 1) < 2 * q ∧
    q - 1 - (lam * s - 1) ≤ q + (lam * s - 1) := by
  have h1 : lam * s ≤ q :=
    le_trans (Nat.mul_le_mul_left lam (by wr_omega : s ≤ q / lam)) (Nat.mul_div_le q lam)
  have h2 : 1 ≤ lam * s := Nat.mul_pos hlam hs1
  wr_omega

/-- Given ANY `μ`-redundancy stamp `s` of `(I, W_ws)` and ANY vertex `z` in an upper cell `(r', c')`
of `Frame[lam * s - 1]`, deleting `z` from `U_cur` preserves `folioOn F U_cur X d`.
Used directly by the Soundness proof of the apex-or-folio step's dynamic MSO₂ formula
(`FolioApexFormula.lean`). -/
public theorem folioOn_erase_of_redundantStamp {F : Graph} (hF : F.IsValid)
    {U_cur X Fresh : Finset ℕ} (hU : U_cur ⊆ Finset.range F.n) (hXU : X ⊆ U_cur)
    {d q lam η μ s z : ℕ} (I : FlpszInstance)
    (W_ws : Workspace I.D.plane (2 * q))
    (hq : q = FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t)
    (hlam : lam = FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t)
    (hη : η = FlpszInstance.flpszEta GraphMinor.GM22.hBound I.δ_star I.t)
    (hμ : μ = FlpszInstance.flpszMu I.δ_star I.t)
    (hIt1 : 1 ≤ I.t) (hIδ1 : 1 ≤ I.δ_star)
    (hX_le : X.card ≤ I.δ_star) (hD0_le : folioApexD0 X.card d ≤ I.δ_star)
    (hIroots : I.G.roots = X) (hIlab : I.G.label = id)
    (hIverts : I.G.graph.verts = U_cur ∪ Fresh)
    (hIadj : I.G.graph.adj = (rootedGraphOfInduced F hF U_cur X hU hXU).graph.adj)
    (hFresh_ge : ∀ x ∈ Fresh, F.n ≤ x)
    (hW_sub : W_ws.verts ⊆ U_cur \ X)
    (hIflaps_disj : ∀ H ∈ I.D.flaps, Disjoint H.verts Fresh)
    (hstamp : I.IsRedundantStamp W_ws lam η μ s)
    {r' c' : Fin (2 * q)}
    (hfr_rc : Workspace.inFrame q (lam * s - 1) r' c')
    (hside_rc : Workspace.frameSide q (lam * s - 1) r' c' = .up)
    (hz_cell : z ∈ W_ws.cell r' c') :
    folioOn F (U_cur.erase z) X d = folioOn F U_cur X d := by
  let F_r := rootedGraphOfInduced F hF U_cur X hU hXU
  have hFr_verts : F_r.graph.verts = U_cur := by
    ext v; simp [F_r, rootedGraphOfInduced, FinSimpleGraph.induce, FinSimpleGraph.ofGraph]
    exact fun hv => Finset.mem_range.mp (hU hv)
  let hlift_M : ∀ {H : RootedGraph}, RootedTopoMinor H F_r → RootedTopoMinor H I.G := fun M =>
    { phi := M.phi
      phi_maps := fun h hh => hIverts.symm ▸ Finset.mem_union_left _ (hFr_verts ▸ M.phi_maps h hh)
      phi_inj := M.phi_inj
      phi_roots := fun h hh => by
        obtain ⟨h1, h2⟩ := M.phi_roots h hh
        exact ⟨hIroots.symm ▸ h1, by rw [hIlab]; exact h2⟩
      varphi := fun u v hlt hadj =>
        (M.varphi u v hlt hadj).map ⟨id, fun h => hIadj.symm ▸ h⟩
      varphi_isPath := fun u v hlt hadj => by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        simpa using (M.varphi_isPath u v hlt hadj).support_nodup
      intern_avoid_branch := fun u v hlt hadj h hh => by
        have hsupp : ((M.varphi u v hlt hadj).map ⟨id, fun h' => hIadj.symm ▸ h'⟩).support =
            (M.varphi u v hlt hadj).support := by rw [SimpleGraph.Walk.support_map]; simp
        rw [hsupp]; exact M.intern_avoid_branch u v hlt hadj h hh
      intern_disjoint := fun u1 v1 h1 ha1 u2 v2 h2 ha2 hne x => by
        have h1s : ((M.varphi u1 v1 h1 ha1).map ⟨id, fun h' => hIadj.symm ▸ h'⟩).support =
            (M.varphi u1 v1 h1 ha1).support := by rw [SimpleGraph.Walk.support_map]; simp
        have h2s : ((M.varphi u2 v2 h2 ha2).map ⟨id, fun h' => hIadj.symm ▸ h'⟩).support =
            (M.varphi u2 v2 h2 ha2).support := by rw [SimpleGraph.Walk.support_map]; simp
        rw [h1s, h2s]; exact M.intern_disjoint u1 v1 h1 ha1 u2 v2 h2 ha2 hne x }
  have hlift_real_sub : ∀ {H : RootedGraph} (M : RootedTopoMinor H F_r),
      (hlift_M M).realization.verts ⊆ U_cur := by
    intro H M x hx
    rcases Finset.mem_union.mp hx with ht | he
    · rcases Finset.mem_image.mp ht with ⟨h, hh, rfl⟩
      exact hFr_verts ▸ M.phi_maps h hh
    · rcases Finset.mem_biUnion.mp he with ⟨p, _, hxp⟩
      let _ : DecidableRel H.graph.adj.Adj := Classical.decRel _
      split_ifs at hxp with hp
      · rw [List.mem_toFinset] at hxp
        have hsupp : ((M.varphi p.1 p.2 hp.1 hp.2).map ⟨id, fun h' => hIadj.symm ▸ h'⟩).support =
            (M.varphi p.1 p.2 hp.1 hp.2).support := by rw [SimpleGraph.Walk.support_map]; simp
        rw [hsupp] at hxp
        have hxF : x ∈ M.realization.verts := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(H.graph.adj_verts _ _ hp.2).1, (H.graph.adj_verts _ _ hp.2).2⟩, hp⟩,
            by rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact hxp⟩)
        exact hFr_verts ▸ M.realization_le.1 hxF
      · simp at hxp
  let S₁ : FolioSolution I := fun H hH =>
    @dite _ (Nonempty (RootedTopoMinor H F_r)) (Classical.propDecidable _)
      (fun hex => hlift_M hex.some) (fun _ => hH.2.some)
  have hlam1 : 1 ≤ lam := hlam.symm ▸ one_le_flpszLambda I.δ_star I.t
  have hμ1 : 1 ≤ μ := hμ.symm ▸ one_le_flpszMu I.δ_star I.t
  have hlam_eta : 2 * η + 3 ≤ lam := by
    rw [hlam, hη]; exact le_max_right _ _
  have ⟨_, ht₀_hi, _, _⟩ := up_noose_index_bounds hlam1 hμ1 hstamp.1 hstamp.2.1 hlam_eta
  obtain ⟨S, hS⟩ : ∃ S : FolioSolution I,
      ∀ H (hH : InDeltaFolio I.δ_star I.G H),
        (∀ x ∈ (S H hH).realization.verts,
          ∀ t, lam * s - 1 ≤ t → t + 1 < lam * s + (lam - 2 * η) →
            ∀ (r' c' : Fin (2 * q)),
              Workspace.inFrame q t r' c' →
              Workspace.frameSide q t r' c' = .up →
              x ∉ W_ws.cell r' c') ∧
        (∀ v ∈ H.graph.verts,
          (S₁ H hH).phi v ∉ I.extRegion W_ws.verts ∪ I.diskExtVerts W_ws (q - 1) →
          (S H hH).phi v = (S₁ H hH).phi v) ∧
        (∀ x ∈ (S H hH).realization.verts,
          x ∉ I.extRegion W_ws.verts ∪ I.diskExtVerts W_ws (q - 1) →
          x ∈ (S₁ H hH).realization.verts) ∧
        (∀ u w, (S H hH).realization.adj.Adj u w →
          u ∉ I.extRegion W_ws.verts ∪ I.diskExtVerts W_ws (q - 1) →
          w ∉ I.extRegion W_ws.verts ∪ I.diskExtVerts W_ws (q - 1) →
          (S₁ H hH).realization.adj.Adj u w) := by
    subst hq; subst hlam; subst hη; subst hμ
    exact I.lemma_13_4_folioApex MinorDecomp.proposition_9_2 W_ws hIt1 hIδ1
      (by rw [hIroots]; exact hX_le) hstamp S₁
  have hz_W : z ∈ W_ws.verts := W_ws.cell_sub_verts r' c' hz_cell
  have hz_UX : z ∈ U_cur \ X := hW_sub hz_W
  have hW_disj_Fr : Disjoint W_ws.verts Fresh := by
    rw [Finset.disjoint_left]; intro x hxW hxFr
    have h1 := Finset.mem_range.mp (hU (Finset.mem_sdiff.mp (hW_sub hxW)).1)
    have h2 := hFresh_ge x hxFr
    wr_omega
  have hreg_disj_Fr : Disjoint (I.extRegion W_ws.verts ∪ I.diskExtVerts W_ws (q - 1)) Fresh := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hxE hxFr
      rcases (I.mem_extRegion_iff W_ws.verts x).mp hxE with hxW | ⟨Fl, hFl, _, hxFl⟩
      · exact Finset.disjoint_left.mp hW_disj_Fr hxW hxFr
      · exact Finset.disjoint_left.mp (hIflaps_disj Fl hFl) hxFl hxFr
    · rw [Finset.disjoint_left]; intro x hxD hxFr
      rcases (I.mem_diskExtVerts_iff W_ws (q - 1) x).mp hxD with hxDk | ⟨Fl, hFl, _, hxFl⟩
      · rcases (W_ws.mem_diskVerts_iff (q - 1) x).mp hxDk with ⟨_, _, hxfr⟩
        exact Finset.disjoint_left.mp hW_disj_Fr (W_ws.frameVerts_sub_verts _ hxfr) hxFr
      · exact Finset.disjoint_left.mp (hIflaps_disj Fl hFl) hxFl hxFr
  apply folioOn_eq_of_rooted_delete hF hU hXU (Finset.mem_sdiff.mp hz_UX).2 hD0_le
  intro H _ _ hInF
  have hInI : InDeltaFolio I.δ_star I.G H := ⟨hInF.1, ⟨hlift_M hInF.2.some⟩⟩
  let M := S H hInI
  obtain ⟨havoid_up, _, hkeep_verts, _⟩ := hS H hInI
  have hz_not_M : z ∉ M.realization.verts := fun hzM =>
    havoid_up z hzM (lam * s - 1) le_rfl ht₀_hi r' c' hfr_rc hside_rc hz_cell
  have hM_sub_Uz : M.realization.verts ⊆ U_cur.erase z := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨fun hxz => hz_not_M (hxz ▸ hx), ?_⟩
    have hxG : x ∈ U_cur ∪ Fresh := hIverts ▸ M.realization_le.1 hx
    rcases Finset.mem_union.mp hxG with hxU | hxFr
    · exact hxU
    · exfalso
      have hx_notReg : x ∉ I.extRegion W_ws.verts ∪ I.diskExtVerts W_ws (q - 1) := fun h =>
        Finset.disjoint_left.mp hreg_disj_Fr h hxFr
      have hxS1 : x ∈ (S₁ H hInI).realization.verts := hkeep_verts x hx hx_notReg
      have hS1_eq : S₁ H hInI = hlift_M hInF.2.some := by
        dsimp only [S₁]
        cases Classical.propDecidable (Nonempty (RootedTopoMinor H F_r)) with
        | isTrue _ => rfl
        | isFalse h => exact absurd hInF.2 h
      rw [hS1_eq] at hxS1
      have hxU : x ∈ U_cur := hlift_real_sub hInF.2.some hxS1
      have h1 := Finset.mem_range.mp (hU hxU)
      have h2 := hFresh_ge x hxFr
      wr_omega
  let F_del := F_r.deleteVerts {z}
  have hFdel_verts : ∀ x, x ∈ F_del.graph.verts ↔ x ∈ U_cur.erase z := by
    intro x
    simp only [F_del, RootedGraph.deleteVerts, FinSimpleGraph.mem_deleteVerts_verts, hFr_verts,
      Finset.mem_singleton, Finset.mem_erase, and_comm]
  have hFdel_adj : ∀ a b, I.G.graph.adj.Adj a b → a ∈ U_cur.erase z → b ∈ U_cur.erase z →
      F_del.graph.adj.Adj a b := fun a b hab ha hb => by
    rw [hIadj] at hab
    refine ⟨hab, ?_, ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨hFr_verts.symm ▸ Finset.mem_of_mem_erase ha,
        by simp [Finset.ne_of_mem_erase ha]⟩
    · exact Finset.mem_sdiff.mpr ⟨hFr_verts.symm ▸ Finset.mem_of_mem_erase hb,
        by simp [Finset.ne_of_mem_erase hb]⟩
  have hwalk_in_Uz : ∀ (u v : ℕ) (hlt : u < v) (hadj : H.graph.adj.Adj u v),
      ∀ x ∈ (M.varphi u v hlt hadj).support, x ∈ U_cur.erase z := by
    intro u v hlt hadj x hx
    apply hM_sub_Uz
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v), ?_, ?_⟩)
    · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts u v hadj).1, (H.graph.adj_verts u v hadj).2⟩, hlt, hadj⟩
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, hadj⟩), List.mem_toFinset]; exact hx
  have hwalk_lift : ∀ {a b : ℕ} (w : I.G.graph.adj.Walk a b),
      (∀ x ∈ w.support, x ∈ U_cur.erase z) →
      { w' : F_del.graph.adj.Walk a b // w'.support = w.support } := by
    intro a b w
    induction w with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons p1 p2 _ h12 rest ih =>
      intro hsub
      have hp1 : p1 ∈ U_cur.erase z := hsub p1 (SimpleGraph.Walk.start_mem_support _)
      have hp2 : p2 ∈ U_cur.erase z := hsub p2 (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      obtain ⟨w', hw'⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      exact ⟨SimpleGraph.Walk.cons (hFdel_adj p1 p2 h12 hp1 hp2) w',
        by rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, hw']⟩
  exact ⟨{
    phi := M.phi
    phi_maps := fun h hh => (hFdel_verts _).mpr (hM_sub_Uz (Finset.mem_union_left _ (Finset.mem_image_of_mem M.phi hh)))
    phi_inj := M.phi_inj
    phi_roots := fun h hh => by
      obtain ⟨h1, h2⟩ := M.phi_roots h hh
      rw [hIroots] at h1
      rw [hIlab] at h2
      refine ⟨Finset.mem_sdiff.mpr ⟨h1, by simp [show M.phi h ≠ z from fun heq => (Finset.mem_sdiff.mp hz_UX).2 (heq ▸ h1)]⟩, h2⟩
    varphi := fun u v hlt hadj => (hwalk_lift (M.varphi u v hlt hadj) (hwalk_in_Uz u v hlt hadj)).1
    varphi_isPath := fun u v hlt hadj => by
      rw [SimpleGraph.Walk.isPath_def, (hwalk_lift (M.varphi u v hlt hadj) (hwalk_in_Uz u v hlt hadj)).2]
      exact (M.varphi_isPath u v hlt hadj).support_nodup
    intern_avoid_branch := fun u v hlt hadj h hh => by
      rw [(hwalk_lift (M.varphi u v hlt hadj) (hwalk_in_Uz u v hlt hadj)).2]
      exact M.intern_avoid_branch u v hlt hadj h hh
    intern_disjoint := fun u1 v1 h1 ha1 u2 v2 h2 ha2 hne x => by
      rw [(hwalk_lift (M.varphi u1 v1 h1 ha1) (hwalk_in_Uz u1 v1 h1 ha1)).2,
          (hwalk_lift (M.varphi u2 v2 h2 ha2) (hwalk_in_Uz u2 v2 h2 ha2)).2]
      exact M.intern_disjoint u1 v1 h1 ha1 u2 v2 h2 ha2 hne x }⟩

end MinorDecomp
