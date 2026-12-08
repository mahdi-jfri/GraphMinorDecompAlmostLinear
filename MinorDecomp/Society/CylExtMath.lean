module

public import MinorDecomp.Society.DiskBuildMath
public import MinorDecomp.Society.CylMath2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Two-hub exterior embedding and cylindrical rendition assembly for Lemma 8.1 (`Cylinder`)

This file formalizes the exterior planar embedding step at the end of **Lemma 8.1 (`Cylinder`)** of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version
of November 27, 2026):

1. `IsCylExtGraph T Ω_T A nExt vOld vNew H`: characterizes the simple two-hub exterior graph `H`
   on `nExt + 2` vertices (`0..nExt-1` indexing `V_ext = V(T) \ (W \ C)` via `vOld`/`vNew`,
   `nExt` as the outer hub adjacent to `Ω_T`, and `nExt + 1` as the inner hub adjacent to `C`).
2. `cylExtGraph_embedsIn`: from `A.IsValid T Ω_T d` (specifically `exteriorWithHub` sphere
   embeddability), `H.EmbedsIn 2 True`.
3. `cylExtGraph_filter_hubs`: filtering a spherical `Planarity.RotationSystem` `R_rot` containing
   `H` to edges with both endpoints `< nExt` produces a valid sphere `PosRot` `P_0` on `0..nExt-1`
   in which:
   - the outer boundary cycle `Ω_T` bounds a face `f_out` of length `|Ω_T|` (at `2 * d_out` or
     `2 * d_out + 1`);
   - for ANY such `f_out` walking `Ω_T`, the inner boundary cycle `C` bounds a **distinct** face
     `f_in` of length `|C|` (at `2 * d_in` or `2 * d_in + 1`) with
     `¬ P_0.toMap.SameFace f_out f_in`.
4. `cylOutputRendition` & `cylOutputRendition_valid`: expanding `P_0` via `diskFinalRot` with
   digons for exterior non-loop `T`-edges (`plan.cells2`) and buffer-isolated monogons for exterior
   `T`-loops (`plan.cells10`), and prepending the single vortex cell `c_H` at `center := 0` on face
   `diskOuterFlag P_0 nExt plan isEven_in d_in`, produces a valid cylindrical rendition of
   `⟨T, Ω_T⟩` of depth at most `d`.
-/

namespace MinorDecomp

open Planarity

/-! ## Section 1: The two-hub exterior planarity-test graph `IsCylExtGraph` -/

@[expose] public section

/-- Exterior vertex set `V(T) \ (W \ C)` of a `RimAnswer` `A` on `T`. -/
def cylExtVerts (T : Graph) (A : RimAnswer) : Finset ℕ :=
  Finset.range T.n \ (A.insideVerts.toFinset \ A.rim.toFinset)

/-- Exterior non-loop `T`-edge adjacency (edges `j < T.m` with `j ∉ E_H`). -/
def ExtEdgeAdj (T : Graph) (A : RimAnswer) (u v : ℕ) : Prop :=
  u ≠ v ∧ ∃ j : Fin T.m, j.1 ∉ A.insideEdges.toFinset ∧ Joins (T.edge j) u v

/-- Specification of the simple two-hub exterior planarity-test graph `H` on `nExt + 2` vertices:
* vertices `0, …, nExt - 1` biject with `V_ext = cylExtVerts T A` via `vOld` and `vNew`;
* vertex `nExt` is the outer hub adjacent to `{vNew ω | ω ∈ Ω_T}`;
* vertex `nExt + 1` is the inner hub adjacent to `{vNew c | c ∈ A.rim}`;
* two vertices `i, j < nExt` are adjacent iff `(vOld i, vOld j)` are joined by an exterior `T`-edge
  or are consecutive along `Ω_T`. -/
def IsCylExtGraph (T : Graph) (Ω_T : List ℕ) (A : RimAnswer)
    (nExt : ℕ) (vOld vNew : ℕ → ℕ) (H : Graph) : Prop :=
  H.IsSimple ∧
  H.n = nExt + 2 ∧
  (∀ i < nExt, vOld i ∈ cylExtVerts T A) ∧
  (∀ i < nExt, vNew (vOld i) = i) ∧
  (∀ v ∈ cylExtVerts T A, vNew v < nExt ∧ vOld (vNew v) = v) ∧
  ∀ i j : ℕ, H.adj.Adj i j ↔
    (i < nExt ∧ j < nExt ∧
      (ExtEdgeAdj T A (vOld i) (vOld j) ∨ ConsecutiveOnSites Ω_T (vOld i) (vOld j))) ∨
    (i = nExt ∧ j < nExt ∧ vOld j ∈ Ω_T) ∨
    (j = nExt ∧ i < nExt ∧ vOld i ∈ Ω_T) ∨
    (i = nExt + 1 ∧ j < nExt ∧ vOld j ∈ A.rim) ∨
    (j = nExt + 1 ∧ i < nExt ∧ vOld i ∈ A.rim)

/-- Final cylindrical `Rendition` built from `P_0`, `plan`, `(isEven_out, d_out)`,
`(isEven_in, d_in)`, and `A : RimAnswer`: `c_H` is placed at index `0` (`center := 0`) on face
`diskOuterFlag P_0 nExt plan isEven_in d_in`, followed by `diskOutputCells P_0 nExt plan`. -/
def cylOutputRendition (nExt : ℕ) (vOld : ℕ → ℕ) (P_0 : PosRot)
    (plan : DiskExpansionPlan) (isEven_out : Bool) (d_out : ℕ)
    (isEven_in : Bool) (d_in : ℕ) (A : RimAnswer) : Rendition where
  map := (diskFinalRot P_0 nExt plan).toNodeMap (fun u => if u < nExt then some (vOld u) else none)
  outer := diskOuterFlag P_0 nExt plan isEven_out d_out
  cells := { ports := A.rim, verts := A.insideVerts, edges := A.insideEdges,
             face := diskOuterFlag P_0 nExt plan isEven_in d_in } ::
           diskOutputCells P_0 nExt plan
  center := 0

end

/-! ## Section 2: Sphere embeddability of `H` -/

private lemma extEdgeAdj_symm {T : Graph} {A : RimAnswer} {u v : ℕ}
    (h : ExtEdgeAdj T A u v) : ExtEdgeAdj T A v u := by
  obtain ⟨hne, j, hj, hjoin⟩ := h
  exact ⟨hne.symm, j, hj, hjoin.symm⟩

private lemma consecutiveOnSites_of_rim {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hΩ4 : 4 ≤ Ω_T.length) (hA : A.IsValid T Ω_T d) {k : Fin A.rim.length} :
    ExtEdgeAdj T A A.rim[k] (A.rim[(k.1 + 1) % A.rim.length]'(Nat.mod_lt _ (Fin.pos k))) ∨
    ConsecutiveOnSites Ω_T A.rim[k] (A.rim[(k.1 + 1) % A.rim.length]'(Nat.mod_lt _ (Fin.pos k))) := by
  obtain ⟨_, _, hCyc, _, _, _, _, _, _, hDisj, _, _, _, _⟩ := hA
  obtain ⟨h1, h2, hjoin⟩ := hCyc.2.2.2.2.2 k
  have h4C := hCyc.1
  have hne : A.rim[k] ≠ A.rim[(k.1 + 1) % A.rim.length]'(Nat.mod_lt _ (by wr_omega)) := by
    intro hEq
    have hidx := (List.Nodup.getElem_inj_iff hCyc.2.1).mp hEq
    have hk := k.2
    by_cases hlast : k.1 + 1 < A.rim.length
    · rw [Nat.mod_eq_of_lt hlast] at hidx; wr_omega
    · have : k.1 + 1 = A.rim.length := by wr_omega
      rw [this, Nat.mod_self] at hidx; wr_omega
  let e := A.rimEdges.getD k.1 0
  have he_mem : e ∈ A.rimEdges.toFinset := by
    rw [List.mem_toFinset]
    have hlen : k.1 < A.rimEdges.length := by rw [hCyc.2.2.2.1]; exact k.2
    dsimp [e]; rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
  by_cases hlt : e < T.m
  · left
    refine ⟨hne, ⟨e, hlt⟩, fun h => Finset.disjoint_left.mp hDisj h he_mem, ?_⟩
    have hfin : (⟨e, h1⟩ : Fin (rimAugGraph T Ω_T).m) = ⟨e, by rw [rimAugGraph_m]; wr_omega⟩ := rfl
    rw [hfin, rimAugGraph_edge_orig hlt] at hjoin
    exact hjoin
  · right
    let idx := e - T.m
    have hidx : idx < Ω_T.length := by dsimp [idx, e] at *; wr_omega
    have hfin : (⟨e, h1⟩ : Fin (rimAugGraph T Ω_T).m) =
        ⟨T.m + idx, by rw [rimAugGraph_m]; wr_omega⟩ := Fin.ext (by dsimp [idx]; wr_omega)
    rw [hfin, rimAugGraph_edge_flagged hidx] at hjoin
    exact ⟨⟨idx, hidx⟩, hjoin.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h2.symm, h1.symm⟩)⟩

public section

/-- If `A` is a valid `RimAnswer` for `(T, Ω_T, d)` and `H` satisfies `IsCylExtGraph`, then
`H` embeds in the sphere. -/
theorem cylExtGraph_embedsIn {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω_T).IsValid) (hΩ4 : 4 ≤ Ω_T.length) (hA : A.IsValid T Ω_T d)
    {nExt : ℕ} {vOld vNew : ℕ → ℕ} {H : Graph}
    (hH : IsCylExtGraph T Ω_T A nExt vOld vNew H) :
    H.EmbedsIn 2 True := by
  classical
  obtain ⟨_, _, hCyc, hClt, _, hWlt, hCW, hWoff, hEH_in, _, _, _, _, hExt⟩ := hA
  let E_ext := exteriorWithHub T Ω_T (Finset.range (T.n + 1)) A.rim A.insideVerts.toFinset A.insideEdges.toFinset
  have hE_n : E_ext.n = T.n + 2 := by simp [E_ext, exteriorWithHub, freshHub]
  have hE_valid : E_ext.IsValid := by
    intro e he
    simp only [E_ext, exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange,
      true_and, List.mem_map] at he
    rcases he with ⟨j, hj⟩ | ⟨c, hc, rfl⟩
    · split_ifs at hj
      injection hj with hj; subst hj
      have hlt := rimAugGraph_isValid hS _ (List.getElem_mem j.2)
      rw [hE_n]; simp only [Graph.edge, rimAugGraph_n] at hlt ⊢; wr_omega
    · rw [hE_n]; have := hClt c hc; simp only [freshHub]; wr_omega
  rw [rimAugGraph_n] at hExt
  rw [embedsIn_sphere_iff_adj_nodeMap hE_valid] at hExt
  rw [embedsIn_sphere_iff_adj_nodeMap hH.1.1]
  obtain ⟨M, hMv, hMχ, hMN, hMAdj⟩ := hExt
  -- Map vertex labels of `M` back to `{0, …, nExt + 1}`!
  let relab : Option ℕ → Option ℕ := fun o =>
    match o with
    | none => none
    | some v =>
      if v ∈ cylExtVerts T A then some (vNew v)
      else if v = T.n then some nExt
      else if v = T.n + 1 then some (nExt + 1)
      else none
  let M' : NodeMap := { M with lab := fun z => relab (M.lab z) }
  have hM'_val : M'.IsValid := by
    refine ⟨hMv.1, fun z => ?_, fun u v c hu hv => ?_⟩
    · dsimp only [M']; rw [(hMv.2.1 z).1, (hMv.2.1 z).2]; exact ⟨rfl, rfl⟩
    · dsimp only [M', relab] at hu hv
      cases h1 : M.lab u with
      | none => simp [h1] at hu
      | some a =>
        cases h2 : M.lab v with
        | none => simp [h2] at hv
        | some b =>
          simp only [h1] at hu; simp only [h2] at hv
          have hab : a = b := by
            by_cases ha : a ∈ cylExtVerts T A <;> by_cases hb : b ∈ cylExtVerts T A
            · simp only [ha, ↓reduceIte, Option.some.injEq] at hu
              simp only [hb, ↓reduceIte, Option.some.injEq] at hv
              rw [← (hH.2.2.2.2.1 a ha).2, ← (hH.2.2.2.2.1 b hb).2, hu, hv]
            · simp only [ha, ↓reduceIte, Option.some.injEq] at hu
              simp only [hb, ↓reduceIte] at hv
              have ha_lt := (hH.2.2.2.2.1 a ha).1
              split_ifs at hv <;> (try cases hv) <;> wr_omega
            · simp only [ha, ↓reduceIte] at hu
              simp only [hb, ↓reduceIte, Option.some.injEq] at hv
              have hb_lt := (hH.2.2.2.2.1 b hb).1
              split_ifs at hu <;> (try cases hu) <;> wr_omega
            · simp only [ha, ↓reduceIte] at hu
              simp only [hb, ↓reduceIte] at hv
              split_ifs at hu <;> split_ifs at hv <;> (try cases hu) <;> (try cases hv) <;> wr_omega
          subst hab
          exact hMv.2.2 u v a h1 h2
  have hrelab_vOld : ∀ i < nExt, relab (some (vOld i)) = some i := fun i hi => by
    have hmem := hH.2.2.1 i hi
    simp only [relab, hmem, ↓reduceIte, hH.2.2.2.1 i hi]
  have hrelab_out : relab (some T.n) = some nExt := by
    have hnot : T.n ∉ cylExtVerts T A := fun h => by
      have := Finset.mem_range.mp (Finset.mem_sdiff.mp h).1; wr_omega
    simp only [relab, hnot, ↓reduceIte]
  have hrelab_in : relab (some (T.n + 1)) = some (nExt + 1) := by
    have hnot : T.n + 1 ∉ cylExtVerts T A := fun h => by
      have := Finset.mem_range.mp (Finset.mem_sdiff.mp h).1; wr_omega
    simp only [relab, hnot, ↓reduceIte, show T.n + 1 ≠ T.n by wr_omega]
  have htoE : ∀ i < nExt + 2, ∃ x < E_ext.n, relab (some x) = some i := fun i hi => by
    by_cases h1 : i < nExt
    · exact ⟨vOld i, by rw [hE_n]; have := Finset.mem_range.mp (Finset.mem_sdiff.mp (hH.2.2.1 i h1)).1; wr_omega,
        hrelab_vOld i h1⟩
    · by_cases h2 : i = nExt
      · exact ⟨T.n, by rw [hE_n]; wr_omega, h2 ▸ hrelab_out⟩
      · have h3 : i = nExt + 1 := by wr_omega
        exact ⟨T.n + 1, by rw [hE_n]; wr_omega, h3 ▸ hrelab_in⟩
  refine ⟨M', hM'_val, hMχ, fun u hu => ?_, fun u v huv => ?_⟩
  · rw [hH.2.1] at hu
    obtain ⟨x, hx, hrx⟩ := htoE u hu
    obtain ⟨z, hz⟩ := hMN x hx
    exact ⟨z, by dsimp [M']; rw [hz, hrx]⟩
  · -- Map `H.adj.Adj u v` to `E_ext.adj.Adj x y`, then pull back the flag `z`!
    have hE_adj_aux : ∀ x y : ℕ, x ∈ cylExtVerts T A → y ∈ cylExtVerts T A →
        (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y) → E_ext.adj.Adj x y := by
      intro x y hx hy h
      have hx' : x ∈ Finset.range (T.n + 1) \ (A.insideVerts.toFinset \ A.rim.toFinset) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1; wr_omega),
          (Finset.mem_sdiff.mp hx).2⟩
      have hy' : y ∈ Finset.range (T.n + 1) \ (A.insideVerts.toFinset \ A.rim.toFinset) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_sdiff.mp hy).1; wr_omega),
          (Finset.mem_sdiff.mp hy).2⟩
      rcases h with ⟨hne, j, hj_not, hjoin⟩ | ⟨i, hjoin⟩
      · refine ⟨hne, T.edge j, ?_, hjoin⟩
        simp only [E_ext, exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
        left; refine ⟨⟨j.1, by rw [rimAugGraph_m]; wr_omega⟩, ?_⟩
        rw [rimAugGraph_edge_orig j.2]
        have h12 : (T.edge j).1 ∈ Finset.range (T.n + 1) \ (A.insideVerts.toFinset \ A.rim.toFinset) ∧
            (T.edge j).2 ∈ Finset.range (T.n + 1) \ (A.insideVerts.toFinset \ A.rim.toFinset) := by
          rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨h1 ▸ hx', h2 ▸ hy'⟩; exact ⟨h1 ▸ hy', h2 ▸ hx'⟩]
        simp [hj_not, h12.1, h12.2]
      · have hne : x ≠ y := by
          have hi := i.2
          have hne_i : Ω_T[i] ≠ Ω_T[(i.1 + 1) % Ω_T.length]'(Nat.mod_lt _ (by wr_omega)) := fun hEq => by
            have hidx := (List.Nodup.getElem_inj_iff hS.2.1).mp hEq
            by_cases hl : i.1 + 1 < Ω_T.length
            · rw [Nat.mod_eq_of_lt hl] at hidx; wr_omega
            · have : i.1 + 1 = Ω_T.length := by wr_omega
              rw [this, Nat.mod_self] at hidx; wr_omega
          rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne_i
          · exact hne_i.symm
        have hjoin' : Joins (Ω_T[i], Ω_T[(i.1 + 1) % Ω_T.length]'(Nat.mod_lt _ (by wr_omega))) x y := by
          rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        refine ⟨hne, (Ω_T[i], Ω_T[(i.1 + 1) % Ω_T.length]'(Nat.mod_lt _ (by wr_omega))), ?_, hjoin'⟩
        simp only [E_ext, exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
        left; refine ⟨⟨T.m + i.1, by rw [rimAugGraph_m]; wr_omega⟩, ?_⟩
        rw [rimAugGraph_edge_flagged i.2]
        have hnot_EH : T.m + i.1 ∉ A.insideEdges.toFinset := fun h => by
          obtain ⟨hlt, _, _⟩ := hEH_in _ h; wr_omega
        have h12 : Ω_T[i.1]'i.2 ∈ Finset.range (T.n + 1) \ (A.insideVerts.toFinset \ A.rim.toFinset) ∧
            Ω_T[(i.1 + 1) % Ω_T.length]'(Nat.mod_lt _ (by wr_omega)) ∈
              Finset.range (T.n + 1) \ (A.insideVerts.toFinset \ A.rim.toFinset) := by
          rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hx', hy'⟩
          · exact ⟨hy', hx'⟩
        simp only [hnot_EH, not_false_eq_true, h12.1, h12.2, and_self, ↓reduceIte]; rfl
    have hE_out : ∀ x, x ∈ cylExtVerts T A → x ∈ Ω_T → E_ext.adj.Adj T.n x := fun x hx hxΩ => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxΩ
      have hx_lt : Ω_T[i] < T.n := hS.2.2 _ (List.getElem_mem hi)
      refine ⟨by wr_omega, (T.n, Ω_T[i]), ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp only [E_ext, exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
      left; refine ⟨⟨T.m + Ω_T.length + i, by rw [rimAugGraph_m]; wr_omega⟩, ?_⟩
      rw [rimAugGraph_edge_hub hi]
      have hnot_EH : T.m + Ω_T.length + i ∉ A.insideEdges.toFinset := fun h => by
        obtain ⟨hlt, _, _⟩ := hEH_in _ h; wr_omega
      have hTn_in : T.n ∈ Finset.range (T.n + 1) \ (A.insideVerts.toFinset \ A.rim.toFinset) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by wr_omega), fun h => by
          have := hWlt T.n (Finset.mem_sdiff.mp h).1; wr_omega⟩
      have hx' : Ω_T[i] ∈ Finset.range (T.n + 1) \ (A.insideVerts.toFinset \ A.rim.toFinset) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by wr_omega), (Finset.mem_sdiff.mp hx).2⟩
      simp only [hnot_EH, not_false_eq_true, hTn_in, hx', and_self, ↓reduceIte]
    have hE_in : ∀ c, c ∈ A.rim → E_ext.adj.Adj (T.n + 1) c := fun c hc => by
      have hclt := hClt c hc
      refine ⟨by wr_omega, (T.n + 1, c), ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp only [E_ext, exteriorWithHub, freshHub, List.mem_append, List.mem_map]
      right; exact ⟨c, hc, rfl⟩
    rcases (hH.2.2.2.2.2 u v).mp huv with
        ⟨hu, hv, hadj⟩ | ⟨rfl, hv, hvΩ⟩ | ⟨rfl, hu, huΩ⟩ | ⟨rfl, hv, hvC⟩ | ⟨rfl, hu, huC⟩
    · obtain ⟨z, h1, h2⟩ := hMAdj _ _ (hE_adj_aux _ _ (hH.2.2.1 u hu) (hH.2.2.1 v hv) hadj)
      exact ⟨z, by dsimp [M']; rw [h1, hrelab_vOld u hu], by dsimp [M']; rw [h2, hrelab_vOld v hv]⟩
    · obtain ⟨z, h1, h2⟩ := hMAdj _ _ (hE_out _ (hH.2.2.1 v hv) hvΩ)
      exact ⟨z, by dsimp [M']; rw [h1, hrelab_out], by dsimp [M']; rw [h2, hrelab_vOld v hv]⟩
    · obtain ⟨z, h1, h2⟩ := hMAdj _ _ (hE_out _ (hH.2.2.1 u hu) huΩ).symm
      exact ⟨z, by dsimp [M']; rw [h1, hrelab_vOld u hu], by dsimp [M']; rw [h2, hrelab_out]⟩
    · obtain ⟨z, h1, h2⟩ := hMAdj _ _ (hE_in _ hvC)
      exact ⟨z, by dsimp [M']; rw [h1, hrelab_in], by dsimp [M']; rw [h2, hrelab_vOld v hv]⟩
    · obtain ⟨z, h1, h2⟩ := hMAdj _ _ (hE_in _ huC).symm
      exact ⟨z, by dsimp [M']; rw [h1, hrelab_vOld u hu], by dsimp [M']; rw [h2, hrelab_in]⟩

end

/-! ## Section 3: Hub filtering and disjoint outer/inner boundary cycle faces -/

/-- Helper: in any graph `H` satisfying `IsCylExtGraph` with `FourNeighbourOff T Ω_T`, deleting any
2 vertices `T_del` of `V_ext` and either hub leaves all remaining vertices of `V_ext \ T_del` able
to reach `Ω_T \ T_del` in `H - (T_del ∪ {h_out})` (if `keepIn = true`) or in
`H - (T_del ∪ {h_in})` (if `keepIn = false`, provided `C \ T_del` is connected in `P_0 - T_del`). -/
private theorem cylExt_avoid_reach_omega {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (_hS : (Society.mk T Ω_T).IsValid) (h4n : FourNeighbourOff T Ω_T) (hA : A.IsValid T Ω_T d)
    {T_del : Finset ℕ} (hT_card : T_del.card ≤ 2)
    (hC_conn_in_adj : ∀ a b : ℕ, a ∈ A.rim → b ∈ A.rim → a ∉ T_del → b ∉ T_del →
      ∃ _ : (SimpleGraph.fromRel (fun x y =>
          x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
          (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a b, True)
    {v : ℕ} (hv : v ∈ cylExtVerts T A) (hvT : v ∉ T_del) :
    ∃ (ω : ℕ) (_ : (SimpleGraph.fromRel (fun x y =>
        x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
        (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk v ω),
      ω ∈ Ω_T ∧ ω ∉ T_del := by
  classical
  let G_surv := SimpleGraph.fromRel (fun x y =>
    x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
    (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))
  let U : Finset ℕ := (cylExtVerts T A).filter fun x => x ∉ T_del ∧ G_surv.Reachable v x
  have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hv, hvT, SimpleGraph.Reachable.refl v⟩
  by_contra hnone
  push Not at hnone
  have hU_disj_Ω : Disjoint U Ω_T.toFinset := by
    rw [Finset.disjoint_left]; intro ω hωU hωΩ
    obtain ⟨_, hωT, ⟨w⟩⟩ := Finset.mem_filter.mp hωU
    exact hωT (hnone ω w (List.mem_toFinset.mp hωΩ))
  -- Case split on whether `U` intersects `C = A.rim`!
  by_cases hUC : (U ∩ A.rim.toFinset).Nonempty
  · -- `U` meets `C \ T_del`, hence contains ALL of `C \ T_del`!
    obtain ⟨c0, hc0⟩ := hUC
    obtain ⟨hc0U, hc0C⟩ := Finset.mem_inter.mp hc0
    have hC_sub_U : ∀ c ∈ A.rim, c ∉ T_del → c ∈ U := by
      intro c hc hcT
      obtain ⟨_, hc0T, hr0⟩ := Finset.mem_filter.mp hc0U
      obtain ⟨w, _⟩ := hC_conn_in_adj c0 c (List.mem_toFinset.mp hc0C) hc hc0T hcT
      have hc_ext : c ∈ cylExtVerts T A := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hA.2.2.2.1 c hc), fun h => ?_⟩
        exact (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hc)
      exact Finset.mem_filter.mpr ⟨hc_ext, hcT, hr0.trans ⟨w⟩⟩
    let U_full : Finset ℕ := U ∪ (A.insideVerts.toFinset \ A.rim.toFinset)
    have hUf_ne : U_full.Nonempty := ⟨v, Finset.mem_union_left _ hvU⟩
    have hUf_sub : U_full ⊆ Finset.range T.n \ Ω_T.toFinset := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxU | hxWC
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hxU).1).1,
          Finset.disjoint_left.mp hU_disj_Ω hxU⟩
      · obtain ⟨hxW, hxnotC⟩ := Finset.mem_sdiff.mp hxWC
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hA.2.2.2.2.2.1 x hxW),
          fun hΩ => hA.2.2.2.2.2.2.2.1 x hxW (fun h => hxnotC (List.mem_toFinset.mpr h))
            (List.mem_toFinset.mp hΩ)⟩
    have hNbr_sub : T.openNbr U_full ⊆ T_del := by
      intro y hy
      obtain ⟨hy_lt, hy_notUf, x, hxUf, hxy⟩ := Graph.mem_openNbr.mp hy
      by_contra hyT
      obtain ⟨hne, e, he_mem, hjoin⟩ := hxy
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp he_mem
      have hj_join : Joins (T.edge ⟨j, hj⟩) x y := by rwa [show T.edge ⟨j, hj⟩ = e from hget]
      by_cases hjE : j ∈ A.insideEdges.toFinset
      · -- Both endpoints `x, y` lie in `W = (W \ C) ∪ C`, so `y ∈ (W \ C) ∪ (C \ T_del) ⊆ U_full`!
        obtain ⟨_, h1, h2⟩ := hA.2.2.2.2.2.2.2.2.1 j hjE
        have hyW : y ∈ A.insideVerts.toFinset := by
          rcases hj_join with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
        by_cases hyC : y ∈ A.rim.toFinset
        · exact hy_notUf (Finset.mem_union_left _ (hC_sub_U y (List.mem_toFinset.mp hyC) hyT))
        · exact hy_notUf (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyW, hyC⟩))
      · -- `j ∉ E_H`: neither endpoint can be in `W \ C` (by `hWinc`), so `x, y ∈ V_ext` and `x ∈ U`!
        have hnotWC : ∀ z, z = (T.edge ⟨j, hj⟩).1 ∨ z = (T.edge ⟨j, hj⟩).2 →
            z ∉ A.insideVerts.toFinset \ A.rim.toFinset := by
          intro z hz hWC
          obtain ⟨hzW, hznotC⟩ := Finset.mem_sdiff.mp hWC
          apply hjE
          apply hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
          rcases hz with rfl | rfl
          · exact Or.inl ⟨hzW, fun h => hznotC (List.mem_toFinset.mpr h)⟩
          · exact Or.inr ⟨hzW, fun h => hznotC (List.mem_toFinset.mpr h)⟩
        have hx_notWC : x ∉ A.insideVerts.toFinset \ A.rim.toFinset :=
          hnotWC x (by rcases hj_join with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1.symm; exact Or.inr h2.symm])
        have hy_notWC : y ∉ A.insideVerts.toFinset \ A.rim.toFinset :=
          hnotWC y (by rcases hj_join with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2.symm; exact Or.inl h1.symm])
        have hxU : x ∈ U := (Finset.mem_union.mp hxUf).resolve_right hx_notWC
        have hy_ext : y ∈ cylExtVerts T A := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hy_lt, hy_notWC⟩
        obtain ⟨hx_ext, hxT, hrx⟩ := Finset.mem_filter.mp hxU
        have hadj_surv : G_surv.Adj x y :=
          (SimpleGraph.fromRel_adj ..).mpr ⟨hne, Or.inl ⟨hx_ext, hy_ext, hxT, hyT, Or.inl ⟨hne, ⟨j, hj⟩, hjE, hj_join⟩⟩⟩
        exact hy_notUf (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy_ext, hyT, hrx.trans hadj_surv.reachable⟩))
    have h4 := h4n U_full hUf_ne hUf_sub
    have hle := le_trans (Finset.card_le_card hNbr_sub) hT_card
    wr_omega
  · -- `U` is disjoint from `C`: then `U ⊆ V(T) \ W \ Ω_T`!
    have hU_sub : U ⊆ Finset.range T.n \ Ω_T.toFinset := fun x hx =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1,
        Finset.disjoint_left.mp hU_disj_Ω hx⟩
    have hNbr_sub : T.openNbr U ⊆ T_del := by
      intro y hy
      obtain ⟨hy_lt, hy_notU, x, hxU, hxy⟩ := Graph.mem_openNbr.mp hy
      by_contra hyT
      obtain ⟨hne, e, he_mem, hjoin⟩ := hxy
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp he_mem
      have hj_join : Joins (T.edge ⟨j, hj⟩) x y := by rwa [show T.edge ⟨j, hj⟩ = e from hget]
      obtain ⟨hx_ext, hxT, hrx⟩ := Finset.mem_filter.mp hxU
      have hx_notW : x ∉ A.insideVerts.toFinset := by
        intro hxW
        by_cases hxC : x ∈ A.rim.toFinset
        · exact hUC ⟨x, Finset.mem_inter.mpr ⟨hxU, hxC⟩⟩
        · exact (Finset.mem_sdiff.mp hx_ext).2 (Finset.mem_sdiff.mpr ⟨hxW, hxC⟩)
      have hj_notE : j ∉ A.insideEdges.toFinset := fun hjE => by
        obtain ⟨_, h1, h2⟩ := hA.2.2.2.2.2.2.2.2.1 j hjE
        rcases hj_join with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact hx_notW (h1' ▸ h1)
        · exact hx_notW (h2' ▸ h2)
      have hy_notWC : y ∉ A.insideVerts.toFinset \ A.rim.toFinset := by
        intro hyWC; obtain ⟨hyW, hynotC⟩ := Finset.mem_sdiff.mp hyWC
        apply hj_notE; apply hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
        rcases hj_join with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact Or.inr ⟨h2'.symm ▸ hyW, fun h => hynotC (List.mem_toFinset.mpr (h2' ▸ h))⟩
        · exact Or.inl ⟨h1'.symm ▸ hyW, fun h => hynotC (List.mem_toFinset.mpr (h1' ▸ h))⟩
      have hy_ext : y ∈ cylExtVerts T A := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hy_lt, hy_notWC⟩
      have hadj_surv : G_surv.Adj x y :=
        (SimpleGraph.fromRel_adj ..).mpr ⟨hne, Or.inl ⟨hx_ext, hy_ext, hxT, hyT, Or.inl ⟨hne, ⟨j, hj⟩, hj_notE, hj_join⟩⟩⟩
      exact hy_notU (Finset.mem_filter.mpr ⟨hy_ext, hyT, hrx.trans hadj_surv.reachable⟩)
    have h4 := h4n U ⟨v, hvU⟩ hU_sub
    have hle := le_trans (Finset.card_le_card hNbr_sub) hT_card
    wr_omega

/-- Generic `nextInList` skip-1 lemma for `List.filterMap` (mirroring `DiskTestMath.lean`). -/
private theorem nextInList_filterMap_skip1 (l : List ℕ) (f : ℕ → Option ℕ)
    (a s b a' b' : ℕ) (hl : l.Nodup) (hfinj : ∀ x y c, f x = some c → f y = some c → x = y)
    (ha : a ∈ l) (hns : nextInList l a = s) (hnb : nextInList l s = b)
    (hfa : f a = some a') (hfs : f s = none) (hfb : f b = some b') :
    nextInList (l.filterMap f) a' = b' := by
  have hnd_fm : (l.filterMap f).Nodup := by
    clear ha hns hnb hfa hfs hfb
    induction l with
    | nil => simp
    | cons x t ih =>
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp hl
      simp only [List.filterMap_cons]
      cases hfx : f x with
      | none => exact ih ht
      | some cx =>
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih ht⟩
        obtain ⟨y, hyt, hfy⟩ := List.mem_filterMap.mp hmem
        exact hx ((hfinj x y cx hfx hfy) ▸ hyt)
  obtain ⟨ia, hia, hget_a⟩ := List.mem_iff_getElem.mp ha
  have hLpos : 0 < l.length := by wr_omega
  have hidx_a : l.idxOf? a = some ia := by
    rw [List.idxOf?_eq_some_iff]
    exact ⟨hia, hget_a, fun j hj hEq => absurd ((List.Nodup.getElem_inj_iff hl).mp (hEq.trans hget_a.symm)) (by wr_omega)⟩
  have hs_get : l[(ia + 1) % l.length]'(Nat.mod_lt _ hLpos) = s := by
    unfold nextInList at hns; rw [hidx_a] at hns; dsimp only at hns
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos)] at hns; exact hns
  wr_set is := (ia + 1) % l.length
  have his : is < l.length := Nat.mod_lt _ hLpos
  have hidx_s : l.idxOf? s = some is := by
    rw [List.idxOf?_eq_some_iff]
    exact ⟨his, hs_get, fun j hj hEq => absurd ((List.Nodup.getElem_inj_iff hl).mp (hEq.trans hs_get.symm)) (by wr_omega)⟩
  have hb_get : l[(is + 1) % l.length]'(Nat.mod_lt _ hLpos) = b := by
    unfold nextInList at hnb; rw [hidx_s] at hnb; dsimp only at hnb
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos)] at hnb; exact hnb
  have has : a ≠ s := fun h => by rw [h, hfs] at hfa; cases hfa
  have hsb : s ≠ b := fun h => by rw [← h, hfs] at hfb; cases hfb
  have hlen_ge2 : 2 ≤ l.length := by
    by_contra hlt; have hl1 : l.length = 1 := by wr_omega
    have hia0 : ia = 0 := by wr_omega
    have hs0 : l[0]'(by wr_omega) = s := by simpa [hia0, hl1] using hs_get
    have ha0 : l[0]'(by wr_omega) = a := by simpa [hia0] using hget_a
    exact has (ha0.symm.trans hs0)
  by_cases hl2 : l.length = 2
  · -- `l = [a, s]` or `l = [s, a]`: then `b = a`, `a' = b'`, and `l.filterMap f = [a']`!
    have hmod2 : (is + 1) % l.length = ia := by dsimp [is]; rw [hl2] at hia ⊢; wr_omega
    have hba : b = a := hb_get.symm.trans (by
      have : l[(is + 1) % l.length]'(Nat.mod_lt _ hLpos) = l[ia]'hia := by congr 1
      exact this.trans hget_a)
    have hab' : a' = b' := Option.some.inj (hfa.symm.trans (hba ▸ hfb))
    have hia01 : ia = 0 ∨ ia = 1 := by wr_omega
    rcases hia01 with hia0 | hia1
    · have hl_eq : l = [a, s] := List.ext_getElem (by simp [hl2]) fun j hj1 _ => by
        cases j with
        | zero => simpa [hia0] using hget_a
        | succ j =>
          have hj0 : j = 0 := by wr_omega
          subst hj0; simpa [hia0, hl2] using hs_get
      rw [hl_eq]; simp [hfa, hfs, nextInList, hab']
    · have hl_eq : l = [s, a] := List.ext_getElem (by simp [hl2]) fun j hj1 _ => by
        cases j with
        | zero => simpa [hia1, hl2] using hs_get
        | succ j =>
          have hj0 : j = 0 := by wr_omega
          subst hj0; simpa [hia1] using hget_a
      rw [hl_eq]; simp [hfa, hfs, nextInList, hab']
  · -- `3 ≤ l.length`: exact 3-way split from `DiskTestMath.lean`!
    have hlen_ge3 : 3 ≤ l.length := by wr_omega
    have hb_get' : l[(ia + 2) % l.length]'(Nat.mod_lt _ hLpos) = b := by
      have hmod : (is + 1) % l.length = (ia + 2) % l.length := by
        dsimp [is]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact (by congr 1; exact hmod.symm : l[(ia + 2) % l.length]'(Nat.mod_lt _ hLpos) = l[(is + 1) % l.length]'(Nat.mod_lt _ hLpos)).trans hb_get
    by_cases hc1 : ia + 2 < l.length
    · have hs' : l[ia + 1]'(by wr_omega) = s := by simpa [Nat.mod_eq_of_lt (by wr_omega : ia + 1 < l.length)] using hs_get
      have hb' : l[ia + 2]'hc1 = b := by simpa [Nat.mod_eq_of_lt hc1] using hb_get'
      have hsplit : l = l.take ia ++ [a, s, b] ++ l.drop (ia + 3) := by
        have h1 := (List.take_append_drop ia l).symm
        have h2 := List.drop_eq_getElem_cons hia
        have h3 := List.drop_eq_getElem_cons (show ia + 1 < l.length by wr_omega)
        have h4 := List.drop_eq_getElem_cons hc1
        rw [h2, hget_a, h3, hs', h4, hb'] at h1
        simpa [List.append_assoc] using h1
      rw [hsplit, List.filterMap_append, List.filterMap_append]
      simp only [List.filterMap_cons, List.filterMap_nil, hfa, hfs, hfb, List.append_assoc, List.cons_append, List.nil_append]
      wr_set pre := (l.take ia).filterMap f
      wr_set suf := (l.drop (ia + 3)).filterMap f
      have hnd' : (pre ++ a' :: b' :: suf).Nodup := by
        rw [hsplit, List.filterMap_append, List.filterMap_append] at hnd_fm
        simpa [pre, suf, hfa, hfs, hfb, List.append_assoc] using hnd_fm
      have hidx : (pre ++ a' :: b' :: suf).idxOf? a' = some pre.length := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨by simp, by simp, fun j hj hEq => ?_⟩
        have hmem_pre : a' ∈ pre := by rw [List.getElem_append_left hj] at hEq; exact hEq ▸ List.getElem_mem hj
        exact (List.nodup_append.mp hnd').2.2 a' hmem_pre a' List.mem_cons_self rfl
      unfold nextInList; rw [hidx]; dsimp only
      have hlt_len : pre.length + 1 < (pre ++ a' :: b' :: suf).length := by simp
      rw [Nat.mod_eq_of_lt hlt_len, List.getD_eq_getElem _ _ hlt_len,
        List.getElem_append_right (by wr_omega : pre.length ≤ pre.length + 1)]
      simp
    · by_cases hc2 : ia + 1 < l.length
      · have hia_eq : ia + 2 = l.length := by wr_omega
        have hs' : l[ia + 1]'hc2 = s := by simpa [Nat.mod_eq_of_lt hc2] using hs_get
        have hb' : l[0]'(by wr_omega) = b := by simpa [hia_eq, Nat.mod_self] using hb_get'
        have hsplit : l = [b] ++ (l.drop 1).take (ia - 1) ++ [a, s] := by
          have h1 := (List.take_append_drop ia l).symm
          have h2 := List.drop_eq_getElem_cons hia
          have h3 := List.drop_eq_getElem_cons hc2
          have h4 : l.drop (ia + 2) = [] := List.drop_eq_nil_of_le (by wr_omega)
          rw [h2, hget_a, h3, hs', h4] at h1
          have htk : l.take ia = b :: (l.drop 1).take (ia - 1) := by
            refine List.ext_getElem (by simp; wr_omega) fun j hj _ => ?_
            cases j with | zero => simp [hb'] | succ j => simp [List.getElem_take]
          rw [htk] at h1; simpa [List.append_assoc] using h1
        rw [hsplit, List.filterMap_append, List.filterMap_append]
        simp only [List.filterMap_cons, List.filterMap_nil, hfa, hfs, hfb, List.cons_append, List.nil_append]
        wr_set mid := ((l.drop 1).take (ia - 1)).filterMap f
        have hnd' : ((b' :: mid) ++ [a']).Nodup := by
          rw [hsplit, List.filterMap_append, List.filterMap_append] at hnd_fm
          simpa [mid, hfa, hfs, hfb] using hnd_fm
        have hidx : (b' :: (mid ++ [a'])).idxOf? a' = some (mid.length + 1) := by
          rw [← List.cons_append, List.idxOf?_eq_some_iff]
          refine ⟨by simp, by simp [List.getElem_append_right (le_refl _)], fun j hj hEq => ?_⟩
          have hmem : a' ∈ b' :: mid := by
            have hj' : j < (b' :: mid).length := by simp; wr_omega
            rw [List.getElem_append_left hj'] at hEq; exact hEq ▸ List.getElem_mem hj'
          exact (List.nodup_append.mp hnd').2.2 a' hmem a' List.mem_cons_self rfl
        unfold nextInList; rw [hidx]; dsimp only
        have hlen_eq : (b' :: (mid ++ [a'])).length = mid.length + 2 := by simp
        rw [hlen_eq, show mid.length + 1 + 1 = mid.length + 2 by wr_omega, Nat.mod_self]; rfl
      · have hia_eq : ia + 1 = l.length := by wr_omega
        have hs' : l[0]'(by wr_omega) = s := by simpa [hia_eq, Nat.mod_self] using hs_get
        have hb' : l[1]'(by wr_omega) = b := by
          have hmod : (ia + 2) % l.length = 1 := by
            rw [show ia + 2 = 1 + l.length by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          simpa [hmod] using hb_get'
        have hsplit : l = [s, b] ++ (l.drop 2).take (ia - 2) ++ [a] := by
          refine List.ext_getElem (by simp; wr_omega) fun j hj _ => ?_
          cases j with
          | zero => simp [hs']
          | succ j =>
            cases j with
            | zero => simp [hb']
            | succ j =>
              by_cases hlt : j < ia - 2
              · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp)]
                simp [List.getElem_take, List.getElem_drop]; congr 1; wr_omega
              · have hj_eq : j + 2 = ia := by wr_omega
                rw [List.getElem_append_right (by simp; wr_omega)]; simp [← hget_a, hj_eq]
        rw [hsplit, List.filterMap_append, List.filterMap_append]
        simp only [List.filterMap_cons, List.filterMap_nil, hfa, hfs, hfb, List.cons_append, List.nil_append]
        wr_set mid := ((l.drop 2).take (ia - 2)).filterMap f
        have hnd' : ((b' :: mid) ++ [a']).Nodup := by
          rw [hsplit, List.filterMap_append, List.filterMap_append] at hnd_fm
          simpa [mid, hfa, hfs, hfb] using hnd_fm
        have hidx : (b' :: (mid ++ [a'])).idxOf? a' = some (mid.length + 1) := by
          rw [← List.cons_append, List.idxOf?_eq_some_iff]
          refine ⟨by simp, by simp [List.getElem_append_right (le_refl _)], fun j hj hEq => ?_⟩
          have hmem : a' ∈ b' :: mid := by
            have hj' : j < (b' :: mid).length := by simp; wr_omega
            rw [List.getElem_append_left hj'] at hEq; exact hEq ▸ List.getElem_mem hj'
          exact (List.nodup_append.mp hnd').2.2 a' hmem a' List.mem_cons_self rfl
        unfold nextInList; rw [hidx]; dsimp only
        have hlen_eq : (b' :: (mid ++ [a'])).length = mid.length + 2 := by simp
        rw [hlen_eq, show mid.length + 1 + 1 = mid.length + 2 by wr_omega, Nat.mod_self]; rfl

/-- Helper: given a cycle `cyc` (`4 ≤ |cyc|`, `cyc.Nodup`) whose wheel triangles around hub `h_hub`
in `P_1` are all empty faces of `P_1` and whose darts `rim1 k` map via `gDart` to `rim0 k` in `P_0`
(with `gDart (spk1 k) = none`), `P_0` has a face `f_cyc` (`2 * rim0 0` or `2 * rim0 0 + 1`) of
length `|cyc|` walking `cyc` in cyclic order, such that EVERY even flag `2 * d` in `SameFace f_cyc`
lifts to a dart `d_1` of `P_1` satisfying `P_1.target (P_1.nextDart (twin d_1)) = h_hub`! -/
private theorem wheel_cycle_face_in_P0
    {P_1 P_0 : PosRot} (hP1 : P_1.IsValid) (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed)
    {nExt h_hub : ℕ} {vOld : ℕ → ℕ} {cyc : List ℕ} (hcyc4 : 4 ≤ cyc.length) (hcyc_nd : cyc.Nodup)
    {gDart : ℕ → Option ℕ}
    (hg_inj : ∀ x y c, gDart x = some c → gDart y = some c → x = y)
    (hrot_fm : ∀ u < nExt, P_0.rot.getD u [] = (P_1.rot.getD u []).filterMap gDart)
    (hg_twin : ∀ d d', d < 2 * P_1.m → gDart d = some d' → gDart (twin d) = some (twin d'))
    (hcyc_idx : Fin cyc.length → ℕ)
    (hcyc_lt : ∀ k, hcyc_idx k < nExt)
    (hcyc_old : ∀ k, vOld (hcyc_idx k) = cyc[k])
    (rim1 spk1 rim0 : Fin cyc.length → ℕ)
    (hrim1_lt : ∀ k, rim1 k < 2 * P_1.m)
    (_hspk1_lt : ∀ k, spk1 k < 2 * P_1.m)
    (hrim0_lt : ∀ k, rim0 k < 2 * P_0.m)
    (hrim1_o : ∀ k, P_1.origin (rim1 k) = hcyc_idx k)
    (hrim1_t : ∀ k, P_1.target (rim1 k) = hcyc_idx ⟨(k.1 + 1) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩)
    (hspk1_o : ∀ k, P_1.origin (spk1 k) = hcyc_idx k)
    (hspk1_t : ∀ k, P_1.target (spk1 k) = h_hub)
    (hrim0_o : ∀ k, P_0.origin (rim0 k) = hcyc_idx k)
    (hg_rim : ∀ k, gDart (rim1 k) = some (rim0 k))
    (hg_spk : ∀ k, gDart (spk1 k) = none)
    (htri : ∀ k : Fin cyc.length,
      let nk : Fin cyc.length := ⟨(k.1 + 1) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
      (P_1.nextDart (twin (rim1 k)) = spk1 nk ∧
        P_1.nextDart (twin (spk1 nk)) = twin (spk1 k) ∧
        P_1.nextDart (spk1 k) = rim1 k) ∨
      (P_1.nextDart (rim1 k) = spk1 k ∧
        P_1.nextDart (twin (spk1 k)) = twin (spk1 nk) ∧
        P_1.nextDart (spk1 nk) = twin (rim1 k))) :
    ∃ isEven : Bool,
      let f_cyc : Fin P_0.toMap.F :=
        if isEven then ⟨2 * rim0 ⟨0, by wr_omega⟩, by dsimp [PosRot.toMap]; have := hrim0_lt ⟨0, by wr_omega⟩; wr_omega⟩
        else ⟨2 * rim0 ⟨0, by wr_omega⟩ + 1, by dsimp [PosRot.toMap]; have := hrim0_lt ⟨0, by wr_omega⟩; wr_omega⟩
      P_0.toMap.faceLength f_cyc = cyc.length ∧
      (∀ i : Fin cyc.length,
        vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_cyc).1 / 2)) = cyc[i]) ∧
      (∀ z : Fin P_0.toMap.F, z.1 % 2 = 0 → P_0.toMap.SameFace f_cyc z →
        ∃ d1 < 2 * P_1.m, gDart d1 = some (z.1 / 2) ∧ P_1.target (P_1.nextDart (twin d1)) = h_hub) := by
  let nxt : Fin cyc.length → Fin cyc.length := fun k => ⟨(k.1 + 1) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
  have hcyc_inj : ∀ k₁ k₂ : Fin cyc.length, hcyc_idx k₁ = hcyc_idx k₂ → k₁ = k₂ := fun k₁ k₂ h => by
    have := (hcyc_old k₁).symm.trans ((congrArg vOld h).trans (hcyc_old k₂))
    exact Fin.ext ((List.Nodup.getElem_inj_iff hcyc_nd).mp this)
  have hne_rk : ∀ k : Fin cyc.length, rim1 (nxt k) ≠ twin (rim1 k) := fun k h => by
    have htw_t : P_1.target (twin (rim1 k)) = hcyc_idx k := by
      unfold PosRot.target; rw [twin_invol]; exact hrim1_o k
    have h1 := (hrim1_t (nxt k)).symm.trans ((congrArg P_1.target h).trans htw_t)
    have h2 := congrArg Fin.val (hcyc_inj _ _ h1); dsimp [nxt] at h2
    have hmod : ((k.1 + 1) % cyc.length + 1) % cyc.length = (k.1 + 2) % cyc.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at h2
    have hk := k.2
    by_cases hlt2 : k.1 + 2 < cyc.length
    · rw [Nat.mod_eq_of_lt hlt2] at h2; wr_omega
    · have hsub : k.1 + 2 = (k.1 + 2 - cyc.length) + cyc.length := by wr_omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h2; wr_omega
  -- All `k` share the SAME orientation (either all left or all right).
  have hstep_ori : ∀ k : Fin cyc.length,
      (P_1.nextDart (twin (rim1 k)) = spk1 (nxt k) ∧ P_1.nextDart (spk1 (nxt k)) = rim1 (nxt k)) →
      (P_1.nextDart (twin (rim1 (nxt k))) = spk1 (nxt (nxt k)) ∧
        P_1.nextDart (spk1 (nxt (nxt k))) = rim1 (nxt (nxt k))) := by
    intro k ⟨ha0, _⟩
    rcases htri (nxt k) with ⟨ha, _, _⟩ | ⟨hd2, _, _⟩
    · rcases htri (nxt (nxt k)) with ⟨_, _, hc⟩ | ⟨hd, _, _⟩
      · exact ⟨ha, hc⟩
      · exfalso
        have hEq := congrArg P_1.prevDart (hd.trans ha.symm)
        rw [P_1.prevDart_nextDart hP1 (hrim1_lt (nxt (nxt k))),
          P_1.prevDart_nextDart hP1 (twin_lt (hrim1_lt (nxt k)))] at hEq
        exact hne_rk (nxt k) hEq
    · exfalso
      have hEq := congrArg P_1.prevDart (hd2.trans ha0.symm)
      rw [P_1.prevDart_nextDart hP1 (hrim1_lt (nxt k)),
        P_1.prevDart_nextDart hP1 (twin_lt (hrim1_lt k))] at hEq
      exact hne_rk k hEq
  have hstep_oriR : ∀ k : Fin cyc.length,
      (P_1.nextDart (rim1 (nxt k)) = spk1 (nxt k) ∧ P_1.nextDart (spk1 (nxt k)) = twin (rim1 k)) →
      (P_1.nextDart (rim1 (nxt (nxt k))) = spk1 (nxt (nxt k)) ∧
        P_1.nextDart (spk1 (nxt (nxt k))) = twin (rim1 (nxt k))) := by
    intro k ⟨_, hb0⟩
    rcases htri (nxt k) with ⟨_, _, hc⟩ | ⟨hd2, _, hb2⟩
    · exfalso; exact hne_rk k (hc.symm.trans hb0)
    · rcases htri (nxt (nxt k)) with ⟨_, _, hc3⟩ | ⟨hd3, _, _⟩
      · exfalso; exact hne_rk (nxt k) (hc3.symm.trans hb2)
      · exact ⟨hd3, hb2⟩
  -- Helper to characterize `SameFace` even flags on an even face cycle of length `L`
  have hsameFace_even_mem : ∀ (f0 : Fin P_0.toMap.F) (L : ℕ), 0 < L → f0.1 % 2 = 0 →
      (∀ k, (P_0.toMap.faceStep^[k] f0).1 % 2 = 0) →
      P_0.toMap.faceStep^[L] f0 = f0 →
      ∀ z : Fin P_0.toMap.F, z.1 % 2 = 0 → P_0.toMap.SameFace f0 z →
        ∃ k < L, P_0.toMap.faceStep^[k] f0 = z := by
    intro f0 L hLpos hf0_ev hiter_ev hper z hz_ev hsf
    have hstep_mod : ∀ k, P_0.toMap.faceStep^[k] f0 = P_0.toMap.faceStep^[k % L] f0 := by
      intro k
      have hdiv : ∀ q r, P_0.toMap.faceStep^[q * L + r] f0 = P_0.toMap.faceStep^[r] f0 := by
        intro q r; induction q with
        | zero => simp
        | succ q ih =>
          rw [show (q + 1) * L + r = L + (q * L + r) by ring, Function.iterate_add_apply, ih,
            ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
      conv_lhs => rw [← Nat.div_add_mod k L, Nat.mul_comm]
      exact hdiv (k / L) (k % L)
    rcases hCl0.sameFace_iff_orbits.mp hsf with ⟨k, rfl⟩ | h2
    · exact ⟨k % L, Nat.mod_lt _ hLpos, (hstep_mod k).symm⟩
    · obtain ⟨k, hk⟩ := hCl0.sameFaceOrbit_t0_iff.mp h2
      exfalso
      have hzd : z.1 / 2 < 2 * P_0.m := by have := z.2; dsimp [PosRot.toMap] at this; wr_omega
      have hz_eq : z = ⟨2 * (z.1 / 2), by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      have hev := hiter_ev k
      rw [hk, hz_eq, P_0.toMap_t0_even _ hzd] at hev
      dsimp only at hev; wr_omega
  -- Now split on orientation of `k = 0`!
  rcases htri ⟨0, by wr_omega⟩ with ⟨ha0, _, hc0⟩ | ⟨hd0, _, hb0⟩
  · -- LEFT orientation for all `k`
    have hall : ∀ k : Fin cyc.length,
        P_1.nextDart (twin (rim1 k)) = spk1 (nxt k) ∧ P_1.nextDart (spk1 (nxt k)) = rim1 (nxt k) := by
      have h0 : P_1.nextDart (twin (rim1 ⟨0, by wr_omega⟩)) = spk1 (nxt ⟨0, by wr_omega⟩) ∧
          P_1.nextDart (spk1 (nxt ⟨0, by wr_omega⟩)) = rim1 (nxt ⟨0, by wr_omega⟩) := by
        rcases htri (nxt ⟨0, by wr_omega⟩) with ⟨_, _, hc1⟩ | ⟨hd1, _, _⟩
        · exact ⟨ha0, hc1⟩
        · exfalso
          have hEq := congrArg P_1.prevDart (hd1.trans ha0.symm)
          rw [P_1.prevDart_nextDart hP1 (hrim1_lt (nxt ⟨0, by wr_omega⟩)),
            P_1.prevDart_nextDart hP1 (twin_lt (hrim1_lt ⟨0, by wr_omega⟩))] at hEq
          exact hne_rk ⟨0, by wr_omega⟩ hEq
      have hind : ∀ t : ℕ, (ht : t < cyc.length) →
          P_1.nextDart (twin (rim1 ⟨t, ht⟩)) = spk1 (nxt ⟨t, ht⟩) ∧
          P_1.nextDart (spk1 (nxt ⟨t, ht⟩)) = rim1 (nxt ⟨t, ht⟩) := by
        intro t; induction t with
        | zero => intro _; exact h0
        | succ t ih =>
          intro ht
          have hnxt_eq : nxt ⟨t, by wr_omega⟩ = ⟨t + 1, ht⟩ := Fin.ext (by dsimp [nxt]; exact Nat.mod_eq_of_lt ht)
          rw [← hnxt_eq]; exact hstep_ori ⟨t, by wr_omega⟩ (ih (by wr_omega))
      intro k; exact hind k.1 k.2
    -- In `P_0`, `P_0.nextDart (twin (rim0 k)) = rim0 (nxt k)`!
    have hnext0 : ∀ k : Fin cyc.length, P_0.nextDart (twin (rim0 k)) = rim0 (nxt k) := by
      intro k
      let u := hcyc_idx (nxt k)
      have hu : u < nExt := hcyc_lt (nxt k)
      have htw_o : P_1.origin (twin (rim1 k)) = u := hrim1_t k
      have hu_P1 : u < P_1.n := by
        have := P_1.origin_lt hP1 (twin_lt (hrim1_lt k)); rwa [htw_o] at this
      have hu_P0 : u < P_0.n := by
        have := P_0.origin_lt hP0 (hrim0_lt (nxt k)); rwa [hrim0_o (nxt k)] at this
      have hmem1 : twin (rim1 k) ∈ P_1.rot.getD u [] :=
        (P_1.mem_rot_iff hP1 hu_P1).mpr ⟨twin_lt (hrim1_lt k), htw_o⟩
      have htw0_o : P_0.origin (twin (rim0 k)) = u := by
        have hmem0 : twin (rim0 k) ∈ P_0.rot.getD u [] := by
          rw [hrot_fm u hu]
          exact List.mem_filterMap.mpr ⟨twin (rim1 k), hmem1, hg_twin _ _ (hrim1_lt k) (hg_rim k)⟩
        exact (hP0.rot_mem u hu_P0 _ hmem0).2
      have hnd1 : (P_1.rot.getD u []).Nodup := P_1.rot_nodup hP1 hu_P1
      have hns1 : nextInList (P_1.rot.getD u []) (twin (rim1 k)) = spk1 (nxt k) := by
        have := (hall k).1; unfold PosRot.nextDart at this; rwa [htw_o] at this
      have hnb1 : nextInList (P_1.rot.getD u []) (spk1 (nxt k)) = rim1 (nxt k) := by
        have := (hall k).2; unfold PosRot.nextDart at this; rwa [hspk1_o (nxt k)] at this
      unfold PosRot.nextDart; rw [htw0_o, hrot_fm u hu]
      exact nextInList_filterMap_skip1 _ gDart (twin (rim1 k)) (spk1 (nxt k)) (rim1 (nxt k))
        (twin (rim0 k)) (rim0 (nxt k)) hnd1 hg_inj hmem1 hns1 hnb1
        (hg_twin _ _ (hrim1_lt k) (hg_rim k)) (hg_spk (nxt k)) (hg_rim (nxt k))
    -- `faceStep^[i] ⟨2 * rim0 0, _⟩ = ⟨2 * rim0 ⟨i % L, _⟩, _⟩`!
    let f0 : Fin P_0.toMap.F := ⟨2 * rim0 ⟨0, by wr_omega⟩, by dsimp [PosRot.toMap]; have := hrim0_lt ⟨0, by wr_omega⟩; wr_omega⟩
    have hiter : ∀ t : ℕ, P_0.toMap.faceStep^[t] f0 =
        ⟨2 * rim0 ⟨t % cyc.length, Nat.mod_lt _ (by wr_omega)⟩, by
          dsimp [PosRot.toMap]; have := hrim0_lt ⟨t % cyc.length, Nat.mod_lt _ (by wr_omega)⟩; wr_omega⟩ := by
      intro t; induction t with
      | zero => simp [f0]
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, P_0.toMap_faceStep_even hP0 _ (hrim0_lt _)]
        apply Fin.ext; dsimp only; rw [hnext0]; dsimp only [nxt]; congr 2; apply Fin.ext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hper0 : P_0.toMap.faceStep^[cyc.length] f0 = f0 := by
      rw [hiter cyc.length]; apply Fin.ext; dsimp only [f0]; simp [Nat.mod_self]
    have hfl : P_0.toMap.faceLength f0 = cyc.length := by
      have hle : P_0.toMap.faceLength f0 ≤ cyc.length :=
        Function.IsPeriodicPt.minimalPeriod_le (by wr_omega) hper0
      have hge : cyc.length ≤ P_0.toMap.faceLength f0 := by
        by_contra hlt; wr_set L := P_0.toMap.faceLength f0
        have hL_lt : L < cyc.length := Nat.lt_of_not_ge hlt
        have hLpos : 0 < L := hCl0.faceLength_pos f0
        have hfix := P_0.toMap.faceStep_iterate_faceLength f0
        rw [hiter L] at hfix
        have hdr : rim0 ⟨L % cyc.length, Nat.mod_lt _ (by wr_omega)⟩ = rim0 ⟨0, by wr_omega⟩ := by
          have := congrArg Fin.val hfix; dsimp only [f0] at this; wr_omega
        have hidx := congrArg Fin.val (hcyc_inj _ _ ((hrim0_o _).symm.trans ((congrArg P_0.origin hdr).trans (hrim0_o _))))
        dsimp only at hidx; rw [Nat.mod_eq_of_lt hL_lt] at hidx; wr_omega
      wr_omega
    refine ⟨true, hfl, fun i => ?_, fun z hz_ev hsf => ?_⟩
    · simp only [↓reduceIte]
      change vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f0).1 / 2)) = cyc[i]
      rw [hiter i.1]; dsimp only
      rw [show 2 * rim0 ⟨i.1 % cyc.length, Nat.mod_lt _ (by wr_omega)⟩ / 2 =
          rim0 ⟨i.1 % cyc.length, Nat.mod_lt _ (by wr_omega)⟩ by wr_omega,
        hrim0_o, hcyc_old]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
    · obtain ⟨k, _, hzk⟩ := hsameFace_even_mem f0 cyc.length (by wr_omega) (by dsimp [f0]; wr_omega)
        (fun t => by rw [hiter t]; dsimp; wr_omega) hper0 z hz_ev hsf
      rw [hiter k] at hzk
      have hz_d : z.1 / 2 = rim0 ⟨k % cyc.length, Nat.mod_lt _ (by wr_omega)⟩ := by
        have := congrArg Fin.val hzk; dsimp only at this; wr_omega
      refine ⟨rim1 ⟨k % cyc.length, Nat.mod_lt _ (by wr_omega)⟩, hrim1_lt _, by rw [hz_d, hg_rim], ?_⟩
      rw [(hall _).1, hspk1_t]
  · -- RIGHT orientation for all `k`
    have hall : ∀ k : Fin cyc.length,
        P_1.nextDart (rim1 k) = spk1 k ∧
        P_1.nextDart (spk1 (nxt k)) = twin (rim1 k) := by
      have h0 : P_1.nextDart (rim1 (nxt ⟨0, by wr_omega⟩)) = spk1 (nxt ⟨0, by wr_omega⟩) ∧
          P_1.nextDart (spk1 (nxt ⟨0, by wr_omega⟩)) = twin (rim1 ⟨0, by wr_omega⟩) := by
        rcases htri (nxt ⟨0, by wr_omega⟩) with ⟨_, _, hc1⟩ | ⟨hd1, _, _⟩
        · exfalso; exact hne_rk ⟨0, by wr_omega⟩ (hc1.symm.trans hb0)
        · exact ⟨hd1, hb0⟩
      have hind : ∀ t : ℕ, (ht : t < cyc.length) →
          P_1.nextDart (rim1 (nxt ⟨t, ht⟩)) = spk1 (nxt ⟨t, ht⟩) ∧
          P_1.nextDart (spk1 (nxt ⟨t, ht⟩)) = twin (rim1 ⟨t, ht⟩) := by
        intro t; induction t with
        | zero => intro _; exact h0
        | succ t ih =>
          intro ht
          have hnxt_eq : nxt ⟨t, by wr_omega⟩ = ⟨t + 1, ht⟩ := Fin.ext (by dsimp [nxt]; exact Nat.mod_eq_of_lt ht)
          rw [← hnxt_eq]; exact hstep_oriR ⟨t, by wr_omega⟩ (ih (by wr_omega))
      intro k
      refine ⟨?_, (hind k.1 k.2).2⟩
      let kp : Fin cyc.length := ⟨(k.1 + cyc.length - 1) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
      have hkp : nxt kp = k := Fin.ext (by
        dsimp [nxt, kp]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show k.1 + cyc.length - 1 + 1 = k.1 + cyc.length by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2])
      have := (hind kp.1 kp.2).1; rwa [hkp] at this
    -- In `P_0`, `P_0.nextDart (rim0 (nxt k)) = twin (rim0 k)`!
    have hnext0 : ∀ k : Fin cyc.length, P_0.nextDart (rim0 (nxt k)) = twin (rim0 k) := by
      intro k
      let u := hcyc_idx (nxt k)
      have hu : u < nExt := hcyc_lt (nxt k)
      have hu_P1 : u < P_1.n := by
        have := P_1.origin_lt hP1 (hrim1_lt (nxt k)); rwa [hrim1_o (nxt k)] at this
      have hmem1 : rim1 (nxt k) ∈ P_1.rot.getD u [] :=
        (P_1.mem_rot_iff hP1 hu_P1).mpr ⟨hrim1_lt (nxt k), hrim1_o (nxt k)⟩
      have hnd1 : (P_1.rot.getD u []).Nodup := P_1.rot_nodup hP1 hu_P1
      have hns1 : nextInList (P_1.rot.getD u []) (rim1 (nxt k)) = spk1 (nxt k) := by
        have := (hall (nxt k)).1; unfold PosRot.nextDart at this; rwa [hrim1_o (nxt k)] at this
      have hnb1 : nextInList (P_1.rot.getD u []) (spk1 (nxt k)) = twin (rim1 k) := by
        have := (hall k).2; unfold PosRot.nextDart at this; rwa [hspk1_o (nxt k)] at this
      unfold PosRot.nextDart; rw [hrim0_o (nxt k), hrot_fm u hu]
      exact nextInList_filterMap_skip1 _ gDart (rim1 (nxt k)) (spk1 (nxt k)) (twin (rim1 k))
        (rim0 (nxt k)) (twin (rim0 k)) hnd1 hg_inj hmem1 hns1 hnb1
        (hg_rim (nxt k)) (hg_spk (nxt k)) (hg_twin _ _ (hrim1_lt k) (hg_rim k))
    -- Look at the EVEN flag `f_ev := P_0.toMap.t1 ⟨2 * rim0 0 + 1, _⟩ = ⟨2 * twin (rim0 (L-1)), _⟩`!
    let prev : Fin cyc.length → Fin cyc.length := fun k =>
      ⟨(k.1 + cyc.length - 1) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
    have hnxt_prev : ∀ k : Fin cyc.length, nxt (prev k) = k := fun k => Fin.ext (by
      dsimp [nxt, prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k.1 + cyc.length - 1 + 1 = k.1 + cyc.length by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2])
    let f1 : Fin P_0.toMap.F := ⟨2 * rim0 ⟨0, by wr_omega⟩ + 1, by dsimp [PosRot.toMap]; have := hrim0_lt ⟨0, by wr_omega⟩; wr_omega⟩
    let klast : Fin cyc.length := prev ⟨0, by wr_omega⟩
    let f_ev : Fin P_0.toMap.F := ⟨2 * twin (rim0 klast), by dsimp [PosRot.toMap]; have := twin_lt (hrim0_lt klast); wr_omega⟩
    have ht1_f1 : P_0.toMap.t1 f1 = f_ev := by
      rw [P_0.toMap_t1_odd hP0 _ (hrim0_lt _)]
      apply Fin.ext; dsimp only [f_ev]
      have h0 := hnext0 klast; rw [hnxt_prev] at h0; rw [h0]
    have hiter_ev : ∀ t : ℕ, P_0.toMap.faceStep^[t] f_ev =
        ⟨2 * twin (rim0 ⟨(cyc.length - 1 - t % cyc.length) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩), by
          dsimp [PosRot.toMap]
          have := twin_lt (hrim0_lt ⟨(cyc.length - 1 - t % cyc.length) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩)
          wr_omega⟩ := by
      have hstep_bwd : ∀ k : Fin cyc.length, P_0.nextDart (twin (twin (rim0 k))) = twin (rim0 (prev k)) := fun k => by
        rw [twin_invol]; have h := hnext0 (prev k); rwa [hnxt_prev] at h
      intro t; induction t with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        apply Fin.ext; dsimp only [f_ev, klast, prev]
        congr 3; apply Fin.ext; dsimp only
        simp only [Nat.zero_add, Nat.zero_mod, Nat.sub_zero]
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, P_0.toMap_faceStep_even hP0 _ (twin_lt (hrim0_lt _))]
        apply Fin.ext; dsimp only; rw [hstep_bwd]; dsimp only [prev]
        congr 3; apply Fin.ext; dsimp only
        have hm1 : t % cyc.length < cyc.length := Nat.mod_lt _ (by wr_omega)
        have h1 : (cyc.length - 1 - t % cyc.length) % cyc.length = cyc.length - 1 - t % cyc.length :=
          Nat.mod_eq_of_lt (by wr_omega)
        rw [h1]
        by_cases htlast : t % cyc.length + 1 < cyc.length
        · have hm2 : (t + 1) % cyc.length = t % cyc.length + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by wr_omega : 1 < cyc.length), Nat.mod_eq_of_lt htlast]
          rw [hm2, show cyc.length - 1 - t % cyc.length + cyc.length - 1 =
              (cyc.length - 1 - (t % cyc.length + 1)) + cyc.length by wr_omega, Nat.add_mod_right]
        · have hteq : t % cyc.length + 1 = cyc.length := by wr_omega
          have hm2 : (t + 1) % cyc.length = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by wr_omega : 1 < cyc.length), hteq, Nat.mod_self]
          rw [hm2]; simp [show cyc.length - 1 - t % cyc.length = 0 by wr_omega]
    have htw_o : ∀ k : Fin cyc.length, P_0.origin (twin (rim0 k)) = hcyc_idx (nxt k) := by
      intro k
      have h1 := P_0.nextDart_origin hP0 (hrim0_lt (nxt k))
      rw [hnext0 k, hrim0_o (nxt k)] at h1; exact h1
    have hper_ev : P_0.toMap.faceStep^[cyc.length] f_ev = f_ev := by
      rw [hiter_ev cyc.length]; apply Fin.ext; dsimp only [f_ev, klast, prev]
      congr 3; apply Fin.ext; simp [Nat.mod_eq_of_lt (by wr_omega : cyc.length - 1 < cyc.length)]
    have hfl_ev : P_0.toMap.faceLength f_ev = cyc.length := by
      have hle : P_0.toMap.faceLength f_ev ≤ cyc.length :=
        Function.IsPeriodicPt.minimalPeriod_le (by wr_omega) hper_ev
      have hge : cyc.length ≤ P_0.toMap.faceLength f_ev := by
        by_contra hlt; wr_set L := P_0.toMap.faceLength f_ev
        have hL_lt : L < cyc.length := Nat.lt_of_not_ge hlt
        have hLpos : 0 < L := hCl0.faceLength_pos f_ev
        have hfix := P_0.toMap.faceStep_iterate_faceLength f_ev
        rw [hiter_ev L] at hfix
        have hdr : twin (rim0 ⟨(cyc.length - 1 - L % cyc.length) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩) =
            twin (rim0 klast) := by
          have := congrArg Fin.val hfix; dsimp only [f_ev] at this; wr_omega
        have hidx := hcyc_inj _ _ ((htw_o _).symm.trans ((congrArg P_0.origin hdr).trans (htw_o _)))
        have hval2 := congrArg Fin.val hidx; dsimp only [nxt, klast, prev] at hval2
        rw [Nat.zero_add, Nat.mod_eq_of_lt hL_lt, Nat.mod_eq_of_lt (by wr_omega : cyc.length - 1 - L < cyc.length),
          Nat.mod_eq_of_lt (by wr_omega : cyc.length - 1 < cyc.length),
          show cyc.length - 1 + 1 = cyc.length by wr_omega, Nat.mod_self,
          Nat.mod_eq_of_lt (by wr_omega : cyc.length - 1 - L + 1 < cyc.length)] at hval2
        wr_omega
      wr_omega
    have ht1_ev : P_0.toMap.t1 f_ev = f1 := by rw [← ht1_f1, hCl0.t1_t1]
    obtain ⟨hrev_sf, hrev_len, hrev_sv⟩ := PosRot.faceStep_t1_reverse hCl0 f_ev
    rw [ht1_ev] at hrev_sf hrev_len hrev_sv
    have hfl1 : P_0.toMap.faceLength f1 = cyc.length := hrev_len.trans hfl_ev
    refine ⟨false, hfl1, fun i => ?_, fun z hz_ev hsf => ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f1).1 / 2)) = cyc[i]
      have hsv := hrev_sv i.1 (by rw [hfl_ev]; exact i.2)
      rw [hfl_ev] at hsv
      have hor := (P_0.sameVertex_toMap_iff hP0).mp hsv
      wr_set j := (cyc.length - i.1) % cyc.length
      rw [hiter_ev j] at hor; dsimp only at hor
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), htw_o] at hor
      rw [hor, hcyc_old]; congr 1; apply Fin.ext
      dsimp only [nxt, j]
      by_cases hi0 : i.1 = 0
      · simp [hi0, Nat.mod_eq_of_lt (by wr_omega : cyc.length - 1 < cyc.length),
          show cyc.length - 1 + 1 = cyc.length by wr_omega]
      · have hj_eq : (cyc.length - i.1) % cyc.length = cyc.length - i.1 := Nat.mod_eq_of_lt (by wr_omega)
        rw [hj_eq, Nat.mod_eq_of_lt (by wr_omega : cyc.length - i.1 < cyc.length),
          Nat.mod_eq_of_lt (by wr_omega : cyc.length - 1 - (cyc.length - i.1) < cyc.length),
          show cyc.length - 1 - (cyc.length - i.1) + 1 = i.1 by wr_omega, Nat.mod_eq_of_lt i.2]
    · have hsf_ev : P_0.toMap.SameFace f_ev z := hrev_sf.trans hsf
      obtain ⟨k, _, hzk⟩ := hsameFace_even_mem f_ev cyc.length (by wr_omega) (by dsimp [f_ev]; wr_omega)
        (fun t => by rw [hiter_ev t]; dsimp; wr_omega) hper_ev z hz_ev hsf_ev
      rw [hiter_ev k] at hzk
      wr_set idx_k : Fin cyc.length := ⟨(cyc.length - 1 - k % cyc.length) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
      have hz_d : z.1 / 2 = twin (rim0 idx_k) := by
        have := congrArg Fin.val hzk; dsimp only [idx_k] at this ⊢; wr_omega
      refine ⟨twin (rim1 idx_k), twin_lt (hrim1_lt idx_k),
        by rw [hz_d]; exact hg_twin _ _ (hrim1_lt idx_k) (hg_rim idx_k), ?_⟩
      rw [twin_invol, (hall idx_k).1, hspk1_t]

/-- Helper for `cylExtGraph_filter_hubs`: outer wheel (`Ω_T`, hub `nExt`) yields a canonical
face on `d_out` in `P_0`. -/
private theorem cylExt_wheel_face_out {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω_T).IsValid) (hΩ4 : 4 ≤ Ω_T.length) (h4n : FourNeighbourOff T Ω_T)
    (hA : A.IsValid T Ω_T d)
    {nExt : ℕ} {vOld vNew : ℕ → ℕ} {H : Graph}
    (hH : IsCylExtGraph T Ω_T A nExt vOld vNew H)
    (hΩ_ext : ∀ v ∈ Ω_T, v ∈ cylExtVerts T A) (hC_ext : ∀ v ∈ A.rim, v ∈ cylExtVerts T A)
    {P_0 P_1 : PosRot} (hP0_val : P_0.IsValid) (hP0_cl : P_0.toMap.IsClosed)
    (hP1_val : P_1.IsValid) (hP1_cl : P_1.toMap.IsClosed) (hP1_χ : P_1.toMap.eulerChar = 2)
    (hP1_n_eq : P_1.n = nExt + 2)
    (hP1_adj_iff : ∀ u v : Fin P_1.n, P_1.adj.Adj u v ↔ H.adj.Adj u.1 v.1)
    (hP1_simple : ∀ e₁ < P_1.m, ∀ e₂ < P_1.m,
      s((P_1.ends.getD e₁ (0, 0)).1, (P_1.ends.getD e₁ (0, 0)).2) =
      s((P_1.ends.getD e₂ (0, 0)).1, (P_1.ends.getD e₂ (0, 0)).2) → e₁ = e₂)
    (hP1_loopless : ∀ e < P_1.m, (P_1.ends.getD e (0, 0)).1 ≠ (P_1.ends.getD e (0, 0)).2)
    (hex_dart1 : ∀ u v : Fin P_1.n, H.adj.Adj u.1 v.1 →
      ∃ d < 2 * P_1.m, P_1.origin d = u.1 ∧ P_1.target d = v.1)
    (gDart : ℕ → Option ℕ)
    (hg_inj : ∀ x y c, gDart x = some c → gDart y = some c → x = y)
    (hg_twin : ∀ d d', d < 2 * P_1.m → gDart d = some d' → gDart (twin d) = some (twin d'))
    (hrot_fm : ∀ u < nExt, P_0.rot.getD u [] = (P_1.rot.getD u []).filterMap gDart)
    (hg_some_of_ext : ∀ d < 2 * P_1.m, P_1.origin d < nExt → P_1.target d < nExt →
      ∃ d0 < 2 * P_0.m, gDart d = some d0 ∧ P_0.origin d0 = P_1.origin d ∧ P_0.target d0 = P_1.target d)
    (hg_none_of_hub : ∀ d < 2 * P_1.m, nExt ≤ P_1.target d → gDart d = none)
    (hP0_dart_uniq : ∀ d1 d2, d1 < 2 * P_0.m → d2 < 2 * P_0.m →
      P_0.origin d1 = P_0.origin d2 → P_0.target d1 = P_0.target d2 → d1 = d2)
    (hlift_surv : ∀ (T_del : Finset ℕ) (a b : ℕ),
      (SimpleGraph.fromRel (fun x y =>
        x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
        (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a b →
      ∀ (ha : a ∈ cylExtVerts T A) (hb : b ∈ cylExtVerts T A), a ∉ T_del → b ∉ T_del →
        ∃ p : P_1.adj.Walk ⟨vNew a, by have := (hH.2.2.2.2.1 a ha).1; rw [hP1_n_eq]; wr_omega⟩
            ⟨vNew b, by have := (hH.2.2.2.2.1 b hb).1; rw [hP1_n_eq]; wr_omega⟩,
          ∀ x ∈ p.support, x.1 < nExt ∧ vOld x.1 ∉ T_del)
    (harc_avoid : ∀ (cyc : List ℕ) (h4 : 4 ≤ cyc.length) (_hnd : cyc.Nodup)
      (_hmem_ext : ∀ v ∈ cyc, v ∈ cylExtVerts T A)
      (_hadj_cyc : ∀ i : Fin cyc.length, ExtEdgeAdj T A cyc[i] (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (by wr_omega))) ∨
        ConsecutiveOnSites Ω_T cyc[i] (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (by wr_omega))))
      (k : Fin cyc.length),
      let nk : Fin cyc.length := ⟨(k.1 + 1) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
      let k2 : Fin cyc.length := ⟨(k.1 + 2) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
      let T_del : Finset ℕ := {cyc[k], cyc[nk]}
      ∀ a ∈ cyc, a ∉ T_del →
        ∃ _ : (SimpleGraph.fromRel (fun x y =>
          x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
          (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a cyc[k2], True)
    {d_out : ℕ} (hd_out : d_out < 2 * P_0.m)
    (hdout_o : P_0.origin d_out = vNew (Ω_T[0]'(by wr_omega)))
    (hdout_t : P_0.target d_out = vNew (Ω_T[1]'(by wr_omega))) :
    ∃ isEv : Bool,
      let f_c : Fin P_0.toMap.F :=
        if isEv then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_c = Ω_T.length ∧
      (∀ i : Fin Ω_T.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_c).1 / 2)) = Ω_T[i]) ∧
      (∀ z : Fin P_0.toMap.F, z.1 % 2 = 0 → P_0.toMap.SameFace f_c z →
        ∃ d1 < 2 * P_1.m, gDart d1 = some (z.1 / 2) ∧ P_1.target (P_1.nextDart (twin d1)) = nExt) := by
  classical
  have hC_nd : A.rim.Nodup := hA.2.2.1.2.1
  have hC4 : 4 ≤ A.rim.length := hA.2.2.1.1
  have hsite_in : ∀ k (hk : k < Ω_T.length), vNew (Ω_T[k]'hk) < nExt ∧ vOld (vNew (Ω_T[k]'hk)) = Ω_T[k]'hk :=
    fun k hk => hH.2.2.2.2.1 _ (hΩ_ext _ (List.getElem_mem hk))
  let omIdx : Fin Ω_T.length → ℕ := fun k => vNew Ω_T[k]
  have homIdx_lt : ∀ k, omIdx k < nExt := fun k => (hsite_in k.1 k.2).1
  have homIdx_old : ∀ k, vOld (omIdx k) = Ω_T[k] := fun k => (hsite_in k.1 k.2).2
  let nxtΩ : Fin Ω_T.length → Fin Ω_T.length := fun k => ⟨(k.1 + 1) % Ω_T.length, Nat.mod_lt _ (by wr_omega)⟩
  have hex_rimΩ1 : ∀ k : Fin Ω_T.length, ∃ d < 2 * P_1.m, P_1.origin d = omIdx k ∧ P_1.target d = omIdx (nxtΩ k) := fun k =>
    hex_dart1 ⟨omIdx k, by have := homIdx_lt k; wr_omega⟩ ⟨omIdx (nxtΩ k), by have := homIdx_lt (nxtΩ k); wr_omega⟩
      ((hH.2.2.2.2.2 _ _).mpr (Or.inl ⟨homIdx_lt k, homIdx_lt (nxtΩ k),
        Or.inr ⟨k, Or.inl ⟨homIdx_old k, homIdx_old (nxtΩ k)⟩⟩⟩))
  have hex_spkΩ1 : ∀ k : Fin Ω_T.length, ∃ d < 2 * P_1.m, P_1.origin d = omIdx k ∧ P_1.target d = nExt := fun k =>
    hex_dart1 ⟨omIdx k, by have := homIdx_lt k; wr_omega⟩ ⟨nExt, by wr_omega⟩
      ((hH.2.2.2.2.2 _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, homIdx_lt k, by rw [homIdx_old k]; exact List.getElem_mem k.2⟩))))
  choose rimΩ1 hrimΩ1_lt hrimΩ1_o hrimΩ1_t using hex_rimΩ1
  choose spkΩ1 hspkΩ1_lt hspkΩ1_o hspkΩ1_t using hex_spkΩ1
  have hex_rimΩ0 : ∀ k : Fin Ω_T.length, ∃ d0 < 2 * P_0.m, gDart (rimΩ1 k) = some d0 ∧
      P_0.origin d0 = omIdx k ∧ P_0.target d0 = omIdx (nxtΩ k) := fun k => by
    obtain ⟨d0, hd0, hg, ho, ht⟩ := hg_some_of_ext (rimΩ1 k) (hrimΩ1_lt k)
      (by rw [hrimΩ1_o]; exact homIdx_lt k) (by rw [hrimΩ1_t]; exact homIdx_lt (nxtΩ k))
    exact ⟨d0, hd0, hg, ho.trans (hrimΩ1_o k), ht.trans (hrimΩ1_t k)⟩
  choose rimΩ0 hrimΩ0_lt hg_rimΩ hrimΩ0_o hrimΩ0_t using hex_rimΩ0
  have htri_Ω : ∀ k : Fin Ω_T.length,
      (P_1.nextDart (twin (rimΩ1 k)) = spkΩ1 (nxtΩ k) ∧
        P_1.nextDart (twin (spkΩ1 (nxtΩ k))) = twin (spkΩ1 k) ∧
        P_1.nextDart (spkΩ1 k) = rimΩ1 k) ∨
      (P_1.nextDart (rimΩ1 k) = spkΩ1 k ∧
        P_1.nextDart (twin (spkΩ1 k)) = twin (spkΩ1 (nxtΩ k)) ∧
        P_1.nextDart (spkΩ1 (nxtΩ k)) = twin (rimΩ1 k)) := by
    intro k
    let k2 : Fin Ω_T.length := ⟨(k.1 + 2) % Ω_T.length, Nat.mod_lt _ (by wr_omega)⟩
    let T_del : Finset ℕ := {Ω_T[k], Ω_T[nxtΩ k]}
    have hT_card : T_del.card ≤ 2 := Finset.card_le_two
    have hom_inj : ∀ a b : Fin Ω_T.length, omIdx a = omIdx b → a = b := fun a b h =>
      Fin.ext ((List.Nodup.getElem_inj_iff hS.2.1).mp ((homIdx_old a).symm.trans ((congrArg vOld h).trans (homIdx_old b))))
    have hne_k : k ≠ nxtΩ k := fun h => by
      have hv := congrArg Fin.val h; dsimp [nxtΩ] at hv; have hk := k.2
      by_cases hl : k.1 + 1 < Ω_T.length
      · rw [Nat.mod_eq_of_lt hl] at hv; wr_omega
      · have : k.1 + 1 = Ω_T.length := by wr_omega
        rw [this, Nat.mod_self] at hv; wr_omega
    have hne_k2_k : k2 ≠ k := fun h => by
      have hv := congrArg Fin.val h; dsimp [k2] at hv; have hk := k.2
      by_cases hl : k.1 + 2 < Ω_T.length
      · rw [Nat.mod_eq_of_lt hl] at hv; wr_omega
      · have hsub : k.1 + 2 = (k.1 + 2 - Ω_T.length) + Ω_T.length := by wr_omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hv; wr_omega
    have hne_k2_nk : k2 ≠ nxtΩ k := fun h => by
      have hv := congrArg Fin.val h; dsimp [k2, nxtΩ] at hv; have hk := k.2
      by_cases hl : k.1 + 1 < Ω_T.length
      · rw [Nat.mod_eq_of_lt hl] at hv
        by_cases hl2 : k.1 + 2 < Ω_T.length
        · rw [Nat.mod_eq_of_lt hl2] at hv; wr_omega
        · have : k.1 + 2 = Ω_T.length := by wr_omega
          rw [this, Nat.mod_self] at hv; wr_omega
      · have h1 : k.1 + 1 = Ω_T.length := by wr_omega
        rw [h1, Nat.mod_self, show k.1 + 2 = 1 + Ω_T.length by wr_omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by wr_omega)] at hv; wr_omega
    have hreach_Ω : ∀ u (hu : u < P_1.n), u ≠ omIdx k → u ≠ omIdx (nxtΩ k) → u ≠ nExt →
        ∃ p : P_1.adj.Walk ⟨u, hu⟩ ⟨omIdx k2, by have := homIdx_lt k2; wr_omega⟩,
          ∀ x ∈ p.support, x.1 ≠ omIdx k ∧ x.1 ≠ omIdx (nxtΩ k) ∧ x.1 ≠ nExt := by
      have hreach_ext : ∀ v (hv : v ∈ cylExtVerts T A), v ∉ T_del →
          ∃ p : P_1.adj.Walk ⟨vNew v, by have := (hH.2.2.2.2.1 v hv).1; wr_omega⟩
              ⟨omIdx k2, by have := homIdx_lt k2; wr_omega⟩,
            ∀ x ∈ p.support, x.1 ≠ omIdx k ∧ x.1 ≠ omIdx (nxtΩ k) ∧ x.1 ≠ nExt := by
        intro v hv hvT
        let P_surv := P_1.adj.induce {x : Fin P_1.n | x.1 ≠ omIdx k ∧ x.1 ≠ omIdx (nxtΩ k) ∧ x.1 ≠ nExt}
        let mkSurv : ∀ w, w ∈ cylExtVerts T A → w ∉ T_del →
            {x : Fin P_1.n | x.1 ≠ omIdx k ∧ x.1 ≠ omIdx (nxtΩ k) ∧ x.1 ≠ nExt} := fun w hw hwT =>
          ⟨⟨vNew w, by have := (hH.2.2.2.2.1 w hw).1; wr_omega⟩,
            ⟨fun h => hwT (by
                have h' : vNew w = omIdx k := h
                have ho := congrArg vOld h'; rw [(hH.2.2.2.2.1 w hw).2, homIdx_old k] at ho
                simp [T_del, ho]),
             fun h => hwT (by
                have h' : vNew w = omIdx (nxtΩ k) := h
                have ho := congrArg vOld h'; rw [(hH.2.2.2.2.1 w hw).2, homIdx_old (nxtΩ k)] at ho
                simp [T_del, ho]),
             by dsimp only; have := (hH.2.2.2.2.1 w hw).1; wr_omega⟩⟩
        let U : Finset ℕ := (cylExtVerts T A).filter fun y =>
          ∃ hyT : y ∉ T_del, ∃ hy : y ∈ cylExtVerts T A,
            P_surv.Reachable (mkSurv v hv hvT) (mkSurv y hy hyT)
        have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hv, hvT, hv, SimpleGraph.Reachable.refl _⟩
        have hex_ω : ∃ ω ∈ U, ω ∈ Ω_T := by
          by_contra hnone; push Not at hnone
          have hU_disj : Disjoint U Ω_T.toFinset := Finset.disjoint_left.mpr fun ω h1 h2 =>
            hnone ω h1 (List.mem_toFinset.mp h2)
          have hstep_ext : ∀ x ∈ U, ∀ y ∈ cylExtVerts T A, y ∉ T_del → ExtEdgeAdj T A x y → y ∈ U := by
            intro x hxU y hy hyT hadj_xy
            obtain ⟨hx, hxT, _, hrx⟩ := Finset.mem_filter.mp hxU
            have hadj1 : P_surv.Adj (mkSurv x hx hxT) (mkSurv y hy hyT) := by
              change P_1.adj.Adj _ _
              rw [hP1_adj_iff, hH.2.2.2.2.2]; left
              refine ⟨(hH.2.2.2.2.1 x hx).1, (hH.2.2.2.2.1 y hy).1, Or.inl ?_⟩
              dsimp only [mkSurv, Function.Embedding.subtype_apply]
              rw [(hH.2.2.2.2.1 x hx).2, (hH.2.2.2.2.1 y hy).2]; exact hadj_xy
            exact Finset.mem_filter.mpr ⟨hy, hyT, hy, hrx.trans (SimpleGraph.Adj.reachable hadj1)⟩
          by_cases hUC : (U ∩ A.rim.toFinset).Nonempty
          · obtain ⟨c0, hc0⟩ := hUC
            obtain ⟨hc0U, hc0C⟩ := Finset.mem_inter.mp hc0
            have hC_sub_U : ∀ c ∈ A.rim, c ∉ T_del → c ∈ U := by
              intro c hc hcT
              obtain ⟨hc0_ext, hc0T, _, hr0⟩ := Finset.mem_filter.mp hc0U
              let hub_in : {x : Fin P_1.n | x.1 ≠ omIdx k ∧ x.1 ≠ omIdx (nxtΩ k) ∧ x.1 ≠ nExt} :=
                ⟨⟨nExt + 1, by wr_omega⟩, ⟨by dsimp; have := homIdx_lt k; wr_omega,
                  by dsimp; have := homIdx_lt (nxtΩ k); wr_omega, by dsimp; wr_omega⟩⟩
              have h1 : P_surv.Adj (mkSurv c0 hc0_ext hc0T) hub_in := by
                change P_1.adj.Adj _ _
                rw [hP1_adj_iff, hH.2.2.2.2.2]; right; right; right; right
                exact ⟨rfl, (hH.2.2.2.2.1 c0 hc0_ext).1, by
                  dsimp only [mkSurv, Function.Embedding.subtype_apply]
                  rw [(hH.2.2.2.2.1 c0 hc0_ext).2]; exact List.mem_toFinset.mp hc0C⟩
              have h2 : P_surv.Adj hub_in (mkSurv c (hC_ext c hc) hcT) := by
                change P_1.adj.Adj _ _
                rw [hP1_adj_iff, hH.2.2.2.2.2]; right; right; right; left
                exact ⟨rfl, (hH.2.2.2.2.1 c (hC_ext c hc)).1, by
                  dsimp only [mkSurv, Function.Embedding.subtype_apply]
                  rw [(hH.2.2.2.2.1 c (hC_ext c hc)).2]; exact hc⟩
              exact Finset.mem_filter.mpr ⟨hC_ext c hc, hcT, hC_ext c hc,
                (hr0.trans (SimpleGraph.Adj.reachable h1)).trans (SimpleGraph.Adj.reachable h2)⟩
            let U_full := U ∪ (A.insideVerts.toFinset \ A.rim.toFinset)
            have hUf_sub : U_full ⊆ Finset.range T.n \ Ω_T.toFinset := fun x hx => by
              rcases Finset.mem_union.mp hx with hxU | hxWC
              · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hxU).1).1,
                  Finset.disjoint_left.mp hU_disj hxU⟩
              · obtain ⟨hxW, hxnC⟩ := Finset.mem_sdiff.mp hxWC
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hA.2.2.2.2.2.1 x hxW),
                  fun hΩ => hA.2.2.2.2.2.2.2.1 x hxW (fun hc => hxnC (List.mem_toFinset.mpr hc)) (List.mem_toFinset.mp hΩ)⟩
            have hNbr : T.openNbr U_full ⊆ T_del := fun y hy => by
              obtain ⟨hy_lt, hynUf, x, hxUf, hne, e, he, hjoin⟩ := Graph.mem_openNbr.mp hy
              by_contra hyT
              obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp he
              have hj_join : Joins (T.edge ⟨j, hj⟩) x y := by rwa [show T.edge ⟨j, hj⟩ = e from hget]
              by_cases hjE : j ∈ A.insideEdges.toFinset
              · obtain ⟨_, h1, h2⟩ := hA.2.2.2.2.2.2.2.2.1 j hjE
                have hyW : y ∈ A.insideVerts.toFinset := by rcases hj_join with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
                by_cases hyC : y ∈ A.rim.toFinset
                · exact hynUf (Finset.mem_union_left _ (hC_sub_U y (List.mem_toFinset.mp hyC) hyT))
                · exact hynUf (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyW, hyC⟩))
              · have hnotWC : ∀ z, z = (T.edge ⟨j, hj⟩).1 ∨ z = (T.edge ⟨j, hj⟩).2 →
                    z ∉ A.insideVerts.toFinset \ A.rim.toFinset := fun z hz hWC => by
                  obtain ⟨hzW, hznC⟩ := Finset.mem_sdiff.mp hWC
                  apply hjE; apply hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
                  rcases hz with rfl | rfl
                  · exact Or.inl ⟨hzW, fun h => hznC (List.mem_toFinset.mpr h)⟩
                  · exact Or.inr ⟨hzW, fun h => hznC (List.mem_toFinset.mpr h)⟩
                have hxU : x ∈ U := (Finset.mem_union.mp hxUf).resolve_right
                  (hnotWC x (by rcases hj_join with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1.symm; exact Or.inr h2.symm]))
                have hy_ext : y ∈ cylExtVerts T A := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hy_lt,
                  hnotWC y (by rcases hj_join with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2.symm; exact Or.inl h1.symm])⟩
                exact hynUf (Finset.mem_union_left _ (hstep_ext x hxU y hy_ext hyT ⟨hne, ⟨j, hj⟩, hjE, hj_join⟩))
            have h4 := h4n U_full ⟨v, Finset.mem_union_left _ hvU⟩ hUf_sub
            have hle := le_trans (Finset.card_le_card hNbr) hT_card; wr_omega
          · have hU_sub : U ⊆ Finset.range T.n \ Ω_T.toFinset := fun x hx =>
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1,
                Finset.disjoint_left.mp hU_disj hx⟩
            have hNbr : T.openNbr U ⊆ T_del := fun y hy => by
              obtain ⟨hy_lt, hynU, x, hxU, hne, e, he, hjoin⟩ := Graph.mem_openNbr.mp hy
              by_contra hyT
              obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp he
              have hj_join : Joins (T.edge ⟨j, hj⟩) x y := by rwa [show T.edge ⟨j, hj⟩ = e from hget]
              have hx_notW : x ∉ A.insideVerts.toFinset := fun hxW => by
                by_cases hxC : x ∈ A.rim.toFinset
                · exact hUC ⟨x, Finset.mem_inter.mpr ⟨hxU, hxC⟩⟩
                · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxU).1).2 (Finset.mem_sdiff.mpr ⟨hxW, hxC⟩)
              have hjE : j ∉ A.insideEdges.toFinset := fun h => by
                obtain ⟨_, h1, h2⟩ := hA.2.2.2.2.2.2.2.2.1 j h
                rcases hj_join with ⟨h1', _⟩ | ⟨_, h2'⟩ <;> [exact hx_notW (h1' ▸ h1); exact hx_notW (h2' ▸ h2)]
              have hy_notWC : y ∉ A.insideVerts.toFinset \ A.rim.toFinset := fun h => by
                obtain ⟨hyW, hynC⟩ := Finset.mem_sdiff.mp h
                apply hjE; apply hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
                rcases hj_join with ⟨_, h2'⟩ | ⟨h1', _⟩
                · exact Or.inr ⟨h2'.symm ▸ hyW, fun hc => hynC (List.mem_toFinset.mpr (h2' ▸ hc))⟩
                · exact Or.inl ⟨h1'.symm ▸ hyW, fun hc => hynC (List.mem_toFinset.mpr (h1' ▸ hc))⟩
              exact hynU (hstep_ext x hxU y (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hy_lt, hy_notWC⟩) hyT
                ⟨hne, ⟨j, hj⟩, hjE, hj_join⟩)
            have h4 := h4n U ⟨v, hvU⟩ hU_sub
            have hle := le_trans (Finset.card_le_card hNbr) hT_card; wr_omega
        obtain ⟨ω, hωU, hωΩ⟩ := hex_ω
        obtain ⟨hω_ext, hωT, _, ⟨w1⟩⟩ := Finset.mem_filter.mp hωU
        obtain ⟨w2, _⟩ := harc_avoid Ω_T hΩ4 hS.2.1 hΩ_ext
          (fun i => Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩) k ω hωΩ hωT
        have hk2_notT : Ω_T[k2] ∉ T_del := by
          simp only [T_del, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hne_k2_k (Fin.ext ((List.Nodup.getElem_inj_iff hS.2.1).mp h)),
                 fun h => hne_k2_nk (Fin.ext ((List.Nodup.getElem_inj_iff hS.2.1).mp h))⟩
        obtain ⟨p2, hp2⟩ := hlift_surv T_del ω Ω_T[k2] w2 hω_ext (hΩ_ext _ (List.getElem_mem k2.2)) hωT hk2_notT
        let p1 := w1.map (SimpleGraph.Embedding.induce _).toHom
        have hp1 : ∀ x ∈ p1.support, x.1 ≠ omIdx k ∧ x.1 ≠ omIdx (nxtΩ k) ∧ x.1 ≠ nExt := by
          intro x hx; rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx; exact y.2
        refine ⟨p1.append p2, fun x hx => ?_⟩
        rcases List.mem_append.mp (SimpleGraph.Walk.support_append _ _ ▸ hx) with h1 | h2
        · exact hp1 x h1
        · obtain ⟨hxl, hxT⟩ := hp2 x (List.mem_of_mem_tail h2)
          exact ⟨fun h => hxT (by simp [T_del, h, homIdx_old k]),
                 fun h => hxT (by simp [T_del, h, homIdx_old (nxtΩ k)]), by wr_omega⟩
      intro u hu hu1 hu2 hunExt
      by_cases hu_lt : u < nExt
      · have hvT : vOld u ∉ T_del := by
          simp only [T_del, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hu1 (by rw [← hH.2.2.2.1 u hu_lt, h]),
                 fun h => hu2 (by rw [← hH.2.2.2.1 u hu_lt, h])⟩
        obtain ⟨p, hp⟩ := hreach_ext (vOld u) (hH.2.2.1 u hu_lt) hvT
        have hEq : (⟨vNew (vOld u), by have := (hH.2.2.2.2.1 _ (hH.2.2.1 u hu_lt)).1; wr_omega⟩ : Fin P_1.n) = ⟨u, hu⟩ :=
          Fin.ext (hH.2.2.2.1 u hu_lt)
        refine ⟨p.copy hEq rfl, fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_copy] at hx; exact hp x hx
      · have hu_eq : u = nExt + 1 := by wr_omega
        have hex_c : ∃ c ∈ A.rim, c ∉ T_del := by
          by_contra hall; push Not at hall
          have hsub : A.rim.toFinset ⊆ T_del := fun c hc => hall c (List.mem_toFinset.mp hc)
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hC_nd] at hcard; wr_omega
        obtain ⟨c, hc, hcT⟩ := hex_c
        obtain ⟨p, hp⟩ := hreach_ext c (hC_ext c hc) hcT
        have hadj : P_1.adj.Adj ⟨u, hu⟩ ⟨vNew c, by have := (hH.2.2.2.2.1 c (hC_ext c hc)).1; wr_omega⟩ := by
          rw [hP1_adj_iff, hH.2.2.2.2.2]; right; right; right; left
          exact ⟨hu_eq, (hH.2.2.2.2.1 c (hC_ext c hc)).1, by rw [(hH.2.2.2.2.1 c (hC_ext c hc)).2]; exact hc⟩
        refine ⟨SimpleGraph.Walk.cons hadj p, fun x hx => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨hu1, hu2, hunExt⟩
        · exact hp x hx'
    have hres := posRot_empty_triangle_face hP1_val hP1_cl hP1_χ
      (fun h => hne_k (hom_inj _ _ h))
      (by have := homIdx_lt (nxtΩ k); wr_omega) (by have := homIdx_lt k; wr_omega)
      (hrimΩ1_lt k) (hspkΩ1_lt (nxtΩ k)) (twin_lt (hspkΩ1_lt k))
      ⟨hrimΩ1_o k, hrimΩ1_t k⟩ ⟨hspkΩ1_o (nxtΩ k), hspkΩ1_t (nxtΩ k)⟩
      ⟨hspkΩ1_t k, by unfold PosRot.target; rw [twin_invol]; exact hspkΩ1_o k⟩
      hP1_simple hP1_loopless (by have := homIdx_lt k2; wr_omega)
      ⟨fun h => hne_k2_k (hom_inj _ _ h), fun h => hne_k2_nk (hom_inj _ _ h), by have := homIdx_lt k2; wr_omega⟩
      hreach_Ω
    simpa only [twin_invol] using hres
  obtain ⟨isEv, hlen, hlab, hhub⟩ := wheel_cycle_face_in_P0 hP1_val hP0_val hP0_cl
    hΩ4 hS.2.1 hg_inj hrot_fm hg_twin omIdx homIdx_lt homIdx_old rimΩ1 spkΩ1 rimΩ0
    hrimΩ1_lt hspkΩ1_lt hrimΩ0_lt hrimΩ1_o hrimΩ1_t hspkΩ1_o hspkΩ1_t hrimΩ0_o hg_rimΩ
    (fun k => hg_none_of_hub (spkΩ1 k) (hspkΩ1_lt k) (by rw [hspkΩ1_t])) htri_Ω
  have hd_eq : rimΩ0 ⟨0, by wr_omega⟩ = d_out := hP0_dart_uniq _ _ (hrimΩ0_lt _) hd_out
    ((hrimΩ0_o _).trans hdout_o.symm) ((hrimΩ0_t _).trans (by
      have h1 : nxtΩ ⟨0, by wr_omega⟩ = ⟨1, by wr_omega⟩ := Fin.ext (by dsimp [nxtΩ]; exact Nat.mod_eq_of_lt (by wr_omega))
      rw [h1]; exact hdout_t.symm))
  exact ⟨isEv, by simpa only [hd_eq] using hlen, by simpa only [hd_eq] using hlab, by simpa only [hd_eq] using hhub⟩

/-- Helper for `cylExtGraph_filter_hubs`: inner wheel (`A.rim`, hub `nExt + 1`) yields a canonical
face on `d_in` in `P_0`. -/
private theorem cylExt_wheel_face_in {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω_T).IsValid) (hΩ4 : 4 ≤ Ω_T.length) (h4n : FourNeighbourOff T Ω_T)
    (hA : A.IsValid T Ω_T d)
    {nExt : ℕ} {vOld vNew : ℕ → ℕ} {H : Graph}
    (hH : IsCylExtGraph T Ω_T A nExt vOld vNew H)
    (hΩ_ext : ∀ v ∈ Ω_T, v ∈ cylExtVerts T A) (hC_ext : ∀ v ∈ A.rim, v ∈ cylExtVerts T A)
    {P_0 P_1 : PosRot} (hP0_val : P_0.IsValid) (hP0_cl : P_0.toMap.IsClosed)
    (hP1_val : P_1.IsValid) (hP1_cl : P_1.toMap.IsClosed) (hP1_χ : P_1.toMap.eulerChar = 2)
    (hP1_n_eq : P_1.n = nExt + 2)
    (hP1_adj_iff : ∀ u v : Fin P_1.n, P_1.adj.Adj u v ↔ H.adj.Adj u.1 v.1)
    (hP1_simple : ∀ e₁ < P_1.m, ∀ e₂ < P_1.m,
      s((P_1.ends.getD e₁ (0, 0)).1, (P_1.ends.getD e₁ (0, 0)).2) =
      s((P_1.ends.getD e₂ (0, 0)).1, (P_1.ends.getD e₂ (0, 0)).2) → e₁ = e₂)
    (hP1_loopless : ∀ e < P_1.m, (P_1.ends.getD e (0, 0)).1 ≠ (P_1.ends.getD e (0, 0)).2)
    (hex_dart1 : ∀ u v : Fin P_1.n, H.adj.Adj u.1 v.1 →
      ∃ d < 2 * P_1.m, P_1.origin d = u.1 ∧ P_1.target d = v.1)
    (gDart : ℕ → Option ℕ)
    (hg_inj : ∀ x y c, gDart x = some c → gDart y = some c → x = y)
    (hg_twin : ∀ d d', d < 2 * P_1.m → gDart d = some d' → gDart (twin d) = some (twin d'))
    (hrot_fm : ∀ u < nExt, P_0.rot.getD u [] = (P_1.rot.getD u []).filterMap gDart)
    (hg_some_of_ext : ∀ d < 2 * P_1.m, P_1.origin d < nExt → P_1.target d < nExt →
      ∃ d0 < 2 * P_0.m, gDart d = some d0 ∧ P_0.origin d0 = P_1.origin d ∧ P_0.target d0 = P_1.target d)
    (hg_none_of_hub : ∀ d < 2 * P_1.m, nExt ≤ P_1.target d → gDart d = none)
    (hP0_dart_uniq : ∀ d1 d2, d1 < 2 * P_0.m → d2 < 2 * P_0.m →
      P_0.origin d1 = P_0.origin d2 → P_0.target d1 = P_0.target d2 → d1 = d2)
    (hlift_surv : ∀ (T_del : Finset ℕ) (a b : ℕ),
      (SimpleGraph.fromRel (fun x y =>
        x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
        (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a b →
      ∀ (ha : a ∈ cylExtVerts T A) (hb : b ∈ cylExtVerts T A), a ∉ T_del → b ∉ T_del →
        ∃ p : P_1.adj.Walk ⟨vNew a, by have := (hH.2.2.2.2.1 a ha).1; rw [hP1_n_eq]; wr_omega⟩
            ⟨vNew b, by have := (hH.2.2.2.2.1 b hb).1; rw [hP1_n_eq]; wr_omega⟩,
          ∀ x ∈ p.support, x.1 < nExt ∧ vOld x.1 ∉ T_del)
    (harc_avoid : ∀ (cyc : List ℕ) (h4 : 4 ≤ cyc.length) (_hnd : cyc.Nodup)
      (_hmem_ext : ∀ v ∈ cyc, v ∈ cylExtVerts T A)
      (_hadj_cyc : ∀ i : Fin cyc.length, ExtEdgeAdj T A cyc[i] (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (by wr_omega))) ∨
        ConsecutiveOnSites Ω_T cyc[i] (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (by wr_omega))))
      (k : Fin cyc.length),
      let nk : Fin cyc.length := ⟨(k.1 + 1) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
      let k2 : Fin cyc.length := ⟨(k.1 + 2) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
      let T_del : Finset ℕ := {cyc[k], cyc[nk]}
      ∀ a ∈ cyc, a ∉ T_del →
        ∃ _ : (SimpleGraph.fromRel (fun x y =>
          x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
          (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a cyc[k2], True)
    {d_in : ℕ} (hd_in : d_in < 2 * P_0.m)
    (hdin_o : P_0.origin d_in = vNew (A.rim[0]'(by have := hA.2.2.1.1; wr_omega)))
    (hdin_t : P_0.target d_in = vNew (A.rim[1]'(by have := hA.2.2.1.1; wr_omega))) :
    ∃ isEv : Bool,
      let f_c : Fin P_0.toMap.F :=
        if isEv then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_c = A.rim.length ∧
      (∀ i : Fin A.rim.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_c).1 / 2)) = A.rim[i]) ∧
      (∀ z : Fin P_0.toMap.F, z.1 % 2 = 0 → P_0.toMap.SameFace f_c z →
        ∃ d1 < 2 * P_1.m, gDart d1 = some (z.1 / 2) ∧ P_1.target (P_1.nextDart (twin d1)) = nExt + 1) := by
  classical
  have hC4 : 4 ≤ A.rim.length := hA.2.2.1.1
  have hC_nd : A.rim.Nodup := hA.2.2.1.2.1
  have hrim_in : ∀ k (hk : k < A.rim.length), vNew (A.rim[k]'hk) < nExt ∧ vOld (vNew (A.rim[k]'hk)) = A.rim[k]'hk :=
    fun k hk => hH.2.2.2.2.1 _ (hC_ext _ (List.getElem_mem hk))
  let cIdx : Fin A.rim.length → ℕ := fun k => vNew A.rim[k]
  have hcIdx_lt : ∀ k, cIdx k < nExt := fun k => (hrim_in k.1 k.2).1
  have hcIdx_old : ∀ k, vOld (cIdx k) = A.rim[k] := fun k => (hrim_in k.1 k.2).2
  let nxtC : Fin A.rim.length → Fin A.rim.length := fun k => ⟨(k.1 + 1) % A.rim.length, Nat.mod_lt _ (by wr_omega)⟩
  have hex_rimC1 : ∀ k : Fin A.rim.length, ∃ d < 2 * P_1.m, P_1.origin d = cIdx k ∧ P_1.target d = cIdx (nxtC k) := fun k =>
    hex_dart1 ⟨cIdx k, by have := hcIdx_lt k; wr_omega⟩ ⟨cIdx (nxtC k), by have := hcIdx_lt (nxtC k); wr_omega⟩
      ((hH.2.2.2.2.2 _ _).mpr (Or.inl ⟨hcIdx_lt k, hcIdx_lt (nxtC k),
        by rw [hcIdx_old k, hcIdx_old (nxtC k)]; exact consecutiveOnSites_of_rim hΩ4 hA (k := k)⟩))
  have hex_spkC1 : ∀ k : Fin A.rim.length, ∃ d < 2 * P_1.m, P_1.origin d = cIdx k ∧ P_1.target d = nExt + 1 := fun k =>
    hex_dart1 ⟨cIdx k, by have := hcIdx_lt k; wr_omega⟩ ⟨nExt + 1, by wr_omega⟩
      ((hH.2.2.2.2.2 _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hcIdx_lt k,
        by rw [hcIdx_old k]; exact List.getElem_mem k.2⟩)))))
  choose rimC1 hrimC1_lt hrimC1_o hrimC1_t using hex_rimC1
  choose spkC1 hspkC1_lt hspkC1_o hspkC1_t using hex_spkC1
  have hex_rimC0 : ∀ k : Fin A.rim.length, ∃ d0 < 2 * P_0.m, gDart (rimC1 k) = some d0 ∧
      P_0.origin d0 = cIdx k ∧ P_0.target d0 = cIdx (nxtC k) := fun k => by
    obtain ⟨d0, hd0, hg, ho, ht⟩ := hg_some_of_ext (rimC1 k) (hrimC1_lt k)
      (by rw [hrimC1_o]; exact hcIdx_lt k) (by rw [hrimC1_t]; exact hcIdx_lt (nxtC k))
    exact ⟨d0, hd0, hg, ho.trans (hrimC1_o k), ht.trans (hrimC1_t k)⟩
  choose rimC0 hrimC0_lt hg_rimC hrimC0_o hrimC0_t using hex_rimC0
  have htri_C : ∀ k : Fin A.rim.length,
      (P_1.nextDart (twin (rimC1 k)) = spkC1 (nxtC k) ∧
        P_1.nextDart (twin (spkC1 (nxtC k))) = twin (spkC1 k) ∧
        P_1.nextDart (spkC1 k) = rimC1 k) ∨
      (P_1.nextDart (rimC1 k) = spkC1 k ∧
        P_1.nextDart (twin (spkC1 k)) = twin (spkC1 (nxtC k)) ∧
        P_1.nextDart (spkC1 (nxtC k)) = twin (rimC1 k)) := by
    intro k
    let T_del : Finset ℕ := {A.rim[k], A.rim[nxtC k]}
    have hT_card : T_del.card ≤ 2 := Finset.card_le_two
    have hc_inj : ∀ a b : Fin A.rim.length, cIdx a = cIdx b → a = b := fun a b h =>
      Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp ((hcIdx_old a).symm.trans ((congrArg vOld h).trans (hcIdx_old b))))
    have hne_k : k ≠ nxtC k := fun h => by
      have hv := congrArg Fin.val h; dsimp [nxtC] at hv; have hk := k.2
      by_cases hl : k.1 + 1 < A.rim.length
      · rw [Nat.mod_eq_of_lt hl] at hv; wr_omega
      · have : k.1 + 1 = A.rim.length := by wr_omega
        rw [this, Nat.mod_self] at hv; wr_omega
    have hC_conn_T : ∀ a b : ℕ, a ∈ A.rim → b ∈ A.rim → a ∉ T_del → b ∉ T_del →
        ∃ _ : (SimpleGraph.fromRel (fun x y =>
          x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
          (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a b, True := by
      intro a b ha hb haT hbT
      obtain ⟨w1, _⟩ := harc_avoid A.rim hC4 hC_nd hC_ext (fun i => consecutiveOnSites_of_rim hΩ4 hA (k := i)) k a ha haT
      obtain ⟨w2, _⟩ := harc_avoid A.rim hC4 hC_nd hC_ext (fun i => consecutiveOnSites_of_rim hΩ4 hA (k := i)) k b hb hbT
      exact ⟨w1.append w2.reverse, trivial⟩
    have hreach_C : ∀ u (hu : u < P_1.n), u ≠ cIdx k → u ≠ cIdx (nxtC k) → u ≠ nExt + 1 →
        ∃ p : P_1.adj.Walk ⟨u, hu⟩ ⟨nExt, by wr_omega⟩,
          ∀ x ∈ p.support, x.1 ≠ cIdx k ∧ x.1 ≠ cIdx (nxtC k) ∧ x.1 ≠ nExt + 1 := by
      intro u hu hu1 hu2 huIn
      by_cases hu_eq : u = nExt
      · have hfin : (⟨u, hu⟩ : Fin P_1.n) = ⟨nExt, by wr_omega⟩ := Fin.ext hu_eq
        refine ⟨SimpleGraph.Walk.nil.copy hfin.symm rfl, fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_copy] at hx; simp at hx; subst hx
        exact ⟨by dsimp; have := hcIdx_lt k; wr_omega, by dsimp; have := hcIdx_lt (nxtC k); wr_omega, by dsimp; wr_omega⟩
      · have hu_lt : u < nExt := by wr_omega
        have hvT : vOld u ∉ T_del := by
          simp only [T_del, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hu1 (by rw [← hH.2.2.2.1 u hu_lt, h]),
                 fun h => hu2 (by rw [← hH.2.2.2.1 u hu_lt, h])⟩
        obtain ⟨ω, w, hωΩ, hωT⟩ := cylExt_avoid_reach_omega hS h4n hA hT_card hC_conn_T (hH.2.2.1 u hu_lt) hvT
        obtain ⟨p, hp⟩ := hlift_surv T_del (vOld u) ω w (hH.2.2.1 u hu_lt) (hΩ_ext ω hωΩ) hvT hωT
        have hadj_hub : P_1.adj.Adj ⟨vNew ω, by have := (hH.2.2.2.2.1 ω (hΩ_ext ω hωΩ)).1; wr_omega⟩ ⟨nExt, by wr_omega⟩ := by
          rw [hP1_adj_iff, hH.2.2.2.2.2]; right; right; left
          exact ⟨rfl, (hH.2.2.2.2.1 ω (hΩ_ext ω hωΩ)).1, by rw [(hH.2.2.2.2.1 ω (hΩ_ext ω hωΩ)).2]; exact hωΩ⟩
        have hEq : (⟨vNew (vOld u), by have := (hH.2.2.2.2.1 _ (hH.2.2.1 u hu_lt)).1; wr_omega⟩ : Fin P_1.n) = ⟨u, hu⟩ :=
          Fin.ext (hH.2.2.2.1 u hu_lt)
        refine ⟨(p.copy hEq rfl).append (SimpleGraph.Walk.cons hadj_hub SimpleGraph.Walk.nil), fun x hx => ?_⟩
        rcases List.mem_append.mp (SimpleGraph.Walk.support_append _ _ ▸ hx) with h1 | h2
        · rw [SimpleGraph.Walk.support_copy] at h1
          obtain ⟨hxl, hxT⟩ := hp x h1
          exact ⟨fun h => hxT (by simp [T_del, h, hcIdx_old k]),
                 fun h => hxT (by simp [T_del, h, hcIdx_old (nxtC k)]), by wr_omega⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
          subst h2; exact ⟨by dsimp; have := hcIdx_lt k; wr_omega, by dsimp; have := hcIdx_lt (nxtC k); wr_omega, by dsimp; wr_omega⟩
    have hres := posRot_empty_triangle_face hP1_val hP1_cl hP1_χ
      (fun h => hne_k (hc_inj _ _ h))
      (by have := hcIdx_lt (nxtC k); wr_omega) (by have := hcIdx_lt k; wr_omega)
      (hrimC1_lt k) (hspkC1_lt (nxtC k)) (twin_lt (hspkC1_lt k))
      ⟨hrimC1_o k, hrimC1_t k⟩ ⟨hspkC1_o (nxtC k), hspkC1_t (nxtC k)⟩
      ⟨hspkC1_t k, by unfold PosRot.target; rw [twin_invol]; exact hspkC1_o k⟩
      hP1_simple hP1_loopless (by wr_omega)
      ⟨by have := hcIdx_lt k; wr_omega, by have := hcIdx_lt (nxtC k); wr_omega, by wr_omega⟩
      hreach_C
    simpa only [twin_invol] using hres
  obtain ⟨isEv, hlen, hlab, hhub⟩ := wheel_cycle_face_in_P0 hP1_val hP0_val hP0_cl
    hC4 hC_nd hg_inj hrot_fm hg_twin cIdx hcIdx_lt hcIdx_old rimC1 spkC1 rimC0
    hrimC1_lt hspkC1_lt hrimC0_lt hrimC1_o hrimC1_t hspkC1_o hspkC1_t hrimC0_o hg_rimC
    (fun k => hg_none_of_hub (spkC1 k) (hspkC1_lt k) (by rw [hspkC1_t]; wr_omega)) htri_C
  have hd_eq : rimC0 ⟨0, by wr_omega⟩ = d_in := hP0_dart_uniq _ _ (hrimC0_lt _) hd_in
    ((hrimC0_o _).trans hdin_o.symm) ((hrimC0_t _).trans (by
      have h1 : nxtC ⟨0, by wr_omega⟩ = ⟨1, by wr_omega⟩ := Fin.ext (by dsimp [nxtC]; exact Nat.mod_eq_of_lt (by wr_omega))
      rw [h1]; exact hdin_t.symm))
  exact ⟨isEv, by simpa only [hd_eq] using hlen, by simpa only [hd_eq] using hlab, by simpa only [hd_eq] using hhub⟩

/-- Helper for `cylExtGraph_filter_hubs`: given canonical distinct faces `f_out_can` (walking
`Ω_T`) and `f_in_can` (walking `A.rim`) in an abstract `PosRot` `P_0`, for ANY `isEven_out`
walking `Ω_T`, there exists `isEven_in` walking `A.rim` with `¬ SameFace f_out f_in`. -/
private theorem cylExt_distinct_inner_face {Ω_T C : List ℕ}
    (hΩ4 : 4 ≤ Ω_T.length) (hC4 : 4 ≤ C.length)
    {nExt : ℕ} {vOld vNew : ℕ → ℕ} (hvNew_vOld : ∀ i < nExt, vNew (vOld i) = i)
    {P_0 : PosRot} (hP0_val : P_0.IsValid) (hP0_cl : P_0.toMap.IsClosed) (hP0_n_eq : P_0.n = nExt)
    (hP0_dart_uniq : ∀ d1 d2, d1 < 2 * P_0.m → d2 < 2 * P_0.m →
      P_0.origin d1 = P_0.origin d2 → P_0.target d1 = P_0.target d2 → d1 = d2)
    {d_out d_in : ℕ} (hd_out : d_out < 2 * P_0.m) (hd_in : d_in < 2 * P_0.m)
    (hdin_o : P_0.origin d_in = vNew (C[0]'(by wr_omega)))
    (hdin_t : P_0.target d_in = vNew (C[1]'(by wr_omega)))
    (isEv_out_can isEv_in_can : Bool)
    (hout_len : P_0.toMap.faceLength
      (if isEv_out_can then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩) = Ω_T.length)
    (hout_lab : ∀ i : Fin Ω_T.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1]
      (if isEv_out_can then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩)).1 / 2)) = Ω_T[i])
    (hin_len : P_0.toMap.faceLength
      (if isEv_in_can then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩) = C.length)
    (hin_lab : ∀ i : Fin C.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1]
      (if isEv_in_can then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩)).1 / 2)) = C[i])
    (hf_can_ne : ¬ P_0.toMap.SameFace
      (if isEv_out_can then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩)
      (if isEv_in_can then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩)) :
    ∀ isEven_out : Bool,
      let f_out : Fin P_0.toMap.F :=
        if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      (P_0.toMap.faceLength f_out = Ω_T.length ∧
        ∀ i : Fin Ω_T.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = Ω_T[i]) →
      ∃ isEven_in : Bool,
        let f_in : Fin P_0.toMap.F :=
          if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_in = C.length ∧
        (∀ i : Fin C.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in).1 / 2)) = C[i]) ∧
        ¬ P_0.toMap.SameFace f_out f_in := by
  intro isEven_out f_out hfo
  let f_out_can : Fin P_0.toMap.F :=
    if isEv_out_can then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
    else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
  let f_in_can : Fin P_0.toMap.F :=
    if isEv_in_can then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
    else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
  by_cases hsf : P_0.toMap.SameFace f_out f_in_can
  · have hne_out : ¬ P_0.toMap.SameFace f_out f_out_can := fun h => hf_can_ne (h.symm.trans hsf)
    have hlen_eq : C.length = Ω_T.length := by
      have h2 : P_0.toMap.faceLength f_out = P_0.toMap.faceLength f_in_can :=
        hP0_cl.faceLength_eq_of_sameFace hsf.symm
      have h1 : P_0.toMap.faceLength f_in_can = C.length := hin_len
      have h3 : P_0.toMap.faceLength f_out = Ω_T.length := hfo.1
      wr_omega
    have hfin_in_orb : ∃ s < Ω_T.length,
        f_in_can = P_0.toMap.faceStep^[s] f_out ∨
        f_in_can = P_0.toMap.t1 (P_0.toMap.faceStep^[s] f_out) := by
      have hL_fl : P_0.toMap.faceLength f_out = Ω_T.length := hfo.1
      have hstep_mod : ∀ k, P_0.toMap.faceStep^[k] f_out = P_0.toMap.faceStep^[k % Ω_T.length] f_out := fun k => by
        rw [← hL_fl, P_0.toMap.faceStep_iterate_mod_faceLength]
      rcases hP0_cl.sameFace_iff_orbits.mp hsf with ⟨k, hk⟩ | h2
      · exact ⟨k % Ω_T.length, Nat.mod_lt _ (by wr_omega), Or.inl (hk.symm.trans (hstep_mod k))⟩
      · obtain ⟨k, hk⟩ := hP0_cl.sameFaceOrbit_t0_iff.mp h2
        have ht0_t1 : P_0.toMap.t0 (P_0.toMap.faceStep^[k] f_out) =
            P_0.toMap.t1 (P_0.toMap.faceStep^[k + 1] f_out) := by
          rw [Function.iterate_succ_apply']; exact (hP0_cl.t1_t1 _).symm
        refine ⟨(k + 1) % Ω_T.length, Nat.mod_lt _ (by wr_omega), Or.inr ?_⟩
        rw [← hstep_mod (k + 1), ← ht0_t1, hk, hP0_cl.t0_t0]
    obtain ⟨s, _, hdir⟩ := hfin_in_orb
    have hout_can_fl : P_0.toMap.faceLength f_out_can = Ω_T.length := hout_len
    have hout_can_lab : ∀ i : Fin Ω_T.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out_can).1 / 2)) = Ω_T[i] := hout_lab
    have hstep_mod_can : ∀ k, P_0.toMap.faceStep^[k] f_out_can = P_0.toMap.faceStep^[k % Ω_T.length] f_out_can := fun k => by
      rw [← hout_can_fl, P_0.toMap.faceStep_iterate_mod_faceLength]
    have hstep_mod_out : ∀ k, P_0.toMap.faceStep^[k] f_out = P_0.toMap.faceStep^[k % Ω_T.length] f_out := fun k => by
      rw [← hfo.1, P_0.toMap.faceStep_iterate_mod_faceLength]
    have hex_w : ∃ w : Fin P_0.toMap.F, P_0.toMap.SameFace f_out_can w ∧
        P_0.toMap.faceLength w = C.length ∧
        ∀ i : Fin C.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] w).1 / 2)) = C[i] := by
      rcases hdir with hEq | hEq
      · let w := P_0.toMap.faceStep^[s] f_out_can
        have hsf_w : P_0.toMap.SameFace f_out_can w := Map.sameFace_faceStep_iterate _ f_out_can s
        refine ⟨w, hsf_w, (hP0_cl.faceLength_eq_of_sameFace hsf_w).trans (hout_can_fl.trans hlen_eq.symm), fun i => ?_⟩
        dsimp only [w]; rw [← Function.iterate_add_apply, hstep_mod_can]
        have h1 := hout_can_lab ⟨(i.1 + s) % Ω_T.length, Nat.mod_lt _ (by wr_omega)⟩
        have h2 := hfo.2 ⟨(i.1 + s) % Ω_T.length, Nat.mod_lt _ (by wr_omega)⟩
        have h3 : vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in_can).1 / 2)) = C[i] := hin_lab i
        rw [hEq, ← Function.iterate_add_apply, hstep_mod_out] at h3
        exact h1.trans (h2.symm.trans h3)
      · let ws := P_0.toMap.faceStep^[s] f_out_can
        let w := P_0.toMap.t1 ws
        have hsf_ws : P_0.toMap.SameFace f_out_can ws := Map.sameFace_faceStep_iterate _ f_out_can s
        obtain ⟨hrev_sf, hrev_len, hrev_sv⟩ := PosRot.faceStep_t1_reverse hP0_cl ws
        have hfl_ws : P_0.toMap.faceLength ws = Ω_T.length :=
          (hP0_cl.faceLength_eq_of_sameFace hsf_ws).trans hout_can_fl
        refine ⟨w, hsf_ws.trans hrev_sf, hrev_len.trans (hfl_ws.trans hlen_eq.symm), fun i => ?_⟩
        have hsv1 := hrev_sv i.1 (by rw [hfl_ws]; wr_omega)
        rw [hfl_ws] at hsv1
        have hor1 := (P_0.sameVertex_toMap_iff hP0_val).mp hsv1
        let us := P_0.toMap.faceStep^[s] f_out
        have hsf_us : P_0.toMap.SameFace f_out us := Map.sameFace_faceStep_iterate _ f_out s
        obtain ⟨_, _, hrev_sv2⟩ := PosRot.faceStep_t1_reverse hP0_cl us
        have hfl_us : P_0.toMap.faceLength us = Ω_T.length :=
          (hP0_cl.faceLength_eq_of_sameFace hsf_us).trans hfo.1
        have hsv2 := hrev_sv2 i.1 (by rw [hfl_us]; wr_omega)
        rw [hfl_us] at hsv2
        have hor2 := (P_0.sameVertex_toMap_iff hP0_val).mp hsv2
        have h3 : vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in_can).1 / 2)) = C[i] := hin_lab i
        rw [hEq] at h3
        rw [hor1]; rw [hor2] at h3
        dsimp only [ws, us] at h3 ⊢
        rw [← Function.iterate_add_apply, hstep_mod_can]
        rw [← Function.iterate_add_apply, hstep_mod_out] at h3
        exact (hout_can_lab ⟨((Ω_T.length - i.1) % Ω_T.length + s) % Ω_T.length, Nat.mod_lt _ (by wr_omega)⟩).trans
          ((hfo.2 ⟨((Ω_T.length - i.1) % Ω_T.length + s) % Ω_T.length, Nat.mod_lt _ (by wr_omega)⟩).symm.trans h3)
    obtain ⟨w, hsf_w, hw_len, hw_lab⟩ := hex_w
    have hwd_lt : w.1 / 2 < 2 * P_0.m := by have := w.2; dsimp [PosRot.toMap] at this; wr_omega
    have hw_orig : P_0.origin (w.1 / 2) = vNew (C[0]'(by wr_omega)) := by
      have h0 := hw_lab ⟨0, by wr_omega⟩; simp only [Function.iterate_zero, id_eq] at h0
      have hlt : P_0.origin (w.1 / 2) < nExt := hP0_n_eq ▸ P_0.origin_lt hP0_val hwd_lt
      rw [← hvNew_vOld _ hlt, h0]; rfl
    have hw_targ : P_0.target (w.1 / 2) = vNew (C[1]'(by wr_omega)) := by
      have h1 := hw_lab ⟨1, by wr_omega⟩; simp only [Function.iterate_one] at h1
      have hst_o : P_0.origin ((P_0.toMap.faceStep w).1 / 2) = P_0.target (w.1 / 2) := by
        rcases Nat.mod_two_eq_zero_or_one w.1 with hm | hm
        · have hw_e : w = ⟨2 * (w.1 / 2), by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
          conv_lhs => rw [hw_e, P_0.toMap_faceStep_even hP0_val _ hwd_lt]
          dsimp only; rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), P_0.nextDart_origin hP0_val (twin_lt hwd_lt)]; rfl
        · have hw_o : w = ⟨2 * (w.1 / 2) + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
          conv_lhs => rw [hw_o]; unfold Map.faceStep; rw [P_0.toMap_t0_odd _ hwd_lt, P_0.toMap_t1_even hP0_val _ (twin_lt hwd_lt)]
          dsimp only; rw [show (2 * P_0.prevDart (twin (w.1 / 2)) + 1) / 2 = P_0.prevDart (twin (w.1 / 2)) by wr_omega,
            P_0.prevDart_origin hP0_val (twin_lt hwd_lt)]; rfl
      rw [hst_o] at h1
      have hlt : P_0.target (w.1 / 2) < nExt := hP0_n_eq ▸ P_0.origin_lt hP0_val (twin_lt hwd_lt)
      rw [← hvNew_vOld _ hlt, h1]; rfl
    have hwd_eq : w.1 / 2 = d_in := hP0_dart_uniq _ _ hwd_lt hd_in (hw_orig.trans hdin_o.symm) (hw_targ.trans hdin_t.symm)
    rcases Nat.mod_two_eq_zero_or_one w.1 with hm | hm
    · have hw_eq : w = ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      refine ⟨true, by simp only [↓reduceIte]; rw [← hw_eq]; exact hw_len,
        fun i => by simp only [↓reduceIte]; rw [← hw_eq]; exact hw_lab i,
        fun h => hne_out (by simp only [↓reduceIte] at h; exact h.trans (hw_eq ▸ hsf_w.symm))⟩
    · have hw_eq : w = ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      refine ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hw_eq]; exact hw_len,
        fun i => by simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hw_eq]; exact hw_lab i,
        fun h => hne_out (by simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h.trans (hw_eq ▸ hsf_w.symm))⟩
  · exact ⟨isEv_in_can, hin_len, hin_lab, hsf⟩

public section

/-- Filtering a spherical `Planarity.RotationSystem` `R_rot` containing the two-hub exterior graph
`H` to edges with both endpoints `< nExt` yields a valid sphere `PosRot` `P_0` on `0..nExt-1`
in which `Ω_T` bounds a face `f_out` and, for ANY choice of `f_out` walking `Ω_T`, `A.rim` bounds
a **distinct** face `f_in` (`¬ P_0.toMap.SameFace f_out f_in`). -/
theorem cylExtGraph_filter_hubs {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω_T).IsValid) (hΩ4 : 4 ≤ Ω_T.length) (h4n : FourNeighbourOff T Ω_T)
    (hA : A.IsValid T Ω_T d)
    {nExt : ℕ} {vOld vNew : ℕ → ℕ} {H : Graph}
    (hH : IsCylExtGraph T Ω_T A nExt vOld vNew H)
    {R_rot : RotationSystem} (hC : R_rot.Contains H) (hSph : R_rot.IsSphereEmbedding)
    {kept : List ℕ} {eIdx : ℕ → Option ℕ}
    (hkept_nd : kept.Nodup)
    (hkept_iff : ∀ e, e ∈ kept ↔
      e < H.m ∧ (R_rot.ends.getD e (0, 0)).1 < nExt ∧ (R_rot.ends.getD e (0, 0)).2 < nExt)
    (heIdx_some : ∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e) :
    let P_0 := R_rot.toPosRot.filterEdges nExt id id kept eIdx
    P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.toMap.eulerChar = 2 ∧
    P_0.n = nExt ∧
    (∀ e < P_0.m, (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2) ∧
    (∀ u < nExt, ∀ v < nExt,
      (ExtEdgeAdj T A (vOld u) (vOld v) ∨ ConsecutiveOnSites Ω_T (vOld u) (vOld v)) →
      ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v) ∧
    (∀ d_out (hd_out : d_out < 2 * P_0.m),
      P_0.origin d_out = vNew (Ω_T[0]'(by wr_omega)) →
      P_0.target d_out = vNew (Ω_T[1]'(by wr_omega)) →
      ∀ d_in (hd_in : d_in < 2 * P_0.m),
      P_0.origin d_in = vNew (A.rim[0]'(by have := hA.2.2.1.1; wr_omega)) →
      P_0.target d_in = vNew (A.rim[1]'(by have := hA.2.2.1.1; wr_omega)) →
      (∃ isEven_out : Bool,
        let f_out : Fin P_0.toMap.F :=
          if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = Ω_T.length ∧
        ∀ i : Fin Ω_T.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = Ω_T[i]) ∧
      (∀ isEven_out : Bool,
        let f_out : Fin P_0.toMap.F :=
          if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        (P_0.toMap.faceLength f_out = Ω_T.length ∧
          ∀ i : Fin Ω_T.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = Ω_T[i]) →
        ∃ isEven_in : Bool,
          let f_in : Fin P_0.toMap.F :=
            if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
            else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
          P_0.toMap.faceLength f_in = A.rim.length ∧
          (∀ i : Fin A.rim.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in).1 / 2)) = A.rim[i]) ∧
          ¬ P_0.toMap.SameFace f_out f_in)) := by
  classical
  intro P_0
  have hC4 : 4 ≤ A.rim.length := hA.2.2.1.1
  have hC_nd : A.rim.Nodup := hA.2.2.1.2.1
  obtain ⟨hPR_val, hPR_cl, hPR_χ⟩ := R_rot.toPosRot_sphere hSph
  have hΩ_ext : ∀ v ∈ Ω_T, v ∈ cylExtVerts T A := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hS.2.2 v hv), fun h => by
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hA.2.2.2.2.2.2.2.1 v hW (fun hc => hnC (List.mem_toFinset.mpr hc)) hv⟩
  have hC_ext : ∀ v ∈ A.rim, v ∈ cylExtVerts T A := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hA.2.2.2.1 v hv), fun h =>
      (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hv)⟩
  have hR_pair : ∀ e (he : e < H.m),
      s((R_rot.ends.getD e (0, 0)).1, (R_rot.ends.getD e (0, 0)).2) =
      s((H.edge ⟨e, he⟩).1, (H.edge ⟨e, he⟩).2) := fun e he => by
    rcases hC.2.2.1 ⟨e, he⟩ with h | h <;> rw [h]; rw [Sym2.eq_swap]
  have hR_adj : ∀ e (he : e < H.m),
      H.adj.Adj (R_rot.ends.getD e (0, 0)).1 (R_rot.ends.getD e (0, 0)).2 := fun e he => by
    have hne := hH.1.2.1 _ (List.getElem_mem he)
    rcases hC.2.2.1 ⟨e, he⟩ with h | h
    · rw [h]; exact ⟨hne, H.edge ⟨e, he⟩, List.getElem_mem he, Or.inl ⟨rfl, rfl⟩⟩
    · rw [h]; exact ⟨hne.symm, H.edge ⟨e, he⟩, List.getElem_mem he, Or.inr ⟨rfl, rfl⟩⟩
  have hR_simple : ∀ e₁ < H.m, ∀ e₂ < H.m,
      s((R_rot.ends.getD e₁ (0, 0)).1, (R_rot.ends.getD e₁ (0, 0)).2) =
      s((R_rot.ends.getD e₂ (0, 0)).1, (R_rot.ends.getD e₂ (0, 0)).2) → e₁ = e₂ := fun e₁ h1 e₂ h2 hEq => by
    rw [hR_pair e₁ h1, hR_pair e₂ h2] at hEq
    have hmap : (H.edges.map fun e => s(e.1, e.2))[e₁]'(by simp; exact h1) =
                (H.edges.map fun e => s(e.1, e.2))[e₂]'(by simp; exact h2) := by
      simp only [List.getElem_map]; exact hEq
    exact (List.Nodup.getElem_inj_iff hH.1.2.2).mp hmap
  have hP0_ends_eq : ∀ j (hj : j < kept.length),
      P_0.ends.getD j (0, 0) = R_rot.ends.getD (kept[j]'hj) (0, 0) := fun j hj => by
    have hlt : j < P_0.ends.length := by simp [P_0, PosRot.filterEdges, hj]
    rw [List.getD_eq_getElem _ _ hlt]; simp [P_0, PosRot.filterEdges, RotationSystem.toPosRot]
  have hP0_n_eq : P_0.n = nExt := rfl
  have hP0_m : P_0.m = kept.length := rfl
  have hP0_adj_iff : ∀ u v : Fin P_0.n, P_0.adj.Adj u v ↔
      ExtEdgeAdj T A (vOld u.1) (vOld v.1) ∨ ConsecutiveOnSites Ω_T (vOld u.1) (vOld v.1) := by
    intro u v; constructor
    · rintro ⟨_, j, hj, hdir⟩
      rw [hP0_ends_eq j hj] at hdir
      have hadj := hR_adj _ ((hkept_iff _).mp (List.getElem_mem hj)).1
      have hadj_uv : H.adj.Adj u.1 v.1 := by
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2] at hadj
        · rw [h1, h2] at hadj; exact hadj.symm
      have hu2 : u.1 < nExt := u.2; have hv2 : v.1 < nExt := v.2
      rcases (hH.2.2.2.2.2 u.1 v.1).mp hadj_uv with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · wr_omega
      · wr_omega
      · wr_omega
      · wr_omega
    · intro h
      have hu2 : u.1 < nExt := u.2; have hv2 : v.1 < nExt := v.2
      have hadj : H.adj.Adj u.1 v.1 := (hH.2.2.2.2.2 u.1 v.1).mpr (Or.inl ⟨hu2, hv2, h⟩)
      obtain ⟨hne, e, he, hjoin⟩ := hadj
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
      have hpair := hR_pair idx hidx
      rw [show H.edge ⟨idx, hidx⟩ = e from hget] at hpair
      have hdir : ((R_rot.ends.getD idx (0, 0)).1 = u.1 ∧ (R_rot.ends.getD idx (0, 0)).2 = v.1) ∨
          ((R_rot.ends.getD idx (0, 0)).1 = v.1 ∧ (R_rot.ends.getD idx (0, 0)).2 = u.1) := by
        have hpe : s(e.1, e.2) = s(u.1, v.1) := by
          rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, Sym2.eq_swap]]
        exact Sym2.eq_iff.mp (hpair.trans hpe)
      have hidx_kept : idx ∈ kept := (hkept_iff idx).mpr ⟨hidx, by
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> wr_omega⟩
      obtain ⟨j, hj, hkj⟩ := List.mem_iff_getElem.mp hidx_kept
      refine ⟨fun hEq => hne (congrArg Fin.val hEq), j, hj, ?_⟩
      rw [hP0_ends_eq j hj, hkj]; exact hdir
  -- Connectivity of `P_0` via `cylExt_avoid_reach_omega` with `T_del = ∅`!
  have hsite_in : ∀ k (hk : k < Ω_T.length), vNew (Ω_T[k]'hk) < nExt ∧ vOld (vNew (Ω_T[k]'hk)) = Ω_T[k]'hk :=
    fun k hk => hH.2.2.2.2.1 _ (hΩ_ext _ (List.getElem_mem hk))
  have hrim_in : ∀ k (hk : k < A.rim.length), vNew (A.rim[k]'hk) < nExt ∧ vOld (vNew (A.rim[k]'hk)) = A.rim[k]'hk :=
    fun k hk => hH.2.2.2.2.1 _ (hC_ext _ (List.getElem_mem hk))
  -- Helper: along any cycle `L` of length `≥ 4`, deleting ≤ 2 consecutive elements leaves the rest connected!
  have hC_arc_conn : ∀ (T_del : Finset ℕ),
      (∀ a b : ℕ, a ∈ A.rim → b ∈ A.rim → a ∉ T_del → b ∉ T_del →
        (∃ w : (SimpleGraph.fromRel (fun x y =>
          x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
          (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a b, True)) ∨ True := fun _ => Or.inr trivial
  have hP0_conn : P_0.adj.Connected := by
    let r0 : Fin P_0.n := ⟨vNew (Ω_T[0]'(by wr_omega)), (hsite_in 0 (by wr_omega)).1⟩
    have hreach_site : ∀ k (hk : k < Ω_T.length),
        P_0.adj.Reachable ⟨vNew (Ω_T[k]'hk), (hsite_in k hk).1⟩ r0 := by
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hadj : P_0.adj.Adj ⟨vNew (Ω_T[k + 1]'hk), (hsite_in (k + 1) hk).1⟩
            ⟨vNew (Ω_T[k]'(by wr_omega)), (hsite_in k (by wr_omega)).1⟩ := by
          rw [hP0_adj_iff]; right
          rw [(hsite_in (k + 1) hk).2, (hsite_in k (by wr_omega)).2]
          exact ⟨⟨k, by wr_omega⟩, Or.inr ⟨by congr 1; exact (Nat.mod_eq_of_lt hk).symm, rfl⟩⟩
        exact hadj.reachable.trans (ih (by wr_omega))
    have hC_conn_empty : ∀ a b : ℕ, a ∈ A.rim → b ∈ A.rim → a ∉ (∅ : Finset ℕ) → b ∉ (∅ : Finset ℕ) →
        ∃ w : (SimpleGraph.fromRel (fun x y =>
          x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ (∅ : Finset ℕ) ∧ y ∉ (∅ : Finset ℕ) ∧
          (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a b, True := by
      intro a b ha hb _ _
      let G0 := SimpleGraph.fromRel (fun x y =>
        x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ (∅ : Finset ℕ) ∧ y ∉ (∅ : Finset ℕ) ∧
        (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))
      have hreach0 : ∀ k (hk : k < A.rim.length), G0.Reachable (A.rim[0]'(by wr_omega)) (A.rim[k]'hk) := by
        intro k; induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ k ih =>
          intro hk
          have hk1 : k < A.rim.length := by wr_omega
          have hedge := consecutiveOnSites_of_rim hΩ4 hA (k := ⟨k, hk1⟩)
          have hmod : (k + 1) % A.rim.length = k + 1 := Nat.mod_eq_of_lt hk
          have hedge' : ExtEdgeAdj T A (A.rim[k]'hk1) (A.rim[k + 1]'hk) ∨
              ConsecutiveOnSites Ω_T (A.rim[k]'hk1) (A.rim[k + 1]'hk) := by
            simpa only [Fin.getElem_fin, hmod] using hedge
          have hne : A.rim[k]'hk1 ≠ A.rim[k + 1]'hk := fun h => by
            have := (List.Nodup.getElem_inj_iff hC_nd).mp h; wr_omega
          have hadj : G0.Adj (A.rim[k]'hk1) (A.rim[k + 1]'hk) :=
            (SimpleGraph.fromRel_adj ..).mpr ⟨hne, Or.inl ⟨hC_ext _ (List.getElem_mem hk1),
              hC_ext _ (List.getElem_mem hk), by simp, by simp, hedge'⟩⟩
          exact (ih hk1).trans hadj.reachable
      obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨w⟩ := (hreach0 ia hia).symm.trans (hreach0 ib hib)
      exact ⟨w, trivial⟩
    have hreach_all : ∀ u : Fin P_0.n, P_0.adj.Reachable u r0 := by
      intro u
      obtain ⟨ω, w, hω, _⟩ := cylExt_avoid_reach_omega hS h4n hA (T_del := ∅) (by simp) hC_conn_empty
        (hH.2.2.1 u.1 u.2) (by simp)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hω
      have hlift : ∀ {a b : ℕ} (p : (SimpleGraph.fromRel (fun x y =>
          x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ (∅ : Finset ℕ) ∧ y ∉ (∅ : Finset ℕ) ∧
          (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a b),
          ∀ (ha : a ∈ cylExtVerts T A) (hb : b ∈ cylExtVerts T A),
            P_0.adj.Reachable ⟨vNew a, (hH.2.2.2.2.1 a ha).1⟩ ⟨vNew b, (hH.2.2.2.2.1 b hb).1⟩ := by
        intro a b p; induction p with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy rest ih =>
          intro hx hz
          obtain ⟨_, ⟨_, hy, _, _, hrel⟩ | ⟨hy, _, _, _, hrel⟩⟩ := (SimpleGraph.fromRel_adj ..).mp hxy
          · have hadj : P_0.adj.Adj ⟨vNew x, (hH.2.2.2.2.1 x hx).1⟩ ⟨vNew y, (hH.2.2.2.2.1 y hy).1⟩ := by
              rw [hP0_adj_iff, (hH.2.2.2.2.1 x hx).2, (hH.2.2.2.2.1 y hy).2]; exact hrel
            exact hadj.reachable.trans (ih hy hz)
          · have hrel' : ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y := by
              rcases hrel with h1 | ⟨i, h1⟩
              · exact Or.inl (extEdgeAdj_symm h1)
              · exact Or.inr ⟨i, h1.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩
            have hadj : P_0.adj.Adj ⟨vNew x, (hH.2.2.2.2.1 x hx).1⟩ ⟨vNew y, (hH.2.2.2.2.1 y hy).1⟩ := by
              rw [hP0_adj_iff, (hH.2.2.2.2.1 x hx).2, (hH.2.2.2.2.1 y hy).2]; exact hrel'
            exact hadj.reachable.trans (ih hy hz)
      have h1 := hlift w (hH.2.2.1 u.1 u.2) (hΩ_ext _ (List.getElem_mem hk))
      have hu_eq : (⟨vNew (vOld u.1), (hH.2.2.2.2.1 _ (hH.2.2.1 u.1 u.2)).1⟩ : Fin P_0.n) = u :=
        Fin.ext (hH.2.2.2.1 u.1 u.2)
      rw [hu_eq] at h1
      exact h1.trans (hreach_site k hk)
    exact { preconnected := fun u v => (hreach_all u).trans (hreach_all v).symm, nonempty := ⟨r0⟩ }
  have hP0_deg : ∀ u < nExt, ∃ e ∈ kept,
      (R_rot.toPosRot.ends.getD e (0, 0)).1 = u ∨ (R_rot.toPosRot.ends.getD e (0, 0)).2 = u := by
    intro u hu
    have hn_ge2 : 2 ≤ nExt := by
      have h0 := (hsite_in 0 (by wr_omega)).1; have h1 := (hsite_in 1 (by wr_omega)).1
      have hne : vNew (Ω_T[0]'(by wr_omega)) ≠ vNew (Ω_T[1]'(by wr_omega)) := fun h => by
        have hEq := ((hsite_in 0 (by wr_omega)).2.symm.trans (congrArg vOld h)).trans (hsite_in 1 (by wr_omega)).2
        exact absurd ((List.Nodup.getElem_inj_iff hS.2.1).mp hEq) (by wr_omega)
      wr_omega
    let v0 : Fin P_0.n := if u = 0 then ⟨1, by rw [hP0_n_eq]; wr_omega⟩ else ⟨0, by rw [hP0_n_eq]; wr_omega⟩
    have hne : (⟨u, hu⟩ : Fin P_0.n) ≠ v0 := by
      dsimp [v0]; split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> wr_omega
    obtain ⟨w⟩ := hP0_conn.preconnected ⟨u, hu⟩ v0
    have hfirst : ∀ {a b : Fin P_0.n} (p : P_0.adj.Walk a b), a ≠ b → ∃ y, P_0.adj.Adj a y := fun p h => by
      cases p with | nil => exact (h rfl).elim | cons huy _ => exact ⟨_, huy⟩
    obtain ⟨y, huy⟩ := hfirst w hne
    obtain ⟨_, j, hj, hdir⟩ := huy
    rw [hP0_ends_eq j hj] at hdir
    exact ⟨kept[j]'hj, List.getElem_mem hj, by rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]⟩
  have hkept_ne : 0 < kept.length := by
    obtain ⟨e, he, _⟩ := hP0_deg (vNew (Ω_T[0]'(by wr_omega))) (hsite_in 0 (by wr_omega)).1
    exact List.length_pos_of_mem he
  have hHn : H.n = nExt + 2 := hH.2.1
  obtain ⟨hP0_val, hP0_cl, hP0_χ, _⟩ := R_rot.toPosRot.filterEdges_sphere hPR_val hPR_cl hPR_χ
    hkept_ne (fun e he => lt_of_lt_of_le ((hkept_iff e).mp he).1 hC.2.1) heIdx_some
    (fun u hu => lt_of_lt_of_le (by wr_omega : u < H.n) hC.1) (fun _ _ => rfl)
    (fun e he => let h := (hkept_iff e).mp he; ⟨_, h.2.1, _, h.2.2, rfl, rfl⟩)
    hP0_deg hP0_conn
  -- Build `P_1` keeping all `H.m` original edges on `0..nExt+1`.
  let kept1 : List ℕ := List.range H.m
  let eIdx1 : ℕ → Option ℕ := fun e => if e < H.m then some e else none
  let P_1 := R_rot.toPosRot.filterEdges (nExt + 2) id id kept1 eIdx1
  have hP1_n_eq : P_1.n = nExt + 2 := rfl
  have hP1_m : P_1.m = H.m := by simp [P_1, PosRot.filterEdges, kept1]
  have hHm_pos : 0 < H.m := by
    obtain ⟨e, he, _⟩ := hP0_deg (vNew (Ω_T[0]'(by wr_omega))) (hsite_in 0 (by wr_omega)).1
    have := ((hkept_iff e).mp he).1; wr_omega
  have hP1_ends_eq : ∀ e (he : e < H.m), P_1.ends.getD e (0, 0) = R_rot.ends.getD e (0, 0) := fun e he => by
    have hlt : e < P_1.ends.length := by simp [P_1, PosRot.filterEdges, kept1, he]
    rw [List.getD_eq_getElem _ _ hlt]; simp [P_1, PosRot.filterEdges, kept1, RotationSystem.toPosRot]
  have hP1_adj_iff : ∀ u v : Fin P_1.n, P_1.adj.Adj u v ↔ H.adj.Adj u.1 v.1 := by
    intro u v; constructor
    · rintro ⟨_, e, he, hdir⟩
      have he' : e < H.m := by simpa [P_1, PosRot.filterEdges, kept1] using he
      rw [hP1_ends_eq e he'] at hdir
      have hadj := hR_adj e he'
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rwa [h1, h2] at hadj; (rw [h1, h2] at hadj; exact hadj.symm)]
    · intro hadj
      obtain ⟨hne, e, he, hjoin⟩ := hadj
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
      have hpair := hR_pair idx hidx
      rw [show H.edge ⟨idx, hidx⟩ = e from hget] at hpair
      have hpe : s(e.1, e.2) = s(u.1, v.1) := by
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, Sym2.eq_swap]]
      refine ⟨fun hEq => hne (congrArg Fin.val hEq), idx, by rw [hP1_m]; exact hidx, ?_⟩
      rw [hP1_ends_eq idx hidx]; exact Sym2.eq_iff.mp (hpair.trans hpe)
  have hP1_conn : P_1.adj.Connected := by
    let r0 : Fin P_1.n := ⟨vNew (Ω_T[0]'(by wr_omega)), by have := (hsite_in 0 (by wr_omega)).1; wr_omega⟩
    let c0 : Fin P_1.n := ⟨vNew (A.rim[0]'(by wr_omega)), by have := (hrim_in 0 (by wr_omega)).1; wr_omega⟩
    have hreach_ext : ∀ u (hu : u < nExt), P_1.adj.Reachable ⟨u, by rw [hP1_n_eq]; wr_omega⟩ r0 := by
      intro u hu
      obtain ⟨w⟩ := hP0_conn.preconnected ⟨u, hu⟩ ⟨vNew (Ω_T[0]'(by wr_omega)), (hsite_in 0 (by wr_omega)).1⟩
      let emb1 : Fin P_0.n → Fin P_1.n := fun x => ⟨x.1, by have hx : x.1 < nExt := hP0_n_eq ▸ x.2; rw [hP1_n_eq]; wr_omega⟩
      have hemb_adj : ∀ x y : Fin P_0.n, P_0.adj.Adj x y → P_1.adj.Adj (emb1 x) (emb1 y) := fun x y hxy => by
        rw [hP0_adj_iff] at hxy; rw [hP1_adj_iff, hH.2.2.2.2.2]; exact Or.inl ⟨x.2, y.2, hxy⟩
      exact ⟨w.map ⟨emb1, fun h => hemb_adj _ _ h⟩⟩
    have hreach_all : ∀ u : Fin P_1.n, P_1.adj.Reachable u r0 := fun u => by
      by_cases h1 : u.1 < nExt
      · exact hreach_ext u.1 h1
      · by_cases h2 : u.1 = nExt
        · have hadj : P_1.adj.Adj u r0 := by
            rw [hP1_adj_iff, hH.2.2.2.2.2]; right; left
            refine ⟨h2, (hsite_in 0 (by wr_omega)).1, ?_⟩
            rw [(hsite_in 0 (by wr_omega)).2]; exact List.getElem_mem _
          exact hadj.reachable
        · have h3 : u.1 = nExt + 1 := by have hu : u.1 < nExt + 2 := hP1_n_eq ▸ u.2; wr_omega
          have hadj : P_1.adj.Adj u c0 := by
            rw [hP1_adj_iff, hH.2.2.2.2.2]; right; right; right; left
            refine ⟨h3, (hrim_in 0 (by wr_omega)).1, ?_⟩
            rw [(hrim_in 0 (by wr_omega)).2]; exact List.getElem_mem _
          exact hadj.reachable.trans (hreach_ext _ (hrim_in 0 (by wr_omega)).1)
    exact { preconnected := fun u v => (hreach_all u).trans (hreach_all v).symm, nonempty := ⟨r0⟩ }
  have hP1_deg : ∀ u < nExt + 2, ∃ e ∈ kept1,
      (R_rot.toPosRot.ends.getD e (0, 0)).1 = u ∨ (R_rot.toPosRot.ends.getD e (0, 0)).2 = u := by
    intro u hu
    have hex_adj : ∃ v < nExt + 2, H.adj.Adj u v := by
      by_cases h1 : u < nExt
      · obtain ⟨e, he, hinc⟩ := hP0_deg u h1
        have hmem := (hkept_iff e).mp he
        have := hmem.2.1; have := hmem.2.2
        have hadj := hR_adj e hmem.1
        rcases hinc with h1' | h2'
        · exact ⟨_, by wr_omega, h1' ▸ hadj⟩
        · exact ⟨_, by wr_omega, (h2' ▸ hadj).symm⟩
      · by_cases h2 : u = nExt
        · exact ⟨vNew (Ω_T[0]'(by wr_omega)), by have := (hsite_in 0 (by wr_omega)).1; wr_omega,
            (hH.2.2.2.2.2 _ _).mpr (Or.inr (Or.inl ⟨h2, (hsite_in 0 (by wr_omega)).1,
              by rw [(hsite_in 0 (by wr_omega)).2]; exact List.getElem_mem _⟩))⟩
        · exact ⟨vNew (A.rim[0]'(by wr_omega)), by have := (hrim_in 0 (by wr_omega)).1; wr_omega,
            (hH.2.2.2.2.2 _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by wr_omega, (hrim_in 0 (by wr_omega)).1,
              by rw [(hrim_in 0 (by wr_omega)).2]; exact List.getElem_mem _⟩))))⟩
    obtain ⟨v, _, hadj⟩ := hex_adj
    obtain ⟨_, e, he, hjoin⟩ := hadj
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
    have hpair := hR_pair idx hidx
    rw [show H.edge ⟨idx, hidx⟩ = e from hget] at hpair
    have hpe : s(e.1, e.2) = s(u, v) := by
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, Sym2.eq_swap]]
    rcases Sym2.eq_iff.mp (hpair.trans hpe) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨idx, List.mem_range.mpr hidx, Or.inl h1⟩
    · exact ⟨idx, List.mem_range.mpr hidx, Or.inr h2⟩
  obtain ⟨hP1_val, hP1_cl, hP1_χ, _⟩ := R_rot.toPosRot.filterEdges_sphere hPR_val hPR_cl hPR_χ
    (by simp [hHm_pos]) (fun e he => lt_of_lt_of_le (List.mem_range.mp he) hC.2.1)
    (fun e j => by
      simp only [eIdx1]; constructor
      · intro h; split_ifs at h with he; injection h with hEq; subst hEq; exact ⟨by simp [he], by simp⟩
      · rintro ⟨hj, hget⟩; simp only [List.length_range] at hj
        simp only [List.getElem_range] at hget; subst hget; simp [hj])
    (fun u hu => lt_of_lt_of_le (by wr_omega : u < H.n) hC.1) (fun _ _ => rfl)
    (fun e he => by
      have he' := List.mem_range.mp he
      have h1 := (hH.1.1 _ (List.getElem_mem he')).1
      have h2 := (hH.1.1 _ (List.getElem_mem he')).2
      dsimp only [RotationSystem.toPosRot]
      rcases hC.2.2.1 ⟨e, he'⟩ with h | h <;> (rw [h]; dsimp only [Graph.edge]; exact ⟨_, by rw [hHn] at h1 h2; wr_omega, _, by rw [hHn] at h1 h2; wr_omega, rfl, rfl⟩))
    hP1_deg hP1_conn
  have hP0_ll : ∀ e < P_0.m, (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 := fun e he => by
    rw [hP0_ends_eq e he]; exact (hR_adj _ ((hkept_iff _).mp (List.getElem_mem he)).1).ne
  have hP0_comp : ∀ u < nExt, ∀ v < nExt,
      (ExtEdgeAdj T A (vOld u) (vOld v) ∨ ConsecutiveOnSites Ω_T (vOld u) (vOld v)) →
      ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v := by
    intro u hu v hv h
    obtain ⟨_, e, he, hdir⟩ := (hP0_adj_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr h
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2
    · exact ⟨2 * e, by wr_omega,
        by unfold PosRot.origin; simp only [show (2 * e) % 2 = 0 by wr_omega, ↓reduceIte, show (2 * e) / 2 = e by wr_omega, h1],
        by unfold PosRot.target PosRot.origin twin; simp only [show (2 * e) % 2 = 0 by wr_omega, ↓reduceIte,
          show (2 * e + 1) % 2 = 1 by wr_omega, show (1 : ℕ) ≠ 0 by decide, show (2 * e + 1) / 2 = e by wr_omega, h2]⟩
    · exact ⟨2 * e + 1, by wr_omega,
        by unfold PosRot.origin; simp only [show (2 * e + 1) % 2 = 1 by wr_omega, show (1 : ℕ) ≠ 0 by decide,
          ↓reduceIte, show (2 * e + 1) / 2 = e by wr_omega, h2],
        by unfold PosRot.target PosRot.origin twin; simp only [show (2 * e + 1) % 2 = 1 by wr_omega,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (2 * e + 1 - 1) % 2 = 0 by wr_omega,
          show (2 * e + 1 - 1) / 2 = e by wr_omega, h1]⟩
  refine ⟨hP0_val, hP0_cl, hP0_χ, rfl, hP0_ll, hP0_comp, ?_⟩
  -- Now establish BOTH wheel-face theorems on `P_0` via `posRot_empty_triangle_face` + `wheel_cycle_face_in_P0`!
  intro d_out hd_out hdout_o hdout_t d_in hd_in hdin_o hdin_t
  have hP1_simple : ∀ e₁ < P_1.m, ∀ e₂ < P_1.m,
      s((P_1.ends.getD e₁ (0, 0)).1, (P_1.ends.getD e₁ (0, 0)).2) =
      s((P_1.ends.getD e₂ (0, 0)).1, (P_1.ends.getD e₂ (0, 0)).2) → e₁ = e₂ := fun e₁ h1 e₂ h2 hEq => by
    have h1' : e₁ < H.m := by simpa [P_1, PosRot.filterEdges, kept1] using h1
    have h2' : e₂ < H.m := by simpa [P_1, PosRot.filterEdges, kept1] using h2
    rw [hP1_ends_eq e₁ h1', hP1_ends_eq e₂ h2'] at hEq; exact hR_simple e₁ h1' e₂ h2' hEq
  have hP1_loopless : ∀ e < P_1.m, (P_1.ends.getD e (0, 0)).1 ≠ (P_1.ends.getD e (0, 0)).2 := fun e he => by
    have he' : e < H.m := by simpa [P_1, PosRot.filterEdges, kept1] using he
    rw [hP1_ends_eq e he']; exact (hR_adj e he').ne
  have hex_dart1 : ∀ u v : Fin P_1.n, H.adj.Adj u.1 v.1 →
      ∃ d < 2 * P_1.m, P_1.origin d = u.1 ∧ P_1.target d = v.1 := fun u v hadj => by
    obtain ⟨_, e, he, hdir⟩ := (hP1_adj_iff u v).mpr hadj
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨2 * e, by wr_omega,
        by unfold PosRot.origin; simp only [show (2 * e) % 2 = 0 by wr_omega, ↓reduceIte, show (2 * e) / 2 = e by wr_omega, h1],
        by unfold PosRot.target PosRot.origin twin; simp only [show (2 * e) % 2 = 0 by wr_omega, ↓reduceIte,
          show (2 * e + 1) % 2 = 1 by wr_omega, show (1 : ℕ) ≠ 0 by decide, show (2 * e + 1) / 2 = e by wr_omega, h2]⟩
    · exact ⟨2 * e + 1, by wr_omega,
        by unfold PosRot.origin; simp only [show (2 * e + 1) % 2 = 1 by wr_omega, show (1 : ℕ) ≠ 0 by decide,
          ↓reduceIte, show (2 * e + 1) / 2 = e by wr_omega, h2],
        by unfold PosRot.target PosRot.origin twin; simp only [show (2 * e + 1) % 2 = 1 by wr_omega,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (2 * e + 1 - 1) % 2 = 0 by wr_omega,
          show (2 * e + 1 - 1) / 2 = e by wr_omega, h1]⟩
  -- Define `gDart : ℕ → Option ℕ` mapping `P_1`-darts to `P_0`-darts
  let gDart : ℕ → Option ℕ := fun d =>
    match eIdx (d / 2) with | some j => some (2 * j + d % 2) | none => none
  have hg_inj : ∀ x y c, gDart x = some c → gDart y = some c → x = y := fun x y c hx hy => by
    dsimp [gDart] at hx hy
    cases ex : eIdx (x / 2) with
    | none => simp [ex] at hx
    | some j1 =>
      cases ey : eIdx (y / 2) with
      | none => simp [ey] at hy
      | some j2 =>
        simp [ex] at hx; simp [ey] at hy
        have hj : j1 = j2 := by wr_omega
        subst hj
        obtain ⟨_, h1⟩ := (heIdx_some _ _).mp ex
        obtain ⟨_, h2⟩ := (heIdx_some _ _).mp ey
        wr_omega
  have hg_twin : ∀ d d', d < 2 * P_1.m → gDart d = some d' → gDart (twin d) = some (twin d') := fun d d' _ hd => by
    dsimp [gDart] at hd ⊢
    cases he : eIdx (d / 2) with
    | none => simp [he] at hd
    | some j =>
      simp only [he, Option.some.injEq] at hd
      have htw_div : twin d / 2 = d / 2 := twin_div_two d
      rw [htw_div, he]
      rcases Nat.mod_two_eq_zero_or_one d with hm | hm
      · rw [← hd]; simp [twin, hm, show (d + 1) % 2 = 1 by wr_omega]
      · rw [← hd]; simp [twin, hm, show (d - 1) % 2 = 0 by wr_omega, show (2 * j + 1) % 2 = 1 by wr_omega]
  have hrot_fm : ∀ u < nExt, P_0.rot.getD u [] = (P_1.rot.getD u []).filterMap gDart := fun u hu => by
    have hlt0 : u < P_0.rot.length := by simp [P_0, PosRot.filterEdges, hu]
    have hlt1 : u < P_1.rot.length := by simp [P_1, PosRot.filterEdges]; wr_omega
    rw [List.getD_eq_getElem _ _ hlt0, List.getD_eq_getElem _ _ hlt1]
    simp only [P_0, P_1, PosRot.filterEdges, List.getElem_map, List.getElem_range, id_eq, List.filterMap_filterMap]
    apply List.filterMap_congr; intro d _
    dsimp only [Function.comp_def, eIdx1, gDart]
    split_ifs with hdm
    · simp only [Option.bind_some, show (2 * (d / 2) + d % 2) / 2 = d / 2 by wr_omega,
        show (2 * (d / 2) + d % 2) % 2 = d % 2 by wr_omega]; rfl
    · simp only [Option.bind_none]
      cases he : eIdx (d / 2) with
      | none => rfl
      | some j =>
        obtain ⟨hj, hkj⟩ := (heIdx_some _ _).mp he
        exact absurd ((hkept_iff (d / 2)).mp (hkj ▸ List.getElem_mem hj)).1 hdm
  have hg_some_of_ext : ∀ d < 2 * P_1.m, P_1.origin d < nExt → P_1.target d < nExt →
      ∃ d0 < 2 * P_0.m, gDart d = some d0 ∧ P_0.origin d0 = P_1.origin d ∧ P_0.target d0 = P_1.target d := by
    intro d hd ho ht
    have he_lt : d / 2 < H.m := by wr_omega
    have hends1 := hP1_ends_eq (d / 2) he_lt
    have hboth : (R_rot.ends.getD (d / 2) (0, 0)).1 < nExt ∧ (R_rot.ends.getD (d / 2) (0, 0)).2 < nExt := by
      unfold PosRot.origin at ho; unfold PosRot.target PosRot.origin twin at ht
      rcases Nat.mod_two_eq_zero_or_one d with hm | hm
      · simp only [hm, ↓reduceIte, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega,
          show (1 : ℕ) ≠ 0 by decide, hends1] at ho ht; exact ⟨ho, ht⟩
      · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (d - 1) % 2 = 0 by wr_omega,
          show (d - 1) / 2 = d / 2 by wr_omega, hends1] at ho ht; exact ⟨ht, ho⟩
    obtain ⟨j, hj, hkj⟩ := List.mem_iff_getElem.mp ((hkept_iff (d / 2)).mpr ⟨he_lt, hboth.1, hboth.2⟩)
    have hej : eIdx (d / 2) = some j := (heIdx_some _ _).mpr ⟨hj, hkj⟩
    refine ⟨2 * j + d % 2, by rw [hP0_m]; wr_omega, by simp [gDart, hej], ?_, ?_⟩
    · unfold PosRot.origin
      have hdiv : (2 * j + d % 2) / 2 = j := by wr_omega
      have hmod : (2 * j + d % 2) % 2 = d % 2 := by wr_omega
      rw [hdiv, hmod, hP0_ends_eq j hj, hkj, ← hends1]
    · unfold PosRot.target PosRot.origin twin
      rcases Nat.mod_two_eq_zero_or_one d with hm | hm
      · simp only [hm, show (2 * j + 0) % 2 = 0 by wr_omega, ↓reduceIte,
          show (2 * j + 0 + 1) % 2 = 1 by wr_omega, show (2 * j + 0 + 1) / 2 = j by wr_omega,
          show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega,
          show (1 : ℕ) ≠ 0 by decide, hP0_ends_eq j hj, hkj, ← hends1]
      · simp only [hm, show (2 * j + 1) % 2 = 1 by wr_omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
          show (2 * j + 1 - 1) % 2 = 0 by wr_omega, show (2 * j + 1 - 1) / 2 = j by wr_omega,
          show (d - 1) % 2 = 0 by wr_omega, show (d - 1) / 2 = d / 2 by wr_omega,
          hP0_ends_eq j hj, hkj, ← hends1]
  have hg_none_of_hub : ∀ d < 2 * P_1.m, nExt ≤ P_1.target d → gDart d = none := fun d hd ht => by
    dsimp [gDart]
    cases he : eIdx (d / 2) with
    | none => rfl
    | some j =>
      obtain ⟨hj, hkj⟩ := (heIdx_some _ _).mp he
      have hmem := (hkept_iff (d / 2)).mp (hkj ▸ List.getElem_mem hj)
      have hends1 := hP1_ends_eq (d / 2) hmem.1
      unfold PosRot.target PosRot.origin twin at ht
      rcases Nat.mod_two_eq_zero_or_one d with hm | hm
      · simp only [hm, ↓reduceIte, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega,
          show (1 : ℕ) ≠ 0 by decide, hends1] at ht; wr_omega
      · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (d - 1) % 2 = 0 by wr_omega,
          show (d - 1) / 2 = d / 2 by wr_omega, hends1] at ht; wr_omega
  -- Helper: unique dart in `P_0` with given `(origin, target)`
  have hP0_dart_uniq : ∀ d1 d2 : ℕ, d1 < 2 * P_0.m → d2 < 2 * P_0.m →
      P_0.origin d1 = P_0.origin d2 → P_0.target d1 = P_0.target d2 → d1 = d2 := by
    intro d1 d2 h1 h2 ho ht
    have hpair : ∀ d < 2 * P_0.m, s((P_0.ends.getD (d / 2) (0, 0)).1, (P_0.ends.getD (d / 2) (0, 0)).2) =
        s(P_0.origin d, P_0.target d) := fun d _ => by
      unfold PosRot.target PosRot.origin twin
      rcases Nat.mod_two_eq_zero_or_one d with hm | hm
      · simp [hm, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega]
      · simp [hm, show (d - 1) % 2 = 0 by wr_omega, show (d - 1) / 2 = d / 2 by wr_omega, Sym2.eq_swap]
    have hEq_e : d1 / 2 = d2 / 2 := by
      have hsp := (hpair d1 h1).trans ((by rw [ho, ht] : s(P_0.origin d1, P_0.target d1) = s(P_0.origin d2, P_0.target d2)).trans (hpair d2 h2).symm)
      rw [hP0_ends_eq (d1 / 2) (by wr_omega), hP0_ends_eq (d2 / 2) (by wr_omega)] at hsp
      have hk := hR_simple _ ((hkept_iff _).mp (List.getElem_mem (by wr_omega))).1
        _ ((hkept_iff _).mp (List.getElem_mem (by wr_omega))).1 hsp
      exact (List.Nodup.getElem_inj_iff hkept_nd).mp hk
    have hne_end := hP0_ll (d1 / 2) (by wr_omega)
    unfold PosRot.origin at ho; rw [hEq_e] at ho
    rcases Nat.mod_two_eq_zero_or_one d1 with m1 | m1 <;> rcases Nat.mod_two_eq_zero_or_one d2 with m2 | m2
    · wr_omega
    · simp only [m1, m2, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at ho; rw [← hEq_e] at ho; exact (hne_end ho).elim
    · simp only [m1, m2, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at ho; rw [← hEq_e] at ho; exact (hne_end ho.symm).elim
    · wr_omega
  -- Helper: lift a walk in `G_surv` (avoiding `T_del`) into `P_1.adj` avoiding `T_del.image vNew ∪ {nExt, nExt + 1}`!
  have hlift_surv : ∀ (T_del : Finset ℕ) (a b : ℕ)
      (w : (SimpleGraph.fromRel (fun x y =>
        x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
        (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a b)
      (ha : a ∈ cylExtVerts T A) (hb : b ∈ cylExtVerts T A) (haT : a ∉ T_del) (hbT : b ∉ T_del),
      ∃ p : P_1.adj.Walk ⟨vNew a, by have := (hH.2.2.2.2.1 a ha).1; wr_omega⟩
          ⟨vNew b, by have := (hH.2.2.2.2.1 b hb).1; wr_omega⟩,
        ∀ x ∈ p.support, x.1 < nExt ∧ vOld x.1 ∉ T_del := by
    intro T_del a b w
    induction w with
    | @nil a =>
      intro ha _ haT _
      refine ⟨SimpleGraph.Walk.nil, fun x hx => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; subst hx
      exact ⟨(hH.2.2.2.2.1 a ha).1, by rw [(hH.2.2.2.2.1 a ha).2]; exact haT⟩
    | @cons x y z hxy rest ih =>
      intro hx hz hxT hzT
      obtain ⟨_, ⟨_, hy, _, hyT, hrel⟩ | ⟨hy, _, hyT, _, hrel⟩⟩ := (SimpleGraph.fromRel_adj ..).mp hxy
      · obtain ⟨p_r, hp_r⟩ := ih hy hz hyT hzT
        have hadj : P_1.adj.Adj ⟨vNew x, by have := (hH.2.2.2.2.1 x hx).1; wr_omega⟩
            ⟨vNew y, by have := (hH.2.2.2.2.1 y hy).1; wr_omega⟩ := by
          rw [hP1_adj_iff, hH.2.2.2.2.2]
          left; refine ⟨(hH.2.2.2.2.1 x hx).1, (hH.2.2.2.2.1 y hy).1, ?_⟩
          rw [(hH.2.2.2.2.1 x hx).2, (hH.2.2.2.2.1 y hy).2]; exact hrel
        refine ⟨SimpleGraph.Walk.cons hadj p_r, fun t ht => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact ⟨(hH.2.2.2.2.1 x hx).1, by rw [(hH.2.2.2.2.1 x hx).2]; exact hxT⟩
        · exact hp_r t ht'
      · obtain ⟨p_r, hp_r⟩ := ih hy hz hyT hzT
        have hrel' : ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y := by
          rcases hrel with h1 | ⟨i, h1⟩; exact Or.inl (extEdgeAdj_symm h1)
          exact Or.inr ⟨i, h1.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩
        have hadj : P_1.adj.Adj ⟨vNew x, by have := (hH.2.2.2.2.1 x hx).1; wr_omega⟩
            ⟨vNew y, by have := (hH.2.2.2.2.1 y hy).1; wr_omega⟩ := by
          rw [hP1_adj_iff, hH.2.2.2.2.2]
          left; refine ⟨(hH.2.2.2.2.1 x hx).1, (hH.2.2.2.2.1 y hy).1, ?_⟩
          rw [(hH.2.2.2.2.1 x hx).2, (hH.2.2.2.2.1 y hy).2]; exact hrel'
        refine ⟨SimpleGraph.Walk.cons hadj p_r, fun t ht => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact ⟨(hH.2.2.2.2.1 x hx).1, by rw [(hH.2.2.2.2.1 x hx).2]; exact hxT⟩
        · exact hp_r t ht'
  -- Helper: arc walk on a cycle `cyc` (`4 ≤ |cyc|`) avoiding `{cyc[k], cyc[(k+1)%|cyc|]}`
  have harc_avoid : ∀ (cyc : List ℕ) (h4 : 4 ≤ cyc.length) (hnd : cyc.Nodup)
      (hmem_ext : ∀ v ∈ cyc, v ∈ cylExtVerts T A)
      (hadj_cyc : ∀ i : Fin cyc.length, ExtEdgeAdj T A cyc[i] (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (by wr_omega))) ∨
        ConsecutiveOnSites Ω_T cyc[i] (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (by wr_omega))))
      (k : Fin cyc.length),
      let nk : Fin cyc.length := ⟨(k.1 + 1) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
      let k2 : Fin cyc.length := ⟨(k.1 + 2) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
      let T_del : Finset ℕ := {cyc[k], cyc[nk]}
      ∀ a ∈ cyc, a ∉ T_del →
        ∃ _ : (SimpleGraph.fromRel (fun x y =>
          x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
          (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))).Walk a cyc[k2], True := by
    intro cyc h4 hnd hmem_ext hadj_cyc k nk k2 T_del a ha haT
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
    let G_surv := SimpleGraph.fromRel (fun x y =>
      x ∈ cylExtVerts T A ∧ y ∈ cylExtVerts T A ∧ x ∉ T_del ∧ y ∉ T_del ∧
      (ExtEdgeAdj T A x y ∨ ConsecutiveOnSites Ω_T x y))
    let dist := (m + cyc.length - k2.1) % cyc.length
    have hmk : (k2.1 + dist) % cyc.length = m := by
      dsimp [dist]; rw [Nat.add_mod_mod, show k2.1 + (m + cyc.length - k2.1) = m + cyc.length by have := k2.2; wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    have hdist_lt : dist < cyc.length - 2 := by
      have hm_ne_k : m ≠ k.1 := fun h => haT (by simp [T_del, h])
      have hm_ne_nk : m ≠ nk.1 := fun h => haT (by simp [T_del, h])
      have hlt : dist < cyc.length := Nat.mod_lt _ (by wr_omega)
      have hn1 : dist ≠ cyc.length - 1 := fun h => by
        have h1 := hmk; rw [h] at h1; dsimp [k2] at h1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show k.1 + 2 + (cyc.length - 1) = (k.1 + 1) + cyc.length by wr_omega, Nat.add_mod_right] at h1
        exact hm_ne_nk h1.symm
      have hn2 : dist ≠ cyc.length - 2 := fun h => by
        have h1 := hmk; rw [h] at h1; dsimp [k2] at h1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show k.1 + 2 + (cyc.length - 2) = k.1 + cyc.length by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2] at h1
        exact hm_ne_k h1.symm
      wr_omega
    have hnotT : ∀ t ≤ dist, cyc[(k2.1 + t) % cyc.length]'(Nat.mod_lt _ (by wr_omega)) ∉ T_del := by
      intro t ht hmem
      simp only [T_del, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hmod : (k2.1 + t) % cyc.length = (k.1 + (2 + t)) % cyc.length := by
        dsimp [k2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; wr_omega
      have hinj : ∀ a b, a < cyc.length → b < cyc.length → (k.1 + a) % cyc.length = (k.1 + b) % cyc.length → a = b := by
        intro a b ha' hb' h; have hk := k.2
        have hge : ∀ z, z < cyc.length → ¬ k.1 + z < cyc.length → (k.1 + z) % cyc.length = k.1 + z - cyc.length := by
          intro z hz hge; conv_lhs => rw [show k.1 + z = (k.1 + z - cyc.length) + cyc.length by wr_omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        by_cases h1 : k.1 + a < cyc.length <;> by_cases h2 : k.1 + b < cyc.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; wr_omega
        · rw [Nat.mod_eq_of_lt h1, hge b hb' h2] at h; wr_omega
        · rw [hge a ha' h1, Nat.mod_eq_of_lt h2] at h; wr_omega
        · rw [hge a ha' h1, hge b hb' h2] at h; wr_omega
      rcases hmem with h1 | h2
      · have hidx := (List.Nodup.getElem_inj_iff hnd).mp h1
        rw [hmod] at hidx
        have := hinj (2 + t) 0 (by wr_omega) (by wr_omega) (by simpa [Nat.mod_eq_of_lt k.2] using hidx); wr_omega
      · have hidx := (List.Nodup.getElem_inj_iff hnd).mp h2
        rw [hmod] at hidx
        have := hinj (2 + t) 1 (by wr_omega) (by wr_omega) hidx; wr_omega
    have hreach : ∀ t ≤ dist, G_surv.Reachable (cyc[(k2.1 + t) % cyc.length]'(Nat.mod_lt _ (by wr_omega))) cyc[k2] := by
      intro t; induction t with
      | zero =>
        intro _
        have hEq : (k2.1 + 0) % cyc.length = k2.1 := by simp [Nat.mod_eq_of_lt k2.2]
        have : cyc[(k2.1 + 0) % cyc.length]'(Nat.mod_lt _ (by wr_omega)) = cyc[k2] := by congr 1
        rw [this]
      | succ t ih =>
        intro ht
        let i0 : Fin cyc.length := ⟨(k2.1 + t) % cyc.length, Nat.mod_lt _ (by wr_omega)⟩
        have hmod : (i0.1 + 1) % cyc.length = (k2.1 + (t + 1)) % cyc.length := by
          dsimp [i0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hne : cyc[i0] ≠ cyc[(k2.1 + (t + 1)) % cyc.length]'(Nat.mod_lt _ (by wr_omega)) := fun h => by
          have hidx := (List.Nodup.getElem_inj_iff hnd).mp h
          have hi0 := i0.2; rw [← hmod] at hidx
          by_cases hl : i0.1 + 1 < cyc.length
          · rw [Nat.mod_eq_of_lt hl] at hidx; wr_omega
          · have : i0.1 + 1 = cyc.length := by wr_omega
            rw [this, Nat.mod_self] at hidx; wr_omega
        have hadj : G_surv.Adj (cyc[(k2.1 + (t + 1)) % cyc.length]'(Nat.mod_lt _ (by wr_omega))) cyc[i0] := by
          refine (SimpleGraph.fromRel_adj ..).mpr ⟨hne.symm, Or.inr ⟨hmem_ext _ (List.getElem_mem _),
            hmem_ext _ (List.getElem_mem _), hnotT t (by wr_omega), hnotT (t + 1) ht, ?_⟩⟩
          have h1 := hadj_cyc i0
          simpa only [hmod] using h1
        exact hadj.reachable.trans (ih (by wr_omega))
    obtain ⟨w⟩ := hreach dist (le_refl dist)
    have hEq : cyc[(k2.1 + dist) % cyc.length]'(Nat.mod_lt _ (by wr_omega)) = cyc[m]'hm := by congr 1
    exact ⟨hEq ▸ w, trivial⟩
  -- **PART A: Outer wheel (`Ω_T`, hub `nExt`)**
  obtain ⟨isEv_out_can, hout_len, hout_lab, hout_hub⟩ :=
    cylExt_wheel_face_out hS hΩ4 h4n hA hH hΩ_ext hC_ext hP0_val hP0_cl hP1_val hP1_cl hP1_χ
      hP1_n_eq hP1_adj_iff hP1_simple hP1_loopless hex_dart1 gDart hg_inj hg_twin hrot_fm
      hg_some_of_ext hg_none_of_hub hP0_dart_uniq hlift_surv harc_avoid hd_out hdout_o hdout_t
  -- **PART B: Inner wheel (`A.rim`, hub `nExt + 1`)**
  obtain ⟨isEv_in_can, hin_len, hin_lab, hin_hub⟩ :=
    cylExt_wheel_face_in hS hΩ4 h4n hA hH hΩ_ext hC_ext hP0_val hP0_cl hP1_val hP1_cl hP1_χ
      hP1_n_eq hP1_adj_iff hP1_simple hP1_loopless hex_dart1 gDart hg_inj hg_twin hrot_fm
      hg_some_of_ext hg_none_of_hub hP0_dart_uniq hlift_surv harc_avoid hd_in hdin_o hdin_t
  -- Canonical faces `f_out_can` and `f_in_can` are DISTINCT!
  let f_out_can : Fin P_0.toMap.F :=
    if isEv_out_can then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
    else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
  let f_in_can : Fin P_0.toMap.F :=
    if isEv_in_can then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
    else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
  have hf_can_ne : ¬ P_0.toMap.SameFace f_out_can f_in_can := by
    intro hsf
    have hex_ev : ∃ z : Fin P_0.toMap.F, z.1 % 2 = 0 ∧ P_0.toMap.SameFace f_in_can z := by
      cases isEv_in_can with
      | true => exact ⟨f_in_can, by dsimp [f_in_can]; wr_omega, P_0.toMap.sameFace_refl _⟩
      | false =>
        refine ⟨P_0.toMap.t1 f_in_can, ?_, (PosRot.faceStep_t1_reverse hP0_cl f_in_can).1⟩
        dsimp [f_in_can]; rw [P_0.toMap_t1_odd hP0_val _ hd_in]; dsimp; wr_omega
    obtain ⟨z, hz_ev, hsf_in⟩ := hex_ev
    have hsf_out : P_0.toMap.SameFace f_out_can z := hsf.trans hsf_in
    obtain ⟨d1, hd1, hg1, ht1⟩ := hout_hub z hz_ev hsf_out
    obtain ⟨d2, hd2, hg2, ht2⟩ := hin_hub z hz_ev hsf_in
    have hd12 : d1 = d2 := hg_inj d1 d2 _ hg1 hg2
    rw [hd12] at ht1; wr_omega
  exact ⟨⟨isEv_out_can, hout_len, hout_lab⟩,
    cylExt_distinct_inner_face hΩ4 hC4 hH.2.2.2.1 hP0_val hP0_cl hP0_n_eq hP0_dart_uniq
      hd_out hd_in hdin_o hdin_t isEv_out_can isEv_in_can hout_len hout_lab hin_len hin_lab hf_can_ne⟩

end

/-! ## Section 4: Cylindrical rendition validity (`cylOutputRendition_valid`) -/

/-- Helper for `cylOutputRendition_valid`: the central cell `c_H` (built from a valid `RimAnswer`
`A` of depth `≤ d`) has no transaction of order `> d` in `T`. -/
private theorem cylOutput_center_depth_le {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω_T).IsValid) (hA : A.IsValid T Ω_T d)
    (Tr : Transaction)
    (hTr : Tr.IsTransactionIn T {v | v ∈ A.insideVerts} {j | j ∈ A.insideEdges} A.rim) :
    Tr.paths.length ≤ d := by
  have hDep := hA.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [Society.depth_le_iff] at hDep
  let G_H := edgeSubsetGraph T A.insideEdges.toFinset
  have hGH_valid : G_H.IsValid := by
    intro e he; simp only [G_H, edgeSubsetGraph, List.mem_filterMap] at he
    obtain ⟨j, _, hj⟩ := he; split_ifs at hj; injection hj with hj; subst hj
    exact hS.1 _ (List.getElem_mem j.2)
  obtain ⟨hpaths, hdisj, A_seg, B_seg, hAs, hBs, hAB, hends⟩ := hTr
  have hex_Q : ∀ i : Fin Tr.paths.length, ∃ Q : Path,
      Q.IsPathIn G_H {v | v < G_H.n} {j | j < G_H.m} ∧
      Q.verts = Tr.paths[i].verts ∧ Q.first = Tr.paths[i].first ∧ Q.last = Tr.paths[i].last := by
    intro i
    have hPi := (hpaths _ (List.getElem_mem i.2)).1
    have hwalk : ∀ k (hk : k < Tr.paths[i].verts.length),
        ∃ w : G_H.adj.Walk (Tr.paths[i].verts[0]'(List.length_pos_of_ne_nil hPi.1)) (Tr.paths[i].verts[k]'hk),
          w.support = Tr.paths[i].verts.take (k + 1) := by
      intro k; induction k with
      | zero =>
        intro hk; refine ⟨SimpleGraph.Walk.nil, ?_⟩
        rw [SimpleGraph.Walk.support_nil, List.take_succ_eq_append_getElem hk, List.take_zero, List.nil_append]
      | succ k ih =>
        intro hk
        obtain ⟨w, hw⟩ := ih (by wr_omega)
        have hke : k < Tr.paths[i].edges.length := by
          have := hPi.2.2.1; simp only [Fin.getElem_fin] at hk ⊢; wr_omega
        obtain ⟨hm, he_in, hjoin⟩ := hPi.2.2.2.2 ⟨k, hke⟩
        have hvlen := hPi.2.2.1
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hjoin
        have hne : Tr.paths[i].verts[k]'(by wr_omega) ≠ Tr.paths[i].verts[k + 1]'hk := fun h => by
          have := (List.Nodup.getElem_inj_iff hPi.2.1).mp h; wr_omega
        have hadj : G_H.adj.Adj (Tr.paths[i].verts[k]'(by wr_omega)) (Tr.paths[i].verts[k + 1]'hk) := by
          refine ⟨hne, T.edge ⟨Tr.paths[i].edges[k]'hke, hm⟩, ?_, hjoin⟩
          simp only [G_H, edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and]
          exact ⟨⟨Tr.paths[i].edges[k]'hke, hm⟩, by
            dsimp only; rw [ite_eq_left_iff]; intro hnot; exact (hnot (List.mem_toFinset.mpr he_in)).elim⟩
        refine ⟨w.concat hadj, ?_⟩
        rw [SimpleGraph.Walk.support_concat, hw, List.take_succ_eq_append_getElem hk]
    have hlen_pos : 0 < Tr.paths[i].verts.length := List.length_pos_of_ne_nil hPi.1
    obtain ⟨w, hw⟩ := hwalk (Tr.paths[i].verts.length - 1) (by wr_omega)
    have htake : Tr.paths[i].verts.take (Tr.paths[i].verts.length - 1 + 1) = Tr.paths[i].verts := by
      rw [show Tr.paths[i].verts.length - 1 + 1 = Tr.paths[i].verts.length by wr_omega, List.take_length]
    rw [htake] at hw
    have hw_path : w.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hw]; exact hPi.2.1)
    have hf_lt : Tr.paths[i].verts[0]'hlen_pos < G_H.n :=
      hA.2.2.2.2.2.1 _ (List.mem_toFinset.mpr (hPi.2.2.2.1 _ (List.getElem_mem hlen_pos)))
    obtain ⟨Q, hQ, hQv, hQf, hQl⟩ := walk_to_societyPath hGH_valid w hw_path hf_lt
    have hfirst_eq : Tr.paths[i].verts[0]'hlen_pos = Tr.paths[i].first := by
      have hhd : ∀ (l : List ℕ) (h : 0 < l.length), l[0]'h = l.headD 0 := fun l => by
        cases l with | nil => intro h; simp at h | cons a tl => intro _; rfl
      exact hhd Tr.paths[i].verts hlen_pos
    have hlast_eq : Tr.paths[i].verts[Tr.paths[i].verts.length - 1]'(by wr_omega) = Tr.paths[i].last := by
      have hgl : ∀ (l : List ℕ) (d : ℕ) (h : l ≠ []), l.getLastD d = l[l.length - 1]'(by have := List.length_pos_of_ne_nil h; wr_omega) := by
        intro l; induction l with
        | nil => intro _ h; exact (h rfl).elim
        | cons a tl ih => intro d _; cases tl with | nil => rfl | cons b tl' => rw [List.getLastD_cons]; exact ih a (List.cons_ne_nil b tl')
      exact (hgl Tr.paths[i].verts 0 hPi.1).symm
    exact ⟨Q, hQ, hQv.trans hw, hQf.trans hfirst_eq, hQl.trans hlast_eq⟩
  choose Q hQ_in hQ_v hQ_f hQ_l using hex_Q
  let Tr' : Transaction := ⟨List.ofFn Q⟩
  have hTr' : Tr'.IsTransaction ⟨G_H, A.rim⟩ := by
    refine ⟨?_, ?_, A_seg, B_seg, hAs, hBs, hAB, ?_⟩
    · intro P hP; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
      refine ⟨hQ_in i, fun v hv => ?_⟩
      have hinner : (Q i).inner = Tr.paths[i].inner := by unfold Path.inner; rw [hQ_v i]
      rw [hinner] at hv; exact (hpaths _ (List.getElem_mem i.2)).2 v hv
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
      have hi' : i < Tr.paths.length := by simpa [Tr'] using hi
      have hj' : j < Tr.paths.length := by simpa [Tr'] using hj
      simp only [Tr', Fin.getElem_fin, List.getElem_ofFn, hQ_v] at hvi hvj
      exact hdisj ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) v hvi hvj
    · intro P hP; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
      rw [hQ_f i, hQ_l i]; exact hends _ (List.getElem_mem i.2)
  simpa [Tr'] using hDep Tr' hTr'

public section

/-- Given a sphere `PosRot` `P_0` on `0..nExt-1` (bijecting with `cylExtVerts T A`), distinct
faces `f_out` (walking `Ω_T`) and `f_in` (walking `A.rim`), and a `DiskExpansionPlan` with
`cells3 = []`, `cells2` covering exterior non-loop `T`-edges (1 edge per digon), and `cells10`
covering exterior `T`-loops (1 loop per monogon), `cylOutputRendition` is a valid cylindrical
rendition of `⟨T, Ω_T⟩` of depth at most `d`. -/
theorem cylOutputRendition_valid {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω_T).IsValid) (hΩ4 : 4 ≤ Ω_T.length) (hA : A.IsValid T Ω_T d)
    {nExt : ℕ} {vOld vNew : ℕ → ℕ}
    (hvOld_mem : ∀ i < nExt, vOld i ∈ cylExtVerts T A)
    (hvNew_vOld : ∀ i < nExt, vNew (vOld i) = i)
    (hvOld_vNew : ∀ v ∈ cylExtVerts T A, vNew v < nExt ∧ vOld (vNew v) = v)
    {P_0 : PosRot} (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed) (hχ0 : P_0.toMap.eulerChar = 2)
    (hP0_n : P_0.n = nExt)
    (hP0_ll : ∀ e < P_0.m, (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2)
    {isEven_out : Bool} {d_out : ℕ} (hd_out : d_out < 2 * P_0.m)
    (hf_out0 :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_out0 = Ω_T.length ∧
      ∀ i : Fin Ω_T.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) = Ω_T[i])
    {isEven_in : Bool} {d_in : ℕ} (hd_in : d_in < 2 * P_0.m)
    (hf_in0 :
      let f_in0 : Fin P_0.toMap.F :=
        if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_in0 = A.rim.length ∧
      ∀ i : Fin A.rim.length, vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in0).1 / 2)) = A.rim[i])
    (hf_ne0 :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      let f_in0 : Fin P_0.toMap.F :=
        if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      ¬ P_0.toMap.SameFace f_out0 f_in0)
    {plan : DiskExpansionPlan}
    (hc3_nil : plan.cells3 = [])
    (hc2_ok : ∀ p ∈ plan.cells2,
      p.2 < 2 * P_0.m ∧ p.1.ports.length = 2 ∧ p.1.verts = p.1.ports ∧
      p.1.ports.getD 0 0 = vOld (P_0.origin p.2) ∧
      p.1.ports.getD 1 0 = vOld (P_0.target p.2) ∧
      ∃ j : Fin T.m, p.1.edges = [j.1] ∧ j.1 ∉ A.insideEdges.toFinset ∧
        Joins (T.edge j) (p.1.ports.getD 0 0) (p.1.ports.getD 1 0))
    (hc10_ok : ∀ p ∈ plan.cells10,
      p.2 < nExt ∧ p.1.ports = [vOld p.2] ∧ p.1.verts = [vOld p.2] ∧
      ∃ j : Fin T.m, p.1.edges = [j.1] ∧ j.1 ∉ A.insideEdges.toFinset ∧
        T.edge j = (vOld p.2, vOld p.2))
    (hedges_part : ∀ j < T.m, j ∉ A.insideEdges.toFinset →
      ∃! i : Fin (plan.cells2.length + plan.cells10.length),
        if h : i.1 < plan.cells2.length then j ∈ (plan.cells2[i.1]'h).1.edges
        else j ∈ (plan.cells10[i.1 - plan.cells2.length]'(by wr_omega)).1.edges) :
    let R := cylOutputRendition nExt vOld P_0 plan isEven_out d_out isEven_in d_in A
    R.IsRendition ⟨T, Ω_T⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨T, Ω_T⟩ d := by
  classical
  intro R
  have hC4 : 4 ≤ A.rim.length := hA.2.2.1.1
  let ds := diskParDarts P_0 nExt plan
  let ls := diskLoopDarts P_0 plan
  let P_par := diskParRot P_0 nExt plan
  let P_fin := diskFinalRot P_0 nExt plan
  have hds_ok : ∀ d ∈ ds, d < 2 * P_0.m ∧ P_0.origin d ≠ P_0.target d := by
    have horig_ne : ∀ d < 2 * P_0.m, P_0.origin d ≠ P_0.target d := fun d hd => by
      have hll := hP0_ll (d / 2) (by wr_omega)
      unfold PosRot.target PosRot.origin twin
      rcases Nat.mod_two_eq_zero_or_one d with hm | hm
      · simp only [hm, ↓reduceIte, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega,
          show (1 : ℕ) ≠ 0 by decide]; exact hll
      · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (d - 1) % 2 = 0 by wr_omega,
          show (d - 1) / 2 = d / 2 by wr_omega]; exact hll.symm
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      exact ⟨(hc2_ok p hp).1, horig_ne _ (hc2_ok p hp).1⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      have hu' : u < P_0.n := hP0_n ▸ List.mem_range.mp hu
      have hb : bufDart P_0 u < 2 * P_0.m := by
        have hpos := hP0.deg_pos u hu'
        have hmem : bufDart P_0 u ∈ P_0.rot.getD u [] := by
          unfold bufDart; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
        exact (hP0.rot_mem u hu' _ hmem).1
      exact ⟨hb, horig_ne _ hb⟩
  obtain ⟨hPpar, hClpar, hχpar, hn_par, hm_par, _, horig_par, _⟩ :=
    P_0.addParallelSeq_basic hP0 hCl0 ds hds_ok
  have hm1 : P_par.m = P_0.m + ds.length := hm_par
  have hls_lt0 : ∀ d ∈ ls, d < 2 * P_0.m := by
    intro d hd; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    have hu' : p.2 < P_0.n := hP0_n ▸ (hc10_ok p hp).1
    have hpos := hP0.deg_pos p.2 hu'
    have hmem : bufDart P_0 p.2 ∈ P_0.rot.getD p.2 [] := by
      unfold bufDart; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
    exact (hP0.rot_mem p.2 hu' _ hmem).1
  have hls_lt_par : ∀ d ∈ ls, d < 2 * P_par.m := fun d hd => by have := hls_lt0 d hd; wr_omega
  obtain ⟨hPfin, hClfin, hχfin, hn_fin, hm_fin, _, horig_fin, _⟩ :=
    P_par.addLoopSeq_basic hPpar hClpar ls hls_lt_par
  have hm2 : P_fin.m = P_par.m + ls.length := hm_fin
  have hχ_fin2 : P_fin.toMap.eulerChar = 2 := hχfin.trans (hχpar.trans hχ0)
  have hPfin_n : P_fin.n = nExt := hn_fin.trans (hn_par.trans hP0_n)
  -- Labeling `labFn`
  let labFn : ℕ → Option ℕ := fun u => if u < nExt then some (vOld u) else none
  have hlab_inj : ∀ u < P_fin.n, ∀ v < P_fin.n, labFn u = labFn v → u = v := fun u hu v hv hEq => by
    rw [hPfin_n] at hu hv; simp only [labFn, hu, hv, ↓reduceIte, Option.some.injEq] at hEq
    rw [← hvNew_vOld u hu, ← hvNew_vOld v hv, hEq]
  have hR_val : R.map.IsValid := P_fin.toNodeMap_isValid hPfin hClfin (fun u hu v hv _ h1 h2 => hlab_inj u hu v hv (h1.trans h2.symm))
  have hR_lab_eq : ∀ z : Fin P_fin.toMap.F, R.map.lab z = some (vOld (P_fin.origin (z.1 / 2))) := fun z => by
    have hzd : z.1 / 2 < 2 * P_fin.m := by have := z.2; change z.1 < 4 * P_fin.m at this; wr_omega
    have ho_lt : P_fin.origin (z.1 / 2) < nExt := hPfin_n ▸ P_fin.origin_lt hPfin hzd
    change (if P_fin.origin (z.1 / 2) < nExt then some (vOld (P_fin.origin (z.1 / 2))) else none) = _
    simp [ho_lt]
  have hR_lab_sv : ∀ {x y : Fin P_fin.toMap.F}, P_fin.toMap.SameVertex x y → R.map.lab x = R.map.lab y := by
    intro x y hsv
    rw [hR_lab_eq x, hR_lab_eq y, (P_fin.sameVertex_toMap_iff hPfin).mp hsv]
  have hIsNode_iff : ∀ v : ℕ, R.map.IsNode v ↔ v ∈ cylExtVerts T A := by
    intro v; constructor
    · rintro ⟨z, hz⟩
      rw [hR_lab_eq z] at hz
      have hzd : z.1 / 2 < 2 * P_fin.m := by have := z.2; change z.1 < 4 * P_fin.m at this; wr_omega
      have hlt : P_fin.origin (z.1 / 2) < nExt := hPfin_n ▸ P_fin.origin_lt hPfin hzd
      exact (Option.some.inj hz) ▸ hvOld_mem _ hlt
    · intro hv
      obtain ⟨hu_lt, hu_old⟩ := hvOld_vNew v hv
      have hu_fin : vNew v < P_fin.n := hPfin_n ▸ hu_lt
      have hpos : 0 < (P_fin.rot.getD (vNew v) []).length := hPfin.deg_pos (vNew v) hu_fin
      let d := (P_fin.rot.getD (vNew v) []).getD 0 0
      have hd_mem : d ∈ P_fin.rot.getD (vNew v) [] := by
        dsimp [d]; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
      obtain ⟨hd_lt, hd_o⟩ := hPfin.rot_mem (vNew v) hu_fin d hd_mem
      change P_fin.origin d = vNew v at hd_o
      refine ⟨⟨2 * d, by change 2 * d < 4 * P_fin.m; wr_omega⟩, ?_⟩
      exact (hR_lab_eq ⟨2 * d, by change 2 * d < 4 * P_fin.m; wr_omega⟩).trans (by
        dsimp only; rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), hd_o, hu_old])
  -- Face tracking through `addParallelSeq` and `addLoopSeq`!
  obtain ⟨hDig_par, hDisj_dig_par, hOld_par⟩ := P_0.addParallelSeq_faces hP0 hCl0 ds hds_ok
  obtain ⟨hMono_fin, hDisj_mono_fin, hOld_fin⟩ := P_par.addLoopSeq_faces hPpar hClpar ls hls_lt_par
  let ent : ∀ z < 2 * P_0.m, Fin P_par.toMap.F := fun z hz =>
    ⟨2 * PosRot.parEnter P_0.m ds z, by dsimp [PosRot.toMap]; have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz; wr_omega⟩
  let emb : Fin P_par.toMap.F → Fin P_fin.toMap.F := fun w =>
    ⟨w.1, by have := w.2; change w.1 < 4 * P_par.m at this; change w.1 < 4 * P_fin.m; wr_omega⟩
  have hent_iter : ∀ k z (hz : z < 2 * P_0.m), ∃ zk, ∃ (hzk : zk < 2 * P_0.m),
      P_0.toMap.faceStep^[k] ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ = ⟨2 * zk, by dsimp [PosRot.toMap]; wr_omega⟩ ∧
      P_par.toMap.faceStep^[k] (ent z hz) = ent zk hzk := by
    intro k; induction k with
    | zero => intro z hz; exact ⟨z, hz, rfl, rfl⟩
    | succ k ih =>
      intro z hz
      obtain ⟨zk, hzk, h1, h2⟩ := ih z hz
      refine ⟨P_0.nextDart (twin zk), P_0.nextDart_lt hP0 (twin_lt hzk), ?_, ?_⟩
      · rw [Function.iterate_succ_apply', h1, P_0.toMap_faceStep_even hP0 zk hzk]
      · exact (Function.iterate_succ_apply' ..).trans (by rw [h2]; exact (hOld_par zk hzk).2.1)
  have hpar_inj : ∀ (m0 : ℕ) (ds : List ℕ) (a b : ℕ), a < 2 * m0 → b < 2 * m0 →
      PosRot.parEnter m0 ds a = PosRot.parEnter m0 ds b → a = b := by
    intro m0 ds; induction ds using List.reverseRecOn with
    | nil => intro a b _ _ h; simpa [PosRot.parEnter] using h
    | append_singleton ds d0 ih =>
      intro a b ha hb h; simp only [PosRot.parEnter_concat] at h
      split_ifs at h with h1 h2
      · exact ih a b ha hb (h1.trans h2.symm)
      · have := PosRot.parEnter_lt (m0 := m0) (ds := ds) hb; wr_omega
      · have := PosRot.parEnter_lt (m0 := m0) (ds := ds) ha; wr_omega
      · exact ih a b ha hb h
  have hent_fl : ∀ z (hz : z < 2 * P_0.m),
      P_par.toMap.faceLength (ent z hz) = P_0.toMap.faceLength ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ := by
    intro z hz
    wr_set f0 : Fin P_0.toMap.F := ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩
    have hL0_pos : 0 < P_0.toMap.faceLength f0 := hCl0.faceLength_pos f0
    have hLp_pos : 0 < P_par.toMap.faceLength (ent z hz) := hClpar.faceLength_pos (ent z hz)
    have hle1 : P_par.toMap.faceLength (ent z hz) ≤ P_0.toMap.faceLength f0 := by
      apply Function.IsPeriodicPt.minimalPeriod_le hL0_pos
      change P_par.toMap.faceStep^[P_0.toMap.faceLength f0] (ent z hz) = ent z hz
      obtain ⟨zk, hzk, h1, h2⟩ := hent_iter (P_0.toMap.faceLength f0) z hz
      have hper := P_0.toMap.faceStep_iterate_faceLength f0
      rw [h1] at hper
      have hzk_eq : zk = z := by have := congrArg Fin.val hper; dsimp only [f0] at this; wr_omega
      rw [h2]; apply Fin.ext; dsimp [ent]; rw [hzk_eq]
    have hle2 : P_0.toMap.faceLength f0 ≤ P_par.toMap.faceLength (ent z hz) := by
      apply Function.IsPeriodicPt.minimalPeriod_le hLp_pos
      change P_0.toMap.faceStep^[P_par.toMap.faceLength (ent z hz)] f0 = f0
      obtain ⟨zk, hzk, h1, h2⟩ := hent_iter (P_par.toMap.faceLength (ent z hz)) z hz
      have hper := P_par.toMap.faceStep_iterate_faceLength (ent z hz)
      rw [h2] at hper
      have hpe : PosRot.parEnter P_0.m ds zk = PosRot.parEnter P_0.m ds z := by
        have := congrArg Fin.val hper; dsimp [ent] at this; wr_omega
      have hzk_eq : zk = z := hpar_inj P_0.m ds zk z hzk hz hpe
      dsimp only [f0]; rw [h1]; apply Fin.ext; dsimp only; rw [hzk_eq]
    wr_omega
  -- Every `d ∈ ls` has `2 * twin d` inside one of the BUFFER digons `fDig (cells2.length + u)`,
  -- which is DISJOINT from EVERY old even face `ent z hz` AND from every `cells2` digon `fDig i`!
  have hbuf_avoid : ∀ (f : Fin P_par.toMap.F),
      (∀ u : Fin nExt, ¬ P_par.toMap.SameFace ⟨4 * (P_0.m + (plan.cells2.length + u.1)),
          by
            dsimp [PosRot.toMap]; have := u.2
            have hlen_ds : ds.length = plan.cells2.length + nExt := by simp [ds, diskParDarts]
            wr_omega⟩ f) →
      ∀ (d : ℕ) (hd : d ∈ ls),
        ¬ P_par.toMap.SameFace ⟨2 * twin d, by dsimp [PosRot.toMap]; have := twin_lt (hls_lt_par d hd); wr_omega⟩ f := by
    intro f hnot_buf d hd hsf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    have hu_lt : p.2 < nExt := (hc10_ok p hp).1
    have hidx_lt : plan.cells2.length + p.2 < ds.length := by
      simp [ds, diskParDarts, hu_lt]
    have hds_get : ds[plan.cells2.length + p.2]'hidx_lt = bufDart P_0 p.2 := by
      simp [ds, diskParDarts]
    have hlast : ∀ j : Fin ds.length, plan.cells2.length + p.2 < j.1 → ds[j] ≠ ds[plan.cells2.length + p.2]'hidx_lt := by
      intro j hj hEq
      have hj_u : j.1 - plan.cells2.length < nExt := by
        have := j.2; simp [ds, diskParDarts] at this; wr_omega
      have hds_j : ds[j] = bufDart P_0 (j.1 - plan.cells2.length) := by
        change ds[j.1]'j.2 = _
        simp only [ds, diskParDarts,
          List.getElem_append_right (by simp; wr_omega : (plan.cells2.map Prod.snd).length ≤ j.1),
          List.length_map, List.getElem_map, List.getElem_range]
      rw [hds_j, hds_get] at hEq
      have ho1 : P_0.origin (bufDart P_0 (j.1 - plan.cells2.length)) = j.1 - plan.cells2.length := by
        have hu' : j.1 - plan.cells2.length < P_0.n := hP0_n ▸ hj_u
        have hpos := hP0.deg_pos _ hu'
        have hmem : bufDart P_0 (j.1 - plan.cells2.length) ∈ P_0.rot.getD (j.1 - plan.cells2.length) [] := by
          unfold bufDart; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
        exact (hP0.rot_mem _ hu' _ hmem).2
      have ho2 : P_0.origin (bufDart P_0 p.2) = p.2 := by
        have hu' : p.2 < P_0.n := hP0_n ▸ hu_lt
        have hpos := hP0.deg_pos _ hu'
        have hmem : bufDart P_0 p.2 ∈ P_0.rot.getD p.2 [] := by
          unfold bufDart; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
        exact (hP0.rot_mem _ hu' _ hmem).2
      have := ho1.symm.trans ((congrArg P_0.origin hEq).trans ho2); wr_omega
    have hsf_buf := (hDig_par ⟨plan.cells2.length + p.2, hidx_lt⟩).2.2.2 hlast
    simp only [Fin.getElem_fin, hds_get] at hsf_buf
    exact hnot_buf ⟨p.2, hu_lt⟩ (hsf_buf.trans hsf)
  -- Apply `diskOutput_outer_spec` to BOTH `f_out` (walking `Ω_T`) and `f_in` (walking `A.rim`)!
  let z_out0 : ℕ := if isEven_out then d_out else P_0.nextDart d_out
  have hz_out0 : z_out0 < 2 * P_0.m := by dsimp [z_out0]; split_ifs; exact hd_out; exact P_0.nextDart_lt hP0 hd_out
  have hOld_fin_out := hOld_fin (ent z_out0 hz_out0) (hbuf_avoid _ fun u h =>
    (hOld_par z_out0 hz_out0).2.2 ⟨plan.cells2.length + u.1, by simp [ds, diskParDarts, u.2]⟩ h)
  obtain ⟨houter_lt, houter_fl, houter_sf, houter_lab⟩ :=
    diskOutput_outer_spec (S := ⟨T, Ω_T⟩) hΩ4 hP0 hCl0 hd_out hf_out0 hPfin hClfin hm_par hm_fin rfl
      horig_fin (fun z hz => (hOld_par z hz).1) hent_iter hent_fl hR_lab_sv hR_lab_eq
      ⟨hOld_fin_out.1, hOld_fin_out.2.1⟩
  let z_in0 : ℕ := if isEven_in then d_in else P_0.nextDart d_in
  have hz_in0 : z_in0 < 2 * P_0.m := by dsimp [z_in0]; split_ifs; exact hd_in; exact P_0.nextDart_lt hP0 hd_in
  have hOld_fin_in := hOld_fin (ent z_in0 hz_in0) (hbuf_avoid _ fun u h =>
    (hOld_par z_in0 hz_in0).2.2 ⟨plan.cells2.length + u.1, by simp [ds, diskParDarts, u.2]⟩ h)
  obtain ⟨hin_lt, hin_fl, hin_sf, hin_lab⟩ :=
    diskOutput_outer_spec (S := ⟨T, A.rim⟩) hC4 hP0 hCl0 hd_in hf_in0 hPfin hClfin hm_par hm_fin rfl
      horig_fin (fun z hz => (hOld_par z hz).1) hent_iter hent_fl hR_lab_sv hR_lab_eq
      ⟨hOld_fin_in.1, hOld_fin_in.2.1⟩
  -- Prove `¬ P_fin.toMap.SameFace f_in_fin f_out_fin` from `hf_ne0`!
  have hne_ev_par : ¬ P_par.toMap.SameFace (ent z_in0 hz_in0) (ent z_out0 hz_out0) := by
    intro hsf_par
    rcases hClpar.sameFace_iff_orbits.mp hsf_par with ⟨k, hk⟩ | h2
    · obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k z_in0 hz_in0
      change P_par.toMap.faceStep^[k] (ent z_in0 hz_in0) = ent z_out0 hz_out0 at hk
      rw [h2] at hk
      have hpe : PosRot.parEnter P_0.m ds zk = PosRot.parEnter P_0.m ds z_out0 := by
        have := congrArg Fin.val hk; dsimp [ent] at this; wr_omega
      have hzk_eq : zk = z_out0 := hpar_inj P_0.m ds zk z_out0 hzk hz_out0 hpe
      have hsf_0_ev : P_0.toMap.SameFace ⟨2 * z_in0, by dsimp [PosRot.toMap]; wr_omega⟩
          ⟨2 * z_out0, by dsimp [PosRot.toMap]; wr_omega⟩ := by
        have hstep := Map.sameFace_faceStep_iterate P_0.toMap ⟨2 * z_in0, by dsimp [PosRot.toMap]; wr_omega⟩ k
        rw [h1] at hstep; simpa only [hzk_eq] using hstep
      have hsf_in0 : P_0.toMap.SameFace
          (if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
            else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩)
          ⟨2 * z_in0, by dsimp [PosRot.toMap]; wr_omega⟩ := by
        cases isEven_in with
        | true => exact P_0.toMap.sameFace_refl _
        | false =>
          have hrev := (PosRot.faceStep_t1_reverse hCl0 ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩).1
          rw [P_0.toMap_t1_odd hP0 d_in hd_in] at hrev; exact hrev
      have hsf_out0 : P_0.toMap.SameFace
          (if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
            else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩)
          ⟨2 * z_out0, by dsimp [PosRot.toMap]; wr_omega⟩ := by
        cases isEven_out with
        | true => exact P_0.toMap.sameFace_refl _
        | false =>
          have hrev := (PosRot.faceStep_t1_reverse hCl0 ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩).1
          rw [P_0.toMap_t1_odd hP0 d_out hd_out] at hrev; exact hrev
      exact hf_ne0 (hsf_out0.trans (hsf_0_ev.symm.trans hsf_in0.symm))
    · obtain ⟨k, hk⟩ := hClpar.sameFaceOrbit_t0_iff.mp h2
      obtain ⟨zk, hzk, _, h2'⟩ := hent_iter k z_in0 hz_in0
      change P_par.toMap.faceStep^[k] (ent z_in0 hz_in0) = P_par.toMap.t0 (ent z_out0 hz_out0) at hk
      rw [h2', P_par.toMap_t0_even _ (by have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0; wr_omega)] at hk
      have := congrArg Fin.val hk; dsimp [ent] at this; wr_omega
  have hne_in_out : ¬ P_fin.toMap.SameFace ⟨diskOuterFlag P_0 nExt plan isEven_in d_in, hin_lt⟩
      ⟨diskOuterFlag P_0 nExt plan isEven_out d_out, houter_lt⟩ := by
    intro hsf
    have hsf_ev : P_fin.toMap.SameFace (emb (ent z_in0 hz_in0)) (emb (ent z_out0 hz_out0)) :=
      hin_sf.symm.trans (hsf.trans houter_sf)
    exact hne_ev_par ((hOld_fin_in.2.2.2 _).mp hsf_ev)
  -- Helper: `R.cells` structure (`c_H :: c2 ++ c10`, since `plan.cells3 = []`).
  have hcells_eq : R.cells =
      { ports := A.rim, verts := A.insideVerts, edges := A.insideEdges,
        face := diskOuterFlag P_0 nExt plan isEven_in d_in } ::
      (plan.cells2.zipIdx.map (fun p => { p.1.1 with face := 4 * (P_0.m + p.2) }) ++
       plan.cells10.zipIdx.map (fun p => { p.1.1 with face := 4 * (P_0.m + ds.length + p.2) + 2 })) := by
    simp [R, cylOutputRendition, diskOutputCells, hc3_nil, ds]
  have hcells_len : R.cells.length = 1 + plan.cells2.length + plan.cells10.length := by
    rw [hcells_eq]; simp; wr_omega
  let mPar := P_0.m + ds.length
  have hget_cell : ∀ (k : ℕ) (hk : k < R.cells.length),
      (k = 0 ∧ R.cells[k]'hk = Cell.mk A.rim A.insideVerts A.insideEdges
        (diskOuterFlag P_0 nExt plan isEven_in d_in)) ∨
      (∃ _ : 1 ≤ k, ∃ h2 : k - 1 < plan.cells2.length,
        R.cells[k]'hk = { (plan.cells2[k - 1]'h2).1 with face := 4 * (P_0.m + (k - 1)) }) ∨
      (∃ _ : 1 + plan.cells2.length ≤ k, ∃ h2 : k - 1 - plan.cells2.length < plan.cells10.length,
        R.cells[k]'hk = { (plan.cells10[k - 1 - plan.cells2.length]'h2).1 with face := 4 * (mPar + (k - 1 - plan.cells2.length)) + 2 }) := by
    intro k hk
    cases k with
    | zero => left; refine ⟨rfl, ?_⟩; simp [hcells_eq]
    | succ k' =>
      have h1 : (R.cells[k' + 1]'hk) =
          ((plan.cells2.zipIdx.map fun (p : (Cell × ℕ) × ℕ) => { p.1.1 with face := 4 * (P_0.m + p.2) }) ++
           (plan.cells10.zipIdx.map fun (p : (Cell × ℕ) × ℕ) => { p.1.1 with face := 4 * (mPar + p.2) + 2 }))[k']'(by rw [hcells_eq] at hk; simpa using hk) := by
        simp only [hcells_eq, List.getElem_cons_succ]; rfl
      by_cases hlt2 : k' < plan.cells2.length
      · right; left; refine ⟨by wr_omega, by simpa using hlt2, ?_⟩
        rw [h1, List.getElem_append_left (by simp [hlt2])]; simp
      · right; right; refine ⟨by wr_omega, by rw [hcells_len] at hk; wr_omega, ?_⟩
        rw [h1, List.getElem_append_right (by simp; wr_omega)]; simp [mPar]
  have hdig_lt : ∀ i < plan.cells2.length, 4 * (P_0.m + i) < P_fin.toMap.F := fun i hi => by
    dsimp [PosRot.toMap]
    have : plan.cells2.length ≤ ds.length := by simp [ds, diskParDarts]
    wr_omega
  have hmono_lt : ∀ i < plan.cells10.length, 4 * (mPar + i) + 2 < P_fin.toMap.F := fun i hi => by
    dsimp [PosRot.toMap]
    have : ls.length = plan.cells10.length := by simp [ls, diskLoopDarts]
    wr_omega
  have hdig_old : ∀ i (hi : i < plan.cells2.length),
      let f_p : Fin P_par.toMap.F := ⟨4 * (P_0.m + i), by
        dsimp [PosRot.toMap]
        have : plan.cells2.length ≤ ds.length := by simp [ds, diskParDarts]
        wr_omega⟩
      (∀ k, P_fin.toMap.faceStep^[k] (emb f_p) = emb (P_par.toMap.faceStep^[k] f_p)) ∧
      P_fin.toMap.faceLength (emb f_p) = P_par.toMap.faceLength f_p ∧
      (∀ j : Fin ls.length, ¬ P_fin.toMap.SameFace ⟨4 * (P_par.m + j.1) + 2, by dsimp [PosRot.toMap]; wr_omega⟩ (emb f_p)) ∧
      (∀ g : Fin P_par.toMap.F, P_fin.toMap.SameFace (emb f_p) (emb g) ↔ P_par.toMap.SameFace f_p g) := by
    intro i hi f_p
    refine hOld_fin f_p (hbuf_avoid f_p fun u hsf => ?_)
    have h1 : plan.cells2.length + u.1 < ds.length := by simp [ds, diskParDarts, u.2]
    have h2 : i < ds.length := by simp [ds, diskParDarts]; wr_omega
    exact hDisj_dig_par ⟨plan.cells2.length + u.1, h1⟩ ⟨i, h2⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega) hsf
  -- Assemble all conjuncts of `R.IsRendition ⟨T, Ω_T⟩` + `R.IsCylindrical` + `R.DepthAtMost ⟨T, Ω_T⟩ d`!
  refine ⟨⟨hR_val, hχ_fin2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- (1) Every node `< T.n`
    intro v hv; exact Finset.mem_range.mp (Finset.mem_sdiff.mp ((hIsNode_iff v).mp hv)).1
  · -- (2) Outer face walks `Ω_T`
    exact ⟨houter_lt, ⟨⟨_, houter_lt⟩, R.map.toMap.sameFace_refl _, Fin.val, fun _ _ h => h, fun k => houter_fl.symm ▸ k.2, houter_lab⟩⟩
  · -- (3) Cell validity (`ports.Nodup`, `ports ⊆ verts`, `verts < T.n`, `AppearsAround`)
    intro c hc
    rw [hcells_eq, List.mem_cons] at hc
    rcases hc with rfl | hc_rest
    · refine ⟨hA.2.2.1.2.1, fun v hv => List.mem_toFinset.mp (hA.2.2.2.2.2.2.1 (List.mem_toFinset.mpr hv)),
        fun v hv => hA.2.2.2.2.2.1 v (List.mem_toFinset.mpr hv), hin_lt,
        ⟨⟨_, hin_lt⟩, R.map.toMap.sameFace_refl _, Fin.val, fun _ _ h => h, fun k => hin_fl.symm ▸ k.2, hin_lab⟩⟩
    · rcases List.mem_append.mp hc_rest with hc2 | hc10
      · obtain ⟨⟨p, i⟩, hmem, rfl⟩ := List.mem_map.mp hc2
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi hget
        have hp : p ∈ plan.cells2 := hget ▸ List.getElem_mem hi
        obtain ⟨hd_lt, hplen, hv_eq, hp0, hp1, j, _, _, hjoin⟩ := hc2_ok p hp
        have hports_eq : p.1.ports = [vOld (P_0.origin p.2), vOld (P_0.target p.2)] := by
          cases hps : p.1.ports with
          | nil => simp [hps] at hplen
          | cons a tl =>
            cases tl with
            | nil => simp [hps] at hplen
            | cons b tl' =>
              cases tl' with
              | nil => simp [hps] at hp0 hp1; rw [hp0, hp1]
              | cons _ _ => simp [hps] at hplen
        have hne_ab : vOld (P_0.origin p.2) ≠ vOld (P_0.target p.2) := fun h => by
          have ho := P_0.origin_lt hP0 hd_lt; have ht := P_0.origin_lt hP0 (twin_lt hd_lt)
          rw [hP0_n] at ho ht
          have hEq := (hvNew_vOld _ ho).symm.trans ((congrArg vNew h).trans (hvNew_vOld _ ht))
          exact (hds_ok p.2 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))).2 hEq
        have ho_lt : P_0.origin p.2 < nExt := hP0_n ▸ P_0.origin_lt hP0 hd_lt
        have ht_lt : P_0.target p.2 < nExt := hP0_n ▸ P_0.origin_lt hP0 (twin_lt hd_lt)
        refine ⟨by rw [hports_eq]; simp [hne_ab], fun v hv => hv_eq ▸ hv, fun v hv => ?_, hdig_lt i hi,
          ⟨⟨4 * (P_0.m + i), hdig_lt i hi⟩, R.map.toMap.sameFace_refl _, Fin.val, fun _ _ h => h, ?_, ?_⟩⟩
        · rw [hv_eq, hports_eq] at hv; rcases List.mem_cons.mp hv with rfl | hv'
          · exact Finset.mem_range.mp (Finset.mem_sdiff.mp (hvOld_mem _ ho_lt)).1
          · rw [List.mem_singleton.mp hv']; exact Finset.mem_range.mp (Finset.mem_sdiff.mp (hvOld_mem _ ht_lt)).1
        · intro k
          have hi_ds : i < ds.length := by simp [ds, diskParDarts]; wr_omega
          have hfl : P_fin.toMap.faceLength ⟨4 * (P_0.m + i), hdig_lt i hi⟩ = p.1.ports.length :=
            (hdig_old i hi).2.1.trans ((hDig_par ⟨i, hi_ds⟩).1.trans hplen.symm)
          exact hfl.symm ▸ k.2
        · intro ⟨k, hk⟩
          have hi_ds : i < ds.length := by simp [ds, diskParDarts]; wr_omega
          have hds_i : ds[i]'hi_ds = p.2 := by
            simp only [ds, diskParDarts, List.getElem_append_left (by simp [hi] : i < (plan.cells2.map Prod.snd).length),
              List.getElem_map, hget]
          have hst := (hdig_old i hi).1 k
          change R.map.lab (P_fin.toMap.faceStep^[k] (emb ⟨4 * (P_0.m + i), by dsimp [PosRot.toMap]; wr_omega⟩)) = some (p.1.ports[k]'hk)
          rw [hst, hR_lab_eq]; dsimp only [emb]
          have hk2 : k = 0 ∨ k = 1 := by dsimp only at hk; wr_omega
          rcases hk2 with rfl | rfl
          · simp only [Function.iterate_zero, id_eq]
            change some (vOld ((P_par.addLoopSeq ls).origin (4 * (P_0.m + i) / 2))) = some (p.1.ports[0]'hk)
            rw [horig_fin _ (by wr_omega)]
            have hd0 := (hDig_par ⟨i, hi_ds⟩).2.1; dsimp only at hd0
            change some (vOld ((P_0.addParallelSeq ds).origin (4 * (P_0.m + i) / 2))) = some (p.1.ports[0]'hk)
            rw [hd0, Fin.getElem_fin, hds_i]
            simp only [hports_eq, List.getElem_cons_zero]
          · simp only [Function.iterate_one]
            have hstep_lt : (P_par.toMap.faceStep ⟨4 * (P_0.m + i), by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 < 2 * P_par.m := by
              have h2 := (P_par.toMap.faceStep ⟨4 * (P_0.m + i), by dsimp [PosRot.toMap]; wr_omega⟩).2
              change _ < 4 * P_par.m at h2; wr_omega
            change some (vOld ((P_par.addLoopSeq ls).origin
              ((P_par.toMap.faceStep ⟨4 * (P_0.m + i), by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2))) = some (p.1.ports[1]'hk)
            rw [horig_fin _ hstep_lt]
            have hd1 := (hDig_par ⟨i, hi_ds⟩).2.2.1; dsimp only at hd1
            change some (vOld ((P_0.addParallelSeq ds).origin
              (((P_0.addParallelSeq ds).toMap.faceStep ⟨4 * (P_0.m + i), by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2))) = some (p.1.ports[1]'hk)
            rw [hd1, Fin.getElem_fin, hds_i]
            simp only [hports_eq, List.getElem_cons_succ, List.getElem_cons_zero]
      · obtain ⟨⟨p, i⟩, hmem, rfl⟩ := List.mem_map.mp hc10
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi hget
        have hp : p ∈ plan.cells10 := hget ▸ List.getElem_mem hi
        obtain ⟨hu_lt, hp_eq, hv_eq, j, _, _, _⟩ := hc10_ok p hp
        have hi_ls : i < ls.length := by simp [ls, diskLoopDarts, hi]
        have hls_i : ls[i]'hi_ls = bufDart P_0 p.2 := by simp [ls, diskLoopDarts, hget]
        have hbuf_o : P_0.origin (bufDart P_0 p.2) = p.2 := by
          have hu' : p.2 < P_0.n := hP0_n ▸ hu_lt
          have hpos := hP0.deg_pos p.2 hu'
          have hmem' : bufDart P_0 p.2 ∈ P_0.rot.getD p.2 [] := by
            unfold bufDart; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
          exact (hP0.rot_mem p.2 hu' _ hmem').2
        have hfin_eq : (⟨4 * (mPar + i) + 2, hmono_lt i hi⟩ : Fin (P_par.addLoopSeq ls).toMap.F) =
            ⟨4 * (P_par.m + i) + 2, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp [mPar]; wr_omega)
        refine ⟨by rw [hp_eq]; simp, fun v hv => by rw [hp_eq] at hv; rw [hv_eq]; exact hv,
          fun v hv => by rw [hv_eq, List.mem_singleton] at hv; rw [hv]; exact Finset.mem_range.mp (Finset.mem_sdiff.mp (hvOld_mem _ hu_lt)).1,
          hmono_lt i hi, ⟨⟨4 * (mPar + i) + 2, hmono_lt i hi⟩, R.map.toMap.sameFace_refl _,
            Fin.val, fun _ _ h => h,
            fun k => by
              have hfl : P_fin.toMap.faceLength ⟨4 * (mPar + i) + 2, hmono_lt i hi⟩ = p.1.ports.length := by
                change (P_par.addLoopSeq ls).toMap.faceLength ⟨4 * (mPar + i) + 2, hmono_lt i hi⟩ = p.1.ports.length
                rw [hfin_eq, (hMono_fin ⟨i, hi_ls⟩).1, hp_eq]; rfl
              exact hfl.symm ▸ k.2, ?_⟩⟩
        intro ⟨k, hk⟩
        have hk0 : k = 0 := by rw [hp_eq] at hk; simp at hk; wr_omega
        subst hk0; simp only [Function.iterate_zero, id_eq]
        change R.map.lab (⟨4 * (mPar + i) + 2, hmono_lt i hi⟩ : Fin P_fin.toMap.F) = some (p.1.ports[0]'hk)
        rw [hR_lab_eq]
        have hval_eq : (4 * (mPar + i) + 2) / 2 = (4 * (P_par.m + i) + 2) / 2 := by dsimp [mPar]; wr_omega
        change some (vOld ((P_par.addLoopSeq ls).origin ((4 * (mPar + i) + 2) / 2))) = some (p.1.ports[0]'hk)
        rw [hval_eq, (hMono_fin ⟨i, hi_ls⟩).2, Fin.getElem_fin, hls_i]
        change some (vOld ((P_0.addParallelSeq ds).origin (bufDart P_0 p.2))) = some (p.1.ports[0]'hk)
        rw [horig_par _ (hls_lt0 _ (hls_i ▸ List.getElem_mem hi_ls)), hbuf_o]
        simp [hp_eq]
  · -- (4) Every cell face is distinct from `R.outer`
    intro c hc hcf hof hsf
    rw [hcells_eq, List.mem_cons] at hc
    rcases hc with rfl | hc_rest
    · exact hne_in_out hsf
    · rcases List.mem_append.mp hc_rest with hc2 | hc10
      · obtain ⟨⟨p, i⟩, hmem, rfl⟩ := List.mem_map.mp hc2
        obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi
        have hi_ds : i < ds.length := by simp [ds, diskParDarts]; wr_omega
        have hsf_ev : P_fin.toMap.SameFace (emb ⟨4 * (P_0.m + i), by dsimp [PosRot.toMap]; wr_omega⟩) (emb (ent z_out0 hz_out0)) :=
          hsf.trans houter_sf
        exact (hOld_par z_out0 hz_out0).2.2 ⟨i, hi_ds⟩ ((hdig_old i hi).2.2.2 _ |>.mp hsf_ev)
      · obtain ⟨⟨p, i⟩, hmem, rfl⟩ := List.mem_map.mp hc10
        obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi
        have hi_ls : i < ls.length := by simp [ls, diskLoopDarts, hi]
        have hsf1 : P_fin.toMap.SameFace ⟨4 * (mPar + i) + 2, hcf⟩ (emb (ent z_out0 hz_out0)) :=
          hsf.trans houter_sf
        have hfin_eq : (⟨4 * (mPar + i) + 2, hcf⟩ : Fin P_fin.toMap.F) =
            ⟨4 * (P_par.m + i) + 2, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp [mPar]; wr_omega)
        rw [hfin_eq] at hsf1
        exact hOld_fin_out.2.2.1 ⟨i, hi_ls⟩ hsf1
  · -- (5) Pairwise distinct cell faces
    have hface_disj_lt : ∀ i j : Fin R.cells.length, i.1 < j.1 →
        ∀ (hi : R.cells[i].face < P_fin.toMap.F) (hj : R.cells[j].face < P_fin.toMap.F),
          ¬ P_fin.toMap.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩ := by
      intro ⟨i, hi_len⟩ ⟨j, hj_len⟩ hij hi hj hsf
      dsimp only at hij
      rcases hget_cell i hi_len with ⟨rfl, hci⟩ | ⟨hi1, hi2, hci⟩ | ⟨hi1, hi2, hci⟩
      · rcases hget_cell j hj_len with ⟨hj0, _⟩ | ⟨hj1, hj2, hcj⟩ | ⟨hj1, hj2, hcj⟩
        · wr_omega
        · have hj_ds : j - 1 < ds.length := by simp [ds, diskParDarts]; wr_omega
          have hfi := congrArg Cell.face hci; have hfj := congrArg Cell.face hcj
          have hsf' : P_fin.toMap.SameFace (emb ⟨4 * (P_0.m + (j - 1)), by dsimp [PosRot.toMap]; wr_omega⟩)
              ⟨diskOuterFlag P_0 nExt plan isEven_in d_in, hin_lt⟩ := by
            have := hsf.symm; simp only [Fin.getElem_fin, hfi, hfj] at this; exact this
          exact (hOld_par z_in0 hz_in0).2.2 ⟨j - 1, hj_ds⟩ ((hdig_old (j - 1) hj2).2.2.2 _ |>.mp (hsf'.trans hin_sf))
        · have hj_ls : j - 1 - plan.cells2.length < ls.length := by simp [ls, diskLoopDarts, hj2]
          have hfi := congrArg Cell.face hci; have hfj := congrArg Cell.face hcj
          have hsf' : P_fin.toMap.SameFace ⟨4 * (mPar + (j - 1 - plan.cells2.length)) + 2, hmono_lt _ hj2⟩
              (emb (ent z_in0 hz_in0)) := by
            have h1 := hsf.symm; simp only [Fin.getElem_fin, hfi, hfj] at h1; exact h1.trans hin_sf
          have hfin_eq : (⟨4 * (mPar + (j - 1 - plan.cells2.length)) + 2, hmono_lt _ hj2⟩ : Fin P_fin.toMap.F) =
              ⟨4 * (P_par.m + (j - 1 - plan.cells2.length)) + 2, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp [mPar]; wr_omega)
          rw [hfin_eq] at hsf'
          exact hOld_fin_in.2.2.1 ⟨j - 1 - plan.cells2.length, hj_ls⟩ hsf'
      · rcases hget_cell j hj_len with ⟨hj0, _⟩ | ⟨hj1, hj2, hcj⟩ | ⟨hj1, hj2, hcj⟩
        · wr_omega
        · have hi_ds : i - 1 < ds.length := by simp [ds, diskParDarts]; wr_omega
          have hj_ds : j - 1 < ds.length := by simp [ds, diskParDarts]; wr_omega
          have hfi := congrArg Cell.face hci; have hfj := congrArg Cell.face hcj
          have hsf' : P_fin.toMap.SameFace (emb ⟨4 * (P_0.m + (i - 1)), by dsimp [PosRot.toMap]; wr_omega⟩)
              (emb ⟨4 * (P_0.m + (j - 1)), by dsimp [PosRot.toMap]; wr_omega⟩) := by
            simp only [Fin.getElem_fin, hfi, hfj] at hsf; exact hsf
          exact hDisj_dig_par ⟨i - 1, hi_ds⟩ ⟨j - 1, hj_ds⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega)
            ((hdig_old (i - 1) hi2).2.2.2 _ |>.mp hsf')
        · have hi_ds : i - 1 < ds.length := by simp [ds, diskParDarts]; wr_omega
          have hj_ls : j - 1 - plan.cells2.length < ls.length := by simp [ls, diskLoopDarts, hj2]
          have hfi := congrArg Cell.face hci; have hfj := congrArg Cell.face hcj
          have hsf' : P_fin.toMap.SameFace ⟨4 * (mPar + (j - 1 - plan.cells2.length)) + 2, hmono_lt _ hj2⟩
              (emb ⟨4 * (P_0.m + (i - 1)), by dsimp [PosRot.toMap]; wr_omega⟩) := by
            have h1 := hsf.symm; simp only [Fin.getElem_fin, hfi, hfj] at h1; exact h1
          have hfin_eq : (⟨4 * (mPar + (j - 1 - plan.cells2.length)) + 2, hmono_lt _ hj2⟩ : Fin P_fin.toMap.F) =
              ⟨4 * (P_par.m + (j - 1 - plan.cells2.length)) + 2, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp [mPar]; wr_omega)
          rw [hfin_eq] at hsf'
          exact (hdig_old (i - 1) hi2).2.2.1 ⟨j - 1 - plan.cells2.length, hj_ls⟩ hsf'
      · rcases hget_cell j hj_len with ⟨hj0, _⟩ | ⟨hj1, hj2, hcj⟩ | ⟨hj1, hj2, hcj⟩
        · wr_omega
        · wr_omega
        · have hi_ls : i - 1 - plan.cells2.length < ls.length := by simp [ls, diskLoopDarts, hi2]
          have hj_ls : j - 1 - plan.cells2.length < ls.length := by simp [ls, diskLoopDarts, hj2]
          have hfi := congrArg Cell.face hci; have hfj := congrArg Cell.face hcj
          have hsf' : P_fin.toMap.SameFace ⟨4 * (mPar + (i - 1 - plan.cells2.length)) + 2, hmono_lt _ hi2⟩
              ⟨4 * (mPar + (j - 1 - plan.cells2.length)) + 2, hmono_lt _ hj2⟩ := by
            simp only [Fin.getElem_fin, hfi, hfj] at hsf; exact hsf
          have hfi_eq : (⟨4 * (mPar + (i - 1 - plan.cells2.length)) + 2, hmono_lt _ hi2⟩ : Fin P_fin.toMap.F) =
              ⟨4 * (P_par.m + (i - 1 - plan.cells2.length)) + 2, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp [mPar]; wr_omega)
          have hfj_eq : (⟨4 * (mPar + (j - 1 - plan.cells2.length)) + 2, hmono_lt _ hj2⟩ : Fin P_fin.toMap.F) =
              ⟨4 * (P_par.m + (j - 1 - plan.cells2.length)) + 2, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp [mPar]; wr_omega)
          rw [hfi_eq, hfj_eq] at hsf'
          exact hDisj_mono_fin ⟨i - 1 - plan.cells2.length, hi_ls⟩ ⟨j - 1 - plan.cells2.length, hj_ls⟩
            (fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega) hsf'
    intro i j hij hi hj
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact hface_disj_lt i j hlt hi hj
    · exact fun h => hface_disj_lt j i hgt hj hi h.symm
  · -- (6) Every edge in a cell has both endpoints in `c.verts`
    intro c hc j hj
    rw [hcells_eq, List.mem_cons] at hc
    rcases hc with rfl | hc_rest
    · obtain ⟨hlt, h1, h2⟩ := hA.2.2.2.2.2.2.2.2.1 j (List.mem_toFinset.mpr hj)
      exact ⟨hlt, List.mem_toFinset.mp h1, List.mem_toFinset.mp h2⟩
    · rcases List.mem_append.mp hc_rest with hc2 | hc10
      · obtain ⟨⟨p, _⟩, hmem, rfl⟩ := List.mem_map.mp hc2
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi hget
        obtain ⟨_, hplen, hv_eq, _, _, j0, he_eq, _, hjoin⟩ := hc2_ok p (hget ▸ List.getElem_mem hi)
        rw [he_eq, List.mem_singleton] at hj; subst hj
        refine ⟨j0.2, ?_, ?_⟩
        · rw [hv_eq]
          rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
          · change (T.edge j0).1 ∈ p.1.ports; rw [h1, List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          · change (T.edge j0).1 ∈ p.1.ports; rw [h1, List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        · rw [hv_eq]
          rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩
          · change (T.edge j0).2 ∈ p.1.ports; rw [h2, List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          · change (T.edge j0).2 ∈ p.1.ports; rw [h2, List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
      · obtain ⟨⟨p, _⟩, hmem, rfl⟩ := List.mem_map.mp hc10
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi hget
        obtain ⟨_, _, hv_eq, j0, he_eq, _, hloop⟩ := hc10_ok p (hget ▸ List.getElem_mem hi)
        rw [he_eq, List.mem_singleton] at hj; subst hj
        exact ⟨j0.2, by rw [hv_eq, hloop]; simp, by rw [hv_eq, hloop]; simp⟩
  · -- (7) Every edge `j < T.m` belongs to a UNIQUE cell
    intro j hj
    have hcell_edges_ge1 : ∀ (k : Fin R.cells.length) (hkpos : 0 < k.1),
        R.cells[k].edges =
          if h : k.1 - 1 < plan.cells2.length then (plan.cells2[k.1 - 1]'h).1.edges
          else (plan.cells10[k.1 - 1 - plan.cells2.length]'(by have hk' : k.1 < 1 + plan.cells2.length + plan.cells10.length := hcells_len ▸ k.2; wr_omega)).1.edges := by
      intro ⟨k, hk⟩ hkpos
      dsimp only at hkpos ⊢
      rcases hget_cell k hk with ⟨rfl, _⟩ | ⟨_, h2, hck⟩ | ⟨h1, h2, hck⟩
      · wr_omega
      · rw [Fin.getElem_fin, hck]; simp [h2]
      · rw [Fin.getElem_fin, hck]
        have hnot : ¬ k - 1 < plan.cells2.length := by wr_omega
        simp [hnot]
    by_cases hjE : j ∈ A.insideEdges.toFinset
    · refine ⟨⟨0, by rw [hcells_len]; wr_omega⟩, by simp [hcells_eq, List.mem_toFinset.mp hjE], fun i' hi' => ?_⟩
      by_contra hne0
      have hpos : 0 < i'.1 := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      rw [hcell_edges_ge1 i' hpos] at hi'
      split_ifs at hi' with h2
      · obtain ⟨_, _, _, _, _, j0, he_eq, hj0_not, _⟩ := hc2_ok _ (List.getElem_mem h2)
        rw [he_eq, List.mem_singleton] at hi'; exact hj0_not (hi' ▸ hjE)
      · obtain ⟨_, _, _, j0, he_eq, hj0_not, _⟩ := hc10_ok _ (List.getElem_mem _)
        rw [he_eq, List.mem_singleton] at hi'; exact hj0_not (hi' ▸ hjE)
    · obtain ⟨i, hi_mem, hi_uniq⟩ := hedges_part j hj hjE
      refine ⟨⟨i.1 + 1, by rw [hcells_len]; have := i.2; wr_omega⟩, ?_, fun i' hi' => ?_⟩
      · rw [hcell_edges_ge1 _ (by dsimp; wr_omega)]
        dsimp only at hi_mem ⊢
        simp only [Nat.add_sub_cancel]
        split_ifs at hi_mem ⊢ <;> exact hi_mem
      · by_cases hi'0 : i'.1 = 0
        · exfalso; have h0 : i' = ⟨0, by rw [hcells_len]; wr_omega⟩ := Fin.ext hi'0
          rw [h0] at hi'; simp [hcells_eq] at hi'; exact hjE (List.mem_toFinset.mpr hi')
        · have hpos : 0 < i'.1 := Nat.pos_of_ne_zero hi'0
          rw [hcell_edges_ge1 i' hpos] at hi'
          have hlt' : i'.1 - 1 < plan.cells2.length + plan.cells10.length := by
            have hk' : i'.1 < 1 + plan.cells2.length + plan.cells10.length := hcells_len ▸ i'.2; wr_omega
          have hi'' : if h : i'.1 - 1 < plan.cells2.length then j ∈ (plan.cells2[i'.1 - 1]'h).1.edges
              else j ∈ (plan.cells10[i'.1 - 1 - plan.cells2.length]'(by wr_omega)).1.edges := by
            split_ifs at hi' ⊢ <;> exact hi'
          have hEq := hi_uniq ⟨i'.1 - 1, hlt'⟩ hi''
          exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this ⊢; wr_omega)
  · -- (8) Every vertex `v < T.n` is a node OR lies in `c_H.verts`
    intro v hv
    by_cases hv_ext : v ∈ cylExtVerts T A
    · exact Or.inl ((hIsNode_iff v).mpr hv_ext)
    · right
      have hvW : v ∈ A.insideVerts.toFinset := by
        by_contra hnotW
        apply hv_ext; exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, fun h => hnotW (Finset.mem_sdiff.mp h).1⟩
      exact ⟨_, by rw [hcells_eq]; exact List.mem_cons_self, List.mem_toFinset.mp hvW⟩
  · -- (9) For every cell `c`, `v ∈ c.verts → IsNode v → v ∈ c.ports`
    intro c hc v hv hvN
    rw [hIsNode_iff] at hvN
    rw [hcells_eq, List.mem_cons] at hc
    rcases hc with rfl | hc_rest
    · by_contra hnotC
      exact (Finset.mem_sdiff.mp hvN).2 (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv, fun h => hnotC (List.mem_toFinset.mp h)⟩)
    · rcases List.mem_append.mp hc_rest with hc2 | hc10
      · obtain ⟨⟨p, _⟩, hmem, rfl⟩ := List.mem_map.mp hc2
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi hget
        exact (hc2_ok p (hget ▸ List.getElem_mem hi)).2.2.1 ▸ hv
      · obtain ⟨⟨p, _⟩, hmem, rfl⟩ := List.mem_map.mp hc10
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi hget
        obtain ⟨_, hp_eq, hv_eq, _⟩ := hc10_ok p (hget ▸ List.getElem_mem hi)
        exact hp_eq.symm ▸ hv_eq ▸ hv
  · -- (10) Distinct cells share only nodes
    have hnon0_ext : ∀ k : Fin R.cells.length, 0 < k.1 → ∀ v ∈ R.cells[k].verts, v ∈ cylExtVerts T A := by
      intro ⟨k, hk⟩ hkpos v hv
      dsimp only at hkpos
      rcases hget_cell k hk with ⟨rfl, _⟩ | ⟨_, h2, hck⟩ | ⟨_, h2, hck⟩
      · wr_omega
      · rw [Fin.getElem_fin, hck] at hv; dsimp only at hv
        obtain ⟨hd_lt, hplen, hv_eq, hp0, hp1, _⟩ := hc2_ok _ (List.getElem_mem h2)
        rw [hv_eq] at hv
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv
        have h01 : idx = 0 ∨ idx = 1 := by wr_omega
        rcases h01 with rfl | rfl
        · rw [← hget, ← List.getD_eq_getElem _ 0 hidx, hp0]
          exact hvOld_mem _ (hP0_n ▸ P_0.origin_lt hP0 hd_lt)
        · rw [← hget, ← List.getD_eq_getElem _ 0 hidx, hp1]
          exact hvOld_mem _ (hP0_n ▸ P_0.origin_lt hP0 (twin_lt hd_lt))
      · rw [Fin.getElem_fin, hck] at hv; dsimp only at hv
        obtain ⟨hu_lt, _, hv_eq, _⟩ := hc10_ok _ (List.getElem_mem h2)
        rw [hv_eq, List.mem_singleton] at hv; rw [hv]; exact hvOld_mem _ hu_lt
    intro i j hij v hvi hvj
    rw [hIsNode_iff]
    by_cases hi0 : i.1 = 0
    · exact hnon0_ext j (Nat.pos_of_ne_zero fun hj0 => hij (Fin.ext (hi0.trans hj0.symm))) v hvj
    · exact hnon0_ext i (Nat.pos_of_ne_zero hi0) v hvi
  · -- `R.IsCylindrical`
    refine ⟨by dsimp only [R, cylOutputRendition]; simp, fun ⟨i, hi⟩ hne0 => ?_⟩
    rcases hget_cell i hi with ⟨rfl, _⟩ | ⟨_, h2, hci⟩ | ⟨_, h2, hci⟩
    · exact (hne0 rfl).elim
    · rw [Fin.getElem_fin, hci]; dsimp only; have := (hc2_ok _ (List.getElem_mem h2)).2.1; wr_omega
    · rw [Fin.getElem_fin, hci]; dsimp only; rw [(hc10_ok _ (List.getElem_mem h2)).2.1]; simp
  · -- `R.DepthAtMost ⟨T, Ω_T⟩ d`
    intro c hc hc4 Tr hTr
    rw [hcells_eq, List.mem_cons] at hc
    rcases hc with rfl | hc_rest
    · exact cylOutput_center_depth_le hS hA Tr hTr
    · exfalso
      rcases List.mem_append.mp hc_rest with hc2 | hc10
      · obtain ⟨⟨p, _⟩, hmem, rfl⟩ := List.mem_map.mp hc2
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi hget
        have := (hc2_ok p (hget ▸ List.getElem_mem hi)).2.1; dsimp at hc4; wr_omega
      · obtain ⟨⟨p, _⟩, hmem, rfl⟩ := List.mem_map.mp hc10
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
        dsimp only at hi hget
        have := (hc10_ok p (hget ▸ List.getElem_mem hi)).2.1; dsimp at hc4; rw [this] at hc4; simp at hc4

end

end MinorDecomp
