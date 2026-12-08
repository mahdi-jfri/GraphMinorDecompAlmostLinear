module

public import MinorDecomp.Society.DiskContract
public import MinorDecomp.Society.DiskSmallMath
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Plane.CycleSides
import MinorDecomp.Society.Peel
import MinorDecomp.Society.Stars
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.IntervalCases
import MinorDecomp.Wram.FastArithHook

/-!
# Auxiliary planarity test graph and hub removal for `Disk` (Lemma 8.3)

This file connects the word-RAM planarity test (`MinorDecomp/Planarity/Spec.lean`) to the
mathematical proof of **Lemma 8.3 (A vortex-free disk test)** and **Claim 8.A (Drawing small
pieces as stars)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. `IsDiskTestGraph S B nB vOld vNew H`: characterizes the simple auxiliary graph `H` on
   `nB + 1` vertices (`0..nB-1` indexing `B` via `vOld`/`vNew`, and `nB` as the outer wheel hub
   joined to every boundary vertex in `Ω`), with edges between `i, j < nB` iff `(vOld i, vOld j)` is
   adjacent in `S.graph.torso B` or consecutive along `S.sites`.
2. `diskTestGraph_not_planar_implies_cross`: if `¬ H.EmbedsIn 2 True`, then `S.HasProperCross`
   (by contrapositive from `torso_exteriorDiskDrawing`, `NodeMap.addStarInFace`, and
   `Map.isOrientable_of_eulerChar_eq_two`).
3. `diskTestGraph_filter_hub`: given any spherical `Planarity.RotationSystem` `R_rot` containing
   `H`, filtering to the original edges inside `0..nB-1` via `PosRot.filterEdges` produces a valid
   sphere `PosRot` `P_0` on `0..nB-1` whose outer face `f_out` (at `2 * d_0` or `2 * d_0 + 1` for
   the dart `d_0` from `Ω[0]` to `Ω[1]`) has exact length `|Ω|` carrying `Ω` in cyclic order.
4. `diskTestGraph_triple_faces`: doubling torso edges that lie on `∂f_out` (in proof only, via
   `PosRot.addParallelSeq`) yields an `ExteriorDiskDrawing`, so `claim_8_A_triple_faces` produces
   an even flag `2 * z_T` of `P_0` bounding a length-3 face off `f_out` for every realized
   3-terminal torso clique `{a, b, c}`, with distinct triples bounding distinct faces.
-/

namespace MinorDecomp

open Planarity

/-! ## Section 1: The auxiliary disk-test graph `IsDiskTestGraph` -/

@[expose] public section

/-- Specification of the simple auxiliary planarity-test graph `H` on `nB + 1` vertices for a
society `S` (`4 ≤ |Ω|`) and a 4-linked bag `B`:
* vertices `0, …, nB - 1` biject with `B` via `vOld` and `vNew`;
* vertex `nB` is the outer wheel hub `h_out`, adjacent to `{vNew w | w ∈ S.sites}`;
* two vertices `i, j < nB` are adjacent iff `vOld i, vOld j` are adjacent in `S.graph.torso B`
  or consecutive along `S.sites`. -/
def IsDiskTestGraph (S : Society) (B : Finset ℕ) (nB : ℕ) (vOld vNew : ℕ → ℕ) (H : Graph) : Prop :=
  H.IsSimple ∧
  H.n = nB + 1 ∧
  (∀ i < nB, vOld i ∈ B) ∧
  (∀ i < nB, vNew (vOld i) = i) ∧
  (∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v) ∧
  ∀ i j : ℕ, H.adj.Adj i j ↔
    (i < nB ∧ j < nB ∧
      ((S.graph.torso B).Adj (vOld i) (vOld j) ∨ ConsecutiveOnSites S.sites (vOld i) (vOld j))) ∨
    (i = nB ∧ j < nB ∧ vOld j ∈ S.sites) ∨
    (j = nB ∧ i < nB ∧ vOld i ∈ S.sites)

end

/-! ## Helpers on `ConsecutiveOnSites`, `H`, and 4-neighbour connectivity -/

private theorem consecutiveOnSites_unique_idx {Ω : List ℕ} (hΩ_len : 4 ≤ Ω.length)
    (hΩ_nd : Ω.Nodup) {i j : Fin Ω.length}
    (h : s(Ω[i], Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by wr_omega))) =
         s(Ω[j], Ω[(j.1 + 1) % Ω.length]'(Nat.mod_lt _ (by wr_omega)))) :
    i = j := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hΩ_nd).mp h1)
  · have hi1 := (List.Nodup.getElem_inj_iff hΩ_nd).mp h1
    have hi2 := (List.Nodup.getElem_inj_iff hΩ_nd).mp h2
    have := i.2; have := j.2
    by_cases hli : i.1 + 1 < Ω.length <;> by_cases hlj : j.1 + 1 < Ω.length
    · rw [Nat.mod_eq_of_lt hlj] at hi1; rw [Nat.mod_eq_of_lt hli] at hi2; wr_omega
    · have hj : j.1 + 1 = Ω.length := by wr_omega
      rw [hj, Nat.mod_self] at hi1; rw [Nat.mod_eq_of_lt hli] at hi2; wr_omega
    · have hi : i.1 + 1 = Ω.length := by wr_omega
      rw [Nat.mod_eq_of_lt hlj] at hi1; rw [hi, Nat.mod_self] at hi2; wr_omega
    · have hi : i.1 + 1 = Ω.length := by wr_omega
      have hj : j.1 + 1 = Ω.length := by wr_omega
      rw [hj, Nat.mod_self] at hi1; rw [hi, Nat.mod_self] at hi2; wr_omega

private theorem vOld_inj {S : Society} {B : Finset ℕ} {nB : ℕ} {vOld vNew : ℕ → ℕ} {H : Graph}
    (hH : IsDiskTestGraph S B nB vOld vNew H) {i j : ℕ} (hi : i < nB) (hj : j < nB)
    (heq : vOld i = vOld j) : i = j := by
  rw [← hH.2.2.2.1 i hi, ← hH.2.2.2.1 j hj, heq]

/-- Under the 4-neighbour bound on `S.graph.torso B` off `Ω`, deleting any `T ⊆ B` of size `≤ 3`
leaves every surviving `v ∈ B \ T` reachable from some surviving `ω ∈ Ω \ T` in `(S.graph.torso B)[B \ T]`. -/
private theorem torso_walk_to_omega_avoiding {S : Society} (hS : S.IsValid)
    {B : Finset ℕ} (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    {T : Finset ℕ} (hT : T.card ≤ 3) {v : ℕ} (hv : v ∈ B) (hvT : v ∉ T) :
    ∃ (ω : ℕ) (w : (S.graph.torso B).Walk v ω),
      ω ∈ S.sites ∧ ω ∉ T ∧ ∀ x ∈ w.support, x ∈ B ∧ x ∉ T := by
  classical
  let P : Set ℕ := {x | x ∈ B ∧ x ∉ T}
  let U : Finset ℕ := B.filter fun x => ∃ hx : x ∈ P, ((S.graph.torso B).induce P).Reachable ⟨v, hv, hvT⟩ ⟨x, hx⟩
  have hvU : v ∈ U := by
    simp only [U, Finset.mem_filter]
    exact ⟨hv, ⟨hv, hvT⟩, SimpleGraph.Reachable.refl _⟩
  have hU_sub : U ⊆ B := Finset.filter_subset _ _
  have hN_sub : torsoNbrs S.graph B U ⊆ T := by
    intro x hx
    simp only [torsoNbrs, Finset.mem_filter] at hx
    rcases hx with ⟨hxB, hxnotU, u, huU, hux⟩
    by_contra hxnotT
    apply hxnotU
    simp only [U, Finset.mem_filter] at huU ⊢
    rcases huU with ⟨_, _, hreach⟩
    exact ⟨hxB, ⟨hxB, hxnotT⟩, hreach.trans (SimpleGraph.Adj.reachable hux)⟩
  have hN_le : (torsoNbrs S.graph B U).card ≤ 3 := le_trans (Finset.card_le_card hN_sub) hT
  have hnot_disj : ¬ Disjoint U S.sites.toFinset := fun hdisj => by
    have h4 := lemma_8_2_c hS.1 hB.1 hB.2.1 hB.2.2.2 ⟨v, hvU⟩ hU_sub hdisj
    wr_omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨ω, hωU, hωΩ⟩ := hnot_disj
  simp only [U, Finset.mem_filter] at hωU
  obtain ⟨_, ⟨hωB, hωT⟩, ⟨w_ind⟩⟩ := hωU
  have hsup : ∀ x ∈ (w_ind.map (SimpleGraph.Embedding.induce P).toHom).support, x ∈ P := by
    intro x hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  exact ⟨ω, w_ind.map (SimpleGraph.Embedding.induce P).toHom, List.mem_toFinset.mp hωΩ, hωT, hsup⟩

/-! ## Section 2: Non-planarity of `H` implies a proper cross in `S` -/

public section

/-- If the auxiliary disk-test graph `H` does not embed in the sphere, then `S` has a proper cross
(contrapositive of `torso_exteriorDiskDrawing` + `NodeMap.addStarInFace`). -/
theorem diskTestGraph_not_planar_implies_cross {S : Society} (hS : S.IsValid)
    (hΩ4 : 4 ≤ S.sites.length) {B : Finset ℕ} (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    {nB : ℕ} {vOld vNew : ℕ → ℕ} {H : Graph} (hH : IsDiskTestGraph S B nB vOld vNew H)
    (hnp : ¬ H.EmbedsIn 2 True) : S.HasProperCross := by
  classical
  by_contra hnc
  apply hnp
  obtain ⟨D⟩ := torso_exteriorDiskDrawing hS hΩ4 hB hnc
  have hlab_sv : ∀ {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F},
      M.toMap.SameVertex x y → M.lab x = M.lab y := by
    intro M hM x y h
    exact congrArg (Quot.lift M.lab fun a b hab => by
      rcases hab with rfl | rfl
      · exact (hM.2.1 a).1.symm
      · exact (hM.2.1 a).2.symm) h
  have hdist : ∀ i j : Fin S.sites.length, i ≠ j →
      ¬ D.map.SameVertex (D.map.faceStep^[i.1] D.f_out) (D.map.faceStep^[j.1] D.f_out) := by
    intro i j hij hsv
    have hEq := (D.f_out_lab i).symm.trans ((hlab_sv D.isValid hsv).trans (D.f_out_lab j))
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff D.hΩ_nd).mp (Option.some.inj hEq)))
  obtain ⟨M_wh, emb, hub, spoke, hMv, hMχ, _, hlab_e, ht0_e, _, hsv_e, hse_e, _,
    hhub_lab, hhub_fresh, hsp_v, hsp_ne, hsp_not_old, _, _, _⟩ :=
    D.map.addStarInFace D.isValid (by wr_omega : 2 ≤ S.sites.length) D.f_out_len hdist
  have hχ2 : M_wh.toMap.eulerChar = 2 := hMχ.trans D.eulerChar
  have hori : M_wh.toMap.IsOrientable := Map.isOrientable_of_eulerChar_eq_two hMv.1 hχ2
  -- Vertex embedding `φ : ℕ → Fin M_wh.F`.
  let φ : ℕ → Fin M_wh.F := fun i =>
    if hi : i < nB then
      emb (Classical.choose ((D.isNode_iff (vOld i)).mpr (hH.2.2.1 i hi)))
    else hub
  have hφ_lab_lt : ∀ i (hi : i < nB), M_wh.lab (φ i) = some (vOld i) := fun i hi => by
    simp only [φ, hi, ↓reduceDIte, hlab_e]
    exact Classical.choose_spec ((D.isNode_iff (vOld i)).mpr (hH.2.2.1 i hi))
  have hφ_hub : φ nB = hub := by simp [φ]
  have hφ_inj : ∀ u < H.n, ∀ v < H.n, M_wh.toMap.SameVertex (φ u) (φ v) → u = v := by
    intro u hu v hv hsv
    rw [hH.2.1] at hu hv
    by_cases huB : u < nB <;> by_cases hvB : v < nB
    · have hEq := (hφ_lab_lt u huB).symm.trans ((hlab_sv hMv hsv).trans (hφ_lab_lt v hvB))
      exact vOld_inj hH huB hvB (Option.some.inj hEq)
    · have hv_eq : v = nB := by wr_omega
      subst hv_eq; rw [hφ_hub] at hsv
      have hEq := (hφ_lab_lt u huB).symm.trans ((hlab_sv hMv hsv).trans hhub_lab)
      cases hEq
    · have hu_eq : u = nB := by wr_omega
      subst hu_eq; rw [hφ_hub] at hsv
      have hEq := hhub_lab.symm.trans ((hlab_sv hMv hsv).trans (hφ_lab_lt v hvB))
      cases hEq
    · wr_omega
  -- For each edge `j : Fin H.m`, choose a flag `ψ j` in `M_wh` with the exact endpoints of `H.edge j`.
  have hedge_flag : ∀ j : Fin H.m,
      ∃ z : Fin M_wh.F,
        (M_wh.toMap.SameVertex z (φ (H.edge j).1) ∧ M_wh.toMap.SameVertex (M_wh.toMap.t0 z) (φ (H.edge j).2)) ∧
        -- Tag which edge family `z` belongs to for disjointness!
        (((H.edge j).1 < nB ∧ (H.edge j).2 < nB ∧
            (S.graph.torso B).Adj (vOld (H.edge j).1) (vOld (H.edge j).2) ∧
            ∃ z0 : Fin D.map.F, z = emb z0 ∧
              D.map.lab z0 = some (vOld (H.edge j).1) ∧ D.map.lab (D.map.t0 z0) = some (vOld (H.edge j).2) ∧
              ∀ k : Fin S.sites.length, ¬ D.map.SameEdge z0 (D.map.faceStep^[k.1] D.f_out)) ∨
         ((H.edge j).1 < nB ∧ (H.edge j).2 < nB ∧
            ¬ (S.graph.torso B).Adj (vOld (H.edge j).1) (vOld (H.edge j).2) ∧
            ∃ k : Fin S.sites.length, M_wh.toMap.SameEdge z (emb (D.map.faceStep^[k.1] D.f_out)) ∧
              s(vOld (H.edge j).1, vOld (H.edge j).2) =
                s(S.sites[k], S.sites[(k.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega)))) ∨
         (∃ k : Fin S.sites.length, M_wh.toMap.SameEdge z (spoke k) ∧
            s((H.edge j).1, (H.edge j).2) = s(nB, vNew S.sites[k]))) := by
    intro j
    wr_set u := (H.edge j).1
    wr_set v := (H.edge j).2
    have huv_ne : u ≠ v := hH.1.2.1 _ (List.getElem_mem j.2)
    have hadj : H.adj.Adj u v := ⟨huv_ne, H.edge j, List.getElem_mem j.2, Or.inl ⟨rfl, rfl⟩⟩
    rcases (hH.2.2.2.2.2 u v).mp hadj with ⟨hu, hv, ht | hc⟩ | ⟨hu_eq, hv, hv_om⟩ | ⟨hv_eq, hu, hu_om⟩
    · -- Torso edge: use `D.extEdge`.
      obtain ⟨z0, hz1, hz2, hno, _⟩ := D.extEdge (vOld u) (vOld v) ht
      refine ⟨emb z0, ⟨?_, ?_⟩, Or.inl ⟨hu, hv, ht, z0, rfl, hz1, hz2, hno⟩⟩
      · exact hMv.2.2 (emb z0) (φ u) (vOld u) (by rw [hlab_e, hz1]) (hφ_lab_lt u hu)
      · exact hMv.2.2 (M_wh.toMap.t0 (emb z0)) (φ v) (vOld v) (by rw [ht0_e, hlab_e, hz2]) (hφ_lab_lt v hv)
    · by_cases ht : (S.graph.torso B).Adj (vOld u) (vOld v)
      · obtain ⟨z0, hz1, hz2, hno, _⟩ := D.extEdge (vOld u) (vOld v) ht
        refine ⟨emb z0, ⟨?_, ?_⟩, Or.inl ⟨hu, hv, ht, z0, rfl, hz1, hz2, hno⟩⟩
        · exact hMv.2.2 (emb z0) (φ u) (vOld u) (by rw [hlab_e, hz1]) (hφ_lab_lt u hu)
        · exact hMv.2.2 (M_wh.toMap.t0 (emb z0)) (φ v) (vOld v) (by rw [ht0_e, hlab_e, hz2]) (hφ_lab_lt v hv)
      · -- Consecutive boundary cycle edge not in torso: use `emb (faceStep^[k] f_out)` (or its
        -- `t0`).
        obtain ⟨k, hdir⟩ := hc
        let r_k := D.map.faceStep^[k.1] D.f_out
        have hlab_r1 : D.map.lab r_k = some S.sites[k] := D.f_out_lab k
        have hlab_r2 : D.map.lab (D.map.t0 r_k) = some (S.sites[(k.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega))) := by
          have hstep : D.map.faceStep r_k = D.map.faceStep^[(k.1 + 1) % S.sites.length] D.f_out := by
            dsimp only [r_k]
            rw [← Function.iterate_succ_apply' D.map.faceStep k.1 D.f_out,
              ← D.map.faceStep_iterate_mod_faceLength D.f_out (k.1 + 1), D.f_out_len]
          have hlab_t1 : D.map.lab (D.map.t1 (D.map.t0 r_k)) =
              some (S.sites[(k.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega))) := by
            change D.map.lab (D.map.faceStep r_k) = _
            rw [hstep]; exact D.f_out_lab ⟨(k.1 + 1) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
          exact ((D.isValid.2.1 (D.map.t0 r_k)).1).symm.trans hlab_t1
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨emb r_k, ⟨?_, ?_⟩, Or.inr (Or.inl ⟨hu, hv, ht, k, M_wh.toMap.sameEdge_refl _, by rw [h1, h2]⟩)⟩
          · exact hMv.2.2 (emb r_k) (φ u) (vOld u) (by rw [hlab_e, hlab_r1, h1]) (hφ_lab_lt u hu)
          · exact hMv.2.2 (M_wh.toMap.t0 (emb r_k)) (φ v) (vOld v) (by rw [ht0_e, hlab_e, hlab_r2, h2]) (hφ_lab_lt v hv)
        · refine ⟨M_wh.toMap.t0 (emb r_k), ⟨?_, ?_⟩,
            Or.inr (Or.inl ⟨hu, hv, ht, k, (M_wh.toMap.sameEdge_t0 _).symm, by rw [h1, h2, Sym2.eq_swap]⟩)⟩
          · exact hMv.2.2 (M_wh.toMap.t0 (emb r_k)) (φ u) (vOld u) (by rw [ht0_e, hlab_e, hlab_r2, h1]) (hφ_lab_lt u hu)
          · rw [hMv.1.t0_t0]
            exact hMv.2.2 (emb r_k) (φ v) (vOld v) (by rw [hlab_e, hlab_r1, h2]) (hφ_lab_lt v hv)
    · -- Spoke edge `(nB, v)` with `vOld v ∈ S.sites`.
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv_om
      let kf : Fin S.sites.length := ⟨k, hk⟩
      have hlab_t0 : M_wh.lab (M_wh.toMap.t0 (spoke kf)) = some (vOld v) := by
        have := (hlab_sv hMv (hsp_v kf).2).trans (by rw [hlab_e, D.f_out_lab kf])
        exact this.trans (congrArg some hget)
      refine ⟨spoke kf, ⟨?_, ?_⟩, Or.inr (Or.inr ⟨kf, M_wh.toMap.sameEdge_refl _, ?_⟩)⟩
      · rw [hu_eq, hφ_hub]; exact (hsp_v kf).1
      · exact hMv.2.2 (M_wh.toMap.t0 (spoke kf)) (φ v) (vOld v) hlab_t0 (hφ_lab_lt v hv)
      · rw [hu_eq, ← hH.2.2.2.1 v hv, ← hget]; rfl
    · -- Spoke edge `(u, nB)` with `vOld u ∈ S.sites`.
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hu_om
      let kf : Fin S.sites.length := ⟨k, hk⟩
      have hlab_t0 : M_wh.lab (M_wh.toMap.t0 (spoke kf)) = some (vOld u) := by
        have := (hlab_sv hMv (hsp_v kf).2).trans (by rw [hlab_e, D.f_out_lab kf])
        exact this.trans (congrArg some hget)
      refine ⟨M_wh.toMap.t0 (spoke kf), ⟨?_, ?_⟩,
        Or.inr (Or.inr ⟨kf, (M_wh.toMap.sameEdge_t0 _).symm, ?_⟩)⟩
      · exact hMv.2.2 (M_wh.toMap.t0 (spoke kf)) (φ u) (vOld u) hlab_t0 (hφ_lab_lt u hu)
      · rw [hMv.1.t0_t0, hv_eq, hφ_hub]; exact (hsp_v kf).1
      · rw [hv_eq, ← hH.2.2.2.1 u hu, ← hget, Sym2.eq_swap]; rfl
  choose ψ hψ_ends hψ_tag using hedge_flag
  have hψ_inj : ∀ i j : Fin H.m, M_wh.toMap.SameEdge (ψ i) (ψ j) → i = j := by
    intro i j hse
    -- Since `H.IsSimple`, it suffices to show `s((H.edge i).1, (H.edge i).2) = s((H.edge j).1, (H.edge j).2)`.
    suffices hpair : s((H.edge i).1, (H.edge i).2) = s((H.edge j).1, (H.edge j).2) by
      have hnd := hH.1.2.2
      have hmap : (H.edges.map fun e => s(e.1, e.2))[i.1]'(by simp; exact i.2) =
                  (H.edges.map fun e => s(e.1, e.2))[j.1]'(by simp; exact j.2) := by
        simp only [List.getElem_map]; exact hpair
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hmap)
    rcases hψ_tag i with ⟨hi1, hi2, _, zi, hzi, hzi1, hzi2, hzi_no⟩ |
      ⟨hi1, hi2, _, ki, hse_ki, hpair_i⟩ | ⟨ki, hse_ki, hpair_i⟩ <;>
    rcases hψ_tag j with ⟨hj1, hj2, _, zj, hzj, hzj1, hzj2, hzj_no⟩ |
      ⟨hj1, hj2, _, kj, hse_kj, hpair_j⟩ | ⟨kj, hse_kj, hpair_j⟩
    · -- Both non-boundary cycle torso edges
      rw [hzi, hzj, hse_e] at hse
      rcases (D.map.sameEdge_iff D.isValid.1).mp hse with rfl | rfl | rfl | rfl
      · have h1 := vOld_inj hH hi1 hj1 (Option.some.inj (hzi1.symm.trans hzj1))
        have h2 := vOld_inj hH hi2 hj2 (Option.some.inj (hzi2.symm.trans hzj2))
        rw [h1, h2]
      · have h1 := vOld_inj hH hi1 hj2 (Option.some.inj (hzi1.symm.trans (by rw [D.isValid.1.t0_t0] at hzj2; exact hzj2)))
        have h2 := vOld_inj hH hi2 hj1 (Option.some.inj (hzi2.symm.trans hzj1))
        rw [h1, h2, Sym2.eq_swap]
      · have h1 := vOld_inj hH hi1 hj1 (Option.some.inj (hzi1.symm.trans ((D.isValid.2.1 zi).2.symm.trans hzj1)))
        have h2 := vOld_inj hH hi2 hj2 (Option.some.inj (hzi2.symm.trans
          ((D.isValid.2.1 (D.map.t0 zi)).2.symm.trans (by rw [← D.isValid.1.t0_t2]; exact hzj2))))
        rw [h1, h2]
      · have h1 := vOld_inj hH hi1 hj2 (Option.some.inj (hzi1.symm.trans
          ((D.isValid.2.1 zi).2.symm.trans (by rw [D.isValid.1.t0_t0] at hzj2; exact hzj2))))
        have h2 := vOld_inj hH hi2 hj1 (Option.some.inj (hzi2.symm.trans
          ((D.isValid.2.1 (D.map.t0 zi)).2.symm.trans (by rw [← D.isValid.1.t0_t2]; exact hzj1))))
        rw [h1, h2, Sym2.eq_swap]
    · -- Non-boundary cycle vs boundary cycle: impossible
      exfalso; rw [hzi] at hse
      exact hzi_no kj ((hse_e _ _).mp (hse.trans hse_kj))
    · -- Non-boundary cycle vs spoke: impossible
      exfalso; rw [hzi] at hse
      exact hsp_not_old kj zi (hse_kj.symm.trans hse.symm)
    · -- Boundary cycle vs non-boundary cycle: impossible
      exfalso; rw [hzj] at hse
      exact hzj_no ki ((hse_e _ _).mp (hse.symm.trans hse_ki))
    · -- Both boundary cycle edges: same edge in `D.map` → same `k` (since `|Ω| ≥ 4` and `Ω.Nodup`).
      have hse_d : D.map.SameEdge (D.map.faceStep^[ki.1] D.f_out) (D.map.faceStep^[kj.1] D.f_out) :=
        (hse_e _ _).mp (hse_ki.symm.trans (hse.trans hse_kj))
      have hk_eq : ki = kj := by
        have hlab_r : ∀ k : Fin S.sites.length,
            D.map.lab (D.map.faceStep^[k.1] D.f_out) = some S.sites[k] ∧
            D.map.lab (D.map.t0 (D.map.faceStep^[k.1] D.f_out)) =
              some (S.sites[(k.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega))) := fun k => by
          refine ⟨D.f_out_lab k, ?_⟩
          have hstep : D.map.faceStep (D.map.faceStep^[k.1] D.f_out) =
              D.map.faceStep^[(k.1 + 1) % S.sites.length] D.f_out := by
            rw [← Function.iterate_succ_apply' D.map.faceStep k.1 D.f_out,
              ← D.map.faceStep_iterate_mod_faceLength D.f_out (k.1 + 1), D.f_out_len]
          exact ((D.isValid.2.1 _).1).symm.trans
            (by change D.map.lab (D.map.faceStep _) = _; rw [hstep]; exact D.f_out_lab ⟨_, Nat.mod_lt _ (by wr_omega)⟩)
        have hpair_k : s(S.sites[ki], S.sites[(ki.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega))) =
            s(S.sites[kj], S.sites[(kj.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega))) := by
          obtain ⟨h1a, h1b⟩ := hlab_r ki; obtain ⟨h2a, h2b⟩ := hlab_r kj
          rcases (D.map.sameEdge_iff D.isValid.1).mp hse_d with h | h | h | h
          · rw [h] at h2a h2b
            rw [Option.some.inj (h1a.symm.trans h2a), Option.some.inj (h1b.symm.trans h2b)]
          · rw [h] at h2a h2b; rw [D.isValid.1.t0_t0] at h2b
            rw [Option.some.inj (h1a.symm.trans h2b), Option.some.inj (h1b.symm.trans h2a), Sym2.eq_swap]
          · rw [h] at h2a h2b
            rw [Option.some.inj (h1a.symm.trans ((D.isValid.2.1 _).2.symm.trans h2a)),
              Option.some.inj (h1b.symm.trans ((D.isValid.2.1 _).2.symm.trans (by rw [← D.isValid.1.t0_t2]; exact h2b)))]
          · rw [h] at h2a h2b; rw [D.isValid.1.t0_t0] at h2b
            rw [Option.some.inj (h1a.symm.trans ((D.isValid.2.1 _).2.symm.trans h2b)),
              Option.some.inj (h1b.symm.trans ((D.isValid.2.1 _).2.symm.trans (by rw [← D.isValid.1.t0_t2]; exact h2a))),
              Sym2.eq_swap]
        exact consecutiveOnSites_unique_idx hΩ4 D.hΩ_nd hpair_k
      subst hk_eq
      have hvo := hpair_i.trans hpair_j.symm
      rw [Sym2.eq_iff] at hvo ⊢
      rcases hvo with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨vOld_inj hH hi1 hj1 h1, vOld_inj hH hi2 hj2 h2⟩
      · exact Or.inr ⟨vOld_inj hH hi1 hj2 h1, vOld_inj hH hi2 hj1 h2⟩
    · -- Boundary cycle vs spoke: impossible
      exfalso
      exact hsp_not_old kj _ (hse_kj.symm.trans (hse.symm.trans hse_ki))
    · -- Spoke vs non-boundary cycle: impossible
      exfalso; rw [hzj] at hse
      exact hsp_not_old ki zj (hse_ki.symm.trans hse)
    · -- Spoke vs boundary cycle: impossible
      exfalso
      exact hsp_not_old ki _ (hse_ki.symm.trans (hse.trans hse_kj))
    · -- Both spokes
      have hk_eq : ki = kj := by
        by_contra hne
        exact hsp_ne ki kj hne (hse_ki.symm.trans (hse.trans hse_kj))
      rw [hpair_i, hpair_j, hk_eq]
  exact ⟨M_wh.toMap, hMv.1, hχ2, ⟨fun _ => trivial, fun _ => hori⟩, φ, ψ, hφ_inj, hψ_inj, hψ_ends⟩

end

/-! ## Section 3: Hub removal and outer face characterization -/

/-- Helper: in a valid `PosRot` with `P.toMap` closed and `eulerChar = 2`, if `Δ = [f0, f1, f2]` is
a simple 3-cycle of edges in `P.toMap` (where each edge of `Δ` is the unique edge between its
endpoints) and every flag outside `Δ` has an endpoint in a connected set `W` disjoint from the
vertices of `Δ`, then the side of `Δ` not containing `W` is a single triangular face `f_tri`
bounded exclusively by the 3 edges of `Δ`. -/
public theorem posRot_empty_triangle_face {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    (hχ : P.toMap.eulerChar = 2)
    {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    {dab dbc dca : ℕ}
    (hdab : dab < 2 * P.m) (hdbc : dbc < 2 * P.m) (hdca : dca < 2 * P.m)
    (h_ab : P.origin dab = a ∧ P.target dab = b)
    (h_bc : P.origin dbc = b ∧ P.target dbc = c)
    (h_ca : P.origin dca = c ∧ P.target dca = a)
    (hsimple : ∀ e₁ < P.m, ∀ e₂ < P.m,
      s((P.ends.getD e₁ (0, 0)).1, (P.ends.getD e₁ (0, 0)).2) =
      s((P.ends.getD e₂ (0, 0)).1, (P.ends.getD e₂ (0, 0)).2) → e₁ = e₂)
    (hloopless : ∀ e < P.m, (P.ends.getD e (0, 0)).1 ≠ (P.ends.getD e (0, 0)).2)
    {w0 : ℕ} (hw0_lt : w0 < P.n) (hw0_ne : w0 ≠ a ∧ w0 ≠ b ∧ w0 ≠ c)
    (hreach : ∀ u (hu : u < P.n), u ≠ a → u ≠ b → u ≠ c →
      ∃ p : P.adj.Walk ⟨u, hu⟩ ⟨w0, hw0_lt⟩,
        ∀ x ∈ p.support, x.1 ≠ a ∧ x.1 ≠ b ∧ x.1 ≠ c) :
    (P.nextDart (twin dab) = dbc ∧ P.nextDart (twin dbc) = dca ∧ P.nextDart (twin dca) = dab) ∨
    (P.nextDart dab = twin dca ∧ P.nextDart dca = twin dbc ∧ P.nextDart dbc = twin dab) := by
  let M := P.toMap
  let fab : Fin M.F := ⟨2 * dab, by dsimp [M, PosRot.toMap]; wr_omega⟩
  let fbc : Fin M.F := ⟨2 * dbc, by dsimp [M, PosRot.toMap]; wr_omega⟩
  let fca : Fin M.F := ⟨2 * dca, by dsimp [M, PosRot.toMap]; wr_omega⟩
  let Δ : List (Fin M.F) := [fab, fbc, fca]
  have horig_t0 : ∀ z : Fin M.F, P.origin ((M.t0 z).1 / 2) = P.target (z.1 / 2) := fun z => by
    have hz : z.1 / 2 < 2 * P.m := by have := z.2; dsimp [M, PosRot.toMap] at *; wr_omega
    rcases Nat.mod_two_eq_zero_or_one z.1 with hm | hm
    · have hz' : z = ⟨2 * (z.1 / 2), by dsimp [M, PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      conv_lhs => rw [hz', P.toMap_t0_even _ hz]
      dsimp only [PosRot.target]; rw [show (2 * twin (z.1 / 2) + 1) / 2 = twin (z.1 / 2) by wr_omega]
    · have hz' : z = ⟨2 * (z.1 / 2) + 1, by dsimp [M, PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      conv_lhs => rw [hz', P.toMap_t0_odd _ hz]
      dsimp only [PosRot.target]; rw [show (2 * twin (z.1 / 2)) / 2 = twin (z.1 / 2) by wr_omega]
  have hpair_of_dart : ∀ d < 2 * P.m,
      s(P.origin d, P.target d) = s((P.ends.getD (d / 2) (0, 0)).1, (P.ends.getD (d / 2) (0, 0)).2) := by
    intro d _
    unfold PosRot.target PosRot.origin twin
    rcases Nat.mod_two_eq_zero_or_one d with hm | hm
    · simp only [hm, ↓reduceIte, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega,
        show (1 : ℕ) ≠ 0 by decide]
    · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (d - 1) % 2 = 0 by wr_omega,
        show (d - 1) / 2 = d / 2 by wr_omega, Sym2.eq_swap]
  have hΔ_cyc : M.IsCycle Δ := by
    refine ⟨by simp [Δ], ?_, ?_, ?_⟩
    · intro i j hij hsv
      rw [P.sameVertex_toMap_iff hP] at hsv
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; simp [Δ] at hi hj
      interval_cases i <;> interval_cases j
      all_goals try exact hij (Fin.ext rfl)
      all_goals simp only [Δ, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
        fab, fbc, fca, show 2 * dab / 2 = dab by wr_omega, show 2 * dbc / 2 = dbc by wr_omega,
        show 2 * dca / 2 = dca by wr_omega, h_ab.1, h_bc.1, h_ca.1] at hsv
      · exact hab hsv
      · exact hca hsv.symm
      · exact hab hsv.symm
      · exact hbc hsv
      · exact hca hsv
      · exact hbc hsv.symm
    · intro i j hij hse
      rw [P.sameEdge_toMap_iff] at hse
      have hne_e : ∀ d1 d2 (h1 : d1 < 2 * P.m) (h2 : d2 < 2 * P.m),
          s(P.origin d1, P.target d1) ≠ s(P.origin d2, P.target d2) → 2 * d1 / 4 ≠ 2 * d2 / 4 := by
        intro d1 d2 h1 h2 hne heq
        have hdiv : d1 / 2 = d2 / 2 := by wr_omega
        exact hne ((hpair_of_dart d1 h1).trans ((congrArg (fun k => s((P.ends.getD k (0, 0)).1, (P.ends.getD k (0, 0)).2)) hdiv).trans (hpair_of_dart d2 h2).symm))
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; simp [Δ] at hi hj
      interval_cases i <;> interval_cases j
      all_goals try exact hij (Fin.ext rfl)
      all_goals simp only [Δ, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, fab, fbc, fca] at hse
      · exact hne_e dab dbc hdab hdbc (fun hEq => by rw [h_ab.1, h_ab.2, h_bc.1, h_bc.2, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab h; exact hca h.symm]) hse
      · exact hne_e dab dca hdab hdca (fun hEq => by rw [h_ab.1, h_ab.2, h_ca.1, h_ca.2, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hca h.symm; exact hbc h]) hse
      · exact hne_e dbc dab hdbc hdab (fun hEq => by rw [h_ab.1, h_ab.2, h_bc.1, h_bc.2, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hab h.symm; exact hca h]) hse
      · exact hne_e dbc dca hdbc hdca (fun hEq => by rw [h_bc.1, h_bc.2, h_ca.1, h_ca.2, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hbc h; exact hab h.symm]) hse
      · exact hne_e dca dab hdca hdab (fun hEq => by rw [h_ab.1, h_ab.2, h_ca.1, h_ca.2, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hca h; exact hbc h.symm]) hse
      · exact hne_e dca dbc hdca hdbc (fun hEq => by rw [h_bc.1, h_bc.2, h_ca.1, h_ca.2, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hbc h.symm; exact hab h]) hse
    · intro i
      rw [P.sameVertex_toMap_iff hP, horig_t0]
      rcases i with ⟨i, hi⟩; simp [Δ] at hi
      interval_cases i <;>
        simp [Δ, fab, fbc, fca, show 2 * dab / 2 = dab by wr_omega, show 2 * dbc / 2 = dbc by wr_omega,
          show 2 * dca / 2 = dca by wr_omega, h_ab.1, h_ab.2, h_bc.1, h_bc.2, h_ca.1, h_ca.2]
  obtain ⟨_, hsep, hcov⟩ := M.cycle_two_sides hCl hχ hΔ_cyc
  -- Pick a base flag `fw0` at `w0`.
  have hw0_deg : 0 < (P.rot.getD w0 []).length := hP.deg_pos w0 hw0_lt
  wr_set dw0 := (P.rot.getD w0 [])[0]'hw0_deg
  have hdw0_mem : dw0 ∈ P.rot.getD w0 [] := List.getElem_mem hw0_deg
  have hdw0_lt : dw0 < 2 * P.m := (hP.rot_mem w0 hw0_lt dw0 hdw0_mem).1
  have hdw0_orig : P.origin dw0 = w0 := (hP.rot_mem w0 hw0_lt dw0 hdw0_mem).2
  let fw0 : Fin M.F := ⟨2 * dw0, by dsimp [M, PosRot.toMap]; wr_omega⟩
  -- Every flag `z` with `P.origin (z.1 / 2) ∉ {a, b, c}` lies in the same side of `Δ` as `fw0`.
  have hside_not_abc : ∀ z : Fin M.F,
      P.origin (z.1 / 2) ≠ a → P.origin (z.1 / 2) ≠ b → P.origin (z.1 / 2) ≠ c →
      M.SameFaceSide Δ z fw0 := by
    intro z hna hnb hnc
    have hz_d : z.1 / 2 < 2 * P.m := by have := z.2; dsimp [M, PosRot.toMap] at *; wr_omega
    wr_set u := P.origin (z.1 / 2)
    have hu_lt : u < P.n := P.origin_lt hP hz_d
    obtain ⟨p, hp⟩ := hreach u hu_lt hna hnb hnc
    -- Lift `p : P.adj.Walk ⟨u, hu_lt⟩ ⟨w0, hw0_lt⟩` to `M.graph.Walk`.
    let vertOf : Fin P.n → Quot M.vStep := fun x =>
      let hpos := hP.deg_pos x.1 x.2
      let d := (P.rot.getD x.1 [])[0]'hpos
      have hd : d < 2 * P.m := (hP.rot_mem x.1 x.2 d (List.getElem_mem hpos)).1
      Quot.mk M.vStep ⟨2 * d, by dsimp [M, PosRot.toMap]; wr_omega⟩
    have hvertOf_eq : ∀ (x : Fin P.n) (w : Fin M.F), P.origin (w.1 / 2) = x.1 →
        Quot.mk M.vStep w = vertOf x := by
      intro x w hw
      dsimp only [vertOf]
      change P.toMap.SameVertex w _
      rw [P.sameVertex_toMap_iff hP]
      have hpos := hP.deg_pos x.1 x.2
      have hor := (hP.rot_mem x.1 x.2 _ (List.getElem_mem hpos)).2
      rw [show 2 * (P.rot.getD x.1 [])[0] / 2 = (P.rot.getD x.1 [])[0] by wr_omega, hor, hw]
    have hmap_adj : ∀ x y : Fin P.n, P.adj.Adj x y → M.graph.Adj (vertOf x) (vertOf y) := by
      intro x y hxy
      obtain ⟨hne_xy, e, he, hdir⟩ := (show x ≠ y ∧ ∃ e < P.m,
        ((P.ends.getD e (0, 0)).1 = x.1 ∧ (P.ends.getD e (0, 0)).2 = y.1) ∨
        ((P.ends.getD e (0, 0)).1 = y.1 ∧ (P.ends.getD e (0, 0)).2 = x.1) from hxy)
      refine ⟨fun h => hne_xy ?_, ⟨4 * e, by dsimp [M, PosRot.toMap]; wr_omega⟩, ?_⟩
      · have hpos_x := hP.deg_pos x.1 x.2; have hpos_y := hP.deg_pos y.1 y.2
        have hx_o := (hP.rot_mem x.1 x.2 _ (List.getElem_mem hpos_x)).2
        have hy_o := (hP.rot_mem y.1 y.2 _ (List.getElem_mem hpos_y)).2
        have hEq := (P.sameVertex_toMap_iff hP).mp h
        simp only [show 2 * (P.rot.getD x.1 [])[0] / 2 = (P.rot.getD x.1 [])[0] by wr_omega,
          show 2 * (P.rot.getD y.1 [])[0] / 2 = (P.rot.getD y.1 [])[0] by wr_omega, hx_o, hy_o] at hEq
        exact Fin.ext hEq
      · have ho0 : P.origin ((4 * e) / 2) = (P.ends.getD e (0, 0)).1 := by
          unfold PosRot.origin; simp [show 4 * e / 2 = 2 * e by wr_omega, show (2 * e) % 2 = 0 by wr_omega,
            show (2 * e) / 2 = e by wr_omega]
        have ho1 : P.origin ((M.t0 ⟨4 * e, by dsimp [M, PosRot.toMap]; wr_omega⟩).1 / 2) =
            (P.ends.getD e (0, 0)).2 := by
          rw [horig_t0]; unfold PosRot.target PosRot.origin twin
          simp [show 4 * e / 2 = 2 * e by wr_omega, show (2 * e) % 2 = 0 by wr_omega,
            show (2 * e + 1) % 2 = 1 by wr_omega, show (2 * e + 1) / 2 = e by wr_omega]
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hvertOf_eq x _ (ho0.trans h1), hvertOf_eq y _ (ho1.trans h2)⟩
        · exact Or.inr ⟨hvertOf_eq y _ (ho0.trans h1), hvertOf_eq x _ (ho1.trans h2)⟩
    let hom : P.adj →g M.graph := ⟨vertOf, fun h => hmap_adj _ _ h⟩
    have havoid : ∀ q ∈ (p.map hom).support, ∀ c' ∈ Δ, Quot.mk M.vStep c' ≠ q := by
      intro q hq c' hc' hEq
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      obtain ⟨hxa, hxb, hxc⟩ := hp x hx
      have hor_x : P.origin (c'.1 / 2) = x.1 := by
        have hpos := hP.deg_pos x.1 x.2
        have hor := (hP.rot_mem x.1 x.2 _ (List.getElem_mem hpos)).2
        change Quot.mk M.vStep c' = vertOf x at hEq
        dsimp only [vertOf] at hEq
        have hsv := (P.sameVertex_toMap_iff hP).mp hEq
        rw [show 2 * (P.rot.getD x.1 [])[0] / 2 = (P.rot.getD x.1 [])[0] by wr_omega, hor] at hsv
        exact hsv
      simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl
      · exact hxa (by simpa [fab, show 2 * dab / 2 = dab by wr_omega, h_ab.1] using hor_x.symm)
      · exact hxb (by simpa [fbc, show 2 * dbc / 2 = dbc by wr_omega, h_bc.1] using hor_x.symm)
      · exact hxc (by simpa [fca, show 2 * dca / 2 = dca by wr_omega, h_ca.1] using hor_x.symm)
    exact M.sameFaceSide_of_walk_avoiding_cycle hCl hΔ_cyc (p.map hom) havoid
      (hvertOf_eq ⟨u, hu_lt⟩ z rfl)
      (hvertOf_eq ⟨w0, hw0_lt⟩ fw0 (by dsimp [fw0]; rw [show 2 * dw0 / 2 = dw0 by wr_omega]; exact hdw0_orig))
  -- Every flag NOT on `Δ` lies in the same side as `fw0` (since `P` is simple and loopless!).
  have hnot_on_side : ∀ z : Fin M.F, ¬ M.OnCycle Δ z → M.SameFaceSide Δ z fw0 := by
    intro z hnot
    have hz_d : z.1 / 2 < 2 * P.m := by have := z.2; dsimp [M, PosRot.toMap] at *; wr_omega
    wr_set d := z.1 / 2
    by_cases h1 : P.origin d ≠ a ∧ P.origin d ≠ b ∧ P.origin d ≠ c
    · exact hside_not_abc z h1.1 h1.2.1 h1.2.2
    · by_cases h2 : P.target d ≠ a ∧ P.target d ≠ b ∧ P.target d ≠ c
      · have ht0_side : M.SameFaceSide Δ (M.t0 z) fw0 :=
          hside_not_abc (M.t0 z) (by rw [horig_t0]; exact h2.1) (by rw [horig_t0]; exact h2.2.1)
            (by rw [horig_t0]; exact h2.2.2)
        exact Relation.EqvGen.trans _ (M.t0 z) _
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))) ht0_side
      · exfalso
        have h1' : P.origin d = a ∨ P.origin d = b ∨ P.origin d = c := by tauto
        have h2' : P.target d = a ∨ P.target d = b ∨ P.target d = c := by tauto
        have hne_ot : P.origin d ≠ P.target d := by
          have he_lt : d / 2 < P.m := by wr_omega
          have hll := hloopless (d / 2) he_lt
          unfold PosRot.target PosRot.origin twin
          rcases Nat.mod_two_eq_zero_or_one d with hm | hm
          · simp only [hm, ↓reduceIte, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega,
              show (1 : ℕ) ≠ 0 by decide]; exact hll
          · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (d - 1) % 2 = 0 by wr_omega,
              show (d - 1) / 2 = d / 2 by wr_omega]; exact hll.symm
        have hsame_e : ∀ d' (hd' : d' < 2 * P.m) (f' : Fin M.F),
            f'.1 = 2 * d' → s(P.origin d, P.target d) = s(P.origin d', P.target d') →
            M.SameEdge f' z := by
          intro d' hd' f' hf' hp
          rw [P.sameEdge_toMap_iff, hf']
          have h1e := (hpair_of_dart d hz_d).symm.trans (hp.trans (hpair_of_dart d' hd'))
          have heq := hsimple (d / 2) (by wr_omega) (d' / 2) (by wr_omega) h1e
          wr_omega
        rcases h1' with ho | ho | ho <;> rcases h2' with ht | ht | ht
        all_goals try exact hne_ot (ho.trans ht.symm)
        · exact hnot ⟨fab, by simp [Δ], hsame_e dab hdab fab rfl (by rw [ho, ht, h_ab.1, h_ab.2])⟩
        · exact hnot ⟨fca, by simp [Δ], hsame_e dca hdca fca rfl (by rw [ho, ht, h_ca.1, h_ca.2, Sym2.eq_swap])⟩
        · exact hnot ⟨fab, by simp [Δ], hsame_e dab hdab fab rfl (by rw [ho, ht, h_ab.1, h_ab.2, Sym2.eq_swap])⟩
        · exact hnot ⟨fbc, by simp [Δ], hsame_e dbc hdbc fbc rfl (by rw [ho, ht, h_bc.1, h_bc.2])⟩
        · exact hnot ⟨fca, by simp [Δ], hsame_e dca hdca fca rfl (by rw [ho, ht, h_ca.1, h_ca.2])⟩
        · exact hnot ⟨fbc, by simp [Δ], hsame_e dbc hdbc fbc rfl (by rw [ho, ht, h_bc.1, h_bc.2, Sym2.eq_swap])⟩
  -- Pick the side `f_tri ∈ {fab, M.t2 fab}` NOT in the same side as `fw0`.
  have hex_tri : ∃ f_tri : Fin M.F, (f_tri = fab ∨ f_tri = M.t2 fab) ∧ ¬ M.SameFaceSide Δ f_tri fw0 := by
    rcases hcov fab (by simp [Δ]) fw0 with h1 | h2
    · exact ⟨M.t2 fab, Or.inr rfl, fun h => hsep fab (by simp [Δ]) (Relation.EqvGen.trans _ fw0 _ h1.symm h.symm)⟩
    · exact ⟨fab, Or.inl rfl, fun h => hsep fab (by simp [Δ]) (Relation.EqvGen.trans _ fw0 _ h h2)⟩
  obtain ⟨f_tri, hftri_eq, hftri_not⟩ := hex_tri
  -- Every flag in `SameFace f_tri` is `OnCycle Δ`!
  have htri_on : ∀ z : Fin M.F, M.SameFace f_tri z → M.OnCycle Δ z := by
    intro z hsf
    by_contra hnot
    have h1 : M.SameFaceSide Δ f_tri z := (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ hr => Or.inl hr
    exact hftri_not (Relation.EqvGen.trans _ z _ h1 (hnot_on_side z hnot))
  -- Therefore `faceStep` from an even flag on `f_tri` stays on `Δ`!
  have hstep_on : ∀ d1 d2 d3 : ℕ, (hd1 : d1 < 2 * P.m) → (hd2 : d2 < 2 * P.m) → (hd3 : d3 < 2 * P.m) →
      P.origin d1 ≠ P.origin d2 → P.origin d2 ≠ P.origin d3 → P.origin d3 ≠ P.origin d1 →
      P.target d1 = P.origin d2 → P.target d2 = P.origin d3 → P.target d3 = P.origin d1 →
      (∀ z : Fin M.F, M.SameFace ⟨2 * d1, by dsimp [M, PosRot.toMap]; wr_omega⟩ z →
        z.1 / 4 = d1 / 2 ∨ z.1 / 4 = d2 / 2 ∨ z.1 / 4 = d3 / 2) →
      P.nextDart (twin d1) = d2 ∧ P.nextDart (twin d2) = d3 ∧ P.nextDart (twin d3) = d1 := by
    intro d1 d2 d3 hd1 hd2 hd3 h12 h23 h31 ht1 ht2 ht3 hon
    have hstep1 : ∀ (x y z : ℕ) (hx : x < 2 * P.m) (hy : y < 2 * P.m) (hz : z < 2 * P.m),
        P.origin x ≠ P.origin y → P.origin y ≠ P.origin z → P.origin z ≠ P.origin x →
        P.target x = P.origin y → P.target y = P.origin z → P.target z = P.origin x →
        M.SameFace ⟨2 * d1, by dsimp [M, PosRot.toMap]; wr_omega⟩ ⟨2 * x, by dsimp [M, PosRot.toMap]; wr_omega⟩ →
        (∀ w : Fin M.F, M.SameFace ⟨2 * d1, by dsimp [M, PosRot.toMap]; wr_omega⟩ w →
          w.1 / 4 = x / 2 ∨ w.1 / 4 = y / 2 ∨ w.1 / 4 = z / 2) →
        P.nextDart (twin x) = y := by
      intro x y z hx hy hz hxy hyz hzx htx hty htz hsf_x hon_xyz
      wr_set nx := P.nextDart (twin x)
      have hnx_lt : nx < 2 * P.m := P.nextDart_lt hP (twin_lt hx)
      have hnx_orig : P.origin nx = P.origin y :=
        (P.nextDart_origin hP (twin_lt hx)).trans (by change P.target x = _; exact htx)
      have hfs_eq : M.faceStep ⟨2 * x, by dsimp [M, PosRot.toMap]; wr_omega⟩ =
          ⟨2 * nx, by dsimp [M, PosRot.toMap]; wr_omega⟩ := P.toMap_faceStep_even hP x hx
      have hsf_nx : M.SameFace ⟨2 * d1, by dsimp [M, PosRot.toMap]; wr_omega⟩
          ⟨2 * nx, by dsimp [M, PosRot.toMap]; wr_omega⟩ :=
        hsf_x.trans (hfs_eq ▸ M.sameFace_faceStep _)
      have hdiv := hon_xyz ⟨2 * nx, by dsimp [M, PosRot.toMap]; wr_omega⟩ hsf_nx
      dsimp only at hdiv
      have hne_twx : nx ≠ twin x := by
        intro hEq
        -- If `nextDart (twin x) = twin x`, then `twin x` has degree 1, so `P.origin y` has ONLY dart `twin x`,
        -- contradicting `y ∈ rot[P.origin y]` since `y ≠ twin x` (`P.target y = origin z ≠ origin x = target (twin x)`).
        have hrot_nd := P.rot_nodup hP (P.origin_lt hP hy)
        have hy_mem : y ∈ P.rot.getD (P.origin y) [] := P.mem_rot_of_lt hP hy
        have htw_mem : twin x ∈ P.rot.getD (P.origin y) [] := by
          rw [← htx]; exact P.mem_rot_of_lt hP (twin_lt hx)
        have hne_ytw : y ≠ twin x := fun h => by
          have := congrArg P.target h
          rw [hty] at this
          have htw_t : P.target (twin x) = P.origin x := by unfold PosRot.target; rw [twin_invol]
          exact hzx (this.trans htw_t)
        have hlen2 : 2 ≤ (P.rot.getD (P.origin y) []).length := by
          have hsub : ({y, twin x} : Finset ℕ) ⊆ (P.rot.getD (P.origin y) []).toFinset := by
            intro t ht; simp at ht; rcases ht with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hne_ytw, List.toFinset_card_of_nodup hrot_nd] at hc; exact hc
        have hfix : nextInList (P.rot.getD (P.origin y) []) (twin x) = twin x := by
          have : P.origin (twin x) = P.origin y := htx
          rw [← this]; exact hEq
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp htw_mem
        have hidxOf : (P.rot.getD (P.origin y) []).idxOf? (twin x) = some idx := by
          rw [List.idxOf?_eq_some_iff]
          refine ⟨hidx, hget, fun j hj hEq' => ?_⟩
          exact absurd ((List.Nodup.getElem_inj_iff hrot_nd).mp (hEq'.trans hget.symm)) (by wr_omega)
        unfold nextInList at hfix; rw [hidxOf] at hfix; dsimp only at hfix
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))] at hfix
        have hidx_eq := (List.Nodup.getElem_inj_iff hrot_nd).mp (hfix.trans hget.symm)
        by_cases hlast : idx + 1 < (P.rot.getD (P.origin y) []).length
        · rw [Nat.mod_eq_of_lt hlast] at hidx_eq; wr_omega
        · have : idx + 1 = (P.rot.getD (P.origin y) []).length := by wr_omega
          rw [this, Nat.mod_self] at hidx_eq; wr_omega
      have hcases : ∀ u v : ℕ, u / 2 = v / 2 → u = v ∨ u = twin v := fun u v h => by
        unfold twin; split_ifs <;> wr_omega
      rcases hdiv with hx' | hy' | hz'
      · rcases hcases nx x (by wr_omega) with hnx_eq | htw
        · rw [hnx_eq] at hnx_orig; exact absurd hnx_orig hxy
        · exact absurd htw hne_twx
      · rcases hcases nx y (by wr_omega) with hnx_eq | htw
        · exact hnx_eq
        · exfalso; rw [htw] at hnx_orig
          have : P.origin (twin y) = P.origin z := hty
          exact hyz (hnx_orig.symm.trans this)
      · rcases hcases nx z (by wr_omega) with hnx_eq | htw
        · rw [hnx_eq] at hnx_orig; exact absurd hnx_orig hyz.symm
        · exfalso; rw [htw] at hnx_orig
          have : P.origin (twin z) = P.origin x := htz
          exact hxy (hnx_orig.symm.trans this).symm
    have h1 : P.nextDart (twin d1) = d2 :=
      hstep1 d1 d2 d3 hd1 hd2 hd3 h12 h23 h31 ht1 ht2 ht3 (M.sameFace_refl _) hon
    have hsf2 : M.SameFace ⟨2 * d1, by dsimp [M, PosRot.toMap]; wr_omega⟩
        ⟨2 * d2, by dsimp [M, PosRot.toMap]; wr_omega⟩ := by
      have hfs : M.faceStep ⟨2 * d1, by dsimp [M, PosRot.toMap]; wr_omega⟩ =
          ⟨2 * d2, by dsimp [M, PosRot.toMap]; wr_omega⟩ :=
        (P.toMap_faceStep_even hP d1 hd1).trans (Fin.ext (by simp [h1]))
      exact hfs ▸ M.sameFace_faceStep _
    have h2 : P.nextDart (twin d2) = d3 :=
      hstep1 d2 d3 d1 hd2 hd3 hd1 h23 h31 h12 ht2 ht3 ht1 hsf2 (fun w hw => by
        rcases hon w hw with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
    have hsf3 : M.SameFace ⟨2 * d1, by dsimp [M, PosRot.toMap]; wr_omega⟩
        ⟨2 * d3, by dsimp [M, PosRot.toMap]; wr_omega⟩ := by
      have hfs : M.faceStep ⟨2 * d2, by dsimp [M, PosRot.toMap]; wr_omega⟩ =
          ⟨2 * d3, by dsimp [M, PosRot.toMap]; wr_omega⟩ :=
        (P.toMap_faceStep_even hP d2 hd2).trans (Fin.ext (by simp [h2]))
      exact hsf2.trans (hfs ▸ M.sameFace_faceStep _)
    have h3 : P.nextDart (twin d3) = d1 :=
      hstep1 d3 d1 d2 hd3 hd1 hd2 h31 h12 h23 ht3 ht1 ht2 hsf3 (fun w hw => by
        rcases hon w hw with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h)
    exact ⟨h1, h2, h3⟩
  -- Helper converting `OnCycle Δ w` into `w.1 / 4 = dab / 2 ∨ ...`
  have hon_div : ∀ w : Fin M.F, M.OnCycle Δ w →
      w.1 / 4 = dab / 2 ∨ w.1 / 4 = dbc / 2 ∨ w.1 / 4 = dca / 2 := by
    rintro w ⟨c', hc', hse⟩
    rw [P.sameEdge_toMap_iff] at hse
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl <;> (dsimp [fab, fbc, fca] at hse; wr_omega)
  rcases hftri_eq with rfl | rfl
  · left
    exact hstep_on dab dbc dca hdab hdbc hdca
      (by rw [h_ab.1, h_bc.1]; exact hab) (by rw [h_bc.1, h_ca.1]; exact hbc)
      (by rw [h_ca.1, h_ab.1]; exact hca)
      (by rw [h_ab.2, h_bc.1]) (by rw [h_bc.2, h_ca.1]) (by rw [h_ca.2, h_ab.1])
      (fun w hw => hon_div w (htri_on w hw))
  · right
    -- `f_tri = M.t2 fab = ⟨2 * dab + 1⟩`, which is in the same face as `M.t0 (M.t2 fab) = ⟨2 * twin dab⟩`!
    have hsf_tw : M.SameFace (M.t2 fab) ⟨2 * twin dab, by dsimp [M, PosRot.toMap]; have := twin_lt hdab; wr_omega⟩ := by
      have ht2 : M.t2 fab = ⟨2 * dab + 1, by dsimp [M, PosRot.toMap]; wr_omega⟩ := P.toMap_t2_even dab hdab
      have ht0 : M.t0 ⟨2 * dab + 1, by dsimp [M, PosRot.toMap]; wr_omega⟩ =
          ⟨2 * twin dab, by dsimp [M, PosRot.toMap]; have := twin_lt hdab; wr_omega⟩ := P.toMap_t0_odd dab hdab
      rw [ht2, ← ht0]; exact M.sameFace_t0 _
    have htw_ab : P.origin (twin dab) = b ∧ P.target (twin dab) = a :=
      ⟨h_ab.2, by unfold PosRot.target; rw [twin_invol]; exact h_ab.1⟩
    have htw_ca : P.origin (twin dca) = a ∧ P.target (twin dca) = c :=
      ⟨h_ca.2, by unfold PosRot.target; rw [twin_invol]; exact h_ca.1⟩
    have htw_bc : P.origin (twin dbc) = c ∧ P.target (twin dbc) = b :=
      ⟨h_bc.2, by unfold PosRot.target; rw [twin_invol]; exact h_bc.1⟩
    have hres := hstep_on (twin dab) (twin dca) (twin dbc) (twin_lt hdab) (twin_lt hdca) (twin_lt hdbc)
      (by rw [htw_ab.1, htw_ca.1]; exact hab.symm)
      (by rw [htw_ca.1, htw_bc.1]; exact hca.symm)
      (by rw [htw_bc.1, htw_ab.1]; exact hbc.symm)
      (by rw [htw_ab.2, htw_ca.1]) (by rw [htw_ca.2, htw_bc.1]) (by rw [htw_bc.2, htw_ab.1])
      (fun w hw => by
        have := hon_div w (htri_on w (hsf_tw.trans hw))
        rw [twin_div_two, twin_div_two, twin_div_two]; tauto)
    simpa only [twin_invol] using hres

public section

/-- Filtering a spherical `Planarity.RotationSystem` `R_rot` containing the disk-test graph `H`
to the original edges inside `0..nB-1` yields a valid sphere `PosRot` `P_0` on `0..nB-1` whose
outer face `f_out` (at `⟨2 * d_0, _⟩` or `⟨2 * d_0 + 1, _⟩` for the unique dart `d_0` from
`vNew S.sites[0]` to `vNew S.sites[1]`) has exact length `S.sites.length` and carries `S.sites`
in cyclic order. -/
theorem diskTestGraph_filter_hub {S : Society} (hS : S.IsValid)
    (hΩ4 : 4 ≤ S.sites.length) {B : Finset ℕ} (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    {nB : ℕ} {vOld vNew : ℕ → ℕ} {H : Graph} (hH : IsDiskTestGraph S B nB vOld vNew H)
    {R_rot : RotationSystem} (hC : R_rot.Contains H) (hSph : R_rot.IsSphereEmbedding)
    {kept : List ℕ} {eIdx : ℕ → Option ℕ}
    (hkept_nd : kept.Nodup)
    (hkept_iff : ∀ e, e ∈ kept ↔
      e < H.m ∧ (R_rot.ends.getD e (0, 0)).1 < nB ∧ (R_rot.ends.getD e (0, 0)).2 < nB)
    (heIdx_some : ∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e) :
    let P_0 := R_rot.toPosRot.filterEdges nB id id kept eIdx
    P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.toMap.eulerChar = 2 ∧
    P_0.n = nB ∧
    (∀ e < P_0.m,
      (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
      ((S.graph.torso B).Adj (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2) ∨
        ConsecutiveOnSites S.sites (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2))) ∧
    (∀ e₁ < P_0.m, ∀ e₂ < P_0.m,
      s((P_0.ends.getD e₁ (0, 0)).1, (P_0.ends.getD e₁ (0, 0)).2) =
      s((P_0.ends.getD e₂ (0, 0)).1, (P_0.ends.getD e₂ (0, 0)).2) → e₁ = e₂) ∧
    (∀ u < nB, ∀ v < nB,
      ((S.graph.torso B).Adj (vOld u) (vOld v) ∨ ConsecutiveOnSites S.sites (vOld u) (vOld v)) →
      ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v) ∧
    (∀ d_0 (hd_0 : d_0 < 2 * P_0.m),
      P_0.origin d_0 = vNew (S.sites[0]'(by wr_omega)) →
      P_0.target d_0 = vNew (S.sites[1]'(by wr_omega)) →
      ∃ isEven : Bool,
        let f_out : Fin P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = S.sites.length ∧
        ∀ i : Fin S.sites.length,
          vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = S.sites[i]) := by
  classical
  intro P_0
  obtain ⟨hPR_val, hPR_cl, hPR_χ⟩ := R_rot.toPosRot_sphere hSph
  have hΩ_sub : ∀ v ∈ S.sites, v ∈ B := fun v hv => hB.1 (List.mem_toFinset.mpr hv)
  -- Helper: undirected pair of edge `e < H.m` in `R_rot` equals `H.edge ⟨e, he⟩`.
  have hR_pair : ∀ e (he : e < H.m),
      s((R_rot.ends.getD e (0, 0)).1, (R_rot.ends.getD e (0, 0)).2) =
      s((H.edge ⟨e, he⟩).1, (H.edge ⟨e, he⟩).2) := by
    intro e he
    rcases hC.2.2.1 ⟨e, he⟩ with h | h <;> rw [h]
    rw [Sym2.eq_swap]
  have hR_adj : ∀ e (he : e < H.m),
      H.adj.Adj (R_rot.ends.getD e (0, 0)).1 (R_rot.ends.getD e (0, 0)).2 := by
    intro e he
    have hne := hH.1.2.1 _ (List.getElem_mem he)
    rcases hC.2.2.1 ⟨e, he⟩ with h | h
    · rw [h]; exact ⟨hne, H.edge ⟨e, he⟩, List.getElem_mem he, Or.inl ⟨rfl, rfl⟩⟩
    · rw [h]; exact ⟨hne.symm, H.edge ⟨e, he⟩, List.getElem_mem he, Or.inr ⟨rfl, rfl⟩⟩
  have hR_simple : ∀ e₁ < H.m, ∀ e₂ < H.m,
      s((R_rot.ends.getD e₁ (0, 0)).1, (R_rot.ends.getD e₁ (0, 0)).2) =
      s((R_rot.ends.getD e₂ (0, 0)).1, (R_rot.ends.getD e₂ (0, 0)).2) → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hEq
    rw [hR_pair e₁ h1, hR_pair e₂ h2] at hEq
    have hmap : (H.edges.map fun e => s(e.1, e.2))[e₁]'(by simp; exact h1) =
                (H.edges.map fun e => s(e.1, e.2))[e₂]'(by simp; exact h2) := by
      simp only [List.getElem_map]; exact hEq
    exact (List.Nodup.getElem_inj_iff hH.1.2.2).mp hmap
  -- Step 1: Build `P_1 := R_rot.toPosRot.filterEdges (nB + 1) id id (List.range H.m) eIdx1` (original edges of `H`).
  let kept1 : List ℕ := List.range H.m
  let eIdx1 : ℕ → Option ℕ := fun e => if e < H.m then some e else none
  let P_1 := R_rot.toPosRot.filterEdges (nB + 1) id id kept1 eIdx1
  have hP0_n : P_0.n = nB := rfl
  have hP1_n : P_1.n = nB + 1 := rfl
  have hP1_m : P_1.m = H.m := by simp [P_1, PosRot.filterEdges, kept1]
  have hHm_pos : 0 < H.m := by
    have h01 : ConsecutiveOnSites S.sites (S.sites[0]'(by wr_omega)) (S.sites[1]'(by wr_omega)) :=
      ⟨⟨0, by wr_omega⟩, Or.inl ⟨rfl, by congr 1; exact (Nat.mod_eq_of_lt (by wr_omega)).symm⟩⟩
    have h0_lt := (hH.2.2.2.2.1 _ (hΩ_sub _ (List.getElem_mem (by wr_omega : 0 < S.sites.length)))).1
    have h1_lt := (hH.2.2.2.2.1 _ (hΩ_sub _ (List.getElem_mem (by wr_omega : 1 < S.sites.length)))).1
    have hadj : H.adj.Adj (vNew (S.sites[0]'(by wr_omega))) (vNew (S.sites[1]'(by wr_omega))) :=
      (hH.2.2.2.2.2 _ _).mpr (Or.inl ⟨h0_lt, h1_lt, Or.inr (by
        rw [(hH.2.2.2.2.1 _ (hΩ_sub _ (List.getElem_mem (by wr_omega : 0 < S.sites.length)))).2,
          (hH.2.2.2.2.1 _ (hΩ_sub _ (List.getElem_mem (by wr_omega : 1 < S.sites.length)))).2]; exact h01)⟩)
    obtain ⟨_, e, he, _⟩ := hadj
    exact List.length_pos_of_mem he
  -- Connectivity of `H[0..nB-1]` (hence of both `P_0` and `P_1`!).
  have hsite_in_B : ∀ k (hk : k < S.sites.length), vNew (S.sites[k]'hk) < nB ∧ vOld (vNew (S.sites[k]'hk)) = S.sites[k]'hk :=
    fun k hk => hH.2.2.2.2.1 _ (hΩ_sub _ (List.getElem_mem hk))
  have hP0_ends_eq : ∀ j (hj : j < kept.length),
      P_0.ends.getD j (0, 0) = R_rot.ends.getD (kept[j]'hj) (0, 0) := fun j hj => by
    have hlt : j < P_0.ends.length := by simp [P_0, PosRot.filterEdges, hj]
    rw [List.getD_eq_getElem _ _ hlt]; simp [P_0, PosRot.filterEdges, RotationSystem.toPosRot]
  have hP0_m : P_0.m = kept.length := rfl
  have hP0_adj_iff : ∀ u v : Fin P_0.n, P_0.adj.Adj u v ↔
      (S.graph.torso B).Adj (vOld u.1) (vOld v.1) ∨ ConsecutiveOnSites S.sites (vOld u.1) (vOld v.1) := by
    intro u v
    constructor
    · intro hxy
      obtain ⟨hne, j, hj, hdir⟩ := (show u ≠ v ∧ ∃ j < P_0.m,
        ((P_0.ends.getD j (0, 0)).1 = u.1 ∧ (P_0.ends.getD j (0, 0)).2 = v.1) ∨
        ((P_0.ends.getD j (0, 0)).1 = v.1 ∧ (P_0.ends.getD j (0, 0)).2 = u.1) from hxy)
      rw [hP0_ends_eq j hj] at hdir
      have hmem := (hkept_iff (kept[j]'hj)).mp (List.getElem_mem hj)
      have hadj := hR_adj (kept[j]'hj) hmem.1
      have hadj_uv : H.adj.Adj u.1 v.1 := by
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2] at hadj
        · rw [h1, h2] at hadj; exact hadj.symm
      rcases (hH.2.2.2.2.2 u.1 v.1).mp hadj_uv with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · have := u.2; wr_omega
      · have := v.2; wr_omega
    · intro h
      have hadj : H.adj.Adj u.1 v.1 := (hH.2.2.2.2.2 u.1 v.1).mpr (Or.inl ⟨u.2, v.2, h⟩)
      obtain ⟨hne, e, he, hjoin⟩ := hadj
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
      have hpair := hR_pair idx hidx
      rw [show H.edge ⟨idx, hidx⟩ = e from hget] at hpair
      have hdir : ((R_rot.ends.getD idx (0, 0)).1 = u.1 ∧ (R_rot.ends.getD idx (0, 0)).2 = v.1) ∨
          ((R_rot.ends.getD idx (0, 0)).1 = v.1 ∧ (R_rot.ends.getD idx (0, 0)).2 = u.1) := by
        have hpe : s(e.1, e.2) = s(u.1, v.1) := by
          rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
        exact Sym2.eq_iff.mp (hpair.trans hpe)
      have hidx_kept : idx ∈ kept := (hkept_iff idx).mpr ⟨hidx, by have := u.2; have := v.2; rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> wr_omega⟩
      obtain ⟨j, hj, hkj⟩ := List.mem_iff_getElem.mp hidx_kept
      refine ⟨fun hEq => hne (congrArg Fin.val hEq), j, hj, ?_⟩
      rw [hP0_ends_eq j hj, hkj]; exact hdir
  have hP0_conn : P_0.adj.Connected := by
    have h0_lt : vNew (S.sites[0]'(by wr_omega)) < nB := (hsite_in_B 0 (by wr_omega)).1
    let r0 : Fin P_0.n := ⟨vNew (S.sites[0]'(by wr_omega)), h0_lt⟩
    have hreach_site : ∀ k (hk : k < S.sites.length),
        P_0.adj.Reachable ⟨vNew (S.sites[k]'hk), (hsite_in_B k hk).1⟩ r0 := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hadj : P_0.adj.Adj ⟨vNew (S.sites[k + 1]'hk), (hsite_in_B (k + 1) hk).1⟩
            ⟨vNew (S.sites[k]'(by wr_omega)), (hsite_in_B k (by wr_omega)).1⟩ := by
          rw [hP0_adj_iff]; right
          rw [(hsite_in_B (k + 1) hk).2, (hsite_in_B k (by wr_omega)).2]
          refine ⟨⟨k, by wr_omega⟩, Or.inr ⟨?_, rfl⟩⟩
          congr 1; exact (Nat.mod_eq_of_lt hk).symm
        exact hadj.reachable.trans (ih (by wr_omega))
    have hreach_all : ∀ u : Fin P_0.n, P_0.adj.Reachable u r0 := by
      intro u
      obtain ⟨ω, w, hω, _, hsup⟩ := torso_walk_to_omega_avoiding hS hB (T := ∅) (by simp)
        (hH.2.2.1 u.1 u.2) (by simp)
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hω
      have hlift : ∀ {a b : ℕ} (p : (S.graph.torso B).Walk a b),
          (∀ x ∈ p.support, x ∈ B) →
          ∀ (ha : a ∈ B) (hb : b ∈ B),
            P_0.adj.Reachable ⟨vNew a, (hH.2.2.2.2.1 a ha).1⟩ ⟨vNew b, (hH.2.2.2.2.1 b hb).1⟩ := by
        intro a b p
        induction p with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy rest ih =>
          intro hsup' hx hz
          have hy : y ∈ B := hsup' y (by simp)
          have hadj : P_0.adj.Adj ⟨vNew x, (hH.2.2.2.2.1 x hx).1⟩ ⟨vNew y, (hH.2.2.2.2.1 y hy).1⟩ := by
            rw [hP0_adj_iff]; left
            rw [(hH.2.2.2.2.1 x hx).2, (hH.2.2.2.2.1 y hy).2]; exact hxy
          exact hadj.reachable.trans (ih (fun t ht => hsup' t (by simp [ht])) hy hz)
      have h1 := hlift w (fun x hx => (hsup x hx).1) (hH.2.2.1 u.1 u.2) (hΩ_sub _ (List.getElem_mem hk))
      have hu_eq : (⟨vNew (vOld u.1), (hH.2.2.2.2.1 (vOld u.1) (hH.2.2.1 u.1 u.2)).1⟩ : Fin P_0.n) = u :=
        Fin.ext (hH.2.2.2.1 u.1 u.2)
      rw [hu_eq] at h1
      exact h1.trans (hreach_site k hk)
    exact { preconnected := fun u v => (hreach_all u).trans (hreach_all v).symm, nonempty := ⟨r0⟩ }
  have hP0_deg : ∀ u < nB, ∃ e ∈ kept,
      (R_rot.toPosRot.ends.getD e (0, 0)).1 = u ∨ (R_rot.toPosRot.ends.getD e (0, 0)).2 = u := by
    intro u hu
    -- Every `u < nB` has a neighbour in `P_0.adj` (since `nB ≥ |Ω| ≥ 4` and `P_0.adj` is connected).
    have hnB_ge2 : 2 ≤ nB := by
      have h0 := (hsite_in_B 0 (by wr_omega)).1
      have h1 := (hsite_in_B 1 (by wr_omega)).1
      have hne : vNew (S.sites[0]'(by wr_omega)) ≠ vNew (S.sites[1]'(by wr_omega)) := fun h => by
        have hEq := ((hsite_in_B 0 (by wr_omega)).2.symm.trans (congrArg vOld h)).trans (hsite_in_B 1 (by wr_omega)).2
        exact absurd ((List.Nodup.getElem_inj_iff hS.2.1).mp hEq) (by wr_omega)
      wr_omega
    let v0 : Fin P_0.n := if u = 0 then ⟨1, by wr_omega⟩ else ⟨0, by wr_omega⟩
    have hne_uv : (⟨u, hu⟩ : Fin P_0.n) ≠ v0 := by
      dsimp [v0]; split_ifs with h <;> intro hEq <;> have hval := congrArg Fin.val hEq <;> dsimp only at hval <;> wr_omega
    obtain ⟨w⟩ := hP0_conn.preconnected ⟨u, hu⟩ v0
    have hfirst : ∀ {a b : Fin P_0.n} (p : P_0.adj.Walk a b), a ≠ b → ∃ y, P_0.adj.Adj a y := fun p h => by
      cases p with
      | nil => exact (h rfl).elim
      | cons huy _ => exact ⟨_, huy⟩
    obtain ⟨y, huy⟩ := hfirst w hne_uv
    obtain ⟨_, j, hj, hdir⟩ := huy
    rw [hP0_ends_eq j hj] at hdir
    exact ⟨kept[j]'hj, List.getElem_mem hj, by rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]⟩
  have hkept_ne : 0 < kept.length := by
    obtain ⟨e, he, _⟩ := hP0_deg (vNew (S.sites[0]'(by wr_omega))) (hsite_in_B 0 (by wr_omega)).1
    exact List.length_pos_of_mem he
  have hHn : H.n = nB + 1 := hH.2.1
  obtain ⟨hP0_val, hP0_cl, hP0_χ, _⟩ := R_rot.toPosRot.filterEdges_sphere hPR_val hPR_cl hPR_χ
    hkept_ne (fun e he => lt_of_lt_of_le ((hkept_iff e).mp he).1 hC.2.1) heIdx_some
    (fun u hu => lt_of_lt_of_le (by wr_omega : u < H.n) hC.1) (fun _ _ => rfl)
    (fun e he => let h := (hkept_iff e).mp he; ⟨_, h.2.1, _, h.2.2, rfl, rfl⟩)
    hP0_deg hP0_conn
  -- Step 2: Also apply `filterEdges_sphere` to `P_1` (keeping all `H.m` original edges on `0..nB`).
  have hP1_ends_eq : ∀ e (he : e < H.m), P_1.ends.getD e (0, 0) = R_rot.ends.getD e (0, 0) := fun e he => by
    have hlt : e < P_1.ends.length := by simp [P_1, PosRot.filterEdges, kept1, he]
    rw [List.getD_eq_getElem _ _ hlt]; simp [P_1, PosRot.filterEdges, kept1, RotationSystem.toPosRot]
  have hP1_adj_iff : ∀ u v : Fin P_1.n, P_1.adj.Adj u v ↔ H.adj.Adj u.1 v.1 := by
    intro u v
    constructor
    · rintro ⟨hne, e, he, hdir⟩
      have he' : e < H.m := by simpa [P_1, PosRot.filterEdges, kept1] using he
      rw [hP1_ends_eq e he'] at hdir
      have hadj := hR_adj e he'
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hadj
      · rw [h1, h2] at hadj; exact hadj.symm
    · intro hadj
      obtain ⟨hne, e, he, hjoin⟩ := hadj
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
      have hpair := hR_pair idx hidx
      rw [show H.edge ⟨idx, hidx⟩ = e from hget] at hpair
      have hpe : s(e.1, e.2) = s(u.1, v.1) := by
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
      refine ⟨fun hEq => hne (congrArg Fin.val hEq), idx, by rw [hP1_m]; exact hidx, ?_⟩
      rw [hP1_ends_eq idx hidx]; exact Sym2.eq_iff.mp (hpair.trans hpe)
  have hP1_conn : P_1.adj.Connected := by
    let hub1 : Fin P_1.n := ⟨nB, by wr_omega⟩
    let r0_1 : Fin P_1.n := ⟨vNew (S.sites[0]'(by wr_omega)), by have := (hsite_in_B 0 (by wr_omega)).1; wr_omega⟩
    have hhub_r0 : P_1.adj.Adj hub1 r0_1 := by
      rw [hP1_adj_iff, hH.2.2.2.2.2]
      right; left; refine ⟨rfl, (hsite_in_B 0 (by wr_omega)).1, ?_⟩
      rw [(hsite_in_B 0 (by wr_omega)).2]; exact List.getElem_mem _
    have hreach_all : ∀ u : Fin P_1.n, P_1.adj.Reachable u hub1 := by
      intro u
      by_cases hu : u.1 < nB
      · obtain ⟨w⟩ := hP0_conn.preconnected ⟨u.1, hu⟩ ⟨vNew (S.sites[0]'(by wr_omega)), (hsite_in_B 0 (by wr_omega)).1⟩
        let emb1 : Fin P_0.n → Fin P_1.n := fun x => ⟨x.1, by have := x.2; wr_omega⟩
        have hemb_adj : ∀ x y : Fin P_0.n, P_0.adj.Adj x y → P_1.adj.Adj (emb1 x) (emb1 y) := by
          intro x y hxy
          rw [hP0_adj_iff] at hxy
          rw [hP1_adj_iff, hH.2.2.2.2.2]; exact Or.inl ⟨x.2, y.2, hxy⟩
        have hr : P_1.adj.Reachable (emb1 ⟨u.1, hu⟩) r0_1 :=
          ⟨w.map ⟨emb1, fun h => hemb_adj _ _ h⟩⟩
        have hu_eq : emb1 ⟨u.1, hu⟩ = u := Fin.ext rfl
        rw [hu_eq] at hr
        exact hr.trans hhub_r0.symm.reachable
      · have : u = hub1 := Fin.ext (by have := u.2; dsimp [hub1]; wr_omega)
        rw [this]
    exact { preconnected := fun u v => (hreach_all u).trans (hreach_all v).symm, nonempty := ⟨hub1⟩ }
  have hP1_deg : ∀ u < nB + 1, ∃ e ∈ kept1,
      (R_rot.toPosRot.ends.getD e (0, 0)).1 = u ∨ (R_rot.toPosRot.ends.getD e (0, 0)).2 = u := by
    intro u hu
    by_cases huB : u < nB
    · obtain ⟨e, he, hinc⟩ := hP0_deg u huB
      exact ⟨e, List.mem_range.mpr ((hkept_iff e).mp he).1, hinc⟩
    · have hu_eq : u = nB := by wr_omega
      rw [hu_eq]
      have hadj : H.adj.Adj nB (vNew (S.sites[0]'(by wr_omega))) :=
        (hH.2.2.2.2.2 _ _).mpr (Or.inr (Or.inl ⟨rfl, (hsite_in_B 0 (by wr_omega)).1,
          by rw [(hsite_in_B 0 (by wr_omega)).2]; exact List.getElem_mem _⟩))
      obtain ⟨_, e, he, hjoin⟩ := hadj
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
      have hpair := hR_pair idx hidx
      rw [show H.edge ⟨idx, hidx⟩ = e from hget] at hpair
      have hpe : s(e.1, e.2) = s(nB, vNew (S.sites[0]'(by wr_omega))) := by
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
      rcases Sym2.eq_iff.mp (hpair.trans hpe) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨idx, List.mem_range.mpr hidx, Or.inl h1⟩
      · exact ⟨idx, List.mem_range.mpr hidx, Or.inr h2⟩
  obtain ⟨hP1_val, hP1_cl, hP1_χ, _⟩ := R_rot.toPosRot.filterEdges_sphere hPR_val hPR_cl hPR_χ
    (by simp [hHm_pos]) (fun e he => lt_of_lt_of_le (List.mem_range.mp he) hC.2.1)
    (fun e j => by
      simp only [eIdx1]
      constructor
      · intro h; split_ifs at h with he
        · injection h with hEq; subst hEq; exact ⟨by simp [he], by simp⟩
      · rintro ⟨hj, hget⟩; simp only [List.length_range] at hj
        simp only [List.getElem_range] at hget; subst hget; simp [hj])
    (fun u hu => lt_of_lt_of_le (by wr_omega : u < H.n) hC.1) (fun _ _ => rfl)
    (fun e he => by
      have he' := List.mem_range.mp he
      have h1 : (H.edge ⟨e, he'⟩).1 < H.n := (hH.1.1 _ (List.getElem_mem he')).1
      have h2 : (H.edge ⟨e, he'⟩).2 < H.n := (hH.1.1 _ (List.getElem_mem he')).2
      dsimp only [RotationSystem.toPosRot]
      rcases hC.2.2.1 ⟨e, he'⟩ with h | h <;> (rw [h]; exact ⟨_, by wr_omega, _, by wr_omega, rfl, rfl⟩))
    hP1_deg hP1_conn
  -- Step 3: Prove basic edge/dart properties of `P_0`.
  have hP0_edge_ok : ∀ e < P_0.m,
      (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
      ((S.graph.torso B).Adj (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2) ∨
        ConsecutiveOnSites S.sites (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2)) := by
    intro e he
    rw [hP0_ends_eq e he]
    have hmem := (hkept_iff (kept[e]'he)).mp (List.getElem_mem he)
    have hadj := hR_adj (kept[e]'he) hmem.1
    refine ⟨hadj.ne, ?_⟩
    rcases (hH.2.2.2.2.2 _ _).mp hadj with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · wr_omega
    · wr_omega
  have hP0_simple : ∀ e₁ < P_0.m, ∀ e₂ < P_0.m,
      s((P_0.ends.getD e₁ (0, 0)).1, (P_0.ends.getD e₁ (0, 0)).2) =
      s((P_0.ends.getD e₂ (0, 0)).1, (P_0.ends.getD e₂ (0, 0)).2) → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hEq
    rw [hP0_ends_eq e₁ h1, hP0_ends_eq e₂ h2] at hEq
    have hk := hR_simple _ ((hkept_iff _).mp (List.getElem_mem h1)).1
      _ ((hkept_iff _).mp (List.getElem_mem h2)).1 hEq
    exact (List.Nodup.getElem_inj_iff hkept_nd).mp hk
  have hP0_complete : ∀ u < nB, ∀ v < nB,
      ((S.graph.torso B).Adj (vOld u) (vOld v) ∨ ConsecutiveOnSites S.sites (vOld u) (vOld v)) →
      ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v := by
    intro u hu v hv h
    have hadj : P_0.adj.Adj ⟨u, hu⟩ ⟨v, hv⟩ := (hP0_adj_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr h
    obtain ⟨_, e, he, hdir⟩ := hadj
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2
    · refine ⟨2 * e, by wr_omega, ?_, ?_⟩
      · unfold PosRot.origin; simp only [show (2 * e) % 2 = 0 by wr_omega, ↓reduceIte, show (2 * e) / 2 = e by wr_omega, h1]
      · unfold PosRot.target PosRot.origin twin
        simp only [show (2 * e) % 2 = 0 by wr_omega, ↓reduceIte, show (2 * e + 1) % 2 = 1 by wr_omega,
          show (1 : ℕ) ≠ 0 by decide, show (2 * e + 1) / 2 = e by wr_omega, h2]
    · refine ⟨2 * e + 1, by wr_omega, ?_, ?_⟩
      · unfold PosRot.origin; simp only [show (2 * e + 1) % 2 = 1 by wr_omega, show (1 : ℕ) ≠ 0 by decide,
          ↓reduceIte, show (2 * e + 1) / 2 = e by wr_omega, h2]
      · unfold PosRot.target PosRot.origin twin
        simp only [show (2 * e + 1) % 2 = 1 by wr_omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
          show (2 * e + 1 - 1) % 2 = 0 by wr_omega, show (2 * e + 1 - 1) / 2 = e by wr_omega, h1]
  refine ⟨hP0_val, hP0_cl, hP0_χ, rfl, hP0_edge_ok, hP0_simple, hP0_complete, ?_⟩
  -- Step 4: Outer face proof via empty wheel triangles `(nB, Ω[k], Ω[(k+1)%|Ω|])` in `P_1`!
  intro d_0 hd_0 hd0_o hd0_t
  -- For each `k < |Ω|`, get the unique dart `rim1 k` (`Ω[k] → Ω[k+1]`) and `spk1 k` (`Ω[k] → nB`) in `P_1`,
  -- and the corresponding dart `rim0 k` in `P_0`.
  have hP1_simple : ∀ e₁ < P_1.m, ∀ e₂ < P_1.m,
      s((P_1.ends.getD e₁ (0, 0)).1, (P_1.ends.getD e₁ (0, 0)).2) =
      s((P_1.ends.getD e₂ (0, 0)).1, (P_1.ends.getD e₂ (0, 0)).2) → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hEq
    have h1' : e₁ < H.m := by simpa [P_1, PosRot.filterEdges, kept1] using h1
    have h2' : e₂ < H.m := by simpa [P_1, PosRot.filterEdges, kept1] using h2
    rw [hP1_ends_eq e₁ h1', hP1_ends_eq e₂ h2'] at hEq
    exact hR_simple e₁ h1' e₂ h2' hEq
  have hP1_loopless : ∀ e < P_1.m, (P_1.ends.getD e (0, 0)).1 ≠ (P_1.ends.getD e (0, 0)).2 := by
    intro e he
    have he' : e < H.m := by simpa [P_1, PosRot.filterEdges, kept1] using he
    rw [hP1_ends_eq e he']; exact (hR_adj e he').ne
  have hex_dart1 : ∀ u v : Fin P_1.n, H.adj.Adj u.1 v.1 →
      ∃ d < 2 * P_1.m, P_1.origin d = u.1 ∧ P_1.target d = v.1 := by
    intro u v hadj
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
  let omIdx : Fin S.sites.length → ℕ := fun k => vNew S.sites[k]
  have homIdx_lt : ∀ k : Fin S.sites.length, omIdx k < nB := fun k => (hsite_in_B k.1 k.2).1
  have homIdx_old : ∀ k : Fin S.sites.length, vOld (omIdx k) = S.sites[k] := fun k => (hsite_in_B k.1 k.2).2
  have homIdx_inj : ∀ k₁ k₂ : Fin S.sites.length, omIdx k₁ = omIdx k₂ → k₁ = k₂ := fun k₁ k₂ h => by
    have := (homIdx_old k₁).symm.trans ((congrArg vOld h).trans (homIdx_old k₂))
    exact Fin.ext ((List.Nodup.getElem_inj_iff hS.2.1).mp this)
  let nxt : Fin S.sites.length → Fin S.sites.length := fun k =>
    ⟨(k.1 + 1) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
  have hex_rim1 : ∀ k : Fin S.sites.length,
      ∃ d < 2 * P_1.m, P_1.origin d = omIdx k ∧ P_1.target d = omIdx (nxt k) := fun k =>
    hex_dart1 ⟨omIdx k, by have := homIdx_lt k; wr_omega⟩ ⟨omIdx (nxt k), by have := homIdx_lt (nxt k); wr_omega⟩
      ((hH.2.2.2.2.2 _ _).mpr (Or.inl ⟨homIdx_lt k, homIdx_lt (nxt k),
        Or.inr ⟨k, Or.inl ⟨homIdx_old k, homIdx_old (nxt k)⟩⟩⟩))
  have hex_spk1 : ∀ k : Fin S.sites.length,
      ∃ d < 2 * P_1.m, P_1.origin d = omIdx k ∧ P_1.target d = nB := fun k =>
    hex_dart1 ⟨omIdx k, by have := homIdx_lt k; wr_omega⟩ ⟨nB, by wr_omega⟩
      ((hH.2.2.2.2.2 _ _).mpr (Or.inr (Or.inr ⟨rfl, homIdx_lt k, by rw [homIdx_old k]; exact List.getElem_mem k.2⟩)))
  choose rim1 hrim1_lt hrim1_o hrim1_t using hex_rim1
  choose spk1 hspk1_lt hspk1_o hspk1_t using hex_spk1
  -- For EVERY `k : Fin |Ω|`, the wheel triangle `(nB, omIdx k, omIdx (nxt k))` is an empty face of `P_1`!
  have htri_P1 : ∀ k : Fin S.sites.length,
      (P_1.nextDart (twin (rim1 k)) = spk1 (nxt k) ∧
        P_1.nextDart (twin (spk1 (nxt k))) = twin (spk1 k) ∧
        P_1.nextDart (spk1 k) = rim1 k) ∨
      (P_1.nextDart (rim1 k) = spk1 k ∧
        P_1.nextDart (twin (spk1 k)) = twin (spk1 (nxt k)) ∧
        P_1.nextDart (spk1 (nxt k)) = twin (rim1 k)) := by
    intro k
    let k2 : Fin S.sites.length := nxt (nxt k)
    have hne_k_nk : k ≠ nxt k := fun h => by
      have h1 := congrArg Fin.val h; dsimp [nxt] at h1; have := k.2
      by_cases hlast : k.1 + 1 < S.sites.length
      · rw [Nat.mod_eq_of_lt hlast] at h1; wr_omega
      · have : k.1 + 1 = S.sites.length := by wr_omega
        rw [this, Nat.mod_self] at h1; wr_omega
    have hne_k2_k : k2 ≠ k := fun h => by
      have h1 := congrArg Fin.val h; dsimp [k2, nxt] at h1; have := k.2
      have hmod : ((k.1 + 1) % S.sites.length + 1) % S.sites.length = (k.1 + 2) % S.sites.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod] at h1
      by_cases hlt2 : k.1 + 2 < S.sites.length
      · rw [Nat.mod_eq_of_lt hlt2] at h1; wr_omega
      · have hsub : k.1 + 2 = (k.1 + 2 - S.sites.length) + S.sites.length := by wr_omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h1; wr_omega
    have hne_k2_nk : k2 ≠ nxt k := fun h => by
      have h1 := congrArg Fin.val h; dsimp [k2, nxt] at h1; have := k.2
      have hlt : (k.1 + 1) % S.sites.length < S.sites.length := Nat.mod_lt _ (by wr_omega)
      by_cases hlast : (k.1 + 1) % S.sites.length + 1 < S.sites.length
      · rw [Nat.mod_eq_of_lt hlast] at h1; wr_omega
      · have : (k.1 + 1) % S.sites.length + 1 = S.sites.length := by wr_omega
        rw [this, Nat.mod_self] at h1; wr_omega
    have hreach_tri : ∀ u (hu : u < P_1.n), u ≠ omIdx k → u ≠ omIdx (nxt k) → u ≠ nB →
        ∃ p : P_1.adj.Walk ⟨u, hu⟩ ⟨omIdx k2, by have := homIdx_lt k2; wr_omega⟩,
          ∀ x ∈ p.support, x.1 ≠ omIdx k ∧ x.1 ≠ omIdx (nxt k) ∧ x.1 ≠ nB := by
      intro u hu hu1 hu2 hunB
      have huB : u < nB := by wr_omega
      let T_del : Finset ℕ := {S.sites[k], S.sites[nxt k]}
      have hT_card : T_del.card ≤ 3 := le_trans Finset.card_le_two (by decide)
      have hv_nT : vOld u ∉ T_del := by
        simp only [T_del, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hu1 (vOld_inj hH huB (homIdx_lt k) (h.trans (homIdx_old k).symm)),
               fun h => hu2 (vOld_inj hH huB (homIdx_lt (nxt k)) (h.trans (homIdx_old (nxt k)).symm))⟩
      obtain ⟨ω, w, hω, hωT, hsup⟩ := torso_walk_to_omega_avoiding hS hB hT_card (hH.2.2.1 u huB) hv_nT
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hω
      -- Lift `w` in `torso B` avoiding `T_del` to a walk in `P_1.adj` from `u` to `omIdx ⟨m, hm⟩`.
      have hlift : ∀ {a b : ℕ} (q : (S.graph.torso B).Walk a b)
          (hq : ∀ x ∈ q.support, x ∈ B ∧ x ∉ T_del),
          ∃ p1 : P_1.adj.Walk
              ⟨vNew a, by have := (hH.2.2.2.2.1 a (hq a (SimpleGraph.Walk.start_mem_support _)).1).1; wr_omega⟩
              ⟨vNew b, by have := (hH.2.2.2.2.1 b (hq b (SimpleGraph.Walk.end_mem_support _)).1).1; wr_omega⟩,
            ∀ x ∈ p1.support, x.1 ≠ omIdx k ∧ x.1 ≠ omIdx (nxt k) ∧ x.1 ≠ nB := by
        intro a b q
        induction q with
        | @nil a =>
          intro hq
          have ha := hq a (by simp)
          refine ⟨SimpleGraph.Walk.nil, fun x hx => ?_⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; subst hx
          have hlt := (hH.2.2.2.2.1 a ha.1).1
          have hvo := (hH.2.2.2.2.1 a ha.1).2
          refine ⟨fun h => ha.2 (by simp [T_del, ← homIdx_old k, ← h, hvo]),
                  fun h => ha.2 (by simp [T_del, ← homIdx_old (nxt k), ← h, hvo]), by dsimp only; wr_omega⟩
        | @cons a b c hab rest ih =>
          intro hq
          have ha := hq a (by simp)
          have hb := hq b (by simp)
          obtain ⟨p_rest, hp_rest⟩ := ih (fun x hx => hq x (by simp [hx]))
          have hadj1 : P_1.adj.Adj ⟨vNew a, by have := (hH.2.2.2.2.1 a ha.1).1; wr_omega⟩
              ⟨vNew b, by have := (hH.2.2.2.2.1 b hb.1).1; wr_omega⟩ := by
            rw [hP1_adj_iff, hH.2.2.2.2.2]
            left; refine ⟨(hH.2.2.2.2.1 a ha.1).1, (hH.2.2.2.2.1 b hb.1).1, Or.inl ?_⟩
            rw [(hH.2.2.2.2.1 a ha.1).2, (hH.2.2.2.2.1 b hb.1).2]; exact hab
          refine ⟨SimpleGraph.Walk.cons hadj1 p_rest, fun x hx => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · have hlt := (hH.2.2.2.2.1 a ha.1).1; have hvo := (hH.2.2.2.2.1 a ha.1).2
            exact ⟨fun h => ha.2 (by simp [T_del, ← homIdx_old k, ← h, hvo]),
                   fun h => ha.2 (by simp [T_del, ← homIdx_old (nxt k), ← h, hvo]), by dsimp only; wr_omega⟩
          · exact hp_rest x hx'
      obtain ⟨p1, hp1⟩ := hlift w hsup
      -- Connect `omIdx ⟨m, hm⟩` to `omIdx k2` along the surviving arc of `Ω \ {k, nxt k}`!
      let dist : ℕ := (m + S.sites.length - k2.1) % S.sites.length
      have hk2_dist : (k2.1 + dist) % S.sites.length = m := by
        have hstep : (k2.1 + (m + S.sites.length - k2.1) % S.sites.length) % S.sites.length =
            (k2.1 + (m + S.sites.length - k2.1)) % S.sites.length :=
          Nat.add_mod_mod k2.1 (m + S.sites.length - k2.1) S.sites.length
        have hsum : k2.1 + (m + S.sites.length - k2.1) = m + S.sites.length := by have := k2.2; wr_omega
        dsimp only [dist]
        rw [hstep, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      have hdist_lt : dist < S.sites.length - 2 := by
        have hm_ne_k : m ≠ k.1 := fun h => hωT (by simp [T_del, h])
        have hm_ne_nk : m ≠ (nxt k).1 := fun h => hωT (by simp [T_del, h])
        have hk2_eq : k2.1 = (k.1 + 2) % S.sites.length := by
          dsimp [k2, nxt]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hlt_dist : dist < S.sites.length := Nat.mod_lt _ (by wr_omega)
        have hnot1 : dist ≠ S.sites.length - 1 := fun h => by
          have h1 := hk2_dist
          rw [h, hk2_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
          have : (k.1 + 2 + (S.sites.length - 1)) % S.sites.length = (nxt k).1 := by
            dsimp [nxt]; rw [show k.1 + 2 + (S.sites.length - 1) = (k.1 + 1) + S.sites.length by wr_omega,
              Nat.add_mod_right]
          exact hm_ne_nk (h1.symm.trans this)
        have hnot2 : dist ≠ S.sites.length - 2 := fun h => by
          have h1 := hk2_dist
          rw [h, hk2_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
          have : (k.1 + 2 + (S.sites.length - 2)) % S.sites.length = k.1 := by
            rw [show k.1 + 2 + (S.sites.length - 2) = k.1 + S.sites.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
          exact hm_ne_k (h1.symm.trans this)
        wr_omega
      have harc : ∀ t ≤ dist,
          let idx_t : Fin S.sites.length := ⟨(k2.1 + t) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
          ∃ p2 : P_1.adj.Walk ⟨omIdx idx_t, by have := homIdx_lt idx_t; wr_omega⟩
              ⟨omIdx k2, by have := homIdx_lt k2; wr_omega⟩,
            ∀ x ∈ p2.support, x.1 ≠ omIdx k ∧ x.1 ≠ omIdx (nxt k) ∧ x.1 ≠ nB := by
        intro t
        induction t with
        | zero =>
          intro _
          let idx0 : Fin S.sites.length := ⟨(k2.1 + 0) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
          have hEq : idx0 = k2 := Fin.ext (by dsimp [idx0]; simp [Nat.mod_eq_of_lt k2.2])
          have hfin : (⟨omIdx idx0, by have := homIdx_lt idx0; wr_omega⟩ : Fin P_1.n) =
              ⟨omIdx k2, by have := homIdx_lt k2; wr_omega⟩ := Fin.ext (by dsimp only; rw [hEq])
          refine ⟨SimpleGraph.Walk.nil.copy hfin.symm rfl, fun x hx => ?_⟩
          rw [SimpleGraph.Walk.support_copy] at hx
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; subst hx
          exact ⟨fun h => hne_k2_k (homIdx_inj _ _ h), fun h => hne_k2_nk (homIdx_inj _ _ h),
            by have := homIdx_lt k2; dsimp only; wr_omega⟩
        | succ t iht =>
          intro ht
          obtain ⟨p_prev, hp_prev⟩ := iht (by wr_omega)
          let idx_t : Fin S.sites.length := ⟨(k2.1 + t) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
          let idx_s : Fin S.sites.length := ⟨(k2.1 + (t + 1)) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
          have hs_eq : idx_s = nxt idx_t := Fin.ext (by
            dsimp [idx_s, idx_t, nxt]
            rw [Nat.add_mod ((k2.1 + t) % S.sites.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
          have hadj_ts : P_1.adj.Adj ⟨omIdx idx_s, by have := homIdx_lt idx_s; wr_omega⟩
              ⟨omIdx idx_t, by have := homIdx_lt idx_t; wr_omega⟩ := by
            rw [hP1_adj_iff, hH.2.2.2.2.2]; left
            refine ⟨homIdx_lt idx_s, homIdx_lt idx_t, Or.inr ⟨idx_t, Or.inr ⟨?_, homIdx_old idx_t⟩⟩⟩
            exact (congrArg (fun x => vOld (omIdx x)) hs_eq).trans (homIdx_old (nxt idx_t))
          have hne_s_k : idx_s ≠ k := fun h => by
            have h1 := congrArg Fin.val h; dsimp [idx_s, k2, nxt] at h1
            have hmod : ((k.1 + 1) % S.sites.length + 1) % S.sites.length = (k.1 + 2) % S.sites.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
            have hlt_t : t + 1 < S.sites.length - 2 := by wr_omega
            by_cases hlt : k.1 + (2 + (t + 1)) < S.sites.length
            · rw [show k.1 + 2 + (t + 1) = k.1 + (2 + (t + 1)) by wr_omega, Nat.mod_eq_of_lt hlt] at h1; wr_omega
            · have hsub : k.1 + 2 + (t + 1) = (k.1 + 2 + (t + 1) - S.sites.length) + S.sites.length := by wr_omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h1; wr_omega
          have hne_s_nk : idx_s ≠ nxt k := fun h => by
            have h1 := congrArg Fin.val h; dsimp [idx_s, k2, nxt] at h1
            have hmod : ((k.1 + 1) % S.sites.length + 1) % S.sites.length = (k.1 + 2) % S.sites.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
            have hlt_t : t + 1 < S.sites.length - 2 := by wr_omega
            have h_eq' : ((k.1 + 1) + (t + 2)) % S.sites.length = (k.1 + 1) % S.sites.length := by
              rwa [show k.1 + 2 + (t + 1) = (k.1 + 1) + (t + 2) by wr_omega] at h1
            have h_eq'' : ((k.1 + 1) % S.sites.length + (t + 2)) % S.sites.length = (k.1 + 1) % S.sites.length := by
              rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            wr_set r := (k.1 + 1) % S.sites.length
            have hr : r < S.sites.length := Nat.mod_lt _ (by wr_omega)
            by_cases hlt : r + (t + 2) < S.sites.length
            · rw [Nat.mod_eq_of_lt hlt] at h_eq''; wr_omega
            · have hsub : r + (t + 2) = (r + (t + 2) - S.sites.length) + S.sites.length := by wr_omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h_eq''; wr_omega
          refine ⟨SimpleGraph.Walk.cons hadj_ts p_prev, fun x hx => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨fun h => hne_s_k (homIdx_inj _ _ h), fun h => hne_s_nk (homIdx_inj _ _ h),
              by have := homIdx_lt idx_s; dsimp only [idx_s] at *; wr_omega⟩
          · exact hp_prev x hx'
      obtain ⟨p2, hp2⟩ := harc dist le_rfl
      have hm_eq : (⟨(k2.1 + dist) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩ : Fin S.sites.length) = ⟨m, hm⟩ :=
        Fin.ext hk2_dist
      have hu_fin : (⟨vNew (vOld u), by have := (hH.2.2.2.2.1 (vOld u) (hH.2.2.1 u huB)).1; wr_omega⟩ : Fin P_1.n) =
          ⟨u, hu⟩ := Fin.ext (hH.2.2.2.1 u huB)
      have hm_fin : (⟨vNew (S.sites[m]'hm), by have := (hH.2.2.2.2.1 (S.sites[m]'hm) (hΩ_sub _ (List.getElem_mem hm))).1; wr_omega⟩ : Fin P_1.n) =
          ⟨omIdx ⟨(k2.1 + dist) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩,
            by have := homIdx_lt ⟨(k2.1 + dist) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩; wr_omega⟩ := by
        apply Fin.ext; dsimp only; rw [hm_eq]; rfl
      refine ⟨(p1.copy hu_fin hm_fin).append p2, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.support_copy] at hx
      rcases hx with h1 | h2
      · exact hp1 x h1
      · exact hp2 x (List.mem_of_mem_tail h2)
    have hres := posRot_empty_triangle_face hP1_val hP1_cl hP1_χ
      (fun h => hne_k_nk (homIdx_inj _ _ h))
      (by have := homIdx_lt (nxt k); wr_omega)
      (by have := homIdx_lt k; wr_omega)
      (hrim1_lt k) (hspk1_lt (nxt k)) (twin_lt (hspk1_lt k))
      ⟨hrim1_o k, hrim1_t k⟩ ⟨hspk1_o (nxt k), hspk1_t (nxt k)⟩
      ⟨hspk1_t k, by unfold PosRot.target; rw [twin_invol]; exact hspk1_o k⟩
      hP1_simple hP1_loopless (by have := homIdx_lt k2; dsimp only [PosRot.filterEdges]; wr_omega)
      ⟨fun h => hne_k2_k (homIdx_inj _ _ h), fun h => hne_k2_nk (homIdx_inj _ _ h),
        by have := homIdx_lt k2; wr_omega⟩
      hreach_tri
    change (P_1.nextDart (twin (rim1 k)) = spk1 (nxt k) ∧
        P_1.nextDart (twin (spk1 (nxt k))) = twin (spk1 k) ∧
        P_1.nextDart (twin (twin (spk1 k))) = rim1 k) ∨
      (P_1.nextDart (rim1 k) = twin (twin (spk1 k)) ∧
        P_1.nextDart (twin (spk1 k)) = twin (spk1 (nxt k)) ∧
        P_1.nextDart (spk1 (nxt k)) = twin (rim1 k)) at hres
    simpa only [twin_invol] using hres
  -- All `k` share the SAME orientation (either all left or all right) because `T_k` and `T_{k+1}`
  -- meet at `spk1 (nxt k)` and `rim1 (nxt k) ≠ twin (rim1 k)` (since `|Ω| ≥ 4`)!
  have hsame_ori : ∀ k : Fin S.sites.length,
      (P_1.nextDart (twin (rim1 k)) = spk1 (nxt k) ∧ P_1.nextDart (spk1 (nxt k)) = rim1 (nxt k)) ↔
      (P_1.nextDart (twin (rim1 (nxt k))) = spk1 (nxt (nxt k)) ∧
        P_1.nextDart (spk1 (nxt (nxt k))) = rim1 (nxt (nxt k))) := by
    intro k
    have hne_rk : rim1 (nxt k) ≠ twin (rim1 k) := fun h => by
      have htw_t : P_1.target (twin (rim1 k)) = omIdx k := by
        unfold PosRot.target; rw [twin_invol]; exact hrim1_o k
      have h1 := (hrim1_t (nxt k)).symm.trans ((congrArg P_1.target h).trans htw_t)
      have h2 := congrArg Fin.val (homIdx_inj _ _ h1); dsimp [nxt] at h2
      have hmod : ((k.1 + 1) % S.sites.length + 1) % S.sites.length = (k.1 + 2) % S.sites.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod] at h2
      by_cases hlt2 : k.1 + 2 < S.sites.length
      · rw [Nat.mod_eq_of_lt hlt2] at h2; wr_omega
      · have hsub : k.1 + 2 = (k.1 + 2 - S.sites.length) + S.sites.length := by wr_omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h2; wr_omega
    have hne_rk2 : rim1 (nxt (nxt k)) ≠ twin (rim1 (nxt k)) := fun h => by
      have htw_t : P_1.target (twin (rim1 (nxt k))) = omIdx (nxt k) := by
        unfold PosRot.target; rw [twin_invol]; exact hrim1_o (nxt k)
      have h1 := (hrim1_t (nxt (nxt k))).symm.trans ((congrArg P_1.target h).trans htw_t)
      have h2 := congrArg Fin.val (homIdx_inj _ _ h1); dsimp [nxt] at h2
      wr_set r := (k.1 + 1) % S.sites.length
      have hr : r < S.sites.length := Nat.mod_lt _ (by wr_omega)
      have hmod : ((r + 1) % S.sites.length + 1) % S.sites.length = (r + 2) % S.sites.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod] at h2
      by_cases hlt2 : r + 2 < S.sites.length
      · rw [Nat.mod_eq_of_lt hlt2] at h2; wr_omega
      · have hsub : r + 2 = (r + 2 - S.sites.length) + S.sites.length := by wr_omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h2; wr_omega
    have h1 := htri_P1 k
    have h2 := htri_P1 (nxt k)
    have h3 := htri_P1 (nxt (nxt k))
    constructor
    · rintro ⟨ha0, _⟩
      rcases h2 with ⟨ha, _, _⟩ | ⟨hd2, _, _⟩
      · rcases h3 with ⟨_, _, hc⟩ | ⟨hd, _, _⟩
        · exact ⟨ha, hc⟩
        · exfalso
          have hEq := congrArg P_1.prevDart (hd.trans ha.symm)
          rw [P_1.prevDart_nextDart hP1_val (hrim1_lt (nxt (nxt k))),
            P_1.prevDart_nextDart hP1_val (twin_lt (hrim1_lt (nxt k)))] at hEq
          exact hne_rk2 hEq
      · exfalso
        have hEq := congrArg P_1.prevDart (hd2.trans ha0.symm)
        rw [P_1.prevDart_nextDart hP1_val (hrim1_lt (nxt k)),
          P_1.prevDart_nextDart hP1_val (twin_lt (hrim1_lt k))] at hEq
        exact hne_rk hEq
    · rintro ⟨ha, hc⟩
      rcases h2 with ⟨_, _, hb⟩ | ⟨_, _, hf'⟩
      · rcases h1 with ⟨he, _, _⟩ | ⟨_, _, hf⟩
        · exact ⟨he, hb⟩
        · exact (hne_rk (hb.symm.trans hf)).elim
      · exact (hne_rk2 (hc.symm.trans hf')).elim
  -- Relate `P_0.rot[u]` to `P_1.rot[u]` for every `u < nB`!
  -- `P_0.rot[u] = (R_rot.rot[u]).filterMap f0`, `P_1.rot[u] = (R_rot.rot[u]).filterMap f1`,
  -- and `f0 = Option.bind ∘ ...`, so `P_0.rot[u] = (P_1.rot[u]).filterMap g`, where `g d` drops ONLY
  -- edges incident to `nB` (and for `u = omIdx k`, the ONLY edge incident to `nB` at `u` is `spk1 k`!).
  let gDart : ℕ → Option ℕ := fun d =>
    match eIdx (d / 2) with
    | some j => some (2 * j + d % 2)
    | none => none
  have hP0_rot_from_P1 : ∀ u < nB, P_0.rot.getD u [] = (P_1.rot.getD u []).filterMap gDart := by
    intro u hu
    have hlt0 : u < P_0.rot.length := by simp [P_0, PosRot.filterEdges, hu]
    have hlt1 : u < P_1.rot.length := by simp [P_1, PosRot.filterEdges]; wr_omega
    rw [List.getD_eq_getElem _ _ hlt0, List.getD_eq_getElem _ _ hlt1]
    simp only [P_0, P_1, PosRot.filterEdges, List.getElem_map, List.getElem_range, id_eq,
      List.filterMap_filterMap]
    apply List.filterMap_congr
    intro d _
    dsimp only [Function.comp_def, eIdx1, gDart]
    split_ifs with hdm
    · simp only [Option.bind_some, show (2 * (d / 2) + d % 2) / 2 = d / 2 by wr_omega,
        show (2 * (d / 2) + d % 2) % 2 = d % 2 by wr_omega]; rfl
    · simp only [Option.bind_none]
      cases he : eIdx (d / 2) with
      | none => rfl
      | some j =>
        obtain ⟨hj, hkj⟩ := (heIdx_some _ _).mp he
        have := ((hkept_iff (d / 2)).mp (hkj ▸ List.getElem_mem hj)).1
        exact absurd this hdm
  have hgDart_none_iff : ∀ d < 2 * P_1.m, gDart d = none ↔ P_1.origin d = nB ∨ P_1.target d = nB := by
    intro d hd
    have he_lt : d / 2 < H.m := by wr_omega
    have hends : P_1.ends.getD (d / 2) (0, 0) = R_rot.ends.getD (d / 2) (0, 0) := hP1_ends_eq (d / 2) he_lt
    have hor1 : P_1.origin d = (R_rot.ends.getD (d / 2) (0, 0)).1 ∧ P_1.target d = (R_rot.ends.getD (d / 2) (0, 0)).2 ∨
        P_1.origin d = (R_rot.ends.getD (d / 2) (0, 0)).2 ∧ P_1.target d = (R_rot.ends.getD (d / 2) (0, 0)).1 := by
      unfold PosRot.target PosRot.origin twin
      rcases Nat.mod_two_eq_zero_or_one d with hm | hm
      · left; simp only [hm, ↓reduceIte, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega,
          show (1 : ℕ) ≠ 0 by decide, hends, and_self]
      · right; simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (d - 1) % 2 = 0 by wr_omega,
          show (d - 1) / 2 = d / 2 by wr_omega, hends, and_self]
    have hlt_nB1 : (R_rot.ends.getD (d / 2) (0, 0)).1 < nB + 1 ∧ (R_rot.ends.getD (d / 2) (0, 0)).2 < nB + 1 := by
      have h1 : (H.edge ⟨d / 2, he_lt⟩).1 < H.n := (hH.1.1 _ (List.getElem_mem he_lt)).1
      have h2 : (H.edge ⟨d / 2, he_lt⟩).2 < H.n := (hH.1.1 _ (List.getElem_mem he_lt)).2
      have hHn := hH.2.1
      rcases hC.2.2.1 ⟨d / 2, he_lt⟩ with h | h <;> (rw [h]; exact ⟨by wr_omega, by wr_omega⟩)
    dsimp only [gDart]
    cases he : eIdx (d / 2) with
    | none =>
      simp only [true_iff]
      by_contra hnot
      have hboth : (R_rot.ends.getD (d / 2) (0, 0)).1 < nB ∧ (R_rot.ends.getD (d / 2) (0, 0)).2 < nB := by
        rcases hor1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> wr_omega
      have hmem : d / 2 ∈ kept := (hkept_iff (d / 2)).mpr ⟨he_lt, hboth.1, hboth.2⟩
      obtain ⟨j, hj, hkj⟩ := List.mem_iff_getElem.mp hmem
      have := (heIdx_some (d / 2) j).mpr ⟨hj, hkj⟩
      rw [he] at this; cases this
    | some j =>
      simp only [reduceCtorEq, false_iff]
      obtain ⟨hj, hkj⟩ := (heIdx_some (d / 2) j).mp he
      have hboth := (hkept_iff (d / 2)).mp (hkj ▸ List.getElem_mem hj)
      rcases hor1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> wr_omega
  -- Helper: if `nextInList l a = s`, `nextInList l s = b`, `f a = some a'`, `f s = none`, `f b = some b'`,
  -- with `l.Nodup` and `f` injective on `some`, then `nextInList (l.filterMap f) a' = b'`!
  have hnext_skip1 : ∀ (l : List ℕ) (f : ℕ → Option ℕ) (a s b a' b' : ℕ),
      l.Nodup → (∀ x y c, f x = some c → f y = some c → x = y) →
      a ∈ l → nextInList l a = s → nextInList l s = b →
      f a = some a' → f s = none → f b = some b' →
      nextInList (l.filterMap f) a' = b' := by
    intro l f a s b a' b' hl hfinj ha hns hnb hfa hfs hfb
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
    -- Use `nextInList_eq_of_split` by decomposing `l` at `a`!
    obtain ⟨ia, hia, hget_a⟩ := List.mem_iff_getElem.mp ha
    have hLpos : 0 < l.length := by wr_omega
    have hs_get : l[(ia + 1) % l.length]'(Nat.mod_lt _ hLpos) = s := by
      have hidx : l.idxOf? a = some ia := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨hia, hget_a, fun j hj hEq => absurd ((List.Nodup.getElem_inj_iff hl).mp (hEq.trans hget_a.symm)) (by wr_omega)⟩
      unfold nextInList at hns; rw [hidx] at hns; dsimp only at hns
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos)] at hns; exact hns
    have hb_get : l[(ia + 2) % l.length]'(Nat.mod_lt _ hLpos) = b := by
      wr_set is := (ia + 1) % l.length
      have his : is < l.length := Nat.mod_lt _ hLpos
      have hidx : l.idxOf? s = some is := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨his, hs_get, fun j hj hEq => absurd ((List.Nodup.getElem_inj_iff hl).mp (hEq.trans hs_get.symm)) (by wr_omega)⟩
      unfold nextInList at hnb; rw [hidx] at hnb; dsimp only at hnb
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos)] at hnb
      have hmod : (is + 1) % l.length = (ia + 2) % l.length := by
        dsimp [is]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simpa only [hmod] using hnb
    -- Also `l.length ≥ 3` (or `l.length = 2` if `a = b`, in which case `a' = b'` and `filterMap` has length 1).
    by_cases hlen2 : l.length = 2
    · have hia2 : ia = 0 ∨ ia = 1 := by wr_omega
      have hget_pair : l = [l[0]'(by wr_omega), l[1]'(by wr_omega)] := by
        rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen2; rfl
      rcases hia2 with rfl | rfl
      · simp only [Nat.zero_add, hlen2] at hs_get hb_get
        have h0 : l[0]'(by wr_omega) = a := hget_a
        have h1 : l[1]'(by wr_omega) = s := by simpa using hs_get
        have h2 : a = b := h0.symm.trans (by simpa using hb_get)
        have ha'b' : a' = b' := Option.some.inj (hfa.symm.trans (h2 ▸ hfb))
        rw [hget_pair, h0, h1]; simp [hfa, hfs, nextInList, ha'b']
      · simp only [hlen2] at hs_get hb_get
        have h1 : l[1]'(by wr_omega) = a := hget_a
        have h0 : l[0]'(by wr_omega) = s := by simpa using hs_get
        have h2 : a = b := h1.symm.trans (by simpa using hb_get)
        have ha'b' : a' = b' := Option.some.inj (hfa.symm.trans (h2 ▸ hfb))
        rw [hget_pair, h0, h1]; simp [hfa, hfs, nextInList, ha'b']
    · have hlen3 : 3 ≤ l.length := by
        have hne_as : a ≠ s := fun h => by rw [h, hfs] at hfa; cases hfa
        by_contra hlt; have h1 : l.length = 1 := by wr_omega
        have hia0 : ia = 0 := by wr_omega
        have hs0 : l[0]'(by wr_omega) = s := by simpa [hia0, h1] using hs_get
        have ha0 : l[0]'(by wr_omega) = a := by simpa [hia0] using hget_a
        exact hne_as (ha0.symm.trans hs0)
      -- Split `l` according to whether `ia + 2 < l.length`, `ia + 1 = l.length - 1`, or `ia = l.length - 1`.
      by_cases hc1 : ia + 2 < l.length
      · have hs' : l[ia + 1]'(by wr_omega) = s := by simpa [Nat.mod_eq_of_lt (by wr_omega : ia + 1 < l.length)] using hs_get
        have hb' : l[ia + 2]'hc1 = b := by simpa [Nat.mod_eq_of_lt hc1] using hb_get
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
          have hmem_pre : a' ∈ pre := by
            rw [List.getElem_append_left hj] at hEq; exact hEq ▸ List.getElem_mem hj
          exact (List.nodup_append.mp hnd').2.2 a' hmem_pre a' List.mem_cons_self rfl
        unfold nextInList; rw [hidx]; dsimp only
        have hlt_len : pre.length + 1 < (pre ++ a' :: b' :: suf).length := by simp
        rw [Nat.mod_eq_of_lt hlt_len, List.getD_eq_getElem _ _ hlt_len,
          List.getElem_append_right (by wr_omega : pre.length ≤ pre.length + 1)]
        simp
      · by_cases hc2 : ia + 1 < l.length
        · have hia_eq : ia + 2 = l.length := by wr_omega
          have hs' : l[ia + 1]'hc2 = s := by simpa [Nat.mod_eq_of_lt hc2] using hs_get
          have hb' : l[0]'(by wr_omega) = b := by simpa [hia_eq, Nat.mod_self] using hb_get
          have hsplit : l = [b] ++ (l.drop 1).take (ia - 1) ++ [a, s] := by
            have h1 := (List.take_append_drop ia l).symm
            have h2 := List.drop_eq_getElem_cons hia
            have h3 := List.drop_eq_getElem_cons hc2
            have h4 : l.drop (ia + 2) = [] := List.drop_eq_nil_of_le (by wr_omega)
            rw [h2, hget_a, h3, hs', h4] at h1
            have htk : l.take ia = b :: (l.drop 1).take (ia - 1) := by
              refine List.ext_getElem (by simp; wr_omega) fun j hj _ => ?_
              cases j with
              | zero => simp [hb']
              | succ j => simp [List.getElem_take]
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
              rw [List.getElem_append_left hj'] at hEq
              exact hEq ▸ List.getElem_mem hj'
            exact (List.nodup_append.mp hnd').2.2 a' hmem a' List.mem_cons_self rfl
          unfold nextInList; rw [hidx]; dsimp only
          have hlen_eq : (b' :: (mid ++ [a'])).length = mid.length + 2 := by simp
          rw [hlen_eq, show mid.length + 1 + 1 = mid.length + 2 by wr_omega, Nat.mod_self]
          rfl
        · have hia_eq : ia + 1 = l.length := by wr_omega
          have hs' : l[0]'(by wr_omega) = s := by simpa [hia_eq, Nat.mod_self] using hs_get
          have hb' : l[1]'(by wr_omega) = b := by
            have hmod : (ia + 2) % l.length = 1 := by
              rw [show ia + 2 = 1 + l.length by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
            simpa [hmod] using hb_get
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
                  rw [List.getElem_append_right (by simp; wr_omega)]
                  simp [← hget_a, hj_eq]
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
              rw [List.getElem_append_left hj'] at hEq
              exact hEq ▸ List.getElem_mem hj'
            exact (List.nodup_append.mp hnd').2.2 a' hmem a' List.mem_cons_self rfl
          unfold nextInList; rw [hidx]; dsimp only
          have hlen_eq : (b' :: (mid ++ [a'])).length = mid.length + 2 := by simp
          rw [hlen_eq, show mid.length + 1 + 1 = mid.length + 2 by wr_omega, Nat.mod_self]
          rfl
  -- Map `rim1 k` to `rim0 k` via `gDart`!
  have hg_rim1 : ∀ k : Fin S.sites.length,
      ∃ r0 < 2 * P_0.m, gDart (rim1 k) = some r0 ∧ gDart (twin (rim1 k)) = some (twin r0) ∧
        P_0.origin r0 = omIdx k ∧ P_0.target r0 = omIdx (nxt k) := by
    intro k
    have hnot_n : gDart (rim1 k) ≠ none := by
      simp only [ne_eq, hgDart_none_iff (rim1 k) (hrim1_lt k), hrim1_o k, hrim1_t k]
      have := homIdx_lt k; have := homIdx_lt (nxt k); wr_omega
    cases hg : gDart (rim1 k) with
    | none => exact absurd hg hnot_n
    | some r0 =>
      dsimp only [gDart] at hg
      cases he : eIdx (rim1 k / 2) with
      | none => simp [he] at hg
      | some j =>
        simp [he] at hg; subst hg
        obtain ⟨hj, hkj⟩ := (heIdx_some _ _).mp he
        have hr0_lt : 2 * j + rim1 k % 2 < 2 * P_0.m := by rw [hP0_m]; wr_omega
        have htw_g : gDart (twin (rim1 k)) = some (twin (2 * j + rim1 k % 2)) := by
          dsimp only [gDart]; rw [twin_div_two, he]
          rcases Nat.mod_two_eq_zero_or_one (rim1 k) with hm | hm
          · simp [hm, twin, show (rim1 k + 1) % 2 = 1 by wr_omega]
          · simp [hm, twin, show (rim1 k - 1) % 2 = 0 by wr_omega, show (2 * j + 1) % 2 = 1 by wr_omega]
        have hP0_e := hP0_ends_eq j hj
        have hP1_e := hP1_ends_eq (rim1 k / 2) (by have := hrim1_lt k; wr_omega)
        rw [hkj] at hP0_e
        have hor0 : P_0.origin (2 * j + rim1 k % 2) = omIdx k := by
          rw [← hrim1_o k]; unfold PosRot.origin
          rw [show (2 * j + rim1 k % 2) % 2 = rim1 k % 2 by wr_omega,
            show (2 * j + rim1 k % 2) / 2 = j by wr_omega, hP0_e, hP1_e]
        have hot0 : P_0.target (2 * j + rim1 k % 2) = omIdx (nxt k) := by
          rw [← hrim1_t k]; unfold PosRot.target PosRot.origin twin
          rcases Nat.mod_two_eq_zero_or_one (rim1 k) with hm | hm
          · simp only [hm, show (2 * j + 0) % 2 = 0 by wr_omega, ↓reduceIte,
              show (2 * j + 0 + 1) % 2 = 1 by wr_omega, show (2 * j + 0 + 1) / 2 = j by wr_omega,
              show (rim1 k + 1) % 2 = 1 by wr_omega, show (rim1 k + 1) / 2 = rim1 k / 2 by wr_omega,
              show (1 : ℕ) ≠ 0 by decide, hP0_e, hP1_e]
          · simp only [hm, show (2 * j + 1) % 2 = 1 by wr_omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
              show (2 * j + 1 - 1) % 2 = 0 by wr_omega, show (2 * j + 1 - 1) / 2 = j by wr_omega,
              show (rim1 k - 1) % 2 = 0 by wr_omega, show (rim1 k - 1) / 2 = rim1 k / 2 by wr_omega,
              hP0_e, hP1_e]
        exact ⟨2 * j + rim1 k % 2, hr0_lt, rfl, htw_g, hor0, hot0⟩
  choose rim0 hrim0_lt hrim0_g hrim0_gtw hrim0_o hrim0_t using hg_rim1
  have hgDart_inj : ∀ x y c, gDart x = some c → gDart y = some c → x = y := by
    intro x y c hx hy
    dsimp only [gDart] at hx hy
    cases hex : eIdx (x / 2) with
    | none => simp [hex] at hx
    | some jx =>
      cases hey : eIdx (y / 2) with
      | none => simp [hey] at hy
      | some jy =>
        simp [hex] at hx; simp [hey] at hy
        have hj : jx = jy := by wr_omega
        subst hj
        obtain ⟨_, hkx⟩ := (heIdx_some _ _).mp hex
        obtain ⟨_, hky⟩ := (heIdx_some _ _).mp hey
        have hdiv : x / 2 = y / 2 := hkx.symm.trans hky
        wr_omega
  -- Also `d_0 = rim0 0` (by simplicity of `P_0`!)
  have hd0_eq : d_0 = rim0 ⟨0, by wr_omega⟩ := by
    have hpair1 : s((P_0.ends.getD (d_0 / 2) (0, 0)).1, (P_0.ends.getD (d_0 / 2) (0, 0)).2) =
        s(P_0.origin d_0, P_0.target d_0) := by
      unfold PosRot.target PosRot.origin twin
      rcases Nat.mod_two_eq_zero_or_one d_0 with hm | hm
      · simp [hm, show (d_0 + 1) % 2 = 1 by wr_omega, show (d_0 + 1) / 2 = d_0 / 2 by wr_omega]
      · simp [hm, show (d_0 - 1) % 2 = 0 by wr_omega, show (d_0 - 1) / 2 = d_0 / 2 by wr_omega, Sym2.eq_swap]
    have hpair2 : s((P_0.ends.getD (rim0 ⟨0, by wr_omega⟩ / 2) (0, 0)).1,
          (P_0.ends.getD (rim0 ⟨0, by wr_omega⟩ / 2) (0, 0)).2) =
        s(P_0.origin (rim0 ⟨0, by wr_omega⟩), P_0.target (rim0 ⟨0, by wr_omega⟩)) := by
      unfold PosRot.target PosRot.origin twin
      rcases Nat.mod_two_eq_zero_or_one (rim0 ⟨0, by wr_omega⟩) with hm | hm
      · simp [hm, show (rim0 ⟨0, by wr_omega⟩ + 1) % 2 = 1 by wr_omega,
          show (rim0 ⟨0, by wr_omega⟩ + 1) / 2 = rim0 ⟨0, by wr_omega⟩ / 2 by wr_omega]
      · simp [hm, show (rim0 ⟨0, by wr_omega⟩ - 1) % 2 = 0 by wr_omega,
          show (rim0 ⟨0, by wr_omega⟩ - 1) / 2 = rim0 ⟨0, by wr_omega⟩ / 2 by wr_omega]
    have hnxt0 : nxt ⟨0, by wr_omega⟩ = ⟨1, by wr_omega⟩ := Fin.ext (by dsimp [nxt]; exact Nat.mod_eq_of_lt (by wr_omega))
    have hpe : s(P_0.origin d_0, P_0.target d_0) = s(P_0.origin (rim0 ⟨0, by wr_omega⟩), P_0.target (rim0 ⟨0, by wr_omega⟩)) := by
      rw [hd0_o, hd0_t, hrim0_o, hrim0_t, hnxt0]; rfl
    have he_eq := hP0_simple (d_0 / 2) (by wr_omega) (rim0 ⟨0, by wr_omega⟩ / 2) (by have := hrim0_lt ⟨0, by wr_omega⟩; wr_omega)
      (hpair1.trans (hpe.trans hpair2.symm))
    have hne_01 : vNew (S.sites[0]'(by wr_omega)) ≠ vNew (S.sites[1]'(by wr_omega)) := fun h => by
      have hEq := ((hsite_in_B 0 (by wr_omega)).2.symm.trans (congrArg vOld h)).trans (hsite_in_B 1 (by wr_omega)).2
      exact absurd ((List.Nodup.getElem_inj_iff hS.2.1).mp hEq) (by wr_omega)
    rcases (show d_0 = rim0 ⟨0, by wr_omega⟩ ∨ d_0 = twin (rim0 ⟨0, by wr_omega⟩) by unfold twin; split_ifs <;> wr_omega) with h | h
    · exact h
    · exfalso; rw [h] at hd0_o
      have h1 : P_0.origin (twin (rim0 ⟨0, by wr_omega⟩)) = P_0.target (rim0 ⟨0, by wr_omega⟩) := rfl
      rw [h1, hrim0_t, hnxt0] at hd0_o
      exact hne_01 hd0_o.symm
  -- Induct `hsame_ori` from `k = 0` to all `k : Fin |Ω|`.
  have h0_left_or_right :
      (∀ k : Fin S.sites.length, P_1.nextDart (twin (rim1 k)) = spk1 (nxt k) ∧ P_1.nextDart (spk1 (nxt k)) = rim1 (nxt k)) ∨
      (∀ k : Fin S.sites.length, P_1.nextDart (rim1 (nxt k)) = spk1 (nxt k) ∧ P_1.nextDart (spk1 (nxt k)) = twin (rim1 k)) := by
    have hne_rk_all : ∀ k : Fin S.sites.length, rim1 (nxt k) ≠ twin (rim1 k) := fun k h => by
      have htw_t : P_1.target (twin (rim1 k)) = omIdx k := by
        unfold PosRot.target; rw [twin_invol]; exact hrim1_o k
      have hEq := (hrim1_t (nxt k)).symm.trans ((congrArg P_1.target h).trans htw_t)
      have h2 := congrArg Fin.val (homIdx_inj _ _ hEq); dsimp [nxt] at h2
      have hmod : ((k.1 + 1) % S.sites.length + 1) % S.sites.length = (k.1 + 2) % S.sites.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod] at h2
      by_cases hlt2 : k.1 + 2 < S.sites.length
      · rw [Nat.mod_eq_of_lt hlt2] at h2; wr_omega
      · have hsub : k.1 + 2 = (k.1 + 2 - S.sites.length) + S.sites.length := by wr_omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h2; wr_omega
    have hbase : (P_1.nextDart (twin (rim1 ⟨0, by wr_omega⟩)) = spk1 (nxt ⟨0, by wr_omega⟩) ∧
        P_1.nextDart (spk1 (nxt ⟨0, by wr_omega⟩)) = rim1 (nxt ⟨0, by wr_omega⟩)) ∨
      (P_1.nextDart (rim1 (nxt ⟨0, by wr_omega⟩)) = spk1 (nxt ⟨0, by wr_omega⟩) ∧
        P_1.nextDart (spk1 (nxt ⟨0, by wr_omega⟩)) = twin (rim1 ⟨0, by wr_omega⟩)) := by
      rcases htri_P1 ⟨0, by wr_omega⟩ with ⟨h1, _, _⟩ | ⟨_, _, h2⟩ <;>
      rcases htri_P1 (nxt ⟨0, by wr_omega⟩) with ⟨_, _, h3⟩ | ⟨h4, _, _⟩
      · exact Or.inl ⟨h1, h3⟩
      · exfalso
        have hEq := congrArg P_1.prevDart (h4.trans h1.symm)
        rw [P_1.prevDart_nextDart hP1_val (hrim1_lt (nxt ⟨0, by wr_omega⟩)),
          P_1.prevDart_nextDart hP1_val (twin_lt (hrim1_lt ⟨0, by wr_omega⟩))] at hEq
        exact hne_rk_all ⟨0, by wr_omega⟩ hEq
      · exact (hne_rk_all ⟨0, by wr_omega⟩ (h3.symm.trans h2)).elim
      · exact Or.inr ⟨h4, h2⟩
    rcases hbase with hb | hb
    · left
      intro k
      have hind : ∀ j (hj : j < S.sites.length),
          P_1.nextDart (twin (rim1 ⟨j, hj⟩)) = spk1 (nxt ⟨j, hj⟩) ∧
          P_1.nextDart (spk1 (nxt ⟨j, hj⟩)) = rim1 (nxt ⟨j, hj⟩) := by
        intro j
        induction j with
        | zero => intro _; exact hb
        | succ j ih =>
          intro hj
          have hprev := ih (by wr_omega)
          have hEq : nxt ⟨j, by wr_omega⟩ = ⟨j + 1, hj⟩ := Fin.ext (by dsimp [nxt]; exact Nat.mod_eq_of_lt hj)
          rw [← hEq]; exact (hsame_ori ⟨j, by wr_omega⟩).mp hprev
      exact hind k.1 k.2
    · right
      intro k
      have hnot_left : ¬ (P_1.nextDart (twin (rim1 k)) = spk1 (nxt k) ∧ P_1.nextDart (spk1 (nxt k)) = rim1 (nxt k)) := by
        intro hk
        have hind : ∀ j (hj : j < S.sites.length),
            P_1.nextDart (twin (rim1 ⟨j, hj⟩)) = spk1 (nxt ⟨j, hj⟩) ∧
            P_1.nextDart (spk1 (nxt ⟨j, hj⟩)) = rim1 (nxt ⟨j, hj⟩) →
            P_1.nextDart (twin (rim1 ⟨0, by wr_omega⟩)) = spk1 (nxt ⟨0, by wr_omega⟩) ∧
            P_1.nextDart (spk1 (nxt ⟨0, by wr_omega⟩)) = rim1 (nxt ⟨0, by wr_omega⟩) := by
          intro j
          induction j with
          | zero => intro _ h; exact h
          | succ j ih =>
            intro hj h
            have hEq : nxt ⟨j, by wr_omega⟩ = ⟨j + 1, hj⟩ := Fin.ext (by dsimp [nxt]; exact Nat.mod_eq_of_lt hj)
            exact ih (by wr_omega) ((hsame_ori ⟨j, by wr_omega⟩).mpr (hEq ▸ h))
        have h0 := hind k.1 k.2 hk
        exact hne_rk_all ⟨0, by wr_omega⟩ (h0.2.symm.trans hb.2)
      rcases htri_P1 k with ⟨h1, _, _⟩ | ⟨_, _, h2⟩ <;>
      rcases htri_P1 (nxt k) with ⟨_, _, h3⟩ | ⟨h4, _, _⟩
      · exact absurd ⟨h1, h3⟩ hnot_left
      · exfalso
        have hEq := congrArg P_1.prevDart (h4.trans h1.symm)
        rw [P_1.prevDart_nextDart hP1_val (hrim1_lt (nxt k)),
          P_1.prevDart_nextDart hP1_val (twin_lt (hrim1_lt k))] at hEq
        exact hne_rk_all k hEq
      · exact (hne_rk_all k (h3.symm.trans h2)).elim
      · exact ⟨h4, h2⟩
  -- Deduce exact `P_0.toMap.faceStep` around `Ω` in BOTH orientations!
  rcases h0_left_or_right with hleft | hright
  · refine ⟨true, ?_, ?_⟩
    · have hstep0 : ∀ k : Fin S.sites.length,
          P_0.toMap.faceStep ⟨2 * rim0 k, by dsimp [PosRot.toMap]; have := hrim0_lt k; wr_omega⟩ =
          ⟨2 * rim0 (nxt k), by dsimp [PosRot.toMap]; have := hrim0_lt (nxt k); wr_omega⟩ := by
        intro k
        rw [P_0.toMap_faceStep_even hP0_val (rim0 k) (hrim0_lt k)]
        apply Fin.ext; dsimp only; congr 1
        unfold PosRot.nextDart
        have ho_tw : P_0.origin (twin (rim0 k)) = omIdx (nxt k) := hrim0_t k
        rw [ho_tw, hP0_rot_from_P1 _ (homIdx_lt (nxt k))]
        have hmem_tw : twin (rim1 k) ∈ P_1.rot.getD (omIdx (nxt k)) [] := by
          rw [← hrim1_t k]; exact P_1.mem_rot_of_lt hP1_val (twin_lt (hrim1_lt k))
        have hns : nextInList (P_1.rot.getD (omIdx (nxt k)) []) (twin (rim1 k)) = spk1 (nxt k) := by
          have : P_1.origin (twin (rim1 k)) = omIdx (nxt k) := hrim1_t k
          rw [← this]; exact (hleft k).1
        have hnb : nextInList (P_1.rot.getD (omIdx (nxt k)) []) (spk1 (nxt k)) = rim1 (nxt k) := by
          have : P_1.origin (spk1 (nxt k)) = omIdx (nxt k) := hspk1_o (nxt k)
          rw [← this]; exact (hleft k).2
        have hfs : gDart (spk1 (nxt k)) = none :=
          (hgDart_none_iff _ (hspk1_lt (nxt k))).mpr (Or.inr (hspk1_t (nxt k)))
        exact hnext_skip1 _ gDart _ _ _ _ _ (P_1.rot_nodup hP1_val (by have := homIdx_lt (nxt k); wr_omega))
          hgDart_inj hmem_tw hns hnb (hrim0_gtw k) hfs (hrim0_g (nxt k))
      have hiter : ∀ t : ℕ,
          P_0.toMap.faceStep^[t] ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩ =
          ⟨2 * rim0 ⟨t % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩,
            by dsimp [PosRot.toMap]; have := hrim0_lt ⟨t % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩; wr_omega⟩ := by
        intro t
        induction t with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          apply Fin.ext; dsimp only; rw [hd0_eq]; simp
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih, hstep0]
          apply Fin.ext; dsimp only; congr 2; apply Fin.ext
          dsimp [nxt]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hper : P_0.toMap.faceStep^[S.sites.length] ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩ =
          ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩ := by
        rw [hiter S.sites.length]; apply Fin.ext; dsimp only; rw [hd0_eq]; simp
      have hle : P_0.toMap.faceLength ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩ ≤ S.sites.length :=
        Function.IsPeriodicPt.minimalPeriod_le (by wr_omega : 0 < S.sites.length) hper
      have hge : S.sites.length ≤ P_0.toMap.faceLength ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩ := by
        by_contra hlt
        wr_set L := P_0.toMap.faceLength ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        have hL_lt : L < S.sites.length := Nat.lt_of_not_ge hlt
        have hLpos : 0 < L := hP0_cl.faceLength_pos (⟨2 * d_0, by change 2 * d_0 < 4 * P_0.m; wr_omega⟩ : Fin P_0.toMap.F)
        have hfix := P_0.toMap.faceStep_iterate_faceLength ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        rw [hiter L] at hfix
        have hEq : rim0 ⟨L % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩ = rim0 ⟨0, by wr_omega⟩ := by
          have := congrArg Fin.val hfix; dsimp only at this; rw [hd0_eq] at this; wr_omega
        have hidx := congrArg Fin.val (homIdx_inj _ _ ((hrim0_o _).symm.trans ((congrArg P_0.origin hEq).trans (hrim0_o _))))
        dsimp only at hidx; rw [Nat.mod_eq_of_lt hL_lt] at hidx; exact absurd hidx (Nat.ne_of_gt hLpos)
      simp only [↓reduceIte]; wr_omega
    · have hstep0 : ∀ k : Fin S.sites.length,
          P_0.toMap.faceStep ⟨2 * rim0 k, by dsimp [PosRot.toMap]; have := hrim0_lt k; wr_omega⟩ =
          ⟨2 * rim0 (nxt k), by dsimp [PosRot.toMap]; have := hrim0_lt (nxt k); wr_omega⟩ := by
        intro k
        rw [P_0.toMap_faceStep_even hP0_val (rim0 k) (hrim0_lt k)]
        apply Fin.ext; dsimp only; congr 1
        unfold PosRot.nextDart
        have ho_tw : P_0.origin (twin (rim0 k)) = omIdx (nxt k) := hrim0_t k
        rw [ho_tw, hP0_rot_from_P1 _ (homIdx_lt (nxt k))]
        have hmem_tw : twin (rim1 k) ∈ P_1.rot.getD (omIdx (nxt k)) [] := by
          rw [← hrim1_t k]; exact P_1.mem_rot_of_lt hP1_val (twin_lt (hrim1_lt k))
        have hns : nextInList (P_1.rot.getD (omIdx (nxt k)) []) (twin (rim1 k)) = spk1 (nxt k) := by
          have : P_1.origin (twin (rim1 k)) = omIdx (nxt k) := hrim1_t k
          rw [← this]; exact (hleft k).1
        have hnb : nextInList (P_1.rot.getD (omIdx (nxt k)) []) (spk1 (nxt k)) = rim1 (nxt k) := by
          have : P_1.origin (spk1 (nxt k)) = omIdx (nxt k) := hspk1_o (nxt k)
          rw [← this]; exact (hleft k).2
        have hfs : gDart (spk1 (nxt k)) = none :=
          (hgDart_none_iff _ (hspk1_lt (nxt k))).mpr (Or.inr (hspk1_t (nxt k)))
        exact hnext_skip1 _ gDart _ _ _ _ _ (P_1.rot_nodup hP1_val (by have := homIdx_lt (nxt k); wr_omega))
          hgDart_inj hmem_tw hns hnb (hrim0_gtw k) hfs (hrim0_g (nxt k))
      have hiter : ∀ t : ℕ,
          P_0.toMap.faceStep^[t] ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩ =
          ⟨2 * rim0 ⟨t % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩,
            by dsimp [PosRot.toMap]; have := hrim0_lt ⟨t % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩; wr_omega⟩ := by
        intro t
        induction t with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          apply Fin.ext; dsimp only; rw [hd0_eq]; simp
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih, hstep0]
          apply Fin.ext; dsimp only; congr 2; apply Fin.ext
          dsimp [nxt]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      intro i
      simp only [↓reduceIte]
      rw [hiter i.1]
      dsimp only
      rw [show 2 * rim0 ⟨i.1 % S.sites.length, _⟩ / 2 = rim0 ⟨i.1 % S.sites.length, _⟩ by wr_omega,
        hrim0_o, homIdx_old]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
  · refine ⟨false, ?_, ?_⟩
    · have hstep0 : ∀ k : Fin S.sites.length,
          P_0.toMap.faceStep ⟨2 * rim0 k + 1, by dsimp [PosRot.toMap]; have := hrim0_lt k; wr_omega⟩ =
          ⟨2 * rim0 (nxt k) + 1, by dsimp [PosRot.toMap]; have := hrim0_lt (nxt k); wr_omega⟩ := by
        intro k
        have ht0 := P_0.toMap_t0_odd (rim0 k) (hrim0_lt k)
        change P_0.toMap.t1 (P_0.toMap.t0 _) = _
        rw [ht0, P_0.toMap_t1_even hP0_val _ (twin_lt (hrim0_lt k))]
        apply Fin.ext; dsimp only; congr 1; congr 1
        have hnext_r : P_0.nextDart (rim0 (nxt k)) = twin (rim0 k) := by
          unfold PosRot.nextDart
          rw [hrim0_o (nxt k), hP0_rot_from_P1 _ (homIdx_lt (nxt k))]
          have hmem_r : rim1 (nxt k) ∈ P_1.rot.getD (omIdx (nxt k)) [] := by
            rw [← hrim1_o (nxt k)]; exact P_1.mem_rot_of_lt hP1_val (hrim1_lt (nxt k))
          have hns : nextInList (P_1.rot.getD (omIdx (nxt k)) []) (rim1 (nxt k)) = spk1 (nxt k) := by
            rw [← hrim1_o (nxt k)]; exact (hright k).1
          have hnb : nextInList (P_1.rot.getD (omIdx (nxt k)) []) (spk1 (nxt k)) = twin (rim1 k) := by
            rw [← hspk1_o (nxt k)]; exact (hright k).2
          have hfs : gDart (spk1 (nxt k)) = none :=
            (hgDart_none_iff _ (hspk1_lt (nxt k))).mpr (Or.inr (hspk1_t (nxt k)))
          exact hnext_skip1 _ gDart _ _ _ _ _ (P_1.rot_nodup hP1_val (by have := homIdx_lt (nxt k); wr_omega))
            hgDart_inj hmem_r hns hnb (hrim0_g (nxt k)) hfs (hrim0_gtw k)
        rw [← hnext_r, P_0.prevDart_nextDart hP0_val (hrim0_lt (nxt k))]
      have hiter : ∀ t : ℕ,
          P_0.toMap.faceStep^[t] ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩ =
          ⟨2 * rim0 ⟨t % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩ + 1,
            by dsimp [PosRot.toMap]; have := hrim0_lt ⟨t % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩; wr_omega⟩ := by
        intro t
        induction t with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          apply Fin.ext; dsimp only; rw [hd0_eq]; simp
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih, hstep0]
          apply Fin.ext; dsimp only; congr 2; congr 1; apply Fin.ext
          dsimp [nxt]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hper : P_0.toMap.faceStep^[S.sites.length] ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩ =
          ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := by
        rw [hiter S.sites.length]; apply Fin.ext; dsimp only; rw [hd0_eq]; simp
      have hle : P_0.toMap.faceLength ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩ ≤ S.sites.length :=
        Function.IsPeriodicPt.minimalPeriod_le (by wr_omega : 0 < S.sites.length) hper
      have hge : S.sites.length ≤ P_0.toMap.faceLength ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := by
        by_contra hlt
        wr_set L := P_0.toMap.faceLength ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        have hL_lt : L < S.sites.length := Nat.lt_of_not_ge hlt
        have hLpos : 0 < L := hP0_cl.faceLength_pos (⟨2 * d_0 + 1, by change 2 * d_0 + 1 < 4 * P_0.m; wr_omega⟩ : Fin P_0.toMap.F)
        have hfix := P_0.toMap.faceStep_iterate_faceLength ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        rw [hiter L] at hfix
        have hEq : rim0 ⟨L % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩ = rim0 ⟨0, by wr_omega⟩ := by
          have := congrArg Fin.val hfix; dsimp only at this; rw [hd0_eq] at this; wr_omega
        have hidx := congrArg Fin.val (homIdx_inj _ _ ((hrim0_o _).symm.trans ((congrArg P_0.origin hEq).trans (hrim0_o _))))
        dsimp only at hidx; rw [Nat.mod_eq_of_lt hL_lt] at hidx; exact absurd hidx (Nat.ne_of_gt hLpos)
      simp only [Bool.false_eq_true, ↓reduceIte]; wr_omega
    · have hstep0 : ∀ k : Fin S.sites.length,
          P_0.toMap.faceStep ⟨2 * rim0 k + 1, by dsimp [PosRot.toMap]; have := hrim0_lt k; wr_omega⟩ =
          ⟨2 * rim0 (nxt k) + 1, by dsimp [PosRot.toMap]; have := hrim0_lt (nxt k); wr_omega⟩ := by
        intro k
        have ht0 := P_0.toMap_t0_odd (rim0 k) (hrim0_lt k)
        change P_0.toMap.t1 (P_0.toMap.t0 _) = _
        rw [ht0, P_0.toMap_t1_even hP0_val _ (twin_lt (hrim0_lt k))]
        apply Fin.ext; dsimp only; congr 1; congr 1
        have hnext_r : P_0.nextDart (rim0 (nxt k)) = twin (rim0 k) := by
          unfold PosRot.nextDart
          rw [hrim0_o (nxt k), hP0_rot_from_P1 _ (homIdx_lt (nxt k))]
          have hmem_r : rim1 (nxt k) ∈ P_1.rot.getD (omIdx (nxt k)) [] := by
            rw [← hrim1_o (nxt k)]; exact P_1.mem_rot_of_lt hP1_val (hrim1_lt (nxt k))
          have hns : nextInList (P_1.rot.getD (omIdx (nxt k)) []) (rim1 (nxt k)) = spk1 (nxt k) := by
            rw [← hrim1_o (nxt k)]; exact (hright k).1
          have hnb : nextInList (P_1.rot.getD (omIdx (nxt k)) []) (spk1 (nxt k)) = twin (rim1 k) := by
            rw [← hspk1_o (nxt k)]; exact (hright k).2
          have hfs : gDart (spk1 (nxt k)) = none :=
            (hgDart_none_iff _ (hspk1_lt (nxt k))).mpr (Or.inr (hspk1_t (nxt k)))
          exact hnext_skip1 _ gDart _ _ _ _ _ (P_1.rot_nodup hP1_val (by have := homIdx_lt (nxt k); wr_omega))
            hgDart_inj hmem_r hns hnb (hrim0_g (nxt k)) hfs (hrim0_gtw k)
        rw [← hnext_r, P_0.prevDart_nextDart hP0_val (hrim0_lt (nxt k))]
      have hiter : ∀ t : ℕ,
          P_0.toMap.faceStep^[t] ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩ =
          ⟨2 * rim0 ⟨t % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩ + 1,
            by dsimp [PosRot.toMap]; have := hrim0_lt ⟨t % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩; wr_omega⟩ := by
        intro t
        induction t with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          apply Fin.ext; dsimp only; rw [hd0_eq]; simp
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih, hstep0]
          apply Fin.ext; dsimp only; congr 2; congr 1; apply Fin.ext
          dsimp [nxt]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      intro i
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hiter i.1]
      dsimp only
      rw [show (2 * rim0 ⟨i.1 % S.sites.length, _⟩ + 1) / 2 = rim0 ⟨i.1 % S.sites.length, _⟩ by wr_omega,
        hrim0_o, homIdx_old]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)

/-! ## Section 4: Unique triangular faces in `P_0` for 3-terminal torso cliques -/

private theorem parSeq_pullback_tri_face
    {P_0 : PosRot} (hP0 : P_0.IsValid) {ds_rt : List ℕ}
    (hds_rt_nodup : ds_rt.Nodup)
    (hds_rt_ok : ∀ d ∈ ds_rt, d < 2 * P_0.m ∧ P_0.origin d ≠ P_0.target d)
    {nB : ℕ} {vOld : ℕ → ℕ}
    {f_out : Fin P_0.toMap.F} {d_out : ℕ} (hd_out_lt : d_out < 2 * P_0.m)
    (hsf_eout : P_0.toMap.SameFace f_out ⟨2 * d_out, by change 2 * d_out < 4 * P_0.m; wr_omega⟩)
    {P_e : PosRot}
    (hCle : P_e.toMap.IsClosed)
    (hm_e : P_e.m = P_0.m + ds_rt.length)
    (hOld_orig : ∀ z < 2 * P_0.m, P_e.origin (PosRot.parEnter P_0.m ds_rt z) = P_0.origin z)
    (hDig_e : ∀ i : Fin ds_rt.length,
      let fDig : Fin P_e.toMap.F := ⟨4 * (P_0.m + i.1), by change 4 * (P_0.m + i.1) < 4 * P_e.m; rw [hm_e]; wr_omega⟩
      P_e.toMap.faceLength fDig = 2 ∧
      ((∀ j : Fin ds_rt.length, i.1 < j.1 → ds_rt[j] ≠ ds_rt[i]) →
        P_e.toMap.SameFace fDig ⟨2 * twin (ds_rt[i]), by
          change 2 * twin (ds_rt[i]) < 4 * P_e.m
          have := twin_lt (hds_rt_ok (ds_rt[i]) (List.getElem_mem i.2)).1; rw [hm_e]; wr_omega⟩))
    (hparEnter_spec : ∀ z < 2 * P_0.m,
      (∀ i (hi : i < ds_rt.length), ds_rt[i]'hi = twin z →
        PosRot.parEnter P_0.m ds_rt z = 2 * (P_0.m + i) + 1) ∧
      (twin z ∉ ds_rt → PosRot.parEnter P_0.m ds_rt z = z))
    (hent_iter : ∀ k z (hz : z < 2 * P_0.m),
      ∃ zk, ∃ (hzk : zk < 2 * P_0.m),
        P_0.toMap.faceStep^[k] ⟨2 * z, by change 2 * z < 4 * P_0.m; wr_omega⟩ =
          ⟨2 * zk, by change 2 * zk < 4 * P_0.m; wr_omega⟩ ∧
        P_e.toMap.faceStep^[k] ⟨2 * PosRot.parEnter P_0.m ds_rt z, by
          change 2 * PosRot.parEnter P_0.m ds_rt z < 4 * P_e.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds_rt) hz; rw [hm_e]; wr_omega⟩ =
          ⟨2 * PosRot.parEnter P_0.m ds_rt zk, by
          change 2 * PosRot.parEnter P_0.m ds_rt zk < 4 * P_e.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds_rt) hzk; rw [hm_e]; wr_omega⟩)
    (hent_fl : ∀ z (hz : z < 2 * P_0.m),
      P_e.toMap.faceLength ⟨2 * PosRot.parEnter P_0.m ds_rt z, by
        change 2 * PosRot.parEnter P_0.m ds_rt z < 4 * P_e.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds_rt) hz; rw [hm_e]; wr_omega⟩ =
      P_0.toMap.faceLength ⟨2 * z, by change 2 * z < 4 * P_0.m; wr_omega⟩)
    (hent_sameFace_iff : ∀ z₁ (hz₁ : z₁ < 2 * P_0.m) z₂ (hz₂ : z₂ < 2 * P_0.m),
      P_e.toMap.SameFace
        ⟨2 * PosRot.parEnter P_0.m ds_rt z₁, by
          change 2 * PosRot.parEnter P_0.m ds_rt z₁ < 4 * P_e.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds_rt) hz₁; rw [hm_e]; wr_omega⟩
        ⟨2 * PosRot.parEnter P_0.m ds_rt z₂, by
          change 2 * PosRot.parEnter P_0.m ds_rt z₂ < 4 * P_e.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds_rt) hz₂; rw [hm_e]; wr_omega⟩ ↔
      P_0.toMap.SameFace
        ⟨2 * z₁, by change 2 * z₁ < 4 * P_0.m; wr_omega⟩
        ⟨2 * z₂, by change 2 * z₂ < 4 * P_0.m; wr_omega⟩)
    (hMe_v : (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)).IsValid)
    (hMe_lab_eq : ∀ z : Fin P_e.toMap.F,
      (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab z =
        some (vOld (P_e.origin (z.1 / 2))))
    {f_out_e : Fin P_e.toMap.F}
    (hsf_out_e : P_e.toMap.SameFace f_out_e ⟨2 * PosRot.parEnter P_0.m ds_rt d_out, by
      change 2 * PosRot.parEnter P_0.m ds_rt d_out < 4 * P_e.m
      have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds_rt) hd_out_lt; rw [hm_e]; wr_omega⟩)
    {a b c : ℕ} {f_Te : Fin P_e.toMap.F}
    (hfTe_len : P_e.toMap.faceLength f_Te = 3)
    (hfTe_not_out : ¬ P_e.toMap.SameFace f_out_e f_Te)
    (hfTe_labs : ∀ w : Fin P_e.toMap.F, P_e.toMap.SameFace f_Te w →
      (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab w = some a ∨
      (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab w = some b ∨
      (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab w = some c)
    (hfTe_app :
      NodeMap.AppearsAround (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)) f_Te [a, b, c] ∨
      NodeMap.AppearsAround (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)) f_Te [a, c, b]) :
    ∃ z_T, ∃ (hz_T : z_T < 2 * P_0.m),
      let f_T : Fin P_0.toMap.F := ⟨2 * z_T, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_T = 3 ∧
      ¬ P_0.toMap.SameFace f_out f_T ∧
      (∀ w : Fin P_0.toMap.F, P_0.toMap.SameFace f_T w →
        vOld (P_0.origin (w.1 / 2)) = a ∨ vOld (P_0.origin (w.1 / 2)) = b ∨ vOld (P_0.origin (w.1 / 2)) = c) ∧
      ({vOld (P_0.origin z_T),
        vOld (P_0.origin ((P_0.toMap.faceStep f_T).1 / 2)),
        vOld (P_0.origin ((P_0.toMap.faceStep^[2] f_T).1 / 2))} : Finset ℕ) = {a, b, c} := by
  let ent : ∀ z, z < 2 * P_0.m → Fin P_e.toMap.F := fun z hz =>
    ⟨2 * PosRot.parEnter P_0.m ds_rt z, by
      change 2 * PosRot.parEnter P_0.m ds_rt z < 4 * P_e.m
      have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds_rt) hz; rw [hm_e]; wr_omega⟩
  have hex_even_T : ∃ d_e, ∃ (hd_e : d_e < 2 * P_e.m),
      P_e.toMap.SameFace f_Te ⟨2 * d_e, by change 2 * d_e < 4 * P_e.m; wr_omega⟩ := by
    have hd : f_Te.1 / 2 < 2 * P_e.m := by have := f_Te.2; change f_Te.1 < 4 * P_e.m at this; wr_omega
    rcases Nat.mod_two_eq_zero_or_one f_Te.1 with hm | hm
    · exact ⟨f_Te.1 / 2, hd, by
        have hEq : f_Te = ⟨2 * (f_Te.1 / 2), by change 2 * (f_Te.1 / 2) < 4 * P_e.m; wr_omega⟩ :=
          Fin.ext (by dsimp only; wr_omega)
        rw [← hEq]; exact P_e.toMap.sameFace_refl _⟩
    · exact ⟨twin (f_Te.1 / 2), twin_lt hd, by
        have hEq : f_Te = ⟨2 * (f_Te.1 / 2) + 1, by change 2 * (f_Te.1 / 2) + 1 < 4 * P_e.m; wr_omega⟩ :=
          Fin.ext (by dsimp only; wr_omega)
        have ht0 : P_e.toMap.t0 f_Te = ⟨2 * twin (f_Te.1 / 2), by
            change 2 * twin (f_Te.1 / 2) < 4 * P_e.m; have := twin_lt hd; wr_omega⟩ := by
          conv_lhs => rw [hEq]
          exact P_e.toMap_t0_odd (f_Te.1 / 2) hd
        exact ht0 ▸ P_e.toMap.sameFace_t0 f_Te⟩
  obtain ⟨d_e, hd_e_lt, hsf_Te_ev⟩ := hex_even_T
  let f_ev : Fin P_e.toMap.F := ⟨2 * d_e, by change 2 * d_e < 4 * P_e.m; wr_omega⟩
  have hfev_len : P_e.toMap.faceLength f_ev = 3 :=
    (hCle.faceLength_eq_of_sameFace hsf_Te_ev).trans hfTe_len
  have hex_pre : ∃ z_T < 2 * P_0.m, PosRot.parEnter P_0.m ds_rt z_T = d_e := by
    by_cases hlt : d_e < 2 * P_0.m
    · by_cases hmem : twin d_e ∈ ds_rt
      · exfalso
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        have hlast : ∀ j : Fin ds_rt.length, idx < j.1 → ds_rt[j] ≠ ds_rt[idx]'hidx := fun j hij hEq =>
          absurd ((List.Nodup.getElem_inj_iff hds_rt_nodup).mp hEq) (by wr_omega)
        have hdig := hDig_e ⟨idx, hidx⟩
        have hsf_dig : P_e.toMap.SameFace ⟨4 * (P_0.m + idx), by change 4 * (P_0.m + idx) < 4 * P_e.m; rw [hm_e]; wr_omega⟩ f_ev := by
          have h1 := hdig.2 hlast
          have h2 : (⟨2 * twin (ds_rt[idx]'hidx), by
              change 2 * twin (ds_rt[idx]'hidx) < 4 * P_e.m
              have := twin_lt (hds_rt_ok _ (List.getElem_mem hidx)).1; rw [hm_e]; wr_omega⟩ : Fin P_e.toMap.F) = f_ev :=
            Fin.ext (by dsimp only [f_ev]; rw [hget, twin_invol])
          exact h2 ▸ h1
        have hfl2 := (hCle.faceLength_eq_of_sameFace hsf_dig).trans hdig.1
        rw [hfev_len] at hfl2; wr_omega
      · exact ⟨d_e, hlt, (hparEnter_spec d_e hlt).2 hmem⟩
    · wr_set idx := (d_e - 2 * P_0.m) / 2
      have hidx : idx < ds_rt.length := by wr_omega
      rcases Nat.mod_two_eq_zero_or_one d_e with hm | hm
      · exfalso
        have hEq : f_ev = ⟨4 * (P_0.m + idx), by change 4 * (P_0.m + idx) < 4 * P_e.m; rw [hm_e]; wr_omega⟩ :=
          Fin.ext (by dsimp only [f_ev, idx]; wr_omega)
        have hfl2 := (hDig_e ⟨idx, hidx⟩).1
        dsimp only at hfl2
        rw [← hEq, hfev_len] at hfl2; wr_omega
      · refine ⟨twin (ds_rt[idx]'hidx), twin_lt (hds_rt_ok _ (List.getElem_mem hidx)).1, ?_⟩
        rw [(hparEnter_spec _ (twin_lt (hds_rt_ok _ (List.getElem_mem hidx)).1)).1 idx hidx (by rw [twin_invol])]
        dsimp only [idx]; wr_omega
  obtain ⟨z_T, hzT_lt, hzT_pe⟩ := hex_pre
  have hfev_eq : f_ev = ent z_T hzT_lt := Fin.ext (by dsimp only [f_ev, ent]; rw [hzT_pe])
  let f_T : Fin P_0.toMap.F := ⟨2 * z_T, by change 2 * z_T < 4 * P_0.m; wr_omega⟩
  have hfT_len : P_0.toMap.faceLength f_T = 3 := by
    have hfl := hent_fl z_T hzT_lt
    change P_e.toMap.faceLength (ent z_T hzT_lt) = P_0.toMap.faceLength f_T at hfl
    rw [← hfl, ← hfev_eq]; exact hfev_len
  refine ⟨z_T, hzT_lt, hfT_len, ?_, ?_, ?_⟩
  · intro hsf
    apply hfTe_not_out
    have h1 : P_e.toMap.SameFace (ent d_out hd_out_lt) (ent z_T hzT_lt) :=
      (hent_sameFace_iff d_out hd_out_lt z_T hzT_lt).mpr (hsf_eout.symm.trans hsf)
    exact hsf_out_e.trans (h1.trans (hfev_eq ▸ hsf_Te_ev.symm))
  · intro w hw
    have hwd : w.1 / 2 < 2 * P_0.m := by have := w.2; change w.1 < 4 * P_0.m at this; wr_omega
    have hex_ev_w : ∃ dw, ∃ (hdw : dw < 2 * P_0.m), P_0.origin dw = P_0.origin (w.1 / 2) ∧
        P_0.toMap.SameFace f_T ⟨2 * dw, by change 2 * dw < 4 * P_0.m; wr_omega⟩ := by
      rcases Nat.mod_two_eq_zero_or_one w.1 with hm | hm
      · exact ⟨w.1 / 2, hwd, rfl, by
          have hEq : w = ⟨2 * (w.1 / 2), by change 2 * (w.1 / 2) < 4 * P_0.m; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
          exact hEq ▸ hw⟩
      · have hEq : w = ⟨2 * (w.1 / 2) + 1, by change 2 * (w.1 / 2) + 1 < 4 * P_0.m; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
        refine ⟨P_0.nextDart (w.1 / 2), P_0.nextDart_lt hP0 hwd, P_0.nextDart_origin hP0 hwd, ?_⟩
        have ht1 := P_0.toMap_t1_odd hP0 (w.1 / 2) hwd
        rw [← hEq] at ht1; rw [← ht1]; exact hw.trans (P_0.toMap.sameFace_t1 w)
    obtain ⟨dw, hdw_lt, hdw_o, hdw_sf⟩ := hex_ev_w
    have hsf_e : P_e.toMap.SameFace f_Te (ent dw hdw_lt) := by
      have h1 : P_e.toMap.SameFace (ent z_T hzT_lt) (ent dw hdw_lt) :=
        (hent_sameFace_iff z_T hzT_lt dw hdw_lt).mpr hdw_sf
      rw [← hfev_eq] at h1
      exact hsf_Te_ev.trans h1
    have hlab := hfTe_labs (ent dw hdw_lt) hsf_e
    rw [hMe_lab_eq] at hlab; dsimp only [ent] at hlab
    rw [show 2 * PosRot.parEnter P_0.m ds_rt dw / 2 = PosRot.parEnter P_0.m ds_rt dw by wr_omega,
      hOld_orig dw hdw_lt, hdw_o] at hlab
    rcases hlab with h | h | h
    · exact Or.inl (Option.some.inj h)
    · exact Or.inr (Or.inl (Option.some.inj h))
    · exact Or.inr (Or.inr (Option.some.inj h))
  · have hstep_o : ∀ k : ℕ,
        vOld (P_0.origin ((P_0.toMap.faceStep^[k] f_T).1 / 2)) =
        vOld (P_e.origin ((P_e.toMap.faceStep^[k] f_ev).1 / 2)) := fun k => by
      obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k z_T hzT_lt
      rw [h1, hfev_eq, h2]; dsimp only [ent]
      rw [show 2 * zk / 2 = zk by wr_omega,
        show 2 * PosRot.parEnter P_0.m ds_rt zk / 2 = PosRot.parEnter P_0.m ds_rt zk by wr_omega,
        hOld_orig zk hzk]
    have hsub : ({vOld (P_0.origin z_T),
        vOld (P_0.origin ((P_0.toMap.faceStep f_T).1 / 2)),
        vOld (P_0.origin ((P_0.toMap.faceStep^[2] f_T).1 / 2))} : Finset ℕ) ⊆ {a, b, c} := by
      have hlab_k : ∀ k : ℕ, vOld (P_0.origin ((P_0.toMap.faceStep^[k] f_T).1 / 2)) ∈ ({a, b, c} : Finset ℕ) := fun k => by
        rw [hstep_o k]
        have hsf_k : P_e.toMap.SameFace f_Te (P_e.toMap.faceStep^[k] f_ev) :=
          hsf_Te_ev.trans (P_e.toMap.sameFace_faceStep_iterate f_ev k)
        have hl := hfTe_labs _ hsf_k
        rw [hMe_lab_eq] at hl
        rcases hl with h | h | h
        · rw [Option.some.inj h]; exact Finset.mem_insert_self _ _
        · rw [Option.some.inj h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [Option.some.inj h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have h0 := hlab_k 0
        simp only [Function.iterate_zero_apply, f_T, show 2 * z_T / 2 = z_T by wr_omega] at h0
        exact h0
      · exact hlab_k 1
      · exact hlab_k 2
    have hsup : ({a, b, c} : Finset ℕ) ⊆ {vOld (P_0.origin z_T),
        vOld (P_0.origin ((P_0.toMap.faceStep f_T).1 / 2)),
        vOld (P_0.origin ((P_0.toMap.faceStep^[2] f_T).1 / 2))} := by
      have hmem_fev : ∀ x : ℕ, (∃ w : Fin P_e.toMap.F, P_e.toMap.SameFace f_ev w ∧
            (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab w = some x) →
          ∃ k < 3, vOld (P_e.origin ((P_e.toMap.faceStep^[k] f_ev).1 / 2)) = x := by
        rintro x ⟨w, hsf_w, hlw⟩
        rcases hCle.corner_orbit_split hsf_w with ⟨ho, _⟩ | ⟨_, ho⟩
        · obtain ⟨k, hk, rfl⟩ := hCle.exists_lt_faceLength_of_sameFaceOrbit ho
          rw [hfev_len] at hk
          rw [hMe_lab_eq] at hlw
          exact ⟨k, hk, Option.some.inj hlw⟩
        · obtain ⟨k, hk, hEq⟩ := hCle.exists_lt_faceLength_of_sameFaceOrbit ho
          rw [hfev_len] at hk
          have hlw' : (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab
              (P_e.toMap.faceStep^[k] f_ev) = some x :=
            hEq.symm ▸ ((hMe_v.2.1 w).1.trans hlw)
          rw [hMe_lab_eq] at hlw'
          exact ⟨k, hk, Option.some.inj hlw'⟩
      have happ_mem : ∀ x ∈ ([a, b, c] : List ℕ), ∃ w : Fin P_e.toMap.F, P_e.toMap.SameFace f_ev w ∧
            (P_e.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab w = some x := by
        intro x hx
        rcases hfTe_app with ⟨r, hfr, pos, _, _, hlab⟩ | ⟨r, hfr, pos, _, _, hlab⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          exact ⟨P_e.toMap.faceStep^[pos ⟨i, hi⟩] r, hsf_Te_ev.symm.trans (hfr.trans (P_e.toMap.sameFace_faceStep_iterate r _)), hlab ⟨i, hi⟩⟩
        · have hx' : x ∈ ([a, c, b] : List ℕ) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
            rcases hx with rfl | rfl | rfl <;> simp
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx'
          exact ⟨P_e.toMap.faceStep^[pos ⟨i, hi⟩] r, hsf_Te_ev.symm.trans (hfr.trans (P_e.toMap.sameFace_faceStep_iterate r _)), hlab ⟨i, hi⟩⟩
      intro x hx
      have hxL : x ∈ ([a, b, c] : List ℕ) := by simpa using hx
      obtain ⟨k, hk, hxk⟩ := hmem_fev x (happ_mem x hxL)
      rw [← hstep_o k] at hxk
      interval_cases k
      · simp only [Function.iterate_zero_apply, f_T, show 2 * z_T / 2 = z_T by wr_omega] at hxk
        rw [← hxk]; exact Finset.mem_insert_self _ _
      · simp only [Function.iterate_one] at hxk
        rw [← hxk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [← hxk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact Finset.Subset.antisymm hsub hsup

/-- For every 3-terminal clique `{a, b, c} ⊆ B` of `S.graph.torso B`, `P_0` has a triangular face
bounded by an even flag `⟨2 * z_T, _⟩` off `f_out` whose three corners carry `{a, b, c}` in cyclic
order, and distinct triples bound distinct faces.

Proof: in the proof only, double every boundary cycle edge on `∂f_out` that is also an edge of
`S.graph.torso B` via `PosRot.addParallelSeq`, producing an `ExteriorDiskDrawing`; apply
`claim_8_A_triple_faces` and lift the resulting triangular face back to `P_0` (every added digon
has `faceLength = 2 ≠ 3`). -/
theorem diskTestGraph_triple_faces {S : Society} (hS : S.IsValid)
    (hΩ4 : 4 ≤ S.sites.length) {B : Finset ℕ} (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    {nB : ℕ} {vOld vNew : ℕ → ℕ}
    (hvOld_mem : ∀ i < nB, vOld i ∈ B)
    (hvNew_vOld : ∀ i < nB, vNew (vOld i) = i)
    (hvOld_vNew : ∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v)
    {P_0 : PosRot} (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed) (hχ0 : P_0.toMap.eulerChar = 2)
    (hP0_n : P_0.n = nB)
    (hP0_edge : ∀ e < P_0.m,
      (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
      ((S.graph.torso B).Adj (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2) ∨
        ConsecutiveOnSites S.sites (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2)))
    (hP0_simple : ∀ e₁ < P_0.m, ∀ e₂ < P_0.m,
      s((P_0.ends.getD e₁ (0, 0)).1, (P_0.ends.getD e₁ (0, 0)).2) =
      s((P_0.ends.getD e₂ (0, 0)).1, (P_0.ends.getD e₂ (0, 0)).2) → e₁ = e₂)
    (hP0_complete : ∀ u < nB, ∀ v < nB,
      ((S.graph.torso B).Adj (vOld u) (vOld v) ∨ ConsecutiveOnSites S.sites (vOld u) (vOld v)) →
      ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v)
    {f_out : Fin P_0.toMap.F}
    (hf_len : P_0.toMap.faceLength f_out = S.sites.length)
    (hf_lab : ∀ i : Fin S.sites.length,
      vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = S.sites[i])
    {a b c : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hab : (S.graph.torso B).Adj a b) (hbc : (S.graph.torso B).Adj b c)
    (hca : (S.graph.torso B).Adj c a) :
    ∃ z_T, ∃ (hz_T : z_T < 2 * P_0.m),
      let f_T : Fin P_0.toMap.F := ⟨2 * z_T, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_T = 3 ∧
      ¬ P_0.toMap.SameFace f_out f_T ∧
      (∀ w : Fin P_0.toMap.F, P_0.toMap.SameFace f_T w →
        vOld (P_0.origin (w.1 / 2)) = a ∨ vOld (P_0.origin (w.1 / 2)) = b ∨ vOld (P_0.origin (w.1 / 2)) = c) ∧
      ({vOld (P_0.origin z_T),
        vOld (P_0.origin ((P_0.toMap.faceStep f_T).1 / 2)),
        vOld (P_0.origin ((P_0.toMap.faceStep^[2] f_T).1 / 2))} : Finset ℕ) = {a, b, c} := by
  classical
  -- Find an EVEN flag `e_out = ⟨2 * d_out, _⟩` in the same face as `f_out`.
  have hex_even_out : ∃ d_out, ∃ (hd_out : d_out < 2 * P_0.m),
      P_0.toMap.SameFace f_out ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩ := by
    have hd : f_out.1 / 2 < 2 * P_0.m := by have := f_out.2; dsimp [PosRot.toMap] at *; wr_omega
    rcases Nat.mod_two_eq_zero_or_one f_out.1 with hm | hm
    · exact ⟨f_out.1 / 2, hd, by
        have hEq : f_out = ⟨2 * (f_out.1 / 2), by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
        rw [← hEq]; exact P_0.toMap.sameFace_refl _⟩
    · exact ⟨twin (f_out.1 / 2), twin_lt hd, by
        have hEq : f_out = ⟨2 * (f_out.1 / 2) + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
        have ht0 := P_0.toMap_t0_odd (f_out.1 / 2) hd
        rw [← hEq] at ht0; rw [← ht0]; exact P_0.toMap.sameFace_t0 _⟩
  obtain ⟨d_out, hd_out_lt, hsf_eout⟩ := hex_even_out
  let e_out : Fin P_0.toMap.F := ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
  have he_out_len : P_0.toMap.faceLength e_out = S.sites.length :=
    (hCl0.faceLength_eq_of_sameFace hsf_eout).trans hf_len
  -- Collect the `|Ω|` darts walking around `e_out`: `rimDarts k := (faceStep^[k] e_out).1 / 2`.
  have heven_iter : ∀ k : ℕ, (P_0.toMap.faceStep^[k] e_out).1 % 2 = 0 := by
    intro k; induction k with
    | zero => dsimp [e_out]; wr_omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      wr_set w := P_0.toMap.faceStep^[k] e_out
      have hwd : w.1 / 2 < 2 * P_0.m := by have := w.2; dsimp [PosRot.toMap] at *; wr_omega
      have hw_eq : w = ⟨2 * (w.1 / 2), by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hw_eq, P_0.toMap_faceStep_even hP0 _ hwd]; dsimp; wr_omega
  let rimDart : ℕ → ℕ := fun k => (P_0.toMap.faceStep^[k] e_out).1 / 2
  have hrimDart_lt : ∀ k, rimDart k < 2 * P_0.m := fun k => by
    have := (P_0.toMap.faceStep^[k] e_out).2; dsimp [PosRot.toMap, rimDart] at *; wr_omega
  have hrimDart_flag : ∀ k, P_0.toMap.faceStep^[k] e_out = ⟨2 * rimDart k, by dsimp [PosRot.toMap]; have := hrimDart_lt k; wr_omega⟩ := fun k =>
    Fin.ext (by dsimp [rimDart]; have := heven_iter k; wr_omega)
  have hrimDart_ne : ∀ k, P_0.origin (rimDart k) ≠ P_0.target (rimDart k) := fun k => by
    have he := hP0_edge (rimDart k / 2) (by have := hrimDart_lt k; wr_omega)
    unfold PosRot.target PosRot.origin twin
    rcases Nat.mod_two_eq_zero_or_one (rimDart k) with hm | hm
    · simp only [hm, ↓reduceIte, show (rimDart k + 1) % 2 = 1 by wr_omega,
        show (rimDart k + 1) / 2 = rimDart k / 2 by wr_omega, show (1 : ℕ) ≠ 0 by decide]; exact he.1
    · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (rimDart k - 1) % 2 = 0 by wr_omega,
        show (rimDart k - 1) / 2 = rimDart k / 2 by wr_omega]; exact he.1.symm
  -- Double EVERY edge of `e_out` (using `ds_rim := (List.range |Ω|).map (fun k => twin (rimDart k))`)!
  -- Every boundary cycle edge gets a fresh parallel copy along `e_out` (so ALL original edges of
  -- `P_0` become
  -- non-boundary cycle edges of `P_ext := P_0.addParallelSeq ds_rim`, and ALL edges of `∂e_out'`
  -- are fresh!).
  let ds_rim : List ℕ := (List.range S.sites.length).map fun k => twin (rimDart k)
  have hds_ok : ∀ d ∈ ds_rim, d < 2 * P_0.m ∧ P_0.origin d ≠ P_0.target d := by
    intro d hd
    simp only [ds_rim, List.mem_map, List.mem_range] at hd
    obtain ⟨k, _, rfl⟩ := hd
    refine ⟨twin_lt (hrimDart_lt k), ?_⟩
    unfold PosRot.target; rw [twin_invol]; exact (hrimDart_ne k).symm
  -- Also `rimDart k` for `k < |Ω|` are pairwise distinct (in fact on pairwise distinct edges, since `|Ω| ≥ 4` and `Ω.Nodup`!).
  have hrim_nodup_edge : ∀ k₁ k₂ : Fin S.sites.length, k₁ ≠ k₂ → rimDart k₁ / 2 ≠ rimDart k₂ / 2 := by
    -- The `|Ω|` corners of `e_out` have pairwise distinct vertices (same labels as `f_out`!),
    -- so `rimDart k₁ = rimDart k₂` is impossible, and `rimDart k₁ = twin (rimDart k₂)` would mean
    -- `origin (rimDart k₁) = origin (rimDart (k₂ + 1))` and `origin (rimDart (k₁ + 1)) = origin (rimDart k₂)`,
    -- impossible since `|Ω| ≥ 4`!
    have hlab_eout_inj : ∀ i j : Fin S.sites.length,
        P_0.origin (rimDart i.1) = P_0.origin (rimDart j.1) → i = j := by
      -- Map corners of `e_out` to corners of `f_out` via `sameFace_iff_orbits`!
      rcases (hCl0.sameFace_iff_orbits).mp hsf_eout with ⟨shift, hshift⟩ | ⟨shift, hshift⟩
      · intro i j hEq
        have hstep : ∀ k : Fin S.sites.length,
            P_0.toMap.faceStep^[k.1] e_out =
            P_0.toMap.faceStep^[(shift + k.1) % S.sites.length] f_out := fun k => by
          dsimp only [e_out]
          rw [← hshift, ← Function.iterate_add_apply, add_comm k.1 shift,
            ← P_0.toMap.faceStep_iterate_mod_faceLength f_out (shift + k.1), hf_len]
        have hi := hf_lab ⟨(shift + i.1) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
        have hj := hf_lab ⟨(shift + j.1) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
        rw [← hstep i] at hi; rw [← hstep j] at hj
        have hsites := hi.symm.trans ((congrArg vOld hEq).trans hj)
        have hmod := (List.Nodup.getElem_inj_iff hS.2.1).mp hsites
        have hdi : shift % S.sites.length + i.1 < 2 * S.sites.length := by have := Nat.mod_lt shift (by wr_omega : 0 < S.sites.length); wr_omega
        have hdj : shift % S.sites.length + j.1 < 2 * S.sites.length := by have := Nat.mod_lt shift (by wr_omega : 0 < S.sites.length); wr_omega
        have hmod' : (shift % S.sites.length + i.1) % S.sites.length = (shift % S.sites.length + j.1) % S.sites.length := by
          simpa [Nat.add_mod] using hmod
        wr_set s0 := shift % S.sites.length
        by_cases h1 : s0 + i.1 < S.sites.length <;> by_cases h2 : s0 + j.1 < S.sites.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'; exact Fin.ext (by wr_omega)
        · have hs2 : s0 + j.1 = (s0 + j.1 - S.sites.length) + S.sites.length := by wr_omega
          rw [Nat.mod_eq_of_lt h1, hs2, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hmod'; wr_omega
        · have hs1 : s0 + i.1 = (s0 + i.1 - S.sites.length) + S.sites.length := by wr_omega
          rw [hs1, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega), Nat.mod_eq_of_lt h2] at hmod'; wr_omega
        · have hs1 : s0 + i.1 = (s0 + i.1 - S.sites.length) + S.sites.length := by wr_omega
          have hs2 : s0 + j.1 = (s0 + j.1 - S.sites.length) + S.sites.length := by wr_omega
          rw [hs1, hs2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega),
            Nat.mod_eq_of_lt (by wr_omega)] at hmod'; exact Fin.ext (by wr_omega)
      · -- `e_out` is on the `t1`-reversed orbit of `f_out`!
        obtain ⟨hrev_sf, hrev_len, hrev_sv⟩ := PosRot.faceStep_t1_reverse hCl0 f_out
        have hsf_t1 : P_0.toMap.SameFaceOrbit (P_0.toMap.t1 f_out) e_out := by
          have h1 : P_0.toMap.SameFaceOrbit (P_0.toMap.t0 f_out) (P_0.toMap.t1 f_out) :=
            hCl0.sameFaceOrbit_t0_t1 f_out
          exact Map.sameFaceOrbit_trans (hCl0.sameFaceOrbit_symm h1) ⟨shift, hshift⟩
        obtain ⟨sh, hsh⟩ := hsf_t1
        intro i j hEq
        have horg_k : ∀ k : Fin S.sites.length,
            vOld (P_0.origin (rimDart k.1)) =
            S.sites[(S.sites.length - (sh + k.1) % S.sites.length) % S.sites.length]'(Nat.mod_lt _ (by wr_omega)) := by
          intro k
          have hstep : P_0.toMap.faceStep^[k.1] e_out =
              P_0.toMap.faceStep^[(sh + k.1) % S.sites.length] (P_0.toMap.t1 f_out) := by
            rw [← hsh, ← Function.iterate_add_apply, add_comm k.1 sh,
              ← P_0.toMap.faceStep_iterate_mod_faceLength (P_0.toMap.t1 f_out) (sh + k.1), hrev_len, hf_len]
          have hsv := hrev_sv ((sh + k.1) % S.sites.length) (by rw [hf_len]; exact Nat.mod_lt _ (by wr_omega))
          rw [hf_len] at hsv
          have hor := (P_0.sameVertex_toMap_iff hP0).mp (hstep ▸ hsv)
          rw [show rimDart k.1 = (P_0.toMap.faceStep^[k.1] e_out).1 / 2 from rfl, hor]
          exact hf_lab ⟨_, Nat.mod_lt _ (by wr_omega)⟩
        have hsites := (horg_k i).symm.trans ((congrArg vOld hEq).trans (horg_k j))
        have hmod := (List.Nodup.getElem_inj_iff hS.2.1).mp hsites
        have hneg_inj : ∀ {L a1 a2 : ℕ}, 0 < L → a1 < L → a2 < L →
            (L - a1) % L = (L - a2) % L → a1 = a2 := by
          intro L a1 a2 hLp h1 h2 hm
          by_cases ha1 : a1 = 0 <;> by_cases ha2 : a2 = 0
          · wr_omega
          · rw [ha1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by wr_omega : L - a2 < L)] at hm; wr_omega
          · rw [ha2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by wr_omega : L - a1 < L)] at hm; wr_omega
          · rw [Nat.mod_eq_of_lt (by wr_omega : L - a1 < L), Nat.mod_eq_of_lt (by wr_omega : L - a2 < L)] at hm; wr_omega
        have ha_eq : (sh + i.1) % S.sites.length = (sh + j.1) % S.sites.length :=
          hneg_inj (by wr_omega) (Nat.mod_lt _ (by wr_omega)) (Nat.mod_lt _ (by wr_omega)) hmod
        have hadd_inj : ∀ {L s x y : ℕ}, 0 < L → x < L → y < L →
            (s + x) % L = (s + y) % L → x = y := by
          intro L s x y hLp hx hy hm
          have hm' : (s % L + x) % L = (s % L + y) % L := by simpa [Nat.add_mod] using hm
          have hs : s % L < L := Nat.mod_lt _ hLp
          generalize s % L = s0 at hm' hs
          by_cases h1 : s0 + x < L <;> by_cases h2 : s0 + y < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm'; wr_omega
          · have hy' : s0 + y = (s0 + y - L) + L := by wr_omega
            rw [Nat.mod_eq_of_lt h1, hy', Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hm'; wr_omega
          · have hx' : s0 + x = (s0 + x - L) + L := by wr_omega
            rw [hx', Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega), Nat.mod_eq_of_lt h2] at hm'; wr_omega
          · have hx' : s0 + x = (s0 + x - L) + L := by wr_omega
            have hy' : s0 + y = (s0 + y - L) + L := by wr_omega
            rw [hx', hy', Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega),
              Nat.mod_eq_of_lt (by wr_omega)] at hm'; wr_omega
        exact Fin.ext (hadd_inj (by wr_omega) i.2 j.2 ha_eq)
    intro k₁ k₂ hne hdiv
    have htarg : ∀ k : Fin S.sites.length,
        P_0.target (rimDart k.1) = P_0.origin (rimDart ((k.1 + 1) % S.sites.length)) := fun k => by
      have h1 := P_0.toMap_faceStep_even hP0 (rimDart k.1) (hrimDart_lt k.1)
      have h2 : P_0.toMap.faceStep (P_0.toMap.faceStep^[k.1] e_out) =
          P_0.toMap.faceStep^[(k.1 + 1) % S.sites.length] e_out := by
        rw [← Function.iterate_succ_apply' P_0.toMap.faceStep k.1 e_out,
          ← P_0.toMap.faceStep_iterate_mod_faceLength e_out (k.1 + 1), he_out_len]
      rw [hrimDart_flag k.1, h1] at h2
      have hnext_eq : P_0.nextDart (twin (rimDart k.1)) = rimDart ((k.1 + 1) % S.sites.length) := by
        have := congrArg Fin.val h2; dsimp [rimDart] at this ⊢; wr_omega
      rw [← hnext_eq]; exact (P_0.nextDart_origin hP0 (twin_lt (hrimDart_lt k.1))).symm
    rcases (show rimDart k₁.1 = rimDart k₂.1 ∨ rimDart k₁.1 = twin (rimDart k₂.1) by
        unfold twin; split_ifs <;> wr_omega) with h | h
    · exact hne (hlab_eout_inj k₁ k₂ (congrArg P_0.origin h))
    · have h1 := hlab_eout_inj k₁ ⟨(k₂.1 + 1) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
        (by rw [h]; exact htarg k₂)
      have h2 := hlab_eout_inj k₂ ⟨(k₁.1 + 1) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
        (by rw [← htarg k₁, h]; unfold PosRot.target; rw [twin_invol])
      have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
      by_cases hlt1 : k₁.1 + 1 < S.sites.length <;> by_cases hlt2 : k₂.1 + 1 < S.sites.length
      · rw [Nat.mod_eq_of_lt hlt2] at hv1; rw [Nat.mod_eq_of_lt hlt1] at hv2; wr_omega
      · have hk2 : k₂.1 + 1 = S.sites.length := by wr_omega
        rw [hk2, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt hlt1] at hv2; wr_omega
      · have hk1 : k₁.1 + 1 = S.sites.length := by wr_omega
        rw [Nat.mod_eq_of_lt hlt2] at hv1; rw [hk1, Nat.mod_self] at hv2; wr_omega
      · have hk1 : k₁.1 + 1 = S.sites.length := by wr_omega
        have hk2 : k₂.1 + 1 = S.sites.length := by wr_omega
        rw [hk2, Nat.mod_self] at hv1; rw [hk1, Nat.mod_self] at hv2; wr_omega
  -- Apply `P_0.addParallelSeq ds_rim` → `P_ext`.
  wr_set P_ext := P_0.addParallelSeq ds_rim
  obtain ⟨hPext, hClext, hχext, hn_ext, hm_ext, hends_ext, horig_ext, _⟩ :=
    P_0.addParallelSeq_basic hP0 hCl0 ds_rim hds_ok
  obtain ⟨hDig_ext, _, hOld_ext⟩ := P_0.addParallelSeq_faces hP0 hCl0 ds_rim hds_ok
  have hds_len : ds_rim.length = S.sites.length := by simp [ds_rim]
  let ds_rt : List ℕ := ds_rim.filter fun d =>
    decide ((S.graph.torso B).Adj (vOld (P_0.origin d)) (vOld (P_0.target d)))
  have hds_rt_ok : ∀ d ∈ ds_rt, d < 2 * P_0.m ∧ P_0.origin d ≠ P_0.target d := fun d hd =>
    hds_ok d (List.mem_of_mem_filter hd)
  wr_set P_e := P_0.addParallelSeq ds_rt
  obtain ⟨hPe, hCle, hχe, hn_e, hm_e, hends_e, horig_e, _⟩ :=
    P_0.addParallelSeq_basic hP0 hCl0 ds_rt hds_rt_ok
  obtain ⟨hDig_e, _, hOld_e⟩ := P_0.addParallelSeq_faces hP0 hCl0 ds_rt hds_rt_ok
  let ent : ∀ z < 2 * P_0.m, Fin P_e.toMap.F := fun z hz =>
    ⟨2 * PosRot.parEnter P_0.m ds_rt z, by
      dsimp [PosRot.toMap]; rw [hm_e]; have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds_rt) hz; wr_omega⟩
  have hent_iter : ∀ k z (hz : z < 2 * P_0.m),
      ∃ z_k, ∃ (hzk : z_k < 2 * P_0.m),
        P_0.toMap.faceStep^[k] ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ = ⟨2 * z_k, by dsimp [PosRot.toMap]; wr_omega⟩ ∧
        P_e.toMap.faceStep^[k] (ent z hz) = ent z_k hzk := by
    intro k; induction k with
    | zero => intro z hz; exact ⟨z, hz, rfl, rfl⟩
    | succ k ih =>
      intro z hz
      obtain ⟨zk, hzk, h1, h2⟩ := ih z hz
      refine ⟨P_0.nextDart (twin zk), P_0.nextDart_lt hP0 (twin_lt hzk), ?_, ?_⟩
      · rw [Function.iterate_succ_apply', h1, P_0.toMap_faceStep_even hP0 zk hzk]
      · rw [Function.iterate_succ_apply', h2]; exact (hOld_e zk hzk).2.1
  have hent_inj : ∀ z₁ (hz₁ : z₁ < 2 * P_0.m) z₂ (hz₂ : z₂ < 2 * P_0.m),
      ent z₁ hz₁ = ent z₂ hz₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hpe : PosRot.parEnter P_0.m ds_rt z₁ = PosRot.parEnter P_0.m ds_rt z₂ := by
      have := congrArg Fin.val hEq; dsimp [ent] at this; wr_omega
    have hinv : ∀ (l : List ℕ) (a b : ℕ), a < 2 * P_0.m → b < 2 * P_0.m →
        PosRot.parEnter P_0.m l a = PosRot.parEnter P_0.m l b → a = b := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro a b _ _ h; exact h
      | append_singleton l d0 ihl =>
        intro a b ha hb h
        rw [PosRot.parEnter_concat, PosRot.parEnter_concat] at h
        have hlt_a := PosRot.parEnter_lt (m0 := P_0.m) (ds := l) ha
        have hlt_b := PosRot.parEnter_lt (m0 := P_0.m) (ds := l) hb
        split_ifs at h with h1 h2
        · exact ihl a b ha hb (h1.trans h2.symm)
        · wr_omega
        · wr_omega
        · exact ihl a b ha hb h
    exact hinv ds_rt z₁ z₂ hz₁ hz₂ hpe
  have hent_fl : ∀ z (hz : z < 2 * P_0.m),
      P_e.toMap.faceLength (ent z hz) = P_0.toMap.faceLength ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ := by
    intro z hz
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k z hz
    change P_e.toMap.faceStep^[k] (ent z hz) = ent z hz ↔ P_0.toMap.faceStep^[k] ⟨2 * z, _⟩ = ⟨2 * z, _⟩
    rw [h1, h2]
    constructor
    · intro h; exact Fin.ext (by have := hent_inj _ hzk _ hz h; dsimp only; wr_omega)
    · intro h; have hzEq : zk = z := by have := congrArg Fin.val h; dsimp at this; wr_omega
      subst hzEq; rfl
  -- `ent` preserves `SameFace` (for even flags) and every `fDig i` has `faceLength = 2`.
  have hent_sameFace_iff : ∀ z₁ (hz₁ : z₁ < 2 * P_0.m) z₂ (hz₂ : z₂ < 2 * P_0.m),
      P_e.toMap.SameFace (ent z₁ hz₁) (ent z₂ hz₂) ↔
      P_0.toMap.SameFace ⟨2 * z₁, by dsimp [PosRot.toMap]; wr_omega⟩ ⟨2 * z₂, by dsimp [PosRot.toMap]; wr_omega⟩ := by
    have hodd_step : ∀ (Q : PosRot) (hQ : Q.IsValid) (w : Fin Q.toMap.F),
        w.1 % 2 = 1 → (Q.toMap.faceStep w).1 % 2 = 1 := by
      intro Q hQ w hw
      have hltw : w.1 / 2 < 2 * Q.m := by have := w.2; dsimp [PosRot.toMap] at *; wr_omega
      have hw' : w = ⟨2 * (w.1 / 2) + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      have ht0w : Q.toMap.t0 w = ⟨2 * twin (w.1 / 2), by dsimp [PosRot.toMap]; have := twin_lt hltw; wr_omega⟩ := by
        conv_lhs => rw [hw']; exact Q.toMap_t0_odd _ hltw
      change (Q.toMap.t1 (Q.toMap.t0 w)).1 % 2 = 1
      rw [ht0w, Q.toMap_t1_even hQ _ (twin_lt hltw)]; dsimp only; wr_omega
    have hodd_iter : ∀ (Q : PosRot) (hQ : Q.IsValid) (z : Fin Q.toMap.F), z.1 % 2 = 0 →
        ∀ k, (Q.toMap.faceStep^[k] (Q.toMap.t0 z)).1 % 2 = 1 := by
      intro Q hQ z hz k
      induction k with
      | zero => dsimp [PosRot.toMap]; wr_omega
      | succ k ihk => rw [Function.iterate_succ_apply']; exact hodd_step Q hQ _ ihk
    intro z₁ hz₁ z₂ hz₂
    constructor
    · intro hsf
      rcases (hCle.sameFace_iff_orbits).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k z₁ hz₁
        rw [h2] at hk
        have hzEq := hent_inj _ hzk _ hz₂ hk
        subst hzEq; rw [← h1]; exact P_0.toMap.sameFace_faceStep_iterate _ k
      · have hmod := hodd_iter P_e hPe (ent z₁ hz₁) (by dsimp [ent]; wr_omega) k
        rw [hk] at hmod; dsimp [ent] at hmod; wr_omega
    · intro hsf
      rcases (hCl0.sameFace_iff_orbits).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k z₁ hz₁
        rw [h1] at hk
        have hzEq : zk = z₂ := by have := congrArg Fin.val hk; dsimp at this; wr_omega
        subst hzEq; rw [← h2]; exact P_e.toMap.sameFace_faceStep_iterate _ k
      · have hmod := hodd_iter P_0 hP0 ⟨2 * z₁, by dsimp [PosRot.toMap]; wr_omega⟩ (by dsimp only; wr_omega) k
        rw [hk] at hmod; dsimp at hmod; wr_omega
  -- Construct `M_e := P_e.toNodeMap vlab` and locate `f_out_e` carrying `S.sites` in forward order!
  let vlab : ℕ → Option ℕ := fun u => if u < nB then some (vOld u) else none
  let M_e : NodeMap := P_e.toNodeMap vlab
  have hMe_v : M_e.IsValid := P_e.toNodeMap_isValid hPe hCle fun u hu v hv x hx hy => by
    have hu' : u < nB := by rw [← hP0_n, ← hn_e]; exact hu
    have hv' : v < nB := by rw [← hP0_n, ← hn_e]; exact hv
    simp only [vlab, hu', hv', ↓reduceIte, Option.some.injEq] at hx hy
    rw [← hvNew_vOld u hu', ← hvNew_vOld v hv', hx, hy]
  have hMe_lab_sv : ∀ {x y : Fin P_e.toMap.F}, P_e.toMap.SameVertex x y → M_e.lab x = M_e.lab y := by
    intro x y h
    exact congrArg (Quot.lift M_e.lab fun a b hab => by
      rcases hab with rfl | rfl
      · exact (hMe_v.2.1 a).1.symm
      · exact (hMe_v.2.1 a).2.symm) h
  have hMe_lab_eq : ∀ z : Fin M_e.F, M_e.lab z = some (vOld (P_e.origin (z.1 / 2))) := fun z => by
    have hzd : z.1 / 2 < 2 * P_e.m := by have := z.2; dsimp [M_e, PosRot.toNodeMap, PosRot.toMap] at *; wr_omega
    have ho_lt : P_e.origin (z.1 / 2) < nB := by rw [← hP0_n, ← hn_e]; exact P_e.origin_lt hPe hzd
    simp [M_e, PosRot.toNodeMap, vlab, ho_lt]
  have hf_out_e_ex : ∃ f_out_e : Fin M_e.F,
      M_e.toMap.SameFace f_out_e (ent d_out hd_out_lt) ∧
      M_e.faceLength f_out_e = S.sites.length ∧
      ∀ i : Fin S.sites.length, M_e.lab (M_e.faceStep^[i.1] f_out_e) = some S.sites[i] := by
    have hd_f0 : f_out.1 / 2 < 2 * P_0.m := by have := f_out.2; dsimp [PosRot.toMap] at *; wr_omega
    rcases Nat.mod_two_eq_zero_or_one f_out.1 with hm | hm
    · -- `f_out` is even (`f_out = ⟨2 * (f_out.1 / 2)⟩`)!
      have hfeq : f_out = ⟨2 * (f_out.1 / 2), by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      refine ⟨ent (f_out.1 / 2) hd_f0, ?_, ?_, ?_⟩
      · exact (hent_sameFace_iff _ hd_f0 _ hd_out_lt).mpr (hfeq ▸ hsf_eout)
      · exact (hent_fl _ hd_f0).trans (hfeq ▸ hf_len)
      · intro i
        obtain ⟨zk, hzk, h1, h2⟩ := hent_iter i.1 (f_out.1 / 2) hd_f0
        change M_e.lab (P_e.toMap.faceStep^[i.1] (ent (f_out.1 / 2) hd_f0)) = _
        rw [h2, hMe_lab_eq (ent zk hzk)]; dsimp only [ent]
        rw [show 2 * PosRot.parEnter P_0.m ds_rt zk / 2 = PosRot.parEnter P_0.m ds_rt zk by wr_omega,
          (hOld_e zk hzk).1]
        have h1' : (P_0.toMap.faceStep^[i.1] f_out).1 / 2 = zk := by
          rw [hfeq, h1]; dsimp; wr_omega
        rw [← h1', hf_lab i]
    · -- `f_out` is odd! Take `f_rev := M_e.toMap.t1 (ent (P_0.toMap.t1 f_out).1 / 2)`!
      obtain ⟨hrev_sf, hrev_len, hrev_sv⟩ := PosRot.faceStep_t1_reverse hCl0 f_out
      have ht1_even : (P_0.toMap.t1 f_out).1 % 2 = 0 := by
        have hfeq : f_out = ⟨2 * (f_out.1 / 2) + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
        rw [hfeq, P_0.toMap_t1_odd hP0 _ hd_f0]; dsimp; wr_omega
      wr_set dt1 := (P_0.toMap.t1 f_out).1 / 2
      have hdt1_lt : dt1 < 2 * P_0.m := by have := (P_0.toMap.t1 f_out).2; dsimp [PosRot.toMap, dt1] at *; wr_omega
      have ht1_eq : P_0.toMap.t1 f_out = ⟨2 * dt1, by dsimp [PosRot.toMap]; wr_omega⟩ :=
        Fin.ext (by dsimp [dt1]; wr_omega)
      obtain ⟨hrev_e_sf, hrev_e_len, hrev_e_sv⟩ := PosRot.faceStep_t1_reverse hCle (ent dt1 hdt1_lt)
      have hfl_ent : P_e.toMap.faceLength (ent dt1 hdt1_lt) = S.sites.length :=
        (hent_fl dt1 hdt1_lt).trans (ht1_eq ▸ hrev_len.trans hf_len)
      refine ⟨M_e.toMap.t1 (ent dt1 hdt1_lt), ?_, hrev_e_len.trans hfl_ent, ?_⟩
      · exact hrev_e_sf.symm.trans ((hent_sameFace_iff dt1 hdt1_lt d_out hd_out_lt).mpr
          (ht1_eq ▸ hrev_sf.symm.trans hsf_eout))
      · intro i
        have hsv_e := hrev_e_sv i.1 (by rw [hfl_ent]; exact i.2)
        rw [hfl_ent] at hsv_e
        wr_set j := (S.sites.length - i.1) % S.sites.length
        have hj : j < S.sites.length := Nat.mod_lt _ (by wr_omega)
        change M_e.lab (P_e.toMap.faceStep^[i.1] (P_e.toMap.t1 (ent dt1 hdt1_lt))) = _
        rw [hMe_lab_sv hsv_e]
        obtain ⟨zk, hzk, h1, h2⟩ := hent_iter j dt1 hdt1_lt
        rw [h2, hMe_lab_eq (ent zk hzk)]; dsimp only [ent]
        rw [show 2 * PosRot.parEnter P_0.m ds_rt zk / 2 = PosRot.parEnter P_0.m ds_rt zk by wr_omega,
          (hOld_e zk hzk).1]
        have hsv0 := hrev_sv j (by rw [hf_len]; exact hj)
        rw [hf_len, ht1_eq, h1] at hsv0
        have hor0 := (P_0.sameVertex_toMap_iff hP0).mp hsv0
        rw [show 2 * zk / 2 = zk by wr_omega] at hor0
        rw [hor0]
        have hback : (S.sites.length - j) % S.sites.length = i.1 := by
          dsimp [j]
          by_cases hi0 : i.1 = 0
          · simp [hi0]
          · rw [Nat.mod_eq_of_lt (by wr_omega : S.sites.length - i.1 < S.sites.length),
              show S.sites.length - (S.sites.length - i.1) = i.1 by wr_omega, Nat.mod_eq_of_lt i.2]
        have := hf_lab ⟨(S.sites.length - j) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
        exact congrArg some (by simpa only [hback, Fin.getElem_fin] using this)
  obtain ⟨f_out_e, hsf_out_e, hf_out_e_len, hf_out_e_lab⟩ := hf_out_e_ex
  -- Helper: characterize which edges of `P_e` are on `∂f_out_e`!
  -- Every flag on `f_out_e` shares an edge with `ent (rimDart k)` for some `k < |Ω|`.
  have hrim_edge_e : ∀ z : Fin M_e.F,
      (∃ i : Fin S.sites.length, M_e.SameEdge z (M_e.faceStep^[i.1] f_out_e)) ↔
      ∃ k : Fin S.sites.length, z.1 / 4 = PosRot.parEnter P_0.m ds_rt (rimDart k.1) / 2 := by
    intro z
    constructor
    · rintro ⟨i, hse⟩
      have hsf_i : M_e.toMap.SameFace (ent d_out hd_out_lt) (M_e.faceStep^[i.1] f_out_e) :=
        hsf_out_e.symm.trans (M_e.toMap.sameFace_faceStep_iterate f_out_e i.1)
      -- Every flag in `SameFace (ent d_out)` shares an edge with `faceStep^[k] (ent d_out)` for some `k < |Ω|`.
      have hfl_d : P_e.toMap.faceLength (ent d_out hd_out_lt) = S.sites.length :=
        (hent_fl d_out hd_out_lt).trans he_out_len
      rcases (hCle.sameFace_iff_orbits).mp hsf_i with ⟨k0, hk0⟩ | ⟨k0, hk0⟩
      · wr_set k := k0 % S.sites.length
        have hk : k < S.sites.length := Nat.mod_lt _ (by wr_omega)
        have hk_eq : P_e.toMap.faceStep^[k] (ent d_out hd_out_lt) = M_e.faceStep^[i.1] f_out_e := by
          rw [show k = k0 % P_e.toMap.faceLength (ent d_out hd_out_lt) by rw [hfl_d],
            P_e.toMap.faceStep_iterate_mod_faceLength]; exact hk0
        obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k d_out hd_out_lt
        have hzk_eq : zk = rimDart k := by have := congrArg Fin.val h1; dsimp [rimDart, e_out] at this ⊢; wr_omega
        rw [h2] at hk_eq
        refine ⟨⟨k, hk⟩, ?_⟩
        rw [← hk_eq] at hse
        have := (P_e.sameEdge_toMap_iff (x := z) (y := ent zk hzk)).mp hse
        rw [this]; dsimp [ent]; rw [hzk_eq]; wr_omega
      · obtain ⟨k0', hk0'⟩ := hCle.sameFaceOrbit_t0_iff.mp ⟨k0, hk0⟩
        wr_set k := k0' % S.sites.length
        have hk : k < S.sites.length := Nat.mod_lt _ (by wr_omega)
        have hk_eq : P_e.toMap.faceStep^[k] (ent d_out hd_out_lt) = M_e.toMap.t0 (M_e.faceStep^[i.1] f_out_e) := by
          rw [show k = k0' % P_e.toMap.faceLength (ent d_out hd_out_lt) by rw [hfl_d],
            P_e.toMap.faceStep_iterate_mod_faceLength]; exact hk0'
        obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k d_out hd_out_lt
        have hzk_eq : zk = rimDart k := by have := congrArg Fin.val h1; dsimp [rimDart, e_out] at this ⊢; wr_omega
        rw [h2] at hk_eq
        refine ⟨⟨k, hk⟩, ?_⟩
        have hse' : M_e.SameEdge z (ent zk hzk) := by
          have := hse.trans (M_e.toMap.sameEdge_t0 _)
          rwa [← hk_eq] at this
        have := (P_e.sameEdge_toMap_iff (x := z) (y := ent zk hzk)).mp hse'
        rw [this]; dsimp [ent]; rw [hzk_eq]; wr_omega
    · rintro ⟨k, hdiv⟩
      obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k.1 d_out hd_out_lt
      have hzk_eq : zk = rimDart k.1 := by have := congrArg Fin.val h1; dsimp [rimDart, e_out] at this ⊢; wr_omega
      have hse_k : M_e.SameEdge z (P_e.toMap.faceStep^[k.1] (ent d_out hd_out_lt)) := by
        rw [h2]
        exact (P_e.sameEdge_toMap_iff (x := z) (y := ent zk hzk)).mpr (by dsimp [ent]; rw [hzk_eq]; wr_omega)
      have hsf_k : M_e.SameFace f_out_e (P_e.toMap.faceStep^[k.1] (ent d_out hd_out_lt)) :=
        hsf_out_e.trans (M_e.toMap.sameFace_faceStep_iterate _ k.1)
      rcases (hCle.sameFace_iff_orbits).mp hsf_k with ⟨i0, hi0⟩ | ⟨i0, hi0⟩
      · wr_set i := i0 % S.sites.length
        have hi : i < S.sites.length := Nat.mod_lt _ (by wr_omega)
        have hi_eq : M_e.faceStep^[i] f_out_e = P_e.toMap.faceStep^[k.1] (ent d_out hd_out_lt) := by
          rw [show i = i0 % M_e.toMap.faceLength f_out_e by rw [hf_out_e_len],
            M_e.toMap.faceStep_iterate_mod_faceLength]; exact hi0
        exact ⟨⟨i, hi⟩, hi_eq ▸ hse_k⟩
      · obtain ⟨i0', hi0'⟩ := hCle.sameFaceOrbit_t0_iff.mp ⟨i0, hi0⟩
        wr_set i := i0' % S.sites.length
        have hi : i < S.sites.length := Nat.mod_lt _ (by wr_omega)
        have hi_eq : M_e.faceStep^[i] f_out_e = M_e.toMap.t0 (P_e.toMap.faceStep^[k.1] (ent d_out hd_out_lt)) := by
          rw [show i = i0' % M_e.toMap.faceLength f_out_e by rw [hf_out_e_len],
            M_e.toMap.faceStep_iterate_mod_faceLength]; exact hi0'
        exact ⟨⟨i, hi⟩, by rw [hi_eq]; exact hse_k.trans (M_e.toMap.sameEdge_t0 _)⟩
  -- Key property of `parEnter P_0.m ds_rt`:
  -- For every `z < 2 * P_0.m`, if `twin z ∈ ds_rt` (at unique index `idx`), then `parEnter z = 2 * (P_0.m + idx) + 1`,
  -- otherwise `parEnter z = z`!
  have hds_rt_nodup : ds_rt.Nodup := by
    have hnd_rim : ds_rim.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro k₁ hk₁ k₂ hk₂ htw
      have hr : rimDart k₁ = rimDart k₂ := by rw [← twin_invol (rimDart k₁), htw, twin_invol]
      by_contra hne
      exact hrim_nodup_edge ⟨k₁, List.mem_range.mp hk₁⟩ ⟨k₂, List.mem_range.mp hk₂⟩
        (fun h => hne (congrArg Fin.val h)) (congrArg (· / 2) hr)
    exact hnd_rim.filter _
  have hparEnter_spec : ∀ z < 2 * P_0.m,
      (∀ idx (hidx : idx < ds_rt.length), ds_rt[idx]'hidx = twin z →
        PosRot.parEnter P_0.m ds_rt z = 2 * (P_0.m + idx) + 1) ∧
      (twin z ∉ ds_rt → PosRot.parEnter P_0.m ds_rt z = z) := by
    have haux : ∀ (l : List ℕ), l.Nodup → (∀ d ∈ l, d < 2 * P_0.m) → ∀ z < 2 * P_0.m,
        (∀ idx (hidx : idx < l.length), l[idx]'hidx = twin z →
          PosRot.parEnter P_0.m l z = 2 * (P_0.m + idx) + 1) ∧
        (twin z ∉ l → PosRot.parEnter P_0.m l z = z) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _ _ z _; exact ⟨fun _ h => by simp at h, fun _ => rfl⟩
      | append_singleton l d0 ihl =>
        intro hnd hlt z hz
        have hnd_l : l.Nodup := (List.nodup_append.mp hnd).1
        have hd0_nmem : d0 ∉ l := fun hm => (List.nodup_append.mp hnd).2.2 d0 hm d0 List.mem_cons_self rfl
        have hlt_l : ∀ d ∈ l, d < 2 * P_0.m := fun d hd => hlt d (List.mem_append_left _ hd)
        obtain ⟨h1, h2⟩ := ihl hnd_l hlt_l z hz
        constructor
        · intro idx hidx hget
          rw [PosRot.parEnter_concat]
          by_cases hlt_i : idx < l.length
          · rw [List.getElem_append_left hlt_i] at hget
            have hpe := h1 idx hlt_i hget
            have hne_tw : 2 * (P_0.m + idx) + 1 ≠ twin d0 := by
              have := twin_lt (hlt d0 (List.mem_append_right _ (List.mem_singleton_self d0))); wr_omega
            rw [hpe]; simp [hne_tw]
          · have hi_eq : idx = l.length := by simp at hidx; wr_omega
            subst hi_eq
            have hget' : (l ++ [d0])[l.length]'(by simp) = d0 := by
              rw [List.getElem_append_right (le_refl _)]; simp
            rw [hget'] at hget
            have hnm : twin z ∉ l := hget ▸ hd0_nmem
            rw [h2 hnm]
            have hz_eq : z = twin d0 := by rw [hget, twin_invol]
            simp [hz_eq]
        · intro hnm
          rw [PosRot.parEnter_concat]
          have hnm_l : twin z ∉ l := fun h => hnm (List.mem_append_left _ h)
          have hne_d0 : z ≠ twin d0 := fun h => hnm (List.mem_append_right _ (by simp [h, twin_invol]))
          rw [h2 hnm_l]; simp [hne_d0]
    exact haux ds_rt hds_rt_nodup (fun d hd => (hds_rt_ok d hd).1)
  -- Consequently, the NON-Boundary Cycle edges of `M_e` are PRECISELY the old edges `e < P_0.m`
  -- whose endpoints
  -- are adjacent in `S.graph.torso B`!
  have hnonRim_iff : ∀ z : Fin M_e.F,
      (∀ i : Fin S.sites.length, ¬ M_e.SameEdge z (M_e.faceStep^[i.1] f_out_e)) ↔
      z.1 / 4 < P_0.m ∧
        (S.graph.torso B).Adj (vOld (P_0.ends.getD (z.1 / 4) (0, 0)).1) (vOld (P_0.ends.getD (z.1 / 4) (0, 0)).2) := by
    intro z
    rw [show (∀ i : Fin S.sites.length, ¬ M_e.SameEdge z (M_e.faceStep^[i.1] f_out_e)) ↔
        ¬ (∃ i : Fin S.sites.length, M_e.SameEdge z (M_e.faceStep^[i.1] f_out_e)) by simp,
      hrim_edge_e z]
    have hz_e : z.1 / 4 < P_0.m + ds_rt.length := by
      have hz_lt : z.1 < 4 * P_e.m := z.2
      rw [hm_e] at hz_lt; wr_omega
    constructor
    · intro hnot
      have hlt_old : z.1 / 4 < P_0.m := by
        by_contra hge
        wr_set idx := z.1 / 4 - P_0.m
        have hidx : idx < ds_rt.length := by wr_omega
        have hd_mem : ds_rt[idx]'hidx ∈ ds_rim := List.mem_of_mem_filter (List.getElem_mem hidx)
        simp only [ds_rim, List.mem_map, List.mem_range] at hd_mem
        obtain ⟨k, hk, hk_eq⟩ := hd_mem
        have hpe := (hparEnter_spec (rimDart k) (hrimDart_lt k)).1 idx hidx hk_eq.symm
        apply hnot; refine ⟨⟨k, hk⟩, ?_⟩
        rw [hpe]; wr_omega
      refine ⟨hlt_old, ?_⟩
      by_contra hntorso
      -- If `z.1 / 4 < P_0.m` is NOT a torso edge, then by `hP0_edge` it IS consecutive on `S.sites`!
      -- Hence it must equal `rimDart k / 2` for some `k < |Ω|`, and since it's not a torso edge,
      -- `twin (rimDart k) ∉ ds_rt`, so `parEnter (rimDart k) = rimDart k`, contradicting `hnot`!
      have hcons : ConsecutiveOnSites S.sites (vOld (P_0.ends.getD (z.1 / 4) (0, 0)).1)
          (vOld (P_0.ends.getD (z.1 / 4) (0, 0)).2) := by
        rcases (hP0_edge (z.1 / 4) hlt_old).2 with ht | hc
        · exact absurd ht hntorso
        · exact hc
      -- Find `k < |Ω|` whose boundary cycle edge `rimDart k / 2` has the same endpoints as
      -- `z.1 / 4`!
      obtain ⟨i0, hpair0⟩ := hcons
      have hsf_i0 : P_0.toMap.SameFace e_out (P_0.toMap.faceStep^[i0.1] f_out) :=
        hsf_eout.symm.trans (P_0.toMap.sameFace_faceStep_iterate f_out i0.1)
      have hex_k : ∃ k : Fin S.sites.length, P_0.toMap.SameEdge (P_0.toMap.faceStep^[i0.1] f_out)
          (P_0.toMap.faceStep^[k.1] e_out) := by
        rcases (hCl0.sameFace_iff_orbits).mp hsf_i0 with ⟨k0, hk0⟩ | ⟨k0, hk0⟩
        · refine ⟨⟨k0 % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩, ?_⟩
          have hk0' : P_0.toMap.faceStep^[k0 % S.sites.length] e_out = P_0.toMap.faceStep^[i0.1] f_out := by
            rw [show k0 % S.sites.length = k0 % P_0.toMap.faceLength e_out by rw [he_out_len],
              P_0.toMap.faceStep_iterate_mod_faceLength]; exact hk0
          rw [hk0']; exact P_0.toMap.sameEdge_refl _
        · obtain ⟨k0', hk0'⟩ := hCl0.sameFaceOrbit_t0_iff.mp ⟨k0, hk0⟩
          refine ⟨⟨k0' % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩, ?_⟩
          have hk0'' : P_0.toMap.faceStep^[k0' % S.sites.length] e_out = P_0.toMap.t0 (P_0.toMap.faceStep^[i0.1] f_out) := by
            rw [show k0' % S.sites.length = k0' % P_0.toMap.faceLength e_out by rw [he_out_len],
              P_0.toMap.faceStep_iterate_mod_faceLength]; exact hk0'
          rw [hk0'']; exact P_0.toMap.sameEdge_t0 _
      obtain ⟨k, hse_k⟩ := hex_k
      -- Show `z.1 / 4 = rimDart k / 2` by `hP0_simple`!
      have hfi0_ends : s(vOld (P_0.origin ((P_0.toMap.faceStep^[i0.1] f_out).1 / 2)),
          vOld (P_0.target ((P_0.toMap.faceStep^[i0.1] f_out).1 / 2))) =
          s(S.sites[i0], S.sites[(i0.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega))) := by
        have h1 := hf_lab i0
        have h2 : vOld (P_0.target ((P_0.toMap.faceStep^[i0.1] f_out).1 / 2)) =
            S.sites[(i0.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega)) := by
          wr_set fi := P_0.toMap.faceStep^[i0.1] f_out
          have hfi_d : fi.1 / 2 < 2 * P_0.m := by have := fi.2; dsimp [PosRot.toMap] at *; wr_omega
          have ht0_o : P_0.origin ((P_0.toMap.t0 fi).1 / 2) = P_0.target (fi.1 / 2) := by
            rcases Nat.mod_two_eq_zero_or_one fi.1 with hm | hm
            · have hfeq : fi = ⟨2 * (fi.1 / 2), by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
              conv_lhs => rw [hfeq, P_0.toMap_t0_even _ hfi_d]
              dsimp [PosRot.target]; rw [show (2 * twin (fi.1 / 2) + 1) / 2 = twin (fi.1 / 2) by wr_omega]
            · have hfeq : fi = ⟨2 * (fi.1 / 2) + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
              conv_lhs => rw [hfeq, P_0.toMap_t0_odd _ hfi_d]
              dsimp [PosRot.target]; rw [show (2 * twin (fi.1 / 2)) / 2 = twin (fi.1 / 2) by wr_omega]
          have hsv_step : P_0.toMap.SameVertex (P_0.toMap.t0 fi) (P_0.toMap.faceStep fi) :=
            P_0.toMap.sameVertex_t1 (P_0.toMap.t0 fi)
          have hor_step := (P_0.sameVertex_toMap_iff hP0).mp hsv_step
          rw [ht0_o] at hor_step
          rw [hor_step]
          have hstep_eq : P_0.toMap.faceStep fi = P_0.toMap.faceStep^[(i0.1 + 1) % S.sites.length] f_out := by
            dsimp [fi]; rw [← Function.iterate_succ_apply' P_0.toMap.faceStep i0.1 f_out,
              ← P_0.toMap.faceStep_iterate_mod_faceLength f_out (i0.1 + 1), hf_len]
          rw [hstep_eq]; exact hf_lab ⟨_, Nat.mod_lt _ (by wr_omega)⟩
        rw [h1, h2]
      have hdiv_fi0 : (P_0.toMap.faceStep^[i0.1] f_out).1 / 4 = rimDart k.1 / 2 := by
        have := (P_0.sameEdge_toMap_iff).mp hse_k
        rw [hrimDart_flag k.1] at this; dsimp at this; wr_omega
      have hpair_fi0 : s((P_0.ends.getD (rimDart k.1 / 2) (0, 0)).1, (P_0.ends.getD (rimDart k.1 / 2) (0, 0)).2) =
          s((P_0.ends.getD (z.1 / 4) (0, 0)).1, (P_0.ends.getD (z.1 / 4) (0, 0)).2) := by
        have hpair_d : ∀ d < 2 * P_0.m, s(P_0.origin d, P_0.target d) =
            s((P_0.ends.getD (d / 2) (0, 0)).1, (P_0.ends.getD (d / 2) (0, 0)).2) := fun d _ => by
          unfold PosRot.target PosRot.origin twin
          rcases Nat.mod_two_eq_zero_or_one d with hm | hm
          · simp [hm, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega]
          · simp [hm, show (d - 1) % 2 = 0 by wr_omega, show (d - 1) / 2 = d / 2 by wr_omega, Sym2.eq_swap]
        have h1 := hpair_d ((P_0.toMap.faceStep^[i0.1] f_out).1 / 2) (by
          have := (P_0.toMap.faceStep^[i0.1] f_out).2; dsimp [PosRot.toMap] at *; wr_omega)
        rw [show (P_0.toMap.faceStep^[i0.1] f_out).1 / 2 / 2 = rimDart k.1 / 2 by wr_omega] at h1
        have hsym_vo : s(vOld (P_0.ends.getD (rimDart k.1 / 2) (0, 0)).1, vOld (P_0.ends.getD (rimDart k.1 / 2) (0, 0)).2) =
            s(vOld (P_0.ends.getD (z.1 / 4) (0, 0)).1, vOld (P_0.ends.getD (z.1 / 4) (0, 0)).2) := by
          have hm1 : s(vOld (P_0.ends.getD (rimDart k.1 / 2) (0, 0)).1, vOld (P_0.ends.getD (rimDart k.1 / 2) (0, 0)).2) =
              s(S.sites[i0], S.sites[(i0.1 + 1) % S.sites.length]'(Nat.mod_lt _ (by wr_omega))) := by
            rcases Sym2.eq_iff.mp h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
            · rw [← ha1, ← hb1]; exact hfi0_ends
            · rw [← ha1, ← hb1, Sym2.eq_swap]; exact hfi0_ends
          rw [hm1]
          rcases hpair0 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · rw [ha', hb']
          · rw [ha', hb', Sym2.eq_swap]
        have hlt_rk : (P_0.ends.getD (rimDart k.1 / 2) (0, 0)).1 < nB ∧
            (P_0.ends.getD (rimDart k.1 / 2) (0, 0)).2 < nB := by
          rw [← hP0_n]; exact hP0.ends_lt _ (by
            rw [List.getD_eq_getElem _ _ (by rw [hP0.ends_len]; have := hrimDart_lt k.1; wr_omega)]
            exact List.getElem_mem _)
        have hlt_z : (P_0.ends.getD (z.1 / 4) (0, 0)).1 < nB ∧
            (P_0.ends.getD (z.1 / 4) (0, 0)).2 < nB := by
          rw [← hP0_n]; exact hP0.ends_lt _ (by
            rw [List.getD_eq_getElem _ _ (by rw [hP0.ends_len]; exact hlt_old)]
            exact List.getElem_mem _)
        rw [Sym2.eq_iff] at hsym_vo ⊢
        rcases hsym_vo with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨by rw [← hvNew_vOld _ hlt_rk.1, ← hvNew_vOld _ hlt_z.1, h1'],
                        by rw [← hvNew_vOld _ hlt_rk.2, ← hvNew_vOld _ hlt_z.2, h2']⟩
        · exact Or.inr ⟨by rw [← hvNew_vOld _ hlt_rk.1, ← hvNew_vOld _ hlt_z.2, h1'],
                        by rw [← hvNew_vOld _ hlt_rk.2, ← hvNew_vOld _ hlt_z.1, h2']⟩
      have he_eq : rimDart k.1 / 2 = z.1 / 4 :=
        hP0_simple (rimDart k.1 / 2) (by have := hrimDart_lt k.1; wr_omega) (z.1 / 4) hlt_old hpair_fi0
      have hnt_k : twin (rimDart k.1) ∉ ds_rt := by
        intro hmem
        have hfilt := (List.mem_filter.mp hmem).2
        simp only [decide_eq_true_eq] at hfilt
        have ht_rk : (S.graph.torso B).Adj (vOld (P_0.ends.getD (rimDart k.1 / 2) (0, 0)).1)
            (vOld (P_0.ends.getD (rimDart k.1 / 2) (0, 0)).2) := by
          have htw_o : P_0.origin (twin (rimDart k.1)) = P_0.target (rimDart k.1) := rfl
          have htw_t : P_0.target (twin (rimDart k.1)) = P_0.origin (rimDart k.1) := by
            unfold PosRot.target; rw [twin_invol]
          rw [htw_o, htw_t] at hfilt
          unfold PosRot.target PosRot.origin twin at hfilt
          rcases Nat.mod_two_eq_zero_or_one (rimDart k.1) with hm | hm
          · simp only [hm, ↓reduceIte, show (rimDart k.1 + 1) % 2 = 1 by wr_omega,
              show (rimDart k.1 + 1) / 2 = rimDart k.1 / 2 by wr_omega, show (1 : ℕ) ≠ 0 by decide] at hfilt
            exact hfilt.symm
          · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (rimDart k.1 - 1) % 2 = 0 by wr_omega,
              show (rimDart k.1 - 1) / 2 = rimDart k.1 / 2 by wr_omega] at hfilt
            exact hfilt
        rw [he_eq] at ht_rk; exact hntorso ht_rk
      have hpe_k := (hparEnter_spec (rimDart k.1) (hrimDart_lt k.1)).2 hnt_k
      apply hnot; exact ⟨k, by rw [hpe_k, he_eq]⟩
    · rintro ⟨hlt_old, htorso⟩ ⟨k, hdiv⟩
      by_cases hmem : twin (rimDart k.1) ∈ ds_rt
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        have hpe := (hparEnter_spec (rimDart k.1) (hrimDart_lt k.1)).1 idx hidx hget
        rw [hpe] at hdiv; wr_omega
      · have hpe := (hparEnter_spec (rimDart k.1) (hrimDart_lt k.1)).2 hmem
        rw [hpe] at hdiv
        -- Then `z.1 / 4 = rimDart k / 2`, so `twin (rimDart k)` IS a torso edge → contradiction with `hmem`!
        apply hmem
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k.1, List.mem_range.mpr k.2, rfl⟩, decide_eq_true ?_⟩
        have htw_o : P_0.origin (twin (rimDart k.1)) = P_0.target (rimDart k.1) := rfl
        have htw_t : P_0.target (twin (rimDart k.1)) = P_0.origin (rimDart k.1) := by
          unfold PosRot.target; rw [twin_invol]
        rw [htw_o, htw_t]
        unfold PosRot.target PosRot.origin twin
        rcases Nat.mod_two_eq_zero_or_one (rimDart k.1) with hm | hm
        · simp only [hm, ↓reduceIte, show (rimDart k.1 + 1) % 2 = 1 by wr_omega,
            show (rimDart k.1 + 1) / 2 = rimDart k.1 / 2 by wr_omega, show (1 : ℕ) ≠ 0 by decide, ← hdiv]
          exact htorso.symm
        · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (rimDart k.1 - 1) % 2 = 0 by wr_omega,
            show (rimDart k.1 - 1) / 2 = rimDart k.1 / 2 by wr_omega, ← hdiv]
          exact htorso
  -- Assemble `D_ext : ExteriorDiskDrawing (S.graph.torso B) B S.sites B (S.graph.torso B) none`!
  have hMe_t0_lab : ∀ z : Fin M_e.F, M_e.lab (M_e.t0 z) = some (vOld (P_e.target (z.1 / 2))) := fun z => by
    rw [hMe_lab_eq]; congr 2
    have hzd : z.1 / 2 < 2 * P_e.m := by have := z.2; dsimp [M_e, PosRot.toNodeMap, PosRot.toMap] at *; wr_omega
    change P_e.origin ((P_e.toMap.t0 z).1 / 2) = P_e.target (z.1 / 2)
    rcases Nat.mod_two_eq_zero_or_one z.1 with hm | hm
    · have hz' : (z : Fin P_e.toMap.F) = ⟨2 * (z.1 / 2), by change 2 * (z.1 / 2) < 4 * P_e.m; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      have ht0 : P_e.toMap.t0 z = ⟨2 * twin (z.1 / 2) + 1, by change 2 * twin (z.1 / 2) + 1 < 4 * P_e.m; have := twin_lt hzd; wr_omega⟩ := by
        conv_lhs => rw [hz']
        exact P_e.toMap_t0_even (z.1 / 2) hzd
      rw [ht0]
      dsimp [PosRot.target]; rw [show (2 * twin (z.1 / 2) + 1) / 2 = twin (z.1 / 2) by wr_omega]
    · have hz' : (z : Fin P_e.toMap.F) = ⟨2 * (z.1 / 2) + 1, by change 2 * (z.1 / 2) + 1 < 4 * P_e.m; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      have ht0 : P_e.toMap.t0 z = ⟨2 * twin (z.1 / 2), by change 2 * twin (z.1 / 2) < 4 * P_e.m; have := twin_lt hzd; wr_omega⟩ := by
        conv_lhs => rw [hz']
        exact P_e.toMap_t0_odd (z.1 / 2) hzd
      rw [ht0]
      dsimp [PosRot.target]; rw [show (2 * twin (z.1 / 2)) / 2 = twin (z.1 / 2) by wr_omega]
  let D_ext : ExteriorDiskDrawing (S.graph.torso B) B S.sites B (S.graph.torso B) none := {
    map := M_e
    isValid := hMe_v
    eulerChar := hχe.trans hχ0
    all_labeled := fun z => by
      have hzd : z.1 / 2 < 2 * P_e.m := by have := z.2; dsimp [M_e, PosRot.toNodeMap, PosRot.toMap] at *; wr_omega
      have ho_lt : P_e.origin (z.1 / 2) < nB := by rw [← hP0_n, ← hn_e]; exact P_e.origin_lt hPe hzd
      exact ⟨vOld (P_e.origin (z.1 / 2)), hvOld_mem _ ho_lt, hMe_lab_eq z⟩
    isNode_iff := fun v => by
      constructor
      · rintro ⟨z, hz⟩
        rw [hMe_lab_eq] at hz
        have hzd : z.1 / 2 < 2 * P_e.m := by have := z.2; dsimp [M_e, PosRot.toNodeMap, PosRot.toMap] at *; wr_omega
        have ho_lt : P_e.origin (z.1 / 2) < nB := by rw [← hP0_n, ← hn_e]; exact P_e.origin_lt hPe hzd
        rw [← Option.some.inj hz]; exact hvOld_mem _ ho_lt
      · intro hvB
        obtain ⟨hu_lt, hu_old⟩ := hvOld_vNew v hvB
        have hdeg := hPe.deg_pos (vNew v) (by wr_omega)
        wr_set d := (P_e.rot.getD (vNew v) [])[0]'hdeg
        have hd_lt : d < 2 * P_e.m := (hPe.rot_mem (vNew v) (by wr_omega) d (List.getElem_mem hdeg)).1
        have hd_orig : P_e.origin d = vNew v := (hPe.rot_mem (vNew v) (by wr_omega) d (List.getElem_mem hdeg)).2
        refine ⟨⟨2 * d, by dsimp [M_e, PosRot.toNodeMap, PosRot.toMap]; wr_omega⟩, ?_⟩
        rw [hMe_lab_eq]; dsimp only
        rw [show 2 * d / 2 = d by wr_omega, hd_orig, hu_old]
    f_out := f_out_e
    hΩ_len := hΩ4
    hΩ_nd := hS.2.1
    hΩ_sub := fun v hv => hB.1 (List.mem_toFinset.mpr hv)
    f_out_len := hf_out_e_len
    f_out_lab := hf_out_e_lab
    f_in := none
    f_in_none := fun _ => rfl
    f_in_some := fun _ h => by cases h
    extEdge := fun u v huv => by
      have huB := huv.2.1; have hvB := huv.2.2.1
      obtain ⟨iu_lt, iu_old⟩ := hvOld_vNew u huB
      obtain ⟨iv_lt, iv_old⟩ := hvOld_vNew v hvB
      obtain ⟨d, hd_lt, hd_o, hd_t⟩ := hP0_complete (vNew u) iu_lt (vNew v) iv_lt
        (Or.inl (by rw [iu_old, iv_old]; exact huv))
      let z : Fin M_e.F := ⟨2 * d, by dsimp [M_e, PosRot.toNodeMap, PosRot.toMap]; rw [hm_e]; wr_omega⟩
      have hor_e : P_e.origin d = vNew u := (horig_e d hd_lt).trans hd_o
      have hot_e : P_e.target d = vNew v := (horig_e (twin d) (twin_lt hd_lt)).trans hd_t
      have htor_e : (S.graph.torso B).Adj (vOld (P_0.ends.getD (d / 2) (0, 0)).1)
          (vOld (P_0.ends.getD (d / 2) (0, 0)).2) := by
        have h1 : (S.graph.torso B).Adj (vOld (P_0.origin d)) (vOld (P_0.target d)) := by
          rw [hd_o, hd_t, iu_old, iv_old]; exact huv
        unfold PosRot.target PosRot.origin twin at h1
        rcases Nat.mod_two_eq_zero_or_one d with hm | hm
        · simpa [hm, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega] using h1
        · simpa [hm, show (d - 1) % 2 = 0 by wr_omega, show (d - 1) / 2 = d / 2 by wr_omega] using h1.symm
      refine ⟨z, ?_, ?_, ?_, fun _ _ h => by cases h⟩
      · rw [hMe_lab_eq]; dsimp [z]; rw [show 2 * d / 2 = d by wr_omega, hor_e, iu_old]
      · rw [hMe_t0_lab]; dsimp [z]; rw [show 2 * d / 2 = d by wr_omega, hot_e, iv_old]
      · exact (hnonRim_iff z).mpr ⟨by dsimp [z]; wr_omega, by dsimp [z]; rw [show 2 * d / 4 = d / 2 by wr_omega]; exact htor_e⟩
    nonRim_simple := fun z hno _ => by
      obtain ⟨hlt_old, htor⟩ := (hnonRim_iff z).mp hno
      have hzd0 : z.1 / 2 < 2 * P_0.m := by wr_omega
      have hor_eq : P_e.origin (z.1 / 2) = P_0.origin (z.1 / 2) := horig_e (z.1 / 2) hzd0
      have hot_eq : P_e.target (z.1 / 2) = P_0.target (z.1 / 2) := horig_e (twin (z.1 / 2)) (twin_lt hzd0)
      refine ⟨vOld (P_e.origin (z.1 / 2)), vOld (P_e.target (z.1 / 2)), hMe_lab_eq z, hMe_t0_lab z, ?_⟩
      rw [hor_eq, hot_eq]
      unfold PosRot.target PosRot.origin twin
      rcases Nat.mod_two_eq_zero_or_one (z.1 / 2) with hm | hm
      · simp only [hm, ↓reduceIte, show (z.1 / 2 + 1) % 2 = 1 by wr_omega,
          show (z.1 / 2 + 1) / 2 = z.1 / 4 by wr_omega, show z.1 / 2 / 2 = z.1 / 4 by wr_omega,
          show (1 : ℕ) ≠ 0 by decide]; exact htor
      · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (z.1 / 2 - 1) % 2 = 0 by wr_omega,
          show (z.1 / 2 - 1) / 2 = z.1 / 4 by wr_omega, show z.1 / 2 / 2 = z.1 / 4 by wr_omega]; exact htor.symm
    nonRim_unique := fun z₁ z₂ hno1 _ hno2 _ u v h1a h1b h2ab => by
      obtain ⟨hlt1, _⟩ := (hnonRim_iff z₁).mp hno1
      obtain ⟨hlt2, _⟩ := (hnonRim_iff z₂).mp hno2
      apply (P_e.sameEdge_toMap_iff (x := z₁) (y := z₂)).mpr
      have hpair_z : ∀ z : Fin M_e.F, z.1 / 4 < P_0.m →
          s(vOld (P_0.ends.getD (z.1 / 4) (0, 0)).1, vOld (P_0.ends.getD (z.1 / 4) (0, 0)).2) =
          s(vOld (P_e.origin (z.1 / 2)), vOld (P_e.target (z.1 / 2))) := fun z hz => by
        unfold PosRot.target
        rw [horig_e (z.1 / 2) (by wr_omega), horig_e (twin (z.1 / 2)) (twin_lt (by wr_omega))]
        unfold PosRot.origin twin
        rcases Nat.mod_two_eq_zero_or_one (z.1 / 2) with hm | hm
        · simp [hm, show (z.1 / 2 + 1) % 2 = 1 by wr_omega, show (z.1 / 2 + 1) / 2 = z.1 / 4 by wr_omega,
            show z.1 / 2 / 2 = z.1 / 4 by wr_omega]
        · simp [hm, show (z.1 / 2 - 1) % 2 = 0 by wr_omega, show (z.1 / 2 - 1) / 2 = z.1 / 4 by wr_omega,
            show z.1 / 2 / 2 = z.1 / 4 by wr_omega, Sym2.eq_swap]
      rw [hMe_lab_eq] at h1a; rw [hMe_t0_lab] at h1b
      have hs1 : s(vOld (P_e.origin (z₁.1 / 2)), vOld (P_e.target (z₁.1 / 2))) = s(u, v) := by
        rw [Option.some.inj h1a, Option.some.inj h1b]
      have hs2 : s(vOld (P_e.origin (z₂.1 / 2)), vOld (P_e.target (z₂.1 / 2))) = s(u, v) := by
        rcases h2ab with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · rw [hMe_lab_eq] at h2a; rw [hMe_t0_lab] at h2b
          rw [Option.some.inj h2a, Option.some.inj h2b]
        · rw [hMe_lab_eq] at h2a; rw [hMe_t0_lab] at h2b
          rw [Option.some.inj h2a, Option.some.inj h2b, Sym2.eq_swap]
      have hsym_vo := (hpair_z z₁ hlt1).trans (hs1.trans (hs2.symm.trans (hpair_z z₂ hlt2).symm))
      have hlt_e1 : (P_0.ends.getD (z₁.1 / 4) (0, 0)).1 < nB ∧ (P_0.ends.getD (z₁.1 / 4) (0, 0)).2 < nB := by
        rw [← hP0_n]; exact hP0.ends_lt _ (by rw [List.getD_eq_getElem _ _ (by rw [hP0.ends_len]; exact hlt1)]; exact List.getElem_mem _)
      have hlt_e2 : (P_0.ends.getD (z₂.1 / 4) (0, 0)).1 < nB ∧ (P_0.ends.getD (z₂.1 / 4) (0, 0)).2 < nB := by
        rw [← hP0_n]; exact hP0.ends_lt _ (by rw [List.getD_eq_getElem _ _ (by rw [hP0.ends_len]; exact hlt2)]; exact List.getElem_mem _)
      have hpair_e : s((P_0.ends.getD (z₁.1 / 4) (0, 0)).1, (P_0.ends.getD (z₁.1 / 4) (0, 0)).2) =
          s((P_0.ends.getD (z₂.1 / 4) (0, 0)).1, (P_0.ends.getD (z₂.1 / 4) (0, 0)).2) := by
        rw [Sym2.eq_iff] at hsym_vo ⊢
        rcases hsym_vo with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨by rw [← hvNew_vOld _ hlt_e1.1, ← hvNew_vOld _ hlt_e2.1, h1'],
                        by rw [← hvNew_vOld _ hlt_e1.2, ← hvNew_vOld _ hlt_e2.2, h2']⟩
        · exact Or.inr ⟨by rw [← hvNew_vOld _ hlt_e1.1, ← hvNew_vOld _ hlt_e2.2, h1'],
                        by rw [← hvNew_vOld _ hlt_e1.2, ← hvNew_vOld _ hlt_e2.1, h2']⟩
      exact hP0_simple (z₁.1 / 4) hlt1 (z₂.1 / 4) hlt2 hpair_e
    hV_sub := Finset.Subset.refl B
    hH_ext := fun _ _ _ _ h => Or.inl h
    hH_vortex_sep := fun _ _ _ hvB hnv _ => (hnv hvB).elim
  }
  have h4_simple : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U S.sites.toFinset →
      4 ≤ (simpleNbrs (S.graph.torso B) B U).card := fun U hUne hUB hUΩ => by
    have hEq : simpleNbrs (S.graph.torso B) B U = torsoNbrs S.graph B U := by
      ext w; simp [simpleNbrs, torsoNbrs]
    rw [hEq]; exact lemma_8_2_c hS.1 hB.1 hB.2.1 hB.2.2.2 hUne hUB hUΩ
  -- Invoke `claim_8_A_triple_faces` on `D_ext` and pull the triangular face back to `P_0`!
  obtain ⟨f_Te, hfTe_len, hfTe_not_out, _, hfTe_labs, hfTe_app⟩ :=
    claim_8_A_triple_faces D_ext h4_simple ha hb hc hab hbc hca
  exact parSeq_pullback_tri_face hP0 hds_rt_nodup hds_rt_ok hd_out_lt hsf_eout
    hCle hm_e (fun z hz => (hOld_e z hz).1) (fun i => ⟨(hDig_e i).1, (hDig_e i).2.2.2⟩)
    hparEnter_spec hent_iter hent_fl hent_sameFace_iff
    hMe_v hMe_lab_eq hsf_out_e hfTe_len hfTe_not_out hfTe_labs hfTe_app

end

end MinorDecomp
