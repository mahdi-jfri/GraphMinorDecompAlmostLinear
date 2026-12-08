module

public import MinorDecomp.Nest.Lemma107PlanarSphere
public import MinorDecomp.Nest.Lemma107BandResult
import all MinorDecomp.Nest.Lemma107BandResult
import MinorDecomp.Nest.Lemma107PlanarExt
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Band (`AA^R`) Instantiation of `BandSphereData` and `Lemma107KindHyp .planar` (Lemma 10.7)

Connects the unconditional planar band step (`runPlanarBandStep_full` in `Lemma107PlanarTop`) and
its traced opening spheres and two-hole host rendition (`buildPlanarBandSphereBundle` in
`Lemma107PlanarSphere`) to the shared last step `BandSphereData` / `Lemma107KindHyp.ofData`
of `Lemma107BandData` and `Lemma107BandResult`.

Main exports:
* `lemma107PlanarD`, `lemma107PlanarD_comp`: the computable constant `wallBandStepD`.
* `buildPlanarBandSphereData`: builds `BandSphereData lemma107PlanarD p n ... .planar ...`.
* `lemma107Planar : Lemma107KindHyp .planar`: Lemma 10.7 for the planar family `AA^R`.
-/

namespace MinorDecomp

private theorem fin2_cases (o : Fin 2) : o = 0 ∨ o = 1 := by wr_omega

private theorem path_verts_getElem_congr {P₁ P₂ : Path} (h : P₁ = P₂) {i : ℕ}
    (h1 : i < P₁.verts.length) (h2 : i < P₂.verts.length) :
    P₁.verts[i]'h1 = P₂.verts[i]'h2 := by cases h; rfl

private theorem sublist_ofFn_strictMono {α : Type*} {m k : ℕ} (f : Fin k → Fin m) (hf : StrictMono f)
    (g : Fin m → α) : (List.ofFn fun i : Fin k => g (f i)).Sublist (List.ofFn g) := by
  have haux : ∀ (L A : List (Fin m)), (∀ a ∈ A, a ∈ L) → A.Pairwise (· < ·) → L.Pairwise (· < ·) → A.Sublist L := by
    intro L; induction L with
    | nil => intro A hm _ _; cases A with | nil => exact List.Sublist.slnil | cons a _ => exact (List.not_mem_nil (hm a List.mem_cons_self)).elim
    | cons x xs ih =>
      intro A hm hA hL
      cases A with
      | nil => exact List.nil_sublist _
      | cons a as =>
        obtain ⟨hax, hxs⟩ := List.pairwise_cons.mp hL
        obtain ⟨haa, has⟩ := List.pairwise_cons.mp hA
        rcases List.mem_cons.mp (hm a List.mem_cons_self) with rfl | hmem
        · exact List.Sublist.cons_cons a (ih as (fun b hb => (List.mem_cons.mp (hm b (List.mem_cons_of_mem a hb))).resolve_left (ne_of_gt (haa b hb))) has hxs)
        · refine List.Sublist.cons x (ih (a :: as) (fun b hb => ?_) hA hxs)
          rcases List.mem_cons.mp hb with rfl | hbs
          · exact hmem
          · exact (List.mem_cons.mp (hm b hb)).resolve_left (ne_of_gt (lt_trans (hax a hmem) (haa b hbs)))
  have hsub : (List.ofFn f).Sublist (List.finRange m) := by
    refine haux (List.finRange m) (List.ofFn f) (fun a _ => List.mem_finRange a) ?_ ?_
    · rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp only [List.getElem_ofFn]; exact hf (Fin.mk_lt_mk.mpr hij)
    · rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp only [List.getElem_finRange]; exact Fin.mk_lt_mk.mpr hij
  have hmap := hsub.map g
  have h1 : (List.ofFn f).map g = List.ofFn fun i : Fin k => g (f i) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  have h2 : (List.finRange m).map g = List.ofFn g := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  rwa [h1, h2] at hmap

private theorem sublist_of_pairwise_lt {K : ℕ} {α : Type*} (f : Fin K → α) (L : List (Fin K))
    (hL : L.Pairwise (· < ·)) : (L.map f).Sublist (List.ofFn f) := by
  have haux : ∀ (M A : List (Fin K)), (∀ a ∈ A, a ∈ M) → A.Pairwise (· < ·) → M.Pairwise (· < ·) → A.Sublist M := by
    intro M; induction M with
    | nil => intro A hm _ _; cases A with | nil => exact List.Sublist.slnil | cons a _ => exact (List.not_mem_nil (hm a List.mem_cons_self)).elim
    | cons x xs ih =>
      intro A hm hA hM
      cases A with
      | nil => exact List.nil_sublist _
      | cons a as =>
        obtain ⟨hax, hxs⟩ := List.pairwise_cons.mp hM
        obtain ⟨haa, has⟩ := List.pairwise_cons.mp hA
        rcases List.mem_cons.mp (hm a List.mem_cons_self) with rfl | hmem
        · exact List.Sublist.cons_cons a (ih as (fun b hb => (List.mem_cons.mp (hm b (List.mem_cons_of_mem a hb))).resolve_left (ne_of_gt (haa b hb))) has hxs)
        · refine List.Sublist.cons x (ih (a :: as) (fun b hb => ?_) hA hxs)
          rcases List.mem_cons.mp hb with rfl | hbs
          · exact hmem
          · exact (List.mem_cons.mp (hm b hb)).resolve_left (ne_of_gt (lt_trans (hax a hmem) (haa b hbs)))
  have hsub : L.Sublist (List.finRange K) := haux _ L (fun a _ => List.mem_finRange a) hL (by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp only [List.getElem_finRange]; exact Fin.mk_lt_mk.mpr hij)
  have h2 : (List.finRange K).map f = List.ofFn f := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  simpa only [h2] using hsub.map f

/-- Every orthogonal radial path of a nest hits a node of `R.map` on every cycle `C r_idx`. -/
private theorem radial_hits_ring_node {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Path}
    (hP : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P)
    (r_idx : Fin s) :
    ∃ j : ℕ, ∃ hj : j < P.verts.length,
      P.verts[j]'hj ∈ (C r_idx).verts ∧ R.map.IsNode (P.verts[j]'hj) := by
  classical
  let Γ := T.fullTrace hR (hN.grounded r_idx) (hN.avoids_center r_idx)
  have hΓ_cyc : T.map.IsCycle Γ := T.fullTrace_isCycle hR (hN.grounded r_idx) (hN.avoids_center r_idx)
  have hΓ_sep : T.SeparatesCenter Γ := hN.separates r_idx
  obtain ⟨hI_sub, hO_sub, hIO_inter, _, _, hIO_covE, hsites_O, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ_cyc hΓ_sep
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1.1.1
  have hEL : P.edges.length + 1 = P.verts.length := hP.1.1.2.2.1
  have hlast_in : P.verts[P.verts.length - 1]'(by wr_omega) ∈ (T.innerSubgraph arcChoice Γ).verts := by
    have hlast_eq : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
    rw [hlast_eq]
    exact (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ r_idx from Nat.zero_le _)).1 hP.1.2.2.1
  let F : Finset (Fin P.verts.length) := Finset.univ.filter fun j => P.verts[j.1]'j.2 ∈ (T.innerSubgraph arcChoice Γ).verts
  have hFne : F.Nonempty := ⟨⟨P.verts.length - 1, by wr_omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_in⟩⟩
  let j0 := F.min' hFne
  have hj0_in : P.verts[j0.1]'j0.2 ∈ (T.innerSubgraph arcChoice Γ).verts := (Finset.mem_filter.mp (Finset.min'_mem F hFne)).2
  have hj0_out : P.verts[j0.1]'j0.2 ∈ (T.outerSubgraph arcChoice Γ).verts := by
    by_cases h0 : j0.1 = 0
    · have hf_eq : P.verts[j0.1]'j0.2 = P.first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; simp [h0]
      exact hf_eq ▸ hsites_O _ hP.1.2.1
    · have hprev_not : P.verts[j0.1 - 1]'(by wr_omega) ∉ (T.innerSubgraph arcChoice Γ).verts := by
        intro hin
        have hle := Finset.min'_le F ⟨j0.1 - 1, by wr_omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩)
        have : j0.1 ≤ j0.1 - 1 := hle; wr_omega
      obtain ⟨he_m, hJ⟩ := hP.1.1.2.2.2.2 ⟨j0.1 - 1, by wr_omega⟩
      have hJ' := hJ.2
      have hsub : j0.1 - 1 + 1 = j0.1 := by wr_omega
      rw [List.getD_eq_getElem _ _ (by wr_omega : j0.1 - 1 < P.verts.length),
          List.getD_eq_getElem _ _ (by wr_omega : j0.1 - 1 + 1 < P.verts.length)] at hJ'
      have he_notI : P.edges[j0.1 - 1]'(by wr_omega) ∉ (T.innerSubgraph arcChoice Γ).edges := fun heI => by
        obtain ⟨he_m', h1, h2⟩ := hI_sub.2 _ heI
        have heq : S.graph.edge ⟨P.edges[j0.1 - 1]'(by wr_omega), he_m'⟩ = S.graph.edge ⟨P.edges[j0.1 - 1]'(by wr_omega), he_m⟩ := rfl
        rw [heq] at h1 h2
        rcases hJ' with ⟨h1e, _⟩ | ⟨_, h2e⟩
        · exact hprev_not (h1e ▸ h1)
        · exact hprev_not (h2e ▸ h2)
      have he_O : P.edges[j0.1 - 1]'(by wr_omega) ∈ (T.outerSubgraph arcChoice Γ).edges := by
        have hun : P.edges[j0.1 - 1]'(by wr_omega) ∈ (T.innerSubgraph arcChoice Γ).edges ∪ (T.outerSubgraph arcChoice Γ).edges := by
          rw [hIO_covE]; exact he_m
        exact hun.resolve_left he_notI
      obtain ⟨he_m', h1, h2⟩ := hO_sub.2 _ he_O
      have heq : S.graph.edge ⟨P.edges[j0.1 - 1]'(by wr_omega), he_m'⟩ = S.graph.edge ⟨P.edges[j0.1 - 1]'(by wr_omega), he_m⟩ := rfl
      rw [heq] at h1 h2
      rcases hJ' with ⟨_, h2e⟩ | ⟨h1e, _⟩
      · have h2' : (S.graph.edge ⟨P.edges[j0.1 - 1]'(by wr_omega), he_m⟩).2 = P.verts[j0.1]'j0.2 := by simpa [hsub] using h2e
        exact h2' ▸ h2
      · have h1' : (S.graph.edge ⟨P.edges[j0.1 - 1]'(by wr_omega), he_m⟩).1 = P.verts[j0.1]'j0.2 := by simpa [hsub] using h1e
        exact h1' ▸ h1
  have htr : P.verts[j0.1]'j0.2 ∈ T.trackNodes Γ := hIO_inter ▸ ⟨hj0_in, hj0_out⟩
  have ⟨c0, _, hlc0⟩ := htr
  exact ⟨j0.1, j0.2, T.trackNodes_fullTrace_subset hR (hN.grounded r_idx) (hN.avoids_center r_idx) htr,
    (T.isNode_iff _).mp ⟨c0, hlc0⟩⟩

/-- If `P` hits `D` at or before `cut < P.verts.length`, then `(firstContactPrefix P D).last` lies
in `(P.subpath 0 cut).verts` and in `D.verts`. -/
private theorem firstContactPrefix_last_mem {P : Path} {D : Cycle} {cut : ℕ}
    (hcut : cut < P.verts.length) (hhit : ∃ j, ∃ hj : j ≤ cut, P.verts[j]'(Nat.lt_of_le_of_lt hj hcut) ∈ D.verts) :
    (firstContactPrefix P D).last ∈ (P.subpath 0 cut).verts ∧
    (firstContactPrefix P D).last ∈ D.verts := by
  let p : ℕ → Bool := fun v => decide (v ∈ D.verts)
  let k := P.verts.findIdx p
  obtain ⟨j, hjle, hjD⟩ := hhit
  have hk_lt : k < P.verts.length := List.findIdx_lt_length.mpr ⟨P.verts[j]'(by wr_omega), List.getElem_mem _, decide_eq_true hjD⟩
  have hk_le : k ≤ cut := by
    by_contra hgt
    have hfalse : p (P.verts[j]'(by wr_omega)) = false := List.not_of_lt_findIdx (show j < k by wr_omega)
    simp only [p, decide_eq_true hjD] at hfalse; exact Bool.noConfusion hfalse
  have hlast_eq : (firstContactPrefix P D).last = P.verts[k]'hk_lt := by
    unfold firstContactPrefix Path.last
    have hlen : (P.verts.take (k + 1)).length = k + 1 := List.length_take_of_le (by wr_omega)
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by rw [hlen]; wr_omega), Option.getD_some, List.getElem_take]
  rw [hlast_eq]
  exact ⟨(Path.mem_subpath_verts_iff (Nat.zero_le cut) hcut _).mpr ⟨k, Nat.zero_le k, hk_le, hk_lt, rfl⟩,
    of_decide_eq_true (List.findIdx_getElem (xs := P.verts) (w := hk_lt))⟩

private theorem insideV_not_mem_Z {G : Graph} {n : ℕ} {Z : Finset ℕ} {B : BandSphere G n}
    (hZ : (∀ v, B.M.IsNode v → v ∉ Z) ∧ ∀ c ∈ B.cells, ∀ v ∈ c.verts, v ∉ Z)
    {i : Fin (3 * n + 2)} {v : ℕ} (hv : v ∈ B.insideV i) : v ∉ Z := by
  rcases hv with ⟨z, _, hlz⟩ | ⟨k, _, hvk⟩ | hvD
  · exact hZ.1 v ⟨z, hlz⟩
  · exact hZ.2 _ (List.getElem_mem k.2) v hvk
  · obtain ⟨t, ht, htv⟩ := List.mem_iff_getElem.mp hvD
    have hcyc := B.D_cyc i
    have hlen : (B.D i).edges.length = (B.D i).verts.length := hcyc.2.1
    have he_lt : t < (B.D i).edges.length := hlen.symm ▸ ht
    obtain ⟨he_m, hJ⟩ := hcyc.2.2.2.2.2 ⟨t, he_lt⟩
    obtain ⟨k, hk⟩ := B.D_cov i _ (List.getElem_mem he_lt)
    obtain ⟨he_m', h1, h2⟩ := B.cell_edges _ (List.getElem_mem k.2) _ hk
    rw [List.getD_eq_getElem _ _ ht] at hJ
    have hv_cl : v ∈ B.cells[k].verts := by
      have heq : G.edge ⟨_, he_m'⟩ = G.edge ⟨_, he_m⟩ := rfl
      rw [heq] at h1 h2; rw [← htv]
      rcases hJ with ⟨h1', _⟩ | ⟨_, h2'⟩; exact h1' ▸ h1; exact h2' ▸ h2
    exact hZ.2 _ (List.getElem_mem k.2) v hv_cl

/-! ## Input preparation for `runPlanarBandStep_full` -/

private structure PlanarStepInputs {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {K : ℕ} (P : Fin K → Path) (c : Fin s) (hc : c.1 + wallBandStepD p * n < s)
    (r : ℕ) (blk : Fin (BandKind.planar.blocks * r) → Fin K)
    (L Gd : List Path) (gpairs : List (ℕ × ℕ)) where
  g1 : ℕ
  g2 : ℕ
  idxG1 : Fin g1 → Fin K
  idxG2 : Fin g2 → Fin K
  hidxG1_mono : StrictMono idxG1
  hidxG2_mono : StrictMono idxG2
  hidxG1_iff : ∀ a : Fin K, BandKind.planar.InGap r blk 0 a.1 ↔ ∃ j : Fin g1, idxG1 j = a
  hidxG2_iff : ∀ a : Fin K, BandKind.planar.InGap r blk 1 a.1 ↔ ∃ j : Fin g2, idxG2 j = a
  P_paths : Fin r → Path
  radX₀ : Fin r → Path
  radY₀ : Fin r → Path
  radG1 : Fin g1 → Path
  radG2 : Fin g2 → Path
  hP_paths_eq : ∀ i : Fin r, P_paths i = letterPath L r 0 i.1
  hP_paths_mem : ∀ i : Fin r, P_paths i ∈ L
  hradX₀_eq : ∀ i : Fin r, radX₀ i = P (blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)
  hradY₀_eq : ∀ i : Fin r, radY₀ i = P (blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)
  hradG1_eq : ∀ j : Fin g1, radG1 j = P (idxG1 j)
  hradG2_eq : ∀ j : Fin g2, radG2 j = P (idxG2 j)
  kR : ℕ
  R_crop : Fin kR → Path
  hR_crop_ofFn : List.ofFn R_crop = selectedRays P (bandRayPairs .planar r blk ++ gpairs)
  hR_crop_isP : ∀ i : Fin kR, ∃ a : Fin K, R_crop i = P a
  hRadX₀_orth : ∀ i : Fin r, T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i)
  hRadY₀_orth : ∀ i : Fin r, T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i)
  hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j)
  hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j)
  hAll_disj :
    let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
    ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts}
  hAll_cyc :
    let all : List Path := List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
    CyclicSublist (all.map Path.first) S.sites
  hL_path : ∀ q ∈ L ++ Gd, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  hL_disj : ∀ i j : Fin (L ++ Gd).length, i ≠ j → Disjoint {v | v ∈ (L ++ Gd)[i].verts} {v | v ∈ (L ++ Gd)[j].verts}
  hR_orth : ∀ i : Fin kR, T.IsOrthogonal arcChoice hs (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop i)
  hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ → Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts}
  hcot : IsCoterminal (L ++ Gd) (List.ofFn R_crop)
    (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨c.1, bandStep_c_lt hn hc⟩) (hN.avoids_center ⟨c.1, bandStep_c_lt hn hc⟩)))
  hP_in_crop : ∀ i : Fin r, P_paths i ∈ L ++ Gd ∧
    ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ i ∧ R_crop b = radY₀ i ∧
      (P_paths i).first = (radX₀ i).first ∧ (P_paths i).last = (radY₀ i).first
  hP_disj : ∀ i j : Fin r, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts}
  hGd_len : Gd.length = gpairs.length
  hGd_ends : ∀ j : Fin Gd.length,
    ∃ (h1 : (gpairs[j.1]'(hGd_len ▸ j.2)).1 < K) (h2 : (gpairs[j.1]'(hGd_len ▸ j.2)).2 < K),
      (Gd[j]).first = (P ⟨(gpairs[j.1]'(hGd_len ▸ j.2)).1, h1⟩).first ∧
      (Gd[j]).last = (P ⟨(gpairs[j.1]'(hGd_len ▸ j.2)).2, h2⟩).first
  hguards_disj : ∀ i j : Fin Gd.length, i ≠ j → ∀ v ∈ Gd[i].verts, v ∉ Gd[j].verts
  hguards_miss_P : ∀ q ∈ Gd, ∀ i : Fin r, Disjoint {v | v ∈ q.verts} {v | v ∈ (P_paths i).verts}
  hguards_in_crop : ∀ q ∈ Gd, q ∈ L ++ Gd ∧
    ∃ a b : Fin kR, a ≠ b ∧ q.first = (R_crop a).first ∧ q.last = (R_crop b).first ∧
      (∀ i : Fin r, Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radX₀ i).verts} ∧
        Disjoint {v | v ∈ (R_crop a).verts} {v | v ∈ (radY₀ i).verts}) ∧
      (∀ i : Fin r, Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radX₀ i).verts} ∧
        Disjoint {v | v ∈ (R_crop b).verts} {v | v ∈ (radY₀ i).verts}) ∧
      (∀ hm0 : 0 < r,
        (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨r - 1, by wr_omega⟩).first, (R_crop a).first,
          (radY₀ ⟨r - 1, by wr_omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
        CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨r - 1, by wr_omega⟩).first,
          (radY₀ ⟨r - 1, by wr_omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop a).first] S.sites) ∧
        (CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨r - 1, by wr_omega⟩).first, (R_crop b).first,
          (radY₀ ⟨r - 1, by wr_omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
        CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨r - 1, by wr_omega⟩).first,
          (radY₀ ⟨r - 1, by wr_omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (R_crop b).first] S.sites))

private theorem preparePlanarStepInputs {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s)
    (r : ℕ) (hr2 : 2 ≤ r) (blk : Fin (BandKind.planar.blocks * r) → Fin K) (hblk : StrictMono blk)
    (L Gd : List Path) (gpairs : List (ℕ × ℕ)) (hL : L.length = (BandKind.planar.pairs r).length)
    (hlink : IsRayLinkage S P (bandRayPairs .planar r blk ++ gpairs) (L ++ Gd) (T.ringOuter hR arcChoice hN c))
    (hout : ∀ x ∈ gpairs, OutsideBanks r blk x.1 ∧ OutsideBanks r blk x.2) :
    Nonempty (PlanarStepInputs T hR arcChoice hn hs hN P c hc r blk L Gd gpairs) := by
  classical
  have hgpairs_gap : ∀ x ∈ gpairs,
      (∃ o : Fin 2, BandKind.planar.InGap r blk o.1 x.1) ∧
      (∃ o : Fin 2, BandKind.planar.InGap r blk o.1 x.2) := fun x hx =>
    ⟨outsideBanks_iff.mp (hout x hx).1, outsideBanks_iff.mp (hout x hx).2⟩
  let pairsAll := bandRayPairs .planar r blk ++ gpairs
  have hbp_len : (bandRayPairs .planar r blk).length = r := by simp [bandRayPairs, BandKind.pairs]
  have hL_len : L.length = r := by simpa [BandKind.pairs] using hL
  have hLG_len : (L ++ Gd).length = pairsAll.length := hlink.2.1.1
  have hGd_len : Gd.length = gpairs.length := by
    simp only [pairsAll, List.length_append, hL_len, hbp_len] at hLG_len; wr_omega
  let listG1 : List (Fin K) := (List.finRange K).filter fun a => decide (BandKind.planar.InGap r blk 0 a.1)
  let listG2 : List (Fin K) := (List.finRange K).filter fun a => decide (BandKind.planar.InGap r blk 1 a.1)
  have hfinRange_pw : (List.finRange K).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp only [List.getElem_finRange]; exact Fin.mk_lt_mk.mpr hij
  have hlistG1_pw : listG1.Pairwise (· < ·) := hfinRange_pw.filter _
  have hlistG2_pw : listG2.Pairwise (· < ·) := hfinRange_pw.filter _
  let g1 := listG1.length
  let g2 := listG2.length
  let idxG1 : Fin g1 → Fin K := fun j => listG1[j.1]'j.2
  let idxG2 : Fin g2 → Fin K := fun j => listG2[j.1]'j.2
  have hidxG1_mono : StrictMono idxG1 := fun i j hij =>
    (List.pairwise_iff_getElem.mp hlistG1_pw) i.1 j.1 i.2 j.2 hij
  have hidxG2_mono : StrictMono idxG2 := fun i j hij =>
    (List.pairwise_iff_getElem.mp hlistG2_pw) i.1 j.1 i.2 j.2 hij
  have hidxG1_iff : ∀ a : Fin K, BandKind.planar.InGap r blk 0 a.1 ↔ ∃ j : Fin g1, idxG1 j = a := fun a => by
    constructor
    · intro ha
      have hmem : a ∈ listG1 := by simp [listG1, ha]
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨j, hj⟩, hjeq⟩
    · rintro ⟨j, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem j.2)).2
  have hidxG2_iff : ∀ a : Fin K, BandKind.planar.InGap r blk 1 a.1 ↔ ∃ j : Fin g2, idxG2 j = a := fun a => by
    constructor
    · intro ha
      have hmem : a ∈ listG2 := by simp [listG2, ha]
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨j, hj⟩, hjeq⟩
    · rintro ⟨j, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem j.2)).2
  let P_paths : Fin r → Path := fun i => letterPath L r 0 i.1
  let radX₀ : Fin r → Path := fun i => P (blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)
  let radY₀ : Fin r → Path := fun i => P (blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)
  let radG1 : Fin g1 → Path := fun j => P (idxG1 j)
  let radG2 : Fin g2 → Path := fun j => P (idxG2 j)
  let allIdx : List (Fin K) :=
    (List.ofFn fun i : Fin r => blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) ++ listG1 ++
    (List.ofFn fun i : Fin r => blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩).reverse ++ listG2
  have hall_eq : List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2 = allIdx.map P := by
    have h1 : List.ofFn radX₀ = (List.ofFn fun i : Fin r => blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩).map P := by
      apply List.ext_getElem (by simp); intro i _ _; simp [radX₀]
    have h2 : List.ofFn radG1 = listG1.map P := by
      apply List.ext_getElem (by simp [g1]); intro i _ _; simp [radG1, idxG1]
    have h3 : (List.ofFn radY₀).reverse = (List.ofFn fun i : Fin r => blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩).reverse.map P := by
      rw [List.map_reverse]; congr 1
      apply List.ext_getElem (by simp); intro i _ _; simp [radY₀]
    have h4 : List.ofFn radG2 = listG2.map P := by
      apply List.ext_getElem (by simp [g2]); intro i _ _; simp [radG2, idxG2]
    simp only [allIdx, List.map_append, h1, h2, h3, h4]
  have hallIdx_pw : allIdx.Pairwise (· < ·) := by
    have hX_pw : (List.ofFn fun i : Fin r => blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp only [List.getElem_ofFn]; exact hblk (Fin.mk_lt_mk.mpr hij)
    have hY_pw : (List.ofFn fun i : Fin r => blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩).reverse.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
      exact hblk (Fin.mk_lt_mk.mpr (by simp only [List.length_reverse, List.length_ofFn] at hi hj; wr_omega))
    have hX_lt_G1 : ∀ a ∈ List.ofFn fun i : Fin r => blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩,
        ∀ b ∈ listG1, a < b := by
      intro a ha b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact (of_decide_eq_true (List.mem_filter.mp hb).2).1 ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩ i.2
    have hG1_lt_Y : ∀ a ∈ listG1,
        ∀ b ∈ (List.ofFn fun i : Fin r => blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩).reverse, a < b := by
      intro a ha b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hb)
      exact (of_decide_eq_true (List.mem_filter.mp ha).2).2 ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩ (by dsimp; wr_omega)
    have hX_lt_Y : ∀ a ∈ List.ofFn fun i : Fin r => blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩,
        ∀ b ∈ (List.ofFn fun i : Fin r => blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩).reverse, a < b := by
      intro a ha b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hb)
      exact hblk (Fin.mk_lt_mk.mpr (by wr_omega))
    have h_lt_G2 : ∀ a ∈ (List.ofFn fun i : Fin r => blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) ++ listG1 ++
        (List.ofFn fun i : Fin r => blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩).reverse,
        ∀ b ∈ listG2, a < b := by
      intro a ha b hb
      have hbG2_raw : BandKind.planar.InGap r blk 1 b.1 := of_decide_eq_true (List.mem_filter.mp hb).2
      have hbG2 : ∀ i, (blk i).1 < b.1 := by simpa [BandKind.InGap] using hbG2_raw
      simp only [List.mem_append] at ha
      rcases ha with (haX | haG1) | haY
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp haX; exact hbG2 _
      · have h1 := (of_decide_eq_true (List.mem_filter.mp haG1).2).2 ⟨r, by simp [BandKind.blocks]; wr_omega⟩ (le_refl r)
        have h2 := hbG2 ⟨r, by simp [BandKind.blocks]; wr_omega⟩
        exact lt_trans h1 h2
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp haY); exact hbG2 _
    have hXG1 : ((List.ofFn fun i : Fin r => blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) ++ listG1).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨hX_pw, hlistG1_pw, hX_lt_G1⟩
    have hXG1Y : ((List.ofFn fun i : Fin r => blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) ++ listG1 ++
        (List.ofFn fun i : Fin r => blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩).reverse).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨hXG1, hY_pw, fun a ha b hb => by
        rcases List.mem_append.mp ha with hX | hG1
        · exact hX_lt_Y a hX b hb
        · exact hG1_lt_Y a hG1 b hb⟩
    exact List.pairwise_append.mpr ⟨hXG1Y, hlistG2_pw, h_lt_G2⟩
  let selIdx : List (Fin K) :=
    pairsAll.flatMap fun q => if h : q.1 < K ∧ q.2 < K then [⟨q.1, h.1⟩, ⟨q.2, h.2⟩] else []
  have hsel_map : selIdx.map P = selectedRays P pairsAll := by
    simp only [selIdx, selectedRays, List.map_flatMap]
    apply List.flatMap_congr; intro q _; split_ifs <;> simp
  have hsel_val_map : selIdx.map Fin.val = pairsAll.flatMap fun q => [q.1, q.2] := by
    simp only [selIdx, List.map_flatMap]
    apply List.flatMap_congr; intro q hq
    have hqlt := hlink.1.1 q hq
    simp [hqlt.1, hqlt.2.1]
  have hsel_nd : selIdx.Nodup := List.Nodup.of_map Fin.val (hsel_val_map ▸ hlink.1.2)
  let kR := selIdx.length
  let R_crop : Fin kR → Path := fun i => P (selIdx[i.1]'i.2)
  have hR_crop_ofFn : List.ofFn R_crop = selectedRays P pairsAll := by
    rw [← hsel_map]; apply List.ext_getElem (by simp [kR]); intro i _ _; simp [R_crop]
  have hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ → Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts} :=
    fun r₁ r₂ hne => hP.2.1 _ _ (fun h => hne (Fin.ext ((List.Nodup.getElem_inj_iff hsel_nd).mp h)))
  have hsel_mem_pair : ∀ q ∈ pairsAll, ∃ (h1 : q.1 < K) (h2 : q.2 < K),
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = P ⟨q.1, h1⟩ ∧ R_crop b = P ⟨q.2, h2⟩ := by
    intro q hq
    have hqlt := hlink.1.1 q hq
    have h1m : (⟨q.1, hqlt.1⟩ : Fin K) ∈ selIdx := List.mem_flatMap.mpr ⟨q, hq, by simp [hqlt.1, hqlt.2.1]⟩
    have h2m : (⟨q.2, hqlt.2.1⟩ : Fin K) ∈ selIdx := List.mem_flatMap.mpr ⟨q, hq, by simp [hqlt.1, hqlt.2.1]⟩
    obtain ⟨ia, hia, hae⟩ := List.mem_iff_getElem.mp h1m
    obtain ⟨ib, hib, hbe⟩ := List.mem_iff_getElem.mp h2m
    refine ⟨hqlt.1, hqlt.2.1, ⟨ia, hia⟩, ⟨ib, hib⟩, fun h => hqlt.2.2 ?_, by simp [R_crop, hae], by simp [R_crop, hbe]⟩
    have heq : ia = ib := congrArg Fin.val h
    have hfeq : (⟨q.1, hqlt.1⟩ : Fin K) = ⟨q.2, hqlt.2.1⟩ := by subst heq; exact hae.symm.trans hbe
    exact congrArg Fin.val hfeq
  have hLG_getD : ∀ k (hk : k < pairsAll.length), (L ++ Gd).getD k ⟨[], []⟩ = (L ++ Gd)[k]'(hLG_len.symm ▸ hk) :=
    fun k hk => List.getD_eq_getElem _ _ (hLG_len.symm ▸ hk)
  have hX_getD : ∀ a (ha : a < K), (List.ofFn fun i : Fin K => (P i).first).getD a 0 = (P ⟨a, ha⟩).first := fun a ha => by
    rw [List.getD_eq_getElem _ _ (by simp [ha]), List.getElem_ofFn]
  have hbp_get : ∀ i : Fin r, pairsAll[i.1]'(by simp [pairsAll, hbp_len]; wr_omega) =
      ((blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩).1, (blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩).1) := fun i => by
    have hi_bp : i.1 < (bandRayPairs .planar r blk).length := hbp_len.symm ▸ i.2
    have h1 : i.1 < BandKind.planar.blocks * r := by simp [BandKind.blocks]; wr_omega
    have h2 : 2 * r - 1 - i.1 < BandKind.planar.blocks * r := by simp [BandKind.blocks]; wr_omega
    dsimp only [pairsAll]
    rw [List.getElem_append_left hi_bp]
    simp [bandRayPairs, BandKind.pairs, blkIdx, h1, h2]
  have hP_eq_LG : ∀ i : Fin r, P_paths i = (L ++ Gd)[i.1]'(by simp [hL_len]; wr_omega) := fun i => by
    simp only [P_paths, letterPath, Nat.zero_mul, Nat.zero_add]
    rw [List.getD_eq_getElem _ _ (hL_len.symm ▸ i.2), List.getElem_append_left (hL_len.symm ▸ i.2)]
  have hGd_eq_LG : ∀ j : Fin Gd.length, Gd[j] = (L ++ Gd)[r + j.1]'(by simp [hL_len]) := fun j => by
    simp only [Fin.getElem_fin]
    rw [List.getElem_append_right (by rw [hL_len]; wr_omega)]
    congr 1; rw [hL_len]; wr_omega
  have hgpairs_eq_all : ∀ j : Fin Gd.length, pairsAll[r + j.1]'(by simp [pairsAll, hbp_len, ← hGd_len]) = gpairs[j.1]'(hGd_len ▸ j.2) := fun j => by
    simp only [pairsAll]
    rw [List.getElem_append_right (by rw [hbp_len]; wr_omega)]
    congr 1; rw [hbp_len]; wr_omega
  refine ⟨{
    g1 := g1, g2 := g2, idxG1 := idxG1, idxG2 := idxG2
    hidxG1_mono := hidxG1_mono, hidxG2_mono := hidxG2_mono
    hidxG1_iff := hidxG1_iff, hidxG2_iff := hidxG2_iff
    P_paths := P_paths, radX₀ := radX₀, radY₀ := radY₀, radG1 := radG1, radG2 := radG2
    hP_paths_eq := fun _ => rfl
    hP_paths_mem := fun i => by
      simp only [P_paths, letterPath, Nat.zero_mul, Nat.zero_add]
      rw [List.getD_eq_getElem _ _ (hL_len.symm ▸ i.2)]; exact List.getElem_mem _
    hradX₀_eq := fun _ => rfl, hradY₀_eq := fun _ => rfl
    hradG1_eq := fun _ => rfl, hradG2_eq := fun _ => rfl
    kR := kR, R_crop := R_crop, hR_crop_ofFn := hR_crop_ofFn
    hR_crop_isP := fun i => ⟨selIdx[i.1]'i.2, rfl⟩
    hRadX₀_orth := fun i => hP.1 _, hRadY₀_orth := fun i => hP.1 _
    hG1_orth := fun j => hP.1 _, hG2_orth := fun j => hP.1 _
    hAll_disj := fun a b hne => by
      have hall_len : (List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2).length = allIdx.length := by
        rw [hall_eq, List.length_map]
      have hget : ∀ x : Fin (List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2).length,
          (List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2)[x] = P (allIdx[x.1]'(hall_len ▸ x.2)) := fun x => by
        simp only [Fin.getElem_fin]
        have h1 : (allIdx.map P)[x.1]'(by rw [List.length_map]; exact hall_len ▸ x.2) = P (allIdx[x.1]'(hall_len ▸ x.2)) := List.getElem_map _
        rw [← h1]; congr 1
      rw [hget a, hget b]
      have hnd : allIdx.Nodup := hallIdx_pw.imp ne_of_lt
      exact hP.2.1 _ _ (fun h => hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)))
    hAll_cyc := by
      dsimp only
      rw [hall_eq, List.map_map]
      obtain ⟨rot, hrot⟩ := hP.2.2
      exact ⟨rot, (sublist_of_pairwise_lt (fun i : Fin K => (P i).first) allIdx hallIdx_pw).trans hrot⟩
    hL_path := fun q hq => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
      have hk' : k < pairsAll.length := hLG_len ▸ hk
      have h := (hlink.2.1.2.1 k hk').1
      rwa [hLG_getD k hk'] at h
    hL_disj := fun i j hij => by
      have hi' : i.1 < pairsAll.length := hLG_len ▸ i.2
      have hj' : j.1 < pairsAll.length := hLG_len ▸ j.2
      have h := hlink.2.1.2.2 i.1 hi' j.1 hj' (fun h => hij (Fin.ext h))
      rwa [hLG_getD i.1 hi', hLG_getD j.1 hj'] at h
    hR_orth := fun i => hP.1 _, hR_disj := hR_disj
    hcot := by
      rw [hR_crop_ofFn]
      have hc_eq : (⟨c.1, bandStep_c_lt hn hc⟩ : Fin s) = c := Fin.ext rfl
      rw [hc_eq]; exact hlink.2.2.2
    hP_in_crop := fun i => by
      have hi_all : i.1 < pairsAll.length := by simp [pairsAll, hbp_len]; wr_omega
      have hmem : P_paths i ∈ L ++ Gd := by rw [hP_eq_LG i]; exact List.getElem_mem _
      have hreal := hlink.2.1.2.1 i.1 hi_all
      rw [hLG_getD i.1 hi_all, ← hP_eq_LG i, hbp_get i] at hreal
      have hpair_mem : ((blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩).1, (blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩).1) ∈ pairsAll :=
        hbp_get i ▸ List.getElem_mem hi_all
      obtain ⟨h1, h2, a, b, hab, ha, hb⟩ := hsel_mem_pair _ hpair_mem
      refine ⟨hmem, a, b, hab, ha, hb, ?_, ?_⟩
      · rw [hreal.2.1, hX_getD _ (blk _).2]
      · rw [hreal.2.2.1, hX_getD _ (blk _).2]
    hP_disj := fun i j hij => by
      rw [hP_eq_LG i, hP_eq_LG j]
      have hi' : i.1 < pairsAll.length := by simp [pairsAll, hbp_len]; wr_omega
      have hj' : j.1 < pairsAll.length := by simp [pairsAll, hbp_len]; wr_omega
      have h := hlink.2.1.2.2 i.1 hi' j.1 hj' (fun h => hij (Fin.ext h))
      rwa [hLG_getD i.1 hi', hLG_getD j.1 hj'] at h
    hGd_len := hGd_len
    hGd_ends := fun j => by
      have hj_all : r + j.1 < pairsAll.length := by simp [pairsAll, hbp_len, ← hGd_len]
      have hreal := hlink.2.1.2.1 (r + j.1) hj_all
      rw [hLG_getD _ hj_all, ← hGd_eq_LG j, hgpairs_eq_all j] at hreal
      have hj_gp : j.1 < gpairs.length := hGd_len ▸ j.2
      have hqlt := hlink.1.1 _ (List.mem_append_right _ (List.getElem_mem hj_gp))
      exact ⟨hqlt.1, hqlt.2.1, by rw [hreal.2.1, hX_getD _ hqlt.1], by rw [hreal.2.2.1, hX_getD _ hqlt.2.1]⟩
    hguards_disj := fun i j hij v hvi hvj => by
      rw [hGd_eq_LG i] at hvi; rw [hGd_eq_LG j] at hvj
      have hi' : r + i.1 < pairsAll.length := by simp [pairsAll, hbp_len, ← hGd_len]
      have hj' : r + j.1 < pairsAll.length := by simp [pairsAll, hbp_len, ← hGd_len]
      have h := hlink.2.1.2.2 (r + i.1) hi' (r + j.1) hj' (fun h => hij (Fin.ext (by wr_omega)))
      rw [hLG_getD _ hi', hLG_getD _ hj'] at h
      exact Set.disjoint_left.mp h hvi hvj
    hguards_miss_P := fun q hq i => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hgj : Gd[j]'hj = (L ++ Gd)[r + j]'(by simp [hL_len]; wr_omega) := hGd_eq_LG ⟨j, hj⟩
      rw [hgj, hP_eq_LG i]
      have hj' : r + j < pairsAll.length := by simp [pairsAll, hbp_len, ← hGd_len]; wr_omega
      have hi' : i.1 < pairsAll.length := by simp [pairsAll, hbp_len]; wr_omega
      have h := hlink.2.1.2.2 (r + j) hj' i.1 hi' (by wr_omega)
      rwa [hLG_getD _ hj', hLG_getD _ hi'] at h
    hguards_in_crop := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      let jf : Fin Gd.length := ⟨j, hj⟩
      have hj_all : r + j < pairsAll.length := by simp [pairsAll, hbp_len, ← hGd_len]; wr_omega
      have hmem : Gd[j]'hj ∈ L ++ Gd := List.mem_append_right _ (List.getElem_mem hj)
      have hreal := hlink.2.1.2.1 (r + j) hj_all
      rw [hLG_getD _ hj_all] at hreal
      have hgj : (L ++ Gd)[r + j]'(by simp [hL_len]; wr_omega) = Gd[j]'hj := (hGd_eq_LG jf).symm
      rw [hgj, hgpairs_eq_all jf] at hreal
      obtain ⟨h1, h2, a, b, hab, ha, hb⟩ := hsel_mem_pair _ (List.mem_append_right _ (List.getElem_mem (hGd_len ▸ hj)))
      have hga := hgpairs_gap _ (List.getElem_mem (hGd_len ▸ hj))
      have hdisj_of_gap : ∀ (u : Fin K), (∃ o : Fin 2, BandKind.planar.InGap r blk o.1 u.1) →
          ∀ i : Fin r, Disjoint {v | v ∈ (P u).verts} {v | v ∈ (radX₀ i).verts} ∧
            Disjoint {v | v ∈ (P u).verts} {v | v ∈ (radY₀ i).verts} := by
        rintro u ⟨o, ho⟩ i
        have hneX : u ≠ blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩ := fun h => by
          rcases fin2_cases o with rfl | rfl
          · exact Nat.lt_irrefl _ (h ▸ ho.1 ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩ i.2)
          · exact Nat.lt_irrefl _ (h ▸ ho ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)
        have hneY : u ≠ blk ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩ := fun h => by
          rcases fin2_cases o with rfl | rfl
          · exact Nat.lt_irrefl _ (h ▸ ho.2 ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩ (by dsimp; wr_omega))
          · exact Nat.lt_irrefl _ (h ▸ ho ⟨2 * r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)
        exact ⟨hP.2.1 _ _ hneX, hP.2.1 _ _ hneY⟩
      have hcyc_of_gap : ∀ (u : Fin K), (∃ o : Fin 2, BandKind.planar.InGap r blk o.1 u.1) →
          ∀ hm0 : 0 < r,
            CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨r - 1, by wr_omega⟩).first, (P u).first,
              (radY₀ ⟨r - 1, by wr_omega⟩).first, (radY₀ ⟨0, hm0⟩).first] S.sites ∨
            CyclicSublist [(radX₀ ⟨0, hm0⟩).first, (radX₀ ⟨r - 1, by wr_omega⟩).first,
              (radY₀ ⟨r - 1, by wr_omega⟩).first, (radY₀ ⟨0, hm0⟩).first, (P u).first] S.sites := by
        rintro u ⟨o, ho⟩ hm0
        let x0 := blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩
        let x1 := blk ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩
        let y1 := blk ⟨r, by simp [BandKind.blocks]; wr_omega⟩
        let y0 := blk ⟨2 * r - 1, by simp [BandKind.blocks]; wr_omega⟩
        have hy1_eq : (radY₀ ⟨r - 1, by wr_omega⟩).first = (P y1).first := by
          dsimp only [radY₀, y1]
          exact congrArg (fun x => (P (blk x)).first) (Fin.ext (by dsimp; wr_omega))
        have hy0_eq : (radY₀ ⟨0, hm0⟩).first = (P y0).first := by
          dsimp only [radY₀, y0]; congr 2
        rw [hy1_eq, hy0_eq]
        obtain ⟨rot, hrot⟩ := hP.2.2
        have hlt_x : x0 < x1 := hblk (Fin.mk_lt_mk.mpr (by wr_omega))
        have hlt_xy : x1 < y1 := hblk (Fin.mk_lt_mk.mpr (by wr_omega))
        have hlt_y : y1 < y0 := hblk (Fin.mk_lt_mk.mpr (by wr_omega))
        rcases fin2_cases o with rfl | rfl
        · left
          have h1' : x1 < u := ho.1 ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩ (by dsimp; wr_omega)
          have h2' : u < y1 := ho.2 ⟨r, by simp [BandKind.blocks]; wr_omega⟩ (le_refl r)
          have hpw : [x0, x1, u, y1, y0].Pairwise (· < ·) := by
            simp [hlt_x, h1', h2', hlt_y, lt_trans hlt_x h1', lt_trans hlt_x (lt_trans h1' h2'),
              lt_trans hlt_x (lt_trans h1' (lt_trans h2' hlt_y)), lt_trans h1' h2',
              lt_trans h1' (lt_trans h2' hlt_y), lt_trans h2' hlt_y]
          exact ⟨rot, (sublist_of_pairwise_lt (fun i : Fin K => (P i).first) [x0, x1, u, y1, y0] hpw).trans hrot⟩
        · right
          have h3' : y0 < u := ho ⟨2 * r - 1, by simp [BandKind.blocks]; wr_omega⟩
          have hpw : [x0, x1, y1, y0, u].Pairwise (· < ·) := by
            simp [hlt_x, hlt_xy, hlt_y, h3', lt_trans hlt_x hlt_xy, lt_trans hlt_x (lt_trans hlt_xy hlt_y),
              lt_trans hlt_x (lt_trans hlt_xy (lt_trans hlt_y h3')), lt_trans hlt_xy hlt_y,
              lt_trans hlt_xy (lt_trans hlt_y h3'), lt_trans hlt_y h3']
          exact ⟨rot, (sublist_of_pairwise_lt (fun i : Fin K => (P i).first) [x0, x1, y1, y0, u] hpw).trans hrot⟩
      refine ⟨hmem, a, b, hab, by rw [ha, hreal.2.1, hX_getD _ h1], by rw [hb, hreal.2.2.1, hX_getD _ h2],
        ha ▸ hdisj_of_gap ⟨_, h1⟩ hga.1, hb ▸ hdisj_of_gap ⟨_, h2⟩ hga.2,
        fun hm0 => ⟨ha ▸ hcyc_of_gap ⟨_, h1⟩ hga.1 hm0, hb ▸ hcyc_of_gap ⟨_, h2⟩ hga.2 hm0⟩⟩ }⟩

/-! ## Middle-path avoidance and guard-meets lemmas -/

private theorem planarBand_rail_avoid {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {r g1 g2 kR : ℕ} (P_paths radX₀ radY₀ : Fin r → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path)
    (hP_path : ∀ i : Fin r, (P_paths i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_first : ∀ i : Fin r, (P_paths i).first ∈ S.sites)
    (hP_disj : ∀ i j : Fin r, i ≠ j → Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards)
    (extra : PlanarBandStepExtra T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out)
    (b : PlanarBandSphereBundle T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out extra)
    (t : Fin n) :
    let km : Fin (8 * n) := ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩
    let Q := P_paths (out.sel km)
    (∀ v ∈ Q.verts, v ∉ out.Z1 ∧ v ∉ b.Vout ∧
      ∀ o : Fin 2, v ∉ (b.sph o).insideV (BandSphere.top n)) ∧
    (∀ e ∈ Q.edges, e ∉ b.Eout) := by
  let rc := out.rc
  let rect := out.rect
  let km : Fin (8 * n) := ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩
  let Q := P_paths (out.sel km)
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded _) (hN.avoids_center _))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates _ ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨_, _, hIO_inter, _, _, hIO_covE, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hΩ_nd_rot : ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ out.inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ out.inG2).Nodup :=
    out.hrot ▸ List.nodup_rotate.mpr rc.hΩ_nd
  have hst := extra.hmid_st_props t
  -- Any vertex of `Q` on `rc.Ω_g` lies in `rect.inX.map vEmb ∪ rect.inY.map vEmb`:
  have hQ_Ω_inXY : ∀ v ∈ Q.verts, v ∈ rc.Ω_g →
      v ∈ rect.inX.map rc.emb.vEmb ∨ v ∈ rect.inY.map rc.emb.vEmb := by
    intro v hvQ hvΩ
    have hf := (out.hfull_verts km v).mpr hvQ
    rw [out.hfull_eq km] at hf
    simp only [Path.append, Path.reverse, List.mem_append] at hf
    rcases hf with (h1 | h2) | h3
    · exact Or.inl (extra.hmid_bx_Ω t v h1 hvΩ)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail h2)
      have hu_s : u ∈ rc.S_g.sites := by
        have hm : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ hvΩ
        obtain ⟨u', hu', heq⟩ := List.mem_map.mp hm
        exact (rc.emb.hv_inj (rc.hS_g.2.2 u' hu') (hst.1.2.2.2.1 u hu) heq) ▸ hu'
      by_cases huf : u = (out.st.rails km).first
      · left; rw [huf, hst.2.2.1]
        exact extra.hmid_bx_Ω t _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (out.hbx km)) _).mpr
          ⟨out.bx km, Nat.zero_le _, le_refl _, Nat.lt_of_succ_lt (out.hbx km), rfl⟩) (hst.2.2.1 ▸ huf ▸ hvΩ)
      · by_cases hul : u = (out.st.rails km).last
        · right; rw [hul, hst.2.2.2.1]
          exact extra.hmid_by_Ω t _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (out.hby km)) _).mpr
            ⟨out.by_ km, Nat.zero_le _, le_refl _, Nat.lt_of_succ_lt (out.hby km), rfl⟩) (hst.2.2.2.1 ▸ hul ▸ hvΩ)
        · exact (hst.2.1 u ((Path.mem_inner_iff hst.1.2.1 hst.1.1 u).mpr ⟨hu, huf, hul⟩) hu_s).elim
    · exact Or.inr (extra.hmid_by_Ω t v (List.mem_reverse.mp (List.mem_of_mem_tail h3)) hvΩ)
  -- Any inner vertex of `st.rails q` pushes into `P_paths (out.sel q)`:
  have hpush_inner : ∀ (q : Fin (8 * n)) (u : ℕ), u ∈ (out.st.rails q).inner →
      rc.emb.vEmb u ∈ (P_paths (out.sel q)).verts := by
    intro q u hu
    apply (out.hfull_verts q _).mp
    rw [out.hfull_eq q]; simp only [Path.append, Path.reverse, List.mem_append]
    left; right
    have hmem_tail : u ∈ (out.st.rails q).verts.tail := (List.dropLast_sublist _).subset hu
    have hmt : (out.st.rails q).verts.tail.map rc.emb.vEmb = ((out.st.rails q).verts.map rc.emb.vEmb).tail := List.map_tail
    exact hmt ▸ List.mem_map_of_mem hmem_tail
  have hnot_inXY : ∀ w, (w ∈ rect.inX.map rc.emb.vEmb ∨ w ∈ rect.inY.map rc.emb.vEmb) →
      w ≠ rc.emb.vEmb rect.xR ∧ w ≠ rc.emb.vEmb rect.yR ∧ w ∉ out.inG1 ∧
      w ≠ rc.emb.vEmb rect.y1 ∧ w ≠ rc.emb.vEmb rect.x1 ∧ w ∉ out.inG2 := by
    intro w hw
    have hnd := hΩ_nd_rot
    simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
    rcases hw with hx | hy
    · refine ⟨fun h => hnd.1.1.1.1.1.2.2 _ (Or.inr hx) _ h rfl,
        fun h => hnd.1.1.1.2.2 _ (Or.inl (Or.inl (Or.inr hx))) _ h rfl,
        fun h => hnd.1.1.1.1.2.2 _ (Or.inl (Or.inr hx)) _ h rfl,
        fun h => hnd.1.2.2 _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))) _ h rfl,
        fun h => hnd.1.1.1.1.1.1.2.2 _ rfl _ (h ▸ hx) rfl,
        fun h => hnd.2.2 _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))) _ h rfl⟩
    · refine ⟨fun h => hnd.1.1.2.2 _ (Or.inl (Or.inl (Or.inr h))) _ hy rfl,
        fun h => hnd.1.1.2.2 _ (Or.inr h) _ hy rfl,
        fun h => hnd.1.1.2.2 _ (Or.inl (Or.inr h)) _ hy rfl,
        fun h => hnd.1.2.2 _ (Or.inr hy) _ h rfl,
        fun h => hnd.1.1.2.2 _ (Or.inl (Or.inl (Or.inl (Or.inl h)))) _ hy rfl,
        fun h => hnd.2.2 _ (Or.inl (Or.inr hy)) _ h rfl⟩
  have hQ_miss_ports : ∀ o : Fin 2, ∀ v ∈ Q.verts, v ∉ (b.sph o).ports := by
    intro o v hvQ hvp
    have hneR : out.sel km ≠ out.sel ⟨8 * n - 2, by wr_omega⟩ := fun h => by
      have := congrArg Fin.val (out.hsel_mono.injective h); dsimp [km] at this; have := t.2; wr_omega
    have hne1 : out.sel km ≠ out.sel ⟨1, by wr_omega⟩ := fun h => by
      have := congrArg Fin.val (out.hsel_mono.injective h); dsimp [km] at this; wr_omega
    rcases fin2_cases o with rfl | rfl
    · rw [b.hports0_eq] at hvp
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hvp
      rcases hvp with (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg1)
      · exact (hnot_inXY _ (hQ_Ω_inXY _ hvQ (List.mem_rotate.mp (by rw [out.hrot]; simp)))).1 rfl
      · exact Set.disjoint_left.mp (hP_disj _ _ hneR) hvQ (hpush_inner ⟨8 * n - 2, by wr_omega⟩ u (rect.hR_sub u hu))
      · exact (hnot_inXY _ (hQ_Ω_inXY _ hvQ (List.mem_rotate.mp (by rw [out.hrot]; simp)))).2.1 rfl
      · exact (hnot_inXY _ (hQ_Ω_inXY _ hvQ (List.mem_rotate.mp (by rw [out.hrot]; simp [hg1])))).2.2.1 hg1
    · rw [b.hports1_eq] at hvp
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hvp
      rcases hvp with (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg2)
      · exact (hnot_inXY _ (hQ_Ω_inXY _ hvQ (List.mem_rotate.mp (by rw [out.hrot]; simp)))).2.2.2.1 rfl
      · exact Set.disjoint_left.mp (hP_disj _ _ hne1) hvQ (hpush_inner ⟨1, by wr_omega⟩ u (rect.hL_sub u hu))
      · exact (hnot_inXY _ (hQ_Ω_inXY _ hvQ (List.mem_rotate.mp (by rw [out.hrot]; simp)))).2.2.2.2.1 rfl
      · exact (hnot_inXY _ (hQ_Ω_inXY _ hvQ (List.mem_rotate.mp (by rw [out.hrot]; simp [hg2])))).2.2.2.2.2 hg2
  have hinXY_rect : ∀ u ∈ rect.inX ++ rect.inY, rc.emb.vEmb u ∈ rc.emb.vEmb '' rect.V_rect := fun u hu => by
    have hm : some u ∈ rect.M_rect.faceLabs rect.f_rect := by
      rw [rect.hf_labs]; apply List.mem_map_of_mem; rcases List.mem_append.mp hu with h | h <;> simp [h]
    obtain ⟨z, _, hlz⟩ := flag_of_faceLabs hm; exact ⟨u, rect.hnodes_sub u ⟨z, hlz⟩, rfl⟩
  have hQ_noVout : ∀ v ∈ Q.verts, v ∉ b.Vout := fun v hvQ hvOut => by
    rw [b.hVout_def] at hvOut
    rcases hvOut with (⟨hvIg, _, hvNotR⟩ | hp0) | hp1
    · rcases out.hmid_verts_or t v hvQ with hvOg | hvR
      · have hvΩ : v ∈ rc.Ω_g := (rc.hΩ_track v).mpr (hIO_inter ▸ ⟨hvIg, hvOg⟩)
        rcases hQ_Ω_inXY v hvQ hvΩ with hx | hy
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hvNotR (hinXY_rect u (List.mem_append_left _ hu))
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact hvNotR (hinXY_rect u (List.mem_append_right _ hu))
      · exact hvNotR hvR
    · exact hQ_miss_ports 0 v hvQ hp0
    · exact hQ_miss_ports 1 v hvQ hp1
  have hQ_noEout : ∀ e ∈ Q.edges, e ∉ b.Eout := fun e heQ heOut => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp heQ
    obtain ⟨he_m, hJ⟩ := (hP_path (out.sel km)).2.2.2.2 ⟨idx, hidx⟩
    obtain ⟨he_m', h1, _⟩ := b.Eout_sub _ heOut
    have hEL : Q.edges.length + 1 = Q.verts.length := (hP_path (out.sel km)).2.2.1
    have hidx1 : idx < Q.verts.length := by wr_omega
    have hidx2 : idx + 1 < Q.verts.length := by wr_omega
    have hJ' := hJ.2
    rw [List.getD_eq_getElem _ _ hidx1, List.getD_eq_getElem _ _ hidx2] at hJ'
    have heq : S.graph.edge ⟨_, he_m'⟩ = S.graph.edge ⟨_, he_m⟩ := rfl
    rw [heq] at h1
    rcases hJ' with ⟨h1e, _⟩ | ⟨h1e, _⟩
    · exact hQ_noVout _ (h1e ▸ List.getElem_mem hidx1) h1
    · exact hQ_noVout _ (h1e ▸ List.getElem_mem hidx2) h1
  have hQ_edges_band : ∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect := by
    intro e heQ
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp heQ
    obtain ⟨he_m, hJ⟩ := (hP_path (out.sel km)).2.2.2.2 ⟨idx, hidx⟩
    have hEL : Q.edges.length + 1 = Q.verts.length := (hP_path (out.sel km)).2.2.1
    have hidx1 : idx < Q.verts.length := by wr_omega
    have hidx2 : idx + 1 < Q.verts.length := by wr_omega
    have hJ' := hJ.2
    rw [List.getD_eq_getElem _ _ hidx1, List.getD_eq_getElem _ _ hidx2] at hJ'
    have huZ : (S.graph.edge ⟨Q.edges[idx]'hidx, he_m⟩).1 ∉ out.Z1 := by
      rcases hJ' with ⟨h1e, _⟩ | ⟨h1e, _⟩
      · exact out.hfull_miss_Z1 km _ (h1e ▸ List.getElem_mem hidx1)
      · exact out.hfull_miss_Z1 km _ (h1e ▸ List.getElem_mem hidx2)
    have hvZ : (S.graph.edge ⟨Q.edges[idx]'hidx, he_m⟩).2 ∉ out.Z1 := by
      rcases hJ' with ⟨_, h2e⟩ | ⟨_, h2e⟩
      · exact out.hfull_miss_Z1 km _ (h2e ▸ List.getElem_mem hidx2)
      · exact out.hfull_miss_Z1 km _ (h2e ▸ List.getElem_mem hidx1)
    by_cases hIg : Q.edges[idx]'hidx ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges
    · right; by_contra hnotR
      exact hQ_noEout _ (List.getElem_mem hidx) (b.hEout_def.symm ▸ ⟨he_m, hIg, huZ, hvZ, hnotR⟩)
    · left
      have hun : Q.edges[idx]'hidx ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
        rw [hIO_covE]; exact he_m
      exact hun.resolve_left hIg
  refine ⟨fun v hvQ => ⟨out.hfull_miss_Z1 km v hvQ, hQ_noVout v hvQ, fun o => ?_⟩, hQ_noEout⟩
  have hdisjD : Disjoint {v | v ∈ Q.verts} {v | v ∈ ((b.sph o).D (BandSphere.top n)).verts} := by
    rcases fin2_cases o with rfl | rfl
    · rw [b.hD0_eq]; exact (out.hmid_D t (BandSphere.top n)).1
    · rw [b.hD1_eq]; exact (out.hmid_D t (BandSphere.top n)).2
  exact (b.hpath_miss_top o Q (hP_path (out.sel km)) (hP_first (out.sel km)) hQ_edges_band hdisjD).1 v hvQ

private theorem planarBand_ports_in_Ig {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc : c + wallBandStepD p * n < s)
    {r g1 g2 kR : ℕ} {P_paths radX₀ radY₀ : Fin r → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    {R_crop : Fin kR → Path} {guards : List Path}
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc P_paths radX₀ radY₀ radG1 radG2 guards)
    (extra : PlanarBandStepExtra T hR arcChoice hn hs hN hc P_paths radX₀ radY₀ radG1 radG2 R_crop guards out)
    (b : PlanarBandSphereBundle T hR arcChoice hn hs hN hc P_paths radX₀ radY₀ radG1 radG2 R_crop guards out extra)
    (o : Fin 2) (w : ℕ) (hw : w ∈ (b.sph o).ports) :
    w ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).verts := by
  have hrect_face_Ig : ∀ u : ℕ, some u ∈ out.rect.M_rect.faceLabs out.rect.f_rect →
      out.rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).verts := fun u hu => by
    obtain ⟨z, _, hlz⟩ := flag_of_faceLabs hu
    exact (out.rc.emb.hv_img _).mpr ⟨u, (out.st.hV_sub (out.rect.hV_sub_st (out.rect.hnodes_sub u ⟨z, hlz⟩))).1, rfl⟩
  rcases fin2_cases o with rfl | rfl
  · rw [b.hports0_eq] at hw
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hw
    rcases hw with (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg1)
    · exact hrect_face_Ig out.rect.xR (by rw [out.rect.hf_labs]; apply List.mem_map_of_mem; simp)
    · exact hrect_face_Ig u (by rw [out.rect.hf_labs]; apply List.mem_map_of_mem; simp [hu])
    · exact hrect_face_Ig out.rect.yR (by rw [out.rect.hf_labs]; apply List.mem_map_of_mem; simp)
    · exact Or.inl (Or.inl ((out.rc.hΩ_track w).mp (List.mem_rotate.mp (by rw [out.hrot]; simp [hg1]))))
  · rw [b.hports1_eq] at hw
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hw
    rcases hw with (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg2)
    · exact hrect_face_Ig out.rect.y1 (by rw [out.rect.hf_labs]; apply List.mem_map_of_mem; simp)
    · exact hrect_face_Ig u (by rw [out.rect.hf_labs]; apply List.mem_map_of_mem; simp [hu])
    · exact hrect_face_Ig out.rect.x1 (by rw [out.rect.hf_labs]; apply List.mem_map_of_mem; simp)
    · exact Or.inl (Or.inl ((out.rc.hΩ_track w).mp (List.mem_rotate.mp (by rw [out.hrot]; simp [hg2]))))

private theorem planarBand_guard_meets {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s)
    (r : ℕ) (blk : Fin (BandKind.planar.blocks * r) → Fin K)
    (L Gd : List Path) (gpairs : List (ℕ × ℕ))
    (hout : ∀ x ∈ gpairs, OutsideBanks r blk x.1 ∧ OutsideBanks r blk x.2)
    (inp : PlanarStepInputs T hR arcChoice hn hs hN P c hc r blk L Gd gpairs)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 Gd)
    (extra : PlanarBandStepExtra T hR arcChoice hn hs hN hc inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop Gd out)
    (b : PlanarBandSphereBundle T hR arcChoice hn hs hN hc inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop Gd out extra) :
    ∀ j (hj : j < gpairs.length), ∀ (o : Fin 2) (i : Fin (3 * n + 2)),
      ∀ v ∈ (Gd.getD j ⟨[], []⟩).verts, v ∈ (b.sph o).insideV i →
      v ∈ b.Vout ∨ ∃ a ∈ [(gpairs[j]'hj).1, (gpairs[j]'hj).2], ∃ ha : a < K,
        BandKind.planar.InGap r blk o.1 a ∧
        ∃ q < (P ⟨a, ha⟩).verts.length, (P ⟨a, ha⟩).verts.getD q 0 = v ∧
          ((∀ q' < q, (P ⟨a, ha⟩).verts.getD q' 0 ∉ (b.sph o).ports) ∨
            v ∈ (b.sph o).insideV ⟨0, by wr_omega⟩) := by
  classical
  have hgpairs_gap : ∀ x ∈ gpairs,
      (∃ o : Fin 2, BandKind.planar.InGap r blk o.1 x.1) ∧
      (∃ o : Fin 2, BandKind.planar.InGap r blk o.1 x.2) := fun x hx =>
    ⟨outsideBanks_iff.mp (hout x hx).1, outsideBanks_iff.mp (hout x hx).2⟩
  let rc := out.rc
  let g : Fin s := ⟨c.1 + Wall.lemma106L p + 1, bandStep_g_lt hn hc⟩
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨hIO_subI, hIO_subO, hIO_inter, _, _, hIO_covE, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hVout_Ig : ∀ w ∈ b.Vout, w ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := fun w hw => by
    rw [b.hVout_def] at hw
    rcases hw with (⟨h1, _, _⟩ | hp0) | hp1
    · exact h1
    · exact planarBand_ports_in_Ig T hR arcChoice hn hs hN hc out extra b 0 w hp0
    · exact planarBand_ports_in_Ig T hR arcChoice hn hs hN hc out extra b 1 w hp1
  -- Common handler for a prefix vertex `v = (R_crop rIdx).verts[m]` with `m ≤ extra.bR rIdx`:
  have hprefix_case : ∀ (jf : Fin Gd.length) (o : Fin 2) (i : Fin (3 * n + 2)) (v : ℕ)
      (hv_in : v ∈ (b.sph o).insideV i) (hv_notIg : v ∉ (T.innerSubgraph arcChoice rc.Γ_g).verts)
      (a : Fin K) (rIdx : Fin inp.kR) (hR_eq : inp.R_crop rIdx = P a)
      (ha_gap : ∃ o_a : Fin 2, BandKind.planar.InGap r blk o_a.1 a.1)
      (hpref_in_Gd : ∀ t (ht : t ≤ extra.bR rIdx),
        (P a).verts[t]'(Nat.lt_of_le_of_lt ht (hR_eq ▸ extra.hbR rIdx)) ∈ (Gd[jf]).verts)
      (m : ℕ) (hm_le : m ≤ extra.bR rIdx) (hm_lt : m < (inp.R_crop rIdx).verts.length)
      (hv_eq : (inp.R_crop rIdx).verts[m]'hm_lt = v),
      BandKind.planar.InGap r blk o.1 a.1 ∧
      ∃ q < (P a).verts.length, (P a).verts.getD q 0 = v ∧
        ((∀ q' < q, (P a).verts.getD q' 0 ∉ (b.sph o).ports) ∨
          v ∈ (b.sph o).insideV ⟨0, by wr_omega⟩) := by
    intro jf o i v hv_in hv_notIg a rIdx hR_eq ha_gap hpref_in_Gd m hm_le hm_lt hv_eq
    have hm_ltP : m < (P a).verts.length := hR_eq ▸ hm_lt
    have hv_eqP : (P a).verts[m]'hm_ltP = v :=
      (path_verts_getElem_congr hR_eq hm_lt hm_ltP).symm.trans hv_eq
    have hbR_ltP : extra.bR rIdx < (P a).verts.length := hR_eq ▸ extra.hbR rIdx
    have hbR_CgP : (P a).verts[extra.bR rIdx]'hbR_ltP ∈ (C g).verts :=
      path_verts_getElem_congr hR_eq (extra.hbR rIdx) hbR_ltP ▸ extra.hbR_Cg rIdx
    obtain ⟨o_a, ho_a⟩ := ha_gap
    -- Obtain `fg_a` (the first `rc.Ω_g` contact of `P a`) and its trim properties:
    have hfg_pack : ∃ fg_a : ℕ, ∃ hfg_lt : fg_a < (P a).verts.length,
        (P a).verts[fg_a]'hfg_lt ∈ rc.Ω_g ∧
        (P a).verts[fg_a]'hfg_lt ∈ (C g).verts ∧
        (∀ t (ht : t < fg_a), (P a).verts[t]'(Nat.lt_trans ht hfg_lt) ∉ rc.Ω_g) ∧
        ((P a).subpath 0 fg_a).IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
        (∀ o' : Fin 2, o' ≠ o_a → Disjoint {w | w ∈ ((P a).subpath 0 fg_a).verts} {w | w ∈ ((b.sph o').D (BandSphere.top n)).verts}) ∧
        (∀ w ∈ (P a).verts, w ∈ rc.Ω_g → w ∈ (b.sph o_a).ports) := by
      rcases fin2_cases o_a with rfl | rfl
      · obtain ⟨k1, hk1⟩ := (inp.hidxG1_iff a).mp ho_a
        have hP_eq : inp.radG1 k1 = P a := by rw [inp.hradG1_eq, hk1]
        have ht := out.hG1_trim k1
        have hfg_lt' : out.fg1 k1 < (P a).verts.length := hP_eq ▸ out.hfg1 k1
        refine ⟨out.fg1 k1, hfg_lt',
          path_verts_getElem_congr hP_eq (out.hfg1 k1) hfg_lt' ▸ ht.1,
          path_verts_getElem_congr hP_eq (out.hfg1 k1) hfg_lt' ▸ ht.2.1,
          fun t ht' => path_verts_getElem_congr hP_eq (Nat.lt_trans ht' (out.hfg1 k1)) (Nat.lt_trans ht' hfg_lt') ▸ ht.2.2.1 t ht',
          hP_eq ▸ ht.2.2.2.1, fun o' ho' => ?_, fun w hw hwΩ => ?_⟩
        · rcases fin2_cases o' with rfl | rfl
          · exact (ho' rfl).elim
          · rw [b.hD1_eq]; exact hP_eq ▸ (ht.2.2.2.2 (BandSphere.top n)).2.2
        · have hin1 := out.hG1_mem_inG1 k1 w (hP_eq.symm ▸ hw) hwΩ
          rw [b.hports0_eq]
          simp [hin1]
      · obtain ⟨k2, hk2⟩ := (inp.hidxG2_iff a).mp ho_a
        have hP_eq : inp.radG2 k2 = P a := by rw [inp.hradG2_eq, hk2]
        have ht := out.hG2_trim k2
        have hfg_lt' : out.fg2 k2 < (P a).verts.length := hP_eq ▸ out.hfg2 k2
        refine ⟨out.fg2 k2, hfg_lt',
          path_verts_getElem_congr hP_eq (out.hfg2 k2) hfg_lt' ▸ ht.1,
          path_verts_getElem_congr hP_eq (out.hfg2 k2) hfg_lt' ▸ ht.2.1,
          fun t ht' => path_verts_getElem_congr hP_eq (Nat.lt_trans ht' (out.hfg2 k2)) (Nat.lt_trans ht' hfg_lt') ▸ ht.2.2.1 t ht',
          hP_eq ▸ ht.2.2.2.1, fun o' ho' => ?_, fun w hw hwΩ => ?_⟩
        · rcases fin2_cases o' with rfl | rfl
          · rw [b.hD0_eq]; exact hP_eq ▸ (ht.2.2.2.2 (BandSphere.top n)).2.2
          · exact (ho' rfl).elim
        · have hin2 := out.hG2_mem_inG2 k2 w (hP_eq.symm ▸ hw) hwΩ
          rw [b.hports1_eq]
          simp [hin2]
    obtain ⟨fg_a, hfg_lt, hfg_Ω, hfg_Cg, hfg_first, hfg_path, hfg_disj_other, hPa_Ω_port⟩ := hfg_pack
    by_cases hm_lt_fg : m < fg_a
    · -- Case 1: `m < fg_a`. `v ∈ ((P a).subpath 0 fg_a).verts`, so `o_a = o` and no earlier
      -- terminal.
      have hv_on_sub : v ∈ ((P a).subpath 0 fg_a).verts :=
        (Path.mem_subpath_verts_iff (Nat.zero_le fg_a) hfg_lt v).mpr ⟨m, Nat.zero_le m, le_of_lt hm_lt_fg, hm_ltP, hv_eqP⟩
      have ho_eq : o_a = o := by
        by_contra hne
        have hsub_path_S : ((P a).subpath 0 fg_a).IsPathIn S.graph {w | w < S.graph.n} {e | e < S.graph.m} :=
          Path.subpath_isPathIn (hP.1 a).1.1 (Nat.zero_le fg_a) hfg_lt
        have hsub_first : ((P a).subpath 0 fg_a).first ∈ S.sites := by
          rw [Path.subpath_first (Nat.zero_le fg_a) hfg_lt]
          have hpos := List.length_pos_of_ne_nil (hP.1 a).1.1.1
          have hf : (P a).verts[0]'hpos = (P a).first := by
            unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
          exact hf ▸ (hP.1 a).1.2.1
        have hsub_edges : ∀ e ∈ ((P a).subpath 0 fg_a).edges,
            e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' out.rect.E_rect :=
          fun e he => Or.inl (by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
            exact (hfg_path.2.2.2.2 ⟨idx, hidx⟩).choose_spec.1)
        have hv_not_top := (b.hpath_miss_top o ((P a).subpath 0 fg_a) hsub_path_S hsub_first hsub_edges
          (hfg_disj_other o (Ne.symm hne))).1 v hv_on_sub
        exact hv_not_top ((b.sph o).insideV_mono (Fin.le_last i) hv_in)
      subst ho_eq
      refine ⟨ho_a, m, hm_ltP, by rw [List.getD_eq_getElem _ _ hm_ltP]; exact hv_eqP, Or.inl fun q' hq' hport => ?_⟩
      have hq'_lt : q' < (P a).verts.length := Nat.lt_trans hq' hm_ltP
      rw [List.getD_eq_getElem _ _ hq'_lt] at hport
      have hq'_Og : (P a).verts[q']'hq'_lt ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts :=
        hfg_path.2.2.2.1 _ ((Path.mem_subpath_verts_iff (Nat.zero_le fg_a) hfg_lt _).mpr
          ⟨q', Nat.zero_le q', le_of_lt (Nat.lt_trans hq' hm_lt_fg), hq'_lt, rfl⟩)
      have hq'_Ig : (P a).verts[q']'hq'_lt ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
        hVout_Ig _ (b.ports_Vout o_a _ hport)
      have hq'_Ω : (P a).verts[q']'hq'_lt ∈ rc.Ω_g := (rc.hΩ_track _).mpr (hIO_inter ▸ ⟨hq'_Ig, hq'_Og⟩)
      exact hfg_first q' (Nat.lt_trans hq' hm_lt_fg) hq'_Ω
    · -- Case 2: `fg_a ≤ m ≤ extra.bR rIdx`. Since `v ∉ I(Γ_g)`, `fg_a < m`; from the last
      -- `I(Γ_g)`-vertex `t₀ ∈ [fg_a, m)` to `m`, `(P a).subpath t₀ m` runs in `O(Γ_g) ∩ C_g`
      -- starting at a terminal of `sph o_a` and missing `D_1`, hence lands in
      -- `(b.sph o_a).insideV 0`.
      have hfg_lt_m : fg_a < m := by
        by_cases heq : m = fg_a
        · subst heq; exact (hv_notIg (hv_eqP ▸ Or.inl (Or.inl ((rc.hΩ_track _).mp hfg_Ω)))).elim
        · wr_omega
      let inSet : Finset ℕ := (Finset.range m).filter fun t =>
        ∃ ht : t < m, (P a).verts[t]'(Nat.lt_trans ht hm_ltP) ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts
      have hinSet_ne : inSet.Nonempty := ⟨fg_a, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hfg_lt_m, hfg_lt_m, Or.inl (Or.inl ((rc.hΩ_track _).mp hfg_Ω))⟩⟩
      let t₀ : ℕ := inSet.max' hinSet_ne
      have ht₀_mem := Finset.mem_filter.mp (Finset.max'_mem inSet hinSet_ne)
      have ht₀_lt_m : t₀ < m := Finset.mem_range.mp ht₀_mem.1
      have ht₀_Ig : (P a).verts[t₀]'(Nat.lt_trans ht₀_lt_m hm_ltP) ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
        ht₀_mem.2.2
      have hfg_le_t₀ : fg_a ≤ t₀ := Finset.le_max' inSet fg_a (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hfg_lt_m, hfg_lt_m, Or.inl (Or.inl ((rc.hΩ_track _).mp hfg_Ω))⟩)
      have hpost_notIg : ∀ t (ht : t ≤ m), t₀ < t →
          (P a).verts[t]'(Nat.lt_of_le_of_lt ht hm_ltP) ∉ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
        intro t ht hgt hIg
        rcases lt_or_eq_of_le ht with hlt | rfl
        · have hle := Finset.le_max' inSet t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, hIg⟩)
          wr_omega
        · exact hv_notIg (hv_eqP ▸ hIg)
      let Q' := (P a).subpath t₀ m
      have hQ'_path : Q'.IsPathIn S.graph {w | w < S.graph.n} {e | e < S.graph.m} :=
        Path.subpath_isPathIn (hP.1 a).1.1 (le_of_lt ht₀_lt_m) hm_ltP
      have hQ'_len : 2 ≤ Q'.verts.length := by
        have hQ'_vlen : Q'.verts.length = m - t₀ + 1 := Path.subpath_verts_length (P a) t₀ m
        wr_omega
      have hQ'_edges_Og : ∀ e ∈ Q'.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
        intro e he
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        have he_lt_Q : k < Q'.edges.length := hk
        obtain ⟨he_m, -, hjoin⟩ := hQ'_path.2.2.2.2 ⟨k, he_lt_Q⟩
        have hQ_vlen : Q'.verts.length = m - t₀ + 1 := Path.subpath_verts_length (P a) t₀ m
        have hk_lt : k < m - t₀ := by have := hQ'_path.2.2.1; wr_omega
        have hk1_lt : k + 1 < Q'.verts.length := by wr_omega
        have hget1 : Q'.verts.getD (k + 1) 0 = (P a).verts[t₀ + (k + 1)]'(by wr_omega) := by
          rw [List.getD_eq_getElem _ _ hk1_lt]
          exact Path.subpath_verts_getElem (by wr_omega) (by wr_omega)
        have hnotIg_e : Q'.edges[k]'he_lt_Q ∉ (T.innerSubgraph arcChoice rc.Γ_g).edges := fun heI => by
          obtain ⟨_, h1I, h2I⟩ := hIO_subI.2 _ heI
          rw [hget1] at hjoin
          rcases hjoin with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact hpost_notIg (t₀ + (k + 1)) (by wr_omega) (by wr_omega) (hb ▸ h2I)
          · exact hpost_notIg (t₀ + (k + 1)) (by wr_omega) (by wr_omega) (ha ▸ h1I)
        have hun : Q'.edges[k]'he_lt_Q ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪
            (T.outerSubgraph arcChoice rc.Γ_g).edges := by
          rw [hIO_covE]; exact he_m
        exact hun.resolve_left hnotIg_e
      have ht₀_Og : (P a).verts[t₀]'(Nat.lt_trans ht₀_lt_m hm_ltP) ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
        have h0_lt : 0 < Q'.edges.length := by have := hQ'_path.2.2.1; wr_omega
        have he0 := hQ'_edges_Og _ (List.getElem_mem h0_lt)
        obtain ⟨_, h1O, h2O⟩ := hIO_subO.2 _ he0
        obtain ⟨_, -, hjoin⟩ := hQ'_path.2.2.2.2 ⟨0, h0_lt⟩
        have hget0 : Q'.verts.getD 0 0 = (P a).verts[t₀]'(Nat.lt_trans ht₀_lt_m hm_ltP) := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]
          have hsub0 : Q'.verts[0]'(by wr_omega) = (P a).verts[t₀ + 0]'(by wr_omega) :=
            Path.subpath_verts_getElem (by wr_omega) (by wr_omega)
          exact hsub0.trans (by congr 1)
        rw [hget0] at hjoin
        rcases hjoin with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha ▸ h1O
        · exact hb ▸ h2O
      have ht₀_Ω : (P a).verts[t₀]'(Nat.lt_trans ht₀_lt_m hm_ltP) ∈ rc.Ω_g :=
        (rc.hΩ_track _).mpr (hIO_inter ▸ ⟨ht₀_Ig, ht₀_Og⟩)
      have hQ'_first_port : Q'.first ∈ (b.sph o_a).ports := by
        rw [Path.subpath_first (le_of_lt ht₀_lt_m) hm_ltP]
        exact hPa_Ω_port _ (List.getElem_mem _) ht₀_Ω
      obtain ⟨b0, b1, _, _, hCg_iff, _⟩ := (hP.1 a).2 g
      have h1 : b0 ≤ fg_a := ((hCg_iff ⟨fg_a, hfg_lt⟩).mp hfg_Cg).1
      have h2 : extra.bR rIdx ≤ b1 := ((hCg_iff ⟨extra.bR rIdx, hbR_ltP⟩).mp hbR_CgP).2
      have hQ'_disj_D0 : Disjoint {w | w ∈ Q'.verts} {w | w ∈ ((b.sph o_a).D ⟨0, by wr_omega⟩).verts} := by
        rw [Set.disjoint_left]
        intro w hwQ hwD
        obtain ⟨t, ht1, ht2, ht_lt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt ht₀_lt_m) hm_ltP w).mp hwQ
        have ht_Cg : (P a).verts[t]'ht_lt ∈ (C g).verts :=
          (hCg_iff ⟨t, ht_lt⟩).mpr ⟨show b0 ≤ t by wr_omega, show t ≤ b1 by wr_omega⟩
        have ht_Gd : (P a).verts[t]'ht_lt ∈ (Gd[jf]).verts :=
          hpref_in_Gd t (le_trans ht2 hm_le)
        have hg_ne_g1 : g ≠ ⟨g.1 + 1 + 0, planarMergeRingLt (by wr_omega : 0 < 3 * n + 2) (bandStep_g_room hn hc)⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [g] at this; wr_omega
        rcases fin2_cases o_a with rfl | rfl
        · rw [b.hD0_eq] at hwD
          rcases (out.hD_parts ⟨0, by wr_omega⟩).1 _ hwD with hCg1 | hP_rail
          · exact Set.disjoint_left.mp (hN.disjoint _ _ hg_ne_g1) ht_Cg hCg1
          · exact Set.disjoint_left.mp (inp.hguards_miss_P (Gd[jf]) (List.getElem_mem jf.2) _) ht_Gd hP_rail
        · rw [b.hD1_eq] at hwD
          rcases (out.hD_parts ⟨0, by wr_omega⟩).2 _ hwD with hCg1 | hP_rail
          · exact Set.disjoint_left.mp (hN.disjoint _ _ hg_ne_g1) ht_Cg hCg1
          · exact Set.disjoint_left.mp (inp.hguards_miss_P (Gd[jf]) (List.getElem_mem jf.2) _) ht_Gd hP_rail
      have hv_in_Q' : v ∈ Q'.verts :=
        (Path.mem_subpath_verts_iff (le_of_lt ht₀_lt_m) hm_ltP v).mpr ⟨m, le_of_lt ht₀_lt_m, le_refl m, hm_ltP, hv_eqP⟩
      have hv_in0_oa : v ∈ (b.sph o_a).insideV ⟨0, by wr_omega⟩ :=
        b.hpath_in_lvl0 o_a Q' hQ'_path hQ'_len hQ'_first_port (fun e he => Or.inl (hQ'_edges_Og e he)) hQ'_disj_D0 v hv_in_Q'
      have ho_eq : o_a = o := by
        by_contra hne
        exact Set.disjoint_left.mp (b.top_disj o_a o hne)
          ((b.sph o_a).insideV_mono (Fin.le_last _) hv_in0_oa)
          ((b.sph o).insideV_mono (Fin.le_last _) hv_in)
      subst ho_eq
      exact ⟨ho_a, m, hm_ltP, by rw [List.getD_eq_getElem _ _ hm_ltP]; exact hv_eqP, Or.inr hv_in0_oa⟩
  -- Main case split on `v ∈ (Gd.getD j ⟨[], []⟩).verts`:
  intro j hj o i v hv_gd hv_in
  have hj_gd : j < Gd.length := inp.hGd_len.symm ▸ hj
  let jf : Fin Gd.length := ⟨j, hj_gd⟩
  have hgd_eq : Gd.getD j ⟨[], []⟩ = Gd[jf] := List.getD_eq_getElem Gd ⟨[], []⟩ hj_gd
  rw [hgd_eq] at hv_gd
  have hv_noZ : v ∉ out.Z1 := insideV_not_mem_Z (b.sph_Z o) hv_in
  have hv_notR : v ∉ rc.emb.vEmb '' out.rect.V_rect :=
    (out.hguards_miss_rect (Gd[jf]) (List.getElem_mem hj_gd)).1 v hv_gd
  by_cases hv_Ig : v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts
  · left; rw [b.hVout_def]; exact Or.inl (Or.inl ⟨hv_Ig, hv_noZ, hv_notR⟩)
  · right
    obtain ⟨idx, hidx, hv_idx⟩ := List.mem_iff_getElem.mp hv_gd
    have hglen := extra.hgLen jf
    obtain ⟨h1, h2, hfirst_g, hlast_g⟩ := inp.hGd_ends jf
    have hga := hgpairs_gap _ (List.getElem_mem hj)
    by_cases hpref : idx ≤ extra.bR (extra.gA jf)
    · obtain ⟨hqm, hpm⟩ := extra.hgPref jf idx hpref
      have hR_eq : inp.R_crop (extra.gA jf) = P ⟨(gpairs[j]'hj).1, h1⟩ := by
        obtain ⟨a0, ha0⟩ := inp.hR_crop_isP (extra.gA jf)
        have h0 := extra.hgPref jf 0 (Nat.zero_le _)
        have hpos_g : 0 < (Gd[jf]).verts.length := by wr_omega
        have hpos_r : 0 < (inp.R_crop (extra.gA jf)).verts.length := List.length_pos_of_ne_nil (inp.hR_orth _).1.1.1
        have hf1 : (Gd[jf]).verts[0]'hpos_g = (Gd[jf]).first := by
          unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_g]; rfl
        have hf2 : (inp.R_crop (extra.gA jf)).verts[0]'hpos_r = (inp.R_crop (extra.gA jf)).first := by
          unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_r]; rfl
        have hfeq : (P a0).first = (P ⟨(gpairs[j]'hj).1, h1⟩).first := by
          rw [← ha0, ← hf2, ← h0.2, hf1, hfirst_g]
        have ha_eq : a0 = ⟨(gpairs[j]'hj).1, h1⟩ := by
          by_contra hne
          have hpos_a0 := List.length_pos_of_ne_nil (hP.1 a0).1.1.1
          have hpos_p1 := List.length_pos_of_ne_nil (hP.1 ⟨(gpairs[j]'hj).1, h1⟩).1.1.1
          have hm1 : (P a0).first ∈ (P a0).verts := by
            unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_a0]; exact List.getElem_mem hpos_a0
          have hm2 : (P ⟨(gpairs[j]'hj).1, h1⟩).first ∈ (P ⟨(gpairs[j]'hj).1, h1⟩).verts := by
            unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_p1]; exact List.getElem_mem hpos_p1
          exact Set.disjoint_left.mp (hP.2.1 _ _ hne) hm1 (hfeq ▸ hm2)
        rw [ha0, ha_eq]
      have hres := hprefix_case jf o i v hv_in hv_Ig ⟨(gpairs[j]'hj).1, h1⟩ (extra.gA jf) hR_eq hga.1
        (fun t ht => by
          obtain ⟨hqm', hpm'⟩ := extra.hgPref jf t ht
          have ht_ltR : t < (inp.R_crop (extra.gA jf)).verts.length := Nat.lt_of_le_of_lt ht (extra.hbR _)
          rw [path_verts_getElem_congr hR_eq.symm (Nat.lt_of_le_of_lt ht (hR_eq ▸ extra.hbR _)) ht_ltR, ← hpm']
          exact List.getElem_mem hqm')
        idx hpref (by have := extra.hbR (extra.gA jf); wr_omega) (hpm.symm.trans hv_idx)
      exact ⟨(gpairs[j]'hj).1, List.mem_cons_self, h1, hres⟩
    · by_cases hsuff : (Gd[jf]).verts.length - 1 - extra.bR (extra.gB jf) ≤ idx
      · let m := (Gd[jf]).verts.length - 1 - idx
        have hm_le : m ≤ extra.bR (extra.gB jf) := by wr_omega
        obtain ⟨hqm, hsm⟩ := extra.hgSuff jf m hm_le
        have hidx_eq : (Gd[jf]).verts.length - 1 - m = idx := by wr_omega
        have hR_eq : inp.R_crop (extra.gB jf) = P ⟨(gpairs[j]'hj).2, h2⟩ := by
          obtain ⟨b0, hb0⟩ := inp.hR_crop_isP (extra.gB jf)
          have h0 := extra.hgSuff jf 0 (Nat.zero_le _)
          have hpos_g : 0 < (Gd[jf]).verts.length := by wr_omega
          have hpos_r : 0 < (inp.R_crop (extra.gB jf)).verts.length := List.length_pos_of_ne_nil (inp.hR_orth _).1.1.1
          have hl1 : (Gd[jf]).verts[(Gd[jf]).verts.length - 1 - 0]'(by wr_omega) = (Gd[jf]).last := by
            unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; simp
          have hf2 : (inp.R_crop (extra.gB jf)).verts[0]'hpos_r = (inp.R_crop (extra.gB jf)).first := by
            unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_r]; rfl
          have hfeq : (P b0).first = (P ⟨(gpairs[j]'hj).2, h2⟩).first := by
            rw [← hb0, ← hf2, ← h0.2, hl1, hlast_g]
          have hb_eq : b0 = ⟨(gpairs[j]'hj).2, h2⟩ := by
            by_contra hne
            have hpos_b0 := List.length_pos_of_ne_nil (hP.1 b0).1.1.1
            have hpos_p2 := List.length_pos_of_ne_nil (hP.1 ⟨(gpairs[j]'hj).2, h2⟩).1.1.1
            have hm1 : (P b0).first ∈ (P b0).verts := by
              unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_b0]; exact List.getElem_mem hpos_b0
            have hm2 : (P ⟨(gpairs[j]'hj).2, h2⟩).first ∈ (P ⟨(gpairs[j]'hj).2, h2⟩).verts := by
              unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_p2]; exact List.getElem_mem hpos_p2
            exact Set.disjoint_left.mp (hP.2.1 _ _ hne) hm1 (hfeq ▸ hm2)
          rw [hb0, hb_eq]
        have hveq' : (inp.R_crop (extra.gB jf)).verts[m]'(by have := extra.hbR (extra.gB jf); wr_omega) = v := by
          rw [← hsm]; convert hv_idx using 2
        have hres := hprefix_case jf o i v hv_in hv_Ig ⟨(gpairs[j]'hj).2, h2⟩ (extra.gB jf) hR_eq hga.2
          (fun t ht => by
            obtain ⟨hqm', hsm'⟩ := extra.hgSuff jf t ht
            have ht_ltR : t < (inp.R_crop (extra.gB jf)).verts.length := Nat.lt_of_le_of_lt ht (extra.hbR _)
            rw [path_verts_getElem_congr hR_eq.symm (Nat.lt_of_le_of_lt ht (hR_eq ▸ extra.hbR _)) ht_ltR, ← hsm']
            exact List.getElem_mem _)
          m hm_le (by have := extra.hbR (extra.gB jf); wr_omega) hveq'
        exact ⟨(gpairs[j]'hj).2, List.mem_cons_of_mem _ List.mem_cons_self, h2, hres⟩
      · exfalso
        have hv_sub : v ∈ ((Gd[jf]).subpath (extra.bR (extra.gA jf)) ((Gd[jf]).verts.length - 1 - extra.bR (extra.gB jf))).verts :=
          (Path.mem_subpath_verts_iff (by wr_omega) (by wr_omega) v).mpr ⟨idx, by wr_omega, by wr_omega, hidx, hv_idx⟩
        rw [← extra.hgSub_push jf] at hv_sub
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv_sub
        exact hv_Ig ((rc.emb.hv_img _).mpr ⟨u, (extra.hgSub_p jf).2.2.2.1 u hu, rfl⟩)

/-! ## Public exports: `BandSphereData` and `picture_children` for `BandKind.planar` -/

@[expose] public section

/-- The computable constant `D(p)` for the planar band step (`AA^R`, Lemma 10.7). -/
def lemma107PlanarD : ℕ → ℕ := wallBandStepD

/-- `lemma107PlanarD` is computable. -/
theorem lemma107PlanarD_comp : Computable lemma107PlanarD := wallBandStepD_computable

/-- `r > 0` whenever `10 ≤ n` and `lemma107PlanarD p * n ≤ r`. -/
theorem lemma107Planar_r_pos {p n r : ℕ} (hn : 10 ≤ n) (hr : lemma107PlanarD p * n ≤ r) : 0 < r := by
  have hD : 1 ≤ wallBandStepD p := by
    unfold wallBandStepD bandStepD; have := le_max_right p (Wall.lemma106L p + 8 * Wall.lemma106A p + 8); wr_omega
  have hmul : 1 * 10 ≤ wallBandStepD p * n := Nat.mul_le_mul hD hn
  have hr' : wallBandStepD p * n ≤ r := hr
  wr_omega

/-- Unique last-contact specification on a path `q` against a boundary list `Ω`
(matching `BandAlgoCropMath.lastIdxInMask_eq_unique`). -/
def IsLastContact (q : Path) (Ω : List ℕ) (b : ℕ) : Prop :=
  ∃ hb : b < q.verts.length, q.verts[b]'hb ∈ Ω ∧
    ∀ k (hk : k < q.verts.length), b < k → q.verts[k]'hk ∉ Ω

/-- Explicit restricted X-boundary on `Ω` from the radial path last-contact map `bRay`
(matching `BandAlgoCropMath.cropBanksDet`). -/
def planarCropBankX {K r : ℕ} (hr : 0 < r) (P : Fin K → Path)
    (blk : Fin (BandKind.planar.blocks * r) → Fin K) (Ω : List ℕ) (bRay : Fin K → ℕ) : List ℕ :=
  let x0_v := (P (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
    (bRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)) 0
  let xM_v := (P (blk ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
    (bRay (blk ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩)) 0
  let L_Ω := Ω.rotate (Ω.idxOf x0_v)
  L_Ω.take (L_Ω.idxOf xM_v + 1)

/-- Explicit restricted Y-boundary on `Ω` from the radial path last-contact map `bRay`
(matching `BandAlgoCropMath.cropBanksDet`). -/
def planarCropBankY {K r : ℕ} (hr : 0 < r) (P : Fin K → Path)
    (blk : Fin (BandKind.planar.blocks * r) → Fin K) (Ω : List ℕ) (bRay : Fin K → ℕ) : List ℕ :=
  let x0_v := (P (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
    (bRay (blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)) 0
  let yM_v := (P (blk ⟨r, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
    (bRay (blk ⟨r, by simp [BandKind.blocks]; wr_omega⟩)) 0
  let y0_v := (P (blk ⟨2 * r - 1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
    (bRay (blk ⟨2 * r - 1, by simp [BandKind.blocks]; wr_omega⟩)) 0
  let L_Ω := Ω.rotate (Ω.idxOf x0_v)
  (L_Ω.drop (L_Ω.idxOf yM_v)).take (L_Ω.idxOf y0_v - L_Ω.idxOf yM_v + 1)

end

/-- Assemble `BandSphereData` directly from a `PlanarStepInputs`, `PlanarBandStepOutput`, and
`PlanarBandStepExtra`, preserving exact identities with `out`. -/
private theorem buildPlanarBandSphereData_of_out
    {p n : ℕ} (hn : 10 ≤ n)
    {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + lemma107PlanarD p * n < s)
    (r : ℕ) (blk : Fin (BandKind.planar.blocks * r) → Fin K)
    (L Gd : List Path) (gpairs : List (ℕ × ℕ))
    (hout : ∀ x ∈ gpairs, OutsideBanks r blk x.1 ∧ OutsideBanks r blk x.2)
    (nG : Fin BandKind.planar.openings → ℕ)
    (gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    (hin : ∀ o k, BandKind.planar.InGap r blk o.1 (gap o k).1)
    (inp : PlanarStepInputs T hR arcChoice hn hs hN P c hc r blk L Gd gpairs)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 Gd)
    (extra : PlanarBandStepExtra T hR arcChoice hn hs hN hc
      inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop Gd out) :
    ∃ d : BandSphereData lemma107PlanarD p n T hR arcChoice hN P c.1 .planar r blk L Gd gpairs nG gap,
      d.Z = out.Z1 ∧
      d.g = c.1 + Wall.lemma106L p + 1 ∧
      d.Vout =
        {v | v ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).verts ∧ v ∉ out.Z1 ∧
          v ∉ out.rc.emb.vEmb '' out.rect.V_rect} ∪
        {v | v ∈ (d.sph ⟨0, by decide⟩).ports} ∪ {v | v ∈ (d.sph ⟨1, by decide⟩).ports} ∧
      d.Eout =
        {e | ∃ h : e < S.graph.m, e ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).edges ∧
          (S.graph.edge ⟨e, h⟩).1 ∉ out.Z1 ∧ (S.graph.edge ⟨e, h⟩).2 ∉ out.Z1 ∧
          e ∉ out.rc.emb.eEmb '' out.rect.E_rect} ∧
      (∀ t : Fin n, d.sel ⟨0, by decide⟩ t = out.sel ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩) ∧
      (d.sph ⟨0, by decide⟩).ports =
        [out.rc.emb.vEmb out.rect.xR] ++ out.rect.inR.map out.rc.emb.vEmb ++
        [out.rc.emb.vEmb out.rect.yR] ++ out.inG1.reverse ∧
      (d.sph ⟨1, by decide⟩).ports =
        [out.rc.emb.vEmb out.rect.y1] ++ out.rect.inL.map out.rc.emb.vEmb ++
        [out.rc.emb.vEmb out.rect.x1] ++ out.inG2.reverse ∧
      (∀ o : Fin BandKind.planar.openings, ∀ v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts,
        v ∈ ((d.sph o).D (BandSphere.top n)).verts →
        (out.rbm.rb.M_ref.IsNode v ↔ (d.sph o).M.IsNode v)) := by
  classical
  let o0 : Fin BandKind.planar.openings := ⟨0, by decide⟩
  let o1 : Fin BandKind.planar.openings := ⟨1, by decide⟩
  obtain ⟨b⟩ := buildPlanarBandSphereBundle T hR hCyl arcChoice hn hs hN hc
    inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2 inp.R_crop Gd out extra
  let g_val : ℕ := c.1 + Wall.lemma106L p + 1
  let g_fin : Fin s := ⟨g_val, bandStep_g_lt hn hc⟩
  let top : Fin (3 * n + 2) := BandSphere.top n
  -- Embed caller's `gap o0` / `gap o1` into `Fin inp.g1` / `Fin inp.g2`:
  have hgap0_ex : ∀ k : Fin (nG o0), ∃ j : Fin inp.g1, inp.idxG1 j = gap o0 k :=
    fun k => (inp.hidxG1_iff (gap o0 k)).mp (hin o0 k)
  have hgap1_ex : ∀ k : Fin (nG o1), ∃ j : Fin inp.g2, inp.idxG2 j = gap o1 k :=
    fun k => (inp.hidxG2_iff (gap o1 k)).mp (hin o1 k)
  let idx0 : Fin (nG o0) → Fin inp.g1 := fun k => (hgap0_ex k).choose
  let idx1 : Fin (nG o1) → Fin inp.g2 := fun k => (hgap1_ex k).choose
  have hidx0_eq : ∀ k, inp.idxG1 (idx0 k) = gap o0 k := fun k => (hgap0_ex k).choose_spec
  have hidx1_eq : ∀ k, inp.idxG2 (idx1 k) = gap o1 k := fun k => (hgap1_ex k).choose_spec
  have hrad0_eq : ∀ k, inp.radG1 (idx0 k) = P (gap o0 k) := fun k => by rw [inp.hradG1_eq, hidx0_eq]
  have hrad1_eq : ∀ k, inp.radG2 (idx1 k) = P (gap o1 k) := fun k => by rw [inp.hradG2_eq, hidx1_eq]
  have hidx0_mono : StrictMono idx0 := fun a b hab => by
    by_contra hle; have hge : idx0 b ≤ idx0 a := not_lt.mp hle
    have := inp.hidxG1_mono.monotone hge; rw [hidx0_eq, hidx0_eq] at this
    exact not_lt_of_ge this (hgap o0 hab)
  have hidx1_mono : StrictMono idx1 := fun a b hab => by
    by_contra hle; have hge : idx1 b ≤ idx1 a := not_lt.mp hle
    have := inp.hidxG2_mono.monotone hge; rw [hidx1_eq, hidx1_eq] at this
    exact not_lt_of_ge this (hgap o1 hab)
  -- `cut o k` and `enter o k := 0`:
  let cut : (o : Fin 2) → Fin (nG o) → ℕ := fun o =>
    match o with
    | ⟨0, _⟩ => fun k => out.fg1 (idx0 k)
    | ⟨1, _⟩ => fun k => out.fg2 (idx1 k)
  have hcut_lt : ∀ o k, cut o k < (P (gap o k)).verts.length := fun o k => by
    rcases fin2_cases o with rfl | rfl
    · exact hrad0_eq k ▸ out.hfg1 (idx0 k)
    · exact hrad1_eq k ▸ out.hfg2 (idx1 k)
  -- Unified gap radial path trim pack for both openings:
  have htrim_o : ∀ o k,
      let Psub := (P (gap o k)).subpath 0 (cut o k)
      (P (gap o k)).verts[cut o k]'(hcut_lt o k) ∈ (b.sph o).ports ∧
      (P (gap o k)).verts[cut o k]'(hcut_lt o k) ∈ (C g_fin).verts ∧
      (∀ t (ht : t < cut o k), (P (gap o k)).verts[t]'(Nat.lt_trans ht (hcut_lt o k)) ∉ out.rc.Ω_g) ∧
      Psub.IsPathIn S.graph (T.outerSubgraph arcChoice out.rc.Γ_g).verts (T.outerSubgraph arcChoice out.rc.Γ_g).edges ∧
      (∀ i : Fin (3 * n + 2),
        IsOrthogonalToCycle Psub ((b.sph o).D i) ∧
        (∀ v, (v ∈ Psub.verts ∧ v ∈ ((b.sph o).D i).verts) ↔
          (v ∈ (P (gap o k)).verts ∧ v ∈ (C ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts)) ∧
        ∀ o' : Fin 2, o' ≠ o → Disjoint {v | v ∈ Psub.verts} {v | v ∈ ((b.sph o').D i).verts}) := by
    intro o k
    rcases fin2_cases o with rfl | rfl
    · have ht := out.hG1_trim (idx0 k)
      have hinG1 := out.hG1_inG1 (idx0 k)
      have hpeq := hrad0_eq k
      refine ⟨?_, ?_, ?_, ?_, fun i => ⟨?_, fun v => ?_, fun o' ho' => ?_⟩⟩
      · rw [b.hports0_eq]; simp only [List.mem_append, List.mem_reverse]
        right; exact path_verts_getElem_congr hpeq (out.hfg1 (idx0 k)) (hcut_lt 0 k) ▸ hinG1
      · exact path_verts_getElem_congr hpeq (out.hfg1 (idx0 k)) (hcut_lt 0 k) ▸ ht.2.1
      · intro t ht'
        exact path_verts_getElem_congr hpeq (Nat.lt_trans ht' (out.hfg1 (idx0 k))) (Nat.lt_trans ht' (hcut_lt 0 k)) ▸ ht.2.2.1 t ht'
      · exact hpeq ▸ ht.2.2.2.1
      · rw [b.hD0_eq]; exact hpeq ▸ (ht.2.2.2.2 i).1
      · rw [b.hD0_eq]
        have hring_eq : (⟨g_val + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) =
            ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
        have h := (ht.2.2.2.2 i).2.1 v; rw [hring_eq] at h; exact hpeq ▸ h
      · rcases fin2_cases o' with rfl | rfl
        · exact (ho' rfl).elim
        · rw [b.hD1_eq]; exact hpeq ▸ (ht.2.2.2.2 i).2.2
    · have ht := out.hG2_trim (idx1 k)
      have hinG2 := out.hG2_inG2 (idx1 k)
      have hpeq := hrad1_eq k
      refine ⟨?_, ?_, ?_, ?_, fun i => ⟨?_, fun v => ?_, fun o' ho' => ?_⟩⟩
      · rw [b.hports1_eq]; simp only [List.mem_append, List.mem_reverse]
        right; exact path_verts_getElem_congr hpeq (out.hfg2 (idx1 k)) (hcut_lt 1 k) ▸ hinG2
      · exact path_verts_getElem_congr hpeq (out.hfg2 (idx1 k)) (hcut_lt 1 k) ▸ ht.2.1
      · intro t ht'
        exact path_verts_getElem_congr hpeq (Nat.lt_trans ht' (out.hfg2 (idx1 k))) (Nat.lt_trans ht' (hcut_lt 1 k)) ▸ ht.2.2.1 t ht'
      · exact hpeq ▸ ht.2.2.2.1
      · rw [b.hD1_eq]; exact hpeq ▸ (ht.2.2.2.2 i).1
      · rw [b.hD1_eq]
        have hring_eq : (⟨g_val + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) =
            ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
        have h := (ht.2.2.2.2 i).2.1 v; rw [hring_eq] at h; exact hpeq ▸ h
      · rcases fin2_cases o' with rfl | rfl
        · rw [b.hD0_eq]; exact hpeq ▸ (ht.2.2.2.2 i).2.2
        · exact (ho' rfl).elim
  -- Helper: every terminal of `b.sph o'` lies in `I(rc.Γ_g)`:
  have hΓg_cyc : T.map.IsCycle out.rc.Γ_g :=
    out.rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g_fin) (hN.avoids_center g_fin))
  have hΓg_sep : T.SeparatesCenter out.rc.Γ_g := fun h =>
    hN.separates g_fin ((T.posTrace_sameFaceSide_iff _ _ _).mp (out.rc.hΓ_eq ▸ h))
  obtain ⟨_, _, hIO_inter, _, _, _, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hports_Ig : ∀ (o' : Fin 2) (w : ℕ), w ∈ (b.sph o').ports → w ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).verts :=
    planarBand_ports_in_Ig T hR arcChoice hn hs hN hc out extra b
  -- Every vertex on `P (gap o k)` hitting `C (g + i + 1)` occurs strictly before `cut o k`:
  have hcontacts_o : ∀ o k (i : Fin (3 * n + 2)),
      (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ ((b.sph o).D i).verts ↔
        (P (gap o k)).verts.getD j 0 ∈ (C ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts)) ∧
      ∀ j < (P (gap o k)).verts.length,
        (P (gap o k)).verts.getD j 0 ∈ (C ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩).verts →
        j < cut o k := by
    intro o k i
    have ht := htrim_o o k
    have hPnd := (hP.1 (gap o k)).1.1.2.1
    refine ⟨fun j hjle => ?_, fun j hjlt hC => ?_⟩
    · have hjlt : j < (P (gap o k)).verts.length := Nat.lt_of_le_of_lt hjle (hcut_lt o k)
      rw [List.getD_eq_getElem _ _ hjlt]
      have hmem_sub : (P (gap o k)).verts[j]'hjlt ∈ ((P (gap o k)).subpath 0 (cut o k)).verts :=
        (Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr ⟨j, Nat.zero_le j, hjle, hjlt, rfl⟩
      have hiff := (ht.2.2.2.2 i).2.1 ((P (gap o k)).verts[j]'hjlt)
      exact ⟨fun hD => (hiff.mp ⟨hmem_sub, hD⟩).2, fun hC => (hiff.mpr ⟨List.getElem_mem hjlt, hC⟩).2⟩
    · rw [List.getD_eq_getElem _ _ hjlt] at hC
      have hmem_sub : (P (gap o k)).verts[j]'hjlt ∈ ((P (gap o k)).subpath 0 (cut o k)).verts :=
        ((ht.2.2.2.2 i).2.1 _).mpr ⟨List.getElem_mem hjlt, hC⟩ |>.1
      obtain ⟨q, _, hqle, hqlt, hqeq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mp hmem_sub
      have hqj : q = j := (List.Nodup.getElem_inj_iff hPnd).mp hqeq
      have hjle : j ≤ cut o k := hqj ▸ hqle
      by_contra hge
      have hjeq : j = cut o k := by wr_omega
      subst hjeq
      have hdisj := hN.disjoint g_fin ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩
        (fun h => by have := Fin.mk.inj h; wr_omega)
      exact Set.disjoint_left.mp hdisj ht.2.1 hC
  -- Construct `join o k` as the last index `< cut o k` where `P (gap o k)` hits `(b.sph o).D top` at a node of `R.map`:
  let joinSet (o : Fin 2) (k : Fin (nG o)) : Finset (Fin (cut o k)) :=
    Finset.univ.filter fun j =>
      (P (gap o k)).verts[j.1]'(Nat.lt_trans j.2 (hcut_lt o k)) ∈ ((b.sph o).D top).verts ∧
      R.map.IsNode ((P (gap o k)).verts[j.1]'(Nat.lt_trans j.2 (hcut_lt o k)))
  have hjoinSet_ne : ∀ o k, (joinSet o k).Nonempty := fun o k => by
    let r_top : Fin s := ⟨g_val + top.1 + 1, by have := bandStep_g_room hn hc; dsimp [top, BandSphere.top]; wr_omega⟩
    obtain ⟨j, hjlt, hjC, hjNode⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (hP.1 (gap o k)) r_top
    have hj_lt_cut : j < cut o k := (hcontacts_o o k top).2 j hjlt (by rw [List.getD_eq_getElem _ _ hjlt]; exact hjC)
    have hj_D : (P (gap o k)).verts[j]'hjlt ∈ ((b.sph o).D top).verts := by
      have h := ((hcontacts_o o k top).1 j (le_of_lt hj_lt_cut)).mpr (by rw [List.getD_eq_getElem _ _ hjlt]; exact hjC)
      rwa [List.getD_eq_getElem _ _ hjlt] at h
    exact ⟨⟨j, hj_lt_cut⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_D, hjNode⟩⟩
  let join : (o : Fin 2) → Fin (nG o) → ℕ := fun o k => ((joinSet o k).max' (hjoinSet_ne o k)).1
  have hjoin_lt_cut : ∀ o k, join o k < cut o k := fun o k => ((joinSet o k).max' (hjoinSet_ne o k)).2
  have hjoin_mem : ∀ o k,
      (P (gap o k)).verts[join o k]'(Nat.lt_trans (hjoin_lt_cut o k) (hcut_lt o k)) ∈ ((b.sph o).D top).verts ∧
      R.map.IsNode ((P (gap o k)).verts[join o k]'(Nat.lt_trans (hjoin_lt_cut o k) (hcut_lt o k))) :=
    fun o k => (Finset.mem_filter.mp (Finset.max'_mem (joinSet o k) (hjoinSet_ne o k))).2
  -- Subpath of `P (gap o k)` from `0` to `cut o k` misses the other opening's top inside and lies in `sph o` cells:
  have hgap_path_props : ∀ (o : Fin 2) k,
      (∀ v ∈ ((P (gap o k)).subpath 0 (cut o k)).verts,
        ∀ o' : Fin 2, o' ≠ o → v ∉ (b.sph o').insideV top) ∧
      (∀ e ∈ ((P (gap o k)).subpath 0 (cut o k)).edges,
        ∃ k' : Fin (b.sph o).cells.length, e ∈ (b.sph o).cells[k'].edges) := by
    intro o k
    have ht := htrim_o o k
    let o_other : Fin 2 := if o = 0 then 1 else 0
    have ho_ne : o_other ≠ o := by rcases fin2_cases o with rfl | rfl <;> decide
    have hsub_path_S : ((P (gap o k)).subpath 0 (cut o k)).IsPathIn S.graph {w | w < S.graph.n} {e | e < S.graph.m} :=
      Path.subpath_isPathIn (hP.1 (gap o k)).1.1 (Nat.zero_le _) (hcut_lt o k)
    have hsub_first : ((P (gap o k)).subpath 0 (cut o k)).first ∈ S.sites := by
      rw [Path.subpath_first (Nat.zero_le _) (hcut_lt o k)]
      have hpos := List.length_pos_of_ne_nil (hP.1 (gap o k)).1.1.1
      have hf : (P (gap o k)).verts[0]'hpos = (P (gap o k)).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
      exact hf ▸ (hP.1 (gap o k)).1.2.1
    have hsub_edges : ∀ e ∈ ((P (gap o k)).subpath 0 (cut o k)).edges,
        e ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).edges ∨ e ∈ out.rc.emb.eEmb '' out.rect.E_rect := fun e he =>
      Or.inl (by obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he; exact (ht.2.2.2.1.2.2.2.2 ⟨idx, hidx⟩).choose_spec.1)
    have hpm := b.hpath_miss_top o_other ((P (gap o k)).subpath 0 (cut o k)) hsub_path_S hsub_first hsub_edges
      ((ht.2.2.2.2 top).2.2 o_other ho_ne)
    refine ⟨fun v hv o' ho' => ?_, hpm.2 o ho_ne.symm⟩
    have ho'_eq : o' = o_other := by rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases o' with rfl | rfl <;> simp_all [o_other]
    exact ho'_eq ▸ hpm.1 v hv
  -- Assemble `BandSphereData`:
  exact ⟨{
    Z := out.Z1
    Z_card := le_trans out.hZ1_card (by
      have h := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
      unfold lemma107PlanarD wallBandStepD; wr_omega)
    Z_nonsociety := out.hZ1_sub
    g := g_val
    g_lt := bandStep_g_room hn hc
    crop_lt := by dsimp [g_val]; wr_omega
    g_le := bandStepD_ring_budget (wall_lemma106A_pos p) hn
    Vout := b.Vout, Eout := b.Eout
    Vout_sub := b.Vout_sub, Eout_sub := b.Eout_sub
    sph := b.sph
    contact := b.contact, ports_Vout := b.ports_Vout, sph_Z := b.sph_Z
    cells_Eout := b.cells_Eout, Vout_meet := b.Vout_meet, sites_out := b.sites_out
    top_disj := b.top_disj, foreign := b.foreign
    Dcyc_parts := fun o i v hv => by
      have hring : (⟨c.1 + Wall.lemma106L p + 1 + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) =
          ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩ := Fin.ext (by dsimp [g_val]; wr_omega)
      rcases fin2_cases o with rfl | rfl
      · rw [b.hD0_eq] at hv
        rcases (out.hD_parts i).1 v hv with hC | hP1
        · left; exact hring ▸ hC
        · right; exact ⟨_, inp.hP_paths_mem _, hP1⟩
      · rw [b.hD1_eq] at hv
        rcases (out.hD_parts i).2 v hv with hC | hP2
        · left; exact hring ▸ hC
        · right; exact ⟨_, inp.hP_paths_mem _, hP2⟩
    enclose := b.enclose, enclose_out := b.enclose_out
    cut := cut, join := join, enter := fun _ _ => 0
    enter_le := fun _ _ => Nat.zero_le _
    join_lt_cut := fun o k => ⟨hjoin_lt_cut o k, hcut_lt o k⟩
    cut_opening := fun o k => by
      have ht := htrim_o o k
      rw [List.getD_eq_getElem _ _ (hcut_lt o k)]
      refine ⟨ht.1, ht.2.1, fun j hj o' hport => ?_⟩
      have hjlt : j < (P (gap o k)).verts.length := Nat.lt_trans hj (hcut_lt o k)
      rw [List.getD_eq_getElem _ _ hjlt] at hport
      have hjOg : (P (gap o k)).verts[j]'hjlt ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts :=
        ht.2.2.2.1.2.2.2.1 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr ⟨j, Nat.zero_le j, le_of_lt hj, hjlt, rfl⟩)
      exact ht.2.2.1 j hj ((out.rc.hΩ_track _).mpr (hIO_inter ▸ ⟨hports_Ig o' _ hport, hjOg⟩))
    contacts := hcontacts_o
    ray_off := fun o k j hjle => by
      have hjlt : j < (P (gap o k)).verts.length := Nat.lt_of_le_of_lt hjle (hcut_lt o k)
      rw [List.getD_eq_getElem _ _ hjlt]
      have hmem : (P (gap o k)).verts[j]'hjlt ∈ ((P (gap o k)).subpath 0 (cut o k)).verts :=
        (Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr ⟨j, Nat.zero_le j, hjle, hjlt, rfl⟩
      have hjOg : (P (gap o k)).verts[j]'hjlt ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts :=
        (htrim_o o k).2.2.2.1.2.2.2.1 _ hmem
      exact ⟨fun hz => out.hZ1_miss_Og _ hz hjOg, fun o' ho' => (hgap_path_props o k).1 _ hmem o' ho'⟩
    enter_out := fun o k => by
      have hpos := List.length_pos_of_ne_nil (hP.1 (gap o k)).1.1.1
      have h0 : (P (gap o k)).verts.getD 0 0 = (P (gap o k)).first := by
        rw [List.getD_eq_getElem _ _ hpos]; unfold Path.first
        rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
      rw [h0]
      have hs_ent := b.hsite_enter o _ (hP.1 (gap o k)).1.2.1
      exact ⟨hs_ent.1, Or.inr hs_ent.2⟩
    ray_cells := fun o k => (hgap_path_props o k).2
    ray_orth := fun o k i => ((htrim_o o k).2.2.2.2 i).1
    join_last := fun o k => by
      have hjlt := Nat.lt_trans (hjoin_lt_cut o k) (hcut_lt o k)
      have hjm := hjoin_mem o k
      have hjOg : (P (gap o k)).verts[join o k]'hjlt ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts :=
        (htrim_o o k).2.2.2.1.2.2.2.1 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr
          ⟨join o k, Nat.zero_le _, le_of_lt (hjoin_lt_cut o k), hjlt, rfl⟩)
      have hniff := (b.hnode_Og_iff o _ hjOg hjm.1).1
      rw [List.getD_eq_getElem _ _ hjlt]
      refine ⟨hjm.1, hjm.2, hniff.mp hjm.2, fun j hj_gt hj_le hjD => ?_⟩
      have hj_ltP : j < (P (gap o k)).verts.length := Nat.lt_of_le_of_lt hj_le (hcut_lt o k)
      rw [List.getD_eq_getElem _ _ hj_ltP] at hjD ⊢
      have hj_Og' : (P (gap o k)).verts[j]'hj_ltP ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts :=
        (htrim_o o k).2.2.2.1.2.2.2.1 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) (hcut_lt o k) _).mpr
          ⟨j, Nat.zero_le j, hj_le, hj_ltP, rfl⟩)
      have hj_lt_cut : j < cut o k := by
        have hC := ((hcontacts_o o k top).1 j hj_le).mp (by rw [List.getD_eq_getElem _ _ hj_ltP]; exact hjD)
        exact (hcontacts_o o k top).2 j hj_ltP hC
      have hnotR : ¬ R.map.IsNode ((P (gap o k)).verts[j]'hj_ltP) := fun hnode => by
        have hle := Finset.le_max' (joinSet o k) ⟨j, hj_lt_cut⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD, hnode⟩)
        have : j ≤ join o k := hle; wr_omega
      exact ⟨hnotR, fun hsph => hnotR ((b.hnode_Og_iff o _ hj_Og' hjD).1.mpr hsph)⟩
    gap_order := fun o i => by
      let r_i : Fin s := ⟨g_val + i.1 + 1, by have := i.2; have := bandStep_g_room hn hc; wr_omega⟩
      rcases fin2_cases o with rfl | rfl
      · let w_all : Fin inp.g1 → ℕ := fun j => (firstContactPrefix (inp.radG1 j) (out.D1 i)).last
        have hw_all : ∀ j, w_all j ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧ w_all j ∈ (out.D1 i).verts := fun j => by
          obtain ⟨q, hqlt, hqC, _⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG1_orth j) r_i
          have hmem_sub : (inp.radG1 j).verts[q]'hqlt ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧
              (inp.radG1 j).verts[q]'hqlt ∈ (out.D1 i).verts := by
            have hring_eq : (⟨g_val + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_i := Fin.ext (by dsimp [r_i]; wr_omega)
            exact ((out.hG1_trim j).2.2.2.2 i).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
          obtain ⟨q', _, hq'le, hq'lt, hq'eq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (out.hfg1 j) _).mp hmem_sub.1
          exact firstContactPrefix_last_mem (out.hfg1 j) ⟨q', hq'le, hq'eq ▸ hmem_sub.2⟩
        rw [b.hD0_eq]
        have hsub : (List.ofFn fun k => (firstContactPrefix (P (gap o0 k)) (out.D1 i)).last).Sublist (List.ofFn w_all) := by
          have heq : (List.ofFn fun k => (firstContactPrefix (P (gap o0 k)) (out.D1 i)).last) =
              List.ofFn fun k => w_all (idx0 k) := by
            apply List.ext_getElem (by simp); intro k _ _; simp [w_all, hrad0_eq]
          rw [heq]; exact sublist_ofFn_strictMono idx0 hidx0_mono w_all
        rcases (extra.hgap_order i).1 w_all hw_all with ⟨rot, hrot⟩ | ⟨rot, hrot⟩
        · exact Or.inl ⟨rot, hsub.trans hrot⟩
        · exact Or.inr ⟨rot, hsub.trans hrot⟩
      · let w_all : Fin inp.g2 → ℕ := fun j => (firstContactPrefix (inp.radG2 j) (out.D2 i)).last
        have hw_all : ∀ j, w_all j ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧ w_all j ∈ (out.D2 i).verts := fun j => by
          obtain ⟨q, hqlt, hqC, _⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG2_orth j) r_i
          have hmem_sub : (inp.radG2 j).verts[q]'hqlt ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧
              (inp.radG2 j).verts[q]'hqlt ∈ (out.D2 i).verts := by
            have hring_eq : (⟨g_val + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_i := Fin.ext (by dsimp [r_i]; wr_omega)
            exact ((out.hG2_trim j).2.2.2.2 i).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
          obtain ⟨q', _, hq'le, hq'lt, hq'eq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (out.hfg2 j) _).mp hmem_sub.1
          exact firstContactPrefix_last_mem (out.hfg2 j) ⟨q', hq'le, hq'eq ▸ hmem_sub.2⟩
        rw [b.hD1_eq]
        have hsub : (List.ofFn fun k => (firstContactPrefix (P (gap o1 k)) (out.D2 i)).last).Sublist (List.ofFn w_all) := by
          have heq : (List.ofFn fun k => (firstContactPrefix (P (gap o1 k)) (out.D2 i)).last) =
              List.ofFn fun k => w_all (idx1 k) := by
            apply List.ext_getElem (by simp); intro k _ _; simp [w_all, hrad1_eq]
          rw [heq]; exact sublist_ofFn_strictMono idx1 hidx1_mono w_all
        rcases (extra.hgap_order i).2 w_all hw_all with ⟨rot, hrot⟩ | ⟨rot, hrot⟩
        · exact Or.inl ⟨rot, hsub.trans hrot⟩
        · exact Or.inr ⟨rot, hsub.trans hrot⟩
    leg_outside := fun o k v hv => by
      let r_in : Fin s := ⟨g_val + 3 * n + 1, by have := bandStep_g_room hn hc; wr_omega⟩
      let r_mid : Fin s := ⟨g_val + 3 * n + 2, by have := bandStep_g_room hn hc; wr_omega⟩
      let r_out : Fin s := ⟨g_val + 3 * n + 3, by have := bandStep_g_room hn hc; wr_omega⟩
      have hjlt := Nat.lt_trans (hjoin_lt_cut o k) (hcut_lt o k)
      have hj_mid : (P (gap o k)).verts[join o k]'hjlt ∈ (C r_mid).verts := by
        have h := ((hcontacts_o o k top).1 (join o k) (le_of_lt (hjoin_lt_cut o k))).mp
          (by rw [List.getD_eq_getElem _ _ hjlt]; exact (hjoin_mem o k).1)
        rw [List.getD_eq_getElem _ _ hjlt] at h
        have hring : (⟨g_val + top.1 + 1, by have := top.2; have := bandStep_g_room hn hc; wr_omega⟩ : Fin s) = r_mid :=
          Fin.ext (by dsimp [r_mid, top, BandSphere.top]; wr_omega)
        exact hring ▸ h
      have hleg := orthogonal_leg_split_props T hR hCyl arcChoice hs hN (hP.1 (gap o k))
        (show r_in < r_mid from Fin.mk_lt_mk.mpr (by wr_omega))
        (show r_mid < r_out from Fin.mk_lt_mk.mpr (by wr_omega)) hjlt hj_mid
      exact Set.disjoint_left.mp hleg.2.2.2.2.1 hv
    sel := fun _ t => out.sel ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩
    sel_mono := fun _ a b hab => out.hsel_mono (Fin.mk_lt_mk.mpr (by wr_omega))
    rail_avoid := fun φ t => by
      have hφ0 : φ.1 = 0 := by have := φ.2; simp [BandKind.families] at this; wr_omega
      rw [hφ0]
      have hQ_eq : letterPath L r 0 (out.sel ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩).1 =
          inp.P_paths (out.sel ⟨3 * n + 4 + t.1, by have := t.2; wr_omega⟩) := (inp.hP_paths_eq _).symm
      rw [hQ_eq]
      have hP_path : ∀ i : Fin r, (inp.P_paths i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        fun i => inp.hL_path _ (inp.hP_in_crop i).1
      have hP_first : ∀ i : Fin r, (inp.P_paths i).first ∈ S.sites := fun i => by
        rw [(inp.hP_in_crop i).2.choose_spec.choose_spec.2.2.2.1]; exact (inp.hRadX₀_orth i).1.2.1
      have hra := planarBand_rail_avoid T hR hCyl arcChoice hn hs hN hc inp.P_paths inp.radX₀ inp.radY₀
        inp.radG1 inp.radG2 inp.R_crop Gd hP_path hP_first inp.hP_disj out extra b t
      refine ⟨fun v hv => ⟨(hra.1 v hv).1, (hra.1 v hv).2.1, fun o => ⟨(hra.1 v hv).2.2 o, fun k hvG => ?_⟩⟩, hra.2⟩
      rcases fin2_cases o with rfl | rfl
      · have hG := (out.hmid_G t).1 (idx0 k)
        have hsub : ((P (gap o0 k)).subpath 0 (cut o0 k)).verts = ((inp.radG1 (idx0 k)).subpath 0 (out.fg1 (idx0 k))).verts := by
          rw [hrad0_eq k]
        exact Set.disjoint_left.mp hG hv (hsub ▸ hvG)
      · have hG := (out.hmid_G t).2 (idx1 k)
        have hsub : ((P (gap o1 k)).subpath 0 (cut o1 k)).verts = ((inp.radG2 (idx1 k)).subpath 0 (out.fg2 (idx1 k))).verts := by
          rw [hrad1_eq k]
        exact Set.disjoint_left.mp hG hv (hsub ▸ hvG)
    guard_meets j hj o i v hv hin :=
      planarBand_guard_meets T hR hCyl arcChoice hn hs hN P hP c hc r blk L Gd gpairs
        hout inp out extra b j hj o i v hv hin
    host := b.host, hole := b.hole, host_rend := b.host_rend
    host_euler := b.host_euler
    host_orient := ⟨fun _ => rfl, fun _ => b.host_orient⟩
    hole_inj := b.hole_inj, hole_disj := b.hole_disj, host_ordinary := b.host_ordinary
    rev := b.rev, hole_ports := b.hole_ports, hole_verts := b.hole_verts, hole_edges := b.hole_edges
    top_order := fun o w hw => by
      let r_top : Fin s := ⟨g_val + top.1 + 1, by have := bandStep_g_room hn hc; dsimp [top, BandSphere.top]; wr_omega⟩
      rcases fin2_cases o with rfl | rfl
      · have hex : ∀ j : Fin inp.g1, ∃ v, v ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧
            v ∈ (out.D1 top).verts ∧ out.rbm.rb.M_ref.IsNode v := fun j => by
          obtain ⟨q, hqlt, hqC, hqN⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG1_orth j) r_top
          have hring_eq : (⟨g_val + 1 + top.1, planarMergeRingLt top.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_top := Fin.ext (by dsimp [r_top]; wr_omega)
          have hmem := ((out.hG1_trim j).2.2.2.2 top).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
          have hOg := (out.hG1_trim j).2.2.2.1.2.2.2.1 _ hmem.1
          have hiff := b.hnode_Og_iff 0 _ hOg (b.hD0_eq.symm ▸ hmem.2)
          exact ⟨_, hmem.1, hmem.2, hiff.2.mpr (hiff.1.mp hqN)⟩
        let w_all : Fin inp.g1 → ℕ := fun j =>
          if h : ∃ k : Fin (nG o0), idx0 k = j then w h.choose else (hex j).choose
        have hw_all : ∀ j, w_all j ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts ∧
            w_all j ∈ (out.D1 top).verts ∧ out.rbm.rb.M_ref.IsNode (w_all j) := fun j => by
          dsimp only [w_all]; split_ifs with h
          · have hwk := hw h.choose
            have hkj : idx0 h.choose = j := h.choose_spec
            have hsub : ((P (gap o0 h.choose)).subpath 0 (cut o0 h.choose)).verts =
                ((inp.radG1 (idx0 h.choose)).subpath 0 (out.fg1 (idx0 h.choose))).verts := by
              rw [hrad0_eq h.choose]
            have h1 : w h.choose ∈ ((inp.radG1 (idx0 h.choose)).subpath 0 (out.fg1 (idx0 h.choose))).verts := hsub ▸ hwk.1
            have h2 : w h.choose ∈ (out.D1 top).verts := b.hD0_eq ▸ hwk.2.1
            have hOg := (out.hG1_trim (idx0 h.choose)).2.2.2.1.2.2.2.1 _ h1
            have h1j : w h.choose ∈ ((inp.radG1 j).subpath 0 (out.fg1 j)).verts :=
              Eq.mp (congrArg (fun x => w h.choose ∈ ((inp.radG1 x).subpath 0 (out.fg1 x)).verts) hkj) h1
            exact ⟨h1j, h2, (b.hnode_Og_iff 0 _ hOg hwk.2.1).2.mpr hwk.2.2⟩
          · exact (hex j).choose_spec
        have hsub1 : (List.ofFn w).Sublist (List.ofFn w_all) := by
          have heq : List.ofFn w = List.ofFn fun k : Fin (nG o0) => w_all (idx0 k) := by
            apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; rfl); intro k hk _
            have hk' : k < nG o0 := by rw [List.length_ofFn] at hk; exact hk
            simp only [List.getElem_ofFn, w_all]
            have hexk : ∃ k' : Fin (nG o0), idx0 k' = idx0 ⟨k, hk'⟩ := ⟨⟨k, hk'⟩, rfl⟩
            simp only [hexk, ↓reduceDIte]
            have hceq : hexk.choose = ⟨k, hk'⟩ := hidx0_mono.injective hexk.choose_spec
            exact congrArg w (Fin.ext (congrArg Fin.val hceq.symm))
          rw [heq]; exact sublist_ofFn_strictMono idx0 hidx0_mono w_all
        have hsub2 := (out.hG_ord top).1 w_all hw_all
        rw [b.hole_ports 0, b.hrev0, b.htopList0_eq]
        simpa using hsub1.trans hsub2
      · have hex : ∀ j : Fin inp.g2, ∃ v, v ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧
            v ∈ (out.D2 top).verts ∧ out.rbm.rb.M_ref.IsNode v := fun j => by
          obtain ⟨q, hqlt, hqC, hqN⟩ := radial_hits_ring_node T hR hCyl arcChoice hs hN (inp.hG2_orth j) r_top
          have hring_eq : (⟨g_val + 1 + top.1, planarMergeRingLt top.2 (bandStep_g_room hn hc)⟩ : Fin s) = r_top := Fin.ext (by dsimp [r_top]; wr_omega)
          have hmem := ((out.hG2_trim j).2.2.2.2 top).2.1 _ |>.mpr ⟨List.getElem_mem hqlt, hring_eq.symm ▸ hqC⟩
          have hOg := (out.hG2_trim j).2.2.2.1.2.2.2.1 _ hmem.1
          have hiff := b.hnode_Og_iff 1 _ hOg (b.hD1_eq.symm ▸ hmem.2)
          exact ⟨_, hmem.1, hmem.2, hiff.2.mpr (hiff.1.mp hqN)⟩
        let w_all : Fin inp.g2 → ℕ := fun j =>
          if h : ∃ k : Fin (nG o1), idx1 k = j then w h.choose else (hex j).choose
        have hw_all : ∀ j, w_all j ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts ∧
            w_all j ∈ (out.D2 top).verts ∧ out.rbm.rb.M_ref.IsNode (w_all j) := fun j => by
          dsimp only [w_all]; split_ifs with h
          · have hwk := hw h.choose
            have hkj : idx1 h.choose = j := h.choose_spec
            have hsub : ((P (gap o1 h.choose)).subpath 0 (cut o1 h.choose)).verts =
                ((inp.radG2 (idx1 h.choose)).subpath 0 (out.fg2 (idx1 h.choose))).verts := by
              rw [hrad1_eq h.choose]
            have h1 : w h.choose ∈ ((inp.radG2 (idx1 h.choose)).subpath 0 (out.fg2 (idx1 h.choose))).verts := hsub ▸ hwk.1
            have h2 : w h.choose ∈ (out.D2 top).verts := b.hD1_eq ▸ hwk.2.1
            have hOg := (out.hG2_trim (idx1 h.choose)).2.2.2.1.2.2.2.1 _ h1
            have h1j : w h.choose ∈ ((inp.radG2 j).subpath 0 (out.fg2 j)).verts :=
              Eq.mp (congrArg (fun x => w h.choose ∈ ((inp.radG2 x).subpath 0 (out.fg2 x)).verts) hkj) h1
            exact ⟨h1j, h2, (b.hnode_Og_iff 1 _ hOg hwk.2.1).2.mpr hwk.2.2⟩
          · exact (hex j).choose_spec
        have hsub1 : (List.ofFn w).Sublist (List.ofFn w_all) := by
          have heq : List.ofFn w = List.ofFn fun k : Fin (nG o1) => w_all (idx1 k) := by
            apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; rfl); intro k hk _
            have hk' : k < nG o1 := by rw [List.length_ofFn] at hk; exact hk
            simp only [List.getElem_ofFn, w_all]
            have hexk : ∃ k' : Fin (nG o1), idx1 k' = idx1 ⟨k, hk'⟩ := ⟨⟨k, hk'⟩, rfl⟩
            simp only [hexk, ↓reduceDIte]
            have hceq : hexk.choose = ⟨k, hk'⟩ := hidx1_mono.injective hexk.choose_spec
            exact congrArg w (Fin.ext (congrArg Fin.val hceq.symm))
          rw [heq]; exact sublist_ofFn_strictMono idx1 hidx1_mono w_all
        have hsub2 : (List.ofFn w_all).Sublist (((out.Γ2 top).map fun c => (out.rbm.rb.M_ref.lab c).getD 0).reverse) := by
          simpa using List.reverse_sublist.mpr ((out.hG_ord top).2 w_all hw_all)
        rw [b.hole_ports 1, b.hrev1, b.htopList1_eq]
        simpa using hsub1.trans hsub2 },
    rfl, rfl, b.hVout_def, b.hEout_def, fun _ => rfl, b.hports0_eq, b.hports1_eq,
    fun o v hvOg hvD => (b.hnode_Og_iff o v hvOg hvD).2⟩

@[expose] public section

/-- **Planar band sphere data (`AA^R`, Lemma 10.7):** builds `BandSphereData` for
`BandKind.planar`, ready for `BandSphereData.picture_children` and `Lemma107KindHyp.ofData`. -/
theorem buildPlanarBandSphereData
    {p n : ℕ} (hp : 5 ≤ p) (hn : 10 ≤ n)
    {S : Society} (hS : S.IsValid) (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + lemma107PlanarD p * n < s)
    (r : ℕ) (hr : lemma107PlanarD p * n ≤ r)
    (blk : Fin (BandKind.planar.blocks * r) → Fin K) (hblk : StrictMono blk)
    (L Gd : List Path) (gpairs : List (ℕ × ℕ)) (hL : L.length = (BandKind.planar.pairs r).length)
    (hlink : IsRayLinkage S P (bandRayPairs .planar r blk ++ gpairs) (L ++ Gd)
      (T.ringOuter hR arcChoice hN c))
    (_hpl : BandKind.planar = .planar ∨ gpairs = [])
    (hout : ∀ x ∈ gpairs, OutsideBanks r blk x.1 ∧ OutsideBanks r blk x.2)
    (nG : Fin BandKind.planar.openings → ℕ)
    (gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K)
    (hgap : ∀ o, StrictMono (gap o))
    (hin : ∀ o k, BandKind.planar.InGap r blk o.1 (gap o k).1) :
    Nonempty (BandSphereData lemma107PlanarD p n T hR arcChoice hN P c.1 .planar r blk L Gd gpairs nG gap) := by
  have hr2 : 2 ≤ r := by
    have hD : 1 ≤ wallBandStepD p := by unfold wallBandStepD bandStepD; have := le_max_right p (Wall.lemma106L p + 8 * Wall.lemma106A p + 8); wr_omega
    have hmul : 1 * 10 ≤ wallBandStepD p * n := Nat.mul_le_mul hD hn
    exact le_trans (by wr_omega) (le_trans hmul hr)
  obtain ⟨inp⟩ := preparePlanarStepInputs T hR arcChoice hn hs hN P hP c hc r hr2 blk hblk L Gd gpairs hL hlink hout
  obtain ⟨out, ⟨extra⟩⟩ := runPlanarBandStep_full T hS hR hCyl arcChoice hp hn hs hN hc hnoKp hr
    inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2
    inp.hRadX₀_orth inp.hRadY₀_orth inp.hG1_orth inp.hG2_orth inp.hAll_disj inp.hAll_cyc
    (L ++ Gd) inp.R_crop inp.hL_path inp.hL_disj inp.hR_orth inp.hR_disj inp.hcot
    inp.hP_in_crop inp.hP_disj Gd inp.hguards_disj inp.hguards_miss_P inp.hguards_in_crop
  obtain ⟨d, _⟩ := buildPlanarBandSphereData_of_out hn T hR hCyl arcChoice hs hN P hP c hc r blk L Gd gpairs
    hout nG gap hgap hin inp out extra
  exact ⟨d⟩

/-- `buildPlanarBandSphereData` packaged as `Lemma107KindData lemma107PlanarD .planar`. -/
theorem buildPlanarBandSphereData_kindData : Lemma107KindData lemma107PlanarD .planar := by
  intro p n hp hn S hS hnoKp R T hR hCyl arcChoice s hs C hN K P hP c hc r hr blk hblk
    L Gd gpairs hL hlink hpl hout nG gap hgap hin
  exact buildPlanarBandSphereData hp hn hS hnoKp T hR hCyl arcChoice hs hN P hP c hc r hr
    blk hblk L Gd gpairs hL hlink hpl hout nG gap hgap hin

/-- **Lemma 10.7 for the planar family (`AA^R`):** unconditional `Lemma107KindHyp`
for `BandKind.planar`, assembled from `buildPlanarBandSphereData` via `Lemma107KindHyp.ofData`. -/
def lemma107Planar : Lemma107KindHyp .planar :=
  Lemma107KindHyp.ofData lemma107PlanarD lemma107PlanarD_comp buildPlanarBandSphereData_kindData

end

end MinorDecomp
