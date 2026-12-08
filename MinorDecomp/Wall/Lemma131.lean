module

public import MinorDecomp.Wall.Lemma131Radials
public import MinorDecomp.Nest.Claim10A
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 13.1: A wall cylinder with marked rows

This file proves **Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

Given `p ≥ 5` and `σ ≥ 10`, let `Q(p, σ) := wallStateHeight p σ = claim13AHeight p (6 * σ + 21)`
(computable, odd, `≥ 3`). For every valid `K_p`-minor-free graph `G` containing an `hW × hW` wall
`W` of height `hW ≥ Q(p, σ)`, there exist:
* a vertex deletion set `Z ⊆ V(G)` of size at most `p.choose 2`,
* a sphere rendition `R_sph` of `G - Z` (`R_sph.map.eulerChar = 2`) with a simple separating cycle
  `Γ_work_sph` whose exterior cells are all ordinary,
* a working cylindrical rendition `(S_work, R_work, T_work)` (`R_work.center = 0`) of the subgraph
  inside the working disk bounded by `Ω_work = Γ_work_sph.filterMap R_sph.map.lab`,
* a nest `C_work : Fin σ → Cycle` of `σ` disjoint grounded cycles around `R_work.center`,
* `σ` pairwise vertex-disjoint orthogonal radial paths `P_work : Fin σ → Path` from `S_work.sites`
  to the exceptional cell `R_work.cells[0]`, returned in strictly increasing boundary order along
  `S_work.sites`, each having only its first vertex on `S_work.sites` and meeting the cycles in
  connected nonempty intervals in their order, and
* `3 * σ + 4` distinct rows of the supplied wall `W`, each meeting `Ω_work` at a terminal of an
  ordinary exterior cell of `R_sph`.
-/

namespace MinorDecomp

open scoped Classical

@[expose] public section

/-- Computable height threshold `Q(p, σ)` for Lemma 13.1 (`lem:wall-state`, Section 13):
`F(p, 6σ + 21)` via `claim13AHeight`. -/
def wallStateHeight (p σ : ℕ) : ℕ :=
  claim13AHeight p (6 * σ + 21)

end

public section

theorem wallStateHeight_computable :
    Computable (fun x : ℕ × ℕ => wallStateHeight x.1 x.2) := by
  have h1 : Computable fun x : ℕ × ℕ => (x.1, 6 * x.2 + 21) :=
    (Primrec.pair Primrec.fst
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.snd) (Primrec.const 21))).to_comp
  exact claim13AHeight_computable.comp h1

lemma wallStateHeight_odd (p σ : ℕ) : Odd (wallStateHeight p σ) :=
  claim13AHeight_odd p (6 * σ + 21)

lemma wallStateHeight_ge_three (p σ : ℕ) : 3 ≤ wallStateHeight p σ :=
  claim13AHeight_ge_three p (6 * σ + 21)

end

/-! ## Section 1: Elementary helpers (row disjointness, upper bridge at row `rTop`, path lifting) -/

private lemma list_getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma isRendition_vert_covered {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {v : ℕ} (hv : v < S.graph.n) : R.map.IsNode v ∨ ∃ c ∈ R.cells, v ∈ c.verts :=
  hR.2.2.2.2.2.2.2.2.2.1 v hv

private lemma edge_ends_in_cell_eq {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {e1 e2 : Fin S.graph.m} (heq : e1.1 = e2.1) {u v : ℕ}
    (hjoins : Joins (S.graph.edge e1) u v) :
    u ∈ R.cells[Rendition.cellOfEdge hR e2.2].verts ∧
    v ∈ R.cells[Rendition.cellOfEdge hR e2.2].verts := by
  have hfin : e1 = e2 := Fin.ext heq
  subst hfin
  have hev := hR.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR e1.2)
  rcases hjoins with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · exact ⟨g1 ▸ hev.2.1, g2 ▸ hev.2.2⟩
  · exact ⟨g2 ▸ hev.2.2, g1 ▸ hev.2.1⟩

private lemma adjAvoid_path_first_last {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hnt : ∀ x ∈ P.verts, x ∉ T.trackNodes Γ) :
    Relation.ReflTransGen (AdjAvoid T Γ) P.first P.last := by
  rw [← path_verts_getElem_zero' hP.1, ← path_verts_getElem_last' hP.1]
  exact adjAvoid_of_path T hP hnt _ _

private lemma not_mem_elemWallLayerCoords_of_strip {h ℓ r c : ℕ} (hl : 2 * ℓ + 2 < h)
    (h1 : r < ℓ ∨ h - 1 - ℓ < r ∨ (ℓ < r ∧ r < h - 1 - ℓ ∧ 2 * ℓ + 1 < c ∧ c < 2 * (h - 1 - ℓ))) :
    (r, c) ∉ elemWallLayerCoords h ℓ := by
  intro hm
  unfold elemWallLayerCoords at hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hm
  rcases hm with ((⟨k, hk, heq⟩ | ⟨k, hk, heq⟩) | ⟨k, hk, heq⟩) | ⟨k, hk, heq⟩
  · have hfst := congrArg Prod.fst heq; dsimp only at hfst; wr_omega
  · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
      rcases heq with heq | heq <;>
      · have hfst := congrArg Prod.fst heq; have hsnd := congrArg Prod.snd heq
        dsimp only at hfst hsnd; wr_omega
  · have hfst := congrArg Prod.fst heq; dsimp only at hfst; wr_omega
  · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
      rcases heq with heq | heq <;>
      · have hfst := congrArg Prod.fst heq; have hsnd := congrArg Prod.snd heq
        dsimp only at hfst hsnd; wr_omega

private lemma mem_elemWallLayerCoords_left {h ℓ r : ℕ} (hl : 2 * ℓ + 2 < h)
    (hr1 : ℓ < r) (hr2 : r < h - 1 - ℓ) :
    (r, 2 * ℓ) ∈ elemWallLayerCoords h ℓ ∧ (r, 2 * ℓ + 1) ∈ elemWallLayerCoords h ℓ := by
  have hmem_pair : ∀ j, j = 2 * ℓ ∨ j = 2 * ℓ + 1 → (r, j) ∈ elemWallLayerCoords h ℓ := by
    intro j hj
    unfold elemWallLayerCoords
    simp only [List.mem_append, List.mem_flatMap, List.mem_range]
    right
    refine ⟨h - 1 - ℓ - 1 - r, by wr_omega, ?_⟩
    have hsub : h - 1 - ℓ - 1 - (h - 1 - ℓ - 1 - r) = r := by wr_omega
    have hstep : (let i := h - 1 - ℓ - 1 - (h - 1 - ℓ - 1 - r)
        if i % 2 = ℓ % 2 then [(i, 2 * ℓ + ℓ % 2), (i, 2 * ℓ + (1 - ℓ % 2))]
        else [(i, 2 * ℓ + (1 - ℓ % 2)), (i, 2 * ℓ + ℓ % 2)]) =
        (if r % 2 = ℓ % 2 then [(r, 2 * ℓ + ℓ % 2), (r, 2 * ℓ + (1 - ℓ % 2))]
        else [(r, 2 * ℓ + (1 - ℓ % 2)), (r, 2 * ℓ + ℓ % 2)]) := by dsimp only; rw [hsub]
    rw [hstep]
    split_ifs <;> rcases Nat.mod_two_eq_zero_or_one ℓ with hp | hp <;> rcases hj with rfl | rfl <;> simp [hp]
  exact ⟨hmem_pair _ (Or.inl rfl), hmem_pair _ (Or.inr rfl)⟩

private lemma elemWallRow_subset_verts {h r i : ℕ} (hi : i < h) :
    ∀ u ∈ elemWallRow h r i, u ∈ elemWallVerts h r := by
  intro u hu
  obtain ⟨j, rfl, hj, hc⟩ := mem_elemWallRow_iff.mp hu
  exact gridVertex_mem_elemWallVerts hi hj hc

private lemma subdiv_vertMap_on_edgePath_ends {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) {u v w : ℕ} (hu : u ∈ VH) (hv : v ∈ VH) (hadj : H.Adj u v)
    (hw : w ∈ VH) (hmem : S.vertMap w ∈ (S.edgePath s(u, v)).verts) :
    w = u ∨ w = v := by
  have hP := S.edgePath_valid u hu v hv hadj
  by_cases h1 : S.vertMap w = (S.edgePath s(u, v)).first
  · rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩
    · exact Or.inl (S.vertMap_inj w hw u hu (h1.trans hf))
    · exact Or.inr (S.vertMap_inj w hw v hv (h1.trans hf))
  · by_cases h2 : S.vertMap w = (S.edgePath s(u, v)).last
    · rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩
      · exact Or.inr (S.vertMap_inj w hw v hv (h2.trans hl))
      · exact Or.inl (S.vertMap_inj w hw u hu (h2.trans hl))
    · exfalso
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hkeq⟩
      have hk0 : k ≠ 0 := fun h0 => h1 (by
        have hget : (S.edgePath s(u, v)).verts[k]'hk = (S.edgePath s(u, v)).verts[0]'(by wr_omega) := by congr 1
        rw [← hkeq, hget, path_verts_getElem_zero' hP.1.1])
      have hkl : k ≠ (S.edgePath s(u, v)).verts.length - 1 := fun hl => h2 (by
        have hget : (S.edgePath s(u, v)).verts[k]'hk =
            (S.edgePath s(u, v)).verts[(S.edgePath s(u, v)).verts.length - 1]'(by wr_omega) := by congr 1
        rw [← hkeq, hget, path_verts_getElem_last' hP.1.1])
      have hinner : S.vertMap w ∈ (S.edgePath s(u, v)).inner := by
        unfold Path.inner
        rw [List.mem_iff_getElem]
        refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
        rw [← hkeq]; congr 1; wr_omega
      exact S.inner_disjoint_verts u hu v hv hadj w hw hinner

/-- Upper bridge coordinates connecting `(ℓ, cA + (ℓ - 1) % 2)` to `(ℓ, cB + (ℓ - 1) % 2)` through
row `rTop` (`rTop < ℓ`, all internal vertices have `rTop ≤ row < ℓ`, contains `(rTop, cA + rTop % 2)`). -/
private def upBridgeCoordsAt (cA cB ℓ rTop : ℕ) : List (ℕ × ℕ) :=
  (zigDown cA rTop (ℓ - rTop)).reverse ++
  ((List.range (cB - cA)).map fun k => (rTop, cA + rTop % 2 + 1 + k)) ++
  (zigDown cB rTop (ℓ - rTop)).tail

private lemma upBridgeCoordsAt_spec {cA cB ℓ rTop : ℕ} (hrℓ : rTop < ℓ)
    (hA : cA % 2 = 0) (hB : cB % 2 = 0) (hAB : cA + 2 ≤ cB) :
    let cs := upBridgeCoordsAt cA cB ℓ rTop
    cs ≠ [] ∧
    cs.headD (0, 0) = (ℓ, cA + (ℓ - 1) % 2) ∧
    cs.getLastD (0, 0) = (ℓ, cB + (ℓ - 1) % 2) ∧
    (rTop, cA + rTop % 2) ∈ cs ∧
    cs.Nodup ∧
    (∀ p ∈ cs, rTop ≤ p.1 ∧ p.1 ≤ ℓ ∧ cA ≤ p.2 ∧ p.2 ≤ cB + 1 ∧
      (p.1 = ℓ → p = (ℓ, cA + (ℓ - 1) % 2) ∨ p = (ℓ, cB + (ℓ - 1) % 2))) ∧
    ∀ k (hk : k + 1 < cs.length), elemStep (cs[k]'(by wr_omega)) (cs[k + 1]'hk) := by
  have hd : 1 ≤ ℓ - rTop := by wr_omega
  have hℓeq : rTop + (ℓ - rTop) = ℓ := by wr_omega
  obtain ⟨hneA, hhdA, hglA, hndA, hmemA, hstepA⟩ := zigDown_spec cA rTop (ℓ - rTop) hd hA
  obtain ⟨hneB, hhdB, hglB, hndB, hmemB, hstepB⟩ := zigDown_spec cB rTop (ℓ - rTop) hd hB
  rw [hℓeq] at hglA hmemA hglB hmemB
  let zA := zigDown cA rTop (ℓ - rTop)
  let zB := zigDown cB rTop (ℓ - rTop)
  let p1 := zA.reverse
  let p2 := (List.range (cB - cA)).map fun k => (rTop, cA + rTop % 2 + 1 + k)
  let p3 := zB.tail
  have hgl_eq : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.getLastD (0, 0) = l.getLast hl := by
    intro l; induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t iht => intro _; cases t with | nil => rfl | cons b s => exact iht (List.cons_ne_nil _ _)
  have hhd_eq : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.headD (0, 0) = l[0]'(List.length_pos_of_ne_nil hl) := by
    intro l; cases l with | nil => intro h; exact (h rfl).elim | cons _ _ => intro _; rfl
  have hposA : 0 < zA.length := List.length_pos_of_ne_nil hneA
  have hposB : 0 < zB.length := List.length_pos_of_ne_nil hneB
  have hzA_len : 2 ≤ zA.length := by
    have h0 := (hhd_eq _ hneA).symm.trans hhdA
    have hl := ((hgl_eq _ hneA).symm.trans hglA).symm.trans (List.getLast_eq_getElem hneA)
    by_contra hlt; have : zA.length = 1 := by wr_omega
    have h1 : zA[0]'(by wr_omega) = zA[zA.length - 1]'(by wr_omega) := by congr 1; wr_omega
    rw [h0, ← hl] at h1; have := congrArg Prod.fst h1; dsimp only at this; wr_omega
  have hzB_len : 2 ≤ zB.length := by
    have h0 := (hhd_eq _ hneB).symm.trans hhdB
    have hl := ((hgl_eq _ hneB).symm.trans hglB).symm.trans (List.getLast_eq_getElem hneB)
    by_contra hlt; have : zB.length = 1 := by wr_omega
    have h1 : zB[0]'(by wr_omega) = zB[zB.length - 1]'(by wr_omega) := by congr 1; wr_omega
    rw [h0, ← hl] at h1; have := congrArg Prod.fst h1; dsimp only at this; wr_omega
  have hp1_ne : p1 ≠ [] := by simp [p1, zA, hneA]
  have hp2_ne : p2 ≠ [] := by simp [p2]; wr_omega
  have hp3_ne : p3 ≠ [] := by
    intro h; have := congrArg List.length h; simp only [p3, List.length_tail, List.length_nil] at this; wr_omega
  have hp1_hd : p1.headD (0, 0) = (ℓ, cA + (ℓ - 1) % 2) := by
    rw [hhd_eq _ hp1_ne]; simp only [p1, List.getElem_reverse, Nat.sub_zero]
    rw [← List.getLast_eq_getElem hneA, ← hgl_eq _ hneA]; exact hglA
  have hp1_gl : p1.getLastD (0, 0) = (rTop, cA + rTop % 2) := by
    rw [hgl_eq _ hp1_ne, List.getLast_eq_getElem hp1_ne]
    simp only [p1, List.length_reverse, List.getElem_reverse, Nat.sub_self]
    rw [← hhd_eq _ hneA]; exact hhdA
  have hp3_gl : p3.getLastD (0, 0) = (ℓ, cB + (ℓ - 1) % 2) := by
    rw [hgl_eq _ hp3_ne, List.getLast_eq_getElem hp3_ne]
    simp only [p3, List.length_tail, List.getElem_tail]
    have hget : zB[zB.length - 1 - 1 + 1]'(by wr_omega) = zB[zB.length - 1]'(by wr_omega) := by congr 1; wr_omega
    rw [hget, ← List.getLast_eq_getElem hneB, ← hgl_eq _ hneB]; exact hglB
  have hne_all : p1 ++ p2 ++ p3 ≠ [] := by simp [hp1_ne]
  have hhd_all : (p1 ++ p2 ++ p3).headD (0, 0) = (ℓ, cA + (ℓ - 1) % 2) := by
    rw [hhd_eq _ hne_all]
    have hp1_pos : 0 < p1.length := List.length_pos_of_ne_nil hp1_ne
    have hget : (p1 ++ p2 ++ p3)[0]'(List.length_pos_of_ne_nil hne_all) = p1[0]'hp1_pos := by
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left hp1_pos]
    rw [hget, ← hhd_eq _ hp1_ne]; exact hp1_hd
  have hgl_all : (p1 ++ p2 ++ p3).getLastD (0, 0) = (ℓ, cB + (ℓ - 1) % 2) := by
    rw [hgl_eq _ hne_all, List.getLast_append_of_ne_nil _ hp3_ne, ← hgl_eq _ hp3_ne]; exact hp3_gl
  have hrTop_mem : (rTop, cA + rTop % 2) ∈ p1 ++ p2 ++ p3 := by
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [← hp1_gl, hgl_eq _ hp1_ne]; exact List.getLast_mem hp1_ne
  have hp3_gt_rTop : ∀ p ∈ p3, rTop < p.1 := by
    intro p hp
    have hpm : p ∈ zB := List.mem_of_mem_tail hp
    have hmb := hmemB p hpm
    by_contra hle
    have heq1 : p.1 = rTop := by wr_omega
    have hpeq : p = (rTop, cB + rTop % 2) := hmb.2.2.2.1 heq1
    have hz0 : zB[0]'(by wr_omega) = (rTop, cB + rTop % 2) := (hhd_eq _ hneB).symm.trans hhdB
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, hkeq⟩
    simp only [p3, List.getElem_tail] at hkeq
    have hget : zB[k + 1]'(by simp [p3] at hk; wr_omega) = zB[0]'(by wr_omega) := hkeq.trans (hpeq.trans hz0.symm)
    have := (List.Nodup.getElem_inj_iff hndB).mp hget; wr_omega
  have hnd_p2 : p2.Nodup := List.nodup_range.map_on fun a _ b _ hab => by
    have := congrArg Prod.snd hab; dsimp only at this; wr_omega
  have hnd_all : (p1 ++ p2 ++ p3).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_reverse.mpr hndA, hnd_p2, fun a ha b hb hab => ?_⟩,
      hndB.sublist (List.tail_sublist _), fun a ha b hb hab => ?_⟩
    · subst hab
      have hma := hmemA a (List.mem_reverse.mp ha)
      simp only [p2, List.mem_map, List.mem_range] at hb
      rcases hb with ⟨k, _, hk⟩; cases hk
      have := congrArg Prod.snd (hma.2.2.2.1 rfl); dsimp only at this; wr_omega
    · subst hab
      have hmb := hmemB a (List.mem_of_mem_tail hb)
      have hgt := hp3_gt_rTop a hb
      rcases List.mem_append.mp ha with h1 | h2
      · have hma := hmemA a (List.mem_reverse.mp h1); wr_omega
      · simp only [p2, List.mem_map, List.mem_range] at h2
        rcases h2 with ⟨k, _, hk⟩; cases hk; wr_omega
  have hmem_all : ∀ p ∈ p1 ++ p2 ++ p3, rTop ≤ p.1 ∧ p.1 ≤ ℓ ∧ cA ≤ p.2 ∧ p.2 ≤ cB + 1 ∧
      (p.1 = ℓ → p = (ℓ, cA + (ℓ - 1) % 2) ∨ p = (ℓ, cB + (ℓ - 1) % 2)) := by
    intro p hp
    rcases List.mem_append.mp hp with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · have hma := hmemA p (List.mem_reverse.mp h1)
        exact ⟨hma.1, hma.2.1, by wr_omega, by wr_omega, fun heq => Or.inl (hma.2.2.2.2 heq)⟩
      · simp only [p2, List.mem_map, List.mem_range] at h2
        rcases h2 with ⟨k, hk, rfl⟩
        exact ⟨le_rfl, by wr_omega, by wr_omega, by wr_omega, fun heq => by wr_omega⟩
    · have hmb := hmemB p (List.mem_of_mem_tail h3)
      exact ⟨hmb.1, hmb.2.1, by wr_omega, by wr_omega, fun heq => Or.inr (hmb.2.2.2.2 heq)⟩
  have hstep_all : ∀ k (hk : k + 1 < (p1 ++ p2 ++ p3).length),
      elemStep ((p1 ++ p2 ++ p3)[k]'(by wr_omega)) ((p1 ++ p2 ++ p3)[k + 1]'hk) := by
    intro k hk
    have hp12_len : (p1 ++ p2).length = p1.length + p2.length := List.length_append
    have hp1_len : p1.length = zA.length := List.length_reverse
    have hp2_len : p2.length = cB - cA := by simp [p2]
    have hp3_len : p3.length = zB.length - 1 := List.length_tail
    by_cases h1 : k + 1 < p1.length
    · rw [List.getElem_append_left (by wr_omega : k < (p1 ++ p2).length),
        List.getElem_append_left (by wr_omega : k + 1 < (p1 ++ p2).length),
        List.getElem_append_left (by wr_omega : k < p1.length), List.getElem_append_left h1]
      simp only [p1, List.getElem_reverse]
      have hidx : zA.length - 1 - (k + 1) + 1 = zA.length - 1 - k := by wr_omega
      have hs := elemStep_symm (hstepA (zA.length - 1 - (k + 1)) (show zA.length - 1 - (k + 1) + 1 < zA.length by wr_omega))
      simpa only [hidx] using hs
    · by_cases h1e : k + 1 = p1.length
      · rw [List.getElem_append_left (by wr_omega : k < (p1 ++ p2).length),
          List.getElem_append_left (by wr_omega : k + 1 < (p1 ++ p2).length),
          List.getElem_append_left (by wr_omega : k < p1.length),
          List.getElem_append_right (by wr_omega : p1.length ≤ k + 1)]
        have hk_last : p1[k]'(by wr_omega) = (rTop, cA + rTop % 2) := by
          have hget : p1[k]'(by wr_omega) = p1[p1.length - 1]'(by wr_omega) := by congr 1; wr_omega
          rw [hget, ← List.getLast_eq_getElem hp1_ne, ← hgl_eq _ hp1_ne]; exact hp1_gl
        have h0 : k + 1 - p1.length = 0 := by wr_omega
        rw [hk_last]; simp only [h0, p2, List.getElem_map, List.getElem_range]
        exact Or.inl ⟨rfl, Or.inl (by wr_omega)⟩
      · by_cases h2 : k + 1 < p1.length + p2.length
        · rw [List.getElem_append_left (by wr_omega : k < (p1 ++ p2).length),
            List.getElem_append_left (by wr_omega : k + 1 < (p1 ++ p2).length),
            List.getElem_append_right (by wr_omega : p1.length ≤ k),
            List.getElem_append_right (by wr_omega : p1.length ≤ k + 1)]
          simp only [p2, List.getElem_map, List.getElem_range]
          exact Or.inl ⟨rfl, Or.inl (by wr_omega)⟩
        · by_cases h2e : k + 1 = p1.length + p2.length
          · rw [List.getElem_append_left (by wr_omega : k < (p1 ++ p2).length),
              List.getElem_append_right (by wr_omega : (p1 ++ p2).length ≤ k + 1),
              List.getElem_append_right (by wr_omega : p1.length ≤ k)]
            have hidx2 : k - p1.length = cB - cA - 1 := by wr_omega
            have hidx3 : k + 1 - (p1 ++ p2).length = 0 := by wr_omega
            have hlast2 : p2[k - p1.length]'(by wr_omega) = (rTop, cB + rTop % 2) := by
              simp only [hidx2, p2, List.getElem_map, List.getElem_range]; congr 1; wr_omega
            rw [hlast2]; simp only [hidx3, p3, List.getElem_tail]
            have hz0 : zB[0]'(by wr_omega) = (rTop, cB + rTop % 2) := (hhd_eq _ hneB).symm.trans hhdB
            rw [← hz0]; exact hstepB 0 (show 0 + 1 < zB.length by wr_omega)
          · rw [List.getElem_append_right (by wr_omega : (p1 ++ p2).length ≤ k),
              List.getElem_append_right (by wr_omega : (p1 ++ p2).length ≤ k + 1)]
            simp only [p3, List.getElem_tail]
            have hidx : k - (p1 ++ p2).length + 1 + 1 = k + 1 - (p1 ++ p2).length + 1 := by wr_omega
            have hlen_all : (p1 ++ p2 ++ p3).length = (p1 ++ p2).length + p3.length := List.length_append
            have hs := hstepB (k - (p1 ++ p2).length + 1) (show k - (p1 ++ p2).length + 1 + 1 < zB.length by wr_omega)
            simpa only [hidx] using hs
  exact ⟨hne_all, hhd_all, hgl_all, hrTop_mem, hnd_all, hmem_all, hstep_all⟩

/-- Lift a simple path avoiding cell `0` edges from `S` into its ordinary annulus shadow `Sh.S_ann`. -/
private noncomputable def liftPathShadow {S : Society} {R : Rendition} {hR : R.IsRendition S}
    {hCyl : R.IsCylindrical} {h0 : R.center = 0} {T : TracedMap S R}
    (Sh : OrdinaryAnnulusShadow S R hR hCyl h0 T) (P : Path) : Path where
  verts := P.verts
  edges := P.edges.map fun e => if he : e < S.graph.m then Sh.edgeLift ⟨e, he⟩ else 0

private lemma liftPathShadow_spec {S : Society} {R : Rendition} {hR : R.IsRendition S}
    {hCyl : R.IsCylindrical} {h0 : R.center = 0} {T : TracedMap S R}
    (Sh : OrdinaryAnnulusShadow S R hR hCyl h0 T) {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hAv0 : ∀ e ∈ P.edges, e ∉ (R.cells[0]'(by rw [← h0]; exact hCyl.1)).edges) :
    let P' := liftPathShadow Sh P
    P'.IsPathIn Sh.S_ann.graph {v | v < Sh.S_ann.graph.n} {e | e < Sh.S_ann.graph.m} ∧
    P'.verts = P.verts ∧ P'.first = P.first ∧ P'.last = P.last ∧ P'.inner = P.inner ∧
    (P.edges ≠ [] → P'.edges ≠ []) := by
  refine ⟨⟨hP.1, hP.2.1, by simp [liftPathShadow, hP.2.2.1],
    fun v hv => Sh.hSn.symm ▸ hP.2.2.2.1 v hv, fun k => ?_⟩,
    rfl, rfl, rfl, rfl, fun hne => by simp [liftPathShadow, hne]⟩
  have hk : k.1 < P.edges.length := by simpa [liftPathShadow] using k.2
  obtain ⟨hek, _, hjoins⟩ := hP.2.2.2.2 ⟨k.1, hk⟩
  have hek' : P.edges[k.1]'hk < S.graph.m := hek
  have hne0 := hAv0 _ (List.getElem_mem hk)
  obtain ⟨hlt, hedge⟩ := Sh.hedgeLift_spec ⟨_, hek'⟩ hne0
  have hval : (liftPathShadow Sh P).edges[k] = Sh.edgeLift ⟨_, hek'⟩ := by
    rw [Fin.getElem_fin]; simp only [liftPathShadow, List.getElem_map, hek', ↓reduceDIte]
  refine ⟨by rw [hval]; exact hlt, by rw [hval]; exact hlt, ?_⟩
  have hge : Sh.S_ann.graph.edge ⟨(liftPathShadow Sh P).edges[k], by rw [hval]; exact hlt⟩ =
      S.graph.edge ⟨P.edges[k.1]'hk, hek'⟩ := by
    have hfin : (⟨(liftPathShadow Sh P).edges[k], by rw [hval]; exact hlt⟩ : Fin Sh.S_ann.graph.m) =
        ⟨Sh.edgeLift ⟨_, hek'⟩, hlt⟩ := Fin.ext hval
    rw [hfin]; exact hedge
  change Joins (Sh.S_ann.graph.edge _) _ _
  rw [hge]; exact hjoins

/-- Any cell containing a vertex `v ∈ (C_comp ℓ).verts` (`3 ≤ ℓ ≤ σ + 4`) lies in the annulus
(`T.onDiskSide Γ_e` and `T.onOuterSide Γ_w`). -/
private lemma layer_cells_in_annulus {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = ((B.toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp ℓ h1 h2))
    (hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 2 (by wr_omega) (by wr_omega)))
    (hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega)))
    (hG3 : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 3 (by wr_omega) (by wr_omega)))
    (hAv3 : Rendition.AvoidsCenter R_cyl (C_comp 3 (by wr_omega) (by wr_omega)))
    (hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega)))
    (hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega)))
    (hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v)
    (h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    {ℓ : ℕ} (hℓ1 : 3 ≤ ℓ) (hℓ2 : ℓ ≤ σ + 4) :
    let Γ_e := T.fullTrace hR_cyl hGe hAve
    let Γ_w := T.fullTrace hR_cyl hGw hAvw
    ∀ v ∈ (C_comp ℓ (by wr_omega) (by wr_omega)).verts,
      v ∉ T.trackNodes Γ_e ∧ v ∉ T.trackNodes Γ_w ∧
      ∀ c : Fin R_cyl.cells.length, v ∈ R_cyl.cells[c].verts →
        T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) c) ∧
        T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) c) := by
  let B_Z := B.toDeleteVerts hdisjZ
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by wr_omega
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
  let Γ_e := T.fullTrace hR_cyl hGe hAve
  let Γ_w := T.fullTrace hR_cyl hGw hAvw
  dsimp only
  intro v hv
  have hCℓ_nt_e : ∀ x ∈ (C_comp ℓ (by wr_omega) (by wr_omega)).verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
    Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * ℓ + 2 < h) (by wr_omega : 2 * 2 + 2 < h) (by wr_omega))
      ((hC_spec ℓ (by wr_omega) (by wr_omega)).1 ▸ hx)
      ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
  have hCℓ_nt_w : ∀ x ∈ (C_comp ℓ (by wr_omega) (by wr_omega)).verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
    Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * ℓ + 2 < h) (by wr_omega : 2 * (σ + 5) + 2 < h) (by wr_omega))
      ((hC_spec ℓ (by wr_omega) (by wr_omega)).1 ▸ hx)
      ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
  by_cases hℓ3 : ℓ = 3
  · subst hℓ3
    exact annulus_reach_side hσ B hdisjZ hR_cyl hCyl T (hC_spec 2 (by wr_omega) (by wr_omega)).1
      (hC_spec 3 (by wr_omega) (by wr_omega)).1 (hC_spec 3 (by wr_omega) (by wr_omega)).2.1
      (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e hv .refl .refl
  · let cZ : ℕ := 2 * (σ + 5) + 4
    have hcZ_ev : cZ % 2 = 0 := by wr_omega
    have hzdS := zigDown_spec cZ 3 (ℓ - 3) (by wr_omega) hcZ_ev
    have hzd_valid : ∀ p ∈ zigDown cZ 3 (ℓ - 3), p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
      intro p hp; have hm := hzdS.2.2.2.2.1 p hp
      exact ⟨by wr_omega, by wr_omega, hnc_int p.1 p.2 (by wr_omega) (by wr_omega) (by wr_omega)⟩
    obtain ⟨P_zd, _, hPzd_in, hPzd_f, hPzd_l, hPzd_v⟩ :=
      lift_coords_to_compass hh2 B_Z (zigDown cZ 3 (ℓ - 3))
        (3, cZ + 3 % 2) (ℓ, cZ + (ℓ - 1) % 2)
        hzdS.1 hzdS.2.1 (by simpa [show 3 + (ℓ - 3) = ℓ by wr_omega] using hzdS.2.2.1)
        hzdS.2.2.2.1 hzd_valid hzdS.2.2.2.2.2
    have hzd_miss : ∀ ℓ₀ (hℓ₀ : 2 * ℓ₀ + 2 < h), (ℓ₀ = 2 ∨ ℓ₀ = σ + 5) →
        ∀ x ∈ P_zd.verts, x ∉ (B_Z.layerCycle ℓ₀).verts := by
      intro ℓ₀ hℓ₀ hcase x hx hxL
      have hnot : ∀ p ∈ zigDown cZ 3 (ℓ - 3), p ∉ elemWallLayerCoords h ℓ₀ := by
        intro p hp
        have hm := hzdS.2.2.2.2.1 p hp
        rcases hcase with rfl | rfl
        · exact not_mem_elemWallLayerCoords_of_strip hℓ₀ (Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩))
        · exact not_mem_elemWallLayerCoords_of_strip hℓ₀ (Or.inl (by wr_omega))
      rcases lifted_path_inter_layerCycle hodd hℓ₀ B_Z _ hzd_valid hzdS.2.2.2.2.2 hPzd_v hx hxL with
          ⟨p, hp, hpL, _⟩ | ⟨k, hk, hp1, _⟩
      · exact hnot p hp hpL
      · exact hnot _ (List.getElem_mem (show k < (zigDown cZ 3 (ℓ - 3)).length by wr_omega)) hp1
    have hPzd_nt_e : ∀ x ∈ P_zd.verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
      hzd_miss 2 (by wr_omega) (Or.inl rfl) x hx
        ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
    have hPzd_nt_w : ∀ x ∈ P_zd.verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
      hzd_miss (σ + 5) (by wr_omega) (Or.inr rfl) x hx
        ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
    have hu0_C3 : P_zd.first ∈ (C_comp 3 (by wr_omega) (by wr_omega)).verts := by
      rw [hPzd_f, (hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
      exact Or.inl ⟨gridVertex (2 * h) 3 (cZ + 3 % 2),
        List.mem_map.mpr ⟨(3, cZ + 3 % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
    have hul_Cℓ : P_zd.last ∈ (C_comp ℓ (by wr_omega) (by wr_omega)).verts := by
      rw [hPzd_l, (hC_spec ℓ (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
      exact Or.inl ⟨gridVertex (2 * h) ℓ (cZ + (ℓ - 1) % 2),
        List.mem_map.mpr ⟨(ℓ, cZ + (ℓ - 1) % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
    have hzd_e : Relation.ReflTransGen (AdjAvoid T Γ_e) P_zd.first P_zd.last := by
      rw [← path_verts_getElem_zero' hPzd_in.1, ← path_verts_getElem_last' hPzd_in.1]
      exact adjAvoid_of_path T hPzd_in hPzd_nt_e _ _
    have hzd_w : Relation.ReflTransGen (AdjAvoid T Γ_w) P_zd.first P_zd.last := by
      rw [← path_verts_getElem_zero' hPzd_in.1, ← path_verts_getElem_last' hPzd_in.1]
      exact adjAvoid_of_path T hPzd_in hPzd_nt_w _ _
    exact annulus_reach_side hσ B hdisjZ hR_cyl hCyl T (hC_spec 2 (by wr_omega) (by wr_omega)).1
      (hC_spec 3 (by wr_omega) (by wr_omega)).1 (hC_spec 3 (by wr_omega) (by wr_omega)).2.1
      (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e hu0_C3
      (hzd_e.trans (adjAvoid_of_cycle T (hC_spec ℓ (by wr_omega) (by wr_omega)).2.1 hCℓ_nt_e hul_Cℓ hv))
      (hzd_w.trans (adjAvoid_of_cycle T (hC_spec ℓ (by wr_omega) (by wr_omega)).2.1 hCℓ_nt_w hul_Cℓ hv))

/-! ## Section 2: Boundary connectors and nest verification in `(S_work, R_work, T_work)` -/

/-- Construct two lifted paths in `D.S_work.graph` (avoiding cell `0` edges and avoiding every cycle
`C_work k`):
1. `P_e_w` from `D.vs_work.idxOf (3, c_e)` to a terminal of `D.R_work.cells[0]`, and
2. `P_w_w` from `D.vs_work.idxOf (σ + 4, c_w)` to a society vertex of `D.S_work.sites`. -/
private lemma build_boundary_connectors {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = ((B.toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp ℓ h1 h2))
    {hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hG3 : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hAv3 : Rendition.AvoidsCenter R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    (hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v)
    (h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (D : WallSphereData Z B hdisjZ T (T.fullTrace hR_cyl hGe hAve) (T.fullTrace hR_cyl hGw hAvw)) :
    let B_Z := B.toDeleteVerts hdisjZ
    let h := 6 * σ + 21
    let c_e := 2 * (σ + 5) + 4
    let c_w := 2 * (σ + 5) + 4 + (σ + 4) % 2
    (∃ P_e : Path,
      P_e.IsPathIn D.S_work.graph {v | v < D.S_work.graph.n} {e | e < D.S_work.graph.m} ∧
      P_e.edges ≠ [] ∧
      P_e.first = D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) 3 c_e)) ∧
      P_e.last ∈ (D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1)).ports ∧
      (∀ e ∈ P_e.edges, e ∉ (D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1)).edges) ∧
      ∀ k : Fin σ, ∀ v ∈ P_e.verts, v ∉ (liftCycleWork D (C_comp (4 + k.1) (by wr_omega) (by wr_omega))).verts) ∧
    (∃ P_w : Path,
      P_w.IsPathIn D.S_work.graph {v | v < D.S_work.graph.n} {e | e < D.S_work.graph.m} ∧
      P_w.edges ≠ [] ∧
      P_w.first = D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) (σ + 4) c_w)) ∧
      P_w.last ∈ D.S_work.sites ∧
      (∀ e ∈ P_w.edges, e ∉ (D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1)).edges) ∧
      ∀ k : Fin σ, ∀ v ∈ P_w.verts, v ∉ (liftCycleWork D (C_comp (4 + k.1) (by wr_omega) (by wr_omega))).verts) := by
  let B_Z := B.toDeleteVerts hdisjZ
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by wr_omega
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
  let Γ_e := T.fullTrace hR_cyl hGe hAve
  let Γ_w := T.fullTrace hR_cyl hGw hAvw
  have hrel_inj : ∀ {u v}, u ∈ D.vs_work → v ∈ D.vs_work → D.vs_work.idxOf u = D.vs_work.idxOf v → u = v := by
    intro u v hu hv heq
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)]; congr 1
  have hann_layer := fun {ℓ} (h1 : 3 ≤ ℓ) (h2 : ℓ ≤ σ + 4) =>
    layer_cells_in_annulus hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e h1 h2
  have hnot_in_layer_of_row : ∀ (ℓ r c : ℕ), 2 * ℓ + 2 < h → ℓ < r → r < h - 1 - ℓ →
      2 * ℓ + 1 < c → c < 2 * (h - 1 - ℓ) → (r, c) ∉ elemWallLayerCoords h ℓ :=
    fun _ _ _ hℓ h1 h2 h3 h4 => not_mem_elemWallLayerCoords_of_strip hℓ (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩))
  -- Helper: every vertex `v ∈ (C_comp ℓ).verts` (`3 ≤ ℓ ≤ σ + 4`) is in `D.vs_work`.
  have hlayer_vs : ∀ {ℓ} (h1 : 3 ≤ ℓ) (h2 : ℓ ≤ σ + 4),
      ∀ v ∈ (C_comp ℓ (by wr_omega) (by wr_omega)).verts, v ∈ D.vs_work := by
    intro ℓ h1 h2 v hv
    have hC := (hC_spec ℓ (by wr_omega) (by wr_omega)).2.1
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    have hke : k < (C_comp ℓ (by wr_omega) (by wr_omega)).edges.length := hC.2.1 ▸ hk
    obtain ⟨helt, hjoins⟩ := hC.2.2.2.2.2 ⟨k, hke⟩
    have hc := Rendition.cellOfEdge_mem hR_cyl helt
    have hev := (hR_cyl.edge_ends_in_cell (List.getElem_mem _) hc)
    rw [list_getD_eq_getElem' _ _ hk] at hjoins
    have hv_in_cell : (C_comp ℓ (by wr_omega) (by wr_omega)).verts[k]'hk ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl helt].verts := by
      rcases hjoins with ⟨g1, _⟩ | ⟨_, g2⟩
      · rw [← g1]; exact hev.2.1
      · rw [← g2]; exact hev.2.2
    have ha := (hann_layer h1 h2 _ (List.getElem_mem hk)).2.2 _ hv_in_cell
    obtain ⟨_, hs1, hs2, _, _⟩ := D.hannEdgeMap_spec hR_cyl ⟨_, helt⟩ ha.1 ha.2
    rcases hjoins with ⟨g1, _⟩ | ⟨_, g2⟩
    · rw [← g1]; exact hs1
    · rw [← g2]; exact hs2
  constructor
  · -- Part 1: `P_e` from `(3, c_e)` to `Ω_e = (R_work.cells[0]).ports` via `[(3, c_e), (2, c_e)]` + `C_2`.
    wr_set c_e := 2 * (σ + 5) + 4
    have hstep_e : elemStep (3, c_e) (2, c_e) := Or.inr ⟨rfl, Or.inr ⟨rfl, by wr_omega⟩⟩
    have hcs_valid : ∀ p ∈ [(3, c_e), (2, c_e)], p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by wr_omega, by wr_omega, hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega)⟩
    have hcs_step : ∀ k (hk : k + 1 < ([(3, c_e), (2, c_e)] : List (ℕ × ℕ)).length),
        elemStep (([(3, c_e), (2, c_e)] : List (ℕ × ℕ))[k]'(by wr_omega))
          (([(3, c_e), (2, c_e)] : List (ℕ × ℕ))[k + 1]'hk) := by
      intro k hk; have hk0 : k = 0 := by simp at hk; wr_omega
      subst hk0; exact hstep_e
    obtain ⟨Q_e, _, hQe_in, hQe_f, hQe_l, hQe_v⟩ :=
      lift_coords_to_compass hh2 B_Z [(3, c_e), (2, c_e)] (3, c_e) (2, c_e)
        (by simp) rfl rfl (by simp) hcs_valid hcs_step
    have hQe_ne : Q_e.edges ≠ [] := by
      intro h0
      have h1 : Q_e.verts.length = 1 := by have := hQe_in.2.2.1; rw [h0] at this; simp at this; wr_omega
      have hf := (path_verts_getElem_zero' hQe_in.1).trans hQe_f
      have hl := (path_verts_getElem_last' hQe_in.1).trans hQe_l
      have heq : Q_e.verts[0]'(by wr_omega) = Q_e.verts[Q_e.verts.length - 1]'(by wr_omega) := by congr 1; wr_omega
      rw [hf, hl] at heq
      have hgv := B_Z.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int 3 c_e (by wr_omega) (by wr_omega) (by wr_omega)))
        _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int 2 c_e (by wr_omega) (by wr_omega) (by wr_omega))) heq
      have := (gridVertex_inj (by wr_omega) (by wr_omega) hgv).1; wr_omega
    have hQe_last_C2 : Q_e.last ∈ (C_comp 2 (by wr_omega) (by wr_omega)).verts := by
      rw [hQe_l, (hC_spec 2 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
      exact Or.inl ⟨gridVertex (2 * h) 2 c_e,
        List.mem_map.mpr ⟨(2, c_e), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
    have hQe_miss_C2 : ∀ k (hk : k + 1 < Q_e.verts.length),
        Q_e.verts[k]'(by wr_omega) ∉ (C_comp 2 (by wr_omega) (by wr_omega)).verts := by
      intro k hk hmem
      have hmem2 : Q_e.verts[k]'(by wr_omega) ∈ (B_Z.layerCycle 2).verts := (hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ hmem
      rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * 2 + 2 < h) B_Z _ hcs_valid hcs_step hQe_v
          (List.getElem_mem (by wr_omega)) hmem2 with ⟨p, hp, hpL, hveq⟩ | ⟨m, hm, hp1, _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hnot_in_layer_of_row 2 3 c_e (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) hpL
        · have heq : Q_e.verts[k]'(by wr_omega) = Q_e.verts[Q_e.verts.length - 1]'(by wr_omega) :=
            hveq.trans (hQe_l.symm.trans (path_verts_getElem_last' hQe_in.1).symm)
          have := (List.Nodup.getElem_inj_iff hQe_in.2.1).mp heq; wr_omega
      · have hm0 : m = 0 := by simp at hm; wr_omega
        subst hm0
        exact hnot_in_layer_of_row 2 3 c_e (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) hp1
    obtain ⟨P_e0, hPe0_in, hPe0_ne, hPe0_f, hPe0_l, hPe0_sub, hPe0_pre⟩ :=
      extend_path_to_boundary_track hR_cyl T hGe hAve hQe_in hQe_ne hQe_last_C2 hQe_miss_C2
    have hPe0_miss_layer : ∀ ℓ₀ (hℓ₀ : 4 ≤ ℓ₀) (hℓ₀' : ℓ₀ ≤ σ + 5),
        ∀ v ∈ P_e0.verts, v ∉ (B_Z.layerCycle ℓ₀).verts := by
      intro ℓ₀ hℓ₀ hℓ₀' v hv hvL
      rcases hPe0_sub v hv with hvQ | hvC2
      · rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * ℓ₀ + 2 < h) B_Z _ hcs_valid hcs_step hQe_v
            hvQ hvL with ⟨p, hp, hpL, _⟩ | ⟨m, hm, hp1, _⟩
        · have hm0 : p.1 = 3 ∨ p.1 = 2 := by simp at hp; rcases hp with rfl | rfl <;> simp
          exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inl (by wr_omega)) hpL
        · have hm0 : m = 0 := by simp at hm; wr_omega
          subst hm0
          exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inl (by wr_omega)) hp1
      · exact Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * 2 + 2 < h) (by wr_omega : 2 * ℓ₀ + 2 < h) (by wr_omega))
          ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ hvC2) hvL
    have hPe0_ann : ∀ (e : Fin B_Z.compassGraph.m), e.1 ∈ P_e0.edges →
        let i := Rendition.cellOfEdge hR_cyl e.2
        T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧
        T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i) := by
      intro e he
      rcases List.mem_iff_getElem.mp he with ⟨k, hk, hkeq⟩
      have hk_v : k + 1 < P_e0.verts.length := by have := hPe0_in.2.2.1; wr_omega
      have hPslice := pathSlice_spec hPe0_in (Nat.zero_le k) (by wr_omega)
      have hnt_e : ∀ x ∈ (pathSlice P_e0 0 k).verts, x ∉ T.trackNodes Γ_e := fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        have hget : (pathSlice P_e0 0 k).verts[j]'hj = P_e0.verts[j]'(by wr_omega) := by
          rw [hPslice.2.2.2.1 j hj]; congr 1; wr_omega
        rw [hget]
        exact hPe0_pre j (by wr_omega)
      have hnt_w : ∀ x ∈ (pathSlice P_e0 0 k).verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
        hPe0_miss_layer (σ + 5) (by wr_omega) (by wr_omega) x
          (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
      have hf_C3 : (pathSlice P_e0 0 k).first ∈ (C_comp 3 (by wr_omega) (by wr_omega)).verts := by
        rw [hPslice.2.2.2.2.2.1, path_verts_getElem_zero' hPe0_in.1, hPe0_f, hQe_f,
          (hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
        exact Or.inl ⟨gridVertex (2 * h) 3 c_e,
          List.mem_map.mpr ⟨(3, c_e), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
      have hr_e : Relation.ReflTransGen (AdjAvoid T Γ_e) (pathSlice P_e0 0 k).first (P_e0.verts[k]'(by wr_omega)) :=
        hPslice.2.2.2.2.2.2 ▸ adjAvoid_path_first_last T hPslice.1 hnt_e
      have hr_w : Relation.ReflTransGen (AdjAvoid T Γ_w) (pathSlice P_e0 0 k).first (P_e0.verts[k]'(by wr_omega)) :=
        hPslice.2.2.2.2.2.2 ▸ adjAvoid_path_first_last T hPslice.1 hnt_w
      have hvk_cell : P_e0.verts[k]'(by wr_omega) ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts := by
        obtain ⟨helt, _, hjoins⟩ := hPe0_in.2.2.2.2 ⟨k, hk⟩
        rw [list_getD_eq_getElem' _ _ (by wr_omega : k < P_e0.verts.length)] at hjoins
        exact (edge_ends_in_cell_eq hR_cyl (e1 := ⟨_, helt⟩) (e2 := e) (by simpa using hkeq) hjoins).1
      exact (annulus_reach_side hσ B hdisjZ hR_cyl hCyl T (hC_spec 2 (by wr_omega) (by wr_omega)).1
        (hC_spec 3 (by wr_omega) (by wr_omega)).1 (hC_spec 3 (by wr_omega) (by wr_omega)).2.1
        (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e hf_C3 hr_e hr_w).2.2 _ hvk_cell
    obtain ⟨hPe0_vs, hPe_in, hPe_ne, hPe_f, hPe_l, hPe_av0⟩ :=
      liftPathWork_spec hR_cyl D hPe0_in hPe0_ne hPe0_ann
    refine ⟨liftPathWork D P_e0, hPe_in, hPe_ne, by rw [hPe_f, hPe0_f, hQe_f], ?_, hPe_av0, ?_⟩
    · rw [hPe_l, D.hcenter_ports]
      refine List.mem_map.mpr ⟨P_e0.last, ?_, rfl⟩
      rw [D.hΩ_e_T, List.mem_filterMap]
      rcases hPe0_l with ⟨c, hc, hclab⟩; exact ⟨c, hc, hclab⟩
    · intro k v hv hvCk
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hvCk with ⟨u', hu', heq⟩
      have huu' : u = u' := hrel_inj (hPe0_vs u hu) (hlayer_vs (by wr_omega) (by wr_omega) u' hu') heq.symm
      rw [← huu'] at hu'
      exact hPe0_miss_layer (4 + k.1) (by wr_omega) (by wr_omega) u hu
        ((hC_spec (4 + k.1) (by wr_omega) (by wr_omega)).1 ▸ hu')
  · -- Part 2: `P_w` from `(σ + 4, c_w)` to `D.S_work.sites` via `[(σ + 4, c_w), (σ + 5, c_w)]` + `C_{σ+5}`.
    wr_set c_w := 2 * (σ + 5) + 4 + (σ + 4) % 2
    have hstep_w : elemStep (σ + 4, c_w) (σ + 5, c_w) := Or.inr ⟨rfl, Or.inl ⟨rfl, by wr_omega⟩⟩
    have hcs_valid : ∀ p ∈ [(σ + 4, c_w), (σ + 5, c_w)], p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by wr_omega, by wr_omega, hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega)⟩
    have hcs_step : ∀ k (hk : k + 1 < ([(σ + 4, c_w), (σ + 5, c_w)] : List (ℕ × ℕ)).length),
        elemStep (([(σ + 4, c_w), (σ + 5, c_w)] : List (ℕ × ℕ))[k]'(by wr_omega))
          (([(σ + 4, c_w), (σ + 5, c_w)] : List (ℕ × ℕ))[k + 1]'hk) := by
      intro k hk; have hk0 : k = 0 := by simp at hk; wr_omega
      subst hk0; exact hstep_w
    obtain ⟨Q_w, _, hQw_in, hQw_f, hQw_l, hQw_v⟩ :=
      lift_coords_to_compass hh2 B_Z [(σ + 4, c_w), (σ + 5, c_w)] (σ + 4, c_w) (σ + 5, c_w)
        (by simp) rfl rfl (by simp) hcs_valid hcs_step
    have hQw_ne : Q_w.edges ≠ [] := by
      intro h0
      have h1 : Q_w.verts.length = 1 := by have := hQw_in.2.2.1; rw [h0] at this; simp at this; wr_omega
      have hf := (path_verts_getElem_zero' hQw_in.1).trans hQw_f
      have hl := (path_verts_getElem_last' hQw_in.1).trans hQw_l
      have heq : Q_w.verts[0]'(by wr_omega) = Q_w.verts[Q_w.verts.length - 1]'(by wr_omega) := by congr 1; wr_omega
      rw [hf, hl] at heq
      have hgv := B_Z.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int (σ + 4) c_w (by wr_omega) (by wr_omega) (by wr_omega)))
        _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int (σ + 5) c_w (by wr_omega) (by wr_omega) (by wr_omega))) heq
      have := (gridVertex_inj (by wr_omega) (by wr_omega) hgv).1; wr_omega
    have hQw_last_Cw : Q_w.last ∈ (C_comp (σ + 5) (by wr_omega) (by wr_omega)).verts := by
      rw [hQw_l, (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
      exact Or.inl ⟨gridVertex (2 * h) (σ + 5) c_w,
        List.mem_map.mpr ⟨(σ + 5, c_w), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
    have hQw_miss_Cw : ∀ k (hk : k + 1 < Q_w.verts.length),
        Q_w.verts[k]'(by wr_omega) ∉ (C_comp (σ + 5) (by wr_omega) (by wr_omega)).verts := by
      intro k hk hmem
      have hmemw : Q_w.verts[k]'(by wr_omega) ∈ (B_Z.layerCycle (σ + 5)).verts :=
        (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ hmem
      rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * (σ + 5) + 2 < h) B_Z _ hcs_valid hcs_step hQw_v
          (List.getElem_mem (by wr_omega)) hmemw with ⟨p, hp, hpL, hveq⟩ | ⟨m, hm, hp1, _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inl (by wr_omega)) hpL
        · have heq : Q_w.verts[k]'(by wr_omega) = Q_w.verts[Q_w.verts.length - 1]'(by wr_omega) :=
            hveq.trans (hQw_l.symm.trans (path_verts_getElem_last' hQw_in.1).symm)
          have := (List.Nodup.getElem_inj_iff hQw_in.2.1).mp heq; wr_omega
      · have hm0 : m = 0 := by simp at hm; wr_omega
        subst hm0
        exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inl (by wr_omega)) hp1
    obtain ⟨P_w0, hPw0_in, hPw0_ne, hPw0_f, hPw0_l, hPw0_sub, hPw0_pre⟩ :=
      extend_path_to_boundary_track hR_cyl T hGw hAvw hQw_in hQw_ne hQw_last_Cw hQw_miss_Cw
    have hPw0_miss_layer : ∀ ℓ₀ (hℓ₀ : 2 ≤ ℓ₀) (hℓ₀' : ℓ₀ ≤ σ + 3),
        ∀ v ∈ P_w0.verts, v ∉ (B_Z.layerCycle ℓ₀).verts := by
      intro ℓ₀ hℓ₀ hℓ₀' v hv hvL
      rcases hPw0_sub v hv with hvQ | hvCw
      · rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * ℓ₀ + 2 < h) B_Z _ hcs_valid hcs_step hQw_v
            hvQ hvL with ⟨p, hp, hpL, _⟩ | ⟨m, hm, hp1, _⟩
        · have hm0 : p.1 = σ + 4 ∨ p.1 = σ + 5 := by simp at hp; rcases hp with rfl | rfl <;> simp
          exact hnot_in_layer_of_row ℓ₀ p.1 p.2 (by wr_omega) (by wr_omega) (by wr_omega)
            (by simp at hp; rcases hp with rfl | rfl <;> wr_omega)
            (by simp at hp; rcases hp with rfl | rfl <;> wr_omega) hpL
        · have hm0 : m = 0 := by simp at hm; wr_omega
          subst hm0
          exact hnot_in_layer_of_row ℓ₀ (σ + 4) c_w (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) hp1
      · exact Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * (σ + 5) + 2 < h) (by wr_omega : 2 * ℓ₀ + 2 < h) (by wr_omega))
          ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ hvCw) hvL
    -- Connect `(σ + 4, c_w)` back to `C_3` via `zigDown` so every prefix vertex of `P_w0` is in the annulus!
    wr_set cZ : ℕ := 2 * (σ + 5) + 4
    have hzdS := zigDown_spec cZ 3 (σ + 1) (by wr_omega) (by wr_omega)
    have hzd_valid : ∀ p ∈ zigDown cZ 3 (σ + 1), p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
      intro p hp; have hm := hzdS.2.2.2.2.1 p hp
      exact ⟨by wr_omega, by wr_omega, hnc_int p.1 p.2 (by wr_omega) (by wr_omega) (by wr_omega)⟩
    obtain ⟨P_zd, _, hPzd_in, hPzd_f, hPzd_l, hPzd_v⟩ :=
      lift_coords_to_compass hh2 B_Z (zigDown cZ 3 (σ + 1))
        (3, cZ + 3 % 2) (σ + 4, cZ + (σ + 3) % 2)
        hzdS.1 hzdS.2.1 (by simpa [show 3 + (σ + 1) = σ + 4 by wr_omega] using hzdS.2.2.1)
        hzdS.2.2.2.1 hzd_valid hzdS.2.2.2.2.2
    have hzd_miss : ∀ ℓ₀ (hℓ₀ : 2 * ℓ₀ + 2 < h), (ℓ₀ = 2 ∨ ℓ₀ = σ + 5) →
        ∀ x ∈ P_zd.verts, x ∉ (B_Z.layerCycle ℓ₀).verts := by
      intro ℓ₀ hℓ₀ hcase x hx hxL
      have hnot : ∀ p ∈ zigDown cZ 3 (σ + 1), p ∉ elemWallLayerCoords h ℓ₀ := by
        intro p hp; have hm := hzdS.2.2.2.2.1 p hp
        rcases hcase with rfl | rfl
        · exact not_mem_elemWallLayerCoords_of_strip hℓ₀ (Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩))
        · exact not_mem_elemWallLayerCoords_of_strip hℓ₀ (Or.inl (by wr_omega))
      rcases lifted_path_inter_layerCycle hodd hℓ₀ B_Z _ hzd_valid hzdS.2.2.2.2.2 hPzd_v hx hxL with
          ⟨p, hp, hpL, _⟩ | ⟨k, hk, hp1, _⟩
      · exact hnot p hp hpL
      · exact hnot _ (List.getElem_mem (show k < (zigDown cZ 3 (σ + 1)).length by wr_omega)) hp1
    have hPzd_nt_e : ∀ x ∈ P_zd.verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
      hzd_miss 2 (by wr_omega) (Or.inl rfl) x hx
        ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
    have hPzd_nt_w : ∀ x ∈ P_zd.verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
      hzd_miss (σ + 5) (by wr_omega) (Or.inr rfl) x hx
        ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
    have hC4_nt_e : ∀ x ∈ (C_comp (σ + 4) (by wr_omega) (by wr_omega)).verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
      Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * (σ + 4) + 2 < h) (by wr_omega : 2 * 2 + 2 < h) (by wr_omega))
        ((hC_spec (σ + 4) (by wr_omega) (by wr_omega)).1 ▸ hx)
        ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
    have hC4_nt_w : ∀ x ∈ (C_comp (σ + 4) (by wr_omega) (by wr_omega)).verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
      Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * (σ + 4) + 2 < h) (by wr_omega : 2 * (σ + 5) + 2 < h) (by wr_omega))
        ((hC_spec (σ + 4) (by wr_omega) (by wr_omega)).1 ▸ hx)
        ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
    have hPzd_f_C3 : P_zd.first ∈ (C_comp 3 (by wr_omega) (by wr_omega)).verts := by
      rw [hPzd_f, (hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
      exact Or.inl ⟨gridVertex (2 * h) 3 (cZ + 3 % 2),
        List.mem_map.mpr ⟨(3, cZ + 3 % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
    have hPzd_l_C4 : P_zd.last ∈ (C_comp (σ + 4) (by wr_omega) (by wr_omega)).verts := by
      rw [hPzd_l, (hC_spec (σ + 4) (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
      exact Or.inl ⟨gridVertex (2 * h) (σ + 4) (cZ + (σ + 3) % 2),
        List.mem_map.mpr ⟨(σ + 4, cZ + (σ + 3) % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
    have hPw0_f_C4 : P_w0.first ∈ (C_comp (σ + 4) (by wr_omega) (by wr_omega)).verts := by
      rw [hPw0_f, hQw_f, (hC_spec (σ + 4) (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
      exact Or.inl ⟨gridVertex (2 * h) (σ + 4) c_w,
        List.mem_map.mpr ⟨(σ + 4, c_w), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
    have hreach_start_e : Relation.ReflTransGen (AdjAvoid T Γ_e) P_zd.first P_w0.first := by
      have h1 : Relation.ReflTransGen (AdjAvoid T Γ_e) P_zd.first P_zd.last := by
        rw [← path_verts_getElem_zero' hPzd_in.1, ← path_verts_getElem_last' hPzd_in.1]
        exact adjAvoid_of_path T hPzd_in hPzd_nt_e _ _
      exact h1.trans (adjAvoid_of_cycle T (hC_spec (σ + 4) (by wr_omega) (by wr_omega)).2.1 hC4_nt_e hPzd_l_C4 hPw0_f_C4)
    have hreach_start_w : Relation.ReflTransGen (AdjAvoid T Γ_w) P_zd.first P_w0.first := by
      have h1 : Relation.ReflTransGen (AdjAvoid T Γ_w) P_zd.first P_zd.last := by
        rw [← path_verts_getElem_zero' hPzd_in.1, ← path_verts_getElem_last' hPzd_in.1]
        exact adjAvoid_of_path T hPzd_in hPzd_nt_w _ _
      exact h1.trans (adjAvoid_of_cycle T (hC_spec (σ + 4) (by wr_omega) (by wr_omega)).2.1 hC4_nt_w hPzd_l_C4 hPw0_f_C4)
    have hPw0_ann : ∀ (e : Fin B_Z.compassGraph.m), e.1 ∈ P_w0.edges →
        let i := Rendition.cellOfEdge hR_cyl e.2
        T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧
        T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i) := by
      intro e he
      rcases List.mem_iff_getElem.mp he with ⟨k, hk, hkeq⟩
      have hk_v : k + 1 < P_w0.verts.length := by have := hPw0_in.2.2.1; wr_omega
      have hPslice := pathSlice_spec hPw0_in (Nat.zero_le k) (by wr_omega)
      have hnt_w : ∀ x ∈ (pathSlice P_w0 0 k).verts, x ∉ T.trackNodes Γ_w := fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        have hget : (pathSlice P_w0 0 k).verts[j]'hj = P_w0.verts[j]'(by wr_omega) := by
          rw [hPslice.2.2.2.1 j hj]; congr 1; wr_omega
        rw [hget]
        exact hPw0_pre j (by wr_omega)
      have hnt_e : ∀ x ∈ (pathSlice P_w0 0 k).verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
        hPw0_miss_layer 2 (by wr_omega) (by wr_omega) x
          (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
      have hpf : (pathSlice P_w0 0 k).first = P_w0.first := by
        rw [hPslice.2.2.2.2.2.1, path_verts_getElem_zero' hPw0_in.1]
      have hr_e : Relation.ReflTransGen (AdjAvoid T Γ_e) P_zd.first (P_w0.verts[k]'(by wr_omega)) :=
        hreach_start_e.trans (hpf ▸ hPslice.2.2.2.2.2.2 ▸ adjAvoid_path_first_last T hPslice.1 hnt_e)
      have hr_w : Relation.ReflTransGen (AdjAvoid T Γ_w) P_zd.first (P_w0.verts[k]'(by wr_omega)) :=
        hreach_start_w.trans (hpf ▸ hPslice.2.2.2.2.2.2 ▸ adjAvoid_path_first_last T hPslice.1 hnt_w)
      have hvk_cell : P_w0.verts[k]'(by wr_omega) ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts := by
        obtain ⟨helt, _, hjoins⟩ := hPw0_in.2.2.2.2 ⟨k, hk⟩
        rw [list_getD_eq_getElem' _ _ (by wr_omega : k < P_w0.verts.length)] at hjoins
        exact (edge_ends_in_cell_eq hR_cyl (e1 := ⟨_, helt⟩) (e2 := e) (by simpa using hkeq) hjoins).1
      exact (annulus_reach_side hσ B hdisjZ hR_cyl hCyl T (hC_spec 2 (by wr_omega) (by wr_omega)).1
        (hC_spec 3 (by wr_omega) (by wr_omega)).1 (hC_spec 3 (by wr_omega) (by wr_omega)).2.1
        (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e hPzd_f_C3 hr_e hr_w).2.2 _ hvk_cell
    obtain ⟨hPw0_vs, hPw_in, hPw_ne, hPw_f, hPw_l, hPw_av0⟩ :=
      liftPathWork_spec hR_cyl D hPw0_in hPw0_ne hPw0_ann
    refine ⟨liftPathWork D P_w0, hPw_in, hPw_ne, by rw [hPw_f, hPw0_f, hQw_f], ?_, hPw_av0, ?_⟩
    · rw [hPw_l, D.hS_work_sites]
      refine List.mem_map.mpr ⟨P_w0.last, ?_, rfl⟩
      rw [D.hΩ_work_T, List.mem_filterMap]
      rcases hPw0_l with ⟨c, hc, hclab⟩; exact ⟨c, hc, hclab⟩
    · intro k v hv hvCk
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hvCk with ⟨u', hu', heq⟩
      have huu' : u = u' := hrel_inj (hPw0_vs u hu) (hlayer_vs (by wr_omega) (by wr_omega) u' hu') heq.symm
      rw [← huu'] at hu'
      exact hPw0_miss_layer (4 + k.1) (by wr_omega) (by wr_omega) u hu
        ((hC_spec (4 + k.1) (by wr_omega) (by wr_omega)).1 ▸ hu')

private lemma nodeMap_sameFaceSide_cast {M₁ M₂ : NodeMap} (hM : M₁ = M₂)
    {Γ₁ : List (Fin M₁.F)} {Γ₂ : List (Fin M₂.F)}
    {c₁ o₁ : Fin M₁.F} {c₂ o₂ : Fin M₂.F}
    (hc : hM ▸ c₁ = c₂) (ho : hM ▸ o₁ = o₂)
    (hΓ : Γ₁.map (fun x => hM ▸ x) = Γ₂)
    (h : M₂.toMap.SameFaceSide Γ₂ c₂ o₂) :
    M₁.toMap.SameFaceSide Γ₁ c₁ o₁ := by
  subst hM; subst hc; subst ho; rw [List.map_id'] at hΓ; subst hΓ; exact h

private lemma nodeMap_sameFace_lab_cast {M₁ M₂ : NodeMap} (hM : M₁ = M₂)
    {f₁ : Fin M₁.F} {f₂ : Fin M₂.F} (hf : hM ▸ f₁ = f₂) {v : ℕ}
    (h : ∃ z : Fin M₂.F, M₂.SameFace z f₂ ∧ M₂.lab z = some v) :
    ∃ z : Fin M₁.F, M₁.SameFace z f₁ ∧ M₁.lab z = some v := by
  subst hM; subst hf; exact h

/-- Construct the upper and lower annulus bridges `Q_up0`, `Q_dn0` for layer `ℓ` (`4 ≤ ℓ ≤ σ + 3`). -/
private lemma working_ring_bridges {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = ((B.toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp ℓ h1 h2))
    {hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hG3 : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hAv3 : Rendition.AvoidsCenter R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    (hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v)
    (h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    {ℓ : ℕ} (hℓ1 : 4 ≤ ℓ) (hℓ2 : ℓ ≤ σ + 3) :
    let B_Z := B.toDeleteVerts hdisjZ
    let h := 6 * σ + 21
    let Γ_e := T.fullTrace hR_cyl hGe hAve
    let Γ_w := T.fullTrace hR_cyl hGw hAvw
    let base := 2 * (σ + 5) + 4
    let c0 := base
    let c1 := base + 10
    let c2 := base + 20
    let c3 := base + 30
    ∃ (Q_up0 Q_dn0 : Path),
      Q_up0.IsPathIn B_Z.compassGraph {v | v < B_Z.compassGraph.n} {e | e < B_Z.compassGraph.m} ∧
      Q_up0.edges ≠ [] ∧
      Q_up0.first = B_Z.subdiv.vertMap (gridVertex (2 * h) ℓ (c0 + (ℓ - 1) % 2)) ∧
      Q_up0.last = B_Z.subdiv.vertMap (gridVertex (2 * h) ℓ (c2 + (ℓ - 1) % 2)) ∧
      B_Z.subdiv.vertMap (gridVertex (2 * h) 3 (c0 + 1)) ∈ Q_up0.verts ∧
      (∀ (e : Fin B_Z.compassGraph.m), e.1 ∈ Q_up0.edges →
        let i := Rendition.cellOfEdge hR_cyl e.2
        T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧ T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i)) ∧
      (∀ x ∈ Q_up0.inner, x ∉ (C_comp ℓ (by wr_omega) (by wr_omega)).verts) ∧
      Q_dn0.IsPathIn B_Z.compassGraph {v | v < B_Z.compassGraph.n} {e | e < B_Z.compassGraph.m} ∧
      Q_dn0.edges ≠ [] ∧
      Q_dn0.first = B_Z.subdiv.vertMap (gridVertex (2 * h) ℓ (c1 + ℓ % 2)) ∧
      Q_dn0.last = B_Z.subdiv.vertMap (gridVertex (2 * h) ℓ (c3 + ℓ % 2)) ∧
      B_Z.subdiv.vertMap (gridVertex (2 * h) (σ + 4) (c1 + (σ + 3) % 2)) ∈ Q_dn0.verts ∧
      (∀ (e : Fin B_Z.compassGraph.m), e.1 ∈ Q_dn0.edges →
        let i := Rendition.cellOfEdge hR_cyl e.2
        T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧ T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i)) ∧
      (∀ x ∈ Q_dn0.inner, x ∉ (C_comp ℓ (by wr_omega) (by wr_omega)).verts) ∧
      (∀ x ∈ Q_up0.inner, x ∉ Q_dn0.inner) := by
  let B_Z := B.toDeleteVerts hdisjZ
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by wr_omega
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
  let Γ_e := T.fullTrace hR_cyl hGe hAve
  let Γ_w := T.fullTrace hR_cyl hGw hAvw
  let Ck := C_comp ℓ (by wr_omega) (by wr_omega)
  let base := 2 * (σ + 5) + 4
  let c0 := base
  let c1 := base + 10
  let c2 := base + 20
  let c3 := base + 30
  have hann_layer := fun {ℓ'} (h1 : 3 ≤ ℓ') (h2 : ℓ' ≤ σ + 4) =>
    layer_cells_in_annulus hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e h1 h2
  have hmem_top : ∀ j, 2 * ℓ + 1 ≤ j → j ≤ 2 * (h - 1 - ℓ) - 1 →
      B_Z.subdiv.vertMap (gridVertex (2 * h) ℓ j) ∈ Ck.verts := fun j hj1 hj2 => by
    rw [(hC_spec ℓ (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega : 2 * ℓ + 2 < h)).2.1]
    exact Or.inl ⟨gridVertex (2 * h) ℓ j,
      List.mem_map.mpr ⟨(ℓ, j), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
  -- Build upper bridge `Q_up` through row 3 and lower bridge `Q_dn` through row `σ + 4`, lift into `Sh.S_ann`!
  have hupS := upBridgeCoordsAt_spec (cA := c0) (cB := c2) (ℓ := ℓ) (rTop := 3) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  have hup_valid : ∀ p ∈ upBridgeCoordsAt c0 c2 ℓ 3, p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
    intro p hp; have hm := hupS.2.2.2.2.2.1 p hp
    exact ⟨by wr_omega, by wr_omega, hnc_int p.1 p.2 (by wr_omega) (by wr_omega) (by wr_omega)⟩
  obtain ⟨Q_up0, _, hQup0_in, hQup0_f, hQup0_l, hQup0_v⟩ :=
    lift_coords_to_compass hh2 B_Z (upBridgeCoordsAt c0 c2 ℓ 3)
      (ℓ, c0 + (ℓ - 1) % 2) (ℓ, c2 + (ℓ - 1) % 2)
      hupS.1 hupS.2.1 hupS.2.2.1 hupS.2.2.2.2.1 hup_valid hupS.2.2.2.2.2.2
  have hdnS := downBridgeCoords_spec (cA := c1) (cB := c3) (ℓ := ℓ) (rBot := σ + 4) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  have hdn_valid : ∀ p ∈ downBridgeCoords c1 c3 ℓ (σ + 4), p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
    intro p hp; have hm := hdnS.2.2.2.2.2.1 p hp
    exact ⟨by wr_omega, by wr_omega, hnc_int p.1 p.2 (by wr_omega) (by wr_omega) (by wr_omega)⟩
  obtain ⟨Q_dn0, _, hQdn0_in, hQdn0_f, hQdn0_l, hQdn0_v⟩ :=
    lift_coords_to_compass hh2 B_Z (downBridgeCoords c1 c3 ℓ (σ + 4))
      (ℓ, c1 + ℓ % 2) (ℓ, c3 + ℓ % 2)
      hdnS.1 hdnS.2.1 hdnS.2.2.1 hdnS.2.2.2.2.1 hdn_valid hdnS.2.2.2.2.2.2
  -- Helper: both `Q_up0` and `Q_dn0` stay strictly inside rows `3 .. σ + 4` and columns `c0 .. c3 + 1`,
  -- hence miss layers `2` and `σ + 5` completely, and are reachable from `C_3`, so all edges are in the annulus!
  have hbridge_miss_ew : ∀ (cs : List (ℕ × ℕ)) (hval : ∀ p ∈ cs, p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false)
      (hstep : ∀ k (hk : k + 1 < cs.length), elemStep (cs[k]'(by wr_omega)) (cs[k + 1]'hk))
      (hrow : ∀ p ∈ cs, 3 ≤ p.1 ∧ p.1 ≤ σ + 4 ∧ base ≤ p.2 ∧ p.2 ≤ base + 31)
      {Q : Path} (hQv : ∀ x, x ∈ Q.verts ↔ (∃ p ∈ cs, x = B_Z.subdiv.vertMap (gridVertex (2 * h) p.1 p.2)) ∨
        ∃ (k : ℕ) (hk : k + 1 < cs.length),
          let p1 := cs[k]'(by wr_omega)
          let p2 := cs[k + 1]'hk
          x ∈ (B_Z.subdiv.edgePath s(gridVertex (2 * h) p1.1 p1.2, gridVertex (2 * h) p2.1 p2.2)).verts),
      ∀ x ∈ Q.verts, x ∉ (B_Z.layerCycle 2).verts ∧ x ∉ (B_Z.layerCycle (σ + 5)).verts := by
    intro cs hval hstep hrow Q hQv x hx
    constructor <;> intro hxL
    · rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * 2 + 2 < h) B_Z cs hval hstep hQv hx hxL with
          ⟨p, hp, hpL, _⟩ | ⟨k, hk, hp1, _⟩
      · have hr := hrow p hp
        exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩)) hpL
      · let p := cs[k]'(Nat.lt_of_succ_lt hk)
        have hr := hrow p (List.getElem_mem _)
        have hp1' : (p.1, p.2) ∈ elemWallLayerCoords h 2 := by simpa [p] using hp1
        exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩)) hp1'
    · rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * (σ + 5) + 2 < h) B_Z cs hval hstep hQv hx hxL with
          ⟨p, hp, hpL, _⟩ | ⟨k, hk, hp1, _⟩
      · have hr := hrow p hp
        exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inl (by wr_omega)) hpL
      · let p := cs[k]'(Nat.lt_of_succ_lt hk)
        have hr := hrow p (List.getElem_mem _)
        have hp1' : (p.1, p.2) ∈ elemWallLayerCoords h (σ + 5) := by simpa [p] using hp1
        exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inl (by wr_omega)) hp1'
  have hQup0_miss := hbridge_miss_ew _ hup_valid hupS.2.2.2.2.2.2
    (fun p hp => by have := hupS.2.2.2.2.2.1 p hp; wr_omega) hQup0_v
  have hQdn0_miss := hbridge_miss_ew _ hdn_valid hdnS.2.2.2.2.2.2
    (fun p hp => by have := hdnS.2.2.2.2.2.1 p hp; wr_omega) hQdn0_v
  -- Every edge of `Q_up0` and `Q_dn0` lies in an annulus cell!
  have hQup0_mid : B_Z.subdiv.vertMap (gridVertex (2 * h) 3 (c0 + 1)) ∈ Q_up0.verts :=
    (hQup0_v _).mpr (Or.inl ⟨(3, c0 + 1), hupS.2.2.2.1, rfl⟩)
  have hQup0_mid_C3 : B_Z.subdiv.vertMap (gridVertex (2 * h) 3 (c0 + 1)) ∈ (C_comp 3 (by wr_omega) (by wr_omega)).verts := by
    rw [(hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
    exact Or.inl ⟨gridVertex (2 * h) 3 (c0 + 1),
      List.mem_map.mpr ⟨(3, c0 + 1), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
  have hQup0_ann : ∀ (e : Fin B_Z.compassGraph.m), e.1 ∈ Q_up0.edges →
      let i := Rendition.cellOfEdge hR_cyl e.2
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧ T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i) := by
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨m, hm, hmeq⟩
    obtain ⟨helt, _, hjoins⟩ := hQup0_in.2.2.2.2 ⟨m, hm⟩
    have hm_v : m < Q_up0.verts.length := by have := hQup0_in.2.2.1; wr_omega
    rw [list_getD_eq_getElem' _ _ hm_v] at hjoins
    have hvc : Q_up0.verts[m]'hm_v ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts :=
      (edge_ends_in_cell_eq hR_cyl (e1 := ⟨_, helt⟩) (e2 := e) (by simpa using hmeq) hjoins).1
    rcases List.mem_iff_getElem.mp hQup0_mid with ⟨im, him, him_eq⟩
    have hnt_e : ∀ x ∈ Q_up0.verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
      (hQup0_miss x hx).1 ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
    have hnt_w : ∀ x ∈ Q_up0.verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
      (hQup0_miss x hx).2 ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
    exact (annulus_reach_side hσ B hdisjZ hR_cyl hCyl T (hC_spec 2 (by wr_omega) (by wr_omega)).1
      (hC_spec 3 (by wr_omega) (by wr_omega)).1 (hC_spec 3 (by wr_omega) (by wr_omega)).2.1
      (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e hQup0_mid_C3
      (him_eq ▸ adjAvoid_of_path T hQup0_in hnt_e him hm_v)
      (him_eq ▸ adjAvoid_of_path T hQup0_in hnt_w him hm_v)).2.2 _ hvc
  have hQdn0_mid : B_Z.subdiv.vertMap (gridVertex (2 * h) (σ + 4) (c1 + (σ + 3) % 2)) ∈ Q_dn0.verts :=
    (hQdn0_v _).mpr (Or.inl ⟨(σ + 4, c1 + (σ + 3) % 2), hdnS.2.2.2.1, rfl⟩)
  have hQdn0_ann : ∀ (e : Fin B_Z.compassGraph.m), e.1 ∈ Q_dn0.edges →
      let i := Rendition.cellOfEdge hR_cyl e.2
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧ T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i) := by
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨m, hm, hmeq⟩
    obtain ⟨helt, _, hjoins⟩ := hQdn0_in.2.2.2.2 ⟨m, hm⟩
    have hm_v : m < Q_dn0.verts.length := by have := hQdn0_in.2.2.1; wr_omega
    rw [list_getD_eq_getElem' _ _ hm_v] at hjoins
    have hvc : Q_dn0.verts[m]'hm_v ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts :=
      (edge_ends_in_cell_eq hR_cyl (e1 := ⟨_, helt⟩) (e2 := e) (by simpa using hmeq) hjoins).1
    -- Connect `Q_dn0.first ∈ C_comp ℓ` to `C_3` via `zigDown`!
    have hnt_e : ∀ x ∈ Q_dn0.verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
      (hQdn0_miss x hx).1 ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
    have hnt_w : ∀ x ∈ Q_dn0.verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
      (hQdn0_miss x hx).2 ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
    have hdn_f_Ck : Q_dn0.first ∈ Ck.verts := by rw [hQdn0_f]; exact hmem_top _ (by wr_omega) (by wr_omega)
    have hzdS := zigDown_spec base 3 (ℓ - 3) (by wr_omega) (by wr_omega)
    have hzd_v : ∀ p ∈ zigDown base 3 (ℓ - 3), p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
      intro p hp; have hm' := hzdS.2.2.2.2.1 p hp
      exact ⟨by wr_omega, by wr_omega, hnc_int p.1 p.2 (by wr_omega) (by wr_omega) (by wr_omega)⟩
    obtain ⟨Pz, _, hPz_in, hPz_f, hPz_l, hPz_v⟩ :=
      lift_coords_to_compass hh2 B_Z (zigDown base 3 (ℓ - 3))
        (3, base + 3 % 2) (ℓ, base + (ℓ - 1) % 2)
        hzdS.1 hzdS.2.1 (by simpa [show 3 + (ℓ - 3) = ℓ by wr_omega] using hzdS.2.2.1)
        hzdS.2.2.2.1 hzd_v hzdS.2.2.2.2.2
    have hPz_miss := hbridge_miss_ew _ hzd_v hzdS.2.2.2.2.2 (fun p hp => by have := hzdS.2.2.2.2.1 p hp; wr_omega) hPz_v
    have hPz_nt_e : ∀ x ∈ Pz.verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
      (hPz_miss x hx).1 ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
    have hPz_nt_w : ∀ x ∈ Pz.verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
      (hPz_miss x hx).2 ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
    have hCk_nt_e : ∀ x ∈ Ck.verts, x ∉ T.trackNodes Γ_e := fun x hx => (hann_layer (by wr_omega) (by wr_omega) x hx).1
    have hCk_nt_w : ∀ x ∈ Ck.verts, x ∉ T.trackNodes Γ_w := fun x hx => (hann_layer (by wr_omega) (by wr_omega) x hx).2.1
    have hPzf_C3 : Pz.first ∈ (C_comp 3 (by wr_omega) (by wr_omega)).verts := by
      rw [hPz_f, (hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
      exact Or.inl ⟨gridVertex (2 * h) 3 (base + 3 % 2),
        List.mem_map.mpr ⟨(3, base + 3 % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
    have hPzl_Ck : Pz.last ∈ Ck.verts := by rw [hPz_l]; exact hmem_top _ (by wr_omega) (by wr_omega)
    have hr_e : Relation.ReflTransGen (AdjAvoid T Γ_e) Pz.first (Q_dn0.verts[m]'hm_v) := by
      have h1 := adjAvoid_path_first_last T hPz_in hPz_nt_e
      have h2 := adjAvoid_of_cycle T (hC_spec ℓ (by wr_omega) (by wr_omega)).2.1 hCk_nt_e hPzl_Ck hdn_f_Ck
      have h3 : Relation.ReflTransGen (AdjAvoid T Γ_e) Q_dn0.first (Q_dn0.verts[m]'hm_v) := by
        rw [← path_verts_getElem_zero' hQdn0_in.1]; exact adjAvoid_of_path T hQdn0_in hnt_e _ hm_v
      exact (h1.trans h2).trans h3
    have hr_w : Relation.ReflTransGen (AdjAvoid T Γ_w) Pz.first (Q_dn0.verts[m]'hm_v) := by
      have h1 := adjAvoid_path_first_last T hPz_in hPz_nt_w
      have h2 := adjAvoid_of_cycle T (hC_spec ℓ (by wr_omega) (by wr_omega)).2.1 hCk_nt_w hPzl_Ck hdn_f_Ck
      have h3 : Relation.ReflTransGen (AdjAvoid T Γ_w) Q_dn0.first (Q_dn0.verts[m]'hm_v) := by
        rw [← path_verts_getElem_zero' hQdn0_in.1]; exact adjAvoid_of_path T hQdn0_in hnt_w _ hm_v
      exact (h1.trans h2).trans h3
    exact (annulus_reach_side hσ B hdisjZ hR_cyl hCyl T (hC_spec 2 (by wr_omega) (by wr_omega)).1
      (hC_spec 3 (by wr_omega) (by wr_omega)).1 (hC_spec 3 (by wr_omega) (by wr_omega)).2.1
      (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e hPzf_C3 hr_e hr_w).2.2 _ hvc
  have hQup0_ne : Q_up0.edges ≠ [] := by
    intro h0
    have h1 : Q_up0.verts.length = 1 := by have := hQup0_in.2.2.1; rw [h0] at this; simp at this; wr_omega
    have heq : Q_up0.first = Q_up0.last := by
      rw [← path_verts_getElem_zero' hQup0_in.1, ← path_verts_getElem_last' hQup0_in.1]; congr 1; wr_omega
    rw [hQup0_f, hQup0_l] at heq
    have := B_Z.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega)))
      _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega))) heq
    have := (gridVertex_inj (by wr_omega) (by wr_omega) this).2; wr_omega
  have hQdn0_ne : Q_dn0.edges ≠ [] := by
    intro h0
    have h1 : Q_dn0.verts.length = 1 := by have := hQdn0_in.2.2.1; rw [h0] at this; simp at this; wr_omega
    have heq : Q_dn0.first = Q_dn0.last := by
      rw [← path_verts_getElem_zero' hQdn0_in.1, ← path_verts_getElem_last' hQdn0_in.1]; congr 1; wr_omega
    rw [hQdn0_f, hQdn0_l] at heq
    have := B_Z.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega)))
      _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega))) heq
    have := (gridVertex_inj (by wr_omega) (by wr_omega) this).2; wr_omega
  -- `Q_up0.inner` avoids `Ck.verts` and `Q_dn0.inner` avoids `Ck.verts`, and they are disjoint!
  have hQup0_inner_av : ∀ x ∈ Q_up0.inner, x ∉ Ck.verts := by
    intro x hx hxCk
    have hxL : x ∈ (B_Z.layerCycle ℓ).verts := (hC_spec ℓ (by wr_omega) (by wr_omega)).1 ▸ hxCk
    have hxv : x ∈ Q_up0.verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
    have hne_fl : x ≠ Q_up0.first ∧ x ≠ Q_up0.last := by
      rcases List.mem_iff_getElem.mp hx with ⟨m, hm, rfl⟩
      simp only [Path.inner, List.length_dropLast, List.length_tail] at hm
      simp only [Path.inner, List.getElem_dropLast, List.getElem_tail]
      constructor <;> intro heq
      · rw [← path_verts_getElem_zero' hQup0_in.1] at heq
        have := (List.Nodup.getElem_inj_iff hQup0_in.2.1).mp heq; wr_omega
      · rw [← path_verts_getElem_last' hQup0_in.1] at heq
        have := (List.Nodup.getElem_inj_iff hQup0_in.2.1).mp heq; wr_omega
    have hp_eq : ∀ p ∈ upBridgeCoordsAt c0 c2 ℓ 3, p ∈ elemWallLayerCoords h ℓ →
        p = (ℓ, c0 + (ℓ - 1) % 2) ∨ p = (ℓ, c2 + (ℓ - 1) % 2) := by
      intro p hp hpL; have hm := hupS.2.2.2.2.2.1 p hp
      apply hm.2.2.2.2; by_contra hne
      exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inl (by wr_omega)) hpL
    rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * ℓ + 2 < h) B_Z _ hup_valid hupS.2.2.2.2.2.2 hQup0_v hxv hxL with
        ⟨p, hp, hpL, rfl⟩ | ⟨m, hm, hp1, hp2⟩
    · rcases hp_eq p hp hpL with rfl | rfl
      · exact hne_fl.1 hQup0_f.symm
      · exact hne_fl.2 hQup0_l.symm
    · have hm1 := hp_eq _ (List.getElem_mem (by wr_omega)) hp1
      have hm2 := hp_eq _ (List.getElem_mem hm) hp2
      have hst := hupS.2.2.2.2.2.2 m hm
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rw [h1, h2] at hst <;>
        rcases hst with ⟨_, hcol⟩ | ⟨hcol, _⟩ <;> wr_omega
  have hQdn0_inner_av : ∀ x ∈ Q_dn0.inner, x ∉ Ck.verts := by
    intro x hx hxCk
    have hxL : x ∈ (B_Z.layerCycle ℓ).verts := (hC_spec ℓ (by wr_omega) (by wr_omega)).1 ▸ hxCk
    have hxv : x ∈ Q_dn0.verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
    have hne_fl : x ≠ Q_dn0.first ∧ x ≠ Q_dn0.last := by
      rcases List.mem_iff_getElem.mp hx with ⟨m, hm, rfl⟩
      simp only [Path.inner, List.length_dropLast, List.length_tail] at hm
      simp only [Path.inner, List.getElem_dropLast, List.getElem_tail]
      constructor <;> intro heq
      · rw [← path_verts_getElem_zero' hQdn0_in.1] at heq
        have := (List.Nodup.getElem_inj_iff hQdn0_in.2.1).mp heq; wr_omega
      · rw [← path_verts_getElem_last' hQdn0_in.1] at heq
        have := (List.Nodup.getElem_inj_iff hQdn0_in.2.1).mp heq; wr_omega
    have hp_eq : ∀ p ∈ downBridgeCoords c1 c3 ℓ (σ + 4), p ∈ elemWallLayerCoords h ℓ →
        p = (ℓ, c1 + ℓ % 2) ∨ p = (ℓ, c3 + ℓ % 2) := by
      intro p hp hpL; have hm := hdnS.2.2.2.2.2.1 p hp
      apply hm.2.2.2.2; by_contra hne
      exact not_mem_elemWallLayerCoords_of_strip (by wr_omega) (Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩)) hpL
    rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * ℓ + 2 < h) B_Z _ hdn_valid hdnS.2.2.2.2.2.2 hQdn0_v hxv hxL with
        ⟨p, hp, hpL, rfl⟩ | ⟨m, hm, hp1, hp2⟩
    · rcases hp_eq p hp hpL with rfl | rfl
      · exact hne_fl.1 hQdn0_f.symm
      · exact hne_fl.2 hQdn0_l.symm
    · have hm1 := hp_eq _ (List.getElem_mem (by wr_omega)) hp1
      have hm2 := hp_eq _ (List.getElem_mem hm) hp2
      have hst := hdnS.2.2.2.2.2.2 m hm
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rw [h1, h2] at hst <;>
        rcases hst with ⟨_, hcol⟩ | ⟨hcol, _⟩ <;> wr_omega
  have hdisj_inner0 : ∀ x ∈ Q_up0.inner, x ∉ Q_dn0.inner := by
    intro x hx1 hx2
    have hxv1 : x ∈ Q_up0.verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx1)
    have hxv2 : x ∈ Q_dn0.verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx2)
    -- Every vertex in `Q_up0.inner` has row `< ℓ` (on `upBridgeCoordsAt`, only endpoints have row `ℓ`),
    -- whereas every vertex in `Q_dn0.inner` has row `> ℓ`!
    have hrow_up : ∀ p ∈ upBridgeCoordsAt c0 c2 ℓ 3, p.1 = ℓ → B_Z.subdiv.vertMap (gridVertex (2 * h) p.1 p.2) ∈ Ck.verts := by
      intro p hp hpℓ
      rcases (hupS.2.2.2.2.2.1 p hp).2.2.2.2 hpℓ with rfl | rfl <;> exact hmem_top _ (by wr_omega) (by wr_omega)
    have hrow_dn : ∀ p ∈ downBridgeCoords c1 c3 ℓ (σ + 4), p.1 = ℓ → B_Z.subdiv.vertMap (gridVertex (2 * h) p.1 p.2) ∈ Ck.verts := by
      intro p hp hpℓ
      rcases (hdnS.2.2.2.2.2.1 p hp).2.2.2.2 hpℓ with rfl | rfl <;> exact hmem_top _ (by wr_omega) (by wr_omega)
    have hpt_lt : ∀ {p}, p ∈ upBridgeCoordsAt c0 c2 ℓ 3 → x = B_Z.subdiv.vertMap (gridVertex (2 * h) p.1 p.2) → p.1 < ℓ := by
      intro p hp hxe; have := (hupS.2.2.2.2.2.1 p hp).2.1
      by_contra hge; exact hQup0_inner_av x hx1 (hxe ▸ hrow_up p hp (by wr_omega))
    have hpt_gt : ∀ {p}, p ∈ downBridgeCoords c1 c3 ℓ (σ + 4) → x = B_Z.subdiv.vertMap (gridVertex (2 * h) p.1 p.2) → ℓ < p.1 := by
      intro p hp hxe; have := (hdnS.2.2.2.2.2.1 p hp).1
      by_contra hle; exact hQdn0_inner_av x hx2 (hxe ▸ hrow_dn p hp (by wr_omega))
    have hmem_v : ∀ p ∈ upBridgeCoordsAt c0 c2 ℓ 3, gridVertex (2 * h) p.1 p.2 ∈ elemWallVerts h h :=
      fun p hp => gridVertex_mem_elemWallVerts (hup_valid p hp).1 (hup_valid p hp).2.1 (hup_valid p hp).2.2
    have hmem_v2 : ∀ p ∈ downBridgeCoords c1 c3 ℓ (σ + 4), gridVertex (2 * h) p.1 p.2 ∈ elemWallVerts h h :=
      fun p hp => gridVertex_mem_elemWallVerts (hdn_valid p hp).1 (hdn_valid p hp).2.1 (hdn_valid p hp).2.2
    have hadj_of_step : ∀ {p q : ℕ × ℕ}, (p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false) →
        (q.1 < h ∧ q.2 < 2 * h ∧ isElemWallCorner h h q.1 q.2 = false) → elemStep p q →
        (elemWallAdj h h).Adj (gridVertex (2 * h) p.1 p.2) (gridVertex (2 * h) q.1 q.2) :=
      fun {p q} hp hq hs => ⟨p.1, p.2, q.1, q.2, rfl, rfl, hp.1, hp.2.1, hq.1, hq.2.1, hp.2.2, hq.2.2, hs⟩
    -- Every vertex `x ∈ Q_up0.inner` is either a branch vertex with row `< ℓ` or an edgePath inner vertex
    -- whose edge has at least one endpoint with row `< ℓ`, while every edge of `Q_dn0` has BOTH endpoints with row `≥ ℓ`!
    rcases (hQup0_v x).mp hxv1 with ⟨p1, hp1, rfl⟩ | ⟨k1, hk1, hme1⟩
    · have hp1_lt := hpt_lt hp1 rfl
      rcases (hQdn0_v _).mp hxv2 with ⟨p2, hp2, heq⟩ | ⟨k2, hk2, hme2⟩
      · have := B_Z.subdiv.vertMap_inj _ (hmem_v p1 hp1) _ (hmem_v2 p2 hp2) heq
        have := (gridVertex_inj (hup_valid p1 hp1).2.1 (hdn_valid p2 hp2).2.1 this).1
        have := (hdnS.2.2.2.2.2.1 p2 hp2).1; wr_omega
      · let q2a := (downBridgeCoords c1 c3 ℓ (σ + 4))[k2]'(by wr_omega)
        let q2b := (downBridgeCoords c1 c3 ℓ (σ + 4))[k2 + 1]'hk2
        rcases subdiv_vertMap_on_edgePath_ends B_Z.subdiv
          (hmem_v2 q2a (List.getElem_mem _)) (hmem_v2 q2b (List.getElem_mem _))
          (hadj_of_step (hdn_valid q2a (List.getElem_mem _)) (hdn_valid q2b (List.getElem_mem _))
            (hdnS.2.2.2.2.2.2 k2 hk2)) (hmem_v p1 hp1) hme2 with heq | heq
        · have := (gridVertex_inj (hup_valid p1 hp1).2.1 (hdn_valid q2a (List.getElem_mem _)).2.1 heq).1
          have := (hdnS.2.2.2.2.2.1 q2a (List.getElem_mem _)).1; wr_omega
        · have := (gridVertex_inj (hup_valid p1 hp1).2.1 (hdn_valid q2b (List.getElem_mem _)).2.1 heq).1
          have := (hdnS.2.2.2.2.2.1 q2b (List.getElem_mem _)).1; wr_omega
    · rcases (hQdn0_v x).mp hxv2 with ⟨p2, hp2, rfl⟩ | ⟨k2, hk2, hme2⟩
      · have hp2_gt := hpt_gt hp2 rfl
        let q1a := (upBridgeCoordsAt c0 c2 ℓ 3)[k1]'(by wr_omega)
        let q1b := (upBridgeCoordsAt c0 c2 ℓ 3)[k1 + 1]'hk1
        rcases subdiv_vertMap_on_edgePath_ends B_Z.subdiv
          (hmem_v q1a (List.getElem_mem _)) (hmem_v q1b (List.getElem_mem _))
          (hadj_of_step (hup_valid q1a (List.getElem_mem _)) (hup_valid q1b (List.getElem_mem _))
            (hupS.2.2.2.2.2.2 k1 hk1)) (hmem_v2 p2 hp2) hme1 with heq | heq
        · have := (gridVertex_inj (hdn_valid p2 hp2).2.1 (hup_valid q1a (List.getElem_mem _)).2.1 heq).1
          have := (hupS.2.2.2.2.2.1 q1a (List.getElem_mem _)).2.1; wr_omega
        · have := (gridVertex_inj (hdn_valid p2 hp2).2.1 (hup_valid q1b (List.getElem_mem _)).2.1 heq).1
          have := (hupS.2.2.2.2.2.1 q1b (List.getElem_mem _)).2.1; wr_omega
      · -- `x` is on BOTH `edgePath`s: since no edge of `upBridge` has both endpoints at row `ℓ` and no edge of `dnBridge`
        -- has any endpoint at row `< ℓ`, the two `Sym2` edges are distinct, and `x` cannot be a branch vertex of either!
        let a1 := (upBridgeCoordsAt c0 c2 ℓ 3)[k1]'(by wr_omega)
        let b1 := (upBridgeCoordsAt c0 c2 ℓ 3)[k1 + 1]'hk1
        let a2 := (downBridgeCoords c1 c3 ℓ (σ + 4))[k2]'(by wr_omega)
        let b2 := (downBridgeCoords c1 c3 ℓ (σ + 4))[k2 + 1]'hk2
        have ha1m := hupS.2.2.2.2.2.1 a1 (List.getElem_mem _)
        have hb1m := hupS.2.2.2.2.2.1 b1 (List.getElem_mem _)
        have ha2m := hdnS.2.2.2.2.2.1 a2 (List.getElem_mem _)
        have hb2m := hdnS.2.2.2.2.2.1 b2 (List.getElem_mem _)
        have hne_s : s(gridVertex (2 * h) a1.1 a1.2, gridVertex (2 * h) b1.1 b1.2) ≠
            s(gridVertex (2 * h) a2.1 a2.2, gridVertex (2 * h) b2.1 b2.2) := by
          intro hs
          have hlt1 : a1.1 < ℓ ∨ b1.1 < ℓ := by
            by_contra hboth; push Not at hboth
            have h1 := ha1m.2.2.2.2 (by wr_omega); have h2 := hb1m.2.2.2.2 (by wr_omega)
            have hst : elemStep a1 b1 := hupS.2.2.2.2.2.2 k1 hk1
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hst <;>
              rcases hst with ⟨_, hc⟩ | ⟨hc, _⟩ <;> wr_omega
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · have := (gridVertex_inj (hup_valid a1 (List.getElem_mem _)).2.1 (hdn_valid a2 (List.getElem_mem _)).2.1 e1).1
            have := (gridVertex_inj (hup_valid b1 (List.getElem_mem _)).2.1 (hdn_valid b2 (List.getElem_mem _)).2.1 e2).1; wr_omega
          · have := (gridVertex_inj (hup_valid a1 (List.getElem_mem _)).2.1 (hdn_valid b2 (List.getElem_mem _)).2.1 e1).1
            have := (gridVertex_inj (hup_valid b1 (List.getElem_mem _)).2.1 (hdn_valid a2 (List.getElem_mem _)).2.1 e2).1; wr_omega
        have hP1 := B_Z.subdiv.edgePath_valid _ (hmem_v a1 (List.getElem_mem _)) _ (hmem_v b1 (List.getElem_mem _))
          (hadj_of_step (hup_valid a1 (List.getElem_mem _)) (hup_valid b1 (List.getElem_mem _)) (hupS.2.2.2.2.2.2 k1 hk1))
        have hP2 := B_Z.subdiv.edgePath_valid _ (hmem_v2 a2 (List.getElem_mem _)) _ (hmem_v2 b2 (List.getElem_mem _))
          (hadj_of_step (hdn_valid a2 (List.getElem_mem _)) (hdn_valid b2 (List.getElem_mem _)) (hdnS.2.2.2.2.2.2 k2 hk2))
        have hne_end : ∀ (P : Path) (p q : ℕ × ℕ), P.verts ≠ [] → x ∈ P.verts →
            ((P.first = B_Z.subdiv.vertMap (gridVertex (2 * h) p.1 p.2) ∧ P.last = B_Z.subdiv.vertMap (gridVertex (2 * h) q.1 q.2)) ∨
             (P.first = B_Z.subdiv.vertMap (gridVertex (2 * h) q.1 q.2) ∧ P.last = B_Z.subdiv.vertMap (gridVertex (2 * h) p.1 p.2))) →
            x ≠ B_Z.subdiv.vertMap (gridVertex (2 * h) p.1 p.2) →
            x ≠ B_Z.subdiv.vertMap (gridVertex (2 * h) q.1 q.2) → x ∈ P.inner := by
          intro P p q hneP hxm hfl hx1' hx2'
          rcases List.mem_iff_getElem.mp hxm with ⟨m, hm, hmeq⟩
          have hm0 : m ≠ 0 := fun h0 => by
            subst h0; rw [path_verts_getElem_zero' hneP] at hmeq
            rcases hfl with ⟨hf, _⟩ | ⟨hf, _⟩ <;> [exact hx1' (hmeq.symm.trans hf); exact hx2' (hmeq.symm.trans hf)]
          have hml : m ≠ P.verts.length - 1 := fun hl => by
            have hget : P.verts[m]'hm = P.last := by rw [← path_verts_getElem_last' hneP]; congr 1
            rw [hget] at hmeq
            rcases hfl with ⟨_, hl'⟩ | ⟨_, hl'⟩ <;> [exact hx2' (hmeq.symm.trans hl'); exact hx1' (hmeq.symm.trans hl')]
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail, ← hmeq]; congr 1; wr_omega
        have hnot_v1 : x ≠ B_Z.subdiv.vertMap (gridVertex (2 * h) a1.1 a1.2) ∧
            x ≠ B_Z.subdiv.vertMap (gridVertex (2 * h) b1.1 b1.2) := by
          constructor <;> intro hxe
          · have := hpt_lt (p := a1) (List.getElem_mem _) hxe
            rcases subdiv_vertMap_on_edgePath_ends B_Z.subdiv (hmem_v2 a2 (List.getElem_mem _))
              (hmem_v2 b2 (List.getElem_mem _))
              (hadj_of_step (hdn_valid a2 (List.getElem_mem _)) (hdn_valid b2 (List.getElem_mem _)) (hdnS.2.2.2.2.2.2 k2 hk2))
              (hmem_v a1 (List.getElem_mem _)) (hxe ▸ hme2) with heq | heq
            · have := (gridVertex_inj (hup_valid a1 (List.getElem_mem _)).2.1 (hdn_valid a2 (List.getElem_mem _)).2.1 heq).1; wr_omega
            · have := (gridVertex_inj (hup_valid a1 (List.getElem_mem _)).2.1 (hdn_valid b2 (List.getElem_mem _)).2.1 heq).1; wr_omega
          · have := hpt_lt (p := b1) (List.getElem_mem _) hxe
            rcases subdiv_vertMap_on_edgePath_ends B_Z.subdiv (hmem_v2 a2 (List.getElem_mem _))
              (hmem_v2 b2 (List.getElem_mem _))
              (hadj_of_step (hdn_valid a2 (List.getElem_mem _)) (hdn_valid b2 (List.getElem_mem _)) (hdnS.2.2.2.2.2.2 k2 hk2))
              (hmem_v b1 (List.getElem_mem _)) (hxe ▸ hme2) with heq | heq
            · have := (gridVertex_inj (hup_valid b1 (List.getElem_mem _)).2.1 (hdn_valid a2 (List.getElem_mem _)).2.1 heq).1; wr_omega
            · have := (gridVertex_inj (hup_valid b1 (List.getElem_mem _)).2.1 (hdn_valid b2 (List.getElem_mem _)).2.1 heq).1; wr_omega
        exact B_Z.subdiv.edgePath_disjoint _ (hmem_v a1 (List.getElem_mem _)) _ (hmem_v b1 (List.getElem_mem _))
          (hadj_of_step (hup_valid a1 (List.getElem_mem _)) (hup_valid b1 (List.getElem_mem _)) (hupS.2.2.2.2.2.2 k1 hk1))
          _ (hmem_v2 a2 (List.getElem_mem _)) _ (hmem_v2 b2 (List.getElem_mem _))
          (hadj_of_step (hdn_valid a2 (List.getElem_mem _)) (hdn_valid b2 (List.getElem_mem _)) (hdnS.2.2.2.2.2.2 k2 hk2))
          hne_s x (hne_end _ a1 b1 hP1.1.1 hme1 hP1.2 hnot_v1.1 hnot_v1.2) hme2
  exact ⟨Q_up0, Q_dn0, hQup0_in, hQup0_ne, hQup0_f, hQup0_l, hQup0_mid, hQup0_ann, hQup0_inner_av,
    hQdn0_in, hQdn0_ne, hQdn0_f, hQdn0_l, hQdn0_mid, hQdn0_ann, hQdn0_inner_av, hdisj_inner0⟩

private lemma path_edges_on_side_of_inner {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (arcChoice : Fin R.cells.length → Bool)
    {f_side : Fin T.map.F} {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_inn : ∀ v ∈ P.inner, v ∉ T.trackNodes Γ)
    {v₀ : ℕ} (hv₀ : v₀ ∈ P.inner)
    (hv₀_side : ∀ c : Fin R.cells.length, v₀ ∈ R.cells[c].verts →
      T.map.toMap.SameFaceSide Γ f_side (T.shrunkFace arcChoice c)) :
    ∀ e ∈ P.edges, ∃ he : e < S.graph.m,
      T.map.toMap.SameFaceSide Γ f_side (T.shrunkFace arcChoice (Rendition.cellOfEdge hR he)) := by
  have hv_mem : v₀ ∈ P.verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv₀)
  rcases List.mem_iff_getElem.mp hv_mem with ⟨im, him, him_eq⟩
  have him_e2 : im < P.edges.length := by
    have hlen := hP.2.2.1
    have hne_l : P.verts[im]'him ≠ P.last := by
      rcases List.mem_iff_getElem.mp hv₀ with ⟨j, hj, hjeq⟩
      simp only [Path.inner, List.length_dropLast, List.length_tail] at hj
      simp only [Path.inner, List.getElem_dropLast, List.getElem_tail] at hjeq
      intro hl; rw [← path_verts_getElem_last' hP.1] at hl
      have h1 := (List.Nodup.getElem_inj_iff hP.2.1).mp (him_eq.trans hjeq.symm)
      have h2 := (List.Nodup.getElem_inj_iff hP.2.1).mp hl; wr_omega
    by_contra hge
    have : im = P.verts.length - 1 := by wr_omega
    exact hne_l (by rw [← path_verts_getElem_last' hP.1]; congr 1)
  obtain ⟨hem_lt, _, hjoins_m⟩ := hP.2.2.2.2 ⟨im, him_e2⟩
  have hmc : v₀ ∈ R.cells[Rendition.cellOfEdge hR hem_lt].verts := by
    rw [list_getD_eq_getElem' _ _ him] at hjoins_m
    exact him_eq ▸ (edge_ends_in_cell_eq hR (e1 := ⟨_, hem_lt⟩) (e2 := ⟨_, hem_lt⟩) rfl hjoins_m).1
  intro e he
  rcases List.mem_iff_getElem.mp he with ⟨idx_e, hidx_e, rfl⟩
  have he_lt : P.edges[idx_e]'hidx_e < S.graph.m := (hP.2.2.2.2 ⟨idx_e, hidx_e⟩).1
  have hsame := path_edges_same_side hR hCyl T hΓ arcChoice hP hP_inn him_e2 hidx_e
  exact ⟨he_lt, Relation.EqvGen.trans _ _ _ (hv₀_side _ hmc) hsame⟩

set_option maxHeartbeats 400000 in
/-- Separation of `T_work.centerFlag` and `T_work.outerFlag` by the lifted layer `4 + k` (`k : Fin σ`). -/
private lemma working_ring_separates {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hOrd : R_cyl.IsOrdinary) (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = ((B.toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp ℓ h1 h2))
    {hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hG3 : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hAv3 : Rendition.AvoidsCenter R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    (hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v)
    (h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (D : WallSphereData Z B hdisjZ T (T.fullTrace hR_cyl hGe hAve) (T.fullTrace hR_cyl hGw hAvw))
    (T_work : TracedMap D.S_work D.R_work)
    (k : Fin σ)
    (hGk : Rendition.IsGrounded D.S_work D.R_work (liftCycleWork D (C_comp (4 + k.1) (by wr_omega) (by wr_omega))))
    (hAvk : Rendition.AvoidsCenter D.R_work (liftCycleWork D (C_comp (4 + k.1) (by wr_omega) (by wr_omega)))) :
    T_work.SeparatesCenter (T_work.fullTrace D.hR_work hGk hAvk) := by
  let B_Z := B.toDeleteVerts hdisjZ
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by wr_omega
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
  let Γ_e := T.fullTrace hR_cyl hGe hAve
  let Γ_w := T.fullTrace hR_cyl hGw hAvw
  let C_work : Fin σ → Cycle := fun k' => liftCycleWork D (C_comp (4 + k'.1) (by wr_omega) (by wr_omega))
  have hann_layer := fun {ℓ} (h1 : 3 ≤ ℓ) (h2 : ℓ ≤ σ + 4) =>
    layer_cells_in_annulus hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e h1 h2
  have hann_edges : ∀ {ℓ} (h1 : 3 ≤ ℓ) (h2 : ℓ ≤ σ + 4) (e : Fin B_Z.compassGraph.m),
      e.1 ∈ (C_comp ℓ (by wr_omega) (by wr_omega)).edges →
      let i := Rendition.cellOfEdge hR_cyl e.2
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧
      T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i) := by
    intro ℓ h1 h2 e he
    have hC := (hC_spec ℓ (by wr_omega) (by wr_omega)).2.1
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, hjeq⟩
    obtain ⟨helt, hjoins⟩ := hC.2.2.2.2.2 ⟨j, hj⟩
    have hj_v : j < (C_comp ℓ (by wr_omega) (by wr_omega)).verts.length := hC.2.1.symm ▸ hj
    rw [list_getD_eq_getElem' _ _ hj_v] at hjoins
    have hmem_c : (C_comp ℓ (by wr_omega) (by wr_omega)).verts[j]'hj_v ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts :=
      (edge_ends_in_cell_eq hR_cyl (e1 := ⟨_, helt⟩) (e2 := e) (by simpa using hjeq) hjoins).1
    exact (hann_layer h1 h2 _ (List.getElem_mem hj_v)).2.2 _ hmem_c
  have hlift_spec : ∀ {ℓ} (h1 : 3 ≤ ℓ) (h2 : ℓ ≤ σ + 4),
      (∀ v ∈ (C_comp ℓ (by wr_omega) (by wr_omega)).verts, v ∈ D.vs_work) ∧
      (liftCycleWork D (C_comp ℓ (by wr_omega) (by wr_omega))).IsCycleIn D.S_work.graph ∧
      Rendition.IsGrounded D.S_work D.R_work (liftCycleWork D (C_comp ℓ (by wr_omega) (by wr_omega))) ∧
      Rendition.AvoidsCenter D.R_work (liftCycleWork D (C_comp ℓ (by wr_omega) (by wr_omega))) :=
    fun h1 h2 => liftCycleWork_spec hR_cyl D (hC_spec _ (by wr_omega) (by wr_omega)).2.2 (hann_edges h1 h2)
  have hrel_inj : ∀ {u v}, u ∈ D.vs_work → v ∈ D.vs_work → D.vs_work.idxOf u = D.vs_work.idxOf v → u = v := by
    intro u v hu hv heq
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)]; congr 1
  have hG_work : ∀ k' : Fin σ, Rendition.IsGrounded D.S_work D.R_work (C_work k') :=
    fun k' => (hlift_spec (by wr_omega : 3 ≤ 4 + k'.1) (by wr_omega : 4 + k'.1 ≤ σ + 4)).2.2.1
  have hAv_work : ∀ k' : Fin σ, Rendition.AvoidsCenter D.R_work (C_work k') :=
    fun k' => (hlift_spec (by wr_omega : 3 ≤ 4 + k'.1) (by wr_omega : 4 + k'.1 ≤ σ + 4)).2.2.2
  obtain ⟨⟨P_e_w, hPe_in, hPe_ne, hPe_f, hPe_l, hPe_av0, hPe_disj⟩,
          ⟨P_w_w, hPw_in, hPw_ne, hPw_f, hPw_l, hPw_av0, hPw_disj⟩⟩ :=
    build_boundary_connectors hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec hlab_3 h3_in_e D
  have hz_e_ex : ∃ z : Fin T_work.map.F, T_work.map.SameFace z T_work.centerFlag ∧ T_work.map.lab z = some P_e_w.last := by
    have happ := T_work.center_appears D.hCyl_work.1
    rcases happ with ⟨f0, hsf, idx, _, _, hstep⟩
    have hpm : P_e_w.last ∈ (D.R_work.cells[D.R_work.center]'D.hCyl_work.1).ports := by
      have hce : D.R_work.cells[D.R_work.center]'D.hCyl_work.1 = D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1) := by
        congr 1; exact D.hcenter_zero
      exact hce.symm ▸ hPe_l
    rcases List.mem_iff_getElem.mp hpm with ⟨m, hm, hm_eq⟩
    exact ⟨T_work.map.faceStep^[idx ⟨m, hm⟩] f0,
      (T_work.map.sameFace_faceStep_iterate _ _).symm.trans hsf.symm, hm_eq ▸ hstep ⟨m, hm⟩⟩
  obtain ⟨z_e, hze_sf, hze_lab⟩ := hz_e_ex
  have hz_w_ex : ∃ z : Fin T_work.map.F, T_work.map.SameFace z T_work.outerFlag ∧ T_work.map.lab z = some P_w_w.last := by
    rcases T_work.outer_appears with ⟨f0, hsf, idx, _, _, hstep⟩
    rcases List.mem_iff_getElem.mp hPw_l with ⟨m, hm, hm_eq⟩
    exact ⟨T_work.map.faceStep^[idx ⟨m, hm⟩] f0,
      (T_work.map.sameFace_faceStep_iterate _ _).symm.trans hsf.symm, hm_eq ▸ hstep ⟨m, hm⟩⟩
  obtain ⟨z_w, hzw_sf, hzw_lab⟩ := hz_w_ex
  obtain ⟨Sh⟩ := Rendition.ordinaryAnnulusShadow D.hR_work D.hCyl_work D.hcenter_zero T_work
  have hC3_lift := hlift_spec (by wr_omega : 3 ≤ 3) (by wr_omega : 3 ≤ σ + 4)
  have hC4_lift := hlift_spec (by wr_omega : 3 ≤ σ + 4) (by wr_omega : σ + 4 ≤ σ + 4)
  let C3_w := liftCycleWork D (C_comp 3 (by wr_omega) (by wr_omega))
  let C4_w := liftCycleWork D (C_comp (σ + 4) (by wr_omega) (by wr_omega))
  let ℓ := 4 + k.1
  wr_set Ck := C_comp ℓ (by wr_omega) (by wr_omega)
  wr_set Ck_w := C_work k
  wr_set Γ_k := T_work.fullTrace D.hR_work (hG_work k) (hAv_work k)
  intro hsame_co
  -- Lift `Ck_w` into the ordinary shadow `Sh` where `Sh.T_ann.fullTrace` equals `Γ_k`!
  obtain ⟨hGk_ann, hAvk_ann, hΓ_ann_eq⟩ := Sh.hfullTrace_eq Ck_w (hG_work k) (hAv_work k)
  wr_set Ck_ann : Cycle :=
    { verts := Ck_w.verts
      edges := Ck_w.edges.map fun e => if he : e < D.S_work.graph.m then Sh.edgeLift ⟨e, he⟩ else 0 }
  wr_set Γ_ann := Sh.T_ann.fullTrace Sh.hR_ann hGk_ann hAvk_ann
  have hsame_ann : Sh.T_ann.map.toMap.SameFaceSide Γ_ann Sh.T_ann.centerFlag Sh.T_ann.outerFlag :=
    nodeMap_sameFaceSide_cast Sh.hTmap Sh.hTcenter Sh.hTouter hΓ_ann_eq hsame_co
  have hze_ann : ∃ z : Fin Sh.T_ann.map.F, Sh.T_ann.map.SameFace z Sh.T_ann.centerFlag ∧
      Sh.T_ann.map.lab z = some P_e_w.last :=
    nodeMap_sameFace_lab_cast Sh.hTmap Sh.hTcenter ⟨z_e, hze_sf, hze_lab⟩
  have hzw_ann : ∃ z : Fin Sh.T_ann.map.F, Sh.T_ann.map.SameFace z Sh.T_ann.outerFlag ∧
      Sh.T_ann.map.lab z = some P_w_w.last :=
    nodeMap_sameFace_lab_cast Sh.hTmap Sh.hTouter ⟨z_w, hzw_sf, hzw_lab⟩
  obtain ⟨zeA, hzeA_sf, hzeA_lab⟩ := hze_ann
  obtain ⟨zwA, hzwA_sf, hzwA_lab⟩ := hzw_ann
  -- Every vertex of `Ck` (`R_cyl` node) maps to an `Sh.R_ann.map` node (`Ck_ann` track node)!
  have hCk_verts_len : Ck_ann.verts.length = Ck.verts.length := List.length_map _
  have hCk_verts_get : ∀ i (hi : i < Ck.verts.length),
      Ck_ann.verts[i]'(hCk_verts_len.symm ▸ hi) = D.vs_work.idxOf (Ck.verts[i]'hi) :=
    fun i hi => by
      dsimp only [Ck_ann, Ck_w, C_work, liftCycleWork]
      exact List.getElem_map _
  have hnode_transfer : ∀ i (hi : i < Ck.verts.length), R_cyl.map.IsNode (Ck.verts[i]'hi) →
      Ck_ann.verts[i]'(hCk_verts_len.symm ▸ hi) ∈ Sh.T_ann.trackNodes Γ_ann := by
    intro i hi hnd
    have hCk_c := (hC_spec ℓ (by wr_omega) (by wr_omega)).2.1
    have hi_e : i < Ck.edges.length := hCk_c.2.1 ▸ hi
    obtain ⟨helt, hjoins⟩ := hCk_c.2.2.2.2.2 ⟨i, hi_e⟩
    have hev := hR_cyl.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR_cyl helt)
    rw [list_getD_eq_getElem' _ _ hi] at hjoins
    have hv_cell : Ck.verts[i]'hi ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl helt].verts := by
      rcases hjoins with ⟨g1, _⟩ | ⟨_, g2⟩
      · rw [← g1]; exact hev.2.1
      · rw [← g2]; exact hev.2.2
    have hann_i := (hann_layer (by wr_omega) (by wr_omega) _ (List.getElem_mem hi)).2.2 _ hv_cell
    have hv_comp : Ck.verts[i]'hi ∈ B_Z.compassVerts := by
      have hvB : Ck.verts[i]'hi ∈ B_Z.verts := by
        have hmem_l : Ck.verts[i]'hi ∈ (B_Z.layerCycle ℓ).verts := (hC_spec ℓ (by wr_omega) (by wr_omega)).1 ▸ List.getElem_mem hi
        rcases ((B_Z.layerCycle_spec hodd (by wr_omega : 2 * ℓ + 2 < h)).2.1 _).mp hmem_l with
            ⟨u, hu, heq⟩ | ⟨m, hm, hme⟩
        · exact Or.inl ⟨u, elemWallLayerVerts_mem_verts hodd (by wr_omega) hu, heq⟩
        · exact Or.inr ⟨_, elemWallLayerVerts_mem_verts hodd (by wr_omega) (List.getElem_mem hm),
            _, elemWallLayerVerts_mem_verts hodd (by wr_omega) (List.getElem_mem _),
            elemWallLayerVerts_adj hodd (by wr_omega) m hm, hme⟩
      exact B_Z.verts_subset_compassVerts hvB
    have hnd_w : D.R_work.map.IsNode (D.vs_work.idxOf (Ck.verts[i]'hi)) :=
      (D.hannNode_iff _ hv_comp ⟨_, hann_i.1, hann_i.2, hv_cell⟩).2.mpr hnd
    have hnd_ann : Sh.R_ann.map.IsNode (Ck_ann.verts[i]'(hCk_verts_len.symm ▸ hi)) := by
      rw [Sh.hRmap, hCk_verts_get i hi]; exact hnd_w
    have hcn : Ck_ann.verts[i]'(hCk_verts_len.symm ▸ hi) ∈ Rendition.cycleNodes Sh.R_ann Ck_ann :=
      List.mem_filter.mpr ⟨List.getElem_mem _, decide_eq_true hnd_ann⟩
    have hmem_l : some (Ck_ann.verts[i]'(hCk_verts_len.symm ▸ hi)) ∈ Γ_ann.map Sh.T_ann.map.lab := by
      rw [(Sh.T_ann.fullTrace_labs Sh.hR_ann hGk_ann hAvk_ann).1]
      exact List.mem_map.mpr ⟨_, hcn, rfl⟩
    rcases List.mem_map.mp hmem_l with ⟨c, hc, hcl⟩
    exact ⟨c, hc, hcl⟩
  -- Pick 4 alternating attachment points on top row `ℓ`!
  wr_set base := 2 * (σ + 5) + 4
  wr_set c0 := base
  wr_set c1 := base + 10
  wr_set c2 := base + 20
  wr_set c3 := base + 30
  let posOf (j : ℕ) : ℕ := Ck.verts.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) ℓ j))
  have hmem_top : ∀ j, 2 * ℓ + 1 ≤ j → j ≤ 2 * (h - 1 - ℓ) - 1 →
      B_Z.subdiv.vertMap (gridVertex (2 * h) ℓ j) ∈ Ck.verts := fun j hj1 hj2 => by
    rw [(hC_spec ℓ (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega : 2 * ℓ + 2 < h)).2.1]
    exact Or.inl ⟨gridVertex (2 * h) ℓ j,
      List.mem_map.mpr ⟨(ℓ, j), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
  have hpos_mono : ∀ {j₁ j₂}, 2 * ℓ + 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ 2 * (h - 1 - ℓ) - 1 → posOf j₁ < posOf j₂ :=
    fun h1 h12 h2 => by
      dsimp only [posOf]; rw [(hC_spec ℓ (by wr_omega) (by wr_omega)).1]
      exact layerCycle_top_idxOf_mono hodd (by wr_omega) B_Z h1 h12 h2
  wr_set i0 := posOf (c0 + (ℓ - 1) % 2)
  wr_set i1 := posOf (c1 + ℓ % 2)
  wr_set i2 := posOf (c2 + (ℓ - 1) % 2)
  wr_set i3 := posOf (c3 + ℓ % 2)
  have hi3_lt : i3 < Ck.verts.length := List.idxOf_lt_length_iff.mpr (hmem_top _ (by wr_omega) (by wr_omega))
  -- Find a track node in each of the 4 intervals `[base-4..base-1]`, `[base+4..base+7]`, `[base+14..base+17]`, `[base+24..base+27]`.
  have hseg_node : ∀ a, 2 * ℓ + 1 ≤ a → a + 3 ≤ 2 * (h - 1 - ℓ) - 1 →
      ∃ m : ℕ, ∃ hm : m < Ck.verts.length, posOf a ≤ m ∧ m ≤ posOf (a + 3) ∧
        Ck_ann.verts[m]'(hCk_verts_len.symm ▸ hm) ∈ Sh.T_ann.trackNodes Γ_ann := by
    intro a ha1 ha2
    obtain ⟨m, hm, h1, h2, hnd⟩ := top_row_segment_has_node hodd (by wr_omega) (by wr_omega) ha1 ha2 B_Z hR_cyl hOrd
      (hC_spec ℓ (by wr_omega) (by wr_omega)).1 (hC_spec ℓ (by wr_omega) (by wr_omega)).2.1
    exact ⟨m, hm, h1, h2, hnode_transfer m hm hnd⟩
  obtain ⟨m0, hm0, hm0a, hm0b, hm0_tr⟩ := hseg_node (base - 4) (by wr_omega) (by wr_omega)
  obtain ⟨m1, hm1, hm1a, hm1b, hm1_tr⟩ := hseg_node (base + 4) (by wr_omega) (by wr_omega)
  obtain ⟨m2, hm2, hm2a, hm2b, hm2_tr⟩ := hseg_node (base + 14) (by wr_omega) (by wr_omega)
  obtain ⟨m3, hm3, hm3a, hm3b, hm3_tr⟩ := hseg_node (base + 24) (by wr_omega) (by wr_omega)
  -- Maximize the track node `≤ i_t` in each block!
  have hmax_tr : ∀ lo hi : ℕ, hi < Ck.verts.length →
      (∃ m, lo ≤ m ∧ m ≤ hi ∧ ∃ hm : m < Ck.verts.length, Ck_ann.verts[m]'(hCk_verts_len.symm ▸ hm) ∈ Sh.T_ann.trackNodes Γ_ann) →
      ∃ k₀, lo ≤ k₀ ∧ k₀ ≤ hi ∧ ∃ hk0 : k₀ < Ck.verts.length,
        Ck_ann.verts[k₀]'(hCk_verts_len.symm ▸ hk0) ∈ Sh.T_ann.trackNodes Γ_ann ∧
        ∀ m (hm : m < Ck_ann.verts.length), k₀ < m → m ≤ hi → Ck_ann.verts[m]'hm ∉ Sh.T_ann.trackNodes Γ_ann := by
    intro lo hi hhi hex
    let S_f : Finset ℕ := (Finset.Icc lo hi).filter fun m =>
      Ck_ann.verts.getD m 0 ∈ Sh.T_ann.trackNodes Γ_ann
    have hne : S_f.Nonempty := by
      rcases hex with ⟨m, h1, h2, hm, htr⟩
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩⟩
      rw [list_getD_eq_getElem' _ _ (hCk_verts_len.symm ▸ hm)]; exact htr
    let k₀ := S_f.max' hne
    have hk0_mem := Finset.mem_filter.mp (Finset.max'_mem S_f hne)
    have hk0_icc := Finset.mem_Icc.mp hk0_mem.1
    have hk0_lt : k₀ < Ck.verts.length := by wr_omega
    have hk0_tr : Ck_ann.verts[k₀]'(hCk_verts_len.symm ▸ hk0_lt) ∈ Sh.T_ann.trackNodes Γ_ann := by
      have h := hk0_mem.2
      rwa [list_getD_eq_getElem' _ _ (hCk_verts_len.symm ▸ hk0_lt)] at h
    refine ⟨k₀, hk0_icc.1, hk0_icc.2, hk0_lt, hk0_tr, fun m hm hkm hmhi htr => ?_⟩
    have hm_in : m ∈ S_f := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by wr_omega, hmhi⟩, by rwa [list_getD_eq_getElem' _ _ hm]⟩
    have := Finset.le_max' S_f m hm_in; wr_omega
  have hi0_lt1 : posOf (base - 4 + 3) < i0 := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  have hi0_lt2 : i0 < posOf (base + 4) := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  have h4_lt7 : posOf (base + 4) < posOf (base + 4 + 3) := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  have hi1_lt1 : posOf (base + 4 + 3) < i1 := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  have hi1_lt2 : i1 < posOf (base + 14) := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  have h14_lt17 : posOf (base + 14) < posOf (base + 14 + 3) := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  have hi2_lt1 : posOf (base + 14 + 3) < i2 := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  have hi2_lt2 : i2 < posOf (base + 24) := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  have h24_lt27 : posOf (base + 24) < posOf (base + 24 + 3) := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  have hi3_lt1 : posOf (base + 24 + 3) < i3 := hpos_mono (by wr_omega) (by wr_omega) (by wr_omega)
  obtain ⟨k0, hk0_lo, hk0_hi, hk0_lt, hk0_tr, hk0_max⟩ :=
    hmax_tr (posOf (base - 4)) i0 (by wr_omega) ⟨m0, hm0a, by wr_omega, hm0, hm0_tr⟩
  obtain ⟨k1, hk1_lo, hk1_hi, hk1_lt, hk1_tr, hk1_max⟩ :=
    hmax_tr (posOf (base + 4)) i1 (by wr_omega) ⟨m1, hm1a, by wr_omega, hm1, hm1_tr⟩
  obtain ⟨k2, hk2_lo, hk2_hi, hk2_lt, hk2_tr, hk2_max⟩ :=
    hmax_tr (posOf (base + 14)) i2 (by wr_omega) ⟨m2, hm2a, by wr_omega, hm2, hm2_tr⟩
  obtain ⟨k3, hk3_lo, hk3_hi, hk3_lt, hk3_tr, hk3_max⟩ :=
    hmax_tr (posOf (base + 24)) i3 hi3_lt ⟨m3, hm3a, by wr_omega, hm3, hm3_tr⟩
  obtain ⟨Q_up0, Q_dn0, hQup0_in, hQup0_ne, hQup0_f, hQup0_l, hQup0_mid, hQup0_ann, hQup0_inner_av,
          hQdn0_in, hQdn0_ne, hQdn0_f, hQdn0_l, hQdn0_mid, hQdn0_ann, hQdn0_inner_av, hdisj_inner0⟩ :=
    working_ring_bridges hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec hlab_3 h3_in_e (by wr_omega : 4 ≤ ℓ) (by wr_omega : ℓ ≤ σ + 3)
  obtain ⟨hQup0_vs, hQup_w_in, hQup_w_ne, hQup_w_f, hQup_w_l, hQup_w_av0⟩ :=
    liftPathWork_spec hR_cyl D hQup0_in hQup0_ne hQup0_ann
  obtain ⟨hQdn0_vs, hQdn_w_in, hQdn_w_ne, hQdn_w_f, hQdn_w_l, hQdn_w_av0⟩ :=
    liftPathWork_spec hR_cyl D hQdn0_in hQdn0_ne hQdn0_ann
  obtain ⟨hQup_ann_in, hQup_ann_v, hQup_ann_f, hQup_ann_l, hQup_ann_inn, hQup_ann_ne⟩ :=
    liftPathShadow_spec Sh hQup_w_in hQup_w_av0
  obtain ⟨hQdn_ann_in, hQdn_ann_v, hQdn_ann_f, hQdn_ann_l, hQdn_ann_inn, hQdn_ann_ne⟩ :=
    liftPathShadow_spec Sh hQdn_w_in hQdn_w_av0
  wr_set Q_up_ann := liftPathShadow Sh (liftPathWork D Q_up0)
  wr_set Q_dn_ann := liftPathShadow Sh (liftPathWork D Q_dn0)
  -- Lift `Q_up0.inner` / `Q_dn0.inner` avoidance & disjointness into `Sh.S_ann`!
  have hinner_map : ∀ (P : Path), (liftPathWork D P).inner = P.inner.map D.vs_work.idxOf := fun P => by
    simp [Path.inner, liftPathWork, List.map_dropLast, List.map_tail]
  have hQup_ann_av : ∀ v ∈ Q_up_ann.inner, v ∉ Ck_ann.verts := by
    intro v hv hvC
    rw [hQup_ann_inn, hinner_map] at hv
    rcases List.mem_map.mp hv with ⟨u1, hu1, rfl⟩
    rcases List.mem_map.mp hvC with ⟨u2, hu2, heq⟩
    have hu12 : u1 = u2 := hrel_inj (hQup0_vs u1 (List.mem_of_mem_tail (List.mem_of_mem_dropLast hu1)))
      ((hlift_spec (by wr_omega) (by wr_omega)).1 u2 hu2) heq.symm
    exact hQup0_inner_av u1 hu1 (hu12 ▸ hu2)
  have hQdn_ann_av : ∀ v ∈ Q_dn_ann.inner, v ∉ Ck_ann.verts := by
    intro v hv hvC
    rw [hQdn_ann_inn, hinner_map] at hv
    rcases List.mem_map.mp hv with ⟨u1, hu1, rfl⟩
    rcases List.mem_map.mp hvC with ⟨u2, hu2, heq⟩
    have hu12 : u1 = u2 := hrel_inj (hQdn0_vs u1 (List.mem_of_mem_tail (List.mem_of_mem_dropLast hu1)))
      ((hlift_spec (by wr_omega) (by wr_omega)).1 u2 hu2) heq.symm
    exact hQdn0_inner_av u1 hu1 (hu12 ▸ hu2)
  have hdisj_ann_inn : ∀ v ∈ Q_up_ann.inner, v ∉ Q_dn_ann.inner := by
    intro v hv1 hv2
    rw [hQup_ann_inn, hinner_map] at hv1; rw [hQdn_ann_inn, hinner_map] at hv2
    rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
    rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
    have hu12 : u1 = u2 := hrel_inj (hQup0_vs u1 (List.mem_of_mem_tail (List.mem_of_mem_dropLast hu1)))
      (hQdn0_vs u2 (List.mem_of_mem_tail (List.mem_of_mem_dropLast hu2))) heq.symm
    exact hdisj_inner0 u1 hu1 (hu12 ▸ hu2)
  -- Extend both bridges along `Ck_ann` to track nodes `k0, k2` and `k1, k3`!
  have hQup_f_eq : Q_up_ann.first = Ck_ann.verts[i0]'(by wr_omega) := by
    rw [hQup_ann_f, hQup_w_f, hQup0_f, hCk_verts_get i0 (by wr_omega)]
    congr 1; exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_top _ (by wr_omega) (by wr_omega)))).symm
  have hQup_l_eq : Q_up_ann.last = Ck_ann.verts[i2]'(by wr_omega) := by
    rw [hQup_ann_l, hQup_w_l, hQup0_l, hCk_verts_get i2 (by wr_omega)]
    congr 1; exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_top _ (by wr_omega) (by wr_omega)))).symm
  have hQdn_f_eq : Q_dn_ann.first = Ck_ann.verts[i1]'(by wr_omega) := by
    rw [hQdn_ann_f, hQdn_w_f, hQdn0_f, hCk_verts_get i1 (by wr_omega)]
    congr 1; exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_top _ (by wr_omega) (by wr_omega)))).symm
  have hQdn_l_eq : Q_dn_ann.last = Ck_ann.verts[i3]'(hCk_verts_len.symm ▸ hi3_lt) := by
    rw [hQdn_ann_l, hQdn_w_l, hQdn0_l, hCk_verts_get i3 hi3_lt]
    congr 1; exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_top _ (by wr_omega) (by wr_omega)))).symm
  have htrack_sub_ann := Sh.T_ann.trackNodes_fullTrace_subset Sh.hR_ann hGk_ann hAvk_ann
  obtain ⟨P_up', hPup_in, hPup_ne, hPup_f, hPup_l, hPup_inn_nt, hQup_inn_sub, hPup_mem⟩ :=
    extend_bridge_to_track_nodes Sh.T_ann hGk_ann.1 hk0_hi hk2_hi (by wr_omega) (by wr_omega)
      hk0_max hk2_max htrack_sub_ann hQup_ann_in hQup_f_eq hQup_l_eq (hQup_ann_ne hQup_w_ne) hQup_ann_av
  obtain ⟨P_dn', hPdn_in, hPdn_ne, hPdn_f, hPdn_l, hPdn_inn_nt, hQdn_inn_sub, hPdn_mem⟩ :=
    extend_bridge_to_track_nodes Sh.T_ann hGk_ann.1 hk1_hi hk3_hi (by wr_omega) (hCk_verts_len.symm ▸ hi3_lt)
      hk1_max hk3_max htrack_sub_ann hQdn_ann_in hQdn_f_eq hQdn_l_eq (hQdn_ann_ne hQdn_w_ne) hQdn_ann_av
  -- Put EVERY edge of `P_up'` AND `P_dn'` on the `Sh.T_ann.outerFlag` side!
  let arcChoice : Fin Sh.R_ann.cells.length → Bool := fun _ => false
  have hΓ_ann_cyc := Sh.T_ann.fullTrace_isCycle Sh.hR_ann hGk_ann hAvk_ann
  have hΓ_ann_labs := Sh.T_ann.fullTrace_labs Sh.hR_ann hGk_ann hAvk_ann
  -- Connect `P_up'` internal vertex `idxOf (3, c0 + 1)` to `P_e_w.last` (on `centerFlag` ~ `outerFlag`)!
  have hC3_ann_eq : ∀ v ∈ C3_w.verts, v ∉ Ck_ann.verts := by
    intro v hv3 hvCk
    rcases List.mem_map.mp hv3 with ⟨u1, hu1, rfl⟩
    rcases List.mem_map.mp hvCk with ⟨u2, hu2, heq⟩
    have hu12 : u1 = u2 := hrel_inj (hC3_lift.1 u1 hu1) ((hlift_spec (by wr_omega) (by wr_omega)).1 u2 hu2) heq.symm
    exact Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * 3 + 2 < h) (by wr_omega : 2 * ℓ + 2 < h) (by wr_omega))
      ((hC_spec 3 (by wr_omega) (by wr_omega)).1 ▸ hu1) ((hC_spec ℓ (by wr_omega) (by wr_omega)).1 ▸ (hu12 ▸ hu2))
  have hC4_ann_eq : ∀ v ∈ C4_w.verts, v ∉ Ck_ann.verts := by
    intro v hv4 hvCk
    rcases List.mem_map.mp hv4 with ⟨u1, hu1, rfl⟩
    rcases List.mem_map.mp hvCk with ⟨u2, hu2, heq⟩
    have hu12 : u1 = u2 := hrel_inj (hC4_lift.1 u1 hu1) ((hlift_spec (by wr_omega) (by wr_omega)).1 u2 hu2) heq.symm
    exact Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * (σ + 4) + 2 < h) (by wr_omega : 2 * ℓ + 2 < h) (by wr_omega))
      ((hC_spec (σ + 4) (by wr_omega) (by wr_omega)).1 ▸ hu1) ((hC_spec ℓ (by wr_omega) (by wr_omega)).1 ▸ (hu12 ▸ hu2))
  -- Lift `P_e_w`, `P_w_w`, `C3_w`, `C4_w` into `Sh.S_ann` and prove `ReflTransGen (AdjAvoid Sh.T_ann Γ_ann)`!
  obtain ⟨hPe_ann_in, hPe_ann_v, hPe_ann_f, hPe_ann_l, _, _⟩ := liftPathShadow_spec Sh hPe_in hPe_av0
  obtain ⟨hPw_ann_in, hPw_ann_v, hPw_ann_f, hPw_ann_l, _, _⟩ := liftPathShadow_spec Sh hPw_in hPw_av0
  obtain ⟨hGC3_ann, _, _⟩ := Sh.hfullTrace_eq C3_w hC3_lift.2.2.1 hC3_lift.2.2.2
  obtain ⟨hGC4_ann, _, _⟩ := Sh.hfullTrace_eq C4_w hC4_lift.2.2.1 hC4_lift.2.2.2
  have hmid_up_inn : D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) 3 (c0 + 1))) ∈ P_up'.inner := by
    apply hQup_inn_sub
    rw [hQup_ann_inn, hinner_map]
    refine List.mem_map.mpr ⟨B_Z.subdiv.vertMap (gridVertex (2 * h) 3 (c0 + 1)), ?_, rfl⟩
    rcases List.mem_iff_getElem.mp hQup0_mid with ⟨m, hm, hmeq⟩
    have hm0 : m ≠ 0 := fun h0 => by
      subst h0; rw [path_verts_getElem_zero' hQup0_in.1, hQup0_f] at hmeq
      have := B_Z.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega)))
        _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega))) hmeq
      have := (gridVertex_inj (by wr_omega) (by wr_omega) this).1; wr_omega
    have hml : m ≠ Q_up0.verts.length - 1 := fun hl => by
      have hget : Q_up0.verts[m]'hm = Q_up0.last := by
        rw [← path_verts_getElem_last' hQup0_in.1]; congr 1
      rw [hget, hQup0_l] at hmeq
      have := B_Z.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega)))
        _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega))) hmeq
      have := (gridVertex_inj (by wr_omega) (by wr_omega) this).1; wr_omega
    unfold Path.inner; rw [List.mem_iff_getElem]
    refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail, ← hmeq]; congr 1; wr_omega
  have hmid_dn_inn : D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) (σ + 4) (c1 + (σ + 3) % 2))) ∈ P_dn'.inner := by
    apply hQdn_inn_sub
    rw [hQdn_ann_inn, hinner_map]
    refine List.mem_map.mpr ⟨B_Z.subdiv.vertMap (gridVertex (2 * h) (σ + 4) (c1 + (σ + 3) % 2)), ?_, rfl⟩
    rcases List.mem_iff_getElem.mp hQdn0_mid with ⟨m, hm, hmeq⟩
    have hm0 : m ≠ 0 := fun h0 => by
      subst h0; rw [path_verts_getElem_zero' hQdn0_in.1, hQdn0_f] at hmeq
      have := B_Z.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega)))
        _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega))) hmeq
      have := (gridVertex_inj (by wr_omega) (by wr_omega) this).1; wr_omega
    have hml : m ≠ Q_dn0.verts.length - 1 := fun hl => by
      have hget : Q_dn0.verts[m]'hm = Q_dn0.last := by
        rw [← path_verts_getElem_last' hQdn0_in.1]; congr 1
      rw [hget, hQdn0_l] at hmeq
      have := B_Z.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega)))
        _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega))) hmeq
      have := (gridVertex_inj (by wr_omega) (by wr_omega) this).1; wr_omega
    unfold Path.inner; rw [List.mem_iff_getElem]
    refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail, ← hmeq]; congr 1; wr_omega
  have hPe_ann_nt : ∀ v ∈ (liftPathShadow Sh P_e_w).verts, v ∉ Sh.T_ann.trackNodes Γ_ann := fun v hv htr =>
    hPe_disj k v (hPe_ann_v ▸ hv) (htrack_sub_ann htr)
  have hPw_ann_nt : ∀ v ∈ (liftPathShadow Sh P_w_w).verts, v ∉ Sh.T_ann.trackNodes Γ_ann := fun v hv htr =>
    hPw_disj k v (hPw_ann_v ▸ hv) (htrack_sub_ann htr)
  have hC3_ann_nt : ∀ v ∈ C3_w.verts, v ∉ Sh.T_ann.trackNodes Γ_ann := fun v hv htr =>
    hC3_ann_eq v hv (htrack_sub_ann htr)
  have hC4_ann_nt : ∀ v ∈ C4_w.verts, v ∉ Sh.T_ann.trackNodes Γ_ann := fun v hv htr =>
    hC4_ann_eq v hv (htrack_sub_ann htr)
  have hreach_up : Relation.ReflTransGen (AdjAvoid Sh.T_ann Γ_ann) P_e_w.last
      (D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) 3 (c0 + 1)))) := by
    have h1 : Relation.ReflTransGen (AdjAvoid Sh.T_ann Γ_ann) (liftPathShadow Sh P_e_w).last (liftPathShadow Sh P_e_w).first := by
      rw [← path_verts_getElem_last' hPe_ann_in.1, ← path_verts_getElem_zero' hPe_ann_in.1]
      exact adjAvoid_of_path Sh.T_ann hPe_ann_in hPe_ann_nt _ _
    have h2 : Relation.ReflTransGen (AdjAvoid Sh.T_ann Γ_ann)
        (D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) 3 (2 * (σ + 5) + 4))))
        (D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) 3 (c0 + 1)))) :=
      adjAvoid_of_cycle Sh.T_ann hGC3_ann.1 hC3_ann_nt
        (List.mem_map.mpr ⟨_, by
          rw [(hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
          exact Or.inl ⟨gridVertex (2 * h) 3 (2 * (σ + 5) + 4),
            List.mem_map.mpr ⟨(3, 2 * (σ + 5) + 4), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩, rfl⟩)
        (List.mem_map.mpr ⟨_, by
          rw [(hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
          exact Or.inl ⟨gridVertex (2 * h) 3 (c0 + 1),
            List.mem_map.mpr ⟨(3, c0 + 1), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩, rfl⟩)
    rw [hPe_ann_l, hPe_ann_f, hPe_f] at h1
    exact h1.trans h2
  have hreach_dn : Relation.ReflTransGen (AdjAvoid Sh.T_ann Γ_ann) P_w_w.last
      (D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) (σ + 4) (c1 + (σ + 3) % 2)))) := by
    have h1 : Relation.ReflTransGen (AdjAvoid Sh.T_ann Γ_ann) (liftPathShadow Sh P_w_w).last (liftPathShadow Sh P_w_w).first := by
      rw [← path_verts_getElem_last' hPw_ann_in.1, ← path_verts_getElem_zero' hPw_ann_in.1]
      exact adjAvoid_of_path Sh.T_ann hPw_ann_in hPw_ann_nt _ _
    have h2 : Relation.ReflTransGen (AdjAvoid Sh.T_ann Γ_ann)
        (D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) (σ + 4) (2 * (σ + 5) + 4 + (σ + 4) % 2))))
        (D.vs_work.idxOf (B_Z.subdiv.vertMap (gridVertex (2 * h) (σ + 4) (c1 + (σ + 3) % 2)))) :=
      adjAvoid_of_cycle Sh.T_ann hGC4_ann.1 hC4_ann_nt
        (List.mem_map.mpr ⟨_, by
          rw [(hC_spec (σ + 4) (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
          exact Or.inl ⟨gridVertex (2 * h) (σ + 4) (2 * (σ + 5) + 4 + (σ + 4) % 2),
            List.mem_map.mpr ⟨(σ + 4, 2 * (σ + 5) + 4 + (σ + 4) % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩, rfl⟩)
        (List.mem_map.mpr ⟨_, by
          rw [(hC_spec (σ + 4) (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
          exact Or.inl ⟨gridVertex (2 * h) (σ + 4) (c1 + (σ + 3) % 2),
            List.mem_map.mpr ⟨(σ + 4, c1 + (σ + 3) % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩, rfl⟩)
    rw [hPw_ann_l, hPw_ann_f, hPw_f] at h1
    exact h1.trans h2
  -- Use `reach_avoids_track_on_side` + `path_edges_on_side_of_inner` to put BOTH `P_up'` and `P_dn'` on `Sh.T_ann.outerFlag`!
  have hPup_side : ∀ e ∈ P_up'.edges, ∃ he : e < Sh.S_ann.graph.m,
      Sh.T_ann.map.toMap.SameFaceSide Γ_ann Sh.T_ann.outerFlag
        (Sh.T_ann.shrunkFace arcChoice (Rendition.cellOfEdge Sh.hR_ann he)) := by
    have hres := reach_avoids_track_on_side Sh.hR_ann Sh.hCyl_ann Sh.T_ann hΓ_ann_cyc arcChoice
      (hPe_ann_nt _ (hPe_ann_v.symm ▸ (by rw [← path_verts_getElem_last' hPe_in.1]; exact List.getElem_mem _)))
      hzeA_lab
      (Relation.EqvGen.trans _ _ _ hsame_ann.symm ((Map.sameFace_iff_eqvGen.mp hzeA_sf.symm).mono fun _ _ h => Or.inl h))
      hreach_up
    exact path_edges_on_side_of_inner Sh.hR_ann Sh.hCyl_ann Sh.T_ann hΓ_ann_cyc arcChoice
      hPup_in hPup_inn_nt hmid_up_inn hres.2.2
  have hPdn_side : ∀ e ∈ P_dn'.edges, ∃ he : e < Sh.S_ann.graph.m,
      Sh.T_ann.map.toMap.SameFaceSide Γ_ann Sh.T_ann.outerFlag
        (Sh.T_ann.shrunkFace arcChoice (Rendition.cellOfEdge Sh.hR_ann he)) := by
    have hres := reach_avoids_track_on_side Sh.hR_ann Sh.hCyl_ann Sh.T_ann hΓ_ann_cyc arcChoice
      (hPw_ann_nt _ (hPw_ann_v.symm ▸ (by rw [← path_verts_getElem_last' hPw_in.1]; exact List.getElem_mem _)))
      hzwA_lab
      ((Map.sameFace_iff_eqvGen.mp hzwA_sf.symm).mono fun _ _ h => Or.inl h)
      hreach_dn
    exact path_edges_on_side_of_inner Sh.hR_ann Sh.hCyl_ann Sh.T_ann hΓ_ann_cyc arcChoice
      hPdn_in hPdn_inn_nt hmid_dn_inn hres.2.2
  -- Apply `Sh.T_ann.no_alternating_side_paths`!
  have hΓ_lab_ex : ∀ c ∈ Γ_ann, ∃ v, Sh.T_ann.map.lab c = some v := fun c hc => by
    have hm : Sh.T_ann.map.lab c ∈ (Rendition.cycleNodes Sh.R_ann Ck_ann).map some :=
      hΓ_ann_labs.1 ▸ List.mem_map.mpr ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hm with ⟨v, _, hv⟩; exact ⟨v, hv.symm⟩
  have hcn_sub := Rendition.cycleNodes_sublist_verts Sh.R_ann Ck_ann
  have hcn_len : (Rendition.cycleNodes Sh.R_ann Ck_ann).length = Γ_ann.length :=
    (Sh.T_ann.fullTrace_length Sh.hR_ann hGk_ann hAvk_ann).symm
  have hΓ_track : ∀ v, v ∈ Sh.T_ann.trackNodes Γ_ann ↔ v ∈ Rendition.cycleNodes Sh.R_ann Ck_ann := fun v => by
    constructor
    · rintro ⟨c, hc, hlab⟩
      have hm : some v ∈ (Rendition.cycleNodes Sh.R_ann Ck_ann).map some :=
        hΓ_ann_labs.1 ▸ List.mem_map.mpr ⟨c, hc, hlab⟩
      rcases List.mem_map.mp hm with ⟨w, hw, heq⟩; cases heq; exact hw
    · intro hv
      have hm : some v ∈ Γ_ann.map Sh.T_ann.map.lab := hΓ_ann_labs.1.symm ▸ List.mem_map.mpr ⟨v, hv, rfl⟩
      rcases List.mem_map.mp hm with ⟨c, hc, hlab⟩; exact ⟨c, hc, hlab⟩
  have hidx_Γ : ∀ (m : ℕ) (hm : m < Ck_ann.verts.length) (htr : Ck_ann.verts[m]'hm ∈ Sh.T_ann.trackNodes Γ_ann),
      let idx := (Rendition.cycleNodes Sh.R_ann Ck_ann).idxOf (Ck_ann.verts[m]'hm)
      ∃ hlt : idx < Γ_ann.length, Sh.T_ann.map.lab (Γ_ann[idx]'hlt) = some (Ck_ann.verts[m]'hm) := by
    intro m hm htr
    have hmem : Ck_ann.verts[m]'hm ∈ Rendition.cycleNodes Sh.R_ann Ck_ann := (hΓ_track _).mp htr
    have hlt' := List.idxOf_lt_length_iff.mpr hmem
    refine ⟨hcn_len ▸ hlt', ?_⟩
    have hget := congrArg (fun l => l[(Rendition.cycleNodes Sh.R_ann Ck_ann).idxOf (Ck_ann.verts[m]'hm)]?) hΓ_ann_labs.1
    rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hcn_len ▸ hlt'),
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt')] at hget
    simp only [List.getElem_map, Option.some.injEq] at hget
    rw [hget, List.getElem_idxOf hlt']
  obtain ⟨hidx0, hl0⟩ := hidx_Γ k0 (hCk_verts_len.symm ▸ hk0_lt) hk0_tr
  obtain ⟨hidx1, hl1⟩ := hidx_Γ k1 (hCk_verts_len.symm ▸ hk1_lt) hk1_tr
  obtain ⟨hidx2, hl2⟩ := hidx_Γ k2 (hCk_verts_len.symm ▸ hk2_lt) hk2_tr
  obtain ⟨hidx3, hl3⟩ := hidx_Γ k3 (hCk_verts_len.symm ▸ hk3_lt) hk3_tr
  have hidx_mono : ∀ {a b : ℕ} (ha : a < Ck_ann.verts.length) (hb : b < Ck_ann.verts.length),
      Ck_ann.verts[a]'ha ∈ Sh.T_ann.trackNodes Γ_ann → Ck_ann.verts[b]'hb ∈ Sh.T_ann.trackNodes Γ_ann → a < b →
      (Rendition.cycleNodes Sh.R_ann Ck_ann).idxOf (Ck_ann.verts[a]'ha) <
      (Rendition.cycleNodes Sh.R_ann Ck_ann).idxOf (Ck_ann.verts[b]'hb) := fun {a b} ha hb hta htb hab =>
    idxOf_sublist_mono hcn_sub hGk_ann.1.2.2.1 ((hΓ_track _).mp hta) ((hΓ_track _).mp htb)
      (by rw [List.Nodup.idxOf_getElem hGk_ann.1.2.2.1 a ha, List.Nodup.idxOf_getElem hGk_ann.1.2.2.1 b hb]; exact hab)
  have hdisj_up_dn : ∀ v ∈ P_up'.verts, v ∉ P_dn'.verts := by
    intro v hv1 hv2
    rcases hPup_mem v hv1 with ⟨m1, hm1a, hm1b, hm1lt, rfl⟩ | hv_up | ⟨m1, hm1a, hm1b, hm1lt, rfl⟩ <;>
    rcases hPdn_mem _ hv2 with ⟨m2, hm2a, hm2b, hm2lt, heq⟩ | hv_dn | ⟨m2, hm2a, hm2b, hm2lt, heq⟩
    · have := (List.Nodup.getElem_inj_iff hGk_ann.1.2.2.1).mp heq; wr_omega
    · exact hQdn_ann_av _ hv_dn (List.getElem_mem hm1lt)
    · have := (List.Nodup.getElem_inj_iff hGk_ann.1.2.2.1).mp heq; wr_omega
    · exact hQup_ann_av _ hv_up (heq ▸ List.getElem_mem hm2lt)
    · exact hdisj_ann_inn v hv_up hv_dn
    · exact hQup_ann_av _ hv_up (heq ▸ List.getElem_mem hm2lt)
    · have := (List.Nodup.getElem_inj_iff hGk_ann.1.2.2.1).mp heq; wr_omega
    · exact hQdn_ann_av _ hv_dn (List.getElem_mem hm1lt)
    · have := (List.Nodup.getElem_inj_iff hGk_ann.1.2.2.1).mp heq; wr_omega
  exact Sh.T_ann.no_alternating_side_paths Sh.hR_ann Sh.hCyl_ann Sh.hOrd_ann hΓ_ann_cyc hΓ_lab_ex
    Sh.T_ann.outerFlag arcChoice
    (hidx_mono (hCk_verts_len.symm ▸ hk0_lt) (hCk_verts_len.symm ▸ hk1_lt) hk0_tr hk1_tr (by wr_omega))
    (hidx_mono (hCk_verts_len.symm ▸ hk1_lt) (hCk_verts_len.symm ▸ hk2_lt) hk1_tr hk2_tr (by wr_omega))
    (hidx_mono (hCk_verts_len.symm ▸ hk2_lt) (hCk_verts_len.symm ▸ hk3_lt) hk2_tr hk3_tr (by wr_omega)) hidx3
    hl0 hl1 hl2 hl3
    hPup_in hPdn_in hdisj_up_dn hPup_f hPup_l hPdn_f hPdn_l hPup_side hPdn_side

/-- Build and verify the working nest `C_work : Fin σ → Cycle` (`C_work k` = lifted layer `4 + k`)
inside `(D.S_work, D.R_work, T_work)`. -/
public lemma build_working_nest {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hOrd : R_cyl.IsOrdinary) (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = ((B.toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp ℓ h1 h2))
    {hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hG3 : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hAv3 : Rendition.AvoidsCenter R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    (hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v)
    (h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (D : WallSphereData Z B hdisjZ T (T.fullTrace hR_cyl hGe hAve) (T.fullTrace hR_cyl hGw hAvw))
    (T_work : TracedMap D.S_work D.R_work) :
    T_work.IsNest D.hR_work (fun k : Fin σ => liftCycleWork D (C_comp (4 + k.1) (by wr_omega) (by wr_omega))) := by
  let B_Z := B.toDeleteVerts hdisjZ
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by wr_omega
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
  let Γ_e := T.fullTrace hR_cyl hGe hAve
  let Γ_w := T.fullTrace hR_cyl hGw hAvw
  let C_work : Fin σ → Cycle := fun k => liftCycleWork D (C_comp (4 + k.1) (by wr_omega) (by wr_omega))
  have hann_layer := fun {ℓ} (h1 : 3 ≤ ℓ) (h2 : ℓ ≤ σ + 4) =>
    layer_cells_in_annulus hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e h1 h2
  have hann_edges : ∀ {ℓ} (h1 : 3 ≤ ℓ) (h2 : ℓ ≤ σ + 4) (e : Fin B_Z.compassGraph.m),
      e.1 ∈ (C_comp ℓ (by wr_omega) (by wr_omega)).edges →
      let i := Rendition.cellOfEdge hR_cyl e.2
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧
      T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i) := by
    intro ℓ h1 h2 e he
    have hC := (hC_spec ℓ (by wr_omega) (by wr_omega)).2.1
    rcases List.mem_iff_getElem.mp he with ⟨k, hk, hkeq⟩
    obtain ⟨helt, hjoins⟩ := hC.2.2.2.2.2 ⟨k, hk⟩
    have hk_v : k < (C_comp ℓ (by wr_omega) (by wr_omega)).verts.length := hC.2.1.symm ▸ hk
    rw [list_getD_eq_getElem' _ _ hk_v] at hjoins
    have hmem_c : (C_comp ℓ (by wr_omega) (by wr_omega)).verts[k]'hk_v ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts :=
      (edge_ends_in_cell_eq hR_cyl (e1 := ⟨_, helt⟩) (e2 := e) (by simpa using hkeq) hjoins).1
    exact (hann_layer h1 h2 _ (List.getElem_mem hk_v)).2.2 _ hmem_c
  have hlift_spec : ∀ {ℓ} (h1 : 3 ≤ ℓ) (h2 : ℓ ≤ σ + 4),
      (∀ v ∈ (C_comp ℓ (by wr_omega) (by wr_omega)).verts, v ∈ D.vs_work) ∧
      (liftCycleWork D (C_comp ℓ (by wr_omega) (by wr_omega))).IsCycleIn D.S_work.graph ∧
      Rendition.IsGrounded D.S_work D.R_work (liftCycleWork D (C_comp ℓ (by wr_omega) (by wr_omega))) ∧
      Rendition.AvoidsCenter D.R_work (liftCycleWork D (C_comp ℓ (by wr_omega) (by wr_omega))) :=
    fun h1 h2 => liftCycleWork_spec hR_cyl D (hC_spec _ (by wr_omega) (by wr_omega)).2.2 (hann_edges h1 h2)
  have hrel_inj : ∀ {u v}, u ∈ D.vs_work → v ∈ D.vs_work → D.vs_work.idxOf u = D.vs_work.idxOf v → u = v := by
    intro u v hu hv heq
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)]; congr 1
  have hG_work : ∀ k : Fin σ, Rendition.IsGrounded D.S_work D.R_work (C_work k) :=
    fun k => (hlift_spec (by wr_omega : 3 ≤ 4 + k.1) (by wr_omega : 4 + k.1 ≤ σ + 4)).2.2.1
  have hAv_work : ∀ k : Fin σ, Rendition.AvoidsCenter D.R_work (C_work k) :=
    fun k => (hlift_spec (by wr_omega : 3 ≤ 4 + k.1) (by wr_omega : 4 + k.1 ≤ σ + 4)).2.2.2
  have hDisj_work : ∀ i j : Fin σ, i ≠ j → Disjoint {v | v ∈ (C_work i).verts} {v | v ∈ (C_work j).verts} := by
    intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    rcases List.mem_map.mp hvi with ⟨u1, hu1, rfl⟩
    rcases List.mem_map.mp hvj with ⟨u2, hu2, heq⟩
    have hu12 : u1 = u2 := hrel_inj ((hlift_spec (by wr_omega) (by wr_omega)).1 u1 hu1)
      ((hlift_spec (by wr_omega) (by wr_omega)).1 u2 hu2) heq.symm
    rw [← hu12] at hu2
    exact Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * (4 + i.1) + 2 < h)
      (by wr_omega : 2 * (4 + j.1) + 2 < h) (fun h => hij (Fin.ext (by wr_omega))))
      ((hC_spec (4 + i.1) (by wr_omega) (by wr_omega)).1 ▸ hu1)
      ((hC_spec (4 + j.1) (by wr_omega) (by wr_omega)).1 ▸ hu2)
  -- Build boundary connectors `P_e_w` (row 3 -> center terminal) and `P_w_w` (row `σ + 4` -> outer
  -- society vertex).
  obtain ⟨⟨P_e_w, hPe_in, hPe_ne, hPe_f, hPe_l, hPe_av0, hPe_disj⟩,
          ⟨P_w_w, hPw_in, hPw_ne, hPw_f, hPw_l, hPw_av0, hPw_disj⟩⟩ :=
    build_boundary_connectors hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec hlab_3 h3_in_e D
  -- Flags on `T_work.centerFlag` and `T_work.outerFlag` for `P_e_w.last` and `P_w_w.last`.
  have hz_e_ex : ∃ z : Fin T_work.map.F, T_work.map.SameFace z T_work.centerFlag ∧ T_work.map.lab z = some P_e_w.last := by
    have happ := T_work.center_appears D.hCyl_work.1
    rcases happ with ⟨f0, hsf, idx, _, _, hstep⟩
    have hpm : P_e_w.last ∈ (D.R_work.cells[D.R_work.center]'D.hCyl_work.1).ports := by
      have hce : D.R_work.cells[D.R_work.center]'D.hCyl_work.1 = D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1) := by
        congr 1; exact D.hcenter_zero
      exact hce.symm ▸ hPe_l
    rcases List.mem_iff_getElem.mp hpm with ⟨m, hm, hm_eq⟩
    exact ⟨T_work.map.faceStep^[idx ⟨m, hm⟩] f0,
      (T_work.map.sameFace_faceStep_iterate _ _).symm.trans hsf.symm, hm_eq ▸ hstep ⟨m, hm⟩⟩
  obtain ⟨z_e, hze_sf, hze_lab⟩ := hz_e_ex
  have hz_w_ex : ∃ z : Fin T_work.map.F, T_work.map.SameFace z T_work.outerFlag ∧ T_work.map.lab z = some P_w_w.last := by
    rcases T_work.outer_appears with ⟨f0, hsf, idx, _, _, hstep⟩
    rcases List.mem_iff_getElem.mp hPw_l with ⟨m, hm, hm_eq⟩
    exact ⟨T_work.map.faceStep^[idx ⟨m, hm⟩] f0,
      (T_work.map.sameFace_faceStep_iterate _ _).symm.trans hsf.symm, hm_eq ▸ hstep ⟨m, hm⟩⟩
  obtain ⟨z_w, hzw_sf, hzw_lab⟩ := hz_w_ex
  -- Ordinary annulus shadow `(Sh.S_ann, Sh.R_ann, Sh.T_ann)` for `no_alternating_side_paths`!
  obtain ⟨Sh⟩ := Rendition.ordinaryAnnulusShadow D.hR_work D.hCyl_work D.hcenter_zero T_work
  -- Lift `C_comp 3` and `C_comp (σ + 4)` into `D.S_work`!
  have hC3_lift := hlift_spec (by wr_omega : 3 ≤ 3) (by wr_omega : 3 ≤ σ + 4)
  have hC4_lift := hlift_spec (by wr_omega : 3 ≤ σ + 4) (by wr_omega : σ + 4 ≤ σ + 4)
  wr_set C3_w := liftCycleWork D (C_comp 3 (by wr_omega) (by wr_omega))
  wr_set C4_w := liftCycleWork D (C_comp (σ + 4) (by wr_omega) (by wr_omega))
  -- Separation proof for each `k : Fin σ`:
  have hSep_work : ∀ k : Fin σ, T_work.SeparatesCenter (T_work.fullTrace D.hR_work (hG_work k) (hAv_work k)) :=
    fun k => working_ring_separates hσ B hdisjZ hR_cyl hOrd hCyl T C_comp hC_spec hlab_3 h3_in_e D T_work k (hG_work k) (hAv_work k)
  -- Nesting: for `i < j : Fin σ`, `C_work i` (layer `4 + i`) is connected to `P_e_w.last` (on `T_work.centerFlag`)
  -- via `zigDown` from row `3` to `4 + i` + `C_3` + `P_e_w`, all avoiding `C_work j` (layer `4 + j`)!
  have hNest_work : ∀ i j : Fin σ, i < j →
      ∀ c ∈ T_work.fullTrace D.hR_work (hG_work i) (hAv_work i),
        T_work.onDiskSide (T_work.fullTrace D.hR_work (hG_work j) (hAv_work j)) c := by
    intro i j hij c hc
    wr_set Γ_i := T_work.fullTrace D.hR_work (hG_work i) (hAv_work i)
    wr_set Γ_j := T_work.fullTrace D.hR_work (hG_work j) (hAv_work j)
    have hΓj_cyc := T_work.fullTrace_isCycle D.hR_work (hG_work j) (hAv_work j)
    have hmem_c : T_work.map.lab c ∈ (Rendition.cycleNodes D.R_work (C_work i)).map some :=
      (T_work.fullTrace_labs D.hR_work (hG_work i) (hAv_work i)).1 ▸ List.mem_map.mpr ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hmem_c with ⟨v, hv_cn, hv_lab⟩
    have hv_Ci : v ∈ (C_work i).verts := (Rendition.cycleNodes_sublist_verts D.R_work _).subset hv_cn
    wr_set cZ : ℕ := 2 * (σ + 5) + 4
    have hzdS := zigDown_spec cZ 3 (4 + i.1 - 3) (by wr_omega) (by wr_omega)
    have hzd_valid : ∀ p ∈ zigDown cZ 3 (4 + i.1 - 3), p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
      intro p hp; have hm := hzdS.2.2.2.2.1 p hp
      exact ⟨by wr_omega, by wr_omega, hnc_int p.1 p.2 (by wr_omega) (by wr_omega) (by wr_omega)⟩
    obtain ⟨Pz0, _, hPz0_in, hPz0_f, hPz0_l, hPz0_v⟩ :=
      lift_coords_to_compass hh2 B_Z (zigDown cZ 3 (4 + i.1 - 3))
        (3, cZ + 3 % 2) (4 + i.1, cZ + (4 + i.1 - 1) % 2)
        hzdS.1 hzdS.2.1 (by simpa [show 3 + (4 + i.1 - 3) = 4 + i.1 by wr_omega] using hzdS.2.2.1)
        hzdS.2.2.2.1 hzd_valid hzdS.2.2.2.2.2
    have hPz0_miss : ∀ ℓ₀ (hℓ₀ : 2 * ℓ₀ + 2 < h), (ℓ₀ = 2 ∨ ℓ₀ = 4 + j.1 ∨ ℓ₀ = σ + 5) →
        ∀ x ∈ Pz0.verts, x ∉ (B_Z.layerCycle ℓ₀).verts := by
      intro ℓ₀ hℓ₀ hcase x hx hxL
      have hnot : ∀ p ∈ zigDown cZ 3 (4 + i.1 - 3), p ∉ elemWallLayerCoords h ℓ₀ := by
        intro p hp; have hm := hzdS.2.2.2.2.1 p hp
        have hij' : i.1 < j.1 := hij
        rcases hcase with rfl | rfl | rfl
        · exact not_mem_elemWallLayerCoords_of_strip hℓ₀ (Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩))
        · exact not_mem_elemWallLayerCoords_of_strip hℓ₀ (Or.inl (by wr_omega))
        · exact not_mem_elemWallLayerCoords_of_strip hℓ₀ (Or.inl (by wr_omega))
      rcases lifted_path_inter_layerCycle hodd hℓ₀ B_Z _ hzd_valid hzdS.2.2.2.2.2 hPz0_v hx hxL with
          ⟨p, hp, hpL, _⟩ | ⟨m, hm, hp1, _⟩
      · exact hnot p hp hpL
      · exact hnot _ (List.getElem_mem (show m < (zigDown cZ 3 (4 + i.1 - 3)).length by wr_omega)) hp1
    have hPz0_ne : Pz0.edges ≠ [] := by
      intro h0
      have h1 : Pz0.verts.length = 1 := by have := hPz0_in.2.2.1; rw [h0] at this; simp at this; wr_omega
      have heq : Pz0.first = Pz0.last := by
        rw [← path_verts_getElem_zero' hPz0_in.1, ← path_verts_getElem_last' hPz0_in.1]; congr 1; wr_omega
      rw [hPz0_f, hPz0_l] at heq
      have := B_Z.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega)))
        _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc_int _ _ (by wr_omega) (by wr_omega) (by wr_omega))) heq
      have := (gridVertex_inj (by wr_omega) (by wr_omega) this).1; wr_omega
    have hPz0_ann : ∀ (e : Fin B_Z.compassGraph.m), e.1 ∈ Pz0.edges →
        let idx := Rendition.cellOfEdge hR_cyl e.2
        T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) idx) ∧ T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) idx) := by
      intro e he
      rcases List.mem_iff_getElem.mp he with ⟨m, hm, hmeq⟩
      obtain ⟨helt, _, hjoins⟩ := hPz0_in.2.2.2.2 ⟨m, hm⟩
      have hm_v : m < Pz0.verts.length := by have := hPz0_in.2.2.1; wr_omega
      rw [list_getD_eq_getElem' _ _ hm_v] at hjoins
      have hvc : Pz0.verts[m]'hm_v ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts :=
        (edge_ends_in_cell_eq hR_cyl (e1 := ⟨_, helt⟩) (e2 := e) (by simpa using hmeq) hjoins).1
      have hnt_e : ∀ x ∈ Pz0.verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
        hPz0_miss 2 (by wr_omega) (Or.inl rfl) x hx
          ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
      have hnt_w : ∀ x ∈ Pz0.verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
        hPz0_miss (σ + 5) (by wr_omega) (Or.inr (Or.inr rfl)) x hx
          ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
      have hf_C3 : Pz0.first ∈ (C_comp 3 (by wr_omega) (by wr_omega)).verts := by
        rw [hPz0_f, (hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
        exact Or.inl ⟨gridVertex (2 * h) 3 (cZ + 3 % 2),
          List.mem_map.mpr ⟨(3, cZ + 3 % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
      exact (annulus_reach_side hσ B hdisjZ hR_cyl hCyl T (hC_spec 2 (by wr_omega) (by wr_omega)).1
        (hC_spec 3 (by wr_omega) (by wr_omega)).1 (hC_spec 3 (by wr_omega) (by wr_omega)).2.1
        (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e hf_C3
        (by rw [← path_verts_getElem_zero' hPz0_in.1]; exact adjAvoid_of_path T hPz0_in hnt_e _ hm_v)
        (by rw [← path_verts_getElem_zero' hPz0_in.1]; exact adjAvoid_of_path T hPz0_in hnt_w _ hm_v)).2.2 _ hvc
    obtain ⟨hPz0_vs, hPz_w_in, _, hPz_w_f, hPz_w_l, _⟩ := liftPathWork_spec hR_cyl D hPz0_in hPz0_ne hPz0_ann
    have hPe_nt : ∀ x ∈ P_e_w.verts, x ∉ T_work.trackNodes Γ_j := fun x hx htr =>
      hPe_disj j x hx (T_work.trackNodes_fullTrace_subset D.hR_work (hG_work j) (hAv_work j) htr)
    have hC3_nt : ∀ x ∈ C3_w.verts, x ∉ T_work.trackNodes Γ_j := fun x hx htr => by
      have hxCj := T_work.trackNodes_fullTrace_subset D.hR_work (hG_work j) (hAv_work j) htr
      rcases List.mem_map.mp hx with ⟨u1, hu1, rfl⟩
      rcases List.mem_map.mp hxCj with ⟨u2, hu2, heq⟩
      have hu12 := hrel_inj (hC3_lift.1 u1 hu1) ((hlift_spec (by wr_omega) (by wr_omega)).1 u2 hu2) heq.symm
      exact Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * 3 + 2 < h) (by wr_omega : 2 * (4 + j.1) + 2 < h) (by wr_omega))
        ((hC_spec 3 (by wr_omega) (by wr_omega)).1 ▸ hu1) ((hC_spec (4 + j.1) (by wr_omega) (by wr_omega)).1 ▸ (hu12 ▸ hu2))
    have hPz_nt : ∀ x ∈ (liftPathWork D Pz0).verts, x ∉ T_work.trackNodes Γ_j := fun x hx htr => by
      have hxCj := T_work.trackNodes_fullTrace_subset D.hR_work (hG_work j) (hAv_work j) htr
      rcases List.mem_map.mp hx with ⟨u1, hu1, rfl⟩
      rcases List.mem_map.mp hxCj with ⟨u2, hu2, heq⟩
      have hu12 := hrel_inj (hPz0_vs u1 hu1) ((hlift_spec (by wr_omega) (by wr_omega)).1 u2 hu2) heq.symm
      exact hPz0_miss (4 + j.1) (by wr_omega) (Or.inr (Or.inl rfl)) u1 hu1
        ((hC_spec (4 + j.1) (by wr_omega) (by wr_omega)).1 ▸ (hu12 ▸ hu2))
    have hCi_nt : ∀ x ∈ (C_work i).verts, x ∉ T_work.trackNodes Γ_j := fun x hx htr =>
      Set.disjoint_left.mp (hDisj_work i j (ne_of_lt hij)) hx
        (T_work.trackNodes_fullTrace_subset D.hR_work (hG_work j) (hAv_work j) htr)
    have hreach_e_v : Relation.ReflTransGen (AdjAvoid T_work Γ_j) P_e_w.last v := by
      have h1 : Relation.ReflTransGen (AdjAvoid T_work Γ_j) P_e_w.last P_e_w.first := by
        rw [← path_verts_getElem_last' hPe_in.1, ← path_verts_getElem_zero' hPe_in.1]
        exact adjAvoid_of_path T_work hPe_in hPe_nt _ _
      have h2 : Relation.ReflTransGen (AdjAvoid T_work Γ_j) P_e_w.first (liftPathWork D Pz0).first := by
        rw [hPe_f, hPz_w_f, hPz0_f]
        exact adjAvoid_of_cycle T_work hC3_lift.2.1 hC3_nt
          (List.mem_map.mpr ⟨_, by
            rw [(hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
            exact Or.inl ⟨gridVertex (2 * h) 3 cZ,
              List.mem_map.mpr ⟨(3, cZ), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩, rfl⟩)
          (List.mem_map.mpr ⟨_, by
            rw [(hC_spec 3 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
            exact Or.inl ⟨gridVertex (2 * h) 3 (cZ + 3 % 2),
              List.mem_map.mpr ⟨(3, cZ + 3 % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩, rfl⟩)
      have h3 : Relation.ReflTransGen (AdjAvoid T_work Γ_j) (liftPathWork D Pz0).first (liftPathWork D Pz0).last := by
        rw [← path_verts_getElem_zero' hPz_w_in.1, ← path_verts_getElem_last' hPz_w_in.1]
        exact adjAvoid_of_path T_work hPz_w_in hPz_nt _ _
      have h4 : Relation.ReflTransGen (AdjAvoid T_work Γ_j) (liftPathWork D Pz0).last v := by
        rw [hPz_w_l, hPz0_l]
        exact adjAvoid_of_cycle T_work (hG_work i).1 hCi_nt
          (List.mem_map.mpr ⟨_, by
            rw [(hC_spec (4 + i.1) (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
            exact Or.inl ⟨gridVertex (2 * h) (4 + i.1) (cZ + (4 + i.1 - 1) % 2),
              List.mem_map.mpr ⟨(4 + i.1, cZ + (4 + i.1 - 1) % 2),
                elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩, rfl⟩)
          hv_Ci
      exact ((h1.trans h2).trans h3).trans h4
    have hres := reach_avoids_track_on_side D.hR_work D.hCyl_work T_work hΓj_cyc (fun _ => false)
      (hPe_nt _ (by rw [← path_verts_getElem_last' hPe_in.1]; exact List.getElem_mem _))
      hze_lab ((Map.sameFace_iff_eqvGen.mp hze_sf.symm).mono fun _ _ h => Or.inl h) hreach_e_v
    exact (hres.2.1 c hv_lab.symm).symm
  exact ⟨hG_work, hAv_work, hDisj_work, hSep_work, hNest_work⟩

/-! ## Section 3: Working orthogonal radial paths and marked exterior rows -/

/-- For any middle row `r` (`σ + 6 < r < 5 * σ + 15`), the leftward row subpath
`B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2` lifted to `B_Z.compassGraph` must meet both
`T.trackNodes Γ_w` (strictly inside segment `(r, 2*(σ+5)+1) — (r, 2*(σ+5))`) and
`T.trackNodes Γ_e` (strictly inside segment `(r, 5) — (r, 4)`). -/
public lemma middle_row_hits_tracks {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = ((B.toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp ℓ h1 h2))
    {hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hG6 : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega))}
    {hAv6 : Rendition.AvoidsCenter R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega))}
    (hsep_e : T.SeparatesCenter (T.fullTrace hR_cyl hGe hAve))
    (hsep_w : T.SeparatesCenter (T.fullTrace hR_cyl hGw hAvw))
    (hlab_6 : ∀ c ∈ T.fullTrace hR_cyl hG6 hAv6, ∃ v, T.map.lab c = some v)
    (h6_in_w : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGw hAvw) z)
    (h6_in_e : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    {r : ℕ} (hr1 : σ + 6 < r) (hr2 : r < 5 * σ + 14) :
    let B_Z := B.toDeleteVerts hdisjZ
    let Q0 := B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2
    let Γ_e := T.fullTrace hR_cyl hGe hAve
    let Γ_w := T.fullTrace hR_cyl hGw hAvw
    ∃ Q : Path,
      Q.verts = Q0.verts ∧
      Q.IsPathIn B_Z.compassGraph {v | v < B_Z.compassGraph.n} {e | e < B_Z.compassGraph.m} ∧
      (∀ v ∈ Q.verts, v ∈ B_Z.rowVerts r) ∧
      (∃ k_w : ℕ, ∃ hk_w : k_w < Q.verts.length, Q.verts[k_w]'hk_w ∈ T.trackNodes Γ_w) ∧
      (∃ k_e : ℕ, ∃ hk_e : k_e < Q.verts.length, Q.verts[k_e]'hk_e ∈ T.trackNodes Γ_e) ∧
      (∀ c : Fin R_cyl.cells.length, Q.first ∈ R_cyl.cells[c].verts →
        T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) c)) ∧
      (∀ c : Fin R_cyl.cells.length, Q.last ∈ R_cyl.cells[c].verts →
        T.onOuterSide Γ_e (T.shrunkFace (fun _ => false) c)) ∧
      (∀ z : Fin T.map.F, T.map.lab z = some Q.first → T.onDiskSide Γ_w z) ∧
      (∀ z : Fin T.map.F, T.map.lab z = some Q.last → T.onOuterSide Γ_e z) := by
  let B_Z := B.toDeleteVerts hdisjZ
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by wr_omega
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  wr_set Γ_e := T.fullTrace hR_cyl hGe hAve
  wr_set Γ_w := T.fullTrace hR_cyl hGw hAvw
  wr_set Γ_6 := T.fullTrace hR_cyl hG6 hAv6
  have hQ0 := B_Z.rowSubpathLeft_spec (by wr_omega : 0 < r) (by wr_omega : r + 1 < h)
    (by wr_omega : 2 ≤ 2 * (σ + 6) + 1) (by wr_omega : 2 * (σ + 6) + 1 < 2 * h)
  have hQ0_in_comp : (B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).IsPathIn (deleteVertsGraph G Z)
      B_Z.compassVerts {e | e < (deleteVertsGraph G Z).m} :=
    ⟨hQ0.1.1, hQ0.1.2.1, hQ0.1.2.2.1, fun v hv => by
      apply B_Z.verts_subset_compassVerts
      rcases hQ0.2.2.2.1 v hv with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, hadj, hm⟩
      · exact Or.inl ⟨u, elemWallRow_subset_verts (by wr_omega) u hu, rfl⟩
      · exact Or.inr ⟨u, elemWallRow_subset_verts (by wr_omega) u hu, w, elemWallRow_subset_verts (by wr_omega) w hw, hadj, hm⟩,
      hQ0.1.2.2.2.2⟩
  obtain ⟨Q, hQv, hQin⟩ := B_Z.path_to_compassGraph hh2 hh2 hQ0_in_comp
  have hQf_eq : Q.first = B_Z.subdiv.vertMap (gridVertex (2 * h) r (2 * (σ + 6) + 1)) := by
    rw [← path_verts_getElem_zero' hQin.1, ← hQ0.2.1, ← path_verts_getElem_zero' hQ0.1.1]; simp [hQv]
  have hQl_eq : Q.last = B_Z.subdiv.vertMap (gridVertex (2 * h) r 2) := by
    rw [← path_verts_getElem_last' hQin.1, ← hQ0.2.2.1, ← path_verts_getElem_last' hQ0.1.1]; simp [hQv]
  -- `Q.first ∈ C_{σ+6}` lies on `T.onDiskSide Γ_w` (and `T.onDiskSide Γ_e`)!
  have hQf_C6 : Q.first ∈ (C_comp (σ + 6) (by wr_omega) (by wr_omega)).verts := by
    rw [hQf_eq, (hC_spec (σ + 6) (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
    left; refine ⟨gridVertex (2 * h) r (2 * (σ + 6) + 1), ?_, rfl⟩
    exact List.mem_map.mpr ⟨_, (mem_elemWallLayerCoords_left (by wr_omega) (by wr_omega) (by wr_omega)).2, rfl⟩
  have hQl_C1 : Q.last ∈ (C_comp 1 (by wr_omega) (by wr_omega)).verts := by
    rw [hQl_eq, (hC_spec 1 (by wr_omega) (by wr_omega)).1, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
    left; refine ⟨gridVertex (2 * h) r 2, ?_, rfl⟩
    exact List.mem_map.mpr ⟨_, (mem_elemWallLayerCoords_left (by wr_omega) (by wr_omega) (by wr_omega)).1, rfl⟩
  -- `Q.first` is on `onDiskSide Γ_w` (and `onDiskSide Γ_e`) via `C_{σ+6}`!
  have hΓ6_cyc := T.fullTrace_isCycle hR_cyl hG6 hAv6
  have hz6_mem : Γ_6[0]'hΓ6_cyc.1 ∈ Γ_6 := List.getElem_mem _
  obtain ⟨v6, hv6_lab⟩ := hlab_6 _ hz6_mem
  have hv6_C6 : v6 ∈ (C_comp (σ + 6) (by wr_omega) (by wr_omega)).verts :=
    T.trackNodes_fullTrace_subset hR_cyl hG6 hAv6 ⟨_, hz6_mem, hv6_lab⟩
  have hC6_nt_w : ∀ x ∈ (C_comp (σ + 6) (by wr_omega) (by wr_omega)).verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
    Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * (σ + 6) + 2 < h) (by wr_omega : 2 * (σ + 5) + 2 < h) (by wr_omega))
      ((hC_spec (σ + 6) (by wr_omega) (by wr_omega)).1 ▸ hx)
      ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
  have hC6_nt_e : ∀ x ∈ (C_comp (σ + 6) (by wr_omega) (by wr_omega)).verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
    Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * (σ + 6) + 2 < h) (by wr_omega : 2 * 2 + 2 < h) (by wr_omega))
      ((hC_spec (σ + 6) (by wr_omega) (by wr_omega)).1 ▸ hx)
      ((hC_spec 2 (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
  have hQf_disk_w := reach_avoids_track_on_side hR_cyl hCyl T (T.fullTrace_isCycle hR_cyl hGw hAvw) (fun _ => false)
    (hC6_nt_w v6 hv6_C6) hv6_lab (h6_in_w _ hz6_mem).symm
    (adjAvoid_of_cycle T (hC_spec (σ + 6) (by wr_omega) (by wr_omega)).2.1 hC6_nt_w hv6_C6 hQf_C6)
  have hQf_disk_e := reach_avoids_track_on_side hR_cyl hCyl T (T.fullTrace_isCycle hR_cyl hGe hAve) (fun _ => false)
    (hC6_nt_e v6 hv6_C6) hv6_lab (h6_in_e _ hz6_mem).symm
    (adjAvoid_of_cycle T (hC_spec (σ + 6) (by wr_omega) (by wr_omega)).2.1 hC6_nt_e hv6_C6 hQf_C6)
  -- `Q.last ∈ C_1` is on `onOuterSide Γ_w` AND `onOuterSide Γ_e` via `Wall.layer_on_outer_side_of_deeper`!
  have hQl_out_w := Wall.layer_on_outer_side_of_deeper hσ B_Z hR_cyl hCyl T (by wr_omega : 1 ≤ 1)
    (by wr_omega : 1 < σ + 5) (by wr_omega) (hC_spec 1 (by wr_omega) (by wr_omega)).1 (hC_spec 1 (by wr_omega) (by wr_omega)).2.1
    (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGw hAvw Q.last hQl_C1
  have hQl_out_e := Wall.layer_on_outer_side_of_deeper hσ B_Z hR_cyl hCyl T (by wr_omega : 1 ≤ 1)
    (by wr_omega : 1 < 2) (by wr_omega) (hC_spec 1 (by wr_omega) (by wr_omega)).1 (hC_spec 1 (by wr_omega) (by wr_omega)).2.1
    (hC_spec 2 (by wr_omega) (by wr_omega)).1 hGe hAve Q.last hQl_C1
  -- `Q` must hit `T.trackNodes Γ_w` (else `Q.last` would be on `onDiskSide Γ_w` contradicting `hsep_w`)!
  have hhit_w : ∃ k_w : ℕ, ∃ hk_w : k_w < Q.verts.length, Q.verts[k_w]'hk_w ∈ T.trackNodes Γ_w := by
    by_contra hno; push Not at hno
    have hQ_nt : ∀ v ∈ Q.verts, v ∉ T.trackNodes Γ_w := fun v hv => by
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩; exact hno k hk
    have hpath_w : Relation.ReflTransGen (AdjAvoid T Γ_w) Q.first Q.last := by
      rw [← path_verts_getElem_zero' hQin.1, ← path_verts_getElem_last' hQin.1]
      exact adjAvoid_of_path T hQin hQ_nt _ _
    have hreach := (adjAvoid_of_cycle T (hC_spec (σ + 6) (by wr_omega) (by wr_omega)).2.1 hC6_nt_w hv6_C6 hQf_C6).trans hpath_w
    have hres := reach_avoids_track_on_side hR_cyl hCyl T (T.fullTrace_isCycle hR_cyl hGw hAvw) (fun _ => false)
      (hC6_nt_w v6 hv6_C6) hv6_lab (h6_in_w _ hz6_mem).symm hreach
    rcases isRendition_vert_covered hR_cyl
        (hQin.2.2.2.1 Q.last (by rw [← path_verts_getElem_last' hQin.1]; exact List.getElem_mem _)) with
        hnd | ⟨c, hc, hvc⟩
    · obtain ⟨z, hz⟩ := (T.isNode_iff Q.last).mpr hnd
      exact hsep_w (Relation.EqvGen.trans _ _ _ (hres.2.1 z hz) (hQl_out_w.2.1 z hz))
    · rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      exact hsep_w (Relation.EqvGen.trans _ _ _ (hres.2.2 ⟨i, hi⟩ hvc) (hQl_out_w.2.2 (fun _ => false) ⟨i, hi⟩ hvc))
  -- `Q` must hit `T.trackNodes Γ_e` (else `Q.last` would be on `onDiskSide Γ_e` contradicting `hsep_e`)!
  have hhit_e : ∃ k_e : ℕ, ∃ hk_e : k_e < Q.verts.length, Q.verts[k_e]'hk_e ∈ T.trackNodes Γ_e := by
    by_contra hno; push Not at hno
    have hQ_nt : ∀ v ∈ Q.verts, v ∉ T.trackNodes Γ_e := fun v hv => by
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩; exact hno k hk
    have hpath_e : Relation.ReflTransGen (AdjAvoid T Γ_e) Q.first Q.last := by
      rw [← path_verts_getElem_zero' hQin.1, ← path_verts_getElem_last' hQin.1]
      exact adjAvoid_of_path T hQin hQ_nt _ _
    have hreach := (adjAvoid_of_cycle T (hC_spec (σ + 6) (by wr_omega) (by wr_omega)).2.1 hC6_nt_e hv6_C6 hQf_C6).trans hpath_e
    have hres := reach_avoids_track_on_side hR_cyl hCyl T (T.fullTrace_isCycle hR_cyl hGe hAve) (fun _ => false)
      (hC6_nt_e v6 hv6_C6) hv6_lab (h6_in_e _ hz6_mem).symm hreach
    rcases isRendition_vert_covered hR_cyl
        (hQin.2.2.2.1 Q.last (by rw [← path_verts_getElem_last' hQin.1]; exact List.getElem_mem _)) with
        hnd | ⟨c, hc, hvc⟩
    · obtain ⟨z, hz⟩ := (T.isNode_iff Q.last).mpr hnd
      exact hsep_e (Relation.EqvGen.trans _ _ _ (hres.2.1 z hz) (hQl_out_e.2.1 z hz))
    · rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      exact hsep_e (Relation.EqvGen.trans _ _ _ (hres.2.2 ⟨i, hi⟩ hvc) (hQl_out_e.2.2 (fun _ => false) ⟨i, hi⟩ hvc))
  exact ⟨Q, hQv, hQin, fun v hv => hQ0.2.2.2.1 v (hQv ▸ hv), hhit_w, hhit_e,
    fun c hvc => (hQf_disk_w.2.2 c hvc).symm, fun c hvc => hQl_out_e.2.2 (fun _ => false) c hvc,
    fun z hz => (hQf_disk_w.2.1 z hz).symm, fun z hz => hQl_out_e.2.1 z hz⟩

set_option maxHeartbeats 600000 in
/-- Verify an explicitly sliced working radial path `P := liftPathWork D (pathSlice Q a b)` for
row `r := (2 * σ + 6) - k.1`, given the lifted leftward row subpath `Q` (whose shared cycle
edges already match `C_comp (4 + i)`), the last index `a` on `T.trackNodes Γ_w`, and the
first index `b` on `T.trackNodes Γ_e`. -/
public lemma build_single_working_radial_of_slice {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = ((B.toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp ℓ h1 h2))
    {hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hG3 : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hAv3 : Rendition.AvoidsCenter R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    (hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v)
    (h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (D : WallSphereData Z B hdisjZ T (T.fullTrace hR_cyl hGe hAve) (T.fullTrace hR_cyl hGw hAvw))
    (T_work : TracedMap D.S_work D.R_work)
    (hNest : T_work.IsNest D.hR_work (fun k : Fin σ => liftCycleWork D (C_comp (4 + k.1) (by wr_omega) (by wr_omega))))
    (k : Fin σ)
    (Q : Path)
    (hQv : Q.verts = ((B.toDeleteVerts hdisjZ).rowSubpathLeft ((2 * σ + 6) - k.1) (2 * (σ + 6) + 1) 2).verts)
    (hQin : Q.IsPathIn (B.toDeleteVerts hdisjZ).compassGraph
      {v | v < (B.toDeleteVerts hdisjZ).compassGraph.n} {e | e < (B.toDeleteVerts hdisjZ).compassGraph.m})
    (hQrow : ∀ v ∈ Q.verts, v ∈ (B.toDeleteVerts hdisjZ).rowVerts ((2 * σ + 6) - k.1))
    (a : ℕ) (ha_lt : a < Q.verts.length)
    (ha_tr : Q.verts[a]'ha_lt ∈ T.trackNodes (T.fullTrace hR_cyl hGw hAvw))
    (ha_max : ∀ t (ht : t < Q.verts.length), a < t → Q.verts[t]'ht ∉ T.trackNodes (T.fullTrace hR_cyl hGw hAvw))
    (b : ℕ) (hb_lt : b < Q.verts.length)
    (hb_tr : Q.verts[b]'hb_lt ∈ T.trackNodes (T.fullTrace hR_cyl hGe hAve))
    (hb_min : ∀ t (ht : t < Q.verts.length), t < b → Q.verts[t]'ht ∉ T.trackNodes (T.fullTrace hR_cyl hGe hAve))
    (hQ_ring_edge : ∀ (t : ℕ) (ht : t < (pathSlice Q a b).edges.length) (i : Fin σ),
      ∀ (heQ0 : a + t < ((B.toDeleteVerts hdisjZ).rowSubpathLeft ((2 * σ + 6) - k.1) (2 * (σ + 6) + 1) 2).edges.length),
      ((B.toDeleteVerts hdisjZ).rowSubpathLeft ((2 * σ + 6) - k.1) (2 * (σ + 6) + 1) 2).edges[a + t]'heQ0 ∈
        ((B.toDeleteVerts hdisjZ).layerCycle (4 + i.1)).edges →
      (pathSlice Q a b).edges[t]'ht ∈ (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).edges) :
    let B_Z := B.toDeleteVerts hdisjZ
    let h := 6 * σ + 21
    let C_work : Fin σ → Cycle := fun i => liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega))
    let r := (2 * σ + 6) - k.1
    let P := liftPathWork D (pathSlice Q a b)
    let u_f := Q.verts[a]'ha_lt
    P.IsPathIn D.S_work.graph {v | v < D.S_work.graph.n} {e | e < D.S_work.graph.m} ∧
    P.first = D.vs_work.idxOf u_f ∧
    u_f ∈ D.Ω_work ∧
    u_f ∈ (B_Z.subdiv.edgePath s(gridVertex (2 * h) r (2 * (σ + 5) + 1),
                                 gridVertex (2 * h) r (2 * (σ + 5)))).verts ∧
    P.first ∈ D.S_work.sites ∧
    P.last ∈ (D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1)).ports ∧
    (∀ v ∈ P.inner, v ∉ D.S_work.sites) ∧
    (∀ v ∈ P.verts, ∃ u ∈ B_Z.rowVerts r, u ∈ D.vs_work ∧ v = D.vs_work.idxOf u) ∧
    (∃ (a₀ a₁ : Fin σ → ℕ),
      (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < P.verts.length ∧
        (∀ t : Fin P.verts.length, P.verts[t] ∈ (C_work i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
        (∀ t : Fin P.edges.length, P.edges[t] ∈ (C_work i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
      (∀ i j : Fin σ, i < j → a₁ j < a₀ i)) := by
  let B_Z := B.toDeleteVerts hdisjZ
  let h := 6 * σ + 21
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  let Γ_e := T.fullTrace hR_cyl hGe hAve
  let Γ_w := T.fullTrace hR_cyl hGw hAvw
  let C_work : Fin σ → Cycle := fun i => liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega))
  let r := (2 * σ + 6) - k.1
  have hr1 : σ + 6 < r := by dsimp only [r]; wr_omega
  have hr2 : r < 5 * σ + 14 := by dsimp only [r]; wr_omega
  have hrel_inj : ∀ {u v}, u ∈ D.vs_work → v ∈ D.vs_work → D.vs_work.idxOf u = D.vs_work.idxOf v → u = v := by
    intro u v hu hv heq
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)]; congr 1
  let jHi := 2 * (σ + 6) + 1
  obtain ⟨pos, _, _, hpos_mono, hpos_v, hpos_seg⟩ :=
    rowSubpathLeft_layer_intervals hodd (by wr_omega : 0 < r) (by wr_omega : r + 1 < h)
      (by wr_omega : 2 ≤ jHi) (by wr_omega : jHi < 2 * h) B_Z
  have hseg_w := hpos_seg (σ + 5) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  have hseg_e := hpos_seg 2 (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  have hseg_3 := hpos_seg 3 (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  let sw := pos ⟨jHi - (2 * (σ + 5) + 1), by wr_omega⟩
  let ew := pos ⟨jHi - (2 * (σ + 5) + 1) + 1, by wr_omega⟩
  let se := pos ⟨jHi - (2 * 2 + 1), by wr_omega⟩
  let ee := pos ⟨jHi - (2 * 2 + 1) + 1, by wr_omega⟩
  let s3 := pos ⟨jHi - (2 * 3 + 1), by wr_omega⟩
  have htr_w_in : ∀ t (ht : t < Q.verts.length), Q.verts[t]'ht ∈ T.trackNodes Γ_w → sw ≤ t ∧ t ≤ ew := by
    intro t ht htr
    have ht0 : t < (B_Z.rowSubpathLeft r jHi 2).verts.length := hQv ▸ ht
    have hmemL : (B_Z.rowSubpathLeft r jHi 2).verts[t]'ht0 ∈ (B_Z.layerCycle (σ + 5)).verts := by
      have h1 : Q.verts[t]'ht = (B_Z.rowSubpathLeft r jHi 2).verts[t]'ht0 := by simp [hQv]; rfl
      rw [← h1, ← (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1]
      exact T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr
    exact (hseg_w.1 t ht0).mp hmemL
  have htr_e_in : ∀ t (ht : t < Q.verts.length), Q.verts[t]'ht ∈ T.trackNodes Γ_e → se ≤ t ∧ t ≤ ee := by
    intro t ht htr
    have ht0 : t < (B_Z.rowSubpathLeft r jHi 2).verts.length := hQv ▸ ht
    have hmemL : (B_Z.rowSubpathLeft r jHi 2).verts[t]'ht0 ∈ (B_Z.layerCycle 2).verts := by
      have h1 : Q.verts[t]'ht = (B_Z.rowSubpathLeft r jHi 2).verts[t]'ht0 := by simp [hQv]; rfl
      rw [← h1, ← (hC_spec 2 (by wr_omega) (by wr_omega)).1]
      exact T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr
    exact (hseg_e.1 t ht0).mp hmemL
  have ha_le_ew : sw ≤ a ∧ a ≤ ew := htr_w_in a ha_lt ha_tr
  have hse_le_b : se ≤ b ∧ b ≤ ee := htr_e_in b hb_lt hb_tr
  have hew_lt_s3 : ew < s3 := hpos_mono (Fin.mk_lt_mk.mpr (by wr_omega))
  have hs3_lt_se : s3 < se := hpos_mono (Fin.mk_lt_mk.mpr (by wr_omega))
  have hab : a + 1 < b := by wr_omega
  let S_ab := pathSlice Q a b
  have hSab := pathSlice_spec hQin (by wr_omega : a ≤ b) hb_lt
  have hSab_ne : S_ab.edges ≠ [] := by intro h0; have := hSab.2.2.1; rw [h0] at this; simp at this; wr_omega
  have hSab_vlen : S_ab.verts.length = b - a + 1 := hSab.2.1
  have hSab_elen' : S_ab.edges.length = b - a := hSab.2.2.1
  have hSab_in := hSab.1
  have hSab_vget := hSab.2.2.2.1
  have hSab_f : S_ab.first = Q.verts[a]'ha_lt := hSab.2.2.2.2.2.1
  have hSab_l : S_ab.last = Q.verts[b]'hb_lt := hSab.2.2.2.2.2.2
  have hs3_lt : s3 < Q.verts.length := by
    have := (hpos_v ⟨jHi - (2 * 3 + 1), by wr_omega⟩).1; exact hQv.symm ▸ this
  have hs3_C3 : Q.verts[s3]'hs3_lt ∈ (C_comp 3 (by wr_omega) (by wr_omega)).verts := by
    have ht0 : s3 < (B_Z.rowSubpathLeft r jHi 2).verts.length := hQv ▸ hs3_lt
    have h1 : Q.verts[s3]'hs3_lt = (B_Z.rowSubpathLeft r jHi 2).verts[s3]'ht0 := by simp [hQv]; rfl
    rw [h1, (hC_spec 3 (by wr_omega) (by wr_omega)).1]
    exact (hseg_3.1 s3 ht0).mpr ⟨le_rfl, le_of_lt (hpos_mono (Fin.mk_lt_mk.mpr (by wr_omega)))⟩
  have hopen_ann : ∀ m (hm : m < Q.verts.length), a < m → m < b →
      ∀ c : Fin R_cyl.cells.length, Q.verts[m]'hm ∈ R_cyl.cells[c].verts →
        T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) c) ∧
        T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) c) := by
    intro m hm hma hmb
    have hlo_hi : min s3 m ≤ max s3 m ∧ max s3 m < Q.verts.length :=
      ⟨le_trans (Nat.min_le_left s3 m) (Nat.le_max_left s3 m), by wr_omega⟩
    have hSl := pathSlice_spec hQin hlo_hi.1 hlo_hi.2
    have hnt_e : ∀ x ∈ (pathSlice Q (min s3 m) (max s3 m)).verts, x ∉ T.trackNodes Γ_e := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [hSl.2.2.2.1 j hj]
      exact hb_min _ _ (by wr_omega)
    have hnt_w : ∀ x ∈ (pathSlice Q (min s3 m) (max s3 m)).verts, x ∉ T.trackNodes Γ_w := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [hSl.2.2.2.1 j hj]
      exact ha_max _ _ (by wr_omega)
    have hs3_in : s3 - min s3 m < (pathSlice Q (min s3 m) (max s3 m)).verts.length := by wr_omega
    have hm_in : m - min s3 m < (pathSlice Q (min s3 m) (max s3 m)).verts.length := by wr_omega
    have hs3_eq : (pathSlice Q (min s3 m) (max s3 m)).verts[s3 - min s3 m]'hs3_in = Q.verts[s3]'hs3_lt := by
      rw [hSl.2.2.2.1 _ hs3_in]; congr 1; wr_omega
    have hm_eq : (pathSlice Q (min s3 m) (max s3 m)).verts[m - min s3 m]'hm_in = Q.verts[m]'hm := by
      rw [hSl.2.2.2.1 _ hm_in]; congr 1; wr_omega
    have hr_e : Relation.ReflTransGen (AdjAvoid T Γ_e) (Q.verts[s3]'hs3_lt) (Q.verts[m]'hm) :=
      hs3_eq ▸ hm_eq ▸ adjAvoid_of_path T hSl.1 hnt_e hs3_in hm_in
    have hr_w : Relation.ReflTransGen (AdjAvoid T Γ_w) (Q.verts[s3]'hs3_lt) (Q.verts[m]'hm) :=
      hs3_eq ▸ hm_eq ▸ adjAvoid_of_path T hSl.1 hnt_w hs3_in hm_in
    exact (annulus_reach_side hσ B hdisjZ hR_cyl hCyl T (hC_spec 2 (by wr_omega) (by wr_omega)).1
      (hC_spec 3 (by wr_omega) (by wr_omega)).1 (hC_spec 3 (by wr_omega) (by wr_omega)).2.1
      (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e hs3_C3 hr_e hr_w).2.2
  have hSab_ann : ∀ (e : Fin B_Z.compassGraph.m), e.1 ∈ S_ab.edges →
      let i := Rendition.cellOfEdge hR_cyl e.2
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧ T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i) := by
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨t, ht, hteq⟩
    obtain ⟨helt, _, hjoins⟩ := hSab_in.2.2.2.2 ⟨t, ht⟩
    have ht_v1 : t < S_ab.verts.length := by wr_omega
    have ht_v2 : t + 1 < S_ab.verts.length := by wr_omega
    rw [list_getD_eq_getElem' _ _ ht_v1, list_getD_eq_getElem' _ _ ht_v2] at hjoins
    have hends := edge_ends_in_cell_eq hR_cyl (e1 := ⟨_, helt⟩) (e2 := e) (by simpa using hteq) hjoins
    by_cases ht0 : t = 0
    · have hvc : Q.verts[a + (t + 1)]'(by wr_omega) ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts := by
        rw [← hSab_vget (t + 1) ht_v2]; exact hends.2
      exact hopen_ann (a + (t + 1)) (by wr_omega) (by wr_omega) (by wr_omega) _ hvc
    · have hvc : Q.verts[a + t]'(by wr_omega) ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts := by
        rw [← hSab_vget t ht_v1]; exact hends.1
      exact hopen_ann (a + t) (by wr_omega) (by wr_omega) (by wr_omega) _ hvc
  obtain ⟨hSab_vs, hP_in, _, hP_f, hP_l, _⟩ := liftPathWork_spec hR_cyl D hSab_in hSab_ne hSab_ann
  let P := liftPathWork D S_ab
  have huf_Ωw : S_ab.first ∈ D.Ω_work := by
    rw [hSab_f, D.hΩ_work_T, List.mem_filterMap]
    rcases ha_tr with ⟨c, hc, hcl⟩; exact ⟨c, hc, hcl⟩
  have huf_ep : S_ab.first ∈ (B_Z.subdiv.edgePath s(gridVertex (2 * h) r (2 * (σ + 5) + 1),
      gridVertex (2 * h) r (2 * (σ + 5)))).verts := by
    rw [hSab_f]
    have ha0 : a < (B_Z.rowSubpathLeft r jHi 2).verts.length := hQv ▸ ha_lt
    have h1 : Q.verts[a]'ha_lt = (B_Z.rowSubpathLeft r jHi 2).verts[a]'ha0 := by
      simp only [hQv]; rfl
    rw [h1]
    exact B_Z.rowSubpathLeft_inter_layerCycle hodd (by wr_omega : 2 * (σ + 5) + 2 < h) (by wr_omega) (by wr_omega)
      (by wr_omega) (by wr_omega) (by wr_omega) (List.getElem_mem ha0) ((hseg_w.1 a ha0).mpr ha_le_ew)
  have hPf_site : P.first ∈ D.S_work.sites := by
    rw [hP_f, D.hS_work_sites]; exact List.mem_map.mpr ⟨_, huf_Ωw, rfl⟩
  have hPl_port : P.last ∈ (D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1)).ports := by
    rw [hP_l, D.hcenter_ports, hSab_l]
    refine List.mem_map.mpr ⟨_, ?_, rfl⟩
    rw [D.hΩ_e_T, List.mem_filterMap]
    rcases hb_tr with ⟨c, hc, hcl⟩; exact ⟨c, hc, hcl⟩
  have hP_inn_av : ∀ v ∈ P.inner, v ∉ D.S_work.sites := by
    intro v hv hsite
    have hinner_m : P.inner = S_ab.inner.map D.vs_work.idxOf := by
      simp [P, Path.inner, liftPathWork, List.map_dropLast, List.map_tail]
    rw [hinner_m] at hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    rw [D.hS_work_sites] at hsite
    rcases List.mem_map.mp hsite with ⟨w, hw_Ω, heq⟩
    have hu_vs : u ∈ D.vs_work := hSab_vs u (List.mem_of_mem_tail (List.mem_of_mem_dropLast hu))
    have hw_vs : w ∈ D.vs_work :=
      List.idxOf_lt_length_iff.mp (heq.symm ▸ List.idxOf_lt_length_iff.mpr hu_vs)
    have hu_eq : u = w := hrel_inj hu_vs hw_vs heq.symm
    rw [hu_eq] at hu
    have hw_tr : w ∈ T.trackNodes Γ_w := by
      rw [D.hΩ_work_T, List.mem_filterMap] at hw_Ω
      rcases hw_Ω with ⟨c, hc, hcl⟩; exact ⟨c, hc, hcl⟩
    rcases List.mem_iff_getElem.mp hu with ⟨j, hj, hjeq⟩
    simp only [Path.inner, List.length_dropLast, List.length_tail] at hj
    simp only [Path.inner, List.getElem_dropLast, List.getElem_tail] at hjeq
    rw [hSab_vget (j + 1) (by wr_omega)] at hjeq
    exact ha_max (a + (j + 1)) (by wr_omega) (by wr_omega) (hjeq ▸ hw_tr)
  have hP_row : ∀ v ∈ P.verts, ∃ u ∈ B_Z.rowVerts r, u ∈ D.vs_work ∧ v = D.vs_work.idxOf u := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact ⟨u, hQrow u (List.mem_of_mem_drop (List.mem_of_mem_take hu)), hSab_vs u hu, rfl⟩
  let a₀ (i : Fin σ) : ℕ := pos ⟨jHi - (2 * (4 + i.1) + 1), by wr_omega⟩ - a
  let a₁ (i : Fin σ) : ℕ := pos ⟨jHi - (2 * (4 + i.1) + 1) + 1, by wr_omega⟩ - a
  have hring_ord : ∀ i : Fin σ,
      a < pos ⟨jHi - (2 * (4 + i.1) + 1), by wr_omega⟩ ∧
      pos ⟨jHi - (2 * (4 + i.1) + 1), by wr_omega⟩ < pos ⟨jHi - (2 * (4 + i.1) + 1) + 1, by wr_omega⟩ ∧
      pos ⟨jHi - (2 * (4 + i.1) + 1) + 1, by wr_omega⟩ < b := by
    intro i
    have h1 : ew < pos ⟨jHi - (2 * (4 + i.1) + 1), by wr_omega⟩ := hpos_mono (Fin.mk_lt_mk.mpr (by wr_omega))
    have h2 : pos ⟨jHi - (2 * (4 + i.1) + 1), by wr_omega⟩ < pos ⟨jHi - (2 * (4 + i.1) + 1) + 1, by wr_omega⟩ :=
      hpos_mono (Fin.mk_lt_mk.mpr (by wr_omega))
    have h3 : pos ⟨jHi - (2 * (4 + i.1) + 1) + 1, by wr_omega⟩ < se := hpos_mono (Fin.mk_lt_mk.mpr (by wr_omega))
    wr_omega
  have horth : (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < P.verts.length ∧
        (∀ t : Fin P.verts.length, P.verts[t] ∈ (C_work i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
        (∀ t : Fin P.edges.length, P.edges[t] ∈ (C_work i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
      (∀ i j : Fin σ, i < j → a₁ j < a₀ i) := by
    constructor
    · intro i
      have hoi := hring_ord i
      have hPv_len : P.verts.length = b - a + 1 := by simp [P, liftPathWork, hSab_vlen]
      have hPe_len : P.edges.length = b - a := by simp [P, liftPathWork, hSab_elen']
      have hsegi := hpos_seg (4 + i.1) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      have hCi_vs : ∀ v ∈ (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).verts, v ∈ D.vs_work := by
        intro v hv
        have hC := (hC_spec (4 + i.1) (by wr_omega) (by wr_omega)).2.1
        rcases List.mem_iff_getElem.mp hv with ⟨m, hm, rfl⟩
        have hme : m < (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).edges.length := hC.2.1 ▸ hm
        obtain ⟨helt, hjoins⟩ := hC.2.2.2.2.2 ⟨m, hme⟩
        have hev := hR_cyl.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR_cyl helt)
        rw [list_getD_eq_getElem' _ _ hm] at hjoins
        have hvc : (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).verts[m]'hm ∈
            R_cyl.cells[Rendition.cellOfEdge hR_cyl helt].verts := by
          simp only [Fin.getElem_fin] at hjoins
          rcases hjoins with ⟨g1, _⟩ | ⟨_, g2⟩
          · rw [← g1]; exact hev.2.1
          · rw [← g2]; exact hev.2.2
        have ha_c := (layer_cells_in_annulus hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec
          hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e
          (by wr_omega : 3 ≤ 4 + i.1) (by wr_omega) _ (List.getElem_mem hm)).2.2 _ hvc
        obtain ⟨_, hs1, hs2, _, _⟩ := D.hannEdgeMap_spec hR_cyl ⟨_, helt⟩ ha_c.1 ha_c.2
        rcases hjoins with ⟨g1, _⟩ | ⟨_, g2⟩
        · rw [← g1]; exact hs1
        · rw [← g2]; exact hs2
      refine ⟨by dsimp only [a₀, a₁]; wr_omega, by dsimp only [a₁]; wr_omega, fun t => ?_, fun t => ?_⟩
      · have ht_S : t.1 < S_ab.verts.length := by simpa [P, liftPathWork] using t.2
        have hQlen_eq : Q.verts.length = (B_Z.rowSubpathLeft r jHi 2).verts.length := congrArg List.length hQv
        have ht0 : a + t.1 < (B_Z.rowSubpathLeft r jHi 2).verts.length := by wr_omega
        have hgetP : P.verts[t] = D.vs_work.idxOf ((B_Z.rowSubpathLeft r jHi 2).verts[a + t.1]'ht0) := by
          rw [Fin.getElem_fin]; simp only [P, liftPathWork, List.getElem_map]
          congr 1; rw [hSab_vget t.1 ht_S]; simp only [hQv]; rfl
        have hmem_iff : P.verts[t] ∈ (C_work i).verts ↔
            (B_Z.rowSubpathLeft r jHi 2).verts[a + t.1]'ht0 ∈ (B_Z.layerCycle (4 + i.1)).verts := by
          rw [hgetP, ← (hC_spec (4 + i.1) (by wr_omega) (by wr_omega)).1]
          constructor
          · intro hm
            rcases List.mem_map.mp hm with ⟨u, hu, heq⟩
            have hu_vs : (B_Z.rowSubpathLeft r jHi 2).verts[a + t.1]'ht0 ∈ D.vs_work := by
              have h1 : Q.verts[a + t.1]'(by wr_omega) = (B_Z.rowSubpathLeft r jHi 2).verts[a + t.1]'ht0 := by
                simp only [hQv]; rfl
              rw [← h1, ← hSab_vget t.1 ht_S]; exact hSab_vs _ (List.getElem_mem ht_S)
            have := hrel_inj (hCi_vs u hu) hu_vs heq
            exact this ▸ hu
          · intro hu; exact List.mem_map.mpr ⟨_, hu, rfl⟩
        rw [hmem_iff, hsegi.1 (a + t.1) ht0]
        dsimp only [a₀, a₁]; wr_omega
      · have ht_S : t.1 < S_ab.edges.length := by simpa [P, liftPathWork] using t.2
        have hQ0 := B_Z.rowSubpathLeft_spec (by wr_omega : 0 < r) (by wr_omega : r + 1 < h)
          (by wr_omega : 2 ≤ jHi) (by wr_omega : jHi < 2 * h)
        have hQlen_eq : Q.verts.length = (B_Z.rowSubpathLeft r jHi 2).verts.length := congrArg List.length hQv
        have ht_e0 : a + t.1 < (B_Z.rowSubpathLeft r jHi 2).edges.length := by
          have := hQ0.1.2.2.1; have := hQin.2.2.1; wr_omega
        have hP_e : P.edges[t] ∈ (C_work i).edges ↔
            S_ab.edges[t.1]'ht_S ∈ (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).edges := by
          have het : S_ab.edges[t.1]'ht_S < (B.toDeleteVerts hdisjZ).compassGraph.m := (hSab_in.2.2.2.2 ⟨t.1, ht_S⟩).1
          have hval : P.edges[t] = D.annEdgeMap ⟨S_ab.edges[t.1]'ht_S, het⟩ := by
            rw [Fin.getElem_fin]; simp only [P, liftPathWork, List.getElem_map, het, ↓reduceDIte]
          rw [hval]
          constructor
          · intro hm
            rcases List.mem_map.mp hm with ⟨e0, he0C, heq⟩
            rcases List.mem_iff_getElem.mp he0C with ⟨m, hmC, rfl⟩
            have hem : (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).edges[m]'hmC < (B.toDeleteVerts hdisjZ).compassGraph.m :=
              ((hC_spec (4 + i.1) (by wr_omega) (by wr_omega)).2.1.2.2.2.2.2 ⟨m, hmC⟩).choose
            simp only [hem, ↓reduceDIte] at heq
            have ha1 := hSab_ann ⟨_, het⟩ (List.getElem_mem ht_S)
            have ha2 : T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl hem)) ∧
                T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl hem)) := by
              have hC := (hC_spec (4 + i.1) (by wr_omega) (by wr_omega)).2.1
              obtain ⟨helt, hjoins⟩ := hC.2.2.2.2.2 ⟨m, hmC⟩
              have hmv : m < (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).verts.length := hC.2.1.symm ▸ hmC
              have hev := hR_cyl.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR_cyl hem)
              rw [list_getD_eq_getElem' _ _ hmv] at hjoins
              have hvc : (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).verts[m]'hmv ∈
                  R_cyl.cells[Rendition.cellOfEdge hR_cyl hem].verts := by
                simp only [Fin.getElem_fin] at hjoins
                rcases hjoins with ⟨g1, _⟩ | ⟨_, g2⟩
                · rw [← g1]; exact hev.2.1
                · rw [← g2]; exact hev.2.2
              exact (layer_cells_in_annulus hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec
                hGe hAve hG3 hAv3 hGw hAvw hlab_3 h3_in_e
                (by wr_omega) (by wr_omega) _ (List.getElem_mem hmv)).2.2 _ hvc
            have hfin := D.hannEdgeMap_inj hR_cyl ⟨_, hem⟩ ⟨_, het⟩ ha2.1 ha2.2 ha1.1 ha1.2 heq
            have he_eq : (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).edges[m]'hmC = S_ab.edges[t.1]'ht_S :=
              congrArg Fin.val hfin
            exact he_eq ▸ List.getElem_mem hmC
          · intro hm
            exact List.mem_map.mpr ⟨S_ab.edges[t.1]'ht_S, hm, by simp only [het, ↓reduceDIte]⟩
        rw [hP_e]
        constructor
        · intro heC
          have hPE : P.edges[t] ∈ (C_work i).edges := hP_e.mpr heC
          obtain ⟨helt, _, hjoinsP⟩ := hP_in.2.2.2.2 t
          rcases List.mem_iff_getElem.mp hPE with ⟨m, hm, hmeq⟩
          have hCwi := (hNest.grounded i).1
          obtain ⟨hm_lt, hjoinsC⟩ := hCwi.2.2.2.2.2 ⟨m, hm⟩
          simp only [Fin.getElem_fin] at hjoinsC
          have hge : D.S_work.graph.edge ⟨P.edges[t], helt⟩ = D.S_work.graph.edge ⟨(C_work i).edges[m]'hm, hm_lt⟩ := by
            congr 1; exact Fin.ext hmeq.symm
          rw [hge] at hjoinsP
          have ht1 : t.1 < P.verts.length := by have := hP_in.2.2.1; wr_omega
          have ht2 : t.1 + 1 < P.verts.length := by have := hP_in.2.2.1; wr_omega
          rw [list_getD_eq_getElem' _ _ ht1, list_getD_eq_getElem' _ _ ht2] at hjoinsP
          have hmv1 : m < (C_work i).verts.length := hCwi.2.1 ▸ hm
          have hmv2 : (m + 1) % (C_work i).verts.length < (C_work i).verts.length := Nat.mod_lt _ (by wr_omega)
          rw [list_getD_eq_getElem' _ _ hmv1, list_getD_eq_getElem' _ _ hmv2] at hjoinsC
          have hv1 : P.verts[t.1]'ht1 ∈ (C_work i).verts := by
            rcases hjoinsP with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases hjoinsC with ⟨f1, f2⟩ | ⟨f1, f2⟩
            · rw [← g1, f1]; exact List.getElem_mem _
            · rw [← g1, f1]; exact List.getElem_mem _
            · rw [← g2, f2]; exact List.getElem_mem _
            · rw [← g2, f2]; exact List.getElem_mem _
          have hv2 : P.verts[t.1 + 1]'ht2 ∈ (C_work i).verts := by
            rcases hjoinsP with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases hjoinsC with ⟨f1, f2⟩ | ⟨f1, f2⟩
            · rw [← g2, f2]; exact List.getElem_mem _
            · rw [← g2, f2]; exact List.getElem_mem _
            · rw [← g1, f1]; exact List.getElem_mem _
            · rw [← g1, f1]; exact List.getElem_mem _
          have h1 := (hsegi.1 (a + t.1) (by wr_omega)).mp (by
            have hgetP : P.verts[t.1]'ht1 = D.vs_work.idxOf ((B_Z.rowSubpathLeft r jHi 2).verts[a + t.1]'(by wr_omega)) := by
              simp only [P, liftPathWork, List.getElem_map]; congr 1
              rw [hSab_vget t.1 (by wr_omega)]; simp only [hQv]; rfl
            rw [hgetP] at hv1
            rcases List.mem_map.mp hv1 with ⟨u, hu, heq⟩
            have hu_vs : (B_Z.rowSubpathLeft r jHi 2).verts[a + t.1]'(by wr_omega) ∈ D.vs_work := by
              have h1' : Q.verts[a + t.1]'(by wr_omega) = (B_Z.rowSubpathLeft r jHi 2).verts[a + t.1]'(by wr_omega) := by
                simp only [hQv]; rfl
              rw [← h1', ← hSab_vget t.1 (by wr_omega)]; exact hSab_vs _ (List.getElem_mem _)
            rw [← hrel_inj (hCi_vs u hu) hu_vs heq, ← (hC_spec (4 + i.1) (by wr_omega) (by wr_omega)).1]; exact hu)
          have h2 := (hsegi.1 (a + (t.1 + 1)) (by wr_omega)).mp (by
            have hgetP : P.verts[t.1 + 1]'ht2 = D.vs_work.idxOf ((B_Z.rowSubpathLeft r jHi 2).verts[a + (t.1 + 1)]'(by wr_omega)) := by
              simp only [P, liftPathWork, List.getElem_map]; congr 1
              rw [hSab_vget (t.1 + 1) (by wr_omega)]; simp only [hQv]; rfl
            rw [hgetP] at hv2
            rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
            have hu_vs : (B_Z.rowSubpathLeft r jHi 2).verts[a + (t.1 + 1)]'(by wr_omega) ∈ D.vs_work := by
              have h1' : Q.verts[a + (t.1 + 1)]'(by wr_omega) = (B_Z.rowSubpathLeft r jHi 2).verts[a + (t.1 + 1)]'(by wr_omega) := by
                simp only [hQv]; rfl
              rw [← h1', ← hSab_vget (t.1 + 1) (by wr_omega)]; exact hSab_vs _ (List.getElem_mem _)
            rw [← hrel_inj (hCi_vs u hu) hu_vs heq, ← (hC_spec (4 + i.1) (by wr_omega) (by wr_omega)).1]; exact hu)
          dsimp only [a₀, a₁]; wr_omega
        · rintro ⟨h1, h2⟩
          exact hQ_ring_edge t.1 ht_S i ht_e0
            ((hsegi.2 (a + t.1) ht_e0).mpr ⟨by dsimp only [a₀] at h1; wr_omega, by dsimp only [a₁] at h2; wr_omega⟩)
    · intro i j hij
      have hij' : i.1 < j.1 := hij
      have hlt : pos ⟨jHi - (2 * (4 + j.1) + 1) + 1, by wr_omega⟩ < pos ⟨jHi - (2 * (4 + i.1) + 1), by wr_omega⟩ :=
        hpos_mono (Fin.mk_lt_mk.mpr (by wr_omega))
      have hoj := hring_ord j
      dsimp only [a₀, a₁]; wr_omega
  exact ⟨hP_in, hSab_f ▸ hP_f, hSab_f ▸ huf_Ωw, hSab_f ▸ huf_ep, hPf_site, hPl_port, hP_inn_av, hP_row, a₀, a₁, horth⟩

/-- Verify the explicit marked exterior rows `rows m := r₀ + (σ + 7) + m.1` of `W`
(Lemma 13.1). -/
public lemma marked_rows_exterior_of_r0 {G : Graph} {σ hW : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} {W : Wall G hW hW}
    (B : Wall G (6 * σ + 21) (6 * σ + 21))
    (r₀ : ℕ) (hr₀_le : r₀ + (6 * σ + 21) ≤ hW)
    (hr₀_sub : ∀ i < 6 * σ + 21, B.rowVerts i ⊆ W.rowVerts (r₀ + i))
    (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = ((B.toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp ℓ h1 h2))
    {hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hG6 : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega))}
    {hAv6 : Rendition.AvoidsCenter R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega))}
    (hsep_e : T.SeparatesCenter (T.fullTrace hR_cyl hGe hAve))
    (hsep_w : T.SeparatesCenter (T.fullTrace hR_cyl hGw hAvw))
    (hlab_6 : ∀ c ∈ T.fullTrace hR_cyl hG6 hAv6, ∃ v, T.map.lab c = some v)
    (h6_in_w : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGw hAvw) z)
    (h6_in_e : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (D : WallSphereData Z B hdisjZ T (T.fullTrace hR_cyl hGe hAve) (T.fullTrace hR_cyl hGw hAvw)) :
    let rows : Fin (3 * σ + 4) → Fin hW := fun m => ⟨r₀ + ((σ + 7) + m.1), by wr_omega⟩
    Function.Injective rows ∧
    ∀ m : Fin (3 * σ + 4),
      ∃ v ∈ D.Ω_work, v ∈ W.rowVerts (rows m).1 ∧
        ∃ c ∈ D.R_sph.cells, ∃ hc : c.face < D.R_sph.map.F,
          D.R_sph.map.toMap.SameFaceSide D.Γ_work_sph D.f_ext ⟨c.face, hc⟩ ∧
          c.IsOrdinary ∧ v ∈ c.ports := by
  let B_Z := B.toDeleteVerts hdisjZ
  let h := 6 * σ + 21
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  let Γ_w := T.fullTrace hR_cyl hGw hAvw
  let rows : Fin (3 * σ + 4) → Fin hW := fun m => ⟨r₀ + ((σ + 7) + m.1), by wr_omega⟩
  refine ⟨fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp only [rows] at this; wr_omega), fun m => ?_⟩
  let r := (σ + 7) + m.1
  have hr1 : σ + 6 < r := by wr_omega
  have hr2 : r < 5 * σ + 14 := by wr_omega
  obtain ⟨Q, hQv, hQin, hQrow, hhit_w, _, hQf_cell, _, hQf_flag, _⟩ :=
    middle_row_hits_tracks hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec hsep_e hsep_w
      hlab_6 h6_in_w h6_in_e hr1 hr2
  -- Take `t_m := min` index in `Q` belonging to `T.trackNodes Γ_w`.
  let Sw : Finset ℕ := (Finset.range Q.verts.length).filter fun t => Q.verts.getD t 0 ∈ T.trackNodes Γ_w
  have hSw_ne : Sw.Nonempty := by
    rcases hhit_w with ⟨t, ht, htr⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by rw [list_getD_eq_getElem' _ _ ht]; exact htr⟩⟩
  let t_m := Sw.min' hSw_ne
  have htm_mem := Finset.mem_filter.mp (Finset.min'_mem Sw hSw_ne)
  have htm_lt : t_m < Q.verts.length := Finset.mem_range.mp htm_mem.1
  have htm_tr : Q.verts[t_m]'htm_lt ∈ T.trackNodes Γ_w := by
    have := htm_mem.2; rwa [list_getD_eq_getElem' _ _ htm_lt] at this
  have htm_min : ∀ j (hj : j < Q.verts.length), j < t_m → Q.verts[j]'hj ∉ T.trackNodes Γ_w := fun j hj hlt htr => by
    have hm : j ∈ Sw := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by rw [list_getD_eq_getElem' _ _ hj]; exact htr⟩
    have := Finset.min'_le Sw j hm; wr_omega
  -- `0 < t_m` because `Q.first ∈ C_{σ+6}` is disjoint from `C_{σ+5} ⊇ T.trackNodes Γ_w`!
  have htm_pos : 0 < t_m := by
    by_contra h0
    have ht0 : t_m = 0 := by wr_omega
    have hQ0 := B_Z.rowSubpathLeft_spec (by wr_omega : 0 < r) (by wr_omega : r + 1 < h)
      (by wr_omega : 2 ≤ 2 * (σ + 6) + 1) (by wr_omega : 2 * (σ + 6) + 1 < 2 * h)
    have hQf : Q.verts[t_m]'htm_lt = B_Z.subdiv.vertMap (gridVertex (2 * h) r (2 * (σ + 6) + 1)) := by
      have hget : Q.verts[t_m]'htm_lt = Q.verts[0]'(by wr_omega) := by congr 1
      rw [hget, ← hQ0.2.1, ← path_verts_getElem_zero' hQ0.1.1]; simp [hQv]; rfl
    have hQf_C6 : Q.verts[t_m]'htm_lt ∈ (B_Z.layerCycle (σ + 6)).verts := by
      rw [hQf, (B_Z.layerCycle_spec hodd (by wr_omega)).2.1]
      left; refine ⟨gridVertex (2 * h) r (2 * (σ + 6) + 1), ?_, rfl⟩
      exact List.mem_map.mpr ⟨_, (mem_elemWallLayerCoords_left (by wr_omega) (by wr_omega) (by wr_omega)).2, rfl⟩
    exact Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * (σ + 6) + 2 < h)
      (by wr_omega : 2 * (σ + 5) + 2 < h) (by wr_omega)) hQf_C6
      ((hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1 ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htm_tr)
  -- Edge `Q.edges[t_m - 1]` connects `Q.verts[t_m - 1]` (on `onDiskSide Γ_w`) to `Q.verts[t_m] ∈ T.trackNodes Γ_w`!
  have he_lt_idx : t_m - 1 < Q.edges.length := by have := hQin.2.2.1; wr_omega
  obtain ⟨he_lt, _, hjoins⟩ := hQin.2.2.2.2 ⟨t_m - 1, he_lt_idx⟩
  simp only [Fin.getElem_fin] at hjoins
  wr_set i_m := Rendition.cellOfEdge hR_cyl he_lt
  have hev := hR_cyl.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR_cyl he_lt)
  have hev1 : (B_Z.compassGraph.edge ⟨Q.edges[t_m - 1]'he_lt_idx, he_lt⟩).1 ∈ R_cyl.cells[i_m].verts := hev.2.1
  have hev2 : (B_Z.compassGraph.edge ⟨Q.edges[t_m - 1]'he_lt_idx, he_lt⟩).2 ∈ R_cyl.cells[i_m].verts := hev.2.2
  rw [list_getD_eq_getElem' _ _ (by wr_omega : t_m - 1 < Q.verts.length),
      show t_m - 1 + 1 = t_m by wr_omega, list_getD_eq_getElem' _ _ htm_lt] at hjoins
  have hprev_cell : Q.verts[t_m - 1]'(by wr_omega) ∈ R_cyl.cells[i_m].verts := by
    rcases hjoins with ⟨g1, _⟩ | ⟨_, g2⟩
    · rw [← g1]; exact hev1
    · rw [← g2]; exact hev2
  have hcur_cell : Q.verts[t_m]'htm_lt ∈ R_cyl.cells[i_m].verts := by
    rcases hjoins with ⟨_, g2⟩ | ⟨g1, _⟩
    · rw [← g2]; exact hev2
    · rw [← g1]; exact hev1
  -- Show `T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) i_m)` via `reach_avoids_track_on_side` on `Q[0 .. t_m - 1]`!
  have hSl := pathSlice_spec hQin (Nat.zero_le (t_m - 1)) (by wr_omega)
  have hnt_w : ∀ x ∈ (pathSlice Q 0 (t_m - 1)).verts, x ∉ T.trackNodes Γ_w := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hget : (pathSlice Q 0 (t_m - 1)).verts[j]'hj = Q.verts[j]'(by wr_omega) := by
      rw [hSl.2.2.2.1 j hj]; congr 1; wr_omega
    rw [hget]
    exact htm_min j (by wr_omega) (by wr_omega)
  have hreach_w : Relation.ReflTransGen (AdjAvoid T Γ_w) Q.first (Q.verts[t_m - 1]'(by wr_omega)) := by
    have hf : (pathSlice Q 0 (t_m - 1)).first = Q.first := by
      rw [hSl.2.2.2.2.2.1, path_verts_getElem_zero' hQin.1]
    exact hf ▸ hSl.2.2.2.2.2.2 ▸ adjAvoid_path_first_last T hSl.1 hnt_w
  have him_disk : T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) i_m) := by
    have hΓw_cyc := T.fullTrace_isCycle hR_cyl hGw hAvw
    have hQf_nt : Q.first ∉ T.trackNodes Γ_w := by
      rw [← path_verts_getElem_zero' hQin.1]; exact htm_min 0 (by wr_omega) htm_pos
    rcases isRendition_vert_covered hR_cyl
        (hQin.2.2.2.1 Q.first (by rw [← path_verts_getElem_zero' hQin.1]; exact List.getElem_mem _)) with
        hnd | ⟨c, hc, hvc⟩
    · obtain ⟨z, hz⟩ := (T.isNode_iff Q.first).mpr hnd
      exact ((reach_avoids_track_on_side hR_cyl hCyl T hΓw_cyc (fun _ => false) hQf_nt hz
        (hQf_flag z hz).symm hreach_w).2.2 i_m hprev_cell).symm
    · rcases List.mem_iff_getElem.mp hc with ⟨i0, hi0, rfl⟩
      have hsame_step : ∀ u v, AdjAvoid T Γ_w u v →
          (∀ c : Fin R_cyl.cells.length, u ∈ R_cyl.cells[c].verts → T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) c)) →
          (∀ c : Fin R_cyl.cells.length, v ∈ R_cyl.cells[c].verts → T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) c)) := by
        intro u v ⟨_, hv_nt, e, hje⟩ hu_side c hvc
        have huc := hR_cyl.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR_cyl e.2)
        have huv_cells : u ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts ∧
            v ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl e.2].verts := by
          rcases hje with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · exact ⟨g1 ▸ huc.2.1, g2 ▸ huc.2.2⟩
          · exact ⟨g2 ▸ huc.2.2, g1 ▸ huc.2.1⟩
        have he_side := hu_side _ huv_cells.1
        by_cases hceq : c = Rendition.cellOfEdge hR_cyl e.2
        · exact hceq ▸ he_side
        · have hv_nd : R_cyl.map.IsNode v := hR_cyl.shared_vert_is_node hceq hvc huv_cells.2
          obtain ⟨z, hz⟩ := (T.isNode_iff v).mpr hv_nd
          have h1 := T.cell_same_side_as_non_track_port hR_cyl hCyl (fun _ => false) hΓw_cyc
            (hR_cyl.node_in_cell_is_port (List.getElem_mem _) huv_cells.2 hv_nd) hv_nt hz
          have h2 := T.cell_same_side_as_non_track_port hR_cyl hCyl (fun _ => false) hΓw_cyc
            (hR_cyl.node_in_cell_is_port (List.getElem_mem _) hvc hv_nd) hv_nt hz
          exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h1.symm he_side)
      have hall : ∀ v, Relation.ReflTransGen (AdjAvoid T Γ_w) Q.first v →
          ∀ c : Fin R_cyl.cells.length, v ∈ R_cyl.cells[c].verts → T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) c) := by
        intro v hr
        induction hr with
        | refl => exact hQf_cell
        | tail _ hstep ih => exact hsame_step _ _ hstep ih
      exact hall _ hreach_w i_m hprev_cell
  -- `Q.verts[t_m]` is a node of `R_cyl.map`, hence a terminal of `R_cyl.cells[i_m]`, and lies in
  -- `D.Ω_work ∩ W.rowVerts (rows m)`!
  have hcur_nd : R_cyl.map.IsNode (Q.verts[t_m]'htm_lt) := by
    rcases htm_tr with ⟨z, _, hz⟩; exact (T.isNode_iff _).mp ⟨z, hz⟩
  have hcur_port : Q.verts[t_m]'htm_lt ∈ R_cyl.cells[i_m].ports :=
    hR_cyl.node_in_cell_is_port (List.getElem_mem _) hcur_cell hcur_nd
  have hcur_comp : Q.verts[t_m]'htm_lt ∈ B_Z.compassVerts := by
    apply B_Z.verts_subset_compassVerts
    rcases hQrow _ (List.getElem_mem htm_lt) with ⟨u, hu, heq⟩ | ⟨u, hu, w, hw, hadj, hm⟩
    · exact Or.inl ⟨u, elemWallRow_subset_verts (by wr_omega) u hu, heq⟩
    · exact Or.inr ⟨u, elemWallRow_subset_verts (by wr_omega) u hu, w, elemWallRow_subset_verts (by wr_omega) w hw, hadj, hm⟩
  obtain ⟨c_ext, hc_ext_mem, hc_ext_f, hc_ext_side, hc_ext_ord, hc_ext_ports⟩ := D.hext_cell_of i_m him_disk
  have hcur_Ω : Q.verts[t_m]'htm_lt ∈ D.Ω_work := by
    rw [D.hΩ_work_T, List.mem_filterMap]
    rcases htm_tr with ⟨z, hz, hzl⟩; exact ⟨z, hz, hzl⟩
  have hcur_Wrow : Q.verts[t_m]'htm_lt ∈ W.rowVerts (rows m).1 := by
    have h1 : Q.verts[t_m]'htm_lt ∈ B_Z.rowVerts r := hQrow _ (List.getElem_mem htm_lt)
    rw [B.toDeleteVerts_rowVerts hdisjZ (by wr_omega : r < 6 * σ + 21)] at h1
    exact hr₀_sub r (by wr_omega) h1
  exact ⟨Q.verts[t_m]'htm_lt, hcur_Ω, hcur_Wrow, c_ext, hc_ext_mem, hc_ext_f, hc_ext_side, hc_ext_ord,
    hc_ext_ports _ hcur_port hcur_comp⟩

public section

end

end MinorDecomp
