module

public import MinorDecomp.Wall.StripCutsCrosscapJePre
import Mathlib.Data.Finset.Card

/-!
# Soundness of Two-Pass Jump Elimination + Pass 3 `compOff` (Crosscap Order)

This file is the crosscap analogue of `flatJumpElim_post` in
`MinorDecomp/Wall/FlatTransAlgoJumpElimMath.lean`: given the outputs of Pass 1 (`flatForestSearch`
on `H₁`), Pass 2 (`flatForestSearch` on `H₂`), and Pass 3 (`compOff` on `H₃`), the resulting
deletion set `Z` (`|Z| < 8p³`) and blocked column set `𝒴` (`|𝒴| < 96p³`) satisfy all
jump-elimination guarantees for `CrosscapOrthTransData`.
-/

namespace MinorDecomp.Wall

open MinorDecomp.Wram

private lemma ccJe_inducedGraph_walk_of_list {G : Graph} (hG : G.IsValid) (M : List ℕ) :
    ∀ (L : List ℕ), L.Nodup → ∀ (hne : L ≠ []),
      (∀ k (hk : k + 1 < L.length), G.adj.Adj (L[k]'(by wr_omega)) (L[k + 1]'hk)) →
      (∀ v ∈ L, v < G.n) → (∀ v ∈ L, M.getD v 0 ≠ 0) →
      ∃ p : (inducedGraph G M).adj.Walk
          (subNewId (markPred M) (L[0]'(List.length_pos_of_ne_nil hne)))
          (subNewId (markPred M) (L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; wr_omega))),
        p.IsPath ∧ p.length + 1 = L.length ∧
        (∀ u ∈ p.support, u < (inducedGraph G M).n ∧ (inducedOrigV G M).getD u 0 ∈ L) ∧
        (∀ u ∈ p.support,
          u ≠ subNewId (markPred M) (L[0]'(List.length_pos_of_ne_nil hne)) →
          u ≠ subNewId (markPred M) (L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; wr_omega)) →
          (inducedOrigV G M).getD u 0 ∈ pathInner L) := by
  intro L
  induction L with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons a t ih =>
    intro hnd _ hadj hlt hM
    have ha_lt : a < G.n := hlt a (List.mem_cons_self ..)
    have ha_m : markPred M a = true := by
      simp only [markPred, decide_eq_true_eq]; exact hM a (List.mem_cons_self ..)
    have ha_id_lt : subNewId (markPred M) a < (inducedGraph G M).n := subNewId_lt ha_lt ha_m
    cases t with
    | nil =>
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp, ?_, ?_⟩
      · intro u hu
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; subst hu
        simp only [List.getElem_cons_zero]
        exact ⟨ha_id_lt, by rw [inducedOrigV, subOrigV_getD_subNewId ha_lt ha_m]; simp⟩
      · intro u hu hne0 _
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
        exact (hne0 hu).elim
    | cons b t' =>
      obtain ⟨hat, ht_nd⟩ := List.nodup_cons.mp hnd
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      obtain ⟨pt, hpt_path, hpt_len, hpt_sup, _⟩ := ih ht_nd ht_ne
        (fun k hk => hadj (k + 1) (by simp only [List.length_cons] at hk ⊢; wr_omega))
        (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
        (fun v hv => hM v (List.mem_cons_of_mem _ hv))
      have hb_lt : b < G.n := hlt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hb_m : markPred M b = true := by
        simp only [markPred, decide_eq_true_eq]; exact hM b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hb_id_lt : subNewId (markPred M) b < (inducedGraph G M).n := subNewId_lt hb_lt hb_m
      have hab_H : (inducedGraph G M).adj.Adj (subNewId (markPred M) a) (subNewId (markPred M) b) := by
        rw [inducedGraph_adj_iff hG M ha_id_lt hb_id_lt, inducedOrigV,
          subOrigV_getD_subNewId ha_lt ha_m, subOrigV_getD_subNewId hb_lt hb_m]
        exact hadj 0 (by simp)
      have hlast_eq : (a :: b :: t')[(a :: b :: t').length - 1]'(by simp) =
          (b :: t')[(b :: t').length - 1]'(by simp) := by
        simp only [List.length_cons, Nat.add_sub_cancel]; rfl
      refine ⟨SimpleGraph.Walk.cons hab_H pt, ?_, ?_, ?_, ?_⟩
      · refine SimpleGraph.Walk.IsPath.cons hpt_path ?_
        intro hmem
        have ha_in_t := (hpt_sup _ hmem).2
        simp only [List.getElem_cons_zero] at ha_in_t
        rw [inducedOrigV, subOrigV_getD_subNewId ha_lt ha_m] at ha_in_t
        exact hat ha_in_t
      · simp only [SimpleGraph.Walk.length_cons, List.length_cons] at hpt_len ⊢; wr_omega
      · intro u hu
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hut
        · exact ⟨ha_id_lt, by simp only [List.getElem_cons_zero]; rw [inducedOrigV, subOrigV_getD_subNewId ha_lt ha_m]; simp⟩
        · exact ⟨(hpt_sup u hut).1, List.mem_cons_of_mem _ (hpt_sup u hut).2⟩
      · intro u hu hne0 hnel
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hut
        · exact (hne0 rfl).elim
        · have hu_lt := (hpt_sup u hut).1
          have hu_in := (hpt_sup u hut).2
          have horig_ne_last : (inducedOrigV G M).getD u 0 ≠ (b :: t')[(b :: t').length - 1]'(by simp) := by
            intro heq
            have hu_eq : u = subNewId (markPred M) ((b :: t')[(b :: t').length - 1]'(by simp)) := by
              rw [← heq, inducedOrigV, subNewId_subOrigV_getD hu_lt]
            exact hnel (hu_eq.trans (by rw [hlast_eq]))
          unfold pathInner; simp only [List.tail_cons]
          have hdrop := List.dropLast_append_getLast ht_ne
          have hgl : (b :: t').getLast ht_ne = (b :: t')[(b :: t').length - 1]'(by simp) :=
            List.getLast_eq_getElem ht_ne
          rw [← hdrop, List.mem_append, List.mem_singleton, hgl] at hu_in
          rcases hu_in with h | h
          · exact h
          · exact (horig_ne_last h).elim

private lemma ccJe_mem_pathInner_of_getElem {L : List ℕ} (hnd : L.Nodup) {k : ℕ}
    (hk0 : 0 < k) (hk1 : k + 1 < L.length) :
    L[k]'(by wr_omega) ∈ pathInner L := by
  cases L with
  | nil => simp at hk1
  | cons a t =>
    simp only [List.length_cons] at hk1
    have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    have hkeq : (a :: t)[k]'(by simp; wr_omega) = t[k - 1]'(by wr_omega) := by
      cases k with | zero => wr_omega | succ j => rfl
    rw [hkeq]; unfold pathInner; simp only [List.tail_cons]
    have hdrop := List.dropLast_append_getLast ht_ne
    have ht_nd := (List.nodup_cons.mp hnd).2
    have hmem : t[k - 1]'(by wr_omega) ∈ t := List.getElem_mem _
    have hne : t[k - 1]'(by wr_omega) ≠ t.getLast ht_ne := by
      rw [List.getLast_eq_getElem]; intro h; have := (ht_nd.getElem_inj_iff).mp h; wr_omega
    have hmem' : t[k - 1]'(by wr_omega) ∈ t.dropLast ++ [t.getLast ht_ne] := hdrop.symm ▸ hmem
    rw [List.mem_append, List.mem_singleton] at hmem'
    rcases hmem' with h | h
    · exact h
    · exact (hne h).elim

private lemma ccJe_liftMask_orig_ne_zero_iff (G : Graph) (M mask : List ℕ)
    {v : ℕ} (hv : v < G.n) :
    (flatLiftMask G.n (inducedOrigV G M) mask).getD v 0 ≠ 0 ↔
      ∃ i < (inducedGraph G M).n, mask.getD i 0 ≠ 0 ∧ (inducedOrigV G M).getD i 0 = v := by
  have hlen : (inducedOrigV G M).length = (inducedGraph G M).n := rfl
  rw [flatLiftMask_getD_ne_zero_iff G.n (inducedOrigV G M) mask
    (fun i hi => (subOrigV_getD_lt_and_pred hi).1) hv, hlen]

public section

/-- Full mathematical soundness of two-pass jump elimination + `compOff` Pass 3 for a
`CrosscapOrthTransData`. -/
theorem ccStripJumpElim_post
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hw : 97 * p ^ 3 ≤ w)
    (M_CI0 : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (next₁ : FlatForestState (inducedGraph S.graph M_CI0) w) (mask₁ : List ℕ)
    (hrep₁ : next₁.Represents (fun i : Fin w => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)))
    (hleaf₁ : ∀ v ∈ next₁.forest.verts, next₁.forest.deg v = 1 ↔
      v ∈ unionFamily (flatConsecutiveFamily (show 2 ≤ w by
        have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
        wr_nlinarith)
        (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i))))
    (hmask₁_len : mask₁.length = (inducedGraph S.graph M_CI0).n)
    (hmask₁_set : markSet mask₁ = (↑(next₁.forest.leaves ∪ next₁.forest.deg3Verts) : Set ℕ))
    (hcut₁_card : (next₁.forest.leaves ∪ next₁.forest.deg3Verts).card < 4 * p ^ 3)
    (hblk₁_card : ((Finset.univ : Finset (Fin w)).filter fun j => next₁.columns.getD j.1 0 ≠ 0).card < 12 * p ^ 3)
    (hhit₁ : ∀ (a b : ℕ) (walk : (inducedGraph S.graph M_CI0).adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < (inducedGraph S.graph M_CI0).n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b →
        v ∉ unionFamily (flatConsecutiveFamily (show 2 ≤ w by
          have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
          wr_nlinarith)
          (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i)))) →
      (∀ v ∈ walk.support, v ∉ next₁.forest.leaves ∪ next₁.forest.deg3Verts) →
      ∀ i j : Fin w,
        D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD a 0) 0 = i.1 + 1 →
        D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD b 0) 0 = j.1 + 1 →
        SeqIndep i j → next₁.columns.getD i.1 0 ≠ 0 ∨ next₁.columns.getD j.1 0 ≠ 0)
    (M_Z₁ : List ℕ) (hM_Z₁ : M_Z₁ = flatLiftMask S.graph.n (inducedOrigV S.graph M_CI0) mask₁)
    (M_2 : List ℕ) (hM_2 : M_2 = flatDiffMask S.graph.n M_CI0 M_Z₁)
    (w_sub : ℕ) (hw_sub_eq : w_sub = flatSurvCount next₁.columns w)
    (f₁ : Fin w_sub → Fin w) (hf₁_mono : StrictMono f₁)
    (hf₁_z : ∀ k, next₁.columns.getD (f₁ k).1 0 = 0)
    (hf₁_map : ∀ (i : Fin w) (k : Fin w_sub),
      (flatSurvColMap w next₁.columns).getD i.1 0 = k.1 + 1 ↔ i = f₁ k)
    (hf₁_surj : ∀ i : Fin w, next₁.columns.getD i.1 0 = 0 → ∃ k, f₁ k = i)
    (next₂ : FlatForestState (inducedGraph S.graph M_2) w_sub) (mask₂ : List ℕ)
    (hrep₂ : next₂.Represents (fun k : Fin w_sub => flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k))))
    (hleaf₂ : ∀ v ∈ next₂.forest.verts, next₂.forest.deg v = 1 ↔
      v ∈ unionFamily (flatConsecutiveFamily (show 2 ≤ w_sub by
        have hsum := flatSurvCount_add_blocked next₁.columns w
        have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
        wr_nlinarith)
        (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))))
    (hmask₂_len : mask₂.length = (inducedGraph S.graph M_2).n)
    (hmask₂_set : markSet mask₂ = (↑(next₂.forest.leaves ∪ next₂.forest.deg3Verts) : Set ℕ))
    (hcut₂_card : (next₂.forest.leaves ∪ next₂.forest.deg3Verts).card < 4 * p ^ 3)
    (hblk₂_card : ((Finset.univ : Finset (Fin w_sub)).filter fun k => next₂.columns.getD k.1 0 ≠ 0).card < 12 * p ^ 3)
    (hhit₂ : ∀ (a b : ℕ) (walk : (inducedGraph S.graph M_2).adj.Walk a b),
      walk.IsPath → 0 < walk.length →
      (∀ v ∈ walk.support, v < (inducedGraph S.graph M_2).n) →
      (∀ v ∈ walk.support, v ≠ a → v ≠ b →
        v ∉ unionFamily (flatConsecutiveFamily (show 2 ≤ w_sub by
          have hsum := flatSurvCount_add_blocked next₁.columns w
          have _hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
          wr_nlinarith)
          (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k))))) →
      (∀ v ∈ walk.support, v ∉ next₂.forest.leaves ∪ next₂.forest.deg3Verts) →
      ∀ k₁ k₂ : Fin w_sub,
        (flatRemapLabels S.graph.n D.ccStripInnerColumnLabels (flatSurvColMap w next₁.columns)).getD
          ((inducedOrigV S.graph M_2).getD a 0) 0 = k₁.1 + 1 →
        (flatRemapLabels S.graph.n D.ccStripInnerColumnLabels (flatSurvColMap w next₁.columns)).getD
          ((inducedOrigV S.graph M_2).getD b 0) 0 = k₂.1 + 1 →
        SeqIndep k₁ k₂ → next₂.columns.getD k₁.1 0 ≠ 0 ∨ next₂.columns.getD k₂.1 0 ≠ 0)
    (M_Z₂ : List ℕ) (hM_Z₂ : M_Z₂ = flatLiftMask S.graph.n (inducedOrigV S.graph M_2) mask₂)
    (M_Z : List ℕ) (hM_Z : M_Z = flatUnionMask S.graph.n M_Z₁ M_Z₂)
    (M_3 : List ℕ) (hM_3 : M_3 = flatDiffMask S.graph.n M_CI0 M_Z)
    (lab3 : List ℕ) (_hlab3_len : lab3.length = (inducedGraph S.graph M_3).n)
    (hlab3_val : ∀ u < (inducedGraph S.graph M_3).n,
      lab3.getD u 0 = D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_3).getD u 0) 0)
    (numComp : ℕ) (L_comp : List ℕ) (N_comp : ℕ → List ℕ)
    (hCO : IsCompOff (inducedGraph S.graph M_3)
      (markSet (flatUnblockedVertMask (inducedGraph S.graph M_3).n lab3 next₁.columns))
      numComp L_comp N_comp)
    (blockedAll : List ℕ)
    (hblockedAll_iff : ∀ i : Fin w, blockedAll.getD i.1 0 ≠ 0 ↔
      next₁.columns.getD i.1 0 ≠ 0 ∨
      (∃ k : Fin w_sub, f₁ k = i ∧ next₂.columns.getD k.1 0 ≠ 0) ∨
      (∃ c < numComp,
        (∃ u < (inducedGraph S.graph M_3).n,
          lab3.getD u 0 ≠ 0 ∧ next₁.columns.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c) ∧
        (∃ x ∈ N_comp c, lab3.getD x 0 = i.1 + 1))) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let 𝒴 : Finset (Fin w) := Finset.univ.filter fun i => blockedAll.getD i.1 0 ≠ 0
    Z.card < 8 * p ^ 3 ∧
    𝒴.card < 96 * p ^ 3 ∧
    (∀ z ∈ Z, z ∈ CI0.verts) ∧
    (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z) ∧
    (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z) ∧
    (∀ (J : List ℕ) (i₁ i₂ : Fin w),
      IsSimplePath S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
      (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ →
      i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) := by
  classical
  intro r0 CI0 Z 𝒴
  let H₁ := inducedGraph S.graph M_CI0
  let H₂ := inducedGraph S.graph M_2
  let H₃ := inducedGraph S.graph M_3
  let X_rem := markSet (flatUnblockedVertMask H₃.n lab3 next₁.columns)
  have hp3_pos : 125 ≤ p ^ 3 := by
    have hp3 : p ^ 3 = p * p * p := by simp [pow_succ]
    wr_nlinarith
  have hw2 : 2 ≤ w := by wr_omega
  have hw_sub2 : 2 ≤ w_sub := by
    have hsum := flatSurvCount_add_blocked next₁.columns w; wr_omega
  let Z₁_orig : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z₁.getD v 0 ≠ 0
  let Z₂_orig : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z₂.getD v 0 ≠ 0
  have hZ₁_sub_img : Z₁_orig ⊆ (next₁.forest.leaves ∪ next₁.forest.deg3Verts).image
      (fun u => (inducedOrigV S.graph M_CI0).getD u 0) := by
    intro v hv; obtain ⟨hvlt, hvM⟩ := Finset.mem_filter.mp hv; rw [Finset.mem_range] at hvlt
    rw [hM_Z₁, ccJe_liftMask_orig_ne_zero_iff S.graph M_CI0 mask₁ hvlt] at hvM
    rcases hvM with ⟨u, hu, hmu, rfl⟩
    have hu_cut : u ∈ next₁.forest.leaves ∪ next₁.forest.deg3Verts := by
      have : u ∈ markSet mask₁ := ⟨hmask₁_len.symm ▸ hu, hmu⟩
      rw [hmask₁_set] at this; exact Finset.mem_coe.mp this
    exact Finset.mem_image.mpr ⟨u, hu_cut, rfl⟩
  have hZ₂_sub_img : Z₂_orig ⊆ (next₂.forest.leaves ∪ next₂.forest.deg3Verts).image
      (fun u => (inducedOrigV S.graph M_2).getD u 0) := by
    intro v hv; obtain ⟨hvlt, hvM⟩ := Finset.mem_filter.mp hv; rw [Finset.mem_range] at hvlt
    rw [hM_Z₂, ccJe_liftMask_orig_ne_zero_iff S.graph M_2 mask₂ hvlt] at hvM
    rcases hvM with ⟨u, hu, hmu, rfl⟩
    have hu_cut : u ∈ next₂.forest.leaves ∪ next₂.forest.deg3Verts := by
      have : u ∈ markSet mask₂ := ⟨hmask₂_len.symm ▸ hu, hmu⟩
      rw [hmask₂_set] at this; exact Finset.mem_coe.mp this
    exact Finset.mem_image.mpr ⟨u, hu_cut, rfl⟩
  have hZ_eq_union : Z = Z₁_orig ∪ Z₂_orig := by
    ext v; simp only [Z, Z₁_orig, Z₂_orig, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hvlt, hvM⟩
      rw [hM_Z, flatUnionMask_getD_ne_zero_iff S.graph.n _ _ hvlt] at hvM
      exact hvM.imp (fun h => ⟨hvlt, h⟩) (fun h => ⟨hvlt, h⟩)
    · rintro (⟨hvlt, h⟩ | ⟨hvlt, h⟩)
      · exact ⟨hvlt, by rw [hM_Z, flatUnionMask_getD_ne_zero_iff S.graph.n _ _ hvlt]; exact Or.inl h⟩
      · exact ⟨hvlt, by rw [hM_Z, flatUnionMask_getD_ne_zero_iff S.graph.n _ _ hvlt]; exact Or.inr h⟩
  have hZ₁_card : Z₁_orig.card < 4 * p ^ 3 :=
    lt_of_le_of_lt ((Finset.card_le_card hZ₁_sub_img).trans Finset.card_image_le) hcut₁_card
  have hZ₂_card : Z₂_orig.card < 4 * p ^ 3 :=
    lt_of_le_of_lt ((Finset.card_le_card hZ₂_sub_img).trans Finset.card_image_le) hcut₂_card
  have hZ_card : Z.card < 8 * p ^ 3 := by
    rw [hZ_eq_union]; have := Finset.card_union_le Z₁_orig Z₂_orig; wr_omega
  have hZ₁_CI0 : ∀ z ∈ Z₁_orig, z ∈ CI0.verts := by
    intro z hz; obtain ⟨hzlt, hzM⟩ := Finset.mem_filter.mp hz; rw [Finset.mem_range] at hzlt
    rw [hM_Z₁, ccJe_liftMask_orig_ne_zero_iff S.graph M_CI0 mask₁ hzlt] at hzM
    rcases hzM with ⟨u, hu, _, rfl⟩
    have hm := (subOrigV_getD_lt_and_pred hu).2
    simp only [markPred, decide_eq_true_eq] at hm
    exact (hM_CI0 _ (subOrigV_getD_lt_and_pred hu).1).mp hm
  have hZ₂_CI0 : ∀ z ∈ Z₂_orig, z ∈ CI0.verts := by
    intro z hz; obtain ⟨hzlt, hzM⟩ := Finset.mem_filter.mp hz; rw [Finset.mem_range] at hzlt
    rw [hM_Z₂, ccJe_liftMask_orig_ne_zero_iff S.graph M_2 mask₂ hzlt] at hzM
    rcases hzM with ⟨u, hu, _, rfl⟩
    have hm : (flatDiffMask S.graph.n M_CI0 M_Z₁).getD ((inducedOrigV S.graph M_2).getD u 0) 0 ≠ 0 := by
      have h := (subOrigV_getD_lt_and_pred hu).2; simp only [markPred, decide_eq_true_eq] at h; exact hM_2 ▸ h
    exact (hM_CI0 _ hzlt).mp ((flatDiffMask_getD_ne_zero_iff S.graph.n _ _ hzlt).mp hm).1
  have hZ_CI0 : ∀ z ∈ Z, z ∈ CI0.verts := by
    intro z hz; rw [hZ_eq_union] at hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hZ₁_CI0 z h
    · exact hZ₂_CI0 z h
  have hpart₁_disj : ∀ i j : Fin w, i ≠ j →
      Disjoint (flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i))
               (flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts j)) := by
    intro i j hne; refine Finset.disjoint_left.mpr fun u hui huj => ?_
    exact (cc_ft_innerHVerts_disj_col D i j hne _ (Finset.mem_filter.mp hui).2).2
      (Finset.mem_filter.mp huj).2
  have hpart₁_sub : ∀ i : Fin w, flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i) ⊆
      unionFamily (flatConsecutiveFamily hw2 (fun j => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts j))) := by
    intro i u hu; rw [flatConsecutiveFamily_union]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩
  have hcol_no_Z₁ : ∀ i : Fin w, next₁.columns.getD i.1 0 = 0 → ∀ v ∈ D.innerHVerts i, v ∉ Z₁_orig := by
    intro i hi0 v hv hvZ₁
    have hdisj := flatForest_cut_disjoint_unblocked next₁ _ _ hrep₁ hpart₁_disj hpart₁_sub hleaf₁ i hi0
    obtain ⟨hvlt, hvM⟩ := Finset.mem_filter.mp hvZ₁; rw [Finset.mem_range] at hvlt
    rw [hM_Z₁, ccJe_liftMask_orig_ne_zero_iff S.graph M_CI0 mask₁ hvlt] at hvM
    rcases hvM with ⟨u, hu, hmu, heq⟩
    have hu_part : u ∈ flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, heq.symm ▸ hv⟩
    have hu_cut : u ∈ next₁.forest.leaves ∪ next₁.forest.deg3Verts := by
      have : u ∈ markSet mask₁ := ⟨hmask₁_len.symm ▸ hu, hmu⟩
      rw [hmask₁_set] at this; exact Finset.mem_coe.mp this
    exact Finset.disjoint_left.mp hdisj hu_part hu_cut
  have hpart₂_disj : ∀ k₁ k₂ : Fin w_sub, k₁ ≠ k₂ →
      Disjoint (flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k₁)))
               (flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k₂))) := by
    intro k₁ k₂ hne; refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    exact (cc_ft_innerHVerts_disj_col D (f₁ k₁) (f₁ k₂) (fun h => hne (hf₁_mono.injective h)) _
      (Finset.mem_filter.mp hu1).2).2 (Finset.mem_filter.mp hu2).2
  have hpart₂_sub : ∀ k : Fin w_sub, flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k)) ⊆
      unionFamily (flatConsecutiveFamily hw_sub2 (fun j => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ j)))) := by
    intro k u hu; rw [flatConsecutiveFamily_union]; exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩
  have hcol_no_Z₂ : ∀ k : Fin w_sub, next₂.columns.getD k.1 0 = 0 →
      ∀ v ∈ D.innerHVerts (f₁ k), v ∉ Z₂_orig := by
    intro k hk0 v hv hvZ₂
    have hdisj := flatForest_cut_disjoint_unblocked next₂ _ _ hrep₂ hpart₂_disj hpart₂_sub hleaf₂ k hk0
    obtain ⟨hvlt, hvM⟩ := Finset.mem_filter.mp hvZ₂; rw [Finset.mem_range] at hvlt
    rw [hM_Z₂, ccJe_liftMask_orig_ne_zero_iff S.graph M_2 mask₂ hvlt] at hvM
    rcases hvM with ⟨u, hu, hmu, heq⟩
    have hu_part : u ∈ flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, heq.symm ▸ hv⟩
    have hu_cut : u ∈ next₂.forest.leaves ∪ next₂.forest.deg3Verts := by
      have : u ∈ markSet mask₂ := ⟨hmask₂_len.symm ▸ hu, hmu⟩
      rw [hmask₂_set] at this; exact Finset.mem_coe.mp this
    exact Finset.disjoint_left.mp hdisj hu_part hu_cut
  have hH_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z := by
    intro i hi v hv hvZ
    have hnot : ¬ blockedAll.getD i.1 0 ≠ 0 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hblockedAll_iff i] at hnot; push Not at hnot
    obtain ⟨hi1, hi2, _⟩ := hnot
    obtain ⟨k, rfl⟩ := hf₁_surj i hi1
    have hk2 : next₂.columns.getD k.1 0 = 0 := hi2 k rfl
    rw [hZ_eq_union] at hvZ
    rcases Finset.mem_union.mp hvZ with hv1 | hv2
    · exact hcol_no_Z₁ (f₁ k) hi1 v hv hv1
    · exact hcol_no_Z₂ k hk2 v hv hv2
  have hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z := by
    intro i hi v hv hvZ
    rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
    have hvCI := hZ_CI0 _ hvZ
    have h1 : D.xLo i r0 ≤ idx := by
      by_contra hlt; exact D.hxy_not_inner i r0 idx hidx (Or.inl (by wr_omega)) hvCI
    have h2 : idx ≤ D.yHi i r0 := by
      by_contra hgt; exact D.hxy_not_inner i r0 idx hidx (Or.inr (by wr_omega)) hvCI
    exact hH_noZ i hi _ (Or.inl ((pathSlice_verts_mem _ _ _).mpr ⟨idx, h1, h2, hidx, rfl⟩)) hvZ
  have hM_3_iff : ∀ v < S.graph.n, M_3.getD v 0 ≠ 0 ↔ v ∈ CI0.verts ∧ v ∉ Z := by
    intro v hv
    rw [hM_3, flatDiffMask_getD_ne_zero_iff S.graph.n _ _ hv, hM_CI0 v hv]
    simp only [Z, Finset.mem_filter, Finset.mem_range, hv, true_and, ne_eq, not_not]; rfl
  have hM_2_iff : ∀ v < S.graph.n, M_2.getD v 0 ≠ 0 ↔ v ∈ CI0.verts ∧ v ∉ Z₁_orig := by
    intro v hv
    rw [hM_2, flatDiffMask_getD_ne_zero_iff S.graph.n _ _ hv, hM_CI0 v hv]
    simp only [Z₁_orig, Finset.mem_filter, Finset.mem_range, hv, true_and, ne_eq, not_not]; rfl
  let 𝒴₁ : Finset (Fin w) := Finset.univ.filter fun i => next₁.columns.getD i.1 0 ≠ 0
  let 𝒴₂ : Finset (Fin w) := (Finset.univ.filter fun k : Fin w_sub => next₂.columns.getD k.1 0 ≠ 0).image f₁
  let HitComps : Finset ℕ := (Finset.range numComp).filter fun c =>
    ∃ u < H₃.n, lab3.getD u 0 ≠ 0 ∧ next₁.columns.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c
  let colOfComp (c : ℕ) : Finset (Fin w) := Finset.univ.filter fun i =>
    i ∉ 𝒴₁ ∧ i ∉ 𝒴₂ ∧ ∃ x ∈ N_comp c, lab3.getD x 0 = i.1 + 1
  have hcolOfComp_le2 : ∀ c < numComp, (colOfComp c).card ≤ 2 := by
    intro c hc; by_contra hgt
    obtain ⟨j₁, hj1, j₂, hj2, j₃, hj3, hne12, hne13, hne23⟩ :=
      Finset.two_lt_card.mp (show 2 < (colOfComp c).card by wr_omega)
    have hmem_info : ∀ j ∈ colOfComp c,
        ∃ (k : Fin w_sub) (x u : ℕ), f₁ k = j ∧ next₂.columns.getD k.1 0 = 0 ∧
          x < H₃.n ∧ x ∈ X_rem ∧ lab3.getD x 0 = j.1 + 1 ∧
          u < H₃.n ∧ u ∉ X_rem ∧ L_comp.getD u 0 = c ∧ H₃.adj.Adj u x := by
      intro j hj
      obtain ⟨hj1', hj2', x, hxN, hxlab⟩ := (Finset.mem_filter.mp hj).2
      have hj1_z : next₁.columns.getD j.1 0 = 0 := by
        by_contra hne; exact hj1' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      obtain ⟨k, rfl⟩ := hf₁_surj j hj1_z
      have hk2_z : next₂.columns.getD k.1 0 = 0 := by
        by_contra hne; exact hj2' (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
      obtain ⟨hxlt, hxX, u, hult, huX, huL, hadj⟩ := ((hCO.2.2.2.2.2.2.2 c hc).2 x).mp hxN
      exact ⟨k, x, u, rfl, hk2_z, hxlt, hxX, hxlab, hult, huX, huL, hadj⟩
    obtain ⟨k₁, x₁, u₁, rfl, hk1z, hx1_lt, hx1X, hx1lab, hu1_lt, hu1X, hu1L, hadj1⟩ := hmem_info _ hj1
    obtain ⟨k₂, x₂, u₂, rfl, hk2z, hx2_lt, hx2X, hx2lab, hu2_lt, hu2X, hu2L, hadj2⟩ := hmem_info _ hj2
    obtain ⟨k₃, x₃, u₃, rfl, hk3z, hx3_lt, hx3X, hx3lab, hu3_lt, hu3X, hu3L, hadj3⟩ := hmem_info _ hj3
    have hkne12 : k₁.1 ≠ k₂.1 := fun h => hne12 (by rw [Fin.ext h])
    have hkne13 : k₁.1 ≠ k₃.1 := fun h => hne13 (by rw [Fin.ext h])
    have hkne23 : k₂.1 ≠ k₃.1 := fun h => hne23 (by rw [Fin.ext h])
    have hind_ex : ∃ (ka kb : Fin w_sub) (xa xb ua ub : ℕ),
        SeqIndep ka kb ∧
        next₂.columns.getD ka.1 0 = 0 ∧ next₂.columns.getD kb.1 0 = 0 ∧
        xa < H₃.n ∧ lab3.getD xa 0 = (f₁ ka).1 + 1 ∧
        xb < H₃.n ∧ lab3.getD xb 0 = (f₁ kb).1 + 1 ∧
        ua < H₃.n ∧ ua ∉ X_rem ∧ L_comp.getD ua 0 = c ∧ H₃.adj.Adj ua xa ∧
        ub < H₃.n ∧ ub ∉ X_rem ∧ L_comp.getD ub 0 = c ∧ H₃.adj.Adj ub xb := by
      by_cases h12 : SeqIndep k₁ k₂
      · exact ⟨k₁, k₂, x₁, x₂, u₁, u₂, h12, hk1z, hk2z, hx1_lt, hx1lab, hx2_lt, hx2lab,
          hu1_lt, hu1X, hu1L, hadj1, hu2_lt, hu2X, hu2L, hadj2⟩
      · by_cases h13 : SeqIndep k₁ k₃
        · exact ⟨k₁, k₃, x₁, x₃, u₁, u₃, h13, hk1z, hk3z, hx1_lt, hx1lab, hx3_lt, hx3lab,
            hu1_lt, hu1X, hu1L, hadj1, hu3_lt, hu3X, hu3L, hadj3⟩
        · have h23 : SeqIndep k₂ k₃ := by unfold SeqIndep at h12 h13 ⊢; wr_omega
          exact ⟨k₂, k₃, x₂, x₃, u₂, u₃, h23, hk2z, hk3z, hx2_lt, hx2lab, hx3_lt, hx3lab,
            hu2_lt, hu2X, hu2L, hadj2, hu3_lt, hu3X, hu3L, hadj3⟩
    obtain ⟨ka, kb, xa, xb, ua, ub, hind, hkaz, hkbz, hxa_lt, hxalab, hxb_lt, hxblab,
      hua_lt, huaX, huaL, hadja, hub_lt, hubX, hubL, hadjb⟩ := hind_ex
    obtain ⟨w_mid⟩ := (hCO.2.2.2.2.1 ua hua_lt huaX ub hub_lt hubX).mp (huaL.trans hubL.symm)
    have h3to2_lt : ∀ v < H₃.n, subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0) < H₂.n := by
      intro v hv; obtain ⟨hvlt, hvm3⟩ := subOrigV_getD_lt_and_pred hv
      simp only [markPred, decide_eq_true_eq] at hvm3
      obtain ⟨hvCI, hvZ⟩ := (hM_3_iff _ hvlt).mp hvm3
      have hvm2 : markPred M_2 ((inducedOrigV S.graph M_3).getD v 0) = true := by
        simp only [markPred, decide_eq_true_eq]
        exact (hM_2_iff _ hvlt).mpr ⟨hvCI, fun h => hvZ (hZ_eq_union ▸ Finset.mem_union_left _ h)⟩
      exact subNewId_lt hvlt hvm2
    have h3to2_orig : ∀ v < H₃.n,
        (inducedOrigV S.graph M_2).getD (subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0)) 0 =
          (inducedOrigV S.graph M_3).getD v 0 := by
      intro v hv; obtain ⟨hvlt, hvm3⟩ := subOrigV_getD_lt_and_pred hv
      simp only [markPred, decide_eq_true_eq] at hvm3
      obtain ⟨hvCI, hvZ⟩ := (hM_3_iff _ hvlt).mp hvm3
      have hvm2 : markPred M_2 ((inducedOrigV S.graph M_3).getD v 0) = true := by
        simp only [markPred, decide_eq_true_eq]
        exact (hM_2_iff _ hvlt).mpr ⟨hvCI, fun h => hvZ (hZ_eq_union ▸ Finset.mem_union_left _ h)⟩
      exact subOrigV_getD_subNewId hvlt hvm2
    have h3to2_adj : ∀ {u v : ℕ}, u < H₃.n → v < H₃.n → H₃.adj.Adj u v →
        H₂.adj.Adj (subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD u 0))
                   (subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0)) := by
      intro u v hu hv hadj
      rw [inducedGraph_adj_iff hS.1 M_2 (h3to2_lt u hu) (h3to2_lt v hv), h3to2_orig u hu, h3to2_orig v hv]
      exact (inducedGraph_adj_iff hS.1 M_3 hu hv).mp hadj
    have h3to2_noZ₂ : ∀ v < H₃.n,
        subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0) ∉
          next₂.forest.leaves ∪ next₂.forest.deg3Verts := by
      intro v hv hcut; obtain ⟨hvlt, hvm3⟩ := subOrigV_getD_lt_and_pred hv
      simp only [markPred, decide_eq_true_eq] at hvm3
      have hvZ := ((hM_3_iff _ hvlt).mp hvm3).2
      have hmem_m : subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0) ∈ markSet mask₂ := by
        rw [hmask₂_set]; exact Finset.mem_coe.mpr hcut
      have hvZ₂ : (inducedOrigV S.graph M_3).getD v 0 ∈ Z₂_orig := by
        have hvlt' : (inducedOrigV S.graph M_3).getD v 0 < S.graph.n := hvlt
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvlt', ?_⟩
        rw [hM_Z₂, ccJe_liftMask_orig_ne_zero_iff S.graph M_2 mask₂ hvlt']
        exact ⟨_, h3to2_lt v hv, hmem_m.2, h3to2_orig v hv⟩
      exact hvZ (hZ_eq_union ▸ Finset.mem_union_right _ hvZ₂)
    have h3to2_noFam : ∀ v < H₃.n, v ∉ X_rem →
        subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0) ∉
          unionFamily (flatConsecutiveFamily hw_sub2 (fun k => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))) := by
      intro v hv hvX hfam
      rw [flatConsecutiveFamily_union] at hfam
      rcases Finset.mem_biUnion.mp hfam with ⟨k, _, hvk⟩
      have hv_col : (inducedOrigV S.graph M_3).getD v 0 ∈ D.innerHVerts (f₁ k) := by
        have h := (Finset.mem_filter.mp hvk).2; rwa [h3to2_orig v hv] at h
      have hvlt := (subOrigV_getD_lt_and_pred hv).1
      have hlab_v : lab3.getD v 0 = (f₁ k).1 + 1 := by
        rw [hlab3_val v hv]; exact (D.ccStripInnerColumnLabels_eq_iff (f₁ k) hvlt).mpr hv_col
      apply hvX
      refine ⟨by rw [flatUnblockedVertMask_length]; exact hv, ?_⟩
      rw [flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns hv, hlab_v]
      exact ⟨by wr_omega, by simpa using hf₁_z k⟩
    let phi : ℕ → ℕ := fun v => subNewId (markPred M_2) ((inducedOrigV S.graph M_3).getD v 0)
    have hmid_walk : ∀ {p₁ p₂ : {v : ℕ // v < H₃.n ∧ v ∉ X_rem}}
        (w₀ : (H₃.adj.induce {v : ℕ | v < H₃.n ∧ v ∉ X_rem}).Walk p₁ p₂),
        ∃ w₂ : H₂.adj.Walk (phi p₁.1) (phi p₂.1),
          ∀ z ∈ w₂.support, ∃ v < H₃.n, v ∉ X_rem ∧ z = phi v := by
      intro p₁ p₂ w₀
      induction w₀ with
      | @nil a =>
        exact ⟨SimpleGraph.Walk.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact ⟨a.1, a.2.1, a.2.2, hz⟩⟩
      | @cons a b d hab _ ih =>
        obtain ⟨w₂, hw₂⟩ := ih
        refine ⟨SimpleGraph.Walk.cons (h3to2_adj a.2.1 b.2.1 hab) w₂, fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨a.1, a.2.1, a.2.2, rfl⟩
        · exact hw₂ z hz
    obtain ⟨w₂_mid, hw₂_mid⟩ := hmid_walk w_mid
    let w₂_full : H₂.adj.Walk (phi xa) (phi xb) :=
      SimpleGraph.Walk.cons (h3to2_adj hxa_lt hua_lt hadja.symm)
        (w₂_mid.append (SimpleGraph.Walk.cons (h3to2_adj hub_lt hxb_lt hadjb) SimpleGraph.Walk.nil))
    let p₂ := w₂_full.toPath
    have hphi_ne : phi xa ≠ phi xb := by
      intro heq
      have hox := congrArg (fun z => (inducedOrigV S.graph M_2).getD z 0) heq
      rw [h3to2_orig xa hxa_lt, h3to2_orig xb hxb_lt] at hox
      have hlab_eq : lab3.getD xa 0 = lab3.getD xb 0 := by rw [hlab3_val xa hxa_lt, hlab3_val xb hxb_lt, hox]
      rw [hxalab, hxblab] at hlab_eq
      have hkeq := hf₁_mono.injective (Fin.ext (by wr_omega : (f₁ ka).1 = (f₁ kb).1))
      unfold SeqIndep at hind; rw [hkeq] at hind; wr_omega
    have hp₂_pos : 0 < p₂.1.length := by
      by_contra h0
      have hlen0 : p₂.1.length = 0 := by wr_omega
      exact hphi_ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
    have hp₂_sub : ∀ z ∈ p₂.1.support, z ∈ w₂_full.support :=
      fun z hz => SimpleGraph.Walk.support_toPath_subset_support w₂_full hz
    have hw₂_full_sup : ∀ z ∈ w₂_full.support, z = phi xa ∨ z = phi xb ∨ ∃ v < H₃.n, v ∉ X_rem ∧ z = phi v := by
      intro z hz; simp only [w₂_full, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl rfl
      · rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with hmid | hend
        · exact Or.inr (Or.inr (hw₂_mid z hmid))
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hend
          exact Or.inr (Or.inl hend)
    have hhit := hhit₂ (phi xa) (phi xb) p₂.1 p₂.2 hp₂_pos
      (fun z hz => by
        rcases hw₂_full_sup z (hp₂_sub z hz) with rfl | rfl | ⟨v, hv, _, rfl⟩
        · exact h3to2_lt xa hxa_lt
        · exact h3to2_lt xb hxb_lt
        · exact h3to2_lt v hv)
      (fun z hz hza hzb => by
        rcases hw₂_full_sup z (hp₂_sub z hz) with h | h | ⟨v, hv, hvX, rfl⟩
        · exact (hza h).elim
        · exact (hzb h).elim
        · exact h3to2_noFam v hv hvX)
      (fun z hz => by
        rcases hw₂_full_sup z (hp₂_sub z hz) with rfl | rfl | ⟨v, hv, _, rfl⟩
        · exact h3to2_noZ₂ xa hxa_lt
        · exact h3to2_noZ₂ xb hxb_lt
        · exact h3to2_noZ₂ v hv)
      ka kb
      (by
        have hlt_a : (inducedOrigV S.graph M_3).getD xa 0 < S.graph.n := (subOrigV_getD_lt_and_pred hxa_lt).1
        rw [h3to2_orig xa hxa_lt, flatRemapLabels_getD _ _ _ hlt_a]
        have h1 : D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_3).getD xa 0) 0 = (f₁ ka).1 + 1 := by
          rw [← hlab3_val xa hxa_lt]; exact hxalab
        dsimp only; rw [h1]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact (hf₁_map (f₁ ka) ka).mpr rfl)
      (by
        have hlt_b : (inducedOrigV S.graph M_3).getD xb 0 < S.graph.n := (subOrigV_getD_lt_and_pred hxb_lt).1
        rw [h3to2_orig xb hxb_lt, flatRemapLabels_getD _ _ _ hlt_b]
        have h1 : D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_3).getD xb 0) 0 = (f₁ kb).1 + 1 := by
          rw [← hlab3_val xb hxb_lt]; exact hxblab
        dsimp only; rw [h1]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact (hf₁_map (f₁ kb) kb).mpr rfl)
      hind
    rcases hhit with h | h
    · exact h hkaz
    · exact h hkbz
  let compOf : ℕ → ℕ := fun v => L_comp.getD (subNewId (markPred M_3) v) 0
  have hHitComps_sub : HitComps ⊆ 𝒴₁.biUnion fun i => (D.ccStripInnerColumnVerts i \ Z).image compOf := by
    intro c hc
    obtain ⟨_, u, hu_lt, hlab_ne, hblk_ne, huL⟩ := Finset.mem_filter.mp hc
    have hvlt := (subOrigV_getD_lt_and_pred hu_lt).1
    have hlab_le : lab3.getD u 0 ≤ w := by
      rw [hlab3_val u hu_lt]; exact D.ccStripInnerColumnLabels_le hvlt
    let i : Fin w := ⟨lab3.getD u 0 - 1, by wr_omega⟩
    have hi_Y1 : i ∈ 𝒴₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk_ne⟩
    refine Finset.mem_biUnion.mpr ⟨i, hi_Y1, Finset.mem_image.mpr ⟨(inducedOrigV S.graph M_3).getD u 0, ?_, ?_⟩⟩
    · refine Finset.mem_sdiff.mpr ⟨(D.mem_ccStripInnerColumnVerts i _).mpr ⟨hvlt, ?_⟩, ?_⟩
      · have hlv := hlab3_val u hu_lt
        exact (D.ccStripInnerColumnLabels_eq_iff i hvlt).mp
          (by change D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_3).getD u 0) 0 = i.1 + 1; rw [← hlv]; dsimp [i]; wr_omega)
      · have hvm3 := (subOrigV_getD_lt_and_pred hu_lt).2
        simp only [markPred, decide_eq_true_eq] at hvm3
        exact ((hM_3_iff _ hvlt).mp hvm3).2
    · dsimp only [compOf]; rw [inducedOrigV, subNewId_subOrigV_getD hu_lt, huL]
  have hHitComps_card : HitComps.card ≤ 𝒴₁.card + 3 * Z.card := by
    have h1 := (Finset.card_le_card hHitComps_sub).trans Finset.card_biUnion_le
    have h2 : ∑ i ∈ 𝒴₁, ((D.ccStripInnerColumnVerts i \ Z).image compOf).card ≤
        ∑ i ∈ 𝒴₁, (1 + 3 * (D.ccStripInnerColumnVerts i ∩ Z).card) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi1 : next₁.columns.getD i.1 0 ≠ 0 := (Finset.mem_filter.mp hi).2
      refine ccStripInnerHVerts_minus_Z_comp_bound D i Z compOf fun u v hu hv huZ hvZ hadj => ?_
      have huCI := cc_ft_innerHVerts_sub_CI0 D i u hu
      have hvCI := cc_ft_innerHVerts_sub_CI0 D i v hv
      have hu_lt : u < S.graph.n := by
        obtain ⟨_, e, he, hj⟩ := hadj; have := hS.1 e he; rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
      have hv_lt : v < S.graph.n := by
        obtain ⟨_, e, he, hj⟩ := hadj; have := hS.1 e he; rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
      have hum : markPred M_3 u = true := by
        simp only [markPred, decide_eq_true_eq]; exact (hM_3_iff u hu_lt).mpr ⟨huCI, huZ⟩
      have hvm : markPred M_3 v = true := by
        simp only [markPred, decide_eq_true_eq]; exact (hM_3_iff v hv_lt).mpr ⟨hvCI, hvZ⟩
      have hu'_lt : subNewId (markPred M_3) u < H₃.n := subNewId_lt hu_lt hum
      have hv'_lt : subNewId (markPred M_3) v < H₃.n := subNewId_lt hv_lt hvm
      have hu'_out : subNewId (markPred M_3) u ∉ X_rem := by
        intro hmem
        have hnz := (flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns hu'_lt).mp hmem.2
        have hlu : lab3.getD (subNewId (markPred M_3) u) 0 = i.1 + 1 := by
          rw [hlab3_val _ hu'_lt, inducedOrigV, subOrigV_getD_subNewId hu_lt hum]
          exact (D.ccStripInnerColumnLabels_eq_iff i hu_lt).mpr hu
        rw [hlu] at hnz; simp only [Nat.add_sub_cancel] at hnz; exact hi1 hnz.2
      have hv'_out : subNewId (markPred M_3) v ∉ X_rem := by
        intro hmem
        have hnz := (flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns hv'_lt).mp hmem.2
        have hlv : lab3.getD (subNewId (markPred M_3) v) 0 = i.1 + 1 := by
          rw [hlab3_val _ hv'_lt, inducedOrigV, subOrigV_getD_subNewId hv_lt hvm]
          exact (D.ccStripInnerColumnLabels_eq_iff i hv_lt).mpr hv
        rw [hlv] at hnz; simp only [Nat.add_sub_cancel] at hnz; exact hi1 hnz.2
      have hadj' : H₃.adj.Adj (subNewId (markPred M_3) u) (subNewId (markPred M_3) v) := by
        rw [inducedGraph_adj_iff hS.1 M_3 hu'_lt hv'_lt, inducedOrigV,
          subOrigV_getD_subNewId hu_lt hum, subOrigV_getD_subNewId hv_lt hvm]; exact hadj
      exact (hCO.2.2.2.2.1 _ hu'_lt hu'_out _ hv'_lt hv'_out).mpr (SimpleGraph.Adj.reachable hadj')
    have hdisj_Z : (𝒴₁ : Set (Fin w)).PairwiseDisjoint fun i => D.ccStripInnerColumnVerts i ∩ Z := by
      intro i _ j _ hne
      exact (D.ccStripInnerColumnVerts_disjoint i j hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hsum_Z : ∑ i ∈ 𝒴₁, (D.ccStripInnerColumnVerts i ∩ Z).card ≤ Z.card := by
      rw [← Finset.card_biUnion hdisj_Z]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    have hsum_split : ∑ i ∈ 𝒴₁, (1 + 3 * (D.ccStripInnerColumnVerts i ∩ Z).card) =
        𝒴₁.card + 3 * ∑ i ∈ 𝒴₁, (D.ccStripInnerColumnVerts i ∩ Z).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum]
    wr_omega
  have h𝒴_sub : 𝒴 ⊆ 𝒴₁ ∪ 𝒴₂ ∪ HitComps.biUnion colOfComp := by
    intro i hi; have hne := (Finset.mem_filter.mp hi).2; rw [hblockedAll_iff i] at hne
    by_cases h1 : i ∈ 𝒴₁
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · by_cases h2 : i ∈ 𝒴₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · rcases hne with h1' | ⟨k, rfl, hk2⟩ | ⟨c, hc, hhit_c, x, hxN, hxlab⟩
        · exact (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩)).elim
        · exact (h2 (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩, rfl⟩)).elim
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hhit_c⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, x, hxN, hxlab⟩
  have h𝒴_card : 𝒴.card < 96 * p ^ 3 := by
    have h1 := Finset.card_le_card h𝒴_sub
    have h2 := Finset.card_union_le (𝒴₁ ∪ 𝒴₂) (HitComps.biUnion colOfComp)
    have h3 := Finset.card_union_le 𝒴₁ 𝒴₂
    have h4 : (HitComps.biUnion colOfComp).card ≤ 2 * HitComps.card := by
      calc (HitComps.biUnion colOfComp).card
          ≤ ∑ c ∈ HitComps, (colOfComp c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ HitComps, 2 := Finset.sum_le_sum fun c hc =>
            hcolOfComp_le2 c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
        _ = 2 * HitComps.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hY2_card : 𝒴₂.card < 12 * p ^ 3 := lt_of_le_of_lt Finset.card_image_le hblk₂_card
    have hY1_card : 𝒴₁.card < 12 * p ^ 3 := hblk₁_card
    wr_omega
  have hno_jumps : ∀ (J : List ℕ) (i₁ i₂ : Fin w),
      IsSimplePath S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
      (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ → i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴 := by
    have hstep_pass3 : ∀ (J : List ℕ) (i₁ i₂ : Fin w),
        IsSimplePath S.graph.adj J → 2 ≤ J.length →
        (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
        (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
        (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
        (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
        next₁.columns.getD i₁.1 0 ≠ 0 → i₂ ∈ 𝒴 := by
      intro J i₁ i₂ hJp hJlen hJCI hJin ⟨u, hu, hJhd⟩ ⟨v, hv, hJtl⟩ hi1_blk
      by_cases hi2_blk : next₁.columns.getD i₂.1 0 ≠ 0
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockedAll_iff i₂).mpr (Or.inl hi2_blk)⟩
      · push Not at hi2_blk
        have hJlt : ∀ x ∈ J, x < S.graph.n := fun x hx => by
          rcases (hJCI x hx).1 with hI | hC
          · exact (T.inner_outer_partition hR hCyl arcChoice
              (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)).1.1 x hI
          · exact (hN.grounded r0).1.2.2.2.2.1 x hC
        have hJM3 : ∀ x ∈ J, M_3.getD x 0 ≠ 0 := fun x hx => (hM_3_iff x (hJlt x hx)).mpr (hJCI x hx)
        have hpos : 0 < J.length := by wr_omega
        have h0eq : J[0]'hpos = u := by
          rw [List.head?_eq_some_head hJp.1, List.head_eq_getElem_zero] at hJhd; exact Option.some.inj hJhd
        have hleq : J[J.length - 1]'(by wr_omega) = v := by
          rw [List.getLast?_eq_getLast_of_ne_nil hJp.1, List.getLast_eq_getElem] at hJtl; exact Option.some.inj hJtl
        have hidx_lt : ∀ k (hk : k < J.length), subNewId (markPred M_3) (J[k]'hk) < H₃.n := fun k hk =>
          subNewId_lt (hJlt _ (List.getElem_mem hk))
            (by simp only [markPred, decide_eq_true_eq]; exact hJM3 _ (List.getElem_mem hk))
        have hidx_orig : ∀ k (hk : k < J.length),
            (inducedOrigV S.graph M_3).getD (subNewId (markPred M_3) (J[k]'hk)) 0 = J[k]'hk := fun k hk =>
          subOrigV_getD_subNewId (hJlt _ (List.getElem_mem hk))
            (by simp only [markPred, decide_eq_true_eq]; exact hJM3 _ (List.getElem_mem hk))
        have hpref_out : ∀ k (hk : k < J.length - 1),
            subNewId (markPred M_3) (J[k]'(by wr_omega)) ∉ X_rem := by
          intro k hk hmem
          have hk' : k < J.length := by wr_omega
          have hnz := (flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns (hidx_lt k hk')).mp hmem.2
          rw [hlab3_val _ (hidx_lt k hk'), hidx_orig k hk'] at hnz
          by_cases hk0 : k = 0
          · subst hk0
            rw [h0eq, (D.ccStripInnerColumnLabels_eq_iff i₁ (hJlt _ (h0eq ▸ List.getElem_mem hpos))).mpr hu] at hnz
            simp only [Nat.add_sub_cancel] at hnz; exact hi1_blk hnz.2
          · have hlt_w := D.ccStripInnerColumnLabels_le (hJlt _ (List.getElem_mem hk'))
            let j : Fin w := ⟨D.ccStripInnerColumnLabels.getD (J[k]'hk') 0 - 1, by wr_omega⟩
            have hj_mem : J[k]'hk' ∈ D.innerHVerts j :=
              (D.ccStripInnerColumnLabels_eq_iff j (hJlt _ (List.getElem_mem hk'))).mp (by dsimp [j]; wr_omega)
            exact hJin _ (ccJe_mem_pathInner_of_getElem hJp.2.1 (by wr_omega) (by wr_omega)) j hj_mem
        have hcomp_same : ∀ k (hk : k < J.length - 1),
            L_comp.getD (subNewId (markPred M_3) (J[k]'(by wr_omega))) 0 =
              L_comp.getD (subNewId (markPred M_3) (J[0]'hpos)) 0 := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            have hadj_H3 : H₃.adj.Adj (subNewId (markPred M_3) (J[k]'(by wr_omega)))
                (subNewId (markPred M_3) (J[k + 1]'(by wr_omega))) := by
              rw [inducedGraph_adj_iff hS.1 M_3 (hidx_lt k (by wr_omega)) (hidx_lt (k + 1) (by wr_omega)),
                hidx_orig k (by wr_omega), hidx_orig (k + 1) (by wr_omega)]
              exact hJp.2.2 k (by wr_omega)
            have heq := (hCO.2.2.2.2.1 _ (hidx_lt k (by wr_omega)) (hpref_out k (by wr_omega))
              _ (hidx_lt (k + 1) (by wr_omega)) (hpref_out (k + 1) hk)).mpr (SimpleGraph.Adj.reachable hadj_H3)
            exact heq.symm.trans (ih (by wr_omega))
        let u' := subNewId (markPred M_3) (J[0]'hpos)
        let w' := subNewId (markPred M_3) (J[J.length - 2]'(by wr_omega))
        let v' := subNewId (markPred M_3) (J[J.length - 1]'(by wr_omega))
        let c := L_comp.getD u' 0
        have hc_lt : c < numComp := hCO.2.2.2.1 u' (hidx_lt 0 hpos) (hpref_out 0 (by wr_omega))
        have hu'_lab : lab3.getD u' 0 = i₁.1 + 1 := by
          rw [hlab3_val u' (hidx_lt 0 hpos), hidx_orig 0 hpos, h0eq]
          exact (D.ccStripInnerColumnLabels_eq_iff i₁ (hJlt u (h0eq ▸ List.getElem_mem hpos))).mpr hu
        have hv'_lab : lab3.getD v' 0 = i₂.1 + 1 := by
          rw [hlab3_val v' (hidx_lt (J.length - 1) (by wr_omega)), hidx_orig (J.length - 1) (by wr_omega), hleq]
          exact (D.ccStripInnerColumnLabels_eq_iff i₂ (hJlt v (hleq ▸ List.getElem_mem _))).mpr hv
        have hv'_X : v' ∈ X_rem := by
          refine ⟨by rw [flatUnblockedVertMask_length]; exact hidx_lt (J.length - 1) (by wr_omega), ?_⟩
          rw [flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 next₁.columns (hidx_lt (J.length - 1) (by wr_omega)), hv'_lab]
          exact ⟨by wr_omega, by simpa using hi2_blk⟩
        have hadj_wv : H₃.adj.Adj w' v' := by
          rw [inducedGraph_adj_iff hS.1 M_3 (hidx_lt (J.length - 2) (by wr_omega)) (hidx_lt (J.length - 1) (by wr_omega)),
            hidx_orig (J.length - 2) (by wr_omega), hidx_orig (J.length - 1) (by wr_omega)]
          have hstep := hJp.2.2 (J.length - 2) (by wr_omega)
          have hidx_eq : J.length - 2 + 1 = J.length - 1 := by wr_omega
          simpa only [hidx_eq] using hstep
        have hv'_N : v' ∈ N_comp c := ((hCO.2.2.2.2.2.2.2 c hc_lt).2 v').mpr
          ⟨hidx_lt (J.length - 1) (by wr_omega), hv'_X, w', hidx_lt (J.length - 2) (by wr_omega),
            hpref_out (J.length - 2) (by wr_omega), hcomp_same (J.length - 2) (by wr_omega), hadj_wv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockedAll_iff i₂).mpr (Or.inr (Or.inr ?_))⟩
        exact ⟨c, hc_lt, ⟨u', hidx_lt 0 hpos, by wr_omega, by rw [hu'_lab]; simpa using hi1_blk, rfl⟩,
          v', hv'_N, hv'_lab⟩
    intro J i₁ i₂ hJp hJlen hJCI hJin ⟨u, hu, hJhd⟩ ⟨v, hv, hJtl⟩ hind
    have hJlt : ∀ x ∈ J, x < S.graph.n := fun x hx => by
      rcases (hJCI x hx).1 with hI | hC
      · exact (T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)).1.1 x hI
      · exact (hN.grounded r0).1.2.2.2.2.1 x hC
    have hJM1 : ∀ x ∈ J, M_CI0.getD x 0 ≠ 0 := fun x hx => (hM_CI0 x (hJlt x hx)).mpr (hJCI x hx).1
    obtain ⟨p₁, hp₁_path, hp₁_len, hp₁_sup, hp₁_in⟩ :=
      ccJe_inducedGraph_walk_of_list hS.1 M_CI0 J hJp.2.1 hJp.1 hJp.2.2 hJlt hJM1
    have hpos : 0 < J.length := by wr_omega
    have h0eq : J[0]'hpos = u := by
      rw [List.head?_eq_some_head hJp.1, List.head_eq_getElem_zero] at hJhd; exact Option.some.inj hJhd
    have hleq : J[J.length - 1]'(by wr_omega) = v := by
      rw [List.getLast?_eq_getLast_of_ne_nil hJp.1, List.getLast_eq_getElem] at hJtl; exact Option.some.inj hJtl
    have hor_end : next₁.columns.getD i₁.1 0 ≠ 0 ∨ next₁.columns.getD i₂.1 0 ≠ 0 := by
      refine hhit₁ _ _ p₁ hp₁_path (by wr_omega)
        (fun x hx => (hp₁_sup x hx).1)
        (fun x hx hx0 hxl hfam => by
          rw [flatConsecutiveFamily_union] at hfam
          rcases Finset.mem_biUnion.mp hfam with ⟨j, _, hxj⟩
          exact hJin _ (hp₁_in x hx hx0 hxl) j (Finset.mem_filter.mp hxj).2)
        (fun x hx hcut => by
          have hx_lt := (hp₁_sup x hx).1; have hx_inJ := (hp₁_sup x hx).2
          have hmem_m : x ∈ markSet mask₁ := by rw [hmask₁_set]; exact Finset.mem_coe.mpr hcut
          have hxZ₁ : (inducedOrigV S.graph M_CI0).getD x 0 ∈ Z₁_orig := by
            have hxv : (inducedOrigV S.graph M_CI0).getD x 0 < S.graph.n := (subOrigV_getD_lt_and_pred hx_lt).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxv, ?_⟩
            rw [hM_Z₁, ccJe_liftMask_orig_ne_zero_iff S.graph M_CI0 mask₁ hxv]
            exact ⟨x, hx_lt, hmem_m.2, rfl⟩
          exact (hJCI _ hx_inJ).2 (hZ_eq_union ▸ Finset.mem_union_left _ hxZ₁))
        i₁ i₂
        (by
          rw [inducedOrigV, subOrigV_getD_subNewId (hJlt _ (List.getElem_mem hpos))
            (by simp only [markPred, decide_eq_true_eq]; exact hJM1 _ (List.getElem_mem hpos)), h0eq]
          exact (D.ccStripInnerColumnLabels_eq_iff i₁ (hJlt _ (h0eq ▸ List.getElem_mem hpos))).mpr hu)
        (by
          rw [inducedOrigV, subOrigV_getD_subNewId (hJlt _ (List.getElem_mem _))
            (by simp only [markPred, decide_eq_true_eq]; exact hJM1 _ (List.getElem_mem _)), hleq]
          exact (D.ccStripInnerColumnLabels_eq_iff i₂ (hJlt _ (hleq ▸ List.getElem_mem _))).mpr hv)
        hind
    rcases hor_end with h1 | h2
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockedAll_iff i₁).mpr (Or.inl h1)⟩,
        hstep_pass3 J i₁ i₂ hJp hJlen hJCI hJin ⟨u, hu, hJhd⟩ ⟨v, hv, hJtl⟩ h1⟩
    · have hJrev_p : IsSimplePath S.graph.adj J.reverse := by
        refine ⟨by simp [hJp.1], List.nodup_reverse.mpr hJp.2.1, fun k hk => ?_⟩
        rw [List.length_reverse] at hk; rw [List.getElem_reverse, List.getElem_reverse]
        have hstep := hJp.2.2 (J.length - 1 - (k + 1)) (by wr_omega)
        have heq1 : J.length - 1 - (k + 1) + 1 = J.length - 1 - k := by wr_omega
        exact (show S.graph.adj.Adj (J[J.length - 1 - (k + 1)]'(by wr_omega)) (J[J.length - 1 - k]'(by wr_omega)) by
          simpa only [heq1] using hstep).symm
      have hJrev_hd : J.reverse.head? = some v := by rw [List.head?_reverse]; exact hJtl
      have hJrev_tl : J.reverse.getLast? = some u := by rw [List.getLast?_reverse]; exact hJhd
      have hJrev_in : ∀ x ∈ pathInner J.reverse, ∀ j : Fin w, x ∉ D.innerHVerts j := by
        intro x hx j
        have hxm : x ∈ pathInner J := by
          cases hJr : J.reverse with
          | nil => simp [hJr, pathInner] at hx
          | cons a t =>
            rw [hJr] at hx hJrev_hd hJrev_tl
            have ht_ne : t ≠ [] := by
              intro ht; subst ht; have := congrArg List.length hJr; simp at this; wr_omega
            have ha_eq : a = v := Option.some.inj (by simpa using hJrev_hd)
            have hgl_eq : t.getLast ht_ne = u := by
              rw [List.getLast?_cons_of_ne_nil ht_ne, List.getLast?_eq_getLast_of_ne_nil ht_ne] at hJrev_tl
              exact Option.some.inj hJrev_tl
            have hx_drop : x ∈ t.dropLast := by simpa [pathInner] using hx
            have hdrop := List.dropLast_append_getLast ht_ne
            have hx_t : x ∈ t := by rw [← hdrop]; exact List.mem_append_left _ hx_drop
            have hx_J : x ∈ J := List.mem_reverse.mp (hJr ▸ List.mem_cons_of_mem _ hx_t)
            have hnd_r := hJrev_p.2.1; rw [hJr] at hnd_r
            have hx_ne_v : x ≠ v := fun h => (List.nodup_cons.mp hnd_r).1 (ha_eq.symm ▸ h ▸ hx_t)
            have hnd_t := (List.nodup_cons.mp hnd_r).2
            rw [← hdrop, List.nodup_append] at hnd_t
            have hx_ne_u : x ≠ u := fun h => hnd_t.2.2 x hx_drop _ (List.mem_singleton_self _) (h.trans hgl_eq.symm)
            cases hJ : J with
            | nil => exact (hJp.1 hJ).elim
            | cons a' t' =>
              have ht'_ne : t' ≠ [] := by intro ht'; subst ht'; simp [hJ] at hJlen
              rw [hJ] at hx_J hJhd hJtl
              have ha'_eq : a' = u := Option.some.inj (by simpa using hJhd)
              have hgl'_eq : t'.getLast ht'_ne = v := by
                rw [List.getLast?_cons_of_ne_nil ht'_ne, List.getLast?_eq_getLast_of_ne_nil ht'_ne] at hJtl
                exact Option.some.inj hJtl
              unfold pathInner; simp only [List.tail_cons]
              rcases List.mem_cons.mp hx_J with rfl | hx_t'
              · exact (hx_ne_u ha'_eq).elim
              · have hdrop' := List.dropLast_append_getLast ht'_ne
                rw [← hdrop', List.mem_append, List.mem_singleton, hgl'_eq] at hx_t'
                rcases hx_t' with h | h
                · exact h
                · exact (hx_ne_v h).elim
        exact hJin x hxm j
      exact ⟨hstep_pass3 J.reverse i₂ i₁ hJrev_p (by simp; wr_omega)
          (fun x hx => hJCI x (List.mem_reverse.mp hx)) hJrev_in ⟨v, hv, hJrev_hd⟩ ⟨u, hu, hJrev_tl⟩ h2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockedAll_iff i₂).mpr (Or.inl h2)⟩⟩
  exact ⟨hZ_card, h𝒴_card, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps⟩

end

end MinorDecomp.Wall
